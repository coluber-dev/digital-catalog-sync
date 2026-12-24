"""DesslyHub Auto Seller for FunPayCardinal. Одна SQLite-база на продавца."""

import hashlib
import hmac
import io
import json
import logging
import math
import os
import re
import sqlite3
import tempfile
import threading
import time
from datetime import datetime, timedelta, timezone
from decimal import ROUND_CEILING, Decimal, InvalidOperation

import FunPayAPI
import requests
from bs4 import BeautifulSoup
from FunPayAPI.common.enums import OrderStatuses
from FunPayAPI.common.utils import parse_currency
from FunPayAPI.types import LotFields, MessageTypes
from telebot import types
from telebot.types import InlineKeyboardButton, InlineKeyboardMarkup

NAME = "DesslyHub Auto Seller"
VERSION = "7.4.0"
DESCRIPTION = (
    "Автовыдача цифровых товаров через DesslyHub (Voucher, Mobile Refill, eSIM, Steam)"
)
CREDITS = "coluber-dev"
UUID = "8294e3f7-0988-4281-a6f9-23542a8e5434"
SETTINGS_PAGE = False

logger = logging.getLogger("FPC.desslyhub")

# ЗАЧЕМ: хранилище вне папки плагина — обновление плагина не трогает БД.
STORAGE_DIR = os.path.join("storage", "plugins", "desslyhub")
LEGACY_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "storage")
os.makedirs(STORAGE_DIR, exist_ok=True)
CONFIG_FILE = os.path.join(STORAGE_DIR, "config.json")
LEGACY_CONFIG = os.path.join(LEGACY_DIR, "config.json")
LEGACY_DB = os.path.join(LEGACY_DIR, "desslyhub.db")
DB_PATH = None

config = {}
bot = None
cardinal_instance = None
tg = None
db = None

# ЗАЧЕМ: RLock — вложенный захват db_lock больше не даёт дедлок.
db_lock = threading.RLock()
lot_write_lock = threading.RLock()
delivery_lock = threading.RLock()
alert_lock = threading.Lock()
user_temp_data = {}
pending_dialogs = {}
_processed_orders = set()
_processed_messages = set()

STEAM_LOGIN_MAX_ATTEMPTS = 5
LOTS_PER_PAGE = 10
USD_RATE_OFFSET_RUB = 3.0
INFINITE = 888888

DEFAULT_CONFIG = {
    "api_key": "",
    "api_secret": "",
    "administrators": [],
    "auto_refund": True,
    "sales_enabled": True,
    "auto_prices_enabled": True,
    "price_update_interval": 7200,
    "stock_sync_enabled": True,
    "stock_check_interval": 3600,
    "markup_percent": 0.0,
    "telegram_markup_percent": None,
    "steam_refill_markup_percent": None,
    "lot_theme": "cherry",
}

_usd_rate_cache = {"rate": None, "timestamp": 0}
TELEGRAM_REFILL_SERVICE_IDS = {"2147483832", "2147483833", "2147483835"}
MARKUP_LABELS = {
    "markup_percent": "Общая наценка",
    "telegram_markup_percent": "Наценка Telegram Stars и Premium",
    "steam_refill_markup_percent": "Наценка пополнения Steam",
}

MSK = timezone(timedelta(hours=3))
monitor_stop = threading.Event()
chat_locks = [threading.RLock() for _ in range(64)]
FAILURE_STATUSES = {"failed", "expired", "canceled", "cancelled"}

# ЗАЧЕМ: комиссии FunPay и минимальная маржа нужны для гейта закупки.
FINANCE_OPTIONS = {
    "offset": (
        "Поправка к ЦБ, ₽",
        3,
        50,
        "Можно указать отрицательную поправку до −50 ₽",
    ),
    "threshold": (
        "Порог доступного баланса, USD",
        10,
        1000000000,
        "0 отключает уведомления",
    ),
    "fee": ("Комиссия вывода, %", 0, 99, "0 отключает вычет комиссии"),
    "rate": (
        "Курс USD для цен и прибыли в рублях",
        0,
        1000000,
        "0 включает курс ЦБ с поправкой",
    ),
    "funpay_fee": ("Комиссия FunPay, %", 3, 99, "Удерживается из выручки по заказу"),
    "min_margin": ("Минимальная маржа, %", 5, 500, "Ниже неё закупка не отправляется"),
}

GATE_REASONS = {
    "margin": "закупка дороже выплаты FunPay",
    "balance": "недостаточно баланса DesslyHub",
    "rate": "не получен курс",
    "cost": "не подтверждена цена поставщика",
    "stock": "остаток не подтверждён",
    "settings": "не заданы ключи API",
    "payment": "параметры оплаты изменились",
    "voucher": "комплект ваучеров не совпал",
    "payload": "недопустимые данные выдачи",
    "chat": "доставка в чат не подтверждена",
}


def ready():
    return (
        db is not None and cardinal_instance is not None and not monitor_stop.is_set()
    )


def operational():
    plugins = getattr(cardinal_instance, "plugins", None)
    return (
        ready()
        and getattr(cardinal_instance, "account_paused", False) is not True
        and (not isinstance(plugins, dict) or UUID in plugins and plugins[UUID].enabled)
    )


def blocked(oid):
    with db_lock, db._get_connection() as conn:
        return bool(
            conn.execute("SELECT 1 FROM dh_blocked WHERE oid=?", (str(oid),)).fetchone()
        )


def hold(oid, reason):
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO dh_blocked VALUES(?,?)", (str(oid), reason)
        )
        conn.execute(
            "INSERT OR REPLACE INTO dh_reasons VALUES(?,?)", (str(oid), reason)
        )
        conn.execute(
            "UPDATE orders SET status='review' WHERE order_id=? AND vouchers_sent=0 AND status!='multi'",
            (str(oid),),
        )
    notify_admin(
        f"⚠️ #{oid} • {reason}. Сверьте FunPay и DesslyHub вручную.", parse_mode=None
    )


def compatible_chat(a, b, buyer):
    if not buyer or not str(buyer).isdigit() or str(buyer) == owner():
        return False
    nodes = {f"users-{owner()}-{buyer}", f"users-{buyer}-{owner()}"}
    a, b = str(a), str(b)

    def cid(v):
        return v.isdigit() and int(v) > 0

    return (a in nodes and (b in nodes or cid(b))) or (
        cid(a) and (b in nodes or a == b)
    )


def verify_binding(order, lot, chat, oid):
    current = db.get_lot(lot["lot_id"])
    if not (
        operational()
        and str(order.id) == str(oid)
        and str(order.seller_id) == owner()
        and order.status == OrderStatuses.PAID
        and compatible_chat(order.chat_id, chat, order.buyer_id)
        and type(order.amount) is int
        and order.amount > 0
        and not blocked(oid)
        and current
        and current["active"]
        and all(
            current.get(k) == lot.get(k)
            for k in (
                "marker",
                "service_type",
                "item_id",
                "service_id",
                "region",
                "steam_gift_type",
                "steam_mode",
                "steam_currency_id",
                "steam_price_usd_per_unit",
                "steam_amount_usd",
                "fields",
                "node_id",
            )
        )
        and find_lot_by_description(order.full_description)[0] == current
    ):
        raise ValueError("payment")
    node = getattr(getattr(order, "subcategory", None), "id", None)
    if current.get("node_id") and node and int(node) != int(current["node_id"]):
        raise ValueError("payment")


def currency_code(o):
    code = str(getattr(getattr(o, "currency", None), "code", "")).lower()
    if code not in ("rub", "usd"):
        raise ValueError("payment")
    return code


def check_offer(obj, lot):
    marker = str(lot.get("marker") or "").strip().casefold()
    fields = getattr(obj, "fields", {})
    if (
        not marker
        or str(obj.lot_id) != str(lot["lot_id"])
        or obj.auto_delivery
        or getattr(obj, "secrets", None)
        or obj.currency.code.upper() != "RUB"
        or (lot.get("node_id") and str(fields.get("node_id")) != str(lot["node_id"]))
    ):
        raise ValueError("offer")
    ru = {m.casefold() for m in MARKER_RE.findall(obj.description_ru or "")}
    en = {m.casefold() for m in MARKER_RE.findall(obj.description_en or "")}
    if ru != {marker} or en - {marker}:
        raise ValueError("marker")


def _to_int_or_str(value):
    try:
        return int(value)
    except (TypeError, ValueError):
        return value


def _refund_or_warn(cardinal, chat_id, order_id):
    outcome = "Автовозврат отключён. Свяжитесь с продавцом."
    if config.get("auto_refund", True):
        try:
            fresh = cardinal.account.get_order(order_id)
            if (
                not operational()
                or str(fresh.seller_id) != owner()
                or str(fresh.id) != str(order_id)
                or fresh.status != OrderStatuses.PAID
                or blocked(order_id)
                or not compatible_chat(chat_id, fresh.chat_id, fresh.buyer_id)
            ):
                raise ValueError("payment")
            with db_lock, db._get_connection() as conn:
                if conn.execute(
                    "SELECT 1 FROM orders WHERE order_id=? AND (dessly_order_id IS NOT NULL OR status!='failed')",
                    (order_id,),
                ).fetchone():
                    raise ValueError("payment")
                conn.execute(
                    "INSERT INTO dh_blocked VALUES(?,?)",
                    (str(order_id), "refund_requested"),
                )
            cardinal.account.refund(order_id)
            outcome = "FunPay подтвердил возврат средств."
        except Exception:
            outcome = "Возврат не подтверждён. Свяжитесь с продавцом."
            logger.warning("Возврат не подтверждён %s", order_id)
    notify_admin(f"❌ Заказ {order_id} не создан. {outcome}", parse_mode=None)
    cardinal.send_message(chat_id, "❌ Заказ не создан. " + outcome)


# ---------------------------------------------------------------- база


class DBManager:
    def __init__(self, db_path):
        self.db_path = db_path
        self._init_db()

    def _get_connection(self):
        conn = sqlite3.connect(self.db_path, timeout=20, check_same_thread=False)
        conn.row_factory = sqlite3.Row
        return conn

    @staticmethod
    def _cols(conn, table):
        return {r[1] for r in conn.execute(f"PRAGMA table_info({table})")}

    def _add(self, conn, table, column, decl):
        if column not in self._cols(conn, table):
            conn.execute(f"ALTER TABLE {table} ADD COLUMN {column} {decl}")

    def _init_db(self):
        with self._get_connection() as conn:
            cur = conn.cursor()
            cur.execute("""
                CREATE TABLE IF NOT EXISTS lots (
                    lot_id TEXT PRIMARY KEY,
                    active INTEGER DEFAULT 1,
                    lot_title TEXT,
                    game_name TEXT,
                    service_type TEXT,
                    service_id TEXT,
                    item_id TEXT,
                    marker TEXT DEFAULT '',
                    fields TEXT DEFAULT '[]',
                    region TEXT,
                    steam_gift_type TEXT,
                    steam_currency_id TEXT,
                    steam_rate REAL,
                    steam_price_usd_per_unit REAL,
                    steam_mode TEXT,
                    steam_quantity REAL,
                    steam_amount_usd REAL,
                    steam_price_rub_per_unit REAL,
                    markup_percent REAL,
                    current_price_rub REAL
                )
            """)
            cur.execute(
                """CREATE TABLE IF NOT EXISTS dh_dialogs (
                owner TEXT, chat TEXT, oid TEXT, payload TEXT, PRIMARY KEY(owner,chat))"""
            )
            cur.execute(
                """CREATE TABLE IF NOT EXISTS dh_finance (
                oid TEXT PRIMARY KEY, owner TEXT, currency TEXT, rate REAL, fee REAL, fp_status TEXT)"""
            )
            cur.execute("""CREATE TABLE IF NOT EXISTS dh_options (
                owner TEXT, option TEXT, value REAL, PRIMARY KEY(owner,option))""")
            cur.execute(
                "CREATE TABLE IF NOT EXISTS dh_alert (owner TEXT PRIMARY KEY, fingerprint TEXT)"
            )
            cur.execute("""CREATE TABLE IF NOT EXISTS voucher_expectations (
                order_id TEXT PRIMARY KEY, quantity INTEGER NOT NULL,
                root_id TEXT NOT NULL, variant_id TEXT NOT NULL)""")
            cur.execute(
                "CREATE TABLE IF NOT EXISTS dessly_submissions (order_id TEXT PRIMARY KEY)"
            )
            cur.execute("""CREATE TABLE IF NOT EXISTS dh_reasons (
                oid TEXT PRIMARY KEY, detail TEXT)""")
            cur.execute("""
                CREATE TABLE IF NOT EXISTS orders (
                    order_id TEXT PRIMARY KEY,
                    dessly_order_id TEXT,
                    status TEXT,
                    chat_id INTEGER,
                    created_at TEXT,
                    vouchers_sent INTEGER DEFAULT 0,
                    service_type TEXT,
                    funpay_amount REAL,
                    dessly_cost REAL,
                    completed_at TEXT
                )
            """)
            cur.execute("""CREATE TABLE IF NOT EXISTS catalog_imports (
                account_id TEXT NOT NULL, sku TEXT NOT NULL,
                node_id INTEGER NOT NULL, baseline TEXT NOT NULL, lot_id TEXT,
                PRIMARY KEY (account_id, sku))""")
            cur.execute("""CREATE TABLE IF NOT EXISTS stock_hidden_lots (
                account_id TEXT NOT NULL, lot_id TEXT NOT NULL,
                PRIMARY KEY (account_id, lot_id))""")
            # ЗАЧЕМ: только ДОБАВЛЕНИЕ колонок — старые данные живы.
            self._add(conn, "lots", "node_id", "INTEGER")
            conn.execute(
                "CREATE TABLE IF NOT EXISTS dh_blocked(oid TEXT PRIMARY KEY, reason TEXT)"
            )
            conn.execute(
                "CREATE TABLE IF NOT EXISTS dh_claims(remote TEXT PRIMARY KEY,oid TEXT)"
            )
            conn.execute(
                "INSERT OR IGNORE INTO dh_claims SELECT CAST(dessly_order_id AS TEXT),order_id FROM orders WHERE dessly_order_id IS NOT NULL"
            )
            batch_schema(conn)
            conn.execute(
                "INSERT OR IGNORE INTO dh_claims SELECT rid,oid FROM fp_parts WHERE rid IS NOT NULL"
            )
            self._add(conn, "orders", "delivering", "INTEGER DEFAULT 0")
            self._add(conn, "orders", "owner", "TEXT")
            self._add(conn, "catalog_imports", "checks", "INTEGER DEFAULT 0")
            conn.commit()

    def add_or_update_lot(self, lot_data: dict):
        with db_lock, self._get_connection() as conn:
            conn.execute(
                """
                INSERT OR REPLACE INTO lots (
                    lot_id, lot_title, game_name, service_type, service_id, item_id,
                    marker, fields, active, region, steam_gift_type,
                    steam_currency_id, steam_rate, steam_price_usd_per_unit,
                    steam_mode, steam_quantity, steam_amount_usd,
                    steam_price_rub_per_unit, markup_percent, current_price_rub, node_id
                ) VALUES (?,?,?,?,?,?,?,?,1,?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                (
                    lot_data["lot_id"],
                    lot_data.get("lot_title", ""),
                    lot_data.get("game_name", ""),
                    lot_data["service_type"],
                    lot_data.get("service_id", ""),
                    lot_data.get("item_id", ""),
                    lot_data.get("marker", ""),
                    json.dumps(lot_data.get("fields", []), ensure_ascii=False),
                    lot_data.get("region"),
                    lot_data.get("steam_gift_type"),
                    lot_data.get("steam_currency_id"),
                    lot_data.get("steam_rate"),
                    lot_data.get("steam_price_usd_per_unit"),
                    lot_data.get("steam_mode"),
                    lot_data.get("steam_quantity"),
                    lot_data.get("steam_amount_usd"),
                    lot_data.get("steam_price_rub_per_unit"),
                    lot_data.get("markup_percent", 0.0),
                    lot_data.get("current_price_rub"),
                    lot_data.get("node_id"),
                ),
            )
            conn.commit()

    def get_lot(self, lot_id):
        with db_lock, self._get_connection() as conn:
            row = conn.execute(
                "SELECT * FROM lots WHERE lot_id = ?", (lot_id,)
            ).fetchone()
        if not row:
            return None
        lot = dict(row)
        lot["fields"] = json.loads(lot.get("fields") or "[]")
        return lot

    def get_all_lots(self, only_active=True):
        query = (
            "SELECT * FROM lots"
            + (" WHERE active = 1" if only_active else "")
            + " ORDER BY lot_id"
        )
        with db_lock, self._get_connection() as conn:
            rows = conn.execute(query).fetchall()
        lots = []
        for row in rows:
            lot = dict(row)
            lot["fields"] = json.loads(lot.get("fields") or "[]")
            lots.append(lot)
        return lots

    def find_lot_by_marker(self, marker):
        with db_lock, self._get_connection() as conn:
            row = conn.execute(
                "SELECT * FROM lots WHERE marker = ? AND active = 1", (marker,)
            ).fetchone()
        if not row:
            return None
        lot = dict(row)
        lot["fields"] = json.loads(lot.get("fields") or "[]")
        return lot

    def set_current_price(self, lot_id, price):
        with db_lock, self._get_connection() as conn:
            conn.execute(
                "UPDATE lots SET current_price_rub = ? WHERE lot_id = ? AND active = 1",
                (price, lot_id),
            )

    def set_active(self, lot_id, active):
        with db_lock, self._get_connection() as conn:
            conn.execute(
                "UPDATE lots SET active = ? WHERE lot_id = ?",
                (1 if active else 0, lot_id),
            )
            conn.commit()

    def delete_lot(self, lot_id):
        with db_lock, self._get_connection() as conn:
            conn.execute("DELETE FROM lots WHERE lot_id = ?", (lot_id,))
            conn.execute(
                "DELETE FROM catalog_imports WHERE lot_id=? AND account_id=?",
                (str(lot_id), owner()),
            )
            conn.execute(
                "DELETE FROM stock_hidden_lots WHERE lot_id=? AND account_id=?",
                (str(lot_id), owner()),
            )
            conn.commit()

    def already_submitted(self, oid):
        with db_lock, self._get_connection() as conn:
            return (
                conn.execute(
                    "SELECT 1 FROM orders WHERE order_id = ? UNION ALL "
                    "SELECT 1 FROM dessly_submissions WHERE order_id = ? LIMIT 1",
                    (oid, oid),
                ).fetchone()
                is not None
            )

    def reserve_order(self, order_id, service, chat_id, voucher=None):
        # Страж живёт даже после очистки видимой истории.
        with db_lock, self._get_connection() as conn:
            cur = conn.execute(
                "INSERT OR IGNORE INTO dessly_submissions SELECT ? WHERE NOT EXISTS "
                "(SELECT 1 FROM orders WHERE order_id = ?)",
                (order_id, order_id),
            )
            if cur.rowcount != 1:
                return False
            conn.execute("DELETE FROM dh_dialogs WHERE oid=?", (order_id,))
            if voucher is not None:
                conn.execute(
                    "INSERT OR REPLACE INTO voucher_expectations VALUES (?,?,?,?)",
                    (
                        order_id,
                        voucher["quantity"],
                        str(voucher["root_id"]),
                        str(voucher["variant_id"]),
                    ),
                )
            conn.execute(
                "INSERT INTO orders (order_id, status, service_type, chat_id, created_at, owner) "
                "VALUES (?, 'review', ?, ?, ?, ?)",
                (order_id, service, chat_id, datetime.now().isoformat(), owner()),
            )
            conn.commit()
            return True

    def add_order(self, order_data):
        with db_lock, self._get_connection() as conn:
            conn.execute(
                "INSERT INTO dh_claims VALUES(?,?)",
                (str(order_data["dessly_order_id"]), str(order_data["order_id"])),
            )
            conn.execute(
                """
                INSERT OR REPLACE INTO orders (
                    order_id, dessly_order_id, status, chat_id, created_at,
                    vouchers_sent, service_type, funpay_amount, dessly_cost, completed_at, owner
                ) VALUES (?,?,?,?,?,0,?,?,?,?,?)
                """,
                (
                    order_data["order_id"],
                    order_data.get("dessly_order_id"),
                    order_data.get("status", "pending"),
                    order_data.get("chat_id"),
                    order_data.get("created_at", datetime.now().isoformat()),
                    order_data.get("service_type", ""),
                    order_data.get("funpay_amount", 0.0),
                    order_data.get("dessly_cost", 0.0),
                    order_data.get("completed_at"),
                    owner(),
                ),
            )
            conn.commit()

    def update_order_status(self, order_id, status, **kwargs):
        allowed = {
            "dessly_order_id",
            "vouchers_sent",
            "dessly_cost",
            "completed_at",
            "funpay_amount",
            "delivering",
        }
        with db_lock, self._get_connection() as conn:
            conn.execute(
                "UPDATE orders SET status = ? WHERE order_id = ?", (status, order_id)
            )
            for key, value in kwargs.items():
                if key in allowed:
                    conn.execute(
                        f"UPDATE orders SET {key} = ? WHERE order_id = ?",
                        (value, order_id),
                    )
            conn.commit()

    def get_all_orders(self):
        with db_lock, self._get_connection() as conn:
            rows = conn.execute("SELECT * FROM orders").fetchall()
        return [dict(row) for row in rows]

    def clear_orders(self):
        with db_lock, self._get_connection() as conn:
            conn.execute("DELETE FROM orders WHERE vouchers_sent = 1")
            conn.execute(
                "DELETE FROM voucher_expectations WHERE order_id NOT IN "
                "(SELECT order_id FROM orders)"
            )
            conn.commit()


def _migrate_storage():
    """ЗАЧЕМ: переносим конфиг и БД из старой папки плагина один раз."""
    if os.path.isfile(LEGACY_CONFIG) and not os.path.isfile(CONFIG_FILE):
        with open(LEGACY_CONFIG, encoding="utf-8-sig") as src:
            save_settings(json.load(src))


def _seller_db(cardinal):
    global db, DB_PATH
    sid = str(int(cardinal.account.id))
    path = os.path.join(STORAGE_DIR, f"desslyhub_{sid}.db")
    if not os.path.exists(path) and os.path.isfile(LEGACY_DB):
        fd, tmp = tempfile.mkstemp(dir=STORAGE_DIR)
        os.close(fd)
        try:
            from contextlib import closing

            with (
                closing(sqlite3.connect(LEGACY_DB)) as src,
                closing(sqlite3.connect(tmp)) as dst,
            ):
                src.backup(dst)
                if dst.execute("PRAGMA quick_check").fetchone()[0] != "ok":
                    raise ValueError("legacy DB")
            os.replace(tmp, path)
        finally:
            if os.path.exists(tmp):
                os.unlink(tmp)
    DB_PATH = path
    db = DBManager(path)
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "INSERT OR IGNORE INTO dh_blocked SELECT order_id,'interrupted_delivery' FROM orders WHERE delivering=1 AND vouchers_sent=0"
        )
        conn.execute(
            "UPDATE orders SET delivering=0,status='review' WHERE delivering=1 AND vouchers_sent=0"
        )
        conn.execute(
            "INSERT OR IGNORE INTO dh_blocked SELECT order_id,'unconfirmed_delivery' FROM orders WHERE status='delivery_retry' AND vouchers_sent=0"
        )
        conn.execute(
            "UPDATE orders SET status='review' WHERE status='delivery_retry' AND vouchers_sent=0"
        )
        conn.execute("UPDATE orders SET delivering=0 WHERE delivering=1")
        conn.commit()


# ---------------------------------------------------------------- API DesslyHub


def generate_signature(api_key, api_secret, timestamp, body=""):
    message = api_key + timestamp + body
    return hmac.new(
        api_secret.encode("utf-8"), message.encode("utf-8"), hashlib.sha256
    ).hexdigest()


_catalog_misses = {}


def dessly_request(method, path, api_key, api_secret, body=None, params=None):
    """Повторяем только чтение при временных ошибках."""
    base_url = "https://desslyhub.com"
    if not path.startswith("/"):
        path = "/" + path
    url = f"{base_url}{path}"
    method = method.upper()
    cacheable = method == "GET" and not params and path.startswith("/api/v1/catalog/")
    if cacheable and _catalog_misses.get(path, 0) > time.monotonic():
        return None
    for attempt in range(3):
        timestamp = str(int(time.time()))
        headers = {
            "X-Api-Key": api_key,
            "X-Timestamp": timestamp,
            "X-Signature": generate_signature(
                api_key, api_secret, timestamp, body or ""
            ),
            "Accept": "application/json",
        }
        if method == "POST" and body:
            headers["Content-Type"] = "application/json"
        try:
            if method == "GET":
                resp = requests.get(
                    url,
                    headers=headers,
                    params=params,
                    timeout=30,
                    allow_redirects=False,
                )
            elif method == "POST":
                resp = requests.post(
                    url, headers=headers, data=body, timeout=30, allow_redirects=False
                )
            else:
                return None
        except requests.RequestException as error:
            logger.error("DesslyHub сеть %s: %s", path, type(error).__name__)
            return None
        if resp.status_code == 404:
            if cacheable:
                _catalog_misses[path] = time.monotonic() + 300
            logger.warning("❌ Ресурс не найден (404): %s", url)
            return None
        if resp.status_code in (429, 502, 503, 504) and attempt < 2:
            if method == "GET":
                raw = resp.headers.get("Retry-After")
                delay = int(raw) if raw and raw.isdigit() else 2**attempt + 1
                if monitor_stop.wait(min(delay, 30)):
                    return None
                continue
        try:
            resp.raise_for_status()
            if not 200 <= resp.status_code < 300:
                return None
            return resp.json()
        except requests.exceptions.HTTPError as error:
            response = getattr(error, "response", None)
            code = response.status_code if response is not None else None
            logger.error("DesslyHub HTTP %s, метод %s", code, method)
            if path == "/api/v1/orders" and method == "POST" and code in (400, 422):
                try:
                    detail = response.json()
                    if (
                        isinstance(detail, dict)
                        and detail.get("error_code")
                        and not detail.get("order_id")
                        and detail.get("status") == code
                    ):
                        return {"_validation_error": str(detail["error_code"])[:80]}
                except ValueError:
                    pass
            return None
        except Exception as error:
            logger.error("DesslyHub ответ %s: %s", path, type(error).__name__)
            return None
    return None


def get_voucher_products(api_key, api_secret):
    data = dessly_request("GET", "/api/v1/catalog/vouchers", api_key, api_secret)
    return data.get("products") if data and "products" in data else None


def get_voucher_product_details(api_key, api_secret, product_id):
    return dessly_request(
        "GET", f"/api/v1/catalog/vouchers/{product_id}", api_key, api_secret
    )


def get_voucher_price(api_key, api_secret, root_id, variant_id):
    details = get_voucher_product_details(api_key, api_secret, root_id)
    for v in (details or {}).get("variations", []):
        if str(v.get("id")) == str(variant_id):
            return float(v.get("price", 0))
    return None


def get_voucher_stock(api_key, api_secret, root_id, variant_id):
    details = get_voucher_product_details(api_key, api_secret, root_id)
    for v in (details or {}).get("variations", []):
        if str(v.get("id")) == str(variant_id):
            return v.get("stock")
    return None


def get_mobile_refill_games(api_key, api_secret):
    data = dessly_request(
        "GET", "/api/v1/catalog/mobile-refill/games", api_key, api_secret
    )
    return data.get("games") if data and "games" in data else None


def get_mobile_refill_game_details(api_key, api_secret, game_id):
    return dessly_request(
        "GET", f"/api/v1/catalog/mobile-refill/games/{game_id}", api_key, api_secret
    )


def get_mobile_refill_price(api_key, api_secret, game_id, position_id):
    details = get_mobile_refill_game_details(api_key, api_secret, game_id)
    for p in (details or {}).get("positions", []):
        if str(p.get("id")) == str(position_id):
            return float(p.get("price", 0))
    return None


def get_esim_products(api_key, api_secret):
    data = dessly_request("GET", "/api/v1/catalog/esim/products", api_key, api_secret)
    return data.get("variants") if data and "variants" in data else None


def get_esim_variant_details(api_key, api_secret, variant_id):
    data = dessly_request(
        "GET", f"/api/v1/catalog/esim/products/{variant_id}", api_key, api_secret
    )
    return data.get("data") if data and "data" in data else None


def get_esim_product_price(api_key, api_secret, variant_id, product_id):
    details = get_esim_variant_details(api_key, api_secret, variant_id)
    for p in (details or {}).get("products", []):
        if str(p.get("id")) == str(product_id):
            return float(p.get("price", 0))
    return None


def get_esim_product_stock(api_key, api_secret, variant_id, product_id):
    details = get_esim_variant_details(api_key, api_secret, variant_id)
    for p in (details or {}).get("products", []):
        if str(p.get("id")) == str(product_id):
            return p.get("stock")
    return None


def get_steam_gift_games(api_key, api_secret):
    data = dessly_request(
        "GET", "/api/v1/catalog/steam-gift/games", api_key, api_secret
    )
    return data.get("games") if data and "games" in data else None


def get_steam_gift_game_details(api_key, api_secret, app_id):
    return dessly_request(
        "GET", f"/api/v1/catalog/steam-gift/games/{app_id}", api_key, api_secret
    )


def get_steam_gift_price(api_key, api_secret, app_id, package_id, region):
    details = get_steam_gift_game_details(api_key, api_secret, app_id)
    for ed in (details or {}).get("game", []):
        if str(ed.get("package_id")) == str(package_id):
            for r in ed.get("regions_info", []):
                if r.get("region") == region:
                    return float(r.get("price", 0))
    return None


def get_steam_exchange_rates(api_key, api_secret):
    data = dessly_request(
        "GET", "/api/v1/currency/exchange_rates/steam", api_key, api_secret
    )
    return data.get("exchange_rates") if data and "exchange_rates" in data else None


def get_steam_exchange_rate(api_key, api_secret, currency_id):
    data = dessly_request(
        "GET",
        f"/api/v1/currency/exchange_rates/steam/{currency_id}",
        api_key,
        api_secret,
    )
    if data and "exchange_rate" in data:
        return float(data["exchange_rate"])
    return None


def check_steam_login(api_key, api_secret, username):
    data = dessly_request(
        "GET",
        f"/api/v1/catalog/steam-refill/check_login/{username}",
        api_key,
        api_secret,
    )
    if isinstance(data, dict) and type(data.get("can_refill")) is bool:
        return data["can_refill"]
    return None


def get_dessly_balance(api_key, api_secret):
    return dessly_request("GET", "/api/v1/balance", api_key, api_secret)


def create_dessly_order(api_key, api_secret, service_type, service_params, reference):
    body_data = {
        "payment_method": "balance",
        "payment_params": {},
        "reference": reference,
        "service_type": service_type,
        "service_params": service_params,
    }
    return dessly_request(
        "POST", "/api/v1/orders", api_key, api_secret, body=json.dumps(body_data)
    )


def get_dessly_order(api_key, api_secret, order_id):
    return dessly_request("GET", f"/api/v1/orders/{order_id}", api_key, api_secret)


def voucher_codes(details):
    result = details.get("service_result")
    if isinstance(result, dict) and "vouchers" in result:
        rows = result["vouchers"]
    else:
        rows = next(
            (details[k] for k in ("vouchers", "codes", "items") if details.get(k)), []
        )
    codes = {}
    if not isinstance(rows, list):
        return codes, False
    for row in rows:
        serial = ""
        if isinstance(row, dict):
            pin = next(
                (row[k] for k in ("pin", "code", "voucher", "value") if row.get(k)),
                None,
            )
            serial = row.get("serialNumber") or ""
        else:
            pin = row
        if not isinstance(pin, str) or not pin.strip() or not isinstance(serial, str):
            continue
        pin = pin.strip()
        # ЗАЧЕМ: раньше было `$(?:photo|sleep)=` — якорь конца строки убивал проверку.
        if re.search(r"[\r\n]|\$(?:photo|sleep)=", pin + serial, re.IGNORECASE):
            continue
        codes[pin] = pin + (
            f" (серийный номер {serial.strip()})" if serial.strip() else ""
        )
    return codes, len(codes) == len(rows)


def voucher_payload(order, details):
    oid = order["order_id"]
    with db_lock, db._get_connection() as conn:
        expected = conn.execute(
            "SELECT * FROM voucher_expectations WHERE order_id=?", (oid,)
        ).fetchone()
    quantity = expected["quantity"] if expected else 1
    result = details.get("service_result")
    result = result if isinstance(result, dict) else {}
    codes, valid = voucher_codes(details)
    matches = "quantity" not in result or str(result["quantity"]) == str(quantity)
    if expected:
        matches = matches and all(
            k not in result or str(result[k]) == expected[k]
            for k in ("root_id", "variant_id")
        )
    if valid and matches and len(codes) == quantity:
        return "\n".join(f"{n}. {code}" for n, code in enumerate(codes.values(), 1))
    if order.get("status") != "waiting_code":
        db.update_order_status(oid, "waiting_code")
        notify_admin(
            f"⚠️ FunPay {oid}, DesslyHub {order['dessly_order_id']}. "
            f"Уникальных кодов {len(codes)}, ожидалось {quantity}. "
            "Проверьте товар и коды. Бот ждёт полный корректный ответ без новой закупки.",
            parse_mode=None,
        )
        if order.get("chat_id"):
            cardinal_instance.send_message(
                order["chat_id"],
                "Проверяем комплект ваучеров. "
                "Дождитесь всех кодов, повторно платить не нужно.",
            )
    return None


def extract_esim_details(order_details):
    service_result = order_details.get("service_result")
    if not service_result or not isinstance(service_result, dict):
        return None
    lines = []
    for key, value in service_result.items():
        if value is None or value == "":
            continue
        if isinstance(value, (dict, list)):
            value_str = json.dumps(value, ensure_ascii=False)
        else:
            value_str = str(value)
        if re.search(r"\$(?:photo|sleep)=", value_str, re.IGNORECASE):
            continue
        lines.append(f"• <b>{key}:</b> {value_str}")
    return "\n".join(lines) if lines else None


def get_usd_rate():
    if (
        _usd_rate_cache["rate"] is not None
        and (time.time() - _usd_rate_cache["timestamp"]) < 3600
    ):
        return _usd_rate_cache["rate"]
    try:
        resp = requests.get(
            "https://www.cbr-xml-daily.ru/daily_json.js",
            timeout=10,
            allow_redirects=False,
        )
        resp.raise_for_status()
        data = resp.json()
        cbr_rate = data["Valute"]["USD"]["Value"]
        offset = preferences()["offset"] if ready() else USD_RATE_OFFSET_RUB
        rate = round(float(cbr_rate) + offset, 4)
        if not math.isfinite(rate) or rate <= 0:
            raise ValueError("Курс с поправкой должен быть положительным")
        _usd_rate_cache["rate"] = rate
        _usd_rate_cache["timestamp"] = time.time()
        logger.info(
            "Курс USD/RUB обновлён: %s (ЦБ: %s %+.2f ₽)", rate, cbr_rate, offset
        )
        return rate
    except Exception as error:
        logger.error("Не удалось получить курс USD/RUB: %s", type(error).__name__)
        return None


def notify_admin(text, parse_mode="HTML"):
    if not bot or not tg:
        return False
    recipients = config.get("administrators") or list(
        getattr(tg, "authorized_users", {})
    )
    delivered = False
    for uid in recipients:
        try:
            bot.send_message(uid, text, parse_mode=parse_mode)
            delivered = True
        except Exception as error:
            logger.warning(
                "Не удалось отправить уведомление админу %s: %s",
                uid,
                type(error).__name__,
            )
    return delivered


def get_chat_id_by_buyer(cardinal, buyer_username):
    try:
        chat = cardinal.account.get_chat_by_name(buyer_username)
        if chat:
            return chat.id
    except Exception:
        pass
    try:
        for chat in cardinal.account.get_chats():
            if chat.name == buyer_username:
                return chat.id
    except Exception:
        pass
    return None


def get_user_data(chat_id):
    if chat_id not in user_temp_data:
        user_temp_data[chat_id] = {}
    return user_temp_data[chat_id]


def load_settings():
    _migrate_storage()
    if not os.path.exists(CONFIG_FILE):
        save_settings(DEFAULT_CONFIG)
    with open(CONFIG_FILE, encoding="utf-8-sig") as f:
        settings = {**DEFAULT_CONFIG, **json.load(f)}
    for k in (
        "sales_enabled",
        "auto_refund",
        "auto_prices_enabled",
        "stock_sync_enabled",
    ):
        if type(settings[k]) is not bool:
            raise ValueError(k)
    if os.name == "posix":
        os.chmod(CONFIG_FILE, 0o600)
    return settings


def save_settings(settings):
    with db_lock:
        fd, tmp = tempfile.mkstemp(dir=STORAGE_DIR)
        try:
            with os.fdopen(fd, "w", encoding="utf8") as f:
                json.dump(settings, f, indent=4, ensure_ascii=False, allow_nan=False)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, CONFIG_FILE)
        finally:
            if os.path.exists(tmp):
                os.unlink(tmp)


MARKER_RE = re.compile(r"(?im)^[ \t]*ds[ \t]*:[ \t]*([a-z0-9_-]+)[ \t]*\r?$")


def find_lot_by_description(full_description):
    if not full_description:
        return None, None
    marks = {m.casefold() for m in MARKER_RE.findall(full_description)}
    if len(marks) != 1:
        return None, None
    mark = next(iter(marks))
    matches = []
    for candidate in db.get_all_lots(only_active=True):
        marker = str(candidate.get("marker", "")).strip()
        if marker and marker.casefold() == mark:
            matches.append((candidate, marker))
    return matches[0] if len(matches) == 1 else (None, None)


# ---------------------------------------------------------------- HTML-отчёты


def generate_voucher_products_html(products):
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Voucher – продукты</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#f0c040}table{width:100%;border-collapse:collapse;margin-top:20px;font-size:14px}
th{background:#2a2a40;color:#f0c040;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}.id{color:#ffb74d}</style>
</head><body>"""
    html += f"<h1>📦 Voucher – продукты</h1><p>Всего: {len(products)}</p>"
    html += "<table><tr><th>Название</th><th>ID</th></tr>"
    for p in products:
        html += f"<tr><td>{p.get('name', 'Без названия')}</td><td class='id'>{p.get('id')}</td></tr>"
    return html + "</table></body></html>"


def generate_voucher_variations_html(product_data):
    name = product_data.get("name", "Без названия")
    pid = product_data.get("id")
    variations = product_data.get("variations", [])
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Voucher – вариации</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#f0c040}table{width:100%;border-collapse:collapse;margin-top:20px;font-size:14px}
th{background:#2a2a40;color:#f0c040;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}
.price{color:#4caf50;font-weight:bold}.stock{color:#ff9800}.id{color:#ffb74d}</style>
</head><body>"""
    html += (
        f"<h1>📦 Voucher – вариации</h1><p>Продукт: <b>{name}</b> (ID: {pid})</p>"
        f"<p>Всего вариаций: {len(variations)}</p>"
    )
    html += (
        "<table><tr><th>Название</th><th>ID</th><th>Цена (USD)</th>"
        "<th>Наличие</th><th>Регион</th></tr>"
    )
    for v in variations:
        html += (
            f"<tr><td>{v.get('name', 'Без названия')}</td><td class='id'>{v.get('id')}</td>"
            f"<td class='price'>{v.get('price', '?')}</td>"
            f"<td class='stock'>{v.get('stock', '?')}</td><td>{v.get('region', '')}</td></tr>"
        )
    return html + "</table></body></html>"


def generate_games_html(games):
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Mobile Refill – игры</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#4fc3f7}table{width:100%;border-collapse:collapse;margin-top:20px}
th{background:#2a2a40;color:#4fc3f7;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}.id{color:#ffb74d}</style>
</head><body>"""
    html += f"<h1>📱 Mobile Refill – игры</h1><p>Всего игр: {len(games)}</p>"
    html += "<table><tr><th>Название</th><th>ID</th></tr>"
    for g in games:
        html += f"<tr><td>{g.get('name', 'Без названия')}</td><td class='id'>{g.get('id')}</td></tr>"
    return html + "</table></body></html>"


def generate_positions_html(game_name, game_id, positions):
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Mobile Refill – позиции</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#4fc3f7}table{width:100%;border-collapse:collapse;margin-top:20px}
th{background:#2a2a40;color:#4fc3f7;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}
.price{color:#4caf50;font-weight:bold}.id{color:#ffb74d}</style></head><body>"""
    html += (
        f"<h1>📱 Mobile Refill – позиции</h1>"
        f"<p>Игра: <b>{game_name}</b> (ID: {game_id})</p>"
        f"<p>Всего позиций: {len(positions)}</p>"
    )
    html += "<table><tr><th>Название</th><th>ID</th><th>Цена (USD)</th></tr>"
    for p in positions:
        html += (
            f"<tr><td>{p.get('name', 'Без названия')}</td><td class='id'>{p.get('id')}</td>"
            f"<td class='price'>{p.get('price', '?')}</td></tr>"
        )
    return html + "</table></body></html>"


def generate_esim_html_for_catalog(variants):
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>eSIM</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#66bb6a}table{width:100%;border-collapse:collapse;margin-top:20px}
th{background:#2a2a40;color:#66bb6a;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}.id{color:#ffb74d}</style>
</head><body>"""
    html += f"<h1>📱 eSIM</h1><p>Всего: {len(variants)}</p>"
    html += "<table><tr><th>Название</th><th>ID</th></tr>"
    for v in variants:
        html += f"<tr><td>{v.get('name', 'Без названия')}</td><td class='id'>{v.get('id')}</td></tr>"
    return html + "</table></body></html>"


def generate_steam_gift_games_html(games):
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Steam Gift – игры</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#ef5350}table{width:100%;border-collapse:collapse;margin-top:20px}
th{background:#2a2a40;color:#ef5350;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}.id{color:#ffb74d}</style>
</head><body>"""
    html += f"<h1>🎮 Steam Gift – игры</h1><p>Всего игр: {len(games)}</p>"
    html += "<table><tr><th>Название</th><th>app_id</th></tr>"
    for g in games:
        html += f"<tr><td>{g.get('name', 'Без названия')}</td><td class='id'>{g.get('app_id')}</td></tr>"
    return html + "</table></body></html>"


def generate_steam_gift_html(details, app_id):
    game_name = details.get("edition", "Без названия")
    editions = details.get("game", [])
    html = """<!DOCTYPE html><html><head><meta charset="UTF-8"><title>Steam Gift – издания</title>
<style>body{font-family:Arial,sans-serif;background:#1e1e2f;color:#eee;padding:20px}
h1{color:#ef5350}table{width:100%;border-collapse:collapse;margin-top:20px}
th{background:#2a2a40;color:#ef5350;padding:10px;text-align:left}
td{padding:8px;border-bottom:1px solid #333}tr:hover{background:#2a2a40}
.price{color:#4caf50;font-weight:bold}.id{color:#ffb74d}</style></head><body>"""
    html += (
        f"<h1>🎮 Steam Gift – издания</h1>"
        f"<p>Игра: <b>{game_name}</b> (app_id: {app_id})</p>"
        f"<p>Всего изданий: {len(editions)}</p>"
    )
    html += (
        "<table><tr><th>Package ID</th><th>Название</th>"
        "<th>Регион</th><th>Цена (USD)</th></tr>"
    )
    for edition in editions:
        package_id = edition.get("package_id")
        edition_name = edition.get("edition", "")
        regions = edition.get("regions_info", [])
        if not regions:
            html += (
                f"<tr><td class='id'>{package_id}</td><td>{edition_name}</td>"
                f"<td>—</td><td>—</td></tr>"
            )
        else:
            for r in regions:
                html += (
                    f"<tr><td class='id'>{package_id}</td><td>{edition_name}</td>"
                    f"<td>{r.get('region', '?')}</td>"
                    f"<td class='price'>{r.get('price', '?')}</td></tr>"
                )
    return html + "</table></body></html>"


# ---------------------------------------------------------------- цены

CATALOG_SOURCES = {
    "voucher": (get_voucher_product_details, "variations"),
    "mobile_refill": (get_mobile_refill_game_details, "positions"),
    "esim": (get_esim_variant_details, "products"),
}


def _details_cached(service, root_id, cache):
    """ЗАЧЕМ: один запрос на группу (тип, root_id), а не на каждый лот."""
    key = (service, str(root_id))
    if cache is not None and key in cache:
        return cache[key]
    getter, collection = CATALOG_SOURCES[service]
    details = getter(config.get("api_key"), config.get("api_secret"), root_id) or {}
    items = {
        str(i.get("id")): i for i in details.get(collection, []) if isinstance(i, dict)
    }
    if cache is not None:
        cache[key] = items
    return items


def get_lot_price(lot, cache=None):
    api_key = config.get("api_key")
    api_secret = config.get("api_secret")
    if not api_key or not api_secret:
        return None
    st = lot.get("service_type")
    if st in CATALOG_SOURCES:
        items = _details_cached(st, lot.get("service_id"), cache)
        item = items.get(str(lot.get("item_id")))
        if (
            item
            and item.get("available") is not False
            and item.get("is_active") is not False
            and item.get("price") is not None
        ):
            return float(item["price"])
        return None
    if st == "steam_gift":
        lot_region = lot.get("region", "RU")
        search_region = "RU" if str(lot_region).upper() == "UN" else lot_region
        return get_steam_gift_price(
            api_key,
            api_secret,
            lot.get("service_id"),
            lot.get("item_id"),
            search_region,
        )
    if st == "steam_refill":
        if lot.get("steam_mode") == "fixed":
            return float(lot.get("steam_amount_usd") or 0)
        return float(lot.get("steam_price_usd_per_unit") or 0)
    return None


def update_lot_price(lot_id, cache=None):
    with lot_write_lock:
        return _update_lot_price(lot_id, cache)


def service_markup_key(lot):
    service = lot.get("service_type")
    if service == "steam_refill":
        return "steam_refill_markup_percent"
    if (
        service == "mobile_refill"
        and str(lot.get("service_id")) in TELEGRAM_REFILL_SERVICE_IDS
    ):
        return "telegram_markup_percent"
    return None


def calculate_lot_price_rub(lot, settings, cache=None):
    markup_key = service_markup_key(lot)
    override = settings.get(markup_key) if markup_key else None
    steam_per_unit = (
        markup_key == "steam_refill_markup_percent"
        and lot.get("steam_mode") == "per_unit"
    )
    manual = (
        float(lot.get("steam_price_rub_per_unit") or 0)
        if steam_per_unit and override is None
        else None
    )
    base_price_usd = get_lot_price(lot, cache)
    if (
        base_price_usd is None
        or not math.isfinite(base_price_usd)
        or base_price_usd <= 0
    ):
        return None
    rate = (preferences()["price_rate"] if ready() else 0) or get_usd_rate()
    if rate is None or not math.isfinite(rate) or rate <= 0:
        return None
    markup = (
        override
        if override is not None
        else (lot.get("markup_percent") or settings.get("markup_percent", 0.0))
    )
    markup = float(markup)
    if not math.isfinite(markup) or markup < 0:
        return None
    opts = preferences()
    net = net_factor(opts)
    base = Decimal(str(base_price_usd)) * Decimal(str(rate))
    floor = base * (1 + Decimal(str(opts["min_margin"])) / 100) / net
    target = base * (1 + Decimal(str(markup)) / 100) / net
    if manual is not None:
        if not math.isfinite(manual) or manual <= 0 or Decimal(str(manual)) < floor:
            return None
        target = Decimal(str(manual))
    return float(max(target, floor).quantize(Decimal("0.01"), rounding=ROUND_CEILING))


def net_factor(opts):
    result = Decimal(1)
    for k in ("funpay_fee", "fee"):
        v = Decimal(str(opts.get(k, 0)))
        if not v.is_finite() or not 0 <= v < 100:
            raise ValueError("margin")
        result *= 1 - v / 100
    return result


def _update_lot_price(lot_id, cache=None):
    lot = db.get_lot(lot_id)
    if not lot or not lot["active"]:
        return False
    try:
        price_rub = calculate_lot_price_rub(lot, config, cache)
        if price_rub is None or not math.isfinite(price_rub) or price_rub <= 0:
            return False
        lot_fields = cardinal_instance.account.get_lot_fields(int(lot_id))
        check_offer(lot_fields, lot)
        if not operational():
            return False
        if str(getattr(lot_fields, "price", None)) == str(price_rub):
            db.set_current_price(lot_id, price_rub)
            return True
        lot_fields.price = price_rub
        cardinal_instance.account.save_lot(lot_fields)
        db.set_current_price(lot_id, price_rub)
        logger.info("Лот %s: цена обновлена до %s RUB", lot_id, price_rub)
        return True
    except Exception as error:
        detail = (
            "Предложение не найдено, проверьте привязку"
            if "Предложение не найдено" in str(error)
            else type(error).__name__
        )
        logger.error("Ошибка обновления цены лота %s • %s", lot_id, detail)
        return False


def update_all_prices(silent=False):
    global config
    config = load_settings()
    lots = db.get_all_lots(only_active=True)
    success = fail = 0
    failed_ids = []
    if not lots:
        if not silent:
            logger.info("Нет активных лотов для обновления")
        return 0, 0, []
    cache = {}
    for idx, lot in enumerate(lots):
        if monitor_stop.is_set():
            break
        if idx:
            monitor_stop.wait(1.25)
        if update_lot_price(lot["lot_id"], cache):
            success += 1
        else:
            fail += 1
            failed_ids.append(lot["lot_id"])
    if silent:
        logger.info(
            "Фоновое обновление цен: ✅ %s, ❌ %s%s",
            success,
            fail,
            f" (ошибки: {', '.join(failed_ids)})" if failed_ids else "",
        )
    return success, fail, failed_ids


# ---------------------------------------------------------------- финансы


def owner():
    return str(cardinal_instance.account.id)


def preferences():
    with db_lock, db._get_connection() as conn:
        saved = dict(
            conn.execute(
                "SELECT option, value FROM dh_options WHERE owner=?", (owner(),)
            )
        )
    return {
        "price_rate": saved.get("price_rate", 0),
        **{k: saved.get(k, spec[1]) for k, spec in FINANCE_OPTIONS.items()},
    }


def finance_buttons():
    kb = InlineKeyboardMarkup(row_width=2)
    kb.add(
        InlineKeyboardButton("🔔 Порог баланса", callback_data="dh_fin_threshold"),
        InlineKeyboardButton("💱 Поправка ЦБ", callback_data="dh_fin_offset"),
        InlineKeyboardButton("💱 Курс закупки", callback_data="dh_fin_rate"),
        InlineKeyboardButton("💳 Комиссия вывода", callback_data="dh_fin_fee"),
        InlineKeyboardButton("🏦 Комиссия FunPay", callback_data="dh_fin_funpay_fee"),
        InlineKeyboardButton("📉 Мин. маржа", callback_data="dh_fin_min_margin"),
        InlineKeyboardButton("🔙 Меню", callback_data="dh_menu"),
    )
    return kb


def preferences_text():
    opts = preferences()
    threshold = f"{opts['threshold']:g} USD" if opts["threshold"] else "выключено"
    rate = f"{opts['rate']:g} ₽" if opts["rate"] else f"ЦБ {opts['offset']:+g} ₽"
    if opts["rate"] and not opts["price_rate"]:
        rate += f" (учёт) • цены ЦБ {opts['offset']:+g} ₽"
    return (
        f"🔔 Порог {threshold}\n💱 Курс USD {rate} · вывод {opts['fee']:g}%\n"
        f"🏦 FunPay {opts['funpay_fee']:g}% · 📉 мин. маржа {opts['min_margin']:g}%"
    )


def finance_input(message, key, uid):
    if not catalog_is_authorized(message) or message.from_user.id != uid:
        return
    label, _, limit, _ = FINANCE_OPTIONS[key]
    raw = (message.text or "").strip().replace(",", ".")
    if raw.startswith("/"):
        show_main_menu(message.chat.id)
        return
    low = -50 if key == "offset" else 0
    try:
        value = float(raw)
        if not low <= value <= limit:
            raise ValueError
    except ValueError:
        prompt = bot.send_message(
            message.chat.id, f"Введите число от {low} до {limit} или /cancel."
        )
        bot.register_next_step_handler(prompt, finance_input, key, uid)
        return
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO dh_options VALUES (?,?,?)", (owner(), key, value)
        )
        if key == "rate":
            conn.execute(
                "INSERT OR REPLACE INTO dh_options VALUES (?,?,?)",
                (owner(), "price_rate", value),
            )
        if key == "threshold":
            conn.execute("DELETE FROM dh_alert WHERE owner=?", (owner(),))
        conn.commit()
    if key == "offset":
        _usd_rate_cache.update(rate=None, timestamp=0)
    hint = (
        "Проверка каждые 5 минут."
        if key == "threshold"
        else "Изменение действует для новых закупок."
    )
    bot.send_message(
        message.chat.id,
        f"Сохранено. {hint}\n{preferences_text()}",
        reply_markup=finance_buttons(),
    )


def check_balance():
    key, secret = config.get("api_key"), config.get("api_secret")
    threshold = preferences()["threshold"]
    if not key or not secret or not threshold:
        return
    data = get_dessly_balance(key, secret)
    if not isinstance(data, dict):
        return
    try:
        available = Decimal(str(data.get("available_balance")))
    except InvalidOperation:
        return
    if not available.is_finite():
        return
    fingerprint = hashlib.sha256(key.encode()).hexdigest()
    with alert_lock:
        if key != config.get("api_key") or threshold != preferences()["threshold"]:
            return
        with db_lock, db._get_connection() as conn:
            alerted = conn.execute(
                "SELECT 1 FROM dh_alert WHERE owner=? AND fingerprint=?",
                (owner(), fingerprint),
            ).fetchone()
            if available >= Decimal(str(threshold)):
                conn.execute("DELETE FROM dh_alert WHERE owner=?", (owner(),))
                conn.commit()
                return
            if not alerted and notify_admin(
                f"⚠️ Низкий баланс DesslyHub. Доступно {available:.2f} USD, "
                f"порог {threshold:g} USD. Пополните баланс для продолжения закупок.",
                parse_mode=None,
            ):
                conn.execute(
                    "INSERT OR REPLACE INTO dh_alert VALUES (?,?)",
                    (owner(), fingerprint),
                )
                conn.commit()


def refresh_finance_statuses():
    account = cardinal_instance.account
    with db_lock, db._get_connection() as conn:
        ids = [
            r[0]
            for r in conn.execute(
                """SELECT f.oid FROM dh_finance f JOIN orders o ON o.order_id=f.oid
               WHERE f.owner=? AND f.fp_status='PAID'
               AND julianday(o.created_at) >= julianday('now','-35 days')
               ORDER BY o.created_at DESC""",
                (owner(),),
            )
        ]
    for start in range(0, len(ids), 10):
        if monitor_stop.wait(1):
            break
        batch = ids[start : start + 10]
        for order in account.get_orders_by_ids(*batch).values():
            if (
                str(order.id) in batch
                and str(order.seller_id) == owner()
                and order.status != OrderStatuses.PAID
            ):
                with db_lock, db._get_connection() as conn:
                    conn.execute(
                        "UPDATE dh_finance SET fp_status=? WHERE oid=? AND owner=? AND fp_status='PAID'",
                        (order.status.name, str(order.id), owner()),
                    )
                    conn.commit()


def monitor_balance():
    while not monitor_stop.is_set():
        try:
            check_balance()
        except Exception:
            logger.exception("Ошибка проверки доступного баланса DesslyHub")
        monitor_stop.wait(300)


def record_finance(order):
    currency = getattr(order, "currency", None)
    code = str(getattr(currency, "code", currency)).lower()
    opts = preferences()
    rate = opts["rate"] or (get_usd_rate() if code in ("rub", "usd") else None)
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "INSERT OR IGNORE INTO dh_finance VALUES (?,?,?,?,?,?)",
            (
                str(order.id),
                owner(),
                code,
                rate,
                float((1 - net_factor(opts)) * 100),
                "PAID",
            ),
        )
        conn.commit()


def money(value):
    try:
        n = Decimal(str(value))
        if n.is_finite() and n > 0:
            return n
    except InvalidOperation:
        pass
    return None


def profit_report(now=None):
    today = (now or datetime.now(MSK)).astimezone(MSK).date()
    starts = [today, today - timedelta(days=today.weekday()), today.replace(day=1)]
    totals = [[0, Decimal(0), Decimal(0), Decimal(0), 0, 0] for _ in starts]
    with db_lock, db._get_connection() as conn:
        rows = conn.execute(
            """SELECT o.*, f.currency, f.rate, f.fee, f.fp_status
               FROM orders o LEFT JOIN dh_finance f ON o.order_id=f.oid
               WHERE o.status='completed' AND (f.owner=? OR f.owner IS NULL)""",
            (owner(),),
        ).fetchall()
    undated = 0
    for row in rows:
        try:
            stamp = datetime.fromisoformat(
                str(row["completed_at"]).replace("Z", "+00:00")
            )
            day = stamp.astimezone(MSK).date()
        except (ValueError, AttributeError, TypeError):
            undated += 1
            continue
        rate, amount, cost = (
            money(row[k]) for k in ("rate", "funpay_amount", "dessly_cost")
        )
        for start, total in zip(starts, totals):
            if not start <= day <= today:
                continue
            if (
                not rate
                or not amount
                or not cost
                or row["currency"] not in ("rub", "usd")
                or row["fp_status"] not in ("PAID", "CLOSED", "REFUNDED")
            ):
                total[4] += 1
                continue
            gross = amount if row["currency"] == "rub" else amount * rate
            if row["fp_status"] == "REFUNDED":
                gross = Decimal(0)
            total[0] += 1
            total[1] += gross
            total[2] += cost * rate
            total[3] += gross * Decimal(str(row["fee"])) / 100
            total[5] += int(row["fp_status"] == "PAID")
    lines = ["📊 <b>Расчётная прибыль · МСК</b>"]
    for title, start, values in zip(("Сегодня", "Неделя", "Месяц"), starts, totals):
        count, sales, costs, fees, missing, open_count = values
        net = sales - costs - fees
        result = f"{net:+.2f} ₽" if count else "нет расчёта"
        lines.extend(
            [
                "",
                f"<b>{title} с {start:%d.%m} · {result}</b>",
                f"Продажи {sales:.2f} ₽ · закупка {costs:.2f} ₽ · вывод {fees:.2f} ₽",
                f"Учтено {count}, из них ждут подтверждения {open_count}. Пропущено {missing}.",
            ]
        )
    lines += [
        "",
        "По дате выдачи. Полный возврат обнуляет выручку. Частичные возвраты и записи "
        "без курса или стоимости пропущены. Налоги и другие расходы не учтены.",
    ]
    if undated:
        lines.append(f"Без даты за всё время {undated}.")
    return "\n".join(lines)


# ---------------------------------------------------------------- гейт закупки


def purchase_gate(cost_usd, paid, currency, *, count=1, spent=0, balance_count=None):
    """ЗАЧЕМ: без этой проверки рост цены поставщика или курса уводит заказ в убыток."""
    opts = preferences()
    try:
        cost = Decimal(str(cost_usd))
    except InvalidOperation:
        raise ValueError("cost") from None
    if not cost.is_finite() or cost <= 0:
        raise ValueError("cost")
    if (
        str(currency).lower() not in ("usd", "rub")
        or type(count) is not int
        or count < 1
    ):
        raise ValueError("payment")
    total = cost * int(count) + Decimal(str(spent or 0))
    if str(currency).lower() == "usd":
        rate = Decimal(1)
    else:
        raw = opts["price_rate"] or get_usd_rate()
        if not raw:
            raise ValueError("rate")
        rate = Decimal(str(raw))
    net = Decimal(str(paid)) * net_factor(opts)
    if not all(x.is_finite() and x > 0 for x in (rate, net, total)):
        raise ValueError("payment")
    need = total * rate * (1 + Decimal(str(opts["min_margin"])) / 100)
    if net < need:
        raise ValueError("margin")
    data = get_dessly_balance(config["api_key"], config["api_secret"])
    try:
        available = Decimal(str(data.get("available_balance")))
    except (AttributeError, InvalidOperation, TypeError):
        raise ValueError("balance") from None
    if not available.is_finite() or available < cost * int(balance_count or count):
        raise ValueError("balance")


def _gate_single(cardinal, order, chat_id, service, params, lot):
    unit = get_lot_price(lot)
    qty = 1
    if service == "steam_refill":
        unit = params["amount"]
    elif service == "voucher":
        qty = int(params.get("quantity") or 1)
    elif service == "mobile_refill" and not fixed_unit(lot):
        qty = int(order.amount)
    currency = currency_code(order)
    try:
        if unit is None:
            raise ValueError("cost")
        purchase_gate(unit, getattr(order, "sum", 0), currency, count=qty)
    except ValueError as exc:
        reason = GATE_REASONS.get(str(exc), str(exc))
        notify_admin(
            f"⚠️ {order.id} • {reason}. Закупка не отправлена.", parse_mode=None
        )
        cardinal.send_message(
            chat_id,
            "Заказ передан продавцу для проверки. Повторно оплачивать не нужно.",
        )
        return False
    return True


# ---------------------------------------------------------------- диалоги


def save_dialog(chat):
    dialog = pending_dialogs[chat]
    order = dialog["order"]
    payload = {k: v for k, v in dialog.items() if k != "order"}
    payload["buyer_id"] = getattr(order, "buyer_id", None)
    payload["paid_amount"] = getattr(order, "amount", None)
    payload["paid_total"] = getattr(order, "sum", None)
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO dh_dialogs VALUES (?,?,?,?)",
            (
                owner(),
                json.dumps(chat),
                str(order.id),
                json.dumps(payload, ensure_ascii=False),
            ),
        )
        conn.commit()


def forget_dialog(chat):
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "DELETE FROM dh_dialogs WHERE owner=? AND chat=?",
            (owner(), json.dumps(chat)),
        )
        conn.commit()
    pending_dialogs.pop(chat, None)


def dialog_lock(chat):
    # ЗАЧЕМ: users-A-B и users-B-A — одна переписка, лок должен быть один.
    key = str(chat)
    match = re.fullmatch(r"users-(\d+)-(\d+)", key)
    if match:
        a, b = sorted(map(int, match.groups()))
        key = f"users-{a}-{b}"
    return chat_locks[hash(key) % len(chat_locks)]


def restore_dialogs(cardinal, *args):
    if not ready():
        return
    with db_lock, db._get_connection() as conn:
        rows = conn.execute(
            "SELECT * FROM dh_dialogs WHERE owner=?", (owner(),)
        ).fetchall()
    for row in rows:
        chat, oid = json.loads(row["chat"]), row["oid"]
        with dialog_lock(chat):
            if chat in pending_dialogs:
                continue
            if db.already_submitted(oid):
                forget_dialog(chat)
                continue
            try:
                dialog = json.loads(row["payload"])
                order = cardinal.account.get_order(oid)
                if not order:
                    raise ValueError("Нет ответа FunPay")
                if order.status != OrderStatuses.PAID:
                    forget_dialog(chat)
                    continue
                if (
                    str(order.id) != oid
                    or not compatible_chat(order.chat_id, chat, order.buyer_id)
                    or blocked(oid)
                    or str(order.seller_id) != owner()
                    or order.buyer_id != dialog["buyer_id"]
                    or order.amount != dialog["paid_amount"]
                    or (
                        "paid_total" in dialog
                        and dialog["paid_total"] != getattr(order, "sum", None)
                    )
                    or dialog["step"]
                    not in (
                        "mobile_refill_fields",
                        "steam_gift_url",
                        "steam_refill_login",
                    )
                ):
                    raise ValueError("Изменились параметры заказа")
                dialog["order"] = order
                pending_dialogs[chat] = dialog
                if "review" in dialog:
                    show_review(chat, dialog["review"])
                elif dialog["step"] == "mobile_refill_fields":
                    send_next_mr_request(chat)
                elif dialog["step"] == "steam_refill_login":
                    cardinal.send_message(
                        chat, "Продолжаем заказ. Введите логин Steam."
                    )
                else:
                    what = (
                        "ссылку-приглашение"
                        if dialog["gift_type"] == "invite"
                        else "ссылку на профиль"
                    )
                    cardinal.send_message(
                        chat, f"Продолжаем заказ. Отправьте {what} Steam."
                    )
            except Exception:
                logger.warning("Не удалось восстановить диалог %s", oid)
                notify_admin(
                    f"⚠️ Проверьте заказ {oid}. Не удалось восстановить диалог. "
                    "Повторите восстановление в разделе статистики."
                )


def status_changed(cardinal, event):
    if not ready():
        return
    order = event.order
    oid = str(order.id)
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "UPDATE dh_finance SET fp_status=? WHERE oid=? AND owner=?",
            (order.status.name, oid, owner()),
        )
        row = conn.execute(
            "SELECT chat FROM dh_dialogs WHERE owner=? AND oid=?", (owner(), oid)
        ).fetchone()
        if order.status != OrderStatuses.PAID and (
            row
            or oid in _processed_orders
            or conn.execute("SELECT 1 FROM orders WHERE order_id=?", (oid,)).fetchone()
        ):
            conn.execute(
                "INSERT OR REPLACE INTO dh_blocked VALUES(?,?)",
                (oid, order.status.name),
            )
        conn.commit()
    if row and order.status != OrderStatuses.PAID:
        chat = json.loads(row["chat"])
        with dialog_lock(chat):
            current = pending_dialogs.get(chat)
            if not current or str(current["order"].id) == oid:
                forget_dialog(chat)


# ---------------------------------------------------------------- новый заказ


def on_new_order(cardinal, event):
    if not operational():
        return
    try:
        order = event.order
        order_id = order.id
        if order_id in _processed_orders or db.already_submitted(str(order_id)):
            logger.info("Заказ %s уже обрабатывался — пропускаем повторно", order_id)
            return
        full_order = cardinal.account.get_order(order_id)
        if (
            not full_order
            or getattr(full_order, "status", OrderStatuses.PAID) != OrderStatuses.PAID
        ):
            return
        buyer_username = getattr(full_order, "buyer_username", None)
        chat_id = getattr(full_order, "chat_id", None)
        if not chat_id and buyer_username:
            chat_id = get_chat_id_by_buyer(cardinal, buyer_username)
        if not chat_id:
            return
        full_description = getattr(full_order, "full_description", "") or ""
        lot, matched_marker = find_lot_by_description(full_description)
        if not lot:
            logger.debug("Заказ %s: маркер ds: не найден, пропускаем", order_id)
            return
        # ЗАЧЕМ: сверяем раздел заказа с привязкой — иначе скопированный маркер уводит не тот товар.
        node = lot.get("node_id")
        sub = getattr(getattr(full_order, "subcategory", None), "id", None)
        if node and sub and int(node) != int(sub):
            notify_admin(
                f"⚠️ Заказ {order_id}: раздел {sub} не совпадает с привязкой {node}. "
                f"Проверьте маркер ds:{matched_marker}.",
                parse_mode=None,
            )
            cardinal.send_message(chat_id, "Заказ передан продавцу для проверки.")
            return
        if not config.get("sales_enabled", True):
            notify_admin(
                f"⚠️ Заказ {order_id} • закупки выключены. Обработайте вручную."
            )
            cardinal.send_message(
                chat_id, "Автовыдача приостановлена. Заказ передан продавцу."
            )
            return
        verify_binding(full_order, lot, chat_id, order_id)
        with db_lock:
            if order_id in _processed_orders or db.already_submitted(str(order_id)):
                return
            if len(_processed_orders) >= 10000:
                _processed_orders.clear()
            _processed_orders.add(order_id)
        with dialog_lock(chat_id):
            with db_lock, db._get_connection() as conn:
                paused = conn.execute(
                    "SELECT oid FROM dh_dialogs WHERE owner=? AND chat=?",
                    (owner(), json.dumps(chat_id)),
                ).fetchone()
            interactive = ("mobile_refill", "steam_gift", "steam_refill")
            if (
                paused
                and chat_id not in pending_dialogs
                and lot["service_type"] in interactive
            ):
                notify_admin(
                    f"⚠️ {order_id}. В чате есть невосстановленный заказ "
                    f"{paused['oid']}. Проверьте вручную."
                )
                return
            if chat_id in pending_dialogs and str(
                pending_dialogs[chat_id]["order"].id
            ) == str(order_id):
                return
            if chat_id in pending_dialogs and lot["service_type"] in interactive:
                notify_admin(
                    f"⚠️ Заказ {order_id} требует ручной проверки. "
                    "В этом чате уже идёт другой заказ."
                )
                cardinal.send_message(
                    chat_id,
                    "Второй заказ передан продавцу. "
                    "Сначала завершите ввод данных для первого.",
                )
                return
            logger.info(
                "Заказ %s: найден маркер ds:%s, тип=%s",
                order_id,
                matched_marker,
                lot.get("service_type"),
            )
            st = lot.get("service_type")
            quantity = getattr(full_order, "amount", None)
            if type(quantity) is not int or quantity < 1:
                notify_admin(
                    f"Заказ {order_id} • количество не подтверждено, проверьте вручную."
                )
                cardinal.send_message(
                    chat_id, "Количество требует проверки. Заказ передан продавцу."
                )
                return
            if st == "voucher":
                process_voucher_order(cardinal, full_order, lot, chat_id)
            elif st == "mobile_refill":
                process_mobile_refill_order(cardinal, full_order, lot, chat_id)
            elif st == "esim":
                process_esim_order(cardinal, full_order, lot, chat_id)
            elif st == "steam_gift":
                process_steam_gift_order(cardinal, full_order, lot, chat_id)
            elif st == "steam_refill":
                process_steam_refill_order(cardinal, full_order, lot, chat_id)
            else:
                notify_admin(f"⚠️ Неизвестный тип сервиса для заказа {order_id}")
                _refund_or_warn(cardinal, chat_id, order_id)
    except Exception as error:
        if "order_id" in locals():
            _processed_orders.discard(order_id)
        logger.error("Ошибка в обработчике нового заказа: %s", type(error).__name__)


# ---------------------------------------------------------------- серии

from decimal import Decimal as BatchDecimal

_batch_event = threading.Event()
_batch_guard = threading.Lock()


def batch_schema(con):
    con.execute("""CREATE TABLE IF NOT EXISTS fp_series(
        oid TEXT PRIMARY KEY, seller TEXT, total INTEGER, done INTEGER,
        phase TEXT, params TEXT, rid TEXT, spent TEXT, since REAL, reason TEXT)""")
    con.execute("""CREATE TABLE IF NOT EXISTS fp_parts(
        oid TEXT, part INTEGER, rid TEXT UNIQUE, cost TEXT, fingerprint TEXT,
        PRIMARY KEY(oid,part), UNIQUE(oid,fingerprint))""")


def batch_add(con, oid, total, data):
    if type(total) is not int or total < 2:
        raise ValueError("quantity")
    batch_schema(con)
    con.execute(
        "INSERT INTO fp_series VALUES(?,?,?,0,'ready',?,NULL,'0',?,'')",
        (oid, batch_owner(), total, json.dumps(data), time.time()),
    )


def batch_read(oid):
    with db_lock, batch_db() as con:
        return con.execute(
            "SELECT * FROM fp_series WHERE oid=? AND seller=?", (oid, batch_owner())
        ).fetchone()


def batch_move(r, phase, rid=None):
    with db_lock, batch_db() as con:
        return (
            con.execute(
                """UPDATE fp_series SET phase=?,rid=?,since=?
            WHERE oid=? AND done=? AND phase=?""",
                (phase, rid, time.time(), r["oid"], r["done"], r["phase"]),
            ).rowcount
            == 1
        )


def batch_stop(oid, reason):
    r = batch_read(oid)
    if not r or r["phase"] in ("done", "manual"):
        return
    with db_lock, batch_db() as con:
        if not con.execute(
            """UPDATE fp_series SET phase='manual',params='{}',reason=?
            WHERE oid=? AND phase=? AND done=?""",
            (reason, oid, r["phase"], r["done"]),
        ).rowcount:
            return
        batch_parent(con, r, "manual", r["spent"])
        con.commit()
    # ЗАЧЕМ: причина серии должна быть видна в истории заказов.
    with db_lock, db._get_connection() as con:
        con.execute(
            "INSERT OR REPLACE INTO dh_reasons VALUES (?,?)",
            (oid, f"Серия {r['done']}/{r['total']}: {reason}"),
        )
        con.commit()
    batch_alert(
        f"⚠️ #{oid} • выдано {r['done']}/{r['total']} • шаг {r['done'] + 1} "
        f"({r['phase']}) • ID {r['rid'] or 'не получен'}. {reason}. "
        "До сверки не повторяйте закупку и не возвращайте всю сумму."
    )
    try:
        batch_say(
            oid,
            f"#{oid} • Подтверждено {r['done']} из {r['total']}. "
            "Продавец проверит остаток заказа. Повторно платить не нужно.",
        )
    except Exception:
        pass


def batch_tick(oid):
    r = batch_read(oid)
    if not r or r["phase"] in ("manual", "done"):
        return
    if r["phase"] in ("posting", "sending"):
        return batch_stop(oid, "Перезапуск во время отправки")
    data = json.loads(r["params"])
    n = r["done"] + 1
    final = False  # ЗАЧЕМ: без инициализации ветка ready падала UnboundLocalError
    try:
        if not operational():
            return
        if blocked(oid):
            return batch_stop(oid, "Статус FunPay изменился")
        if r["phase"] == "ready":
            if not config.get("sales_enabled", True):
                return
            request = batch_prepare(r, data)
            batch_paid(r, data)
            if (
                not config.get("sales_enabled", True)
                or batch_exit().is_set()
                or not batch_move(r, "posting")
            ):
                return
            response = batch_post(r, data, request, n)
            rid = batch_rid(response)
            if not rid:
                return batch_stop(oid, "Не подтверждено создание у поставщика")
            with db_lock, batch_db() as con:
                if not con.execute(
                    """UPDATE fp_series SET phase='waiting',rid=?,since=?
                    WHERE oid=? AND phase='posting' AND done=?""",
                    (rid, time.time(), oid, r["done"]),
                ).rowcount:
                    return
                con.execute("INSERT INTO dh_claims VALUES(?,?)", (str(rid), oid))
                con.execute(
                    "INSERT INTO fp_parts VALUES(?,?,?,NULL,NULL)", (oid, n, rid)
                )
                con.commit()
        else:
            if time.time() - r["since"] > 3600:
                return batch_stop(oid, "Статус не подтверждён за час")
            response = batch_get(r["rid"])
            if response is None:
                return
            if batch_rid(response) != r["rid"]:
                return batch_stop(oid, "Ответ с другим ID")
            status, cost, payload, fingerprint = batch_result(r, data, response)
            if status == "waiting":
                return
            if status != "completed":
                return batch_stop(oid, "Поставщик не подтвердил выполнение")
            batch_paid(r, data)
            cost = BatchDecimal(str(cost))
            if not cost.is_finite() or cost < 0:
                raise ValueError("cost")
            spent = str(BatchDecimal(r["spent"]) + cost)
            digest = (
                hashlib.sha256(fingerprint.encode()).hexdigest()
                if fingerprint
                else None
            )
            with db_lock, batch_db() as con:
                if not con.execute(
                    """UPDATE fp_series SET phase='sending'
                    WHERE oid=? AND phase='waiting' AND done=?""",
                    (oid, n - 1),
                ).rowcount:
                    return
                con.execute(
                    "UPDATE fp_parts SET cost=?,fingerprint=? WHERE oid=? AND part=?",
                    (str(cost), digest, oid, n),
                )
                con.commit()
            if payload:
                if blocked(oid) or not operational():
                    raise ValueError("payment")
                batch_say(oid, f"#{oid} • {n}/{r['total']}\n{payload}")
            final = n == r["total"]
            with db_lock, batch_db() as con:
                con.execute(
                    """UPDATE fp_series SET done=?,spent=?,phase=?,since=?,
                    params=CASE WHEN ? THEN '{}' ELSE params END WHERE oid=?""",
                    (n, spent, "done" if final else "ready", time.time(), final, oid),
                )
                batch_parent(con, r, "done" if final else "multi", spent)
                con.commit()
    except Exception as exc:
        code = str(exc)
        return batch_stop(
            oid, "Проверить операцию • " + GATE_REASONS.get(code, type(exc).__name__)
        )
    if final:
        try:
            batch_say(oid, f"✅ #{oid} • Выполнено {n}/{n}. Проверьте получение.")
        except Exception:
            batch_alert(f"#{oid} • итоговое сообщение не доставлено")
        batch_alert(f"✅ #{oid} • выполнено {n}/{n}, последний ID {r['rid']}")
    else:
        _batch_event.set()


def batch_loop():
    if not _batch_guard.acquire(False):
        return
    try:
        while not batch_exit().is_set():
            _batch_event.clear()
            try:
                with db_lock, batch_db() as con:
                    batch_schema(con)
                    ids = con.execute(
                        """SELECT oid FROM fp_series WHERE seller=? AND
                        (phase IN ('ready','posting','sending') OR
                        (phase='waiting' AND since<=?)) ORDER BY since""",
                        (batch_owner(), time.time() - 12),
                    ).fetchall()
                    con.commit()
                for row in ids:
                    if batch_exit().is_set():
                        return
                    batch_tick(row[0])
                batch_exit().wait(10)
            except Exception as exc:
                batch_alert("Ошибка обработки серии • " + type(exc).__name__)
                _batch_event.wait(12)
    finally:
        _batch_guard.release()


def batch_db():
    return db._get_connection()


def batch_exit():
    return monitor_stop


def batch_owner():
    return owner()


def batch_alert(text):
    notify_admin("DesslyHub • " + text, parse_mode=None)


def batch_say(oid, text):
    with db_lock, batch_db() as con:
        row = con.execute(
            "SELECT chat_id FROM orders WHERE order_id=?", (oid,)
        ).fetchone()
    if not row:
        raise ValueError("chat")
    if not cardinal_instance.send_message(row[0], text, attempts=1):
        raise ValueError("chat")


def batch_parent(con, r, state, cost):
    final = state == "done"
    con.execute(
        """UPDATE orders SET status=?,dessly_cost=?,completed_at=?,vouchers_sent=?
        WHERE order_id=? AND status='multi'""",
        (
            "completed" if final else state,
            cost,
            datetime.now().isoformat() if final else None,
            int(final),
            r["oid"],
        ),
    )


def batch_paid(r, data):
    o = cardinal_instance.account.get_order(r["oid"])
    lot = db.get_lot(data["lid"])
    verify_binding(o, data.get("binding", lot), data["chat"], r["oid"])
    if not (
        o.status == OrderStatuses.PAID
        and str(o.id) == r["oid"]
        and str(o.seller_id) == owner()
        and compatible_chat(o.chat_id, data["chat"], o.buyer_id)
        and currency_code(o) == data.get("currency")
        and str(o.buyer_id) == data["buyer"]
        and o.amount == r["total"]
        and Decimal(str(o.sum)) == Decimal(data["paid"])
        and lot
        and lot["active"]
        and lot["marker"] == data["marker"]
        and lot["service_type"] == data["kind"]
        and str(lot["item_id"]) == data["item"]
        and str(lot["service_id"]) == data["service"]
        and MARKER_RE.findall(o.full_description or "")
        and data["marker"].casefold()
        in {m.casefold() for m in MARKER_RE.findall(o.full_description or "")}
    ):
        raise ValueError("payment")


def batch_prepare(r, data):
    key, secret = config.get("api_key"), config.get("api_secret")
    if not key or not secret:
        raise ValueError("settings")
    if data["kind"] in ("voucher", "esim"):
        getter = (
            get_voucher_stock if data["kind"] == "voucher" else get_esim_product_stock
        )
        stock = getter(key, secret, data["service"], data["item"])
        if not str(stock).strip().isdigit() or int(stock) < r["total"] - r["done"]:
            raise ValueError("stock")
    lot = db.get_lot(data["lid"])
    unit = get_lot_price(lot) if lot else None
    if unit is None:
        raise ValueError("cost")
    purchase_gate(
        unit,
        data["paid"],
        data.get("currency", "rub"),
        count=r["total"] - r["done"],
        spent=r["spent"],
        balance_count=r["total"] - r["done"],
    )
    return data["body"]


def batch_post(r, data, request, n):
    return create_dessly_order(
        config["api_key"],
        config["api_secret"],
        data["kind"],
        request,
        f"funpay_{r['oid']}_{n}",
    )


def batch_get(rid):
    reply = get_dessly_order(config["api_key"], config["api_secret"], rid)
    if isinstance(reply, dict) and (reply.get("order_status") or reply.get("status")):
        return {"order_id": rid, **reply}
    return reply


def batch_rid(response):
    return str(response.get("order_id") or "") if isinstance(response, dict) else ""


def batch_result(r, data, response):
    status = str(response.get("order_status") or response.get("status") or "").lower()
    kind = data["kind"]
    if status in FAILURE_STATUSES or status in ("refunded", "partial"):
        return "manual", 0, "", ""
    text = pin = ""
    if kind == "voucher":
        items, valid = voucher_codes(response)
        result = response.get("service_result") or {}
        if not items:
            return "waiting", 0, "", ""
        if (
            not valid
            or len(items) != 1
            or str(result.get("quantity", 1)) != "1"
            or any(
                k in result and str(result[k]) != str(data["body"][k])
                for k in ("root_id", "variant_id")
            )
        ):
            raise ValueError("voucher")
        pin, text = next(iter(items.items()))
    if kind == "esim":
        text = pin = extract_esim_details(response) or ""
    # ЗАЧЕМ: без этой ветки фиксированные пополнения навсегда оставались waiting,
    # хотя донат покупателю уже ушёл. Через час заказ падал в manual.
    if kind in ("mobile_refill", "steam_refill"):
        text = "Пополнение отправлено. Проверьте баланс."
    if kind == "steam_gift":
        text = "Проверьте подарок в Steam и примите его."
    if not text:
        return "waiting", 0, "", ""
    if status != "completed":
        return "waiting", 0, "", ""
    if re.search(r"\$(?:photo|sleep)=", text, re.IGNORECASE):
        raise ValueError("payload")
    return "completed", response.get("final_amount") or 0, text, pin


def fixed_unit(lot):
    service = lot["service_type"]
    if service == "mobile_refill":
        fields = lot.get("fields") or {}
        rows = fields.get("fields", []) if isinstance(fields, dict) else []
        return not any(f.get("source") == "order_amount" for f in rows)
    if service == "steam_refill":
        return lot.get("steam_mode", "fixed") == "fixed"
    return service in ("steam_gift", "voucher", "esim")


def start_series(order, chat, lot, params):
    oid = str(order.id)
    currency = currency_code(order)
    data = dict(
        lid=lot["lot_id"],
        marker=lot["marker"],
        kind=lot["service_type"],
        service=str(lot["service_id"]),
        item=str(lot["item_id"]),
        chat=str(chat),
        buyer=str(order.buyer_id),
        paid=str(order.sum),
        binding=lot,
        body=dict(params),
        currency=currency,
    )
    if data["kind"] == "voucher":
        data["body"]["quantity"] = 1
    with db_lock, batch_db() as con:
        if not con.execute(
            "INSERT OR IGNORE INTO dessly_submissions SELECT ? WHERE NOT EXISTS "
            "(SELECT 1 FROM orders WHERE order_id=?)",
            (oid, oid),
        ).rowcount:
            return
        con.execute("DELETE FROM dh_dialogs WHERE oid=?", (oid,))
        con.execute(
            "INSERT INTO orders(order_id,status,service_type,chat_id,created_at,"
            "funpay_amount,owner) VALUES(?,'multi',?,?,?,?,?)",
            (
                oid,
                data["kind"],
                chat,
                datetime.now().isoformat(),
                float(order.sum),
                owner(),
            ),
        )
        batch_add(con, oid, order.amount, data)
        con.commit()
    try:
        record_finance(order)
    except Exception:
        logger.warning("Не получен курс для %s", oid)
    _batch_event.set()


def submit_order(cardinal, order, chat_id, service, params, lot=None):
    if not config.get("sales_enabled", True):
        notify_admin(f"⚠️ Заказ {order.id} • закупки выключены. Запрос не отправлен.")
        cardinal.send_message(
            chat_id, "Автовыдача приостановлена. Свяжитесь с продавцом."
        )
        return
    if not lot or not operational() or blocked(order.id):
        return
    if fixed_unit(lot) and order.amount > 1:
        return start_series(order, chat_id, lot, params)
    oid = str(order.id)
    # ЗАЧЕМ: гейт до reserve_order — иначе заказ останется в review без закупки.
    if lot is not None and not _gate_single(
        cardinal, order, chat_id, service, params, lot
    ):
        return
    voucher = params if service == "voucher" else None
    if not db.reserve_order(oid, service, chat_id, voucher):
        logger.warning("Повторная отправка %s заблокирована", oid)
        return
    if voucher:
        try:
            stock = get_voucher_stock(
                config["api_key"],
                config["api_secret"],
                voucher["root_id"],
                voucher["variant_id"],
            )
            if isinstance(stock, str) and stock.strip().isdigit():
                stock = int(stock)
        except Exception:
            logger.warning("Не удалось получить остаток для %s", oid)
            stock = None
        if type(stock) is not int or stock < voucher["quantity"]:
            available = stock if type(stock) is int and stock >= 0 else "неизвестно"
            notify_admin(
                f"⚠️ {oid}. Нужно ваучеров {voucher['quantity']}, доступно {available}. "
                "Закупка не отправлена. Проверьте остаток и обработайте заказ вручную.",
                parse_mode=None,
            )
            cardinal.send_message(
                chat_id,
                "Наличие всех ваучеров не подтверждено. "
                "Заказ передан продавцу для проверки.",
            )
            return
    try:
        fresh = cardinal.account.get_order(oid)
        verify_binding(fresh, lot, chat_id, oid)
        if (
            fresh.buyer_id != order.buyer_id
            or fresh.sum != order.sum
            or fresh.amount != order.amount
            or currency_code(fresh) != currency_code(order)
            or not config.get("sales_enabled", True)
        ):
            raise ValueError("payment")
    except Exception:
        return hold(oid, "Не подтверждена оплата или привязка перед закупкой")
    try:
        result = create_dessly_order(
            config["api_key"], config["api_secret"], service, params, f"funpay_{oid}"
        )
    except Exception:
        logger.warning("Нет подтверждения создания %s", oid)
        result = None
    if isinstance(result, dict) and result.get("_validation_error"):
        code = result["_validation_error"]
        if re.search(
            r"duplicate|exist|conflict|reference|already", code, re.IGNORECASE
        ):
            result = None
        else:
            db.update_order_status(oid, "failed", vouchers_sent=1)
            notify_admin(
                f"Отказ DesslyHub по {oid} ({service}), код {code}", parse_mode=None
            )
            _refund_or_warn(cardinal, chat_id, oid)
            return
    if not isinstance(result, dict) or not result.get("order_id"):
        notify_admin(
            f"⚠️ {oid} ({service}). Сверьте funpay {oid} в DesslyHub. "
            "Статус неизвестен, повтор и автовозврат остановлены.",
            parse_mode=None,
        )
        cardinal.send_message(
            chat_id,
            "Ответ поставщика не получен. Продавец проверит заказ. "
            "Не оплачивайте его повторно.",
        )
        return
    did = result["order_id"]
    record = dict(
        order_id=oid,
        dessly_order_id=did,
        status="pending",
        chat_id=chat_id,
        service_type=service,
        funpay_amount=getattr(order, "sum", 0) or 0,
        dessly_cost=result.get("final_amount") or 0,
    )
    try:
        db.add_order(record)
    except Exception:
        logger.error("Не удалось сохранить заказ %s, DesslyHub %.80s", oid, did)
        return hold(oid, f"Ошибка записи или повтор ID DesslyHub {str(did)[:80]}")
    try:
        record_finance(order)
    except Exception:
        logger.exception("Не удалось записать курс для %s", oid)
    status = result.get("order_status") or result.get("status")
    if status in FAILURE_STATUSES:
        finish_order(record, result, status)
        return
    if (
        service == "voucher" and status == "completed" and voucher_codes(result)[0]
    ) or (service == "esim" and status == "completed" and extract_esim_details(result)):
        finish_order(record, result, "completed")
        return
    extra = (
        " Проверьте окно подарка в Steam и примите подарок."
        if service == "steam_gift"
        else ""
    )
    cardinal.send_message(
        chat_id, f"Заказ создан. Номер {did}. Ожидайте выполнения." + extra
    )
    notify_admin(f"✅ {service} {oid} создан в DesslyHub, номер {did}", parse_mode=None)


def process_voucher_order(cardinal, order, lot, chat_id):
    if not config.get("api_key") or not config.get("api_secret"):
        notify_admin("❌ Не установлены API ключи DesslyHub!")
        _refund_or_warn(cardinal, chat_id, order.id)
        return
    quantity = getattr(order, "amount", None)
    if type(quantity) is not int or not 1 <= quantity <= 2147483647:
        if db.reserve_order(str(order.id), "voucher", chat_id):
            notify_admin(
                f"⚠️ {order.id}. FunPay не подтвердил количество ваучеров. "
                "Закупка не отправлена. Проверьте заказ вручную."
            )
            cardinal.send_message(
                chat_id,
                "Не удалось проверить количество ваучеров. Заказ передан продавцу.",
            )
        return
    service_params = {
        "root_id": int(lot["service_id"]),
        "variant_id": int(lot["item_id"]),
        "quantity": quantity,
    }
    submit_order(cardinal, order, chat_id, "voucher", service_params, lot)


# ---------------------------------------------------------------- mobile refill


def process_mobile_refill_order(cardinal, order, lot, chat_id):
    fields_config = lot.get("fields")
    if isinstance(fields_config, dict):
        field_list = fields_config.get("fields", [])
        server_list = fields_config.get("servers", [])
    else:
        field_list, server_list = [], []
    server_options = []
    if isinstance(server_list, list):
        for item in server_list:
            if isinstance(item, str):
                server_options.append(item)
            elif isinstance(item, dict):
                k = item.get("key") or item.get("name")
                if k:
                    server_options.append(k)
    elif isinstance(server_list, dict):
        server_options = list(server_list.keys())
    collected_fields = {}
    to_request = []
    for f in field_list:
        key = f.get("key")
        default = f.get("default")
        label = f.get("label") or key
        if f.get("source") == "order_amount":
            amount = getattr(order, "amount", None)
            if type(amount) is not int or amount <= 0:
                logger.warning(
                    "Заказ %s: не удалось подтвердить оплаченное количество", order.id
                )
                cardinal.send_message(
                    chat_id,
                    "Не удалось проверить оплаченное количество. "
                    "Обратитесь к продавцу.",
                )
                return
            collected_fields[key] = str(amount)
        elif default not in (None, ""):
            collected_fields[key] = default
        else:
            hint = ""
            label_lower = f"{key} {label}".lower()
            if server_options and "server" in label_lower:
                hint = "\n\n🌍 Доступные серверы: " + ", ".join(server_options)
            to_request.append(("field", key, label + hint))
    pending_dialogs[chat_id] = {
        "step": "mobile_refill_fields",
        "order": order,
        "lot": lot,
        "to_request": to_request,
        "collected_fields": collected_fields,
        "collected_servers": {},
        "server_options": server_options,
    }
    send_next_mr_request(chat_id)


def show_review(chat, params):
    d = pending_dialogs[chat]
    order, lot = d["order"], d["lot"]
    d["review_sent"] = False
    d["review"] = params
    save_dialog(chat)
    title = lot.get("lot_title") or lot.get("game_name") or "Пополнение"
    lines = [f"📋 Заказ #{order.id} • Проверьте данные", title]
    if fixed_unit(lot) and order.amount > 1:
        lines.append(
            f"Будет {order.amount} отдельных покупок на одни реквизиты. "
            "Проверьте возможность повторного получения."
        )
    if d["step"] == "steam_refill_login":
        cur = {"5": "RUB", "18": "UAH", "37": "KZT", "USD": "USD"}.get(
            str(lot.get("steam_currency_id"))
        )
        if lot.get("steam_mode") == "per_unit" and cur:
            lines.append(f"Пополнение Steam — {order.amount} {cur}")
        lines.extend(
            [
                f"Сумма за один запрос — {params['amount']:.2f} USD",
                f"Логин Steam — {params['username']}",
            ]
        )
    elif d["step"] == "steam_gift_url":
        lines.append(f"Регион Steam — {params['region']}")
        lines.append(
            "Ссылка-приглашение — " + params["invite_url"]
            if "invite_url" in params
            else "Профиль Steam — " + params["profile_url"]
        )
    else:
        labels = {
            f["key"]: f.get("label") or f["key"]
            for f in (lot.get("fields") or {}).get("fields", [])
        }
        for part in ("fields", "servers"):
            for key, value in params.get(part, {}).items():
                lines.append(f"{labels.get(key, key)} — {value}")
    lines.extend(
        [
            "",
            "Если всё верно, отправьте + для оформления заказа.",
            "Если ошиблись, отправьте - для повторного ввода.",
        ]
    )
    sent = cardinal_instance.send_message(chat, "\n".join(lines))
    if not sent:
        notify_admin(
            f"⚠️ {order.id} • Не подтверждена доставка сводки. Закупка не запущена."
        )
        return
    d["review_sent"] = True
    save_dialog(chat)
    if isinstance(sent, list):
        mid = getattr(sent[-1], "id", None)
        if isinstance(mid, int) and mid > 0:
            d["last_id"] = max(d.get("last_id", 0), mid)
            save_dialog(chat)


def reset_answers(cardinal, chat, d):
    d.pop("review", None)
    order, lot = d["order"], d["lot"]
    if d["step"] == "mobile_refill_fields":
        process_mobile_refill_order(cardinal, order, lot, chat)
        current = pending_dialogs.get(chat)
        if current:
            current["seen_ids"] = d.get("seen_ids", [])
            current["last_id"] = max(current.get("last_id", 0), d.get("last_id", 0))
            save_dialog(chat)
    else:
        save_dialog(chat)
        if d["step"] == "steam_refill_login":
            cardinal.send_message(chat, "Введите логин Steam заново.")
        else:
            kind = (
                "ссылку-приглашение"
                if d["gift_type"] == "invite"
                else "ссылку на профиль"
            )
            cardinal.send_message(chat, f"Отправьте {kind} Steam заново.")


def confirm_purchase(cardinal, chat, d):
    old = d["order"]
    oid = str(old.id)
    if db.already_submitted(oid):
        forget_dialog(chat)
        return
    try:
        fresh = cardinal.account.get_order(oid)
    except Exception:
        fresh = None
    if not fresh:
        cardinal.send_message(chat, "Не удалось проверить оплату. Повторите + позже.")
        return
    if fresh.status != OrderStatuses.PAID:
        forget_dialog(chat)
        cardinal.send_message(
            chat, "Заказ уже не ожидает выполнения. Закупка не отправлена."
        )
        return
    lot = d["lot"]
    service = {
        "mobile_refill_fields": "mobile_refill",
        "steam_gift_url": "steam_gift",
        "steam_refill_login": "steam_refill",
    }[d["step"]]
    valid = (
        str(fresh.id) == oid
        and str(fresh.seller_id) == owner()
        and compatible_chat(fresh.chat_id, chat, fresh.buyer_id)
        and currency_code(fresh) == currency_code(old)
        and fresh.buyer_id == old.buyer_id
        and fresh.amount == old.amount
        and getattr(fresh, "sum", None) == getattr(old, "sum", None)
    )
    if lot.get("lot_id"):
        actual = db.get_lot(lot["lot_id"])
        marker = str(lot.get("marker") or "")
        marks = {m.casefold() for m in MARKER_RE.findall(fresh.full_description or "")}
        valid = (
            valid
            and actual
            and actual["active"]
            and marker
            and marker.casefold() in marks
            and all(
                actual.get(k) == lot.get(k)
                for k in (
                    "marker",
                    "service_type",
                    "item_id",
                    "service_id",
                    "region",
                    "steam_gift_type",
                    "steam_mode",
                    "steam_currency_id",
                    "steam_price_usd_per_unit",
                    "steam_amount_usd",
                    "fields",
                )
            )
        )
    if not valid or not config.get("api_key") or not config.get("api_secret"):
        notify_admin(
            f"⚠️ {oid} • Проверьте оплату, ключи и привязку. Заказ не отправлен."
        )
        cardinal.send_message(chat, "Не удалось сверить заказ. Свяжитесь с продавцом.")
        return
    if not config.get("sales_enabled", True):
        cardinal.send_message(chat, "Автовыдача приостановлена. Подтвердите позже.")
        return
    params = d["review"]
    try:
        submit_order(cardinal, fresh, chat, service, params, lot)
    finally:
        if db.already_submitted(oid) and pending_dialogs.get(chat) is d:
            forget_dialog(chat)


def send_next_mr_request(chat_id):
    dialog = pending_dialogs.get(chat_id)
    if not dialog:
        return
    remaining = dialog["to_request"]
    if not remaining:
        do_create_mobile_refill_order(
            cardinal_instance,
            dialog["order"],
            dialog["lot"],
            dialog["collected_fields"],
            dialog["collected_servers"],
            chat_id,
        )
        return
    save_dialog(chat_id)
    item_type, key, label = remaining[0]
    if not dialog["collected_fields"] and not dialog["collected_servers"]:
        message_text = (
            f"🙏 Спасибо за покупку!\n\nДля оформления заказа отправьте {label}:"
        )
    else:
        message_text = f"Для оформления заказа отправьте {label}:"
    try:
        cardinal_instance.send_message(chat_id, message_text)
    except Exception as error:
        logger.error(
            "Не удалось отправить сообщение покупателю: %s", type(error).__name__
        )


def private_chat_keys(account, value, buyer):
    """Сопоставляем числовое событие с личным узлом его аутентифицированного автора."""
    keys = {value, str(value)}
    if str(value).isdigit():
        keys.add(int(value))
    seller = getattr(account, "id", None)
    if (
        str(seller).isdigit()
        and str(buyer).isdigit()
        and int(buyer) > 0
        and int(seller) != int(buyer)
    ):
        keys.update((f"users-{seller}-{buyer}", f"users-{buyer}-{seller}"))
    return keys


def handle_new_message(cardinal, event):
    if not ready():
        return
    m = event.message
    if not m or not getattr(m, "author_id", None):
        return
    matches = [
        key
        for key, d in pending_dialogs.copy().items()
        if str(getattr(d.get("order"), "buyer_id", None)) == str(m.author_id)
        and compatible_chat(key, m.chat_id, m.author_id)
    ]
    if len(matches) != 1:
        if matches:
            logger.warning(
                "Несколько диалогов Dessly для одного чата. Проверьте заказы вручную."
            )
        return
    chat = matches[0]
    with dialog_lock(chat):
        _handle_new_message(cardinal, event, chat)


def _handle_new_message(cardinal, event, chat_id):
    message = event.message
    if not message or not message.text:
        return
    if message.type != MessageTypes.NON_SYSTEM:
        return
    if message.author_id == cardinal.account.id:
        return
    if message.text.startswith("/"):
        return
    if chat_id not in pending_dialogs:
        return
    dialog = pending_dialogs[chat_id]
    buyer = getattr(dialog["order"], "buyer_id", None)
    if buyer is None or str(buyer) != str(message.author_id):
        return
    if getattr(message, "id", None) is None:
        return
    msg_key = (chat_id, message.id)
    if msg_key in _processed_messages:
        return
    if len(_processed_messages) >= 5000:
        _processed_messages.clear()
    _processed_messages.add(msg_key)
    if chat_id != message.chat_id:
        logger.info(
            "Заказ %s • ответ сопоставлен по ID продавца и покупателя",
            dialog["order"].id,
        )
    mid = getattr(message, "id", None)
    if mid is not None and mid in dialog.get("seen_ids", []):
        return
    if mid is not None:
        dialog["seen_ids"] = (dialog.get("seen_ids", []) + [mid])[-50:]
    if isinstance(mid, int) and mid > 0:
        if mid <= dialog.get("last_id", 0):
            return
        dialog["last_id"] = mid
    text = message.text.strip()
    step = dialog.get("step")
    if text == "-":
        reset_answers(cardinal, chat_id, dialog)
        return
    if "review" in dialog:
        if text == "+" and dialog.get("review_sent", False):
            confirm_purchase(cardinal, chat_id, dialog)
        else:
            show_review(chat_id, dialog["review"])
        return
    if text == "+" or not text or len(text) > 512 or "\n" in text or "\r" in text:
        cardinal.send_message(
            chat_id,
            "Сначала отправьте запрошенное значение одной строкой. "
            "Для повторного ввода отправьте -.",
        )
        return
    if step == "mobile_refill_fields":
        item_type, key, label = dialog["to_request"].pop(0)
        value = message.text.strip()
        if value.startswith(("http://", "https://")):
            cardinal.send_message(
                chat_id,
                f"⚠️ Похоже, вы отправили ссылку. Для поля «{label}» "
                f"нужно другое значение. Попробуйте ещё раз:",
            )
            dialog["to_request"].insert(0, (item_type, key, label))
            return
        if item_type == "field":
            dialog["collected_fields"][key] = value
        else:
            dialog["collected_servers"][key] = value
        send_next_mr_request(chat_id)
    elif step == "steam_gift_url":
        gift_type = dialog.get("gift_type")
        url = message.text.strip()
        if not url.startswith(("http://", "https://")):
            cardinal.send_message(chat_id, "❌ Введите корректный URL.")
            return
        package_id = dialog.get("package_id")
        region = dialog.get("region")
        order = dialog.get("order")
        if not config.get("api_key") or not config.get("api_secret"):
            notify_admin("❌ Не установлены API ключи DesslyHub!")
            _refund_or_warn(cardinal, chat_id, order.id)
            forget_dialog(chat_id)
            return
        try:
            package_id_str = str(int(package_id))
        except (TypeError, ValueError):
            notify_admin(
                f"❌ Steam Gift заказ {order.id}: package_id='{package_id}' "
                f"не является числом — заказ не создан"
            )
            cardinal.send_message(
                chat_id,
                "❌ Ошибка конфигурации лота: package_id должен "
                "быть числом. Обратитесь к продавцу.",
            )
            _refund_or_warn(cardinal, chat_id, order.id)
            forget_dialog(chat_id)
            return
        api_region = "RU" if str(region).upper() == "UN" else str(region)
        service_params = {"package_id": package_id_str, "region": api_region}
        if gift_type == "invite":
            service_params["invite_url"] = url
        else:
            service_params["profile_url"] = url
        show_review(chat_id, service_params)
    elif step == "steam_refill_login":
        username = message.text.strip()
        amount_usd = dialog.get("amount_usd")
        order = dialog.get("order")
        api_key = config.get("api_key")
        api_secret = config.get("api_secret")
        if not api_key or not api_secret:
            notify_admin("❌ Не установлены API ключи DesslyHub!")
            _refund_or_warn(cardinal, chat_id, order.id)
            forget_dialog(chat_id)
            return
        attempts = int(dialog.get("login_attempts", 0)) + 1
        if attempts > STEAM_LOGIN_MAX_ATTEMPTS:
            cardinal.send_message(
                chat_id,
                f"❌ Превышено число попыток "
                f"({STEAM_LOGIN_MAX_ATTEMPTS}) ввода логина Steam.\n"
                "Пожалуйста, свяжитесь с продавцом.",
            )
            notify_admin(
                f"❌ Steam Refill заказ {order.id}: превышено число попыток ввода логина"
            )
            forget_dialog(chat_id)
            if config.get("auto_refund", True):
                _refund_or_warn(cardinal, chat_id, order.id)
            return
        dialog["login_attempts"] = attempts
        save_dialog(chat_id)
        try:
            can_refill = check_steam_login(api_key, api_secret, username)
        except Exception as error:
            logger.error("Ошибка проверки Steam логина: %s", type(error).__name__)
            can_refill = None
        if can_refill is None:
            dialog["login_attempts"] = attempts - 1
            save_dialog(chat_id)
            notify_admin(
                f"⚠️ {order.id}. Проверка логина Steam недоступна, пополнение не запущено."
            )
            cardinal.send_message(
                chat_id, "Проверка Steam недоступна. Повторите ввод логина позже."
            )
            return
        if not can_refill:
            cardinal.send_message(
                chat_id,
                "❌ Логин Steam не прошёл проверку. Убедитесь, что логин "
                "введён верно и аккаунт доступен для пополнения.\n\n"
                f"Попытка {attempts}/{STEAM_LOGIN_MAX_ATTEMPTS}. "
                "Введите ваш Steam логин ещё раз:",
            )
            return
        dialog["login_attempts"] = attempts - 1
        show_review(chat_id, {"username": username, "amount": amount_usd})


def do_create_mobile_refill_order(cardinal, order, lot, fields, servers, chat_id):
    if not config.get("api_key") or not config.get("api_secret"):
        notify_admin("❌ Не установлены API ключи DesslyHub!")
        forget_dialog(chat_id)
        _refund_or_warn(cardinal, chat_id, order.id)
        return
    service_params = {"position": _to_int_or_str(lot.get("item_id"))}
    if fields:
        service_params["fields"] = fields
    if servers:
        service_params["servers"] = servers
    show_review(chat_id, service_params)


def process_esim_order(cardinal, order, lot, chat_id):
    if not config.get("api_key") or not config.get("api_secret"):
        notify_admin("❌ Не установлены API ключи DesslyHub!")
        _refund_or_warn(cardinal, chat_id, order.id)
        return
    service_params = {
        "variant_id": _to_int_or_str(lot.get("service_id")),
        "product_id": _to_int_or_str(lot.get("item_id")),
    }
    submit_order(cardinal, order, chat_id, "esim", service_params, lot)


def process_steam_gift_order(cardinal, order, lot, chat_id):
    gift_type = lot.get("steam_gift_type", "invite")
    pending_dialogs[chat_id] = {
        "step": "steam_gift_url",
        "order": order,
        "lot": lot,
        "gift_type": gift_type,
        "package_id": lot.get("item_id"),
        "region": lot.get("region", "RU"),
    }
    save_dialog(chat_id)
    if gift_type == "invite":
        cardinal.send_message(chat_id, "🎁 Введите ссылку-приглашение (invite_url):")
    else:
        cardinal.send_message(
            chat_id, "👤 Введите ссылку на профиль Steam (profile_url):"
        )


def process_steam_refill_order(cardinal, order, lot, chat_id):
    mode = lot.get("steam_mode", "fixed")
    try:
        if mode == "fixed":
            raw_amount = float(lot.get("steam_amount_usd") or 0)
        else:
            quantity = getattr(order, "amount", None)
            unit_price = float(lot.get("steam_price_usd_per_unit") or 0)
            if type(quantity) is not int or quantity <= 0:
                raise ValueError("invalid paid quantity")
            settings = lot.get("fields")
            minimum = (
                settings.get("minimum_order_units", 1)
                if isinstance(settings, dict)
                else 1
            )
            if type(minimum) is not int or minimum <= 0:
                raise ValueError("invalid minimum order units")
            if quantity < minimum:
                cardinal.send_message(
                    chat_id,
                    f"Минимальное количество для этого пополнения — "
                    f"{minimum}. Заказ передан продавцу для проверки.",
                )
                notify_admin(
                    f"Steam Refill {order.id}: оплачено {quantity}, минимум {minimum}."
                )
                return
            raw_amount = quantity * unit_price
        if not math.isfinite(raw_amount) or raw_amount <= 0:
            raise ValueError("invalid top-up amount")
        amount_usd = round(raw_amount, 2)
        if amount_usd < 0.01:
            raise ValueError("top-up is below DesslyHub minimum")
    except (TypeError, ValueError, OverflowError) as error:
        logger.warning("Steam Refill %s: %s", order.id, error)
        cardinal.send_message(
            chat_id,
            "Не удалось рассчитать сумму пополнения. "
            "Заказ передан продавцу для проверки.",
        )
        notify_admin(f"Steam Refill {order.id}: проверьте сумму или количество.")
        return
    pending_dialogs[chat_id] = {
        "step": "steam_refill_login",
        "order": order,
        "lot": lot,
        "amount_usd": amount_usd,
        "login_attempts": 0,
    }
    save_dialog(chat_id)
    cardinal.send_message(chat_id, "Введите ваш Steam логин:")


# ---------------------------------------------------------------- выдача


def finish_order(order, details, status):
    """ЗАЧЕМ: раньше защита была только у ваучеров — esim/steam/mobile могли выдать дважды."""
    oid = order["order_id"]
    with delivery_lock, db_lock, db._get_connection() as conn:
        row = conn.execute("SELECT * FROM orders WHERE order_id=?", (oid,)).fetchone()
        if (
            not row
            or row["owner"] not in (None, owner())
            or not operational()
            or blocked(oid)
            or row["vouchers_sent"]
            or row["delivering"]
        ):
            return
        if (
            conn.execute(
                "UPDATE orders SET delivering=1 WHERE order_id=? "
                "AND vouchers_sent=0 AND delivering=0",
                (oid,),
            ).rowcount
            != 1
        ):
            return
        conn.commit()
        current = dict(row)
    try:
        _finish_order(current, details, status)
    finally:
        with db_lock, db._get_connection() as conn:
            conn.execute("UPDATE orders SET delivering=0 WHERE order_id=?", (oid,))
            conn.commit()


def _finish_order(order, details, status):
    oid, did = order["order_id"], order["dessly_order_id"]
    service = order["service_type"]
    chat = order.get("chat_id")
    if status in FAILURE_STATUSES:
        reason = str(details.get("error_code") or status)[:80]
        notify_admin(
            f"❌ {service} {oid}, DesslyHub {did}. Причина {reason}. "
            "Проверьте списание и возврат на FunPay вручную.",
            parse_mode=None,
        )
        db.update_order_status(oid, status, vouchers_sent=1)
        with db_lock, db._get_connection() as conn:
            conn.execute("DELETE FROM voucher_expectations WHERE order_id=?", (oid,))
            conn.commit()
        if chat:
            cardinal_instance.send_message(
                chat,
                "Поставщик не выполнил заказ. "
                "Свяжитесь с продавцом для проверки возврата.",
            )
        return
    fresh = cardinal_instance.account.get_order(oid)
    if not fresh:
        return
    if (
        str(fresh.id) != str(oid)
        or str(fresh.seller_id) != owner()
        or fresh.status != OrderStatuses.PAID
        or not compatible_chat(fresh.chat_id, chat, fresh.buyer_id)
        or Decimal(str(fresh.sum)) != Decimal(str(order.get("funpay_amount")))
        or str(details.get("order_id", did)) != str(did)
        or blocked(oid)
    ):
        return hold(oid, "Проверка заказа перед выдачей не пройдена")
    payload = ""
    if service == "voucher":
        payload = voucher_payload(order, details)
        if not payload:
            return
    elif service == "esim":
        payload = extract_esim_details(details)
    elif service == "steam_gift":
        payload = "Проверьте окно с подарком в Steam и примите его."
    elif service in ("mobile_refill", "steam_refill"):
        # ЗАЧЕМ: раньше для этих типов уходило пустое сообщение «Заказ выполнен».
        payload = "Пополнение отправлено. Проверьте баланс."
    if not payload:
        if order.get("status") != "waiting_code":
            db.update_order_status(oid, "waiting_code")
            notify_admin(
                f"⚠️ {oid}, DesslyHub {did}. Заказ выполнен без данных выдачи. "
                "Проверьте заказ. Бот продолжит запрашивать данные."
            )
        return
    msg = f"✅ Заказ выполнен! Номер {did}\n\n{payload}\n\nПодтвердите получение на FunPay. Спасибо!"
    if not operational() or blocked(oid):
        return
    if re.search(r"\$(?:photo|sleep)=", msg, re.IGNORECASE):
        return hold(oid, "Недопустимый формат ответа")
    with db_lock, db._get_connection() as conn:
        if not conn.execute(
            "INSERT OR IGNORE INTO dh_blocked VALUES(?, 'sending')", (oid,)
        ).rowcount:
            return
    try:
        if not cardinal_instance.send_message(chat, msg, attempts=1):
            raise RuntimeError()
    except Exception:
        return hold(oid, "Доставка сообщения не подтверждена, проверьте чат")
    db.update_order_status(
        oid,
        "completed",
        vouchers_sent=1,
        dessly_cost=details.get("final_amount") or order.get("dessly_cost") or 0,
        completed_at=details.get("completed_at") or datetime.now().isoformat(),
    )
    with db_lock, db._get_connection() as conn:
        conn.execute("DELETE FROM dh_blocked WHERE oid=? AND reason='sending'", (oid,))
        conn.execute("DELETE FROM voucher_expectations WHERE order_id=?", (oid,))
        conn.commit()
    notify_admin(f"✅ Заказ {oid} выполнен (DesslyHub {did})")


def poll_orders():
    if not config.get("api_key") or not config.get("api_secret"):
        return
    for order in db.get_all_orders():
        if monitor_stop.is_set():
            return
        did = order.get("dessly_order_id")
        if (
            not did
            or order.get("owner") not in (None, owner())
            or order.get("vouchers_sent")
            or blocked(order["order_id"])
            or order.get("status") in FAILURE_STATUSES | {"completed"}
        ):
            continue
        try:
            details = get_dessly_order(config["api_key"], config["api_secret"], did)
            if not isinstance(details, dict):
                continue
            if details.get("order_id") is not None and str(details["order_id"]) != str(
                did
            ):
                logger.error("Несовпадение ID в ответе DesslyHub для %s", did)
                continue
            status = details.get("order_status") or details.get("status")
            if status in FAILURE_STATUSES or status == "completed":
                finish_order(order, details, status)
            elif str(status).lower() in (
                "partial",
                "refunded",
                "cancelled",
                "canceled",
            ):
                hold(order["order_id"], "Требуется сверка статуса поставщика")
            elif status and status != order["status"]:
                db.update_order_status(order["order_id"], status)
        except Exception:
            logger.exception("Ошибка проверки заказа %s", order["order_id"])


def check_order_statuses():
    # ЗАЧЕМ: раньше был while True + time.sleep — поток жил после выгрузки плагина.
    while not monitor_stop.wait(60):
        try:
            poll_orders()
        except Exception:
            logger.exception("Ошибка фоновой проверки заказов")


# ---------------------------------------------------------------- фоновые потоки


def background_price_updater():
    global config
    while True:
        config = load_settings()
        interval = max(60, int(config.get("price_update_interval", 7200) or 7200))
        if monitor_stop.wait(interval):
            return
        if not config.get("auto_prices_enabled", True):
            continue
        logger.info("Запуск фонового обновления цен...")
        success, fail, failed_ids = update_all_prices(silent=True)
        if fail > 0:
            msg = (
                f"💹 <b>Фоновое обновление цен</b>\n\n"
                f"✅ Успешно: {success}\n❌ Ошибок: {fail}"
            )
            if failed_ids:
                msg += "\n\n⚠️ ID с ошибкой:\n" + "\n".join(
                    f"  • <code>{lid}</code>" for lid in failed_ids[:10]
                )
                if len(failed_ids) > 10:
                    msg += f"\n  • ...и ещё {len(failed_ids) - 10}"
            notify_admin(msg)


def game_topup(entry):
    return (
        entry.get("service_type") == "mobile_refill"
        and str(entry.get("service_id")) not in TELEGRAM_REFILL_SERVICE_IDS
    )


def supplier_amount(entry, item):
    raw = item.get("stock")
    if item.get("available") is False or item.get("is_active") is False:
        return 0
    if game_topup(entry) and (raw is None or str(raw).strip() == ""):
        return INFINITE
    if not str(raw).strip().isdigit():
        return None
    count = int(raw)
    return INFINITE if game_topup(entry) and count else count


def sync_stock_visibility(settings):
    if not _sync_lock.acquire(False):
        return "Сверка уже идёт."
    try:
        return _run_stock_sync(settings)
    finally:
        _sync_lock.release()


def _run_stock_sync(settings):
    checked = changed = errors = skipped = 0
    key, secret = settings.get("api_key"), settings.get("api_secret")
    if not key or not secret or not settings.get("stock_sync_enabled", True):
        return
    account = cardinal_instance.account
    if not getattr(account, "is_initiated", False) or getattr(
        cardinal_instance, "account_paused", False
    ):
        return
    account_id = str(account.id)
    with db_lock, db._get_connection() as conn:
        hidden = {
            row["lot_id"]
            for row in conn.execute(
                "SELECT lot_id FROM stock_hidden_lots WHERE account_id = ?",
                (account_id,),
            )
        }
    cached_stock = {}
    for entry in db.get_all_lots(only_active=True):
        lot_id = str(entry["lot_id"])
        try:
            service = entry["service_type"]
            if service not in CATALOG_SOURCES or (
                service == "mobile_refill" and not game_topup(entry)
            ):
                continue
            root_id = str(entry["service_id"])
            cache_key = (service, root_id)
            if cache_key not in cached_stock:
                get_details, collection = CATALOG_SOURCES[service]
                details = get_details(key, secret, root_id)
                cached_stock[cache_key] = {
                    str(item["id"]): item
                    for item in (details or {}).get(collection, [])
                    if isinstance(item, dict) and "id" in item
                }
            item = cached_stock[cache_key].get(str(entry["item_id"]))
            if item is None:
                skipped += 1
                continue
            stock = supplier_amount(entry, item)
            if stock is None:
                skipped += 1
                continue
            if monitor_stop.is_set():
                break
            monitor_stop.wait(0.45)
            with lot_write_lock:
                current = db.get_lot(lot_id)
                if (
                    not current
                    or not current["active"]
                    or any(
                        str(current[field]) != str(entry[field])
                        for field in ("service_type", "service_id", "item_id")
                    )
                ):
                    continue
                fields = account.get_lot_fields(int(lot_id))
                marker = current.get("marker")
                marks = {
                    m.casefold() for m in MARKER_RE.findall(fields.description_ru or "")
                }
                check_offer(fields, current)
                if not operational():
                    break
                if not marker or fields.auto_delivery or marker.casefold() not in marks:
                    continue
                checked += 1
                if stock == 0:
                    if not fields.active:
                        continue
                    # Intent пишем ДО запроса, чтобы рестарт мог восстановиться.
                    with db_lock, db._get_connection() as conn:
                        conn.execute(
                            "INSERT OR IGNORE INTO stock_hidden_lots VALUES (?,?)",
                            (account_id, lot_id),
                        )
                        conn.commit()
                    fields.active = False
                    account.save_lot(fields)
                    changed += 1
                    logger.info("Лот %s скрыт: остаток DesslyHub равен 0", lot_id)
                else:
                    restore = (
                        lot_id in hidden
                        and not fields.active
                        and not fields.deactivate_after_sale
                    )
                    update = fields.amount is not None and fields.amount != stock
                    if update:
                        fields.amount = stock
                    if restore:
                        fields.active = True
                    if update or restore:
                        account.save_lot(fields)
                        changed += 1
                    if lot_id not in hidden:
                        continue
                    with db_lock, db._get_connection() as conn:
                        conn.execute(
                            "DELETE FROM stock_hidden_lots WHERE account_id=? AND lot_id=?",
                            (account_id, lot_id),
                        )
                        conn.commit()
        except Exception as error:
            errors += 1
            logger.warning(
                "Ошибка синхронизации остатка лота %s: %s", lot_id, type(error).__name__
            )
    return (
        f"📦 Остатки • проверено {checked} • изменено {changed} • "
        f"без данных {skipped} • ошибок {errors}"
    )


def background_stock_checker():
    while not monitor_stop.is_set():
        started = time.monotonic()
        interval = 3600
        try:
            settings = load_settings()
            interval = max(60, int(settings.get("stock_check_interval", 3600) or 3600))
            sync_stock_visibility(settings)
        except Exception as error:
            logger.warning("Ошибка фоновой проверки остатков: %s", type(error).__name__)
        monitor_stop.wait(max(1, interval - (time.monotonic() - started)))


def background_status_checker():
    check_order_statuses()


# ---------------------------------------------------------------- каталог лотов

LOT_THEMES = {
    "cherry": ("🍒", "🔥"),
    "yellow": ("💛", "⚡"),
    "green": ("💚", "🌿"),
    "blue": ("💙", "❄️"),
    "amber": ("🟠", "☀️"),
    "violet": ("💜", "🔮"),
    "pink": ("🩷", "🌸"),
    "aqua": ("🩵", "🌊"),
    "lime": ("🍋", "⭐"),
    "forest": ("🍀", "🌲"),
    "pearl": ("🤍", "💎"),
    "night": ("🖤", "🌙"),
    "sunset": ("🌅", "🍊"),
    "arcade": ("🎮", "👾"),
    "cosmic": ("🚀", "🪐"),
}
LOT_TEXT_FIELDS = (
    "fields[summary][ru]",
    "fields[summary][en]",
    "fields[desc][ru]",
    "fields[desc][en]",
    "fields[payment_msg][ru]",
    "fields[payment_msg][en]",
)
CATALOG_BINDING_FIELDS = (
    "service_type",
    "service_id",
    "item_id",
    "fields",
    "region",
    "steam_gift_type",
    "steam_mode",
    "steam_currency_id",
    "steam_rate",
    "steam_price_usd_per_unit",
    "steam_quantity",
    "steam_amount_usd",
    "steam_price_rub_per_unit",
    "markup_percent",
    "game_name",
)
CATALOG_MAX_BYTES = 2 * 1024 * 1024
catalog_job_lock = threading.Lock()
MARKER_LINE = re.compile(r"(?im)^[ \t]*ds[ \t]*:[ \t]*[a-z0-9_-]+[ \t]*$")


def theme_text(text, theme):
    tokens = {
        emoji: index for pair in LOT_THEMES.values() for index, emoji in enumerate(pair)
    }
    pattern = "|".join(
        re.escape(emoji) for emoji in sorted(tokens, key=len, reverse=True)
    )
    return re.sub(
        pattern, lambda match: LOT_THEMES[theme][tokens[match[0]]], text or ""
    )


def validate_lot_catalog(raw):
    catalog = json.loads(raw.decode("utf-8-sig"))
    if not isinstance(catalog, dict) or catalog.get("version") != 1:
        raise ValueError("Нужен JSON-каталог версии 1.")
    entries = catalog.get("lots")
    if not isinstance(entries, list) or not entries or len(entries) > 500:
        raise ValueError("Каталог должен содержать от 1 до 500 лотов.")
    seen = set()
    for entry in entries:
        if not isinstance(entry, dict):
            raise ValueError("Запись каталога должна быть объектом.")
        sku = entry.get("sku")
        if (
            not isinstance(sku, str)
            or not re.fullmatch(r"[a-zA-Z0-9_.-]{1,100}", sku)
            or sku in seen
        ):
            raise ValueError("У каждого лота должен быть уникальный sku.")
        seen.add(sku)
        node_id = entry.get("node_id", catalog.get("node_id"))
        if type(node_id) is not int or node_id <= 0:
            raise ValueError(f"{sku}: неверный node_id.")
        entry["node_id"] = node_id
        fields = entry.get("funpay_fields")
        if not isinstance(fields, dict) or not all(
            isinstance(k, str)
            and k.startswith("fields[")
            and k != "fields[images]"
            and isinstance(v, str)
            for k, v in fields.items()
        ):
            raise ValueError(f"{sku}: неверные поля FunPay.")
        if not str(fields.get("fields[desc][ru]", "")).strip():
            raise ValueError(f"{sku}: требуется русское описание лота.")
        price = entry.get("seller_price")
        if type(price) not in (int, float) or not 0 < price < float("inf"):
            raise ValueError(f"{sku}: неверная цена.")
        if not isinstance(entry.get("currency"), str):
            raise ValueError(f"{sku}: укажи валюту цены.")
        binding = entry.get("desslyhub")
        if not isinstance(binding, dict):
            raise ValueError(f"{sku}: отсутствует привязка DesslyHub.")
        service = binding.get("service_type")
        if service not in {
            "voucher",
            "esim",
            "mobile_refill",
            "steam_gift",
            "steam_refill",
        }:
            raise ValueError(f"{sku}: неизвестный тип DesslyHub.")
        if service != "steam_refill" and not all(
            type(binding.get(key)) in (str, int) and str(binding[key]).strip()
            for key in ("service_id", "item_id")
        ):
            raise ValueError(f"{sku}: нужны service_id и item_id.")
        if service == "steam_gift" and (
            not re.fullmatch(r"[A-Z]{2}", str(binding.get("region", "")))
            or binding.get("steam_gift_type", "invite") not in {"invite", "profile"}
        ):
            raise ValueError(f"{sku}: проверь регион и способ отправки гифта.")
        if service == "steam_refill":
            mode = binding.get("steam_mode")
            required = (
                ("steam_amount_usd",)
                if mode == "fixed"
                else ("steam_price_usd_per_unit", "steam_price_rub_per_unit")
            )
            if mode not in {"fixed", "per_unit"} or not all(
                type(binding.get(key)) in (int, float)
                and 0 < binding[key] < float("inf")
                for key in required
            ):
                raise ValueError(f"{sku}: проверь режим и суммы Steam Refill.")
        if service == "mobile_refill":
            settings = binding.get("fields")
            inputs = settings.get("fields") if isinstance(settings, dict) else None
            if (
                not isinstance(inputs, list)
                or not inputs
                or not all(
                    isinstance(row, dict)
                    and isinstance(row.get("key"), str)
                    and row["key"]
                    for row in inputs
                )
            ):
                raise ValueError(f"{sku}: нужны поля покупателя для пополнения.")
    return entries


def read_catalog_offer_form(account, node_id, overrides=None):
    overrides = overrides or {}
    response = account.method(
        "get", f"lots/offerEdit?node={node_id}", {}, {}, raise_not_200=True
    )
    form = BeautifulSoup(response.content, "lxml").select_one("form.form-offer-editor")
    if form is None:
        raise RuntimeError("FunPay не вернул форму создания лота.")
    fields = {}
    for element in form.select("input[name], textarea[name], select[name]"):
        if element.has_attr("disabled"):
            continue
        name = element["name"]
        if element.name == "select":
            group = element.find_parent(class_="form-group")
            if name in overrides:
                options = {
                    o.get("value", "") for o in element.select("option:not([disabled])")
                }
                if overrides[name] not in options:
                    raise RuntimeError(
                        f"FunPay не предлагает значение {overrides[name]!r} для {name}."
                    )
            elif group is not None and "hidden" in group.get("class", []):
                continue
            option = element.select_one("option[selected]") or element.select_one(
                "option"
            )
            fields[name] = option.get("value", "") if option is not None else ""
        elif element.name == "textarea":
            fields[name] = element.get_text()
        elif element.get("type") in ("checkbox", "radio"):
            if element.has_attr("checked"):
                fields[name] = element.get("value") or "on"
        else:
            fields[name] = element.get("value", "")
    currency = form.select_one("span.form-control-feedback")
    if (
        fields.get("node_id") != str(node_id)
        or not fields.get("csrf_token")
        or currency is None
    ):
        raise RuntimeError("Неполная форма создания лота FunPay.")
    account.csrf_token = fields["csrf_token"]
    return fields, parse_currency(currency.get_text(strip=True))


def bind_catalog_offer(account_id, entry, lot_id, marker):
    sku = entry["sku"]
    data = {
        key: value
        for key, value in entry["desslyhub"].items()
        if key in CATALOG_BINDING_FIELDS
    }
    if "item_id" in data:
        data["item_id"] = str(data["item_id"])
    if "service_id" in data:
        data["service_id"] = str(data["service_id"])
    data.update(
        lot_id=lot_id,
        marker=marker,
        current_price_rub=entry["seller_price"],
        lot_title=entry["funpay_fields"].get("fields[summary][ru]", sku),
        node_id=entry["node_id"],
    )
    existing = db.get_lot(lot_id)
    if existing is None:
        db.add_or_update_lot(data)
    elif existing.get("marker") != marker:
        raise RuntimeError(f"Лот {lot_id} уже имеет другую привязку.")
    with db_lock, db._get_connection() as conn:
        conn.execute(
            "UPDATE catalog_imports SET lot_id=? WHERE account_id=? AND sku=?",
            (lot_id, account_id, sku),
        )
        conn.commit()


def _offer_marker_text(account, lot_id):
    try:
        offer = account.get_lot_fields(int(lot_id))
        return (offer.description_ru or "") + "\n" + (offer.description_en or "")
    except (TypeError, ValueError, AttributeError):
        response = account.method(
            "get", f"lots/offerEdit?offer={lot_id}", {}, {}, raise_not_200=True
        )
        form = BeautifulSoup(response.content, "lxml").select_one(
            "form.form-offer-editor"
        )
        if form is None:
            raise RuntimeError(f"Не удалось прочитать описание лота {lot_id}.")
        return "\n".join(
            el.get_text() for el in form.select('textarea[name^="fields[desc]"]')
        )


def import_catalog_offer(account, entry, theme):
    sku, node_id = entry["sku"], entry["node_id"]
    account_id = str(account.id)
    marker = "dh_" + hashlib.sha256(f"{account_id}:{sku}".encode()).hexdigest()[:20]
    with lot_write_lock:
        with db_lock, db._get_connection() as conn:
            state = conn.execute(
                "SELECT * FROM catalog_imports WHERE account_id=? AND sku=?",
                (account_id, sku),
            ).fetchone()
        if state and state["node_id"] != node_id:
            raise RuntimeError("У импортированного sku изменилась подкатегория.")
        if state and state["lot_id"]:
            if not db.get_lot(state["lot_id"]):
                raise RuntimeError(f"Привязка лота {state['lot_id']} удалена вручную.")
            return False

        def current_ids():
            return {str(lot.id) for lot in account.get_my_subcategory_lots(node_id)}

        if state is None:
            fields, currency = read_catalog_offer_form(
                account, node_id, entry["funpay_fields"]
            )
            if currency.code.lower() != entry["currency"].lower():
                raise RuntimeError(
                    "Валюта цены в каталоге отличается от валюты аккаунта."
                )
            for key, value in entry["funpay_fields"].items():
                if key not in fields:
                    if key in LOT_TEXT_FIELDS:
                        continue
                    raise RuntimeError(f"В форме FunPay нет поля {key}.")
                fields[key] = (
                    theme_text(value, theme) if key in LOT_TEXT_FIELDS else value
                )
            russian_text = fields.get("fields[desc][ru]", "")
            for lang in ("ru", "en"):
                key = f"fields[desc][{lang}]"
                if key not in fields:
                    if lang == "ru":
                        raise RuntimeError("В форме FunPay нет поля русского описания.")
                    continue
                text = fields[key] or russian_text
                fields[key] = MARKER_LINE.sub("", text).strip() + f"\n\nds: {marker}"
            fields.update(
                price=str(entry["seller_price"]), active="", secrets="", deleted=""
            )
            if "amount" in fields and game_topup(entry["desslyhub"]):
                fields["amount"] = str(INFINITE)
            if "auto_delivery" in fields:
                fields["auto_delivery"] = ""
            if "fields[images]" in fields:
                fields["fields[images]"] = ""
            offer = LotFields(0, fields, currency=currency)
            before = current_ids()
            with db_lock, db._get_connection() as conn:
                conn.execute(
                    "INSERT INTO catalog_imports VALUES (?,?,?,?,NULL,0)",
                    (account_id, sku, node_id, json.dumps(sorted(before))),
                )
                conn.commit()
            try:
                account.save_lot(offer)
            except FunPayAPI.exceptions.LotSavingError as error:
                with db_lock, db._get_connection() as conn:
                    conn.execute(
                        "DELETE FROM catalog_imports WHERE account_id=? AND sku=?",
                        (account_id, sku),
                    )
                    conn.commit()
                raise RuntimeError(lot_error(error)) from error
            return True

        # ЗАЧЕМ: два подтверждения отсутствия снимают intent, иначе SKU блокировался навечно.
        before = set(json.loads(state["baseline"]))
        now = current_ids()
        matches = []
        for lot_id in now - before:
            try:
                text = _offer_marker_text(account, lot_id)
            except RuntimeError:
                continue
            if [m.casefold() for m in MARKER_RE.findall(text)] == [marker.casefold()]:
                matches.append(lot_id)
        if len(matches) == 1:
            bind_catalog_offer(account_id, entry, matches[0], marker)
            return True
        if len(matches) > 1:
            raise RuntimeError("Несколько лотов с этой меткой — разберите вручную.")
        checks = int(state["checks"] or 0)
        checks = checks + 1 if before <= now else 0
        with db_lock, db._get_connection() as conn:
            conn.execute(
                "UPDATE catalog_imports SET checks=? WHERE account_id=? AND sku=?",
                (checks, account_id, sku),
            )
            conn.commit()
        if checks < 2:
            raise RuntimeError(
                "Создание не подтверждено. Повторите импорт для сверки без дубля."
            )
        found = []
        if len(now) <= 800:
            for lot_id in sorted(now):
                if monitor_stop.is_set():
                    break
                try:
                    text = _offer_marker_text(account, lot_id)
                except RuntimeError:
                    continue
                if [m.casefold() for m in MARKER_RE.findall(text)] == [
                    marker.casefold()
                ]:
                    found.append(lot_id)
                monitor_stop.wait(0.28)
        if len(found) == 1:
            bind_catalog_offer(account_id, entry, found[0], marker)
            return True
        if found:
            raise RuntimeError("Несколько лотов с меткой — разберите вручную.")
        if len(now) > 800:
            raise RuntimeError(
                "Раздел слишком большой для полной сверки, проверьте вручную."
            )
        with db_lock, db._get_connection() as conn:
            conn.execute(
                "DELETE FROM catalog_imports WHERE account_id=? AND sku=?",
                (account_id, sku),
            )
            conn.commit()
        raise RuntimeError("Лот не создан. Привязка сброшена — повторите импорт.")


LOT_FIELD_LABELS = {
    "price": "Цена",
    "amount": "Количество",
    "server_id": "Сервер",
    "side_id": "Сторона",
    "fields[summary][ru]": "Заголовок RU",
    "fields[summary][en]": "Заголовок EN",
    "fields[desc][ru]": "Описание RU",
    "fields[desc][en]": "Описание EN",
    "fields[payment_msg][ru]": "Сообщение после оплаты RU",
    "fields[payment_msg][en]": "Сообщение после оплаты EN",
    "fields[type]": "Тип товара",
    "fields[region]": "Регион",
    "fields[platform]": "Платформа",
    "fields[game]": "Игра",
}


def lot_error(error):
    """ЗАЧЕМ: продавец должен видеть причину отказа FunPay, а не имя класса."""
    errors = getattr(error, "errors", None)
    notes = []
    if isinstance(errors, dict):
        for key, value in list(errors.items())[:6]:
            label = LOT_FIELD_LABELS.get(key, key)
            notes.append(f"{label} — {str(value).strip().rstrip('.!')}")
    if notes:
        return "FunPay отклонил лот: " + "; ".join(notes)
    message = getattr(error, "error_message", None)
    if isinstance(message, str) and message.strip():
        return "FunPay отклонил лот: " + message.strip()[:200]
    return "FunPay отклонил лот, причина не указана"


def catalog_is_authorized(message):
    return (
        tg is not None
        and message.chat.id == message.from_user.id
        and message.chat.type == "private"
        and message.from_user.id in tg.authorized_users
    )


def catalog_is_authorized_call(call):
    return (
        tg is not None
        and call.message
        and call.message.chat.id == call.from_user.id
        and call.message.chat.type == "private"
        and call.from_user.id in tg.authorized_users
    )


def export_entry(lot, offer, sku):
    fields = {
        k: v
        for k, v in offer.fields.items()
        if k.startswith("fields[")
        and k != "fields[images]"
        and isinstance(v, str)
        and v
    }
    marks = {m.casefold() for m in MARKER_RE.findall(offer.description_ru or "")}
    if (
        offer.auto_delivery
        or not lot["marker"]
        or lot["marker"].casefold() not in marks
    ):
        raise ValueError("Проверьте метку и способ выдачи")
    for lang in ("ru", "en"):
        for stem, attr in (
            ("summary", "title"),
            ("desc", "description"),
            ("payment_msg", "payment_msg"),
        ):
            key = f"fields[{stem}][{lang}]"
            value = MARKER_LINE.sub("", getattr(offer, f"{attr}_{lang}") or "").strip()
            fields.pop(key, None)
            if value:
                fields[key] = value
    node = int(offer.fields.get("node_id") or offer.subcategory.id)
    data = {k: lot[k] for k in CATALOG_BINDING_FIELDS if lot.get(k) is not None}
    entry = dict(
        sku=sku,
        node_id=node,
        funpay_fields=fields,
        seller_price=float(offer.price),
        currency=offer.currency.code.lower(),
        desslyhub=data,
    )
    validate_lot_catalog(json.dumps(dict(version=1, lots=[entry])).encode())
    return entry


def export_catalog(chat):
    if not catalog_job_lock.acquire(blocking=False):
        bot.send_message(chat, "Дождись завершения текущей операции с лотами.")
        return
    try:
        account = cardinal_instance.account
        with db_lock, db._get_connection() as conn:
            skus = {
                str(r["lot_id"]): r["sku"]
                for r in conn.execute(
                    "SELECT lot_id,sku FROM catalog_imports WHERE account_id=?",
                    (str(account.id),),
                )
            }
        entries, failed = [], []
        bot.send_message(
            chat,
            "Читаю привязки и актуальные описания FunPay. "
            "Это может занять несколько минут.",
        )
        for lot in db.get_all_lots(only_active=False):
            if monitor_stop.is_set():
                return
            lid = str(lot["lot_id"])
            try:
                with lot_write_lock:
                    offer = account.get_lot_fields(int(lid))
                entries.append(export_entry(lot, offer, skus.get(lid, "manual-" + lid)))
            except Exception:
                failed.append(lid)
            monitor_stop.wait(0.5)
        parts, buf = [], []
        for entry in entries:
            size = len(
                json.dumps(
                    dict(version=1, lots=buf + [entry]), ensure_ascii=False
                ).encode()
            )
            if len(buf) >= 500 or size > CATALOG_MAX_BYTES:
                if buf:
                    parts.append(buf)
                buf = []
            buf.append(entry)
        if buf:
            parts.append(buf)
        for i, part in enumerate(parts, 1):
            raw = json.dumps(
                dict(version=1, lots=part), ensure_ascii=False, indent=2
            ).encode()
            validate_lot_catalog(raw)
            if len(raw) > CATALOG_MAX_BYTES:
                raise ValueError("Лот больше допустимого размера")
            doc = io.BytesIO(raw)
            doc.name = f"dessly_export_{i}.json"
            bot.send_document(chat, doc, visible_file_name=doc.name)
        bot.send_message(
            chat,
            f"Выгружено {len(entries)}. Пропущено {len(failed)}. "
            + ("Проверьте ID " + ", ".join(failed[:15]) if failed else ""),
        )
    except Exception:
        bot.send_message(
            chat, "Не удалось завершить экспорт. Проверьте доступ к FunPay и Telegram."
        )
    finally:
        catalog_job_lock.release()


def catalog_file_input(message, user_id):
    if not catalog_is_authorized(message) or message.from_user.id != user_id:
        return
    chat_id = message.chat.id
    document = message.document
    if not document or not (document.file_name or "").lower().endswith(".json"):
        bot.send_message(chat_id, "Нужен файл .json. Нажми «Импорт» и отправь его.")
        return
    if not document.file_size or document.file_size > CATALOG_MAX_BYTES:
        bot.send_message(chat_id, "Файл должен быть не больше 2 МБ.")
        return
    if not catalog_job_lock.acquire(blocking=False):
        bot.send_message(chat_id, "Дождись завершения текущей операции с лотами.")
        return
    try:
        try:
            raw = bot.download_file(bot.get_file(document.file_id).file_path)
            if len(raw) > CATALOG_MAX_BYTES:
                raise ValueError("Файл должен быть не больше 2 МБ.")
            entries = validate_lot_catalog(raw)
        except Exception as error:
            logger.warning("Ошибка чтения каталога: %s", error)
            bot.send_message(
                chat_id, "Ошибка чтения каталога. " + str(error)[:250], parse_mode=None
            )
            return
        theme = load_settings().get("lot_theme", "cherry")
        if theme not in LOT_THEMES:
            theme = "cherry"
        account = cardinal_instance.account
        if not account.is_initiated or getattr(
            cardinal_instance, "account_paused", False
        ):
            bot.send_message(chat_id, "Аккаунт FunPay недоступен.")
            return
        bot.send_message(
            chat_id, f"Начинаю создание неактивных лотов. В файле: {len(entries)}."
        )
        created = skipped = 0
        for entry in entries:
            if monitor_stop.is_set():
                break
            try:
                if import_catalog_offer(account, entry, theme):
                    created += 1
                    monitor_stop.wait(1)
                else:
                    skipped += 1
            except Exception as error:
                logger.warning("Импорт лота %s остановлен: %s", entry["sku"], error)
                bot.send_message(
                    chat_id,
                    f"Импорт остановлен на {entry['sku']}. "
                    f"Создано: {created}, пропущено: {skipped}. "
                    f"Причина: {str(error)[:250]}",
                    parse_mode=None,
                )
                return
        bot.send_message(
            chat_id, f"Импорт завершён. Создано: {created}, уже было: {skipped}."
        )
    finally:
        catalog_job_lock.release()


def apply_catalog_action(chat_id, theme=None):
    if not catalog_job_lock.acquire(blocking=False):
        bot.send_message(chat_id, "Дождись завершения текущей операции с лотами.")
        return
    try:
        account = cardinal_instance.account
        if not account.is_initiated or getattr(
            cardinal_instance, "account_paused", False
        ):
            bot.send_message(chat_id, "Аккаунт FunPay недоступен.")
            return
        changed = failed = 0
        for entry in db.get_all_lots(only_active=False):
            if monitor_stop.is_set():
                break
            lot_id = entry["lot_id"]
            try:
                with lot_write_lock:
                    offer = account.get_lot_fields(int(lot_id))
                    if theme is None:
                        if offer.active:
                            offer.active = False
                            account.save_lot(offer)
                            changed += 1
                        db.set_active(lot_id, False)
                        with db_lock, db._get_connection() as conn:
                            conn.execute(
                                "DELETE FROM stock_hidden_lots "
                                "WHERE account_id=? AND lot_id=?",
                                (str(account.id), lot_id),
                            )
                            conn.commit()
                    else:
                        needs_save = False
                        for attr in (
                            "title_ru",
                            "title_en",
                            "description_ru",
                            "description_en",
                            "payment_msg_ru",
                            "payment_msg_en",
                        ):
                            old = getattr(offer, attr)
                            new = theme_text(old, theme)
                            if new != old:
                                setattr(offer, attr, new)
                                needs_save = True
                        if needs_save:
                            account.save_lot(offer)
                            changed += 1
                    if changed:
                        monitor_stop.wait(0.5)
            except FunPayAPI.exceptions.UnauthorizedError:
                failed += 1
                break
            except Exception as error:
                logger.warning(
                    "Ошибка изменения лота %s: %s", lot_id, type(error).__name__
                )
                failed += 1
        bot.send_message(chat_id, f"Изменено: {changed}. Ошибок: {failed}.")
    finally:
        catalog_job_lock.release()


def handle_catalog_callback(call):
    if not catalog_is_authorized_call(call):
        bot.answer_callback_query(call.id, "Недоступно")
        return
    chat_id, data = call.message.chat.id, call.data
    bot.answer_callback_query(call.id)
    if data == "dh_catalog_export":
        threading.Thread(target=export_catalog, args=(chat_id,), daemon=True).start()
    elif data == "dh_catalog_import":
        prompt = bot.send_message(
            chat_id, "Отправь один JSON с лотами и привязками DesslyHub."
        )
        bot.register_next_step_handler(prompt, catalog_file_input, call.from_user.id)
    elif data == "dh_catalog_hide":
        keyboard = InlineKeyboardMarkup()
        keyboard.add(
            InlineKeyboardButton(
                "🙈 Скрыть все привязанные лоты", callback_data="dh_catalog_hide_yes"
            )
        )
        keyboard.add(InlineKeyboardButton("↩️ Назад", callback_data="dh_menu"))
        bot.send_message(
            chat_id,
            "Скрыть предложения на FunPay и поставить автовыдачу на паузу?",
            reply_markup=keyboard,
        )
    elif data == "dh_catalog_hide_yes":
        threading.Thread(
            target=apply_catalog_action, args=(chat_id,), daemon=True
        ).start()
    elif data == "dh_catalog_theme":
        keyboard = InlineKeyboardMarkup(row_width=3)
        keyboard.add(
            *(
                InlineKeyboardButton(
                    " ".join(pair), callback_data=f"dh_catalog_style_{theme}"
                )
                for theme, pair in LOT_THEMES.items()
            )
        )
        bot.send_message(
            chat_id, "Выбери оформление для следующих импортов.", reply_markup=keyboard
        )
    elif data.startswith("dh_catalog_style_"):
        theme = data.removeprefix("dh_catalog_style_")
        if theme not in LOT_THEMES:
            return
        settings = load_settings()
        settings["lot_theme"] = theme
        save_settings(settings)
        config.update(settings)
        keyboard = InlineKeyboardMarkup()
        keyboard.add(
            InlineKeyboardButton(
                "✨ Применить к привязанным лотам",
                callback_data=f"dh_catalog_apply_{theme}",
            )
        )
        bot.send_message(
            chat_id, "Стиль выбран для следующих импортов.", reply_markup=keyboard
        )
    elif data.startswith("dh_catalog_apply_"):
        theme = data.removeprefix("dh_catalog_apply_")
        if theme in LOT_THEMES:
            threading.Thread(
                target=apply_catalog_action, args=(chat_id, theme), daemon=True
            ).start()


# ---------------------------------------------------------------- панель

_panel_lock = threading.RLock()
_sync_lock = threading.Lock()
_PANEL_KEYS = {
    "sales": "sales_enabled",
    "sync": "stock_sync_enabled",
    "prices": "auto_prices_enabled",
}
_price_guard = threading.Lock()
_status_guard = threading.Lock()
_stock_guard = threading.Lock()
_balance_guard = threading.Lock()


def _spawn_guarded(lock, target, name):
    """ЗАЧЕМ: повторное включение плагина не должно плодить дубли потоков."""

    def run():
        if not lock.acquire(False):
            return
        try:
            target()
        except Exception:
            logger.exception("Поток %s завершился ошибкой", name)
        finally:
            lock.release()

    threading.Thread(target=run, daemon=True, name=name).start()


def back_menu():
    kb = InlineKeyboardMarkup()
    kb.add(InlineKeyboardButton("↩️ В меню", callback_data="dh_menu"))
    return kb


def panel_sync(chat):
    try:
        settings = load_settings()
        if not settings.get("api_key") or not settings.get("api_secret"):
            reply = "Сначала укажите ключи API."
        elif not getattr(cardinal_instance.account, "is_initiated", False) or getattr(
            cardinal_instance, "account_paused", False
        ):
            reply = "Аккаунт FunPay недоступен."
        else:
            reply = (
                sync_stock_visibility(dict(settings, stock_sync_enabled=True))
                or "Сверка не запущена."
            )
    except Exception as exc:
        reply = "Ошибка сверки • " + type(exc).__name__
    bot.send_message(chat, reply, reply_markup=back_menu())


def panel_action(call):
    op = call.data.removeprefix("dh_panel_")
    chat = call.message.chat.id
    if op == "check":
        bot.answer_callback_query(call.id, "Проверяю остатки…")
        threading.Thread(target=panel_sync, args=(chat,), daemon=True).start()
        return
    if op == "apply":
        theme = load_settings().get("lot_theme", "cherry")
        if theme not in LOT_THEMES:
            return bot.answer_callback_query(call.id, "Сначала выберите тему.")
        kb = back_menu()
        kb.add(
            InlineKeyboardButton(
                "✨ Применить", callback_data="dh_catalog_apply_" + theme
            )
        )
        bot.answer_callback_query(call.id)
        bot.edit_message_text(
            "Применить тему "
            + " ".join(LOT_THEMES[theme])
            + " ко всем привязанным лотам?",
            chat_id=chat,
            message_id=call.message.message_id,
            reply_markup=kb,
        )
        return
    with _panel_lock:
        if op == "fx":
            opts = preferences()
            if not opts["price_rate"]:
                bot.answer_callback_query(call.id)
                prompt = bot.send_message(
                    chat,
                    "Введите фиксированный курс ₽ за USD для цен и "
                    "прибыли. 0 — курс ЦБ с поправкой. /cancel — отмена.",
                )
                bot.register_next_step_handler(
                    prompt, finance_input, "rate", call.from_user.id
                )
                return
            with db_lock, db._get_connection() as conn:
                conn.executemany(
                    "INSERT OR REPLACE INTO dh_options VALUES (?,?,?)",
                    [(owner(), "rate", 0), (owner(), "price_rate", 0)],
                )
                conn.commit()
            _usd_rate_cache.update(rate=None, timestamp=0)
            msg = "Включён курс ЦБ с поправкой"
        elif op in _PANEL_KEYS:
            key = _PANEL_KEYS[op]
            settings = load_settings()
            enabled = not settings.get(key, True)
            settings[key] = enabled
            save_settings(settings)
            config.update(settings)
            msg = {"sales": "Закупки", "sync": "Автосверка", "prices": "Автоцены"}[op]
            msg += " • " + ("вкл" if enabled else "выкл")
            if op == "sales" and not enabled:
                msg += (
                    ". Новые заказы обрабатывайте вручную. Начатые серии продолжатся."
                )
        else:
            return bot.answer_callback_query(call.id, "Откройте /dessly")
        bot.answer_callback_query(call.id, msg, show_alert=(op == "sales"))
        show_main_menu(chat, callback=call)


def show_main_menu(chat_id, message=None, callback=None):
    if not ready():
        bot.send_message(chat_id, "Дождись запуска Cardinal.")
        return
    settings = load_settings()
    opts = preferences()
    theme = " ".join(LOT_THEMES.get(settings.get("lot_theme"), LOT_THEMES["cherry"]))
    lots = db.get_all_lots(only_active=False)

    def flag(key):
        return "✅" if settings.get(key, True) else "❌"

    fx = "❌" if opts["price_rate"] else "✅"
    rows = [
        (
            ("💰 Баланс", "balance"),
            ("📈 Статистика", "stats"),
            ("💱 Курс ₽/USD", "fin_rate"),
        ),
        (
            ("💳 Вывод %", "fin_fee"),
            ("⚠️ Порог USD", "fin_threshold"),
            ("🏷 Наценки", "markup"),
        ),
        (
            ("📥 Импорт", "catalog_import"),
            ("📄 HTML", "catalog"),
            ("📤 Экспорт", "catalog_export"),
        ),
        (
            ("📦 Мои лоты", "lots"),
            ("🔗 Привязать", "add_lot"),
            ("📜 История", "history"),
        ),
        (
            ("🎨 Тема", "catalog_theme"),
            ("✨ Применить", "panel_apply"),
            ("🙈 Скрыть", "catalog_hide"),
        ),
        (
            ("🔄 Сверить", "panel_check"),
            ("ℹ️ Помощь", "instruction"),
            ("🔑 Ключи API", "token"),
        ),
        (
            ("⚙️ Поправка ₽", "fin_offset"),
            ("🧹 Обновить", "update_prices"),
            ("🛒 Закупки " + flag("sales_enabled"), "panel_sales"),
        ),
        (
            ("🔄 Сток " + flag("stock_sync_enabled"), "panel_sync"),
            ("💰 Цены " + flag("auto_prices_enabled"), "panel_prices"),
            ("↩️ Возврат " + flag("auto_refund"), "toggle_refund"),
        ),
        (
            ("🛠 Настройки", "lot_settings"),
            ("🏦 Курс ЦБ " + fx, "panel_fx"),
            ("🗑 Отвязать", "del_lot"),
        ),
        (
            ("🏦 FunPay %", "fin_funpay_fee"),
            ("📉 Мин. маржа", "fin_min_margin"),
            ("💬 Диалоги", "restore"),
        ),
        (("🔃 Меню", "menu"), ("✖️ Закрыть", "close")),
    ]
    kb = InlineKeyboardMarkup(row_width=3)
    for row in rows:
        kb.row(
            *(
                InlineKeyboardButton(label, callback_data="dh_" + key)
                for label, key in row
            )
        )
    text = (
        f"🤖 <b>DesslyHub {VERSION}</b> • лотов {len(lots)} • "
        f"активных {sum(bool(l['active']) for l in lots)}\n"
        f"{preferences_text()}\n🏷 Наценка {settings.get('markup_percent') or 0:g}% • 🎨 {theme}\n"
        "🔄 Сверить — остатки • 🧹 Обновить — цены\n✅ включено   ❌ выключено"
    )
    if not settings.get("sales_enabled", True):
        text += "\n⚠️ Новые заказы требуют ручной обработки."
    if callback:
        try:
            bot.edit_message_text(
                text,
                chat_id=callback.message.chat.id,
                message_id=callback.message.message_id,
                reply_markup=kb,
                parse_mode="HTML",
            )
        except Exception as error:
            if "message is not modified" not in str(error):
                logger.error("Ошибка редактирования: %s", type(error).__name__)
    else:
        bot.send_message(chat_id, text, reply_markup=kb, parse_mode="HTML")


def start_add_lot(call: types.CallbackQuery):
    user_data = get_user_data(call.message.chat.id)
    user_data.clear()
    user_data["state"] = "lot_id"
    bot.edit_message_text(
        "➕ Добавление лота\nШаг 1: Введите ID лота на FunPay (целое число):",
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        parse_mode="HTML",
    )
    bot.register_next_step_handler(call.message, process_new_lot_id)
    bot.answer_callback_query(call.id)


def process_new_lot_id(message: types.Message):
    try:
        lot_id = int(message.text.strip())
        if lot_id <= 0:
            raise ValueError
    except Exception:
        bot.send_message(message.chat.id, "❌ Введите целое положительное число.")
        bot.register_next_step_handler(message, process_new_lot_id)
        return
    user_data = get_user_data(message.chat.id)
    user_data["lot_id"] = str(lot_id)
    user_data["state"] = "game_name"
    bot.send_message(message.chat.id, "Шаг 2: Введите название игры (любое):")
    bot.register_next_step_handler(message, process_new_game_name)


def process_new_game_name(message: types.Message):
    game_name = (message.text or "").strip()
    if not game_name:
        bot.send_message(message.chat.id, "❌ Название не может быть пустым.")
        bot.register_next_step_handler(message, process_new_game_name)
        return
    user_data = get_user_data(message.chat.id)
    user_data["game_name"] = game_name
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(
        InlineKeyboardButton("🎟 Ваучеры", callback_data="dh_svc_voucher"),
        InlineKeyboardButton("📱 Пополнения", callback_data="dh_svc_mobile_refill"),
        InlineKeyboardButton("📶 eSIM", callback_data="dh_svc_esim"),
        InlineKeyboardButton("🎁 Steam Gift", callback_data="dh_svc_steam_gift"),
        InlineKeyboardButton("💠 Steam Refill", callback_data="dh_svc_steam_refill"),
        InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"),
    )
    bot.send_message(
        message.chat.id,
        "Шаг 3: Выберите тип услуги:",
        reply_markup=kb,
        parse_mode="HTML",
    )


def select_service_type(call: types.CallbackQuery):
    svc_type = call.data.removeprefix("dh_svc_")
    user_data = get_user_data(call.message.chat.id)
    user_data["service_type"] = svc_type
    if svc_type == "steam_refill":
        api_key = config.get("api_key")
        api_secret = config.get("api_secret")
        if not api_key or not api_secret:
            bot.answer_callback_query(
                call.id, "Сначала установите API ключи", show_alert=True
            )
            return
        rates = get_steam_exchange_rates(api_key, api_secret)
        if not rates:
            bot.answer_callback_query(
                call.id, "Не удалось получить курсы валют", show_alert=True
            )
            return
        user_data["steam_rates"] = rates
        lines = [
            "💱 <b>Доступные валюты для Steam:</b>\n",
            "  • <b>USD</b> – курс: 1 USD = 1 USD",
            "    Введите <code>USD</code> для выбора доллара.\n",
        ]
        for currency_id, rate in rates.items():
            try:
                rate_float = float(rate)
                price_per_unit = 1.0 / rate_float if rate_float > 0 else 0.0
                lines.append(
                    f"  • ID: <code>{currency_id}</code> – 1 USD = {rate_float:.4f} ед., "
                    f"цена 1 ед. = {price_per_unit:.6f} USD"
                )
            except Exception:
                lines.append(f"  • ID: <code>{currency_id}</code> – курс: {rate}")
        lines.append("\nВведите <b>ID валюты</b> (или <code>USD</code>):")
        bot.edit_message_text(
            "\n".join(lines),
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            parse_mode="HTML",
        )
        user_data["state"] = "steam_currency"
        bot.register_next_step_handler(call.message, process_steam_currency_input)
        bot.answer_callback_query(call.id)
        return
    show_catalog_for_selection(call, svc_type)


def show_catalog_for_selection(call, svc_type):
    api_key = config.get("api_key")
    api_secret = config.get("api_secret")
    if not api_key or not api_secret:
        bot.answer_callback_query(
            call.id, "Сначала установите API ключи", show_alert=True
        )
        return
    if svc_type == "voucher":
        items = get_voucher_products(api_key, api_secret)
        html = generate_voucher_products_html(items) if items else ""
        prompt = "Введите root_id (ID продукта):"
    elif svc_type == "mobile_refill":
        items = get_mobile_refill_games(api_key, api_secret)
        html = generate_games_html(items) if items else ""
        prompt = "Введите game_id (ID игры):"
    elif svc_type == "esim":
        items = get_esim_products(api_key, api_secret)
        html = generate_esim_html_for_catalog(items) if items else ""
        prompt = "Введите variant_id (ID варианта):"
    elif svc_type == "steam_gift":
        items = get_steam_gift_games(api_key, api_secret)
        html = generate_steam_gift_games_html(items) if items else ""
        prompt = "Введите app_id (ID игры):"
    else:
        bot.answer_callback_query(call.id, "Неизвестный тип", show_alert=True)
        return
    if items and html:
        file_obj = io.BytesIO(html.encode("utf-8"))
        file_obj.name = "catalog.html"
        bot.send_document(call.message.chat.id, file_obj, caption="📊 Каталог")
    user_data = get_user_data(call.message.chat.id)
    user_data["state"] = "service_id"
    bot.edit_message_text(
        f"Шаг 1 из 3: {prompt}",
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        parse_mode="HTML",
    )
    bot.register_next_step_handler(call.message, process_service_id_input)
    bot.answer_callback_query(call.id)


def process_service_id_input(message: types.Message):
    user_data = get_user_data(message.chat.id)
    value = (message.text or "").strip()
    user_data["service_id"] = value
    svc_type = user_data.get("service_type")
    api_key = config.get("api_key")
    api_secret = config.get("api_secret")
    if svc_type == "voucher":
        details = get_voucher_product_details(api_key, api_secret, value)
        if details:
            variations = details.get("variations", [])
            file_obj = io.BytesIO(
                generate_voucher_variations_html(details).encode("utf-8")
            )
            file_obj.name = "variations.html"
            bot.send_document(message.chat.id, file_obj, caption="📦 Вариации")
            lines = ["📋 <b>Вариации:</b>"]
            for v in variations:
                lines.append(
                    f"  • {v.get('name')} (ID: {v.get('id')}) – {v.get('price')} USD"
                )
            bot.send_message(message.chat.id, "\n".join(lines), parse_mode="HTML")
            user_data["state"] = "item_id"
            bot.send_message(message.chat.id, "Введите variant_id (ID вариации):")
            bot.register_next_step_handler(message, process_item_id_input)
        else:
            bot.send_message(message.chat.id, "❌ Не удалось получить вариации.")
            show_main_menu(message.chat.id, message=message)
    elif svc_type == "mobile_refill":
        details = get_mobile_refill_game_details(api_key, api_secret, value)
        if details:
            positions = details.get("positions", [])
            html = generate_positions_html(details.get("name", ""), value, positions)
            file_obj = io.BytesIO(html.encode("utf-8"))
            file_obj.name = "positions.html"
            bot.send_document(message.chat.id, file_obj, caption="📊 Позиции")
            lines = ["📋 <b>Позиции:</b>"]
            for p in positions:
                lines.append(
                    f"  • {p.get('name')} (ID: {p.get('id')}) – {p.get('price')} USD"
                )
            bot.send_message(message.chat.id, "\n".join(lines), parse_mode="HTML")
            user_data["mr_details"] = details
            user_data["state"] = "item_id"
            bot.send_message(message.chat.id, "Введите position_id (ID позиции):")
            bot.register_next_step_handler(message, process_item_id_input)
        else:
            bot.send_message(message.chat.id, "❌ Не удалось получить позиции.")
            show_main_menu(message.chat.id, message=message)
    elif svc_type == "esim":
        details = get_esim_variant_details(api_key, api_secret, value)
        if details:
            products = details.get("products", [])
            file_obj = io.BytesIO(
                generate_esim_html_for_catalog(products).encode("utf-8")
            )
            file_obj.name = "esim_products.html"
            bot.send_document(message.chat.id, file_obj, caption="📱 Продукты eSIM")
            lines = ["📋 <b>Продукты:</b>"]
            for p in products:
                lines.append(
                    f"  • {p.get('name')} (ID: {p.get('id')}) – {p.get('price')} USD"
                )
            bot.send_message(message.chat.id, "\n".join(lines), parse_mode="HTML")
            user_data["state"] = "item_id"
            bot.send_message(message.chat.id, "Введите product_id (ID продукта):")
            bot.register_next_step_handler(message, process_item_id_input)
        else:
            bot.send_message(message.chat.id, "❌ Не удалось получить продукты eSIM.")
            show_main_menu(message.chat.id, message=message)
    elif svc_type == "steam_gift":
        details = get_steam_gift_game_details(api_key, api_secret, value)
        if details:
            editions = details.get("game", [])
            file_obj = io.BytesIO(
                generate_steam_gift_html(details, value).encode("utf-8")
            )
            file_obj.name = "steam_gift_editions.html"
            bot.send_document(message.chat.id, file_obj, caption="📦 Издания и регионы")
            lines = ["📋 <b>Издания и цены по регионам:</b>\n"]
            for ed in editions:
                pkg = ed.get("package_id")
                name = ed.get("edition")
                regions = ed.get("regions_info", [])
                reg_strs = [f"{r.get('region')} (${r.get('price')})" for r in regions]
                if (
                    "RU" in [r.get("region") for r in regions]
                    and "CIS" in str(name).upper()
                ):
                    reg_strs.append("UN (Страны СНГ)")
                lines.append(
                    f"• <b>{name}</b> (ID: <code>{pkg}</code>)\n"
                    f"🌍 {', '.join(reg_strs)}\n"
                )
            msg_text = "\n".join(lines)
            if len(msg_text) > 4000:
                msg_text = msg_text[:4000] + "\n\n... (полный список в HTML файле)"
            bot.send_message(message.chat.id, msg_text, parse_mode="HTML")
            user_data["steam_editions"] = editions
            user_data["state"] = "item_id"
            bot.send_message(message.chat.id, "Введите package_id (ID издания):")
            bot.register_next_step_handler(message, process_item_id_input)
        else:
            bot.send_message(message.chat.id, "❌ Не удалось получить издания.")
            show_main_menu(message.chat.id, message=message)
    else:
        user_data["state"] = "item_id"
        bot.send_message(message.chat.id, "Введите item_id:")
        bot.register_next_step_handler(message, process_item_id_input)


def process_item_id_input(message: types.Message):
    user_data = get_user_data(message.chat.id)
    user_data["item_id"] = (message.text or "").strip()
    if user_data.get("service_type") == "steam_gift":
        user_data["state"] = "steam_gift_region"
        bot.send_message(
            message.chat.id, "Введите регион (например, RU, KZ, UA или UN):"
        )
        bot.register_next_step_handler(message, process_steam_gift_region)
        return
    if user_data.get("service_type") == "mobile_refill":
        user_data["chat_id"] = message.chat.id
        start_mr_field_configuration(user_data)
        return
    user_data["state"] = "marker"
    bot.send_message(message.chat.id, "Введите уникальный маркер (например, ds5):")
    bot.register_next_step_handler(message, process_marker_input)


def process_steam_gift_region(message: types.Message):
    user_data = get_user_data(message.chat.id)
    region = (message.text or "").strip().upper()
    package_id = user_data.get("item_id")
    editions = user_data.get("steam_editions", [])
    valid_regions = []
    for ed in editions:
        if str(ed.get("package_id")) == str(package_id):
            valid_regions = [r.get("region") for r in ed.get("regions_info", [])]
            break
    if not valid_regions:
        bot.send_message(
            message.chat.id,
            f"❌ Для package_id <code>{package_id}</code> нет "
            f"доступных регионов. Выберите другой package_id.",
            parse_mode="HTML",
        )
        return
    if region == "UN":
        user_data["region"] = "UN"
        user_data["state"] = "steam_gift_type"
        bot.send_message(
            message.chat.id,
            "✅ Выбран виртуальный регион <b>UN (Страны СНГ)</b>.\n"
            "При оформлении заказа плагин отправит запрос с регионом "
            "<code>RU</code>.",
            parse_mode="HTML",
        )
        bot.send_message(
            message.chat.id, "Введите тип гифта: 1 (invite) или 2 (profile):"
        )
        bot.register_next_step_handler(message, process_steam_gift_type)
        return
    if region not in valid_regions:
        bot.send_message(
            message.chat.id,
            f"❌ Регион <code>{region}</code> недоступен для "
            f"package_id <code>{package_id}</code>.\n\n"
            f"✅ Доступные: <code>{', '.join(valid_regions)}</code>\n"
            f"💡 Также можно ввести <code>UN</code> (Страны СНГ).\n\n"
            f"Введите регион из списка:",
            parse_mode="HTML",
        )
        bot.register_next_step_handler(message, process_steam_gift_region)
        return
    user_data["region"] = region
    user_data["state"] = "steam_gift_type"
    bot.send_message(message.chat.id, "Введите тип гифта: 1 (invite) или 2 (profile):")
    bot.register_next_step_handler(message, process_steam_gift_type)


def process_steam_gift_type(message: types.Message):
    user_data = get_user_data(message.chat.id)
    choice = (message.text or "").strip()
    if choice in ("1", "invite"):
        gift_type = "invite"
    elif choice in ("2", "profile"):
        gift_type = "profile"
    else:
        bot.send_message(message.chat.id, "❌ Введите 1 или 2.")
        bot.register_next_step_handler(message, process_steam_gift_type)
        return
    user_data["steam_gift_type"] = gift_type
    user_data["state"] = "marker"
    bot.send_message(message.chat.id, "Введите уникальный маркер (например, ds5):")
    bot.register_next_step_handler(message, process_marker_input)


def process_marker_input(message: types.Message):
    user_data = get_user_data(message.chat.id)
    marker = (message.text or "").strip()
    if not marker:
        bot.send_message(message.chat.id, "❌ Маркер не может быть пустым.")
        bot.register_next_step_handler(message, process_marker_input)
        return
    if not re.fullmatch(r"[A-Za-z0-9_\-]+", marker):
        bot.send_message(
            message.chat.id,
            "❌ Маркер может содержать только латиницу, цифры, _ и -.\n"
            "Например: <code>tg_views_934</code> или <code>ds5</code>",
            parse_mode="HTML",
        )
        bot.register_next_step_handler(message, process_marker_input)
        return
    if len(marker) < 3:
        bot.send_message(
            message.chat.id,
            "⚠️ Маркер слишком короткий. Не короче 3 символов, "
            "чтобы избежать случайного совпадения с текстом описания.\n\n"
            "Например: <code>tg_1</code> или <code>ds5</code>",
            parse_mode="HTML",
        )
        bot.register_next_step_handler(message, process_marker_input)
        return
    if db.find_lot_by_marker(marker):
        bot.send_message(message.chat.id, "❌ Такой маркер уже используется.")
        bot.register_next_step_handler(message, process_marker_input)
        return
    user_data["marker"] = marker
    lot_data = {
        "lot_id": user_data.get("lot_id"),
        "lot_title": f"Лот {marker}",
        "game_name": user_data.get("game_name", ""),
        "service_type": user_data.get("service_type"),
        "service_id": user_data.get("service_id", ""),
        "item_id": user_data.get("item_id", ""),
        "marker": marker,
        "region": user_data.get("region"),
        "steam_gift_type": user_data.get("steam_gift_type"),
        "fields": user_data.get("fields", []),
        "markup_percent": 0.0,
    }
    if user_data.get("service_type") == "mobile_refill":
        lot_data["fields"] = {
            "fields": user_data.get("mr_fields_config", []),
            "servers": user_data.get("mr_server_options", []),
        }
    if user_data.get("service_type") == "steam_refill":
        lot_data.update(
            {
                "steam_currency_id": user_data.get("steam_currency_id"),
                "steam_rate": user_data.get("steam_rate"),
                "steam_price_usd_per_unit": user_data.get("steam_price_usd_per_unit"),
                "steam_mode": user_data.get("steam_mode"),
                "steam_quantity": user_data.get("steam_quantity"),
                "steam_amount_usd": user_data.get("steam_amount_usd"),
                "steam_price_rub_per_unit": user_data.get("steam_price_rub_per_unit"),
            }
        )
    try:
        offer = cardinal_instance.account.get_lot_fields(int(lot_data["lot_id"]))
        lot_data["node_id"] = int(offer.fields.get("node_id") or offer.subcategory.id)
    except Exception:
        lot_data["node_id"] = None
    db.add_or_update_lot(lot_data)
    bot.send_message(
        message.chat.id,
        f"✅ Лот добавлен!\n\n"
        f"📌 <b>Маркер для описания лота на FunPay:</b>\n"
        f"<code>ds: {marker}</code>\n\n"
        f"⚠️ Обязательно указывайте префикс <code>ds:</code> — "
        f"иначе плагин не распознает заказ.",
        parse_mode="HTML",
    )
    show_main_menu(message.chat.id, message=message)


# ---------------------------------------------------------------- настройка полей MR


def start_mr_field_configuration(user_data):
    details = user_data.get("mr_details", {})
    fields = details.get("fields") or {}
    servers = details.get("servers") or {}

    def extract_config(data):
        config_list = []
        if isinstance(data, dict):
            for key, val in data.items():
                if isinstance(val, str):
                    label = val
                elif isinstance(val, dict) and "label" in val:
                    label = val["label"]
                else:
                    label = key
                config_list.append({"key": key, "label": label, "default": None})
        elif isinstance(data, list):
            for item in data:
                if isinstance(item, str):
                    config_list.append({"key": item, "label": item, "default": None})
                elif isinstance(item, dict):
                    key = item.get("key")
                    config_list.append(
                        {"key": key, "label": item.get("label", key), "default": None}
                    )
        return config_list

    fields_config = extract_config(fields)
    server_options = []
    if isinstance(servers, dict):
        server_options = list(servers.keys())
    elif isinstance(servers, list):
        for item in servers:
            if isinstance(item, str):
                server_options.append(item)
            elif isinstance(item, dict):
                k = item.get("key") or item.get("name")
                if k:
                    server_options.append(k)
    user_data["mr_fields_config"] = fields_config
    user_data["mr_server_options"] = server_options
    user_data["mr_pending_fields"] = fields_config.copy()
    ask_mr_next_label(user_data)


def ask_mr_next_label(user_data):
    if user_data["mr_pending_fields"]:
        field_info = user_data["mr_pending_fields"].pop(0)
        key = field_info["key"]
        user_data["current_mr_key"] = key
        user_data["current_mr_type"] = "field"
        bot.send_message(
            user_data["chat_id"],
            f"Поле <code>{key}</code>. Текущее название: <b>{field_info['label']}</b>.\n\n"
            f"Введите новое название для покупателя или отправьте '-', "
            f"чтобы оставить как есть:",
            parse_mode="HTML",
        )
        bot.register_next_step_handler_by_chat_id(
            user_data["chat_id"], process_mr_label
        )
        return
    user_data["mr_pending_fields"] = user_data["mr_fields_config"].copy()
    ask_mr_next_default(user_data)


def process_mr_label(message):
    user_data = get_user_data(message.chat.id)
    label = (message.text or "").strip()
    key = user_data["current_mr_key"]
    if label != "-" and label:
        for f in user_data["mr_fields_config"]:
            if f["key"] == key:
                f["label"] = label
                break
    ask_mr_next_label(user_data)


def ask_mr_next_default(user_data):
    if user_data["mr_pending_fields"]:
        field_info = user_data["mr_pending_fields"].pop(0)
        key = field_info["key"]
        user_data["current_mr_key"] = key
        user_data["current_mr_type"] = "field"
        bot.send_message(
            user_data["chat_id"],
            f"Введите значение по умолчанию для поля <b>{field_info['label']}</b> "
            f"(или '-' чтобы спрашивать у покупателя):",
            parse_mode="HTML",
        )
        bot.register_next_step_handler_by_chat_id(
            user_data["chat_id"], process_mr_default
        )
        return
    user_data["state"] = "marker"
    bot.send_message(user_data["chat_id"], "Введите уникальный маркер (например, ds5):")
    bot.register_next_step_handler_by_chat_id(
        user_data["chat_id"], process_marker_input
    )


def process_mr_default(message):
    user_data = get_user_data(message.chat.id)
    value = (message.text or "").strip()
    key = user_data["current_mr_key"]
    default = None if value == "-" else value
    for f in user_data["mr_fields_config"]:
        if f["key"] == key:
            f["default"] = default
            break
    ask_mr_next_default(user_data)


# ---------------------------------------------------------------- Steam Refill


def process_steam_currency_input(message: types.Message):
    user_data = get_user_data(message.chat.id)
    choice = (message.text or "").strip().upper()
    rates = user_data.get("steam_rates", {})
    if choice == "USD":
        rate = 1.0
        price_usd_per_unit = 1.0
    else:
        if choice not in rates:
            bot.send_message(
                message.chat.id, "❌ Валюта не найдена. Введите код из списка."
            )
            bot.register_next_step_handler(message, process_steam_currency_input)
            return
        rate = float(rates[choice])
        if rate <= 0:
            bot.send_message(message.chat.id, "❌ Некорректный курс валюты.")
            return
        price_usd_per_unit = 1.0 / rate
    user_data["steam_currency_id"] = choice
    user_data["steam_rate"] = rate
    user_data["steam_price_usd_per_unit"] = price_usd_per_unit
    user_data["state"] = "steam_mode"
    kb = InlineKeyboardMarkup(row_width=2)
    kb.add(
        InlineKeyboardButton(
            "Фиксированное количество", callback_data="dh_steam_fixed"
        ),
        InlineKeyboardButton("За единицу товара", callback_data="dh_steam_per_unit"),
    )
    bot.send_message(message.chat.id, "Выберите режим пополнения:", reply_markup=kb)


def handle_steam_mode_callback(call: types.CallbackQuery):
    user_data = get_user_data(call.message.chat.id)
    if call.data == "dh_steam_fixed":
        user_data["state"] = "steam_fixed_qty"
        bot.edit_message_text(
            "Введите фиксированное количество единиц валюты (например, 100):",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
        )
        bot.register_next_step_handler(call.message, process_steam_fixed_qty)
    elif call.data == "dh_steam_per_unit":
        user_data["state"] = "steam_price_per_unit"
        bot.edit_message_text(
            "Введите цену продажи за 1 единицу валюты в рублях (например, 1.5):",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
        )
        bot.register_next_step_handler(call.message, process_steam_price_per_unit)
    bot.answer_callback_query(call.id)


def process_steam_fixed_qty(message: types.Message):
    user_data = get_user_data(message.chat.id)
    try:
        qty = int(message.text.strip())
        if qty <= 0:
            raise ValueError
    except Exception:
        bot.send_message(message.chat.id, "❌ Введите положительное целое число.")
        bot.register_next_step_handler(message, process_steam_fixed_qty)
        return
    price_usd_per_unit = user_data.get("steam_price_usd_per_unit", 0)
    user_data["steam_mode"] = "fixed"
    user_data["steam_quantity"] = qty
    user_data["steam_amount_usd"] = qty * price_usd_per_unit
    user_data["state"] = "marker"
    bot.send_message(message.chat.id, "Введите уникальный маркер (например, ds5):")
    bot.register_next_step_handler(message, process_marker_input)


def process_steam_price_per_unit(message: types.Message):
    user_data = get_user_data(message.chat.id)
    try:
        price_rub = float(message.text.strip().replace(",", "."))
        if price_rub <= 0:
            raise ValueError
    except Exception:
        bot.send_message(message.chat.id, "❌ Введите положительное число.")
        bot.register_next_step_handler(message, process_steam_price_per_unit)
        return
    user_data["steam_mode"] = "per_unit"
    user_data["steam_price_rub_per_unit"] = price_rub
    user_data["state"] = "marker"
    bot.send_message(message.chat.id, "Введите уникальный маркер (например, ds5):")
    bot.register_next_step_handler(message, process_marker_input)


# ---------------------------------------------------------------- callbacks


def handle_callbacks(call: types.CallbackQuery):
    if not catalog_is_authorized_call(call):
        return bot.answer_callback_query(call.id, "Недоступно")
    if not ready():
        bot.answer_callback_query(call.id, "Дождись запуска Cardinal")
        return
    data = call.data
    if data.startswith("dh_panel_"):
        return panel_action(call)
    if data.startswith("dh_fin_") or data in ("dh_restore", "dh_stats", "dh_balance"):
        if data == "dh_stats":
            return show_stats(call)
        if data == "dh_balance":
            return show_balance(call)
        bot.answer_callback_query(call.id)
        if data == "dh_restore":
            restore_dialogs(cardinal_instance)
            bot.send_message(
                call.message.chat.id, f"Активных диалогов {len(pending_dialogs)}."
            )
            return
        key = data.removeprefix("dh_fin_")
        if key in FINANCE_OPTIONS:
            label, _, limit, hint = FINANCE_OPTIONS[key]
            low = -50 if key == "offset" else 0
            prompt = bot.send_message(
                call.message.chat.id,
                f"{label}. Введите от {low} до {limit}. {hint}. /cancel для отмены.",
            )
            bot.register_next_step_handler(
                prompt, finance_input, key, call.from_user.id
            )
        return
    if data in (
        "dh_catalog_mobile",
        "dh_catalog_voucher",
        "dh_catalog_esim",
        "dh_catalog_steam_gift",
    ):
        return show_catalog_type(call)
    if data.startswith("dh_catalog"):
        return handle_catalog_callback(call)
    if data == "dh_close":
        try:
            bot.delete_message(call.message.chat.id, call.message.message_id)
        except Exception:
            pass
        bot.answer_callback_query(call.id, "Меню закрыто")
        return
    if data == "dh_menu":
        show_main_menu(call.message.chat.id, callback=call)
        bot.answer_callback_query(call.id)
        return
    if data == "dh_add_lot":
        return start_add_lot(call)
    if data.startswith("dh_svc_"):
        return select_service_type(call)
    if data in ("dh_steam_fixed", "dh_steam_per_unit"):
        return handle_steam_mode_callback(call)
    if data == "dh_lots":
        show_lots(call, page=0)
        bot.answer_callback_query(call.id)
        return
    if data.startswith("dh_lots_page_"):
        show_lots(call, page=int(data.removeprefix("dh_lots_page_")))
        bot.answer_callback_query(call.id)
        return
    if data == "dh_del_lot":
        bot.answer_callback_query(call.id)
        show_lot_delete_menu(call, page=0)
        return
    if data.startswith("dh_del_page_"):
        show_lot_delete_menu(call, page=int(data.removeprefix("dh_del_page_")))
        bot.answer_callback_query(call.id)
        return
    if data.startswith("dh_del_confirm_"):
        return delete_lot_final(call)
    if data.startswith("dh_del_"):
        return confirm_delete_lot(call)
    if data.startswith("dh_one_"):
        return single_lot(call)
    if data == "dh_lot_settings":
        bot.answer_callback_query(call.id)
        lot_settings_menu(call, page=0)
        return
    if data.startswith("dh_settings_page_"):
        lot_settings_menu(call, page=int(data.removeprefix("dh_settings_page_")))
        bot.answer_callback_query(call.id)
        return
    if data == "dh_noop":
        bot.answer_callback_query(call.id)
        return
    if data == "dh_toggle_refund":
        return toggle_refund(call)
    if data == "dh_refund_yes":
        return set_refund(call, True)
    if data == "dh_refund_no":
        return set_refund(call, False)
    if data.startswith("dh_toggle_"):
        return toggle_lot(call)
    if data == "dh_token":
        return request_token(call)
    if data == "dh_markup":
        return show_markup_menu(call)
    if data.startswith("dh_markup_"):
        key = data.removeprefix("dh_markup_")
        if key in MARKUP_LABELS:
            request_markup(call, key)
        return
    if data == "dh_update_prices":
        threading.Thread(
            target=update_prices_command, args=(call,), daemon=True
        ).start()
        return
    if data == "dh_history":
        bot.answer_callback_query(call.id)
        show_history(call)
        return
    if data == "dh_instruction":
        show_instruction(call)
        return
    bot.answer_callback_query(call.id, "Неизвестная команда")


def _build_pagination_kb(current_page, total_pages, callback_prefix):
    kb = InlineKeyboardMarkup(row_width=3)
    nav = []
    if current_page > 0:
        nav.append(
            InlineKeyboardButton(
                "◀️", callback_data=f"{callback_prefix}{current_page - 1}"
            )
        )
    else:
        nav.append(InlineKeyboardButton("·", callback_data="dh_noop"))
    nav.append(
        InlineKeyboardButton(
            f"{current_page + 1}/{total_pages}", callback_data="dh_noop"
        )
    )
    if current_page < total_pages - 1:
        nav.append(
            InlineKeyboardButton(
                "▶️", callback_data=f"{callback_prefix}{current_page + 1}"
            )
        )
    else:
        nav.append(InlineKeyboardButton("·", callback_data="dh_noop"))
    kb.row(*nav)
    return kb


def show_lots(call, page=0):
    lots = db.get_all_lots(only_active=False)
    if not lots:
        bot.edit_message_text(
            "📋 Список лотов пуст.",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=back_menu(),
        )
        return
    total_pages = (len(lots) + LOTS_PER_PAGE - 1) // LOTS_PER_PAGE
    page = max(0, min(page, total_pages - 1))
    page_lots = lots[page * LOTS_PER_PAGE : (page + 1) * LOTS_PER_PAGE]
    text = f"📋 <b>Список лотов</b> (стр. {page + 1}/{total_pages}, всего: {len(lots)})\n\n"
    for lot in page_lots:
        status = "✅" if lot["active"] else "❌"
        text += (
            f"{status} <b>{lot['game_name']}</b>\n"
            f"🆔 {lot['lot_id']} | 🏷️ <code>ds: {lot['marker']}</code>\n\n"
        )
    kb = _build_pagination_kb(page, total_pages, "dh_lots_page_")
    kb.add(InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"))
    try:
        bot.edit_message_text(
            text,
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=kb,
            parse_mode="HTML",
        )
    except Exception as error:
        if "message is not modified" not in str(error):
            logger.error("Ошибка отображения списка лотов: %s", type(error).__name__)


def show_lot_delete_menu(call, page=0):
    lots = db.get_all_lots(only_active=False)
    if not lots:
        bot.edit_message_text(
            "Нет лотов.",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=back_menu(),
        )
        return
    total_pages = (len(lots) + LOTS_PER_PAGE - 1) // LOTS_PER_PAGE
    page = max(0, min(page, total_pages - 1))
    page_lots = lots[page * LOTS_PER_PAGE : (page + 1) * LOTS_PER_PAGE]
    kb = InlineKeyboardMarkup(row_width=1)
    for lot in page_lots:
        kb.add(
            InlineKeyboardButton(
                f"🗑️ {lot['lot_id']} [ds: {lot['marker']}]",
                callback_data=f"dh_del_{lot['lot_id']}",
            )
        )
    for row in _build_pagination_kb(page, total_pages, "dh_del_page_").keyboard:
        kb.row(*row)
    kb.add(InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"))
    try:
        bot.edit_message_text(
            f"🗑️ <b>Выберите лот для удаления</b> (стр. {page + 1}/{total_pages}):",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=kb,
            parse_mode="HTML",
        )
    except Exception as error:
        if "message is not modified" not in str(error):
            logger.error("Ошибка меню удаления: %s", type(error).__name__)


def confirm_delete_lot(call):
    lot_id = call.data.removeprefix("dh_del_")
    kb = InlineKeyboardMarkup(row_width=2)
    kb.add(
        InlineKeyboardButton("✅ Да", callback_data=f"dh_del_confirm_{lot_id}"),
        InlineKeyboardButton("❌ Нет", callback_data="dh_del_lot"),
    )
    bot.edit_message_text(
        f"Удалить привязку лота {lot_id}? Сам лот на FunPay останется.",
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        reply_markup=kb,
    )
    bot.answer_callback_query(call.id)


def delete_lot_final(call):
    lot_id = call.data.removeprefix("dh_del_confirm_")
    db.delete_lot(lot_id)
    bot.answer_callback_query(call.id, f"✅ Привязка {lot_id} удалена")
    show_lot_delete_menu(call, page=0)


def edit_label(message, uid, lid):
    if not catalog_is_authorized(message) or message.from_user.id != uid:
        return
    chat = message.chat.id
    text = (message.text or "").strip()
    if text.startswith("/"):
        return
    key, sep, label = text.partition("|")
    key, label = key.strip(), label.strip()
    if not sep or not 1 <= len(label) <= 80 or any(ch in label for ch in "\r\n<>"):
        bot.send_message(chat, "Введите ключ и подпись через | в одной строке.")
        return
    with lot_write_lock, db_lock, db._get_connection() as conn:
        for saved in conn.execute(
            "SELECT payload FROM dh_dialogs WHERE owner=?", (owner(),)
        ):
            if str(json.loads(saved[0]).get("lot", {}).get("lot_id")) == str(lid):
                bot.send_message(chat, "Дождитесь завершения диалога по этому лоту.")
                return
        row = conn.execute("SELECT fields FROM lots WHERE lot_id=?", (lid,)).fetchone()
        fields = json.loads(row[0]) if row else None
        if not isinstance(fields, dict):
            return
        for f in fields.get("fields", []):
            if f["key"] == key:
                f["label"] = label
                conn.execute(
                    "UPDATE lots SET fields=? WHERE lot_id=?",
                    (json.dumps(fields, ensure_ascii=False), lid),
                )
                conn.commit()
                break
        else:
            bot.send_message(chat, "Такого поля нет.")
            return
    bot.send_message(chat, "Подпись сохранена для новых заказов.")


def single_lot(call):
    """ЗАЧЕМ: раньше callback_data собиралась через пробел, а парсилась через подчёркивание —
    панель лота не открывалась ни из списка, ни из настроек."""
    chat = call.message.chat.id
    if not catalog_is_authorized_call(call):
        bot.answer_callback_query(call.id, "Недоступно")
        return
    bot.answer_callback_query(call.id)
    parts = call.data.removeprefix("dh_one_").split("_", 1)
    if len(parts) != 2:
        return
    op, lid = parts
    if not lid.isdecimal():
        return
    try:
        with lot_write_lock:
            lot = db.get_lot(lid)
            if not lot:
                raise ValueError("Лот не найден")
            if op == "label":
                opts = lot.get("fields") or {}
                lines = [
                    str(f["key"]) + " | " + str(f.get("label") or f["key"])
                    for f in opts.get("fields", [])
                ]
                prompt = bot.send_message(
                    chat,
                    "Отправьте одну строку с новой подписью. "
                    "/cancel для отмены.\n" + "\n".join(lines),
                    parse_mode=None,
                )
                bot.register_next_step_handler(
                    prompt, edit_label, call.from_user.id, lid
                )
                return
            account = cardinal_instance.account
            offer = account.get_lot_fields(int(lid))
            marks = {
                m.casefold() for m in MARKER_RE.findall(offer.description_ru or "")
            }
            if (
                not lot["marker"]
                or offer.auto_delivery
                or lot["marker"].casefold() not in marks
            ):
                bot.send_message(chat, "Проверьте метку ds и встроенную выдачу FunPay.")
                return
            if op == "view":
                kb = InlineKeyboardMarkup(row_width=1)

                def button(label, action):
                    kb.add(
                        InlineKeyboardButton(
                            label, callback_data=f"dh_one_{action}_{lid}"
                        )
                    )

                if offer.active:
                    button("Скрыть на FunPay", "hide")
                else:
                    button("Включить по текущей цене", "show")
                button("Пересчитать цену", "price")
                if lot["service_type"] == "mobile_refill":
                    button("Подписи полей", "label")
                kb.add(
                    InlineKeyboardButton(
                        "Пауза / запуск автовыдачи", callback_data=f"dh_toggle_{lid}"
                    ),
                    InlineKeyboardButton("Меню", callback_data="dh_menu"),
                )
                bot.send_message(
                    chat,
                    f"{lot['lot_title'] or lot['game_name']} • {lid}\n"
                    f"Цена {offer.price} {offer.currency.code}\n"
                    f"FunPay — {'активен' if offer.active else 'скрыт'}\n"
                    f"Автовыдача — {'включена' if lot['active'] else 'пауза'}",
                    reply_markup=kb,
                    parse_mode=None,
                )
                return
            if op == "price":
                if offer.currency.code.lower() != "rub":
                    bot.send_message(chat, "Пересчёт поддерживается для RUB.")
                    return
                price = calculate_lot_price_rub(lot, config)
                if not price or not math.isfinite(price) or price <= 0:
                    bot.send_message(chat, "Не удалось проверить цену.")
                    return
                offer.price = price
                account.save_lot(offer)
                db.set_current_price(lid, price)
                bot.send_message(chat, f"Цена {lid} обновлена до {price} ₽.")
                return
            if op not in ("hide", "show"):
                return
            if op == "show":
                if (
                    not lot["active"]
                    or not config.get("api_key")
                    or not config.get("api_secret")
                ):
                    bot.send_message(
                        chat, "Сначала включите автовыдачу и настройте ключи."
                    )
                    return
                service = lot["service_type"]
                if service in ("voucher", "esim"):
                    getter = (
                        get_voucher_product_details
                        if service == "voucher"
                        else get_esim_variant_details
                    )
                    details = (
                        getter(
                            config["api_key"], config["api_secret"], lot["service_id"]
                        )
                        or {}
                    )
                    collection = "variations" if service == "voucher" else "products"
                    stock = next(
                        (
                            x.get("stock")
                            for x in details.get(collection, [])
                            if str(x.get("id")) == str(lot["item_id"])
                        ),
                        None,
                    )
                    if not str(stock).isdigit() or int(stock) < 1:
                        bot.send_message(chat, "Положительный остаток не подтверждён.")
                        return
                    if offer.amount is not None:
                        offer.amount = int(stock)
                elif game_topup(lot):
                    details = (
                        get_mobile_refill_game_details(
                            config["api_key"], config["api_secret"], lot["service_id"]
                        )
                        or {}
                    )
                    selected = [
                        x
                        for x in details.get("positions", [])
                        if str(x.get("id")) == str(lot["item_id"])
                    ]
                    if len(selected) != 1 or not supplier_amount(lot, selected[0]):
                        bot.send_message(chat, "Доступность доната не подтверждена.")
                        return
                    if offer.amount is not None:
                        offer.amount = INFINITE
            offer.active = op == "show"
            account.save_lot(offer)
            with db_lock, db._get_connection() as conn:
                conn.execute(
                    "DELETE FROM stock_hidden_lots WHERE account_id=? AND lot_id=?",
                    (owner(), lid),
                )
                conn.commit()
            bot.send_message(
                chat, f"Лот {lid} " + ("включён." if offer.active else "скрыт.")
            )
    except Exception:
        bot.send_message(
            chat, "Проверьте лот и его настройки на FunPay. Операция не подтверждена."
        )


def lot_settings_menu(call, page=0):
    lots = db.get_all_lots(only_active=False)
    if not lots:
        bot.edit_message_text(
            "Нет лотов.",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=back_menu(),
        )
        return
    total_pages = (len(lots) + LOTS_PER_PAGE - 1) // LOTS_PER_PAGE
    page = max(0, min(page, total_pages - 1))
    page_lots = lots[page * LOTS_PER_PAGE : (page + 1) * LOTS_PER_PAGE]
    kb = InlineKeyboardMarkup(row_width=1)
    for lot in page_lots:
        status = "✅" if lot["active"] else "❌"
        title = (lot["lot_title"] or lot["game_name"] or lot["marker"])[:38]
        kb.add(
            InlineKeyboardButton(
                f"{status} {lot['lot_id']} · {title}",
                callback_data=f"dh_one_view_{lot['lot_id']}",
            )
        )
    for row in _build_pagination_kb(page, total_pages, "dh_settings_page_").keyboard:
        kb.row(*row)
    kb.add(InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"))
    try:
        bot.edit_message_text(
            f"⚙️ <b>Настройки лотов</b> (стр. {page + 1}/{total_pages}):\n"
            f"Выберите лот. Значок показывает состояние автовыдачи.",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=kb,
            parse_mode="HTML",
        )
    except Exception as error:
        if "message is not modified" not in str(error):
            logger.error("Ошибка меню настроек: %s", type(error).__name__)


def toggle_lot(call):
    lot_id = call.data.removeprefix("dh_toggle_")
    lot = db.get_lot(lot_id)
    if lot:
        with lot_write_lock:
            db.set_active(lot_id, not lot["active"])
        bot.answer_callback_query(
            call.id, f"Лот {'включён' if not lot['active'] else 'выключен'}"
        )
        lot_settings_menu(call, page=0)


# ---------------------------------------------------------------- ключи API


def request_token(call):
    prompt = bot.send_message(
        call.message.chat.id,
        "🔑 Введите API Key DesslyHub.\n"
        "Бот удалит сообщение. Если удалить не удастся — ключ не сохранится.",
    )
    bot.register_next_step_handler(prompt, process_api_key_step)
    bot.answer_callback_query(call.id)


def process_api_key_step(message):
    if not catalog_is_authorized(message):
        return
    # ЗАЧЕМ: сначала удаляем сообщение. Не получилось — ключ не принимаем.
    try:
        if not bot.delete_message(message.chat.id, message.message_id):
            raise RuntimeError("delete")
    except Exception:
        bot.send_message(
            message.chat.id,
            "Не удалось удалить сообщение с ключом. Удали его вручную и повтори.",
        )
        return
    user_data = get_user_data(message.chat.id)
    user_data["api_key"] = (message.text or "").strip()
    prompt = bot.send_message(message.chat.id, "🔐 Введите API Secret DesslyHub:")
    bot.register_next_step_handler(prompt, process_api_secret_step)


def process_api_secret_step(message):
    if not catalog_is_authorized(message):
        return
    try:
        if not bot.delete_message(message.chat.id, message.message_id):
            raise RuntimeError("delete")
    except Exception:
        bot.send_message(
            message.chat.id,
            "Не удалось удалить сообщение с секретом. Ключи не сохранены.",
        )
        return
    user_data = get_user_data(message.chat.id)
    api_key = user_data.pop("api_key", "")
    api_secret = (message.text or "").strip()
    if not api_key or not api_secret:
        bot.send_message(message.chat.id, "Пустой ключ или секрет. Начните заново.")
        return
    if get_dessly_balance(api_key, api_secret) is None:
        bot.send_message(
            message.chat.id, "DesslyHub не подтвердил ключи. Они не сохранены."
        )
        return
    config["api_key"], config["api_secret"] = api_key, api_secret
    save_settings(config)
    bot.send_message(message.chat.id, "✅ API ключи проверены и сохранены!")
    show_main_menu(message.chat.id, message=message)


# ---------------------------------------------------------------- разделы меню


def show_balance(call):
    bot.answer_callback_query(call.id)
    data = None
    if config.get("api_key") and config.get("api_secret"):
        data = get_dessly_balance(config["api_key"], config["api_secret"])
    text = "Баланс недоступен. Проверьте API-ключи и соединение."
    if isinstance(data, dict) and "available_balance" in data:
        text = (
            f"💰 Баланс DesslyHub, USD\nТекущий {data.get('balance', '—')}\n"
            f"Доступно {data['available_balance']}\nРезерв {data.get('reserve', '—')}\n"
            f"Овердрафт {data.get('overdraft', '—')}"
        )
    bot.edit_message_text(
        text + "\n\n" + preferences_text(),
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        reply_markup=finance_buttons(),
        parse_mode=None,
    )


def show_catalog_menu(call):
    kb = InlineKeyboardMarkup(row_width=1)
    kb.add(
        InlineKeyboardButton("🎟 Ваучеры", callback_data="dh_catalog_voucher"),
        InlineKeyboardButton("📱 Пополнения", callback_data="dh_catalog_mobile"),
        InlineKeyboardButton("📶 eSIM", callback_data="dh_catalog_esim"),
        InlineKeyboardButton("🎁 Steam Gift", callback_data="dh_catalog_steam_gift"),
        InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"),
    )
    bot.edit_message_text(
        "📂 <b>Каталог</b>\n\nВыберите тип:",
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        reply_markup=kb,
        parse_mode="HTML",
    )
    bot.answer_callback_query(call.id)


def show_catalog_type(call):
    typ = call.data.removeprefix("dh_catalog_")
    api_key = config.get("api_key")
    api_secret = config.get("api_secret")
    if not api_key or not api_secret:
        bot.answer_callback_query(call.id, "Установите API ключи", show_alert=True)
        return
    if typ == "voucher":
        items = get_voucher_products(api_key, api_secret)
        html = generate_voucher_products_html(items) if items else ""
        filename = "voucher_catalog.html"
    elif typ == "mobile":
        items = get_mobile_refill_games(api_key, api_secret)
        html = generate_games_html(items) if items else ""
        filename = "mobile_catalog.html"
    elif typ == "esim":
        items = get_esim_products(api_key, api_secret)
        html = generate_esim_html_for_catalog(items) if items else ""
        filename = "esim_catalog.html"
    elif typ == "steam_gift":
        items = get_steam_gift_games(api_key, api_secret)
        html = generate_steam_gift_games_html(items) if items else ""
        filename = "steam_gift_catalog.html"
    else:
        bot.answer_callback_query(call.id, "Неизвестный тип", show_alert=True)
        return
    if html:
        file_obj = io.BytesIO(html.encode("utf-8"))
        file_obj.name = filename
        bot.send_document(
            call.message.chat.id, file_obj, caption=f"📊 Каталог {typ.upper()}"
        )
    else:
        bot.send_message(call.message.chat.id, "Каталог пуст.")
    bot.answer_callback_query(call.id)


def show_markup_menu(call):
    settings = load_settings()
    keyboard = InlineKeyboardMarkup(row_width=1)
    for key, label in MARKUP_LABELS.items():
        value = settings.get(key, 0.0 if key == "markup_percent" else None)
        current = "по настройкам лотов" if value is None else f"{value:g}%"
        keyboard.add(
            InlineKeyboardButton(
                f"{label} · {current}", callback_data=f"dh_markup_{key}"
            )
        )
    keyboard.add(InlineKeyboardButton("🔙 Назад", callback_data="dh_menu"))
    bot.answer_callback_query(call.id)
    bot.edit_message_text(
        "Выберите наценку. Отдельная наценка имеет приоритет для выбранной группы.",
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        reply_markup=keyboard,
    )


def request_markup(call, key):
    label = MARKUP_LABELS[key]
    hint = (
        ""
        if key == "markup_percent"
        else " Отправьте «сброс», чтобы вернуть прежний расчёт."
    )
    bot.answer_callback_query(call.id)
    prompt = bot.send_message(
        call.message.chat.id,
        f"{label}. Введите процент, например 10,5. Допустимо 0.{hint}",
    )
    bot.register_next_step_handler(prompt, process_markup_input, key, call.from_user.id)


def process_markup_input(message, key, user_id):
    global config
    if not catalog_is_authorized(message) or message.from_user.id != user_id:
        return
    text = (getattr(message, "text", None) or "").strip().lower()
    if text == "сброс" and key != "markup_percent":
        value = None
    else:
        try:
            value = float(text.replace(",", "."))
            if not math.isfinite(value) or value < 0:
                raise ValueError
        except ValueError:
            prompt = bot.send_message(
                message.chat.id, "Введите неотрицательное число, например 10,5."
            )
            bot.register_next_step_handler(prompt, process_markup_input, key, user_id)
            return
    settings = load_settings()
    settings[key] = value
    save_settings(settings)
    config = settings
    result = "сброшена" if value is None else f"установлена на {value:g}%"
    bot.send_message(
        message.chat.id,
        f"{MARKUP_LABELS[key]} {result}. "
        f"Цены изменятся при следующем обновлении. "
        f"Чтобы пересчитать сейчас, нажмите «Обновить».",
    )
    show_main_menu(message.chat.id, message=message)


def update_prices_command(call):
    bot.answer_callback_query(call.id, "⏳ Обновляю цены...")
    total_before = len(db.get_all_lots(only_active=True))
    success, fail, failed_ids = update_all_prices()
    lines = [
        "💹 <b>Обновление цен завершено</b>",
        "",
        f"📦 Всего лотов: <b>{total_before}</b>",
        f"✅ Успешно: <b>{success}</b>",
        f"❌ Ошибок: <b>{fail}</b>",
    ]
    if failed_ids:
        lines.append("")
        lines.append("⚠️ <b>ID лотов с ошибкой:</b>")
        lines.extend(f"  • <code>{lid}</code>" for lid in failed_ids[:15])
        if len(failed_ids) > 15:
            lines.append(f"  • ...и ещё {len(failed_ids) - 15}")
    bot.send_message(call.message.chat.id, "\n".join(lines), parse_mode="HTML")


def show_stats(call):
    orders = db.get_all_orders()
    total = len(orders)
    completed = sum(1 for o in orders if o.get("status") == "completed")
    failed = sum(1 for o in orders if o.get("status") in FAILURE_STATUSES)
    pending = total - completed - failed
    text = (
        f"Всего {total} · выполнено {completed} · ошибок {failed} · "
        f"в обработке {pending}\n\n" + profit_report() + "\n\n" + preferences_text()
    )
    kb = finance_buttons()
    kb.row(InlineKeyboardButton("💬 Восстановить диалоги", callback_data="dh_restore"))
    bot.edit_message_text(
        text,
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        parse_mode="HTML",
        reply_markup=kb,
    )
    bot.answer_callback_query(call.id)


def toggle_refund(call):
    current = bool(config.get("auto_refund", True))
    status = "✅ ВКЛЮЧЁН" if current else "❌ ВЫКЛЮЧЕН"
    action = "выключить" if current else "включить"
    kb = InlineKeyboardMarkup(row_width=2)
    kb.add(
        InlineKeyboardButton(
            "✅ Да", callback_data="dh_refund_no" if current else "dh_refund_yes"
        ),
        InlineKeyboardButton(
            "❌ Нет", callback_data="dh_refund_yes" if current else "dh_refund_no"
        ),
    )
    text = (
        f"🔄 <b>Автовозврат</b>\n\nТекущее состояние: <b>{status}</b>\n\n"
        f"Автовозврат возможен при отказе до создания заказа. При тайм-ауте или ошибке "
        f"уже созданного заказа нужна ручная сверка.\n\nХотите {action} автовозврат?"
    )
    try:
        bot.edit_message_text(
            text,
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=kb,
            parse_mode="HTML",
        )
    except Exception as error:
        if "message is not modified" not in str(error):
            logger.error("Ошибка редактирования: %s", type(error).__name__)
    bot.answer_callback_query(call.id)


def set_refund(call, enabled: bool):
    config["auto_refund"] = bool(enabled)
    save_settings(config)
    bot.answer_callback_query(
        call.id, f"✅ Автовозврат {'включён' if enabled else 'выключен'}"
    )
    show_main_menu(call.message.chat.id, callback=call)


def show_history(call):
    orders = db.get_all_orders()
    if not orders:
        bot.edit_message_text(
            "📜 История заказов пуста.",
            chat_id=call.message.chat.id,
            message_id=call.message.message_id,
            reply_markup=back_menu(),
        )
        return
    with db_lock, db._get_connection() as conn:
        reasons = {
            r["oid"]: r["detail"] for r in conn.execute("SELECT * FROM dh_reasons")
        }
    text = "📜 <b>Последние заказы</b>\n\n"
    for o in orders[-10:]:
        oid = o.get("order_id")
        text += (
            f"🆔 {oid} | DesslyHub: {o.get('dessly_order_id')} | "
            f"Статус: {o.get('status')}\n"
        )
        if reasons.get(oid):
            text += f"⚠️ {reasons[oid][:120]}\n"
    bot.edit_message_text(
        text,
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        parse_mode="HTML",
        reply_markup=back_menu(),
    )


def show_instruction(call):
    text = """📖 <b>Инструкция DesslyHub</b>

🛒 Закупки — автоматическая обработка новых заказов. При отключении лоты остаются видимыми, начатые серии продолжаются.
🔄 Сток — сверка остатков по расписанию. «Сверить» запускает её один раз.
💰 Цены — фоновый пересчёт. «Обновить» пересчитывает цены сразу.
🏦 Курс ЦБ — переключение между автоматическим и фиксированным курсом. Поправка применяется только к ЦБ.
🏦 FunPay % и 📉 Мин. маржа — защита от убытка: закупка не отправляется, если выплата FunPay не покрывает закупку с минимальной маржой.
↩️ Возврат — возврат при отказе до отправки заказа.
💬 Диалоги — восстановить сохранённые диалоги.
🗑 Отвязать — убрать привязку лота (сам лот на FunPay останется).

🏷️ <b>Как привязать лот</b>
Нажмите <b>🔗 Привязать</b>, введите ID лота и название игры, выберите тип услуги и ID из каталога.
Для Mobile Refill настройте поля (названия и значения по умолчанию).
Введите уникальный маркер (латиница/цифры, не короче 3 символов).
В описании товара на FunPay укажите маркер отдельной строкой: <code>ds: маркер</code>

🔧 <b>Автоматика</b>
Для фиксированных товаров бот оформляет отдельный заказ на каждую штуку.

🎮 <b>Steam Refill</b>
При неверном логине бот попросит ввести его заново (до 5 попыток). Заказ не создаётся, пока логин не пройдёт проверку.

🎁 <b>Steam Gift</b>
Регион вводите строго из списка доступных для выбранного издания.
Регион <code>UN</code> (Страны СНГ) автоматически подставляется как <code>RU</code>.

💹 <b>Обновление цен</b>
«🧹 Обновить» покажет, сколько лотов обновилось и ID проблемных.
"""
    bot.edit_message_text(
        text,
        chat_id=call.message.chat.id,
        message_id=call.message.message_id,
        parse_mode="HTML",
        reply_markup=back_menu(),
    )
    bot.answer_callback_query(call.id)


# ---------------------------------------------------------------- инициализация


def init_commands(cardinal, *args):
    global bot, cardinal_instance, config, tg
    cardinal_instance = cardinal
    config = load_settings()
    # ЗАЧЕМ: без Telegram плагин не должен падать на AttributeError.
    if not getattr(cardinal, "telegram", None):
        logger.warning("Telegram не инициализирован — панель DesslyHub недоступна")
        return
    tg = cardinal.telegram
    bot = tg.bot
    cardinal.add_telegram_commands(UUID, [("dessly", f"Настройки {NAME}", True)])
    tg.msg_handler(settings_command, commands=["dessly"])
    tg.cbq_handler(
        handle_callbacks,
        func=lambda call: bool(call.data and call.data.startswith("dh_")),
    )
    logger.info("Плагин %s v%s инициализирован", NAME, VERSION)


def settings_command(message: types.Message):
    if catalog_is_authorized(message):
        show_main_menu(message.chat.id, message=message)


def after_init(cardinal, *args):
    global cardinal_instance
    cardinal_instance = cardinal
    monitor_stop.clear()
    _seller_db(cardinal)
    _batch_event.clear()
    # ЗАЧЕМ: guarded-запуск — повторное включение не плодит дубли потоков.
    threading.Thread(target=batch_loop, daemon=True, name="dh-series").start()
    _spawn_guarded(_price_guard, background_price_updater, "dh-prices")
    _spawn_guarded(_status_guard, background_status_checker, "dh-status")
    _spawn_guarded(_stock_guard, background_stock_checker, "dh-stock")
    _spawn_guarded(_balance_guard, monitor_balance, "dh-balance")
    restore_dialogs(cardinal)

    def sync():
        try:
            refresh_finance_statuses()
        except Exception:
            logger.warning("Не удалось сверить статусы FunPay после запуска")

    threading.Thread(target=sync, daemon=True, name="dh-finance-sync").start()


def shutdown(*args):
    monitor_stop.set()
    _batch_event.set()
    logger.info("Плагин %s выгружен", NAME)


BIND_TO_PRE_INIT = [init_commands]
BIND_TO_POST_INIT = [after_init]
BIND_TO_NEW_ORDER = [on_new_order]
BIND_TO_NEW_MESSAGE = [handle_new_message]
BIND_TO_ORDER_STATUS_CHANGED = [status_changed]
BIND_TO_EXIT = [shutdown]


def resume(cardinal, *args):
    if monitor_stop.is_set():
        after_init(cardinal)


BIND_TO_PRE_START = [resume]
BIND_TO_PRE_STOP = [shutdown]
BIND_TO_DELETE = shutdown
