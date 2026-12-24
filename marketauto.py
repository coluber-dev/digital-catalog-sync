"""FazerCards for FunPayCardinal. One SQLite database per seller."""

import datetime
import hashlib
import html
import io
import json
import os
import re
import secrets
import sqlite3
import tempfile
import threading
import time
from decimal import ROUND_CEILING
from decimal import Decimal as D
from pathlib import Path
from urllib.parse import quote

import FunPayAPI
import requests
from bs4 import BeautifulSoup
from FunPayAPI.common.enums import OrderStatuses
from FunPayAPI.common.utils import parse_currency
from FunPayAPI.types import LotFields, MessageTypes
from telebot.types import InlineKeyboardButton, InlineKeyboardMarkup

NAME = "FazerCards Auto Seller"
DESCRIPTION = "Каталог FazerCards, выдача, цены и остатки. /fazer"
VERSION = "2.4.1"
CREDITS = "coluber-dev"
UUID = "1545967b-e07e-4672-8e3c-e81d3e793ad9"
SETTINGS_PAGE = False
ROOT = Path(__file__).parent / "storage" / "fazercards"
DIGEST = "096841df96f02da4ad9300f8c592ca92e8b909b9ee6dc85453073f1db9237f0d"

KINDS = dict(
    topup="Игры",
    card="Карты",
    key="Ключи",
    gift="Steam Gift",
    steam="Steam баланс",
    stars="Stars",
    premium="Premium",
)

db_lock = threading.RLock()
lot_write_lock = threading.RLock()
orders_lock = threading.RLock()
batch = threading.Lock()
stop = threading.Event()
c = bot = tg = dbfile = None


class Problem(Exception):
    """Only nonsensitive diagnostics can be shown to the seller."""


# ---------------------------------------------------------------- оформление
SEP = "━━━━━━━━━━━━━━━━"
NUM = ("1️⃣", "2️⃣", "3️⃣", "4️⃣", "5️⃣", "6️⃣", "7️⃣", "8️⃣", "9️⃣", "🔟")

FIELD_EMOJI = {
    "email": "📧",
    "password": "🔑",
    "otp": "🔐",
    "player_id": "🆔",
    "account_id": "🆔",
    "user_id": "🆔",
    "uid": "🆔",
    "character_id": "🧙",
    "genshin_uid": "🎯",
    "role_id": "🎯",
    "server": "🌐",
    "server_id": "🌐",
    "zone_id": "🌐",
    "server_region": "🗺",
    "region": "🗺",
    "telegram_username": "✈️",
    "steamLogin": "🎮",
    "invite_url": "🔗",
}

FIELD_EXAMPLE = {
    "email": "пример: name@example.com",
    "telegram_username": "пример: @username",
    "steamLogin": "логин для входа, не отображаемый ник",
    "invite_url": "пример: https://s.team/p/xxxx-xxxx/xxxxxxxx",
    "genshin_uid": "только цифры, виден в правом нижнем углу игры",
    "player_id": "только цифры",
    "account_id": "только цифры",
    "user_id": "только цифры",
    "uid": "только цифры",
    "role_id": "только цифры",
    "zone_id": "только цифры",
    "server_id": "только цифры",
    "password": "от 4 до 64 символов",
}

DONE_HINT = {
    "topup": "💡 Начисление отправлено. Проверьте баланс в игре.",
    "steam": "💡 Проверьте баланс Steam.",
    "stars": "💡 Проверьте количество звёзд в Telegram.",
    "premium": "💡 Проверьте подписку Telegram Premium.",
    "gift": "💡 Примите подарок в Steam.",
    "key": "💡 Активируйте код в личном кабинете сервиса.",
    "card": "💡 Активируйте карту в личном кабинете сервиса.",
}


def num_label(i):
    return NUM[i - 1] if 1 <= i <= len(NUM) else f"{i}."


def field_emoji(key):
    return FIELD_EMOJI.get(key, "📝")


def guard_text(msg):
    """ЗАЧЕМ: пароль и email приходят от покупателя и попадают в текст чата.
    Гасим команды FunPay, иначе покупатель может отправить их от имени продавца."""
    if re.search(r"$(?:photo|sleep)=", msg, re.IGNORECASE):
        raise Problem("Недопустимый формат сообщения")
    return msg


def codes_block(raw):
    items = [x for x in raw.split("\n") if x.strip()]
    if len(items) == 1:
        return items[0]
    return "\n".join(f"{num_label(i)} {v}" for i, v in enumerate(items, 1))


def ask_text(row, entry, fields, answers, field):
    """ЗАЧЕМ: показываем шаг — покупатель видит, сколько осталось."""
    total = len(fields)
    step = sum(1 for f in fields if f["key"] in answers) + 1
    key = field["key"]
    lines = [
        f"🎮 Заказ #{row['oid']} принят!",
        SEP,
        f"📦 {entry['title']}",
        f"🔢 Количество: {row['qty']} шт.",
        "",
    ]
    if total > 1:
        lines.append(f"📝 Шаг {step} из {total}")
    lines.append(f"{field_emoji(key)} Отправьте {field['label']}")

    if key == "password":
        lines += [
            "",
            "🛡 БЕЗОПАСНОСТЬ",
            "Создайте ВРЕМЕННЫЙ пароль в настройках игры.",
            "После получения заказа смените его обратно.",
            "Мы не сохраняем ваши данные.",
        ]
    elif key == "otp":
        lines += ["", "🔐 Код одноразовый — отправьте его сразу после получения."]
    elif FIELD_EXAMPLE.get(key):
        lines += ["", f"💡 {FIELD_EXAMPLE[key]}"]

    if field.get("options"):
        lines += ["", "Выберите номер и отправьте его:", ""]
        lines += [
            f"{num_label(i)} {v['label']}" for i, v in enumerate(field["options"], 1)
        ]
    lines += ["", "⏳ Ожидаю ваш ответ."]
    return "\n".join(lines)


def wrong_text(field):
    key = field["key"]
    lines = [
        "❌ Неверный формат",
        SEP,
        f"{field_emoji(key)} {field['label']} — проверьте написание.",
    ]
    if FIELD_EXAMPLE.get(key):
        lines += ["", f"💡 {FIELD_EXAMPLE[key]}"]
    lines += ["", "Отправьте значение ещё раз."]
    return "\n".join(lines)


def done_text(oid, entry, qty):
    lines = [f"🎉 ЗАКАЗ #{oid} ВЫПОЛНЕН!", SEP, f"📦 {entry['title']}"]
    if qty > 1:
        lines.append(f"🔢 Количество: {qty} шт.")
    lines += [
        "",
        "✅ Заказ обработан.",
        DONE_HINT.get(entry["kind"], "💡 Проверьте получение."),
        "",
        "⭐ Спасибо за покупку! Будем рады отзыву.",
    ]
    return "\n".join(lines)


def done_codes_text(oid, entry, qty, raw):
    noun = "Коды активации" if qty > 1 else "Код активации"
    return "\n".join(
        [
            f"🎉 ЗАКАЗ #{oid} ВЫПОЛНЕН!",
            SEP,
            f"🔑 {noun} ({qty} шт.):",
            "",
            codes_block(raw),
            "",
            SEP,
            DONE_HINT.get(entry["kind"], "💡 Активируйте код в личном кабинете."),
            "",
            "⭐ Спасибо за покупку! Будем рады отзыву.",
        ]
    )


def part_text(oid, n, total, raw):
    return "\n".join(
        [
            f"⏳ ЗАКАЗ #{oid} • часть {n} из {total}",
            SEP,
            "🔑 Код:",
            "",
            codes_block(raw),
            "",
            f"✅ Готово {n} из {total}. Остальное отправляю.",
        ]
    )


def series_done_text(oid, n):
    return "\n".join(
        [
            f"🎉 ЗАКАЗ #{oid} ВЫПОЛНЕН!",
            SEP,
            f"✅ Обработано частей: {n} из {n}.",
            "",
            "💡 Проверьте получение по всем частям.",
            "⭐ Спасибо за покупку! Будем рады отзыву.",
        ]
    )


def stopped_text(oid, done, total):
    return "\n".join(
        [
            f"⏸ ЗАКАЗ #{oid} • НУЖНА ПРОВЕРКА",
            SEP,
            f"✅ Подтверждено: {done} из {total}",
            "⏳ Остаток проверит продавец.",
            "",
            "💬 Повторно оплачивать не нужно.",
            "Дождитесь ответа продавца в этом чате.",
        ]
    )


def manual_text(oid):
    return "\n".join(
        [
            f"⏸ ЗАКАЗ #{oid} • ПЕРЕДАН ПРОДАВЦУ",
            SEP,
            "🔍 Заказ требует ручной проверки.",
            "Продавец ответит в этом чате.",
            "",
            "💬 Повторно оплачивать не нужно.",
        ]
    )


# ---------------------------------------------------------------- storage
def connect():
    con = sqlite3.connect(dbfile, timeout=20)
    con.row_factory = sqlite3.Row
    return con


def sql(query, *args):
    with db_lock, connect() as con:
        return con.execute(query, args).fetchall()


def setup():
    global dbfile
    ROOT.mkdir(mode=0o700, parents=True, exist_ok=True)
    dbfile = ROOT / f"{int(c.account.id)}.db"
    with connect() as con:
        con.executescript("""
CREATE TABLE IF NOT EXISTS reasons(oid TEXT PRIMARY KEY, detail TEXT);
CREATE TABLE IF NOT EXISTS catalog_imports(account_id TEXT,sku TEXT,node_id INTEGER,baseline TEXT,lot_id TEXT,PRIMARY KEY(account_id,sku));
CREATE TABLE IF NOT EXISTS prefs(k TEXT PRIMARY KEY,v TEXT);
CREATE TABLE IF NOT EXISTS lots(sku TEXT PRIMARY KEY,marker TEXT UNIQUE,
lot_id TEXT UNIQUE,entry TEXT,hidden INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS orders(oid TEXT PRIMARY KEY,chat TEXT,buyer TEXT,
sku TEXT,qty INTEGER,paid TEXT,state TEXT,answers TEXT DEFAULT '{}',
rid TEXT,cost TEXT,rate TEXT,net TEXT,ts REAL, lastmsg TEXT);
""")


def pref(k, default="0"):
    if k == "sync":
        default = "1"
    rows = sql("SELECT v FROM prefs WHERE k=?", k)
    return rows[0][0] if rows else default


def put(k, v):
    sql("INSERT OR REPLACE INTO prefs VALUES (?,?)", k, str(v))


def bind_catalog_offer(account_id, entry, lot_id, marker):
    with db_lock, connect() as con:
        con.execute(
            "INSERT INTO lots(sku,marker,lot_id,entry) VALUES(?,?,?,?)",
            (entry["sku"], marker, lot_id, json.dumps(entry)),
        )
        con.execute(
            "UPDATE catalog_imports SET lot_id=? WHERE account_id=? AND sku=?",
            (lot_id, account_id, entry["sku"]),
        )


def catalog(raw, report=None):
    data = json.loads(raw.decode("utf-8-sig"))
    checksum = hashlib.sha256(
        json.dumps(data["lots"], sort_keys=True).encode()
    ).hexdigest()
    if data["provider"] != "fazercards" or data["version"] != 1:
        raise ValueError("Неверная версия каталога")
    entries = data["lots"]
    if checksum != DIGEST:
        if not isinstance(entries, list) or not 1 <= len(entries) <= 2000:
            raise Problem("Допустимо от 1 до 2000 лотов")
        entries = [validate_custom(x) for x in entries]
        if len(set(x["sku"] for x in entries)) != len(entries):
            raise Problem("Повтор товара")
    return entries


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

MARKER_LINE = re.compile(r"(?im)^[ \t]*fz[ \t]*:[ \t]*[a-z0-9_-]+[ \t]*$")


def theme_text(text, theme):
    tokens = {
        emoji: index for pair in LOT_THEMES.values() for index, emoji in enumerate(pair)
    }
    pattern = "|".join(
        re.escape(emoji) for emoji in sorted(tokens, key=len, reverse=True)
    )
    return re.sub(pattern, lambda match: LOT_THEMES[theme][tokens[match[0]]], text)


def read_catalog_offer_form(account, node_id, overrides=None):
    overrides = overrides or {}
    response = account.method(
        "get",
        f"lots/offerEdit?node={node_id}",
        {},
        {},
        raise_not_200=True,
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


def import_catalog_offer(account, entry, theme):
    sku, node_id = entry["sku"], entry["node_id"]
    account_id = str(account.id)
    marker = "fz_" + hashlib.sha256(f"{account_id}:{sku}".encode()).hexdigest()[:20]
    with lot_write_lock:
        with db_lock, connect() as conn:
            conn.execute("""
CREATE TABLE IF NOT EXISTS catalog_imports (
account_id TEXT NOT NULL, sku TEXT NOT NULL,
node_id INTEGER NOT NULL, baseline TEXT NOT NULL, lot_id TEXT,
PRIMARY KEY (account_id, sku)
)
""")
            state = conn.execute(
                "SELECT * FROM catalog_imports WHERE account_id = ? AND sku = ?",
                (account_id, sku),
            ).fetchone()
            if state and state["node_id"] != node_id:
                raise RuntimeError("У импортированного sku изменилась подкатегория.")
            if state and state["lot_id"]:
                if not sql("SELECT sku FROM lots WHERE lot_id=?", state["lot_id"]):
                    raise RuntimeError(
                        f"Привязка лота {state['lot_id']} удалена вручную."
                    )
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
                fields[key] = MARKER_LINE.sub("", text).strip() + f"\n\nfz: {marker}"
            fields.update(
                price=str(entry["seller_price"]), active="", secrets="", deleted=""
            )
            if "auto_delivery" in fields:
                fields["auto_delivery"] = ""
            if "fields[images]" in fields:
                fields["fields[images]"] = ""
            if "amount" in fields:
                fields["amount"] = str(entry.get("available", 1))
            offer = LotFields(0, fields, currency=currency)
            before = current_ids()
            with db_lock, connect() as conn:
                conn.execute(
                    "INSERT INTO catalog_imports VALUES (?, ?, ?, ?, NULL)",
                    (account_id, sku, node_id, json.dumps(sorted(before))),
                )
            try:
                account.save_lot(offer)
            except FunPayAPI.exceptions.LotSavingError:
                with db_lock, connect() as conn:
                    conn.execute(
                        "DELETE FROM catalog_imports WHERE account_id = ? AND sku = ?",
                        (account_id, sku),
                    )
                raise
        else:
            before = set(json.loads(state["baseline"]))
        matches = []
        for lot_id in current_ids() - before:
            try:
                offer = account.get_lot_fields(int(lot_id))
                text = offer.description_ru + "\n" + offer.description_en
            except (TypeError, ValueError, AttributeError):
                response = account.method(
                    "get",
                    f"lots/offerEdit?offer={lot_id}",
                    {},
                    {},
                    raise_not_200=True,
                )
                form = BeautifulSoup(response.content, "lxml").select_one(
                    "form.form-offer-editor"
                )
                if form is None:
                    raise RuntimeError(f"Не удалось прочитать описание лота {lot_id}.")
                text = "\n".join(
                    el.get_text()
                    for el in form.select('textarea[name^="fields[desc]"]')
                )
            if re.search(rf"(?im)^\s*fz\s*:\s*{re.escape(marker)}\s*$", text):
                matches.append(lot_id)
        if len(matches) != 1:
            raise RuntimeError(
                "Создание не удалось подтвердить. Повтори загрузку для сверки без дубля."
            )
        bind_catalog_offer(account_id, entry, matches[0], marker)
        return True


def api(path, body=None, token=None, override=None, **params):
    key = (
        override
        or os.getenv("FAZER_API_KEY")
        or (ROOT / "api_key.txt").read_text(encoding="utf-8-sig").strip()
    )
    headers = {"X-API-Key": key}
    if token:
        headers["Idempotency-Key"] = token
    response = requests.request(
        "POST" if body is not None else "GET",
        "https://api.fzr.cards/api/v2/" + path,
        params=params,
        json=body,
        headers=headers,
        allow_redirects=False,
        timeout=(6, 25),
    )
    if response.status_code not in (200, 201):
        raise Problem(f"{path.split('/')[0]} HTTP {response.status_code}")
    result = response.json()
    if result.get("ok") is not True:
        raise Problem("Отказ API " + path.split("/")[0])
    return result


def lookup(rows, name, value):
    found = [i for i in rows if i[name] == value]
    if len(found) != 1:
        raise Problem("Позиция не найдена однозначно")
    return found[0]


def positive(value):
    v = D(str(value))
    if not v.is_finite() or v <= 0:
        raise Problem("Недопустимая сумма")
    return v


def pricing(entry, cache, qty=None):
    """Returns USD cost, max units, minimum units. Cache only within one batch."""

    def get(path, **params):
        key = (path, tuple(params.items()))
        if key not in cache:
            cache[key] = api(path, **params)
        return cache[key]

    kind, ref = entry["kind"], entry["ref"]
    cat, item = ref[:2]
    low = high = 1
    if kind in ("key", "card", "topup"):
        if kind == "key":
            row = lookup(get("gamekeys/keys", game_id=cat)["keys"], "key_id", item)
        elif kind == "card":
            row = lookup(
                get("giftcards/cards", category_id=cat)["offers"], "card_id", item
            )
        else:
            data = get("topups/offers", category_id=cat)
            if data["fields"] != entry["inputs"]:
                raise Problem("Изменились поля поставщика")
            row = lookup(data["offers"], "offer_id", item)
        if kind == "topup":
            raw = row.get("stock")
            if raw is not None and str(raw).strip() and not str(raw).strip().isdigit():
                raise Problem("Неоднозначный остаток доната")
            unavailable = (
                (str(raw).strip().isdigit() and int(raw) == 0)
                or row.get("available") is False
                or row.get("is_active") is False
            )
            high = 0 if unavailable else 888888
        else:
            if not str(row.get("stock")).strip().isdigit():
                raise Problem("Нет подтверждённого остатка")
            high = min(100, int(row["stock"]), int(row["max_order_quantity"]))
            low = max(1, int(row["min_order_quantity"]))
        price = positive(row["price_usd"])
    elif kind == "gift":
        offer = lookup(get(f"steam-gifts/games/{item}")["offers"], "sub_id", ref[2])
        price = positive(lookup(offer["regions"], "region", ref[3])["price"])
    elif kind == "premium":
        price = positive(
            lookup(get("telegram/premium")["plans"], "months", item)["price_usd"]
        )
    elif kind == "stars":
        stars = get("telegram/stars")
        price = positive(stars["price_per_star"]) * item
        low = (int(stars["min_amount"]) + item - 1) // item
        high = int(stars["max_amount"]) // item
    elif kind == "steam":
        sub = get("subscription")
        if not sub["subscriptionActive"]:
            raise Problem("Нет подписки")
        factor = {
            "trial": "0.9645",
            "gold": "0.9645",
            "silver": "0.97",
            "bronze": "0.975",
        }[sub["plan"].lower()]
        rate = positive(get("steam-topup/rates")["rates"][item])
        low = int((rate * D(".15")).to_integral_value(rounding=ROUND_CEILING))
        high = int(rate * 1000)
        price = D(factor) / rate
    else:
        raise Problem("Неизвестный тип")
    if kind in ("premium", "gift"):
        high = 888888
    if qty is not None and not low <= qty <= high:
        raise Problem(f"Количество вне диапазона {low}–{high}")
    cost = price * (qty or 1)
    if kind == "steam" and qty:
        cost = cost.quantize(D(".01"), rounding=ROUND_CEILING)
    return cost, high, low


def seller_price(kind, usd):
    rub = usd * current_rate() * (1 + D(pref(kind, "15")) / 100)
    return (rub / (1 - D(pref("fee")) / 100)).quantize(D(".01"), rounding=ROUND_CEILING)


def explain(err):
    return str(err) if isinstance(err, Problem) else type(err).__name__


def manage(mode, entries, report):
    if not batch.acquire(False):
        report("Уже идёт обработка.")
        return
    try:
        cache, errors, changed, skipped = {}, [], 0, 0
        theme = pref("theme", "cherry")
        for entry in entries:
            if stop.is_set():
                break
            try:
                sku, kind = entry["sku"], entry["kind"]
                rows = sql("SELECT * FROM lots WHERE sku=?", sku)
                if mode == "import" and rows:
                    skipped += 1
                    continue
                if mode in ("import", "sync"):
                    usd, high, low = pricing(entry, cache)
                    needs_price = (
                        mode == "import" or pref("prices") == "1" or rows[0]["hidden"]
                    )
                    price = (
                        seller_price(kind, usd) if high >= low and needs_price else None
                    )
                    if mode == "import":
                        if high < low:
                            raise Problem("Нет запаса для минимальной покупки")
                        if import_catalog_offer(
                            c.account,
                            dict(
                                entry,
                                seller_price=str(price),
                                currency="rub",
                                available=max(1, high),
                            ),
                            theme,
                        ):
                            changed += 1
                        else:
                            skipped += 1
                        stop.wait(1.2)
                        continue
                    row = rows[0]
                    with lot_write_lock:
                        lot = c.account.get_lot_fields(int(row["lot_id"]))
                        if (
                            "fz: " + row["marker"] not in lot.description_ru
                            or lot.auto_delivery
                        ):
                            raise Problem("Проверь метку или встроенную выдачу")
                        hidden = row["hidden"]
                        dirty = False
                        if mode == "hide":
                            dirty, lot.active, hidden = lot.active, False, 0
                        elif mode == "theme":
                            for key in (
                                "description_ru",
                                "description_en",
                                "title_ru",
                                "title_en",
                            ):
                                old = getattr(lot, key) or ""
                                new = theme_text(old, theme)
                                if new != old:
                                    setattr(lot, key, new)
                                    dirty = True
                        elif mode == "sync":
                            if high < low and lot.active:
                                lot.active, hidden, dirty = False, 1, True
                            elif high >= low and hidden:
                                lot.active, hidden, dirty = True, 0, True
                            if high >= low and price is not None:
                                if D(str(lot.price)) != price:
                                    lot.price, dirty = float(price), True
                                if (
                                    high >= low
                                    and lot.amount is not None
                                    and lot.amount != high
                                ):
                                    lot.amount, dirty = high, True
                        if dirty:
                            c.account.save_lot(lot)
                            changed += 1
                        if hidden != row["hidden"]:
                            sql("UPDATE lots SET hidden=? WHERE sku=?", hidden, sku)
                        stop.wait(0.85)
            except Exception as err:
                errors.append(entry["sku"] + " " + explain(err))
                stop.wait(1)
        if errors:
            (ROOT / f"errors_{c.account.id}.txt").write_text(
                "\n".join(errors), encoding="utf8"
            )
        if mode != "sync" or changed or errors or report != notify:
            report(
                f"{mode} • Изменено/создано {changed}, уже было {skipped}, ошибок {len(errors)}\n"
                + "\n".join(errors[:4])
            )
    finally:
        batch.release()


def bound():
    return [json.loads(row[0]) for row in sql("SELECT entry FROM lots")]


def notify(text):
    if tg:
        for uid in list(tg.authorized_users):
            try:
                bot.send_message(uid, text, parse_mode=None)
            except Exception:
                pass


def data_for(row):
    return json.loads(sql("SELECT entry FROM lots WHERE sku=?", row["sku"])[0][0])


def questions(entry):
    labels = entry.get("labels", {})
    defaults = entry.get("defaults", {})
    return [
        dict(f, label=labels.get(f["key"], f["label"]))
        for f in original_fields(entry)
        if f["key"] not in defaults
    ]


def original_fields(entry):
    k = entry["kind"]
    if k == "topup":
        return entry["inputs"]
    if k in ("key", "card"):
        return []
    key, label = {
        "steam": ("steamLogin", "логин Steam для входа (не ник)"),
        "gift": ("invite_url", "ссылку-приглашение https://s.team/p/…"),
    }.get(k, ("telegram_username", "@username Telegram"))
    return [dict(key=key, label=label)]


def answer(field, text):
    options = field.get("options")
    if options:
        for n, opt in enumerate(options, 1):
            if text == str(n) or text.lower() == opt["label"].lower():
                return opt["value"]
        return None
    pattern = {
        "telegram_username": r"@?[A-Za-z][A-Za-z0-9_]{3,31}",
        "steamLogin": r"[A-Za-z0-9_]{2,64}",
        "invite_url": r"https://s\.team/p/[A-Za-z0-9_-]+/[A-Za-z0-9_-]+/?",
        "email": r"[^@\s]+@[^@\s]+\.[^@\s]+",
        "password": r".{4,64}",
    }.get(field["key"], r"[a-zA-Z0-9_-]{1,64}")
    if re.fullmatch(pattern, text):
        return text.lstrip("@")
    return None


def payload(e, qty, answers):
    kind, ref = e["kind"], e["ref"]
    cat, item = ref[:2]
    if kind == "key":
        return "gamekeys/order", dict(game_id=cat, key_id=item, quantity=qty)
    if kind == "card":
        return "giftcards/order", dict(category_id=cat, card_id=item, quantity=qty)
    if kind == "topup":
        if qty != 1:
            raise Problem("Требуется ручная выдача нескольких пакетов")
        validate = {
            "pubg_mobile_auto": "pubg_mobile",
            "free_fire_cis": "free_fire",
            "mobile_legends_ru": "mobile_legends",
            "magic_chess_gogo_ru": "magic_chess_gogo_ru",
        }
        if cat in validate:
            fields = dict(answers)
            if "server_id" in fields:
                fields["zone_id"] = fields.pop("server_id")
            if (
                api(
                    "topups/validate-id", dict(category_id=validate[cat], fields=fields)
                ).get("valid")
                is not True
            ):
                raise Problem("ID не подтверждён")
        return "topups/order", dict(category_id=cat, offer_id=item, fields=answers)
    if kind == "gift":
        return "steam-gifts/order", dict(
            app_id=item, sub_id=ref[2], region=ref[3], **answers
        )
    if kind == "steam":
        check = api("steam-topup/check-login", answers)
        if not check.get("can_refill") or check.get("unverified"):
            raise Problem("Логин Steam не подтверждён")
        return "steam-topup/order", dict(currency=item, amount=qty, **answers)
    if kind == "stars":
        return "telegram/stars/buy", dict(quantity=qty * item, **answers)
    if kind == "premium":
        return "telegram/premium/buy", dict(months=item, **answers)
    raise Problem("Тип отключён")


def record(oid):
    return sql("SELECT * FROM orders WHERE oid=?", oid)[0]


def say(row, msg):
    guard_text(msg)
    if not c.send_message(json.loads(row["chat"]), msg):
        raise Problem("Не подтверждена доставка в чат")


def manual(oid, reason):
    sql("INSERT OR REPLACE INTO reasons VALUES(?,?)", oid, reason)
    sql("UPDATE orders SET state='manual',answers='{}' WHERE oid=?", oid)
    notify(f"⚠️ #{oid} • {reason}. Сверь FunPay и FazerCards вручную. Повтор отключён.")
    # ЗАЧЕМ: раньше покупатель при ручной проверке видел тишину.
    rows = sql("SELECT chat FROM orders WHERE oid=?", oid)
    if rows:
        try:
            c.send_message(json.loads(rows[0][0]), guard_text(manual_text(oid)))
        except Exception:
            pass


def authorized_order(order, row):
    lot = sql("SELECT * FROM lots WHERE sku=?", row["sku"])[0]
    entry = json.loads(lot["entry"])
    if not (
        order.status == OrderStatuses.PAID
        and str(order.id) == row["oid"]
        and str(order.seller_id) == str(c.account.id)
        and str(order.buyer_id) == row["buyer"]
        and order.currency.code.lower() == "rub"
        and positive(order.sum) == D(row["paid"])
        and order.amount == row["qty"]
        and order.subcategory.id == entry["node_id"]
        and json.dumps(order.chat_id) == row["chat"]
        and markers(order) == [lot["marker"]]
    ):
        raise Problem("Параметры оплаты или лота изменились")


def markers(order):
    return re.findall(
        r"(?m)^[ \t]*fz: (fz_[0-9a-f]{20})\s*$", order.full_description or ""
    )


def review_message(row, entry, answers):
    kind, ref, qty = entry["kind"], entry["ref"], row["qty"]
    lines = [f"📋 ПРОВЕРЬТЕ ЗАКАЗ #{row['oid']}", SEP]
    if kind == "steam":
        lines.append(f"🎮 Пополнение Steam — {qty} {ref[1]}")
    elif kind == "stars":
        lines.append(f"⭐ Telegram Stars — {qty * ref[1]} шт.")
    elif kind == "premium":
        lines.append(f"💎 Telegram Premium — {ref[1]} мес.")
    else:
        lines.append(f"📦 {entry['title']}")
    if qty > 1 and kind not in ("steam", "stars"):
        lines.append(f"🔢 Количество: {qty} шт.")
    lines.append(SEP)
    if qty > 1 and kind in ("premium", "gift", "topup"):
        lines += [
            f"⚠️ Будет {qty} отдельных покупок для одного получателя.",
            "Проверьте возможность повторного получения.",
            SEP,
        ]
    names = {
        "steamLogin": "Логин Steam",
        "telegram_username": "Получатель Telegram",
        "invite_url": "Ссылка-приглашение Steam",
        "player_id": "ID игрока",
        "account_id": "ID аккаунта",
        "server": "Сервер",
        "server_id": "ID сервера",
        "user_id": "ID пользователя",
        "character_id": "ID персонажа",
        "server_region": "Регион сервера",
        "region": "Регион",
        "zone_id": "ID зоны",
        "uid": "UID",
        "email": "Email",
        "password": "Пароль",
        "otp": "Код подтверждения",
        "genshin_uid": "Genshin UID",
        "role_id": "Role ID",
    }
    for f in original_fields(entry):
        key = f["key"]
        label = entry.get("labels", {}).get(key, names.get(key, f["label"]))
        value = answers[key]
        for opt in f.get("options", []):
            if opt["value"] == value:
                value = opt["label"]
                break
        if key == "telegram_username":
            value = "@" + str(value).lstrip("@")
        elif key in ("password", "otp"):
            # ЗАЧЕМ: не оставляем секрет в истории чата и не даём инъекцию.
            value = "•" * min(12, len(str(value))) + f" ({len(str(value))} симв.)"
        lines.append(f"{field_emoji(key)} {label} — {value}")
    lines += [SEP, "✅ Всё верно? Отправьте  +", "✏️ Ошиблись? Отправьте  -"]
    return "\n".join(lines)


def prompt(row):
    e, a = data_for(row), json.loads(row["answers"])
    fields = questions(e)
    missing = [f for f in fields if f["key"] not in a]
    if missing:
        msg = ask_text(row, e, fields, a, missing[0])
    else:
        msg = review_message(row, e, {**e.get("defaults", {}), **a})
    guard_text(msg)
    sent = c.send_message(json.loads(row["chat"]), msg)
    if not sent:
        raise Problem("Не подтверждена доставка в чат")
    boundary = getattr(sent[-1], "id", None) if isinstance(sent, list) else None
    if isinstance(boundary, int) and boundary > 0:
        sql(
            """UPDATE orders SET lastmsg=? WHERE oid=? AND state='dialog'
AND (lastmsg IS NULL OR CAST(lastmsg AS INTEGER) < ?)""",
            str(boundary),
            row["oid"],
            boundary,
        )


def codes(order, kind, qty):
    items = order.get("cards" if kind == "card" else "keys")
    if not isinstance(items, list) or len(items) != qty:
        raise Problem("Неполный комплект кодов")
    result = []
    for item in items:
        if isinstance(item, dict):
            parts = [
                str(item[k]) for k in ("code", "key", "pin", "serial") if item.get(k)
            ]
            if not (item.get("key") or item.get("code") or item.get("pin")):
                raise Problem("Неизвестный формат выдачи")
            item = " / ".join(parts)
        if (
            not isinstance(item, str)
            or not item.strip()
            or len(item) > 400
            or "\n" in item
            or "$" in item
        ):
            raise Problem("Неизвестный формат кода")
        result.append(item.strip())
    if len(set(result)) != qty:
        raise Problem("Повтор кода")
    return "\n".join(result)


def finish(row, order):
    oid = row["oid"]
    if str(order["id"]) != row["rid"]:
        raise Problem("Не совпадает ID поставщика")
    status = order["status"].lower()
    if status in ("processing", "pending", "created", "queued", "in_progress", "new"):
        if time.time() - row["ts"] > 3600:
            manual(oid, "Больше часа в обработке")
        return
    if status in ("refund", "refunded") and pref("refund") == "1":
        if order.get("partial_refund") or order.get("cards") or order.get("keys"):
            raise Problem("Неоднозначный возврат, проверь вручную")
        refund_confirmed(row)
        return
    if status != "completed":
        manual(
            oid,
            "Поставщик вернул "
            + (
                status
                if status in ("refund", "refunded", "failed", "cancelled", "canceled")
                else "неизвестный статус"
            ),
        )
        return
    entry = data_for(row)
    kind = entry["kind"]
    if kind in ("key", "card"):
        msg = done_codes_text(oid, entry, row["qty"], codes(order, kind, row["qty"]))
    else:
        msg = done_text(oid, entry, row["qty"])
    authorized_order(c.account.get_order(oid), row)
    cost = positive(order.get("total_usd") or row["cost"])
    sql("UPDATE orders SET state='sending',cost=? WHERE oid=?", str(cost), oid)
    say(row, msg)
    sql("UPDATE orders SET state='done',ts=? WHERE oid=?", time.time(), oid)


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
        sql(
            "INSERT OR REPLACE INTO reasons VALUES(?,?)",
            oid,
            f"Серия {r['done']}/{r['total']}: {reason}",
        )
        batch_alert(
            f"⚠️ #{oid} • выдано {r['done']}/{r['total']} • шаг {r['done'] + 1} "
            f"({r['phase']}) • ID {r['rid'] or 'не получен'}. {reason}. "
            "До сверки не повторяйте закупку и не возвращайте всю сумму."
        )
        try:
            batch_say(oid, stopped_text(oid, r["done"], r["total"]))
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
    try:
        if r["phase"] == "ready":
            request = batch_prepare(r, data)
            batch_paid(r, data)
            if batch_exit().is_set() or not batch_move(r, "posting"):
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
                con.execute(
                    "INSERT INTO fp_parts VALUES(?,?,?,NULL,NULL)", (oid, n, rid)
                )
            r = batch_read(oid)
        else:
            if time.time() - r["since"] > 3600:
                return batch_stop(oid, "Статус не подтверждён за час")
            try:
                response = batch_get(r["rid"])
            except requests.RequestException:
                return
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
            if payload:
                batch_say(oid, part_text(oid, n, r["total"], payload))
            final = n == r["total"]
            with db_lock, batch_db() as con:
                con.execute(
                    """UPDATE fp_series SET done=?,spent=?,phase=?,since=?,
params=CASE WHEN ? THEN '{}' ELSE params END WHERE oid=?""",
                    (n, spent, "done" if final else "ready", time.time(), final, oid),
                )
            batch_parent(con, r, "done" if final else "multi", spent)
    except Exception as exc:
        return batch_stop(oid, "Проверить операцию • " + type(exc).__name__)
    if final:
        try:
            batch_say(oid, series_done_text(oid, n))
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
                    for row in ids:
                        if batch_exit().is_set():
                            return
                        batch_tick(row[0])
                        batch_exit().wait(1)
            except Exception as exc:
                batch_alert("Ошибка обработки серии • " + type(exc).__name__)
            _batch_event.wait(12)
    finally:
        _batch_guard.release()


def batch_db():
    return connect()


def batch_exit():
    return stop


def batch_owner():
    return str(c.account.id)


def batch_alert(text):
    notify("FazerCards • " + text)


def batch_say(oid, text):
    say(record(oid), text)


def batch_parent(con, r, state, cost):
    con.execute(
        """UPDATE orders SET state=?,cost=?,rid=?,ts=? WHERE oid=? AND state='multi'""",
        (state, cost, r["rid"], time.time(), r["oid"]),
    )


def batch_paid(r, data):
    row = record(r["oid"])
    if row["state"] != "multi" or data_for(row) != data["entry"]:
        raise Problem("Заказ или привязка изменились")
    authorized_order(c.account.get_order(r["oid"]), row)


def batch_prepare(r, data):
    e = data["entry"]
    row = record(r["oid"])
    cost, _, _ = pricing(e, {}, 1)
    if cost > D(data["unit"]) or (
        D(r["spent"]) + cost * (r["total"] - r["done"])
    ) * current_rate() >= D(row["net"]):
        raise Problem("Изменилась цена")
    return payload(e, 1, data["answers"])


def batch_post(r, data, request, n):
    if pref("sales") != "1":
        raise Problem("Закупки выключены")
    path, body = request
    token = (
        None if path.startswith("telegram/") else f"fpc-{batch_owner()}-{r['oid']}-{n}"
    )
    return api(path, body, token)["order"]


def batch_get(rid):
    return api("orders/" + quote(rid, safe=""))["order"]


def batch_rid(response):
    return str(response.get("id") or "")


def batch_result(r, data, response):
    status = response["status"].lower()
    if status in ("processing", "pending", "created", "queued", "in_progress", "new"):
        return "waiting", 0, "", ""
    if status != "completed" or response.get("partial_refund"):
        return "manual", 0, "", ""
    kind = data["entry"]["kind"]
    text = codes(response, kind, 1) if kind in ("key", "card") else ""
    return status, positive(response.get("total_usd") or data["unit"]), text, text


def start_series(row, e, cost, rate, net):
    oid = row["oid"]
    answers = {**e.get("defaults", {}), **json.loads(row["answers"])}
    authorized_order(c.account.get_order(oid), row)
    if stop.is_set() or pref("sales") != "1":
        raise Problem("Закупки выключены")
    with db_lock, connect() as con:
        if not con.execute(
            """UPDATE orders SET state='multi',cost='0',rate=?,net=?,ts=?,answers='{}'
WHERE oid=? AND state='dialog'""",
            (str(rate), str(net), time.time(), oid),
        ).rowcount:
            return
        batch_add(
            con,
            oid,
            row["qty"],
            dict(entry=e, answers=answers, unit=str(cost / row["qty"])),
        )
    _batch_event.set()


def buy(row):
    oid = row["oid"]
    e = data_for(row)
    cost, _, minimum = pricing(e, {}, row["qty"])
    rate = current_rate()
    net = D(row["paid"]) * (1 - D(pref("fee")) / 100)
    if cost * rate >= net:
        raise Problem("Цена не покрывает закупку")
    if row["qty"] > 1 and (
        e["kind"] in ("topup", "premium", "gift")
        or (minimum == 1 and e["kind"] in ("key", "card"))
    ):
        return start_series(row, e, cost, rate, net)
    path, body = payload(
        e, row["qty"], {**e.get("defaults", {}), **json.loads(row["answers"])}
    )
    authorized_order(c.account.get_order(oid), row)
    if stop.is_set() or pref("sales") != "1":
        raise Problem("Закупки выключены")
    with db_lock, connect() as con:
        if (
            con.execute(
                """UPDATE orders SET state='submitting',cost=?,rate=?,net=?,ts=?,answers='{}'
WHERE oid=? AND state='dialog'""",
                (str(cost), str(rate), str(net), time.time(), oid),
            ).rowcount
            != 1
        ):
            return
        token = None if path.startswith("telegram/") else f"fpc-{c.account.id}-{oid}"
        order = api(path, body, token)["order"]
        if not order.get("id"):
            raise Problem("Нет ID поставщика")
        sql(
            "UPDATE orders SET state='pending',rid=? WHERE oid=?", str(order["id"]), oid
        )
    finish(record(oid), order)


def _dialog_keys(account, chat, buyer):
    """Use only the authenticated sender and seller to reconstruct a private node."""
    seller, buyer, raw = str(account.id), str(buyer), str(chat)
    if (
        not seller.isdecimal()
        or not buyer.isdecimal()
        or int(buyer) <= 0
        or seller == buyer
    ):
        return set()
    nodes = {f"users-{seller}-{buyer}", f"users-{buyer}-{seller}"}
    if raw.isdecimal():
        if int(raw) <= 0:
            return set()
        resolved = str(_resolve_chat(account, chat))
        if resolved not in nodes and resolved != raw:
            return set()
        return {json.dumps(x) for x in (*nodes, raw, int(raw))}
    if raw in nodes:
        return {json.dumps(x) for x in nodes}
    return set()


def _resolve_chat(account, chat):
    lookup = getattr(account, "get_chat_node_name", None)
    if callable(lookup):
        try:
            result = lookup(chat)
            if isinstance(result, (str, int)) and result:
                return result
        except (KeyError, AttributeError, TypeError, ValueError):
            pass
    return chat


def _dialog_rows(chat, buyer):
    keys = _dialog_keys(c.account, chat, buyer)
    if not keys:
        return []
    marks = ",".join("?" for _ in keys)
    return sql(
        f"SELECT * FROM orders WHERE buyer=? AND chat IN ({marks}) AND state='dialog'",
        str(buyer),
        *keys,
    )


def on_new_order(cardinal, event):
    oid = str(event.order.id)
    with orders_lock:
        if sql("SELECT 1 FROM orders WHERE oid=?", oid):
            return
        try:
            order = c.account.get_order(oid)
            ids = markers(order)
            if not ids or order.status != OrderStatuses.PAID:
                return
            lots = sql("SELECT * FROM lots WHERE marker=?", ids[0])
            if not lots or len(ids) != 1:
                raise Problem("Нет уникальной привязки")
            chat = json.dumps(order.chat_id)
            busy = sql(
                "SELECT 1 FROM orders WHERE (chat=? OR buyer=?) AND state='dialog'",
                chat,
                str(order.buyer_id),
            )
            sql(
                """INSERT INTO orders(oid,chat,buyer,sku,qty,paid,state,ts)
VALUES(?,?,?,?,?,?,'dialog',?)""",
                oid,
                chat,
                str(order.buyer_id),
                lots[0]["sku"],
                order.amount,
                str(order.sum),
                time.time(),
            )
            row = record(oid)
            authorized_order(order, row)
            if busy or pref("sales") != "1":
                raise Problem("Уже есть диалог или закупки отключены")
            if not isinstance(order.amount, int) or order.amount < 1:
                raise Problem("Нет количества")
            e = data_for(row)
            if original_fields(e):
                pricing(e, {}, order.amount)
                prompt(row)
            else:
                buy(row)
        except Exception as err:
            manual(oid, explain(err))


def on_message(cardinal, event):
    m = event.message
    if (
        not m
        or m.type != MessageTypes.NON_SYSTEM
        or not m.text
        or m.text.startswith("/")
    ):
        return
    with orders_lock:
        rows = _dialog_rows(m.chat_id, m.author_id)
        if len(rows) != 1:
            return
        row = rows[0]
        oid = row["oid"]
        mid, prev = str(m.id), row["lastmsg"]
        if not mid.isdecimal() or (prev and prev.isdecimal() and int(mid) <= int(prev)):
            return
        try:
            a = json.loads(row["answers"])
            fields = questions(data_for(row))
            missing = [f for f in fields if f["key"] not in a]
            text = m.text.strip()
            if text == "-" or text.upper() == "ЗАНОВО":
                a = {}
            elif missing:
                field = missing[0]
                if text != "+":
                    value = answer(field, text)
                    if value is not None:
                        a[field["key"]] = value
                    else:
                        say(row, wrong_text(field))
                        sql("UPDATE orders SET lastmsg=? WHERE oid=?", str(m.id), oid)
                        prompt(record(oid))
                        return
            elif text == "+" or text.upper() in (
                "ДА " + oid.upper(),
                "YES " + oid.upper(),
            ):
                buy(row)
                return
            sql(
                "UPDATE orders SET lastmsg=?,answers=? WHERE oid=?",
                str(m.id),
                json.dumps(a),
                oid,
            )
            prompt(record(oid))
        except Exception as err:
            manual(oid, explain(err))


def status_changed(cardinal, event):
    with orders_lock:
        oid = str(event.order.id)
        if event.order.status in (
            OrderStatuses.REFUNDED,
            OrderStatuses.PARTIALLY_REFUNDED,
        ):
            if sql(
                "SELECT 1 FROM orders WHERE oid=? AND state NOT IN ('refunded','refunding')",
                oid,
            ):
                manual(oid, "Возврат FunPay, проверь списание")
        elif event.order.status == OrderStatuses.CLOSED:
            sql(
                "UPDATE orders SET state='closed',answers='{}' WHERE oid=? AND state='dialog'",
                oid,
            )


def poll(restart=False):
    for item in sql(
        "SELECT oid FROM orders WHERE state IN ('dialog','pending','submitting','sending','refunding')"
    ):
        with orders_lock:
            oid = item[0]
            row = record(oid)
            try:
                if row["state"] == "pending":
                    order = api("orders/" + quote(row["rid"], safe=""))["order"]
                    finish(row, order)
                elif restart and row["state"] == "dialog":
                    authorized_order(c.account.get_order(oid), row)
                    prompt(row)
                elif row["state"] in ("submitting", "sending", "refunding"):
                    manual(oid, "Перезапуск во время операции")
            except Exception as err:
                if (
                    record(oid)["state"] == "pending"
                    and isinstance(err, requests.RequestException)
                    and time.time() - row["ts"] < 3600
                ):
                    continue
                manual(oid, explain(err))


def monitor():
    tick = 0
    due = 0
    while not stop.is_set():
        if time.monotonic() >= due and not batch.locked():
            try:
                if pref("sync") == "1" and bound():
                    spawn(manage, "sync", bound(), notify)
                due = time.monotonic() + 3600
            except Exception as err:
                notify("Сверка FazerCards • " + explain(err))
        try:
            poll(tick == 0)
            if tick % 60 == 0 and pref("fx") == "1":
                try:
                    refresh_rate()
                except Exception as err:
                    notify("Курс не обновлён • " + explain(err))
            if tick % 5 == 0 and D(pref("low")) > 0:
                balance = D(str(api("balance")["balance"]))
                low = balance < D(pref("low"))
                if low and pref("warn") != "1":
                    notify(f"⚠️ FazerCards • Остаток {balance} USD")
                    put("warn", int(low))
        except Exception as err:
            if tick % 30 == 0:
                notify("Мониторинг FazerCards • " + explain(err))
        tick += 1
        stop.wait(60)


def spawn(fn, *args):
    threading.Thread(target=fn, args=args, daemon=True).start()


def allowed(msg, user):
    return msg.chat.type == "private" and user.id in tg.authorized_users


def panel(chat, text, buttons, row_width=3):
    keyboard = InlineKeyboardMarkup(row_width=row_width)
    keyboard.add(
        *(
            InlineKeyboardButton(label, callback_data="fz_" + action)
            for action, label in buttons
        )
    )
    bot.send_message(chat, text, reply_markup=keyboard, parse_mode=None)


def menu(msg):
    if allowed(msg, msg.from_user):
        home(msg.chat.id)


def home(chat):
    if not dbfile:
        bot.send_message(chat, "Дождись запуска Cardinal.")
        return
    count = sql("SELECT count(*) FROM lots")[0][0]
    switches = [
        ("sales", "🛒 Закупки " + ("✅" if pref("sales") == "1" else "❌")),
        ("sync", "🔄 Автосверка " + ("✅" if pref("sync") == "1" else "❌")),
        ("prices", "💰 Цены " + ("✅" if pref("prices") == "1" else "❌")),
        ("refund", "↩️ Возврат " + ("✅" if pref("refund") == "1" else "❌")),
        ("fx", "🏦 Курс ЦБ " + ("✅" if pref("fx") == "1" else "❌")),
    ]
    btns = [
        ("balance", "💰 Баланс"),
        ("stats", "📈 Статистика"),
        ("rate", "💱 Курс ₽/USD"),
        ("fee", "💸 Расходы %"),
        ("low", "⚠️ Порог USD"),
        ("mark", "🏷️ Наценки"),
        ("import", "📥 Импорт"),
        ("browse", "📄 HTML"),
        ("export", "📤 Экспорт"),
        ("lots:0", "📦 Мои лоты"),
        ("link", "🔗 Привязать"),
        ("history:0", "📜 История"),
        ("theme", "🎨 Тема"),
        ("apply", "✨ Применить"),
        ("hide", "🙈 Скрыть"),
        ("check", "🔄 Сверить"),
        ("info", "ℹ️ Помощь"),
        ("api", "🔑 Ключ API"),
        ("offset", "⚙️ Поправка ₽"),
        ("home", "🧹 Обновить"),
    ] + switches
    warn = "\n⚠️ Комиссия 0% — маржа не защищена" if D(pref("fee")) == 0 else ""
    text = (
        f"🛒 FazerCards Auto Seller (v{VERSION})\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"📦 Привязано лотов: {count}\n"
        f"💱 Курс: {pref('rate')} ₽/USD\n"
        f"💸 Расходы: {pref('fee')}%\n"
        f"⚠️ Порог: {pref('low')} USD\n"
        f"🎨 Тема: {''.join(LOT_THEMES[pref('theme', 'cherry')])}"
        f"{warn}\n"
        f"━━━━━━━━━━━━━━━━━━━━━━\n"
        f"🔽 Управление и настройки ниже:"
    )
    panel(chat, text, btns)


def receive(msg, action):
    if not dbfile or not allowed(msg, msg.from_user):
        return
    chat = msg.chat.id
    if msg.text and msg.text.startswith("/"):
        home(chat)
        return
    try:
        if extra_input(msg, action):
            return
        if action == "import":
            current_rate()
            doc = msg.document
            if not doc or doc.file_size > 4000000:
                raise ValueError()
            entries = catalog(
                bot.download_file(bot.get_file(doc.file_id).file_path),
                lambda text: bot.send_message(chat, text),
            )
            bot.send_message(
                chat,
                f"📥 Начинаю импорт • {len(entries)} поз.\nВсе новые лоты создаются выключенными.",
            )
            spawn(
                manage,
                "import",
                entries,
                lambda text: bot.send_message(chat, text, parse_mode=None),
            )
            return
        val = D(msg.text.strip().replace(",", "."))
        if (
            not val.is_finite()
            or not 0 <= val <= 10000
            or (action == "fee" and val >= 100)
            or (action == "rate" and val < 1)
        ):
            raise ValueError()
        if action == "rate":
            put("fx", 0)
            put(action, val)
            home(chat)
    except Problem as err:
        bot.send_message(chat, str(err), parse_mode=None)
    except Exception:
        bot.send_message(
            chat,
            "Проверь курс и исходный JSON либо введённое число. Для повтора открой /fazer.",
        )


def stats():
    lines = ["📈 Расчётная прибыль в ₽ по выдачам", SEP]
    for days in (1, 7, 30):
        rows = sql(
            "SELECT * FROM orders WHERE state='done' AND ts>?",
            time.time() - 86400 * days,
        )
        profit = sum(D(r["net"]) - D(r["cost"]) * D(r["rate"]) for r in rows)
        lines.append(f"🗓 {days} дн. • {len(rows)} шт. • {profit:.2f} ₽")
    rows = sql("SELECT oid FROM orders WHERE state='manual' ORDER BY ts DESC LIMIT 10")
    return (
        "\n".join(lines)
        + "\n\n⚠️ На проверку (до 10): "
        + (", ".join(r[0] for r in rows) or "нет")
    )


def callback(call):
    if not dbfile or not allowed(call.message, call.from_user):
        return
    bot.answer_callback_query(call.id)
    bot.clear_step_handler_by_chat_id(call.message.chat.id)
    chat, act = call.message.chat.id, call.data[3:]

    def report(text):
        bot.send_message(chat, text, parse_mode=None)

    try:
        if extra_callback(chat, act, report):
            return
        if act in ("import", "fee", "low", "rate") or act in KINDS:
            if act == "import":
                if not D(pref("rate")):
                    report("Сначала укажи курс ₽/USD.")
                    return
                prompt_text = (
                    "Отправь fazer_catalog.json документом. /fazer отменяет ввод."
                )
            else:
                prompt_text = (
                    "Введи число для «"
                    + KINDS.get(act, act)
                    + "»"
                    + (" в процентах" if act in KINDS or act == "fee" else "")
                )
            ask(chat, act, prompt_text)
        elif act == "mark":
            panel(
                chat,
                "🏷️ Наценка к закупочной цене, %",
                [(k, v + " " + pref(k, "15") + "%") for k, v in KINDS.items()],
            )
        elif act == "theme":
            panel(
                chat,
                "🎨 Выбери тему новых лотов. Для существующих нажми «Применить тему».",
                [("set_" + k, "".join(v)) for k, v in LOT_THEMES.items()],
            )
        elif act.startswith("set_") and act[4:] in LOT_THEMES:
            put("theme", act[4:])
            home(chat)
        elif act in ("hide", "apply", "check"):
            panel(
                chat,
                "Применить ко всем привязанным лотам? " + act,
                [("run_" + act, "Подтвердить"), ("home", "Отмена")],
            )
        elif act in ("run_hide", "run_apply", "run_check"):
            spawn(
                manage,
                {"run_hide": "hide", "run_apply": "theme", "run_check": "sync"}[act],
                bound(),
                report,
            )
        elif act == "balance":
            report("💰 Остаток " + str(api("balance")["balance"]) + " USD")
        elif act == "stats":
            report(stats())
        elif act in ("sales", "sync", "prices"):
            enabled = pref(act) != "1"
            if enabled:
                current_rate()
                api("balance")
            put(act, int(enabled))
            home(chat)
        else:
            home(chat)
    except Problem as err:
        report(str(err))
    except Exception as err:
        report("Проверь ключ, курс и доступ к API • " + explain(err))


def refund_confirmed(row):
    oid = row["oid"]
    other = api("orders/" + quote(row["rid"], safe=""))["order"]
    if (
        str(other["id"]) != row["rid"]
        or other["status"].lower() not in ("refund", "refunded")
        or other.get("cards")
        or other.get("keys")
        or other.get("partial_refund")
    ):
        raise Problem("Полный возврат не подтверждён")
    authorized_order(c.account.get_order(oid), row)
    with db_lock, connect() as con:
        if stop.is_set() or pref("refund") != "1":
            raise Problem("Автовозврат отключён")
        if (
            con.execute(
                "UPDATE orders SET state='refunding' WHERE oid=? AND state='pending' AND rid=?",
                (oid, row["rid"]),
            ).rowcount
            != 1
        ):
            return
        c.account.refund(oid)
        sql("UPDATE orders SET state='refunded',ts=? WHERE oid=?", time.time(), oid)
    notify(f"↩️ #{oid} • Выполнен возврат FunPay")


def current_rate():
    if pref("fx") == "1" and time.time() - float(pref("fx_ts")) > 86400:
        raise Problem(
            "Курс не обновлялся сутки. Проверь источник или задай курс вручную."
        )
    return positive(pref("rate"))


def refresh_rate(enable=False, offset=None):
    resp = requests.get(
        "https://www.cbr-xml-daily.ru/daily_json.js", timeout=12, allow_redirects=False
    )
    resp.raise_for_status()
    data = resp.json()
    age = time.time() - datetime.datetime.fromisoformat(data["Date"]).timestamp()
    usd = data["Valute"]["USD"]
    raw = positive(usd["Value"]) / positive(usd["Nominal"])
    if not -172800 < age < 14 * 86400 or not 10 < raw < 500:
        raise Problem("Проверь дату и курс ЦБ")
    with db_lock, connect() as con:
        if not enable and pref("fx") != "1":
            return
        adjustment = D(pref("offset")) if offset is None else offset
        rate = positive(raw + adjustment).quantize(D("0.0001"))
        con.executemany(
            "INSERT OR REPLACE INTO prefs VALUES(?,?)",
            [
                ("fx", "1"),
                ("offset", str(adjustment)),
                ("rate", str(rate)),
                ("fx_ts", str(time.time())),
            ],
        )


def install_key(msg):
    if os.getenv("FAZER_API_KEY"):
        raise Problem("Ключ задан через FAZER_API_KEY. Измени его в окружении.")
    try:
        if not bot.delete_message(msg.chat.id, msg.message_id):
            raise Problem("Не удалось удалить сообщение, ключ не изменён")
    except Exception:
        raise Problem("Удали сообщение с ключом вручную. Ключ не изменён.")
    value = (msg.text or "").strip()
    if not re.fullmatch(r"fc_[A-Za-z0-9_-]{12,160}", value):
        raise Problem("Неверный формат ключа")
    api("balance", override=value)
    with tempfile.NamedTemporaryFile(mode="w", dir=ROOT, delete=False) as f:
        f.write(value)
    try:
        os.replace(f.name, ROOT / "api_key.txt")
    finally:
        Path(f.name).unlink(missing_ok=True)


def sku_for(kind, ref):
    return kind + "-" + hashlib.sha256(json.dumps(ref).encode()).hexdigest()[:16]


def validate_ref(kind, ref):
    if (
        not isinstance(ref, list)
        or len(ref) != (4 if kind == "gift" else 2)
        or kind not in KINDS
    ):
        raise Problem("Проверь kind и ref")
    cat, item = ref[:2]
    if kind in ("key", "card", "topup"):
        ok = all(
            isinstance(x, str) and re.fullmatch(r"[a-zA-Z0-9_.+-]{1,160}", x)
            for x in ref
        )
        if ok:
            return
    if kind == "steam" and cat == "refill" and item in ("USD", "RUB", "KZT", "UAH"):
        return
    if kind == "premium" and cat == kind and type(item) == int and item in (3, 6, 12):
        return
    if (
        kind == "stars"
        and cat == kind
        and type(item) == int
        and (item == 1 or 50 <= item <= 100000)
    ):
        return
    if (
        kind == "gift"
        and cat == "gift"
        and all(type(x) == int and x > 0 for x in ref[1:3])
        and re.fullmatch("[A-Z]{2,6}", ref[3])
    ):
        return
    raise Problem("Неподдерживаемый товар или регион")


def check_inputs(fields):
    allowed = {
        "player_id",
        "account_id",
        "user_id",
        "character_id",
        "server_id",
        "server_region",
        "server",
        "region",
        "zone_id",
        "uid",
        "email",
        "password",
        "otp",
        "genshin_uid",
        "role_id",
    }
    if not fields or len(fields) > 8 or len({i["key"] for i in fields}) != len(fields):
        raise Problem("Проверь поля игры")
    for f in fields:
        if (
            f["key"] not in allowed
            or f["type"] not in ("select", "text")
            or not f.get("label")
        ):
            raise Problem("Неподдерживаемое поле игры")
        if f["type"] == "select" and not 1 <= len(f.get("options", [])) <= 60:
            raise Problem("Проверь список вариантов")


def validate_custom(x):
    k, r = x["kind"], x["ref"]
    validate_ref(k, r)
    ff = x["funpay_fields"]
    if (
        type(x["node_id"]) != int
        or x["node_id"] < 1
        or not isinstance(x["title"], str)
        or not 1 <= len(x["title"]) <= 250
        or not ff.get("fields[desc][ru]")
    ):
        raise Problem("Нужны node_id, title и русское описание")
    for key, value in ff.items():
        if (
            not re.fullmatch(r"fields\[[A-Za-z0-9_]+\](?:\[(?:ru|en)\])?", key)
            or key.startswith(("fields[images]", "fields[secrets]"))
            or not isinstance(value, str)
            or len(value) > 12000
            or re.search(r"(?im)^\s*(fz|ds)\s*:", value)
        ):
            raise Problem("Недопустимое поле или чужая метка")
    fields = x.get("inputs", []) if k == "topup" else []
    if k == "topup":
        check_inputs(fields)
    return dict(
        sku=sku_for(k, r),
        kind=k,
        ref=r,
        title=x["title"],
        node_id=x["node_id"],
        inputs=fields,
        funpay_fields=ff,
        usd=None,
    )


def send_file(chat, name, body):
    stream = io.BytesIO(body.encode("utf8"))
    stream.name = name
    bot.send_document(chat, stream, visible_file_name=name)


def catalog_table(chat, kind, category=None):
    rows = []

    def add(title, ref, price="", stock=""):
        rows.append((title, ref, price, stock))

    if kind in ("topup", "key", "card") and not category:
        path = {"topup": "topups", "key": "gamekeys", "card": "giftcards"}[kind]
        args = {"limit": 500}
        seen = set()
        while True:
            data = api(path, **args)
            for x in data["items"]:
                cat = x["game_id" if kind == "key" else "category_id"]
                add(x["name"] + " " + (x.get("region") or ""), cat)
            meta = data["meta"]
            cursor = meta.get("next_cursor")
            if not meta.get("has_more"):
                break
            if not cursor or cursor in seen:
                raise Problem("Ошибка пагинации поставщика")
            seen.add(cursor)
            args["cursor"] = cursor
    elif kind == "gift" and not category:
        for x in api("steam-gifts/games")["games"]:
            add(x["name"], x["appid"])
    elif kind == "gift":
        for offer in api("steam-gifts/games/" + str(int(category)))["offers"]:
            for reg in offer["regions"]:
                add(
                    offer["name"],
                    f"gift {category} {offer['sub_id']} {reg['region']}",
                    reg["price"],
                )
    elif kind in ("topup", "card", "key"):
        validate_ref(kind, [category, "item"])
        path = {
            "topup": "topups/offers",
            "card": "giftcards/cards",
            "key": "gamekeys/keys",
        }[kind]
        d = api(
            path,
            **({"game_id": category} if kind == "key" else {"category_id": category}),
        )
        if kind == "topup":
            check_inputs(d["fields"])
        for x in d["keys" if kind == "key" else "offers"]:
            item = x[{"key": "key_id", "card": "card_id", "topup": "offer_id"}[kind]]
            add(
                x["name"],
                f"{kind} {category} {item}",
                x["price_usd"],
                x.get("stock", ""),
            )
    elif kind == "premium":
        for x in api("telegram/premium")["plans"]:
            add("Premium", f"premium {x['months']}", x["price_usd"])
    elif kind == "stars":
        x = api("telegram/stars")
        add(
            f"Stars • за единицу, заказ от {x['min_amount']} до {x['max_amount']}",
            "stars 1",
            x["price_per_star"],
        )
    elif kind == "steam":
        cache = {}
        for cur in ("USD", "RUB", "KZT", "UAH"):
            cost, high, low = pricing(dict(kind=kind, ref=["refill", cur]), cache)
            add(f"Steam • {low}–{high}", f"steam {cur}", round(cost, 7))

    title = KINDS[kind]
    body = f"""<!doctype html><meta charset=utf-8><title>{title}</title>
<style>body{{font:16px sans-serif;margin:4%;color:#183353}}td,th{{padding:10px;text-align:left}}
tr:nth-child(even){{background:#edf4fc}}td:nth-child(2){{font-family:monospace}}</style>
<h1>FazerCards · {title}</h1><p>Позиций {len(rows)} · Для поиска нажмите Ctrl+F</p>
<table><tr><th>Название</th><th>ID категории или параметры привязки</th><th>USD</th><th>Остаток</th></tr>"""
    body += "".join(
        "<tr>" + "".join("<td>" + html.escape(str(v)) + "</td>" for v in row) + "</tr>"
        for row in rows
    )
    send_file(chat, kind + ".html", body + "</table>")


def ask(chat, act, text):
    bot.clear_step_handler_by_chat_id(chat)
    bot.register_next_step_handler(
        bot.send_message(chat, text, parse_mode=None), receive, act
    )


def row_for(lid):
    rows = sql("SELECT * FROM lots WHERE lot_id=?", str(lid))
    if not rows:
        raise Problem("Привязка не найдена")
    return rows[0]


def check_busy(sku):
    if sql(
        "SELECT 1 FROM orders WHERE sku=? AND state NOT IN ('done','closed','refunded','manual')",
        sku,
    ):
        raise Problem("Сначала заверши заказы по этому лоту")


def read_lot(lid, marker=None):
    lot = c.account.get_lot_fields(int(lid))
    if (
        str(lot.lot_id) != str(lid)
        or lot.auto_delivery
        or lot.currency.code.lower() != "rub"
        or lot.secrets
    ):
        raise Problem("Нужен собственный лот в RUB без встроенной выдачи")
    if marker and markers_from_text(lot.description_ru) != [marker]:
        raise Problem("Проверь метку в описании")
    return lot


def markers_from_text(s):
    return re.findall(r"(?m)^[ \t]*fz: (fz_[0-9a-f]{20})\s*$", s or "")


def parse_link(text):
    lid, k, *v = text.split()
    if not lid.isdigit() or not v:
        raise Problem("Введи номер лота и параметры из HTML")
    if k in ("stars", "premium"):
        ref = [k, int(v[0])]
    elif k == "steam":
        ref = ["refill", v[0].upper()]
    elif k == "gift":
        ref = ["gift", int(v[0]), int(v[1]), v[2].upper()]
    else:
        ref = v
    if len(v) != (3 if k == "gift" else 1 if k in ("stars", "premium", "steam") else 2):
        raise Problem("Неверное число параметров")
    validate_ref(k, ref)
    return str(int(lid)), k, ref


def prepare_link(text):
    lid, k, r = parse_link(text)
    lot = read_lot(lid)
    sku = sku_for(k, r)
    if lot.active or lot.fields.get("active") == "on":
        raise Problem("Сначала выключи лот на FunPay")
    if sql("SELECT 1 FROM lots WHERE sku=? OR lot_id=?", sku, lid) or sql(
        "SELECT 1 FROM catalog_imports WHERE sku=?", sku
    ):
        raise Problem("Уже есть привязка товара, лота или незавершённый импорт")
    if re.search(
        r"(?im)^\s*(fz|ds)\s*:",
        (lot.description_ru or "") + "\n" + (lot.description_en or ""),
    ):
        raise Problem("В описании уже есть метка")
    fields = {
        key: v
        for key, v in lot.fields.items()
        if key.startswith("fields[")
        and key
        not in ("fields[images]", "fields[payment_msg][ru]", "fields[payment_msg][en]")
        and isinstance(v, str)
        and v
    }
    if not lot.description_ru:
        raise Problem("Добавь русское описание на FunPay")
    e = dict(
        kind=k,
        ref=r,
        sku=sku,
        inputs=[],
        title=(lot.title_ru or lot.description_ru.splitlines()[0])[:160],
        node_id=int(lot.fields["node_id"]),
        funpay_fields=fields,
    )
    cache = {}
    if k == "topup":
        d = api("topups/offers", category_id=r[0])
        check_inputs(d["fields"])
        e["inputs"] = d["fields"]
        cost, high, low = pricing(e, cache)
        if high < low:
            raise Problem("Товара нет в наличии")
        e["usd"] = str(cost)
    return lid, lot, e, seller_price(k, cost)


def link(text, expected=None):
    with orders_lock, lot_write_lock:
        if batch.locked():
            raise Problem("Дождись завершения обработки")
        lid, lot, e, price = prepare_link(text)
        summary = (
            f"FunPay {lid} • {e['title']}\nFazerCards • {e['kind']} {e['ref']}\n"
            f"Сейчас {lot.price} ₽, по наценке {price} ₽. Лот останется выключенным, цена сохранится."
        )
        fingerprint = hashlib.sha256(
            json.dumps([summary, e], sort_keys=True).encode()
        ).hexdigest()
        if expected is None:
            return summary, fingerprint
        if fingerprint != expected:
            raise Problem("Данные изменились. Начни привязку заново")
        marker = "fz_" + secrets.token_hex(10)
        for key in ("description_ru", "description_en"):
            s = getattr(lot, key)
            if s or key == "description_ru":
                setattr(lot, key, s.rstrip() + "\n\nfz: " + marker)
        lot.active = False
        c.account.save_lot(lot)
        read_lot(lid, marker)
        bind_catalog_offer(str(c.account.id), e, lid, marker)


def change_lot(lid, op):
    with orders_lock, lot_write_lock:
        if batch.locked():
            raise Problem("Дождись завершения обработки")
        row = row_for(lid)
        e = json.loads(row["entry"])
        lot = read_lot(lid, row["marker"])
        if op == "unlink":
            check_busy(row["sku"])
            lot.active = False
            for key in ("description_ru", "description_en"):
                value = getattr(lot, key) or ""
                setattr(
                    lot,
                    key,
                    re.sub(
                        r"(?m)^[ \t]*fz: " + row["marker"] + r"[ \t]*\r?$", "", value
                    ).rstrip(),
                )
            c.account.save_lot(lot)
            saved = read_lot(lid)
            if saved.active or row["marker"] in (saved.description_ru or ""):
                raise Problem("FunPay не подтвердил снятие метки")
            with db_lock, connect() as con:
                con.execute("DELETE FROM lots WHERE sku=?", (row["sku"],))
                con.execute(
                    "DELETE FROM catalog_imports WHERE sku=? AND account_id=?",
                    (row["sku"], str(c.account.id)),
                )
            return
        if op == "off":
            lot.active = False
        elif op in ("on", "reprice"):
            usd, high, low = pricing(e, {})
            if high < low:
                raise Problem("Недостаточно товара")
            lot.price = float(seller_price(e["kind"], usd))
            if lot.amount is not None:
                lot.amount = high
            if op == "on":
                if pref("sales") != "1":
                    raise Problem("Сначала включи закупки")
                lot.active = True
            else:
                raise Problem("Неизвестная операция")
            c.account.save_lot(lot)
            if op != "reprice":
                sql("UPDATE lots SET hidden=0 WHERE sku=?", row["sku"])


def configure(lid, text):
    with orders_lock, lot_write_lock:
        row = row_for(lid)
        check_busy(row["sku"])
        e = json.loads(row["entry"])
        if text == "-":
            e.pop("labels", None)
            e.pop("defaults", None)
        else:
            key, label, *option = [s.strip() for s in text.split("|")]
            field = lookup(original_fields(e), "key", key)
            if not 1 <= len(label) <= 80 or any(ch in label for ch in "\n\r<>"):
                raise Problem("Подсказка от 1 до 80 символов")
            e.setdefault("labels", {})[key] = label
            defaults = e.setdefault("defaults", {})
            defaults.pop(key, None)
            if option and option[0]:
                if key not in ("region", "server", "server_region") or not field.get(
                    "options"
                ):
                    raise Problem("Закрепить можно только регион или сервер из списка")
                defaults[key] = lookup(field["options"], "value", option[0])["value"]
            sql("UPDATE lots SET entry=? WHERE sku=?", json.dumps(e), row["sku"])


def page(chat, kind, index):
    index = max(0, int(index))
    history = kind == "history"
    query = (
        "SELECT o.*,r.detail FROM orders o LEFT JOIN reasons r ON o.oid=r.oid ORDER BY o.ts DESC"
        if history
        else "SELECT * FROM lots ORDER BY CAST(lot_id AS INTEGER)"
    )
    rows = sql(query + " LIMIT 9 OFFSET ?", 8 * index)
    lines = [
        ("📜 История заказов • UTC" if history else "📦 Мои лоты")
        + f" • стр. {index + 1}",
        SEP,
    ]
    buttons = []
    for r in rows[:8]:
        if history:
            when = datetime.datetime.fromtimestamp(r["ts"] or 0, datetime.UTC).strftime(
                "%d.%m %H:%M"
            )
            lines.append(
                f"{when} #{r['oid']} • {r['state']} • {r['paid']} ₽\n"
                f"{r['sku']} × {r['qty']} • FZR {r['rid'] or '—'} • {r['cost'] or '—'} USD "
                + (r["detail"] or "")[:100]
            )
        else:
            buttons.append(
                (
                    "lot:" + r["lot_id"],
                    r["lot_id"] + " " + json.loads(r["entry"])["title"][:38],
                )
            )
    if index:
        buttons.append((f"{kind}:{index - 1}", "← Назад"))
    if len(rows) > 8:
        buttons.append((f"{kind}:{index + 1}", "Далее →"))
    if not rows:
        lines.append("Список пуст")
    buttons.append(("home", "Меню"))
    panel(chat, "\n".join(lines), buttons)


def lot_panel(chat, lid):
    row = row_for(lid)
    e = json.loads(row["entry"])
    lot = read_lot(lid, row["marker"])
    actions = (
        [("off", "🙈 Скрыть")]
        if lot.active
        else [("on", "▶️ Включить по расчётной цене")]
    )
    actions += [("reprice", "🏷 Пересчитать цену"), ("unlink", "🔗 Снять привязку")]
    if original_fields(e):
        actions.append(("fields", "📝 Поля покупателя"))
    panel(
        chat,
        f"📦 {e['title']} • {lot.price} ₽\n{e['ref']}\nhttps://funpay.com/lots/offerEdit?offer={lid}\n"
        + ("✅ Включён" if lot.active else "🙈 Скрыт")
        + (" по остатку" if row["hidden"] else ""),
        [(a + ":" + lid, t) for a, t in actions]
        + [("lots:0", "К списку"), ("home", "Меню")],
    )


def extra_input(msg, act):
    chat = msg.chat.id
    text = (msg.text or "").strip()
    if act == "api":
        install_key(msg)
        bot.send_message(chat, "🔑 Ключ проверен и заменён")
    elif act == "offset":
        n = D(text.replace(",", "."))
        if not n.is_finite() or abs(n) > 50:
            raise Problem("Допустимая поправка от −50 до 50 ₽")
        if pref("fx") == "1":
            refresh_rate(offset=n)
        else:
            put("offset", n)
    elif act == "link":
        summary, fp = link(text)
        ask(
            chat,
            ("confirm", text, fp),
            summary + "\n\nСверь товар, номинал и регион. Для привязки напиши ДА.",
        )
        return True
    elif isinstance(act, tuple) and act[0] == "confirm":
        if text.upper() == "ДА":
            link(act[1], act[2])
            bot.send_message(chat, "✅ Привязка создана")
    elif isinstance(act, str) and act.startswith("fields:"):
        configure(act.split(":")[1], text)
        bot.send_message(chat, "✅ Настройки полей сохранены")
    elif isinstance(act, str) and act.startswith("offers:"):
        catalog_table(chat, act.split(":")[1], text)
        return True
    else:
        return False
    home(chat)
    return True


def extra_callback(chat, act, report):
    op, _, arg = act.partition(":")
    if op in ("lots", "history"):
        page(chat, op, arg)
    elif op == "lot":
        lot_panel(chat, arg)
    elif op in ("on", "off", "unlink", "reprice"):
        label = {
            "on": "Включить лот по расчётной цене",
            "off": "Скрыть лот",
            "unlink": "Скрыть и отвязать лот без удаления с FunPay",
            "reprice": "Обновить цену по наценке",
        }[op]
        panel(
            chat, f"{label} {arg}?", [("do:" + act, "Подтвердить"), ("home", "Отмена")]
        )
    elif op == "do":
        action, lid = arg.split(":")
        change_lot(lid, action)
        report("✅ Готово • " + lid)
    elif op == "fields":
        e = json.loads(row_for(arg)["entry"])
        lines = [
            "Ключ | Подсказка | значение из списка (необязательно). Без значения бот спросит покупателя. Для сброса отправь знак минус."
        ]
        for f in original_fields(e):
            key = f["key"]
            lines.append(
                key
                + " | "
                + e.get("labels", {}).get(key, f["label"])
                + " | "
                + str(e.get("defaults", {}).get(key, ""))
            )
            lines.extend(
                str(v["value"]) + " — " + v["label"] for v in f.get("options", [])
            )
        ask(chat, act, "\n".join(lines)[:3900])
    elif op == "browse":
        panel(
            chat,
            "📄 Выбери раздел поставщика. HTML откроется в браузере.",
            [("list:" + k, v) for k, v in KINDS.items()] + [("home", "Меню")],
        )
    elif op == "list":
        catalog_table(chat, arg)
        if arg in ("topup", "key", "card", "gift"):
            ask(
                chat,
                "offers:" + arg,
                "Отправь ID из таблицы для получения номиналов и цен или /fazer для выхода.",
            )
    elif op == "link":
        ask(
            chat,
            act,
            "Выключи лот. Введи ID лота FunPay, пробел и параметры привязки из HTML. Например 12345678 topup wuthering_waves 60_lunite. Для Steam — 12345678 steam RUB.",
        )
    elif op == "api":
        if os.getenv("FAZER_API_KEY"):
            raise Problem("Ключ задан в окружении. Для замены измени FAZER_API_KEY.")
        ask(
            chat,
            act,
            "Отправь только новый ключ FazerCards. Бот попробует удалить сообщение. Ключ общий для этой установки. Для настройки без Telegram используй FAZER_API_KEY или api_key.txt.",
        )
    elif op == "offset":
        ask(
            chat,
            act,
            "Поправка в ₽ к курсу ЦБ. Сейчас " + pref("offset") + " ₽. Пример 2.5",
        )
    elif op == "fx":
        if pref("fx") == "1":
            put("fx", 0)
        else:
            refresh_rate(enable=True)
        home(chat)
    elif op == "refund":
        if pref("refund") == "1":
            put("refund", 0)
            home(chat)
        else:
            panel(
                chat,
                "Автоматически возвращать деньги на FunPay при повторно подтверждённом возврате поставщика? Тайм-ауты и ошибки остаются на ручной проверке.",
                [("refundyes", "Включить"), ("home", "Отмена")],
            )
    elif op == "refundyes":
        put("refund", 1)
        home(chat)
    elif op == "export":
        entries = [validate_custom(e) for e in bound()]
        if not entries:
            raise Problem("Нет привязанных товаров")
        send_file(
            chat,
            "fazer_export.json",
            json.dumps(
                dict(provider="fazercards", version=1, lots=entries),
                ensure_ascii=False,
                indent=2,
            ),
        )
    elif op == "info":
        report(
            "ℹ️ Укажи ключ и курс. Импортируй JSON или привяжи выключенный лот по HTML. "
            "Проверь цены перед включением закупок. Настройки доступны авторизованным "
            "администраторам в личном чате. История показывает ID поставщика для ручной "
            "сверки. Не повторяй неопределённые операции."
        )
    else:
        return False
    return True


def init_commands(cardinal, *args):
    global c, tg, bot
    c = cardinal
    tg = cardinal.telegram
    if tg:
        bot = tg.bot
        cardinal.add_telegram_commands(UUID, [("fazer", "FazerCards", True)])
        tg.msg_handler(menu, commands=["fazer"])
        tg.cbq_handler(
            callback, func=lambda q: bool(q.data and q.data.startswith("fz_"))
        )


def after_init(cardinal, *args):
    setup()
    stop.clear()
    spawn(monitor)
    spawn(batch_loop)


def shutdown(*args):
    stop.set()


BIND_TO_PRE_INIT = [init_commands]
BIND_TO_POST_INIT = [after_init]
BIND_TO_NEW_ORDER = [on_new_order]
BIND_TO_NEW_MESSAGE = [on_message]
BIND_TO_ORDER_STATUS_CHANGED = [status_changed]
BIND_TO_EXIT = [shutdown]
BIND_TO_DELETE = []
