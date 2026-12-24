"""
Плагин напоминания о подтверждении заказа для FunPay Cardinal.
Отслеживает оплаченные заказы, напоминает о подтверждении и создает ОДИН групповой тикет
в поддержку, когда накапливается определенное количество неподтвержденных заказов.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from cardinal import Cardinal

import json
import logging
import os
import re
import time
import uuid
from threading import Event as ThreadEvent
from threading import Thread

import requests
from FunPayAPI.types import OrderStatuses
from FunPayAPI.updater.events import (
    InitOrderEvent,
    NewOrderEvent,
    OrderStatusChangedEvent,
)

logger = logging.getLogger("FPC.order_confirm_reminder")

# ============================================================
# Метаданные плагина
# ============================================================
NAME = "✅ Напоминание + Групповой авто-тикет"
VERSION = "2.0.0"
DESCRIPTION = (
    "Напоминает о подтверждении (2 раза). "
    "Если заказов накапливается >= 3 шт. и они просрочены, создает ОДИН групповой тикет в поддержку."
)
CREDITS = "coluber-dev"
UUID = str(uuid.uuid4())
SETTINGS_PAGE = False
BIND_TO_DELETE = None

# ============================================================
# Настройки
# ============================================================
FIRST_REMINDER_HOURS = 2
SECOND_REMINDER_HOURS = 24
HOURS_AFTER_SECOND_REMINDER = (
    24  # Через сколько часов после 2-го напоминания заказ считается "готовым к тикету"
)

# НАСТРОЙКИ ГРУППОВОГО ТИКЕТА
MIN_ORDERS_FOR_TICKET = (
    3  # Минимальное кол-во заказов для создания одного тикета (поставьте 3 или 4)
)
MAX_ORDERS_PER_TICKET = (
    10  # Максимум заказов в одном тикете (защита от гигантских списков)
)

MAX_REMINDERS = 2
MIN_ORDER_PRICE = 0
MAX_ORDER_AGE_HOURS = 120  # Увеличено, так как теперь мы ждем накопления заказов

FIRST_REMINDER_TEXT = (
    "Здравствуйте, {buyer_username}! 👋\n\n"
    "Ваш заказ #{order_id} оплачен и товар доставлен.\n"
    "Пожалуйста, подтвердите выполнение заказа, если всё в порядке. ✅\n\n"
    "Если возникли вопросы — напишите, я на связи!"
)

SECOND_REMINDER_TEXT = (
    "Здравствуйте, {buyer_username}! 🙏\n\n"
    "Напоминаю о заказе #{order_id}.\n"
    "Если вы получили товар и всё в порядке, пожалуйста, подтвердите заказ. ✅\n\n"
    "Если есть какие-либо проблемы — дайте знать, помогу!"
)

# ============================================================
# Хранилище данных
# ============================================================
STORAGE_DIR = "storage/plugins/order_confirm_reminder"
STORAGE_FILE = os.path.join(STORAGE_DIR, "tracked_orders.json")
# Структура: {order_id: {"buyer_username": str, "chat_id": str, "paid_at": float, "reminders_sent": int, "price": float, "ticket_ready": bool, "ticket_sent": bool}}
tracked_orders: dict = {}

_stop_event = ThreadEvent()
_worker_thread: Thread | None = None
_cardinal_ref: Cardinal | None = None


def _load_storage():
    global tracked_orders
    if os.path.exists(STORAGE_FILE):
        try:
            with open(STORAGE_FILE, "r", encoding="utf-8") as f:
                tracked_orders = json.load(f)
            logger.info(f"[OrderConfirm] Загружено {len(tracked_orders)} заказов.")
        except Exception as e:
            logger.error(f"[OrderConfirm] Ошибка загрузки хранилища: {e}")
            tracked_orders = {}
    else:
        tracked_orders = {}


def _save_storage():
    os.makedirs(STORAGE_DIR, exist_ok=True)
    try:
        with open(STORAGE_FILE, "w", encoding="utf-8") as f:
            json.dump(tracked_orders, f, ensure_ascii=False, indent=2)
    except Exception as e:
        logger.error(f"[OrderConfirm] Ошибка сохранения хранилища: {e}")


def _format_text(template: str, order_id: str, buyer_username: str) -> str:
    return template.format(order_id=order_id, buyer_username=buyer_username)


def _check_order_status(cardinal: Cardinal, order_id: str) -> OrderStatuses | None:
    try:
        order = cardinal.account.get_order(order_id)
        if order:
            return order.status
    except Exception as e:
        logger.debug(f"[OrderConfirm] Не удалось проверить статус {order_id}: {e}")
    return None


def _send_reminder(cardinal: Cardinal, order_id: str, data: dict):
    reminders_sent = data["reminders_sent"]
    buyer_username = data["buyer_username"]
    chat_id = data["chat_id"]

    text = _format_text(
        FIRST_REMINDER_TEXT if reminders_sent == 0 else SECOND_REMINDER_TEXT,
        order_id,
        buyer_username,
    )
    logger.info(
        f"[OrderConfirm] Отправка напоминания #{reminders_sent + 1} для заказа #{order_id}"
    )

    try:
        result = cardinal.send_message(chat_id, text, buyer_username, watermark=False)
        if result:
            data["reminders_sent"] = reminders_sent + 1
            data["last_reminder_at"] = time.time()
            _save_storage()
            logger.info(
                f"[OrderConfirm] Напоминание #{data['reminders_sent']} отправлено для #{order_id}"
            )

            if cardinal.telegram:
                from tg_bot import utils as tg_utils

                Thread(
                    target=cardinal.telegram.send_notification,
                    args=(
                        f"✅ <b>Напоминание #{data['reminders_sent']}/{MAX_REMINDERS}</b>\nЗаказ: <code>#{order_id}</code>\nПокупатель: <b>{buyer_username}</b>",
                    ),
                    kwargs={"notification_type": tg_utils.NotificationTypes.other},
                    daemon=True,
                ).start()
    except Exception as e:
        logger.error(f"[OrderConfirm] Ошибка отправки напоминания для #{order_id}: {e}")


def _create_batch_support_ticket(cardinal: Cardinal, orders_batch: list):
    """Создает ОДИН тикет в поддержку со списком заказов."""
    golden_key = getattr(cardinal.account, "golden_key", None)
    if not golden_key:
        logger.error("[OrderConfirm] Не удалось извлечь golden_key из сессии Cardinal!")
        return False

    # Формируем красивый HTML-список заказов
    orders_list_html = "<br>".join(
        [f"• Заказ #{o['order_id']} (Покупатель: {o['buyer']})" for o in orders_batch]
    )

    body_html = (
        "<p>Здравствуйте, поддержка FunPay!</p>"
        "<p>Несколько покупателей не подтверждают выполнение заказов, хотя товар был доставлен в полном объеме и претензий в чате не высказывалось.</p>"
        "<p>Прошу принудительно подтвердить следующие заказы:</p>"
        f"<p><b>{orders_list_html}</b></p>"
        "<p>Заранее спасибо за помощь!</p>"
    )

    try:
        session = requests.Session()
        session.headers["User-Agent"] = getattr(
            cardinal.account,
            "user_agent",
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        )
        session.cookies.set("golden_key", golden_key, domain=".funpay.com")

        resp = session.get(
            "https://funpay.com/support/sso", allow_redirects=False, timeout=15
        )
        redirect_url = resp.headers.get("Location")
        if not redirect_url:
            raise RuntimeError("Не удалось получить ссылку для входа в поддержку")

        session.get(redirect_url, allow_redirects=False, timeout=15)

        form_url = "https://funpay.com/support/tickets/new/1"
        page = session.get(form_url, timeout=15).text
        token_match = re.search(r'name="ticket\[_token\]"[^>]*value="([^"]+)"', page)
        if not token_match:
            raise RuntimeError(
                "Не удалось найти CSRF-токен на странице создания тикета."
            )
        token = token_match.group(1)

        create_url = "https://funpay.com/support/tickets/create/1"
        form_data = {
            "ticket[fields][1]": cardinal.account.username,
            "ticket[fields][2]": cardinal.account.username,
            "ticket[fields][3]": "Продавец",
            "ticket[fields][5]": "5",  # ID темы "Покупатель не подтверждает выполнение заказа"
            "ticket[comment][body_html]": body_html,
            "ticket[comment][attachments]": "",
            "ticket[_token]": token,
        }

        resp = session.post(create_url, data=form_data, timeout=30)
        if resp.status_code == 200 and resp.json().get("action"):
            ticket_url = resp.json()["action"].get("url", "Неизвестная ссылка")
            order_ids = ", ".join([f"#{o['order_id']}" for o in orders_batch])
            logger.info(
                f"[OrderConfirm] ✅ УСПЕШНО создан групповой тикет для заказов: {order_ids}"
            )

            if cardinal.telegram:
                from tg_bot import utils as tg_utils

                Thread(
                    target=cardinal.telegram.send_notification,
                    args=(
                        f"🎫 <b>Создан ГРУППОВОЙ тикет в поддержку!</b>\n"
                        f"Заказов: <code>{len(orders_batch)} шт.</code> ({order_ids})\n"
                        f"Ссылка: <a href='https://funpay.com{ticket_url}'>Открыть тикет</a>",
                    ),
                    kwargs={"notification_type": tg_utils.NotificationTypes.other},
                    daemon=True,
                ).start()
            return True
        else:
            raise RuntimeError(
                f"Поддержка вернула ошибку: {resp.status_code} | {resp.text[:200]}"
            )

    except Exception as e:
        logger.error(f"[OrderConfirm] ❌ Ошибка создания тикета: {e}")
        return False


def _worker_loop():
    logger.info("[OrderConfirm] Фоновый поток запущен.")

    while not _stop_event.is_set():
        try:
            now = time.time()
            orders_to_remove = []

            # 1. Проверяем статусы и отправляем напоминания / маркируем как готовые к тикету
            for order_id, data in list(tracked_orders.items()):
                if _stop_event.is_set():
                    break

                reminders_sent = data["reminders_sent"]
                paid_at = data["paid_at"]
                hours_since_paid = (now - paid_at) / 3600
                last_reminder_at = data.get("last_reminder_at", paid_at)
                hours_since_last_reminder = (now - last_reminder_at) / 3600
                ticket_ready = data.get("ticket_ready", False)
                ticket_sent = data.get("ticket_sent", False)

                if hours_since_paid > MAX_ORDER_AGE_HOURS:
                    logger.info(
                        f"[OrderConfirm] Заказ #{order_id} слишком старый, убираю."
                    )
                    orders_to_remove.append(order_id)
                    continue

                if _cardinal_ref:
                    current_status = _check_order_status(_cardinal_ref, order_id)
                    if current_status == OrderStatuses.CLOSED:
                        logger.info(
                            f"[OrderConfirm] Заказ #{order_id} подтверждён. Убираю."
                        )
                        orders_to_remove.append(order_id)
                        continue
                    elif current_status == OrderStatuses.REFUNDED:
                        logger.info(
                            f"[OrderConfirm] Заказ #{order_id} возвращён. Убираю."
                        )
                        orders_to_remove.append(order_id)
                        continue

                # Логика напоминаний
                if reminders_sent < MAX_REMINDERS:
                    should_remind = (
                        reminders_sent == 0 and hours_since_paid >= FIRST_REMINDER_HOURS
                    ) or (
                        reminders_sent == 1
                        and hours_since_last_reminder >= SECOND_REMINDER_HOURS
                    )
                    if should_remind:
                        _send_reminder(_cardinal_ref, order_id, data)

                # Логика маркировки для тикета
                elif (
                    reminders_sent >= MAX_REMINDERS
                    and not ticket_ready
                    and not ticket_sent
                ):
                    if hours_since_last_reminder >= HOURS_AFTER_SECOND_REMINDER:
                        logger.info(
                            f"[OrderConfirm] Заказ #{order_id} помечен как готовый к тикету."
                        )
                        data["ticket_ready"] = True
                        _save_storage()

            # Удаляем обработанные (закрытые/возвращенные/старые) заказы
            for order_id in orders_to_remove:
                del tracked_orders[order_id]
            if orders_to_remove:
                _save_storage()

            # 2. ПРОВЕРКА НАКОПИТЕЛЬНЫХ ТИКЕТОВ
            # Собираем все заказы, которые готовы к тикету и еще не отправлены
            ready_orders = [
                {"order_id": oid, "buyer": data["buyer_username"]}
                for oid, data in tracked_orders.items()
                if data.get("ticket_ready", False)
                and not data.get("ticket_sent", False)
            ]

            # Если их достаточно для создания тикета
            if len(ready_orders) >= MIN_ORDERS_FOR_TICKET:
                # Берем не больше MAX_ORDERS_PER_TICKET за один раз
                batch = ready_orders[:MAX_ORDERS_PER_TICKET]
                logger.info(
                    f"[OrderConfirm] Накопилось {len(batch)} заказов. Создаю групповой тикет..."
                )

                success = _create_batch_support_ticket(_cardinal_ref, batch)

                if success:
                    # Помечаем успешные как отправленные и убираем из отслеживания
                    for item in batch:
                        oid = item["order_id"]
                        if oid in tracked_orders:
                            tracked_orders[oid]["ticket_sent"] = True
                            orders_to_remove.append(oid)

                    for order_id in orders_to_remove:
                        tracked_orders.pop(order_id, None)
                    _save_storage()

        except Exception as e:
            logger.error(f"[OrderConfirm] Ошибка в фоновом потоке: {e}")
            logger.debug("TRACEBACK", exc_info=True)

        _stop_event.wait(300)  # Проверка каждые 5 минут

    logger.info("[OrderConfirm] Фоновый поток остановлен.")


# ============================================================
# Хэндлеры событий Cardinal
# ============================================================
def on_new_order(cardinal: Cardinal, event: NewOrderEvent):
    global _cardinal_ref
    _cardinal_ref = cardinal
    order = event.order

    if order.status is not OrderStatuses.PAID:
        return
    if hasattr(order, "i_am_buyer") and order.i_am_buyer:
        return
    if MIN_ORDER_PRICE > 0 and order.price < MIN_ORDER_PRICE:
        return

    order_id = order.id
    if order_id in tracked_orders:
        return

    tracked_orders[order_id] = {
        "buyer_username": order.buyer_username,
        "chat_id": order.chat_id,
        "paid_at": time.time(),
        "reminders_sent": 0,
        "last_reminder_at": time.time(),
        "price": float(order.price) if order.price else 0,
        "ticket_ready": False,
        "ticket_sent": False,
    }
    _save_storage()
    logger.info(f"[OrderConfirm] Заказ #{order_id} добавлен в отслеживание.")


def on_order_status_changed(cardinal: Cardinal, event: OrderStatusChangedEvent):
    global _cardinal_ref
    _cardinal_ref = cardinal
    order = event.order
    order_id = order.id

    if order.status == OrderStatuses.CLOSED:
        if order_id in tracked_orders:
            del tracked_orders[order_id]
            _save_storage()
            logger.info(f"[OrderConfirm] Заказ #{order_id} подтверждён. Убираю.")
    elif order.status == OrderStatuses.REFUNDED:
        if order_id in tracked_orders:
            del tracked_orders[order_id]
            _save_storage()
            logger.info(f"[OrderConfirm] Заказ #{order_id} возвращён. Убираю.")
    elif order.status == OrderStatuses.PAID:
        if order_id not in tracked_orders:
            if hasattr(order, "i_am_buyer") and order.i_am_buyer:
                return
            tracked_orders[order_id] = {
                "buyer_username": order.buyer_username,
                "chat_id": order.chat_id,
                "paid_at": time.time(),
                "reminders_sent": 0,
                "last_reminder_at": time.time(),
                "price": float(order.price) if order.price else 0,
                "ticket_ready": False,
                "ticket_sent": False,
            }
            _save_storage()
            logger.info(f"[OrderConfirm] Заказ #{order_id} переоткрыт. Добавлен.")


def on_init_order(cardinal: Cardinal, event: InitOrderEvent):
    global _cardinal_ref
    _cardinal_ref = cardinal
    order = event.order
    if order.status is not OrderStatuses.PAID:
        return
    if hasattr(order, "i_am_buyer") and order.i_am_buyer:
        return

    order_id = order.id
    if order_id in tracked_orders:
        return

    tracked_orders[order_id] = {
        "buyer_username": order.buyer_username,
        "chat_id": order.chat_id,
        "paid_at": time.time(),
        "reminders_sent": 0,
        "last_reminder_at": time.time(),
        "price": float(order.price) if order.price else 0,
        "ticket_ready": False,
        "ticket_sent": False,
    }
    _save_storage()
    logger.info(f"[OrderConfirm] При инициализации добавлен заказ #{order_id}.")


def on_pre_start(cardinal: Cardinal):
    global _cardinal_ref, _worker_thread
    _cardinal_ref = cardinal
    _load_storage()
    _stop_event.clear()
    _worker_thread = Thread(target=_worker_loop, daemon=True, name="OrderConfirmWorker")
    _worker_thread.start()
    logger.info(
        f"[OrderConfirm] Плагин v{VERSION} запущен. Отслеживается {len(tracked_orders)} заказов."
    )


def on_post_stop(cardinal: Cardinal):
    _stop_event.set()
    _save_storage()
    logger.info("[OrderConfirm] Плагин остановлен, данные сохранены.")


def on_delete(cardinal: Cardinal):
    _stop_event.set()
    _save_storage()
    logger.info("[OrderConfirm] Плагин удалён.")


# ============================================================
# Привязка хэндлеров
# ============================================================
BIND_TO_PRE_START = [on_pre_start]
BIND_TO_POST_STOP = [on_post_stop]
BIND_TO_NEW_ORDER = [on_new_order]
BIND_TO_ORDER_STATUS_CHANGED = [on_order_status_changed]
BIND_TO_INIT_ORDER = [on_init_order]
BIND_TO_DELETE = on_delete
