# Digital Catalog Sync & Auto-Fulfillment

Модули автоматизации B2B-агрегатора для работы с площадками цифровых товаров: синхронизация каталога, автоматическая закупка у поставщиков, контроль маржи, выдача товара покупателю и сопровождение закрытия сделки.

> Смежный проект: [local-ai-media-parser](https://github.com/coluber-dev/local-ai-media-parser) — локальный on-premise ИИ-парсер финансовых новостей (Ollama + Ministral 8B + Tinkoff/MOEX + React-дашборд).

## Бизнес-задача

При работе с цифровыми товарами (eSIM, ваучеры, пополнения, подписки и т.п.) критичны четыре вещи:

1. **Отсутствие двойных списаний** при ретраях, обрывах сети и перезапусках бота.
2. **Контроль маржинальности** до момента закупки у поставщика.
3. **Прозрачный жизненный цикл заказа** с чётким разделением автоматической выдачи и ручного вмешательства.
4. **Своевременное закрытие сделки**, напоминания покупателю и эскалация зависших заказов в поддержку.

Проект закрывает этот цикл тремя модулями: `marketauto.py`, `sell_auto.py`, `order_confirm.py`.

## Модули

| Модуль | Ответственность |
| :--- | :--- |
| **`marketauto.py`** | Автовыдача и синхронизация каталога с REST API поставщика: идемпотентные запросы, серийная выдача (`qty > 1`), расчёт цен по курсу ЦБ, локальные SQLite-базы под каждый аккаунт продавца. |
| **`sell_auto.py`** | Коннектор к мультивалютному шлюзу (eSIM, ваучеры, пополнение балансов): подпись запросов `HMAC-SHA256`, финансовый гейт маржинальности `purchase_gate` перед закупкой, восстановление диалогов после рестарта. |
| **`order_confirm.py`** | Контроль закрытия сделок: отслеживание оплаченных заказов, напоминания покупателю через 2 и 24 часа, групповой тикет в поддержку при накоплении `>= 3` зависших заказов. |

## Архитектура

```mermaid
flowchart LR
    U[Покупатель в чате] --> B[Бот-агрегатор]
    B --> MA[marketauto.py]
    B --> SA[sell_auto.py]
    B --> OC[order_confirm.py]

    MA -->|REST + Idempotency-Key| P1[API поставщика каталога/выдачи]
    SA -->|HMAC-SHA256| P2[Мультивалютный шлюз]
    MA --> DB1[(SQLite: marketauto)]
    SA --> DB2[(SQLite: sell_auto)]
    OC --> J[(tracked_orders.json)]
    OC -->|напоминания / тикеты| TG[Telegram / поддержка]
    SA -->|алерт при блокировке маржи| TG
```

## Жизненный цикл заказа (state machine)

```mermaid
stateDiagram-v2
    [*] --> dialog: заказ оплачен
    dialog --> submitting: реквизиты собраны и подтверждены (+)
    dialog --> canceled: отказ (-) / таймаут

    submitting --> pending: пройден purchase_gate, запрос отправлен
    submitting --> manual: ошибка API / нестандартный статус

    pending --> multi: qty > 1
    pending --> sending: qty = 1, ответ поставщика получен
    multi --> sending: все единицы прошли ready -> posting -> waiting -> sending

    sending --> done: код/подтверждение отправлены покупателю
    sending --> manual: таймаут API > 1 часа / расхождение суммы

    done --> reminder: сделка не закрыта покупателем
    reminder --> batch_ticket: >= 3 зависших заказа
    reminder --> done: покупатель подтвердил

    manual --> done: ручное подтверждение
    manual --> canceled: отмена/возврат
```

## Sequence: безопасная закупка и выдача

```mermaid
sequenceDiagram
    participant Buyer as Покупатель
    participant Bot as Бот-агрегатор
    participant Gate as purchase_gate
    participant Sup as API поставщика / шлюза
    participant DB as SQLite
    participant SupT as Поддержка (Telegram)

    Buyer->>Bot: Оплата заказа
    Bot->>Buyer: Сбор реквизитов (UID, сервер, логин, код)
    Buyer->>Bot: Подтверждение данных (+)
    Bot->>Gate: Проверка курса ЦБ, комиссий, баланса и минимальной маржи
    alt Маржа ниже порога / цена выросла
        Gate-->>Bot: BLOCK
        Bot->>SupT: Алерт о сделке в минус
        Bot->>Buyer: Сообщение о ручной проверке
    else Маржа в норме
        Gate-->>Bot: OK
        Bot->>Sup: POST заказ (Idempotency-Key)
        Sup-->>Bot: accepted / pending / code
        Bot->>DB: Сохранить статус и финансовые параметры
        Bot->>Buyer: Выдача товара / код
    end
```

## Хранение данных и защита от дублей

- **Изолированные SQLite-базы под аккаунт продавца** (`marketauto.py`, `sell_auto.py`): таблицы `lots`, `orders`, `fp_series`, `fp_parts`, `dh_finance` не пересекаются между аккаунтами.
- **Потокобезопасность:** `RLock` для синхронизации операций внутри процесса.
- **Идемпотентность закупки:**
  - заголовок `Idempotency-Key` при запросах к поставщику;
  - таблица `dessly_submissions` фиксирует отправки, чтобы при обрыве сети или рестарте деньги не списались дважды.
- **Персистентность очередей (`order_confirm.py`):** состояние таймеров и счётчиков напоминаний сохраняется в `tracked_orders.json`, чтобы после перезапуска бота напоминания не отправлялись повторно.

```mermaid
erDiagram
    ORDERS {
        int id PK
        string order_uid
        string status
        float price_rub
        float cost_rub
        float margin_rub
        string idempotency_key
        datetime created_at
    }
    LOTS {
        int id PK
        string sku
        string supplier
        int qty
        float price_rub
    }
    FP_SERIES {
        int id PK
        string series_uid
        string status
    }
    FP_PARTS {
        int id PK
        int series_id FK
        string part_code
        string status
    }
    DESSLY_SUBMISSIONS {
        int id PK
        string idempotency_key
        string order_uid
        string payload_hash
        datetime submitted_at
    }
    DH_FINANCE {
        int id PK
        string op_type
        float amount
        datetime created_at
    }
    ORDERS ||--o{ FP_SERIES : "series"
    FP_SERIES ||--o{ FP_PARTS : "parts"
    ORDERS ||--o{ DESSLY_SUBMISSIONS : "submissions"
```

## Финансовый контроль (`purchase_gate`)

Перед любой закупкой проверяются:

1. актуальный курс ЦБ (валютный пересчёт);
2. комиссия витрины;
3. комиссия вывода;
4. остаток баланса у поставщика;
5. заданная минимальная маржа.

Если цена поставщика выросла и сделка уходит в минус — автозакупка блокируется, а продавец получает уведомление в Telegram. Это защищает от каскада убыточных заказов при резком изменении курса или тарифа поставщика.

## Надёжность и предохранители

- **Предохранитель `manual`:** срабатывает при таймауте API > 1 часа, расхождении в сумме или нестандартном статусе поставщика. Автовыдача останавливается до ручной проверки.
- **Серийные заказы (`multi`, `qty > 1`):** каждая единица проходит собственный подцикл `ready → posting → waiting → sending`, чтобы частичный сбой по одному коду не ломал весь заказ.
- **Напоминания и эскалация:** 2 и 24 часа после выдачи; при `>= 3` зависших заказов формируется один групповой тикет в поддержку вместо спама отдельными обращениями.
- **Восстановление диалогов:** после рестарта бота активные состояния и таймеры поднимаются из БД/JSON.

## Технологический стек

- **Язык:** Python.
- **Хранение:** SQLite (изолированные БД), JSON-персистентность очередей.
- **Интеграции:** REST API поставщиков, `HMAC-SHA256`, `Idempotency-Key`.
- **Конкурентность:** потоки + `RLock`.
- **Уведомления:** Telegram-бот / чат поддержки.

## Направления развития

- [ ] Переход с SQLite на PostgreSQL + миграции (Alembic) для мультипроцессной работы.
- [ ] Вынесение фоновых воркеров в отдельную очередь (Celery/RQ/APScheduler).
- [ ] Docker Compose для бота, воркеров и БД.
- [ ] Единый журнал аудита операций (структурированные логи + метрики).
- [ ] OpenAPI/Swagger-контракт для внутренних админ-эндпоинтов и health-check.

## Связанные проекты

- [local-ai-media-parser](https://github.com/coluber-dev/local-ai-media-parser) — локальный ИИ-парсер финансовых новостей: институциональные RSS (ЦБ, MOEX, агентства) → Ollama/Ministral 8B → строгий Pydantic JSON → котировки Tinkoff/MOEX → React-дашборд.

## Лицензия

Проект демонстрирует архитектуру и подходы к B2B-интеграциям; перед использованием в продакшене требуется адаптация под конкретных поставщиков и контур безопасности.
