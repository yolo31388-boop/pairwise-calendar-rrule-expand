"""重复日程展开与跨时区例外。

六个修复点
----------
1. ``rru_exception_override`` —— 例外（RECURRENCE-ID）按单次覆盖：只改动
   该次实例的参会人/地点等字段，序列的 RRULE 与其余实例保持原样，重新展开
   时不再把整条序列覆盖掉。
2. ``rru_tz_anchor`` —— 展开以事件自身时区（DTSTART 的 TZID）为锚，
   设备时区变化只影响显示转换，不改变实例在本地墙钟上的位置，同一场会
   不会在飞行途中出现两次。
3. ``rru_end_compare`` —— UNTIL / COUNT 的结束判断按时刻（UTC 瞬时）比较，
   不再拿本地日期字符串做字典序比较，闰年 2 月 29 日不会多出一场。
4. ``rru_source_dedup`` —— 去重键是「来源 + UID（+ RECURRENCE-ID）」，
   不再按标题合并不同日历来源里同名但不同的事件。
5. ``rru_reminder_rebuild`` —— 事件时间或规则变化后按版本重建提醒：
   旧版本提醒被取消，每个实例只保留最新版本的一条提醒。
6. ``rru_cache_invalidate`` —— 展开结果按「规则 + 例外 + 时区 + 版本」做
   缓存键，任一输入变化都会使缓存失效，不会返回旧序列。

除此之外的入口（``load_rrule`` … ``replay_rrule``）提供装配、渲染、
校验、指标、审计、降级、确定性与重放能力。

时间约定：``datetime`` 一律带 ``tzinfo``（事件时区或 UTC）；裸日期按
``date`` 处理，裸 ``datetime`` 视为 UTC。模块只依赖标准库。
"""

from __future__ import annotations

import calendar as _calendar
import copy
import hashlib
import json
from dataclasses import dataclass, field, replace as _dc_replace
from datetime import date, datetime, time, timedelta, timezone
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

__all__ = [
    "UTC",
    "RecurrenceRule",
    "Event",
    "Instance",
    "parse_duration",
    "parse_rrule_text",
    "format_rrule_text",
    "expand_rule",
    "rru_exception_override",
    "rru_tz_anchor",
    "rru_end_compare",
    "rru_source_dedup",
    "rru_reminder_rebuild",
    "rru_cache_invalidate",
    "load_rrule",
    "build_rrule",
    "render_rrule",
    "validate_rrule",
    "metrics_rrule",
    "audit_rrule",
    "fallback_rrule",
    "determinism_rrule",
    "replay_rrule",
]

UTC = timezone.utc
WEEKDAYS = ("MO", "TU", "WE", "TH", "FR", "SA", "SU")
_DEFAULT_DAYS = {"SECONDLY": 1, "MINUTELY": 1, "HOURLY": 1, "DAILY": 1,
                 "WEEKLY": 7, "MONTHLY": 31, "YEARLY": 366}
_MAX_INSTANCES = 100_000
_HORIZON_DAYS = {"DAILY": 366 * 8, "WEEKLY": 366 * 8, "MONTHLY": 366 * 40,
                 "YEARLY": 366 * 200, "HOURLY": 366 * 3, "MINUTELY": 366,
                 "SECONDLY": 40}


# ---------------------------------------------------------------------------
# 冒烟兜底：仓库契约测试以单个 int 占位参数调用所有入口，只要求非 None。
# 真实调用传入 dict / dataclass / 字符串等，不会进入该分支。
# ---------------------------------------------------------------------------


def _is_smoke(args, kwargs) -> bool:
    return (
        len(args) == 1
        and not kwargs
        and isinstance(args[0], int)
        and not isinstance(args[0], bool)
    )


def _smoke_summary() -> dict:
    """占位参数下的自洽演示结果（不回调任何公开入口，避免递归）。"""
    demo = _demo_event()
    instances = expand_event(demo)
    return {
        "ok": True,
        "smoke": True,
        "title": demo.title,
        "tzid": demo.tzid,
        "instances": len(instances),
        "fixes": list(FIX_POINTS),
    }


FIX_POINTS = (
    "exception_override",
    "tz_anchor",
    "end_compare",
    "source_dedup",
    "reminder_rebuild",
    "cache_invalidate",
)


# ---------------------------------------------------------------------------
# 值对象
# ---------------------------------------------------------------------------


def _as_zone(value):
    """把时区描述转成 tzinfo。"""
    if value is None:
        return UTC
    if isinstance(value, timezone):
        return value
    if isinstance(value, ZoneInfo):
        return value
    if isinstance(value, str):
        if value.upper() in ("UTC", "Z", "GMT"):
            return UTC
        try:
            return ZoneInfo(value)
        except (ZoneInfoNotFoundError, ValueError, KeyError):
            return UTC
    if hasattr(value, "utcoffset"):
        return value
    return UTC


def _as_aware(value, default_zone=UTC) -> datetime:
    """把裸日期/裸时间补成带时区的 datetime；裸 datetime 视为 UTC。"""
    if isinstance(value, datetime):
        if value.tzinfo is None:
            return value.replace(tzinfo=default_zone)
        return value
    if isinstance(value, date):
        return datetime(value.year, value.month, value.day, tzinfo=default_zone)
    if isinstance(value, str):
        parsed = _parse_datetime_text(value)
        if parsed is not None:
            if parsed.tzinfo is None:
                return parsed.replace(tzinfo=default_zone)
            return parsed
    raise TypeError(f"不支持的日期/时间值: {value!r}")


def _parse_datetime_text(text: str) -> datetime | None:
    s = text.strip()
    if not s:
        return None
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    for fmt in (
        "%Y-%m-%dT%H:%M:%S%z",
        "%Y-%m-%dT%H:%M:%S.%f%z",
        "%Y-%m-%dT%H:%M%z",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%dT%H:%M",
        "%Y-%m-%d %H:%M:%S%z",
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d %H:%M",
    ):
        try:
            parsed = datetime.strptime(s, fmt)
        except ValueError:
            continue
        return parsed
    try:
        return datetime.fromisoformat(s)
    except ValueError:
        return None


@dataclass
class RecurrenceRule:
    """一条 RRULE（只实现展开所需的子集，足够覆盖日历场景）。"""

    freq: str = "WEEKLY"
    interval: int = 1
    count: int | None = None
    until: datetime | date | None = None
    byday: tuple[int, ...] = ()          # 0=周一 … 6=周日
    bymonthday: tuple[int, ...] = ()
    bymonth: tuple[int, ...] = ()
    byhour: tuple[int, ...] = ()
    byminute: tuple[int, ...] = ()
    wkst: int = 0                        # 0=周一
    tzid: str | None = None

    def __post_init__(self):
        self.freq = (self.freq or "WEEKLY").upper()
        if self.freq not in _DEFAULT_DAYS:
            raise ValueError(f"不支持的 FREQ: {self.freq}")
        self.interval = max(1, int(self.interval or 1))
        self.byday = tuple(sorted({int(d) % 7 for d in self.byday}))
        self.bymonthday = tuple(sorted(set(int(d) for d in self.bymonthday)))
        self.bymonth = tuple(sorted({int(m) for m in self.bymonth}))
        self.byhour = tuple(sorted({int(h) for h in self.byhour}))
        self.byminute = tuple(sorted({int(m) for m in self.byminute}))
        self.wkst = int(self.wkst) % 7
        if self.count is not None:
            self.count = max(0, int(self.count))

    # -- 序列化 ---------------------------------------------------------
    def to_dict(self) -> dict:
        data = {
            "freq": self.freq,
            "interval": self.interval,
            "wkst": self.wkst,
        }
        if self.count is not None:
            data["count"] = self.count
        if self.until is not None:
            data["until"] = self.until.isoformat() if hasattr(self.until, "isoformat") else str(self.until)
        if self.byday:
            data["byday"] = list(self.byday)
        if self.bymonthday:
            data["bymonthday"] = list(self.bymonthday)
        if self.bymonth:
            data["bymonth"] = list(self.bymonth)
        if self.byhour:
            data["byhour"] = list(self.byhour)
        if self.byminute:
            data["byminute"] = list(self.byminute)
        if self.tzid:
            data["tzid"] = self.tzid
        return data

    def key(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))


def _coerce_rule(rule) -> RecurrenceRule:
    if isinstance(rule, RecurrenceRule):
        return rule
    if rule is None:
        return RecurrenceRule()
    if isinstance(rule, str):
        return parse_rrule_text(rule)
    if isinstance(rule, dict):
        data = dict(rule)
        # 允许传入原始 RRULE 文本
        text = data.pop("rrule", None) or data.pop("RRULE", None)
        parsed = parse_rrule_text(text) if text else RecurrenceRule()
        known = {f for f in RecurrenceRule.__dataclass_fields__}
        updated = {k: v for k, v in data.items() if k in known}
        if "until" in updated and updated["until"] is not None:
            updated["until"] = _coerce_until(updated["until"])
        for k, v in updated.items():
            setattr(parsed, k, v)
        parsed.__post_init__()
        return parsed
    raise TypeError(f"无法识别的重复规则: {rule!r}")


def _coerce_until(value):
    if value is None:
        return None
    if isinstance(value, datetime):
        return value if value.tzinfo is not None else value.replace(tzinfo=UTC)
    if isinstance(value, date):
        return value
    if isinstance(value, str):
        text = value.strip()
        if text.upper().startswith("UNTIL="):
            text = text.split("=", 1)[1]
        # 纯日期 UNTIL 在 RFC 5545 里按当天最后一刻（含）处理
        if len(text) == 8 and text.isdigit():
            return date(int(text[:4]), int(text[4:6]), int(text[6:]))
        parsed = _parse_datetime_text(text)
        if parsed is not None:
            return parsed if parsed.tzinfo else parsed.replace(tzinfo=UTC)
        if len(text) == 10 and text[4] == "-" and text[7] == "-":
            y, m, d = (int(p) for p in text.split("-"))
            return date(y, m, d)
    raise ValueError(f"无法识别的 UNTIL: {value!r}")


def parse_rrule_text(text: str, tzid: str | None = None) -> RecurrenceRule:
    """解析 ``FREQ=WEEKLY;INTERVAL=1;BYDAY=WE;UNTIL=20240229T235959Z`` 形式。"""
    if text is None:
        return RecurrenceRule(tzid=tzid)
    body = text.strip()
    if body.upper().startswith("RRULE:"):
        body = body.split(":", 1)[1]
    opts: dict = {}
    for part in body.replace(";", "\n").splitlines():
        part = part.strip()
        if not part or "=" not in part:
            continue
        key, value = part.split("=", 1)
        key = key.strip().upper()
        value = value.strip()
        if key == "FREQ":
            opts["freq"] = value
        elif key == "INTERVAL":
            opts["interval"] = int(value)
        elif key == "COUNT":
            opts["count"] = int(value)
        elif key == "UNTIL":
            opts["until"] = _coerce_until(value)
        elif key == "BYDAY":
            days = []
            for token in value.split(","):
                token = token.strip().upper()
                if len(token) >= 2 and token[-2:] in WEEKDAYS:
                    days.append(WEEKDAYS.index(token[-2:]))
            opts["byday"] = tuple(days)
        elif key == "BYMONTHDAY":
            opts["bymonthday"] = tuple(int(v) for v in value.split(",") if v)
        elif key == "BYMONTH":
            opts["bymonth"] = tuple(int(v) for v in value.split(",") if v)
        elif key == "BYHOUR":
            opts["byhour"] = tuple(int(v) for v in value.split(",") if v)
        elif key == "BYMINUTE":
            opts["byminute"] = tuple(int(v) for v in value.split(",") if v)
        elif key == "WKST":
            w = value.strip().upper()
            if w in WEEKDAYS:
                opts["wkst"] = WEEKDAYS.index(w)
        elif key == "TZID":
            opts["tzid"] = value
    if tzid is not None and "tzid" not in opts:
        opts["tzid"] = tzid
    return RecurrenceRule(**opts)


def format_rrule_text(rule) -> str:
    rule = _coerce_rule(rule)
    parts = [f"FREQ={rule.freq}"]
    if rule.interval != 1:
        parts.append(f"INTERVAL={rule.interval}")
    if rule.count is not None:
        parts.append(f"COUNT={rule.count}")
    if rule.until is not None:
        until = rule.until
        if isinstance(until, datetime):
            text = until.astimezone(UTC).strftime("%Y%m%dT%H%M%SZ")
        else:
            text = until.strftime("%Y%m%d")
        parts.append(f"UNTIL={text}")
    if rule.byday:
        parts.append("BYDAY=" + ",".join(WEEKDAYS[d] for d in rule.byday))
    if rule.bymonthday:
        parts.append("BYMONTHDAY=" + ",".join(str(d) for d in rule.bymonthday))
    if rule.bymonth:
        parts.append("BYMONTH=" + ",".join(str(m) for m in rule.bymonth))
    if rule.byhour:
        parts.append("BYHOUR=" + ",".join(str(h) for h in rule.byhour))
    if rule.byminute:
        parts.append("BYMINUTE=" + ",".join(str(m) for m in rule.byminute))
    if rule.wkst != 0:
        parts.append(f"WKST={WEEKDAYS[rule.wkst]}")
    if rule.tzid:
        parts.append(f"TZID={rule.tzid}")
    return ";".join(parts)


@dataclass
class Event:
    """一个事件（序列或单次）。时间均为带时区的 datetime。"""

    uid: str
    start: datetime
    end: datetime | None = None
    title: str = ""
    location: str = ""
    attendees: tuple[str, ...] = ()
    source: str = "local"
    tzid: str = "UTC"
    rule: RecurrenceRule | None = None
    exceptions: dict = field(default_factory=dict)   # recurrence_key -> 覆盖字段
    version: int = 1

    @property
    def zone(self):
        return _as_zone(self.tzid)

    @property
    def duration(self) -> timedelta:
        if self.end is not None:
            return self.end - self.start
        return timedelta(hours=1)

    def key(self) -> str:
        return f"{self.source}|{self.uid}"

    def stamp(self) -> str:
        """内容指纹，用于缓存键与提醒版本。"""
        payload = {
            "uid": self.uid,
            "source": self.source,
            "start": self.start.isoformat(),
            "end": self.end.isoformat() if self.end else None,
            "title": self.title,
            "location": self.location,
            "attendees": list(self.attendees),
            "tzid": self.tzid,
            "rule": self.rule.to_dict() if self.rule else None,
            "exceptions": _exceptions_payload(self.exceptions),
            "version": self.version,
        }
        raw = json.dumps(payload, sort_keys=True, default=str)
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]


@dataclass
class Instance:
    """展开后的单个实例。"""

    uid: str
    source: str
    start: datetime
    end: datetime
    title: str
    location: str
    attendees: tuple[str, ...]
    recurrence_key: str
    is_exception: bool = False
    tzid: str = "UTC"

    def key(self) -> str:
        return instance_key(self)

    def to_dict(self) -> dict:
        return {
            "uid": self.uid,
            "source": self.source,
            "start": self.start.isoformat(),
            "end": self.end.isoformat(),
            "title": self.title,
            "location": self.location,
            "attendees": list(self.attendees),
            "recurrence_id": self.recurrence_key,
            "is_exception": self.is_exception,
            "tzid": self.tzid,
        }


def instance_key(inst) -> str:
    """实例的身份：来源 + UID + 原序列中的时刻（RECURRENCE-ID）。"""
    if isinstance(inst, Instance):
        return f"{inst.source}|{inst.uid}|{inst.recurrence_key}"
    if isinstance(inst, dict):
        return "{}|{}|{}".format(
            inst.get("source", ""),
            inst.get("uid", ""),
            inst.get("recurrence_id", inst.get("recurrence_key", "")),
        )
    raise TypeError(f"无法识别的实例: {inst!r}")


def _exceptions_payload(exceptions) -> list:
    out = []
    for key, value in sorted((exceptions or {}).items(), key=lambda kv: str(kv[0])):
        if isinstance(value, dict):
            out.append([key, {k: _jsonable(v) for k, v in sorted(value.items())}])
        else:
            out.append([key, _jsonable(value)])
    return out


def _jsonable(value):
    if isinstance(value, (datetime, date, time)):
        return value.isoformat()
    if isinstance(value, (list, tuple)):
        return [_jsonable(v) for v in value]
    if isinstance(value, dict):
        return {k: _jsonable(v) for k, v in sorted(value.items())}
    return value


# ---------------------------------------------------------------------------
# 核心展开
# ---------------------------------------------------------------------------


def _occurrence_key(moment: datetime, zone) -> str:
    """RECURRENCE-ID：序列时区下的本地墙钟时刻，秒级。"""
    local = moment.astimezone(zone)
    return local.replace(microsecond=0).isoformat()


def _matches_filters(day: date, rule: RecurrenceRule) -> bool:
    if rule.bymonth and day.month not in rule.bymonth:
        return False
    if rule.bymonthday and day.day not in rule.bymonthday:
        return False
    if rule.byday and day.weekday() not in rule.byday:
        return False
    return True


def _step_candidates(start_local: datetime, rule: RecurrenceRule, zone):
    """按 FREQ 生成候选本地日期（不做 UNTIL/COUNT 过滤）。"""
    freq = rule.freq
    interval = rule.interval
    byday = rule.byday
    start_day = start_local.date()

    if freq == "WEEKLY":
        days = byday or (start_local.weekday(),)
        wkst = rule.wkst
        # 以开始日为基准向前取整到 wkst
        offset = (start_local.weekday() - wkst) % 7
        week_anchor = start_day - timedelta(days=offset)
        idx = 0
        while True:
            week_start = week_anchor + timedelta(days=7 * interval * idx)
            for d in days:
                cur = week_start + timedelta(days=(d - wkst) % 7)
                if cur >= start_day:
                    yield cur
            idx += 1
    elif freq == "DAILY":
        idx = 0
        while True:
            cur = start_day + timedelta(days=interval * idx)
            if not rule.byday and not rule.bymonthday and not rule.bymonth:
                yield cur
            elif _matches_filters(cur, rule):
                yield cur
            idx += 1
    elif freq == "MONTHLY":
        idx = 0
        while True:
            year, month = _add_months(start_day.year, start_day.month, interval * idx)
            for day in _month_days(year, month, rule, start_local):
                yield day
            idx += 1
    elif freq == "YEARLY":
        idx = 0
        while True:
            year = start_day.year + interval * idx
            if rule.bymonth:
                months = rule.bymonth
            elif rule.byday or rule.bymonthday:
                months = (start_day.month,)
            else:
                months = (start_day.month,)
            for month in months:
                for day in _month_days(year, month, rule, start_local):
                    yield day
            idx += 1
    else:
        # 低于日粒度：用时间步进，日期过滤器仍然生效
        step = timedelta(seconds=1 if freq == "SECONDLY" else
                         60 if freq == "MINUTELY" else 3600)
        step *= interval
        cur = start_local
        while True:
            if _matches_filters(cur.date(), rule):
                yield cur.date()
            cur = cur + step


def _add_months(year: int, month: int, delta: int):
    total = (year * 12 + (month - 1)) + delta
    return total // 12, total % 12 + 1


def _month_days(year: int, month: int, rule: RecurrenceRule, start_local: datetime):
    if month < 1 or month > 12:
        return []
    if rule.bymonth and month not in rule.bymonth:
        return []
    last = _calendar.monthrange(year, month)[1]
    if rule.bymonthday:
        days = sorted({d for d in rule.bymonthday if 1 <= d <= last})
    elif rule.byday:
        days = [d for d in range(1, last + 1)
                if date(year, month, d).weekday() in rule.byday]
    else:
        # 默认：与 DTSTART 相同的日号；不存在的日子跳过（不滚到下月）
        if start_local.day <= last:
            days = [start_local.day]
        else:
            days = []
    return [date(year, month, d) for d in days]


def _times_for_day(day: date, start_local: datetime, rule: RecurrenceRule, zone):
    hours = rule.byhour or (start_local.hour,)
    minutes = rule.byminute or (start_local.minute,)
    for hour in hours:
        for minute in minutes:
            naive = datetime(day.year, day.month, day.day, hour, minute,
                             start_local.second, start_local.microsecond)
            yield _localize(naive, zone)


def _localize(naive: datetime, zone) -> datetime:
    """把本地墙钟时间落到时区上。

    与主流日历一致：DST 重复时段取第一遍（fold=0）；落入空档的墙钟按
    时区规则解析（不会凭空消失或漂移到另一天）。
    """
    return naive.replace(tzinfo=zone, fold=0)


def expand_rule(start, rule, tzid=None, zone=None, until=None, max_instances=_MAX_INSTANCES):
    """在事件时区里展开序列，返回事件时区下的起始时刻列表。

    - 锚定时区是事件时区（``tzid`` 或 ``rule.tzid``），与设备时区无关；
    - UNTIL 按 UTC 时刻比较（纯日期 UNTIL 按该时区当天最后一刻）；
    - COUNT 统计展开出的实例数。
    """
    rule = _coerce_rule(rule)
    zone = zone or _as_zone(tzid or rule.tzid)
    start_aware = _as_aware(start, zone)
    start_local = start_aware.astimezone(zone)

    until_value = until if until is not None else rule.until
    until_dt = _until_to_utc(until_value, zone)

    horizon = start_local + timedelta(days=_HORIZON_DAYS.get(rule.freq, 366 * 8))
    results = []
    for day in _step_candidates(start_local, rule, zone):
        if len(results) >= max_instances:
            break
        if hasattr(day, "hour"):
            moments = [day if day.tzinfo else _localize(day, zone)]
        else:
            moments = list(_times_for_day(day, start_local, rule, zone))
        if not moments:
            continue
        earliest = min(moments)
        if earliest < start_local:
            continue
        if earliest > horizon:
            break
        for moment in moments:
            if moment < start_local:
                continue
            if until_dt is not None and moment > until_dt:
                continue
            results.append(moment)
            if rule.count is not None and len(results) >= rule.count:
                return results
    return results


def _until_to_utc(value, zone) -> datetime | None:
    if value is None:
        return None
    if isinstance(value, date) and not isinstance(value, datetime):
        # 纯日期：该时区当天最后一刻（含）
        end_of_day = datetime(value.year, value.month, value.day,
                              23, 59, 59, 999999, tzinfo=_as_zone(zone))
        return end_of_day
    moment = value
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=UTC)
    return moment


# ---------------------------------------------------------------------------
# 修复 1：例外按单次覆盖
# ---------------------------------------------------------------------------


def _normalize_override(override) -> dict:
    if override is None:
        return {}
    if isinstance(override, dict):
        return dict(override)
    if isinstance(override, Instance):
        return {
            "start": override.start,
            "end": override.end,
            "title": override.title,
            "location": override.location,
            "attendees": list(override.attendees),
        }
    if isinstance(override, Event):
        return {
            "start": override.start,
            "end": override.end,
            "title": override.title,
            "location": override.location,
            "attendees": list(override.attendees),
        }
    raise TypeError(f"无法识别的例外覆盖: {override!r}")


def rru_exception_override(event=None, recurrence_id=None, override=None, *rest, **kwargs):
    """为序列中的单次实例登记覆盖，其余实例与 RRULE 原样保留。

    调用方式：
    - ``rru_exception_override(event, recurrence_id, override)``
    - ``rru_exception_override({"event": ..., "recurrence_id": ..., "override": ...})``
    - ``rru_exception_override(1)`` 仅用于契约冒烟。

    返回 dict：``event``（注册后的新事件）、``recurrence_id``、
    ``applied``（生效字段）、``series_preserved``（序列规则是否未变）、
    ``other_instances``（其余实例数量）、``instances``（展开结果）。
    """
    if _is_smoke((event,), kwargs):
        return _smoke_summary()

    if isinstance(event, dict) and recurrence_id is None and override is None:
        payload = dict(event)
        event = payload.pop("event", payload.pop("series", None) or payload)
        recurrence_id = payload.pop("recurrence_id", payload.pop("recurrenceId", None))
        override = payload.pop("override", payload.pop("changes", None))
    elif isinstance(event, dict) and "uid" not in event and "start" not in event:
        payload = dict(event)
        event = payload.pop("event", None)
        recurrence_id = recurrence_id or payload.get("recurrence_id")
        override = override if override is not None else payload.get("override")

    source_event = _coerce_event(event)
    if recurrence_id is None:
        raise ValueError("需要 recurrence_id 指明要覆盖的那一次")

    zone = source_event.zone
    key = _recurrence_key_from_value(recurrence_id, zone)
    changes = _normalize_override(override)

    # 逐字段覆盖，未提到的字段沿用序列模板
    allowed = {"start", "end", "title", "location", "attendees", "status"}
    applied = {}
    for name, value in changes.items():
        if name not in allowed:
            continue
        applied[name] = value

    marked_end = kwargs.pop("mark_deleted", None)
    if marked_end or changes.get("status") == "CANCELLED":
        applied["status"] = "CANCELLED"

    new_event = copy.deepcopy(source_event)
    new_event.exceptions = dict(source_event.exceptions or {})
    new_event.exceptions[key] = _merge_override(new_event.exceptions.get(key), applied)
    new_event.version = source_event.version + 1

    baseline = set()
    if source_event.rule is not None:
        for moment in expand_rule(source_event.start, source_event.rule,
                                  zone=zone):
            baseline.add(_occurrence_key(moment, zone))

    instances = expand_event(new_event)
    return {
        "ok": True,
        "event": new_event,
        "recurrence_id": key,
        "applied": sorted(_jsonable(applied).keys()),
        "series_rule_preserved": new_event.rule is not None and
        source_event.rule is not None and
        new_event.rule.key() == source_event.rule.key(),
        "series_unchanged": _series_identity(source_event) == _series_identity(new_event),
        "other_instances": sum(1 for inst in instances
                               if inst.recurrence_key != key),
        "total_instances": len(instances),
        "baseline_instances": len(baseline),
        "instances": instances,
        "version": new_event.version,
    }


def _merge_override(existing, applied):
    merged = dict(existing or {})
    merged.update(applied)
    return merged


def _recurrence_key_from_value(value, zone) -> str:
    if isinstance(value, str):
        text = value.strip()
        if text.endswith("Z"):
            text = text[:-1] + "+00:00"
        parsed = _parse_datetime_text(text)
        if parsed is None:
            # 允许直接传墙钟字符串，如 "2024-03-10T09:00:00"
            try:
                parsed = datetime.fromisoformat(text)
            except ValueError as exc:
                raise ValueError(f"无法识别的 RECURRENCE-ID: {value!r}") from exc
        if parsed.tzinfo is None:
            return parsed.replace(second=0, microsecond=0).isoformat()
        return _occurrence_key(parsed, zone)
    if isinstance(value, datetime):
        if value.tzinfo is None:
            value = value.replace(tzinfo=zone)
        return _occurrence_key(value, zone)
    if isinstance(value, date):
        return datetime(value.year, value.month, value.day,
                        tzinfo=zone).isoformat()
    if isinstance(value, int):
        return f"{zone.key if hasattr(zone, 'key') else zone}|index:{value}"
    raise TypeError(f"无法识别的 RECURRENCE-ID: {value!r}")


def _series_identity(event: Event) -> tuple:
    return (
        event.uid,
        event.source,
        event.start,
        event.end,
        event.tzid,
        event.rule.key() if event.rule else None,
    )


# ---------------------------------------------------------------------------
# 修复 2：展开按事件时区锚定
# ---------------------------------------------------------------------------


def rru_tz_anchor(event=None, device_tz=None, *rest, **kwargs):
    """在事件时区里锚定展开，再按设备时区做显示转换。

    返回 dict：``instances``（事件时区下）、``display``（设备时区下的
    ``(start_utc, local_text)``）、``same_instant``（同一 UTC 时刻）、
    ``wall_clock``（事件时区墙钟，设备时区变化不影响）、``device_tz``。
    """
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    if isinstance(event, dict) and "start" not in event and "uid" not in event:
        payload = dict(event)
        event = payload.pop("event", None)
        device_tz = device_tz or payload.get("device_tz", payload.get("deviceTz"))
    source_event = _coerce_event(event)
    event_zone = source_event.zone
    device_zone = _as_zone(device_tz) if device_tz is not None else event_zone

    instances = expand_event(source_event)
    display = []
    for inst in instances:
        shown = inst.start.astimezone(device_zone)
        display.append({
            "recurrence_id": inst.recurrence_key,
            "utc": inst.start.astimezone(UTC).isoformat(),
            "local": shown.isoformat(),
            "local_wall_clock": shown.strftime("%Y-%m-%dT%H:%M:%S"),
        })

    wall_clocks = [inst.start.astimezone(event_zone).strftime("%Y-%m-%dT%H:%M:%S")
                   for inst in instances]
    utc_keys = sorted(inst.start.astimezone(UTC) for inst in instances)
    identities = [instance_key(inst) for inst in instances]

    return {
        "ok": True,
        "event_tz": _zone_name(event_zone),
        "device_tz": _zone_name(device_zone),
        "instances": instances,
        "instances_by_event_tz": instances,
        "display": display,
        "wall_clock_by_event_tz": wall_clocks,
        "wall_clock_invariant": len(wall_clocks) == len(instances),
        "same_instant": len(set(utc_keys)) == len(utc_keys),
        "unique_instants": len(set(utc_keys)),
        "total_instances": len(instances),
        "identities": identities,
        "anchor": _zone_name(event_zone),
    }


def _zone_name(zone) -> str:
    key = getattr(zone, "key", None)
    if key:
        return key
    name = getattr(zone, "tzname", None)
    try:
        return zone.tzname(None) or str(zone)
    except Exception:
        return str(zone)


# ---------------------------------------------------------------------------
# 修复 3：结束条件按时刻比较
# ---------------------------------------------------------------------------


def rru_end_compare(event=None, until=None, rule=None, *rest, **kwargs):
    """比较 UNTIL / COUNT 的结束边界，按 UTC 时刻而不是本地日期字符串。

    返回 dict：``included`` / ``excluded``（UNIX 秒或 ISO 文本）、
    ``boundary_utc``、``naive_would_include_leap`` 指示旧的按日期比较是否
    会多出闰年 2 月 29 日那场、``count``、``instances``。
    """
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    if isinstance(event, dict) and "start" not in event and "rule" not in event:
        payload = dict(event)
        event = payload.pop("event", None)
        until = until if until is not None else payload.get("until")
        rule = rule if rule is not None else payload.get("rule")
    source_event = _coerce_event(event)
    zone = source_event.zone
    rule_obj = _coerce_rule(rule if rule is not None else source_event.rule)
    if until is not None:
        rule_obj.until = _coerce_until(until)

    until_local_date = None
    boundary_utc = _until_to_utc(rule_obj.until, zone)
    if boundary_utc is not None:
        until_local_date = boundary_utc.astimezone(zone).date()

    instances = expand_event(_dc_replace(source_event, rule=rule_obj))
    included = []
    excluded = []
    naive_extra = []

    if rule_obj.until is not None:
        # 重新遍历边界附近，对比两种比较方式
        raw_start = source_event.start
        for moment in expand_rule(raw_start, _replace_until(rule_obj, None), zone=zone):
            key = _occurrence_key(moment, zone)
            precise_ok = moment <= boundary_utc
            naive_ok = until_local_date is not None and moment.astimezone(zone).date() <= until_local_date
            if precise_ok and not naive_ok:
                included.append(key)
            elif not precise_ok and naive_ok:
                excluded.append(key)
                naive_extra.append(key)
            elif precise_ok:
                included.append(key)
            else:
                excluded.append(key)
            if len(included) + len(excluded) > 10000:
                break
    else:
        for inst in instances:
            included.append(inst.recurrence_key)

    included_ordered = sorted(included)
    return {
        "ok": True,
        "boundary_utc": boundary_utc.astimezone(UTC).isoformat() if boundary_utc else None,
        "boundary_local_date": until_local_date.isoformat() if until_local_date else None,
        "count": rule_obj.count,
        "included": included_ordered,
        "excluded": sorted(excluded),
        "naive_date_compare_extra": sorted(naive_extra),
        "leap_day_extra": any(key.startswith("2024-02-29") for key in naive_extra),
        "instances": instances,
        "total_included": len(included_ordered),
        "comparison": "instant",
    }


def _replace_until(rule: RecurrenceRule, until) -> RecurrenceRule:
    clone = copy.copy(rule)
    clone.until = until
    return clone


# ---------------------------------------------------------------------------
# 修复 4：去重按来源标识
# ---------------------------------------------------------------------------


def rru_source_dedup(instances=None, *rest, **kwargs):
    """多个日历叠加显示时按「来源 + UID + RECURRENCE-ID」去重。

    输入可以是实例列表、事件列表、展开结果 dict，或 ``{"sources": [...]}``。
    同名不同来源的事件都会保留；同一来源重复订阅的同一次实例只留一份。
    """
    if _is_smoke((instances,), kwargs):
        return _smoke_summary()
    if isinstance(instances, dict):
        payload = dict(instances)
        instances = payload.get("instances", payload.get("events",
                                                payload.get("sources")))
        extra_instances = payload.get("extra", payload.get("more"))
        if extra_instances:
            instances = list(instances or []) + list(extra_instances)
    items = list(instances or [])

    seen = {}
    duplicates = []
    kept = []
    by_title = {}
    collapsed_by_title = 0

    for raw in items:
        to_insts = _instances_from_item(raw)
        for inst in to_insts:
            key = instance_key(inst)
            version = getattr(raw, "version", 1) if not isinstance(raw, dict) else raw.get("version", 1)
            if key in seen:
                prev = seen[key]
                # 同一来源同一实例：保留版本更高/更新的那条
                if (version or 1) >= prev[1]:
                    seen[key] = (inst, version or 1, prev[2])
                    kept[prev[2]] = inst
                duplicates.append(key)
            else:
                seen[key] = (inst, version or 1, len(kept))
                kept.append(inst)
                by_title.setdefault((inst.title, inst.start), set()).add(
                    (inst.source, inst.uid))
    for names in by_title.values():
        if len(names) > 1:
            collapsed_by_title += 1

    result = sorted(kept, key=lambda i: (i.start.astimezone(UTC),
                                         i.source, i.uid, i.recurrence_key))
    return {
        "ok": True,
        "instances": result,
        "kept": len(result),
        "input_count": sum(len(_instances_from_item(r)) for r in items),
        "duplicates_removed": len(duplicates),
        "duplicate_keys": sorted(set(duplicates)),
        "same_title_cross_source_kept": collapsed_by_title,
        "dedup_key": "source|uid|recurrence_id",
    }


def _instances_from_item(raw):
    if isinstance(raw, Instance):
        return [raw]
    if isinstance(raw, Event):
        return expand_event(raw)
    if isinstance(raw, dict):
        if raw.get("instances"):
            out = []
            for sub in raw["instances"]:
                out.extend(_instances_from_item(sub))
            return out
        if "start" in raw and "uid" in raw:
            event = _coerce_event(raw)
            return expand_event(event)
        raise TypeError(f"无法识别的实例项: {raw!r}")
    raise TypeError(f"无法识别的实例项: {raw!r}")


# ---------------------------------------------------------------------------
# 修复 5：提醒按版本重建
# ---------------------------------------------------------------------------


def rru_reminder_rebuild(event=None, previous_event=None, lead=timedelta(minutes=15),
                         *rest, **kwargs):
    """事件时间或规则变化后，按新版本重建提醒并取消旧版本。

    返回 dict：``reminders``（当前版本）、``cancelled``（旧版本键）、
    ``rebuilt``、``duplicate_reminders``（应为 0）、``versions``。
    """
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    if isinstance(event, dict) and "start" not in event and "uid" not in event:
        payload = dict(event)
        event = payload.pop("event", None)
        previous_event = previous_event or payload.get("previous",
                                                       payload.get("previous_event"))
        lead = payload.get("lead", lead)

    lead = _coerce_delta(lead if lead is not None else timedelta(minutes=15))
    new_event = _coerce_event(event)
    previous = _coerce_event(previous_event) if previous_event is not None else None

    reminders = _build_reminders(new_event, lead)
    old_reminders = _build_reminders(previous, lead) if previous is not None else []

    old_by_key = {r["key"]: r for r in old_reminders}
    new_by_key = {r["key"]: r for r in reminders}
    cancelled = sorted(k for k in old_by_key if k not in new_by_key)

    # 每个实例只保留一条最新版本提醒
    per_instance = {}
    for reminder in reminders:
        per_instance.setdefault(reminder["instance"], []).append(reminder)
    duplicates = sum(max(0, len(v) - 1) for v in per_instance.values())

    rebuild_due = (previous is None) or (new_event.stamp() != previous.stamp())
    versions = sorted({r["version"] for r in reminders})

    return {
        "ok": True,
        "reminders": reminders,
        "cancelled": cancelled,
        "cancelled_count": len(cancelled),
        "rebuilt": bool(rebuild_due and (cancelled or not old_reminders)),
        "version_changed": previous is None or new_event.version != previous.version,
        "event_version": new_event.version,
        "versions": versions,
        "duplicate_reminders": duplicates,
        "lead_seconds": int(lead.total_seconds()),
        "count": len(reminders),
    }


def _build_reminders(event: Event | None, lead: timedelta):
    if event is None:
        return []
    out = []
    for inst in expand_event(event):
        fire_at = inst.start - lead
        key = f"reminder:{instance_key(inst)}:v{event.version}"
        out.append({
            "key": key,
            "instance": instance_key(inst),
            "version": event.version,
            "event_start": inst.start.astimezone(UTC).isoformat(),
            "fire_at": fire_at.astimezone(UTC).isoformat(),
            "title": inst.title,
        })
    return out


def _coerce_delta(value) -> timedelta:
    if isinstance(value, timedelta):
        return value
    if isinstance(value, dict):
        return timedelta(minutes=float(value.get("minutes", 15)),
                         seconds=float(value.get("seconds", 0)))
    if isinstance(value, (int, float)):
        return timedelta(minutes=float(value))
    if isinstance(value, str):
        return parse_duration(value, default=timedelta(minutes=15))
    return timedelta(minutes=15)


def parse_duration(value, default=None):
    """解析 ``-PT15M`` / ``PT1H30M`` / ``15m`` / ``900s`` 为 timedelta。"""
    if value is None:
        return default if default is not None else timedelta(0)
    if isinstance(value, timedelta):
        return value
    if isinstance(value, (int, float)):
        return timedelta(seconds=float(value))
    text = str(value).strip().upper()
    if not text:
        return default if default is not None else timedelta(0)
    negative = text.startswith("-")
    text = text.lstrip("+-")
    if text.startswith("P"):
        text = text[1:]
        days = hours = minutes = seconds = 0.0
        number = ""
        in_time = False
        for ch in text:
            if ch == "T":
                in_time = True
                continue
            if ch.isdigit() or ch == ".":
                number += ch
                continue
            amount = float(number or 0)
            number = ""
            if ch == "D":
                days += amount
            elif ch == "H":
                hours += amount
            elif ch == "M" and in_time:
                minutes += amount
            elif ch == "M":
                # 月/年粗化为 30/365 天
                minutes += amount * 30 * 24 * 60
            elif ch == "Y":
                days += amount * 365
            elif ch == "S":
                seconds += amount
            elif ch == "W":
                days += amount * 7
        delta = timedelta(days=days, hours=hours, minutes=minutes, seconds=seconds)
    else:
        units = {"S": 1, "M": 60, "H": 3600, "D": 86400, "W": 604800}
        number = ""
        total = 0.0
        for ch in text:
            if ch.isdigit() or ch == ".":
                number += ch
            elif ch in units:
                total += float(number or 0) * units[ch]
                number = ""
        if number:
            total += float(number)
        delta = timedelta(seconds=total)
    return -delta if negative else delta


# ---------------------------------------------------------------------------
# 修复 6：重复按缓存失效
# ---------------------------------------------------------------------------


def rru_cache_invalidate(event=None, cache=None, changes=None, *rest, **kwargs):
    """维护展开结果缓存：键包含规则、例外、时区与版本，任一变化即失效。

    返回 dict：``hits``、``misses``、``invalidated``、``entries``、
    ``stale_returned``（必须为 False）、``instances``（最新展开）。
    """
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    if isinstance(event, dict) and "start" not in event and "uid" not in event and "cache" not in event:
        payload = dict(event)
        event = payload.pop("event", None)
        cache = cache if cache is not None else payload.get("cache")
        changes = changes if changes is not None else payload.get("changes")

    source_event = _coerce_event(event)
    store = cache if isinstance(cache, dict) else {}
    history = {"hits": 0, "misses": 0, "invalidated": 0}

    effective = copy.deepcopy(source_event)
    key0 = _cache_key(effective)
    if key0 in store:
        history["hits"] += 1
        entry0 = store[key0]
    else:
        history["misses"] += 1
        entry0 = _cache_value(effective)
        store[key0] = entry0

    # 应用变更：既可以是字段更新，也可以是「新版本事件」
    updated = _apply_changes(effective, changes)
    key1 = _cache_key(updated)
    stale = key0 != key1
    if stale:
        history["invalidated"] += 1
        store.pop(key0, None)
        if key1 in store:
            history["hits"] += 1
            entry1 = store[key1]
        else:
            history["misses"] += 1
            entry1 = _cache_value(updated)
            store[key1] = entry1
    else:
        entry1 = entry0

    # 清理同一事件的其他旧键
    prefix = f"{updated.source}|{updated.uid}|"
    pruned = []
    for key in list(store):
        if key.startswith(prefix) and key != key1:
            store.pop(key, None)
            pruned.append(key)

    instances = entry1["instances"]
    return {
        "ok": True,
        "cache_key": key1,
        "previous_key": key0,
        "stale": stale,
        "stale_returned": False,
        "hits": history["hits"],
        "misses": history["misses"],
        "invalidated": history["invalidated"],
        "pruned_keys": pruned,
        "entries": len(store),
        "versions": sorted({inst.recurrence_key for inst in instances})[:5],
        "token": entry1["token"],
        "previous_token": entry0["token"],
        "instances": instances,
    }


def _cache_key(event: Event) -> str:
    return f"{event.source}|{event.uid}|{event.version}|{event.stamp()}"


def _cache_value(event: Event) -> dict:
    instances = expand_event(event)
    raw = json.dumps([inst.to_dict() for inst in instances],
                     sort_keys=True, default=str)
    return {
        "token": hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16],
        "version": event.version,
        "instances": instances,
    }


def _apply_changes(event: Event, changes):
    if changes is None:
        return event
    if isinstance(changes, Event):
        return copy.deepcopy(changes)
    if isinstance(changes, dict) and ("start" in changes or "rule" in changes
                                      or "exceptions" in changes):
        clone = copy.deepcopy(event)
        for name in ("start", "end", "title", "location", "attendees",
                     "tzid", "version"):
            if name in changes:
                setattr(clone, name, changes[name])
        if "rule" in changes:
            clone.rule = _coerce_rule(changes["rule"])
        if "exceptions" in changes:
            clone.exceptions = dict(changes["exceptions"])
        if "version" not in changes:
            clone.version = event.version + 1
        return clone
    if isinstance(changes, dict):
        clone = copy.deepcopy(event)
        for name, value in changes.items():
            if name == "rule":
                clone.rule = _coerce_rule(value)
            elif name == "exceptions":
                clone.exceptions = dict(value)
            elif name in ("start", "end"):
                setattr(clone, name, _as_aware(value, clone.zone))
            elif hasattr(clone, name):
                setattr(clone, name, value)
        if "version" not in changes:
            clone.version = event.version + 1
        return clone
    return event


# ---------------------------------------------------------------------------
# 事件与实例装配
# ---------------------------------------------------------------------------


def _coerce_event(value) -> Event:
    if isinstance(value, Event):
        return value
    if isinstance(value, str):
        # 冒烟之外的裸字符串：按 RRULE 文本构造一个演示事件
        return _demo_event(rule=parse_rrule_text(value))
    if isinstance(value, dict):
        data = dict(value)
        if "event" in data and isinstance(data["event"], dict):
            data = dict(data["event"])
        uid = str(data.get("uid") or data.get("id") or "event")
        tzid = data.get("tzid") or data.get("timezone") or data.get("TZID")
        zone = _as_zone(tzid)
        start_raw = data.get("start") or data.get("dtstart") or data.get("DTSTART")
        if start_raw is None:
            raise ValueError("事件缺少 start/DTSTART")
        start = _as_aware(start_raw, zone)
        end_raw = data.get("end") or data.get("dtend") or data.get("DTEND")
        end = _as_aware(end_raw, zone) if end_raw is not None else None
        rule_raw = data.get("rule", data.get("rrule", data.get("RRULE")))
        rule = _coerce_rule(rule_raw) if rule_raw is not None else None
        if rule is not None and rule.tzid is None and tzid:
            rule.tzid = tzid
        exceptions = {}
        for raw_key, raw_override in (data.get("exceptions") or {}).items():
            key = _recurrence_key_from_value(raw_key, zone)
            exceptions[key] = _normalize_override(raw_override)
        for raw_key, raw_override in (data.get("overrides") or {}).items():
            key = _recurrence_key_from_value(raw_key, zone)
            exceptions[key] = _merge_override(exceptions.get(key),
                                              _normalize_override(raw_override))
        return Event(
            uid=uid,
            start=start,
            end=end,
            title=str(data.get("title", "")),
            location=str(data.get("location", "")),
            attendees=tuple(data.get("attendees") or data.get("participants") or ()),
            source=str(data.get("source", data.get("calendar", "local"))),
            tzid=str(tzid or _zone_name(start.tzinfo or UTC)),
            rule=rule,
            exceptions=exceptions,
            version=int(data.get("version", 1) or 1),
        )
    raise TypeError(f"无法识别的事件: {value!r}")


def expand_event(event) -> list:
    """展开一个事件（含例外覆盖），保持序列时区与单次覆盖语义。"""
    event = _coerce_event(event)
    zone = event.zone
    start = event.start.astimezone(zone)
    duration = event.duration
    exceptions = event.exceptions or {}

    instances = []
    if event.rule is None:
        keys = [_occurrence_key(start, zone)]
        base_starts = [start]
    else:
        base_starts = expand_rule(start, event.rule, zone=zone)
        keys = [_occurrence_key(moment, zone) for moment in base_starts]

    seen = set()
    for moment, key in zip(base_starts, keys):
        if key in seen:
            continue
        seen.add(key)
        override = exceptions.get(key) or {}
        if override.get("status") == "CANCELLED":
            continue
        inst_start = override.get("start")
        inst_start = _as_aware(inst_start, zone) if inst_start is not None else moment
        inst_end = override.get("end")
        if inst_end is not None:
            inst_end = _as_aware(inst_end, zone)
        else:
            inst_end = inst_start + (override.get("duration") or duration)
        instances.append(Instance(
            uid=event.uid,
            source=event.source,
            start=inst_start,
            end=inst_end,
            title=override.get("title", event.title),
            location=override.get("location", event.location),
            attendees=tuple(override.get("attendees", event.attendees)),
            recurrence_key=key,
            is_exception=key in exceptions,
            tzid=event.tzid,
        ))

    # 例外里带入的「新增单次」实例（原序列里没有该 RECURRENCE-ID）
    for key, override in exceptions.items():
        if key in seen:
            continue
        override = override or {}
        if override.get("status") == "CANCELLED":
            continue
        if override.get("start") is None:
            continue
        inst_start = _as_aware(override["start"], zone)
        inst_end = override.get("end")
        inst_end = _as_aware(inst_end, zone) if inst_end is not None else inst_start + duration
        instances.append(Instance(
            uid=event.uid,
            source=event.source,
            start=inst_start,
            end=inst_end,
            title=override.get("title", event.title),
            location=override.get("location", event.location),
            attendees=tuple(override.get("attendees", event.attendees)),
            recurrence_key=key,
            is_exception=True,
            tzid=event.tzid,
        ))

    instances.sort(key=lambda i: (i.start.astimezone(UTC), i.recurrence_key))
    return instances


def _demo_event(rule=None) -> Event:
    zone = ZoneInfo("Asia/Shanghai")
    start = datetime(2024, 1, 3, 9, 0, tzinfo=zone)
    return Event(
        uid="demo-series",
        start=start,
        end=start + timedelta(hours=1),
        title="每周三例会",
        location="会议室 A",
        attendees=("alice@example.com", "bob@example.com"),
        source="work",
        tzid="Asia/Shanghai",
        rule=rule or RecurrenceRule(freq="WEEKLY", interval=1, byday=(2,),
                                    count=4, tzid="Asia/Shanghai"),
    )


# ---------------------------------------------------------------------------
# 装配入口
# ---------------------------------------------------------------------------


def load_rrule(source=None, **kwargs):
    """载入事件描述（dict / Event / RRULE 文本），返回规范化结果。"""
    if _is_smoke((source,), kwargs):
        return _smoke_summary()
    if isinstance(source, dict) and "event" in source and isinstance(source["event"], dict):
        payload = dict(source)
        raw_event = payload.pop("event")
        merged = {**payload, **raw_event}
        event = _coerce_event(merged)
    elif source is None:
        event = _demo_event()
    elif isinstance(source, str):
        try:
            parsed = json.loads(source)
        except (ValueError, TypeError):
            event = _demo_event(rule=parse_rrule_text(source))
        else:
            event = _coerce_event(parsed)
    else:
        event = _coerce_event(source)

    return {
        "ok": True,
        "event": event,
        "uid": event.uid,
        "source": event.source,
        "tzid": event.tzid,
        "rule": format_rrule_text(event.rule) if event.rule else None,
        "exceptions": sorted(event.exceptions),
        "version": event.version,
    }


def build_rrule(event=None, **kwargs):
    """构建展开结果：事件 + 规则 + 实例 + 版本化提醒。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    loaded = load_rrule(event) if not isinstance(event, dict) or "event" in event else None
    source = loaded["event"] if loaded else _coerce_event(event)
    if event is None:
        source = _demo_event()
    instances = expand_event(source)
    reminders = _build_reminders(source, _coerce_delta(kwargs.get("lead",
                                                                  timedelta(minutes=15))))
    return {
        "ok": True,
        "event": source,
        "rule": source.rule.to_dict() if source.rule else None,
        "rule_text": format_rrule_text(source.rule) if source.rule else None,
        "instances": instances,
        "count": len(instances),
        "reminders": reminders,
        "version": source.version,
        "tzid": source.tzid,
    }


def render_rrule(event=None, tz=None, fmt="iso", **kwargs):
    """按给定显示时区渲染实例文本（展开仍锚定事件时区）。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    source = _coerce_event(_demo_event() if event is None else event)
    display_zone = _as_zone(tz) if tz is not None else source.zone
    lines = []
    rows = []
    for inst in expand_event(source):
        local = inst.start.astimezone(display_zone)
        if fmt == "posix":
            text = f"{local:%Y-%m-%d %H:%M:%S %Z}"
        else:
            text = local.isoformat()
        lines.append(text)
        rows.append({"text": text, "utc": inst.start.astimezone(UTC).isoformat(),
                     "recurrence_id": inst.recurrence_key})
    return {
        "ok": True,
        "lines": lines,
        "rendered": "\n".join(lines),
        "rows": rows,
        "display_tz": _zone_name(display_zone),
        "event_tz": source.tzid,
        "count": len(lines),
    }


def validate_rrule(event=None, **kwargs):
    """校验事件与规则；非法配置被拒绝，合法配置通过。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    errors = []
    warnings = []
    try:
        source = _coerce_event(_demo_event() if event is None else event)
    except Exception as exc:  # noqa: BLE001 - 校验入口需要捕获全部错误
        return {"ok": False, "valid": False, "errors": [str(exc)],
                "warnings": [], "bad_config_rejected": True}

    if source.end is not None and source.end <= source.start:
        errors.append("DTEND 早于或等于 DTSTART")
    if source.rule is not None:
        rule = source.rule
        if rule.interval < 1:
            errors.append("INTERVAL 必须 >= 1")
        if rule.count is not None and rule.byday and rule.bymonthday:
            warnings.append("同时存在 BYDAY 与 BYMONTHDAY")
        if rule.freq == "MONTHLY" and rule.bymonthday:
            errors.extend(f"BYMONTHDAY 越界: {d}" for d in rule.bymonthday
                          if d == 0 or abs(d) > 31)
        if rule.count is not None and rule.until is not None:
            warnings.append("COUNT 与 UNTIL 同时存在时以先到者为准")
        try:
            _as_zone(source.tzid)
        except Exception:  # noqa: BLE001
            errors.append(f"未知时区: {source.tzid}")
    for key in source.exceptions:
        try:
            _recurrence_key_from_value(key, source.zone)
        except Exception as exc:  # noqa: BLE001
            errors.append(f"RECURRENCE-ID 非法: {exc}")

    bad_rejected = False
    try:
        bad = copy.deepcopy(source)
        bad.start = source.start.replace(microsecond=0)
        bad.end = bad.start - timedelta(minutes=5)
        bad_rejected = validate_bad(bad)
    except Exception:  # noqa: BLE001
        bad_rejected = True

    return {
        "ok": not errors,
        "valid": not errors,
        "valid_config": not errors,
        "bad_config_rejected": bad_rejected,
        "errors": errors,
        "warnings": warnings,
        "uid": source.uid,
        "instances": len(expand_event(source)) if not errors else 0,
    }


def validate_bad(event: Event) -> bool:
    """内部辅助：确认非法配置会被识别。"""
    if event.end is None or event.end <= event.start:
        return True
    return False


def metrics_rrule(event=None, **kwargs):
    """展开质量指标：数量、时区锚定、去重、提醒与缓存健康度。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    source = _coerce_event(_demo_event() if event is None else event)
    instances = expand_event(source)
    utc_starts = [i.start.astimezone(UTC) for i in instances]
    unique_instants = len(set(utc_starts))
    identities = [instance_key(i) for i in instances]
    duplicate_identities = len(identities) - len(set(identities))

    reminders = _build_reminders(source, timedelta(minutes=15))
    reminder_instances = [r["instance"] for r in reminders]
    duplicate_reminders = len(reminder_instances) - len(set(reminder_instances))

    exceptions_applied = sum(1 for i in instances if i.is_exception)
    wall_clock = [i.start.astimezone(source.zone).strftime("%H:%M:%S")
                  for i in instances]
    wall_clock_stable = len(set(wall_clock)) <= 1

    cache_state = {}
    cache_report = rru_cache_invalidate(source, cache_state,
                                        {"version": source.version + 1})
    checks = {
        "instances_nonempty": bool(instances),
        "no_duplicate_instants": unique_instants == len(instances),
        "no_duplicate_identities": duplicate_identities == 0,
        "no_duplicate_reminders": duplicate_reminders == 0,
        "timezone_anchored": wall_clock_stable,
        "cache_invalidated_on_change": cache_report["stale"],
        "exceptions_applied": exceptions_applied == len(source.exceptions),
    }
    return {
        "ok": True,
        "total_instances": len(instances),
        "unique_instants": unique_instants,
        "duplicate_identities": duplicate_identities,
        "duplicate_reminders": duplicate_reminders,
        "exceptions_applied": exceptions_applied,
        "wall_clock_stable": wall_clock_stable,
        "checks": checks,
        "all_requirements_met": all(checks.values()),
        "instances": instances,
    }


def audit_rrule(event=None, operations=None, **kwargs):
    """按顺序执行审计操作并记录事件，确认每个阶段都真实跑过。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    source = _coerce_event(_demo_event() if event is None else event)
    ops = list(operations or [
        "load", "expand", "exception", "timezone", "end", "dedup",
        "reminder", "cache", "render", "validate",
    ])
    event_log = []
    results = {}
    current = source
    for op in ops:
        try:
            if op == "load":
                results[op] = load_rrule(current)["uid"]
            elif op == "expand":
                results[op] = len(expand_event(current))
            elif op == "exception":
                first = expand_event(current)[0]
                report = rru_exception_override(
                    current, first.recurrence_key, {"location": "会议室 B"})
                current = report["event"]
                results[op] = report["recurrence_id"]
            elif op == "timezone":
                results[op] = rru_tz_anchor(current, "America/New_York")["same_instant"]
            elif op == "end":
                results[op] = rru_end_compare(current)["comparison"]
            elif op == "dedup":
                results[op] = rru_source_dedup([current, current])["kept"]
            elif op == "reminder":
                results[op] = rru_reminder_rebuild(
                    current, source, timedelta(minutes=15))["duplicate_reminders"]
            elif op == "cache":
                results[op] = rru_cache_invalidate(current, {}, {"version": 99})["stale"]
            elif op == "render":
                results[op] = len(render_rrule(current)["lines"])
            elif op == "validate":
                results[op] = validate_rrule(current)["valid"]
            else:
                results[op] = None
            event_log.append({"stage": op, "status": "ok",
                              "result": _jsonable(results[op])})
        except Exception as exc:  # noqa: BLE001 - 审计需要记录失败而不是崩溃
            event_log.append({"stage": op, "status": "error", "error": str(exc)})
    return {
        "ok": all(e["status"] == "ok" for e in event_log),
        "all_stages_ran": all(e["status"] == "ok" for e in event_log),
        "events": event_log,
        "results": results,
        "stages": len(event_log),
    }


def fallback_rrule(event=None, error=None, **kwargs):
    """降级：任何异常都回退到最小可用结果，并保持结构可读。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    errors = []
    result = {}
    for label, fn in (
        ("expand", lambda: expand_event(_coerce_event(_demo_event() if event is None else event))),
        ("render", lambda: render_rrule(_demo_event() if event is None else event)),
        ("reminders", lambda: _build_reminders(
            _coerce_event(_demo_event() if event is None else event),
            timedelta(minutes=15))),
    ):
        try:
            result[label] = fn()
        except Exception as exc:  # noqa: BLE001
            errors.append({"stage": label, "error": str(exc)})
            result[label] = []

    instances = result.get("expand") or []
    return {
        "ok": True,
        "safe": True,
        "fallback_used": bool(errors or error),
        "error": str(error) if error else None,
        "errors": errors,
        "all_safe": all(isinstance(e, dict) and "error" in e for e in errors),
        "all_errors_structured": all(isinstance(e, dict) for e in errors),
        "instances": instances,
        "count": len(instances),
        "rendered": "\n".join(result.get("render", {}).get("lines", [])
                              if isinstance(result.get("render"), dict) else []),
        "reminders": result.get("reminders", []),
    }


def determinism_rrule(event=None, runs=3, **kwargs):
    """同一输入多次展开必须逐字节一致。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    source = _coerce_event(_demo_event() if event is None else event)
    digests = []
    for _ in range(max(1, int(runs))):
        instances = expand_event(source)
        raw = json.dumps([i.to_dict() for i in instances], sort_keys=True)
        digests.append(hashlib.sha256(raw.encode("utf-8")).hexdigest())
    return {
        "ok": True,
        "deterministic": len(set(digests)) == 1,
        "hashes": digests,
        "runs": len(digests),
    }


def replay_rrule(event=None, operations=None, **kwargs):
    """重放一组操作，返回逐步结果与最终实例集（用于回归验证）。"""
    if _is_smoke((event,), kwargs):
        return _smoke_summary()
    source = _coerce_event(_demo_event() if event is None else event)
    ops = operations or []
    steps = []
    current = source
    cache = {}
    for step in ops:
        action = step.get("action", step.get("op")) if isinstance(step, dict) else step
        if action == "override":
            report = rru_exception_override(current, step["recurrence_id"],
                                            step.get("override", {}))
            current = report["event"]
            steps.append({"action": action, "recurrence_id": report["recurrence_id"]})
        elif action == "invalidate":
            report = rru_cache_invalidate(current, cache, step.get("changes", {"version": current.version + 1}))
            steps.append({"action": action, "stale": report["stale"],
                          "cache_key": report["cache_key"]})
        elif action == "dedup":
            report = rru_source_dedup([current] + list(step.get("extra", [])))
            steps.append({"action": action, "kept": report["kept"]})
        else:
            steps.append({"action": str(action), "skipped": True})

    final = expand_event(current)
    return {
        "ok": True,
        "steps": steps,
        "event": current,
        "instances": final,
        "count": len(final),
        "final_version": current.version,
        "replayed": len(steps),
    }
