"""
Bulk Channel Forward Bot
------------------------
Copies a range of messages (videos, PDFs, text) from a source channel to a
target channel in their original order and publishes a topic index. It can also
build an index for an existing batch and bulk-delete a range of messages.

Commands (admins, private chat):
    /forward -> forward the FIRST and LAST message of the range from the source
                channel, then any message from the target channel -> confirm.
    /mixforward -> like /forward, but the range is forwarded in the order of the number
    /topic_forward -> a forum group, topic by topic: each topic name is posted and pinned, then its messages
    /check_channel -> (owner only) every channel and group where the bot is admin, and its rights
                each caption starts with (for sources uploaded out of order).
    /live    -> forward the message to start from (source) and one message of the
                target channel; the bot then forwards every new post as it arrives.
                Tap "Forward Complete" in the task panel to build the index.
    /index   -> forward the FIRST and LAST message of an existing batch, choose
                where the index goes (same channel or another) -> confirm.
    /delete  -> forward the FIRST and LAST message of a range -> confirm -> the
                bot deletes every message in between.
    /txt_checker -> forward the FIRST and LAST message of an old batch, then send a
                new TXT of links; the bot removes what is already uploaded in the
                channel and returns a TXT with only the new links.
    /connect_txt -> send any number of TXT files, then tap Done; the bot joins them in order into one TXT named like the first
    /txt_update  -> send an OLD TXT and a NEW TXT; the bot returns a TXT with only the
                links that are not in the old one.
    /add_channel -> add channels for the schedule tools (any time, as often as needed).
    /daily_schedule -> create schedules: each posts one message to the channels you pick every
                day (the previous post is deleted and the message is posted again). Every
                schedule can be viewed, edited, re-timed, stopped or deleted on its own.
    /quick_schedule -> send a message to your channels right now (no schedule), with an undo.
    /schedules -> open the list of scheduled messages directly.
    /tasks   -> lists every task you have running (several can run at once).
    /stop    -> stops a running task (asks which one when there are several).

Admin management (owner only): /add <user_id>, /remove <user_id>, /admins

Index caption formats recognised:
    1) Package : <package name>
    2) Subject Name: <subject>  /  Topic Name: <topic>   (Subject Name alone also works)
    3) 🔖 Topic ➾ <topic name>
    4) Topic : <topic name>   /   Topic: <topic name>
    5) 🔖 Topic ➾ <topic>  +  🎦 Title ➾ (<short title>) <full lecture name>
       (only the bracketed part of the title is shown; a title without brackets
       is skipped and just the topic is indexed)
    6) 🏷️ <topic name>  |
"""

import asyncio
import difflib
import html
import itertools
import logging
import os
import random
import re
import secrets
import tempfile
import time
import unicodedata
from collections import Counter
from dataclasses import asdict, dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Awaitable, Callable, Dict, List, Optional, Tuple
from zoneinfo import ZoneInfo

from motor.motor_asyncio import AsyncIOMotorClient

import logtasks
from pyrogram import Client, filters, idle, raw
from pyrogram.enums import ChatMemberStatus, ChatType, ParseMode
from pyrogram.handlers import MessageHandler
from pyrogram.errors import FloodWait, RPCError, SessionPasswordNeeded, UserNotParticipant
from pyrogram.types import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
)

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
API_ID = int(os.environ["API_ID"])
API_HASH = os.environ["API_HASH"]
BOT_TOKEN = os.environ["BOT_TOKEN"]
OWNER_ID = int(os.environ["OWNER_ID"])
MONGO_URI = os.environ["MONGO_URI"]
DB_NAME = os.getenv("DB_NAME", "forward_bot")

# True  -> posts appear without the "Forwarded from" header.
# False -> standard forwards with the original-channel header.
HIDE_FORWARD_TAG = os.getenv("HIDE_FORWARD_TAG", "true").lower() == "true"

BATCH_SIZE = 100            # Telegram allows up to 100 messages per forward call
MAX_RETRIES = 5             # retry attempts per API call (FloodWait included)
PROGRESS_INTERVAL = 3.0     # minimum seconds between progress edits
MAX_TASKS_PER_ADMIN = int(os.getenv("MAX_TASKS_PER_ADMIN", "5"))  # tasks one admin may run at once
MAX_TXT_BYTES = 20 * 1024 * 1024  # largest TXT file accepted
SCHEDULE_TIMEZONE = os.getenv("SCHEDULE_TIMEZONE", "Asia/Kolkata")  # time zone of /daily_schedule
SCHEDULER_TICK_SECONDS = 30   # how often due schedules are looked for
SCHEDULE_CONCURRENCY = 4      # channels posted to at the same time
LIVE_POLL_SECONDS = 20      # live mode: safety re-check when no new post is announced
LIVE_PANEL_INTERVAL = 5.0   # live mode: minimum seconds between control-panel refreshes
DEFAULT_PACKAGE = "General"
# "🎦 Title ➾ (Analog Electronics) Lec-53 ..." -> show "(Analog Electronics)" (True)
# or just "Analog Electronics" (False) in the index.
SHOW_TITLE_BRACKETS = False
INDEX_TITLE = "📂 <b>INDEX</b>"
MESSAGE_LIMIT = 3900        # safe size for a single Telegram message

logging.basicConfig(
    format="%(asctime)s | %(levelname)s | %(message)s", level=logging.INFO
)
logger = logging.getLogger("forward-bot")

app = Client(
    "forward_bot",
    api_id=API_ID,
    api_hash=API_HASH,
    bot_token=BOT_TOKEN,
    in_memory=True,  # Heroku's filesystem is ephemeral; no session file needed
)

# ---------------------------------------------------------------------------
# Persistence (admin list)
# ---------------------------------------------------------------------------
mongo = AsyncIOMotorClient(MONGO_URI)
admins_col = mongo[DB_NAME]["admins"]
channels_col = mongo[DB_NAME]["sched_channels"]   # channels added for /daily_schedule
schedules_col = mongo[DB_NAME]["schedules"]       # daily schedules
users_col = mongo[DB_NAME]["users"]          # everybody who has used the bot (for /broadcast)
live_col = mongo[DB_NAME]["live_tasks"]  # state of running live tasks (survives restarts)
settings_col = mongo[DB_NAME]["settings"]  # bot-wide settings (the log channel)
log_tasks_col = mongo[DB_NAME]["log_tasks"]  # one record per log-channel task (ID, title, count)
log_items_col = mongo[DB_NAME]["log_items"]  # source message IDs each task copied, in batches
fban_users_col = mongo[DB_NAME]["fban_users"]  # users banned everywhere (/fban)
fban_chats_col = mongo[DB_NAME]["fban_chats"]  # chats where the bot can ban (kept up to date by chat events)
peer_hashes_col = mongo[DB_NAME]["peer_hashes"]  # channel access hashes, so the bot can reach channels after a restart
my_chats_col = mongo[DB_NAME]["my_chats"]  # chats where the bot is admin (for /check_channel)
user_sessions_col = mongo[DB_NAME]["user_sessions"]  # the owner's personal login (/login), owner only
PEER_LOOP_SECONDS = 120
_saved_hashes: Dict[int, int] = {}              # chat id -> access hash already stored in this process
LOG_SETTING_ID = "log_channel"


# When true (default) anybody can use the bot; the checks in check_channel_access() keep every
# user inside the channels they really administer. Set OPEN_ACCESS=false on Heroku to go back to
# the admin list managed with /add and /remove.
OPEN_ACCESS = os.getenv("OPEN_ACCESS", "true").lower() == "true"


async def is_admin(user_id: int) -> bool:
    if user_id == OWNER_ID or OPEN_ACCESS:
        return True
    return await admins_col.find_one({"_id": user_id}) is not None


# Optional extra safety, OFF by default so the bot stays simple: when true, a user must be a member of
# the source channel and an admin of the target / deletion channel. Set STRICT_CHANNEL_CHECK=true on Heroku.
STRICT_CHANNEL_CHECK = os.getenv("STRICT_CHANNEL_CHECK", "false").lower() == "true"


async def check_channel_access(client: Client, user_id: int, chat, admin_required: bool) -> Optional[str]:
    """Returns None when the user may use the channel, otherwise the reason (HTML).

    Only active when STRICT_CHANNEL_CHECK=true. A channel used as a target, for an index or for
    deletion then needs a real admin; a source only needs a member. The owner is never checked."""
    if not STRICT_CHANNEL_CHECK or user_id == OWNER_ID:
        return None
    title = html.escape(getattr(chat, "title", None) or str(chat.id))
    try:
        member = await client.get_chat_member(chat.id, user_id)
    except UserNotParticipant:
        return f"⛔ You are not a member of <b>{title}</b>."
    except RPCError:
        return (
            f"⚠️ Your access to <b>{title}</b> could not be verified. "
            "Make sure the bot is an admin of that channel."
        )
    allowed = {ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER}
    if not admin_required:
        allowed.add(ChatMemberStatus.MEMBER)
    if member.status in allowed:
        return None
    if admin_required:
        return f"⛔ Only an admin of <b>{title}</b> can use it here."
    return f"⛔ You are not a member of <b>{title}</b>."


async def _admin_check(_, __, update) -> bool:
    user = getattr(update, "from_user", None)
    return bool(user) and await is_admin(user.id)


admin_filter = filters.create(_admin_check)


async def _owner_check(_, __, update) -> bool:
    user = getattr(update, "from_user", None)
    return bool(user) and user.id == OWNER_ID


owner_filter = filters.create(_owner_check)   # the owner only; everyone else is ignored silently

# ---------------------------------------------------------------------------
# Session state
# ---------------------------------------------------------------------------
STEP_AWAIT_START = "await_start"
STEP_AWAIT_END = "await_end"
STEP_AWAIT_TARGET = "await_target"
STEP_AWAIT_CONFIRM = "await_confirm"
STEP_RUNNING = "running"
STEP_AWAIT_TXT = "await_txt"
STEP_DS_CHANNEL = "ds_channel"
STEP_DS_MESSAGE = "ds_message"
STEP_DS_SELECT = "ds_select"
STEP_DS_TIME = "ds_time"
STEP_DS_CONFIRM = "ds_confirm"
STEP_DS_EDIT = "ds_edit"
STEP_DS_EDIT_CHOICE = "ds_edit_choice"
STEP_QS_MESSAGE = "qs_message"
STEP_QS_CONFIRM = "qs_confirm"
STEP_QS_SELECT = "qs_select"
STEP_QS_EDIT = "qs_edit"
STEP_AWAIT_OLD_TXT = "await_old_txt"
STEP_AWAIT_NEW_TXT = "await_new_txt"
STEP_AWAIT_MERGE_1 = "await_merge_1"
STEP_AWAIT_MERGE_2 = "await_merge_2"
STEP_AWAIT_MERGE_MANY = "await_merge_many"
MERGE_MIN_FILES = 2

MODE_FORWARD = "forward"
MODE_DELETE = "delete"
MODE_INDEX = "index"
MODE_LIVE = "live"
MODE_MIX = "mix"
MODE_TOPIC = "topic"
MODE_LOGIN = "login"
MODE_BACKUP = "backup"
STEP_BACKUP_RANGE = "backup_range"
STEP_BACKUP_DATE = "backup_date"
STEP_BACKUP_TARGET = "backup_target"
STEP_BACKUP_CONFIRM = "backup_confirm"
STEP_LOGIN_PHONE = "login_phone"
STEP_LOGIN_CODE = "login_code"
STEP_LOGIN_PASSWORD = "login_password"
MODE_DAILY = "daily"
MODE_TXTCHECK = "txt_check"
MODE_TXTUPDATE = "txt_update"
MODE_TXTMERGE = "txt_merge"
MODE_LOG = "log"
MODE_BROADCAST = "broadcast"


@dataclass
class Session:
    mode: str = MODE_FORWARD
    step: str = STEP_AWAIT_START
    source_id: int = 0
    source_title: str = ""
    start_id: int = 0
    end_id: int = 0
    target_id: int = 0
    target_title: str = ""
    cancel: bool = False
    resume_doc: Optional[dict] = None  # saved live task being re-linked after a restart
    ds: dict = field(default_factory=dict)  # /daily_schedule wizard data
    txt_text: Optional[str] = None     # TXT received by /txt_checker or /txt_update
    txt_name: str = ""
    txt_parts: list = field(default_factory=list)  # /connect_txt: [(file name, text), ...] in send order
    job_id: int = 0                    # set when the task starts running
    admin_id: int = 0
    use_account: bool = False          # run through the owner's personal account (/login_*)


@dataclass
class IndexEntry:
    kind: str                # "package" or "subject" (caption format that was detected)
    title: str               # package name or subject name
    topic: Optional[str]     # topic name (subject format only)
    target_msg_id: int       # first message of this entry in the target channel


# (kind, title, topic) - identifies the section a message belongs to
SectionKey = Tuple[str, str, Optional[str]]


@dataclass
class LiveTask:
    """A running live-forwarding task (an admin can run several)."""
    task_id: str
    admin_id: int
    source_id: int
    source_title: str
    target_id: int
    target_title: str
    start_id: int
    next_id: int                                   # next source message ID to process
    entries: List[IndexEntry] = field(default_factory=list)
    current_key: SectionKey = ("package", DEFAULT_PACKAGE, None)
    forwarded: int = 0
    failed: List[int] = field(default_factory=list)
    latest_seen: int = 0                           # highest source ID announced by Telegram
    complete: bool = False                         # admin tapped "Forward Complete"
    stop: bool = False                             # admin asked to stop without an index
    status: Optional[Message] = None               # control-panel message
    wake: asyncio.Event = field(default_factory=asyncio.Event)
    mirror: Optional["LogMirror"] = field(default=None, repr=False, compare=False)  # log channel copier
    use_account: bool = False                      # run through the owner's personal account

    def notify(self, msg_id: int) -> None:
        self.latest_seen = max(self.latest_seen, msg_id)
        self.wake.set()

    def to_doc(self) -> dict:
        return {
            "_id": self.task_id,
            "admin_id": self.admin_id,
            "source_id": self.source_id,
            "source_title": self.source_title,
            "target_id": self.target_id,
            "target_title": self.target_title,
            "start_id": self.start_id,
            "next_id": self.next_id,
            "forwarded": self.forwarded,
            "failed": self.failed,
            "entries": [asdict(entry) for entry in self.entries],
            "current_key": list(self.current_key),
            "use_account": self.use_account,
        }

    @classmethod
    def from_doc(cls, doc: dict) -> "LiveTask":
        return cls(
            task_id=str(doc["_id"]),
            admin_id=doc.get("admin_id", doc["_id"]),
            source_id=doc["source_id"],
            source_title=doc["source_title"],
            target_id=doc["target_id"],
            target_title=doc["target_title"],
            start_id=doc["start_id"],
            next_id=doc["next_id"],
            forwarded=doc.get("forwarded", 0),
            failed=list(doc.get("failed", [])),
            entries=[IndexEntry(**entry) for entry in doc.get("entries", [])],
            current_key=tuple(doc.get("current_key", ["package", DEFAULT_PACKAGE, None])),
            use_account=doc.get("use_account", False),
        )


# Personal account (/login): forwards run through the owner's own Telegram account once logged in
USER_ACCOUNT_ID = "owner_account"
USER_JOB_MODES = (MODE_FORWARD, MODE_MIX, MODE_TOPIC, MODE_LIVE)
user_app: Optional[Client] = None

sessions: Dict[int, Session] = {}
running_jobs: Dict[int, Session] = {}     # running forward / index / delete tasks, keyed by job ID
live_tasks: Dict[str, LiveTask] = {}      # running live tasks, keyed by task ID
paused_docs: Dict[str, dict] = {}         # saved live tasks waiting to be re-linked, keyed by task ID
background_tasks: set = set()
job_counter = itertools.count(1)


def register_job(session: Session, admin_id: int) -> None:
    """Move a confirmed wizard session into the registry of running tasks."""
    session.job_id = next(job_counter)
    session.admin_id = admin_id
    session.step = STEP_RUNNING
    running_jobs[session.job_id] = session
    sessions.pop(admin_id, None)


def count_admin_tasks(admin_id: int) -> int:
    jobs = sum(1 for job in running_jobs.values() if job.admin_id == admin_id)
    live = sum(1 for task in live_tasks.values() if task.admin_id == admin_id)
    return jobs + live

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
PACKAGE_RE = re.compile(r"^\s*package\s*[:：]\s*(.+?)\s*$", re.IGNORECASE)
SUBJECT_RE = re.compile(r"^\s*subject\s*name\s*[:：]\s*(.+?)\s*$", re.IGNORECASE)
TOPIC_RE = re.compile(r"^\s*topic\s*name\s*[:：]\s*(.+?)\s*$", re.IGNORECASE)
# Topic-only formats: "🔖 Topic  ➾ GATE Hindi" and "Topic : NUMERICAL METHOD".
# Optional leading icon, the word "Topic", then any symbol separator (➾ : - → ...).
# "Topic Name:" never matches this.
TOPIC_ONLY_RE = re.compile(r"^\W*topic\s*[^\w\s]+\s*(.+?)\s*$", re.IGNORECASE)
# Tag line, e.g. "🏷️ Heat Transfer  |  ": a 🏷 icon followed by the name, ended by "|" or the line end.
TAG_RE = re.compile(r"^\s*\U0001F3F7\uFE0F?\s*([^|]+?)\s*(?:\|.*)?$")
# Title line, e.g. "🎦 Title  ➾ (Analog Electronics) Lec-53  MOSFET 1.mp4"
TITLE_RE = re.compile(r"^\W*title\s*[^\w\s]+\s*(.+?)\s*$", re.IGNORECASE)
# Same title line, but only with an icon-style separator (➾ → ...). A plain colon
# ("Title : name.mp4") is deliberately NOT matched: such a title never reaches the index.
TITLE_ICON_RE = re.compile(r"^\W*title\s*(?![:：])[^\w\s]+\s*(.+?)\s*$", re.IGNORECASE)
BRACKET_RE = re.compile(r"\(([^()]+)\)")


# Small-caps lookalikes (ᴀ ʙ ᴄ ...) are not folded by Unicode normalisation,
# so they are mapped to plain letters explicitly.
SMALL_CAPS = str.maketrans(
    "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀꜱᴛᴜᴠᴡʏᴢ",   # small-caps letters (there is no common small-caps x)
    "abcdefghijklmnopqrstuvwyz",        # plain equivalents
)
SMALL_CAPS[ord("ғ")] = "f"  # common small-caps "f" substitute (Cyrillic ghe with stroke)


def normalize_line(line: str) -> str:
    """Fold fancy fonts (full-width, bold, small caps) to plain text for matching."""
    return unicodedata.normalize("NFKC", line).translate(SMALL_CAPS)


def clean_value(value: str) -> str:
    """Trim and collapse repeated spaces."""
    return " ".join(value.split())


def bracket_title(title: str) -> Optional[str]:
    """Return the bracketed part of a title, or None when it has no brackets.
    "(Analog Electronics) Lec-53 ..." -> "Analog Electronics"."""
    match = BRACKET_RE.search(title)
    if match and match.group(1).strip():
        inner = clean_value(match.group(1))
        return f"({inner})" if SHOW_TITLE_BRACKETS else inner
    return None


def get_forward_origin(message: Message) -> Optional[Tuple[object, int]]:
    """Return (chat, message_id) of the original channel post, if any.
    Supports both the classic and the newer Pyrogram forward attributes."""
    chat = getattr(message, "forward_from_chat", None)
    msg_id = getattr(message, "forward_from_message_id", None)
    if chat and msg_id:
        return chat, msg_id
    origin = getattr(message, "forward_origin", None)
    chat = getattr(origin, "chat", None)
    msg_id = getattr(origin, "message_id", None)
    if chat and msg_id:
        return chat, msg_id
    return None


# ---------------------------------------------------------------------------
# Telegram links: a message link works wherever a forwarded message is asked for
# ---------------------------------------------------------------------------
TME_LINK_RE = re.compile(
    r"(?:https?://)?(?:www\.)?(?:t|telegram)\.(?:me|dog)/(?P<path>[^\s?#<>()]+)", re.IGNORECASE
)
INVITE_LINK_RE = re.compile(r"(?:t|telegram)\.(?:me|dog)/(?:\+|joinchat)", re.IGNORECASE)
MENTION_RE = re.compile(r"(?<![\w/@])@([A-Za-z][A-Za-z0-9_]{3,31})\b")
USERNAME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]{3,31}$")
# first path words of t.me links that are not channels or groups
RESERVED_LINK_WORDS = {
    "joinchat", "addstickers", "addemoji", "share", "proxy", "socks", "setlanguage",
    "login", "addtheme", "boost", "invoice", "m", "iv", "i", "b",
}
MAX_LINKS_PER_MESSAGE = 20
LINK_EXAMPLE = "t.me/c/123456789/45"
LINK_ERRORS = {
    "UsernameNotOccupied": "That channel username does not exist.",
    "UsernameInvalid": "That username is not valid.",
}
GENERIC_LINK_ERROR = (
    "The bot cannot open that link. Make sure the bot is an admin of the channel. "
    "For a private channel you can also forward one of its messages to the bot."
)


class LinkError(Exception):
    """A link could not be used. The text is safe to show to the admin."""


@dataclass
class LinkRef:
    chat_id: Optional[int] = None      # numeric ID, from t.me/c/<id>/<message> links
    username: Optional[str] = None     # from t.me/<name>/<message> links
    message_id: Optional[int] = None   # None for a plain channel link

    @property
    def target(self):
        return self.chat_id if self.chat_id is not None else self.username

    @property
    def key(self):
        return self.chat_id if self.chat_id is not None else self.username.lower()

    @property
    def label(self) -> str:
        return f"@{self.username}" if self.username else f"t.me/c/{str(self.chat_id)[4:]}"


def parse_telegram_links(text: str) -> List[LinkRef]:
    """Find t.me links: t.me/c/<id>/<msg>, t.me/<name>/<msg>, t.me/<name> (topic links included)."""
    refs: List[LinkRef] = []
    for match in TME_LINK_RE.finditer(text or ""):
        parts = [part for part in match.group("path").rstrip(".,;:!").split("/") if part]
        if parts and parts[0].lower() == "s":  # web preview form: t.me/s/<name>/<msg>
            parts = parts[1:]
        if not parts:
            continue
        if parts[0].lower() == "c":
            if len(parts) >= 2 and parts[1].isdigit():
                message_id = int(parts[-1]) if len(parts) > 2 and parts[-1].isdigit() else None
                refs.append(LinkRef(chat_id=int(f"-100{parts[1]}"), message_id=message_id))
        elif USERNAME_RE.match(parts[0]) and parts[0].lower() not in RESERVED_LINK_WORDS:
            message_id = int(parts[-1]) if len(parts) > 1 and parts[-1].isdigit() else None
            refs.append(LinkRef(username=parts[0], message_id=message_id))
    return refs[:MAX_LINKS_PER_MESSAGE]


async def resolve_link_chat(client: Client, ref: LinkRef):
    """Open the chat a link points to. Raises LinkError with a readable reason."""
    for _ in range(2):  # a second try only after a flood wait
        try:
            chat = await client.get_chat(ref.target)
            break
        except FloodWait as exc:
            await asyncio.sleep(exc.value + 1)
        except RPCError as exc:
            raise LinkError(LINK_ERRORS.get(type(exc).__name__, GENERIC_LINK_ERROR)) from exc
    else:
        raise LinkError(GENERIC_LINK_ERROR)
    if getattr(getattr(chat, "type", None), "name", "") in ("PRIVATE", "BOT"):
        raise LinkError("That link points to a person or a bot, not to a channel.")
    return chat


async def resolve_origin(client: Client, message: Message) -> Optional[Tuple[object, int]]:
    """The (chat, message ID) a message refers to: a forwarded message, or a message link.

    Returns None when the message carries neither. Raises LinkError for a bad link."""
    origin = get_forward_origin(message)
    if origin:
        return origin
    text = message.text or message.caption or ""
    refs = parse_telegram_links(text)
    with_message = [ref for ref in refs if ref.message_id is not None]
    if not with_message:
        if refs:
            raise LinkError(f"That link has no message number. Send the link of a message, for example {LINK_EXAMPLE}.")
        if INVITE_LINK_RE.search(text):
            raise LinkError(f"Invite links cannot be used. Send the link of a message in the channel, for example {LINK_EXAMPLE}.")
        return None
    chat = await resolve_link_chat(client, with_message[0])
    return chat, with_message[0].message_id


def parse_metadata(text: str) -> Optional[SectionKey]:
    """Detect the caption format and return (kind, title, topic).

    Supported formats (in order of priority):
        Subject Name: <subject>  +  Topic Name: <topic>  -> ("subject", subject, topic)
        Package : <package>                              -> ("package", package, None)
        🔖 Topic ➾ <topic>  +  🎦 Title ➾ (<name>) ...   -> ("subject", topic, name)
        🔖 Topic ➾ <topic>  /  Topic : <topic>           -> ("subject", topic, None)
        🏷️ <topic>  |                                    -> ("subject", topic, None)
    Fancy fonts (small caps, bold, full-width) are folded to plain text first."""
    subject = topic = package = topic_only = title = tag = None
    for line in (text or "").splitlines():
        line = normalize_line(line)
        if match := SUBJECT_RE.match(line):
            subject = clean_value(match.group(1))
        elif match := TOPIC_RE.match(line):
            topic = clean_value(match.group(1))
        elif match := PACKAGE_RE.match(line):
            package = clean_value(match.group(1))
        elif match := TOPIC_ONLY_RE.match(line):
            topic_only = clean_value(match.group(1))
        elif match := TITLE_ICON_RE.match(line):
            title = clean_value(match.group(1))
        elif match := TAG_RE.match(line):
            tag = clean_value(match.group(1))
    if subject:
        return "subject", subject, topic
    if package:
        return "package", package, None
    heading = topic_only or tag
    if heading:
        # Only a bracketed title gets its own line under the topic; without
        # brackets just the topic itself is indexed.
        return "subject", heading, (bracket_title(title) if title else None)
    return None


def message_link(chat, msg_id: int) -> str:
    if getattr(chat, "username", None):
        return f"https://t.me/{chat.username}/{msg_id}"
    internal_id = str(chat.id)
    internal_id = internal_id[4:] if internal_id.startswith("-100") else internal_id.lstrip("-")
    return f"https://t.me/c/{internal_id}/{msg_id}"


def build_index_pages(entries: List[IndexEntry], target_chat) -> List[str]:
    """Render the index.

    Subject format  : numbered subject name, followed by its topics (each a link
                      to the first message of that topic).
    Package / Topic : numbered name, followed by an Index link.
    Long lists are split into Telegram-sized pages; a subject that spills over
    to the next page repeats its heading marked "(contd.)"."""
    groups: List[Tuple[str, List[str]]] = []
    previous: Optional[Tuple[str, str]] = None
    number = 0

    for entry in entries:
        url = message_link(target_chat, entry.target_msg_id)
        index_link = f'📑 <a href="{url}">Index</a>'
        group_key = (entry.kind, entry.title)

        # Consecutive entries of the same subject share one heading.
        if entry.kind == "subject" and group_key == previous:
            line = f'▫️ <a href="{url}">{html.escape(entry.topic)}</a>' if entry.topic else index_link
            groups[-1][1].append(line)
        else:
            number += 1
            heading = f"<b>{number:02d}. {html.escape(entry.title)}</b>"
            if entry.kind == "subject" and entry.topic:
                line = f'▫️ <a href="{url}">{html.escape(entry.topic)}</a>'
            else:
                line = index_link
            groups.append((heading, [line]))
        previous = group_key

    pages: List[str] = []
    buffer = INDEX_TITLE
    for heading, lines in groups:
        shown = False       # heading already written on the current page
        continued = False   # group has spilled over from a previous page
        for line in lines:
            head = f"{heading} <i>(contd.)</i>" if continued else heading
            cost = len(line) + 1 + (0 if shown else len(head) + 2)
            if buffer and len(buffer) + cost > MESSAGE_LIMIT:
                pages.append(buffer)
                buffer, shown, continued = "", False, True
                head = f"{heading} <i>(contd.)</i>"
            if not shown:
                buffer += ("\n\n" if buffer else "") + head
                shown = True
            buffer += "\n" + line
    if buffer:
        pages.append(buffer)
    return pages


async def with_retry(factory: Callable[[], Awaitable]):
    """Run an API call, honouring FloodWait and retrying transient failures."""
    for attempt in range(1, MAX_RETRIES + 1):
        try:
            return await factory()
        except FloodWait as exc:
            logger.warning("FloodWait: sleeping %ss", exc.value)
            await asyncio.sleep(exc.value + 1)
        except RPCError:
            if attempt == MAX_RETRIES:
                raise
            await asyncio.sleep(2 * attempt)
    raise RuntimeError("Retry limit exceeded")


async def safe_edit(message: Message, text: str, **kwargs) -> None:
    try:
        await message.edit_text(text, **kwargs)
    except FloodWait as exc:
        await asyncio.sleep(exc.value)
    except RPCError:
        pass


def format_ids(ids: List[int], limit: int = 40) -> str:
    shown = ", ".join(str(i) for i in ids[:limit])
    extra = f" … (+{len(ids) - limit} more)" if len(ids) > limit else ""
    return shown + extra


def update_entries(
    entries: List[IndexEntry], current_key: SectionKey, message: Message, msg_id: int
) -> SectionKey:
    """Register a message in the index. A new entry starts only when the section
    changes; it links to the first message of that section. Messages without a
    recognisable caption stay in the current section."""
    # Media carries the format in its caption; text-only messages carry it in the text.
    key = parse_metadata(message.caption or message.text or "") or current_key
    # A subject/topic without a bracketed title stays in the current section
    # when the subject itself has not changed.
    if key[0] == "subject" and key[2] is None and current_key[:2] == key[:2]:
        key = current_key
    if key != current_key or not entries:
        entries.append(IndexEntry(*key, msg_id))
    return key


async def post_index_pages(client: Client, chat_id: int, pages: List[str]) -> None:
    for page in pages:
        await with_retry(
            lambda page=page: client.send_message(
                chat_id, page,
                parse_mode=ParseMode.HTML,
                disable_web_page_preview=True,
            )
        )


# ---------------------------------------------------------------------------
# Forwarding engine
# ---------------------------------------------------------------------------
async def forward_batch(
    client: Client,
    source_peer,
    target_peer,
    source_id: int,
    target_id: int,
    ids: List[int],
) -> Tuple[Dict[int, int], List[int]]:
    """Forward up to 100 messages in a single request (server-side, in order).

    Returns (mapping of source id -> new target id, ids that could not be delivered).
    Anything the bulk call does not deliver is retried one by one."""
    delivered: Dict[int, int] = {}
    random_ids = [random.getrandbits(63) for _ in ids]

    try:
        result = await with_retry(
            lambda: client.invoke(
                raw.functions.messages.ForwardMessages(
                    from_peer=source_peer,
                    id=ids,
                    random_id=random_ids,
                    to_peer=target_peer,
                    drop_author=HIDE_FORWARD_TAG,
                )
            )
        )
        id_map = {
            upd.random_id: upd.id
            for upd in getattr(result, "updates", [])
            if isinstance(upd, raw.types.UpdateMessageID)
        }
        for sid, rid in zip(ids, random_ids):
            if rid in id_map:
                delivered[sid] = id_map[rid]
    except Exception as exc:  # noqa: BLE001 - any failure falls back to one-by-one
        logger.warning("Bulk forward failed (%s); falling back to per-message mode", exc)

    failed: List[int] = []
    for sid in (i for i in ids if i not in delivered):
        try:
            if HIDE_FORWARD_TAG:
                sent = await with_retry(lambda sid=sid: client.copy_message(target_id, source_id, sid))
            else:
                sent = await with_retry(lambda sid=sid: client.forward_messages(target_id, source_id, sid))
            delivered[sid] = sent.id
        except Exception as exc:  # noqa: BLE001
            logger.error("Message %s could not be forwarded: %s", sid, exc)
            failed.append(sid)
    return delivered, failed


# ---------------------------------------------------------------------------
# Log channel (owner only): everything that is forwarded is copied there as well
# ---------------------------------------------------------------------------
DONE_TEXT = "Done ✅"


async def get_log_channel() -> Optional[dict]:
    doc = await settings_col.find_one({"_id": LOG_SETTING_ID})
    return doc if doc and doc.get("chat_id") else None


async def tell_owner(client: Client, text: str) -> None:
    try:
        await app.send_message(OWNER_ID, text, parse_mode=ParseMode.HTML)
    except Exception:  # noqa: BLE001 - a failed notice must never break a job
        logger.exception("Could not notify the owner")


async def send_done(client: Client, chat_id: int) -> None:
    """Post the closing "Done ✅" message; never raises."""
    try:
        await with_retry(lambda: client.send_message(chat_id, DONE_TEXT))
    except Exception as exc:  # noqa: BLE001
        logger.warning("Could not post the Done message in %s: %s", chat_id, exc)


async def fresh_peer(client: Client, chat_id: int):
    """Resolve a chat's address. After a restart the saved address can be missing, so ask Telegram for the chat first."""
    try:
        return await client.resolve_peer(chat_id)
    except Exception:  # noqa: BLE001 - address not known yet
        await with_retry(lambda: client.get_chat(chat_id))
        return await client.resolve_peer(chat_id)


LOG_LOCK = asyncio.Lock()           # serialises log-channel copies across all tasks
log_header_state: Dict[str, str] = {"task": ""}   # task whose heading was posted last


class LogMirror:
    """Copies the messages of one forwarding task to the log channel.

    The copy runs in the background, in the same order, so it never slows the
    real forward down. The first message copied is pinned silently. A problem is
    reported to the owner once and never stops the task itself."""

    def __init__(self, client: Client, source_id: int, source_peer, log_id: int, log_peer, pin_first: bool,
                 task_id: str = "", title: str = ""):
        self.client = client
        self.source_id = source_id
        self.source_peer = source_peer
        self.log_id = log_id
        self.log_peer = log_peer
        self.task_id = task_id
        self.title = title
        self.pending_pin = pin_first
        self.reported = False
        self.closed = False
        self.queue: "asyncio.Queue[Optional[List[int]]]" = asyncio.Queue()
        self.worker = asyncio.create_task(self._run())

    @classmethod
    async def open(cls, client: Client, source_id: int, source_peer, pin_first: bool = True,
                   title: str = "", task_id: Optional[str] = None) -> Optional["LogMirror"]:
        """Returns None when no log channel is set (or it cannot be reached)."""
        try:
            doc = await get_log_channel()
            if not doc:
                return None
            log_peer = await fresh_peer(client, doc["chat_id"])
            tid = await logtasks.ensure_task(log_tasks_col, task_id, title, source_id)
            return cls(client, source_id, source_peer, doc["chat_id"], log_peer, pin_first, tid, title)
        except Exception as exc:  # noqa: BLE001
            logger.exception("Log channel is not reachable")
            await tell_owner(
                client,
                "⚠️ <b>Log channel problem</b>\n\n"
                f"<code>{html.escape(str(exc))}</code>\n\n"
                "Forwarding continues without the log copy. Make sure the bot is an admin of the log channel, "
                "or set it again with /log.",
            )
            return None

    def add(self, ids: List[int]) -> None:
        if ids and not self.closed:
            self.queue.put_nowait(list(ids))

    async def _report(self, text: str) -> None:
        if not self.reported:       # one notice per task is enough
            self.reported = True
            await tell_owner(self.client, text)

    async def _post_header_if_new(self) -> None:
        """Post the "Task #ID" heading when the log switches to a different task."""
        if log_header_state["task"] == self.task_id:
            return
        log_header_state["task"] = self.task_id
        text = f"🗂 <b>Task #{self.task_id}</b>\n{html.escape(self.title)}"
        try:
            await with_retry(lambda: self.client.send_message(self.log_id, text, parse_mode=ParseMode.HTML))
        except Exception as exc:  # noqa: BLE001 - the heading is only a label
            logger.warning("Could not post the task heading: %s", exc)

    async def _run(self) -> None:
        while True:
            ids = await self.queue.get()
            try:
                if ids is None:
                    return
                async with LOG_LOCK:   # one task's copies never interleave with another's
                    await self._post_header_if_new()
                    delivered, failed = await forward_batch(
                        self.client, self.source_peer, self.log_peer, self.source_id, self.log_id, ids
                    )
                await logtasks.add_items(log_tasks_col, log_items_col, self.task_id, list(delivered.keys()))
                if failed:
                    await self._report(
                        f"⚠️ <b>Log channel problem</b>\n\n{len(failed)} message(s) could not be copied to the "
                        "log channel. Check that the bot is an admin there with the <b>Post messages</b> right."
                    )
                if self.pending_pin and delivered:
                    self.pending_pin = False
                    await self._pin(delivered.get(ids[0]) or min(delivered.values()))
            except Exception as exc:  # noqa: BLE001
                logger.exception("Log copy failed")
                await self._report(
                    f"⚠️ <b>Log channel problem</b>\n\n<code>{html.escape(str(exc))}</code>"
                )
            finally:
                self.queue.task_done()

    async def _pin(self, message_id: int) -> None:
        try:
            await with_retry(
                lambda: self.client.pin_chat_message(self.log_id, message_id, disable_notification=True)
            )
        except Exception as exc:  # noqa: BLE001
            logger.warning("Could not pin the first message in the log channel: %s", exc)
            await self._report(
                "⚠️ <b>Log channel: pin failed</b>\n\n"
                f"<code>{html.escape(str(exc))}</code>\n\n"
                "Give the bot the <b>Pin messages</b> right in the log channel."
            )

    async def close(self, done: bool) -> None:
        """Wait until every queued copy is delivered, then (optionally) post Done ✅. Safe to call twice."""
        if self.closed:
            return
        self.closed = True
        self.queue.put_nowait(None)
        try:
            await self.worker
        except Exception:  # noqa: BLE001
            logger.exception("Log copy worker ended with an error")
        if done:
            await send_done(self.client, self.log_id)


async def run_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    ids = list(range(session.start_id, session.end_id + 1))
    total = len(ids)
    entries: List[IndexEntry] = []
    skipped: List[int] = []
    failed: List[int] = []
    forwarded_count = 0
    scanned = 0
    current_key: SectionKey = ("package", DEFAULT_PACKAGE, None)
    last_edit = 0.0
    mirror: Optional[LogMirror] = None

    try:
        source_peer = await fresh_peer(client, session.source_id)
        target_peer = await fresh_peer(client, session.target_id)
        target_chat = await client.get_chat(session.target_id)
        mirror = await LogMirror.open(client, session.source_id, source_peer, title=session.source_title)

        for offset in range(0, total, BATCH_SIZE):
            if session.cancel:
                break
            chunk_ids = ids[offset: offset + BATCH_SIZE]
            fetched = await with_retry(lambda: client.get_messages(session.source_id, chunk_ids))
            if not isinstance(fetched, list):
                fetched = [fetched]

            deliverable: List[Message] = []
            for sid, msg in zip(chunk_ids, fetched):
                if msg is None or msg.empty or msg.service:
                    skipped.append(sid)
                else:
                    deliverable.append(msg)

            if deliverable:
                mapping, missing = await forward_batch(
                    client, source_peer, target_peer,
                    session.source_id, session.target_id,
                    [m.id for m in deliverable],
                )
                failed.extend(missing)
                if mirror:
                    mirror.add([m.id for m in deliverable if m.id in mapping])
                for msg in deliverable:
                    new_id = mapping.get(msg.id)
                    if new_id is None:
                        continue
                    forwarded_count += 1
                    current_key = update_entries(entries, current_key, msg, new_id)

            scanned += len(chunk_ids)
            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"⏳ <b>Forwarding in progress</b>\n\n"
                    f"Processed: <code>{scanned}/{total}</code>\n"
                    f"Forwarded: <code>{forwarded_count}</code>",
                    parse_mode=ParseMode.HTML,
                )

        index_posted = False
        if not session.cancel and entries:
            await safe_edit(status, "🗂 Building the index…")
            await post_index_pages(
                client, session.target_id, build_index_pages(entries, target_chat)
            )
            index_posted = True

        if mirror:
            await mirror.close(done=not session.cancel)
        if not session.cancel:
            await send_done(client, session.target_id)

        elapsed = int(time.monotonic() - started)
        report = [
            "🛑 <b>Job cancelled</b>" if session.cancel else "✅ <b>Job completed</b>",
            "",
            f"Range: <code>{session.start_id} → {session.end_id}</code>",
            f"Forwarded: <code>{forwarded_count}</code>",
            f"Index entries: <code>{len(entries)}</code> "
            f"({'posted' if index_posted else 'not posted'})",
            f"Time taken: <code>{elapsed}s</code>",
        ]
        if skipped:
            report.append(f"\nSkipped (deleted/service) IDs:\n<code>{format_ids(skipped)}</code>")
        if failed:
            report.append(f"\n⚠️ Failed IDs:\n<code>{format_ids(failed)}</code>")
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)

    except Exception as exc:  # noqa: BLE001 - surface any failure to the admin
        logger.exception("Job failed")
        await safe_edit(
            status,
            f"❌ <b>Job failed</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            "Make sure the bot is an admin in both channels.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if mirror:
            await mirror.close(done=False)
        running_jobs.pop(session.job_id, None)


# ---------------------------------------------------------------------------
# Mix forward engine (sequence by the leading caption number)
# ---------------------------------------------------------------------------
LEADING_NUMBER_RE = re.compile(r"^\W*(\d+)(?!\w)")
MISSING_NUMBERS_SCAN_LIMIT = 20_000


def leading_number(message: Message) -> Optional[int]:
    """The number a caption (or text) starts with: "662. CLASS 02" -> 662.
    A caption such as "2nd Aug ..." has no serial number and returns None."""
    text = normalize_line((message.caption or message.text or "")[:80])
    match = LEADING_NUMBER_RE.match(text)
    return int(match.group(1)) if match else None


def order_by_number(messages: List[Message]) -> Tuple[List[Message], List[int], int]:
    """Sort messages by their leading number.

    A message without a number stays with the numbered message that precedes it
    in the source channel, so text and notes keep their place. Equal numbers keep
    their source order. Returns (ordered messages, numbers found, unnumbered count)."""
    blocks: List[list] = []  # [number or None, first source ID, [messages]]
    numbers: List[int] = []
    unnumbered = 0
    for msg in sorted(messages, key=lambda m: m.id):
        number = leading_number(msg)
        if number is not None:
            numbers.append(number)
            blocks.append([number, msg.id, [msg]])
        elif blocks:
            blocks[-1][2].append(msg)
            unnumbered += 1
        else:  # before the first numbered message
            blocks.append([None, msg.id, [msg]])
            unnumbered += 1
    blocks.sort(key=lambda block: (-1 if block[0] is None else block[0], block[1]))
    return [msg for block in blocks for msg in block[2]], numbers, unnumbered


def split_into_runs(ordered_ids: List[int], limit: int = BATCH_SIZE) -> List[List[int]]:
    """Cut the wanted order into runs whose source IDs only increase.

    A run is forwarded in a single call, and increasing IDs keep their order for
    certain. The runs are sent one after another, so the wanted order is kept."""
    runs: List[List[int]] = []
    current: List[int] = []
    for source_id in ordered_ids:
        if current and (source_id < current[-1] or len(current) >= limit):
            runs.append(current)
            current = []
        current.append(source_id)
    if current:
        runs.append(current)
    return runs


def number_gaps(numbers: List[int]) -> Tuple[List[int], List[int]]:
    """Numbers missing between the smallest and the largest, and numbers used twice."""
    if not numbers:
        return [], []
    counts = Counter(numbers)
    duplicates = sorted(n for n, c in counts.items() if c > 1)
    low, high = min(counts), max(counts)
    missing = [n for n in range(low, high + 1) if n not in counts] if high - low <= MISSING_NUMBERS_SCAN_LIMIT else []
    return missing, duplicates


async def run_mix_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    ids = list(range(session.start_id, session.end_id + 1))
    total = len(ids)
    deliverable: List[Message] = []
    skipped: List[int] = []
    failed: List[int] = []
    notes: List[str] = []
    entries: List[IndexEntry] = []
    current_key: SectionKey = ("package", DEFAULT_PACKAGE, None)
    forwarded_count = 0
    last_edit = 0.0
    index_posted = False
    mirror: Optional[LogMirror] = None

    try:
        source_peer = await fresh_peer(client, session.source_id)
        target_peer = await fresh_peer(client, session.target_id)
        target_chat = await with_retry(lambda: client.get_chat(session.target_id))
        mirror = await LogMirror.open(client, session.source_id, source_peer, title=session.source_title)

        # Phase 1: read the range. A chunk that cannot be read is reported; the rest carries on.
        for offset in range(0, total, BATCH_SIZE):
            if session.cancel:
                break
            chunk_ids = ids[offset: offset + BATCH_SIZE]
            try:
                fetched = await with_retry(lambda: client.get_messages(session.source_id, chunk_ids))
            except Exception as exc:  # noqa: BLE001
                logger.exception("Mix forward could not read %s", chunk_ids[0])
                failed.extend(chunk_ids)
                notes.append(f"read error near {chunk_ids[0]}: {html.escape(str(exc))[:120]}")
                continue
            if not isinstance(fetched, list):
                fetched = [fetched]
            for sid, msg in zip(chunk_ids, fetched):
                if msg is None or msg.empty or msg.service:
                    skipped.append(sid)
                else:
                    deliverable.append(msg)
            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"📖 <b>Reading the range</b>\n\nRead: <code>{min(offset + BATCH_SIZE, total)}/{total}</code>",
                    parse_mode=ParseMode.HTML,
                )

        # Phase 2: arrange by number and forward run by run. A failing run is reported and skipped.
        ordered, numbers, unnumbered = order_by_number(deliverable)
        by_id = {msg.id: msg for msg in ordered}
        runs = split_into_runs([msg.id for msg in ordered])

        for run in runs:
            if session.cancel:
                break
            try:
                mapping, missing = await forward_batch(
                    client, source_peer, target_peer, session.source_id, session.target_id, run
                )
            except Exception as exc:  # noqa: BLE001
                logger.exception("Mix forward run failed near %s", run[0])
                failed.extend(run)
                notes.append(f"run near {run[0]}: {html.escape(str(exc))[:120]}")
                continue
            failed.extend(missing)
            if mirror:
                mirror.add([sid for sid in run if sid in mapping])
            for source_id in run:
                new_id = mapping.get(source_id)
                if new_id is None:
                    continue
                forwarded_count += 1
                current_key = update_entries(entries, current_key, by_id[source_id], new_id)
            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"⏳ <b>Forwarding in number order</b>\n\n"
                    f"Forwarded: <code>{forwarded_count}/{len(ordered)}</code>",
                    parse_mode=ParseMode.HTML,
                )

        if not session.cancel and entries:
            await safe_edit(status, "🗂 Building the index…")
            try:
                await post_index_pages(client, session.target_id, build_index_pages(entries, target_chat))
                index_posted = True
            except Exception as exc:  # noqa: BLE001
                logger.exception("Mix forward index failed")
                notes.append(f"index not posted: {html.escape(str(exc))[:120]}")

        if mirror:
            await mirror.close(done=not session.cancel)
        if not session.cancel:
            await send_done(client, session.target_id)

        missing_numbers, repeated = number_gaps(numbers)
        report = [
            "🛑 <b>Mix forward stopped</b>" if session.cancel else "✅ <b>Mix forward completed</b>",
            "",
            f"Range: <code>{session.start_id} → {session.end_id}</code>",
            f"Forwarded: <code>{forwarded_count}</code> in <code>{len(runs)}</code> calls",
            f"Index entries: <code>{len(entries)}</code> ({'posted' if index_posted else 'not posted'})",
            f"Time taken: <code>{int(time.monotonic() - started)}s</code>",
        ]
        if unnumbered:
            report.append(f"Messages without a number (kept after the previous number): <code>{unnumbered}</code>")
        if missing_numbers:
            report.append(f"\n🔎 Missing numbers:\n<code>{format_ids(missing_numbers)}</code>")
        if repeated:
            report.append(f"\n🔁 Numbers used more than once:\n<code>{format_ids(repeated)}</code>")
        if skipped:
            report.append(f"\nSkipped (deleted/service) IDs:\n<code>{format_ids(skipped)}</code>")
        if failed:
            report.append(f"\n⚠️ Failed IDs:\n<code>{format_ids(failed)}</code>")
        if notes:
            report.append("\n⚠️ Notes:\n" + "\n".join(notes[:5]))
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)

    except Exception as exc:  # noqa: BLE001 - surface any failure to the admin
        logger.exception("Mix forward failed")
        await safe_edit(
            status,
            f"❌ <b>Mix forward failed</b>\n\n<code>{html.escape(str(exc))[:500]}</code>\n\n"
            "Make sure the bot is an admin in both channels.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if mirror:
            await mirror.close(done=False)
        running_jobs.pop(session.job_id, None)


# ---------------------------------------------------------------------------
# Topic forward (/topic_forward): a forum group, one topic at a time
# ---------------------------------------------------------------------------
GENERAL_TOPIC_ID = 1          # the "General" topic of a forum is always topic 1; it is not forwarded
TOPIC_PAGE = 100              # topics requested per call
TOPIC_SEARCH_PAGE = 100       # messages requested per search call


async def list_forum_topics(client: Client, source_id: int) -> List[Tuple[int, str]]:
    """Every topic of the forum group, oldest first, without the General topic.

    Newer Telegram layers moved this call to messages.GetForumTopics; older ones keep it in channels."""
    peer = await fresh_peer(client, source_id)
    found: Dict[int, str] = {}
    offset_date, offset_id, offset_topic = 0, 0, 0
    while True:
        if hasattr(raw.functions.messages, "GetForumTopics"):
            request = raw.functions.messages.GetForumTopics(
                peer=peer,
                offset_date=offset_date,
                offset_id=offset_id,
                offset_topic=offset_topic,
                limit=TOPIC_PAGE,
            )
        else:
            channel = raw.types.InputChannel(channel_id=peer.channel_id, access_hash=peer.access_hash)
            request = raw.functions.channels.GetForumTopics(
                channel=channel,
                offset_date=offset_date,
                offset_id=offset_id,
                offset_topic=offset_topic,
                limit=TOPIC_PAGE,
            )
        result = await with_retry(lambda: client.invoke(request))
        topics = [t for t in getattr(result, "topics", []) if isinstance(t, raw.types.ForumTopic)]
        new = [t for t in topics if t.id not in found]
        for topic in new:
            found[topic.id] = topic.title
        if len(topics) < TOPIC_PAGE or not new:
            break
        last = topics[-1]
        offset_date, offset_id, offset_topic = last.date, last.top_message, last.id
    found.pop(GENERAL_TOPIC_ID, None)
    return sorted(found.items())

async def topic_message_ids(client: Client, source_peer, topic_id: int) -> List[int]:
    """Every message inside one topic, oldest first. Service messages (pins, renames) are left out."""
    found: set = set()
    offset = 0
    while True:
        result = await with_retry(lambda: client.invoke(
            raw.functions.messages.Search(
                peer=source_peer,
                q="",
                filter=raw.types.InputMessagesFilterEmpty(),
                min_date=0,
                max_date=0,
                offset_id=offset,
                add_offset=0,
                limit=TOPIC_SEARCH_PAGE,
                max_id=0,
                min_id=0,
                hash=0,
                top_msg_id=topic_id,
            )
        ))
        page = list(getattr(result, "messages", []))
        if not page:
            break
        lowest = min(m.id for m in page)
        found.update(m.id for m in page if isinstance(m, raw.types.Message))
        if offset and lowest >= offset:   # no progress: stop instead of looping
            break
        offset = lowest
    return sorted(found)


async def run_topic_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    forwarded_count = 0
    pinned = 0
    checked = 0
    failed: List[int] = []
    notes: List[str] = []
    empty_topics: List[str] = []
    last_edit = 0.0
    mirror: Optional[LogMirror] = None

    try:
        try:
            source_peer = await fresh_peer(client, session.source_id)
        except Exception as exc:  # noqa: BLE001
            raise RuntimeError(
                f"the account cannot open the topic group '{session.source_title}'. "
                f"It must be a member of that group. ({exc})"
            ) from exc
        try:
            target_peer = await fresh_peer(client, session.target_id)
        except Exception as exc:  # noqa: BLE001
            raise RuntimeError(
                f"the account cannot open the target '{session.target_title}'. "
                f"It must be an admin there with Post and Pin rights. ({exc})"
            ) from exc
        mirror = await LogMirror.open(client, session.source_id, source_peer, title=session.source_title)
        topics = await list_forum_topics(client, session.source_id)
        if not topics:
            await safe_edit(
                status,
                "⚠️ No topics were found in this group. Check that Topics is turned on and the bot is an admin there.",
            )
            return

        for number, (topic_id, name) in enumerate(topics, 1):
            if session.cancel:
                break
            checked = number
            safe_name = html.escape(name)
            await safe_edit(
                status,
                f"📂 <b>Topic {number}/{len(topics)}</b>: {safe_name}\n\nForwarded: <code>{forwarded_count}</code>",
                parse_mode=ParseMode.HTML,
            )
            try:
                ids = await topic_message_ids(client, source_peer, topic_id)
            except Exception as exc:  # noqa: BLE001
                logger.exception("Could not list topic %s", topic_id)
                notes.append(f"{safe_name}: could not be read ({html.escape(str(exc))[:120]})")
                continue
            if not ids:
                empty_topics.append(safe_name)
                continue

            header = await with_retry(lambda: client.send_message(
                session.target_id, f"<b>{safe_name}</b>",
                parse_mode=ParseMode.HTML, disable_web_page_preview=True,
            ))
            try:
                await with_retry(lambda: client.pin_chat_message(session.target_id, header.id, disable_notification=True))
                pinned += 1
            except Exception as exc:  # noqa: BLE001 - the name is posted even when the pin fails
                notes.append(f"pin failed for {safe_name}: {html.escape(str(exc))[:120]}")

            for start in range(0, len(ids), BATCH_SIZE):
                if session.cancel:
                    break
                chunk = ids[start: start + BATCH_SIZE]
                try:
                    mapping, missing = await forward_batch(
                        client, source_peer, target_peer, session.source_id, session.target_id, chunk
                    )
                except Exception as exc:  # noqa: BLE001
                    logger.exception("Topic chunk failed in %s", topic_id)
                    failed.extend(chunk)
                    notes.append(f"{safe_name}: {html.escape(str(exc))[:120]}")
                    continue
                failed.extend(missing)
                if mirror:
                    mirror.add([sid for sid in chunk if sid in mapping])
                forwarded_count += len(mapping)
                if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                    last_edit = time.monotonic()
                    await safe_edit(
                        status,
                        f"📂 <b>Topic {number}/{len(topics)}</b>: {safe_name}\n\nForwarded: <code>{forwarded_count}</code>",
                        parse_mode=ParseMode.HTML,
                    )

        if mirror:
            await mirror.close(done=not session.cancel)
        if not session.cancel:
            await send_done(client, session.target_id)

        report = [
            "🛑 <b>Topic forward stopped</b>" if session.cancel else "✅ <b>Topic forward completed</b>",
            "",
            f"Topics checked: <code>{checked}/{len(topics)}</code>",
            f"Messages forwarded: <code>{forwarded_count}</code>",
            f"Topic names pinned: <code>{pinned}</code>",
            f"Time taken: <code>{int(time.monotonic() - started)}s</code>",
        ]
        if empty_topics:
            shown = ", ".join(empty_topics[:20]) + (" …" if len(empty_topics) > 20 else "")
            report.append(f"\nTopics with no messages (skipped): {shown}")
        if failed:
            report.append(f"\n⚠️ Failed IDs:\n<code>{format_ids(failed)}</code>")
        if notes:
            report.append("\n⚠️ Notes:\n" + "\n".join(notes[:5]))
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)

    except Exception as exc:  # noqa: BLE001
        logger.exception("Topic forward failed")
        await safe_edit(
            status,
            f"❌ <b>Topic forward failed</b>\n\n<code>{html.escape(str(exc))[:500]}</code>\n\n"
            "Check the account: a member of the topic group, and an admin with Post and Pin rights in the target channel.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if mirror:
            await mirror.close(done=False)
        running_jobs.pop(session.job_id, None)


# ---------------------------------------------------------------------------
# Delete engine
# ---------------------------------------------------------------------------
DELETE_PAUSE = 0.4            # seconds between delete requests (keeps Telegram from rate limiting)
DELETE_SINGLE_LIMIT = 25      # per batch: how many survivors are retried one by one
DELETE_GIVE_UP_AFTER = 3      # stop when this many batches in a row are completely refused


def note_error(errors: Dict[str, int], exc: BaseException) -> None:
    """Count a Telegram error by reason so the final report can explain failures."""
    detail = str(exc).strip().splitlines()[0] if str(exc).strip() else ""
    reason = f"{type(exc).__name__}: {detail}"[:160]
    errors[reason] = errors.get(reason, 0) + 1
    logger.warning("Delete error: %s", reason)


async def delete_chunk(
    client: Client, chat_id: int, ids: List[int], errors: Optional[Dict[str, int]] = None
) -> Tuple[int, List[int]]:
    """Delete up to 100 messages and verify the result.

    Survivors are retried in bulk, then one by one so that Telegram reports the
    exact reason for every message it refuses. One failing request never aborts
    the job. Returns (messages deleted, ids that still exist)."""
    errors = errors if errors is not None else {}
    deleted = 0
    pending = list(ids)

    for _ in range(3):
        delete_failed = False
        try:
            result = await with_retry(lambda: client.delete_messages(chat_id, pending))
            if isinstance(result, int) and not isinstance(result, bool):
                deleted += result
        except Exception as exc:  # noqa: BLE001
            delete_failed = True
            note_error(errors, exc)

        try:
            fetched = await with_retry(lambda: client.get_messages(chat_id, pending))
        except Exception as exc:  # noqa: BLE001
            note_error(errors, exc)
            if not delete_failed:
                return deleted, []          # the delete went through but cannot be verified
            await asyncio.sleep(1)
            continue
        if not isinstance(fetched, list):
            fetched = [fetched]
        pending = [m.id for m in fetched if m is not None and not m.empty]
        if not pending:
            return deleted, []
        await asyncio.sleep(1)

    survivors: List[int] = []
    for position, message_id in enumerate(pending):
        if position >= DELETE_SINGLE_LIMIT:
            survivors.extend(pending[position:])
            break
        try:
            await with_retry(lambda: client.delete_messages(chat_id, message_id))
            check = await with_retry(lambda: client.get_messages(chat_id, message_id))
            if check is not None and not check.empty:
                survivors.append(message_id)
            else:
                deleted += 1
        except Exception as exc:  # noqa: BLE001
            note_error(errors, exc)
            survivors.append(message_id)
    return deleted, survivors


async def run_delete_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    ids = list(range(session.start_id, session.end_id + 1))
    total = len(ids)
    deleted = 0
    remaining: List[int] = []
    errors: Dict[str, int] = {}
    processed = 0
    refused_in_a_row = 0
    gave_up = False
    last_edit = 0.0

    try:
        await client.resolve_peer(session.source_id)  # fail fast if the channel is not accessible

        for offset in range(0, total, BATCH_SIZE):
            if session.cancel:
                break
            chunk_ids = ids[offset: offset + BATCH_SIZE]
            count, left = await delete_chunk(client, session.source_id, chunk_ids, errors)
            deleted += count
            remaining.extend(left)
            processed += len(chunk_ids)

            refused_in_a_row = refused_in_a_row + 1 if (left and count == 0 and len(left) == len(chunk_ids)) else 0
            if refused_in_a_row >= DELETE_GIVE_UP_AFTER:
                gave_up = True
                break

            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"🗑 <b>Deleting in progress</b>\n\n"
                    f"Processed: <code>{processed}/{total}</code>\n"
                    f"Deleted: <code>{deleted}</code>\n"
                    f"Not deleted: <code>{len(remaining)}</code>",
                    parse_mode=ParseMode.HTML,
                )
            await asyncio.sleep(DELETE_PAUSE)

        elapsed = int(time.monotonic() - started)
        if gave_up:
            title = "🛑 <b>Deletion stopped: Telegram refused every message</b>"
        elif session.cancel:
            title = "🛑 <b>Deletion stopped</b>"
        else:
            title = "✅ <b>Deletion completed</b>" if not remaining else "⚠️ <b>Deletion finished with problems</b>"
        report = [
            title,
            "",
            f"Channel: <b>{html.escape(session.source_title)}</b>",
            f"Range: <code>{session.start_id} → {session.end_id}</code>",
            f"Processed: <code>{processed}/{total}</code>",
            f"Deleted: <code>{deleted}</code>",
            f"Time taken: <code>{elapsed}s</code>",
        ]
        if remaining:
            report.append(f"\n⚠️ Not deleted ({len(remaining)}):\n<code>{format_ids(remaining)}</code>")
        if errors:
            top = sorted(errors.items(), key=lambda item: -item[1])[:4]
            report.append("\n<b>Reasons reported by Telegram:</b>")
            report.extend(f"• <code>{html.escape(reason)}</code> ×{count}" for reason, count in top)
            report.append(
                "\nCheck that the bot is an admin of the channel with the <b>Delete messages</b> permission."
            )
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)

    except Exception as exc:  # noqa: BLE001 - surface any failure to the admin
        logger.exception("Delete job failed")
        await safe_edit(
            status,
            f"❌ <b>Deletion failed</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            f"Processed: <code>{processed}/{total}</code>, deleted: <code>{deleted}</code>.\n"
            "Make sure the bot is an admin of that channel with the "
            "<b>Delete messages</b> permission.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        running_jobs.pop(session.job_id, None)


# ---------------------------------------------------------------------------
# Index engine (no forwarding)
# ---------------------------------------------------------------------------
async def run_index_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    ids = list(range(session.start_id, session.end_id + 1))
    total = len(ids)
    entries: List[IndexEntry] = []
    scanned = 0
    skipped = 0
    current_key: SectionKey = ("package", DEFAULT_PACKAGE, None)
    last_edit = 0.0

    try:
        await client.resolve_peer(session.source_id)
        await client.resolve_peer(session.target_id)
        source_chat = await client.get_chat(session.source_id)  # index links point here

        for offset in range(0, total, BATCH_SIZE):
            if session.cancel:
                break
            chunk_ids = ids[offset: offset + BATCH_SIZE]
            fetched = await with_retry(lambda: client.get_messages(session.source_id, chunk_ids))
            if not isinstance(fetched, list):
                fetched = [fetched]

            for msg in fetched:
                if msg is None or msg.empty or msg.service:
                    skipped += 1
                else:
                    current_key = update_entries(entries, current_key, msg, msg.id)

            scanned += len(chunk_ids)
            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"⏳ <b>Reading messages</b>\n\n"
                    f"Processed: <code>{scanned}/{total}</code>\n"
                    f"Index entries: <code>{len(entries)}</code>",
                    parse_mode=ParseMode.HTML,
                )

        index_posted = False
        if not session.cancel and entries:
            await safe_edit(status, "🗂 Building the index…")
            await post_index_pages(
                client, session.target_id, build_index_pages(entries, source_chat)
            )
            index_posted = True

        elapsed = int(time.monotonic() - started)
        report = [
            "🛑 <b>Indexing stopped</b>" if session.cancel else "✅ <b>Indexing completed</b>",
            "",
            f"Channel: <b>{html.escape(session.source_title)}</b>",
            f"Range: <code>{session.start_id} → {session.end_id}</code>",
            f"Index entries: <code>{len(entries)}</code> "
            f"({'posted' if index_posted else 'not posted'})",
            f"Time taken: <code>{elapsed}s</code>",
        ]
        if not entries and not session.cancel:
            report.append("\n⚠️ No messages with a recognised index format were found in this range.")
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)

    except Exception as exc:  # noqa: BLE001 - surface any failure to the admin
        logger.exception("Index job failed")
        await safe_edit(
            status,
            f"❌ <b>Indexing failed</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            "Make sure the bot is an admin of the channel(s).",
            parse_mode=ParseMode.HTML,
        )
    finally:
        running_jobs.pop(session.job_id, None)


# ---------------------------------------------------------------------------
# Live engine
# ---------------------------------------------------------------------------
def live_panel_markup(task: LiveTask) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ Forward Complete", callback_data=f"live:ask_complete:{task.task_id}")],
        [InlineKeyboardButton("⏹ Stop", callback_data=f"live:ask_stop:{task.task_id}")],
    ])


def live_panel_text(task: LiveTask, note: str = "") -> str:
    return (
        f"🔴 <b>Live forwarding</b> <code>#{task.task_id}</code>\n\n"
        f"Source: <b>{html.escape(task.source_title)}</b>\n"
        f"Target: <b>{html.escape(task.target_title)}</b>\n"
        f"Forwarded: <code>{task.forwarded}</code>\n"
        f"Last source ID handled: <code>{task.next_id - 1}</code>\n"
        f"Index entries: <code>{len(task.entries)}</code>\n\n"
        "New posts are forwarded as they arrive. When the source has finished, "
        "tap <b>Forward Complete</b> to build the index." + note
    )


async def persist_live_task(task: LiveTask) -> None:
    try:
        await live_col.replace_one({"_id": task.task_id}, task.to_doc(), upsert=True)
    except Exception:  # noqa: BLE001 - a database hiccup must not stop forwarding
        logger.exception("Could not save live task state")


async def forget_live_task(task_id: str) -> None:
    paused_docs.pop(task_id, None)
    try:
        await live_col.delete_one({"_id": task_id})
    except Exception:  # noqa: BLE001
        logger.exception("Could not delete live task state")


async def live_step(client: Client, task: LiveTask, source_peer, target_peer) -> bool:
    """Forward every message currently available after task.next_id (up to 100).

    Returns True when progress was made, False when there is nothing new yet."""
    ids = list(range(task.next_id, task.next_id + BATCH_SIZE))
    fetched = await with_retry(lambda: client.get_messages(task.source_id, ids))
    if not isinstance(fetched, list):
        fetched = [fetched]
    present = [m for m in fetched if m is not None and not m.empty]

    if not present:
        if task.latest_seen >= ids[-1]:
            task.next_id = ids[-1] + 1   # a long run of deleted IDs: jump over it
            return True
        return False

    deliverable = [m for m in present if not m.service]
    if deliverable:
        mapping, missing = await forward_batch(
            client, source_peer, target_peer,
            task.source_id, task.target_id,
            [m.id for m in deliverable],
        )
        task.failed.extend(missing)
        if task.mirror:
            task.mirror.add([m.id for m in deliverable if m.id in mapping])
        for msg in deliverable:
            new_id = mapping.get(msg.id)
            if new_id is None:
                continue
            task.forwarded += 1
            task.current_key = update_entries(task.entries, task.current_key, msg, new_id)

    task.next_id = max(m.id for m in present) + 1
    return True


async def run_live_task(client: Client, task: LiveTask) -> None:
    last_edit = 0.0
    try:
        source_peer = await client.resolve_peer(task.source_id)
        target_peer = await client.resolve_peer(task.target_id)
        target_chat = await client.get_chat(task.target_id)
        # A task resumed after a restart must not pin a second time.
        task.mirror = await LogMirror.open(
            client, task.source_id, source_peer, pin_first=task.forwarded == 0,
            title=task.source_title, task_id=task.task_id,
        )

        while not task.stop:
            task.wake.clear()
            if await live_step(client, task, source_peer, target_peer):
                await persist_live_task(task)
                finishing = task.complete or task.stop
                if not finishing and time.monotonic() - last_edit >= LIVE_PANEL_INTERVAL:
                    last_edit = time.monotonic()
                    await safe_edit(
                        task.status, live_panel_text(task),
                        parse_mode=ParseMode.HTML, reply_markup=live_panel_markup(task),
                    )
                continue
            if task.complete:
                break  # everything available has been forwarded
            try:
                await asyncio.wait_for(task.wake.wait(), LIVE_POLL_SECONDS)
            except asyncio.TimeoutError:
                pass

        index_posted = False
        if not task.stop and task.entries:
            await post_index_pages(
                client, task.target_id, build_index_pages(task.entries, target_chat)
            )
            index_posted = True

        if task.mirror:
            await task.mirror.close(done=not task.stop)
        if not task.stop:
            await send_done(client, task.target_id)

        report = [
            "🛑 <b>Live forwarding stopped</b>" if task.stop else "✅ <b>Live forwarding completed</b>",
            "",
            f"Source: <b>{html.escape(task.source_title)}</b>",
            f"Target: <b>{html.escape(task.target_title)}</b>",
            f"Forwarded: <code>{task.forwarded}</code>",
            f"Index entries: <code>{len(task.entries)}</code> "
            f"({'posted' if index_posted else 'not posted'})",
        ]
        if task.failed:
            report.append(f"\n⚠️ Failed IDs:\n<code>{format_ids(task.failed)}</code>")
        await safe_edit(task.status, "\n".join(report), parse_mode=ParseMode.HTML)
        await forget_live_task(task.task_id)

    except Exception as exc:  # noqa: BLE001 - keep the saved state so the task can be resumed
        logger.exception("Live task failed")
        await persist_live_task(task)
        paused_docs[task.task_id] = task.to_doc()
        await safe_edit(
            task.status,
            f"❌ <b>Live forwarding paused</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            "Make sure the bot is an admin in both channels, then send /live and tap "
            "<b>Resume</b>. Nothing forwarded so far is lost.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if task.mirror:
            await task.mirror.close(done=False)
        if live_tasks.get(task.task_id) is task:
            live_tasks.pop(task.task_id, None)


async def start_live_task(client: Client, task: LiveTask, status: Message) -> None:
    task.status = status
    live_tasks[task.task_id] = task
    await persist_live_task(task)
    runner = asyncio.create_task(run_live_task(client, task))
    background_tasks.add(runner)
    runner.add_done_callback(background_tasks.discard)


async def resume_live_tasks(client: Client) -> None:
    """Called once at startup: pick up live tasks that were running before a restart."""
    async for doc in live_col.find():
        task = LiveTask.from_doc(doc)
        task_client = account_client(client, task.use_account)
        try:
            await task_client.resolve_peer(task.source_id)
            await task_client.resolve_peer(task.target_id)
            await task_client.get_chat(task.target_id)
        except Exception as exc:  # noqa: BLE001
            logger.warning("Could not resume live task of %s: %s", task.admin_id, exc)
            paused_docs[task.task_id] = doc
            try:
                await app.send_message(
                    task.admin_id,
                    "♻️ <b>Live forwarding paused</b>\n\n"
                    "The bot restarted and lost access to the channels. Send /live and tap "
                    "<b>Resume</b>; you will only need to forward (or send the link of) one message from each channel. "
                    "Nothing forwarded so far is lost.",
                    parse_mode=ParseMode.HTML,
                )
            except RPCError:
                pass
            continue
        try:
            status = await app.send_message(
                task.admin_id,
                live_panel_text(task, "\n\n♻️ Resumed after a bot restart."),
                parse_mode=ParseMode.HTML,
                reply_markup=live_panel_markup(task),
            )
        except RPCError:
            continue
        await start_live_task(task_client, task, status)


# ---------------------------------------------------------------------------
# TXT engine (/txt_checker and /txt_update)
# ---------------------------------------------------------------------------
# A TXT line looks like:  (Topic) (Subfolder) Title: https://link
TXT_LINE_RE = re.compile(
    r"^((?:\([^()]*(?:\([^()]*\)[^()]*)*\)\s*)*)(.*?):\s*(https?://\S+)\s*$"
)
TXT_GROUP_RE = re.compile(r"\(([^()]*(?:\([^()]*\)[^()]*)*)\)")
EXTENSION_RE = re.compile(r"\.(mp4|mkv|avi|mov|webm|m3u8|pdf|zip)\s*$", re.IGNORECASE)
NEAR_MATCH_THRESHOLD = 0.88
NEAR_MATCH_MAX_COMPARISONS = 400_000
REPORT_LIST_LIMIT = 10

ItemKey = Tuple[str, str]  # (comparable topic, comparable title)


@dataclass
class TxtRow:
    line_no: int
    raw: str                  # the original line, written back unchanged
    key: Optional[ItemKey]    # None when the line does not follow the expected format
    title: str


def match_text(value: str, drop_extension: bool = False) -> str:
    """Comparable form of a name: letters, digits and marks only, lower case,
    single spaces. Emoji, punctuation and file extensions do not matter."""
    value = normalize_line(value).strip()
    if drop_extension:
        value = EXTENSION_RE.sub("", value)
    folded = "".join(ch if unicodedata.category(ch)[0] in "LNM" else " " for ch in value)
    return " ".join(folded.lower().split())


def decode_txt(data: bytes) -> str:
    try:
        return data.decode("utf-8-sig")
    except UnicodeDecodeError:
        return data.decode("utf-8", errors="replace")


def parse_txt(text: str) -> List[TxtRow]:
    rows: List[TxtRow] = []
    for number, line in enumerate(text.splitlines(), start=1):
        if not line.strip():
            continue
        match = TXT_LINE_RE.match(line)
        if not match:
            rows.append(TxtRow(number, line, None, ""))
            continue
        groups = TXT_GROUP_RE.findall(match.group(1))
        topic = groups[0] if groups else ""
        title = match.group(2).strip()
        rows.append(TxtRow(number, line, (match_text(topic), match_text(title, True)), title))
    return rows


def parse_channel_item(text: str) -> Optional[Tuple[str, str]]:
    """Read the Topic and Title lines of a channel caption: returns (topic, title)."""
    title = topic = None
    for line in (text or "").splitlines():
        line = normalize_line(line)
        if title is None and (match := TITLE_RE.match(line)):
            title = clean_value(match.group(1))
        elif topic is None and (match := TOPIC_ONLY_RE.match(line)):
            topic = clean_value(match.group(1))
    return (topic or "", title) if title else None


def split_rows(rows: List[TxtRow], known: Counter) -> Tuple[List[TxtRow], List[TxtRow], Counter]:
    """Split TXT rows into (new, already known, known items never seen in the TXT).

    Duplicates are matched by count: if an item is known once but appears twice
    in the TXT, the first one is treated as known and the second as new."""
    remaining = Counter(known)
    kept: List[TxtRow] = []
    removed: List[TxtRow] = []
    for row in rows:
        if row.key is not None and remaining[row.key] > 0:
            remaining[row.key] -= 1
            removed.append(row)
        else:
            kept.append(row)
    return kept, removed, +remaining  # unary plus drops zero counts


def find_near_matches(
    kept: List[TxtRow], leftover: Counter, labels: Dict[ItemKey, str]
) -> List[Tuple[str, str]]:
    """Pair leftover channel items with kept TXT rows whose names are almost equal.

    Names with different numbers (Lecture 1 / Lecture 11) never count as similar."""
    if len(leftover) * max(len(kept), 1) > NEAR_MATCH_MAX_COMPARISONS:
        return []
    pairs: List[Tuple[str, str]] = []
    for key in leftover:
        topic_key, title_key = key
        matcher = difflib.SequenceMatcher(None, "", title_key)
        digits = re.findall(r"\d+", title_key)
        best: Optional[Tuple[float, TxtRow]] = None
        for row in kept:
            if row.key is None or row.key[0] != topic_key or re.findall(r"\d+", row.key[1]) != digits:
                continue
            matcher.set_seq1(row.key[1])
            if matcher.real_quick_ratio() < NEAR_MATCH_THRESHOLD or matcher.quick_ratio() < NEAR_MATCH_THRESHOLD:
                continue
            ratio = matcher.ratio()
            if ratio >= NEAR_MATCH_THRESHOLD and (best is None or ratio > best[0]):
                best = (ratio, row)
        if best:
            pairs.append((best[1].title, labels[key]))
    return pairs


def shorten(value: str, limit: int = 60) -> str:
    return value if len(value) <= limit else value[: limit - 1] + "…"


def code_list(items: List[str]) -> str:
    shown = "\n".join(f"• <code>{html.escape(shorten(item))}</code>" for item in items[:REPORT_LIST_LIMIT])
    extra = f"\n… and {len(items) - REPORT_LIST_LIMIT} more" if len(items) > REPORT_LIST_LIMIT else ""
    return shown + extra


async def send_txt_result(client: Client, chat_id: int, rows: List[TxtRow], source_name: str) -> None:
    """Send the remaining lines back as a new TXT file."""
    stem = os.path.splitext(os.path.basename(source_name))[0] or "links"
    caption = f"New links only: {len(rows)}"
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "result.txt")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("\n".join(row.raw for row in rows) + "\n")
        await with_retry(
            lambda: client.send_document(chat_id, path, caption=caption, file_name=f"{stem}_NEW.txt")
        )


async def run_txt_checker(client: Client, admin_id: int, session: Session, status: Message) -> None:
    """Read the titles of the videos/PDFs in a channel range and remove them from the TXT."""
    ids = list(range(session.start_id, session.end_id + 1))
    total = len(ids)
    uploaded: Counter = Counter()
    labels: Dict[ItemKey, str] = {}
    items_read = 0
    without_title = 0
    scanned = 0
    last_edit = 0.0

    try:
        await client.resolve_peer(session.source_id)
        for offset in range(0, total, BATCH_SIZE):
            if session.cancel:
                break
            chunk_ids = ids[offset: offset + BATCH_SIZE]
            fetched = await with_retry(lambda: client.get_messages(session.source_id, chunk_ids))
            if not isinstance(fetched, list):
                fetched = [fetched]
            for msg in fetched:
                if msg is None or msg.empty or msg.service or not (msg.video or msg.document):
                    continue
                parsed = parse_channel_item(msg.caption or "")
                if parsed is None:
                    without_title += 1
                    continue
                topic, title = parsed
                key = (match_text(topic), match_text(title, True))
                uploaded[key] += 1
                labels.setdefault(key, title)
                items_read += 1

            scanned += len(chunk_ids)
            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"⏳ <b>Reading the channel</b>\n\n"
                    f"Processed: <code>{scanned}/{total}</code>\n"
                    f"Items found: <code>{items_read}</code>",
                    parse_mode=ParseMode.HTML,
                )

        if session.cancel:
            await safe_edit(status, "🛑 <b>TXT check stopped</b>", parse_mode=ParseMode.HTML)
            return

        rows = parse_txt(session.txt_text or "")
        kept, removed, leftover = split_rows(rows, uploaded)
        near = find_near_matches(kept, leftover, labels)
        unreadable = sum(1 for row in rows if row.key is None)

        report = [
            "✅ <b>TXT check completed</b>",
            "",
            f"Channel: <b>{html.escape(session.source_title)}</b>",
            f"Range: <code>{session.start_id} → {session.end_id}</code>",
            f"Channel items read: <code>{items_read}</code>",
            f"TXT lines: <code>{len(rows)}</code>",
            f"Already uploaded (removed): <code>{len(removed)}</code>",
            f"New links (kept): <code>{len(kept)}</code>",
        ]
        if unreadable:
            report.append(f"Unreadable TXT lines (kept as new): <code>{unreadable}</code>")
        if without_title:
            report.append(f"Channel items without a Title line: <code>{without_title}</code>")
        if leftover:
            names = [labels[key] for key in leftover]
            report.append(f"\nChannel items not found in the TXT: <code>{sum(leftover.values())}</code>\n{code_list(names)}")
        if near:
            report.append(
                "\n⚠️ Possible matches (kept in the new TXT):\n"
                + code_list([f"{txt_title}  ≈  {channel_title}" for txt_title, channel_title in near])
            )
        if not kept:
            report.append("\nNo new links: everything in the TXT is already uploaded.")
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)
        if kept:
            await send_txt_result(client, admin_id, kept, session.txt_name)

    except Exception as exc:  # noqa: BLE001 - surface any failure to the admin
        logger.exception("TXT check failed")
        await safe_edit(
            status,
            f"❌ <b>TXT check failed</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            "Make sure the bot is an admin of the channel.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        running_jobs.pop(session.job_id, None)


async def run_txt_update(client: Client, message: Message, session: Session, new_text: str, new_name: str) -> None:
    """Compare an old and a new TXT and send back only the links that are new."""
    old_rows = parse_txt(session.txt_text or "")
    new_rows = parse_txt(new_text)
    known = Counter(row.key for row in old_rows if row.key is not None)
    kept, removed, leftover = split_rows(new_rows, known)
    unreadable = sum(1 for row in new_rows if row.key is None)

    report = [
        "✅ <b>TXT update completed</b>",
        "",
        f"Old TXT lines: <code>{len(old_rows)}</code>",
        f"New TXT lines: <code>{len(new_rows)}</code>",
        f"Already in the old TXT (removed): <code>{len(removed)}</code>",
        f"New links (kept): <code>{len(kept)}</code>",
    ]
    if unreadable:
        report.append(f"Unreadable lines in the new TXT (kept as new): <code>{unreadable}</code>")
    if leftover:
        report.append(f"Old TXT items missing from the new TXT: <code>{sum(leftover.values())}</code>")
    if not kept:
        report.append("\nNo new links: the new TXT has nothing beyond the old one.")
    await message.reply_text("\n".join(report), parse_mode=ParseMode.HTML)
    if kept:
        await send_txt_result(client, message.from_user.id, kept, new_name)


def merge_txt_files(first_text: str, second_text: str) -> Tuple[str, int, int]:
    """Join two TXT files line by line. Every line is kept exactly as it was written."""
    first_lines = first_text.splitlines()
    second_lines = second_text.splitlines()
    # Drop only blank lines at the very end of each file so the two parts join cleanly.
    for lines in (first_lines, second_lines):
        while lines and not lines[-1].strip():
            lines.pop()
    merged = "\n".join(first_lines + second_lines) + "\n"
    count_first = sum(1 for line in first_lines if line.strip())
    count_second = sum(1 for line in second_lines if line.strip())
    return merged, count_first, count_second


def merge_many_txt(texts: list) -> Tuple[str, list]:
    """Join any number of TXT texts in order. Returns (merged text, line count per file)."""
    parts, counts = [], []
    for text in texts:
        lines = text.splitlines()
        while lines and not lines[-1].strip():   # trailing blank lines only, so files join cleanly
            lines.pop()
        counts.append(sum(1 for line in lines if line.strip()))
        parts.extend(lines)
    return "\n".join(parts) + "\n", counts


def merge_panel_markup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ Done", callback_data="txtm:done")],
        [InlineKeyboardButton("✖️ Cancel", callback_data="txtm:cancel")],
    ])


async def run_txt_merge(client: Client, user_id: int, session: Session) -> None:
    """Send one TXT that holds every received file, in the order they were sent."""
    merged, counts = merge_many_txt([text for _, text in session.txt_parts])
    file_name = session.txt_parts[0][0] or "merged.txt"
    if not file_name.lower().endswith(".txt"):
        file_name += ".txt"
    total = sum(counts)
    lines = "\n".join(f"File {i}: <code>{c}</code> lines" for i, c in enumerate(counts, start=1))
    await client.send_message(
        user_id,
        "✅ <b>TXT files connected</b>\n\n" + lines + f"\nTotal: <code>{total}</code> lines",
        parse_mode=ParseMode.HTML,
    )
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "merged.txt")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write(merged)
        await with_retry(
            lambda: client.send_document(
                user_id, path, caption=f"Merged TXT: {total} lines", file_name=file_name
            )
        )


# ---------------------------------------------------------------------------
# Daily schedule engine (/daily_schedule)
# ---------------------------------------------------------------------------
SCHEDULE_TZ = ZoneInfo(SCHEDULE_TIMEZONE)
TZ_LABEL = "IST" if SCHEDULE_TIMEZONE == "Asia/Kolkata" else SCHEDULE_TIMEZONE
CLOCK_RE = re.compile(r"^\s*(\d{1,2})(?:[:.](\d{2}))?\s*([ap]m)?\s*$", re.IGNORECASE)
running_schedules: set = set()  # schedule IDs being posted right now


def parse_clock(text: str) -> Optional[Tuple[int, int]]:
    """Parse "09:00", "9.30", "9 pm" or "9:30 AM" into (hour, minute)."""
    match = CLOCK_RE.match(text or "")
    if not match:
        return None
    hour, minute = int(match.group(1)), int(match.group(2) or 0)
    meridiem = (match.group(3) or "").lower()
    if meridiem:
        if not 1 <= hour <= 12:
            return None
        hour = hour % 12 + (12 if meridiem == "pm" else 0)
    if hour > 23 or minute > 59:
        return None
    return hour, minute


def utcnow() -> datetime:
    """Current UTC time as a naive datetime (the form MongoDB stores)."""
    return datetime.now(timezone.utc).replace(tzinfo=None)


def next_occurrence(hour: int, minute: int, after: datetime) -> datetime:
    """The next time the local clock shows hour:minute after the given UTC moment."""
    local_after = after.replace(tzinfo=timezone.utc).astimezone(SCHEDULE_TZ)
    candidate = local_after.replace(hour=hour, minute=minute, second=0, microsecond=0)
    if candidate <= local_after:
        candidate += timedelta(days=1)
    return candidate.astimezone(timezone.utc).replace(tzinfo=None)


def format_local(moment: Optional[datetime]) -> str:
    if moment is None:
        return "-"
    local = moment.replace(tzinfo=timezone.utc).astimezone(SCHEDULE_TZ)
    return local.strftime("%d %b, %I:%M %p") + f" {TZ_LABEL}"


def describe_source(message: Message) -> str:
    """A short label for the scheduled message, shown in lists."""
    snippet = clean_value(message.text or message.caption or "")[:40]
    if message.video:
        kind = "🎬 Video"
    elif message.document:
        kind = "📄 " + (getattr(message.document, "file_name", None) or "Document")
    elif message.photo:
        kind = "🖼 Photo"
    else:
        kind = ""
    return (f"{kind} {snippet}".strip() or "Message")[:50]


async def owner_channels(owner: int) -> List[dict]:
    items = await channels_col.find({"owner": owner}).to_list(None)
    return sorted(items, key=lambda item: item["title"].lower())


async def owner_schedules(owner: int) -> List[dict]:
    items = await schedules_col.find({"owner": owner}).to_list(None)
    return sorted(items, key=lambda item: (item["hour"], item["minute"], item["_id"]))


async def get_schedule(schedule_id: str, owner: int) -> Optional[dict]:
    doc = await schedules_col.find_one({"_id": schedule_id})
    return doc if doc and doc["owner"] == owner else None


async def post_to_channel(client: Client, doc: dict, channel_id: int) -> int:
    """Delete the previous post in a channel (if any) and post the message again."""
    old_id = doc.get("posted", {}).get(str(channel_id))
    if old_id:
        try:
            await with_retry(lambda: client.delete_messages(channel_id, old_id))
        except RPCError as exc:  # already deleted by hand, or no permission
            logger.warning("Could not delete the old post in %s: %s", channel_id, exc)
    sent = await with_retry(
        lambda: client.copy_message(
            channel_id, doc["source_chat"], doc["source_msg_id"],
            disable_notification=bool(doc.get("silent")),
        )
    )
    return sent.id


async def execute_schedule(client: Client, doc: dict) -> Tuple[Dict[str, int], List[Tuple[int, str]]]:
    """Run one schedule: every channel gets a fresh post. Returns (new posts, failures)."""
    posted: Dict[str, int] = {}
    failures: List[Tuple[int, str]] = []
    gate = asyncio.Semaphore(SCHEDULE_CONCURRENCY)

    async def one(channel_id: int) -> None:
        async with gate:
            try:
                posted[str(channel_id)] = await post_to_channel(client, doc, channel_id)
            except Exception as exc:  # noqa: BLE001 - one channel must not stop the others
                logger.warning("Schedule %s failed in %s: %s", doc["_id"], channel_id, exc)
                failures.append((channel_id, type(exc).__name__))

    await asyncio.gather(*(one(channel_id) for channel_id in doc["channel_ids"]))
    return posted, failures


async def remove_posts(client: Client, doc: dict) -> int:
    """Delete the posts a schedule currently has in its channels."""
    removed = 0
    for channel_id, message_id in doc.get("posted", {}).items():
        try:
            await with_retry(lambda: client.delete_messages(int(channel_id), message_id))
            removed += 1
        except RPCError as exc:
            logger.warning("Could not remove the post in %s: %s", channel_id, exc)
    return removed


async def run_scheduled_post(client: Client, schedule_id: str, manual: bool = False) -> bool:
    """Post a schedule now. Scheduled runs also move next_run to the next day."""
    if schedule_id in running_schedules:
        return False
    running_schedules.add(schedule_id)
    try:
        doc = await schedules_col.find_one({"_id": schedule_id})
        if not doc or (not manual and not doc["active"]):
            return False
        posted, failures = await execute_schedule(client, doc)
        update = {
            "posted": posted,
            "last_run": utcnow(),
            "last_ok": len(posted),
            "last_total": len(doc["channel_ids"]),
        }
        if not manual:
            update["next_run"] = next_occurrence(doc["hour"], doc["minute"], utcnow())
        await schedules_col.update_one({"_id": schedule_id}, {"$set": update})

        if failures:
            titles = {c["chat_id"]: c["title"] for c in await owner_channels(doc["owner"])}
            lines = [f"• {html.escape(titles.get(cid, str(cid)))}: <code>{reason}</code>" for cid, reason in failures]
            hint = ""
            if len(failures) == len(doc["channel_ids"]):
                hint = "\n\nIf every channel fails, the scheduled message may have been deleted from your chat with the bot."
            try:
                await client.send_message(
                    doc["owner"],
                    f"⚠️ <b>Schedule <code>#{schedule_id}</code></b> posted to "
                    f"{len(posted)}/{len(doc['channel_ids'])} channels.\n\nFailed:\n" + "\n".join(lines) + hint,
                    parse_mode=ParseMode.HTML,
                )
            except RPCError:
                pass
        return True
    except Exception:  # noqa: BLE001
        logger.exception("Scheduled post %s failed", schedule_id)
        return False
    finally:
        running_schedules.discard(schedule_id)


async def scheduler_tick(client: Client) -> None:
    """Start every active schedule whose time has come (also catches up after a restart)."""
    async for doc in schedules_col.find({"active": True, "next_run": {"$lte": utcnow()}}):
        if doc["_id"] in running_schedules:
            continue
        task = asyncio.create_task(run_scheduled_post(client, doc["_id"]))
        background_tasks.add(task)
        task.add_done_callback(background_tasks.discard)


async def scheduler_loop(client: Client) -> None:
    while True:
        try:
            await scheduler_tick(client)
        except Exception:  # noqa: BLE001 - the loop must survive any failure
            logger.exception("Scheduler tick failed")
        await asyncio.sleep(SCHEDULER_TICK_SECONDS)


# ----- screens (shared look: heading, divider, status badges, a Back button everywhere) ------
DIVIDER = "━━━━━━━━━━━━━━━━━━"
Reply = Callable[[str, Optional[InlineKeyboardMarkup]], Awaitable]
quick_sends: Dict[str, dict] = {}  # recent quick sends, kept so they can be undone


def heading(icon: str, name: str, note: str = "") -> str:
    text = f"<b>{icon}  {name}</b>" + (f"  <code>{note}</code>" if note else "")
    return f"{text}\n{DIVIDER}"


def btn(text: str, data: str) -> InlineKeyboardButton:
    return InlineKeyboardButton(text, callback_data=data)


def reply_via(message: Message) -> Reply:
    """Answer with a new message."""
    async def send(text: str, markup: Optional[InlineKeyboardMarkup] = None):
        return await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
    return send


def edit_via(message: Message) -> Reply:
    """Answer by editing an existing message."""
    async def send(text: str, markup: Optional[InlineKeyboardMarkup] = None):
        await safe_edit(message, text, parse_mode=ParseMode.HTML, reply_markup=markup)
    return send


def names_of(channel_ids, titles: Dict[int, str], limit: int = 10) -> str:
    names = [html.escape(titles.get(cid, str(cid))) for cid in channel_ids]
    return ", ".join(names[:limit]) + (f" … +{len(names) - limit}" if len(names) > limit else "")


async def menu_screen(owner: int) -> Tuple[str, InlineKeyboardMarkup]:
    channels = await owner_channels(owner)
    schedules = await owner_schedules(owner)
    active = [item for item in schedules if item["active"]]
    upcoming = min((item["next_run"] for item in active), default=None)
    text = (
        heading("📅", "SCHEDULE HUB") + "\n"
        f"📡  Channels        <code>{len(channels)}</code>\n"
        f"🗓  Schedules       <code>{len(schedules)}</code>  ({len(active)} active)\n"
        f"⏭  Next post       <code>{format_local(upcoming)}</code>\n"
        f"{DIVIDER}\n"
        "<i>Daily schedules delete the previous post and publish the message again every "
        "24 hours. Quick send publishes once, right now.</i>"
    )
    return text, InlineKeyboardMarkup([
        [btn("📡 Channels", "ds:channels"), btn("➕ New schedule", "ds:new")],
        [btn("📋 Scheduled messages", "ds:list")],
        [btn("⚡ Quick send", "ds:quick")],
    ])


async def channels_screen(owner: int) -> Tuple[str, InlineKeyboardMarkup]:
    channels = await owner_channels(owner)
    lines = [heading("📡", "YOUR CHANNELS", str(len(channels)))]
    lines += [f"•  {html.escape(c['title'])}" for c in channels] or ["<i>No channels yet.</i>"]
    rows = [[btn("➕ Add channel", "ds:addch")]]
    rows += [[btn(f"🗑 Remove · {c['title'][:28]}", f"ds:rmch:{c['chat_id']}")] for c in channels]
    rows.append([btn("⬅ Back", "ds:menu")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)


async def list_screen(owner: int) -> Tuple[str, InlineKeyboardMarkup]:
    schedules = await owner_schedules(owner)
    lines = [heading("📋", "SCHEDULED MESSAGES", str(len(schedules)))]
    rows = []
    for number, item in enumerate(schedules, start=1):
        state = "✅" if item["active"] else "⏸"
        lines.append(
            f"<b>{number}.</b> {state} <code>{item['hour']:02d}:{item['minute']:02d}</code> · "
            f"{len(item['channel_ids'])} channel{'s' if len(item['channel_ids']) != 1 else ''}\n"
            f"      <i>{html.escape(item['preview'])}</i>"
        )
        rows.append([btn(f"{number} ▸ {item['hour']:02d}:{item['minute']:02d} · {item['preview'][:24]}", f"ds:view:{item['_id']}")])
    if not schedules:
        lines.append("<i>No scheduled messages yet.</i>")
    else:
        lines.append(f"{DIVIDER}\n<i>Tap a message to view, edit, re-time, stop or delete it.</i>")
    rows.append([btn("➕ New schedule", "ds:new"), btn("⚡ Quick send", "ds:quick")])
    rows.append([btn("⬅ Back", "ds:menu")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)


async def detail_screen(owner: int, schedule_id: str) -> Tuple[str, InlineKeyboardMarkup]:
    doc = await get_schedule(schedule_id, owner)
    if not doc:
        return "This schedule no longer exists.", InlineKeyboardMarkup([[btn("⬅ Back", "ds:list")]])
    titles = {c["chat_id"]: c["title"] for c in await owner_channels(owner)}
    last = "-"
    if doc.get("last_run"):
        last = f"{format_local(doc['last_run'])} · {doc.get('last_ok', 0)}/{doc.get('last_total', 0)} posted"
    text = (
        heading("🗓", "SCHEDULE", f"#{doc['_id']}") + "\n"
        f"✉️  Message     <i>{html.escape(doc['preview'])}</i>\n"
        f"🕒  Time          <code>{doc['hour']:02d}:{doc['minute']:02d}</code> {TZ_LABEL}, every day\n"
        f"📡  Channels   ({len(doc['channel_ids'])}) {names_of(doc['channel_ids'], titles)}\n"
        f"🔔  Alerts        {'🔕 silent' if doc.get('silent') else '🔔 on'}\n"
        f"📌  Status        {'✅ Active' if doc['active'] else '⏸ Stopped'}\n"
        f"⏭  Next run     {format_local(doc['next_run']) if doc['active'] else '-'}\n"
        f"✔️  Last run      {last}"
    )
    toggle = btn("⏸ Stop", f"ds:stop:{schedule_id}") if doc["active"] else btn("▶ Resume", f"ds:resume:{schedule_id}")
    return text, InlineKeyboardMarkup([
        [btn("👁 View message", f"ds:viewmsg:{schedule_id}"), btn("✏️ Edit message", f"ds:edit:{schedule_id}")],
        [btn("🕒 Change time", f"ds:time:{schedule_id}"), btn("📡 Channels", f"ds:chs:{schedule_id}")],
        [btn("🚀 Post now", f"ds:now:{schedule_id}"), toggle],
        [btn("🗑 Delete schedule", f"ds:del:{schedule_id}")],
        [btn("⬅ Back", "ds:list")],
    ])


def selection_markup(
    channels: List[dict], selected: set, done_label: str,
    prefix: str = "ds", cancel_label: str = "✖ Cancel", cancel_data: str = "ds:cancel",
) -> InlineKeyboardMarkup:
    rows = [
        [btn(("✅ " if c["chat_id"] in selected else "⬜ ") + c["title"][:30], f"{prefix}:tg:{c['chat_id']}")]
        for c in channels
    ]
    rows.append([btn("☑ Select all" if len(selected) < len(channels) else "⬜ Clear all", f"{prefix}:all")])
    rows.append([btn(done_label, f"{prefix}:seldone"), btn(cancel_label, cancel_data)])
    return InlineKeyboardMarkup(rows)


def confirm_screen(data: dict, channel_titles: List[str]) -> Tuple[str, InlineKeyboardMarkup]:
    shown = ", ".join(html.escape(t) for t in channel_titles[:10]) + (
        f" … +{len(channel_titles) - 10}" if len(channel_titles) > 10 else "")
    text = (
        heading("📋", "CONFIRM SCHEDULE") + "\n"
        f"✉️  Message     <i>{html.escape(data['preview'])}</i>\n"
        f"📡  Channels   ({len(channel_titles)}) {shown}\n"
        f"🕒  Time          <code>{data['hour']:02d}:{data['minute']:02d}</code> {TZ_LABEL}, every day\n"
        f"🔔  Alerts        {'🔕 silent' if data.get('silent') else '🔔 on'}"
    )
    return text, InlineKeyboardMarkup([
        [btn("🔔 Switch to normal" if data.get("silent") else "🔕 Switch to silent", "ds:silent")],
        [btn("✅ Create", "ds:create"), btn("🚀 Create & post now", "ds:createnow")],
        [btn("✖ Cancel", "ds:cancel")],
    ])


def quick_confirm_screen(data: dict, channels: List[dict]) -> Tuple[str, InlineKeyboardMarkup]:
    titles = {c["chat_id"]: c["title"] for c in channels}
    selected = sorted(data["selected"])
    everyone = len(selected) == len(channels)
    text = (
        heading("⚡", "QUICK SEND") + "\n"
        f"✉️  Message     <i>{html.escape(data['preview'])}</i>\n"
        f"📡  Channels   {'all ' if everyone else ''}({len(selected)}/{len(channels)}) {names_of(selected, titles)}\n"
        f"🔔  Alerts        {'🔕 silent' if data.get('silent') else '🔔 on'}\n"
        f"{DIVIDER}\n"
        "<i>The message is published once, right now. Nothing is scheduled.</i>"
    )
    send_label = f"🚀 Send to {'all ' if everyone else ''}{len(selected)} channel{'s' if len(selected) != 1 else ''}"
    return text, InlineKeyboardMarkup([
        [btn(send_label, "qs:send")],
        [btn("📡 Choose channels", "qs:choose"), btn("✏️ Edit message", "qs:edit")],
        [btn("🔔 Switch to normal" if data.get("silent") else "🔕 Switch to silent", "qs:silent")],
        [btn("✖ Cancel", "qs:cancel")],
    ])


ADD_CHANNEL_PROMPT = (
    heading("📡", "ADD CHANNELS") + "\n"
    "Add each channel in one of these ways:\n"
    "•  <b>Forward</b> any message from the channel\n"
    "•  Send the <b>link of any message</b> from it, e.g. <code>t.me/c/123456789/45</code>\n"
    "•  Send the <b>channel link</b> or <code>@username</code> (public channels)\n\n"
    "You can send several links in one message. The bot must be an admin there with the "
    "<b>Post</b> and <b>Delete messages</b> permissions.\n\n"
    "<i>More channels can be added at any time with /add_channel.</i>\n"
    "Tap <b>Done</b> when you have added them all."
)
QUICK_PROMPT = (
    heading("⚡", "QUICK SEND") + "\n"
    "Send the message you want to publish <b>right now</b> to your channels "
    "(text, photo, video, PDF, anything)."
)


async def register_channel(client: Client, owner: int, chat) -> str:
    """Check the bot's rights in a chat and save it as a schedule channel. Returns one status line."""
    title = getattr(chat, "title", None) or str(chat.id)
    safe = html.escape(title)
    try:
        member = await client.get_chat_member(chat.id, "me")
    except RPCError:
        return f"⚠️ The bot is not a member of <b>{safe}</b>. Add it as an admin and send it again."
    privileges = getattr(member, "privileges", None)
    if privileges is None:
        return f"⚠️ The bot is not an admin in <b>{safe}</b>. Make it an admin and send it again."
    if getattr(privileges, "can_post_messages", None) is False:
        return f"⚠️ The bot cannot post in <b>{safe}</b>. Give it the <b>Post messages</b> permission."
    problem = await check_channel_access(client, owner, chat, admin_required=True)
    if problem:
        return problem

    await channels_col.replace_one(
        {"_id": f"{owner}_{chat.id}"},
        {"_id": f"{owner}_{chat.id}", "owner": owner, "chat_id": chat.id,
         "title": title, "username": getattr(chat, "username", None)},
        upsert=True,
    )
    line = f"✅ Added: <b>{safe}</b>"
    if getattr(privileges, "can_delete_messages", None) is False:
        line += "\n⚠️ The bot cannot delete messages there, so old posts will not be removed. Give it the <b>Delete messages</b> permission."
    return line


async def add_channels_from_message(client: Client, message: Message) -> str:
    """Add every channel a message points to: a forwarded message, message links,
    plain channel links (t.me/name) or @usernames. Several can be sent at once."""
    owner = message.from_user.id
    text = message.text or message.caption or ""
    chats: Dict[int, object] = {}
    lines: List[str] = []

    origin = get_forward_origin(message)
    if origin:
        chats[origin[0].id] = origin[0]

    refs = parse_telegram_links(text)
    known = {ref.key for ref in refs}
    for name in MENTION_RE.findall(text):
        if name.lower() not in known and len(refs) < MAX_LINKS_PER_MESSAGE:
            refs.append(LinkRef(username=name))
            known.add(name.lower())
    seen = set()
    for ref in refs:
        if ref.key in seen:
            continue
        seen.add(ref.key)
        try:
            chat = await resolve_link_chat(client, ref)
        except LinkError as exc:
            lines.append(f"⚠️ <code>{html.escape(ref.label)}</code>: {html.escape(str(exc))}")
            continue
        chats[chat.id] = chat

    for chat in chats.values():
        lines.append(await register_channel(client, owner, chat))

    if INVITE_LINK_RE.search(text):
        lines.append(f"⚠️ Invite links cannot be used. Send a message link instead, for example {LINK_EXAMPLE}.")
    if not lines:
        return ("Please forward a message from the channel, or send a message link "
                f"(for example {LINK_EXAMPLE}) or the channel link.")
    return "\n\n".join(lines) + "\n\nSend or forward another channel, or tap Done."


# ----- entry points shared by commands, buttons and the /start menu -----------------------
async def open_hub(user_id: int, reply: Reply) -> None:
    sessions.pop(user_id, None)
    if not await owner_channels(user_id):  # first step: collect the channels
        await open_add_channel(user_id, reply)
        return
    await reply(*await menu_screen(user_id))


async def open_add_channel(user_id: int, reply: Reply) -> None:
    sessions[user_id] = Session(mode=MODE_DAILY, step=STEP_DS_CHANNEL)
    await reply(ADD_CHANNEL_PROMPT, InlineKeyboardMarkup([[btn("✅ Done", "ds:addch_done")]]))


async def open_quick(user_id: int, reply: Reply) -> None:
    channels = await owner_channels(user_id)
    if not channels:
        sessions.pop(user_id, None)
        await reply(
            heading("⚡", "QUICK SEND") + "\nQuick send uses the channels you added for scheduling, "
            "and there are none yet.",
            InlineKeyboardMarkup([[btn("➕ Add channels", "ds:addch")]]),
        )
        return
    sessions[user_id] = Session(
        mode=MODE_DAILY, step=STEP_QS_MESSAGE,
        ds={"quick": True, "selected": {c["chat_id"] for c in channels}, "silent": False},
    )
    await reply(QUICK_PROMPT, InlineKeyboardMarkup([[btn("✖ Cancel", "qs:cancel")]]))


async def open_schedules(user_id: int, reply: Reply) -> None:
    sessions.pop(user_id, None)
    await reply(*await list_screen(user_id))


async def copy_to_channels(
    client: Client, channel_ids: List[int], source_chat: int, source_msg_id: int, silent: bool
) -> Tuple[Dict[str, int], List[Tuple[int, str]]]:
    """Publish a message in several channels at once (no deletion, no schedule)."""
    posted: Dict[str, int] = {}
    failures: List[Tuple[int, str]] = []
    gate = asyncio.Semaphore(SCHEDULE_CONCURRENCY)

    async def one(channel_id: int) -> None:
        async with gate:
            try:
                sent = await with_retry(
                    lambda: client.copy_message(channel_id, source_chat, source_msg_id, disable_notification=silent)
                )
                posted[str(channel_id)] = sent.id
            except Exception as exc:  # noqa: BLE001 - one channel must not stop the others
                logger.warning("Quick send failed in %s: %s", channel_id, exc)
                failures.append((channel_id, type(exc).__name__))

    await asyncio.gather(*(one(channel_id) for channel_id in channel_ids))
    return posted, failures


async def handle_daily_input(client: Client, message: Message, session: Session) -> None:
    """Messages sent while a schedule or quick-send step is waiting for them."""
    user_id = message.from_user.id
    data = session.ds

    if session.step == STEP_DS_CHANNEL:
        reply = await add_channels_from_message(client, message)
        await message.reply_text(
            reply, parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([[btn("✅ Done", "ds:addch_done")]]),
        )

    elif session.step in (STEP_DS_MESSAGE, STEP_DS_EDIT, STEP_QS_MESSAGE, STEP_QS_EDIT):
        if message.media_group_id:
            await message.reply_text("Albums are not supported. Please send a single message.")
            return
        preview = describe_source(message)
        if session.step == STEP_DS_MESSAGE:
            data.update(source_chat=message.chat.id, source_msg_id=message.id, preview=preview)
            session.step = STEP_DS_SELECT
            channels = await owner_channels(user_id)
            await message.reply_text(
                heading("📡", "CHOOSE CHANNELS") + "\n✅ Message saved. <b>Do not delete it from this chat</b> "
                "while the schedule is running.\n\nSelect the channels that should get it:",
                parse_mode=ParseMode.HTML,
                reply_markup=selection_markup(channels, data["selected"], "Next ➜"),
            )
        elif session.step == STEP_DS_EDIT:
            data.update(new_chat=message.chat.id, new_msg_id=message.id, new_preview=preview)
            session.step = STEP_DS_EDIT_CHOICE
            await message.reply_text(
                heading("✏️", "EDIT MESSAGE", f"#{data['schedule_id']}") + f"\n✅ New message received:\n<i>{html.escape(preview)}</i>\n\n"
                "When should it go live?",
                parse_mode=ParseMode.HTML,
                reply_markup=InlineKeyboardMarkup([
                    [btn("⏭ From the next run", "ds:editnext")],
                    [btn("⚡ Update the channels now", "ds:editnow")],
                    [btn("✖ Cancel", f"ds:view:{data['schedule_id']}")],
                ]),
            )
        else:  # quick send: first message, or a replacement from "Edit message"
            data.update(source_chat=message.chat.id, source_msg_id=message.id, preview=preview)
            session.step = STEP_QS_CONFIRM
            text, markup = quick_confirm_screen(data, await owner_channels(user_id))
            await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)

    elif session.step == STEP_DS_TIME:
        clock = parse_clock(message.text or "")
        if clock is None:
            await message.reply_text(
                "I could not read that time. Send it like <code>09:00</code> or <code>9:30 pm</code>.",
                parse_mode=ParseMode.HTML,
            )
            return
        data["hour"], data["minute"] = clock
        if data.get("retime"):  # changing the time of an existing schedule
            schedule_id = data["schedule_id"]
            doc = await get_schedule(schedule_id, user_id)
            sessions.pop(user_id, None)
            if not doc:
                await message.reply_text("This schedule no longer exists.")
                return
            update = {"hour": clock[0], "minute": clock[1]}
            if doc["active"]:
                update["next_run"] = next_occurrence(clock[0], clock[1], utcnow())
            await schedules_col.update_one({"_id": schedule_id}, {"$set": update})
            await message.reply_text("✅ Time updated.")
            text, markup = await detail_screen(user_id, schedule_id)
            await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
            return
        session.step = STEP_DS_CONFIRM
        titles = {c["chat_id"]: c["title"] for c in await owner_channels(user_id)}
        text, markup = confirm_screen(data, [titles.get(cid, str(cid)) for cid in sorted(data["selected"])])
        await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)

    else:
        await message.reply_text("Please use the buttons above, or send /stop to cancel.")


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------
START_TEXT = (
    "🤖  <b>BULK FORWARD BOT</b>\n"
    f"{DIVIDER}\n"
    "<i>Fast, order-safe forwarding for channel batches.</i>\n\n"
    "📦  <b>FORWARD &amp; BATCH TOOLS</b>\n"
    "/forward  ·  Copy a message range to another channel, with an index\n"
    "/mixforward  ·  Forward a mixed-up range in number order\n"
    "/topic_forward  ·  Forward a forum group topic by topic, each name pinned\n"
    "/live  ·  Forward new posts as they arrive, then build the index\n"
    "/index  ·  Build an index for an existing batch\n"
    "/delete  ·  Delete a range of messages from a channel\n"
    "/txt_checker  ·  Remove already-uploaded items from a TXT of links\n"
    "/txt_update  ·  Get only the new links from an old and a new TXT\n"
    "/connect_txt  ·  Join any number of TXT files into one TXT\n"
    "/tasks  ·  See your running tasks\n"
    "/stop  ·  Stop a running task"
)
OWNER_TEXT = (
    "\n\n📅  <b>SCHEDULE TOOLS</b>  <i>(owner only)</i>\n"
    "/add_channel  ·  Add channels (once; add more any time)\n"
    "/daily_schedule  ·  Daily posts: delete and repost every 24 hours\n"
    "/quick_schedule  ·  Send a message to all your channels right now\n"
    "/schedules  ·  View, edit, re-time or delete scheduled messages\n"
    "/fban <user_id> [reason]  ·  Ban a user in every channel where I am admin\n"
    "/funban <user_id>  ·  Lift a global ban everywhere\n"
    "/fbanlist  ·  Show users under a global ban\n\n"
    "⚙️  <b>ADMIN</b>  <i>(owner only)</i>\n"
    "/broadcast  ·  Send a message to everyone who uses the bot\n"
    "/log  ·  Set the log channel (owner only)\n"
    "/log_forward  ·  Send one past task's messages to the log channel again\n"
    "/check_channel  ·  Show every channel and group where I am admin\n"
    "/login  ·  Use my own Telegram account for forwarding\n"
    "/logout  ·  Stop using my own account; forwarding goes back to the bot\n"
    "/login_forward  ·  Forward with my own account\n"
    "/login_mixforward  ·  Mix forward with my own account\n"
    "/login_topic_forward  ·  Topic forward with my own account\n"
    "/login_live  ·  Live forwarding with my own account\n"
    "/login_backup  ·  Back up my chat with one of my bots, and keep copying new messages\n"
    "/backup_stop  ·  Stop a live bot backup\n"
    "/add  ·  Add an admin\n"
    "/remove  ·  Remove an admin\n"
    "/admins  ·  List all admins"
)
START_MARKUP = InlineKeyboardMarkup([
    [InlineKeyboardButton("📅 Schedule Hub", callback_data="home:daily"),
     InlineKeyboardButton("⚡ Quick Send", callback_data="home:quick")],
    [InlineKeyboardButton("📡 Add Channel", callback_data="home:addch"),
     InlineKeyboardButton("📋 Scheduled Messages", callback_data="home:list")],
])


async def deny_access(message: Message) -> None:
    await message.reply_text(
        "⛔ Access restricted. Contact the owner to be added as an admin.\n"
        f"Your user ID: <code>{message.from_user.id}</code>",
        parse_mode=ParseMode.HTML,
    )


async def begin_session(message: Message, mode: str) -> bool:
    """Common entry point for /forward, /index, /delete and /live."""
    user_id = message.from_user.id
    if not await is_admin(user_id):
        await deny_access(message)
        return False
    if count_admin_tasks(user_id) >= MAX_TASKS_PER_ADMIN:
        await message.reply_text(
            f"You already have {MAX_TASKS_PER_ADMIN} tasks running. "
            "Use /tasks to see them, or /stop to end one."
        )
        return False
    sessions[user_id] = Session(mode=mode, use_account=take_account_flag(user_id))
    return True


@app.on_message(filters.command("start") & filters.private)
async def start_command(client: Client, message: Message):
    user_id = message.from_user.id
    if not await is_admin(user_id):
        await deny_access(message)
        return
    text = START_TEXT + (OWNER_TEXT if user_id == OWNER_ID else "")
    markup = START_MARKUP   # schedule buttons are available to every admin
    await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)


@app.on_message(filters.command("forward") & filters.private)
async def forward_command(client: Client, message: Message):
    if not await begin_session(message, MODE_FORWARD):
        return
    await message.reply_text(
        "📨 <b>Bulk Forward</b>\n\n"
        "<b>Step 1/3:</b> Forward (or send the link of) the <b>first message</b> of the range "
        "from the <b>source channel</b>.",
        parse_mode=ParseMode.HTML,
    )


# ---------------------------------------------------------------------------
# Users and /broadcast (owner only)
# ---------------------------------------------------------------------------
known_users: set = set()          # users already stored since this process started
BROADCAST_CHUNK = 20              # messages sent in parallel (about 20 per second, inside Telegram's limit)
BLOCKED_ERRORS = {"UserIsBlocked", "InputUserDeactivated", "UserDeactivated", "PeerIdInvalid", "ChatWriteForbidden"}


@app.on_message(filters.private, group=-1)
async def remember_user(client: Client, message: Message):
    """Store everybody who talks to the bot, so /broadcast can reach them later."""
    user = message.from_user
    if not user or user.is_bot:
        return
    is_start = bool(message.text and message.text.startswith("/start"))
    if user.id in known_users and not is_start:
        return
    known_users.add(user.id)
    try:
        await users_col.update_one(
            {"_id": user.id},
            {
                "$set": {
                    "name": user.first_name or "",
                    "username": user.username or "",
                    "last_seen": utcnow(),
                    "blocked": False,
                },
                "$setOnInsert": {"joined": utcnow()},
            },
            upsert=True,
        )
    except Exception:  # noqa: BLE001 - never let bookkeeping break a command
        logger.exception("Could not store the user")


async def broadcast_audience() -> List[int]:
    """Everybody who can still receive a message: stored users plus the admin list, minus the owner."""
    ids = {doc["_id"] async for doc in users_col.find({"blocked": {"$ne": True}}, {"_id": 1})}
    ids.update([doc["_id"] async for doc in admins_col.find({}, {"_id": 1})])
    ids.discard(OWNER_ID)
    return sorted(ids)


async def send_broadcast_copy(client: Client, user_id: int, from_chat: int, message_id: int) -> str:
    """Returns "sent", "blocked" (the user left or blocked the bot) or "failed"."""
    for _ in range(3):
        try:
            await client.copy_message(user_id, from_chat, message_id)
            return "sent"
        except FloodWait as exc:
            await asyncio.sleep(exc.value + 1)
        except RPCError as exc:
            return "blocked" if type(exc).__name__ in BLOCKED_ERRORS else "failed"
        except Exception:  # noqa: BLE001
            return "failed"
    return "failed"


async def run_broadcast_job(client: Client, admin_id: int, session: Session, status: Message) -> None:
    started = time.monotonic()
    audience = await broadcast_audience()
    total = len(audience)
    counts = {"sent": 0, "blocked": 0, "failed": 0}
    blocked_ids: List[int] = []
    last_edit = 0.0

    try:
        for offset in range(0, total, BROADCAST_CHUNK):
            if session.cancel:
                break
            chunk = audience[offset: offset + BROADCAST_CHUNK]
            results = await asyncio.gather(
                *(send_broadcast_copy(client, uid, session.source_id, session.start_id) for uid in chunk)
            )
            for uid, outcome in zip(chunk, results):
                counts[outcome] += 1
                if outcome == "blocked":
                    blocked_ids.append(uid)

            if time.monotonic() - last_edit >= PROGRESS_INTERVAL:
                last_edit = time.monotonic()
                await safe_edit(
                    status,
                    f"📢 <b>Broadcast in progress</b>\n\n"
                    f"Processed: <code>{min(offset + BROADCAST_CHUNK, total)}/{total}</code>\n"
                    f"Delivered: <code>{counts['sent']}</code>",
                    parse_mode=ParseMode.HTML,
                )
            await asyncio.sleep(1)   # keeps the rate near 20 messages per second

        if blocked_ids:   # skip them next time; they are restored when they message the bot again
            await users_col.update_many({"_id": {"$in": blocked_ids}}, {"$set": {"blocked": True}})

        report = [
            "🛑 <b>Broadcast stopped</b>" if session.cancel else "✅ <b>Broadcast completed</b>",
            "",
            f"Audience: <code>{total}</code>",
            f"Delivered: <code>{counts['sent']}</code>",
            f"Blocked the bot or left: <code>{counts['blocked']}</code>",
            f"Failed: <code>{counts['failed']}</code>",
            f"Time taken: <code>{int(time.monotonic() - started)}s</code>",
        ]
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)
    except Exception as exc:  # noqa: BLE001
        logger.exception("Broadcast failed")
        await safe_edit(
            status,
            f"❌ <b>Broadcast failed</b>\n\n<code>{html.escape(str(exc))}</code>\n\n"
            f"Delivered before the error: <code>{counts['sent']}</code>",
            parse_mode=ParseMode.HTML,
        )
    finally:
        running_jobs.pop(session.job_id, None)


@app.on_message(filters.command("broadcast") & filters.private & owner_filter)
async def broadcast_command(client: Client, message: Message):
    if not await begin_session(message, MODE_BROADCAST):
        return
    total = len(await broadcast_audience())
    await message.reply_text(
        "📢 <b>Broadcast</b>\n\n"
        f"Audience: <code>{total}</code> user(s).\n\n"
        "Send the message you want to deliver (text, photo, video, document, anything). "
        "It is copied to everyone, and you can review it before it goes out.",
        parse_mode=ParseMode.HTML,
    )


async def handle_broadcast_input(client: Client, message: Message, session: Session) -> None:
    """The owner sent the message to broadcast: keep it and ask for confirmation."""
    session.source_id, session.start_id = message.chat.id, message.id
    session.step = STEP_AWAIT_CONFIRM
    total = len(await broadcast_audience())
    await message.reply_text(
        f"📢 <b>Send this message to {total} user(s)?</b>",
        parse_mode=ParseMode.HTML,
        reply_to_message_id=message.id,
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("📢 Send", callback_data="bc:start"),
            InlineKeyboardButton("✖ Cancel", callback_data="bc:cancel"),
        ]]),
    )


def log_menu(current: Optional[dict]) -> str:
    if current:
        text = (
            "🗂 <b>Log channel</b>\n\n"
            f"Current: <b>{html.escape(current.get('title') or str(current['chat_id']))}</b>\n\n"
            "Every /forward, /mixforward and /live is copied there automatically.\n\n"
            "To replace it, forward a message from the new log channel (or send its link)."
        )
    else:
        text = (
            "🗂 <b>Log channel</b>\n\n"
            "No log channel is set.\n\n"
            "Forward a message from your log channel (or send its link). "
            "The bot must be an admin there with the <b>Post messages</b> and <b>Pin messages</b> rights."
        )
    return text


async def run_log_forward(client: Client, message: Message, task_id: str, record: dict) -> None:
    """Forward every stored message of one task to the log channel again, in the original order."""
    log = await get_log_channel()
    if not log:
        await message.edit_text("⚠️ No log channel is set. Use /log first.")
        return
    try:
        source_peer = await fresh_peer(client, record["source_id"])
        log_peer = await fresh_peer(client, log["chat_id"])
    except Exception as exc:  # noqa: BLE001
        await message.edit_text(f"❌ Could not reach the source or the log channel.\n<code>{html.escape(str(exc))[:200]}</code>",
                                parse_mode=ParseMode.HTML)
        return
    sent, missing = 0, 0
    async with LOG_LOCK:
        await with_retry(lambda: client.send_message(
            log["chat_id"],
            f"🗂 <b>Task #{task_id}</b>\n{html.escape(record.get('title', ''))}\n<i>Sent again</i>",
            parse_mode=ParseMode.HTML,
        ))
        log_header_state["task"] = task_id
        async for batch in logtasks.iter_batches(log_items_col, task_id):
            for start in range(0, len(batch), 100):
                chunk = batch[start:start + 100]
                delivered, failed = await forward_batch(
                    client, source_peer, log_peer, record["source_id"], log["chat_id"], chunk
                )
                sent += len(delivered)
                missing += len(failed)
    await send_done(client, log["chat_id"])
    note = f"✅ <b>#{task_id}</b>: {sent} message(s) sent to the log channel."
    if missing:
        note += f"\n⚠️ {missing} could not be sent (deleted from the source, or no access)."
    await message.edit_text(note, parse_mode=ParseMode.HTML)


# ---------------------------------------------------------------------------
# Global ban (/fban, /funban): a banned user is removed from every channel where the bot is admin,
# and is banned again at once if they join any such channel later.
# ---------------------------------------------------------------------------
FBAN_ACTIVE = (ChatMemberStatus.MEMBER, ChatMemberStatus.RESTRICTED)


def _can_ban(member) -> bool:
    privileges = getattr(member, "privileges", None)
    return bool(privileges and getattr(privileges, "can_restrict_members", False))


async def fban_record_chat(chat, member) -> None:
    """Remember the chat while the bot is an admin there with the Ban users right; forget it otherwise."""
    is_admin = member is not None and member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
    if is_admin and _can_ban(member):
        await fban_chats_col.update_one(
            {"_id": chat.id}, {"$set": {"title": chat.title or str(chat.id)}}, upsert=True
        )
    else:
        await fban_chats_col.delete_one({"_id": chat.id})


async def record_my_chat(chat_id: int, title: str, kind: str, member) -> None:
    """Keep the list of chats where the bot is an admin (for /check_channel) up to date."""
    is_admin = member is not None and member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER)
    if is_admin:
        await my_chats_col.update_one({"_id": chat_id}, {"$set": {"title": title, "kind": kind}}, upsert=True)
    else:
        await my_chats_col.delete_one({"_id": chat_id})


async def fban_apply(client: Client, user_id: int, ban: bool) -> Tuple[List[str], List[str]]:
    """Ban or unban the user in every recorded chat. Returns (done titles, failed titles with reason)."""
    done: List[str] = []
    failed: List[str] = []
    async for record in fban_chats_col.find({}):
        chat_id = record["_id"]
        title = html.escape(record.get("title") or str(chat_id))
        try:
            if ban:
                await with_retry(lambda cid=chat_id: client.ban_chat_member(cid, user_id))
            else:
                await with_retry(lambda cid=chat_id: client.unban_chat_member(cid, user_id))
            done.append(title)
        except Exception as exc:  # noqa: BLE001 - one failing chat must not stop the rest
            logger.warning("Global %s of %s failed in %s: %s", "ban" if ban else "unban", user_id, chat_id, exc)
            failed.append(f"{title} ({html.escape(type(exc).__name__)})")
    return done, failed


def fban_summary(heading: str, done: List[str], failed: List[str]) -> str:
    lines = [heading, f"✅ Done in <b>{len(done)}</b> channel(s)."]
    if failed:
        shown = ", ".join(failed[:10]) + (" …" if len(failed) > 10 else "")
        lines.append(f"⚠️ Not done in {len(failed)}: {shown}")
    if not done and not failed:
        lines.append("No channel is recorded yet. Make the bot an admin with the <b>Ban users</b> right in the channel first.")
    return "\n".join(lines)


@app.on_message(filters.command("fban") & filters.private & admin_filter)
async def fban_command(client: Client, message: Message):
    args = message.command[1:]
    if not args or not args[0].lstrip("-").isdigit():
        await message.reply_text("Usage: <code>/fban &lt;user_id&gt; [reason]</code>", parse_mode=ParseMode.HTML)
        return
    user_id = int(args[0])
    if user_id in (OWNER_ID, client.me.id):
        await message.reply_text("⛔ The owner and the bot cannot be banned.")
        return
    reason = " ".join(args[1:])[:200]
    await fban_users_col.update_one(
        {"_id": user_id},
        {"$set": {"reason": reason, "by": message.from_user.id, "date": datetime.now(timezone.utc)}},
        upsert=True,
    )
    status = await message.reply_text(
        f"⏳ Banning <code>{user_id}</code> in every channel where I am admin…", parse_mode=ParseMode.HTML
    )
    done, failed = await fban_apply(client, user_id, ban=True)
    await status.edit_text(
        fban_summary(f"🚫 <b>{user_id}</b> is now banned globally.", done, failed), parse_mode=ParseMode.HTML
    )


@app.on_message(filters.command("funban") & filters.private & admin_filter)
async def funban_command(client: Client, message: Message):
    args = message.command[1:]
    if not args or not args[0].lstrip("-").isdigit():
        await message.reply_text("Usage: <code>/funban &lt;user_id&gt;</code>", parse_mode=ParseMode.HTML)
        return
    user_id = int(args[0])
    result = await fban_users_col.delete_one({"_id": user_id})
    if not result.deleted_count:
        await message.reply_text(f"<code>{user_id}</code> was not under a global ban.", parse_mode=ParseMode.HTML)
        return
    status = await message.reply_text(f"⏳ Lifting the ban for <code>{user_id}</code>…", parse_mode=ParseMode.HTML)
    done, failed = await fban_apply(client, user_id, ban=False)
    await status.edit_text(
        fban_summary(f"♻️ <b>{user_id}</b> is unbanned globally.", done, failed), parse_mode=ParseMode.HTML
    )


@app.on_message(filters.command("fbanlist") & filters.private & admin_filter)
async def fbanlist_command(client: Client, message: Message):
    rows = await fban_users_col.find({}).sort("date", -1).limit(50).to_list(length=50)
    if not rows:
        await message.reply_text("No user is under a global ban.")
        return
    lines = ["🚫 <b>Globally banned users</b>"]
    for row in rows:
        reason = f" · {html.escape(row['reason'])}" if row.get("reason") else ""
        lines.append(f"• <code>{row['_id']}</code>{reason}")
    await message.reply_text("\n".join(lines), parse_mode=ParseMode.HTML)


@app.on_chat_member_updated(filters.channel | filters.group)
async def fban_watch(client: Client, update):
    """Keeps the chat list current, and bans a globally banned user the moment they join."""
    chat = update.chat
    await remember_peer(chat.id)
    new = update.new_chat_member
    old = update.old_chat_member
    subject = (new or old).user if (new or old) else None
    if subject is None:
        return
    if subject.id == client.me.id:
        await fban_record_chat(chat, new)
        await record_my_chat(chat.id, chat.title or str(chat.id), getattr(chat.type, "name", "chat").lower(), new)
        return
    if new is None or new.status not in FBAN_ACTIVE:
        return
    if not await fban_users_col.find_one({"_id": subject.id}, {"_id": 1}):
        return
    try:
        await with_retry(lambda: client.ban_chat_member(chat.id, subject.id))
        await tell_owner(
            client,
            f"🚫 Globally banned <code>{subject.id}</code> was blocked on joining "
            f"<b>{html.escape(chat.title or str(chat.id))}</b>.",
        )
    except Exception as exc:  # noqa: BLE001
        logger.warning("Could not block globally banned %s in %s: %s", subject.id, chat.id, exc)


RIGHT_LABELS = (
    ("can_post_messages", "post"), ("can_delete_messages", "delete"), ("can_pin_messages", "pin"),
    ("can_restrict_members", "ban"), ("can_manage_topics", "topics"), ("can_invite_users", "invite"),
    ("can_change_info", "info"), ("can_manage_chat", "manage"),
)


def rights_summary(member) -> str:
    privileges = getattr(member, "privileges", None)
    if privileges is None:
        return "no admin rights"
    granted = [label for attr, label in RIGHT_LABELS if getattr(privileges, attr, False)]
    return ", ".join(granted) or "no admin rights"


async def channel_join_link(client: Client, chat_id: int, member) -> str:
    """A link people can join with. Public username first, then the existing invite link,
    then a NEW invite link (the old primary link is not revoked)."""
    chat = getattr(member, "chat", None)
    username = getattr(chat, "username", None)
    if username:
        return f"https://t.me/{username}"
    try:
        full = await client.get_chat(chat_id)
        if getattr(full, "invite_link", None):
            return full.invite_link
    except Exception:  # noqa: BLE001
        logger.warning("Could not read the invite link of %s", chat_id)
    privileges = getattr(member, "privileges", None)
    if privileges is not None and getattr(privileges, "can_invite_users", False):
        try:
            link = await client.create_chat_invite_link(chat_id)
            return link.invite_link
        except Exception as exc:  # noqa: BLE001
            logger.warning("Could not create an invite link for %s: %s", chat_id, exc)
            return f"(could not create a link: {str(exc)[:80]})"
    return "(no link: give the bot the Invite users right)"


@app.on_message(filters.command("check_channel") & filters.private & owner_filter)
async def check_channel_command(client: Client, message: Message):
    """Owner only: every channel and group the bot knows, where it is admin and with which rights."""
    status = await message.reply_text("🔎 Checking every channel and group I know…")
    known: Dict[int, str] = {}
    async for doc in my_chats_col.find({}, {"title": 1}):
        known[doc["_id"]] = doc.get("title", "")
    async for doc in fban_chats_col.find({}, {"title": 1}):
        known.setdefault(doc["_id"], doc.get("title", ""))
    async for doc in channels_col.find({}, {"chat_id": 1, "title": 1}):
        known.setdefault(doc["chat_id"], doc.get("title", ""))
    async for doc in peer_hashes_col.find({}, {"_id": 1}):
        known.setdefault(doc["_id"], "")
    async for doc in live_col.find({}, {"source_id": 1, "target_id": 1}):
        for key in ("source_id", "target_id"):
            if doc.get(key):
                known.setdefault(doc[key], "")
    log = await get_log_channel()
    if log:
        known.setdefault(log["chat_id"], log.get("title", ""))

    admin_blocks: List[str] = []
    other_blocks: List[str] = []
    for chat_id, last_title in sorted(known.items()):
        try:
            member = await client.get_chat_member(chat_id, "me")
        except Exception:  # noqa: BLE001 - not a member any more, or not reachable
            await my_chats_col.delete_one({"_id": chat_id})
            other_blocks.append(
                f"❌ <b>{html.escape(last_title or str(chat_id))}</b>\n<code>{chat_id}</code> · not in this chat"
            )
            continue
        chat = getattr(member, "chat", None)
        title = html.escape(getattr(chat, "title", None) or last_title or str(chat_id))
        kind = getattr(getattr(chat, "type", None), "name", "chat").lower()
        await record_my_chat(chat_id, getattr(chat, "title", None) or last_title or str(chat_id), kind, member)
        if member.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER):
            link = await channel_join_link(client, chat_id, member)
            admin_blocks.append(
                f"✅ <b>{title}</b>\n<code>{chat_id}</code> · {kind} · {rights_summary(member)}\n"
                f"🔗 {html.escape(link)}"
            )
        else:
            other_blocks.append(f"⚠️ <b>{title}</b>\n<code>{chat_id}</code> · {kind} · member, not admin")

    blocks = [f"🔎 <b>Bot is admin in {len(admin_blocks)} chat(s)</b>"]
    blocks += admin_blocks or ["None."]
    if other_blocks:
        blocks.append(f"<b>Not admin ({len(other_blocks)})</b>")
        blocks += other_blocks
    blocks.append(
        "<i>A chat missing from this list: post one message there, or re-add the bot as admin, "
        "and run /check_channel again.</i>"
    )
    pages: List[str] = []
    current = ""
    for block in blocks:
        candidate = f"{current}\n\n{block}" if current else block
        if current and len(candidate) > MESSAGE_LIMIT:
            pages.append(current)
            current = block
        else:
            current = candidate
    if current:
        pages.append(current)
    await safe_edit(status, pages[0], parse_mode=ParseMode.HTML, disable_web_page_preview=True)
    for page in pages[1:]:
        await message.reply_text(page, parse_mode=ParseMode.HTML, disable_web_page_preview=True)


@app.on_message(filters.command("log_forward") & filters.private & owner_filter)
async def log_forward_command(client: Client, message: Message):
    if await get_log_channel() is None:
        await message.reply_text("⚠️ No log channel is set. Use /log first.")
        return
    records = await logtasks.list_tasks(log_tasks_col)
    if not records:
        await message.reply_text("No log tasks yet. They appear here once a forwarding task copies to the log channel.")
        return
    rows = [[InlineKeyboardButton(
        f"#{r['_id']} · {r.get('title', '')[:28]} · {r.get('count', 0)} msgs",
        callback_data=f"lf:pick:{r['_id']}",
    )] for r in records]
    await message.reply_text(
        "🗂 <b>Choose a task to send to the log channel</b>\nOnly that task's messages will be sent.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup(rows),
    )


@app.on_callback_query(owner_filter & filters.regex(r"^lf:"))
async def log_forward_callback(client: Client, query: CallbackQuery):
    parts = query.data.split(":")
    action = parts[1]
    if action == "cancel":
        await query.message.edit_text("✖️ Cancelled. Nothing was sent.")
        await query.answer()
        return
    task_id = parts[2] if len(parts) > 2 else ""
    record = await logtasks.get_task(log_tasks_col, task_id)
    if record is None:
        await query.answer("This task was not found.", show_alert=True)
        return
    if action == "pick":
        rows = [
            [InlineKeyboardButton(f"✅ Send {record.get('count', 0)} messages", callback_data=f"lf:go:{task_id}")],
            [InlineKeyboardButton("✖️ Cancel", callback_data="lf:cancel")],
        ]
        await query.message.edit_text(
            f"🗂 <b>#{task_id}</b> · {html.escape(record.get('title', ''))}\n"
            f"{record.get('count', 0)} message(s) will be sent to the log channel.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(rows),
        )
        await query.answer()
        return
    if action == "go":
        await query.answer("Sending…")
        await query.message.edit_text(f"⏳ Sending #{task_id} to the log channel…")
        runner = asyncio.create_task(run_log_forward(client, query.message, task_id, record))
        background_tasks.add(runner)
        runner.add_done_callback(background_tasks.discard)


@app.on_message(filters.command("log") & filters.private & owner_filter)
async def log_command(client: Client, message: Message):
    sessions[message.from_user.id] = Session(mode=MODE_LOG)
    await message.reply_text(log_menu(await get_log_channel()), parse_mode=ParseMode.HTML)


async def handle_log_input(client: Client, message: Message, session: Session) -> None:
    """The owner sent the log channel (forwarded message or link): check the rights and save it."""
    try:
        origin = await resolve_origin(client, message)
    except LinkError as exc:
        await message.reply_text(html.escape(str(exc)), parse_mode=ParseMode.HTML)
        return
    if origin is None:
        await message.reply_text(
            f"Please forward a message from the log channel, or send a message link (for example {LINK_EXAMPLE}).",
            parse_mode=ParseMode.HTML,
        )
        return
    chat, _ = origin
    title = getattr(chat, "title", None) or str(chat.id)
    safe = html.escape(title)
    try:
        member = await client.get_chat_member(chat.id, "me")
    except RPCError:
        await message.reply_text(
            f"⚠️ The bot is not a member of <b>{safe}</b>. Add it as an admin and send the channel again.",
            parse_mode=ParseMode.HTML,
        )
        return
    privileges = getattr(member, "privileges", None)
    if privileges is None:
        await message.reply_text(
            f"⚠️ The bot is not an admin in <b>{safe}</b>. Make it an admin and send the channel again.",
            parse_mode=ParseMode.HTML,
        )
        return
    if getattr(privileges, "can_post_messages", None) is False:
        await message.reply_text(
            f"⚠️ The bot cannot post in <b>{safe}</b>. Give it the <b>Post messages</b> permission.",
            parse_mode=ParseMode.HTML,
        )
        return

    await settings_col.replace_one(
        {"_id": LOG_SETTING_ID},
        {"_id": LOG_SETTING_ID, "chat_id": chat.id, "title": title},
        upsert=True,
    )
    await remember_peer(chat.id)
    sessions.pop(message.from_user.id, None)
    text = (
        f"✅ Log channel saved: <b>{safe}</b>\n\n"
        "Every /forward, /mixforward and /live is now copied there automatically. "
        "You do not need to set it again."
    )
    if getattr(privileges, "can_pin_messages", None) is False:
        text += "\n\n⚠️ The bot cannot pin there. Give it the <b>Pin messages</b> permission so the first message of each batch is pinned."
    await message.reply_text(text, parse_mode=ParseMode.HTML)


account_pending: set = set()   # owners who just used a /login_* command


def take_account_flag(user_id: int) -> bool:
    """True when the command was a /login_* one. Consumed once, when the session is created."""
    use = user_id in account_pending
    account_pending.discard(user_id)
    return use


def account_line(session: Session) -> str:
    if session.use_account:
        return "Account: <b>your personal account</b> (/login_*)\n\n"
    return "Account: <b>bot</b>\n\n"


def account_client(bot_client: Client, use_account: bool) -> Client:
    """The personal account when the task was started with /login_*, otherwise the bot."""
    if use_account and user_app is not None and user_app.is_connected:
        return user_app
    return bot_client


async def start_user_account(session_string: str) -> Client:
    client = Client("owner_account", api_id=API_ID, api_hash=API_HASH,
                    session_string=session_string, in_memory=True)
    await client.start()
    client.add_handler(MessageHandler(backup_live_handler, filters.private))
    await resume_backup_watchers(client)
    return client


async def stop_user_account() -> None:
    global user_app
    if user_app is not None:
        try:
            await user_app.stop()
        except Exception:  # noqa: BLE001
            logger.exception("Could not stop the personal account")
    user_app = None


async def restore_user_account() -> None:
    """At start-up: bring back the saved personal account, if one was logged in."""
    global user_app
    doc = await user_sessions_col.find_one({"_id": USER_ACCOUNT_ID})
    if not doc:
        return
    try:
        user_app = await start_user_account(doc["session"])
        logger.info("Personal account restored")
    except Exception as exc:  # noqa: BLE001
        logger.exception("Personal account could not be restored")
        await tell_owner(app, f"⚠️ <b>Personal account</b> could not start: <code>{html.escape(str(exc))[:200]}</code>\n\n"
                              "Send /login again.")


async def safe_delete(message: Message) -> None:
    try:
        await message.delete()
    except Exception:  # noqa: BLE001 - bots often cannot delete a user's message in private chat
        pass


@app.on_message(filters.command("login") & filters.private & owner_filter)
async def login_command(client: Client, message: Message):
    if user_app is not None:
        name = html.escape((user_app.me.first_name if user_app.me else "") or "account")
        await message.reply_text(
            f"You are already logged in as <b>{name}</b>. Send /logout first to switch accounts.",
            parse_mode=ParseMode.HTML,
        )
        return
    sessions[message.from_user.id] = Session(mode=MODE_LOGIN, step=STEP_LOGIN_PHONE)
    await message.reply_text(
        "🔐 <b>Login</b>\n\n"
        "Send your phone number with the country code, for example <code>+919876543210</code>.\n\n"
        "Telegram then sends a code to your app; send that code here. "
        "If you have a 2-step verification password, send it too.",
        parse_mode=ParseMode.HTML,
    )


async def finish_login(message: Message, session: Session) -> None:
    global user_app
    temp = session.ds["client"]
    try:
        session_string = await temp.export_session_string()
        me = await temp.get_me()
    except Exception as exc:  # noqa: BLE001
        logger.exception("Login could not be completed")
        await message.reply_text(f"❌ Login failed: <code>{html.escape(str(exc))[:200]}</code>", parse_mode=ParseMode.HTML)
        return
    finally:
        await temp.disconnect()
        sessions.pop(message.from_user.id, None)

    await user_sessions_col.replace_one(
        {"_id": USER_ACCOUNT_ID},
        {"_id": USER_ACCOUNT_ID, "session": session_string,
         "name": me.first_name or "", "username": me.username or "", "saved": utcnow()},
        upsert=True,
    )
    await stop_user_account()
    try:
        user_app = await start_user_account(session_string)
    except Exception as exc:  # noqa: BLE001
        logger.exception("Personal account could not start after login")
        await message.reply_text(
            f"⚠️ Logged in, but the account could not start: <code>{html.escape(str(exc))[:200]}</code>",
            parse_mode=ParseMode.HTML,
        )
        return
    handle = f" (@{me.username})" if me.username else ""
    await message.reply_text(
        f"✅ Logged in as <b>{html.escape(me.first_name or 'account')}</b>{handle}.\n\n"
        "/forward, /mixforward, /topic_forward and /live now use this account. "
        "The log channel and the messages to you still come from the bot.",
        parse_mode=ParseMode.HTML,
    )


async def handle_login_input(client: Client, message: Message, session: Session) -> None:
    text = (message.text or "").strip()
    if session.step == STEP_LOGIN_PHONE:
        phone = text.replace(" ", "")
        if not re.match(r"^\+\d{8,15}$", phone):
            await message.reply_text("Send the number with + and the country code, for example <code>+919876543210</code>.",
                                     parse_mode=ParseMode.HTML)
            return
        temp = Client(f"login_{message.from_user.id}", api_id=API_ID, api_hash=API_HASH, in_memory=True)
        try:
            await temp.connect()
            sent = await temp.send_code(phone)
        except Exception as exc:  # noqa: BLE001
            logger.exception("Could not send the login code")
            await temp.disconnect()
            sessions.pop(message.from_user.id, None)
            await message.reply_text(f"❌ Could not send the code: <code>{html.escape(str(exc))[:200]}</code>",
                                     parse_mode=ParseMode.HTML)
            return
        session.ds = {"client": temp, "phone": phone, "hash": sent.phone_code_hash}
        session.step = STEP_LOGIN_CODE
        await message.reply_text(
            "📨 The code was sent to your Telegram app.\n\n"
            "Send it here with a space between each digit, for example <code>1 2 3 4 5</code>. "
            "A code sent as one plain number (<code>12345</code>) can expire before the bot uses it.",
            parse_mode=ParseMode.HTML,
        )
        return

    if session.step == STEP_LOGIN_CODE:
        await safe_delete(message)   # the code is removed from the chat when the bot is allowed to
        temp = session.ds["client"]
        try:
            code = re.sub(r"\D", "", text)   # keeps only the digits, so "1 2 3 4 5" works
            if not code:
                await message.reply_text("Send the code digits, for example <code>1 2 3 4 5</code>.",
                                         parse_mode=ParseMode.HTML)
                return
            await temp.sign_in(session.ds["phone"], session.ds["hash"], code)
        except SessionPasswordNeeded:
            session.step = STEP_LOGIN_PASSWORD
            await message.reply_text("🔑 This account has a 2-step verification password. Send it here.")
            return
        except Exception as exc:  # noqa: BLE001
            await message.reply_text(
                f"❌ {html.escape(str(exc))[:200]}\n\nSend the code again, or /login to start over.",
                parse_mode=ParseMode.HTML,
            )
            return
        await finish_login(message, session)
        return

    if session.step == STEP_LOGIN_PASSWORD:
        await safe_delete(message)   # the password is removed from the chat when the bot is allowed to
        try:
            await session.ds["client"].check_password(text)
        except Exception as exc:  # noqa: BLE001
            await message.reply_text(f"❌ Wrong password ({html.escape(str(exc))[:120]}). Send it again.",
                                     parse_mode=ParseMode.HTML)
            return
        await finish_login(message, session)


@app.on_message(filters.command("logout") & filters.private & owner_filter)
async def logout_command(client: Client, message: Message):
    stored = await user_sessions_col.find_one({"_id": USER_ACCOUNT_ID})
    if user_app is None and not stored:
        await message.reply_text("No personal account is logged in.")
        return
    if user_app is not None:
        try:
            await user_app.log_out()   # ends the session on Telegram's side too
        except Exception:  # noqa: BLE001
            logger.exception("Could not log out the personal account")
    await stop_user_account()
    await user_sessions_col.delete_one({"_id": USER_ACCOUNT_ID})
    sessions.pop(message.from_user.id, None)
    await message.reply_text("✅ Logged out. Forwards will use the bot again.")


async def run_with_account(command, client: Client, message: Message) -> None:
    """Runs a normal command with the personal account. Needs /login first."""
    if user_app is None or not user_app.is_connected:
        await message.reply_text("🔐 Pehle /login karein. Uske baad ye command aapke account se chalegi.")
        return
    account_pending.add(message.from_user.id)
    try:
        await command(client, message)
    finally:
        account_pending.discard(message.from_user.id)


@app.on_message(filters.command("login_forward") & filters.private & owner_filter)
async def login_forward_command(client: Client, message: Message):
    await run_with_account(forward_command, client, message)


@app.on_message(filters.command("login_mixforward") & filters.private & owner_filter)
async def login_mixforward_command(client: Client, message: Message):
    await run_with_account(mixforward_command, client, message)


@app.on_message(filters.command("login_topic_forward") & filters.private & owner_filter)
async def login_topic_forward_command(client: Client, message: Message):
    await run_with_account(topic_forward_command, client, message)


@app.on_message(filters.command("login_live") & filters.private & owner_filter)
async def login_live_command(client: Client, message: Message):
    await run_with_account(live_command, client, message)


# ---------------------------------------------------------------------------
# Backup (/login_backup): the owner's own chat with one of their bots -> a backup channel
# ---------------------------------------------------------------------------
backups_col = mongo[DB_NAME]["backups"]   # one document per watched bot chat
backup_watchers: Dict[int, dict] = {}     # bot chat id -> target, names and last copied message id
BACKUP_LIST_LIMIT = 300
BACKUP_CHUNK = 100
BACKUP_TARGET_ASK = (
    "🎯 <b>Backup channel</b>\n\nForward (or send the link of) any message from the channel where "
    "the backup should go. Your account must be an admin there with Post messages right."
)


def backup_name(chat) -> str:
    return (getattr(chat, "first_name", None) or getattr(chat, "title", None)
            or getattr(chat, "username", None) or str(chat.id))


async def save_backup_watcher(bot_id: int) -> None:
    watcher = backup_watchers[bot_id]
    await backups_col.update_one(
        {"_id": bot_id},
        {"$set": {"target_id": watcher["target_id"], "target_title": watcher["target_title"],
                  "bot_name": watcher["bot_name"], "last_id": watcher["last_id"], "active": True}},
        upsert=True,
    )


async def remove_backup_watcher(bot_id: int) -> None:
    backup_watchers.pop(bot_id, None)
    await backups_col.update_one({"_id": bot_id}, {"$set": {"active": False}})


async def backup_live_handler(client: Client, message: Message) -> None:
    """Copies every new message of a watched bot chat to its backup channel, in order."""
    watcher = backup_watchers.get(message.chat.id)
    if watcher is None or message.empty or message.service or message.id <= watcher["last_id"]:
        return
    try:
        await with_retry(lambda: client.copy_message(watcher["target_id"], message.chat.id, message.id))
    except Exception as exc:  # noqa: BLE001
        logger.exception("Backup of message %s failed", message.id)
        await tell_owner(app, f"⚠️ Backup failed for <b>{html.escape(watcher['bot_name'])}</b> "
                              f"(message <code>{message.id}</code>): <code>{html.escape(str(exc))[:200]}</code>")
        return
    watcher["last_id"] = message.id
    await backups_col.update_one({"_id": message.chat.id}, {"$set": {"last_id": message.id}})


async def run_backup_history(client: Client, bot_id: int, after_id: int,
                             since: Optional[datetime], status: Optional[Message]) -> None:
    """Copies the older messages of a bot chat (IDs after `after_id`, dated `since` or later), oldest first.
    Messages that arrive after the start are left to the live handler, so nothing is copied twice."""
    watcher = backup_watchers.get(bot_id)
    if watcher is None:
        return
    newest = 0
    async for first in client.get_chat_history(bot_id, limit=1):
        newest = first.id
    watcher["last_id"] = max(watcher["last_id"], newest)
    await backups_col.update_one({"_id": bot_id}, {"$set": {"last_id": watcher["last_id"]}})

    ids: List[int] = []
    async for msg in client.get_chat_history(bot_id):
        if msg.id > newest:
            continue
        if msg.id <= after_id:
            break
        if since and msg.date and msg.date < since:
            break
        if msg.empty or msg.service:
            continue
        ids.append(msg.id)
    ids.sort()

    forwarded = 0
    failed: List[int] = []
    for index, mid in enumerate(ids):
        # copy_message sends the content again without the "Forwarded from" tag
        try:
            sent = await with_retry(lambda mid=mid: client.copy_message(watcher["target_id"], bot_id, mid))
            forwarded += 1
        except Exception:  # noqa: BLE001
            logger.exception("Backup copy failed for message %s", mid)
            failed.append(mid)
            continue
        if index == 0 and after_id == 0:
            try:
                await sent.pin(disable_notification=True)   # the first backed-up message stays pinned
            except Exception:  # noqa: BLE001
                logger.warning("Could not pin the first backup message in %s", watcher["target_id"])
        if status is not None and (forwarded % 20 == 0 or forwarded == len(ids)):
            await safe_edit(status, f"📦 <b>Backup running</b>\n\nCopied: <code>{forwarded}/{len(ids)}</code>",
                            parse_mode=ParseMode.HTML)

    report = [
        f"✅ <b>Backup done: {html.escape(watcher['bot_name'])}</b>",
        f"Copied: <code>{forwarded}/{len(ids)}</code>",
        "Live copies of new messages are on.",
    ]
    if failed:
        report.append(f"⚠️ Could not copy {len(failed)} message(s), IDs: <code>{format_ids(failed)}</code>")
    if status is not None:
        await safe_edit(status, "\n".join(report), parse_mode=ParseMode.HTML)
    else:
        await tell_owner(app, "\n".join(report))


async def resume_backup_watchers(client: Client) -> None:
    """At start-up: keep the live copies running and copy whatever arrived while the bot was down."""
    async for doc in backups_col.find({"active": True}):
        bot_id = doc["_id"]
        if bot_id in backup_watchers:
            continue
        backup_watchers[bot_id] = {
            "target_id": doc["target_id"], "target_title": doc.get("target_title", ""),
            "bot_name": doc.get("bot_name", ""), "last_id": doc.get("last_id", 0),
        }
        task = asyncio.create_task(run_backup_history(client, bot_id, backup_watchers[bot_id]["last_id"], None, None))
        background_tasks.add(task)
        task.add_done_callback(background_tasks.discard)


@app.on_message(filters.command("login_backup") & filters.private & owner_filter)
async def login_backup_command(client: Client, message: Message):
    if user_app is None or not user_app.is_connected:
        await message.reply_text("🔐 Pehle /login karein. Uske baad ye command chalegi.")
        return
    bots = []
    async for dialog in user_app.get_dialogs(limit=BACKUP_LIST_LIMIT):
        if dialog.chat.type == ChatType.BOT:
            bots.append(dialog.chat)
    if not bots:
        await message.reply_text("Aapke account me koi bot chat nahi mili.")
        return
    rows = [[InlineKeyboardButton(f"🤖 {backup_name(chat)[:40]}", callback_data=f"bk:pick:{chat.id}")]
            for chat in bots[:30]]
    await message.reply_text("🤖 Us bot ko chunein jiski chat ka backup chahiye:",
                             reply_markup=InlineKeyboardMarkup(rows))


@app.on_message(filters.command("backup_stop") & filters.private & owner_filter)
async def backup_stop_command(client: Client, message: Message):
    if not backup_watchers:
        await message.reply_text("Koi live backup active nahi hai.")
        return
    rows = [[InlineKeyboardButton(f"🛑 {w['bot_name'][:30]} → {w['target_title'][:20]}",
                                  callback_data=f"bk:stop:{bot_id}")]
            for bot_id, w in backup_watchers.items()]
    await message.reply_text("Kis backup ka live copy band karna hai?", reply_markup=InlineKeyboardMarkup(rows))


async def handle_backup_date(message: Message, session: Session) -> None:
    try:
        since = datetime.strptime((message.text or "").strip(), "%d-%m-%Y")
    except ValueError:
        await message.reply_text("Date ka format DD-MM-YYYY hona chahiye, jaise <code>01-01-2026</code>.",
                                 parse_mode=ParseMode.HTML)
        return
    session.ds = {"since": since}
    session.step = STEP_BACKUP_TARGET
    await message.reply_text(BACKUP_TARGET_ASK, parse_mode=ParseMode.HTML)


async def handle_backup_target(message: Message, session: Session, chat, title: str) -> None:
    if user_app is None or not user_app.is_connected:
        await message.reply_text("🔐 Login session nahi hai. /login karke dobara try karein.")
        return
    if chat.id == session.source_id:
        await message.reply_text("Backup channel bot se alag hona chahiye.")
        return
    try:
        member = await user_app.get_chat_member(chat.id, "me")
    except Exception:  # noqa: BLE001
        await message.reply_text(
            f"⚠️ Aapka account <b>{html.escape(title)}</b> ko nahi khol pa raha. Account ko us channel ka admin "
            "banayein, jisme Post messages right ho.", parse_mode=ParseMode.HTML)
        return
    privileges = getattr(member, "privileges", None)
    if member.status not in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER) or (
            privileges is not None and not getattr(privileges, "can_post_messages", False)):
        await message.reply_text(
            f"⚠️ Aapka account <b>{html.escape(title)}</b> me admin nahi hai, ya Post messages right nahi hai.",
            parse_mode=ParseMode.HTML)
        return
    session.target_id, session.target_title = chat.id, title
    session.step = STEP_BACKUP_CONFIRM
    since = (session.ds or {}).get("since")
    range_text = f"from {since:%d-%m-%Y}" if since else "all history"
    await message.reply_text(
        "📋 <b>Please confirm</b>\n\n"
        f"Bot: <b>{html.escape(session.source_title)}</b>\n"
        f"Range: <b>{range_text}</b>\n"
        f"Backup channel: <b>{html.escape(session.target_title)}</b>\n"
        "Live: new messages are copied too.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("✅ Start", callback_data="bk:start:go")]]),
    )


@app.on_callback_query(filters.regex(r"^bk:"))
async def backup_callback(client: Client, query):
    if query.from_user is None or query.from_user.id != OWNER_ID:
        await query.answer("Not allowed.", show_alert=True)
        return
    uid = query.from_user.id
    parts = query.data.split(":")
    action = parts[1]

    if action == "pick":
        bot_id = int(parts[2])
        if user_app is None or not user_app.is_connected:
            await query.answer("Pehle /login karein.", show_alert=True)
            return
        try:
            chat = await user_app.get_chat(bot_id)
            name = backup_name(chat)
        except Exception:  # noqa: BLE001
            await query.answer("Ye bot chat nahi khul rahi.", show_alert=True)
            return
        sessions[uid] = Session(mode=MODE_BACKUP, step=STEP_BACKUP_RANGE, source_id=bot_id,
                                source_title=name, use_account=True)
        await query.message.edit_text(
            f"🤖 <b>{html.escape(name)}</b>\n\nRange chunein:",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("📚 Sab history", callback_data="bk:range:all")],
                [InlineKeyboardButton("📅 Ek date se", callback_data="bk:range:date")],
            ]),
        )
        await query.answer()
        return

    if action == "range":
        session = sessions.get(uid)
        if session is None or session.mode != MODE_BACKUP:
            await query.answer("Session khatam ho gaya. /login_backup dobara chalayein.", show_alert=True)
            return
        if parts[2] == "all":
            session.ds = {"since": None}
            session.step = STEP_BACKUP_TARGET
            await query.message.edit_text(BACKUP_TARGET_ASK, parse_mode=ParseMode.HTML)
        else:
            session.step = STEP_BACKUP_DATE
            await query.message.edit_text(
                "📅 Date bhejein, format DD-MM-YYYY (jaise <code>01-01-2026</code>). "
                "Us date se pehle ke messages copy nahi honge.",
                parse_mode=ParseMode.HTML,
            )
        await query.answer()
        return

    if action == "start":
        session = sessions.get(uid)
        if session is None or session.mode != MODE_BACKUP or session.step != STEP_BACKUP_CONFIRM:
            await query.answer("Session khatam ho gaya. /login_backup dobara chalayein.", show_alert=True)
            return
        sessions.pop(uid, None)
        bot_id = session.source_id
        backup_watchers[bot_id] = {
            "target_id": session.target_id, "target_title": session.target_title,
            "bot_name": session.source_title, "last_id": 0,
        }
        await save_backup_watcher(bot_id)
        since = (session.ds or {}).get("since")
        status = await query.message.edit_text("⏳ Backup shuru ho raha hai…")
        task = asyncio.create_task(run_backup_history(user_app, bot_id, 0, since, status))
        background_tasks.add(task)
        task.add_done_callback(background_tasks.discard)
        await query.answer()
        return

    if action == "stop":
        bot_id = int(parts[2])
        await remove_backup_watcher(bot_id)
        await query.message.edit_text("🛑 Live backup band ho gaya. Jo copy ho chuka hai wo channel me hai.")
        await query.answer()
        return

    await query.answer()


@app.on_message(filters.command("topic_forward") & filters.private)
async def topic_forward_command(client: Client, message: Message):
    if not await begin_session(message, MODE_TOPIC):
        return
    if not sessions[message.from_user.id].use_account:
        sessions.pop(message.from_user.id, None)
        await message.reply_text(
            "⚠️ Topic forward needs your personal account, because Telegram does not let bots read "
            "the topics or messages of a group. Send /login first, then use /login_topic_forward.\n\n"
            "Your account must be a member of the topic group and an admin of the target channel "
            "(with Post and Pin rights).",
        )
        return
    await message.reply_text(
        "📂 <b>Topic Forward</b>\n\n"
        "Forwards a forum group topic by topic, oldest first. Each topic name is posted and pinned "
        "in the target channel, then that topic's messages follow. Pins stay in place.\n\n"
        "<b>Step 1/2:</b> Forward (or send the link of) any message from the <b>topic group</b>.",
        parse_mode=ParseMode.HTML,
    )


async def handle_topic_input(client: Client, message: Message, session: Session, chat, title: str) -> None:
    """/topic_forward wizard: the topic group first, then the target channel."""
    safe = html.escape(title)
    if session.step == STEP_AWAIT_START:
        problem = await check_channel_access(client, message.from_user.id, chat, admin_required=False)
        if problem:
            await message.reply_text(problem, parse_mode=ParseMode.HTML)
            return
        # A forwarded message carries only a partial chat, so ask Telegram for the full group first.
        reader = account_client(client, session.use_account)
        try:
            # Read the "forum" flag straight from Telegram's channel record.
            peer = await fresh_peer(reader, chat.id)
            result = await with_retry(lambda: reader.invoke(
                raw.functions.channels.GetChannels(
                    id=[raw.types.InputChannel(channel_id=peer.channel_id, access_hash=peer.access_hash)]
                )
            ))
            is_forum = bool(getattr(result.chats[0], "forum", False))
        except Exception as exc:  # noqa: BLE001
            logger.exception("Could not read topic group %s", chat.id)
            await message.reply_text(
                f"⚠️ I cannot read <b>{safe}</b>: <code>{html.escape(str(exc))[:200]}</code>\n\n"
                "Add the bot as a member of this group, or use /login_topic_forward.",
                parse_mode=ParseMode.HTML,
            )
            return
        if not is_forum:
            await message.reply_text(
                f"⚠️ <b>{safe}</b> is not a group with topics. Turn on <b>Topics</b> in its settings and send it again.",
                parse_mode=ParseMode.HTML,
            )
            return
        session.source_id, session.source_title = chat.id, title
        session.step = STEP_AWAIT_TARGET
        await message.reply_text(
            f"✅ Topic group set: <b>{safe}</b>.\n\n"
            "<b>Step 2/2:</b> Forward (or send the link of) any message from the <b>target channel</b>.",
            parse_mode=ParseMode.HTML,
        )
        return

    if session.step == STEP_AWAIT_TARGET:
        if chat.id == session.source_id:
            await message.reply_text("Target must be a different channel from the source.")
            return
        problem = await check_channel_access(client, message.from_user.id, chat, admin_required=True)
        if problem:
            await message.reply_text(problem, parse_mode=ParseMode.HTML)
            return
        session.target_id, session.target_title = chat.id, title
        session.step = STEP_AWAIT_CONFIRM
        await message.reply_text(
            "📋 <b>Please confirm</b>\n\n"
            + account_line(session)
            + f"Topic group: <b>{html.escape(session.source_title)}</b>\n"
            f"Target: <b>{html.escape(session.target_title)}</b>\n"
            "Order: topic by topic, oldest topic first. Each topic name is posted and pinned, "
            "then its messages follow. The General topic is skipped.",
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("✅ Start", callback_data="job:start"),
                InlineKeyboardButton("✖ Cancel", callback_data="job:cancel"),
            ]]),
        )


@app.on_message(filters.command("mixforward") & filters.private)
async def mixforward_command(client: Client, message: Message):
    if not await begin_session(message, MODE_MIX):
        return
    await message.reply_text(
        "🔀 <b>Mix Forward</b>\n\n"
        "Forwards a range in the order of the number each caption starts with, "
        "even if the source channel is mixed up.\n\n"
        "<b>Step 1/3:</b> Forward (or send the link of) the <b>first message</b> of the range "
        "from the <b>source channel</b>.",
        parse_mode=ParseMode.HTML,
    )


@app.on_message(filters.command("live") & filters.private)
async def live_command(client: Client, message: Message):
    user_id = message.from_user.id
    if not await is_admin(user_id):
        await deny_access(message)
        return

    saved = [d for d in paused_docs.values() if d.get("admin_id", d["_id"]) == user_id]
    if saved:  # offer to resume tasks that were interrupted by a restart
        lines = ["♻️ <b>Saved live tasks</b>\n"]
        rows = []
        for doc in saved:
            lines.append(
                f"• <code>#{doc['_id']}</code> {html.escape(doc['source_title'])} → "
                f"{html.escape(doc['target_title'])} (forwarded {doc.get('forwarded', 0)})"
            )
            rows.append([
                InlineKeyboardButton(f"▶ Resume #{doc['_id']}", callback_data=f"live:resume:{doc['_id']}"),
                InlineKeyboardButton("🗑 Discard", callback_data=f"live:discard:{doc['_id']}"),
            ])
        rows.append([InlineKeyboardButton("🆕 Start new live task", callback_data="live:new")])
        await message.reply_text(
            "\n".join(lines), parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(rows)
        )
        return

    if not await begin_session(message, MODE_LIVE):
        return
    await message.reply_text(LIVE_STEP_1, parse_mode=ParseMode.HTML)


LIVE_STEP_1 = (
    "🔴 <b>Live Forward</b>\n\n"
    "<b>Step 1/2:</b> Forward (or send the link of) the message of the <b>source channel</b> to start from. "
    "That message and everything posted after it will be forwarded as it arrives."
)


async def schedule_entry(message: Message, opener) -> None:
    """Admin check shared by the schedule commands."""
    user_id = message.from_user.id
    if not await is_admin(user_id):
        await deny_access(message)
        return
    await opener(user_id, reply_via(message))


@app.on_message(filters.command("daily_schedule") & filters.private & admin_filter)
async def daily_schedule_command(client: Client, message: Message):
    await schedule_entry(message, open_hub)


@app.on_message(filters.command("add_channel") & filters.private & admin_filter)
async def add_channel_command(client: Client, message: Message):
    await schedule_entry(message, open_add_channel)


@app.on_message(filters.command("quick_schedule") & filters.private & admin_filter)
async def quick_schedule_command(client: Client, message: Message):
    await schedule_entry(message, open_quick)


@app.on_message(filters.command("schedules") & filters.private & admin_filter)
async def schedules_command(client: Client, message: Message):
    await schedule_entry(message, open_schedules)


@app.on_message(filters.command("txt_checker") & filters.private)
async def txt_checker_command(client: Client, message: Message):
    if not await begin_session(message, MODE_TXTCHECK):
        return
    await message.reply_text(
        "📄 <b>TXT Checker</b>\n\n"
        "Reads the videos and PDFs already uploaded in a channel and removes them "
        "from a TXT of links, so only the new links remain.\n\n"
        "<b>Step 1/3:</b> Forward (or send the link of) the <b>first message</b> of the batch from the channel.\n\n"
        "<i>The bot must be an admin of that channel.</i>",
        parse_mode=ParseMode.HTML,
    )


@app.on_message(filters.command(["txt_update", "txt_updet"]) & filters.private)
async def txt_update_command(client: Client, message: Message):
    if not await begin_session(message, MODE_TXTUPDATE):
        return
    sessions[message.from_user.id].step = STEP_AWAIT_OLD_TXT
    await message.reply_text(
        "📄 <b>TXT Update</b>\n\n"
        "Compares an old TXT with a new one and gives you a TXT with only the new links.\n\n"
        "<b>Step 1/2:</b> Send the <b>old TXT</b> file.",
        parse_mode=ParseMode.HTML,
    )


@app.on_message(filters.command(["connect_txt", "connecttxt"]) & filters.private)
async def connect_txt_command(client: Client, message: Message):
    if not await begin_session(message, MODE_TXTMERGE):
        return
    sessions[message.from_user.id].step = STEP_AWAIT_MERGE_MANY
    await message.reply_text(
        "🔗 <b>Connect TXT</b>\n\n"
        "Send as many TXT files as you need, one after another. They are joined in the order you send them, "
        "every line stays exactly as it is, and the new file keeps the name of the first file.\n\n"
        f"Send at least <b>{MERGE_MIN_FILES}</b> files, then tap <b>Done</b>.",
        parse_mode=ParseMode.HTML,
    )


@app.on_message(filters.command("index") & filters.private)
async def index_command(client: Client, message: Message):
    if not await begin_session(message, MODE_INDEX):
        return
    await message.reply_text(
        "📑 <b>Index Builder</b>\n\n"
        "<b>Step 1/3:</b> Forward (or send the link of) the <b>first message</b> of the batch from the channel.\n\n"
        "<i>Nothing is forwarded or deleted; only an index is posted.</i>",
        parse_mode=ParseMode.HTML,
    )


@app.on_message(filters.command("delete") & filters.private)
async def delete_command(client: Client, message: Message):
    if not await begin_session(message, MODE_DELETE):
        return
    await message.reply_text(
        "🗑 <b>Bulk Delete</b>\n\n"
        "<b>Step 1/2:</b> Forward (or send the link of) the <b>first message</b> of the range you want to delete "
        "from the channel.\n\n"
        "<i>The bot must be an admin of that channel with the Delete messages permission.</i>",
        parse_mode=ParseMode.HTML,
    )


def describe_job(job: Session) -> str:
    total = job.end_id - job.start_id + 1
    source = html.escape(job.source_title)
    state = " <i>(stopping…)</i>" if job.cancel else ""
    if job.mode == MODE_FORWARD:
        text = f"📨 Forward <code>#{job.job_id}</code>: {source} → {html.escape(job.target_title)} ({total} IDs)"
    elif job.mode == MODE_DELETE:
        text = f"🗑 Delete <code>#{job.job_id}</code>: {source} ({total} IDs)"
    elif job.mode == MODE_BROADCAST:
        text = f"📢 Broadcast <code>#{job.job_id}</code>"
    elif job.mode == MODE_TOPIC:
        text = f"📂 Topic forward <code>#{job.job_id}</code>: {source} → {html.escape(job.target_title)}"
    elif job.mode == MODE_MIX:
        text = f"🔀 Mix forward <code>#{job.job_id}</code>: {source} → {html.escape(job.target_title)} ({total} IDs)"
    elif job.mode == MODE_TXTCHECK:
        text = f"📄 TXT check <code>#{job.job_id}</code>: {source} ({total} IDs)"
    else:
        text = f"📑 Index <code>#{job.job_id}</code>: {source} ({total} IDs)"
    return text + state


def describe_live(task: LiveTask) -> str:
    return (
        f"🔴 Live <code>#{task.task_id}</code>: {html.escape(task.source_title)} → "
        f"{html.escape(task.target_title)} (forwarded {task.forwarded})"
    )


def tasks_view(admin_id: int, heading: str) -> Tuple[str, Optional[InlineKeyboardMarkup]]:
    """Text and buttons listing every task the admin currently has running."""
    lines, rows = [heading, ""], []
    for job in running_jobs.values():
        if job.admin_id == admin_id:
            lines.append(describe_job(job))
            rows.append([InlineKeyboardButton(f"⏹ Stop #{job.job_id}", callback_data=f"task:stop:j:{job.job_id}")])
    for task in live_tasks.values():
        if task.admin_id == admin_id:
            lines.append(describe_live(task))
            rows.append([InlineKeyboardButton(f"🔴 Open panel #{task.task_id}", callback_data=f"task:open:l:{task.task_id}")])
    if not rows:
        return "No tasks are running.", None
    return "\n".join(lines), InlineKeyboardMarkup(rows)


@app.on_message(filters.command("tasks") & filters.private & admin_filter)
async def tasks_command(client: Client, message: Message):
    text, markup = tasks_view(message.from_user.id, "📋 <b>Running tasks</b>")
    await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)


@app.on_message(filters.command(["stop", "cancel"]) & filters.private & admin_filter)
async def stop_command(client: Client, message: Message):
    user_id = message.from_user.id
    if user_id in sessions:  # a setup wizard is open: cancel it
        sessions.pop(user_id, None)
        await message.reply_text("Cancelled. Send /start to see the available commands.")
        return

    jobs = [job for job in running_jobs.values() if job.admin_id == user_id]
    lives = [task for task in live_tasks.values() if task.admin_id == user_id]
    if not jobs and not lives:
        hint = " Saved live tasks can be resumed or discarded with /live." if any(
            d.get("admin_id", d["_id"]) == user_id for d in paused_docs.values()
        ) else ""
        await message.reply_text("There is no active task to stop." + hint)
    elif len(jobs) + len(lives) == 1:  # exactly one task: stop it straight away
        if jobs:
            jobs[0].cancel = True
            await message.reply_text("🛑 Stop requested. The task will halt after the current batch.")
        else:
            lives[0].stop = True
            lives[0].wake.set()
            await message.reply_text("🛑 Stopping live forwarding. No index will be built.")
    else:
        text, markup = tasks_view(user_id, "Which task do you want to stop?")
        await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)


@app.on_callback_query(admin_filter & filters.regex(r"^task:"))
async def task_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    _, action, kind, ident = query.data.split(":", 3)
    expired = "This task is no longer running."

    if kind == "j":
        job = running_jobs.get(int(ident))
        if not job or job.admin_id != user_id:
            await query.answer(expired, show_alert=True)
            return
        job.cancel = True
        await query.answer("Stop requested")
        text, markup = tasks_view(user_id, "📋 <b>Running tasks</b>")
        await safe_edit(query.message, text, parse_mode=ParseMode.HTML, reply_markup=markup)
    else:
        task = live_tasks.get(ident)
        if not task or task.admin_id != user_id:
            await query.answer(expired, show_alert=True)
            return
        task.status = await query.message.edit_text(
            live_panel_text(task), parse_mode=ParseMode.HTML, reply_markup=live_panel_markup(task)
        )
        await query.answer()


@app.on_message(filters.command("add") & filters.private)
async def add_admin_command(client: Client, message: Message):
    if message.from_user.id != OWNER_ID:
        await message.reply_text("⛔ Only the owner can add admins.")
        return
    if len(message.command) < 2 or not message.command[1].lstrip("-").isdigit():
        await message.reply_text("Usage: <code>/add &lt;user_id&gt;</code>", parse_mode=ParseMode.HTML)
        return
    user_id = int(message.command[1])
    await admins_col.update_one({"_id": user_id}, {"$set": {"added_by": OWNER_ID}}, upsert=True)
    await message.reply_text(f"✅ Admin added: <code>{user_id}</code>", parse_mode=ParseMode.HTML)


@app.on_message(filters.command("remove") & filters.private)
async def remove_admin_command(client: Client, message: Message):
    if message.from_user.id != OWNER_ID:
        await message.reply_text("⛔ Only the owner can remove admins.")
        return
    if len(message.command) < 2 or not message.command[1].lstrip("-").isdigit():
        await message.reply_text("Usage: <code>/remove &lt;user_id&gt;</code>", parse_mode=ParseMode.HTML)
        return
    user_id = int(message.command[1])
    result = await admins_col.delete_one({"_id": user_id})
    text = "✅ Admin removed." if result.deleted_count else "That user is not an admin."
    await message.reply_text(text)


@app.on_message(filters.command("admins") & filters.private)
async def list_admins_command(client: Client, message: Message):
    if message.from_user.id != OWNER_ID:
        await message.reply_text("⛔ Only the owner can view the admin list.")
        return
    ids = [doc["_id"] async for doc in admins_col.find()]
    lines = [f"👑 Owner: <code>{OWNER_ID}</code>"] + [f"• <code>{i}</code>" for i in ids]
    await message.reply_text("\n".join(lines), parse_mode=ParseMode.HTML)


# ---------------------------------------------------------------------------
# Setup wizard (forwarded messages from the admin)
# ---------------------------------------------------------------------------
COMMANDS = [
    "start", "forward", "mixforward", "live", "daily_schedule", "add_channel", "quick_schedule", "schedules", "index", "delete", "txt_checker", "txt_update", "txt_updet", "connect_txt", "connecttxt",
    "tasks", "stop", "cancel", "add", "remove", "admins", "log", "log_forward", "broadcast",
    "fban", "funban", "fbanlist", "topic_forward", "check_channel", "login", "logout", "login_backup", "backup_stop",
    "login_forward", "login_mixforward", "login_topic_forward", "login_live",
]


def index_confirmation(session: Session) -> Tuple[str, InlineKeyboardMarkup]:
    total = session.end_id - session.start_id + 1
    where = "the same channel" if session.target_id == session.source_id else html.escape(session.target_title)
    text = (
        "📋 <b>Please confirm</b>\n\n"
        f"Channel: <b>{html.escape(session.source_title)}</b>\n"
        f"Range: <code>{session.start_id} → {session.end_id}</code> ({total} IDs)\n"
        f"Index will be posted in: <b>{where}</b>\n\n"
        "No messages will be forwarded or deleted."
    )
    markup = InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ Build index", callback_data="idx:start"),
        InlineKeyboardButton("✖ Cancel", callback_data="idx:cancel"),
    ]])
    return text, markup


async def handle_live_target(client: Client, message: Message, session: Session, chat, title: str) -> None:
    """Last wizard step of /live: either re-link a saved task or ask for confirmation."""
    user_id = message.from_user.id

    if session.resume_doc:
        if chat.id != session.resume_doc["target_id"]:
            await message.reply_text("This is not the saved target channel. Forward (or send the link of) a message from it.")
            return
        task = LiveTask.from_doc(session.resume_doc)
        sessions.pop(user_id, None)
        paused_docs.pop(task.task_id, None)
        status = await message.reply_text(
            live_panel_text(task, "\n\n▶ Resumed."), parse_mode=ParseMode.HTML, reply_markup=live_panel_markup(task)
        )
        await start_live_task(account_client(client, task.use_account), task, status)
        return

    if chat.id == session.source_id:
        await message.reply_text("Target must be a different channel from the source.")
        return
    session.target_id, session.target_title = chat.id, title
    session.step = STEP_AWAIT_CONFIRM
    await message.reply_text(
        "📋 <b>Please confirm</b>\n\n"
        f"Source: <b>{html.escape(session.source_title)}</b>\n"
        f"Target: <b>{html.escape(session.target_title)}</b>\n"
        f"Starts from message: <code>{session.start_id}</code> (included)\n\n"
        "New posts will be forwarded automatically. You decide when it is complete.",
        parse_mode=ParseMode.HTML,
        reply_markup=InlineKeyboardMarkup([[
            InlineKeyboardButton("🔴 Start live", callback_data="live:start"),
            InlineKeyboardButton("✖ Cancel", callback_data="live:cancel"),
        ]]),
    )


async def handle_txt_document(client: Client, message: Message, session: Session) -> None:
    """Receive a TXT file for /txt_checker or /txt_update."""
    user_id = message.from_user.id
    document = message.document
    name = (document.file_name if document else "") or ""
    if not document or not name.lower().endswith(".txt"):
        await message.reply_text("Please send the file as a <b>.txt</b> document.", parse_mode=ParseMode.HTML)
        return
    if document.file_size and document.file_size > MAX_TXT_BYTES:
        await message.reply_text("That file is too large. The limit is 20 MB.")
        return

    downloaded = await with_retry(lambda: client.download_media(message, in_memory=True))
    text = decode_txt(bytes(downloaded.getbuffer()))

    if session.step == STEP_AWAIT_MERGE_MANY:
        session.txt_parts.append((name, text))
        await message.reply_text(
            f"➕ File <code>{len(session.txt_parts)}</code> received "
            f"(<code>{len(parse_txt(text))}</code> lines).\n"
            "Send the next TXT, or tap <b>Done</b> when all files are in.",
            parse_mode=ParseMode.HTML,
            reply_markup=merge_panel_markup(),
        )
    elif session.step == STEP_AWAIT_OLD_TXT:
        session.txt_text, session.txt_name = text, name
        session.step = STEP_AWAIT_NEW_TXT
        await message.reply_text(
            f"✅ Old TXT received (<code>{len(parse_txt(text))}</code> lines).\n\n"
            "<b>Step 2/2:</b> Send the <b>new TXT</b> file.",
            parse_mode=ParseMode.HTML,
        )
    elif session.step == STEP_AWAIT_NEW_TXT:
        sessions.pop(user_id, None)
        await run_txt_update(client, message, session, text, name)
    else:  # STEP_AWAIT_TXT: /txt_checker
        session.txt_text, session.txt_name = text, name
        register_job(session, user_id)
        status = await message.reply_text("⏳ Reading the channel…")
        task = asyncio.create_task(run_txt_checker(client, user_id, session, status))
        background_tasks.add(task)
        task.add_done_callback(background_tasks.discard)


@app.on_message(filters.private & admin_filter & ~filters.command(COMMANDS))
async def wizard_handler(client: Client, message: Message):
    session = sessions.get(message.from_user.id)
    if not session or session.step in (STEP_RUNNING, STEP_AWAIT_CONFIRM):
        return

    if session.mode == MODE_LOG:
        await handle_log_input(client, message, session)
        return

    if session.mode == MODE_LOGIN:
        await handle_login_input(client, message, session)
        return

    if session.mode == MODE_BACKUP and session.step == STEP_BACKUP_DATE:
        await handle_backup_date(message, session)
        return

    if session.mode == MODE_BROADCAST:
        await handle_broadcast_input(client, message, session)
        return

    if session.mode == MODE_DAILY:
        await handle_daily_input(client, message, session)
        return

    if session.step in (STEP_AWAIT_TXT, STEP_AWAIT_OLD_TXT, STEP_AWAIT_NEW_TXT,
                        STEP_AWAIT_MERGE_MANY):
        await handle_txt_document(client, message, session)
        return

    try:
        origin = await resolve_origin(account_client(client, session.use_account), message)
    except LinkError as exc:
        await message.reply_text(html.escape(str(exc)), parse_mode=ParseMode.HTML)
        return
    if origin is None:
        await message.reply_text(
            f"Please forward a message from the channel, or send a message link (for example {LINK_EXAMPLE}).",
            parse_mode=ParseMode.HTML,
        )
        return
    chat, msg_id = origin
    title = getattr(chat, "title", None) or str(chat.id)

    if session.mode == MODE_TOPIC:
        await handle_topic_input(client, message, session, chat, title)
        return

    if session.mode == MODE_BACKUP and session.step == STEP_BACKUP_TARGET:
        await handle_backup_target(message, session, chat, title)
        return

    # Open access: a source needs a member, while deleting or indexing in a channel needs an admin.
    if session.step in (STEP_AWAIT_START, STEP_AWAIT_TARGET):
        needs_admin = session.step == STEP_AWAIT_TARGET or session.mode in (MODE_DELETE, MODE_INDEX)
        problem = await check_channel_access(client, message.from_user.id, chat, admin_required=needs_admin)
        if problem:
            await message.reply_text(problem, parse_mode=ParseMode.HTML)
            return

    if session.step == STEP_AWAIT_START:
        if session.mode == MODE_LIVE:
            if session.resume_doc and chat.id != session.resume_doc["source_id"]:
                await message.reply_text("This is not the saved source channel. Forward (or send the link of) a message from it.")
                return
            session.source_id, session.source_title, session.start_id = chat.id, title, msg_id
            session.step = STEP_AWAIT_TARGET
            if session.resume_doc:
                intro = f"✅ Source channel <b>{html.escape(title)}</b> re-linked."
            else:
                intro = (
                    f"✅ Live forwarding will start from message <code>{msg_id}</code> "
                    f"of <b>{html.escape(title)}</b> (this message is included)."
                )
            await message.reply_text(
                intro + "\n\n<b>Step 2/2:</b> Forward (or send the link of) any message from the <b>target channel</b>.",
                parse_mode=ParseMode.HTML,
            )
            return

        session.source_id, session.source_title, session.start_id = chat.id, title, msg_id
        session.step = STEP_AWAIT_END
        step_label = "2/2" if session.mode == MODE_DELETE else "2/3"
        await message.reply_text(
            f"✅ Start set to message <code>{msg_id}</code> of <b>{html.escape(title)}</b>.\n\n"
            f"<b>Step {step_label}:</b> Forward (or send the link of) the <b>last message</b> of the range "
            "from the same channel.",
            parse_mode=ParseMode.HTML,
        )

    elif session.step == STEP_AWAIT_END:
        if chat.id != session.source_id:
            await message.reply_text("This message is from a different channel. Forward it from the same channel.")
            return
        if msg_id < session.start_id:
            await message.reply_text("The last message must come after the first message. Try again.")
            return
        session.end_id = msg_id

        if session.mode == MODE_DELETE:
            session.step = STEP_AWAIT_CONFIRM
            total = session.end_id - session.start_id + 1
            await message.reply_text(
                "⚠️ <b>Confirm deletion</b>\n\n"
                f"Channel: <b>{html.escape(session.source_title)}</b>\n"
                f"Range: <code>{session.start_id} → {session.end_id}</code> ({total} IDs)\n\n"
                "Every message in this range (videos, PDFs, text, everything) will be "
                "<b>permanently deleted</b>. This cannot be undone.",
                parse_mode=ParseMode.HTML,
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("🗑 Delete", callback_data="del:start"),
                    InlineKeyboardButton("✖ Cancel", callback_data="del:cancel"),
                ]]),
            )
            return

        if session.mode == MODE_TXTCHECK:
            session.step = STEP_AWAIT_TXT
            await message.reply_text(
                f"✅ End set to message <code>{msg_id}</code>.\n\n"
                "<b>Step 3/3:</b> Send the <b>new TXT</b> file.",
                parse_mode=ParseMode.HTML,
            )
            return

        session.step = STEP_AWAIT_TARGET
        if session.mode == MODE_INDEX:
            await message.reply_text(
                f"✅ End set to message <code>{msg_id}</code>.\n\n"
                "<b>Step 3/3:</b> Where should the index be posted?\n"
                "• Tap <b>Same channel</b>, or\n"
                "• Forward (or send the link of) any message from another channel.",
                parse_mode=ParseMode.HTML,
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("📍 Same channel", callback_data="idx:same"),
                ]]),
            )
            return
        await message.reply_text(
            f"✅ End set to message <code>{msg_id}</code>.\n\n"
            "<b>Step 3/3:</b> Forward (or send the link of) any message from the <b>target channel</b>.",
            parse_mode=ParseMode.HTML,
        )

    elif session.step == STEP_AWAIT_TARGET:
        if session.mode == MODE_LIVE:
            await handle_live_target(client, message, session, chat, title)
            return
        if session.mode in (MODE_FORWARD, MODE_MIX) and chat.id == session.source_id:
            await message.reply_text("Target must be a different channel from the source.")
            return
        session.target_id, session.target_title = chat.id, title
        session.step = STEP_AWAIT_CONFIRM

        if session.mode == MODE_INDEX:
            text, markup = index_confirmation(session)
            await message.reply_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
            return

        total = session.end_id - session.start_id + 1
        await message.reply_text(
            "📋 <b>Please confirm</b>\n\n"
            + account_line(session)
            + f"Source: <b>{html.escape(session.source_title)}</b>\n"
            f"Target: <b>{html.escape(session.target_title)}</b>\n"
            f"Range: <code>{session.start_id} → {session.end_id}</code> ({total} IDs)"
            + ("\nOrder: by the number each caption starts with" if session.mode == MODE_MIX else ""),
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup([[
                InlineKeyboardButton("✅ Start", callback_data="job:start"),
                InlineKeyboardButton("✖ Cancel", callback_data="job:cancel"),
            ]]),
        )


MODE_BY_PREFIX = {
    "job": (MODE_FORWARD, MODE_MIX, MODE_TOPIC), "del": (MODE_DELETE,), "idx": (MODE_INDEX,), "bc": (MODE_BROADCAST,),
}
JOB_RUNNERS = {
    MODE_FORWARD: run_job, MODE_MIX: run_mix_job, MODE_TOPIC: run_topic_job,
    MODE_DELETE: run_delete_job, MODE_INDEX: run_index_job,
    MODE_BROADCAST: run_broadcast_job,
}
EXPIRED_TEXT = "This request has expired. Send /start to see the available commands."


@app.on_callback_query(admin_filter & filters.regex(r"^txtm:"))
async def txt_merge_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    session = sessions.get(user_id)
    action = query.data.split(":", 1)[1]
    if session is None or session.step != STEP_AWAIT_MERGE_MANY:
        await query.answer("This session has ended. Send /connect_txt to start again.", show_alert=True)
        return
    if action == "cancel":
        sessions.pop(user_id, None)
        await query.message.edit_text("✖️ Cancelled. No file was created.")
        await query.answer()
        return
    if len(session.txt_parts) < MERGE_MIN_FILES:
        await query.answer(f"Send at least {MERGE_MIN_FILES} TXT files first.", show_alert=True)
        return
    sessions.pop(user_id, None)
    await query.answer("Joining the files…")
    await query.message.edit_text("⏳ Joining the files…")
    await run_txt_merge(client, user_id, session)


@app.on_callback_query(admin_filter & filters.regex(r"^(job|del|idx|bc):"))
async def job_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    session = sessions.get(user_id)
    prefix, action = query.data.split(":", 1)

    if not session or session.mode not in MODE_BY_PREFIX[prefix] or session.step == STEP_RUNNING:
        await query.answer(EXPIRED_TEXT, show_alert=True)
        return

    if action == "cancel":
        sessions.pop(user_id, None)
        await query.message.edit_text("Cancelled. Send /start to see the available commands.")
        await query.answer()
        return

    # Index mode: post the index in the same channel as the batch.
    if prefix == "idx" and action == "same":
        if session.step != STEP_AWAIT_TARGET:
            await query.answer(EXPIRED_TEXT, show_alert=True)
            return
        session.target_id, session.target_title = session.source_id, session.source_title
        session.step = STEP_AWAIT_CONFIRM
        text, markup = index_confirmation(session)
        await query.message.edit_text(text, parse_mode=ParseMode.HTML, reply_markup=markup)
        await query.answer()
        return

    if session.step != STEP_AWAIT_CONFIRM:
        await query.answer(EXPIRED_TEXT, show_alert=True)
        return

    register_job(session, user_id)
    await query.answer("Started")
    status = await query.message.edit_text("⏳ Starting…")
    task = asyncio.create_task(JOB_RUNNERS[session.mode](account_client(client, session.use_account), user_id, session, status))
    background_tasks.add(task)
    task.add_done_callback(background_tasks.discard)


def confirm_complete_markup(task_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[
        InlineKeyboardButton("✅ Yes, build index", callback_data=f"live:do_complete:{task_id}"),
        InlineKeyboardButton("↩ Back", callback_data=f"live:back:{task_id}"),
    ]])


def confirm_stop_markup(task_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[
        InlineKeyboardButton("⏹ Yes, stop", callback_data=f"live:do_stop:{task_id}"),
        InlineKeyboardButton("↩ Back", callback_data=f"live:back:{task_id}"),
    ]])


@app.on_callback_query(admin_filter & filters.regex(r"^live:"))
async def live_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    parts = query.data.split(":")
    action = parts[1]
    ident = parts[2] if len(parts) > 2 else None
    expired = "This request has expired. Send /live to continue."

    # ---- wizard confirmation -------------------------------------------------
    if action in ("start", "cancel"):
        session = sessions.get(user_id)
        if not session or session.mode != MODE_LIVE or session.step != STEP_AWAIT_CONFIRM:
            await query.answer(expired, show_alert=True)
            return
        if action == "cancel":
            sessions.pop(user_id, None)
            await query.message.edit_text("Cancelled. Send /start to see the available commands.")
            await query.answer()
            return
        task = LiveTask(
            task_id=secrets.token_hex(3),
            admin_id=user_id,
            source_id=session.source_id, source_title=session.source_title,
            target_id=session.target_id, target_title=session.target_title,
            start_id=session.start_id, next_id=session.start_id,
            use_account=session.use_account,
        )
        sessions.pop(user_id, None)
        status = await query.message.edit_text(
            live_panel_text(task), parse_mode=ParseMode.HTML, reply_markup=live_panel_markup(task)
        )
        await query.answer("Live forwarding started")
        await start_live_task(account_client(client, task.use_account), task, status)
        return

    # ---- start a new task from the saved-tasks screen ---------------------------
    if action == "new":
        if count_admin_tasks(user_id) >= MAX_TASKS_PER_ADMIN:
            await query.answer("You have reached the task limit. Use /tasks.", show_alert=True)
            return
        sessions[user_id] = Session(mode=MODE_LIVE, use_account=take_account_flag(user_id))
        await query.message.edit_text(LIVE_STEP_1, parse_mode=ParseMode.HTML)
        await query.answer()
        return

    # ---- resume / discard a task saved before a restart ---------------------------
    if action in ("resume", "discard"):
        doc = paused_docs.get(ident)
        if not doc or doc.get("admin_id", doc["_id"]) != user_id:
            await query.answer(expired, show_alert=True)
            return
        if action == "resume":
            sessions[user_id] = Session(mode=MODE_LIVE, resume_doc=doc)
            await query.message.edit_text(
                "♻️ <b>Resume live forwarding</b>\n\n"
                f"<b>Step 1/2:</b> Forward (or send the link of) any message from the source channel "
                f"(<b>{html.escape(doc['source_title'])}</b>) so the bot can reconnect to it.",
                parse_mode=ParseMode.HTML,
            )
        else:
            await forget_live_task(ident)
            await query.message.edit_text("🗑 The saved live task has been discarded.")
        await query.answer()
        return

    # ---- control panel of a running task --------------------------------------
    task = live_tasks.get(ident)
    if not task or task.admin_id != user_id:
        await query.answer(expired, show_alert=True)
        return

    if action == "ask_complete":
        await query.message.edit_text(
            f"✅ <b>Finish live forwarding</b> <code>#{task.task_id}</code>?\n\n"
            "The bot will forward whatever is still pending, then post the index "
            "and end the task.",
            parse_mode=ParseMode.HTML, reply_markup=confirm_complete_markup(task.task_id),
        )
    elif action == "ask_stop":
        await query.message.edit_text(
            f"⏹ <b>Stop live forwarding</b> <code>#{task.task_id}</code>?\n\n"
            "The task ends and <b>no index</b> is built.",
            parse_mode=ParseMode.HTML, reply_markup=confirm_stop_markup(task.task_id),
        )
    elif action == "back":
        await query.message.edit_text(
            live_panel_text(task), parse_mode=ParseMode.HTML, reply_markup=live_panel_markup(task)
        )
    elif action == "do_complete":
        task.complete = True
        task.wake.set()
        await query.message.edit_text("⏳ Finishing: forwarding the remaining messages and building the index…")
    elif action == "do_stop":
        task.stop = True
        task.wake.set()
        await query.message.edit_text("🛑 Stopping live forwarding…")
    await query.answer()


@app.on_message(filters.channel)
async def source_channel_listener(client: Client, message: Message):
    """Wake the live tasks whose source channel just received a post."""
    for task in live_tasks.values():
        if task.source_id == message.chat.id:
            task.notify(message.id)


@app.on_callback_query(admin_filter & filters.regex(r"^home:"))
async def home_callback(client: Client, query: CallbackQuery):
    """Buttons of the /start menu: each opens the tool in a new message."""
    openers = {"daily": open_hub, "quick": open_quick, "addch": open_add_channel, "list": open_schedules}
    opener = openers.get(query.data.split(":", 1)[1])
    if opener:
        await opener(query.from_user.id, reply_via(query.message))
    await query.answer()


@app.on_callback_query(admin_filter & filters.regex(r"^qs:"))
async def quick_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    parts = query.data.split(":", 2)
    action = parts[1]
    arg = parts[2] if len(parts) > 2 else None
    session = sessions.get(user_id)
    expired = "This request has expired. Send /quick_schedule to start again."
    show = edit_via(query.message)

    if action == "undo":
        record = quick_sends.pop(arg, None)
        if not record or record["owner"] != user_id:
            await query.answer("This send can no longer be undone.", show_alert=True)
            return
        removed = await remove_posts(client, {"posted": record["posted"]})
        await show(
            heading("↩️", "UNDONE") + f"\n🗑 Removed <code>{removed}</code> post(s) from your channels.",
            InlineKeyboardMarkup([[btn("⚡ Send another", "qs:again"), btn("⬅ Hub", "ds:menu")]]),
        )
        await query.answer("Removed")
        return
    if action == "again":
        await open_quick(user_id, show)
        await query.answer()
        return
    if action == "cancel":
        await open_hub(user_id, show)
        await query.answer()
        return

    if not session or session.mode != MODE_DAILY or not session.ds.get("quick"):
        await query.answer(expired, show_alert=True)
        return
    data = session.ds
    channels = await owner_channels(user_id)
    data["selected"] &= {c["chat_id"] for c in channels}  # channels may have been removed meanwhile

    async def show_confirm() -> None:
        session.step = STEP_QS_CONFIRM
        await show(*quick_confirm_screen(data, channels))

    async def show_selection() -> None:
        await show(
            heading("📡", "CHOOSE CHANNELS") + "\nTap the channels that should get this message:",
            selection_markup(channels, data["selected"], "✔ Done", prefix="qs", cancel_label="↩ Back", cancel_data="qs:seldone"),
        )

    if action == "choose":
        session.step = STEP_QS_SELECT
        await show_selection()
    elif action in ("tg", "all") and session.step == STEP_QS_SELECT:
        if action == "tg":
            data["selected"] ^= {int(arg)}
        else:
            data["selected"] = set() if len(data["selected"]) >= len(channels) else {c["chat_id"] for c in channels}
        await show_selection()
    elif action == "seldone":
        if not data["selected"]:
            await query.answer("Select at least one channel.", show_alert=True)
            return
        await show_confirm()
    elif action == "silent" and session.step == STEP_QS_CONFIRM:
        data["silent"] = not data.get("silent")
        await show_confirm()
    elif action == "edit" and session.step == STEP_QS_CONFIRM:
        session.step = STEP_QS_EDIT
        await show(
            heading("✏️", "EDIT MESSAGE") + "\nSend the new message. It replaces the current one.",
            InlineKeyboardMarkup([[btn("↩ Back", "qs:seldone")]]),
        )
    elif action == "send" and session.step == STEP_QS_CONFIRM:
        if not data["selected"]:
            await query.answer("Select at least one channel.", show_alert=True)
            return
        targets = sorted(data["selected"])
        await show(heading("⚡", "QUICK SEND") + f"\n⏳ Sending to <code>{len(targets)}</code> channel(s)…", None)
        posted, failures = await copy_to_channels(
            client, targets, data["source_chat"], data["source_msg_id"], bool(data.get("silent"))
        )
        sessions.pop(user_id, None)
        titles = {c["chat_id"]: c["title"] for c in channels}
        lines = [
            heading("⚡", "QUICK SEND", "done"),
            f"✅  Sent to <code>{len(posted)}</code> of <code>{len(targets)}</code> channels",
        ]
        if failures:
            lines.append("\n⚠️ <b>Failed</b>")
            lines += [f"•  {html.escape(titles.get(cid, str(cid)))}: <code>{reason}</code>" for cid, reason in failures]
        rows = []
        if posted:
            token = secrets.token_hex(3)
            quick_sends[token] = {"owner": user_id, "posted": posted}
            while len(quick_sends) > 30:
                quick_sends.pop(next(iter(quick_sends)))
            rows.append([btn("🗑 Undo (delete these posts)", f"qs:undo:{token}")])
            lines.append(f"{DIVIDER}\n<i>Undo works until the bot restarts.</i>")
        rows.append([btn("⚡ Send another", "qs:again"), btn("⬅ Hub", "ds:menu")])
        await show("\n".join(lines), InlineKeyboardMarkup(rows))
    else:
        await query.answer(expired, show_alert=True)
        return
    await query.answer()


@app.on_callback_query(admin_filter & filters.regex(r"^ds:"))
async def daily_callback(client: Client, query: CallbackQuery):
    user_id = query.from_user.id
    parts = query.data.split(":", 2)
    action = parts[1]
    arg = parts[2] if len(parts) > 2 else None
    session = sessions.get(user_id)
    in_wizard = bool(session and session.mode == MODE_DAILY)
    expired = "This request has expired. Send /daily_schedule to continue."
    show = edit_via(query.message)

    async def show_menu() -> None:
        await show(*await menu_screen(user_id))

    async def show_detail(schedule_id: str) -> None:
        await show(*await detail_screen(user_id, schedule_id))

    # ---- navigation -----------------------------------------------------------
    if action == "menu":
        await open_hub(user_id, show)
    elif action == "channels":
        sessions.pop(user_id, None)
        await show(*await channels_screen(user_id))
    elif action == "list":
        await open_schedules(user_id, show)
    elif action == "view":
        sessions.pop(user_id, None)
        await show_detail(arg)
    elif action == "cancel":
        await open_hub(user_id, show)
    elif action == "quick":
        await open_quick(user_id, show)

    # ---- channels ---------------------------------------------------------------
    elif action == "addch":
        await open_add_channel(user_id, show)
    elif action == "addch_done":
        if not await owner_channels(user_id):
            await query.answer("Add at least one channel first.", show_alert=True)
            return
        sessions.pop(user_id, None)
        await show_menu()
    elif action == "rmch":
        channel = next((c for c in await owner_channels(user_id) if str(c["chat_id"]) == arg), None)
        if not channel:
            await query.answer(expired, show_alert=True)
            return
        used = sum(1 for s in await owner_schedules(user_id) if channel["chat_id"] in s["channel_ids"])
        await show(
            heading("🗑", "REMOVE CHANNEL") + f"\n<b>{html.escape(channel['title'])}</b>\n\n"
            f"It will also be removed from <code>{used}</code> schedule(s). Posts already in the channel stay.",
            InlineKeyboardMarkup([[btn("🗑 Remove", f"ds:rmchy:{arg}"), btn("↩ Back", "ds:channels")]]),
        )
    elif action == "rmchy":
        chat_id = int(arg)
        await channels_col.delete_one({"_id": f"{user_id}_{chat_id}"})
        for item in await owner_schedules(user_id):
            if chat_id in item["channel_ids"]:
                remaining = [c for c in item["channel_ids"] if c != chat_id]
                await schedules_col.update_one(
                    {"_id": item["_id"]},
                    {"$set": {"channel_ids": remaining, "active": item["active"] and bool(remaining)}},
                )
        await show(*await channels_screen(user_id))

    # ---- new schedule -------------------------------------------------------------
    elif action == "new":
        if not await owner_channels(user_id):
            await query.answer("Add your channels first.", show_alert=True)
            return
        sessions[user_id] = Session(mode=MODE_DAILY, step=STEP_DS_MESSAGE, ds={"selected": set(), "silent": False})
        await show(
            heading("➕", "NEW SCHEDULE") + "\nSend the message that should be posted every day "
            "(text, photo, video, PDF, anything).",
            InlineKeyboardMarkup([[btn("✖ Cancel", "ds:cancel")]]),
        )
    elif action in ("tg", "all", "seldone", "silent", "create", "createnow"):
        if not in_wizard or session.step not in (STEP_DS_SELECT, STEP_DS_CONFIRM):
            await query.answer(expired, show_alert=True)
            return
        data = session.ds
        channels = await owner_channels(user_id)
        if action == "tg":
            data["selected"] ^= {int(arg)}
        elif action == "all":
            data["selected"] = set() if len(data["selected"]) >= len(channels) else {c["chat_id"] for c in channels}
        elif action == "silent":
            data["silent"] = not data.get("silent")
            titles = {c["chat_id"]: c["title"] for c in channels}
            await show(*confirm_screen(data, [titles.get(cid, str(cid)) for cid in sorted(data["selected"])]))
            await query.answer()
            return
        elif action == "seldone":
            if not data["selected"]:
                await query.answer("Select at least one channel.", show_alert=True)
                return
            if data.get("schedule_id"):  # editing the channels of an existing schedule
                schedule_id = data["schedule_id"]
                await schedules_col.update_one({"_id": schedule_id}, {"$set": {"channel_ids": sorted(data["selected"])}})
                sessions.pop(user_id, None)
                await show_detail(schedule_id)
                await query.answer("Saved")
                return
            session.step = STEP_DS_TIME
            await show(
                heading("🕒", "DAILY TIME") + f"\nSend the time to post every day ({TZ_LABEL}), "
                "for example <code>09:00</code> or <code>9:30 pm</code>.",
                InlineKeyboardMarkup([[btn("✖ Cancel", "ds:cancel")]]),
            )
            await query.answer()
            return
        elif action in ("create", "createnow"):
            if session.step != STEP_DS_CONFIRM:
                await query.answer(expired, show_alert=True)
                return
            schedule_id = secrets.token_hex(3)
            doc = {
                "_id": schedule_id, "owner": user_id,
                "source_chat": data["source_chat"], "source_msg_id": data["source_msg_id"],
                "preview": data["preview"], "channel_ids": sorted(data["selected"]),
                "hour": data["hour"], "minute": data["minute"], "silent": bool(data.get("silent")),
                "active": True, "next_run": next_occurrence(data["hour"], data["minute"], utcnow()),
                "posted": {}, "last_run": None, "last_ok": None, "last_total": None, "created": utcnow(),
            }
            await schedules_col.insert_one(doc)
            sessions.pop(user_id, None)
            if action == "createnow":
                task = asyncio.create_task(run_scheduled_post(client, schedule_id, manual=True))
                background_tasks.add(task)
                task.add_done_callback(background_tasks.discard)
            await show_detail(schedule_id)
            await query.answer("Schedule created")
            return
        if session.step == STEP_DS_SELECT:  # refresh the ticks after a toggle
            editing = bool(data.get("schedule_id"))
            prompt = heading("📡", "CHOOSE CHANNELS") + "\n" + (
                "Select the channels:" if editing else
                "✅ Message saved. <b>Do not delete it from this chat</b> while the schedule is running.\n\n"
                "Select the channels that should get it:"
            )
            await show(prompt, selection_markup(channels, data["selected"], "💾 Save" if editing else "Next ➜"))
        await query.answer()
        return

    # ---- edit the message / change the time of an existing schedule ------------------------
    elif action in ("editnext", "editnow"):
        if not in_wizard or session.step != STEP_DS_EDIT_CHOICE:
            await query.answer(expired, show_alert=True)
            return
        data = session.ds
        schedule_id = data["schedule_id"]
        if not await get_schedule(schedule_id, user_id):
            await query.answer("This schedule no longer exists.", show_alert=True)
            return
        await schedules_col.update_one(
            {"_id": schedule_id},
            {"$set": {"source_chat": data["new_chat"], "source_msg_id": data["new_msg_id"], "preview": data["new_preview"]}},
        )
        sessions.pop(user_id, None)
        if action == "editnow":
            await show(heading("✏️", "EDIT MESSAGE", f"#{schedule_id}") + "\n⏳ Updating your channels…", None)
            await run_scheduled_post(client, schedule_id, manual=True)
        await show_detail(schedule_id)
        await query.answer("Message updated")
        return
    elif action in ("viewmsg", "edit", "time"):
        doc = await get_schedule(arg, user_id)
        if not doc:
            await query.answer("This schedule no longer exists.", show_alert=True)
            return
        if action == "viewmsg":
            try:
                await client.copy_message(user_id, doc["source_chat"], doc["source_msg_id"])
            except RPCError:
                await query.answer("The saved message is no longer available. Use Edit message to set a new one.", show_alert=True)
                return
            await query.message.reply_text(
                heading("✉️", "MESSAGE", f"#{arg}") + "\n👆 This is the message of the schedule.",
                parse_mode=ParseMode.HTML,
                reply_markup=InlineKeyboardMarkup([[btn("⬅ Back to schedule", f"ds:view:{arg}")]]),
            )
        elif action == "edit":
            sessions[user_id] = Session(mode=MODE_DAILY, step=STEP_DS_EDIT, ds={"schedule_id": arg})
            await show(
                heading("✏️", "EDIT MESSAGE", f"#{arg}") + "\nSend the new message. It will replace the current one.",
                InlineKeyboardMarkup([[btn("✖ Cancel", f"ds:view:{arg}")]]),
            )
        else:
            sessions[user_id] = Session(mode=MODE_DAILY, step=STEP_DS_TIME, ds={"schedule_id": arg, "retime": True})
            await show(
                heading("🕒", "CHANGE TIME", f"#{arg}")
                + f"\nCurrent time: <code>{doc['hour']:02d}:{doc['minute']:02d}</code> {TZ_LABEL}\n\n"
                "Send the new daily time, for example <code>09:00</code> or <code>9:30 pm</code>.",
                InlineKeyboardMarkup([[btn("✖ Cancel", f"ds:view:{arg}")]]),
            )

    # ---- managing one schedule ------------------------------------------------------
    elif action in ("now", "stop", "resume", "chs", "del", "delposts", "delonly"):
        doc = await get_schedule(arg, user_id)
        if not doc:
            await query.answer("This schedule no longer exists.", show_alert=True)
            return
        if action == "now":
            if arg in running_schedules:
                await query.answer("It is already being posted.", show_alert=True)
                return
            await query.answer("Posting…")
            await run_scheduled_post(client, arg, manual=True)
            await show_detail(arg)
            return
        if action == "stop":
            await schedules_col.update_one({"_id": arg}, {"$set": {"active": False}})
            await show_detail(arg)
        elif action == "resume":
            await schedules_col.update_one(
                {"_id": arg},
                {"$set": {"active": True, "next_run": next_occurrence(doc["hour"], doc["minute"], utcnow())}},
            )
            await show_detail(arg)
        elif action == "chs":
            channels = await owner_channels(user_id)
            existing = {c["chat_id"] for c in channels}
            selected = {cid for cid in doc["channel_ids"] if cid in existing}
            sessions[user_id] = Session(mode=MODE_DAILY, step=STEP_DS_SELECT, ds={"selected": selected, "schedule_id": arg})
            await show(heading("📡", "CHOOSE CHANNELS", f"#{arg}") + "\nSelect the channels:", selection_markup(channels, selected, "💾 Save"))
        elif action == "del":
            await show(
                heading("🗑", "DELETE SCHEDULE", f"#{arg}") + f"\nIt currently has <code>{len(doc.get('posted', {}))}</code> "
                "post(s) in your channels. Do you want them removed as well?",
                InlineKeyboardMarkup([
                    [btn("🗑 Delete schedule + remove posts", f"ds:delposts:{arg}")],
                    [btn("🗑 Delete schedule only", f"ds:delonly:{arg}")],
                    [btn("↩ Back", f"ds:view:{arg}")],
                ]),
            )
        else:  # delposts / delonly
            if action == "delposts":
                await remove_posts(client, doc)
            await schedules_col.delete_one({"_id": arg})
            await show(*await list_screen(user_id))
    await query.answer()


# ---------------------------------------------------------------------------
# Channel addresses across restarts. The bot logs in with an in-memory session, so after every
# restart Telegram has forgotten the access hash of each channel. Hashes are kept in MongoDB and
# loaded again at start-up.
# ---------------------------------------------------------------------------
def _raw_channel_id(chat_id: int) -> int:
    text = str(chat_id)
    return int(text[4:]) if text.startswith("-100") else abs(int(chat_id))


async def remember_peer(chat_id: int) -> None:
    """Store the access hash of a channel the bot can reach right now."""
    try:
        peer = await app.resolve_peer(chat_id)
    except Exception:  # noqa: BLE001 - not reachable right now; try again later
        return
    access_hash = getattr(peer, "access_hash", None)
    if access_hash is None or _saved_hashes.get(chat_id) == access_hash:
        return
    await peer_hashes_col.update_one({"_id": chat_id}, {"$set": {"hash": access_hash}}, upsert=True)
    _saved_hashes[chat_id] = access_hash


async def load_saved_peers() -> None:
    """Teach the running client how to reach every channel that was saved before the restart."""
    loaded = failed = 0
    async for doc in peer_hashes_col.find({}):
        chat_id, access_hash = doc["_id"], doc["hash"]
        try:
            result = await app.invoke(
                raw.functions.channels.GetChannels(
                    id=[raw.types.InputChannel(channel_id=_raw_channel_id(chat_id), access_hash=access_hash)]
                )
            )
            await app.fetch_peers(result.chats)
            _saved_hashes[chat_id] = access_hash
            loaded += 1
        except Exception as exc:  # noqa: BLE001
            failed += 1
            logger.warning("Could not load channel %s: %s", chat_id, exc)
    logger.info("Loaded %s saved channel address(es), %s failed", loaded, failed)


async def known_channel_ids() -> List[int]:
    ids = set()
    async for doc in fban_chats_col.find({}, {"_id": 1}):
        ids.add(doc["_id"])
    async for doc in live_col.find({}, {"source_id": 1, "target_id": 1}):
        ids.update(i for i in (doc.get("source_id"), doc.get("target_id")) if i)
    log_channel = await get_log_channel()
    if log_channel:
        ids.add(log_channel["chat_id"])
    return list(ids)


async def peer_loop() -> None:
    while True:
        try:
            for chat_id in await known_channel_ids():
                await remember_peer(chat_id)
        except Exception:  # noqa: BLE001
            logger.exception("Peer loop failed")
        await asyncio.sleep(PEER_LOOP_SECONDS)


@app.on_message(filters.channel, group=-2)
async def remember_channel_on_post(_, message):
    """A post seen in a channel teaches the bot that channel's address (no reply needed)."""
    if message.chat:
        await remember_peer(message.chat.id)
    message.continue_propagation()


async def main() -> None:
    await app.start()
    await load_saved_peers()
    await restore_user_account()
    scheduler = asyncio.create_task(scheduler_loop(app))
    peers = asyncio.create_task(peer_loop())
    try:
        await resume_live_tasks(app)
        await idle()
    finally:
        scheduler.cancel()
        peers.cancel()
        await stop_user_account()
        await app.stop()


if __name__ == "__main__":
    logger.info("Bulk Forward Bot starting")
    app.run(main())
