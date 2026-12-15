"""Persistent log-channel tasks.

Every forwarding task that copies to the log channel gets a short, permanent ID.
The source message IDs it copied are stored in MongoDB, so the task can be
re-forwarded to the log channel later, even after a restart."""
from __future__ import annotations

import secrets
from datetime import datetime, timezone
from typing import AsyncIterator, List, Optional

ID_ALPHABET = "23456789ABCDEFGHJKMNPQRSTUVWXYZ"   # no 0/O/1/I, so IDs are easy to read
ID_LENGTH = 5
LIST_LIMIT = 20


def _new_id() -> str:
    return "".join(secrets.choice(ID_ALPHABET) for _ in range(ID_LENGTH))


async def ensure_task(tasks_col, task_id: Optional[str], title: str, source_id: int) -> str:
    """Create the task record if it does not exist yet. Returns its ID.

    A task that resumes after a restart passes its old ID, so the record is reused."""
    if task_id is None:
        task_id = _new_id()
        while await tasks_col.find_one({"_id": task_id}, {"_id": 1}):
            task_id = _new_id()
    await tasks_col.update_one(
        {"_id": task_id},
        {"$setOnInsert": {
            "title": (title or "Untitled task")[:120],
            "source_id": source_id,
            "created": datetime.now(timezone.utc),
            "count": 0,
        }},
        upsert=True,
    )
    return task_id


async def add_items(tasks_col, items_col, task_id: str, ids: List[int]) -> None:
    """Store the source message IDs that were delivered to the log channel, in order."""
    if not ids:
        return
    await items_col.insert_one({"task_id": task_id, "ids": list(ids)})
    await tasks_col.update_one({"_id": task_id}, {"$inc": {"count": len(ids)}})


async def iter_batches(items_col, task_id: str) -> AsyncIterator[List[int]]:
    """Yield the stored message IDs of one task, batch by batch, in the order they were copied."""
    async for doc in items_col.find({"task_id": task_id}).sort("_id", 1):
        yield doc["ids"]


async def list_tasks(tasks_col) -> List[dict]:
    """The newest tasks first, running or finished."""
    return await tasks_col.find({}).sort("created", -1).limit(LIST_LIMIT).to_list(length=LIST_LIMIT)


async def get_task(tasks_col, task_id: str) -> Optional[dict]:
    return await tasks_col.find_one({"_id": task_id})
