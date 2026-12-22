import sqlite3
from contextlib import closing

BUILD = "local-v1"

def post(path, key, amount):
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        db.execute("""CREATE TABLE IF NOT EXISTS ledger (
            key TEXT PRIMARY KEY NOT NULL, order_id INTEGER, amount INTEGER
        )""")
        db.execute("BEGIN IMMEDIATE")
        row = db.execute("SELECT amount FROM ledger WHERE key = ?",
                         (key,)).fetchone()
        if row is None:
            db.execute("INSERT INTO ledger VALUES (?, 42, ?)", (key, amount))
            reply = "created"
        else:
            reply = "duplicate" if row[0] == amount else "conflict"
        db.execute("COMMIT")
        return reply

def rows(path):
    with closing(sqlite3.connect(path)) as db:
        return db.execute(
            "SELECT key, amount FROM ledger WHERE order_id = 42 ORDER BY rowid"
        ).fetchall()

from tempfile import TemporaryDirectory
from pathlib import Path

def incident(committed, reuse, expected, *, initial_key="A"):
    with TemporaryDirectory() as folder:
        path = folder + "/lab.db"
        intent = Path(folder) / "order-42.txt"
        intent.write_text(initial_key)
        if committed:
            post(path, intent.read_text(), 10)  # discard the reply
        trace = [(BUILD, 42, 1, "timeout")]
        # Reconstruct the client from its saved operation or mint a new key.
        key = intent.read_text() if reuse else "B"
        reply = post(path, key, 10)
        print("Service", committed, reuse, reply)
        assert reply == expected
        trace.append((BUILD, 42, 2, "ok"))
        return trace, rows(path)

before = incident(False, False, "created")
after = incident(True, False, "created")
fixed = incident(True, True, "duplicate")
recovered = incident(False, True, "created")
assert before[0] == after[0] == fixed[0] == recovered[0]
assert before[1] == [("B", 10)]
assert after[1] == [("A", 10), ("B", 10)]
assert fixed[1] == [("A", 10)]
assert recovered[1] == [("A", 10)]

print(before[0])
for _, ledger in (before, after, fixed, recovered):
    print(ledger, sum(amount for key, amount in ledger))
