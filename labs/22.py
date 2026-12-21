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

if __name__ == "__main__":
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as folder:
        path = folder + "/lab.db"
        observed = []
        for key, amount in [("A", 10), ("A", 10), ("A", 20), ("B", 10)]:
            reply = post(path, key, amount)
            entries = rows(path)
            print(BUILD, key, reply, entries)
            observed.append((reply, entries))

    expected = [
        ("created", {"A": 10}),
        ("duplicate", {"A": 10}),
        ("conflict", {"A": 10}),
        ("created", {"A": 10, "B": 10}),
    ]

    for (reply, entries), (status, ledger) in zip(observed, expected, strict=True):
        assert reply == status
        assert len(entries) == len(ledger)
        assert dict(entries) == ledger
