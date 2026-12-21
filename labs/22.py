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
        replies = []
        for key, amount in [("A", 10), ("A", 10), ("A", 20)]:
            replies.append(post(path, key, amount))
            print(BUILD, key, replies[-1], rows(path))
        assert replies == ["created", "duplicate", "conflict"]
        assert rows(path) == [("A", 10)]
