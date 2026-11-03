"""SQLite as the store of entries: point reads, batched writes, several
processes at once, against one file per entry."""
import os, sys, time, sqlite3, random, hashlib, zlib, multiprocessing as mp, glob

S = sys.argv[1]
DB = S + "/sqlbench/cache.db"
files = sorted(p for p in glob.glob(S + "/cachedir/**/*", recursive=True) if os.path.isfile(p))
blobs = [open(p, "rb").read() for p in files]
sizes = sorted(len(b) for b in blobs)
print(f"entries of the prototype: {len(blobs)}, {sum(sizes)/1e6:.1f} MB, median {sizes[len(sizes)//2]} B")
z = sum(len(zlib.compress(b, 1)) for b in blobs)
print(f"zlib level 1: {z/1e6:.1f} MB ({z/sum(sizes):.0%})")

def connect():
    c = sqlite3.connect(DB, timeout=30, isolation_level=None)
    c.execute("pragma journal_mode=wal")
    c.execute("pragma synchronous=normal")
    c.execute("pragma busy_timeout=30000")
    c.execute("pragma mmap_size=268435456")
    return c

def key(i, salt=b""):
    return hashlib.blake2b(salt + i.to_bytes(8, "little"), digest_size=32).digest()

for f in (DB, DB + "-wal", DB + "-shm"):
    if os.path.exists(f):
        os.remove(f)
c = connect()
c.execute("create table entry (key blob primary key, data blob not null, used integer not null) without rowid")
c.execute("create table body (id integer primary key, data blob not null)")
c.execute("create table item (key blob primary key, body integer not null) without rowid")
N = 30000
t = time.perf_counter()
c.execute("begin immediate")
for i in range(N):
    b = blobs[i % len(blobs)]
    cur = c.execute("insert into body (data) values (?)", (b,))
    c.execute("insert into item (key, body) values (?, ?)", (key(i), cur.lastrowid))
c.execute("commit")
dt = time.perf_counter() - t
print(f"insert {N} entries in one transaction: {dt:.2f} s, {dt/N*1e6:.0f} us each; file {os.path.getsize(DB)/1e6:.0f} MB")
c.execute("pragma wal_checkpoint(truncate)")

# Point reads, the key then the blob.
ks = [key(random.randrange(N)) for _ in range(20000)]
t = time.perf_counter()
for k in ks:
    (bid,) = c.execute("select body from item where key = ?", (k,)).fetchone()
    (data,) = c.execute("select data from body where id = ?", (bid,)).fetchone()
dt = time.perf_counter() - t
print(f"point read, key then blob: {dt/len(ks)*1e6:.1f} us each (Python included)")
t = time.perf_counter()
for k in ks:
    c.execute("select body from item where key = ?", (k,)).fetchone()
dt = time.perf_counter() - t
print(f"point read, key only: {dt/len(ks)*1e6:.1f} us each")
t = time.perf_counter()
for _ in range(20000):
    c.execute("select 1").fetchone()
dt0 = time.perf_counter() - t
print(f"  (an empty statement from Python: {dt0/20000*1e6:.1f} us)")
# Existence check in a batch: one statement for many keys.
t = time.perf_counter()
batch = ks[:2000]
q = "select key from item where key in (%s)" % ",".join("?" * 500)
for i in range(0, len(batch), 500):
    c.execute(q, batch[i:i+500]).fetchall()
dt = time.perf_counter() - t
print(f"existence of 2000 keys, 500 per statement: {dt*1e3:.1f} ms")

# Files: the same blobs one per file, read back.
fdir = S + "/sqlbench/files"
os.makedirs(fdir, exist_ok=True)
for i in range(3000):
    with open(f"{fdir}/{key(i).hex()}", "wb") as f:
        f.write(blobs[i % len(blobs)])
os.system("sync")
t = time.perf_counter()
for i in range(3000):
    with open(f"{fdir}/{key(i).hex()}", "rb") as f:
        f.read()
dt = time.perf_counter() - t
print(f"file per entry, read 3000 (page cache warm): {dt/3000*1e6:.1f} us each")
t = time.perf_counter()
for i in range(3000):
    (bid,) = c.execute("select body from item where key = ?", (key(i),)).fetchone()
    c.execute("select data from body where id = ?", (bid,)).fetchone()
dt = time.perf_counter() - t
print(f"sqlite, read the same 3000: {dt/3000*1e6:.1f} us each")
c.close()

def worker(w, rounds, out):
    c = connect()
    rng = random.Random(w)
    busy_wait = 0.0
    reads = 0
    t0 = time.perf_counter()
    for r in range(rounds):
        # A module: read 200 entries, then write 20 new ones in one transaction.
        for _ in range(200):
            k = key(rng.randrange(N))
            row = c.execute("select body from item where key = ?", (k,)).fetchone()
            c.execute("select data from body where id = ?", (row[0],)).fetchone()
            reads += 1
        t = time.perf_counter()
        c.execute("begin immediate")
        busy_wait += time.perf_counter() - t
        for j in range(20):
            cur = c.execute("insert into body (data) values (?)", (blobs[(w * 7 + j) % len(blobs)],))
            c.execute("insert or ignore into item (key, body) values (?, ?)", (key(r * 20 + j, b"w%d" % (w % 2)), cur.lastrowid))
        c.execute("commit")
    out.put((w, time.perf_counter() - t0, busy_wait, reads))

for procs in (1, 4, 8):
    q = mp.Queue()
    ps = [mp.Process(target=worker, args=(w, 50, q)) for w in range(procs)]
    t = time.perf_counter()
    for p in ps: p.start()
    res = [q.get() for _ in ps]
    for p in ps: p.join()
    wall = time.perf_counter() - t
    waits = sum(r[2] for r in res)
    print(f"{procs} processes, each 50 x (200 reads + a write of 20): wall {wall:.2f} s, waiting for the write lock {waits:.2f} s in all")
print(f"wal file after: {os.path.getsize(DB + '-wal')/1e6:.1f} MB")
