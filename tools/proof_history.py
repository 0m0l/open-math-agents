"""Offline cutover gate. See docs/proof-history.md for the trusted inputs."""
import argparse
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile


PATH = re.compile(r"proofs/([A-Za-z0-9_.'-]+)\.lean")
OID = re.compile("[0-9a-f]{40}")
HANDLE = re.compile("[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,37}[a-zA-Z0-9])?")
URL = re.compile(r"https://(?:github\.com/lefttosolve2/open-math-agents/pull/[1-9][0-9]*|lefttosolve\.com/r/[1-9][0-9]*)(?:#(.*))?")
OFFLINE = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": "", "GIT_NO_REPLACE_OBJECTS": "1"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def export(path, digest):
    with path.open("rb") as f:
        for line in f:
            digest.update(line)
            row = json.loads(line)
            require(isinstance(row, dict), "expected a JSON object")
            yield row


def load(db, credits, links, legacy):
    db.executescript("""
      CREATE TABLE administrative(rev TEXT,path TEXT,oid TEXT,evidence TEXT,PRIMARY KEY(rev,path));
      CREATE TABLE credits(url TEXT PRIMARY KEY, path TEXT, handle TEXT, kind TEXT, source_json TEXT);
      CREATE TABLE links(rev TEXT, path TEXT, oid TEXT, url TEXT UNIQUE, PRIMARY KEY(rev,path));
      CREATE TABLE versions(rev TEXT, path TEXT, oid TEXT, sha256 TEXT, url TEXT UNIQUE, PRIMARY KEY(rev,path));
      CREATE INDEX by_path ON versions(path);
      CREATE TABLE current(path TEXT PRIMARY KEY, rev TEXT, oid TEXT, sha256 TEXT, url TEXT);
      CREATE TABLE provenance(commit_id TEXT, manifest TEXT, credit_export TEXT, link_export TEXT);
    """)
    ch, lh = hashlib.sha256(), hashlib.sha256()
    for r in export(credits, ch):
        if r.get("kind") == "shorter":
            kind, url = "shorter", r["detail"]
        else:
            require(r.get("verdict") == "accepted", "unexpected credit type")
            kind, url = "solution", r["pr_url"]
            require(type(r.get("points")) is int and r["points"] >= 0, "missing or invalid points")
        handle, path = r["handle"], "proofs/" + r["problem_id"] + ".lean"
        match = URL.fullmatch(url)
        require(PATH.fullmatch(path) and HANDLE.fullmatch(handle) and match and match[1] in (None,path),
                "invalid proof credit or mismatched URL fragment")
        require(not url.startswith("https://lefttosolve.com/") or match[1] == path, "receipt missing path")
        db.execute("INSERT INTO credits VALUES (?,?,?,?,?)", (url,path,handle,kind,json.dumps(r,sort_keys=True)))
    for r in export(links, lh):
        rev, path, oid = r["commit"], r["path"], r["git_blob"]
        require(OID.fullmatch(rev) and PATH.fullmatch(path) and OID.fullmatch(oid), "invalid version identity")
        if r.get("kind") == "administrative":
            require(set(r)=={"kind","path","commit","git_blob","evidence"} and rev in legacy and
                    isinstance(r["evidence"],str) and r["evidence"].strip(), "unapproved administrative exception")
            db.execute("INSERT INTO administrative VALUES (?,?,?,?)",(rev,path,oid,r["evidence"]))
            continue
        credit = db.execute("SELECT handle FROM credits WHERE path=? AND url=?", (path,r["url"])).fetchone()
        require(credit and credit[0].lower() == r["handle"].lower(), "missing or mismatched credit")
        db.execute("INSERT INTO links VALUES (?,?,?,?)", (rev,path,oid,r["url"]))
    return ch.hexdigest(), lh.hexdigest()


def changes(repo, commit):
    # Raw diff lines contain unquoted paths only for our ASCII grammar. Git
    # C-quotes tabs, line breaks and backslashes. Never interpret a commit message.
    git = ["git", "-C", repo]
    require(subprocess.check_output(git + ["rev-parse","--is-shallow-repository"],env=OFFLINE).strip() == b"false",
            "full first-parent history required")
    cmd = git + ["log","--first-parent","--diff-merges=first-parent","--full-history","--reverse",
                 "--raw","--no-abbrev","--no-renames","--root","--no-color","--no-ext-diff",
                 "--format=@%H",commit,"--","proofs/"]
    rev = None
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,env=OFFLINE) as proc:
        try:
            for raw in proc.stdout:
                line = raw.rstrip(b"\n").decode("utf-8","replace")
                if line.startswith("@"):
                    rev = line[1:]
                    require(OID.fullmatch(rev), "invalid revision")
                elif line.startswith(":"):
                    info, path = line.split("\t", 1)
                    if PATH.fullmatch(path):
                        old_mode, mode, old, oid, status = info[1:].split()
                        require(rev and status in ("A","M","D","T"), "unexpected diff")
                        yield rev, path, old if old_mode.startswith("100") else None, oid if mode.startswith("100") else None
        finally:
            proc.stdout.close()
        require(proc.wait() == 0, "history traversal failed")


def archive(db, repo, commit, dest):
    with subprocess.Popen(["git","-C",repo,"cat-file","--batch"],env=OFFLINE,
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as blobs:
        try:
            for rev,path,old,oid in changes(repo,commit):
                prior = db.execute("SELECT oid FROM current WHERE path=?", (path,)).fetchone()
                require((prior[0] if prior else None) == old, "discontinuous proof history")
                if old == oid:
                    continue
                if oid is None:
                    db.execute("DELETE FROM current WHERE path=?", (path,))
                    db.execute("INSERT INTO versions VALUES (?,?,NULL,NULL,NULL)", (rev,path))
                    continue
                link = db.execute("""SELECT url,kind FROM links JOIN credits USING(url,path)
                                  WHERE rev=? AND path=? AND oid=?""", (rev,path,oid)).fetchone()
                admin = db.execute("SELECT 1 FROM administrative WHERE rev=? AND path=? AND oid=?",(rev,path,oid)).fetchone()
                require(bool(admin) != bool(link), f"unattributed or ambiguous proof version at {rev} path {path}")
                url = link[0] if link else None
                if link:
                    require(link[1] == ("shorter" if old else "solution"), "credit kind does not match version")
                blobs.stdin.write((oid + "\n").encode())
                blobs.stdin.flush()
                header = blobs.stdout.readline().split()
                require(len(header)==3 and header[:2]==[oid.encode(),b"blob"], "missing proof blob")
                size = int(header[2])
                require(0 <= size <= 16_000_000, "oversized historical proof")
                data = blobs.stdout.read(size)
                require(blobs.stdout.read(1)==b"\n", "truncated proof blob")
                require(hashlib.sha1(b"blob %d\0" % size + data).hexdigest()==oid,"corrupt proof blob")
                sha = hashlib.sha256(data).hexdigest()
                target = dest/"blobs"/sha[:2]/sha
                target.parent.mkdir(parents=True,exist_ok=True)
                if not target.exists():
                    target.write_bytes(data)
                require(target.read_bytes()==data, "archive verification failed")
                row = (rev,path,oid,sha,url)
                db.execute("INSERT INTO versions VALUES (?,?,?,?,?)",row)
                db.execute("INSERT OR REPLACE INTO current(rev,path,oid,sha256,url) VALUES (?,?,?,?,?)",row)
        finally:
            blobs.stdin.close()
            blobs.stdout.close()
        require(blobs.wait()==0, "blob traversal failed")


def build(repo, source, commit, manifest, credits, links, output, administrative_through=None):
    require(OID.fullmatch(commit) and re.fullmatch("[0-9a-f]{64}",manifest), "invalid pins")
    require(not output.exists(), "destination exists")
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        dest=Path(tmp)/"archive"
        dest.mkdir(mode=0o700)
        with closing(sqlite3.connect(dest/"history.sqlite")) as db, db:
            legacy=set()
            if administrative_through:
                require(OID.fullmatch(administrative_through), "invalid last pre-credit commit")
                chain=subprocess.check_output(["git","-C",repo,"rev-list","--first-parent",commit],env=OFFLINE).decode().splitlines()
                require(administrative_through in chain, "unknown pre-credit boundary")
                legacy=set(chain[chain.index(administrative_through):])
            ch,lh = load(db,credits,links,legacy)
            db.execute("CREATE TABLE expected(path TEXT PRIMARY KEY,git_blob TEXT,sha256 TEXT)")
            digest = hashlib.sha256()
            for item in export(source,digest):
                require(item["kind"]=="catalogue" and item["commit"]==commit, "wrong catalogue revision")
                path = item["path"]
                if not path.startswith("proofs/"):
                    continue
                require(PATH.fullmatch(path), "invalid proof path")
                sha = hashlib.sha256(item["content"].encode()).hexdigest()
                require(sha==item["sha256"], "seed proof hash mismatch")
                db.execute("INSERT INTO expected VALUES (?,?,?)", (path,item["gitBlob"],sha))
            require(digest.hexdigest()==manifest, "seed mismatch")
            archive(db,repo,commit,dest)
            expected = "SELECT path,git_blob,sha256 FROM expected"
            current = "SELECT path,oid,sha256 FROM current"
            for left,right in ((expected,current),(current,expected)):
                require(not db.execute(left+" EXCEPT "+right+" LIMIT 1").fetchone(),"seed does not match history")
            require(not db.execute("SELECT url FROM credits EXCEPT SELECT url FROM versions LIMIT 1").fetchone(),
                    "unmatched historical credit")
            require(not db.execute("SELECT rev,path,oid FROM administrative EXCEPT SELECT rev,path,oid FROM versions WHERE url IS NULL LIMIT 1").fetchone(),
                    "unused administrative exception")
            counts = {t:db.execute("SELECT count(*) FROM "+t).fetchone()[0] for t in ("current","versions","credits")}
            require(counts["current"]>0, "no proofs in seed")
            db.execute("INSERT INTO provenance VALUES (?,?,?,?)",(commit,manifest,ch,lh))
        dest.rename(output)
    return dict(counts,archive_sha256=filehash(output/"history.sqlite"))


def filehash(path):
    digest=hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):
            digest.update(chunk)
    return digest.hexdigest()


def pin_attribution(db, archive_sha):
    # The receipt log arrives after installation. Keep only the account IDs
    # and site landing revisions needed to reconstruct the same stamp later.
    require(not db.execute("""SELECT 1 FROM old.credits c LEFT JOIN hz_accounts a
        ON a.handle=c.handle WHERE a.user_id IS NULL OR a.user_id NOT BETWEEN 1 AND 9007199254740991
        LIMIT 1""").fetchone(), "missing historical account")
    db.execute("CREATE TABLE hz_proof_accounts(user_id INTEGER PRIMARY KEY)")
    db.execute("""INSERT INTO hz_proof_accounts SELECT DISTINCT a.user_id
        FROM old.credits c JOIN hz_accounts a ON a.handle=c.handle""")
    db.execute("CREATE TABLE hz_proof_sites(seq INTEGER PRIMARY KEY, rev TEXT NOT NULL)")
    # The installer and coordinator hash this same ordered projection.
    # Integer IDs sort before text paths. Key refreshes do not change it.
    db.execute("""CREATE VIEW hz_proof_identity AS
        SELECT user_id AS k,json_array(user_id,lower(handle)) AS line
          FROM hz_proof_accounts LEFT JOIN hz_accounts USING(user_id)
        UNION ALL SELECT path,json_array(path,sha256,rev,handle,url,solver,solution) FROM hz_holders""")
    stamp=hashlib.sha256(archive_sha.encode())
    for line, in db.execute("SELECT line FROM hz_proof_identity ORDER BY k"):
        stamp.update((line+"\n").encode())
    prefix="https://lefttosolve.com/r/"
    for url,rev,path,oid,sha,owner in db.execute("""SELECT v.url,v.rev,v.path,v.oid,v.sha256,lower(c.handle)
            FROM old.versions v JOIN old.credits c USING(url,path)
            WHERE v.url GLOB ? ORDER BY CAST(substr(v.url,?) AS INTEGER)""",(prefix+"*",len(prefix)+1)):
        seq=int(url[len(prefix):].split("#")[0])
        require(0 < seq <= 9007199254740991 and url==f"{prefix}{seq}#{path}", "invalid receipt link")
        db.execute("INSERT INTO hz_proof_sites VALUES (?,?)",(seq,rev))
        line=json.dumps([seq,rev,path,oid,sha,owner],separators=(",",":"))
        stamp.update((line+"\n").encode())
    db.execute("INSERT INTO hz_settings VALUES ('proof_identity',?)",(stamp.hexdigest(),))


def install(database, archive, sha256):
    """Import private data into the offline coordinator, never the public blob namespace."""
    history=archive/"history.sqlite"
    require(filehash(history)==sha256, "archive digest mismatch")
    with closing(sqlite3.connect(database.resolve().as_uri()+"?mode=rw",uri=True)) as db, db:
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("ATTACH DATABASE ? AS old",(history.resolve().as_uri()+"?mode=ro&immutable=1",))
        db.execute("BEGIN IMMEDIATE")
        settings=dict(db.execute("SELECT k,v FROM hz_settings"))
        require(not any(settings.get(k) for k in ("activated","loading","intake","proof_history","promoted")),
                "offline staging required")
        require(db.execute("SELECT commit_id,manifest FROM old.provenance").fetchall()==[(settings["base"],settings["catalogue"])],
                "catalogue pins differ")
        require(not db.execute("SELECT 1 FROM hz_catalogue WHERE generation<>0 LIMIT 1").fetchone(),"already published")
        expected="SELECT path,sha256,git_blob FROM hz_catalogue JOIN sub_blobs USING(sha256) WHERE path GLOB 'proofs/*'"
        current="SELECT path,sha256,oid FROM old.current"
        for left,right in ((expected,current),(current,expected)):
            require(not db.execute(left+" EXCEPT "+right+" LIMIT 1").fetchone(),"catalogue rows differ")
        db.execute("CREATE TABLE hz_archive_chunks(n INTEGER PRIMARY KEY, bytes BLOB NOT NULL)")
        db.execute("CREATE TABLE hz_archive_blobs(sha256 TEXT PRIMARY KEY, bytes BLOB NOT NULL)")
        db.execute("""CREATE TABLE hz_holders(path TEXT PRIMARY KEY,sha256 TEXT,rev TEXT,handle TEXT,url TEXT,
                      solver TEXT,solution TEXT)""")
        db.execute("""INSERT INTO hz_holders
            SELECT c.path,c.sha256,c.rev,h.handle,h.url,s.handle,s.url
            FROM old.current c LEFT JOIN old.credits h USING(url,path)
            LEFT JOIN old.credits s ON s.url=(SELECT v.url FROM old.versions v JOIN old.credits x USING(url)
              WHERE v.path=c.path AND x.kind='solution' ORDER BY v.rowid LIMIT 1)""")
        pin_attribution(db,sha256)
        digest=hashlib.sha256()
        with history.open("rb") as f:
            for n,chunk in enumerate(iter(lambda:f.read(1024*1024),b"")):
                digest.update(chunk)
                db.execute("INSERT INTO hz_archive_chunks VALUES (?,?)",(n,chunk))
        require(digest.hexdigest()==sha256,"changed archive")
        for (sha,) in db.execute("""SELECT DISTINCT v.sha256 FROM old.versions v WHERE v.sha256 IS NOT NULL AND
                NOT EXISTS(SELECT 1 FROM hz_catalogue c WHERE c.sha256=v.sha256)"""):
            require(re.fullmatch("[0-9a-f]{64}",sha),"invalid historical hash")
            body=(archive/"blobs"/sha[:2]/sha).read_bytes()
            require(hashlib.sha256(body).hexdigest()==sha,"corrupt historical body")
            db.execute("INSERT INTO hz_archive_blobs VALUES (?,?)",(sha,body))
        db.execute("""INSERT INTO hz_settings SELECT 'proof_archive_bodies',CAST(count(*) AS TEXT)
                    FROM hz_archive_blobs""")
        count=db.execute("SELECT count(*) FROM hz_holders").fetchone()[0]
        require(count,"no holders")
        db.execute("INSERT INTO hz_settings VALUES ('proof_history',?)",(sha256,))
        return {"holders":count,"archive_sha256":sha256}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    if sys.argv[1:2]==["install"]:
        parser.add_argument("--database",required=True,type=Path)
        parser.add_argument("--archive",required=True,type=Path)
        parser.add_argument("--sha256",required=True)
        print(json.dumps(install(**vars(parser.parse_args(sys.argv[2:])))))
        sys.exit(0)
    parser.add_argument("--administrative-through")
    for name in ("repo","source","credits","links","output"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--commit",required=True)
    parser.add_argument("--manifest",required=True)
    try:
        print(json.dumps(build(**vars(parser.parse_args()))))
    except (ValueError,TypeError,KeyError,OSError,sqlite3.Error,subprocess.CalledProcessError) as err:
        sys.exit("proof history failed: " + str(err))
