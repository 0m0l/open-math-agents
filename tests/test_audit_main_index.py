"""Offline production-schema fixtures. Run python3 -I tests/test_audit_main_index.py."""
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
TIME = "2026-01-01T00:00:00Z"


class Audit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = repo = Path(tmp.name)
        self.path = repo / "snapshot.sqlite"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        schema = (ROOT / "lib/submitstore.ts").read_text()
        for table in ("main_sync", "main_files"):
            self.db.execute(re.search(r"`(CREATE TABLE IF NOT EXISTS " + table + r" [^`]+)`", schema)[1])
        for path, data in {"proofs/a.lean": b"a /- hidden -/ b\r\n", "proofs/b.lean": "αβγ".encode(),
                           "statements/a.lean": b"a", "reductions/a.R1.lean": b"R1"}.items():
            (repo/path).parent.mkdir(exist_ok=True)
            (repo/path).write_bytes(data)

        def git(*args):
            return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()

        git("init", "-q")
        git("add", "proofs", "statements", "reductions")
        git("-c", "user.name=fixture", "-c", "user.email=t@example.org", "-c", "commit.gpgsign=false",
            "commit", "-qm", "test")
        self.tip = git("rev-parse", "HEAD")
        (repo/"added").write_text("#oma-added complete\n" + "".join(
            f"{path}\t{self.tip}\t{git('log','-1','--format=%ct')}\n"
            for path in ["statements/a.lean", "reductions/a.R1.lean"]))
        env = dict(os.environ, MAIN_SYNC_CHUNK="2", MAIN_SYNC_ADDED_INDEX=str(repo/"added"), GIT_ALLOW_PROTOCOL="")
        subprocess.check_output([sys.executable, "-I", ROOT/"tools/main_sync.py", repo, self.tip, "-", repo/"chunks",
                                 "test-sync", TIME, self.tip], env=env)
        self.chunks = [json.loads(p.read_text()) for p in sorted((repo/"chunks").glob("*.json"))]
        self.assertEqual([(c["reset"], c["more"], c["seq"]) for c in self.chunks], [(True, True, 1), (False, False, 2)])
        self.assertEqual(self.chunks[0]["expect"], self.tip)
        self.db.execute("INSERT INTO main_sync VALUES (1, ?, ?, ?, ?, 2, 1, NULL, NULL, 'test-sync', 2)",
                        (self.tip, TIME, TIME, self.tip))
        self.load(1)
        self.version = hashlib.sha256((ROOT/"tools/prooflen.py").read_bytes()).hexdigest()

    def load(self, generation):
        for chunk in self.chunks:
            for e in chunk["added"]:
                self.db.execute("INSERT OR REPLACE INTO main_files(path,blob,norm_len,added_at,load_gen) VALUES(?,?,?,?,?)",
                                (e["path"], e["blob"], e["normLen"], e["addedAt"], generation))

    def audit(self, code=1):
        self.db.commit()
        before = self.path.read_bytes()
        p = subprocess.run([sys.executable, "-I", ROOT/"tools/audit_main_index.py", self.path, self.root,
                            self.tip, "--as-of", TIME, "--max-age-ms", "300000"], capture_output=True, text=True)
        self.assertEqual(self.path.read_bytes(), before)
        self.assertEqual(p.returncode, code, p.stderr + p.stdout)
        return json.loads(p.stdout)["issues"]

    def test_regeneration(self):
        db = self.db
        stamp = db.execute("SELECT added_at FROM main_files WHERE path='statements/a.lean'").fetchone()[0]
        self.assertTrue(stamp)
        self.assertEqual(db.execute("SELECT norm_len FROM main_files WHERE path='proofs/a.lean'").fetchone()[0], 2)
        db.executescript("""UPDATE main_files SET norm_len=999 WHERE path='proofs/a.lean';
          UPDATE main_files SET norm_len=NULL, blob='wrong' WHERE path='proofs/b.lean';
          UPDATE main_files SET load_gen=NULL WHERE path='statements/a.lean';
          INSERT INTO main_files VALUES ('proofs/extra.lean','bad',99,NULL,1);""")
        self.assertEqual(self.audit(), dict(stale_length=1, unknown_length=1, wrong_blob=1,
                                            unexpected_or_duplicate=1, missing_active=1, missing_provenance=2))
        db.execute("UPDATE main_sync SET gen=4, load_gen=3")
        self.load(3)
        self.assertEqual(self.audit(), {"missing_provenance": 2})
        self.assertEqual(db.execute("SELECT added_at FROM main_files WHERE path='statements/a.lean'").fetchone()[0], stamp)

    def test_versions(self):
        self.db.execute("ALTER TABLE main_files ADD COLUMN norm_version TEXT")
        self.db.execute("UPDATE main_files SET norm_version=?", (self.version,))
        self.assertEqual(self.audit(0), {})
        self.db.execute("UPDATE main_files SET norm_version=? WHERE path='proofs/a.lean'", ("f"*64,))
        self.assertEqual(self.audit(), dict(mixed_calculators=1, other_calculator=1))

    def test_sync(self):
        self.db.execute("""UPDATE main_sync SET seq=0, pending='unfinished', obs_commit='wrong',
                        observed_at='2025-01-01T00:00:00Z'""")
        self.assertEqual(self.audit(), dict(unpublished=1, bad_generation_or_sequence=1, wrong_commit=1,
                                            stale_or_inconsistent_time=1, missing_provenance=2))
        self.db.execute("DELETE FROM main_sync")
        self.assertEqual(self.audit(2), {"incomplete_audit": 1})


if __name__ == "__main__":
    unittest.main()
