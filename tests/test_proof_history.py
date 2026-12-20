"""Small private Git fixtures. No network or production data."""
from contextlib import closing
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"tools"))
import proof_history as ph
import hetzner_export as hz


class ProofHistoryTest(unittest.TestCase):
    def git(self,*args):
        return subprocess.check_output(["git","-C",self.repo,*args]).decode().strip()

    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base=Path(tmp.name)
        self.repo=base/"repo"
        self.repo.mkdir()
        self.git("init","-q","-b","main")
        self.git("config","user.name","Not the claimant")
        self.git("config","user.email","git@example.invalid")
        self.source=base/"catalogue.ndjson"
        self.credits=base/"credits.ndjson"
        self.links=base/"links.ndjson"
        self.output=base/"archive"
        self.proof="proofs/A.lean"
        (self.repo/"proofs").mkdir()
        self.entries=[]
        self.rows=[]
        self.add("first proof\n", "Alice", "https://github.com/lefttosolve2/open-math-agents/pull/42")
        self.git("switch","-qc","branch")
        self.add("shorter\n","Bob","https://lefttosolve.com/r/24#proofs/A.lean")
        self.git("switch","-q","main")
        self.git("merge","--no-ff","-qm","merge proof","branch")
        self.entries[-1]["commit"]=self.git("rev-parse","HEAD")
        self.commit=self.git("rev-parse","HEAD")
        self.write()

    def add(self,text,handle,url):
        (self.repo/self.proof).write_text(text)
        self.git("add",self.proof)
        self.git("commit","-qm","Misleading (#222)\n\nReceipt: 123 proofs/A.lean other")
        self.entries.append(dict(commit=self.git("rev-parse","HEAD"),path=self.proof,git_blob=self.git("rev-parse","HEAD:"+self.proof),handle=handle,url=url))
        self.rows.append(dict(problem_id="A",handle=handle,**(dict(verdict="accepted",pr_url=url,points=20) if not self.rows else dict(kind="shorter",detail=url))))

    def write(self):
        for file,rows in ((self.credits,self.rows),(self.links,self.entries),(self.source,hz.catalogue(self))):
            file.write_bytes(b"".join(hz.encode(r) for r in rows))
        self.manifest=hashlib.sha256(self.source.read_bytes()).hexdigest()

    def build(self):
        return ph.build(self.repo,self.source,self.commit,self.manifest,self.credits,self.links,self.output)

    def test_merge_and_version_provenance(self):
        result=self.build()
        self.assertEqual(result.pop("archive_sha256"),ph.filehash(self.output/"history.sqlite"))
        self.assertEqual(result,dict(current=1,versions=2,credits=2))
        db=sqlite3.connect(self.output/"history.sqlite")
        self.addCleanup(db.close)
        self.assertEqual(db.execute("SELECT handle FROM current JOIN credits USING(url)").fetchone(),("Bob",))
        self.assertEqual(db.execute("SELECT handle FROM credits WHERE kind='solution'").fetchone(),("Alice",))
        for text, in db.execute("SELECT sha256 FROM versions"):
            body=(self.output/"blobs"/text[:2]/text).read_bytes()
            self.assertEqual(hashlib.sha256(body).hexdigest(),text)

    def test_missing_current_credit(self):
        self.rows.pop()
        self.write()
        with self.assertRaisesRegex(ValueError,"missing or mismatched credit"):
            self.build()
        self.assertFalse(self.output.exists())

    def test_missing_prior_link(self):
        self.entries.pop(0)
        self.write()
        with self.assertRaisesRegex(ValueError,"unattributed"):
            self.build()
        self.assertFalse(self.output.exists())

    def test_wrong_owner(self):
        self.entries[0]["handle"]="impostor"
        self.write()
        with self.assertRaisesRegex(ValueError,"mismatched credit"):
            self.build()

    def test_swapped_hash(self):
        self.entries[1]["git_blob"]=self.entries[0]["git_blob"]
        self.write()
        with self.assertRaisesRegex(ValueError,"unattributed"):
            self.build()

    def test_duplicate_credit(self):
        self.rows.append(self.rows[0])
        self.write()
        with self.assertRaises(sqlite3.IntegrityError):
            self.build()

    def test_invalid_export(self):
        self.source.write_bytes(self.source.read_bytes()+b" ")
        with self.assertRaises(ValueError):
            self.build()

    def test_stale_seed_body(self):
        row=json.loads(self.source.read_text())
        row["content"]="different"
        row["sha256"]=hashlib.sha256(row["content"].encode()).hexdigest()
        self.source.write_bytes(hz.encode(row))
        self.manifest=hashlib.sha256(self.source.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError,"seed does not match"):
            self.build()
        self.assertFalse(self.output.exists())

    def test_unmatched_credit(self):
        self.rows.append(dict(problem_id="Z",handle="Carol",points=45,verdict="accepted",
                              pr_url="https://github.com/lefttosolve2/open-math-agents/pull/700"))
        self.write()
        with self.assertRaisesRegex(ValueError,"unmatched"):
            self.build()

    def staged(self):
        path=self.output.parent/"coordinator.sqlite"
        run=["node","--experimental-strip-types","tools/hetzner/admin.mjs",path]
        for args in (["init"],["import","catalogue",self.source,self.manifest]):
            subprocess.check_output(run+args,cwd=Path(__file__).resolve().parents[1])
        with closing(sqlite3.connect(path)) as db,db:
            db.execute("INSERT INTO hz_accounts VALUES (1,'alice'),(2,'bob')")
        return path

    def test_site_proof_receipt(self):
        pin=self.build()["archive_sha256"]
        path=self.staged()
        ph.install(path,self.output,pin)
        subprocess.check_call(["node","--experimental-strip-types","--input-type=module","-e","""
          import assert from "node:assert/strict";
          import {open,set} from "./tools/hetzner/store.mjs";
          import {control} from "./tools/hetzner/admin.mjs";
          import {inspectArchive} from "./tools/hetzner/provenance.mjs";
          const {db}=await open(process.argv[1]);
          const invalid=()=>{
            assert.throws(()=>control(db,"activate"),/proof_receipt_unverified|proof_identity_changed/);
            assert.throws(()=>inspectArchive(db),/proof_receipt_unverified|proof_identity_changed/);
          };
          set(db,"history",JSON.stringify({seq:24}));
          invalid();
          db.exec(`INSERT INTO sub_receipts SELECT 24,'','bob',h.path,b.git_blob,h.sha256,'','','',''
            FROM hz_holders h JOIN sub_blobs b USING(sha256);
            INSERT INTO sub_queue(seq,submission,state,credit,landed_sha,updated_at)
            SELECT 24,'','landed','ok',rev,'' FROM hz_holders`);
          inspectArchive(db);
          for(const sql of ["UPDATE sub_queue SET credit='refused'", "UPDATE sub_queue SET credit='held'",
              "UPDATE sub_queue SET landed_sha=NULL", "UPDATE sub_receipts SET handle='Alice'",
              "UPDATE sub_receipts SET path='proofs/B.lean'", "UPDATE sub_receipts SET sha256='wrong'"]) {
            db.exec("BEGIN;"+sql);
            assert.throws(()=>inspectArchive(db),/proof_receipt_unverified|proof_identity_changed/);
            db.exec("ROLLBACK");
          }
          db.exec("UPDATE sub_queue SET state='accepted',landed_sha=NULL");
          inspectArchive(db);
          db.exec(`INSERT INTO sub_receipts SELECT 25,'','bob',h.path,b.git_blob,h.sha256,'','','',''
            FROM hz_holders h JOIN sub_blobs b USING(sha256);
            INSERT INTO sub_queue(seq,submission,state,credit,updated_at) VALUES (25,'','accepted','ok','')`);
          inspectArchive(db); // post-migration receipt
          set(db,"history",JSON.stringify({seq:25}));
          assert.throws(()=>inspectArchive(db),/proof_receipt_unlinked/);
          set(db,"history",JSON.stringify({seq:24}));
          db.exec("UPDATE sub_queue SET credit='refused'");
          invalid();
          db.close();
        """,path],cwd=Path(__file__).resolve().parents[1])

    def test_offline_import_backup_restore(self):
        self.rows[1]["detail"]=self.entries[1]["url"]="https://github.com/lefttosolve2/open-math-agents/pull/43"
        self.write()
        pin=self.build()["archive_sha256"]
        path=self.staged()
        with self.assertRaisesRegex(ValueError,"digest mismatch"):
            ph.install(path,self.output,"a"*64)
        self.assertEqual(ph.install(path,self.output,pin)["holders"],1)
        with self.assertRaisesRegex(ValueError,"offline staging required"):
            ph.install(path,self.output,pin)
        subprocess.check_call(["node","--experimental-strip-types","--input-type=module","-e","""
          import assert from "node:assert/strict";
          import {open,set} from "./tools/hetzner/store.mjs";
          import {createBackup,restoreBackup} from "./tools/hetzner/backup.mjs";
          import {attribution,inspectArchive} from "./tools/hetzner/provenance.mjs";
          const file=process.argv[1], {db,store}=await open(file);
          set(db,"history",JSON.stringify(await store.head()));
          inspectArchive(db);
          set(db,"promoted","1");
          assert.equal(db.prepare("SELECT count(*) AS n FROM hz_credit").get().n,0);
          db.close();
          const rec=await createBackup(file,file+".gz");
          await restoreBackup(file+".gz",file+".restored",rec.sha256,rec.seq,rec.hash);
          const copy=await open(file+".restored");
          const a=attribution(copy.db,"proofs/A.lean",0);
          assert.equal(a.author.handle,"Bob");
          assert.equal(a.solver.handle,"Alice");
          assert.equal(copy.db.prepare("SELECT CAST(bytes AS TEXT) AS body FROM hz_archive_blobs").get().body.trim(),"first proof");
          for (const sql of ["UPDATE hz_holders SET solver='Bob'", "UPDATE hz_holders SET url='https://invalid.test'",
              "UPDATE hz_accounts SET user_id=3 WHERE user_id=1", "DELETE FROM hz_settings WHERE k='proof_identity'"]) {
            copy.db.exec("BEGIN;"+sql);
            assert.throws(()=>inspectArchive(copy.db),/proof_identity_changed|proof_history_upgrade_required/);
            copy.db.exec("ROLLBACK");
          }
          copy.db.exec("DELETE FROM hz_archive_blobs");
          assert.throws(()=>inspectArchive(copy.db),/proof_body_missing/);
          copy.db.close();
        """,path],cwd=Path(__file__).resolve().parents[1])

    def test_administrative_requires_pre_credit_boundary_and_explicit_evidence(self):
        first=self.entries[0]
        self.rows.pop(0)
        del first["url"], first["handle"]
        first.update(kind="administrative",evidence="operator record 77")
        self.write()
        with self.assertRaisesRegex(ValueError,"administrative exception"):
            self.build()
        pin=ph.build(self.repo,self.source,self.commit,self.manifest,self.credits,self.links,
                     self.output,first["commit"])["archive_sha256"]
        path=self.staged()
        ph.install(path,self.output,pin)
        db=sqlite3.connect(path)
        self.addCleanup(db.close)
        self.assertEqual(db.execute("SELECT handle,solver,solution FROM hz_holders").fetchone(),("Bob",None,None))
        self.assertEqual(db.execute("SELECT user_id FROM hz_proof_accounts").fetchall(),[(2,)])

    def test_one_receipt_cannot_credit_two_versions(self):
        self.rows[0]["pr_url"]=self.entries[0]["url"]="https://lefttosolve.com/r/24#proofs/A.lean"
        self.write()
        with self.assertRaises(sqlite3.IntegrityError):
            self.build()

    def test_missing_pr_account(self):
        pin=self.build()["archive_sha256"]
        path=self.staged()
        with closing(sqlite3.connect(path)) as db,db:
            db.execute("DELETE FROM hz_accounts WHERE user_id=1")
        with self.assertRaisesRegex(ValueError,"missing historical account"):
            ph.install(path,self.output,pin)

    def test_shallow_history(self):
        other=self.repo.parent/"shallow"
        self.git("clone","-q","--depth=1",self.repo.as_uri(),other)
        self.repo=other
        with self.assertRaisesRegex(ValueError,"full first-parent"):
            self.build()


if __name__=="__main__":
    unittest.main()
