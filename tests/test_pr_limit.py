"""Offline-only checks for the PR policy. No GitHub token, network or PRs needed."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "tools"))
import pr_limit as limit

TIME = "2026-12-01T00:00:00Z"
CUTOFF = limit.instant(TIME)
USER = {"id": 7, "login": "test"}
HEAD = "b"*40
PATH = "proofs/a.lean"


def pr(n):
    return dict(number=n,user=USER,created_at=TIME,state="open",pull_request={},changed_files=1,draft=False,
                base={"repo":{"full_name":limit.REPO},"ref":"main","sha":"a"*40},head={"sha":HEAD})


class Policy(unittest.TestCase):
    def setUp(self):
        self.items = [pr(2),pr(1)]
        self.role = ("read","read")
        self.files = [{"filename":PATH}]
        self.index = {2:((HEAD,CUTOFF),{PATH:101})}
        self.writes = []
        self.changed_on_close = False

    def call(self,path,body=None,method="GET"):
        if method == "PATCH":
            self.writes.append((path,body))
            r = pr(2)
            r["state"] = body["state"]
            if self.changed_on_close:
                r["head"]["sha"] = "c"*40
            return r
        if path.endswith("/permission"):
            return dict(user=USER,role_name=self.role[0],permission=self.role[1])
        if "/issues?" in path:
            return self.items
        if "/files?" in path:
            return self.files
        n = int(path.split("/")[-1])
        return next(r.copy() for r in self.items if r["number"]==n)

    def invoke(self, apply=True, exempt=()):
        with patch.object(limit.time, "sleep"):
            return limit.reconcile(self.call,7,"test",exempt,CUTOFF,self.index,apply)

    def test_oldest_kept_and_audit_read_only(self):
        self.assertEqual(self.invoke(False),1)
        self.assertFalse(self.writes)
        self.assertEqual(self.invoke(),1)
        self.assertEqual(self.writes,[(limit.BASE+"/pulls/2",{"state":"closed"})])

    def test_hold_unimported_edited_and_partial_backlog(self):
        for index in [{}, {2:(("c"*40,CUTOFF),{PATH:101})}, {2:((HEAD,CUTOFF),{"proofs/z.lean":1})}]:
            self.index=index
            self.assertEqual(self.invoke(),0)
        self.items[0]["changed_files"]=2
        with self.assertRaises(ValueError):
            self.invoke()
        self.assertFalse(self.writes)

    def test_renamed_from_proof(self):
        self.files=[dict(filename="README.md",previous_filename=PATH)]
        self.index={}
        self.assertEqual(self.invoke(),0)

    def test_import_never_falls_back_to_code_or_post_cutoff_policy(self):
        self.files=[dict(filename="README.md")]
        for head, created in [(HEAD,TIME), ("c"*40,TIME), (HEAD,"2026-12-02T00:00:00Z")]:
            with self.subTest(head=head,created=created):
                self.items[0]["head"]["sha"]=head
                self.items[0]["created_at"]=created
                self.assertEqual(self.invoke(),0)
        self.assertFalse(self.writes)

    def test_owner_hold_applies_to_both_write_paths(self):
        env=dict(GITHUB_REPOSITORY=limit.REPO,GITHUB_EVENT_NAME="workflow_dispatch",
                 LIMIT_MODE="apply",LIMIT_STEP="reconcile",DRAIN_ENABLED="1")
        for action in ("limit","drain-imports"):
            for step in ("plan","reconcile"):
                with self.subTest(action=action,step=step), patch.dict(
                        limit.os.environ,dict(env,LIMIT_ACTION=action,LIMIT_STEP=step),clear=True), \
                        patch.object(limit,"api") as api:
                    with self.assertRaisesRegex(ValueError,"parity, capacity and recovery"):
                        limit.main()
                    api.assert_not_called()
        with patch.dict(limit.os.environ,{},clear=True), self.assertRaisesRegex(ValueError,"disabled"):
            limit.main()

    def test_audit_and_confirmed_closure_modes(self):
        self.files=[dict(filename=PATH,status="added")]
        for mode,action,verified,drain,closed in [
                ("audit","limit","0","0",False),
                ("apply","audit-imports","0","0",False),
                ("apply","limit","1","0",True),
                ("apply","drain-imports","1","1",True)]:
            job=dict(uid=7,login="test",ids=[] if action=="limit" else [2])
            env=dict(GITHUB_REPOSITORY=limit.REPO,GITHUB_EVENT_NAME="workflow_dispatch",
                     LIMIT_MODE=mode,LIMIT_ACTION=action,LIMIT_STEP="reconcile",DRAIN_ENABLED=drain,
                     MIGRATION_VERIFIED=verified,LIMIT_JOB=json.dumps(job),LIMIT_PRS="2",
                     LIMIT_CUTOFF=TIME,LIMIT_SHA256="0"*64)
            self.writes.clear()
            with self.subTest(mode=mode,action=action), patch.dict(limit.os.environ,env,clear=True), \
                    patch.object(limit,"api",self.call), patch.object(limit.time,"sleep"), \
                    patch.object(limit,"receipts",return_value=self.index):
                limit.main()
                self.assertEqual(len(self.writes),int(closed))

    def test_late_fallback_math_held_even_for_write_role(self):
        self.role = ("write","write")
        self.index = {}
        self.items[0]["created_at"] = "2026-12-02T00:00:00Z"
        code = dict(filename="README.md", status="modified")
        for files in [
            [dict(filename=PATH, status="added")],
            [dict(filename="statements/A.lean", status="added")],
            [code, dict(filename="reductions/A.lean", status="added")],
            [dict(code, status="renamed", previous_filename=PATH)],
            [dict(code, status="renamed")],
        ]:
            with self.subTest(files=files):
                self.files = files
                self.items[0]["changed_files"] = len(files)
                self.assertEqual(self.invoke(False), 0)
                self.assertEqual(self.invoke(), 0)
        self.assertFalse(self.writes)

    def test_write_and_maintain_are_distinct_for_excess_code(self):
        self.index = {}
        self.files = [dict(filename="README.md", status="modified")]
        for created in (TIME, "2026-12-02T00:00:00Z"):
            self.items[0]["created_at"] = created
            self.role = ("maintain","write")
            self.assertEqual(self.invoke(), 0)
            self.role = ("write","write")
            self.assertEqual(self.invoke(), 1)

    def test_roles_and_explicit_exemptions(self):
        self.assertEqual(self.invoke(exempt=limit.maintainers("Other, TEST")),0)
        for self.role in [("admin","admin"),("maintain","write"),("unknown","write"),("read","admin")]:
            self.assertEqual(self.invoke(),0)
        self.assertFalse(self.writes)

    def test_ambiguous_permissions(self):
        self.call=lambda *args: {}
        with self.assertRaises(KeyError):
            self.invoke()
        self.assertFalse(self.writes)

    def test_race_reopens(self):
        self.changed_on_close=True
        with self.assertRaises(RuntimeError):
            self.invoke()
        self.assertEqual([x[1]["state"] for x in self.writes],["closed","open"])

    def test_global_cursor_paging(self):
        def graphql(path, body, method):
            page = int(body["variables"]["cursor"] or 0)
            rows = [dict(number=i+1,createdAt=TIME,author=dict(__typename="User",login="test",databaseId=7))
                    for i in range(page*100,(page+1)*100)]
            info = dict(endCursor=str(page+1),hasNextPage=page<10)
            return dict(data=dict(repository=dict(pullRequests=dict(nodes=rows,totalCount=1100,pageInfo=info))))
        self.assertEqual(list(limit.global_authors(graphql)),[(7,"test")])
        with self.assertRaises(ValueError):
            limit.global_authors(lambda *args: dict(errors=[{"message":"partial"}]))

    def test_changing_inventory_only_discovers_candidates(self):
        def graphql(path, body, method):
            first = body["variables"]["cursor"] is None
            rows = [dict(number=1 if first else 2,createdAt=TIME,author=dict(USER,__typename="User",databaseId=7))]
            info = dict(endCursor="next",hasNextPage=first)
            return dict(data=dict(repository=dict(pullRequests=dict(nodes=rows,totalCount=3 if first else 2,pageInfo=info))))
        self.assertEqual(list(limit.global_authors(graphql)),[(7,"test")])
        with patch.object(limit,"author_prs",return_value=[(limit.instant(TIME),1)]) as refresh:
            self.assertEqual(self.invoke(),0)
            refresh.assert_called_once()
        self.assertFalse(self.writes)

    def test_receipt_digest(self):
        row = dict(pr=2,head=HEAD,path=PATH,seq=101,filed_at=TIME,url="https://lefttosolve.com/r/101")
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"links"
            p.write_text(json.dumps(row)+"\n")
            self.assertEqual(limit.receipts(p,hashlib.sha256(p.read_bytes()).hexdigest()),self.index)
            with self.assertRaises(ValueError):
                limit.receipts(p,"0"*64)
            p.write_bytes(b"")
            self.assertEqual(limit.receipts(p,hashlib.sha256(b"").hexdigest()),{})
            with self.assertRaises(ValueError):
                limit.receipts(p,"0"*64)


    def test_explicit_drain_can_close_only_imported_pr(self):
        self.items=[pr(2)]
        self.items[0]["draft"]=False
        self.files=[dict(filename=PATH,status="modified")]
        self.assertEqual(self.invoke(),0)
        with patch.object(limit.time,"sleep"):
            self.assertEqual(limit.reconcile(self.call,7,"test",(),CUTOFF,self.index,True,[2]),1)
        self.assertEqual(self.writes,[(limit.BASE+"/pulls/2",{"state":"closed"})])

    def test_drain_refuses_mixed_drafts_and_changed_revisions(self):
        self.items[0]["draft"]=False
        self.files=[dict(filename=PATH,status="added"),dict(filename="README.md",status="added")]
        self.items[0]["changed_files"]=2
        def drain():
            return limit.reconcile(self.call,7,"test",(),CUTOFF,self.index,True,[2])
        self.assertEqual(drain(),0)
        self.items[0]["changed_files"]=1
        self.files.pop()
        self.items[0]["draft"]=True
        self.assertEqual(drain(),0)
        self.items[0]["draft"]=False
        self.files[0]["status"]="removed"
        self.assertEqual(drain(),0)
        self.files[0]["status"]="added"
        self.items[0]["head"]["sha"]="e"*40
        self.assertEqual(drain(),0)
        self.assertFalse(self.writes)

    def test_scoped_plan_and_batch_cap(self):
        self.assertEqual(limit.selection("4,5"),[4,5])
        for raw in ["1,1","1,2,3,4,5,6","-1","","2$"]:
            with self.assertRaises(ValueError):
                limit.selection(raw)
        event=dict(pull_request=dict(user=dict(USER,type="User"),created_at=TIME,number=2))
        self.assertEqual(limit.plan(None,event,False,"",{},0),
                         [dict(uid=7,login="test",ids=[],trigger=[TIME,2])])
        inventory={(n,"u"+str(n)):[(CUTOFF,1),(CUTOFF,2)] for n in range(1,28)}
        with patch.object(limit,"global_authors",return_value=inventory):
            a=limit.plan(None,None,False,"",{},0)
            b=limit.plan(None,None,False,"",{},1)
            self.assertEqual(len(a),limit.SWEEP_AUTHORS)
            self.assertEqual(b[0]["uid"],limit.SWEEP_AUTHORS+1)

    def test_held_filings_cannot_starve_the_rest_of_a_stable_queue(self):
        for size in (1, 5, 6, 8, 24):
            inventory={(n,"u"+str(n)):[(CUTOFF,i) for i in range(1,27)] for n in range(1,size+1)}
            seen={k:set() for k in inventory}
            with patch.object(limit,"global_authors",return_value=inventory):
                for window in range(40):
                    for job in limit.plan(None,None,False,"",{},window):
                        keeper,*extra=job["candidates"]
                        self.assertEqual(keeper[1],1)
                        self.assertLessEqual(len(extra),3)
                        seen[job["uid"],job["login"]].update(n for _,n in extra)
            self.assertTrue(all(rows==set(range(2,27)) for rows in seen.values()))

    def test_schedule_rechecks_older_filing_and_target_even_after_discovery(self):
        pairs=[[TIME,2],[TIME,1]]
        def review():
            with patch.object(limit,"author_prs",side_effect=AssertionError("unexpected author listing")):
                return limit.reconcile(self.call,7,"test",(),CUTOFF,self.index,False,candidates=pairs)
        self.assertEqual(review(),1)
        for row in self.items:
            row["state"]="closed"
            self.assertEqual(review(),0)
            row["state"]="open"
        self.items[1]["user"]=dict(USER,id=8)
        with self.assertRaisesRegex(ValueError,"PR changed"):
            review()
        self.assertFalse(self.writes)

    def test_large_author_event_needs_only_one_confirmed_older_pr(self):
        def issues(path):
            self.assertIn("page=1",path)
            return [pr(n) for n in range(1,101)]
        self.assertEqual(limit.author_prs(issues,7,"test",[TIME,10000]),[(CUTOFF,1),(CUTOFF,10000)])
        self.assertEqual(limit.author_prs(issues,7,"test",[TIME,1]),[(CUTOFF,1),(CUTOFF,2)])

    def test_403_is_not_a_permission_answer(self):
        def denied(*args):
            raise limit.HTTPError("url",403,"forbidden",None,None)
        self.call=denied
        with self.assertRaisesRegex(RuntimeError,"403"):
            self.invoke()
        self.assertFalse(self.writes)

    def test_user_inventory_pages_past_non_pr_issues(self):
        def issues(path):
            if path.endswith("page=1"):
                return [dict(user=USER,state="open",number=n) for n in range(3,103)]
            return self.items
        self.assertEqual(limit.author_prs(issues,7,"test"),[(CUTOFF,1),(CUTOFF,2)])

    def test_reviewer_token_confined_to_permission_endpoint(self):
        from unittest.mock import MagicMock
        opener=MagicMock()
        response=opener.open.return_value.__enter__.return_value
        response.status=200
        response.read.return_value=b"{}"
        with patch.object(limit,"build_opener",return_value=opener), patch.dict(limit.os.environ,GH_TOKEN="base",REVIEW_TOKEN="review"):
            for path,token in [("/collaborators/test/permission","review"),("/pulls/5","base")]:
                limit.api(limit.BASE+path)
                req=opener.open.call_args[0][0]
                self.assertEqual(req.get_header("Authorization"),"Bearer "+token)


if __name__=="__main__":
    unittest.main()
