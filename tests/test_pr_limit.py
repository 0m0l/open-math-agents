"""Read-only policy checks. No token, GitHub service or packages needed."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import MagicMock, patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT / "tools"))
import pr_limit as limit

TIME = "2026-12-01T00:00:00Z"
CUTOFF = limit.instant(TIME)
USER = {"id": 7, "login": "test", "type": "User"}
HEAD = "b"*40
PATH = "proofs/a.lean"
ENV = dict(GITHUB_REPOSITORY=limit.REPO,GITHUB_REF="refs/heads/main",GITHUB_EVENT_NAME="workflow_dispatch",
           LIMIT_MODE="audit",LIMIT_STEP="reconcile",LIMIT_ACTION="audit",LIMIT_WINDOW="0")


def pr(n):
    return dict(number=n,user=USER,created_at=TIME,state="open",changed_files=1,draft=False,
                base={"repo":{"full_name":limit.REPO},"ref":"main","sha":"a"*40},head={"sha":HEAD})


class Policy(unittest.TestCase):
    def setUp(self):
        self.items = [pr(2),pr(1)]
        self.role = ("read","read")
        self.files = [dict(filename=PATH,status="added")]
        self.index = {2:(HEAD,{PATH:(CUTOFF,101)})}
        self.env = patch.dict(limit.os.environ,{},clear=True)
        self.env.start()
        self.addCleanup(self.env.stop)

    def call(self,path):
        if path.endswith("/permission"):
            return dict(user=USER,role_name=self.role[0],permission=self.role[1])
        if "/files?" in path:
            return self.files
        n = int(path.split("/")[-1])
        return next(r.copy() for r in self.items if r["number"]==n)

    def invoke(self, exempt=(), imported=False, cutoff=CUTOFF):
        rows = self.items[:1] if imported else self.items
        candidates = [[r["created_at"],r["number"]] for r in rows]
        return limit.reconcile(self.call,7,"test",exempt,cutoff,self.index,candidates,imported)

    def test_workflow_only_manual_and_read_only(self):
        workflow = (ROOT / ".github/workflows/pr-limit.yml").read_text()
        self.assertIn("on:\n  workflow_dispatch:",workflow)
        self.assertIn("vars.OMA_PR_LIMIT_MODE == 'audit'",workflow)
        self.assertIn("github.ref == 'refs/heads/main'",workflow)
        self.assertIn("options: [audit, audit-imports]",workflow)
        self.assertIn("pull-requests: read",workflow)
        for word in ("write","pull_request","schedule:","cron:","queue:","secrets.","apply","drain"):
            self.assertNotIn(word,workflow)

    def test_legacy_modes_and_automatic_events_never_query(self):
        for changes in [dict(LIMIT_MODE="off"),dict(LIMIT_MODE="apply"),dict(LIMIT_ACTION="drain-imports"),
                        dict(LIMIT_ACTION="limit"),dict(GITHUB_REF="refs/heads/topic"),
                        dict(GITHUB_EVENT_NAME="pull_request_target"),dict(GITHUB_EVENT_NAME="schedule"),
                        dict(GITHUB_REPOSITORY="other/repo"),dict(LIMIT_ACTION="audit-imports"),
                        dict(LIMIT_SHA256="0"*64),dict(LIMIT_CUTOFF=TIME),dict(LIMIT_WINDOW="-1")]:
            for stage in ("plan","reconcile"):
                env = dict(ENV, LIMIT_STEP=stage, DRAIN_ENABLED="1", MIGRATION_VERIFIED="1", **changes)
                with self.subTest(changes=changes,stage=stage), patch.dict(limit.os.environ,env), patch.object(limit,"api") as api:
                    with self.assertRaises(ValueError):
                        limit.main()
                    api.assert_not_called()
        with self.assertRaises(ValueError):
            limit.main()

    def test_api_only_fixed_query_and_read_endpoints(self):
        opener = MagicMock()
        response = opener.open.return_value.__enter__.return_value
        response.status, response.read.return_value = 200, b"{}"
        with patch.object(limit,"build_opener",return_value=opener), patch.dict(limit.os.environ,GH_TOKEN="fixture"):
            for path in ("/collaborators/test/permission","/pulls/5","/pulls/5/files?per_page=100&page=1",
                         "/issues?creator=test&state=open&sort=created&direction=asc&per_page=100&page=1"):
                limit.api(limit.BASE+path)
                req = opener.open.call_args[0][0]
                self.assertEqual(req.get_method(),"GET")
                self.assertIsNone(req.data)
            limit.api("/graphql",cursor="cursor")
            req = opener.open.call_args[0][0]
            self.assertEqual(req.get_method(),"POST")
            self.assertEqual(json.loads(req.data),dict(query=limit.QUERY,variables=dict(cursor="cursor")))
            self.assertTrue(limit.QUERY.startswith("query("))
            self.assertNotIn("mutation",limit.QUERY)
            with self.assertRaises(TypeError):
                limit.api(limit.BASE+"/pulls/2",{"state":"closed"},"PATCH")
            for path in ("/graphql?query=other",limit.BASE+"/issues/2/comments","/user"):
                with self.assertRaises(ValueError):
                    limit.api(path)
            self.assertEqual(opener.open.call_count,5)

    def test_oldest_kept_and_audit_read_only(self):
        with patch.object(limit,"log") as log:
            self.assertEqual(self.invoke(),1)
            log.assert_any_call("earliest filing in scan #1")
            log.assert_any_call("excess open PR #2 head "+HEAD)

    def test_hold_unimported_edited_and_partial_backlog(self):
        for index in [{}, {2:("c"*40,{PATH:(CUTOFF,101)})}, {2:(HEAD,{"proofs/z.lean":(CUTOFF,101)})}]:
            self.index=index
            self.assertEqual(self.invoke(),0)
        self.items[0]["changed_files"]=2
        with self.assertRaises(ValueError):
            self.invoke()

    def test_import_never_falls_back_to_code_or_post_cutoff_policy(self):
        self.files=[dict(filename="README.md")]
        for head, created in [(HEAD,TIME), ("c"*40,TIME), (HEAD,"2026-12-02T00:00:00Z")]:
            self.items[0]["head"]["sha"]=head
            self.items[0]["created_at"]=created
            self.assertEqual(self.invoke(),0)

    def test_late_fallback_math_held_even_for_write_role(self):
        self.role = ("write","write")
        self.index = {}
        self.items[0]["created_at"] = "2026-12-02T00:00:00Z"
        code = dict(filename="README.md", status="modified")
        for files in [[dict(filename=PATH,status="added")],[dict(filename="statements/A.lean",status="added")],
                      [code,dict(filename="reductions/A.lean",status="added")],
                      [dict(code,status="renamed",previous_filename=PATH)],[dict(code,status="renamed")]]:
            self.files = files
            self.items[0]["changed_files"] = len(files)
            self.assertEqual(self.invoke(),0)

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
            self.assertEqual(self.invoke(imported=True),0)

    def test_ambiguous_permissions(self):
        self.call=lambda *args: {}
        with self.assertRaises(KeyError):
            self.invoke()
        self.call=lambda *args: dict(user=dict(USER,id=42),role_name="read",permission="read")
        with self.assertRaisesRegex(ValueError,"renamed user"):
            self.invoke()
        self.call=MagicMock(side_effect=limit.HTTPError("url",403,"forbidden",None,None))
        with self.assertRaisesRegex(RuntimeError,"403"):
            self.invoke()

    def test_revision_and_role_changes(self):
        original=self.call
        for change in ["head","base","role"]:
            counts={}
            def changed(path):
                counts[path]=counts.get(path,0)+1
                row=original(path)
                if counts[path]==2:
                    if change=="role" and path.endswith("/permission"):
                        row.update(role_name="maintain",permission="write")
                    if path.endswith("/pulls/2") and change in ("head","base"):
                        row[change]=dict(row[change],sha="c"*40)
                return row
            self.call=changed
            self.assertEqual(self.invoke(),0)

    def test_global_cursor_paging(self):
        def graphql(path, cursor):
            page = int(cursor or 0)
            rows = [dict(number=i+1,createdAt=TIME,author=dict(__typename="User",login="test",databaseId=7))
                    for i in range(page*100,(page+1)*100)]
            info = dict(endCursor=str(page+1),hasNextPage=page<10)
            return dict(data=dict(repository=dict(pullRequests=dict(nodes=rows,totalCount=1100,pageInfo=info))))
        self.assertEqual(list(limit.global_authors(graphql)),[(7,"test")])
        with self.assertRaises(ValueError):
            limit.global_authors(lambda *args,**kw: dict(errors=[{"message":"partial"}]))

    def test_changing_inventory_only_discovers_candidates(self):
        def graphql(path,cursor):
            first = cursor is None
            rows = [dict(number=1 if first else 2,createdAt=TIME,author=dict(USER,__typename="User",databaseId=7))]
            info = dict(endCursor="next",hasNextPage=first)
            return dict(data=dict(repository=dict(pullRequests=dict(nodes=rows,totalCount=3 if first else 2,pageInfo=info))))
        self.assertEqual(list(limit.global_authors(graphql)),[(7,"test")])
        self.items[1]["state"]="closed"
        self.assertEqual(self.invoke(),0)

    def test_receipt_digest_and_per_path_filing_times(self):
        row = dict(pr=2,head=HEAD,path=PATH,seq=101,filed_at=TIME,url="https://lefttosolve.com/r/101")
        later = "2026-12-01T00:01:00Z"
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"links"
            def load(rows):
                p.write_text("".join(json.dumps(r)+"\n" for r in rows))
                return limit.receipts(p,hashlib.sha256(p.read_bytes()).hexdigest())
            self.assertEqual(load([row]),self.index)
            self.assertEqual(load([]),{})
            with self.assertRaises(ValueError):
                limit.receipts(p,"0"*64)
            other=dict(row,path="proofs/b.lean",seq=102,url="https://lefttosolve.com/r/102",filed_at=later)
            self.index=load([row,other])
            self.files.append(dict(filename=other["path"],status="modified"))
            self.items[0]["changed_files"]=2
            self.assertEqual(self.invoke(imported=True),0)
            self.assertEqual(self.invoke(imported=True,cutoff=limit.instant(later)),1)
            self.items[0]["created_at"]=later
            self.assertEqual(self.invoke(imported=True,cutoff=limit.instant(later)),0)
            for bad in (dict(other,head="e"*40),row,dict(other,url=row["url"])):
                with self.assertRaises(ValueError):
                    load([row,bad])

    def test_import_audit_holds_mixed_drafts_and_changed_revisions(self):
        self.items=[pr(2)]
        self.assertEqual(self.invoke(imported=True),1)
        self.files.append(dict(filename="README.md",status="added"))
        self.items[0]["changed_files"]=2
        self.assertEqual(self.invoke(imported=True),0)
        self.items[0]["changed_files"]=1
        self.files.pop()
        self.items[0]["draft"]=True
        self.assertEqual(self.invoke(imported=True),0)
        self.items[0]["draft"]=False
        self.files[0]["status"]="removed"
        self.assertEqual(self.invoke(imported=True),0)
        self.files[0]["status"]="added"
        self.items[0]["head"]["sha"]="e"*40
        self.assertEqual(self.invoke(imported=True),0)

    def test_paginated_file_coverage_and_no_overlaps(self):
        rows = [dict(filename=f"docs/{n}.md", status="added") for n in range(100)]
        self.items[0]["changed_files"]=101
        self.index={}
        original=self.call
        def page(path):
            if path.endswith("page=1"):
                return rows
            if path.endswith("page=2"):
                return self.files
            return original(path)
        self.call=page
        self.assertEqual(self.invoke(),0)  # math only on page two
        self.files=[rows[0]]
        with self.assertRaisesRegex(ValueError,"overlapping"):
            self.invoke()
        self.files=[]
        with self.assertRaisesRegex(ValueError,"incomplete"):
            self.invoke()

    def test_indexed_pr_rules_are_identical_for_both_audits(self):
        for files in [[dict(filename=PATH,status="removed")],
                      [dict(filename=PATH,status="renamed",previous_filename="README.md")],
                      [dict(filename=PATH,status="added"),dict(filename="README.md",status="added")]]:
            self.files=files
            self.items[0]["changed_files"]=len(files)
            for imported in (True,False):
                with patch.object(limit,"log") as log:
                    self.assertEqual(self.invoke(imported=imported),0)
                    log.assert_any_call("hold #2 pending migration review")
                    self.assertFalse(any("receipt" in c.args[0] for c in log.call_args_list))
        self.files=[dict(filename=PATH,status="added")]
        self.items[0].update(changed_files=1,draft=True)
        self.assertEqual(self.invoke(),0)

    def test_unknown_roles_are_not_exemptions(self):
        for self.role,message in [(("maintain","write"),"verified exempt role"),
                                  (("custom","write"),"uncertain role, account unreviewed")]:
            with patch.object(limit,"log") as log:
                self.assertEqual(self.invoke(),0)
                log.assert_any_call(message)

    def test_changed_revision_identifies_remaining_candidates(self):
        self.items.extend([pr(3),pr(4)])
        original=self.call
        seen=[]
        def revised(path):
            seen.append(path)
            row=original(path)
            if path.endswith("/pulls/2") and seen.count(path)>1:
                row["head"]={"sha":"e"*40}
            return row
        self.call=revised
        with patch.object(limit,"log") as log:
            self.assertEqual(self.invoke(),0)
            log.assert_any_call("hold #2, revision changed")
            log.assert_any_call("unreviewed #3, #4")

    def test_account_filter_skips_global_discovery(self):
        def issues(path):
            self.assertIn("/issues?creator=test&",path)
            if path.endswith("page=1"):
                return [dict(user=USER,state="open",number=n) for n in range(1000,1100)]
            return [dict(pr(n),pull_request={}) for n in range(1,8)]
        with patch.object(limit,"global_authors",side_effect=AssertionError("unexpected full scan")):
            jobs=limit.plan(issues,False,"",{},1,"test")
            self.assertEqual([n for _,n in jobs[0]["candidates"]],[1,5,6,7])
            self.assertEqual(limit.plan(issues,False,"",{},2,"test"),[])
            for login in ("bad&login","user/name"):
                with self.assertRaises(ValueError):
                    limit.plan(issues,False,"",{},0,login)
            with self.assertRaises(ValueError):
                limit.plan(issues,True,"2",self.index,0,"test")

    def test_account_filter_stops_on_ambiguous_identity(self):
        rows=[dict(pr(1),pull_request={}),dict(pr(2),pull_request={},user=dict(USER,id=8))]
        with self.assertRaisesRegex(ValueError,"account changed"):
            limit.plan(lambda path:rows,False,"",{},0,"test")

    def test_scoped_plan_and_batch_cap(self):
        self.assertEqual(limit.selection("4,5"),[4,5])
        for raw in ["1,1","1,2,3,4,5,6","-1","","2$"]:
            with self.assertRaises(ValueError):
                limit.selection(raw)
        self.assertEqual(limit.plan(self.call,True,"2",self.index,0)[0]["candidates"],[[TIME,2]])
        inventory={(n,"u"+str(n)):[(CUTOFF,1),(CUTOFF,2)] for n in range(1,28)}
        with patch.object(limit,"global_authors",return_value=inventory):
            a=limit.plan(None,False,"",{},0)
            b=limit.plan(None,False,"",{},1)
            self.assertEqual(len(a),limit.SWEEP_AUTHORS)
            self.assertEqual(b[0]["uid"],limit.SWEEP_AUTHORS+1)

    def test_held_filings_cannot_starve_the_rest_of_a_stable_queue(self):
        for size in (1, 5, 6, 8, 24):
            inventory={(n,"u"+str(n)):[(CUTOFF,i) for i in range(1,27)] for n in range(1,size+1)}
            seen={k:set() for k in inventory}
            with patch.object(limit,"global_authors",return_value=inventory):
                for window in range(40):
                    for job in limit.plan(None,False,"",{},window):
                        keeper,*extra=job["candidates"]
                        self.assertEqual(keeper[1],1)
                        self.assertLessEqual(len(extra),3)
                        seen[job["uid"],job["login"]].update(n for _,n in extra)
            self.assertTrue(all(rows==set(range(2,27)) for rows in seen.values()))

    def test_audit_rechecks_older_filing_and_target_even_after_discovery(self):
        self.assertEqual(self.invoke(),1)
        for row in self.items:
            row["state"]="closed"
            self.assertEqual(self.invoke(),0)
            row["state"]="open"
        self.items[1]["user"]=dict(USER,id=8)
        with self.assertRaisesRegex(ValueError,"PR changed"):
            self.invoke()

    def test_manual_plan_to_reconcile(self):
        with tempfile.TemporaryDirectory() as tmp:
            output=Path(tmp)/"output"
            for action in ("audit","audit-imports"):
                env=dict(ENV,LIMIT_ACTION=action,GITHUB_OUTPUT=str(output),LIMIT_STEP="plan")
                if action=="audit-imports":
                    env.update(LIMIT_CUTOFF=TIME,LIMIT_SHA256="0"*64,LIMIT_PRS="2")
                with patch.dict(limit.os.environ,env),patch.object(limit,"api",self.call), \
                        patch.object(limit,"global_authors",return_value={(7,"test"):[(CUTOFF,1),(CUTOFF,2)]}), \
                        patch.object(limit,"receipts",return_value=self.index) as links,patch.object(limit,"log") as log:
                    output.write_text("")
                    limit.main()
                    job,=json.loads(output.read_text().split("=",1)[1])
                    limit.os.environ.update(LIMIT_STEP="reconcile",LIMIT_JOB=json.dumps(job))
                    limit.main()
                    if action=="audit":
                        links.assert_not_called()
                        log.assert_any_call("hold #2 pending migration review")
                    else:
                        log.assert_any_call("receipt metadata matches #2 head "+HEAD)


if __name__=="__main__":
    unittest.main()
