#!/usr/bin/env python3
"""tools/proposal_vote.py against a mocked GitHub API: the listing (every open proposal and write-up,
all pages) and who may vote (qualifies(), shared with the review tallies). No network.
Run: python3 -I tests/test_proposal_vote.py"""
import datetime as dt
import os
import tempfile
import sys
import unittest
import urllib.parse
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import proposal_vote as pv  # noqa: E402


def pr(n, title):
    return {"number": n, "title": title}


class FakeSearch:
    """Search answers paged by per_page/page, per phrase; optional failures per (phrase, page)."""

    def __init__(self, by_phrase, fail=None):
        self.by_phrase, self.fail, self.calls = by_phrase, dict(fail or {}), []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append(path)
        assert path.startswith("search/issues?"), path
        qs = urllib.parse.parse_qs(path.split("?", 1)[1])
        q, per, page = qs["q"][0], int(qs["per_page"][0]), int(qs["page"][0])
        phrase = q.split('in:title "', 1)[1].rstrip('"')
        if self.fail.get((phrase, page), 0) > 0:
            self.fail[(phrase, page)] -= 1
            raise RuntimeError("HTTP 502")
        rows = self.by_phrase.get(phrase, [])
        return {"items": rows[(page - 1) * per: page * per]}


class OpenPrs(unittest.TestCase):
    def setUp(self):
        p = mock.patch.object(pv.time, "sleep")
        p.start()
        self.addCleanup(p.stop)

    def test_all_pages_are_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(1, 251)]
        fake = FakeSearch({"problem proposal": rows})
        with mock.patch.object(pv, "api", fake):
            got = pv.open_prs("problem proposal")
        self.assertEqual([i["number"] for i in got], list(range(1, 251)))  # 250 > the old single page of 50
        self.assertEqual(len(fake.calls), 3)

    def test_full_last_page_asks_once_more_then_stops(self):
        fake = FakeSearch({"write-up": [pr(n, f"Write-up: w{n}") for n in range(100)]})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("write-up")), 100)
        self.assertEqual(len(fake.calls), 2)

    def test_failed_page_is_retried(self):
        fake = FakeSearch({"write-up": [pr(1, "Write-up: x")]}, fail={("write-up", 1): 2})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual([i["number"] for i in pv.open_prs("write-up")], [1])

    def test_page_failing_three_times_keeps_what_was_read(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(150)]
        fake = FakeSearch({"problem proposal": rows}, fail={("problem proposal", 2): 3})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("problem proposal")), 100)

    def test_main_processes_every_kind_past_fifty(self):
        fake = FakeSearch({
            "problem proposal": [pr(n, f"Problem proposal: p{n}") for n in range(1, 121)] + [pr(999, "Re: problem proposal")],
            "write-up": [pr(500, "Write-up: w")],
            "physics proposal": [pr(n, f"Physics proposal: q{n}") for n in range(600, 660)],  # no longer voted on
        })
        done = []
        with mock.patch.object(pv, "api", fake), mock.patch.object(pv, "read_pr", lambda n, *_: {}), \
                mock.patch.object(pv, "process", lambda n, kind, *_: done.append((n, kind))):
            pv.main()
        kinds = {}
        for n, kind in done:
            kinds.setdefault(kind, []).append(n)
        self.assertEqual(len(kinds["proposal"]), 120)  # title prefix filter drops #999
        self.assertNotIn(999, kinds["proposal"])
        self.assertEqual(kinds["writeup"], [500])
        self.assertNotIn("physics", kinds)  # the physics catalogue is curated by the maintainers, no vote


class Order(unittest.TestCase):
    def item(self, n, age_days=5, updated="u1", labels=("problem-proposal",)):
        return ({"number": n, "created_at": day(age_days), "updated_at": updated,
                 "labels": [{"name": x} for x in labels]}, "proposal")

    def state(self, hours=1, u="u1", a=0, **kw):
        t = (pv.NOW - dt.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")
        return {"t": t, "u": u, "a": a, "o": False, **kw}

    def numbers(self, items, state):
        return [it["number"] for it, _ in pv.order(items, state)]

    def test_ready_then_changed_then_new_then_stale_then_refused(self):
        items = [self.item(1, labels=()), self.item(2), self.item(3, updated="u2"), self.item(4),
                 self.item(5), self.item(6)]
        state = {"3": self.state(), "4": self.state(a=3), "5": self.state(hours=7), "6": self.state(a=3, f=True, hours=7)}
        self.assertEqual(self.numbers(items, state), [4, 3, 2, 1, 5, 6])

    def test_recent_unchanged_is_skipped(self):
        self.assertEqual(self.numbers([self.item(1), self.item(2)], {"1": self.state(), "2": self.state(a=3, o=True)}), [])

    def test_read_again_once_the_open_time_ends(self):
        it, kind = self.item(1)
        it["created_at"] = (pv.NOW - dt.timedelta(hours=49)).strftime("%Y-%m-%dT%H:%M:%SZ")  # read when 47 h old
        self.assertEqual(self.numbers([(it, kind)], {"1": self.state(hours=2)}), [1])

    def test_failed_read_goes_behind_new_ones(self):
        self.assertEqual(self.numbers([self.item(1), self.item(2)], {"1": self.state(u=None)}), [2, 1])


class Safety(unittest.TestCase):
    """Fresh votes, failed lookups, the write cap and bad state."""
    PR = {"state": "open", "user": {"login": "a"}, "head": {"sha": "h"}, "labels": [{"name": "writeup"}],
          "draft": False, "comments": 0}

    def setUp(self):
        for d in (pv._qual, pv._hist):
            d.clear()
            self.addCleanup(d.clear)
        for p in (mock.patch.object(pv, "_searches", []), mock.patch.object(pv, "SEARCH_UNTIL", None),
                  mock.patch.object(pv.time, "sleep"), mock.patch.object(pv, "WRITE_GAP", 0),
                  mock.patch.dict(pv._writes, {"n": 0, "last": 0.0}),
                  mock.patch.object(pv.writeup_check, "confirmed_results", return_value=set()),
                  mock.patch.object(pv.writeup_check, "check", lambda *a: [])):
            p.start()
            self.addCleanup(p.stop)

    def data(self, objector=None):
        rs = [{"state": "APPROVED", "commit_id": "h", "user": {"login": x}} for x in "bcd"]
        if objector:
            rs.append({"state": "CHANGES_REQUESTED", "user": {"login": objector}})
        files = [{"filename": "content/papers/x.md", "status": "added", "sha": "s"}]
        return {"pr": dict(self.PR, created_at=day(5)), "files": files, "reviews": rs, "comments": []}

    def test_objection_with_a_failed_lookup_blocks_the_merge(self):
        for where in ("users/e", "collaborators/e/"):
            with self.subTest(where=where):
                pv._qual.clear()

                def api(path, method="GET", fields=None, paginate=False):
                    if where in path:
                        raise RuntimeError(f"GET {path}: HTTP 502")
                    if path.startswith("users/"):
                        return {"type": "User", "created_at": day(400)}
                    if "/collaborators/" in path:
                        return {"permission": "write"}
                    if where == "collaborators/e/" and path.startswith("search/issues?") and method == "GET":
                        return {"total_count": 0}  # cannot rule out a maintainer
                    if "/git/blobs/" in path:
                        return {"size": 1, "content": "eA=="}
                    raise AssertionError(f"{method} {path}")   # no merge, no tally
                data = self.data("e")
                with mock.patch.object(pv, "api", api), mock.patch.object(pv, "read_pr", lambda n: data):
                    with self.assertRaisesRegex(RuntimeError, "lookup failed"):
                        pv.process(1, "writeup", data)
                self.assertNotIn(("e", False), pv._qual)   # asked again next time

    def test_failed_or_incomplete_search_does_not_disqualify_an_objector(self):
        for result in (RuntimeError("HTTP 422"), RuntimeError("HTTP 404"), None, {},
                       {"total_count": False}, {"total_count": -1}, {"total_count": 0, "items": [{}]},
                       {"total_count": 0, "items": [], "incomplete_results": True}):
            with self.subTest(result=result), mock.patch.object(pv, "api", side_effect=[
                    {"type": "User", "created_at": day(400)}, {"permission": "read"}, result]):
                ok, why = pv.qualifies("e", strict=False)
                self.assertFalse(ok)
                self.assertTrue(pv.unsure(why))
                self.assertNotIn(("e", False), pv._qual)

    def test_permission_failure_cannot_disqualify_a_potential_maintainer(self):
        for count in (0, 1):
            with self.subTest(count=count), mock.patch.object(pv, "api", side_effect=[
                    {"type": "User", "created_at": day(400)}, RuntimeError("HTTP 403"), {"total_count": count}]):
                ok, why = pv.qualifies("e", strict=False)
                self.assertEqual(ok, bool(count))
                self.assertEqual(pv.unsure(why), not ok)

    def test_permission_throttle_stops_before_a_contribution_search(self):
        for error in ("HTTP 429", "HTTP 403 secondary rate limit", "HTTP 502 gitmon refuses",
                      "HTTP 503 haproxy", "HTTP 502 fail-fast:network"):
            with self.subTest(error=error), mock.patch.object(pv, "api", side_effect=[
                    {"type": "User", "created_at": day(400)}, RuntimeError(error)]) as api:
                ok, why = pv.qualifies("e", strict=False)
                self.assertFalse(ok)
                self.assertRegex(why, pv.THROTTLED)
                self.assertEqual(api.call_count, 2)
                self.assertNotIn(("e", False), pv._qual)

    def test_only_live_votes_need_eligibility_checks(self):
        data = self.data()
        data["reviews"] = [
            {"user": {"login": "b"}, "state": "CHANGES_REQUESTED", "commit_id": "old"},
            {"user": {"login": "b"}, "state": "DISMISSED"},
            {"user": {"login": "c"}, "state": "APPROVED", "commit_id": "old"},
            {"user": {"login": "d"}, "state": "CHANGES_REQUESTED", "commit_id": "old"},
        ]
        with mock.patch.object(pv, "api", return_value={"content": "eA=="}), \
                mock.patch.object(pv, "qualifies", return_value=(True, "ok")) as check, \
                mock.patch.object(pv, "tally_comment") as tally:
            pv.process(1, "writeup", data)
        check.assert_called_once_with("d", strict=False)
        self.assertIn("Changes requested: @d", tally.call_args.args[1])
        self.assertIn("@c (approved an earlier version", tally.call_args.args[1])

    def test_merge_uses_fresh_votes_and_holds_but_one_blob(self):
        for change in ("none", "objection", "withdraw", "hold", "draft", "head", "closed"):
            with self.subTest(change=change):
                data = self.data()
                calls = []

                def api(path, method="GET", fields=None, paginate=False):
                    calls.append((method, path))
                    if "/git/blobs/" in path:
                        return {"size": 1, "content": "eA=="}
                    if path.endswith("/pulls/1"):
                        edits = {"hold": {"labels": [{"name": pv.HOLD}]}, "draft": {"draft": True},
                                 "head": {"head": {"sha": "new"}}, "closed": {"state": "closed"}}
                        return dict(data["pr"], **edits.get(change, {}))
                    if "/reviews?" in path and paginate:
                        if change == "objection":
                            return self.data("e")["reviews"]
                        return data["reviews"][:-1] if change == "withdraw" else data["reviews"]
                    if path.endswith("/merge") and method == "PUT":
                        self.assertEqual(fields["sha"], "h")
                        return {"merged": True}
                    raise AssertionError((method, path))

                with mock.patch.object(pv, "api", api), mock.patch.object(pv, "tally_comment"), \
                        mock.patch.object(pv, "qualifies", return_value=(True, "ok")):
                    if change == "none":
                        self.assertTrue(pv.process(1, "writeup", data))
                    else:
                        with self.assertRaisesRegex(RuntimeError, "changed"):
                            pv.process(1, "writeup", data)
                self.assertEqual(sum(m == "PUT" for m, _ in calls), int(change == "none"))
                self.assertEqual(sum("/git/blobs/" in path for _, path in calls), 1)

    def test_merge_failure_waits_for_another_vote_check(self):
        for reason in ("HTTP 405: Base branch was modified", "HTTP 403: Resource not accessible by integration",
                       "HTTP 409: Head branch was modified"):
            with self.subTest(reason=reason), mock.patch.object(pv, "api", side_effect=RuntimeError(reason)) as api, \
                    mock.patch.object(pv.subprocess, "run") as run:
                with self.assertRaises(RuntimeError):
                    pv.merge(1, "h", "t")
                self.assertEqual(api.call_count, 1)
                run.assert_not_called()

    def test_unconfirmed_merge_is_not_success(self):
        with mock.patch.object(pv, "api", return_value={"merged": False}), self.assertRaises(RuntimeError):
            pv.merge(1, "h", "t")

    def run_main(self, items, process, state):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "s.json")
            Path(path).write_text(state)
            with mock.patch.object(pv, "STATE_PATH", path), mock.patch.object(pv, "read_pr", lambda n, *_: {}), \
                    mock.patch.object(pv, "api", FakeSearch({"problem proposal": items})), \
                    mock.patch.object(pv, "process", process):
                pv.main()
            return pv.json.loads(Path(path).read_text())

    def items(self, count):
        return [dict(pr(n, f"Problem proposal: {n}"), created_at=day(5), updated_at="u", labels=[])
                for n in range(1, count + 1)]

    def test_bad_state_costs_only_reads(self):
        for state in ("[]", "{", '{"1": 3, "2": {"t": 5}, "3": {}}'):
            seen = []
            self.run_main(self.items(3), lambda n, *_: seen.append(n), state)
            self.assertEqual(seen, [1, 2, 3])

    def test_throttled_voter_lookup_stops_before_next_voter(self):
        with mock.patch.object(pv, "api", side_effect=[{"size": 1, "content": "eA=="}, RuntimeError("HTTP 429")]) as api:
            with self.assertRaisesRegex(RuntimeError, "HTTP 429"):
                pv.process(1, "writeup", self.data())
        self.assertEqual(api.call_count, 2)

    def test_expired_budget_after_read_stops_before_processing(self):
        process = mock.Mock()
        with mock.patch.object(pv, "MAX_SECONDS", 1), mock.patch.object(pv.time, "monotonic", side_effect=[0, 0, 0, 0, 2, 2]):
            self.run_main(self.items(1), process, "{}")
        process.assert_not_called()

    def test_listing_throttle_does_not_repeat_the_request(self):
        with mock.patch.object(pv, "api", side_effect=RuntimeError("HTTP 403 secondary rate limit")) as api:
            pv.main()
        self.assertEqual(api.call_count, 1)

    def test_throttled_worker_stops_other_reads(self):
        stopped = pv.threading.Event()
        with mock.patch.object(pv, "api", side_effect=RuntimeError("HTTP 429")) as api:
            with self.assertRaises(RuntimeError):
                pv.read_pr(1, stopped)
            with self.assertRaises(RuntimeError):
                pv.read_pr(2, stopped)
        self.assertEqual(api.call_count, 1)

    def test_first_throttle_stops_the_pass(self):
        seen = []

        def process(n, *_):
            seen.append(n)
            raise RuntimeError("HTTP 429")
        self.run_main(self.items(10), process, "{}")
        self.assertEqual(seen, [1])

    def test_late_throttle_preserves_waiting_work_without_dispatching(self):
        items = self.items(3)
        seen = []

        def process(n, *_):
            seen.append(n)
            if n == 2:
                raise RuntimeError("HTTP 429")
            return True

        with tempfile.TemporaryDirectory() as d, mock.patch.object(pv, "STATE_PATH", d + "/state.json"), \
                mock.patch.object(pv, "read_pr", return_value={}), mock.patch.object(pv, "api") as api, \
                mock.patch.object(pv, "open_prs", side_effect=[items, [], items[1:], []]):
            with mock.patch.object(pv, "process", process):
                pv.main()
            self.assertEqual(seen, [1, 2])
            api.assert_not_called()
            # The next listing omits the merged PR. Revisit the interrupted item and the unread one.
            seen.clear()
            with mock.patch.object(pv, "process", lambda n, *_: seen.append(n)):
                pv.main()
            self.assertEqual(seen, [2, 3])

    def test_deploy_survives_cache_save_failure(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.object(pv, "STATE_PATH", d + "/missing/state.json"), \
                mock.patch.object(pv, "open_prs", side_effect=[self.items(1), []]), \
                mock.patch.object(pv, "read_pr", return_value={}), mock.patch.object(pv, "process", return_value=True), \
                mock.patch.object(pv, "api") as api:
            pv.main()
        api.assert_called_once_with(f"repos/{pv.REPO}/actions/workflows/deploy-cloudflare.yml/dispatches",
                                    "POST", {"ref": "main"})

    def test_owed_tallies_resume_without_rereading_the_backlog_after_the_cap(self):
        items = [dict(pr(n, f"Problem proposal: p{n}"), created_at=day(5), updated_at=day(1)) for n in range(1, 6)]
        # #3 changed and #4 is now ready. Both need a read even when no comment can be posted.
        state = {str(n): {"t": pv.NOW.strftime("%Y-%m-%dT%H:%M:%SZ"), "u": day(2) if n == 3 else day(1), "w": True,
                          "a": pv.APPROVALS if n == 4 else 0} for n in range(1, 5)}
        with mock.patch.object(pv, "open_prs", side_effect=[items, []]), \
                mock.patch.object(pv, "load_state", return_value=state), mock.patch.object(pv, "save_state") as save, \
                mock.patch.multiple(pv, MAX_WRITES=0, READ_AHEAD=1), mock.patch.object(pv, "read_pr") as read, \
                mock.patch.object(pv, "process", return_value=False):
            pv.main()
        self.assertEqual({c.args[0] for c in read.call_args_list}, {3, 4, 5})
        saved = save.call_args.args[0]
        self.assertEqual(saved["1"], state["1"])
        self.assertEqual([it["number"] for it, _ in pv.order([(i, "proposal") for i in items], saved)], [1, 2])

    def test_write_cap_does_not_stop_the_reading(self):
        data = self.data()
        data["reviews"] = []
        info = {}
        with mock.patch.dict(pv._writes, {"n": pv.MAX_WRITES}), \
                mock.patch.object(pv, "api", return_value={"size": 1, "content": "eA=="}):
            pv.process(1, "writeup", data, info)
        self.assertTrue(info["w"])


def day(n, hour=12):
    """An ISO time n days before the run (pv.NOW)."""
    return (pv.NOW - dt.timedelta(days=n, hours=-hour + pv.NOW.hour)).strftime("%Y-%m-%dT%H:%M:%SZ")


class ProposalObjection(unittest.TestCase):
    def tally(self, lookup):
        # Otherwise ready to merge, with one approval already verified this pass.
        pull = {"state": "open", "user": {"login": "author"}, "head": {"sha": "abc"}, "comments": 0,
                "labels": [{"name": pv.LABEL}], "created_at": day(10)}
        files = [{"filename": "content/proposals/p.json", "status": "added", "sha": "blob"}]
        reviews = [{"user": {"login": "alice"}, "state": "APPROVED", "commit_id": "abc"},
                   {"user": {"login": "obj"}, "state": "CHANGES_REQUESTED"}]
        # Read the reviews before the blob, then recheck the head and votes before a merge.
        responses = [pull, files, reviews, {"content": "e30="}, lookup, pull, reviews, {"merged": True}, None]
        with mock.patch.object(pv, "open_prs", side_effect=[[pr(42, "Problem proposal: p")], []]), \
                mock.patch.object(pv, "api", side_effect=responses) as api, \
                mock.patch.multiple(pv, DRY=False, APPROVALS=1, MIN_OPEN_HOURS=48, STATE_PATH=""), \
                mock.patch.object(pv, "_qual", {("alice", True): (True, "contributor")}), \
                mock.patch.object(pv.proposal_check, "known_catalogue"), \
                mock.patch.object(pv.proposal_check, "check", return_value=[]), \
                mock.patch.object(pv, "tally_comment") as comment:
            pv.main()
        return api, comment

    def test_unverified_objector_waits_without_publishing_a_tally_or_merging(self):
        api, comment = self.tally(RuntimeError("HTTP 502"))
        api.assert_called_with("users/obj")
        self.assertFalse(any(call.args[0].endswith("/merge") for call in api.call_args_list))
        comment.assert_not_called()

    def test_missing_objector_does_not_block_merge(self):
        api, comment = self.tally(RuntimeError("HTTP 404"))
        api.assert_any_call(f"repos/{pv.REPO}/pulls/42/merge", "PUT", mock.ANY)
        self.assertIn("@obj (account not found)", comment.call_args.args[1])


class FakeVoter:
    """users/<login>, the collaborator permission and the merged-pull-request search for one voter. `merges` are the
    merged_at times of their pull requests, oldest created first."""

    def __init__(self, age_days=400, perm="read", merges=(), user_type="User"):
        self.age, self.perm, self.merges, self.type, self.searches = age_days, perm, list(merges), user_type, []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        if path.startswith("users/"):
            return {"type": self.type, "created_at": day(self.age)}
        if "/collaborators/" in path:
            return {"permission": self.perm}
        assert path.startswith("search/issues?"), path
        qs = urllib.parse.parse_qs(path.split("?", 1)[1])
        assert "is:merged" in qs["q"][0], path
        if qs["per_page"] == ["1"]:  # the light check for an objection: only the count
            self.searches.append("count")
            return {"total_count": len(self.merges), "items": []}
        assert qs["per_page"] == ["100"], path
        self.searches.append(qs["order"][0])
        rows = [{"pull_request": {"merged_at": m}} for m in self.merges]
        rows = rows[:100] if qs["order"] == ["asc"] else rows[::-1][:100]
        return {"total_count": len(self.merges), "items": rows}


class Qualifies(unittest.TestCase):
    """1 Dec: one merged pull request (minutes with automated merges) made an account a voter, so one person could farm
    many voters. A contributor now needs merges on MIN_MERGED_DAYS different days, the first MIN_FIRST_MERGE_DAYS back."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.trusted = os.path.join(self.tmp.name, "trusted-reviewers")
        for p in (mock.patch.object(pv, "_searches", []), mock.patch.object(pv, "TRUSTED_PATH", self.trusted), mock.patch.object(pv, "_trusted", None),
                  mock.patch.object(pv, "MIN_ACCOUNT_DAYS", 60), mock.patch.object(pv, "MIN_MERGED_DAYS", 3),
                  mock.patch.object(pv, "MIN_FIRST_MERGE_DAYS", 30)):
            p.start()
            self.addCleanup(p.stop)
        pv._qual.clear()
        pv._hist.clear()
        self.addCleanup(pv._qual.clear)
        self.addCleanup(pv._hist.clear)

    def check(self, voter, login="someone", strict=True):
        pv._qual.clear()
        pv._hist.clear()
        with mock.patch.object(pv, "api", voter):
            return pv.qualifies(login, strict=strict)

    def test_established_contributor_votes(self):
        self.assertEqual(self.check(FakeVoter(merges=[day(90), day(40), day(10)])), (True, "contributor"))

    def test_one_merged_pull_request_is_no_longer_enough(self):
        ok, why = self.check(FakeVoter(merges=[day(90)]))
        self.assertFalse(ok)
        self.assertIn("1 of the 3 different days", why)

    def test_many_merges_on_one_day_count_as_one_day(self):
        """A farmed account: fifty automated merges in one afternoon."""
        ok, why = self.check(FakeVoter(merges=[day(45, h) for h in range(0, 24)] + [day(44, h) for h in range(0, 24)]))
        self.assertFalse(ok)
        self.assertIn("2 of the 3 different days", why)

    def test_recent_first_merge_waits(self):
        ok, why = self.check(FakeVoter(merges=[day(20), day(10), day(1)]))
        self.assertFalse(ok)
        self.assertIn("less than 30 days ago", why)

    def test_no_merge(self):
        self.assertEqual(self.check(FakeVoter()), (False, "no merged contribution in this repository yet"))

    def test_young_account(self):
        v = FakeVoter(age_days=30, merges=[day(29), day(20), day(10)])
        self.assertEqual(self.check(v), (False, "account younger than 60 days"))
        self.assertEqual(v.searches, [], "no search for an account already refused")

    def test_bots_never_vote(self):
        self.assertFalse(self.check(FakeVoter(user_type="Bot", merges=[day(90), day(40), day(10)]))[0])

    def test_maintainer_votes_without_merges(self):
        v = FakeVoter(perm="write")
        self.assertEqual(self.check(v), (True, "maintainer"))
        self.assertEqual(v.searches, [])

    def test_trusted_reviewer_votes_without_merges_or_account_age(self):
        with open(self.trusted, "w", encoding="utf-8") as f:
            f.write("# reviewers vouched for by the maintainers\n@Prof-Example  # number theory\n\nother-reviewer\n")
        self.assertEqual(self.check(FakeVoter(age_days=5), "prof-example"), (True, "trusted reviewer"))
        self.assertEqual(self.check(FakeVoter(age_days=5), "Other-Reviewer"), (True, "trusted reviewer"))
        self.assertFalse(self.check(FakeVoter(age_days=5), "number")[0], "a comment is not a login")

    def test_missing_trusted_file_lists_nobody(self):
        self.assertEqual(pv.trusted(), set())

    def test_newest_page_read_when_the_oldest_hundred_fall_on_one_day(self):
        """A real contributor whose first 150 merges came in one batch still qualifies by their later merges."""
        v = FakeVoter(merges=[day(200, h % 24) for h in range(150)] + [day(100), day(50)])
        self.assertEqual(self.check(v), (True, "contributor"))
        self.assertEqual(v.searches, ["asc", "desc"])

    def test_one_search_for_nearly_everyone(self):
        v = FakeVoter(merges=[day(n) for n in range(300, 31, -1)])
        self.assertTrue(self.check(v)[0])
        self.assertEqual(v.searches, ["asc"])

    def test_lookup_failure_does_not_count(self):
        def broken(path, *a, **k):
            raise RuntimeError("502")
        ok, why = self.check(broken)
        self.assertFalse(ok)
        self.assertIn("lookup failed", why)

    def test_rule_text_names_every_way_to_vote(self):
        t = pv.rule_text()
        for part in ("60 days old", "3 different days", "30 days ago", "maintainer", ".github/trusted-reviewers",
                     "an objection counts already with one merged pull request"):
            self.assertIn(part, t)

    def test_objection_needs_only_one_merged_pull_request(self):
        """A stricter rule must not unblock contested items: an objector who met the rule before 1 Dec still counts."""
        v = FakeVoter(merges=[day(2)])
        self.assertFalse(self.check(v)[0])
        pv._qual.clear()
        pv._hist.clear()
        with mock.patch.object(pv, "api", v):
            self.assertEqual(pv.qualifies("someone", strict=False), (True, "contributor"))
        self.assertEqual(v.searches, ["asc", "count"])

    def test_objection_reuses_the_merge_history(self):
        v = FakeVoter(merges=[day(2)])
        with mock.patch.object(pv, "api", v):
            pv.qualifies("someone")
            self.assertTrue(pv.qualifies("someone", strict=False)[0])
        self.assertEqual(v.searches, ["asc"], "no second search when the history was read in this run")

    def test_inconclusive_search_cannot_disqualify_an_objector(self):
        account = {"type": "User", "created_at": day(400)}
        for result in ({"total_count": 0, "incomplete_results": True}, None, {}):
            with self.subTest(result=result):
                voter = mock.Mock(side_effect=[account, {"permission": "read"}, result])
                ok, why = self.check(voter, strict=False)
                self.assertFalse(ok)
                self.assertTrue(why.startswith("lookup failed"), why)

    def test_incomplete_history_cannot_disqualify_a_later_objection(self):
        account = {"type": "User", "created_at": day(400)}
        for result in ({"total_count": 0, "incomplete_results": True}, None, {}):
            with self.subTest(result=result):
                voter = mock.Mock(side_effect=[account, {"permission": "read"}, result])
                self.assertFalse(self.check(voter)[0])
                with mock.patch.object(pv, "api", FakeVoter(merges=[day(2)])):
                    self.assertTrue(pv.qualifies("someone", strict=False)[0])

    def test_undated_match_cannot_disqualify_a_later_objection(self):
        with mock.patch.object(pv, "api", return_value={"total_count": 1, "items": [{"pull_request": {}}]}):
            with self.assertRaises(RuntimeError):
                pv.merge_history("someone")
        self.assertNotIn("someone", pv._hist)
        with mock.patch.object(pv, "api", FakeVoter(merges=[day(2)])):
            self.assertTrue(pv.qualifies("someone", strict=False)[0])

    def test_one_match_proves_a_merge_even_if_search_is_incomplete(self):
        with mock.patch.object(pv, "api", return_value={"total_count": 1, "incomplete_results": True}):
            self.assertTrue(pv.has_merged("someone"))
            with self.assertRaises(RuntimeError):
                pv.merge_history("someone")

    def test_objection_still_refused_without_a_merge_or_too_young(self):
        with mock.patch.object(pv, "api", FakeVoter()):
            self.assertEqual(pv.qualifies("a", strict=False), (False, "no merged contribution in this repository yet"))
        with mock.patch.object(pv, "api", FakeVoter(age_days=10, merges=[day(5)])):
            self.assertFalse(pv.qualifies("b", strict=False)[0])
        with mock.patch.object(pv, "api", FakeVoter(user_type="Bot", merges=[day(5)])):
            self.assertFalse(pv.qualifies("c", strict=False)[0])

    def test_maintainer_and_trusted_reviewer_can_object(self):
        with open(self.trusted, "w", encoding="utf-8") as f:
            f.write("prof-example\n")
        with mock.patch.object(pv, "api", FakeVoter(age_days=5)):
            self.assertEqual(pv.qualifies("prof-example", strict=False), (True, "trusted reviewer"))
        with mock.patch.object(pv, "api", FakeVoter(perm="write")):
            self.assertEqual(pv.qualifies("boss", strict=False), (True, "maintainer"))

    def test_defaults_fit_a_young_repository(self):
        """The first merge here was on 26 Nov 2026: 3 different days and a first merge 30 days back would leave no
        contributor able to confirm before late December, freezing the vote."""
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools", "proposal_vote.py"),
                  encoding="utf-8") as f:
            src = f.read()
        self.assertIn('MIN_MERGED_DAYS = int(os.environ.get("MIN_MERGED_DAYS", "2"))', src)
        self.assertIn('MIN_FIRST_MERGE_DAYS = int(os.environ.get("MIN_FIRST_MERGE_DAYS", "3"))', src)
        with mock.patch.object(pv, "MIN_MERGED_DAYS", 2), mock.patch.object(pv, "MIN_FIRST_MERGE_DAYS", 3):
            self.assertEqual(self.check(FakeVoter(merges=[day(5), day(3)])), (True, "contributor"))
            self.assertFalse(self.check(FakeVoter(merges=[day(2), day(1)]))[0])


class PacedSearch(unittest.TestCase):
    """30 searches a minute on the token: a run of new voters waits instead of ending the pass as throttled."""

    def setUp(self):
        self.clock, self.slept, self.made = 1000.0, [], []

        def sleep(s):
            self.slept.append(s)
            self.clock += s
        for p in (mock.patch.object(pv.time, "monotonic", lambda: self.clock), mock.patch.object(pv.time, "sleep", sleep),
                  mock.patch.object(pv, "api", lambda path: self.made.append((self.clock, path)) or {}),
                  mock.patch.object(pv, "_searches", []), mock.patch.object(pv, "SEARCH_UNTIL", None)):
            p.start()
            self.addCleanup(p.stop)

    def test_never_more_than_the_limit_in_any_minute(self):
        for _ in range(3 * pv.SEARCH_PER_MINUTE):
            pv.search("q=x")
            self.clock += 0.5
        times = [t for t, _ in self.made]
        self.assertEqual(len(times), 3 * pv.SEARCH_PER_MINUTE)
        self.assertLessEqual(max(sum(t <= u < t + 60 for u in times) for t in times), pv.SEARCH_PER_MINUTE)
        self.assertTrue(self.slept)

    def test_listing_and_voter_searches_share_one_window(self):
        rows = [pr(n, f"Problem proposal: p{n}") for n in range(989)]
        fake = FakeSearch({"problem proposal": rows})
        with mock.patch.object(pv, "api", fake):
            self.assertEqual(len(pv.open_prs("problem proposal")), len(rows))
        self.assertEqual(len(fake.calls), 10)
        for _ in range(16):
            pv.search("q=x")
        self.assertEqual(self.slept, [60])
        self.assertEqual(self.made[-1][0], 1060)

    def test_listing_does_not_retry_a_wait_that_would_use_the_remaining_budget(self):
        pv._searches[:] = [self.clock] * pv.SEARCH_PER_MINUTE
        with mock.patch.object(pv, "SEARCH_UNTIL", self.clock + 60):
            self.assertEqual(pv.open_prs("write-up"), [])
        self.assertEqual((self.slept, self.made), ([], []))

    def test_no_wait_past_the_end_of_the_pass_and_the_voter_is_unsure(self):
        pv._searches[:] = [self.clock] * pv.SEARCH_PER_MINUTE
        with mock.patch.object(pv, "SEARCH_UNTIL", self.clock + 30):
            with self.assertRaises(RuntimeError) as e:
                pv.search("q=x")
        self.assertEqual((self.slept, self.made), ([], []))
        self.assertTrue(pv.unsure(f"lookup failed ({e.exception})"))
        self.assertFalse(pv.THROTTLED.search(str(e.exception)), "one voter waits, not the whole pass")


if __name__ == "__main__":
    unittest.main(verbosity=1)
