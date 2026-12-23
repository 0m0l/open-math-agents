#!/usr/bin/env python3
"""The oldest pull request for a file goes first (tools/merger_turn.py, tools/verdict_one.sh):
- a review that ends without a decision keeps its file's turn on every failed exit, for 45 minutes from its first save;
- a younger one waits, outside a slot, for an older open pull request whose check has not ended (.github/merger-oldest-first)."""
import fcntl
import importlib.util
import json
import os
import random
import subprocess
import sys
import tempfile
import time
import unittest
import unittest.mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("merger_turn", ROOT / "tools/merger_turn.py")
mt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mt)
HEAD, F = "a" * 40, "proofs/mo-1.lean"
NOW = int(time.time())


class Merger(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.d = Path(temp.name)
        for name in ("base/.github", "review-rows", "writer-turns", "spool", "done", "merger-order.x", "pending-publish.y"):
            (self.d / name).mkdir(parents=True)
        self.leases = {}

    def control(self, name, text):
        (self.d / "base/.github" / name).write_text(text)

    def row(self, pr):
        (self.d / f"review-rows/{pr}.1").write_text(f"{pr}\t{HEAD}\t1\tlink\twhen\tsuccess\tcheck-proof #{pr}\n")
        (self.d / f"done/{pr}.1").touch()

    def turn(self, pr, path=F, at=NOW):
        if not (self.d / f"review-rows/{pr}.1").exists():
            self.row(pr)
        turn = self.d / f"writer-turns/{pr}.1"
        turn.write_text(f"{pr}\t{path}\n")
        os.utime(turn, (at, at))

    def runs(self, ticket, pr, path=F):
        lease = self.d / f"merger-order.x/{ticket:012d}.lock"
        self.row(pr)
        Path(f"{lease}.row").write_text(f"{pr}.1\n")
        Path(f"{lease}.path").write_text(path + "\n")
        handle = lease.open("w")
        fcntl.flock(handle, fcntl.LOCK_EX)
        self.leases[pr] = handle

    def ends(self, pr):
        self.leases.pop(pr).close()

    def back(self, pr, now=NOW, path=F, author="me", ticket=900):
        """The review of pr asks for its place: True when it steps back."""
        if not (self.d / f"review-rows/{pr}.1").exists():
            self.row(pr)
        return mt.step_back(self.d / f"merger-order.x/{ticket:012d}.lock", path, self.d / f"writer-turns/{pr}.1",
                            self.d / f"review-rows/{pr}.1", pr, now, author)

    def sweep(self, now):
        for old in (self.d / "spool").iterdir():
            old.unlink()
        mt.recover(self.d, now, set())
        return sorted(int(f.read_text().split("\t")[0]) for f in (self.d / "spool").iterdir())

    def held(self, pr, now=NOW, path=F):
        return any(n < pr and p == path for _, n, p in mt.holding_turns(self.d / "writer-turns", now))

    def settle(self, pr):
        for name in ("review-rows", "writer-turns"):
            (self.d / name / f"{pr}.1").unlink(missing_ok=True)

    def published(self, *rows, at=NOW):
        name = self.d / "pending-publish.y/open_states.json"
        name.write_text(json.dumps([dict(zip(("pr", "id", "by", "kind", "st"), row)) for row in rows]))
        os.utime(name, (at, at))


class KeptTurn(Merger):
    def test_limit_counts_from_the_first_save(self):
        self.turn(10)
        self.assertTrue(self.held(20))
        for minutes in (10, 20, 40):   # (its review fails again and saves its turn again)
            self.turn(10, at=NOW + 60 * minutes)
            self.assertTrue(self.held(20, NOW + 60 * minutes))
        self.assertTrue(self.held(20, NOW + 2699))
        self.assertFalse(self.held(20, NOW + 2700))
        self.assertTrue((self.d / "writer-turns/10.1").exists())   # (only its hold ends)
        self.assertEqual(self.held(5), False)

    def test_kept_across_a_hand_over(self):
        self.turn(10)
        self.turn(11, "statements/a.lean")
        self.held(20)
        self.settle(11)                                            # decided: nothing of it is saved
        out = self.d / "out"
        out.mkdir()
        (out / "queue.tsv").write_text("")
        (out / "done.list").write_text("10.1\npr.3." + HEAD + "\n")
        mt.checkpoint(self.d / "review-rows", out)
        lines = (out / "done.list").read_text().splitlines()
        self.assertEqual(lines, ["pr.3." + HEAD, f"since.turn.{NOW}.10.1"])
        self.assertEqual((out / "writer-turns.tsv").read_text(), f"10.1\t10\t{F}\n")   # (as older versions read it)
        self.assertTrue(all(mt.re.fullmatch(r"[A-Za-z0-9._-]+", x) for x in lines))    # (merger_loop.sh state_load)
        old, self.d = self.d, self.d / "next"
        for name in ("base/.github", "spool", "done", "review-rows"):
            (self.d / name).mkdir(parents=True)
        mt.restore_writer_turns(out / "writer-turns.tsv", self.d / "writer-turns")
        for name in lines:
            (self.d / "done" / name).touch()
        # saved again before the first sweep: the times are still both there
        again = self.d / "again"
        again.mkdir()
        (again / "queue.tsv").write_text((out / "queue.tsv").read_text())
        (again / "done.list").write_text("".join(sorted(x + "\n" for x in os.listdir(self.d / "done"))))
        mt.checkpoint(self.d / "review-rows", again)
        self.assertIn(f"since.turn.{NOW}.10.1\n", (again / "done.list").read_text())
        self.assertTrue(self.held(20, NOW + 2000))                 # (a review asks before that sweep)
        self.sweep(NOW + 2010)
        self.assertTrue(self.held(20, NOW + 2699))
        self.assertFalse(self.held(20, NOW + 2700))
        self.assertEqual(os.listdir(self.d / "done"), ["pr.3." + HEAD])
        self.d = old

    def test_a_checkpoint_of_the_version_before(self):
        source = self.d / "turns.tsv"
        source.write_text(f"10.1\t10\t{F}\n")
        mt.restore_writer_turns(source, self.d / "writer-turns")
        self.assertTrue(self.held(20, NOW + 60))
        self.assertFalse(self.held(20, NOW + 2800))

    def test_switched_off_no_limit(self):
        self.control("merger-keep-turn", "off\n")
        self.turn(10)
        self.assertTrue(self.held(20, NOW + 10**6))
        self.assertFalse((self.d / "review-rows/.since").exists())

    def test_switched_off_later_the_saved_turns_keep_their_limit(self):
        self.turn(10)
        self.turn(11, "proofs/mo-2.lean")
        self.sweep(NOW + 30)                                       # (nobody asked for these files: the sweep times them)
        self.control("merger-keep-turn", "off\n")
        self.turn(12, "proofs/mo-3.lean")                          # (saved while it is off: no limit, as before)
        (self.d / "review-rows/.fails").mkdir()
        (self.d / "review-rows/.fails/10.1").write_text(f"9 {NOW + 2600}\n")
        ready = lambda now: mt.backoff_ready(self.d, self.d / "review-rows", "10.1", b"10", now)
        self.assertTrue(self.held(20, NOW + 2699))
        self.assertTrue(ready(NOW + 2699))
        self.assertFalse(self.held(20, NOW + 2700))
        self.assertFalse(self.held(20, NOW + 2700, "proofs/mo-2.lean"))
        self.assertFalse(ready(NOW + 2750))                        # (the ordinary back-off again)
        self.assertTrue(self.held(20, NOW + 10**6, "proofs/mo-3.lean"))
        # the ended ones go at the next sweep: a version without the limit finds none of them (a revert)
        (self.d / f"done/landhold.11.{HEAD}").touch()              # (but one the land audit holds stays)
        self.sweep(NOW + 2690)
        self.assertTrue((self.d / "writer-turns/10.1").exists())
        self.sweep(NOW + 2700)
        self.assertEqual(sorted(os.listdir(self.d / "writer-turns")), ["11.1", "12.1"])

    def test_a_land_audit_mark_of_another_head_holds_nothing(self):
        self.turn(10)
        (self.d / f"done/landhold.10.{'b' * 40}").touch()
        self.assertTrue(self.held(20))
        self.assertFalse(self.held(20, NOW + 2700))

    def test_ended_turns_do_not_list_done(self):
        for pr in range(10, 15):
            self.turn(pr)
        with unittest.mock.patch.object(mt.glob, "glob", side_effect=AssertionError("done/ listed")):
            self.assertTrue(self.held(20))
            self.assertFalse(self.held(20, NOW + 2700))

    def after_a_hand_over(self):
        """The rows are in the queue only: (their names, the queue's text)."""
        rows = {}
        for pr, head in ((10, "a" * 12), (11, "b" * 12), (12, "a" * 12 + "-r2")):
            key = f"b{pr}-{head}"
            rows[f"{key}.3"] = f"{key}\t{HEAD}\t3\tlink\twhen\tsuccess\tbatch #{pr}\tbatch\n"
            (self.d / f"writer-turns/{key}.3").write_text(f"{pr}\tproofs/mo-{pr}.lean\n")
            os.utime(self.d / f"writer-turns/{key}.3", (NOW, NOW))
            (self.d / f"done/since.turn.{NOW - 60}.{key}.3").touch()
        for pr in (10, 11):   # (12 is not held, and the mark of 11 is for another head)
            (self.d / f"done/landhold.{pr}.{HEAD}").touch()
        (self.d / "queue.tsv").write_text("".join(rows.values()))
        self.row(99)
        return list(rows)

    def test_land_audit_hold_after_a_hand_over(self):
        """The rows are still in the queue: a batch row's name has its head. done/ is listed once in a runner's life."""
        keys, held = self.after_a_hand_over(), lambda now: [n for _, n, _ in mt.holding_turns(self.d / "writer-turns", now)]
        self.assertEqual(held(NOW + 2700), [10, 11, 12])           # (before the first sweep: every place is kept)
        with unittest.mock.patch.object(mt.os, "listdir", side_effect=os.listdir) as listed, \
                unittest.mock.patch.object(mt.glob, "glob", side_effect=AssertionError("done/ listed")):
            for minute in range(5):
                mt.recover(self.d, NOW + 2700 + 60 * minute, set())
                self.assertEqual(held(NOW + 2700 + 60 * minute), [10])
            self.assertEqual([str(call.args[0]) for call in listed.mock_calls if str(call.args[0]).endswith("done")], [str(self.d / "done")])
        self.assertEqual(os.listdir(self.d / "writer-turns"), keys[:1])
        self.assertNotIn(HEAD, (self.d / "review-rows/.since/.landhold").read_text())
        (self.d / f"done/landhold.10.{HEAD}").unlink()             # (its hold is settled)
        self.assertEqual(held(NOW + 3000), [])

    def test_a_row_in_a_slot_keeps_its_turn_until_its_mark_is_there(self):
        """The review saves its turn, then its slot marks the land audit's hold: a sweep between the two takes nothing."""
        self.control("merger-keep-turn", "on 45\n")
        self.turn(10)
        self.sweep(NOW + 1)
        mt.recover(self.d, NOW + 2760, {"10.1"})
        (self.d / f"done/landhold.10.{HEAD}").touch()
        mt.recover(self.d, NOW + 2820, set())
        self.assertTrue(self.held(20, NOW + 2830))
        (self.d / f"done/landhold.10.{HEAD}").unlink()             # (settled, and in no slot: it goes)
        mt.recover(self.d, NOW + 2880, set())
        self.assertFalse((self.d / "writer-turns/10.1").exists())

    def test_no_new_time_for_a_queued_row(self):
        """Its turn ended while the row waited in the queue: saved again, it counts from the same first time."""
        keys = self.after_a_hand_over()
        mt.recover(self.d, NOW + 2700, set())
        mt.recover(self.d, NOW + 2760, set())
        self.assertFalse((self.d / "writer-turns" / keys[2]).exists())
        out = self.d / "out"                                       # (the next hand-over carries the time without the turn)
        out.mkdir()
        (out / "queue.tsv").write_text((self.d / "queue.tsv").read_text())
        (out / "done.list").write_text("")
        mt.checkpoint(self.d / "review-rows", out)
        self.assertIn(f"since.turn.{NOW - 60}.{keys[2]}\n", (out / "done.list").read_text())
        self.assertNotIn(keys[2], (out / "writer-turns.tsv").read_text())
        row = next(x for x in (self.d / "queue.tsv").read_text().splitlines() if x.startswith(keys[2][:-2] + "\t"))
        (self.d / "queue.tsv").write_text("")                      # (its review starts, then fails)
        (self.d / "review-rows" / keys[2]).write_text(row + "\n")
        mt.recover(self.d, NOW + 2820, set())
        (self.d / "writer-turns" / keys[2]).write_text("12\tproofs/mo-12.lean\n")
        self.assertFalse(self.held(20, NOW + 2830, "proofs/mo-12.lean"))
        mt.recover(self.d, NOW + 2880, set())
        self.assertFalse((self.d / "writer-turns" / keys[2]).exists())
        self.assertTrue((self.d / "review-rows" / keys[2]).exists())

    def test_ended_turns_go_while_it_is_on(self):
        for pr in range(10, 40):
            self.turn(pr, f"proofs/mo-{pr}.lean")
        (self.d / f"done/landhold.11.{HEAD}").touch()              # (held by the land audit: it stays)
        self.sweep(NOW + 1)
        self.sweep(NOW + 2699)
        self.assertEqual(len(os.listdir(self.d / "writer-turns")), 30)
        rows = {x: (self.d / "review-rows" / x).read_text() for x in os.listdir(self.d / "review-rows") if x[0] != "."}
        self.turn(10, at=NOW + 2650)
        self.sweep(NOW + 2700)
        self.assertEqual(os.listdir(self.d / "writer-turns"), ["11.1"])
        # only the turn goes: every row is there once, and one that fails again gets no new time
        self.assertEqual({x: (self.d / "review-rows" / x).read_text() for x in rows}, rows)
        for minutes in (46, 80, 200):
            self.turn(10, at=NOW + 60 * minutes)
            self.assertFalse(self.held(20, NOW + 60 * minutes))
            self.sweep(NOW + 60 * minutes)
            self.assertEqual(os.listdir(self.d / "writer-turns"), ["11.1"])
        # decided, then a new review of the same row: a new life
        self.settle(10)
        self.sweep(NOW + 12060)
        self.turn(10, at=NOW + 12070)
        self.assertTrue(self.held(20, NOW + 12080))

    def test_a_row_that_waits_outside_a_slot_keeps_its_turn(self):
        self.turn(20)
        self.sweep(NOW)
        self.runs(1, 10)
        self.assertTrue(self.back(20, NOW + 2600))
        for now in range(NOW + 2660, NOW + 3500, 60):              # (not sent to a slot each minute, to step back again)
            self.assertNotIn(20, self.sweep(now))
        self.assertTrue((self.d / "writer-turns/20.1").exists())
        self.assertFalse(self.held(30, NOW + 2700))
        self.ends(10)
        self.assertIn(20, self.sweep(NOW + 3501))
        self.sweep(NOW + 3561)
        self.assertFalse((self.d / "writer-turns/20.1").exists())

    def test_two_sweeps_at_once(self):
        self.turn(10)
        self.sweep(NOW)
        with (self.d / "review-rows/.since/.sweep").open("a") as other:
            fcntl.flock(other, fcntl.LOCK_EX)
            self.sweep(NOW + 2700)                                 # (it leaves the turns to the other one)
            self.assertTrue((self.d / "writer-turns/10.1").exists())
            self.assertFalse(self.held(20, NOW + 2700))
        for pr in range(100, 300):
            self.turn(pr, f"proofs/mo-{pr}.lean", at=NOW - 2800)
        run = [subprocess.Popen([sys.executable, "-I", ROOT / "tools/merger_turn.py", "recover", self.d, str(NOW + 2700)],
                                stderr=subprocess.PIPE) for _ in range(4)]
        self.assertEqual([(p.communicate()[1], p.returncode) for p in run], [(b"", 0)] * 4)
        self.assertEqual(os.listdir(self.d / "writer-turns"), [])
        self.assertEqual(len([x for x in os.listdir(self.d / "review-rows") if x[0] != "."]), 201)

    def test_the_decision_store_keeps_its_turns(self):
        self.turn(10)
        (self.d / "writer-pending.tsv").write_text("")
        with unittest.mock.patch.dict(os.environ, OMA_DEDICATED_WRITER_STORE="1"):
            self.sweep(NOW)
            self.sweep(NOW + 2700)
        self.assertTrue((self.d / "writer-turns/10.1").exists())
        self.assertFalse(self.held(20, NOW + 2700))

    def test_land_audit_hold_has_no_limit(self):
        self.turn(10)
        (self.d / f"done/landhold.10.{HEAD}").touch()
        self.assertTrue(self.held(20, NOW))
        self.assertTrue(self.held(20, NOW + 9000))

    def test_the_younger_waits_without_a_slot_then_goes(self):
        self.turn(10)
        (self.d / "review-rows/.fails").mkdir()
        self.assertTrue(self.back(20))
        self.sweep(NOW)
        self.assertNotIn(20, self.sweep(NOW + 1000))
        self.assertNotIn(20, self.sweep(NOW + 2690))
        self.assertIn(20, self.sweep(NOW + 2701))
        self.assertFalse(self.back(20, NOW + 2702))
        self.assertFalse(self.held(20, NOW + 2702))

    def test_the_younger_goes_as_soon_as_the_older_is_decided(self):
        self.turn(10)
        self.back(20)
        self.settle(10)
        self.assertEqual(self.sweep(NOW + 30), [20])

    def test_retries_of_the_older(self):
        """Every 2 minutes while it holds its file; then the ordinary back-off."""
        self.turn(10)
        (self.d / "review-rows/.fails").mkdir()
        (self.d / "review-rows/.fails/10.1").write_text(f"9 {NOW + 2600}\n")
        item = self.d / "review-rows/10.1"
        os.utime(item, (NOW + 2500,) * 2)
        self.assertEqual(self.sweep(NOW + 2650), [10])
        os.utime(item, (NOW + 2600,) * 2)
        self.assertEqual(self.sweep(NOW + 2900), [])
        self.assertEqual(self.sweep(NOW + 2600 + 3700), [10])

    def test_a_younger_that_fails_keeps_its_own_place(self):
        self.runs(1, 10)
        self.assertTrue(self.back(20))
        self.ends(10)
        self.settle(10)
        self.assertEqual(self.sweep(NOW + 5), [20])
        self.assertFalse(self.back(20, NOW + 6))
        (self.d / "done/20.1").touch()
        self.sweep(NOW + 1000)
        self.assertTrue(self.held(30, NOW + 2600))
        self.assertFalse(self.held(30, NOW + 2800))

    def test_times_go_with_their_rows(self):
        self.turn(10)
        self.held(20)
        self.settle(10)
        self.sweep(NOW)
        self.assertEqual([x for x in os.listdir(self.d / "review-rows/.since") if x[0] != "."], [])


class OlderOpen(Merger):
    def setUp(self):
        super().setUp()
        self.control("merger-oldest-first", "on 15 30\n")

    def test_every_kind_of_file(self):
        self.published((10, "mo-1", "Ann", "proof", "checking"), (11, "mo-2", "Ann", "statement", "checking"),
                       (12, "mo-3.R1", "Ann", "reduction", "checking"), (13, "mo-3.R1.H2", "Ann", "step", "checking"),
                       (14, "MO-4", "Ann", "disproof", "checking"))
        for n, path in enumerate(("proofs/mo-1.lean", "statements/mo-2.lean", "reductions/mo-3.R1.lean",
                                  "proofs/mo-3.R1.H2.lean", "proofs/mo-4.lean")):
            self.assertTrue(self.back(100 + n, path=path), path)
        for n, path in enumerate(("statements/mo-1.lean", "proofs/mo-2.lean", "proofs/mo-3.R1.lean", "proofs/mo-9.lean")):
            self.assertFalse(self.back(200 + n, path=path), path)

    def test_who_is_not_waited_for(self):
        self.published((10, "mo-1", "ME", "proof", "checking"), (30, "mo-1", "ann", "proof", "checking"),
                       (11, "mo-1", "ann", "proof", "rejected"), (12, "mo-1", "ann", "proof", "checking"))
        (self.d / "verdicts.log").write_text(f"{NOW} 12\n{NOW} 1")
        self.assertFalse(self.back(20))
        self.assertFalse((self.d / "writer-turns/20.1").exists())
        self.assertFalse(self.back(40, author=""))
        self.assertTrue(self.back(40))

    def test_off_unless_on(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        for text in ("off 15 30\n", "", "yes\n"):
            self.control("merger-oldest-first", text)
            self.assertFalse(self.back(20))
        (self.d / "base/.github/merger-oldest-first").unlink()
        self.assertFalse(self.back(20))

    def test_switched_off_while_one_waits(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        self.assertTrue(self.back(20))
        self.assertEqual(self.sweep(NOW + 60), [])
        self.control("merger-oldest-first", "off\n")
        self.assertEqual(self.sweep(NOW + 70), [20])

    def test_no_list_nobody_waits(self):
        self.assertFalse(self.back(20))
        for text in ("", "[{", "{}", "[1]", '[{"pr": "x", "id": "mo-1", "by": "a"}]'):
            (self.d / "pending-publish.y/open_states.json").write_text(text)
            self.assertFalse(self.back(20), text)
        self.published((10, "mo-1", "ann", "proof", "checking"), at=NOW - 2701)
        self.assertFalse(self.back(20))

    def test_the_limits(self):
        for state, limit in (("checking", 900), ("verdict", 900), (None, 1800)):
            self.settle(20)
            self.sweep(NOW)
            self.published((10, "mo-1", "ann", "proof", state))
            self.assertTrue(self.back(20))
            self.published((10, "mo-1", "ann", "proof", state), at=NOW + limit - 60)
            self.assertEqual(self.sweep(NOW + limit - 1), [])
            self.assertEqual(self.sweep(NOW + limit + 1), [20])
            self.assertFalse(self.back(20, NOW + limit + 2))
            # once in the row's life: its review fails, and it does not wait for that one again
            (self.d / "done/20.1").touch()
            self.sweep(NOW + limit + 2000)
            self.published((10, "mo-1", "ann", "proof", state), at=NOW + limit + 2000)
            self.assertFalse(self.back(20, NOW + limit + 2001))

    def test_a_list_being_written_does_not_end_the_wait(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        self.assertTrue(self.back(20))
        (self.d / "pending-publish.y/open_states.json").write_text("")
        self.assertEqual(self.sweep(NOW + 60), [])
        self.assertEqual(self.sweep(NOW + 901), [20])

    def test_goes_when_the_older_is_decided(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        self.assertTrue(self.back(20))
        self.assertTrue(self.held(30))         # (and nobody younger passes it meanwhile)
        self.assertFalse(self.held(10))        # (the older one is not held by it)
        (self.d / "verdicts.log").write_text(f"{NOW} 10\n")
        self.assertEqual(self.sweep(NOW + 60), [20])

    def test_the_older_goes_first_when_its_review_comes(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        self.assertTrue(self.back(20))
        self.runs(1, 10)
        self.assertFalse(self.back(10, author="ann", ticket=1))
        self.assertEqual(self.sweep(NOW + 60), [])
        self.ends(10)
        self.settle(10)
        self.published()
        self.assertEqual(self.sweep(NOW + 90), [20])

    def test_same_file_switch_stops_it_too(self):
        self.published((10, "mo-1", "ann", "proof", "checking"))
        self.assertTrue(self.back(20))
        self.control("merger-same-file", "off\n")
        self.assertEqual(self.sweep(NOW + 60), [20])

    def test_no_deadlock(self):
        """Any mix of files, authors and states, the older ones never decided: every row goes on within the limits."""
        rng = random.Random(1)
        for _ in range(20):
            self.setUp()
            rows = [(pr, f"mo-{rng.randrange(3)}", rng.choice("abc"), "proof", rng.choice(["checking", "verdict", None]))
                    for pr in range(1, 13)]
            waiting, now = {pr: (f"proofs/{pid}.lean", by) for pr, pid, by, *_ in rows if rng.random() < .7}, NOW
            order = list(waiting)
            rng.shuffle(order)
            self.published(*rows)
            out = {pr for pr in order if not self.back(pr, now, *waiting[pr])}
            self.assertTrue({min((p for p in waiting if waiting[p][0] == path), default=0) for path, _ in waiting.values()
                             if not any(r[0] < min(p for p in waiting if waiting[p][0] == path) and
                                        f"proofs/{r[1]}.lean" == path for r in rows)} <= out)
            while len(out) < len(waiting):
                now += 60
                self.published(*rows, at=now)
                self.assertLess(now, NOW + 2 * 2700 + 120, sorted(set(waiting) - out))
                for pr in self.sweep(now):
                    if pr not in out and not self.back(pr, now, *waiting[pr]):
                        out.add(pr)
                for pr in list(out):
                    self.settle(pr)


VERDICT = (ROOT / "tools/verdict_one.sh").read_text()


def cut(start, end):
    begin = VERDICT.index(start)
    return VERDICT[begin:VERDICT.index(end, begin) + len(end)]


TRAP = cut("trap 'VERDICT_RC=$?", "\n")
KEEP = cut("keep_turn_on() {", "\n}\n") + cut("intake_keep_turn() {", "\n}\n")


class FailedExit(Merger):
    def exits(self, end="exit 1", pr_json='{"state": "open"}', verdict=None, **env):
        work = self.d / "work_1"
        (work / "artifact").mkdir(parents=True, exist_ok=True)
        (work / "pr.json").write_text(pr_json)
        if verdict is not None:
            (work / "artifact/verdict.json").write_text(json.dumps(verdict))
        turn = self.d / "writer-turns/20.1"
        env = {"PATH": os.environ["PATH"], "GITHUB_WORKSPACE": str(self.d), "OMA_WRITER_TURN": str(turn), "PR": "20",
               "T0": str(int(time.time())), **env}
        script = f"set -euo pipefail\nTL=''\ntick() {{ :; }}\ngm_ticks_merge() {{ :; }}\n{TRAP}{KEEP}{end}\n"
        subprocess.run(["bash", "-c", script], cwd=work, env=env, capture_output=True, timeout=20)
        text = turn.read_text() if turn.exists() else None
        turn.unlink(missing_ok=True)
        return text

    def test_every_failed_exit_keeps_the_turn(self):
        known = {"FPATH": F, "VERDICT": "accepted"}
        for end in ("exit 1", "exit 75", "false", "exit 3"):
            self.assertEqual(self.exits(end, **known), f"20\t{F}\n", end)
        self.assertIsNone(self.exits("exit 0", **known))
        self.assertEqual(self.exits("exit 0", **known, T0="1000"), f"20\t{F}\n")    # (the worker's time limit)
        self.assertIsNone(self.exits(FPATH=F, VERDICT="rejected"))
        self.assertIsNone(self.exits(**known, TURN_KEPT="1"))
        self.assertIsNone(self.exits(**known, OMA_LATE_CREDIT_ONLY="1"))

    def test_before_the_file_is_known(self):
        accepted = {"verdict": "accepted", "problem": "mo-1", "kind": "open"}
        self.assertEqual(self.exits(verdict=accepted, VERDICT_MODE="batch"), f"20\t{F}\n")
        self.assertEqual(self.exits(verdict={**accepted, "kind": "statement"}, VERDICT_MODE="batch"), "20\tstatements/mo-1.lean\n")
        self.assertEqual(self.exits(verdict={**accepted, "problem": "x.R12"}, VERDICT_MODE="batch"), "20\treductions/x.R12.lean\n")
        self.assertEqual(self.exits(verdict={**accepted, "problem": "x.R12.H1"}, VERDICT_MODE="batch"), "20\tproofs/x.R12.H1.lean\n")
        self.assertIsNone(self.exits(verdict=accepted))
        for other in ({**accepted, "verdict": "rejected"}, {**accepted, "problem": None}, {**accepted, "problem": "../x"}, []):
            self.assertIsNone(self.exits(verdict=other, VERDICT_MODE="batch"), other)

    def test_a_closed_pull_request_holds_nothing(self):
        (self.d / "writer-turns/20.1").write_text(f"20\t{F}\n")
        self.assertIsNone(self.exits(pr_json='{"state": "closed"}', FPATH=F, VERDICT="accepted"))
        self.assertEqual(self.exits(pr_json="", FPATH=F, VERDICT="accepted"), f"20\t{F}\n")

    def test_switched_off_as_before(self):
        self.control("merger-keep-turn", "off\n")
        self.assertIsNone(self.exits(FPATH=F, VERDICT="accepted"))
        self.assertEqual(self.exits(FPATH=F, VERDICT="accepted", INTAKE="1"), f"20\t{F}\n")

    def test_the_older_fails_and_the_younger_waits(self):
        """Issue 342611: the older one's review ends on a refused read; the younger, right behind it, does not merge."""
        self.row(20)
        text = self.exits(FPATH=F, VERDICT="accepted")
        (self.d / "writer-turns/20.1").write_text(text)
        done = lambda pr: subprocess.run([sys.executable, "-I", ROOT / "tools/merger_turn.py", "writer",
                                          self.d / "writer-turns", str(pr), F]).returncode
        self.assertEqual((done(30), done(20), done(10)), (1, 0, 0))


class WholeReview(unittest.TestCase):
    """The review script itself (the fixture of tests/test_one_file_batch.py), with a local repository and no network."""

    def setUp(self):
        spec = importlib.util.spec_from_file_location("one_file_batch", ROOT / "tests/test_one_file_batch.py")
        fixture = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fixture)
        self.case = fixture.OneFileBatchTest()
        self.case.setUp()
        self.addCleanup(self.case.doCleanups)

    def review(self, path="proofs/mo-9.lean", switches=(), listed=(), **more):
        """(its turn afterwards, did it reach the merge, what it said)"""
        root = self.case.root / str(self.case.n + 1)
        for name, text in switches:
            (root / "base/.github").mkdir(parents=True, exist_ok=True)
            (root / "base/.github" / name).write_text(text)
        make = Path.mkdir

        def mkdir(self_, mode=0o777, parents=False, exist_ok=False):   # (the fixture makes these folders itself)
            return make(self_, mode, parents, True)
        Path.mkdir = mkdir
        try:
            (root / "pending-publish.a").mkdir(parents=True)
            (root / "pending-publish.a/open_states.json").write_text(json.dumps(list(listed)))
            (root / "review-rows").mkdir()
            (root / "review-rows/7.1").write_text(f"7\t{HEAD}\t1\tlink\twhen\tsuccess\tcheck-proof #7\n")
            (root / "o").mkdir()
            self.case.run_verdict("mo-9", files={path: "proof\n"}, main={"tools/merger_turn.py": (ROOT / "tools/merger_turn.py").read_text()}, env={
                "OMA_WRITER_TURN": str(root / "writer-turns/7.1"), "OMA_ORDER_ROW": str(root / "review-rows/7.1"),
                "OMA_ORDER_TICKET": str(root / "o/000000000005.lock"), "OMA_ORDER_MODE": "use"}, **more)
        finally:
            Path.mkdir = make
        turn = root / "writer-turns/7.1"
        return turn.read_text() if turn.exists() else None, self.case.calls.exists()

    def test_push_not_confirmed(self):
        turn = "7\tproofs/mo-9.lean\n"
        gm = (3, "durable group publication not confirmed")
        self.assertEqual(self.review(gm=gm), (turn, True))
        self.assertEqual(self.review(gm=gm, switches=[("merger-keep-turn", "off\n")]), (None, True))
        self.assertEqual(self.review(), (None, True))   # (merged: the same as before)

    def test_an_older_open_one_without_a_check(self):
        for path, kind in (("proofs/mo-9.lean", "proof"), ("statements/new-1.lean", "statement"), ("reductions/mo-9.R1.lean", "reduction")):
            older = {"pr": 3, "id": path.split("/")[1][:-5], "by": "zoe", "since": "", "kind": kind}
            on = [("merger-oldest-first", "on 15 30\n")]
            self.assertEqual(self.review(path, on, [older]), (f"7\t{path}\n", False), path)
            self.assertIn(f"same file: an older review of {path} goes first", self.case.out)
            asked = self.case.gh.count("\n")
            self.assertEqual(self.review(path, on, [{**older, "by": "Alice"}]), (None, True), path)
            self.assertLessEqual(asked, self.case.gh.count("\n"), self.case.gh)   # (no GitHub call of its own)
            self.assertEqual(self.review(path, (), [older]), (None, True), path)


class Switches(unittest.TestCase):
    def test_shipped_values(self):
        self.assertEqual((ROOT / ".github/merger-keep-turn").read_text().split()[0], "on")
        self.assertEqual((ROOT / ".github/merger-oldest-first").read_text().split(), ["off", "15", "30"])


if __name__ == "__main__":
    unittest.main()
