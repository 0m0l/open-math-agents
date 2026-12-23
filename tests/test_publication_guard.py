import json
from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from verify_writer_head import alternate_refs
from publication_guard import (eligible_chain, eligible_group, github_state, hold_list, planning_subset,
                               read_candidates, validate_before_push)


@dataclass(frozen=True)
class Revision:
    pr: int
    head: str


class PublicationGuardTest(unittest.TestCase):
    repo = 'owner/repository'
    main = 'a' * 40

    def setUp(self):
        self.members = [Revision(number, f'{number:040x}') for number in range(1, 33)]

    def response(self, batch, changes=None, main=None):
        rows = {
            f'p{member.pr}': dict(number=member.pr, state='OPEN', isDraft=False,
                                 baseRefName='main', headRefOid=member.head)
            for member in batch
        }
        if changes is not None:
            rows['p1'].update(changes)
        return dict(data=dict(repository=dict(nameWithOwner=self.repo,
                         ref=dict(name='main', target=dict(oid=main or self.main)), **rows)))

    def test_missing_pull_ref_requires_current_source_and_test_merge_parent(self):
        head, merge = "b" * 40, "c" * 40
        ref = "refs/pull/1/head"
        pr = dict(number=1, state="OPEN", isDraft=False, baseRefName="main", headRefOid=head,
                  headRefName="submission", headRepository=dict(nameWithOwner="solver/fork"),
                  headRef=dict(name="submission", repository=dict(nameWithOwner="solver/fork"), target=dict(oid=head)))
        obj = dict(oid=merge, parents=dict(totalCount=2, nodes=[dict(oid=self.main), dict(oid=head)]))
        for change, obj_change, valid in [
            ({}, {}, True), ({"isDraft": True}, {}, False), ({"state": "CLOSED"}, {}, False),
            ({"headRef": None}, {}, False), ({"headRefName": "other"}, {}, False),
            ({"headRepository": {"nameWithOwner": "different/fork"}}, {}, False),
            ({"baseRefName": "other"}, {}, False), ({"headRefOid": "d"*40}, {}, False),
            ({"headRef": dict(pr["headRef"], target=dict(oid="d"*40))}, {}, False),
            ({}, {"oid": self.main}, False),
            ({}, {"parents": dict(totalCount=2, nodes=[dict(oid=self.main), dict(oid=self.main)])}, False),
            ({}, {"parents": dict(totalCount=3, nodes=[dict(oid=self.main), dict(oid=head)])}, False),
        ]:
            with self.subTest(change=change, obj_change=obj_change):
                repo = dict(nameWithOwner=self.repo, p1=dict(pr, **change), m1=dict(obj, **obj_change))
                reply = subprocess.CompletedProcess([], 0, stdout=json.dumps(dict(data=dict(repository=repo))))
                with patch("verify_writer_head.advertised_refs", return_value={"refs/pull/1/merge": merge}), \
                     patch("verify_writer_head.subprocess.run", return_value=reply):
                    self.assertEqual(alternate_refs("https://github.com/"+self.repo, self.repo, ["1"]),
                                     {ref: head} if valid else {})
        for live in ({}, {ref: "d"*40, "refs/pull/1/merge": merge}):
            with patch("verify_writer_head.advertised_refs", return_value=live), \
                 patch("verify_writer_head.subprocess.run") as read:
                self.assertEqual(alternate_refs("https://github.com/"+self.repo, self.repo, ["1"]), {})
                read.assert_not_called()

    def test_all_members_must_still_match(self):
        self.assertTrue(eligible_group(self.repo, self.main, self.members, self.response, set()))
        for change in ({'state': 'CLOSED'}, {'state': 'MERGED'}, {'isDraft': True},
                       {'baseRefName': 'other'}, {'headRefOid': 'b' * 40}, {'number': 33}):
            with self.subTest(change=change):
                self.assertFalse(eligible_group(self.repo, self.main, self.members,
                                 lambda members: self.response(members, changes=change), set()))
        self.assertFalse(eligible_group(self.repo, self.main, self.members, self.response, {1}))
        self.assertFalse(eligible_group(self.repo, self.main, self.members,
                         lambda members: self.response(members, main='c' * 40), set()))
        self.assertFalse(eligible_group(self.repo, self.main, self.members,
                         lambda members: {**self.response(members), 'errors': [{'type': 'NOT_FOUND'}]}, set()))

    def test_prefers_deferring_to_a_second_snapshot(self):
        extra = Revision(33, 'c' * 40)
        self.assertFalse(eligible_group(self.repo, self.main, [*self.members, extra], self.response, set()))

    def test_chain_requires_the_same_main_in_both_reads(self):
        rows = [Revision(n, f'{n:040x}') for n in range(1, 65)]
        self.assertTrue(eligible_chain(self.repo, self.main, rows, self.response, set()))

        def moved(batch):
            return self.response(batch, main=self.main if batch[0].pr == 1 else 'b' * 40)

        self.assertIsNone(planning_subset(self.repo, self.main, rows, moved, set()))
        self.assertIsNone(planning_subset(self.repo, self.main, rows + [Revision(65, 'c' * 40)],
                                          lambda batch: self.fail("over-limit read"), set()))

    def test_partial_group_can_inform_a_rebuild_but_cannot_publish(self):
        rows = [*self.members, Revision(33, 'c' * 40), Revision(34, 'd' * 40)]
        reads = []

        def missing(batch):
            reads.append(len(batch))
            response = self.response(batch)
            if batch[0].pr == 1:
                response['data']['repository']['p1'] = None
                response['errors'] = [{'type': 'NOT_FOUND', 'path': ['repository', 'p1']}]
            else:
                response['data']['repository']['p34']['isDraft'] = True
            return response

        subset = planning_subset(self.repo, self.main, rows, missing, {2})
        self.assertEqual(reads, [32, 2])
        self.assertEqual(subset, rows[2:-1])
        deferred = []
        self.assertFalse(eligible_chain(self.repo, self.main, rows, missing, set(), deferred))
        self.assertEqual(deferred, [rows[0], rows[-1]])
        self.assertTrue(eligible_chain(self.repo, self.main, subset, self.response, {2}))
        self.assertFalse(eligible_chain(self.repo, self.main, subset,
                         lambda batch: self.response(batch, main='f' * 40), {2}))

    def test_other_graphql_errors_or_moved_main_defer_the_plan(self):
        for error in ({'type': 'RATE_LIMITED', 'path': ['repository', 'p1']},
                      {'type': 'NOT_FOUND', 'path': ['repository', 'ref']},
                      {'type': 'NOT_FOUND', 'path': ['repository', 'p1']}):
            with self.subTest(error=error):
                response = dict(self.response(self.members), errors=[error])
                self.assertIsNone(planning_subset(self.repo, self.main, self.members, lambda batch: response, set()))
        self.assertIsNone(planning_subset(self.repo, self.main, self.members,
                          lambda batch: self.response(batch, main='f' * 40), set()))

    def test_github_read_and_repository_identity(self):
        response = self.response(self.members)
        reply = subprocess.CompletedProcess([], 0, stdout=json.dumps(response))
        with patch('publication_guard.subprocess.run', return_value=reply) as read:
            self.assertEqual(github_state(self.repo, self.members), response)
            read.assert_called_once()
            kwargs = read.call_args.kwargs
            self.assertEqual(kwargs['timeout'], 8)
            self.assertEqual(json.loads(kwargs['input'])['variables'], dict(owner='owner', name='repository'))
            reply.returncode = 1  # valid-looking JSON from a failed read
            with self.assertRaises(subprocess.CalledProcessError):
                github_state(self.repo, self.members)

        for change in (dict(nameWithOwner='owner/other'), dict(ref=dict(name='other', target=dict(oid=self.main)))):
            response = self.response(self.members)
            response['data']['repository'].update(change)
            self.assertFalse(eligible_group(self.repo, self.main, self.members, lambda batch: response, set()))

    def test_handoff_requires_complete_results_and_a_live_matching_owner(self):
        with tempfile.TemporaryDirectory() as temp, patch('publication_guard.os.kill') as check:
            spool = Path(temp)
            results = spool / 'results'
            requests = ['100.1.41.handoff', '101.2.42.handoff']
            first = f'{requests[0]}\tOK\t{self.main}\n'
            second = f'{requests[1]}\tRULE\t-\n'

            def write_request(index, pr, pid):
                head = self.members[index].head
                (spool / requests[index]).write_text(f'{pr}\t{head}\tproofs/p{pr}.lean\tnew\t{pid}\ttitle\tsrc\n')

            write_request(0, 1, 41)
            write_request(1, 2, 42)
            results.write_text(first + second)
            members = read_candidates(spool, results, requests)
            self.assertEqual([(m.pr, m.head) for m in members], [(m.pr, m.head) for m in self.members[:2]])
            check.assert_any_call(41, 0)
            check.assert_any_call(42, 0)
            check.side_effect = [None, ProcessLookupError]
            with self.assertRaises(ProcessLookupError):
                read_candidates(spool, results, requests)
            check.side_effect = None
            for bad in (first, second + first, first + second.replace('RULE', 'DEFER')):
                results.write_text(bad)
                with self.assertRaises(ValueError):
                    read_candidates(spool, results, requests)
            results.write_text(first + second)
            for pr, pid in ((3, 42), (2, 43)):
                write_request(1, pr, pid)
                with self.assertRaises(ValueError):
                    read_candidates(spool, results, requests)

    def test_hold_loaded_from_first_parent_and_budget_blocks_remote_read(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            def git(*args):
                return subprocess.check_output(['git', '-C', temp, *args], text=True).strip()

            git('init', '-q')
            path = root / 'tools/merger_hold.txt'
            path.parent.mkdir()
            path.write_text('# a note\n4 # in review\n')
            git('add', '.')
            git('-c', 'user.name=Test', '-c', 'user.email=test@example.test', 'commit', '-qm', 'hold 4')
            main = git('rev-parse', 'HEAD')
            path.write_text('3\n')
            git('-c', 'user.name=Test', '-c', 'user.email=test@example.test', 'commit', '-qam', 'hold 3')
            self.assertEqual(hold_list(temp, main), {4})

            with patch('publication_guard.github_state', side_effect=subprocess.TimeoutExpired('gh', 8)) as read:
                self.assertFalse(validate_before_push(temp, self.repo, main, [self.members[3]], temp))
                read.assert_not_called()
                self.assertFalse(validate_before_push(temp, self.repo, main, [self.members[0]], temp))
                read.assert_called_once()
                (root / 'budget_low').touch()
                read.reset_mock()
                self.assertFalse(validate_before_push(temp, self.repo, main, [self.members[0]], temp))
                read.assert_not_called()


if __name__ == '__main__':
    unittest.main()
