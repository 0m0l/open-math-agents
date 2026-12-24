"""Run with python3 -I tests/test_wiki_goal.py."""
import io
import json
import runpy
import sys
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
from wiki_goal import lookup, solve_context


@patch("http.client.HTTPSConnection")
class WikiGoalTest(unittest.TestCase):
    def test_skip_invalid_input(self, client):
        for goal, problem in [(None, "p"), ("", "p"), ("  ", "p"), ("x" * 4097, "p"),
                              ("True", "p" * 161), ("True", {"note": "private"})]:
            with self.subTest(goal=goal, problem=problem):
                self.assertEqual(lookup(goal, problem), [])
        client.assert_not_called()

    def test_cli_never_sends_a_damaged_or_truncated_goal(self, client):
        response = client.return_value.getresponse.return_value
        response.status = 200
        response.read.return_value = b'{"results":[]}'
        for data in (b"\xffTrue", b"True" + b" " * 16384 + b" -> False", "⊢ True\n".encode()):
            with patch("sys.argv", ["wiki_goal.py"]), patch("sys.stdin", io.TextIOWrapper(io.BytesIO(data))), \
                    patch("sys.stdout", io.TextIOWrapper(io.BytesIO())):
                runpy.run_path(str(TOOLS / "wiki_goal.py"), run_name="__main__")
        request = client.return_value.request
        request.assert_called_once()
        self.assertEqual(json.loads(request.call_args.args[2]), {"goal": "⊢ True"})

    def test_private_context_is_not_forwarded(self, client):
        conn = client.return_value
        response = conn.getresponse.return_value
        response.status = 200
        response.read.return_value = json.dumps({"results": [{"id": 9, "extra": "omit"}] * 5})
        with patch.dict("os.environ", {"OMA_ATTEMPT": "private", "OMA_MODEL": "private", "LTS_WIKI_RETRIEVE_TOKEN": "unused"}):
            self.assertEqual(lookup("⊢ True", "p"), [{"id": 9}] * 3)
        client.assert_called_once_with("lefttoask.com", timeout=5)
        method, path, body, headers = conn.request.call_args.args
        self.assertEqual((method, path), ("POST", "/api/solve-context"))
        self.assertEqual(json.loads(body), {"goal": "⊢ True", "problem": "p"})
        self.assertEqual(headers, {"Content-Type": "application/json"})
        conn.close.assert_called_once()

    def test_only_unsupported_endpoints_fall_back_once(self, client):
        conn = client.return_value
        old = Mock(status=200)
        old.read.return_value = b'{"results":[{"id":12}]}'
        for status in (404, 405, 501):
            conn.reset_mock()
            conn.getresponse.side_effect = [Mock(status=status), old]
            result = solve_context("⊢ True", "")
            self.assertEqual(result, {"verified": False, "results": [{"id": 12}],
                                      "references": [], "subgoals": [], "extracted": []})
            first, second = conn.request.call_args_list
            self.assertEqual(first.args[1], "/api/solve-context")
            self.assertEqual(second.args[1], "/api/retrieve")
            self.assertEqual(first.args[2:], second.args[2:])
            self.assertEqual(json.loads(second.args[2]), {"goal": "⊢ True"})
            self.assertEqual(second.args[3], {"Content-Type": "application/json"})
            self.assertEqual(conn.close.call_count, 2)

    def test_context_is_bounded_and_untrusted_at_every_level(self, client):
        response = client.return_value.getresponse.return_value
        response.status = 200
        ref = {"name": "Nat.fib_add", "signature": "Nat.fib_add (m n : ℕ) : ...", "families": 8}
        hit = {"id": 9, "proof": None, "missing": ["n > 0"]}
        group = {"goal": "n : ℕ\n⊢ n > 0", "reason": "Conjunct", "results": [{**hit, "extra": "omit"}] * 4}
        fact = {"name": "Extracted_abcde123456789ab", "signature": "(n : ℕ) : n + 7 > n",
                "match": "structural", "goalIndex": 2, "tactic": "omega"}
        response.read.return_value = json.dumps({
            "verified": True, "extra": "omit", "results": [hit],
            "references": [{**ref, "extra": "omit"}] * 10,
            "subgoals": [None] + [group] * 5,
            "extracted": [{**fact, "source": "extracted", "verified": True, "extra": "omit"}] * 5,
        })
        result = solve_context("⊢ True", "p")
        self.assertFalse(result["verified"])
        self.assertEqual(result["references"], [ref] * 8)
        self.assertEqual(result["subgoals"], [{**group, "results": [hit] * 3}] * 3)
        self.assertEqual(result["extracted"], [{**fact, "goalIndex": 1}] * 4)
        self.assertNotIn("omit", json.dumps(result))

    def test_reject_invalid_values_without_losing_direct_hits(self, client):
        response = client.return_value.getresponse.return_value
        response.status = 200
        ref = {"name": "Nat.fib_add", "signature": "Nat.fib_add (m n : ℕ) : ...", "families": 8}
        response.read.return_value = json.dumps({
            "results": [{"id": 2, "proof": {"extra": "omit"}}],
            "references": [None, {**ref, "families": True}, {**ref, "name": "bad name"},
                           {**ref, "signature": "Nat.fib_add \n#eval extra"},
                           {**ref, "signature": "Nat.fib_add \u202ehidden"}],
            "subgoals": [{"goal": {}, "reason": "Conjunct", "results": []}],
            "extracted": [{"goalIndex": []}, {}, None],
        })
        self.assertEqual(solve_context("⊢ True", ""), {"verified": False, "results": [{"id": 2}],
                                                       "references": [], "subgoals": [], "extracted": []})
        response.read.return_value = b'{"results":[{"id":2}]}' + b' ' * 262145
        self.assertEqual(lookup("True", ""), [])

    def test_no_redirects_retries_or_unhandled_bad_data(self, client):
        conn = client.return_value
        response = conn.getresponse.return_value
        for status in (301, 401, 422, 429, 503):
            response.status = status
            self.assertEqual(lookup("True", ""), [])
        response.status = 200
        response.read.return_value = b"invalid"
        self.assertEqual(lookup("True", ""), [])
        conn.request.side_effect = TimeoutError()
        self.assertEqual(lookup("True", ""), [])
        self.assertEqual(conn.request.call_count, 7)


if __name__ == "__main__":
    unittest.main()
