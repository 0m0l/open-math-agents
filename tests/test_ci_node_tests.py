"""The node tests the live-prep review (a4ebb677, P2) found CI skipping run in .github/workflows/test.yml: the desk's
taken route (tests/desk-taken-route.test.mjs) and the path reservations (tests/pathreserve.test.mjs). Each must be
named in a `node ... --test` run line of the workflow, and exist.
Run: python3 -I tests/test_ci_node_tests.py
"""
import os
import sys

import yaml

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MUST = ("tests/desk-taken-route.test.mjs", "tests/pathreserve.test.mjs", "tests/verdict-kill.test.mjs", "tests/acceptroute.test.mjs")


def main():
    w = yaml.safe_load(open(os.path.join(ROOT, ".github", "workflows", "test.yml")))
    runs = [s.get("run", "") for j in w["jobs"].values() for s in j.get("steps") or []]
    node = [r for r in runs if "node " in r and "--test" in r]
    for t in MUST:
        assert os.path.isfile(os.path.join(ROOT, t)), f"{t} does not exist"
        assert any(t in r.split() or f" {t}" in r for r in node), f"{t} is not run by test.yml"
    print("ci node tests: all checks passed")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print("FAIL:", e)
        sys.exit(1)
