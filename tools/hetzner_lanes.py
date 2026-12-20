#!/usr/bin/env python3
"""Check or retire GitHub's math submission workflows. Never cancels a run."""
import argparse
import json
import subprocess
import sys

REPO = "lefttosolve2/open-math-agents"
REPO_ID = 1471973920
# batch-check.yml is generated. Disable the registered workflow, leaving the
# generator intact. site-gate.yml has only workflow_call, owned by batch-pr.yml.
LANES = (
    "check-proof.yml", "batch-check.yml", "backlog.yml", "batch-pr.yml",
    "rented-lane.yml", "pr-ingest.yml", "verdict.yml", "close-rejected.yml",
    "reopen-filed-early.yml", "sweep-dead.yml", "leanfast-shadow-live.yml", "land-audit.yml",
)
ACTIVE = ("requested", "waiting", "pending", "queued", "in_progress")
WARNING = ("Restricts ALL pull request types in this repository to collaborators, including proposals, "
           "physics, write-ups and infrastructure. Arrange alternate intake before applying.")


def api(path="", method="GET", *fields):
    cmd = ["gh", "api", "--hostname", "github.com", "--method", method,
           "-H", "X-GitHub-Api-Version: 2026-03-10", f"repos/{REPO}{path}", *fields]
    result = subprocess.run(cmd, check=True, capture_output=True, timeout=60)
    if method == "PUT":
        return None
    return json.loads(result.stdout)


def repository():
    result = api()
    if result["id"] != REPO_ID or result["full_name"] != REPO:
        raise ValueError("unexpected repository")
    return result


def restrict_prs():
    print(WARNING, file=sys.stderr)
    repo = repository()
    permissions = repo.get("permissions") or {}
    if not any(permissions.get(role) is True for role in ("admin", "maintain")):
        raise ValueError("repository maintenance access required")
    if repo["pull_request_creation_policy"] == "all":
        api("", "PATCH", "-f", "pull_request_creation_policy=collaborators_only")
    if repository()["pull_request_creation_policy"] != "collaborators_only":
        raise ValueError("pull request policy not confirmed")
    print(json.dumps(dict(repository=REPO, pull_request_creation_policy="collaborators_only")))
    return 0


def workflows():
    result = api("/actions/workflows?per_page=100")
    items = result["workflows"]
    if result["total_count"] != len(items):
        raise ValueError("incomplete workflow inventory")
    by_path = {w["path"]: w for w in items}
    if by_path[".github/workflows/proposals.yml"]["state"] != "active":
        raise ValueError("restore proposal and review voting before retiring the merger")
    selected = {name: by_path[".github/workflows/" + name] for name in LANES}
    ids = {w["id"] for w in selected.values()}
    if (len(ids) != len(LANES) or any(type(i) is not int or i < 1 for i in ids)
            or any(w["state"] not in ("active", "disabled_manually", "disabled_inactivity") for w in selected.values())):
        raise ValueError("ambiguous workflow identity or state")
    return selected


def check(retire=False):
    repo = repository()
    lanes = workflows()
    if retire:
        print("After backlog drains, schedule proposals.yml every 30 minutes for votes and reviews.", file=sys.stderr)
        for name, lane in lanes.items():
            if lane["state"] != "disabled_manually":
                api(f"/actions/workflows/{name}/disable", "PUT")

    # Filter by status at the server. An old runner may sit behind thousands
    # of completed runs. total_count suffices even for a very long queue.
    busy = {}
    for name, lane in lanes.items():
        for status in ACTIVE:
            result = api(f"/actions/workflows/{lane['id']}/runs?status={status}&per_page=1")
            n = result["total_count"]
            if type(n) is not int or n < 0 or len(result["workflow_runs"]) != min(n, 1):
                raise ValueError("incomplete workflow run inventory")
            if n:
                busy.setdefault(name, {})[status] = n
    after = workflows()
    if any(w["id"] != after[name]["id"] for name, w in lanes.items()):
        raise ValueError("workflow changed during inspection")
    enabled = [name for name, w in after.items() if w["state"] != "disabled_manually"]
    drained = not (busy or enabled)
    print(json.dumps(dict(repository=REPO, enabled=enabled, busy=busy, drained=drained,
                          pull_request_creation_policy=repo.get("pull_request_creation_policy"))))
    return 0 if drained else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
        epilog="Read-only by default. Exit 0 when drained or the requested policy is confirmed, "
               "1 while workflows remain enabled or busy, 2 on error.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--retire", action="store_true", help="Disable the math workflows and inspect running jobs.")
    mode.add_argument("--restrict-prs", action="store_true", help=WARNING)
    args = parser.parse_args()
    try:
        return restrict_prs() if args.restrict_prs else check(args.retire)
    except (OSError, KeyError, ValueError, TypeError, subprocess.SubprocessError) as error:
        print(f"GitHub state unconfirmed ({error}). Recheck before proceeding.", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
