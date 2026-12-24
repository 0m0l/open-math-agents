#!/usr/bin/env python3
"""Record an answer to a computer-science file problem in content/cs/results.json (a reviewer's tool, run from an
up-to-date checkout of main, with your own gh login).

    python3 -I tools/cs_record.py --pr <number>                                   shows what would be recorded
    python3 -I tools/cs_record.py --pr <number> --reviewer <login> --signed-off   writes content/cs/results.json
      [--summary "<one line>"]      your own words instead of the program's
      [--reviewed]                  a problem without a checking program: you read the answer and it is right
      [--improves "<one line>"]     with --reviewed, when an answer is already recorded: why this one is strictly better
      [--others-read]               you looked at the valid pull requests on this problem that were filed before this one

The green cs-check of a pull request is never trusted here: its workflow file comes from the pull request's own merge
commit, so a pull request that changes it could show anything. This program repeats the whole check itself, with this
checkout's tools and records: it reads the pull request from GitHub (title, author, exactly three new plain files at its
last commit, as data), runs tools/cs_check.py on them, and records only what that accepts. Nothing of the pull request
is run. It prints the merge command, tied to the commit that was checked (--match-head-commit). It does not merge,
comment or commit anything: read README.md, then commit content/cs/results.json yourself.

Two answers to one problem: the first valid one filed is the one that counts; "filed" is when GitHub first ran
cs-check on that very commit, never a date written in the commit. A later one is recorded only if it is strictly better
than everything recorded (it then shows in its author's history with 0 points: lib/ledgercore.ts csCredits).
"""
import argparse
import datetime as dt
import json
import os
import re
import sys
import urllib.parse

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
import cs_check as cc  # noqa: E402
import physics_merge  # noqa: E402  (its GitHub reader: gh api, retries, whole Git trees with modes and sizes)

REPO = os.environ.get("REPO", "lefttosolve2/open-math-agents")
RESULTS = "content/cs/results.json"
SHA_RE = re.compile(r"[0-9a-f]{40}")


class Stop(Exception):
    pass


class Hub(physics_merge.GitHub):
    """Reads only: nothing here writes to GitHub."""

    def write(self, *a, **kw):
        raise Stop("this program never writes to GitHub")

    def blob_bytes(self, sha):
        import base64
        r = self.read(f"repos/{self.repo}/git/blobs/{sha}")
        data = base64.b64decode(r["content"])
        import hashlib
        if hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() != sha:
            raise Stop("GitHub's answer is not the file asked for")
        return data

    def pull(self, n):
        return self.read(f"repos/{self.repo}/pulls/{n}")

    def filed_at(self, head):
        """When GitHub first started cs-check on this commit, or None."""
        r = self.read(f"repos/{self.repo}/actions/workflows/cs-check.yml/runs?head_sha={head}&per_page=100")
        return min((x["created_at"] for x in r.get("workflow_runs", []) if x.get("head_sha") == head), default=None)

    def others(self, pid, n):
        """[(number, author, head)] of the other pull requests titled for this problem, open or merged."""
        q = urllib.parse.quote(f'repo:{self.repo} is:pr in:title "CS result: {pid}"')
        out, page, total = [], 1, 1
        while (page - 1) * 100 < min(total, 1000):
            r = self.read(f"search/issues?q={q}&per_page=100&page={page}")
            total, page = r["total_count"], page + 1
            for i in r["items"]:
                m = cc.TITLE_RE.fullmatch(i.get("title") or "")
                if not m or m.group(1) != pid or i["number"] == n:
                    continue
                if i["state"] == "open" or (i.get("pull_request") or {}).get("merged_at"):
                    p = self.pull(i["number"])
                    out.append((i["number"], p["user"]["login"], p["head"]["sha"]))
        return out


def read_pull(hub, n):
    """(pull request, folder, {name: bytes}) at its last commit: exactly three added plain files, or Refused."""
    p = hub.pull(n)
    head, author = p["head"]["sha"], p["user"]["login"]
    if not SHA_RE.fullmatch(head) or p["base"]["ref"] != "main":
        raise Stop("not a pull request into main")
    if p["state"] != "open" and not p.get("merged"):
        raise Stop("this pull request was closed without being merged")
    m = cc.TITLE_RE.fullmatch(p.get("title") or "")
    if not m:
        raise cc.Refused('the title must be exactly "CS result: <problem id>"')
    if p["changed_files"] != 3:
        raise cc.Refused(f"{p['changed_files']} files are changed: an answer adds exactly three, {', '.join(cc.NAMES)}")
    listed = hub.read(f"repos/{hub.repo}/pulls/{n}/files?per_page=100")
    for f in listed:
        if f["status"] != "added":
            raise cc.Refused(f"{cc.safe(f['filename'], 120)}: an answer only adds files; it never changes or removes one")
    folders = {f["filename"].rpartition("/")[0] for f in listed}
    if len(listed) != 3 or len(folders) != 1 or sorted(f["filename"].rpartition("/")[2] for f in listed) != sorted(cc.NAMES):
        raise cc.Refused(f"the pull request must add exactly {', '.join(cc.NAMES)} in one folder")
    folder = folders.pop()
    if not cc.FOLDER_RE.fullmatch(folder):
        raise cc.Refused("the folder must be evidence/cs/<id>/<author>-<n>/")
    tree = hub.tree_at(head, folder)
    if set(tree) != set(cc.NAMES):
        raise cc.Refused("the folder holds other files too")
    files = {}
    for f in listed:
        name = f["filename"].rpartition("/")[2]
        e = tree[name]
        if e["type"] != "blob" or e["mode"] != "100644":
            raise cc.Refused(f"{name}: only plain files are accepted (no link, no executable, no submodule)")
        if e["sha"] != f["sha"]:
            raise Stop("the pull request changed while it was read: run this again")
        if e["size"] > cc.MAX[name]:
            raise cc.Refused(f"{name}: larger than {cc.MAX[name]:,} bytes")
        files[name] = hub.blob_bytes(e["sha"])
    return p, folder, files


def one_line(s, what):
    s = (s or "").strip()
    if not 5 <= len(s) <= 300 or "\n" in s or cc.BAD_TEXT.search(s) or re.search(r"<\s*[/!?A-Za-z]", s):
        raise Stop(f"{what}: one line of 5 to 300 characters, no HTML")
    return s


def entry_for(out, pull, filed, reviewer, summary=None, reviewed=False, improves=None, recorded=(), date=None):
    """The record of a checked answer, or Stop."""
    pid, author, n = out["problem"], pull["user"]["login"], pull["number"]
    if any(r.get("pr") == n for r in recorded):
        raise Stop(f"pull request {n} is already recorded")
    if reviewer is not None and not cc.LOGIN_RE.fullmatch(reviewer):
        raise Stop("--reviewer: your GitHub login")
    if reviewer is not None and reviewer.lower() == author.lower():
        raise Stop("nobody signs off their own answer")
    before = [r for r in recorded if r.get("problem") == pid and r.get("signed_off") is True]
    e = {"problem": pid, "verify": "file", "by": [author], "pr": n, "date": date or dt.datetime.now(dt.timezone.utc).date().isoformat()}
    if out["verdict"] == "accepted":
        if reviewed or improves:
            raise Stop("--reviewed and --improves are for problems without a checking program: this one was measured")
        e.update(outcome="improved", summary=one_line(summary or out["reason"], "--summary"), value=out["measured"],
                 direction=out["direction"])
        if out["record"] is not None:
            e["record"] = out["record"]
        if out["cell"]:
            e["cell"] = out["cell"]
        e["checker"] = out["checker"]
    else:
        if not reviewed:
            raise Stop(f"no program can judge this answer ({out['reason']}): read it, and if it is right run this again "
                       "with --reviewed --summary \"<what it establishes>\"")
        if before and not improves:
            raise Stop(f"pull request {before[-1]['pr']} is already recorded for {pid}: a later answer counts only if it is "
                       "strictly better; say why with --improves")
        e.update(outcome="reviewed", summary=one_line(summary, "--summary"), value=out["claimed"])
        if improves:
            e["improves"] = one_line(improves, "--improves")
    e.update(file_sha256=out["file_sha256"], folder=out["folder"], head=pull["head"]["sha"])
    if filed:
        e["filed_at"] = filed
    e.update(reviewer=reviewer, signed_off=True)
    return e


def run(a, hub, base=cc.ROOT, say=print):
    data = cc.load(os.path.join(base, RESULTS))
    pull, folder, files = read_pull(hub, a.pr)
    pid = cc.FOLDER_RE.fullmatch(folder).group(1)
    out = cc.judge(files, folder, pull["user"]["login"], cc.TITLE_RE.fullmatch(pull["title"]).group(1), base, recorded=data["results"])
    head = pull["head"]["sha"]
    say(f"checked here, with this checkout's tools: pull request {a.pr} at {head}: {out['verdict']} ({cc.safe(out['reason'], 600)})")
    if out["verdict"] == "accepted":
        say("the published tables move every week: open the problem's sources again and make sure this is still better than what they list")
    filed = hub.filed_at(head)
    say(f"filed: {filed or 'unknown (cs-check never started on this commit)'}")
    known = {r.get("pr") for r in data["results"]}
    earlier = []
    for n, who, h in hub.others(pid, a.pr):
        t = hub.filed_at(h)
        first = n not in known and (t is None or filed is None or t <= filed)
        say(f"also on {pid}: pull request {n} by {cc.safe(who, 40)}, filed {t or 'unknown'}" + (" (recorded)" if n in known else " BEFORE this one, or unknown" if first else ""))
        if not first:
            continue
        try:  # the same whole check: what it refuses was never a valid answer, and holds nobody back
            p2, f2, files2 = read_pull(hub, n)
            v2 = cc.judge(files2, f2, p2["user"]["login"], pid, base, recorded=data["results"])
            say(f"  pull request {n} checked here too: {v2['verdict']} ({cc.safe(v2['reason'], 300)})")
            earlier.append(n)
        except cc.Refused as e:
            say(f"  pull request {n} checked here too: refused, so it does not count ({cc.safe(e, 300)})")
    if earlier and not a.others_read:
        raise Stop("the first valid answer filed is the one that counts: look at " + ", ".join(map(str, earlier)) +
                   " first. If you find that none of them is valid, run this again with --others-read")
    if a.signed_off and not a.reviewer:
        raise Stop("--signed-off needs --reviewer <your login>")
    e = entry_for(out, pull, filed, a.reviewer, a.summary, a.reviewed, a.improves, data["results"])
    if not a.signed_off:
        say("would record: " + json.dumps({k: v for k, v in e.items() if k not in ("signed_off", "reviewer")}, ensure_ascii=True))
        say("nothing written: read README.md, then add --reviewer <login> --signed-off")
        return 0
    data["results"].append(e)
    path = os.path.join(base, RESULTS)
    with open(path + ".new", "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
        f.write("\n")
    os.replace(path + ".new", path)
    say(f"recorded in {RESULTS}: commit it.")
    if not pull.get("merged"):
        say(f"merge exactly what was checked: gh pr merge {a.pr} --repo {hub.repo} --squash --match-head-commit {head}")
    return 0


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--pr", required=True, type=int)
    ap.add_argument("--reviewer")
    ap.add_argument("--signed-off", action="store_true")
    ap.add_argument("--summary")
    ap.add_argument("--reviewed", action="store_true")
    ap.add_argument("--improves")
    ap.add_argument("--others-read", action="store_true")
    a = ap.parse_args(argv)
    try:
        return run(a, Hub(REPO, physics_merge.AMBIENT))
    except cc.Refused as e:
        print(f"not recorded: refused: {cc.safe(e, 900)}")
        return 1
    except (Stop, cc.Broken, RuntimeError) as e:
        print(f"not recorded: {cc.safe(e, 900)}")
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
