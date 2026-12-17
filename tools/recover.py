"""Read-only evidence report for oma.sh recover. Never run the submission client."""
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
from pathlib import Path
from urllib.parse import quote

REPO = "lefttosolve2/open-math-agents"
PULLS = f"repos/{REPO}/pulls"
LINK = f"https://github.com/{REPO}/pull/"
BATCH = Path(".oma/batch")
FILE = re.compile(r"(proofs|statements|reductions)/[A-Za-z0-9_.'-]+\.lean")
BRANCH = re.compile(r"oma/batch-[0-9]{8}-[0-9]{6}-[0-9a-f]{4}")
SHA = re.compile("[0-9a-f]{40}")
LOOKUP_ERRORS = (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError)
HELP = "Stop. Preserve both copies and local records. See docs/proof-recovery.md#get-help."


def read(path, *, directory=False, snapshot=False):
    """Read a regular file or list a directory without following any symlinks."""
    fd = os.open(".", os.O_RDONLY)
    try:
        for part in Path(path).parts:
            child = os.open(part, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
            os.close(fd)
            fd = child
        info = os.fstat(fd)
        if (directory or snapshot) and info.st_mode & 0o077:
            raise PermissionError
        if directory:
            return sorted(os.listdir(fd))
        if snapshot and (info.st_nlink != 1 or info.st_size > 4 * 1024 * 1024):
            raise ValueError
        if not stat.S_ISREG(info.st_mode):
            raise ValueError
        with os.fdopen(fd, "rb", closefd=False) as stream:
            return stream.read()
    except FileNotFoundError:
        return None
    finally:
        os.close(fd)


def blob(data):
    # Raw Git blob identity, without invoking Git, clean filters or a partial clone's remote.
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def checked_copies():
    """Private local evidence only. Never infer delivery or trigger a GitHub lookup."""
    root = Path(".oma/accepted")
    checked = set()
    try:
        names = read(root, directory=True) or []
    except OSError:
        print("Unreadable archive — checked version unknown")
        return checked
    for name in names:
        path = f"proofs/{name}"
        if not FILE.fullmatch(path):
            continue
        try:
            entries = read(root / name, directory=True) or []
        except OSError:
            print(f"{path}: unreadable archive — checked version unknown")
            continue
        try:
            draft = read(path)
            draft_id = blob(draft) if draft is not None else None
        except (OSError, ValueError):
            draft_id = ""
        for oid in entries:
            if not SHA.fullmatch(oid):
                continue
            copy = root / name / oid
            try:
                data = read(copy, snapshot=True)
            except (OSError, ValueError):
                data = None
            if data is None or blob(data) != oid:
                print(f"{copy}: invalid copy — checked version unknown")
                continue
            checked.add((path, oid))
            comparison = ("draft absent" if draft_id is None else "draft unreadable" if not draft_id else
                          "draft matches" if draft_id == oid else "draft differs")
            print(f"{path}: prior local pass, {comparison} — {copy}")
    if checked:
        print("Run a fresh check before submitting.")
    return checked


def records():
    versions = {}
    blocked = ""
    for source in ("queue", "sending", "sent"):
        seen = set()
        for line in (read(BATCH / (source + ".tsv")) or b"").splitlines(keepends=True):
            fields = line.rstrip(b"\n").split(b"\t")
            extended = source == "sent" and len(fields) == 7
            if (not extended and len(fields) != 5) or not all(fields) or not fields[0].isdigit() or not line.endswith(b"\n"):
                blocked = "incomplete batch record"
                continue
            if source == "sent":
                _, url, path, oid, _ = fields[:5]
            else:
                _, path, oid, _, _ = fields
            path, oid = path.decode("ascii"), oid.decode("ascii")
            if not FILE.fullmatch(path) or not SHA.fullmatch(oid):
                blocked = "invalid or conflicting batch records"
                continue
            if source != "sent" and path in seen:
                blocked = "conflicting versions in one batch record"
            seen.add(path)
            info = versions.setdefault((path, oid), {})
            if source == "sent":
                match = re.fullmatch(re.escape(LINK) + r"([1-9][0-9]*)", url.decode("ascii"))
                if not match:
                    blocked = "site or unknown receipt"
                else:
                    revisions = info.setdefault("prs", {}).setdefault(int(match[1]), set())
                    if extended:
                        commit, branch = fields[5].decode("ascii"), fields[6].decode("ascii")
                        if not SHA.fullmatch(commit) or not BRANCH.fullmatch(branch):
                            blocked = "invalid receipt revision"
                        else:
                            revisions.add((branch, commit))
            info[source] = True
    return versions, blocked


def prepared(sending):
    # batch_send records this pair *after* pushing. A retry can rewrite sending.tsv
    # before replacing the old commit, so bind the payload to this exact set first.
    branch = (read(BATCH / "branch") or b"").decode("ascii")
    commit = (read(BATCH / "commit") or b"").decode("ascii")
    match = re.fullmatch(r"([0-9a-f]{40}) ([0-9a-f]{40})\n", commit)
    if not branch.endswith("\n") or not BRANCH.fullmatch(branch[:-1]) or not match:
        return None
    rows = "".join(sorted(f"{oid} {path}\n" for path, oid in sending))
    subjects = [f"[batch] {len(sending)} files"]
    if len(sending) == 1:
        subjects.append(Path(sending[0][0]).stem)
    if any(blob((subject + "\n" + rows).encode()) == match[2] for subject in subjects):
        return branch[:-1], match[1]
    return None


def channel_block():
    env = os.environ
    if (env.get("OMA_SUBMIT") or env.get("OMA_PREVIEW_KEY") or
            env.get("OMA_SITE", "https://lefttosolve.com") != "https://lefttosolve.com" or
            env.get("GH_HOST", "github.com") != "github.com"):
        return "site, preview or uncertain channel"
    if Path(".oma").exists() and any(p.name.startswith(("preview-key.", "site.")) for p in Path(".oma").iterdir()):
        return "site or preview evidence"
    if BATCH.exists():
        for p in BATCH.iterdir():
            if p.name.startswith("site"):
                return "site or shadow evidence"
            if p.name == "lock" or p.name.endswith(".tmp") or p.name.startswith("sending.tsv."):
                return "batch locked or interrupted bookkeeping"
    return ""


def command(*args):
    return subprocess.check_output(args, stderr=subprocess.DEVNULL, timeout=30,
                                   env=dict(os.environ, GH_NO_UPDATE_NOTIFIER="1", GIT_NO_LAZY_FETCH="1"))


def api(endpoint, pages=False):
    flags = ["--paginate", "--slurp"] if pages else []
    result = json.loads(command("gh", "api", "--hostname", "github.com", "--method", "GET", *flags, endpoint))
    if pages:
        if not isinstance(result, list) or not result or not all(isinstance(p, list) for p in result):
            raise ValueError
        return [item for page in result for item in page]
    return result


def inspect_pr(number, fork, branch):
    endpoint = f"{PULLS}/{number}"

    def identity():
        pr = api(endpoint)
        head = pr["head"]
        if (pr["number"] != number or pr["user"]["login"] != fork.split("/")[0] or
                head["repo"]["full_name"] != fork or head["repo"]["private"] is not False or
                pr["base"]["repo"]["full_name"] != REPO or pr["base"]["ref"] != "main" or
                not SHA.fullmatch(head["sha"]) or not BRANCH.fullmatch(head["ref"]) or
                (branch and head["ref"] != branch)):
            raise ValueError
        return head["sha"], head["ref"], pr["changed_files"]

    before = identity()
    if not 0 < before[2] <= 3000:  # GitHub caps the PR files endpoint at 3000.
        raise ValueError
    files = api(endpoint + "/files?per_page=100", pages=True)
    if before != identity() or len(files) != before[2] or len({f["filename"] for f in files}) != len(files):
        raise ValueError
    return before[0], {(f["filename"], f["sha"]) for f in files if f["status"] in ("added", "modified")}


def github(versions, batch):
    # Use the actual push destination. Never follow URLs supplied in local records.
    origin = command("git", "remote", "get-url", "--push", "--all", "origin").decode().rstrip("\n")
    match = re.fullmatch(r"(?:https://github\.com/|git@github\.com:|ssh://git@github\.com/)"
                         r"([A-Za-z0-9-]+/[A-Za-z0-9_.-]+?)(?:\.git)?", origin)
    if not match or match[1].lower() == REPO:
        return "unknown GitHub fork"
    fork = match[1]
    owner = fork.split("/")[0]
    if api("user")["login"] != owner:
        return "GitHub account and fork disagree"
    candidate = None
    if batch:
        rows = api(f"{PULLS}?state=all&head={owner}:{quote(batch[0], safe='')}&base=main&per_page=100", pages=True)
        if len(rows) == 1 and type(rows[0]["number"]) is int and rows[0]["number"] > 0:
            candidate = rows[0]["number"]
    # sent.tsv grows indefinitely. Check the active batch first and bound historical
    # lookups to five recent PRs, once each, even if they contain hundreds of files.
    # Check for contradictions across the PR, but never borrow a revision from
    # another file to upgrade a legacy receipt.
    revisions = {}
    for info in versions.values():
        for number, recorded in info.get("prs", {}).items():
            revisions.setdefault(number, set()).update(recorded)
    if candidate:
        revisions.setdefault(candidate, set()).add(batch)
    history = set(revisions)
    numbers = ([candidate] if candidate else []) + sorted(history - {candidate}, reverse=True)[:5]
    results = {}
    for number in numbers:
        if len(revisions[number]) > 1:
            continue
        expected = next(iter(revisions[number]), None)
        try:
            results[number] = inspect_pr(number, fork, expected[0] if expected else None)
        except LOOKUP_ERRORS:
            results[number] = None
    for key, info in versions.items():
        matches = set(info.get("prs", ()))
        if info.get("sending") and candidate:
            matches.add(candidate)
        if not matches:
            continue
        if len(matches) > 1:
            info["delivery"] = "unresolved (multiple PR records)"
            continue
        number = matches.pop()
        if len(revisions[number]) > 1:
            info["delivery"] = "unresolved (conflicting PR revisions)"
        elif number not in results:
            info["delivery"] = "unresolved (older receipt outside lookup limit)"
        elif results[number] is None:
            info["delivery"] = "unresolved (PR inaccessible, incomplete or inconsistent)"
        else:
            revision, changed = results[number]
            url = f"{LINK}{number} at {revision}"
            if info.get("sending"):
                expected = batch if number == candidate else None
            else:
                expected = next(iter(info["prs"][number]), None)
            if key not in changed:
                info["delivery"] = "unresolved (path or blob mismatch)"
            elif expected and revision == expected[1]:
                info["delivery"] = f"confirmed in PR {url} — do not resend"
            else:
                info["delivery"] = (f"unresolved (exact file observed in {url}, "
                                    "original revision unverified) — do not resend")
    return "no unique matching PR or no delivery record"


def report(public):
    checked = checked_copies()
    versions, blocked = records()
    try:
        verdict = read(".oma/verdict.json")
        if verdict is not None:
            path = json.loads(verdict)["file"]
            if not FILE.fullmatch(path):
                raise ValueError
            print(f"{path}: verdict record — checked version unknown")
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        print("Unreadable verdict — checked version unknown")
    if not versions:
        print("Delivery unresolved:", blocked or "no batch records")
        return
    sending = [key for key, info in versions.items() if info.get("sending")]
    batch = prepared(sending) if sending else None
    for (path, oid), info in versions.items():
        try:
            saved = read(BATCH / "files" / oid)
            draft = read(path)
        except (OSError, ValueError):
            blocked = "unreadable or unsafe file"
            info["local"] = blocked
            continue
        if saved is None:
            copy = "saved copy missing"
            if not info.get("sent"):
                blocked = copy
        elif blob(saved) != oid:
            blocked = copy = "saved blob mismatch"
        else:
            copy = "saved bytes verified"
        comparison = ("draft absent" if draft is None else
                      "draft matches recorded blob" if blob(draft) == oid else "draft differs from recorded blob")
        info["local"] = f"{copy}, {comparison}"
    reason = blocked or channel_block()
    if sending and not batch:
        reason = reason or "missing or conflicting prepared batch"
    elif not public:
        reason = reason or "local inspection only"
    elif not reason and (batch or any(info.get("prs") for info in versions.values())):
        try:
            reason = github(versions, batch)
        except LOOKUP_ERRORS:
            reason = "GitHub lookup failed, incomplete or inconsistent"
    for (path, oid), info in versions.items():
        print(f"{path}  {oid}")
        evidence = "prior local pass" if (path, oid) in checked else "checked version unknown"
        print(f"  {info['local']}, {evidence}")
        if info.get("queue"):
            print("  waiting locally")
        if info.get("sending"):
            print("  sending record", *(batch or ()))
        if info.get("sent"):
            print("  local delivery record")
            for number, revisions in info.get("prs", {}).items():
                for branch, commit in sorted(revisions):
                    print(f"  locally recorded PR #{number} {branch} {commit}")
        print("  delivery:", info.get("delivery", f"unresolved ({reason or 'no public delivery evidence'})"))


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--public-github"]):
        sys.exit("usage: tools/oma.sh recover [--public-github]")
    try:
        report(len(sys.argv) > 1)
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        print("Delivery unresolved: unreadable, unsafe or malformed local evidence.")
    print("PR inclusion does not establish hosted acceptance or credit. Never replay a batch.")
    print(HELP)
