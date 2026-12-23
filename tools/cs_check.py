#!/usr/bin/env python3
"""The check of an answer to a computer-science problem that is answered by a file (a pull request titled
"CS result: <id>"). The same program runs on the contributor's machine (tools/oma.sh check) and in the pull request's
check (.github/workflows/cs-check.yml), there from main.

    python3 -I tools/cs_check.py --author <login> --folder evidence/cs/<id>/<login>-<n> [--root <checkout>]
    python3 -I tools/cs_check.py --author <login> --title "CS result: <id>" --diff <raw diff, -z> --root <checkout>
    python3 -I tools/cs_check.py --index        (writes content/cs/checkers.json from tools/cs/records)

An answer is one new folder evidence/cs/<id>/<login>-<n>/ with exactly three files:
  answer.txt   the object itself, in the format of the problem's page. It is data: read, never run
  claim.json   {"problem": "<id>", "value": <number or short text>, "by": "<login>", "notes": "<optional>"}
  README.md    how it was found: method, tools, sources (at least 200 characters)
The catalogue, the checkers (tools/cs/*.py), their records (tools/cs/records/<id>.json) and the results already
recorded (content/cs/results.json) are always those of the repository this file belongs to (main, on the trusted side).

The last line printed is the verdict:
  cs-check <id>: accepted: ...   valid, and strictly better than the record and than every recorded answer (exit 0)
  cs-check <id>: held: a person reads it (...)   the files are in order, no program can judge the answer (exit 0)
  cs-check <id>: refused: ...    the first thing that is wrong, or "no improvement" (exit 1)
  cs-check <id>: error: ...      our own fault, never the contributor's: a maintainer looks (exit 2)
An accepted answer is not recorded by this program: a reviewer runs tools/cs_record.py, which repeats the whole check.
"""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.realpath(__file__)), ".."))
ID = r"[a-z0-9][a-z0-9-]{2,70}"
LOGIN = r"[A-Za-z0-9][A-Za-z0-9-]{0,38}"
ID_RE, LOGIN_RE = re.compile(ID), re.compile(LOGIN)
TITLE_RE = re.compile(r"CS result: *(%s) *" % ID)
FOLDER_RE = re.compile(r"evidence/cs/(%s)/(%s)-([1-9][0-9]{0,3})" % (ID, LOGIN))
NAMES = ("README.md", "answer.txt", "claim.json")
MAX = {"README.md": 100_000, "claim.json": 20_000, "answer.txt": 10_000_000}
CLAIM_KEYS = {"problem", "value", "by", "notes"}
# control characters, and the invisible ones that reorder or hide text
BAD_TEXT = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u200b-\u200f\u2028-\u202e\u2060-\u2069\ufeff]")
HTML = re.compile(r"<\s*/?\s*(script|iframe|object|embed|style|svg|img|link|meta|form)\b", re.I)
HELD = "held: a person reads it"


class Refused(Exception):
    pass


class Broken(Exception):
    """Our own fault: a record, a checker or the catalogue."""


def safe(text, n=300):
    """Text that may come from the contributor, for one printed line: ASCII, no line break, nothing GitHub reads as a
    workflow command (these are also stopped around this program, cs-check.yml)."""
    s = "".join(c if " " <= c <= "~" else "?" for c in str(text))
    return re.sub(r"::|##\[", lambda m: m.group()[0] + " " + m.group()[1:], s)[:n]


def load(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def catalogue(base=ROOT):
    return {p["id"]: p for p in load(os.path.join(base, "content/cs/problems.json"))["problems"]}


def results(base=ROOT):
    path = os.path.join(base, "content/cs/results.json")
    return load(path)["results"] if os.path.isfile(path) else []


def records(base=ROOT):
    """{problem: (our record, its program's path)}, for the programs tools/cs/on.json names and the problems it does not
    leave out. The others are held for a person."""
    on, out = load(os.path.join(base, "tools/cs/on.json")), {}
    for folder in sorted({os.path.dirname(p) for p in on["programs"].values()}):
        for f in sorted(os.listdir(os.path.join(base, folder, "records"))):
            r = load(os.path.join(base, folder, "records", f))
            path = on["programs"].get(r["program"])
            if r["id"] + ".json" != f or r["id"] in out:
                raise Broken(f"{folder}/records/{f} is not the record of one problem")
            if path and os.path.dirname(path) == folder and r["id"] not in on["off"]:
                out[r["id"]] = (r, path)
    return out


def record_of(pid, base=ROOT):
    return records(base).get(pid, (None,))[0]


# --- the files ----------------------------------------------------------------------------------------------------

def read_file(root, path, limit):
    """The bytes of a regular file under root; no link anywhere on the way, never more than limit bytes."""
    name = path.rsplit("/", 1)[-1]
    here = root
    for part in path.split("/"):
        here = os.path.join(here, part)
        if os.path.islink(here):
            raise Refused(f"{safe(name)}: symbolic links are not accepted")
    try:
        fd = os.open(here, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    except OSError as e:
        raise Refused(f"{safe(name)}: missing or unreadable ({e.strerror})")
    with os.fdopen(fd, "rb") as f:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise Refused(f"{safe(name)}: not a regular file")
        data = f.read(limit + 1) if st.st_size <= limit else b""
    if st.st_size > limit or len(data) > limit:
        raise Refused(f"{safe(name)}: larger than {limit:,} bytes")
    return data


def text_of(name, data):
    try:
        t = data.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{name}: not UTF-8 text (binary files are not accepted)")
    if BAD_TEXT.search(t):
        raise Refused(f"{name}: control or invisible characters are not accepted")
    return t


def read_claim(text, pid, author):
    def pairs(items):
        keys = [k for k, _ in items]
        if len(set(keys)) != len(keys):
            raise Refused("claim.json: a key is given twice")
        return dict(items)

    def no_constant(_):
        raise Refused("claim.json: NaN and Infinity are not numbers here")
    try:
        c = json.loads(text, object_pairs_hook=pairs, parse_constant=no_constant)
    except (ValueError, RecursionError):
        raise Refused("claim.json: not valid JSON")
    if not isinstance(c, dict) or set(c) - CLAIM_KEYS or {"problem", "value", "by"} - set(c):
        raise Refused('claim.json: it must be {"problem": "<id>", "value": <number>, "by": "<login>", "notes": "<optional>"}')
    if c["problem"] != pid:
        raise Refused(f"claim.json: \"problem\" must be \"{pid}\"")
    if not isinstance(c["by"], str) or c["by"].lower() != author.lower():
        raise Refused(f"claim.json: \"by\" must be \"{author}\", the author of the pull request")
    v = c["value"]
    if isinstance(v, bool) or not isinstance(v, (int, float, str)) or not 1 <= len(str(v).strip()) <= 200 or "\n" in str(v):
        raise Refused("claim.json: \"value\" must be a number or one short line of text")
    if BAD_TEXT.search(str(v)) or str(v) in ("inf", "-inf"):
        raise Refused("claim.json: \"value\" must be a number or one short line of text")
    if not isinstance(c.get("notes", ""), str) or BAD_TEXT.search(c.get("notes", "")) or len(c.get("notes", "")) > 5000:
        raise Refused("claim.json: \"notes\" must be a text of at most 5,000 characters")
    return c


def folder_from_diff(raw):
    """The one folder of `git diff --raw -z --no-renames`: exactly three new regular files, whitelisted names."""
    parts = raw.split(b"\0")
    if parts and parts[-1] == b"":
        parts.pop()
    if not parts or len(parts) % 2:
        raise Refused("the pull request adds no file")
    if len(parts) > 2 * len(NAMES):
        raise Refused(f"{len(parts) // 2} files are changed: an answer adds exactly three, {', '.join(NAMES)}")
    folders, names = set(), []
    for meta, path in zip(parts[::2], parts[1::2]):
        shown = safe(path.decode("utf-8", "replace"), 120)
        m = re.fullmatch(rb":(\d{6}) (\d{6}) [0-9a-f]+ [0-9a-f]+ ([A-Z])\d*", meta)
        if not m:
            raise Broken("unreadable diff")
        if m.group(3) != b"A" or m.group(1) != b"000000":
            raise Refused(f"{shown}: an answer only adds files; it never changes or removes one")
        if m.group(2) != b"100644":
            raise Refused(f"{shown}: only plain files are accepted (no link, no executable, no submodule)")
        folder, _, name = path.decode("utf-8", "replace").rpartition("/")
        if not FOLDER_RE.fullmatch(folder) or name not in NAMES:
            raise Refused(f"{shown}: only {', '.join(NAMES)} in evidence/cs/<id>/<your login>-<n>/ are accepted")
        folders.add(folder)
        names.append(name)
    if len(folders) != 1:
        raise Refused("the files must be in one single folder evidence/cs/<id>/<your login>-<n>/")
    if sorted(names) != sorted(NAMES):
        raise Refused("missing: " + ", ".join(sorted(set(NAMES) - set(names))))
    return folders.pop()


def read_folder(root, folder):
    """{name: bytes} of the three files of a folder on disk."""
    root = os.path.realpath(root)
    d = os.path.join(root, folder)
    if not os.path.isdir(d):
        raise Refused(f"no folder {safe(folder)}")
    extra = sorted(n for n in os.listdir(d) if n not in NAMES and not n.startswith("."))
    if extra:
        raise Refused(f"unexpected in the folder: {safe(', '.join(extra), 120)} (only {', '.join(NAMES)})")
    return {n: read_file(root, f"{folder}/{n}", MAX[n]) for n in NAMES}


# --- the record to beat -------------------------------------------------------------------------------------------

def better(value, record, direction):
    return value > record if direction == "above" else value < record


def cell_of(verdict):
    """Which of a problem's records a measured answer is for: {} when there is only one."""
    if "merge" in verdict:
        return {"merge": verdict["merge"]}
    c = {k: verdict[k] for k in ("length", "min_distance", "dimension") if k in verdict}
    if verdict.get("checker") == "boolfn":
        return {k: verdict[k] for k in ("n", "balanced", "r", "k") if k in verdict}
    return {} if verdict.get("checker") != "words" else c


def raised(rec, recorded):
    """The record with every recorded answer of the problem taken in: a later answer must strictly improve them. None
    when this program cannot compare with a recorded answer: a person does (never the old record alone)."""
    rec = json.loads(json.dumps(rec))
    for r in recorded:
        if r.get("problem") != rec["id"] or r.get("outcome") != "improved" or r.get("signed_off") is not True:
            continue
        v, cell = r.get("value"), r.get("cell") or {}
        if type(v) is not int:
            raise Broken(f"content/cs/results.json: #{r.get('pr')} has no whole number as value")
        if "pairs" in rec:
            key = "%d,%d" % tuple(cell["merge"])
            rec["pairs"][key] = min(rec["pairs"][key], v)
        elif "cells" in rec and rec["program"] == "words":
            n = cell.get("dimension", cell.get("length"))
            for c in rec["cells"]:
                if c["n"] == n and c.get("d", 0) <= cell.get("min_distance", 0):
                    c["beat"] = max(c["beat"], v)
        elif "capacity" in rec:  # v words in dimension n give v^(1/n): a later (w, m) must have w^n > v^m
            cap, n = rec["capacity"], cell["dimension"]
            if v ** cap["root"] > cap["base"] ** n:
                rec["capacity"] = {"base": v, "root": n}
        elif type(rec.get("record")) is not int or "cells" in rec:
            return None
        elif rec["program"] in ("lincodes", "qcodes"):  # they certify "at least the target", never the exact distance: the same
            return None                                 # code would look better than itself against a raised record
        elif better(v, rec["record"], rec["direction"]):
            rec["record"] = v
    return rec


def run_checker(rec, answer, base=ROOT):
    """The verdict of our fixed program on the answer's bytes. The program is named by our record."""
    program = load(os.path.join(base, "tools/cs/on.json"))["programs"].get(rec.get("program"))
    if program is None:
        raise Broken(f"unknown program in the record of {rec.get('id')}")
    with tempfile.TemporaryDirectory(prefix="cs-check-") as tmp:
        rp, ap = os.path.join(tmp, "record.json"), os.path.join(tmp, "answer.txt")
        with open(rp, "w", encoding="utf-8") as f:
            json.dump(rec, f)
        with open(ap, "wb") as f:
            f.write(answer)
        try:
            p = subprocess.run([sys.executable, "-I", os.path.join(base, program), rp, ap],
                               stdin=subprocess.DEVNULL, capture_output=True, timeout=600, cwd=tmp,
                               env={"PATH": os.environ.get("PATH", ""), "LC_ALL": "C"})
        except subprocess.TimeoutExpired:
            raise Broken("the checker did not finish")
    try:
        v = json.loads(p.stdout)
        ok = isinstance(v, dict) and {"accepted": 0, "refused": 1}[v["verdict"]] == p.returncode and v["problem"] == rec["id"]
    except (ValueError, KeyError, TypeError):
        ok, v = False, {}
    if not ok:
        raise Broken("the checker failed" + (f": {safe(v['reason'])}" if isinstance(v, dict) and v.get("reason") else ""))
    if v["verdict"] == "accepted" and (type(v.get("value")) is not int or v.get("file_sha256") != hashlib.sha256(answer).hexdigest()):
        raise Broken("the checker's verdict is not about this file")
    return v


# --- the whole check ----------------------------------------------------------------------------------------------

def judge(files, folder, author, title_id=None, base=ROOT, problems=None, recorded=None):
    """{"verdict": "accepted"|"held", ...} or Refused / Broken. files: {name: bytes} of the folder's three files."""
    m = FOLDER_RE.fullmatch(folder)
    if not m:
        raise Refused(f"the folder must be evidence/cs/<id>/{safe(author, 40)}-<n>/")
    pid, login = m.group(1), m.group(2)
    if not LOGIN_RE.fullmatch(author or ""):
        raise Refused("unknown author")
    if title_id is not None and title_id != pid:
        raise Refused(f"the title names {title_id}, the folder {pid}")
    if login.lower() != author.lower():
        raise Refused(f"the folder must carry your own login: evidence/cs/{pid}/{author}-<n>/")
    problem = (problems if problems is not None else catalogue(base)).get(pid)
    if problem is None:
        raise Refused(f"{pid} is not a problem of the computer-science list")
    if problem.get("check") != "file":
        raise Refused(f"{pid} is answered by a Lean proof, sent as in mathematics (statements/{pid}.lean, then "
                      f"proofs/{pid}.lean), not by a \"CS result:\" pull request")
    if set(files) != set(NAMES):
        raise Refused(f"the folder must hold exactly {', '.join(NAMES)}")
    for n in NAMES:
        if len(files[n]) > MAX[n]:
            raise Refused(f"{n}: larger than {MAX[n]:,} bytes")
    readme = text_of("README.md", files["README.md"])
    if len(readme.strip()) < 200:
        raise Refused("README.md: too short to be read and checked (at least 200 characters: method, tools, sources)")
    if HTML.search(readme):
        raise Refused("README.md: no HTML scripts, images or embeds")
    claim = read_claim(text_of("claim.json", files["claim.json"]), pid, author)
    answer = files["answer.txt"]
    out = {"problem": pid, "folder": folder, "author": author, "claimed": claim["value"],
           "file_sha256": hashlib.sha256(answer).hexdigest()}
    mine = recorded if recorded is not None else results(base)
    same = next((r for r in mine if r.get("problem") == pid and r.get("file_sha256") == out["file_sha256"]), None)
    if same:
        raise Refused(f"answer.txt is the file already recorded from pull request {same.get('pr')}")
    rec = record_of(pid, base)
    if rec is None:
        if not answer.strip():
            raise Refused("answer.txt: empty")
        text_of("answer.txt", answer)
        return {**out, "verdict": "held", "reason": "no checking program is in use for this problem; only the files' names, "
                "sizes and format were checked"}
    if rec["statement_sha256"] != hashlib.sha256(problem["statement"].encode("utf-8")).hexdigest():
        return {**out, "verdict": "held", "reason": "the problem's text changed since its checking program was reviewed; "
                "only the files' names, sizes and format were checked"}
    now = raised(rec, mine)
    if now is None:
        return {**out, "verdict": "held", "reason": "an answer is already recorded for this problem and no program compares "
                "the two; only the files' names, sizes and format were checked"}
    v = run_checker(now, answer, base)
    out.update(measured=v.get("value"), checker=v["checker"] + " " + v["checker_version"], direction=rec["direction"])
    if v["verdict"] != "accepted" and v["reason"].startswith("not certified within the limits"):
        return {**out, "verdict": "held", "reason": v["reason"]}
    if v["verdict"] != "accepted":
        raise Refused(f"answer.txt: {v['reason']}" + (f". Not judged by this program: {rec['not_checked']}" if "value" in v else ""))
    if str(claim["value"]).strip() != str(v["value"]):
        least = "at least " if "minimum_distance_at_least" in v else ""
        raise Refused(f"claim.json says {safe(claim['value'], 60)}, the program measures {least}{v['value']}: correct \"value\" to {v['value']} "
                      f"(answer.txt itself is {v['reason']})")
    beaten = v.get("record_for_pair", (v.get("cell") or {}).get("beat", v.get("beat", now.get("record"))))
    return {**out, "verdict": "accepted", "reason": v["reason"], "cell": cell_of(v),
            "record": beaten if type(beaten) is int else None}


# --- content/cs/checkers.json: what the pages and the briefs say of each checker ----------------------------------

def more_text(r):
    """(format, what beats the record) for the programs of tools/cs/more; each program's head has the whole format."""
    p, t, up = r["program"], r.get("test"), r["direction"] == "above"
    if p == "lincodes":
        q, extra = r["q"], "; GF(4) is written 0, 1, 2 = w, 3 = w+1" if r["q"] == 4 else ""
        return (f"first line \"code {q} {r['n']} {r['k']}\", then {r['k']} independent rows of {r['n']} symbols 0 to {q - 1} with nothing between them (a generator matrix){extra}",
                f"minimum distance {r.get('target', r['record'] + 1)} or more" + (", self-dual and singly even" if r.get("selfdual") else ""))
    if p == "qcodes":
        return (f"first line \"stabilizer {r['n']} {r['k']}\", then {r['n'] - r['k']} generators, one per line, of {r['n']} letters I, X, Y, Z", f"distance {r['record'] + 1} or more")
    if t == "costas":
        n = r["orders"][0]
        return f"one line: the permutation p(1) to p({n}) of 1 to {n}, separated by spaces", f"any Costas array of order {n}"
    if t == "supersequence":
        return f"one line: the sequence over 1 to {r['symbols']}, separated by spaces", f"length less than {r['record']}"
    if t == "orientable":
        return "one line of 0s and 1s with nothing between them, read circularly", f"period more than {r['record']}"
    if t == "boomerang":
        return f"one line: S(0) to S({2 ** r['n'] - 1}), whole numbers separated by spaces", f"boomerang uniformity less than {r['record']}"
    if t == "nonlinearity":
        say = lambda d: ", ".join(f"{v} for n = {n}" for n, v in d.items())  # noqa: E731
        return ("first line \"n\" or \"n balanced\", second line the truth table: 2^n characters 0 or 1", f"nonlinearity more than {say(r['general'])}; balanced: more than {say(r['balanced'])}")
    if t == "circuit":
        return ("one gate per line, \"name = a AND b\", \"name = a XOR b\" or \"name = a XNOR b\" (inputs x0 to x7, x0 the lowest bit), then \"output y0 y1 y2 y3 y4 y5 y6 y7\"", f"fewer than {r['record']} AND gates")
    if t == "saturating":
        return "one column per line: r characters 0 or 1, no column twice, none zero", "; ".join(f"fewer than {v} columns for r = {k}" for k, v in r["cells"].items())
    if t == "coveringarray":
        return "one row per line: k characters 0 or 1", "; ".join(f"fewer than {v} rows for k = {k}" for k, v in r["cells"].items())
    if t == "plan":
        return (f"first line \"vars {r['vars']}\", then one action per line \"action +i -j\" (when variable i is true, make j false), then \"start\" and \"goal\", each followed by {r['vars']} characters 0 or 1",
                f"a shortest plan of more than {r['record']} actions")
    if t == "baker":
        return "for each step: a line \"step m n\", then the m rows of R and the n rows of S, whole numbers separated by spaces", "any valid chain between the two matrices"
    return f"the one described at the top of {p}.py", f"{'more' if up else 'less'} than {r['record']} ({r['measure']})"


def index(base=ROOT):
    out = {}
    for r, path in records(base).values():
        up = r["direction"] == "above"
        if r["program"] == "words":
            q = r.get("q", {"trifferent": 3}.get(r["test"], 2))
            fmt = ("one subspace per line: three rows of 7 bits separated by spaces, a basis over GF(2), e.g. 1000000 0100000 0010000"
                   if r["test"] == "subspace" else f"one word per line, its symbols 0 to {q - 1} with nothing between them, all words of the same length")
            beat = (f"N words of length d <= {r['max_dim']} with N^{r['capacity']['root']} > {r['capacity']['base']}^d" if "capacity" in r else
                    "; ".join("more than %d words%s" % (c["beat"], f" of length {c['n']}" + (f" at distance {c['d']}" if "d" in c else "") if r["test"] != "subspace" else "")
                              for c in r["cells"])).replace("words", "subspaces" if r["test"] == "subspace" else "words")
            if "weight" in r:
                beat += f", each with exactly {r['weight']} ones"
        elif r["program"] == "graphs":
            fmt = "first line \"N M\" (vertices 0 to N-1, M edges), then M lines \"u v\", one per edge, no edge twice"
            beat = f"{'more' if up else 'fewer'} than {r['record']} vertices"
        elif r["program"] == "networks":
            sort = r["test"] == "sort"
            fmt = (f"first line \"sort N\" (N = {' or '.join(map(str, r['wires']))})" if sort else "first line \"merge M N\" (wires 0 to M-1 hold one sorted list, the others the second)") + \
                ", then one comparator \"i j\" per line, i < j, in the order they act; the smaller value goes to wire i"
            beat = (f"{'fewer than %d comparators' if r['measure'] == 'size' else 'fewer than %d layers'}" % r["record"] if sort else
                    "fewer comparators than: " + ", ".join(f"{b} for ({p.replace(',', ', ')})" for p, b in r["pairs"].items()))
        elif r["program"] != "matmul":
            fmt, beat = more_text(r)
        else:
            m, n, p = r["shape"]
            fmt = (f"first line \"matmul {m} {n} {p}\", then one product per line \"a | b | c\": the {m * n} entries of a[i][j], the {n * p} of "
                   f"b[j][k] and the {p * m} of c[k][i], row by row, each a whole number or a fraction p/q")
            beat = f"fewer than {r['record']} products"
        out[r["id"]] = {"program": path, "format": fmt, "beat": beat, "not_checked": r["not_checked"]}
    return {"_doc": "Written by tools/cs_check.py --index from the records of the programs tools/cs/on.json names; tests/test_cs_check.py compares them.", "checkers": out}


def main(argv):
    ap = argparse.ArgumentParser(description="Check of an answer file to a computer-science problem (never runs it).")
    ap.add_argument("--author")
    ap.add_argument("--folder", help="evidence/cs/<id>/<login>-<n>, relative to --root")
    ap.add_argument("--title", help="the pull request's title")
    ap.add_argument("--diff", help="the pull request's change: git diff --raw -z --no-renames")
    ap.add_argument("--root", default=ROOT, help="where the files are (a checkout of the pull request)")
    ap.add_argument("--json", help="write the verdict there too")
    ap.add_argument("--index", action="store_true")
    a = ap.parse_args(argv)
    if a.index:
        with open(os.path.join(ROOT, "content/cs/checkers.json"), "w", encoding="utf-8") as f:
            json.dump(index(), f, indent=1, ensure_ascii=False)
            f.write("\n")
        return 0
    if not a.author or bool(a.folder) == bool(a.diff) or (a.diff and a.title is None):
        ap.error("--author, and --folder or --diff with --title")
    pid, code = "?", 1
    try:
        tid = None
        if a.title is not None:
            m = TITLE_RE.fullmatch(a.title)
            if not m:
                raise Refused("the title must be exactly \"CS result: <problem id>\"")
            tid = pid = m.group(1)
        if a.diff:
            with open(a.diff, "rb") as f:
                raw = f.read(1_000_001)
            if len(raw) > 1_000_000:
                raise Refused("too many files are changed: an answer adds exactly three")
            folder = folder_from_diff(raw)
        else:
            folder = os.path.normpath(a.folder)
        m = FOLDER_RE.fullmatch(folder)
        pid = m.group(1) if m and tid is None else pid
        if m is None:
            raise Refused("the folder must be evidence/cs/<id>/<your login>-<n>/")
        out = judge(read_folder(a.root, folder), folder, a.author, tid)
        code = 0
    except Refused as e:
        out = {"verdict": "refused", "problem": pid, "reason": str(e)}
    except Exception as e:  # ours: a broken record, checker or catalogue
        out, code = {"verdict": "error", "problem": pid, "reason": f"our own check failed, not your files ({type(e).__name__}: {safe(e)}); tell the maintainers"}, 2
    if a.json:
        with open(a.json, "w", encoding="utf-8") as f:
            json.dump(out, f)
    head = {"accepted": "accepted: ", "refused": "refused: ", "error": "error: ", "held": HELD + " ("}[out["verdict"]]
    print(f"cs-check {pid}: {head}{safe(out['reason'], 900)}{')' if out['verdict'] == 'held' else ''}")
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
