#!/usr/bin/env python3
"""A stand-in for tools/writer_admission.py's lane commands (offer-lane, wait: track A's CLI, PHASEB-RECONCILE.md) and
for the one publisher behind them (track B), for testing the [batch] and [site] lanes (tools/batch_pr.sh,
tools/site_batch.sh under .github/publisher-lanes). Run as PUBLISHER_CLI="python3 -I tests/publisher_stub.py".

State in the directory $PUB:
  offer_answer   what offer-lane prints (default acknowledged); offers.log: every offer (its request, lane, key, head, at)
  rows.json      the rows offered, by "<lane> <key> <head>"; others.json: rows of other lanes seeded by a test
                 ([{lane, key, head, at, files: [{path, content}], message}]) for the cross-lane order
  answers        what each wait does, one line per wait, consumed in order (no line left: timeout):
                   publish            the publisher lands the row now (on origin's main as it is): a [batch] row as a
                                      two-parent commit (main, the batch head), a [site] row as ONE single-parent commit
                   aggregate c1 c2    a [site] row landed in one commit with other claims' (subject "(claims c1 c2 <its own>)")
                   check              each file re-validated at current main: one already there returns the row whole
                   intrude <p> <c>    another writer lands <p> (content <c>) first, then as check
                   switchoff <answer> .github/publisher-lanes turned off on main first (a commit of its own), then <answer>
                   order              same-path order across lanes by filing time: rows (this one and others.json) filed
                                      earlier for one of its paths land first, and this row is returned; else it lands
                   anything else      printed as it is (merged <sha>; [site], round 12: merged <seq>=<sha>|<seq>=
                                      returned:<reason> ...; returned <reason>, timeout, garbage)
  no_journal     (a file) a landing is NOT named in the publisher's journal (refs/heads/merger-writer-receipts)
  the store's record of landings (035 publisher_landings, round 6): every [batch]/[site] commit the stub landed
  (published.log) or answered "merged <commit>" for is confirmed, unless listed in unconfirmed (one commit per line:
  staged, its confirm() not run yet: publisher-landings says staged, settle-items answers none); not_in_store (a file):
  the store names no landing at all; store_028 (a file): a store without 035 ("store 028"); store_down (a file): the
  store not reachable (publisher-landings and settle-items fail); store_unknown (a file): 035's tables without
  schema_version 035 rev >= 7 ("store unknown"). landings.log: one line per publisher-landings call answered, the
  commits it asked about; store-calls.log: every publisher-landings / settle / settle-items call, a failing one too
  waits.log      every wait; settles.log: every settled file "<lane> <commit> <path>"; finals.log: every file finalized
                 (finalize-items: its credit recorded at the site too); published.log: "<lane> <key> <commit>" for every row the stub landed
  site-offered   the receipts of [site] rows offered under another claim, neither returned nor landed by the stub
                 (as 035's review rows not decided yet), then the line done; site-offered.log: one line per ask;
                 site_offered_blind: the next <n> asks answered with none (done only)
  admission      what the admission command prints (default open; the site gate's workers ask before every claim);
                 admission.log: one line per ask
  no_trailer     (a file) the stub's landings carry no "Published-by" line (round 7: such a landing is a lane's own
                 for the lanes, decided locally: no publisher landing without the line exists)
Needs WS (the lane's checkout: its objects) and PUB_ORIGIN (the bare origin)."""
import json, os, subprocess, sys

P = os.environ["PUB"]
WS = os.environ.get("WS", "")
ORIGIN = os.environ.get("PUB_ORIGIN", "")
BOT = {"GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
       "GIT_COMMITTER_NAME": "github-actions[bot]", "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"}


def path(name): return os.path.join(P, name)
def read(name, default=""):
    try:
        with open(path(name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def append(name, line):
    with open(path(name), "a", encoding="utf-8") as f: f.write(line + "\n")
def rows():
    return json.loads(read("rows.json", "{}"))


PUBLISHED_BY = "Published-by: oma-sole-publisher"   # tools/writer_publish.py PUBLISHED_BY
def TRAILER(): return "" if os.path.exists(path("no_trailer")) else PUBLISHED_BY + "\n"
REPO = [WS]   # where publish() builds: the lane's checkout, or ("publish elsewhere") a mirror of its own


def git(*a, inp=None, env=None):
    if not REPO[0] or not ORIGIN:   # (never the current directory's repository, nor its remote)
        sys.exit("publisher stub: WS and PUB_ORIGIN must be set")
    e = dict(os.environ, **(env or {}))
    return subprocess.run(["git", "-C", REPO[0], *a], check=True, capture_output=True, text=True, input=inp, env=e).stdout.strip()


def main_now():
    git("fetch", "-q", "--no-tags", "origin" if REPO[0] == WS else ORIGIN, "+refs/heads/main:refs/pub/main")
    return git("rev-parse", "refs/pub/main")


def on_main(base, p):
    return subprocess.run(["git", "-C", WS, "cat-file", "-e", f"{base}:{p}"], capture_output=True).returncode == 0


def publish(row, claims=None):
    base = main_now()
    idx = path("index")
    env = {"GIT_INDEX_FILE": idx}
    if os.path.exists(idx): os.remove(idx)
    git("read-tree", base, env=env)
    for f in row["files"]:
        blob = f.get("blob") or git("hash-object", "-w", "--stdin", inp=f["content"])
        git("update-index", "--add", "--cacheinfo", f"100644,{blob},{f['path']}", env=env)
    tree = git("write-tree", env=env)
    if row["lane"] == "site":
        cl = (claims or []) + [row["key_claim"]]
        subject = f"[site] {len(row['files'])} files (claim {cl[0]})" if len(cl) == 1 else f"[site] {len(row['files'])} files (claims {' '.join(cl)})"
        body = [l for l in row["message"].splitlines() if l.startswith(("Receipt: ", "Submitted-by: "))]
        msg = subject + "\n\n" + "\n".join(body) + "\n" + TRAILER()
        c = git("commit-tree", tree, "-p", base, "-m", msg, env=BOT)
    else:
        # (as tools/writer_publish.py lane_commit: the lane's message, then the publisher's own line)
        c = git("commit-tree", tree, "-p", base, *sum((["-p", p] for p in row["parents"]), []), "-m",
                row["message"].rstrip("\n") + "\n" + TRAILER(), env=BOT)
    remote = "origin" if REPO[0] == WS else ORIGIN
    refs = [f"{c}:refs/heads/main"]
    if row["lane"] in ("batch", "site") and not os.path.exists(path("no_journal")):
        # (as the real publisher: its journal, refs/heads/merger-writer-receipts, names the landing commit in the same
        # atomic push; the lanes' sweeps read it as the durable record that the commit is the publisher's)
        prev = subprocess.run(["git", "-C", REPO[0], "ls-remote", "--refs", remote, "refs/heads/merger-writer-receipts"],
                              capture_output=True, text=True).stdout.split()
        if prev:
            git("fetch", "-q", "--no-tags", remote, "+refs/heads/merger-writer-receipts:refs/pub/journal")
        empty = git("hash-object", "-t", "tree", "-w", "--stdin", inp="")
        j = git("commit-tree", empty, *(["-p", prev[0]] if prev else []), "-m", f"Merger lane receipt\n\nLanded: {c}\n",
                env=BOT)
        refs.append(f"{j}:refs/heads/merger-writer-receipts")
    git("push", "-q", "--atomic", remote, *refs)
    append("published.log", f"{row['lane']} {row['key']} {c}")
    return c


def confirmed():
    """The store's confirmed landings: every lane row the stub landed, every commit it answered merged for."""
    if os.path.exists(path("not_in_store")): return set()
    out = {l.split()[2] for l in read("published.log").splitlines() if len(l.split()) == 3 and l.split()[0] in ("batch", "site")}
    out |= {l.strip() for l in read("answered.log").splitlines() if l.strip()}
    return out - staged()
def staged():
    if os.path.exists(path("not_in_store")): return set()
    return {l.strip() for l in read("unconfirmed").splitlines() if l.strip()}


def merged(row, c):
    """The wait's answer for a row the stub landed in c: [batch] "merged <c>"; a [site] set (round 12, 035 outcome()):
    one "<seq>=<c>" token per receipt of the set."""
    if row["lane"] != "site": return f"merged {c}"
    return "merged " + " ".join(f"{r['seq']}={c}" for r in sorted(row["receipts"], key=lambda r: int(r["seq"])))


def mark_returned(lane, key, head):
    rs = rows(); rs[f"{lane} {key} {head}"]["returned"] = True
    with open(path("rows.json"), "w", encoding="utf-8") as f: json.dump(rs, f)


def main():
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == "offer-lane":
        lane, key, head, at, req = a
        r = json.load(open(req, encoding="utf-8"))
        # (the real contract: the request must pass tools/writer_admission.py's lane_request, and the row the store
        # would hold must be one tools/writer_publish.py can land (lane_problem); else the real CLI or publisher refuses)
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
        import writer_admission, writer_publish
        try:
            item = writer_admission.lane_request(lane, key, head, at, json.loads(json.dumps(r)))
        except ValueError as e:
            sys.exit(f"publisher stub: the real offer-lane refuses this request ({e})")
        # (round 11: a [site] request is stored as one row per receipt file, writer_admission.site_rows)
        try:
            stored = writer_admission.site_rows(item) if lane == "site" else [item]
        except ValueError as e:
            sys.exit(f"publisher stub: the real offer-lane refuses this request ({e})")
        problem = next(filter(None, (writer_publish.lane_problem(dict(row, id=1)) for row in stored)), None)
        if problem:
            sys.exit(f"publisher stub: the real publisher would return this row ({problem})")
        r.update(lane=lane, key=key, head=head, at=at, key_claim=key)
        append("offers.log", json.dumps(r))
        ans = read("offer_answer").strip() or "acknowledged"
        if ans in ("acknowledged", "conflict", "merged"):
            # (the first offer of a key stands, as the store's unique key; a row returned is replaced by a new offer)
            rs = rows(); k = f"{lane} {key} {head}"
            if k not in rs or rs[k].get("returned"): rs[k] = r
            with open(path("rows.json"), "w", encoding="utf-8") as f: json.dump(rs, f)
        print(ans)
        return
    if cmd == "site-offered":   # (035 review, lane site, disposition null: the receipts offered under another claim
        # and not decided yet, by receipt number, path and blob, never by claim; site-offered.log: one line per ask)
        claim, = a
        asked = [tuple(l.split()) for l in sys.stdin.read().splitlines() if l.strip()]
        os.makedirs(P, exist_ok=True); append("site-offered.log", f"{claim} " + " ".join(q[0] for q in asked))
        if os.path.exists(path("store_down")):
            sys.exit(1)
        blind = read("site_offered_blind").strip()   # (a test's: the next <n> asks answered with none)
        if blind.isdigit() and int(blind) > 0:
            with open(path("site_offered_blind"), "w", encoding="utf-8") as f: f.write(f"{int(blind) - 1}\n")
            print("done")
            return
        done = {l.split()[1] for l in read("published.log").splitlines() if len(l.split()) == 3 and l.split()[0] == "site"}
        held = {(str(r.get("seq")), r.get("path"), r.get("blob")) for row in rows().values()
                if row.get("lane") == "site" and row.get("key") != claim and not row.get("returned") and row.get("key") not in done
                for r in row.get("receipts", [])}
        for q in asked:
            if q in held: print(q[0])
        print("done")   # (as writer_admission.py: the answer always ends with done, round 6)
        return
    if cmd == "admission":   # (035 publisher.admit_until: open unless the file admission says otherwise; store_down fails)
        os.makedirs(P, exist_ok=True); append("admission.log", "admission")
        if os.path.exists(path("store_down")):
            sys.exit(1)
        print(read("admission").strip() or "open")
        return
    if cmd == "wait":
        lane, key, head, _t = a
        append("waits.log", f"{lane} {key} {head}")
        lines = read("answers").splitlines()
        ans = lines[0] if lines else ""
        with open(path("answers"), "w", encoding="utf-8") as f: f.write("".join(l + "\n" for l in lines[1:]))
        row = rows().get(f"{lane} {key} {head}")
        if ans == "publish":
            print(merged(row, publish(row))); return
        if ans == "publish elsewhere":   # (as the real publisher: built in a clone of its own, so the lane has none of it)
            mirror = path("elsewhere.git")
            if os.path.isdir(mirror): subprocess.run(["rm", "-rf", mirror], check=True)
            subprocess.run(["git", "clone", "-q", "--mirror", ORIGIN, mirror], check=True, capture_output=True)
            REPO[0] = mirror
            print(merged(row, publish(row))); return
        if ans.startswith("aggregate"):
            print(merged(row, publish(row, ans.split()[1:]))); return
        if ans.startswith("intrude "):   # another writer's commit lands <path> first, then the row is checked as "check"
            _, p, content = ans.split(" ", 2)
            publish({"lane": "pr", "key": "intruder", "parents": [], "files": [{"path": p, "content": content}], "message": f"{p} (#99)"})
            ans = "check"
        if ans == "check":
            base = main_now()
            bad = [f["path"] for f in row["files"] if on_main(base, f["path"])]
            if bad: mark_returned(lane, key, head); print(f"returned inputs: {bad[0]} is on main")
            else: print(merged(row, publish(row)))
            return
        if ans == "order":
            others = json.loads(read("others.json", "[]"))
            mine = {f["path"] for f in row["files"]}
            earlier = [o for o in others if o["at"] < row["at"] and mine & {f["path"] for f in o["files"]} and not o.get("done")]
            if earlier:
                for o in sorted(earlier, key=lambda o: o["at"]):
                    publish(o); o["done"] = True
                with open(path("others.json"), "w", encoding="utf-8") as f: json.dump(others, f)
                mark_returned(lane, key, head)
                print(f"returned filed later than {earlier[0]['lane']} {earlier[0]['key']} on {sorted(mine & {f['path'] for f in earlier[0]['files']})[0]}")
                return
            print(merged(row, publish(row)))
            later = [o for o in others if mine & {f["path"] for f in o["files"]} and not o.get("done")]
            for o in later: o["done"] = "returned"
            with open(path("others.json"), "w", encoding="utf-8") as f: json.dump(others, f)
            return
        if ans.startswith("switchoff "):   # .github/publisher-lanes turned off on main (another commit), then this answer
            _, ans = ans.split(" ", 1)
            publish({"lane": "pr", "key": "switch", "parents": [], "message": "lanes off (#98)",
                     "files": [{"path": ".github/publisher-lanes", "content": "off 4102444800\n"}]})
            if ans == "publish":   # (a row still queued lands after the switch went off: the publisher's all the same)
                print(merged(row, publish(row))); return
        if ans.startswith("returned"): mark_returned(lane, key, head)
        if ans.startswith("merged "):   # (a [site] set: every commit that landed one of its receipts, "<seq>=<commit>")
            for c in ans.split()[1:]:
                c = c.split("=", 1)[-1]
                if len(c) == 40: append("answered.log", c)
        if not ans:   # (the real wait blocks up to its timeout: a second here)
            import time; time.sleep(min(float(_t), 1.0))
        print(ans or "timeout")
        return
    if cmd in ("publisher-landings", "settle", "settle-items", "finalize-items"):   # (every call to the store, a failing one too)
        append("store-calls.log", cmd)
    if cmd in ("publisher-landings", "settle", "settle-items", "finalize-items") and os.path.exists(path("store_down")):
        sys.exit("publisher stub: the store cannot be reached")
    if cmd == "publisher-landings":   # (035 publisher_landings: the store's record, never a GitHub read)
        asked = sorted({l.strip() for l in sys.stdin.read().splitlines() if l.strip()})
        append("landings.log", " ".join(asked))
        if os.path.exists(path("store_028")):
            print("store 028"); return
        if os.path.exists(path("store_unknown")):   # (035's tables, not named 035 rev >= 7: an earlier 035)
            print("store unknown"); return
        print("store 035")
        ok, st = confirmed(), staged()
        for c in asked:
            if c in ok: print(c, "confirmed")
            elif c in st: print(c, "staged")
        return
    if cmd in ("settle", "settle-items", "finalize-items") and os.path.exists(path("store_028")):
        sys.exit("publisher stub: a 028 store has no settle_lane_items")
    if cmd in ("settle", "settle-items") and os.path.exists(path("settle_fail")):
        sys.exit("publisher stub: the store cannot be reached")   # (a test's: settle fails)
    if cmd == "settle":   # (the whole row at once: the lanes no longer ask for it)
        append("settles.log", " ".join(a))
        print("settled")
        return
    if cmd == "finalize-items" and os.path.exists(path("finalize_fail")):
        sys.exit("publisher stub: the store cannot be reached")   # (a test's: finalize fails)
    if cmd in ("settle-items", "finalize-items"):   # (the files the lane credited: "<commit> <key> <path>" per file, as
        # the real CLI takes (round 12: key the [batch] PR, the [site] receipt number); finalize-items: their credit
        # recorded at the site too, finals.log). settles.log / finals.log: "<lane> <commit> <path>" per file
        final = cmd == "finalize-items"
        lane, commit, *rest = a
        triples = [line.split() for line in sys.stdin.read().splitlines() if line.strip()] if commit == "-" and not rest \
            else [[commit, rest[0], p] for p in rest[1:]]
        if any(len(t) != 3 or not t[1].isdigit() for t in triples):
            sys.exit("publisher stub: settle-items takes <commit> <key> <path> (round 12)")
        # (as settle_lane_items: a commit the store holds no confirmed credit for answers none, and nothing is settled)
        ok, answers = confirmed(), {}
        for c, k, p in triples:
            if c in ok:
                append("finals.log" if final else "settles.log", f"{lane} {c} {p}")
                answers[(c, k)] = "final" if final else "settled"
            else:
                answers.setdefault((c, k), "none")
        if commit == "-" and not rest:
            for c, k in dict.fromkeys((c, k) for c, k, _ in triples): print(c, k, answers[(c, k)])
        else:
            print(answers.get((commit, rest[0]), "none"))
        return
    sys.exit(f"publisher stub: unknown command {cmd}")


if __name__ == "__main__":
    main()
