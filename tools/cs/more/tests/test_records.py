"""These records against the site's statements: each record's statement_sha256 must match the page's statement
(content/cs/problems.json), and each number the checker compares with must appear in that statement or title (for the record, the record or the
first value that beats it).
    python3 -I tests/test_records.py <path to content/cs/problems.json>"""
import hashlib, json, os, re, sys
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
OFF = json.load(open(os.path.join(os.path.dirname(H), "on.json"), encoding="utf-8"))["off"]
site = {p["id"]: p for p in json.load(open(sys.argv[1], encoding="utf-8"))["problems"]}
ok = bad = 0
for f in sorted(os.listdir(os.path.join(H, "records"))):
    r = json.load(open(os.path.join(H, "records", f)))
    if r["id"] in OFF and r["id"] not in site:
        print("ok   %-40s not in the list, judges no answer" % r["id"])
        ok += 1
        continue
    p = site.get(r["id"])
    errs = []
    if p is None:
        errs.append("no page")
    else:
        st = p["statement"]
        if hashlib.sha256(st.encode("utf-8")).hexdigest() != r["statement_sha256"]:
            errs.append("statement changed")
        if p.get("check") != "file":
            errs.append("page check is %r, not file" % p.get("check"))
        sup = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹₀₁₂₃₄₅₆₇₈₉", "01234567890123456789")
        nums = set(re.findall(r"\d+", (p["title"] + " " + st).replace(",", "").translate(sup)))
        want = [r.get("record"), r.get("n"), r.get("k"), r.get("order"), r.get("symbols"), r.get("vars")]
        want += list((r.get("general") or {}).values()) + list((r.get("balanced") or {}).values())
        want += list((r.get("cells") or {}).values()) + [int(k) for k in (r.get("cells") or {})][:2] + (r.get("orders") or [])
        for v in want:
            # the record itself, or the first value that beats it (statements often say "at least 51")
            beat = None if v is None else v + 1 if r.get("direction") == "above" else v - 1
            if v is not None and str(v) not in nums and not (v == r.get("record") and str(beat) in nums):
                errs.append("number %s not in the statement" % v)
    print("%-4s %-40s %s" % ("ok" if not errs else "FAIL", r["id"], "; ".join(errs)))
    ok += not errs
    bad += bool(errs)
print("test_records: %d passed, %d failed" % (ok, bad))
sys.exit(1 if bad else 0)
