"""Small test harness: runs a checker exactly as CI would (python3 -I <program>.py <record> <file>) and compares the
verdict. Every run must print one JSON line, nothing on stderr, and exit 0 (accepted) or 1 (refused)."""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.realpath(__file__))
ROOT = os.path.dirname(HERE)
KNOWN = os.path.join(HERE, "known")
TMP = tempfile.mkdtemp(prefix="cschk-", dir=os.environ.get("CS_TEST_TMP"))
FAILS, COUNT = [], [0]


def record(pid, **change):
    r = json.load(open(os.path.join(ROOT, "records", pid + ".json")))
    for k, v in change.items():
        if k == "limits":
            r["limits"] = dict(r["limits"], **v)
        else:
            r[k] = v
    return r


def known(name):
    return open(os.path.join(KNOWN, name)).read()


def lines(name):
    return [l for l in known(name).splitlines() if l and not l.startswith("#")]


def put(data, name="answer.txt"):
    p = os.path.join(TMP, name)
    if os.path.lexists(p):
        os.remove(p)
    with open(p, "wb") as f:
        f.write(data.encode() if isinstance(data, str) else data)
    return p


def run(program, rec, data=None, path=None):
    """rec: a problem id or a record dict; data: file contents (str/bytes) or path: an existing path."""
    if isinstance(rec, str):
        rp = os.path.join(ROOT, "records", rec + ".json")
    else:
        rp = os.path.join(TMP, "record.json")
        json.dump(rec, open(rp, "w"))
    if path is None:
        path = put(data)
    t = time.time()
    p = subprocess.run([sys.executable, "-I", os.path.join(ROOT, program + ".py"), rp, path],
                       capture_output=True, text=True, timeout=600)
    dt = time.time() - t
    out = p.stdout.strip().splitlines()
    try:
        v = json.loads(out[0]) if len(out) == 1 else None
    except ValueError:
        v = None
    clean = v is not None and p.stderr == "" and p.returncode == {"accepted": 0, "refused": 1}.get(v.get("verdict"))
    return v, clean, dt, p


def expect(name, program, rec, data=None, path=None, verdict="refused", value=None, reason=None):
    """reason: a piece of text the reason must contain."""
    COUNT[0] += 1
    v, clean, dt, p = run(program, rec, data, path)
    ok = clean and v["verdict"] == verdict and (value is None or v.get("value") == value) \
        and (reason is None or reason in v.get("reason", ""))
    line = "%s %-58s %5.2fs  %s" % ("ok  " if ok else "FAIL", name[:58], dt,
                                    (v or {}).get("reason", "")[:110] if v else "exit %s stderr %s stdout %s"
                                    % (p.returncode, p.stderr[-300:], p.stdout[-200:]))
    print(line, flush=True)
    if not ok:
        FAILS.append(name)
    return v


def done():
    shutil.rmtree(TMP, ignore_errors=True)
    print("%d checks, %d failed%s" % (COUNT[0], len(FAILS), (": " + ", ".join(FAILS)) if FAILS else ""))
    sys.exit(1 if FAILS else 0)
