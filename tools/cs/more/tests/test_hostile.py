"""Hostile and broken files for the five programs: every one must end in a clean verdict (exit 0 or 1 with one
line of JSON), never exit 2, a crash or a hang.  python3 -I tests/test_hostile.py"""
import json, os, random, subprocess, sys, tempfile
H = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
T = tempfile.mkdtemp()
ok = bad = 0
REC = {"lincodes": "lincode-q2-37-15", "qcodes": "qcode-24-12", "sequences": "perm-supersequence-11",
       "boolfn": "aes-sbox-and-count", "chains": "baker-matrices-k11"}
GOOD = {
    "lincodes": "code 2 37 15\n" + "".join(("0" * i + "1" + "0" * (14 - i)) + format((i * 2654435761) % (1 << 22), "022b") + "\n" for i in range(15)),
    "qcodes": "stabilizer 24 12\n" + "".join("I" * (4 * b) + P * 4 + "I" * (20 - 4 * b) + "\n" for b in range(6) for P in "XZ"),
    "sequences": " ".join(" ".join(str(x) for x in range(1, 12)) for _ in range(11)) + "\n",
    "boolfn": "a = x0 AND x1\nb = a XOR x2\noutput a b x2 x3 x4 x5 x6 x7\n",
    "chains": "step 2 2\n1 0\n0 1\n1 12\n11 1\n",
}


def run(prog, path):
    global ok, bad
    try:
        p = subprocess.run([sys.executable, "-I", os.path.join(H, prog + ".py"), os.path.join(H, "records", REC[prog] + ".json"), path],
                           capture_output=True, text=True, timeout=300)
        o = json.loads(p.stdout)
        good = p.returncode in (0, 1) and o["verdict"] in ("accepted", "refused") and p.stdout.count("\n") == 1
    except Exception as e:
        good, o = False, {"reason": repr(e)}
    ok += good
    bad += not good
    if not good:
        print("FAIL", prog, path, o)
    return o


def put(name, data):
    f = os.path.join(T, name)
    open(f, "wb").write(data)
    return f


os.mkfifo(os.path.join(T, "fifo"))
os.symlink("/etc/passwd", os.path.join(T, "link"))
os.mkdir(os.path.join(T, "dir"))
cases = [os.path.join(T, x) for x in ("fifo", "link", "dir", "missing")] + ["/dev/zero"]
cases += [put("big", b"0" * ((1 << 20) + 1)), put("empty", b""), put("nul", b"code\x00 2\n"), put("bom", b"\xef\xbb\xbfcode 2 37 15\n"),
          put("cr", b"code 2 37 15\r0\r"), put("esc", b"\x1b[31mcode\n"), put("rand", bytes(random.Random(1).randrange(256) for _ in range(5000))),
          put("long", b"1" * 2000000), put("comments", b"#\n" * 250000), put("digits", ("9" * 300 + "\n").encode())]
for prog in REC:
    for c in cases:
        run(prog, c)
    base = GOOD[prog]
    o = run(prog, put("good", base.encode()))
    print("%-10s base file: %s %s" % (prog, o.get("verdict"), o.get("reason", "")[:80]))
    rnd = random.Random(prog)
    for i in range(40):
        s = list(base)
        for _ in range(rnd.randint(1, 4)):
            j = rnd.randrange(len(s))
            op = rnd.randrange(4)
            if op == 0:
                s[j] = rnd.choice("0123456789 -/XYZIabc\n#")
            elif op == 1:
                del s[j]
            elif op == 2:
                s.insert(j, rnd.choice("0123456789 \n-"))
            else:
                s[j:j] = s[j:j + rnd.randint(1, 30)]
        run(prog, put("mut", "".join(s).encode()))
print("test_hostile: %d clean, %d not clean" % (ok, bad))
sys.exit(1 if bad else 0)
