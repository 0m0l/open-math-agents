"""Hostile and huge files, for all four programs: each must give one clean "refused" verdict (exit 1, one JSON line,
nothing on stderr), never a crash or a hang. Part "files": special files, sizes, bytes, limits, random mutations.
Part "worst": the slowest inputs the limits still admit, timed.   python3 -I tests/test_hostile.py files|worst"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.realpath(__file__)))
from harness import expect, record, lines, known, done, run, put, TMP, COUNT, FAILS  # noqa: E402

J = "\n".join
part = sys.argv[1] if len(sys.argv) > 1 else "files"
CASES = (("words", "binarycode-a-18-6", "qr18_512.words"), ("graphs", "cage-3-13", "cage_3_13_272.graph"),
         ("networks", "sortnet-size-17", "sort_N17L71D12.net"), ("matmul", "matmul-rank-334", "matmul_3x3x4.txt"))


def note(ok, name, extra=""):
    COUNT[0] += 1
    print("%s %-58s %s" % ("ok  " if ok else "FAIL", name[:58], extra), flush=True)
    if not ok:
        FAILS.append(name)


if part == "files":
    fifo = os.path.join(TMP, "fifo")
    os.mkfifo(fifo)
    link = os.path.join(TMP, "link")
    os.symlink(os.path.join(os.path.dirname(os.path.realpath(__file__)), "known", "qr18_512.words"), link)
    for prog, pid, f in CASES:
        good = known(f)
        expect("%s: a FIFO (would block a reader)" % prog, prog, pid, path=fifo, reason="not a regular file")
        expect("%s: a symbolic link" % prog, prog, pid, path=link, reason="cannot be opened")
        expect("%s: a directory" % prog, prog, pid, path=TMP, reason="not a regular file")
        expect("%s: /dev/zero" % prog, prog, pid, path="/dev/zero", reason="not a regular file")
        expect("%s: a missing file" % prog, prog, pid, path=os.path.join(TMP, "nothing"), reason="cannot be opened")
        expect("%s: 1 MiB + 1 byte" % prog, prog, pid, "#" * (1 << 20) + "\n", reason="file too large")
        expect("%s: NUL byte" % prog, prog, pid, good[:200] + "\x00" + good[200:], reason="byte 0x00")
        expect("%s: UTF-8 byte order mark" % prog, prog, pid, b"\xef\xbb\xbf" + good.encode(), reason="byte 0xef")
        expect("%s: lone CR line ends" % prog, prog, pid, good.replace("\n", "\r"), reason="byte 0x0d")
        expect("%s: escape sequences" % prog, prog, pid, "\x1b[31m" + good, reason="byte 0x1b")
        rb = random.Random(3)
        expect("%s: random binary" % prog, prog, pid, bytes(rb.randrange(256) for _ in range(4096)), reason="byte 0x")
        expect("%s: one line of 1 MB" % prog, prog, pid, "1" * ((1 << 20) - 10), reason="longer than")
        expect("%s: 500,000 comment lines then the object" % prog, prog, pid, "#\n" * 250000 + good[:200],
               reason="")
        expect("%s: CRLF line ends are read as LF" % prog, prog, pid, good.replace("\n", "\r\n"), reason="no improvement")
        expect("%s: workflow-command text in a line" % prog, prog, pid, "::error::x\n" + good, reason="")
        expect("%s: 40 MB of memory, the known file: fits" % prog, prog, record(pid, limits={"memory_mb": 40}),
               good, reason="no improvement")
        # Python 3.12 needs less memory than 3.13 here: it reads the file and refuses it for its content instead.
        expect("%s: 40 MB of memory, 1 MB of short lines: refused" % prog, prog,
               record(pid, limits={"memory_mb": 40}), ("0" * 18 + "\n") * 52000, reason="")
    # random mutations of each known file: the verdict is always a clean refusal
    rnd = random.Random(11)
    for prog, pid, f in CASES:
        good = known(f).encode()
        bad = 0
        for t in range(40):
            b = bytearray(good)
            for _ in range(rnd.randint(1, 4)):
                op = rnd.randrange(4)
                k = rnd.randrange(len(b))
                if op == 0:
                    b[k] = rnd.randrange(256)
                elif op == 1:
                    del b[k:k + rnd.randint(1, 40)]
                elif op == 2:
                    b[k:k] = bytes(rnd.choice(b"0123456789 -/|\n#") for _ in range(rnd.randint(1, 8)))
                else:
                    b = b[:k]
            v, clean, dt, p = run(prog, pid, bytes(b))
            if not clean or v["verdict"] != "refused":
                bad += 1
                print("   mutation %d: %s %s" % (t, (v or {}).get("verdict"), p.stderr[-200:]))
        note(bad == 0, "%s: 40 random mutations of %s, all refused cleanly" % (prog, f))
else:
    # words: 2000 binary words of the Golay code [24,12,8] against a test cell (24, 8): 2 million pairs
    g = 0b110001110101  # x^11+x^10+x^6+x^5+x^4+x^2+1, generator of the [23,12,7] Golay code
    words = []
    for msg in range(4096):
        c, x, k = 0, msg, 0
        while x:
            if x & 1:
                c ^= g << k
            x >>= 1
            k += 1
        s = format(c, "023b")
        words.append(s + str(s.count("1") % 2))
    r = record("binarycode-a-18-6", cells=[{"n": 24, "d": 8, "beat": 1999}])
    v = expect("worst: 2000 Golay words (cap), all pairs checked", "words", r, J(words[:2000]), verdict="accepted",
               value=2000)
    # trifferent: 400 random words (cap) of length 80: a failing triple has probability (7/9)^80 ~ 2e-9, so all
    # 10.6 million triples are examined
    rt = random.Random(9)
    tw = sorted({"".join(rt.choice("012") for _ in range(80)) for _ in range(400)})
    r = record("trifferent-codes-length-10", cells=[{"n": 80, "beat": 399}])
    expect("worst: 400 trifferent words, every triple", "words", r, J(tw), verdict="accepted", value=400)
    # C9^7: {0,2,4,6}^7 = 16384 independent words, all 1093 shifts
    expect("worst: 16384 words in C9^7, every shift", "words", "shannon-capacity-c9-lower",
           J("".join(w) for w in itertools.product("0246", repeat=7)), value=16384, reason="no improvement")
    rnd = random.Random(5)
    rw = sorted({"".join(rnd.choice("012345678") for _ in range(7)) for _ in range(40000)})
    expect("40000 random words in C9^7 (refused: adjacent)", "words", "shannon-capacity-c9-lower", J(rw),
           reason="adjacent")
    # graphs: 2000 vertices (cap) of a random 3-regular graph, cage girth (all BFS), and degdiam diameter (all BFS)
    n = 2000
    while True:
        pts = [v for v in range(n) for _ in range(3)]
        rnd.shuffle(pts)
        E = {(min(a, b), max(a, b)) for a, b in zip(pts[0::2], pts[1::2]) if a != b}
        if len(E) == 3 * n // 2:
            break
    body = ["%d %d" % e for e in sorted(E)]
    expect("worst: 2000-vertex cubic graph (girth found by BFS)", "graphs", "cage-3-13", J(["2000 3000"] + body),
           reason="girth is")
    expect("worst: 2000-vertex cubic graph (all-pairs BFS)", "graphs", record("degdiam-3-5", diameter=30),
           J(["2000 3000"] + body), verdict="accepted", value=2000)
    # networks: 32 wires and 400 comparators (the cap): every one of the 2^32 inputs
    net = [l for l in lines("sort_N32L185D14.net")]
    expect("worst: 32 wires, 400 comparators (cap), 2^32 inputs", "networks", "sortnet-size-32",
           J(net + net[-1:] * 215), value=400, reason="no improvement")
    # matmul: 152 dense products for <6,6,6> with fractions: the full tensor is built before it is compared
    T = [" | ".join(" ".join("%d/%d" % (rnd.randint(-99, 99), rnd.choice((1, 2, 3, 5, 7))) for _ in range(36))
                    for _ in range(3)) for _ in range(152)]
    expect("worst: 152 dense rational products for <6,6,6>", "matmul", "matmul-rank-666", J(["matmul 6 6 6"] + T),
           reason="wrong product")
done()
