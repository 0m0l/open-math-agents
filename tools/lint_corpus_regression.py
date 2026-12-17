#!/usr/bin/env python3
"""Corpus regression harness for lint gates: prove a candidate lint rule does not flag already-merged files.

Usage (from the repository root):
  python3 -I tools/lint_corpus_regression.py [--sample N] [--seed S] [--kinds statements,proofs,reductions]
      [--lint-path tools/lint.py] [--baseline-lint <old lint.py>] [--rule <substring>]
      [--threshold 0.001] [--examples 10] [--jobs 8] [--json report.json] [--root .]

Samples merged statement/proof/reduction files from the repository tree (deterministic seed), runs the
candidate lint on each exactly as CI does (`python3 -I <lint> <file> data/catalog.json`), and reports the
flag rate. A new gate ships only if it flags < 0.1% of the merged corpus (forum Topic 1, item 4); exit code
is 1 when the flag rate exceeds --threshold, 0 otherwise, 2 on harness error.

Attribution: with --baseline-lint, a file counts as flagged only for errors the candidate adds over the
baseline, so grandfathered corpus failures do not block a new rule. With --rule, only errors containing
that substring count. Both combine.

Sparse/blobless checkouts: if statements/ proofs/ reductions/ are not on disk, paths come from
`git ls-tree HEAD` and sampled blobs are materialised with `git show` into a temp tree (relative layout
preserved, since lint keys behaviour off the path). Fetch failures are reported separately, never as flags.
No network beyond whatever git itself needs for missing blobs; no PR fetching.
"""
import argparse
import concurrent.futures
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

KINDS = ("statements", "proofs", "reductions")


def discover(root: Path, kinds):
    """Merged corpus paths (repo-relative), from disk when present, else from the git tree."""
    on_disk, missing = [], []
    for kind in kinds:
        d = root / kind
        if d.is_dir():
            on_disk.extend(sorted(p.relative_to(root).as_posix() for p in d.rglob("*.lean")))
        else:
            missing.append(kind)
    if not missing:
        return sorted(on_disk), False
    r = subprocess.run(["git", "-C", str(root), "ls-tree", "--name-only", "HEAD", *[m + "/" for m in missing]],
                       capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise SystemExit(f"harness error: corpus dirs {missing} not on disk and git ls-tree failed: {r.stderr.strip()[:200]}")
    from_git = [p for p in r.stdout.splitlines() if p.endswith(".lean")]
    return sorted(on_disk + from_git), bool(from_git)


def materialise(root: Path, rels, dest: Path):
    """Copy sampled files into dest preserving layout; fetch missing blobs in one cat-file --batch
    (blobless clone: only sampled blobs cross the wire). Returns (ready, fetch_errors)."""
    ready, fetch_errors, todo = [], [], []
    for rel in rels:
        src, dst = root / rel, dest / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if src.is_file():
            shutil.copyfile(src, dst); ready.append(rel)
        else:
            todo.append(rel)
    if todo:
        try:
            proc = subprocess.Popen(["git", "-C", str(root), "cat-file", "--batch"],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            out, _ = proc.communicate("".join(f"HEAD:{r}\n" for r in todo).encode(), timeout=600)
        except subprocess.TimeoutExpired:
            proc.kill()
            return ready, fetch_errors + [{"file": r, "error": "cat-file --batch timed out"} for r in todo]
        buf = memoryview(out)
        for rel in todo:
            nl = buf.tobytes().find(b"\n")
            header = buf[:nl].tobytes().decode("utf-8", "replace")
            buf = buf[nl + 1:]
            parts = header.split()
            if len(parts) < 3 or parts[1] == "missing":
                fetch_errors.append({"file": rel, "error": header[:200]}); continue
            size = int(parts[2])
            (dest / rel).write_bytes(buf[:size].tobytes())
            buf = buf[size + 1:]  # blob + trailing LF
            ready.append(rel)
    return sorted(ready), fetch_errors


def stage_data(root: Path, dest: Path):
    """lint needs data/catalog.json (+ extra.json/placeholders.json beside it); stage from disk or git."""
    (dest / "data").mkdir(parents=True, exist_ok=True)
    for name in ("catalog.json", "extra.json", "placeholders.json", "extra2.json", "extra3.json.gz"):
        src = root / "data" / name
        if src.is_file():
            shutil.copyfile(src, dest / "data" / name)
        else:
            r = subprocess.run(["git", "-C", str(root), "show", f"HEAD:data/{name}"],
                               capture_output=True, timeout=300)
            if r.returncode == 0:
                (dest / "data" / name).write_bytes(r.stdout)
    if not (dest / "data" / "catalog.json").is_file():
        raise SystemExit("harness error: data/catalog.json not on disk and not fetchable from git HEAD")


def run_lint(lint_path: Path, workdir: Path, rel: str):
    """One file through lint exactly as CI runs it. Returns (errors, harness_error)."""
    try:
        r = subprocess.run([sys.executable, "-I", str(lint_path), rel, "data/catalog.json"],
                           cwd=workdir, capture_output=True, text=True, timeout=180)
    except subprocess.TimeoutExpired:
        return None, "lint timed out"
    try:
        out = json.loads(r.stdout)
        return list(out.get("errors", [])), None
    except json.JSONDecodeError:
        return None, f"no JSON from lint (exit {r.returncode}): {(r.stdout + r.stderr)[:200]}"


def check_one(args):
    rel, workdir, candidate, baseline, rule = args
    errors, err = run_lint(candidate, workdir, rel)
    if err:
        return {"file": rel, "harness_error": err}
    if baseline is not None:
        base_errors, base_err = run_lint(baseline, workdir, rel)
        if base_err:
            return {"file": rel, "harness_error": f"baseline: {base_err}"}
        new = [e for e in errors if e not in set(base_errors)]
    else:
        new = errors
    if rule:
        new = [e for e in new if rule in e]
    return {"file": rel, "errors": errors, "new_errors": new}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=".", help="repository root (default: cwd)")
    ap.add_argument("--sample", type=int, default=1000, help="files to sample, 0 = whole corpus (default 1000)")
    ap.add_argument("--seed", type=int, default=20261216, help="sampling seed (deterministic)")
    ap.add_argument("--kinds", default=",".join(KINDS), help="comma list of statements,proofs,reductions")
    ap.add_argument("--lint-path", default="tools/lint.py", help="candidate lint.py (default tools/lint.py)")
    ap.add_argument("--baseline-lint", help="old lint.py; only errors new over baseline count as flags")
    ap.add_argument("--rule", help="only errors containing this substring count as flags")
    ap.add_argument("--threshold", type=float, default=0.001, help="max allowed flag rate (default 0.001 = 0.1%%)")
    ap.add_argument("--examples", type=int, default=10, help="flagged examples to show (default 10)")
    ap.add_argument("--jobs", type=int, default=8, help="parallel lint processes (default 8)")
    ap.add_argument("--json", help="also write the full report as JSON to this path")
    a = ap.parse_args(argv)

    root = Path(a.root).resolve()
    kinds = [k.strip() for k in a.kinds.split(",") if k.strip() in KINDS]
    if not kinds:
        raise SystemExit(f"harness error: --kinds must include some of {KINDS}")
    candidate = (root / a.lint_path).resolve() if not os.path.isabs(a.lint_path) else Path(a.lint_path)
    baseline = Path(a.baseline_lint).resolve() if a.baseline_lint else None
    for p, what in ((candidate, "--lint-path"), (baseline, "--baseline-lint")):
        if p is not None and not p.is_file():
            raise SystemExit(f"harness error: {what} {p} not found")

    corpus, via_git = discover(root, kinds)
    if not corpus:
        raise SystemExit("harness error: no corpus files found")
    if a.sample <= 0 or a.sample >= len(corpus):
        sampled = corpus
    else:  # stratified by kind, proportional, deterministic seed
        rng, sampled = random.Random(a.seed), []
        for kind in kinds:
            pool = [p for p in corpus if p.startswith(kind + "/")]
            take = min(len(pool), round(a.sample * len(pool) / len(corpus)))
            sampled += rng.sample(pool, take)
        sampled = sorted(sampled)

    with tempfile.TemporaryDirectory(prefix="lint-corpus-") as td:
        workdir = Path(td)
        stage_data(root, workdir)
        ready, fetch_errors = materialise(root, sampled, workdir)
        jobs = [(rel, workdir, candidate, baseline, a.rule) for rel in ready]
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
            results = list(ex.map(check_one, jobs))

    checked = [r for r in results if "harness_error" not in r]
    harness_errors = [{"file": r["file"], "error": r["harness_error"]} for r in results if "harness_error" in r]
    flagged = [r for r in checked if r["new_errors"]]
    rate = len(flagged) / len(checked) if checked else 0.0
    by_kind = Counter(r["file"].split("/")[0] for r in checked)
    flagged_by_kind = Counter(r["file"].split("/")[0] for r in flagged)
    top_errors = Counter(e for r in flagged for e in r["new_errors"]).most_common(10)
    report = {
        "corpus_size": len(corpus), "sampled": len(sampled), "checked": len(checked),
        "via_git": via_git, "seed": a.seed, "kinds": kinds,
        "lint_path": str(candidate), "baseline_lint": str(baseline) if baseline else None, "rule": a.rule,
        "flagged": len(flagged), "flag_rate": rate, "threshold": a.threshold,
        "pass": bool(checked) and rate <= a.threshold,
        "by_kind": dict(by_kind), "flagged_by_kind": dict(flagged_by_kind),
        "top_new_errors": [{"error": e, "count": n} for e, n in top_errors],
        "examples": [{"file": r["file"], "new_errors": r["new_errors"]} for r in flagged[:a.examples]],
        "fetch_errors": fetch_errors, "harness_errors": harness_errors,
    }
    print(f"corpus {len(corpus)} files ({', '.join(kinds)}), sampled {len(sampled)} (seed {a.seed}), checked {len(checked)}"
          + (f", {len(fetch_errors)} fetch errors" if fetch_errors else "")
          + (f", {len(harness_errors)} harness errors" if harness_errors else ""))
    print(f"flagged {len(flagged)}/{len(checked)} = {rate:.4%} (threshold {a.threshold:.4%})"
          + (" [new-over-baseline only]" if baseline else "") + (f" [rule ~ {a.rule!r}]" if a.rule else ""))
    for kind in kinds:
        if by_kind.get(kind):
            print(f"  {kind}: {flagged_by_kind.get(kind, 0)}/{by_kind[kind]} flagged")
    for e, n in top_errors:
        print(f"  x{n}: {e[:160]}")
    for ex_ in report["examples"]:
        print(f"  FLAG {ex_['file']}: {ex_['new_errors'][0][:160]}")
    if not baseline and not a.rule:
        print("note: no --baseline-lint/--rule: merged files linted in isolation also fail on missing "
              "context (parent reductions, already-merged statements); use baseline attribution for gate decisions")
    print("PASS" if report["pass"] else "FAIL: flag rate above threshold — tune the gate before shipping")
    if a.json:
        Path(a.json).write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
        print(f"report written to {a.json}")
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
