#!/usr/bin/env bash
# .github/read_tree.sh against a local repository, through a Git and a REST API that refuse reads as GitHub does (HTTP 429),
# and test.yml, which uses it: one shared read, no other checkout, no job with more rights.
# Offline, a few seconds. Needs git, python3 with PyYAML (both on GitHub's runners).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); script=$here/.github/read_tree.sh
T=$(mktemp -d); trap 'rm -rf "${T:?}"' EXIT
fail() { echo "FAIL $*"; [[ ! -s $T/out ]] || sed 's/^/  | /' "$T/out"; exit 1; }
real=$(command -v git)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

# A pull request's merge: main, the pull request's commit, their merge.
"$real" init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p proofs/a statements reductions tools .github content/proposals
echo p > proofs/a/p.lean; echo s > statements/s.lean; echo r > reductions/r.lean; echo x > proofs/x.py
mkdir -p content/physics/problems evidence/physics/p/a-1 evidence/other lib; echo c > content/physics/problems/p.json; echo o > content/o.json
ln -s t.sh tools/link; echo q > 'tools/a "b\c'; echo e > evidence/physics/p/a-1/run.py; echo n > evidence/other/n; echo l > lib/l.ts; echo t > tools/t.sh; chmod +x tools/t.sh; echo env > .env.example; echo w > .github/w.yml; echo é > "tools/é.txt"
"$real" add -A; "$real" commit -qm main; base=$("$real" rev-parse HEAD)
export GIT_AUTHOR_DATE="1797900000 +0530"   # (the REST API gives no time zone)
"$real" checkout -q -b pr; echo '{}' > content/proposals/new-one.json; "$real" add -A; "$real" commit -qm pr; prh=$("$real" rev-parse HEAD)
"$real" checkout -q main; "$real" merge -q --no-ff -m merge pr
# (signed, as GitHub signs the merges that it tests)
merge=$("$real" cat-file commit HEAD | sed '0,/^$/s/^$/gpgsig -----BEGIN PGP SIGNATURE-----\n \n abc\n -----END PGP SIGNATURE-----\n \n/' | "$real" hash-object -t commit -w --stdin)
"$real" reset -q --hard "$merge"
mkdir -p "$T/srv/o"; "$real" clone -q --bare "$T/seed" "$T/srv/o/r"
"$real" -C "$T/srv/o/r" config uploadpack.allowFilter true
"$real" -C "$T/srv/o/r" config uploadpack.allowAnySHA1InWant true

# git: counts each fetch and refuses the first $REFUSE of them; sleep: notes the wait. A lazy fetch would be counted too.
mkdir "$T/bin"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$T/fetches"
  if (( \$(wc -l < "$T/fetches") <= \${REFUSE:-0} )); then
    echo "\${REFUSAL:-error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429}" >&2; exit 128
  fi
fi
exec "$real" "\$@"
EOF
printf '#!/usr/bin/env bash\necho "$1" >> "%s/waits"\n' "$T" > "$T/bin/sleep"
# curl: GitHub's REST API, from the same repository. ARCHIVE, TREES: 429, or for the archive what is wrong with it.
cat > "$T/bin/curl" <<EOF
#!/usr/bin/env bash
grep -qx 'header = "Authorization: Bearer secret-token-of-the-job"' || exit 9
echo "\$*" >> "$T/calls"
exec python3 -I "$T/api.py" "$real" "$T/srv/o/r" "\${ARCHIVE:-}" "\${TREES:-}" "\${@: -1}"
EOF
cat > "$T/api.py" <<'EOF'
import gzip, io, json, subprocess, sys, tarfile, time
git, repo, archive, trees, url = sys.argv[1:]
run = lambda *a: subprocess.run([git, "-C", repo, *a], check=True, capture_output=True).stdout
def refuse(status=429): sys.exit("curl: (22) The requested URL returned error: %d" % status)
base, _, oid = url.rpartition("/")
if base == "https://api.invalid/repos/o/r/git/commits":
    head, body = run("cat-file", "commit", oid).decode().split("\n\n", 1); j = {"sha": oid, "parents": []}; keep, sig = [], []
    for line in head.split("\n"):
        k, _, v = line.partition(" ")
        if k in ("gpgsig", ""): sig.append(v); continue
        keep.append(line)
        if k == "tree": j["tree"] = {"sha": v}
        elif k == "parent": j["parents"].append({"sha": v})
        else:
            who, at, _ = v.rsplit(" ", 2); name, mail = who[:-1].split(" <")
            j[k] = {"name": name, "email": mail, "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(at)))}
    j["message"] = body.rstrip("\n")
    j["verification"] = {"payload": "\n".join(keep) + "\n\n" + body, "signature": "\n".join(sig)} if sig else {"payload": None, "signature": None}
    if archive == "commit": j["verification"] = {}; j["message"] += "!"
    print(json.dumps(j))
elif base == "https://api.invalid/repos/o/r/git/trees":
    if trees: refuse()
    rows = [r.split("\t", 1) for r in run("ls-tree", "-z", oid).decode().split("\0")[:-1]]
    print(json.dumps({"sha": oid, "truncated": False, "tree": [dict(zip(("mode", "type", "sha"), a.split()), path=p) for a, p in rows]}))
elif base == "https://api.invalid/repos/o/r/tarball":
    if archive == "429": refuse()
    data = run("archive", "--format=tar", "--prefix=o-r-abc/", oid)
    if archive in ("content", "mode", "missing", "extra"):
        src, new = tarfile.open(fileobj=io.BytesIO(data)), io.BytesIO()
        with tarfile.open(fileobj=new, mode="w") as dst:
            for m in src:
                body = src.extractfile(m).read() if m.isfile() else b""
                if m.name.endswith("tools/t.sh"):
                    if archive == "missing": continue
                    if archive == "content": body = b"T\n"
                    if archive == "mode": m.mode = 0o644
                    if archive == "extra": dst.addfile(tarfile.TarInfo("o-r-abc/tools/x"))
                dst.addfile(m, io.BytesIO(body) if m.isfile() else None)
        data = new.getvalue()
    data = gzip.compress(data)
    sys.stdout.buffer.write(data[:len(data) // 2] if archive == "cut" else data)
else: refuse(404)
EOF
chmod +x "$T/bin/git" "$T/bin/sleep" "$T/bin/curl"
export GITHUB_API_URL=https://api.invalid GITHUB_SERVER_URL="file://$T/srv" GITHUB_REPOSITORY=o/r GITHUB_SHA=$merge GH_TOKEN=secret-token-of-the-job
basic=$(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)
run() { # <dir> <arguments>: the script in a new folder
  rm -rf "${T:?}/fetches" "$T/waits" "$T/calls"; touch "$T/fetches" "$T/waits" "$T/calls"; mkdir -p "$1"
  ( cd "$1" && shift && PATH="$T/bin:$PATH" bash "$script" "$@" ) > "$T/out" 2>&1
}
fetches() { wc -l < "$T/fetches"; }

# The steps of the workflow itself: test.yml's "open" step, written once and used by every job.
python3 -I - "$here/.github/workflows" "$T" <<'PY' || fail "test.yml"
import os, re, sys, yaml
wf, out = sys.argv[1:]
load = lambda n: yaml.safe_load(open(os.path.join(wf, n), encoding="utf-8"))
t = load("test.yml"); J = t["jobs"]
assert t["permissions"] == {"contents": "read"}, t["permissions"]
assert {j: J[j]["permissions"] for j in J if "permissions" in J[j]} == {"batch_scope": {}}, "a job's rights changed"
text = open(os.path.join(wf, "test.yml"), encoding="utf-8").read()
assert "secrets." not in text and "pull_request_target" not in text
assert not re.search(r"actions/checkout|git (-\S+ )*(clone|fetch)", text), "test.yml reads the repository outside its job source"
src = J["source"]
assert "needs" not in src and "if" not in src and src["outputs"] == {k: "${{ steps.read.outputs.%s }}" % k for k in ("tree", "full")}, src
ups = {s["with"]["name"]: s["with"] for s in src["steps"] if s.get("uses", "").startswith("actions/upload-artifact@")}
assert set(ups) == {"tree", "full"} and all(u["if-no-files-found"] == "error" for u in ups.values()), ups
# The files: read from GitHub once in this run, checked by SHA-256.
env = src["steps"][0]["env"]
assert set(env) == {"GH_TOKEN", "PARENTS"} and env["PARENTS"].startswith("${{ github.event_name == 'pull_request' && "), env
assert len(src["steps"]) == 3 and src["steps"][0]["id"] == "read" and "uses" not in src["steps"][0], src["steps"]
assert src["steps"][0]["run"].rstrip().endswith('bash "$RUNNER_TEMP/read_tree.sh" share "$RUNNER_TEMP/source"') and "?ref=$GITHUB_SHA" in src["steps"][0]["run"], src["steps"][0]
assert "actions/cache" not in text and text.count("actions/download-artifact@") == 2 and not re.search(r"gh run download|/artifacts", text), "the files are not those that source read"
runs = set()
for j, job in J.items():
    if j in ("source", "merger"): continue
    needs = job["needs"] if isinstance(job["needs"], list) else [job["needs"]]
    assert "source" in needs, j + " does not wait for the files"
    cond = str(job.get("if", ""))
    assert "!cancelled()" not in cond or "needs.source.result == 'success'" in cond, (j, cond)
    kind = "full" if j == "site" else "tree"
    get, op = job["steps"][:2]
    assert get["uses"].startswith("actions/download-artifact@") and get["with"] == {"name": kind, "path": "${{ runner.temp }}/source"}, (j, get)
    assert op["env"]["SHA256"] == "${{ needs.source.outputs.%s }}" % kind, (j, op)
    if j != "batch_scope": runs.add(op["run"])
    else: scope = op["run"]
assert len(runs) == 1, "the jobs open the files in different ways"
open(out + "/open.sh", "w").write(runs.pop()); open(out + "/scope.sh", "w").write(scope)
m = J["merger"]
assert m["needs"] == ["merger_core", "writer_database", "client_batch"] and m["if"] == "${{ !cancelled() }}", m["if"]
open(out + "/merger.sh", "w").write(m["steps"][0]["run"])
PY

# 1. share: GitHub's archive, with no Git read, then two archives and their checksums.
share() { # <what the archive has> <fetches refused> <fetches expected> <waits expected>
  rm -rf "${T:?}/share" "$T/w1"; : > "$T/gho"
  ARCHIVE=$1 REFUSE=$2 PARENTS=${PARENTS-true} GITHUB_OUTPUT=$T/gho run "$T/w1" share "$T/share" || fail "share, archive '$1'"
  [[ $(fetches) == "$3" && $(wc -l < "$T/waits") == "$4" ]] || fail "share, archive '$1': $(fetches) fetches, waits $(xargs < "$T/waits")"
}
same() { # <case>: both archives open with the exact files
  local k
  for k in full tree; do
    rm -rf "${T:?}/$k"; opened "$k" "$T/$k" || fail "$1: $k"
    [[ ! -s $T/out ]] || fail "$1: $k opens with a message"
    diff <(list "$T/seed" | if [[ $k == tree ]]; then grep -vE ' (proofs|statements|reductions)/'; else cat; fi) <(list "$T/$k") > "$T/out" || fail "$1: $k's files"
    [[ $("$real" -C "$T/$k" rev-parse HEAD) == "$merge" && -z $("$real" -C "$T/$k" status --porcelain) && $(fetches) == 0 ]] || fail "$1: $k's state"
  done
}
share "" 0 0 0
# (a silence as long as a whole read took on 22 Dec, 262 s, is not a failure)
(( $(grep tarball "$T/calls" | sed -nE 's/.*--speed-time ([0-9]+).*/\1/p') > 262 )) || fail "1: the archive's silence"
for k in tree full; do grep -qx "$k=$(sha256sum "$T/share/$k.tar" | cut -d' ' -f1)" "$T/gho" || fail "1: $k's checksum"; done
for w in "$GH_TOKEN" "$basic"; do ! grep -qaF "$w" "$T/share/tree.tar" "$T/share/full.tar" || fail "1: the token is in an archive"; done
grep -v '^::add-mask::' "$T/out" | grep -qF "$basic" && fail "1: the token is in the log"

# 2. The jobs open them with test.yml's own step: the exact files and modes, no fetch, and another archive is refused.
opened() { # <kind> <dir> [sha256]
  rm -rf "${T:?}/fetches" "$T/temp/source"; touch "$T/fetches"; mkdir -p "$2" "$T/temp/source"; cp "$T/share/$1.tar" "$T/temp/source/"
  ( cd "$2" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256="${3:-$(sed -n "s/^$1=//p" "$T/gho")}" bash -e "$T/open.sh" ) > "$T/out" 2>&1
}
list() { (cd "$1" && find . -path ./.git -prune -o \( -type f -o -type l \) -printf '%m %P %l\n' | sed 's/ $//' | sort); }
opened full "$T/full" || fail "2: the full files"
diff <(list "$T/seed") <(list "$T/full") > "$T/out" || fail "2: not every file"
opened tree "$T/tree" || fail "2: the files without Lean"
diff <(list "$T/seed" | grep -vE ' (proofs|statements|reductions)/') <(list "$T/tree") > "$T/out" || fail "2: not every file but the Lean folders"
for d in full tree; do
  [[ $("$real" -C "$T/$d" rev-parse HEAD) == "$merge" && -z $("$real" -C "$T/$d" status --porcelain) && $(fetches) == 0 ]] || fail "2: $d's state"
done
opened tree "$T/bad" "$(printf '%064d' 0)" && fail "2: an archive with another checksum opened"
[[ -z $(ls -A "$T/bad") ]] || fail "2: files of a refused archive"
# The archive refused, and Git once: every third try is Git's, after random waits that grow; the same files in the end.
share 429 1 2 5
awk 'BEGIN { split("8 15 30 60 120", lo); split("16 31 61 121 241", hi) } $1 < lo[NR] || $1 > hi[NR] { exit 1 }' "$T/waits" || fail "2: waits $(xargs < "$T/waits")"
(( $(sed -nE 's/.*http\.lowSpeedTime=([0-9]+).*/\1/p' "$T/fetches" | sort -n | head -n 1) > 262 )) || fail "2: Git's silence"
same "2: from Git"
# An archive cut short is a refused read. One that is not the commit (a file's contents, mode, absence or presence) is
# never used and not asked for again: Git's read is next.
share cut 0 1 2; same "2: cut"
for wrong in content mode missing extra; do
  share "$wrong" 0 1 1; grep -q "archive is not the commit $merge" "$T/out" || fail "2: $wrong: no reason given"
  same "2: $wrong"
done
share commit 0 1 2; same "2: another commit"
share "" 0 0 0

# 3. batch_scope from the shared files: a proposal's one added file skips; anything else does not.
scope() { # <title> <count> [base]
  rm -rf "${T:?}/sc" "$T/fetches"; mkdir "$T/sc"; touch "$T/fetches"; : > "$T/skip"; cp "$T/share/tree.tar" "$T/temp/source/"
  ( cd "$T/sc" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256=$(sed -n 's/^tree=//p' "$T/gho") GITHUB_BASE_REF=main BASE=${3:-$base} PR_HEAD=$prh \
    COUNT=$2 TITLE=$1 AUTHOR=someone GITHUB_OUTPUT=$T/skip bash -e "$T/scope.sh" ) > "$T/out" 2>&1 || return 2
  [[ $(fetches) == 0 ]] || fail "3: a fetch"
  grep -qx 'skip_infra=true' "$T/skip"
}
scope "Problem proposal: new-one" 1 || fail "3: a proposal does not skip"
scope "Problem proposal: new-one" 1 "$prh" && fail "3: another base skips"
scope "Physics result: new-one" 3 && fail "3: a physics title with one proposal skips"
# (read by Git, the same; without the parents or the folders that differ, nothing is skipped)
share 429 0 1 2; scope "Problem proposal: new-one" 1 || fail "3: a proposal read by Git does not skip"
TREES=429 share "" 0 0 0; scope "Problem proposal: new-one" 1 && fail "3: skips without the first parent's folders"; same "3: without them"
PARENTS=false share "" 0 0 0; scope "Problem proposal: new-one" 1 && fail "3: skips without the parents"

# 4. sparse: two reads (the commit, then the selected files at once), whichever is refused; only the files selected.
for refuse in 0 1 3; do
  rm -rf "${T:?}/w4"
  REFUSE=$refuse PATTERNS=$'/*\n!/proofs/**/*.lean\n!/statements/**/*.lean\n!/reductions/**/*.lean\n' run "$T/w4" sparse || fail "4: refused $refuse times"
  [[ $(fetches) == $((refuse + 2)) ]] || fail "4: $(fetches) fetches"
  diff <(list "$T/seed" | grep -v '\.lean$') <(list "$T/w4") > "$T/out" || fail "4: the files"
done
! grep -rqF "$basic" "$T/w4/.git" || fail "4: the token is in the repository"
# (the second read refused, the first not)
sed 's/<= ${REFUSE:-0}/== ${REFUSE:-0}/' "$T/bin/git" > "$T/bin/git2"; chmod +x "$T/bin/git2"; mv "$T/bin/git" "$T/bin/git1"; mv "$T/bin/git2" "$T/bin/git"
rm -rf "${T:?}/w4"; REFUSE=2 PATTERNS=/tools/ run "$T/w4" sparse || fail "4: the second read refused"
[[ $(fetches) == 3 && $(list "$T/w4" | wc -l) == 4 ]] || fail "4: the second read"
mv "$T/bin/git1" "$T/bin/git"

# 5. Refused for good: an error after the whole patience (15 minutes by default, 5 at least), never a green step.
printf '#!/usr/bin/env bash\necho "$1" >> "%s/waits"\nexec %s 1\n' "$T" "$(command -v sleep)" > "$T/bin/sleep"
REFUSE=99 READ_PATIENCE=20 PATTERNS=/tools/ run "$T/w5" sparse && fail "5: green without the files"
grep -q '::error::GitHub refused this read' "$T/out" || fail "5: no reason given"
ARCHIVE=429 REFUSE=99 READ_PATIENCE=20 run "$T/w5" share "$T/none" && fail "5: share green without the files"
[[ ! -e $T/none/tree.tar && ! -e $T/none/full.tar ]] || fail "5: an archive of nothing"
(( $(sed -nE 's/^PATIENCE=\$\{READ_PATIENCE:-([0-9]+)\}.*/\1/p' "$script") >= 300 )) || fail "5: the patience"
# (a commit GitHub no longer has: three tries, not a quarter of an hour)
REFUSE=99 REFUSAL="fatal: remote error: upload-pack: not our ref $merge" PATTERNS=/tools/ run "$T/w6" sparse && fail "5: green without the commit"
[[ $(fetches) == 3 ]] || fail "5: $(fetches) tries for a commit that is gone"

# 6. The required result: green only when the three jobs succeeded. (A run cancelled by a newer one does not start it.)
req() { CORE=$1 DATABASE=$2 CLIENT=$3 bash -e "$T/merger.sh"; }
req success success success || fail "6: three successes"
for r in failure cancelled skipped ""; do
  req "$r" success success && fail "6: green with merger_core '$r'"
  req success "$r" success && fail "6: green with writer_database '$r'"
  req success success "$r" && fail "6: green with client_batch '$r'"
done
echo "all passed"
