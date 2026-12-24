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
import gzip, io, json, subprocess, sys, tarfile, time, zlib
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
    if archive == "header":   # (cut right before a file's header, always: what "cut" meets by chance, as its place depends on the commit's time)
        at = [m.offset for m in tarfile.open(fileobj=io.BytesIO(data))][5]; z = zlib.compressobj(wbits=31)
        sys.stdout.buffer.write(z.compress(data[:at]) + z.flush(zlib.Z_SYNC_FLUSH)); sys.exit()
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
# (every push and pull request here, and all but the copy of main in a fork: tests/test_workflow_repository_guard.py)
here = "(github.repository == 'lefttosolve2/open-math-agents' || github.ref != 'refs/heads/main')"
src = J["source"]
assert "needs" not in src and src.get("if") == here and src["outputs"] == {"tree": "${{ steps.read.outputs.tree }}"}, src
ups = {s["with"]["name"]: s["with"] for s in src["steps"] if s.get("uses", "").startswith("actions/upload-artifact@")}
assert set(ups) == {"tree"} and ups["tree"]["if-no-files-found"] == "error" and ups["tree"]["retention-days"] == 1, ups   # (never the 1.8 GB of all the files)
env = src["steps"][0]["env"]
assert set(env) == {"GH_TOKEN", "PARENTS"} and env["PARENTS"].startswith("${{ github.event_name == 'pull_request' && "), env
assert len(src["steps"]) == 2 and src["steps"][0]["id"] == "read" and "uses" not in src["steps"][0], src["steps"]
assert src["steps"][0]["run"].rstrip().endswith('bash "$RUNNER_TEMP/read_tree.sh" share "$RUNNER_TEMP/source"') and "?ref=$GITHUB_SHA" in src["steps"][0]["run"], src["steps"][0]
assert "actions/cache" not in text and text.count("actions/download-artifact@") == 1 and not re.search(r"gh run download|/artifacts", text), "the files are not those that source read"
runs = set()
for j, job in J.items():
    if j in ("source", "merger", "site"): continue
    needs = job["needs"] if isinstance(job["needs"], list) else [job["needs"]]
    assert "source" in needs, j + " does not wait for the files"
    cond = str(job.get("if", ""))
    assert "!cancelled()" not in cond or "needs.source.result == 'success'" in cond, (j, cond)
    get, op = job["steps"][:2]
    assert get["uses"].startswith("actions/download-artifact@") and get["with"] == {"name": "tree", "path": "${{ runner.temp }}/source"}, (j, get)
    assert op["env"]["SHA256"] == "${{ needs.source.outputs.tree }}", (j, op)
    if j != "batch_scope": runs.add(op["run"])
    else: scope = op["run"]
assert len(runs) == 1, "the jobs open the files in different ways"
open(out + "/open.sh", "w").write(runs.pop()); open(out + "/scope.sh", "w").write(scope)
# The site job needs every file: it reads the same commit by itself, in the same way, and waits for batch_scope only, which
# skips it for a pull request of physics or computer-science results alone (skip_site), and for nothing else.
site = J["site"]
nosite = "!(needs.batch_scope.result == 'success' && needs.batch_scope.outputs.skip_site == 'true')"
assert site["needs"] == "batch_scope" and site.get("if") == "${{ " + here + " && !cancelled() && " + nosite + " }}", site.get("if")
assert site["timeout-minutes"] >= 50, site.get("timeout-minutes")
assert {j for j in J if "skip_site" in str(J[j].get("if"))} == {"site"}
assert site["steps"][0]["env"] == {"GH_TOKEN": "${{ github.token }}"} and "continue-on-error" not in site["steps"][0], site["steps"][0]
assert site["steps"][0]["run"] == src["steps"][0]["run"].replace('share "$RUNNER_TEMP/source"', "whole"), site["steps"][0]["run"]
m = J["merger"]
assert m["needs"] == ["merger_core", "writer_database", "client_batch", "batch_maps", "batch_scope"] and m["if"] == "${{ " + here + " && !cancelled() }}", m["if"]
assert m["steps"][0]["env"]["SCOPE"] == "${{ needs.batch_scope.result }} ${{ needs.batch_scope.outputs.skip_infra }}", m["steps"][0]["env"]
# batch_scope decides for these seven jobs, in the same words, and for no other one. The first parent's folders are read for the
# pull requests that it looks at.
skips = "${{ !cancelled() && needs.source.result == 'success' && (needs.batch_scope.result != 'success' || needs.batch_scope.outputs.skip_infra != 'true') }}"
assert {j for j in J if "skip_infra" in str(J[j].get("if"))} == {"merger_core", "writer_database", "client_batch", "batch_maps", "batch", "site-remote", "site-split"}
assert all(J[j]["if"] == skips and J[j]["needs"] == ["source", "batch_scope"] for j in J if "skip_infra" in str(J[j].get("if")))
asked = "github.event.pull_request.changed_files <= 50 && !startsWith(github.event.pull_request.title, '[infra]')"
assert env["PARENTS"] == "${{ github.event_name == 'pull_request' && " + asked + " }}", env["PARENTS"]
assert J["batch_scope"]["if"] == "github.event_name == 'pull_request' && github.base_ref == 'main' && " + asked, J["batch_scope"]["if"]
assert J["batch_scope"]["steps"][1]["continue-on-error"] is True and J["batch_scope"]["outputs"] == {"skip_infra": "${{ steps.scope.outputs.skip_infra }}", "skip_site": "${{ steps.scope.outputs.skip_site }}"}
open(out + "/merger.sh", "w").write(m["steps"][0]["run"])
PY

# 1. share: GitHub's archive, with no Git read, then the archive for the other jobs and its checksum.
share() { # <what the archive has> <fetches refused> <fetches expected> <waits expected>
  rm -rf "${T:?}/share" "$T/w1"; : > "$T/gho"
  ARCHIVE=$1 REFUSE=$2 PARENTS=${PARENTS-true} GITHUB_OUTPUT=$T/gho run "$T/w1" share "$T/share" || fail "share, archive '$1'"
  [[ $(fetches) == "$3" && $(wc -l < "$T/waits") == "$4" ]] || fail "share, archive '$1': $(fetches) fetches, waits $(xargs < "$T/waits")"
}
same() { # <case>: the archive opens with the exact files
  rm -rf "${T:?}/tree"; opened "$T/tree" || fail "$1: not opened"
  [[ ! -s $T/out ]] || fail "$1: opens with a message"
  exact "$1" "$T/tree" ' (proofs|statements|reductions)/'
  [[ $(fetches) == 0 ]] || fail "$1: a Git read"
}
exact() { # <case> <dir> <pattern of the files left out>: these files, contents, modes and links, and a clean repository
  diff <(list "$T/seed" | grep -vE "$3") <(list "$2") > "$T/out" || fail "$1: not the files"
  [[ $("$real" -C "$2" rev-parse HEAD) == "$merge" && -z $("$real" -C "$2" status --porcelain) ]] || fail "$1: the repository's state"
}
whole() { # <what the archive has> <fetches refused> <fetches expected> <waits expected>: the site job's own read
  rm -rf "${T:?}/w2"
  ARCHIVE=$1 REFUSE=$2 run "$T/w2" whole || fail "whole, archive '$1'"
  [[ $(fetches) == "$3" && $(wc -l < "$T/waits") == "$4" ]] || fail "whole, archive '$1': $(fetches) fetches, waits $(xargs < "$T/waits")"
  exact "whole, archive '$1'" "$T/w2" '^$'
  ! grep -rqaF -e "$GH_TOKEN" -e "$basic" "$T/w2/.git" || fail "whole: the token is in the repository"
}
share "" 0 0 0
# (a silence as long as a whole read took on 22 Dec, 262 s, is not a failure)
(( $(grep tarball "$T/calls" | sed -nE 's/.*--speed-time ([0-9]+).*/\1/p') > 262 )) || fail "1: the archive's silence"
[[ $(ls "$T/share") == tree.tar && $(cat "$T/gho") == "tree=$(sha256sum "$T/share/tree.tar" | cut -d' ' -f1)" ]] || fail "1: the checksum"
! grep -qaF -e "$GH_TOKEN" -e "$basic" "$T/share/tree.tar" || fail "1: the token is in the archive"
grep -v '^::add-mask::' "$T/out" | grep -qF "$basic" && fail "1: the token is in the log"

# 2. The jobs open it with test.yml's own step: the exact files and modes, no fetch, and another archive is refused.
opened() { # <dir> [sha256]
  rm -rf "${T:?}/fetches" "$T/temp/source"; touch "$T/fetches"; mkdir -p "$1" "$T/temp/source"; cp "$T/share/tree.tar" "$T/temp/source/"
  ( cd "$1" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256="${2:-$(sed -n "s/^tree=//p" "$T/gho")}" bash -e "$T/open.sh" ) > "$T/out" 2>&1
}
list() { (cd "$1" && find . -path ./.git -prune -o \( -type f -o -type l \) -printf '%m %P %l\n' | sed 's/ $//' | sort); }
same 2
opened "$T/bad" "$(printf '%064d' 0)" && fail "2: an archive with another checksum opened"
[[ -z $(ls -A "$T/bad") ]] || fail "2: files of a refused archive"
# The archive refused, and Git once: every third try is Git's, after random waits that grow; the same files in the end.
share 429 1 2 5
awk 'BEGIN { split("60 120 240 240 240", lo); split("90 180 360 360 360", hi) } $1 < lo[NR] || $1 > hi[NR] { exit 1 }' "$T/waits" || fail "2: waits $(xargs < "$T/waits")"
(( $(sed -nE 's/.*http\.lowSpeedTime=([0-9]+).*/\1/p' "$T/fetches" | sort -n | head -n 1) > 262 )) || fail "2: Git's silence"
same "2: from Git"
# An archive cut short is a refused read. One that is not the commit (a file's contents, mode, absence or presence) is
# never used and not asked for again: Git's read is next.
share cut 0 1 2; same "2: cut"
share header 0 1 2; same "2: cut at a header"
for wrong in content mode missing extra; do
  share "$wrong" 0 1 1; grep -q "archive is not the commit $merge" "$T/out" || fail "2: $wrong: no reason given"
  same "2: $wrong"
done
share commit 0 1 1; grep -q "cannot be made again" "$T/out" || fail "2: another commit: no reason given"; same "2: another commit"
# The site job's read: every file, from the same archive, or from Git.
whole "" 0 0 0; whole 429 1 2 5; whole content 0 1 1
share "" 0 0 0

# 3. batch_scope from the shared files: a proposal's one added file skips; without the parents' folders nothing does.
decide() { # <the archive's SHA-256> [the pull request's head]: is skip_infra=true the answer for the archive in $T/temp/source?
  rm -rf "${T:?}/sc" "$T/fetches"; mkdir "$T/sc"; touch "$T/fetches"; : > "$T/skip"
  ( cd "$T/sc" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" SHA256=$1 GITHUB_BASE_REF=${BASE_REF:-main} PR_HEAD=${2:-$prh} LC_ALL=C \
    GITHUB_OUTPUT=$T/skip bash -e "$T/scope.sh" ) > "$T/out" 2>&1 || return 2
  [[ $(fetches) == 0 ]] || fail "3: a fetch"
  # (skip_site=true never comes alone, nor before skip_infra=true)
  [[ $(cat "$T/skip") == skip_infra=true || $(cat "$T/skip") == $'skip_infra=true\nskip_site=true' ]]
}
sited() { [[ $(cat "$T/skip") == $'skip_infra=true\nskip_site=true' ]]; }
scope() { cp "$T/share/tree.tar" "$T/temp/source/"; decide "$(sed -n 's/^tree=//p' "$T/gho")" "$@"; }
scope || fail "3: a proposal does not skip"; sited && fail "3: a proposal skips the site job"
scope "$base" && fail "3: another head skips"
BASE_REF=Main scope && fail "3: another base branch skips"
cp "$T/share/tree.tar" "$T/temp/source/"; decide "$(printf '%064d' 0)" && fail "3: another archive skips"
# (read by Git, the same; without the parents or the folders that differ, nothing is skipped)
share 429 0 1 2; scope || fail "3: a proposal read by Git does not skip"
TREES=429 share "" 0 0 0; scope && fail "3: skips without the first parent's folders"; same "3: without them"
PARENTS=false share "" 0 0 0; scope && fail "3: skips without the parents"

# 3b. The decision, for one pull request each: only additions of proposals and physics results, research/ and documents that
# no test or tool names skip. Each case starts from this main, and main has moved since the pull request's branch began.
"$real" clone -q "$T/seed" "$T/d"; cd "$T/d"; "$real" config gc.auto 0; "$real" config maintenance.auto false
"$real" checkout -q --detach "$base"
mkdir -p docs research/r content/proposals; echo '{}' > content/proposals/old-one.json; echo a > research/r/a.py; echo d > docs/free.md; echo d > docs/named.md; echo d > AGENTS.md
mkdir -p evidence/cs/c-1/a-1; echo x > evidence/cs/c-1/a-1/answer.txt; echo 'open("docs/named.md")' > tools/reads.py; seq 50 > docs/moved.md; seq 60 > tools/moved.sh; seq 70 > research/r/moved.md
"$real" add -A; "$real" commit -qm from; from=$("$real" rev-parse HEAD); echo later > lib/later.ts; "$real" add -A; "$real" commit -qm later; later=$("$real" rev-parse HEAD)
verdict() { # <skips | runs | skips-site> <case> <the pull request's changes, a script> (skips-site: the site job too)
  local head got=runs
  "$real" checkout -q --force --detach "$from"; "$real" clean -qfdx
  bash -e -c "$3" || fail "3b: $2: the case itself"
  "$real" add -A; "$real" commit -q --allow-empty -m change; head=$("$real" rev-parse HEAD)
  "$real" checkout -q --detach "$later" 2> /dev/null; "$real" merge -q --no-ff -m merge "$head" 2> /dev/null || fail "3b: $2: the merge"
  tar -cf "$T/temp/source/tree.tar" .git
  if GITHUB_SHA=$("$real" rev-parse HEAD) decide "$(sha256sum "$T/temp/source/tree.tar" | cut -d' ' -f1)" "$head"; then got=skips; sited && got=skips-site; fi
  [[ $got == "$1" ]] || fail "3b: $2: $got"
}
ev=evidence/physics/some-problem/Someone-1
verdict skips "a proposal" "echo '{}' > content/proposals/new-two.json"
verdict skips "two proposals" "echo '{}' > content/proposals/new-two.json; echo '{}' > content/proposals/new-three.json"
verdict skips-site "a physics result" "mkdir -p $ev; for f in README.md claim.json run.py; do echo x > $ev/\$f; done"
verdict skips-site "a physics review" "mkdir -p $ev; echo x > $ev/review.md"
verdict skips-site "two physics results" "mkdir -p $ev evidence/physics/other-one/a-b-2; for f in README.md claim.json run.py; do echo x > $ev/\$f; echo x > evidence/physics/other-one/a-b-2/\$f; done"
cs=evidence/cs/some-code-1/Someone-3
verdict skips-site "a computer-science result" "mkdir -p $cs; for f in README.md claim.json answer.txt; do echo x > $cs/\$f; done"
verdict skips "a physics result with another file of its folder" "mkdir -p $ev; for f in README.md claim.json run.py data.csv; do echo x > $ev/\$f; done"
verdict skips "a physics result with a proposal" "mkdir -p $ev; echo x > $ev/run.py; echo '{}' > content/proposals/new-two.json"
verdict skips "a physics result with research" "mkdir -p $ev; echo x > $ev/run.py; echo b > research/r/a.py"
verdict runs "a physics result with a tool" "mkdir -p $ev; echo x > $ev/run.py; echo x > tools/x.sh"
verdict runs "main's computer-science result changed" "echo y > evidence/cs/c-1/a-1/answer.txt"
verdict runs "main's computer-science result removed" "rm evidence/cs/c-1/a-1/answer.txt"
verdict runs "main's physics result removed" "rm evidence/physics/p/a-1/run.py"
verdict skips "research, added, changed and removed" "mkdir -p research/new; echo x > research/new/README.md; echo b > research/r/a.py; rm research/r/moved.md"
verdict skips "documents" "echo e > docs/free.md; echo e > AGENTS.md; echo e > docs/new.md"
verdict skips "a document renamed" "mv docs/moved.md docs/moved2.md"
verdict skips "a proposal with research" "echo '{}' > content/proposals/new-two.json; echo b > research/r/a.py"
verdict runs "nothing changed" ":"
verdict runs "a document that a tool names" "echo e > docs/named.md"
verdict runs "a document that a tool names, removed" "rm docs/named.md"
verdict runs "a proposal changed" "echo '[]' > content/proposals/old-one.json"
verdict runs "a proposal removed" "rm content/proposals/old-one.json"
verdict runs "main's evidence changed" "echo f > evidence/physics/p/a-1/run.py"
for f in tools/x.sh tools/research/x.sh tests/x.sh .github/x lib/x.ts app/x.tsx worker/x.ts supabase/x.sql scripts/x.mjs data/x.json content/x.json content/papers/x.md content/physics/problems/x.json \
  evidence/other/x evidence/physics/x proofs/x.lean statements/x.lean reductions/x.lean docs/x.py package.json x.txt x/y.md Research/x.md researchx/a.md research.md/x.sh \
  content/proposals/sub/new-two.json content/proposals/New-two.json content/proposals/new-two.json.sh .gitattributes docs/.gitattributes; do
  verdict runs "research and $f" "echo b > research/r/a.py; mkdir -p '$(dirname "$f")'; echo x > '$f'"
done
for f in $ev/run.ts $ev/x.tsx $ev/.gitattributes $ev/sub/run.py evidence/physics/x/run.py evidence/physics/some-problem/Someone/run.py \
  evidence/physics/Some-problem/a-1/run.py evidence/physics/some.problem/a-1/run.py evidence/physics/some-problem/a.b-1/run.py \
  evidence/cs/some-code-1/Someone-3/run.py evidence/cs/some-code-1/Someone-3/answer.ts evidence/cs/some-code-1/answer.txt evidence/cs/x/y/z-1/answer.txt \
  evidence/other/a-1/run.py evidence/biology/a/b-1/run.py Evidence/physics/a/b-1/run.py; do
  case $f in evidence/physics/*/*-[0-9]/*) want=skips ;; *) want=runs ;; esac
  case $f in */sub/*|evidence/physics/some.problem/*|evidence/physics/Some-problem/*|*/a.b-1/*) want=runs ;; esac
  verdict $want "an evidence file, $f" "mkdir -p '$(dirname "$f")'; echo x > '$f'"
done
verdict runs "a result's file made executable" "mkdir -p $ev; echo x > $ev/run.py; chmod +x $ev/run.py"
verdict runs "a result's file as a link" "mkdir -p $ev; ln -s ../../../../tools/t.sh $ev/run.py"
verdict runs "a result renamed out of tools/" "mkdir -p $ev; mv tools/moved.sh $ev/run.py"
# (Git itself refuses a path with "..": the list of results refuses it too, and any other name than the checks' own)
eval "$(grep -m1 "^ *result='" "$T/scope.sh")"
[[ -n ${result:-} ]] || fail "3b: the list of results"
for p in evidence/physics/../../tools/t.sh evidence/physics/a/../b-1/run.py evidence/physics/a/b-1/../run.py evidence/physics/a/b-1/run.py/../x \
  evidence/physics/a/b-1/run.py.sh evidence/physics/a/b-1/x/run.py evidence/cs/a/b-1/run.py evidence/physics/a/b-1/answer.txt \
  evidence/physics/a/b-1/run.py$'\n'tools/x evidence/physics/a/b-1/run.ts ./evidence/physics/a/b-1/run.py; do
  [[ $p =~ $result ]] && fail "3b: $p is a result"
done
for p in evidence/physics/a/b-1/run.py evidence/physics/a-b/C-d-12/README.md evidence/cs/a/b-1/answer.txt evidence/cs/a/b-1/claim.json; do
  [[ $p =~ $result ]] || fail "3b: $p is not a result"
done
# Renamed files: the old path counts as much as the new one, both ways.
verdict runs "a tool renamed into research/" "mv tools/moved.sh research/r/moved.sh"
verdict runs "a tool renamed to a document" "mv tools/moved.sh docs/moved3.md"
verdict runs "research renamed into tools/" "mv research/r/moved.md tools/moved.md"
verdict skips "research renamed inside research/" "mkdir research/s; mv research/r/moved.md research/s/moved.md"
# Hostile names and kinds: Git quotes the first ones; none of them may pass for a path of the list.
verdict runs "a line break in a name" "mkdir -p \$'research/r/x\n:000000 100644 0000000 1111111 A\tresearch'; echo x > \$'research/r/x\n:000000 100644 0000000 1111111 A\tresearch/y'"
verdict runs "a line break before tools/" "mkdir -p \$'research/r\ntools'; echo x > \$'research/r\ntools/x.sh'"
verdict runs "a tab" "echo x > \$'research/r/a\tb'"
verdict runs "a quote" "echo x > 'research/r/a\"b'"
verdict runs "a space" "echo x > 'research/r/a b'"
verdict runs "a command" "echo x > 'research/r/\$(touch pwned)'; echo x > 'research/r/;id'"
verdict runs "a letter outside ASCII" "echo x > research/r/é.md"
verdict runs "a document whose name is an option" "echo x > './-e.md'; echo x > tools/z"
verdict skips "a document whose name is an option, alone" "echo x > './--no-such-option.md'"
verdict runs "two dots" "echo x > research/r/a..b"
verdict runs "a link" "ln -s ../../tools/t.sh research/r/link"
verdict runs "a file made a link" "ln -sf ../../tools/t.sh research/r/a.py"
verdict runs "an executable file" "echo x > research/r/x.sh; chmod +x research/r/x.sh"
verdict runs "a repository in the repository" "\"$real\" update-index --add --cacheinfo 160000,$base,research/r/sub; mkdir -p research/r/sub; \"$real\" init -q research/r/sub; \"$real\" -C research/r/sub commit -q --allow-empty -m x"
cd "$T/seed"

# 4. sparse: two reads (the commit, then the selected files at once), whichever is refused; only the files selected.
# The contents received are counted too: files that are read and not written show nowhere else.
only() { # <folder> <what of the commit's files is selected, a filter>
  "$real" -C "$1" cat-file --batch-all-objects --batch-check | awk '$2 == "blob" { print $1 }' | sort > "$T/received"
  "$real" -C "$T/seed" ls-tree -r "$merge" | eval "$2" | awk '{ print $3 }' | sort -u > "$T/selected"
  [[ -s $T/selected ]] && diff "$T/selected" "$T/received" > "$T/out"
}
for refuse in 0 1 3; do
  rm -rf "${T:?}/w4"
  REFUSE=$refuse PATTERNS=$'/*\n!/proofs/**/*.lean\n!/statements/**/*.lean\n!/reductions/**/*.lean\n' run "$T/w4" sparse || fail "4: refused $refuse times"
  [[ $(fetches) == $((refuse + 2)) ]] || fail "4: $(fetches) fetches"
  diff <(list "$T/seed" | grep -v '\.lean$') <(list "$T/w4") > "$T/out" || fail "4: the files"
  only "$T/w4" "grep -v '\.lean$'" || fail "4: contents received that are not selected, or the reverse"
done
! grep -rqF "$basic" "$T/w4/.git" || fail "4: the token is in the repository"
# (the second read refused, the first not)
sed 's/<= ${REFUSE:-0}/== ${REFUSE:-0}/' "$T/bin/git" > "$T/bin/git2"; chmod +x "$T/bin/git2"; mv "$T/bin/git" "$T/bin/git1"; mv "$T/bin/git2" "$T/bin/git"
rm -rf "${T:?}/w4"; REFUSE=2 PATTERNS=/tools/ run "$T/w4" sparse || fail "4: the second read refused"
[[ $(fetches) == 3 && $(list "$T/w4" | wc -l) == 4 ]] || fail "4: the second read"
mv "$T/bin/git1" "$T/bin/git"
only "$T/w4" "grep -P '\t\"?tools/'" || fail "4: contents of other folders received"
rm -rf "${T:?}/w4"; REFUSE=0 PATTERNS=/none/ run "$T/w4" sparse && fail "4: green with no file selected"
[[ $(fetches) == 1 ]] && grep -q '::error::no file matches the patterns' "$T/out" || fail "4: no file selected"

# 4b. fill: every file into a clone that has the commit and its folders, from the archive in one call, no Git read, nothing
# else changed; refused, cut or another commit's: an error, and no reference left.
fill() { # <what the archive has>
  rm -rf "${T:?}/w8"; "$real" clone -q --filter=blob:none --no-checkout "$GITHUB_SERVER_URL/o/r" "$T/w8"
  "$real" -C "$T/w8" for-each-ref > "$T/refs"; ARCHIVE=$1 run "$T/w8" fill "$T/w8"
}
fill "" || fail "4b: not read"
[[ $(fetches) == 0 && $(wc -l < "$T/calls") == 1 ]] || fail "4b: $(fetches) fetches, $(wc -l < "$T/calls") calls"
GIT_NO_LAZY_FETCH=1 "$real" -C "$T/w8" checkout -q --detach "$merge" || fail "4b: a file is missing"
exact "4b: filled" "$T/w8" '^$'
for wrong in 429 cut content missing; do
  fill "$wrong" && fail "4b: $wrong: green"
  diff "$T/refs" <("$real" -C "$T/w8" for-each-ref) && [[ -z $(find "$T/w8/.git" -name 'fast_import_crash*') && ! -e $T/w8/.git/shallow ]] || fail "4b: $wrong: something is left"
done

# 4d. part, by batch-check.yml's own step: when GitHub refuses the Git read of main twice, the archive gives the repository that the
# Git read gives: commit, folders, the selected contents and no others, references, settings, files. The next Git reads work on it.
python3 -I - "$here/.github/workflows/batch-check.yml" > "$T/main.sh" <<'PY'
import sys, yaml
steps = yaml.safe_load(open(sys.argv[1], encoding="utf-8"))["jobs"]["census"]["steps"]
print(steps[0]["run"]); assert steps[0]["name"].startswith("Read main") and set(steps[0]["env"]) == {"GH_TOKEN"}
PY
"$real" -C "$T/srv/o/r" update-ref refs/heads/main "$merge"   # (main itself is a merge here, with two parents)
mkdir -p "$T/temp"
cat > "$T/bin/gh" <<EOF
#!/usr/bin/env bash
echo "\$*" >> "$T/calls"
[[ \${GH_DOWN:-} != 1 ]] || { echo "gh: HTTP 429" >&2; exit 1; }
case "\$*" in
  "api repos/o/r/git/ref/heads/main --jq .object.sha") exec "$real" -C "$T/srv/o/r" rev-parse refs/heads/main ;;
  "api -H Accept: application/vnd.github.raw+json repos/o/r/contents/.github/read_tree.sh?ref=$merge") exec cat "$script" ;;
esac
exit 1
EOF
chmod +x "$T/bin/gh"
main() { # <what the archive has> <fetches refused>: the step, in a new folder
  rm -rf "${T:?}/w10" "$T/fetches" "$T/waits" "$T/calls"; touch "$T/fetches" "$T/waits" "$T/calls"; mkdir "$T/w10"
  ( cd "$T/w10" && PATH="$T/bin:$PATH" RUNNER_TEMP="$T/temp" ARCHIVE=$1 REFUSE=$2 bash -e "$T/main.sh" ) > "$T/out" 2>&1
}
state() { # everything the later steps can see
  ( cd "$1"; "$real" rev-parse HEAD; "$real" for-each-ref; cat .git/shallow .git/info/sparse-checkout; "$real" ls-files -s -t; "$real" config --local -l | sort
    "$real" --no-lazy-fetch cat-file --batch-all-objects --batch-check | sort; "$real" --no-lazy-fetch status --porcelain; list .
    ls .git/objects/pack | sed -n 's/.*\.//p' | sort -u ) 2> /dev/null
}
main "" 0 || fail "4d: Git's own read"
[[ $(wc -l < "$T/calls") == 0 && $(fetches) == 1 && ! -s $T/waits ]] || fail "4d: an API call when Git answers"
state "$T/w10" > "$T/state"; grep -q '^S .*proofs/' "$T/state" && [[ -e $T/w10/tools/t.sh && ! -e $T/w10/proofs ]] || fail "4d: the test's own state"
main "" 99 || fail "4d: refused, and no archive used"
[[ $(fetches) == 2 && $(wc -l < "$T/waits") == 1 ]] || fail "4d: $(fetches) fetches, waits $(xargs < "$T/waits")"
state "$T/w10" | diff "$T/state" - > "$T/out" || fail "4d: another state than Git's"
"$real" -C "$T/w10" fsck --connectivity-only > "$T/out" 2>&1 || fail "4d: fsck"
! grep -rqaF -e "$GH_TOKEN" -e "$basic" "$T/w10/.git" "$T/temp" || fail "4d: the token is on the disk"
"$real" -C "$T/w10" fetch -q --no-tags --no-write-fetch-head --depth 2 --filter=blob:none origin "+$prh:refs/oma/m/1" 2> "$T/out" || fail "4d: the next read"
[[ $("$real" -C "$T/w10" --no-lazy-fetch diff-tree -r --name-only "$base" "$prh") == content/proposals/new-one.json ]] || fail "4d: what the next read brought"
# Git gives the commit and not the files: the archive too. Anything wrong with the archive: nothing of it is used, a wait, Git again.
GIT_NO_LAZY_FETCH=1 main "" 0 || fail "4d: the files refused"
[[ $(fetches) == 1 && $(wc -l < "$T/waits") == 1 ]] || fail "4d: main was read twice"; state "$T/w10" | diff "$T/state" - > "$T/out" || fail "4d: the files refused: another state"
for wrong in 429 cut header content mode missing extra commit; do
  main "$wrong" 2 || fail "4d: $wrong"
  [[ $(fetches) == 3 && $(wc -l < "$T/waits") == 2 ]] || fail "4d: $wrong: $(fetches) fetches"
  state "$T/w10" | diff "$T/state" - > "$T/out" || fail "4d: $wrong: another state"
done
main content 99 && fail "4d: green without main"
GH_DOWN=1 main "" 99 && fail "4d: green without GitHub"
[[ $(fetches) == 5 && $(wc -l < "$T/waits") == 4 ]] || fail "4d: $(fetches) tries"

# 4c. A pull request's .gitattributes asks for git-lfs: the files on the disk are still Git's.
printf '#!/usr/bin/env bash\n[[ ${GIT_LFS_SKIP_SMUDGE:-} == 1 ]] && exec cat\ncat > /dev/null; echo other\n' > "$T/bin/smudge"; chmod +x "$T/bin/smudge"
( cd "$T/seed"; "$real" checkout -q --detach; echo '*.sh filter=lfs' > .gitattributes; "$real" add -A; "$real" commit -qm lfs; "$real" push -q "$T/srv/o/r" HEAD:refs/heads/lfs )
lfs=$("$real" -C "$T/seed" rev-parse HEAD); printf '[filter "lfs"]\n\tsmudge = %s\n\trequired = true\n' "$T/bin/smudge" > "$T/lfs.conf"
rm -rf "${T:?}/w9"; "$real" -c filter.lfs.smudge="$T/bin/smudge" clone -q -b lfs "$T/srv/o/r" "$T/w9" 2> /dev/null; [[ $(cat "$T/w9/tools/t.sh") == other ]] || fail "4c: the test's filter does nothing"
for how in whole sparse; do
  rm -rf "${T:?}/w9"; GIT_CONFIG_GLOBAL=$T/lfs.conf GITHUB_SHA=$lfs PATTERNS=/tools/ run "$T/w9" $how || fail "4c: $how"
  [[ $(cat "$T/w9/tools/t.sh") == t ]] || fail "4c: $how: a file's contents"
done
"$real" -C "$T/seed" checkout -q main

# 5. Refused for good: an error after the whole patience (15 minutes by default, 5 at least), never a green step.
printf '#!/usr/bin/env bash\necho "$1" >> "%s/waits"\nexec %s 1\n' "$T" "$(command -v sleep)" > "$T/bin/sleep"
REFUSE=99 READ_PATIENCE=20 PATTERNS=/tools/ run "$T/w5" sparse && fail "5: green without the files"
grep -q '::error::GitHub refused this read' "$T/out" || fail "5: no reason given"
ARCHIVE=429 REFUSE=99 READ_PATIENCE=20 run "$T/w5" share "$T/none" && fail "5: share green without the files"
[[ ! -e $T/none/tree.tar ]] || fail "5: an archive of nothing"
ARCHIVE=429 REFUSE=99 READ_PATIENCE=20 run "$T/w7" whole && fail "5: whole green without the files"
[[ ! -e $T/w7/.git ]] || fail "5: a repository of nothing"
(( $(sed -nE 's/^PATIENCE=\$\{READ_PATIENCE:-([0-9]+)\}.*/\1/p' "$script") >= 300 )) || fail "5: the patience"
# (a commit GitHub no longer has: three tries, not a quarter of an hour)
REFUSE=99 REFUSAL="fatal: remote error: upload-pack: not our ref $merge" PATTERNS=/tools/ run "$T/w6" sparse && fail "5: green without the commit"
[[ $(fetches) == 3 ]] || fail "5: $(fetches) tries for a commit that is gone"

# 6. The summary: green only when the four jobs succeeded, or when batch_scope said to skip them and all four were skipped.
# (A run cancelled by a newer one does not start it.)
req() { CORE=$1 DATABASE=$2 CLIENT=$3 MAPS=$4 SCOPE=${5-skipped } bash -e "$T/merger.sh"; }
req success success success success || fail "6: four successes"
for r in failure cancelled skipped ""; do
  req "$r" success success success && fail "6: green with merger_core '$r'"
  req success "$r" success success && fail "6: green with writer_database '$r'"
  req success success "$r" success && fail "6: green with client_batch '$r'"
  req success success success "$r" && fail "6: green with batch_maps '$r'"
done
req skipped skipped skipped skipped "success true" || fail "6: four jobs skipped on purpose"
for r in "success " "success false" "failure true" "cancelled true" "skipped " " true" ""; do
  req skipped skipped skipped skipped "$r" && fail "6: green with four skipped jobs and batch_scope '$r'"
  req success success success success "$r" || fail "6: red with four successes and batch_scope '$r'"
done
for r in failure cancelled success ""; do
  req "$r" skipped skipped skipped "success true" && fail "6: green with merger_core '$r' and the others skipped"
  req skipped "$r" skipped skipped "success true" && fail "6: green with writer_database '$r' and the others skipped"
  req skipped skipped "$r" skipped "success true" && fail "6: green with client_batch '$r' and the others skipped"
  req skipped skipped skipped "$r" "success true" && fail "6: green with batch_maps '$r' and the others skipped"
done
echo "all passed"
