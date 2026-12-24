#!/usr/bin/env bash
# .github/read_tree.sh where tests/test_read_tree.sh does not go: test.yml's own two reading steps through a real curl and a
# local HTTP server (the archive's redirect, export attributes, submodules), and the workflows that read with `sparse`
# (CodeQL, physics-check, checker-staging). Offline, a few seconds. Needs git, curl, python3 with PyYAML (all on GitHub's runners).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); script=$here/.github/read_tree.sh
T=$(mktemp -d); trap 'kill "${server:-}" 2>/dev/null || true; rm -rf "${T:?}"' EXIT
fail() { echo "FAIL $*"; [[ ! -s $T/out ]] || sed 's/^/  | /' "$T/out"; exit 1; }
real=$(command -v git)
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=UTC

# main; a pull request's merge; and three commits whose archive is not the commit, by an attribute or a submodule.
"$real" init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p proofs/a tools .github content/proposals content/physics/problems evidence/physics/p/a-1 evidence/other lib physics
echo p > proofs/a/p.lean; echo t > tools/t.sh; chmod +x tools/t.sh; echo env > .env.example; echo w > .github/w.yml; echo l > lib/l.ts
echo c > content/physics/problems/p.json; echo o > content/o.json; echo e > evidence/physics/p/a-1/run.py; echo n > evidence/other/n; echo x > physics/x
printf 'id $Format:%%H$\n' > tools/id
commit() { "$real" add -A; "$real" commit -qm "$1"; "$real" rev-parse HEAD; }
base=$(commit main)
"$real" checkout -q -b pr; echo '{}' > content/proposals/new-one.json; commit pr > /dev/null
"$real" checkout -q main; "$real" merge -q --no-ff -m merge pr; merge=$("$real" rev-parse HEAD)
"$real" checkout -q -b ignore "$merge"; echo 'lib/l.ts export-ignore' > .gitattributes; ignore=$(commit ignore)
"$real" checkout -q -b subst "$merge"; echo 'tools/id export-subst' > .gitattributes; subst=$(commit subst)
"$real" checkout -q -b module "$merge"; "$real" update-index --add --cacheinfo "160000,$base,vendor/m"; "$real" commit -qm module; module=$("$real" rev-parse HEAD)
"$real" checkout -q --force -b lfs "$merge"; echo 'run.py filter=lfs' > evidence/physics/p/a-1/.gitattributes; echo 'l.ts filter=lfs' > lib/.gitattributes; lfs=$(commit lfs)
"$real" checkout -q --force main
mkdir -p "$T/srv/o"; "$real" clone -q --bare "$T/seed" "$T/srv/o/r"
"$real" -C "$T/srv/o/r" config uploadpack.allowFilter true
"$real" -C "$T/srv/o/r" config uploadpack.allowAnySHA1InWant true

# git: counts each fetch and refuses the first $REFUSE of them; sleep: does not wait. curl is the real one.
mkdir "$T/bin" "$T/temp"
cat > "$T/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* ]]; then
  echo "\$*" >> "$T/fetches"
  if (( \$(wc -l < "$T/fetches") <= \${REFUSE:-0} )); then echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128; fi
fi
exec "$real" "\$@"
EOF
printf '#!/usr/bin/env bash\n' > "$T/bin/sleep"; chmod +x "$T/bin/git" "$T/bin/sleep"
fetches() { wc -l < "$T/fetches"; }

# GitHub's REST API on one port, which wants the token, and the host of its archives on another, to which it redirects.
# Each notes what it was asked, and with which token. Every archive is git's own, so the attributes count, as on GitHub.
cat > "$T/server.py" <<'EOF'
import gzip, http.server, json, re, subprocess, sys, threading, time
git, repo, script, main, token, log, ports = sys.argv[1:]
run = lambda *a: subprocess.run([git, "-C", repo, *a], check=True, capture_output=True).stdout
class Host(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def answer(self, code, body=b"", **headers):
        self.send_response(code)
        for k, v in headers.items(): self.send_header(k, v)
        self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def note(self, host):
        with open(log, "a") as f: f.write("%s %s %s\n" % (host, self.path, self.headers.get("Authorization") or "-"))
class Archives(Host):
    def do_GET(self):
        self.note("archives"); self.answer(200, gzip.compress(run("archive", "--format=tar", "--prefix=o-r-abc/", self.path[1:])))
class Api(Host):
    def do_GET(self):
        self.note("api")
        if self.headers.get("Authorization") != "Bearer " + token: return self.answer(401)
        path = self.path.removeprefix("/repos/o/r/"); oid = path.rpartition("/")[2]
        if path == "commits/main": return self.answer(200, main.encode())
        if re.fullmatch(r"contents/\.github/read_tree\.sh\?ref=[0-9a-f]{40}", path): return self.answer(200, open(script, "rb").read())
        if path == "tarball/" + oid: return self.answer(302, Location="http://localhost:%d/%s" % (archives.server_port, oid))
        if path != "git/commits/" + oid: return self.answer(404)
        head, message = run("cat-file", "commit", oid).decode().split("\n\n", 1); j = {"parents": [], "message": message.rstrip("\n"), "verification": {"payload": None, "signature": None}}
        for line in head.split("\n"):
            k, _, v = line.partition(" ")
            if k == "tree": j["tree"] = {"sha": v}
            elif k == "parent": j["parents"].append({"sha": v})
            else:
                who, at, _ = v.rsplit(" ", 2); name, mail = who[:-1].split(" <")
                j[k] = {"name": name, "email": mail, "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(int(at)))}
        self.answer(200, json.dumps(j).encode())
api, archives = (http.server.ThreadingHTTPServer(("127.0.0.1", 0), h) for h in (Api, Archives))
threading.Thread(target=archives.serve_forever, daemon=True).start()
with open(ports + ".new", "w") as f: f.write(str(api.server_port))
import os; os.rename(ports + ".new", ports)
api.serve_forever()
EOF
export GH_TOKEN=secret-token-of-the-job GITHUB_REPOSITORY=o/r GITHUB_SERVER_URL="file://$T/srv" RUNNER_TEMP=$T/temp
python3 -I "$T/server.py" "$real" "$T/srv/o/r" "$script" "$base" "$GH_TOKEN" "$T/log" "$T/port" & server=$!
for _ in $(seq 1 100); do [[ -s $T/port ]] && break; sleep 0.1; done
[[ -s $T/port ]] || fail "the server did not start"
export GITHUB_API_URL="http://127.0.0.1:$(cat "$T/port")"
unset http_proxy HTTP_PROXY all_proxy ALL_PROXY

# The workflows' own steps. The script is small: each download of it has its limits, and none waits for a dead connection.
python3 -I - "$here/.github/workflows" "$T" <<'PY' || fail "the workflows"
import os, re, sys, yaml
wf, out = sys.argv[1:]
text = lambda n: open(os.path.join(wf, n), encoding="utf-8").read()
load = lambda n: yaml.safe_load(text(n))
codeql = ["codeql-actions.yml", "codeql-javascript-typescript.yml", "codeql-python.yml"]
for n in codeql + ["test.yml", "physics-check.yml", "physics-merge.yml", "checker-staging.yml"]:
    calls = [l for l in text(n).splitlines() if re.search(r"\bcurl\b.*-K -", l)]
    assert calls and all(re.search(r"--connect-timeout \d+ --max-time \d+ --retry \d+ --retry-all-errors --retry-max-time \d+ ", l) for l in calls), (n, calls)
for n in codeql:   # the same read, their rights as before
    w = load(n); (job,) = w["jobs"].values(); read = job["steps"][0]
    assert "actions/checkout" not in text(n) and w["permissions"] == {"contents": "read", "security-events": "write"}, (n, w["permissions"])
    assert read["run"].rstrip().endswith('bash "$RUNNER_TEMP/read_tree.sh" sparse') and read["env"]["PATTERNS"], n
    assert "contents/.github/read_tree.sh?ref=$GITHUB_SHA" in read["run"], n
w = load("checker-staging.yml"); script = load(codeql[0])["jobs"]["analyze"]["steps"][0]["run"]   # (the same read as CodeQL's)
assert "actions/checkout" not in text("checker-staging.yml") and w["permissions"] == {"contents": "read"}, w["permissions"]
# (each job's own rights as well: saved-lean downloads a run's artifact, and nothing here writes)
assert {j: job.get("permissions") for j, job in w["jobs"].items()} == {"test": None, "saved-lean": {"contents": "read", "actions": "read"}}, w["jobs"]
for j, job in w["jobs"].items():
    read = job["steps"][0]
    assert read["run"] == script and set(read["env"]) == {"GH_TOKEN", "PATTERNS"} and "continue-on-error" not in read, j
p = load("physics-check.yml"); (job,) = p["jobs"].values()
assert "actions/checkout" not in text("physics-check.yml") and p["permissions"] == {"contents": "read", "pull-requests": "read"}
env = job["steps"][0]["env"]
assert set(env) == {"GH_TOKEN", "READ_PATIENCE", "READ_MAX", "GIT_LFS_SKIP_SMUDGE"} and int(env["READ_PATIENCE"]) >= 300, env
# (two commits, each with its patience and one last try, then a program of up to 10 minutes)
assert 2 * (int(env["READ_PATIENCE"]) + int(env["READ_MAX"])) + 600 < 60 * job["timeout-minutes"], (env, job["timeout-minutes"])
open(out + "/lfs", "w").write(str(env["GIT_LFS_SKIP_SMUDGE"]))
t = load("test.yml")["jobs"]
for name, step in {"physics": job["steps"][0], "source": t["source"]["steps"][0], "site": t["site"]["steps"][0], "open": t["merger_core"]["steps"][1]}.items():
    open("%s/%s.sh" % (out, name), "w").write(step["run"])
PY
step() { # <step> <dir> <commit>: the step in a new folder
  rm -rf "${2:?}" "$T/temp"; mkdir -p "$2" "$T/temp"; : > "$T/fetches"; : > "$T/log"; : > "$T/gho"
  ( cd "$2" && PATH="$T/bin:$PATH" GITHUB_SHA=$3 GITHUB_OUTPUT=$T/gho bash -e "$T/$1.sh" ) > "$T/out" 2>&1
}
list() { (cd "$1" && find . -path ./.git -prune -o -type f -printf '%m %P\n' | sort); }
whole() { # <case> <commit>: the site job's files are those of an ordinary checkout, contents and modes
  step site "$T/site" "$2" || fail "$1: site"
  rm -rf "$T/plain"; "$real" clone -q "$T/srv/o/r" "$T/plain"; "$real" -C "$T/plain" checkout -q --detach "$2"
  [[ $("$real" -C "$T/site" rev-parse HEAD) == "$2" && -z $("$real" -C "$T/site" status --porcelain) ]] || fail "$1: the site job's repository"
  diff <(list "$T/plain") <(list "$T/site") > "$T/out" && diff -r -x .git "$T/plain" "$T/site" > "$T/out" || fail "$1: the site job's files"
}

# 1. The archive is on another host: the token goes to the API, and is not sent on by the redirect. No Git read.
for s in source site; do
  step "$s" "$T/$s" "$merge" || fail "1: $s"
  [[ $(fetches) == 0 ]] && grep -q "from GitHub's archive" "$T/out" || fail "1: $s: not the archive"
  [[ $(grep -c '^archives ' "$T/log") == 1 && $(grep '^archives ' "$T/log") == "archives /$merge -" ]] || fail "1: $s: the archive's host was sent: $(grep '^archives ' "$T/log")"
  [[ $(grep -c '^api ' "$T/log") == 3 && -z $(grep '^api ' "$T/log" | grep -v " Bearer $GH_TOKEN\$") ]] || fail "1: $s: $(cat "$T/log")"
done
whole 1 "$merge"

# 2. An archive leaves out a file marked export-ignore, writes in one marked export-subst, and has only an empty folder for a
# submodule. None is the commit: Git reads it, once, and both jobs get the commit's own files.
for c in ignore subst module; do
  step source "$T/source" "${!c}" || fail "2: $c: source"
  grep -q "archive is not the commit ${!c}" "$T/out" && [[ $(fetches) == 1 ]] || fail "2: $c: the archive was taken"
  rm -rf "$T/tree"; mkdir "$T/tree"; tar -xf "$T/temp/source/tree.tar" -C "$T/tree"
  diff <("$real" -C "$T/seed" ls-tree -r "${!c}") <("$real" -C "$T/tree" ls-tree -r HEAD) > "$T/out" || fail "2: $c: the shared files"
  for f in lib/l.ts tools/id; do [[ $("$real" -C "$T/tree" cat-file -p "HEAD:$f") == "$("$real" -C "$T/seed" cat-file -p "$merge:$f")" ]] || fail "2: $c: $f"; done
  whole "2: $c" "${!c}"; [[ $(fetches) == 1 ]] || fail "2: $c: $(fetches) Git reads by the site job"
done

# 3. physics-check's own step, refused twice: main's checks and the pull request's files, the folders its checkouts took, and its own diff.
export READ_PATIENCE=600
REFUSE=2 step physics "$T/ph" "$merge" || fail "3: physics-check"
[[ $(fetches) == 6 && $("$real" -C "$T/ph/base" rev-parse HEAD) == "$base" && $("$real" -C "$T/ph/pr" rev-parse HEAD) == "$merge" ]] || fail "3: physics-check's commits"
[[ $("$real" -C "$T/ph/pr" diff --name-status --no-renames HEAD^1 HEAD) == $'A\tcontent/proposals/new-one.json' ]] || fail "3: physics-check's diff"
grep -q "read_tree.sh?ref=$base " "$T/log" && ! grep -q "ref=$merge" "$T/log" || fail "3: physics-check's script is not main's"
cone() { # <commit> <folders...>: the files of a checkout of these folders
  "$real" clone -q "$T/srv/o/r" "$T/cone"; "$real" -C "$T/cone" checkout -q --detach "$1"; shift
  "$real" -C "$T/cone" sparse-checkout set --cone "$@"; list "$T/cone"; rm -rf "${T:?}/cone"
}
diff <(cone "$base" tools content/physics physics) <(list "$T/ph/base") > "$T/out" || fail "3: main's files in physics-check"
diff <(cone "$merge" evidence/physics physics) <(list "$T/ph/pr") > "$T/out" || fail "3: the pull request's files in physics-check"

# 4. A .gitattributes that asks for Git LFS changes no file: what is checked and run is what Git holds. (The filter here writes
# something else, unless it is told to leave the files alone, as actions/checkout tells it.)
printf '#!/usr/bin/env bash\nif [[ ${GIT_LFS_SKIP_SMUDGE:-} == 1 ]]; then cat; else cat > /dev/null; echo other; fi\n' > "$T/bin/smudge"; chmod +x "$T/bin/smudge"
"$real" config --file "$T/lfsconfig" filter.lfs.smudge "$T/bin/smudge"; "$real" config --file "$T/lfsconfig" filter.lfs.required true
step source "$T/source" "$lfs" || fail "4: source"
rm -rf "$T/w"; mkdir "$T/w"
( cd "$T/w" && GIT_CONFIG_GLOBAL=$T/lfsconfig SHA256=$(sed -n 's/^tree=//p' "$T/gho") GITHUB_SHA=$lfs bash -e "$T/open.sh" ) > "$T/out" 2>&1 || fail "4: the shared files"
[[ $(cat "$T/w/lib/l.ts") == l ]] || fail "4: the shared files are not the commit's"
GIT_CONFIG_GLOBAL=$T/lfsconfig GIT_LFS_SKIP_SMUDGE=$(cat "$T/lfs") step physics "$T/ph" "$lfs" || fail "4: physics-check"
[[ $(cat "$T/ph/pr/evidence/physics/p/a-1/run.py") == e ]] || fail "4: physics-check would run another program"
echo "all passed"
