#!/usr/bin/env bash
# Inside one disposable, networkless checker container. Only JSON on stdout.
set -euo pipefail

# Rootless engines without delegated cgroup v2 controllers can ignore limits.
# Refuse to start a check unless the kernel reports the expected bounds.
python3 -I - <<'PY'
from pathlib import Path
cg = Path('/sys/fs/cgroup')
def limit(name):
    return int((cg / name).read_text().split()[0])
quota, period = map(int, (cg / 'cpu.max').read_text().split())
if (limit('memory.max') > 12 * 1024**3 or limit('memory.swap.max') != 0
        or limit('pids.max') > 256 or quota > 2 * period):
    raise SystemExit('missing resource limits')
PY

export HOME=/tmp
export OMA_FC_TEMPLATE=/opt/formal-conjectures OMA_FC=/tmp/fc
export OMA_FC_SHARED_SOURCES=1 OMA_REPLAY=1 OMA_LINT_MERGED=1
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0="$OMA_FC"
if [[ $1 == --health ]]; then
  cd "$OMA_FC_TEMPLATE"
  export GIT_CONFIG_VALUE_0="$OMA_FC_TEMPLATE"
  # Reserve space for the staged library and the submitted module.
  [[ $(du -sk .lake/build | cut -f1) -lt 3145728 ]]
  lake env lean --version
  lake env sh -ec 'command -v leanchecker'
  exit 0
fi
cd /opt/oma
if [[ $1 == proofs/* && -f proofs/.incumbent ]]; then
  # Apply the same rules as local checks inside the resource limits and
  # before starting Lean. Any script error without a verdict is a fault.
  python3 -I - "$1" <<'PY'
import json, runpy, sys
from pathlib import Path
rules = runpy.run_path("tools/prooflen.py")
old, new = (Path(f).read_text(encoding="utf-8") for f in ("proofs/.incumbent", sys.argv[1]))
if rules["missing_headers"](old, new):
    reason = "missing_headers"
elif not rules["shorter"](len(rules["canonicalize"](old)), len(rules["canonicalize"](new))):
    reason = "not_shorter"
else:
    sys.exit(0)
print(json.dumps(dict(file=sys.argv[1], verdict="rejected", reason=reason)))
sys.exit(1)
PY
fi
mkdir -p "$OMA_FC/.lake"
ln -s "$OMA_FC_TEMPLATE/.lake/packages" "$OMA_FC/.lake/packages"
shopt -s dotglob
for src in "$OMA_FC_TEMPLATE"/*; do
  [[ -d $src && ${src##*/} != .lake ]] || continue
  ln -s "$src" "$OMA_FC/${src##*/}"
done
exec bash tools/check.sh "$1"
