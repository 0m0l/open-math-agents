#!/usr/bin/env bash
# Offline preview: bash tools/mirror_publish_dir.sh --dry-run DIR
set +xv
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ ${1:-} == --dry-run && $# == 2 ]]; then
  exec python3 -I "$here/mirror_artifact.py" dry-run "$2"
elif [[ $# == 1 && $1 != -* ]]; then
  exec bash "$here/mirror_snapshot.sh" --publish-dir "$1"
fi
echo 'usage: mirror_publish_dir.sh [--dry-run] DIR' >&2
exit 2
