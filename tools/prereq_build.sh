#!/usr/bin/env bash
# Runs inside tools/prereq_store.py's sandbox, never next to a submission. Builds, or replays, ONE prerequisite module
# (a merged statement or reduction, or a formal-conjectures problem) from main's own source.
#   prereq_build.sh build  <module>   compile it in a private copy of the project; its files go to /work/out
#   prereq_build.sh replay <module>   have Lean's kernel check the compiled file's declarations again (leanchecker)
# The project is prepared as tools/check.sh prepares it, with check.sh's own configure_library, so that `lake build`
# in a later check finds the module up to date. If the two ever differed, Lake would simply build it again there.
set -euo pipefail
MODE=$1 MODULE=$2 ROOT=/work/root FC=$OMA_FC
cd "$FC"
if [[ $MODE == replay ]]; then
  LEAN_PATH=.lake/build/lib/lean
  for lib in .lake/packages/*/.lake/build/lib/lean; do LEAN_PATH+=":$lib"; done
  export LEAN_PATH
  exec leanchecker "$MODULE"
fi
find "$OMA_FC_TEMPLATE" -mindepth 1 -maxdepth 1 ! -type d -exec cp -a -t "$FC" -- {} +
cp -a "$OMA_FC_TEMPLATE/.lake/build" "$FC/.lake/build"
eval "$(sed -n '/^configure_library() {$/,/^}$/p' "$ROOT/tools/check.sh")"
declare -F configure_library > /dev/null
# (check.sh configures a library when main has its folder, and main always has both)
mkdir -p "$ROOT/reductions" "$ROOT/statements" 2>/dev/null || [[ -d $ROOT/reductions && -d $ROOT/statements ]]
configure_library reductions OMAReductions
configure_library statements OMAStatements
cp -r /work/sources/. "$FC/"
lake build "$MODULE"
python3 -I "$ROOT/tools/prereq_store.py" harvest "$MODULE" "$FC/.lake/build" /work/out
