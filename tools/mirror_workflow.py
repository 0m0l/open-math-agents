#!/usr/bin/env python3
"""Embed trusted tools, checkout recovery, and artifact fallback; --check in tests; --check-base asserts the hand-maintained base workflow."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]


def check_base():
    text = (root / '.github/workflows/mirror-base.yml').read_text()
    steps = {block.split('\n', 1)[0]: block for block in text.split('      - name: ')[1:]}
    build = steps['Build a base artifact without R2 credentials']
    checkpoint = steps['Save the unchecked base checkpoint']
    check = steps['Check the base artifact without R2 credentials']
    final = steps['Save the verified base and manifest']
    assert '    timeout-minutes: 355\n' in text
    assert sum(map(int, re.findall(r'^        timeout-minutes: (\d+)$', text, re.M))) <= 355
    assert 'OMA_MIRROR_BASE_PHASE: build' in build and 'OMA_MIRROR_BASE_PHASE: check' in check
    assert '-f "$OMA_MIRROR_STATE/unchecked/base.bundle"' in build
    assert '-f "$OMA_MIRROR_STATE/unchecked/unchecked.json"' in build
    assert "echo 'unchecked=true' >> \"$GITHUB_OUTPUT\"" in build
    assert "always() && steps.artifact_build.outputs.unchecked == 'true'" in checkpoint
    assert 'name: mirror-base-unchecked\n' in checkpoint and '/state/unchecked/' in checkpoint
    assert "success() && steps.artifact_check.outcome == 'success'" in final
    assert 'name: mirror-base\n' in final and '/artifact/' in final and 'unchecked/' not in final
    assert text.index(build) < text.index(checkpoint) < text.index(check) < text.index(final)
    for block in (build, check):
        assert 'OMA_MIRROR_STORE: dir' in block and 'secrets.' not in block
    for block in (checkpoint, final):
        assert 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' in block
        assert 'retention-days: 3' in block and 'compression-level: 0' in block
        assert 'if-no-files-found: error' in block
    assert 'OMA_MIRROR_BASE_PHASE' not in steps['Build and publish a new base']
    assert '24 GiB disk headroom' in text and 'mirror_artifact.py workspace' in text


check_base()
if '--check-base' in sys.argv:
    sys.exit(0)

yaml = root / '.github/workflows/batch-pr.yml'
start = '      # BEGIN mirror bootstrap (tools/mirror_workflow.py)\n'
end = '      # END mirror bootstrap\n'
block = '''      - name: Prepare mirror bootstrap
        id: mirror_boot
        if: ${{ env.OMA_MIRROR_URL != '' }}
        env:
          NOLOCAL: ${{ steps.nolocal.outputs.nolocal }}
        run: |
          if [[ $NOLOCAL == 1 ]]; then
            mkdir -p /mnt/oma
          else
            sudo mkdir -p /mnt/oma && sudo chown "$(id -u):$(id -g)" /mnt/oma
          fi
          mkdir -p "$RUNNER_TEMP/oma-bootstrap"
          echo "day=$(date -u +%Y%m%d)" >> "$GITHUB_OUTPUT"
'''
def helper(name):
    text = (root / 'tools' / name).read_text()
    if name != 'batch_lib.sh':
        return text
    # ws_cache_fetch.sh sources batch_lib.sh beside it: only the functions it uses, without their comments.
    found = [re.search(rf'^{f}\(\) \{{.*?^\}}\n', text, re.M | re.S) for f in ('_map_throttled', 'git_told', 'git_wait')]
    if not all(found):
        sys.exit('batch_lib.sh: a function of ws_cache_fetch.sh was not found')
    return re.sub(r'^ *#.*\n|(?<=\) \{)  #.*|   # \(.*', '', ''.join(m[0] for m in found), flags=re.M)


for name in ('ws_mirror_fetch.sh', 'ws_cache_fetch.sh', 'batch_lib.sh', 'mirror_manifest.py'):
    block += f'          cat > "$RUNNER_TEMP/oma-bootstrap/{name}" <<\'OMA_BOOTSTRAP_EOF\'\n'
    block += ''.join(('          ' + line if line else '') + '\n' for line in helper(name).splitlines())
    block += '          OMA_BOOTSTRAP_EOF\n'
fallback_guard = "env.OMA_MIRROR_URL != '' && steps.co3.outcome != 'failure' && steps.stagger.outputs.past != '1' && steps.ws_reuse.outputs.ok != '1'"
recovery_guard = "env.OMA_MIRROR_URL != '' && steps.co3.outcome == 'failure'"
fallback = '''      - name: Main from the mirror
        id: mirror
        if: ${{ FALLBACK_GUARD }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          OMA_MIRROR_R2_READ_KEY_ID: ${{ secrets.OMA_MIRROR_R2_READ_KEY_ID }}
          OMA_MIRROR_R2_READ_SECRET: ${{ secrets.OMA_MIRROR_R2_READ_SECRET }}
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror
      - uses: actions/cache/restore@v4
        id: mirror_cache
        if: ${{ FALLBACK_GUARD && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') }}
        continue-on-error: true
        timeout-minutes: 10
        with:
          path: /mnt/oma/ws/.git
          key: oma-ws-v1-${{ steps.mirror_boot.outputs.day }}
          restore-keys: oma-ws-v1-
      - name: Main from the fallback cache
        id: mirror_cache_use
        if: ${{ FALLBACK_GUARD && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') && steps.mirror_cache.outputs.cache-matched-key != '' }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          RESTORED: ${{ steps.mirror_cache.outputs.cache-matched-key }}
          TODAY: ${{ steps.mirror_boot.outputs.day }}
          WS_FETCH_BUDGET: "200"
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" cache
'''.replace('FALLBACK_GUARD', fallback_guard)
# Recover before any step needs checkout files. Reuse the same mirror/cache policy, but an exhausted checkout
# cannot take artifacts, check lane counts, or load pinned-build metadata yet. All four steps are OFF-inert.
recovery = fallback.replace(fallback_guard, recovery_guard)
for old, new in (('mirror_cache_use', 'co_cache_use'), ('mirror_cache', 'co_cache'), ('mirror', 'co_mirror')):
    recovery = recovery.replace(f'id: {old}\n', f'id: {new}\n').replace(f'steps.{old}.', f'steps.{new}.')
recovery = recovery.replace('name: Main from', 'name: Recover checkout from')
recovery = recovery.replace('        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror\n', '''        run: |
          # A failed checkout can leave .git and partial files; none is a successful trusted checkout.
          shopt -s dotglob nullglob
          rm -rf -- "${GITHUB_WORKSPACE:?}/"*
          bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror
''')
recovery = recovery.replace('        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" cache\n', '''        run: |
          # A failed mirror can leave .git before the sparse checkout files finish moving.
          shopt -s dotglob nullglob
          rm -rf -- "${GITHUB_WORKSPACE:?}/"*
          bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" cache
''')
recovery += '''      - name: Require a recovered checkout
        id: co_ready
        if: ${{ RECOVERY_GUARD }}
        env:
          READY: ${{ (steps.co_mirror.outcome == 'success' && steps.co_mirror.outputs.ok == '1') || (steps.co_cache_use.outcome == 'success' && steps.co_cache_use.outputs.ok == '1') }}
        run: |
          [[ $READY == true ]] || { echo "::error title=batch-pr::checkout retries and mirror/cache checkout recovery failed"; exit 1; }
'''.replace('RECOVERY_GUARD', recovery_guard)
# Validation can reject an artifact after take reported success. Clear its WS before installing another source.
fallback = fallback.replace('        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror\n', '''        run: |
          bash .github/main_clone.sh clean
          bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror
''')
text = yaml.read_text()
updated = text
for begin, finish, body in ((start, end, block), (
        '      # BEGIN checkout recovery (tools/mirror_workflow.py)\n', '      # END checkout recovery\n', recovery), (
        '      # BEGIN mirror fallback (tools/mirror_workflow.py)\n', '      # END mirror fallback\n', fallback)):
    a, rest = updated.split(begin, 1)
    _, b = rest.split(finish, 1)
    updated = a + begin + body + finish + b
if '--check' in sys.argv:
    if text != updated:
        sys.exit('mirror bootstrap is out of date: run python3 tools/mirror_workflow.py')
else:
    yaml.write_text(updated)
