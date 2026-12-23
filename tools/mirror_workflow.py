#!/usr/bin/env python3
"""Embed trusted bootstrap tools before checkout. Run after changing a helper or manifest reader; --check in tests."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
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
block += '''      - name: Main from the mirror
        id: mirror
        if: ${{ env.OMA_MIRROR_URL != '' }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          OMA_MIRROR_R2_READ_KEY_ID: ${{ secrets.OMA_MIRROR_R2_READ_KEY_ID }}
          OMA_MIRROR_R2_READ_SECRET: ${{ secrets.OMA_MIRROR_R2_READ_SECRET }}
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" mirror
      - uses: actions/cache/restore@v4
        id: mirror_cache
        if: ${{ env.OMA_MIRROR_URL != '' && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') }}
        continue-on-error: true
        timeout-minutes: 10
        with:
          path: /mnt/oma/ws/.git
          key: oma-ws-v1-${{ steps.mirror_boot.outputs.day }}
          restore-keys: oma-ws-v1-
      - name: Main from the fallback cache
        id: mirror_cache_use
        if: ${{ env.OMA_MIRROR_URL != '' && (steps.mirror.outcome != 'success' || steps.mirror.outputs.ok != '1') && steps.mirror_cache.outputs.cache-matched-key != '' }}
        continue-on-error: true
        timeout-minutes: 25
        env:
          URL: https://github.com/${{ github.repository }}
          RESTORED: ${{ steps.mirror_cache.outputs.cache-matched-key }}
          TODAY: ${{ steps.mirror_boot.outputs.day }}
          WS_FETCH_BUDGET: "200"
        run: bash "$RUNNER_TEMP/oma-bootstrap/ws_mirror_fetch.sh" cache
'''
text = yaml.read_text()
a, rest = text.split(start, 1)
_, b = rest.split(end, 1)
updated = a + start + block + end + b
if '--check' in sys.argv:
    if text != updated:
        sys.exit('mirror bootstrap is out of date: run python3 tools/mirror_workflow.py')
else:
    yaml.write_text(updated)
