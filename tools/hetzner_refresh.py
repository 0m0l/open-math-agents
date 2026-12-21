#!/usr/bin/env python3
"""Refresh the trusted SSH roster once. Schedule every five minutes on the coordinator."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import hetzner_export


def fingerprint(path):
    info = path.stat(follow_symlinks=False)
    if not stat.S_ISREG(info.st_mode) or not info.st_size:
        raise ValueError('expected an existing regular file')
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def refresh(accounts, db):
    original = fingerprint(accounts)
    database = fingerprint(db)[:2]
    if original[:2] == database:
        raise ValueError('the roster must be separate from the database')
    # Serialize timer/manual runs using the trusted roster, never a SQLite lock.
    with accounts.open('rb') as roster, tempfile.TemporaryDirectory(dir=db.parent, prefix='.ssh-refresh-') as tmp:
        fcntl.flock(roster, fcntl.LOCK_EX | fcntl.LOCK_NB)
        staged = Path(tmp) / 'keys.ndjson'
        counts = dict(unavailable=0, mismatched=0)
        records = hetzner_export.keys(argparse.Namespace(accounts=accounts), refresh=counts)
        summary = hetzner_export.publish(staged, records)
        digest = hashlib.sha256()
        rows = 0
        with staged.open('rb') as data:
            for line in data:
                digest.update(line)
                rows += 1
                if json.loads(line).get('unavailable'):
                    counts['unavailable'] += 1
        if rows == counts['unavailable'] or rows != summary['rows'] or digest.hexdigest() != summary['sha256']:
            raise ValueError('incomplete export')
        if fingerprint(accounts) != original or fingerprint(db)[:2] != database:
            raise ValueError('input changed')
        # The admin operation verifies this pin again before applying the snapshot.
        # Neither the GitHub session nor server secrets belong in its environment.
        subprocess.run(
            ['node', TOOLS / 'hetzner/admin.mjs', db, 'refresh-keys', staged, digest.hexdigest()],
            env={'PATH': os.environ['PATH']}, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL, check=True)
    return dict(accounts=rows, **counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--accounts', type=Path, required=True)
    parser.add_argument('--db', type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        os.environ['GH_PROMPT_DISABLED'] = '1'
        counts = refresh(args.accounts.absolute(), args.db.absolute())
    except BlockingIOError:
        sys.exit('SSH refresh busy. Retry on the next timer tick.')
    except subprocess.CalledProcessError as error:
        if error.returncode == 2:
            sys.exit('SSH refresh applied with conflicting keys withheld. Review account bindings.')
        sys.exit('SSH refresh failed at coordinator. Check the operator configuration and retry.')
    except (OSError, ValueError, KeyError, TypeError):
        sys.exit('SSH refresh failed. Check the trusted roster, staging storage and database.')
    if counts['unavailable'] or counts['mismatched']:
        sys.exit('SSH refresh applied with degraded coverage. Review required. ' + json.dumps(counts))
    print(json.dumps({'accounts': counts['accounts']}))
