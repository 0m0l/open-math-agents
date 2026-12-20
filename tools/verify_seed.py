"""Read-only comparison of a staged coordinator with the exact frozen Git tree."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys


def verify(repo, commit, database, manifest):
    if not re.fullmatch('[a-f0-9]{40}', commit) or not re.fullmatch('[a-f0-9]{64}', manifest):
        raise ValueError('full commit and export digest required')
    env = dict(os.environ, GIT_ALLOW_PROTOCOL='', GIT_NO_LAZY_FETCH='1', GIT_NO_REPLACE_OBJECTS='1')
    def git(*args):
        return subprocess.check_output(['git', '-C', repo, *args], env=env)
    if git('cat-file', '-t', commit) != b'commit\n':
        raise ValueError('not a commit')
    expected = {}
    # Enumerate independently of the exporter's path filter, including nested
    # or malformed Lean paths so unsupported inputs cannot disappear silently.
    for entry in git('ls-tree', '-r', '-z', commit, '--', 'proofs', 'statements', 'reductions').split(b'\0'):
        if not entry or not entry.lower().endswith(b'.lean'):
            continue
        meta, name = entry.decode().split('\t', 1)
        mode, kind, oid = meta.split()
        if mode not in ('100644', '100755') or kind != 'blob' or name in expected:
            raise ValueError('invalid Git member ' + name)
        expected[name] = oid
    if not expected:
        raise ValueError('empty source')
    db = sqlite3.connect(database.resolve().as_uri() + '?mode=ro', uri=True)
    counts, size, result = Counter(), 0, hashlib.sha256()
    try:
        db.execute('BEGIN')
        settings = dict(db.execute('SELECT k,v FROM hz_settings'))
        if settings.get('base') != commit or settings.get('catalogue') != manifest or settings.get('loading'):
            raise ValueError('wrong or incomplete seed')
        for path, sha, seq, oid, length, data in db.execute("""
            SELECT c.path,c.sha256,c.seq,b.git_blob,b.size,CAST(b.content AS BLOB)
            FROM hz_catalogue c LEFT JOIN sub_blobs b USING(sha256)
            WHERE c.generation=0 ORDER BY c.path"""):
            if (seq is not None or not isinstance(data, bytes) or len(data) != length
                    or expected.pop(path, None) != oid or hashlib.sha256(data).hexdigest() != sha
                    or hashlib.sha1(f'blob {length}\0'.encode() + data).hexdigest() != oid):
                raise ValueError('unmatched seed row ' + path)
            counts[path.split('/')[0]] += 1
            size += length
            result.update(f'{path}\0{oid}\0{sha}\n'.encode())
        if expected:
            raise ValueError(f'{len(expected)} missing files including {next(iter(expected))}')
    finally:
        db.close()
    return dict(commit=commit, catalogue=manifest, counts=dict(counts), bytes=size,
                index_sha256=result.hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('repo', 'commit', 'database', 'manifest'):
        parser.add_argument('--' + key, required=True, type=Path if key in ('repo', 'database') else str)
    try:
        print(json.dumps(verify(**vars(parser.parse_args())), sort_keys=True))
    except (ValueError, OSError, sqlite3.Error, subprocess.SubprocessError) as err:
        sys.exit(f'Seed rejected: {err}')
