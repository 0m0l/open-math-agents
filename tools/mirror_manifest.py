#!/usr/bin/env python3
"""Strict, data-only base/chain manifest reader, also embedded in the trusted bootstrap."""
import datetime
import json
import re
import sys


def validate(m, fresh=False):
    def oid(value):
        assert isinstance(value, str) and re.fullmatch(r'[0-9a-f]{40}', value), 'bad tip'

    def bundle(b):
        assert isinstance(b, dict), 'bad bundle'
        assert re.fullmatch(r'[0-9a-f]{64}', b['sha256']), 'bad sha256'
        assert type(b['size']) is int and 0 < b['size'] <= 100 * 1024**3, 'bad size'

    assert isinstance(m, dict) and set(m) == {
        'base', 'chain', 'fetched_at', 'failures', 'created_at'
    }, 'bad manifest fields'
    bundle(m['base'])
    assert set(m['base']) == {'url', 'sha256', 'tip', 'size'}, 'bad base fields'
    assert m['base']['url'] == f"base/{m['base']['sha256']}.bundle", 'bad base URL'
    tip = m['base']['tip']
    oid(tip)
    assert isinstance(m['chain'], list), 'bad chain'
    seen = {tip}
    for inc in m['chain']:
        bundle(inc)
        assert set(inc) == {'from', 'to', 'url', 'sha256', 'size'}, 'bad chain fields'
        oid(inc['from'])
        oid(inc['to'])
        assert inc['url'] == f"inc/{inc['from'][:12]}-{inc['to'][:12]}.bundle", 'bad chain URL'
        assert inc['from'] == tip and inc['to'] not in seen, 'broken incremental chain'
        tip = inc['to']
        seen.add(tip)
    assert type(m['failures']) is int and m['failures'] >= 0, 'bad failure count'
    for field in ('created_at', 'fetched_at'):
        assert re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ', m[field]), 'bad ' + field
        timestamp = datetime.datetime.strptime(m[field], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=datetime.timezone.utc)
        if fresh:
            age = (datetime.datetime.now(datetime.timezone.utc) - timestamp).total_seconds()
            assert -300 <= age <= 6 * 3600, 'stale or future manifest'
    return m


if __name__ == '__main__':
    m = validate(json.load(open(sys.argv[1])), '--fresh' in sys.argv[2:])
    print('-', m['base']['tip'], m['base']['sha256'], m['base']['size'], m['base']['url'])
    for inc in m['chain']:
        print(inc['from'], inc['to'], inc['sha256'], inc['size'], inc['url'])
