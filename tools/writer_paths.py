"""Determine whether an unresolved review's immutable Git head contains a candidate file."""
import json
import re
import subprocess
from merger_turn import different_problem


# A large repository can take seconds to resolve each group of tree lookups.
MAX_LOOKUPS = 24


def github_files(repo, pairs):
    owner, name = repo.split('/')
    heads = list(dict.fromkeys(head for head, _ in pairs))
    head_keys = {head: f'h{i}' for i, head in enumerate(heads)}
    fields = [f'{alias}:object(oid:{json.dumps(head)}){{__typename oid}}' for head, alias in head_keys.items()]
    for i, (head, path) in enumerate(pairs):
        fields.append(f'f{i}:object(expression:{json.dumps(head + ":" + path)}){{oid}}')
    query = ('query($owner:String!,$name:String!){repository(owner:$owner,name:$name){nameWithOwner ' +
             ' '.join(fields) + '}}')
    payload = json.dumps({'query': query, 'variables': {'owner': owner, 'name': name}})
    reply = subprocess.run(['bash', '-c', 'gh api graphql --input -'], input=payload, text=True,
                           capture_output=True, timeout=8, check=True)
    return parse_files(repo, pairs, head_keys, json.loads(reply.stdout))


def parse_files(repo, pairs, head_keys, reply):
    # A null path is evidence only in a complete, error-free answer for a
    # positively identified commit in the requested repository.
    data = (reply.get('data') or {}).get('repository') or {}
    if reply.get('errors') or (data.get('nameWithOwner') or '').casefold() != repo.casefold():
        return {}
    result = {}
    for i, (head, path) in enumerate(pairs):
        alias = f'f{i}'
        if data.get(head_keys[head]) != {'__typename': 'Commit', 'oid': head} or alias not in data:
            continue
        entry = data[alias]
        if entry is None:
            result[head, path] = False
        elif isinstance(entry, dict) and re.fullmatch(r'[0-9a-f]{40}', entry.get('oid') or ''):
            result[head, path] = True
    return result


def refresh(repo, turns, rows, presence, read=github_files):
    # At most one bounded request per tick, outside both publication locks.
    # Retain positive as well as negative answers so an existing file doesn't
    # consume the read allowance on every pass.
    unresolved = sorted({turn for turn in turns if not turn.path and turn.head})
    active_heads = {turn.head for turn in unresolved}
    active_paths = {row['path'] for row in rows}
    for pair in list(presence):
        if pair[0] not in active_heads or pair[1] not in active_paths:
            del presence[pair]
    requested = {}
    for row in rows:
        for turn in unresolved:
            if different_problem(turn.problem, row['path']):
                continue
            pair = (turn.head, row['path'])
            if (not turn.number or turn.number < row['pr']) and pair not in presence:
                requested[pair] = None
            if len(requested) >= MAX_LOOKUPS:
                break
        if len(requested) >= MAX_LOOKUPS:
            break
    if requested:
        try:
            presence.update(read(repo, list(requested)))
        except (OSError, ValueError, subprocess.SubprocessError):
            pass  # Unknown paths retain their place in the filing order.
