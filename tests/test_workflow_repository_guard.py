#!/usr/bin/env python3
"""Every job that a schedule or a push starts names this repository in its condition.

A fork copies the workflows and can run them. There they have no work to do: the pull requests, the site's rights and
the secrets are here. A job without the condition would read its repository on every run and end with nothing done.

    python3 -I tests/test_workflow_repository_guard.py [directory of workflows]
"""
import pathlib
import re
import sys

import yaml

GUARD = "github.repository == 'lefttosolve2/open-math-agents'"
STARTS = {'schedule', 'push', 'workflow_run'}
# These two test the commit that was pushed, which is of use in a fork too. They have no schedule.
EXEMPT = {'test.yml', 'checker-staging.yml'}
# These name a status function, but also ask of the job they need what a skipped job never gives: a mode, a failure, or a
# result other than "skipped".
STOPPED = {('batch-pr.yml', 'setup_retry'), ('land-audit.yml', 'record'), ('pr-ingest.yml', 'next')}


def condition(job):
    text = str(job.get('if', '')).strip()
    inner = re.fullmatch(r'\$\{\{(.*)\}\}', text, re.S)
    return ' '.join((inner.group(1) if inner else text).split())


def closes_at_end(text):
    """True when the parenthesis that opens text closes only at its last character."""
    depth = 0
    quoted = False
    for i, char in enumerate(text):
        if char == "'":
            quoted = not quoted
        elif not quoted:
            depth += (char == '(') - (char == ')')
            if depth == 0:
                return i == len(text) - 1
    return False


def guarded(job):
    text = condition(job)
    if text == GUARD:
        return True
    if not text.startswith(GUARD + ' && '):
        return False
    rest = text[len(GUARD) + 4:]
    # "guard && a || b" would run on b alone: an "or" has to stand inside one pair of parentheses.
    return '||' not in rest or (rest.startswith('(') and closes_at_end(rest))


def unguarded(jobs):
    """Jobs that could run in a fork. A job is safe without the condition when it needs a safe job and names no status
    function: it is then skipped with the job it needs."""
    safe = {name for name, job in jobs.items() if guarded(job)}
    grown = True
    while grown:
        grown = False
        for name, job in jobs.items():
            needs = job.get('needs', [])
            needs = [needs] if isinstance(needs, str) else needs
            status = re.search(r'\b(always|failure|cancelled)\s*\(', condition(job))
            if name not in safe and not status and any(n in safe for n in needs):
                safe.add(name)
                grown = True
    return sorted(set(jobs) - safe)


def triggers(workflow):
    on = workflow.get('on', workflow.get(True))
    return {on} if isinstance(on, str) else set(on)


def check(directory):
    bad = []
    seen = 0
    for path in sorted(directory.glob('*.y*ml')):
        workflow = yaml.safe_load(path.read_text())
        if path.name in EXEMPT:
            if 'schedule' in triggers(workflow):
                bad.append(f'{path.name}: an exempt workflow must not have a schedule')
            continue
        if not triggers(workflow) & STARTS:
            continue
        seen += 1
        bad += [f'{path.name}: job {name}' for name in unguarded(workflow['jobs'])
                if (path.name, name) not in STOPPED]
    return seen, bad


def self_test():
    ok = [GUARD, '${{ ' + GUARD + ' }}', GUARD + " && github.ref == 'refs/heads/main'", GUARD + ' && (a || b)',
          GUARD + " && ((a || b) && c == ')')"]
    no = ['', 'a || ' + GUARD, GUARD + ' && a || b', GUARD + ' && (a) || (b)', GUARD + ' || a', '!(' + GUARD + ')',
          GUARD.replace('lefttosolve2', 'someone')]
    assert all(guarded({'if': text}) for text in ok)
    assert not any(guarded({'if': text}) for text in no)
    jobs = {'a': {'if': GUARD}, 'b': {'needs': 'a'}, 'c': {'needs': ['a'], 'if': 'always()'}, 'd': {}}
    assert unguarded(jobs) == ['c', 'd'], unguarded(jobs)


if __name__ == '__main__':
    self_test()
    default = pathlib.Path(__file__).resolve().parent.parent / '.github' / 'workflows'
    count, problems = check(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else default)
    if problems:
        print(f'these jobs can run in a fork; start their condition with: {GUARD}')
        sys.exit('\n'.join(problems))
    assert count, 'no workflow found'
    print(f'ok: {count} workflows with a schedule or a push name this repository in every job')
