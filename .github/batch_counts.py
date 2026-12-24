"""One line for the page of a batch-check run: what the round before it met and gave (tools/batch_census.sh, which has read
its artifacts: no job of a round sees the others). batch_counts.py DIR: DIR/prev is its census, DIR/s<n> the
newest artifact of each job. A number that a job did not report is "unknown", never 0."""
import json
import sys
from pathlib import Path


def rows(path):
    try:
        return [row.split("\t") for row in path.read_text("utf-8").splitlines()]
    except (OSError, UnicodeError):
        return None


def total(parts):
    """The sum of [(number, whether it is all of it)], one for each job."""
    known, missing = sum(number for number, _ in parts), sum(not whole for _, whole in parts)
    if not missing:
        return str(known)
    return f"unknown ({f'at least {known}, ' if known else ''}{missing} of {len(parts)} jobs did not report)"


def line(top):
    census, chosen = rows(top / "prev/met.tsv"), rows(top / "prev/round.tsv")
    run = census[0][0] if census else None
    met = [(row, True) for row in census or ()] or [((run, 0, 0), False)]
    jobs = {}
    for job, number, head, *_ in chosen or ():
        jobs.setdefault(job, set()).add((number, head))
    killed, handed, given = ([] if census or jobs else [(0, False)] for _ in range(3))
    since = int(rows(top / "prev/round-at")[0][0]) if jobs else 0
    for job, keys in jobs.items():
        here = top / f"s{job}"
        own = rows(here / "met.tsv")
        ours = bool(run and own and own[0][0] == run)       # (else the artifact of an older round)
        whole = ours and (here / "ended").exists()          # (else the job was lost after this upload)
        met.append((own[0], True) if ours else ((run, 0, 0), False))
        verdicts = [json.loads(row) for row in (here / "verdicts.jsonl").read_text("utf-8").splitlines()] if ours else ()
        killed.append((len(rows(here / "killed") or ()) if ours else 0, whole))
        handed.append((len(rows(here / "alone.tsv") or ()) if ours else 0, whole))
        given.append((len({(str(v["pr"]), v["head"]) for v in verdicts if v["t"] >= since and v["verdict"] != "fault"} & keys), whole))
    git, rest = (total([(int(row[place]), whole) for row, whole in met]) for place in (1, 2))
    return (f"- The round before this one (run {run or 'unknown'}, {sum(map(len, jobs.values()))} pull requests, {len(jobs)} jobs): "
            f"GitHub 429 answers: Git {git}, REST {rest}; checks killed for memory: {total(killed)}; "
            f"checks handed to the next round: {total(handed)}; verdicts given: {total(given)}")


if __name__ == "__main__":
    print(line(Path(sys.argv[1])))
