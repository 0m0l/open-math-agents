"""Validate a bounded group using one positively matched GitHub state read."""
from dataclasses import dataclass
import re


@dataclass(frozen=True)
class Validation:
    main: str
    current: frozenset


def query_for(numbers):
    numbers = sorted(set(numbers))
    if not 1 <= len(numbers) <= 32 or any(type(n) is not int or not 0 < n < 2**31 for n in numbers):
        raise ValueError('expected 1 to 32 pull request numbers')
    fields = ' '.join(f'p{number}:pullRequest(number:{number}){{number state isDraft baseRefName headRefOid}}'
                      for number in numbers)
    return ('query($owner:String!,$name:String!){ repository(owner:$owner,name:$name){ nameWithOwner '
            'ref(qualifiedName:"refs/heads/main"){name target{oid}} ' + fields + ' }}')


# Intake batch (tools/merger_intake.py, switch .github/merger-intake): the same bounded read, with what a review needs
# in place of its own pulls/<n>, pulls/<n>/files and head fetch. A second query reads the one changed file's blob at
# the head (blob_query_for), once the first has named it.
INTAKE_FIELDS = ('number state isDraft baseRefName headRefOid createdAt title body url changedFiles '
                 'author{__typename login} labels(first:10){totalCount nodes{name} pageInfo{hasNextPage}} '
                 'files(first:2){totalCount nodes{path changeType}}')
_PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'\-]+\.lean")


def intake_query_for(numbers):
    query = query_for(numbers)
    return query.replace('{number state isDraft baseRefName headRefOid}', '{' + INTAKE_FIELDS + '}')


def blob_query_for(items):
    """items: (pr, head, path); path is a checked file name only (no quote or backslash can reach the expression)"""
    items = sorted(set(items))
    if not 1 <= len(items) <= 32:
        raise ValueError('expected 1 to 32 blobs')
    fields = []
    for pr, head, path in items:
        if (type(pr) is not int or not 0 < pr < 2**31 or not re.fullmatch(r'[0-9a-f]{40}', head)
                or not _PATH.fullmatch(path)):
            raise ValueError('bad blob request')
        fields.append(f'b{pr}:object(expression:"{head}:{path}"){{__typename ... on Blob{{oid byteSize isBinary isTruncated text}}}}')
    return ('query($owner:String!,$name:String!){ repository(owner:$owner,name:$name){ nameWithOwner '
            + ' '.join(fields) + ' }}')


def validate(repo, response, reviews):
    """Missing or malformed responses cannot authorize publishing a chain."""
    try:
        repository = response['data']['repository']
        main_ref = repository['ref']
        main = main_ref['target']['oid']
        if (response.get('errors') or repository['nameWithOwner'] != repo or main_ref['name'] != 'main'
                or not re.fullmatch(r'[0-9a-f]{40}', main)):
            return None
        matches = set()
        for review in reviews:
            row = repository[f'p{review.pr}']
            if (type(row['number']) is not int or row['number'] != review.pr or not re.fullmatch(r'[0-9a-f]{40}', row['headRefOid'])
                    or row['state'] not in ('OPEN', 'CLOSED', 'MERGED') or type(row['isDraft']) is not bool
                    or not isinstance(row['baseRefName'], str)):
                return None
            if row['state'] == 'OPEN' and not row['isDraft'] and row['baseRefName'] == 'main' and row['headRefOid'] == review.head:
                matches.add((review.pr, review.head))
        return Validation(main, frozenset(matches))
    except (AttributeError, KeyError, TypeError, ValueError):
        return None
