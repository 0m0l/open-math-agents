"""Read exact public GitHub refs immediately before the trusted writer runs."""
import json
import os
import re
import subprocess
import sys


def packet(line):
    return f"{len(line) + 4:04x}".encode("ascii") + line


class NoAdvertisement(ValueError):
    """curl timed out before it received an HTTP response."""


def advertised_refs(origin, repository, refs, *, group_retry=False):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("invalid repository")
    url = f"https://github.com/{repository}"
    if origin not in (url, url + ".git"):
        raise ValueError("origin does not match the public repository")
    if not refs or any(not re.fullmatch(r"refs/heads/main|refs/pull/[1-9][0-9]*/(?:head|merge)", ref) for ref in refs):
        raise ValueError("invalid requested ref")
    # Git protocol v2 ls-refs. Ask the server to filter the advertisement.
    # An ordinary ls-remote filters all advertised pull refs on the client.
    prefixes = b"".join(packet(f"ref-prefix {ref}\n".encode("ascii")) for ref in refs)
    request = packet(b"command=ls-refs\n") + b"0001" + prefixes + b"0000"
    # An entire publication wave falls back to a refetch if its filtered
    # advertisement times out. Give grouped main reads a little longer.
    # Single checks and alternate_refs keep their existing deadlines.
    seconds = 8 if len(refs) > 1 and "refs/heads/main" in refs else 3
    if group_retry:
        if seconds != 8:
            raise ValueError("not a publication group")
        seconds = 12  # the writer's existing ls-remote fallback budget
    result = subprocess.run([
        "curl", "--disable", "--silent", "--fail", "--proto", "=https",
        "--connect-timeout", "2", "--max-time", str(seconds), "--max-filesize", str(1024 * len(refs)),
        "-H", "Content-Type: application/x-git-upload-pack-request",
        "-H", "Accept: application/x-git-upload-pack-result",
        "-H", "Git-Protocol: version=2", "--data-binary", "@-",
        "--write-out", "\n%{http_code} %{content_type}", url + ".git/git-upload-pack",
    ], input=request, stdout=subprocess.PIPE, timeout=seconds + 1)
    end = b"0000\n200 application/x-git-upload-pack-result"
    if result.returncode == 28 and result.stdout in (b"", b"\n000 "):
        raise NoAdvertisement("no response before timeout")
    if result.returncode or not result.stdout.endswith(end):
        raise ValueError("incomplete advertisement")
    live = {}
    for line in result.stdout[:-len(end)].splitlines(keepends=True):
        fields = re.fullmatch(rb"[0-9a-f]{4}([0-9a-f]{40}) ([!-~]+)\n", line)
        if not fields or packet(line[4:]) != line:
            raise ValueError("invalid ref packet")
        head, ref = (field.decode("ascii") for field in fields.groups())
        # ls-refs takes prefixes. A grouped lookup for main may also return,
        # for example, refs/heads/main-old. It says nothing about an exact ref.
        if len(refs) > 1 and ref not in refs and any(ref.startswith(prefix) for prefix in refs):
            continue
        if ref not in refs or ref in live:
            raise ValueError("unexpected or repeated ref")
        live[ref] = head
    return live


def publication_refs(origin, repository, refs):
    # After an unanswered public request, spend the second read on the
    # same exact prefixes. An ordinary ls-remote can transfer every pull
    # ref before filtering locally. Never combine two advertisements.
    try:
        return advertised_refs(origin, repository, refs)
    except NoAdvertisement:
        if len(refs) < 2 or "refs/heads/main" not in refs:
            raise
    try:
        live = advertised_refs(origin, repository, refs, group_retry=True)
        if "refs/heads/main" not in live or "0" * 40 in live.values():
            raise ValueError("invalid second advertisement")
        return live
    except (OSError, ValueError, subprocess.SubprocessError):
        # Both live reads spent. The caller must use an atomic fetch.
        sys.exit(75)


def matches(origin, repository, pr, head, *, classify=False):
    if not re.fullmatch(r"[1-9][0-9]*", pr) or not re.fullmatch(r"[0-9a-f]{40}", head):
        return False
    ref = f"refs/pull/{pr}/head"
    try:
        return advertised_refs(origin, repository, [ref]).get(ref) == head
    except NoAdvertisement:
        if classify:
            raise
        return False
    except ValueError:
        return False


def alternate_refs(origin, repository, numbers):
    """Resolve an omitted pull ref only on agreement of independent live refs."""
    if not 1 <= len(numbers) <= 64 or any(not re.fullmatch(r"[1-9][0-9]{0,8}", n) for n in numbers):
        raise ValueError("invalid pull numbers")
    refs = [f"refs/pull/{n}/{kind}" for n in numbers for kind in ("head", "merge")]
    live = advertised_refs(origin, repository, refs)
    missing = {n: live[f"refs/pull/{n}/merge"] for n in numbers
               if f"refs/pull/{n}/head" not in live and f"refs/pull/{n}/merge" in live}
    return confirmed_heads(repository, missing)


def confirmed_heads(repository, missing):
    """The live pull and fork must agree with the advertised merge's second parent."""
    heads = {}
    if not missing:
        return heads
    # Look up the Git-advertised merge object by immutable ID. A PR cached
    # at an old revision cannot authorize it if the contributor branch moved.
    fields = []
    for n, merge in missing.items():
        fields.append(f"p{n}:pullRequest(number:{n})" + """{number state isDraft baseRefName headRefOid
            headRefName headRepository{nameWithOwner} headRef{name repository{nameWithOwner} target{oid}}}""")
        fields.append(f'm{n}:object(oid:"{merge}")' + "{... on Commit{oid parents(first:3){totalCount nodes{oid}}}}")
    owner, name = repository.split("/")
    query = ("query($owner:String!,$name:String!){repository(owner:$owner,name:$name){nameWithOwner "
             + " ".join(fields) + "}}")
    body = dict(query=query, variables=dict(owner=owner, name=name))
    response = subprocess.run(["bash", "-c", "gh api graphql --hostname github.com --input -"],
                              input=json.dumps(body), capture_output=True, text=True, timeout=8, check=True)
    answer = json.loads(response.stdout)
    if answer.get("errors") or answer["data"]["repository"]["nameWithOwner"] != repository:
        raise ValueError("incomplete repository response")
    data = answer["data"]["repository"]
    for n, merge in missing.items():
        pr, obj = data[f"p{n}"], data[f"m{n}"]
        if not pr or not obj or not pr["headRef"] or not pr["headRepository"]:
            continue
        source, head, parents = pr["headRef"], pr["headRefOid"], obj["parents"]
        if (type(pr["number"]) is int and pr["number"] == int(n) and pr["state"] == "OPEN" and pr["isDraft"] is False
                and pr["baseRefName"] == "main" and re.fullmatch(r"[0-9a-f]{40}", head)
                and pr["headRefName"] and pr["headRefName"] == source["name"]
                and re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", pr["headRepository"]["nameWithOwner"])
                and source["repository"]["nameWithOwner"] == pr["headRepository"]["nameWithOwner"]
                and source["target"]["oid"] == head and obj["oid"] == merge
                and parents["totalCount"] == 2 and len(parents["nodes"]) == 2
                and parents["nodes"][1]["oid"] == head):
            heads[f"refs/pull/{n}/head"] = head
    return heads


def open_head(pr, n):
    """The head GitHub's API gives for an open, non-draft pull request into main, when its branch is at that commit."""
    if not pr:
        return None
    head, source = pr["headRefOid"], pr["headRef"]
    if (type(pr["number"]) is int and pr["number"] == n and pr["state"] == "OPEN" and pr["isDraft"] is False
            and pr["baseRefName"] == "main" and isinstance(head, str) and re.fullmatch(r"[0-9a-f]{40}", head)
            and source and pr["headRefName"] and source["name"] == pr["headRefName"]
            and source["target"]["__typename"] == "Commit" and source["target"]["oid"] == head):
        return head
    return None


def ask_api(body, run=None):
    if run is None:
        run = lambda data: subprocess.run(["bash", "-c", "gh api graphql --hostname github.com --input -"],
                                          input=data, capture_output=True, text=True, timeout=8, check=True).stdout
    return json.loads(run(body))


def late_refs(origin, repository, asked, run=None):
    """22 Dec: GitHub never updated refs/pull/<n>/head of some pull requests (65 of 630 queued rows, some for a day):
    the ref is missing, or still at an earlier commit of the same pull request. Every finished review of one was lost.
    Asked "<n>:<head>:<ref>" (<ref>: the commit Git gives for the ref now, "-" when it has none), this lists <head> only
    when the API says that it is the open pull request's head and its branch's commit now, and <ref> is "-" or one of
    the pull request's own commits before <head>. A ref at any other commit may be a newer push: not listed."""
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("invalid repository")
    url = f"https://github.com/{repository}"
    if origin not in (url, url + ".git"):
        raise ValueError("origin does not match the public repository")
    rows = [re.fullmatch(r"([1-9][0-9]{0,8}):([0-9a-f]{40}):(-|[0-9a-f]{40})", row) for row in asked]
    if not 1 <= len(rows) <= 64 or not all(rows):
        raise ValueError("invalid request")
    fields = [f"p{n}:pullRequest(number:{n})" + "{number state isDraft baseRefName headRefOid "
              "headRefName headRef{name target{__typename oid}} commits(last:100){nodes{commit{oid}}}}"
              for n in dict.fromkeys(row[1] for row in rows)]
    owner, name = repository.split("/")
    query = ("query($owner:String!,$name:String!){repository(owner:$owner,name:$name){nameWithOwner "
             + " ".join(fields) + "}}")
    answer = ask_api(json.dumps(dict(query=query, variables=dict(owner=owner, name=name))), run)
    if answer.get("errors") or answer["data"]["repository"]["nameWithOwner"] != repository:
        raise ValueError("incomplete repository response")
    live = {}
    for row in rows:
        n, head, seen = row.groups()
        pr = answer["data"]["repository"][f"p{n}"]
        if open_head(pr, int(n)) != head:
            continue
        own = [node["commit"]["oid"] for node in pr["commits"]["nodes"]]
        if seen == "-" or (own and own[-1] == head and seen in own[:-1]):
            live[f"refs/pull/{n}/head"] = head
    return live


def api_refs(origin, repository, refs, run=None):
    """16 Dec: the same "<sha>\t<ref>" lines as a Git ref read, from one GraphQL query (the API budget was 97% unused
    while GitHub refused or timed out the merger's Git reads). Only an open, non-draft pull request into main whose
    head branch still points at headRefOid is listed; any other answer omits the ref, as an absent Git ref would.
    A malformed or partial reply lists nothing (exit 1)."""
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("invalid repository")
    url = f"https://github.com/{repository}"
    if origin not in (url, url + ".git"):
        raise ValueError("origin does not match the public repository")
    if not 1 <= len(refs) <= 64 or any(not re.fullmatch(r"refs/heads/main|refs/pull/[1-9][0-9]{0,8}/head", r) for r in refs):
        raise ValueError("invalid requested ref")
    numbers = sorted({int(r.split("/")[2]) for r in refs if r.startswith("refs/pull/")})
    fields = [f"p{n}:pullRequest(number:{n})" + "{number state isDraft baseRefName headRefOid "
              "headRefName headRef{name target{__typename oid}}}" for n in numbers]
    owner, name = repository.split("/")
    query = ("query($owner:String!,$name:String!){repository(owner:$owner,name:$name){nameWithOwner "
             'main:ref(qualifiedName:"refs/heads/main"){name target{__typename oid}} ' + " ".join(fields) + "}}")
    body = json.dumps(dict(query=query, variables=dict(owner=owner, name=name)))
    answer = ask_api(body, run)
    if answer.get("errors") or answer["data"]["repository"]["nameWithOwner"] != repository:
        raise ValueError("incomplete repository response")
    data = answer["data"]["repository"]
    live = {}
    main = data["main"]
    if not (main and main["name"] == "main" and main["target"]["__typename"] == "Commit"
            and re.fullmatch(r"[0-9a-f]{40}", main["target"]["oid"])):
        raise ValueError("main unreadable")
    if "refs/heads/main" in refs:
        live["refs/heads/main"] = main["target"]["oid"]
    for n in numbers:
        head = open_head(data[f"p{n}"], n)
        if head:
            live[f"refs/pull/{n}/head"] = head
    return live


if __name__ == "__main__":
    try:
        origin = subprocess.check_output(["git", "-C", "base", "remote", "get-url", "origin"], text=True).strip()
        if sys.argv[1:2] == ["--alternate"]:
            for ref, head in alternate_refs(origin, os.environ["REPO"], sys.argv[2:]).items():
                print(f"{head}\t{ref}")
        elif sys.argv[1:2] == ["--api-refs"]:
            for ref, head in api_refs(origin, os.environ["REPO"], sys.argv[2:]).items():
                print(f"{head}\t{ref}")
        elif sys.argv[1:2] == ["--late-refs"]:
            for ref, head in late_refs(origin, os.environ["REPO"], sys.argv[2:]).items():
                print(f"{head}\t{ref}")
        elif sys.argv[1:2] in (["--group"], ["--paced-group"]):
            refs = sys.argv[2:]
            read = publication_refs if sys.argv[1] == "--paced-group" else advertised_refs
            live = read(origin, os.environ["REPO"], refs)
            if "refs/heads/main" not in live:
                sys.exit(1)
            for ref, head in live.items():
                print(f"{head}\t{ref}")
        else:
            try:
                current = matches(origin, os.environ["REPO"], os.environ["PR"], os.environ["HEAD_SHA"],
                                  classify=sys.argv[1:] == ["--classify-head"])
            except NoAdvertisement:
                # A first read with no HTTP reply may get an independent
                # check. A missing, conflicting or malformed reply cannot.
                sys.exit(75)
            sys.exit(0 if current else 1)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
        sys.exit(1)
