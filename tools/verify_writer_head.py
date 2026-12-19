"""Read exact public GitHub refs immediately before the trusted writer runs."""
import http.client
import json
import os
import re
import socket
import subprocess
import sys
import urllib.parse


def packet(line):
    return f"{len(line) + 4:04x}".encode("ascii") + line


class NoAdvertisement(ValueError):
    """curl timed out before it received an HTTP response."""


def _is_safe_branch_ref(ref):
    if not re.fullmatch(r"refs/heads/[A-Za-z0-9._/-]+", ref):
        return False
    if ".." in ref or "//" in ref or "@{" in ref:
        return False
    if ref.endswith("/") or ref.endswith(".") or ref.endswith(".lock"):
        return False
    return all(part and part not in (".", "..") and not part.endswith(".lock") for part in ref.split("/")[2:])


def _validate_ref_request(origin, repository, refs, *, allow_branch_refs=False):
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("invalid repository")
    url = f"https://github.com/{repository}"
    if origin not in (url, url + ".git"):
        raise ValueError("origin does not match the public repository")
    if not refs or any(
        not (re.fullmatch(r"refs/heads/main|refs/pull/[1-9][0-9]*/(?:head|merge)", ref)
             or (allow_branch_refs and _is_safe_branch_ref(ref)))
        for ref in refs
    ):
        raise ValueError("invalid requested ref")
    return url, (8 if len(refs) > 1 and "refs/heads/main" in refs else 3)


def _service_post_json(service_url, payload, timeout_s):
    parsed = urllib.parse.urlsplit(service_url)
    if parsed.scheme not in ("http", "https") or not parsed.hostname:
        raise ValueError("invalid OMA_REF_SERVICE_URL")
    port = parsed.port or (443 if parsed.scheme == "https" else 80)
    endpoint = parsed.path.rstrip("/") + "/v1/ls-refs"
    body = json.dumps(payload).encode("utf-8")

    class _NoDelayHTTP(http.client.HTTPConnection):
        def connect(self):
            super().connect()
            if self.sock is not None:
                try:
                    self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                except OSError:
                    pass

    class _NoDelayHTTPS(http.client.HTTPSConnection):
        def connect(self):
            super().connect()
            if self.sock is not None:
                try:
                    self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                except OSError:
                    pass

    conn_cls = _NoDelayHTTPS if parsed.scheme == "https" else _NoDelayHTTP
    conn = conn_cls(parsed.hostname, port, timeout=timeout_s + 1)
    try:
        conn.request("POST", endpoint, body=body, headers={"Content-Type": "application/json"})
        resp = conn.getresponse()
        raw = resp.read()
    except (TimeoutError, socket.timeout, OSError, http.client.HTTPException) as exc:
        raise NoAdvertisement("ref service unreachable or timed out") from exc
    finally:
        conn.close()

    if resp.status == 504:
        raise NoAdvertisement("no response before timeout")
    if resp.status != 200:
        raise ValueError("incomplete advertisement")
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError("invalid service response")
    return data


def _validate_refs_map(refs_map, requested_refs):
    if not isinstance(refs_map, dict):
        raise ValueError("invalid service response")
    live = {}
    ref_set = set(requested_refs)
    for ref, head in refs_map.items():
        if ref not in ref_set or not isinstance(head, str) or not re.fullmatch(r"[0-9a-f]{40}", head) or head == "0" * 40:
            raise ValueError("unexpected or invalid ref")
        live[ref] = head
    return live


def _service_advertised_refs(service_url, origin, repository, refs, seconds):
    data = _service_post_json(service_url, {
        "origin": origin,
        "repository": repository,
        "refs": list(refs),
        "timeout_s": seconds,
    }, seconds)
    return _validate_refs_map(data.get("refs"), refs)


def advertised_refs_batch(items, *, direct=False, allow_branch_refs=False):
    if not isinstance(items, list) or not items:
        raise ValueError("items must be a non-empty list")
    validated = []
    max_seconds = 3
    for item in items:
        if not isinstance(item, dict):
            raise ValueError("invalid batch item")
        origin = item.get("origin")
        repository = item.get("repository")
        refs = item.get("refs")
        _, default_seconds = _validate_ref_request(
            origin, repository, refs, allow_branch_refs=allow_branch_refs
        )
        seconds = item.get("timeout_s", default_seconds)
        if not isinstance(seconds, (int, float)) or isinstance(seconds, bool) or seconds <= 0:
            raise ValueError("invalid timeout_s")
        max_seconds = max(max_seconds, seconds)
        entry = {
            "origin": origin,
            "repository": repository,
            "refs": list(refs),
            "timeout_s": seconds,
        }
        if item.get("direct") is True:
            entry["direct"] = True
        validated.append(entry)

    service_url = os.environ.get("OMA_REF_SERVICE_URL", "").strip()
    if service_url and not direct:
        data = _service_post_json(service_url, {"items": validated}, max_seconds)
        raw_results = data.get("results")
        if not isinstance(raw_results, list) or len(raw_results) != len(validated):
            raise ValueError("invalid batch service response")
        out = []
        for entry, res in zip(validated, raw_results):
            if not isinstance(res, dict):
                raise ValueError("invalid batch item response")
            if res.get("ok") is True:
                out.append({"ok": True, "refs": _validate_refs_map(res.get("refs"), entry["refs"])})
            else:
                out.append({
                    "ok": False,
                    "status": res.get("status", 502),
                    "error": res.get("error", "upstream error"),
                })
        return out

    out = []
    for entry in validated:
        try:
            live = advertised_refs(
                entry["origin"],
                entry["repository"],
                entry["refs"],
                direct=True,
                allow_branch_refs=allow_branch_refs,
            )
            out.append({"ok": True, "refs": live})
        except NoAdvertisement as exc:
            out.append({"ok": False, "status": 504, "error": str(exc)})
        except ValueError as exc:
            out.append({"ok": False, "status": 502, "error": str(exc)})
    return out


def advertised_refs(origin, repository, refs, *, group_retry=False, direct=False, allow_branch_refs=False):
    url, seconds = _validate_ref_request(
        origin, repository, refs, allow_branch_refs=allow_branch_refs
    )
    if group_retry:
        if seconds != 8:
            raise ValueError("not a publication group")
        seconds = 12  # the writer's existing ls-remote fallback budget
    service_url = os.environ.get("OMA_REF_SERVICE_URL", "").strip()
    if service_url and not direct:
        return _service_advertised_refs(service_url, origin, repository, refs, seconds)
    # Git protocol v2 ls-refs. Ask the server to filter the advertisement.
    # An ordinary ls-remote filters all advertised pull refs on the client.
    prefixes = b"".join(packet(f"ref-prefix {ref}\n".encode("ascii")) for ref in refs)
    request = packet(b"command=ls-refs\n") + b"0001" + prefixes + b"0000"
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


def publication_refs(origin, repository, refs, *, direct=False):
    # After an unanswered public request, spend the second read on the
    # same exact prefixes. An ordinary ls-remote can transfer every pull
    # ref before filtering locally. Never combine two advertisements.
    try:
        return advertised_refs(origin, repository, refs, direct=direct)
    except NoAdvertisement:
        if len(refs) < 2 or "refs/heads/main" not in refs:
            raise
    try:
        live = advertised_refs(origin, repository, refs, group_retry=True, direct=direct)
        if "refs/heads/main" not in live or "0" * 40 in live.values():
            raise ValueError("invalid second advertisement")
        return live
    except (OSError, ValueError, subprocess.SubprocessError):
        # Both live reads spent. The caller must use an atomic fetch.
        sys.exit(75)


def matches(origin, repository, pr, head, *, classify=False, direct=False):
    if not re.fullmatch(r"[1-9][0-9]*", pr) or not re.fullmatch(r"[0-9a-f]{40}", head):
        return False
    ref = f"refs/pull/{pr}/head"
    try:
        return advertised_refs(origin, repository, [ref], direct=direct).get(ref) == head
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
    live = advertised_refs(origin, repository, refs, direct=True)
    heads = {}
    missing = {n: live[f"refs/pull/{n}/merge"] for n in numbers
               if f"refs/pull/{n}/head" not in live and f"refs/pull/{n}/merge" in live}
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
    if run is None:
        run = lambda data: subprocess.run(["bash", "-c", "gh api graphql --hostname github.com --input -"],
                                          input=data, capture_output=True, text=True, timeout=8, check=True).stdout
    answer = json.loads(run(body))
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
        pr = data[f"p{n}"]
        if not pr:
            continue
        head, source = pr["headRefOid"], pr["headRef"]
        if (type(pr["number"]) is int and pr["number"] == n and pr["state"] == "OPEN" and pr["isDraft"] is False
                and pr["baseRefName"] == "main" and isinstance(head, str) and re.fullmatch(r"[0-9a-f]{40}", head)
                and source and pr["headRefName"] and source["name"] == pr["headRefName"]
                and source["target"]["__typename"] == "Commit" and source["target"]["oid"] == head):
            live[f"refs/pull/{n}/head"] = head
    return live


if __name__ == "__main__":
    try:
        origin = subprocess.check_output(["git", "-C", "base", "remote", "get-url", "origin"], text=True).strip()
        args = sys.argv[1:]
        direct = False
        if args[:1] == ["--direct"]:
            direct = True
            args = args[1:]
        if args[:1] == ["--alternate"]:
            for ref, head in alternate_refs(origin, os.environ["REPO"], args[1:]).items():
                print(f"{head}\t{ref}")
        elif args[:1] == ["--api-refs"]:
            # Landed GraphQL path: never routed through the ref service.
            for ref, head in api_refs(origin, os.environ["REPO"], args[1:]).items():
                print(f"{head}\t{ref}")
        elif args[:1] in (["--group"], ["--paced-group"], ["--refs"]):
            mode, refs = args[0], args[1:]
            if mode == "--paced-group":
                live = publication_refs(origin, os.environ["REPO"], refs, direct=direct)
            else:
                live = advertised_refs(origin, os.environ["REPO"], refs, direct=direct,
                                       allow_branch_refs=(mode == "--refs"))
            if mode != "--refs" and "refs/heads/main" not in live:
                sys.exit(1)
            for ref, head in live.items():
                print(f"{head}\t{ref}")
        else:
            try:
                current = matches(origin, os.environ["REPO"], os.environ["PR"], os.environ["HEAD_SHA"],
                                  classify=args == ["--classify-head"], direct=direct)
            except NoAdvertisement:
                # A first read with no HTTP reply may get an independent
                # check. A missing, conflicting or malformed reply cannot.
                sys.exit(75)
            sys.exit(0 if current else 1)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError):
        sys.exit(1)
