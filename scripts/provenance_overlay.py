"""Generate review-only lean-proofs errata offline. See provenance_overlay.md."""
import argparse
from collections import Counter
import csv
from datetime import datetime
import gzip
import hashlib
import io
import json
from pathlib import Path
import re

REPO = "lefttosolve2/open-math-agents"
DISPUTED = {"statement", "other"}
SINGLE = DISPUTED | {"exact", "historical"}
BLANK = {"missing_numbered", "unnumbered", "unnumbered_after_PR", "unseen_null"}
ADVISORY = (
    "Review only. This overlay qualifies disputed links in one immutable lean-proofs release. "
    "Withheld links establish neither "
    "authorship nor direct origin. Never infer credit from a PR author. "
    "The base and earlier downloads retain the disputed links. Other links remain unaudited "
    "by this overlay.\n"
).encode()


def require(condition, reason="invalid frozen evidence"):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(row):
    # ASCII keys and strings, safe integers, booleans and null only.
    return (json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode()


def load(data):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate JSON key")
        return obj
    obj = json.loads(data.decode("utf8"), object_pairs_hook=unique)
    require(isinstance(obj, dict))
    return obj


def oid(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{40}", value) and value != "0"*40


def path_ok(value):
    return isinstance(value, str) and re.fullmatch(r"(proofs|reductions)/[\w.-]+\.lean", value, re.ASCII)


def positive(value):
    return type(value) is int and 0 < value < 2**53


def url(number):
    return None if number is None else f"https://github.com/{REPO}/pull/{number}"


def validate_pin(pin):
    require(set(pin) == {"schema", "dataset_revision", "source_commit", "cutoff_utc",
                         "classes", "shard_sha256", "ledger_sha256", "reviews_sha256"})
    require(positive(pin["schema"]) and pin["schema"] == 1)
    require(oid(pin["dataset_revision"]) and oid(pin["source_commit"]))
    stamp = pin["cutoff_utc"]
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    require(datetime.strptime(stamp, fmt).strftime(fmt) == stamp)
    require(isinstance(pin["classes"], dict) and all(map(positive, pin["classes"].values())))
    shards = pin["shard_sha256"]
    require(isinstance(shards, list) and shards and len(set(shards)) == len(shards))
    require(all(re.fullmatch("[0-9a-f]{64}", s) for s in shards))


def select(raw, expected):
    stream = io.BytesIO(raw)
    if raw.startswith(b"\x1f\x8b"):
        stream = gzip.GzipFile(fileobj=stream)
    reader = csv.DictReader(io.TextIOWrapper(stream, encoding="utf8"), delimiter="\t",
                            quoting=csv.QUOTE_NONE)
    fields = reader.fieldnames or []
    require(len(set(fields)) == len(fields) and
            {"path", "blob", "PR", "status", "linked_commits"} <= set(fields))
    seen, counts, selected = set(), Counter(), {}
    for row in reader:
        require(None not in row and None not in row.values())
        path, blob, pr, status = (row[k] for k in ("path", "blob", "PR", "status"))
        require(path_ok(path) and path not in seen and oid(blob))
        seen.add(path)
        counts[status] += 1
        require(status in SINGLE | BLANK | {"no_commit", "ambiguous"})
        require(not pr if status in BLANK else re.fullmatch("[1-9][0-9]*", pr) and positive(int(pr)))
        changes = row["linked_commits"].split(",") if row["linked_commits"] else []
        require(all(map(oid, changes)) and len(changes) == len(set(changes)))
        require(len(changes) > 1 if status == "ambiguous" else len(changes) == int(status in SINGLE))
        if status in DISPUTED:
            selected[path] = dict(path=path, blob=blob, exported_PR=int(pr), cited_change=changes[0])
    require(counts == expected and selected, "population mismatch or empty selection")
    return selected


def join(raw, revision, blob, row):
    """Apply one already digest-verified overlay record to the pinned base view."""
    require((revision, raw["file"], blob, raw["pull_request"], raw["pull_request_url"]) ==
            (row["dataset_revision"], row["path"], row["blob"], row["exported_PR"], url(row["exported_PR"])))
    require(positive(raw["pull_request"]) and row["allow_pr_author_fallback"] is False
            and row["disposition"] == "withheld")
    return dict(raw, pull_request=None, pull_request_url=None, allow_pr_author_fallback=False)


def build(pin_path, ledger_path, reviews_path, output):
    pin = load(pin_path.read_bytes())
    validate_pin(pin)
    ledger, reviews = ledger_path.read_bytes(), reviews_path.read_bytes()
    require(digest(ledger) == pin["ledger_sha256"] and digest(reviews) == pin["reviews_sha256"],
            "frozen input digest mismatch")
    selected = select(ledger, pin["classes"])
    rows = {}
    for line in reviews.splitlines():
        review = load(line)
        path = review["path"]
        require(path in selected and path not in rows, "unexpected or repeated review")
        key = dict(selected[path], dataset_revision=pin["dataset_revision"])
        require(positive(review["exported_PR"]) and review == dict(key, decision="withhold"),
                "review does not match disputed association")
        rows[path] = dict(key, disposition="withheld", allow_pr_author_fallback=False)
    require(rows.keys() == selected.keys(), "missing review")
    payload = b"".join(encode(rows[path]) for path in sorted(rows))
    manifest = {k: pin[k] for k in ("dataset_revision", "source_commit", "cutoff_utc",
                                     "shard_sha256", "classes")}
    manifest.update(
        schema="lean-proofs-provenance/1", dataset="Left-To-Solve/lean-proofs",
        source_repository=REPO, generator="provenance_overlay/1", review_only=True,
        generator_sha256=digest(Path(__file__).read_bytes()),
        included=len(rows), excluded=sum(pin["classes"].values()) - len(rows),
        sha256={"overlay.jsonl": digest(payload), "advisory.txt": digest(ADVISORY)})
    # Exclusive directory ownership. Only a complete, verified manifest indicates success.
    output.mkdir(mode=0o700)
    for name, content in (("overlay.jsonl", payload), ("advisory.txt", ADVISORY),
                          ("manifest.json", encode(manifest))):
        target = output / name
        with target.open("xb") as f:
            f.write(content)
        require(target.read_bytes() == content, "stage readback mismatch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pin", "ledger", "reviews", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    build(args.pin, args.ledger, args.reviews, args.output)
