#!/usr/bin/env python3
"""Pack rewritten problem statements into content/rewrites/ for scripts/build_data.mjs (scripts/rewrites.mjs).

Input: shards/sNNNN.jsonl (one problem per line: id, statement as the build has it, ...) and out/sNNNN.jsonl (one
rewritten problem per line: id, statement, changed = rewritten|light|unchanged, flag, flag_note).
Output: content/rewrites/sNNNN.json.gz = {"v": 1, "entries": {id: {"s": new statement, "src": hash}}}, where src is the first
16 hex digits of the SHA-256 of the shard's statement (the build applies an entry only while that still matches), and
with FLAGS_FILE, that file (flag, flag_note, id) for people to review; flags change nothing on the site.
Skipped: "unchanged" lines, lines that are not JSON objects, ids not in the matching shard, empty or identical statements,
problems whose stored statement is empty unless the shard line carries full_text_from_source (otherwise the text would not
come from the source), placeholder texts that only send the reader to the source, texts that talk about our own files, and texts that say their
question is missing.

REWRITES_HOLD=FILE leaves out the ids listed in FILE.

Usage: python3 -I scripts/rewrites_pack.py SHARDS_DIR OUT_DIR [DEST_DIR (default content/rewrites) [FLAGS_FILE]]
"""
import gzip
import hashlib
import json
import os
import re
import sys

SHARD = re.compile(r"^(s\d{4})\.jsonl$")


def src_hash(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def read_jsonl(path):
    """Yield (line number, dict or None) for every non-empty line; None when the line is not a JSON object."""
    with open(path, encoding="utf-8", errors="replace") as f:
        for n, line in enumerate(f, 1):
            if not line.strip():
                continue
            try:
                d = json.loads(line)
            except ValueError:
                yield n, None
                continue
            yield n, d if isinstance(d, dict) else None


def tsv(s):
    return re.sub(r"[\t\r\n]+", " ", str(s if s is not None else "")).strip()


# A text that only sends the reader to the source page is not a statement.
PLACEHOLDER = re.compile(r"for the statement\b|contained no statement|no faithful statement|statement (is|was) (not available|missing|empty)|"
                         r"must be read from the source", re.I)


# Wording about our own files ("the stored text"), or a text that says its question is missing: the original stays.
INTERNAL = re.compile(r"stored (\w+ ){0,2}(statement|text|copy|version|excerpt|source|title|data|entry|question|definition|description|OEIS|"
                      r"comment|problem|abstract|material|conjecture|formula|one|part|name)s?\b|as stored|in the stored|"
                      r"(in|from) the input\b(?!,? (of|alphabet|size|is the list|circuit|length))|"
                      r"the input (does|did|text|gives|omits|contains|statement|cuts|says|names)|input text|determinable from the input|"
                      r"source (data|excerpt)\b|available (source )?text|text available here|source text of this entry|copy of the abstract|"
                      r"(abstract|title|source|text|statement|question|post|entry|comment|formula)( \w+){0,4} (is|are|was|were|being)?\s?(cut|truncated)( off| short)?\b( here| in the| before|[,.;:)])|"
                      r"\b(cut off|truncated) (here|in the (source|stored|OEIS|abstract|title|text))", re.I)
CONTROL = re.compile(r"[\x00-\x08\x0b-\x1f\x7f]")
NO_QUESTION = re.compile(r"cannot be stated precisely|not determinable|presumed reading|cut (off )?before (the|its|any|a) (precise |exact |actual |specific )?question|"
                         r"before the (precise |actual )?question( itself)? is|question (itself )?(is|was) (cut|missing|not (stated|given|included))|"
                         r"no question is stated|contains no question", re.I)


def pack(shards_dir, out_dir, dest, flags_file=None):
    stats = {"files": 0, "entries": 0, "unchanged": 0, "bad_json": 0, "bad_id": 0, "empty": 0, "same": 0, "empty_source": 0, "placeholder": 0, "wording": 0, "no_question": 0, "held": 0, "flags": 0}
    flags = []
    held = set()  # ids a reader set aside (one per line), until their text is corrected
    if os.environ.get("REWRITES_HOLD"):
        with open(os.environ["REWRITES_HOLD"], encoding="utf-8") as f:
            held = set(f.read().split())
    os.makedirs(dest, exist_ok=True)
    for name in sorted(os.listdir(out_dir)):
        m = SHARD.match(name)
        shard_path = os.path.join(shards_dir, name)
        if not m or not os.path.isfile(shard_path):
            continue
        original, sourced = {}, set()
        for _, d in read_jsonl(shard_path):
            if d and isinstance(d.get("id"), str) and isinstance(d.get("statement"), str):
                original[d["id"]] = d["statement"]
                if str(d.get("full_text_from_source") or "").strip():
                    sourced.add(d["id"])
        entries = {}
        for _, d in read_jsonl(os.path.join(out_dir, name)):
            if d is None:
                stats["bad_json"] += 1
                continue
            pid = d.get("id")
            if not isinstance(pid, str) or pid not in original:
                stats["bad_id"] += 1
                continue
            if d.get("flag"):
                flags.append((tsv(d.get("flag")), tsv(d.get("flag_note")), pid))
            if d.get("changed") not in ("rewritten", "light"):
                stats["unchanged"] += 1
                continue
            if not original[pid].strip() and pid not in sourced:
                stats["empty_source"] += 1
                continue
            s = d.get("statement")
            if not isinstance(s, str) or not s.strip():
                stats["empty"] += 1
                continue
            s = s.strip().replace("\x0crac", "\\frac")  # a formula written with a single backslash in its JSON
            if PLACEHOLDER.search(s):
                stats["placeholder"] += 1
                continue
            if pid in held or CONTROL.search(s):
                stats["held"] += 1
                continue
            if NO_QUESTION.search(s) or INTERNAL.search(s):
                stats["no_question" if NO_QUESTION.search(s) else "wording"] += 1
                continue
            if s == original[pid].strip():
                stats["same"] += 1
                continue
            entries[pid] = {"s": s, "src": src_hash(original[pid])}
        target = os.path.join(dest, m.group(1) + ".json.gz")
        if not entries:
            if os.path.exists(target):
                os.remove(target)
            continue
        # one entry per line, sorted: `zcat` of two versions gives a readable diff
        body = ",\n".join(json.dumps(k, ensure_ascii=False) + ": " + json.dumps(entries[k], ensure_ascii=False)
                          for k in sorted(entries))
        # compressed, with no time stamp, so that the same entries always give the same file
        with open(target + ".tmp", "wb") as f:
            f.write(gzip.compress(('{"v": 1, "entries": {\n' + body + "\n}}\n").encode("utf-8"), 9, mtime=0))
        os.replace(target + ".tmp", target)
        stats["files"] += 1
        stats["entries"] += len(entries)
    flags = sorted(set(flags), key=lambda r: (r[0], r[2]))
    stats["flags"] = len(flags)
    if flags_file:
        with open(flags_file, "w", encoding="utf-8") as f:
            f.write("flag\tflag_note\tid\n")
            for row in flags:
                f.write("\t".join(row) + "\n")
    return stats


def main(argv):
    if len(argv) not in (3, 4, 5):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    dest = argv[3] if len(argv) > 3 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "content", "rewrites")
    stats = pack(argv[1], argv[2], dest, argv[4] if len(argv) == 5 else None)
    print(" ".join(f"{k}={v}" for k, v in stats.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
