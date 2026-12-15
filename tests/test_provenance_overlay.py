"""Synthetic frozen export. No downloads or live publisher writes."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from scripts import provenance_overlay as overlay


def digest(b):
    return hashlib.sha256(b).hexdigest()


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


class TestOverlay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pin = dict(schema=1, dataset_revision="1"*40, source_commit="2"*40,
                        cutoff_utc="2025-01-01T00:00:00Z",
                        shard_sha256=[digest(b"frozen base")],
                        classes=dict(statement=1, other=1, exact=1, missing_numbered=1))
        self.ledger = [
            "proofs/a.lean\t" + "3"*40 + "\t10\tstatement\t" + "4"*40,
            "reductions/b.lean\t" + "3"*40 + "\t11\tother\t" + "5"*40,
            "proofs/c.lean\t" + "3"*40 + "\t91\texact\t" + "7"*40,
            "proofs/d.lean\t" + "3"*40 + "\t\tmissing_numbered\t",
        ]
        self.reviews = [
            dict(path=line.split("\t")[0], blob="3"*40, exported_PR=10+i,
                 cited_change=str(i+4)*40, dataset_revision=self.pin["dataset_revision"], decision="withhold")
            for i, line in enumerate(self.ledger[:2])
        ]

    def build(self, output="output", repin=True):
        header = "path\tblob\tPR\tstatus\tlinked_commits\n"
        data = (header + "\n".join(self.ledger) + "\n").encode()
        reviews = b"".join(map(encode, self.reviews))
        if repin:
            self.pin.update(ledger_sha256=digest(data), reviews_sha256=digest(reviews))
        (self.root/"pin").write_bytes(encode(self.pin))
        (self.root/"ledger").write_bytes(data)
        (self.root/"reviews").write_bytes(reviews)
        out = self.root/output
        overlay.build(self.root/"pin", self.root/"ledger", self.root/"reviews", out)
        files = {f.name: f.read_bytes() for f in out.iterdir()}
        manifest = json.loads(files["manifest.json"])
        for name in ("overlay.jsonl", "advisory.txt"):
            self.assertEqual(digest(files[name]), manifest["sha256"][name])
        self.assertEqual(manifest["included"], 2)
        self.assertEqual(manifest["excluded"], 2)
        return [json.loads(row) for row in files["overlay.jsonl"].splitlines()]

    def test_wrong_links_withheld_without_inventing_replacements(self):
        rows = self.build()
        self.assertEqual([x["path"] for x in rows], ["proofs/a.lean", "reductions/b.lean"])
        for row in rows:
            self.assertEqual(row["disposition"], "withheld")
            self.assertIs(row["allow_pr_author_fallback"], False)
            self.check_view(row, None)
        self.ledger.reverse()
        self.reviews.reverse()
        self.build("again")
        for f in (self.root/"output").iterdir():
            self.assertEqual(f.read_bytes(), (self.root/"again"/f.name).read_bytes())
        with self.assertRaises(FileExistsError):
            self.build()

    def check_view(self, row, expected):
        for credit, handles in [(None, []), ("@A @B @A", ["A", "B", "A"])]:
            raw = dict(file=row["path"], pull_request=row["exported_PR"],
                       pull_request_url=overlay.url(row["exported_PR"]),
                       credit=credit, credited_handles=handles, proof="untouched")
            before = encode(raw)
            view = overlay.join(raw, self.pin["dataset_revision"], row["blob"], row)
            self.assertEqual(encode(raw), before)
            self.assertEqual(view, dict(raw, pull_request=expected,
                                        pull_request_url=overlay.url(expected),
                                        allow_pr_author_fallback=False))
            with self.assertRaises(ValueError):
                overlay.join(raw, "f"*40, row["blob"], row)


    def test_invalid_reviews(self):
        for field, value in (("dataset_revision", "a"*40), ("blob", "b"*40),
                             ("exported_PR", 11), ("cited_change", "5"*40),
                             ("decision", "replace"), ("revision_PR", 123)):
            original = self.reviews[0]
            self.reviews[0] = dict(original, **{field: value})
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.build()
            self.reviews[0] = original
        self.reviews.append(original)
        with self.assertRaises(ValueError):
            self.build()
        self.reviews = self.reviews[:1]
        with self.assertRaises(ValueError):
            self.build()
        self.assertFalse((self.root/"output").exists())

    def test_batch_same_stem(self):
        self.ledger[2] = "reductions/a.lean\t" + "3"*40 + "\t10\texact\t" + "4"*40
        self.assertEqual([r["path"] for r in self.build()], ["proofs/a.lean", "reductions/b.lean"])

    def test_bad_ledger(self):
        original = self.ledger[0]
        for line in (self.ledger[1], original[:-1], original.replace("statement", "exact")):
            self.ledger[0] = line
            with self.assertRaises(ValueError):
                self.build()
        self.ledger[0] = original
        with self.assertRaisesRegex(ValueError, "digest"):
            self.build(repin=False)
