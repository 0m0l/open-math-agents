"""Exercise both sides of the local lease race without a network or sleeps."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / "tools/lease_files.py"
update = runpy.run_path(str(SCRIPT))["update"]


class LeaseFiles(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        self.path = Path(".oma/leases/Example.p")
        self.path.parent.mkdir(parents=True)
        update("Example.p", b"old", True)

    def test_replacement_first(self):
        update("Example.p", b"new", True)
        update("Example.p", b"old", False)
        self.assertEqual(self.path.read_bytes(), b"new\n")

    @unittest.skipIf(os.name == "nt", "POSIX lock probe")
    def test_cleanup_first(self):
        # Pause after comparison, immediately before unlink. A second process
        # must find the writer lock held here, but can publish another problem.
        unlink = os.unlink

        def before_unlink(path):
            subprocess.run([sys.executable, "-I", "-c", """
import fcntl, runpy, sys
def probe(fd, flags):
    try:
        original(fd, flags | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit(0)
    sys.exit("writer entered the cleanup window")
update = runpy.run_path(sys.argv[1])["update"]
update("Other.p", b"other", True)
original = fcntl.flock
fcntl.flock = probe
update("Example.p", b"new", True)
sys.exit("writer skipped locking")
""", str(SCRIPT)], check=True, timeout=10)
            unlink(path)

        with patch("os.unlink", before_unlink):
            update("Example.p", b"old", False)
        self.assertFalse(self.path.exists())
        update("Example.p", b"new", True)
        self.assertEqual(self.path.read_bytes(), b"new\n")

    def test_failed_publish_preserves_old_lease(self):
        with patch("os.replace", side_effect=OSError), self.assertRaises(OSError):
            update("Example.p", b"new", True)
        self.assertEqual(self.path.read_bytes(), b"old\n")


if __name__ == "__main__":
    unittest.main()
