"""OFF (non-mirror, dedicated-writer) mode keeps c90ff80's per-turn byte cap and push timeouts; mirror mode keeps 150 MB."""
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'tools')]
import writer_mirror
import writer_publish as writer

# c90ff80 (and 59ae453): TURN_BYTES = 40_000_000; PUSH_KILL_MAX = 300;
# turn_kill(kill, commits) = max(kill, min(PUSH_KILL_MAX, scaled(kill, commits))); no byte scaling.
C90_TURN_BYTES = 40_000_000
C90_PUSH_KILL_MAX = 300


def c90_turn_kill(kill, commits):
    return max(kill, min(C90_PUSH_KILL_MAX, writer.scaled(kill, commits)))


class OffModeCapTest(unittest.TestCase):
    def off(self, **extra):
        env = {k: v for k, v in os.environ.items() if k not in ('OMA_PUBLISHER_MIRROR', 'OMA_PUBLISHER_TURN_BYTES')}
        env.update(extra)
        return patch.dict(os.environ, env, clear=True)

    def test_off_default_cap_is_c90ff80(self):
        for mirror in (None, '0', ''):
            extra = {} if mirror is None else {'OMA_PUBLISHER_MIRROR': mirror}
            with self.subTest(mirror=mirror), self.off(**extra):
                self.assertFalse(writer_mirror.enabled())
                self.assertEqual(writer.TURN_BYTES, C90_TURN_BYTES)
                self.assertEqual(writer.turn_bytes(), C90_TURN_BYTES)
                with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='x'):
                    self.assertEqual(writer.turn_bytes(), C90_TURN_BYTES)
                with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0'):
                    self.assertEqual(writer.turn_bytes(), 0)
                with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='123'):
                    self.assertEqual(writer.turn_bytes(), 123)

    def test_off_push_timeouts_are_c90ff80(self):
        self.assertEqual(writer.PUSH_KILL_MAX, C90_PUSH_KILL_MAX)
        for cap in (None, '0', str(C90_TURN_BYTES), '150000000'):
            extra = {} if cap is None else {'OMA_PUBLISHER_TURN_BYTES': cap}
            with self.off(**extra):
                for kill in (60, 120, 300, 400):
                    for commits in (1, 10, 60, 200, 1000):
                        for size in (None, 0, 10_000_000, 150_000_000, 900_000_000):
                            with self.subTest(cap=cap, kill=kill, commits=commits, size=size):
                                self.assertEqual(writer.turn_kill(kill, commits, size), c90_turn_kill(kill, commits))
                                self.assertEqual(writer_mirror.turn_timeout(kill, size or 0), kill)

    def test_mirror_default_cap_is_150_mb(self):
        with self.off(OMA_PUBLISHER_MIRROR='1'):
            self.assertEqual(writer.turn_bytes(), writer_mirror.TURN_BYTES)
            self.assertEqual(writer_mirror.TURN_BYTES, 150_000_000)
            # timeouts still scale with bytes in mirror mode, uncapped turns use the 150 MB default
            base = writer_mirror.TIMEOUT_BASE_BYTES
            self.assertEqual(writer.turn_kill(60, 1, 150_000_000), (60 * 150_000_000 + base - 1) // base)
            with patch.dict(os.environ, OMA_PUBLISHER_TURN_BYTES='0'):
                self.assertEqual(writer.turn_kill(60, 1, 900_000_000), (60 * 150_000_000 + base - 1) // base)


if __name__ == '__main__':
    unittest.main()
