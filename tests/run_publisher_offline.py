"""Publisher regression entry point without HTTP servers or a PostgreSQL service.

Run from the repository root: python3 -I tests/run_publisher_offline.py
Optional arguments are test module names. A real file (not stdin) is needed by
the preparation pool's multiprocessing spawn tests.
"""
import os
from pathlib import Path
import sys
import unittest

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / 'tools')]


def cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from cases(item)
        else:
            yield item


if __name__ == '__main__':
    os.environ.update(OMA_PUBLISHER_MIRROR='0', OMA_TEST_HANDOFF_DB='0', GIT_ALLOW_PROTOCOL='file')
    modules = sys.argv[1:] or ['test_writer_publish', 'test_publisher_widen', 'test_writer_admission',
                               'test_publication_guard', 'test_publisher_recheck', 'test_group_receipt',
                               'test_writer_prepare_pool']
    loaded = list(cases(unittest.TestLoader().loadTestsFromNames(modules)))
    selected = [case for case in loaded if 'test_c1f_site_blob' not in case.id()]
    print(f'Excluded {len(loaded) - len(selected)} local HTTPS-server tests (no network).', flush=True)
    result = unittest.TextTestRunner(verbosity=1).run(unittest.TestSuite(selected))
    sys.exit(not result.wasSuccessful())
