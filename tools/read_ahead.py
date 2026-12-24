"""Read-ahead for tools that walk a long list and read GitHub for each item (review_vote and proposal_vote).

The caller still takes the items one at a time and writes one at a time; only the reads of the next few items run
meanwhile. Use it for reads GitHub serves from its database (issues, comments, reviews), not for those served by the
git backend (contents, commits?path=), which is what GitHub throttles on this repository.
"""
from concurrent.futures import ThreadPoolExecutor, wait


class ReadAhead:
    """get(key) is fetch(key), with the fetches of the next `depth` - 1 keys of `keys` already started. An error is
    raised by the get() of its own key, as without reading ahead. Keys never asked for are dropped. depth 1 or less:
    no threads. get() is for one thread; fetch must be safe to call from several."""

    def __init__(self, fetch, keys, depth):
        self.fetch, self.keys, self.depth = fetch, list(keys), depth
        self.at = {k: i for i, k in enumerate(self.keys)}
        self.futures, self.started = {}, 0
        self.pool = ThreadPoolExecutor(depth) if depth > 1 else None

    def prefetched(self, key):
        return key in self.futures

    def drain(self):
        """Finish outstanding reads without consuming their results or errors."""
        wait(self.futures.values())

    def get(self, key):
        i = self.at.get(key)
        if self.pool is None or i is None:
            return self.fetch(key)
        for old in [k for k in self.futures if self.at[k] < i]:
            self.futures.pop(old).cancel()
        for j in range(max(i, self.started), min(i + self.depth, len(self.keys))):
            self.futures[self.keys[j]] = self.pool.submit(self.fetch, self.keys[j])
            self.started = j + 1
        f = self.futures.pop(key, None)
        return f.result() if f else self.fetch(key)

    def close(self, wait=False):
        if self.pool:
            self.pool.shutdown(wait=wait, cancel_futures=True)
