# Moving the bodies already in D1 to the Hugging Face bucket (plan, not yet run)

Today `sub_blobs` holds about 97,000 bodies, 3.38 GB of the 3.67 GB `oma-submissions` database. `SUBMIT_BLOB_STORE`
(`lib/hfbucket.ts`, `lib/submitstore.ts`) only moves new bodies. This plan covers the old ones. Run nothing below
without the owner's go.

## Order

1. **Shadow first.** Set `SUBMIT_BLOB_STORE=shadow` in `cloudflare.config.ts` for a few days. Watch `GET /api/submit`
   `blobStore.putFailed` (counted per isolate) and the `blob_put_failed` log lines. Then switch to `hf`: D1 stops
   growing by bodies.
2. **Copy, never move.** Read the rows `store = 'd1'` in sha256 order, about 500 at a time (one D1 statement stays
   under the 50 MB result limit). Bodies already on main can go first: `sub_queue.state = 'landed'`, or no queue row.
   PUT each body to `blobs/<sha[0:2]>/<sha>.lean` with `If-None-Match: *`. A 412 counts as done. Before each PUT, check
   that the body's SHA-256 is its key (`HfBucket.put` does this). Keep a cursor (the last sha256 done), so a stopped
   run resumes. Run it from a GitHub Actions job or a one-off Worker route behind the OIDC check the batch job uses.
   Never run it from a pull request.
3. **Verify.** For each copied sha256, GET it back from the bucket and compare its SHA-256. Use a sample, or all of
   them: about 97k GETs.
4. **Mark, then clear.** Only rows that were verified:
   `UPDATE sub_blobs SET store = 'hf', content = '' WHERE sha256 IN (...) AND store = 'd1'`, in small batches (each
   row rewritten is a row written). From then on, claims, credit reads and the purge read those bodies from the bucket.
5. **Backups.** The restore procedure in `docs/site-submissions.md` says the `sub_blobs` export is the payload backup.
   For rows marked `hf`, the bucket is the payload backup. Keep the bucket private. Do not delete its objects. A
   snapshot of the bucket kept off Hugging Face, for example a periodic `hf` sync to other storage, replaces the D1
   export for those rows.

## Does D1's size go down after `content = ''`?

- Cloudflare's D1 docs (SQL statements, limits and pricing pages, read 17 Dec 2026) do not list `VACUUM`,
  `PRAGMA auto_vacuum` or `PRAGMA incremental_vacuum` among the supported statements. They do not say whether D1
  compacts a database by itself. Nothing official says the reported size shrinks.
- In plain SQLite without auto-vacuum, clearing a column frees pages. Those pages go to the freelist, and
  `page_count × page_size` stays the same. Later inserts reuse the freed pages first.
- So the expected effect is this: `meta.size_after`, which the door compares with `SUBMIT_DB_MAX_BYTES`, stays near
  3.7 GB but stops growing until about 3.4 GB of new rows have filled the freed pages. In `hf` mode, new rows are
  receipts and queue rows, about 1–1.5 KB a file. That is enough for years at the current rate. The storage bill
  (per GB stored) probably stays at the larger size.
- **Check before relying on it.** On a throwaway D1 database (`wrangler d1 create`, never `oma-submissions`), insert
  about 100 MB of rows and note `meta.size_after`. Then set their content to `''` and note it again. Then insert
  100 MB of new rows and note it once more. If the size does not drop, the only way to get the space back is an
  export and re-import into a new database, plus a binding switch. That is a separate decision.
