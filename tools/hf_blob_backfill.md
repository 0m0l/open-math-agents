# Moving the bodies already in D1 to the Hugging Face bucket (plan, not yet run)

Today `sub_blobs` holds about 97,000 bodies, 3.38 GB of the 3.67 GB `oma-submissions` database. `SUBMIT_BLOB_STORE`
(`lib/hfbucket.ts`, `lib/submitstore.ts`) only moves new bodies. This plan covers the old ones. Run nothing below
without the owner's go.

## Order

1. **Shadow first.** Set `SUBMIT_BLOB_STORE=shadow` in `cloudflare.config.ts` for a few days. Watch `GET /api/submit`
   `blobStore.putFailed` (counted per isolate) and the `blob_put_failed` log lines. Then switch to `hf`: D1 stops
   growing by bodies.
2. **Backfill, inside the Worker.** Only the Worker holds both the D1 binding and the bucket's keys, so the copy runs
   there: the cron in `cloudflare.config.ts` (every minute) calls `worker/entry.ts` `scheduled`, which runs one step of
   `lib/submitstore.ts` `blobBackfillStep` while `SUBMIT_BLOB_BACKFILL` is `"1"` and `SUBMIT_BLOB_STORE` is `"hf"`
   (both declared in `cloudflare.config.ts`; `SUBMIT_BLOB_BACKFILL_BATCH` sets the rows per step, default 100). A step
   takes the next rows `store = 'd1'` in rowid order (oldest first) after its cursor, at most 12 MB of contents, 8 at a
   time, and starts no row after 40 s. Raw D1 data never leaves the Worker any other way.
3. **Verify each row.** PUT with `If-None-Match: *` (412: already there), GET it back, compare bytes and SHA-256 with
   the row. Only then `UPDATE sub_blobs SET content = '', store = 'hf' WHERE sha256 = ? AND store = 'd1'`. A row that
   fails is skipped, counted and tried again 10 minutes later (doubling, at most 6 hours). A read-back mismatch
   (`mismatch` in the progress) means the bucket holds other bytes under that key: If-None-Match keeps them, so a person
   must delete that object; the row stays in D1 meanwhile.
4. **Watch.** `GET /api/submit` → `blobStore.backfill`: the switch, and `progress` (moved, bytes, created, existed,
   failed, mismatch, retryPending, `remainingAtMost`, `done`). Turn it off (`"0"`) once `done` is true. Claims, credit
   reads and the purge read rows marked `hf` from the bucket, and any row read with empty contents as well.
5. **Backups.** The restore procedure in `docs/site-submissions.md` says the `sub_blobs` export is the payload backup.
   For rows marked `hf`, the bucket is the payload backup. Keep the bucket private. Do not delete its objects. A
   snapshot of the bucket kept off Hugging Face, for example a periodic `hf` sync to other storage, replaces the D1
   export for those rows.

## Does D1's size go down after `content = ''`?

Yes, at once. Measured on 17 Dec 2026 on a throwaway D1 database (`lts-scratch-vacuum-test`, deleted afterwards), with
the `sub_blobs` schema: 200 rows of 100 KB took `meta.size_after` from 20 KB to 20.1 MB; clearing their contents took it
to 0.47 MB. 400 rows of 50 KB (20.6 MB), half of them cleared one row in two: 10.7 MB. One row of 50 KB cleared by
sha256: 61,440 bytes less (15 pages). 200 new rows of 50 KB afterwards: 20.7 MB. The database's `file_size` (API)
matched. So D1 gives freed pages back without `VACUUM` (which D1 does not list among its supported statements, nor
`auto_vacuum`), and `SUBMIT_DB_MAX_BYTES` and storage billing both see the smaller size. Moving the 3.38 GB of bodies
should bring `oma-submissions` from about 3.7 GB to about 0.3 GB.
