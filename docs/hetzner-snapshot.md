# Public catalogue and receipt snapshots

Run the exporter daily on Hetzner, after activating the coordinator. It reads the local SQLite database in read-only mode. It needs no network, signing keys, service tokens or database dump. The archive is public. Keep private operational backups separately.

## Publish

Use a dedicated local output directory on one filesystem. Give the exporter read access to the coordinator database, WAL and shared-memory files, plus write access to this directory. Give the web server read access only to `$ARCHIVE/public`. Keep the database outside the output tree. Run one publisher at a time, including manual retries.

```sh
umask 022
mkdir -p "$ARCHIVE"
flock -n "$ARCHIVE/publish.lock" node --experimental-strip-types tools/hetzner/snapshot.mjs "$DB" "$ARCHIVE"
```

Schedule that command with a daily systemd timer. Save its JSON output and alert on a nonzero exit, a missed run or low disk capacity. The output records the immutable manifest hash, generation and receipt head. Retain the record with independently monitored receipt checkpoints. Hashes detect corruption. Authenticity also requires a trusted checkpoint or trusted origin.

Serve only `latest.json`, `<64 lowercase hex>.json` and `<64 lowercase hex>.ndjson.gz` via HTTPS GET and HEAD. Disable listing, uploads, content sniffing and automatic decompression. Send JSON as `application/json` and compressed files as `application/gzip` with no Content-Encoding. Use `Cache-Control: no-cache` for `latest.json` and `public, max-age=31536000, immutable` for hash names.

The exporter flushes complete objects before linking them into the static tree. It replaces `latest.json` with one atomic rename after validating the archive. Failures before that switch leave the previous pointer in place. Retry the same command after resolving the error. A hard interruption may leave private `.snapshot-*` staging directories that can be removed while no publisher is running. Preserve all published hash names. A damaged object or a database behind or diverging from the last receipt checkpoint requires investigation and restoration from a verified copy.

## Read and verify

1. Read `latest.json` once. Pin its `sha256` for the whole download. Fetch `<sha256>.json` and verify its raw length against `bytes` and SHA-256 against the pinned value. Check that the manifest and pointer agree on `format` (`lts-snapshot-v1`), `base` (the imported commit), `generation` and `head`. More receipts may arrive without changing the generation.
2. Each page covers inclusive `first` and `last` IDs. Retrieve a page object as `<sha256>.ndjson.gz`. Verify `bytes` and `sha256` on compressed bytes before decoding gzip and parsing one UTF-8 JSON object per line. Readers can cache verified objects and fetch only unfamiliar hashes.
3. `receipts` pages contain exactly the public fields from `/api/receipts`. Check consecutive `seq` values starting at one. Hash the UTF-8 `line` without a trailing newline and compare with `entryHash`. Its final field must equal the preceding entry hash, initially 64 zeros. Finish at `head.seq` and `head.hash`. A receipt records a filing, including pending and rejected work. It does not imply acceptance.
4. Each `catalogue` page has separate `entries` and `files` objects for the same ID range. Metadata includes `id`, `path`, `generation`, `seq`, `sha256`, `gitBlob` and `size`. Generation zero holds the imported public library with null receipt numbers. Later generations append accepted files. Read entries in ID order, keeping the last entry per path through the desired generation. To retrieve a source, match its `id` to a file record, encode `content` as UTF-8 without normalization and check byte length, SHA-256 and Git blob ID. Validate paths before writing to disk.

Only the public catalogue supplies file bodies. No pending or rejected source, submission payload, key material, queue record, worker log or private identity mapping is exported. Older accepted versions remain public.

## Cost and consistency

A short read transaction pins the latest catalogue ID, generation and receipt head together. The subsequent scans use primary-key ranges over immutable rows, so later submissions and acceptances join the next export. There is no long-running WAL reader or offset pagination. Each run rechecks the full chain and file hashes. It reads at most 1,024 metadata rows per query and one file body per lookup. File pages target 8 MiB of uncompressed JSON or 1,024 rows, with a single unusually escaped file allowed to exceed the byte target. Unchanged pages share storage across daily snapshots. At scale, monitor full scan time and coordinator disk latency and schedule the export off peak.
