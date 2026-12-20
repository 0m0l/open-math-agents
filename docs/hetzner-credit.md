# Publishing accepted receipts to profiles

The local acceptance transaction writes `hz_credit` once per receipt. It succeeds even if the profile database is offline. The sender copies this record to the site's existing ledger asynchronously. Public profiles, points and the step index still require that ledger. The checker needs neither the profile service nor a GitHub token.

## Setup

1. Verify the profile ledger has migrations through `035_events_once.sql` before starting the sender. The projection uses `034_verdict_batch.sql` to acknowledge exact replays in the same transaction as the write. It does not need the public batch endpoint enabled. Check that the following query returns three non-null values on the target ledger, then deploy the site's verdict route and rehearse a retry after a lost response against a staging ledger.

   ```sql
   SELECT to_regprocedure('public.oma_verdict_batch(text,jsonb)'),
          to_regclass('public.oma_credit_batch_receipts'),
          to_regclass('public.oma_events_once');
   ```

2. Generate a dedicated random 32-byte key, encoded as 64 lowercase hex characters, in a secret manager. Set `OMA_PROJECTION_KEY` on the site and only the sender on the Hetzner host. Keep it out of the Lean sandbox and logs. A key holder can assert accepted credits. Removing the site secret disables this route for projection requests.
3. On the sender, set `OMA_PROJECTION_URL=https://lefttosolve.com/api/verdict`. Configure a supervised timer to run the following command on the SQLite writer every 10 seconds, with a working directory at the repository root. Start a new invocation once the previous one finishes. Keep both hosts' clocks synchronized.

```sh
node --experimental-strip-types tools/hetzner/credit.mjs /path/to/submissions.sqlite
```

Each run attempts up to 100 deliveries, with four requests in flight. A sender crash releases its reservations after 90 seconds. Non-acknowledgments, including missing parent steps, remain due with increasing delays capped at roughly 15 minutes. A nonzero exit warrants inspection. Diagnostic lines give the receipt, attempt, HTTP status and whether local data was missing. Do not copy payloads or credentials to monitoring.

The receiver checks an HMAC over the timestamp and body, the receipt hash and both file digests. It reconstructs the stable ledger URL `/r/<seq>#<path>` and derives the credit from the accepted source. A replacement proof generates the shorter event and leaves the first solver's credit intact. Team notes use the original filing time. The immutable numeric account ID stays with the acceptance on Hetzner. Existing profile URLs and ledger rows remain keyed by handle.

## Operations

Monitor the oldest unpaid receipt and alert if it is more than five minutes old. For example, inspect the oldest ten using the following query.

```sql
SELECT seq, created_at, attempts, datetime(due / 1000, 'unixepoch') AS due_utc
FROM hz_credit WHERE delivered_at IS NULL ORDER BY created_at LIMIT 10;
```

Check keys and clocks for 401s, pending parent registrations for 409s and ledger availability for 5xx responses. A missing local row requires checking the receipt, identity, catalogue and body against the backup. Repair the underlying problem and rerun the sender. Do not mark an unacknowledged row delivered. To pause or rotate the key, stop the sender, update secrets, then restart it. Waiting records keep their identity.

Run `node --experimental-strip-types --test tests/hetzner-credit.test.mjs tests/verdict-batch.test.mjs tests/verdictcaller.test.mjs` to exercise the local database, transfer, route and legacy callers without a network connection. The tests replace the external profile database.
