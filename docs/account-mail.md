# The emails of accounts

Six messages, all but the last to people who gave their address themselves on `/account/settings` (or while creating an account):

| Message | When | Limits |
|---|---|---|
| Confirm your email address | an address is added or changed | link: once, 24 hours, a newer one replaces it |
| Your email address is being changed (or removed) | before a confirmed address is changed or removed, to that address | cannot be turned off |
| A new way to log in to your account (or: a way was removed) | after a login is linked or unlinked or a password added, to the confirmed address | cannot be turned off |
| Reset your password | asked for on the login page, only to a **confirmed** address | link: once, 30 minutes (the login's own token) |
| Your proof (or reduction) is accepted, pull requests included | the box on `/account/settings` is ticked; it is not by default | the first at once, then at most one message every 6 hours with all the others |
| Most of today's emails are used | 80% of one of the four shares below is used; to `MAIL_REPLY_TO`, if set | once in 24 hours; a line `mail_room_low` in the log in any case |

Code: `lib/mailcore.ts` (rules and texts, no Workers imports), `lib/accountmail.ts` (binding, database, queue),
`supabase/migrations/041_account_mail.sql` (addresses, limits, once per proof), `046_mail_pull_requests.sql` (pull requests, the box ticked with a new address), `components/AccountMail.tsx`,
`components/LinkToken.tsx`, `app/account/email`, `app/api/account/mail`, `app/api/mail/{confirm,unsubscribe}`, one step of the cron in `worker/entry.ts`.

## Settings (`cloudflare.config.ts`; a deploy re-applies them)

| Setting | Value | |
|---|---|---|
| `MAIL_ENABLED` | `1` since 24 Dec 2026 | `1`: confirmations and resets. `links`: nothing is sent, but links already sent still work |
| `EMAIL`, a binding | since 24 Dec 2026 | sends from `MAIL_FROM` only. The domain must exist first: a deploy could be refused before. Without it nothing is sent, whatever the settings |
| `MAIL_ACCEPTED` | `1` since 24 Dec 2026 | `1`: also the accepted emails (needs `MAIL_ENABLED` `1`) |
| `MAIL_FROM` | `notifications@mail.lefttosolve.com` | must equal the binding's `allowedSenderAddresses` and be on a domain set up in Email Sending |
| `MAIL_REPLY_TO` | empty | where answers go |
| `MAIL_DAILY_MAX` | `500` | messages in 24 hours, all together. Each kind has its own share and uses no other: 30% the messages about a change of address or login, 25% confirmations, 25% resets, 20% accepted emails |

With `MAIL_ENABLED` `0` the pages and routes are 404, `/account/settings` shows no address field, the cron's step returns at once.
To switch on (done on 24 Dec 2026; again for another domain): apply 030, 038, 041 and 046 in that order, set up the domain and turn its "Email preview" off (below), add `EMAIL: bindings.sendEmail({ allowedSenderAddresses: ["notifications@mail.lefttosolve.com"] })` and set `MAIL_ENABLED` to `1` in one change, with
`MAIL_ACCEPTED` or after it: nobody gets an accepted email without a confirmed address and the box ticked. To switch off after messages went out use `links`, not `0`: the unsubscribe links must keep working.

## When a proof is "accepted"

Not at the checking server's answer: while `OMA_ACCEPT_CREDIT` is `0` it is only compared with the site's own check, and
a file it accepts can still end without reaching main. Not at the landing on main either: at that moment the credit is
only owed, and it can still be held, withheld or refused. The message is sent once the queue records the credit
(`sub_queue.credit = 'ok'`, state `landed`, or `accepted` once credit at acceptance is on; it is final). It
then says what is true: the Lean check passed, the file is in the public repository (or will be copied there), the proof
is credited to the handle. It names no number of points: that depends on the problem and the moment, can be zero, and
the profile is what counts them.

Two sources are read, by the handle of the GitHub login linked to the account: the site's own queue, for what was sent
through the site (proofs only), and the database's credits, for the merged pull requests (`oma_mail_prs`: proofs and
reductions, one row per file of a pull request with several). A credit of the second kind that comes from the queue
(`lefttosolve.com/r/<n>`) is left out there, so nothing is told twice. Statements are left out. A pull request that is
refused or closed is not told either: GitHub does that.

## The box

`/account/settings` has one box, "Email me when my pull requests and proofs are accepted", for an account with a linked GitHub login.
Ticked and saved, the emails start from that moment; nothing older is told. It can also be ticked while adding the address:
it is then remembered (`oma_mail_want`) and counts from the confirmation. Not ticked, or a click on "stop" in any of these
emails, and none is sent.

## Once per proof

`oma_mail_items` has the receipt number as its key; for a pull request, a number made from its own, over 10^12. A run borrows an account for 30 minutes (`mail_due`), hands over the
newly credited receipts and gets one message with those never told before (`mail_take`), sends it, and records what became
of it (`mail_done`). Only a message Cloudflare refused at the door goes back; an unknown outcome is not repeated, so one
message can be lost but none is sent twice.

## Not flooding anybody

Counted in the database, one at a time: per account 3 confirmations an hour and 6 a day, the same for resets and for warnings; per mailbox
(spellings with `+tag`, and Gmail's dots, count as one) 5 a day of each kind whatever the account; and `MAIL_DAILY_MAX`.
Per place asked from: 20 a day of each kind, and 3 confirmations a day to one mailbox; an IPv6 /48 as a whole, 40. The place is kept as an HMAC of the network
address, for 24 hours, never the address. Of the day's shares, an account under 7 days old uses at most the first half, and a reset
asked from a browser that is not known the first three quarters. An account over 7 days old may still send a confirmation to a mailbox that has had
5 today, up to 8. Resets asked from a browser that signed in to the account before have counts of their own, so other people's
requests do not stop its owner.

A request for a reset link is counted before the answer (3 an hour and 5 a day for an identifier, of which one place alone can use
2 and 3), so a refusal is shown, the same for an identifier nobody has. So is a full day. What is done after the answer is never
said to have been sent: the page says what it means when nothing arrives.
An address may be on several accounts, so nothing ever answers "already used", and "forgot password" asks for the
identifier and gives everybody the same answer.

## Who may change an address

An open session is not enough to add, change or remove an address: a forgotten browser would be a way to take the account by
a reset. It takes the account's password (checked in `app/api/account/mail/route.ts`, tries counted as for changing it), or a
session opened by a GitHub or Google sign-in less than 15 minutes ago. The database decides (`oma_auth_who`), so a route that
forgot to ask would be refused. Signing in with X, LinkedIn or the password alone does not count, nor does linking a new
GitHub account to an open session. The same proof is asked before a way to log in is added or removed (`docs/auth-setup.md`, Notes). Logging out everywhere, or removing a way to log in, also
drops an address that is not yet confirmed.

The address in use is told first. If that message has not left, the new address gets no link and nothing is removed (an
address our mail can no longer reach, because it bounced or reported us, does not block a change). The old address stays in
use until the new one is confirmed. Setting or changing the password stops a change that is still waiting, and a change or
removal of the address stops a reset link already sent to it.

## Links never reach a log

A confirmation or a reset link ends with `#confirm=<token>` or `#token=<token>`. A browser never sends what follows `#`, so
the token is in no address the site is asked for, and Workers Logs (1% of requests, address included) cannot hold it, nor can
a Referer. `components/LinkToken.tsx` takes it out of the address bar and the history and puts it in a hidden field: it leaves
the browser once, in the body of the form's POST, which is not logged. The database is given its SHA-256. `sendPasswordReset`
refuses a reset link of any other form. These two pages therefore need JavaScript, and say so without it.

One copy is outside the code: Cloudflare's "Email preview" keeps each message sent for about 7 days in the dashboard, links
included, and is on for a new domain. It must be turned off before the first message.

The stop link of an accepted email has its token in the address, because the mail program's own unsubscribe button needs an
address to call (RFC 8058). All that token can do is turn those emails off.

## Privacy

The address is shown to its signed-in owner only, and only its first letter and domain to a session opened with X or LinkedIn. The log of messages holds the SHA-256 of the mailbox, never the address,
the text or a link, for 30 days (180 days when it has an unsubscribe link). The Worker's log gets counts and error codes.
Messages have no picture and no counted link. Tokens are 32 random bytes, stored as their SHA-256. Opening a link changes
nothing; its button does, so mail programs that check links confirm nothing. Unsubscribing takes one click in the mail
program (RFC 8058) and no login.

## Tests

`tests/mail.test.mjs`, and `tests/test_mail_sql.sh` on a scratch PostgreSQL. Nothing is sent.
