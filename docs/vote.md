# Votes for the next fields

`/vote` lists 100 fields the site could open next, each with an example question. A person who is logged in has 3 votes, on 3 different fields, and
can move them at any time. Everybody sees the share of each field. A vote guides the choice and promises nothing: the page says so.

- **Switch.** `NEXT_PUBLIC_VOTE=1` at build time. Off, `/vote`, `/api/votes` and `/api/account/votes` answer 404, nothing links to them, the home page is as it was, and the privacy page says that this is built but not on.
- **To switch on, in this order.** 1. Apply `supabase/migrations/054_field_votes.sql`, alone, and check it. Without it the page says that the votes cannot be read.
  2. `NEXT_PUBLIC_VOTE: "1"` in the top `env` of `.github/workflows/deploy-cloudflare.yml` (the build makes the language files with it too), and the day in `updated` of `lib/legal.ts`: /privacy changes with the switch.
- **To go back.** The switch out, and a deploy: no vote is lost. Only then, if the tables must go too, `supabase/operations/054_field_votes_rollback.sql`: it deletes all votes.
- **The list** is `lib/votefields.ts`. An id is for ever: it is the address `/vote#id` and what the database keeps. To open a field, delete its line: its votes
  stop counting, and the people who chose it have those votes back. To add one, add a line and its translations (docs/languages.md).
- **What is public:** the votes of each field and the number of voters. Never who. No answer names an account.
- **Percentages** are shares of all votes, rounded so that they add up to 100. Under 20 voters the page shows the counts only.
- **What it costs.** The page is stored for a minute like the others. The totals are one call to the database about once a minute at most, made for a reader, never by the
  cron, and kept in one small copy (KV and each data centre). A logged-in person's own votes are one call when they open the page, and one for each change.

## Against many accounts

- A vote needs a login, which needs a GitHub or Google account (or an identifier of this site).
- The votes of an account less than 24 hours old are kept, and count once it is 24 hours old. The person is told.
- At most 60 calls a minute for one login in one copy of the Worker (`app/api/account/votes/route.ts`).
- At most 10 new voters a day from one internet address (for IPv6, one block of 64 bits), and 60 votes added in an hour by one account.
- The address is not kept: a code of it that changes every day, not next to the account, and deleted the first time the votes are counted (or somebody votes) on a later day. Nobody opens the votes: it waits.

This stops a quick script, not a patient person: a VPN gives new addresses, and accounts can be made in advance. A school or a mobile network where many people share one address
can reach the 10; they can vote the next day. If a field jumps, look at the table before relying on it.

## On the home page

"Which field comes next?", before the leaderboard (`components/VoteHome.tsx`, `VoteHomeCards.tsx`): three fields, one click. Nothing else links to the page.

- **One page for everybody.** The server writes the three fields of the hour, as links to `/vote`. The browser draws its own three when the block is near (`lib/votehome.ts`): a starting
  place and a step by chance, then the next three at each visit. Every field has the same chance; none comes back before the whole list has been shown.
- **What it costs.** Nothing until it is on screen. Then one read of `/api/votes`, answered from the copy each data centre keeps ("no answer" too, for 30 seconds), and one of the reader's own votes if they are logged in.
- **Logged out**, a click keeps the field in the tab (`lib/voteclient.ts`), leads to the login and back, and votes once. An address can never make anybody vote.
- **Without an answer** there are no figures; without scripts the three links stay.
- The 100 fields and every other sentence of the votes are left out of the language files while the switch is off (`scripts/build_i18n.mjs`).

"Suggest a field" does not exist yet: its place is marked in `components/VoteBoard.tsx`.
