# Log in with GitHub, Google, X and LinkedIn: setup

Login is off until you configure it. With nothing set, the site looks exactly as it does today. There is no Log in
link, `/login` and `/account` answer 404, and every route under `/api/auth/` answers 404. Each provider switches on by
itself once its two secrets are set, and only while `SESSION_SECRET` is set too.

What it does (code: `lib/authcore.ts`, `lib/auth.ts`, `app/api/auth/`, `app/login`, `app/account`):

- A signed-in person has one page, `/account/work`: who is there, their figures and work, and at its end the folded "Account settings"
  (logins, password, email, sign out everywhere). `/account` leads there, and `/account/settings` too, with the settings open
  (`lib/accounthome.ts`): emails already sent and the routes point to both. What a change ended with (`?error=`, `?linked=`,
  `?done=`, `?mail=`) is said at the top of the page. While `ACCOUNT_WORK` is off the page has the settings only.
  Each view makes up to three small calls of the database for the settings, folded or not; nothing there waits for the work.
- Credits, points and profiles stay keyed by GitHub handle. Anyone can log in with any enabled provider. A profile
  (`/a/<handle>`) is claimed only by linking a GitHub account through GitHub's own OAuth login. Nobody types a handle.
- Once GitHub is linked, the person can add X and LinkedIn from `/account/settings`. Each is verified by its own OAuth login and
  then shown on the public profile: X as a link to `x.com/<handle>`, LinkedIn as the name LinkedIn returns. LinkedIn's
  OpenID Connect product gives no profile URL, so the LinkedIn entry is not a link.
- A Google, X or LinkedIn login without GitHub is a valid account (for example, to follow problems later), but it
  claims nothing and shows nothing.
- Accounts made of an identifier and a password are a separate switch: see "Identifier and password" below.
- Kept per linked account: the provider's user id, the handle (GitHub, X) or name, and the avatar URL. The providers'
  email addresses, passwords and access tokens are never stored. The tokens are used once in the callback and then dropped.
- Sessions last 7 days. Each one is a random token in a signed cookie (`__Host-lts_session`: HttpOnly, Secure,
  SameSite=Lax, HMAC-SHA256 with `SESSION_SECRET`). The database keeps only the token's SHA-256, in
  `oma_auth_sessions`. Log out ends the session in the database.
- The sign-out button (`lib/signout.ts`, `components/SignOut.tsx`) is behind the setting `ACCOUNT_SIGNOUT` in `cloudflare.config.ts`:
  see "Signing out" below.

## 1. Apply the database migration

Run `supabase/migrations/030_social_login.sql` in the Supabase SQL editor of the project, then 038 (passwords, and the proof
asked before a login is linked: needed even while passwords are off) and 041 (emails), in that order. Each file is one transaction: run it whole; after an error
nothing of it is left. 030 is idempotent: it only adds
new tables and functions, plus five branches in `oma_api`, and touches no existing table. Until it has run, logins
fail with "The site could not reach its database", so apply it before setting the secrets.

## 2. Create the OAuth apps

Every app gets exactly one callback (redirect) URL:

| Provider | Callback URL to register |
|---|---|
| GitHub | `https://lefttosolve.com/api/auth/github/callback` |
| Google | `https://lefttosolve.com/api/auth/google/callback` |
| X | `https://lefttosolve.com/api/auth/x/callback` |
| LinkedIn | `https://lefttosolve.com/api/auth/linkedin/callback` |

Use `https://lefttosolve.com` (not `www.`) everywhere. The site builds these URLs from `NEXT_PUBLIC_SITE_URL`.

### GitHub (an OAuth App, not a GitHub App)

1. Open https://github.com/organizations/lefttosolve2/settings/applications, or https://github.com/settings/developers
   for an app under your own account. Choose **OAuth Apps**, then **New OAuth App**.
2. Application name: `Left to Solve`. Homepage URL: `https://lefttosolve.com`.
3. Authorization callback URL: `https://lefttosolve.com/api/auth/github/callback`. Leave "Enable Device Flow" off.
4. Register the app. Copy the **Client ID**, then **Generate a new client secret** and copy it. It is shown once.
5. Secrets: `OAUTH_GITHUB_CLIENT_ID`, `OAUTH_GITHUB_CLIENT_SECRET`.

The site asks for no scope: GitHub then grants read access to public profile data only (id, login, name, avatar).
The flow uses PKCE (S256), which GitHub supports for OAuth Apps.

### Google (Google Cloud console)

1. Open https://console.cloud.google.com/ and create a project (for example `left-to-solve`), or pick an existing one.
2. Go to **Google Auth Platform** (APIs & Services, OAuth consent screen). Under **Branding**, set the app name
   `Left to Solve`, a support email and the authorized domain `lefttosolve.com`. Under **Audience**, choose
   **External** and **Publish app**. The scopes used (`openid`, `profile`) are not sensitive, so Google does not review them.
   An External app in production also needs three links under **Branding**: home page `https://lefttosolve.com`, privacy policy
   `https://lefttosolve.com/privacy`, terms of service `https://lefttosolve.com/terms`. For Google to show the name `Left to Solve`
   and not only the domain, press **Verify Branding**: the home page must then link to that same privacy page, and the domain must be verified in Search
   Console by an owner or editor of the project (https://support.google.com/cloud/answer/15549049).
   `/privacy` says what the login keeps: change it in the same pull request as the login.
3. Under **Clients**, choose **Create client**, then **Web application**. Name it `lefttosolve.com`.
4. Authorized redirect URIs: `https://lefttosolve.com/api/auth/google/callback`. Leave Authorized JavaScript origins
   empty.
5. Create the client, then copy the **Client ID** (ends in `.apps.googleusercontent.com`) and the **Client secret**.
6. Secrets: `OAUTH_GOOGLE_CLIENT_ID`, `OAUTH_GOOGLE_CLIENT_SECRET`.

### X (X developer portal)

1. Open https://developer.x.com/ and sign in to the developer portal. Under **Projects & Apps**, create an app inside
   a project, or open an existing one.
2. Under **User authentication settings**, choose **Set up**.
3. App permissions: **Read**. Type of App: **Web App, Automated App or Bot** (a confidential client).
4. Callback URI / Redirect URL: `https://lefttosolve.com/api/auth/x/callback`. Website URL: `https://lefttosolve.com`.
5. Save, then copy the **OAuth 2.0 Client ID** and **Client Secret** (Keys and tokens tab). The secret is shown once.
   These are the OAuth 2.0 credentials, not the API key and secret (OAuth 1.0a).
6. Secrets: `OAUTH_X_CLIENT_ID`, `OAUTH_X_CLIENT_SECRET`.

The site requests the scopes `users.read tweet.read` and calls `GET https://api.x.com/2/users/me` once per login.
Your X API access level must include that endpoint.

### LinkedIn (LinkedIn developers)

1. Open https://www.linkedin.com/developers/apps and choose **Create app**. LinkedIn requires a LinkedIn Page to
   associate (the Left to Solve page, or create one) and an app logo. Verify the app with the page when asked.
2. On the **Products** tab, request **Sign In with LinkedIn using OpenID Connect**. Access is granted at once.
3. On the **Auth** tab, under **Authorized redirect URLs for your app**, add
   `https://lefttosolve.com/api/auth/linkedin/callback`.
4. Copy the **Client ID** and the **Primary Client Secret** from the same tab.
5. Secrets: `OAUTH_LINKEDIN_CLIENT_ID`, `OAUTH_LINKEDIN_CLIENT_SECRET`.

The site requests `openid profile` and reads `https://api.linkedin.com/v2/userinfo` (id, name, picture). LinkedIn
accepts PKCE only from native apps, so its web flow relies on `state` and the client secret.

## 3. Set the Worker secrets

The Worker's environment comes from `cloudflare.config.ts` plus the secrets stored on the Worker in Cloudflare. The
deploy workflow (`.github/workflows/deploy-cloudflare.yml`, hourly, `cf deploy --force`) replaces plain variables set in
the dashboard but keeps secrets. So set every value below as a **Secret**, never as a plain-text variable, and put
nothing in the GitHub repository secrets: the workflow does not pass them to the Worker.

| Secret | Value |
|---|---|
| `SESSION_SECRET` | 32 or more random characters, for example from `openssl rand -base64 48`. Required: without it every provider is off. |
| `OAUTH_GITHUB_CLIENT_ID`, `OAUTH_GITHUB_CLIENT_SECRET` | from the GitHub OAuth App |
| `OAUTH_GOOGLE_CLIENT_ID`, `OAUTH_GOOGLE_CLIENT_SECRET` | from the Google client |
| `OAUTH_X_CLIENT_ID`, `OAUTH_X_CLIENT_SECRET` | from the X app (OAuth 2.0) |
| `OAUTH_LINKEDIN_CLIENT_ID`, `OAUTH_LINKEDIN_CLIENT_SECRET` | from the LinkedIn app |

You can set them in either of two ways:

- **Dashboard:** Workers & Pages, then `open-math-agents`, then Settings, then Variables and Secrets. Choose **Add**,
  set Type to **Secret**, enter the name and value, then **Deploy**.
- **Command line** (with `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID=53a1c594a629cbe458d0e0c26091eae3` in the
  environment). Each command prompts for the value, so it never lands in your shell history:

      npx wrangler@4 secret put SESSION_SECRET --name open-math-agents
      npx wrangler@4 secret put OAUTH_GITHUB_CLIENT_ID --name open-math-agents
      npx wrangler@4 secret put OAUTH_GITHUB_CLIENT_SECRET --name open-math-agents
      # ... and the same for GOOGLE, X and LINKEDIN

You can set only some providers: for example, only `SESSION_SECRET` and the two GitHub secrets give a login page with
GitHub alone. Setting a secret deploys a new Worker version at once. The Log in link then appears on each page as its
cached copy is refreshed, within about ten minutes.

## Identifier and password

Off until the setting `AUTH_PASSWORDS` in `cloudflare.config.ts` is `"1"`. It also needs `SESSION_SECRET` and the
migrations 030 and then 038 (`supabase/migrations/038_password_login.sql`: additive, idempotent). With `"0"` the forms are
absent and `/api/auth/password/*` answers 404. Code: `lib/passwordcore.ts`, `lib/passwordauth.ts`,
`app/api/auth/password/[action]/route.ts`.

- Same accounts and sessions as the other logins. An identifier claims no profile: only linking GitHub does.
- The identifier is private: shown to its owner on `/account/settings`, nowhere else. It cannot be a GitHub handle the site lists,
  except by the account that has linked that handle.
- Hashing: scrypt, N = 2^14, r = 8, p = 5 (16 MiB), a 16-byte salt per password; the parameters are stored with the hash, and
  a record under older ones is replaced at the next sign-in. About 0.2 s of CPU a try, which needs the Workers Paid plan.
- At least 10 characters, very common ones refused. No rule on kinds of characters.
- Reset links: see `docs/account-mail.md`, "Not flooding anybody".
- Tries: 10 per identifier and address, 40 per address, 60 per identifier, each in 15 minutes. A browser that has signed in
  before has its own count (a signed cookie, 180 days), so other people's tries do not stop it. Accounts made: 10 an hour
  per address (an IPv6 /64 counts as one address). Without the database nobody is let in.
- A new password ends every other session of the account.
- Recovery by email needs the emails of accounts to be on (`docs/account-mail.md`; `mailReady()`). Until then no address is asked for,
  and the form says that a lost password cannot be recovered.
- Off again: set `AUTH_PASSWORDS` back to `"0"`. The accounts stay for when it comes back; those who linked GitHub can still
  log in with it.

## Signing out

`ACCOUNT_SIGNOUT` `"1"` puts "Sign out" at the top of "My page"
(`/account/work`, beside "Settings"), on a computer and on a phone; since the shorter menu it is no longer in the header. Unset or `"0"`: only the "Log out" buttons at the end of the account settings, and the home page afterwards.

- The button is a plain form, `POST /api/auth/logout`, refused when it does not come from this site. "My page" is in the header of
  every page for everyone, and the browser shows it by the cookie `lts_in` (`lib/loginhint.ts`): pages stay shared and nothing more is
  asked of the server.
- It ends the session in the database, removes both cookies and leads to `/login?out=1`, which says "You are signed out". A session
  that is over already gives the same. If the database does not answer, the cookies go all the same and the page says that our side
  ends later. "Sign out everywhere" (`/account/settings`) then signs out this browser and says that the others may still be open.
- From that page, and from "Use another account" on `/login` (`?pick=1`), GitHub and Google are asked to show their account picker
  (`prompt=select_account`). X and LinkedIn document no such thing: log out there first. Signing out here never logs anybody out of them.
- "Back": everything under `/account` and `/login` is `no-store`; a page a browser kept whole asks for itself again (`HINT_SCRIPT_BACK`).

## 4. Check

1. Open https://lefttosolve.com/login: one button per configured provider.
2. Log in with GitHub. Your work opens; `/account/settings` shows `@<your handle>` and a link to your profile.
3. Link X and LinkedIn from `/account/settings`, then open `/a/<your handle>`. Within about ten minutes (the profile page and its
   data are cached for 5 minutes each), the header line shows `x.com/<handle>` and `LinkedIn: <name>`.
4. Log out from `/account/settings`, or with "Sign out" at the top of "My page" when `ACCOUNT_SIGNOUT` is `"1"`.

## Turning it off, rotating

- Delete a provider's two secrets to remove that provider. Delete `SESSION_SECRET` to turn login off entirely: the
  link disappears and `/login` goes back to 404. Accounts stay in the database for when it comes back.
- Changing `SESSION_SECRET` logs everyone out: the old cookies no longer verify.
- A client secret can be rotated at the provider and replaced with `wrangler secret put` at any time. Only logins in
  progress at that moment fail.

## Local development

Create a separate OAuth app per provider with the callback `http://localhost:3001/api/auth/<provider>/callback`. Put
`SESSION_SECRET`, the `OAUTH_*` pairs and `OAUTH_REDIRECT_BASE=http://localhost:3001` in `.dev.vars` (never commit
it), plus the desk's database settings (`SUPABASE_URL`, `SUPABASE_PUBLISHABLE_KEY`, `OMA_DB_SECRET`), because login
needs the database. Browsers accept the `Secure` cookies on `localhost`.

## Notes

- GitHub's answer decides who holds a handle, and its user id who the person is. The first user id that logs in under a name
  keeps it here (`oma_github_names`): another id logging in under it later, because the name was given up on GitHub, has an account
  that claims no profile. Its page says so. To give the name to its new holder, once checked by hand:
  `update oma_github_names set subject = '<GitHub user id>' where name = '<name, lower case>'`; it counts from their next login. Do
  not delete the row: the next id to log in under that name would keep it. The names of people credited before login existed are written into that table before login opens, from
  the authors of their pull requests; a name that is not in it goes to the first id that logs in under it.
- When a GitHub account logs in under a handle that another linked GitHub
  account held before (renamed since), the older link stops claiming it. A rename shows on the profile at the person's
  next GitHub login.
- `/login` and `/account` are rendered for each visitor and never cached (`worker/entry.ts` skips them). Every other
  page stays shared and cached, so the header always says "Log in". `/login` tells a signed-in visitor so and links to
  `/account`.
- An open session is not enough to add or remove a way to log in (linking or unlinking a provider, or adding a password). It takes the
  account's password, or a GitHub or Google sign-in under 15 minutes old. An account made with X or LinkedIn that has none
  of these gives its own sign-in of the last 15 minutes. `/start` has the database keep the proof (`oma_auth_link_ask`: that
  session, that provider, 10 minutes, once) and the callback uses it (`oma_auth_link_add`). A trigger on `oma_identities`
  refuses any other way in, so running 030 again does not undo the rule. The account's confirmed address, if emails are on,
  is told of what was added or removed.
- Unlinking (`oma_auth_link_remove`) ends every other session of the account, and so does adding a password. When the address has been told
  as often as it may be (3 an hour, 5 a day), unlinking goes on without one more message; linking waits. The last of GitHub, Google and the password (while
  passwords are on) stays: what is left must be able to give that proof again. A trigger refuses any other road out, 030's
  `oma_auth_unlink` included.
- "Log out everywhere" on `/account/settings` ends every session of the account; from a session opened with X or LinkedIn, only the ones opened
  the same way. At most 20 sessions are kept, and those of X and LinkedIn are the first to go.
- Sign-ins with a provider: 30 in 15 minutes from one address, 90 from one IPv6 /48 (counted by 038's table of tries, so 038 is needed
  even with GitHub alone).
- Changes of one account are done one after the other: each function holds the account's row first (`oma_auth_hold`).
- An account that has a password is not deleted by a plain `delete`: the database answers with an error. Delete its row of
  `oma_passwords` first.
- A link finishes only for the login that started it: logging out or in with another account in between stops it.
- The state-changing routes (start, unlink, logout, password) are POSTs from the site's own forms. They are refused when the
  browser's `Origin` is another site.
