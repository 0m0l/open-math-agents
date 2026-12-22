# Log in with GitHub, Google, X and LinkedIn: setup

Login is off until you configure it. With nothing set, the site looks exactly as it does today. There is no Log in
link, `/login` and `/account` answer 404, and every route under `/api/auth/` answers 404. Each provider switches on by
itself once its two secrets are set, and only while `SESSION_SECRET` is set too.

What it does (code: `lib/authcore.ts`, `lib/auth.ts`, `app/api/auth/`, `app/login`, `app/account`):

- Credits, points and profiles stay keyed by GitHub handle. Anyone can log in with any enabled provider. A profile
  (`/a/<handle>`) is claimed only by linking a GitHub account through GitHub's own OAuth login. Nobody types a handle.
- Once GitHub is linked, the person can add X and LinkedIn from `/account`. Each is verified by its own OAuth login and
  then shown on the public profile: X as a link to `x.com/<handle>`, LinkedIn as the name LinkedIn returns. LinkedIn's
  OpenID Connect product gives no profile URL, so the LinkedIn entry is not a link.
- A Google, X or LinkedIn login without GitHub is a valid account (for example, to follow problems later), but it
  claims nothing and shows nothing.
- Kept per linked account: the provider's user id, the handle (GitHub, X) or name, and the avatar URL. Email addresses,
  passwords and access tokens are never stored. The tokens are used once in the callback and then dropped.
- Sessions last 7 days. Each one is a random token in a signed cookie (`__Host-lts_session`: HttpOnly, Secure,
  SameSite=Lax, HMAC-SHA256 with `SESSION_SECRET`). The database keeps only the token's SHA-256, in
  `oma_auth_sessions`. Log out ends the session in the database.

## 1. Apply the database migration

Run `supabase/migrations/030_social_login.sql` in the Supabase SQL editor of the project. It is idempotent: it only adds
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
   **External** and **Publish app**. The scopes used (`openid`, `profile`) are not sensitive, so no review is needed.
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

## 4. Check

1. Open https://lefttosolve.com/login: one button per configured provider.
2. Log in with GitHub. `/account` shows `@<your handle>` and a link to your profile.
3. Link X and LinkedIn from `/account`, then open `/a/<your handle>`. Within about ten minutes (the profile page and its
   data are cached for 5 minutes each), the header line shows `x.com/<handle>` and `LinkedIn: <name>`.
4. Log out from `/account`.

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

- GitHub's answer decides who holds a handle. When a GitHub account logs in under a handle that another linked GitHub
  account held before (renamed since), the older link stops claiming it. A rename shows on the profile at the person's
  next GitHub login.
- `/login` and `/account` are rendered for each visitor and never cached (`worker/entry.ts` skips them). Every other
  page stays shared and cached, so the header always says "Log in". `/login` tells a signed-in visitor so and links to
  `/account`.
- The state-changing routes (start, unlink, logout) are POSTs from the site's own forms. They are refused when the
  browser's `Origin` is another site.
