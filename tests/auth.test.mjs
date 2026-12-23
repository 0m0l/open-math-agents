// Log in with GitHub, Google, X or LinkedIn (lib/authcore.ts, docs/auth-setup.md): state and PKCE, the signed cookies,
// every provider off unless configured, and that only GitHub's own OAuth answer claims a profile. No network, no
// database (supabase/migrations/030_social_login.sql is run against PostgreSQL by tests/test_auth_sql.sh).
// Run: node --experimental-strip-types --no-warnings --test tests/auth.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";
import {
  authConfig, authorizeUrl, b64url, b64urlDecode, claimedHandle, cookieHeader, finishFlow, FLOW_COOKIE, FLOW_TTL_S, idTokenClaims,
  identityFromProfile, linkRefusal, newSession, pkceChallenge, pkcePair, PROVIDERS, publicSocial, readCookie, redirectUri, sameOrigin,
  sessionIdHash, SESSION_COOKIE, SESSION_TTL_S, sign, socialFromDb, unlinkRefusal, startFlow, tokenRequest, unsign,
} from "../lib/authcore.ts";
import { settleHeld, wroteIt } from "../lib/heldnamecore.ts";

const SECRET = "s".repeat(40);
const OTHER = "t".repeat(40);
const full = {
  SESSION_SECRET: SECRET,
  OAUTH_GITHUB_CLIENT_ID: "gh-id", OAUTH_GITHUB_CLIENT_SECRET: "gh-secret",
  OAUTH_GOOGLE_CLIENT_ID: "go-id.apps.googleusercontent.com", OAUTH_GOOGLE_CLIENT_SECRET: "go-secret",
  OAUTH_X_CLIENT_ID: "x-id", OAUTH_X_CLIENT_SECRET: "x-secret",
  OAUTH_LINKEDIN_CLIENT_ID: "li-id", OAUTH_LINKEDIN_CLIENT_SECRET: "li-secret",
};
const cookieValue = (setCookie) => setCookie.split(";")[0].split("=").slice(1).join("=");

// --- provider off unless configured ----------------------------------------------------------------------------------

test("with nothing set, no provider is enabled (no login link, /login and /api/auth answer 404)", () => {
  assert.deepEqual(authConfig({}).providers, []);
  assert.deepEqual(authConfig({ NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" }).providers, []);
});

test("a provider needs both its client id and secret; nothing is on without a SESSION_SECRET of 32+ characters", () => {
  assert.deepEqual(authConfig({ SESSION_SECRET: SECRET, OAUTH_GITHUB_CLIENT_ID: "a" }).providers, []);
  assert.deepEqual(authConfig({ SESSION_SECRET: SECRET, OAUTH_GITHUB_CLIENT_SECRET: "a" }).providers, []);
  assert.deepEqual(authConfig({ ...full, SESSION_SECRET: undefined }).providers, []);
  assert.deepEqual(authConfig({ ...full, SESSION_SECRET: "short" }).providers, []);
  assert.deepEqual(authConfig({ ...full, SESSION_SECRET: " ".repeat(40) }).providers, []);
  assert.deepEqual(authConfig({ ...full, OAUTH_X_CLIENT_SECRET: " " }).providers.map((p) => p.id), ["github", "google", "linkedin"]);
  assert.deepEqual(authConfig(full).providers.map((p) => p.id), ["github", "google", "x", "linkedin"]);
  for (const id of ["github", "google", "x", "linkedin"]) {
    const env = PROVIDERS[id].env;
    const one = authConfig({ SESSION_SECRET: SECRET, [`OAUTH_${env}_CLIENT_ID`]: "i", [`OAUTH_${env}_CLIENT_SECRET`]: "s" });
    assert.deepEqual(one.providers.map((p) => p.id), [id]);
  }
});

test("callback URLs are https://lefttosolve.com/api/auth/<provider>/callback", () => {
  const cfg = authConfig(full);
  assert.equal(cfg.base, "https://lefttosolve.com");
  assert.equal(redirectUri(cfg.base, "github"), "https://lefttosolve.com/api/auth/github/callback");
  assert.equal(redirectUri(cfg.base, "linkedin"), "https://lefttosolve.com/api/auth/linkedin/callback");
  assert.equal(authConfig({ ...full, OAUTH_REDIRECT_BASE: "http://localhost:3001/" }).base, "http://localhost:3001");
});

// --- PKCE and state ---------------------------------------------------------------------------------------------------

test("PKCE S256 matches RFC 7636 appendix B, and each verifier is fresh and 43 characters", async () => {
  assert.equal(await pkceChallenge("dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"), "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM");
  const a = await pkcePair(), b = await pkcePair();
  assert.match(a.verifier, /^[A-Za-z0-9_-]{43}$/);
  assert.notEqual(a.verifier, b.verifier);
  assert.equal(a.challenge, createHash("sha256").update(a.verifier).digest("base64url"));
});

test("the flow cookie carries state, verifier and nonce; the callback accepts only its own state, provider and time", async () => {
  const now = 1_800_000_000_000;
  const { flow, cookie } = await startFlow(SECRET, "github", "login", now);
  assert.match(cookie, new RegExp(`^${FLOW_COOKIE}=`));
  assert.match(cookie, /; Max-Age=600; HttpOnly; Secure; SameSite=Lax$/);
  const v = cookieValue(cookie);
  assert.equal(((await finishFlow(SECRET, v, flow.s, "github", now + 1000))).flow?.v, flow.v);
  assert.deepEqual(await finishFlow(SECRET, v, (flow.s[0] === "x" ? "y" : "x") + flow.s.slice(1), "github", now), { error: "state_mismatch" });
  assert.deepEqual(await finishFlow(SECRET, v, null, "github", now), { error: "state_mismatch" });
  assert.deepEqual(await finishFlow(SECRET, v, flow.s, "google", now), { error: "provider_mismatch" });
  assert.deepEqual(await finishFlow(SECRET, v, flow.s, "github", now + FLOW_TTL_S * 1000 + 1), { error: "flow_expired" });
  assert.deepEqual(await finishFlow(SECRET, null, flow.s, "github", now), { error: "flow_missing" });
  assert.deepEqual(await finishFlow(OTHER, v, flow.s, "github", now), { error: "flow_invalid" });
  // a flow rewritten by the visitor (another provider, a later expiry) no longer carries our signature
  const [payload, mac] = v.split(".");
  const forged = JSON.parse(new TextDecoder().decode(b64urlDecode(payload)));
  forged.p = "google"; forged.e = now + 10 ** 9;
  const forgedValue = `${b64url(new TextEncoder().encode(JSON.stringify(forged)))}.${mac}`;
  assert.deepEqual(await finishFlow(SECRET, forgedValue, flow.s, "google", now), { error: "flow_invalid" });
  // two flows never share a state
  const again = await startFlow(SECRET, "github", "login", now);
  assert.notEqual(again.flow.s, flow.s);
  assert.deepEqual(await finishFlow(SECRET, cookieValue(again.cookie), flow.s, "github", now), { error: "state_mismatch" });
});

test("authorization URLs: state always; PKCE S256 for GitHub, Google and X; nonce for Google; X's scopes", async () => {
  const cfg = authConfig(full);
  for (const p of cfg.providers) {
    const { flow, challenge } = await startFlow(SECRET, p.id, "login");
    const u = new URL(authorizeUrl(PROVIDERS[p.id], p.clientId, redirectUri(cfg.base, p.id), flow, challenge));
    assert.equal(u.searchParams.get("response_type"), "code");
    assert.equal(u.searchParams.get("state"), flow.s);
    assert.equal(u.searchParams.get("client_id"), p.clientId);
    assert.equal(u.searchParams.get("redirect_uri"), `https://lefttosolve.com/api/auth/${p.id}/callback`);
    if (p.id === "linkedin") assert.equal(u.searchParams.get("code_challenge"), null);
    else {
      assert.equal(u.searchParams.get("code_challenge"), challenge);
      assert.equal(u.searchParams.get("code_challenge_method"), "S256");
    }
    assert.equal(u.searchParams.get("nonce"), p.id === "google" ? flow.n : null);
  }
  const x = cfg.providers.find((p) => p.id === "x");
  const { flow, challenge } = await startFlow(SECRET, "x", "login");
  assert.equal(new URL(authorizeUrl(PROVIDERS.x, x.clientId, "r", flow, challenge)).searchParams.get("scope"), "users.read tweet.read");
  assert.equal(PROVIDERS.google.scope, "openid profile");
  assert.equal(PROVIDERS.linkedin.scope, "openid profile");
});

test("token requests send the PKCE verifier; X authenticates with HTTP Basic, the others with form fields", async () => {
  const cfg = authConfig(full);
  for (const p of cfg.providers) {
    const { flow } = await startFlow(SECRET, p.id, "login");
    const { url, init } = tokenRequest(PROVIDERS[p.id], p, redirectUri(cfg.base, p.id), "the-code", flow);
    const body = new URLSearchParams(init.body);
    assert.equal(url, PROVIDERS[p.id].token);
    assert.equal(init.method, "POST");
    assert.equal(body.get("code"), "the-code");
    assert.equal(body.get("grant_type"), "authorization_code");
    assert.equal(body.get("code_verifier"), p.id === "linkedin" ? null : flow.v);
    if (p.id === "x") {
      assert.equal(init.headers.Authorization, `Basic ${Buffer.from("x-id:x-secret").toString("base64")}`);
      assert.equal(body.get("client_secret"), null);
    } else {
      assert.equal(body.get("client_secret"), p.clientSecret);
      assert.equal(init.headers.Authorization, undefined);
    }
  }
});

test("Google's ID token is accepted only for our client id, Google's issuer, before expiry and with this flow's nonce", () => {
  const jwt = (claims) => `${b64url(new TextEncoder().encode('{"alg":"RS256"}'))}.${b64url(new TextEncoder().encode(JSON.stringify(claims)))}.sig`;
  const now = 1_800_000_000_000;
  const good = { iss: "https://accounts.google.com", aud: "cid", exp: now / 1000 + 600, nonce: "n1", sub: "1234567890", name: "Ada" };
  assert.equal(idTokenClaims(jwt(good), "cid", "n1", now)?.sub, "1234567890");
  assert.equal(idTokenClaims(jwt({ ...good, aud: "other" }), "cid", "n1", now), null);
  assert.equal(idTokenClaims(jwt({ ...good, iss: "https://evil.example" }), "cid", "n1", now), null);
  assert.equal(idTokenClaims(jwt({ ...good, exp: now / 1000 - 3600 }), "cid", "n1", now), null);
  assert.equal(idTokenClaims(jwt({ ...good, nonce: "n2" }), "cid", "n1", now), null);
  assert.equal(idTokenClaims(jwt({ ...good, nonce: undefined }), "cid", "n1", now), null);
  assert.equal(idTokenClaims("not-a-jwt", "cid", "n1", now), null);
});

// --- cookies and sessions ---------------------------------------------------------------------------------------------

test("signed values: tampering, another secret or another purpose are refused", async () => {
  const s = await sign(SECRET, "session", "abc");
  assert.equal(await unsign(SECRET, "session", s), "abc");
  assert.equal(await unsign(OTHER, "session", s), null);
  assert.equal(await unsign(SECRET, "flow", s), null);
  assert.equal(await unsign(SECRET, "session", "abd" + s.slice(3)), null);
  assert.equal(await unsign(SECRET, "session", s.slice(0, -2) + (s.endsWith("AA") ? "BB" : "AA")), null);
  for (const bad of [null, undefined, "", "abc", ".", "abc.", "abc.!!!!", "x".repeat(5000)]) assert.equal(await unsign(SECRET, "session", bad), null);
  assert.equal(await unsign("", "session", s), null);
});

test("the session cookie is __Host-, HttpOnly, Secure, SameSite=Lax, 7 days; the database sees only the token's SHA-256", async () => {
  const s = await newSession(SECRET);
  assert.match(s.cookie, /^__Host-lts_session=[A-Za-z0-9_-]{43}\.[A-Za-z0-9_-]{43}; Path=\/; Max-Age=604800; HttpOnly; Secure; SameSite=Lax$/);
  assert.equal(SESSION_TTL_S, 604800);
  assert.equal(s.idHash, createHash("sha256").update(s.token).digest("hex"));
  assert.ok(!s.cookie.includes(s.idHash));
  const header = `theme=dark; ${s.cookie.split(";")[0]}; other=1`;
  assert.equal(readCookie(header, SESSION_COOKIE), cookieValue(s.cookie));
  assert.equal(await sessionIdHash(SECRET, readCookie(header, SESSION_COOKIE)), s.idHash);
  assert.equal(await sessionIdHash(OTHER, readCookie(header, SESSION_COOKIE)), null);
  // a flow cookie is not a session cookie, even though both are signed with the same secret
  const { cookie } = await startFlow(SECRET, "github", "login");
  assert.equal(await sessionIdHash(SECRET, cookieValue(cookie)), null);
  // an unsigned token (or a typed one) is nothing
  assert.equal(await sessionIdHash(SECRET, s.token), null);
  assert.equal(cookieHeader("a", "", 0), "a=; Path=/; Max-Age=0; HttpOnly; Secure; SameSite=Lax");
});

test("CSRF: state-changing POSTs are accepted only from this site's own origin", () => {
  const u = "https://lefttosolve.com/api/auth/github/start";
  assert.equal(sameOrigin(u, "https://lefttosolve.com", "same-origin"), true);
  assert.equal(sameOrigin(u, null, "same-origin"), true);
  assert.equal(sameOrigin(u, "https://evil.example", "cross-site"), false);
  assert.equal(sameOrigin(u, "https://lefttosolve.com.evil.example", null), false);
  assert.equal(sameOrigin(u, "null", null), false);
  assert.equal(sameOrigin(u, null, "cross-site"), false);
  assert.equal(sameOrigin(u, null, null), false);
});

// --- a claim requires GitHub OAuth -------------------------------------------------------------------------------------

test("identities come from the provider's answer: GitHub and X need their id and a valid handle; Google and LinkedIn have no handle", () => {
  assert.deepEqual(identityFromProfile("github", { id: 583231, login: "octocat", name: "The Octocat", avatar_url: "https://avatars.githubusercontent.com/u/583231" }),
    { provider: "github", subject: "583231", handle: "octocat", name: "The Octocat", avatar: "https://avatars.githubusercontent.com/u/583231" });
  assert.equal(identityFromProfile("github", { login: "octocat" }), null);
  assert.equal(identityFromProfile("github", { id: 1, login: "-bad" }), null);
  assert.equal(identityFromProfile("github", { id: 1, login: "a".repeat(40) }), null);
  assert.equal(identityFromProfile("x", { id: "2244994945", username: "XDevelopers", name: "Developers" })?.handle, "XDevelopers");
  assert.equal(identityFromProfile("x", { id: "1", username: "has space" }), null);
  const g = identityFromProfile("google", { sub: "110169484474386276334", name: "Ada", picture: "javascript:alert(1)", login: "octocat" });
  assert.deepEqual(g, { provider: "google", subject: "110169484474386276334", handle: null, name: "Ada", avatar: null });
  assert.equal(identityFromProfile("linkedin", { sub: "782bbtaQ", name: "Ada L", picture: "https://media.licdn.com/a.jpg" })?.handle, null);
  assert.equal(identityFromProfile("linkedin", {}), null);
});

test("only a GitHub identity claims a profile; Google, X or LinkedIn alone claim nothing and show nothing", () => {
  const gh = { provider: "github", handle: "octocat", name: null };
  const x = { provider: "x", handle: "octocat", name: "Octo" };
  const li = { provider: "linkedin", handle: null, name: "Octo Cat" };
  const go = { provider: "google", handle: null, name: "octocat" };
  assert.equal(claimedHandle([x, li, go]), null);
  assert.equal(claimedHandle([{ provider: "x", handle: "torvalds" }]), null);
  assert.deepEqual(publicSocial([x, li, go]), { x: null, linkedin: null });
  assert.equal(claimedHandle([go, gh]), "octocat");
  assert.deepEqual(publicSocial([gh, x, li, go]), { x: "octocat", linkedin: "Octo Cat" });
  assert.deepEqual(publicSocial([gh]), { x: null, linkedin: null });
  // a GitHub identity whose handle GitHub gave to someone else since (cleared by the database) claims nothing
  assert.equal(claimedHandle([{ provider: "github", handle: null }, x]), null);
});

test("linking: needs a login; X and LinkedIn only after GitHub; Google signs in but is not linked", () => {
  for (const p of ["github", "google", "x", "linkedin"]) assert.equal(linkRefusal("login", p, false, []), null);
  assert.equal(linkRefusal("link", "github", false, []), "not_signed_in");
  assert.equal(linkRefusal("link", "github", true, ["google"]), null);
  assert.equal(linkRefusal("link", "x", true, ["google"]), "needs_github");
  assert.equal(linkRefusal("link", "linkedin", true, ["x"]), "needs_github");
  assert.equal(linkRefusal("link", "x", true, ["github"]), null);
  assert.equal(linkRefusal("link", "linkedin", true, ["google", "github"]), null);
  assert.equal(linkRefusal("link", "google", true, ["github"]), "not_linkable");
});

test("the profile's X and LinkedIn are cleaned before they are shown", () => {
  assert.deepEqual(socialFromDb({ x: "octocat", linkedin: "Octo Cat" }), { x: "octocat", linkedin: "Octo Cat" });
  assert.deepEqual(socialFromDb({ x: "javascript:alert(1)", linkedin: 5 }), { x: null, linkedin: null });
  assert.deepEqual(socialFromDb(null), { x: null, linkedin: null });
});

test("what may be unlinked: never the last login that can prove who is there; a password is one", () => {
  assert.equal(unlinkRefusal("github", ["github"], false), "last_identity");
  assert.equal(unlinkRefusal("x", ["x"], false), "last_identity");
  assert.equal(unlinkRefusal("github", ["github", "x", "linkedin"], false), "last_proof");
  assert.equal(unlinkRefusal("google", ["google", "x"], false), "last_proof");
  for (const [p, all] of [["github", ["github", "google"]], ["x", ["github", "x"]], ["linkedin", ["x", "linkedin"]]]) assert.equal(unlinkRefusal(p, all, false), null, p);
  for (const p of ["github", "x"]) assert.equal(unlinkRefusal(p, [p], true), null);
});

test("unlinking asks what linking asks, form bodies are read up to a limit, and the log names the call only", () => {
  const read = (f) => readFileSync(f, "utf8"), un = read("app/api/auth/unlink/route.ts");
  assert.match(un, /passwordProof[\s\S]*if \("error" in proof\) return[\s\S]*unlinkIdentity/);
  assert.match(read("lib/auth.ts"), /"auth_link_remove"/);
  for (const f of ["app/api/auth/unlink/route.ts", "app/api/auth/[provider]/start/route.ts", "app/api/auth/logout/route.ts", "app/api/mail/confirm/route.ts", "app/api/mail/unsubscribe/route.ts", "app/api/account/mail/route.ts", "app/api/auth/password/[action]/route.ts"]) {
    assert.ok(!/\.formData\(|\.text\(\)|\.json\(\)/.test(read(f)), `${f} reads a body without a limit`);
    assert.match(read(f), /readCapped\(req, \w+\)/, f);
  }
  for (const f of ["lib/auth.ts", "lib/heldname.ts", "lib/passwordauth.ts", "app/api/auth/[provider]/callback/route.ts", "app/api/auth/password/[action]/route.ts"])
    for (const m of read(f).matchAll(/console\.\w+\((.*)\);/g)) assert.ok(!/,\s*(?:e|err|error|String\(e\))\s*$/.test(m[1]), `${f}: ${m[0]}`);
});

test("each account migration is one transaction: all of the file or nothing", () => {
  for (const f of ["030_social_login", "038_password_login", "041_account_mail", "044_held_names"]) {
    const sql = readFileSync(`supabase/migrations/${f}.sql`, "utf8").replace(/^\s*--.*$/gm, "").trim();
    assert.ok(sql.startsWith("begin;") && sql.endsWith("commit;") && sql.match(/^(begin|commit);$/gm).length === 2, f);
  }
});

test("a name held for nobody goes only to the user id that wrote every pull request read for it", async () => {
  const me = { provider: "github", subject: "583231", handle: "Octocat", name: null, avatar: null };
  const pull = (n, over = {}, user = {}) => ({ number: n, merged: true, user: { id: 583231, login: "octocat", type: "User", ...user }, ...over });
  assert.equal(wroteIt(pull(7), 7, me), true);
  for (const [why, p] of [["no answer", null], ["another number", pull(8)], ["not merged", pull(7, { merged: false })], ["no author", pull(7, { user: null })],
    ["another id under the same name", pull(7, {}, { id: 583232 })], ["the same id under another name", pull(7, {}, { login: "octocat2" })],
    ["not a person", pull(7, {}, { type: "Bot" })], ["an id that is text", pull(7, {}, { id: "583231" })]]) assert.equal(wroteIt(p, 7, me), false, why);

  const run = async (id, { prs = [7, 9], may = true, pulls = (n) => pull(n), ok = true } = {}) => {
    const did = [];
    const given = await settleHeld(id, {
      held: async (name) => { did.push(`held ${name}`); return prs; },
      may: async () => { did.push("may"); return may; },
      pull: async (n) => { did.push(`pull ${n}`); return pulls(n); },
      give: async (name, subject, l) => { did.push(`give ${name} ${subject} ${l}`); return { ok }; },
    });
    return [given, ...did];
  };
  assert.deepEqual(await run(me), [true, "held Octocat", "may", "pull 7", "pull 9", "give Octocat 583231 7,9"]);
  assert.deepEqual(await run(me, { ok: false }), [false, "held Octocat", "may", "pull 7", "pull 9", "give Octocat 583231 7,9"]);
  // one that disagrees, or is missing, is enough to leave it held
  for (const odd of [pull(9, {}, { id: 1 }), null]) assert.deepEqual(await run(me, { pulls: (n) => (n === 9 ? odd : pull(n)) }), [false, "held Octocat", "may", "pull 7", "pull 9"]);
  // not held, no pull request, or a list that is not one: GitHub is not asked
  for (const prs of [null, [], ["7"], [0], [1, 2, 3, 4], { 0: 7 }]) assert.deepEqual(await run(me, { prs }), [false, "held Octocat"]);
  assert.deepEqual(await run(me, { may: false }), [false, "held Octocat", "may"]);
  // another provider, or no name: nothing is read
  assert.deepEqual(await run({ ...me, provider: "x" }), [false]);
  assert.deepEqual(await run({ ...me, handle: null }), [false]);
  const cb = readFileSync("app/api/auth/[provider]/callback/route.ts", "utf8");
  assert.match(cb, /providerTake[\s\S]*if \(id === "github"\) await settleName\(cfg, identity\);[\s\S]*linkIdentity/, "before the login is written, after its limit");
});

test("no auth route takes a handle from the visitor: forms carry only mode and provider (and the password forms' own fields)", () => {
  const files = [];
  const walk = (d) => { for (const f of readdirSync(d)) { const p = join(d, f); if (statSync(p).isDirectory()) walk(p); else if (p.endsWith(".ts")) files.push(p); } };
  walk("app/api/auth");
  assert.ok(files.length >= 4);
  for (const f of files) {
    const src = readFileSync(f, "utf8");
    const fields = [...src.matchAll(/(?:\.get|\btext)\("([a-z_-]+)"\)/g)].map((m) => m[1]);
    const typed = f.includes("password") ? ["identifier", "password", "new_password", "again", "email", "token"] : f.includes("start") || f.includes("unlink") ? ["password"] : f.includes("logout") ? ["all"] : [];
    for (const k of fields) assert.ok(["mode", "provider", "state", "code", "origin", "sec-fetch-site", "cookie", ...typed].includes(k), `${f} reads ${k}`);
    assert.ok(!/handle/.test(src.replace(/\/\/.*$|\/\*[\s\S]*?\*\//gm, "")), `${f} mentions a handle`);
  }
});

test("the database applies the same rules (030_social_login.sql): X and LinkedIn need GitHub; profiles read GitHub identities only", () => {
  const sql = readFileSync("supabase/migrations/030_social_login.sql", "utf8");
  assert.match(sql, /p_provider <> 'github' and not exists \(select 1 from oma_identities where account_id = v_current and provider = 'github'\)/);
  assert.match(sql, /return json_build_object\('error', 'needs_github'\)/);
  assert.match(sql, /where provider = 'github' and lower\(handle\) = lower\(p_handle\)/);
  assert.ok(!/access_token|refresh_token|email/i.test(sql.replace(/--.*$/gm, "")), "no token or email column");
});
