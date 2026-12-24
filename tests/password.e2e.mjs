// Accounts made of an identifier and a password, through the site as a browser (and as somebody hostile) sees it:
// making an account, signing in, the same answer and time for an unknown identifier, limits on tries that a stranger
// cannot use to lock the owner out, other browsers logged out by a new password, requests from other sites, cookies and
// caching. Needs a running copy with AUTH_PASSWORDS=1, a SESSION_SECRET, OAUTH_REDIRECT_BASE = BASE and a SCRATCH
// database holding 002, 030 and 038 (it creates accounts: never run it against the live site, and it refuses to).
// Run: BASE=http://localhost:3961 node tests/password.e2e.mjs
const BASE = process.env.BASE ?? "http://localhost:3961";
if (!/^http:\/\/(localhost|127\.0\.0\.1)(:|$)/.test(BASE)) { console.error("local copies only"); process.exit(2); }
let failures = 0, checks = 0;
const ok = (name, cond, extra = "") => { checks++; console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const run = Math.random().toString(36).slice(2, 8);
const ip = (n) => `198.51.${100 + Math.floor(n / 250)}.${1 + (n % 250)}`;
const base = Math.floor(Math.random() * 20000);

/** A browser: a cookie jar and an address. */
const browser = (n) => {
  const jar = new Map();
  const send = async (path, init = {}) => {
    const res = await fetch(BASE + path, { redirect: "manual", ...init, headers: { "cf-connecting-ip": ip(base + n), ...(jar.size ? { cookie: [...jar].map(([k, v]) => `${k}=${v}`).join("; ") } : {}), ...(init.headers ?? {}) } });
    for (const c of res.headers.getSetCookie()) {
      const [kv] = c.split(";"), i = kv.indexOf("=");
      if (/Max-Age=0/.test(c)) jar.delete(kv.slice(0, i)); else jar.set(kv.slice(0, i), kv.slice(i + 1));
    }
    return res;
  };
  return {
    jar, get: (p) => send(p),
    post: (p, body, headers = {}) => send(`/api/auth/${p}`, { method: "POST", body: new URLSearchParams(body), headers: { origin: BASE, ...headers } }),
  };
};
const to = (r) => (r.headers.get("location") ?? "").replace(BASE, "");
const id = `rosa.${run}`, pw = "violet harbour ninety spoons", pw2 = "seven quiet lamps at noon";

const home = browser(1);
// --- making an account
let r = await home.post("password/signup", { identifier: id, password: "password123" });
ok("a common password is refused", to(r) === "/login?new=1&error=password_common" && !r.headers.getSetCookie().length, to(r));
r = await home.post("password/signup", { identifier: "rosa@example.com", password: pw });
ok("an email address is no identifier", to(r) === "/login?new=1&error=identifier_form", to(r));
r = await home.post("password/signup", { identifier: ` ${id.toUpperCase()} `, password: pw });
ok("an account is made and signed in", r.status === 303 && to(r) === "/account?done=signup", `${r.status} ${to(r)}`);
const set = r.headers.getSetCookie();
ok("both cookies are __Host-, HttpOnly, Secure, SameSite=Lax", set.length === 2 && set.every((c) => /^__Host-lts_\w+=.*; Path=\/; Max-Age=\d+; HttpOnly; Secure; SameSite=Lax$/.test(c)));
ok("no answer of the login can be stored", r.headers.get("cache-control") === "no-store");
ok("neither cookie shows the identifier", set.every((c) => !decodeURIComponent(c).includes(run)));
r = await home.get("/account/work?settings=open");
let html = await r.text();
ok("the account page shows it to its owner, uncached", html.includes(`<b>${id}</b>`) && /no-store/.test(r.headers.get("cache-control") ?? ""));
ok("the identifier is never written as a handle, and claims no profile", !html.includes(`@${id}`) && !html.includes(`/a/${id}`) && html.includes("this login claims no profile"));
const stranger = browser(2);
r = await stranger.get("/account/work?settings=open");
ok("somebody else sees nothing of it", [303, 307].includes(r.status) && to(r) === "/login");
r = await stranger.post("password/signup", { identifier: id, password: pw });
ok("an identifier is one person's", to(r) === "/login?new=1&error=identifier_taken", to(r));

// --- signing in
const other = browser(3);
r = await other.post("password/signin", { identifier: id, password: pw });
ok("another browser signs in", to(r) === "/account" && other.jar.has("__Host-lts_session"), to(r));
const seen = [];
for (const [i, who] of [[4, id], [5, `nobody.${run}`]]) {
  const b = browser(i), t = [];
  let last;
  for (let k = 0; k < 7; k++) { const t0 = performance.now(); last = await b.post("password/signin", { identifier: who, password: "wrong but long enough" }); t.push(performance.now() - t0); }
  seen.push({ status: last.status, to: to(last), headers: [...last.headers.keys()].filter((h) => h !== "date").sort().join(), cookies: last.headers.getSetCookie().length, ms: t.sort((a, c) => a - c)[3] });
}
ok("a wrong password and an unknown identifier get the same answer", JSON.stringify({ ...seen[0], ms: 0 }) === JSON.stringify({ ...seen[1], ms: 0 }) && seen[0].to === "/login?error=bad_login", JSON.stringify(seen));
ok("and take the same time", Math.abs(seen[0].ms - seen[1].ms) < 0.35 * Math.max(seen[0].ms, seen[1].ms), JSON.stringify(seen));
console.log(`     wrong password ${seen[0].ms.toFixed(0)} ms, unknown identifier ${seen[1].ms.toFixed(0)} ms (medians)`);

// --- requests that are not this site's
for (const [what, headers] of [["another site", { origin: "https://evil.example" }], ["a page without an address", { origin: "null" }], ["a lookalike", { origin: `${BASE}.evil.example` }]]) {
  r = await browser(6).post("password/signin", { identifier: id, password: pw }, headers);
  ok(`a form from ${what} is refused`, r.status === 403 && !r.headers.getSetCookie().length, String(r.status));
}
r = await home.post("password/change", { password: pw, new_password: pw2, again: pw2 }, { origin: "https://evil.example" });
ok("nor can it change a password", r.status === 403);
r = await fetch(`${BASE}/api/auth/password/signin?identifier=${id}&password=x`, { redirect: "manual" });
ok("a plain link does nothing", r.status === 405 || r.status === 404, String(r.status));
r = await browser(6).post("password/signin", { identifier: id, password: "x".repeat(200_000) });
ok("an oversized form is a plain refusal", to(r) === "/login?error=bad_login", to(r));
r = await browser(6).post("password/nothing", {});
ok("no other action exists", r.status === 404);

// --- limits, and an owner who is never locked out
const bad = browser(7);
let limited = 0, wrong = 0;
for (let k = 0; k < 13; k++) { const t = to(await bad.post("password/signin", { identifier: id, password: `guess number ${k} here` })); if (t.endsWith("rate_limited")) limited++; else if (t.endsWith("bad_login")) wrong++; }
ok("one address gets 10 tries at an identifier", wrong === 10 && limited === 3, `${wrong} answered, ${limited} refused`);
r = await bad.post("password/signin", { identifier: id, password: pw });
ok("then not even the right password is tried from there", to(r).endsWith("rate_limited"), to(r));
r = await browser(8).post("password/signin", { identifier: id, password: pw });
ok("the owner still gets in from another address", to(r) === "/account", to(r));
const atOnce = browser(9);
const burst = await Promise.all(Array.from({ length: 24 }, (_, k) => atOnce.post("password/signin", { identifier: id, password: `burst guess ${k} here` }).then(to)));
ok("tries sent all at once are counted all the same", burst.filter((t) => t.endsWith("bad_login")).length === 10, String(burst.filter((t) => t.endsWith("bad_login")).length));
// from many addresses: the identifier's own count fills
let answered = 0, full = false;
for (let k = 0; k < 90 && !full; k += 10) {
  const got = await Promise.all(Array.from({ length: 10 }, (_, j) => browser(100 + k + j).post("password/signin", { identifier: id, password: "spread guess here" }).then(to)));
  answered += got.filter((t) => t.endsWith("bad_login")).length; full = got.some((t) => t.endsWith("rate_limited"));
}
ok("tries from many addresses stop too", full && answered <= 60, `${answered} answered`);
r = await browser(300).post("password/signin", { identifier: id, password: pw });
ok("a new browser waits then (15 minutes at most)", to(r).endsWith("rate_limited"), to(r));
await home.post("logout", {});
ok("log out ends the session and keeps the browser known", !home.jar.has("__Host-lts_session") && home.jar.has("__Host-lts_known"));
r = await home.post("password/signin", { identifier: id, password: pw });
ok("the owner's own browser gets in during all that", to(r) === "/account", to(r));
const thief = browser(301); thief.jar.set("__Host-lts_known", home.jar.get("__Host-lts_known").replace(/^./, (c) => (c === "a" ? "b" : "a")));
r = await thief.post("password/signin", { identifier: id, password: pw });
ok("a made-up known-browser cookie gives nothing", to(r).endsWith("rate_limited"), to(r));

// --- a new password
r = await home.post("password/change", { password: "not the current one", new_password: pw2, again: pw2 });
ok("a change needs the current password", to(r) === "/account?error=bad_password", to(r));
r = await home.post("password/change", { password: pw, new_password: pw2, again: "different thing here" });
ok("and the new one twice", to(r) === "/account?error=password_differs", to(r));
r = await home.post("password/change", { password: pw, new_password: `${id}1`, again: `${id}1` });
ok("which is not the identifier", to(r) === "/account?error=password_common", to(r));
ok("the other browser is in until then", (await other.get("/account/work?settings=open")).status === 200);
const before = home.jar.get("__Host-lts_session");
r = await home.post("password/change", { password: pw, new_password: pw2, again: pw2 });
ok("the password changes", to(r) === "/account?done=change" && home.jar.get("__Host-lts_session") !== before, to(r));
ok("this browser stays in", (await home.get("/account/work?settings=open")).status === 200);
r = await other.get("/account/work?settings=open");
ok("every other browser is out", [303, 307].includes(r.status) && to(r) === "/login", String(r.status));
const replay = browser(302); replay.jar.set("__Host-lts_session", before);
ok("and so is the old session of this one", [303, 307].includes((await replay.get("/account/work?settings=open")).status));
await home.post("logout", {});
r = await home.post("password/signin", { identifier: id, password: pw });
ok("the old password opens nothing", to(r).endsWith("bad_login"), to(r));
r = await home.post("password/signin", { identifier: id, password: pw2 });
ok("the new one does", to(r) === "/account", to(r));

// --- GitHub afterwards
if ((await (await browser(304).get("/login")).text()).includes("/api/auth/github/start")) {
  for (const [what, typed, want] of [["no password", {}, "login_again"], ["a wrong password", { password: "not the right one" }, "bad_password"]]) {
    r = await home.post("github/start", { mode: "link", ...typed });
    ok(`linking GitHub with ${what} is refused, and nobody is sent to GitHub`, to(r) === `/account?error=${want}` && !home.jar.has("__Host-lts_oauth"), to(r));
  }
  r = await home.post("github/start", { mode: "link", password: pw2 });
  const gh = to(r);
  ok("with the password it starts, through GitHub's own login", r.status === 303 && !gh.startsWith("/") && gh.includes("code_challenge=") && home.jar.has("__Host-lts_oauth"), gh);
  const state = new URL(gh).searchParams.get("state");
  await home.post("logout", {});
  r = await home.get(`/api/auth/github/callback?code=x&state=${state}`);
  ok("a link started by a login that has ended links nothing", to(r) === "/login?error=link_session", to(r));
} else console.log("SKIP GitHub is not configured on this copy");

// --- log out everywhere, and forms that are too big
await home.post("password/signin", { identifier: id, password: pw2 });
const second = browser(305); second.jar.set("__Host-lts_known", home.jar.get("__Host-lts_known"));
await second.post("password/signin", { identifier: id, password: pw2 });
r = await second.post("logout", { all: "1" }, { origin: "https://evil.example" });
ok("another site cannot log anybody out", r.headers.get("location")?.includes("error=forbidden") || r.status === 403, String(r.status));
ok("both browsers are in", (await home.get("/account/work?settings=open")).status === 200 && (await second.get("/account/work?settings=open")).status === 200);
r = await second.post("logout", { all: "1" });
ok("log out everywhere ends every browser's session", to(r) === "/" && [303, 307].includes((await home.get("/account/work?settings=open")).status), to(r));
await home.post("password/signin", { identifier: id, password: pw2 });
for (const [path, want] of [["unlink", "/account?error="], ["../mail/confirm", null], ["../mail/unsubscribe", null]]) {
  r = await home.post(path, { provider: "github", t: "x".repeat(200_000), password: "x".repeat(200_000) });
  ok(`${path}: an oversized form is a plain refusal`, r.status < 500 && (want === null || to(r).startsWith(want)), `${r.status} ${to(r)}`);
}
html = await (await browser(303).get("/login")).text();
ok("the login page shows the form", html.includes('action="/api/auth/password/signin"') && html.includes('autoComplete="current-password"'));

console.log(`${checks} checks, ${failures} failure(s)`);
process.exit(failures ? 1 : 0);
