// Signing out, over HTTP and in a browser, against a local server only: the site with login configured (docs/auth-setup.md,
// "Local development"), AUTH_PASSWORDS "1" and ACCOUNT_SIGNOUT "1", and a stand-in database that answers POST /ctl
// ({session, acc, ids} adds a session, {expire}, {down}) with how many sessions are open. No real account, no provider is called.
// Run: BASE=http://localhost:4106 MOCK=http://127.0.0.1:4196 SESSION_SECRET=... node --experimental-strip-types tests/signout.e2e.mjs
import { newSession, SESSION_COOKIE } from "../lib/authcore.ts";
const BASE = process.env.BASE, MOCK = process.env.MOCK, SECRET = process.env.SESSION_SECRET;
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : ` ${extra}`}`); failures += !cond; };
const ctl = async (b = {}) => (await fetch(`${MOCK}/ctl`, { method: "POST", body: JSON.stringify(b) })).json();
const get = (p, cookie, headers = {}) => fetch(BASE + p, { redirect: "manual", headers: { ...(cookie && { Cookie: cookie }), ...headers } });
const post = (p, cookie, body = "", headers = { Origin: BASE }) => fetch(BASE + p, { method: "POST", redirect: "manual", body, headers: { "Content-Type": "application/x-www-form-urlencoded", ...(cookie && { Cookie: cookie }), ...headers } });
const to = (r) => (r.headers.get("location") ?? "").replace(BASE, "");
const GH = [{ provider: "github", handle: "sample-data", name: "Sample data" }];
const open = async (acc, ids = GH) => { const s = await newSession(SECRET); await ctl({ session: s.idHash, acc, ids }); return `${SESSION_COOKIE}=${s.cookie.split(";")[0].split("=").slice(1).join("=")}; lts_in=1`; };
const gone = (r) => { const c = r.headers.getSetCookie(); return c.some((x) => x === `${SESSION_COOKIE}=; Path=/; Max-Age=0; HttpOnly; Secure; SameSite=Lax`) && c.some((x) => x === "lts_in=; Path=/; Max-Age=0; Secure; SameSite=Lax"); };
const count = async () => (await ctl()).sessions;

const start = await count();
let a = await open("acc-a");
ok("a test session opens /account/work", (await get("/account/work", a)).status === 200);

// other sites
for (const [name, headers] of [["another site", { Origin: "https://evil.example" }], ["a page without an address", { Origin: "null" }], ["no Origin, cross-site", { "Sec-Fetch-Site": "cross-site" }], ["no Origin at all", {}], ["www", { Origin: "https://www.lefttosolve.com" }]]) {
  const r = await post("/api/auth/logout", a, "", headers);
  ok(`refused from ${name}: nothing ended, no cookie touched`, (r.status === 403 || to(r) === "/account?error=forbidden") && !r.headers.getSetCookie().length && (await count()) === start + 1, `${r.status} ${to(r)}`);
}
const byLink = await get("/api/auth/logout", a);
ok("a link (GET) signs nobody out", byLink.status >= 400 && !byLink.headers.getSetCookie().length && (await count()) === start + 1, String(byLink.status));

// one browser
const b = await open("acc-a");
let r = await post("/api/auth/logout", a, "next=https://evil.example&redirect=//evil.example&out=late");
ok("signs out: 303 to the page that says so, whatever the form asks", r.status === 303 && to(r) === "/login?out=1", `${r.status} ${to(r)}`);
ok("both cookies are removed, with the flags they were set with", gone(r), r.headers.getSetCookie().join(" | "));
ok("the answer is never stored", r.headers.get("cache-control") === "no-store");
ok("the session is ended in the database, and only that one", (await count()) === start + 1);
ok("the old cookie, kept or stolen, opens nothing", to(await get("/account/work", a)) === "/login" && (await get("/account/export", a)).status === 401);
ok("the other browser stays logged in", (await get("/account/work", b)).status === 200);

// already ended, expired, forged, absent
for (const [name, cookie] of [["already ended", a], ["forged", `${SESSION_COOKIE}=abc.def`], ["absent", ""]]) {
  r = await post("/api/auth/logout", cookie);
  ok(`a session ${name} signs out all the same`, r.status === 303 && to(r) === "/login?out=1" && gone(r), to(r));
}
const c = await open("acc-c");
await ctl({ expire: true });
r = await post("/api/auth/logout", c);
ok("an expired session signs out all the same", to(r) === "/login?out=1" && gone(r), to(r));
r = await post("/api/auth/logout", c, "all=1");
ok("everywhere, from an ended session: this browser is out and told that the others were not", to(r) === "/login?out=ended" && gone(r), to(r));

// everywhere
const [d1, d2, other] = [await open("acc-d"), await open("acc-d"), await open("acc-e")];
r = await post("/api/auth/logout", d1, "all=1");
ok("everywhere ends every session of the account", to(r) === "/login?out=all" && gone(r) && to(await get("/account/work", d2)) === "/login", to(r));
ok("... and nobody else's", (await get("/account/work", other)).status === 200);

// /account leads on (lib/accounthome.ts)
for (const [q, want] of [["", "/account/work"], ["?utm_source=x", "/account/work"], ["?error=bad_password", "/account/work?error=bad_password"], ["?linked=github", "/account/work?linked=github"], ["?mail=check", "/account/work?mail=check"], ["?error=//evil.example", "/account/work"]])
  ok(`/account${q} leads to ${want}`, to(await get(`/account${q}`, other)) === want, to(await get(`/account${q}`, other)));
for (const [q, want] of [["", "/account/work?settings=open"], ["?mail=off", "/account/work?mail=off"]])
  ok(`/account/settings${q} leads to ${want}`, to(await get(`/account/settings${q}`, other)) === want);
{
  const h = await (await get("/account/work?error=bad_password", other)).text(), i = (x) => h.indexOf(x);
  for (const q of ["done=constructor", "error=constructor", "linked=constructor", "mail=constructor"]) ok(`?${q} (a word every object has) is no message, and no error page`, (await get(`/account/work?${q}`, other)).status === 200);
  ok("after a change: the message at the top, the settings open, in the page itself", i('role="alert"') > 0 && i('role="alert"') < i('id="settings"') && /<details[^>]*account-settings[^>]* open/.test(h) && i('id="settings"') < i("</main>"));
}
ok("whoever is not logged in ends at /login", to(await get("/account/work")) === "/login" && to(await get("/account/work?error=forbidden")) === "/login");
{
  const none = await open("acc-none", [{ provider: "google", handle: null, name: "Sample data" }]);
  const h = await (await get("/account/work", none)).text();
  ok("without GitHub: the page says how to link it, with its button", h.includes("Link your GitHub account to see your points") && /action="\/api\/auth\/github\/start"/.test(h) && h.includes('name="mode" value="link"') && h.includes('id="settings"'));
}

// what may be kept by a browser or a shared cache
for (const p of ["/account", "/account/settings", "/account/work", "/account/export", "/login", "/login?out=1"]) for (const cookie of [other, ""]) {
  const x = await get(p, cookie), cc = x.headers.get("cache-control") ?? "";
  ok(`${p} ${cookie ? "signed in" : "signed out"} (${x.status}): no-store`, /no-store/.test(cc) && !/public|s-maxage/.test(cc) && !x.headers.has("x-page-cache"), cc);
}
{
  const x = await get("/account/work?_rsc", other, { rsc: "1", accept: "text/x-component" }), cc = x.headers.get("cache-control") ?? "";
  ok("/account/work asked by the client router: no-store", /no-store/.test(cc) && !/public|s-maxage/.test(cc) && !x.headers.has("x-page-cache"), cc);
}

// the page after
const page = async (p, cookie) => (await (await get(p, cookie)).text()).split(/<\/?script\b/i).filter((_, i) => i % 2 === 0).join("").split("<!-- -->").join("");
let html = await page("/login?out=1");
ok("the page says it", html.includes("<h1>You are signed out</h1>") && html.includes("The login on this browser is ended."));
ok("it asks GitHub and Google which account to use", (html.match(/name="pick" value="1"/g) ?? []).length === 2);
ok("a signed-in visitor of that address is not told so", !(await page("/login?out=1", other)).includes("You are signed out"));
for (const v of ["https://evil.example", "constructor", "%3Cscript%3E", "2"]) ok(`?out=${v} is the plain login page`, (await page(`/login?out=${v}`)).includes("<h1>Log in to Left to Solve</h1>"));

// choosing another account
for (const id of ["github", "google"]) {
  const u = new URL((await post(`/api/auth/${id}/start`, "", "mode=login&pick=1")).headers.get("location"));
  const v = new URL((await post(`/api/auth/${id}/start`, "", "mode=login")).headers.get("location"));
  ok(`${id}: the account picker is asked for after signing out, and only then`, u.searchParams.get("prompt") === "select_account" && !v.searchParams.has("prompt") && u.searchParams.get("state").length === 43);
}

// public pages: the same bytes whoever asks
const nav = (h) => /<nav class="nav">[\s\S]*?<\/nav>/.exec(h)?.[0];
const [anon, mine] = [await page("/join"), await page("/join", other)];
ok("the header of a public page is the same with and without a login, and holds no sign-out button", nav(anon) && nav(anon) === nav(mine) && !nav(anon).includes("/api/auth/logout"));
ok("... which is on My page", (await page("/account/work", other)).includes('action="/api/auth/logout"'));
ok("... and names nobody", !mine.includes("sample-data"));

// the database does not answer (last: the desk's breaker then pauses it for this server)
await ctl({ down: true });
r = await post("/api/auth/logout", other, "all=1");
ok("no database, everywhere: this browser is out, and told that the others may still be open", to(r) === "/login?out=here" && gone(r), to(r));
ok("... on the page it leads to", (await page("/login?out=here")).includes("may still be open"));
r = await post("/api/auth/logout", other);
ok("no database: the browser is out and told that our side ends later", to(r) === "/login?out=late" && gone(r), to(r));
await ctl({ down: false });

if (failures) { console.log(`${failures} failure(s)`); process.exit(1); }
console.log("signing out: all checks passed");
