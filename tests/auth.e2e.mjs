// Login stays hidden without its settings (docs/auth-setup.md): against a server started with no SESSION_SECRET and no
// OAUTH_* client (CI's preview), the header has no Log in link, /login and /account are 404, every /api/auth route is a
// 404 and sets no cookie, and a profile page renders as before. No browser needed.
// Run: BASE=http://localhost:3123 node tests/auth.e2e.mjs
const BASE = process.env.BASE ?? "http://localhost:3123";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const get = (p, init = {}) => fetch(BASE + p, { redirect: "manual", ...init });

for (const p of ["/", "/contributors", "/join"]) {
  const html = await (await get(p)).text();
  ok(`${p}: no Log in link`, !html.includes('href="/login"') && !/>Log in</.test(html));
}
for (const p of ["/login", "/account", "/account/settings", "/login/forgot", "/login/reset"]) ok(`${p} is a 404`, (await get(p)).status === 404);
for (const id of ["github", "google", "x", "linkedin"]) {
  const s = await get(`/api/auth/${id}/start`, { method: "POST", headers: { Origin: BASE, "Content-Type": "application/x-www-form-urlencoded" }, body: "mode=login" });
  ok(`POST /api/auth/${id}/start is a 404 without a cookie`, s.status === 404 && !s.headers.get("set-cookie"), `status ${s.status}`);
  const c = await get(`/api/auth/${id}/callback?code=x&state=y`);
  ok(`/api/auth/${id}/callback is a 404`, c.status === 404 && !c.headers.get("set-cookie"), `status ${c.status}`);
}
for (const p of ["/api/auth/logout", "/api/auth/unlink", ...["signin", "signup", "add", "change", "forgot", "reset"].map((a) => `/api/auth/password/${a}`)]) {
  ok(`POST ${p} is a 404`, (await get(p, { method: "POST", headers: { Origin: BASE } })).status === 404);
}
// and so are the emails of accounts (docs/account-mail.md)
ok("/account/email is a 404", (await get("/account/email")).status === 404);
for (const p of ["/api/account/mail", "/api/mail/confirm", "/api/mail/unsubscribe", `/api/mail/unsubscribe?t=${"A".repeat(43)}`]) {
  ok(`POST ${p.slice(0, 26)} is a 404`, (await get(p, { method: "POST", headers: { Origin: BASE, "Content-Type": "application/x-www-form-urlencoded" }, body: "do=save&t=x" })).status === 404);
}
const prof = await get("/a/octocat");
const html = await prof.text();
ok("a profile renders (200) without X or LinkedIn links", prof.status === 200 && !html.includes('rel="me noreferrer"') && !html.includes("LinkedIn:"), `status ${prof.status}`);

if (failures) { console.log(`${failures} failure(s)`); process.exit(1); }
console.log("login hidden without settings: all checks passed");
