// Signing out (lib/signout.ts, components/SignOut.tsx, app/api/auth/logout; docs/auth-setup.md "Signing out"). No network, no
// database: the route is run against a stand-in one by tests/signout.e2e.mjs, the database function by tests/mail-sql.mjs.
// Run: node --experimental-strip-types --no-warnings --test tests/signout.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { authorizeUrl, PROVIDERS, startFlow } from "../lib/authcore.ts";
import { HINT_SCRIPT, HINT_SCRIPT_BACK } from "../lib/loginhint.ts";
import { PICKERS, signedOutNote, signedOutPath, signOutOn } from "../lib/signout.ts";
const read = (f) => readFileSync(f, "utf8");

test("off unless ACCOUNT_SIGNOUT is exactly 1", () => {
  const was = process.env.ACCOUNT_SIGNOUT;
  for (const [v, on] of [[undefined, false], ["", false], ["0", false], ["true", false], ["1", true]]) {
    if (v === undefined) delete process.env.ACCOUNT_SIGNOUT; else process.env.ACCOUNT_SIGNOUT = v;
    assert.equal(signOutOn(), on, String(v));
  }
  if (was === undefined) delete process.env.ACCOUNT_SIGNOUT; else process.env.ACCOUNT_SIGNOUT = was;
});

test("the page after: a known code picks a sentence, anything else is the plain login page; nothing leads to another site", () => {
  for (const c of ["1", "all", "ended", "late", "here"]) { assert.ok(signedOutNote(c)); assert.equal(signedOutPath(c), `/login?out=${c}`); }
  for (const c of [undefined, null, "", "2", "constructor", "__proto__", "https://evil.example", ["1"]]) assert.equal(signedOutNote(c), null);
  const route = read("app/api/auth/logout/route.ts");
  assert.deepEqual([...route.matchAll(/\.get\("([^"]+)"\)/g)].map((m) => m[1]), ["origin", "sec-fetch-site", "cookie", "all"]);
  assert.doesNotMatch(route, /export (async function|const) GET/);
  assert.ok(route.indexOf("sameOrigin(") < route.indexOf("endSession(idHash)") && route.indexOf("sameOrigin(") < route.indexOf("endAllSessions(idHash)"));
  assert.match(read("app/login/page.tsx"), /signOutOn\(\) && !cookie \? signedOutNote\(q\.out\) : null/);
});

test("the account picker: asked of GitHub and Google only, and only when wanted", async () => {
  for (const id of Object.keys(PROVIDERS)) {
    const { flow, challenge } = await startFlow("s".repeat(40), id, "login");
    const prompt = (...pick) => new URL(authorizeUrl(PROVIDERS[id], "id", "https://lefttosolve.com/x", flow, challenge, ...pick)).searchParams.get("prompt");
    assert.equal(prompt(), null, id);
    assert.equal(prompt(true), PICKERS.includes(id) ? "select_account" : null, id);
  }
  assert.match(read("app/api/auth/[provider]/start/route.ts"), /pick = mode === "login" && signOutOn\(\) &&/);
});

test("the button is one plain form, at the top of My page only, with the switch; the header has none, and is the same for everyone", () => {
  const b = read("components/SignOut.tsx"), nav = read("components/Nav.tsx");
  assert.match(b, /<form method="post" action="\/api\/auth\/logout"/);
  assert.doesNotMatch(b, /"use client"|cookies\(|headers\(|fetch\(/);
  assert.match(nav, /const out = login && signOutOn\(\);/);
  assert.doesNotMatch(nav, /SignOut|api\/auth\/logout/);
  assert.match(read("app/account/work/page.tsx"), /href="#settings" \{\.\.\.tx\("Settings"\)\} \/>\{out && <SignOut \/>\}/);
  assert.doesNotMatch(nav, /cookies\(|headers\(/);
  // "My page" leads to /login when the database does not answer: signing out must still be possible there
  assert.match(read("app/login/page.tsx"), /\{unread && signOutOn\(\) && <div [^>]*\}><SignOut \/><\/div>\}/);
});

test("a page the browser kept whole: the header is set right again, and a private page is asked for again", () => {
  assert.ok(HINT_SCRIPT_BACK.startsWith(HINT_SCRIPT));
  const run = (cookie, pathname, persisted) => {
    const out = { on: null, reloads: 0 };
    let back;
    const document = { cookie: "lts_in=1", documentElement: { setAttribute() {}, toggleAttribute: (_k, v) => { out.on = v; } } };
    new Function("document", "location", "addEventListener", HINT_SCRIPT_BACK)(document, { pathname, reload: () => out.reloads++ }, (n, f) => { assert.equal(n, "pageshow"); back = f; });
    document.cookie = cookie;
    back({ persisted });
    return [out.on, out.reloads];
  };
  assert.deepEqual(run("", "/account", true), [false, 1]);
  assert.deepEqual(run("", "/account/work", true), [false, 1]);
  assert.deepEqual(run("", "/accounts", true), [false, 0]);
  assert.deepEqual(run("", "/join", true), [false, 0]);
  assert.deepEqual(run("lts_in=1", "/account", true), [true, 0]);
  assert.deepEqual(run("", "/account", false), [null, 0]);
});
