// Where /account leads (lib/accounthome.ts, app/account/page.tsx): the work, or the settings with what there is to say. No network, no
// database; over HTTP: tests/signout.e2e.mjs.
// Run: node --experimental-strip-types --no-warnings --test tests/account-home.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { accountDirect, accountHome } from "../lib/accounthome.ts";
import { ERRORS } from "../lib/authcore.ts";
const read = (f) => readFileSync(f, "utf8");

test("the work when there is nothing to say; the settings while the work page is off; never /account itself", () => {
  assert.equal(accountHome({}, true), "/account/work");
  assert.equal(accountHome({}, false), "/account/settings");
  for (const q of [{ utm_source: "x" }, { error: ["a", "b"] }, { error: "" }, { done: "//evil.example" }, { mail: "https://evil.example" }]) assert.equal(accountHome(q, true), "/account/work");
});

test("every message a route sends to /account reaches the settings page unchanged", () => {
  for (const code of Object.keys(ERRORS)) assert.equal(accountHome({ error: code }, true), `/account/settings?error=${code}`);
  assert.equal(accountHome({ linked: "github" }, true), "/account/settings?linked=github");
  assert.equal(accountHome({ mail: "check" }, false), "/account/settings?mail=check");
  for (const said of ["saved", "unavailable"]) assert.equal(accountHome({ language: said }, true), `/account/settings?language=${said}`);
  const settings = read("app/account/settings/page.tsx"), mail = read("components/AccountMail.tsx");
  for (const code of ["signup", "add", "change", "reset", "unlink"]) { assert.equal(accountHome({ done: code }, true), `/account/settings?done=${code}`); assert.match(settings, new RegExp(`^  ${code}: (?:N\\()?"`, "m")); }
  for (const [, code] of /const NOTES[^{]*\{([\s\S]*?)\n\};/.exec(mail)[1].matchAll(/^  (\w+):/gm)) assert.equal(accountHome({ mail: code }, true), `/account/settings?mail=${code}`);
});

test("ACCOUNT_DIRECT 0 gives back the page of before", () => {
  const was = process.env.ACCOUNT_DIRECT;
  for (const [v, on] of [[undefined, true], ["1", true], ["0", false]]) {
    if (v === undefined) delete process.env.ACCOUNT_DIRECT; else process.env.ACCOUNT_DIRECT = v;
    assert.equal(accountDirect(), on);
  }
  if (was === undefined) delete process.env.ACCOUNT_DIRECT; else process.env.ACCOUNT_DIRECT = was;
});

test("no way round: the pages /account leads to never lead back, and /account reads nothing before leading on", () => {
  const home = read("app/account/page.tsx");
  assert.doesNotMatch(home, /cookies\(|accountFromCookie|deskCall/);
  for (const f of ["app/account/settings/page.tsx", "app/account/work/page.tsx", "components/WorkView.tsx"]) {
    assert.doesNotMatch(read(f), /(?:redirect\(|href=)\{?"\/account"/, f);
    for (const [, to] of read(f).matchAll(/redirect\("([^"]+)"\)/g)) assert.equal(to, "/login", f);
  }
  for (const f of [home, read("app/account/settings/page.tsx")]) assert.match(f, /export const dynamic = "force-dynamic"/);
});

test("the work page: figures first, then every chart, then the lists; the section links in the same order", () => {
  const w = read("components/WorkView.tsx"), rise = (xs) => xs.every((x, i) => x > (xs[i - 1] ?? 0));
  const at = ['<div className="kpis">', '<section id="done"', '<section id="waiting"', '<section id="proofs"', '<section id="queue"', '<section id="desk"', '<section id="data"'].map((x) => w.indexOf(x));
  assert.ok(rise(at), String(at));
  assert.ok(rise(["done", "waiting", "proofs", "queue", "desk", "data"].map((x) => w.indexOf(`className="btn" href="#${x}"`))));
  for (const c of ["<ProfileCharts ", "<RankSvg ", "<BoardSvg ", "<EventsSvg ", "<Footprint "]) assert.ok(w.indexOf(c, at[1]) > 0 && w.indexOf(c, at[1]) < at[2], c);
});

test("nobody with points is told they have none; one notice for the late queue list; a new account is welcomed; the header knows at once", () => {
  const w = read("components/WorkView.tsx");
  assert.match(w, /at\.place === 0 \? points > 0 \|\| part \|\| !\(read \|\| onBoard\) \? late \? "by points, still being read" : "place not known just now" : "no place yet: no points"/);
  // read in part: never fewer points than the board gives, no place from part of the board, and no "0" for what was not read
  assert.match(w, /const points = part \? Math\.max\(own \?\? 0, onBoard\?\.points \?\? 0\) : own \?\? onBoard\?\.points \?\? 0;/);
  assert.match(w, /part = read && !\(w\.profile\.ok && w\.profile\.value\.complete\);/);
  assert.match(w, /placeOf\(h, full \? board : null,/);
  assert.match(w, /const known = \(read && !part\) \|\| \(full && !!onBoard\);/);
  assert.match(w, /<ProfileCharts [^>]*\blight \/>/); // (9,000 proofs: 3 MB of marks without it)
  assert.match(w, /\{\(count\(k\) > 0 \|\| !unread\.length\) && ` · \$\{n\(count\(k\)\)\}`\}/);
  assert.match(w, /niceTicks\(Math\.max\(10, worst\), 4\)/); // (always first: the axis still counts whole places)
  assert.equal(w.match(/<Stopped \/>/g).length, 1);
  assert.match(w, /const begin = w\.profile\.ok && w\.profile\.value\.complete && !proofs\.length && !points/);
  assert.match(w, /\{begin \? <div className="panel">\s*<h2>Welcome<\/h2>/);
  assert.match(read("components/SignedIn.tsx"), /on \? <script dangerouslySetInnerHTML=\{\{ __html: 'document\.documentElement\.setAttribute\("data-in",""\)' \}\} \/> : null/);
});

test("nothing of the old page is lost: settings has the logins, the password, the email, the way out; the work page leads there", () => {
  const s = read("app/account/settings/page.tsx"), w = read("components/WorkView.tsx");
  for (const part of ["Linked logins", "/api/auth/unlink", "Link another account", "<AccountPassword", "<AccountMail", "<AccountLang", "<SignOut everywhere />", "your profile"]) assert.ok(s.includes(part), part);
  assert.ok((w.match(/<Head title=/g) ?? []).length === 3 && /href=\{ACCOUNT_SETTINGS\}[^>]*>Settings</.test(w));
  assert.equal(read("app/account/work/page.tsx").match(/<SignedIn on \/><LangArrived session=\{me\.idHash\} \/>/g).length, 4);
  assert.match(w, /proof === "now" \|\| proof === "password" \? \(\s*<form method="post" action="\/api\/auth\/github\/start">\s*<input type="hidden" name="mode" value="link" \/>/);
  // adding an email address: one press from the arrival, straight to its form, only while emails are on
  assert.match(w, /\{mailReady\(\) && <Link className="btn" href=\{`\$\{ACCOUNT_SETTINGS\}#email`\}>Email<\/Link>\}/);
  assert.match(read("components/AccountMail.tsx"), /<h2 id="email"[ >]/);
});
