// /privacy and /terms say what the code does (app/privacy, app/terms, lib/legal.ts): when one of these fails, correct the
// page, not the test. Run: node --experimental-strip-types --no-warnings --test tests/legal.test.mjs   (Node 22.15+, module.registerHooks)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
registerHooks({ resolve: (s, c, next) => next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c) });
const { FLOW_TTL_S, identityFromProfile, PROVIDERS, publicSocial, SESSION_TTL_S } = await import("../lib/authcore.ts");
const { KNOWN_TTL_S } = await import("../lib/passwordcore.ts");
const { MIN_GROUP } = await import("../lib/rankcore.ts");
const { CONSENT_V1 } = await import("../lib/submitcore.ts");
const { LEGAL } = await import("../lib/legal.ts");

const source = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
/** The words of a page as read: no tags, no comments, one space. */
const words = (p) => source(p).slice(source(p).indexOf("return (")).replace(/\{" "\}/g, " ").split("<").map((s, i) => (i ? s.slice(s.indexOf(">") + 1) : s)).join("").replace(/&apos;/g, "'").replace(/&quot;/g, '"').replace(/\s+/g, " ");
const privacy = words("app/privacy/page.tsx"), terms = words("app/terms/page.tsx");
const config = source("cloudflare.config.ts"), sql = (n) => source(`supabase/migrations/${n}`);

test("the length of a login and its cookies", () => {
  assert.ok(privacy.includes(`keeps you logged in for ${SESSION_TTL_S / 86400} days`));
  assert.ok(privacy.includes(`A login: ${SESSION_TTL_S / 86400} days, or until you log out`));
  assert.ok(privacy.includes(`for the ${FLOW_TTL_S / 60} minutes the login may take`));
  assert.ok(privacy.includes(`remember your browser for ${KNOWN_TTL_S / 86400} days`));
});

test("Google and GitHub: the basic profile only, never an email address, a Google name shown to nobody else", () => {
  assert.equal(PROVIDERS.google.scope, "openid profile");
  assert.equal(PROVIDERS.github.scope, "");
  const id = identityFromProfile("google", { sub: "123", name: "Ada L", picture: "https://lh3.googleusercontent.com/a/x", email: "a@example.org", locale: "fr" });
  assert.deepEqual(Object.keys(id).sort(), ["avatar", "handle", "name", "provider", "subject"]);
  assert.equal(id.handle, null);
  assert.ok(!JSON.stringify(id).includes("a@"));
  const shown = JSON.stringify(publicSocial([{ provider: "github", handle: "ada", name: "Ada" }, { provider: "google", handle: null, name: "Secret Name" }]));
  assert.ok(!shown.includes("Secret Name"));
  const table = /create table if not exists oma_identities \(([\s\S]*?)\n\);/.exec(sql("030_social_login.sql"))[1];
  assert.deepEqual([...table.matchAll(/^ {2}([a-z_]+) (?:text|uuid|timestamptz)/gm)].map((m) => m[1]),
    ["provider", "subject", "account_id", "handle", "name", "avatar_url", "linked_at", "updated_at"], "a new column: say so on /privacy");
  assert.match(privacy, /Google API Services User Data Policy, including the Limited Use requirements/);
});

test("what is not switched on is said so, and is off", () => {
  assert.match(privacy, /Built, but not switched on yet/);
  assert.ok(config.includes('AUTH_PASSWORDS: bindings.text("0")'), 'AUTH_PASSWORDS is on: move it out of "not switched on yet" on /privacy');
  const [now, later] = privacy.split("Built, but not switched on yet"), work = config.includes('ACCOUNT_WORK: bindings.text("1")');
  const follow = config.includes('ACCOUNT_FOLLOW: bindings.text("1")');
  assert.equal(/What you follow:/.test(now), follow, "what a person follows is described as live only while it is");
  assert.equal(/Following a problem or a person:/.test(later), !follow, "and as not switched on only while it is not");
  assert.equal(/work page, if you link GitHub: only you see it/.test(now), work, "the page of one's own work is described as live only while it is");
  assert.ok(!/own work/.test(later) || !work);
  assert.equal(/Your email address, only if you add one on your account page/.test(now) && !/Emails:/.test(later), config.includes('MAIL_ENABLED: bindings.text("1")'), "the emails are described as live only while they are");
  assert.match(sql("041_account_mail.sql"), /when unsub is null then interval '30 days' else interval '180 days'/);
  assert.match(now, /kept 30 days, or 180 for those with an unsubscribe link/);
});

test("logs, countries, proposals and supporters", () => {
  assert.match(config, /headSamplingRate: 0\.01\b/);
  assert.match(privacy, /about 1 request in 100/);
  assert.ok(privacy.includes(`totals of at least ${MIN_GROUP} people`));
  assert.match(source("lib/proposals.ts"), /email TEXT.*ip_hash TEXT NOT NULL/);
  assert.match(source("lib/supporters.ts"), /export type Supporter = \{ handle: string; since: string; via: [^;]+; monthly\?: boolean \};/);
});

test("no way to delete an account by oneself: the page says so until there is one", () => {
  assert.match(privacy, /There is no "delete my account" button yet/);
  assert.ok(!/when 'auth_delete/.test(sql("030_social_login.sql") + sql("038_password_login.sql")));
});

test("the licences of the terms are those people agree to when they send something", () => {
  assert.match(CONSENT_V1, /Apache License 2\.0/);
  assert.match(source("CONTRIBUTING.md"), /Apache License 2\.0/);
  assert.match(terms, /you publish them under the Apache License 2\.0/);
  assert.match(source("components/SubmitForm.tsx"), /published under CC BY-SA 4\.0 if it is accepted/);
  assert.match(terms, /if it is accepted, it is published under CC BY-SA 4\.0/);
});

test("what only the owner can say is a real value or nothing", () => {
  assert.match(LEGAL.updated, /^\d{1,2} [A-Z][a-z]+ 20\d\d$/);
  if (LEGAL.email !== null) assert.match(LEGAL.email, /^[^\s@]+@[^\s@]+\.[a-z]{2,}$/);
  if (LEGAL.minAge !== null) assert.ok(Number.isInteger(LEGAL.minAge) && LEGAL.minAge >= 13);
  for (const v of [LEGAL.operator, LEGAL.law]) assert.ok(v === null || /\.$/.test(v), "a whole sentence");
  assert.ok(!/TODO|TBD|\[[A-Z]|lorem/i.test(privacy + terms));
});

test("both pages are in the sitemap and link to each other", () => {
  assert.match(source("lib/sitemaps.ts"), /\["privacy", "terms"\]/);
  assert.match(source("app/privacy/page.tsx"), /href="\/terms"/);
  assert.match(source("app/terms/page.tsx"), /href="\/privacy"/);
});
