// Accounts made of an identifier and a password (lib/passwordcore.ts, docs/auth-setup.md): the record (scrypt, its own
// salt and parameters), the same work for an unknown identifier, refused passwords and identifiers, the keys of the
// limits on tries, and that everything is off unless AUTH_PASSWORDS is "1". No network, no database
// (supabase/migrations/038_password_login.sql is run against PostgreSQL by tests/test_password_sql.sh).
// Run: node --experimental-strip-types --no-warnings --test tests/password.test.mjs   (Node 22.15+, module.registerHooks)
import { test } from "node:test";
import assert from "node:assert/strict";
import { scryptSync } from "node:crypto";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
registerHooks({ resolve: (s, c, next) => next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts`, import.meta.url).href : s, c) });
const {
  addressOf, cleanEmail, cleanIdentifier, forgotLimits, originOf, providerLimits, hashPassword, identifierRefusal, knownDevice, knownValue, LIMITS, needsRehash,
  PARAMS, passwordRefusal, signinLimits, verifyPassword,
} = await import("../lib/passwordcore.ts");
const { authConfig, authOn, ERRORS, flowSession, sign, startFlow, finishFlow, unsign } = await import("../lib/authcore.ts");
const SECRET = "s".repeat(40);
const GOOD = "violet harbour ninety spoons";

test("passwords are off unless AUTH_PASSWORDS is exactly 1 and there is a SESSION_SECRET", () => {
  for (const v of [undefined, "", "0", "true", "yes"]) assert.equal(authConfig({ SESSION_SECRET: SECRET, AUTH_PASSWORDS: v }).passwords, false);
  assert.equal(authConfig({ AUTH_PASSWORDS: "1" }).passwords, false);
  assert.equal(authConfig({ AUTH_PASSWORDS: "1", SESSION_SECRET: "short" }).passwords, false);
  assert.equal(authOn(authConfig({ SESSION_SECRET: SECRET, AUTH_PASSWORDS: "0" })), false);
  assert.equal(authOn(authConfig({ SESSION_SECRET: SECRET, AUTH_PASSWORDS: "1" })), true);
  assert.match(readFileSync("cloudflare.config.ts", "utf8"), /AUTH_PASSWORDS: bindings\.text\("[01]"\)/);
});

test("a record holds its parameters and a salt of its own, and is what scrypt gives", async () => {
  const a = await hashPassword(GOOD), b = await hashPassword(GOOD);
  assert.notEqual(a, b);
  const m = /^scrypt\$ln=14,r=8,p=5\$([\w-]{22})\$([\w-]{43})$/.exec(a);
  assert.ok(m, a);
  assert.equal(scryptSync(GOOD, Buffer.from(m[1], "base64url"), 32, { N: 16384, r: 8, p: 5 }).toString("base64url"), m[2]);
  assert.equal(await verifyPassword(GOOD, a), true);
  assert.equal(await verifyPassword(GOOD + " ", a), false);
  assert.equal(await verifyPassword("", a), false);
  assert.ok(!a.includes(GOOD));
});

test("the same letters typed composed or not are the same password", async () => {
  assert.equal(await verifyPassword("cafe\u0301 de la gare du nord", await hashPassword("caf\u00e9 de la gare du nord")), true);
});

test("a record under older parameters still opens and asks to be replaced; a broken or oversized one never opens", async () => {
  const old = await hashPassword(GOOD, { ln: 12, r: 8, p: 1 });
  assert.equal(await verifyPassword(GOOD, old), true);
  assert.equal(needsRehash(old), true);
  assert.equal(needsRehash(await hashPassword(GOOD)), false);
  const huge = old.replace("ln=12", "ln=24"), many = old.replace("p=1", "p=99");
  for (const bad of [null, undefined, "", "x", "scrypt$", huge, many, old.slice(0, -10), "plain:" + GOOD]) assert.equal(await verifyPassword(GOOD, bad), false);
});

test("an unknown identifier costs the same time as a wrong password", async () => {
  const rec = await hashPassword(GOOD);
  await verifyPassword("warm up please", rec); await verifyPassword("warm up please", null);
  const a = [], b = [];
  for (let i = 0; i < 9; i++) {
    let t = performance.now(); await verifyPassword("wrong password " + i, rec); a.push(performance.now() - t);
    t = performance.now(); await verifyPassword("wrong password " + i, null); b.push(performance.now() - t);
  }
  const med = (x) => x.sort((p, q) => p - q)[4];
  const r = med(a) / med(b);
  assert.ok(r > 0.6 && r < 1.7, `ratio ${r}`);
  assert.ok(med(b) > 20, "real work is done for an unknown identifier");
});

test("the parameters fit a Worker: 16 MiB a hash, under the 32 MiB node:crypto allows by default", () => {
  assert.deepEqual(PARAMS, { ln: 14, r: 8, p: 5 });
  assert.ok(128 * PARAMS.r * 2 ** PARAMS.ln <= 16 * 1024 * 1024);
});

test("nothing random is made while the module loads (a Worker answers every page that imports it with an error)", () => {
  const src = readFileSync("lib/passwordcore.ts", "utf8").replace(/\/\/.*$|\/\*[\s\S]*?\*\//gm, "");
  for (const line of src.split("\n")) if (/^(export )?const \w+ = (?!\(|async)/.test(line) && !line.includes("=>")) assert.ok(!/randomBytes|hashPassword|scrypt\(/.test(line), line);
});

test("short, long and very common passwords are refused; ordinary phrases are not", () => {
  assert.equal(passwordRefusal("k9#Vq2!xz", null), "password_short");
  assert.equal(passwordRefusal("é".repeat(9), null), "password_short");
  assert.equal(passwordRefusal("ab cd ef ".repeat(20), null), "password_long");
  for (const p of ["1234567890", "qwertyuiop", "Password123", "PASSWORD2026!", "p@ssw0rd2026", "basketball", "Sunshine2026!", "1q2w3e4r5t6y", "aaaaaaaaaaaa",
    "abcabcabcabc", "12121212121212", "24/12/1998 01", "0612345678", "lefttosolve", "LeftToSolve1", "!!!monkey123!!!"]) {
    assert.equal(passwordRefusal(p, null), "password_common", p);
  }
  assert.equal(passwordRefusal("rosa.parks99", "rosa.parks99"), "password_common");
  assert.equal(passwordRefusal("Rosa.Parks99!1", "rosa.parks99"), "password_common");
  for (const p of [GOOD, "correct-pony 7 battery", "tR9!kd02#qLm", "je mange des pommes vertes", "数学は楽しいですね本当に", "9f3a7c1e5b2d8046"]) assert.equal(passwordRefusal(p, "rosa"), null, p);
});

test("identifiers: ASCII only, no @, reserved names and listed GitHub handles refused", () => {
  assert.equal(cleanIdentifier("  Rosa.Parks "), "rosa.parks");
  for (const bad of ["abc", "a".repeat(41), "rosa@example.com", "@octocat", "оctocat" /* Cyrillic о */, "rosa parks", "-rosa", "rosa-", "ro\u200bsa", "rosa\n", "", null, 5, {}]) {
    if (bad === "rosa\n") assert.equal(cleanIdentifier(bad), "rosa"); else assert.equal(cleanIdentifier(bad), null, String(bad));
  }
  assert.equal(identifierRefusal("lefttosolve"), "identifier_reserved");
  assert.equal(identifierRefusal("octocat", ["AbelCz", "OctoCat"]), "identifier_known");
  assert.equal(identifierRefusal("octocat", ["OctoCat"], "Octocat"), null, "its own linked handle");
  assert.equal(identifierRefusal("rosa.parks", ["OctoCat"]), null);
});

test("one IPv6 customer is one address, and an IPv4 address written as IPv6 is the same one", () => {
  assert.equal(addressOf("203.0.113.9"), "203.0.113.9");
  assert.equal(addressOf("::ffff:203.0.113.9"), "203.0.113.9");
  assert.equal(addressOf("2001:db8:1:2:aaaa::1"), addressOf("2001:0DB8:0001:0002:ffff:1:2:3"));
  assert.notEqual(addressOf("2001:db8:1:2::1"), addressOf("2001:db8:1:3::1"));
  assert.equal(addressOf("2001:db8::1"), "2001:db8:0:0");
  assert.equal(addressOf(null), "none");
});

test("where a request comes from: a /48 of IPv6 is counted too, for messages and for sign-ins with a provider", () => {
  const at = (ip) => originOf(SECRET, addressOf(ip)).split("/"), a = at("2001:db8:1:2::1"), b = at("2001:db8:1:3::1"), c = at("2001:db8:2:2::1");
  for (const x of [...a, ...at("203.0.113.9")]) assert.match(x, /^[0-9a-f]{64}$/);
  assert.deepEqual([a.length, at("203.0.113.9").length, at("::ffff:203.0.113.9").length, at(null).length], [2, 1, 1, 1]);
  assert.ok(a[0] !== b[0] && a[1] === b[1] && a[1] !== c[1] && a[0] !== a[1]);
  const keys = (ip) => providerLimits(SECRET, addressOf(ip)), k = keys("2001:db8:1:2::1");
  assert.deepEqual([k.length, keys("203.0.113.9").length], [2, 1]);
  assert.ok(k[0].k !== keys("2001:db8:1:3::1")[0].k && k[1].k === keys("2001:db8:1:3::1")[1].k && k[0].max < k[1].max);
  for (const l of [...k, ...keys("203.0.113.9")]) { assert.match(l.k, /^[a-z]{1,10}:[0-9a-f]{64}$/); assert.ok(l.secs <= 900); }
});

test("tries: strangers fill counts by address and identifier, a browser known here has its own; keys show nothing", () => {
  const a = signinLimits(SECRET, "rosa", "203.0.113.9", null), b = signinLimits(SECRET, "rosa", "203.0.113.10", null);
  const known = signinLimits(SECRET, "rosa", "203.0.113.9", "device-one-16ch");
  assert.equal(a.limits.length, 3);
  assert.equal(a.limits.filter((l) => b.limits.some((m) => m.k === l.k)).length, 1, "only the identifier's count is shared between addresses");
  assert.equal(known.limits.filter((l) => a.limits.some((m) => m.k === l.k)).length, 0, "strangers never reach the known browser's count");
  assert.ok(LIMITS.identifier.max > LIMITS.address.max, "one address alone cannot fill the identifier's count");
  for (const l of [...a.limits, ...known.limits, ...forgotLimits(SECRET, "rosa", "203.0.113.9")]) {
    assert.match(l.k, /^[a-z]{1,10}:[0-9a-f]{64}$/);
    assert.ok(l.secs <= 86400);
  }
  assert.ok([...a.limits, ...known.limits].every((l) => l.secs === 900), "no sign-in wait is longer than 15 minutes");
  assert.notEqual(signinLimits("t".repeat(40), "rosa", "203.0.113.9", null).limits[0].k, a.limits[0].k);
});

test("reset links: one place cannot use up an identifier's, a known browser has its own count, and none is above what the database lets out", () => {
  const all = (ip, device) => forgotLimits(SECRET, "rosa", ip, device), a = all("203.0.113.9"), b = all("203.0.113.10");
  const shared = a.filter((l) => b.some((m) => m.k === l.k));
  assert.equal(shared.length, 2, "an hour's and a day's, for the identifier");
  for (const secs of [3600, 86400]) assert.ok(Math.min(...a.filter((l) => l.secs === secs).map((l) => l.max)) < shared.find((l) => l.secs === secs).max);
  const known = all("203.0.113.9", "device-one-16ch");
  assert.equal(known.filter((l) => a.some((m) => m.k === l.k)).length, 0);
  for (const set of [a, known]) for (const [secs, most] of [[3600, 3], [86400, 5]]) assert.ok(Math.min(...set.filter((l) => l.secs === secs).map((l) => l.max)) <= most);
  assert.match(originOf(SECRET, "203.0.113.9"), /^[0-9a-f]{64}$/);
  const src = readFileSync("app/api/auth/password/[action]/route.ts", "utf8");
  assert.match(src, /pwTake\(forgotLimits[\s\S]*resetsHaveRoom[\s\S]*pwForgot[\s\S]*sent=1/, "a refusal is said, before the part done after the answer");
});

test("the known-browser cookie counts only for its own identifier, signed, and is no session", async () => {
  const v = knownValue(SECRET, "rosa");
  assert.ok(!v.includes("rosa"));
  assert.match(knownDevice(SECRET, "rosa", v), /^[\w-]{16}$/);
  assert.equal(knownDevice(SECRET, "other", v), null);
  assert.equal(knownDevice(SECRET, "rosa", null), null);
  assert.equal(knownDevice(SECRET, "rosa", "x".repeat(49)), null);
  const signed = await sign(SECRET, "known", v);
  assert.equal(await unsign(SECRET, "known", signed), v);
  assert.equal(await unsign(SECRET, "session", signed), null);
});

test("a link finishes only for the login that started it", async () => {
  const s1 = "a".repeat(64), s2 = "b".repeat(64);
  const { flow, cookie } = await startFlow(SECRET, "github", "link", Date.now(), s1);
  const back = await finishFlow(SECRET, cookie.split(";")[0].split("=").slice(1).join("="), flow.s, "github");
  assert.equal(flowSession(back.flow, s1), true);
  assert.equal(flowSession(back.flow, s2), false);
  assert.equal(flowSession(back.flow, null), false);
  assert.equal(flowSession((await startFlow(SECRET, "github", "link")).flow, s1), false);
  assert.equal(flowSession((await startFlow(SECRET, "github", "login")).flow, null), true);
});

test("addresses for mail are checked for form", () => {
  assert.equal(cleanEmail(" ada@example.com "), "ada@example.com");
  for (const bad of ["ada", "ada@", "ada@localhost", "a b@example.com", "ada@example.com\nBcc: x@y.z", "ada@example.com,x@y.z", "<ada@example.com>", null, ""]) assert.equal(cleanEmail(bad), null, String(bad));
});

test("the route answers both failures with one code, never logs or sends back what was typed, and every code has a sentence", () => {
  const src = readFileSync("app/api/auth/password/[action]/route.ts", "utf8"), auth = readFileSync("lib/passwordauth.ts", "utf8");
  for (const s of [src, auth]) for (const m of s.matchAll(/console\.\w+\(([^;]*)\);/g)) assert.ok(!/identifier|password,|token|email|\be\b/.test(m[1].replace(/"[^"]*"/g, "")), m[0]);
  for (const m of src.matchAll(/(?:fail\(|error=)"?([a-z]+(?:_[a-z]+)+)"?/g)) assert.ok(ERRORS[m[1]], m[1]);
  assert.ok(!/unknown_identifier|no_such/.test(src));
  assert.ok(!/@\{?me\.identifier|@\$\{identifier/.test(readFileSync("components/AccountPassword.tsx", "utf8")), "never shown like a handle");
});

test("a profile is never claimed by an identifier: the migration writes no linked login and gives the identifier to its session only", () => {
  const sql = readFileSync("supabase/migrations/038_password_login.sql", "utf8").replace(/--.*$/gm, "");
  assert.ok(!/insert into oma_identities|update oma_identities/.test(sql));
  assert.equal((sql.match(/'identifier', p\.identifier/g) ?? []).length, 1);
  assert.ok(!/create or replace function oma_auth_(session|link|unlink|logout|social|identities)\(/.test(sql), "030 stays as it is");
  assert.ok(!/drop table|truncate|drop column|alter table oma_(accounts|identities)|alter table oma_auth_sessions (?!add column if not exists way text;)/i.test(sql));
});
