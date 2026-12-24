// lib/mailcore.ts with a fake sender against a scratch PostgreSQL database holding the migrations up to 029, then 030, 038, 041 and 046. Run by
// tests/test_mail_sql.sh (MAIL_TEST_DB). Nothing is sent. Time passes by moving the rows' dates back.
import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { test } from "node:test";
import { promisify } from "node:util";
import { mailConfig, mailer, mailboxOf, mergeCredited, newToken, resetLink, sha256Hex } from "../lib/mailcore.ts";

const run = promisify(execFile), DB = process.env.MAIL_TEST_DB, KEY = "k".repeat(40);
const lit = (v) => `'${String(v).replace(/'/g, "''")}'`;
const sql = (s) => execFileSync("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", s], { encoding: "utf8" }).trim();
const api = async (fn, args) => JSON.parse((await run("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", `select coalesce(oma_api('${KEY}', ${lit(fn)}, ${lit(JSON.stringify(args))}::json), 'null'::json)`])).stdout);
sql(`insert into oma_private.config (key, value) values ('api_secret', '${KEY}') on conflict (key) do update set value = excluded.value`);

let people = 0;
const link = (mode, session, next, provider, subject, handle) => api("auth_link", { mode, session, new_session: next, ttl: 604800, provider, subject, handle, name: null, avatar: null });
const ask = (session, provider, hash = null) => api("auth_link_ask", { session, provider, hash });
const add = (session, next, provider, subject, handle, day_max = 500) => api("auth_link_add", { session, new_session: next, ttl: 604800, provider, subject, handle, name: null, avatar: null, day_max });
const HASH = (c) => `scrypt$ln=14,r=8,p=5$${c.repeat(22)}$${c.repeat(43)}`;
const out = (session, provider, hash = null, day_max = 500, passwords = true) => api("auth_link_remove", { session, hash, provider, passwords, day_max, from: null });
/** The same call, its transaction kept open for a moment before it ends. */
const held = (fn, args) => run("psql", ["-XqAt", "-v", "ON_ERROR_STOP=1", "-d", DB, "-c", `begin; select oma_api('${KEY}', ${lit(fn)}, ${lit(JSON.stringify(args))}::json); select pg_sleep(0.8); commit`]);
let sessions = 0, places = 0;
/** The same person asking from a place of their own. */
const elsewhere = async (p) => ({ ...p.who, from: await sha256Hex(`place ${++places}`) });
const newSession = () => sha256Hex(`session ${++sessions}`);
/** Somebody who has just signed in through 030 with GitHub, or with Google when handle is null. */
async function person(handle = `user${++people}`) {
  const session = await newSession(), subject = handle ? `s${handle}` : `g${++people}`;
  const { account: id } = await link("login", null, session, handle ? "github" : "google", subject, handle);
  return { id, handle, subject, session, who: { session }, email: `${handle ?? `g${people}`}@example.org` };
}
/** Somebody with an identifier and a password (038). */
async function withPassword(name = `pw.user${++people}`) {
  const session = await newSession();
  const { account: id } = await api("auth_pw_create", { add_to: null, identifier: name, hash: HASH("a"), session: null, new_session: session, ttl: 604800 });
  return { id, name, session, who: { session, hash: HASH("a") }, email: `${name}@example.org` };
}
/** An account made eight days ago. */
const grown = (p) => sql(`update oma_accounts set created_at = created_at - interval '8 days' where id = '${p.id}'; update oma_identities set linked_at = linked_at - interval '8 days' where account_id = '${p.id}'`);
const reset = () => sql("truncate oma_mails, oma_mail_items, oma_mail_addresses");
const later = (time) => sql(`update oma_mails set created_at = created_at - interval '${time}'; update oma_mail_addresses set next_at = next_at - interval '${time}', leased_until = leased_until - interval '${time}', pending_until = pending_until - interval '${time}'`);
const LINK = resetLink("https://lefttosolve.com", newToken());

/** `queue`: handle -> its credited proofs. `fail`: an error code the sender answers with. */
function site({ queue = {}, max = 500 } = {}) {
  const box = [], s = { box, queue, fail: null };
  s.m = mailer({
    cfg: mailConfig({ MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_FROM: "notifications@mail.example.org", MAIL_DAILY_MAX: String(max) }), db: api,
    credited: async (h, since) => ({ items: (queue[h] ?? []).filter((i) => Date.parse(i.at) >= Date.parse(since)), more: false }),
    send: async (m) => { if (s.fail) throw Object.assign(new Error("x"), { code: s.fail }); box.push(m); return {}; },
  });
  return s;
}
/** What the owner is shown of the address (the rest of mail_state has a test of its own). */
const state = async (p) => { const { email, pending, accepted } = await api("mail_state", { session: p.session }); return { email, pending, accepted }; };
const token = (m, what) => new RegExp(`[?&#]${what}=([A-Za-z0-9_-]{43})`).exec(m.text)[1];
const confirm = async (t) => (await api("mail_confirm", { token: await sha256Hex(t) })).ok;
async function confirmed(s, p, accepted = true) {
  assert.deepEqual(await s.m.saveEmail(p.who, p.email), { ok: true });
  assert.equal(await confirm(token(s.box.pop(), "confirm")), true);
  if (accepted) assert.deepEqual(await api("mail_accepted", { account: p.id, on: true }), { ok: true });
}
const proofs = (from, n, at = new Date(Date.now() + 1000)) => Array.from({ length: n }, (_, i) => ({ seq: from + i, path: `proofs/P${from + i}.lean`, on_main: true, at: at.toISOString() }));

test("a confirmation link works once, before its end, and a newer one replaces it; only then is there an address", async () => {
  reset();
  const s = site(), p = await person();
  await s.m.saveEmail(p.who, p.email);
  assert.deepEqual(await state(p), { email: null, pending: p.email, accepted: false });
  assert.equal(await s.m.sendPasswordReset(p.id, LINK), false, "never to an unconfirmed address");
  await s.m.saveEmail(p.who, p.email);
  const [old, fresh] = s.box.map((m) => token(m, "confirm"));
  assert.equal(await confirm(old), false, "replaced");
  assert.equal(await confirm(fresh), true);
  assert.equal(await confirm(fresh), false, "used");
  assert.deepEqual(await state(p), { email: p.email, pending: null, accepted: false }, "the accepted emails stay off");
  assert.equal(await s.m.sendPasswordReset(p.id, LINK), true);
  // a change of address: the old one stays in use until the new one is confirmed; an expired link does nothing
  await s.m.saveEmail(p.who, "new@example.org");
  assert.equal((await state(p)).email, p.email);
  later("25 hours");
  assert.equal(await confirm(token(s.box.pop(), "confirm")), false, "expired");
  assert.deepEqual(await state(p), { email: p.email, pending: null, accepted: false });
  const n = s.box.length;
  assert.deepEqual(await s.m.saveEmail(p.who, p.email), { ok: true });
  assert.equal(s.box.length, n, "already confirmed: no message");
});

test("the database holds no token and no message, and the log of messages no address", async () => {
  reset();
  const s = site(), p = await person();
  await s.m.saveEmail(p.who, p.email);
  const t = token(s.box[0], "confirm"), dump = sql("select json_agg(a) from oma_mail_addresses a") + sql("select json_agg(m) from oma_mails m");
  assert.ok(!dump.includes(t));
  assert.ok(dump.includes(await sha256Hex(t)));
  assert.ok(!sql("select json_agg(m) from oma_mails m").includes("@"));
});

test("limits: per account, per mailbox whatever the account and the spelling, and in all", async () => {
  reset();
  const s = site(), p = await person();
  for (let i = 0; i < 3; i++) assert.deepEqual(await s.m.saveEmail(p.who, `a${i}@example.org`), { ok: true });
  assert.deepEqual(await s.m.saveEmail(p.who, "a3@example.org"), { error: "rate_limited" }, "3 an hour");
  assert.equal((await state(p)).pending, "a2@example.org", "a refusal changes nothing");
  later("61 minutes");
  for (let i = 0; i < 3; i++) assert.deepEqual(await s.m.saveEmail(p.who, `b${i}@example.org`), { ok: true });
  later("61 minutes");
  assert.deepEqual(await s.m.saveEmail(p.who, "b4@example.org"), { error: "rate_limited" }, "6 a day");
  reset();
  // one mailbox, five accounts, five spellings
  for (const e of ["v@gmail.com", "V+1@gmail.com", "v+a@gmail.com", "v+b@googlemail.com", "V@gmail.com"]) assert.deepEqual(await s.m.saveEmail(await elsewhere(await person()), e), { ok: true });
  assert.deepEqual(await s.m.saveEmail(await elsewhere(await person()), "v+z@gmail.com"), { error: "rate_limited" }, "5 a day");
  // the mailbox's owner can still reset a password: other people's confirmations do not count
  const owner = await person();
  sql(`insert into oma_mail_addresses (account_id, email, mailbox) values ('${owner.id}', 'v@gmail.com', '${await sha256Hex(mailboxOf("v@gmail.com"))}')`);
  for (let i = 0; i < 3; i++) assert.equal(await s.m.sendPasswordReset(owner.id, LINK), true);
  assert.equal(await s.m.sendPasswordReset(owner.id, LINK), false, "3 an hour");
  // in all, of 20, each kind has its own: 6 notices, 5 confirmations, 5 resets, 4 accepted
  reset();
  const small = site({ max: 20 }), q = await person(), q2 = await withPassword();
  const other = async () => { const o = await person(); grown(o); return o.who; };
  grown(q); grown(q2);
  await confirmed(small, q, false);
  for (let i = 0; i < 4; i++) assert.deepEqual(await small.m.saveEmail(await other(), `c${i}@example.org`), { ok: true });
  assert.deepEqual(await small.m.saveEmail(await other(), "c9@example.org"), { error: "rate_limited" });
  sql(`insert into oma_mail_addresses (account_id, email, mailbox) values ('${q2.id}', 'q2@example.org', '${await sha256Hex("q2@example.org")}')`);
  for (let i = 0; i < 3; i++) assert.equal(await small.m.sendPasswordReset(q.id, LINK), true);
  assert.equal(await small.m.sendPasswordReset(q2.id, LINK), true);
  assert.equal(await small.m.sendPasswordReset(q2.id, LINK), false, "three quarters of 5, from a browser that is not known");
  assert.equal((await api("mail_room", { day_max: 20, key: null })).ok, true);
  assert.equal(await small.m.sendPasswordReset(q2.id, LINK, { known: true }), true);
  assert.equal((await api("mail_room", { day_max: 20, key: null })).ok, false);
  assert.equal(await small.m.sendPasswordReset(q2.id, LINK, { known: true }), false);
  assert.deepEqual(await small.m.removeEmail(q2.who), { ok: true }, "and a notice still leaves");
});

test("many requests at once cannot pass a limit together", async () => {
  reset();
  const s = site(), p = await person();
  const r = await Promise.all(Array.from({ length: 8 }, (_, i) => s.m.saveEmail(p.who, `d${i}@example.org`)));
  assert.equal(r.filter((x) => "ok" in x).length, 3);
  assert.equal(s.box.length, 3);
});

test("accepted: off until asked for; needs a confirmed address and GitHub; nothing older than the choice", async () => {
  reset();
  const s = site(), p = await person(), g = await person(null);
  assert.deepEqual(await api("mail_accepted", { account: p.id, on: true }), { error: "no_address" });
  await s.m.saveEmail(p.who, p.email);
  assert.deepEqual(await api("mail_accepted", { account: p.id, on: true }), { error: "no_address" }, "not confirmed yet");
  await confirmed(s, g, false);
  assert.deepEqual(await api("mail_accepted", { account: g.id, on: true }), { error: "needs_github" });
  assert.equal(await confirm(token(s.box.pop(), "confirm")), true);
  s.queue[p.handle] = [...proofs(100, 2, new Date(Date.now() - 86400_000))];
  assert.equal((await s.m.runAccepted()).accounts, 0, "confirmed, not asked for");
  await api("mail_accepted", { account: p.id, on: true });
  assert.deepEqual(await s.m.runAccepted(), { accounts: 1, sent: 0, proofs: 0, waiting: 0, failed: 0 });
});

test("once per proof: the same run twice, two runs at once, and a later run", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(200, 1);
  const two = await Promise.all([s.m.runAccepted(), s.m.runAccepted(), s.m.runAccepted()]);
  assert.equal(two.reduce((n, r) => n + r.sent, 0), 1);
  assert.equal(s.box.length, 1);
  assert.equal(s.box[0].subject, "Your proof is accepted: P200");
  for (const h of ["7 hours", "7 hours"]) { later(h); await s.m.runAccepted(); }
  assert.equal(s.box.length, 1, "seen again in the queue, never told again");
});

test("hundreds a day: the first at once, then one message every 6 hours with all the others", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(1000, 1);
  await s.m.runAccepted();
  for (let i = 1; i <= 36; i++) {   // six hours, a run every ten minutes, seven more proofs each time
    s.queue[p.handle] = proofs(1000, 1 + 7 * i);
    later("10 minutes");
    await s.m.runAccepted();
  }
  assert.equal(s.box.length, 2);
  assert.equal(s.box[1].subject, "252 of your proofs are accepted");
  assert.equal((s.box[1].text.match(/^- P\d+$/gm) ?? []).length, 20);
  assert.match(s.box[1].text, /and 232 more/);
});

test("refused at the door: the proofs wait and go in a later message; an unknown outcome is never repeated", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(3000, 2);
  s.fail = "E_DAILY_LIMIT_EXCEEDED";
  assert.equal((await s.m.runAccepted()).failed, 1);
  s.fail = null;
  assert.equal((await s.m.runAccepted()).accounts, 0, "not before half an hour");
  later("31 minutes");
  assert.equal((await s.m.runAccepted()).proofs, 2);
  s.queue[p.handle] = proofs(3000, 3);
  later("7 hours");
  s.fail = "E_INTERNAL_SERVER_ERROR";
  assert.equal((await s.m.runAccepted()).failed, 1);
  s.fail = null;
  later("7 hours");
  assert.equal((await s.m.runAccepted()).sent, 0);
});

test("a run that stops half way: its loan ends, nothing is lost and nothing is told twice", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(4000, 1);
  assert.equal((await api("mail_due", { limit: 5 })).length, 1);   // (lent, then the run dies)
  assert.equal((await s.m.runAccepted()).accounts, 0);
  later("31 minutes");
  assert.equal((await s.m.runAccepted()).sent, 1);
  const late = await api("mail_take", { account: p.id, items: s.queue[p.handle], cursor: new Date().toISOString(), unsub: await sha256Hex("late"), day_max: 500 });
  assert.deepEqual(late, {}, "without a loan nothing is taken");
});

test("one click stops them: the link needs no login, works again harmlessly, and resets still work", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(5000, 1);
  await s.m.runAccepted();
  const stop = async (t) => (await api("mail_unsubscribe", { token: await sha256Hex(t) })).ok, t = token(s.box[0], "stop");
  assert.equal(await stop("x".repeat(43)), false);
  assert.equal(await stop(t), true);
  assert.equal(await stop(t), true);
  assert.equal((await state(p)).accepted, false);
  s.queue[p.handle] = proofs(5000, 5);
  later("7 hours");
  assert.equal((await s.m.runAccepted()).accounts, 0);
  assert.equal(await s.m.sendPasswordReset(p.id, LINK), true);
});

test("a suppressed address is not written to again by the job; removing the address stops everything", async () => {
  reset();
  const s = site(), p = await person(), q = await person();
  await confirmed(s, p); await confirmed(s, q);
  s.queue[p.handle] = proofs(6000, 1);
  s.fail = "E_RECIPIENT_SUPPRESSED";
  await s.m.runAccepted();
  s.fail = null;
  assert.equal((await state(p)).accepted, false);
  assert.deepEqual(await s.m.removeEmail(q.who), { ok: true });
  assert.deepEqual(await state(q), { email: null, pending: null, accepted: false });
  assert.equal(await s.m.sendPasswordReset(q.id, LINK), false);
});

test("one person's emails never name another's proofs, and nobody else can read the tables", async () => {
  reset();
  const s = site(), p = await person(), q = await person();
  await confirmed(s, p); await confirmed(s, q);
  s.queue[p.handle] = proofs(7000, 1); s.queue[q.handle] = proofs(8000, 1);
  await s.m.runAccepted();
  const of = (x) => s.box.find((m) => m.to === x.email).text;
  assert.ok(of(p).includes("P7000") && !of(p).includes("P8000") && of(q).includes("P8000") && !of(q).includes("P7000"));
  for (const role of ["anon", "authenticated"]) for (const what of ["select 1 from oma_mail_addresses", `select oma_mail_state('${p.session}')`, "select oma_mail_due(5)", `select oma_auth_who('${p.session}', null)`]) {
    assert.throws(() => sql(`set role ${role}; ${what}`), /permission denied/);
  }
});

const age = (p, time) => sql(`update oma_auth_sessions set created_at = created_at - interval '${time}' where id_hash = '${p.session}'`);

test("adding, changing or removing an address: the password, or a GitHub or Google sign-in of the last 15 minutes", async () => {
  reset();
  const s = site(), p = await person(), g = await person(null), w = await withPassword();
  // GitHub and Google, just signed in; the password's own session is not enough without the password
  for (const x of [p, g]) assert.deepEqual(await s.m.saveEmail(x.who, x.email), { ok: true });
  assert.deepEqual(await s.m.saveEmail({ session: w.session }, w.email), { error: "login_again" });
  assert.deepEqual(await s.m.saveEmail({ session: w.session, hash: HASH("b") }, w.email), { error: "bad_password" });
  assert.deepEqual(await s.m.saveEmail(w.who, w.email), { ok: true });
  assert.deepEqual(await s.m.saveEmail({ session: "0".repeat(64), hash: HASH("a") }, w.email), { error: "login_again" }, "no session, nothing");
  // sixteen minutes later: nothing for GitHub's session, neither a change nor a removal; the same person signs in again
  age(p, "16 minutes");
  const n = s.box.length;
  assert.deepEqual(await s.m.saveEmail(p.who, "x@example.org"), { error: "login_again" });
  assert.deepEqual(await s.m.removeEmail(p.who), { error: "login_again" });
  assert.equal(s.box.length, n, "a refusal sends nothing");
  assert.equal((await state(p)).pending, p.email);
  const again = await newSession();
  await link("login", p.session, again, "github", p.subject, p.handle);
  assert.deepEqual(await s.m.saveEmail({ session: again }, "x@example.org"), { ok: true });
  // the page is told the same
  const shown = async (session) => { const { recent, password, signin } = await api("mail_state", { session }); return [recent, password, signin]; };
  assert.deepEqual(await shown(again), [true, false, true]);
  assert.deepEqual(await shown(w.session), [false, true, false]);
  assert.equal(await api("mail_state", { session: p.session }), null, "a session that ended shows nothing");
});

test("a sign-in that proves less does not count: X, a second browser's, or GitHub linked to an open session", async () => {
  reset();
  const s = site(), p = await person(), g = await person(null);
  const x = await newSession();
  assert.deepEqual(await ask(p.session, "x"), { ok: true });
  assert.equal((await add(p.session, x, "x", "x1", "someone_x")).ok, true);
  assert.deepEqual(await s.m.saveEmail({ session: x }, p.email), { error: "login_again" }, "linking X");
  const x2 = await newSession();
  await link("login", null, x2, "x", "x1", "someone_x");
  assert.deepEqual(await s.m.saveEmail({ session: x2 }, p.email), { error: "login_again" }, "signing in with X");
  const linked = await newSession();
  await ask(g.session, "github");
  assert.equal((await add(g.session, linked, "github", "intruder", "intruder")).ok, true);
  assert.deepEqual(await s.m.saveEmail({ session: linked }, "i@example.org"), { error: "login_again" }, "linking a GitHub account is not signing in to this one");
  assert.equal(s.box.length, 0);
});

test("the address in use is told of a change and of a removal, before anything happens", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  assert.equal(s.box.length, 0, "a first address: nobody to tell");
  await s.m.saveEmail(w.who, "new@example.org");
  assert.deepEqual(s.box.map((m) => m.to), [w.email, "new@example.org"]);
  assert.equal(await confirm(token(s.box[1], "confirm")), true);
  assert.equal((await state(w)).email, "new@example.org");
  // no message can leave: no change, no removal
  s.box.length = 0; s.fail = "E_DAILY_LIMIT_EXCEEDED";
  assert.deepEqual(await s.m.saveEmail(w.who, "third@example.org"), { error: "unavailable" });
  assert.deepEqual(await s.m.removeEmail(w.who), { error: "unavailable" });
  s.fail = null;
  assert.equal((await state(w)).email, "new@example.org");
  // the database asks for the message too, whatever the Worker says
  assert.deepEqual(await api("mail_remove", { ...w.who, notice: "00000000-0000-4000-8000-000000000009", day_max: 500 }), { error: "not_told" });
  assert.deepEqual(await s.m.removeEmail(w.who), { ok: true });
  assert.deepEqual(s.box.map((m) => [m.to, m.subject]), [["new@example.org", "Your email address is being removed"]]);
  assert.equal((await state(w)).email, null);
});

test("no room left to tell the address in use: the change is refused, and costs nothing", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  sql(`insert into oma_mails (kind, account_id, mailbox, state) select 'notice', '${w.id}', '${await sha256Hex(mailboxOf(w.email))}', 'sent' from generate_series(1, 3)`);
  assert.deepEqual(await s.m.saveEmail(w.who, "new@example.org"), { error: "rate_limited" });
  assert.equal(s.box.length, 0);
  assert.equal(sql(`select count(*) from oma_mails where kind = 'confirm' and account_id = '${w.id}'`), "1", "only the first one");
});

test("a new password stops a change somebody else asked for: its link no longer works", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  await s.m.saveEmail(w.who, "intruder@example.org");
  const t = token(s.box.pop(), "confirm");
  assert.equal((await api("auth_pw_change", { session: w.session, hash: HASH("a"), new_hash: HASH("c"), new_session: await newSession(), ttl: 604800 })).ok, true);
  assert.equal(await confirm(t), false);
  assert.equal(sql(`select email from oma_mail_addresses where account_id = '${w.id}'`), w.email);
});

const ways = (p) => sql(`select coalesce(string_agg(provider || ' ' || subject, ', ' order by provider), '') from oma_identities where account_id = '${p.id}'`);

test("adding a way to log in: refused to an open session, for every provider, and nothing is left behind", async () => {
  reset();
  const g = await person(null), w = await withPassword();
  age(g, "16 minutes");
  for (const [who, hash, want] of [[g, null, "login_again"], [w, null, "login_again"], [w, HASH("b"), "bad_password"], [g, HASH("a"), "bad_password"], [{ session: "0".repeat(64) }, null, "not_signed_in"]])
    for (const provider of ["github", "google", "x", "linkedin"]) assert.deepEqual(await ask(who.session, provider, hash), { error: want }, `${provider} ${want}`);
  // the provider's answer without the proof: the new function and the older one both refuse
  for (const who of [g, w]) {
    const before = ways(who);
    assert.deepEqual(await add(who.session, await newSession(), "github", "intruder9", "intruder9"), { error: "login_again" });
    await assert.rejects(link("link", who.session, await newSession(), "github", "intruder9", "intruder9"), /only after its proof/);
    assert.equal(ways(who), before);
    assert.equal(await api("auth_session", { id_hash: who.session }).then((r) => r.account), who.id, "the session stays as it was");
  }
  for (const what of [`insert into oma_identities (provider, subject, account_id) values ('google', 'zz', '${w.id}')`, `update oma_identities set account_id = '${w.id}' where account_id = '${g.id}'`])
    assert.throws(() => sql(what), /only after its proof/, "the table itself refuses");
  // 030 run again does not take the rule away
  execFileSync("psql", ["-Xq", "-v", "ON_ERROR_STOP=1", "-d", DB, "-f", "supabase/migrations/030_social_login.sql"], { stdio: "ignore" });
  await assert.rejects(link("link", g.session, await newSession(), "github", "intruder9", "intruder9"), /only after its proof/);
});

test("adding a way to log in: allowed with the password, or just after a GitHub or Google sign-in; once, for that provider only", async () => {
  reset();
  const g = await person(null), w = await withPassword();
  assert.deepEqual(await ask(g.session, "github"), { ok: true });
  assert.deepEqual(await ask(w.session, "github", w.who.hash), { ok: true });
  assert.deepEqual(await add(w.session, await newSession(), "x", "x7", "x7"), { error: "login_again" }, "asked for GitHub, not for X");
  const next = await newSession(), r = await add(w.session, next, "github", "gw", "gw-person");
  assert.equal(r.account, w.id);
  assert.equal(ways(w), "github gw");
  assert.deepEqual(await add(next, await newSession(), "x", "x7", "x7"), { error: "login_again" }, "the new session has proved nothing yet");
  assert.equal((await add(g.session, await newSession(), "github", "gg", "gg-person")).account, g.id);
  // ten minutes, and a refused link uses the proof too
  const h = await person(null);
  await ask(h.session, "github");
  sql("update oma_link_proofs set expires_at = now() - interval '1 second'");
  assert.deepEqual(await add(h.session, await newSession(), "github", "gh7", "gh7"), { error: "login_again" });
  await ask(h.session, "github");
  assert.deepEqual(await add(h.session, await newSession(), "github", "gg", "gg-person"), { error: "linked_elsewhere" });
  assert.deepEqual(await add(h.session, await newSession(), "github", "gh7", "gh7"), { error: "login_again" });
  assert.equal(ways(h), `google ${h.subject}`);
  // Google stays a way to sign in, never linked (030), with the proof too
  await ask(h.session, "google");
  assert.deepEqual(await add(h.session, await newSession(), "google", "g77", null), { error: "not_linkable" });
  // a new password ends the sessions, and their proofs with them
  const v = await withPassword();
  await ask(v.session, "github", v.who.hash);
  await api("auth_pw_change", { session: v.session, hash: HASH("a"), new_hash: HASH("c"), new_session: await newSession(), ttl: 604800 });
  assert.equal(sql(`select count(*) from oma_link_proofs where session_hash = '${v.session}'`), "0");
});

test("an account made with X or LinkedIn alone: its own recent sign-in lets it link GitHub, and that is no way round the rule", async () => {
  reset();
  const s = site(), x = await newSession(), { account } = await link("login", null, x, "x", "xonly", "x_only");
  assert.deepEqual(await api("auth_link_state", { session: x }), { may: true, password: false });
  assert.deepEqual(await s.m.saveEmail({ session: x }, "x@example.org"), { error: "login_again" }, "not for the address");
  age({ session: x }, "16 minutes");
  assert.deepEqual(await ask(x, "github"), { error: "login_again" });
  const x2 = await newSession();
  await link("login", null, x2, "x", "xonly", "x_only");
  assert.deepEqual(await ask(x2, "github"), { ok: true });
  assert.equal((await add(x2, await newSession(), "github", "xg", "x-gh")).account, account);
  // now that it has GitHub, a sign-in with X proves nothing any more
  const x3 = await newSession();
  await link("login", null, x3, "x", "xonly", "x_only");
  assert.deepEqual(await ask(x3, "linkedin"), { error: "login_again" });
  assert.deepEqual(await api("auth_link_state", { session: x3 }), { may: false, password: false });
  const pw = (session, next) => api("auth_pw_create", { add_to: session, identifier: "x.only", hash: HASH("a"), session, new_session: next, ttl: 604800, day_max: null });
  assert.deepEqual(await pw(x3, await newSession()), { error: "login_again" }, "nor may it add a password, which would be the proof next");
  assert.equal((await api("auth_pw_account", { session: x3, with_hash: false })).fresh, false);
  const g3 = await newSession();
  await link("login", null, g3, "github", "xg", "x-gh");
  assert.equal((await pw(g3, await newSession())).account, account);
});

test("the address in use is told of a new way to log in, by a provider or a password; without room to tell it, nothing is added", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  await ask(w.session, "github", w.who.hash);
  const n1 = await newSession(), r = await add(w.session, n1, "github", `t${w.name}`, "told-1");
  assert.equal(r.email, w.email);
  assert.equal(await s.m.tellLogin(r.mail, r.email, "GitHub", "added"), true);
  assert.deepEqual(s.box.map((m) => [m.to, m.subject]), [[w.email, "A new way to log in to your account"]]);
  assert.match(s.box[0].text, /added GitHub as a way to log in/);
  assert.equal(sql(`select state from oma_mails where id = '${r.mail}'`), "sent");
  // the same GitHub account again is nothing new; mail off (day_max null): nobody is told, and it works
  await ask(n1, "github", w.who.hash);
  const n2 = await newSession(), again = await add(n1, n2, "github", `t${w.name}`, "told-1");
  assert.deepEqual([again.ok, again.mail], [true, undefined]);
  await ask(n2, "x", w.who.hash);
  const n3 = await newSession();
  assert.equal((await add(n2, n3, "x", `tx${people}`, "told_x", null)).mail, undefined);
  // a link that is refused leaves no message; no room: refused
  const other = await person();
  assert.equal((await out(n3, "github", w.who.hash, null)).ok, true);
  await ask(n3, "github", w.who.hash);
  const count = () => sql("select count(*) from oma_mails where kind = 'notice'"), c = count();
  assert.deepEqual(await add(n3, await newSession(), "github", other.subject, other.handle), { error: "linked_elsewhere" });
  assert.equal(count(), c);
  sql(`insert into oma_mails (kind, account_id, mailbox, state) select 'notice', '${w.id}', '${await sha256Hex(mailboxOf(w.email))}', 'sent' from generate_series(1, 3)`);
  await ask(n3, "github", w.who.hash);
  assert.deepEqual(await add(n3, await newSession(), "github", "late", "late"), { error: "rate_limited" });
  assert.ok(!ways(w).includes("late"));
  // a password added to an account made with GitHub
  const p = await person();
  await confirmed(s, p, false);
  const made = await api("auth_pw_create", { add_to: p.session, identifier: `own.${p.handle}`, hash: HASH("a"), session: p.session, new_session: await newSession(), ttl: 604800, day_max: 500 });
  assert.deepEqual([made.ok, made.email], [true, p.email]);
});

const signIn = async (provider, subject, handle) => { const session = await newSession(); return { ...(await link("login", null, session, provider, subject, handle)), session }; };

test("unlinking asks what linking asks: a sign-in with X takes nothing away, and an account never comes to X or LinkedIn alone", async () => {
  reset();
  const s = site(), p = await person(), n1 = await newSession();
  await confirmed(s, p, false);
  await ask(p.session, "x");
  assert.equal((await add(p.session, n1, "x", `x-${p.handle}`, "their_x")).ok, true);
  const before = ways(p), x = await signIn("x", `x-${p.handle}`, "their_x");
  assert.equal(x.account, p.id);
  // the older function refuses as well: the rule is in the table
  await assert.rejects(api("auth_unlink", { session: x.session, provider: "github" }), /only after its proof/);
  assert.throws(() => sql(`delete from oma_identities where account_id = '${p.id}' and provider = 'github'`), /only after its proof/);
  for (const on of [true, false]) assert.deepEqual(await out(x.session, "github", null, 500, on), { error: "login_again" });
  assert.deepEqual(await out(x.session, "x"), { error: "login_again" }, "nor its own X");
  assert.equal(ways(p), before);
  // GitHub, just signed in: X may go, GitHub may not, since X alone could not prove who is there
  const g = await signIn("github", p.subject, p.handle);
  assert.deepEqual(await out(g.session, "github"), { error: "last_proof" });
  const r = await out(g.session, "x");
  assert.deepEqual([r.ok, r.email], [true, p.email]);
  assert.equal(await s.m.tellLogin(r.mail, r.email, "X", "removed"), true);
  assert.equal(s.box.at(-1).subject, "A way to log in to your account was removed");
  assert.equal(ways(p), `github ${p.subject}`);
  assert.deepEqual(await out(g.session, "github"), { error: "last_identity" });
  // the other sessions ended, X's own among them; this one stays
  assert.equal((await api("auth_session", { id_hash: x.session })).error, "no_session");
  assert.equal((await api("auth_session", { id_hash: g.session })).account, p.id);
});

test("unlinking at an open session of an account with a password: the password, or nothing; the limits of its own messages do not stop it", async () => {
  reset();
  const s = site(), w = await withPassword(), n1 = await newSession();
  await confirmed(s, w, false);
  await ask(w.session, "github", w.who.hash);
  await add(w.session, n1, "github", `u${w.name}`, "unattended");
  assert.deepEqual(await out(n1, "github"), { error: "login_again" });
  assert.deepEqual(await out(n1, "github", HASH("b")), { error: "bad_password" });
  assert.deepEqual(await out(n1, "github", HASH("a"), 500, false), { error: "last_identity" }, "passwords off: the last login stays");
  sql(`insert into oma_mails (kind, account_id, mailbox, state) select 'notice', '${w.id}', '${await sha256Hex(mailboxOf(w.email))}', 'sent' from generate_series(1, 3)`);
  // told three times in this hour: removed all the same, with no message more
  const n2 = await newSession();
  await api("auth_pw_finish", { identifier: w.name, hash: HASH("a"), rehash: null, session: null, new_session: n2, ttl: 604800, clear: [], back: [] });
  assert.deepEqual(await out(n1, "github", HASH("a")), { ok: true });
  assert.equal(ways(w), "");
  // the day's share of everybody used up: refused, nothing changes
  const v = await withPassword(), n3 = await newSession();
  await confirmed(s, v, false);
  await ask(v.session, "github", v.who.hash); await add(v.session, n3, "github", `u${v.name}`, "unattended-2");
  sql("insert into oma_mails (kind, mailbox, state) select 'notice', md5(g::text) || md5(g::text), 'sent' from generate_series(1, 150) g");
  assert.deepEqual(await out(n3, "github", HASH("a")), { error: "rate_limited" });
  assert.equal(ways(v), `github u${v.name}`);
});

test("two browsers at once cannot leave an account without a login, nor can its X moving away at that moment", async () => {
  reset();
  for (let i = 0; i < 2; i++) {
    const g = await person(null), n1 = await newSession(), n2 = await newSession();
    await ask(g.session, "github"); await add(g.session, n1, "github", `race${i}`, `race-${i}`, null);
    const a = await signIn("google", g.subject, null), b = await signIn("github", `race${i}`, `race-${i}`);
    // the first is held half done while the second comes
    const first = held("auth_link_remove", { session: a.session, hash: null, provider: "github", passwords: true, day_max: null, from: null });
    await new Promise((r) => setTimeout(r, 250));
    const second = await out(b.session, "google", null, null);
    await first;
    assert.ok(second.error, JSON.stringify(second));
    assert.equal(ways(g), `google ${g.subject}`);
    // an account with Google and X; its X goes to somebody's GitHub account while Google is being unlinked
    const h = await signIn("google", `rg${i}`, null);
    sql(`begin; select set_config('oma.link_to', '${h.account} x', true); insert into oma_identities (provider, subject, account_id) values ('x', 'rx${i}', '${h.account}'); commit`);
    const o = await person(`other-${i}`);
    await ask(o.session, "x");
    const move = { session: o.session, new_session: n2, ttl: 604800, provider: "x", subject: `rx${i}`, handle: "moved", name: null, avatar: null, day_max: null };
    const moving = held("auth_link_add", move);
    await new Promise((r) => setTimeout(r, 250));
    assert.ok((await out(h.session, "google", null, null)).error);
    await moving;
    assert.equal(sql(`select count(*) from oma_identities where account_id = '${h.account}' and provider = 'google'`), "1");
    assert.equal(sql("select count(*) from oma_accounts a where not exists (select 1 from oma_identities where account_id = a.id) and not exists (select 1 from oma_passwords where account_id = a.id)"), "0");
  }
});

test("a reset link already sent stops working once the address it went to is replaced or removed", async () => {
  reset();
  const s = site();
  for (const how of ["change", "remove"]) {
    const w = await withPassword(), t = await sha256Hex(`reset ${how}`);
    await confirmed(s, w, false);
    assert.equal((await api("auth_pw_forgot", { identifier: w.name, token_hash: t, limits: [] })).account, w.id);
    if (how === "remove") assert.deepEqual(await s.m.removeEmail(w.who), { ok: true });
    else { await s.m.saveEmail(w.who, `new.${w.email}`); assert.equal(await confirm(token(s.box.pop(), "confirm")), true); }
    assert.deepEqual(await api("auth_pw_reset", { token_hash: t, new_hash: HASH("d"), new_session: await newSession(), ttl: 604800 }), { error: "reset_invalid" }, how);
  }
});

test("one place asking cannot use up the day's messages, and notices keep a share nobody else can use", async () => {
  reset();
  const s = site(), from = "f".repeat(64);
  let sent = 0;
  for (let i = 0; i < 24; i++) sent += "ok" in (await s.m.saveEmail({ ...(await person()).who, from }, `flood${i}@example.org`));
  assert.equal(sent, 20, "20 a day from one place");
  assert.deepEqual(await s.m.saveEmail({ ...(await person()).who, from: "e".repeat(64) }, "honest@example.org"), { ok: true });
  // one place, one mailbox: 3; the others' go on
  for (let i = 0; i < 4; i++) assert.equal("ok" in (await s.m.saveEmail({ ...(await person()).who, from: "d".repeat(64) }, "target@example.org")), i < 3);
  assert.deepEqual(await s.m.saveEmail({ ...(await person()).who, from: "c".repeat(64) }, "target@example.org"), { ok: true });
  // everything but notices used up: a notice still leaves, and a full share of notices stops no reset
  const w = await withPassword(), v = await withPassword();
  await confirmed(s, w, false); await confirmed(s, v, false);
  const fill = (kind, n) => sql(`insert into oma_mails (kind, mailbox, state) select '${kind}', md5(g::text) || md5(g::text), 'sent' from generate_series(1, ${n}) g`);
  fill("reset", 350);
  assert.equal(await s.m.sendPasswordReset(v.id, LINK), false);
  assert.deepEqual(await s.m.removeEmail(w.who), { ok: true });
  sql("delete from oma_mails where kind = 'reset'"); fill("notice", 150);
  assert.equal(await s.m.sendPasswordReset(v.id, LINK), true);
  assert.deepEqual(await s.m.removeEmail(v.who), { error: "rate_limited" });
  // where it was asked from is an HMAC, and gone after a day
  assert.ok(Number(sql("select count(*) from oma_mails where origin is not null")) > 0);
  later("25 hours");
  await s.m.saveEmail((await person()).who, "next@example.org");
  assert.equal(sql("select count(*) from oma_mails where origin is not null"), "0");
});

test("80% of a share used: one message a day to the site's own address", async () => {
  reset();
  const key = "a".repeat(64), room = () => api("mail_room", { day_max: 100, key });
  assert.deepEqual(await room(), { ok: true, used: 0, high: false, alert: null });
  sql("insert into oma_mails (kind, mailbox, state) select 'confirm', md5(g::text) || md5(g::text), 'sent' from generate_series(1, 56) g");
  const r = await room();
  assert.deepEqual([r.ok, r.high, typeof r.alert], [true, true, "string"]);
  assert.equal((await room()).alert, null, "once");
  later("25 hours");
  assert.equal((await room()).high, false);
});

test("resets asked by strangers do not stop the owner's own browser, nor confirmations an account that is not new", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  for (let i = 0; i < 4; i++) assert.equal(await s.m.sendPasswordReset(w.id, LINK, { from: `${i}`.repeat(64) }), i < 3);
  assert.equal(await s.m.sendPasswordReset(w.id, LINK, { from: "9".repeat(64), known: true }), true);
  for (let i = 0; i < 3; i++) assert.equal((await api("auth_pw_forgot", { identifier: w.name, token_hash: await sha256Hex(`many ${i}`), limits: [] })).account, w.id);
  assert.equal((await api("auth_pw_forgot", { identifier: w.name, token_hash: await sha256Hex("many 4"), limits: [] })).account ?? null, null, "3 live links");
  assert.equal((await api("auth_pw_forgot", { identifier: w.name, token_hash: await sha256Hex("many 5"), limits: [], known: true })).account, w.id);
  reset();
  for (let i = 0; i < 5; i++) await s.m.saveEmail(await elsewhere(await person()), "wanted@example.org");
  const fresh = await person(), old = await person();
  grown(old);
  assert.deepEqual(await s.m.saveEmail(await elsewhere(fresh), "wanted@example.org"), { error: "rate_limited" });
  assert.deepEqual(await s.m.saveEmail(await elsewhere(old), "wanted@example.org"), { ok: true });
});

test("a GitHub name stays with the user id that first signed in under it here", async () => {
  const claims = (id) => sql(`select coalesce(handle, 'nobody') from oma_identities where account_id = '${id}' and provider = 'github'`);
  const first = await signIn("github", "1001", "Given-Up"), n = await newSession();
  await ask(first.session, "x"); await add(first.session, n, "x", "1001x", "first_x", null);
  assert.equal(claims(first.account), "Given-Up");
  // renamed on GitHub; somebody else takes the name there, and signs in here
  assert.equal(claims((await signIn("github", "1001", "new-name")).account), "new-name");
  const second = await signIn("github", "2002", "given-up");
  assert.ok(second.ok && second.account !== first.account);
  assert.equal(claims(second.account), "nobody");
  assert.equal((await api("auth_session", { id_hash: second.session })).identities[0].handle, null, "the pages are given no name, so no profile and no data");
  assert.equal(claims((await signIn("github", "2002", "GIVEN-UP")).account), "nobody", "whatever the case, and every time");
  const l = await person(null);
  await ask(l.session, "github"); await add(l.session, await newSession(), "github", "3003", "given-up", null);
  assert.equal(claims(l.id), "nobody", "nor by linking");
  // back under its own name, the first one has it again; given by hand to another id, it is that id's and nobody else's
  assert.equal(claims((await signIn("github", "1001", "Given-Up")).account), "Given-Up");
  sql("update oma_github_names set subject = '2002' where name = 'given-up'");
  assert.equal(claims((await signIn("github", "5005", "given-up")).account), "nobody", "somebody else logging in first does not get it");
  assert.equal(claims((await signIn("github", "2002", "given-up")).account), "given-up");
  assert.equal(claims(first.account), "nobody", "and the one before has it no more");
});

test("a session opened with X or LinkedIn sees the first letter and domain of the address only", async () => {
  reset();
  const s = site(), p = await person(), n = await newSession();
  await confirmed(s, p, false);
  await ask(p.session, "linkedin"); await add(p.session, n, "linkedin", `li-${p.handle}`, null);
  const seen = async (session) => { const { email, hidden } = await api("mail_state", { session }); return [email, hidden]; };
  assert.deepEqual(await seen(n), [p.email, false], "renewed by linking, it is still GitHub's");
  const li = await signIn("linkedin", `li-${p.handle}`, null);
  assert.deepEqual(await seen(li.session), [`${p.email[0]}***@example.org`, true]);
  assert.deepEqual(await seen((await signIn("github", p.subject, p.handle)).session), [p.email, false]);
  const w = await withPassword();
  await confirmed(s, w, false);
  assert.deepEqual(await seen(w.session), [w.email, false]);
});

test("log out everywhere ends every session of the account and of no other; deleting an account with a password says why not", async () => {
  const w = await withPassword(), other = await person(), more = await newSession();
  assert.equal((await api("auth_pw_finish", { identifier: w.name, hash: HASH("a"), rehash: null, session: null, new_session: more, ttl: 604800, clear: [], back: [] })).ok, true);
  assert.deepEqual(await api("auth_logout_all", { session: more }), { ok: true });
  for (const x of [w.session, more]) assert.equal((await api("auth_session", { id_hash: x })).error, "no_session");
  assert.equal((await api("auth_session", { id_hash: other.session })).account, other.id);
  assert.throws(() => sql(`delete from oma_accounts where id = '${w.id}'`), /delete its row of oma_passwords first/);
  sql(`delete from oma_passwords where account_id = '${w.id}'; delete from oma_accounts where id = '${w.id}'`);
  assert.equal(sql(`select count(*) from oma_accounts where id = '${w.id}'`), "0");
});

const open = async (session) => (await api("auth_session", { id_hash: session })).account ?? null;

test("a login or a password added: no proof given before in another session of the account is left to use", async () => {
  reset();
  /** Signs in with X alone and gives the proof for GitHub at once. */
  const asked = async (subject) => { const o = await signIn("x", subject, "o_x"); assert.deepEqual(await ask(o.session, "github"), { ok: true }); return o; };
  const x2 = await asked(`ox${++people}`), x = await asked(`ox${people}`);
  const next = await newSession();
  assert.equal((await add(x.session, next, "github", `og${people}`, `own-${people}`, null)).ok, true);
  assert.deepEqual(await add(x2.session, await newSession(), "github", "zz9", "zz9", null), { error: "login_again" });
  const y2 = await asked(`oy${++people}`), y = await asked(`oy${people}`), mine = await newSession();
  assert.equal((await api("auth_pw_create", { add_to: y.session, identifier: `late.${people}`, hash: HASH("a"), session: y.session, new_session: mine, ttl: 604800, day_max: null })).ok, true);
  assert.deepEqual(await add(y2.session, await newSession(), "github", "zz9", "zz9", null), { error: "not_signed_in" });
  assert.deepEqual([await open(y.session), await open(y2.session), await open(mine)], [null, null, y.account], "the other sessions end");
});

test("logging out everywhere and unlinking drop an address not yet confirmed; a session of X closes only X's, and is the first to go", async () => {
  reset();
  const s = site();
  for (const how of ["all", "unlink"]) {
    const p = await person(), n = await newSession();
    await ask(p.session, "x"); await add(p.session, n, "x", `lx${p.handle}`, "l_x", null);
    const g = await signIn("github", p.subject, p.handle);
    assert.deepEqual(await s.m.saveEmail({ session: g.session }, p.email), { ok: true });
    const t = token(s.box.pop(), "confirm"), x = await signIn("x", `lx${p.handle}`, "l_x"), x2 = await signIn("x", `lx${p.handle}`, "l_x");
    assert.deepEqual(await api("auth_logout_all", { session: x.session }), { ok: true });
    assert.deepEqual([await open(x.session), await open(x2.session), await open(g.session)], [null, null, p.id]);
    assert.equal((await api("mail_state", { session: g.session })).pending, p.email, "X's session drops nothing");
    for (let i = 0; i < 22; i++) await signIn("x", `lx${p.handle}`, "l_x");
    assert.equal(await open(g.session), p.id, "twenty sessions at most, and not at the cost of GitHub's");
    assert.equal(sql(`select count(*) from oma_auth_sessions where account_id = '${p.id}'`), "20");
    assert.equal((how === "all" ? await api("auth_logout_all", { session: g.session }) : await out(g.session, "x", null, null)).ok, true);
    assert.equal(await confirm(t), false, how);
  }
});

test("a day's messages: each kind has its own share, new accounts leave half of it, and an IPv6 /48 counts as one place too", async () => {
  reset();
  const s = site(), fresh = await person(), old = await person(), mail = (kind, p, known = false) => sql(`select oma_mail_new('${kind}', '${p.id}', '${"b".repeat(64)}', 500, null, null, ${known}) is not null`) === "t";
  const fill = (kind, n) => sql(`insert into oma_mails (kind, mailbox, origin, state) select '${kind}', md5(random()::text) || md5(g::text), md5(random()::text) || md5(g::text), 'sent' from generate_series(1, ${n}) g`);
  grown(old);
  for (const [kind, all] of [["confirm", 125], ["reset", 125], ["notice", 150], ["accepted", 100]]) {
    reset();
    fill(kind, Math.ceil(all / 2));
    assert.deepEqual([mail(kind, fresh), mail(kind, old)], [false, true], `${kind}: half`);
    for (const k of ["confirm", "reset", "notice", "accepted"]) if (k !== kind) assert.equal(mail(k, fresh), true, `${kind} takes nothing from ${k}`);
    fill(kind, all);
    assert.equal(mail(kind, old, true), false, `${kind}: all`);
    for (const k of ["confirm", "reset", "notice", "accepted"]) if (k !== kind) assert.equal(mail(k, old), true, `${kind} full, ${k} goes on`);
  }
  reset();
  let sent = 0;
  for (let i = 0; i < 44; i++) sent += "ok" in (await s.m.saveEmail({ ...(await person()).who, from: `${await sha256Hex(`64 ${i}`)}/${"4".repeat(64)}` }, `wide${i}@example.org`));
  assert.equal(sent, 40);
  assert.deepEqual(await s.m.saveEmail({ ...(await person()).who, from: `${await sha256Hex("64 x")}/${"5".repeat(64)}` }, "wide@example.org"), { ok: true });
  later("25 hours");
  await s.m.saveEmail((await person()).who, "next@example.org");
  assert.equal(sql("select count(*) from oma_mails where net is not null"), "0");
});

test("changes of one account at the same moment: one after the other, none on what is no longer true, and never locked together", async () => {
  reset();
  const s = site(), w = await withPassword();
  await confirmed(s, w, false);
  // the password is being changed while the old one is used for the address
  const next = await newSession(), wait = () => new Promise((r) => setTimeout(r, 250));
  const changing = held("auth_pw_change", { session: w.session, hash: HASH("a"), new_hash: HASH("c"), new_session: next, ttl: 604800 });
  await wait();
  assert.ok((await s.m.saveEmail(w.who, "late@example.org")).error);
  await changing;
  assert.equal(sql(`select pending is null from oma_mail_addresses where account_id = '${w.id}'`), "t");
  // the same password added twice at once
  const p = await person(), make = (name, session) => ({ add_to: p.session, identifier: name, hash: HASH("a"), session: p.session, new_session: session, ttl: 604800, day_max: 500, from: null });
  const adding = held("auth_pw_create", make(`twice.${people}`, await newSession()));
  await wait();
  assert.deepEqual(await api("auth_pw_create", make(`other.${people}`, await newSession())), { error: "not_signed_in" });
  await adding;
  // everything at once, many times: refusals are fine, an error of the database is not
  for (let i = 0; i < 6; i++) {
    const v = await withPassword(), a = await newSession(), more = [];
    await confirmed(s, v, false);
    await ask(v.session, "github", v.who.hash); await add(v.session, a, "github", `m${v.name}`, `many-${i}`, null);
    for (let k = 0; k < 3; k++) { const n = await newSession(); more.push(n); await api("auth_pw_finish", { identifier: v.name, hash: HASH("a"), rehash: null, session: null, new_session: n, ttl: 604800, clear: [], back: [] }); }
    await ask(more[0], "x", HASH("a"));
    await Promise.all([
      add(more[0], await newSession(), "x", `mx${v.name}`, "many_x"), out(more[1], "github", HASH("a")), s.m.saveEmail({ session: a, hash: HASH("a") }, `z.${v.email}`),
      ask(more[2], "github", HASH("a")), signIn("github", `m${v.name}`, `many-${i}`), api("auth_logout_all", { session: more[2] }), s.m.removeEmail({ session: a, hash: HASH("a") }),
    ]);
  }
});

test("the names of GitHub logins that were here before the table of names are written into it", async () => {
  const p = await signIn("github", "4004", "Here-Before");
  sql("delete from oma_github_names");
  for (const f of ["038_password_login", "041_account_mail", "046_mail_pull_requests"]) execFileSync("psql", ["-Xq", "-v", "ON_ERROR_STOP=1", "-d", DB, "-f", `supabase/migrations/${f}.sql`], { stdio: "ignore" });
  assert.equal(sql("select subject from oma_github_names where name = 'here-before'"), "4004");
  assert.equal((await api("auth_session", { id_hash: (await signIn("github", "5005", "here-before")).session })).identities[0].handle, null);
  assert.equal(await open(p.session), p.account);
});

const PR = "https://github.com/lefttosolve2/open-math-agents/pull/";
const solved = (handle, problem, url, at = "now()", verdict = "accepted") => sql(`insert into oma_solutions (problem_id, handle, pr_url, verdict, polarity, created_at) values (${lit(problem)}, ${lit(handle)}, ${lit(url)}, ${lit(verdict)}, 'proof', ${at})`);
const reduced = (handle, id, url, at = "now()") => sql(`insert into oma_reductions (id, problem_id, handle, pr_url, hyps, module, created_at) values (${lit(id)}, ${lit(id.replace(/\.R\d+$/, ""))}, ${lit(handle)}, ${lit(url)}, 2, 'M', ${at})`);
const prs = (handle, since = "2026-01-01T00:00:00Z", cursor = since, limit = 500) => api("mail_prs", { handle, since, cursor, limit });

test("pull requests: the credited ones of this handle, each once, never what has a receipt, a closed parent or a refusal", async () => {
  solved("pia", "A", `${PR}101`, "'2026-12-20T00:00:00.123456Z'");
  solved("pia", "B", `${PR}102#proofs/B.lean`, "'2026-12-21T00:00:00Z'");
  solved("pia", "C", `${PR}102#proofs/C.lean`, "'2026-12-21T00:00:00Z'");
  reduced("pia", "D.R1", `${PR}103`, "'2026-12-22T00:00:00Z'");
  solved("pia", "E", "https://lefttosolve.com/r/55#proofs/E.lean", "'2026-12-22T00:00:00Z'");
  solved("pia", "D", `${PR}103#closed`, "'2026-12-22T00:00:00Z'");
  solved("pia", "F", `${PR}104`, "'2026-12-22T00:00:00Z'", "rejected");
  solved("somebody", "G", `${PR}105`, "'2026-12-22T00:00:00Z'");
  const all = await prs("pia");
  assert.deepEqual(all.map((r) => r.path).sort(), ["proofs/A.lean", "proofs/B.lean", "proofs/C.lean", "reductions/D.R1.lean"]);
  assert.equal(new Set(all.map((r) => r.seq)).size, 4);
  assert.ok(all.every((r) => Number.isSafeInteger(r.seq) && r.seq > 1e12 && r.on_main));
  assert.deepEqual(await prs("pia"), all, "the same numbers at every reading");
  assert.equal(all[0].at, "2026-12-20T00:00:00.123Z");
  assert.deepEqual((await prs("pia", "2026-01-01T00:00:00Z", all[0].at)).length, 4, "a reading from a row's date finds it again");
  assert.deepEqual((await prs("pia", "2026-12-21T12:00:00Z")).map((r) => r.path), ["reductions/D.R1.lean"], "nothing from before the box was ticked");
  assert.equal((await prs("pia", undefined, undefined, 2)).length, 2);
  assert.deepEqual(await prs("nobody"), []);
});

test("a merged pull request is told once, together with the files of the site", async () => {
  reset();
  const s = site(), p = await person();
  await confirmed(s, p);
  s.queue[p.handle] = proofs(900001, 1);
  solved(p.handle, "Pull", `${PR}201`, "now() + interval '1 second'");
  const real = mailer({
    cfg: mailConfig({ MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_FROM: "notifications@mail.example.org" }), db: api, send: async (m) => { s.box.push(m); return {}; },
    credited: async (h, since, cursor) => mergeCredited({ items: s.queue[h] ?? [], more: false }, { items: await api("mail_prs", { handle: h, since, cursor, limit: 500 }), more: false }),
  });
  assert.equal((await real.runAccepted()).proofs, 2);
  assert.match(s.box[0].subject, /^2 of your proofs are accepted$/);
  assert.ok(s.box[0].text.includes("/p/Pull"));
  later("7 hours");
  assert.equal((await real.runAccepted()).sent, 0, "not told twice");
});

test("the box ticked with a new address counts from its confirmation; not ticked, or without GitHub, nothing starts", async () => {
  reset();
  const s = site(), full = (p) => api("mail_state", { session: p.session });
  const yes = await person(), no = await person(), google = await person(null);
  for (const p of [yes, no, google]) {
    await s.m.saveEmail(p.who, p.email);
    assert.deepEqual(await api("mail_want", { account: p.id, on: p !== no }), { ok: true });
  }
  assert.deepEqual([(await full(yes)).wanted, (await full(yes)).accepted, (await full(no)).wanted], [true, false, false]);
  for (const m of s.box) assert.equal(await confirm(token(m, "confirm")), true);
  assert.deepEqual([await full(yes), await full(no), await full(google)].map((x) => [x.accepted, x.wanted, x.email !== null]), [[true, false, true], [false, false, true], [false, false, true]]);
  assert.deepEqual(await api("mail_want", { account: no.id, on: true }), { ok: false }, "a confirmed address: the box itself decides, not this");
  assert.deepEqual(await api("mail_accepted", { account: yes.id, on: false }), { ok: true });
  assert.equal((await full(yes)).accepted, false);
});
