// The site's emails (lib/mailcore.ts, docs/account-mail.md) with a fake sender: nothing is sent. Settings, addresses,
// texts, outcomes, the query of the queue (on node:sqlite), and what the job does with each answer. The database's rules
// (limits, single use, once per proof) are run on PostgreSQL by tests/test_mail_sql.sh.
// Run: node --experimental-strip-types --no-warnings --test tests/mail.test.mjs   (Node 22.13+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import {
  acceptedMessage, cleanEmail, confirmLink, confirmMessage, CREDITED_SQL, idOfPath, loginMessage, mailboxOf, mailConfig, mailer, mergeCredited, newToken, noticeMessage, outcomeOf, resetLink, resetMessage, roomMessage, sha256Hex, TOKEN,
} from "../lib/mailcore.ts";

const ON = { MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_FROM: "notifications@mail.example.org", NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" };
const ACCOUNT = "00000000-0000-4000-8000-000000000001", WHO = { session: "a".repeat(64), hash: null };
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
function fake(env = ON, answers = {}, sendError = null) {
  const sent = [], calls = [], logs = [];
  const m = mailer({
    cfg: mailConfig(env), log: (e) => logs.push(e), credited: answers.credited,
    db: async (fn, args) => { calls.push([fn, args]); const a = answers[fn]; if (a instanceof Error) throw a; return typeof a === "function" ? a(args) : a ?? { ok: true }; },
    send: async (x) => { if (sendError) throw sendError; sent.push(x); return { messageId: "m" }; },
  });
  return { m, sent, calls, logs };
}
const err = (code) => Object.assign(new Error("to somebody@example.org failed"), code ? { code } : {});

test("off unless switched on with a sender address: nothing sent, nothing asked of the database", async () => {
  for (const env of [{}, { ...ON, MAIL_ENABLED: "0" }, { ...ON, MAIL_ENABLED: "links" }, { ...ON, MAIL_FROM: "" }, { ...ON, MAIL_FROM: "a@b.org, c@d.org" }]) {
    const { m, sent, calls } = fake(env, { credited: async () => assert.fail("queue read") });
    assert.equal(mailConfig(env).on, false);
    assert.deepEqual(await m.saveEmail(WHO, "a@example.org"), { error: "unavailable" });
    assert.equal(await m.sendPasswordReset(ACCOUNT, resetLink("https://lefttosolve.com", newToken())), false);
    assert.equal((await m.runAccepted()).accounts, 0);
    assert.deepEqual([sent, calls], [[], []]);
  }
  assert.equal(mailConfig({ ...ON, MAIL_ACCEPTED: "0" }).accepted, false);
  assert.deepEqual([mailConfig({}).links, mailConfig({ MAIL_ENABLED: "links" }).links, mailConfig(ON).links], [false, true, true]);
  assert.equal(mailConfig(ON).dailyMax, 500);
  const [, only, from] = /EMAIL: bindings\.sendEmail\(\{ allowedSenderAddresses: \["([^"]+)"\] \}\),[\s\S]*MAIL_FROM: bindings\.text\("([^"]+)"\)/.exec(source("cloudflare.config.ts"));
  assert.equal(only, from, "the binding sends from the site's own address, and from no other");
});

test("one plain address only; spellings of one mailbox count together", () => {
  assert.equal(cleanEmail("  Ada.L+x@Example.ORG "), "Ada.L+x@example.org");
  for (const bad of ["", "a", "a@b", "a@b.c", "a b@example.org", "a@example.org,b@example.org", "Ada <a@example.org>", "a@example.org\nBcc: b@example.org", "\"a\"@example.org", "a@-x.org", ".a@example.org", "a..b@example.org", "é@example.org", `${"a".repeat(65)}@example.org`, null, 3]) assert.equal(cleanEmail(bad), null, String(bad));
  assert.equal(mailboxOf("A.d.a+1@googlemail.com"), "ada@gmail.com");
  assert.equal(mailboxOf("A.d.a+1@example.org"), "a.d.a@example.org");
  assert.equal(mailboxOf("+a@example.org"), "+a@example.org");
});

test("the token is in the link only: the database gets its SHA-256, the log nothing", async () => {
  const { m, sent, calls, logs } = fake(ON, { mail_save: { ok: true, mail: "id1" } });
  assert.deepEqual(await m.saveEmail(WHO, "Ada@Example.org"), { ok: true });
  const token = /\/account\/email#confirm=([A-Za-z0-9_-]+)/.exec(sent[0].text)[1];
  assert.match(token, TOKEN);
  assert.equal(calls[0][1].token, await sha256Hex(token));
  assert.ok(!JSON.stringify(calls).includes(token));
  assert.deepEqual(calls[1], ["mail_done", { mail: "id1", outcome: "sent", code: null }]);
  assert.equal(sent[0].to, "Ada@example.org");
  assert.deepEqual(logs, []);
  assert.notEqual(newToken(), newToken());
});

test("what the caller is told: a bad address or a suppressed one is not told apart from a good one", async () => {
  const save = { mail_save: { ok: true, mail: "id" } };
  assert.deepEqual(await fake(ON, save, err("E_RECIPIENT_SUPPRESSED")).m.saveEmail(WHO, "a@example.org"), { ok: true });
  assert.deepEqual(await fake(ON, save, err()).m.saveEmail(WHO, "a@example.org"), { ok: true });
  assert.deepEqual(await fake(ON, save, err("E_DAILY_LIMIT_EXCEEDED")).m.saveEmail(WHO, "a@example.org"), { error: "unavailable" });
  assert.deepEqual(await fake(ON, { mail_save: { error: "rate_limited" } }).m.saveEmail(WHO, "a@example.org"), { error: "rate_limited" });
  assert.deepEqual(await fake(ON, { mail_save: err() }).m.saveEmail(WHO, "a@example.org"), { error: "unavailable" });
  assert.deepEqual(await fake().m.saveEmail(WHO, "nope"), { error: "bad_email" });
});

test("a reset goes to the confirmed address the database gives, and only with the site's own reset link", async () => {
  const secret = newToken(), link = resetLink("https://lefttosolve.com", secret), ok = { mail_reset: { mail: "id", email: "a@example.org" } };
  const f = fake(ON, ok);
  assert.equal(await f.m.sendPasswordReset(ACCOUNT, link), true);
  assert.equal(f.sent[0].to, "a@example.org");
  assert.ok(f.sent[0].text.includes(link));
  assert.equal(await fake(ON, { mail_reset: {} }).m.sendPasswordReset(ACCOUNT, link), false);
  for (const bad of [link.replace("lefttosolve.com", "evil.example"), link.replace("lefttosolve.com", "lefttosolve.com.evil.example"), link.replace("#", "?"), link.replace("/login/reset#", "/login/reset?a=1#"), link.slice(0, -1), link + "a", ""]) {
    const g = fake(ON, ok);
    assert.equal(await g.m.sendPasswordReset(ACCOUNT, bad), false);
    assert.deepEqual(g.calls, []);
  }
  const h = fake(ON, ok, err("E_INTERNAL_SERVER_ERROR"));
  assert.equal(await h.m.sendPasswordReset(ACCOUNT, link), false);
  assert.ok(!JSON.stringify(h.logs).includes(secret) && !/example\.org/.test(JSON.stringify(h.logs)), "no address, link or error text in the log");
});

test("only a refusal at the door is tried again", () => {
  assert.equal(outcomeOf("E_RATE_LIMIT_EXCEEDED"), "not_sent");
  assert.equal(outcomeOf("E_SENDER_NOT_VERIFIED"), "not_sent");
  assert.equal(outcomeOf("E_RECIPIENT_SUPPRESSED"), "bad_address");
  for (const c of ["E_DELIVERY_FAILED", "E_INTERNAL_SERVER_ERROR", "E_NEW_CODE", null]) assert.equal(outcomeOf(c), "unknown");
});

test("the address in use is told first: if that message has not left, the new address gets no link and nothing changes", async () => {
  const save = { mail_save: { ok: true, mail: "id", notice: "n", old: "old@example.org" } };
  const f = fake(ON, save);
  assert.deepEqual(await f.m.saveEmail({ session: "s", hash: "h" }, "new@example.org"), { ok: true });
  assert.deepEqual(f.sent.map((m) => [m.to, m.subject]), [["old@example.org", "Your email address is being changed"], ["new@example.org", "Confirm your email address"]]);
  assert.deepEqual([f.calls[0][1].session, f.calls[0][1].hash], ["s", "h"]);
  assert.ok(!f.sent[0].text.includes("new@example.org") && !/#/.test(f.sent[0].text), "no address and no secret in the warning");
  for (const code of ["E_DAILY_LIMIT_EXCEEDED", "E_INTERNAL_SERVER_ERROR", null]) {
    const g = fake(ON, save, err(code));
    assert.deepEqual(await g.m.saveEmail(WHO, "new@example.org"), { error: "unavailable" });
    assert.deepEqual(g.calls.map((c) => c[1].mail ?? c[0]), ["mail_save", "n", "id"], "one try to the old address, none to the new");
  }
  const dead = fake(ON, { mail_save: { ok: true, mail: "id", notice: "n", old: "old@example.org" } });
  dead.m = mailer({ cfg: mailConfig(ON), db: async (fn, a) => (fn === "mail_save" ? save.mail_save : a), send: async (m) => { if (m.to === "old@example.org") throw err("E_RECIPIENT_SUPPRESSED"); dead.sent.push(m); return {}; } });
  assert.deepEqual(await dead.m.saveEmail(WHO, "new@example.org"), { ok: true }, "a mailbox that no longer takes mail does not block a change for ever");
  for (const e of ["login_again", "bad_password", "rate_limited"]) assert.deepEqual(await fake(ON, { mail_save: { error: e } }).m.saveEmail(WHO, "a@example.org"), { error: e });
});

test("removing: the address is told, and only then removed", async () => {
  const answers = { mail_remove: (a) => (a.notice ? { ok: true } : { mail: "n", email: "a@example.org" }) };
  const f = fake(ON, answers);
  assert.deepEqual(await f.m.removeEmail(WHO), { ok: true });
  assert.deepEqual(f.calls.map((c) => [c[0], c[1].notice ?? null]), [["mail_remove", null], ["mail_done", null], ["mail_remove", "n"]]);
  assert.equal(f.sent[0].subject, "Your email address is being removed");
  const g = fake(ON, answers, err("E_DAILY_LIMIT_EXCEEDED"));
  assert.deepEqual(await g.m.removeEmail(WHO), { error: "unavailable" });
  assert.equal(g.calls.filter((c) => c[0] === "mail_remove").length, 1, "not told, not removed");
  assert.deepEqual(await fake(ON, { mail_remove: { error: "login_again" } }).m.removeEmail(WHO), { error: "login_again" });
});

test("a confirmation or reset link never reaches a server: its token is after '#', and no page, route or log line has it", () => {
  const { token, confirm, reset } = all();
  for (const m of [confirm, reset]) {
    const links = [...`${m.text}\n${m.html}`.matchAll(/https?:\/\/[^\s"<>]+/g)].map((x) => new URL(x[0]));
    const secret = links.filter((u) => u.href.includes(token));
    assert.ok(secret.length >= 2);
    for (const u of secret) {
      assert.ok(u.hash.includes(token));
      assert.ok(!(u.origin + u.pathname + u.search).includes(token), "what a browser asks the server for has no token");
    }
  }
  const files = ["app/login/reset/page.tsx", "app/account/email/page.tsx", "app/api/auth/password/[action]/route.ts", "app/api/mail/confirm/route.ts", "components/LinkToken.tsx", "lib/accountmail.ts", "lib/mailcore.ts"];
  for (const f of files) {
    const s = source(f).replace(/^\s*(?:\/\/|\*|\/\*).*$/gm, "").replace("log: (e) => console.error(e)", ""); // (e: mailcore's own counts and codes)
    assert.ok(!/[?&](?:token|confirm)=/.test(s), `${f}: a token in a query`);
    assert.ok(!/searchParams\.get\("(?:token|confirm)"\)|\bq\.(?:token|confirm)\b/.test(s), `${f}: a token read from the address`);
    for (const [line] of s.matchAll(/(?:console\.\w+|\blog)\([^\n]*/g)) assert.ok(!/token|link|email\b|\be\b(?!vent)/.test(line.replace(/mail_\w+/g, "")), `${f}: ${line}`);
  }
  const page = source("components/LinkToken.tsx");
  assert.match(page, /^"use client"/);
  assert.match(page, /replaceState/);
  assert.match(page, /method="post"/);
  assert.ok(!/fetch\(|console\./.test(page));
});

const due = (n) => Array.from({ length: n }, (_, i) => ({ account: `acc${i}`, handle: `h${i}`, since: "2026-12-20T00:00:00Z", cursor: "2026-12-20T00:00:00Z" }));
const items = (n) => Array.from({ length: n }, (_, i) => ({ seq: i + 1, path: `proofs/P${i + 1}.lean`, on_main: true, at: "2026-12-21T00:00:00.000Z" }));

test("the job: one message with every proof waiting; nothing waiting, nothing sent", async () => {
  const f = fake(ON, { mail_due: due(2), credited: async (h) => ({ items: h === "h0" ? items(300) : [], more: false }),
    mail_take: (a) => a.account === "acc0" ? { mail: "id", email: "a@example.org", total: 300, items: items(20) } : { waiting: 0 } });
  assert.deepEqual(await f.m.runAccepted(), { accounts: 2, sent: 1, proofs: 300, waiting: 0, failed: 0 });
  assert.equal(f.sent.length, 1);
  assert.equal(f.sent[0].subject, "300 of your proofs are accepted");
  assert.match(f.sent[0].text, /and 280 more, on your profile/);
  const take = f.calls.find((c) => c[0] === "mail_take")[1];
  assert.equal(take.items.length, 300);
  assert.ok(Date.now() - Date.parse(take.cursor) >= 15 * 60_000 - 1000, "the cursor stays behind the clock");
});

test("the job: a read cut short continues from its last credit; a refusing service ends the run; one failure does not", async () => {
  const f = fake(ON, { mail_due: due(1), credited: async () => ({ items: items(3), more: true }), mail_take: { waiting: 3 } });
  assert.equal((await f.m.runAccepted()).waiting, 3);
  assert.equal(f.calls[1][1].cursor, "2026-12-21T00:00:00.000Z");
  const take = { mail: "id", email: "a@example.org", total: 1, items: items(1) }, credited = async () => ({ items: items(1), more: false });
  assert.equal((await fake(ON, { mail_due: due(3), credited, mail_take: take }, err("E_DAILY_LIMIT_EXCEEDED")).m.runAccepted()).accounts, 1);
  const g = fake(ON, { mail_due: due(2), mail_take: take, credited: async (h) => { if (h === "h0") throw err(); return credited(); } });
  assert.deepEqual(await g.m.runAccepted(), { accounts: 2, sent: 1, proofs: 1, waiting: 0, failed: 1 });
});

const all = () => {
  const token = newToken(), base = "https://lefttosolve.com";
  const accepted = (total, list) => acceptedMessage({ base, handle: "octocat", total, items: list, token });
  return { token, one: accepted(1, [{ id: "Erdos3.erdos_3", onMain: true }]), many: accepted(212, items(20).map((i) => ({ id: idOfPath(i.path), onMain: true }))),
    later: accepted(1, [{ id: "Erdos3.erdos_3", onMain: false }]), mixed: accepted(2, [{ id: "A", onMain: false }, { id: "B", onMain: true }]),
    confirm: confirmMessage(confirmLink(base, token)), reset: resetMessage(resetLink(base, token)),
    change: noticeMessage(base, "change"), remove: noticeMessage(base, "remove"), added: loginMessage(base, "GitHub", "added"), removed: loginMessage(base, "GitHub", "removed"), room: roomMessage(400, 500) };
};

test("no tracking: no picture, script, style sheet or outside address; every link is the site's own", () => {
  const { token, ...messages } = all();
  for (const [name, m] of Object.entries(messages)) {
    assert.ok(!/<img|<script|<link|<style|<iframe|url\(|@import|src=/i.test(m.html), name);
    for (const u of [...`${m.html}\n${m.text}`.matchAll(/https?:\/\/[^\s"<>]+/g)].map((x) => x[0])) {
      assert.ok(u.startsWith("https://lefttosolve.com/"), `${name}: ${u}`);
      assert.ok(!/utm_|[?&](?:c|u|id|m)=/.test(u), `${name}: ${u}`);
    }
    assert.ok(m.text.length > 100 && m.text.length < 4000 && m.html.length < 60_000 && !/[\r\n]/.test(m.subject), name);
  }
  assert.ok(token);
});

test("80% of the day's messages used: a line in the log, and one message to the site's own address when it has one", async () => {
  const REPLY = { ...ON, MAIL_REPLY_TO: "site@example.org" }, low = { ok: true, used: 410, high: true, alert: "id" };
  const f = fake(REPLY, { mail_room: low });
  await f.m.watchRoom();
  assert.deepEqual(f.sent.map((m) => [m.to, m.subject]), [["site@example.org", "Most of today's emails are used"]]);
  assert.deepEqual(f.calls[0], ["mail_room", { day_max: 500, key: await sha256Hex("site@example.org") }]);
  assert.deepEqual(f.logs[0], { event: "mail_room_low", used: 410, max: 500 });
  const g = fake(ON, { mail_room: { ...low, alert: null } });
  await g.m.watchRoom();
  assert.deepEqual([g.sent.length, g.calls[0][1].key, g.logs.length], [0, null, 1]);
  await fake(ON, { mail_room: new Error("x") }).m.watchRoom();
});

test("the accepted email: what is known, no number of points, one-click unsubscribe", () => {
  const { token, one, many, later, mixed, confirm, reset } = all();
  assert.equal(one.subject, "Your proof is accepted: Erdos3.erdos_3");
  assert.match(one.text, /passed the Lean check, is in the public repository, and is credited to @octocat\./);
  assert.match(later.text, /is credited to @octocat\. It will be copied to the public repository later\./);
  assert.match(mixed.text, /are credited to @octocat\. Some will be copied/);
  for (const m of [one, many, later, mixed]) {
    assert.match(m.text, /which can be zero/);
    assert.ok(!/\d+ points?/.test(m.text));
    assert.deepEqual(m.headers, { "List-Unsubscribe": `<https://lefttosolve.com/api/mail/unsubscribe?t=${token}>`, "List-Unsubscribe-Post": "List-Unsubscribe=One-Click" });
    assert.ok(m.text.includes(`/account/email?stop=${token}`) && m.html.includes(`/account/email?stop=${token}`));
  }
  for (const m of [confirm, reset]) assert.deepEqual(m.headers, {});
});

test("the accepted email names a reduction as one, and links to the page of its problem", () => {
  const say = (items, total = items.length) => acceptedMessage({ base: "https://lefttosolve.com", handle: "octocat", total, items, token: newToken() });
  const r = { id: "Erdos3.erdos_3.R2", onMain: true, reduction: true }, p = { id: "Erdos3.erdos_3", onMain: true };
  assert.equal(say([r]).subject, "Your reduction is accepted: Erdos3.erdos_3.R2");
  assert.ok(say([r]).text.includes("https://lefttosolve.com/p/Erdos3.erdos_3\n") && say([r]).html.includes('href="https://lefttosolve.com/p/Erdos3.erdos_3"'));
  assert.deepEqual([say([r, r]), say([r, p]), say([p, p]), say([r, r], 30)].map((m) => m.subject), ["2 of your reductions are accepted", "2 of your results are accepted", "2 of your proofs are accepted", "30 of your results are accepted"]);
});

test("files of the site and pull requests are read together: oldest first, and nothing past what one of them has not given yet", () => {
  const at = (n) => new Date(Date.parse("2026-12-24T00:00:00Z") + n * 1000).toISOString(), row = (seq, n) => ({ seq, path: `proofs/P${seq}.lean`, on_main: true, at: at(n) });
  const seqs = (p) => p.items.map((i) => i.seq);
  const both = mergeCredited({ items: [row(1, 1), row(2, 5)], more: false }, { items: [row(3, 3)], more: false });
  assert.deepEqual([seqs(both), both.more], [[1, 3, 2], false]);
  const cut = mergeCredited({ items: [row(1, 1), row(2, 5)], more: true }, { items: [row(3, 3), row(4, 9)], more: false });
  assert.deepEqual([seqs(cut), cut.more, cut.items.at(-1).at], [[1, 3, 2], true, at(5)], "P4 waits: the next reading starts at 5");
  assert.deepEqual(mergeCredited({ items: [], more: false }, { items: [], more: false }), { items: [], more: false });
});

test("the box of the account page: ticked is on, not ticked is off, and it is remembered with a new address", () => {
  const own = source("app/api/account/mail/route.ts"), box = source("components/AccountMail.tsx");
  assert.match(box, /type="checkbox" name="accepted" value="1" defaultChecked=\{on\}/);
  assert.match(box, /name="do" value="prefs"/);
  assert.match(own, /ticked = form\.get\("accepted"\) === "1"[\s\S]*what === "prefs"[^\n]*setAccepted\(me\.account\.account, ticked\)/);
  assert.match(own, /await saveEmail\(who[\s\S]*what === "save" && !\("error" in r\) && form\.has\("asked"\)\) await wantAccepted/);
});

test("while accounts have no password, none is spoken of", () => {
  const box = source("components/AccountMail.tsx"), page = source("app/account/email/page.tsx"), login = source("app/login/page.tsx");
  assert.match(box, /note === "login_again" && !authSettings\(\)\.passwords \? LOGIN_AGAIN/);
  assert.ok(!/password/.test(box.match(/const LOGIN_AGAIN = N\("([^"]+)"/)[1]));
  assert.match(box, /authSettings\(\)\.passwords\s+\? "Optional\. With a confirmed address you can reset your password[^"]*"\s+: "Optional\. With a confirmed address you can be told/);
  assert.ok(!/password/.test(page.match(/const DONE[\s\S]*?\n\};/)[0]));
  assert.match(page, /authSettings\(\)\.passwords && WITH_PASSWORDS\[done\]/);
  assert.match(login, /err === "not_signed_in" \? me \|\| unread \? LOST : ENDED/, "a form sent after the login ended is told so, not to link accounts");
  assert.match(source("components/AccountSettings.tsx"), /isProvider\(q\.linked\) && ids\.some\(\(i\) => i\.provider === q\.linked\)/, "only a login that is there is said to be linked");
});

test("text from the queue is escaped, and only proofs and reductions are named", () => {
  const m = acceptedMessage({ base: "https://lefttosolve.com", handle: "a\"><b>", total: 1, items: [{ id: "<i>'\"&", onMain: true }], token: newToken() });
  assert.ok(!/<i>|<b>/.test(m.html));
  assert.equal(idOfPath("proofs/Erdos3.erdos_3.lean"), "Erdos3.erdos_3");
  assert.equal(idOfPath("reductions/Erdos3.erdos_3.R2.lean"), "Erdos3.erdos_3.R2");
  for (const p of ["reductions/A.lean", "statements/A.lean", "proofs/<b>.lean", "proofs/a/b.lean"]) assert.equal(idOfPath(p), null);
});

test("the queue's query: this handle's credited proofs only, by the submission index, never a scan", () => {
  const db = new DatabaseSync(":memory:");
  db.exec(`CREATE TABLE sub_submissions (id TEXT PRIMARY KEY, handle TEXT, received_at TEXT); CREATE INDEX s_h ON sub_submissions (handle COLLATE NOCASE, received_at);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT, submission TEXT);
    CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT, state TEXT, landed_at TEXT, credit TEXT, credit_due TEXT, updated_at TEXT);
    CREATE INDEX sub_queue_submission ON sub_queue (submission); CREATE INDEX sub_queue_state_credit ON sub_queue (state, credit); CREATE INDEX sub_queue_credit ON sub_queue (credit, credit_due)`);
  const day = (n) => `2026-12-${n}T00:00:00.000Z`;
  let seq = 0;
  const add = (handle, path, state, credit, landed, updated) => {
    seq++;
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?)").run(`s${seq}`, handle, day(10));
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, ?)").run(seq, path, `s${seq}`);
    db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?, NULL, ?)").run(seq, `s${seq}`, state, landed, credit, updated);
  };
  add("OctoCat", "proofs/A.lean", "landed", "ok", day(21), day(21));     // 1: told
  add("octocat", "proofs/B.lean", "accepted", "ok", day(21), day(22));   // 2: told
  add("octocat", "proofs/C.lean", "landed", "owed", day(21), day(21));   // credit not recorded
  add("octocat", "proofs/D.lean", "landed", "refused", day(21), day(21));
  add("octocat", "proofs/E.lean", "landed", "withheld", day(21), day(21));
  add("octocat", "proofs/F.lean", "landed", "ok", day(18), day(21));     // accepted before the person asked
  add("octocat", "proofs/G.lean", "landed", "ok", day(20), day(19));     // before the cursor
  add("octocat", "statements/H.lean", "landed", "ok", day(21), day(21));
  add("octocat", "reductions/I.lean", "landed", "ok", day(21), day(21));
  add("someone", "proofs/J.lean", "landed", "ok", day(21), day(21));
  const args = ["octocat", "2026-10-21T00:00:00.000Z", day(20), day(20), 0];
  assert.deepEqual(db.prepare(CREDITED_SQL).all(...args).map((r) => r.seq), [1, 2]);
  assert.deepEqual(db.prepare(CREDITED_SQL).all("octocat", args[1], day(20), day(21), 1).map((r) => r.seq), [2], "the next page starts after the last row");
  const plan = db.prepare(`EXPLAIN QUERY PLAN ${CREDITED_SQL}`).all(...args).map((r) => r.detail).join("\n");
  assert.match(plan, /SEARCH s USING INDEX s_h/);
  assert.match(plan, /SEARCH q USING INDEX sub_queue_submission/);
  assert.ok(!/SCAN/.test(plan), plan);
});

test("links act on a POST only, the reader's pages are never cached, and no route takes an account id", () => {
  const page = source("app/account/email/page.tsx"), unsub = source("app/api/mail/unsubscribe/route.ts"), confirm = source("app/api/mail/confirm/route.ts"), own = source("app/api/account/mail/route.ts");
  assert.ok(!/confirmEmail|unsubscribe\(/.test(page));
  assert.ok(!/await unsubscribe/.test(unsub.slice(unsub.indexOf("function GET"))));
  assert.ok(!/function GET/.test(confirm + own));
  assert.match(confirm, /sameOrigin/);
  assert.match(own, /sameOrigin[\s\S]*accountFromCookies/);
  assert.ok(!/get\("(?:account|id|handle)"\)/.test(own));
  assert.match(own, /passwordProof[\s\S]*saveEmail\(who/);
  assert.match(source("lib/passwordauth.ts"), /function passwordProof[\s\S]*pwTake\(changeLimits[\s\S]*verifyPassword/, "tries are counted before the password is checked");
  const start = source("app/api/auth/[provider]/start/route.ts"), back = source("app/api/auth/[provider]/callback/route.ts");
  assert.match(start, /passwordProof[\s\S]*askLink[\s\S]*if \(no\) return[\s\S]*startFlow/, "the proof comes before leaving for the provider");
  assert.match(source("lib/auth.ts"), /mode === "link" \? "auth_link_add" : "auth_link"/);
  assert.match(back, /tellLogin/);
  assert.match(source("app/api/auth/unlink/route.ts"), /unlinkIdentity[\s\S]*tellLogin/);
  assert.match(source("worker/entry.ts"), /const SKIP = [^\n]*api[^\n]*account/);
});
