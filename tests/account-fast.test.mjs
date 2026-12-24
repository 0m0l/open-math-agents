// The signed-in person's page sent before its reads have answered (ACCOUNT_FAST = "1"; app/account/work/page.tsx, lib/work.ts
// readWorkSoon and warmWork), and one read of the pull request list for all who ask at once (lib/submissions.ts getPrList).
// Every source here is a stub that can be held shut until the test opens it: the order is checked, never a duration.
// Nothing goes on the network.
// Run: node --experimental-strip-types --no-warnings --test tests/account-fast.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const T = globalThis.__fast = { asked: [], shut: {}, down: new Set(), colo: new Map(), kv: new Map(), gets: [] };
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const at = new Date().toISOString();
const ask = `const T = globalThis.__fast; const ask = async (k, v, who = "") => { T.asked.push([k, who]); await T.shut[k]; if (T.down.has(k)) throw new Error(k + " is down"); return structuredClone(v); };`;
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": `${ask}
    const rows = (sql) => (sql.includes("sub_submissions") ? ["mine", [{ k: "n", seq: 2, state: "queued", credit: null }, { k: "f", seq: 7, state: "queued", credit: null, reason: "PRIVATE-REASON", received: "${at}", decided: null, path: "proofs/X.lean" }]]
      : sql.includes("AS b, COUNT") ? ["line", [{ b: 0, n: 3 }]] : sql.includes("'l' AS k") ? ["hours", []] : sql.startsWith("SELECT path FROM main_files") ? ["onmain", []]
      : sql.includes("oma_desk_leases") ? ["bio", [{ j: JSON.stringify({ counts: { open: 1 }, hours: 1, first: null, days: [], rows: [] }) }]] : sql.includes("'m' AS k") ? ["facts", []] : ["tokens", []]);
    const db = { prepare: (sql) => ({ bind: (...a) => ({ all: async () => { const [k, r] = rows(sql); return { results: await ask(k, r, JSON.stringify(a)) }; } }) }) };
    export const env = { SUBMISSIONS: db, BIO_DESK_DB: db };`,
  "@/lib/edgecache": `export { joinFlight } from '${new URL("../lib/edgecache.ts", import.meta.url).href}'; const T = globalThis.__fast;
    export const cachedJSON = async (k, ttl, f) => { const v = await f(); T.kv.set(k, JSON.stringify(v)); return v; };
    export const inBackground = (p) => { p.catch(() => {}); };
    export const edgeCache = () => ({ match: async (r) => T.colo.get(r.url)?.clone(), put: async (r, x) => void T.colo.set(r.url, x) });
    export const jsonCacheRequest = (k) => new Request("https://lefttosolve.com/__json_cache/" + encodeURIComponent(k));`,
  "@/lib/db": `${ask}
    export const deskOnline = true, deskCall = async () => null, getLeaderboard2 = async () => [];
    export const deskAside = (fn, a) => ask("desk", { counts: { open: T.open ?? 1 }, hours: 2, first: null, days: [], rows: [], notes: [{ problem: "X", text: "PRIVATE-NOTE", at: "${at}" }] }, a.names.join());
    export const getProfileRead = async (h) => ({ ok: true, value: await ask("profile", { handle: h, solutions: [{ problem_id: "X", polarity: "proof", pr_url: "u", agent: null, model: null, points: 5, created_at: "${at}" }], points: 5, live: [], events: [], claims: 0, firstSeen: null }, h) });
    export const getLeaderboardRead = async () => ({ ok: true, value: await ask("board", [{ handle: "Ann", points: 5, solved: 1 }]) });
    export const getSolvedWhole = () => ask("ranks", [{ handle: "Ann", points: 5, created_at: "${at}" }, ...(T.also ?? [])]);`,
  "@/lib/submissions": `${ask}
    export const getPrList = () => ask("list", { at: "${at}", queue: { running: 1, queued: 1, perHour: 9 }, prs: [{ pr: 1, id: "X", by: "Ann", since: "${at}" }] });
    export const submissionsOf = async (h) => ({ items: await ask("subs", [], h), ledgerAvailable: true });`,
  "@/lib/otherprs": `${ask} export const othersOf = async (h) => ({ rows: await ask("others", [], h) });`,
  "@/lib/pendingprs": `const T = globalThis.__fast; export const PENDING_KEY = "pending:v1";
    export const pendingKv = () => ({ get: async (k) => { T.gets.push(k); await new Promise((ok) => setTimeout(ok, 20)); return T.published?.(k) ?? null; } });`,
  "@/lib/tokenenv": "export const publicTokens = () => ({});",
  "@/lib/ledger": "export const readLedger = async () => ({ list: [] });",
  "@/lib/catalog": "export const getProblem = () => undefined;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}${/\.json$/.test(s) ? "" : ".ts"}`, import.meta.url).href : s, c);
  },
  load: (u, c, next) => (u.startsWith("stub:") ? { source: STUBS[u.slice(5)], format: "module", shortCircuit: true }
    : u.endsWith(".json") ? { source: `export default ${readFileSync(new URL(u), "utf8")}`, format: "module", shortCircuit: true } : next(u, c)),
});
globalThis.fetch = async () => { T.asked.push(["github", ""]); return new Response("1\n"); };
console.error = () => {};
const W = await import("../lib/work.ts");
const reset = (shut = {}, down = []) => { T.asked = []; T.shut = shut; T.down = new Set(down); T.colo.clear(); T.kv.clear(); W.rawPause.until = 0; };
/** A door for reset(): what waits for it goes on once it is opened. */
const door = () => { let open; const p = new Promise((ok) => { open = ok; }); return Object.assign(p, { open }); };
const wait = (ms) => new Promise((ok) => setTimeout(ok, ms));
/** Until it is so (a machine under load needs longer, and that is no failure). */
const until = async (is, what) => { for (let i = 0; i < 1000 && !is(); i++) await wait(5); assert.ok(is(), what); };
/** How long the first view waits for the other parts (lib/work.ts): short, or the page is as slow as before. */
const SOON = Number(read("lib/work.ts").match(/^const SOON_MS = (\d+);/m)?.[1]);
assert.ok(SOON > 0 && SOON <= 1000, `SOON_MS ${SOON}`);
const asked = (k) => T.asked.some((x) => x[0] === k);

test("a slow side part does not hold back the page: it is marked late, then given, and nothing is asked twice", async () => {
  const bio = door();
  reset({ bio });
  const { soon, whole } = W.readWorkSoon("ann", "account-1");
  const w = await soon; // (it comes although this source never answered)
  assert.deepEqual(w.bio, { ok: false, late: true });
  assert.ok(W.isLate(w) && w.profile.ok && w.board.ok && w.list.ok && w.mine.ok && w.subs.ok && w.desk.ok);
  const n = T.asked.length, last = whole();
  bio.open();
  const all = await last;
  assert.equal(T.asked.length, n);
  assert.equal(W.isLate(all), false);
  assert.equal(all.bio.value.counts.open, 1);
  // The same as when everything is waited for, and as many questions.
  reset();
  const plain = await W.readWork("ann", "account-1");
  assert.equal(T.asked.length, n);
  assert.deepEqual({ ...all, at: 0 }, { ...plain, at: 0 });
});
test("points and credits are never shown before they are read, and never change between the two views", async () => {
  for (const slow of ["profile", "board", "list", "mine"]) {
    const main = door(), bio = door();
    reset({ [slow]: main, bio });
    const { soon, whole } = W.readWorkSoon("ann", "account-1");
    let shown = false;
    soon.then(() => { shown = true; });
    await until(() => asked(slow), slow);
    await wait(SOON + 100); // (longer than the first view leaves to the other parts)
    assert.equal(shown, false, slow);
    main.open();
    const w = await soon;
    assert.ok(w[slow].ok && w.profile.value.value.points === 5 && w.bio.late);
    bio.open();
    const all = await whole();
    for (const k of ["board", "list", "mine", "subs"]) assert.deepEqual(all[k], w[k]);
    assert.deepEqual(all.profile.value.value, w.profile.value.value);
  }
});
test("the pull requests wait for the credits and the list only, on the page as in the file", async () => {
  const profile = door(), bio = door();
  reset({ profile, bio });
  const work = W.readWork("ann", "account-1");
  await until(() => asked("list") && asked("bio"), "list and bio");
  await wait(20);
  assert.equal(asked("subs"), false);
  profile.open();
  await until(() => asked("subs"), "asked while another part has not answered");
  bio.open();
  const w = await work;
  assert.ok(w.subs.ok && w.bio.ok);
});
test("a part that failed is missing, not late; with none late there is one view only", async () => {
  reset({}, ["bio", "ranks"]);
  const w = await W.readWorkSoon("ann", "account-1").soon;
  assert.deepEqual([w.bio, w.ranks, W.isLate(w)], [{ ok: false }, { ok: false }, false]);
  reset({}, ["profile", "list"]);
  const x = await W.readWorkSoon("ann", "account-1").soon;
  assert.deepEqual([x.profile, x.list, x.subs.ok, W.isLate(x)], [{ ok: false }, { ok: false }, true, false]);
});
test("the record is said to be whole only once the desk has answered, in each view on its own, when the list of everybody's proofs cannot confirm it", async () => {
  // (no session on record: whole once the desk says so; one the ledger does not have: never)
  for (const open of [0, 1]) {
    const desk = door();
    reset({ desk }, ["ranks"]);
    T.open = open;
    try {
      const { soon, whole } = W.readWorkSoon("ann", "account-1");
      const w = await soon;
      assert.deepEqual([w.desk.late, w.profile.value.complete], [true, false]);
      desk.open();
      const plain = await W.readWork("ann", "account-1"), all = await whole();
      assert.deepEqual([plain.profile.value.complete, all.profile.value.complete, w.profile.value.complete], [!open, !open, false]);
    } finally { delete T.open; }
  }
});
test("someone the desk knows nothing of still gets their points once the ledger was read whole", async () => {
  T.open = 1; // (the stub's profile has no session of its own: what the desk says does not confirm it)
  try {
    reset();
    assert.equal((await W.readWork("ann", "account-1")).profile.value.complete, true);
    reset({}, ["desk"]);
    assert.equal((await W.readWork("ann", "account-1")).profile.value.complete, true);
    // the list of everybody's proofs gives more than was read: part of it is missing
    reset(); T.also = [{ handle: "ann", points: 9, created_at: at }];
    assert.equal((await W.readWork("ann", "account-1")).profile.value.complete, false);
  } finally { delete T.open; delete T.also; }
});
test("the desk is asked once, under every spelling, also when the ranks that give one of them are late", async () => {
  const ranks = door();
  reset({ ranks });
  T.also = [{ handle: "ANN", points: 0, created_at: at }];
  try {
    const { soon, whole } = W.readWorkSoon("ann", "account-1");
    const w = await soon;
    assert.deepEqual([w.ranks.late, w.desk.late, asked("desk")], [true, true, false]);
    ranks.open();
    const all = await whole(), names = () => T.asked.filter((x) => x[0] === "desk").map((x) => x[1]);
    assert.ok(all.desk.ok && names().length === 1 && names()[0].split(",").includes("ANN"), names().join(" / "));
    const said = names()[0];
    reset();
    await W.readWork("ann", "account-1");
    assert.deepEqual(names(), [said]);
  } finally { delete T.also; }
});
test("what is asked before the session is known names nobody", async () => {
  reset();
  W.warmWork();
  await until(() => ["list", "board", "ranks", "line", "hours"].every(asked), "the shared copies");
  await wait(20);
  const kinds = new Set(T.asked.map((x) => x[0]));
  assert.ok(["list", "board", "ranks", "line", "hours"].every((k) => kinds.has(k)));
  for (const k of ["profile", "mine", "desk", "bio", "facts", "tokens", "subs", "others"]) assert.ok(!kinds.has(k), k);
  assert.equal(T.colo.size, 0);
  assert.doesNotMatch(JSON.stringify(T.asked), /ann|account-1/i);
});
test("private data reaches no shared copy: only this person's own, under a hash that names nobody", async () => {
  const bio = door();
  reset({ bio });
  const { soon, whole } = W.readWorkSoon("ann", "account-1");
  await soon; bio.open(); await whole();
  await until(() => T.kv.size >= 4 && T.colo.size >= 2, "kept");
  await wait(20);
  let own = "";
  for (const [url, r] of T.colo) {
    assert.match(decodeURIComponent(url), /\/__json_cache\/work-own:v1:[0-9a-f]{64}$/);
    own += await r.clone().text();
  }
  assert.ok(own.includes("PRIVATE-NOTE") && own.includes("PRIVATE-REASON"));
  assert.ok(T.kv.size >= 4);
  for (const [k, v] of T.kv) assert.doesNotMatch(k + v, /PRIVATE|account-1/, k);
  // Another account with the same name gets none of it.
  const before = T.colo.size;
  T.asked = [];
  await W.readWorkSoon("ann", "account-2").whole();
  assert.equal(T.asked.filter((x) => x[0] === "desk").length, 1);
  assert.ok(T.colo.size > before);
});
test("the pull request list is read once for all who ask at once, and again after a failure", async () => {
  const L = await import("../lib/submissions.ts");
  T.published = () => null; T.gets = [];
  assert.deepEqual(await Promise.all([L.getPrList(), L.getPrList(), L.getPrList()]), [null, null, null]);
  assert.equal(T.gets.length, 1);
  T.published = () => ({ at, queue: { running: 0, queued: 0, perHour: null }, prs: [{ pr: 1, id: "X", by: "ann", since: at }] }); T.gets = [];
  const [a, b, c] = await Promise.all([L.getPrList(), L.getPrList(), L.getPrList()]);
  assert.ok(a.prs.length === 1 && a === b && b === c);
  assert.equal(T.gets.length, 1);
  assert.equal(await L.getPrList(), a);
  assert.equal(T.gets.length, 1);
});
test("the page: off by default, nothing read early for a cookie this site did not sign, nobody's page before the session", async () => {
  const { accountFast } = await import("../lib/workflag.ts");
  const kept = process.env.ACCOUNT_FAST;
  for (const [v, on] of [[undefined, false], ["", false], ["0", false], ["true", false], ["1", true]]) {
    if (v === undefined) delete process.env.ACCOUNT_FAST; else process.env.ACCOUNT_FAST = v;
    assert.equal(accountFast(), on);
  }
  if (kept === undefined) delete process.env.ACCOUNT_FAST; else process.env.ACCOUNT_FAST = kept;
  const page = read("app/account/work/page.tsx"), i = (s) => { const n = page.indexOf(s); assert.ok(n > 0, s); return n; };
  assert.match(page, /if \(work && fast && await sessionIdHash\(cfg\.secret, cookie\)\) load\(\)\.then\(\(\[, w\]\) => w\.warmWork\(\)\)/);
  assert.ok(i('redirect(unread ? "/login?error=unread" : "/login")') < i("<Suspense fallback={<WorkLoading"));
  const own = page.slice(i("async function Soon("));
  assert.ok(own.indexOf('named !== "yes"') > 0 && own.indexOf('named !== "yes"') < own.indexOf("readWorkSoon(handle, account.account)"));
  // /account and the start of this page load neither the catalogue nor the reviews.
  for (const p of ["app/account/page.tsx", "app/account/work/page.tsx", "components/WorkLoading.tsx", "components/WorkAnchor.tsx"]) assert.doesNotMatch(read(p).replace(/^import type .*$/gm, ""), /^import .*(@\/lib\/work"|WorkView"|@\/lib\/catalog"|@\/lib\/outcome")/m, p);
  assert.equal(read("components/WorkLoading.tsx").match(/\d+ (points|proofs)/), null);
});
