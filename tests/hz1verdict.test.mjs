// hz1's signed verdicts: the envelope and its signature (lib/hz1verdict.ts), the ledger's rules and the per-path
// serializer in the D1 store (lib/submitstore.ts hz1*), and the route (app/api/verdict/hz1): off by default, held credit
// released once by the land audit, at-once credit recorded once per receipt.
// node --experimental-strip-types --no-warnings --test tests/hz1verdict.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { createHash } from "node:crypto";

const stubs = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }",
  "@/lib/site": 'export const REPO="o/r", SITE="https://example.test";',
  "@/data/utility.json": "export default {};",
  "@/lib/desk": `export const json=(b,status=200)=>Response.json(b,{status});
    export const guarded=f=>async r=>{try{return await f(r)}catch(e){globalThis.fixture.errors.push(e);return json({error:"desk_unavailable"},503)}};`,
  "@/lib/catalog": "export const getProblem=id=>globalThis.fixture.problems[id];",
  "@/lib/db": `const rec=(fn,a)=>{globalThis.fixture.ledger.push({fn,...a});return globalThis.fixture.ledgerAnswer?.(fn,a)??{ok:true}};
    export const verdict2=async a=>rec('verdict2',a), registerReduction=async a=>rec('register_reduction',a);
    export const logEvent=async(kind,problem,handle,detail)=>rec('log',{kind,problem,handle,detail});
    export const getStepsStrict=async()=>globalThis.fixture.steps;`,
  "@/lib/team": "export const creditCandidates=async()=>[]; export const verdict3=async a=>({ok:true});",
  "@/lib/deskoffline": "export const dbDown=()=>false;",
  "@/lib/submitenv": "export const submitStore=()=>globalThis.fixture.store;",
  "@/lib/ghoidc": "export const verifyWorkflowTokenFor=async(t,f)=>t==='audit-token'&&f==='land-audit.yml'?{}:null;",
};
registerHooks({
  resolve(s, c, next) {
    if (s in stubs) return { url: "stub:" + s, format: "module", shortCircuit: true };
    if (s.startsWith("@/")) return next(new URL("../" + s.slice(2) + ".ts", import.meta.url).href, c);
    return next(s, c);
  },
  load(u, c, next) { return u.startsWith("stub:") ? { format: "module", source: stubs[u.slice(5)], shortCircuit: true } : next(u, c); },
});

const { verifyHz1, parseHz1Keys, parseHz1Envs, decideHz1, HZ1_DOMAIN, AUDIT_HOLD_DUE } = await import("../lib/hz1verdict.ts");
const { D1SubmitStore } = await import("../lib/submitstore.ts");
const { isShorter, normLen } = await import("../lib/mainindex.ts");
const { POST } = await import("../app/api/verdict/hz1/route.ts");

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: store tests skipped */ }
const noSqlite = !sqlite && "node:sqlite unavailable";

// --- keys, envelopes --------------------------------------------------------------------------------------------------
const b64u = (b) => Buffer.from(b).toString("base64url");
async function keypair() {
  const k = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  return { priv: k.privateKey, pub: b64u(new Uint8Array(await crypto.subtle.exportKey("raw", k.publicKey))) };
}
const K1 = await keypair(), K2 = await keypair(), EVIL = await keypair();
const ENV = { lean: "leanprover/lean4:v4.21.0", mathlib: "a".repeat(40), image: "sha256:" + "b".repeat(64), check: "c".repeat(64) };
const KEYS_JSON = JSON.stringify({
  "hz1-a": { key: K1.pub, nbf: "2026-01-01T00:00:00Z", exp: "2027-12-31T00:00:00Z" },
  "hz1-old": { key: K2.pub, nbf: "2025-01-01T00:00:00Z", exp: "2026-06-01T00:00:00Z" },
  "hz1-revoked": { key: K2.pub, nbf: "2026-01-01T00:00:00Z", exp: "2027-12-31T00:00:00Z", revoked: true },
});
const ENVS_JSON = JSON.stringify([ENV]);
const sha256 = (s) => createHash("sha256").update(s).digest("hex");
const gitBlob = (s) => createHash("sha1").update(`blob ${Buffer.byteLength(s)}\0`).update(s).digest("hex");
const iso = (t = Date.now()) => new Date(t).toISOString();
function payload(seq, path, content, over = {}) {
  return { v: 1, typ: "oma.hz1.verdict", kid: "hz1-a", job: `job-${seq}`, receipt: seq, path, sha256: sha256(content), git_blob: gitBlob(content),
    main: "d".repeat(40), env: ENV, verdict: "accepted", started_at: iso(Date.now() - 2000), finished_at: iso(Date.now() - 1000), elapsed_ms: 1000,
    queue_ms: 5, issued_at: iso(), nonce: "0123456789abcdef", ...over };
}
async function envelope(p, { key = K1.priv, kid = p.kid, tamper = false } = {}) {
  const pl = b64u(Buffer.from(JSON.stringify(p)));
  const sig = new Uint8Array(await crypto.subtle.sign({ name: "Ed25519" }, key, new TextEncoder().encode(`${HZ1_DOMAIN}.${pl}`)));
  return { kid, payload: tamper ? b64u(Buffer.from(JSON.stringify({ ...p, receipt: p.receipt + 1 }))) : pl, sig: b64u(sig) };
}

test("the envelope: a valid signature by a pinned key in its window verifies; everything else is refused", async () => {
  const keys = await parseHz1Keys(KEYS_JSON), envs = parseHz1Envs(ENVS_JSON), now = Date.now();
  assert.equal(keys.size, 3);
  const p = payload(7, "proofs/A.lean", "x");
  const ok = await verifyHz1(await envelope(p), keys, envs, now);
  assert.equal(ok.kid, "hz1-a");
  assert.equal(ok.payload.receipt, 7);
  assert.equal(ok.digest, sha256(Buffer.from(JSON.stringify(p))), "the digest is of the signed payload bytes");
  const err = async (e, ks = keys, es = envs) => (await verifyHz1(e, ks, es, now)).error;
  assert.equal(await err(await envelope(p, { tamper: true })), "bad_signature", "payload changed after signing");
  assert.equal(await err(await envelope(p, { key: EVIL.priv })), "bad_signature", "signed by a key not configured");
  assert.equal(await err(await envelope({ ...p, kid: "nope" })), "unknown_key");
  assert.equal(await err(await envelope({ ...p, kid: "hz1-revoked" }, { key: K2.priv })), "revoked_key");
  assert.equal(await err(await envelope({ ...p, kid: "hz1-old" }, { key: K2.priv })), "outside_key_window", "a retired key's new verdicts");
  assert.equal(await err(await envelope({ ...p, kid: "hz1-old" }, { key: K1.priv, kid: "hz1-a" })), "kid_mismatch");
  assert.equal(await err(await envelope({ ...p, issued_at: iso(now + 3600_000) })), "issued_in_future");
  assert.equal(await err(await envelope({ ...p, issued_at: iso(now - 8 * 86400_000) })), "too_old");
  assert.equal(await err(await envelope({ ...p, env: { ...ENV, lean: "leanprover/lean4:v4.0.0" } })), "env_not_pinned");
  assert.equal(await err(await envelope(p), keys, []), "env_not_pinned", "no pinned environment: every verdict refused");
  assert.equal(await err(await envelope({ ...p, sha256: "zz" })), "bad_payload");
  assert.equal(await err(await envelope({ ...p, path: "../etc/passwd" })), "bad_payload");
  assert.equal(await err(await envelope({ ...p, verdict: "maybe" })), "bad_payload");
  assert.equal(await err({ kid: "hz1-a", payload: "!!", sig: "x" }), "bad_envelope");
  assert.equal(await err(null), "bad_envelope");
  // a key entry that does not parse is left out, never the whole set; garbage config: no keys at all
  assert.equal((await parseHz1Keys(JSON.stringify({ a: { key: "short", nbf: iso(), exp: iso() }, "hz1-a": JSON.parse(KEYS_JSON)["hz1-a"] }))).size, 1);
  assert.equal((await parseHz1Keys("not json")).size, 0);
  assert.deepEqual(parseHz1Envs("[{}]"), []);
});

test("the ledger's rules (decideHz1): order, duplicates, shortest proof, prerequisite", () => {
  const p = { receipt: 5, path: "proofs/A.lean", sha256: "1".repeat(64), git_blob: "2".repeat(40) };
  const base = { receipt: { state: "claimed", path: p.path, sha256: p.sha256, gitBlob: p.git_blob }, accepted: null, earlierUndecided: false,
    takenBy: 5, head: null, main: null, prereqPresent: true };
  const d = (o, len = 100) => decideHz1({ ...base, ...o }, p, "f".repeat(64), len, isShorter);
  assert.deepEqual(d({}), { kind: "accept", replacing: false, expectHead: null });
  assert.equal(d({ receipt: null }).error, "no_such_receipt");
  assert.equal(d({ receipt: { ...base.receipt, sha256: "3".repeat(64) } }).error, "receipt_mismatch");
  assert.equal(d({ accepted: { digest: "f".repeat(64) } }).kind, "replay");
  assert.equal(d({ accepted: { digest: "e".repeat(64) } }).error, "other_verdict_recorded");
  assert.equal(d({ receipt: { ...base.receipt, state: "queued" } }).error, "not_claimed");
  assert.equal(d({ receipt: { ...base.receipt, state: "landed" } }).error, "already_decided");
  assert.equal(d({ earlierUndecided: true }).error, "wait_earlier_filing");
  assert.equal(d({ takenBy: 3 }).error, "duplicate");
  assert.equal(d({ main: { blob: p.git_blob, normLen: 100 } }).error, "duplicate");
  assert.equal(d({ head: { seq: 2, sha256: "9".repeat(64), normLen: 100 } }, 99).error, "not_shorter");
  assert.deepEqual(d({ head: { seq: 2, sha256: "9".repeat(64), normLen: 200 } }, 100), { kind: "accept", replacing: true, expectHead: 2 });
  assert.equal(d({ head: { seq: 2, sha256: "9".repeat(64), normLen: 200 }, main: { blob: "8".repeat(40), normLen: 110 } }, 100).error, "not_shorter",
    "the shorter of main's and the head's is the one to beat");
  assert.equal(d({ main: { blob: "8".repeat(40), normLen: null } }).error, "length_unknown");
  assert.equal(d({ prereqPresent: false }).error, "wait_prerequisite");
  const st = { ...p, path: "statements/A.lean" };
  assert.equal(decideHz1({ ...base, receipt: { ...base.receipt, path: st.path }, main: { blob: "8".repeat(40), normLen: 5 } }, st, "f".repeat(64), 1, isShorter).error,
    "already_on_main", "a statement or reduction: the first one stays");
});

// --- the D1 store ---------------------------------------------------------------------------------------------------
function d1(db) {
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : withMeta(db.prepare(sql).run(...args))),
  });
  return {
    prepare: (sql) => mk(sql, []),
    async batch(stmts) {
      db.exec("BEGIN");
      try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; }
    },
  };
}
async function newStore() {
  const db = new sqlite.DatabaseSync(":memory:");
  const store = new D1SubmitStore(d1(db));
  await store.init();
  db.prepare("INSERT INTO main_sync (k, commit_sha, synced_at, load_gen) VALUES (1, ?, ?, 1)").run("d".repeat(40), iso());
  return { db, store };
}
function addReceipt(db, seq, path, content, { handle = "alice", state = "claimed", at = iso(Date.now() - (1000 - seq) * 1000) } = {}) {
  const sha = sha256(content), blob = gitBlob(content), sub = `sub-${seq}`;
  db.prepare(`INSERT INTO sub_submissions (id, handle, received_at, agent, model, manifest, signature, key_type, files, accepted, state, rejected)
              VALUES (?, ?, ?, 'test-agent', 'test-model', '', '', 'ed25519', 1, 1, 'live', '')`).run(sub, handle, at);
  db.prepare(`INSERT INTO sub_receipts (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
              VALUES (?, ?, ?, ?, ?, ?, ?, '', '', ?)`).run(seq, at, handle, path, blob, sha, sub, `e${seq}`);
  db.prepare("INSERT OR IGNORE INTO sub_blobs (sha256, git_blob, size, content) VALUES (?, ?, ?, ?)").run(sha, blob, Buffer.byteLength(content), content);
  db.prepare("INSERT INTO sub_queue (seq, submission, state, claim, claim_until, updated_at) VALUES (?, ?, ?, ?, ?, ?)")
    .run(seq, sub, state, state === "claimed" ? "claimaaaaaa" : null, state === "claimed" ? iso(Date.now() + 3600_000) : null, at);
  db.prepare("INSERT OR IGNORE INTO sub_taken (sha256, path, seq, handle) VALUES (?, ?, ?, ?)").run(sha, path, seq, handle);
}
// one verdict through the store as the route drives it (read, decide, write; again on a conflict)
async function accept(store, seq, path, content, prereq = null, digest = sha256(`v${seq}`)) {
  const p = { receipt: seq, path, sha256: sha256(content), git_blob: gitBlob(content) };
  for (let i = 0; i < 3; i++) {
    const d = decideHz1(await store.hz1Read(seq, path, p.sha256, prereq), p, digest, normLen(content), isShorter);
    if (d.kind !== "accept") {
      if (d.kind === "reject") await store.hz1Reject(seq, d.reason, new Date());
      return d;
    }
    const r = await store.hz1Accept({ seq, path, sha256: p.sha256, normLen: normLen(content), prereq, kind: d.replacing ? "shorter" : "added", kid: "hz1-a",
      digest, main: "d".repeat(40), env: "{}", job: "j", timings: "{}", expectHead: d.expectHead, credit: "held", due: AUDIT_HOLD_DUE }, new Date());
    if (r === "ok") return d;
  }
  return { kind: "conflict" };
}
const state = (db, seq) => ({ ...db.prepare("SELECT state, credit, credit_due FROM sub_queue WHERE seq = ?").get(seq) });
const LONG = "theorem OMA.proof : True := by\n" + "  first | trivial | trivial | trivial | trivial\n".repeat(6);

test("the store: nothing of hz1 is created until it is used (switch off: the schema is unchanged)", { skip: noSqlite }, async () => {
  const { db } = await newStore();
  const t = db.prepare("SELECT name FROM sqlite_master WHERE name IN ('sub_accepted', 'sub_path_head')").all();
  assert.deepEqual(t, []);
});

test("the store: filing order per path, the first accepted, shorter replacements, duplicates", { skip: noSqlite }, async () => {
  const { db, store } = await newStore();
  addReceipt(db, 1, "proofs/A.lean", LONG);
  addReceipt(db, 2, "proofs/A.lean", "theorem OMA.proof : True := trivial\n", { handle: "bob" });
  addReceipt(db, 3, "proofs/A.lean", LONG + "-- same proof, other bytes\n", { handle: "carol" });
  // bob's verdict comes first: it waits for alice's earlier filing on the same path
  assert.equal((await accept(store, 2, "proofs/A.lean", "theorem OMA.proof : True := trivial\n")).error, "wait_earlier_filing");
  assert.equal(state(db, 2).state, "claimed");
  assert.deepEqual(await accept(store, 1, "proofs/A.lean", LONG), { kind: "accept", replacing: false, expectHead: null });
  assert.deepEqual(state(db, 1), { state: "accepted", credit: "held", credit_due: AUDIT_HOLD_DUE });
  // bob's is much shorter: a replacement, the head moves to it
  assert.deepEqual(await accept(store, 2, "proofs/A.lean", "theorem OMA.proof : True := trivial\n"), { kind: "accept", replacing: true, expectHead: 1 });
  assert.equal(db.prepare("SELECT seq FROM sub_path_head WHERE path = 'proofs/A.lean'").get().seq, 2);
  assert.equal(db.prepare("SELECT kind FROM sub_accepted WHERE seq = 2").get().kind, "shorter");
  // carol's is not shorter than the head: rejected with the reason, its claim on the bytes given up
  const c = await accept(store, 3, "proofs/A.lean", LONG + "-- same proof, other bytes\n");
  assert.equal(c.error, "not_shorter");
  assert.equal(state(db, 3).state, "rejected");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_taken WHERE seq = 3").get().n, 0);
  // the same bytes again at the path, later: a duplicate
  addReceipt(db, 4, "proofs/A.lean", LONG, { handle: "dave" });
  assert.equal((await accept(store, 4, "proofs/A.lean", LONG)).error, "duplicate");
  // a queued (unclaimed) receipt is never accepted: the claim's own order checks run first
  addReceipt(db, 5, "proofs/B.lean", LONG, { state: "queued" });
  assert.equal((await accept(store, 5, "proofs/B.lean", LONG)).error, "not_claimed");
});

test("the store: prerequisites, on main or accepted", { skip: noSqlite }, async () => {
  const { db, store } = await newStore();
  addReceipt(db, 1, "statements/S.lean", "def S := True\n");
  addReceipt(db, 2, "proofs/S.lean", LONG);
  addReceipt(db, 3, "proofs/T.lean", LONG + "\n");
  assert.equal((await accept(store, 2, "proofs/S.lean", LONG, "statements/S.lean")).error, "wait_prerequisite");
  assert.equal((await accept(store, 1, "statements/S.lean", "def S := True\n")).kind, "accept");
  assert.equal((await accept(store, 2, "proofs/S.lean", LONG, "statements/S.lean")).kind, "accept", "the accepted statement counts");
  assert.equal((await accept(store, 3, "proofs/T.lean", LONG + "\n", "statements/T.lean")).error, "wait_prerequisite");
  db.prepare("INSERT INTO main_files (path, blob, norm_len, load_gen) VALUES ('statements/T.lean', ?, NULL, 1)").run("e".repeat(40));
  assert.equal((await accept(store, 3, "proofs/T.lean", LONG + "\n", "statements/T.lean")).kind, "accept", "the statement on main counts");
  // main's copy of a proof: the one to beat
  addReceipt(db, 4, "proofs/M.lean", LONG);
  db.prepare("INSERT INTO main_files (path, blob, norm_len, load_gen) VALUES ('proofs/M.lean', ?, 10, 1)").run("e".repeat(40));
  assert.equal((await accept(store, 4, "proofs/M.lean", LONG)).error, "not_shorter");
});

test("the store: one serializer per path (a stale head writes nothing), a recorded verdict is never replaced", { skip: noSqlite }, async () => {
  const { db, store } = await newStore();
  addReceipt(db, 1, "proofs/A.lean", LONG);
  addReceipt(db, 2, "proofs/A.lean", "theorem OMA.proof : True := trivial\n");
  const input = (seq, content, expectHead) => ({ seq, path: "proofs/A.lean", sha256: sha256(content), normLen: normLen(content), prereq: null, kind: "added",
    kid: "hz1-a", digest: sha256(`v${seq}`), main: "d".repeat(40), env: "{}", job: "j", timings: "{}", expectHead, credit: "held", due: AUDIT_HOLD_DUE });
  assert.equal(await store.hz1Accept(input(1, LONG, null), new Date()), "ok");
  // a second writer that read the path before the first one's write: refused whole, nothing written
  assert.equal(await store.hz1Accept(input(2, "theorem OMA.proof : True := trivial\n", null), new Date()), "conflict");
  assert.equal(state(db, 2).state, "claimed");
  assert.equal(db.prepare("SELECT COUNT(*) AS n FROM sub_accepted").get().n, 1);
  assert.equal(db.prepare("SELECT seq FROM sub_path_head").get().seq, 1);
  // the same receipt again (another verdict for it): never a second row
  assert.equal(await store.hz1Accept(input(1, LONG, 1), new Date()), "conflict");
  const r = await store.hz1Read(1, "proofs/A.lean", sha256(LONG), null);
  assert.equal(decideHz1(r, { receipt: 1, path: "proofs/A.lean", sha256: sha256(LONG), git_blob: gitBlob(LONG) }, sha256("v1"), 1, isShorter).kind, "replay");
  assert.equal(decideHz1(r, { receipt: 1, path: "proofs/A.lean", sha256: sha256(LONG), git_blob: gitBlob(LONG) }, sha256("other"), 1, isShorter).error, "other_verdict_recorded");
  // concurrent acceptances on DIFFERENT paths never block each other
  addReceipt(db, 3, "proofs/B.lean", LONG); addReceipt(db, 4, "proofs/C.lean", LONG);
  const [b, c] = await Promise.all([accept(store, 3, "proofs/B.lean", LONG), accept(store, 4, "proofs/C.lean", LONG)]);
  assert.equal(b.kind, "accept"); assert.equal(c.kind, "accept");
});

test("the store: the audit's word once, held credit never swept, the mirror keeps the credit", { skip: noSqlite }, async () => {
  const { db, store } = await newStore();
  addReceipt(db, 1, "proofs/A.lean", LONG); addReceipt(db, 2, "proofs/B.lean", LONG);
  await accept(store, 1, "proofs/A.lean", LONG); await accept(store, 2, "proofs/B.lean", LONG);
  // held for the audit: the owed() sweep (the existing credit path) never picks them up, landed or not
  assert.deepEqual(await store.owed(new Date(Date.now() + 365 * 86400_000), 10), []);
  assert.equal(await store.mirrorAccepted([{ seq: 1, sha: "f".repeat(40) }, { seq: 9, sha: "f".repeat(40) }], new Date()), 1);
  assert.deepEqual(state(db, 1), { state: "landed", credit: "held", credit_due: AUDIT_HOLD_DUE });
  assert.deepEqual(await store.owed(new Date(Date.now() + 365 * 86400_000), 10), []);
  assert.deepEqual(await store.hz1CreditDue(false, 10), []);
  const out = await store.hz1Audit([{ seq: 1, digest: sha256("v1"), outcome: "passed" }, { seq: 2, digest: sha256("v2"), outcome: "mismatch" },
    { seq: 2, digest: sha256("forged"), outcome: "passed" }], new Date());
  assert.deepEqual(out.map((x) => [x.seq, x.found, x.audit]), [[1, true, "passed"], [2, true, "mismatch"], [2, false, null]]);
  // the word is final: a mismatch is never turned into a pass
  await store.hz1Audit([{ seq: 2, digest: sha256("v2"), outcome: "passed" }], new Date());
  assert.equal(db.prepare("SELECT audit FROM sub_accepted WHERE seq = 2").get().audit, "mismatch");
  assert.deepEqual(await store.hz1CreditDue(false, 10), [1]);
  assert.deepEqual(await store.hz1CreditDue(true, 10), [1], "at once: every credit but a mismatch's");
  assert.equal(await store.hz1Credited(1, "ok", new Date()), true);
  assert.equal(await store.hz1Credited(1, "refused", new Date()), false, "an 'ok' credit is never changed");
  assert.deepEqual(await store.hz1CreditDue(false, 10), []);
});

// --- the route ----------------------------------------------------------------------------------------------------
async function routeFixture({ mode = "held", on = "1" } = {}) {
  const { db, store } = await newStore();
  process.env.OMA_HZ1_VERDICT = on;
  process.env.OMA_HZ1_CREDIT = mode;
  process.env.OMA_HZ1_KEYS = KEYS_JSON;
  process.env.OMA_HZ1_ENVS = ENVS_JSON;
  globalThis.fixture = { store, problems: { A: { id: "A", kind: "open", difficulty: 5 }, B: { id: "B", kind: "open", difficulty: 5 } }, steps: [], ledger: [], errors: [] };
  return { db, store };
}
async function send(body) {
  const r = await POST(new Request("https://example.test/api/verdict/hz1", { method: "POST", body: JSON.stringify(body) }));
  return { status: r.status, ...(await r.json()) };
}

test("the route: off by default, nothing read or written", { skip: noSqlite }, async () => {
  const { db } = await routeFixture({ on: "0" });
  addReceipt(db, 1, "proofs/A.lean", LONG);
  const r = await send({ verdicts: [await envelope(payload(1, "proofs/A.lean", LONG))] });
  assert.equal(r.status, 503);
  assert.equal(r.error, "hz1_verdicts_off");
  assert.deepEqual(db.prepare("SELECT name FROM sqlite_master WHERE name = 'sub_accepted'").all(), []);
  assert.equal(state(db, 1).state, "claimed");
  delete process.env.OMA_HZ1_VERDICT;
  assert.equal((await send({ verdicts: [] })).error, "hz1_verdicts_off", "unset is off");
});

test("the route, held: accepted at once, credited once when the land audit passes, never on a mismatch", { skip: noSqlite }, async () => {
  const { db } = await routeFixture();
  addReceipt(db, 1, "proofs/A.lean", LONG); addReceipt(db, 2, "proofs/B.lean", LONG, { handle: "bob" });
  const e1 = await envelope(payload(1, "proofs/A.lean", LONG)), e2 = await envelope(payload(2, "proofs/B.lean", LONG));
  const forged = await envelope(payload(2, "proofs/B.lean", LONG), { key: EVIL.priv });
  const r = await send({ verdicts: [forged, e1, e2] });
  assert.equal(r.status, 200);
  assert.equal(r.results[0].error, "bad_signature");
  assert.deepEqual([r.results[1].accepted, r.results[1].credit, r.results[2].credit], [true, "held", "held"]);
  assert.equal(globalThis.fixture.ledger.length, 0, "nothing credited before the audit");
  // anyone may relay a verdict again: the same verdict is a replay, nothing changes
  assert.equal((await send({ verdicts: [e1] })).results[0].replay, true);
  const d1 = r.results[1].digest, d2 = r.results[2].digest;
  assert.equal((await send({ action: "audit", oidc: "batch-token", results: [{ seq: 1, digest: d1, outcome: "passed" }] })).status, 401);
  const a = await send({ action: "audit", oidc: "audit-token", results: [{ seq: 1, digest: d1, outcome: "passed" }, { seq: 2, digest: d2, outcome: "mismatch" }] });
  assert.deepEqual(a.results.map((x) => [x.seq, x.audit, x.credit]), [[1, "passed", "ok"], [2, "mismatch", "held"]]);
  assert.equal(globalThis.fixture.ledger.length, 1);
  const w = globalThis.fixture.ledger[0];
  assert.deepEqual([w.fn, w.problem, w.handle, w.pr, w.verdict], ["verdict2", "A", "alice", "https://example.test/r/1#proofs/A.lean", "accepted"]);
  // the same audit again, a retry, a relayed verdict: no second credit
  await send({ action: "audit", oidc: "audit-token", results: [{ seq: 1, digest: d1, outcome: "passed" }, { seq: 2, digest: d2, outcome: "passed" }] });
  await send({ action: "retry_credits", oidc: "audit-token" });
  await send({ verdicts: [e1, e2] });
  assert.equal(globalThis.fixture.ledger.length, 1, "one credit per receipt; the mismatch never credited");
  assert.equal(state(db, 2).credit, "held");
});

test("the route, at once: credited once per receipt; a ledger failure is retried, never lost", { skip: noSqlite }, async () => {
  const { db } = await routeFixture({ mode: "at_once" });
  addReceipt(db, 1, "proofs/A.lean", LONG); addReceipt(db, 2, "proofs/B.lean", LONG);
  globalThis.fixture.ledgerAnswer = (fn, a) => (a.problem === "B" ? { error: "desk_busy" } : undefined);
  const e1 = await envelope(payload(1, "proofs/A.lean", LONG)), e2 = await envelope(payload(2, "proofs/B.lean", LONG));
  const r = await send({ verdicts: [e1, e2] });
  assert.deepEqual(r.results.map((x) => x.credit), ["ok", "owed"]);
  assert.equal(r.results[1].retry, true);
  await send({ verdicts: [e1] });
  assert.equal(globalThis.fixture.ledger.filter((w) => w.problem === "A").length, 1);
  globalThis.fixture.ledgerAnswer = undefined;
  const t = await send({ action: "retry_credits", oidc: "audit-token" });
  assert.deepEqual(t.results, [{ seq: 2, credit: "ok" }]);
  assert.deepEqual((await send({ action: "retry_credits", oidc: "audit-token" })).results, []);
  // a mismatch after an at-once credit: reported, the points stay (nothing removes them)
  const a = await send({ action: "audit", oidc: "audit-token", results: [{ seq: 1, digest: r.results[0].digest, outcome: "mismatch" }] });
  assert.deepEqual([a.results[0].audit, a.results[0].credit], ["mismatch", "ok"]);
  assert.equal(globalThis.fixture.ledger.filter((w) => w.fn !== "verdict2").length, 0, "no reversal written");
  assert.equal(state(db, 1).credit, "ok");
});

test("the route: rules and bindings refuse what the signature alone cannot vouch for", { skip: noSqlite }, async () => {
  const { db } = await routeFixture();
  addReceipt(db, 1, "proofs/A.lean", LONG);
  addReceipt(db, 2, "proofs/X.lean", LONG);   // not a catalogue problem: its statement must be on main or accepted
  // a verdict for other bytes than the receipt's: refused, nothing written
  const other = await send({ verdicts: [await envelope(payload(1, "proofs/A.lean", LONG + " "))] });
  assert.equal(other.results[0].error, "receipt_mismatch");
  assert.equal(state(db, 1).state, "claimed");
  assert.equal((await send({ verdicts: [await envelope(payload(9, "proofs/A.lean", LONG))] })).results[0].error, "no_such_receipt");
  const pre = await send({ verdicts: [await envelope(payload(2, "proofs/X.lean", LONG))] });
  assert.deepEqual([pre.results[0].error, pre.results[0].retry], ["wait_prerequisite", true]);
  const rej = await send({ verdicts: [await envelope(payload(1, "proofs/A.lean", LONG, { verdict: "rejected", reason: "error" }))] });
  assert.deepEqual([rej.results[0].ok, rej.results[0].recorded], [true, false]);
  assert.equal(state(db, 1).state, "claimed", "a signed rejection changes nothing here");
  assert.equal((await send({ verdicts: Array(201).fill({}) })).status, 400);
  assert.deepEqual(globalThis.fixture.errors, []);
});
