// The merged file a credit needs (lib/mergedsource.ts): GitHub's copy at the merge commit when GitHub answers, else the
// trusted credit workflow's copy, only when it hashes to the git blob id sent with it. No network, no database.
// Run: node --experimental-strip-types --test tests/mergedsource.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { registerHooks } from "node:module";

// lib/mergedsource.ts shares its KV reads and writes through lib/edgecache.ts joinFlight (round 2).
registerHooks({
  resolve(specifier, context, next) {
    if (specifier === "cloudflare:workers") return { url: "stub:cloudflare-workers", shortCircuit: true, format: "module" };
    if (specifier.startsWith("@/")) return next(new globalThis.URL("../" + specifier.slice(2) + ".ts", import.meta.url).href, context);
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url === "stub:cloudflare-workers") return { format: "module", source: "export const env = {}; export function waitUntil(p) { p.catch(() => {}); }", shortCircuit: true };
    return next(url, context);
  },
});
const { gitBlobSha, claimedSource, mergedSource, kvSourceTrust, d1TrustRecord, TRUST_OFF_KEY, AUDIT_ONE_IN, TRIP_WRITE_TRIES,
  TRUST_WAIT_MS } = await import("../lib/mergedsource.ts");

const hashObject = (text) => execFileSync("git", ["hash-object", "--stdin"], { input: text }).toString().trim();
const URL = "https://raw.githubusercontent.com/o/r/" + "a".repeat(40) + "/reductions/X.R1.lean";
const SRC = "theorem OMA.h1 : 1 + 1 = 2 := rfl\n-- ℕ, ≠ and a tab\there\n";

test("gitBlobSha is git's blob id (UTF-8 bytes, no trailing newline added)", async () => {
  for (const text of [SRC, "", "no newline at the end", "crlf\r\nline\r\n"]) assert.equal(await gitBlobSha(text), hashObject(text));
});

test("claimedSource: only a string that hashes to the blob id sent with it", async () => {
  const blob = hashObject(SRC);
  assert.deepEqual(await claimedSource({ source: SRC, sourceBlob: blob }), { source: SRC, blob });
  assert.equal(await claimedSource({ source: SRC + " ", sourceBlob: blob }), null);
  assert.equal(await claimedSource({ source: SRC, sourceBlob: blob.toUpperCase() }), null);
  assert.equal(await claimedSource({ source: SRC }), null);
  assert.equal(await claimedSource({ source: 1, sourceBlob: blob }), null);
  assert.equal(await claimedSource({}), null);
  assert.equal(await claimedSource(null), null);
});

const answer = (status, body = "") => async () => new Response(status === 200 ? body : "busy", { status });

test("mergedSource: GitHub's copy when it answers, and it wins over a different payload copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  assert.deepEqual(await mergedSource(URL, null, answer(200, "from github")), { ok: true, src: "from github", from: "github" });
  const errors = [];
  const original = console.error;
  console.error = (...a) => errors.push(a.join(" "));
  try {
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, "tampered")), { ok: true, src: "tampered", from: "github" });
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC)), { ok: true, src: SRC, from: "github" });
  } finally {
    console.error = original;
  }
  assert.equal(errors.length, 1);
});

test("mergedSource: GitHub refusing (429, 404 before the CDN has the commit, 5xx) or failing falls back to the payload copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  for (const status of [429, 404, 502]) {
    assert.deepEqual(await mergedSource(URL, claimed, answer(status)), { ok: true, src: SRC, from: "payload" });
    // Without one, the status for the retryable 503 github_unavailable, as before.
    assert.deepEqual(await mergedSource(URL, null, answer(status)), { ok: false, status });
  }
  const broken = async () => { throw new TypeError("network"); };
  assert.deepEqual(await mergedSource(URL, claimed, broken), { ok: true, src: SRC, from: "payload" });
  assert.deepEqual(await mergedSource(URL, null, broken), { ok: false, status: 0 });
});

test("mergedSource: a hanging GitHub is cut short when the payload has a copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const seen = [];
  const hang = (url, init) => new Promise((_, reject) => {
    seen.push(init.cache);
    init.signal.addEventListener("abort", () => reject(init.signal.reason));
  });
  const started = Date.now();
  const keep = setInterval(() => {}, 1000); // AbortSignal.timeout's timer does not hold Node's event loop open
  try {
    assert.deepEqual(await mergedSource(URL, claimed, hang), { ok: true, src: SRC, from: "payload" });
  } finally {
    clearInterval(keep);
  }
  const took = Date.now() - started;
  assert.ok(took >= 2500 && took < 6000, `took ${took} ms`);
  assert.deepEqual(seen, ["no-store"]);
});

// Phase C1b: OMA_MERGED_SOURCE_TRUST. An authenticated copy stands for GitHub's except in a 1% audit; an audit that
// finds a different copy turns the trust off (KV key) and alerts.
function memoryKV(values = {}) {
  const kv = { values: { ...values }, reads: 0, puts: [], broken: false,
    async get(k) { kv.reads++; if (kv.broken) throw new Error("kv down"); return k in kv.values ? kv.values[k] : null; },
    async put(k, v) { kv.puts.push([k, v]); kv.values[k] = v; } };
  return kv;
}
const never = async () => { throw new Error("GitHub must not be read"); };
async function quiet(fn) {
  const errors = [];
  const original = console.error;
  console.error = (...a) => errors.push(a.join(" "));
  try { return [await fn(), errors]; } finally { console.error = original; }
}

test("trust: off unless the switch is 1, and then exactly today's reads (a mismatch alerts nothing, stores nothing)", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  for (const value of [undefined, "", "0", "true", 1.5]) {
    const kv = memoryKV();
    const trust = kvSourceTrust(() => kv, value, () => 0.5);
    assert.equal(await trust.on(), false);
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), trust), { ok: true, src: SRC, from: "github" });
    const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "tampered"), trust));
    assert.deepEqual(got, { ok: true, src: "tampered", from: "github" });
    assert.equal(errors.length, 1);                       // today's log line only, no ALERT
    assert.ok(!errors[0].includes("ALERT"));
    assert.deepEqual(kv.puts, []);
    assert.equal(kv.reads, 0);
    assert.deepEqual(await mergedSource(URL, claimed, answer(429), trust), { ok: true, src: SRC, from: "payload" });
  }
});

test("trust: on, an authenticated copy is used without reading GitHub; no copy reads GitHub as before", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const trust = kvSourceTrust(() => memoryKV(), "1", () => 0.5);
  assert.deepEqual(await mergedSource(URL, claimed, never, trust), { ok: true, src: SRC, from: "trusted" });
  assert.deepEqual(await mergedSource(URL, null, answer(200, "gh"), trust), { ok: true, src: "gh", from: "github" });
  assert.deepEqual(await mergedSource(URL, null, answer(429), trust), { ok: false, status: 429 });
  // the route passes no trust for a caller without a verified workflow token (a maintainer's copy)
  assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), null), { ok: true, src: SRC, from: "github" });
});

test("trust: one credit in 100 is audited against GitHub", async () => {
  assert.equal(AUDIT_ONE_IN, 100);
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  let n = 0;
  const trust = kvSourceTrust(() => memoryKV(), "1", () => ((n++ * 37) % 1000) / 1000);
  const from = { trusted: 0, github: 0 };
  for (let i = 0; i < 1000; i++) from[(await mergedSource(URL, claimed, github, trust)).from]++;
  assert.equal(reads, 10);
  assert.deepEqual(from, { trusted: 990, github: 10 });
  // an audit GitHub does not answer decides nothing: the authenticated copy, the trust stays on
  const audited = kvSourceTrust(() => memoryKV(), "1", () => 0);
  assert.deepEqual(await mergedSource(URL, claimed, answer(503), audited), { ok: true, src: SRC, from: "payload" });
  assert.equal(await audited.on(), true);
});

test("trust: an audit mismatch turns the trust off for good, alerts, and that credit uses GitHub's copy", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  let audit = true;
  const trust = kvSourceTrust(() => kv, "1", () => (audit ? 0 : 0.5));
  const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
  assert.deepEqual(got, { ok: true, src: "github's copy", from: "github" });
  assert.ok(errors.some((e) => e.startsWith("ALERT merged-source trust turned off")));
  assert.equal(kv.puts.length, 1);
  assert.equal(kv.puts[0][0], TRUST_OFF_KEY);
  const stored = JSON.parse(kv.puts[0][1]);
  assert.equal(stored.off, true);
  assert.equal(stored.claimedBlob, hashObject(SRC));
  assert.equal(stored.githubBlob, hashObject("github's copy"));
  audit = false;
  assert.equal(await trust.on(), false);
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  assert.deepEqual(await mergedSource(URL, claimed, github, trust), { ok: true, src: SRC, from: "github" });
  assert.equal(reads, 1);
  // another isolate reads the stored key: off there too
  const other = kvSourceTrust(() => kv, "1", () => 0.5);
  assert.equal(await other.on(), false);
  assert.deepEqual(await mergedSource(URL, claimed, github, other), { ok: true, src: SRC, from: "github" });
  // a KV write that fails still turns this isolate off
  const failing = memoryKV();
  failing.put = async () => { throw new Error("kv down"); };
  let at = 0;
  const isolate = kvSourceTrust(() => failing, "1", () => 0, () => at, { sleep: async () => {} });
  const [, failed] = await quiet(() => mergedSource(URL, claimed, answer(200, "x"), isolate));
  at = 61_000;
  const [stillOff, again] = await quiet(() => isolate.on());   // a later read tries the write again (and alerts)
  assert.equal(stillOff, false);
  assert.ok(again.every((e) => e.startsWith("ALERT")) && again.length > 0);
  assert.ok(failed.some((e) => e.includes("could not be stored")));
});

test("trust: KV unreadable or missing means not trusted; a read serves a minute", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const down = memoryKV();
  down.broken = true;
  const trust = kvSourceTrust(() => down, "1", () => 0.5);
  assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), trust), { ok: true, src: SRC, from: "github" });
  assert.equal(await kvSourceTrust(() => null, "1").on(), false);
  let clock = 0;
  const kv = memoryKV();
  const cached = kvSourceTrust(() => kv, "1", () => 0.5, () => clock);
  assert.equal(await cached.on(), true);
  assert.equal(await cached.on(), true);
  assert.equal(kv.reads, 1);
  kv.values[TRUST_OFF_KEY] = '{"off":true}';   // an operator (or another isolate's audit) turns it off
  clock = 59_000;
  assert.equal(await cached.on(), true);
  clock = 61_000;
  assert.equal(await cached.on(), false);
  assert.equal(kv.reads, 2);
});

// Round 1: a trip must not be lost when its KV write fails.
test("trust: a failed off-switch write is retried with backoff, alerting on every failure", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  let failures = 2;
  const put = kv.put;
  kv.put = async (k, v) => { if (failures-- > 0) throw new Error("kv busy"); return put(k, v); };
  const waits = [];
  const trust = kvSourceTrust(() => kv, "1", () => 0, Date.now, { sleep: async (ms) => { waits.push(ms); } });
  const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
  assert.deepEqual(got, { ok: true, src: "github's copy", from: "github" });
  assert.deepEqual(waits, [500, 1000]);
  assert.equal(errors.filter((e) => e.startsWith("ALERT merged-source trust: the off switch could not be stored")).length, 2);
  assert.equal(kv.puts.length, 1);
  assert.equal(kv.puts[0][0], TRUST_OFF_KEY);
  assert.equal(JSON.parse(kv.puts[0][1]).githubBlob, hashObject("github's copy"));
  assert.equal(await trust.on(), false);
  assert.equal(await kvSourceTrust(() => kv, "1").on(), false);   // every other isolate sees it
});

test("trust: when every try fails the isolate stays off and the next credit tries the write again", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  let down = true;
  const put = kv.put;
  let tries = 0;
  kv.put = async (k, v) => { tries++; if (down) throw new Error("kv down"); return put(k, v); };
  let clock = 1_000_000;
  const trust = kvSourceTrust(() => kv, "1", () => 0, () => clock, { sleep: async () => {} });
  const [, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "x"), trust));
  assert.equal(tries, TRIP_WRITE_TRIES);
  assert.equal(errors.filter((e) => e.startsWith("ALERT merged-source trust: the off switch could not be stored")).length, TRIP_WRITE_TRIES);
  assert.deepEqual(kv.puts, []);
  down = false;
  clock += 30_000;
  assert.equal(await trust.on(), false);
  assert.equal(tries, TRIP_WRITE_TRIES);                              // the next round waits a minute
  clock += 31_000;
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  const [after] = await quiet(() => mergedSource(URL, claimed, github, trust));
  assert.deepEqual(after, { ok: true, src: SRC, from: "github" });    // still off, and the key is stored now
  assert.equal(reads, 1);
  assert.equal(kv.puts.length, 1);
  assert.equal(JSON.parse(kv.puts[0][1]).githubBlob, hashObject("x"));
  await trust.on();
  assert.equal(kv.puts.length, 1);                                    // stored once: no more writes
});

test("trust: the write goes to waitUntil when the runtime has it, so the response does not wait", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  let release;
  const gate = new Promise((resolve) => { release = resolve; });
  const put = kv.put;
  kv.put = async (k, v) => { await gate; return put(k, v); };
  const handed = [];
  const trust = kvSourceTrust(() => kv, "1", () => 0, Date.now, { later: () => (p) => handed.push(p), sleep: async () => {} });
  const [got] = await quiet(() => mergedSource(URL, claimed, answer(200, "x"), trust));
  assert.equal(got.from, "github");
  assert.equal(handed.length, 1);
  assert.deepEqual(kv.puts, []);           // not stored yet: the response did not wait for it
  assert.equal(await trust.on(), false);
  release();
  await Promise.all(handed);
  assert.equal(kv.puts.length, 1);
  assert.equal(kv.puts[0][0], TRUST_OFF_KEY);
});

test("trust: a key seen once keeps this isolate off; concurrent reads share one KV get", async () => {
  let clock = 0;
  const kv = memoryKV();
  let resolveGet;
  const get = kv.get;
  kv.get = (k, t) => new Promise((resolve) => { resolveGet = () => resolve(get(k, t)); });
  const trust = kvSourceTrust(() => kv, "1", () => 0.5, () => clock);
  const all = Promise.all([trust.on(), trust.on(), trust.on(), trust.on()]);
  await new Promise((r) => setTimeout(r, 0));
  resolveGet();
  assert.deepEqual(await all, [true, true, true, true]);
  assert.equal(kv.reads, 1);
  kv.get = get;
  kv.values[TRUST_OFF_KEY] = '{"off":true}';
  clock = 61_000;
  assert.equal(await trust.on(), false);
  delete kv.values[TRUST_OFF_KEY];          // deleted (or lost) after this isolate saw it
  clock = 200_000;
  assert.equal(await trust.on(), false);    // the trip this isolate observed stays
  assert.equal(kv.reads, 2);
  assert.equal(await kvSourceTrust(() => kv, "1").on(), true);   // a fresh isolate reads the key again
});

// Round 2: a KV read or write shared with a request that has ended must not jam the isolate; trust.on() failing or
// slow is "off"; a trip wins over a read already under way; one store's lost write cannot leave isolates trusting.
const realNow = Date.now;
async function withDateNow(fn) {
  let shift = 0;
  Date.now = () => realNow() + shift;
  try { return await fn((ms) => { shift += ms; }); } finally { Date.now = realNow; }
}
// What a joiner sees of a promise whose request ended without settling it. Settled at each test's end (release), only
// so that no bounded() timer of it keeps the test process waiting.
const stuck = [];
const hang = () => new Promise((resolve) => stuck.push(resolve));
const release = () => { for (const resolve of stuck.splice(0)) resolve(null); };
/** A D1 binding over node:sqlite (the SQL d1TrustRecord sends runs for real). */
async function sqliteD1() {
  const { DatabaseSync } = await import("node:sqlite");
  const db = new DatabaseSync(":memory:");
  const d1 = { broken: false, writeBroken: false, writes: 0, db };
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    run: async () => {
      if (d1.broken || (d1.writeBroken && /^INSERT/.test(sql))) throw new Error("d1 down");
      if (/^INSERT/.test(sql)) d1.writes++;
      db.prepare(sql).run(...args);
      return {};
    },
    all: async () => { if (d1.broken) throw new Error("d1 down"); return { results: db.prepare(sql).all(...args) }; },
  });
  d1.prepare = (sql) => stmt(sql);
  return d1;
}

test("trust round 2: a read whose request ended (never settles) does not jam later credits; past the age cap a new read runs", { timeout: 20_000 }, async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  await withDateNow(async (advance) => {
    const kv = memoryKV();
    const get = kv.get;
    let first = true;
    kv.get = (k, t) => { if (first) { first = false; kv.reads++; return hang(); } return get(k, t); };
    let clock = 0;
    const trust = kvSourceTrust(() => kv, "1", () => 0.5, () => clock, { opMs: 60_000 });
    let reads = 0;
    const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
    const started = realNow();
    // the request that started the read, and one that joins it: both read GitHub after TRUST_WAIT_MS, neither hangs
    const [a, b] = await Promise.all([mergedSource(URL, claimed, github, trust), mergedSource(URL, claimed, github, trust)]);
    assert.deepEqual([a.from, b.from], ["github", "github"]);
    assert.ok(realNow() - started < TRUST_WAIT_MS + 1_000);
    assert.equal(kv.reads, 1);                      // the second joined the first's flight
    advance(16_000);                                // past joinFlight's age cap (lib/edgecache.ts FLIGHT_MAX_MS)
    assert.deepEqual(await mergedSource(URL, claimed, never, trust), { ok: true, src: SRC, from: "trusted" });
    assert.equal(kv.reads, 2);
    assert.equal(reads, 2);
  });
  release();
});

test("trust round 2: a joiner whose flight died with its request ('since ended') reads again (joinFlight)", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  const get = kv.get;
  let end;
  let first = true;
  // the first request's read settles only by being rejected the way Workers rejects a promise of an ended request
  kv.get = (k, t) => {
    if (!first) return get(k, t);
    first = false;
    kv.reads++;
    return new Promise((_, reject) => { end = () => reject(new Error("This promise was created by a request that has since ended, so it can never settle")); });
  };
  const trust = kvSourceTrust(() => kv, "1", () => 0.5);
  const creator = trust.on();
  const joiner = trust.on();
  const credit = mergedSource(URL, claimed, async () => new Response(SRC, { status: 200 }), trust);
  await new Promise((r) => setTimeout(r, 0));
  end();
  await assert.rejects(creator, /since ended/);
  assert.equal(await joiner, true);                // it read KV itself
  assert.equal((await credit).from, "trusted");
  assert.equal(kv.reads, 2);
  assert.deepEqual(await mergedSource(URL, claimed, never, trust), { ok: true, src: SRC, from: "trusted" });
  assert.equal(kv.reads, 2);                       // and that read is kept for the minute
});

test("trust round 2: a write whose request ended (never settles) does not jam the isolate; past the age cap it is written again", { timeout: 20_000 }, async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  await withDateNow(async (advance) => {
    const kv = memoryKV();
    const put = kv.put;
    let tries = 0;
    kv.put = (k, v) => (++tries === 1 ? hang() : put(k, v));
    let clock = 0;
    const trust = kvSourceTrust(() => kv, "1", () => 0, () => clock, { opMs: 60_000, sleep: async () => {} });
    const started = realNow();
    const [got] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
    assert.deepEqual(got, { ok: true, src: "github's copy", from: "github" });   // the trip's write did not hold it
    assert.ok(realNow() - started < TRUST_WAIT_MS + 1_000);
    const [second] = await quiet(() => mergedSource(URL, claimed, answer(200, SRC), trust));
    assert.equal(second.from, "github");
    assert.deepEqual(kv.puts, []);
    advance(16_000);
    const [off] = await quiet(() => trust.on());    // the dead write is not joined any more: a new one stores the key
    assert.equal(off, false);
    assert.equal(kv.puts.length, 1);
    assert.equal(kv.puts[0][0], TRUST_OFF_KEY);
  });
  release();
});

test("trust round 2: trust.on() throwing, rejecting or never answering is off (GitHub is read)", { timeout: 20_000 }, async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  let reads = 0;
  const github = async () => { reads++; return new Response(SRC, { status: 200 }); };
  const throws = { on() { throw new Error("binding gone"); }, audit: () => false, trip: async () => {} };
  const rejects = { on: async () => { throw new Error("kv"); }, audit: () => false, trip: async () => {} };
  const silent = { on: hang, audit: () => false, trip: async () => {} };
  const auditThrows = { on: async () => true, audit() { throw new Error("rng"); }, trip: async () => {} };
  for (const trust of [throws, rejects, silent, auditThrows]) {
    assert.deepEqual(await mergedSource(URL, claimed, github, trust), { ok: true, src: SRC, from: "github" });
  }
  assert.equal(reads, 4);
  // a trip that throws or hangs never changes the audited credit's answer (GitHub's copy)
  for (const trip of [async () => { throw new Error("kv"); }, hang]) {
    const trust = { on: async () => true, audit: () => true, trip };
    const [got] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
    assert.deepEqual(got, { ok: true, src: "github's copy", from: "github" });
  }
  release();
});

test("trust round 2: a trip while a read is under way wins: that read never answers trusted", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  const get = kv.get;
  let release;
  kv.get = (k, t) => new Promise((resolve) => { release = () => resolve(get(k, t)); });
  let audit = false;
  const trust = kvSourceTrust(() => kv, "1", () => (audit ? 0 : 0.5), Date.now, { sleep: async () => {} });
  const inFlight = mergedSource(URL, claimed, async () => new Response(SRC, { status: 200 }), trust);
  const reading = trust.on();
  await new Promise((r) => setTimeout(r, 0));
  await quiet(() => trust.trip({ url: URL, claimedBlob: "a".repeat(40), githubBlob: "b".repeat(40) }));
  release();                                        // the read answers "no key" (it was read before the trip's write)
  assert.equal(await reading, false);
  assert.equal((await inFlight).from, "github");
  assert.equal(await trust.on(), false);            // and the read did not leave "on" cached
  audit = true;
  assert.equal(kv.puts.length, 1);
});

test("trust round 2: every KV write failing still turns every isolate off, through the D1 record (the durable alert)", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  const kv = memoryKV();
  kv.put = async () => { throw new Error("KV write quota exceeded"); };
  const d1 = await sqliteD1();
  const record = d1TrustRecord(() => d1);
  const trust = kvSourceTrust(() => kv, "1", () => 0, Date.now, { record, sleep: async () => {} });
  const before = kvSourceTrust(() => kv, "1", () => 0.5, Date.now, { record });
  assert.equal(await before.on(), true);            // both stores readable, no record: trusted
  const [got, errors] = await quiet(() => mergedSource(URL, claimed, answer(200, "github's copy"), trust));
  assert.equal(got.from, "github");
  assert.equal(errors.filter((e) => e.startsWith("ALERT merged-source trust: the off switch could not be stored in KV")).length, TRIP_WRITE_TRIES);
  assert.equal(errors.filter((e) => e.includes("could not be stored in D1")).length, 0);
  assert.equal(d1.writes, 1);                       // D1 written once, not retried
  // another isolate (KV still has no key) reads the D1 record: off
  const other = kvSourceTrust(() => kv, "1", () => 0.5, Date.now, { record });
  assert.equal(await other.on(), false);
  assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), other), { ok: true, src: SRC, from: "github" });
  // the row is the trip's durable alert: what was found, and when
  const [row] = d1.db.prepare("SELECT k, v, at FROM merged_source_trust").all();
  assert.equal(row.k, TRUST_OFF_KEY);
  assert.equal(JSON.parse(row.v).githubBlob, hashObject("github's copy"));
  assert.ok(row.at);
  // D1 unreadable or unbound: not trusted, as with KV
  d1.broken = true;
  assert.equal(await kvSourceTrust(() => memoryKV(), "1", () => 0.5, Date.now, { record }).on(), false);
  assert.equal(await kvSourceTrust(() => memoryKV(), "1", () => 0.5, Date.now, { record: d1TrustRecord(() => null) }).on(), false);
  // and the reverse: D1 down for the write, KV takes it
  const kv2 = memoryKV();
  const d2 = await sqliteD1();
  const record2 = d1TrustRecord(() => d2);
  assert.equal(await kvSourceTrust(() => kv2, "1", () => 0.5, Date.now, { record: record2 }).on(), true);   // (table made)
  d2.writeBroken = true;
  const trust2 = kvSourceTrust(() => kv2, "1", () => 0, Date.now, { record: record2, sleep: async () => {} });
  await quiet(() => mergedSource(URL, claimed, answer(200, "x"), trust2));
  assert.equal(kv2.puts.length, 1);
  assert.equal(d2.writes, 0);
  assert.equal(await kvSourceTrust(() => kv2, "1", () => 0.5, Date.now, { record: record2 }).on(), false);
});

// Round 3: each store's answer counts on its own. A record in one store latches the isolate off even when the other
// store's read fails (Promise.all dropped it with the rejection: off for a minute only, then trusted again once the
// next read found the failing store back and the record not visible, as KV's copy may not be everywhere yet).
test("trust round 3: KV's record with D1 failing, or D1's record with KV failing, latches the isolate off", async () => {
  const claimed = await claimedSource({ source: SRC, sourceBlob: hashObject(SRC) });
  for (const holder of ["KV", "D1"]) {
    let t = 1_000_000;
    const kv = memoryKV();
    const d1 = await sqliteD1();
    const record = d1TrustRecord(() => d1);
    if (holder === "KV") {
      kv.values[TRUST_OFF_KEY] = JSON.stringify({ off: true });
      d1.broken = true;                                 // D1 rejects every read
    } else {
      await record().put(JSON.stringify({ off: true }));
      kv.broken = true;                                 // KV rejects every read
    }
    const trust = kvSourceTrust(() => kv, "1", () => 0.5, () => t, { record });
    assert.equal(await trust.on(), false, `${holder}: off`);
    // a minute later the failing store is back and the record cannot be seen (KV not propagated, the row gone): the
    // isolate stays off, as it saw a record
    kv.broken = false;
    d1.broken = false;
    delete kv.values[TRUST_OFF_KEY];
    d1.db.exec("CREATE TABLE IF NOT EXISTS merged_source_trust (k TEXT PRIMARY KEY, v TEXT NOT NULL, at TEXT NOT NULL); DELETE FROM merged_source_trust");
    t += 61_000;
    assert.equal(await trust.on(), false, `${holder}: latched off`);
    assert.deepEqual(await mergedSource(URL, claimed, answer(200, SRC), trust), { ok: true, src: SRC, from: "github" });
    // (a fresh isolate over the same, now empty, stores is trusted: the latch is this isolate's)
    assert.equal(await kvSourceTrust(() => kv, "1", () => 0.5, () => t, { record }).on(), true);
  }
});

test("forced deploys declare exactly one explicit merged-source trust setting", async () => {
  const { readFileSync } = await import("node:fs");
  const cfg = readFileSync(new globalThis.URL("../cloudflare.config.ts", import.meta.url), "utf8");
  const values = [...cfg.matchAll(/^[ \t]*OMA_MERGED_SOURCE_TRUST:[ \t]*([^\r\n]*)$/gm)];
  assert.equal(values.length, 1);
  assert.match(values[0][1].trim(), /^bindings\.text\("[01]"\),$/);
  const trust = kvSourceTrust(() => memoryKV(), "0");
  assert.equal(await trust.on(), false);
});
