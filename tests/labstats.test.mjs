// The figures of /live/labs (lib/labstats.ts) and the names of the models (lib/modelnames.ts modelsNamed): every row of the
// solved list in one line, and in one only. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/labstats.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

registerHooks({
  resolve(name, context, next) {
    if (!name.startsWith("@/")) return next(name, context);
    const json = name.endsWith(".json");
    const r = next(new URL(`../${name.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...r, importAttributes: { type: "json" } } : r;
  },
});
const { labStats, toLabRanking, SAME_LAB } = await import("../lib/labstats.ts");
const { modelsNamed } = await import("../lib/modelnames.ts");
const { labOf } = await import("../lib/labs.ts");

const names = (t) => modelsNamed(t).models.map((m) => m.name);
const labs = (t) => [...new Set(modelsNamed(t).models.map((m) => m.lab))];

test("each spelling: one name, one maker", () => {
  const same = {
    "Gemini 4 Neon|Google": ["Gemini 4 Neon", "gemini-4-neon", "gemini-4-neon-xhigh", "gemini-4-neon-high", "Gemini 4 Neon (XHigh)", "google/gemini-4-neon", "Gemini4Neon", "gemini 4 neon medium effort", "gemini-4-neon-high+werr-0.5.2"],
    "Gemini (model not given)|Google": ["gemini", "Gemini", "Gemini (Antigravity CLI)", "gemini (antigravity)"],
    "SWE-2.1|Cognition": ["swe-2.1-xhigh", "SWE-2.1 XHigh", "swe21-medium", "swe-2-1-medium", "Cognition's SWE 2.1", "SWE-2.1-Max"],
    "Grok (version not given)|xAI": ["grok-bot", "Grok Bot", "grok"],
    "Grok 4.7|xAI": ["grok-4.7", "Grok 4.7"],
    "DeepSeek V4.1 Flash|DeepSeek": ["deepseek-v4.1-flash", "deepseek-v41-flash-nvfp4", "mistral-eu/deepseek-v4-1-flash-1017", "tier2avibe:deepseek-v4-1-flash-1017", "opencode-go/deepseek-v4.1-flash", "DeepSeek 4.1 Flash", "deepseek/deepseek-v4.1-flash"],
    "Claude Opus 5.5|Anthropic": ["claude-opus-5-5", "Opus 5.5", "claude-opus-5.5", "us.anthropic.claude-opus-5-5", "Claude Code (Claude Opus 5.5, max effort)", "b2-overnightopusagentic-claude-opus-5-5"],
    "Claude (model not given)|Anthropic": ["claude", "Claude (Anthropic)", "claude-code"],
    "GPT-6.2 Sol|OpenAI": ["gpt-6.2-sol", "GPT-6.2 Sol High", "openai/gpt-6.2-sol (max)", "gpt-6.2-sol (high); gpt-6.2-sol (medium)", "OpenAI Codex with GPT-6.2 Sol Medium", "gpt-6.2-sol:med"],
    "GPT-6.1 Sol|OpenAI": ["openai-codex/gpt-6.1-sol", "gpt-6.1-sol"], "GPT-6.2 Astra|OpenAI": ["bedrock/us.openai.gpt-6.2-astra", "codex-router/gpt-6.2-astra"],
    "GPT-6 (variant not given)|OpenAI": ["gpt-6", "GPT-6 (Codex)", "Codex (GPT-6)", "GPT-6 (exact variant unavailable)"],
    "Muse Ember 1.1|Meta": ["muse-ember-1.1", "muse-ember-1.1-free"], "Kimi K3.1 Pro|Moonshot AI": ["moonshotai/kimi-k3.1-pro", "Kimi-K3.1-Pro"],
    "Qwen 4|Alibaba (Qwen)": ["localllama/qwen4-35b-a3b-vllm", "synthetic0x/Qwen4-35B-A3B-Heretic-GGUF"], "GLM-5.3|Z.ai": ["zai-glm-5.3", "glm-5.3:753b"],
    "Composer (version not given)|Cursor": ["Composer", "composer"],
  };
  for (const [want, texts] of Object.entries(same)) for (const t of texts) {
    const [name, lab] = want.split("|");
    assert.deepEqual(modelsNamed(t), { none: false, models: [{ name, lab }] }, t);
    assert.equal(labOf(t), lab, `labOf ${t}`);
  }
});

test("doubtful names stay as written; tools are not models; nothing declared is said so", () => {
  for (const t of ["DS FLASH 4.1 (magpie group/smart-split)", "sol62", "The Council", "devin", "cursor-auto", "antigravity", "codex", "Neon", "grange-1, holonyak-2", "<img src=x onerror=alert(1)>"])
    assert.deepEqual(modelsNamed(t), { none: false, models: [] }, t);
  for (const t of ["", null, undefined, "  ", "unknown", "not stated", "undisclosed", "unlisted", "not declared", "Original model not recorded", "none (copied contestant Lean; assembled by Grok Bot)"])
    assert.deepEqual(modelsNamed(t), { none: true, models: [] }, String(t));
});

test("several models: each is named, whatever the order", () => {
  assert.deepEqual(names("gpt-6.2-astra high (proof); claude-opus-5-5 (coordination)"), ["GPT-6.2 Astra", "Claude Opus 5.5"]);
  assert.deepEqual(labs("claude-opus-5-5 subagents, orchestrated by claude-fable-5-2"), ["Anthropic"]);
  assert.deepEqual(labs("claude/gemini"), ["Anthropic", "Google"]);
  assert.deepEqual(names("claude haiku/sonnet/opus").length, 3);
});

const NOW = Date.parse("2026-12-24T19:00:00Z");
const row = (problem_id, handle, model, created_at, more = {}) => ({ problem_id, handle, model, created_at, agent: "codex", points: 10, ...more });
const KIND = { o: "open", p: "pending", m: "misstated", k: "known", w: "warmup", s: "step" };
const outcome = (id) => KIND[id[0]];
const ROWS = [
  row("o1", "Ann", "claude-opus-5-5", "2026-12-24T18:00:00Z"), row("p1", "ann", "gemini-4-neon", "2026-12-23T23:59:59.999Z"),
  row("k1", "bob", "Gemini 4 Neon", "2026-12-17T00:00:00Z"), row("s1", "bob", "gpt-6.2-sol", "2026-12-16T23:59:59.999+00:00"),
  row("s2", "cat", "gpt-6.2-sol, gpt-6.2-astra", "2026-12-10T00:00:00Z"), row("s3", "cat", "gpt-6.2-sol", "2026-12-09T23:59:59Z"),
  row("p2", "dan", "gpt-6.2-sol + claude-opus-5-5", "2026-12-23T20:00:00Z"), row("m1", "dan", null, "2026-12-23T19:00:00Z", { agent: null }),
  row("o2", "eve", null, "2026-12-24T01:00:00Z", { agent: "reduction", points: 0 }), row("w1", "eve", "The Council", "2026-12-20T00:00:00Z", { agent: "pi" }),
];
const NUM = ["total", "open", "pending", "misstated", "known", "warmup", "steps", "problems", "day", "week", "before", "points", "dayOpen", "dayProblems", "weekOpen", "weekProblems"];
const lines = (r) => [...r.labs, r.several, r.unclear, r.none, r.closed];

test("every row in one line only: the lines add up to the total, and the models to their lab", () => {
  const r = labStats(ROWS, outcome, NOW);
  assert.equal(r.total.total, ROWS.length);
  for (const k of NUM) assert.equal(lines(r).reduce((n, f) => n + f[k], 0), r.total[k], k);
  for (const l of r.labs) for (const k of NUM) assert.equal(l.models.reduce((n, m) => n + m[k], 0), l[k], `${l.lab} ${k}`);
  for (const f of [r.total, ...lines(r)]) assert.equal(f.open + f.pending + f.misstated + f.known + f.warmup + f.steps, f.total);
  assert.deepEqual([r.several.total, r.unclear.total, r.none.total, r.closed.total], [1, 1, 1, 1]);
  assert.deepEqual(r.labs.map((l) => [l.lab, l.rank, l.shared]), [["Anthropic", 1, 1], ["Google", 2, 0], ["OpenAI", 3, 1]]);
  assert.deepEqual(r.labs.map((l) => l.rankProblems), [2, 1, 3]);
  assert.equal(r.labs[2].models.find((m) => m.name === SAME_LAB).total, 1);
  assert.deepEqual(r.unclear.texts, [{ text: "The Council", total: 1 }]);
  assert.equal(r.tools.rows.reduce((n, x) => n + x.total, 0) + r.tools.other + r.tools.none, ROWS.length);
  assert.equal(r.total.people, 5); // (Ann and ann are one)
});

test("the UTC limits are those of /live: 24 hours to now, the last 7 full days, the 7 before", async () => {
  const r = labStats(ROWS, outcome, NOW);
  assert.deepEqual([r.week, r.before], [["2026-12-17", "2026-12-23"], ["2026-12-10", "2026-12-16"]]);
  // as app/live/page.tsx: Date.parse(created_at) > now - 24 h
  assert.equal(r.total.day, ROWS.filter((s) => Date.parse(s.created_at) > NOW - 864e5).length);
  // as lib/solveddays.ts and lib/livefeed-core.ts weeks()
  const by = {}; for (const s of ROWS) by[s.created_at.slice(0, 10)] = (by[s.created_at.slice(0, 10)] ?? 0) + 1;
  const sum = (a, b) => Object.entries(by).reduce((n, [d, v]) => n + (d >= a && d <= b ? v : 0), 0);
  assert.deepEqual([r.total.week, r.total.before], [sum(...r.week), sum(...r.before)]);
  for (const l of lines(r)) { assert.equal(l.days.length, 28); assert.deepEqual([l.days.slice(14, 21), l.days.slice(21)].map((d) => d.reduce((a, b) => a + b, 0)), [l.before, l.week]); }
});

test("fields: the five with most rows, on every line", () => {
  const r = labStats(ROWS, outcome, NOW, (id) => (id === "s3" ? null : id[0] === "s" ? "Logic" : "Geometry"));
  assert.deepEqual(r.labs.find((l) => l.lab === "OpenAI").fields, [["Logic", 2]]);
  assert.deepEqual(r.none.fields, [["Geometry", 1]]);
});

test("the small tables of /live and /labs carry the same figures and the same total", () => {
  const r = labStats(ROWS, outcome, NOW), t = toLabRanking(r);
  for (const k of ["total", "day", "week", "open", "problems"]) assert.equal(t.rows.reduce((n, x) => n + x[k], 0) + t.undeclared[k], r.total[k], k);
  assert.deepEqual(t.rows.map((x) => x.lab), r.labs.map((x) => x.lab));
  assert.deepEqual(toLabRanking(labStats([], outcome, NOW)).undeclared, null);
});

test("no name of a contributor in the report, long texts cut", () => {
  const r = labStats([...ROWS, row("s9", "zed-secret", "y".repeat(500), "2026-12-20T00:00:00Z")], outcome, NOW);
  assert.ok(!/zed-secret|"ann"|"Ann"/.test(JSON.stringify(r)));
  assert.ok(r.unclear.texts.every((x) => x.text.length <= 80));
});
