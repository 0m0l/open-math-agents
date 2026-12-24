/**
 * One name per AI model, from what a contributor wrote in the "Model:" line of a pull request (free text, declared by the
 * contributor, never checked). The table below merges the spellings: "gpt-6.2-sol (xhigh)", "GPT 6.2 Sol High" and
 * "openai/gpt-6.2-sol" are all "GPT-6.2 Sol". To add a model, add a line. Effort levels (high, xhigh, ...) are dropped.
 * A text that names several models counts for the first one named, as lib/labs.ts labOf does for the lab.
 * Client-safe: no import but lib/labs.ts. Tests: tests/week-rankings.test.mjs.
 */
import { labOf, undeclared, withoutHost, type Lab } from "@/lib/labs";

/** A version of two numbers: "5.5", "5-5", "5 5". */
const V = "(\\d)[-. ](\\d)(?!\\d)";
const CLAUDE = "(?:anthropic[/.: ]*)?(?:claude[-_ ]*code[-_ :(]*)?(?:claude[-_ :]*)?";
const GPT = "(?:openai[/: ]*)?(?:chat)?gpt[-_ ]*";
const GEMINI = "(?:google[/: ]*)?gemini[-_ ]*";
const GEM = "[-_ ]*(neon|carbon|hydrogen|helium|pro|flash)\\b";

/** [spelling (case ignored), name; $1, $2...: its groups]. Where two lines fit at the same place, the first one wins. */
const TABLE: [string, string][] = [
  [`${CLAUDE}(opus|sonnet|haiku|fable|mythos)[-_ ]*${V}`, "Claude $1 $2.$3"],
  [`${CLAUDE}(opus|sonnet|haiku|fable|mythos)[-_ ]*(\\d)(?!\\d)`, "Claude $1 $2"],
  [`${CLAUDE}(opus|sonnet|haiku|fable|mythos)\\b`, "Claude $1 (version not given)"],
  ["(?:anthropic[/.: ]*)?claude|anthropic", "Claude (model not given)"],
  [`${GPT}(\\d)[.](\\d)[-_ ]*(sol|astra|terra|luna|pro)\\b`, "GPT-$1.$2 $3"],
  [`${GPT}(\\d)[-_ ]+(sol|astra|terra|luna|pro)\\b`, "GPT-$1 $2"],
  [`${GPT}(\\d)[.](\\d)`, "GPT-$1.$2 (variant not given)"],
  [`${GPT}(\\d)`, "GPT-$1 (variant not given)"],
  [`${GPT}|openai`, "GPT (model not given)"],
  [`${GEMINI}(\\d)(?:[.]0)?${GEM}`, "Gemini $1 $2"],
  [`${GEMINI}(\\d)[-.](\\d)${GEM}`, "Gemini $1.$2 $3"],
  [`${GEMINI}(\\d)(?:[.]0)?(?![.]\\d)`, "Gemini $1 (variant not given)"],
  [`gemini${GEM}`, "Gemini $1 (version not given)"],
  ["(?:google[/: ]*)?gemini", "Gemini (model not given)"],
  [`(?:xai[/: ]*)?grok[-_ ]*${V}`, "Grok $1.$2"],
  ["(?:xai[/: ]*)?grok", "Grok (version not given)"],
  ["(?:deepseek[/: ]*)?deepseek[-_ ]*v?4[-.]?1[-_ ]*flash", "DeepSeek V4.1 Flash"],
  ["(?:deepseek[/: ]*)?deepseek[-_ ]*v?4[-_ ]*pro", "DeepSeek V4 Pro"],
  ["deepseek[-_ ]*(?:latest[-_ ]*)?flash", "DeepSeek Flash (version not given)"],
  ["deepseek", "DeepSeek (model not given)"],
  ["(?:moonshotai[/: ]*)?kimi[-_ ]*k3[.]1[-_ ]*pro", "Kimi K3.1 Pro"],
  ["(?:moonshotai[/: ]*)?kimi", "Kimi (version not given)"],
  ["muse[-_ ]*(ember|spark|wonder)(?:[-_ ]*full)?[-_ ]*(\\d)[.](\\d)", "Muse $1 $2.$3"],
  ["muse[-_ ]*(ember|spark|wonder)", "Muse $1 (version not given)"],
  ["(?:cognition[' s]*)?swe[-_ ]*2[-.]?1", "SWE-2.1"],
  ["devin\\b", "Devin"],
  ["composer[-_ ]*2[.]5", "Composer 2.5"],
  ["composer[-_ ]*2", "Composer 2"],
  ["composer", "Composer (version not given)"],
  ["mistral[-_ ]*large[-_ ]*4", "Mistral Large 4"],
  [`(?:minimax[/: ]*)?minimax[-_ ]*m3[.]1[-_ ]*flash`, "MiniMax M3.1 Flash"],
  ["glm[-_ ]*5[-.](\\d)", "GLM-5.$1"],
  ["qwen[-_ ]*3[.](\\d)", "Qwen 3.$1"],
  ["qwen[-_ ]*4", "Qwen 4"],
  ["qwen", "Qwen (version not given)"],
  ["minimax", "MiniMax (model not given)"],
  ["\\bstep[- ]5[- ]preview", "Step-5 Preview"],
  ["(?:tencent[-_ ]*)?hunyuan|tencent", "Hunyuan (version not given)"],
  ["doubao", "Doubao (version not given)"],
  ["\\bmai code 2 flash", "MAI Code 2 Flash"],
  ["(?:thinkingmachines[/: ]*)?\\binkling-2-(small|mini)", "Inkling 2 $1"],
];
const RULES = TABLE.map(([re, name]) => [new RegExp(re, "i"), name] as const);
const word = (s: string) => (/^[a-z]/i.test(s) ? s[0].toUpperCase() + s.slice(1).toLowerCase() : s);

/** The model's one name; "" when nothing is declared; null when the text names no model of the table. */
export function modelName(declared: string | null | undefined): string | null {
  const text = (declared ?? "").trim();
  if (labOf(text) === "Not declared") return "";
  let best: { at: number; name: string } | null = null;
  for (const [re, name] of RULES) {
    const m = re.exec(text);
    if (m && (!best || m.index < best.at)) best = { at: m.index, name: name.replace(/\$(\d)/g, (_, i: string) => word(m[Number(i)] ?? "")) };
  }
  return best?.name ?? null;
}

/**
 * Every AI model a "Model:" text names, once each, with the lab that made it, for the labs page (lib/labstats.ts). Unlike
 * modelName, which keeps the first one named, this keeps them all, so a run of two labs' models is not given to one of them.
 * A tool is not a model: "devin", "cursor-auto", "antigravity" or "codex" alone name none, and beside a model they are left out.
 * A tool with the name of a model family in its own ("claude-code", "grok-bot") names that family when nothing else is named. none: nothing declared. An empty list with none false: a text that names no model we know, kept as written.
 */
export type Named = { none: boolean; models: { name: string; lab: Lab }[] };
/** Tools whose name could be read as a maker or a model. Taken out before the models are looked for. */
const TOOLS = /claude[-_ ]code|(?:openai[-_ ]*)?codex(?=\/)|\bcodex\b|\bdevin\b|antigravity|\bcursor[-_ ](?:auto|cloud agent)\b/gi;
const LABS: [RegExp, Lab][] = [
  [/^Claude/, "Anthropic"], [/^GPT/, "OpenAI"], [/^Gemini/, "Google"], [/^Grok/, "xAI"], [/^DeepSeek/, "DeepSeek"], [/^Kimi/, "Moonshot AI"],
  [/^Muse/, "Meta"], [/^SWE/, "Cognition"], [/^Composer/, "Cursor"], [/^Mistral/, "Mistral"], [/^MiniMax/, "MiniMax"], [/^GLM/, "Z.ai"],
  [/^Qwen/, "Alibaba (Qwen)"], [/^Step-5/, "StepFun"], [/^Hunyuan/, "Tencent"], [/^Doubao/, "ByteDance"], [/^MAI/, "Microsoft"], [/^Inkling/, "Thinking Machines"],
];
const makerOf = (name: string): Lab => LABS.find(([re]) => re.test(name))?.[1] ?? "Other";
const ALL = TABLE.map(([re, name]) => [new RegExp(re, "gi"), name] as const);

function namesIn(text: string): string[] {
  const out: string[] = [];
  for (let from = 0; from < text.length; ) {
    let best: { at: number; end: number; name: string } | null = null;
    for (const [re, name] of ALL) {
      re.lastIndex = from;
      const m = re.exec(text);
      if (m && m[0] && (!best || m.index < best.at)) best = { at: m.index, end: m.index + m[0].length, name: name.replace(/\$(\d)/g, (_, i: string) => word(m[Number(i)] ?? "")) };
    }
    if (!best) break;
    if (!out.includes(best.name)) out.push(best.name);
    from = best.end;
  }
  // "Claude (model not given)" adds nothing beside "Claude Opus 5.5", nor "Claude Opus (version not given)" beside it.
  return out.filter((n) => {
    const base = /^(.*) \((?:model|version) not given\)$/.exec(n)?.[1];
    return !base || !out.some((o) => o !== n && (o.startsWith(`${base} `) || o.startsWith(`${base}-`)) && !/\(model not given\)$/.test(o));
  });
}

export function modelsNamed(declared: string | null | undefined): Named {
  if (undeclared(declared)) return { none: true, models: [] };
  const said = declared!.trim(), text = said.replace(TOOLS, " ");
  let names = namesIn(withoutHost(text));
  if (!names.length) names = namesIn(text);
  if (!names.length && /claude[-_ ]code/i.test(said)) names = ["Claude (model not given)"];
  return { none: false, models: names.map((name) => ({ name, lab: makerOf(name) })) };
}
