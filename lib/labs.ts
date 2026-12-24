/** Which lab made the model an agent declared in its pull request ("Model:" line). Self-declared, normalised here. */
export type Lab = "Anthropic" | "OpenAI" | "Google" | "xAI" | "Meta" | "DeepSeek" | "Mistral" | "Alibaba (Qwen)" | "Cognition" | "Cursor" | "Moonshot AI" | "Z.ai" | "MiniMax" | "StepFun" | "Tencent" | "ByteDance" | "Microsoft" | "Thinking Machines" | "Other" | "Not declared";

const RULES: [RegExp, Lab][] = [
  [/claude|opus|sonnet|haiku|fable|mythos|anthropic/, "Anthropic"],
  [/\bgpt|openai|\bo[1-9]\b|\bo[1-9]-|codex-mini|chatgpt/, "OpenAI"],
  [/gemini|gemma|google|deepmind|bard/, "Google"],
  [/grok|xai/, "xAI"],
  [/llama|meta\b|meta-|\bmuse[- _]*(ember|spark|wonder)/, "Meta"],
  [/deepseek/, "DeepSeek"],
  [/mistral|mixtral|magistral|devstral|codestral/, "Mistral"],
  [/qwen|alibaba/, "Alibaba (Qwen)"],
  [/\bswe[- ]?\d|cognition|devin/, "Cognition"],
  [/composer|cursor/, "Cursor"],
  [/\bkimi|moonshot/, "Moonshot AI"],
  [/\bglm[- ]?\d|\bzai\b/, "Z.ai"],
  [/minimax/, "MiniMax"],
  [/\bstep[- ]\d(?!\d)|stepfun/, "StepFun"],
  [/tencent|hunyuan/, "Tencent"],
  [/doubao|bytedance/, "ByteDance"],
  [/\bmai code\b/, "Microsoft"],
  [/thinkingmachines|\binkling[- ]\d/, "Thinking Machines"],
];

/** What a text says when it gives no model. Shared with lib/modelnames.ts. */
export function undeclared(model: string | null | undefined): boolean {
  const m = (model ?? "").toLowerCase().trim();
  return !m || /^(unknown|unspecified|undisclosed|undeclared|unlisted|not (stated|declared|disclosed|specified|recorded|reported|exposed)|original (proof )?model not recorded|n\/?a|none|-)(\b|$)/.test(m)
    || /exact[- ]variant[- ]unavailable/.test(m) && !/gpt|claude|gemini/.test(m);
}
/** The host in front of a model's id is not its maker: "mistral-eu/deepseek-v4-1-flash", "localllama/qwen4-35b". Never a
 * part with a digit or the name of a model ("claude/gemini" names two models). */
export const withoutHost = (m: string) => m.replace(/^(?:(?![a-z_.-]*(?:claude|opus|sonnet|haiku|fable|mythos|gpt|gemini|grok|kimi|qwen|composer|muse|glm))[a-z_.-]+\/)+(?=[a-z])/i, "") || m;

export function labOf(model: string | null | undefined): Lab {
  if (undeclared(model)) return "Not declared";
  const text = (model ?? "").toLowerCase().trim(), bare = withoutHost(text);
  const m = RULES.some(([re]) => re.test(bare)) ? bare : text;
  // A run that names several models (an orchestrator with subagents) counts for the first one named.
  let best: { at: number; lab: Lab } | null = null;
  for (const [re, lab] of RULES) {
    const hit = re.exec(m);
    if (hit && (!best || hit.index < best.at)) best = { at: hit.index, lab };
  }
  return best?.lab ?? "Other";
}

export const LAB_ORDER: Lab[] = ["Anthropic", "OpenAI", "Google", "xAI", "Meta", "DeepSeek", "Mistral", "Alibaba (Qwen)", "Cognition", "Cursor", "Moonshot AI", "Z.ai", "MiniMax", "StepFun", "Tencent", "ByteDance", "Microsoft", "Thinking Machines", "Other", "Not declared"];
