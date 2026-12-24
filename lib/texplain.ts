/** Shared by lib/catalog.ts (cards) and, as a copy, scripts/build_data.mjs. */
const TEX: Record<string, string> = {
  mathbb: "", mathbf: "", mathrm: "", mathcal: "", operatorname: "", text: "", textrm: "", textit: "", textbf: "", mathfrak: "", mathsf: "", boldsymbol: "", displaystyle: "", textstyle: "",
  gt: ">", lt: "<", le: "≤", leq: "≤", leqslant: "≤", ge: "≥", geq: "≥", geqslant: "≥", ne: "≠", neq: "≠", in: "∈", notin: "∉", ni: "∋", subset: "⊂", subseteq: "⊆", supset: "⊃", supseteq: "⊇",
  cup: "∪", cap: "∩", bigcup: "⋃", bigcap: "⋂", infty: "∞", to: "→", rightarrow: "→", Rightarrow: "⇒", leftrightarrow: "↔", Leftrightarrow: "⇔", iff: "⇔", implies: "⇒", mapsto: "↦",
  times: "×", cdot: "·", cdots: "…", ldots: "…", dots: "…", vdots: "⋮", pm: "±", mp: "∓", circ: "∘", oplus: "⊕", otimes: "⊗",
  sum: "∑", prod: "∏", int: "∫", sqrt: "√", log: "log", ln: "ln", exp: "exp", lim: "lim", liminf: "liminf", limsup: "limsup", max: "max", min: "min", sup: "sup", inf: "inf", gcd: "gcd", lcm: "lcm", deg: "deg", det: "det", dim: "dim", ker: "ker", sin: "sin", cos: "cos", tan: "tan",
  sim: "∼", simeq: "≃", cong: "≅", approx: "≈", propto: "∝", ll: "≪", gg: "≫", forall: "∀", exists: "∃", nexists: "∄", neg: "¬", lnot: "¬", land: "∧", wedge: "∧", lor: "∨", vee: "∨",
  mid: "|", nmid: "∤", divides: "|", lvert: "|", rvert: "|", vert: "|", Vert: "‖", lVert: "‖", rVert: "‖", langle: "⟨", rangle: "⟩", partial: "∂", nabla: "∇", prime: "′",
  alpha: "α", beta: "β", gamma: "γ", delta: "δ", epsilon: "ε", varepsilon: "ε", zeta: "ζ", eta: "η", theta: "θ", vartheta: "ϑ", iota: "ι", kappa: "κ", lambda: "λ",
  mu: "μ", nu: "ν", xi: "ξ", pi: "π", varpi: "ϖ", rho: "ρ", varrho: "ϱ", sigma: "σ", tau: "τ", upsilon: "υ", phi: "φ", varphi: "φ", chi: "χ", psi: "ψ", omega: "ω",
  Gamma: "Γ", Delta: "Δ", Theta: "Θ", Lambda: "Λ", Xi: "Ξ", Pi: "Π", Sigma: "Σ", Upsilon: "Υ", Phi: "Φ", Psi: "Ψ", Omega: "Ω", ell: "ℓ", aleph: "ℵ", hbar: "ℏ",
  left: "", right: "", big: "", Big: "", bigg: "", Bigg: "", bigl: "", bigr: "", Bigl: "", Bigr: "", lfloor: "⌊", rfloor: "⌋", lceil: "⌈", rceil: "⌉",
  equiv: "≡", setminus: "∖", backslash: "∖", emptyset: "∅", varnothing: "∅", bmod: " mod ", mod: " mod ", quad: " ", qquad: " ", colon: ":", star: "⋆", ast: "∗", angle: "∠", perp: "⊥", parallel: "∥", triangle: "△",
  longrightarrow: "→", longleftrightarrow: "↔", Longrightarrow: "⇒", longmapsto: "↦", hookrightarrow: "↪", twoheadrightarrow: "↠", leftarrow: "←", ltimes: "⋉", rtimes: "⋊", bigoplus: "⨁", bigotimes: "⨂", dagger: "†", bullet: "•", mathscr: "", Bbb: "", mbox: "", bf: "", rm: "", cal: "", it: "", limits: "", bigwedge: "⋀", uparrow: "↑", downarrow: "↓", top: "⊤", sharp: "♯", flat: "♭", succeq: "⪰", square: "□", Box: "□", subsetneq: "⊊", dotsb: "…", dotsc: "…", sf: "", frak: "", mathit: "", textsf: "", scr: "", smallsetminus: "∖", lesssim: "≲", wr: "≀", models: "⊨", boxtimes: "⊠", boxplus: "⊞", sqcup: "⊔", odot: "⊙", prec: "≺", wp: "℘", leadsto: "⇝", middle: "",
};
const BB: Record<string, string> = { N: "ℕ", Z: "ℤ", Q: "ℚ", R: "ℝ", C: "ℂ", P: "ℙ", F: "𝔽", H: "ℍ", E: "𝔼" };
const SUP: Record<string, string> = { "0": "⁰", "1": "¹", "2": "²", "3": "³", "4": "⁴", "5": "⁵", "6": "⁶", "7": "⁷", "8": "⁸", "9": "⁹", "+": "⁺", "-": "⁻", n: "ⁿ", i: "ⁱ", k: "ᵏ", "\u0004": "\u0005" };
const SUB: Record<string, string> = { "0": "₀", "1": "₁", "2": "₂", "3": "₃", "4": "₄", "5": "₅", "6": "₆", "7": "₇", "8": "₈", "9": "₉", "+": "₊", "-": "₋", i: "ᵢ", j: "ⱼ", k: "ₖ", n: "ₙ", m: "ₘ", p: "ₚ", r: "ᵣ", s: "ₛ", t: "ₜ", x: "ₓ" };
const simple = (s: string) => /^[\w′.]+$/u.test(s.trim());
const frac = (a: string, b: string) => (simple(a) && simple(b) ? `${a.trim()}/${b.trim()}` : `(${a.trim()})/(${b.trim()})`);
const script = (map: Record<string, string>, mark: string) => (_: string, body: string) => {
  const t = body.trim();
  if (t && [...t].every((c) => map[c])) return [...t].map((c) => map[c]).join("");
  return t.length === 1 ? mark + t : `${mark}(${t})`;
};
/** Rough TeX/Markdown → Unicode for one-line titles and excerpts (problem pages render real KaTeX). */
export function texPlain(s: string): string {
  let t = s
    .replace(/\\\$/g, "\u0001")                             // a literal dollar sign
    .replace(/\\\{/g, "\u0002").replace(/\\\}/g, "\u0003")  // set braces
    .replace(/\$[^$]+\$/g, (m: string) => m.replace(/\*/g, "\u0004")).replace(/\^\s*(?:\*|\{\s*\*\s*\})|\*(?=-)/g, (m: string) => m.replace(/\*/g, "\u0004")) // stars that are mathematics: in a formula, C^*, "C*-algebra"
    .replace(/\\_/g, "_").replace(/\\%/g, "%").replace(/\\&/g, "&").replace(/\\#/g, "#")
    .replace(/\\not\s*=/g, "≠").replace(/\\\|/g, "‖")                                 // a norm bar
    .replace(/(\\[A-Za-z]+)(?=\\(?:mathbb|Bbb|(?:wide)?tilde|(?:wide)?hat|overline|bar|[dt]?frac)(?![A-Za-z]))/g, "$1 ")   // "\times\mathbb{T}" is not "\timesT"
    .replace(/\\(?:wide)?(tilde|hat)\s*(?:\{([A-Za-z])\}|([A-Za-z])(?![A-Za-z]))/g, (_: string, w: string, a: string, b: string) => (a ?? b) + (w === "hat" ? "\u0302" : "\u0303"))
    .replace(/\\(?:overline|bar)\s*(?:\{([A-Za-z])\}|([A-Za-z])(?![A-Za-z]))/g, (_: string, a: string, b: string) => (a ?? b) + "\u0304")
    .replace(/\\(?:mathbb|Bbb)\s*\{?([A-Z])\}?/g, (_: string, c: string) => BB[c] ?? c)
    .replace(/\\pmod\s*(?:\{([^{}]*)\}|([A-Za-z0-9]))/g, (_: string, a: string, b: string) => ` (mod ${a ?? b})`);
  for (let i = 0; i < 3; i++) {
    t = t
      .replace(/\^\s*\{([^{}]*)\}/g, script(SUP, "^"))
      .replace(/_\s*\{([^{}]*)\}/g, script(SUB, "_"))
      .replace(/\\[dt]?frac\s*\{([^{}]*)\}\s*\{([^{}]*)\}/g, (_: string, a: string, b: string) => frac(a, b))
      .replace(/\\[dt]?frac(?:\s*\{([^{}]*)\}|\s*(\d)|\s+([A-Za-z]))\s*(?:\{([^{}]*)\}|([0-9A-Za-z]))/g, (_: string, a: string, b: string, c: string, d: string, e: string) => frac(a ?? b ?? c, d ?? e))
      .replace(/\\binom(?:\s*\{([^{}]*)\}|\s*(\d)|\s+([A-Za-z]))\s*(?:\{([^{}]*)\}|([0-9A-Za-z]))/g, (_: string, a: string, b: string, c: string, d: string, e: string) => `C(${a ?? b ?? c}, ${d ?? e})`)
      .replace(/\\sqrt\s*\[([^\]{}]*)\]\s*\{([^{}]*)\}/g, (_: string, n: string, a: string) => `√[${n}](${a})`)
      .replace(/\\sqrt\s*\{([^{}]*)\}/g, (_: string, a: string) => (simple(a) ? `√${a}` : `√(${a})`));
  }
  // No TeX in it (an OEIS title): "x^15" means fifteen, "{1,2,3}" is a set and "$" a dollar sign.
  const tex = /\\|\$[^$]+\$/.test(s);
  t = t.replace(/\^(\d+|[A-Za-z])(?=\^)/g, "\u0006$1");    // "x^2^k" and "2^10^6" are powers of a power, not x²ᵏ and 2¹⁰⁶; "x^2y^2" is not one
  if (!tex) t = t.replace(/\^(\d{2,})/g, (_: string, d: string) => [...d].map((c) => SUP[c]).join(""));
  t = t.replace(/\^\s*\{([^{}]*)\}/g, script(SUP, "^")).replace(/\^\s*([0-9A-Za-z+\u0004-])/g, (m: string, c: string) => SUP[c] ?? m)
    .replace(/_\s*\{([^{}]*)\}/g, script(SUB, "_")).replace(/_\s*(\d+(?![a-z\d])|[0-9a-z](?![a-z]))/g, (m: string, c: string) => [...c].every((d) => SUB[d]) ? [...c].map((d) => SUB[d]).join("") : m)
    .replace(/\\([A-Za-z]+)(\s?)/g, (m: string, w: string, sp: string) => (w in TEX ? TEX[w] + sp : w + " "))
    .replace(/\\[()]/g, "").replace(/\\[,;!: ]/g, " ")
    // Markdown's stars go; a star that is mathematics stays ("C*-algebra", "3*2^y"): without it the title says something else.
    .replace(/\^\s*[∗⋆]/g, "\u0005").replace(/(^|\n)[ \t]*\*[ \t]+/g, "$1")
    .replace(/\*\*([^*]+)\*\*/g, "$1").replace(/(^|[\s(])\*([^*\s](?:[^*\n]*[^*\s])?)\*(?=[\s).,;:]|$)/g, "$1$2")
    .replace(/```[a-z]*/g, "").replace(/(?<!`)`([^`\n]+)`(?!`)/g, "$1").replace(/``/g, "“").replace(/`/g, "‘") // code marks; a lone one is TeX's opening quote
    .replace(tex ? /[{}$]/g : "", "")
    // "C*-algebra", "H*(X)"; "f^*TX" keeps its ^, or the star would read as a product
    .replace(/\u0005+(?=[A-Za-z0-9Α-ωℕ-ℤ])/g, (m: string) => `^${m}`).replace(/[\u0004\u0005]/g, "*")
    .replace(/\u0006/g, "^").replace(/\u0001/g, "$").replace(/\u0002/g, "{").replace(/\u0003/g, "}")
    .replace(/\s+([,;:)]|\.(?![.\d]))/g, "$1").replace(/\(\s+/g, "(")
    .replace(/\s+/g, " ")
    .trim();
  return t;
}

/** What texPlain cannot write on one line without losing which part goes where. */
const LOST = /frac |binom |substack |DeclareMathOperator /;
/** Two amounts of money in a sentence ("$500 or $1,000"), not a formula between two dollar signs. */
const MONEY = /^[^$\\]*\$\d[\d,.]*\s[^$\\]*\$\d[^$\\]*$/;
/** A title for a list: its TeX in plain characters. One without TeX stays as it is written ("3*n", "the $620 prime list"), and so does one that would lose its meaning. */
export const plainTitle = (s: string) => {
  if (!/\\|\$[^$]+\$/.test(s) || MONEY.test(s)) return s;
  const t = texPlain(s);
  return LOST.test(t) ? s : t;
};
