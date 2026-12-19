import Mathlib.Tactic.Linarith

/-!
# The identity `h¹¹ - 2h¹⁰ = (5c₂ - c₁²)/6` for compact Kähler surfaces

Source: https://mathoverflow.net/questions/423760, comments under the question (the question
has no answer). Discussing the geography of Hodge numbers of minimal surfaces of general
type, one commenter writes `h¹¹ - 2h¹⁰ = (5c₂ - c₁²)/6`, which another confirms, while a later
comment writes `(11c₂ - c₁²)/6`.
Credit: @yhay81

Conventions. For a compact Kähler surface write `q = h¹⁰`, `p_g = h²⁰`, `h¹¹`, `c₁²` and
`c₂`. The facts used as hypotheses are Noether's formula `12χ(𝒪) = c₁² + c₂` with
`χ(𝒪) = 1 - q + p_g`, and the topological Euler number `c₂ = 2 - 2b₁ + b₂` with the Hodge
decomposition `b₁ = 2q`, `b₂ = 2p_g + h¹¹`. All quantities are integers.

Stated here: (i) these two relations imply `6(h¹¹ - 2q) = 5c₂ - c₁²`; (ii) the alternative
`6(h¹¹ - 2q) = 11c₂ - c₁²` fails for the quintic surface in `ℙ³`
(`c₁² = 5`, `c₂ = 55`, `q = 0`, `p_g = 4`, `h¹¹ = 45`), whose numbers satisfy both relations.

Not stated: Noether's formula and the Hodge decomposition themselves, and the question's ask
(which Hodge numbers occur for minimal surfaces of general type).
-/

namespace OMA.S_mo_423760

/-- The comment's identity follows from Noether's formula and the Euler number; the other
coefficient fails for the quintic surface. -/
theorem main :
    (∀ c1sq c2 q pg h11 : ℤ, 12 * (1 - q + pg) = c1sq + c2 →
      c2 = 2 - 4 * q + 2 * pg + h11 → 6 * (h11 - 2 * q) = 5 * c2 - c1sq) ∧
    (12 * (1 - 0 + 4) = (5 : ℤ) + 55 ∧ (55 : ℤ) = 2 - 4 * 0 + 2 * 4 + 45 ∧
      6 * ((45 : ℤ) - 2 * 0) ≠ 11 * 55 - 5) := by
  sorry

end OMA.S_mo_423760
