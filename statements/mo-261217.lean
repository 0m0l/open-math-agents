import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Product of two hypergeometric functions: the printed `₄F₃` formula is false

Source: https://mathoverflow.net/questions/261217, the only answer. The question asks for a
single `pFq` expressing `₂F₁(α, α+1; m; z) · ₂F₁(α, α+1; n; z)` for positive integers `m, n`
and a positive half-integer `α`. The answer claims: if `m + n = 2α + 2`, then
`₂F₁(α, α+1; m; z) ₂F₁(α, α+1; n; z) = ₄F₃(α, α+1, α+1/2, α+1; 2α+1, m, 2α−m; 4z(1−z))`.

Conventions: `poch x k = x (x+1) ⋯ (x+k−1)` is the rising factorial, and the hypergeometric
series are `₂F₁(a, b; c; z) = ∑ₖ (a)ₖ (b)ₖ / ((c)ₖ k!) zᵏ` and
`₄F₃(a₁, a₂, a₃, a₄; b₁, b₂, b₃; w) = ∑ₖ (a₁)ₖ (a₂)ₖ (a₃)ₖ (a₄)ₖ / ((b₁)ₖ (b₂)ₖ (b₃)ₖ k!) wᵏ`,
as `tsum`s over `ℕ`. A positive half-integer is `j + 1/2` with `j : ℕ`. The claim is stated for
`2α − m > 0` (so that no lower parameter vanishes) and `0 < z < 1/4`, where all three series
converge absolutely (`0 < 4z(1−z) < 3/4`).

Stated here: the claim exactly as printed in the answer (it is false: `α = 3/2`, `m = 2`,
`n = 3`, `z = 1/10` is a counterexample).

Credit: @yhay81

Not stated here: the identity with last lower parameter `n = 2α + 2 − m` in place of `2α − m`
(Orr-type formula; the printed `2α − m` looks like a misprint), and the question's request for
a single-`pFq` formula for general `m, n`.
-/

namespace OMA.S_mo_261217

/-- The rising factorial `(x)ₖ = x (x+1) ⋯ (x+k−1)`. -/
def poch (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (x + i)

/-- The Gauss hypergeometric series `₂F₁(a, b; c; z)`. -/
noncomputable def F21 (a b c z : ℝ) : ℝ :=
  ∑' k : ℕ, poch a k * poch b k / (poch c k * k.factorial) * z ^ k

/-- The hypergeometric series `₄F₃(a₁, a₂, a₃, a₄; b₁, b₂, b₃; w)`. -/
noncomputable def F43 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ w : ℝ) : ℝ :=
  ∑' k : ℕ, poch a₁ k * poch a₂ k * poch a₃ k * poch a₄ k /
    (poch b₁ k * poch b₂ k * poch b₃ k * k.factorial) * w ^ k

theorem main : ∀ (α : ℝ) (m n : ℕ), (∃ j : ℕ, α = j + 1 / 2) → 0 < m → 0 < n →
    (m : ℝ) + n = 2 * α + 2 → 0 < 2 * α - m → ∀ z : ℝ, 0 < z → z < 1 / 4 →
      F21 α (α + 1) m z * F21 α (α + 1) n z =
        F43 α (α + 1) (α + 1 / 2) (α + 1) (2 * α + 1) m (2 * α - m) (4 * z * (1 - z)) := by
  sorry

end OMA.S_mo_261217
