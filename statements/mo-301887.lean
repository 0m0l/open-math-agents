import Mathlib

/-!
# A quantitative exceptional-set bound for Khintchine's theorem

Source: https://mathoverflow.net/questions/301887

For `ψ(q) = q^(-α)` with `0 < α < 1/3`, the question asks for a
quantitative rate at which the measure of the set on which the count exceeds
a fixed absolute multiple of `∑_{q ≤ K} ψ(q)` tends to zero. The count uses
`0 < q < K` and `0 < p < q`, without any coprimality restriction.
This addresses the count question in the post, with absolute constants
uniform over the entire requested range of exponents.
-/

namespace OMA.S_mo_301887

open MeasureTheory

noncomputable def hits (α x : ℝ) (Q : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter fun u =>
    u.2 < u.1 ∧ |x - (u.2 : ℝ) / u.1| < (u.1 : ℝ) ^ (-α) / u.1

noncomputable def count (α x : ℝ) (K : ℕ) : ℕ := (hits α x (K - 1)).card

noncomputable def psiSum (α : ℝ) (K : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 K, (q : ℝ) ^ (-α)

/-- The exceptional measure is at most a constant times `K^(α - 1/3)`. -/
theorem main :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (α : ℝ), 0 < α → α < 1 / 3 → ∀ K : ℕ, 1 ≤ K →
        volume {x ∈ Set.Icc (0 : ℝ) 1 | c * psiSum α K < count α x K} ≤
          ENNReal.ofReal (C * (K : ℝ) ^ (α - 1 / 3)) := by
  sorry

end OMA.S_mo_301887
