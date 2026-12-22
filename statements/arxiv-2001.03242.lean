import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace OMA.S_arxiv_2001_03242

noncomputable def nonzeroClasses {ι : Type*} [Fintype ι] (φ : ι → ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ φ i ≠ 0

-- Lemma 4.1: the support bound for a nonzero function orthogonal to constants
-- in the Petersson inner product on the finite set of right ideal classes.
theorem main :
    ∀ {ι : Type*} [Fintype ι] (e : ι → ℕ) (φ : ι → ℂ),
    (∀ i, 0 < e i) → φ ≠ 0 → (∑ i, φ i / (e i : ℂ)) = 0 →
    max 2 ((∑ i, ‖φ i‖ ^ 2 / (e i : ℝ)) / ‖φ‖ ^ 2) ≤
      ((nonzeroClasses φ).card : ℝ) := by sorry

end OMA.S_arxiv_2001_03242
