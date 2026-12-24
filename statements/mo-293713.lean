import Mathlib

/-!
Source: https://mathoverflow.net/questions/293713
Credit: @Kay0k1

Sup-norm function lattice case: a disjoint sequence of normalized bumps attaining one gives the exact c0 basis bounds for all finite sums. The proof gives the pointwise upper bound and a sharp witness for each coefficient. It does not produce bumps in arbitrary Banach lattices or formalize completion.
-/

namespace OMA.S_mo_293713

theorem main :
  ∀ (X : Type) (f : ℕ → X → ℝ),
    (∀ i x, |f i x| ≤ 1) → (∀ i, ∃ x, f i x = 1) →
    (∀ i j x, i ≠ j → f i x ≠ 0 → f j x = 0) →
    ∀ (s : Finset ℕ) (a : ℕ → ℝ) (B : ℝ), 0 ≤ B →
    ((∀ x, |∑ i ∈ s, a i * f i x| ≤ B) ↔ ∀ i ∈ s, |a i| ≤ B) := by
  sorry

end OMA.S_mo_293713
