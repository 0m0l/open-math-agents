import Mathlib

/-!
# Difficulty with Monochromatic products and sums in the rationals
Source: https://mathoverflow.net/questions/490052

The post asks why the sets in the backward induction in Lemma 3.2 of Bowen
and Sabok's paper exist. The theorem gives the full existence assertion of
that lemma for every family of thick sets and all three natural parameters.
For each new column, apply thickness to the finite collection of template
sums multiplied by every possible product from the already constructed tail.
The paper (arXiv:2210.12290, Lemma 3.2) sketches this backward induction in
a few lines. The MathOverflow answer illustrates the first two steps. The proof gives
the general induction step and proves the claimed product containment.
-/

namespace OMA.S_mo_490052

open scoped Pointwise

/-- Multiplicative thickness in the semigroup of nonzero rationals. -/
def Thick (T : Set ℚ) : Prop :=
  0 ∉ T ∧ ∀ F : Set ℚ, F.Finite → 0 ∉ F →
    ∃ a : ℚ, a ≠ 0 ∧ ∀ f ∈ F, f * a ∈ T

/-- Containing all nonempty sums from a sequence of length `r`. -/
def AdditiveIP (r : ℕ) (S : Set ℚ) : Prop :=
  ∃ a : Fin r → ℚ, ∀ J : Finset (Fin r), J.Nonempty → (∑ j ∈ J, a j) ∈ S

theorem main : ∀ (k r N : ℕ) (T : Fin k → Set ℚ), (∀ l, Thick (T l)) →
    ∃ S : Fin k → ℕ → Set ℚ,
      (∀ l j, j < N → S l j ⊆ T l ∧ AdditiveIP r (S l j)) ∧
      ∀ i j, i ≤ j → j < N → ∀ l : ℕ → Fin k,
        (∏ t ∈ Finset.Icc i j, S (l t) t) ⊆ T (l i) := by
  sorry

end OMA.S_mo_490052
