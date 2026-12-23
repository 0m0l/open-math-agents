import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3

-- Reduction Erdos325.erdos_325.variants.weaker.R3.H1.R1 of step Erdos325.erdos_325.variants.weaker.R3.H1
-- Credit: @Genovia35

/-!
Split the disjoint-collision bound `D_k(B) = O(B^(3 + ε))` by the exponent.

* `H1` (cubes, `k = 3`): the cubic sixth-moment problem (Hooley). Known unconditionally only with
  exponent `7/2`, and `3 + ε` conditionally (Hooley; V. Y. Wang, arXiv:2108.03398).
* `H2` (`4 ≤ k < 26`): higher powers, where determinant-method bounds (Heath-Brown, Salberger,
  Browning) apply and different tools are needed from the cubic case.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ 3) = ∑ l, p.2 l ^ 3 ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 + ε)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ k : ℕ, 4 ≤ k → k < 26 → ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 + ε)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R3.H1 := by
  intro h1 h2 ε hε k hk3 hk26
  rcases Nat.eq_or_lt_of_le hk3 with h | h
  · subst h
    exact h1 ε hε
  · exact h2 ε hε k h hk26

end OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1
