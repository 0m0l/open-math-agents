import OMAReductions.R_oeis_a339929_R1_H2_R1

/-!
# Reduction oeis-a339929.R1.H2.R1.H2.R1: first-scale vs larger-scale ratio bounds

The parent asks for a two-sided integer ratio bound on consecutive large
terms at every scale `k ≥ 1`. That family splits into the first scale `k = 1`
(H1) and the scales `k ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a339929_R1_H2_R1_H2_R1

open OMA.S_oeis_a339929

/-- Consecutive large terms obey the ratio bound at scale `k = 1`. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    1 * a (n + 1) ≤ (1 + 1) * a n ∧ 1 * a n ≤ (1 + 1) * a (n + 1)

/-- Consecutive large terms obey the ratio bound at every scale `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) →
    k * a (n + 1) ≤ (k + 1) * a n ∧ k * a n ≤ (k + 1) * a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact h1
  · have : 2 ≤ k := by omega
    exact h2 k this

end OMA.R_oeis_a339929_R1_H2_R1_H2_R1
