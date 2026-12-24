import OMAReductions.R_oeis_a095303_R1_H1_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a095303.R1.H1.R1 at cutoff = 3.
  For every cutoff ≤ 3, t = 3 and k = 3 satisfy 3^(3!) - 2 = 727 (prime),
  so 2 ≤ 727 and 727 < 727^3 = (minFac 727)^3. The leftover is every cutoff > 3.
-/

namespace OMA.R_oeis_a095303_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ cutoff : ℕ, cutoff ≤ 3 → ∃ t k : ℕ, cutoff ≤ t ∧ 2 ≤ k ∧
    2 ≤ k ^ t.factorial - 2 ∧ k ^ t.factorial - 2 < (k ^ t.factorial - 2).minFac ^ 3

def H2 : Prop :=
  ∀ cutoff : ℕ, 3 < cutoff → ∃ t k : ℕ, cutoff ≤ t ∧ 2 ≤ k ∧
    2 ≤ k ^ t.factorial - 2 ∧ k ^ t.factorial - 2 < (k ^ t.factorial - 2).minFac ^ 3

theorem H1_holds : H1 := by
  intro cutoff hc
  refine ⟨3, 3, hc, by omega, ?_, ?_⟩
  · have h : 3 ^ (3 : ℕ).factorial - 2 = 727 := by decide
    omega
  · have h : 3 ^ (3 : ℕ).factorial - 2 = 727 := by decide
    rw [h, (by norm_num : (727 : ℕ).Prime).minFac_eq]
    norm_num

theorem main : H1 → H2 → OMA.R_oeis_a095303_R1_H1_R1.H1 := by
  intro h1 h2 cutoff
  rcases Nat.lt_or_ge 3 cutoff with h | h
  · exact h2 cutoff h
  · exact h1 cutoff h

end OMA.R_oeis_a095303_R1_H1_R1_H1_R1
