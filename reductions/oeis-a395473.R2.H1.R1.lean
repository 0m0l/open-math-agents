import OMAReductions.R_oeis_a395473_R2
import Mathlib

/-!
  Threshold split for H1 of oeis-a395473.R2 at B = 4006.
  For every B ≤ 4006, p = 4007 and u = 2003 satisfy B < p, p.Prime,
  p = 2 * u + 1, Odd u, and u.Prime. The leftover is every B > 4006.
-/

namespace OMA.R_oeis_a395473_R2_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 4006 → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u : ℕ, p = 2 * u + 1 ∧ Odd u ∧
    (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r * s)

def H2 : Prop :=
  ∀ B : ℕ, 4006 < B → ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u : ℕ, p = 2 * u + 1 ∧ Odd u ∧
    (u.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ u = r * s)

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨4007, by omega, by norm_num, 2003, by norm_num, ⟨1001, by norm_num⟩, Or.inl (by norm_num)⟩

theorem main : H1 → H2 → OMA.R_oeis_a395473_R2.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 4006 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a395473_R2_H1_R1
