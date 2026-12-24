import OMAReductions.R_oeis_a092959_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a092959.R1 at k = 2.
  For each k ≤ 2, we exhibit positive a, d and r such that (∏_{i < 2k+1} (a + i*d)) + 1 = r * r.
  The leftover is every k > 2.
-/

namespace OMA.R_oeis_a092959_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, k ≤ 2 → ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ IsSquare ((∏ i ∈ Finset.range (2 * k + 1), (a + i * d)) + 1)

def H2 : Prop := ∀ k : ℕ, 2 < k → ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ IsSquare ((∏ i ∈ Finset.range (2 * k + 1), (a + i * d)) + 1)

theorem H1_holds : H1 := by
  intro k hk
  interval_cases k
  · exact ⟨3, 1, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨2, 1, by norm_num, by norm_num, ⟨5, by decide⟩⟩
  · exact ⟨1, 1, by norm_num, by norm_num, ⟨11, by decide⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a092959_R1.H1 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 2 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a092959_R1_H1_R1
