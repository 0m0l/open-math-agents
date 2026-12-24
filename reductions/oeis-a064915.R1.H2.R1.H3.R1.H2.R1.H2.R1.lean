import OMAReductions.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Split tail 212 < m at m = 512.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 212 < m → m ≤ 512 → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

def H2 : Prop :=
  ∀ m : ℕ, 512 < m → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hm hd
  by_cases hle : m ≤ 512
  · exact h1 m hm hle hd
  · exact h2 m (by omega) hd

end OMA.R_oeis_a064915_R1_H2_R1_H3_R1_H2_R1_H2_R1
