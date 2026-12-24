import OMAReductions.R_oeis_a120292_R1_H1_R1_H1_R1
import Mathlib

/-!
Split tail 4245 < t at t = 4545.
-/

namespace OMA.R_oeis_a120292_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 4245 < t → t ≤ 4545 → t.Prime → ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3

def H2 : Prop :=
  ∀ t : ℕ, 4545 < t → t.Prime → ∃ q : ℕ, q.Prime ∧ t ∣ q+1 ∧ q^2 ≤ 8 * t^3

theorem main : H1 → H2 → OMA.R_oeis_a120292_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t ht hp
  by_cases hle : t ≤ 4545
  · exact h1 t ht hle hp
  · exact h2 t (by omega) hp

end OMA.R_oeis_a120292_R1_H1_R1_H1_R1_H2_R1
