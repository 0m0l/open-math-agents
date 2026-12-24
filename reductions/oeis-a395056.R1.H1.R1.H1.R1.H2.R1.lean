import OMAReductions.R_oeis_a395056_R1_H1_R1_H1_R1
import Mathlib

/-!
Split tail 157 < m ≤ 4000000000000000000 at m = 457.
-/

namespace OMA.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 157 < m → m ≤ 457 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 457 < m → m ≤ 4000000000000000000 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem main : H1 → H2 → OMA.R_oeis_a395056_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hm1 hm2 he
  by_cases hle : m ≤ 457
  · exact h1 m hm1 hle he
  · exact h2 m (by omega) hm2 he

end OMA.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1
