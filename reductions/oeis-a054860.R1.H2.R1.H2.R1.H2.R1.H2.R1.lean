import OMAReductions.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 4546 < m ≤ 4*10^18 at m = 4846.
-/

namespace OMA.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 4546 < m → m ≤ 4846 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 4846 < m → m ≤ 4*10^18 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem main : H1 → H2 → OMA.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm1 hm2 he
  by_cases hle : m ≤ 4846
  · exact h1 m hm1 hle he
  · exact h2 m (by omega) hm2 he

end OMA.R_oeis_a054860_R1_H2_R1_H2_R1_H2_R1_H2_R1
