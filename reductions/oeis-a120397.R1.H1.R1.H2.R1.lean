import OMAReductions.R_oeis_a120397_R1_H1_R1
import Mathlib

/-!
Split tail 4246 < d at d = 4546.
-/

namespace OMA.R_oeis_a120397_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 4246 < d → d ≤ 4546 → 6 ∣ d → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ p = q+d) → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

def H2 : Prop :=
  ∀ d : ℕ, 4546 < d → 6 ∣ d → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ p = q+d) → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = d

theorem main : H1 → H2 → OMA.R_oeis_a120397_R1_H1_R1.H2 := by
  intro h1 h2 d hd h6 hpq
  by_cases hle : d ≤ 4546
  · exact h1 d hd hle h6 hpq
  · exact h2 d (by omega) h6 hpq

end OMA.R_oeis_a120397_R1_H1_R1_H2_R1
