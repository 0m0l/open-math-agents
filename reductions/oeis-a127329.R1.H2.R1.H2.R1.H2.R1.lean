import OMAReductions.R_oeis_a127329_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 24149 < q at q = 24449.
-/

namespace OMA.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 24149 < q → q ≤ 24449 → q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

def H2 : Prop :=
  ∀ q : ℕ, 24449 < q → q.Prime → 5 ≤ q → q % 6 = 5 → ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a127329_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q hq hp h5 hm
  by_cases hle : q ≤ 24449
  · exact h1 q hq hle hp h5 hm
  · exact h2 q (by omega) hp h5 hm

end OMA.R_oeis_a127329_R1_H2_R1_H2_R1_H2_R1
