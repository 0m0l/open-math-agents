import OMAReductions.R_oeis_a240170_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a240170.R1 at d = 10099.
  For every d ≤ 10099, p = 10099 satisfies d ≤ p with both 10099 and 10103 prime.
  The leftover is every d > 10099.
-/

namespace OMA.R_oeis_a240170_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 10099 → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

def H2 : Prop :=
  ∀ d : ℕ, 10099 < d → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

theorem H1_holds : H1 := by
  intro d hd
  exact ⟨10099, ⟨by norm_num, by norm_num⟩, hd⟩

theorem main : H1 → H2 → OMA.R_oeis_a240170_R1.H1 := by
  intro h1 h2 d
  rcases Nat.lt_or_ge 10099 d with h | h
  · exact h2 d h
  · exact h1 d h

end OMA.R_oeis_a240170_R1_H1_R1
