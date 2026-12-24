import OMAReductions.R_oeis_a336943_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a336943.R1 at B = 59.
  For B ≤ 59, n = 0 ensures that no prime p ≤ 59 with p ≡ 1 (mod 4)
  divides 44745755^4 + 2^(4*0+2).
  The leftover is every B > 59.
-/

namespace OMA.R_oeis_a336943_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 59 → ∃ n : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ B →
    ¬ p ∣ 44745755 ^ 4 + 2 ^ (4 * n + 2)

def H2 : Prop :=
  ∀ B : ℕ, 59 < B → ∃ n : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ B →
    ¬ p ∣ 44745755 ^ 4 + 2 ^ (4 * n + 2)

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨0, ?_⟩
  intro p hp hp4 hpB
  have hp59 : p ≤ 59 := le_trans hpB hB
  interval_cases p <;> first | omega | (exfalso; exact absurd hp (by decide)) | norm_num

theorem main : H1 → H2 → OMA.R_oeis_a336943_R1.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 59 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a336943_R1_H2_R1
