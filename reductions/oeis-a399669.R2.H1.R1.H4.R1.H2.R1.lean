import OMAReductions.R_oeis_a399669_R2_H1_R1_H4_R1
import Mathlib

/-!
Split tail 15150 < n at n = 15450.
-/

namespace OMA.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 15150 < n → n ≤ 15450 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 15450 < n → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

theorem main : H1 → H2 → OMA.R_oeis_a399669_R2_H1_R1_H4_R1.H2 := by
  intro h1 h2 n hn h3 hnp
  by_cases hle : n ≤ 15450
  · exact h1 n hn hle h3 hnp
  · exact h2 n (by omega) h3 hnp

end OMA.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1
