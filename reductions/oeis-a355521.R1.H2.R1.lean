import OMAReductions.R_oeis_a355521_R1

/-!
Split tail 271 < n at n = 600.
-/

namespace OMA.R_oeis_a355521_R1_H2_R1

open OMA.S_oeis_a355521

def H1 : Prop :=
  ∀ n : ℕ, 271 < n → n ≤ 600 → n.Prime → IsRepresentable n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n.Prime → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a355521_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases hle : n ≤ 600
  · exact h1 n hn hle hp
  · exact h2 n (by omega) hp

end OMA.R_oeis_a355521_R1_H2_R1
