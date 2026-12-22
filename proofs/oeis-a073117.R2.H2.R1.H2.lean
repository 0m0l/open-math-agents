import OMAReductions.R_oeis_a073117_R2_H2_R1

-- Step oeis-a073117.R2.H2.R1.H2
-- Credit: @shingokmg
-- Method: for n ≥ 1 the modulus n + a is positive, so the added remainder is nonnegative and
-- the sequence is monotone from index 1 on.

namespace OMA.P_oeis_a073117_R2_H2_R1_H2

open OMA.S_oeis_a073117

lemma step_le (a u : ℤ) (ha : 0 ≤ a) (n : ℕ) : b a u n ≤ b a u (n + 1) := by
  rcases n with _ | n
  · simp [b]
  · show b a u (n + 1) ≤ b a u (n + 1) + b a u (n + 1) % ((((n + 1 : ℕ)) : ℤ) + a)
    have hpos : ((((n + 1 : ℕ)) : ℤ) + a) ≠ 0 := by push_cast; omega
    have := Int.emod_nonneg (b a u (n + 1)) hpos
    linarith

end OMA.P_oeis_a073117_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a073117_R2_H2_R1.H2 := by
  intro a u ha
  refine ⟨0, fun i j _ hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (OMA.P_oeis_a073117_R2_H2_R1_H2.step_le a u ha k)
