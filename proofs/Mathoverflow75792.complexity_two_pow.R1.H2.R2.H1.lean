import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2

/-! The difference of squares gives a recursive upper bound for the odd predecessors. -/

open Mathoverflow75792

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R2.H1 := by
  intro j
  induction j with
  | zero => exact ⟨1, Reachable.one, by decide⟩
  | succ j ih =>
      obtain ⟨b, hb, hbound⟩ := ih
      have hpow : Reachable (2 ^ (2 ^ j)) (2 * (2 ^ j)) :=
        Reachable.pow 2 (2 ^ j) (by decide) (by positivity)
      have hmul := hb.mul (hpow.add Reachable.one)
      have hfactor :
          (2 ^ (2 ^ j) - 1) * (2 ^ (2 ^ j) + 1) = 2 ^ (2 ^ (j + 1)) - 1 := by
        rw [pow_succ 2 j, pow_mul, pow_two, Nat.sub_one_mul, Nat.mul_add, Nat.mul_one]
        omega
      rw [hfactor] at hmul
      refine ⟨_, hmul, ?_⟩
      rw [pow_succ]
      omega
