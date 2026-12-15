import OMAStatements.S_oeis_a122437
open OMA.S_oeis_a122437

theorem OMA.solution : type_of% @OMA.S_oeis_a122437.main := by
  intro h n hn d hd
  obtain ⟨hi, first⟩ := (h n hn d).mp hd
  cases d with
  | zero => exact (Nat.lt_irrefl 1 hi).elim
  | succ d =>
    let u := oddSteps n (d+1)
    have lo : 2^d ≤ 3^oddSteps n d := le_of_not_gt fun h => d.lt_succ_self.not_ge (first h)
    refine ⟨u, ?_⟩
    rw [Nat.succ_add, Nat.succ.injEq, eq_comm]
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> rw [show 6 = 3*2 by decide, mul_pow]
    · rw [pow_add]; gcongr 1; exact lo.trans (by dsimp [u, oddSteps]; gcongr <;> omega)
    · rw [Nat.add_right_comm d u 1, pow_add]; gcongr 1; exact hi
