import OMAStatements.S_mo_485160

open OMA.S_mo_485160 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_485160.main := by
  let t (k : ℕ) := summand (k+1)
  let h := hypTerm 1 2 2 (4/3) (5/3) (1/27)
  let r (k : ℕ) : ℝ := ((k : ℝ)+2)^2 / (3*(3*k+4)*(3*k+5))
  have step (k : ℕ) : t (k+1) = t k * r k := by
    dsimp only [t, r, summand]
    rw [show 2*(k+1+1)-2 = (2*(k+1)-2)+2 by omega, dfact,
      show 3*(k+1+1) = 3*(k+1)+1+1+1 by omega,
      Nat.factorial_succ (3*(k+1)+1+1), Nat.factorial_succ (3*(k+1)+1), Nat.factorial_succ (3*(k+1)),
      Nat.factorial_succ (k+1), pow_succ (4:ℝ) (k+1)]
    rw [show 2*(k+1)-2+2 = 2*(k+1) by omega]
    push_cast
    field_simp
    ring
  have eq (k : ℕ) : t k = (2/3:ℝ) * h k := by
    induction k with
    | zero => norm_num [t,h,summand,dfact,hypTerm,Nat.factorial]
    | succ k ih =>
      rw [step, ih]
      dsimp only [h, hypTerm, r]
      field_simp
      ring
  have sum : Summable t := by
    refine summable_of_ratio_norm_eventually_le (r := 1/3) (by norm_num)
      (Eventually.of_forall fun k => ?_)
    have pos (j : ℕ) : 0 ≤ t j := by dsimp [t,summand]; positivity
    rw [Real.norm_of_nonneg (pos _), Real.norm_of_nonneg (pos _), step, mul_comm (1/3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (pos k)
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hh : Summable h := by
    apply (summable_mul_left_iff (by norm_num : (2/3:ℝ) ≠ 0)).mp
    simpa only [← eq] using sum
  change HasSum t ((2/3:ℝ) * ∑' i, h i)
  simpa only [← eq] using hh.hasSum.mul_left (2/3:ℝ)
