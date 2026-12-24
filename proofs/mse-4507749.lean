import OMAStatements.S_mse_4507749

-- Problem: mse-4507749
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ => 1/((k:ℝ)+1)^(n+2)) := by
    intro n
    have h := (Real.summable_one_div_nat_pow (p := n+2)).2 (by omega)
    have h2 := (summable_nat_add_iff 1).2 h
    refine h2.congr (fun k => ?_)
    push_cast
    rfl
  have e1 : ∀ n : ℕ, ENNReal.ofReal (OMA.S_mse_4507749.zeta (n+2)/(Nat.factorial (n+2):ℝ))
      = ∑' k : ℕ, ENNReal.ofReal ((1/((k:ℝ)+1))^(n+2)/(Nat.factorial (n+2):ℝ)) := by
    intro n
    unfold OMA.S_mse_4507749.zeta
    rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
    · congr 1
      funext k
      rw [one_div_pow]
    · intro k
      positivity
    · exact (hsum n).div_const _
  simp only [e1]
  rw [ENNReal.tsum_comm]
  congr 1
  funext k
  have hx : (0:ℝ) ≤ 1/((k:ℝ)+1) := by positivity
  generalize 1/((k:ℝ)+1) = x at hx
  have hs := Real.summable_pow_div_factorial x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((summable_nat_add_iff 2).2 hs)]
  congr 1
  have h1 := hs.sum_add_tsum_nat_add 2
  have h2 : ∑' n : ℕ, x^n/(n.factorial:ℝ) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  rw [h2] at h1
  simp [Finset.sum_range_succ] at h1
  linarith
