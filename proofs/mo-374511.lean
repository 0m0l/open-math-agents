import OMAStatements.S_mo_374511

open OMA.S_mo_374511
open Filter Topology

theorem p1_aux (n : ℕ) : ∏ i ∈ Finset.range n, (1 + (i:ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem p2_aux (n : ℕ) : ∏ i ∈ Finset.range n, (2 + (i:ℝ)) = ((n+1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k+1)]
    push_cast
    ring

theorem M12_eq (x : ℝ) (hx : x ≠ 0) : M 1 2 x = (Real.exp x - 1) / x := by
  have hexp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := (hasSum_nat_add_iff' 1).mpr hexp
  rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have h2 := h1.div_const x
  have key : ∀ n : ℕ, (∏ i ∈ Finset.range n, (1 + (i:ℝ))) / (∏ i ∈ Finset.range n, (2 + (i:ℝ)))
      * x ^ n / (n.factorial : ℝ) = x ^ (n + 1) / ((n + 1).factorial : ℝ) / x := by
    intro n
    have p1 := p1_aux n
    have p2 := p2_aux n
    rw [p1, p2, Nat.factorial_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  unfold M
  simp_rw [key]
  exact h2.tsum_eq

theorem q_eq (x : ℝ) (hx : x ≠ 0) :
    M 1 2 x / (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1)) =
      1 - Real.exp (-x) := by
  rw [M12_eq x hx, Real.Gamma_two, Real.Gamma_one, div_one, mul_one,
    show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_374511.main := by
  have hbot : Tendsto (fun x : ℝ => M 1 2 x /
        (Real.exp x * x ^ ((1 : ℝ) - 2) * (Real.Gamma 2 / Real.Gamma 1))) atBot atBot := by
    refine (tendsto_congr' (f₂ := fun x => 1 - Real.exp (-x)) ?_).mpr ?_
    · filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
      exact q_eq x hx.ne
    · have h : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
        Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_left _ (1:ℝ) (tendsto_neg_atTop_atBot.comp h)
  refine ⟨?_, hbot, ?_⟩
  · refine (tendsto_congr' (f₂ := fun x => 1 - Real.exp (-x)) ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact q_eq x hx.ne'
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  · intro h
    exact not_tendsto_nhds_of_tendsto_atBot hbot 1 (h.mono_left atBot_le_cocompact)
