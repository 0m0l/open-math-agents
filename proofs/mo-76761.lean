import OMAStatements.S_mo_76761

open OMA.S_mo_76761

theorem OMA.solution : type_of% @OMA.S_mo_76761.main := by
  rintro ⟨steps, trace, h0, hstep, hout, C, hC, hev⟩
  have hlen : ∀ n t, (trace n t).length ≤ t := by
    intro n t
    induction t with
    | zero => simp [h0 n]
    | succ t ih => have := hstep n t; omega
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ :=
    ((hev.and (htend.eventually (Filter.eventually_gt_atTop C))).and
      (Filter.eventually_gt_atTop 0)).exists
  have hn : n ≤ steps n := by
    have := hlen n (steps n)
    rw [(hout n).1] at this
    exact this
  have hnR : (n : ℝ) ≤ steps n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h3
  have hL : 0 < Real.log (Real.log (n : ℝ)) := lt_trans hC h2
  have key : C * ((n : ℝ) / Real.log (Real.log (n : ℝ))) < n := by
    rw [mul_div_assoc', div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left h2 hnpos |>.trans_le' (le_of_eq (mul_comm _ _))
  linarith
