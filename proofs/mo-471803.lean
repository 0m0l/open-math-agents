import OMAStatements.S_mo_471803

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, ?_, fun x => le_add_of_nonneg_right (abs_nonneg x), ?_⟩
  · exact LipschitzWith.mk_one fun x y => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  · rintro ⟨m, p, hm, hp, h⟩
    have hn (x : ℝ) : m x * p x ≠ 0 :=
      left_ne_zero_of_mul (by rw [h x]; norm_num)
    have he : (fun x => (1 + |x|) ^ 2) = fun x => 2 / (m x * p x) :=
      funext fun x => (eq_div_iff (hn x)).mpr (by rw [mul_comm]; exact h x)
    have hd : DifferentiableAt ℝ (fun x : ℝ => (1 + |x|) ^ 2) 0 := by
      rw [he]
      exact (differentiableAt_const _).div
        ((hm.differentiable (by simp) 0).mul (hp.differentiable (by simp) 0)) (hn 0)
    have hf : (fun x : ℝ => Real.sqrt ((1 + |x|) ^ 2) - 1) = abs := by
      funext x
      rw [Real.sqrt_sq (by positivity), add_sub_cancel_left]
    exact not_differentiableAt_abs_zero (hf ▸ (hd.sqrt (by norm_num)).sub_const 1)
