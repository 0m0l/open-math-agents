import OMAStatements.S_mo_282469

theorem OMA.solution : type_of% @OMA.S_mo_282469.main := by
  intro z w hzw r u poch term
  have hr : r = dist z w := by
    unfold r
    rw [← Complex.dist_eq, ← UpperHalfPlane.cosh_dist, Real.arcosh_cosh dist_nonneg]
  have hq : 1 - u = ‖((z : ℂ) - w) / ((z : ℂ) - star (w : ℂ))‖ ^ 2 := by
    unfold u
    rw [sub_sub_cancel, hr, UpperHalfPlane.tanh_half_dist, norm_div,
      Complex.dist_eq, Complex.dist_eq]
    rfl
  have hd : ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 =
      ‖(z : ℂ) - w‖ ^ 2 + 4 * z.im * w.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_im]
    ring
  have hn : 0 < ‖(z : ℂ) - w‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (UpperHalfPlane.coe_injective.ne hzw))) _
  have hp : 0 < 4 * z.im * w.im := by positivity
  have hu : u = 4 * z.im * w.im / ‖(z : ℂ) - star (w : ℂ)‖ ^ 2 := by
    rw [← sub_sub_cancel 1 u, hq, norm_div, div_pow, hd,
      one_sub_div (add_pos hn hp).ne', add_sub_cancel_left]
  have hu0 : 0 < u := by rw [hu, hd]; exact div_pos hp (add_pos hn hp)
  have hu1 : u < 1 := by
    rw [hu, hd, div_lt_one (add_pos hn hp)]
    exact lt_add_of_pos_left _ hn
  have p1 (n : ℕ) : poch 1 n = n.factorial := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [show poch 1 (n + 1) = poch 1 n * (1 + (n : ℝ)) from Finset.prod_range_succ _ _]
      rw [ih, Nat.factorial_succ]
      push_cast
      ring
  have p2 (n : ℕ) : poch 2 n = (n + 1).factorial := by
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [show poch 2 (n + 1) = poch 2 n * (2 + (n : ℝ)) from Finset.prod_range_succ _ _]
      rw [ih, Nat.factorial_succ (n + 1)]
      push_cast
      ring
  have hs : HasSum term (-Real.log (1 - u) / u) := by
    have H := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |u| < 1 by rwa [abs_of_pos hu0])).div_const u
    refine H.congr_fun ?_
    intro n
    dsimp only [term]
    rw [p1, p2, Nat.factorial_succ, pow_succ]
    push_cast
    have hf : 0 < (n.factorial : ℝ) := by positivity
    field_simp
  refine ⟨hu0, hu1, hu, hq, hs.summable, ?_⟩
  rw [hs.tsum_eq, hq, Real.log_pow, Real.Gamma_one, Real.Gamma_two]
  push_cast
  field_simp
  ring
