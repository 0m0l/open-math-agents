import OMAStatements.S_mo_412745

theorem OMA.solution : type_of% @OMA.S_mo_412745.main := by
  let q (r : ℝ) : ℝ := 1 + r ^ 2
  let s (r : ℝ) : ℝ := Real.sqrt (q r)
  let k : ℝ := Real.sqrt 5
  let f (r : ℝ) : ℝ := -3 / q r ^ 2
  let u (r : ℝ) : ℝ := k / q r
  let g (r : ℝ) : ℝ := 1 / s r
  have hq_pos (r : ℝ) : 0 < q r := by
    dsimp [q]
    positivity
  have hq_ne (r : ℝ) : q r ≠ 0 := (hq_pos r).ne'
  have hs_pos (r : ℝ) : 0 < s r := Real.sqrt_pos.2 (hq_pos r)
  have hs_ne (r : ℝ) : s r ≠ 0 := (hs_pos r).ne'
  have hs_sq (r : ℝ) : s r ^ 2 = q r := Real.sq_sqrt (hq_pos r).le
  have hk_pos : 0 < k := Real.sqrt_pos.2 (by norm_num)
  have hk_sq : k ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hk_cube : k ^ 3 = 5 * k := by rw [pow_succ, hk_sq]
  have hq_even : Function.Even q := by
    intro r
    simp [q]
  have hq_smooth : ContDiff ℝ 2 q := by
    dsimp [q]
    fun_prop
  have hs_smooth : ContDiff ℝ 2 s := hq_smooth.sqrt hq_ne
  have hq_deriv (r : ℝ) : HasDerivAt q (2 * r) r := by
    simpa [q] using (hasDerivAt_pow 2 r).const_add 1
  have hs_deriv (r : ℝ) : HasDerivAt s (r / s r) r := by
    convert (hq_deriv r).sqrt (hq_ne r) using 1
    change r / s r = (2 * r) / (2 * s r)
    field_simp [hs_ne r]
  have hu_deriv (r : ℝ) : deriv u r = -(2 * k * r) / q r ^ 2 := by
    have h := ((hasDerivAt_const r k).div (hq_deriv r) (hq_ne r)).deriv
    change deriv u r = (0 * q r - k * (2 * r)) / q r ^ 2 at h
    rw [h]
    ring
  have hu_second (r : ℝ) :
      deriv (deriv u) r = -(2 * k) / q r ^ 2 + 8 * k * r ^ 2 / q r ^ 3 := by
    rw [show deriv u = (fun x => -(2 * k * x) / q x ^ 2) from funext hu_deriv]
    have hnum := (hasDerivAt_const_mul (x := r) (2 * k)).fun_neg
    rw [(hnum.fun_div ((hq_deriv r).fun_pow 2) (pow_ne_zero _ (hq_ne r))).deriv]
    field_simp [hq_ne r]
    ring
  have hg_deriv (r : ℝ) : deriv g r = -r / s r ^ 3 := by
    have h := ((hasDerivAt_const r (1 : ℝ)).div (hs_deriv r) (hs_ne r)).deriv
    change deriv g r = (0 * s r - 1 * (r / s r)) / s r ^ 2 at h
    rw [h]
    field_simp [hs_ne r]
    ring
  have hg_second (r : ℝ) :
      deriv (deriv g) r = -1 / s r ^ 3 + 3 * r ^ 2 / s r ^ 5 := by
    rw [show deriv g = (fun x => -x / s x ^ 3) from funext hg_deriv]
    have hnum := (hasDerivAt_id' r).fun_neg
    rw [(hnum.fun_div ((hs_deriv r).fun_pow 3) (pow_ne_zero _ (hs_ne r))).deriv]
    field_simp [hs_ne r]
    ring
  have hu_pos (r : ℝ) : 0 < u r := div_pos hk_pos (hq_pos r)
  refine ⟨f, u, g, contDiff_const.div (hq_smooth.pow 2) (fun r => pow_ne_zero _ (hq_ne r)),
    fun r => by simp [f, hq_even r], ?_, ?_, ?_⟩
  · refine ⟨contDiff_const.div hq_smooth hq_ne, fun r => by simp [u, hq_even r], hu_pos, ?_, ?_⟩
    · intro r hr
      simp only [hu_deriv, hu_second, f, u, div_pow, hk_cube]
      field_simp [hq_ne r, hr.ne']
      dsimp [q]
      ring
    · norm_num [hu_second, f, u, q, hk_cube]
      ring
  · refine ⟨contDiff_const.div hs_smooth hs_ne, fun r => by simp [g, s, hq_even r],
      fun r => one_div_pos.2 (hs_pos r), ?_, ?_⟩
    · intro r hr
      have hnum : 4 * s r ^ 2 - 3 * r ^ 2 - 3 = s r ^ 2 := by
        rw [hs_sq]
        dsimp [q]
        ring
      simp only [hg_deriv, hg_second, f, g, ← hs_sq r]
      calc
        _ = (4 * s r ^ 2 - 3 * r ^ 2 - 3) / s r ^ 5 := by
          field_simp [hs_ne r, hr.ne']
          ring
        _ = _ := by
          rw [hnum]
          field_simp [hs_ne r]
    · rw [hg_second]
      norm_num [f, g, s, q]
  · rintro ⟨a, b, t, h⟩
    have hpoly (r : ℝ) : 5 * q (b * r + t) = a ^ 2 * q r ^ 2 := by
      have hdiv : k / q r = a / s (b * r + t) := by
        simpa only [u, g, mul_one_div] using h r
      have hcross := (div_eq_div_iff (hq_ne r) (hs_ne (b * r + t))).mp hdiv
      have hsq : (k * s (b * r + t)) ^ 2 = (a * q r) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) hcross
      simpa only [mul_pow, hk_sq, hs_sq] using hsq
    -- The fourth difference annihilates the quadratic and extracts the quartic term.
    have ha : 0 = 24 * a ^ 2 := by
      dsimp [q] at hpoly
      linear_combination hpoly (-2) - 4 * hpoly (-1) + 6 * hpoly 0 -
        4 * hpoly 1 + hpoly 2
    have ha_zero : a = 0 := eq_zero_of_pow_eq_zero (by linarith : a ^ 2 = 0)
    have h0 := h 0
    rw [ha_zero, zero_mul] at h0
    exact (hu_pos 0).ne' h0
