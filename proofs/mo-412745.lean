import OMAStatements.S_mo_412745

theorem OMA.solution : type_of% @OMA.S_mo_412745.main := by
  let q (r : ℝ) := 1 + r ^ 2
  have hq (r : ℝ) : 0 < q r := by positivity
  have hqc : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
  have hdp (s r : ℝ) : HasDerivAt (q · ^ s) (2 * r * s * q r ^ (s - 1)) r :=
    (by simpa [q] using (hasDerivAt_pow 2 r).const_add 1 : HasDerivAt q (2 * r) r).rpow_const
      (.inl (hq r).ne')
  have hr (c p : ℝ) (hc : 0 < c)
      (he : ∀ r, c ^ 2 * q r ^ (2 * p + 2) = -8 * p - 3 - 4 * p * (p + 1) * r ^ 2) :
      OMA.S_mo_412745.RadialSolution (-3 / q · ^ 2) (c * q · ^ p) := by
    have d1 (r : ℝ) : deriv (c * q · ^ p) r = 2 * c * p * r * q r ^ (p - 1) := by
      rw [((hdp p r).const_mul c).deriv]; ring
    have d2 (r : ℝ) : deriv (deriv (c * q · ^ p)) r =
        2 * c * p * q r ^ (p - 1) + 4 * c * p * (p - 1) * r ^ 2 * q r ^ (p - 2) := by
      rw [show deriv (c * q · ^ p) = fun x => 2 * c * p * x * q x ^ (p - 1) from funext d1,
        (((hasDerivAt_id' r).const_mul (2 * c * p)).fun_mul (hdp (p - 1) r)).deriv]
      ring_nf
    refine ⟨contDiff_const.mul (contDiff_iff_contDiffAt.2 fun r =>
      hqc.contDiffAt.rpow_const_of_ne (hq r).ne'),
      fun r => by simp [q], fun r => by positivity, fun r h0 => ?_, ?_⟩
    · rw [d1, d2]; dsimp only
      have h1 : q r ^ (p - 1) = q r * q r ^ (p - 2) := by
        rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add (hq r), Real.rpow_one]
      have h2 : q r ^ p = q r ^ 2 * q r ^ (p - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (hq r)]; ring_nf
      have h3 : (c * q r ^ p) ^ 3 = c * (c ^ 2 * q r ^ (2 * p + 2)) * q r ^ (p - 2) := by
        rw [mul_pow, ← Real.rpow_natCast (q r ^ p), ← Real.rpow_mul (hq r).le,
          mul_assoc, mul_assoc, ← Real.rpow_add (hq r)]; ring_nf
      rw [h3, he, h1, h2]
      have := h0.ne'; have := (hq r).ne'
      field_simp; dsimp [q]; ring
    · rw [d2]; have h0 := he 0; simp only [q] at h0 ⊢; norm_num at h0 ⊢; nlinarith
  refine ⟨(-3 / q · ^ 2), (√5 * q · ^ (-1 : ℝ)), (1 * q · ^ (-1 / 2 : ℝ)),
    contDiff_const.div (hqc.pow 2) fun r => pow_ne_zero 2 (hq r).ne',
    fun r => by simp [q],
    hr _ _ (by positivity) fun r => by norm_num,
    hr _ _ one_pos fun r => by norm_num [q], ?_⟩
  rintro ⟨a, b, t, h⟩
  have hp (r : ℝ) : 5 * q (b * r + t) = a ^ 2 * q r ^ 2 := by
    have := congrArg (· ^ 2) (h r)
    simp only [mul_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      ← Real.rpow_natCast, ← Real.rpow_mul (hq _).le] at this
    norm_num [Real.rpow_neg (hq _).le] at this
    field_simp [(hq r).ne', (hq (b * r + t)).ne'] at this
    linarith
  have ha : a ^ 2 = 0 := by
    dsimp [q] at hp
    linear_combination (-hp (-2) + 4 * hp (-1) - 6 * hp 0 + 4 * hp 1 - hp 2) / 24
  have h0 := h 0
  simp [eq_zero_of_pow_eq_zero ha, q] at h0
