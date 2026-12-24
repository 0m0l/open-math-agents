import OMAStatements.S_arxiv_2007_00606

open OMA.S_arxiv_2007_00606

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_00606.main := by
  intro R h c hR hh
  have hpos : 0 < h ^ 2 + R ^ 2 := by positivity
  have hL : LL R h ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hL2 : LL R h ^ 2 = h ^ 2 + R ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hs (s t : ℝ) :
      HasDerivAt (fun x : ℝ => (x - a1 R h c * t) / LL R h) (1 / LL R h) s :=
    ((hasDerivAt_id' s).sub_const _).div_const _
  have ht (s t : ℝ) :
      HasDerivAt (fun x : ℝ => (s - a1 R h c * x) / LL R h)
        (-a1 R h c / LL R h) t :=
    ((hasDerivAt_const_mul (x := t) (a1 R h c)).const_sub s).div_const _
  have hx (s t : ℝ) :
      ds (gx R h c) s t = -(R / LL R h) * Real.sin ((s - a1 R h c * t) / LL R h) := by
    unfold ds gx
    rw [((hs s t).cos.const_mul R).deriv]
    ring
  have hy (s t : ℝ) :
      ds (gy R h c) s t = (R / LL R h) * Real.cos ((s - a1 R h c * t) / LL R h) := by
    unfold ds gy
    rw [((hs s t).sin.const_mul R).deriv]
    ring
  have hz (s t : ℝ) : ds (gz R h c) s t = h / LL R h :=
    (((hasDerivAt_const_mul (x := s) h).add_const (b1 R h c * t)).div_const _).deriv
  have hxx (s t : ℝ) :
      ds (ds (gx R h c)) s t =
        -(R / LL R h) * (Real.cos ((s - a1 R h c * t) / LL R h) * (1 / LL R h)) := by
    unfold ds at *
    simp only [hx]
    exact ((hs s t).sin.const_mul (-(R / LL R h))).deriv
  have hyy (s t : ℝ) :
      ds (ds (gy R h c)) s t =
        (R / LL R h) * (-Real.sin ((s - a1 R h c * t) / LL R h) * (1 / LL R h)) := by
    unfold ds at *
    simp only [hy]
    exact ((hs s t).cos.const_mul (R / LL R h)).deriv
  have hzz (s t : ℝ) : ds (ds (gz R h c)) s t = 0 := by
    unfold ds at *
    simp only [hz, deriv_const]
  have htx (s t : ℝ) : dt (gx R h c) s t =
      R * (-Real.sin ((s - a1 R h c * t) / LL R h) * (-a1 R h c / LL R h)) :=
    ((ht s t).cos.const_mul R).deriv
  have hty (s t : ℝ) : dt (gy R h c) s t =
      R * (Real.cos ((s - a1 R h c * t) / LL R h) * (-a1 R h c / LL R h)) :=
    ((ht s t).sin.const_mul R).deriv
  have htz (s t : ℝ) : dt (gz R h c) s t = b1 R h c / LL R h :=
    (((hasDerivAt_const_mul (x := t) (b1 R h c)).const_add (h * s)).div_const _).deriv
  intro s t
  rw [hx, hy, hz, hxx, hyy, hzz, htx, hty, htz]
  have trig := Real.sin_sq_add_cos_sq ((s - a1 R h c * t) / LL R h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hL]
    linear_combination R ^ 2 * trig - hL2
  · unfold a1
    field_simp [hL]
    <;> ring
  · unfold a1
    field_simp [hL]
    <;> ring
  · unfold b1
    field_simp [hL]
    linear_combination -c * trig
