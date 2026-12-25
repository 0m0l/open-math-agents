import OMAStatements.S_mo_510530

open OMA.S_mo_510530

theorem OMA.solution : type_of% @OMA.S_mo_510530.main := by
  rintro ⟨s, hs⟩
  let f : ℝ → ℝ := fun x => x + x ^ 2 + x ^ 3
  have hdiff : ContDiff ℝ 2 f := by
    exact ((contDiff_id.add (contDiff_id.pow 2)).add (contDiff_id.pow 3))
  have hderiv : deriv f = fun x => 1 + 2 * x + 3 * x ^ 2 := by
    funext x
    have h := ((hasDerivAt_id' x).add (hasDerivAt_pow 2 x)).add (hasDerivAt_pow 3 x)
    change HasDerivAt f _ x at h
    rw [h.deriv]
    norm_num
  have hpos (x : ℝ) : 0 < deriv f x := by
    rw [hderiv]
    nlinarith [sq_nonneg (2 * x + 1)]
  have hsurj : Function.Surjective f := by
    intro y
    let a := |y| + 2
    have ha : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg y]
    have ha0 : 0 ≤ a := by linarith
    have hlo : f (-a) ≤ y := by
      have hprod := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)
      have hy := neg_abs_le y
      change -a + (-a) ^ 2 + (-a) ^ 3 ≤ y
      dsimp [a] at *
      nlinarith only [hprod, hy]
    have hhi : y ≤ f a := by
      have hc := pow_nonneg ha0 3
      have hy := le_abs_self y
      change y ≤ a + a ^ 2 + a ^ 3
      have hsq := sq_nonneg a
      dsimp [a] at *
      nlinarith only [hc, hy, hsq]
    have hab : -a ≤ a := by linarith
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab hdiff.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hsecond : deriv (deriv f) 0 = 2 := by
    rw [hderiv]
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul 2)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3)
    change HasDerivAt (fun x : ℝ => 1 + 2 * x + 3 * x ^ 2) _ 0 at h
    rw [h.deriv]
    norm_num
  have hf0 : f 0 = 0 := by norm_num [f]
  have hd0 : deriv f 0 = 1 := by rw [hderiv]; norm_num
  have heq := hs f hdiff ⟨(strictMono_of_deriv_pos hpos).injective, hsurj⟩
    (fun x => (hpos x).ne') 0 1 1
  rw [hsecond, hf0, hd0] at heq
  simp only [mul_one, one_mul] at heq
  linarith
