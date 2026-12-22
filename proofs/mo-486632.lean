import OMAStatements.S_mo_486632

open OMA.S_mo_486632 Real

namespace OMA.P_mo_486632

noncomputable def R (u : ℝ) := arcosh (sqrt 10 * cosh (u - 10))

lemma sq10 : sqrt (10 : ℝ) ^ 2 = 10 := sq_sqrt (by norm_num)

lemma root_bounds : 1 < sqrt (10 : ℝ) ∧ sqrt (10 : ℝ) ≤ 4 := by
  have h := sq10
  have hn := sqrt_nonneg (10 : ℝ)
  constructor <;> nlinarith

lemma wbound (u : ℝ) : 1 ≤ sqrt 10 * cosh (u - 10) := by
  have h := one_le_cosh (u - 10)
  nlinarith [root_bounds.1, mul_nonneg (show 0 ≤ sqrt (10 : ℝ) - 1 by linarith [root_bounds.1]) (show 0 ≤ cosh (u - 10) - 1 by linarith)]

lemma rnonneg (u : ℝ) : 0 ≤ R u := arcosh_nonneg (wbound u)

lemma abssinh (x : ℝ) : |sinh x| ≤ cosh x := by
  have h := cosh_sq_sub_sinh_sq x
  rw [← sq_abs (sinh x)] at h
  nlinarith [abs_nonneg (sinh x), cosh_pos x]

lemma r_bounds (u : ℝ) : |u - 10| ≤ R u ∧ R u ≤ |u - 10| + 3 := by
  have e := add_one_le_exp (1 : ℝ)
  have e3 : exp (3 : ℝ) = exp 1 ^ 3 := by
    simpa using exp_nat_mul (1 : ℝ) 3
  have he : 8 ≤ exp (3 : ℝ) := by
    rw [e3]
    have h : 2 ≤ exp (1 : ℝ) := by linarith
    exact_mod_cast (pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) h 3)
  have hc : 4 ≤ cosh (3 : ℝ) := by rw [cosh_eq]; linarith [exp_pos (-3 : ℝ)]
  have ha := abs_nonneg (u - 10)
  have h1 := one_le_cosh |u - 10|
  have h2 := cosh_pos |u - 10|
  have hs := sinh_nonneg_iff.mpr ha
  constructor
  · unfold R
    rw [← arcosh_cosh ha, arcosh_le_arcosh (cosh_pos _) (by positivity), cosh_abs]
    nlinarith [mul_nonneg (show 0 ≤ sqrt (10 : ℝ) - 1 by linarith [root_bounds.1]) (cosh_pos (u - 10)).le]
  · unfold R
    rw [← arcosh_cosh (show 0 ≤ |u - 10| + 3 by positivity), arcosh_le_arcosh (by positivity) (cosh_pos _), cosh_add, cosh_abs]
    have hm := mul_nonneg (show 0 ≤ cosh (3 : ℝ) - sqrt 10 by linarith [root_bounds.2]) (cosh_pos (u - 10)).le
    nlinarith [mul_nonneg hs (sinh_nonneg_iff.mpr (by norm_num : (0 : ℝ) ≤ 3))]

lemma r_lip (u : ℝ) (hu : 0 ≤ u) : R 0 ≤ R u + u := by
  have hc := cosh_arcosh (wbound u)
  change cosh (R u) = _ at hc
  have hs := cosh_sq_sub_sinh_sq (R u)
  rw [hc] at hs
  have hq := cosh_sq_sub_sinh_sq (u - 10)
  have hh : sinh (R u) ^ 2 = (sqrt 10 * sinh (u - 10)) ^ 2 + 9 := by
    rw [mul_pow, sq10] at hs
    rw [mul_pow, sq10]
    linarith
  have hb : sqrt 10 * -sinh (u - 10) ≤ sinh (R u) := by
    have hn := sinh_nonneg_iff.mpr (rnonneg u)
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < sqrt 10 * -sinh (u - 10) + sinh (R u) by linarith)]
  change arcosh (sqrt 10 * cosh (0-10)) ≤ R u + u
  rw [← arcosh_cosh (show 0 ≤ R u + u by linarith [rnonneg u]), arcosh_le_arcosh (by positivity) (cosh_pos _)]
  change sqrt 10 * cosh (0 - 10) ≤ cosh (R u + u)
  rw [show (0 : ℝ) - 10 = (u - 10) - u by ring, cosh_sub, cosh_add, hc]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sinh_nonneg_iff.mpr hu)]

lemma hnorm (x : ℝ) :
    3 * cosh x ≤ sqrt (sinh x ^ 2 + (3 * cosh x) ^ 2) ∧
    sqrt (sinh x ^ 2 + (3 * cosh x) ^ 2) ≤ sqrt 10 * cosh x := by
  have h := cosh_sq_sub_sinh_sq x
  constructor
  · apply le_sqrt_of_sq_le
    nlinarith
  · apply (sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, sq10]
    nlinarith

lemma horizontal_bounds (u v : ℝ) :
    (4/5 : ℝ) ≤ horizontalCosAtOrigin (path u) (path v) ∧
    horizontalCosAtOrigin (path u) (path v) ≤ 10/9 := by
  unfold horizontalCosAtOrigin path
  dsimp
  have h1 := hnorm (u - 10)
  have h2 := hnorm (v - 10)
  have hp : 0 < sqrt (sinh (u - 10)^2 + (3*cosh (u - 10))^2) *
      sqrt (sinh (v - 10)^2 + (3*cosh (v - 10))^2) := by positivity
  have ha := mul_le_mul (abssinh (u - 10)) (abssinh (v - 10)) (abs_nonneg _) (cosh_pos _).le
  rw [← abs_mul, abs_le] at ha
  have hl := mul_le_mul h1.1 h2.1 (by positivity) (sqrt_nonneg _)
  have hh := mul_le_mul h1.2 h2.2 (sqrt_nonneg _) (by positivity)
  have hh' : sqrt 10 * cosh (u - 10) * (sqrt 10 * cosh (v - 10)) = 10 * cosh (u - 10) * cosh (v - 10) := by
    rw [show sqrt 10 * cosh (u - 10) * (sqrt 10 * cosh (v - 10)) = sqrt 10 ^ 2 * cosh (u - 10) * cosh (v - 10) by ring, sq10]
  rw [hh'] at hh
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [ha.1]
  · apply (div_le_iff₀ hp).2
    linarith [ha.2]

lemma dist_origin (u : ℝ) :
    productDistance origin (path u) = sqrt (R u ^ 2 + (1 + 100*u)^2) := by
  simp [productDistance, origin, path, R]
  congr 1
  ring

lemma speed_pos : 0 < speed := by unfold speed; positivity

lemma ray_scale (u : ℝ) : ray (u * speed) = path u := by
  unfold ray
  rw [mul_div_cancel_right₀ _ speed_pos.ne']

lemma cos_path (u : ℝ) :
    cosineAtOrigin (path 0) (path u) =
      (R 0 * R u * horizontalCosAtOrigin (path 0) (path u) + (1 + 100*u)) /
      (sqrt (R 0^2 + 1) * sqrt (R u^2 + (1+100*u)^2)) := by
  simp [cosineAtOrigin, R, path, horizontalCosAtOrigin]

lemma angle_cmp :
    arccos (cosineAtOrigin (path 0) (path 100)) <
      arccos (cosineAtOrigin (path 0) (path 10)) := by
  let a := R 0
  let b := R 10
  let c := R 100
  let h := horizontalCosAtOrigin (path 0) (path 10)
  let k := horizontalCosAtOrigin (path 0) (path 100)
  let A := sqrt (a^2+1)
  let B := sqrt (b^2+1001^2)
  let C := sqrt (c^2+10001^2)
  have ha : 10 ≤ a ∧ a ≤ 13 := by norm_num [a] at ⊢; have q := r_bounds 0; norm_num at q; exact q
  have hb : 0 ≤ b ∧ b ≤ 3 := by simpa [b] using r_bounds 10
  have hc : 90 ≤ c ∧ c ≤ 93 := by norm_num [c] at ⊢; have q := r_bounds 100; norm_num at q; exact q
  have hh : 4/5 ≤ h ∧ h ≤ 10/9 := horizontal_bounds 0 10
  have hk : 4/5 ≤ k ∧ k ≤ 10/9 := horizontal_bounds 0 100
  have hA : 10 ≤ A := by apply le_sqrt_of_sq_le; nlinarith [ha.1]
  have hB : 1001 ≤ B := by apply le_sqrt_of_sq_le; nlinarith
  have hC : 10001 ≤ C := by apply le_sqrt_of_sq_le; nlinarith
  have hC' : C ≤ 10094 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ 93 + c by linarith [hc.1])]
  have n1 : a*b*h + 1001 < 1051 := by
    have m := mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 13)
    have m' := mul_le_mul m hh.2 (show 0 ≤ h by linarith [hh.1]) (by norm_num : (0:ℝ) ≤ 13*3)
    linarith
  have n2 : 10721 ≤ a*c*k + 10001 := by
    have m := mul_le_mul ha.1 hc.1 (by norm_num : (0:ℝ) ≤ 90) (show 0 ≤ a by linarith [ha.1])
    have m' := mul_le_mul m hk.1 (by norm_num : (0:ℝ) ≤ 4/5) (show 0 ≤ a*c by positivity)
    linarith
  have n3 : a*c*k + 10001 ≤ 12000 := by
    have m := mul_le_mul ha.2 hc.2 (show 0 ≤ c by linarith [hc.1]) (by norm_num : (0:ℝ) ≤ 13)
    have m' := mul_le_mul m hk.2 (show 0 ≤ k by linarith [hk.1]) (by norm_num : (0:ℝ) ≤ 13*93)
    linarith
  have hAB : 0 < A*B := mul_pos (by linarith) (by linarith)
  have hAC : 0 < A*C := mul_pos (by linarith) (by linarith)
  rw [cos_path, cos_path]
  rw [show (1:ℝ)+100*100 = 10001 by norm_num, show (1:ℝ)+100*10 = 1001 by norm_num]
  change arccos ((a*c*k+10001)/(A*C)) < arccos ((a*b*h+1001)/(A*B))
  apply arccos_lt_arccos
  · apply (le_div_iff₀ hAB).2
    have : 0 ≤ a*b*h := mul_nonneg (mul_nonneg (by linarith [ha.1]) hb.1) (by linarith [hh.1])
    linarith
  · rw [div_lt_div_iff₀ hAB hAC]
    have aux : (a*b*h+1001)*C < (a*c*k+10001)*B := by
      calc
        _ < 1051*C := mul_lt_mul_of_pos_right n1 (by linarith)
        _ ≤ 1051*10094 := by gcongr
        _ < 10721*1001 := by norm_num
        _ ≤ _ := mul_le_mul n2 hB (by norm_num) (by linarith)
    nlinarith only [mul_lt_mul_of_pos_left aux (show 0 < A by linarith)]
  · apply (div_le_iff₀ hAC).2
    have m := mul_le_mul hA hC (by norm_num : (0:ℝ) ≤ 10001) (show 0 ≤ A by linarith)
    linarith

end OMA.P_mo_486632

open OMA.P_mo_486632

theorem OMA.solution : type_of% @OMA.S_mo_486632.main := by
  refine ⟨by norm_num [onHyperboloid, origin], ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold onHyperboloid ray path
    dsimp
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, sq10]
    nlinarith [cosh_sq_sub_sinh_sq (t / speed - 10)]
  · intro s t
    unfold productDistance ray path
    dsimp
    have h : sqrt 10 * cosh (s/speed-10) * (sqrt 10 * cosh (t/speed-10)) -
      sinh (s/speed-10)*sinh (t/speed-10) -
      3*cosh (s/speed-10)*(3*cosh (t/speed-10)) = cosh (s/speed-t/speed) := by
      rw [show cosh (s/speed-t/speed) = cosh (s/speed-10)*cosh (t/speed-10) - sinh (s/speed-10)*sinh (t/speed-10) by rw [← cosh_sub]; congr 1; ring]
      linear_combination (cosh (s/speed-10)*cosh (t/speed-10)) * sq10
    rw [h, ← cosh_abs, arcosh_cosh (abs_nonneg _), sq_abs]
    have hs : speed ^ 2 = 10001 := by unfold speed; exact sq_sqrt (by norm_num)
    rw [← sqrt_sq_eq_abs]
    congr 1
    field_simp [speed_pos.ne']
    linear_combination -(s-t)^2 * hs
  · rw [show ray 0 = path 0 by simp [ray], dist_origin]
    positivity
  · intro t ht
    rw [show ray 0 = path 0 by simp [ray], ray, dist_origin, dist_origin]
    let u := t / speed
    have hu : 0 ≤ u := div_nonneg ht speed_pos.le
    apply sqrt_le_sqrt
    change R 0 ^ 2 + (1+100*0)^2 ≤ R u ^ 2+(1+100*u)^2
    have hr := r_lip u hu
    have h0 : R 0 ≤ 13 := by have q := (r_bounds 0).2; norm_num at q; exact q
    have hn := rnonneg u
    have hn0 := rnonneg 0
    by_cases h : R 0 ≤ R u
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ R 0 + R u by positivity), sq_nonneg u]
    · have hh : R u ≤ 13 := by linarith
      have m := mul_le_mul (show R 0 - R u ≤ u by linarith) (show R 0 + R u ≤ 26 by linarith) (by linarith : 0 ≤ R 0 + R u) hu
      nlinarith [sq_nonneg u]
  · refine ⟨10*speed, 100*speed, mul_pos (by norm_num) speed_pos, ?_, ?_⟩
    · nlinarith [speed_pos]
    · unfold viewingAngle
      rw [ray_scale, ray_scale, show ray 0 = path 0 by simp [ray]]
      exact angle_cmp
