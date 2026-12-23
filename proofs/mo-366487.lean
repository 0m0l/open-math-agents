import OMAStatements.S_mo_366487

open OMA.S_mo_366487

open Polynomial

namespace OMA.P_mo_366487

noncomputable abbrev pp : ℤ[X] := C 7 * X ^ 2 + C 5 * X + C 1

lemma pp_natDegree : pp.natDegree = 2 := by
  unfold pp
  compute_degree!

lemma pp_prim : pp.IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h0 := congrArg (fun f : ℤ[X] => f.coeff 0) hq
  simp [pp, coeff_X_pow, coeff_X] at h0
  exact IsUnit.of_mul_eq_one (q.coeff 0) (by linarith [h0])

lemma pp_mapQ : pp.map (Int.castRingHom ℚ) = 7 * X ^ 2 + 5 * X + 1 := by
  simp [pp]

lemma pp_irr : Irreducible (pp.map (Int.castRingHom ℚ)) := by
  rw [pp_mapQ]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : ((7 : ℚ[X]) * X ^ 2 + 5 * X + 1).natDegree = 2 := by compute_degree!
    rw [this]
    decide
  · intro x hx
    simp [IsRoot] at hx
    nlinarith [sq_nonneg (14 * x + 5)]

lemma pp_mapC : pp.map (Int.castRingHom ℂ) = 7 * X ^ 2 + 5 * X + 1 := by
  simp [pp]

lemma s3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

noncomputable abbrev ra : ℂ := ⟨-5 / 14, Real.sqrt 3 / 14⟩
noncomputable abbrev rb : ℂ := ⟨-5 / 14, -(Real.sqrt 3 / 14)⟩

lemma ra_root : (pp.map (Int.castRingHom ℂ)).IsRoot ra := by
  rw [pp_mapC]
  simp only [IsRoot, eval_add, eval_mul, eval_ofNat, eval_one, eval_pow, eval_X]
  apply Complex.ext
  · simp [pow_two]
    nlinarith [s3]
  · simp [pow_two]
    ring

lemma rb_root : (pp.map (Int.castRingHom ℂ)).IsRoot rb := by
  rw [pp_mapC]
  simp only [IsRoot, eval_add, eval_mul, eval_ofNat, eval_one, eval_pow, eval_X]
  apply Complex.ext
  · simp [pow_two]
    nlinarith [s3]
  · simp [pow_two]
    ring

lemma s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma ra_ne_rb : ra ≠ rb := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith [s3pos]

lemma dist_ab : ‖ra - rb‖ = Real.sqrt 3 / 7 := by
  have : ra - rb = ⟨0, Real.sqrt 3 / 7⟩ := by
    apply Complex.ext <;> simp <;> ring
  rw [this, Complex.norm_def, Complex.normSq_mk]
  rw [show (0 : ℝ) * 0 + Real.sqrt 3 / 7 * (Real.sqrt 3 / 7) = (Real.sqrt 3 / 7) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

lemma mm_le : (pp.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 13 := by
  refine le_trans (mahlerMeasure_le_sum_norm_coeff _) ?_
  rw [pp_mapC]
  rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) 3 (by
    have : ((7 : ℂ[X]) * X ^ 2 + 5 * X + 1).natDegree = 2 := by compute_degree!
    omega)]
  simp [Finset.sum_range_succ, coeff_X_pow, coeff_X, coeff_one]
  norm_num

end OMA.P_mo_366487

open OMA.P_mo_366487 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  have key := h pp ra rb pp_prim pp_irr (by rw [pp_natDegree]) ra_root rb_root ra_ne_rb
  rw [pp_natDegree, dist_ab] at key
  set M := (pp.map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have hM0 : 0 ≤ M := mahlerMeasure_nonneg _
  have hM13 : M ≤ 13 := mm_le
  have hs : M ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hs] at key
  norm_num at key
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
  have hsle : Real.sqrt M ≤ Real.sqrt 13 := Real.sqrt_le_sqrt hM13
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hne : pp.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [pp_mapC]
    apply ne_zero_of_natDegree_gt (n := 1)
    have : ((7 : ℂ[X]) * X ^ 2 + 5 * X + 1).natDegree = 2 := by compute_degree!
    omega
  have hMpos : 0 < M := mahlerMeasure_pos_of_ne_zero hne
  have hpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have k2 := mul_le_mul_of_nonneg_left key hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at k2
  have h7 : 7 ≤ Real.sqrt M * Real.sqrt 3 := by linarith
  nlinarith [mul_self_le_mul_self (by norm_num) h7, hsq, s3]
