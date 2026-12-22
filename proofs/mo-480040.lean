import OMAStatements.S_mo_480040

open OMA.S_mo_480040
open MeasureTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace OMA.P_mo_480040

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def Q (x : E) : ℝ := 1 + ‖x‖ ^ 2

noncomputable def W (k : ℝ) (x : E) : ℝ := k * Q x ^ (-1/2 : ℝ)

lemma qpos (x : E) : 0 < Q x := by unfold Q; positivity

lemma wpos {k : ℝ} (hk : 0 < k) (x : E) : 0 < W k x := by
  unfold W
  exact mul_pos hk (Real.rpow_pos_of_pos (qpos x) _)

lemma qdiff (x : E) : HasFDerivAt Q ((2 : ℝ) • innerSL ℝ x) x := by
  rw [ofNat_smul_eq_nsmul]
  exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1

lemma wcont (k : ℝ) : ContDiff ℝ 2 (W k) := by
  have hq : ContDiff ℝ 2 Q := contDiff_const.add (contDiff_norm_sq ℝ)
  exact contDiff_const.mul (hq.rpow_const_of_ne fun x => (qpos x).ne')

lemma wdiff (k : ℝ) (x : E) :
    fderiv ℝ (W k) x = (-k * Q x ^ (-3/2 : ℝ)) • innerSL ℝ x := by
  have h := ((qdiff x).rpow_const (p := (-1/2 : ℝ)) (Or.inl (qpos x).ne')).const_mul k
  change fderiv ℝ (fun y => k * Q y ^ (-1/2 : ℝ)) x = _
  rw [h.fderiv]
  simp only [smul_smul]
  congr 1
  norm_num <;> ring <;> simp

lemma second (k : ℝ) (x v : E) :
    iteratedFDeriv ℝ 2 (W k) x ![v,v] =
      3*k*Q x ^ (-5/2 : ℝ) * ⟪x,v⟫_ℝ ^ 2 - k*Q x ^ (-3/2 : ℝ) * ‖v‖ ^ 2 := by
  have h1 := ((qdiff x).rpow_const (p := (-3/2 : ℝ)) (Or.inl (qpos x).ne')).const_mul (-k)
  have h2 : HasFDerivAt (fun y : E => ⟪y,v⟫_ℝ) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt (x := x) using 1
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  have hh := (h1.mul h2).fderiv
  have he : (fun y => fderiv ℝ (W k) y v) =
      (fun y => (-k * Q y ^ (-3/2 : ℝ)) * ⟪y,v⟫_ℝ) := by
    funext y
    simp [wdiff, innerSL_apply_apply]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hd := fderiv_clm_apply (c := fderiv ℝ (W k)) (u := fun _ : E => v)
    (((wcont k).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (differentiableAt_const v)
  have hh' := congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  simp [ContinuousLinearMap.flip_apply] at hh'
  rw [← hh', he]
  change fderiv ℝ ((fun y : E => -k * Q y ^ (-3/2 : ℝ)) * fun y => ⟪y,v⟫_ℝ) x v = _
  rw [hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq]
  norm_num <;> ring

lemma lap (k : ℝ) (x : E) :
    Laplacian.laplacian (W k) x = -3*k*Q x ^ (-5/2 : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [second, b.norm_eq_one, one_pow, mul_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have he : Q x ^ (-3/2 : ℝ) = Q x ^ (-5/2 : ℝ) * Q x := by
    calc
      _ = Q x ^ ((-5/2 : ℝ) + 1) := by congr 1 <;> norm_num
      _ = _ := by rw [Real.rpow_add (qpos x), Real.rpow_one]
  rw [he]
  unfold Q
  ring

lemma integQ (r : ℝ) (hr : 3 < r) : Integrable (fun x : E => Q x ^ (-r/2)) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simpa [finrank_euclideanSpace] using hr

lemma gradient (k : ℝ) : Integrable (fun x => ‖fderiv ℝ (W k) x‖ ^ 2) := by
  have hi := (integQ 4 (by norm_num)).const_mul (k^2)
  apply hi.mono'
  · exact (((wcont k).continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [] with x
    have he : (Q x ^ (-3/2 : ℝ)) ^ (2 : ℕ) = Q x ^ (-3 : ℝ) := by
      rw [← Real.rpow_mul_natCast (qpos x).le]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), wdiff, norm_smul, innerSL_apply_norm,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, neg_sq, he]
    change k^2 * Q x ^ (-3 : ℝ) * ‖x‖^2 ≤ k^2 * Q x ^ (-4/2 : ℝ)
    have hq : Q x ^ (-2 : ℝ) = Q x ^ (-3 : ℝ) * Q x := by
      calc
        _ = Q x ^ ((-3 : ℝ) + 1) := by congr 1 <;> norm_num
        _ = _ := by rw [Real.rpow_add (qpos x), Real.rpow_one]
    rw [show (-4/2 : ℝ) = -2 by norm_num, hq]
    have h : ‖x‖ ^ 2 ≤ Q x := by unfold Q; linarith
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ k^2 * Q x ^ (-3 : ℝ) from mul_nonneg (sq_nonneg k) (Real.rpow_nonneg (qpos x).le _))
    linarith only [hm]

lemma wpow (k : ℝ) (x : E) (n : ℕ) :
    W k x ^ n = k^n * Q x ^ ((-1/2 : ℝ) * n) := by
  rw [W, mul_pow, Real.rpow_mul_natCast (qpos x).le]

lemma mem (k : ℝ) (hk : 0 < k) : MemLp (W k) 6 := by
  apply (integrable_norm_rpow_iff (wcont k).continuous.aestronglyMeasurable (by norm_num) (by norm_num)).mp
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
  have he : (fun x => |W k x| ^ (6 : ℕ)) = fun x => k^6 * Q x ^ (-6/2 : ℝ) := by
    funext x
    rw [abs_of_pos (wpos hk x), wpow]
    norm_num
  rw [he]
  exact (integQ 6 (by norm_num)).const_mul _

end OMA.P_mo_480040

open OMA.P_mo_480040

theorem OMA.solution : type_of% @OMA.S_mo_480040.main := by
  let k := Real.sqrt (Real.sqrt 3)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk4 : k^4 = 3 := by
    change (Real.sqrt (Real.sqrt 3))^4 = 3
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  refine ⟨fun _ => W k, fun _ => wcont k, ?_, gradient k, mem k hk, ?_⟩
  · intro t x
    rw [lap, abs_of_pos (wpos hk x), ← pow_succ, wpow]
    norm_num
    rw [show k^5 = k^4*k by ring, hk4]
    simp only [neg_add_cancel]
    exact hasDerivAt_const t (W k x)
  · intro t ht
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, ENNReal.mul_top]
    apply ne_of_gt
    have hm : Measurable (fun x : E => ENNReal.ofReal (|W k x| ^ 10)) :=
      ENNReal.measurable_ofReal.comp (((wcont k).continuous.abs.pow 10).measurable)
    apply (lintegral_pos_iff_support hm).2
    have hs : Function.support (fun x => ENNReal.ofReal (|W k x| ^ 10)) = Set.univ := by
      ext x
      have hp := wpos hk x
      have hne : ENNReal.ofReal (|W k x| ^ 10) ≠ 0 := by
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      simp [Function.mem_support, hne, hp.ne']
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
