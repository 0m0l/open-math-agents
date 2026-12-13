import OMAStatements.S_mo_217425

open OMA.S_mo_217425
open Set Matrix

namespace OMA.P_mo_217425

noncomputable def f (x : Space) : ℝ := 2 + Real.sin ((x 0)^2)
noncomputable def h (x : Space) : ℝ := x 0 * Real.cos ((x 0)^2)
noncomputable def mat (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal (fun i => if i = 1 then f x else 1)

lemma f_bounds (x : Space) : 1 ≤ f x ∧ f x ≤ 3 := by
  unfold f
  constructor <;> linarith [Real.neg_one_le_sin ((x 0)^2), Real.sin_le_one ((x 0)^2)]

lemma pair_diag (x u v : Space) :
    pairing (mat x) u v = u 0 * v 0 + u 1 * (f x * v 1) + u 2 * v 2 := by
  norm_num [pairing, mat, diagonal_apply, Fin.sum_univ_three, show (2 : Fin 3) ≠ 1 by decide]

lemma bounds (x v : Space) :
    ‖v‖^2 ≤ pairing (mat x) v v ∧ pairing (mat x) v v ≤ 3 * ‖v‖^2 := by
  rw [pair_diag, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hb := f_bounds x
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sq_nonneg (v 1))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg (v 1)), sq_nonneg (v 0), sq_nonneg (v 2)]

noncomputable def g : SmoothMetric where
  matrix := mat
  smooth := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mat, diagonal_apply, f] <;> fun_prop
  symmetric := by
    intro x i j
    by_cases e : i = j
    · subst j
      rfl
    · simp [mat, diagonal_apply, e, Ne.symm e]
  positive := by
    intro x v hv
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv)) (bounds x v).1

lemma regular : MorreyRegular g := by
  refine ⟨1, 3, by norm_num, by norm_num, ?_⟩
  intro p
  let e := Homeomorph.addRight p
  let ψ := e.toOpenPartialHomeomorphOfImageEq (Metric.ball 0 1) Metric.isOpen_ball
    (e '' Metric.ball 0 1) rfl
  have he : (ψ : Space → Space) = fun x => x + p := rfl
  have hes : (ψ.symm : Space → Space) = fun x => x + -p := rfl
  refine ⟨ψ, rfl, ?_, ?_, ?_, ?_⟩
  · change p ∈ e '' Metric.ball 0 1
    exact ⟨0, by simp, by simp [e]⟩
  · rw [he]
    fun_prop
  · rw [hes]
    fun_prop
  · intro x hx v
    have hd : fderiv ℝ ψ x = ContinuousLinearMap.id ℝ Space := by
      rw [he]
      exact ((hasFDerivAt_id x).add_const p).fderiv
    rw [hd]
    simpa [g] using bounds (ψ x) v

lemma df (x : Space) (i : Fin 3) :
    coordinateDerivative i f x = if i = 0 then 2 * h x else 0 := by
  have H := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 3)
  have H' := ((Real.hasDerivAt_sin ((x 0)^2)).comp_hasFDerivAt x (H.pow 2)).const_add 2
  change HasFDerivAt f _ x at H'
  unfold coordinateDerivative
  rw [H'.fderiv]
  fin_cases i <;> simp [basisVector, EuclideanSpace.single, h, PiLp.single_apply] <;> ring

lemma dmat (x : Space) (i j k : Fin 3) :
    coordinateDerivative i (fun y => g.matrix y j k) x =
      if j = 1 ∧ k = 1 then (if i = 0 then 2 * h x else 0) else 0 := by
  fin_cases j <;> fin_cases k <;> simp [g, mat, diagonal_apply, df]
  all_goals simp [coordinateDerivative]

lemma all_christ_zero (x : Space) (hx : h x = 0) (i j k : Fin 3) :
    christoffel g x i j k = 0 := by
  simp [christoffel, dmat, hx]

lemma inv0 (x : Space) : Ring.inverse (fun i : Fin 3 => if i = 1 then f x else 1) 0 = 1 := by
  let v : Fin 3 → ℝ := fun i => if i = 1 then f x else 1
  have hu : IsUnit v := by
    rw [Pi.isUnit_iff]
    intro i
    dsimp [v]
    split_ifs
    · exact isUnit_iff_ne_zero.mpr (by linarith [(f_bounds x).1])
    · exact isUnit_one
  have H := congrFun (Ring.mul_inverse_cancel v hu) 0
  simpa [v, Pi.mul_apply, Pi.one_apply] using H

lemma ch110 (x : Space) : christoffel g x 1 1 0 = -h x := by
  simp only [christoffel, dmat]
  norm_num [Fin.sum_univ_three, g, mat, Matrix.inv_diagonal, diagonal_apply, inv0] <;> ring

lemma ch010 (x : Space) : christoffel g x 0 1 0 = 0 := by
  simp only [christoffel, dmat]
  norm_num [Fin.sum_univ_three, g, mat, Matrix.inv_diagonal, diagonal_apply, inv0]

lemma dneg (x : Space) (hc : Real.cos ((x 0)^2) = 0) (hs : Real.sin ((x 0)^2) = 1) :
    coordinateDerivative 0 (fun y => -h y) x = 2 * (x 0)^2 := by
  have H := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 3)
  have H' := (H.mul ((Real.hasDerivAt_cos ((x 0)^2)).comp_hasFDerivAt x (H.pow 2))).neg
  change HasFDerivAt (fun y => -h y) _ x at H'
  unfold coordinateDerivative
  rw [H'.fderiv]
  simp [basisVector, EuclideanSpace.single, PiLp.single_apply, hc, hs]
  <;> ring

lemma curv (x : Space) (hc : Real.cos ((x 0)^2) = 0) (hs : Real.sin ((x 0)^2) = 1) :
    curvature g x 0 1 1 0 = 2 * (x 0)^2 := by
  have hz : h x = 0 := by simp [h, hc]
  unfold curvature
  simp only [all_christ_zero x hz, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
  rw [show (fun y => christoffel g y 1 1 0) = (fun y => -h y) from funext ch110,
    show (fun y => christoffel g y 0 1 0) = (fun _ : Space => (0 : ℝ)) from funext ch010]
  rw [dneg x hc hs]
  simp [coordinateDerivative]

lemma section_val (x : Space) (hc : Real.cos ((x 0)^2) = 0) (hs : Real.sin ((x 0)^2) = 1) :
    gramDet g x (basisVector 0) (basisVector 1) = 3 ∧
    sectionalCurvature g x (basisVector 0) (basisVector 1) = (2 * (x 0)^2) / 3 := by
  have hf : f x = 3 := by norm_num [f, hs]
  have H (u v : Space) : pairing (g.matrix x) u v =
      u 0 * v 0 + u 1 * (f x * v 1) + u 2 * v 2 := pair_diag x u v
  norm_num [gramDet, sectionalCurvature, H, basisVector, EuclideanSpace.single,
    PiLp.single_apply, Fin.sum_univ_three, hf, curv x hc hs,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

end OMA.P_mo_217425

open OMA.P_mo_217425

theorem OMA.solution : type_of% @OMA.S_mo_217425.main := by
  refine ⟨g, regular, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * C / (4 * Real.pi))
  let t := Real.sqrt (Real.pi / 2 + n * (2 * Real.pi))
  let x : Space := t • basisVector 0
  have ht : (x 0)^2 = Real.pi / 2 + n * (2 * Real.pi) := by
    change (t * (basisVector 0) 0)^2 = _
    simp [basisVector, EuclideanSpace.single, PiLp.single_apply, t, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2 + n * (2 * Real.pi))]
  have hc : Real.cos ((x 0)^2) = 0 := by rw [ht, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hs : Real.sin ((x 0)^2) = 1 := by rw [ht, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  obtain ⟨ha, hb⟩ := section_val x hc hs
  have H := hC x (basisVector 0) (basisVector 1) (by rw [ha]; norm_num)
  rw [hb, abs_of_nonneg (by positivity), ht] at H
  have hp := Real.pi_pos
  have hn' := (div_lt_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hn
  linarith
