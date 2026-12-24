import OMAStatements.S_mo_111070
import Mathlib

open OMA.S_mo_111070

private noncomputable def e (i : Fin 3) : E := EuclideanSpace.single i 1

private noncomputable def curve (a b k : ℝ) (t : ℝ) : E :=
  (a * Real.cos (k * (t - 1/2))) • e 0 + b • e 1 +
    (a * Real.sin (k * (t - 1/2))) • e 2

private lemma curve_dot (a b d k t : ℝ) :
    (∑ i : Fin 3, curve a b k t i * curve a d k t i) = a^2 + b*d := by
  simp [curve, e, Fin.sum_univ_three]
  linear_combination a^2 * Real.sin_sq_add_cos_sq (k*(t-2⁻¹))

private lemma curve_norm (a b k t : ℝ) (h : a^2 + b^2 = 1) :
    ‖curve a b k t‖ = 1 := by
  simp [EuclideanSpace.norm_eq, curve, e, Fin.sum_univ_three]
  linear_combination h + a^2 * Real.sin_sq_add_cos_sq (k*(t-2⁻¹))

private lemma curve_smooth (a b k : ℝ) : ContDiff ℝ ⊤ (curve a b k) := by
  unfold curve
  fun_prop

private lemma curve_deriv (a b k : ℝ) :
    HasDerivAt (curve a b k) ((a*k) • e 2) (1/2) := by
  have := ((hasDerivAt_id (1/2 : ℝ)).sub_const (1/2)).const_mul k
  exact ((((this.cos.const_mul a).smul_const (e 0)).add_const (b • e 1)).add ((this.sin.const_mul a).smul_const (e 2))).congr_deriv (by simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111070.main) := by
  rintro ⟨C, δ, hC, hδ, H⟩
  let b : ℝ := min (δ/4) (1/2)
  let a : ℝ := Real.sqrt (1-b^2)
  have hb : 0 < b := lt_min (by linarith) (by norm_num)
  have hb₂ : b ≤ 1/2 := min_le_right _ _
  have hbδ : b ≤ δ/4 := min_le_left _ _
  have hab : a^2 + b^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have ha : 0 < a := Real.sqrt_pos.2 (by nlinarith)
  let c := a^2 + b*(-b)
  have hcm : -1 < c := by dsimp [c]; nlinarith
  have hcp : c < 1 := by dsimp [c]; nlinarith
  let θ := Real.arccos c
  have hθ : 0 < θ := Real.arccos_pos.mpr hcp
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hcm
  let r := θ / Real.sin θ
  have hr : 0 < r := div_pos hθ (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)
  have hcoef : 0 < r*(1-c)*a := mul_pos (mul_pos hr (sub_pos.mpr hcp)) ha
  let k := (C*(2*b)+1) / (r*(1-c)*a)
  let p := curve a b k
  let q := curve a (-b) k
  have hdiff (t : ℝ) : ‖p t - q t‖ = 2*b := by
    change ‖curve a b k t - curve a (-b) k t‖ = _
    simp [curve, e, EuclideanSpace.norm_eq, ← two_mul, hb.le]
  have hp := curve_deriv a b k
  have hq := curve_deriv a (-b) k
  have hlog : (fun t => sphereLog (p t) (q t)) = fun t => r • (q t - c • p t) := by
    funext t
    have hne : p t ≠ q t := fun he => by
      have := hdiff t
      simp [he] at this
      linarith
    change (if p t = q t then 0 else _ ) = _
    rw [if_neg hne]
    change (Real.arccos (∑ i : Fin 3, curve a b k t i * curve a (-b) k t i) / _ ) • _ = _
    rw [curve_dot]
  have hd := (hasDerivAt_const (1/2 : ℝ) r).smul (hq.sub ((hasDerivAt_const (1/2 : ℝ) c).smul hp))
  have hd' : HasDerivAt (fun t => sphereLog (p t) (q t)) ((r*(1-c)*a*k) • e 2) (1/2) := by
    rw [hlog]
    simp only [zero_smul, add_zero, smul_smul, ← sub_smul] at hd
    rw [show r*(1-c)*a*k = r*(a*k-c*(a*k)) by ring]
    exact hd
  have hsize : (r*(1-c)*a)*k = C*(2*b)+1 := by
    dsimp [k]
    field_simp [ne_of_gt hcoef, ne_of_gt (sub_pos.mpr hcp)]
  have hbnd := (H p q (curve_smooth _ _ _) (curve_smooth _ _ _) (by
    intro s hs
    refine ⟨curve_norm _ _ _ _ hab, curve_norm _ _ _ _ (by nlinarith), ?_⟩
    rw [hdiff]
    linarith) (1/2) (by norm_num [Set.mem_Ioo])).2
  change ‖deriv (fun t => sphereLog (p t) (q t)) (1/2)‖ ≤ C * (‖deriv p (1/2) - deriv q (1/2)‖ + ‖p (1/2) - q (1/2)‖) at hbnd
  rw [hd'.deriv, hp.deriv, hq.deriv, sub_self, norm_zero, zero_add, hdiff, norm_smul, (by simp [e] : ‖e 2‖ = 1),
    mul_one, Real.norm_eq_abs, hsize, abs_of_pos (by positivity)] at hbnd
  linarith
