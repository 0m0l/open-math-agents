import OMAStatements.S_arxiv_2609_29723
import Mathlib

open Complex

namespace OMA.P2609

lemma slit (t : ℝ) : (t : ℂ) + I ∈ slitPlane := by
  right; simp

lemma ne0 (t : ℝ) : (t : ℂ) + I ≠ 0 := slitPlane_ne_zero (slit t)

lemma d1 (a t : ℝ) : HasDerivAt (fun s : ℝ => ((s : ℂ) + I) ^ (a : ℂ))
    (a * ((t : ℂ) + I) ^ ((a : ℂ) - 1)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).add_const I).cpow_const (c := (a : ℂ)) (slit t))
  simpa using h.comp_ofReal

lemma d2 (a t : ℝ) : HasDerivAt (fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1))
    (a * (a - 1) * ((t : ℂ) + I) ^ ((a : ℂ) - 2)) t := by
  have h := ((((hasDerivAt_id (t : ℂ)).add_const I).cpow_const
    (c := (a : ℂ) - 1) (slit t)).const_mul (a : ℂ))
  have e : (a : ℂ) - 1 - 1 = (a : ℂ) - 2 := by ring
  simpa [e, mul_assoc] using h.comp_ofReal

lemma deriv1 (a : ℝ) : deriv (OMA.S_arxiv_2609_29723.beta a) =
    fun s : ℝ => (a : ℂ) * ((s : ℂ) + I) ^ ((a : ℂ) - 1) := by
  funext t; exact (d1 a t).deriv

lemma deriv2 (a t : ℝ) : deriv (deriv (OMA.S_arxiv_2609_29723.beta a)) t =
    a * (a - 1) * ((t : ℂ) + I) ^ ((a : ℂ) - 2) := by
  rw [deriv1]; exact (d2 a t).deriv

lemma normw (a t : ℝ) : ‖((t : ℂ) + I) ^ ((a : ℂ) - 1)‖ = (1 + t ^ 2) ^ ((a - 1) / 2) := by
  rw [norm_cpow_of_ne_zero (ne0 t)]
  have hn : ‖(t : ℂ) + I‖ = Real.sqrt (1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_zero, mul_zero,
    Real.exp_zero, div_one, hn]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma curv_eq (a t : ℝ) (ha0 : 0 < a) :
    OMA.S_arxiv_2609_29723.curv a t =
      (1 - a) / (a * ‖((t : ℂ) + I) ^ ((a : ℂ) - 1)‖ * (1 + t ^ 2)) := by
  unfold OMA.S_arxiv_2609_29723.curv
  rw [deriv2, deriv1]
  beta_reduce
  set z : ℂ := (t : ℂ) + I with hz
  set w : ℂ := z ^ ((a : ℂ) - 1) with hw
  have hz0 : z ≠ 0 := ne0 t
  have h2 : z ^ ((a : ℂ) - 2) = w / z := by
    rw [hw, show (a : ℂ) - 2 = ((a : ℂ) - 1) - 1 by ring, cpow_sub _ _ hz0, cpow_one]
  have hN : 0 < ‖w‖ := by
    rw [hw, normw]; positivity
  have key : (starRingEnd ℂ) ((a : ℂ) * w) * ((a : ℂ) * ((a : ℂ) - 1) * z ^ ((a : ℂ) - 2)) =
      ((a * a * (a - 1) * ‖w‖ ^ 2 : ℝ) : ℂ) * z⁻¹ := by
    rw [h2, map_mul, Complex.conj_ofReal]
    calc (a : ℂ) * (starRingEnd ℂ) w * ((a : ℂ) * ((a : ℂ) - 1) * (w / z))
        = (a : ℂ) * a * (a - 1) * ((starRingEnd ℂ) w * w) * z⁻¹ := by ring
      _ = _ := by rw [Complex.conj_mul']; push_cast; ring
  have him : (z⁻¹).im = -1 / (1 + t ^ 2) := by
    rw [Complex.inv_im, hz, Complex.normSq_apply]; simp; ring
  rw [key, Complex.im_ofReal_mul, him, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha0]
  change _ = (1 - a) / (a * ‖w‖ * (1 + t ^ 2))
  clear_value w z
  field_simp
  ring

lemma curv_val (a t : ℝ) (ha0 : 0 < a) :
    OMA.S_arxiv_2609_29723.curv a t = (1 - a) / a * (1 + t ^ 2) ^ (-(a + 1) / 2) := by
  rw [curv_eq a t ha0, normw]
  have hs : 0 < 1 + t ^ 2 := by positivity
  have e1 : (1 + t ^ 2) ^ ((a - 1) / 2) * (1 + t ^ 2) = (1 + t ^ 2) ^ ((a + 1) / 2) := by
    rw [← Real.rpow_add_one hs.ne']; ring_nf
  have e2 : (1 + t ^ 2) ^ (-(a + 1) / 2) = ((1 + t ^ 2) ^ ((a + 1) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hs.le]
  rw [e2, ← e1]
  have : 0 < (1 + t ^ 2) ^ ((a - 1) / 2) := by positivity
  field_simp

lemma integrand (a t : ℝ) (ha0 : 0 < a) :
    OMA.S_arxiv_2609_29723.curv a t * ‖deriv (OMA.S_arxiv_2609_29723.beta a) t‖ =
      (1 - a) * (1 + t ^ 2)⁻¹ := by
  rw [curv_eq a t ha0, deriv1]
  beta_reduce
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hN : 0 < ‖((t : ℂ) + I) ^ ((a : ℂ) - 1)‖ := by rw [normw]; positivity
  have hs : 0 < 1 + t ^ 2 := by positivity
  field_simp

end OMA.P2609

open OMA.S_arxiv_2609_29723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29723.main := by
  intro a ha0 ha1
  refine ⟨fun t => OMA.P2609.d1 a t, fun t => OMA.P2609.d2 a t, fun t => ?_, ?_⟩
  · rw [OMA.P2609.curv_val a t ha0]
    refine ⟨rfl, mul_nonneg (div_nonneg (by linarith) ha0.le) (by positivity)⟩
  · simp_rw [OMA.P2609.integrand a _ ha0]
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]

