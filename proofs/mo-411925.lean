import OMAStatements.S_mo_411925

open OMA.S_mo_411925
open MeasureTheory Set

namespace OMA.P_mo_411925

lemma logDer (a t : ℝ) (h : 0 < t+a) :
    HasDerivAt (fun s : ℝ => Real.log (s+a)) (t+a)⁻¹ t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_log h.ne').comp t ((hasDerivAt_id t).add_const a)


lemma profDer (a t : ℝ) (h : 0 < t+a) :
    HasDerivAt (profile a) (OMA.S_mo_411925.slope a t) t := by
  have hf := (logDer a t h).neg.div_const 2
  change HasDerivAt (profile a) (-(t+a)⁻¹/2) t at hf
  convert hf using 1
  unfold OMA.S_mo_411925.slope
  field_simp [h.ne']

lemma srcDer (a t : ℝ) (h : 0 < t+a) :
    HasDerivAt (fun s => -4 * (s * OMA.S_mo_411925.slope a s)) (source a t) t := by
  have hd := ((hasDerivAt_id t).add_const a).const_mul (2 : ℝ)
  have hn : 2 * (t+a) ≠ 0 := by positivity
  have hs := (hasDerivAt_const t (-1 : ℝ)).div hd hn
  have hf := ((hasDerivAt_id t).mul hs).const_mul (-4 : ℝ)
  change HasDerivAt (fun s => -4 * (s * OMA.S_mo_411925.slope a s))
    (-4 * (1 * (-1/(2*(t+a))) + t * ((0*(2*(t+a)) - (-1)*(2*1))/(2*(t+a))^2))) t at hf
  convert hf using 1
  unfold source
  field_simp [h.ne']
  <;> ring

noncomputable def prim (a t : ℝ) :=
    (t+a) * ((Real.log (t+a))^2 - 2 * Real.log (t+a) + 2) / 4

lemma primDer (a t : ℝ) (h : 0 < t+a) :
    HasDerivAt (prim a) ((profile a t)^2) t := by
  have hl := logDer a t h
  have hp := (((hl.pow 2).sub (hl.const_mul (2 : ℝ))).add_const 2)
  have hf := (((hasDerivAt_id t).add_const a).mul hp).div_const 4
  change HasDerivAt (prim a)
    ((1 * ((Real.log (t+a))^2 - 2*Real.log (t+a) + 2) +
      (t+a) * (2 * (Real.log (t+a))^(2-1:ℕ) * (t+a)⁻¹ - 2*(t+a)⁻¹)) / 4) t at hf
  convert hf using 1
  unfold profile
  norm_num
  <;> field_simp [h.ne']
  <;> ring

noncomputable def en (a t : ℝ) := Real.log (t+a) + a/(t+a)

lemma enDer (a t : ℝ) (h : 0 < t+a) :
    HasDerivAt (en a) (4*t*(OMA.S_mo_411925.slope a t)^2) t := by
  have hd := (hasDerivAt_id t).add_const a
  have hi := (hasDerivAt_const t a).div hd h.ne'
  have hf := (logDer a t h).add hi
  change HasDerivAt (en a) ((t+a)⁻¹ + (0*(t+a)-a*1)/(t+a)^2) t at hf
  convert hf using 1
  unfold OMA.S_mo_411925.slope
  field_simp [h.ne']
  <;> ring

lemma slCont (a t : ℝ) (h : 0 < t+a) : ContinuousAt (OMA.S_mo_411925.slope a) t := by
  unfold OMA.S_mo_411925.slope
  exact continuousAt_const.div ((continuousAt_id.add continuousAt_const).const_mul 2)
    (by positivity)

end OMA.P_mo_411925

open OMA.P_mo_411925

theorem OMA.solution : type_of% @OMA.S_mo_411925.main := by
  intro M hM
  let a := Real.exp (-M-2)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hloga : Real.log a = -M-2 := Real.log_exp _
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < t+a := by linarith
  have hsrc (t : ℝ) : 0 ≤ source a t := by unfold source; positivity
  refine ⟨a, ha, ha1, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨profDer a t (hp t ht.1), srcDer a t (hp t ht.1), hsrc t⟩
  · have heq : (∫ t in (0 : ℝ)..4, (profile a t)^2) = prim a 4 - prim a 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
        exact primDer a t (hp t ht.1)
      · apply ContinuousOn.intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
        exact ((profDer a t (hp t ht.1)).continuousAt.pow 2).continuousWithinAt
    rw [heq]
    have h0 : 0 ≤ prim a 0 := by
      unfold prim
      have hh : 0 ≤ (Real.log (0+a))^2 - 2 * Real.log (0+a) + 2 := by
        nlinarith [sq_nonneg (Real.log (0+a)-1)]
      positivity
    have hl0 : 0 ≤ Real.log (4+a) := Real.log_nonneg (by linarith)
    have hl4 : Real.log (4+a) ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (hp 4 (by norm_num))]
    have hq : (Real.log (4+a))^2 - 2*Real.log (4+a) + 2 ≤ 18 := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hl4)]
    have h4 : 0 ≤ 4+a := by positivity
    have hb : prim a 4 ≤ (5*18 : ℝ)/4 := by
      unfold prim
      exact div_le_div_of_nonneg_right (mul_le_mul (by linarith : 4+a ≤ 5) hq
        (by nlinarith [sq_nonneg (Real.log (4+a)-1)]) (by norm_num)) (by norm_num)
    linarith
  · have heq : (∫ t in (0 : ℝ)..4, |source a t|) =
          -4 * (4 * OMA.S_mo_411925.slope a 4) - -4 * (0 * OMA.S_mo_411925.slope a 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -4 * (t * OMA.S_mo_411925.slope a t))
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
        rw [abs_of_nonneg (hsrc t)]
        exact srcDer a t (hp t ht.1)
      · apply ContinuousOn.intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
        unfold source
        exact (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
          (pow_ne_zero 2 (hp t ht.1).ne')).abs.continuousWithinAt
    rw [heq]
    unfold OMA.S_mo_411925.slope
    simp only [zero_mul, sub_zero]
    have hd : 0 < 2*(4+a) := by positivity
    have he : -4 * (4 * (-1 / (2 * (4 + a)))) = 16 / (2 * (4+a)) := by ring
    rw [he]
    simp only [mul_zero, sub_zero]
    apply (div_le_iff₀ hd).2
    linarith
  · have heq : (∫ t in (0 : ℝ)..1, 4*t*(OMA.S_mo_411925.slope a t)^2) = en a 1 - en a 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact enDer a t (hp t ht.1)
      · apply ContinuousOn.intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact ((continuousAt_id.const_mul 4).mul ((slCont a t (hp t ht.1)).pow 2)).continuousWithinAt
    rw [heq]
    unfold en
    simp only [zero_add, hloga, div_self ha.ne']
    have h1 : 0 ≤ Real.log (1+a) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ a/(1+a) := by positivity
    linarith
