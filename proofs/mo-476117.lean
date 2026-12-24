import OMAStatements.S_mo_476117

open OMA.S_mo_476117
open Filter MeasureTheory Set
open scoped Topology

namespace OMA.P_mo_476117

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U V : ℝ → H →L[ℂ] H}

def orbit (U V : ℝ → H →L[ℂ] H) (A : H →L[ℂ] H) (t : ℝ) := U t * A * V (-t)

theorem orbit_zero (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (A : H →L[ℂ] H) :
    orbit U V A 0 = A := by simp [orbit, hU.zero, hV.zero]

theorem orbit_shift (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (A : H →L[ℂ] H) (s t : ℝ) :
    orbit U V A (s + t) = U s * orbit U V A t * V (-s) := by
  simp only [orbit, hU.add, neg_add, show -s + -t = -t + -s by ring, hV.add, mul_assoc]

theorem norm_group (hU : IsUnitaryGroup U) (t : ℝ) : ‖U t‖ ≤ 1 :=
  (U t).opNorm_le_bound zero_le_one (fun x => by simp [hU.isometry])

theorem orbit_bound (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V) (A : H →L[ℂ] H) (t : ℝ) :
    ‖orbit U V A t‖ ≤ ‖A‖ := by
  calc
    _ ≤ (‖U t‖ * ‖A‖) * ‖V (-t)‖ := by
      unfold orbit
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖A‖) * 1 := by gcongr <;> exact norm_group (by assumption) _
    _ = _ := by simp

theorem orbit_sub (A C : H →L[ℂ] H) (t : ℝ) :
    orbit U V (A - C) t = orbit U V A t - orbit U V C t := by simp [orbit, mul_sub, sub_mul]

theorem orbit_cont (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    (A : H →L[ℂ] H) (h : ContinuousAt (orbit U V A) 0) :
    Continuous (orbit U V A) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hh := hd (x := t-s) (by simpa [Real.dist_eq] using ht)
  rw [dist_eq_norm, orbit_zero hU hV] at hh
  rw [dist_eq_norm, show t = s + (t-s) by ring, orbit_shift hU hV]
  rw [show orbit U V A s = U s * A * V (-s) by rfl, ← sub_mul, ← mul_sub]
  exact (orbit_bound hU hV _ _).trans_lt hh

theorem deriv_domain (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    (A B : H →L[ℂ] H) (ha : IsUnit A) (hb : HasDerivAt (orbit U V A) B 0) (x y : H) :
    HasDerivAt (fun t => V t x) y 0 ↔
    HasDerivAt (fun t => U t (A x)) (A y + B x) 0 := by
  have heq (t : ℝ) : orbit U V A t (V t x) = U t (A x) := by
    have hv : V (-t) * V t = 1 := by rw [← hV.add, neg_add_cancel, hV.zero]
    have he : orbit U V A t * V t = U t * A := by simp [orbit, mul_assoc, hv]
    exact congrArg (fun f : H →L[ℂ] H => f x) he
  have hd : HasDerivAt (fun t => (orbit U V A t - A) (V t x)) (B x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hb' := hb.tendsto_slope_zero
    simp only [zero_add, orbit_zero hU hV] at hb'
    have hv : Tendsto (fun t => V t x) (𝓝[≠] (0 : ℝ)) (𝓝 x) :=
      ((hV.strong x).tendsto' 0 x (by simp [hV.zero])).mono_left nhdsWithin_le_nhds
    have hc : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hh := (hc.tendsto (B, x)).comp (hb'.prodMk_nhds hv)
    simpa [Function.comp_def, orbit_zero hU hV, smul_apply] using hh
  have he (t : ℝ) : A (V t x) + (orbit U V A t - A) (V t x) = U t (A x) := by
    rw [ContinuousLinearMap.sub_apply, add_sub_cancel, heq]
  constructor
  · intro hv
    have hv' : HasDerivAt (fun t => A (V t x)) (A y) 0 := by
      simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] using
        (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
    convert hv'.add hd using 1
    exact funext (fun t => (he t).symm)
  · intro hu
    have hv' := hu.sub hd
    have hh : HasDerivAt (fun t => A (V t x)) (A y) 0 := by
      convert hv' using 1
      · ext t
        change A (V t x) = U t (A x) - (orbit U V A t - A) (V t x)
        rw [← he t, add_sub_cancel_right]
      · abel
    obtain ⟨a, rfl⟩ := ha
    have hi := ((↑a⁻¹ : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
    simpa only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def,
      ← ContinuousLinearMap.mul_apply, ← mul_assoc, Units.inv_mul, one_mul, ContinuousLinearMap.one_apply] using hi

theorem average_deriv (hU : IsUnitaryGroup U) (hV : IsUnitaryGroup V)
    (F : ℝ → H →L[ℂ] H) (hF : F = orbit U V 1) (hc : Continuous F) (d : ℝ) :
    HasDerivAt (orbit U V (d⁻¹ • ∫ s in 0..d, F s)) (d⁻¹ • (F d - F 0)) 0 := by
  have he (t : ℝ) : orbit U V (d⁻¹ • ∫ s in 0..d, F s) t =
      d⁻¹ • ((∫ s in 0..(d+t), F s) - ∫ s in 0..t, F s) := by
    let L := ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H) (U t) (V (-t))
    change L (d⁻¹ • ∫ s in 0..d, F s) = _
    rw [L.map_smul_of_tower, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 d)]
    have hshift (s : ℝ) : L (F s) = F (s+t) := by
      rw [hF, add_comm s t, orbit_shift hU hV]
      rfl
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right, zero_add,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hd (b : ℝ) : HasDerivAt (fun t => ∫ s in 0..t, F s) (F b) b :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd' : HasDerivAt (fun t => ∫ s in 0..(d+t), F s) (F d) 0 :=
    HasDerivAt.comp_const_add d 0 (by simpa using hd d)
  have hh := (hd'.sub (hd 0)).const_smul d⁻¹
  rw [funext he]
  exact hh

end OMA.P_mo_476117

open OMA.P_mo_476117

theorem OMA.solution : type_of% @OMA.S_mo_476117.main := by
  intro H _ _ _ U V hU hV
  have heq : (fun t => U (-t) * V t) = fun t => orbit U V 1 (-t) := by
    ext t x
    simp [orbit]
  rw [heq]
  constructor
  · intro h ε hε
    let F := orbit U V 1
    have hc : Continuous F := by simpa [F, Function.comp_def] using h.comp continuous_neg
    let e := min (ε/2) (1/2)
    have he : 0 < e := lt_min (by linarith) (by norm_num)
    have hc0 : ContinuousAt F 0 := hc.continuousAt
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc0 e he
    let d := δ/2
    have hdpos : 0 < d := by dsimp [d]; linarith
    have hf0 : F 0 = 1 := orbit_zero hU hV 1
    let A := d⁻¹ • ∫ s in 0..d, F s
    let B := d⁻¹ • (F d - F 0)
    have hb : HasDerivAt (orbit U V A) B 0 := average_deriv hU hV F rfl hc d
    have hnorm : ‖A - 1‖ ≤ e := by
      have hbound : ‖∫ s in 0..d, F s - 1‖ ≤ e * d := by
        calc
          _ ≤ e * |d - 0| := by
            apply intervalIntegral.norm_integral_le_of_norm_le_const
            intro s hs
            rw [uIoc_of_le hdpos.le] at hs
            have hh := hd (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; dsimp [d] at hs; linarith [hs.2])
            simpa [dist_eq_norm, hf0] using hh.le
          _ = _ := by rw [sub_zero, abs_of_pos hdpos]
      have hA : A - 1 = d⁻¹ • ∫ s in 0..d, F s - 1 := by
        rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul]
      rw [hA, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos)]
      calc
        _ ≤ d⁻¹ * (e*d) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hdpos.le)
        _ = e := by field_simp
    have ha : IsUnit A := by
      have hh : ‖1 - A‖ < 1 := by rw [norm_sub_rev]; exact hnorm.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
      simpa using isUnit_one_sub_of_norm_lt_one hh
    refine ⟨A, B, ha, hnorm.trans_lt ((min_le_left _ _).trans_lt (by linarith)), hb, ?_⟩
    exact deriv_domain hU hV A B ha hb
  · intro h
    have hc : ContinuousAt (orbit U V 1) 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨A,B,_,ha,hb,_⟩ := h (ε/3) (by linarith)
      change HasDerivAt (orbit U V A) B 0 at hb
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hb.continuousAt (ε/3) (by linarith)
      refine ⟨δ,hδ,fun t ht => ?_⟩
      have hh := hd ht
      simp only [dist_eq_norm, orbit_zero hU hV] at hh ⊢
      have hh' := orbit_bound hU hV (1-A) t
      rw [orbit_sub, norm_sub_rev (1 : H →L[ℂ] H) A] at hh'
      calc
        _ ≤ ‖orbit U V 1 t - orbit U V A t‖ + ‖orbit U V A t - A‖ + ‖A - 1‖ := by
          calc
            _ ≤ ‖orbit U V 1 t - A‖ + ‖A - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ _ := by gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε := by linarith
    exact (orbit_cont hU hV 1 hc).comp continuous_neg
