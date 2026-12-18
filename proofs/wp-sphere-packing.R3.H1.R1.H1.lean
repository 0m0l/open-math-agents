import OMAReductions.R_wp_sphere_packing_R3_H1_R1

/-! A four-dimensional spherical cap estimate by slicing and a power majorant. -/

namespace CapFour
open MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev W := EuclideanSpace ℝ (Fin 3)
abbrev U := Fin 3 → ℝ
abbrev R : ℝ := 61 / 50

def axis : V := EuclideanSpace.single 0 2

def coords : V → ℝ × U :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) ∘
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm

lemma coords_pres : MeasurePreserving coords volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

lemma coords_spec (u : V) :
    (coords u).1 = u 0 ∧ ∀ i : Fin 3, (coords u).2 i = u i.succ := by
  constructor
  · rfl
  · intro i
    change u ((0 : Fin 4).succAbove i) = _
    simp

def lift3 : U → W := MeasurableEquiv.toLp 2 U

lemma lift_pres : MeasurePreserving lift3 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm _

lemma eqs (u : V) :
    ‖u‖^2 = (coords u).1 ^ 2 + ‖lift3 (coords u).2‖^2 ∧
    ‖u-axis‖^2 = ((coords u).1 - 2)^2 + ‖lift3 (coords u).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h (i : Fin 3) : (lift3 (coords u).2) i = u i.succ := (coords_spec u).2 i
  constructor
  · rw [Fin.sum_univ_succ]
    simp [h,(coords_spec u).1,Real.norm_eq_abs]
  · rw [Fin.sum_univ_succ]
    simp [axis,h,(coords_spec u).1,Real.norm_eq_abs]

def region : Set (ℝ × U) :=
  {z | z.1 ∈ Icc 1 R ∧ z.1 ^ 2 + ‖lift3 z.2‖ ^ 2 < R^2}

lemma meas : MeasurableSet region := by
  exact (measurable_fst measurableSet_Icc).inter
    (measurableSet_lt ((measurable_fst.pow_const 2).add
      ((lift_pres.measurable.comp measurable_snd).norm.pow_const 2)) measurable_const)

lemma compare (x y : V) (h : dist x y = 2) :
    volume {z ∈ ball x R | dist z y ≤ dist z x} ≤ volume region := by
  have hn : ‖y-x‖ = ‖axis‖ := by
    rw [← dist_eq_norm,dist_comm,h]
    norm_num [axis]
  let e := (ℝ ∙ ((y-x)-axis))ᗮ.reflection
  have he : e (y-x) = axis := Submodule.reflection_sub hn
  have mp := coords_pres.comp (e.measurePreserving.comp (measurePreserving_add_right volume (-x)))
  rw [← mp.measure_preimage meas.nullMeasurableSet]
  apply measure_mono
  intro z hz
  let u := e (z + -x)
  have h₁ : ‖u‖ = dist z x := by unfold u; rw [e.norm_map,dist_eq_norm,sub_eq_add_neg]
  have h₂ : ‖u-axis‖ = dist z y := by
    rw [← he, ← map_sub, e.norm_map,dist_eq_norm,show z + -x - (y-x) = z-y by abel]
  obtain ⟨a,b⟩ := eqs u
  have hl : ‖u-axis‖ ≤ ‖u‖ := h₂.trans_le (hz.2.trans_eq h₁.symm)
  have hr : ‖u‖ < R := h₁.trans_lt (mem_ball.mp hz.1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have hc := pow_lt_pow_left₀ hr (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  change (coords u).1 ∈ Icc 1 R ∧ _ + ‖lift3 (coords u).2‖ ^ 2 < R ^ 2
  refine ⟨⟨by linarith, by nlinarith [sq_nonneg ‖lift3 (coords u).2‖,show (0:ℝ) ≤ R by norm_num [R]]⟩,?_⟩
  exact a.symm.trans_lt hc
def major (s : ℝ) : ℝ :=
  (3.82 * s ^ (3/2 : ℝ) - 2.27 * s ^ (5/2 : ℝ)) * (π * 4 / 3)

lemma major_bound {t : ℝ} (ht : t ∈ Icc 1 (61/50:ℝ)) :
    √((61/50:ℝ)^2 - t^2) ^ 3 * (π * 4 / 3) ≤ major ((61/50:ℝ)-t) := by
  obtain ⟨hl,hu⟩ := ht
  have ha : 0 ≤ (61/50:ℝ)-t := sub_nonneg.mpr hu
  have hb : 0 ≤ (61/50:ℝ)+t := by linarith
  have hs : √((61/50:ℝ)+t) ^ 3 ≤ 3.82 - 2.27 * ((61/50:ℝ)-t) := by
    have hh : √((61/50:ℝ)+t) ≤ ((61/50:ℝ)+t+2.25)/3 := by
      nlinarith [Real.sq_sqrt hb,sq_nonneg (√((61/50:ℝ)+t) - 1.5)]
    rw [pow_succ,Real.sq_sqrt hb]
    nlinarith [mul_le_mul_of_nonneg_left hh hb,mul_nonneg (sub_nonneg.mpr hl) ha]
  have h3 : ((61/50:ℝ)-t) ^ (3/2 : ℝ) = √((61/50:ℝ)-t)^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ha]
    norm_num
  have h5 : ((61/50:ℝ)-t) ^ (5/2 : ℝ) = ((61/50:ℝ)-t) ^ (3/2 : ℝ) * ((61/50:ℝ)-t) := by
    rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),Real.rpow_one]
  unfold major
  rw [h5,h3,show (61/50:ℝ)^2-t^2 = ((61/50:ℝ)-t)*((61/50:ℝ)+t) by ring,Real.sqrt_mul ha,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ √((61/50:ℝ)-t)^3 by positivity)]

lemma slice (t : ℝ) :
    volume (Prod.mk t ⁻¹' region) ≤
      (Icc 1 R).indicator (fun u => ENNReal.ofReal (major (R-u))) t := by
  by_cases ht : t ∈ Icc 1 R
  · rw [indicator_of_mem ht]
    let r := √(R^2 - t^2)
    have h : Prod.mk t ⁻¹' region ⊆ lift3 ⁻¹' ball 0 r := by
      intro u hu
      change t ∈ Icc 1 R ∧ t^2 + ‖lift3 u‖^2 < R^2 at hu
      change lift3 u ∈ ball 0 r
      rw [mem_ball,dist_zero_right]
      exact Real.lt_sqrt_of_sq_lt (by linarith [hu.2])
    apply (measure_mono h).trans
    rw [lift_pres.measure_preimage measurableSet_ball.nullMeasurableSet,
        EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by unfold r; positivity),
        ← ENNReal.ofReal_mul (by unfold r; positivity)]
    exact ENNReal.ofReal_le_ofReal (major_bound ht)
  · have h : Prod.mk t ⁻¹' region = ∅ := by
      ext u
      change (t ∈ Icc 1 R ∧ _) ↔ _
      simp [ht]
    rw [h,measure_empty]
    exact bot_le

lemma major_cont : Continuous major := by
  unfold major
  fun_prop (disch := norm_num)

lemma total :
    volume region ≤ ENNReal.ofReal (∫ t in (1:ℝ)..R, major (R-t)) := by
  have ha : IntegrableOn (fun t => major (R-t)) (Icc 1 R) :=
    (major_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hb : 0 ≤ᵐ[volume.restrict (Icc 1 R)] (fun t => major (R-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact le_trans (by change 0 ≤ _; positivity) (major_bound ht)
  rw [Measure.volume_eq_prod,Measure.prod_apply meas,
    intervalIntegral.integral_of_le (by norm_num [R]), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal ha hb, ← lintegral_indicator measurableSet_Icc]
  exact lintegral_mono slice

lemma bound :
    (∫ t in (1:ℝ)..R, major (R-t)) ≤ 33/250 := by
  rw [intervalIntegral.integral_comp_sub_left major,sub_self,show R-1 = 0.22 by norm_num [R]]
  have ha : Continuous (fun x : ℝ => 3.82 * x ^ (3/2:ℝ)) := by fun_prop (disch := norm_num)
  have hb : Continuous (fun x : ℝ => 2.27 * x ^ (5/2:ℝ)) := by fun_prop (disch := norm_num)
  unfold major
  rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)),integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num),Real.zero_rpow (by norm_num)]
  have he (n : ℕ) : (0.22 : ℝ) ^ ((n:ℝ)+1/2) = 0.22 ^ n * √0.22 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h2 := he 2
  have h3 := he 3
  simp only [Nat.cast_ofNat] at h2 h3
  rw [show (3/2:ℝ)+1 = 2+1/2 by norm_num, show (5/2:ℝ)+1 = 3+1/2 by norm_num,h2,h3]
  have hs : √0.22 ≤ 0.4691 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hp := mul_le_mul hs Real.pi_lt_d4.le Real.pi_pos.le (by norm_num)
  norm_num at hp ⊢
  linarith only [hp]

end
end CapFour

open CapFour MeasureTheory in
theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H1_R1.H1 := by
  intro x y he
  have h := (compare x y he).trans (total.trans (ENNReal.ofReal_le_ofReal bound))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by norm_num))
