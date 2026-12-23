import OMAStatements.S_mo_419894
import Mathlib

/-! Use reflection symmetry on each truncation and estimate the singular integral. -/
open OMA.S_mo_419894 in
open Set in
open MeasureTheory in
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  have a : Continuous radius := by
    unfold radius
    fun_prop
  have b (z : ℝ × ℝ) : radius (-z.1, z.2) = radius z := by
    unfold radius
    simp
  have c (z : ℝ × ℝ) : kernel (-z.1, z.2) = -kernel z := by
    unfold kernel
    rw [b]
    simp [neg_div]
  have d (z : ℝ × ℝ) : |z.1| ≤ radius z :=
    abs_le_sqrt (by nlinarith [sq_nonneg z.2])
  have f (z : ℝ × ℝ) : |z.2| ≤ radius z :=
    abs_le_sqrt (by nlinarith [sq_nonneg z.1])
  have g (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
      IntegrableOn kernel {z | ε ≤ radius z ∧ radius z ≤ R} ∧
        ∫ z in {z | ε ≤ radius z ∧ radius z ≤ R}, kernel z = 0 := by
    set A : Set (ℝ × ℝ) := {z | ε ≤ radius z ∧ radius z ≤ R} with hA
    have G : IsClosed A :=
      (isClosed_le continuous_const a).inter (isClosed_le a continuous_const)
    have hAm : MeasurableSet A := G.measurableSet
    have hAk : IsCompact A := by
      refine Metric.isCompact_of_isClosed_isBounded G
        ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset ?_)
      intro z hz
      have hz2 : radius z ≤ R := hz.2
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by rw [norm_eq_abs]; linarith [d z])
        (by rw [norm_eq_abs]; linarith [f z])
    have E : ContinuousOn kernel A := by
      unfold kernel
      refine continuous_fst.continuousOn.div (a.pow 3).continuousOn fun z hz => ?_
      have : 0 < radius z := lt_of_lt_of_le hε hz.1
      positivity
    refine ⟨E.integrableOn_compact hAk, ?_⟩
    rw [← integral_indicator hAm]
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
    have F : ∀ z, A.indicator kernel (e z) = - A.indicator kernel z := by
      intro z
      have he : e z = (-z.1, z.2) := rfl
      have C : e z ∈ A ↔ z ∈ A := by
        rw [he]
        show (ε ≤ radius _ ∧ radius _ ≤ R) ↔ (ε ≤ radius z ∧ radius z ≤ R)
        rw [b]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem (C.mpr hz), indicator_of_mem hz, he, c]
      · rw [indicator_of_notMem (mt C.mp hz), indicator_of_notMem hz, neg_zero]
    have := hmp.integral_comp' (A.indicator kernel)
    simp only [F, integral_neg] at this
    linarith
  have i (ε : ℝ) (hε : 0 < ε) : ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
    intro h
    set D : Set (ℝ × ℝ) := {z | ε ≤ z.1 ∧ |z.2| ≤ z.1} with hD
    have hDm : MeasurableSet D := by
      have : IsClosed D := (isClosed_le continuous_const continuous_fst).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
      exact this.measurableSet
    have hDE : D ⊆ {z | ε ≤ radius z} := by
      intro z hz
      have h1 : ε ≤ z.1 := hz.1
      show ε ≤ radius z
      linarith [d z, le_abs_self z.1]
    have B : ∀ z ∈ D, 1 / (8 * z.1 ^ 2) ≤ kernel z := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only at hx hy ⊢
      have hx0 : 0 < x := lt_of_lt_of_le hε hx
      have hy2 : y ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      have hr0 : x ≤ radius (x, y) := by
        have := d (x, y)
        simp only at this
        linarith [le_abs_self x]
      have hr2 : radius (x, y) ≤ 2 * x := sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hrp : 0 < radius (x, y) := lt_of_lt_of_le hx0 hr0
      simp only [kernel]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : radius (x, y) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hrp.le hr2 3
      nlinarith
    have hgD : IntegrableOn (fun z : ℝ × ℝ => 1 / (8 * z.1 ^ 2)) D := by
      refine Integrable.mono' (h.mono_set hDE) ?_ ?_
      · exact (by fun_prop : Measurable fun z : ℝ × ℝ => 1 / (8 * z.1 ^ 2)).aestronglyMeasurable
      · refine (ae_restrict_iff' hDm).mpr (ae_of_all _ fun z hz => ?_)
        rw [norm_of_nonneg (by positivity)]
        exact B z hz
    have hI : Integrable (D.indicator fun z : ℝ × ℝ => 1 / (8 * z.1 ^ 2))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (integrable_indicator_iff hDm).mpr hgD
    have hP := hI.integral_norm_prod_left
    have hφ : ∀ x ∈ Ioi ε,
        (∫ y, ‖D.indicator (fun z : ℝ × ℝ => 1 / (8 * z.1 ^ 2)) (x, y)‖) = (1 / 4) * x⁻¹ := by
      intro x hx
      have hx0 : 0 < x := lt_trans hε hx
      have hxe : ε ≤ x := le_of_lt hx
      have : ∀ y, ‖D.indicator (fun z : ℝ × ℝ => 1 / (8 * z.1 ^ 2)) (x, y)‖ =
          (Icc (-x) x).indicator (fun _ => 1 / (8 * x ^ 2)) y := by
        intro y
        by_cases hy : y ∈ Icc (-x) x
        · have hm : (x, y) ∈ D := ⟨hxe, abs_le.mpr hy⟩
          rw [indicator_of_mem hm, indicator_of_mem hy, norm_of_nonneg (by positivity)]
        · have hm : (x, y) ∉ D := fun h' => hy (abs_le.mp h'.2)
          rw [indicator_of_notMem hm, indicator_of_notMem hy, norm_zero]
      simp_rw [this]
      rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      field_simp
      ring
    have h2 : IntegrableOn (fun x : ℝ => (1 / 4) * x⁻¹) (Ioi ε) :=
      hP.integrableOn.congr_fun (fun x hx => hφ x hx) measurableSet_Ioi
    have h3 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioi ε) :=
      IntegrableOn.congr_fun (h2.const_mul 4) (fun x _ => by ring) measurableSet_Ioi
    exact not_integrableOn_Ioi_inv h3

  intro ε hε
  exact ⟨fun R => g ε hε R, i ε hε⟩
