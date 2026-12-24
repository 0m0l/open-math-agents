import OMAReductions.R_arxiv_2506_17118_R1_H3_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology Classical

private theorem rotationLaw (n : ℕ) (t : ℝ) :
    ((standardLaw n).prod (standardLaw n)).map (ContinuousLinearMap.rotation t) =
      (standardLaw n).prod (standardLaw n) := by
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have law (z) : HasLaw (f z) (gaussianReal 0 1) (standardLaw n) :=
    ⟨(measurable_pi_apply z).aemeasurable,(measurePreserving_eval (α := fun _ => ℝ)
      (fun _ : Fin n × Fin n => gaussianReal 0 1) z).map_eq⟩
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hg (z) : HasGaussianLaw (f z) (standardLaw n) := by
    constructor
    rw [(law z).map_eq]
    infer_instance
  have : IsGaussian (standardLaw n) := by
    have h := (indep.hasGaussianLaw hg).isGaussian_map
    change IsGaussian ((standardLaw n).map id) at h
    rwa [Measure.map_id] at h
  apply IsGaussian.map_rotation_eq_self
  have h := (IsGaussian.memLp_id (standardLaw n) 1 (by simp)).integrable le_rfl
  ext z
  rw [eval_integral (fun i => h.eval i) z]
  exact (law z).integral_eq.trans integral_id_gaussianReal

private theorem averageSix {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ) :
    ENNReal.ofReal ((∫ x, f x ∂μ)^6) ≤ ∫⁻ x, ENNReal.ofReal ((f x)^6) ∂μ := by
  let g (x : ℝ) := x^6
  have hp : 0 ≤ᵐ[μ] g ∘ f := Eventually.of_forall fun x => by
    change 0 ≤ f x ^ 6
    positivity
  by_cases ht : (∫⁻ x, ENNReal.ofReal ((f x)^6) ∂μ) = ∞
  · rw [ht]; exact le_top
  have hi : Integrable (g ∘ f) μ :=
    ⟨hf.aestronglyMeasurable.pow _,(hasFiniteIntegral_iff_ofReal hp).mpr (lt_top_iff_ne_top.mpr ht)⟩
  have hcv : ConvexOn ℝ Set.univ g := (show Even 6 from by decide).convexOn_pow
  have h := hcv.map_integral_le (by unfold g; fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hf hi
  exact (ENNReal.ofReal_le_ofReal h).trans (ofReal_integral_eq_lintegral_ofReal hi hp).le


private theorem pathSix (n : ℕ) (F : GaussianMatrix n → ℝ)
    (G : GaussianMatrix n × GaussianMatrix n → ℝ) (hg : Continuous G)
    (hd : ∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t)
    (z : GaussianMatrix n × GaussianMatrix n) :
    ENNReal.ofReal ((F z.1 - F z.2)^6) ≤ ENNReal.ofReal ((Real.pi/2)^5) *
      ∫⁻ t in Set.Ioc (0:ℝ) (Real.pi/2),
        ENNReal.ofReal ((G (ContinuousLinearMap.rotation t z))^6) := by
  let L := Real.pi/2
  have hl : 0 < L := by unfold L; positivity
  let f (t : ℝ) := G (ContinuousLinearMap.rotation t z)
  have hc : Continuous f := by
    unfold f
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  have e : (∫ t in Set.Ioc (0:ℝ) L, f t) = F z.2 - F z.1 := by
    rw [← intervalIntegral.integral_of_le hl.le]
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd z t) (hc.intervalIntegrable 0 L)
    simpa [f,L,ContinuousLinearMap.rotation_apply] using a
  have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x^6) := (show Even 6 from by decide).convexOn_pow
  have hi : IntegrableOn (fun t => (f t)^6) (Set.Ioc 0 L) volume := (hc.pow 6).integrableOn_Ioc
  have h := hcv.map_set_average_le (by fun_prop) isClosed_univ
    (μ := volume) (t := Set.Ioc 0 L) (f := f)
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr hl).ne')
    (by rw [Real.volume_Ioc]; finiteness)
    (Eventually.of_forall fun _ => Set.mem_univ _) hc.integrableOn_Ioc hi
  simp only [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left hl.le,smul_eq_mul,e] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ L^6 by positivity)
  have he : (F z.1-F z.2)^6 ≤ L^5 * (∫ t in Set.Ioc 0 L, (f t)^6) := by
    calc
      _ = L^6 * (L⁻¹ * (F z.2 - F z.1))^6 := by field_simp; ring
      _ ≤ _ := h'.trans_eq (by field_simp)
  have v := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => by dsimp; positivity)] at v
  exact v

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1_H4_R1.H1 := by
  intro n F G hf hg hfi hd V hv hb ε he
  let L := Real.pi/2
  have hl : 0 < L := by unfold L; positivity
  let μ := standardLaw n
  have : IsProbabilityMeasure μ := by unfold μ standardLaw; infer_instance
  let E := μ.prod μ
  let m := ∫ B, F B ∂μ
  let P (z : GaussianMatrix n × GaussianMatrix n) := ENNReal.ofReal ((F z.1 - F z.2)^6)
  let D (z : GaussianMatrix n × GaussianMatrix n) := ENNReal.ofReal ((G z)^6)
  have mp : Measurable P := by unfold P; fun_prop
  have md : Measurable D := by unfold D; fun_prop
  have bd : (∫⁻ z, D z ∂E) ≤ ENNReal.ofReal V := by
    unfold E
    rw [lintegral_prod _ md.aemeasurable]
    apply le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal V) hb)
    simp
  have rot (t : ℝ) : (∫⁻ z, D (ContinuousLinearMap.rotation t z) ∂E) ≤ ENNReal.ofReal V := by
    rw [← lintegral_map md (ContinuousLinearMap.rotation t).continuous.measurable,
      show E.map (ContinuousLinearMap.rotation t) = E from rotationLaw n t]
    exact bd
  have pair : (∫⁻ z, P z ∂E) ≤ ENNReal.ofReal (L^6 * V) := by
    let B (z : GaussianMatrix n × GaussianMatrix n) (t : ℝ) :=
      D (ContinuousLinearMap.rotation t z)
    have hB : Measurable (Function.uncurry B) := by
      apply md.comp
      simp only [ContinuousLinearMap.rotation_apply]
      fun_prop
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (L^5) * (∫⁻ t in Set.Ioc (0:ℝ) L, B z t) ∂E :=
        lintegral_mono (pathSix n F G hg hd)
      _ = ENNReal.ofReal (L^5) * ∫⁻ t in Set.Ioc (0:ℝ) L, ∫⁻ z, B z t ∂E := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hB.aemeasurable]
      _ ≤ ENNReal.ofReal (L^5) * ∫⁻ _t in Set.Ioc (0:ℝ) L, ENNReal.ofReal V :=
        mul_le_mul_of_nonneg_left (lintegral_mono rot) bot_le
      _ = _ := by
        rw [setLIntegral_const,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul hv,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  let Z (A : GaussianMatrix n) := ENNReal.ofReal ((F A - m)^6)
  have est : (∫⁻ A, Z A ∂μ) ≤ ENNReal.ofReal (L^6 * V) := by
    unfold E at pair
    rw [lintegral_prod _ mp.aemeasurable] at pair
    apply le_trans _ pair
    apply lintegral_mono
    intro A
    have hc : Integrable (fun _ : GaussianMatrix n => F A) μ := integrable_const _
    have h := averageSix μ (fun B => F A - F B) (hc.sub hfi)
    rw [integral_sub hc hfi,integral_const,probReal_univ,one_smul] at h
    exact h
  have mz : Measurable Z := by unfold Z; fun_prop
  have pos : 0 < ENNReal.ofReal (ε^6) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  refine le_trans ?_ ((meas_ge_le_lintegral_div mz.aemeasurable pos.ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right est _))
  apply measure_mono
  intro A h
  apply ENNReal.ofReal_le_ofReal
  exact (pow_le_pow_left₀ he.le h 6).trans_eq ((show Even 6 from by decide).pow_abs _)
