import OMAStatements.S_mo_435033

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_435033.main := by
  classical
  intro X Y _ _ μ _ π κ _ hπ h
  let ν := μ.map π
  let F : X → Y × X := fun x => (π x, x)
  have hF : Measurable F := hπ.prodMk measurable_id
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hπ.aemeasurable
  letI : IsProbabilityMeasure (μ.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hLaw : μ.map F = ν ⊗ₘ κ := by
    apply Measure.ext_prod
    intro B A hB hA
    let u : X → ℂ := A.indicator (fun _ => 1)
    let v : Y → ℂ := B.indicator (fun _ => 1)
    let J : Y × X → ℂ := (B ×ˢ A).indicator (fun _ => 1)
    have hprod (y : Y) (x : X) : u x * v y = J (y, x) := by
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [u, v, J, hx, hy]
    have hu : Measurable u := measurable_const.indicator hA
    have hv : Integrable v ν := (integrable_const (1 : ℂ)).indicator hB
    have hJ : Measurable J := measurable_const.indicator (hB.prod hA)
    have hJi : Integrable J (ν ⊗ₘ κ) := (integrable_const (1 : ℂ)).indicator (hB.prod hA)
    have heq := h u v hu ⟨1, fun x => (norm_indicator_le_norm_self (s := A) (fun _ : X => (1 : ℂ)) x).trans_eq norm_one⟩ hv
    have hL : (∫ x, u x * v (π x) ∂μ) = ∫ z, J z ∂μ.map F := by
      rw [integral_map hF.aemeasurable hJ.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x => hprod (π x) x))
    have hR : (∫ y, (∫ x, u x ∂κ y) * v y ∂ν) = ∫ z, J z ∂(ν ⊗ₘ κ) := by
      rw [Measure.integral_compProd hJi]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change (∫ x, u x ∂κ y) * v y = ∫ x, J (y, x) ∂κ y
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall (hprod y))
    rw [hL, hR] at heq
    change (∫ z, (B ×ˢ A).indicator (fun _ => (1 : ℂ)) z ∂μ.map F) =
      ∫ z, (B ×ˢ A).indicator (fun _ => (1 : ℂ)) z ∂(ν ⊗ₘ κ) at heq
    rw [integral_indicator_const _ (hB.prod hA), integral_indicator_const _ (hB.prod hA)] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (Complex.ofReal_injective (by simpa [Complex.real_smul, measureReal_def] using heq))
  intro f g hf hg ⟨C, hC⟩
  have hμ : κ ∘ₘ ν = μ := by
    rw [← Measure.snd_compProd, ← hLaw, Measure.snd, Measure.map_map measurable_snd hF]
    exact Measure.map_id
  have hfκ : Integrable f (κ ∘ₘ ν) := hμ.symm ▸ hf
  have hfprod : Integrable (fun p : Y × X => f p.2) (ν ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hfκ.aestronglyMeasurable).mpr hfκ
  have hprod : Integrable (fun p : Y × X => f p.2 * g p.1) (ν ⊗ₘ κ) :=
    hfprod.mul_bdd (hg.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.1)
  have hprod' : Integrable (fun p : Y × X => f p.2 * g p.1) (μ.map F) := hLaw.symm ▸ hprod
  refine ⟨Measure.ae_integrable_of_integrable_comp hfκ, ?_, ?_⟩
  · rw [Measure.compProd] at hprod
    simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply, integral_mul_const] using
      hprod.integral_compProd
  · have hm := integral_map hF.aemeasurable hprod'.aestronglyMeasurable
    calc
      (∫ x, f x * g (π x) ∂μ) = ∫ p, f p.2 * g p.1 ∂μ.map F := hm.symm
      _ = ∫ p, f p.2 * g p.1 ∂(ν ⊗ₘ κ) := by rw [hLaw]
      _ = ∫ y, ∫ x, f x * g y ∂κ y ∂ν := Measure.integral_compProd hprod
      _ = ∫ y, (∫ x, f x ∂κ y) * g y ∂ν := by simp_rw [integral_mul_const]
