import OMAStatements.S_mo_432449
import Mathlib

-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _
  intro μ
  have hne : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := γ)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at this
    exact zero_ne_one this
  set ν : Kernel X Z := condDistrib id π γ with hν
  have hρ : μ ⊗ₘ ν = γ.map (fun z => (π z, id z)) :=
    compProd_map_condDistrib aemeasurable_id
  have hS : MeasurableSet {p : X × Z | π p.2 ≠ p.1} :=
    (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
  have hfib : ∀ᵐ x ∂μ, ν x (π ⁻¹' {x})ᶜ = 0 := by
    have h0 : (μ ⊗ₘ ν) {p : X × Z | π p.2 ≠ p.1} = 0 := by
      rw [hρ, Measure.map_apply (hπ.prodMk measurable_id) hS]
      simp
    rw [Measure.compProd_apply hS, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hS)] at h0
    filter_upwards [h0] with x hx
    rw [Pi.zero_apply] at hx
    convert hx using 2
    ext z
    simp [eq_comm]
  refine ⟨ν, inferInstance, hfib, ?_, ?_⟩
  · intro C hC
    exact ((ν.measurable_coe hC).comp hπ).ennreal_toReal
  · intro f hf
    have hg : Integrable (fun p : X × Z => f p.2) (μ ⊗ₘ ν) := by
      rw [hρ]
      exact hf.comp_snd_map_prodMk π
    have e1 : ∫ p, f p.2 ∂(μ ⊗ₘ ν) = ∫ z, f z ∂γ := by
      rw [hρ, integral_map (hπ.prodMk measurable_id).aemeasurable]
      all_goals first | rfl | (rw [← hρ]; exact hg.1)
    rw [← e1, Measure.integral_compProd hg]
    apply integral_congr_ae
    filter_upwards [hfib] with x hx
    have : (ν x).restrict (π ⁻¹' {x}) = ν x := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      exact hx
    simp only [this]
