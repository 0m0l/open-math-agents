import OMAStatements.S_mo_337266
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

theorem OMA.aux_dirac_of_compl_null {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (μ : Measure X) [IsProbabilityMeasure μ] (h : μ {x}ᶜ = 0) :
    μ = Measure.dirac x := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hx : x ∈ s
  · simp only [hx, Set.indicator_of_mem, Pi.one_apply]
    have h1 : μ sᶜ = 0 := measure_mono_null (fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl; exact hy hx) h
    exact (prob_compl_eq_zero_iff hs).mp h1
  · simp only [hx, not_false_eq_true, Set.indicator_of_notMem]
    exact measure_mono_null (fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl; exact hx hy) h

theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  intro X _ _ x μ ν _ _ t ht0 ht1 h
  have hm : MeasurableSet ({x}ᶜ : Set X) := (measurableSet_singleton x).compl
  have e := congrArg (fun m : Measure X => m {x}ᶜ) h
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at e
  rw [Measure.dirac_apply' _ hm] at e
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false, not_false_eq_true,
    Set.indicator_of_notMem] at e
  have h2 := e.symm
  rw [add_eq_zero] at h2
  obtain ⟨h3, h4⟩ := h2
  have t0 : t ≠ 0 := ht0.ne'
  have t1 : 1 - t ≠ 0 := (tsub_pos_of_lt ht1).ne'
  refine ⟨OMA.aux_dirac_of_compl_null x μ ?_, OMA.aux_dirac_of_compl_null x ν ?_⟩
  · exact (mul_eq_zero.mp h3).resolve_left t0
  · exact (mul_eq_zero.mp h4).resolve_left t1
