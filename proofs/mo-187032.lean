import OMAStatements.S_mo_187032
import Mathlib

open MeasureTheory Set OMA.S_mo_187032 VectorMeasure

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro h
  have hc := h ∅ (by simp) (fun μ => μ {0}) (by
    intro ε hε
    exact ⟨1, one_pos, by simp⟩)
  let φ : unitInterval → SignedMeasure unitInterval :=
    fun t => (Measure.dirac t).toSignedMeasure
  have hφ : @Continuous _ _ _ weakStar φ := by
    unfold weakStar
    rw [continuous_induced_rng]
    refine continuous_pi fun f => ?_
    have : ∀ t, ∫ᵛ s, f s ∂<•(φ t) = f t := by
      intro t
      simp [φ, integral_toSignedMeasure]
    simp only [Function.comp_def, this]
    exact f.continuous
  have hcomp : Continuous (fun t : unitInterval => (φ t) {0}) := by
    letI := weakStar
    exact hc.comp hφ
  have hval : ∀ t : unitInterval, (φ t) {0} = if t = 0 then 1 else 0 := by
    intro t
    simp only [φ, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _),
      measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator,
      Set.mem_singleton_iff, Pi.one_apply]
    split_ifs <;> simp
  have hmem : (1/2 : ℝ) ∈ Set.Icc ((fun t : unitInterval => (φ t) {0}) 1)
      ((fun t : unitInterval => (φ t) {0}) 0) := by
    simp only [hval]
    simp
    norm_num
  obtain ⟨c, hc'⟩ := intermediate_value_univ (1 : unitInterval) 0 hcomp hmem
  have := hval c
  simp only at hc'
  rw [this] at hc'
  split_ifs at hc' <;> norm_num at hc'
