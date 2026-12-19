import OMAStatements.S_mo_343166
import Mathlib

open MeasureTheory in
lemma fwd343 (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (h0 : ∫⁻ p, edist p.1 p.2 ∂(μ.prod μ) = 0) : ∃ x : unitInterval, μ = Measure.dirac x := by
  have hae : ∀ᵐ p ∂(μ.prod μ), edist p.1 p.2 = 0 := by
    have := (lintegral_eq_zero_iff (by fun_prop)).mp h0
    filter_upwards [this] with p hp using hp
  have hnull : (μ.prod μ) {p : unitInterval × unitInterval | edist p.1 p.2 ≠ 0} = 0 := by
    rw [← ae_iff] at *
    simpa using hae
  have hz : IsZeroOneMeasure μ := by
    constructor
    intro s hs
    have hprod : μ s * μ sᶜ = 0 := by
      rw [← Measure.prod_prod]
      apply measure_mono_null _ hnull
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [Set.mem_ofPred_eq, ne_eq, edist_eq_zero]
      rintro rfl
      exact hb ha
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff hs).mp h)
  exact IsZeroOneMeasure.exists_eq_dirac

open OMA.S_mo_343166 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ _
  constructor
  · intro h
    apply fwd343
    apply le_antisymm _ zero_le
    rw [← h, maximalSelfCost]
    refine le_iSup_of_le ⟨μ.prod μ, ?_, ?_⟩ le_rfl
    · simp
    · simp
  · rintro ⟨x, rfl⟩
    rw [maximalSelfCost]
    refine le_antisymm (iSup_le fun π => ?_) zero_le
    obtain ⟨π, h1, h2⟩ := π
    have e1 : ∀ᵐ p ∂π, p.1 = x := by
      rw [ae_iff]
      have : (π.map Prod.fst) {x}ᶜ = (Measure.dirac x) {x}ᶜ := by rw [h1]
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x).compl] at this
      have h' : π (Prod.fst ⁻¹' {x}ᶜ) = 0 := by rw [this]; simp
      exact h'
    have e2 : ∀ᵐ p ∂π, p.2 = x := by
      rw [ae_iff]
      have : (π.map Prod.snd) {x}ᶜ = (Measure.dirac x) {x}ᶜ := by rw [h2]
      rw [Measure.map_apply measurable_snd (measurableSet_singleton x).compl] at this
      have h' : π (Prod.snd ⁻¹' {x}ᶜ) = 0 := by rw [this]; simp
      exact h'
    have : ∫⁻ p, edist p.1 p.2 ∂π = ∫⁻ _, 0 ∂π := by
      apply lintegral_congr_ae
      filter_upwards [e1, e2] with p hp1 hp2
      simp [hp1, hp2]
    simp [this]
