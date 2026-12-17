import OMAStatements.S_mo_224818

namespace OMA.S_mo_224818

open MeasureTheory
open scoped ENNReal

lemma sp_snd {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ρ : Measure (Ω × Ω)}
    (h1 : ρ.map Prod.fst = μ) (h2 : ρ.map Prod.swap = ρ) : ρ.map Prod.snd = μ := by
  have : ρ.map Prod.snd = (ρ.map Prod.swap).map Prod.fst := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  rw [this, h2, h1]

lemma sp_necessary {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) (h : HasSteinPair μ g) : (∫ x, g x ∂μ) = 0 := by
  obtain ⟨ρ, rate, hr0, _, h1, h2, hint⟩ := h
  have hs := hint Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at hs
  have hsnd := sp_snd h1 h2
  have e : (∫ z, g z.2 ∂ρ) = ∫ x, g x ∂μ := by
    rw [← hsnd, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  rw [e] at hs
  have : rate * ∫ x, g x ∂μ = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact h

lemma sp_sufficient {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) (hi : Integrable g μ) (h0 : (∫ x, g x ∂μ) = 0) :
    HasSteinPair μ g := by
  have hd : Measurable (fun x : Ω => (x, x)) := measurable_id.prodMk measurable_id
  let ρ : Measure (Ω × Ω) := (1 / 2 : ℝ≥0∞) • μ.map (fun x => (x, x)) +
    (1 / 2 : ℝ≥0∞) • μ.prod μ
  refine ⟨ρ, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp only [ρ, Measure.map_add _ _ measurable_fst, Measure.map_smul,
      Measure.map_map measurable_fst hd, Measure.map_fst_prod, measure_univ, one_smul]
    have : (Prod.fst ∘ fun x : Ω => (x, x)) = id := rfl
    rw [this, Measure.map_id, ← add_smul]
    rw [ENNReal.add_halves, one_smul]
  · simp only [ρ, Measure.map_add _ _ measurable_swap, Measure.map_smul,
      Measure.map_map measurable_swap hd, Measure.prod_swap]
    rfl
  · intro s hs
    have hf : Measurable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2) :=
      ((measurable_const.indicator hs).comp measurable_fst).mul (hg.comp measurable_snd)
    have hbound : ∀ x : Ω, ‖s.indicator (fun _ => (1 : ℝ)) x * g x‖ ≤ ‖g x‖ := by
      intro x
      by_cases hx : x ∈ s <;> simp [hx]
    have hI1 : Integrable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2)
        (μ.map (fun x => (x, x))) := by
      rw [integrable_map_measure hf.aestronglyMeasurable hd.aemeasurable]
      show Integrable (fun x : Ω => s.indicator (fun _ => (1 : ℝ)) x * g x) μ
      exact hi.mono ((measurable_const.indicator hs).mul hg).aestronglyMeasurable
        (Filter.Eventually.of_forall hbound)
    have hI2 : Integrable (fun z : Ω × Ω => s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2)
        (μ.prod μ) :=
      Integrable.mul_prod ((integrable_const (1 : ℝ)).indicator hs) hi
    rw [integral_add_measure (hI1.smul_measure (by simp)) (hI2.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure,
      integral_map hd.aemeasurable hf.aestronglyMeasurable,
      integral_prod_mul (f := fun x => s.indicator (fun _ => (1 : ℝ)) x) (g := g), h0, mul_zero,
      smul_zero, add_zero]
    have e : (fun x : Ω => s.indicator (fun _ => (1 : ℝ)) x * g x) = s.indicator g := by
      funext x; by_cases hx : x ∈ s <;> simp [hx]
    simp only [e, integral_indicator hs, smul_eq_mul]
    norm_num

end OMA.S_mo_224818

open OMA.S_mo_224818 in
theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n μ _ g _ hg hi
  exact ⟨sp_necessary hg, sp_sufficient hg hi⟩
