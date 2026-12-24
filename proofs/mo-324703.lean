import OMAStatements.S_mo_324703

open MeasureTheory OMA.S_mo_324703
open scoped ENNReal BigOperators

private lemma ae_mem_sampleValues {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (x : Fin n → X) :
    ∀ᵐ a ∂empirical x, a ∈ sampleValues x := by
  classical
  unfold empirical
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr ?_) _
  intro i _
  exact (ae_dirac_iff (sampleValues x).measurableSet).mpr (by simp [sampleValues])

-- adapted from `PM_empirical` in Arxiv.id2303_01089.conjecture_1_4.lean
private lemma map_weighted_diracs {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) (s : Finset A) (w : A → ℝ≥0∞) :
    (∑ a ∈ s, w a • Measure.dirac a).map f = ∑ a ∈ s, w a • Measure.dirac (f a) := by
  rw [Measure.map_finset_sum hf.aemeasurable]
  simp only [Measure.map_smul, Measure.map_dirac' hf]

theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  intro X Y _ _ _ _ n m _ _ x y γ
  classical
  constructor
  · rintro ⟨hx, hy⟩
    have hfst : ∀ᵐ z ∂γ, z.1 ∈ sampleValues x :=
      ae_of_ae_map measurable_fst.aemeasurable (hx.symm ▸ ae_mem_sampleValues x)
    have hsnd : ∀ᵐ z ∂γ, z.2 ∈ sampleValues y :=
      ae_of_ae_map measurable_snd.aemeasurable (hy.symm ▸ ae_mem_sampleValues y)
    have hgrid : ∀ᵐ z ∂γ, z ∈ sampleValues x ×ˢ sampleValues y :=
      (hfst.and hsnd).mono fun _ hz => Finset.mem_product.mpr hz
    have htable := Measure.ae_mem_finset_iff.mp hgrid
    refine ⟨fun z => γ {z}, htable, ?_, ?_⟩
    · rw [← map_weighted_diracs measurable_fst, ← htable]
      exact hx
    · rw [← map_weighted_diracs measurable_snd, ← htable]
      exact hy
  · rintro ⟨w, rfl, hx, hy⟩
    exact ⟨(map_weighted_diracs measurable_fst _ _).trans hx,
      (map_weighted_diracs measurable_snd _ _).trans hy⟩
