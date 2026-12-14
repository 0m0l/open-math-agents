import OMAStatements.S_arxiv_2203_06713
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T _ rank hrank hcover hcompat hlaw
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, rank (Y (n + 1) ω) = rank (Y n ω) + 1 := by
    intro n
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ (xs : Fin (n + 1) → S) (y : S)
      (_ : T (xs (Fin.last n)) y = 0),
      OMA.S_arxiv_2203_06713.history Y xs ∩ {ω | Y (n + 1) ω = y})
    · intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      simp only [Set.mem_iUnion]
      refine ⟨fun i => Y i ω, Y (n + 1) ω, ?_, fun i => rfl, rfl⟩
      by_contra h
      apply hω
      have h2 := hcover _ _ ((hcompat _ _).mp h)
      simp only [Fin.val_last] at h2
      exact h2.symm
    · rw [measure_iUnion_null_iff]
      intro xs
      rw [measure_iUnion_null_iff]
      intro y
      rw [measure_iUnion_null_iff]
      intro hT
      rw [hlaw, hT, mul_zero]
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hω n, ih]; ring
  refine ⟨hall, ?_⟩
  intro x hx n
  have hmeas : ∀ s : Set S, MeasurableSet s := fun s => s.to_countable.measurableSet
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) (hmeas _)]
    have hae : ∀ᵐ ω ∂μ, ω ∈ Y n ⁻¹' {y | rank y = rank x + n} := by
      filter_upwards [hall, hx] with ω h1 h2
      show rank (Y n ω) = rank x + n
      rw [h1 n, h2]
    rw [measure_congr (Filter.eventuallyEq_set.mpr (hae.mono fun ω h => iff_of_true h (Set.mem_univ ω))),
      measure_univ]
  · intro y hy
    rw [Measure.map_apply (hY n) (hmeas _)]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hall, hx] with ω h1 h2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have hr : rank (Y k ω) = rank y := by rw [hk]
      rw [h1 k, h2, hy] at hr
      have hkn : k = n := by omega
      rw [← hkn]; exact hk
