import OMAStatements.S_mo_441285
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441285.main) := by
  classical
  intro h
  let μ : Measure Bool := 2 • (Measure.dirac true + Measure.dirac false)
  let ν : Measure Bool := 3 • Measure.dirac true + Measure.dirac false
  have hμ : ∀ s : Set Bool, μ s = 2 * ((if true ∈ s then 1 else 0) + (if false ∈ s then 1 else 0)) := by
    intro s
    simp [μ, Measure.dirac_apply', Set.indicator_apply]; split_ifs <;> norm_num
  have hν : ∀ s : Set Bool, ν s = 3 * (if true ∈ s then 1 else 0) + (if false ∈ s then 1 else 0) := by
    intro s
    simp [ν, Measure.dirac_apply', Set.indicator_apply]
  have huniv : ν Set.univ = μ Set.univ := by
    rw [hμ, hν]; simp; norm_num
  have hac : ν ≪ μ := by
    intro s hs
    rw [hμ] at hs
    rw [hν]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp_all
  obtain ⟨T, hT, he⟩ := h Bool μ ν huniv hac
  have := congrArg (fun m : Measure Bool => m {true}) he
  rw [Measure.map_apply hT (measurableSet_singleton true), hν, hμ] at this
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
  cases h1 : T true <;> cases h2 : T false <;> simp [h1, h2] at this <;> norm_num at this
