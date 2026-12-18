import OMAStatements.S_mse_4325531

-- Two points in the same component enclose an interval of measure zero, so they coincide.
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mse_4325531.main := by
  intro A hA
  refine ⟨Set.countable_of_injective_of_countable_image ?_, fun h => h.image _⟩
  intro x hx y hy same
  have mem : y ∈ connectedComponentIn A x := same.symm ▸ mem_connectedComponentIn hy
  have interval := isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
    (mem_connectedComponentIn hx) mem
  have zero := measure_mono_null (interval.trans (connectedComponentIn_subset A x)) hA
  simp [Real.volume_interval] at zero
  linarith
