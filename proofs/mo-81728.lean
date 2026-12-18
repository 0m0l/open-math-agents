import OMAStatements.S_mo_81728
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  rw [MeasureTheory.measure_union _ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1
    ring
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
    linarith
