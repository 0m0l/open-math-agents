import OMAStatements.S_mo_252607
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  have e : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, {ω | t ≤ |X i ω|} := by ext; simp
  rw [e]
  calc μ.real (⋃ i, {ω | t ≤ |X i ω|}) ≤ ∑ i, μ.real {ω | t ≤ |X i ω|} :=
        MeasureTheory.measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum (fun i _ => h i)
    _ = d * B := by simp
