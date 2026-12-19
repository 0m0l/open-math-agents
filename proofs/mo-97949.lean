import OMAStatements.S_mo_97949
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩,
    ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨⟨t, -, h1, h2, -⟩, ⟨s, -, h3, h4, -⟩⟩
  funext i
  fin_cases i
  · exact h2.symm.trans h1
  · exact h3.symm.trans h4
