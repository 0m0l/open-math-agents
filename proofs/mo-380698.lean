import OMAStatements.S_mo_380698
import Mathlib

open OMA.S_mo_380698


theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => Prod.swap_swap p, fun p => ⟨fun h => (Prod.ext_iff.mp h).2, fun h => Prod.ext h.symm h⟩, ?_⟩
  exact ⟨⟨⟨fun x => ⟨(x, x), rfl⟩, fun p => p.1.1, fun x => rfl, fun p => Subtype.ext (Prod.ext rfl p.2)⟩,
    by fun_prop, by fun_prop⟩⟩
