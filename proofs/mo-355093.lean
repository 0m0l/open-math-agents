import OMAStatements.S_mo_355093
import Mathlib

namespace OMA.S_mo_355093.Proof

theorem all_four : ∀ t : Fin 16, t ≠ 0 → componentDegree t = 4 := by
  decide +kernel

end OMA.S_mo_355093.Proof

open OMA.S_mo_355093 OMA.S_mo_355093.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_355093.main := by
  refine ⟨⟨1, by decide, all_four 1 (by decide)⟩, ?_⟩
  rintro d ⟨t, ht, rfl⟩
  exact (all_four t ht).ge
