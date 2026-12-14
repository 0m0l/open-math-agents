import OMAStatements.S_mo_271382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h x
  obtain ⟨xv, hx⟩ := x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := OMA.S_mo_271382.reln (m + 2)) xv
  have hx' : Ideal.Quotient.mk (OMA.S_mo_271382.reln m) z = 0 := hx
  refine ⟨⟨Ideal.Quotient.mk (OMA.S_mo_271382.reln n) z, ?_⟩, ?_⟩
  · change Ideal.Quotient.mk (OMA.S_mo_271382.reln m) z = 0
    exact hx'
  · rfl
