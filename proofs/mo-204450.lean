import OMAStatements.S_mo_204450
import Mathlib
open OMA.S_mo_204450
theorem OMA.solution : type_of% @OMA.S_mo_204450.main := by
  intro k _ h
  have := congrArg (QuotientAddGroup.lift (relations k) (FreeAbelianGroup.lift fun A => (Module.finrank k A.V : ℤ)) ((AddSubgroup.closure_le _).2 ?_)) h
  · erw [QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk] at this
    simp [regular, residue] at this
  rintro _ ⟨A, B, C, ⟨i, p, -, -, hi, he, hp⟩, rfl⟩
  have := p.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.1 he, LinearMap.finrank_range_of_inj hi, LinearMap.range_eq_top.2 hp, finrank_top] at this
  simp
  omega
