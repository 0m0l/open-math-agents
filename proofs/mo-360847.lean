import OMAStatements.S_mo_360847
import Mathlib
open OMA.S_mo_360847

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360847.main) := by
  rintro ⟨e⟩
  let a (z : ℂ) : X := ⟨(z, 0), mul_zero z⟩
  let b (z : ℂ) : X := ⟨(0, z), zero_mul z⟩
  have hc := IsPreconnected.union (a 0) (Set.mem_range_self (f := a) 0) (Set.mem_range_self (f := b) 0) (isPreconnected_range (by fun_prop)) (isPreconnected_range (by fun_prop))
  have h (f : supportedSections) : f = 0 := Subtype.ext <| LocallyConstant.ext fun x => by
    refine (f.1.isLocallyConstant.apply_eq_of_isPreconnected hc ?_ (.inr ⟨1, rfl⟩)).trans (f.2 (b 1) one_ne_zero)
    rcases mul_eq_zero.1 x.2 with h | h
    · exact .inr ⟨x.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩
    · exact .inl ⟨x.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
  simpa using DFunLike.congr_fun (e.symm.injective (by rw [h (e.symm 1), map_zero]) : (1 : LocallyConstant Z ℤ) = 0) ⟨a 0, rfl⟩
