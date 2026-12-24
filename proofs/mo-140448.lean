import OMAStatements.S_mo_140448
import Mathlib

namespace OMA.MO140448

open OMA.S_mo_140448

open OMA.S_mo_140448

theorem main' : 
    ∀ (p : Polynomial ℂ), Polynomial.derivative p ≠ 0 →
    {z : ℂ | (Polynomial.derivative p).IsRoot z}.Finite
    := by
  intro p hp
  refine ((Polynomial.derivative p).roots.toFinset.finite_toSet).subset (fun x hx => ?_)
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx))

end OMA.MO140448

theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  exact OMA.MO140448.main'
