import OMAStatements.S_mo_504339
import Mathlib

open CategoryTheory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨NatIso.ofComponents (fun F => (yonedaOpCompYonedaObj F).symm) ?_⟩
  intro F G f
  ext c : 2
  exact (largeCurriedYonedaLemma (C := C)).inv.app c |>.naturality f
