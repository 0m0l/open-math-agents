-- Upstream: statements/mo-460455.lean (declaration OMA.S_mo_460455.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_460455
import Mathlib

open OMA.S_mo_460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main :=
  ⟨fun _ _ _ _ _ => spectrum.units_conjugate,
   fun _ _ _ u J => ⟨(J.trans u).trans (J.trans u), fun _ => rfl⟩⟩
