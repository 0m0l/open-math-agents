import OMAStatements.S_mo_402815
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

theorem OMA.solution : type_of% @OMA.S_mo_402815.main := by
  refine ⟨⟨monTypeEquivalenceMon⟩, fun R _ => ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩
