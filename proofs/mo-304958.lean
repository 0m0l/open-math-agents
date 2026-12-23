import OMAStatements.S_mo_304958
import Mathlib.CategoryTheory.Monad.Adjunction

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro C _ T
  exact ⟨T.Algebra, inferInstance, T.free, T.forget, T.adj, ⟨Adjunction.adjToMonadIso T⟩⟩
