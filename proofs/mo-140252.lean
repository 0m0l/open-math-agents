import OMAStatements.S_mo_140252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140252.main := by
  intro 𝕜 _ n A hA
  exact ⟨hA.eigenvalues, hA.charpoly_eq⟩
