import OMAStatements.S_mo_506150
import Mathlib

open OMA.S_mo_506150 in
theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  classical
  have hA : IsAntichain (· ⊆ ·) (SetLike.coe (facets v)) := by
    intro s hs t ht hne hst
    unfold facets at hs ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs ht
    exact hne (hs.2 t ht.1 hst)
  have := hA.sperner
  simpa [Fintype.card_fin] using this
