import OMAStatements.S_mo_347253
import Mathlib

open OMA.S_mo_347253

theorem OMA.solution : type_of% @OMA.S_mo_347253.main := by
  intro T O C R _ _ _ π S _ edge d hπ reach inc
  have outside (i : O) (hi : i ∉ S) (r : R) : ∃ c, d c = cell S i r := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext j
    simp [cell, show j.val ≠ i from fun e => hi (e ▸ j.property)]
  have single (x : T) : ∀ r : R, ∃ c, d c = cell S (π x) r := by
    obtain ⟨y, hy, path⟩ := reach x
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact outside _ hy
    | @head a b hab _ ih =>
      intro r
      by_cases ha : π a ∈ S
      · by_cases he : π a = π b
        · rw [he]
          exact ih r
        obtain ⟨c, s, hc⟩ := inc a b hab he ha r
        obtain ⟨u, hu⟩ := ih s
        exact ⟨c - u, by rw [map_sub, hc, hu, add_sub_cancel_right]⟩
      · exact outside _ ha r
  intro f
  have lift (i : S) : ∃ c, d c = cell S i.val (f i) := by
    obtain ⟨x, hx⟩ := hπ i.val
    rw [← hx]
    exact single x (f i)
  choose c hc using lift
  refine ⟨∑ i, c i, ?_⟩
  rw [map_sum]
  funext j
  simp [Finset.sum_apply, hc, cell, Subtype.val_inj]
