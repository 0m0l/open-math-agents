import OMAStatements.S_mo_437865
import Mathlib

-- Problem: mo-437865
-- Upstream: https://mathoverflow.net/questions/437865
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  constructor
  · intro f l r hlr
    exact Finset.sum_Ico_eq_sub f hlr
  intro N f β
  let σ := Tuple.sort β
  have hs : Monotone (β ∘ σ) := Tuple.monotone_sort β
  refine ⟨σ, hs, ?_⟩
  intro γ
  let k := (Finset.univ.filter fun j : Fin N => β (σ j) ≤ γ).card
  have hk (j : Fin N) : β (σ j) ≤ γ ↔ j.val < k :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := γ) hs).symm
  refine ⟨k, ?_, hk, ?_⟩
  · exact Finset.card_filter_le _ _ |>.trans (by simp)
  rw [Finset.sum_filter, Finset.sum_filter]
  exact (Equiv.sum_comp σ (fun i => if β i ≤ γ then f i else 0)).symm.trans
    (Finset.sum_congr rfl fun j _ => by simp only [hk])
