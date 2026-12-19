import OMAStatements.S_mo_447887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447887.main := by
  intro G _ h c hc
  obtain ⟨n, f, hf, _⟩ := (h (⨆ i, c i)).out
  have : Group.FG (FreeGroup (Fin n)) := Group.fg_iff.2 ⟨_, FreeGroup.closure_range_of _, Set.finite_range _⟩
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective hf))
  choose! k hk using fun x (hx : x ∈ s) => (Subgroup.mem_iSup_of_directed hc.directed_le).1 (hs ▸ Subgroup.subset_closure hx)
  obtain ⟨N, hN⟩ := (hfin.image k).bddAbove
  refine ⟨N, fun n hn => le_antisymm (fun x hx => ?_) (hc hn)⟩
  exact (hs ▸ (Subgroup.closure_le _).2 fun x hx => hc (hN ⟨x, hx, rfl⟩) (hk x hx) : ⨆ i, c i ≤ c N) (Subgroup.mem_iSup_of_mem n hx)
