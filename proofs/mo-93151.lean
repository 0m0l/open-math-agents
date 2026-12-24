-- Upstream: statements/mo-93151.lean (declaration OMA.S_mo_93151.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_93151
import Mathlib

open OMA.S_mo_93151

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have hc : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hc, fun _ => hc.isCompact, fun _ h => ?_⟩
  choose! U hUo hU using h
  have hmem : ∀ x ∈ {x : X | f x = x}, x ∈ U x := fun x hx => by
    have : x ∈ U x ∩ {x : X | f x = x} := by rw [hU x hx]; rfl
    exact this.1
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun x : {x : X | f x = x} => U x)
    (fun x => hUo x x.2) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hmem x hx⟩)
  refine (t.finite_toSet.image Subtype.val).subset ?_
  intro y hy
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  have : y ∈ U x ∩ {x : X | f x = x} := ⟨hyx, hy⟩
  rw [hU x x.2] at this
  exact ⟨x, hxt, (Set.mem_singleton_iff.1 this).symm⟩
