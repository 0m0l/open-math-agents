import OMAStatements.S_mo_161157
import Mathlib
open OMA.S_mo_161157

theorem OMA.solution : type_of% @OMA.S_mo_161157.main := by
  have F {P : Type} {L : Set (Set P)} {S : Set P} (hit : ∀ B ∈ L, (B ∩ S).Nonempty) (tan : ∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x}) : MinimalBlocking L S :=
    ⟨hit, fun T hTS hT => hTS.antisymm fun x hx => by
      obtain ⟨B, hB, e⟩ := tan x hx
      obtain ⟨y, hyB, hyT⟩ := hT B hB
      obtain rfl : y ∈ ({x} : Set P) := e ▸ ⟨hyB, hTS hyT⟩
      exact hyT⟩
  have K {P : Type} {L : Set (Set P)} {S : Set P} (m : MinimalBlocking L S) x (hx : x ∈ S) : ∃ B ∈ L, B ∩ S = {x} := by
    by_contra! h
    refine ((m.2 (S \ {x}) Set.sdiff_subset fun B hB => ?_).ge hx).2 rfl
    by_contra hB'
    exact h B hB ((m.1 B hB).subset_singleton_iff.1 fun z hz => by_contra fun hzx => hB' ⟨z, hz.1, hz.2, hzx⟩)
  refine ⟨fun L S => ⟨fun h => ⟨{B ∈ L | (B ∩ S).Nonempty}, fun _ h => h.1, F (fun _ h => h.2) fun x hx => ?_⟩, fun ⟨M, hM, m⟩ x hx => ?_⟩, fun L S hit => ⟨F hit, K⟩, fun L A _ hsub hother x hx => ?_⟩
  · obtain ⟨B, hB, e⟩ := h x hx
    exact ⟨B, ⟨hB, e ▸ ⟨x, rfl⟩⟩, e⟩
  · obtain ⟨B, hB, e⟩ := K m x hx
    exact ⟨B, hM hB, e⟩
  · obtain ⟨B, hB, hne, hxB⟩ := hother x hx
    exact ⟨B, hB, (hsub B hB hne).eq_singleton_of_mem ⟨hxB, hx⟩⟩
