import OMAStatements.S_mo_161157
import Mathlib
open OMA.S_mo_161157

theorem OMA.solution : type_of% @OMA.S_mo_161157.main := by
  classical
  have forward {P : Type} {L : Set (Set P)} {S : Set P}
      (hit : ∀ B ∈ L, (B ∩ S).Nonempty)
      (tan : ∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x}) : MinimalBlocking L S := by
    refine ⟨hit, ?_⟩
    intro T hTS hT
    apply Set.Subset.antisymm hTS
    intro x hx
    obtain ⟨B, hB, heq⟩ := tan x hx
    obtain ⟨y, hyB, hyT⟩ := hT B hB
    have hy : y ∈ B ∩ S := ⟨hyB, hTS hyT⟩
    rw [heq, Set.mem_singleton_iff] at hy
    exact hy ▸ hyT
  have backward {P : Type} {L : Set (Set P)} {S : Set P}
      (minimal : MinimalBlocking L S) : ∀ x ∈ S, ∃ B ∈ L, B ∩ S = {x} := by
    intro x hx
    by_contra! h
    have heq : S \ {x} = S := minimal.2 _ Set.sdiff_subset (by
      intro B hB
      by_contra hempty
      apply h B hB
      apply Set.Subset.antisymm
      · intro y hy
        by_contra hyn
        exact hempty ⟨y, hy.1, hy.2, hyn⟩
      · obtain ⟨y, hyB, hyS⟩ := minimal.1 B hB
        have hyx : y = x := by
          by_contra hne
          exact hempty ⟨y, hyB, hyS, by simpa using hne⟩
        subst y
        rintro z rfl
        exact ⟨hyB, hyS⟩)
    exact (heq.symm ▸ hx).2 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro P L S
    constructor
    · intro ht
      refine ⟨{B | B ∈ L ∧ (B ∩ S).Nonempty}, fun B hB => hB.1, forward (fun B hB => hB.2) ?_⟩
      intro x hx
      obtain ⟨B, hB, heq⟩ := ht x hx
      exact ⟨B, ⟨hB, by rw [heq]; exact ⟨x, rfl⟩⟩, heq⟩
    · rintro ⟨M, hML, hmin⟩ x hx
      obtain ⟨B, hB, heq⟩ := backward hmin x hx
      exact ⟨B, hML hB, heq⟩
  · intro P L S hit
    exact ⟨forward hit, backward⟩
  · intro P L A _ hsub hother x hx
    obtain ⟨B, hB, hne, hxB⟩ := hother x hx
    refine ⟨B, hB, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      exact Set.mem_singleton_iff.mpr (hsub B hB hne hy ⟨hxB, hx⟩)
    · rintro y rfl
      exact ⟨hxB, hx⟩
