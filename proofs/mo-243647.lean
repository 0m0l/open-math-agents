import OMAStatements.S_mo_243647
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647 in
theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  refine ⟨?_, ?_⟩
  · intro C _ R B l r _
    constructor
    · intro h
      exact h (pullback r l) (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hz1, hz2⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hz1, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hz2, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨s, hs⟩ := h (a, b)
      rcases s with x | x
      · left; simp at hs; exact ⟨x, hs.1, hs.2⟩
      · right; simp at hs; exact ⟨x, hs.2, hs.1⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · exact ⟨Sum.inl x, by simp [h1, h2]⟩
      · exact ⟨Sum.inr x, by simp [h1, h2]⟩
