import OMAStatements.S_mo_379473
import Mathlib

open CategoryTheory OMA.S_mo_379473 in
theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨fun x y f => ⟨⟨⟨x, Iso.refl x, f⟩, by ext; simp⟩, fun p q => ?_⟩, fun F x y p => ?_⟩
  · constructor
    · intro h
      have h' : p.left.inv ≫ p.right.hom = q.left.inv ≫ q.right.hom := congrArg Iso.hom h
      refine ⟨p.left ≪≫ q.left.symm, ⟨?_, ?_⟩, ?_⟩
      · ext; simp
      · ext; simp [← h']
      · rintro a ⟨ha1, -⟩
        ext
        have := congrArg Iso.hom ha1
        simp at this
        simp [← this]
    · rintro ⟨a, ⟨h1, h2⟩, -⟩
      rw [← h1, ← h2]; ext; simp
  · ext; simp [restrictFiber]
