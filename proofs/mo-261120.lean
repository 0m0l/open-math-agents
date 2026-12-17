import OMAStatements.S_mo_261120
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_261120.main := by
  intro C inst J X A
  have h : (∀ B : Over X, Subsingleton (B ⟶ A)) ↔ Mono A.hom := by
    constructor
    · intro h
      constructor
      intro Z f g he
      let B := Over.mk (f ≫ A.hom)
      let p : B ⟶ A := Over.homMk f rfl
      let q : B ⟶ A := Over.homMk g he.symm
      exact congrArg (fun k : B ⟶ A => k.left) ((h B).elim p q)
    · intro hm B
      constructor
      intro f g
      apply Over.OverMorphism.ext
      apply (cancel_mono A.hom).1
      simp
  rw [h, Sheaf.Hom.mono_iff_presheaf_mono, NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]
