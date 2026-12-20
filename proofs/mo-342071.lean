import OMAStatements.S_mo_342071
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_342071.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ c hsep A B X m n _ _
    constructor
    · rintro ⟨k, hk⟩ p ⟨a, ha⟩
      exact ⟨a ≫ k, by rw [Category.assoc, hk, ha]⟩
    · intro hyp
      have key : m ≫ c.χ n = c.χ₀ A ≫ c.truth := by
        apply hsep
        intro p
        obtain ⟨b, hb⟩ := hyp (p ≫ m) ⟨p, rfl⟩
        rw [← Category.assoc, ← hb, Category.assoc, (c.isPullback n).w,
          ← Category.assoc, ← Category.assoc]
        congr 1
        exact Subobject.Classifier.isTerminalΩ₀.hom_ext _ _
      exact ⟨(c.isPullback n).lift m (c.χ₀ A) key, (c.isPullback n).lift_fst _ _ _⟩
  · intro X Y f g h
    ext x
    have := congrArg (fun q : (PUnit ⟶ Y) => ConcreteCategory.hom q PUnit.unit)
      (h (TypeCat.ofHom (fun _ => x)))
    simpa using this
  · intro X Y f
    refine ⟨epi_iff_surjective f, ?_⟩
    constructor
    · intro hs q
      obtain ⟨x, hx⟩ := hs (ConcreteCategory.hom q PUnit.unit)
      refine ⟨TypeCat.ofHom (fun _ => x), ?_⟩
      ext u
      simpa using hx
    · intro hs y
      obtain ⟨p, hp⟩ := hs (TypeCat.ofHom (fun _ => y))
      refine ⟨ConcreteCategory.hom p PUnit.unit, ?_⟩
      have := congrArg (fun q : (PUnit ⟶ Y) => ConcreteCategory.hom q PUnit.unit) hp
      simpa using this
