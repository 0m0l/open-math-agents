import OMAStatements.S_mo_342071

open OMA.S_mo_342071
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_342071.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C inst c hgen A B X m n hm hn
    constructor
    · rintro ⟨k, hk⟩ p ⟨a, ha⟩
      exact ⟨a ≫ k, by rw [Category.assoc, hk, ha]⟩
    · intro hpoints
      have h : m ≫ c.χ n = c.χ₀ A ≫ c.truth := by
        apply hgen
        intro a
        obtain ⟨b, hb⟩ := hpoints (a ≫ m) ⟨a, rfl⟩
        calc
          a ≫ m ≫ c.χ n = (b ≫ n) ≫ c.χ n := by rw [← Category.assoc, ← hb]
          _ = (b ≫ c.χ₀ B) ≫ c.truth := by
            rw [Category.assoc, (c.isPullback n).w, ← Category.assoc]
          _ = (a ≫ c.χ₀ A) ≫ c.truth := by
            rw [c.isTerminalΩ₀.hom_ext (b ≫ c.χ₀ B) (a ≫ c.χ₀ A)]
          _ = a ≫ c.χ₀ A ≫ c.truth := Category.assoc _ _ _
      exact ⟨(c.isPullback n).lift m (c.χ₀ A) h, (c.isPullback n).lift_fst _ _ _⟩
  · intro X Y f g h
    ext x
    let p : PUnit ⟶ X := TypeCat.ofHom (fun _ => x)
    exact congrArg (fun q : PUnit ⟶ Y => ConcreteCategory.hom q PUnit.unit) (h p)
  · intro X Y f
    refine ⟨epi_iff_surjective f, ?_⟩
    constructor
    · intro hs q
      obtain ⟨x, hx⟩ := hs (ConcreteCategory.hom q PUnit.unit)
      refine ⟨TypeCat.ofHom (fun _ => x), ?_⟩
      ext y
      cases y
      exact hx
    · intro hs y
      obtain ⟨p, hp⟩ := hs (TypeCat.ofHom (fun _ => y))
      exact ⟨ConcreteCategory.hom p PUnit.unit,
        congrArg (fun q : PUnit ⟶ Y => ConcreteCategory.hom q PUnit.unit) hp⟩
