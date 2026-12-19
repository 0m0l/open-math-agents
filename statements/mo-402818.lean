import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_402818

/-- A small category `C` with explicit composition and identity laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism `X ≅ Y` in a small category `C`. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- Proposition asserting `X ≅ Y` in `C`. -/
def AreIso (C : SmallCat) (X Y : C.Obj) : Prop :=
  Nonempty (CatIso C X Y)

/-- A small category is a groupoid if every morphism admits a two-sided inverse. -/
def IsGroupoid (C : SmallCat) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- An object `Z` is a zero object (both initial and terminal) in `C`. -/
def IsZeroObj (C : SmallCat) (Z : C.Obj) : Prop :=
  (∀ X, ∃! _ : C.Hom Z X, True) ∧ (∀ X, ∃! _ : C.Hom X Z, True)

/-- A symmetric monoidal structure on a small category `C` (`(op, unit)`),
    with bifunctorial `op` and canonical associator, left/right unitors, and braiding
    isomorphisms. -/
structure SymMonStructure (C : SmallCat) where
  op : C.Obj → C.Obj → C.Obj
  opHom : ∀ {X₁ Y₁ X₂ Y₂}, C.Hom X₁ Y₁ → C.Hom X₂ Y₂ → C.Hom (op X₁ X₂) (op Y₁ Y₂)
  opHom_id : ∀ X Y, opHom (C.id X) (C.id Y) = C.id (op X Y)
  opHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : C.Hom X₁ Y₁) (g₁ : C.Hom Y₁ Z₁) (f₂ : C.Hom X₂ Y₂) (g₂ : C.Hom Y₂ Z₂),
    opHom (C.comp f₁ g₁) (C.comp f₂ g₂) = C.comp (opHom f₁ f₂) (opHom g₁ g₂)
  unit : C.Obj
  assoc : ∀ X Y Z, CatIso C (op (op X Y) Z) (op X (op Y Z))
  leftUnit : ∀ X, CatIso C (op unit X) X
  rightUnit : ∀ X, CatIso C (op X unit) X
  braid : ∀ X Y, CatIso C (op X Y) (op Y X)

/-- A symmetric monoidal category with an absorbing zero object `zero`. -/
structure SymMonWithZero where
  C : SmallCat
  M : SymMonStructure C
  zero : C.Obj
  isZero : IsZeroObj C zero
  absorbLeft : ∀ X, CatIso C (M.op zero X) zero
  absorbRight : ∀ X, CatIso C (M.op X zero) zero

/-- A symmetric rig (semiring) category: a small category `C` equipped with an additive
    symmetric monoidal structure `addM` (`⊕, 0`) and a multiplicative symmetric monoidal
    structure `mulM` (`⊗, 1`), together with distributivity and absorption isomorphisms. -/
structure RigCategory where
  C : SmallCat
  addM : SymMonStructure C
  mulM : SymMonStructure C
  distLeft : ∀ A B C', CatIso C (mulM.op A (addM.op B C')) (addM.op (mulM.op A B) (mulM.op A C'))
  distRight : ∀ A B C', CatIso C (mulM.op (addM.op A B) C') (addM.op (mulM.op A C') (mulM.op B C'))
  absorbLeft : ∀ A, CatIso C (mulM.op addM.unit A) addM.unit
  absorbRight : ∀ A, CatIso C (mulM.op A addM.unit) addM.unit

/-- A symmetric ring category (Picard rig category): a `RigCategory` whose underlying
    additive structure admits additive inverses modulo isomorphism (`A ⊕ neg A ≅ 0`). -/
structure RingCategory extends RigCategory where
  neg : C.Obj → C.Obj
  add_neg : ∀ A, CatIso C (addM.op A (neg A)) addM.unit

/-- **Variations on Thomason's equivalence between connective spectra and symmetric
    monoidal categories (MO 402818).**

    1. *Variant 1 — Groupoid Collapse vs. Non-Groupoid Zero*:
       - (1a) In ANY symmetric monoidal **groupoid** (`IsGroupoid S.C`) with a zero object
         (`SymMonWithZero`), EVERY object is isomorphic to `S.zero`, so `BC ≃ *` collapses
         and symmetric monoidal groupoids with zero CANNOT model non-trivial `𝔼_∞`-spaces with zero.
       - (1b) By contrast, in general (non-groupoid) symmetric monoidal categories with an
         absorbing zero (`SymMonWithZero`), there exists a non-degenerate witness `S` containing
         an object `X` with `¬ AreIso S.C X S.zero` while `S.M.op S.zero X ≅ S.zero`.
    2. *Variant 2 — Rig Categories Decategorify to Commutative Semirings*:
       For EVERY `RigCategory` `R`, isomorphism (`AreIso R.C`) is an equivalence relation
       congruent with `⊕` and `⊗`, and `π₀(R)` satisfies all commutative semiring (rig) axioms
       modulo `AreIso R.C` (associativity, commutativity, unit, distributivity, and zero absorption).
    3. *Variant 3 — Ring Categories vs. Rig Categories Separation*:
       - (3a) Every `RingCategory` `R` satisfies all commutative **ring** laws modulo `AreIso R.C`
         (including additive inverses `A ⊕ R.neg A ≅ 0`), modeling `1`-truncated connective `𝔼_∞`-ring spectra.
       - (3b) *Positive Ring-Category Witness*: There exists a `RingCategory` `R_Z` (modeling `ℤ`)
         with a non-trivial object `X` (`¬ AreIso R_Z.C X R_Z.addM.unit`).
       - (3c) *Negative Rig-vs-Ring Witness*: There exists a `RigCategory` `R_N` (modeling `ℕ`)
         with a non-trivial object `X` (`¬ AreIso R_N.C X R_N.addM.unit`) that CANNOT be
         extended to any `RingCategory` (no object `Y` satisfies `X ⊕ Y ≅ 0`), witnessing the
         exact gap between connective `𝔼_∞`-ring spaces and connective `𝔼_∞`-ring spectra. -/
theorem main :
    -- (1a) Groupoid with zero collapses: every object is isomorphic to zero
    (∀ (S : SymMonWithZero), IsGroupoid S.C → ∀ X : S.C.Obj, AreIso S.C X S.zero) ∧
    -- (1b) Non-groupoid SymMonWithZero positive witness with non-zero object
    (∃ S : SymMonWithZero, ∃ X : S.C.Obj, ¬ AreIso S.C X S.zero) ∧
    -- (2) Every RigCategory decategorifies to a commutative semiring modulo AreIso
    (∀ (R : RigCategory),
      (∀ X, AreIso R.C X X) ∧
      (∀ {X Y}, AreIso R.C X Y → AreIso R.C Y X) ∧
      (∀ {X Y Z}, AreIso R.C X Y → AreIso R.C Y Z → AreIso R.C X Z) ∧
      (∀ {X₁ Y₁ X₂ Y₂}, AreIso R.C X₁ Y₁ → AreIso R.C X₂ Y₂ →
        AreIso R.C (R.addM.op X₁ X₂) (R.addM.op Y₁ Y₂) ∧
        AreIso R.C (R.mulM.op X₁ X₂) (R.mulM.op Y₁ Y₂)) ∧
      (∀ A B C', AreIso R.C (R.addM.op (R.addM.op A B) C') (R.addM.op A (R.addM.op B C'))) ∧
      (∀ A B, AreIso R.C (R.addM.op A B) (R.addM.op B A)) ∧
      (∀ A, AreIso R.C (R.addM.op R.addM.unit A) A) ∧
      (∀ A B C', AreIso R.C (R.mulM.op (R.mulM.op A B) C') (R.mulM.op A (R.mulM.op B C'))) ∧
      (∀ A B, AreIso R.C (R.mulM.op A B) (R.mulM.op B A)) ∧
      (∀ A, AreIso R.C (R.mulM.op R.mulM.unit A) A) ∧
      (∀ A B C', AreIso R.C (R.mulM.op A (R.addM.op B C'))
        (R.addM.op (R.mulM.op A B) (R.mulM.op A C'))) ∧
      (∀ A, AreIso R.C (R.mulM.op R.addM.unit A) R.addM.unit)) ∧
    -- (3a) Every RingCategory has additive inverses modulo AreIso
    (∀ (R : RingCategory) (A : R.C.Obj), AreIso R.C (R.addM.op A (R.neg A)) R.addM.unit) ∧
    -- (3b) Positive RingCategory witness (ℤ) with non-zero object
    (∃ R : RingCategory, ∃ X : R.C.Obj, ¬ AreIso R.C X R.addM.unit) ∧
    -- (3c) Negative Rig-vs-Ring separation witness (ℕ): non-zero object with no additive inverse
    (∃ R : RigCategory, ∃ X : R.C.Obj,
      ¬ AreIso R.C X R.addM.unit ∧ ∀ Y : R.C.Obj, ¬ AreIso R.C (R.addM.op X Y) R.addM.unit) := by
  sorry

end OMA.S_mo_402818
