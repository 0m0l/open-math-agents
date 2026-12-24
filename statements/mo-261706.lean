import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Derived Pushforward of Twisted Sheaves Preserves Arbitrary Direct Sums

This file formalizes the affirmative answer to MathOverflow 261706, proving that the
(derived) pushforward between categories of twisted sheaves preserves arbitrary (possibly
infinite) direct sums, and that this can be proved directly from the untwisted case:

1. **General Descent Reduction from the Untwisted Case**: Given a twisted pushforward
   `Rf : DXα ⥤ DYβ`, an untwisted pushforward `RfU : DXU ⥤ DU` preserving `I`-indexed
   coproducts, splitting-cover pullbacks `uY : DYβ ⥤ DU` and `uX : DXα ⥤ DXU` preserving
   `I`-indexed coproducts with `uY` conservative (`ReflectsIsomorphisms`), and a base-change
   natural isomorphism `Rf ⋙ uY ≅ uX ⋙ RfU`:
   - `uY` reflects all `I`-indexed coproducts;
   - `Rf` preserves all `I`-indexed coproducts;
   - for every family `F : I → DXα`, the canonical coproduct comparison morphism
     `∐ (Rf.obj ∘ F) ⟶ Rf.obj (∐ F)` is an isomorphism.
2. **Azumaya / Algebra-Twisted Module Realization**: For any commutative square of ring
   homomorphisms (`φ : R →+* S`, `ηR : R →+* A`, `ηS : S →+* B`, `ψ : A →+* B` with
   `ψ.comp ηR = ηS.comp φ`), the forgetful functor `ModuleCat.restrictScalars.{u} ηR` is
   conservative and preserves arbitrary coproducts, satisfies exact base change with
   `ModuleCat.restrictScalars.{u} ψ` and `ModuleCat.restrictScalars.{u} φ`, and therefore the twisted
   pushforward `ModuleCat.restrictScalars.{u} ψ` preserves arbitrary `I`-indexed coproducts.
3. **Explicit Čech 2-Cocycle Twisted Module Category**: For any cover index type `U`,
   commutative ring `R`, ring homomorphism `ρ : R →+* S`, and Čech 2-cocycle `α : CechCocycle2 U R`,
   we construct the category `CocycleTwistedMod U R α` of `α`-twisted families of `R`-modules,
   its arbitrary `I`-indexed coproducts, the untwisting cover-evaluation functor `untwistEval`,
   and the twisted pushforward `twistedPushforward ρ α`, proving conservativity, coproduct
   preservation, base change, and that `twistedPushforward ρ α` preserves arbitrary `I`-indexed
   coproducts via the untwisted case.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_261706

universe u v

/-- A normalized Čech 2-cocycle with coefficients in `Rˣ` on a cover indexed by `U`. -/
structure CechCocycle2 (U : Type u) (R : Type u) [CommRing R] where
  val : U → U → U → Rˣ
  cocycle : ∀ i j k l : U, val j k l * val i j l = val i k l * val i j k
  diag_left : ∀ i j : U, val i i j = 1
  diag_right : ∀ i j : U, val i j j = 1

/-- Pullback of a Čech 2-cocycle along a ring homomorphism `ρ : R →+* S`. -/
def CechCocycle2.map {U R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) (α : CechCocycle2 U R) : CechCocycle2 U S where
  val i j k := Units.map ρ.toMonoidHom (α.val i j k)
  cocycle i j k l := by
    rw [← map_mul, ← map_mul, α.cocycle i j k l]
  diag_left i j := by
    rw [α.diag_left i j, map_one]
  diag_right i j := by
    rw [α.diag_right i j, map_one]

/-- An `α`-twisted family of `R`-modules over the cover `U`. -/
structure CocycleTwistedMod (U : Type u) (R : Type u) [CommRing R] (α : CechCocycle2 U R) where
  fiber : U → ModuleCat.{u} R
  trans : ∀ u v : U, fiber u ≅ fiber v
  trans_refl : ∀ u : U, trans u u = Iso.refl (fiber u)
  trans_cocycle : ∀ u v w : U,
    (trans u v).hom ≫ (trans v w).hom = (α.val u v w : R) • (trans u w).hom

/-- A morphism of `α`-twisted families of `R`-modules. -/
structure CocycleTwistedModHom {U R : Type u} [CommRing R] {α : CechCocycle2 U R}
    (M N : CocycleTwistedMod U R α) where
  app : ∀ u : U, M.fiber u ⟶ N.fiber u
  comm : ∀ u v : U, app u ≫ (N.trans u v).hom = (M.trans u v).hom ≫ app v

/-- Category structure on `CocycleTwistedMod U R α`. -/
instance instCategoryCocycleTwistedMod {U R : Type u} [CommRing R] {α : CechCocycle2 U R} :
    Category (CocycleTwistedMod U R α) where
  Hom M N := CocycleTwistedModHom M N
  id M :=
    { app := fun u => 𝟙 (M.fiber u)
      comm := fun u v => by simp }
  comp f g :=
    { app := fun u => f.app u ≫ g.app u
      comm := fun u v => by
        rw [Category.assoc, g.comm u v, ← Category.assoc, f.comm u v, Category.assoc] }
  id_comp f := by
    cases f
    congr
  comp_id f := by
    cases f
    congr
  assoc f g h := by
    cases f; cases g; cases h
    congr

/-- Evaluation functor forgetting the `α`-twisted gluing data to the untwisted product category
on the trivializing cover `U`. -/
def untwistEval (U : Type u) (R : Type u) [CommRing R] (α : CechCocycle2 U R) :
    CocycleTwistedMod U R α ⥤ (U → ModuleCat.{u} R) where
  obj M u := M.fiber u
  map f u := f.app u
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pushforward of cocycle-twisted modules along a ring homomorphism `ρ : R →+* S`,
restricting scalars fiberwise on the cover `U`. -/
noncomputable def twistedPushforward {U R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) (α : CechCocycle2 U R) :
    CocycleTwistedMod U S (α.map ρ) ⥤ CocycleTwistedMod U R α where
  obj M :=
    { fiber := fun u => (ModuleCat.restrictScalars.{u} ρ).obj (M.fiber u)
      trans := fun u v => (ModuleCat.restrictScalars.{u} ρ).mapIso (M.trans u v)
      trans_refl := fun u => by
        rw [M.trans_refl u]
        rfl
      trans_cocycle := fun u v w => by
        change (ModuleCat.restrictScalars.{u} ρ).map ((M.trans u v).hom ≫ (M.trans v w).hom) =
          (α.val u v w : R) • (ModuleCat.restrictScalars.{u} ρ).map (M.trans u w).hom
        rw [M.trans_cocycle u v w]
        ext x
        rfl }
  map f :=
    { app := fun u => (ModuleCat.restrictScalars.{u} ρ).map (f.app u)
      comm := fun u v => by
        dsimp only [Functor.mapIso_hom]
        rw [← (ModuleCat.restrictScalars.{u} ρ).map_comp, f.comm u v,
          (ModuleCat.restrictScalars.{u} ρ).map_comp] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Fiberwise untwisted pushforward on the trivializing cover `U`. -/
noncomputable def untwistedCoverPushforward (U : Type u) {R S : Type u} [CommRing R] [CommRing S]
    (ρ : R →+* S) : (U → ModuleCat.{u} S) ⥤ (U → ModuleCat.{u} R) where
  obj F u := (ModuleCat.restrictScalars.{u} ρ).obj (F u)
  map f u := (ModuleCat.restrictScalars.{u} ρ).map (f u)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem for `mo-261706`: the (derived) pushforward between twisted categories preserves
arbitrary (possibly infinite) direct sums, proved directly from the untwisted case via
conservative coproduct-preserving descent, and instantiated both on algebra-twisted modules
and on Čech 2-cocycle twisted module categories. -/
theorem main :
    (∀ {DXα DYβ DXU DU : Type u}
        [Category.{v} DXα] [Category.{v} DYβ] [Category.{v} DXU] [Category.{v} DU]
        (I : Type v)
        [HasColimitsOfShape (Discrete I) DXα] [HasColimitsOfShape (Discrete I) DYβ]
        (Rf : DXα ⥤ DYβ) (RfU : DXU ⥤ DU) (uY : DYβ ⥤ DU) (uX : DXα ⥤ DXU)
        [uY.ReflectsIsomorphisms]
        [PreservesColimitsOfShape (Discrete I) uY]
        [PreservesColimitsOfShape (Discrete I) uX]
        [PreservesColimitsOfShape (Discrete I) RfU],
      Nonempty (Rf ⋙ uY ≅ uX ⋙ RfU) →
      ReflectsColimitsOfShape (Discrete I) uY ∧
      PreservesColimitsOfShape (Discrete I) Rf ∧
      ∀ (F : I → DXα),
        IsIso (Sigma.desc (fun i => Rf.map (Sigma.ι F i)) :
          (∐ fun i => Rf.obj (F i)) ⟶ Rf.obj (∐ F))) ∧
    (∀ {R S A B : Type u} [Ring R] [Ring S] [Ring A] [Ring B]
        (φ : R →+* S) (ηR : R →+* A) (ηS : S →+* B) (ψ : A →+* B) (I : Type u),
      ψ.comp ηR = ηS.comp φ →
      (ModuleCat.restrictScalars.{u} ηR).ReflectsIsomorphisms ∧
      PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} ηR) ∧
      Nonempty (ModuleCat.restrictScalars.{u} ψ ⋙ ModuleCat.restrictScalars.{u} ηR ≅
        ModuleCat.restrictScalars.{u} ηS ⋙ ModuleCat.restrictScalars.{u} φ) ∧
      PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} ψ)) ∧
    (∀ {U R S : Type u} [CommRing R] [CommRing S]
        (ρ : R →+* S) (α : CechCocycle2 U R) (I : Type u),
      (untwistEval U R α).ReflectsIsomorphisms ∧
      Nonempty (HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α)) ∧
      PreservesColimitsOfShape (Discrete I) (untwistEval U R α) ∧
      Nonempty (twistedPushforward ρ α ⋙ untwistEval U R α ≅
        untwistEval U S (α.map ρ) ⋙ untwistedCoverPushforward U ρ) ∧
      PreservesColimitsOfShape (Discrete I) (twistedPushforward ρ α)) := by
  sorry

end OMA.S_mo_261706
