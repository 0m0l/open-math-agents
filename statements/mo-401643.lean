import Mathlib

/-!
# Rings and semirings do not embed fully faithfully into F₁-algebras
Source: https://mathoverflow.net/questions/401643

The asker asks for a fully faithful functor from rings, or from semirings, into
F₁-algebras. In the monoid model of the question, specifically the category `Mo`
in §3.1 of the cited Connes–Consani paper, these are commutative monoids with
absorbing zero and maps preserving zero and one. Neither embedding exists.

`FOneAlg` bundles precisely those objects and uses `MonoidWithZeroHom` for the
morphisms. Between two such objects there is always a morphism in at least one
direction, whereas rings (and semirings) of characteristics two and three can
have no maps either way. The statement includes both conventions on whether
rings and semirings are required to be commutative. The comments discuss
adjoints of forgetful functors and give no answer to either embedding question.
-/

namespace OMA.S_mo_401643

open CategoryTheory

universe u v

structure FOneAlg where
  carrier : Type v
  monoid : CommMonoidWithZero carrier

instance (A : FOneAlg.{v}) : CommMonoidWithZero A.carrier := A.monoid

instance : Category FOneAlg.{v} where
  Hom A B := A.carrier →*₀ B.carrier
  id A := MonoidWithZeroHom.id A.carrier
  comp f g := g.comp f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

theorem main :
    (¬ ∃ F : RingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : SemiRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : CommRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) ∧
    (¬ ∃ F : CommSemiRingCat.{u} ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful) := by
  sorry

end OMA.S_mo_401643
