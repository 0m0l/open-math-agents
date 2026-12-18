import Mathlib

/-!
# Dense generator whose closure under finite colimits takes several steps to form?

Source: https://mathoverflow.net/questions/364277
Credit: @bufoproover

Let C be a locally finitely presentable category and C₀ a dense full subcategory
of finitely presentable objects. Density means that the canonical diagram of
objects of C₀ mapping to any given object of C has that object as its colimit.
The closure of C₀ under finite colimits consists exactly of the finitely
presentable objects of C.

Start at stage zero with C₀. At stage n + 1 take all objects isomorphic to
colimits in C of finite diagrams whose objects belong to stage n. The closure
is the union over all natural-number stages, including stage zero. Is there
such a pair C, C₀ for which this union differs from stage one?

If each successor step instead takes retracts of those colimits, does the
process still need more than one step? The answer in this variant is no:
the first retract stage already equals the closure.

The source also asks for examples at higher degrees of presentability. Here
κ ranges over regular cardinals strictly greater than ℵ₀ for the higher-degree
existence question. The ambient category is locally κ-presentable, the dense
subcategory consists of κ-presentable objects, and a κ-small diagram is indexed
by a category with strictly fewer than κ morphisms in total, counting
identities. The empty diagram is allowed. The finite case is κ = ℵ₀. At higher
degrees the comparison is with the least κ-small-colimit-closed object
property containing C₀, not necessarily the union of the natural-number
stages. The retract assertion is stated for every regular κ, including ℵ₀.

Diagram shapes are taken in the small universe of κ. For the existence claims,
C has hom types in that universe and its object type in the next universe.
-/

namespace OMA.S_mo_364277

open CategoryTheory

def SmallShape.{w} (κ : Cardinal.{w}) :=
  {J : (Σ T : Type w, SmallCategory T) //
    letI := J.2
    HasCardinalLT (Arrow J.1) κ}

def colimitStep.{w, v, u} {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∃ J : SmallShape κ,
    letI := J.val.2
    P.colimitsOfShape J.val.1 X

def smallColimitClosure.{w, v, u} {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) (P : ObjectProperty C) : ObjectProperty C :=
  letI : ∀ J : SmallShape κ, SmallCategory J.val.1 := fun J => J.val.2
  P.colimitsClosure (fun J : SmallShape κ => J.val.1)

def retractColimitStep.{w, v, u} {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∃ Y : C, colimitStep κ P Y ∧ Nonempty (Retract X Y)

def DensePresentables.{w, v, u} {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (P : ObjectProperty C) : Prop :=
  IsCardinalLocallyPresentable C κ ∧ P.ι.IsDense ∧
    (∀ X : C, P X → IsCardinalPresentable X κ)

abbrev Statement.{w, u} : Prop :=
  (∃ (C : Type (w + 1)) (hC : Category.{w} C),
    letI := hC
    let κ : Cardinal.{w} := Cardinal.aleph0
    letI : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    ∃ P : ObjectProperty C,
      DensePresentables κ P ∧
        (⨆ n : ℕ, Nat.iterate (colimitStep κ) n P) ≠ colimitStep κ P) ∧
  (∀ (κ : Cardinal.{w}) (hκ : κ.IsRegular),
    letI : Fact κ.IsRegular := ⟨hκ⟩
    ∀ (C : Type u) [Category.{w} C] (P : ObjectProperty C),
      DensePresentables κ P →
        smallColimitClosure κ P = retractColimitStep κ P) ∧
  (∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular),
    letI : Fact κ.IsRegular := ⟨hκ⟩
    Cardinal.aleph0 < κ ∧
      ∃ (C : Type (w + 1)) (hC : Category.{w} C),
        letI := hC
        ∃ P : ObjectProperty C,
          DensePresentables κ P ∧ smallColimitClosure κ P ≠ colimitStep κ P)

theorem main : Statement := by
  sorry

end OMA.S_mo_364277
