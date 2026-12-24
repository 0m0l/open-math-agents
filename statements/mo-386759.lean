import Mathlib

/-!
# Homotopy categories preserve finite coproducts, yet pointed objects in Ho(1-Types) lack binary coproducts

Source: https://mathoverflow.net/questions/386759 (comments [3] and [2] on the question, scores 3 and 2).

Formalizes the exact structural argument in Simon Henry's comment [3] and Tyler Lawson's
remark [2] on `mo-386759`:
> "In general the functor `C → Ho(C)` preserves finite coproducts (because `π_0` preserve finite
> products). It follows that the homotopy category of a presentable `∞`-category has coproducts.
> Now, the category `Alg_{E_0}(Ho(Spaces))` does not have coproduct, so it [cannot] be the
> homotopy category of a presentable `∞`-category."
> "For instance, if `X = Y = S^1`, then you might want the coproduct to be `S^1 ∨ S^1`. But even
> for mapping into 1-truncated `Z`, I think you get the wrong universal property."

We prove:
1. `π₀` (`ConnectedComponents`) preserves finite products: `ConnectedComponents (X × Y) ≃
   ConnectedComponents X × ConnectedComponents Y` and `Nonempty (Unique (ConnectedComponents PUnit))`.
2. For `TopCat.{0}` modulo continuous homotopy (`ContinuousMap.Homotopic`), the homotopy
   category projection `TopCat.{0} ⥤ Quotient htpyRel` preserves the initial object (`PEmpty`)
   and all binary coproducts (`X ⊕ Y`).
3. For the homotopy category of `1`-types (`Quotient natIsoRel` on `Grpd.{0, 0}`, where two
   functors are identified when naturally isomorphic), the projection `p : Grpd.{0, 0} ⥤
   Quotient natIsoRel` preserves the initial object and all binary coproducts.
4. Yet in the category of `E₀`-algebras / pointed objects `Under (p.obj pt)` in
   `Quotient natIsoRel` (where `pt = Grpd.of (SingleObj PUnit)`), the circle `S¹ = (Bℤ, *)`
   (with `S1 = Grpd.of (SingleObj (Multiplicative ℤ))`) admits **no** binary coproduct with itself.

Notes on conventions:
- Part 4 proves non-existence of the binary coproduct `S¹ ⊔ S¹` in `Alg_{E₀}(Ho(1-Types)) =
  Under (p.obj pt)` inside `HoGrpd` (explicitly matching Tyler Lawson's comment [2] that the
  universal property already fails for 1-truncated targets `Z = BG`, and ruling out coproducts
  in `Alg_{E₀}(Ho(1-Types))` without needing full `∞`-categories or `K(G, 1)` CW models in
  `TopCat`).
- Note that `Quotient` here is `CategoryTheory.Quotient`. For `Under (p.obj pt)`, morphisms
  are unbased homotopy classes of basepoint-preserving maps (i.e., `Hom(π₁, G) / Inn(G)` on
  connected groupoids), distinct from the based homotopy category `Ho(Spaces_*)`.
- Does not formalize presentable `∞`-categories or general `E_n`-operads.

Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_386759

def htpyRel : HomRel TopCat.{0} := fun _ _ f g => ContinuousMap.Homotopic f.hom g.hom

def natIsoRel : HomRel Grpd.{0, 0} := fun (X Y : Grpd.{0, 0}) (F G : X ⥤ Y) => Nonempty (F ≅ G)

def sumGroupoid (X Y : Type) [Groupoid.{0} X] [Groupoid.{0} Y] : Groupoid.{0} (X ⊕ Y) :=
  { (inferInstance : Category.{0} (X ⊕ Y)) with
    inv := fun {a b} f => match a, b with
      | Sum.inl x, Sum.inl y => ULift.up (@Groupoid.inv X _ x y f.down)
      | Sum.inl _, Sum.inr _ => f.elim
      | Sum.inr _, Sum.inl _ => f.elim
      | Sum.inr x, Sum.inr y => ULift.up (@Groupoid.inv Y _ x y f.down)
    inv_comp := fun {a b} f => match a, b with
      | Sum.inl x, Sum.inl y => congrArg ULift.up (@Groupoid.inv_comp X _ x y f.down)
      | Sum.inl _, Sum.inr _ => f.elim
      | Sum.inr _, Sum.inl _ => f.elim
      | Sum.inr x, Sum.inr y => congrArg ULift.up (@Groupoid.inv_comp Y _ x y f.down)
    comp_inv := fun {a b} f => match a, b with
      | Sum.inl x, Sum.inl y => congrArg ULift.up (@Groupoid.comp_inv X _ x y f.down)
      | Sum.inl _, Sum.inr _ => f.elim
      | Sum.inr _, Sum.inl _ => f.elim
      | Sum.inr x, Sum.inr y => congrArg ULift.up (@Groupoid.comp_inv Y _ x y f.down) }

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
      Nonempty (_root_.ConnectedComponents (X × Y) ≃
        _root_.ConnectedComponents X × _root_.ConnectedComponents Y)) ∧
    Nonempty (Unique (_root_.ConnectedComponents PUnit.{1})) ∧
    (∀ [Congruence htpyRel],
      let q : TopCat.{0} ⥤ Quotient htpyRel := Quotient.functor htpyRel
      (∀ Z : Quotient htpyRel, Nonempty (Unique (q.obj (TopCat.of PEmpty) ⟶ Z))) ∧
      (∀ (X Y : TopCat.{0}) (Z : Quotient htpyRel) (f₁ : q.obj X ⟶ Z) (f₂ : q.obj Y ⟶ Z),
        let ι₁ : X ⟶ TopCat.of (X ⊕ Y) := TopCat.ofHom ⟨Sum.inl, continuous_inl⟩
        let ι₂ : Y ⟶ TopCat.of (X ⊕ Y) := TopCat.ofHom ⟨Sum.inr, continuous_inr⟩
        ∃! u : q.obj (TopCat.of (X ⊕ Y)) ⟶ Z, q.map ι₁ ≫ u = f₁ ∧ q.map ι₂ ≫ u = f₂)) ∧
    (∀ [Congruence natIsoRel],
      let p : Grpd.{0, 0} ⥤ Quotient natIsoRel := Quotient.functor natIsoRel
      let pt : Grpd.{0, 0} := Grpd.of (SingleObj PUnit.{1})
      let S1 : Grpd.{0, 0} := Grpd.of (SingleObj (Multiplicative ℤ))
      let baseS1 : pt ⟶ S1 :=
        (MonoidHom.mk' (fun _ => (1 : Multiplicative ℤ)) (fun _ _ => rfl)).toFunctor
      let s1Pt : Under (p.obj pt) := Under.mk (p.map baseS1)
      (∀ Z : Quotient natIsoRel,
        Nonempty (Unique (p.obj (Grpd.of (Discrete PEmpty.{1})) ⟶ Z))) ∧
      (∀ (X Y : Grpd.{0, 0}) (Z : Quotient natIsoRel) (f₁ : p.obj X ⟶ Z) (f₂ : p.obj Y ⟶ Z),
        letI : Groupoid.{0} (X ⊕ Y) := sumGroupoid X Y
        let ι₁ : X ⟶ Grpd.of (X ⊕ Y) := (Sum.inl_ X Y : X ⥤ X ⊕ Y)
        let ι₂ : Y ⟶ Grpd.of (X ⊕ Y) := (Sum.inr_ X Y : Y ⥤ X ⊕ Y)
        ∃! u : p.obj (Grpd.of (X ⊕ Y)) ⟶ Z, p.map ι₁ ≫ u = f₁ ∧ p.map ι₂ ≫ u = f₂) ∧
      (¬ ∃ (W : Under (p.obj pt)) (i₁ : s1Pt ⟶ W) (i₂ : s1Pt ⟶ W),
        ∀ (Z : Under (p.obj pt)) (f₁ : s1Pt ⟶ Z) (f₂ : s1Pt ⟶ Z),
          ∃! u : W ⟶ Z, i₁ ≫ u = f₁ ∧ i₂ ≫ u = f₂)) := by
  sorry

end OMA.S_mo_386759
