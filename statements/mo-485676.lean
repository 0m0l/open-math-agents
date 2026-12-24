import Mathlib

/-!
# Étale-multiplicative motivic measures in positive characteristic

Source: https://mathoverflow.net/questions/485676

The question explicitly asks whether nonzero étale-multiplicative motivic
measures can exist over finite fields. This statement settles that part for
every field of positive characteristic, with arbitrary ring-valued measures
and without a normalization at the base point.

A variety here is a reduced, separated scheme of finite type over the field.
The étale product law below uses the case of a single surjective étale
trivializing base change, which suffices for the result.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_485676

noncomputable section

universe u v

abbrev Affine (R : Type u) [CommRing R] : Scheme.{u} := Spec (CommRingCat.of R)

abbrev affineMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Affine S ⟶ Affine R := Spec.map (CommRingCat.ofHom f)

abbrev affineStructure (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Affine R ⟶ Affine k := affineMap (algebraMap k R)

/-- Reduced, separated schemes of finite type over the field. -/
def Variety {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Affine k) : Prop :=
  AlgebraicGeometry.IsReduced X ∧ IsSeparated x ∧ LocallyOfFiniteType x ∧ QuasiCompact x

/-- An étale-local product with fiber `z`, over the same ground scheme. -/
def EtaleLocalProduct {B X Y F : Scheme.{u}} (y : Y ⟶ B) (f : X ⟶ Y)
    (z : F ⟶ B) : Prop :=
  ∃ (U : Scheme.{u}) (g : U ⟶ Y), Etale g ∧ Surjective g ∧
    ∃ e : pullback (g ≫ y) z ≅ pullback g f,
      e.hom ≫ pullback.fst g f = pullback.fst (g ≫ y) z

variable {k : Type u} [Field k] {A : Type v} [Ring A]

abbrev Assignment (k : Type u) [Field k] (A : Type v) :=
  ∀ ⦃X : Scheme.{u}⦄, (X ⟶ Affine k) → A

/-- The laws of a motivic measure with the étale-local product law. The law is used
here on bundles trivialized by one surjective étale morphism. -/
structure MeasureLaws (μ : Assignment k A) : Prop where
  iso : ∀ {X Y : Scheme.{u}} (x : X ⟶ Affine k) (y : Y ⟶ Affine k) (e : X ≅ Y),
    e.hom ≫ y = x → μ x = μ y
  cut : ∀ {X Z U : Scheme.{u}} (x : X ⟶ Affine k) (i : Z ⟶ X) (j : U ⟶ X),
    Variety x → Variety (i ≫ x) → Variety (j ≫ x) →
    IsClosedImmersion i → IsOpenImmersion j → Set.range i = (Set.range j)ᶜ →
    μ x = μ (i ≫ x) + μ (j ≫ x)
  mul : ∀ {X Y : Scheme.{u}} (x : X ⟶ Affine k) (y : Y ⟶ Affine k),
    Variety x → Variety y → Variety (pullback.fst x y ≫ x) →
    μ (pullback.fst x y ≫ x) = μ x * μ y
  etaleMul : ∀ {X Y F : Scheme.{u}} (y : Y ⟶ Affine k) (f : X ⟶ Y) (z : F ⟶ Affine k),
    Variety y → Variety (f ≫ y) → Variety z → EtaleLocalProduct y f z →
    μ (f ≫ y) = μ z * μ y

theorem main :
    ∀ (k : Type u) [Field k] (A : Type v) [Ring A] (p : ℕ), p.Prime →
      ∀ [CharP k p] (μ : Assignment k A), MeasureLaws μ →
        ∀ ⦃Y : Scheme.{u}⦄ (y : Y ⟶ Affine k), Variety y → μ y = 0 := by
  sorry

end

end OMA.S_mo_485676
