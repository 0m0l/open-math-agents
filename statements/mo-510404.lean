import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Weighted colimits along a Kan extension

Source: https://mathoverflow.net/questions/510404
Credit: @PianothShaveck (astra63-statement-A, gpt-6.3-astra)

Stronger answer: L itself is an equivalence. We only need the Kan assumption
on Fg. Hence *every* K is a pointwise left Kan extension of KL along L.

Model and universal properties. Work in quasicategories, in a common universe
after enlargement. All transformations below are in h Fun(B,T), the homotopy
category of the simplicial exponential, never Fun(hB,hT). Thus the hom sets
are pi-zero of the spaces of homotopy coherent transformations. Equivalences
of objects are detected in the homotopy category.

Put D = Fg. Write the weight covariantly as W : I → P with P the opposite
of spaces. In T = Cat∞ take power(t)(s) = Fun(s,t), the cotensor by a space.
By currying, Nat(Wg, Map(D(-),t)) is Nat(D, power(t) Wg). Indeed, on the
twisted arrow end the same terms are Map(W(g b'), Map(D b,t)) for b → b'.
This identification commutes with restriction. We use the weighted universal
properties in this cotensor form, on components. The last equation says precisely
that L is induced by restricting the universal cocone. We prove the implication
for arbitrary target quasicategories and even arbitrary test diagrams power(t)
whenever these comparisons are given. Neither the Kan hypothesis on g nor
that on W is required. The Kan hypothesis on D is also used only on components.

For clarity we include the consequence for K. In Cat∞ choose representatives
of the morphisms of its homotopy category by functors of quasicategories.
Precomposition on h Fun(-,Z) respects identity and composition up to natural
isomorphism, since equivalent representative functors induce naturally isomorphic
restrictions. Realization records just this functoriality. The conclusion for
all Z says that restriction is an equivalence, in particular gives the Kan
bijection for K against every test diagram, even after any postcomposition.
-/

open CategoryTheory SSet MonoidalCategory
noncomputable section
namespace OMA.S_mo_510404

universe u v

abbrev Diagrams (B T : SSet.{u}) := hoFunctor.obj ((ihom B).obj T)

def diagram {B T : SSet.{u}} (d : B ⟶ T) : Diagrams B T :=
  (hoFunctor.obj.equiv _).symm
    (SSet.unitHomEquiv _ (MonoidalClosed.curry ((ρ_ B).hom ≫ d)))

def restrict {A B : SSet.{u}} (h : A ⟶ B) (T : SSet.{u}) :
    Diagrams B T ⥤ Diagrams A T :=
  (hoFunctor.map ((MonoidalClosed.pre h).app T)).toFunctor

structure Realization (T : SSet.{u}) where
  obj : hoFunctor.obj T → SSet.{v}
  quasi : ∀ X, Quasicategory (obj X)
  rep : ∀ {X Y : hoFunctor.obj T}, (X ⟶ Y) → (obj X ⟶ obj Y)
  unit : ∀ X (Z : SSet.{v}) [Quasicategory Z],
    restrict (rep (𝟙 X)) Z ≅ 𝟭 (Diagrams (obj X) Z)
  comp : ∀ {X Y U : hoFunctor.obj T} (a : X ⟶ Y) (b : Y ⟶ U)
    (Z : SSet.{v}) [Quasicategory Z],
    restrict (rep (a ≫ b)) Z ≅ restrict (rep b) Z ⋙ restrict (rep a) Z

theorem main : ∀ (A B I P T : SSet.{u}) [Quasicategory A] [Quasicategory B]
    [Quasicategory I] [Quasicategory P] [Quasicategory T]
    (h : A ⟶ B) (g : B ⟶ I) (F : I ⟶ T) (W : I ⟶ P)
    (power : hoFunctor.obj T → (P ⟶ T))
    (X Y : hoFunctor.obj T) (L : X ⟶ Y),
    let D := diagram (g ≫ F)
    let R := restrict h T
    let C := fun t => diagram (g ≫ W ≫ power t)
    (∀ G : Diagrams B T, Function.Bijective (fun e : D ⟶ G => R.map e)) →
    ∀ (onB : ∀ t, (Y ⟶ t) ≃ (D ⟶ C t))
      (onA : ∀ t, (X ⟶ t) ≃ (R.obj D ⟶ R.obj (C t))),
    ∀ (change : ∀ {s t : hoFunctor.obj T}, (s ⟶ t) → (C s ⟶ C t)),
    (∀ s t (e : s ⟶ t) (v : Y ⟶ s), onB t (v ≫ e) = onB s v ≫ change e) →
    (∀ s t (e : s ⟶ t) (v : X ⟶ s), onA t (v ≫ e) = onA s v ≫ R.map (change e)) →
    onA Y L = R.map (onB Y (𝟙 Y)) →
    IsIso L ∧ ∀ (M : Realization.{u,v} T) (Z : SSet.{v}) [Quasicategory Z],
      let S := restrict (M.rep L) Z
      S.IsEquivalence ∧ ∀ K H : Diagrams (M.obj Y) Z,
        Function.Bijective (fun η : K ⟶ H => S.map η) := by
  sorry

end OMA.S_mo_510404
