import Mathlib

/-!
# Homotopy fibers in the Joyal model structure and the Kan–Quillen model structure

Source: https://mathoverflow.net/questions/443379 (Ken, 24 March 2023)
Credit: @sobrien032

> Does anyone know a proof or a counterexample of the implication (A)$\implies$(B)?

Here (A) asserts that every Joyal homotopy fiber of a functor of infinity-categories is weakly
contractible, and (B) makes the same assertion for Kan–Quillen homotopy fibers. `main` states
(A) implies (B). The post already gives a counterexample to the reverse implication as context.
Reid Barton gives the endpoint counterexample to (A) implies (B) in the question comments,
where Ken confirms it.

* `X` and `Y` range over Mathlib quasicategories in an arbitrary universe. Their functors
  `p` are simplicial maps. Both conditions run over every vertex `y` of `Y`, including the
  vacuous case when `Y` has no vertices.
* `WalkingIso` is the nerve of the category with two objects and exactly one arrow between
  each ordered pair. The map `isoEndpoint i T` inserts its vertex `i` into the first
  factor of the product with `T`. For a quasicategory `Y`, the exponential by
  `WalkingIso` is a Joyal path object. The two endpoints together give a cofibration
  into `WalkingIso`, each endpoint alone gives a trivial cofibration, and the Joyal
  model structure is cartesian. The endpoint evaluation map to `Y × Y` is therefore
  a fibration, and the constant-path section is a categorical equivalence.
  `joyalFiber p y` is the pullback along `(p, const y)` written simplexwise.
* `realizedVertex y` is the image of the point in the geometric realization of
  `Δ[0]` along the realization of the map selecting `y`. The realization–singular
  Quillen equivalence identifies the Kan–Quillen homotopy fiber with the topological
  homotopy fiber at `realizedVertex y`. `quillenFiber p y` is the mapping-path model
  for it, with the subspace topology on pairs of a point of the realized source and
  a path in the realized target. The path space has the compact-open topology, and
  its endpoints at 0 and 1 are the image of the source point and `realizedVertex y`.
  Every point in the realized target lies in the same path component as a vertex.
* `weaklyContractible` means path connected with trivial homotopy groups in all positive
  degrees at every basepoint. For the Joyal fiber this is applied to its geometric
  realization, which models its groupoid completion.
-/

namespace OMA.S_mo_443379

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial
open scoped unitInterval

universe u

abbrev WalkingIso : SSet.{u} := nerve (Codiscrete (ULift.{u} (Fin 2)))

def isoEndpoint (i : Fin 2) (T : SSet.{u}) : T ⟶ WalkingIso ⊗ T :=
  lift (SSet.const (ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i)))) (𝟙 T)

def joyalFiber {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌) : SSet.{u} where
  obj n :=
    {q : (SSet.stdSimplex.obj n.unop ⟶ X) × (WalkingIso ⊗ SSet.stdSimplex.obj n.unop ⟶ Y) //
      isoEndpoint 0 _ ≫ q.2 = q.1 ≫ p ∧ isoEndpoint 1 _ ≫ q.2 = SSet.const y}
  map f := ↾fun q =>
    ⟨⟨SSet.stdSimplex.map f.unop ≫ q.1.1,
        (WalkingIso ◁ SSet.stdSimplex.map f.unop) ≫ q.1.2⟩,
      by
        have he (i : Fin 2) :
            isoEndpoint i _ ≫ (WalkingIso ◁ SSet.stdSimplex.map f.unop) =
              SSet.stdSimplex.map f.unop ≫ isoEndpoint i _ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [isoEndpoint, Category.assoc, whiskerLeft_fst, lift_fst]
            rfl
          · simp [isoEndpoint]
        constructor
        · rw [← Category.assoc, he, Category.assoc, q.2.1, Category.assoc]
        · rw [← Category.assoc, he, Category.assoc, q.2.2, SSet.comp_const]⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    change (SSet.stdSimplex.map (𝟙 n.unop) ≫ q.1.1,
      (WalkingIso ◁ SSet.stdSimplex.map (𝟙 n.unop)) ≫ q.1.2) = q.1
    have h : SSet.stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ :=
      CategoryTheory.Functor.map_id (show SimplexCategory ⥤ SSet.{u} from SSet.stdSimplex) _
    simp only [h, whiskerLeft_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    change (SSet.stdSimplex.map (g.unop ≫ f.unop) ≫ q.1.1,
      (WalkingIso ◁ SSet.stdSimplex.map (g.unop ≫ f.unop)) ≫ q.1.2) =
      (SSet.stdSimplex.map g.unop ≫ SSet.stdSimplex.map f.unop ≫ q.1.1,
       (WalkingIso ◁ SSet.stdSimplex.map g.unop) ≫ (WalkingIso ◁ SSet.stdSimplex.map f.unop) ≫ q.1.2)
    have h : SSet.stdSimplex.{u}.map (g.unop ≫ f.unop) =
        SSet.stdSimplex.map g.unop ≫ SSet.stdSimplex.map f.unop :=
      CategoryTheory.Functor.map_comp (show SimplexCategory ⥤ SSet.{u} from SSet.stdSimplex) _ _
    simp only [h, whiskerLeft_comp, Category.assoc]

noncomputable def realizedVertex {Y : SSet.{u}} (y : Y _⦋0⦌) : |Y| :=
  SSet.toTop.map (SSet.const (X := Δ[0]) y) default

abbrev quillenFiber {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌) : Type u :=
  {q : |X| × C(I, |Y|) // q.2 0 = SSet.toTop.map p q.1 ∧ q.2 1 = realizedVertex y}

def weaklyContractible (T : Type*) [TopologicalSpace T] : Prop :=
  PathConnectedSpace T ∧ ∀ (t : T) (n : ℕ), Subsingleton (HomotopyGroup.Pi (n + 1) T t)

theorem main : ∀ (X Y : SSet.{u}) [SSet.Quasicategory X] [SSet.Quasicategory Y] (p : X ⟶ Y),
    (∀ y : Y _⦋0⦌, weaklyContractible (|joyalFiber p y| : Type u)) →
    ∀ y : Y _⦋0⦌, weaklyContractible (quillenFiber p y) := by
  sorry

end OMA.S_mo_443379
