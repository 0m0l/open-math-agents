import Mathlib

/-!
Source: https://mathoverflow.net/questions/287708

Let the base and fibre be closed smooth manifolds. A smooth action of the
fundamental group of the base on the fibre defines a flat bundle by taking the
diagonal orbit quotient of the universal cover times the fibre. The question
asks whether both of the following assertions hold.

1. If the fibre has a Riemannian metric and the action is by isometries, the
   bundle is fibre homotopy equivalent over the base to a flat bundle on the
   same fibre whose smooth monodromy has finite image.
2. If two smooth actions induce identical maps on all homotopy, homology,
   and cohomology groups of the fibre, their bundles are fibre homotopy
   equivalent over the base.

We present a pointed connected base by a simply connected covering with its
free transitive action on the point fibres. The group in that presentation is
the deck group, identified with the fundamental group (with the left-action
convention). Maps and homotopies over the base are written in universal-cover
coordinates, with diagonal equivariance. For homotopy groups the basepoint
comparison uses a single path at each basepoint for all degrees. Homology and
cohomology are ordinary singular theories with constant abelian coefficients.
-/

namespace OMA.S_mo_287708

open CategoryTheory AlgebraicTopology
open scoped Bundle ContDiff Manifold Topology Topology.Homotopy unitInterval

variable {G U F : Type} [Group G] [TopologicalSpace U] [MulAction G U]
  [TopologicalSpace F]

/-- A family of fibre maps on the universal cover compatible with the deck action. -/
def EquivariantMap (φ ψ : G →* Equiv.Perm F) (f : C(U × F, F)) : Prop :=
  ∀ g u x, f (g • u, φ g x) = ψ g (f (u, x))

/-- Fibre homotopy equivalence in coordinates on the universal cover. -/
def Equivalent (φ ψ : G →* Equiv.Perm F) : Prop :=
  ∃ f g : C(U × F, F),
    EquivariantMap φ ψ f ∧ EquivariantMap ψ φ g ∧
    ∃ H K : C(I × (U × F), F),
      (∀ t, EquivariantMap φ φ ⟨fun z => H (t, z), H.continuous.comp
        (continuous_const.prodMk continuous_id)⟩) ∧
      (∀ t, EquivariantMap ψ ψ ⟨fun z => K (t, z), K.continuous.comp
        (continuous_const.prodMk continuous_id)⟩) ∧
      (∀ u x, H (0, (u, x)) = g (u, f (u, x))) ∧
      (∀ u x, H (1, (u, x)) = x) ∧
      (∀ u x, K (0, (u, x)) = f (u, g (u, x))) ∧
      (∀ u x, K (1, (u, x)) = x)

/-- Equality on homotopy groups, using moving-boundary cubical representatives
to express transport along the comparison path. Degree zero uses the zero cube. -/
def SameHomotopy {X : Type} [TopologicalSpace X] (f g : C(X, X)) : Prop :=
  ∀ x, ∃ p : Path (f x) (g x), ∀ n (q : Ω^ (Fin n) X x),
    ∃ H : C(I × (Fin n → I), X),
      (∀ y, H (0, y) = f (q y)) ∧ (∀ y, H (1, y) = g (q y)) ∧
      ∀ t y, y ∈ Cube.boundary (Fin n) → H (t, y) = p t

/-- Ordinary singular cohomology with coefficients in an abelian group. -/
noncomputable def singularCohomology (R : AddCommGrpCat.{0}) (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ((singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).op ⋙
    HomologicalComplex.opFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) ⋙
    ((preadditiveYoneda (C := AddCommGrpCat.{0})).obj R).mapHomologicalComplex
      (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) n

def SameInvariants {X : Type} [TopologicalSpace X] (f g : C(X, X)) : Prop :=
  SameHomotopy f g ∧
    (∀ (R : AddCommGrpCat.{0}) n,
      HomologicalComplex.homologyMap
        (((singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map (TopCat.ofHom f)) n =
      HomologicalComplex.homologyMap
        (((singularChainComplexFunctor AddCommGrpCat.{0}).obj R).map (TopCat.ofHom g)) n) ∧
    (∀ (R : AddCommGrpCat.{0}) n,
      (singularCohomology R n).map (TopCat.ofHom f).op =
      (singularCohomology R n).map (TopCat.ofHom g).op)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  {J : ModelWithCorners ℝ E M} [ChartedSpace M F]

def Smooth (J : ModelWithCorners ℝ E M) (φ : G →* Equiv.Perm F) : Prop :=
  ∀ g, ContMDiff J J ∞ (φ g : F → F)

def SameActionInvariants (φ ψ : G →* Equiv.Perm F) (hφ : Smooth J φ)
    (hψ : Smooth J ψ) : Prop :=
  ∀ g, SameInvariants ⟨φ g, (hφ g).continuous⟩ ⟨ψ g, (hψ g).continuous⟩

/-- The two assertions about flat bundles. -/
theorem main :
    ∀ {EB MB B EF MF F U G : Type}
      [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
      [TopologicalSpace MB] (IB : ModelWithCorners ℝ EB MB)
      [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [ChartedSpace MB B] [IsManifold IB ∞ B] [BoundarylessManifold IB B]
      [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
      [TopologicalSpace MF] (IF : ModelWithCorners ℝ EF MF)
      [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [CompactSpace F]
      [ChartedSpace MF F] [IsManifold IF ∞ F] [BoundarylessManifold IF F]
      [TopologicalSpace U] [SimplyConnectedSpace U] [Group G] [MulAction G U]
      (p : U → B), IsQuotientCoveringMap p G →
      ((∀ (m : Bundle.ContMDiffRiemannianMetric IF ∞ EF (TangentSpace IF : F → Type))
          (φ : G →* Equiv.Perm F), Smooth IF φ →
          (letI : Bundle.RiemannianBundle (TangentSpace IF : F → Type) := ⟨m.toRiemannianMetric⟩
           ∀ g x y, Manifold.riemannianEDist IF (φ g x) (φ g y) = Manifold.riemannianEDist IF x y) →
          ∃ ψ : G →* Equiv.Perm F, Smooth IF ψ ∧ Finite ψ.range ∧ Equivalent (U := U) φ ψ) ∧
        (∀ (φ ψ : G →* Equiv.Perm F) (hφ : Smooth IF φ) (hψ : Smooth IF ψ),
          SameActionInvariants φ ψ hφ hψ → Equivalent (U := U) φ ψ)) := by
  sorry

end OMA.S_mo_287708
