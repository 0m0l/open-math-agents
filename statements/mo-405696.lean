import Mathlib

namespace OMA.S_mo_405696

open Set Filter
open scoped ContDiff Manifold Topology

universe u₁ u₂ v

/-- A complete Hausdorff locally convex complex topological vector space. -/
structure RepSpace where
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  [uniformSpace : UniformSpace carrier]
  [isUniformAddGroup : IsUniformAddGroup carrier]
  [continuousSMul : ContinuousSMul ℂ carrier]
  [locallyConvexSpace : LocallyConvexSpace ℝ carrier]
  [t2Space : T2Space carrier]
  [completeSpace : CompleteSpace carrier]

instance : CoeSort RepSpace (Type v) := ⟨RepSpace.carrier⟩
instance (E : RepSpace) : AddCommGroup E := E.addCommGroup
instance (E : RepSpace) : Module ℂ E := E.module
instance (E : RepSpace) : UniformSpace E := E.uniformSpace
instance (E : RepSpace) : IsUniformAddGroup E := E.isUniformAddGroup
instance (E : RepSpace) : ContinuousSMul ℂ E := E.continuousSMul
instance (E : RepSpace) : LocallyConvexSpace ℝ E := E.locallyConvexSpace
instance (E : RepSpace) : T2Space E := E.t2Space
instance (E : RepSpace) : CompleteSpace E := E.completeSpace

instance {H K : Type*} [AddCommGroup H] [AddCommGroup K] :
    AddCommGroup (ModelProd H K) := inferInstanceAs (AddCommGroup (H × K))

instance {H K : Type*} [AddCommGroup H] [AddCommGroup K] [Module ℝ H] [Module ℝ K] :
    Module ℝ (ModelProd H K) := inferInstanceAs (Module ℝ (H × K))

/-- Continuous chart derivatives through order `n`, taken in the real chart
variables and jointly continuous with the vector parameter. -/
def contDiffInCharts {H : Type*} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    {E : RepSpace} : ℕ → (H → E → E) → Set H → Prop
  | 0, f, s => ContinuousOn (Function.uncurry f) (s ×ˢ univ)
  | n + 1, f, s =>
      ContinuousOn (Function.uncurry f) (s ×ˢ univ) ∧
        ∃ df : (H × H) → E → E,
          (∀ x ∈ s, ∀ h : H, ∀ e : E,
            Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • h) e - f x e))
              (𝓝[≠] (0 : ℝ)) (𝓝 (df (x, h) e))) ∧
          contDiffInCharts n df (s ×ˢ univ)

/-- The action is a complex-linear group action with smooth orbit maps
and jointly continuous chart derivatives. -/
structure SmoothRep (G : Type*) [Group G] [TopologicalSpace G]
    (H : Type*) [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    [ChartedSpace H G] (E : RepSpace) where
  action : G →* (E →ₗ[ℂ] E)
  smooth : ∀ (g : G) (n : ℕ),
    contDiffInCharts n (fun x e => action ((chartAt H g).symm x) e) (chartAt H g).target

/-- Irreducibility in the category of locally convex representations. -/
def SmoothRep.Irreducible {G H : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace H] [AddCommGroup H] [Module ℝ H] [ChartedSpace H G]
    {E : RepSpace} (ρ : SmoothRep G H E) : Prop :=
  Nontrivial E ∧
    ∀ S : Submodule ℂ E, IsClosed (S : Set E) →
      (∀ (g : G) (e : E), e ∈ S → ρ.action g e ∈ S) → S = ⊥ ∨ S = ⊤

/-- Universal property of the completed projective tensor product, with
the canonical map on pure tensors given by `b`. -/
def IsCompletedProjectiveTensor {E₁ E₂ V : RepSpace.{v}}
    (b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] V) : Prop :=
  Continuous (fun p : E₁ × E₂ => b p.1 p.2) ∧
    ∀ (W : RepSpace.{v}) (c : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] W),
      Continuous (fun p : E₁ × E₂ => c p.1 p.2) →
      ∃! L : V →L[ℂ] W, ∀ x y, L (b x y) = c x y

/--
Smooth representations of a direct product of groups, asked by Peter Kravchuk.
https://mathoverflow.net/questions/405696

Every irreducible smooth representation of a product of Lie groups is
isomorphic to the completed projective tensor product of irreducible smooth
representations of the two factors.

The opening sentence uses Lie groups and locally convex complete Hausdorff
TVSs. Warner I §4.1.1 takes complex representation spaces, and §4.4.1
uses Lie groups countable at infinity. For finite-dimensional Hausdorff
real Lie groups this countability condition is equivalent to second
countability. Local convexity is tested on the underlying real vector space.

The smoothness convention in the sentence citing Warner I, Proposition
4.4.1.10 is the differentiability of §4.4.1. The action is jointly
continuous, and its derivatives in the real chart variables are jointly
continuous with the vector parameter. This expresses the continuity of
the differentiated operators in Proposition 4.4.1.7. In the question about
irreducible smooth representations, irreducibility means a nonzero
representation with no proper nonzero closed invariant subspace, as in
the topological convention in Warner I §4.1.2.
https://link.springer.com/chapter/10.1007/978-3-642-50275-0_4

The tensor-product sentence specifies the projective tensor product. The hat
denotes completion. The theorem expresses the equivariant isomorphism by
requiring that the given representation itself have the universal property
of the completed projective tensor product via an equivariant bilinear map.

Not stated here: The follow-up asking what additional assumptions on the
groups suffice leaves those assumptions open-ended.

Controls: For square matrices of sizes 1, 2, 4 and 16, checked that applying
half the identity minus half a row or column sign flip in both factors
recovers the selected entry and zeros out all others. For diagonal tensors
with that many unit diagonal entries, compared the Hilbert and projective
norms numerically. The respective pairs were (1, 1), (√2, 2), (2, 4) and (4, 16).
-/
theorem main :
    ∀ {n₁ n₂ : ℕ} (G₁ : Type u₁) (G₂ : Type u₂)
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) G₁]
    [LieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin n₁))) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) G₂]
    [LieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin n₂))) ∞ G₂]
    (V : RepSpace.{v})
    (ρ : SmoothRep (G₁ × G₂)
      (ModelProd (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂))) V),
    ρ.Irreducible →
    ∃ (E₁ E₂ : RepSpace.{v})
      (ρ₁ : SmoothRep G₁ (EuclideanSpace ℝ (Fin n₁)) E₁)
      (ρ₂ : SmoothRep G₂ (EuclideanSpace ℝ (Fin n₂)) E₂)
      (b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] V),
      ρ₁.Irreducible ∧ ρ₂.Irreducible ∧ IsCompletedProjectiveTensor b ∧
        ∀ (g₁ : G₁) (g₂ : G₂) (x : E₁) (y : E₂),
          ρ.action (g₁, g₂) (b x y) = b (ρ₁.action g₁ x) (ρ₂.action g₂ y) := by
  sorry

end OMA.S_mo_405696
