import Mathlib

namespace OMA.S_mo_301799

open scoped Manifold ContDiff

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev BoundedRepresentation (G V : Type*) [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] :=
  G →* (V →L[ℂ] V)

def underlyingRepresentation (π : BoundedRepresentation G V) : Representation ℂ G V where
  toFun g := (π g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def IsMaximalCompact [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧
    ∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K

def kFinite (ρ : Representation ℂ G V) : Submodule ℂ V :=
  ⨆ (W : Subrepresentation ρ) (_ : Module.Finite ℂ W.toSubmodule), W.toSubmodule

def isotypic (ρ : Representation ℂ G V) (τ : Subrepresentation ρ) : Submodule ℂ V :=
  ⨆ (W : Subrepresentation ρ)
    (_ : Nonempty (Representation.Equiv τ.toRepresentation W.toRepresentation)), W.toSubmodule

def Admissible (ρ : Representation ℂ G V) : Prop :=
  ∀ τ : Subrepresentation ρ, Module.Finite ℂ τ.toSubmodule →
    τ.toRepresentation.IsIrreducible → Module.Finite ℂ (isotypic ρ τ)

def TopologicallyIrreducible (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧
    ∀ W : Subrepresentation ρ, IsClosed (W : Set V) → W = ⊥ ∨ W = ⊤

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G]

def IsSemisimpleLieGroup [FiniteDimensional ℝ E] [LieGroup (𝓘(ℝ, E)) ∞ G] : Prop :=
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : LieGroup (𝓘(ℝ, E)) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  LieAlgebra.HasTrivialRadical ℝ (GroupLieAlgebra (𝓘(ℝ, E)) G)

def KFiniteSimple (π : BoundedRepresentation G V) (K : Subgroup G) : Prop :=
  let ρ := (underlyingRepresentation π).comp K.subtype
  let VK := kFinite ρ
  VK ≠ ⊥ ∧
    ∀ W : Subrepresentation ρ, W.toSubmodule ≤ VK →
      (∀ v ∈ (W : Set V),
        MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g v) (1 : G) ∧
        ∀ X : GroupLieAlgebra (𝓘(ℝ, E)) G,
          mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, V)) (fun g => π g v) (1 : G) X ∈ W) →
      W.toSubmodule = ⊥ ∨ W.toSubmodule = VK

/--
For a connected semisimple real Lie group with finite center, an admissible Banach
representation is topologically irreducible if and only if its module of
K-finite vectors is simple.

Source: https://mathoverflow.net/questions/301799, asked by user1688.
Answer: https://mathoverflow.net/a/301863.

The opening sentence uses the usual finite-dimensional Hausdorff, second-countable
real Lie group convention. Semisimplicity means that its real Lie algebra has
zero solvable radical. The second sentence uses the usual complex Banach
representation convention, with bounded complex-linear operators and continuous
orbit maps. Admissibility means each K-isotypic subspace has finite complex
dimension, as in the answer. Each type occurring in the representation is
represented by one of its finite-dimensional irreducible K-subrepresentations.
The isotypic subspace sums all copies of that type. Absent types have zero
isotypic subspace.

In (a), irreducible means nonzero with no proper nonzero closed invariant
subspace, as indicated by the use of the closure of U in the answer.
In (b), K is maximal compact, as specified in the answer. The K-finite subspace
is the sum of the finite-dimensional K-invariant subspaces. The Lie algebra
acts by differentiating each orbit map at the identity, the same differential
as differentiation along the one-parameter curves in the answer. Invariance
under the real tangent Lie algebra suffices for complex subspaces because
the action of the complexified Lie algebra is its complex-linear extension.
Simple means nonzero with no proper nonzero submodule, as in the answer's
test of nonzero U. The candidate submodules are complex subspaces inside
the K-finite subspace stable under K and under those differentials.

Not stated here: the request for a reference or a classification-free proof
asks for a proof method for this same equivalence.

Controls: for the trivial action on ℂⁿ with n = 0, 1, 2, compared the two
conditions using VK = V, zero differentials, and closedness of all subspaces.
Only n = 1 satisfies either condition. For the defining representation of
SU(2), checked that diag(i, -i) and the matrix with rows (0, 1) and (-1, 0)
have no common invariant line. They give this check both as group operators
and as infinitesimal operators. In this case K = G, VK = V, and both
conditions hold.
-/
theorem main : ∀ [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [FiniteDimensional ℝ E] [LieGroup (𝓘(ℝ, E)) ∞ G]
    [Finite (Subgroup.center G)] [CompleteSpace V],
    IsSemisimpleLieGroup (E := E) (G := G) →
    ∀ (K : Subgroup G) (_ : IsMaximalCompact K)
    (π : BoundedRepresentation G V) (_ : ∀ v : V, Continuous (fun g => π g v))
    (_ : Admissible ((underlyingRepresentation π).comp K.subtype)),
    TopologicallyIrreducible (underlyingRepresentation π) ↔ KFiniteSimple (E := E) π K := by
  sorry

end OMA.S_mo_301799
