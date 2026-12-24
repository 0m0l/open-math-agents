import Mathlib

open scoped ContDiff

/-!
# Vanishing of Lie algebra cohomology with coefficients in an infinite-dimensional module

Source: https://mathoverflow.net/questions/199129

Let `G` be a connected real semisimple Lie group, `K` a maximal compact subgroup of `G`, and
`g`, `k` their real Lie algebras. For a locally convex Hausdorff topological vector space `V`
carrying a continuous linear action of `G`, one forms the first relative Lie algebra cohomology
`H¹(g, k; V)` with coefficients in the space of smooth vectors of `V` under the infinitesimal
action of `g`. The question asks whether the vanishing of `H¹(g, k; W)` for every topologically
irreducible closed `G`-subquotient `W` of `V` implies `H¹(g, k; V) = 0`.
-/

namespace OMA.S_mo_199129

/-- A connected finite-dimensional real smooth Lie group `G` together with a maximal compact
subgroup `K`, its real semisimple Lie algebra `g` (finite-dimensional and nontrivial with
nondegenerate Killing form), the Lie subalgebra `k` of `K`, the smooth Lie exponential map
`exp : g → G` (a smooth local diffeomorphism at `0 ↦ 1` generating one-parameter subgroups), and
the adjoint representation `Ad : G → g →ₗ[ℝ] g` differentiating to the Lie bracket on `g`. -/
def IsRealSemisimpleLieData
    {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G]
    (K : Subgroup G)
    {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [Nontrivial g] [LieAlgebra.IsKilling ℝ g]
    (k : LieSubalgebra ℝ g) (exp : g → G) (Ad : G → g →ₗ[ℝ] g) : Prop :=
  (∃ e : g ≃ₗ[ℝ] E,
    ContMDiff (modelWithCornersSelf ℝ E) I ∞ (exp ∘ e.symm) ∧
    (∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧
      ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
        ∃ log : G → g,
          (∀ x ∈ U, exp (e.symm x) ∈ W ∧ log (exp (e.symm x)) = e.symm x) ∧
          (∀ a ∈ W, e (log a) ∈ U ∧ exp (log a) = a) ∧
          ContMDiffOn I (modelWithCornersSelf ℝ E) ∞ (e ∘ log) W) ∧
    (∀ (X Y : g), HasDerivAt (fun t : ℝ => e (Ad (exp (t • X)) Y)) (e ⁅X, Y⁆) 0)) ∧
  exp 0 = 1 ∧
  (∀ (X : g) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)) ∧
  (∀ (a : G) (X : g), a * exp X * a⁻¹ = exp (Ad a X)) ∧
  IsCompact (K : Set G) ∧
  (∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K) ∧
  (∀ X : g, X ∈ k ↔ ∀ t : ℝ, exp (t • X) ∈ K)

/-- A vector `v` in a topological `G`-module `V` is a smooth vector if its orbit map `a ↦ a • v`
admits continuous iterated left-invariant directional derivatives of all orders along `exp`. -/
def IsSmoothVector {G g V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup g] [Module ℝ g]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (exp : g → G) (v : V) : Prop :=
  ∃ D : List g → G → V,
    (∀ a : G, D [] a = a • v) ∧
    (∀ w : List g, Continuous (D w)) ∧
    (∀ (X : g) (w : List g) (a : G),
      Filter.Tendsto
        (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (D w (a * exp (t • X)) - D w a))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (D (X :: w) a)))

/-- Infinitesimal Lie algebra action `X · v = w`, characterized as the derivative at `t = 0` of
`t ↦ exp (t • X) • v`. -/
def HasInfAction {G g V : Type} [Group G] [AddCommGroup g] [Module ℝ g]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (exp : g → G) (X : g) (v w : V) : Prop :=
  Filter.Tendsto
    (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (exp (t • X) • v - v))
    (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds w)

/-- A relative `(g, k)`-1-cocycle with values in the smooth vectors of `V`: an `ℝ`-linear map
`f : g → V` into the smooth vectors of `V` that vanishes on `k` and satisfies the Chevalley-
Eilenberg cocycle identity `X · f(Y) - Y · f(X) - f([X, Y]) = 0` for all `X, Y ∈ g` (which in
particular implies `k`-equivariance `Z · f(Y) = f([Z, Y])` for all `Z ∈ k`). -/
def IsRelativeOneCocycle {G g V : Type} [Group G] [TopologicalSpace G]
    [LieRing g] [LieAlgebra ℝ g]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (exp : g → G) (k : LieSubalgebra ℝ g) (f : g → V) : Prop :=
  (∀ X Y : g, f (X + Y) = f X + f Y) ∧
  (∀ (r : ℝ) (X : g), f (r • X) = (r : ℂ) • f X) ∧
  (∀ X : g, IsSmoothVector exp (f X)) ∧
  (∀ Z : g, Z ∈ k → f Z = 0) ∧
  (∀ (X Y : g) (u v : V),
    HasInfAction exp X (f Y) u → HasInfAction exp Y (f X) v → u - v - f ⁅X, Y⁆ = 0)

/-- A relative `(g, k)`-1-coboundary with values in the smooth vectors of `V`: a map of the form
`X ↦ X · v` for a `k`-invariant smooth vector `v` of `V`. -/
def IsRelativeOneCoboundary {G g V : Type} [Group G] [TopologicalSpace G]
    [LieRing g] [LieAlgebra ℝ g]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (exp : g → G) (k : LieSubalgebra ℝ g) (f : g → V) : Prop :=
  ∃ v : V,
    IsSmoothVector exp v ∧
    (∀ Z : g, Z ∈ k → HasInfAction exp Z v 0) ∧
    (∀ X : g, HasInfAction exp X v (f X))

/-- Vanishing of the first relative Lie algebra cohomology `H¹(g, k; V)` on smooth vectors:
every relative `(g, k)`-1-cocycle is a relative `(g, k)`-1-coboundary. -/
def H1RelativeVanishes {G g : Type} (V : Type) [Group G] [TopologicalSpace G]
    [LieRing g] [LieAlgebra ℝ g]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (exp : g → G) (k : LieSubalgebra ℝ g) : Prop :=
  ∀ f : g → V, IsRelativeOneCocycle exp k f → IsRelativeOneCoboundary exp k f

/-- A closed `G`-invariant `ℂ`-linear subspace of `V`. -/
def IsClosedGInvariant (G : Type) {V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    (U : Submodule ℂ V) : Prop :=
  IsClosed (U : Set V) ∧ ∀ (a : G) (v : V), v ∈ U → a • v ∈ U

/-- Topological irreducibility of a `G`-module `W`: `W` is nontrivial and has no closed
`G`-invariant `ℂ`-linear subspaces other than `⊥` and `⊤`. -/
def IsTopologicallyIrreducible (G W : Type) [Group G]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [DistribMulAction G W] : Prop :=
  Nontrivial W ∧ ∀ S : Submodule ℂ W, IsClosedGInvariant G S → S = ⊥ ∨ S = ⊤

/-- A topological `G`-module `W` is a closed `G`-subquotient of `V` if there exist closed
`G`-invariant subspaces `U₁ ≤ U₂` of `V` and a `G`-equivariant `ℂ`-linear topological quotient
map `q : U₂ →ₗ[ℂ] W` with kernel `U₁ ∩ U₂`. -/
def IsClosedGSubquotient (G V W : Type) [Group G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [DistribMulAction G V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [DistribMulAction G W] : Prop :=
  ∃ (U₁ U₂ : Submodule ℂ V) (_ : IsClosedGInvariant G U₁) (h₂ : IsClosedGInvariant G U₂),
    U₁ ≤ U₂ ∧
    ∃ q : U₂ →ₗ[ℂ] W,
      Topology.IsQuotientMap q ∧
      LinearMap.ker q = U₁.comap U₂.subtype ∧
      ∀ (a : G) (u : U₂), q ⟨a • (u : V), h₂.2 a u.1 u.2⟩ = a • q u

theorem main :
    ∀ (E H G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      [Group G] [TopologicalSpace G] [ConnectedSpace G]
      [ChartedSpace H G] [LieGroup I ∞ G]
      (K : Subgroup G)
      (g : Type) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
      [Nontrivial g] [LieAlgebra.IsKilling ℝ g]
      (k : LieSubalgebra ℝ g) (exp : g → G) (Ad : G → g →ₗ[ℝ] g),
      IsRealSemisimpleLieData I K k exp Ad →
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
        [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
        [LocallyConvexSpace ℝ V] [T2Space V]
        [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V],
        (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
          [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
          [LocallyConvexSpace ℝ W] [T2Space W]
          [DistribMulAction G W] [SMulCommClass G ℂ W] [ContinuousSMul G W],
          IsClosedGSubquotient G V W →
          IsTopologicallyIrreducible G W →
          H1RelativeVanishes W exp k) →
        H1RelativeVanishes V exp k := by
  sorry

end OMA.S_mo_199129
