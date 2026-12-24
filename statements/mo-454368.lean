import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Is this set a manifold?

Source: https://mathoverflow.net/questions/454368

Let `(M, g)` be a connected time-oriented smooth 4-dimensional Lorentzian spacetime satisfying
Einstein's field equation (in vacuum, with cosmological constant `Λ ∈ ℝ`) that is not strongly
causal. Given open subsets `V ⊆ U` of `M` (in the manifold topology), `V` is causally convex in
`U` if every causal curve in `U` with endpoints in `V` lies entirely in `V`. A point `p ∈ M` is
strongly causal if every open neighborhood `U` of `p` contains an open neighborhood `V ⊆ U` of `p`
that is causally convex in `M` (so strong causality of `(M, g)` is the standard condition
equivalent to agreement of the manifold and Alexandrov topologies; requiring `V` only to be
causally convex in `U` itself would hold trivially for `V = U`). Let `N` be the set of all points
of `M` that are not strongly causal.

The question asks whether `N` is an embedded or immersed smooth submanifold of `M`.
-/

namespace OMA.S_mo_454368

open scoped BigOperators Manifold ContDiff

/-- Coordinate tangent basis vector `∂ / ∂x^i` of a chart `e` at `x ∈ e.target`. -/
noncomputable def chartBasis {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : TangentSpace (𝓡 4) (e.symm x) :=
  mfderiv (𝓡 4) (𝓡 4) e.symm x (EuclideanSpace.single i (1 : ℝ))

/-- A smooth Lorentzian metric of signature `(-, +, +, +)` on a smooth 4-manifold `M`. -/
structure LorentzMetric (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] where
  toFun : (p : M) → TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ
  symm' : ∀ (p : M) (u v : TangentSpace (𝓡 4) p), toFun p u v = toFun p v u
  smooth' : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 4)) M, ∀ i j : Fin 4,
    ContDiffOn ℝ ∞
      (fun x => toFun (e.symm x) (chartBasis e x i) (chartBasis e x j)) e.target
  lorentz' : ∀ p : M, ∃ frame : (Fin 4 → ℝ) ≃ₗ[ℝ] TangentSpace (𝓡 4) p,
    ∀ a b : Fin 4 → ℝ,
      toFun p (frame a) (frame b) = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- Coordinate components `g_{ij}(x)` of a Lorentzian metric `g` in a chart `e`. -/
noncomputable def chartMetric {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) : ℝ :=
  g.toFun (e.symm x) (chartBasis e x i) (chartBasis e x j)

/-- Coordinate partial derivative `∂f / ∂x^k` on `ℝ^4`. -/
noncomputable def partialCoord (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))

/-- Christoffel symbols `Γ^k_{ij}(x)` of the Levi-Civita connection of `g` in a chart `e`. -/
noncomputable def christoffel {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (gInv : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (k i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, gInv x k l *
    (partialCoord (fun y => chartMetric g e y j l) x i +
     partialCoord (fun y => chartMetric g e y i l) x j -
     partialCoord (fun y => chartMetric g e y i j) x l)

/-- Coordinate components `R_{ij}(x)` of the Ricci curvature tensor of `g` in a chart `e`. -/
noncomputable def ricciCoord {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (gInv : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4,
    (partialCoord (fun y => christoffel g e gInv y k j i) x k -
     partialCoord (fun y => christoffel g e gInv y k k i) x j +
     ∑ m : Fin 4,
       (christoffel g e gInv x k k m * christoffel g e gInv x m j i -
        christoffel g e gInv x k j m * christoffel g e gInv x m k i))

/-- Scalar curvature `R(x) = g^{ij}(x) R_{ij}(x)` of `g` in a chart `e`. -/
noncomputable def scalarCurvCoord {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)))
    (gInv : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, gInv x i j * ricciCoord g e gInv x i j

/-- `(M, g)` satisfies the vacuum Einstein field equation `R_{ij} - (1/2) R g_{ij} + Λ g_{ij} = 0`
for some cosmological constant `Λ ∈ ℝ`. -/
def SatisfiesEinsteinVacuum {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) : Prop :=
  ∃ Λ : ℝ, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 4)) M,
    ∃ gInv : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ,
      (∀ x ∈ e.target, ∀ i k : Fin 4,
        (∑ j : Fin 4, gInv x i j * chartMetric g e x j k) = if i = k then 1 else 0) ∧
      ∀ x ∈ e.target, ∀ i j : Fin 4,
        ricciCoord g e gInv x i j -
          (1 / 2 : ℝ) * scalarCurvCoord g e gInv x * chartMetric g e x i j +
          Λ * chartMetric g e x i j = 0

/-- `(M, g)` is time-oriented if it admits a global smooth everywhere-timelike vector field. -/
def IsTimeOriented {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) : Prop :=
  ∃ T : (p : M) → TangentSpace (𝓡 4) p,
    (∀ e ∈ atlas (EuclideanSpace ℝ (Fin 4)) M,
      ContDiffOn ℝ ∞
        (fun x => mfderiv (𝓡 4) (𝓡 4) e (e.symm x) (T (e.symm x))) e.target) ∧
    ∀ p : M, g.toFun p (T p) (T p) < 0

/-- A regular `C^1` causal curve `γ : [a, b] → M` (`a < b`), i.e., `γ'(s) ≠ 0` and
`g(γ'(s), γ'(s)) ≤ 0` for all `s ∈ [a, b]`. -/
def IsCausalCurve {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) 1 γ (Set.Icc a b) ∧
  ∀ s ∈ Set.Icc a b,
    let v := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) s (1 : ℝ)
    v ≠ 0 ∧ g.toFun (γ s) v v ≤ 0

/-- `V` is causally convex in `U` if every causal curve contained in `U` with endpoints in `V`
is entirely contained in `V`. -/
def IsCausallyConvexIn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (V U : Set M) : Prop :=
  ∀ (γ : ℝ → M) (a b : ℝ), IsCausalCurve g γ a b →
    (∀ s ∈ Set.Icc a b, γ s ∈ U) →
    γ a ∈ V → γ b ∈ V →
    ∀ s ∈ Set.Icc a b, γ s ∈ V

/-- A point `p ∈ M` is strongly causal if every open neighborhood `U` of `p` contains an open
neighborhood `V ⊆ U` of `p` that is causally convex in `M`. -/
def IsStronglyCausalAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) (p : M) : Prop :=
  ∀ U : Set M, IsOpen U → p ∈ U →
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsCausallyConvexIn g V Set.univ

/-- A spacetime `(M, g)` is strongly causal if every point of `M` is strongly causal. -/
def IsStronglyCausal {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) : Prop :=
  ∀ p : M, IsStronglyCausalAt g p

/-- The set `N` of all points in `(M, g)` at which strong causality fails. -/
def nonStronglyCausalSet {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (g : LorentzMetric M) : Set M :=
  {p : M | ¬ IsStronglyCausalAt g p}

/-- `N ⊆ M` is a smooth embedded submanifold of `M` (of some dimension `d ≤ 4`). -/
def IsEmbeddedSubmanifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (N : Set M) : Prop :=
  ∃ d : ℕ, d ≤ 4 ∧ ∀ p ∈ N,
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ φ.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ.symm φ.target ∧
      φ.source ∩ N = {q ∈ φ.source | ∀ i : Fin 4, d ≤ i.val → φ q i = 0}

/-- `N ⊆ M` is a smooth immersed submanifold of `M` (the image of an injective smooth immersion
from a second-countable Hausdorff smooth `d`-manifold `S` for some `d ∈ ℕ`). -/
def IsImmersedSubmanifold (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] (N : Set M) : Prop :=
  ∃ (d : ℕ) (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : SecondCountableTopology S)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S) (_ : IsManifold (𝓡 d) ∞ S)
    (f : S → M),
    Function.Injective f ∧
    ContMDiff (𝓡 d) (𝓡 4) ∞ f ∧
    (∀ q : S, Function.Injective (mfderiv (𝓡 d) (𝓡 4) f q)) ∧
    Set.range f = N

theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
      (g : LorentzMetric M),
      IsTimeOriented g →
      SatisfiesEinsteinVacuum g →
      ¬ IsStronglyCausal g →
      IsEmbeddedSubmanifold M (nonStronglyCausalSet g) ∨
        IsImmersedSubmanifold M (nonStronglyCausalSet g) := by
  sorry

end OMA.S_mo_454368
