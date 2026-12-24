import Mathlib

open scoped Manifold ContDiff Topology

namespace OMA.S_mo_278325

/-- A smooth Riemannian metric on a smooth `n`-dimensional real manifold `M` without boundary,
specified on each tangent space `TangentSpace (𝓡 n) x` and required to be symmetric, positive
definite, and `C^∞` in every canonical coordinate chart. -/
structure SmoothRiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  inner : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ
  symm : ∀ x u v, inner x u v = inner x v u
  pos_def : ∀ x u, u ≠ 0 → 0 < inner x u u
  smooth_in_charts : ∀ x₀ : M, ∀ u v : EuclideanSpace ℝ (Fin n),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y =>
        let e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
        inner (e.symm y)
          (mfderiv (𝓡 n) (𝓡 n) e.symm y u)
          (mfderiv (𝓡 n) (𝓡 n) e.symm y v))
      (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target

/-- The Riemannian norm of a tangent vector at `x`. -/
noncomputable def gNorm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric n M) (x : M) (v : TangentSpace (𝓡 n) x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- The Riemannian path-length distance between two points `p, q : M`, defined as the infimum of
lengths of `C¹` curves joining `p` to `q`. -/
noncomputable def riemannianDist {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric n M) (p q : M) : ℝ :=
  sInf { L : ℝ | ∃ γ : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
    L = ∫ t in (0 : ℝ)..1, gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) }

/-- A real-valued function on `(M, g)` is Hölder continuous with respect to `riemannianDist g`. -/
def IsHolder {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric n M) (φ : M → ℝ) : Prop :=
  ∃ (α C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧
    ∀ x y : M, |φ x - φ y| ≤ C * (riemannianDist g x y) ^ α

/-- A smooth (`C^∞`) flow on `M`. -/
def IsSmoothFlow (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (f : ℝ → M → M) : Prop :=
  (∀ x, f 0 x = x) ∧
  (∀ s t x, f (s + t) x = f s (f t x)) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun p : ℝ × M => f p.1 p.2)

/-- The infinitesimal generator (velocity vector field) of a flow `f` at `x`. -/
noncomputable def flowVec (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (f : ℝ → M → M) (x : M) : TangentSpace (𝓡 n) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => f t x) 0 1

/-- `f` is a smooth Anosov flow on the Riemannian manifold `(M, g)`: nonvanishing flow direction
and a continuous `df^t`-invariant splitting `T_x M = E^s_x ⊕ E^u_x ⊕ ℝ · X_x` with nontrivial
stable/unstable bundles and uniform exponential contraction/expansion. -/
def IsAnosovFlow {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric n M) (f : ℝ → M → M) : Prop :=
  IsSmoothFlow n f ∧
  (∀ x : M, flowVec n f x ≠ 0) ∧
  ∃ (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 n) x))
    (Ps Pu : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x)
    (C μ : ℝ),
    0 < C ∧ 0 < μ ∧
    (∀ x, Es x ≠ ⊥ ∧ Eu x ≠ ⊥) ∧
    (∀ x v, Ps x v ∈ Es x ∧ Pu x v ∈ Eu x) ∧
    (∀ x v, ∃! c : ℝ, v = Ps x v + Pu x v + c • flowVec n f x) ∧
    (∀ x v, v ∈ Es x → Ps x v = v ∧ Pu x v = 0) ∧
    (∀ x v, v ∈ Eu x → Pu x v = v ∧ Ps x v = 0) ∧
    (∀ x, Ps x (flowVec n f x) = 0 ∧ Pu x (flowVec n f x) = 0) ∧
    (∀ x₀ : M, ∀ v : EuclideanSpace ℝ (Fin n),
      let e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
      ContinuousOn (fun y =>
        mfderiv (𝓡 n) (𝓡 n) e (e.symm y) (Ps (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v)))
        e.target ∧
      ContinuousOn (fun y =>
        mfderiv (𝓡 n) (𝓡 n) e (e.symm y) (Pu (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v)))
        e.target) ∧
    (∀ t x v, v ∈ Es x → mfderiv (𝓡 n) (𝓡 n) (f t) x v ∈ Es (f t x)) ∧
    (∀ t x v, v ∈ Eu x → mfderiv (𝓡 n) (𝓡 n) (f t) x v ∈ Eu (f t x)) ∧
    (∀ t ≥ 0, ∀ x v, v ∈ Es x →
      gNorm g (f t x) (mfderiv (𝓡 n) (𝓡 n) (f t) x v) ≤
        C * Real.exp (-μ * t) * gNorm g x v) ∧
    (∀ t ≥ 0, ∀ x v, v ∈ Eu x →
      gNorm g (f (-t) x) (mfderiv (𝓡 n) (𝓡 n) (f (-t)) x v) ≤
        C * Real.exp (-μ * t) * gNorm g x v)

/-- Topological mixing of a flow `f` (which implies both topological transitivity of `f` and
topological mixing of the time-one map `f 1`). -/
def IsTopologicallyMixing {M : Type} [TopologicalSpace M] (f : ℝ → M → M) : Prop :=
  ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ T : ℝ, ∀ t ≥ T, (f t '' U ∩ V).Nonempty

/-- Two real-valued functions on `M` are cohomologous (up to an additive constant) under the
time-one map `f 1`. Omitting continuity of `u` makes the conclusion strictly weaker, so a
disproof rules out continuous, Hölder, smooth, and arbitrary pointwise cohomology simultaneously. -/
def IsCohomologous {M : Type} [TopologicalSpace M] (f : ℝ → M → M) (φ ψ : M → ℝ) : Prop :=
  ∃ (u : M → ℝ) (c : ℝ), ∀ x : M, φ x - ψ x = u (f 1 x) - u x + c

/-- Question (1) of MO 278325 (incorporating the OP's clarification that `φ` is smooth along the
flow, strengthening transitivity to topological mixing, and allowing cohomology up to a
constant). -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric n M) (f : ℝ → M → M),
      0 < n → IsAnosovFlow g f → IsTopologicallyMixing f →
      ∀ φ : M → ℝ, IsHolder g φ → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
        ∃ ζ : M → ℝ, IsHolder g ζ ∧
          IsCohomologous f φ (fun x => ∫ s in (0 : ℝ)..1, ζ (f s x)) := by
  sorry

end OMA.S_mo_278325
