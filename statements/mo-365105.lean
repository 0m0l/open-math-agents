import Mathlib

/-!
# Characterization of topological entropy?

Source: https://mathoverflow.net/questions/365105
Credit: @dzako

Let $V$ be a smooth Anosov vector field on a compact $n$-dimensional manifold $X$.
Let $D(X)$ denote the set of distance functions $d$ on $X$ that are equivalent to a fixed
Riemannian distance $d_0$ (i.e., bi-Lipschitz equivalent, under which Walters's Theorem 7.15
bound $h_{\mathrm{top}}(V) \le n L_d(V)$ holds). For each $d \in D(X)$, consider the
log Lipschitz constant of the time-one flow:
$$L_d(V) := \sup_{x \neq y} \log \frac{d(e^V x, e^V y)}{d(x, y)}.$$
Does the infimum of $n L_d(V)$ over all $d \in D(X)$ equal the topological entropy
$h_{\mathrm{top}}(V)$?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_365105

/-- A metric (distance function) on a type `X`, packaged as a structure to allow quantifying
over all metrics on `X` without typeclass diamonds. -/
structure MetricOn (X : Type) where
  dist : X → X → ℝ
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  eq_of_dist_eq_zero : ∀ {x y}, dist x y = 0 → x = y

/-- Two metrics `d` and `d₀` on `X` are equivalent (bi-Lipschitz equivalent). -/
def EquivMetric {X : Type} (d d₀ : MetricOn X) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ x y : X, c₁ * d₀.dist x y ≤ d.dist x y ∧ d.dist x y ≤ c₂ * d₀.dist x y

/-- The log Lipschitz constant `L_d(f) := sup_{x ≠ y} log (d(f x, f y) / d(x, y))` in `EReal`. -/
noncomputable def logLip {X : Type} (d : MetricOn X) (f : X → X) : EReal :=
  ⨆ (x : X) (y : X) (_ : x ≠ y), ((Real.log (d.dist (f x) (f y) / d.dist x y) : ℝ) : EReal)

/-- A smooth Riemannian metric on a smooth `n`-dimensional manifold `X`. -/
structure RiemannianMetric (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X] where
  inner : ∀ x : X,
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x →ₗ[ℝ]
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x →ₗ[ℝ] ℝ
  symm : ∀ x v w, inner x v w = inner x w v
  pos : ∀ x v, v ≠ 0 → 0 < inner x v v
  smooth_in_charts : ∀ (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))),
    e ∈ atlas (EuclideanSpace ℝ (Fin n)) X →
    ∀ v w : EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ⊤
        (fun y =>
          inner (e.symm y)
            ((mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
              e.symm y) v)
            ((mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
              e.symm y) w))
        e.target

/-- The Riemannian norm of a tangent vector at `x`. -/
noncomputable def RiemannianMetric.norm {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) (x : X)
    (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- A `C¹` curve segment `γ : ℝ → X` connecting `γ 0` to `γ 1`. -/
structure C1Segment (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X] where
  toFun : ℝ → X
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 1 toFun

/-- The Riemannian arc length of a `C¹` curve segment over `[0, 1]`. -/
noncomputable def C1Segment.length {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) (γ : C1Segment n X) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    g.norm (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) γ.toFun t 1)

/-- A piecewise `C¹` path from `x` to `y` represented as a finite chain of `C¹` segments. -/
inductive PiecewiseC1Path (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X] : X → X → Type where
  | single (γ : C1Segment n X) : PiecewiseC1Path n X (γ.toFun 0) (γ.toFun 1)
  | cons {x y z : X} (γ : C1Segment n X) (h0 : γ.toFun 0 = x) (h1 : γ.toFun 1 = y)
      (rest : PiecewiseC1Path n X y z) : PiecewiseC1Path n X x z

/-- Total Riemannian length of a piecewise `C¹` path. -/
noncomputable def PiecewiseC1Path.length {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) : ∀ {x y : X}, PiecewiseC1Path n X x y → ℝ
  | _, _, .single γ => γ.length g
  | _, _, .cons γ _ _ rest => γ.length g + rest.length g

/-- The Riemannian distance induced by `g` as the infimum of lengths of piecewise `C¹` paths. -/
noncomputable def riemannianDistVal {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) (x y : X) : ℝ :=
  sInf {L : ℝ | ∃ p : PiecewiseC1Path n X x y, p.length g = L}

/-- `d₀` is the Riemannian distance induced by `g` and generates the manifold topology. -/
def IsRiemannianDist {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) (d₀ : MetricOn X) : Prop :=
  (∀ x y : X, d₀.dist x y = riemannianDistVal g x y) ∧
  (∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : X, d₀.dist x y < ε → y ∈ s)

/-- A smooth Anosov vector field `V` and its generated smooth flow `Φ` on a smooth
`n`-dimensional manifold `X` equipped with a Riemannian metric `g`. -/
structure SmoothAnosovFlow (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
    (g : RiemannianMetric n X) where
  V : ∀ x : X, TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x
  V_ne_zero : ∀ x : X, V x ≠ 0
  Φ : ℝ → X → X
  smooth : ContMDiff
    (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin n))))
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ (Function.uncurry Φ)
  map_zero : ∀ x : X, Φ 0 x = x
  map_add : ∀ s t : ℝ, ∀ x : X, Φ (s + t) x = Φ s (Φ t x)
  deriv_eq : ∀ t : ℝ, ∀ x : X,
    mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (fun s => Φ s x) t 1 = V (Φ t x)
  E_s : ∀ x : X, Submodule ℝ (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x)
  E_u : ∀ x : X, Submodule ℝ (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x)
  nontrivial_s : ∀ x : X, ∃ v ∈ E_s x, v ≠ 0
  nontrivial_u : ∀ x : X, ∃ v ∈ E_u x, v ≠ 0
  split : ∀ x : X, ∀ v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x,
    ∃! triple : ℝ × TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x ×
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) x,
      triple.2.1 ∈ E_s x ∧ triple.2.2 ∈ E_u x ∧ v = triple.1 • V x + triple.2.1 + triple.2.2
  inv_s : ∀ t : ℝ, ∀ x : X, ∀ v ∈ E_s x,
    mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (Φ t) x v ∈
      E_s (Φ t x)
  inv_u : ∀ t : ℝ, ∀ x : X, ∀ v ∈ E_u x,
    mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (Φ t) x v ∈
      E_u (Φ t x)
  C : ℝ
  μ : ℝ
  hC : 1 ≤ C
  hμ : 0 < μ
  contract_s : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ∀ v ∈ E_s x,
    g.norm (Φ t x)
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (Φ t) x v) ≤
      C * Real.exp (-μ * t) * g.norm x v
  contract_u : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ∀ v ∈ E_u x,
    g.norm (Φ (-t) x)
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (Φ (-t)) x v) ≤
      C * Real.exp (-μ * t) * g.norm x v

/-- For every smooth Anosov vector field `V` on a compact connected `n`-dimensional smooth
manifold `X` with Riemannian distance `d₀`, does the topological entropy of the time-one flow
equal `inf_{d ∈ D(X)} n L_d(V)` over all metrics `d` equivalent to `d₀`? -/
theorem main :
    ∀ (n : ℕ) (_ : 1 ≤ n)
      (X : Type) [UniformSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ⊤ X]
      (g : RiemannianMetric n X)
      (d₀ : MetricOn X) (_ : IsRiemannianDist g d₀)
      (F : SmoothAnosovFlow n X g),
      Dynamics.coverEntropy (F.Φ 1) Set.univ =
        ⨅ (d : MetricOn X) (_ : EquivMetric d d₀), (n : EReal) * logLip d (F.Φ 1) := by
  sorry

end OMA.S_mo_365105
