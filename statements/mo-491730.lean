import Mathlib

/-!
# Existence of a variation through geodesics between equal-length geodesics

Source: https://mathoverflow.net/questions/491730

Let `(M, g)` be a simply connected Riemannian manifold (assumed complete).
Given two geodesics `γ₁, γ₂ : [0, 1] → M` of equal lengths having the same endpoints
`γ₁ 0 = γ₂ 0` and `γ₁ 1 = γ₂ 1` and having no conjugate points in `(0, 1)`, the
question asks whether there must exist a variation through geodesics `Γ : [0, 1] × [0, 1] → M`
connecting `γ₁` to `γ₂` with fixed endpoints.

The statement formalized in `main` is the affirmative claim. In the companion proof file,
it is refuted via an explicit complete simply connected Riemannian surface `(ℝ², f(‖x‖²) g_Eucl)`
admitting two semicircular geodesics between `(1, 0)` and `(-1, 0)` of equal length with
strictly positive second variation (no conjugate points) and no geodesic variation between them.
-/

namespace OMA.S_mo_491730

open scoped Manifold Topology

/-- A smooth Riemannian metric on a smooth manifold `M` modeled on `E`. -/
structure RiemannianMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] where
  /-- Inner product on each tangent space `T_x M`. -/
  g : (x : M) → TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ
  /-- Symmetry of the metric bilinear form. -/
  symm : ∀ x u v, g x u v = g x v u
  /-- Positive definiteness on nonzero tangent vectors. -/
  pos : ∀ x v, v ≠ 0 → 0 < g x v v
  /-- Smoothness of the induced quadratic form on the tangent bundle. -/
  smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ⊤
    (fun p : TangentBundle 𝓘(ℝ, E) M => g p.proj p.2 p.2)

/-- Tangent velocity of a curve `γ : ℝ → M` at `t` within `s ⊆ ℝ`. -/
noncomputable def curveVelocityWithin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s t 1

/-- Riemannian arc length of a curve `γ` on `[a, b]` (with respect to `Set.uIcc a b`). -/
noncomputable def curveLength (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt
    (g.g (γ t) (curveVelocityWithin γ (Set.uIcc a b) t)
      (curveVelocityWithin γ (Set.uIcc a b) t))

/-- Riemannian energy of a curve `γ` on `[a, b]`. -/
noncomputable def curveEnergy (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in a..b,
    g.g (γ t) (curveVelocityWithin γ (Set.uIcc a b) t)
      (curveVelocityWithin γ (Set.uIcc a b) t)

/-- Riemannian distance between `x` and `y` as the infimum of lengths of smooth paths. -/
noncomputable def riemannianDist (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) (x y : M) : ℝ :=
  sInf { L : ℝ | ∃ γ : ℝ → M,
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ⊤ γ (Set.Icc 0 1) ∧
    γ 0 = x ∧ γ 1 = y ∧ L = curveLength E M g γ 0 1 }

/-- Metric completeness of `(M, g)` with respect to `riemannianDist`. -/
def IsCompleteRiemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) : Prop :=
  ∀ seq : ℕ → M,
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, riemannianDist E M g (seq m) (seq n) < ε) →
    ∃ x : M, Filter.Tendsto seq Filter.atTop (nhds x)

/-- `γ` is a smooth constant-speed geodesic on `[0, 1]` (critical point of energy under
all smooth fixed-endpoint variations). -/
def IsGeodesicOn01 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ⊤ γ (Set.Icc 0 1) ∧
  (∃ c : ℝ, ∀ t ∈ Set.Icc 0 1,
    g.g (γ t) (curveVelocityWithin γ (Set.Icc 0 1) t)
      (curveVelocityWithin γ (Set.Icc 0 1) t) = c) ∧
  (∀ H : ℝ × ℝ → M,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) →
    (∀ t ∈ Set.Icc 0 1, H (0, t) = γ t) →
    (∀ s ∈ Set.Icc (-1) 1, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) →
    HasDerivAt (fun s => curveEnergy E M g (fun t => H (s, t)) 0 1) 0 0)

/-- By the Morse index characterization, `γ` has a conjugate point on `(0, t₀]` (hence `t₀`
is conjugate or preceded by a conjugate point) when there is a nontrivial smooth fixed-endpoint
variation on `[0, t₀]` with non-positive second variation of energy. -/
def HasConjugatePointOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M) (γ : ℝ → M) (t₀ : ℝ) : Prop :=
  ∃ H : ℝ × ℝ → M,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) ∧
    (∀ t ∈ Set.Icc 0 t₀, H (0, t) = γ t) ∧
    (∀ s ∈ Set.Icc (-1) 1, H (s, 0) = γ 0 ∧ H (s, t₀) = γ t₀) ∧
    (∃ t ∈ Set.Ioo 0 t₀, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => H (s, t)) 0 1 ≠ 0) ∧
    deriv (deriv (fun s => curveEnergy E M g (fun t => H (s, t)) 0 t₀)) 0 ≤ 0

/-- A smooth variation `Γ : [0, 1] × [0, 1] → M` through geodesics joining `γ₁` and `γ₂`
with fixed endpoints. -/
def IsGeodesicVariation (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ⊤ M] (g : RiemannianMetric E M)
    (γ₁ γ₂ : ℝ → M) (Γ : ℝ × ℝ → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ⊤ Γ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
  (∀ s ∈ Set.Icc 0 1, IsGeodesicOn01 E M g (fun t => Γ (s, t))) ∧
  (∀ s ∈ Set.Icc 0 1, Γ (s, 0) = γ₁ 0 ∧ Γ (s, 1) = γ₁ 1) ∧
  (∀ t ∈ Set.Icc 0 1, Γ (0, t) = γ₁ t ∧ Γ (1, t) = γ₂ t)

/-- Affirmative statement of MathOverflow question 491730: any two equal-length geodesics
sharing endpoints on a complete simply connected Riemannian manifold with no interior
conjugate points admit a variation through geodesics between them. -/
theorem main :
    ∀ (M E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ⊤ M]
      [SimplyConnectedSpace M] (g : RiemannianMetric E M),
      IsCompleteRiemannian E M g →
      ∀ γ₁ γ₂ : ℝ → M,
        IsGeodesicOn01 E M g γ₁ →
        IsGeodesicOn01 E M g γ₂ →
        γ₁ 0 = γ₂ 0 →
        γ₁ 1 = γ₂ 1 →
        curveLength E M g γ₁ 0 1 = curveLength E M g γ₂ 0 1 →
        (∀ t₀ ∈ Set.Ioo 0 1, ¬ HasConjugatePointOn E M g γ₁ t₀) →
        (∀ t₀ ∈ Set.Ioo 0 1, ¬ HasConjugatePointOn E M g γ₂ t₀) →
        ∃ Γ : ℝ × ℝ → M, IsGeodesicVariation E M g γ₁ γ₂ Γ := by
  sorry

end OMA.S_mo_491730
