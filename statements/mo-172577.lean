import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# On the volume entropy of negatively curved manifolds

Source: https://mathoverflow.net/questions/172577

Let `X` be the universal cover of a closed negatively curved Riemannian manifold `(M, g)`. Let
`x₀ ∈ X` be a base point, `S` be the unit sphere in `T_{x₀} X`, and `exp : T_{x₀} X → X` be the
Riemannian exponential map. For any measurable subset `C ⊆ S` and `R > 0`, put
`[0, R] · C = {t v ∈ T_{x₀} X | t ∈ [0, R], v ∈ C}` and define the volume entropy of `C` by
`h(C) := lim_{R → +∞} (1 / R) log vol(exp([0, R] · C))`, so `h(S)` is the usual volume entropy
of `X`.

This file formalizes the question asking whether for every `ε > 0` there exists `δ > 0` such
that for every measurable subset `C` of `S` whose complement has spherical measure less than `δ`,
one has `h(C) > h(S) - ε`.
-/

namespace OMA.S_mo_172577

/-- A smooth (`C^∞`) `n`-dimensional atlas (without boundary) on a topological space `M`. -/
structure SmoothAtlas (n : ℕ) (M : Type) [TopologicalSpace M] where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph M (Fin n → ℝ)
  covers : ∀ p : M, ∃ i : Idx, p ∈ (chart i).source
  smooth_transition : ∀ i j : Idx,
    ContDiffOn ℝ (⊤ : ℕ∞) ((chart j) ∘ (chart i).symm)
      ((chart i).symm ⁻¹' (chart j).source ∩ (chart i).target)

/-- A smooth Riemannian metric on `(M, A)`, given in each chart by a smoothly varying symmetric
positive-definite bilinear form transforming by pullback under chart transitions. -/
structure RiemannianMetric {n : ℕ} {M : Type} [TopologicalSpace M] (A : SmoothAtlas n M) where
  val : A.Idx → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  symm : ∀ (i : A.Idx) (x u v : Fin n → ℝ),
    x ∈ (A.chart i).target → val i x u v = val i x v u
  add_left : ∀ (i : A.Idx) (x u₁ u₂ v : Fin n → ℝ),
    x ∈ (A.chart i).target → val i x (u₁ + u₂) v = val i x u₁ v + val i x u₂ v
  smul_left : ∀ (i : A.Idx) (x : Fin n → ℝ) (c : ℝ) (u v : Fin n → ℝ),
    x ∈ (A.chart i).target → val i x (c • u) v = c * val i x u v
  pos_def : ∀ (i : A.Idx) (x u : Fin n → ℝ),
    x ∈ (A.chart i).target → u ≠ 0 → 0 < val i x u u
  smooth : ∀ (i : A.Idx) (a b : Fin n),
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => val i x (Pi.single a 1) (Pi.single b 1)) (A.chart i).target
  compat : ∀ (i j : A.Idx) (p : M) (u v : Fin n → ℝ),
    p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    val i (A.chart i p) u v =
      val j (A.chart j p)
        (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) (A.chart i p) u)
        (fderiv ℝ ((A.chart j) ∘ (A.chart i).symm) (A.chart i p) v)

/-- Coordinate matrix `g_{ab}(x)` of a Riemannian metric in chart `i`. -/
noncomputable def metricMat {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) (i : A.Idx) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun a b => g.val i x (Pi.single a 1) (Pi.single b 1))

/-- Coordinate partial derivative `∂_c g_{ab}(x)` in chart `i`. -/
noncomputable def partialMetric {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) (i : A.Idx) (c a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun y => g.val i y (Pi.single a 1) (Pi.single b 1)) x (Pi.single c 1)

/-- Levi-Civita Christoffel symbols `Γ^k_{ab}(x)` in chart `i`. -/
noncomputable def christoffel {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) (i : A.Idx) (k a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (metricMat g i x)⁻¹ k l *
    (partialMetric g i a b l x + partialMetric g i b a l x - partialMetric g i l a b x)

/-- Riemann curvature components `R^k_{cab}(x)` of `(∇_a ∇_b - ∇_b ∇_a) ∂_c` in chart `i`. -/
noncomputable def riemannCoeff {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) (i : A.Idx) (k c a b : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (christoffel g i k b c) x (Pi.single a 1) -
    fderiv ℝ (christoffel g i k a c) x (Pi.single b 1) +
    ∑ m : Fin n,
      (christoffel g i k a m x * christoffel g i m b c x -
        christoffel g i k b m x * christoffel g i m a c x)

/-- Numerator `g(R(u, v) v, u)` of the sectional curvature of `span(u, v)` at `x` in chart `i`. -/
noncomputable def sectionalNum {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) (i : A.Idx) (x u v : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ k : Fin n,
    u a * v b * v c * u d * metricMat g i x k d * riemannCoeff g i k c a b x

/-- Strictly negative sectional curvature on every nondegenerate tangent `2`-plane. -/
def HasNegSectionalCurvature {n : ℕ} {M : Type} [TopologicalSpace M] {A : SmoothAtlas n M}
    (g : RiemannianMetric A) : Prop :=
  ∀ (i : A.Idx) (x : Fin n → ℝ), x ∈ (A.chart i).target →
    ∀ u v : Fin n → ℝ,
      0 < g.val i x u u * g.val i x v v - g.val i x u v ^ 2 →
      sectionalNum g i x u v < 0

/-- A smooth Riemannian covering map `p : (X, gX) → (M, gM)`. -/
def IsRiemannianCover {n : ℕ} {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    {AX : SmoothAtlas n X} {AM : SmoothAtlas n M}
    (gX : RiemannianMetric AX) (gM : RiemannianMetric AM) (p : X → M) : Prop :=
  IsCoveringMap p ∧
    ∀ (x : X) (i : AX.Idx) (j : AM.Idx),
      x ∈ (AX.chart i).source → p x ∈ (AM.chart j).source →
      ContDiffAt ℝ (⊤ : ℕ∞) ((AM.chart j) ∘ p ∘ (AX.chart i).symm) (AX.chart i x) ∧
      ∀ u v : Fin n → ℝ,
        gX.val i (AX.chart i x) u v =
          gM.val j (AM.chart j (p x))
            (fderiv ℝ ((AM.chart j) ∘ p ∘ (AX.chart i).symm) (AX.chart i x) u)
            (fderiv ℝ ((AM.chart j) ∘ p ∘ (AX.chart i).symm) (AX.chart i x) v)

/-- A geodesic `γ : ℝ → X` of `(X, g)`. -/
def IsGeodesic {n : ℕ} {X : Type} [TopologicalSpace X] {A : SmoothAtlas n X}
    (g : RiemannianMetric A) (γ : ℝ → X) : Prop :=
  Continuous γ ∧
    ∀ (t : ℝ) (i : A.Idx), γ t ∈ (A.chart i).source →
      ContDiffAt ℝ (2 : ℕ∞) ((A.chart i) ∘ γ) t ∧
      ∀ k : Fin n,
        deriv (deriv (fun s => A.chart i (γ s) k)) t +
          ∑ a : Fin n, ∑ b : Fin n,
            christoffel g i k a b (A.chart i (γ t)) *
              deriv (fun s => A.chart i (γ s) a) t *
              deriv (fun s => A.chart i (γ s) b) t = 0

/-- The Riemannian exponential map `exp₀ : T_{x₀} X → X` in the tangent coordinates of chart `i₀`
at `x₀`. -/
def IsExpMap {n : ℕ} {X : Type} [TopologicalSpace X] {A : SmoothAtlas n X}
    (g : RiemannianMetric A) (x₀ : X) (i₀ : A.Idx) (exp₀ : (Fin n → ℝ) → X) : Prop :=
  Continuous exp₀ ∧ exp₀ 0 = x₀ ∧
    ∀ v : Fin n → ℝ,
      IsGeodesic g (fun t : ℝ => exp₀ (t • v)) ∧
      HasDerivAt (fun t : ℝ => A.chart i₀ (exp₀ (t • v))) v 0

/-- The Riemannian volume measure on `(X, g)`, integrating `√(det g)` in every chart. -/
def IsRiemannianVolume {n : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {A : SmoothAtlas n X} (g : RiemannianMetric A) (vol : MeasureTheory.Measure X) : Prop :=
  ∀ (i : A.Idx) (E : Set X), MeasurableSet E → E ⊆ (A.chart i).source →
    vol E = ∫⁻ y in (A.chart i) '' E,
      ENNReal.ofReal (Real.sqrt ((metricMat g i y).det)) ∂MeasureTheory.volume

/-- The unit sphere `S = {v ∈ T_{x₀} X | g_{x₀}(v, v) = 1}` in chart `i₀`. -/
def unitSphere {n : ℕ} {X : Type} [TopologicalSpace X] {A : SmoothAtlas n X}
    (g : RiemannianMetric A) (i₀ : A.Idx) (x₀ : X) : Set (Fin n → ℝ) :=
  {v | g.val i₀ (A.chart i₀ x₀) v v = 1}

/-- The induced Riemannian `(n - 1)`-dimensional spherical measure on the unit sphere `S`
in `(T_{x₀} X, g_{x₀})`. -/
noncomputable def sphereMeasure {n : ℕ} {X : Type} [TopologicalSpace X] {A : SmoothAtlas n X}
    (g : RiemannianMetric A) (i₀ : A.Idx) (x₀ : X) (E : Set (Fin n → ℝ)) : ENNReal :=
  ENNReal.ofReal ((n : ℝ) * Real.sqrt ((metricMat g i₀ (A.chart i₀ x₀)).det)) *
    MeasureTheory.volume
      {w : Fin n → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) 1,
        ∃ v ∈ E ∩ unitSphere g i₀ x₀, w = t • v}

/-- The truncated cone `[0, R] · C = {t v ∈ T_{x₀} X | t ∈ [0, R], v ∈ C}`. -/
def radialCone {n : ℕ} (R : ℝ) (C : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) R, ∃ v ∈ C, w = t • v}

/-- The volume entropy `h(C) = lim_{R → +∞} (1 / R) log vol(exp([0, R] · C))`. -/
def HasVolumeEntropy {n : ℕ} {X : Type} [MeasurableSpace X] (vol : MeasureTheory.Measure X)
    (exp₀ : (Fin n → ℝ) → X) (C : Set (Fin n → ℝ)) (h : ℝ) : Prop :=
  (∀ᶠ R : ℝ in Filter.atTop,
    vol (exp₀ '' radialCone R C) ≠ 0 ∧ vol (exp₀ '' radialCone R C) ≠ ⊤) ∧
    Filter.Tendsto
      (fun R : ℝ => Real.log ((vol (exp₀ '' radialCone R C)).toReal) / R)
      Filter.atTop (nhds h)

/-- Lower-semicontinuity question for the directional volume entropy `h(C)` as `C ⊆ S` approaches
full spherical measure on the universal cover of a closed negatively curved manifold. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      (AM : SmoothAtlas n M) (gM : RiemannianMetric AM),
      HasNegSectionalCurvature gM →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X]
      [ConnectedSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
      (AX : SmoothAtlas n X) (gX : RiemannianMetric AX) (p : X → M),
      IsRiemannianCover gX gM p →
    ∀ (vol : MeasureTheory.Measure X), IsRiemannianVolume gX vol →
    ∀ (x₀ : X) (i₀ : AX.Idx), x₀ ∈ (AX.chart i₀).source →
    ∀ (exp₀ : (Fin n → ℝ) → X), IsExpMap gX x₀ i₀ exp₀ →
    ∀ (hS : ℝ), HasVolumeEntropy vol exp₀ (unitSphere gX i₀ x₀) hS →
    ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ C : Set (Fin n → ℝ), C ⊆ unitSphere gX i₀ x₀ → MeasurableSet C →
        sphereMeasure gX i₀ x₀ (unitSphere gX i₀ x₀ \ C) < ENNReal.ofReal δ →
        ∀ hC : ℝ, HasVolumeEntropy vol exp₀ C hC →
        hS - ε < hC := by
  sorry

end OMA.S_mo_172577
