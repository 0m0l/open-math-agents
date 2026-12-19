import Mathlib

namespace OMA.S_mo_191665

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold Matrix NNReal

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev Model (n : ℕ) := modelWithCornersSelf ℝ (Coordinates n)

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Representatives of a function, its differential, and its covariant Hessian. -/
structure Jet (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] where
  value : M → ℝ
  differential (x : M) : TangentSpace (Model n) x →L[ℝ] ℝ
  hessian (x : M) : TangentSpace (Model n) x →L[ℝ] TangentSpace (Model n) x →L[ℝ] ℝ

noncomputable def coordinateVector (x : M) (y : Coordinates n) (i : Fin n) :
    TangentSpace (Model n) ((extChartAt (Model n) x).symm y) :=
  mfderiv (Model n) (Model n) (extChartAt (Model n) x).symm y (EuclideanSpace.single i 1)

noncomputable def partialDerivative (f : Coordinates n → ℝ) (i : Fin n) (y : Coordinates n) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

noncomputable def chartDifferential (J : Jet n M) (x : M) (i : Fin n) (y : Coordinates n) : ℝ :=
  J.differential ((extChartAt (Model n) x).symm y) (coordinateVector x y i)

noncomputable def chartHessian (J : Jet n M) (x : M) (i j : Fin n) (y : Coordinates n) : ℝ :=
  J.hessian ((extChartAt (Model n) x).symm y) (coordinateVector x y i) (coordinateVector x y j)

variable [g : RiemannianBundle (fun x : M ↦ TangentSpace (Model n) x)]

noncomputable def chartMetric (x : M) (y : Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ g.g.inner ((extChartAt (Model n) x).symm y)
    (coordinateVector x y i) (coordinateVector x y j)

noncomputable def christoffel (x : M) (k i j : Fin n) (y : Coordinates n) : ℝ :=
  (1 / 2) * ∑ l : Fin n, ((chartMetric x y)⁻¹) k l *
    (partialDerivative (fun z ↦ chartMetric x z j l) i y +
     partialDerivative (fun z ↦ chartMetric x z i l) j y -
     partialDerivative (fun z ↦ chartMetric x z i j) l y)

noncomputable def chartSecondPartial
    (J : Jet n M) (x : M) (i j : Fin n) (y : Coordinates n) : ℝ :=
  chartHessian J x i j y + ∑ k : Fin n, christoffel x k i j y * chartDifferential J x k y

def IsWeakPartial (U : Set (Coordinates n)) (i : Fin n) (f df : Coordinates n → ℝ) : Prop :=
  LocallyIntegrableOn f U volume ∧ LocallyIntegrableOn df U volume ∧
  ∀ φ : Coordinates n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ y in U, f y * partialDerivative φ i y ∂volume) =
      -(∫ y in U, df y * φ y ∂volume)

def IsWeakJet (J : Jet n M) : Prop :=
  ∀ x : M,
    let e := extChartAt (Model n) x
    ∀ i : Fin n,
      IsWeakPartial e.target i (J.value ∘ e.symm) (chartDifferential J x i) ∧
      ∀ j : Fin n,
        IsWeakPartial e.target i (chartDifferential J x j) (chartSecondPartial J x i j)

def IsClassicalJet (J : Jet n M) : Prop :=
  ContMDiff (Model n) (modelWithCornersSelf ℝ ℝ) 2 J.value ∧
  ∀ (x : M) (y : Coordinates n), y ∈ (extChartAt (Model n) x).target →
    ∀ i : Fin n,
      chartDifferential J x i y =
        partialDerivative (J.value ∘ (extChartAt (Model n) x).symm) i y ∧
      ∀ j : Fin n,
        chartSecondPartial J x i j y = partialDerivative (chartDifferential J x j) i y

noncomputable def covectorNorm (x : M) (a : TangentSpace (Model n) x →L[ℝ] ℝ) : ℝ :=
  sSup {r | ∃ v, g.g.inner x v v ≤ 1 ∧ r = |a v|}

noncomputable def hessianNorm (x : M)
    (A : TangentSpace (Model n) x →L[ℝ] TangentSpace (Model n) x →L[ℝ] ℝ) : ℝ :=
  sSup {r | ∃ v w, g.g.inner x v v ≤ 1 ∧ g.g.inner x w w ≤ 1 ∧ r = |A v w|}

def IsBoundedC2 (J : Jet n M) : Prop :=
  IsClassicalJet J ∧ ∃ C : ℝ, ∀ x : M,
    |J.value x| ≤ C ∧ covectorNorm x (J.differential x) ≤ C ∧
      hessianNorm x (J.hessian x) ≤ C

variable [MeasurableSpace M]

def IsRiemannianVolume (μ : Measure M) : Prop :=
  ∀ x : M,
    let e := extChartAt (Model n) x
    Measure.map e (μ.restrict e.source) =
      ((volume : Measure (Coordinates n)).restrict e.target).withDensity
        (fun y ↦ ENNReal.ofReal (Real.sqrt (chartMetric x y).det))

def InSobolev (p : ℝ≥0∞) (μ : Measure M) (J : Jet n M) : Prop :=
  IsWeakJet J ∧ MemLp J.value p μ ∧
    MemLp (fun x ↦ covectorNorm x (J.differential x)) p μ ∧
    MemLp (fun x ↦ hessianNorm x (J.hessian x)) p μ

noncomputable def sobolevDistance (p : ℝ≥0∞) (μ : Measure M) (J K : Jet n M) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ J.value x - K.value x) p μ +
  eLpNorm (fun x ↦ covectorNorm x (J.differential x - K.differential x)) p μ +
  eLpNorm (fun x ↦ hessianNorm x (J.hessian x - K.hessian x)) p μ

end

/--
Source https://mathoverflow.net/questions/191665, asked by Matthias Ludewig.

On every complete Riemannian manifold, is each real-valued second-order Sobolev function
approximable in the second-order Sobolev norm by twice continuously differentiable
Sobolev functions with uniformly bounded values, differentials, and covariant Hessians?

The phrase complete Riemannian manifold uses smooth, finite-dimensional, second-countable
Hausdorff manifolds without boundary and completeness for the Riemannian length distance.
The extended metric permits
disconnected manifolds, with infinite distances between components. The Borel measure is
Riemannian volume, specified in coordinates by the square root of the metric determinant.
The finite exponent range is the one used in the sentence about compactly supported smooth
functions being dense for bounded curvature and is explicit in the opening mathematical
paragraph of the linked follow-up https://mathoverflow.net/questions/191706.

The sentence defining the uniformly bounded derivatives refers to the intrinsic first
differential and Levi-Civita Hessian. The weak derivatives are represented by distributional
coordinate partials with the Christoffel correction. The Sobolev distance sums the three
Lp distances. The operator norm on each tensor fiber gives the same topology and uniform
boundedness as the Hilbert-Schmidt norm in each fixed dimension. Representatives are used
throughout, with differences of Sobolev norm zero identified by the approximation criterion.

Numerical controls compared the Euclidean Hessian of x ↦ x² against centered differences
at x = -2, 0, 3, and the unit angular Hessian of the height function on the cylinder
with squared circle radius exp(-2t) against -1 at t = 0, 1, 2. The p = 2 test
uses a line times three circles of radii exp(-t), b(t) = exp(-3t + sin(exp(5t))),
and c(t) = exp(-3t + cos(exp(5t))). With volume density w = exp(-t) b c, at
t = 1, 2, 3 the squared Sobolev density of the cosine in the first angle,
averaged over the angles, is at most 2.5 exp(sqrt(2) - 3t), and w times the sum of the
squares of the logarithmic derivatives of b and c is at least 4 exp(3t).

Not stated here: the bounded-curvature compact-support density result, which is background
for the question about dropping the curvature assumption.
-/
theorem main :
    ∀ (n : ℕ) (M : Type*) [EMetricSpace M] [SecondCountableTopology M]
      [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (Model n) x)]
      [IsContMDiffRiemannianBundle (Model n) ∞ (Coordinates n)
        (fun x : M ↦ TangentSpace (Model n) x)]
      [IsRiemannianManifold (Model n) M] [CompleteSpace M]
      [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) (_ : IsRiemannianVolume (n := n) μ)
      (p : ℝ≥0∞) (_ : 1 ≤ p) (_ : p < ⊤),
    ∀ J : Jet n M, InSobolev p μ J →
      ∀ ε : ℝ≥0, 0 < ε → ∃ K : Jet n M, IsBoundedC2 K ∧ InSobolev p μ K ∧
        sobolevDistance p μ J K < (ε : ℝ≥0∞) := by
  sorry

end OMA.S_mo_191665
