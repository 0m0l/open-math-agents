import Mathlib

/-!
# On Colding-Minicozzi limit lamination theorem

Source: https://mathoverflow.net/questions/338852
Credit: @bufoproover

Does the conclusion of the Colding-Minicozzi limit lamination theorem stated in
the question still hold for disks minimal with respect to varying metrics?
Let the embedded disks Σᵢ have interiors in the Euclidean balls B_{Rᵢ}(0)
and boundaries in their spheres, with Rᵢ tending to infinity. Suppose that
each Σᵢ is minimal for a smooth Riemannian metric gᵢ on B_{Rᵢ}(0), that gᵢ
tends to the Euclidean metric in C^∞ locally, and that the supremum of |A|²
on B₁(0) intersected with Σᵢ tends to infinity. The affirmative statement is
that there are a subsequence, a single rotation of ℝ³, and a Lipschitz curve
S : ℝ → ℝ³ in the rotated coordinates such that, off the image of S, the
rotated subsequence converges in C^α to the full foliation by planes x₃ = t,
for every real 0 < α < 1.

Sequences are indexed by ℕ starting at zero, and a subsequence is specified by a
strictly increasing index map. A disk is parametrized by a smooth injective
immersion of the closed Euclidean unit disk, with the unit circle parametrizing
its boundary. The matrix entries of each metric are used only on its open
ball. Local smooth convergence means uniform convergence on every compact
set, eventually contained in all the balls, of the entries and their
derivatives of every order. Minimality means vanishing induced trace of the
second fundamental form, and |A|² uses gᵢ on normal vectors and the induced
metric on tangent vectors. The curvature supremum is taken in the extended
nonnegative reals over interior points in B₁(0); the boundary is outside
B₁(0) for all sufficiently large i.

For convergence off the curve, each point of its complement has an open
coordinate box there. On that box the local lamination parametrizations for
the subsequence converge to the identity in the uniform norm and the
α-Hölder seminorm of their differences. The preimages of the surfaces in
these parametrizations are unions of horizontal slices, and the sets of slice
heights become arbitrarily dense in the full height interval of the box.
-/

namespace OMA.S_mo_338852

open Filter
open scoped BigOperators Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev MetricMatrix := Matrix (Fin 3) (Fin 3) ℝ

abbrev OpenDisk : Set Plane := Metric.ball 0 1
abbrev ClosedDisk : Set Plane := Metric.closedBall 0 1

def EmbeddedDiskIn (f : Plane → Space) (R : ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n f ClosedDisk) ∧
  Set.InjOn f ClosedDisk ∧
  (∀ u ∈ ClosedDisk, Function.Injective (fderivWithin ℝ f ClosedDisk u)) ∧
  Set.MapsTo f OpenDisk (Metric.ball 0 R) ∧
  Set.MapsTo f (Metric.sphere 0 1) (Metric.sphere 0 R)

def SmoothMetricOn (g : Space → MetricMatrix) (U : Set Space) : Prop :=
  (∀ x ∈ U, (g x).PosDef) ∧
  ∀ (a b : Fin 3) (n : ℕ), ContDiffOn ℝ n (fun x => g x a b) U

def ConvergesLocallySmoothlyToEuclidean (g : ℕ → Space → MetricMatrix) : Prop :=
  ∀ K : Set Space, IsCompact K → ∀ (a b : Fin 3) (n : ℕ),
    TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ n (fun x => g i x a b))
      (iteratedFDeriv ℝ n (fun _ : Space => (1 : MetricMatrix) a b))
      atTop K

noncomputable def metricPair (G : MetricMatrix) (v w : Space) : ℝ :=
  Matrix.toBilin' G (fun a => v a) (fun b => w b)

noncomputable def christoffel (g : Space → MetricMatrix)
    (x : Space) (c a b : Fin 3) : ℝ :=
  let D := fun (k i j : Fin 3) =>
    (fderiv ℝ (fun y => g y i j) x) (EuclideanSpace.single k 1)
  (1 / 2 : ℝ) * ∑ k : Fin 3,
    ((g x)⁻¹) c k * (D a b k + D b a k - D k a b)

noncomputable def tangent (f : Plane → Space) (u : Plane) (a : Fin 2) : Space :=
  (fderiv ℝ f u) (EuclideanSpace.single a 1)

noncomputable def inducedMetric (g : Space → MetricMatrix)
    (f : Plane → Space) (u : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun a b => metricPair (g (f u)) (tangent f u a) (tangent f u b))

noncomputable def secondFundamental (g : Space → MetricMatrix)
    (f : Plane → Space) (u : Plane) (a b : Fin 2) : Space :=
  let W : Space :=
    (fderiv ℝ (fun v => tangent f v b) u) (EuclideanSpace.single a 1) +
      WithLp.toLp 2 (fun c : Fin 3 =>
        ∑ k : Fin 3, ∑ l : Fin 3,
          christoffel g (f u) c k l * tangent f u a k * tangent f u b l)
  let H := (inducedMetric g f u)⁻¹
  W - ∑ k : Fin 2,
    (∑ l : Fin 2, H k l * metricPair (g (f u)) (tangent f u l) W) • tangent f u k

def MinimalDisk (g : Space → MetricMatrix) (f : Plane → Space) : Prop :=
  ∀ u ∈ OpenDisk,
    (∑ a : Fin 2, ∑ b : Fin 2,
      ((inducedMetric g f u)⁻¹) a b • secondFundamental g f u a b) = 0

noncomputable def curvatureSq (g : Space → MetricMatrix)
    (f : Plane → Space) (u : Plane) : ℝ :=
  let H := (inducedMetric g f u)⁻¹
  let A := secondFundamental g f u
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    H a c * H b d * metricPair (g (f u)) (A a b) (A c d)

noncomputable def unitBallCurvatureSup (g : Space → MetricMatrix)
    (f : Plane → Space) : ENNReal :=
  sSup ((fun u => ENNReal.ofReal (curvatureSq g f u)) ''
    {u : Plane | u ∈ OpenDisk ∧ f u ∈ Metric.ball 0 1})

noncomputable def rotate (Q : MetricMatrix) (x : Space) : Space :=
  WithLp.toLp 2 (Q.mulVec (fun a => x a))

def ConvergesToHorizontalFoliationOff
    (surfaces : ℕ → Set Space) (S : Set Space) (α : NNReal) : Prop :=
  ∀ p : Space, p ∉ S → ∃ r : ℝ, 0 < r ∧
    let U : Set Space := {x | ∀ a : Fin 3, dist (x a) (p a) < r}
    let I : Set ℝ := Metric.ball (p 2) r
    U ⊆ Sᶜ ∧
    ∃ (e : ℕ → Space → Space) (heights : ℕ → Set ℝ),
      (∀ᶠ j in atTop,
        Topology.IsOpenEmbedding (fun x : U => e j x.1) ∧
        Set.MapsTo (e j) U Sᶜ ∧ heights j ⊆ I ∧
        (∀ x ∈ U, e j x ∈ surfaces j ↔ x 2 ∈ heights j)) ∧
      TendstoUniformlyOn e id atTop U ∧
      (∀ ε : NNReal, 0 < ε → ∀ᶠ j in atTop,
        HolderOnWith ε α (fun x => e j x - x) U) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ I, ∃ s ∈ heights j, dist t s < ε)

theorem main :
    ∀ (R : ℕ → ℝ) (f : ℕ → Plane → Space) (g : ℕ → Space → MetricMatrix),
      Tendsto R atTop atTop →
      (∀ i, EmbeddedDiskIn (f i) (R i)) →
      (∀ i, SmoothMetricOn (g i) (Metric.ball 0 (R i))) →
      (∀ i, MinimalDisk (g i) (f i)) →
      ConvergesLocallySmoothlyToEuclidean g →
      Tendsto (fun i => unitBallCurvatureSup (g i) (f i)) atTop (𝓝 ⊤) →
      ∃ (j : ℕ → ℕ) (Q : MetricMatrix) (S : ℝ → Space) (L : NNReal),
        StrictMono j ∧ Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ Q.det = 1 ∧
        LipschitzWith L S ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          ConvergesToHorizontalFoliationOff
            (fun k => rotate Q '' (f (j k) '' ClosedDisk))
            (Set.range S) (Real.toNNReal α) := by
  sorry

end OMA.S_mo_338852
