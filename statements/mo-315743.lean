import Mathlib

/-!
# Ball inclusion for bounded vertices and Gaussian rows

Source: https://mathoverflow.net/questions/315743
Credit: @saphitv

We distinguish the ordinary hull in the sphere-sampling question from the
symmetric hull in the embedding comparison. Testing directions gives cap
coverage in the first case and an absolute inner-product bound in the second.
For points of norm at most R, containing a ball of radius t requires at least
exp(d t² / (2 R²)) / 2 points, even in the symmetric hull.

The sphere-sampling bounds use one cap and a finite net of caps; they apply
in particular to uniform sampling. For independent standard Gaussian rows,
the last assertion transfers any lower bound on the probability of containing
a ball to the normalized rows. With m polynomial in d and fixed error
probability, the normalization costs a factor of order √d in the radius.
This compares the two length scales in the question.
-/

namespace OMA.S_mo_315743

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def symHull {d m : ℕ} (v : Fin m → Space d) : Set (Space d) :=
  convexHull ℝ (Set.range v ∪ Set.range (fun i => -v i))

def ContainsBall {d m : ℕ} (v : Fin m → Space d) (t : ℝ) : Prop :=
  Metric.closedBall (0 : Space d) t ⊆ symHull v

noncomputable def unitRows {d m : ℕ} (v : Fin m → Space d) (i : Fin m) : Space d :=
  ‖v i‖⁻¹ • v i

open MeasureTheory ProbabilityTheory

/-- The ordinary convex hull used in the question about random points on a sphere. -/
def OrdinaryBall {d m : ℕ} (v : Fin m → Space d) (t : ℝ) : Prop :=
  Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ (Set.range v)

abbrev Shell (d : ℕ) (R : ℝ) := Metric.sphere (0 : Space d) R

noncomputable def sphereRows {d : ℕ} {R : ℝ} (ν : Measure (Shell d R)) (m : ℕ) :=
  Measure.pi (fun _ : Fin m => ν)

noncomputable def gaussianRows (d m : ℕ) :=
  Measure.pi (fun _ : Fin m => stdGaussian (Space d))

/-- The chance that one point misses the cap in direction u at threshold s. -/
noncomputable def miss {d : ℕ} {R : ℝ} (ν : Measure (Shell d R)) (u : Space d) (s : ℝ) : ℝ :=
  ν.real {z | inner ℝ (z : Space d) u < s}

noncomputable def normalCutoff (d m : ℕ) (δ : ℝ) :=
  Real.sqrt (2 * d * Real.log 2 + 4 * Real.log ((m : ℝ) / δ))

/-- Bounds for independent samples from any probability law on the sphere,
including its uniform law. A direction net supplies a finite lower bound. -/
def SphereEstimates : Prop :=
  ∀ (d m : ℕ) (R t : ℝ) (ν : Measure (Shell d R)) [IsProbabilityMeasure ν],
    0 < m → 0 < R → 0 ≤ t →
    let P := (sphereRows ν m).real {z | OrdinaryBall (fun i => (z i : Space d)) t}
    (∀ u : Space d, ‖u‖ = 1 → P ≤ 1 - (miss ν u t)^m) ∧
    (∀ (k : ℕ) (a : Fin k → Space d) (ε : ℝ), 0 ≤ ε →
      (∀ u : Space d, ‖u‖ = 1 → ∃ j, ‖a j - u‖ ≤ ε) →
      1 - ∑ j, (miss ν (a j) (t + R*ε))^m ≤ P)

/-- The direction distribution obtained by normalizing a standard Gaussian. -/
noncomputable def angularLaw (d : ℕ) : Measure (Space d) :=
  (stdGaussian (Space d)).map (fun x : Space d => ‖x‖⁻¹ • x)

/-- Gaussian directions have unit length almost surely and a rotation-invariant
law. Normalizing independent rows preserves independence. -/
def AngularSampling : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ᵐ x ∂angularLaw d, ‖x‖ = 1) ∧
    (∀ U : Space d ≃ₗᵢ[ℝ] Space d, (angularLaw d).map U = angularLaw d) ∧
    ∀ m : ℕ, (gaussianRows d m).map unitRows = Measure.pi (fun _ : Fin m => angularLaw d)

/-- The event transfer uses the same Gaussian sample before and after
normalization. An inradius estimate can therefore be transferred at a
specified loss in probability and a specified change of length scale. -/
def GaussianEstimate : Prop :=
  ∀ (d m : ℕ) (t δ : ℝ), 0 < d → 0 < m → 0 ≤ t → 0 < δ → δ < 1 →
    let R := normalCutoff d m δ
    0 < R ∧
    (gaussianRows d m).real {v | ContainsBall v t} - δ ≤
      (Measure.pi (fun _ : Fin m => angularLaw d)).real {v | ContainsBall v (t / R)}

theorem main :
    (∀ (d m : ℕ) (v : Fin m → Space d) (t : ℝ), 0 < m → 0 ≤ t →
      (OrdinaryBall v t ↔ ∀ x, ∃ i, t * ‖x‖ ≤ inner ℝ (v i) x) ∧
      (ContainsBall v t ↔ ∀ x, ∃ i, t * ‖x‖ ≤ |inner ℝ (v i) x|)) ∧
    (∀ (d m : ℕ) (v : Fin m → Space d) (R t : ℝ), 0 < m → 0 < R → 0 < t →
      (∀ i, ‖v i‖ ≤ R) → ContainsBall v t →
      Real.exp ((d : ℝ)*t^2 / (2*R^2)) ≤ 2*(m : ℝ)) ∧
    SphereEstimates ∧ GaussianEstimate ∧ AngularSampling := by
  sorry

end OMA.S_mo_315743
