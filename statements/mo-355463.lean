import Mathlib

/-!
# Elementary questions about vanishing cycles and emerging cycles

Source https://mathoverflow.net/questions/355463, asked by Arrow.
Credit @evnsnclr.

Question 1 asks whether, for a fixed nonzero parameter of a proper smooth family
over an open Euclidean disk, specialization along the negative gradient of the
squared Euclidean norm gives homotopic maps for any two Riemannian metrics.

* The opening sentence supplies a finite-dimensional smooth manifold as the
  domain and an open ball of positive radius centered at zero as the target.
  The domain uses the usual Hausdorff, second countable, boundaryless manifold
  convention. Properness is relative to the open ball.
* The clause beginning i.e. expresses the singular-value condition as
  surjectivity of the differential over the punctured ball. In the sentence
  defining specialization, the punctured parameter set is the same punctured
  disk introduced in the opening paragraph.
* The sentence defining specialization by flowing along the negative gradient
  is taken to assert that the forward orbits from a generic fiber have limits
  in the special fiber. The specialization maps below are those limits, with
  continuity on the fibers as required for ordinary unbased homotopy. This
  retains the existence implicit in the question and discussed in its comments.
  Inward motion is specified by the gradient equation for the squared norm.

Not stated here: The surjectivity remark refers to a separate post.
Questions 2 and 3 ask about terminology, literature, and the roles of the cycles.

Controls used product cylinders with two angular coordinates θ and u, where u
is a unit vector in the plane. For f(x, θ, u) = x²u, finite differences of the
radial trajectory at time 10 agreed with the negative gradient velocity to
within 10⁻⁸ for radial metric coefficients 1 and 2. Both trajectories preserve
the angular coordinates and have the same endpoint at x = 0.

For a check of the convergence premise, set f = Fu on the cylinder
−1/2 < x < 1/2 and restrict to the disk of radius 0.09. For x > 0 use
F = exp(−1/x) (1 + b sin(θ − φ)), where φ = −1/x² and b = 2x/(4 + x⁶).
For x < 0 use F = exp(1/x), and set F = 0 at x = 0. On θ = φ, the finite
difference estimates of ∂θ(F²) and φ′ ∂x(F²) agreed within relative error
1.1 × 10⁻⁶ at x = 0.25, 0.3, and 0.4. At phases −2πk and −2πk − π
for k = 5, 20, and 100, the angular cosines agreed with 1 and −1 to within
10⁻¹² as the corresponding positive x values decreased toward zero.
-/

namespace OMA.S_mo_355463

open Filter
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
variable [IsManifold 𝓘(ℝ, E) ∞ X]

abbrev SmoothMetric (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] :=
  Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, E)) ∞ E
    (fun x : X ↦ TangentSpace (𝓘(ℝ, E)) x)

def IsNegativeGradientTrajectory (g : SmoothMetric (E := E) X)
    (h : X → ℝ) (x : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ ContinuousWithinAt γ (Set.Ici 0) 0 ∧
    ∀ s : ℝ, 0 < s →
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) γ s ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) (γ s),
          g.inner (γ s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s 1) v =
            -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ) h (γ s) v)

def IsSpecialization {n : ℕ} (f : X → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (g : SmoothMetric (E := E) X)
    (ψ : C({x : X // f x = t}, {x : X // f x = 0})) : Prop :=
  ∀ x : {x : X // f x = t}, ∃ γ : ℝ → X,
    IsNegativeGradientTrajectory g (fun y ↦ ‖f y‖ ^ 2) x.1 γ ∧
      Tendsto γ atTop (𝓝 (ψ x).1)

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
      (n : ℕ) (r : ℝ) (_ : 0 < r)
      (f : X → EuclideanSpace ℝ (Fin n))
      (hf : ∀ x, f x ∈ Metric.ball 0 r),
      IsProperMap (fun x ↦ (⟨f x, hf x⟩ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f →
      (∀ x, f x ≠ 0 →
        Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x)) →
      ∀ (t : EuclideanSpace ℝ (Fin n)), t ∈ Metric.ball 0 r → t ≠ 0 →
      ∀ (g₁ g₂ : SmoothMetric (E := E) X),
        ∃ ψ₁ ψ₂ : C({x : X // f x = t}, {x : X // f x = 0}),
          IsSpecialization f t g₁ ψ₁ ∧ IsSpecialization f t g₂ ψ₂ ∧
            ContinuousMap.Homotopic ψ₁ ψ₂ := by
  sorry

end OMA.S_mo_355463
