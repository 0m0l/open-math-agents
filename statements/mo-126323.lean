import Mathlib

/-!
# Showing a singular integral operator takes Hölder continuous functions to Hölder continuous functions of the same order

Source: https://mathoverflow.net/questions/126323
Asked by marcpal.
Credit: @evnsnclr
-/

namespace OMA.S_mo_126323

open Filter MeasureTheory
open scoped BigOperators NNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The coordinate partial derivative in the direction of the standard unit vector. -/
noncomputable def coordinateDerivative {n : ℕ} (j : Fin n) (g : Space n → ℝ) (z : Space n) : ℝ :=
  fderiv ℝ g z (EuclideanSpace.single j 1)

/-- Coordinate i of the kernel at every nonzero argument. -/
noncomputable def kernelComponent {n : ℕ} (i : Fin n) (z : Space n) : ℝ :=
  z i / ‖z‖ ^ n

/-- The cutoff integral defining the principal value. -/
noncomputable def truncatedIntegral {n : ℕ} (i j : Fin n)
    (Y : Space n → Space n) (f : Space n → ℝ) (x : Space n) (ε : ℝ) : ℝ :=
  ∫ y in {y : Space n | ε ≤ ‖x - y‖},
    (∑ k : Fin n,
      coordinateDerivative k (coordinateDerivative j (kernelComponent i)) (x - y) *
        ((Y x) k - (Y y) k)) *
      f y ∂volume

/--
https://mathoverflow.net/questions/126323, asked by marcpal.

The principal value in the question exists at each point and is globally Hölder
continuous of the same order as the compactly supported input and the derivative of Y.

* The opening sentence fixes two coordinate indices i and j in Euclidean space, and
  the integral repeats k. We use the Euclidean norm, standard coordinate directions,
  Lebesgue measure for dy, and sum over k. The Taylor expansion likewise uses a
  repeated coordinate index. The coordinate indices already force positive dimension.
* The displayed limit with exclusion radius ε is taken through positive radii.
  Thus the totalized value of the kernel at zero is immaterial to the integral.
* We use the classical Schauder convention 0 < γ < 1 for the stated
  C_c^γ class. The question's far-field estimate uses the Hölder power γ
  together with a first-order kernel difference, as in that range.
* The sentence describing the bounded γ-Hölder derivatives of Y is encoded by
  differentiability, a uniform operator-norm bound, and a global Hölder bound
  on the Fréchet derivative. The displayed term |Y(0)| is automatically
  finite since Y is Euclidean-valued. Hölder bounds use one constant on the
  whole space, as in the question's supremum over distinct points.

Not stated here: The particular Taylor remainder estimate is part of the attempted
proof. General theorems and textbook recommendations are additional requests.

Numerical control in dimension two used i = j = the first coordinate, Y the
identity, x = 0, and f(y) = y₁² max(1 − ‖y‖, 0). Finite differences of the kernel
followed by polar quadrature at radii 0.4, 0.2, and 0.1 agreed with the integrated
polar formula π(1/6 − ε²/2 + ε³/3) to within 2 × 10⁻⁶ at each radius.
-/
theorem main :
    ∀ {n : ℕ} (i j : Fin n) (γ : ℝ≥0), 0 < γ → γ < 1 →
      ∀ (Y : Space n → Space n) (f : Space n → ℝ),
        HasCompactSupport f →
        (∃ C : ℝ≥0, HolderWith C γ f) →
        Differentiable ℝ Y →
        (∃ M : ℝ, ∀ x, ‖fderiv ℝ Y x‖ ≤ M) →
        (∃ C : ℝ≥0, HolderWith C γ (fderiv ℝ Y)) →
        ∃ F : Space n → ℝ,
          (∀ x, Tendsto (truncatedIntegral i j Y f x) (𝓝[>] (0 : ℝ)) (𝓝 (F x))) ∧
          (∃ C : ℝ≥0, HolderWith C γ F) := by
  sorry

end OMA.S_mo_126323
