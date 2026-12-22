import Mathlib

/-!
# Growth of holomorphic solutions to a constant-coefficient equation

Source: https://mathoverflow.net/questions/146991

On an open convex domain in complex dimension two, the equation
`∂u/∂z₁ = f` can have a holomorphic solution even though a bounded,
square-integrable holomorphic right-hand side has no bounded or
square-integrable holomorphic solution. The example admits a solution
whose real part is exactly logarithmic and whose imaginary part is bounded.
The measure in the square-integrability condition is Lebesgue volume.
-/

namespace OMA.S_mo_146991

open Set MeasureTheory

def strip : Set ℂ := {z | 1 < z.re} ∩ {z | z.im ∈ Ioo (-1) 1}

def disk : Set ℂ := Metric.ball 0 1

def domain : Set (ℂ × ℂ) := strip ×ˢ disk

noncomputable def rhs (z : ℂ × ℂ) : ℂ := z.1⁻¹

def Solves (u : ℂ × ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ u domain ∧
    ∀ z ∈ domain, HasDerivAt (fun w : ℂ => u (w, z.2)) (rhs z) z.1

theorem main :
    IsOpen domain ∧ Convex ℝ domain ∧ domain.Nonempty ∧
    DifferentiableOn ℂ rhs domain ∧ (∀ z ∈ domain, ‖rhs z‖ ≤ 1) ∧
    IntegrableOn (fun z => ‖rhs z‖ ^ 2) domain ∧
    (∃ u, Solves u ∧
      ∀ z ∈ domain, (u z).re = Real.log ‖z.1‖ ∧ |(u z).im| ≤ Real.pi) ∧
    (∀ u, Solves u → ¬ IntegrableOn (fun z => ‖u z‖ ^ 2) domain) ∧
    (∀ u, Solves u → ∀ M : ℝ, ∃ z ∈ domain, M < ‖u z‖) := by
  sorry

end OMA.S_mo_146991
