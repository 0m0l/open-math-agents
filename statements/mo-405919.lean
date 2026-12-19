import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# Non-linear, hyperbolic, 2nd order system of PDEs

Source: https://mathoverflow.net/questions/405919
Credit: @Jingbei-Bai

We take the local Goursat problem at the intersection of the axes, with smooth
positive traces. Local uniqueness means uniqueness as a germ at the origin.
The variable-coefficient question allows any smooth positive coefficient near
the origin and includes the positive constants.
-/

namespace OMA.S_mo_405919

abbrev Point := ℝ × ℝ

def axisInterval (r : ℝ) : Set ℝ := Set.Ioo (-r) r

def square (r : ℝ) : Set Point := axisInterval r ×ˢ axisInterval r

noncomputable def dx (f : Point → ℝ) (z : Point) : ℝ := deriv (fun x => f (x, z.2)) z.1

noncomputable def dy (f : Point → ℝ) (z : Point) : ℝ := deriv (fun y => f (z.1, y)) z.2

/-- The positive classical solutions of the system on the open set under consideration. -/
def SolvesOn (K α β : Point → ℝ) (s : Set Point) : Prop :=
  ContDiffOn ℝ 2 α s ∧ ContDiffOn ℝ 2 β s ∧
    ∀ z ∈ s, 0 < α z ∧ 0 < β z ∧
      dy (fun w => dy α w / β w) z = K z * α z * β z ∧
      dx (fun w => dx β w / α w) z = -(K z * α z * β z)

open scoped ContDiff

def HasSmoothGoursatSolution (K : Point → ℝ) (a b : ℝ → ℝ)
    (r : ℝ) (α β : Point → ℝ) : Prop :=
  SolvesOn K α β (square r) ∧
    ContDiffOn ℝ ∞ α (square r) ∧ ContDiffOn ℝ ∞ β (square r) ∧
    (∀ x ∈ axisInterval r, α (x, 0) = a x) ∧
    (∀ y ∈ axisInterval r, β (0, y) = b y)

def NonPolynomialOn (f : Point → ℝ) (s : Set Point) : Prop :=
  ¬ ∃ P : MvPolynomial (Fin 2) ℝ, ∀ z ∈ s, f z = MvPolynomial.eval ![z.1, z.2] P

/-- Smooth positive Goursat data admit distinct solution germs. At positive constant
  coefficient there are also positive analytic solutions with both components non-polynomial. -/
theorem main :
    (∀ (K : Point → ℝ) (a b : ℝ → ℝ) (r : ℝ), 0 < r →
      ContDiffOn ℝ ∞ K (square r) → (∀ z ∈ square r, 0 < K z) →
      ContDiffOn ℝ ∞ a (axisInterval r) → ContDiffOn ℝ ∞ b (axisInterval r) →
      (∀ t ∈ axisInterval r, 0 < a t ∧ 0 < b t) →
      ∃ (h : ℝ) (α₁ β₁ α₂ β₂ : Point → ℝ), 0 < h ∧ h ≤ r ∧
        HasSmoothGoursatSolution K a b h α₁ β₁ ∧
        HasSmoothGoursatSolution K a b h α₂ β₂ ∧
        ¬ ∃ t : ℝ, 0 < t ∧ t ≤ h ∧
          Set.EqOn α₁ α₂ (square t) ∧ Set.EqOn β₁ β₂ (square t)) ∧
    (∀ k : ℝ, 0 < k →
      ∃ (h : ℝ) (α β : Point → ℝ), 0 < h ∧
        SolvesOn (fun _ => k) α β (square h) ∧
        AnalyticOnNhd ℝ α (square h) ∧ AnalyticOnNhd ℝ β (square h) ∧
        NonPolynomialOn α (square h) ∧ NonPolynomialOn β (square h)) := by
  sorry

end OMA.S_mo_405919
