import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A smooth subduction with split differential and a nonmanifold pullback

Source: David Roberts, https://mathoverflow.net/questions/98160 (CC BY-SA).
Credit: @NotAnonymous33

We answer the pullback question negatively, even imposing both
subduction and the pointwise split condition from the question.
Take the countable product of one smooth map F : ℂ × ℝ → ℝ.
These products carry their usual product Fréchet structures.
Smoothness of diagonal product maps is coordinatewise. A smooth
section gives plot lifting, and a right inverse of each block of
the derivative gives a continuous linear right inverse on the product.
The second map in the pullback is the point 0 → ℝ^ℕ. Its pullback
is the zero fiber with the subset diffeology. Plots there are exactly
the coordinatewise smooth plots taking values in the fiber.

Here is a test intrinsic to that diffeology. In a Fréchet manifold
any smooth curve through a point stays for a short time in a convex
chart around it. Every sufficiently short returning arc then has
a contraction fixing its endpoints. Use smoothTransition to run the
arc on the real line, and again to run straight-line contraction
inside the chart. This gives a smooth plot on ℝ², hence continuous
in each ambient coordinate. We refute even the existence of these
continuous contractions for arbitrarily short returns of one plot.
Thus pointwise split transversality does not suffice either.
-/

namespace OMA.S_mo_98160

open scoped ContDiff
open Set
noncomputable section

abbrev Block := ℂ × ℝ
abbrev Source := ℕ → Block

def fiber (F : Block → ℝ) : Set Source := {x | ∀ n, F (x n) = 0}

def contracts (F : Block → ℝ) (γ : ℝ → Source) (r : ℝ) : Prop :=
  ∃ H : ℝ × ℝ → Source, Continuous H ∧ (∀ p, H p ∈ fiber F) ∧
    (∀ s, H (0,s) = γ (r * Real.smoothTransition s)) ∧
    (∀ s, H (1,s) = γ 0) ∧ (∀ t : ℝ, H (t,0) = γ 0 ∧ H (t,1) = γ 0)

theorem main : ∃ (F : Block → ℝ) (S : ℝ → Block),
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ S ∧ Function.RightInverse S F ∧
    (∀ z, ∃ L : ℝ →L[ℝ] Block, Function.RightInverse L (fderiv ℝ F z)) ∧
    ∃ γ : ℝ → Source, (∀ n, ContDiff ℝ ∞ (fun s => γ s n)) ∧
      (∀ s, γ s ∈ fiber F) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ γ r = γ 0 ∧ ¬ contracts F γ r := by
  sorry

end
end OMA.S_mo_98160
