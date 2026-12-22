import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic

/-!
# Symmetric functions and regularity (II)

Source: https://mathoverflow.net/questions/61795
Credit: @samuelkahessay

The sharpness question ("and not more?") for integer differentiability orders.
Use the elementary symmetric functions in reverse order, via the coefficients
of the monic polynomial with the given roots. For every integer s above r/n
there is a symmetric C^r function with no C^s extension in these coordinates,
even locally at the origin. This addresses optimality, not existence at r/n.
-/

namespace OMA.S_mo_61795

open Polynomial Filter
noncomputable section

def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

def elementary {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (n - i.val) * (rootPoly x).coeff i.val

theorem main :
    ∀ n r s : ℕ, 2 ≤ n → r < n * s →
      ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ r f ∧
        (∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) ∧
        ¬ ∃ F : (Fin n → ℝ) → ℝ, ContDiffAt ℝ s F 0 ∧
          ∀ᶠ x in nhds (0 : Fin n → ℝ), f x = F (elementary x) := by
  sorry

end
end OMA.S_mo_61795
