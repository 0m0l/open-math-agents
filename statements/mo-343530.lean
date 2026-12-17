import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped ContDiff

namespace OMA.S_mo_343530

/-!
# The principal symbol of Gaussian convolution

Source: https://mathoverflow.net/questions/343530

Scope: the first explicit question, “Does σₚ(B) exist?”, for the stated
translation-invariant Gaussian convolution. Use angular frequency and Schwartz
inputs. The symbol in the post is the normalized Gaussian below. For the
unnormalized convolution kernel given in the post, the symbol has the additional
factor √(2π). The assertion covers both normalizations.

At any specified finite order m, the principal symbol is the class of the full
symbol modulo symbols of order m−1. Zero is a representative precisely when
the full symbol belongs to the lower-order class. For these translation-invariant
symbols, the x-derivatives vanish and only the ξ-derivatives enter the estimates.
-/

noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

noncomputable def weight (x : ℝ) : ℝ := max 1 |x|

/-- Hörmander order for an x-independent symbol on R. The weight max(1, |ξ|) is
equivalent to the usual Japanese bracket, with constants at each real order. -/
def MultiplierOrder (m : ℝ) (a : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ξ : ℝ, |iteratedDeriv j a ξ| ≤ C * weight ξ ^ (m - j)

/-- The representative b determines the same principal class as a in order m. -/
def PrincipalRepresentative (m : ℝ) (a b : ℝ → ℝ) : Prop :=
  MultiplierOrder m a ∧ MultiplierOrder m b ∧
    MultiplierOrder (m - 1) (fun ξ => a ξ - b ξ)

theorem main : ∀ m : ℝ,
    PrincipalRepresentative m gaussian (fun _ => 0) ∧
    PrincipalRepresentative m (fun ξ => Real.sqrt (2 * Real.pi) * gaussian ξ)
      (fun _ => 0) := by
  sorry

end OMA.S_mo_343530
