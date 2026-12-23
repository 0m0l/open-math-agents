import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Square-root scale error in the Friedlander–Iwaniec prime sum
Source: https://mathoverflow.net/questions/435145
This states the exponent 3/8 + ε proposed by Will Sawin in the comments.
Friedlander and Iwaniec sum over positive a and b, counting each pair.
-/

open scoped BigOperators

namespace OMA.S_mo_435145

noncomputable def mangoldt (m : ℕ) : ℝ := by
  classical
  exact if ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k
    then Real.log (m.minFac : ℝ) else 0

noncomputable def weightedSum (x : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (⌊x⌋₊ + 1),
    ∑ b ∈ Finset.range (⌊x⌋₊ + 1),
      if 0 < a ∧ 0 < b ∧ ((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x
      then mangoldt (a ^ 2 + b ^ 4) else 0

noncomputable def kappa : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 4)

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ C X : ℝ, 0 < C ∧ 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
        |weightedSum x - (4 * kappa / Real.pi) * Real.rpow x (3 / 4)| ≤
          C * Real.rpow x (3 / 8 + ε) := by
  sorry

end OMA.S_mo_435145
