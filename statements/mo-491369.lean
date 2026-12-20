import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A shared large partial quotient of eight rescalings of ζ(3)/log π

Source: https://mathoverflow.net/questions/491369
Credit: @sturdy4days

The numerical core of the question is the common partial quotient and the stated
relations between the convergents just before it. The source uses zero-based
indices and stops at the first occurrence of 113307. Its auxiliary quality check
for m = 6 uses absolute or relative tolerance 0.001. The requests for references
and interpretation in terms of modular forms are qualitative.
-/

namespace OMA.S_mo_491369

/-- The argument of the continued fraction, with ζ(3) written as its defining series. -/
noncomputable def argument (m : ℕ) : ℝ :=
  (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / Real.log Real.pi / (m : ℝ) ^ 2

/-- The integer part of the nth complete quotient. A terminated expansion has no next digit. -/
noncomputable def digit (m n : ℕ) : Option ℤ :=
  (GenContFract.IntFractPair.stream (argument m) n).map (·.b)

/-- The table of preceding convergent indices k(m) from the source. -/
def indexTable : List (ℕ × ℕ) :=
  [(1, 485), (2, 459), (3, 479), (5, 491), (6, 469), (10, 477), (15, 471), (30, 469)]

noncomputable def convergent (m k : ℕ) : ℚ := (argument m).convergent k

noncomputable def residual (m k : ℕ) : ℝ :=
  ((convergent m k).den : ℝ) * argument m - (convergent m k).num

/-- The eight shared digits and the specific scaling, additive, residual, quality
and determinant checks reported in the original post. -/
theorem main :
    (∀ m k, (m, k) ∈ indexTable →
      digit m (k + 1) = some 113307 ∧ ∀ j ≤ k, digit m j ≠ some 113307) ∧
    (convergent 1 485).num = 2 * (convergent 2 459).num ∧
    (convergent 2 459).den = 2 * (convergent 1 485).den ∧
    ((convergent 1 485).den : ℚ) + (convergent 6 469).den / 6 =
      2 * ((convergent 2 459).den / 2 : ℚ) ∧
    residual 1 485 * residual 30 469 = residual 3 479 * residual 10 477 ∧
    (∃ a : ℤ, digit 6 471 = some a ∧
      let C := 1 / (113307 * ((convergent 6 469).den : ℝ) ^ 2 *
        |argument 6 - (convergent 6 469 : ℝ)|)
      let T := 1 + (a : ℝ) / 113307
      |C - T| ≤ max 1 (max |C| |T|) / 1000) ∧
    ((convergent 15 471).den : ℤ) * (convergent 15 470).num -
      (convergent 15 471).num * (convergent 15 470).den = -1 := by
  sorry

end OMA.S_mo_491369
