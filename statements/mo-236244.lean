import Mathlib

/-!
# How to Taylor series expand at the prime at infinity

Source: https://mathoverflow.net/questions/236244

At the Archimedean place, an arbitrary integer base greater than one
gives a convergent expansion of a rational as its integer part plus
a series in negative powers of the base. Truncation after (N) digits
underestimates the rational by at most the (N)-th negative power.
-/

namespace OMA.S_mo_236244

open scoped BigOperators

theorem main : ∀ (q : ℚ) (b : ℕ) [NeZero b], 1 < b →
    let x : ℝ := q
    let d : ℕ → Fin b := Real.digits (Int.fract x) b
    HasSum (fun n => Real.ofDigitsTerm d n) (x - ⌊x⌋) ∧
    ∀ N : ℕ,
      let a : ℝ := ⌊x⌋ + ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n
      a ≤ x ∧ x - a ≤ ((b : ℝ)⁻¹) ^ N := by
  sorry

end OMA.S_mo_236244
