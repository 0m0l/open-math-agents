import Mathlib

/-!
Source: https://mathoverflow.net/questions/440838
Credit: @Kay0k1

Affine completion with nilpotent defining ideal, in representative coordinates. Every compatible tower is represented by a unique ring element. Every multiplicative nonnegative real semivaluation kills the ideal. This computes the completion and support condition, not the Spa sheaf.
-/

namespace OMA.S_mo_440838

theorem main :
  ∀ (R : Type) [CommRing R] (I : Ideal R) (N : ℕ), I ^ N = ⊥ →
    (∀ x : ℕ → R, (∀ m n, m ≤ n → x n - x m ∈ I ^ m) →
      ∃! a : R, ∀ m, a - x m ∈ I ^ m) ∧
    (∀ v : R →*₀ ℝ, ∀ a ∈ I, v a = 0) := by
  sorry

end OMA.S_mo_440838
