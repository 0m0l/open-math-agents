import Mathlib
/-! # Measuring the difference between p-adic and real versions of a rational
Source: https://mathoverflow.net/questions/76450

Normalize the denominator to be positive. Besides an exact integer-remainder
formula, the correction eventually vanishes for every nonintegral rational:
once p^k > |s| it is zero. Thus it does not detect equality of the real
number and its finite p-adic residue. The residue is specified by its
positive range and congruence.
-/
namespace OMA.S_mo_76450
 theorem main : ∀ (p k : ℕ) (s t r : ℤ), Nat.Prime p →
    ¬ (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t → 0 < t →
    0 < r → r ≤ (p : ℤ)^k → (p : ℤ)^k ∣ s - t*r →
    let u := (s - t*r) / (p : ℤ)^k
    let C := ⌈(((s : ℝ) / (t : ℝ) - (r : ℝ)) / ((p : ℝ)^k))⌉
    C = (u + (-u) % t) / t ∧
    (|s| < (p : ℤ)^k → ¬ t ∣ s → C = 0) := by sorry
end OMA.S_mo_76450
