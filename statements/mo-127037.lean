import Mathlib

/-!
Source: https://mathoverflow.net/questions/127037
Credit: @Kay0k1

Two-puncture projective line model: compute degree zero and degree one of the Laurent polynomial de Rham complex in the dlog basis. The Euler differential has kernel the constants and image exactly residue zero, so the constant log subcomplex computes both groups. No general comparison theorem for singular divisors.
-/

open CategoryTheory

namespace OMA.S_mo_127037

theorem main : ∀ (a : ℤ →₀ ℂ),
    ((∀ k : ℤ, (k : ℂ) * a k = 0) ↔ ∀ k : ℤ, k ≠ 0 → a k = 0) ∧
    ((∃ b : ℤ →₀ ℂ, ∀ k : ℤ, (k : ℂ) * b k = a k) ↔ a 0 = 0) := by
  sorry

end OMA.S_mo_127037
