import Mathlib

/-!
# Counting orbits of integral matrices under an upper-right congruence subgroup

MathOverflow 186745: https://mathoverflow.net/questions/186745

For positive determinant `m` and level `N`, the question asks for the number of orbits of
`Γ⁰(N)` acting on all two-by-two integral matrices of determinant `m` by left multiplication.
The answer is the sum of the divisors of `m` times the product of `p^(e-1) * (p+1)`
over the exact prime powers `p^e` dividing `N`.

`gammaUpper` imposes the asker's upper-right congruence condition by reduction in `ZMod N`.
The Mathlib action on `FixedDetMatrix` is left matrix multiplication, and the type includes
matrices whose entries have a common factor. Positive determinants include the boundary case
`m = 1` as well as the determinants greater than one in the title.

The row Hermite normal form and the congruence subgroup index are standard ingredients.
See Stein, *Modular Forms: A Computational Approach*, the proof of the Hecke coset decomposition
(https://wstein.org/books/modform/modform/modular_symbols.html) and Chapter 6, Exercise 6.1
(https://wstein.org/books/modform/modform/dimension_formulas.html#exercises).
The MathOverflow post has no answer at the time of formalization, and the combined count was
not found in the sources consulted.
-/

namespace OMA.S_mo_186745

open Matrix.SpecialLinearGroup
open scoped BigOperators

/-- The subgroup of `SL₂(ℤ)` whose upper-right entry is divisible by the level. -/
def gammaUpper (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g | (g 0 1 : ZMod N) = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h := (Matrix.two_mul_expl a.1 b.1).2.1
    simp only [coe_mul, Set.mem_ofPred_eq] at *
    simp [h, ha, hb]
  inv_mem' {a} ha := by
    change (a 0 1 : ZMod N) = 0 at ha
    change (a⁻¹ 0 1 : ZMod N) = 0
    simp [SL2_inv_expl a, ha]

theorem main : ∀ (m N : ℕ), 0 < m → 0 < N →
    Nat.card (MulAction.orbitRel.Quotient (gammaUpper N)
      (FixedDetMatrix (Fin 2) ℤ (m : ℤ))) =
      (∑ d ∈ m.divisors, d) *
        ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1) := by
  sorry

end OMA.S_mo_186745
