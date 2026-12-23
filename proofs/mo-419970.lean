import OMAStatements.S_mo_419970
import Mathlib

/-!
Mathlib has the infinitude of primes congruent to 1 modulo any nonzero modulus (via cyclotomic
polynomials); apply it with modulus p ^ k, which is nonzero since p is prime.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  exact Nat.exists_prime_gt_modEq_one n (pow_ne_zero k hp.ne_zero)
