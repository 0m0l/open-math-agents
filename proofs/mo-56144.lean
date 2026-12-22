import OMAStatements.S_mo_56144

/-!
# Proof for MO 56144

Applies Mathlib's Dirichlet theorem on primes in arithmetic progressions
(`Nat.forall_exists_prime_gt_and_eq_mod`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_56144.main := by
  intro q hq a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
