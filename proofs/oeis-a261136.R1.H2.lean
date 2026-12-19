import OMAReductions.R_oeis_a261136_R1
import Mathlib

/-!
# A261136, R1.H2: only finitely many `k` have `prime(k) ≤ B`

`Nat.nth Nat.Prime j ≥ j + 2` (the `j`-th prime, counted from zero, exceeds its index by two),
so `prime(k) = Nat.nth Nat.Prime (k - 1) ≤ B` forces `k ≤ B + 1`.
-/

namespace A261136R1H2

theorem nth_prime_ge (j : ℕ) : j + 2 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero =>
    have h0 := Nat.nth_prime_zero_eq_two
    omega
  | succ j ih =>
    have hmono : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

end A261136R1H2

theorem OMA.solution : OMA.R_oeis_a261136_R1.H2 := by
  intro B
  apply (Set.finite_le_nat (B + 1)).subset
  intro k hk
  have h1 : Nat.nth Nat.Prime (k - 1) ≤ B := hk
  have h2 := A261136R1H2.nth_prime_ge (k - 1)
  show k ≤ B + 1
  omega
