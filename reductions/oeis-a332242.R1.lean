import OMAStatements.S_oeis_a332242
import Mathlib

/-! Reduction of A332242: the terms `k` with `k !` having exactly `k` nonzero decimal digits.

The entry lists `1, 48, 49, 53, 54, 57` and states that no other term is below `100000`. The
predicate is a plain computation (`Nat.digits`), so the range `1 ≤ k ≤ 60` is decidable outright and
is proved here in the kernel rather than assumed. What remains is the growth regime, split at
`10 ^ 4`:

* `H1` is the finite middle range `60 < k ≤ 10 ^ 4`: a computation on factorials with at most
  about `35660` decimal digits, cheap for a machine but too large to run inside the kernel.
* `H2` is the asymptotic tail `10 ^ 4 < k`: for these `k !` has far more than `k` nonzero digits,
  since `k !` already has about `k * log10 (k / e)` digits; turning that estimate into a proof is
  the remaining mathematical content. -/

namespace OMA.R_oeis_a332242_R1

open OMA.S_oeis_a332242

/-- The finite middle range: no `k` with `60 < k ≤ 10 ^ 4` has `k !` with exactly `k` nonzero
decimal digits. -/
def H1 : Prop :=
  ∀ k : ℕ, 60 < k → k ≤ 10000 → nonzeroDigits k.factorial ≠ k

/-- The asymptotic tail: no `k > 10 ^ 4` has `k !` with exactly `k` nonzero decimal digits. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → nonzeroDigits k.factorial ≠ k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332242.main := by
  intro h1 h2 k hk
  constructor
  · intro h
    by_cases h60 : k ≤ 60
    · interval_cases k <;> first | decide | exact absurd h (by decide)
    · by_cases h10 : k ≤ 10000
      · exact absurd h (h1 k (by omega) h10)
      · exact absurd h (h2 k (by omega))
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OMA.R_oeis_a332242_R1
