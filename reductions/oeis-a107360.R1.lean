import OMAStatements.S_oeis_a107360

/-!
# Reduction of OEIS A107360

For odd `p` the target states three implications among three number-theoretic conditions — `NA p`, primality of the
Mersenne number `2^p - 1`, and primality of the Wagstaff number `(2^p + 1)/3`:

1. `NA p ∧ (2^p - 1).Prime → ((2^p + 1)/3).Prime` — `NA` plus Mersenne primality gives Wagstaff primality.
2. `NA p ∧ ((2^p + 1)/3).Prime → (2^p - 1).Prime` — `NA` plus Wagstaff primality gives Mersenne primality.
3. `(2^p - 1).Prime ∧ ((2^p + 1)/3).Prime → NA p` — both primalities together give `NA`.

The three are **different implications in a cycle**, each with its own hypothesis pair, so none implies another: they
have distinct antecedents (a proof of (1) says nothing about the case where Mersenne primality is replaced by Wagstaff
primality), and together they express that under `NA` the two primalities are equivalent, with `NA` itself forced when
both hold. Splitting gives three separately attackable implications; `main` regroups them.
-/

namespace OMA.R_oeis_a107360_R1

open OMA.S_oeis_a107360

/-- `NA` and Mersenne primality imply Wagstaff primality. -/
def H1 : Prop := ∀ p : ℕ, Odd p → ((NA p ∧ (2 ^ p - 1).Prime) → ((2 ^ p + 1) / 3).Prime)

/-- `NA` and Wagstaff primality imply Mersenne primality. -/
def H2 : Prop := ∀ p : ℕ, Odd p → ((NA p ∧ ((2 ^ p + 1) / 3).Prime) → (2 ^ p - 1).Prime)

/-- Both primalities imply `NA`. -/
def H3 : Prop :=
  ∀ p : ℕ, Odd p → (((2 ^ p - 1).Prime ∧ ((2 ^ p + 1) / 3).Prime) → NA p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a107360.main := by
  intro h1 h2 h3 p hp
  exact ⟨h1 p hp, h2 p hp, h3 p hp⟩

end OMA.R_oeis_a107360_R1
