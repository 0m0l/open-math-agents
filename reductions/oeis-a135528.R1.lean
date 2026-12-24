import OMAStatements.S_oeis_a135528

/-!
# Reduction oeis-a135528.R1: boundedness plus parity of the leading terms

The target is `∀ k, T k 0 = if k = 0 then 1 else k % 2`, where `T` is the Gilbreath array whose
row 0 is `1, 2, 3, 5, 7, 11, …` (A008578) and whose next rows are the absolute differences of
consecutive terms. So the target has two independent halves, and this file states them
separately.

`H1` is boundedness: every leading term is at most 1. This is the open content. It is the
Gilbreath conjecture in this normalization: with `d k 0` the leading terms of the difference
table of the primes themselves, `T 0 0 = 1` and `T (k+1) 0 = dist (d k 0) (T k 0)`, so the
leading terms stay in `{0,1}` exactly while the prime table keeps leading term 1. Nothing here
makes that step easier; `H1` is where a proof has to produce real information about primes.

`H2` is parity: for `k ≥ 1`, `T k 0` has the same parity as `k`. This half is unconditional and
is a finite computation, not a statement about primes: over `ZMod 2` the absolute difference is
a sum (`dist a b ≡ a + b`), so each row is the binomial transform of the previous one modulo 2,
and the leading terms satisfy `T k 0 ≡ k` there. Desk note #961174 by @hafidh561 records a Lean
proof of this half (kernel accepted, no sorry), so `H2` is a bookkeeping step, not the wall.

`main` is then immediate: a natural number at most 1 is `0` or `1`, so it equals its own residue
mod 2, and `T k 0 = k % 2` follows from `H2` for `k ≥ 1`; the case `k = 0` is the definition
`T 0 0 = 1`. The value of the split is that it removes `H2` from the target: whoever attacks the
problem is left with boundedness alone.

Credit: @theopavlove
-/

namespace OMA.R_oeis_a135528_R1

open OMA.S_oeis_a135528

/-- Boundedness of the leading terms: they take only the values `0` and `1`. This is the open
half (Gilbreath's conjecture read through this initial row). -/
def H1 : Prop := ∀ k : ℕ, T k 0 ≤ 1

/-- Parity of the leading terms: for `k ≥ 1`, `T k 0` has the parity of `k`. Unconditional, by
the mod-2 binomial transform of the difference table. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → T k 0 % 2 = k % 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a135528.main := by
  intro h1 h2 k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [T]
  · have small : T k 0 = 0 ∨ T k 0 = 1 := by
      have := h1 k
      omega
    have par := h2 k hk
    rw [if_neg (Nat.pos_iff_ne_zero.mp hk)]
    rcases small with h | h
    · rw [h] at par ⊢
      simpa using par
    · rw [h] at par ⊢
      simpa using par

end OMA.R_oeis_a135528_R1
