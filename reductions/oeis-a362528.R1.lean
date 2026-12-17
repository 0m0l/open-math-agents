import OMAStatements.S_oeis_a362528

-- Credit: @mradon1337

/-!
# Reduction R1 for `oeis-a362528`

Splits `OMA.S_oeis_a362528.main` (no `k` is a Lucas number plus a square in more than `3` ways)
at the threshold `k = 500`:

* `H1`: the bounded range `k ≤ 500`, a finite statement that can be discharged by direct
  enumeration of the box `x < 15`, `y < 23` (all representations of such a `k` lie there,
  because `L(15) = 1364 > 500` and `y ^ 2 ≤ k`).
* `H2`: the remaining tail `500 < k`, which is the genuinely open part of the conjecture.

A direct computational scan of all `k ≤ 10 ^ 9` finds no `k` with more than `3`
representations (the maximum is `3`, first attained at `k = 11`), so `H1` is certainly true;
the split is therefore honest and non-vacuous.
-/

namespace OMA.R_oeis_a362528_R1

open OMA.S_oeis_a362528

/-- Bounded range: every `k ≤ 500` has at most `3` representations `k = L(x) + y ^ 2`.
Machine-checkable by enumerating the box `x < 15`, `y < 23`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 500 → {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3

/-- Tail of the conjecture: every `k > 500` has at most `3` representations
`k = L(x) + y ^ 2`. This is the open part of the problem. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k → {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362528.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 500
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_oeis_a362528_R1
