import Mathlib

/-!
# Largest set of integers without 3-term arithmetic progressions mod n

Source: https://mathoverflow.net/questions/117877

The question compares the largest size `e₃(ℤ_n)` of a subset `S ⊆ ℤ_n` such that for any three
distinct elements `a, b, c ∈ S` we have `a + b ≠ 2c`, with the largest size `e₃(N)` of a subset
`S ⊆ N = {1, 2, …, n}` such that for any three distinct integers `a, b, c ∈ S` it holds that
`a + b ≠ 2c`. The question states the elementary chain of inequalities

  `e₃(ℤ_n) ≤ e₃(N) ≤ e₃(ℤ_{2n})`

(any 3-AP-free set mod `n` is 3-AP-free as a set of integers, and apparently
`e₃(N) ≤ e₃(ℤ_{2n})`), and then asks how large the gap can be. The quantitative gap question is
not a precise statement; `main` formalizes the chain of inequalities stated in the question.

`main`: for every `n ≥ 1`, `e₃(ℤ_n) ≤ e₃({1,…,n})` and `e₃({1,…,n}) ≤ e₃(ℤ_{2n})`.
A disproof would exhibit an `n ≥ 1` for which one of the two inequalities fails.

## Formalization notes
* `ℤ_n` is `ZMod n`; a subset is a `Finset (ZMod n)` (for `n ≥ 1` every subset is finite).
* `APFreeMod n S`: for all `a b c ∈ S`, pairwise distinct, `a + b ≠ 2 * c` in `ZMod n`, exactly
  the condition of the question.
* `APFreeNat S`: the same condition for a finite set of natural numbers, with the arithmetic in `ℕ`
  (equivalent to the integer condition since all quantities are nonnegative).
* `e3Mod n` is the supremum of the cardinalities of such subsets of `ZMod n`; `e3Nat n` is the
  supremum of the cardinalities of such subsets of `Finset.Icc 1 n`. Both families of cardinalities
  are nonempty (the empty set) and bounded (by `n`) for `n ≥ 1`, so the suprema are the maxima.
* `n = 0` is excluded (the question is about `ℤ_n` with `N = {1, …, n}`, `n ≥ 1`; `ZMod 0` is `ℤ`).
-/

namespace OMA.S_mo_117877

/-- No three distinct elements `a, b, c` of `S` satisfy `a + b = 2 c` in `ZMod n`. -/
def APFreeMod (n : ℕ) (S : Finset (ZMod n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → a + b ≠ 2 * c

/-- No three distinct elements `a, b, c` of `S` satisfy `a + b = 2 c`. -/
def APFreeNat (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → a + b ≠ 2 * c

/-- `e₃(ℤ_n)`: the largest size of a 3-AP-free subset of `ZMod n`. -/
noncomputable def e3Mod (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ZMod n), APFreeMod n S ∧ S.card = k}

/-- `e₃(N)`: the largest size of a 3-AP-free subset of `{1, …, n}`. -/
noncomputable def e3Nat (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k}

theorem main : ∀ n : ℕ, 1 ≤ n → e3Mod n ≤ e3Nat n ∧ e3Nat n ≤ e3Mod (2 * n) := by
  sorry

end OMA.S_mo_117877
