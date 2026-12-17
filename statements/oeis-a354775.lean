import Mathlib

/-!
# A354775: Indices where A354169 is the sum of two consecutive powers of 2.

Source: https://oeis.org/A354775
Credit: @rantech-za

A354169 (the Binary Two-Up Sequence) is defined here through its equivalent form stated in
the OEIS entry and in De Vlieger, Scheuerle, Sigrist, Sloane and Trump, The Binary Two-Up
Sequence, arXiv:2209.04108, Definition 4: a(n) is the smallest nonnegative integer not among
a(0), ..., a(n-1) whose binary expansion has no 1-bit in common with any of the previous
floor(n/2) terms a(ceil(n/2)), ..., a(n-1). This gives a(0) = 0, a(1) = 1, a(2) = 2, as in
the OEIS name, and reproduces the OEIS b-file of A354169 for n = 0..4941.

A354775 lists, with offset 1, the indices n with a(n) = 2^k + 2^(k+1) = 3 * 2^k for some k.
It begins 5, 9, 25, 37, 49, 67, 73, 91, 97, 145, 193, 289, ...; its i-th term is
`Nat.nth IsTerm (i - 1)` below.

Conjecture (OEIS comment): the first differences begin 4, 16, 12, 12, 18, 6, 18, 6, 48, 48,
96, 96, ..., and from the 9th difference on they have generating function
48 (1 + x) / (1 - 2 x^2), whose j-th coefficient is 48 * 2^(j / 2) (floor division).
With b(i) the i-th term, the 9th difference is b(10) - b(9), so the claim is
b(10 + j) - b(9 + j) = 48 * 2^(j / 2) for every j >= 0. The vaguer second clause of the
comment (an analogous conjecture for the sequence itself) is not stated here.
-/

namespace OMA.S_oeis_a354775

/-- `m` may follow the terms `l = [a(0), ..., a(n-1)]`: it is new and has no common 1-bit
with any of the last floor(n/2) terms. -/
def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  m ∉ l ∧ ∀ x ∈ l.drop ((l.length + 1) / 2), m &&& x = 0

instance (l : List ℕ) : DecidablePred (Admissible l) := fun m => by
  unfold Admissible; infer_instance

/-- The list `[a(0), ..., a(n-1)]` of the first `n` terms of A354169. -/
def prefixList : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let l := prefixList n
    -- a power of 2 above every earlier term is admissible, so the search terminates
    have h : ∃ m, Admissible l m := by
      have hlt : ∀ x ∈ l, x < 2 ^ l.sum := fun x hx =>
        lt_of_le_of_lt (List.le_sum_of_mem hx) Nat.lt_two_pow_self
      refine ⟨2 ^ l.sum, fun hm => lt_irrefl _ (hlt _ hm), fun x hx => ?_⟩
      rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (hlt x (List.mem_of_mem_drop hx))]
      simp
    l ++ [Nat.find h]

/-- A354169: the Binary Two-Up Sequence. -/
def a (n : ℕ) : ℕ := (prefixList (n + 1)).getD n 0

/-- `n` is a term of A354775: a(n) is the sum of two consecutive powers of 2. -/
def IsTerm (n : ℕ) : Prop := ∃ k : ℕ, a n = 2 ^ k + 2 ^ (k + 1)

theorem main :
    ∀ j : ℕ, Nat.nth IsTerm (9 + j) = Nat.nth IsTerm (8 + j) + 48 * 2 ^ (j / 2) := by
  sorry

end OMA.S_oeis_a354775
