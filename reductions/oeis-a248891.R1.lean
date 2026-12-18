import OMAStatements.S_oeis_a248891

/-!
# Reduction oeis-a248891.R1: infinitude and decreasing roots of the lesser twin primes

A001359 lists the smaller member of each twin prime pair, and the claim of the entry is that the
n-th roots of its terms strictly decrease. The target pairs this inequality with the infinitude of
the lesser twin primes: the terms are read off by enumerating the set of lesser twins, which
returns zero once the set is used up, so the inequality for every n presupposes that all the terms
exist.

* `H1`: the set of lesser twin primes is infinite, so every term of A001359 exists.
* `H2`: whenever the (n+1)-th term exists, its (n+1)-th root is smaller than the n-th root of the
  n-th term. This is the claim of the entry, with the existence of the terms left to `H1`.

The two hypotheses are independent: `H2` says nothing while fewer than n + 1 terms exist, and
`H1` compares no roots at all.
-/

namespace OMA.R_oeis_a248891_R1

open OMA.S_oeis_a248891

/-- There are infinitely many twin prime pairs. -/
def H1 : Prop := {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite

/-- The n-th roots of the lesser twin primes strictly decrease, as far as the terms exist. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → lesserTwin (n + 1) ≠ 0 →
    ((lesserTwin (n + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) <
      ((lesserTwin n : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248891.main := by
  intro h1 h2
  refine ⟨h1, fun n hn => ?_⟩
  have hne : lesserTwin (n + 1) ≠ 0 := by
    have h := Nat.nth_mem_of_infinite h1 (n + 1 - 1)
    show Nat.nth (fun p => Nat.Prime p ∧ Nat.Prime (p + 2)) (n + 1 - 1) ≠ 0
    exact h.1.ne_zero
  exact h2 n hn hne

end OMA.R_oeis_a248891_R1
