import OMAReductions.R_oeis_a351927_R1

-- Reduction oeis-a351927.R1.H2.R2 of step oeis-a351927.R1.H2
-- Credit: @hanzhe132

/-!
# oeis-a351927.R1.H2.R2: cutting the open tail `n > 55` at 2000

`oeis-a351927.R1` split Sloane's ternary conjecture (`0 ∈ Nat.digits 3 (2 ^ n)` for `n > 15`)
at `n = 55`; its second hypothesis `oeis-a351927.R1.H2` is the tail `n > 55`, the open analogue
of Erdos's ternary digit problem. This split cuts that tail once more at `n = 2000`:

* `H1` is the finite range `56 <= n <= 2000`, that is `1945` concrete numbers `2 ^ n` of at most
  `3174` ternary digits. It is a pure kernel computation over `Finset.Icc 56 2000`.
* `H2` is the remaining tail `n > 2000`, which keeps the whole difficulty of the problem.

Why the tail is not a computation: for fixed `K`, the lowest `K` ternary digits of `2 ^ n` are all
`1` or `2` exactly on `2 ^ K` residue classes modulo `2 * 3 ^ (K - 1)`, and since
`ord_{3 ^ K} (2) = 2 * 3 ^ (K - 1)` every one of them occurs for infinitely many `n`. So no
finite family of low-digit obstructions removes the tail, and splitting there is the only way to
cash in a larger verified range.
-/

namespace OMA.R_oeis_a351927_R1_H2_R2

open OMA.S_oeis_a351927

/-- The finite range `56 <= n <= 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 55 < n → n ≤ 2000 → 0 ∈ Nat.digits 3 (2 ^ n)

/-- The remaining open tail `n > 2000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a351927_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 2000 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a351927_R1_H2_R2