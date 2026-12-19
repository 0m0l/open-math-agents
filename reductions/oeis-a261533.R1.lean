-- Credit: @MBimrose
import OMAStatements.S_oeis_a261533

/-!
# A261533 reduced to the conjecture of A261528

The entry A261533 says, in as many words, "The conjecture in A261528 implies that the current
sequence has infinitely many terms". Its sequence is the set

`T = {p : ℕ | p prime, p + 2 prime, prime(p + 2) = prime(p) + 6}`,

and the set of A261528 is

`S = {k > 0 | prime(k) + 2 prime, prime(prime(k) + 2) = prime(prime(k)) + 6}`.

This reduction proves `H1 → H2 → T.Infinite`, where

* `H1` is Zhi-Wei Sun's conjecture of A261528 (every positive rational number is a quotient of two
  elements of `S`), written out in full, since a theorem's name denotes its proof and not its
  statement; `OMA.S_oeis_a261528.main` is exactly this proposition, so a proof of it can be passed
  straight to `H1`;
* `H2` is the bridge "an element `k` of `S` yields a term of the sequence, namely `prime k`", i.e.
  the first half of the OEIS comment.

`H1` gives unboundedness of `S`: apply it to the positive rational `1/(N+1)`, getting
`1/(N+1) = m/n` with `m, n ∈ S`, hence `n = m(N+1) ≥ N+1`. Then `H2` turns the large `n ∈ S` into a
term `prime n` of the sequence with `prime n ≥ n + 1 > N` (the `k`-th prime is at least `k + 2`, by
induction from `prime 0 = 2` and strict monotonicity of `Nat.nth Nat.Prime`), so the sequence is
unbounded, i.e. infinite.

Neither hypothesis restates `T.Infinite`, and no step of the OEIS comment is skipped.
-/

namespace OMA.R_oeis_a261533_R1

open OMA.S_oeis_a261533 (prime)

/-- `H1`: Zhi-Wei Sun's conjecture of A261528, verbatim: every positive rational number is `m / n`
with `m, n ∈ S`. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r →
    ∃ m ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧ prime (prime k + 2) = prime (prime k) + 6},
      ∃ n ∈ {k : ℕ | 0 < k ∧ (prime k + 2).Prime ∧
        prime (prime k + 2) = prime (prime k) + 6}, r = (m : ℚ) / n

/-- `H2`: every element of `S` produces a term of the A261533 sequence, namely `prime k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → (prime k + 2).Prime → prime (prime k + 2) = prime (prime k) + 6 →
    prime k ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ prime (p + 2) = prime p + 6}

/-- The `k`-th prime is at least `k + 2` (`2, 3, 5, …`). -/
lemma two_add_le_nth (k : ℕ) : k + 2 ≤ Nat.nth Nat.Prime k := by
  induction k with
  | zero => exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self k)
    omega

/-- `prime m` is a prime. -/
lemma prime_prime (m : ℕ) : (prime m).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)

/-- `n ≤ prime n` for `n ≥ 1`. -/
lemma le_prime {n : ℕ} (hn : 1 ≤ n) : n ≤ prime n := by
  have h := two_add_le_nth (n - 1)
  show n ≤ Nat.nth Nat.Prime (n - 1)
  omega

/-- `H1` gives arbitrarily large elements of `S`: from `1/(N+1) = m/n` we get `n = m(N+1) ≥ N+1`. -/
lemma exists_mem_S_gt (h : H1) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (prime n + 2).Prime ∧
      prime (prime n + 2) = prime (prime n) + 6 ∧ N < n := by
  obtain ⟨m, hmS, n, hnS, hmn⟩ := h (1 / ((N : ℚ) + 1)) (by positivity)
  have hmpos : 0 < m := hmS.1
  have hnpos : 0 < n := hnS.1
  have hN1 : ((N : ℚ) + 1) ≠ 0 := by positivity
  have hnq : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < n := by exact_mod_cast hnpos
    positivity
  have hmn' : (n : ℚ) = (m : ℚ) * ((N : ℚ) + 1) := by
    field_simp [hN1, hnq] at hmn
    linarith [hmn]
  have hnat : n = m * (N + 1) := by
    have hcast : ((n : ℕ) : ℚ) = ((m * (N + 1) : ℕ) : ℚ) := by
      push_cast
      linarith [hmn']
    exact_mod_cast hcast
  have hge : N + 1 ≤ n := by
    rw [hnat]
    calc N + 1 = 1 * (N + 1) := by ring
      _ ≤ m * (N + 1) := by exact Nat.mul_le_mul_right _ hmpos
  exact ⟨n, hnpos, hnS.2.1, hnS.2.2, by omega⟩

/-- The OEIS sentence: the conjecture of A261528 implies that A261533 has infinitely many terms. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261533.main := by
  intro h1 h2
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro N
  obtain ⟨n, hn0, hn1, hn2, hNn⟩ := exists_mem_S_gt h1 N
  refine ⟨prime n, h2 n hn0 hn1 hn2, ?_⟩
  have hn1' : 1 ≤ n := by omega
  have := le_prime hn1'
  omega

end OMA.R_oeis_a261533_R1
