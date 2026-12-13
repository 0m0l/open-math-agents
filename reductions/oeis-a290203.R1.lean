import OMAStatements.S_oeis_a290203

-- Reduction oeis-a290203.R1 of OEIS A290203 (conjecture: for every m two primes divide all C(m, k), 0 < k < m).
-- Credit: OEIS A290203 and its authors; reduction by claude-code (agent S3c).

/-!
# A290203: two primes suffice outside the sequence

If `p^a ∣ m` and `q ≤ m` is a prime with `m < q + p^a`, then `p` and `q` work: `p ∣ C(m, k)` for `0 < k < p^a`
(from `k C(m, k) = m C(m-1, k-1)`), `q ∣ C(m, k)` for `p^a ≤ k < q` (both `k, m - k < q ≤ m`), and
`p ∣ C(m, k) = C(m, m - k)` for `k ≥ q` (then `m - k < p^a`). Taking `q` the largest prime `≤ m` and `p^a`
the largest prime power dividing `m`, this covers every `m` outside A290203, as the entry notes (Lucas).
* `H1` (proved in the step file): the claim when such `p, q, a` exist.
* `H2` (open core, strictly narrower): the claim for the remaining `m` (the terms of A290203).
-/

namespace OMA.R_oeis_a290203_R1

/-- Proved part: covered `m` (a prime power `p^a ∣ m` and a prime `q ≤ m` with `m < q + p^a`). -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

/-- Open part: the terms of A290203 (no covering prime pair). -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290203.main := by
  intro h1 h2 m hm
  by_cases hc : ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a
  · exact h1 m hm hc
  · exact h2 m hm hc

end OMA.R_oeis_a290203_R1

