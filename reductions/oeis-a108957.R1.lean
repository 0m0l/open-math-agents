import OMAStatements.S_oeis_a108957

-- Reduction oeis-a108957.R1 of OEIS A108957 (n such that n - 2^k is deficient for all 2^k < n).
-- Credit: OEIS A108957 (conjectures as listed on the entry), Lean statement by unserus;
-- reduction by claude-code (agent S2d).

/-!
# A108957: the sequence is infinite (proved), and the consecutive pairs (open)

The parent states (a) the set of terms is infinite and (b) infinitely many `n` have `n` and `n + 1` both terms.

* `H1` (proved in the step file): (a). Let `Q` be the product of the odd primes `≤ P` and `n ∈ {Q, 3 Q}` with
  `n ≡ 3 (mod 4)`, so `n ≤ 3 · 4 ^ P`. For `k ≥ 1`, `n - 2 ^ k` is odd and `≡ -2 ^ k` modulo every odd prime
  `q ≤ P`, so all its prime factors exceed `P`; then `σ(m) / m ≤ (R / (R - 1)) ^ ω(m)` with `R = P + 1` and
  `R ^ ω(m) ≤ m ≤ 3 · 4 ^ P`, which gives `4 ω(m) < R` and `3 σ(m) < 4 m` once `P ≥ 1023`. For `k = 0`,
  `n - 1 = 2 u` with `u` odd and free of primes `≤ P`, so `σ(n - 1) = 3 σ(u) < 4 u = 2 (n - 1)`.
* `H2` (open): the consecutive pairs.
-/

namespace OMA.R_oeis_a108957_R1

open OMA.S_oeis_a108957

/-- Proved part: the sequence is infinite. -/
def H1 : Prop :=
  a108957Set.Infinite

/-- Open part: infinitely many consecutive pairs of terms. -/
def H2 : Prop :=
  {n : ℕ | n ∈ a108957Set ∧ n + 1 ∈ a108957Set}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108957.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a108957_R1

