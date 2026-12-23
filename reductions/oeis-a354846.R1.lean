import OMAStatements.S_oeis_a354846

-- Reduction oeis-a354846.R1 of A354846: a(n) is the first composite k such that exactly n primes are the sum of all but one of the numbers from 1 to k-1 that are coprime 
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a354846: composites up to 500, and the open tail

The target says that for every composite `k`, removing some totative `t < k` from the sum `S(k)` of all totatives
leaves a prime. This splits it at `k = 500`.

* `H1` (finite, provable): every composite `k ≤ 500`. There is one explicit totative `t` per `k`. The kernel computes
  `S(k)`, and `norm_num` certifies `S(k) - t` prime (all values are at most `110431`).
* `H2` (the open tail): every composite `k > 500`. For `k > 2`, `S(k) = k φ(k) / 2`, so this asks for a prime among
  `φ(k)` values in the window `(S - k, S)` at height about `k^2 / 2`, a short-interval prime problem.

`main` combines them by cases on `k`.
-/

namespace OMA.R_oeis_a354846_R1

/-- Composites `k ≤ 500`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 500 → ¬ k.Prime →
    ∃ t ∈ (Finset.Ico 1 k).filter (fun t => Nat.Coprime t k), (OMA.S_oeis_a354846.totativeSum k - t).Prime

/-- Composites `k > 500`. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 < k → ¬ k.Prime →
    ∃ t ∈ (Finset.Ico 1 k).filter (fun t => Nat.Coprime t k), (OMA.S_oeis_a354846.totativeSum k - t).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354846.main := by
  intro h1 h2 k hk hnp
  by_cases hle : k ≤ 500
  · exact h1 k hk hle hnp
  · exact h2 k (by omega) hnp

end OMA.R_oeis_a354846_R1
