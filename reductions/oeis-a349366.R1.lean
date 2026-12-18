import OMAStatements.S_oeis_a349366

/-!
# Reduction oeis-a349366.R1: the two conjectures about the scale of prime gaps

Let `g(n)` be the gap between the n-th prime `p(n)` and the next prime. The entry records two
conjectures about the size of `g(n)` compared with `(log p(n))^2`: the gaps are little-o of that
scale, and for every `eps > 0` they are infinitely often larger than `(log p(n))^(2 - eps)`. The
target is the conjunction of the two, so it is split into exactly those two claims.

* `H1`: `g(n) / (log p(n))^2` tends to `0`.
* `H2`: for every `eps > 0` and every `N` there is some `n >= N` with `(log p(n))^(2 - eps) < g(n)`.

The first hypothesis is an upper bound and the second a lower bound on the gaps, so neither implies
the other.
-/

namespace OMA.R_oeis_a349366_R1

open OMA.S_oeis_a349366

/-- Prime gaps are little-o of the squared logarithm. -/
def H1 : Prop :=
  Filter.Tendsto (fun n : ℕ => (primeGap n : ℝ) / (Real.log (Nat.nth Nat.Prime n)) ^ 2)
    Filter.atTop (nhds 0)

/-- Prime gaps come within any power saving of the squared logarithm, infinitely often. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, (Real.log (Nat.nth Nat.Prime n)) ^ (2 - ε) < (primeGap n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349366.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a349366_R1
