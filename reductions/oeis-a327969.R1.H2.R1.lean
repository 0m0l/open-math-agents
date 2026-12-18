-- Credit: @MBimrose
import OMAReductions.R_oeis_a327969_R1

/-!
# Reduction `oeis-a327969.R1.H2.R1` of step `oeis-a327969.R1.H2`

Target `H2`, verbatim: from a reachable `y % 4 = 2`, walk through odd values only;
no squarefree composite `x ≥ 2` on that walk may have a prime cofactor sum
`Σ_{p | x} x / p`.

The split below separates the half that needs no orbit input from the half that is
the wall.

* `H1` -- **the even half, PROVED** (`proofs/oeis-a327969.R1.H2.R1.H1.lean`): for
  ANY odd squarefree composite `x ≥ 2` with an EVEN number of distinct prime
  factors, the cofactor sum is not prime.  Every cofactor `x / p` of an odd `x` is
  odd, so the sum is congruent to the number of prime factors modulo `2`, hence
  even; and it is at least `3 * ω(x) ≥ 6`.  This mentions no reachability at all,
  so it is strictly weaker than the target and is filed as its own step.

* `H2` -- **the residual, OPEN**: the same conclusion on reachable nodes, kept to
  the instances the parity argument above cannot reach.  Reading the last
  hypothesis `x % 2 = 1 → ω(x) % 2 = 1` as "on odd nodes: an odd number of
  distinct prime factors", those instances are exactly

  - `x = y`, the even start node (`y % 4 = 2`; the hypothesis is vacuous there);
  - odd `x` on the odd run with `ω(x)` odd.

  Neither class can be closed by parity, divisibility or size: `10 = 2 * 5` has
  cofactor sum `5 + 2 = 7`, prime, and `105 = 3 * 5 * 7` has cofactor sum
  `35 + 21 + 15 = 71`, prime (see `proofs/oeis-a327969.R1.H2.lemmas.lean`).  Both
  need the orbit of `128`.

## The character of the split

`main` is proved in the only direction that holds.  The converse `target → H1` is
FALSE: `H1` quantifies over all odd squarefree composites, the target only over
reachable ones; `residual_of_target` below records the direction that does hold
for `H2`.  What makes `H1 → H2 → target` lossless is the parity argument inside
`H1`: with it, the target is equivalent to its residual `H2`
(`proofs/oeis-a327969.R1.H2.lemmas.lean`), so no instance is dropped.
-/

namespace OMA.R_oeis_a327969_R1_H2_R1

open OMA.S_oeis_a327969 Finset

/-- **The even half** (provable): for every `x ≥ 2` that is odd, squarefree (no
prime square divides it), not prime, with an EVEN number of distinct prime
factors, the cofactor sum `Σ_{p | x} x / p` is not prime.  It is even and at
least `6`.

No reachability is assumed: this is a statement about all natural numbers. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x % 2 = 1 → ¬ x.Prime →
    (∀ p : ℕ, p.Prime → ¬ p^2 ∣ x) → Even x.primeFactors.card →
    ¬ (∑ p ∈ x.primeFactors, x / p).Prime

/-- **The residual** (the open wall): the same conclusion for reachable `x`, kept
to the instances the even half does not cover -- the even start node `x = y`
(`y % 4 = 2`, where `x % 2 = 1` is false) and odd `x` with an ODD number of
distinct prime factors. -/
def H2 : Prop :=
  ∀ y, Relation.ReflTransGen Move 128 y → y % 4 = 2 →
    ∀ x, Relation.ReflTransGen (fun u v => Move u v ∧ v % 2 = 1) y x →
    2 ≤ x → ¬ x.Prime → (∀ p : ℕ, p.Prime → ¬ p^2 ∣ x) →
    (x % 2 = 1 → x.primeFactors.card % 2 = 1) →
    ¬ (∑ p ∈ x.primeFactors, x / p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a327969_R1.H2 := by
  intro hEven hResidual y hy h4 x hrun h2 hnp hsq
  by_cases hx : x % 2 = 1
  · by_cases hc : Even x.primeFactors.card
    · exact hEven x h2 hx hnp hsq hc
    · refine hResidual y hy h4 x hrun h2 hnp hsq (fun _ => ?_)
      rcases Nat.mod_two_eq_zero_or_one x.primeFactors.card with h | h
      · exact absurd (Nat.even_iff.mpr h) hc
      · exact h
  · exact hResidual y hy h4 x hrun h2 hnp hsq (fun h => absurd h hx)

/-- The other direction of the pair: the target's conclusion at the residual's
instances gives the residual.  So `H2` is a weakening of the target, and `main`
turns the even half into the missing instances. -/
theorem residual_of_target (h : OMA.R_oeis_a327969_R1.H2) : H2 := by
  intro y hy h4 x hrun h2 hnp hsq _
  exact h y hy h4 x hrun h2 hnp hsq

end OMA.R_oeis_a327969_R1_H2_R1
