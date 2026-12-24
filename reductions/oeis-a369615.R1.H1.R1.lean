import OMAReductions.R_oeis_a369615_R1

-- Reduction oeis-a369615.R1.H1.R1 of step oeis-a369615.R1.H1
-- Credit: @zepedroc

/-!
# Odd powers of 3 in A369615: prime exponents, Sophie Germain exponents and a finite range

For odd `k` write `A k = (3 ^ k - 1) / 2` and `B k = (3 ^ k + 1) / 4`. The step asks that `A k`
and `B k` are not both prime once `k ≥ 15`.

Covering congruences do not reach the prime exponents. Let `q` be a prime other than `2` and `3`
and let `d` be the order of `3` modulo `q`. Then `q ∣ A k` exactly when `d ∣ k`, and `q ∣ B k`
exactly when `d` is even and `k` is an odd multiple of `d / 2`. So every residue class cut out by
a fixed prime consists of the multiples of a fixed number `d' > 1`: besides `k = d'` itself it
contains composite exponents only, and all composite exponents are settled at once by the
factorisation of repunits (`H1`). The whole difficulty therefore sits at prime exponents `k`,
where every prime factor of `A k * B k` is `1` modulo `2 * k`.

* `H1`: `A n` prime forces `n` prime, because `A a ∣ A (a * b)`.
* `H2`: if `2 * k + 1` is prime it divides `A k` or `B k` (Fermat's little theorem). This removes
  the Sophie Germain exponents, conjecturally an infinite family: 1167 of the 9586 primes in
  `[15, 100000)`.
* `H3`: the prime exponents below `10000`, a finite computation.
* `H4`: the open core, prime `k ≥ 10000` with `2 * k + 1` composite.

The other tree of this problem, `oeis-a369615.R2`, leaves all prime exponents above `4500` open
(its `H4`). Here the Sophie Germain exponents are removed as well and the finite range reaches
`10000`.
-/

namespace OMA.R_oeis_a369615_R1_H1_R1

private theorem size_bound {k : ℕ} (hk : 15 ≤ k) : 8 * k + 8 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Repunits in base 3 with a composite index are composite: if `(3 ^ n - 1) / 2` is prime then
`n` is prime. Classical: for `n = a * b` the number `(3 ^ a - 1) / 2` divides `(3 ^ n - 1) / 2`
(the indices of the repunit primes of OEIS A028491 are all prime for this reason). -/
def H1 : Prop := ∀ n : ℕ, ((3 ^ n - 1) / 2).Prime → n.Prime

/-- Sophie Germain exponents: if `k > 1` is odd and `q = 2 * k + 1` is prime, then `q` divides
`(3 ^ k - 1) / 2` or `(3 ^ k + 1) / 4`. By Fermat's little theorem `q` divides
`3 ^ (2 * k) - 1 = (3 ^ k - 1) * (3 ^ k + 1)`, and `q` is odd. This is the analogue for base 3 of
Euler's theorem that `2 * p + 1` divides the Mersenne number `2 ^ p - 1` when both are prime and
`p` is `3` modulo `4`. -/
def H2 : Prop := ∀ k : ℕ, Odd k → 1 < k → (2 * k + 1).Prime →
    (2 * k + 1) ∣ (3 ^ k - 1) / 2 ∨ (2 * k + 1) ∣ (3 ^ k + 1) / 4

/-- Finite range: for every prime `k` with `15 ≤ k < 10000` the numbers `(3 ^ k - 1) / 2` and
`(3 ^ k + 1) / 4` are not both prime. A finite computation: one of the two numbers has a proper
divisor `2 * m * k + 1` or fails the Fermat test to base 2 (the indices at which each number is
prime are OEIS A028491 and A007658). With `H1` it puts any further power of three in A369615 at
`3 ^ 10007 > 10 ^ 4774` or above, past the bound `10 ^ 2000` that Schoenfield records in the
OEIS entry. -/
def H3 : Prop := ∀ k : ℕ, k.Prime → 15 ≤ k → k < 10000 →
    ¬ (((3 ^ k - 1) / 2).Prime ∧ ((3 ^ k + 1) / 4).Prime)

/-- The open core: for every prime `k ≥ 10000` such that `2 * k + 1` is composite, the numbers
`(3 ^ k - 1) / 2` and `(3 ^ k + 1) / 4` are not both prime. Here there is no algebraic factor,
every prime factor of either number is `1` modulo `2 * k` and at least `4 * k + 1`, and a fixed
prime divides one of the two numbers for at most one such `k`, so covering congruences do not
apply. This is Schoenfield's conjecture for A369615 (the term `3 ^ 13` is the last one)
restricted to these exponents. -/
def H4 : Prop := ∀ k : ℕ, k.Prime → 10000 ≤ k → ¬ (2 * k + 1).Prime →
    ¬ (((3 ^ k - 1) / 2).Prime ∧ ((3 ^ k + 1) / 4).Prime)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a369615_R1.H1 := by
  intro h1 h2 h3 h4 k hk hodd hboth
  have hkp : k.Prime := h1 k hboth.1
  by_cases hlt : k < 10000
  · exact h3 k hkp hk hlt hboth
  · by_cases hq : (2 * k + 1).Prime
    · have hsz := size_bound hk
      rcases h2 k hodd (by omega) hq with hd | hd
      · exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hboth.1
      · exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hboth.2
    · exact h4 k hkp (by omega) hq hboth

end OMA.R_oeis_a369615_R1_H1_R1
