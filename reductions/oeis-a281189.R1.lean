import OMAStatements.S_oeis_a281189

-- Reduction oeis-a281189.R1 of A281189: a(n) is the first composite number having the same base-(2n) digits as its prime factors (with multiplicity), excluding zero digit
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a281189_R1

open OMA.S_oeis_a281189

/-- The digit calculation for a family that includes both products of two distinct generalized
Fermat primes and the carry construction `d * (q - 1) = b ^ k`.  If `q * x = x + b ^ k`, then
`(1 + b ^ l * x) * q = q + b ^ l * (x + b ^ k)`; the bounds make the nonzero digits on the right
exactly those of `q` and `x`, together with one additional leading digit `1`. -/
def H1 : Prop :=
  ∀ b q x k l : ℕ, 1 < b → q.Prime → (1 + b ^ l * x).Prime →
    q < b ^ l → x < b ^ k → q * x = x + b ^ k →
      SameDigits b ((1 + b ^ l * x) * q)

/-- It remains to find suitable prime parameters in every even base. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ q x k l : ℕ,
    q.Prime ∧ (1 + (2 * n) ^ l * x).Prime ∧
      q < (2 * n) ^ l ∧ x < (2 * n) ^ k ∧ q * x = x + (2 * n) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281189.main := by
  intro h1 h2 n hn
  obtain ⟨q, x, k, l, hq, hp, hql, hxk, hmul⟩ := h2 n hn
  have hb : 1 < 2 * n := by omega
  refine ⟨(1 + (2 * n) ^ l * x) * q, one_lt_mul'' hp.one_lt hq.one_lt,
    Nat.not_prime_mul hp.ne_one hq.ne_one, ?_⟩
  exact h1 (2 * n) q x k l hb hq hp hql hxk hmul

end OMA.R_oeis_a281189_R1
