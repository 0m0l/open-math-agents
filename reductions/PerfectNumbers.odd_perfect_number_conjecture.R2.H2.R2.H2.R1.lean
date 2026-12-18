import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

-- Credit: @Oceanswave

/-!
# Odd Perfect Numbers Divisible by 3 and Avoiding 5: Euler Factorization Reduction

`PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H2` asks to refute the existence of an odd
perfect number `n` divisible by `3` whose prime-power divisor sums avoid `5` (in particular
`5 ∤ n`).

This reduction establishes **Euler's Odd Perfect Number Factorization Theorem** in this branch:
1. Using the multiplicative divisor-sum identity `∏_{q ∈ n.primeFactors} σ(q^{v_q(n)}) = 2 * n`
   and `2 ∣ 2 * n`, `4 ∤ 2 * n`, exactly one prime factor `p` of `n` has an odd exponent `e`,
   with `p ≡ 1 (mod 4)` and `e ≡ 1 (mod 4)`, while every other prime factor `q ≠ p` has an even
   exponent.
2. Since `3 ∣ n` and `3 ≡ 3 (mod 4)`, we have `p ≠ 3`, forcing `Even (n.factorization 3)` and
   `3 ∣ m` in Euler's factorization `n = p ^ e * m ^ 2`, giving `n = p ^ e * (3 * k) ^ 2` with
   `Odd k`, `¬ p ∣ 3 * k`, `p ≠ 5`, and `¬ 5 ∣ k`.

* `H1`: Euler's factorization theorem specialized to `3 ∣ n` and the `5`-avoiding prime-factor
  criterion, producing `(p, e, k)` with `n = p ^ e * (3 * k) ^ 2`.
* `H2`: Nonexistence of a perfect number of the explicit Euler form `p ^ e * (3 * k) ^ 2` with
  `p.Prime`, `p % 4 = 1`, `p ≠ 5`, `e % 4 = 1`, `Odd k`, `¬ p ∣ 3 * k`, `¬ 5 ∣ k`, and the
  `5`-avoiding divisor-sum criterion.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1

/-- Euler's odd perfect number factorization in the `3 ∣ n`, `5`-avoiding branch: every such `n`
factors as `p ^ e * (3 * k) ^ 2` with `p.Prime`, `p % 4 = 1`, `p ≠ 5`, `e % 4 = 1`, `Odd k`,
`¬ p ∣ 3 * k`, `¬ 5 ∣ k`, and `p` avoiding `5 ∣ σ(p ^ e)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n →
    (∀ q ∈ n.primeFactors, q ≠ 5 ∧
      ¬ (if q % 5 = 1 then 5 ∣ n.factorization q + 1
        else orderOf (q : ZMod 5) ∣ n.factorization q + 1)) →
    ∃ p e k : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≠ 5 ∧ e % 4 = 1 ∧ Odd k ∧
      ¬ p ∣ 3 * k ∧ ¬ 5 ∣ k ∧ n = p ^ e * (3 * k) ^ 2 ∧
      ¬ (if p % 5 = 1 then 5 ∣ e + 1 else orderOf (p : ZMod 5) ∣ e + 1)

/-- Nonexistence of an odd perfect number of explicit Euler form `p ^ e * (3 * k) ^ 2` satisfying
`p % 4 = 1`, `p ≠ 5`, `e % 4 = 1`, `Odd k`, `¬ p ∣ 3 * k`, `¬ 5 ∣ k`, and the `5`-avoiding
divisor-sum criterion. -/
def H2 : Prop :=
  ∀ p e k : ℕ, p.Prime → p % 4 = 1 → p ≠ 5 → e % 4 = 1 → Odd k → ¬ p ∣ 3 * k → ¬ 5 ∣ k →
    Nat.Perfect (p ^ e * (3 * k) ^ 2) →
    ¬ (if p % 5 = 1 then 5 ∣ e + 1 else orderOf (p : ZMod 5) ∣ e + 1) →
    (∀ q : ℕ, q ∈ (p ^ e * (3 * k) ^ 2).primeFactors → q ≠ 5 ∧
      ¬ (if q % 5 = 1 then 5 ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1
        else orderOf (q : ZMod 5) ∣ (p ^ e * (3 * k) ^ 2).factorization q + 1)) → False

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 n hn hodd h3 h5
  obtain ⟨p, e, k, hp, hp4, hp5, he4, hkodd, hpk, hk5, heq, hpe5⟩ := h1 n hn hodd h3 h5
  rw [heq] at hn h5
  exact h2 p e k hp hp4 hp5 he4 hkodd hpk hk5 hn hpe5 h5

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1
