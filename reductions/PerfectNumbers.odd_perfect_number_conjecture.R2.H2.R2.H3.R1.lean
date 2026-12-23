import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

-- Credit: @Oceanswave

/-!
# Euler's Factorization Reduction for the `15 ∣ n, 7 ∤ n` Odd Perfect Number Branch

`PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H3` is the unresolved branch of the
odd perfect number conjecture where `3 ∣ n`, `5 ∣ n`, no prime factor of `n` is `7` or produces
a divisor `7` of `σ(p^{e_p})`, and small-prime abundance exclusions hold for `{11, 13, 17, 19}`.

This reduction supplies **Euler's Odd Perfect Number Factorization Theorem (1747)** (`H1`),
exposing the unique special prime `q ∣ n` (`q ≡ 1 (mod 4)`, `v_q(n) ≡ 1 (mod 4)`) with all
other prime exponents even, and in particular forcing `Even (n.factorization 3)` and
`2 ≤ n.factorization 3`:
* `H1`: **Euler's Odd Perfect Number Factorization Theorem**: every odd perfect number `n` has
  a prime factor `q ∈ n.primeFactors` satisfying `q % 4 = 1`, `n.factorization q % 4 = 1`, and
  `Even (n.factorization p)` for every `p ∈ n.primeFactors` with `p ≠ q`.
* `H2`: Nonexistence of an odd perfect number `n` in the `15 ∣ n, 7 ∤ σ(p^{e_p})` branch
  equipped with its Euler prime `q` and even exponent `2 ≤ n.factorization 3`.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1

/-- Euler's odd perfect number factorization theorem (1747): every odd perfect number `n` has
a prime factor `q` with `q ≡ 1 (mod 4)` and `v_q(n) ≡ 1 (mod 4)`, while every other prime
factor of `n` appears to an even exponent. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ q ∈ n.primeFactors,
      q % 4 = 1 ∧ n.factorization q % 4 = 1 ∧
      ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)

/-- Residual `15 ∣ n, 7 ∤ σ(p^{e_p})` odd perfect number branch equipped with Euler's
factorization `(q, v_q(n) ≡ 1 mod 4)` and even `2 ≤ v_3(n)`. -/
def H2 : Prop :=
  ∀ n q : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    q ∈ n.primeFactors → q % 4 = 1 → n.factorization q % 4 = 1 →
    (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    (11 ∣ n → ¬13 ∣ n ∧ ¬17 ∣ n ∧ ¬19 ∣ n) →
    ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) → False

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.H3 := by
  intro h1 h2 n hn hnodd h3 h5 h7 h11 h131719
  obtain ⟨q, hq_mem, hq4, heq4, heven⟩ := h1 n hn hnodd
  have h3p : Nat.Prime 3 := by decide
  have h3_mem : 3 ∈ n.primeFactors := h3p.mem_primeFactors h3 (ne_of_gt hn.2)
  have h3_even : Even (n.factorization 3) := heven 3 h3_mem (by omega)
  have h3_pos : 1 ≤ n.factorization 3 :=
    (h3p.dvd_iff_one_le_factorization (ne_of_gt hn.2)).mp h3
  have h3_ge2 : 2 ≤ n.factorization 3 := by
    obtain ⟨k, hk⟩ := h3_even
    omega
  exact h2 n q hn hnodd h3 h5 hq_mem hq4 heq4 heven h3_even h3_ge2 h7 h11 h131719

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1
