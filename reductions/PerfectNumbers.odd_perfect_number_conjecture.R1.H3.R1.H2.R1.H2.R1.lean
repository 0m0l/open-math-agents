import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Euler's 1747 Factorization & Special-Prime Lower Bound (`p ≥ 29`) for Odd Perfect Numbers

`PerfectNumbers.odd_perfect_number_conjecture.R1.H3.R1.H2.R1.H2` asks that every odd perfect
number `n` with at least `85` distinct prime factors has least prime factor `Nat.minFac n < 19`.

By Euler's classical 1747 structure theorem, every odd perfect number `n` has the canonical
factorization `n = p ^ e * m ^ 2`, where `p` is a prime with `p % 4 = 1`, `e % 4 = 1`,
`¬ p ∣ m`, and `Odd m`. In particular, if `19 ≤ Nat.minFac n`, then `19 ≤ p` and `p % 4 = 1`
immediately exclude every integer in `[19, 28]` (`19, 23 ≡ 3 mod 4`; `21, 25` are composite),
forcing the special prime to satisfy `29 ≤ p`:
* `H1`: **Euler's 1747 Odd Perfect Number Structure Theorem**: every odd perfect number `n`
  factors as `n = p ^ e * m ^ 2` with `p.Prime`, `p % 4 = 1`, `e % 4 = 1`, `¬ p ∣ m`, and `Odd m`.
* `H2`: **Euler-Form Residual Branch (`p ≥ 29`, `ω(n) ≥ 85`)**: every Euler-form odd perfect
  number `n = p ^ e * m ^ 2` with `29 ≤ p` and `85 ≤ n.primeFactors.card` satisfies
  `Nat.minFac n < 19`.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1

/-- Euler's 1747 structure theorem: every odd perfect number factors as `p ^ e * m ^ 2` with
`p` prime, `p ≡ 1 (mod 4)`, `e ≡ 1 (mod 4)`, `p ∤ m`, and `m` odd. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ Odd m ∧ n = p ^ e * m ^ 2

/-- Residual branch for Euler-form odd perfect numbers `p ^ e * m ^ 2` with special prime
`p ≥ 29` and at least `85` distinct prime factors. -/
def H2 : Prop :=
  ∀ p e m : ℕ, p.Prime → p % 4 = 1 → e % 4 = 1 → ¬ p ∣ m → Odd m → 29 ≤ p →
    Nat.Perfect (p ^ e * m ^ 2) → 85 ≤ (p ^ e * m ^ 2).primeFactors.card →
    Nat.minFac (p ^ e * m ^ 2) < 19

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hperf hodd hcard
  by_cases hlt : Nat.minFac n < 19
  · exact hlt
  · obtain ⟨p, e, m, hp, hp4, he4, hndvd, hm_odd, rfl⟩ := h1 n hperf hodd
    have hp_dvd : p ∣ p ^ e * m ^ 2 :=
      dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) (m ^ 2)
    have hmin_le : Nat.minFac (p ^ e * m ^ 2) ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd
    have hp19 : 19 ≤ p := by omega
    have hp29 : 29 ≤ p := by
      by_contra h29
      have hlt29 : p < 29 := by omega
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    exact h2 p e m hp hp4 he4 hndvd hm_odd hp29 hperf hcard

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1
