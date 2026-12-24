import OMAReductions.R_oeis_a087717_R2
import Mathlib

/-! Threshold split for H1 of oeis-a087717.R2 at p = 10000 (mod 30 filter: p ≡ 1 mod 30). -/

namespace OMA.R_oeis_a087717_R2_H1_R1

open OMA.S_oeis_a087717 OMA.R_oeis_a087717_R2

private lemma not_prime_of_fac {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma step_of_prime {x y : ℕ} (hp : x.Prime) (hy : 2 * x - 1 = y) : step x = y := by
  rw [step_prime x hp, hy]

private lemma step_of_comp {x d y : ℕ} (hd : d.Prime) (hdiv : d ∣ x)
    (hmin : ∀ q : ℕ, 2 ≤ q → q < d → ¬ q ∣ x) (hx : d < x) (hy : x / d = y) : step x = y := by
  have hc : ¬ x.Prime := not_prime_of_fac hd.one_lt hx hdiv
  have hx1 : x ≠ 1 := by have := hd.two_le; omega
  have hmf : x.minFac = d := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hd.two_le hdiv
    · by_contra hlt
      exact hmin x.minFac (Nat.minFac_prime hx1).two_le (Nat.lt_of_not_ge hlt) (Nat.minFac_dvd x)
  rw [step_comp x (by have := hd.two_le; omega) hc, hmf, hy]

private lemma iter_succ_eq {a b c k : ℕ} (h1 : step^[k] a = b) (h2 : step b = c) :
    step^[k + 1] a = c := by
  rw [Function.iterate_succ_apply', h1, h2]

private theorem block_0_29 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 29)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (by norm_num)
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
private theorem block_30_59 (q : ℕ) (hlo : 30 ≤ q) (hhi : q ≤ 59)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h32 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_60_89 (q : ℕ) (hlo : 60 ≤ q) (hhi : q ≤ 89)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h16 (not_prime_of_fac (d := 173) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h16 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_90_119 (q : ℕ) (hlo : 90 ≤ q) (hhi : q ≤ 119)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h16 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
private theorem block_120_149 (q : ℕ) (hlo : 120 ≤ q) (hhi : q ≤ 149)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 173) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
private theorem block_150_179 (q : ℕ) (hlo : 150 ≤ q) (hhi : q ≤ 179)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 139) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 199) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 101) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
private theorem block_180_209 (q : ℕ) (hlo : 180 ≤ q) (hhi : q ≤ 209)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h16 (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_210_239 (q : ℕ) (hlo : 210 ≤ q) (hhi : q ≤ 239)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h32 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 67) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
private theorem block_240_269 (q : ℕ) (hlo : 240 ≤ q) (hhi : q ≤ 269)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h16 (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h8 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 113) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 29) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 89) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_270_299 (q : ℕ) (hlo : 270 ≤ q) (hhi : q ≤ 299)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 181) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 37) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 43) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 173) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 131) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 79) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 53) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
private theorem block_300_329 (q : ℕ) (hlo : 300 ≤ q) (hhi : q ≤ 329)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h2 (not_prime_of_fac (d := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 61) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 73) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 71) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 83) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 17) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 139) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 59) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 13) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h2 (not_prime_of_fac (d := 19) (by norm_num) (by norm_num) (by norm_num))
private theorem block_330_333 (q : ℕ) (hlo : 330 ≤ q) (hhi : q ≤ 333)
    (hp : (30 * q + 1).Prime) (h2 : (2 * (30 * q + 1) - 1).Prime)
    (h4 : (4 * (30 * q + 1) - 3).Prime) (h8 : (8 * (30 * q + 1) - 7).Prime)
    (h16 : (16 * (30 * q + 1) - 15).Prime) (h32 : (32 * (30 * q + 1) - 31).Prime) :
    ∃ k : ℕ, (step^[k]) (30 * q + 1) = 3 ∨ (step^[k]) (30 * q + 1) = 19 := by
  interval_cases q
  · exact absurd h4 (not_prime_of_fac (d := 199) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd h4 (not_prime_of_fac (d := 11) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_fac (d := 97) (by norm_num) (by norm_num) (by norm_num))
private lemma mod30_eq (p : ℕ) (hp : p.Prime) (h2 : (2 * p - 1).Prime) (h4 : (4 * p - 3).Prime)
    (h8 : (8 * p - 7).Prime) : p % 30 = 1 := by
  have hpge2 := hp.two_le
  have hpne2 : p ≠ 2 := by rintro rfl; norm_num at h8
  have h2a : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact absurd rfl hpne2
    · exact ho
  have hpne3 : p ≠ 3 := by rintro rfl; norm_num at h4
  have h3a : p % 3 ≠ 0 := fun h => hpne3 ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  have h3b : (2 * p - 1) % 3 ≠ 0 := fun h => by rcases h2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp3 : p % 3 = 1 := by
    have hlt : p % 3 < 3 := by omega
    interval_cases h : p % 3 <;> omega
  have hpne5 : p ≠ 5 := by rintro rfl; norm_num at h2
  have h5a : p % 5 ≠ 0 := fun h => hpne5 ((hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
  have h5b : (2 * p - 1) % 5 ≠ 0 := fun h => by rcases h2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5c : (4 * p - 3) % 5 ≠ 0 := fun h => by rcases h4.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h5d : (8 * p - 7) % 5 ≠ 0 := fun h => by rcases h8.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hp5 : p % 5 = 1 := by
    have hlt : p % 5 < 5 := by omega
    interval_cases h : p % 5 <;> omega
  omega

private theorem reach_of_le (p : ℕ) (hle : p ≤ 10000) (hp : p.Prime) (h2 : (2 * p - 1).Prime)
    (h4 : (4 * p - 3).Prime) (h8 : (8 * p - 7).Prime) (h16 : (16 * p - 15).Prime) (h32 : (32 * p - 31).Prime) :
    ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19 := by
  have hm := mod30_eq p hp h2 h4 h8
  have hpq : p = 30 * (p / 30) + 1 := by omega
  rw [hpq] at hp h2 h4 h8 h16 h32 ⊢
  set q := p / 30
  have hq : q ≤ 333 := by omega
  rcases Nat.lt_or_ge q 30 with h | h
  · exact block_0_29 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 60 with h | h
  · exact block_30_59 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 90 with h | h
  · exact block_60_89 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 120 with h | h
  · exact block_90_119 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 150 with h | h
  · exact block_120_149 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 180 with h | h
  · exact block_150_179 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 210 with h | h
  · exact block_180_209 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 240 with h | h
  · exact block_210_239 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 270 with h | h
  · exact block_240_269 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 300 with h | h
  · exact block_270_299 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  rcases Nat.lt_or_ge q 330 with h | h
  · exact block_300_329 q (by omega) (Nat.lt_succ_iff.mp h) hp h2 h4 h8 h16 h32
  exact block_330_333 q (by omega) hq hp h2 h4 h8 h16 h32

def H1 : Prop := ∀ p : ℕ, p ≤ 10000 → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime → (32 * p - 31).Prime → ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19
def H2 : Prop := ∀ p : ℕ, 10000 < p → p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime → (16 * p - 15).Prime → (32 * p - 31).Prime → ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19

theorem H1_holds : H1 := fun p hle hp h2 h4 h8 h16 h32 => reach_of_le p hle hp h2 h4 h8 h16 h32

theorem main : H1 → H2 → OMA.R_oeis_a087717_R2.H1 := by
  intro h1 h2 p hp hp2 hp4 hp8 hp16 hp32
  rcases Nat.lt_or_ge 10000 p with h | h
  · exact h2 p h hp hp2 hp4 hp8 hp16 hp32
  · exact h1 p h hp hp2 hp4 hp8 hp16 hp32

end OMA.R_oeis_a087717_R2_H1_R1
