import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1
import Mathlib

/-! Proth's theorem for `N = 3 * 2 ^ (n + 1) + 1`. If `N` were composite, its least prime factor
`p` has `p ^ 2 ≤ N`. In `ZMod p`, `c = a ^ 3` satisfies `c ^ (2 ^ n) = -1 ≠ 1` and
`c ^ (2 ^ (n + 1)) = 1`, so `c` has order `2 ^ (n + 1)`, which divides `p - 1`. Then
`p ≥ 2 ^ (n + 1) + 1` and `p ^ 2 > N`, a contradiction. -/

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n a hn ha
  by_contra hnp
  have hx4 : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : (3 * 2 ^ (n + 1) + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hpN : (3 * 2 ^ (n + 1) + 1).minFac ∣ 3 * 2 ^ (n + 1) + 1 := Nat.minFac_dvd _
  have hsq : (3 * 2 ^ (n + 1) + 1).minFac ^ 2 ≤ 3 * 2 ^ (n + 1) + 1 :=
    Nat.minFac_sq_le_self (by omega) hnp
  set p := (3 * 2 ^ (n + 1) + 1).minFac with hpdef
  have hp2 : p ≠ 2 := by
    intro h2
    have hev : 2 ∣ 3 * 2 ^ (n + 1) := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) 3
    rw [h2] at hpN
    have := (Nat.dvd_add_right hev).1 hpN
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hb : (f a ^ 3) ^ (2 ^ n) = -1 := by
    rw [← pow_mul, ← map_pow, ha, map_neg, map_one]
  have h1 : ¬ (f a ^ 3) ^ (2 ^ n) = 1 := by
    rw [hb]; exact ZMod.neg_one_ne_one
  have h2 : (f a ^ 3) ^ (2 ^ (n + 1)) = 1 := by
    have e : (f a ^ 3) ^ (2 ^ (n + 1)) = ((f a ^ 3) ^ (2 ^ n)) ^ 2 := by
      rw [← pow_mul (f a ^ 3) (2 ^ n) 2, ← pow_succ (2 : ℕ) n]
    rw [e, hb]; norm_num
  have hord : orderOf (f a ^ 3) = 2 ^ (n + 1) := orderOf_eq_prime_pow h1 h2
  have hc0 : f a ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hb
    exact one_ne_zero (neg_eq_zero.1 hb.symm)
  have hdvd : 2 ^ (n + 1) ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hc0
  have hle : 2 ^ (n + 1) ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  have hle' : 2 ^ (n + 1) + 1 ≤ p := by omega
  have hm := Nat.mul_le_mul hle' hle'
  have hxx := Nat.mul_le_mul_right (2 ^ (n + 1)) hx4
  rw [sq] at hsq
  nlinarith
