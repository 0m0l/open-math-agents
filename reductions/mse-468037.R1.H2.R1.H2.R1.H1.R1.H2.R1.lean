import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

private lemma sigma_prime_pow_geom {q k : ℕ} (hq : q.Prime) :
    (q - 1) * sigma 1 (q ^ k) = q ^ (k + 1) - 1 := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hpos : 1 ≤ q := hq.pos
  zify [hpos, Nat.one_le_pow (k + 1) q hpos]
  exact mul_geom_sum (q : ℤ) (k + 1)

private lemma dvd_pow_sub_one_of_dvd_sigma {q k : ℕ} (hq : q.Prime) (hdvd : 101 ∣ sigma 1 (q ^ k)) :
    101 ∣ q ^ (k + 1) - 1 := by
  rw [← sigma_prime_pow_geom hq]
  exact dvd_mul_of_dvd_right hdvd (q - 1)

private lemma q_ne_101 {q k : ℕ} (hq : q.Prime) (hdvd : 101 ∣ sigma 1 (q ^ k)) : q ≠ 101 := by
  intro heq
  subst heq
  have h := dvd_pow_sub_one_of_dvd_sigma hq hdvd
  have hpos : 1 ≤ (101 : ℕ) ^ (k + 1) := Nat.one_le_pow (k + 1) 101 (by norm_num)
  have h101 : 101 ∣ 101 ^ (k + 1) := dvd_pow_self 101 (Nat.succ_ne_zero k)
  have h1 : 101 ∣ 1 := by
    have := Nat.dvd_sub h101 h
    rwa [Nat.sub_sub_self hpos] at this
  norm_num at h1

/-- Case `q < 101` (forcing `q ∈ {13, 17, 37, 97}`) of `mse-468037.R1.H2.R1.H2.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ q k m : ℕ, q ∈ ([13, 17, 37, 97] : List ℕ) → 5 ≤ k → k % 4 = 1 →
    q.Coprime m → Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) →
    101 ∣ q ^ (k + 1) - 1 → ¬ 101 ∣ sigma 1 (q ^ k)

/-- Case `101 < q` of `mse-468037.R1.H2.R1.H2.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ q k m : ℕ, 101 < q → q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 →
    q.Coprime m → Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) →
    (q : ZMod 101) ^ 50 = 1 → 101 ∣ q ^ (k + 1) - 1 → ¬ 101 ∣ sigma 1 (q ^ k)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q k m hq hq4 hk5 hk4 hcop hodd hperf hres hlist hdvd
  have hpow : 101 ∣ q ^ (k + 1) - 1 := dvd_pow_sub_one_of_dvd_sigma hq hdvd
  have hne : q ≠ 101 := q_ne_101 hq hdvd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1 q k m (hlist hlt) hk5 hk4 hcop hodd hperf hpow hdvd
  · exact h2 q k m hgt hq hq4 hk5 hk4 hcop hodd hperf hres hpow hdvd

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H2_R1
