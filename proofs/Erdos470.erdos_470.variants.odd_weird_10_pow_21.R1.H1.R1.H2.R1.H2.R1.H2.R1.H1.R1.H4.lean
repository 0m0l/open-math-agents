import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @sanryyuzhe
-- The divisor-sum obstruction below is due to @Necro205.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.lean (via LTS Wiki)

open Finset ArithmeticFunction

private lemma sigma_five_power (k : ℕ) :
    4 * sigma 1 (5 ^ k) + 1 = 5 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change 4 * (∑ i ∈ range (k + 1 + 1), (5 : ℕ) ^ i) + 1 = 5 ^ (k + 1 + 1)
    rw [Finset.sum_range_succ, pow_succ (5 : ℕ) (k + 1)]
    omega

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma numerical_obstruction_five (x c s t u : ℕ)
    (hx : 30517578125 ≤ x)
    (ht : 4 * t + 1 = 5 * x) (hu : 4 * u + 1 = 25 * x)
    (ha : 2 * (5 * (x * c)) < u * s)
    (hd : t * s < 2 * (x * c)) (hs : s < 2 * c)
    (hbound : 5 * (x * c) < 10 ^ 21) : False := by
  have htu : (4 * u + 1) * s = (25 * x) * s :=
    congrArg (fun z : ℕ => z * s) hu
  have htt : (4 * t + 1) * s = (5 * x) * s :=
    congrArg (fun z : ℕ => z * s) ht
  have hratio : 8 * c < 5 * s := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (5 * x) h
    nlinarith only [ha, htu, hm, Nat.zero_le s]
  have hm := Nat.mul_le_mul_left x (show 8 * c + 1 ≤ 5 * s by omega)
  have hxs : x < s := by
    nlinarith only [hd, htt, hm]
  have hc : 15258789063 ≤ c := by omega
  have hp := Nat.mul_le_mul hx hc
  norm_num at hp hbound
  omega

private lemma large_five_impossible (n : ℕ) (hn : n ≠ 0)
    (h16 : 16 ≤ n.factorization 5) (hbound : n < 10 ^ 21)
    (ha : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have p5 : Nat.Prime 5 := by decide
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.factorization 5 = k + 1 :=
    ⟨n.factorization 5 - 1, by omega⟩
  let c : ℕ := n / 5 ^ n.factorization 5
  have hc : 0 < c := Nat.ordCompl_pos 5 hn
  have hcop : Nat.Coprime 5 c := Nat.coprime_ordCompl p5 hn
  have hnc : n = (5 : ℕ) ^ (k + 1) * c := by
    have h : (5 : ℕ) ^ n.factorization 5 * c = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 5
    rw [hk] at h
    exact h.symm
  have hnx : n = 5 * ((5 : ℕ) ^ k * c) := by
    rw [hnc, pow_succ]
    ring
  have hx : 30517578125 ≤ (5 : ℕ) ^ k :=
    (by norm_num : 30517578125 ≤ (5 : ℕ) ^ 15).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hdp : 0 < (5 : ℕ) ^ k * c := by positivity
  have hcm : c ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    constructor
    · refine ⟨5 * (5 : ℕ) ^ k, ?_⟩
      rw [hnx]
      ring
    · have hle := Nat.mul_le_mul_right c (show 1 ≤ (5 : ℕ) ^ k by omega)
      simp only [one_mul] at hle
      rw [hnx]
      omega
  have hdm : (5 : ℕ) ^ k * c ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    constructor
    · refine ⟨5, ?_⟩
      rw [hnx, mul_comm 5 ((5 : ℕ) ^ k * c)]
    · rw [hnx]
      omega
  have hs : sigma 1 c < 2 * c := deficient_sigma hc.ne' (hd c hcm)
  have hdef := deficient_sigma hdp.ne' (hd _ hdm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)] at hdef
  have hAb : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hm : sigma 1 n = sigma 1 (5 ^ (k + 1)) * sigma 1 c := by
    rw [hnc]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k + 1))
  rw [hm, hnx] at hAb
  rw [hnx] at hbound
  have ht : 4 * sigma 1 (5 ^ k) + 1 = 5 * (5 : ℕ) ^ k := by
    calc
      _ = 5 ^ (k + 1) := sigma_five_power k
      _ = _ := by rw [pow_succ]; ring
  have hu : 4 * sigma 1 (5 ^ (k + 1)) + 1 = 25 * (5 : ℕ) ^ k := by
    calc
      _ = 5 ^ (k + 1 + 1) := sigma_five_power (k + 1)
      _ = _ := by rw [pow_succ, pow_succ (5 : ℕ) k]; ring
  exact numerical_obstruction_five (5 ^ k) c (sigma 1 c) (sigma 1 (5 ^ k))
    (sigma 1 (5 ^ (k + 1))) hx ht hu hAb hdef hs hbound

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro b q j _ _ h16 hb hq _ _ _
  dsimp only
  intro hbound _ ha hd
  exfalso
  have hb0 : b ≠ 0 := by omega
  have hn : b * q ^ (j + 2) ≠ 0 := mul_ne_zero hb0 (pow_ne_zero _ hq.ne_zero)
  have p5 : Nat.Prime 5 := by decide
  have hpow : (5 : ℕ) ^ 16 ∣ b := (p5.pow_dvd_iff_le_factorization hb0).2 h16
  have hdvd : b ∣ b * q ^ (j + 2) := dvd_mul_right b _
  have h16n : 16 ≤ (b * q ^ (j + 2)).factorization 5 :=
    (p5.pow_dvd_iff_le_factorization hn).1 (hpow.trans hdvd)
  exact large_five_impossible _ hn h16n hbound ha hd
