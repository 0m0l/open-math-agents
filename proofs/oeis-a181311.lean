import OMAStatements.S_oeis_a181311

open OMA.S_oeis_a181311

namespace OMA.P_oeis_a181311

/-! ## Basic constants and `σ` helpers -/

private abbrev σ (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def N : ℕ := 46846800
private def S : ℕ := 219477024
private def D : ℕ := 45
private def B : ℕ := 10000
private def U0 : ℕ := 1000000
private def T : ℕ := 3164095
private def uBig : ℕ := 9439

private def mulCeil (a u : ℕ) : ℕ := (a * u + B - 1) / B

private lemma mul_le_mulCeil_mul (a u : ℕ) : a * u ≤ mulCeil a u * B := by
  unfold mulCeil B
  omega

private lemma sigma_one : σ 1 = 1 := by
  simp [σ]

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    σ (a * b) = σ a * σ b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_sum {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    σ (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  simp [σ, ArithmeticFunction.sigma_apply_prime_pow hp]

private lemma sigma_prime_pow_mul_sub {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    (p - 1) * σ (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_prime_pow_sum hp]
  have hp1 : 1 ≤ p := hp.one_le
  induction e with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hmul : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have h1 : (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by
        rw [← add_mul]
      rw [one_mul, Nat.sub_add_cancel hp1] at h1
      rw [h1]
      ring
    omega

private lemma sigma_prime_pow_eq {p e sp : ℕ} (hp : Nat.Prime p)
    (h : (p - 1) * sp + 1 = p ^ (e + 1)) : σ (p ^ e) = sp := by
  have h0 := sigma_prime_pow_mul_sub hp e
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have heq : (p - 1) * σ (p ^ e) = (p - 1) * sp := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos heq

private lemma sigma_prime_pow_le {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    (p - 1) * σ (p ^ e) ≤ p * p ^ e := by
  have h := sigma_prime_pow_mul_sub hp e
  rw [pow_succ'] at h
  omega

private lemma sigma_prime_val {p : ℕ} (hp : Nat.Prime p) : σ p = p + 1 := by
  have h := sigma_prime_pow_sum hp 1
  simp [Finset.sum_range_succ] at h
  omega

private lemma sigma_mul_ge {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    k * σ a ≤ σ (a * k) := by
  have ha0 : a ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hak0 : a * k ≠ 0 := mul_ne_zero ha0 hk0
  simp only [σ, ArithmeticFunction.sigma_apply, pow_one]
  have hsub : a.divisors.image (k * ·) ⊆ (a * k).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨?_, hak0⟩
    rcases hd.1 with ⟨c, hc⟩
    exact ⟨c, by rw [hc]; ring⟩
  have hinj : Set.InjOn (k * ·) (a.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
  calc
    k * ∑ d ∈ a.divisors, d = ∑ d ∈ a.divisors, k * d := Finset.mul_sum ..
    _ = ∑ x ∈ a.divisors.image (k * ·), x := (Finset.sum_image (f := id) hinj).symm
    _ ≤ ∑ x ∈ (a * k).divisors, x := Finset.sum_le_sum_of_subset hsub

/-! ## Factorized evaluation helper for Part A and Part B -/

private def prodFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFac rest

private def sigmaFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => ((p ^ (e + 1) - 1) / (p - 1)) * sigmaFac rest

private lemma coprime_prodFac_of_lt {p : ℕ} (hp : Nat.Prime p) :
    ∀ fac : List (ℕ × ℕ),
      (∀ q e, (q, e) ∈ fac → Nat.Prime q ∧ p < q) →
      Nat.Coprime p (prodFac fac)
  | [], _ => Nat.coprime_one_right p
  | (q, e) :: rest, h => by
    have hq : Nat.Prime q ∧ p < q := h q e (List.mem_cons_self ..)
    have hne : p ≠ q := by omega
    have hcpq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq.1).mp hd)
    have hrest : Nat.Coprime p (prodFac rest) :=
      coprime_prodFac_of_lt hp rest fun r f hr => h r f (List.mem_cons_of_mem _ hr)
    exact (hcpq.pow_right e).mul_right hrest

private lemma sigma_prodFac :
    ∀ fac : List (ℕ × ℕ),
      fac.Pairwise (fun a b => a.1 < b.1) →
      (∀ q e, (q, e) ∈ fac → Nat.Prime q) →
      σ (prodFac fac) = sigmaFac fac
  | [], _, _ => sigma_one
  | (p, e) :: rest, hpair, hprime => by
    have hp : Nat.Prime p := hprime p e (List.mem_cons_self ..)
    have hpw := List.pairwise_cons.mp hpair
    have hcop : Nat.Coprime (p ^ e) (prodFac rest) := by
      refine (coprime_prodFac_of_lt hp rest ?_).pow_left e
      intro q f hqf
      exact ⟨hprime q f (List.mem_cons_of_mem _ hqf), hpw.1 (q, f) hqf⟩
    have hsp : σ (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
      have hsub := sigma_prime_pow_mul_sub hp e
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have heq : (p - 1) * σ (p ^ e) = p ^ (e + 1) - 1 := by omega
      rw [← heq, Nat.mul_div_cancel_left _ hpos]
    have hrest : σ (prodFac rest) = sigmaFac rest :=
      sigma_prodFac rest hpw.2 fun q f hqf => hprime q f (List.mem_cons_of_mem _ hqf)
    simp only [prodFac, sigmaFac]
    rw [sigma_mul_of_coprime hcop, hsp, hrest]

private lemma prime_dvd_prodFac_le {k : ℕ} :
    ∀ fac : List (ℕ × ℕ),
      (∀ q e, (q, e) ∈ fac → Nat.Prime q ∧ q ≤ k) →
      ∀ p : ℕ, Nat.Prime p → p ∣ prodFac fac → p ≤ k
  | [], _, p, hp, hd => by
    simp only [prodFac] at hd
    exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  | (q, e) :: rest, h, p, hp, hd => by
    simp only [prodFac] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hq := h q e (List.mem_cons_self ..)
      have hpq : p ∣ q := hp.dvd_of_dvd_pow h1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1).mp hpq
      omega
    · exact prime_dvd_prodFac_le rest (fun r f hr => h r f (List.mem_cons_of_mem _ hr)) p hp h2

/-! ## Part A: Factorization, `σ(46846800)`, and `p < log 46846800` -/

private def facN : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2)]

private lemma prodFac_N : prodFac facN = N := by decide

private lemma sigma_N : σ N = S := by
  rw [← prodFac_N]
  have h : σ (prodFac facN) = sigmaFac facN := by
    apply sigma_prodFac
    · decide
    · intro q e hqe
      simp only [facN, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqe
      rcases hqe with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        norm_num
  rw [h]
  decide

private lemma prime_dvd_N_le {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ N) : p ≤ 13 := by
  rw [← prodFac_N] at hd
  refine prime_dvd_prodFac_le facN ?_ p hp hd
  intro q e hqe
  simp only [facN, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqe
  rcases hqe with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact ⟨by norm_num, by omega⟩

private lemma primeFactors_N_lt_log :
    ∀ p : ℕ, p ∈ N.primeFactors → (p : ℝ) < Real.log (N : ℝ) := by
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_le : p ≤ 13 := prime_dvd_N_le hp_prime hp_dvd
  have h13 : (13 : ℝ) < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num [N])]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 13 = (Real.exp 1) ^ (13 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp 1) ^ (13 : ℕ) < (3 : ℝ) ^ (13 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h3 : (3 : ℝ) ^ (13 : ℕ) < (N : ℝ) := by norm_num [N]
    exact lt_trans hlt h3
  have hpR : (p : ℝ) ≤ 13 := by exact_mod_cast hp_le
  exact lt_of_le_of_lt hpR h13

/-! ## Part B: `∀ p, Nat.Prime p → ¬ IsHighlyAbundant (N * p)` -/

private lemma not_ha_of_witness {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hs : σ n ≤ σ m) :
    ¬ IsHighlyAbundant n := by
  intro hha
  have hlt : σ m < σ n := hha.2 m hm1 hmn
  omega

private def facA : List (ℕ × ℕ) := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]

private lemma sigma_21621600 : σ 21621600 = 104993280 := by
  have hprod : prodFac facA = 21621600 := by decide
  rw [← hprod]
  have h : σ (prodFac facA) = sigmaFac facA := by
    apply sigma_prodFac
    · decide
    · intro q e hqe
      simp only [facA, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqe
      rcases hqe with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        norm_num
  rw [h]
  decide

private lemma not_ha_mul_large_prime {p : ℕ} (hp : Nat.Prime p) (hp41 : 41 ≤ p) :
    ¬ IsHighlyAbundant (N * p) := by
  have hcop : Nat.Coprime N p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hle := prime_dvd_N_le hp hd
    omega
  have hsNp : σ (N * p) = S * (p + 1) := by
    rw [sigma_mul_of_coprime hcop, sigma_N, sigma_prime_val hp]
  set k := (13 * p - 1) / 6
  set m := 21621600 * k
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hmn : m < N * p := by
    show 21621600 * ((13 * p - 1) / 6) < 46846800 * p
    omega
  have hsm : σ (N * p) ≤ σ m := by
    have hge : k * σ 21621600 ≤ σ m := sigma_mul_ge (by omega) hk1
    rw [sigma_21621600] at hge
    rw [hsNp]
    have h6k : 13 * p - 6 ≤ 6 * k := by omega
    have hcalc : S * (p + 1) ≤ k * 104993280 := by
      show 219477024 * (p + 1) ≤ k * 104993280
      omega
    exact le_trans hcalc hge
  exact not_ha_of_witness hm1 hmn hsm

private lemma not_ha_via_fac {p : ℕ} (facNp facW : List (ℕ × ℕ))
    (hp_prod : prodFac facNp = N * p)
    (hp_pair : facNp.Pairwise (fun a b => a.1 < b.1))
    (hp_pr : ∀ q e, (q, e) ∈ facNp → Nat.Prime q)
    (hw_pair : facW.Pairwise (fun a b => a.1 < b.1))
    (hw_pr : ∀ q e, (q, e) ∈ facW → Nat.Prime q)
    (hw1 : 1 ≤ prodFac facW)
    (hwlt : prodFac facW < N * p)
    (hs : sigmaFac facNp ≤ sigmaFac facW) :
    ¬ IsHighlyAbundant (N * p) := by
  refine not_ha_of_witness hw1 hwlt ?_
  rw [← hp_prod, sigma_prodFac facNp hp_pair hp_pr, sigma_prodFac facW hw_pair hw_pr]
  exact hs

private lemma prime_of_mem_small {q : ℕ}
    (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨
          q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41) :
    Nat.Prime q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma not_ha_mul_small_prime {p : ℕ} (hp : Nat.Prime p) (hp41 : p < 41) :
    ¬ IsHighlyAbundant (N * p) := by
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_ha_via_fac
      [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2)]
      [(2, 3), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 2)]
      [(2, 5), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 3), (7, 1), (11, 1), (13, 2)]
      [(2, 4), (3, 4), (5, 2), (7, 2), (11, 1), (13, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 2)]
      [(2, 5), (3, 4), (5, 3), (7, 1), (11, 1), (13, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 2), (13, 2)]
      [(2, 7), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 3)]
      [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (23, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (17, 1)]
      [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (29, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (19, 1)]
      [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (41, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (23, 1)]
      [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (29, 1)]
      [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (31, 1)]
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)
  · exact not_ha_via_fac
      [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (37, 1)]
      [(2, 7), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1)]
      (by decide) (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by intro q e h; simp at h; rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
      (by decide) (by decide) (by decide)

private lemma not_ha_mul_prime (p : ℕ) (hp : Nat.Prime p) :
    ¬ IsHighlyAbundant (N * p) := by
  by_cases h41 : 41 ≤ p
  · exact not_ha_mul_large_prime hp h41
  · exact not_ha_mul_small_prime hp (by omega)

/-! ## Part C: Colossal-abundancy branch-and-bound proof that `N = 46846800` is highly abundant -/

private def PrimeBound (n u : ℕ) : Prop :=
  (B * σ n) ^ D ≤ u ^ D * n ^ (D + 1)

private def Ok (m u : ℕ) : Prop :=
  (U0 * σ m) ^ D ≤ u ^ D * m ^ (D + 1)

private lemma PrimeBound_mono {n u1 u2 : ℕ} (h : PrimeBound n u1) (hle : u1 ≤ u2) :
    PrimeBound n u2 :=
  le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle D))

private lemma Ok_one : Ok 1 U0 := by
  simp [Ok]

private lemma Ok_mul_PrimeBound {m n a u : ℕ} (hcop : Nat.Coprime m n)
    (hm : Ok m a) (hn : PrimeBound n u) : Ok (m * n) (mulCeil a u) := by
  unfold Ok PrimeBound at *
  have hBpos : 0 < B ^ D := by decide
  have h1 : (U0 * σ (m * n)) ^ D * B ^ D = (U0 * σ m) ^ D * (B * σ n) ^ D := by
    rw [sigma_mul_of_coprime hcop]
    ring
  have h2 : (U0 * σ m) ^ D * (B * σ n) ^ D ≤
      (a ^ D * m ^ (D + 1)) * (u ^ D * n ^ (D + 1)) :=
    Nat.mul_le_mul hm hn
  have h3 : (a ^ D * m ^ (D + 1)) * (u ^ D * n ^ (D + 1)) =
      (a * u) ^ D * (m * n) ^ (D + 1) := by
    ring
  have h4 : (a * u) ^ D * (m * n) ^ (D + 1) ≤
      (mulCeil a u * B) ^ D * (m * n) ^ (D + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mul_le_mulCeil_mul a u) D)
  have h5 : (mulCeil a u * B) ^ D * (m * n) ^ (D + 1) =
      (mulCeil a u ^ D * (m * n) ^ (D + 1)) * B ^ D := by
    ring
  have htot : (U0 * σ (m * n)) ^ D * B ^ D ≤
      (mulCeil a u ^ D * (m * n) ^ (D + 1)) * B ^ D := by
    omega
  exact Nat.le_of_mul_le_mul_right htot hBpos

private lemma PrimeBound_mul_B {a b u : ℕ} (hcop : Nat.Coprime a b)
    (ha : PrimeBound a u) (hb : PrimeBound b B) : PrimeBound (a * b) u := by
  unfold PrimeBound at *
  have hBpos : 0 < B ^ D := by decide
  have h1 : (B * σ (a * b)) ^ D * B ^ D = (B * σ a) ^ D * (B * σ b) ^ D := by
    rw [sigma_mul_of_coprime hcop]
    ring
  have h2 : (B * σ a) ^ D * (B * σ b) ^ D ≤
      (u ^ D * a ^ (D + 1)) * (B ^ D * b ^ (D + 1)) :=
    Nat.mul_le_mul ha hb
  have h3 : (u ^ D * a ^ (D + 1)) * (B ^ D * b ^ (D + 1)) =
      (u ^ D * (a * b) ^ (D + 1)) * B ^ D := by
    ring
  have htot : (B * σ (a * b)) ^ D * B ^ D ≤
      (u ^ D * (a * b) ^ (D + 1)) * B ^ D := by
    omega
  exact Nat.le_of_mul_le_mul_right htot hBpos

private lemma T_threshold : T ^ D * N ^ (D + 1) < (U0 * S) ^ D := by decide

private lemma sigma_lt_S_of_Ok {m u : ℕ} (hm : m < N) (hok : Ok m u) (hu : u ≤ T) :
    σ m < S := by
  have h1 : (U0 * σ m) ^ D ≤ u ^ D * m ^ (D + 1) := hok
  have h2 : u ^ D * m ^ (D + 1) ≤ T ^ D * N ^ (D + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hu D) (Nat.pow_le_pow_left (le_of_lt hm) (D + 1))
  have hlt : (U0 * σ m) ^ D < (U0 * S) ^ D := lt_of_le_of_lt (le_trans h1 h2) T_threshold
  have hU : U0 * σ m < U0 * S := lt_of_pow_lt_pow_left₀ D (Nat.zero_le _) hlt
  exact Nat.lt_of_mul_lt_mul_left hU

private lemma sigma_lt_S_of_Ok_pair {m1 m2 u1 u2 : ℕ} (hcop : Nat.Coprime m1 m2)
    (hmn : m1 * m2 < N) (h1 : Ok m1 u1) (h2 : Ok m2 u2) (hu : u1 * u2 ≤ T * U0) :
    σ (m1 * m2) < S := by
  have hUpos : 0 < U0 ^ D := by decide
  have ha : (U0 * σ (m1 * m2)) ^ D * U0 ^ D = (U0 * σ m1) ^ D * (U0 * σ m2) ^ D := by
    rw [sigma_mul_of_coprime hcop]
    ring
  have hb : (U0 * σ m1) ^ D * (U0 * σ m2) ^ D ≤
      (u1 ^ D * m1 ^ (D + 1)) * (u2 ^ D * m2 ^ (D + 1)) :=
    Nat.mul_le_mul h1 h2
  have hc : (u1 ^ D * m1 ^ (D + 1)) * (u2 ^ D * m2 ^ (D + 1)) =
      (u1 * u2) ^ D * (m1 * m2) ^ (D + 1) := by
    ring
  have hd : (u1 * u2) ^ D * (m1 * m2) ^ (D + 1) ≤
      (T * U0) ^ D * (m1 * m2) ^ (D + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu D)
  have he : (T * U0) ^ D * (m1 * m2) ^ (D + 1) =
      (T ^ D * (m1 * m2) ^ (D + 1)) * U0 ^ D := by
    ring
  have hokT : Ok (m1 * m2) T := by
    unfold Ok
    have htot : (U0 * σ (m1 * m2)) ^ D * U0 ^ D ≤
        (T ^ D * (m1 * m2) ^ (D + 1)) * U0 ^ D := by
      omega
    exact Nat.le_of_mul_le_mul_right htot hUpos
  exact sigma_lt_S_of_Ok hmn hokT le_rfl

private lemma PrimeBound_prime_pow_tail {p e eTail u : ℕ} (hp : Nat.Prime p)
    (he : eTail ≤ e) (hineq : (B * p) ^ D ≤ (u * (p - 1)) ^ D * p ^ eTail) :
    PrimeBound (p ^ e) u := by
  unfold PrimeBound
  have hpm1 : 0 < (p - 1) ^ D := Nat.pow_pos (Nat.sub_pos_of_lt hp.one_lt)
  have h1 : (p - 1) ^ D * (B * σ (p ^ e)) ^ D = (B * ((p - 1) * σ (p ^ e))) ^ D := by
    ring
  have h2 : (B * ((p - 1) * σ (p ^ e))) ^ D ≤ (B * (p * p ^ e)) ^ D :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left B (sigma_prime_pow_le hp e)) D
  have h3 : (B * (p * p ^ e)) ^ D = (B * p) ^ D * (p ^ e) ^ D := by
    ring
  have h4 : (B * p) ^ D * (p ^ e) ^ D ≤ ((u * (p - 1)) ^ D * p ^ eTail) * (p ^ e) ^ D :=
    Nat.mul_le_mul_right _ hineq
  have hpe : p ^ eTail ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have h5 : ((u * (p - 1)) ^ D * p ^ eTail) * (p ^ e) ^ D ≤
      ((u * (p - 1)) ^ D * p ^ e) * (p ^ e) ^ D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpe)
  have h6 : ((u * (p - 1)) ^ D * p ^ e) * (p ^ e) ^ D =
      (p - 1) ^ D * (u ^ D * (p ^ e) ^ (D + 1)) := by
    rw [pow_succ']
    ring
  have htot : (p - 1) ^ D * (B * σ (p ^ e)) ^ D ≤
      (p - 1) ^ D * (u ^ D * (p ^ e) ^ (D + 1)) := by
    omega
  exact Nat.le_of_mul_le_mul_left htot hpm1

private lemma big_prime_ineq : (41 * B) ^ D ≤ (40 * uBig) ^ D * 41 := by decide

private lemma PrimeBound_big_prime_pow {p e : ℕ} (hp : Nat.Prime p) (hp41 : 41 ≤ p) (he : 1 ≤ e) :
    PrimeBound (p ^ e) uBig := by
  unfold PrimeBound
  have h40 : 0 < 40 ^ D := by decide
  have hpm1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hratio : 40 * σ (p ^ e) ≤ 41 * p ^ e := by
    have h1 := sigma_prime_pow_le hp e
    have h2 : 40 * p ≤ 41 * (p - 1) := by omega
    have h3 : (p - 1) * (40 * σ (p ^ e)) ≤ (p - 1) * (41 * p ^ e) := by
      calc
        (p - 1) * (40 * σ (p ^ e)) = 40 * ((p - 1) * σ (p ^ e)) := by ring
        _ ≤ 40 * (p * p ^ e) := Nat.mul_le_mul_left 40 h1
        _ = (40 * p) * p ^ e := by ring
        _ ≤ (41 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
        _ = (p - 1) * (41 * p ^ e) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpm1
  have h1 : 40 ^ D * (B * σ (p ^ e)) ^ D = (B * (40 * σ (p ^ e))) ^ D := by ring
  have h2 : (B * (40 * σ (p ^ e))) ^ D ≤ (B * (41 * p ^ e)) ^ D :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left B hratio) D
  have h3 : (B * (41 * p ^ e)) ^ D = (41 * B) ^ D * (p ^ e) ^ D := by ring
  have h4 : (41 * B) ^ D * (p ^ e) ^ D ≤ ((40 * uBig) ^ D * 41) * (p ^ e) ^ D :=
    Nat.mul_le_mul_right _ big_prime_ineq
  have h41_le : 41 ≤ p ^ e := le_trans hp41 (Nat.le_self_pow (by omega) p)
  have h5 : ((40 * uBig) ^ D * 41) * (p ^ e) ^ D ≤ ((40 * uBig) ^ D * p ^ e) * (p ^ e) ^ D :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h41_le)
  have h6 : ((40 * uBig) ^ D * p ^ e) * (p ^ e) ^ D =
      40 ^ D * (uBig ^ D * (p ^ e) ^ (D + 1)) := by
    rw [pow_succ']
    ring
  have htot : 40 ^ D * (B * σ (p ^ e)) ^ D ≤ 40 ^ D * (uBig ^ D * (p ^ e) ^ (D + 1)) := by
    omega
  exact Nat.le_of_mul_le_mul_left htot h40

private lemma PrimeBound_all_big :
    ∀ m : ℕ, 1 ≤ m → (∀ q : ℕ, Nat.Prime q → q ∣ m → 41 ≤ q) →
      PrimeBound m B ∧ (1 < m → PrimeBound m uBig) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hbig
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨?_, fun h => by omega⟩
      simp [PrimeBound]
    · have h1m : 1 < m := by omega
      have hp_ex : ∃ p, Nat.Prime p ∧ p ∣ m := Nat.exists_prime_and_dvd (by omega)
      rcases hp_ex with ⟨p, hp, hpd⟩
      have hp41 : 41 ≤ p := hbig p hp hpd
      set e := m.factorization p
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
        have hm0 : m ≠ 0 := by omega
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩
        have hpos : 0 < m.factorization p := Nat.Prime.factorization_pos_of_dvd hp hm0 hpd
        omega
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hm_eq : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hcop : Nat.Coprime (p ^ e) m' := by
        have hcop_base : Nat.Coprime p m' := by
          refine hp.coprime_iff_not_dvd.mpr ?_
          intro hpm'
          have hpe1 : p ^ (e + 1) ∣ m := by
            rw [← hm_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpm'
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
          omega
        exact hcop_base.pow_left e
      have hm'1 : 1 ≤ m' :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (Nat.pow_pos hp.pos)
      have hpe_gt1 : 1 < p ^ e := by
        have : 41 ≤ p ^ e := le_trans hp41 (Nat.le_self_pow (by omega) p)
        omega
      have hm'_lt : m' < m := by
        rw [← hm_eq]
        calc
          m' = 1 * m' := (one_mul m').symm
          _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm'1
      have hbig' : ∀ q, Nat.Prime q → q ∣ m' → 41 ≤ q := by
        intro q hq hqd
        exact hbig q hq (dvd_trans hqd ⟨p ^ e, by rw [mul_comm, hm_eq]⟩)
      have hrec := (ih m' hm'_lt hm'1 hbig').1
      have hpb_pe : PrimeBound (p ^ e) uBig := PrimeBound_big_prime_pow hp hp41 he1
      have hpb_m : PrimeBound m uBig := by
        rw [← hm_eq]
        exact PrimeBound_mul_B hcop hpb_pe hrec
      exact ⟨PrimeBound_mono hpb_m (by decide), fun _ => hpb_m⟩

/-! ## Prime table, validity checker, and branch-and-bound DFS -/

private structure Entry where
  e : ℕ
  pe : ℕ
  sp : ℕ
  u : ℕ

private structure PrimeData where
  p : ℕ
  M : ℕ
  remMax : ℕ
  eTail : ℕ
  uTail : ℕ
  entries : List Entry

private def allPrimeData : List PrimeData :=
  [ { p := 37, M := 10000, remMax := 3346941, eTail := 2, uTail := 8754,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 37, 38, 9479⟩] },
    { p := 31, M := 10000, remMax := 3346941, eTail := 2, uTail := 8871,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 31, 32, 9565⟩] },
    { p := 29, M := 10000, remMax := 3346941, eTail := 2, uTail := 8918,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 29, 30, 9599⟩] },
    { p := 23, M := 10000, remMax := 3346941, eTail := 2, uTail := 9095,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 23, 24, 9733⟩] },
    { p := 19, M := 10000, remMax := 3346941, eTail := 2, uTail := 9261,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 19, 20, 9860⟩] },
    { p := 17, M := 10000, remMax := 3346941, eTail := 2, uTail := 9368,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 17, 18, 9943⟩] },
    { p := 13, M := 10173, remMax := 3346941, eTail := 3, uTail := 9131,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 13, 14, 10173⟩, ⟨2, 169, 183, 9662⟩] },
    { p := 11, M := 10343, remMax := 3290023, eTail := 3, uTail := 9375,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 11, 12, 10343⟩, ⟨2, 121, 133, 9881⟩] },
    { p := 7,  M := 10945, remMax := 3180917, eTail := 3, uTail := 10248,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 7, 8, 10945⟩, ⟨2, 49, 57, 10669⟩] },
    { p := 5,  M := 11579, remMax := 2906274, eTail := 4, uTail := 10834,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 5, 6, 11579⟩, ⟨2, 25, 31, 11545⟩,
                  ⟨3, 125, 156, 11211⟩] },
    { p := 3,  M := 13769, remMax := 2509952, eTail := 6, uTail := 12957,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 3, 4, 13012⟩, ⟨2, 9, 13, 13757⟩,
                  ⟨3, 27, 40, 13769⟩, ⟨4, 81, 121, 13549⟩, ⟨5, 243, 364, 13259⟩] },
    { p := 2,  M := 18229, remMax := 1822900, eTail := 10, uTail := 17145,
      entries := [⟨0, 1, 1, 10000⟩, ⟨1, 2, 3, 14771⟩, ⟨2, 4, 7, 16970⟩,
                  ⟨3, 8, 15, 17904⟩, ⟨4, 16, 31, 18218⟩, ⟨5, 32, 63, 18229⟩,
                  ⟨6, 64, 127, 18092⟩, ⟨7, 128, 255, 17886⟩, ⟨8, 256, 511, 17647⟩,
                  ⟨9, 512, 1023, 17395⟩] } ]

private def checkEntries (p M : ℕ) : ℕ → List Entry → Bool
  | _, [] => true
  | idx, ent :: rest =>
    decide (ent.e = idx ∧ ent.pe = p ^ idx ∧
      (p - 1) * ent.sp + 1 = p ^ (idx + 1) ∧
      (B * ent.sp) ^ D ≤ ent.u ^ D * ent.pe ^ (D + 1) ∧
      ent.u ≤ M) &&
    checkEntries p M (idx + 1) rest

private def nextRemMax : List PrimeData → ℕ
  | [] => U0
  | d :: _ => d.remMax

private def checkPrimeDataList : List PrimeData → Bool
  | [] => true
  | d :: rest =>
    decide (d.entries.length = d.eTail ∧
      d.uTail ≤ d.M ∧
      (B * d.p) ^ D ≤ (d.uTail * (d.p - 1)) ^ D * d.p ^ d.eTail ∧
      d.remMax = mulCeil (nextRemMax rest) d.M) &&
    checkEntries d.p d.M 0 d.entries &&
    checkPrimeDataList rest

private lemma checkPrimeDataList_ok : checkPrimeDataList allPrimeData = true := by decide

private lemma allPrimeData_primes :
    ∀ d ∈ allPrimeData, Nat.Prime d.p := by
  intro d hd
  simp only [allPrimeData, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma allPrimeData_nodup :
    (allPrimeData.map (·.p)).Nodup := by decide

private lemma mem_allPrimeData_of_prime_le_37 {q : ℕ} (hq : Nat.Prime q) (hq37 : q ≤ 37) :
    q ∈ allPrimeData.map (·.p) := by
  interval_cases q <;> first | decide | exact absurd hq (by decide)

private lemma checkEntries_lookup {p M : ℕ} (hp : Nat.Prime p) :
    ∀ (idx : ℕ) (es : List Entry),
      checkEntries p M idx es = true →
      ∀ e : ℕ, idx ≤ e → e < idx + es.length →
        ∃ ent ∈ es, ent.e = e ∧ ent.pe = p ^ e ∧ ent.sp = σ (p ^ e) ∧
          PrimeBound (p ^ e) ent.u ∧ ent.u ≤ M
  | idx, [], _, e, hle, hlt => by simp at hlt; omega
  | idx, ent :: rest, hchk, e, hle, hlt => by
    simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨he_eq, hpe_eq, hsp_eq, hpb_eq, huM⟩, hrest⟩
    by_cases hidx : e = idx
    · subst hidx
      refine ⟨ent, List.mem_cons_self .., he_eq, hpe_eq, ?_, ?_, huM⟩
      · exact (sigma_prime_pow_eq hp hsp_eq).symm
      · unfold PrimeBound
        have hsp := sigma_prime_pow_eq hp hsp_eq
        rw [hsp, ← hpe_eq]
        exact hpb_eq
    · have hle' : idx + 1 ≤ e := by omega
      have hlt' : e < (idx + 1) + rest.length := by simp at hlt; omega
      rcases checkEntries_lookup hp (idx + 1) rest hrest e hle' hlt' with
        ⟨ent', hmem', h1, h2, h3, h4, h5⟩
      exact ⟨ent', List.mem_cons_of_mem _ hmem', h1, h2, h3, h4, h5⟩

private lemma primeData_PrimeBound_M {d : PrimeData} (hp : Nat.Prime d.p)
    (hlen : d.entries.length = d.eTail)
    (huTail : d.uTail ≤ d.M)
    (htail : (B * d.p) ^ D ≤ (d.uTail * (d.p - 1)) ^ D * d.p ^ d.eTail)
    (hents : checkEntries d.p d.M 0 d.entries = true)
    (e : ℕ) : PrimeBound (d.p ^ e) d.M := by
  by_cases hlt : e < d.eTail
  · have hlt' : e < 0 + d.entries.length := by omega
    rcases checkEntries_lookup hp 0 d.entries hents e (Nat.zero_le e) hlt' with
      ⟨ent, _, _, _, _, hpb, huM⟩
    exact PrimeBound_mono hpb huM
  · have hge : d.eTail ≤ e := by omega
    exact PrimeBound_mono (PrimeBound_prime_pow_tail hp hge htail) huTail

private lemma primeData_Ok_remMax :
    ∀ ds : List PrimeData,
      checkPrimeDataList ds = true →
      (∀ d ∈ ds, Nat.Prime d.p) →
      (ds.map (·.p)).Nodup →
      ∀ m : ℕ, 1 ≤ m → (∀ q, Nat.Prime q → q ∣ m → q ∈ ds.map (·.p)) →
        Ok m (nextRemMax ds)
  | [], _, _, _, m, hm1, hsupp => by
    have hm_eq : m = 1 := by
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨q, hq, hqd⟩
      have hmem := hsupp q hq hqd
      simp at hmem
    subst hm_eq
    exact Ok_one
  | d :: rest, hchk, hpr, hnodup, m, hm1, hsupp => by
    simp only [checkPrimeDataList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hlen, huTail, htail, hrem⟩, hents⟩, hrest⟩
    have hp : Nat.Prime d.p := hpr d (List.mem_cons_self ..)
    have hnodup' := List.nodup_cons.mp hnodup
    set e := m.factorization d.p
    have hpe_dvd : d.p ^ e ∣ m := Nat.ordProj_dvd m d.p
    set m' := m / d.p ^ e
    have hm_eq : m' * d.p ^ e = m := by
      rw [mul_comm]
      exact Nat.mul_div_cancel' hpe_dvd
    have hm'1 : 1 ≤ m' :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (Nat.pow_pos hp.pos)
    have hnot_dvd : ¬ d.p ∣ m' := by
      intro hpm'
      have hpe1 : d.p ^ (e + 1) ∣ m := by
        rw [← hm_eq, pow_succ, mul_comm m' (d.p ^ e)]
        exact mul_dvd_mul_left (d.p ^ e) hpm'
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
      omega
    have hcop : Nat.Coprime m' (d.p ^ e) :=
      ((hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e).symm
    have hsupp' : ∀ q, Nat.Prime q → q ∣ m' → q ∈ rest.map (·.p) := by
      intro q hq hqd
      have hqd_m : q ∣ m := dvd_trans hqd ⟨d.p ^ e, hm_eq.symm⟩
      have hmem := hsupp q hq hqd_m
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem_rest
      · exact absurd hqd hnot_dvd
      · exact hmem_rest
    have hOk_m' : Ok m' (nextRemMax rest) :=
      primeData_Ok_remMax rest hrest (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
        hnodup'.2 m' hm'1 hsupp'
    have hpb_pe : PrimeBound (d.p ^ e) d.M :=
      primeData_PrimeBound_M hp hlen huTail htail hents e
    have hOk_m : Ok m (mulCeil (nextRemMax rest) d.M) := by
      rw [← hm_eq]
      exact Ok_mul_PrimeBound hcop hOk_m' hpb_pe
    simp only [nextRemMax, hrem]
    exact hOk_m

private def checkDFS : List PrimeData → ℕ → ℕ → ℕ → Bool
  | [], curM, curS, _ => decide (curM ≥ N ∨ curS < S)
  | d :: rest, curM, curS, curU =>
    if curM ≥ N then true
    else if curU * d.remMax ≤ T * U0 then true
    else
      decide (mulCeil curU d.uTail * nextRemMax rest ≤ T * U0) &&
      d.entries.all fun ent =>
        checkDFS rest (curM * ent.pe) (curS * ent.sp) (mulCeil curU ent.u)

private lemma checkDFS_ok : checkDFS allPrimeData 1 1 U0 = true := by decide

private lemma checkDFS_sound :
    ∀ ds : List PrimeData,
      checkPrimeDataList ds = true →
      (∀ d ∈ ds, Nat.Prime d.p) →
      (ds.map (·.p)).Nodup →
      ∀ (mPref curU mRem : ℕ),
        1 ≤ mPref →
        1 ≤ mRem →
        Ok mPref curU →
        Nat.Coprime mPref mRem →
        (∀ q, Nat.Prime q → q ∣ mRem → q ∈ ds.map (·.p)) →
        checkDFS ds mPref (σ mPref) curU = true →
        mPref * mRem ≥ N ∨ σ (mPref * mRem) < S
  | [], _, _, _, mPref, curU, mRem, _, hmRem1, _, _, hsupp, hdfs => by
    have hmRem_eq : mRem = 1 := by
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨q, hq, hqd⟩
      have hmem := hsupp q hq hqd
      simp at hmem
    subst hmRem_eq
    simp only [mul_one, checkDFS, decide_eq_true_eq] at hdfs ⊢
    exact hdfs
  | d :: rest, hchk, hpr, hnodup, mPref, curU, mRem, hmPref1, hmRem1, hOkPref, hcop, hsupp, hdfs => by
    by_cases hgeN : mPref ≥ N
    · left
      calc
        N ≤ mPref := hgeN
        _ = mPref * 1 := (mul_one mPref).symm
        _ ≤ mPref * mRem := Nat.mul_le_mul_left mPref hmRem1
    · by_cases hprune : curU * d.remMax ≤ T * U0
      · by_cases htot : mPref * mRem ≥ N
        · exact Or.inl htot
        · right
          have hOkRem : Ok mRem d.remMax :=
            primeData_Ok_remMax (d :: rest) hchk hpr hnodup mRem hmRem1 hsupp
          exact sigma_lt_S_of_Ok_pair hcop (by omega) hOkPref hOkRem hprune
      · simp only [checkDFS, hgeN, ↓reduceIte, hprune, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hdfs
        rcases hdfs with ⟨htailPrune, hall⟩
        simp only [checkPrimeDataList, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hlen, huTail, htailIneq, _⟩, hents⟩, hrestChk⟩
        have hp : Nat.Prime d.p := hpr d (List.mem_cons_self ..)
        have hnodup' := List.nodup_cons.mp hnodup
        set e := mRem.factorization d.p
        have hpe_dvd : d.p ^ e ∣ mRem := Nat.ordProj_dvd mRem d.p
        set mRest := mRem / d.p ^ e
        have hmRem_eq : d.p ^ e * mRest = mRem := Nat.mul_div_cancel' hpe_dvd
        have hmRest1 : 1 ≤ mRest :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (Nat.pow_pos hp.pos)
        have hnot_dvd : ¬ d.p ∣ mRest := by
          intro hpm'
          have hpe1 : d.p ^ (e + 1) ∣ mRem := by
            rw [← hmRem_eq, pow_succ]
            exact mul_dvd_mul_left (d.p ^ e) hpm'
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
          omega
        have hcop_pe_rest : Nat.Coprime (d.p ^ e) mRest :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e
        have hcop_split : Nat.Coprime mPref (d.p ^ e * mRest) := by
          rwa [hmRem_eq]
        have hcop_pref_pe : Nat.Coprime mPref (d.p ^ e) :=
          Nat.Coprime.coprime_mul_right_right hcop_split
        have hcop_pref_rest : Nat.Coprime mPref mRest :=
          Nat.Coprime.coprime_mul_right_right (by rw [mul_comm]; exact hcop_split)
        have hcop_new : Nat.Coprime (mPref * d.p ^ e) mRest :=
          hcop_pref_rest.mul_left hcop_pe_rest
        have hsuppRest : ∀ q, Nat.Prime q → q ∣ mRest → q ∈ rest.map (·.p) := by
          intro q hq hqd
          have hqd_rem : q ∣ mRem := dvd_trans hqd ⟨d.p ^ e, by rw [mul_comm, hmRem_eq]⟩
          have hmem := hsupp q hq hqd_rem
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem_rest
          · exact absurd hqd hnot_dvd
          · exact hmem_rest
        have hmul_assoc : mPref * mRem = (mPref * d.p ^ e) * mRest := by
          rw [← hmRem_eq, mul_assoc]
        by_cases he_lt : e < d.eTail
        · have hlt' : e < 0 + d.entries.length := by omega
          rcases checkEntries_lookup hp 0 d.entries hents e (Nat.zero_le e) hlt' with
            ⟨ent, hmem, _, hpe_eq, hsp_eq, hpb_u, _⟩
          have hrec_dfs : checkDFS rest (mPref * d.p ^ e) (σ (mPref * d.p ^ e))
              (mulCeil curU ent.u) = true := by
            have h1 := hall ent hmem
            rw [hpe_eq, hsp_eq, ← sigma_mul_of_coprime hcop_pref_pe] at h1
            exact h1
          have hOkNew : Ok (mPref * d.p ^ e) (mulCeil curU ent.u) :=
            Ok_mul_PrimeBound hcop_pref_pe hOkPref hpb_u
          have hmPrefNew1 : 1 ≤ mPref * d.p ^ e :=
            Nat.mul_pos hmPref1 (Nat.pow_pos hp.pos)
          rw [hmul_assoc]
          exact checkDFS_sound rest hrestChk
            (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hnodup'.2
            (mPref * d.p ^ e) (mulCeil curU ent.u) mRest
            hmPrefNew1 hmRest1 hOkNew hcop_new hsuppRest hrec_dfs
        · by_cases htot : mPref * mRem ≥ N
          · exact Or.inl htot
          · right
            have hge : d.eTail ≤ e := by omega
            have hpb_tail : PrimeBound (d.p ^ e) d.uTail :=
              PrimeBound_prime_pow_tail hp hge htailIneq
            have hOkNew : Ok (mPref * d.p ^ e) (mulCeil curU d.uTail) :=
              Ok_mul_PrimeBound hcop_pref_pe hOkPref hpb_tail
            have hOkRest : Ok mRest (nextRemMax rest) :=
              primeData_Ok_remMax rest hrestChk
                (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hnodup'.2
                mRest hmRest1 hsuppRest
            rw [hmul_assoc] at htot ⊢
            exact sigma_lt_S_of_Ok_pair hcop_new (by omega) hOkNew hOkRest htailPrune

private lemma split_smooth_37 :
    ∀ m : ℕ, 1 ≤ m →
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ m = a * b ∧ Nat.Coprime a b ∧
        (∀ q, Nat.Prime q → q ∣ a → q ≤ 37) ∧
        (∀ q, Nat.Prime q → q ∣ b → 41 ≤ q) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1
    by_cases h1 : m = 1
    · subst h1
      refine ⟨1, 1, le_rfl, le_rfl, rfl, Nat.coprime_one_left 1, ?_, ?_⟩
      · intro q hq hd; exact absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
      · intro q hq hd; exact absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
    · rcases Nat.exists_prime_and_dvd h1 with ⟨p, hp, hpd⟩
      set e := m.factorization p
      have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      set m' := m / p ^ e
      have hm_eq : p ^ e * m' = m := Nat.mul_div_cancel' hpe_dvd
      have hm'1 : 1 ≤ m' :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (Nat.pow_pos hp.pos)
      have hpe_gt1 : 1 < p ^ e := by
        have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        omega
      have hm'_lt : m' < m := by
        rw [← hm_eq]
        calc
          m' = 1 * m' := (one_mul m').symm
          _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm'1
      have hnot_dvd : ¬ p ∣ m' := by
        intro hpm'
        have hpe1 : p ^ (e + 1) ∣ m := by
          rw [← hm_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpm'
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      rcases ih m' hm'_lt hm'1 with ⟨a, b, ha1, hb1, hm'ab, hcop_ab, ha37, hb41⟩
      have hnot_a : ¬ p ∣ a := fun hd => hnot_dvd (hm'ab ▸ dvd_mul_of_dvd_left hd b)
      have hnot_b : ¬ p ∣ b := fun hd => hnot_dvd (hm'ab ▸ dvd_mul_of_dvd_right hd a)
      have hcop_pa : Nat.Coprime (p ^ e) a := (hp.coprime_iff_not_dvd.mpr hnot_a).pow_left e
      have hcop_pb : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hnot_b).pow_left e
      by_cases hp37 : p ≤ 37
      · refine ⟨p ^ e * a, b, Nat.mul_pos (Nat.pow_pos hp.pos) ha1, hb1,
          by rw [← hm_eq, hm'ab, mul_assoc], hcop_pb.mul_left hcop_ab, ?_, hb41⟩
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with h1 | h2
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
          omega
        · exact ha37 q hq h2
      · have hp41 : 41 ≤ p := by
          by_contra hlt41
          have : p = 38 ∨ p = 39 ∨ p = 40 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num at hp
        refine ⟨a, p ^ e * b, ha1, Nat.mul_pos (Nat.pow_pos hp.pos) hb1,
          by rw [← hm_eq, hm'ab]; ring, hcop_pa.symm.mul_right hcop_ab, ha37, ?_⟩
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with h1 | h2
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
          omega
        · exact hb41 q hq h2

private lemma isHighlyAbundant_N : IsHighlyAbundant N := by
  refine ⟨by decide, ?_⟩
  intro m hm1 hmN
  change σ m < σ N
  rw [sigma_N]
  rcases split_smooth_37 m hm1 with ⟨a, b, ha1, hb1, rfl, hcop, ha37, hb41⟩
  have hsupp_a : ∀ q, Nat.Prime q → q ∣ a → q ∈ allPrimeData.map (·.p) := fun q hq hqd =>
    mem_allPrimeData_of_prime_le_37 hq (ha37 q hq hqd)
  by_cases hb_eq : b = 1
  · subst hb_eq
    rw [mul_one] at hmN ⊢
    have hres := checkDFS_sound allPrimeData checkPrimeDataList_ok allPrimeData_primes
      allPrimeData_nodup 1 U0 a le_rfl ha1 Ok_one (Nat.coprime_one_left a) hsupp_a
      (by simpa [sigma_one] using checkDFS_ok)
    rw [one_mul] at hres
    rcases hres with hge | hlt
    · omega
    · exact hlt
  · have hb_gt : 1 < b := by omega
    have hOk_a : Ok a 3346941 :=
      primeData_Ok_remMax allPrimeData checkPrimeDataList_ok allPrimeData_primes
        allPrimeData_nodup a ha1 hsupp_a
    have hpb_b : PrimeBound b uBig := (PrimeBound_all_big b hb1 hb41).2 hb_gt
    have hOk_ab : Ok (a * b) (mulCeil 3346941 uBig) :=
      Ok_mul_PrimeBound hcop hOk_a hpb_b
    exact sigma_lt_S_of_Ok hmN hOk_ab (by decide)

theorem main_proof :
    ∃ n : ℕ, IsA181311 n ∧ ∀ p : ℕ, Nat.Prime p → ¬ IsHighlyAbundant (n * p) :=
  ⟨N, ⟨isHighlyAbundant_N, by decide, primeFactors_N_lt_log⟩, not_ha_mul_prime⟩

end OMA.P_oeis_a181311

theorem OMA.solution : type_of% @OMA.S_oeis_a181311.main :=
  OMA.P_oeis_a181311.main_proof
