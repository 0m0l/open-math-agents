import OMAReductions.R_oeis_a141345_R1_H1_R1
import Mathlib

-- Credit: @qwe75983
-- Joint proof by Gemini 4 Neon & Codex (GPT-6.2 Astra).

-- Module A: Ramanujan's monotone-exponent lemma for highly composite numbers n ≤ 55440.

namespace HcnMonotone

open scoped ArithmeticFunction.sigma

private lemma card_divisors_eq_sigma_zero (n : ℕ) :
    n.divisors.card = σ 0 n := by
  simp [ArithmeticFunction.sigma_zero_apply]

private lemma card_divisors_mul_of_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    (x * y).divisors.card = x.divisors.card * y.divisors.card := by
  rw [card_divisors_eq_sigma_zero, card_divisors_eq_sigma_zero, card_divisors_eq_sigma_zero]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [card_divisors_eq_sigma_zero]
  simpa using ArithmeticFunction.sigma_zero_apply_prime_pow hp (i := k)

theorem countSix (a b c d e f : ℕ) :
    (2^a*3^b*5^c*7^d*11^e*13^f : ℕ).divisors.card =
      (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1) := by
    have c1 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) (13 ^ f) :=
      (((((by decide : Nat.Coprime 2 13).pow a f).mul_left
        ((by decide : Nat.Coprime 3 13).pow b f)).mul_left
        ((by decide : Nat.Coprime 5 13).pow c f)).mul_left
        ((by decide : Nat.Coprime 7 13).pow d f)).mul_left
        ((by decide : Nat.Coprime 11 13).pow e f)
    have c2 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) (11 ^ e) :=
      ((((by decide : Nat.Coprime 2 11).pow a e).mul_left
        ((by decide : Nat.Coprime 3 11).pow b e)).mul_left
        ((by decide : Nat.Coprime 5 11).pow c e)).mul_left
        ((by decide : Nat.Coprime 7 11).pow d e)
    have c3 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
      (((by decide : Nat.Coprime 2 7).pow a d).mul_left
        ((by decide : Nat.Coprime 3 7).pow b d)).mul_left
        ((by decide : Nat.Coprime 5 7).pow c d)
    have c4 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
      ((by decide : Nat.Coprime 2 5).pow a c).mul_left
        ((by decide : Nat.Coprime 3 5).pow b c)
    have c5 : Nat.Coprime (2 ^ a) (3 ^ b) :=
      (by decide : Nat.Coprime 2 3).pow a b
    rw [card_divisors_mul_of_coprime c1, card_divisors_mul_of_coprime c2,
      card_divisors_mul_of_coprime c3, card_divisors_mul_of_coprime c4,
      card_divisors_mul_of_coprime c5,
      card_divisors_prime_pow (by decide : Nat.Prime 2),
      card_divisors_prime_pow (by decide : Nat.Prime 3),
      card_divisors_prime_pow (by decide : Nat.Prime 5),
      card_divisors_prime_pow (by decide : Nat.Prime 7),
      card_divisors_prime_pow (by decide : Nat.Prime 11),
      card_divisors_prime_pow (by decide : Nat.Prime 13)]

private lemma not_dvd_div_pow_factorization {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    ¬ p ∣ n / p ^ (n.factorization p) := by
  intro hdvd
  have h1 : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have h2 : p ^ (n.factorization p + 1) ∣ n := by
    rw [pow_succ]
    have hmul : p ^ (n.factorization p) * p ∣ p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
      Nat.mul_dvd_mul_left _ hdvd
    rwa [Nat.mul_div_cancel' h1] at hmul
  have hle : n.factorization p + 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).mp h2
  omega

/-- Ramanujan's monotone-exponent lemma: if `n` is highly composite and `q < p` are primes,
then `v_p(n) ≤ v_q(n)`. -/
theorem hcn_exp_mono {n p q : ℕ} (hn : 0 < n)
    (hmax : ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card)
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) :
    n.factorization p ≤ n.factorization q := by
  by_contra hle
  have hlt : n.factorization q < n.factorization p := by omega
  set u := n.factorization q
  set v := n.factorization p
  have hn0 : n ≠ 0 := hn.ne'
  have hcop_qp : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp.ne
  have hcop_pow : Nat.Coprime (q ^ u) (p ^ v) := hcop_qp.pow u v
  have hdvd_qp : q ^ u * p ^ v ∣ n :=
    hcop_pow.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n q) (Nat.ordProj_dvd n p)
  set r := n / (q ^ u * p ^ v)
  have hnr : q ^ u * p ^ v * r = n := Nat.mul_div_cancel' hdvd_qp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
    rw [hr0, mul_zero] at hnr
    exact hn0 hnr.symm
  have hnq_r : ¬ q ∣ r := by
    intro hqr
    apply not_dvd_div_pow_factorization hn0 hq
    have hdiv : n / q ^ u = p ^ v * r := by
      have h1 : q ^ u * (p ^ v * r) = n := by rw [← mul_assoc, hnr]
      exact (Nat.div_eq_of_eq_mul_right (pow_pos hq.pos u) h1.symm)
    rw [hdiv]
    exact dvd_mul_of_dvd_right hqr _
  have hnp_r : ¬ p ∣ r := by
    intro hpr
    apply not_dvd_div_pow_factorization hn0 hp
    have hdiv : n / p ^ v = q ^ u * r := by
      have h1 : p ^ v * (q ^ u * r) = n := by
        rw [← mul_assoc, mul_comm (p ^ v) (q ^ u), hnr]
      exact (Nat.div_eq_of_eq_mul_right (pow_pos hp.pos v) h1.symm)
    rw [hdiv]
    exact dvd_mul_of_dvd_right hpr _
  have hcop_q_r : Nat.Coprime q r := hq.coprime_iff_not_dvd.mpr hnq_r
  have hcop_p_r : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnp_r
  let m := q ^ v * p ^ u * r
  have hm_pos : 0 < m := by
    dsimp only [m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos v) (pow_pos hp.pos u)) hr_pos
  have hm_lt : m < n := by
    rw [← hnr]
    dsimp only [m]
    apply Nat.mul_lt_mul_of_pos_right _ hr_pos
    have hpow_lt : q ^ (v - u) < p ^ (v - u) := Nat.pow_lt_pow_left hqp (by omega)
    have h1 : q ^ v * p ^ u = (q ^ u * p ^ u) * q ^ (v - u) := by
      rw [mul_right_comm, ← pow_add, show u + (v - u) = v by omega]
    have h2 : q ^ u * p ^ v = (q ^ u * p ^ u) * p ^ (v - u) := by
      rw [mul_assoc, ← pow_add, show u + (v - u) = v by omega]
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.mul_pos (pow_pos hq.pos u) (pow_pos hp.pos u))
  have hm_card : m.divisors.card = n.divisors.card := by
    rw [← hnr]
    dsimp only [m]
    have hcop_m : Nat.Coprime (q ^ v * p ^ u) r := (hcop_q_r.pow_left v).mul_left (hcop_p_r.pow_left u)
    have hcop_n : Nat.Coprime (q ^ u * p ^ v) r := (hcop_q_r.pow_left u).mul_left (hcop_p_r.pow_left v)
    rw [card_divisors_mul_of_coprime hcop_m, card_divisors_mul_of_coprime hcop_n,
      card_divisors_mul_of_coprime (hcop_qp.pow v u),
      card_divisors_mul_of_coprime hcop_pow,
      card_divisors_prime_pow hq, card_divisors_prime_pow hp,
      card_divisors_prime_pow hq, card_divisors_prime_pow hp]
    ring
  have hlt_card := hmax m hm_pos hm_lt
  omega

/-- Every prime factor of a highly composite number `n ≤ 55440` is at most 13. -/
private lemma hcn_prime_le_13 {n p : ℕ} (hn : 0 < n)
    (hmax : ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card)
    (hle : n ≤ 55440) (hp_mem : p ∈ n.primeFactors) :
    p ≤ 13 := by
  by_contra hle13
  have hgt : 13 < p := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hfp : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  have hmem_of_lt : ∀ q : ℕ, q.Prime → q < p → q ∈ n.primeFactors := by
    intro q hq hqp
    have hfq : 1 ≤ n.factorization q := hfp.trans (hcn_exp_mono hn hmax hq hp hqp)
    exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_factorization_pos (by omega), hn.ne'⟩
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, p}
  have hsub : S ⊆ n.primeFactors := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem_of_lt 2 (by norm_num) (by omega)
    · exact hmem_of_lt 3 (by norm_num) (by omega)
    · exact hmem_of_lt 5 (by norm_num) (by omega)
    · exact hmem_of_lt 7 (by norm_num) (by omega)
    · exact hmem_of_lt 11 (by norm_num) (by omega)
    · exact hmem_of_lt 13 (by norm_num) (by omega)
    · exact hp_mem
  have hdvd : (∏ q ∈ S, q) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_val : (∏ q ∈ S, q) = 30030 * p := by
    dsimp only [S]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    ring
  rw [hprod_val] at hdvd
  have hge : 30030 * p ≤ n := Nat.le_of_dvd hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  linarith

/-- Main exported theorem: every highly composite number `n ≤ 55440` has the shape
`2^a * 3^b * 5^c * 7^d * 11^e * 13^f` with `f ≤ e ≤ d ≤ c ≤ b ≤ a` and
`n.divisors.card = (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)`. -/
theorem hcn_shape (n : ℕ) (hn : 0 < n)
    (hmax : ∀ m : ℕ, 0 < m → m < n → m.divisors.card < n.divisors.card)
    (hle : n ≤ 55440) :
    ∃ a b c d e f : ℕ,
      f ≤ e ∧ e ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a ∧
      n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f ∧
      n.divisors.card = (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1) := by
  let a := n.factorization 2
  let b := n.factorization 3
  let c := n.factorization 5
  let d := n.factorization 7
  let e := n.factorization 11
  let f := n.factorization 13
  have hfe : f ≤ e := hcn_exp_mono hn hmax (by norm_num) (by norm_num) (by norm_num)
  have hed : e ≤ d := hcn_exp_mono hn hmax (by norm_num) (by norm_num) (by norm_num)
  have hdc : d ≤ c := hcn_exp_mono hn hmax (by norm_num) (by norm_num) (by norm_num)
  have hcb : c ≤ b := hcn_exp_mono hn hmax (by norm_num) (by norm_num) (by norm_num)
  have hba : b ≤ a := hcn_exp_mono hn hmax (by norm_num) (by norm_num) (by norm_num)
  have hsub : n.factorization.support ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp_supp
    have hp_mem : p ∈ n.primeFactors := by simpa [Nat.support_factorization] using hp_supp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_le : p ≤ 13 := hcn_prime_le_13 hn hmax hle hp_mem
    interval_cases p <;> first | decide | (exfalso; norm_num at hp_prime)
  have hprod : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)] at h
    simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.prod_singleton] at h
    dsimp only [a, b, c, d, e, f]
    linarith [h]
  have hcard : n.divisors.card = (a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1) := by
    rw [hprod]
    exact countSix a b c d e f
  exact ⟨a, b, c, d, e, f, hfe, hed, hdc, hcb, hba, hprod, hcard⟩

end HcnMonotone

namespace HcnCertificate
open OMA.S_oeis_a141345

-- Each row gives a record candidate, a lower bound for its divisor count,
-- and the distance to its next prime. All three fields are verified below.
private def rows : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (2, 2, 1), (4, 3, 1), (6, 4, 1), (12, 6, 1), (24, 8, 5), (36, 9, 1), (48, 10, 5), (60, 12, 1), (120, 16, 7), (180, 18, 1), (240, 20, 1), (360, 24, 7), (720, 30, 7), (840, 32, 13), (1260, 36, 17), (1680, 40, 13), (2520, 48, 1), (5040, 60, 11), (7560, 64, 1), (10080, 72, 11), (15120, 80, 1), (20160, 84, 1), (25200, 90, 19), (27720, 96, 13), (45360, 100, 1), (50400, 108, 11), (55440, 120, 1)]

private theorem gap_of_interval {n g : ℕ} (hg : 0 < g) (hp : (n + g).Prime)
    (hmid : ∀ k < g, k = 0 ∨ ¬ (n+k).Prime) : primeDistance n = g := by
  have hmin : Nat.find (Nat.exists_infinite_primes (n+1)) = n + g := by
    apply (Nat.find_eq_iff _).mpr
    refine ⟨⟨by omega, hp⟩, ?_⟩
    intro m hm ⟨hl, hprime⟩
    have hx := hmid (m-n) (by omega)
    have hm' : n + (m-n) = m := by omega
    rw [hm'] at hx
    rcases hx with hz | hnp
    · omega
    · exact hnp hprime
  simp [primeDistance, hmin]

private theorem row_gap (r : ℕ × ℕ × ℕ) (hr : r ∈ rows) :
    0 < r.1 ∧ (primeDistance r.1 = 1 ∨ (primeDistance r.1).Prime) := by
  have checked {n g : ℕ} (hn : 0 < n) (hg : 0 < g) (hp : (n+g).Prime)
      (hd : g = 1 ∨ g.Prime) (hi : ∀ k < g, k = 0 ∨ ¬ (n+k).Prime) :
      0 < n ∧ (primeDistance n = 1 ∨ (primeDistance n).Prime) :=
    ⟨hn, by rwa [gap_of_interval hg hp hi]⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply checked (n := 1) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 2) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 4) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 6) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 12) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 24) (g := 5) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 36) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 48) (g := 5) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 60) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 120) (g := 7) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 180) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 240) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 360) (g := 7) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 720) (g := 7) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 840) (g := 13) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 1260) (g := 17) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 1680) (g := 13) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 2520) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 5040) (g := 11) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 7560) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 10080) (g := 11) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 15120) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 20160) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 25200) (g := 19) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 27720) (g := 13) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 45360) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num
  · apply checked (n := 50400) (g := 11) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k <;> norm_num
  · apply checked (n := 55440) (g := 1) (by decide) (by decide) (by norm_num) (by decide)
    intro k hk
    interval_cases k
    norm_num

private theorem row_counts (r : ℕ × ℕ × ℕ) (hr : r ∈ rows) :
    r.2.1 = r.1.divisors.card := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (HcnMonotone.countSix 0 0 0 0 0 0).symm
  · exact (HcnMonotone.countSix 1 0 0 0 0 0).symm
  · exact (HcnMonotone.countSix 2 0 0 0 0 0).symm
  · exact (HcnMonotone.countSix 1 1 0 0 0 0).symm
  · exact (HcnMonotone.countSix 2 1 0 0 0 0).symm
  · exact (HcnMonotone.countSix 3 1 0 0 0 0).symm
  · exact (HcnMonotone.countSix 2 2 0 0 0 0).symm
  · exact (HcnMonotone.countSix 4 1 0 0 0 0).symm
  · exact (HcnMonotone.countSix 2 1 1 0 0 0).symm
  · exact (HcnMonotone.countSix 3 1 1 0 0 0).symm
  · exact (HcnMonotone.countSix 2 2 1 0 0 0).symm
  · exact (HcnMonotone.countSix 4 1 1 0 0 0).symm
  · exact (HcnMonotone.countSix 3 2 1 0 0 0).symm
  · exact (HcnMonotone.countSix 4 2 1 0 0 0).symm
  · exact (HcnMonotone.countSix 3 1 1 1 0 0).symm
  · exact (HcnMonotone.countSix 2 2 1 1 0 0).symm
  · exact (HcnMonotone.countSix 4 1 1 1 0 0).symm
  · exact (HcnMonotone.countSix 3 2 1 1 0 0).symm
  · exact (HcnMonotone.countSix 4 2 1 1 0 0).symm
  · exact (HcnMonotone.countSix 3 3 1 1 0 0).symm
  · exact (HcnMonotone.countSix 5 2 1 1 0 0).symm
  · exact (HcnMonotone.countSix 4 3 1 1 0 0).symm
  · exact (HcnMonotone.countSix 6 2 1 1 0 0).symm
  · exact (HcnMonotone.countSix 4 2 2 1 0 0).symm
  · exact (HcnMonotone.countSix 3 2 1 1 1 0).symm
  · exact (HcnMonotone.countSix 4 4 1 1 0 0).symm
  · exact (HcnMonotone.countSix 5 2 2 1 0 0).symm
  · exact (HcnMonotone.countSix 4 2 1 1 1 0).symm

-- Stop a branch as soon as its partial product exceeds the problem bound.
private def check : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, n, c => rows.any (fun r => decide (n = r.1 ∨ (r.1 < n ∧ c ≤ r.2.1)))
  | p :: ps, top, n, c => (List.range (top+1)).all fun e =>
      decide (55440 < n * p^e) || check ps e (n * p^e) (c * (e+1))

private theorem coverage : check [2,3,5,7,11,13] 15 1 1 = true := by rfl

private theorem descend {p top n c e : ℕ} {ps : List ℕ}
    (h : check (p :: ps) top n c = true) (he : e ≤ top) (hb : n*p^e ≤ 55440) :
    check ps e (n*p^e) (c*(e+1)) = true := by
  have hv := List.all_eq_true.mp h e (List.mem_range.mpr (by omega))
  simpa [show ¬ 55440 < n*p^e by omega] using hv

private theorem finish {n c top : ℕ} (hh : IsHighlyComposite n)
    (hc : n.divisors.card = c) (h : check [] top n c = true) :
    primeDistance n = 1 ∨ (primeDistance n).Prime := by
  obtain ⟨r, hr, hgood⟩ := List.any_eq_true.mp h
  obtain ⟨hrpos, hgap⟩ := row_gap r hr
  rcases of_decide_eq_true hgood with heq | ⟨hlt, hle⟩
  · simpa only [heq] using hgap
  · have hlow := row_counts r hr
    have hlt' := hh.2 r.1 hrpos hlt
    omega

theorem fromShape {n a b c d e f : ℕ} (hh : IsHighlyComposite n) (hb : n ≤ 55440)
    (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) (hed : e ≤ d) (hfe : f ≤ e)
    (hn : n = 2^a*3^b*5^c*7^d*11^e*13^f)
    (hc : n.divisors.card = (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)) :
    primeDistance n = 1 ∨ (primeDistance n).Prime := by
  have undo {x p t : ℕ} (hp : 0 < p) (hx : x * p^t ≤ 55440) : x ≤ 55440 :=
    (Nat.le_mul_of_pos_right x (pow_pos hp _)).trans hx
  have h6 : 2^a*3^b*5^c*7^d*11^e*13^f ≤ 55440 := hn ▸ hb
  have h5 := undo (by decide) h6
  have h4 := undo (by decide) h5
  have h3 := undo (by decide) h4
  have h2 := undo (by decide) h3
  have h1 := undo (by decide) h2
  have ha : a ≤ 15 := by
    by_contra! h
    have hp : (2:ℕ)^16 ≤ 2^a := Nat.pow_le_pow_right (by decide) h
    omega
  have v1 := descend coverage ha (by simpa using h1)
  simp only [one_mul] at v1
  have v2 := descend v1 hba h2
  have v3 := descend v2 hcb h3
  have v4 := descend v3 hdc h4
  have v5 := descend v4 hed h5
  have v6 := descend v5 hfe h6
  rw [← hn] at v6
  exact finish hh hc v6
end HcnCertificate

theorem OMA.solution : OMA.R_oeis_a141345_R1_H1_R1.H1 := by
  intro n hh hb
  obtain ⟨a,b,c,d,e,f,hfe,hed,hdc,hcb,hba,hn,hc⟩ :=
    HcnMonotone.hcn_shape n hh.1 hh.2 hb
  exact HcnCertificate.fromShape hh hb hba hcb hdc hed hfe hn hc
