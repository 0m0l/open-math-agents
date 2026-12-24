import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Divisibility `4 ∣ σ(m^2) - m^2` and small-prime bounds for `9 ∣ b` (`2 ≤ a`)

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1.H2`:
For `2 ≤ a`, `K := 3 ^ (2 * a + 1)`, `Odd m` with `m.primeFactors.Nontrivial`, all prime
factors `p ≥ K`, and `(K - 1) * (σ(m ^ 2) - m ^ 2) = m ^ 2 - 1`:
1. Proves `4 ∣ σ(m ^ 2) - m ^ 2` (since `K ≡ 3 (mod 8)` gives `(K - 1) % 8 = 2`, while
   odd `m` satisfies `m ^ 2 ≡ 1 (mod 8)`).
2. For `m.primeFactors.card = 2`, proves `(p - K) * (q - K) ≤ K * (K - 1)` via
   `(p - 1)(q - 1) * σ(m^2) < p * q * m^2`, forcing the smaller prime factor to satisfy
   `p < 2 * 3 ^ (2 * a + 1)`.
3. Eliminates `m.primeFactors.card = 3` when all three prime factors are `≥ 3 * K`
   (since any three distinct odd primes `≥ 3 * K` are `≥ 3*K+2, 3*K+4, 3*K+6`, and
   `K * (3K+1)(3K+3)(3K+5) - (K-1) * (3K+2)(3K+4)(3K+6) = 45*K^2 + 99*K + 48 > 0`).
4. Splits the surviving cases into:
   - `H1`: `m.primeFactors.card = 2` with a prime factor `< 2 * 3 ^ (2 * a + 1)`;
   - `H2`: `m.primeFactors.card = 3` with a prime factor `< 3 * 3 ^ (2 * a + 1)`;
   - `H3`: `4 ≤ m.primeFactors.card`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hge : 1 ≤ p := hp.one_le
  have hsum : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) = p ^ (2 * e + 1) - 1 := by
    induction (2 * e + 1) with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hge
      have hk2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hge
      zify [hge, hk1, hk2]
      rw [pow_succ]
      ring
  rw [hsum, pow_succ']
  have hpos : 0 < p * p ^ (2 * e) := Nat.mul_pos hp.pos (pow_pos hp.pos _)
  omega

private lemma prod_primeFactors_sigma_lt : ∀ n : ℕ, 1 < n →
    (∏ p ∈ n.primeFactors, (p - 1)) * sigma 1 (n ^ 2) <
      (∏ p ∈ n.primeFactors, p) * n ^ 2
  | n, hn => by
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by omega
    let a := n.factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpd
    let m := n / p ^ a
    have hdvd_pa : p ^ a ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := by
      intro e; rw [e, mul_zero] at hn_eq; exact hn0 hn_eq
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      have hp_pf : (p ^ a).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
      conv_lhs => rw [hn_eq]
      rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0, hp_pf, Finset.singleton_union]
    have hlt_m : m < n := by
      rw [hn_eq]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp.one_lt (by omega))
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem
      exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
    have hp_lt := prime_pow_sigma_lt (e := a) hp
    have hp_pos : 0 < p := hp.pos
    have hpa_pos : 0 < p ^ (2 * a) := pow_pos hp_pos _
    by_cases hm1 : m = 1
    · have hpf_sing : n.primeFactors = {p} := by
        rw [hpf_eq, hm1]; simp
      have hn_pa : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      rw [hpf_sing, Finset.prod_singleton, Finset.prod_singleton, hn_pa, ← pow_mul, mul_comm a 2]
      exact hp_lt
    · have hm_gt1 : 1 < m := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hm0) (fun h => hm1 h.symm)
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop : Nat.Coprime (p ^ (2 * a)) (m ^ 2) :=
        Nat.Coprime.pow (2 * a) 2 (hp.coprime_iff_not_dvd.mpr hpnd_m)
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have hsig : sigma 1 (n ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2) := by
        rw [hnsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
      rw [hpf_eq, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hsig, hnsq]
      have hprod_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos (Finset.prod_pos ?_) ?_
        · intro q hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
          exact Nat.sub_pos_of_lt hqp.one_lt
        · exact lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
            (self_le_sigma_one (pow_ne_zero 2 hm0))
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) :=
            Nat.mul_lt_mul_of_pos_right hp_lt hprod_pos
        _ ≤ (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) :=
            Nat.mul_le_mul_left _ ih.le
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring
termination_by n => n
decreasing_by exact hlt_m

private lemma three_pow_odd_mod8 (a : ℕ) : 3 ^ (2 * a + 1) % 8 = 3 := by
  induction a with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring
    rw [hpow, Nat.mul_mod, ih]

private lemma odd_sq_mod8 {m : ℕ} (hm : Odd m) : m ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hk : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  obtain ⟨t, ht⟩ := hk
  have h1 : (2 * k + 1) ^ 2 = 8 * t + 1 := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * t) + 1 := by rw [ht]
      _ = 8 * t + 1 := by ring
  omega

private lemma four_dvd_of_mod8 {K m : ℕ} (hK : 9 ≤ K) (hKmod : K % 8 = 3)
    (hm_odd : Odd m) (heq : (K - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 := by
  have hm8 := odd_sq_mod8 hm_odd
  have hm_ge1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by rcases hm_odd with ⟨k, rfl⟩; omega)
  have h8 : 8 ∣ m ^ 2 - 1 := by omega
  obtain ⟨t, ht⟩ := h8
  set S := sigma 1 (m ^ 2) - m ^ 2
  have hK_eq : K - 1 = 2 * ((K - 1) / 2) := by omega
  have hK_odd : ((K - 1) / 2) % 2 = 1 := by omega
  have h2 : 2 * (((K - 1) / 2) * S) = 2 * (4 * t) := by
    calc 2 * (((K - 1) / 2) * S)
        = (2 * ((K - 1) / 2)) * S := by ring
      _ = (K - 1) * S := by rw [← hK_eq]
      _ = m ^ 2 - 1 := heq
      _ = 8 * t := ht
      _ = 2 * (4 * t) := by ring
  have h2_eq : ((K - 1) / 2) * S = 4 * t := by omega
  have h4 : 4 ∣ ((K - 1) / 2) * S := ⟨t, h2_eq⟩
  have hcop2 : Nat.Coprime 2 ((K - 1) / 2) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hK_odd)
  have hcop4 : Nat.Coprime 4 ((K - 1) / 2) := by simpa using hcop2.pow_left 2
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop4 h4

private lemma upper_cancel {K P Q m : ℕ} (hK : 2 ≤ K) (hPm : P < m ^ 2)
    (hupper_sig : P * sigma 1 (m ^ 2) < Q * m ^ 2)
    (hKsig : (K - 1) * sigma 1 (m ^ 2) = K * m ^ 2 - 1) :
    K * P ≤ (K - 1) * Q := by
  by_contra hlt
  push Not at hlt
  have h1 : P * (K * m ^ 2 - 1) < (K - 1) * Q * m ^ 2 := by
    calc P * (K * m ^ 2 - 1)
        = P * ((K - 1) * sigma 1 (m ^ 2)) := by rw [hKsig]
      _ = (K - 1) * (P * sigma 1 (m ^ 2)) := by ring
      _ < (K - 1) * (Q * m ^ 2) := Nat.mul_lt_mul_of_pos_left hupper_sig (by omega)
      _ = (K - 1) * Q * m ^ 2 := by ring
  have hm2_ge1 : 1 ≤ m ^ 2 := by omega
  have hKm2 : 1 ≤ K * m ^ 2 := Nat.mul_pos (by omega) hm2_ge1
  zify [hKm2] at h1
  nlinarith only [h1, hlt, hPm]

private lemma prod_primeFactors_dvd : ∀ n : ℕ, n ≠ 0 →
    (∏ p ∈ n.primeFactors, p) ∣ n
  | 0, hn => absurd rfl hn
  | 1, _ => by simp
  | n + 2, _ => by
    let p := (n + 2).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n + 2 := Nat.minFac_dvd (n + 2)
    have hne : n + 2 ≠ 0 := by omega
    let a := (n + 2).factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hne).mp hpd
    let m := (n + 2) / p ^ a
    have hdvd_pa : p ^ a ∣ n + 2 := Nat.ordProj_dvd (n + 2) p
    have hn_eq : n + 2 = p ^ a * m := (Nat.mul_div_cancel' hdvd_pa).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hne
    have hm0 : m ≠ 0 := by intro e; rw [e, mul_zero] at hn_eq; exact hne hn_eq
    have hlt_m : m < n + 2 := by
      rw [hn_eq]
      have hp1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp1
    have hpf_eq : (n + 2).primeFactors = insert p m.primeFactors := by
      have hp_pf : (p ^ a).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
      conv_lhs => rw [hn_eq]
      rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0, hp_pf, Finset.singleton_union]
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem; exact hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
    rw [hpf_eq, Finset.prod_insert hp_not_m, hn_eq]
    have ih := prod_primeFactors_dvd m hm0
    exact mul_dvd_mul (dvd_pow_self p (by omega)) ih
termination_by n => n
decreasing_by exact hlt_m

private lemma three_primes_elim {K p q r : ℕ} (hK : 243 ≤ K)
    (hp : 3 * K + 2 ≤ p) (hq : 3 * K + 4 ≤ q) (hr : 3 * K + 6 ≤ r) :
    (K - 1) * (p * q * r) < K * ((p - 1) * (q - 1) * (r - 1)) := by
  have h1 : (3 * K + 1) * p ≤ (3 * K + 2) * (p - 1) := by
    zify [show 1 ≤ p by omega]; nlinarith only [hp]
  have h2 : (3 * K + 3) * q ≤ (3 * K + 4) * (q - 1) := by
    zify [show 1 ≤ q by omega]; nlinarith only [hq]
  have h3 : (3 * K + 5) * r ≤ (3 * K + 6) * (r - 1) := by
    zify [show 1 ≤ r by omega]; nlinarith only [hr]
  have h12 : (3 * K + 1) * (3 * K + 3) * (p * q) ≤
      (3 * K + 2) * (3 * K + 4) * ((p - 1) * (q - 1)) := by
    calc (3 * K + 1) * (3 * K + 3) * (p * q)
        = ((3 * K + 1) * p) * ((3 * K + 3) * q) := by ring
      _ ≤ ((3 * K + 2) * (p - 1)) * ((3 * K + 4) * (q - 1)) := Nat.mul_le_mul h1 h2
      _ = (3 * K + 2) * (3 * K + 4) * ((p - 1) * (q - 1)) := by ring
  have h123 : (3 * K + 1) * (3 * K + 3) * (3 * K + 5) * (p * q * r) ≤
      (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * ((p - 1) * (q - 1) * (r - 1)) := by
    calc (3 * K + 1) * (3 * K + 3) * (3 * K + 5) * (p * q * r)
        = ((3 * K + 1) * (3 * K + 3) * (p * q)) * ((3 * K + 5) * r) := by ring
      _ ≤ ((3 * K + 2) * (3 * K + 4) * ((p - 1) * (q - 1))) * ((3 * K + 6) * (r - 1)) :=
          Nat.mul_le_mul h12 h3
      _ = (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * ((p - 1) * (q - 1) * (r - 1)) := by ring
  have hcubic : (K - 1) * ((3 * K + 2) * (3 * K + 4) * (3 * K + 6)) <
      K * ((3 * K + 1) * (3 * K + 3) * (3 * K + 5)) := by
    zify [show 1 ≤ K by omega]; nlinarith only [hK]
  have hpos_rhs : 0 < (3 * K + 2) * (3 * K + 4) * (3 * K + 6) := by positivity
  have hmul : (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * ((K - 1) * (p * q * r)) <
      (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * (K * ((p - 1) * (q - 1) * (r - 1))) := by
    have hK_le := Nat.mul_le_mul_left K h123
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hstep := Nat.mul_lt_mul_of_pos_right hcubic hpqr_pos
    calc (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * ((K - 1) * (p * q * r))
        = (K - 1) * ((3 * K + 2) * (3 * K + 4) * (3 * K + 6)) * (p * q * r) := by ring
      _ < K * ((3 * K + 1) * (3 * K + 3) * (3 * K + 5)) * (p * q * r) := hstep
      _ = K * ((3 * K + 1) * (3 * K + 3) * (3 * K + 5) * (p * q * r)) := by ring
      _ ≤ K * ((3 * K + 2) * (3 * K + 4) * (3 * K + 6) * ((p - 1) * (q - 1) * (r - 1))) := hK_le
      _ = (3 * K + 2) * (3 * K + 4) * (3 * K + 6) * (K * ((p - 1) * (q - 1) * (r - 1))) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Case `card = 2`: smallest prime factor `< 2 * 3 ^ (2 * a + 1)`, with `4 ∣ σ(m^2) - m^2`. -/
def H1 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → m.primeFactors.card = 2 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 2 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Case `card = 3`: some prime factor `< 3 * 3 ^ (2 * a + 1)`, with `4 ∣ σ(m^2) - m^2`. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Case `4 ≤ card`, with `4 ∣ σ(m^2) - m^2`. -/
def H3 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → 4 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 a m ha hm_odd hm_nt hge heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hK243 : 243 ≤ 3 ^ (2 * a + 1) := by
    calc 243 = 3 ^ 5 := by decide
      _ ≤ 3 ^ (2 * a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hKmod : 3 ^ (2 * a + 1) % 8 = 3 := three_pow_odd_mod8 a
  have h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2 :=
    four_dvd_of_mod8 (by omega : 9 ≤ 3 ^ (2 * a + 1)) hKmod hm_odd heq
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have hm2_ge1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hKsig : (3 ^ (2 * a + 1) - 1) * sigma 1 (m ^ 2) = 3 ^ (2 * a + 1) * m ^ 2 - 1 := by
    have hK1 : 1 ≤ 3 ^ (2 * a + 1) := by omega
    have hKm : 1 ≤ 3 ^ (2 * a + 1) * m ^ 2 := Nat.mul_pos hK1 hm2_ge1
    zify [hK1, hm2_ge1, hsig_ge, hKm] at heq ⊢
    nlinarith only [heq]
  have hm_gt1 : 1 < m := by
    obtain ⟨p, hp_mem⟩ := hm_nt.nonempty
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have hpd := Nat.dvd_of_mem_primeFactors hp_mem
    exact lt_of_lt_of_le hpp.one_lt (Nat.le_of_dvd hm_pos hpd)
  have hcard2 : 2 ≤ m.primeFactors.card := Finset.one_lt_card.mpr hm_nt
  by_cases hcard_eq2 : m.primeFactors.card = 2
  · by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 2 * 3 ^ (2 * a + 1)
    · exact h1 a m ha hm_odd hcard_eq2 hge hex h4 heq
    · push Not at hex
      obtain ⟨p0, q0, hpq0, hpf0⟩ := Finset.card_eq_two.mp hcard_eq2
      obtain ⟨p, q, hpf, hlt⟩ : ∃ p q : ℕ, m.primeFactors = {p, q} ∧ p < q := by
        rcases lt_trichotomy p0 q0 with h | rfl | h
        · exact ⟨p0, q0, hpf0, h⟩
        · exact absurd rfl hpq0
        · exact ⟨q0, p0, by rw [hpf0, Finset.pair_comm], h⟩
      have hpq : p ≠ q := hlt.ne
      have hp_mem : p ∈ m.primeFactors := by rw [hpf]; simp
      have hq_mem : q ∈ m.primeFactors := by rw [hpf]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
      have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
      have hp_2K : 2 * 3 ^ (2 * a + 1) ≤ p := hex p hp hpd
      have hq_2K : 2 * 3 ^ (2 * a + 1) ≤ q := hex q hq hqd
      have hupper_all := prod_primeFactors_sigma_lt m hm_gt1
      have hP_eq : (∏ r ∈ m.primeFactors, (r - 1)) = (p - 1) * (q - 1) := by
        rw [hpf, Finset.prod_pair hpq]
      have hQ_eq : (∏ r ∈ m.primeFactors, r) = p * q := by
        rw [hpf, Finset.prod_pair hpq]
      rw [hP_eq, hQ_eq] at hupper_all
      have hdvd_pq : p * q ∣ m := by
        rw [← hQ_eq]
        exact prod_primeFactors_dvd m hm0
      have hpq_le : p * q ≤ m := Nat.le_of_dvd hm_pos hdvd_pq
      have hPm : (p - 1) * (q - 1) < m ^ 2 := by
        have hp_pos : 0 < p := hp.pos
        have hq_pos : 0 < q := hq.pos
        have h1lt : (p - 1) * (q - 1) < p * q := by
          zify [hp.one_le, hq.one_le]
          nlinarith only [hp_pos, hq_pos]
        have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
        omega
      have hcancel := upper_cancel (by omega) hPm hupper_all hKsig
      set K := 3 ^ (2 * a + 1)
      have hK_pos : 1 ≤ K := by omega
      have hp1 : 1 ≤ p := hp.one_le
      have hq1 : 1 ≤ q := hq.one_le
      have hK_le_p : K ≤ p := by omega
      have hK_le_q : K ≤ q := by omega
      zify [hp1, hq1, hK_pos, hK_le_p, hK_le_q] at hcancel hp_2K hq_2K hK243
      nlinarith only [hcancel, hp_2K, hq_2K, hK243]
  · by_cases hcard_eq3 : m.primeFactors.card = 3
    · by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)
      · exact h2 a m ha hm_odd hcard_eq3 hge hex h4 heq
      · push Not at hex
        obtain ⟨a0, b0, c0, hab, hac, hbc, hpf0⟩ := Finset.card_eq_three.mp hcard_eq3
        -- Order {a0, b0, c0} as p < q < r
        have hord : ∃ p q r : ℕ, m.primeFactors = {p, q, r} ∧ p < q ∧ q < r := by
          rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hac with h2 | h2 <;>
          rcases lt_or_gt_of_ne hbc with h3 | h3
          · exact ⟨a0, b0, c0, hpf0, h1, h3⟩
          · exact ⟨a0, c0, b0, by rw [hpf0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2, h3⟩
          · omega
          · exact ⟨c0, a0, b0, by rw [hpf0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2, h1⟩
          · exact ⟨b0, a0, c0, by rw [hpf0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h1, h2⟩
          · omega
          · exact ⟨b0, c0, a0, by rw [hpf0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h2⟩
          · exact ⟨c0, b0, a0, by rw [hpf0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h3, h1⟩
        obtain ⟨p, q, r, hpf, hpq, hqr⟩ := hord
        have hpr : p < r := hpq.trans hqr
        have hp_mem : p ∈ m.primeFactors := by rw [hpf]; simp
        have hq_mem : q ∈ m.primeFactors := by rw [hpf]; simp
        have hr_mem : r ∈ m.primeFactors := by rw [hpf]; simp
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
        have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
        have hrd : r ∣ m := Nat.dvd_of_mem_primeFactors hr_mem
        set K := 3 ^ (2 * a + 1)
        have hp_3K : 3 * K ≤ p := hex p hp hpd
        have hq_3K : 3 * K ≤ q := hex q hq hqd
        have hr_3K : 3 * K ≤ r := hex r hr hrd
        have hp_ne_3K : p ≠ 3 * K := by
          intro heq3
          have h3p : 3 ∣ p := ⟨K, heq3⟩
          have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
          omega
        have hp_odd : p % 2 = 1 := by
          have : Odd p := Odd.of_dvd_nat hm_odd hpd
          exact Nat.odd_iff.mp this
        have hq_odd : q % 2 = 1 := by
          have : Odd q := Odd.of_dvd_nat hm_odd hqd
          exact Nat.odd_iff.mp this
        have hr_odd : r % 2 = 1 := by
          have : Odd r := Odd.of_dvd_nat hm_odd hrd
          exact Nat.odd_iff.mp this
        have hp_lb : 3 * K + 2 ≤ p := by omega
        have hq_lb : 3 * K + 4 ≤ q := by omega
        have hr_lb : 3 * K + 6 ≤ r := by omega
        have hupper_all := prod_primeFactors_sigma_lt m hm_gt1
        have hp_not_qr : p ∉ ({q, r} : Finset ℕ) := by simp [hpq.ne, hpr.ne]
        have hq_not_r : q ∉ ({r} : Finset ℕ) := by simp [hqr.ne]
        have hP_eq : (∏ t ∈ m.primeFactors, (t - 1)) = (p - 1) * (q - 1) * (r - 1) := by
          rw [hpf, Finset.prod_insert hp_not_qr, Finset.prod_insert hq_not_r, Finset.prod_singleton]
          ring
        have hQ_eq : (∏ t ∈ m.primeFactors, t) = p * q * r := by
          rw [hpf, Finset.prod_insert hp_not_qr, Finset.prod_insert hq_not_r, Finset.prod_singleton]
          ring
        rw [hP_eq, hQ_eq] at hupper_all
        have hdvd_pqr : p * q * r ∣ m := by
          rw [← hQ_eq]
          exact prod_primeFactors_dvd m hm0
        have hpqr_le : p * q * r ≤ m := Nat.le_of_dvd hm_pos hdvd_pqr
        have hPm : (p - 1) * (q - 1) * (r - 1) < m ^ 2 := by
          have hp_pos : 0 < p := hp.pos
          have hq_pos : 0 < q := hq.pos
          have hr_pos : 0 < r := hr.pos
          have h1lt : (p - 1) * (q - 1) * (r - 1) < p * q * r := by
            zify [hp.one_le, hq.one_le, hr.one_le]
            nlinarith only [hp_pos, hq_pos, hr_pos]
          have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
          omega
        have hcancel := upper_cancel (by omega) hPm hupper_all hKsig
        have hcontra := three_primes_elim hK243 hp_lb hq_lb hr_lb
        omega
    · exact h3 a m ha hm_odd (by omega) hge h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1
