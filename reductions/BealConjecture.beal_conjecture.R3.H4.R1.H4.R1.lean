import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H4.R1.H4.R1 of step BealConjecture.beal_conjecture.R3.H4.R1.H4
-- Credit: @njridings
-- Proves unconditionally for coprime positive u, v, distinct primes p, r >= 5,
-- p | u + v, (u + v) * p = s^r, p nmid t, 1 < t, (forall q prime | t, 2*p | q - 1),
-- and (u^p + v^p) / (u + v) = p * t^r:
--   1. p | s, 5 <= s, p <= s, and p^(r - 1) | u + v.
--   2. Full pairwise coprimality: u.Coprime s, v.Coprime s, s.Coprime t.
--   3. Modular and size bounds on t: t % (2*p) = 1, t % 2 = 1, 2*p + 1 <= t.
--   4. Exact ramified height bounds:
--        p^p * t^r < (s^(p - 1))^r, t < s^(p - 1), and (s^(p - 1))^r <= 2^(p - 1) * p^p * t^r.
--   5. Exact 2-adic parity dichotomy:
--        (u, v odd, 2 | s, 2^r | u + v, 32 | u + v) or (opposite parity, s odd).
-- Splits cleanly into H1 (p = 5 or r = 5), H2 (7 <= p < r), and H3 (7 <= r < p).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1

private theorem cofactor_mod {p : ℕ} (hodd : Odd p) (a b : ℤ) :
    ∃ φ : ℤ, a ^ p + b ^ p = (a + b) * φ ∧ (a + b) ∣ φ - (p : ℤ) * a ^ (p - 1) := by
  refine ⟨∑ i ∈ Finset.range p, a ^ i * (-b) ^ (p - 1 - i), ?_, ?_⟩
  · have h := geom_sum₂_mul a (-b) p
    rw [Odd.neg_pow hodd b, sub_neg_eq_add, sub_neg_eq_add] at h
    linear_combination (-1 : ℤ) * h
  · have hsum : (∑ i ∈ Finset.range p, a ^ i * (-b) ^ (p - 1 - i)) - (p : ℤ) * a ^ (p - 1) =
        ∑ i ∈ Finset.range p, (a ^ i * (-b) ^ (p - 1 - i) - a ^ (p - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < p := Finset.mem_range.mp hi
    have hpow : a ^ (p - 1) = a ^ i * a ^ (p - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_sub]
    have h1 : (-b) - a ∣ (-b) ^ (p - 1 - i) - a ^ (p - 1 - i) := sub_dvd_pow_sub_pow _ _ _
    have h2 : a + b ∣ (-b) - a := ⟨-1, by ring⟩
    exact Dvd.dvd.mul_left (h2.trans h1) _

private theorem not_dvd_Q_of_dvd_sum_ne {a b Q p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hab : a.Coprime b) (hsum_pos : 0 < a + b) (hQ : a ^ p + b ^ p = (a + b) * Q)
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∣ a + b) : ¬ q ∣ Q := by
  intro hqQ
  obtain ⟨φ, hφ, hdiv⟩ := cofactor_mod hodd (a : ℤ) (b : ℤ)
  have hQZ : (Q : ℤ) = φ := by
    have hmul : ((a : ℤ) + (b : ℤ)) * (Q : ℤ) = ((a : ℤ) + (b : ℤ)) * φ := by
      rw [← hφ]
      exact_mod_cast hQ.symm
    exact mul_left_cancel₀ (by omega : (a : ℤ) + (b : ℤ) ≠ 0) hmul
  rw [← hQZ] at hdiv
  have hqSZ : (q : ℤ) ∣ (a : ℤ) + (b : ℤ) := by
    have := Int.ofNat_dvd.mpr hqS
    simpa [Nat.cast_add] using this
  have hqQZ : (q : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr hqQ
  have hqsub : (q : ℤ) ∣ (Q : ℤ) - (p : ℤ) * (a : ℤ) ^ (p - 1) := dvd_trans hqSZ hdiv
  have hqpa : (q : ℤ) ∣ (p : ℤ) * (a : ℤ) ^ (p - 1) := by
    have h := dvd_sub hqQZ hqsub
    simpa using h
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hqZ.dvd_mul.mp hqpa with hqpZ | hqap
  · have hqpd : q ∣ p := Int.ofNat_dvd.mp hqpZ
    rcases (Nat.dvd_prime hp).mp hqpd with hq1 | hqe
    · exact hq.ne_one hq1
    · exact hqp hqe
  · have hqaZ : (q : ℤ) ∣ (a : ℤ) := hqZ.dvd_of_dvd_pow hqap
    have hqa : q ∣ a := Int.ofNat_dvd.mp hqaZ
    have hqb : q ∣ b := (Nat.dvd_add_right hqa).mp hqS
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem mod_eq_one_of_prime_factors (m : ℕ) (hm : 2 ≤ m) :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → m ∣ q - 1) → n % m = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hq
    by_cases hn1 : n = 1
    · rw [hn1]
      exact Nat.mod_eq_of_lt (by omega)
    · set q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime hn1
      have hqn : q ∣ n := Nat.minFac_dvd n
      obtain ⟨d, hd⟩ := hqn
      have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, mul_zero] at hd
        omega
      have hdlt : d < n := by
        have hq2 : 2 ≤ q := hqp.two_le
        nlinarith
      have hqm : q % m = 1 := by
        obtain ⟨c, hc⟩ := hq q hqp ⟨d, hd⟩
        have hq1 : 1 ≤ q := hqp.pos
        have hqeq : q = 1 + c * m := by
          rw [mul_comm] at hc
          omega
        rw [hqeq, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hdm : d % m = 1 :=
        ih d hdlt hdpos (fun r hr hrd => hq r hr (dvd_trans hrd ⟨q, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hqm, hdm, one_mul]
      exact Nat.mod_eq_of_lt (by omega)

private theorem pow_add_pow_lt_add_pow {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∀ n : ℕ, 2 ≤ n → u ^ n + v ^ n < (u + v) ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases hk2 : k = 1
    · subst hk2
      change u ^ 2 + v ^ 2 < (u + v) ^ 2
      nlinarith
    · have hk_ge2 : 2 ≤ k := by omega
      have hprev := ih hk_ge2
      calc u ^ (k + 1) + v ^ (k + 1)
          = u ^ k * u + v ^ k * v := by rw [pow_succ, pow_succ]
        _ ≤ u ^ k * (u + v) + v ^ k * (u + v) := Nat.add_le_add
              (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
        _ = (u ^ k + v ^ k) * (u + v) := by ring
        _ < (u + v) ^ k * (u + v) := Nat.mul_lt_mul_of_pos_right hprev (by omega)
        _ = (u + v) ^ (k + 1) := (pow_succ (u + v) k).symm

private theorem cheb_pow_step (u v k : ℕ) :
    (u ^ k + v ^ k) * (u + v) ≤ 2 * (u ^ (k + 1) + v ^ (k + 1)) := by
  have hZ : 0 ≤ ((u : ℤ) ^ k - (v : ℤ) ^ k) * ((u : ℤ) - (v : ℤ)) := by
    rcases le_total u v with huv | hvu
    · have hp : (u : ℤ) ^ k ≤ (v : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_left huv k
      exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · have hp : (v : ℤ) ^ k ≤ (u : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_left hvu k
      exact mul_nonneg (by omega) (by omega)
  have hid : 2 * ((u : ℤ) ^ (k + 1) + (v : ℤ) ^ (k + 1)) -
      ((u : ℤ) ^ k + (v : ℤ) ^ k) * ((u : ℤ) + (v : ℤ)) =
      ((u : ℤ) ^ k - (v : ℤ) ^ k) * ((u : ℤ) - (v : ℤ)) := by ring
  have hleZ : ((u : ℤ) ^ k + (v : ℤ) ^ k) * ((u : ℤ) + (v : ℤ)) ≤
      2 * ((u : ℤ) ^ (k + 1) + (v : ℤ) ^ (k + 1)) := by linarith
  exact_mod_cast hleZ

private theorem add_pow_le_two_pow_mul_pow_add_pow (u v : ℕ) :
    ∀ n : ℕ, 1 ≤ n → (u + v) ^ n ≤ 2 ^ (n - 1) * (u ^ n + v ^ n) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hm1 : 1 ≤ m := by omega
      have hprev := ih hm1
      have hm_sub : m + 1 - 1 = m := by omega
      have hpow_eq : 2 ^ (m - 1) * 2 = 2 ^ m := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      rw [hm_sub]
      calc (u + v) ^ (m + 1)
          = (u + v) ^ m * (u + v) := pow_succ (u + v) m
        _ ≤ (2 ^ (m - 1) * (u ^ m + v ^ m)) * (u + v) := Nat.mul_le_mul_right (u + v) hprev
        _ = 2 ^ (m - 1) * ((u ^ m + v ^ m) * (u + v)) := by ring
        _ ≤ 2 ^ (m - 1) * (2 * (u ^ (m + 1) + v ^ (m + 1))) :=
              Nat.mul_le_mul_left (2 ^ (m - 1)) (cheb_pow_step u v m)
        _ = (2 ^ (m - 1) * 2) * (u ^ (m + 1) + v ^ (m + 1)) := by ring
        _ = 2 ^ m * (u ^ (m + 1) + v ^ (m + 1)) := by rw [hpow_eq]

private theorem coprime_ramified_bases {u v p r s : ℕ} (hp : p.Prime) (hr : r ≠ 0)
    (huv : u.Coprime v) (hpS : p ∣ u + v) (hs : (u + v) * p = s ^ r) :
    u.Coprime s ∧ v.Coprime s := by
  have hus_pow : u.Coprime (s ^ r) := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqu hqsr
    rw [← hs] at hqsr
    have hqS : q ∣ u + v := by
      rcases hq.dvd_mul.mp hqsr with hq1 | hqp
      · exact hq1
      · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        exact hqe ▸ hpS
    have hqv : q ∣ v := (Nat.dvd_add_right hqu).mp hqS
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [huv.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hvs_pow : v.Coprime (s ^ r) := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqv hqsr
    rw [← hs] at hqsr
    have hqS : q ∣ u + v := by
      rcases hq.dvd_mul.mp hqsr with hq1 | hqp
      · exact hq1
      · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        exact hqe ▸ hpS
    have hqu : q ∣ u := (Nat.dvd_add_left hqv).mp hqS
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [huv.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  exact ⟨hus_pow.coprime_dvd_right (dvd_pow_self s hr),
         hvs_pow.coprime_dvd_right (dvd_pow_self s hr)⟩

def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → 5 ≤ r → r ≠ p → (p = 5 ∨ r = 5) →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

def H3 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → r.Prime →
    7 ≤ r → r < p →
    p ∣ u + v → p ∣ s → p ^ (r - 1) ∣ u + v → (u + v) * p = s ^ r →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ r < (s ^ (p - 1)) ^ r → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1.H4 := by
  intro h1 h2 h3 u v p r s t hu hv huv hp hp5 hr hr5 hrp hpS hs hpt ht1 hqt heq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hsum_pos : 0 < u + v := by omega
  have hr0 : r ≠ 0 := by omega
  have hQ : u ^ p + v ^ p = (u + v) * (p * t ^ r) := by
    have hd : u + v ∣ u ^ p + v ^ p := hpodd.nat_add_dvd_pow_add_pow u v
    have hmul := Nat.div_mul_cancel hd
    rw [heq] at hmul
    rw [← hmul, mul_comm]
  have hps : p ∣ s := by
    have hpsr : p ∣ s ^ r := ⟨u + v, by rw [← hs, mul_comm]⟩
    exact hp.dvd_of_dvd_pow hpsr
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_pow hr0] at hs
    have hpos := Nat.mul_pos hsum_pos hp.pos
    omega
  have hp_le_s : p ≤ s := Nat.le_of_dvd hs_pos hps
  have hpr1 : p ^ (r - 1) ∣ u + v := by
    obtain ⟨s', hs'⟩ := hps
    refine ⟨s' ^ r, ?_⟩
    apply Nat.mul_right_cancel hp.pos
    have hpow_r : p ^ (r - 1) * p = p ^ r := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    calc (u + v) * p = s ^ r := hs
      _ = (p * s') ^ r := by rw [hs']
      _ = p ^ r * s' ^ r := mul_pow p s' r
      _ = (p ^ (r - 1) * p) * s' ^ r := by rw [hpow_r]
      _ = p ^ (r - 1) * s' ^ r * p := by ring
  have ⟨hus, hvs⟩ := coprime_ramified_bases hp hr0 huv hpS hs
  have hst : s.Coprime t := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqs hqt'
    have hqp : q ≠ p := fun h => hpt (h ▸ hqt')
    have hqsr : q ∣ (u + v) * p := by rw [hs]; exact dvd_pow hqs hr0
    have hqS : q ∣ u + v := by
      rcases hq.dvd_mul.mp hqsr with hq1 | hq2
      · exact hq1
      · exfalso
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq2)
    have hqQ : q ∣ p * t ^ r := dvd_mul_of_dvd_right (dvd_pow hqt' hr0) p
    exact not_dvd_Q_of_dvd_sum_ne hp hpodd huv hsum_pos hQ hq hqp hqS hqQ
  have htmod : t % (2 * p) = 1 := mod_eq_one_of_prime_factors (2 * p) (by omega) t (by omega) hqt
  have htodd : t % 2 = 1 := by
    have hdiv := (Nat.div_add_mod t (2 * p)).symm
    rw [htmod] at hdiv
    have : t = 2 * (p * (t / (2 * p))) + 1 := by
      calc t = 2 * p * (t / (2 * p)) + 1 := hdiv
        _ = 2 * (p * (t / (2 * p))) + 1 := by ring
    omega
  have ht_ge : 2 * p + 1 ≤ t := by
    have hdiv := (Nat.div_add_mod t (2 * p)).symm
    have hqpos : 1 ≤ t / (2 * p) := by
      by_contra h0
      have hzero : t / (2 * p) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hzero, mul_zero, zero_add, htmod] at hdiv
      omega
    have hmul : 2 * p * 1 ≤ 2 * p * (t / (2 * p)) := Nat.mul_le_mul_left (2 * p) hqpos
    rw [mul_one] at hmul
    omega
  have hpp_pow : p ^ (p - 1) * p = p ^ p := by
    rw [← pow_succ, show p - 1 + 1 = p by omega]
  have hQ_lt : p * t ^ r < (u + v) ^ (p - 1) := by
    have hlt1 : u ^ p + v ^ p < (u + v) ^ p := pow_add_pow_lt_add_pow hu hv p (by omega)
    have hlt2 : (u + v) * (p * t ^ r) < (u + v) * (u + v) ^ (p - 1) := by
      rw [← hQ, ← pow_succ', show p - 1 + 1 = p by omega]
      exact hlt1
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hup : p ^ p * t ^ r < (s ^ (p - 1)) ^ r := by
    have hmul := Nat.mul_lt_mul_of_pos_left hQ_lt (pow_pos hp.pos (p - 1))
    have hlhs : p ^ (p - 1) * (p * t ^ r) = p ^ p * t ^ r := by
      calc p ^ (p - 1) * (p * t ^ r) = (p ^ (p - 1) * p) * t ^ r := by ring
        _ = p ^ p * t ^ r := by rw [hpp_pow]
    have hrhs : p ^ (p - 1) * (u + v) ^ (p - 1) = (s ^ (p - 1)) ^ r := by
      calc p ^ (p - 1) * (u + v) ^ (p - 1) = ((u + v) * p) ^ (p - 1) := by
            rw [mul_comm, ← mul_pow]
        _ = (s ^ r) ^ (p - 1) := by rw [hs]
        _ = (s ^ (p - 1)) ^ r := by rw [← pow_mul, mul_comm r (p - 1), pow_mul]
    rwa [hlhs, hrhs] at hmul
  have ht_lt : t < s ^ (p - 1) := by
    have htr_lt : t ^ r < (s ^ (p - 1)) ^ r := by
      have h1 : t ^ r ≤ p ^ p * t ^ r := Nat.le_mul_of_pos_left (t ^ r) (pow_pos hp.pos p)
      omega
    by_contra hge
    have hle : (s ^ (p - 1)) ^ r ≤ t ^ r := Nat.pow_le_pow_left (by omega) r
    omega
  have hlow : (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * p ^ p * t ^ r := by
    have hle1 : (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) :=
      add_pow_le_two_pow_mul_pow_add_pow u v p (by omega)
    have hle2 : (u + v) * (u + v) ^ (p - 1) ≤ (u + v) * (2 ^ (p - 1) * (p * t ^ r)) := by
      rw [← pow_succ', show p - 1 + 1 = p by omega]
      calc (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := hle1
        _ = 2 ^ (p - 1) * ((u + v) * (p * t ^ r)) := by rw [hQ]
        _ = (u + v) * (2 ^ (p - 1) * (p * t ^ r)) := by ring
    have hle3 : (u + v) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ r) :=
      Nat.le_of_mul_le_mul_left hle2 hsum_pos
    have hmul := Nat.mul_le_mul_left (p ^ (p - 1)) hle3
    have hlhs : p ^ (p - 1) * (u + v) ^ (p - 1) = (s ^ (p - 1)) ^ r := by
      calc p ^ (p - 1) * (u + v) ^ (p - 1) = ((u + v) * p) ^ (p - 1) := by
            rw [mul_comm, ← mul_pow]
        _ = (s ^ r) ^ (p - 1) := by rw [hs]
        _ = (s ^ (p - 1)) ^ r := by rw [← pow_mul, mul_comm r (p - 1), pow_mul]
    have hrhs : p ^ (p - 1) * (2 ^ (p - 1) * (p * t ^ r)) = 2 ^ (p - 1) * p ^ p * t ^ r := by
      calc p ^ (p - 1) * (2 ^ (p - 1) * (p * t ^ r))
          = 2 ^ (p - 1) * (p ^ (p - 1) * p) * t ^ r := by ring
        _ = 2 ^ (p - 1) * p ^ p * t ^ r := by rw [hpp_pow]
    rwa [hlhs, hrhs] at hmul
  have hpar : (u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1) := by
    have hcop2p : Nat.Coprime (2 ^ r) p := by
      have h2p : Nat.Coprime 2 p := by
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (fun h => by
          have := Nat.le_of_dvd (by decide : 0 < 2) h
          omega)
      exact h2p.pow_left r
    by_cases hu2 : u % 2 = 1
    · by_cases hv2 : v % 2 = 1
      · left
        have h2sum : 2 ∣ u + v := by omega
        have h2sr : 2 ∣ s ^ r := by rw [← hs]; exact dvd_mul_of_dvd_left h2sum p
        have h2s : 2 ∣ s := Nat.prime_two.dvd_of_dvd_pow h2sr
        have h2r_sr : 2 ^ r ∣ (u + v) * p := by rw [hs]; exact pow_dvd_pow_of_dvd h2s r
        have h2r : 2 ^ r ∣ u + v := hcop2p.dvd_of_dvd_mul_right h2r_sr
        have h32 : 32 ∣ u + v :=
          dvd_trans (by rw [show (32 : ℕ) = 2 ^ 5 by decide]; exact pow_dvd_pow 2 hr5) h2r
        exact ⟨hu2, hv2, h2s, h2r, h32⟩
      · right
        have hsodd : s % 2 = 1 := by
          by_contra hse
          have h2s : 2 ∣ s := by omega
          have h2sr : 2 ∣ (u + v) * p := by rw [hs]; exact dvd_pow h2s hr0
          rcases Nat.prime_two.dvd_mul.mp h2sr with h2sum | h2p
          · omega
          · have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hpodd
            omega
        exact ⟨by omega, hsodd⟩
    · have hv2 : v % 2 = 1 := by
        by_contra hve
        have h2u : 2 ∣ u := by omega
        have h2v : 2 ∣ v := by omega
        have h2g : 2 ∣ u.gcd v := Nat.dvd_gcd h2u h2v
        rw [huv.gcd_eq_one] at h2g
        omega
      right
      have hsodd : s % 2 = 1 := by
        by_contra hse
        have h2s : 2 ∣ s := by omega
        have h2sr : 2 ∣ (u + v) * p := by rw [hs]; exact dvd_pow h2s hr0
        rcases Nat.prime_two.dvd_mul.mp h2sr with h2sum | h2p
        · omega
        · have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hpodd
          omega
      exact ⟨by omega, hsodd⟩
  by_cases h5 : p = 5 ∨ r = 5
  · exact h1 u v p r s t hu hv huv hp hp5 hr hr5 hrp h5 hpS hps hpr1 hs hp_le_s hpt ht_ge
      htmod htodd hus hvs hst hqt hup ht_lt hlow hpar heq
  · have hp7 : 7 ≤ p := by
      have hp6 : p ≠ 6 := fun h => by subst h; norm_num at hp
      omega
    have hr7 : 7 ≤ r := by
      have hr6 : r ≠ 6 := fun h => by subst h; norm_num at hr
      omega
    rcases lt_or_gt_of_ne hrp with hr_lt_p | hp_lt_r
    · exact h3 u v p r s t hu hv huv hp hr hr7 hr_lt_p hpS hps hpr1 hs hp_le_s hpt ht_ge
        htmod htodd hus hvs hst hqt hup ht_lt hlow hpar heq
    · exact h2 u v p r s t hu hv huv hp hp7 hr hp_lt_r hpS hps hpr1 hs hp_le_s hpt ht_ge
        htmod htodd hus hvs hst hqt hup ht_lt hlow hpar heq

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1
