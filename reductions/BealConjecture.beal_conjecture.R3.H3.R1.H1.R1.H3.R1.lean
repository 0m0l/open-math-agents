import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H3.R1 of step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H3
-- Credit: @njridings
-- Proves unconditionally for coprime positive a, b, odd prime k != 7, r = 4 or odd prime r != k,
-- k nmid a + b, a + b = s^r, 2 <= t, (a^k + b^k) / (a + b) = t^r:
--   1. Full coprimality (a.Coprime s, b.Coprime s, s.Coprime t) and 2 <= s.
--   2. Universal cyclotomic prime-divisor support: forall q prime, q | t -> 2 * k | q - 1,
--      forcing t % (2 * k) = 1, t % 2 = 1, and 2 * k + 1 <= t.
--   3. Sharp height bounds: t < s^(k - 1) and (s^(k - 1))^r <= 2^(k - 1) * t^r.
--   4. Parity dichotomy: either a, b odd with 2 | s and 2^r | a + b, or opposite parity with s odd.
-- Splits cleanly into H1 (r = 4), H2 (odd prime r < k), and H3 (odd prime k < r).

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1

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

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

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

private theorem prime_dvd_Q_two_mul_split {a b Q p q : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hab : a.Coprime b) (hsum_pos : 0 < a + b) (hnotp : ¬ p ∣ a + b)
    (hQ : a ^ p + b ^ p = (a + b) * Q) (hq : q.Prime) (hqQ : q ∣ Q) : 2 * p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqpow : q ∣ a ^ p + b ^ p := by
    rw [hQ]
    exact dvd_mul_of_dvd_right hqQ (a + b)
  have hqp : q ≠ p := by
    intro hpe
    subst hpe
    have h0 : ((a ^ q + b ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqpow
    push_cast at h0
    rw [ZMod.pow_card, ZMod.pow_card] at h0
    have hqS : q ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) q).mp (by push_cast; exact h0)
    exact hnotp hqS
  have hqnotS : ¬ q ∣ a + b :=
    fun hqS => not_dvd_Q_of_dvd_sum_ne hp hodd hab hsum_pos hQ hq hqp hqS hqQ
  have hqne2 : q ≠ 2 := by
    intro hq2
    subst hq2
    have h0 : ((a ^ p + b ^ p : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hqpow
    push_cast at h0
    have hmod2 : ∀ x : ZMod 2, x ^ p = x := by
      intro x
      have hx : x = 0 ∨ x = 1 := by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hx with rfl | rfl
      · exact zero_pow hp.ne_zero
      · exact one_pow p
    rw [hmod2, hmod2] at h0
    have h2S : 2 ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) 2).mp (by push_cast; exact h0)
    exact hqnotS h2S
  have hsumZ : (a : ZMod q) ^ p + (b : ZMod q) ^ p = 0 := by
    have h0 : ((a ^ p + b ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqpow
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hpowZ : (a : ZMod q) ^ p = (-(b : ZMod q)) ^ p := by
    rw [hodd.neg_pow]
    exact eq_neg_of_add_eq_zero_left hsumZ
  have hbne0 : -(b : ZMod q) ≠ 0 := by
    intro hneg0
    have hb0 : (b : ZMod q) = 0 := neg_eq_zero.mp hneg0
    have hqb : q ∣ b := (ZMod.natCast_eq_zero_iff b q).mp hb0
    have hqa : q ∣ a := hq.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hqb hp.ne_zero)).mp hqpow)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hpq1 : p ∣ q - 1 := by
    rcases equal_or_split hp hbne0 hpowZ with hab_eq | hdiv
    · exfalso
      have hadd0 : ((a + b : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [hab_eq, neg_add_cancel]
      exact hqnotS ((ZMod.natCast_eq_zero_iff (a + b) q).mp hadd0)
    · exact hdiv
  have h2q1 : 2 ∣ q - 1 := by
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hqne2)
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hcop2p : Nat.Coprime 2 p := by
    have hpne2 : p ≠ 2 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have hp2 := hp.two_le
      omega)
  exact hcop2p.mul_dvd_of_dvd_of_dvd h2q1 hpq1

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

private theorem coprime_of_pow_dvd_eq {a b s r : ℕ} (hr : r ≠ 0) (hab : a.Coprime b)
    (hs : a + b = s ^ r) : a.Coprime s ∧ b.Coprime s := by
  have has_pow : a.Coprime (s ^ r) := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqa hqsr
    rw [← hs] at hqsr
    have hqb : q ∣ b := (Nat.dvd_add_right hqa).mp hqsr
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hbs_pow : b.Coprime (s ^ r) := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqb hqsr
    rw [← hs] at hqsr
    have hqa : q ∣ a := (Nat.dvd_add_left hqb).mp hqsr
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  exact ⟨has_pow.coprime_dvd_right (dvd_pow_self s hr),
         hbs_pow.coprime_dvd_right (dvd_pow_self s hr)⟩

def H1 : Prop :=
  ∀ a b k s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 →
    ¬ k ∣ a + b → a + b = s ^ 4 → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ 4 ≤ 2 ^ (k - 1) * t ^ 4 →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 16 ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ 4

def H2 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → 5 ≤ k → k ≠ 7 →
    r.Prime → Odd r → r < k → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 →
    r.Prime → 5 ≤ r → k < r → ¬ k ∣ a + b → a + b = s ^ r → 2 ≤ s → 2 * k + 1 ≤ t →
    t % (2 * k) = 1 → t % 2 = 1 → a.Coprime s → b.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r →
    ((a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨ (a % 2 ≠ b % 2 ∧ s % 2 = 1)) →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 a b k r s t ha hb hab hk hko hk7 hr hkn hs hrk ht2 heq
  have hr3 : 3 ≤ r := by
    rcases hr with rfl | ⟨hrp, hro⟩
    · decide
    · obtain ⟨m, hm⟩ := hro
      have := hrp.two_le
      omega
  have hr0 : r ≠ 0 := by omega
  have hk3 : 3 ≤ k := by
    obtain ⟨m, hm⟩ := hko
    have := hk.two_le
    omega
  have hsum_pos : 0 < a + b := by omega
  have hQ : a ^ k + b ^ k = (a + b) * t ^ r := by
    have hd : a + b ∣ a ^ k + b ^ k := hko.nat_add_dvd_pow_add_pow a b
    have hmul := Nat.div_mul_cancel hd
    rw [heq] at hmul
    rw [← hmul, mul_comm]
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s ≤ 1 := by omega
    have hpow : s ^ r ≤ 1 := by
      calc s ^ r ≤ 1 ^ r := Nat.pow_le_pow_left hs1 r
        _ = 1 := one_pow r
    omega
  have ⟨has, hbs⟩ := coprime_of_pow_dvd_eq hr0 hab hs
  have hst : s.Coprime t := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqs hqt
    have hqS : q ∣ a + b := by rw [hs]; exact dvd_pow hqs hr0
    have hqQ : q ∣ t ^ r := dvd_pow hqt hr0
    have hqk : q ≠ k := fun h => hkn (h ▸ hqS)
    exact not_dvd_Q_of_dvd_sum_ne hk hko hab hsum_pos hQ hq hqk hqS hqQ
  have hqt : ∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1 := by
    intro q hq hqd
    exact prime_dvd_Q_two_mul_split hk hko hab hsum_pos hkn hQ hq (dvd_pow hqd hr0)
  have htmod : t % (2 * k) = 1 := mod_eq_one_of_prime_factors (2 * k) (by omega) t (by omega) hqt
  have htodd : t % 2 = 1 := by
    have hdiv := (Nat.div_add_mod t (2 * k)).symm
    rw [htmod] at hdiv
    have : t = 2 * (k * (t / (2 * k))) + 1 := by
      calc t = 2 * k * (t / (2 * k)) + 1 := hdiv
        _ = 2 * (k * (t / (2 * k))) + 1 := by ring
    omega
  have ht_ge : 2 * k + 1 ≤ t := by
    have hdiv := (Nat.div_add_mod t (2 * k)).symm
    have hqpos : 1 ≤ t / (2 * k) := by
      by_contra h0
      have hzero : t / (2 * k) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hzero, mul_zero, zero_add, htmod] at hdiv
      omega
    have hmul : 2 * k * 1 ≤ 2 * k * (t / (2 * k)) := Nat.mul_le_mul_left (2 * k) hqpos
    rw [mul_one] at hmul
    omega
  have htr_lt : t ^ r < (s ^ (k - 1)) ^ r := by
    have hlt1 : a ^ k + b ^ k < (a + b) ^ k := pow_add_pow_lt_add_pow ha hb k (by omega)
    have hlt2 : (a + b) * t ^ r < (a + b) * (a + b) ^ (k - 1) := by
      rw [← hQ, ← pow_succ', show k - 1 + 1 = k by omega]
      exact hlt1
    have hlt3 : t ^ r < (a + b) ^ (k - 1) := Nat.lt_of_mul_lt_mul_left hlt2
    rwa [hs, ← pow_mul, mul_comm r (k - 1), pow_mul] at hlt3
  have ht_lt : t < s ^ (k - 1) := by
    by_contra hge
    have hle : (s ^ (k - 1)) ^ r ≤ t ^ r := Nat.pow_le_pow_left (by omega) r
    omega
  have hlow : (s ^ (k - 1)) ^ r ≤ 2 ^ (k - 1) * t ^ r := by
    have hle1 : (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) :=
      add_pow_le_two_pow_mul_pow_add_pow a b k (by omega)
    have hle2 : (a + b) * (a + b) ^ (k - 1) ≤ (a + b) * (2 ^ (k - 1) * t ^ r) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
      calc (a + b) ^ k ≤ 2 ^ (k - 1) * (a ^ k + b ^ k) := hle1
        _ = 2 ^ (k - 1) * ((a + b) * t ^ r) := by rw [hQ]
        _ = (a + b) * (2 ^ (k - 1) * t ^ r) := by ring
    have hle3 : (a + b) ^ (k - 1) ≤ 2 ^ (k - 1) * t ^ r := Nat.le_of_mul_le_mul_left hle2 hsum_pos
    rwa [hs, ← pow_mul, mul_comm r (k - 1), pow_mul] at hle3
  have hpar : (a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ a + b) ∨
      (a % 2 ≠ b % 2 ∧ s % 2 = 1) := by
    by_cases ha2 : a % 2 = 1
    · by_cases hb2 : b % 2 = 1
      · left
        have h2sr : 2 ∣ s ^ r := by rw [← hs]; omega
        have h2s : 2 ∣ s := Nat.prime_two.dvd_of_dvd_pow h2sr
        have h2r : 2 ^ r ∣ a + b := by rw [hs]; exact pow_dvd_pow_of_dvd h2s r
        exact ⟨ha2, hb2, h2s, h2r⟩
      · right
        have hsodd : s % 2 = 1 := by
          by_contra hse
          have h2s : 2 ∣ s := by omega
          have h2sr : 2 ∣ s ^ r := dvd_pow h2s hr0
          rw [← hs] at h2sr
          omega
        exact ⟨by omega, hsodd⟩
    · have hb2 : b % 2 = 1 := by
        by_contra hbe
        have h2a : 2 ∣ a := by omega
        have h2b : 2 ∣ b := by omega
        have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd h2a h2b
        rw [hab.gcd_eq_one] at h2g
        omega
      right
      have hsodd : s % 2 = 1 := by
        by_contra hse
        have h2s : 2 ∣ s := by omega
        have h2sr : 2 ∣ s ^ r := dvd_pow h2s hr0
        rw [← hs] at h2sr
        omega
      exact ⟨by omega, hsodd⟩
  rcases hr with rfl | ⟨hrp, hro⟩
  · have hpar4 : (a % 2 = 1 ∧ b % 2 = 1 ∧ 2 ∣ s ∧ 16 ∣ a + b) ∨
        (a % 2 ≠ b % 2 ∧ s % 2 = 1) := hpar
    exact h1 a b k s t ha hb hab hk hko hk7 hkn hs hs2 ht_ge htmod htodd has hbs hst
      hqt ht_lt hlow hpar4 heq
  · rcases lt_or_gt_of_ne hrk with hr_lt_k | hk_lt_r
    · have hk5 : 5 ≤ k := by
        obtain ⟨m, hm⟩ := hko
        omega
      exact h2 a b k r s t ha hb hab hk hk5 hk7 hrp hro hr_lt_k hkn hs hs2 ht_ge htmod htodd
        has hbs hst hqt ht_lt hlow hpar heq
    · have hr5 : 5 ≤ r := by
        obtain ⟨m, hm⟩ := hro
        omega
      exact h3 a b k r s t ha hb hab hk hko hk7 hrp hr5 hk_lt_r hkn hs hs2 ht_ge htmod htodd
        has hbs hst hqt ht_lt hlow hpar heq

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1
