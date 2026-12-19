import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H1.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @njridings
-- Proves unconditionally for odd coprime 0 < u < v, odd w with prime support 1 mod 4, prime p >= 5,
-- and (u^2)^p + (v^2)^p = 2 * w^p:
--   1. w % 4 = 1 and 5 <= w.
--   2. Exact binomial expansion of the cyclotomic cofactor Q = ((u^2)^p + (v^2)^p) / (u^2 + v^2),
--      yielding gcd((u^2 + v^2)/2, Q) | p, exact p || Q when p | u^2 + v^2, and p < Q unconditionally.
--   3. Every prime q != p dividing Q satisfies 4 * p | q - 1 (combining ZMod q order-p splitting with q % 4 = 1).
--   4. Full unramified/ramified p-th power descent splitting into three distinct Diophantine families:
--      H1: fixed prime p = 5 (signature (10, 10, 5) with 20 | q - 1 cofactor support)
--      H2: unramified primes p >= 7 (p nmid u^2 + v^2)
--      H3: ramified primes p >= 7 (p | u^2 + v^2, enriched with p % 4 = 1 and exact p^(p-1) descent)

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem prime_mod_four_of_dvd_sq_add_sq {a b q : ℕ} (hab : a.Coprime b)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ a ^ 2 + b ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb : ¬ q ∣ b := by
    intro hqb
    have hqa2 : q ∣ a ^ 2 := (Nat.dvd_add_left (dvd_pow hqb (by decide : (2 : ℕ) ≠ 0))).mp hdvd
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa2
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqa, hqb⟩) hab
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h
    exact hqb ((ZMod.natCast_eq_zero_iff b q).mp h)
  have hsum : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
    have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hsq : ((a : ZMod q) * (b : ZMod q)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, inv_pow]
    have ha2 : (a : ZMod q) ^ 2 = -((b : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hsum
    rw [ha2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb0)]
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨_, by rw [← sq, hsq]⟩
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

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

private theorem mod_four_eq_one_of_prime_factors :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hq
    by_cases hn1 : n = 1
    · rw [hn1]
    · set q := n.minFac
      have hqp : q.Prime := Nat.minFac_prime hn1
      have hqn : q ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hqn
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hmlt : m < n := by
        have hq2 : 2 ≤ q := hqp.two_le
        nlinarith
      have hq4 : q % 4 = 1 := hq q hqp ⟨m, hm⟩
      have hm4 : m % 4 = 1 := ih m hmlt hmpos (fun r hr hrm => hq r hr (dvd_trans hrm ⟨q, by rw [hm, mul_comm]⟩))
      rw [hm, Nat.mul_mod, hq4, hm4]

private theorem odd_sq_mod_four {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 4 = 1 := by
  have h4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases h4 with h | h
  · calc x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
      _ = 1 ^ 2 % 4 := by rw [h]
      _ = 1 := by decide
  · calc x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
      _ = 3 ^ 2 % 4 := by rw [h]
      _ = 1 := by decide

private theorem two_mul_lt_nine_pow : ∀ n : ℕ, 1 ≤ n → 2 * (n + 1) < 9 ^ n := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · rw [hk0]
      decide
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      rw [pow_succ]
      omega

private theorem phi_binom_eq {X Y Q p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hXY : 0 < X + Y) (hQ : X ^ p + Y ^ p = (X + Y) * Q) :
    (Q : ℤ) = (p : ℤ) * (-(Y : ℤ)) ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1),
        ((X + Y : ℕ) : ℤ) ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) *
          ((p.choose (j + 2) : ℕ) : ℤ) := by
  set S : ℤ := ((X + Y : ℕ) : ℤ) with hSdef
  have hS0 : S ≠ 0 := by
    rw [hSdef]
    exact_mod_cast (show X + Y ≠ 0 by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hnegY : (-(Y : ℤ)) ^ p = -((Y : ℤ) ^ p) := hp_odd.neg_pow (Y : ℤ)
  have hXeq : (X : ℤ) = S + (-(Y : ℤ)) := by
    rw [hSdef]
    push_cast
    ring
  have hbinom : (X : ℤ) ^ p =
      (∑ k ∈ Finset.range p,
        S ^ (k + 1) * (-(Y : ℤ)) ^ (p - (k + 1)) * ((p.choose (k + 1) : ℕ) : ℤ))
      + S ^ 0 * (-(Y : ℤ)) ^ (p - 0) * ((p.choose 0 : ℕ) : ℤ) := by
    calc (X : ℤ) ^ p = (S + (-(Y : ℤ))) ^ p := by rw [hXeq]
      _ = ∑ m ∈ Finset.range (p + 1),
            S ^ m * (-(Y : ℤ)) ^ (p - m) * ((p.choose m : ℕ) : ℤ) := add_pow S (-(Y : ℤ)) p
      _ = _ := Finset.sum_range_succ'
            (fun m => S ^ m * (-(Y : ℤ)) ^ (p - m) * ((p.choose m : ℕ) : ℤ)) p
  have hsum1 : (X : ℤ) ^ p + (Y : ℤ) ^ p =
      ∑ k ∈ Finset.range p,
        S ^ (k + 1) * (-(Y : ℤ)) ^ (p - (k + 1)) * ((p.choose (k + 1) : ℕ) : ℤ) := by
    have h0term : S ^ 0 * (-(Y : ℤ)) ^ (p - 0) * ((p.choose 0 : ℕ) : ℤ) = -((Y : ℤ) ^ p) := by
      simp [hnegY]
    rw [h0term] at hbinom
    linarith
  have hrf : Finset.range p = Finset.range ((p - 1) + 1) := by
    congr 1
    omega
  rw [hrf, Finset.sum_range_succ'] at hsum1
  have hfirst : S ^ (0 + 1) * (-(Y : ℤ)) ^ (p - (0 + 1)) * ((p.choose (0 + 1) : ℕ) : ℤ) =
      S * ((p : ℤ) * (-(Y : ℤ)) ^ (p - 1)) := by
    have hc1 : p.choose 1 = p := Nat.choose_one_right p
    have h01 : 0 + 1 = 1 := rfl
    rw [h01, pow_one, hc1]
    ring
  have htail : (∑ j ∈ Finset.range (p - 1),
      S ^ (j + 1 + 1) * (-(Y : ℤ)) ^ (p - (j + 1 + 1)) * ((p.choose (j + 1 + 1) : ℕ) : ℤ)) =
      S * ∑ j ∈ Finset.range (p - 1),
        S ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) * ((p.choose (j + 2) : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hpow : S ^ (j + 1 + 1) = S * S ^ (j + 1) := by
      rw [pow_succ, mul_comm]
    rw [hpow]
    have h12 : j + 1 + 1 = j + 2 := rfl
    rw [h12]
    ring
  have hQZ : (X : ℤ) ^ p + (Y : ℤ) ^ p = S * (Q : ℤ) := by
    rw [hSdef]
    exact_mod_cast hQ
  have hmul : S * (Q : ℤ) = S * ((p : ℤ) * (-(Y : ℤ)) ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1),
        S ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) * ((p.choose (j + 2) : ℕ) : ℤ)) := by
    rw [← hQZ, hsum1, hfirst, htail]
    ring
  exact mul_left_cancel₀ hS0 hmul

private theorem not_dvd_Q_of_dvd_sum_ne {X Y Q p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : X.Coprime Y) (hXY : 0 < X + Y) (hQ : X ^ p + Y ^ p = (X + Y) * Q)
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∣ X + Y) : ¬ q ∣ Q := by
  intro hqQ
  have hbinom := phi_binom_eq hp hp5 hXY hQ
  have hqSZ : (q : ℤ) ∣ ((X + Y : ℕ) : ℤ) := Int.ofNat_dvd.mpr hqS
  have hqQZ : (q : ℤ) ∣ (Q : ℤ) := Int.ofNat_dvd.mpr hqQ
  have hqtail : (q : ℤ) ∣ ∑ j ∈ Finset.range (p - 1),
      ((X + Y : ℕ) : ℤ) ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) *
        ((p.choose (j + 2) : ℕ) : ℤ) := by
    refine Finset.dvd_sum (fun j _ => ?_)
    have hd1 : (q : ℤ) ∣ ((X + Y : ℕ) : ℤ) ^ (j + 1) := dvd_pow hqSZ (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 _) _
  have hqfirst : (q : ℤ) ∣ (p : ℤ) * (-(Y : ℤ)) ^ (p - 1) := by
    have hsub := dvd_sub hqQZ hqtail
    rw [hbinom, add_sub_cancel_right] at hsub
    exact hsub
  have hqZprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hqZprime.dvd_mul.mp hqfirst with hqpZ | hqYp
  · have hqpd : q ∣ p := Int.ofNat_dvd.mp hqpZ
    rcases (Nat.dvd_prime hp).mp hqpd with hq1 | hqe
    · exact hq.ne_one hq1
    · exact hqp hqe
  · have hqnegY : (q : ℤ) ∣ -(Y : ℤ) := hqZprime.dvd_of_dvd_pow hqYp
    have hqYZ : (q : ℤ) ∣ (Y : ℤ) := dvd_neg.mp hqnegY
    have hqY : q ∣ Y := Int.ofNat_dvd.mp hqYZ
    have hqX : q ∣ X := (Nat.dvd_add_left hqY).mp hqS
    have hqg : q ∣ X.gcd Y := Nat.dvd_gcd hqX hqY
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem prime_exact_dvd_Q {X Y Q p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : X.Coprime Y) (hXY : 0 < X + Y) (hQ : X ^ p + Y ^ p = (X + Y) * Q)
    (hpS : p ∣ X + Y) : p ∣ Q ∧ ¬ p ^ 2 ∣ Q := by
  have hbinom := phi_binom_eq hp hp5 hXY hQ
  have hpSZ : (p : ℤ) ∣ ((X + Y : ℕ) : ℤ) := Int.ofNat_dvd.mpr hpS
  have hp2tail : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (p - 1),
      ((X + Y : ℕ) : ℤ) ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) *
        ((p.choose (j + 2) : ℕ) : ℤ) := by
    refine Finset.dvd_sum (fun j hj => ?_)
    have hjlt : j < p - 1 := Finset.mem_range.mp hj
    by_cases hjtop : j + 2 < p
    · have hch : p ∣ p.choose (j + 2) := hp.dvd_choose_self (by omega) hjtop
      have hchZ : (p : ℤ) ∣ ((p.choose (j + 2) : ℕ) : ℤ) := Int.ofNat_dvd.mpr hch
      have hd1 : (p : ℤ) ∣ ((X + Y : ℕ) : ℤ) ^ (j + 1) := dvd_pow hpSZ (by omega)
      have hd2 : (p : ℤ) * (p : ℤ) ∣
          ((X + Y : ℕ) : ℤ) ^ (j + 1) * ((p.choose (j + 2) : ℕ) : ℤ) :=
        mul_dvd_mul hd1 hchZ
      have hd3 : (p : ℤ) ^ 2 ∣
          ((X + Y : ℕ) : ℤ) ^ (j + 1) * ((p.choose (j + 2) : ℕ) : ℤ) := by
        simpa [sq] using hd2
      obtain ⟨c, hc⟩ := hd3
      refine ⟨c * (-(Y : ℤ)) ^ (p - (j + 2)), ?_⟩
      calc ((X + Y : ℕ) : ℤ) ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) *
              ((p.choose (j + 2) : ℕ) : ℤ)
          = (((X + Y : ℕ) : ℤ) ^ (j + 1) * ((p.choose (j + 2) : ℕ) : ℤ)) *
              (-(Y : ℤ)) ^ (p - (j + 2)) := by ring
        _ = (p : ℤ) ^ 2 * c * (-(Y : ℤ)) ^ (p - (j + 2)) := by rw [hc]
        _ = (p : ℤ) ^ 2 * (c * (-(Y : ℤ)) ^ (p - (j + 2))) := by ring
    · have hjge2 : 2 ≤ j + 1 := by omega
      have hp2S : (p : ℤ) ^ 2 ∣ ((X + Y : ℕ) : ℤ) ^ (j + 1) :=
        dvd_trans (pow_dvd_pow_of_dvd hpSZ 2) (pow_dvd_pow ((X + Y : ℕ) : ℤ) hjge2)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2S _) _
  have hpQ : p ∣ Q := by
    have hptail : (p : ℤ) ∣ ∑ j ∈ Finset.range (p - 1),
        ((X + Y : ℕ) : ℤ) ^ (j + 1) * (-(Y : ℤ)) ^ (p - (j + 2)) *
          ((p.choose (j + 2) : ℕ) : ℤ) :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : (2 : ℕ) ≠ 0)) hp2tail
    have hpQZ : (p : ℤ) ∣ (Q : ℤ) := by
      rw [hbinom]
      exact dvd_add (dvd_mul_right (p : ℤ) _) hptail
    exact Int.ofNat_dvd.mp hpQZ
  refine ⟨hpQ, ?_⟩
  intro hp2Q
  have hp2QZ : (p : ℤ) ^ 2 ∣ (Q : ℤ) := by
    have h1 := Int.ofNat_dvd.mpr hp2Q
    simpa [Nat.cast_pow] using h1
  have hp2first : (p : ℤ) ^ 2 ∣ (p : ℤ) * (-(Y : ℤ)) ^ (p - 1) := by
    have hsub := dvd_sub hp2QZ hp2tail
    rw [hbinom, add_sub_cancel_right] at hsub
    exact hsub
  obtain ⟨c, hc⟩ := hp2first
  have hpYp : (p : ℤ) ∣ (-(Y : ℤ)) ^ (p - 1) := by
    refine ⟨c, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    calc (p : ℤ) * (-(Y : ℤ)) ^ (p - 1) = (p : ℤ) ^ 2 * c := hc
      _ = (p : ℤ) * ((p : ℤ) * c) := by ring
  have hpZprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpnegY : (p : ℤ) ∣ -(Y : ℤ) := hpZprime.dvd_of_dvd_pow hpYp
  have hpY : p ∣ Y := Int.ofNat_dvd.mp (dvd_neg.mp hpnegY)
  have hpX : p ∣ X := (Nat.dvd_add_left hpY).mp hpS
  have hpg : p ∣ X.gcd Y := Nat.dvd_gcd hpX hpY
  rw [hcop.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem prime_dvd_Q_split {X Y Q p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : X.Coprime Y) (hXY : 0 < X + Y) (hQ : X ^ p + Y ^ p = (X + Y) * Q)
    (hq : q.Prime) (hqQ : q ∣ Q) (hqp : q ≠ p) (hq4 : q % 4 = 1) : 4 * p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqnotS : ¬ q ∣ X + Y := fun hqS => not_dvd_Q_of_dvd_sum_ne hp hp5 hcop hXY hQ hq hqp hqS hqQ
  have hqpow : q ∣ X ^ p + Y ^ p := by
    rw [hQ]
    exact dvd_mul_of_dvd_right hqQ (X + Y)
  have hsumZ : (X : ZMod q) ^ p + (Y : ZMod q) ^ p = 0 := by
    have h0 : ((X ^ p + Y ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqpow
    simpa [Nat.cast_add, Nat.cast_pow] using h0
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpowZ : (X : ZMod q) ^ p = (-(Y : ZMod q)) ^ p := by
    rw [hp_odd.neg_pow]
    exact eq_neg_of_add_eq_zero_left hsumZ
  have hYne0 : -(Y : ZMod q) ≠ 0 := by
    intro hneg0
    have hY0 : (Y : ZMod q) = 0 := neg_eq_zero.mp hneg0
    have hqY : q ∣ Y := (ZMod.natCast_eq_zero_iff Y q).mp hY0
    have hqX : q ∣ X := by
      have hqXp : q ∣ X ^ p := (Nat.dvd_add_left (dvd_pow hqY hp.ne_zero)).mp hqpow
      exact hq.dvd_of_dvd_pow hqXp
    have hqg : q ∣ X.gcd Y := Nat.dvd_gcd hqX hqY
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hpq1 : p ∣ q - 1 := by
    rcases equal_or_split hp hYne0 hpowZ with hXYeq | hdiv
    · exfalso
      have hadd0 : ((X + Y : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [hXYeq, neg_add_cancel]
      exact hqnotS ((ZMod.natCast_eq_zero_iff (X + Y) q).mp hadd0)
    · exact hdiv
  have h4q1 : 4 ∣ q - 1 := by omega
  have hcop4p : Nat.Coprime 4 p := by
    have h2p : Nat.Coprime 2 p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)
    have h4p : Nat.Coprime (2 ^ 2) p := h2p.pow_left 2
    rwa [show (2 : ℕ) ^ 2 = 4 by decide] at h4p
  exact hcop4p.mul_dvd_of_dvd_of_dvd h4q1 hpq1

private theorem coprime_of_pow_coprime {a b p : ℕ} (hp : p ≠ 0)
    (h : (a ^ p).Coprime (b ^ p)) : a.Coprime b := by
  exact (h.coprime_dvd_left (dvd_pow_self a hp)).coprime_dvd_right (dvd_pow_self b hp)

private theorem p_lt_Q {X Y Q p : ℕ} (hp5 : 5 ≤ p) (hXpos : 0 < X) (hY9 : 9 ≤ Y)
    (hXYlt : X < Y) (hQ : X ^ p + Y ^ p = (X + Y) * Q) : p < Q := by
  have h9p : 2 * p < 9 ^ (p - 1) := by
    have h := two_mul_lt_nine_pow (p - 1) (by omega)
    have hpe : p - 1 + 1 = p := by omega
    rw [hpe] at h
    exact h
  have hYp : 2 * p * Y < Y ^ p := by
    have hYpow : Y ^ p = Y ^ (p - 1) * Y := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    rw [hYpow]
    have hle : 9 ^ (p - 1) ≤ Y ^ (p - 1) := Nat.pow_le_pow_left hY9 (p - 1)
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h9p hle) (by omega)
  have hlt2YQ : Y ^ p < 2 * Y * Q := by
    have h1 : Y ^ p < X ^ p + Y ^ p := by
      have : 0 < X ^ p := pow_pos hXpos p
      omega
    have h2 : X ^ p + Y ^ p < 2 * Y * Q := by
      rw [hQ]
      have hQpos : 0 < Q := by
        by_contra h0
        have hQ0 : Q = 0 := by omega
        rw [hQ0, mul_zero] at hQ
        have : 0 < Y ^ p := pow_pos (by omega : 0 < Y) p
        omega
      exact Nat.mul_lt_mul_of_pos_right (by omega : X + Y < 2 * Y) hQpos
    omega
  have hmul_lt : 2 * Y * p < 2 * Y * Q := by
    calc 2 * Y * p = 2 * p * Y := by ring
      _ < Y ^ p := hYp
      _ < 2 * Y * Q := hlt2YQ
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem descent_unramified {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu0 : 0 < u) (huv : u < v) (huo : u % 2 = 1) (hvo : v % 2 = 1)
    (hcop : u.Coprime v) (hqw : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1)
    (hnotp : ¬ p ∣ u ^ 2 + v ^ 2) (heq : (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p) :
    ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
      u ^ 2 + v ^ 2 = 2 * a ^ p ∧ (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * a ^ p * b ^ p ∧
      w = a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
  set X := u ^ 2
  set Y := v ^ 2
  have hcopXY : X.Coprime Y := (hcop.pow_left 2).pow_right 2
  have hXpos : 0 < X := by positivity
  have hY9 : 9 ≤ Y := by
    have hv3 : 3 ≤ v := by omega
    calc 9 = 3 ^ 2 := by decide
      _ ≤ v ^ 2 := Nat.pow_le_pow_left hv3 2
  have hXYlt : X < Y := Nat.pow_lt_pow_left huv (by decide)
  have hXYpos : 0 < X + Y := by omega
  have h2S : 2 ∣ X + Y := by
    have hX4 : X % 4 = 1 := odd_sq_mod_four huo
    have hY4 : Y % 4 = 1 := odd_sq_mod_four hvo
    omega
  obtain ⟨S, hS⟩ := h2S
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨Q, hQ⟩ := hp_odd.nat_add_dvd_pow_add_pow (x := X) (y := Y)
  have hSQ : S * Q = w ^ p := by
    have h2eq : 2 * (S * Q) = 2 * w ^ p := by
      calc 2 * (S * Q) = (2 * S) * Q := by ring
        _ = (X + Y) * Q := by rw [← hS]
        _ = X ^ p + Y ^ p := hQ.symm
        _ = 2 * w ^ p := heq
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2eq
  have hcopSQ : S.Coprime Q := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqS hqQ
    have hqXY : q ∣ X + Y := by rw [hS]; exact dvd_mul_of_dvd_right hqS 2
    have hqp : q ≠ p := fun h => hnotp (h ▸ hqXY)
    exact not_dvd_Q_of_dvd_sum_ne hp hp5 hcopXY hXYpos hQ hq hqp hqXY hqQ
  obtain ⟨a, ha⟩ :=
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcopSQ.gcd_eq_one) hSQ
  obtain ⟨b, hb⟩ :=
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcopSQ.symm.gcd_eq_one)
      (by rw [mul_comm]; exact hSQ)
  have hapos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow hp.ne_zero] at ha
    omega
  have hpQ : p < Q := p_lt_Q hp5 hXpos hY9 hXYlt hQ
  have hb1 : 1 < b := by
    by_contra hle
    have hb_pow : b ^ p ≤ 1 := by
      calc b ^ p ≤ 1 ^ p := Nat.pow_le_pow_left (by omega) p
        _ = 1 := one_pow p
    omega
  have hab : a.Coprime b := coprime_of_pow_coprime hp.ne_zero (by rw [← ha, ← hb]; exact hcopSQ)
  have hwab : w = a * b := by
    apply (Nat.pow_left_inj hp.ne_zero).mp
    rw [mul_pow, ← ha, ← hb, hSQ]
  have hqb : ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
    intro q hq hqb
    have hqQ : q ∣ Q := by rw [hb]; exact dvd_pow hqb hp.ne_zero
    have hq_w : q ∣ w := by rw [hwab]; exact dvd_mul_of_dvd_right hqb a
    have hq4 : q % 4 = 1 := hqw q hq hq_w
    have hqp : q ≠ p := by
      intro hpe
      subst hpe
      have hqXY : q ∣ X + Y := by
        have hqpow : q ∣ X ^ q + Y ^ q := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ (X + Y)
        have : Fact q.Prime := ⟨hq⟩
        have h0 : ((X ^ q + Y ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqpow
        push_cast at h0
        rw [ZMod.pow_card, ZMod.pow_card] at h0
        exact (ZMod.natCast_eq_zero_iff (X + Y) q).mp (by push_cast; exact h0)
      exact hnotp hqXY
    exact prime_dvd_Q_split hp hp5 hcopXY hXYpos hQ hq hqQ hqp hq4
  refine ⟨a, b, hapos, hb1, hab, ?_, ?_, hwab, hqb⟩
  · rw [hS, ha]
  · rw [hQ, hS, ha, hb]

private theorem descent_ramified {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu0 : 0 < u) (huv : u < v) (huo : u % 2 = 1) (hvo : v % 2 = 1)
    (hcop : u.Coprime v) (hqw : ∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1)
    (hpS0 : p ∣ u ^ 2 + v ^ 2) (heq : (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * w ^ p) :
    ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ b ∧
      u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p ∧
      (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * p ^ p * a ^ p * b ^ p ∧
      w = p * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
  set X := u ^ 2
  set Y := v ^ 2
  have hcopXY : X.Coprime Y := (hcop.pow_left 2).pow_right 2
  have hXpos : 0 < X := by positivity
  have hY9 : 9 ≤ Y := by
    have hv3 : 3 ≤ v := by omega
    calc 9 = 3 ^ 2 := by decide
      _ ≤ v ^ 2 := Nat.pow_le_pow_left hv3 2
  have hXYlt : X < Y := Nat.pow_lt_pow_left huv (by decide)
  have hXYpos : 0 < X + Y := by omega
  have h2S : 2 ∣ X + Y := by
    have hX4 : X % 4 = 1 := odd_sq_mod_four huo
    have hY4 : Y % 4 = 1 := odd_sq_mod_four hvo
    omega
  obtain ⟨S, hS⟩ := h2S
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨Q, hQ⟩ := hp_odd.nat_add_dvd_pow_add_pow (x := X) (y := Y)
  have hSQ : S * Q = w ^ p := by
    have h2eq : 2 * (S * Q) = 2 * w ^ p := by
      calc 2 * (S * Q) = (2 * S) * Q := by ring
        _ = (X + Y) * Q := by rw [← hS]
        _ = X ^ p + Y ^ p := hQ.symm
        _ = 2 * w ^ p := heq
    exact Nat.mul_left_cancel (by decide : 0 < 2) h2eq
  have hpS : p ∣ S := by
    have hp2S : p ∣ 2 * S := by rw [← hS]; exact hpS0
    rcases hp.dvd_mul.mp hp2S with hp2 | hpS
    · exfalso
      have := Nat.le_of_dvd (by decide : 0 < 2) hp2
      omega
    · exact hpS
  have ⟨hpQ, hnotp2Q⟩ := prime_exact_dvd_Q hp hp5 hcopXY hXYpos hQ hpS0
  obtain ⟨s', hs'⟩ := hpS
  obtain ⟨q', hq'⟩ := hpQ
  have hnotpq' : ¬ p ∣ q' := by
    intro hpq'
    obtain ⟨q'', hq''⟩ := hpq'
    exact hnotp2Q ⟨q'', by rw [hq', hq'']; ring⟩
  have hpw : p ∣ w := by
    have hpwp : p ∣ w ^ p := by
      rw [← hSQ, hs', hq']
      exact ⟨s' * (p * q'), by ring⟩
    exact hp.dvd_of_dvd_pow hpwp
  obtain ⟨w', hw'⟩ := hpw
  have hsq' : s' * q' = p ^ (p - 2) * w' ^ p := by
    have hp_split : p ^ p = p ^ (2 + (p - 2)) := congrArg (p ^ ·) (by omega)
    have hp2eq : p ^ 2 * (s' * q') = p ^ 2 * (p ^ (p - 2) * w' ^ p) := by
      calc p ^ 2 * (s' * q') = (p * s') * (p * q') := by ring
        _ = S * Q := by rw [← hs', ← hq']
        _ = w ^ p := hSQ
        _ = (p * w') ^ p := by rw [hw']
        _ = p ^ p * w' ^ p := mul_pow p w' p
        _ = p ^ (2 + (p - 2)) * w' ^ p := by rw [hp_split]
        _ = p ^ 2 * (p ^ (p - 2) * w' ^ p) := by rw [pow_add]; ring
    exact Nat.mul_left_cancel (pow_pos hp.pos 2) hp2eq
  have hcop_q'pp : q'.Coprime (p ^ (p - 2)) :=
    ((hp.coprime_iff_not_dvd.mpr hnotpq').symm).pow_right (p - 2)
  have hpp_s' : p ^ (p - 2) ∣ s' := by
    have hd : p ^ (p - 2) ∣ q' * s' := ⟨w' ^ p, by rw [mul_comm, hsq']⟩
    exact hcop_q'pp.symm.dvd_of_dvd_mul_left hd
  obtain ⟨s'', hs''⟩ := hpp_s'
  have hsq'' : s'' * q' = w' ^ p := by
    have hmul : p ^ (p - 2) * (s'' * q') = p ^ (p - 2) * w' ^ p := by
      calc p ^ (p - 2) * (s'' * q') = (p ^ (p - 2) * s'') * q' := by ring
        _ = s' * q' := by rw [← hs'']
        _ = p ^ (p - 2) * w' ^ p := hsq'
    exact Nat.mul_left_cancel (pow_pos hp.pos (p - 2)) hmul
  have hcop'' : s''.Coprime q' := by
    refine Nat.coprime_of_dvd ?_
    intro q hq hqs'' hqq'
    have hqXY : q ∣ X + Y := by
      rw [hS, hs', hs'']
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqs'' _) p) 2
    have hqQ : q ∣ Q := by
      rw [hq']
      exact dvd_mul_of_dvd_right hqq' p
    by_cases hqp : q = p
    · exact hnotpq' (hqp ▸ hqq')
    · exact not_dvd_Q_of_dvd_sum_ne hp hp5 hcopXY hXYpos hQ hq hqp hqXY hqQ
  obtain ⟨a, ha⟩ :=
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop''.gcd_eq_one) hsq''
  obtain ⟨b, hb⟩ :=
    exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop''.symm.gcd_eq_one)
      (by rw [mul_comm]; exact hsq'')
  have hapos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow hp.ne_zero] at ha
    rw [ha, mul_zero] at hs''
    rw [hs'', mul_zero] at hs'
    omega
  have hpQ_lt : p < Q := p_lt_Q hp5 hXpos hY9 hXYlt hQ
  have hq'gt1 : 1 < q' := by
    by_contra hle
    have h1 : Q ≤ p := by
      rw [hq']
      calc p * q' ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
        _ = p := mul_one p
    omega
  have hb1 : 1 < b := by
    by_contra hle
    have hb_pow : b ^ p ≤ 1 := by
      calc b ^ p ≤ 1 ^ p := Nat.pow_le_pow_left (by omega) p
        _ = 1 := one_pow p
    omega
  have hab : a.Coprime b := coprime_of_pow_coprime hp.ne_zero (by rw [← ha, ← hb]; exact hcop'')
  have hnotpb : ¬ p ∣ b := fun hpb => hnotpq' (by rw [hb]; exact dvd_pow hpb hp.ne_zero)
  have hwab : w = p * a * b := by
    have hw'ab : w' = a * b := by
      apply (Nat.pow_left_inj hp.ne_zero).mp
      rw [mul_pow, ← ha, ← hb, hsq'']
    rw [hw', hw'ab]
    ring
  have hqb : ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1 := by
    intro q hq hqb
    have hqQ : q ∣ Q := by
      rw [hq', hb]
      exact dvd_mul_of_dvd_right (dvd_pow hqb hp.ne_zero) p
    have hq_w : q ∣ w := by rw [hwab]; exact dvd_mul_of_dvd_right hqb (p * a)
    have hq4 : q % 4 = 1 := hqw q hq hq_w
    have hqp : q ≠ p := fun h => hnotpb (h ▸ hqb)
    exact prime_dvd_Q_split hp hp5 hcopXY hXYpos hQ hq hqQ hqp hq4
  have hsum_eq : u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p := by
    have hp1 : p * p ^ (p - 2) = p ^ (p - 1) := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    calc u ^ 2 + v ^ 2 = 2 * S := hS
      _ = 2 * (p * (p ^ (p - 2) * a ^ p)) := by rw [hs', hs'', ha]
      _ = 2 * (p * p ^ (p - 2)) * a ^ p := by ring
      _ = 2 * p ^ (p - 1) * a ^ p := by rw [hp1]
  have hfull_eq : (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * p ^ p * a ^ p * b ^ p := by
    have hpp : p ^ (p - 1) * p = p ^ p := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    calc (u ^ 2) ^ p + (v ^ 2) ^ p = (u ^ 2 + v ^ 2) * Q := hQ
      _ = (2 * p ^ (p - 1) * a ^ p) * (p * b ^ p) := by rw [hsum_eq, hq', hb]
      _ = 2 * (p ^ (p - 1) * p) * a ^ p * b ^ p := by ring
      _ = 2 * p ^ p * a ^ p * b ^ p := by rw [hpp]
  exact ⟨a, b, hapos, hb1, hab, hnotpb, hsum_eq, hfull_eq, hwab, hqb⟩

def H1 : Prop :=
  ∀ u v w : ℕ, 0 < u → u < v → 5 ≤ w → u % 2 = 1 → v % 2 = 1 → w % 4 = 1 →
    u.Coprime v → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    ((∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
        u ^ 2 + v ^ 2 = 2 * a ^ 5 ∧ (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * a ^ 5 * b ^ 5 ∧
        w = a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1) ∨
     (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 5 ∣ b ∧
        u ^ 2 + v ^ 2 = 2 * 625 * a ^ 5 ∧
        (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * 3125 * a ^ 5 * b ^ 5 ∧
        w = 5 * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1)) →
    (u ^ 2) ^ 5 + (v ^ 2) ^ 5 ≠ 2 * w ^ 5

def H2 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 7 ≤ p → 0 < u → u < v → 5 ≤ w →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime v → ¬ p ∣ u ^ 2 + v ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
      u ^ 2 + v ^ 2 = 2 * a ^ p ∧ (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * a ^ p * b ^ p ∧
      w = a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

def H3 : Prop :=
  ∀ p u v w : ℕ, p.Prime → 7 ≤ p → p % 4 = 1 → 0 < u → u < v → 5 ≤ w →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime v → p ∣ u ^ 2 + v ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ b ∧
      u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p ∧
      (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * p ^ p * a ^ p * b ^ p ∧
      w = p * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 p u v w hp hp5 hu0 huv hw0 huo hvo _hwo hcop hqw heq
  have hw4 : w % 4 = 1 := mod_four_eq_one_of_prime_factors w hw0 hqw
  have hw5 : 5 ≤ w := by
    have hwgt1 : 1 < w := by
      by_contra hle
      have hw1 : w = 1 := by omega
      rw [hw1, one_pow] at heq
      have hv3 : 3 ≤ v := by omega
      have hv2 : 9 ≤ v ^ 2 := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ v ^ 2 := Nat.pow_le_pow_left hv3 2
      have hvp : 9 ≤ (v ^ 2) ^ p := by
        calc 9 = 9 ^ 1 := by decide
          _ ≤ 9 ^ p := Nat.pow_le_pow_right (by decide : 0 < 9) (by omega)
          _ ≤ (v ^ 2) ^ p := Nat.pow_le_pow_left hv2 p
      omega
    omega
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    by_cases h5S : 5 ∣ u ^ 2 + v ^ 2
    · obtain ⟨a, b, ha, hb, hab, h5b, hsum, hfull, hwab, hqb⟩ :=
        descent_ramified hp (by omega) hu0 huv huo hvo hcop hqw h5S heq
      have hsum5 : u ^ 2 + v ^ 2 = 2 * 625 * a ^ 5 := by
        rwa [show (5 : ℕ) ^ (5 - 1) = 625 by decide] at hsum
      have hfull5 : (u ^ 2) ^ 5 + (v ^ 2) ^ 5 = 2 * 3125 * a ^ 5 * b ^ 5 := by
        rwa [show (5 : ℕ) ^ 5 = 3125 by decide] at hfull
      have hqb20 : ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1 := fun q hq hqb' => hqb q hq hqb'
      exact h1 u v w hu0 huv hw5 huo hvo hw4 hcop hqw
        (Or.inr ⟨a, b, ha, hb, hab, h5b, hsum5, hfull5, hwab, hqb20⟩) heq
    · obtain ⟨a, b, ha, hb, hab, hsum, hfull, hwab, hqb⟩ :=
        descent_unramified hp (by omega) hu0 huv huo hvo hcop hqw h5S heq
      have hqb20 : ∀ q : ℕ, q.Prime → q ∣ b → 20 ∣ q - 1 := fun q hq hqb' => hqb q hq hqb'
      exact h1 u v w hu0 huv hw5 huo hvo hw4 hcop hqw
        (Or.inl ⟨a, b, ha, hb, hab, hsum, hfull, hwab, hqb20⟩) heq
  · have hp7 : 7 ≤ p := by
      have hp6 : p ≠ 6 := fun h => by subst h; norm_num at hp
      omega
    by_cases hpS : p ∣ u ^ 2 + v ^ 2
    · have hp4 : p % 4 = 1 := prime_mod_four_of_dvd_sq_add_sq hcop hp (by omega) hpS
      have hdesc := descent_ramified hp hp5 hu0 huv huo hvo hcop hqw hpS heq
      exact h3 p u v w hp hp7 hp4 hu0 huv hw5 huo hvo hw4 hcop hpS hqw hdesc heq
    · have hdesc := descent_unramified hp hp5 hu0 huv huo hvo hcop hqw hpS heq
      exact h2 p u v w hp hp7 hu0 huv hw5 huo hvo hw4 hcop hpS hqw hdesc heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1
