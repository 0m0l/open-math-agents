import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1

/-!
# Even-Exponent Binary-Seed Structure, 5-Adic LTE Conservation, and 4-Way Dyadic/5-Support Split

Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2.R1.H2.R1
of step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2.R1.H2
Credit: @ApolloLaboratory

In the even binary-exponent regime (Even a, 6 <= a, a = n.factorization 2) for a unitary perfect
number n with 4 <= P.card, we prove unconditionally:

1. **Odd powerful core pinning and coprime cofactor split**: any prefix U <= R with
   prod_{q in U} q^(n.factorization q) = c forces Odd c, U = c.primeFactors,
   n.factorization q = c.factorization q >= 2 on U (closing all non-odd-powerful c outright),
   and coprime factorization g = (g.gcd c) * (g / g.gcd c) with g / g.gcd c dividing
   prod_{q in R \ U} q^(n.factorization q).
2. **Universal mod-3 seed exclusion and exact 3-adic conservation**: since Even a implies
   (1 + 2^a) % 3 = 2, neither B.prod id nor g is divisible by 3 (giving Coprime 6 on both),
   and n.factorization 3 = sum_{p in P} (1 + p).factorization 3
   + sum_{q in R} (1 + q^(n.factorization q)).factorization 3.
3. **Doubly-even regime (a % 4 = 0)**: 8 <= a, 2 <= padicValNat 2 a, (1 + 2^a) % 5 = 2
   (giving Coprime 30 on both B.prod id and g), and 8 | p - 1 with 17 <= p across B.
4. **Singly-even regime (a % 4 = 2)**: 5 divides 1 + 2^a so 5 in P union R; full Lifting-the-
   Exponent at 5 yields (1 + 2^a).factorization 5 = 1 + a.factorization 5 and exact 5-adic
   conservation across n; and every prime p != 5 dividing 1 + 2^a has odd multiplicative order
   d = orderOf (-4 : ZMod p) dividing a / 2 with (a / 2).minFac <= d, 4 * d | p - 1, and 13 <= p.

This partitions the step into 4 disjoint arithmetic subgoals:
- H1: a % 4 = 0 (8 <= a, 2 <= v_2(a), Coprime 30 seed factors, p % 8 = 1 and 17 <= p on B);
- H2: a % 4 = 2 and 5 in P (not 5 | a, 5 in B, g.Coprime 30, mod-5 exclusions across P and R);
- H3: a % 4 = 2 and 5 in R retained in U (only when 25 | c, pinning n.factorization 5 = c.factorization 5);
- H4: a % 4 = 2 and 5 in R \ U omitted into the tail (only when not 5 | c, with K < 5^(n.factorization 5)).
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1_H2_R1

theorem prime_five : Nat.Prime 5 := by decide

theorem even_seed_mod_three {a : ℕ} (ha : Even a) : (1 + 2 ^ a) % 3 = 2 := by
  obtain ⟨k, rfl⟩ := ha
  have hpow : 2 ^ (k + k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ j ih =>
      rw [show (j + 1) + (j + 1) = (j + j) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  omega

theorem mod4_zero_seed_mod_five {a : ℕ} (ha : a % 4 = 0) : (1 + 2 ^ a) % 5 = 2 := by
  have heq : a = 4 * (a / 4) := by omega
  have hpow : ∀ q : ℕ, 2 ^ (4 * q) % 5 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ j ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have h1 := hpow (a / 4)
  rw [← heq] at h1
  omega

theorem prime_ge_17_of_eight_dvd_sub_one {p : ℕ} (hp : p.Prime) (hdvd : 8 ∣ p - 1) :
    p % 8 = 1 ∧ 17 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmod8 : p % 8 = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hp1 : p = 1 := by omega
        rw [hp1] at hp
        exact absurd hp (by decide)
      · exact hpos
    omega
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have hp9 : p = 9 := by omega
    rw [hp9] at hp
    exact absurd hp (by decide)
  exact ⟨hmod8, hp17⟩

theorem neg_four_order_seed_prime {a p : ℕ} (ha_mod4 : a % 4 = 2) (ha6 : 6 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hdvd : p ∣ 1 + 2 ^ a) :
    p % 4 = 1 ∧ 13 ≤ p ∧ ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let u := a / 2
  have ha_eq : a = 2 * u := by omega
  have hu_odd : Odd u := ⟨a / 4, by omega⟩
  have hu3 : 3 ≤ u := by omega
  have hz_a : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz_a
  have hsq_neg1 : ((2 : ZMod p) ^ u) ^ 2 = -1 := by
    rw [← pow_mul, mul_comm, ← ha_eq]
    exact eq_neg_of_add_eq_zero_right hz_a
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hord4 : orderOf ((2 : ZMod p) ^ u) = 2 ^ (1 + 1) :=
    orderOf_eq_prime_pow
      (by
        rw [pow_one, hsq_neg1]
        exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.neg_one_ne_one_zmod hp_gt2)
      (by rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, hsq_neg1]; norm_num)
  have h2u_nz : (2 : ZMod p) ^ u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq_neg1
    exact one_ne_zero (neg_eq_zero.mp hsq_neg1.symm)
  have h4_sub : 4 ∣ p - 1 := by
    have hd := ZMod.orderOf_dvd_card_sub_one h2u_nz
    rwa [hord4] at hd
  have hp_mod4 : p % 4 = 1 := by
    have hp_ge2 := hp.two_le
    obtain ⟨k, hk⟩ := h4_sub
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hp1 : p = 1 := by omega
        rw [hp1] at hp
        exact absurd hp (by decide)
      · exact hpos
    omega
  have hp13 : 13 ≤ p := by
    by_contra hlt
    have hp_ge2 := hp.two_le
    have hp9 : p = 9 := by omega
    rw [hp9] at hp
    exact absurd hp (by decide)
  have h4pow : (4 : ZMod p) ^ u = -1 := by
    have h4eq : (4 : ZMod p) ^ u = (2 : ZMod p) ^ a := by
      rw [ha_eq, pow_mul]
      norm_num
    rw [h4eq]
    exact eq_neg_of_add_eq_zero_right hz_a
  have hneg4_pow : (-4 : ZMod p) ^ u = 1 := by
    obtain ⟨k, hk⟩ := hu_odd
    have hneg : (-4 : ZMod p) ^ u = -((4 : ZMod p) ^ u) := by
      rw [hk]
      calc
        (-4 : ZMod p) ^ (2 * k + 1) = ((-4 : ZMod p) ^ 2) ^ k * (-4) := by
          rw [pow_add, pow_mul, pow_one]
        _ = ((4 : ZMod p) ^ 2) ^ k * (-4) := by norm_num
        _ = -((4 : ZMod p) ^ (2 * k + 1)) := by
          rw [← pow_mul, pow_add, pow_one]
          ring
    rw [hneg, h4pow, neg_neg]
  let d := orderOf (-4 : ZMod p)
  have hd_u : d ∣ u := orderOf_dvd_of_pow_eq_one hneg4_pow
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_u (by omega)
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have h1 : (-4 : ZMod p) = 1 := orderOf_eq_one_iff.mp hd1
    have h5z : ((5 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h1
    have h5d : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h5z
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp prime_five).mp h5d)
  have hd_min : u.minFac ≤ d := by
    have hdp : d.minFac.Prime := Nat.minFac_prime hd_ne1
    have hd_mf_u : d.minFac ∣ u := (Nat.minFac_dvd d).trans hd_u
    exact (Nat.minFac_le_of_dvd hdp.two_le hd_mf_u).trans (Nat.minFac_le hd_pos)
  have hneg4_nz : (-4 : ZMod p) ≠ 0 := by
    intro h0
    have h4z : ((4 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h0
    have h4d : p ∣ 2 ^ 2 := (ZMod.natCast_eq_zero_iff 4 p).mp h4z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4d))
  have hd_sub : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hneg4_nz
  have hd_odd : Odd d := hu_odd.of_dvd_nat hd_u
  have hcop4 : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr hd_odd).pow_left 2
  have h4d : 4 * d ∣ p - 1 := hcop4.mul_dvd_of_dvd_of_dvd h4_sub hd_sub
  exact ⟨hp_mod4, hp13, d, hd_u, hd_min, h4d⟩

theorem four_pow_odd_mod_five {m : ℕ} (hm : Odd m) : 4 ^ m % 5 = 4 := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => decide
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

theorem four_pow_ten_mul_mod_25 (q : ℕ) : 4 ^ (10 * q) % 25 = 1 := by
  induction q with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

theorem factorization_five_four_pow_not_dvd {m : ℕ} (hm : Odd m) (h5 : ¬ 5 ∣ m) :
    (1 + 4 ^ m).factorization 5 = 1 := by
  have hmod4 : 4 ^ m % 5 = 4 := four_pow_odd_mod_five hm
  have hdvd5 : 5 ^ 1 ∣ 1 + 4 ^ m := ⟨(1 + 4 ^ m) / 5, by omega⟩
  have hmod10 : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by
    obtain ⟨k, rfl⟩ := hm
    omega
  have hne25 : (1 + 4 ^ m) % 25 ≠ 0 := by
    have heq : m = 10 * (m / 10) + m % 10 := by omega
    rcases hmod10 with h | h | h | h
    · rw [h] at heq
      rw [heq, pow_add, Nat.add_mod, Nat.mul_mod, four_pow_ten_mul_mod_25]
      decide
    · rw [h] at heq
      rw [heq, pow_add, Nat.add_mod, Nat.mul_mod, four_pow_ten_mul_mod_25]
      decide
    · rw [h] at heq
      rw [heq, pow_add, Nat.add_mod, Nat.mul_mod, four_pow_ten_mul_mod_25]
      decide
    · rw [h] at heq
      rw [heq, pow_add, Nat.add_mod, Nat.mul_mod, four_pow_ten_mul_mod_25]
      decide
  have hndvd25 : ¬ 5 ^ 2 ∣ 1 + 4 ^ m := by omega
  have hge1 : 1 ≤ (1 + 4 ^ m).factorization 5 :=
    (prime_five.pow_dvd_iff_le_factorization (by positivity)).mp hdvd5
  have hlt2 : ¬ 2 ≤ (1 + 4 ^ m).factorization 5 := fun h2 =>
    hndvd25 ((prime_five.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
  omega

theorem quintic_step_factorization_five {x : ℕ} (hx : x % 5 = 4) :
    (1 + x ^ 5).factorization 5 = (1 + x).factorization 5 + 1 := by
  let s := x / 5
  have hxs : x = 5 * s + 4 := by omega
  let w := 125 * s ^ 4 + 375 * s ^ 3 + 425 * s ^ 2 + 215 * s + 41
  have hpoly : 1 + x ^ 5 = (1 + x) * 5 * w := by
    dsimp only [w]
    rw [hxs]
    ring
  have hw_mod : w = 5 * (25 * s ^ 4 + 75 * s ^ 3 + 85 * s ^ 2 + 43 * s + 8) + 1 := by
    dsimp only [w]
    ring
  have h1x_ne0 : 1 + x ≠ 0 := by omega
  have hw_ne0 : w ≠ 0 := by omega
  have hndvd5 : ¬ 5 ∣ w := by omega
  rw [hpoly, Nat.factorization_mul (mul_ne_zero h1x_ne0 (by decide)) hw_ne0,
      Nat.factorization_mul h1x_ne0 (by decide), Finsupp.add_apply, Finsupp.add_apply,
      prime_five.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd5, add_zero]

theorem lte_five_pow_mul {k m : ℕ} (hm : Odd m) (h5 : ¬ 5 ∣ m) :
    (1 + 4 ^ (5 ^ k * m)).factorization 5 = k + 1 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, zero_add]
    exact factorization_five_four_pow_not_dvd hm h5
  | succ j ih =>
    have hpow : 4 ^ (5 ^ (j + 1) * m) = (4 ^ (5 ^ j * m)) ^ 5 := by
      rw [pow_succ, mul_right_comm, pow_mul]
    have hodd_jm : Odd (5 ^ j * m) := ((by decide : Odd 5).pow).mul hm
    rw [hpow, quintic_step_factorization_five (four_pow_odd_mod_five hodd_jm), ih]

theorem lte_five_one_add_two_pow {a : ℕ} (ha : a % 4 = 2) :
    (1 + 2 ^ a).factorization 5 = 1 + a.factorization 5 := by
  let u := a / 2
  have ha_eq : a = 2 * u := by omega
  have hu_odd : Odd u := ⟨a / 4, by omega⟩
  have hseed_eq : 1 + 2 ^ a = 1 + 4 ^ u := by
    rw [ha_eq, pow_mul]
    rfl
  have ha_fac5 : a.factorization 5 = u.factorization 5 := by
    rw [ha_eq, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hu_odd.pos.ne',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2),
        zero_add]
  let k := u.factorization 5
  have hk_dvd : 5 ^ k ∣ u := Nat.ordProj_dvd u 5
  let m := u / 5 ^ k
  have hu_eq : u = 5 ^ k * m := (Nat.mul_div_cancel' hk_dvd).symm
  have hm_odd : Odd m := (Nat.odd_mul.mp (hu_eq ▸ hu_odd)).2
  have hm_ndvd5 : ¬ 5 ∣ m := by
    intro h5m
    obtain ⟨r, hr⟩ := h5m
    have hdvd : 5 ^ (k + 1) ∣ u := ⟨r, by rw [hu_eq, hr, pow_succ]; ring⟩
    have hle : k + 1 ≤ u.factorization 5 :=
      (prime_five.pow_dvd_iff_le_factorization hu_odd.pos.ne').mp hdvd
    omega
  rw [hseed_eq, ha_fac5]
  conv_lhs => rw [hu_eq]
  rw [lte_five_pow_mul hm_odd hm_ndvd5, add_comm]

theorem factorization_prod_pos {s : Finset ℕ} (p : ℕ) (f : ℕ → ℕ) (h0 : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization p = ∑ x ∈ s, (f x).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := h0 a (Finset.mem_insert_self a t)
    have ht0 : ∀ x ∈ t, f x ≠ 0 := fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hp0 : (∏ x ∈ t, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht0
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Nat.factorization_mul ha0 hp0,
        Finsupp.add_apply, ih ht0]

theorem core_prefix_props {n c : ℕ}
    (U : Finset ℕ)
    (hU : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hc : (∏ q ∈ U, q ^ n.factorization q) = c) :
    Odd c ∧
    U = c.primeFactors ∧
    (∀ q ∈ U, n.factorization q = c.factorization q) ∧
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧
    c.Coprime (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U,
      q ^ n.factorization q) := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hR_info : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hm, h2, hne1⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hm
    have hpos : n.factorization q ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact ⟨hqp, h2, by omega⟩
  have hU_info : ∀ q ∈ U, q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q :=
    fun q hq => hR_info q (hU hq)
  have hc_odd : Odd c := by
    rw [← hc]
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.odd_prod_finset
      (fun q => q ^ n.factorization q) fun q hq =>
        ((hU_info q hq).1.odd_of_ne_two (hU_info q hq).2.1).pow
  have hpow_ne0 : ∀ q ∈ U, q ^ n.factorization q ≠ 0 :=
    fun q hq => pow_ne_zero _ (hU_info q hq).1.ne_zero
  have hfac_on_U : ∀ p ∈ U, c.factorization p = n.factorization p := by
    intro p hp
    rw [← hc, Nat.factorization_prod hpow_ne0, Finsupp.finsetSum_apply,
        ← Finset.add_sum_erase _ _ hp]
    have hself : (p ^ n.factorization p).factorization p = n.factorization p := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (hU_info p hp).1.factorization_self, mul_one]
    have herase : ∑ q ∈ U.erase p, (q ^ n.factorization q).factorization p = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨hne, hqU⟩ := Finset.mem_erase.mp hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq (hU_info p hp).1 (hU_info q hqU).1).mp
        ((hU_info p hp).1.dvd_of_dvd_pow hd)).symm
    rw [hself, herase, add_zero]
  have hfac_off_U : ∀ p, p ∉ U → c.factorization p = 0 := by
    intro p hpU
    by_cases hpp : p.Prime
    · rw [← hc, Nat.factorization_prod hpow_ne0, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hU_info q hq).1).mp
        (hpp.dvd_of_dvd_pow hd)
      exact hpU (hqp ▸ hq)
    · exact Nat.factorization_eq_zero_of_not_prime c hpp
  have hU_eq : U = c.primeFactors := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    by_cases hp : p ∈ U
    · simp only [hp, true_iff]
      have h2 := (hU_info p hp).2.2
      rw [hfac_on_U p hp]
      omega
    · simp only [hp, false_iff, not_not]
      exact hfac_off_U p hp
  have hpow2 : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q := by
    intro q hq
    rw [← hU_eq] at hq
    rw [hfac_on_U q hq]
    exact (hU_info q hq).2.2
  have hcop : c.Coprime (∏ q ∈ R \ U, q ^ n.factorization q) := by
    rw [← hc, Nat.coprime_prod_left_iff]
    intro q hq
    rw [Nat.coprime_prod_right_iff]
    intro r hr
    obtain ⟨hrR, hrU⟩ := Finset.mem_sdiff.mp hr
    have hqr : q ≠ r := fun he => hrU (he ▸ hq)
    exact (((hU_info q hq).1.coprime_iff_not_dvd.mpr fun hd =>
      hqr ((Nat.prime_dvd_prime_iff_eq (hU_info q hq).1 (hR_info r hrR).1).mp hd)).pow_left _).pow_right _
  exact ⟨hc_odd, hU_eq, fun q hq => (hfac_on_U q hq).symm, hpow2, hcop⟩

theorem cofactor_split_props {g c W : ℕ} (hc : 0 < c)
    (hcop : c.Coprime W) (hdvd : g ∣ c * W) :
    (g.gcd c).Coprime (g / g.gcd c) ∧ g / g.gcd c ∣ W := by
  let d := g.gcd c
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right g hc
  have hcop_div : (g / d).Coprime (c / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hg_eq : d * (g / d) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g c)
  have hc_eq : d * (c / d) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right g c)
  have hdvd_mul : d * (g / d) ∣ d * ((c / d) * W) := by
    rw [hg_eq, ← mul_assoc, hc_eq]
    exact hdvd
  have hdiv_dvd : g / d ∣ (c / d) * W := (mul_dvd_mul_iff_left hd_pos.ne').mp hdvd_mul
  have hm_W : g / d ∣ W := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
  have hd_cop : d.Coprime (g / d) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right g c)).coprime_dvd_right hm_W
  exact ⟨hd_cop, hm_W⟩

theorem prime_mem_of_dvd_prod_pow {s : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hs : ∀ r ∈ s, r.Prime) (f : ℕ → ℕ) (hdvd : q ∣ ∏ r ∈ s, r ^ f r) :
    q ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqt
    · have ha_prime : a.Prime := hs a (Finset.mem_insert_self a t)
      have hq_eq : q = a := (Nat.prime_dvd_prime_iff_eq hq ha_prime).mp (hq.dvd_of_dvd_pow hqa)
      exact Finset.mem_insert.mpr (Or.inl hq_eq)
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) hqt)

theorem even_three_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_even : Even (n.factorization 2))
    (hbal : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q)) = 2 * n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 := by
  classical
  intro P R
  have hseed_ne0 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hP_ne0 : (∏ p ∈ P, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hR_ne0 : (∏ q ∈ R, (1 + q ^ n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hseed_ndvd3 : ¬ 3 ∣ 1 + 2 ^ n.factorization 2 := by
    have hm := even_seed_mod_three ha_even
    omega
  have hlhs : ((1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
      (∏ q ∈ R, (1 + q ^ n.factorization q))).factorization 3 =
      (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hseed_ne0 hP_ne0) hR_ne0,
        Nat.factorization_mul hseed_ne0 hP_ne0,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hseed_ndvd3, zero_add,
        factorization_prod_pos 3 (fun p => 1 + p) (fun _ _ => by omega),
        factorization_prod_pos 3 (fun q => 1 + q ^ n.factorization q) (fun _ _ => by omega)]
  have hrhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add]
  rw [hbal] at hlhs
  exact hrhs.symm.trans hlhs

theorem mod4_two_five_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_mod4 : n.factorization 2 % 4 = 2)
    (hbal : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q)) = 2 * n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization 5 = 1 + (n.factorization 2).factorization 5 +
      (∑ p ∈ P, (1 + p).factorization 5) +
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 5 := by
  classical
  intro P R
  have hseed_ne0 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hP_ne0 : (∏ p ∈ P, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hR_ne0 : (∏ q ∈ R, (1 + q ^ n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hlhs : ((1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
      (∏ q ∈ R, (1 + q ^ n.factorization q))).factorization 5 =
      1 + (n.factorization 2).factorization 5 +
        (∑ p ∈ P, (1 + p).factorization 5) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 5 := by
    rw [Nat.factorization_mul (mul_ne_zero hseed_ne0 hP_ne0) hR_ne0,
        Nat.factorization_mul hseed_ne0 hP_ne0,
        Finsupp.add_apply, Finsupp.add_apply,
        lte_five_one_add_two_pow ha_mod4,
        factorization_prod_pos 5 (fun p => 1 + p) (fun _ _ => by omega),
        factorization_prod_pos 5 (fun q => 1 + q ^ n.factorization q) (fun _ _ => by omega)]
  have hrhs : (2 * n).factorization 5 = n.factorization 5 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add]
  rw [hbal] at hlhs
  exact hrhs.symm.trans hlhs

/-- Subgoal 1: Doubly-even binary exponent (`a % 4 = 0`, `8 ≤ a`, `2 ≤ padicValNat 2 a`),
forcing `(B.prod id).Coprime 30`, `g.Coprime 30`, `p % 8 = 1` and `17 ≤ p` across `B`,
and exact 3-adic conservation. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 4 = 0 → 8 ≤ a → 2 ≤ padicValNat 2 a →
      (B.prod id).Coprime 30 → g.Coprime 30 → (B.prod id * g) % 3 = 2 →
      (∀ p ∈ B, 2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ p % 8 = 1 ∧ 17 ≤ p ∧
        padicValNat 2 (1 + p) = 1) →
      n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ a + 1 →
      a + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 2: Singly-even binary exponent (`a % 4 = 2`) with simple 5 (`5 ∈ P`),
forcing `¬ 5 ∣ a`, `5 ∈ B`, `g.Coprime 30`, `p % 5 ≠ 4` across `P`, `¬ 5 ∣ 1 + q ^ v_q`
across `R`, and `4 * d ∣ p - 1` with `13 ≤ p` on `B.erase 5`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 4 = 2 → 6 ≤ a → ¬ 5 ∣ a →
      5 ∈ B → B.prod id = 5 * (B.erase 5).prod id →
      (B.prod id).Coprime 6 → g.Coprime 30 →
      (∀ p ∈ P, p % 5 ≠ 4) →
      (∀ q ∈ R, ¬ 5 ∣ 1 + q ^ n.factorization q) →
      (∀ p ∈ B.erase 5, p % 4 = 1 ∧ 13 ≤ p ∧ padicValNat 2 (1 + p) = 1 ∧
        ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1) →
      n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ a + 1 →
      a + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 3: Singly-even binary exponent (`a % 4 = 2`) with repeated 5 retained in
`U = c.primeFactors` (`25 ∣ c`), pinning `n.factorization 5 = c.factorization 5`,
`(g.gcd c).factorization 5 = 1 + a.factorization 5`, and bounding the `4 (mod 5)` simple
prime supply by `c.factorization 5 - 1`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → 25 ∣ c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 4 = 2 → 6 ≤ a →
      5 ∉ P → (B.prod id).Coprime 30 → g.Coprime 6 →
      (∀ p ∈ B, p % 4 = 1 ∧ 13 ≤ p ∧ padicValNat 2 (1 + p) = 1 ∧
        ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1) →
      5 ∈ U → n.factorization 5 = c.factorization 5 →
      (g.gcd c).factorization 5 = 1 + a.factorization 5 →
      1 + a.factorization 5 + (P.filter (fun p => p % 5 = 4)).card ≤ c.factorization 5 →
      n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ a + 1 →
      a + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 4: Singly-even binary exponent (`a % 4 = 2`) with repeated 5 omitted into
`R \ c.primeFactors` (`¬ 5 ∣ c`), forcing `(g / g.gcd c).factorization 5 = 1 + a.factorization 5`,
`K < 5 ^ n.factorization 5`, and exact 3-adic and 5-adic conservation. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 5 ∣ c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 4 = 2 → 6 ≤ a →
      5 ∉ P → (B.prod id).Coprime 30 → g.Coprime 6 →
      (∀ p ∈ B, p % 4 = 1 ∧ 13 ≤ p ∧ padicValNat 2 (1 + p) = 1 ∧
        ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1) →
      5 ∈ R \ U → (g / g.gcd c).factorization 5 = 1 + a.factorization 5 →
      n.factorization 5 = 1 + a.factorization 5 +
        (∑ p ∈ P, (1 + p).factorization 5) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 5 →
      n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      K < (P ∪ U).card → (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P ∪ U).card + (R \ U).card ≤ a + 1 →
      a + 1 = B.card + (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro hH1 hH2 hH3 hH4 c
  by_cases hpow : Odd c ∧ ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q
  · obtain ⟨hc_odd, hc_pow2⟩ := hpow
    obtain ⟨K₁, hK₁⟩ := hH1 c hc_odd hc_pow2
    obtain ⟨K₂, hK₂⟩ := hH2 c hc_odd hc_pow2
    let K₃ : ℕ := if h25 : 25 ∣ c then (hH3 c hc_odd h25 hc_pow2).choose else 0
    let K₄ : ℕ := if h5c : ¬ 5 ∣ c then (hH4 c hc_odd h5c hc_pow2).choose else 0
    let K := max (max K₁ K₂) (max K₃ K₄)
    refine ⟨K, ?_⟩
    intro n hn
    dsimp only
    intro hs ha_even ha6 hB_dyad U hU hc hord hne hKcard hKq hcard_le hval_even hBg hP_cop_g hg_dvd
    let a := n.factorization 2
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
    let g := (1 + 2 ^ a) / B.prod id
    obtain ⟨_, _, _, _, _, _, _, hbal⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.decomposition_and_balance hn hs U hU hc
    obtain ⟨_, hU_eq, hU_fac, _, hcop_cW⟩ := core_prefix_props U hU hc
    have hBg' : B.prod id * g = 1 + 2 ^ a := hBg
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with hg0 | hpos
      · rw [hg0, mul_zero] at hBg'
        exact absurd hBg'.symm (by positivity)
      · exact hpos
    obtain ⟨hg_cop_split, hg_rem_dvd⟩ :=
      cofactor_split_props hc_odd.pos hcop_cW hg_dvd
    have hdisjPR : Disjoint P R := Finset.disjoint_left.mpr fun p hp hr =>
      (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hp).2.2
    have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := fun p hp => by
      obtain ⟨hm, h2, h1⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hm, h2, h1⟩
    have hR_prime : ∀ q ∈ R, q.Prime ∧ q ≠ 2 := fun q hq => by
      obtain ⟨hm, h2, _⟩ := Finset.mem_filter.mp hq
      exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
    have hB_sub : B ⊆ P := Finset.filter_subset _ _
    have h3_cons : n.factorization 3 = (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 :=
      even_three_adic_conservation hn ha_even hbal
    have hodd_seed : Odd (1 + 2 ^ a) := by
      refine ⟨2 ^ (a - 1), ?_⟩
      have ha_pos : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha_pos, pow_succ]
      ring
    have hodd_Bg : Odd (B.prod id * g) := hBg'.symm ▸ hodd_seed
    have hodd_B : Odd (B.prod id) := (Nat.odd_mul.mp hodd_Bg).1
    have hodd_g : Odd g := (Nat.odd_mul.mp hodd_Bg).2
    have hseed_mod3 : (1 + 2 ^ a) % 3 = 2 := even_seed_mod_three ha_even
    have hBg_mod3 : (B.prod id * g) % 3 = 2 := by rw [hBg', hseed_mod3]
    have hB_ndvd3 : ¬ 3 ∣ B.prod id := by
      intro hd
      have h3s : 3 ∣ 1 + 2 ^ a := by
        rw [← hBg']
        exact dvd_mul_of_dvd_left hd _
      omega
    have hg_ndvd3 : ¬ 3 ∣ g := by
      intro hd
      have h3s : 3 ∣ 1 + 2 ^ a := by
        rw [← hBg']
        exact dvd_mul_of_dvd_right hd _
      omega
    have hB_cop6 : (B.prod id).Coprime 6 := by
      change (B.prod id).Coprime (2 * 3)
      exact (Nat.coprime_two_right.mpr hodd_B).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr hB_ndvd3).symm
    have hg_cop6 : g.Coprime 6 := by
      change g.Coprime (2 * 3)
      exact (Nat.coprime_two_right.mpr hodd_g).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr hg_ndvd3).symm
    have hK₁_le : K₁ ≤ K := (le_max_left K₁ K₂).trans (le_max_left _ _)
    have hK₂_le : K₂ ≤ K := (le_max_right K₁ K₂).trans (le_max_left _ _)
    have hK₃_le : K₃ ≤ K := (le_max_left K₃ K₄).trans (le_max_right _ _)
    have hK₄_le : K₄ ≤ K := (le_max_right K₃ K₄).trans (le_max_right _ _)
    subst hU_eq
    have ha_mod4_cases : a % 4 = 0 ∨ a % 4 = 2 := by
      obtain ⟨m, hm⟩ := ha_even
      change n.factorization 2 % 4 = 0 ∨ n.factorization 2 % 4 = 2
      omega
    rcases ha_mod4_cases with ha_mod0 | ha_mod2
    · have ha8 : 8 ≤ a := by omega
      have hv2_ge2 : 2 ≤ padicValNat 2 a := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hd4 : 2 ^ 2 ∣ a := ⟨a / 4, by omega⟩
        exact (padicValNat_dvd_iff_le (by omega : a ≠ 0)).mp hd4
      have hseed_mod5 : (1 + 2 ^ a) % 5 = 2 := mod4_zero_seed_mod_five ha_mod0
      have hB_ndvd5 : ¬ 5 ∣ B.prod id := by
        intro hd
        have h5s : 5 ∣ 1 + 2 ^ a := by
          rw [← hBg']
          exact dvd_mul_of_dvd_left hd _
        omega
      have hg_ndvd5 : ¬ 5 ∣ g := by
        intro hd
        have h5s : 5 ∣ 1 + 2 ^ a := by
          rw [← hBg']
          exact dvd_mul_of_dvd_right hd _
        omega
      have hB_cop30 : (B.prod id).Coprime 30 := by
        change (B.prod id).Coprime (6 * 5)
        exact hB_cop6.mul_right (prime_five.coprime_iff_not_dvd.mpr hB_ndvd5).symm
      have hg_cop30 : g.Coprime 30 := by
        change g.Coprime (6 * 5)
        exact hg_cop6.mul_right (prime_five.coprime_iff_not_dvd.mpr hg_ndvd5).symm
      have hB_mod0_props : ∀ p ∈ B, 2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ p % 8 = 1 ∧
          17 ≤ p ∧ padicValNat 2 (1 + p) = 1 := by
        intro p hpB
        obtain ⟨hd_dyad, hv2_1⟩ := hB_dyad p hpB
        have h8_pow : 2 ^ 3 ∣ 2 ^ (padicValNat 2 a + 1) := Nat.pow_dvd_pow 2 (by omega)
        have h8_sub : 8 ∣ p - 1 := h8_pow.trans hd_dyad
        obtain ⟨hp_mod8, hp17⟩ := prime_ge_17_of_eight_dvd_sub_one (hP_prime p (hB_sub hpB)).1 h8_sub
        exact ⟨hd_dyad, hp_mod8, hp17, hv2_1⟩
      exact hK₁ n hn hs ha_mod0 ha8 hv2_ge2 hB_cop30 hg_cop30 hBg_mod3 hB_mod0_props
        h3_cons hU hU_fac hord hne (hK₁_le.trans_lt hKcard)
        (fun r hr => hK₁_le.trans_lt (hKq r hr))
        hcard_le hval_even hBg hP_cop_g hg_cop_split hg_rem_dvd
    · have h5_cons : n.factorization 5 = 1 + a.factorization 5 +
          (∑ p ∈ P, (1 + p).factorization 5) +
          ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 5 :=
        mod4_two_five_adic_conservation hn ha_mod2 hbal
      have h5_seed : 5 ∣ 1 + 2 ^ a := by
        have hlte5 := lte_five_one_add_two_pow ha_mod2
        exact (prime_five.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
      have h5_pos : 1 ≤ n.factorization 5 := by omega
      have h5_pf : 5 ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        omega
      have h5_PR : 5 ∈ P ∪ R := by
        by_cases he1 : n.factorization 5 = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h5_pf, by decide, he1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h5_pf, by decide, he1⟩)
      rcases Finset.mem_union.mp h5_PR with h5P | h5R
      · have hf5_eq1 : n.factorization 5 = 1 := (hP_prime 5 h5P).2.2
        have ha_fac5_0 : a.factorization 5 = 0 := by omega
        have ha_ndvd5 : ¬ 5 ∣ a := fun hd => by
          have h1 : 1 ≤ a.factorization 5 :=
            (prime_five.dvd_iff_one_le_factorization (by omega : a ≠ 0)).mp hd
          omega
        have h5B : 5 ∈ B := Finset.mem_filter.mpr ⟨h5P, h5_seed⟩
        have hB_prod5 : B.prod id = 5 * (B.erase 5).prod id :=
          (Finset.mul_prod_erase B id h5B).symm
        have hg_ndvd5 : ¬ 5 ∣ g := by
          have hcop5 : Nat.Coprime 5 g := (Nat.coprime_prod_left_iff.mp hP_cop_g) 5 h5P
          exact prime_five.coprime_iff_not_dvd.mp hcop5
        have hg_cop30 : g.Coprime 30 := by
          change g.Coprime (6 * 5)
          exact hg_cop6.mul_right (prime_five.coprime_iff_not_dvd.mpr hg_ndvd5).symm
        have hP_sum5_0 : ∑ p ∈ P, (1 + p).factorization 5 = 0 := by omega
        have hR_sum5_0 : ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 5 = 0 := by omega
        have hP_mod5 : ∀ p ∈ P, p % 5 ≠ 4 := by
          intro p hp hm4
          have hfac0 : (1 + p).factorization 5 = 0 :=
            (Finset.sum_eq_zero_iff.mp hP_sum5_0) p hp
          have h1le : 1 ≤ (1 + p).factorization 5 :=
            (prime_five.dvd_iff_one_le_factorization (by omega)).mp ⟨(1 + p) / 5, by omega⟩
          omega
        have hR_ndvd5 : ∀ q ∈ R, ¬ 5 ∣ 1 + q ^ n.factorization q := by
          intro q hq hd5
          have hfac0 : (1 + q ^ n.factorization q).factorization 5 = 0 :=
            (Finset.sum_eq_zero_iff.mp hR_sum5_0) q hq
          have h1le : 1 ≤ (1 + q ^ n.factorization q).factorization 5 :=
            (prime_five.dvd_iff_one_le_factorization (by positivity)).mp hd5
          omega
        have hBerase5_props : ∀ p ∈ B.erase 5, p % 4 = 1 ∧ 13 ≤ p ∧
            padicValNat 2 (1 + p) = 1 ∧
            ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1 := by
          intro p hp
          obtain ⟨hp5, hpB⟩ := Finset.mem_erase.mp hp
          obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
          obtain ⟨hp_mod4, hp13, hex⟩ :=
            neg_four_order_seed_prime ha_mod2 ha6 (hP_prime p hpP).1 (hP_prime p hpP).2.1 hp5 hdvd
          exact ⟨hp_mod4, hp13, (hB_dyad p hpB).2, hex⟩
        exact hK₂ n hn hs ha_mod2 ha6 ha_ndvd5 h5B hB_prod5 hB_cop6 hg_cop30
          hP_mod5 hR_ndvd5 hBerase5_props h3_cons hU hU_fac hord hne
          (hK₂_le.trans_lt hKcard)
          (fun r hr => hK₂_le.trans_lt (hKq r hr))
          hcard_le hval_even hBg hP_cop_g hg_cop_split hg_rem_dvd
      · have h5_notP : 5 ∉ P := Finset.disjoint_right.mp hdisjPR h5R
        have h5_notB : 5 ∉ B := fun h5B => h5_notP (hB_sub h5B)
        have hB_cop5 : (B.prod id).Coprime 5 := by
          rw [Nat.coprime_prod_left_iff]
          intro p hpB
          have hpp := (hP_prime p (hB_sub hpB)).1
          have hp5 : p ≠ 5 := fun he => h5_notB (he ▸ hpB)
          exact hpp.coprime_iff_not_dvd.mpr fun hd =>
            hp5 ((Nat.prime_dvd_prime_iff_eq hpp prime_five).mp hd)
        have hB_cop30 : (B.prod id).Coprime 30 := by
          change (B.prod id).Coprime (6 * 5)
          exact hB_cop6.mul_right hB_cop5
        have hB_ndvd5 : ¬ 5 ∣ B.prod id :=
          prime_five.coprime_iff_not_dvd.mp hB_cop5.symm
        have hg_fac5 : g.factorization 5 = 1 + a.factorization 5 := by
          have hlte := lte_five_one_add_two_pow ha_mod2
          rw [← hBg', Nat.factorization_mul hodd_B.pos.ne' hg_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hB_ndvd5, zero_add] at hlte
          exact hlte
        have hB_props : ∀ p ∈ B, p % 4 = 1 ∧ 13 ≤ p ∧ padicValNat 2 (1 + p) = 1 ∧
            ∃ d, d ∣ a / 2 ∧ (a / 2).minFac ≤ d ∧ 4 * d ∣ p - 1 := by
          intro p hpB
          obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
          have hp5 : p ≠ 5 := fun he => h5_notB (he ▸ hpB)
          obtain ⟨hp_mod4, hp13, hex⟩ :=
            neg_four_order_seed_prime ha_mod2 ha6 (hP_prime p hpP).1 (hP_prime p hpP).2.1 hp5 hdvd
          exact ⟨hp_mod4, hp13, (hB_dyad p hpB).2, hex⟩
        have hg_split_eq : (g.gcd c) * (g / g.gcd c) = g :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left g c)
        have hgd_ne0 : g.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_right g hc_odd.pos).ne'
        have hgrem_ne0 : g / g.gcd c ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hg_split_eq
          exact hg_pos.ne' hg_split_eq.symm
        by_cases h5U : 5 ∈ c.primeFactors
        · have hc_fac5_ge2 : 2 ≤ c.factorization 5 := hc_pow2 5 h5U
          have h25c : 25 ∣ c := by
            have hd : 5 ^ 2 ∣ c :=
              (prime_five.pow_dvd_iff_le_factorization hc_odd.pos.ne').mpr hc_fac5_ge2
            simpa using hd
          have hn_fac5_eq : n.factorization 5 = c.factorization 5 := hU_fac 5 h5U
          have h5_ndvd_W : ¬ 5 ∣ ∏ q ∈ R \ c.primeFactors, q ^ n.factorization q := by
            intro hd
            have h5_mem := prime_mem_of_dvd_prod_pow prime_five
              (fun r hr => (hR_prime r (Finset.mem_sdiff.mp hr).1).1)
              (fun r => n.factorization r) hd
            exact (Finset.mem_sdiff.mp h5_mem).2 h5U
          have h5_ndvd_grem : ¬ 5 ∣ g / g.gcd c := fun hd => h5_ndvd_W (hd.trans hg_rem_dvd)
          have hgd_fac5 : (g.gcd c).factorization 5 = 1 + a.factorization 5 := by
            have heq := hg_fac5
            rw [← hg_split_eq, Nat.factorization_mul hgd_ne0 hgrem_ne0, Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd h5_ndvd_grem, add_zero] at heq
            exact heq
          have hP4_le : (P.filter (fun p => p % 5 = 4)).card ≤ ∑ p ∈ P, (1 + p).factorization 5 := by
            calc
              (P.filter (fun p => p % 5 = 4)).card = ∑ _p ∈ P.filter (fun p => p % 5 = 4), 1 := by simp
              _ ≤ ∑ p ∈ P.filter (fun p => p % 5 = 4), (1 + p).factorization 5 := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hmod : p % 5 = 4 := (Finset.mem_filter.mp hp).2
                  exact (prime_five.dvd_iff_one_le_factorization (by omega)).mp
                    ⟨(1 + p) / 5, by omega⟩
              _ ≤ ∑ p ∈ P, (1 + p).factorization 5 :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hsupply5_le : 1 + a.factorization 5 + (P.filter (fun p => p % 5 = 4)).card ≤
              c.factorization 5 := by
            rw [← hn_fac5_eq, h5_cons]
            omega
          have hK₃_ch_le : (hH3 c hc_odd h25c hc_pow2).choose ≤ K := by
            have heq_K₃ : K₃ = (hH3 c hc_odd h25c hc_pow2).choose := dif_pos h25c
            exact heq_K₃ ▸ hK₃_le
          exact (hH3 c hc_odd h25c hc_pow2).choose_spec n hn hs ha_mod2 ha6 h5_notP hB_cop30
            hg_cop6 hB_props h5U hn_fac5_eq hgd_fac5 hsupply5_le h3_cons hU hU_fac hord hne
            (hK₃_ch_le.trans_lt hKcard)
            (fun r hr => hK₃_ch_le.trans_lt (hKq r hr))
            hcard_le hval_even hBg hP_cop_g hg_cop_split hg_rem_dvd
        · have h5_not_dvd_c : ¬ 5 ∣ c := fun hd =>
            h5U (Nat.mem_primeFactors.mpr ⟨prime_five, hd, hc_odd.pos.ne'⟩)
          have h5_mem_tail : 5 ∈ R \ c.primeFactors := Finset.mem_sdiff.mpr ⟨h5R, h5U⟩
          have h5_ndvd_gd : ¬ 5 ∣ g.gcd c := fun hd =>
            h5_not_dvd_c (hd.trans (Nat.gcd_dvd_right g c))
          have hgrem_fac5 : (g / g.gcd c).factorization 5 = 1 + a.factorization 5 := by
            have heq := hg_fac5
            rw [← hg_split_eq, Nat.factorization_mul hgd_ne0 hgrem_ne0, Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd h5_ndvd_gd, zero_add] at heq
            exact heq
          have hK₄_ch_le : (hH4 c hc_odd h5_not_dvd_c hc_pow2).choose ≤ K := by
            have heq_K₄ : K₄ = (hH4 c hc_odd h5_not_dvd_c hc_pow2).choose := dif_pos h5_not_dvd_c
            exact heq_K₄ ▸ hK₄_le
          exact (hH4 c hc_odd h5_not_dvd_c hc_pow2).choose_spec n hn hs ha_mod2 ha6 h5_notP
            hB_cop30 hg_cop6 hB_props h5_mem_tail hgrem_fac5 h5_cons h3_cons hU hU_fac hord
            (hK₄_ch_le.trans_lt hKcard)
            (fun r hr => hK₄_ch_le.trans_lt (hKq r hr))
            hcard_le hval_even hBg hP_cop_g hg_cop_split hg_rem_dvd
  · refine ⟨0, ?_⟩
    intro n _
    dsimp only
    intro _ _ _ _ U hU hc
    obtain ⟨hc_odd, _, _, hc_pow2, _⟩ := core_prefix_props U hU hc
    exact absurd ⟨hc_odd, hc_pow2⟩ hpow

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1_H2_R1
