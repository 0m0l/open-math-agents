import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1

/-!
# Odd-Exponent Binary-Seed Structure, LTE 3-Adic Conservation, and 4-Way Core/3-Support Split

Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2.R1.H1.R1
of step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H2.R1.H1
Credit: @ApolloLaboratory

In the odd binary-exponent regime (Odd a, 5 <= a, a = n.factorization 2) for a unitary perfect
number n with 4 <= P.card, we prove unconditionally:

1. **Odd powerful core pinning and coprime cofactor split**: any prefix U <= R with
   prod_{q in U} q^(n.factorization q) = c forces Odd c, U = c.primeFactors,
   n.factorization q = c.factorization q >= 2 on U (closing all non-odd-powerful c outright),
   and coprime factorization g = (g.gcd c) * (g / g.gcd c) with g / g.gcd c dividing
   prod_{q in R \ U} q^(n.factorization q).
2. **Quadratic reciprocity (-2 / p = +1) and exact 2-adic valuation on B**: every prime p
   dividing 1 + 2^a satisfies p % 8 in {1, 3}, forcing padicValNat 2 (1 + p) in {1, 2} across B
   and isolating the exact 2-adic excess (B.filter (fun p => p % 8 = 3)).card.
3. **Multiplicative order of -2 mod p**: every prime p != 3 dividing 1 + 2^a has odd order
   d = orderOf (-2 : ZMod p) dividing a with a.minFac <= d, 2 * d | p - 1, and 11 <= p
   (upgraded when 3 in P to p % 24 in {1, 19}, 6 * d | p - 1, and 31 <= p).
4. **Full Lifting-the-Exponent at 3 and 3-adic conservation**:
   (1 + 2^a).factorization 3 = 1 + a.factorization 3 and exact 3-adic additive balance across
   n, splitting into 4 disjoint arithmetic subgoals:
   - H1: 3 in P and a % 6 = 5 (forcing g % 3 = 2 and an even-exponent prime q in R dividing g);
   - H2: 3 in P and a % 6 = 1 (forcing 7 <= a and g % 3 = 1);
   - H3: 3 in R retained in U (only when 9 | c, pinning n.factorization 3 = c.factorization 3);
   - H4: 3 in R \ U omitted into the tail (only when not 3 | c, with K < 3^(n.factorization 3)).
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1_H1_R1

theorem mod_eight_of_dvd_one_add_two_pow_odd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hdvd : p ∣ 1 + 2 ^ a) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hz : ((1 + 2 ^ (2 * k + 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + 2 ^ (2 * k + 1)) p).mpr hdvd
  have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    push_cast at hz ⊢
    have hpow : (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) =
        2 * (2 : ZMod p) ^ (2 * k + 1) := by
      rw [← pow_add, show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
    rw [hpow]
    linear_combination -2 * hz
  have hnz : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast at h0 ⊢
      linear_combination -h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
  have hleg : legendreSym p (-2 : ℤ) = 1 := (legendreSym.eq_one_iff p hnz).mpr hsq
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hmod2 : p % 2 ≠ 0 := by
    have := Nat.odd_iff.mp ho
    omega
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_two ho,
    ZMod.χ₈'_nat_eq_if_mod_eight] at hleg
  have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases hcases with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [h, hmod2] at hleg
  · simp [h, hmod2] at hleg

theorem padicValNat_two_eq_two_of_mod8_three {m : ℕ} (hmod : m % 8 = 3) :
    padicValNat 2 (1 + m) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd4 : 2 ^ 2 ∣ 1 + m := ⟨(1 + m) / 4, by omega⟩
  have hndvd8 : ¬ 2 ^ 3 ∣ 1 + m := by omega
  have hge2 : 2 ≤ padicValNat 2 (1 + m) :=
    (padicValNat_dvd_iff_le (by omega : 1 + m ≠ 0)).mp hdvd4
  have hlt3 : ¬ 3 ≤ padicValNat 2 (1 + m) := fun h3 =>
    hndvd8 ((padicValNat_dvd_iff_le (by omega : 1 + m ≠ 0)).mpr h3)
  omega

theorem padicValNat_two_even_pow_odd {q e : ℕ} (hq : Odd q) (he : Even e) :
    padicValNat 2 (1 + q ^ e) = 1 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨t, ht⟩ := hq.pow (n := k)
  have hmod4 : q ^ (k + k) % 4 = 1 := by
    have hsq : q ^ (k + k) = 4 * (t * t + t) + 1 := by
      rw [pow_add, ht]
      ring
    omega
  exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.padicValNat_two_eq_one_of_mod4 hmod4

theorem five_le_minFac_of_odd_not_dvd_three {a : ℕ} (ha : Odd a) (ha5 : 5 ≤ a) (ha3 : ¬ 3 ∣ a) :
    5 ≤ a.minFac := by
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : a.minFac ∣ a := Nat.minFac_dvd a
  have hne2 : a.minFac ≠ 2 := by
    intro h2
    obtain ⟨k, hk⟩ := ha
    have : 2 ∣ a := h2 ▸ hdvd
    omega
  have hne3 : a.minFac ≠ 3 := fun h3 => ha3 (h3 ▸ hdvd)
  by_contra hlt
  have h4 : a.minFac = 4 := by
    have := hp.two_le
    omega
  rw [h4] at hp
  exact absurd hp (by decide)

theorem neg_two_order_seed_prime {a p : ℕ} (ha : Odd a) (ha5 : 5 ≤ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hdvd : p ∣ 1 + 2 ^ a) :
    (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 2 * d ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 := mod_eight_of_dvd_one_add_two_pow_odd hp hp2 ha hdvd
  have hp11 : 11 ≤ p := by
    by_contra hlt
    have hp9 : p = 9 := by
      have := hp.two_le
      omega
    rw [hp9] at hp
    exact absurd hp (by decide)
  have hz : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  have h2pow : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_right hz
  have hneg2_pow : (-2 : ZMod p) ^ a = 1 := by
    obtain ⟨k, hk⟩ := ha
    have hneg : (-2 : ZMod p) ^ a = -((2 : ZMod p) ^ a) := by
      rw [hk]
      calc
        (-2 : ZMod p) ^ (2 * k + 1) = ((-2 : ZMod p) ^ 2) ^ k * (-2) := by
          rw [pow_add, pow_mul, pow_one]
        _ = ((2 : ZMod p) ^ 2) ^ k * (-2) := by norm_num
        _ = -((2 : ZMod p) ^ (2 * k + 1)) := by
          rw [← pow_mul, pow_add, pow_one]
          ring
    rw [hneg, h2pow, neg_neg]
  let d := orderOf (-2 : ZMod p)
  have hd_a : d ∣ a := orderOf_dvd_of_pow_eq_one hneg2_pow
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_a (by omega)
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have h1 : (-2 : ZMod p) = 1 := orderOf_eq_one_iff.mp hd1
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h1
    have h3d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3d)
  have hd_min : a.minFac ≤ d := by
    have hdp : d.minFac.Prime := Nat.minFac_prime hd_ne1
    have hd_mf_a : d.minFac ∣ a := (Nat.minFac_dvd d).trans hd_a
    exact (Nat.minFac_le_of_dvd hdp.two_le hd_mf_a).trans (Nat.minFac_le hd_pos)
  have hnz : (-2 : ZMod p) ≠ 0 := by
    intro h0
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))
  have hd_sub : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hd_odd : Odd d := ha.of_dvd_nat hd_a
  have h2_sub : 2 ∣ p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t, by omega⟩
  have h2d : 2 * d ∣ p - 1 :=
    (Nat.coprime_two_left.mpr hd_odd).mul_dvd_of_dvd_of_dvd h2_sub hd_sub
  exact ⟨hmod8, hp11, d, hd_a, hd_min, h2d⟩

theorem neg_two_order_seed_prime_mod3_one {a p : ℕ} (ha : Odd a) (ha5 : 5 ≤ a) (ha3 : ¬ 3 ∣ a)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp_mod3 : p % 3 = 1) (hdvd : p ∣ 1 + 2 ^ a) :
    (p % 24 = 1 ∨ p % 24 = 19) ∧ 31 ≤ p ∧ ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 6 * d ∣ p - 1 := by
  obtain ⟨hmod8, _, d, hd_a, hd_min, h2d⟩ := neg_two_order_seed_prime ha ha5 hp hp2 hp3 hdvd
  have hmod24 : p % 24 = 1 ∨ p % 24 = 19 := by omega
  have hd_odd : Odd d := ha.of_dvd_nat hd_a
  have hd_ndvd3 : ¬ 3 ∣ d := fun h3d => ha3 (h3d.trans hd_a)
  have hcop6 : Nat.Coprime 6 d := by
    change (2 * 3).Coprime d
    exact (Nat.coprime_two_left.mpr hd_odd).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr hd_ndvd3)
  have h6_sub : 6 ∣ p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨(p - 1) / 6, by omega⟩
  have hd_sub : d ∣ p - 1 := (dvd_mul_left d 2).trans h2d
  have h6d : 6 * d ∣ p - 1 := hcop6.mul_dvd_of_dvd_of_dvd h6_sub hd_sub
  have ha_mf5 : 5 ≤ a.minFac := five_le_minFac_of_odd_not_dvd_three ha ha5 ha3
  have hp_sub_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hle_sub : 6 * d ≤ p - 1 := Nat.le_of_dvd hp_sub_pos h6d
  have hp31 : 31 ≤ p := by omega
  exact ⟨hmod24, hp31, d, hd_a, hd_min, h6d⟩

theorem two_pow_odd_mod_three {m : ℕ} (hm : Odd m) : 2 ^ m % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => decide
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

theorem two_pow_six_mul_mod_nine (q : ℕ) : 2 ^ (6 * q) % 9 = 1 := by
  induction q with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

theorem seed_div_three_mod_three_of_mod6_one {a : ℕ} (ha : a % 6 = 1) :
    ((1 + 2 ^ a) / 3) % 3 = 1 := by
  have heq : a = 6 * (a / 6) + 1 := by omega
  have h9 : (1 + 2 ^ a) % 9 = 3 := by
    rw [heq, pow_add, pow_one, Nat.add_mod, Nat.mul_mod, two_pow_six_mul_mod_nine]
  omega

theorem seed_div_three_mod_three_of_mod6_five {a : ℕ} (ha : a % 6 = 5) :
    ((1 + 2 ^ a) / 3) % 3 = 2 := by
  have heq : a = 6 * (a / 6) + 5 := by omega
  have h9 : (1 + 2 ^ a) % 9 = 6 := by
    rw [heq, pow_add, Nat.add_mod, Nat.mul_mod, two_pow_six_mul_mod_nine]
    decide
  omega

theorem factorization_three_seed_not_dvd {m : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    (1 + 2 ^ m).factorization 3 = 1 := by
  have hmod2 : 2 ^ m % 3 = 2 := two_pow_odd_mod_three hm
  have hdvd3 : 3 ^ 1 ∣ 1 + 2 ^ m := ⟨(1 + 2 ^ m) / 3, by omega⟩
  have hmod6 : m % 6 = 1 ∨ m % 6 = 5 := by
    obtain ⟨k, rfl⟩ := hm
    omega
  have hndvd9 : ¬ 3 ^ 2 ∣ 1 + 2 ^ m := by
    rcases hmod6 with h1 | h5
    · have := seed_div_three_mod_three_of_mod6_one h1
      omega
    · have := seed_div_three_mod_three_of_mod6_five h5
      omega
  have hge1 : 1 ≤ (1 + 2 ^ m).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp hdvd3
  have hlt2 : ¬ 2 ≤ (1 + 2 ^ m).factorization 3 := fun h2 =>
    hndvd9 ((Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr h2)
  omega

theorem cube_step_factorization_three {x : ℕ} (hx : x % 3 = 2) :
    (1 + x ^ 3).factorization 3 = (1 + x).factorization 3 + 1 := by
  let s := x / 3
  have hxs : x = 3 * s + 2 := by omega
  have hpoly : 1 + x ^ 3 = (1 + x) * 3 * (3 * s ^ 2 + 3 * s + 1) := by
    rw [hxs]
    ring
  have h1x_ne0 : 1 + x ≠ 0 := by omega
  have hcof_ne0 : 3 * s ^ 2 + 3 * s + 1 ≠ 0 := by positivity
  have hndvd3 : ¬ 3 ∣ 3 * s ^ 2 + 3 * s + 1 := by omega
  rw [hpoly, Nat.factorization_mul (mul_ne_zero h1x_ne0 (by decide)) hcof_ne0,
      Nat.factorization_mul h1x_ne0 (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd3, add_zero]

theorem lte_three_pow_mul {k m : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m) :
    (1 + 2 ^ (3 ^ k * m)).factorization 3 = k + 1 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, zero_add]
    exact factorization_three_seed_not_dvd hm h3
  | succ j ih =>
    have hpow : 2 ^ (3 ^ (j + 1) * m) = (2 ^ (3 ^ j * m)) ^ 3 := by
      rw [pow_succ, mul_right_comm, pow_mul]
    have hodd_jm : Odd (3 ^ j * m) := ((by decide : Odd 3).pow).mul hm
    rw [hpow, cube_step_factorization_three (two_pow_odd_mod_three hodd_jm), ih]

theorem lte_three_one_add_two_pow {a : ℕ} (ha : Odd a) :
    (1 + 2 ^ a).factorization 3 = 1 + a.factorization 3 := by
  let k := a.factorization 3
  have hk_dvd : 3 ^ k ∣ a := Nat.ordProj_dvd a 3
  let m := a / 3 ^ k
  have ha_eq : a = 3 ^ k * m := (Nat.mul_div_cancel' hk_dvd).symm
  have hm_odd : Odd m := (Nat.odd_mul.mp (ha_eq ▸ ha)).2
  have hm_ndvd3 : ¬ 3 ∣ m := by
    intro h3m
    obtain ⟨r, hr⟩ := h3m
    have hdvd : 3 ^ (k + 1) ∣ a := ⟨r, by rw [ha_eq, hr, pow_succ]; ring⟩
    have hle : k + 1 ≤ a.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mp hdvd
    omega
  conv_lhs => rw [ha_eq]
  rw [lte_three_pow_mul hm_odd hm_ndvd3, add_comm]

theorem factorization_three_prod_pos {s : Finset ℕ} (f : ℕ → ℕ) (h0 : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization 3 = ∑ x ∈ s, (f x).factorization 3 := by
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

theorem sum_padicValNat_two_seed_subset {B : Finset ℕ}
    (hB_mod8 : ∀ p ∈ B, p % 8 = 1 ∨ p % 8 = 3) :
    ∑ p ∈ B, padicValNat 2 (1 + p) = B.card + (B.filter (fun p => p % 8 = 3)).card := by
  classical
  let B3 := B.filter (fun p => p % 8 = 3)
  have hsub : B3 ⊆ B := Finset.filter_subset _ _
  have hsum_B3 : ∑ p ∈ B3, padicValNat 2 (1 + p) = 2 * B3.card := by
    calc
      ∑ p ∈ B3, padicValNat 2 (1 + p) = ∑ _p ∈ B3, 2 :=
        Finset.sum_congr rfl fun p hp => padicValNat_two_eq_two_of_mod8_three (Finset.mem_filter.mp hp).2
      _ = B3.card * 2 := by simp
      _ = 2 * B3.card := mul_comm _ _
  have hsum_B1 : ∑ p ∈ B \ B3, padicValNat 2 (1 + p) = (B \ B3).card := by
    calc
      ∑ p ∈ B \ B3, padicValNat 2 (1 + p) = ∑ _p ∈ B \ B3, 1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpB, hp_not3⟩ := Finset.mem_sdiff.mp hp
        have hnot : p % 8 ≠ 3 := fun h3 => hp_not3 (Finset.mem_filter.mpr ⟨hpB, h3⟩)
        have h1 : p % 8 = 1 := (hB_mod8 p hpB).resolve_right hnot
        exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.padicValNat_two_eq_one_of_mod4
          (by omega)
      _ = (B \ B3).card := by simp
  have hcard : (B \ B3).card + B3.card = B.card := Finset.card_sdiff_add_card_eq_card hsub
  change ∑ p ∈ B, padicValNat 2 (1 + p) = B.card + B3.card
  rw [← Finset.sum_sdiff hsub, hsum_B1, hsum_B3]
  omega

theorem prod_mod_three_eq_one {s : Finset ℕ} (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x % 3 = 1) :
    (∏ x ∈ s, f x) % 3 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Nat.mul_mod, hf a (Finset.mem_insert_self a t),
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

theorem prod_id_mod_three_eq_one {s : Finset ℕ} (hs : ∀ x ∈ s, x % 3 = 1) :
    s.prod id % 3 = 1 :=
  prod_mod_three_eq_one id hs

theorem odd_pow_mod_three_eq_two {q e : ℕ} (hq : q % 3 = 2) (he : Odd e) :
    q ^ e % 3 = 2 := by
  obtain ⟨m, rfl⟩ := he
  induction m with
  | zero => simpa using hq
  | succ j ih =>
    have hsq : q ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod, hq]
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]

theorem exists_primeFactor_mod_three_eq_two {g : ℕ} (hg_mod : g % 3 = 2) :
    ∃ q ∈ g.primeFactors, q % 3 = 2 := by
  classical
  have hg_ne0 : g ≠ 0 := by omega
  by_contra hnone
  have hnone' : ∀ q ∈ g.primeFactors, q % 3 ≠ 2 := fun q hq h2 => hnone ⟨q, hq, h2⟩
  have hself : ∏ q ∈ g.primeFactors, q ^ g.factorization q = g :=
    Nat.prod_factorization_pow_eq_self hg_ne0
  have hpow_mod1 : ∀ q ∈ g.primeFactors, q ^ g.factorization q % 3 = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ g := Nat.dvd_of_mem_primeFactors hq
    have hq_ne3 : q ≠ 3 := by
      intro h3
      have : 3 ∣ g := h3 ▸ hqd
      omega
    have hq_ndvd3 : ¬ 3 ∣ q := fun hd =>
      hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd).symm
    have hq_ne2 : q % 3 ≠ 2 := hnone' q hq
    have hq_mod1 : q % 3 = 1 := by omega
    induction g.factorization q with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq_mod1]
  have hprod_mod1 : (∏ q ∈ g.primeFactors, q ^ g.factorization q) % 3 = 1 :=
    prod_mod_three_eq_one (fun q => q ^ g.factorization q) hpow_mod1
  rw [hself] at hprod_mod1
  omega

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

theorem three_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha_odd : Odd (n.factorization 2))
    (hbal : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q)) = 2 * n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization 3 = 1 + (n.factorization 2).factorization 3 +
      (∑ p ∈ P, (1 + p).factorization 3) +
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 := by
  classical
  intro P R
  have hseed_ne0 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hP_ne0 : (∏ p ∈ P, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hR_ne0 : (∏ q ∈ R, (1 + q ^ n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hlhs : ((1 + 2 ^ n.factorization 2) * (∏ p ∈ P, (1 + p)) *
      (∏ q ∈ R, (1 + q ^ n.factorization q))).factorization 3 =
      1 + (n.factorization 2).factorization 3 +
        (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 := by
    rw [Nat.factorization_mul (mul_ne_zero hseed_ne0 hP_ne0) hR_ne0,
        Nat.factorization_mul hseed_ne0 hP_ne0,
        Finsupp.add_apply, Finsupp.add_apply,
        lte_three_one_add_two_pow ha_odd,
        factorization_three_prod_pos (fun p => 1 + p) (fun _ _ => by omega),
        factorization_three_prod_pos (fun q => 1 + q ^ n.factorization q) (fun _ _ => by omega)]
  have hrhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add]
  rw [hbal] at hlhs
  exact hrhs.symm.trans hlhs

/-- Subgoal 1: Simple 3 (`3 ∈ P`) with `a % 6 = 5`, forcing `g % 3 = 2`, an even-exponent
repeated prime `q ∈ R` dividing `g` with `q % 24 ∈ {11, 17}`, `p % 24 ∈ {1, 19}` and `31 ≤ p`
on `B.erase 3`, and sharpened 2-adic support bound `≤ a`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 6 = 5 → 5 ≤ a → 5 ≤ a.minFac →
      3 ∈ B → B.prod id = 3 * (B.erase 3).prod id → g.Coprime 6 → g % 3 = 2 →
      (∀ p ∈ P.erase 3, p % 3 = 1) →
      (∀ p ∈ B.erase 3, (p % 24 = 1 ∨ p % 24 = 19) ∧ 31 ≤ p ∧
        ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 6 * d ∣ p - 1) →
      (∀ q ∈ R, q % 3 = 2 → Even (n.factorization q) ∧
        padicValNat 2 (1 + q ^ n.factorization q) = 1) →
      (∃ q ∈ R, (q % 24 = 11 ∨ q % 24 = 17) ∧ 2 * a.minFac + 1 ≤ q ∧
        Even (n.factorization q) ∧ q ∣ g) →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      P.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card + R.card ≤ a →
      a = B.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card +
        (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 2: Simple 3 (`3 ∈ P`) with `a % 6 = 1` (`7 ≤ a`), forcing `g % 3 = 1`,
`p % 24 ∈ {1, 19}` and `31 ≤ p` with `6 * d ∣ p - 1` on `B.erase 3`, and sharpened 2-adic
support bound `≤ a`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → a % 6 = 1 → 7 ≤ a → 5 ≤ a.minFac →
      3 ∈ B → B.prod id = 3 * (B.erase 3).prod id → g.Coprime 6 → g % 3 = 1 →
      (∀ p ∈ P.erase 3, p % 3 = 1) →
      (∀ p ∈ B.erase 3, (p % 24 = 1 ∨ p % 24 = 19) ∧ 31 ≤ p ∧
        ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 6 * d ∣ p - 1) →
      (∀ q ∈ R, q % 3 = 2 → Even (n.factorization q) ∧
        padicValNat 2 (1 + q ^ n.factorization q) = 1) →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      P.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card + R.card ≤ a →
      a = B.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card +
        (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 3: Repeated 3 (`3 ∈ R`) retained in the core prefix `U = c.primeFactors` (`9 ∣ c`),
pinning `n.factorization 3 = c.factorization 3`, `(g.gcd c).factorization 3 = 1 + a.factorization 3`,
and bounding the entire `2 (mod 3)` simple prime supply by `c.factorization 3 - 1`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → 9 ∣ c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → Odd a → 5 ≤ a →
      3 ∉ P → (B.prod id).Coprime 6 →
      (∀ p ∈ B, (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧
        ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 2 * d ∣ p - 1) →
      3 ∈ U → n.factorization 3 = c.factorization 3 →
      (g.gcd c).factorization 3 = 1 + a.factorization 3 →
      1 + a.factorization 3 + (P.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      P.card + (B.filter (fun p => p % 8 = 3)).card + R.card ≤ a + 1 →
      a + 1 = B.card + (B.filter (fun p => p % 8 = 3)).card +
        (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

/-- Subgoal 4: Repeated 3 (`3 ∈ R \ c.primeFactors`) omitted into the tail (`¬ 3 ∣ c`),
with `(g / g.gcd c).factorization 3 = 1 + a.factorization 3`, `K < 3 ^ n.factorization 3`,
and exact 3-adic conservation. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let a := n.factorization 2
      let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      let B := P.filter (fun p => p ∣ 1 + 2 ^ a)
      let g := (1 + 2 ^ a) / B.prod id
      let U := c.primeFactors
      4 ≤ P.card → Odd a → 5 ≤ a →
      3 ∉ P → (B.prod id).Coprime 6 →
      (∀ p ∈ B, (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧
        ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 2 * d ∣ p - 1) →
      3 ∈ R \ U → (g / g.gcd c).factorization 3 = 1 + a.factorization 3 →
      n.factorization 3 = 1 + a.factorization 3 +
        (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 →
      U ⊆ R → (∀ q ∈ U, n.factorization q = c.factorization q) →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      K < (P ∪ U).card → (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      P.card + (B.filter (fun p => p % 8 = 3)).card + R.card ≤ a + 1 →
      a + 1 = B.card + (B.filter (fun p => p % 8 = 3)).card +
        (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) →
      B.prod id * g = 1 + 2 ^ a → (P.prod id).Coprime g →
      (g.gcd c).Coprime (g / g.gcd c) →
      g / g.gcd c ∣ ∏ q ∈ R \ U, q ^ n.factorization q →
      2 * c * (B.prod id) ^ 2 < 2 ^ (P ∪ U).card

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.H1 := by
  classical
  intro hH1 hH2 hH3 hH4 c
  by_cases hpow : Odd c ∧ ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q
  · obtain ⟨hc_odd, hc_pow2⟩ := hpow
    obtain ⟨K₁, hK₁⟩ := hH1 c hc_odd hc_pow2
    obtain ⟨K₂, hK₂⟩ := hH2 c hc_odd hc_pow2
    let K₃ : ℕ := if h9 : 9 ∣ c then (hH3 c hc_odd h9 hc_pow2).choose else 0
    let K₄ : ℕ := if h3c : ¬ 3 ∣ c then (hH4 c hc_odd h3c hc_pow2).choose else 0
    let K := max (max K₁ K₂) (max K₃ K₄)
    refine ⟨K, ?_⟩
    intro n hn
    dsimp only
    intro hs ha_odd ha5 h3_PR h3_imp U hU hc hord hne hKcard hKq _ hval_eq hBg hP_cop_g hg_dvd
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
    have hB_mod8 : ∀ p ∈ B, p % 8 = 1 ∨ p % 8 = 3 := by
      intro p hpB
      obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
      exact mod_eight_of_dvd_one_add_two_pow_odd (hP_prime p hpP).1 (hP_prime p hpP).2.1 ha_odd hdvd
    have hB_sum2 : ∑ p ∈ B, padicValNat 2 (1 + p) = B.card + (B.filter (fun p => p % 8 = 3)).card :=
      sum_padicValNat_two_seed_subset hB_mod8
    have hP_val_split : ∑ p ∈ P, padicValNat 2 (1 + p) =
        B.card + (B.filter (fun p => p % 8 = 3)).card + ∑ p ∈ P \ B, padicValNat 2 (1 + p) := by
      rw [← Finset.sum_sdiff hB_sub, hB_sum2, add_comm (∑ p ∈ P \ B, padicValNat 2 (1 + p))]
    have hval_B8 : a + 1 = B.card + (B.filter (fun p => p % 8 = 3)).card +
        (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
        ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
      change n.factorization 2 + 1 = _
      rw [hval_eq, hP_val_split]
    have hPB_ge : (P \ B).card ≤ ∑ p ∈ P \ B, padicValNat 2 (1 + p) := by
      calc
        (P \ B).card = ∑ _p ∈ P \ B, 1 := by simp
        _ ≤ ∑ p ∈ P \ B, padicValNat 2 (1 + p) := Finset.sum_le_sum fun p hp => by
            have hpP := (Finset.mem_sdiff.mp hp).1
            exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.one_le_padicValNat_two_one_add_odd
              ((hP_prime p hpP).1.odd_of_ne_two (hP_prime p hpP).2.1)
    have hR_ge : R.card ≤ ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
      calc
        R.card = ∑ _q ∈ R, 1 := by simp
        _ ≤ ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := Finset.sum_le_sum fun q hq =>
            OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1.one_le_padicValNat_two_one_add_odd
              (((hR_prime q hq).1.odd_of_ne_two (hR_prime q hq).2).pow)
    have hPB_card : (P \ B).card + B.card = P.card := Finset.card_sdiff_add_card_eq_card hB_sub
    have hcard_B8 : P.card + (B.filter (fun p => p % 8 = 3)).card + R.card ≤ a + 1 := by
      have hsum_le : B.card + (B.filter (fun p => p % 8 = 3)).card + (P \ B).card + R.card ≤ a + 1 := by
        rw [hval_B8]
        exact Nat.add_le_add (Nat.add_le_add_left hPB_ge _) hR_ge
      omega
    have h3_cons : n.factorization 3 = 1 + a.factorization 3 +
        (∑ p ∈ P, (1 + p).factorization 3) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 3 :=
      three_adic_conservation hn ha_odd hbal
    have hodd_seed : Odd (1 + 2 ^ a) := by
      refine ⟨2 ^ (a - 1), ?_⟩
      have ha_pos : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha_pos, pow_succ]
      ring
    have hodd_Bg : Odd (B.prod id * g) := hBg.symm ▸ hodd_seed
    have hodd_B : Odd (B.prod id) := (Nat.odd_mul.mp hodd_Bg).1
    have hodd_g : Odd g := (Nat.odd_mul.mp hodd_Bg).2
    have hK₁_le : K₁ ≤ K := (le_max_left K₁ K₂).trans (le_max_left _ _)
    have hK₂_le : K₂ ≤ K := (le_max_right K₁ K₂).trans (le_max_left _ _)
    have hK₃_le : K₃ ≤ K := (le_max_left K₃ K₄).trans (le_max_right _ _)
    have hK₄_le : K₄ ≤ K := (le_max_right K₃ K₄).trans (le_max_right _ _)
    subst hU_eq
    rcases Finset.mem_union.mp h3_PR with h3P | h3R
    · obtain ⟨ha_ndvd3, hP_mod3⟩ := h3_imp h3P
      have ha_mf5 : 5 ≤ a.minFac := five_le_minFac_of_odd_not_dvd_three ha_odd ha5 ha_ndvd3
      have h3_seed : 3 ∣ 1 + 2 ^ a := by
        have hd := Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
        simpa [add_comm] using hd
      have h3B : 3 ∈ B := Finset.mem_filter.mpr ⟨h3P, h3_seed⟩
      have hB_prod3 : B.prod id = 3 * (B.erase 3).prod id :=
        (Finset.mul_prod_erase B id h3B).symm
      have hg_ndvd3 : ¬ 3 ∣ g := by
        have hcop3 : Nat.Coprime 3 g := (Nat.coprime_prod_left_iff.mp hP_cop_g) 3 h3P
        exact Nat.prime_three.coprime_iff_not_dvd.mp hcop3
      have hg_cop6 : g.Coprime 6 := by
        change g.Coprime (2 * 3)
        exact (Nat.coprime_two_right.mpr hodd_g).mul_right
          (Nat.prime_three.coprime_iff_not_dvd.mpr hg_ndvd3).symm
      have hPerase_mod3 : ∀ p ∈ P.erase 3, p % 3 = 1 := fun p hp =>
        hP_mod3 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      have hBerase_props : ∀ p ∈ B.erase 3, (p % 24 = 1 ∨ p % 24 = 19) ∧ 31 ≤ p ∧
          ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 6 * d ∣ p - 1 := by
        intro p hp
        obtain ⟨hp3, hpB⟩ := Finset.mem_erase.mp hp
        obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
        exact neg_two_order_seed_prime_mod3_one ha_odd ha5 ha_ndvd3
          (hP_prime p hpP).1 (hP_prime p hpP).2.1 hp3 (hP_mod3 p hpP hp3) hdvd
      have hBerase_filter_eq : (B.erase 3).filter (fun p => p % 8 = 3) =
          (B.erase 3).filter (fun p => p % 24 = 19) := by
        ext p
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hp, h8⟩ => ⟨hp, ?_⟩, fun ⟨hp, h24⟩ => ⟨hp, by omega⟩⟩
        have h3_1 : p % 3 = 1 := by
          obtain ⟨hp3, hpB⟩ := Finset.mem_erase.mp hp
          exact hP_mod3 p (hB_sub hpB) hp3
        omega
      have hB_filter3_card : (B.filter (fun p => p % 8 = 3)).card =
          1 + ((B.erase 3).filter (fun p => p % 24 = 19)).card := by
        have h3_in : 3 ∈ B.filter (fun p => p % 8 = 3) :=
          Finset.mem_filter.mpr ⟨h3B, by decide⟩
        have herase_eq : (B.filter (fun p => p % 8 = 3)).erase 3 =
            (B.erase 3).filter (fun p => p % 8 = 3) := by
          ext p
          simp only [Finset.mem_erase, Finset.mem_filter]
          tauto
        have hcard_er := Finset.card_erase_add_one h3_in
        rw [herase_eq, hBerase_filter_eq] at hcard_er
        omega
      have hcard_a : P.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card + R.card ≤ a := by
        rw [hB_filter3_card] at hcard_B8
        omega
      have hval_a : a = B.card + ((B.erase 3).filter (fun p => p % 24 = 19)).card +
          (∑ p ∈ P \ B, padicValNat 2 (1 + p)) +
          ∑ q ∈ R, padicValNat 2 (1 + q ^ n.factorization q) := by
        rw [hB_filter3_card] at hval_B8
        omega
      have hf3_eq1 : n.factorization 3 = 1 := (hP_prime 3 h3P).2.2
      have hR_mod3_two : ∀ q ∈ R, q % 3 = 2 →
          Even (n.factorization q) ∧ padicValNat 2 (1 + q ^ n.factorization q) = 1 := by
        intro q hq hq_mod3
        have hq_sum0 : ∑ r ∈ R, (1 + r ^ n.factorization r).factorization 3 = 0 := by
          omega
        have hq_fac0 : (1 + q ^ n.factorization q).factorization 3 = 0 :=
          (Finset.sum_eq_zero_iff.mp hq_sum0) q hq
        have hq_even : Even (n.factorization q) := by
          by_contra hq_not_ev
          have hq_odd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hq_not_ev
          have h3_dvd_pow : 3 ∣ 1 + q ^ n.factorization q := by
            have hpow3 : q ^ n.factorization q % 3 = 2 :=
              odd_pow_mod_three_eq_two hq_mod3 hq_odd
            exact ⟨(1 + q ^ n.factorization q) / 3, by omega⟩
          have h1_le : 1 ≤ (1 + q ^ n.factorization q).factorization 3 :=
            (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3_dvd_pow
          omega
        exact ⟨hq_even, padicValNat_two_even_pow_odd
          ((hR_prime q hq).1.odd_of_ne_two (hR_prime q hq).2) hq_even⟩
      have hBerase_prod_mod3 : (B.erase 3).prod id % 3 = 1 :=
        prod_id_mod_three_eq_one fun p hp =>
          hPerase_mod3 p (Finset.erase_subset_erase 3 hB_sub hp)
      have hBg_div3 : (B.erase 3).prod id * g = (1 + 2 ^ a) / 3 := by
        have h3mul : 3 * ((B.erase 3).prod id * g) = 1 + 2 ^ a := by
          rw [← mul_assoc, ← hB_prod3, hBg]
        rw [← h3mul, Nat.mul_div_right _ (by decide : 0 < 3)]
      have ha_mod6 : a % 6 = 5 ∨ a % 6 = 1 := by
        obtain ⟨k, hk⟩ := ha_odd
        omega
      rcases ha_mod6 with ha5_mod6 | ha1_mod6
      · have hdiv_mod2 : ((1 + 2 ^ a) / 3) % 3 = 2 := seed_div_three_mod_three_of_mod6_five ha5_mod6
        have hg_mod3 : g % 3 = 2 := by
          have hm : ((B.erase 3).prod id * g) % 3 = 2 := by rw [hBg_div3, hdiv_mod2]
          rw [Nat.mul_mod, hBerase_prod_mod3] at hm
          omega
        obtain ⟨q, hq_pf, hq_mod3⟩ := exists_primeFactor_mod_three_eq_two hg_mod3
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
        have hq_dvd_g : q ∣ g := Nat.dvd_of_mem_primeFactors hq_pf
        have hR_prod_eq : c * ∏ r ∈ R \ c.primeFactors, r ^ n.factorization r =
            ∏ r ∈ R, r ^ n.factorization r := by
          calc
            c * ∏ r ∈ R \ c.primeFactors, r ^ n.factorization r =
                (∏ r ∈ R \ c.primeFactors, r ^ n.factorization r) * c := mul_comm _ _
            _ = (∏ r ∈ R \ c.primeFactors, r ^ n.factorization r) *
                ∏ q ∈ c.primeFactors, q ^ n.factorization q := by rw [hc]
            _ = ∏ r ∈ R, r ^ n.factorization r := Finset.prod_sdiff hU
        have hq_dvd_R : q ∣ ∏ r ∈ R, r ^ n.factorization r :=
          hq_dvd_g.trans (hR_prod_eq ▸ hg_dvd)
        have hqR : q ∈ R :=
          prime_mem_of_dvd_prod_pow hqp (fun r hr => (hR_prime r hr).1)
            (fun r => n.factorization r) hq_dvd_R
        have hq_even : Even (n.factorization q) := (hR_mod3_two q hqR hq_mod3).1
        have hq_seed : q ∣ 1 + 2 ^ a := by
          rw [← hBg]
          exact dvd_mul_of_dvd_right hq_dvd_g _
        have hq_ne3 : q ≠ 3 := by omega
        obtain ⟨hq_mod8, _, dq, _, hdq_min, h2dq⟩ :=
          neg_two_order_seed_prime ha_odd ha5 hqp (hR_prime q hqR).2 hq_ne3 hq_seed
        have hq_mod24 : q % 24 = 11 ∨ q % 24 = 17 := by omega
        have hq_sub_pos : 0 < q - 1 := by
          have := hqp.two_le
          omega
        have h2dq_le : 2 * dq ≤ q - 1 := Nat.le_of_dvd hq_sub_pos h2dq
        have hq_lb : 2 * a.minFac + 1 ≤ q := by
          calc
            2 * a.minFac + 1 ≤ 2 * dq + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdq_min) 1
            _ ≤ (q - 1) + 1 := Nat.add_le_add_right h2dq_le 1
            _ = q := Nat.sub_add_cancel (by have := hqp.two_le; omega)
        exact hK₁ n hn hs ha5_mod6 ha5 ha_mf5 h3B hB_prod3 hg_cop6 hg_mod3
          hPerase_mod3 hBerase_props hR_mod3_two ⟨q, hqR, hq_mod24, hq_lb, hq_even, hq_dvd_g⟩
          hU hU_fac hord hne (hK₁_le.trans_lt hKcard)
          (fun r hr => hK₁_le.trans_lt (hKq r hr))
          hcard_a hval_a hBg hP_cop_g hg_cop_split hg_rem_dvd
      · have ha7 : 7 ≤ a := by omega
        have hdiv_mod1 : ((1 + 2 ^ a) / 3) % 3 = 1 := seed_div_three_mod_three_of_mod6_one ha1_mod6
        have hg_mod3 : g % 3 = 1 := by
          have hm : ((B.erase 3).prod id * g) % 3 = 1 := by rw [hBg_div3, hdiv_mod1]
          rw [Nat.mul_mod, hBerase_prod_mod3] at hm
          omega
        exact hK₂ n hn hs ha1_mod6 ha7 ha_mf5 h3B hB_prod3 hg_cop6 hg_mod3
          hPerase_mod3 hBerase_props hR_mod3_two
          hU hU_fac hord hne (hK₂_le.trans_lt hKcard)
          (fun r hr => hK₂_le.trans_lt (hKq r hr))
          hcard_a hval_a hBg hP_cop_g hg_cop_split hg_rem_dvd
    · have h3_notP : 3 ∉ P := Finset.disjoint_right.mp hdisjPR h3R
      have h3_notB : 3 ∉ B := fun h3B => h3_notP (hB_sub h3B)
      have hB_cop3 : (B.prod id).Coprime 3 := by
        rw [Nat.coprime_prod_left_iff]
        intro p hpB
        have hpp := (hP_prime p (hB_sub hpB)).1
        have hp3 : p ≠ 3 := fun he => h3_notB (he ▸ hpB)
        exact hpp.coprime_iff_not_dvd.mpr fun hd =>
          hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hd)
      have hB_cop6 : (B.prod id).Coprime 6 := by
        change (B.prod id).Coprime (2 * 3)
        exact (Nat.coprime_two_right.mpr hodd_B).mul_right hB_cop3
      have hB_ndvd3 : ¬ 3 ∣ B.prod id :=
        Nat.prime_three.coprime_iff_not_dvd.mp hB_cop3.symm
      have hg_fac3 : g.factorization 3 = 1 + a.factorization 3 := by
        have hlte := lte_three_one_add_two_pow ha_odd
        rw [← hBg, Nat.factorization_mul hodd_B.pos.ne' hg_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hB_ndvd3, zero_add] at hlte
        exact hlte
      have hB_props : ∀ p ∈ B, (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧
          ∃ d, d ∣ a ∧ a.minFac ≤ d ∧ 2 * d ∣ p - 1 := by
        intro p hpB
        obtain ⟨hpP, hdvd⟩ := Finset.mem_filter.mp hpB
        have hp3 : p ≠ 3 := fun he => h3_notB (he ▸ hpB)
        exact neg_two_order_seed_prime ha_odd ha5 (hP_prime p hpP).1 (hP_prime p hpP).2.1 hp3 hdvd
      have hg_split_eq : (g.gcd c) * (g / g.gcd c) = g :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left g c)
      have hgd_ne0 : g.gcd c ≠ 0 := (Nat.gcd_pos_of_pos_right g hc_odd.pos).ne'
      have hgrem_ne0 : g / g.gcd c ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hg_split_eq
        exact hg_pos.ne' hg_split_eq.symm
      by_cases h3U : 3 ∈ c.primeFactors
      · have hc_fac3_ge2 : 2 ≤ c.factorization 3 := hc_pow2 3 h3U
        have h9c : 9 ∣ c := by
          have hd : 3 ^ 2 ∣ c :=
            (Nat.prime_three.pow_dvd_iff_le_factorization hc_odd.pos.ne').mpr hc_fac3_ge2
          simpa using hd
        have hn_fac3_eq : n.factorization 3 = c.factorization 3 := hU_fac 3 h3U
        have h3_ndvd_W : ¬ 3 ∣ ∏ q ∈ R \ c.primeFactors, q ^ n.factorization q := by
          intro hd
          have h3_mem := prime_mem_of_dvd_prod_pow Nat.prime_three
            (fun r hr => (hR_prime r (Finset.mem_sdiff.mp hr).1).1)
            (fun r => n.factorization r) hd
          exact (Finset.mem_sdiff.mp h3_mem).2 h3U
        have h3_ndvd_grem : ¬ 3 ∣ g / g.gcd c := fun hd => h3_ndvd_W (hd.trans hg_rem_dvd)
        have hgd_fac3 : (g.gcd c).factorization 3 = 1 + a.factorization 3 := by
          have heq := hg_fac3
          rw [← hg_split_eq, Nat.factorization_mul hgd_ne0 hgrem_ne0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd h3_ndvd_grem, add_zero] at heq
          exact heq
        have hP2_le : (P.filter (fun p => p % 3 = 2)).card ≤ ∑ p ∈ P, (1 + p).factorization 3 := by
          calc
            (P.filter (fun p => p % 3 = 2)).card = ∑ _p ∈ P.filter (fun p => p % 3 = 2), 1 := by simp
            _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2), (1 + p).factorization 3 := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hmod : p % 3 = 2 := (Finset.mem_filter.mp hp).2
                exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp
                  ⟨(1 + p) / 3, by omega⟩
            _ ≤ ∑ p ∈ P, (1 + p).factorization 3 :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hsupply_le : 1 + a.factorization 3 + (P.filter (fun p => p % 3 = 2)).card ≤
            c.factorization 3 := by
          rw [← hn_fac3_eq, h3_cons]
          omega
        have hK₃_ch_le : (hH3 c hc_odd h9c hc_pow2).choose ≤ K := by
          have heq_K₃ : K₃ = (hH3 c hc_odd h9c hc_pow2).choose := dif_pos h9c
          exact heq_K₃ ▸ hK₃_le
        exact (hH3 c hc_odd h9c hc_pow2).choose_spec n hn hs ha_odd ha5 h3_notP hB_cop6
          hB_props h3U hn_fac3_eq hgd_fac3 hsupply_le hU hU_fac hord hne
          (hK₃_ch_le.trans_lt hKcard)
          (fun r hr => hK₃_ch_le.trans_lt (hKq r hr))
          hcard_B8 hval_B8 hBg hP_cop_g hg_cop_split hg_rem_dvd
      · have h3_not_dvd_c : ¬ 3 ∣ c := fun hd =>
          h3U (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hc_odd.pos.ne'⟩)
        have h3_mem_tail : 3 ∈ R \ c.primeFactors := Finset.mem_sdiff.mpr ⟨h3R, h3U⟩
        have h3_ndvd_gd : ¬ 3 ∣ g.gcd c := fun hd =>
          h3_not_dvd_c (hd.trans (Nat.gcd_dvd_right g c))
        have hgrem_fac3 : (g / g.gcd c).factorization 3 = 1 + a.factorization 3 := by
          have heq := hg_fac3
          rw [← hg_split_eq, Nat.factorization_mul hgd_ne0 hgrem_ne0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd h3_ndvd_gd, zero_add] at heq
          exact heq
        have hK₄_ch_le : (hH4 c hc_odd h3_not_dvd_c hc_pow2).choose ≤ K := by
          have heq_K₄ : K₄ = (hH4 c hc_odd h3_not_dvd_c hc_pow2).choose := dif_pos h3_not_dvd_c
          exact heq_K₄ ▸ hK₄_le
        exact (hH4 c hc_odd h3_not_dvd_c hc_pow2).choose_spec n hn hs ha_odd ha5 h3_notP
          hB_cop6 hB_props h3_mem_tail hgrem_fac3 h3_cons hU hU_fac hord
          (hK₄_ch_le.trans_lt hKcard)
          (fun r hr => hK₄_ch_le.trans_lt (hKq r hr))
          hcard_B8 hval_B8 hBg hP_cop_g hg_cop_split hg_rem_dvd
  · refine ⟨0, ?_⟩
    intro n _
    dsimp only
    intro _ _ _ _ _ U hU hc
    obtain ⟨hc_odd, _, _, hc_pow2, _⟩ := core_prefix_props U hU hc
    exact absurd ⟨hc_odd, hc_pow2⟩ hpow

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H2_R1_H1_R1
