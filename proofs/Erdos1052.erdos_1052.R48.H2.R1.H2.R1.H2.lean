import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1
import Mathlib

/-!
# Exponential radical bound for unitary perfect numbers

For every unitary perfect number `n`, we prove `2 ^ n.factorization 2 < ∏ p ∈ n.primeFactors.erase 2, p`.
The proof combines:
1. The exact 2-adic budget `∑_{p ∈ P_odd} v_2(1 + p^{e_p}) = v_2(n) + 1`.
2. 2-adic Lifting The Exponent: `v_2(1 + p^e) ≤ v_2(1 + p)` for every odd prime `p` and `e ≥ 1`
   (with `v_2(1 + p^e) = 1` for even `e`, and exact equality for odd `e`).
3. The Mersenne/non-Mersenne dichotomy: if `p + 1` is not a power of `2`, then
   `2 ^ v_2(p + 1) ≤ (p + 1) / 3 < p`; if `p + 1 = 2^m`, then `2 ≤ m`.
4. The Weierstrass product bound `∏_{m ∈ F} (1 - 2^(-m)) > 1 / 2` for every finite set `F` of
   integers `m ≥ 2`, giving `∏_{p ∈ P_odd} 2 ^ v_2(1 + p^{e_p}) / p < 2`.
-/

open Finset

namespace Erdos1052RadicalBound

private theorem component_product_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos _

private theorem primeFactors_component_product {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hs (mem_insert_self p s)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hfac : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp'
    have hs' : s ⊆ n.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (component_product_pos hs').ne', Nat.primeFactors_pow _ hfac, hprime.primeFactors, ih hs']
    simp

private theorem component_product_mem {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  let a := ∏ p ∈ s, p ^ n.factorization p
  let b := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p
  have hab : a * b = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, hab.symm⟩, hn⟩, ?_⟩
  change a.Coprime (n / a)
  rw [← hab, Nat.mul_div_cancel_left _ (component_product_pos hs)]
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqn, hqs⟩ := mem_sdiff.mp hq
  have hprime := Nat.prime_of_mem_primeFactors (hs hp)
  have hqprime := Nat.prime_of_mem_primeFactors hqn
  apply Nat.Coprime.pow _ _ (hprime.coprime_iff_not_dvd.mpr ?_)
  intro hdvd
  rcases (Nat.dvd_prime hqprime).mp hdvd with h | rfl
  · exact hprime.ne_one h
  · exact hqs hp

private theorem eq_component_product {n d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => e.Coprime (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
  have hcop := (mem_filter.mp hd).2
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  have hqpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdpos
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hdpos.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hnd : ¬ p ∣ n / d := by
    intro hpd
    have hgcd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hgcd
  congr 1
  conv_rhs => rw [← hmul]
  rw [Nat.factorization_mul hdpos.ne' hqpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

private theorem perfect_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  let s := n.divisors.filter (fun d => d.Coprime (n / d))
  have hs : s = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [s, mem_filter, Nat.mem_divisors, mem_insert, Erdos1052.properUnitaryDivisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_ne d n with rfl | hne
      · exact Or.inl rfl
      exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, (Nat.le_of_dvd hn.2 hd).lt_of_ne hne⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.2.ne'⟩, by simp [Nat.div_self hn.2]⟩
      · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum : (∑ d ∈ s, d) = 2 * n := by
    rw [hs, sum_insert hnot, hn.1, two_mul]
  rw [Finset.prod_one_add, ← hsum]
  refine (Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn.2.ne'))
    (fun t ht => component_product_mem hn.2.ne' (Finset.mem_powerset.mp ht))
    (fun d hd => (eq_component_product hd).symm)
    (fun t ht => primeFactors_component_product (Finset.mem_powerset.mp ht))
    (fun d hd => eq_component_product hd)).symm

private theorem two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
  have h := congrArg (fun m : ℕ => m.factorization 2) (perfect_component_product hn)
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] at h
  by_cases hmem : 2 ∈ n.primeFactors
  · have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have hpos : n.factorization 2 ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, pow_succ]
      omega
    have he := Finset.sum_erase_add _ (fun p => (1 + p ^ n.factorization p).factorization 2) hmem
    rw [hzero, add_zero, h] at he
    exact he
  · rwa [Finset.erase_eq_of_notMem hmem]

/-- For an odd integer `p` and any `m : ℕ`, `1 + p ^ (2 * m + 1) = (1 + p) * q` for an odd `q`. -/
private theorem odd_pow_add_one_factor {p : ℕ} (hp : Odd p) (m : ℕ) :
    ∃ q : ℕ, Odd q ∧ 1 + p ^ (2 * m + 1) = (1 + p) * q := by
  induction m with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ m ih =>
    obtain ⟨q, hq, hmul⟩ := ih
    refine ⟨p ^ (2 * m + 1) * (p - 1) + q, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hp
      have heven : Even ((2 * k + 1) ^ (2 * m + 1) * (2 * k + 1 - 1)) := by
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]
        exact ⟨(2 * k + 1) ^ (2 * m + 1) * k, by ring⟩
      exact Even.add_odd heven hq
    · have hp1 : 1 ≤ p := by obtain ⟨k, rfl⟩ := hp; omega
      have hcalc : (1 + p) * (p ^ (2 * m + 1) * (p - 1)) + p ^ (2 * m + 1) =
          p ^ (2 * (m + 1) + 1) := by
        zify [hp1]
        ring
      calc
        1 + p ^ (2 * (m + 1) + 1) =
            1 + ((1 + p) * (p ^ (2 * m + 1) * (p - 1)) + p ^ (2 * m + 1)) := by rw [hcalc]
        _ = (1 + p) * (p ^ (2 * m + 1) * (p - 1)) + (1 + p ^ (2 * m + 1)) := by ring
        _ = (1 + p) * (p ^ (2 * m + 1) * (p - 1)) + (1 + p) * q := by rw [hmul]
        _ = (1 + p) * (p ^ (2 * m + 1) * (p - 1) + q) := by ring

/-- 2-adic Lifting The Exponent upper bound: `v_2(1 + p^e) ≤ v_2(1 + p)` for odd `p` and all `e`. -/
private theorem v2_one_add_pow_le {p e : ℕ} (hp : Odd p) :
    (1 + p ^ e).factorization 2 ≤ (1 + p).factorization 2 := by
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even exponent: p^(2m) ≡ 1 (mod 4), so 1 + p^(2m) ≡ 2 (mod 4), hence v_2(1 + p^(2m)) ≤ 1.
    have hmod : p ^ (m + m) % 4 = 1 := by
      have hsq : p ^ 2 % 4 = 1 := by
        obtain ⟨k, rfl⟩ := hp
        have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        rw [h1]
        omega
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    have hndvd : ¬ 2 ^ 2 ∣ 1 + p ^ (m + m) := by omega
    have hle1 : (1 + p ^ (m + m)).factorization 2 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hd : 2 ^ 2 ∣ 1 + p ^ (m + m) :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hgt
      exact hndvd hd
    have hge1 : 1 ≤ (1 + p).factorization 2 := by
      have hd2 : 2 ^ 1 ∣ 1 + p := by
        obtain ⟨k, rfl⟩ := hp
        exact ⟨k + 1, by ring⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd2
    exact hle1.trans hge1
  · -- Odd exponent: 1 + p^(2m+1) = (1 + p) * q with q odd, so v_2 is exact.
    obtain ⟨q, hq, hmul⟩ := odd_pow_add_one_factor hp m
    have hqne : q ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
    have hq2 : ¬ 2 ∣ q := by obtain ⟨k, rfl⟩ := hq; omega
    rw [hmul, Nat.factorization_mul (by positivity) hqne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2, add_zero]

/-- Elementary Weierstrass product lower bound: `1 - ∑ f ≤ ∏ (1 - f)` when `0 ≤ f x ≤ 1`. -/
private theorem one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℚ) (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (mem_insert_self a s)
    have h1a : f a ≤ 1 := h1 a (mem_insert_self a s)
    have h0s : ∀ x ∈ s, 0 ≤ f x := fun x hx => h0 x (mem_insert_of_mem hx)
    have h1s : ∀ x ∈ s, f x ≤ 1 := fun x hx => h1 x (mem_insert_of_mem hx)
    have hsum_nonneg : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg h0s
    have hih := ih h0s h1s
    have hstep1 : 1 - (f a + ∑ x ∈ s, f x) ≤ (1 - f a) * (1 - ∑ x ∈ s, f x) := by
      nlinarith
    have hstep2 : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    exact hstep1.trans hstep2

/-- Geometric sum over `Ico 2 N`: `∑_{m=2}^{N-1} 2^(-m) < 1 / 2`. -/
private theorem sum_inv_two_pow_Ico_lt_half (N : ℕ) :
    (∑ m ∈ Finset.Ico 2 N, (1 : ℚ) / (2 : ℚ) ^ m) < 1 / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    by_cases hN : N < 2
    · have : Finset.Ico 2 (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this]
      norm_num
    · have hge2 : 2 ≤ N := by omega
      -- Stronger closed form by direct induction for N ≥ 2: sum = 1/2 - 1/2^(N-1)
      suffices hclosed : ∀ k : ℕ,
          (∑ m ∈ Finset.Ico 2 (k + 2), (1 : ℚ) / (2 : ℚ) ^ m) = 1 / 2 - 1 / (2 : ℚ) ^ (k + 1) by
        have hk := hclosed (N - 1)
        have hEq : N - 1 + 2 = N + 1 := by omega
        rw [hEq] at hk
        rw [hk]
        have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (N - 1 + 1) := by positivity
        linarith
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hmem : k + 2 ∉ Finset.Ico 2 (k + 2) := by simp
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 2),
          ihk]
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]
        ring

/-- For any finite set `F` of integers `m ≥ 2`, `∏_{m ∈ F} 2^m / (2^m - 1) < 2`. -/
private theorem prod_mersenne_ratio_lt_two (F : Finset ℕ) (hF : ∀ m ∈ F, 2 ≤ m) :
    (∏ m ∈ F, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 1))) < 2 := by
  let N := F.sup id + 1
  have hsub : F ⊆ Finset.Ico 2 N := by
    intro m hm
    refine Finset.mem_Ico.mpr ⟨hF m hm, ?_⟩
    have hle : m ≤ F.sup id := Finset.le_sup (f := id) hm
    omega
  have hsum_lt : (∑ m ∈ F, (1 : ℚ) / (2 : ℚ) ^ m) < 1 / 2 := by
    calc
      (∑ m ∈ F, (1 : ℚ) / (2 : ℚ) ^ m)
          ≤ ∑ m ∈ Finset.Ico 2 N, (1 : ℚ) / (2 : ℚ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ < 1 / 2 := sum_inv_two_pow_Ico_lt_half N
  have hprod_gt : (1 : ℚ) / 2 < ∏ m ∈ F, (1 - (1 : ℚ) / (2 : ℚ) ^ m) := by
    have hw := one_sub_sum_le_prod_one_sub F (fun m => (1 : ℚ) / (2 : ℚ) ^ m)
      (fun m _ => by positivity)
      (fun m hm => by
        have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
        exact div_le_one_of_le₀ h1 (by positivity))
    linarith
  have hpos_term : ∀ m ∈ F, (0 : ℚ) < (2 : ℚ) ^ m - 1 := by
    intro m hm
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ m := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (hF m hm)
      exact_mod_cast this
    linarith
  have hinv_eq : (∏ m ∈ F, (1 - (1 : ℚ) / (2 : ℚ) ^ m)) *
      (∏ m ∈ F, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro m hm
    have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
    have hsubne : (2 : ℚ) ^ m - 1 ≠ 0 := (hpos_term m hm).ne'
    field_simp
  have hprod_pos : (0 : ℚ) < ∏ m ∈ F, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 1)) :=
    Finset.prod_pos fun m hm => div_pos (by positivity) (hpos_term m hm)
  nlinarith

/-- Non-Mersenne odd prime bound: if `p` is an odd prime and `2 ^ v_2(1 + p) ≠ 1 + p`, then
`2 ^ v_2(1 + p) < p`. -/
private theorem non_mersenne_pow_lt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hne : 2 ^ (1 + p).factorization 2 ≠ 1 + p) :
    2 ^ (1 + p).factorization 2 < p := by
  have hdvd : 2 ^ (1 + p).factorization 2 ∣ 1 + p := Nat.ordProj_dvd (1 + p) 2
  obtain ⟨u, hu⟩ := hdvd
  have hune1 : u ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hu
    exact hne hu.symm
  have hu_odd : Odd u := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨w, rfl⟩ := hev
    have hd2 : 2 ^ ((1 + p).factorization 2 + 1) ∣ 1 + p := by
      refine ⟨w, ?_⟩
      calc
        1 + p = 2 ^ (1 + p).factorization 2 * (w + w) := hu
        _ = 2 ^ ((1 + p).factorization 2 + 1) * w := by rw [pow_succ]; ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hd2
    omega
  have hu_ge3 : 3 ≤ u := by
    obtain ⟨k, rfl⟩ := hu_odd
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have h3mul : 3 * 2 ^ (1 + p).factorization 2 ≤ 1 + p := by
    calc
      3 * 2 ^ (1 + p).factorization 2 ≤ u * 2 ^ (1 + p).factorization 2 :=
        Nat.mul_le_mul_right _ hu_ge3
      _ = 1 + p := by rw [mul_comm, ← hu]
  omega

/-- Main theorem: `2 ^ v_2(n) < ∏_{p ∈ P_odd} p` for every unitary perfect number `n`. -/
private theorem radical_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ n.factorization 2 < ∏ p ∈ n.primeFactors.erase 2, p := by
  let P_odd := n.primeFactors.erase 2
  let k : ℕ → ℕ := fun p => (1 + p).factorization 2
  let M := P_odd.filter (fun p => 2 ^ k p = 1 + p)
  have hodd_prime : ∀ p ∈ P_odd, p.Prime ∧ p ≠ 2 ∧ Odd p ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpmem
    have hodd := hpr.odd_of_ne_two hp2
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    exact ⟨hpr, hp2, hodd, h3⟩
  -- Express 2^(v_2(n) + 1) as the product of 2^(v_2(1 + p^e_p)) over P_odd.
  have hpow_eq : (2 : ℚ) ^ (n.factorization 2 + 1) =
      ∏ p ∈ P_odd, (2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.prod_pow_eq_pow_sum, two_adic_budget hn]
  -- Bound the rational ratio over P_odd by the Mersenne subset M.
  have hratio_le : (∏ p ∈ P_odd, ((2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 / (p : ℚ)))
      ≤ ∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ)) := by
    have hstep1 : (∏ p ∈ P_odd, ((2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 / (p : ℚ)))
        ≤ ∏ p ∈ P_odd, ((2 : ℚ) ^ k p / (p : ℚ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp_pos : (0 : ℚ) < p := by exact_mod_cast (hodd_prime p hp).1.pos
        positivity
      · intro p hp
        have hp_pos : (0 : ℚ) < p := by exact_mod_cast (hodd_prime p hp).1.pos
        have hle := v2_one_add_pow_le (e := n.factorization p) (hodd_prime p hp).2.2.1
        have hpow_le : (2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 ≤ (2 : ℚ) ^ k p :=
          pow_le_pow_right₀ (by norm_num) hle
        exact div_le_div_of_nonneg_right hpow_le hp_pos.le
    have hsplit : (∏ p ∈ P_odd, ((2 : ℚ) ^ k p / (p : ℚ))) =
        (∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ))) *
        (∏ p ∈ P_odd \ M, ((2 : ℚ) ^ k p / (p : ℚ))) := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun p => 2 ^ k p = 1 + p) P_odd), mul_comm]
    have hnonM_le : (∏ p ∈ P_odd \ M, ((2 : ℚ) ^ k p / (p : ℚ))) ≤ 1 := by
      apply Finset.prod_le_one
      · intro p hp
        have hp_pos : (0 : ℚ) < p := by
          exact_mod_cast (hodd_prime p (Finset.mem_sdiff.mp hp).1).1.pos
        positivity
      · intro p hp
        obtain ⟨hpP, hpnotM⟩ := Finset.mem_sdiff.mp hp
        have hne : 2 ^ k p ≠ 1 + p := by
          intro heq
          exact hpnotM (Finset.mem_filter.mpr ⟨hpP, heq⟩)
        have hlt_nat := non_mersenne_pow_lt (hodd_prime p hpP).1 (hodd_prime p hpP).2.1 hne
        have hlt_q : (2 : ℚ) ^ k p ≤ (p : ℚ) := by exact_mod_cast hlt_nat.le
        have hp_pos : (0 : ℚ) < p := by exact_mod_cast (hodd_prime p hpP).1.pos
        exact div_le_one_of_le₀ hlt_q hp_pos.le
    have hM_nonneg : (0 : ℚ) ≤ ∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp_pos : (0 : ℚ) < p := by
        exact_mod_cast (hodd_prime p (Finset.mem_filter.mp hp).1).1.pos
      positivity
    calc
      (∏ p ∈ P_odd, ((2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 / (p : ℚ)))
          ≤ ∏ p ∈ P_odd, ((2 : ℚ) ^ k p / (p : ℚ)) := hstep1
      _ = (∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ))) * (∏ p ∈ P_odd \ M, ((2 : ℚ) ^ k p / (p : ℚ))) :=
        hsplit
      _ ≤ (∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ))) * 1 :=
        mul_le_mul_of_nonneg_left hnonM_le hM_nonneg
      _ = ∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ)) := mul_one _
  -- Reindex M by the injective exponent map p ↦ k p.
  have hinj : Set.InjOn k (M : Set ℕ) := by
    intro p hp q hq heq
    have hp_eq := (Finset.mem_filter.mp hp).2
    have hq_eq := (Finset.mem_filter.mp hq).2
    rw [heq] at hp_eq
    omega
  have hM_eq : (∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ))) =
      ∏ m ∈ M.image k, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 1)) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro p hp
    have heq : 2 ^ k p = 1 + p := (Finset.mem_filter.mp hp).2
    have hq : ((2 : ℚ) ^ k p) - 1 = (p : ℚ) := by
      have : ((2 : ℕ) ^ k p : ℚ) = (1 + p : ℕ) := by exact_mod_cast heq
      push_cast at this
      linarith
    rw [hq]
  have hF_ge2 : ∀ m ∈ M.image k, 2 ≤ m := by
    intro m hm
    obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp hm
    have hp_ge3 := (hodd_prime p (Finset.mem_filter.mp hpM).1).2.2.2
    have heq : 2 ^ k p = 1 + p := (Finset.mem_filter.mp hpM).2
    by_contra hlt
    have hk1 : k p ≤ 1 := by omega
    have h2le : 2 ^ k p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hratio_lt_two :
      (∏ p ∈ P_odd, ((2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 / (p : ℚ))) < 2 := by
    calc
      (∏ p ∈ P_odd, ((2 : ℚ) ^ (1 + p ^ n.factorization p).factorization 2 / (p : ℚ)))
          ≤ ∏ p ∈ M, ((2 : ℚ) ^ k p / (p : ℚ)) := hratio_le
      _ = ∏ m ∈ M.image k, ((2 : ℚ) ^ m / ((2 : ℚ) ^ m - 1)) := hM_eq
      _ < 2 := prod_mersenne_ratio_lt_two (M.image k) hF_ge2
  -- Clear denominator ∏_{p ∈ P_odd} p > 0 and descend to ℕ.
  have hrad_pos : (0 : ℚ) < ∏ p ∈ P_odd, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hodd_prime p hp).1.pos
  rw [Finset.prod_div_distrib, ← hpow_eq, div_lt_iff₀ hrad_pos] at hratio_lt_two
  have hpow_nat : (2 : ℚ) ^ (n.factorization 2 + 1) = 2 * (2 : ℚ) ^ n.factorization 2 := by
    rw [pow_succ, mul_comm]
  rw [hpow_nat] at hratio_lt_two
  have hlt_q : (2 : ℚ) ^ n.factorization 2 < ∏ p ∈ P_odd, (p : ℚ) := by linarith
  have hcast : ((2 ^ n.factorization 2 : ℕ) : ℚ) < ((∏ p ∈ P_odd, p : ℕ) : ℚ) := by
    simpa [Nat.cast_prod] using hlt_q
  exact_mod_cast hcast

end Erdos1052RadicalBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1_H2_R1.H2 := by
  intro n hn
  exact Erdos1052RadicalBound.radical_bound hn
