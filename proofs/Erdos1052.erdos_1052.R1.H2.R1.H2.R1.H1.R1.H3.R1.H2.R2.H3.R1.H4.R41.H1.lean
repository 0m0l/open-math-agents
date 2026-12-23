import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41

/-! The exact odd prime powers are distinct terms of the progression 7, 13, 19, ….
Their contribution to the unitary divisor product is bounded by the initial segment
of the same length. -/

namespace FreiBound

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

def weight (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => weight (6 * k + 7) * bound k

lemma weight_nonneg (q : ℕ) : 0 ≤ weight q := by
  unfold weight
  positivity

lemma weight_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ weight q := by
  unfold weight
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  linarith

lemma weight_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : weight q ≤ weight p := by
  have hq := hp.trans_le hpq
  unfold weight
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)]
  have h : (p : ℚ) ≤ q := by exact_mod_cast hpq
  nlinarith

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => decide
  | succ k ih => exact mul_nonneg (weight_nonneg _) ih

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_left (bound_nonneg k) (weight_ge_one (by omega))

lemma prod_bound (s : Finset ℕ) :
    ∏ j ∈ s, weight (6 * j + 7) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => (hlt a h).false
    have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
    have hc : s.card ≤ a := by simpa using Finset.card_le_card hsub
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, bound]
    exact mul_le_mul (weight_anti (by omega) (by omega)) ih
      (Finset.prod_nonneg fun _ _ => weight_nonneg _) (weight_nonneg _)

lemma small_bound : weight 4 * bound 10 < 2 := by decide +kernel

lemma large_bound : weight 1024 * bound 49 < 2 := by decide +kernel

lemma power_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ p ^ n.factorization p + 1 := by
    intro h
    apply h3
    exact odd_prime_dvd (by decide) (by decide) (h.trans
      (ufactor_dvd hn (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  omega

lemma weight_prod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, weight (p ^ n.factorization p) = 2 := by
  have htop : ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (n : ℚ) := by exact_mod_cast prod_eq_two_mul hn
  have hbot : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  simp only [weight, Finset.prod_div_distrib, htop, hbot]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp

lemma odd_prod_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p)) ≤
      bound (padicValNat 2 n + 1) := by
  let s := n.primeFactors.erase 2
  let idx := fun p : ℕ => (p ^ n.factorization p - 7) / 6
  have rep : ∀ p ∈ s, 6 * idx p + 7 = p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpn
    have he := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have hgt := Nat.one_lt_pow he.ne' hpr.one_lt
    have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hp2).pow
    have hm := power_mod hn h3 hpn
    obtain ⟨b, hb⟩ := hodd
    dsimp [idx]
    omega
  have hinj : Set.InjOn idx s := by
    intro p hp r hr h
    have eqpow : p ^ n.factorization p = r ^ n.factorization r := by
      rw [← rep p hp, ← rep r hr, h]
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    exact (hpp.pow_inj' hrp (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hp).2)
      (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hr).2) eqpow).1
  have hcard : s.card ≤ padicValNat 2 n + 1 := by
    have hs : s = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [s, and_comm]
    rw [hs]
    exact card_odd_primeFactors_le hn
  calc
    (∏ p ∈ s, weight (p ^ n.factorization p)) =
        ∏ j ∈ s.image idx, weight (6 * j + 7) := by
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun p hp => congrArg weight (rep p hp).symm
    _ ≤ bound (s.image idx).card := prod_bound _
    _ ≤ bound (padicValNat 2 n + 1) := by
      rw [Finset.card_image_of_injOn hinj]
      exact bound_mono hcard

-- Below 10 there are at most ten odd factors. From 10 through 48 there are
-- at most 49, and the power of two contributes at most the weight of 1024.
lemma large_exponent {a : ℕ} (ha : 0 < a) (hev : Even a)
    (h : 2 ≤ weight (2 ^ a) * bound (a + 1)) : 50 ≤ a := by
  obtain ⟨k, hk⟩ := hev
  by_contra! hsmall
  by_cases hten : a < 10
  · have hp : 2 ^ 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact small_bound.not_ge (h.trans (mul_le_mul (weight_anti (by decide) hp)
      (bound_mono (by omega)) (bound_nonneg _) (weight_nonneg _)))
  · have hp : 2 ^ 10 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact large_bound.not_ge (h.trans (mul_le_mul (weight_anti (by decide) hp)
      (bound_mono (by omega)) (bound_nonneg _) (weight_nonneg _)))

end FreiBound

open FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41.H1 := by
  intro n hn h3
  have hodd := odd_prod_bound hn h3
  have htwo : 2 ∈ n.primeFactors := by
    by_contra hmiss
    have hzero : padicValNat 2 n = 0 := by
      rw [← Nat.factorization_def n Nat.prime_two]
      exact Finsupp.notMem_support_iff.mp hmiss
    rw [Finset.erase_eq_of_notMem hmiss, weight_prod hn, hzero] at hodd
    exact (show bound (0 + 1) < 2 by decide +kernel).not_ge hodd
  have hpos : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors htwo)
  have hev : Even (padicValNat 2 n) := by
    by_contra h
    have hdiv := (Nat.not_even_iff_odd.mp h).nat_add_dvd_pow_add_pow 2 1
    simp only [one_pow] at hdiv
    have hm := power_mod hn h3 htwo
    rw [Nat.factorization_def n Nat.prime_two] at hm
    omega
  refine ⟨hev, large_exponent hpos hev ?_, fun p hp _ => power_mod hn h3 hp⟩
  calc
    (2 : ℚ) = weight (2 ^ padicValNat 2 n) *
        ∏ p ∈ n.primeFactors.erase 2, weight (p ^ n.factorization p) := by
      rw [← Nat.factorization_def n Nat.prime_two]
      exact (weight_prod hn).symm.trans
        (n.primeFactors.mul_prod_erase (fun p => weight (p ^ n.factorization p)) htwo).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hodd (weight_nonneg _)
