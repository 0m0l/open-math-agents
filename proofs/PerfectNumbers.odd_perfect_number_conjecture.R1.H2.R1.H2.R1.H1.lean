import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1

namespace OMA.OPN7

open ArithmeticFunction Finset

lemma sigma_bound (n : ℕ) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton, prod_singleton,
      sigma_one_apply_prime_pow hp]
    obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have := geom_sum_mul_add c (k + 1)
    simp [pow_succ] at *
    omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, hab.primeFactors_mul,
      prod_union hab.disjoint_primeFactors, prod_union hab.disjoint_primeFactors]
    nlinarith [Nat.mul_le_mul iha ihb]

lemma six (s : Finset ℕ) : (∀ p ∈ s, 5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0) →
    (∏ j ∈ range s.card, (3 * j + 4 - j % 2)) * ∏ p ∈ s, p ≤
      (∏ j ∈ range s.card, (3 * j + 5 - j % 2)) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro hs
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' := fun p hp => hs p (mem_insert_of_mem hp)
    have ha3 := hs a (mem_insert_self a s)
    have hcard : s.card ≤ a / 3 - 1 := by
      simpa using card_le_card_of_injOn (fun x => x / 3 - 1) (t := range (a / 3 - 1))
        (fun x hx => by have := hs' x hx; have := ha x hx; simp; omega)
        (fun x hx y hy h => by have := hs' x hx; have := hs' y hy; simp at h; omega)
    have hstep : (3 * s.card + 4 - s.card % 2) * a ≤ (3 * s.card + 5 - s.card % 2) * (a - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : 3 * s.card + 4 - s.card % 2 ≤ d := by omega
      have : 3 * s.card + 5 - s.card % 2 = 3 * s.card + 4 - s.card % 2 + 1 := by omega
      nlinarith
    rw [card_insert_of_notMem hans, prod_range_succ, prod_range_succ,
      prod_insert hans, prod_insert hans]
    nlinarith [Nat.mul_le_mul (ih hs') hstep]

end OMA.OPN7

open Finset in
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hperf hodd hc hmin
  simp at hmin
  have hbound := OMA.OPN7.sigma_bound n
  rw [ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf] at hbound
  have hkey : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, p :=
    Nat.le_of_mul_le_mul_left (by linarith) hperf.2
  have hb := OMA.OPN7.six n.primeFactors fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd hpd
    have := Nat.minFac_le_of_dvd hpp.two_le hpd
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := Nat.minFac_le_of_dvd (by norm_num) ((Nat.dvd_of_mod_eq_zero h).trans hpd)
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have : 2 * ∏ j ∈ range 6, (3 * j + 4 - j % 2) ≤ ∏ j ∈ range 6, (3 * j + 5 - j % 2) := hc ▸
    Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_le_mul_left (∏ j ∈ range #n.primeFactors, (3 * j + 4 - j % 2)) hkey]) hQ
  simp [prod_range_succ] at this
