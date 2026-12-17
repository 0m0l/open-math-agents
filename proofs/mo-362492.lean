import OMAStatements.S_mo_362492
import Mathlib

namespace OMA.P362492

theorem not_dvd_factor (n p : ℕ) (hp : p.Prime) : ¬ p ∣ OMA.S_mo_362492.factor n p := by
  intro h
  unfold OMA.S_mo_362492.factor at h
  rw [Finset.sum_range_succ'] at h
  have h1 : p ∣ ∑ i ∈ Finset.range (n.factorization p), p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  have h2 := (Nat.dvd_add_right h1).mp h
  simp at h2
  exact hp.one_lt.ne' h2

end OMA.P362492

theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by
  intro n _ hperf
  classical
  have hn0 : 0 < n := hperf.2
  have hσ : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).1 hperf
  have hprod : ∏ p ∈ n.primeFactors, OMA.S_mo_362492.factor n p = 2 * n := by
    rw [← hσ, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn0.ne',
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    rfl
  have hmem : n.primeFactors.card ∈ OMA.S_mo_362492.feasibleSizes n :=
    ⟨n.primeFactors, subset_refl _, rfl, by
      rw [hprod]; exact Dvd.dvd.mul_left (Nat.prod_primeFactors_dvd n) 2⟩
  have hex : ∃ k, k ∈ OMA.S_mo_362492.feasibleSizes n := ⟨_, hmem⟩
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hσ
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩, ?_,
    Nat.find_min' hex hmem⟩
  obtain ⟨S, hS, hcard, hdvd⟩ := Nat.find_spec hex
  by_contra hlt
  push Not at hlt
  interval_cases h : Nat.find hex
  · rw [Finset.card_eq_zero] at hcard
    subst hcard
    rw [Finset.prod_empty, Nat.dvd_one] at hdvd
    obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd hn1
    have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, hn0.ne'⟩
    have : q ∣ OMA.S_mo_362492.radical n := Finset.dvd_prod_of_mem _ hqm
    rw [hdvd] at this
    exact hq.1.one_lt.ne' (Nat.dvd_one.mp this)
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.prod_singleton] at hdvd
    have hpm : p ∈ n.primeFactors := hS (Finset.mem_singleton_self p)
    have : p ∣ OMA.S_mo_362492.radical n := Finset.dvd_prod_of_mem _ hpm
    exact OMA.P362492.not_dvd_factor n p (Nat.prime_of_mem_primeFactors hpm) (this.trans hdvd)
