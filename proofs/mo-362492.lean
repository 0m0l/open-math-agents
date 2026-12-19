import OMAStatements.S_mo_362492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by
  intro n _ hperf
  have hn0 : 0 < n := hperf.2
  have hsum : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).1 hperf
  have hprod : ∏ p ∈ n.primeFactors, OMA.S_mo_362492.factor n p = 2 * n := by
    rw [← hsum, Nat.sum_divisors hn0.ne']
    rfl
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h := hperf.1
    simp at h
  have hfull : n.primeFactors.card ∈ OMA.S_mo_362492.feasibleSizes n := by
    refine ⟨n.primeFactors, subset_rfl, rfl, ?_⟩
    rw [hprod]
    exact (Nat.prod_primeFactors_dvd n).trans (Dvd.intro_left 2 rfl)
  have hne : (OMA.S_mo_362492.feasibleSizes n).Nonempty := ⟨_, hfull⟩
  refine ⟨sInf (OMA.S_mo_362492.feasibleSizes n),
    ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩, ?_, Nat.sInf_le hfull⟩
  obtain ⟨S, hS, hcard, hdvd⟩ := Nat.sInf_mem hne
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, hn0.ne'⟩
  have hqrad : q ∣ OMA.S_mo_362492.radical n := Finset.dvd_prod_of_mem _ hqmem
  by_contra hlt
  have hc : S.card = 0 ∨ S.card = 1 := by omega
  rcases hc with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    rw [Finset.prod_empty] at hdvd
    exact hq.one_lt.ne' (Nat.dvd_one.1 (hqrad.trans hdvd))
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    have hpmem : p ∈ n.primeFactors := hS (Finset.mem_singleton_self p)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    rw [Finset.prod_singleton] at hdvd
    have hpd : p ∣ OMA.S_mo_362492.factor n p :=
      (Finset.dvd_prod_of_mem _ hpmem).trans hdvd
    unfold OMA.S_mo_362492.factor at hpd
    rw [Finset.sum_range_succ'] at hpd
    have hfirst : p ∣ ∑ i ∈ Finset.range (n.factorization p), p ^ (i + 1) :=
      Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
    have hlast : p ∣ p ^ 0 := (Nat.dvd_add_right hfirst).1 hpd
    rw [pow_zero] at hlast
    exact hp.one_lt.ne' (Nat.dvd_one.1 hlast)
