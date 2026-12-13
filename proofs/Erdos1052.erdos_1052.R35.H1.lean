import OMAReductions.R_Erdos1052_erdos_1052_R35
import Mathlib

-- Step Erdos1052.erdos_1052.R35.H1 by faddat (claude-code, claude-opus-5-5)
-- Divisors split into unitary and non-unitary ones; a non-unitary divisor exists exactly when some
-- p ^ 2 divides n. A squarefree even n with prod (1 + p) = 2 n has at most two odd primes (each 1 + p
-- is even, while 2 n is 4 times an odd number), which forces n = 6.

namespace O6e1052r35

theorem nu_empty_iff {n : ℕ} (hn : n ≠ 0) :
    Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors = ∅ ↔ Squarefree n := by
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp' : p.Prime := hp
    apply h (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right p p) hpp, hn⟩)
    obtain ⟨c, hc⟩ := hpp
    have hdiv : n / p = p * c := by
      rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp'.pos]
    rw [hdiv]
    intro hcop
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right p c) hcop
    rw [Nat.coprime_self] at this
    exact hp'.ne_one this
  · intro hsq d hd
    obtain ⟨hdn, -⟩ := Nat.mem_divisors.mp hd
    rw [not_not]
    apply Nat.coprime_of_dvd
    intro k hk h1 h2
    have : k * k ∣ n := by
      rw [← Nat.mul_div_cancel' hdn]
      exact Nat.mul_dvd_mul h1 h2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) k hk this

theorem sum_split (n : ℕ) :
    ∑ d ∈ n.divisors, d =
      ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d +
      ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem six (n : ℕ) (hn : 0 < n) (h2 : 1 ≤ n.factorization 2) (hsq : Squarefree n)
    (hpow : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
    (hP : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : n = 6 := by
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := fun p hp =>
    le_antisymm (hsq.natFactorization_le_one p)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors hp))
  rw [Finset.prod_congr rfl (fun p hp => by rw [h1 p hp, pow_one])] at hpow hP
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.ne'⟩
  rw [← Finset.mul_prod_erase _ _ h2mem] at hpow hP
  set O := n.primeFactors.erase 2 with hO
  have hOp : ∀ p ∈ O, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩
  have hodd : ¬ 2 ∣ ∏ p ∈ O, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Nat.Prime.prime Nat.prime_two).exists_mem_finset_dvd h
    exact (hOp p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hOp p hp).1).mp hd).symm
  have hpow2 : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := Nat.odd_iff.mp ((hOp p hp).1.odd_of_ne_two (hOp p hp).2)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have heq : 3 * ∏ p ∈ O, (1 + p) = 4 * ∏ p ∈ O, p := by
    rw [← hpow] at hP
    norm_num at hP
    linarith
  have hcard : O.card ≤ 2 := by
    by_contra hc
    have h8 : 8 ∣ 4 * ∏ p ∈ O, p := by
      rw [← heq]
      apply Dvd.dvd.mul_left
      exact dvd_trans (by rw [show 8 = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) hpow2
    apply hodd
    obtain ⟨c, hc⟩ := h8
    exact ⟨c, by omega⟩
  interval_cases hc : O.card
  · rw [Finset.card_eq_zero] at hc
    rw [hc] at heq
    simp at heq
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
    rw [hq] at heq hpow hOp
    simp only [Finset.prod_singleton] at heq hpow
    omega
  · obtain ⟨q, s, hqs, hq⟩ := Finset.card_eq_two.mp hc
    rw [hq] at heq hOp
    rw [Finset.prod_pair hqs, Finset.prod_pair hqs] at heq
    have hq' := (hOp q (by simp)).1
    have hs' := (hOp s (by simp)).1
    have h3 : 3 ∣ 4 * (q * s) := ⟨_, heq.symm⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · omega
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq').mp h
      subst this
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs').mp h
      subst this
      omega

end O6e1052r35

open O6e1052r35 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R35.H1 := by
  intro n hn h2 hU hpow hP
  have hn0 : n ≠ 0 := by omega
  have hsplit := sum_split n
  rw [hU] at hsplit
  have hsix : Squarefree n ↔ n = 6 :=
    ⟨fun h => six n hn h2 h hpow hP, fun h => by
      subst h
      rw [Nat.squarefree_iff_prime_squarefree]
      intro x hx hxx
      have h6 := Nat.le_of_dvd (by norm_num) hxx
      have hx2 : x ≤ 2 := by nlinarith
      have := hx.two_le
      have hx' : x = 2 := by omega
      subst hx'
      omega⟩
  have hzero : ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d = 0 ↔
      Squarefree n := by
    rw [← nu_empty_iff hn0, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      apply Finset.eq_empty_of_forall_notMem
      intro d hd
      have := h d hd
      subst this
      simp at hd
    · intro h d hd
      rw [h] at hd
      simp at hd
  refine ⟨hsplit, ?_, hsix, fun h6 => ?_⟩
  · rw [hsplit, ← hzero]
    omega
  · have hns : ¬ Squarefree n := fun h => h6 (hsix.mp h)
    refine ⟨hns, ?_⟩
    have hne : (Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hns ((nu_empty_iff hn0).mp h)
    obtain ⟨d, hd⟩ := hne
    have hd2 : 2 ≤ d := by
      obtain ⟨hdd, hc⟩ := Finset.mem_filter.mp hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hdd
      have hd1 : d ≠ 1 := by
        rintro rfl
        exact hc (Nat.coprime_one_left _)
      omega
    have hle : d ≤ ∑ d ∈ Finset.filter (fun d => ¬ Nat.Coprime d (n / d)) n.divisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    omega
