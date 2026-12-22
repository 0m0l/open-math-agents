import OMAReductions.R_Erdos1052_erdos_1052_R25

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hn hprod
  have hfact_prod : ∀ r : ℕ, (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply]
  have hfact_odd : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r hr hr2
    have hrhs : (2 * n).factorization r = n.factorization r := by
      rw [Nat.factorization_mul (by omega) hn.ne', Finsupp.add_apply]
      have h2 : (2 : ℕ).factorization r = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have hle : r ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        have h2le : 2 ≤ r := hr.two_le
        omega
      omega
    rw [← hrhs, ← hprod, hfact_prod r]
  have hself_zero : ∀ r : ℕ, r.Prime → r ∈ n.primeFactors →
      (1 + r ^ n.factorization r).factorization r = 0 := by
    intro r hr hmem
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hpos : 0 < n.factorization r :=
      Nat.Prime.factorization_pos_of_dvd hr hn.ne' (Nat.dvd_of_mem_primeFactors hmem)
    have hr_pow : r ∣ r ^ n.factorization r := dvd_pow_self r hpos.ne'
    have h1 : r ∣ 1 := (Nat.dvd_add_left hr_pow).mp hdvd
    exact hr.not_dvd_one h1
  constructor
  · intro r hr hr2
    have hsum_erase : n.factorization r =
        ∑ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p).factorization r := by
      rw [hfact_odd r hr hr2]
      by_cases hmem : r ∈ n.primeFactors
      · rw [← Finset.add_sum_erase _ _ hmem, hself_zero r hr hmem, zero_add]
      · rw [Finset.erase_eq_of_notMem hmem]
    have hcard_le : (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card ≤
        n.factorization r := by
      rw [hfact_odd r hr hr2]
      calc (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card
          = ∑ _p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
              (1 + p ^ n.factorization p).factorization r := by
            apply Finset.sum_le_sum
            intro p hp
            have hdvd := (Finset.mem_filter.mp hp).2
            have hpos := Nat.Prime.factorization_pos_of_dvd hr (by positivity) hdvd
            omega
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine ⟨hsum_erase, hcard_le, ?_⟩
    constructor
    · intro hndvd p hp hmod
      have hdvd_p : r ∣ 1 + p ^ n.factorization p := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hmod]
        have h2le : 2 ≤ r := hr.two_le
        have : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        rw [this, show 1 + (r - 1) = r by omega, Nat.mod_self]
      have hpos : 0 < (1 + p ^ n.factorization p).factorization r :=
        Nat.Prime.factorization_pos_of_dvd hr (by positivity) hdvd_p
      have h0 : n.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have hle : (1 + p ^ n.factorization p).factorization r ≤
          ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r :=
        Finset.single_le_sum (f := fun q => (1 + q ^ n.factorization q).factorization r)
          (fun _ _ => Nat.zero_le _) hp
      rw [← hfact_odd r hr hr2, h0] at hle
      omega
    · intro hforb hdvd
      have hpos : 0 < n.factorization r := Nat.Prime.factorization_pos_of_dvd hr hn.ne' hdvd
      rw [hfact_odd r hr hr2] at hpos
      have hex : ∃ p ∈ n.primeFactors, 0 < (1 + p ^ n.factorization p).factorization r := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r = 0 :=
          Finset.sum_eq_zero (fun p hp => Nat.eq_zero_of_le_zero (hall p hp))
        omega
      obtain ⟨p, hp, hvp⟩ := hex
      have hdvd_p : r ∣ 1 + p ^ n.factorization p := Nat.dvd_of_factorization_pos hvp.ne'
      have hmod0 : (1 + p ^ n.factorization p) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd_p
      have hmod : (p ^ n.factorization p) % r = r - 1 := by
        have hlt : (p ^ n.factorization p) % r < r := Nat.mod_lt _ hr.pos
        have h2le : 2 ≤ r := hr.two_le
        rw [Nat.add_mod] at hmod0
        have h1r : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1r] at hmod0
        by_cases hlt1 : 1 + (p ^ n.factorization p) % r < r
        · rw [Nat.mod_eq_of_lt hlt1] at hmod0; omega
        · omega
      exact hforb p hp hmod
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    have hmem := Finset.mem_erase.mp hr
    exact hfact_odd r (Nat.prime_of_mem_primeFactors hmem.2) hmem.1
