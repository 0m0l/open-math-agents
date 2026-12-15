import OMAReductions.R_Erdos1052_erdos_1052_R17

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R17.H1 := by
  intro n hn hv2 hprod hpfprod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.ne'⟩
  have hSodd_ne : (n.primeFactors.erase 2).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpf_eq : n.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        by_contra hp2
        have : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
        rw [hempty] at this
        exact Finset.notMem_empty p this
      · rintro rfl; exact h2mem
    rw [hpf_eq, Finset.prod_singleton] at hprod hpfprod
    have h2n : 2 * n = 2 * 2 ^ n.factorization 2 := congrArg (2 * ·) hpfprod.symm
    rw [h2n] at hprod
    have hpow_ge : 2 ≤ 2 ^ n.factorization 2 := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hv2
      simpa using this
    omega
  let p_max : ℕ := (n.primeFactors.erase 2).max' hSodd_ne
  have hpmax_mem : p_max ∈ n.primeFactors.erase 2 := Finset.max'_mem _ hSodd_ne
  have hpmax_ne2 : p_max ≠ 2 := (Finset.mem_erase.mp hpmax_mem).1
  have hpmax_pf : p_max ∈ n.primeFactors := (Finset.mem_erase.mp hpmax_mem).2
  have hpmax_prime : p_max.Prime := Nat.prime_of_mem_primeFactors hpmax_pf
  have hpmax_ge3 : 3 ≤ p_max := by
    have := hpmax_prime.two_le; omega
  have hpmax_top : ∀ r ∈ n.primeFactors, r ≤ p_max := by
    intro r hr
    by_cases hr2 : r = 2
    · omega
    · exact Finset.le_max' _ r (Finset.mem_erase.mpr ⟨hr2, hr⟩)
  have hapex : p_max ∣ 1 + 2 ^ n.factorization 2 ∨
      ∃ q ∈ n.primeFactors.erase 2,
        q < p_max ∧ 2 ≤ n.factorization q ∧ 2 * p_max ∣ 1 + q ^ n.factorization q := by
    have hdvd_2n : p_max ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpmax_pf) 2
    rw [← hprod] at hdvd_2n
    obtain ⟨q, hq_pf, hq_dvd⟩ := hpmax_prime.prime.dvd_finset_prod_iff _ |>.mp hdvd_2n
    by_cases hq2 : q = 2
    · subst hq2; exact Or.inl hq_dvd
    · right
      have hq_odd_mem : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hq_pf⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
      have hq_ne_pmax : q ≠ p_max := by
        intro heq
        have hvq_pos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_prime hn.ne' (Nat.dvd_of_mem_primeFactors hq_pf)
        have hq_pow : q ∣ q ^ n.factorization q := dvd_pow_self q hvq_pos.ne'
        rw [← heq] at hq_dvd
        have h1 : q ∣ 1 := (Nat.dvd_add_left hq_pow).mp hq_dvd
        exact hq_prime.not_dvd_one h1
      have hq_lt : q < p_max := lt_of_le_of_ne (hpmax_top q hq_pf) hq_ne_pmax
      have h2_dvd : 2 ∣ 1 + q ^ n.factorization q := by
        have hodd_pow : Odd (q ^ n.factorization q) := hq_odd.pow
        obtain ⟨k, hk⟩ := hodd_pow
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 p_max :=
        Nat.coprime_two_left.mpr (hpmax_prime.odd_of_ne_two hpmax_ne2)
      have h2p_dvd : 2 * p_max ∣ 1 + q ^ n.factorization q := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
      have hvq_ge2 : 2 ≤ n.factorization q := by
        have hvq_pos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_prime hn.ne' (Nat.dvd_of_mem_primeFactors hq_pf)
        by_contra hlt
        have hv1 : n.factorization q = 1 := by omega
        rw [hv1, pow_one] at h2p_dvd
        have hle : 2 * p_max ≤ 1 + q := Nat.le_of_dvd (by omega) h2p_dvd
        omega
      exact ⟨q, hq_odd_mem, hq_lt, hvq_ge2, h2p_dvd⟩
  refine ⟨⟨p_max, hpmax_mem, hpmax_ge3, hpmax_top, hapex⟩, ?_, ?_⟩
  · intro r hr
    have hr_le := hpmax_top r hr
    rcases hapex with hdvd2 | ⟨q, hq_mem, _, hvq2, h2p_dvd⟩
    · left
      have hle := Nat.le_of_dvd (by positivity) hdvd2
      omega
    · right
      have hle := Nat.le_of_dvd (by positivity) h2p_dvd
      exact ⟨q, hq_mem, hvq2, by omega⟩
  · intro hsqf
    have hpmax_le : p_max ≤ 1 + 2 ^ n.factorization 2 := by
      rcases hapex with hdvd2 | ⟨q, hq_mem, _, hvq2, _⟩
      · exact Nat.le_of_dvd (by positivity) hdvd2
      · have := hsqf q hq_mem; omega
    have hsplit : n = 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, q := by
      conv_lhs => rw [← hpfprod, ← Finset.mul_prod_erase _ _ h2mem]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      rw [hsqf q hq, pow_one]
    have hsub : n.primeFactors.erase 2 ⊆ Finset.Icc 1 (1 + 2 ^ n.factorization 2) := by
      intro q hq
      rw [Finset.mem_Icc]
      have hq_pf := (Finset.mem_erase.mp hq).2
      have hq_prime := Nat.prime_of_mem_primeFactors hq_pf
      exact ⟨by have := hq_prime.two_le; omega, le_trans (hpmax_top q hq_pf) hpmax_le⟩
    have hprod_le : ∏ q ∈ n.primeFactors.erase 2, q ≤ (1 + 2 ^ n.factorization 2).factorial := by
      have h1 : ∏ q ∈ n.primeFactors.erase 2, q ≤
          ∏ m ∈ Finset.Icc 1 (1 + 2 ^ n.factorization 2), m :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun m hm _ => (Finset.mem_Icc.mp hm).1)
      have hfac : ∀ M : ℕ, ∏ m ∈ Finset.Icc 1 M, m = M.factorial := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      rw [hfac] at h1
      exact h1
    conv_lhs => rw [hsplit]
    exact Nat.mul_le_mul_left _ hprod_le
