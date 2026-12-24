import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R3

open Finset Nat in
theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_factorial_R3.H2 := by
  intro x L hx h
  set e : ℕ → ℕ := fun p => if p ≤ L then 1 else 2 with he
  have hsq : (∏ p ∈ x.primeFactors, p) ^ 2 =
      (∏ p ∈ x.primeFactors, p ^ e p) * ∏ p ∈ x.primeFactors, p ^ (2 - e p) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]; congr 1; simp only [he]; split_ifs <;> rfl
  have hd1 : (∏ p ∈ x.primeFactors, p ^ e p) ∣ x := by
    conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hx.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    simp only [he]; split_ifs with hl
    · exact (hpp.dvd_iff_one_le_factorization hx.ne').mp hpd
    · exact (hpp.pow_dvd_iff_le_factorization hx.ne').mp (h p hp (by omega))
  have hd2 : (∏ p ∈ x.primeFactors, p ^ (2 - e p)) ∣ primorial L := by
    have : (∏ p ∈ x.primeFactors, p ^ (2 - e p)) =
        ∏ p ∈ x.primeFactors.filter (· ≤ L), p := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [he]; split_ifs <;> simp
    rw [this]; unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
  rw [hsq]
  exact Nat.mul_le_mul (Nat.le_of_dvd hx hd1) (Nat.le_of_dvd (primorial_pos L) hd2)
