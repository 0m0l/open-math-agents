import OMAReductions.R_oeis_a067319_R1

-- Credit: @GearoidDC
-- Conditional classification from OEIS A067319 (Dean Hickerson).
-- Euler's product bounds n once its prime support is contained in {2,3,5}.
private theorem smallInput (n : ℕ) (hn : 0 < n) (ht : n.totient ≤ 4) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
  have hs : n.primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hl := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime h] at hl
    have hb : p ≤ 5 := by omega
    have hne : p ≠ 4 := by rintro rfl; norm_num at h
    have := h.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have ratio : ∀ s ∈ ({2,3,5} : Finset ℕ).powerset,
      4 * (∏ p ∈ s, p) ≤ 15 * ∏ p ∈ s, (p - 1) := by decide +kernel
  have h := ratio _ (Finset.mem_powerset.mpr hs)
  have hp : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    exact Finset.prod_pos fun p hmem => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hmem).one_lt
  have hb : n ≤ 15 := by
    apply le_of_mul_le_mul_right _ hp
    rw [← Nat.totient_mul_prod_primeFactors]
    exact le_trans (Nat.mul_le_mul_right _ ht) h
  interval_cases n <;> first | omega | revert ht; decide +kernel

theorem OMA.solution : OMA.R_oeis_a067319_R1.H1 := by
  intro hf n hn
  obtain ⟨hn, h⟩ := hn
  apply smallInput n hn
  by_contra! ht
  obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (by omega : 1 < n.totient) (by omega) h
  rw [hk, ← pow_mul] at h
  have hk3 : 3 ≤ k := by
    by_contra! hh
    interval_cases k <;> norm_num at hk <;> omega
  have he : 16 < k * 2 ^ k := by
    have hl : 2 ^ 3 ≤ (2:ℕ) ^ k := Nat.pow_le_pow_right (by decide) hk3
    exact lt_of_lt_of_le (by decide : 16 < 3 * 2 ^ 3) (Nat.mul_le_mul hk3 hl)
  obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) h
  rw [hj] at h
  have hj4 := Nat.pow_le_pow_right (by decide : 0 < 2) (hf j h)
  omega
