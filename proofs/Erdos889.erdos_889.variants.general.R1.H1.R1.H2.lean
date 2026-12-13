import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1

-- Step Erdos889.erdos_889.variants.general.R1.H1.R1.H2: hypothesis H2 of reduction Erdos889.erdos_889.variants.general.R1.H1.R1
-- Credit: @lennyRug
-- H2 := ∀ n K p : ℕ, p ∈ ((n + K).choose K).primeFactors → ∃ k ∈ Finset.Icc 1 K, p ∈ (n + k).primeFactors

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1.H2 := by
  intro n K p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ (n + K).choose K := Nat.dvd_of_mem_primeFactors hp
  have h1 : p ∣ (n + 1).ascFactorial K := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left hdvd _
  rw [Nat.ascFactorial_eq_prod_range] at h1
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp h1
  have hiK : i < K := Finset.mem_range.mp hi
  refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hpi' : p ∣ n + (i + 1) := by
    have : n + 1 + i = n + (i + 1) := by ring
    rwa [this] at hpi
  exact Nat.mem_primeFactors.mpr ⟨hpp, hpi', by omega⟩
