import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1

-- Step Erdos672.erdos_672.R1.H2.R1.H2: hypothesis H2 of reduction Erdos672.erdos_672.R1.H2.R1
-- Credit: @oskarfreye
-- H2 := ∀ m p : ℕ, m ≠ 0 →     (∀ r ∈ m.primeFactors, p ∣ m.factorization r) →     ∃ b : ℕ, m = b ^ p

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1.H2 := by
  intro m p hm hdiv
  refine ⟨∏ r ∈ m.primeFactors, r ^ (m.factorization r / p), ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hm).trans (Finset.prod_congr rfl ?_)
  intro r hr
  rw [← pow_mul, Nat.div_mul_cancel (hdiv r hr)]
