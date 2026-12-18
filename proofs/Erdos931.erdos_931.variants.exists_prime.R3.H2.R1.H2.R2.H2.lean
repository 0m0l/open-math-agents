import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R2
import Mathlib.NumberTheory.Bertrand

-- Step Erdos931.erdos_931.variants.exists_prime.R3.H2.R1.H2.R2.H2
-- Credit: @derek1403

theorem OMA.solution :
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H2_R2.H2 := by
  intro k₁ k₂ n₁ n₂ _ _ _ hlim _ _ hsm₁ hsm₂ hfar hnoprime _
  exfalso
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n₁ (by omega)
  by_cases h1 : p ≤ n₁ + k₁
  · have hi : p - n₁ ∈ Finset.Icc 1 k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hlt := hsm₁ (p - n₁) hi p hp (by rw [Nat.add_sub_cancel' (by omega)])
    omega
  · by_cases h2 : p ≤ n₂
    · exact hnoprime p (by omega) h2 hp
    · have hj : p - n₂ ∈ Finset.Icc 1 k₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hlt := hsm₂ (p - n₂) hj p hp (by rw [Nat.add_sub_cancel' (by omega)])
      omega
