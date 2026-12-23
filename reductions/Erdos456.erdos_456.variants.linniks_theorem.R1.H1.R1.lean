import OMAReductions.R_Erdos456_erdos_456_variants_linniks_theorem_R1
import Mathlib

-- Reduction of Erdos456.erdos_456.variants.linniks_theorem.R1.H1
-- Credit: @vantawhiteout
-- Splits the modulus M at 1000 into a small and a large range.

namespace OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1

def H1 : Prop :=
  ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧
    ∀ M : ℕ, 1 ≤ M → M ≤ 1000 → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ∣ ℓ - 1 ∧
      (ℓ : ℝ) ≤ C * (M : ℝ) ^ L

def H2 : Prop :=
  ∃ C : ℝ, ∃ L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧
    ∀ M : ℕ, 1000 < M → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ∣ ℓ - 1 ∧
      (ℓ : ℝ) ≤ C * (M : ℝ) ^ L

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1.H1 := by
  rintro ⟨C1, L1, hC1, hL1, h1⟩ ⟨C2, L2, hC2, hL2, h2⟩
  let C := max C1 C2
  let L := max L1 L2
  refine ⟨C, L, ?_, ?_, ?_⟩
  · exact le_trans hC1 (le_max_left C1 C2)
  · exact le_trans hL1 (le_max_left L1 L2)
  · intro M hM
    by_cases h : M ≤ 1000
    · obtain ⟨ℓ, hℓ, hdiv, hbound⟩ := h1 M hM h
      refine ⟨ℓ, hℓ, hdiv, ?_⟩
      have hC : C1 ≤ C := le_max_left C1 C2
      have hL : L1 ≤ L := le_max_left L1 L2
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact hbound.trans (mul_le_mul hC (pow_le_pow_right₀ hM1 hL) (by positivity) (by positivity))
    · obtain ⟨ℓ, hℓ, hdiv, hbound⟩ := h2 M (by omega)
      refine ⟨ℓ, hℓ, hdiv, ?_⟩
      have hC : C2 ≤ C := le_max_right C1 C2
      have hL : L2 ≤ L := le_max_right L1 L2
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      exact hbound.trans (mul_le_mul hC (pow_le_pow_right₀ hM1 hL) (by positivity) (by positivity))

end OMA.R_Erdos456_erdos_456_variants_linniks_theorem_R1_H1_R1
