import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1
import Mathlib

/-! Split at the least positive k. -/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k = 1 → (Erdos138.monoAP_guarantee_set 2 k).Nonempty ∧ 1 ≤ Erdos138.W k
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 1 → (Erdos138.monoAP_guarantee_set 2 k).Nonempty ∧ 1 ≤ Erdos138.W k
theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1.H1 := by
  intro hA hB k hk
  by_cases h : k = 1
  · exact hA k hk h
  · exact hB k hk h
end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H1_R1
