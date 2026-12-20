import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2
import Mathlib

open scoped BigOperators

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H1_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 19 ≤ p → p = 19 → ∀ r : ℕ, ((Finset.range (p ^ r)).filter (fun q : ℕ => q.centralBinom.factorization p < q.factorization p)).card ≤ 2 * (p - 1) ^ r
def H2 : Prop := ∀ p : ℕ, p.Prime → 19 ≤ p → p ≠ 19 → ∀ r : ℕ, ((Finset.range (p ^ r)).filter (fun q : ℕ => q.centralBinom.factorization p < q.factorization p)).card ≤ 2 * (p - 1) ^ r
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2.H1 := by
  intro hA hB p
  intro h1
  intro h2
  by_cases h : p = 19
  · exact hA p h1 h2 h
  · exact hB p h1 h2 h
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2_H1_R1
