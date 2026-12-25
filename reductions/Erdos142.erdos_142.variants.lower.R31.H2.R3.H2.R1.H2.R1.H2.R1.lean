import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1_H2_R1

open Erdos142 Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 →
    Summable (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 →
    Summable (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R3_H2_R1_H2_R1_H2_R1
