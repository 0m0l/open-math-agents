import OMAReductions.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1

/-!
Split tail 16 ≤ k at k = 316.
-/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1

open Erdos1056

def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 316 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b), AllModProdEqualsOne p b

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 316
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos1056_erdos_1056_R1_H3_R1_H2_R1_H3_R1_H2_R1
