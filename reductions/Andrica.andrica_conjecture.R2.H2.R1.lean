import OMAReductions.R_Andrica_andrica_conjecture_R2

-- Reduction Andrica.andrica_conjecture.R2.H2.R1 of step Andrica.andrica_conjecture.R2.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic Gap Reduction of Andrica's Conjecture (`Andrica`)

Eliminates `ℝ` and `Real.sqrt` from the open tail `OMA.R_Andrica_andrica_conjecture_R2.H2`,
reducing `Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1` for `50 ≤ n`
equivalently to the pure natural-number quadratic inequality
`((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime`.
-/

namespace OMA.R_Andrica_andrica_conjecture_R2_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 50 ≤ n →
    ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime) →
  (∀ n : ℕ, 50 ≤ n →
    Real.sqrt ((n + 1).nth Nat.Prime) - Real.sqrt (n.nth Nat.Prime) < 1)

def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n →
    ((n + 1).nth Nat.Prime - n.nth Nat.Prime - 1) ^ 2 < 4 * n.nth Nat.Prime

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Andrica_andrica_conjecture_R2_H2_R1
