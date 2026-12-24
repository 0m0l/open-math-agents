import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Range split of the finite Wieferich exclusion leaf `H3` on `(201326592, 268435456]` into two halves
`(201326592, 234881024]` and `(234881024, 268435456]` (each 2 ^ 22 residue pairs, the kernel size already accepted).
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-- Finite Wieferich exclusion on `(201326592, 234881024]` for `q % 8` in `{1, 7}`. -/
def H1 : Prop :=
  ∀ q : ℕ, 201326592 < q → q ≤ 234881024 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(234881024, 268435456]` for `q % 8` in `{1, 7}`. -/
def H2 : Prop :=
  ∀ q : ℕ, 234881024 < q → q ≤ 268435456 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

theorem main : H1 → H2 → OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 q hlo hhi hqp hmod8
  by_cases hmid : q ≤ 234881024
  · exact h1 q hlo hmid hqp hmod8
  · exact h2 q (by omega) hhi hqp hmod8

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
