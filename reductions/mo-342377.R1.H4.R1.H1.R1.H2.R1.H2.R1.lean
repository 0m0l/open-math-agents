import OMAReductions.R_mo_342377_R1_H4_R1_H1_R1_H2_R1

/-!
Split tail 9 ≤ l at l = 309.
-/

namespace OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ l : ℕ, 9 ≤ l → l ≤ 309 → Odd l →
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

def H2 : Prop :=
  ∀ l : ℕ, 309 < l → Odd l →
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

theorem main : H1 → H2 → OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 l hlo
  by_cases hle : l ≤ 309
  · exact h1 l hlo hle
  · exact h2 l (by omega)

end OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1
