import OMAReductions.R_oeis_a088072_R1_H3_R1

/-!
Split tail 3 ≤ e at e = 100.
-/

namespace OMA.R_oeis_a088072_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → e ≤ 100 → ∃ B : ℕ, ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B

def H2 : Prop :=
  ∀ e : ℕ, 100 < e → ∃ B : ℕ, ∀ a b : ℕ, 1 < a → a^e+2=b^2 → b ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a088072_R1_H3_R1.H2 := by
  intro h1 h2 e he
  by_cases hle : e ≤ 100
  · exact h1 e he hle
  · exact h2 e (by omega)

end OMA.R_oeis_a088072_R1_H3_R1_H2_R1
