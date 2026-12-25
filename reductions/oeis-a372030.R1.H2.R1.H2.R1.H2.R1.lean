import OMAReductions.R_oeis_a372030_R1_H2_R1_H2_R1

/-!
Split tail 9 ≤ p at p = 309.
-/

namespace OMA.R_oeis_a372030_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ p : ℕ, 9 ≤ p → p ≤ 309 → ∀ T : ℕ,
    ¬ ((∀ n : ℕ, 0 < n → T ≤ a n → ¬ p ∣ a n) ∧
      (∀ v : ℕ, 0 < v → ¬ p ∣ v → ∃ n : ℕ, 0 < n ∧ a n = v))

def H2 : Prop :=
  ∀ p : ℕ, 309 < p → ∀ T : ℕ,
    ¬ ((∀ n : ℕ, 0 < n → T ≤ a n → ¬ p ∣ a n) ∧
      (∀ v : ℕ, 0 < v → ¬ p ∣ v → ∃ n : ℕ, 0 < n ∧ a n = v))

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 309
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a372030_R1_H2_R1_H2_R1_H2_R1
