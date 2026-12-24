import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1

/-!
Split tail 8 ≤ e at e = 300.
-/

namespace OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 8 ≤ e → e ≤ 300 → Even e → ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → ¬ 3 ∣ e → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧ (p ≤ 128 ∨ 16 * p < e)

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → Even e → ¬ (∃ p : ℕ, p.Prime ∧ p ≤ 128 ∧ p < e ∧ (e - p).Prime ∧ p ≠ e - p) → ¬ 3 ∣ e → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = e ∧ (p ≤ 128 ∨ 16 * p < e)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 e he hev hnot h3
  by_cases hle : e ≤ 300
  · exact h1 e he hle hev hnot h3
  · exact h2 e (by omega) hev hnot h3

end OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H2_R1
