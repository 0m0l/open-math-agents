import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1

/-!
Split tail 127 ≤ p at p = 400.
-/

namespace OMA.R_OeisA242775_conjecture_R1_H2_R1_H2_R1

open OeisA242775

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 127 ≤ p → p ≤ 400 → (∀ k : ℕ, 0 < k → ¬ (concatThrees k p).Prime) → ∃ B : ℕ, ∀ k : ℕ, 0 < k → (concatThrees k p).minFac ≤ B

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → (∀ k : ℕ, 0 < k → ¬ (concatThrees k p).Prime) → ∃ B : ℕ, ∀ k : ℕ, 0 < k → (concatThrees k p).minFac ≤ B

theorem main : H1 → H2 → OMA.R_OeisA242775_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1 hnot
  by_cases hle : p ≤ 400
  · exact h1 p hp hp1 hle hnot
  · exact h2 p hp (by omega) hnot

end OMA.R_OeisA242775_conjecture_R1_H2_R1_H2_R1
