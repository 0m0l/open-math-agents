import OMAReductions.R_oeis_a114785_R1_H2_R1

/-!
Split tail prime 100 < p at p = 1000.
-/

namespace OMA.R_oeis_a114785_R1_H2_R1_H2_R1

open OMA.S_oeis_a114785 (prefixed prime)

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → prime 100 < p → p ≤ 1000 → (∀ k : ℕ, 0 < k → (prefixed k p).minFac < prefixed k p) → ∃ B : ℕ, ∀ k : ℕ, 0 < k → (prefixed k p).minFac ≤ B

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → (∀ k : ℕ, 0 < k → (prefixed k p).minFac < prefixed k p) → ∃ B : ℕ, ∀ k : ℕ, 0 < k → (prefixed k p).minFac ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1 hall
  by_cases hle : p ≤ 1000
  · exact h1 p hp hp1 hle hall
  · exact h2 p hp (by omega) hall

end OMA.R_oeis_a114785_R1_H2_R1_H2_R1
