import OMAReductions.R_OeisA2_density_one_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 20.
-/

namespace OMA.R_OeisA2_density_one_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 20 → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → k * b ≤ 2 * (k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card + b)

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → k * b ≤ 2 * (k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card + b)

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 20
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_OeisA2_density_one_R1_H2_R1_H2_R1
