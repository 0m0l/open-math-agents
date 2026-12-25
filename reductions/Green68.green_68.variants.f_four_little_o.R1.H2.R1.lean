import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R1

/-!
Split tail 0 < k at k = 300.
-/

namespace OMA.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_little_o_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1
