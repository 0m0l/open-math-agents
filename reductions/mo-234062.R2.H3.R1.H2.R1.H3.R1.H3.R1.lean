import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H3_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H3.R1.H3 (Huber band B, 1199 / 1500 ≤ a ≤ 889 / 1000) ⇐ 2 a-ranges (FALLBACK split, 2 subcells per leaf; wDG run 14, draft, scratch only) -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1199 / 1500 ≤ a → a ≤ 1013 / 1200 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1013 / 1200 ≤ a → a ≤ 889 / 1000 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 m hm a hlo hhi
  rcases le_total a (1013 / 1200) with ha | ha
  · exact h1 m hm a hlo ha
  exact h2 m hm a ha hhi

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H3_R1_H3_R1
