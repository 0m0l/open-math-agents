import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H1.R1.H4 (Huber lemma, 7 / 20 ≤ 49 / 100, outer regime) ⇐ 2 a-ranges
Each hypothesis is the parent `H4` verbatim except the a-range (cuts 21 / 50); every range is one small-a quadrature leaf
(data wDB run 16/17, kernel layer wDG run 15). wDG run 15, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 7 / 20 ≤ a → a ≤ 21 / 50 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 21 / 50 ≤ a → a ≤ 49 / 100 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 m hm a hlo hhi hout
  rcases le_total a (21 / 50) with ha1 | ha1
  · exact h1 m hm a hlo ha1 hout
  exact h2 m hm a ha1 hhi hout

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H4_R1
