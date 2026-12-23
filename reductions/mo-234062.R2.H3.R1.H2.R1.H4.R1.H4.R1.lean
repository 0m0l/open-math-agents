import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H4_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H4.R1.H4 (Huber lemma, a ≥ 16 / 9) ⇐ 2 a-ranges (wDG run 16: heavy last hat range split in two leaves)
Each hypothesis is the Huber inequality (H2 of mo-234062.R2.H3.R1, ξ ≥ 157/50) on one a-range; every range is one leaf file =
kernel-checked quadrature data in the HAT form b = 1/a (data wDB run 15, checker + soundness wDG runs 12–14) + its soundness proof.
wDG, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 16 / 9 ≤ a → a ≤ 32 / 9 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 32 / 9 ≤ a →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 m hm a hlo
  rcases le_total a (32 / 9) with ha1 | ha1
  · exact h1 m hm a hlo ha1
  exact h2 m hm a ha1

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H4_R1_H4_R1
