import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H2 (Huber band, cell A: 49 / 100 ≤ a ≤ 31 / 50) ⇐ 2 a-ranges
Each hypothesis is the Huber inequality (H2 of mo-234062.R2.H3.R1, ξ ≥ 157/50) on one a-range; every range is one leaf file =
kernel-checked quadrature data (wDG run 12–13, port of wDH10.7) + its soundness proof. wDG, 8 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 49 / 100 ≤ a → a ≤ 111 / 200 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 111 / 200 ≤ a → a ≤ 31 / 50 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → OMA.R_mo_234062_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hm a hlo hhi
  rcases le_total a (111 / 200) with ha1 | ha1
  · exact h1 m hm a hlo ha1
  exact h2 m hm a ha1 hhi

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H2_R1
