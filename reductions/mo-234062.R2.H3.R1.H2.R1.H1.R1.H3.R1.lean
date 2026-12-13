import OMAReductions.R_mo_234062_R2_H3_R1_H2_R1_H1_R1

/-! # mo-234062.R2.H3.R1.H2.R1.H1.R1.H3 (Huber lemma, 1 / 4 ≤ 7 / 20, outer regime) ⇐ 4 a-ranges
Each hypothesis is the parent `H3` verbatim except the a-range (cuts 11 / 40, 3 / 10, 13 / 40); every range is one small-a quadrature leaf
(data wDB run 16/17, kernel layer wDG run 15). wDG run 15, 9 Dec 2026 (draft, scratch only). -/

namespace OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 4 ≤ a → a ≤ 11 / 40 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 11 / 40 ≤ a → a ≤ 3 / 10 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 3 / 10 ≤ a → a ≤ 13 / 40 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

def H4 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 13 / 40 ≤ a → a ≤ 7 / 20 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 →
    let g : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))
    ∀ z : ℝ, 0 < z → z ≤ g 0 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        (if g t ≤ z then g t ^ 2 / 2 else z * g t - z ^ 2 / 2) * Real.cos (ξ * t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 m hm a hlo hhi hout
  rcases le_total a (11 / 40) with ha1 | ha1
  · exact h1 m hm a hlo ha1 hout
  rcases le_total a (3 / 10) with ha2 | ha2
  · exact h2 m hm a ha1 ha2 hout
  rcases le_total a (13 / 40) with ha3 | ha3
  · exact h3 m hm a ha2 ha3 hout
  exact h4 m hm a ha3 hhi hout

end OMA.R_mo_234062_R2_H3_R1_H2_R1_H1_R1_H3_R1
