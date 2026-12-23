import OMAReductions.R_mo_234062_R2_H3_R1_H1_R1

/-!
# mo-234062.R2.H3.R1.H1.R1.H4 (Lemma C on an a-range) ⇐ four a-ranges

Each hypothesis is Lemma C on a sub-range, certified by one quadrature file (F08–F10 + F11/large a/END 1). wDB, 8 Dec 2026 (draft).
-/

namespace OMA.R_mo_234062_R2_H3_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 3829 / 2048 ≤ a → a ≤ 1557 / 512 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1557 / 512 ≤ a → a ≤ 2363 / 512 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 2363 / 512 ≤ a → a ≤ 36253 / 4096 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H4 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, (36253 / 4096 ≤ a ∧ 157 / 50 ≤ ξ) ∨ (0 ≤ ξ ∧ ξ ≤ 157 / 50) →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 m hm a ha ξ hξ
  rcases hξ with ⟨ha0, hξ0⟩ | hlow
  · rcases le_total a (1557 / 512) with ha1 | ha1
    · exact h1 m hm a ha0 ha1 ξ hξ0
    rcases le_total a (2363 / 512) with ha2 | ha2
    · exact h2 m hm a ha1 ha2 ξ hξ0
    rcases le_total a (36253 / 4096) with ha3 | ha3
    · exact h3 m hm a ha2 ha3 ξ hξ0
    · exact h4 m hm a ha ξ (Or.inl ⟨ha3, hξ0⟩)
  · exact h4 m hm a ha ξ (Or.inr hlow)

end OMA.R_mo_234062_R2_H3_R1_H1_R1_H4_R1
