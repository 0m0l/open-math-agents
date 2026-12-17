import OMAReductions.R_mo_234062_R2_H3_R1

/-!
# mo-234062.R2.H3.R1.H1 (Lemma C) ⇐ four a-ranges

Lemma C for the outer profile `F = (1 − βt) g²` (β = m/(m+1)) is split by the parameter `a` for `ξ ≥ 157/50`:
H1 small `a ≤ 1/5` (outer regime), H2 `[1/5, 163/512]`, H3 `[163/512, 3829/2048]` (quadrature certificates), and H4 = large `a`
together with the low frequencies `0 ≤ ξ ≤ 157/50` (all `a`). Negative `ξ` by evenness of cos. wDB, 8 Dec 2026 (draft).
-/

namespace OMA.R_mo_234062_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 / 5 → 208 ≤ 2025 * a ^ 4 * (m : ℝ) ^ 3 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 1 / 5 ≤ a → a ≤ 163 / 512 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H3 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 163 / 512 ≤ a → a ≤ 3829 / 2048 → ∀ ξ : ℝ, 157 / 50 ≤ ξ →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

def H4 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ∀ a : ℝ, 0 < a → ∀ ξ : ℝ, (3829 / 2048 ≤ a ∧ 157 / 50 ≤ ξ) ∨ (0 ≤ ξ ∧ ξ ≤ 157 / 50) →
    0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
      ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
        Real.cos (ξ * t)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_234062_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4 m hm a ha hreg ξ
  -- evenness: the integrand at −ξ is the integrand at ξ
  have key : ∀ x : ℝ, 0 ≤ x →
      0 ≤ ∫ t in (0 : ℝ)..1, (1 - (m : ℝ) / ((m : ℝ) + 1) * t) *
        ((Real.sqrt (1 + a ^ 2) - Real.sqrt (a ^ 2 + t ^ 2)) * (1 + a ^ 2 / (2 * (m : ℝ) * (a ^ 2 + t ^ 2)))) ^ 2 *
          Real.cos (x * t) := by
    intro x hx
    rcases le_total x (157 / 50) with hxs | hxl
    · exact h4 m hm a ha x (Or.inr ⟨hx, hxs⟩)
    rcases le_total a (1 / 5) with ha1 | ha1
    · exact h1 m hm a ha ha1 hreg x hxl
    rcases le_total a (163 / 512) with ha2 | ha2
    · exact h2 m hm a ha1 ha2 x hxl
    rcases le_total a (3829 / 2048) with ha3 | ha3
    · exact h3 m hm a ha2 ha3 x hxl
    · exact h4 m hm a ha x (Or.inl ⟨ha3, hxl⟩)
  rcases le_total 0 ξ with hξ | hξ
  · exact key ξ hξ
  · have := key (-ξ) (by linarith)
    simpa only [neg_mul, Real.cos_neg] using this

end OMA.R_mo_234062_R2_H3_R1_H1_R1
