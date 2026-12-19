import Mathlib

/-!
MathOverflow 193439, question 2. The positive half-line family in the question is
not closed under convolution, even for two probability densities. The modified
Bessel function uses its defining series (DLMF 10.25.2).
-/

namespace OMA.S_mo_193439

open MeasureTheory

noncomputable def besselSeries (q u : ℝ) : ℝ :=
  ∑' k : ℕ, u ^ k / ((k.factorial : ℝ) * Real.Gamma (q + k + 1))

noncomputable def besselI (q y : ℝ) : ℝ :=
  (y / 2) ^ q * besselSeries q (y ^ 2 / 4)

structure Parameters where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  order : ℝ

def Parameters.Admissible (p : Parameters) : Prop :=
  0 ≤ p.α ∧ 0 ≤ p.β ∧ 0 ≤ p.γ ∧ 0 ≤ p.δ ∧ 0 ≤ p.order

noncomputable def Parameters.density (p : Parameters) (x : ℝ) : ℝ :=
  if 0 < x then
    p.α * Real.exp (-p.β * x) * (p.γ * x) ^ (p.order / 2) *
      besselI p.order (p.δ * Real.sqrt x)
  else 0

theorem main :
    ∃ p₁ p₂ : Parameters,
      p₁.Admissible ∧ p₂.Admissible ∧
      (∫ x : ℝ, p₁.density x) = 1 ∧ (∫ x : ℝ, p₂.density x) = 1 ∧
      ¬ ∃ p : Parameters, p.Admissible ∧ ∀ z : ℝ, 0 < z →
        (∫ x : ℝ, p₁.density x * p₂.density (z - x)) = p.density z := by
  sorry

end OMA.S_mo_193439
