import OMAStatements.S_mo_383032
import Mathlib

/-!
Proof: with squared sides `s₁, s₂, s₃ ∈ [0, 1]`, the cross product `κ` satisfies Heron's
identity `4κ² = 2(s₁s₂ + s₂s₃ + s₃s₁) - (s₁² + s₂² + s₃²) ≤ 3`, so `|κ| ≤ √3/2`, and
`s₁ + s₂ + s₃ ≤ 3`; hence `I = |κ|/2 · (s₁ + s₂ + s₃)/36 ≤ √3/48`.
-/

open OMA.S_mo_383032

private lemma heron_bound (s₁ s₂ s₃ : ℝ) (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (h₃ : 0 ≤ s₃) (k₁ : s₁ ≤ 1)
    (k₂ : s₂ ≤ 1) (k₃ : s₃ ≤ 1) :
    2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) ≤ 3 := by
  nlinarith [mul_nonneg (sub_nonneg.2 k₁) (sub_nonneg.2 k₂),
    mul_nonneg (sub_nonneg.2 k₂) (sub_nonneg.2 k₃), mul_nonneg (sub_nonneg.2 k₃) (sub_nonneg.2 k₁),
    sq_nonneg (s₁ - s₂), sq_nonneg (s₂ - s₃), sq_nonneg (s₃ - s₁)]

theorem OMA.solution : type_of% @OMA.S_mo_383032.main := by
  refine ⟨fun x₁ y₁ x₂ y₂ x₃ y₃ d₁ d₂ d₃ => ?_, ?_⟩
  · set κ := (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) with hκ
    set s₁ := (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2
    set s₂ := (x₃ - x₂) ^ 2 + (y₃ - y₂) ^ 2
    set s₃ := (x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2
    have heron : 4 * κ ^ 2 = 2 * (s₁ * s₂ + s₂ * s₃ + s₃ * s₁) - (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2) := by
      simp only [hκ, s₁, s₂, s₃]
      ring
    have hb := heron_bound s₁ s₂ s₃ (by positivity) (by positivity) (by positivity) d₁ d₂ d₃
    have hκ2 : κ ^ 2 ≤ 3 / 4 := by linarith
    have habs : |κ| ≤ √3 / 2 := by
      have h34 : √(3 / 4 : ℝ) = √3 / 2 := by
        rw [Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h34]
      exact Real.abs_le_sqrt hκ2
    have hS : s₁ + s₂ + s₃ ≤ 3 := by linarith
    have hS0 : 0 ≤ s₁ + s₂ + s₃ := by positivity
    have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
    unfold inertia
    rw [← hκ]
    have : |κ| * (s₁ + s₂ + s₃) ≤ √3 / 2 * 3 :=
      mul_le_mul habs hS hS0 (by positivity)
    have e : |κ| / 2 * (s₁ + s₂ + s₃) / 36 = |κ| * (s₁ + s₂ + s₃) / 72 := by ring
    rw [e]
    linarith
  · unfold inertia
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have e : (1 - 0 : ℝ) * (√3 / 2 - 0) - (0 - 0) * (1 / 2 - 0) = √3 / 2 := by ring
    rw [e, abs_of_pos (by positivity)]
    nlinarith
