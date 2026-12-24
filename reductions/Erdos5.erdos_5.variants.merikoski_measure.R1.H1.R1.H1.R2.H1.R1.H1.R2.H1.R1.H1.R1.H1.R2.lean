import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the Landau-Page bound for primitive characters into its two classical
ingredients. H1 is the Landau-Page zero-free region: for conductors up to Q,
the L-functions of primitive characters have no zero with real part above
1 - c / log (Q (|t| + 2)), except possibly the real zero of one real primitive
character of conductor d₀, and every conductor not divisible by d₀ is zero-free.
H2 is the explicit-formula consequence: a primitive character of conductor at
most exp (c₁ sqrt (log X)) whose L-function is zero-free in that region has
small von Mangoldt sums on the range X ^ (1/20) / 2 ≤ n ≤ 3 X.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2

open Filter Real Finset
open scoped Topology BigOperators

-- Landau-Page zero-free region for primitive characters of conductor at most Q,
-- with at most one exceptional real primitive conductor d₀.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ (d : ℕ) (_ : NeZero d), 1 < d → (d : ℝ) ≤ Q → (d₀ = 1 ∨ ¬ d₀ ∣ d) →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
              χ.LFunction s ≠ 0

-- Explicit formula: a zero-free region of width c gives the prime sum bound
-- for primitive characters of conductor at most exp (c₁ sqrt (log X)).
def H2 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (d : ℕ) (_ : NeZero d), 1 < d → (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            (∀ s : ℂ, 1 - c / Real.log (Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) *
                (|s.im| + 2)) < s.re → χ.LFunction s ≠ 0) →
            ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
              ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
                (n : ℝ) / 2 * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, h1Q⟩ := h1
  obtain ⟨c₁, c₂, hc₁, hc₁₂, h2ev⟩ := h2 c hc
  refine ⟨c₁, c₂, c / c₁, hc₁, hc₁₂, div_pos hc hc₁, ?_⟩
  have hu : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hQ : Tendsto (fun X : ℕ => Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hu.const_mul_atTop hc₁)
  filter_upwards [h2ev, hQ.eventually_ge_atTop 3, hu.eventually_gt_atTop 0]
    with X h2X hQ3 hu0
  obtain ⟨d₀, hd₀, hzf⟩ := h1Q _ hQ3
  refine ⟨d₀, ?_, ?_⟩
  · rcases hd₀ with h | ⟨hNZ, χ₀, hp, hne, hsq, β₀, hβlo, hβlt, hL⟩
    · exact Or.inl h
    · refine Or.inr ⟨hNZ, χ₀, hp, hne, hsq, β₀, ?_, hβlt, hL⟩
      set u := Real.sqrt (Real.log (X : ℝ))
      have hlog : Real.log (2 * Real.exp (c₁ * u)) = Real.log 2 + c₁ * u := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog] at hβlo
      have hcu : 0 < c₁ * u := mul_pos hc₁ hu0
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle : c / (Real.log 2 + c₁ * u) ≤ c / c₁ / u := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hc.le hcu (by linarith)
      linarith
  · intro d hd hdle hd₀d χ hχ n hnlo hnhi
    haveI : NeZero d := ⟨by omega⟩
    exact h2X d inferInstance hd hdle χ hχ (hzf d inferInstance hd hdle hd₀d χ hχ) n hnlo hnhi

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
