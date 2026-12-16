import OMAStatements.S_wpc_local_smoothing_conjecture

/-!
# Dimension Split (`n = 2` vs. `n ≥ 3`), Exponent Positivity (`2 < p`, `0 < α`), and Zero-Function Discharge for Sogge's Local Smoothing Conjecture

Unconditionally establishes three structural reductions for Sogge's local smoothing conjecture:
1. For every `n ≥ 2` and `p ≥ 2n / (n - 1)`, the exponent satisfies `2 < p`, and the critical
   smoothness threshold `((n - 1) * (1/2 - 1/p) - 1/p)` is nonnegative, forcing `0 < α`.
2. The identically zero Schwartz function `f = 0` satisfies both `MemLp` conditions and the
   local smoothing estimate for every `C > 0` (`angularFourier 0 = 0`, `besselPotential α 0 = 0`,
   `halfWaveIntegral (-t) 0 = 0`), restricting the estimate to nonzero Schwartz functions `f ≠ 0`.
3. Splits the dimension `n ≥ 2` into:
   - `H1`: the 2D local smoothing conjecture (`n = 2`, `4 ≤ p`, `1/2 - 2/p < α`, `0 < α`, `f ≠ 0`),
     settled unconditionally by Guth–Wang–Zhang;
   - `H2`: the higher-dimensional local smoothing conjecture (`3 ≤ n`, `2 < p`, `0 < α`, `f ≠ 0`).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace OMA.R_wpc_local_smoothing_conjecture_R2

open OMA.S_wpc_local_smoothing_conjecture

private lemma two_lt_p {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp : 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p) : (2 : ℝ) < p := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hgt : (2 : ℝ) < 2 * (n : ℝ) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hden]
    linarith
  linarith

private lemma alpha_pos {n : ℕ} {p α : ℝ} (hn : 2 ≤ n)
    (hp : 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p)
    (hα : ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α) : (0 : ℝ) < α := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := by linarith [two_lt_p hn hp]
  have hmul : 2 * (n : ℝ) ≤ p * ((n : ℝ) - 1) := (div_le_iff₀ hden).mp hp
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p := by
    have h1 : ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p =
        (p * ((n : ℝ) - 1) - 2 * (n : ℝ)) / (2 * p) := by
      field_simp
      ring
    rw [h1]
    exact div_nonneg (by linarith) (by positivity)
  linarith

private lemma angularFourier_zero {n : ℕ} (ξ : Space n) :
    angularFourier (0 : Space n → ℂ) ξ = 0 := by
  simp [angularFourier]

private lemma besselPotential_zero {n : ℕ} (α : ℝ) :
    besselPotential α (0 : SchwartzMap (Space n) ℂ) = 0 := by
  ext x
  simp [besselPotential, angularInverse, angularFourier]

private lemma halfWaveIntegral_zero {n : ℕ} (t : ℝ) :
    halfWaveIntegral t (0 : SchwartzMap (Space n) ℂ) = 0 := by
  ext x
  simp [halfWaveIntegral, angularInverse, angularFourier]

/-- Two-dimensional local smoothing (`n = 2`, `4 ≤ p`, `1/2 - 2/p < α`, `0 < α`, `f ≠ 0`). -/
def H1 : Prop :=
  ∀ p α : ℝ, (4 : ℝ) ≤ p → (1 : ℝ) / 2 - 2 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space 2) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ∧
      eLpNorm (fun z : Space 2 × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure 2) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

/-- Higher-dimensional local smoothing (`3 ≤ n`, `2 < p`, `0 < α`, `f ≠ 0`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → 2 < p →
    ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → 0 < α →
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ, f ≠ 0 →
      MemLp (besselPotential α f) (ENNReal.ofReal p) ∧
      MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) f z.1)
        (ENNReal.ofReal p) (observationMeasure n) ≤
      ENNReal.ofReal C *
        eLpNorm (besselPotential α f) (ENNReal.ofReal p) volume

private lemma zero_case {n : ℕ} {p α C : ℝ} :
    MemLp (besselPotential α (0 : SchwartzMap (Space n) ℂ)) (ENNReal.ofReal p) ∧
    MemLp (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) (0 : SchwartzMap (Space n) ℂ) z.1)
      (ENNReal.ofReal p) (observationMeasure n) ∧
    eLpNorm (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) (0 : SchwartzMap (Space n) ℂ) z.1)
      (ENNReal.ofReal p) (observationMeasure n) ≤
    ENNReal.ofReal C *
      eLpNorm (besselPotential α (0 : SchwartzMap (Space n) ℂ)) (ENNReal.ofReal p) volume := by
  have hb0 : besselPotential α (0 : SchwartzMap (Space n) ℂ) = 0 := besselPotential_zero α
  have hw0 : (fun z : Space n × ℝ ↦ halfWaveIntegral (-z.2) (0 : SchwartzMap (Space n) ℂ) z.1) = 0 := by
    ext z
    exact congrFun (halfWaveIntegral_zero (-z.2)) z.1
  rw [hb0, hw0]
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  simp

theorem main : H1 → H2 → type_of% @OMA.S_wpc_local_smoothing_conjecture.main := by
  intro h1 h2 n hn p α hp hα
  have hp2 : (2 : ℝ) < p := two_lt_p hn hp
  have hα0 : (0 : ℝ) < α := alpha_pos hn hp hα
  by_cases hn2 : n = 2
  · subst hn2
    have hp4 : (4 : ℝ) ≤ p := by
      have : (2 * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 4 := by norm_num
      linarith
    have hα2 : (1 : ℝ) / 2 - 2 / p < α := by
      have : (((2 : ℕ) : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p = 1 / 2 - 2 / p := by
        push_cast; ring
      linarith
    obtain ⟨C, hC, hbound⟩ := h1 p α hp4 hα2 hα0
    refine ⟨C, hC, fun f => ?_⟩
    by_cases hf : f = 0
    · subst hf; exact zero_case
    · exact hbound f hf
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨C, hC, hbound⟩ := h2 n hn3 p α hp hp2 hα hα0
    refine ⟨C, hC, fun f => ?_⟩
    by_cases hf : f = 0
    · subst hf; exact zero_case
    · exact hbound f hf

end OMA.R_wpc_local_smoothing_conjecture_R2
