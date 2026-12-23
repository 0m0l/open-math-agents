import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1`
(MRT Lemma A.4: pretentious distance lower bound for `g_𝒜 f` near `t ∈ T₁`)

We prove Part (i) `D(g_𝒜 f, p^{it'}; X)^2 ≥ (1/2) D(f, p^{it'}; X)^2`, close Case 1
(`M₀ ≥ (1/8) log log X`) unconditionally, and prove the cosine averaging inequality
`D(f, p^{it'}; X)^2 ≥ ∑_{p ≤ X} (1 - |cos((t' - t₁) log p / 2)|) / p`, reducing to two
pure prime-cosine bounds independent of `f` and `𝒜`:
1. (`H1`) Medium frequency: `(log X)^(1/16) / 2 ≤ |α| ≤ (log X)^20`.
2. (`H2`) Large frequency: `(log X)^20 < |α| ≤ 2 * X`.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-- Medium-frequency prime-cosine sum lower bound (`(log X)^(1/16) / 2 ≤ |α| ≤ (log X)^20`). -/
def H1 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X α : ℝ, X₁ ≤ X →
    Real.log X ^ (1 / 16 : ℝ) / 2 ≤ |α| → |α| ≤ Real.log X ^ (20 : ℕ) →
    (1210 / 10000 : ℝ) * Real.log (Real.log X) - C ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ)

/-- Large-frequency prime-cosine sum lower bound (`(log X)^20 < |α| ≤ 2 * X`). -/
def H2 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X α : ℝ, X₁ ≤ X →
    Real.log X ^ (20 : ℕ) < |α| → |α| ≤ 2 * X →
    (1210 / 10000 : ℝ) * Real.log (Real.log X) - C ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ)

/-- Pointwise inequality for MRT Lemma A.4(i): for `g ∈ {0, 1}` and `‖z‖ ≤ 1`,
`2 * (1 - (g * z).re) ≥ 1 - z.re`. -/
lemma two_mul_one_sub_indicator_re {g z : ℂ} (hg : g = 0 ∨ g = 1) (hz : ‖z‖ ≤ 1) :
    1 - z.re ≤ 2 * (1 - (g * z).re) := by
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hre_lo : -1 ≤ z.re := by
    have := (Complex.re_le_norm (-z)).trans (show ‖-z‖ ≤ 1 by rwa [norm_neg])
    simp at this; linarith
  rcases hg with rfl | rfl
  · simp; linarith
  · simp; linarith

/-- Pointwise cosine averaging: for `‖z‖ ≤ 1` and real `a, b`,
`(1 - (z * exp(-i a)).re) + (1 - (z * exp(-i b)).re) ≥ 2 * (1 - |cos((a - b) / 2)|)`. -/
lemma re_exp_avg_ge_cos {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : ℝ) :
    2 * (1 - |Real.cos ((a - b) / 2)|) ≤
      (1 - (z * Complex.exp (-Complex.I * a)).re) + (1 - (z * Complex.exp (-Complex.I * b)).re) := by
  have hsum : Complex.exp (-Complex.I * a) + Complex.exp (-Complex.I * b) =
      Complex.exp (-Complex.I * ((a + b) / 2 : ℝ)) * (2 * Real.cos ((a - b) / 2) : ℝ) := by
    have h1 : Complex.exp (-Complex.I * a) =
        Complex.exp (-Complex.I * ((a + b) / 2 : ℝ)) * Complex.exp (-Complex.I * ((a - b) / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * b) =
        Complex.exp (-Complex.I * ((a + b) / 2 : ℝ)) * Complex.exp (Complex.I * ((a - b) / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, ← mul_add]
    congr 1
    have hc : (2 * Real.cos ((a - b) / 2) : ℂ) =
        Complex.exp (Complex.I * ((a - b) / 2 : ℝ)) + Complex.exp (-Complex.I * ((a - b) / 2 : ℝ)) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      congr 1 <;> congr 1 <;> ring
    push_cast at hc ⊢
    rw [add_comm]; exact hc.symm
  have hnorm_sum : ‖z * (Complex.exp (-Complex.I * a) + Complex.exp (-Complex.I * b))‖ ≤
      2 * |Real.cos ((a - b) / 2)| := by
    rw [hsum, norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (-Complex.I * ((a + b) / 2 : ℝ))‖ = 1 := by
      have : -Complex.I * ((a + b) / 2 : ℝ) = ↑(-((a + b) / 2)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc ‖z‖ * (2 * |Real.cos ((a - b) / 2)|) ≤ 1 * (2 * |Real.cos ((a - b) / 2)|) :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 2 * |Real.cos ((a - b) / 2)| := one_mul _
  have hre_le : (z * Complex.exp (-Complex.I * a)).re + (z * Complex.exp (-Complex.I * b)).re ≤
      2 * |Real.cos ((a - b) / 2)| := by
    rw [← Complex.add_re, ← mul_add]
    exact (Complex.re_le_norm _).trans hnorm_sum
  linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨C₁, X₁₁, hC₁, hMed⟩ ⟨C₂, X₁₂, hC₂, hLarge⟩
  refine ⟨max C₁ C₂ / 2 + 1, 3, max (max X₁₁ X₁₂) (Real.exp 100), by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX Pj Qj Jset f hf1 hfm hfb t₁ ht₁ dF ht₁_min t ht 𝒜 h𝒜 gSub t' ht'
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe100 : Real.exp 100 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX100 : 100 ≤ Real.log X := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hXe100
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 100) hXe100
  -- Part (i): D(gSub * f, t')^2 ≥ (1/2) D(f, t')^2
  have hpart1 : (1 / 2 : ℝ) * dF t' ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (gSub p * f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ) := by
    simp only [dF, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hg01 : gSub p = 0 ∨ gSub p = 1 := by simp only [gSub]; split_ifs <;> simp
    have hz1 : ‖f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))‖ ≤ 1 := by
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * t' * Real.log (p : ℝ))‖ = 1 := by
        have : -Complex.I * t' * Real.log (p : ℝ) = ↑(-(t' * Real.log (p : ℝ))) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]; exact hfb p
    have hpt := two_mul_one_sub_indicator_re hg01 hz1
    rw [← mul_assoc] at hpt
    rw [show (1 / 2 : ℝ) * ((1 - (f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ)) =
      (1 - (f p * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (2 * (p : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) hp0]
    nlinarith
  -- Check |t'| ≤ X (from |t| ≤ T ≤ X/2 and |t' - t| ≤ (log X)^(1/16) / 2 ≤ X / 2)
  have ht_abs : |t| ≤ X / 2 := by
    by_cases hM : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ dF t₁
    · rw [if_pos hM] at ht; exact (abs_le.2 ht).trans hTX
    · rw [if_neg hM] at ht; exact (abs_le.2 ht.1).trans hTX
  have ht'_abs : |t'| ≤ X := by
    have hlog_le : Real.log X ^ (1 / 16 : ℝ) ≤ X := by
      have h1 : Real.log X ^ (1 / 16 : ℝ) ≤ Real.log X := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log X) (by norm_num : (1 / 16 : ℝ) ≤ 1)
        simpa using this
      have h2 := Real.add_one_le_exp (Real.log X); rw [Real.exp_log hX0] at h2; linarith
    have htri : |t'| ≤ |t| + |t' - t| := by
      calc |t'| = |t + (t' - t)| := by congr 1; ring
        _ ≤ |t| + |t' - t| := abs_add_le _ _
    linarith
  have hdF_min : dF t₁ ≤ dF t' := ht₁_min t' ht'_abs
  -- Case split on dF t₁ ≥ (1/8) log log X vs < (1/8) log log X
  by_cases hM : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ dF t₁
  · have hll0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    have hC_pos : 0 ≤ max C₁ C₂ / 2 + 1 := by positivity
    linarith
  · rw [if_neg hM] at ht
    have hdiff_gt : Real.log X ^ (1 / 16 : ℝ) < |t - t₁| := ht.2
    -- |t' - t₁| ≥ |t - t₁| - |t' - t| ≥ (log X)^(1/16) / 2
    set α : ℝ := t' - t₁
    have hα_lo : Real.log X ^ (1 / 16 : ℝ) / 2 ≤ |α| := by
      have htri : |t - t₁| ≤ |t - t'| + |t' - t₁| := by
        exact abs_sub_le t t' t₁
      rw [abs_sub_comm t t'] at htri
      linarith
    have hα_hi : |α| ≤ 2 * X := by
      have : |t' - t₁| ≤ |t'| + |t₁| := abs_sub t' t₁
      linarith
    -- Cosine averaging: dF t' ≥ (1/2)(dF t' + dF t₁) ≥ ∑_{p ≤ X} (1 - |cos(α log p / 2)|) / p
    have hcos_avg : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) ≤ dF t' := by
      have hsum2 : 2 * ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) ≤ dF t' + dF t₁ := by
        simp only [dF, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos
        have hpt := re_exp_avg_ge_cos (hfb p) (t' * Real.log (p : ℝ)) (t₁ * Real.log (p : ℝ))
        have harg : (t' * Real.log (p : ℝ) - t₁ * Real.log (p : ℝ)) / 2 = α * Real.log (p : ℝ) / 2 := by
          simp only [α]; ring
        rw [harg] at hpt
        simp only [Complex.ofReal_mul] at hpt
        have heq1 : -Complex.I * t' * Real.log (p : ℝ) = -Complex.I * (t' * Real.log (p : ℝ)) := by ring
        have heq2 : -Complex.I * t₁ * Real.log (p : ℝ) = -Complex.I * (t₁ * Real.log (p : ℝ)) := by ring
        rw [heq1, heq2, ← add_div, mul_div_assoc']
        exact div_le_div_of_nonneg_right hpt hp0.le
      linarith
    -- Apply H1 (if |α| ≤ (log X)^20) or H2 (if |α| > (log X)^20)
    have hcos_lb : (1210 / 10000 : ℝ) * Real.log (Real.log X) - max C₁ C₂ ≤
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (1 - |Real.cos (α * Real.log (p : ℝ) / 2)|) / (p : ℝ) := by
      by_cases hmed : |α| ≤ Real.log X ^ (20 : ℕ)
      · have h1 := hMed X α hX11 hα_lo hmed
        linarith [le_max_left C₁ C₂]
      · push_neg at hmed
        have h2 := hLarge X α hX12 hmed hα_hi
        linarith [le_max_right C₁ C₂]
    linarith

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
