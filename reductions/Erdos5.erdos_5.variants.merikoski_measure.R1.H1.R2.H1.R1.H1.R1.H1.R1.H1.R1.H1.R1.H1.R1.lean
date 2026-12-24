import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Siegel's zero-free bound at exponent 1/2 for real primitive characters:
- H1: Siegel's theorem at exponent 1/4. L(1, χ) is at least c d^(-1/4) for real
  primitive χ of conductor d (ineffective constant c).
- H2: Lipschitz bound near 1. On [1 - 1 / log d, 1] the L-function moves by at most
  A (log d)^2 per unit, which is the standard bound L'(σ, χ) ≪ (log d)^2.
The main proof handles β ≥ 1 with the Mathlib non-vanishing theorem on Re s ≥ 1.
For β < 1, a zero at β gives ‖L(1, χ)‖ ≤ A (log d)^2 (1 - β) < c d^(-1/4),
because (log d)^2 ≤ 64 d^(1/4) and 1 - β < C d^(-1/2) with C = min (1/2) (c / (64 A)).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators

-- Siegel's theorem at exponent 1/4: L(1, χ) ≫ d^(-1/4) for real primitive χ.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      c * (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ‖χ.LFunction 1‖

-- Lipschitz bound for L(σ, χ) on [1 - 1 / log d, 1] with constant A (log d)^2.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ σ : ℝ, 1 - 1 / log (d : ℝ) ≤ σ → σ ≤ 1 →
        ‖χ.LFunction 1 - χ.LFunction (σ : ℂ)‖ ≤ A * (log (d : ℝ)) ^ 2 * (1 - σ)

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h]
    exact DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c, hc, hL1⟩ ⟨A, hA, hLip⟩
  have hCpos : 0 < min (1 / 2 : ℝ) (c / (64 * A)) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 2 : ℝ) (c / (64 * A)), hCpos, ?_⟩
  intro d _ hd χ hχ hχ2 β hβ hzero
  set C : ℝ := min (1 / 2 : ℝ) (c / (64 * A)) with hCdef
  have hC1 : C ≤ 1 / 2 := min_le_left _ _
  have hC2 : C ≤ c / (64 * A) := min_le_right _ _
  have hχ1 : χ ≠ 1 := ne_one_of_prim hd hχ
  by_cases hb1 : 1 ≤ β
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1)
      (by rw [Complex.ofReal_re]; exact hb1) hzero
  rw [not_le] at hb1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set s : ℝ := (d : ℝ) ^ (1 / 8 : ℝ) with hs
  have hspos : 0 < s := Real.rpow_pos_of_pos hd0 _
  have hs2 : (d : ℝ) ^ (1 / 4 : ℝ) = s ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    norm_num
  have hs4 : (d : ℝ) ^ (1 / 2 : ℝ) = s ^ 4 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    norm_num
  have hneg2 : (d : ℝ) ^ (-(1 / 2 : ℝ)) = (s ^ 4)⁻¹ := by
    rw [Real.rpow_neg hd0.le, hs4]
  have hneg4 : (d : ℝ) ^ (-(1 / 4 : ℝ)) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hd0.le, hs2]
  have hlogpos : 0 < Real.log d := Real.log_pos (by linarith)
  have hlog8 : Real.log d ≤ 8 * s := by
    have h := Real.log_le_rpow_div hd0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [← hs] at h
    have he : s / (1 / 8) = 8 * s := by ring
    linarith
  have hlog2 : Real.log d ≤ 2 * s ^ 4 := by
    have h := Real.log_le_rpow_div hd0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [hs4] at h
    have he : s ^ 4 / (1 / 2) = 2 * s ^ 4 := by ring
    linarith
  have hgap : 1 - β < C * (s ^ 4)⁻¹ := by
    rw [hneg2] at hβ
    linarith
  have hs4pos : 0 < s ^ 4 := by positivity
  have hClog : C * Real.log d ≤ s ^ 4 := by
    have e1 : C * Real.log d ≤ C * (2 * s ^ 4) := mul_le_mul_of_nonneg_left hlog2 hCpos.le
    have e2 : C * (2 * s ^ 4) ≤ (1 / 2) * (2 * s ^ 4) :=
      mul_le_mul_of_nonneg_right hC1 (by positivity)
    linarith
  have hinv : C * (s ^ 4)⁻¹ ≤ 1 / Real.log d := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hs4pos hlogpos]
    linarith
  have hσ : 1 - 1 / Real.log d ≤ β := by linarith
  have hlip := hLip d hd χ hχ hχ2 β hσ hb1.le
  rw [hzero, sub_zero] at hlip
  have hlow := hL1 d hd χ hχ hχ2
  rw [hneg4] at hlow
  have hlogsq : Real.log d ^ 2 ≤ 64 * s ^ 2 := by nlinarith
  have hpos1 : 0 ≤ 1 - β := by linarith
  have h1 : A * Real.log d ^ 2 * (1 - β) < A * (64 * s ^ 2) * (C * (s ^ 4)⁻¹) := by
    calc A * Real.log d ^ 2 * (1 - β) ≤ A * (64 * s ^ 2) * (1 - β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogsq hA.le) hpos1
      _ < A * (64 * s ^ 2) * (C * (s ^ 4)⁻¹) :=
          mul_lt_mul_of_pos_left hgap (by positivity)
  have h2 : A * (64 * s ^ 2) * (C * (s ^ 4)⁻¹) ≤ c * (s ^ 2)⁻¹ := by
    have he : A * (64 * s ^ 2) * (C * (s ^ 4)⁻¹) = (64 * A * C) * (s ^ 2)⁻¹ := by
      field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * A)).mp hC2
    calc 64 * A * C = C * (64 * A) := by ring
      _ ≤ c := h3
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
