import OMAReductions.R_Green86_green_86_R2
import Mathlib

-- Step Green86.green_86.R2.H1: from integer j-th power bounds to the real power bound.

open Finset

theorem OMA.solution : OMA.R_Green86_green_86_R2.H1 := by
  unfold OMA.R_Green86_green_86_R2.H1
  intro h c hc
  set j : ℕ := ⌈1 / c⌉₊ + 1 with hjdef
  have hj : 0 < j := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hcj : 1 ≤ c * j := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (j : ℝ) = (⌈1 / c⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
    have h3 : 1 / c * c = 1 := by field_simp
    nlinarith
  have hinv : (j : ℝ)⁻¹ ≤ c := by
    rw [inv_eq_one_div, div_le_iff₀ hjR]; linarith
  obtain ⟨n₀, hn₀⟩ := h j hj
  refine ⟨max n₀ 1, fun A hA => ?_⟩
  obtain ⟨θ, hθ⟩ := hn₀ A (le_trans (le_max_left _ _) hA)
  refine ⟨θ, fun t => ?_⟩
  have hA1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hA
  have hb : ((Green86.numInInterval A θ t : ℕ) : ℝ) ^ j ≤ (#A : ℝ) := by exact_mod_cast hθ t
  have e : ((Green86.numInInterval A θ t : ℕ) : ℝ)
      = (((Green86.numInInterval A θ t : ℕ) : ℝ) ^ j) ^ ((j : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hj.ne').symm
  rw [e]
  calc (((Green86.numInInterval A θ t : ℕ) : ℝ) ^ j) ^ ((j : ℝ)⁻¹)
      ≤ (#A : ℝ) ^ ((j : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ ≤ (#A : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hA1 hinv
