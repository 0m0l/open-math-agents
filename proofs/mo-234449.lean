import OMAStatements.S_mo_234449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t h0 h1 v₁ v₂ v₃
  have h1' : 0 < 1 - t := by linarith
  have s1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self h0.le
  have sv1 : Real.sqrt v₁ = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have s2 : Real.sqrt (t / t) = 1 := by rw [div_self h0.ne', Real.sqrt_one]
  have sv2 : Real.sqrt v₂ = Real.sqrt ((1 - t) / t) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have hq : 0 ≤ (1 - t) / t := by positivity
  have pr : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) := by field_simp
    rw [this, Real.sqrt_mul_self h1'.le]
  have rr : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
    Real.mul_self_sqrt hq
  have s3 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1'.le
  have sv3 : Real.sqrt v₃ = 2 * (1 - t) := Real.sqrt_sq (by positivity)
  have s4 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by rw [div_self h1'.ne', Real.sqrt_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [s1, sv1, s2]
    field_simp
    ring
  · rw [sv2, pr, rr]
    field_simp
    ring
  · rw [s3, sv3, s4]
    have : (1 : ℝ) + 1 * (2 * (1 - t)) ≠ 0 := by nlinarith
    field_simp
    ring
