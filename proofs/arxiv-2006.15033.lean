import OMAStatements.S_arxiv_2006_15033
import Mathlib

open OMA.S_arxiv_2006_15033 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_15033.main := by
  intro x y z hs hx v
  have hsC : (x:ℂ)^2 + (y:ℂ)^2 + (z:ℂ)^2 = 1 := by exact_mod_cast hs
  have hxC : (x:ℂ)^2 - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hx
  have hN : normalization x ≠ 0 := by
    unfold normalization
    apply mul_ne_zero
    · have : 0 < Real.sqrt (15 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
      rw [Complex.ofReal_ne_zero]
      positivity
    · simp [Complex.ext_iff]
  have hI := Complex.I_sq
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [cross_apply] at h1 h2
    use v 0 / (normalization x * ((x:ℂ)^2 - 1))
    ext i
    fin_cases i <;> simp [polarization] <;> field_simp
    · linear_combination h1 - Complex.I * x * h2 + (x^2 * v 1 - x * y * v 0) * hI
    · linear_combination h2 + Complex.I * x * h1 + (x^2 * v 2 - x * z * v 0) * hI
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [polarization, cross_apply]
    · linear_combination c * normalization x * ((y:ℂ)^2 + (z:ℂ)^2) * hI - c * normalization x * hsC
    · linear_combination -c * normalization x * x * y * hI
    · linear_combination -c * normalization x * x * z * hI
