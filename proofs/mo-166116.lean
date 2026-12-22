import OMAStatements.S_mo_166116
import Mathlib

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, v]
  · simp [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have hu1 : (0 : ℝ) = s * q 1 := by simpa [u] using hu 1
    have hq1 : q 1 = 0 := (mul_eq_zero.mp hu1.symm).resolve_left hs
    have hv1 : (1 : ℝ) = s⁻¹ * q 1 := by simpa [v] using hv 1
    rw [hq1, mul_zero] at hv1
    norm_num at hv1
