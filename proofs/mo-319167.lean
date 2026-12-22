import OMAStatements.S_mo_319167
import Mathlib

namespace OMA.Aux319167

open OMA.S_mo_319167

lemma neg_rpow_half {x : ℝ} (hx : x < 0) : x ^ (-(1 / 2) : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx]
  have : Real.cos (-(1 / 2) * Real.pi) = 0 := by
    have h : (-(1 / 2) * Real.pi : ℝ) = -(Real.pi / 2) := by ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two]
  rw [this, mul_zero]

lemma one_mem_A0 : (1 : ℝ) ∈ A 0 := ⟨1, by norm_num⟩

lemma neg_one_mem_A0 : (-1 : ℝ) ∈ A 0 := ⟨-1, by norm_num⟩

lemma neg_half_mem_A0 : (-(1 / 2) : ℝ) ∈ A 0 := ⟨-(1 / 2), by norm_num⟩

lemma zero_mem_A0 : (0 : ℝ) ∈ A 0 := ⟨0, by norm_num⟩

lemma neg_mem_A1 {x : ℝ} (hx : x < 0) : x ∈ A 1 := by
  refine ⟨1, fun _ => 1, fun _ => -(1 / 2), le_refl _, ?_, ?_, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim _ _
  · intro i
    exact neg_half_mem_A0
  · intro i
    exact ⟨one_mem_A0, one_ne_zero⟩
  · rw [Fin.sum_univ_one]
    show (1 : ℝ) * x ^ (-(1 / 2) : ℝ) = 0
    rw [neg_rpow_half hx, mul_zero]

lemma one_mem_A1 : (1 : ℝ) ∈ A 1 := by
  refine ⟨2, ![1, -1], ![1, 0], by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i
    fin_cases i
    · exact one_mem_A0
    · exact zero_mem_A0
  · intro i
    fin_cases i
    · exact ⟨one_mem_A0, by norm_num⟩
    · exact ⟨neg_one_mem_A0, by norm_num⟩
  · simp [Fin.sum_univ_two]

lemma mem_A2 (x : ℝ) : x ∈ A 2 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · refine ⟨1, fun _ => 1, fun _ => -(1 / 2), le_refl _, ?_, ?_, ?_, ?_⟩
    · intro i j _
      exact Subsingleton.elim _ _
    · intro i
      exact neg_mem_A1 (by norm_num)
    · intro i
      exact ⟨one_mem_A1, one_ne_zero⟩
    · rw [Fin.sum_univ_one]
      show (1 : ℝ) * x ^ (-(1 / 2) : ℝ) = 0
      rw [neg_rpow_half hx, mul_zero]
  · subst hx
    refine ⟨1, fun _ => 1, fun _ => -1, le_refl _, ?_, ?_, ?_, ?_⟩
    · intro i j _
      exact Subsingleton.elim _ _
    · intro i
      exact neg_mem_A1 (by norm_num)
    · intro i
      exact ⟨one_mem_A1, one_ne_zero⟩
    · simp [Real.zero_rpow]
  · refine ⟨2, ![1, -x], ![-1, -2], by norm_num, ?_, ?_, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
    · intro i
      fin_cases i
      · exact neg_mem_A1 (by norm_num)
      · exact neg_mem_A1 (by norm_num)
    · intro i
      fin_cases i
      · exact ⟨one_mem_A1, by norm_num⟩
      · exact ⟨neg_mem_A1 (by simpa using hx), by simpa using hx.ne'⟩
    · have h2 : x ^ (-2 : ℝ) = x⁻¹ * x⁻¹ := by
        rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hx, Real.rpow_neg_one]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one, h2]
      field_simp
      ring

end OMA.Aux319167

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319167.main) := by
  intro h
  exact (h 2).2 (fun x _ => OMA.Aux319167.mem_A2 x)
