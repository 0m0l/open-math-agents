import OMAStatements.S_mo_382140
import Mathlib

open OMA.S_mo_382140 in
theorem OMA.mo382140_obj (z : Fin 2 → ℝ) :
    tvObjective ![0, 2] z 1 = (0 - z 0) ^ 2 + (2 - z 1) ^ 2 + |z 1 - z 0| := by
  simp [tvObjective, Fin.sum_univ_two]

open OMA.S_mo_382140 in
theorem OMA.mo382140_cum (x : Fin 2 → ℝ) (k : Fin 3) :
    cumulative x k = (if 0 < k.val then x 0 else 0) + (if 1 < k.val then x 1 else 0) := by
  simp [cumulative, Fin.sum_univ_two]

open OMA.S_mo_382140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382140.main) := by
  intro h
  have hmin : ∀ z, tvObjective ![0, 2] ![1/2, 3/2] 1 ≤ tvObjective ![0, 2] z 1 := by
    intro z
    rw [OMA.mo382140_obj, OMA.mo382140_obj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : z 1 - z 0 ≤ |z 1 - z 0| := le_abs_self _
    norm_num
    nlinarith [sq_nonneg (z 0 - 1/2), sq_nonneg (z 1 - 3/2)]
  obtain ⟨-, hshort⟩ := (h 2 ![0, 2] ![1/2, 3/2] 1 (by norm_num)).1 hmin
  have ht : tube ![0, 2] 1 ![0, 1, 2] := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [OMA.mo382140_cum]
      simp
    · intro k
      rw [OMA.mo382140_cum]
      fin_cases k <;> norm_num
  have hl := hshort _ ht
  simp only [length, Fin.sum_univ_two, OMA.mo382140_cum] at hl
  norm_num at hl
  have a1 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a2 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a3 : (3.605 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have e2 : (![0, 1, 2] : Fin 3 → ℝ) 2 = 2 := rfl
  rw [e2] at hl
  norm_num at hl
  linarith
