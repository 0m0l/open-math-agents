import OMAStatements.S_mo_488646
import Mathlib

noncomputable def YA : Matrix (Fin 3) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i p =>
    if i = 0 then (if p = (0, 1) then 1 else 0)
    else if i = 1 then (if p = (1, 0) then 1 else 0)
    else (if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)

theorem YAv (v : Fin 2 × Fin 2 → ℝ) :
    Matrix.mulVec YA v = ![v (0, 1), v (1, 0), v (0, 0) - v (1, 1)] := by
  ext i
  fin_cases i <;>
    simp [YA, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem YArank : YA.rank = 3 := by
  have hs : Function.Surjective YA.mulVecLin := by
    intro w
    refine ⟨fun p => if p = (0, 1) then w 0 else if p = (1, 0) then w 1
      else if p = (0, 0) then w 2 else 0, ?_⟩
    rw [Matrix.mulVecLin_apply, YAv]
    ext i; fin_cases i <;> simp
  rw [Matrix.rank, LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fin_fun]

theorem YL (X : Matrix (Fin 2) (Fin 2) ℝ) :
    OMA.S_mo_488646.loss YA 0 X = X 1 0 ^ 2 + X 0 1 ^ 2 + (X 0 0 - X 1 1) ^ 2 := by
  simp only [OMA.S_mo_488646.loss, YAv, Fin.sum_univ_three]
  simp [Matrix.vec]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488646.main) := by
  intro h
  obtain ⟨X, hX1, hmin⟩ := h 2 3 (by norm_num) (by norm_num) YA YArank 0
  have hpos : 0 < OMA.S_mo_488646.loss YA 0 X := by
    rw [YL]
    by_contra hn
    have a1 : X 1 0 = 0 := by nlinarith [sq_nonneg (X 1 0), sq_nonneg (X 0 1), sq_nonneg (X 0 0 - X 1 1)]
    have a2 : X 0 1 = 0 := by nlinarith [sq_nonneg (X 1 0), sq_nonneg (X 0 1), sq_nonneg (X 0 0 - X 1 1)]
    have a3 : X 1 1 = X 0 0 := by nlinarith [sq_nonneg (X 1 0), sq_nonneg (X 0 1), sq_nonneg (X 0 0 - X 1 1)]
    have hXe : X = X 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a1, a2, a3]
    by_cases hc : X 0 0 = 0
    · rw [hXe, hc, zero_smul, Matrix.rank_zero] at hX1; exact absurd hX1 (by norm_num)
    · have hu : IsUnit (X 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one]
        simp [hc]
      rw [hXe, Matrix.rank_of_isUnit _ hu] at hX1
      simp at hX1
  have hr : ((1 / 2 : ℝ) • X).rank = 1 := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors]
    · exact hX1
    · exact mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have := hmin _ hr
  rw [YL, YL] at this
  rw [YL] at hpos
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  nlinarith
