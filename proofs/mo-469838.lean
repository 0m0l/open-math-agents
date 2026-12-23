import OMAStatements.S_mo_469838
import Mathlib

/-!
The three edges from the first vertex form an invertible matrix.
Its continuous determinant takes both signs on labeled tetrahedra.
-/

open OMA.S_mo_469838 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro h
  let M : (Fin 4 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun p => Matrix.of fun i j => p i.succ j - p 0 j
  let d := fun p => (M p).det
  have hd (p) : p ∈ tetrahedronRealizations ↔ d p ≠ 0 := by
    change AffineIndependent ℝ p ↔ (M p).det ≠ 0
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
    change LinearIndependent ℝ (M p).row ↔ (M p).det ≠ 0
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let t : ℝ → Fin 4 → Fin 3 → ℝ := fun r =>
    ![![0,0,0], ![r,0,0], ![0,1,0], ![0,0,1]]
  have ht (r : ℝ) : d (t r) = r := by
    norm_num [d, M, t, Matrix.det_fin_three, Fin.succ]
    change r * (1 - 0) = r
    simp
  have hc : Continuous d := by
    simp only [d, M, Matrix.det_fin_three, Matrix.of_apply]
    fun_prop
  have hn := (hd (t (-1))).mpr (by rw [ht]; norm_num)
  have hp := (hd (t 1)).mpr (by rw [ht]; norm_num)
  obtain ⟨p, hp', he⟩ := h.2.intermediate_value hn hp hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (d (t (-1))) (d (t 1)) by rw [ht, ht]; constructor <;> norm_num)
  exact (hd p).mp hp' he
