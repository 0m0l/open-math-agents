import OMAStatements.S_mo_214740
import Mathlib
open OMA.S_mo_214740 Matrix
open scoped Matrix
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214740.main) := by
  intro h
  let U : Set (E 2) := {x | x 0 < 1}
  have ho : IsOpen U := isOpen_lt (continuous_apply _) continuous_const
  have hc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change a * x 0 + b * y 0 < 1
    change x 0 < 1 at hx
    change y 0 < 1 at hy
    rcases eq_or_lt_of_le ha with hh | hh
    · subst a
      simp at hab
      simpa [hab] using hy
    · nlinarith [mul_lt_mul_of_pos_left hx hh, mul_le_mul_of_nonneg_left hy.le hb]
  have hz : (0 : E 2) ∈ U := by change (0 : ℝ) < 1; norm_num
  obtain ⟨r, hr, H⟩ := h 2 le_rfl U ho (hc.isConnected ⟨0,hz⟩) hz
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(2/r); 0, 1]
  let v : E 2 := ![1,r/2]
  have hd : A.det = 1 := by simp [A, det_fin_two]
  have he : S_mo_214740.sq A (Pi.single (0 : Fin 2) 1) = 1 := by norm_num [S_mo_214740.sq,A,dotProduct,mulVec,Fin.sum_univ_two,Pi.single_apply]
  have hv : S_mo_214740.sq A v < r^2 := by
    have heq : (2/r)*(r/2) = 1 := by field_simp
    simp [S_mo_214740.sq,A,v,mulVec,dotProduct,Fin.sum_univ_two,heq]
    nlinarith [sq_pos_of_pos hr]
  have bad := H A hd he v hv 1 ⟨zero_le_one,le_rfl⟩
  simpa [U,v] using bad
