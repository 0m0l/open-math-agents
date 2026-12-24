import OMAStatements.S_mo_440464
import Mathlib
open OMA.S_mo_440464
theorem OMA.solution : type_of% @OMA.S_mo_440464.main := by
  have S (c : ℝ) (A : M) : totalSq (columns (c • A)) = c ^ 2 * totalSq (columns A) := by
    simp [totalSq, columns, mul_pow, Finset.mul_sum]
  refine ⟨fun A hA => ?_, fun v hv => ⟨fun i j => v j i, fun h => ?_, rfl⟩, fun B C hB hC => ⟨?_, ?_⟩, fun A x => ?_, fun A => ?_, fun A t => ?_⟩
  · have hE : 0 < totalSq (columns A) := by
      refine lt_of_le_of_ne (by unfold totalSq; positivity) (Ne.symm fun h => hA ?_)
      simp only [totalSq, columns] at h
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h
      ext i j; simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h j (Finset.mem_univ _)) i (Finset.mem_univ _)
    exact ⟨_, ⟨_, inv_ne_zero (Real.sqrt_pos.2 hE).ne', rfl⟩, by rw [S, inv_pow, Real.sq_sqrt hE.le, inv_mul_cancel₀ hE.ne']⟩
  · simp [totalSq, show v = 0 from funext fun j => funext fun i => congrFun (congrFun h i) j] at hv
  · rintro ⟨c, -, rfl⟩
    rw [S, hB, mul_one] at hC
    rcases sq_eq_one_iff.1 hC with rfl | rfl
    · simp
    · exact .inr (by ext; simp [columns])
  · rintro (h | h)
    exacts [⟨1, one_ne_zero, Matrix.ext fun i j => by simpa [columns] using congrFun (congrFun h j) i⟩, ⟨-1, by norm_num, Matrix.ext fun i j => by simpa [columns] using congrFun (congrFun h j) i⟩]
  · ext i; simp [Matrix.mulVec, dotProduct, columns, Finset.sum_apply, mul_comm]
  · rw [Matrix.det_fin_three]; simp [columns, dotProduct, Fin.sum_univ_succ, crossProduct]; ring
  · rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp [shifted, columns, Matrix.scalar_apply, dotProduct, Fin.sum_univ_succ, crossProduct, Pi.single_apply]
    ring
