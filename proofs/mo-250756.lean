import OMAStatements.S_mo_250756
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Lattice.Fold

open OMA.S_mo_250756

theorem OMA.solution : type_of% @OMA.S_mo_250756.main := by
  intro n y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold lOneNorm
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j => |y j|) hi) (abs_nonneg _)
  · obtain ⟨j, hj, hmax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |y i|)
    let x : Fin (n + 1) → ℝ := fun i => if i = j then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · unfold lOneNorm
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [x]
      · intro i _ hij
        simp [x, hij]
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simpa [x, lInfNorm] using hmax.symm
      · intro i _ hij
        simp [x, hij]
  · intro x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hx i) (abs_nonneg (y i))
  · let x : Fin (n + 1) → ℝ := fun i => if 0 ≤ y i then 1 else -1
    refine ⟨x, ?_, ?_⟩
    · intro i
      by_cases h : 0 ≤ y i <;> simp [x, h]
    · have hterm (i : Fin (n + 1)) : x i * y i = |y i| := by
        by_cases h : 0 ≤ y i
        · simp [x, h, abs_of_nonneg h]
        · simp [x, h, abs_of_neg (lt_of_not_ge h)]
      simp only [hterm, lOneNorm]
      exact abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (y i))
