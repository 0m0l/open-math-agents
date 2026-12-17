import OMAStatements.S_mo_221778
import Mathlib

namespace OMA.P221778

theorem dist_eq (x y : Fin 3 → ℝ) :
    OMA.S_mo_221778.distP 3 3 x y =
      (|x 0 - y 0| ^ (3:ℕ) + |x 1 - y 1| ^ (3:ℕ) + |x 2 - y 2| ^ (3:ℕ)) ^ ((1:ℝ) / 3) := by
  unfold OMA.S_mo_221778.distP
  have h3 : (3:ℝ) = ((3:ℕ):ℝ) := by norm_num
  simp only [Fin.sum_univ_three]
  rw [h3]
  simp only [Real.rpow_natCast]

end OMA.P221778

theorem OMA.solution : type_of% @OMA.S_mo_221778.main := by
  refine ⟨![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]], fun _ => 1 / 2,
    fun _ => by norm_num, ?_, ?_⟩
  · intro i j hij
    rw [OMA.P221778.dist_eq]
    have key : ∀ S : ℝ, 1 < S → 1 < S ^ ((1:ℝ) / 3) := fun S hS =>
      Real.one_lt_rpow hS (by norm_num)
    norm_num
    apply key
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · have hinj : Function.Injective (fun t : ℝ =>
        ((![0, 0, t] : Fin 3 → ℝ), (1 + |t| ^ (3:ℕ)) ^ ((1:ℝ) / 3) - 1 / 2)) := by
      intro a b h
      have := congrArg (fun s => s.1 2) h
      simpa using this
    refine Set.infinite_of_injective_forall_mem hinj fun t => ?_
    have hge : 1 ≤ (1 + |t| ^ (3:ℕ)) ^ ((1:ℝ) / 3) :=
      Real.one_le_rpow (by have := pow_nonneg (abs_nonneg t) 3; linarith) (by norm_num)
    refine ⟨by simp only; linarith, fun i => ?_⟩
    rw [OMA.P221778.dist_eq]
    fin_cases i <;> simp
