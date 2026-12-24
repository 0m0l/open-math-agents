import OMAStatements.S_mo_364448
import Mathlib.Algebra.BigOperators.Fin

-- Credit: @pankajarm

open OMA.S_mo_364448

namespace OMA.P_mo_364448

theorem ordered_sum (f : ℝ → ℝ) (hf : Continuous f) (m : ℕ)
    (x : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, ∫ s in x i.castSucc..x i.succ, f s) =
      ∫ s in x 0..x (Fin.last m), f s := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change
        (∑ i : Fin m, ∫ s in x i.castSucc.castSucc..x i.succ.castSucc, f s) +
          (∫ s in x (Fin.last m).castSucc..x (Fin.last (m + 1)), f s) =
            ∫ s in x 0..x (Fin.last (m + 1)), f s
      rw [ih (fun i => x i.castSucc)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem permuted_sum (f : ℝ → ℝ) (hf : Continuous f) (m : ℕ)
    (x : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin m)) :
    (∑ i : Fin m, ∫ s in x (σ i).castSucc..x (σ i).succ, f s) =
      ∫ s in x 0..x (Fin.last m), f s :=
  (Equiv.sum_comp σ (fun i => ∫ s in x i.castSucc..x i.succ, f s)).trans
    (ordered_sum f hf m x)

end OMA.P_mo_364448

open OMA.P_mo_364448

theorem OMA.solution : type_of% @OMA.S_mo_364448.main := by
  constructor
  · intro m x κ σ hκ
    refine ⟨?_, permuted_sum κ hκ m x σ, permuted_sum _ hκ.abs m x σ⟩
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      permuted_sum (fun _ => (1 : ℝ)) continuous_const m x σ
  · intro m x c σ
    constructor
    · intro i
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        permuted_sum (fun _ => c) continuous_const m x σ
