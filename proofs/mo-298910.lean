import OMAStatements.S_mo_298910

open OMA.S_mo_298910
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_298910.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro f
    rw [coeff_zero_eq_eval_zero]
  · intro f
    have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have he : f.eval 1 = (f.support.card : ZMod 2) := by
      rw [eval_eq_sum, Polynomial.sum_def]
      simp only [one_pow, mul_one]
      calc
        _ = ∑ i ∈ f.support, (1 : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact h _ (mem_support_iff.mp hi)
        _ = _ := by simp
    rw [he, ZMod.natCast_eq_zero_iff_even]
  · intro f g
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod 2) (AlgebraicClosure (ZMod 2)) f g]
    simp only [not_forall, not_or, not_ne_iff]
