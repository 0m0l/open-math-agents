import OMAStatements.S_mo_311947
import Mathlib
open OMA.S_mo_311947 MvPolynomial Finsupp
private lemma ht (N : ℕ) (h : 0 < N) (i : Fin 3) : height (F N i) = N := by
  classical
  have e : single i 1 + single (1 : Fin 3) 1 ≠ single i 1 + single 0 (1 : ℕ) := by simp [single_left_inj]
  have : F N i = monomial (single i 1 + single 1 1) (N : ℤ) - monomial (single i 1 + single 0 1) (N : ℤ) := by
    simp only [F, mul_sub, X, C_mul_monomial, monomial_mul, mul_one, one_mul]
  unfold height
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) (Finset.le_sup_of_le (b := single i 1 + single 1 1) ?_ ?_)
  · simp only [coeff_sub, coeff_monomial]
    split_ifs <;> simp_all
  all_goals simp [MvPolynomial.mem_support_iff, coeff_sub, coeff_monomial, Ne.symm e, h.ne']
theorem OMA.solution : type_of% @OMA.S_mo_311947.main := by
  intro N h
  refine ⟨fun i => (isHomogeneous_X _ _).mul ((isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _))), ?_, by simpa only [ht N h] using Finset.sup_const (Finset.univ_nonempty (α := Fin 3)) N, fun a b hab => by simpa [point] using congrFun hab 2, fun k hk => ⟨by simp [point], fun i => ?_, fun i => by simp [F, point]⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [F, ← smul_mul_assoc, ← Finset.sum_mul] at hg
    exact Fintype.linearIndependent_iff.mp (linearIndependent_X (Fin 3) ℤ) g ((mul_eq_zero.mp hg).resolve_right (mul_ne_zero (by simp [h.ne']) (sub_ne_zero.mpr (by simp)))) i
  · change _ ≠ 0 ∧ _ < 6*N
    by_cases hi : i = 2
    · simp only [point, if_pos hi, ← Nat.cast_succ, Int.natAbs_natCast]; constructor <;> omega
    · simp [point, hi]; omega
