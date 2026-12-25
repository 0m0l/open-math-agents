import OMAStatements.S_mo_81214
import Mathlib

namespace OMA_H_S
open Matrix

variable {K : Type} [Field K]

theorem diag_off (u w : K) (h : u ≠ w) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M * !![u, 0; 0, w] = !![u, 0; 0, w] * M) : M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h1 := congrFun (congrFun hM 0) 1
  have h2 := congrFun (congrFun hM 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  constructor
  · have : M 0 1 * (w - u) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3).symm h
  · have : M 1 0 * (u - w) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.1 h3) h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_81214.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ S C
    refine le_trans (Submodule.finrank_le C) ?_
    simp [Module.finrank_matrix]
  · intro K _ u w h S C
    have hC : C = Submodule.span K {(1 : Matrix (Fin 2) (Fin 2) K)} := by
      apply le_antisymm
      · intro M hM
        have h1 := hM !![u, 0; 0, w] (Set.mem_insert _ _)
        have h2 := hM !![0, 1; 1, 0] (Set.mem_insert_of_mem _ rfl)
        obtain ⟨a, b⟩ := OMA_H_S.diag_off u w h M h1
        have h3 := congrFun (congrFun h2 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h3
        rw [Submodule.mem_span_singleton]
        refine ⟨M 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [a, b, h3]
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        intro A _
        simp
    rw [hC]
    exact finrank_span_singleton one_ne_zero
  · intro K _ u w h S C
    let f : (Fin 2 → K) →ₗ[K] Matrix (Fin 2) (Fin 2) K := Matrix.diagonalLinearMap (Fin 2) K K
    have hC : C = LinearMap.range f := by
      apply le_antisymm
      · intro M hM
        have h1 := hM !![u, 0; 0, w] rfl
        obtain ⟨a, b⟩ := OMA_H_S.diag_off u w h M h1
        refine ⟨![M 0 0, M 1 1], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, a, b]
      · rintro M ⟨d, rfl⟩ A hA
        rw [Set.mem_singleton_iff] at hA
        subst hA
        ext i j
        fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [hC, LinearMap.finrank_range_of_inj]
    · simp
    · intro x y hxy
      exact Matrix.diagonal_injective hxy
  · intro K _ S hS C
    have hC : C = ⊤ := by
      rw [eq_top_iff]
      intro M _ A hA
      obtain ⟨c, rfl⟩ := hS A hA
      simp
    rw [hC, finrank_top]
    simp [Module.finrank_matrix]
