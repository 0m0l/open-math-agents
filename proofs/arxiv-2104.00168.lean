import OMAStatements.S_arxiv_2104_00168
import Mathlib
theorem hq2aux_2104_mem (A X : OMA.S_arxiv_2104_00168.Mat₂) :
    X ∈ OMA.S_arxiv_2104_00168.centralizer A ↔ A * X = X * A := by
  simp [OMA.S_arxiv_2104_00168.centralizer, sub_eq_zero]

def hq2aux_2104_J : (Fin 2 → ℂ) →ₗ[ℂ] OMA.S_arxiv_2104_00168.Mat₂ where
  toFun v := !![v 0, v 1; 0, v 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have hr : LinearMap.range (Matrix.diagonalLinearMap (Fin 2) ℂ ℂ) =
        OMA.S_arxiv_2104_00168.centralizer !![a, 0; 0, b] := by
      ext X
      rw [LinearMap.mem_range, hq2aux_2104_mem]
      constructor
      · rintro ⟨v, rfl⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, mul_comm]
      · intro h
        have h01 := congrFun (congrFun h 0) 1
        have h10 := congrFun (congrFun h 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
        have e01 : X 0 1 = 0 := by
          have : (a - b) * X 0 1 = 0 := by linear_combination h01
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (sub_eq_zero.1 h) hab
          · exact h
        have e10 : X 1 0 = 0 := by
          have : (b - a) * X 1 0 = 0 := by linear_combination h10
          rcases mul_eq_zero.1 this with h | h
          · exact absurd (sub_eq_zero.1 h).symm hab
          · exact h
        refine ⟨fun i => X i i, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, e01, e10]
    rw [← hr, LinearMap.finrank_range_of_inj (Matrix.diagonal_injective), Module.finrank_fin_fun]
  · have ht : OMA.S_arxiv_2104_00168.centralizer (a • (1 : OMA.S_arxiv_2104_00168.Mat₂)) = ⊤ := by
      ext X
      simp only [Submodule.mem_top, iff_true]
      rw [hq2aux_2104_mem]
      simp
    rw [ht, finrank_top, Module.finrank_matrix]
    simp
  · have hinj : Function.Injective hq2aux_2104_J := by
      intro v w h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 0) 1
      simp [hq2aux_2104_J] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    have hr : LinearMap.range hq2aux_2104_J =
        OMA.S_arxiv_2104_00168.centralizer !![a, 1; 0, a] := by
      ext X
      rw [LinearMap.mem_range, hq2aux_2104_mem]
      constructor
      · rintro ⟨v, rfl⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hq2aux_2104_J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · intro h
        have h00 := congrFun (congrFun h 0) 0
        have h01 := congrFun (congrFun h 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
        refine ⟨![X 0 0, X 0 1], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hq2aux_2104_J]
        · linear_combination -h00
        · linear_combination -h01
    rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
