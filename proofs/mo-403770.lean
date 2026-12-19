import OMAStatements.S_mo_403770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403770.main := by
  intro ℓ _ G A _ _ ρ hs q n v h
  let uA : GL (Fin 2) (PadicInt ℓ) := ⟨!![1,1;0,1], !![1,-1;0,1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  let uB : GL (Fin 2) (PadicInt ℓ) := ⟨!![1,0;1,1], !![1,0;-1,1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  obtain ⟨g1, hg1⟩ := hs uA
  obtain ⟨g2, hg2⟩ := hs uB
  have hk : g1 * g2 * g1⁻¹ * g2⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_comm (q g1) (q g2)]
    group
  have h1 := h _ hk
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg1, hg2] at h1
  have hval : ((uA * uB * uA⁻¹ * uB⁻¹ : GL (Fin 2) (PadicInt ℓ)).val)
      = !![3,-1;1,0] := by
    show !![1,1;0,1] * !![1,0;1,1] * !![1,-1;0,1] * !![1,0;-1,1] = _
    simp [Matrix.mul_fin_two]
    norm_num
  rw [hval] at h1
  have e1 := congrFun h1 0
  have e2 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, map_ofNat] at e1 e2
  funext i
  fin_cases i
  · simp
    linear_combination e1 - e2
  · simp
    linear_combination e1 - 2 * e2
