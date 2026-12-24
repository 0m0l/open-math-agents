import OMAStatements.S_mo_337304

open OMA.S_mo_337304
open scoped BigOperators TensorProduct
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_337304.main := by
  classical
  intro I R V _ _ _ _ _ simple weight root H E F v hv hC hR hCL hRL
  have hnon (α : R) (ha : α ∈ simple) (hn : weightPair weight (root α) ≠ 0) :
      alternatingTensor F v α ≠ 0 := by
    intro hz
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    have h := congrArg (TensorProduct.map (E α) φ) hz
    simp [alternatingTensor, hR, hRL α ha, hφ, TensorProduct.smul_tmul'] at h
    have h' := congrArg (TensorProduct.rid ℂ V) h
    simp at h'
    exact hn (h'.resolve_right hv)
  have hdiag (α : R) (ha : α ∈ simple) (i : I) :
      diagonalAction (H i) (alternatingTensor F v α) =
        (2 * weight i - root α i) • alternatingTensor F v α := by
    simp only [diagonalAction, alternatingTensor, LinearMap.add_apply, map_sub,
      TensorProduct.map_tmul, LinearMap.id_apply, hC, hCL α ha,
      TensorProduct.tmul_smul]
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have hrdiag (α : R) (ha : α ∈ simple) (β : R) :
      diagonalAction (E β) (alternatingTensor F v α) = 0 := by
    by_cases hb : β = α
    all_goals
      simp [diagonalAction, alternatingTensor, hR, hRL α ha, hb,
        TensorProduct.smul_tmul']
  have hc (α : R) (ha : α ∈ simple) :
      crossCasimir H E F (alternatingTensor F v α) =
        (weightPair weight weight - 2 * weightPair weight (root α)) •
          alternatingTensor F v α := by
    have hH (i : I) :
        TensorProduct.map (H i) (H i) (alternatingTensor F v α) =
          (weight i * (weight i - root α i)) • alternatingTensor F v α := by
      simp only [alternatingTensor, map_sub, TensorProduct.map_tmul, hC, hCL α ha,
        TensorProduct.smul_tmul_smul, smul_sub]
      rw [mul_comm (weight i - root α i)]
    have hEF (β : R) :
        (TensorProduct.map (E β) (F β) + TensorProduct.map (F β) (E β))
          (alternatingTensor F v α) =
        if β = α then -(weightPair weight (root α) • alternatingTensor F v α) else 0 := by
      by_cases hb : β = α
      · subst β
        simp only [alternatingTensor, LinearMap.add_apply, map_sub, TensorProduct.map_tmul,
          hR, hRL α ha, if_pos rfl, zero_tmul, tmul_zero, zero_sub, sub_zero,
          TensorProduct.tmul_smul, if_true]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        rw [smul_sub, neg_sub]
        abel
      · simp [alternatingTensor, hR, hRL α ha, hb]
    simp only [crossCasimir, LinearMap.add_apply, LinearMap.sum_apply, hH, hEF]
    rw [← Finset.sum_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hs : (∑ i, weight i * (weight i - root α i)) =
        weightPair weight weight - weightPair weight (root α) := by
      simp [weightPair, mul_sub, Finset.sum_sub_distrib]
    rw [hs]
    module
  constructor
  · intro α ha hn
    exact ⟨hnon α ha hn, hdiag α ha, hrdiag α ha, hc α ha⟩
  · constructor
    · intro h α ha hn
      rw [hc α ha, h α ha hn, sub_self, zero_smul]
    · intro h α ha hn
      have hz := h α ha hn
      rw [hc α ha] at hz
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hnon α ha hn))
