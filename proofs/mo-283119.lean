import OMAStatements.S_mo_283119
import Mathlib

-- Problem: mo-283119
-- Upstream: https://mathoverflow.net/questions/283119
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_283119.main := by
  intro E F A B C D _ _ _ _ _ _ _ _ _ _ _ _ L Z T d hZ hT
  obtain ⟨Q, hQ, hQ'⟩ := hZ
  obtain ⟨R, hR, hR'⟩ := hT
  let P := d.η_Z.comp (Q.comp d.β_Z) + d.η_t.comp (R.comp d.β_t)
  have right : IsCompactOperator (L.comp P - ContinuousLinearMap.id ℝ F : F → F) := by
    have hz := (d.comm_right_Z.comp_clm (Q.comp d.β_Z)).add
      ((hQ.comp_clm d.β_Z).clm_comp d.η_Z')
    have ht := (d.comm_right_t.comp_clm (R.comp d.β_t)).add
      ((hR.comp_clm d.β_t).clm_comp d.η_t')
    rw [← d.partition_F]
    convert hz.add ht using 1
    · rfl
    funext x
    simp [P, Function.comp_apply]
    abel
  have left : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E : E → E) := by
    have hz := (d.comm_left_Z.clm_comp (d.η_Z.comp Q)).add
      ((hQ'.comp_clm d.β_Z').clm_comp d.η_Z)
    have ht := (d.comm_left_t.clm_comp (d.η_t.comp R)).add
      ((hR'.comp_clm d.β_t').clm_comp d.η_t)
    rw [← d.partition_E]
    convert hz.add ht using 1
    · rfl
    funext x
    simp [P, Function.comp_apply]
    abel
  refine ⟨⟨P, right, left⟩, FiniteDimensional.of_isCompactOperator_id ?_⟩
  let K := LinearMap.ker L.toLinearMap
  have h : IsCompactOperator (K.subtypeL : K → E) := by
    convert left.neg.comp_clm K.subtypeL using 1
    · rfl
    funext x
    have hx : L x = 0 := x.property
    simp [hx]
  exact h.codRestrict (fun x => x.property) L.isClosed_ker
