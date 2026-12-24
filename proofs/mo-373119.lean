import OMAStatements.S_mo_373119

-- Credit: @pankajarm

open OMA.S_mo_373119

namespace OMA.P_mo_373119

theorem frame_energy (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (α : E →L[ℝ] ℝ) :
    ∑ i : Fin n, (α (U (EuclideanSpace.single i (1 : ℝ)))) ^ 2 = ‖α‖ ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).map U
  simpa only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] using
    (b.norm_dual α).symm

end OMA.P_mo_373119

theorem OMA.solution : type_of% @OMA.S_mo_373119.main := by
  constructor
  · intro n E _ _ _ U α
    exact OMA.P_mo_373119.frame_energy n E U α
  · intro n Ω E _ μ _ _ _ U α
    simp_rw [OMA.P_mo_373119.frame_energy]
