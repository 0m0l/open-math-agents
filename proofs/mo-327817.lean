import OMAStatements.S_mo_327817
import Mathlib
-- Credit: @pankajarm

theorem OMA.minSV_bound_aux (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (hn : 1 ≤ n)
    (A : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (lam : 𝕜) :
    ‖lam‖ - ‖A‖ ≤ OMA.S_mo_327817.minSingularValue 𝕜 (A + lam • ContinuousLinearMap.id 𝕜 _) := by
  unfold OMA.S_mo_327817.minSingularValue
  apply le_csInf
  · refine ⟨_, EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : 𝕜), ?_, rfl⟩
    simp
  · rintro r ⟨v, hv, rfl⟩
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply]
    have h1 : ‖A v‖ ≤ ‖A‖ := by
      have := A.le_opNorm v
      rwa [hv, mul_one] at this
    have h2 : ‖lam • v‖ = ‖lam‖ := by rw [norm_smul, hv, mul_one]
    have h3 : ‖lam • v‖ ≤ ‖A v + lam • v‖ + ‖A v‖ := by
      have : lam • v = (A v + lam • v) - A v := by abel
      calc ‖lam • v‖ = ‖(A v + lam • v) - A v‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_327817.main :=
  ⟨fun n hn A lam => OMA.minSV_bound_aux ℝ n hn A lam,
   fun n hn A lam => OMA.minSV_bound_aux ℂ n hn A lam⟩
