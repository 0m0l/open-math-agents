import OMAStatements.S_mo_410460
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410460.main := by
  intro E Y _ _ _ _ F D e₁ e₂ P₁ P₂ hF0 hF he1 he2 hd1 hd2 hP1 hP2 hdP1 hdP2
  have key : ∀ (e : E → E) (P : E → Y →L[ℝ] Y), e 0 = 0 →
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0 → P 0 = ContinuousLinearMap.id ℝ Y →
      DifferentiableAt ℝ P 0 → HasFDerivAt (fun ξ => P ξ (F (e ξ))) D 0 := by
    intro e P he0 hde hP0 hdP
    have hu : HasFDerivAt (fun ξ => F (e ξ)) (D.comp (ContinuousLinearMap.id ℝ E)) 0 := by
      have := hF
      rw [← he0] at this
      exact this.comp 0 hde
    have := hdP.hasFDerivAt.clm_apply hu
    convert this using 1
    ext v
    simp [hP0, he0, hF0]
  exact ⟨key e₁ P₁ he1 hd1 hP1 hdP1, key e₂ P₂ he2 hd2 hP2 hdP2⟩
