import OMAStatements.S_mo_373119
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217w3_pars373119 (n : ℕ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E) (α : E →L[ℝ] ℝ) :
    ∑ i : Fin n, (α (U (EuclideanSpace.single i (1 : ℝ)))) ^ 2 = ‖α‖ ^ 2 := by
  set β : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := α.comp (U : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
  have hβ : ‖β‖ = ‖α‖ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv α U
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm β
  have hv : ‖v‖ = ‖β‖ := LinearIsometryEquiv.norm_map _ _
  have hi : ∀ i, α (U (EuclideanSpace.single i (1 : ℝ))) = v i := by
    intro i
    have h := InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single i (1 : ℝ)) (y := β)
    rw [EuclideanSpace.inner_single_right] at h
    simp only [one_mul, conj_trivial] at h
    rw [h]
    rfl
  simp_rw [hi]
  rw [← hβ, ← hv, EuclideanSpace.real_norm_sq_eq]

theorem OMA.solution : type_of% @OMA.S_mo_373119.main := by
  refine ⟨fun n E _ _ _ U α => OMA.x217w3_pars373119 n E U α, ?_⟩
  intro n Ω E _ μ _ _ _ U α
  have key : ∀ ω t, ∑ i : Fin n, (α ω t (U ω t (EuclideanSpace.single i (1 : ℝ)))) ^ 2 =
      ‖α ω t‖ ^ 2 := fun ω t => OMA.x217w3_pars373119 n E (U ω t) (α ω t)
  simp only [key]
