import OMAStatements.S_mo_483253
import Mathlib

-- Problem: mo-483253
-- Upstream: https://mathoverflow.net/questions/483253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_483253
open OMA.S_mo_483253

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma finite_of_pairing (e : Y ≃L[ℝ] StrongDual ℝ X)
    (U : Submodule ℝ X) (V : Submodule ℝ Y) [FiniteDimensional ℝ V]
    (h : ∀ x : U, (∀ y : V, e y x = 0) → ∀ y : Y, e y x = 0) :
    FiniteDimensional ℝ U := by
  let B : V →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
    { toFun := fun y => (e y).toLinearMap.comp U.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply FiniteDimensional.of_injective B.flip
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro f
  obtain ⟨y, rfl⟩ := e.surjective f
  exact h x (fun z => LinearMap.congr_fun hx z) y

lemma transfer (e : Y ≃L[ℝ] StrongDual ℝ X) (h : Decomposable X) :
    Decomposable Y := by
  obtain ⟨P, hp, hr, hk⟩ := h
  let D : StrongDual ℝ X →L[ℝ] StrongDual ℝ X := ContinuousLinearMap.precomp ℝ P
  let Q := e.symm.toContinuousLinearMap.comp (D.comp e.toContinuousLinearMap)
  have he (y : Y) : e (Q y) = (e y).comp P := e.apply_symm_apply (D (e y))
  have hi (x : X) : P (P x) = P x := DFunLike.congr_fun hp x
  have hq : Q.comp Q = Q := by
    apply ContinuousLinearMap.ext
    intro y
    apply e.injective
    change e (Q (Q y)) = e (Q y)
    rw [he, he]
    ext x
    simp only [ContinuousLinearMap.comp_apply, hi]
  refine ⟨Q, hq, ?_, ?_⟩
  · intro hf
    apply hr
    apply finite_of_pairing e _ (LinearMap.range Q.toLinearMap)
    intro x hx y
    have fix : P x = x := by
      obtain ⟨z, hz⟩ := x.property
      change P z = x at hz
      rw [← hz, hi]
    have hz : e (Q y) x = 0 := hx ⟨Q y, y, rfl⟩
    rwa [he, ContinuousLinearMap.comp_apply, fix] at hz
  · intro hf
    apply hk
    apply finite_of_pairing e _ (LinearMap.ker Q.toLinearMap)
    intro x hx y
    have hy : Q (y - Q y) = 0 := by
      rw [map_sub, show Q (Q y) = Q y from DFunLike.congr_fun hq y, sub_self]
    have hz : e (y - Q y) x = 0 := hx ⟨y - Q y, hy⟩
    have hx0 : P x = 0 := x.property
    simpa only [map_sub, sub_apply, he,
      ContinuousLinearMap.comp_apply, hx0, map_zero, sub_zero] using hz

end OMA.Aux_mo_483253

theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  intro X _ _ hs
  exact ⟨OMA.Aux_mo_483253.transfer (ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)),
    OMA.Aux_mo_483253.transfer
      (LinearIsometryEquiv.ofSurjective _ hs).toContinuousLinearEquiv⟩
