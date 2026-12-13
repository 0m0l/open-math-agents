import OMAStatements.S_mo_349006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e hcomp P
  have key : ∀ x (v : J x), sym x (d x v) = e x v := fun x v => by
    rw [← LinearMap.comp_apply, hcomp x]; rfl
  have h1 : (∃ q : ∀ x, J x →ₗ[ℝ] F x, ∀ u x, P u x = q x (j u x)) ↔
      (∃ Q : ∀ x, S x →ₗ[ℝ] F x, ∀ u x, P u x = Q x (e x (j u x))) := by
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨fun x => (q x).comp (e x).symm.toLinearMap, fun u x => by simp [hq]⟩
    · rintro ⟨Q, hQ⟩
      exact ⟨fun x => (Q x).comp (e x).toLinearMap, fun u x => by simp [hQ]⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨fun x => (Q x).comp (sym x), fun u x => by simp [hQ, key]⟩
  · rintro ⟨T, hT⟩
    refine ⟨fun x => (T x).comp ((d x).comp (e x).symm.toLinearMap), fun u x => ?_⟩
    simp [hT]
