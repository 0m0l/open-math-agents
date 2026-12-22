import OMAStatements.S_mo_450033
import Mathlib

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  have key := h (Fin 0 → ℝ) (((Fin 0 → ℝ) ⊕ (Fin 0 → ℝ)) ⊕ (Fin 0 → ℝ)) (Sum.inr 0)
    (Diffeomorph.sumCongr
      (Diffeomorph.sumComm 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) ∞ (Fin 0 → ℝ))
      (Diffeomorph.refl 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) ∞)) rfl
    (fun n => ContinuousMultilinearMap.ext fun _ => Subsingleton.elim _ _)
    (Sum.inl (Sum.inl 0))
  rw [Diffeomorph.sumCongr_coe, Diffeomorph.sumComm_coe] at key
  simp at key
