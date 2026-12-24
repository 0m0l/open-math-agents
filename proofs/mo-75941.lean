-- Upstream: statements/mo-75941.lean (declaration OMA.S_mo_75941.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_75941
import Mathlib

open OMA.S_mo_75941

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN ϑ hϑ
  refine ⟨{ carrier := {g | ∀ h : N, ϑ ⟨g * h.1 * g⁻¹, hN.conj_mem h.1 h.2 g⟩ = ϑ h},
            mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun g => Iff.rfl, ?_⟩
  · intro a b ha hb h
    exact (congrArg ϑ (Subtype.ext (by group) : (⟨a * b * h.1 * (a * b)⁻¹, hN.conj_mem h.1 h.2 (a * b)⟩ : N) = ⟨a * (b * h.1 * b⁻¹) * a⁻¹, hN.conj_mem _ (hN.conj_mem _ h.2 b) a⟩)).trans ((ha ⟨b * h.1 * b⁻¹, hN.conj_mem _ h.2 b⟩).trans (hb h))
  · intro h
    simp
  · intro a ha h
    exact (ha ⟨a⁻¹ * h.1 * a⁻¹⁻¹, hN.conj_mem _ h.2 a⁻¹⟩).symm.trans (congrArg ϑ (Subtype.ext (by group)))
  · intro y hy h
    exact hϑ h ⟨y, hy⟩
