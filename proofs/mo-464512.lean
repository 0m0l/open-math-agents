import OMAStatements.S_mo_464512
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_464512

theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  intro k A _ _ _ D₁ D₂ D₃ h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [h2 a b, h1 a b, map_add, map_add, h1, h1, h2, h2]
    noncomm_ring
  · ext a
    simp [OMA.S_mo_464512.comm]
  · ext a
    simp only [OMA.S_mo_464512.comm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub]
    noncomm_ring
