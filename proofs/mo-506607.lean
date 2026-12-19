import OMAStatements.S_mo_506607
import Mathlib
open OMA.S_mo_506607 TrivSqZeroExt
theorem OMA.solution : type_of% @OMA.S_mo_506607.main := by
  intro k _
  constructor
  · intro R _ _ _ f
    apply TrivSqZeroExt.algHom_ext
    intro x
    have h : IsNilpotent (f (inr x)) := ⟨2, by rw [← map_pow, pow_two, inr_mul_inr, map_zero]⟩
    simpa using h.eq_zero
  · refine ⟨AlgHom.id k _, (Algebra.ofId k (D k)).comp (fstHom k k k), ?_, ?_⟩
    · intro h
      have e := DFunLike.congr_fun h (inr (1:k))
      simpa using congrArg TrivSqZeroExt.snd e
    · apply AlgHom.ext
      intro z
      simp
