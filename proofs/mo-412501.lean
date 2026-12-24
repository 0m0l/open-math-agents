import OMAStatements.S_mo_412501
import Mathlib

-- Credit: @pankajarm

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨(Polynomial.C v.1, Polynomial.C v.2), ?_⟩
    simp [OMA.S_mo_412501.evaluate]
  · intro a b s
    simp [OMA.S_mo_412501.evaluate, OMA.S_mo_412501.sectionAction,
      OMA.S_mo_412501.fiberAction]
  · rintro ⟨f, hf, heq⟩
    have h1 := heq 1 0 (0, 1)
    have hv : OMA.S_mo_412501.fiberAction 1 0 (0, 1) = (0, 1) := by
      simp [OMA.S_mo_412501.fiberAction]
    rw [hv] at h1
    have h2 : (f (0, 1)).2 = 0 := by
      have := congrArg Prod.fst h1
      simp [OMA.S_mo_412501.sectionAction] at this
      exact this
    have h3 := hf (0, 1)
    have := congrArg Prod.snd h3
    simp [OMA.S_mo_412501.evaluate, h2] at this
