import OMAStatements.S_mo_409747
import Mathlib

open OMA.S_mo_409747

theorem OMA.solution : type_of% @OMA.S_mo_409747.main := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [fmul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [fmul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
