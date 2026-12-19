import OMAStatements.S_mo_320157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨n, r, hn⟩ := hP.2.2 e e
  have hf : Function.IsFixedPt T (e, e) := (he e).1
  rw [hf.iterate n] at hn
  exact (Prod.mk.inj hn).1
