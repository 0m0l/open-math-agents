import OMAStatements.S_mo_120270
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120270.main := by
  intro Z W A B p q f hp hq
  constructor
  · rintro ⟨g, hg⟩ z z'
    rw [← hg, ← hg, g.apply_eq_iff_eq]
  · intro h
    choose sp hsp using hp
    choose sq hsq using hq
    refine ⟨⟨fun a => q (f (sp a)), fun b => p (f.symm (sq b)), ?_, ?_⟩, ?_⟩
    · intro a
      have : q (f (f.symm (sq (q (f (sp a)))))) = q (f (sp a)) := by simp [hsq]
      show p (f.symm (sq (q (f (sp a))))) = a
      rw [(h _ _).mpr this, hsp]
    · intro b
      have : p (f.symm (sq b)) = p (sp (p (f.symm (sq b)))) := (hsp _).symm
      show q (f (sp (p (f.symm (sq b))))) = b
      rw [← (h _ _).mp this]; simp [hsq]
    · intro z
      exact (h _ _).mp (hsp (p z))
