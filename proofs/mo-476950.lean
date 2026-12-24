import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have hpf : p.comp f = p := by
    show (f.comp g).comp f = f.comp g
    rw [sSupHom.comp_assoc, ← hfg, ← sSupHom.comp_assoc, hf]
  have hpg : p.comp g = p := by
    show (f.comp g).comp g = f.comp g
    rw [sSupHom.comp_assoc, hg]
  have hpp : p.comp p = p := by
    show p.comp (f.comp g) = p
    rw [← sSupHom.comp_assoc, hpf, hpg]
  refine ⟨hpp, ?_, hpf, hpg, fun Y _ q => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨?_, ?_⟩⟩⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      constructor
      · show f (f (g y)) = f (g y)
        have := congrArg (fun h : sSupHom X X => h (g y)) hf
        exact this
      · show g (f (g y)) = f (g y)
        have := congrArg (fun h : sSupHom X X => h (g y)) hfg
        have h2 := congrArg (fun h : sSupHom X X => h y) hg
        simp only [sSupHom.comp_apply] at this h2
        rw [← this, h2]
    · rintro ⟨h1, h2⟩
      exact ⟨x, by show f (g x) = x; rw [h2, h1]⟩
  · show q.comp (f.comp g) = q
    rw [← sSupHom.comp_assoc, h1, h2]
  · rw [← h, sSupHom.comp_assoc, hpf]
  · rw [← h, sSupHom.comp_assoc, hpg]
