import OMAStatements.S_mo_501430

/-!
Source: https://mathoverflow.net/questions/501430
Credit: @Kay0k1

Conditional finite retract criterion at the level of hom sets. If maps out of a finite model commute with a comparison map (for example the filtered colimit comparison), so do maps out of a retract via natural precomposition. No specific chromatic retract constructed.
-/

open OMA.S_mo_501430

theorem OMA.solution : type_of% @OMA.S_mo_501430.main := by
  intro A B C D i r j s f g ri sj h k hg
  constructor
  · intro a b e
    exact ri.injective (hg.1 (by rw [h, h, e]))
  · intro c
    obtain ⟨b,hb⟩ := hg.2 (j c)
    exact ⟨r b, by rw [k, hb, sj c]⟩
