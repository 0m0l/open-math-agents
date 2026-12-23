import OMAStatements.S_mo_111124
import Mathlib.Data.Set.Basic

theorem OMA.solution : type_of% @OMA.S_mo_111124.main := by
  constructor
  · intro Code decode ⟨c, hc⟩
    have hiff : c ∈ decode c ↔ c ∉ decode c := by
      have := Set.ext_iff.mp hc c
      exact this
    exact iff_not_self hiff
  · intro Code α ι hinj decode ⟨c, hc⟩
    have hmem : ∀ x : α, x ∈ decode c ↔ ∃ b : Code, ι b = x ∧ x ∉ decode b :=
      Set.ext_iff.mp hc
    by_cases h : ι c ∈ decode c
    · obtain ⟨b, hb, hnot⟩ := (hmem (ι c)).mp h
      have hbc : b = c := hinj hb
      subst hbc
      exact hnot h
    · exact h ((hmem (ι c)).mpr ⟨c, rfl, h⟩)
