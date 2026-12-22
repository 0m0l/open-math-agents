import OMAStatements.S_mo_409077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  rintro X ⟨x⟩ ⟨del, copy, hnat, hcopy⟩
  have hdel : ∀ (Y : Type) (y : Y) (u : PUnit), ¬ del Y y u := by
    intro Y y u h
    have e := hnat Y Y (fun _ _ => False)
    have h2 : OMA.S_mo_409077.comp (fun (_ : Y) (_ : Y) => False) (del Y) y u := by
      rw [e]
      exact h
    obtain ⟨b, hb, _⟩ := h2
    exact hb
  obtain ⟨p, _, hp, _⟩ := (hcopy x x).mpr rfl
  exact hdel X p.1 PUnit.unit hp
