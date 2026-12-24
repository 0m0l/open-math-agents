import OMAStatements.S_mo_23884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F hF
  simp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply le_sInf
    rintro z ⟨w, hw, rfl⟩
    exact sInf_le ⟨w, hxy.trans hw, rfl⟩
  · intro x
    exact sInf_le ⟨x, Relation.ReflTransGen.refl, rfl⟩
  · intro G hG hW hGF x
    apply le_sInf
    rintro z ⟨y, hy, rfl⟩
    have : G x ≤ G y := by
      induction hy with
      | refl => exact le_rfl
      | tail _ hs ih =>
        rcases hs with h | h
        · exact ih.trans (hG h)
        · exact ih.trans (hW _ _ h).ge
    exact this.trans (hGF y)
