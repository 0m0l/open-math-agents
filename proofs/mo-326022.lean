import OMAStatements.S_mo_326022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326022.main := by
  intro C
  refine ⟨(0, -C, 0, 3*C^2), ⟨⟨rfl, by ring, by ring, by ring⟩, fun x => by ring⟩, ?_⟩
  rintro ⟨a, b, c, d⟩ ⟨⟨h1, h2, h3, h4⟩, _⟩
  simp only at h1 h2 h3 h4
  have hb : b = -C := by linear_combination h2
  subst h1 hb
  have hc : c = 0 := by linear_combination h3
  have hd : d = 3*C^2 := by linear_combination h4
  rw [hc, hd]
