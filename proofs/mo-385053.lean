import OMAStatements.S_mo_385053
import Mathlib
open OMA.S_mo_385053

theorem OMA.solution : type_of% @OMA.S_mo_385053.main := by
  intro L _ s v hs hv hm δ hδ c d h
  by_cases hc : c = 0
  · exact ⟨fun _ => Or.inl hc, fun _ => Or.inl hc⟩
  have hsc : s c ≠ 0 := by simpa using hc
  have hn : s c * c ≠ 0 := mul_ne_zero hsc hc
  have hd : d ≠ 0 := by
    intro e
    subst d
    exact hn (by simpa using h)
  let z := d / (s c * c)
  have hz : z + s z + 1 = 0 := by
    dsimp [z]
    rw [map_div₀, map_mul, hs]
    field_simp
    linear_combination h
  have hb : v z ≤ δ := hδ.1 ⟨z, hz, rfl⟩
  have he : z * (s c * c) = d := div_mul_cancel₀ _ hn
  have hvz := hm z (s c * c) (div_ne_zero hd hn) hn
  rw [he, hm _ _ hsc hc, hv] at hvz
  constructor <;> intro H <;> apply Or.inr <;> have hh := H.resolve_left hd <;> linarith
