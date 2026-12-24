import OMAStatements.S_mo_173500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173500.main := by
  intro G E _ _ a b c hc s hs
  have hd : a s - b s ≠ 0 := sub_ne_zero.mpr hs
  have key : ∀ g, c g + (-(c s / (a s - b s))) * (a g - b g) = (c (s*g) - c (g*s)) / (a s - b s) := by
    intro g
    rw [hc, hc]
    field_simp
    ring
  refine ⟨-(c s / (a s - b s)), ?_, ?_, key, ?_⟩
  · field_simp
    ring
  · intro u hu
    field_simp
    linear_combination hu
  · constructor
    · rintro ⟨u, hu⟩ g
      have h1 : u = -(c s / (a s - b s)) := by
        have := hu s
        field_simp
        linear_combination this
      have h2 := key g
      rw [← h1, hu g, eq_comm, div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact sub_eq_zero.mp h2
      · exact absurd h2 hd
    · intro h
      refine ⟨-(c s / (a s - b s)), fun g => ?_⟩
      rw [key g, h g, sub_self, zero_div]
