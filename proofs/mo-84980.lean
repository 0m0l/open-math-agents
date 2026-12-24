import OMAStatements.S_mo_84980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84980.main := by
  intro K L P A _ _ _ _ j s q ρ hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨r, hr⟩
    exact ⟨r.comp s, fun k => hr k⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨τ.comp q, fun k => by simp [hs, hτ]⟩
  · intro τ hτ
    refine ⟨τ.comp q, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      simp [hp]
    · intro l
      simp [hs]
    · intro k
      simp [hs, hτ]
    · rintro r ⟨h1, h2, _⟩
      ext p
      have h := h1 (p * (s (q p))⁻¹) (by simp [hs])
      rw [map_mul, map_inv, h2, mul_inv_eq_one] at h
      exact h
