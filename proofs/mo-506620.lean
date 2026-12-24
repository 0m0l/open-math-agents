import OMAStatements.S_mo_506620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506620.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B₀ B H₁ H₃ _ _ _ _ i r δ h1 h2
    have key : ∀ x₁ x₂ : B, r x₁ = r x₂ ↔ ∃ b : B₀, x₁ - x₂ = i b := by
      intro x y
      rw [← sub_eq_zero, ← map_sub, h1]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
    refine ⟨fun hB hH => ⟨?_, ?_⟩, key⟩
    · intro x y h
      obtain ⟨b, hb⟩ := (key x y).1 h
      rw [Subsingleton.elim b 0, map_zero, sub_eq_zero] at hb
      exact hb
    · intro y
      exact (h2 y).1 (Subsingleton.elim _ _)
  · intro B₀ B H₁ _ _ _ i r h1 h2
    have k : ∀ x : B, 2 • x ∈ i.range := by
      intro x
      apply (h1 _).1
      rw [map_nsmul]
      exact h2 _
    refine ⟨k, fun hB x => ?_⟩
    obtain ⟨b, hb⟩ := k x
    rw [← hb, Subsingleton.elim b 0, map_zero]
  · intro B₀ B H₁ _ _ _ i r h1 y _ b x hx
    have : r (i b) = 0 := (h1 _).2 ⟨b, rfl⟩
    rw [map_add, this, add_zero, hx]
