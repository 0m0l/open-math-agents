import OMAStatements.S_mo_506620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506620.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Gysin bijectivity when B_0 = H_3 = 0, and exact coset fiber in general
    intro B₀ B H₁ H₃ _ _ _ _ i r δ hex1 hex2
    constructor
    · intro hB0 hH3
      constructor
      · intro x₁ x₂ heq
        have h0 : r (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
        obtain ⟨b, hb⟩ := (hex1 (x₁ - x₂)).mp h0
        have hb0 : b = 0 := Subsingleton.elim b 0
        rw [hb0, map_zero] at hb
        exact sub_eq_zero.mp hb.symm
      · intro y
        exact (hex2 y).mp (Subsingleton.elim (δ y) 0)
    · intro x₁ x₂
      constructor
      · intro heq
        have h0 : r (x₁ - x₂) = 0 := by rw [map_sub, heq, sub_self]
        obtain ⟨b, hb⟩ := (hex1 (x₁ - x₂)).mp h0
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, hb⟩
        have h0 : r (x₁ - x₂) = 0 := (hex1 (x₁ - x₂)).mpr ⟨b, hb.symm⟩
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
  · -- 2. 2-torsion propagation through Gysin sequence
    intro B₀ B H₁ _ _ _ i r hex htor
    have hmem : ∀ x : B, 2 • x ∈ i.range := fun x ↦
      (hex (2 • x)).mp (by rw [map_nsmul, htor (r x)])
    refine ⟨hmem, fun hB0 x ↦ ?_⟩
    obtain ⟨b, hb⟩ := hmem x
    rw [Subsingleton.elim b 0, map_zero] at hb
    exact hb.symm
  · -- 3. Translation invariance of residue under constant Brauer classes
    intro B₀ B H₁ _ _ _ i r hex y _ b x hx
    rw [map_add, hx, (hex (i b)).mpr ⟨b, rfl⟩, add_zero]
