import OMAStatements.S_mo_345980
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_345980

theorem OMA.x217_equiv (G : Type) [Group G] (P : Subgroup G) (Y : Type) [MulAction P Y] :
    Equivalence (balancedRel G P Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g, y⟩
    exact ⟨1, by simp, by simp⟩
  · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
    refine ⟨p⁻¹, ?_, ?_⟩
    · rw [← h1]; simp [mul_assoc]
    · rw [h2, inv_smul_smul]
  · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨g₃, y₃⟩ ⟨p, h1, h2⟩ ⟨q, h3, h4⟩
    refine ⟨p * q, ?_, ?_⟩
    · rw [← h3, ← h1]; simp [mul_assoc]
    · rw [h2, h4, mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_345980.main := by
  intro G _ P Y _
  refine ⟨OMA.x217_equiv G P Y, ?_⟩
  let S := Setoid.mk (balancedRel G P Y) (OMA.x217_equiv G P Y)
  refine ⟨fun g => Quotient.map (fun a : G × Y => (g * a.1, a.2)) ?_, ?_, ?_, ?_⟩
  · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
    exact ⟨p, by simp only; rw [mul_assoc, h1], h2⟩
  · intro g g' y; rfl
  · intro q
    induction q using Quotient.inductionOn with
    | h a => simp [Quotient.map_mk]
  · intro g₁ g₂ q
    induction q using Quotient.inductionOn with
    | h a => simp [Quotient.map_mk, mul_assoc]
