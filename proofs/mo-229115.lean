import OMAStatements.S_mo_229115
import Mathlib

/-!
Given `φ : F A ⟶ B`, take `ψ = -(s ≫ φ) - s ≫ F (s ≫ φ) ≫ β`. Since `F β ≫ β = 0`, the second
summand dies in `F ψ ≫ β`, which is `-(F (s ≫ φ) ≫ β)`; and since `α ≫ s = 𝟙`,
`α ≫ ψ = -φ - F (s ≫ φ) ≫ β`. The difference is `φ`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_229115.main := by
  intro C _ _ F _ A B α β s hs hβ φ
  have e1 : F.map (-(s ≫ φ) - s ≫ F.map (s ≫ φ) ≫ β) ≫ β = -(F.map (s ≫ φ) ≫ β) := by
    simp [hβ]
  have e2 : α ≫ (-(s ≫ φ) - s ≫ F.map (s ≫ φ) ≫ β) = -φ - F.map (s ≫ φ) ≫ β := by
    simp [reassoc_of% hs]
  refine ⟨-(s ≫ φ) - s ≫ F.map (s ≫ φ) ≫ β, ?_⟩
  show F.map (-(s ≫ φ) - s ≫ F.map (s ≫ φ) ≫ β) ≫ β -
    α ≫ (-(s ≫ φ) - s ≫ F.map (s ≫ φ) ≫ β) = φ
  rw [e1, e2]
  abel
