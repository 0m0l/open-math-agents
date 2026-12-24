import OMAStatements.S_mo_386220
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_386220

theorem OMA.solution : type_of% @OMA.S_mo_386220.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m₁ m₂ τ h
    unfold mat2Det at h
    dsimp only [mat2Mul]
    constructor
    · ring
    · linear_combination m₁.2.2.1 * h
  · intro g₁ g₂ xy
    simp only [weierSubst, weierComp, Prod.mk.injEq]
    constructor <;> ring
  · intro g₁ g₂ g₃
    simp only [weierComp, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro a₁ a₂ r s
    unfold b2Inv a1Trans a2Trans
    ring
  · intro n
    constructor
    · rintro ⟨α, β, h⟩
      refine ⟨α, ?_⟩
      specialize h 2 0 1 1
      unfold wt2Cobound a1Trans a2Trans at h
      linear_combination -h
    · rintro ⟨k, rfl⟩
      refine ⟨k, 4 * k, ?_⟩
      intro a₁ a₂ r s
      unfold wt2Cobound a1Trans a2Trans
      ring
  · intro a₁ s
    unfold a1Trans
    ring
  · intro n
    constructor
    · rintro ⟨α, h⟩
      refine ⟨α, ?_⟩
      specialize h 0 1
      unfold wt1Cobound a1Trans at h
      linear_combination -h
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      intro a₁ s
      unfold wt1Cobound a1Trans
      ring
