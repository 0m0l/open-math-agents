import OMAStatements.S_mo_184826
import Mathlib

open OMA.S_mo_184826

theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro R _ ⟨a, b⟩ ⟨c, d⟩
    simp only [rel, invariants, Prod.mk.injEq, mul_sub, sub_eq_zero]
    exact and_congr_right fun h => by rw [h]
  · intro R _ x z
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [invariants, Prod.mk.injEq] at h
      exact ⟨b, by rw [← h.1, h.2]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _
    dsimp only
    refine ⟨by simp [mul2], by simp [mul2], ?_⟩
    rintro ⟨⟨a, b, c⟩, ⟨d, e, f⟩, h₁, h₂, h₃, h₄⟩
    simp only [first, second, Prod.mk.injEq] at h₁ h₂
    simp [first, second, mul3, h₁.1, h₁.2, h₂.2] at h₃ h₄
    exact zero_ne_one (h₃.symm.trans h₄)
