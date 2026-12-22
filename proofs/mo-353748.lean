import OMAStatements.S_mo_353748
import Mathlib.Tactic

open OMA.S_mo_353748

theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, ?_⟩
      unfold angles
      congr 1
      omega
    · rintro ⟨a, b, h⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change 2 * a + b = x at hx
      change b = y at hy
      omega
  · intro x y
    refine ⟨y + 2 * x, -x, ?_, ?_⟩
    · congr 1 <;> omega
    · intro i j h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change -j = x at hx
      change i + 2 * j = y at hy
      congr 1 <;> omega
  · intro A B U V ra rb sa sb ca cb ha hb hsa hsb hall
    obtain ⟨a, b, ht⟩ := hall true
    have h₁ : ra a = false := by
      have hc := ha a
      rw [hsa] at hc
      cases h : ra a <;> simp [h] at hc ⊢
    have h₂ : rb b = false := by
      have hc := hb b
      rw [hsb] at hc
      cases h : rb b <;> simp [h] at hc ⊢
    simp [h₁, h₂] at ht
