import OMAStatements.S_mo_275674
import Mathlib

open OMA.S_mo_275674

theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  constructor
  · intro a b c d
    constructor
    · intro h
      have ha := h 1 0
      have hd := h 0 1
      have hc := h 1 1
      simp [form] at ha hd hc
      have he : c = -b := by omega
      subst a
      subst d
      subst c
      refine ⟨b, ?_, ?_⟩
      · intro x y u v
        unfold form
        ring
      · intro n x y u v
        unfold form
        ring
    · rintro ⟨k, hk, _⟩ x y
      rw [hk]
      ring
  · intro n m a b c d hn hm hnm hmn hreal _
    obtain ⟨_, v, _, hv⟩ := hnm 0 1
    obtain ⟨_, w, _, hw⟩ := hmn 0 1
    simp at hv hw
    have h₁ : m ∣ n := by
      refine ⟨v*c - b*n*d*n, ?_⟩
      linear_combination c * hv - n * hreal
    have h₂ : n ∣ m := by
      refine ⟨w*a - m*b*d*m, ?_⟩
      linear_combination a * hw - m * hreal
    exact le_antisymm (Int.le_of_dvd (by omega) h₂) (Int.le_of_dvd (by omega) h₁)
