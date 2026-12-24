import OMAStatements.S_mo_487472
import Mathlib

namespace MO487472Aux

open OMA.S_mo_487472

theorem mem_S {p : ℕ} [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p) (x0 : ZMod p) :
    x0 ∈ S p d n c ↔ ∀ i, x0 + c i ≠ 0 ∨ c i ^ 2 = d := by
  constructor
  · rintro ⟨x, hx⟩ i
    by_cases h : x0 + c i = 0
    · right
      have e := hx i
      have hx0 : x0 = -c i := by linear_combination h
      rw [hx0] at e
      linear_combination e
    · left; exact h
  · intro h
    refine ⟨fun i => if x0 + c i = 0 then 0 else (c i * x0 + d) / (x0 + c i), fun i => ?_⟩
    dsimp only
    by_cases hi : x0 + c i = 0
    · rw [if_pos hi]
      have hc : c i ^ 2 = d := (h i).resolve_left (not_not.2 hi)
      have hx0 : x0 = -c i := by linear_combination hi
      rw [hx0]
      linear_combination hc
    · rw [if_neg hi]
      field_simp
      ring

theorem R_sub_S {p : ℕ} [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p) :
    R p d ⊆ S p d n c := by
  intro x hx
  rw [mem_S]
  intro i
  by_cases h : x + c i = 0
  · right
    have hx' : x ^ 2 = d := hx
    have : x = -c i := by linear_combination h
    rw [this] at hx'
    linear_combination hx'
  · left; exact h

end MO487472Aux

open MO487472Aux in
theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  intro p _ d n c
  constructor
  · intro hSR y hy
    by_contra h
    push Not at h
    apply hy
    rw [← hSR, mem_S]
    intro i
    by_cases hi : y + c i = 0
    · right
      exact h i (by linear_combination hi)
    · left; exact hi
  · intro h
    apply Set.Subset.antisymm _ (R_sub_S d n c)
    intro x hx
    by_contra hxR
    obtain ⟨i, hi1, hi2⟩ := h x hxR
    rw [mem_S] at hx
    rcases hx i with h1 | h1
    · exact h1 (by rw [hi1]; ring)
    · exact hi2 h1
