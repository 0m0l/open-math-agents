import OMAStatements.S_mo_275674
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_275674

theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  constructor
  · intro a b c d
    constructor
    · intro h
      have ha : a = 0 := by simpa [form] using h 1 0
      have hd : d = 0 := by simpa [form] using h 0 1
      subst a
      subst d
      have hbc : b + c = 0 := by simpa [form] using h 1 1
      have hc : c = -b := by omega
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
  · intro n m a b c d hn hm hab hcd hunit _
    obtain ⟨_, v, _, hv⟩ := hab 0 1
    obtain ⟨_, w, _, hw⟩ := hcd 0 1
    have hav : a * n = m * v := by simpa using hv
    have hcw : c * m = n * w := by simpa using hw
    have hmn : m ∣ n := by
      refine ⟨v * c - b * n * d * n, ?_⟩
      linear_combination c * hav - n * hunit
    have hnm : n ∣ m := by
      refine ⟨w * a - d * m * b * m, ?_⟩
      linear_combination a * hcw - m * hunit
    exact le_antisymm (Int.le_of_dvd (by omega) hnm) (Int.le_of_dvd (by omega) hmn)
