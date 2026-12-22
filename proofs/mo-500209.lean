import OMAStatements.S_mo_500209
import Mathlib

open OMA.S_mo_500209

namespace OMA.P_mo_500209

lemma zero_of_nonsquare_ratio {k x y : ℚ} (hk : ¬ IsSquare k)
    (h : x * x = k * (y * y)) : y = 0 := by
  by_contra hy
  apply hk
  refine ⟨x / y, ?_⟩
  rw [div_mul_div_comm, h, mul_div_cancel_right₀ _ (mul_ne_zero hy hy)]

end OMA.P_mo_500209

open OMA.P_mo_500209

theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  refine ⟨⟨0, 1, by norm_num, by norm_num⟩, ?_, ?_⟩
  · have h₂ : ¬ IsSquare (2 : ℚ) := by norm_num
    have h₃ : ¬ IsSquare (3 : ℚ) := by norm_num
    have h₆ : ¬ IsSquare (6 : ℚ) := by norm_num
    intro p q h
    rcases h with h | h | h
    · obtain ⟨r, s, hr, hs⟩ := h
      norm_num at hr hs
      exact ⟨zero_of_nonsquare_ratio h₃ hs, zero_of_nonsquare_ratio h₃ hr⟩
    · obtain ⟨r, s, hr, hs⟩ := h
      norm_num at hr hs
      exact ⟨zero_of_nonsquare_ratio h₂ hs, zero_of_nonsquare_ratio h₂ hr⟩
    · obtain ⟨r, s, hr, hs⟩ := h
      norm_num at hr hs
      exact ⟨zero_of_nonsquare_ratio h₆ hs, zero_of_nonsquare_ratio h₆ hr⟩
  · intro a b m n D hD
    have h (x y z : ℤ) : 0 ≤ a * (x * x + y * y) + b * z * z -
        2 * z * (m * x + n * y) := by
      have hn : 0 ≤ (D x y z : ℤ) := Int.natCast_nonneg _
      rw [hD, degree] at hn
      omega
    have ha : 0 ≤ a := by simpa using h 1 0 0
    have hb : 0 ≤ b := by simpa using h 0 0 1
    rcases eq_or_lt_of_le ha with ha | ha
    · have hsum : m * m + n * n = 0 := by
        by_contra hne
        have hpos : 0 < m * m + n * n := by
          have hm := mul_self_nonneg m
          have hn := mul_self_nonneg n
          omega
        have hp := mul_nonneg (show 0 ≤ b + 1 by omega)
          (show 0 ≤ m * m + n * n - 1 by omega)
        have hz := h ((b + 1) * m) ((b + 1) * n) 1
        rw [← ha] at hz
        nlinarith only [hz, hp, hb]
      rw [← ha]
      omega
    · have hp : 0 ≤ a * (a * b - m * m - n * n) := by
        convert h m n a using 1 <;> ring
      have hd := nonneg_of_mul_nonneg_right hp ha
      omega
