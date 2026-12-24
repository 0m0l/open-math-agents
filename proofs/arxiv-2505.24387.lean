import OMAStatements.S_arxiv_2505_24387
import Mathlib

open OMA.S_arxiv_2505_24387

private theorem cond_iff (ρ c : ℝ) (hρ : 0 < ρ) (h1 : ρ < 1) :
    Cond ρ c ↔ 0 < (16 - c) * ρ - c := by
  have hρ2 : ρ ^ 2 < ρ := by nlinarith [mul_pos hρ (sub_pos.mpr h1)]
  have hd : 0 < 1 - ρ ^ 2 := by linarith
  have hrule (r : ℝ) (hr : ρ < r) :
      c / r ^ 2 < (8 * ρ ^ 2 - 16 * ρ ^ 2 * r ^ 2 + 8 * r ^ 4) /
          (r ^ 4 * (1 - ρ ^ 2)) ↔
      0 < 8 * (r ^ 2 - ρ) ^ 2 +
          r ^ 2 * ((1 - ρ) * ((16 - c) * ρ - c)) := by
    have hr0 : 0 < r := lt_trans hρ hr
    have hs : 0 < r ^ 2 := pow_pos hr0 _
    rw [div_lt_div_iff₀ hs (mul_pos (pow_pos hr0 _) hd)]
    rw [show c * (r ^ 4 * (1 - ρ ^ 2)) =
        (c * r ^ 2 * (1 - ρ ^ 2)) * r ^ 2 by ring]
    rw [mul_lt_mul_iff_of_pos_right hs]
    rw [← sub_pos]
    congr 1
    ring
  constructor
  · intro h
    let r := Real.sqrt ρ
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrs : r ^ 2 = ρ := Real.sq_sqrt hρ.le
    have hr : ρ < r := by
      by_contra! hn
      have hh := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hρ.le hr0)
      nlinarith
    have hr1 : r < 1 := by
      by_contra! hn
      have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ r + 1 by positivity)
      nlinarith
    have hp := (hrule r hr).mp (h r hr hr1)
    rw [hrs, sub_self] at hp
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_add] at hp
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hρ.le) (sub_nonneg.mpr h1.le)
  · intro h r hr _
    apply (hrule r hr).mpr
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_pos (pow_pos (lt_trans hρ hr) _) (mul_pos (sub_pos.mpr h1) h))

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_24387.main := by
  intro ρ hρ h1
  constructor
  · rw [cond_iff ρ 1 hρ h1]
    constructor <;> intro h <;> linarith
  · rw [cond_iff ρ 5 hρ h1]
    constructor <;> intro h <;> linarith
