import OMAStatements.S_arxiv_2010_06898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hpos x
  have hs : Real.sqrt ((d - a)^2 + 4 * b * c) ^ 2 = (d - a)^2 + 4 * b * c :=
    Real.sq_sqrt hpos.le
  set s := Real.sqrt ((d - a)^2 + 4 * b * c) with hsdef
  have h2c : (2 * c) ≠ 0 := mul_ne_zero two_ne_zero hc
  constructor
  · rintro ⟨hne, h⟩
    rw [div_eq_iff hne] at h
    have hsq : (2 * c * x + d - a) ^ 2 = s ^ 2 := by
      linear_combination (-4 * c) * h - hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
    · left
      rw [eq_div_iff h2c]
      linarith
    · right
      rw [eq_div_iff h2c]
      linarith
  · intro hx
    have hx' : 2 * c * x = a - d + s ∨ 2 * c * x = a - d - s := by
      rcases hx with hx | hx
      · left; rw [hx]; field_simp
      · right; rw [hx]; field_simp
    have hq : c * x ^ 2 + (d - a) * x - b = 0 := by
      have h4 : c * (4 * (c * x ^ 2 + (d - a) * x - b)) = 0 := by
        rcases hx' with h1 | h1
        · linear_combination (2 * c * x + d - a + s) * h1 + hs
        · linear_combination (2 * c * x + d - a - s) * h1 + hs
      have := (mul_eq_zero.mp h4).resolve_left hc
      linarith
    have hne : c * x + d ≠ 0 := by
      intro h0
      have : c * (c * x ^ 2 + (d - a) * x - b) = (c * x + d) * (c * x - a) + (a * d - b * c) := by ring
      rw [hq, h0, hdet] at this
      norm_num at this
    refine ⟨hne, ?_⟩
    rw [div_eq_iff hne]
    linear_combination -hq
