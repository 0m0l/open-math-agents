import OMAStatements.S_mo_387120
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ hL hc
  have hs : ∀ x y : F, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ := fun x y => hM x y
  set B : ℝ := 1/κ + (|a|+|c|)*‖M‖^2 + |b| with hBdef
  have hBpos : 0 < B := by positivity
  refine ⟨K / B, by positivity, fun h hh => ?_⟩
  have hE := hc h hh
  have hLh := hL h hh
  set x := ‖A h‖ with hx
  set y := ‖M (M (C h))‖ with hy
  have hEdef : energy A C M h = x^2 + y^2 := rfl
  have hEnn : 0 ≤ energy A C M h := by rw [hEdef]; positivity
  -- bound 1
  have b1 : ‖h‖^2 ≤ energy A C M h / κ := by
    rw [le_div_iff₀ hκ]; linarith
  have b1' : ‖h‖^2 ≤ (1/κ) * energy A C M h := by rw [one_div_mul_eq_div]; exact b1
  -- bound 2
  have hMA : ‖M (A h)‖ ≤ ‖M‖ * x := M.le_opNorm _
  have hMC : ‖M (M (M (C h)))‖ ≤ ‖M‖ * y := M.le_opNorm _
  have b2 : a * ⟪M (A h), M (A h)⟫_ℝ ≤ |a| * ‖M‖^2 * x^2 := by
    rw [real_inner_self_eq_norm_sq]
    have h0 : ‖M (A h)‖^2 ≤ (‖M‖ * x)^2 := pow_le_pow_left₀ (norm_nonneg _) hMA 2
    calc a * ‖M (A h)‖^2 ≤ |a| * ‖M (A h)‖^2 :=
          mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
      _ ≤ |a| * (‖M‖ * x)^2 := mul_le_mul_of_nonneg_left h0 (abs_nonneg a)
      _ = |a| * ‖M‖^2 * x^2 := by ring
  have b4 : c * ⟪M (M (M (C h))), M (M (M (C h)))⟫_ℝ ≤ |c| * ‖M‖^2 * y^2 := by
    rw [real_inner_self_eq_norm_sq]
    have h0 : ‖M (M (M (C h)))‖^2 ≤ (‖M‖ * y)^2 := pow_le_pow_left₀ (norm_nonneg _) hMC 2
    calc c * ‖M (M (M (C h)))‖^2 ≤ |c| * ‖M (M (M (C h)))‖^2 :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ |c| * (‖M‖ * y)^2 := mul_le_mul_of_nonneg_left h0 (abs_nonneg c)
      _ = |c| * ‖M‖^2 * y^2 := by ring
  -- bound 3
  have hsym : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
    rw [hs, hs]
  have hcs : |⟪A h, M (M (C h))⟫_ℝ| ≤ x * y := abs_real_inner_le_norm _ _
  have b3 : -(b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ)) ≤ |b| * (x^2 + y^2) := by
    rw [hsym]
    have t1 : -(b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ)) ≤ |b| * (2 * (x*y)) := by
      have : -(b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ))
          ≤ |b * (2 * ⟪A h, M (M (C h))⟫_ℝ)| := by
        have := neg_abs_le (b * (2 * ⟪A h, M (M (C h))⟫_ℝ)); linarith
      rw [abs_mul, abs_mul, abs_two] at this
      have h2 : |b| * (2 * |⟪A h, M (M (C h))⟫_ℝ|) ≤ |b| * (2 * (x*y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg b)
      linarith
    have t2 : 2 * (x*y) ≤ x^2 + y^2 := by nlinarith [sq_nonneg (x - y)]
    have t3 : |b| * (2 * (x*y)) ≤ |b| * (x^2+y^2) := mul_le_mul_of_nonneg_left t2 (abs_nonneg b)
    linarith
  have key : modifiedInner A C M a b c h h ≤ B * energy A C M h := by
    have hmi : modifiedInner A C M a b c h h = ‖h‖^2 + a * ⟪M (A h), M (A h)⟫_ℝ
        - (b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ))
        + c * ⟪M (M (M (C h))), M (M (M (C h)))⟫_ℝ := by
      unfold modifiedInner; rw [real_inner_self_eq_norm_sq]
    rw [hmi, hBdef, hEdef]
    rw [hEdef] at b1'
    have hx2 : 0 ≤ x^2 := sq_nonneg x
    have hy2 : 0 ≤ y^2 := sq_nonneg y
    have hm : 0 ≤ ‖M‖^2 := sq_nonneg _
    have e1 : |a| * ‖M‖^2 * x^2 ≤ |a| * ‖M‖^2 * (x^2+y^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : |c| * ‖M‖^2 * y^2 ≤ |c| * ‖M‖^2 * (x^2+y^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  calc K / B * modifiedInner A C M a b c h h ≤ K / B * (B * energy A C M h) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = K * energy A C M h := by field_simp
    _ ≤ _ := hLh
