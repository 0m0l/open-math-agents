import OMAStatements.S_mo_387120
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ hQL hE
  set m := ‖M‖ with hm
  set Λ := 1 / κ + |a| * m ^ 2 + |b| + |c| * m ^ 2 with hΛdef
  have hΛ : 0 < Λ := by positivity
  refine ⟨K / Λ, div_pos hK hΛ, fun h hh => ?_⟩
  set x := ‖A h‖ with hx
  set y := ‖M (M (C h))‖ with hy
  have hQ : modifiedInner A C M a b c h h ≤ Λ * energy A C M h := by
    unfold modifiedInner energy
    have s1 : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
      have e1 := hM (M (A h)) (C h)
      have e2 := hM (A h) (M (C h))
      simp only [ContinuousLinearMap.coe_coe] at e1 e2
      rw [e1, e2]
    rw [s1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have cs : |⟪A h, M (M (C h))⟫_ℝ| ≤ x * y := abs_real_inner_le_norm _ _
    have n1 : ‖M (A h)‖ ≤ m * x := M.le_opNorm _
    have n2 : ‖M (M (M (C h)))‖ ≤ m * y := M.le_opNorm _
    have hh2 : ‖h‖ ^ 2 ≤ (x ^ 2 + y ^ 2) / κ := by
      rw [le_div_iff₀ hκ]
      have := hE h hh
      unfold energy at this
      linarith
    have t2 : a * ‖M (A h)‖ ^ 2 ≤ |a| * m ^ 2 * (x ^ 2 + y ^ 2) := by
      have p1 : ‖M (A h)‖ ^ 2 ≤ m ^ 2 * x ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) n1 2
      calc a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
        _ ≤ |a| * (m ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left p1 (abs_nonneg a)
        _ ≤ |a| * m ^ 2 * (x ^ 2 + y ^ 2) := by
            have : 0 ≤ |a| * m ^ 2 := by positivity
            nlinarith [sq_nonneg y]
    have t4 : c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * m ^ 2 * (x ^ 2 + y ^ 2) := by
      have p1 : ‖M (M (M (C h)))‖ ^ 2 ≤ m ^ 2 * y ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) n2 2
      calc c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)
        _ ≤ |c| * (m ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left p1 (abs_nonneg c)
        _ ≤ |c| * m ^ 2 * (x ^ 2 + y ^ 2) := by
            have : 0 ≤ |c| * m ^ 2 := by positivity
            nlinarith [sq_nonneg x]
    have t3 : -(b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ)) ≤ |b| * (x ^ 2 + y ^ 2) := by
      have h1 := neg_le_abs (b * (⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ))
      rw [abs_mul] at h1
      have h2 : |⟪A h, M (M (C h))⟫_ℝ + ⟪A h, M (M (C h))⟫_ℝ| ≤ 2 * (x * y) := by
        rw [← two_mul, abs_mul]
        norm_num
        exact cs
      have h3 : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg b)
      linarith
    have hΛe : Λ * (x ^ 2 + y ^ 2) = (x ^ 2 + y ^ 2) / κ + |a| * m ^ 2 * (x ^ 2 + y ^ 2) +
        |b| * (x ^ 2 + y ^ 2) + |c| * m ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [hΛdef]
      field_simp
    rw [hΛe]
    linarith
  calc K / Λ * modifiedInner A C M a b c h h ≤ K / Λ * (Λ * energy A C M h) :=
        mul_le_mul_of_nonneg_left hQ (div_pos hK hΛ).le
    _ = K * energy A C M h := by field_simp
    _ ≤ modifiedInner A C M a b c h (L h) := hQL h hh
