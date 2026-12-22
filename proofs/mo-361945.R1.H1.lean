import OMAReductions.R_mo_361945_R1

open Filter

theorem OMA.solution : OMA.R_mo_361945_R1.H1 := by
  unfold OMA.R_mo_361945_R1.H1
  simp only [OMA.S_mo_361945.exponent, sub_nonpos]
  refine frequently_atTop.2 fun N => ?_
  let n := 2 * N + 3
  let x : ℝ := n.factorial
  by_cases hx : Real.tan x ≤ x
  · exact ⟨n, by dsimp [n]; omega, hx⟩
  have htan : x < Real.tan x := lt_of_not_ge hx
  have hx0 : 0 < x := by dsimp [x]; exact_mod_cast Nat.factorial_pos n
  -- Reduce the angle to the increasing branch of tangent containing zero.
  let k : ℤ := ⌊(x + Real.pi / 2) / Real.pi⌋
  let y : ℝ := x - k * Real.pi
  have hlo : -(Real.pi / 2) ≤ y := by
    have h := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le ((x + Real.pi / 2) / Real.pi))
    dsimp [y, k]
    linarith
  have hhi : y < Real.pi / 2 := by
    have h := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one ((x + Real.pi / 2) / Real.pi))
    dsimp [y, k]
    linarith
  have hy_tan : Real.tan y = Real.tan x := Real.tan_sub_int_mul_pi x k
  have hy0 : 0 < y := by
    by_contra! h
    linarith [Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le h hlo]
  let e := Real.pi / 2 - y
  have he0 : 0 < e := by dsimp [e]; linarith
  have hepi : e < Real.pi / 2 := by dsimp [e]; linarith
  have ht : e < x⁻¹ := by
    calc
      e < Real.tan e := Real.lt_tan he0 hepi
      _ = (Real.tan x)⁻¹ := by dsimp [e]; rw [Real.tan_pi_div_two_sub, hy_tan]
      _ < x⁻¹ := (inv_lt_inv₀ (hx0.trans htan) hx0).2 htan
  have hprod : (n + 1 : ℝ) * e < 1 := by
    have hfac : n + 1 ≤ n.factorial := Nat.lt_factorial_self (by dsimp [n]; omega)
    have hle : (n + 1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hfac
    calc
      (n + 1 : ℝ) * e ≤ x * e := mul_le_mul_of_nonneg_right hle he0.le
      _ < x * x⁻¹ := mul_lt_mul_of_pos_left ht hx0
      _ = 1 := mul_inv_cancel₀ hx0.ne'
  -- Since n + 1 is even, the distance below π / 2 becomes a small negative angle.
  let z : ℤ := (n + 1 : ℤ) * k + (N + 2 : ℤ)
  have hshift : ((n + 1).factorial : ℝ) = -((n + 1 : ℝ) * e) +
      (z : ℝ) * Real.pi := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    change ((n + 1 : ℕ) : ℝ) * x = _
    dsimp [n, e, y, z]
    push_cast
    ring
  have hnext : Real.tan ((n + 1).factorial : ℝ) ≤ 0 := by
    rw [hshift, Real.tan_add_int_mul_pi]
    have hm : 0 ≤ (n + 1 : ℝ) * e := by positivity
    have hn : -(Real.pi / 2) ≤ -((n + 1 : ℝ) * e) := by linarith [Real.pi_gt_three]
    exact Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le (neg_nonpos.mpr hm) hn
  exact ⟨n + 1, by dsimp [n]; omega, hnext.trans (by positivity)⟩
