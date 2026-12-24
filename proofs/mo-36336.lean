import OMAStatements.S_mo_36336

namespace OMA.S_mo_36336.Helper

private lemma part1 (u s : ℝ) (hu : 1 < u) (hs : s = 1 ∨ s = -1) (v vbar : ℝ)
    (hv : (v = u ∧ vbar = s * u⁻¹) ∨
          (v = -u ∧ vbar = -(s * u⁻¹)) ∨
          (v = u⁻¹ ∧ vbar = s * u) ∨
          (v = -u⁻¹ ∧ vbar = -(s * u))) :
    |Real.log (|v|)| = Real.log u ∧
    quadMahler v vbar = Real.exp (|Real.log (|v|)|) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hlog_pos : 0 < Real.log u := Real.log_pos hu
  have hu_inv_lt : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
  have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu0
  have hs_abs : |s| = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  rcases hv with ⟨hv, hvbar⟩ | ⟨hv, hvbar⟩ | ⟨hv, hvbar⟩ | ⟨hv, hvbar⟩ <;>
    subst v <;> subst vbar <;> constructor <;>
    simp only [quadMahler, abs_neg, abs_mul, hs_abs, one_mul, abs_of_pos hu0,
      abs_of_pos hu_inv_pos, Real.log_inv, abs_of_pos hlog_pos, max_eq_right hu.le,
      max_eq_left hu_inv_lt.le, mul_one, Real.exp_log hu0]

private lemma part2 (c C : ℝ) (hc : c < 1) (hC : 0 < C) :
    ∃ (t : ℕ), 1 ≤ t ∧
      let u : ℝ := ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 4)) / 2
      let ubar : ℝ := ((t : ℝ) - Real.sqrt ((t : ℝ) ^ 2 + 4)) / 2
      u ^ 2 - (t : ℝ) * u - 1 = 0 ∧
      ubar = -u⁻¹ ∧
      1 < u ∧
      quadMahler u ubar = Real.exp (Real.log u) ∧
      C * Real.exp (c * Real.log u) < quadMahler u ubar := by
  have hc1 : 0 < 1 - c := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.log C / (1 - c)))
  refine ⟨max 1 N, le_max_left 1 N, ?_⟩
  set t : ℕ := max 1 N
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left 1 N
  have htN : Real.exp (Real.log C / (1 - c)) < (t : ℝ) := by
    have h1 : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_right 1 N
    exact lt_of_lt_of_le hN h1
  set d : ℝ := Real.sqrt ((t : ℝ) ^ 2 + 4)
  set u : ℝ := ((t : ℝ) + d) / 2
  set ubar : ℝ := ((t : ℝ) - d) / 2
  have hd_sq : d ^ 2 = (t : ℝ) ^ 2 + 4 := by
    apply Real.sq_sqrt
    positivity
  have hd_gt_t : (t : ℝ) < d := by
    have h0 : 0 < d := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have ht_lt_u : (t : ℝ) < u := by
    dsimp [u]
    linarith
  have hu_gt_one : 1 < u := lt_of_le_of_lt ht1 ht_lt_u
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt_one
  have hu_eq : u ^ 2 - (t : ℝ) * u - 1 = 0 := by
    dsimp [u]
    linear_combination (1 / 4 : ℝ) * hd_sq
  have hmul : u * ubar = -1 := by
    dsimp [u, ubar]
    linear_combination (-1 / 4 : ℝ) * hd_sq
  have hubar : ubar = -u⁻¹ := by
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp
    linarith [hmul]
  have hmahler : quadMahler u ubar = Real.exp (Real.log u) := by
    rw [quadMahler, hubar]
    have hu_inv_lt : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu_gt_one
    have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    rw [abs_of_pos hu_pos, abs_neg, abs_of_pos hu_inv_pos]
    rw [max_eq_right hu_gt_one.le, max_eq_left hu_inv_lt.le, mul_one, Real.exp_log hu_pos]
  refine ⟨hu_eq, hubar, hu_gt_one, hmahler, ?_⟩
  rw [hmahler]
  have hexp_lt : Real.exp (Real.log C / (1 - c)) < Real.exp (Real.log u) := by
    rw [Real.exp_log hu_pos]
    exact lt_trans htN ht_lt_u
  have hlog_lt : Real.log C / (1 - c) < Real.log u := Real.exp_lt_exp.mp hexp_lt
  have hlog_mul : Real.log C < (1 - c) * Real.log u := (div_lt_iff₀' hc1).mp hlog_lt
  have hC_lt : C < Real.exp ((1 - c) * Real.log u) := by
    rw [← Real.exp_log hC]
    exact Real.exp_lt_exp.mpr hlog_mul
  calc
    C * Real.exp (c * Real.log u)
        < Real.exp ((1 - c) * Real.log u) * Real.exp (c * Real.log u) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
    _ = Real.exp ((1 - c) * Real.log u + c * Real.log u) := (Real.exp_add _ _).symm
    _ = Real.exp (Real.log u) := by ring_nf

end OMA.S_mo_36336.Helper

theorem OMA.solution : type_of% @OMA.S_mo_36336.main :=
  ⟨OMA.S_mo_36336.Helper.part1, OMA.S_mo_36336.Helper.part2⟩
