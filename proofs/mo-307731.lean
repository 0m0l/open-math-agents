import OMAStatements.S_mo_307731

open Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_307731.main := by
  intro r hr v v' hderiv hv'
  have hle : -r ≤ r := by linarith
  have huIcc : uIcc (-r) r = Icc (-r) r := uIcc_of_le hle
  have hv_cont : ContinuousOn v (Icc (-r) r) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hv_int : IntervalIntegrable (fun x => |v x|) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact hv_cont.abs
  have hv'_int : IntervalIntegrable v' volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact hv'
  have hv'_abs_int : IntervalIntegrable (fun x => |v' x|) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact hv'.abs
  have hpoint : ∀ x ∈ Icc (-r) r,
      |v r| + |v (-r)| ≤ 2 * |v x| + ∫ t in (-r)..r, |v' t| := by
    intro x hx
    have hxr : x ≤ r := hx.2
    have hrx : -r ≤ x := hx.1
    have hsub1 : Icc x r ⊆ Icc (-r) r := Icc_subset_Icc_left hrx
    have hsub2 : Icc (-r) x ⊆ Icc (-r) r := Icc_subset_Icc_right hxr
    have hint1 : ∫ t in x..r, v' t = v r - v x := by
      apply integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hxr] at ht
        exact hderiv t (hsub1 ht)
      · exact hv'_int.mono_set (by rw [uIcc_of_le hxr, huIcc]; exact hsub1)
    have hint2 : ∫ t in (-r)..x, v' t = v x - v (-r) := by
      apply integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hrx] at ht
        exact hderiv t (hsub2 ht)
      · exact hv'_int.mono_set (by rw [uIcc_of_le hrx, huIcc]; exact hsub2)
    have habs1 : |v r - v x| ≤ ∫ t in x..r, |v' t| := by
      rw [← hint1]
      exact abs_integral_le_integral_abs hxr
    have habs2 : |v x - v (-r)| ≤ ∫ t in (-r)..x, |v' t| := by
      rw [← hint2]
      exact abs_integral_le_integral_abs hrx
    have hvr : |v r| ≤ |v x| + |v r - v x| := by
      have := abs_add_le (v x) (v r - v x)
      simpa using this
    have hvnr : |v (-r)| ≤ |v x| + |v x - v (-r)| := by
      have := abs_add_le (v x) (v (-r) - v x)
      rw [add_sub_cancel, abs_sub_comm] at this
      exact this
    have hsplit : (∫ t in (-r)..x, |v' t|) + (∫ t in x..r, |v' t|) = ∫ t in (-r)..r, |v' t| := by
      exact integral_add_adjacent_intervals
        (hv'_abs_int.mono_set (by rw [uIcc_of_le hrx, huIcc]; exact hsub2))
        (hv'_abs_int.mono_set (by rw [uIcc_of_le hxr, huIcc]; exact hsub1))
    linarith
  have hconst_int : IntervalIntegrable (fun _ : ℝ => |v r| + |v (-r)|) volume (-r) r :=
    intervalIntegrable_const
  have hrhs_int : IntervalIntegrable (fun x => 2 * |v x| + ∫ t in (-r)..r, |v' t|) volume (-r) r :=
    (hv_int.const_mul 2).add intervalIntegrable_const
  have hmono : (∫ _ in (-r)..r, (|v r| + |v (-r)|)) ≤
      ∫ x in (-r)..r, (2 * |v x| + ∫ t in (-r)..r, |v' t|) :=
    integral_mono_on hle hconst_int hrhs_int hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [intervalIntegral.integral_add (hv_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have hlen : r - -r = 2 * r := by ring
  rw [hlen] at hmono
  have hdiv : |v r| + |v (-r)| ≤
      (2 * (∫ x in (-r)..r, |v x|) + 2 * r * (∫ t in (-r)..r, |v' t|)) / (2 * r) := by
    rw [le_div_iff₀ h2r]
    linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hsimp : (2 * (∫ x in (-r)..r, |v x|) + 2 * r * (∫ t in (-r)..r, |v' t|)) / (2 * r) =
      (1 / r) * (∫ x in (-r)..r, |v x|) + ∫ t in (-r)..r, |v' t| := by
    field_simp [hr_ne]
  linarith
