import OMAStatements.S_mo_391126

open Filter Topology Asymptotics

namespace OMA.X

noncomputable def d (c y : ℝ) : ℝ :=
  if y = 0 then 0 else 2 * y * Real.sin (c / y) - c * Real.cos (c / y)

theorem lemA (c y : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 * Real.sin (c / y)) (d c y) y := by
  unfold d
  split_ifs with hy
  · subst hy
    rw [hasDerivAt_iff_isLittleO]
    have hb : (fun x : ℝ => x ^ 2 * Real.sin (c / x)) =O[𝓝 0] (fun x : ℝ => x ^ 2) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rw [norm_mul, one_mul]
      have := Real.abs_sin_le_one (c / x)
      have h2 : 0 ≤ ‖x ^ 2‖ := norm_nonneg _
      simp only [Real.norm_eq_abs] at *
      nlinarith
    have := hb.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num))
    simpa using this
  · have h1 : HasDerivAt (fun y : ℝ => c / y) (-c / y ^ 2) y := by
      have := (hasDerivAt_inv hy).const_mul c
      have e1 : (fun y : ℝ => c / y) = fun y => c * y⁻¹ := by
        funext z; rw [div_eq_mul_inv]
      rw [e1]
      exact this.congr_deriv (by ring)
    have := (hasDerivAt_pow 2 y).mul h1.sin
    refine this.congr_deriv ?_
    field_simp
    ring

theorem d_bound (y : ℝ) : |d 1 y| ≤ 3 := by
  unfold d
  split_ifs with hy
  · norm_num
  · have h1 : |y * Real.sin (1 / y)| ≤ 1 := by
      rw [abs_mul]
      have := Real.abs_sin_le_abs (x := 1 / y)
      calc |y| * |Real.sin (1 / y)| ≤ |y| * |1 / y| := by gcongr
        _ = 1 := by rw [← abs_mul]; field_simp; simp
    have h2 := Real.abs_cos_le_one (1 / y)
    rw [abs_le] at *
    constructor <;> nlinarith

theorem ysin (y : ℝ) : |y * Real.sin (1 / y)| ≤ 1 := by
  rcases eq_or_ne y 0 with hy | hy
  · subst hy; simp
  rw [abs_mul]
  have := Real.abs_sin_le_abs (x := 1 / y)
  calc |y| * |Real.sin (1 / y)| ≤ |y| * |1 / y| := by gcongr
    _ = 1 := by rw [← abs_mul]; field_simp; simp

noncomputable def k (y : ℝ) : ℝ := y + (1/4) * (y ^ 2 * Real.sin (1 / y))

theorem k_bound (y : ℝ) : |k y - y| ≤ |y| / 4 := by
  unfold k
  have := ysin y
  have e : y ^ 2 * Real.sin (1 / y) = y * (y * Real.sin (1 / y)) := by ring
  rw [add_sub_cancel_left, e, abs_mul, abs_mul]
  have : 0 ≤ |y| := abs_nonneg y
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  nlinarith

theorem k_deriv (y : ℝ) : HasDerivAt k (1 + d 1 y / 4) y := by
  have := (hasDerivAt_id y).add ((lemA 1 y).const_mul (1/4 : ℝ))
  unfold k
  exact this.congr_deriv (by simp; ring)

theorem k_mono : StrictMono k := by
  refine strictMono_of_hasDerivAt_pos k_deriv (fun y => ?_)
  have := d_bound y
  rw [abs_le] at this
  linarith [this.1]

theorem k_cont : Continuous k := continuous_iff_continuousAt.2 fun y => (k_deriv y).continuousAt

theorem k_surj : Function.Surjective k := by
  refine k_cont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3/4))
    filter_upwards [eventually_ge_atTop 0] with y hy
    have := k_bound y
    rw [abs_le, abs_of_nonneg hy] at this
    simp; linarith [this.1]
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (by norm_num : (0:ℝ) < 3/4))
    filter_upwards [eventually_le_atBot 0] with y hy
    have := k_bound y
    rw [abs_le, abs_of_nonpos hy] at this
    simp; linarith [this.2]

noncomputable def m (y : ℝ) : ℝ :=
  y ^ 2 * Real.sin (1 / y) + y / 8 - (1/16) * (y ^ 2 * Real.sin (2 / y)) - (5/16) * y ^ 2

theorem m_deriv (y : ℝ) : HasDerivAt m (d 1 y + 1/8 - (1/16) * d 2 y - (5/8) * y) y := by
  have h := ((((lemA 1 y).add ((hasDerivAt_id y).div_const 8)).sub
    ((lemA 2 y).const_mul (1/16 : ℝ))).sub ((hasDerivAt_pow 2 y).const_mul (5/16 : ℝ)))
  unfold m
  exact h.congr_deriv (by simp; ring)

theorem key (x : ℝ) (hx : 0 < x) :
    0 ≤ d 1 x * (1 + d 1 x / 4) - (d 1 x + 1/8 - (1/16) * d 2 x - (5/8) * x) := by
  unfold d
  rw [if_neg hx.ne', if_neg hx.ne']
  have e : 2 / x = 2 * (1 / x) := by ring
  rw [e, Real.sin_two_mul, Real.cos_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (1 / x)
  set s := Real.sin (1 / x)
  set c := Real.cos (1 / x)
  nlinarith [mul_nonneg hx.le (sq_nonneg (s - c)), mul_nonneg (sq_nonneg x) (sq_nonneg s)]

end OMA.X

theorem OMA.solution : type_of% @OMA.S_mo_391126.main := by
  open OMA.X in
  let e := k_mono.orderIsoOfSurjective k k_surj
  have hhk : ∀ y, e.toHomeomorph.symm (k y) = y := fun y => by
    rw [OrderIso.coe_toHomeomorph_symm]
    exact StrictMono.orderIsoOfSurjective_symm_apply_self k k_mono k_surj y
  have k0 : k 0 = 0 := by simp [k]
  refine ⟨d 1, fun y => y ^ 2 * Real.sin (1 / y), e.toHomeomorph.symm, lemA 1, ?_⟩
  rintro ⟨G, hG⟩
  have hGk : ∀ y, HasDerivAt (fun y => G (k y)) (d 1 y * (1 + d 1 y / 4)) y := fun y => by
    have := hG (k y)
    rw [hhk] at this
    exact this.comp y (k_deriv y)
  have hG0 := hG 0
  rw [← k0, hhk, k0] at hG0
  have d0 : d 1 0 = 0 := by simp [d]
  rw [d0] at hG0
  -- monotonicity
  have hmono : MonotoneOn (fun y => G (k y) - m y) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) ?_
      (fun x _ => ((hGk x).sub (m_deriv x)).hasDerivWithinAt) ?_
    · exact fun x _ => ((hGk x).sub (m_deriv x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact key x hx.1
  have hm0 : m 0 = 0 := by simp [m]
  have lower : ∀ y, 0 < y → y ≤ 1 → G (k y) - G 0 ≥ y / 8 - 2 * y ^ 2 := by
    intro y hy hy1
    have := hmono ⟨le_refl 0, zero_le_one⟩ ⟨hy.le, hy1⟩ hy.le
    simp only [k0, hm0, sub_zero] at this
    have h1 := Real.abs_sin_le_one (1 / y)
    have h2 := Real.abs_sin_le_one (2 / y)
    rw [abs_le] at h1 h2
    have : m y ≥ y / 8 - 2 * y ^ 2 := by
      unfold m
      nlinarith [mul_le_mul_of_nonneg_left h1.1 (sq_nonneg y), mul_le_mul_of_nonneg_left h2.2 (sq_nonneg y)]
    linarith
  rw [hasDerivAt_iff_isLittleO] at hG0
  have := hG0.def (by norm_num : (0:ℝ) < 1/64)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
  set y := min (1/64) (ε / 4) with hydef
  have hy : 0 < y := lt_min (by norm_num) (by linarith)
  have hy1 : y ≤ 1/64 := min_le_left _ _
  have hy2 : y ≤ ε / 4 := min_le_right _ _
  have kb := k_bound y
  rw [abs_le, abs_of_pos hy] at kb
  have hdist : dist (k y) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [kb.1, kb.2]
  have h1 := hball hdist
  simp only [sub_zero, smul_zero, Real.norm_eq_abs] at h1
  rw [abs_le] at h1
  have h2 := lower y hy (by linarith)
  have hkpos : |k y| ≤ 5 * y / 4 := by rw [abs_le]; constructor <;> linarith [kb.1, kb.2]
  nlinarith [h1.2]
