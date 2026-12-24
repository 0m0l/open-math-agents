import OMAStatements.S_mo_219664
import Mathlib

open Filter MeasureTheory OMA.S_mo_219664

private lemma deriv2_log_quad (b x : ℝ) (hpos : 0 < x ^ 2 + b) :
    deriv (deriv (fun u : ℝ => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (u ^ 2 + b)))) x =
      (b - x ^ 2) / (2 * Real.pi * (x ^ 2 + b) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd1_at : ∀ r : ℝ, 0 < r ^ 2 + b →
      HasDerivAt (fun u : ℝ => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (u ^ 2 + b)))
        (r / (2 * Real.pi * (r ^ 2 + b))) r := fun r hr => by
    have hev : (fun u : ℝ => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (u ^ 2 + b))) =ᶠ[nhds r]
        fun u => (1 / (4 * Real.pi)) * Real.log (u ^ 2 + b) := by
      have hc : Continuous (fun u : ℝ => u ^ 2 + b) := (continuous_pow 2).add continuous_const
      filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hr)] with u hu
      have hup : 0 < u ^ 2 + b := Set.mem_Ioi.mp hu
      rw [Real.log_sqrt hup.le]; ring
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 + b) (2 * r) r :=
      ((hasDerivAt_pow 2 r).add_const b).congr_deriv (by ring)
    have hl : HasDerivAt (fun u : ℝ => (1 / (4 * Real.pi)) * Real.log (u ^ 2 + b))
        ((1 / (4 * Real.pi)) * (2 * r / (r ^ 2 + b))) r :=
      (hq.log hr.ne').const_mul (1 / (4 * Real.pi))
    refine (hl.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hpi.ne', hr.ne']; ring
  have hc : Continuous (fun u : ℝ => u ^ 2 + b) := (continuous_pow 2).add continuous_const
  have hev : deriv (fun u : ℝ => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (u ^ 2 + b))) =ᶠ[nhds x]
      fun r => r / (2 * Real.pi * (r ^ 2 + b)) := by
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hpos)] with r hr
    exact (hd1_at r (Set.mem_Ioi.mp hr)).deriv
  have hden : HasDerivAt (fun r : ℝ => 2 * Real.pi * (r ^ 2 + b)) (4 * Real.pi * x) x :=
    (((hasDerivAt_pow 2 x).add_const b).const_mul (2 * Real.pi)).congr_deriv (by ring)
  have hd2 := ((hasDerivAt_id' x).div hden (mul_ne_zero (by positivity) hpos.ne')).congr_of_eventuallyEq hev
  rw [hd2.deriv]
  field_simp [hpi.ne', hpos.ne']; ring

theorem OMA.solution : type_of% @OMA.S_mo_219664.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Symmetry, boundary vanishing, and bounds of 1D Dirichlet Green's function
    intro x y
    refine ⟨by unfold green1; rw [min_comm, mul_comm], fun hx hy => ?_, by unfold green1; norm_num⟩
    refine ⟨by unfold green1; rw [min_eq_left hy.1]; ring,
      by unfold green1; rw [min_eq_right hy.2]; ring, ?_, ?_⟩
    · unfold green1
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]; nlinarith [hx.1, hy.2]
      · rw [min_eq_right hyx]; nlinarith [hy.1, hx.2]
    · unfold green1
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]; nlinarith [sq_nonneg (x - 1 / 2), hx.1, hy.1, hxy]
      · rw [min_eq_right hyx]; nlinarith [sq_nonneg (y - 1 / 2), hx.1, hy.1, hyx]
  · -- (2) Exact 1D Green operator inversion -u'' = f
    intro f x hf
    have hc1 : Continuous (fun y : ℝ => y * f y) := continuous_id'.mul hf
    have hc2 : Continuous (fun y : ℝ => (1 - y) * f y) := (continuous_const.sub continuous_id').mul hf
    have hu0 : greenOp f 0 = 0 := by simp [greenOp]
    have hu1 : greenOp f 1 = 0 := by simp [greenOp]
    have hint_eq : x ∈ Set.Icc 0 1 → greenOp f x = ∫ y in (0 : ℝ)..1, green1 x y * f y := by
      intro hx
      have hg_cont : Continuous (fun y : ℝ => green1 x y * f y) :=
        ((continuous_const.min continuous_id').sub (continuous_const.mul continuous_id')).mul hf
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (μ := volume) 0 x)
        (hg_cont.intervalIntegrable (μ := volume) x 1)).symm
      rw [hsplit]
      have hl : ∫ y in (0 : ℝ)..x, green1 x y * f y =
          (1 - x) * ∫ y in (0 : ℝ)..x, y * f y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hx.1] at hy
        unfold green1; rw [min_eq_right hy.2]; ring
      have hr : ∫ y in x..1, green1 x y * f y =
          x * ∫ y in x..1, (1 - y) * f y := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hx.2] at hy
        unfold green1; rw [min_eq_left hy.1]; ring
      rw [hl, hr]; rfl
    have hd1 : ∀ r : ℝ, HasDerivAt (greenOp f)
        (-(∫ y in (0 : ℝ)..r, y * f y) + ∫ y in r..1, (1 - y) * f y) r := fun r => by
      have hI1 : HasDerivAt (fun s => ∫ y in (0 : ℝ)..s, y * f y) (r * f r) r :=
        intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (μ := volume) 0 r)
          (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
      have hI2 : HasDerivAt (fun s => ∫ y in s..1, (1 - y) * f y) (-((1 - r) * f r)) r := by
        have hswap : (fun s => ∫ y in s..1, (1 - y) * f y) =
            fun s => -(∫ y in (1 : ℝ)..s, (1 - y) * f y) :=
          funext fun s => intervalIntegral.integral_symm 1 s
        rw [hswap]
        exact (intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable (μ := volume) 1 r)
          (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt).neg
      have h1 := ((hasDerivAt_id' r).const_sub 1).mul hI1
      have h2 := (hasDerivAt_id' r).mul hI2
      exact (h1.add h2).congr_deriv (by ring)
    have hd2 : deriv (deriv (greenOp f)) x = -f x := by
      rw [funext fun r => (hd1 r).deriv]
      have hI1 : HasDerivAt (fun s => -(∫ y in (0 : ℝ)..s, y * f y)) (-(x * f x)) x :=
        (intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (μ := volume) 0 x)
          (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt).neg
      have hI2 : HasDerivAt (fun s => ∫ y in s..1, (1 - y) * f y) (-((1 - x) * f x)) x := by
        have hswap : (fun s => ∫ y in s..1, (1 - y) * f y) =
            fun s => -(∫ y in (1 : ℝ)..s, (1 - y) * f y) :=
          funext fun s => intervalIntegral.integral_symm 1 s
        rw [hswap]
        exact (intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable (μ := volume) 1 x)
          (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt).neg
      exact (hI1.add hI2).deriv.trans (by ring)
    exact ⟨hu0, hu1, hint_eq, by rw [hd2, neg_neg]⟩
  · -- (3) 2D logarithmic parametrix is harmonic away from 0
    intro x y hne
    have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hx := deriv2_log_quad (y ^ 2) x hpos
    have hy := deriv2_log_quad (x ^ 2) y (by linarith)
    have hxfn : (fun u : ℝ => logParam u y) =
        fun u => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (u ^ 2 + y ^ 2)) := rfl
    have hyfn : (fun v : ℝ => logParam x v) =
        fun v => (1 / (2 * Real.pi)) * Real.log (Real.sqrt (v ^ 2 + x ^ 2)) := by
      ext v; unfold logParam; congr 3; ring
    rw [hxfn, hyfn, hx, hy]
    rw [show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring]
    ring
  · -- (4) Algebraic left parametrix reduction & Neumann telescoping identity
    intro V _ _ L P K u f m hPL
    refine ⟨?_, ?_⟩
    · intro hLu
      have := LinearMap.congr_fun hPL u
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
      rw [hLu] at this
      exact this.symm
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
        abel
  · -- (5) Contraction decay & Fredholm uniqueness
    intro E _ _ K q u₁ u₂ g hq0 hq1 hK
    have hpow : ∀ (m : ℕ) (v : E), ‖(K ^ m) v‖ ≤ q ^ m * ‖v‖ := fun m v => by
      induction m generalizing v with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Module.End.mul_apply, pow_succ]
        calc ‖(K ^ m) (K v)‖ ≤ q ^ m * ‖K v‖ := ih (K v)
          _ ≤ q ^ m * (q * ‖v‖) := mul_le_mul_of_nonneg_left (hK v) (pow_nonneg hq0 m)
          _ = q ^ m * q * ‖v‖ := by ring
    have hlim : Tendsto (fun m : ℕ => ‖(K ^ m) u₁‖) atTop (nhds 0) :=
      squeeze_zero (fun m => norm_nonneg _) (fun m => hpow m u₁)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖u₁‖)
    refine ⟨fun m => hpow m u₁, hlim, fun h1 h2 => ?_⟩
    have hsub : u₁ - u₂ = K (u₁ - u₂) := by
      rw [map_sub]
      apply sub_eq_zero.mp
      calc u₁ - u₂ - (K u₁ - K u₂) = (u₁ - K u₁) - (u₂ - K u₂) := by abel
        _ = g - g := by rw [h1, h2]
        _ = 0 := sub_self g
    have hle : ‖u₁ - u₂‖ ≤ q * ‖u₁ - u₂‖ := by
      calc ‖u₁ - u₂‖ = ‖K (u₁ - u₂)‖ := congrArg norm hsub
        _ ≤ q * ‖u₁ - u₂‖ := hK (u₁ - u₂)
    have hn0 : ‖u₁ - u₂‖ = 0 := by nlinarith [norm_nonneg (u₁ - u₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
