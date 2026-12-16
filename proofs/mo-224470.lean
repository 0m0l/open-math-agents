import OMAStatements.S_mo_224470
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  open MeasureTheory Filter in
  intro L f u u' u'' hL hcu'' hdu hdu' hu'0 hu'L hpde
  have h0L : (0 : ℝ) ≤ L := le_of_lt hL
  have hcu' : ContinuousOn u' (Set.Icc 0 L) :=
    fun x hx => (hdu' x hx).continuousAt.continuousWithinAt
  have hcu : ContinuousOn u (Set.Icc 0 L) :=
    fun x hx => (hdu x hx).continuousAt.continuousWithinAt
  have hu''2_ii : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u'' x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu''.pow 2
    exact hc.intervalIntegrable
  have hu'2_ii : IntervalIntegrable (fun x => u' x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u' x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu'.pow 2
    exact hc.intervalIntegrable
  have hu2_ii : IntervalIntegrable (fun x => u x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu.pow 2
    exact hc.intervalIntegrable
  have hu''u_ii : IntervalIntegrable (fun x => u'' x * u x) volume 0 L := by
    have hc : ContinuousOn (fun x => u'' x * u x) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu''.mul hcu
    exact hc.intervalIntegrable
  constructor
  · -- Part 1: H² energy identity via IBP
    have hibp : ∫ x in (0 : ℝ)..L, u'' x * u x = -(∫ x in (0 : ℝ)..L, u' x ^ 2) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t => u' t * u t) (u'' x * u x + u' x ^ 2) x := by
        intro x hx
        rw [Set.uIcc_of_le h0L] at hx
        have hsq : u'' x * u x + u' x * u' x = u'' x * u x + u' x ^ 2 := by ring
        rw [← hsq]
        exact (hdu' x hx).mul (hdu x hx)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hu''u_ii.add hu'2_ii)
      rw [intervalIntegral.integral_add hu''u_ii hu'2_ii, hu'L, hu'0, zero_mul, zero_mul, sub_self] at hftc
      linarith
    have hf_eq : ∫ x in (0 : ℝ)..L, f x ^ 2 =
        ∫ x in (0 : ℝ)..L, (u'' x ^ 2 - 2 * (u'' x * u x) + u x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h0L] at hx
      dsimp only
      rw [← hpde x hx]
      ring
    rw [hf_eq, intervalIntegral.integral_add (hu''2_ii.sub (hu''u_ii.const_mul 2)) hu2_ii,
      intervalIntegral.integral_sub hu''2_ii (hu''u_ii.const_mul 2),
      intervalIntegral.integral_const_mul, hibp]
    ring
  · -- Part 2: C² even reflection across x = 0
    dsimp only
    let u_even : ℝ → ℝ := fun x => u |x|
    let u'_odd : ℝ → ℝ := fun x => if 0 ≤ x then u' x else -u' (-x)
    have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hneg_tendsto : Tendsto (fun t : ℝ => -t) (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact neg_pos.mpr (Set.mem_Iio.mp ht)
    intro x hx
    have habs_mem : |x| ∈ Set.Icc (0 : ℝ) L := by
      refine ⟨abs_nonneg x, ?_⟩
      rw [abs_le]
      exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    refine ⟨?_, ?_, ?_⟩
    · -- HasDerivAt u_even (u'_odd x) x
      change HasDerivAt u_even (u'_odd x) x
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · have hneg_mem : -x ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, by linarith [hx.1]⟩
        have hev : u_even =ᶠ[nhds x] fun t => u (-t) := by
          filter_upwards [Iio_mem_nhds hlt] with t ht
          simp only [u_even, abs_of_neg (Set.mem_Iio.mp ht)]
        have hcomp : HasDerivAt (fun t => u (-t)) (u' (-x) * (-1)) x := by
          simpa [Function.comp_def] using (hdu (-x) hneg_mem).comp x (hasDerivAt_id x).neg
        have hval : u'_odd x = u' (-x) * (-1) := by
          simp only [u'_odd, show ¬ (0 ≤ x) by linarith, ↓reduceIte]
          ring
        rw [hval]
        exact hcomp.congr_of_eventuallyEq hev
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, h0L⟩
        have hu'_0 : u'_odd 0 = 0 := by simp [u'_odd, hu'0]
        rw [hu'_0, hasDerivAt_iff_tendsto_slope_zero]
        have hslope_u : Tendsto (fun t : ℝ => t⁻¹ * (u t - u 0)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
          have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hdu 0 h0_mem))
          simpa [hu'0, smul_eq_mul, zero_add] using h
        rw [hcompl, nhdsWithin_union, tendsto_sup]
        constructor
        · have h1 : Tendsto (fun t : ℝ => (-t)⁻¹ * (u (-t) - u 0))
              (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
            (hslope_u.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))).comp hneg_tendsto
          have h2 : Tendsto (fun t : ℝ => -((-t)⁻¹ * (u (-t) - u 0)))
              (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
            simpa using h1.neg
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t < 0 := Set.mem_Iio.mp ht
          simp only [u_even, smul_eq_mul, zero_add, abs_zero, abs_of_neg ht', inv_neg, neg_mul, neg_neg]
        · have h1 : Tendsto (fun t : ℝ => t⁻¹ * (u t - u 0))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            hslope_u.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := Set.mem_Ioi.mp ht
          simp only [u_even, smul_eq_mul, zero_add, abs_zero, abs_of_pos ht']
      · have hx_mem : x ∈ Set.Icc (0 : ℝ) L := ⟨le_of_lt hgt, le_of_lt hx.2⟩
        have hev : u_even =ᶠ[nhds x] u := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht
          simp only [u_even, abs_of_pos (Set.mem_Ioi.mp ht)]
        have hval : u'_odd x = u' x := by simp [u'_odd, le_of_lt hgt]
        rw [hval]
        exact (hdu x hx_mem).congr_of_eventuallyEq hev
    · -- HasDerivAt u'_odd (u'' |x|) x
      change HasDerivAt u'_odd (u'' |x|) x
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · have hneg_mem : -x ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, by linarith [hx.1]⟩
        have hev : u'_odd =ᶠ[nhds x] fun t => -u' (-t) := by
          filter_upwards [Iio_mem_nhds hlt] with t ht
          have ht' : t < 0 := Set.mem_Iio.mp ht
          simp only [u'_odd, show ¬ (0 ≤ t) by linarith, ↓reduceIte]
        have hcomp : HasDerivAt (fun t => -u' (-t)) (-(u'' (-x) * (-1))) x := by
          have h1 : HasDerivAt (fun t => u' (-t)) (u'' (-x) * (-1)) x := by
            simpa [Function.comp_def] using (hdu' (-x) hneg_mem).comp x (hasDerivAt_id x).neg
          exact h1.neg
        have hval : u'' |x| = -(u'' (-x) * (-1)) := by
          rw [abs_of_neg hlt]; ring
        rw [hval]
        exact hcomp.congr_of_eventuallyEq hev
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, h0L⟩
        rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
        have hslope_u' : Tendsto (fun t : ℝ => t⁻¹ * (u' t - u' 0))
            (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (u'' 0)) := by
          have h := hasDerivAt_iff_tendsto_slope_zero.mp (hdu' 0 h0_mem)
          simpa [smul_eq_mul, zero_add] using h
        rw [hcompl, nhdsWithin_union, tendsto_sup]
        constructor
        · have h1 : Tendsto (fun t : ℝ => (-t)⁻¹ * (u' (-t) - u' 0))
              (nhdsWithin 0 (Set.Iio 0)) (nhds (u'' 0)) :=
            (hslope_u'.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))).comp hneg_tendsto
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t < 0 := Set.mem_Iio.mp ht
          simp only [u'_odd, smul_eq_mul, zero_add, le_refl, ↓reduceIte,
            show ¬ (0 ≤ t) by linarith, hu'0, sub_zero, inv_neg, neg_mul, mul_neg]
        · have h1 : Tendsto (fun t : ℝ => t⁻¹ * (u' t - u' 0))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (u'' 0)) :=
            hslope_u'.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := Set.mem_Ioi.mp ht
          simp only [u'_odd, smul_eq_mul, zero_add, le_refl, le_of_lt ht', ↓reduceIte]
      · have hx_mem : x ∈ Set.Icc (0 : ℝ) L := ⟨le_of_lt hgt, le_of_lt hx.2⟩
        have hev : u'_odd =ᶠ[nhds x] u' := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht
          have ht' : 0 < t := Set.mem_Ioi.mp ht
          simp only [u'_odd, le_of_lt ht', ↓reduceIte]
        rw [abs_of_pos hgt]
        exact (hdu' x hx_mem).congr_of_eventuallyEq hev
    · exact hpde |x| habs_mem
