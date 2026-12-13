import OMAStatements.S_mo_401749

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

private lemma paretoHalf_tail {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    paretoMeasure t (1 / 2) (Ioi x) = ENNReal.ofReal (√t / √x) := by
  have hx0 := ht.trans_le hx
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have hpdf :
      (∫⁻ y in Ioi x, paretoPDF t (1 / 2) y) =
        ∫⁻ y in Ioi x, ENNReal.ofReal ((1 / 2) * √t * y ^ (-3 / 2 : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [paretoPDF_of_le (hx.trans (le_of_lt (mem_Ioi.mp hy))), ← Real.sqrt_eq_rpow]
    norm_num
  rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hx0]
  · congr 1
    rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
    ring
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hx0).const_mul _
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with y hy using by
      have hy0 := hx0.trans (mem_Ioi.mp hy)
      change 0 ≤ (1 / 2) * √t * y ^ (-3 / 2 : ℝ)
      positivity

theorem OMA.solution : type_of% @OMA.S_mo_401749.main := by
  intro Ω m P hP V q vD vP u c hq _ hvD hvP hu hc hV hIndep hLaw
  have hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ V j ω := by
    refine ae_all_iff.2 fun j ↦ ?_
    rw [← ae_map_iff (hV j).aemeasurable measurableSet_Ici, ae_iff]
    change (P.map (V j)) (Ici (0 : ℝ))ᶜ = 0
    rw [hLaw j, compl_Ici, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iio, paretoMeasure,
      withDensity_apply _ measurableSet_Iio, lintegral_paretoPDF_of_le hvP.le]
    simp [not_lt.mpr hvD.le]

  -- Square the threshold so that the Pareto tail is proportional to the harmonic series.
  let K := vP + vD + u + c + 1
  let a (n : ℕ) := K * ((n : ℝ) + 1)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hnreal (n : ℕ) : 1 ≤ (n : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKa (n : ℕ) : K ≤ a n :=
    le_mul_of_one_le_right (zero_le_one.trans hK) (hnreal n)
  have ha (n : ℕ) : 1 ≤ a n := hK.trans (hKa n)
  have hasq (n : ℕ) : a n ≤ a n ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans (ha n)) (ha n)
  let A (n : ℕ) := V (n + 1) ⁻¹' Ioi (a n ^ 2)
  have hA (n : ℕ) : MeasurableSet (A n) := hV (n + 1) measurableSet_Ioi
  -- As in mo-370038, measurable preimages of independent variables give independent events.
  have hAindep : iIndepSet A P := by
    have hs : iIndepFun (fun n : ℕ ↦ V (n + 1)) P :=
      hIndep.precomp (g := fun n : ℕ ↦ n + 1) Nat.succ_injective
    exact (iIndepSet_iff_meas_biInter hA).2 fun s ↦
      hs.measure_inter_preimage_eq_mul s (sets := fun n ↦ Ioi (a n ^ 2))
        (fun _ _ ↦ measurableSet_Ioi)

  let b := q * √vP / K
  have hb : 0 < b := div_pos (mul_pos hq (Real.sqrt_pos.2 hvP)) (zero_lt_one.trans_le hK)
  have hprob (n : ℕ) : P (A n) = ENNReal.ofReal (b / ((n : ℝ) + 1)) := by
    have hPbound : vP ≤ a n ^ 2 := (show vP ≤ K by dsimp [K]; linarith).trans
      ((hKa n).trans (hasq n))
    have hDbound : vD ≤ a n ^ 2 := (show vD ≤ K by dsimp [K]; linarith).trans
      ((hKa n).trans (hasq n))
    have ha0 := zero_le_one.trans (ha n)
    change P (V (n + 1) ⁻¹' Ioi (a n ^ 2)) = _
    rw [← Measure.map_apply (hV (n + 1)) measurableSet_Ioi, hLaw, Measure.add_apply,
      Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      paretoHalf_tail hvP hPbound, Real.sqrt_sq_eq_abs, abs_of_nonneg ha0]
    have hd : vD ∉ Ioi (a n ^ 2) := not_lt_of_ge hDbound
    simp only [indicator_of_notMem hd, smul_eq_mul, mul_zero, zero_add,
      ← ENNReal.ofReal_mul hq.le]
    congr 1
    dsimp [a, b]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

  have hdiverge : (∑' n, P (A n)) = ⊤ := by
    by_contra hfin
    have hs := ENNReal.summable_toReal hfin
    have hbdiv (n : ℕ) : 0 ≤ b / ((n : ℝ) + 1) := by positivity
    simp only [hprob, ENNReal.toReal_ofReal (hbdiv _)] at hs
    have hh := hs.mul_left b⁻¹
    simp only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at hh
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hh

  let R : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}
  have hR : MeasurableSet R := by
    have hUnion : R = ⋃ n : ℕ,
        {ω | 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} := by
      ext ω
      simp [R]
    rw [hUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    apply MeasurableSet.inter
    · exact MeasurableSet.const _
    · have hreserve : Measurable (fun ω : Ω ↦ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω) :=
        measurable_const.sub (Finset.measurable_fun_sum _ fun j _ ↦ hV j)
      exact measurableSet_lt hreserve measurable_const
  apply (mem_ae_iff_prob_eq_one hR).1
  have hlim := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).2
    (measure_limsup_eq_one hA hAindep hdiverge)
  filter_upwards [hlim, hnonneg] with ω hω hωnonneg
  have hUnion : ω ∈ ⋃ n, A n := (limsup_le_iSup (f := atTop) (u := A)) hω
  obtain ⟨n, hn⟩ := mem_iUnion.1 hUnion
  change a n ^ 2 < V (n + 1) ω at hn
  have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hsum : V (n + 1) ω ≤ ∑ j ∈ Finset.Icc 1 (n + 1), V j ω :=
    Finset.single_le_sum (fun j _ ↦ hωnonneg j) (Finset.mem_Icc.2 ⟨hn1, le_rfl⟩)
  have hbound : u + c * (↑(n + 1 : ℕ) : ℝ) ≤ a n := by
    have huc : u + c ≤ K := by dsimp [K]; linarith
    rw [Nat.cast_add, Nat.cast_one]
    calc
      u + c * ((n : ℝ) + 1) ≤ u * ((n : ℝ) + 1) + c * ((n : ℝ) + 1) := by
        exact add_le_add (le_mul_of_one_le_right hu (hnreal n)) le_rfl
      _ = (u + c) * ((n : ℝ) + 1) := (add_mul ..).symm
      _ ≤ a n := mul_le_mul_of_nonneg_right huc (by positivity)
  exact ⟨n + 1, hn1, sub_neg.2 (hbound.trans_lt ((hasq n).trans_lt (hn.trans_le hsum)))⟩
