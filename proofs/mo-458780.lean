import OMAStatements.S_mo_458780
import Mathlib

open Set MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_458780.main := by
  intro X _ s f ⟨M, hM⟩ hI
  set ω := OMA.S_mo_458780.modulus s f with hω
  have hB : ∀ r, BddAbove (insert (0 : ℝ)
      {a | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ a = |f x - f y|}) := by
    intro r
    refine ⟨max (2 * M) 0, ?_⟩
    rintro a (rfl | ⟨x, hx, y, hy, -, rfl⟩)
    · exact le_max_right _ _
    · have h1 := hM x hx
      have h2 := hM y hy
      have := abs_sub (f x) (f y)
      exact le_max_of_le_left (by linarith)
  have hnn : ∀ r, 0 ≤ ω r := fun r => le_csSup (hB r) (mem_insert _ _)
  have hmono : ∀ r r', r ≤ r' → ω r ≤ ω r' := by
    intro r r' h
    apply csSup_le_csSup (hB r') (insert_nonempty _ _)
    apply insert_subset_insert
    rintro a ⟨x, hx, y, hy, hd, ha⟩
    exact ⟨x, hx, y, hy, hd.trans h, ha⟩
  have hle : ∀ r, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r → |f x - f y| ≤ ω r :=
    fun r x hx y hy hd => le_csSup (hB r) (mem_insert_of_mem _ ⟨x, hx, y, hy, hd, rfl⟩)
  have hlog : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ Real.log (1 / r) := by
    intro r h0 h1
    apply Real.log_nonneg
    rw [le_div_iff₀ h0]; linarith
  have key : ∀ r : ℝ, 0 < r → r < 1 →
      ω r * Real.log (1 / r) ≤ 2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), ω t / t := by
    intro r hr0 hr1
    have hs1 : r < Real.sqrt r := by
      rw [Real.lt_sqrt hr0.le]; nlinarith
    have hs2 : Real.sqrt r < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    have hint : IntegrableOn (fun t => ω t / t) (Ioc 0 (Real.sqrt r)) :=
      hI.mono_set (Ioc_subset_Ioc_right hs2.le)
    have step1 : ∫ t in Ioc r (Real.sqrt r), ω t / t ≤
        ∫ t in Ioc (0 : ℝ) (Real.sqrt r), ω t / t := by
      apply setIntegral_mono_set hint
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact div_nonneg (hnn t) ht.1.le
      · exact (Ioc_subset_Ioc_left hr0.le).eventuallyLE
    have hc : IntegrableOn (fun t => ω r / t) (Ioc r (Real.sqrt r)) := by
      apply (ContinuousOn.integrableOn_Icc _).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.div continuousOn_id
        (fun t ht => ne_of_gt (lt_of_lt_of_le hr0 ht.1))
    have step2 : ∫ t in Ioc r (Real.sqrt r), ω r / t ≤ ∫ t in Ioc r (Real.sqrt r), ω t / t := by
      apply setIntegral_mono_on hc (hint.mono_set (Ioc_subset_Ioc_left hr0.le)) measurableSet_Ioc
      intro t ht
      exact div_le_div_of_nonneg_right (hmono r t ht.1.le) (by linarith [ht.1])
    have step3 : ∫ t in Ioc r (Real.sqrt r), ω r / t = ω r * (Real.log (1 / r) / 2) := by
      rw [← intervalIntegral.integral_of_le hs1.le]
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr0 (by linarith)]
      congr 1
      rw [Real.log_div (Real.sqrt_pos.2 hr0).ne' hr0.ne', Real.log_sqrt hr0.le, one_mul,
        Real.log_inv]
      ring
    have := step2.trans step1
    rw [step3] at this
    linarith
  refine ⟨key, ?_, ?_⟩
  · have hcont : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, ω t / t) (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval (by
        rw [uIcc_of_le zero_le_one]
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        exact hI)
    have hc0 : Tendsto (fun x => ∫ t in (0 : ℝ)..x, ω t / t) (𝓝[uIcc 0 1] 0) (𝓝 0) := by
      have := (hcont 0 left_mem_uIcc).tendsto
      simpa using this
    have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[uIcc 0 1] 0) := by
      apply tendsto_nhdsWithin_iff.2
      constructor
      · have := (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
        rw [uIcc_of_le zero_le_one]
        exact ⟨Real.sqrt_nonneg _, by rw [Real.sqrt_le_one]; exact hr.2.le⟩
    have hup : Tendsto (fun r => 2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), ω t / t)
        (𝓝[>] 0) (𝓝 0) := by
      have := (hc0.comp hsqrt).const_mul 2
      rw [mul_zero] at this
      refine this.congr (fun r => ?_)
      simp only [Function.comp_apply]
      rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      exact mul_nonneg (hnn r) (hlog r hr.1 hr.2)
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      exact key r hr.1 hr.2
  · intro r hr0 hr1 x hx y hy hd
    exact (mul_le_mul_of_nonneg_right (hle r x hx y hy hd) (hlog r hr0 hr1)).trans
      (key r hr0 hr1)
