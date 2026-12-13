import OMAStatements.S_mo_458780

open OMA.S_mo_458780

namespace OMA.P_mo_458780

open Set MeasureTheory Filter Topology

lemma bdd {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ x ∈ s, |f x| ≤ M) (r : ℝ) :
    BddAbove (insert (0:ℝ) {a | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ a = |f x - f y|}) := by
  refine ⟨2 * |M|, ?_⟩
  rintro a (rfl | ⟨x, hx, y, hy, -, rfl⟩)
  · positivity
  · have h1 := abs_le.mp (hM x hx)
    have h2 := abs_le.mp (hM y hy)
    have h3 := le_abs_self M
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma nonneg {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ x ∈ s, |f x| ≤ M) (r : ℝ) : 0 ≤ modulus s f r :=
  le_csSup (bdd s f M hM r) (mem_insert _ _)

lemma le_mod {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ x ∈ s, |f x| ≤ M) (r : ℝ) (x y : X) (hx : x ∈ s) (hy : y ∈ s)
    (h : dist x y ≤ r) : |f x - f y| ≤ modulus s f r :=
  le_csSup (bdd s f M hM r) (mem_insert_of_mem _ ⟨x, hx, y, hy, h, rfl⟩)

lemma mono {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ x ∈ s, |f x| ≤ M) (r r' : ℝ) (h : r ≤ r') :
    modulus s f r ≤ modulus s f r' := by
  unfold modulus
  apply csSup_le_csSup (bdd s f M hM r') (insert_nonempty _ _)
  apply insert_subset_insert
  rintro a ⟨x, hx, y, hy, hd, rfl⟩
  exact ⟨x, hx, y, hy, hd.trans h, rfl⟩

lemma key {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (M : ℝ)
    (hM : ∀ x ∈ s, |f x| ≤ M)
    (hint : IntegrableOn (fun t => modulus s f t / t) (Ioc (0:ℝ) 1))
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    modulus s f r * Real.log (1 / r) ≤
      2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), modulus s f t / t := by
  have hsq0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsqr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsq1 : Real.sqrt r < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hr1
  have hrsq : r ≤ Real.sqrt r := by nlinarith
  have hint' : IntegrableOn (fun t => modulus s f t / t) (Ioc 0 (Real.sqrt r)) :=
    hint.mono_set (Ioc_subset_Ioc le_rfl hsq1.le)
  have hnn : ∀ t ∈ Ioc (0:ℝ) (Real.sqrt r), 0 ≤ modulus s f t / t := fun t ht =>
    div_nonneg (nonneg s f M hM t) ht.1.le
  have step1 : ∫ t in Ioc r (Real.sqrt r), modulus s f t / t ≤
      ∫ t in Ioc (0:ℝ) (Real.sqrt r), modulus s f t / t :=
    setIntegral_mono_set hint' ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnn))
      (Ioc_subset_Ioc hr0.le le_rfl).eventuallyLE
  have hcont : IntegrableOn (fun t => modulus s f r / t) (Ioc r (Real.sqrt r)) := by
    have : ContinuousOn (fun t => modulus s f r / t) (Icc r (Real.sqrt r)) :=
      continuousOn_const.div continuousOn_id (fun t ht => (hr0.trans_le ht.1).ne')
    exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have step2 : ∫ t in Ioc r (Real.sqrt r), modulus s f r / t ≤
      ∫ t in Ioc r (Real.sqrt r), modulus s f t / t :=
    setIntegral_mono_on hcont (hint'.mono_set (Ioc_subset_Ioc hr0.le le_rfl)) measurableSet_Ioc
      (fun t ht => div_le_div_of_nonneg_right (mono s f M hM r t ht.1.le)
        (hr0.trans ht.1).le)
  have step3 : ∫ t in Ioc r (Real.sqrt r), modulus s f r / t =
      (modulus s f r * Real.log (1 / r)) / 2 := by
    have : ∫ t in Ioc r (Real.sqrt r), modulus s f r / t =
        modulus s f r * ∫ t in r..(Real.sqrt r), t⁻¹ := by
      rw [intervalIntegral.integral_of_le hrsq, ← integral_const_mul]
      simp [div_eq_mul_inv]
    rw [this, integral_inv_of_pos hr0 hsq0, Real.log_div hsq0.ne' hr0.ne',
      Real.log_sqrt hr0.le, one_div, Real.log_inv]
    ring
  linarith

end OMA.P_mo_458780

open OMA.P_mo_458780 in
theorem OMA.solution : type_of% @OMA.S_mo_458780.main := by
  intro X _ s f hb hint
  obtain ⟨M, hM⟩ := hb
  have hL : ∀ r : ℝ, 0 < r → r < 1 → 0 ≤ Real.log (1 / r) := fun r h0 h1 =>
    Real.log_nonneg (one_le_one_div h0 h1.le)
  refine ⟨fun r h0 h1 => key s f M hM hint r h0 h1, ?_, ?_⟩
  · have hII : IntervalIntegrable (fun t => modulus s f t / t) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint
    have hF := intervalIntegral.continuousOn_primitive_interval' hII
      (a := 0) (by simp)
    have h0mem : (0:ℝ) ∈ Set.uIcc (0:ℝ) 1 := by simp
    have hsq : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.uIcc (0:ℝ) 1)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have := (Real.continuous_sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simpa using this
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with r hr
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hr.2.le⟩
    have hlim := ((hF 0 h0mem).tendsto.comp hsq).const_mul 2
    simp only [intervalIntegral.integral_same, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with r hr
      exact mul_nonneg (nonneg s f M hM r) (hL r hr.1 hr.2)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with r hr
      have := key s f M hM hint r hr.1 hr.2
      simp only [Function.comp]
      rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg r)]
      exact this
  · intro r h0 h1 x hx y hy hd
    exact (mul_le_mul_of_nonneg_right (le_mod s f M hM r x y hx hy hd) (hL r h0 h1)).trans
      (key s f M hM hint r h0 h1)
