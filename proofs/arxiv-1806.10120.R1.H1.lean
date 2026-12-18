import OMAReductions.R_arxiv_1806_10120_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-1806.10120.R1.H1` (1D Log-Concave MLE Tent Theorem)

We prove that for `n ≥ 2` positively weighted sample points `X : Fin n → Space 1`
with `∑ i, w i = 1`, every log-concave maximum likelihood estimate `f` on `ℝ¹`
agrees almost everywhere with `tentDensity X (fun i => Real.log (f (X i)))`,
hence satisfies `HasTentForm f`.
-/

namespace Tent1D

open MeasureTheory
open scoped BigOperators
open OMA.S_arxiv_1806_10120
open OMA.R_arxiv_1806_10120_R1

lemma pos_at_samples {n : ℕ} (X : Fin n → Space 1) (w : Fin n → ℝ)
    (hw0 : ∀ i, 0 < w i) {f : Density 1} (hf : IsLogConcaveDensity f)
    (hmle : ∀ g, IsLogConcaveDensity g → True → likelihood X w g ≤ likelihood X w f) :
    (0 < likelihood X w f) ∧ (∀ i : Fin n, 0 < f (X i)) := by
  obtain ⟨g₀, hg₀_lc, _, _, hg₀_pos, _⟩ := exists_gaussian_density 1 0 1 one_pos
  have hlik_g₀ : 0 < likelihood X w g₀ := by
    unfold likelihood
    exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hg₀_pos (X i)) _
  have hlik_f : 0 < likelihood X w f :=
    lt_of_lt_of_le hlik_g₀ (hmle g₀ hg₀_lc trivial)
  refine ⟨hlik_f, fun i => ?_⟩
  rcases (hf.1 (X i)).eq_or_lt with h0 | hpos
  · exfalso
    have hzero : likelihood X w f = 0 := by
      unfold likelihood
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      change (f (X i)) ^ (w i) = 0
      rw [← h0, Real.zero_rpow (hw0 i).ne']
    linarith
  · exact hpos

lemma tent1d_zero_outside {n : ℕ} (X : Fin n → Space 1) (heights : Fin n → ℝ)
    {a b u : ℝ} (hmin : ∀ i, a ≤ X i 0) (hmax : ∀ i, X i 0 ≤ b)
    (hu : u < a ∨ b < u) :
    tentDensity X heights (fun _ => u) = 0 := by
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.mono Set.subset_union_left (Set.singleton_nonempty 0))
    rintro r (rfl | ⟨coeff, h0, h1, hx, rfl⟩)
    · exact le_rfl
    · exfalso
      have hxu : (∑ i : Fin n, coeff i * X i 0) = u := by
        have h := congr_fun hx 0
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      have hge : a ≤ u := by
        calc a = (∑ i : Fin n, coeff i) * a := by rw [h1, one_mul]
          _ = ∑ i : Fin n, coeff i * a := by rw [Finset.sum_mul]
          _ ≤ ∑ i : Fin n, coeff i * X i 0 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmin i) (h0 i)
          _ = u := hxu
      have hle : u ≤ b := by
        calc u = ∑ i : Fin n, coeff i * X i 0 := hxu.symm
          _ ≤ ∑ i : Fin n, coeff i * b :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i) (h0 i)
          _ = (∑ i : Fin n, coeff i) * b := by rw [Finset.sum_mul]
          _ = b := by rw [h1, one_mul]
      rcases hu with hlt | hgt <;> linarith
  · exact tentDensity_nonneg X heights _

lemma tent1d_lower_bound {n : ℕ} (X : Fin n → Space 1) (heights : Fin n → ℝ)
    {i_min i_max : Fin n} (hab : X i_min 0 < X i_max 0) {u : ℝ}
    (hu1 : X i_min 0 ≤ u) (hu2 : u ≤ X i_max 0) :
    Real.exp (min (heights i_min) (heights i_max)) ≤
      tentDensity X heights (fun _ => u) := by
  set a := X i_min 0
  set b := X i_max 0
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := (b - u) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu2) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
  have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  let coeff : Fin n → ℝ := fun i =>
    (if i = i_min then t else 0) + (if i = i_max then 1 - t else 0)
  have hc0 : ∀ i, 0 ≤ coeff i := fun i => by
    dsimp [coeff]
    apply add_nonneg <;> split_ifs <;> linarith
  have hc1 : (∑ i : Fin n, coeff i) = 1 := by
    dsimp [coeff]
    rw [Finset.sum_add_distrib]
    simp
  have hcp : (∑ i : Fin n, coeff i • X i) = fun _ => u := by
    funext j
    fin_cases j
    dsimp [coeff]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp [t]
    have hne : b - a ≠ 0 := hba.ne'
    field_simp
    ring
  have hch : min (heights i_min) (heights i_max) ≤ ∑ i : Fin n, coeff i * heights i := by
    dsimp [coeff]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hm1 : min (heights i_min) (heights i_max) ≤ heights i_min := min_le_left _ _
    have hm2 : min (heights i_min) (heights i_max) ≤ heights i_max := min_le_right _ _
    calc min (heights i_min) (heights i_max)
        = t * min (heights i_min) (heights i_max) +
          (1 - t) * min (heights i_min) (heights i_max) := by ring
      _ ≤ t * heights i_min + (1 - t) * heights i_max :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 ht0) (mul_le_mul_of_nonneg_left hm2 h1mt0)
  have hle := le_tentDensity_of_convex X heights coeff hc0 hc1
  rw [hcp] at hle
  exact (Real.exp_le_exp.mpr hch).trans hle

lemma tent1d_continuousOn_Ioo {n : ℕ} (X : Fin n → Space 1) (heights : Fin n → ℝ)
    {i_min i_max : Fin n} (hab : X i_min 0 < X i_max 0) :
    ContinuousOn (fun u : ℝ => tentDensity X heights (fun _ => u))
      (Set.Ioo (X i_min 0) (X i_max 0)) := by
  let h : ℝ → ℝ := fun u => tentDensity X heights (fun _ => u)
  have hpos : ∀ u ∈ Set.Ioo (X i_min 0) (X i_max 0), 0 < h u := by
    intro u hu
    exact lt_of_lt_of_le (Real.exp_pos _) (tent1d_lower_bound X heights hab hu.1.le hu.2.le)
  have hconc : ConcaveOn ℝ (Set.Ioo (X i_min 0) (X i_max 0)) (fun u => Real.log (h u)) := by
    refine ⟨convex_Ioo _ _, fun u hu v hv p q hp hq hpq => ?_⟩
    simp only [smul_eq_mul]
    rcases hp.eq_or_lt with rfl | hp_pos
    · have hq1 : q = 1 := by linarith
      simp [hq1]
    rcases hq.eq_or_lt with rfl | hq_pos
    · have hp1 : p = 1 := by linarith
      simp [hp1]
    have hp1 : p < 1 := by linarith
    have hq_eq : q = 1 - p := by linarith
    have hlc := tentDensity_logConcave X heights (fun _ => u) (fun _ => v) p hp_pos hp1
    have hcomb : p • (fun _ : Fin 1 => u) + (1 - p) • (fun _ : Fin 1 => v) =
        fun _ => p * u + q * v := by
      funext j; fin_cases j; simp [hq_eq]
    rw [hcomb] at hlc
    have hu_pos : 0 < h u := hpos u hu
    have hv_pos : 0 < h v := hpos v hv
    have hprod_pos : 0 < (h u) ^ p * (h v) ^ (1 - p) :=
      mul_pos (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_pos_of_pos hv_pos _)
    have hlog := Real.log_le_log hprod_pos hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos hu_pos _).ne' (Real.rpow_pos_of_pos hv_pos _).ne',
      Real.log_rpow hu_pos, Real.log_rpow hv_pos, ← hq_eq] at hlog
    exact hlog
  have hcont_log : ContinuousOn (fun u => Real.log (h u)) (Set.Ioo (X i_min 0) (X i_max 0)) :=
    hconc.continuousOn isOpen_Ioo
  have hcont_exp : ContinuousOn (fun u => Real.exp (Real.log (h u)))
      (Set.Ioo (X i_min 0) (X i_max 0)) :=
    Real.continuous_exp.comp_continuousOn hcont_log
  exact hcont_exp.congr fun u hu => (Real.exp_log (hpos u hu)).symm

lemma rescaled_tent_isLogConcave {n : ℕ} (X : Fin n → Space 1) (heights : Fin n → ℝ)
    {I : ℝ} (hI_pos : 0 < I)
    (hg_int : Integrable (tentDensity X heights) volume)
    (hg_int_eq : (∫ x : Space 1, tentDensity X heights x) = I) :
    IsLogConcaveDensity (fun x => I⁻¹ * tentDensity X heights x) := by
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hI_pos.le) (tentDensity_nonneg X heights x),
    hg_int.const_mul I⁻¹, ?_, ?_⟩
  · rw [integral_const_mul, hg_int_eq, inv_mul_cancel₀ hI_pos.ne']
  · intro x y t ht0 ht1
    change (I⁻¹ * tentDensity X heights x) ^ t *
        (I⁻¹ * tentDensity X heights y) ^ (1 - t) ≤
      I⁻¹ * tentDensity X heights (t • x + (1 - t) • y)
    have hIinv : 0 < I⁻¹ := inv_pos.mpr hI_pos
    rw [Real.mul_rpow hIinv.le (tentDensity_nonneg X heights x),
      Real.mul_rpow hIinv.le (tentDensity_nonneg X heights y)]
    calc (I⁻¹) ^ t * (tentDensity X heights x) ^ t *
           ((I⁻¹) ^ (1 - t) * (tentDensity X heights y) ^ (1 - t))
        = ((I⁻¹) ^ t * (I⁻¹) ^ (1 - t)) *
          ((tentDensity X heights x) ^ t * (tentDensity X heights y) ^ (1 - t)) := by ring
      _ = I⁻¹ * ((tentDensity X heights x) ^ t * (tentDensity X heights y) ^ (1 - t)) := by
          rw [← Real.rpow_add hIinv, add_sub_cancel, Real.rpow_one]
      _ ≤ I⁻¹ * tentDensity X heights (t • x + (1 - t) • y) :=
          mul_le_mul_of_nonneg_left (tentDensity_logConcave X heights x y t ht0 ht1) hIinv.le

lemma likelihood_const_mul {d n : ℕ} (X : Fin n → Space d) (w : Fin n → ℝ)
    (hw1 : (∑ i, w i) = 1) {c : ℝ} (hc : 0 < c) {g : Density d}
    (hg0 : ∀ i, 0 ≤ g (X i)) :
    likelihood X w (fun x => c * g x) = c * likelihood X w g := by
  unfold likelihood
  change (∏ i : Fin n, (c * g (X i)) ^ (w i)) = c * ∏ i : Fin n, (g (X i)) ^ (w i)
  have hterm : ∀ i : Fin n, (c * g (X i)) ^ (w i) = c ^ (w i) * (g (X i)) ^ (w i) :=
    fun i => Real.mul_rpow hc.le (hg0 i)
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hc, hw1, Real.rpow_one]

end Tent1D

theorem OMA.solution : OMA.R_arxiv_1806_10120_R1.H1 := by
  intro n X w hn hw0 hw1 f hf _ hmle
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => X i 0) hne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => X i 0) hne
  have hmin' : ∀ i : Fin n, X i_min 0 ≤ X i 0 := fun i => hmin i (Finset.mem_univ i)
  have hmax' : ∀ i : Fin n, X i 0 ≤ X i_max 0 := fun i => hmax i (Finset.mem_univ i)
  rcases (hmin' i_max).eq_or_lt with heq | hab
  · have hX : ∀ i : Fin n, X i = X i_min := by
      intro i
      funext j; fin_cases j
      exact le_antisymm ((hmax' i).trans heq.symm.le) (hmin' i)
    exact OMA.R_arxiv_1806_10120_R1.no_mle_of_const_sample (d := 1) le_rfl X w hw0 hw1
      (X i_min) hX (fun _ => True) (fun _ _ _ => trivial) f hf trivial hmle
  · obtain ⟨hlik_f_pos, hpos⟩ := Tent1D.pos_at_samples X w hw0 hf hmle
    let heights : Fin n → ℝ := fun i => Real.log (f (X i))
    let g : OMA.S_arxiv_1806_10120.Density 1 := OMA.S_arxiv_1806_10120.tentDensity X heights
    let h : ℝ → ℝ := fun u => g (fun _ => u)
    set a := X i_min 0
    set b := X i_max 0
    have hcont : ContinuousOn h (Set.Ioo a b) :=
      Tent1D.tent1d_continuousOn_Ioo X heights hab
    have h_ind_meas : MeasureTheory.AEStronglyMeasurable (Set.indicator (Set.Ioo a b) h)
        MeasureTheory.volume :=
      (aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet).mpr
        (hcont.aestronglyMeasurable isOpen_Ioo.measurableSet)
    have h_ae_eq : h =ᵐ[MeasureTheory.volume] Set.indicator (Set.Ioo a b) h := by
      have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ∉ ({a, b} : Set ℝ) :=
        MeasureTheory.compl_mem_ae_iff.mpr
          ((Set.toFinite ({a, b} : Set ℝ)).measure_zero MeasureTheory.volume)
      filter_upwards [hae] with u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      by_cases hlt : u < a
      · have hnot : u ∉ Set.Ioo a b := fun hmem => absurd hlt (not_lt.mpr hmem.1.le)
        rw [Set.indicator_of_notMem hnot]
        exact Tent1D.tent1d_zero_outside X heights hmin' hmax' (Or.inl hlt)
      by_cases hgt : b < u
      · have hnot : u ∉ Set.Ioo a b := fun hmem => absurd hgt (not_lt.mpr hmem.2.le)
        rw [Set.indicator_of_notMem hnot]
        exact Tent1D.tent1d_zero_outside X heights hmin' hmax' (Or.inr hgt)
      · have hmem : u ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hu.1),
            lt_of_le_of_ne (not_lt.mp hgt) hu.2⟩
        rw [Set.indicator_of_mem hmem]
    have hh_meas : MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume :=
      h_ind_meas.congr h_ae_eq.symm
    have hg_comp : g = h ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
      funext x
      change OMA.S_arxiv_1806_10120.tentDensity X heights x =
        OMA.S_arxiv_1806_10120.tentDensity X heights (fun _ => x 0)
      congr 1
      funext j; fin_cases j; rfl
    have hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume := by
      rw [hg_comp]
      exact hh_meas.comp_quasiMeasurePreserving
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving
    have hg_le_f : ∀ x, g x ≤ f x :=
      OMA.R_arxiv_1806_10120_R1.tentDensity_le_of_isLogConcaveDensity hf X hpos
    have hg_int : MeasureTheory.Integrable g MeasureTheory.volume := by
      refine hf.2.1.mono' hg_meas (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (OMA.R_arxiv_1806_10120_R1.tentDensity_nonneg X heights x)]
      exact hg_le_f x
    have hh_int : MeasureTheory.Integrable h MeasureTheory.volume := by
      have hiff := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
        (g := h) (MeasurableEquiv.measurableEmbedding _)
      rw [← hg_comp] at hiff
      exact hiff.mp hg_int
    have hg_int_eq_h : (∫ x : OMA.S_arxiv_1806_10120.Space 1, g x) = ∫ u : ℝ, h u := by
      rw [hg_comp]
      exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' h
    set m : ℝ := Real.exp (min (heights i_min) (heights i_max))
    have hm_pos : 0 < m := Real.exp_pos _
    have h_low_int : MeasureTheory.Integrable (Set.indicator (Set.Ioo a b) (fun _ => m))
        MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff isOpen_Ioo.measurableSet).mpr
        (MeasureTheory.integrableOn_const
          (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    have h_low_le : ∀ u : ℝ, Set.indicator (Set.Ioo a b) (fun _ => m) u ≤ h u := by
      intro u
      by_cases hu : u ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem hu]
        exact Tent1D.tent1d_lower_bound X heights hab hu.1.le hu.2.le
      · rw [Set.indicator_of_notMem hu]
        exact OMA.R_arxiv_1806_10120_R1.tentDensity_nonneg X heights _
    have h_low_val : (∫ u : ℝ, Set.indicator (Set.Ioo a b) (fun _ => m) u) = (b - a) * m := by
      rw [MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    have hI_pos : 0 < ∫ x : OMA.S_arxiv_1806_10120.Space 1, g x := by
      rw [hg_int_eq_h]
      have hmono := MeasureTheory.integral_mono h_low_int hh_int h_low_le
      rw [h_low_val] at hmono
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hm_pos) hmono
    have hI_le : (∫ x : OMA.S_arxiv_1806_10120.Space 1, g x) ≤ 1 := by
      calc ∫ x : OMA.S_arxiv_1806_10120.Space 1, g x
          ≤ ∫ x : OMA.S_arxiv_1806_10120.Space 1, f x :=
            MeasureTheory.integral_mono hg_int hf.2.1 hg_le_f
        _ = 1 := hf.2.2.1
    have hI_eq : (∫ x : OMA.S_arxiv_1806_10120.Space 1, g x) = 1 := by
      rcases hI_le.eq_or_lt with heq1 | hlt1
      · exact heq1
      · exfalso
        set I := ∫ x : OMA.S_arxiv_1806_10120.Space 1, g x
        let g' : OMA.S_arxiv_1806_10120.Density 1 := fun x => I⁻¹ * g x
        have hg'_lc : OMA.S_arxiv_1806_10120.IsLogConcaveDensity g' :=
          Tent1D.rescaled_tent_isLogConcave X heights hI_pos hg_int rfl
        have hlik_g_eq : OMA.S_arxiv_1806_10120.likelihood X w g =
            OMA.S_arxiv_1806_10120.likelihood X w f := by
          unfold OMA.S_arxiv_1806_10120.likelihood
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [g, heights]
          rw [OMA.R_arxiv_1806_10120_R1.tentDensity_pole_eq_of_isLogConcaveDensity hf X hpos i]
        have hlik_g' : OMA.S_arxiv_1806_10120.likelihood X w g' =
            I⁻¹ * OMA.S_arxiv_1806_10120.likelihood X w f := by
          rw [Tent1D.likelihood_const_mul X w hw1 (inv_pos.mpr hI_pos)
            (fun i => OMA.R_arxiv_1806_10120_R1.tentDensity_nonneg X heights (X i)), hlik_g_eq]
        have hinv_gt : 1 < I⁻¹ := (one_lt_inv₀ hI_pos).mpr hlt1
        have hlik_gt : OMA.S_arxiv_1806_10120.likelihood X w f <
            OMA.S_arxiv_1806_10120.likelihood X w g' := by
          rw [hlik_g']
          nlinarith
        have hle_mle := hmle g' hg'_lc trivial
        linarith
    have hae_eq : g =ᵐ[MeasureTheory.volume] f :=
      (MeasureTheory.integral_eq_iff_of_ae_le hg_int hf.2.1
        (Filter.Eventually.of_forall hg_le_f)).mp (hI_eq.trans hf.2.2.1.symm)
    exact ⟨n, X, heights, hae_eq.symm⟩
