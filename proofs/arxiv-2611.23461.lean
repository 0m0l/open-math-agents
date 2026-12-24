import OMAStatements.S_arxiv_2611_23461

/-!
Affirmative answer to the question of arXiv:2611.23461, Section 7 (as quoted in the statement file):
a finite-perimeter embedding of `μ` forces the Gross embedding to have finite conformal perimeter.

Self-contained apart from Mathlib. Classical ingredients re-proved here (standard textbook facts):
the Hardy-Littlewood maximal inequality (via Vitali covering), Kolmogorov's weak-type trick for
holomorphic functions with positive real part, Levy's construction of Brownian motion, and
the optional-stopping argument for harmonic functions along a discretised Brownian path.
-/

open OMA.S_arxiv_2611_23461

open MeasureTheory Set Metric
open scoped ENNReal NNReal


private lemma level_lemma (u : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (O E : Set ℝ) (lam : ℝ≥0) (hlam : 0 < lam)
    (hL : LipschitzOnWith (lam/2) u (Oᶜ)) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxO : x ∉ O) (hyO : y ∉ O) (hE : E ⊆ Icc (u x) (u y)) 
    (hF : lam * volume (u ⁻¹' E ∩ Icc a b) ≤ volume E) :
    volume E ≤ lam * volume (O ∩ Icc a b) := by
  obtain ⟨v, hv, huv⟩ := hL.extend_real
  have himg : ∀ s : Set ℝ, volume (v '' s) ≤ (lam/2 : ℝ≥0) * volume s := by
    intro s
    have := (hv.lipschitzOnWith (s := s)).hausdorffMeasure_image_le (d := 1) zero_le_one
    simpa [hausdorffMeasure_real] using this
  have hsub : E ⊆ v '' (u ⁻¹' E ∩ Icc a b) ∪ v '' (O ∩ Icc a b) := by
    intro s hs
    have h1 := hE hs
    rw [huv hxO, huv hyO] at h1
    have h2 : s ∈ v '' (uIcc x y) := intermediate_value_uIcc hv.continuous.continuousOn (Icc_subset_uIcc h1)
    obtain ⟨z, hz, rfl⟩ := h2
    have hz' : z ∈ Icc a b := (uIcc_subset_Icc hx hy) hz
    by_cases hzO : z ∈ O
    · exact Or.inr ⟨z, ⟨hzO, hz'⟩, rfl⟩
    · refine Or.inl ⟨z, ⟨?_, hz'⟩, rfl⟩
      change u z ∈ E
      rw [huv hzO]; exact hs
  have hfin : volume E ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono hE)
  have h3 : volume E ≤ (lam/2 : ℝ≥0) * volume (u ⁻¹' E ∩ Icc a b) + (lam/2 : ℝ≥0) * volume (O ∩ Icc a b) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (himg _) (himg _)))
  have hA : volume (u ⁻¹' E ∩ Icc a b) ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
  have hB : volume (O ∩ Icc a b) ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
  lift volume E to ℝ≥0 using hfin with e
  lift volume (u ⁻¹' E ∩ Icc a b) to ℝ≥0 using hA with p
  lift volume (O ∩ Icc a b) to ℝ≥0 using hB with q
  norm_cast at *
  have h3' : (e:ℝ) ≤ lam/2*p + lam/2*q := by exact_mod_cast h3
  have hF' : (lam:ℝ)*p ≤ e := by exact_mod_cast hF
  have : (e:ℝ) ≤ lam * q := by linarith
  exact_mod_cast this

private def maxSet (w : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {x | ∃ r ∈ Ioc 0 Real.pi, 2 * r * lam < ∫ y in (x - r)..(x + r), w y}

private lemma lint_shift (g : ℝ → ℝ≥0∞) (hg : Function.Periodic g (2 * Real.pi)) (a b : ℝ) :
    ∫⁻ y in Ioc (a + 2 * Real.pi) (b + 2 * Real.pi), g y = ∫⁻ y in Ioc a b, g y := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) g (Ioc (a + 2 * Real.pi) (b + 2 * Real.pi))
  rw [← h]
  simp only [preimage_add_const_Ioc, add_sub_cancel_right]
  exact lintegral_congr fun y => hg y

private lemma lint_three (g : ℝ → ℝ≥0∞) (hg : Function.Periodic g (2 * Real.pi)) :
    ∫⁻ y in Ioc (-(2 * Real.pi)) (4 * Real.pi), g y ≤ 3 * ∫⁻ y in Ioc 0 (2 * Real.pi), g y := by
  have hpi := Real.pi_pos
  have h1 := lint_shift g hg (-(2 * Real.pi)) 0
  have h2 := lint_shift g hg 0 (2 * Real.pi)
  have h3 : Ioc (-(2 * Real.pi)) (4 * Real.pi) ⊆ (Ioc (-(2 * Real.pi)) 0 ∪ Ioc 0 (2 * Real.pi)) ∪ Ioc (0 + 2 * Real.pi) (2 * Real.pi + 2 * Real.pi) := by
    intro x hx
    simp only [mem_union, mem_Ioc] at *
    rcases le_or_gt x 0 with h | h
    · exact Or.inl (Or.inl ⟨hx.1, h⟩)
    · rcases le_or_gt x (2 * Real.pi) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr ⟨by linarith, by linarith [hx.2]⟩
  calc _ ≤ _ := lintegral_mono_set h3
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := add_le_add (lintegral_union_le _ _ _) le_rfl
    _ = _ := by
      rw [h2, ← h1]
      simp only [neg_add_cancel, zero_add]
      ring

private lemma weak_type (w : ℝ → ℝ) (hw : Continuous w) (hper : Function.Periodic w (2 * Real.pi))
    (lam : ℝ) (hlam : 0 < lam) :
    volume (maxSet w lam ∩ Icc 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (30 / lam) * ∫⁻ y in Ioc 0 (2 * Real.pi), ENNReal.ofReal (w y - lam / 2) := by
  classical
  have hpi := Real.pi_pos
  set A := maxSet w lam ∩ Icc 0 (2 * Real.pi) with hA
  have hch : ∀ x : ℝ, ∃ r : ℝ, x ∈ A → (r ∈ Ioc 0 Real.pi ∧ 2 * r * lam < ∫ y in (x - r)..(x + r), w y) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨r, hr, h⟩ := hx.1
      exact ⟨r, fun _ => ⟨hr, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hch
  obtain ⟨t, htA, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A (fun x => x) r Real.pi (fun a ha => (hr a ha).1.2) 5 (by norm_num)
  have htc : t.Countable := by
    refine hdisj.countable_of_nonempty_interior ?_
    intro a ha
    have h0 := (hr a (htA ha)).1.1
    exact ⟨a, ball_subset_interior_closedBall (mem_ball_self h0)⟩
  have hball : ∀ a ∈ t, volume (closedBall a (5 * r a)) ≤
      ENNReal.ofReal (10 / lam) * ∫⁻ y in closedBall a (r a), ENNReal.ofReal (w y - lam / 2) := by
    intro a ha
    obtain ⟨⟨h0, h1⟩, h2⟩ := hr a (htA ha)
    have hint : IntervalIntegrable (fun y => max (w y - lam/2) 0) volume (a - r a) (a + r a) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h3 : r a * lam ≤ ∫ y in (a - r a)..(a + r a), max (w y - lam/2) 0 := by
      have : ∫ y in (a - r a)..(a + r a), (w y - lam/2) ≤ ∫ y in (a - r a)..(a + r a), max (w y - lam/2) 0 :=
        intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) hint
          (fun x _ => le_max_left _ _)
      rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) (by simp)] at this
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith
    have h4 : ∫⁻ y in closedBall a (r a), ENNReal.ofReal (w y - lam / 2) =
        ENNReal.ofReal (∫ y in (a - r a)..(a + r a), max (w y - lam/2) 0) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, Real.closedBall_eq_Icc,
        ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun y => ?_
        simp [ENNReal.ofReal_max]
      · exact (Continuous.integrableOn_Icc (by fun_prop))
      · exact Filter.Eventually.of_forall fun y => le_max_right _ _
    rw [h4, ← ENNReal.ofReal_mul (by positivity), Real.volume_closedBall]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith
  have hsub : A ⊆ ⋃ a ∈ t, closedBall a (5 * r a) := by
    intro x hx
    obtain ⟨b, hb, hsb⟩ := hcov x hx
    exact mem_biUnion hb (hsb (mem_closedBall_self (hr x hx).1.1.le))
  calc volume A ≤ volume (⋃ a ∈ t, closedBall a (5 * r a)) := measure_mono hsub
    _ ≤ ∑' a : t, volume (closedBall (a:ℝ) (5 * r a)) := measure_biUnion_le _ htc _
    _ ≤ ∑' a : t, ENNReal.ofReal (10 / lam) * ∫⁻ y in closedBall (a:ℝ) (r a), ENNReal.ofReal (w y - lam / 2) :=
        ENNReal.tsum_le_tsum fun a => hball a a.2
    _ = ENNReal.ofReal (10 / lam) * ∫⁻ y in ⋃ a ∈ t, closedBall a (r a), ENNReal.ofReal (w y - lam / 2) := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion htc (fun a _ => measurableSet_closedBall) hdisj]
    _ ≤ ENNReal.ofReal (10 / lam) * ∫⁻ y in Ioc (-(2 * Real.pi)) (4 * Real.pi) , ENNReal.ofReal (w y - lam / 2) := by
        gcongr
        refine iUnion₂_subset fun a ha => ?_
        have h1 := (hr a (htA ha)).1
        have h2 := (htA ha).2
        rw [Real.closedBall_eq_Icc]
        intro z hz
        simp only [mem_Icc, mem_Ioc] at *
        constructor <;> linarith
    _ ≤ ENNReal.ofReal (10 / lam) * (3 * ∫⁻ y in Ioc 0 (2 * Real.pi), ENNReal.ofReal (w y - lam / 2)) := by
        gcongr
        exact lint_three _ (fun y => by simp only [hper y])
    _ = _ := by
        rw [← mul_assoc]
        congr 1
        rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma maximal_L2 (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) (c : ℝ) (hc : 0 < c)
    (hweak : ∀ lam : ℝ, 0 < lam → volume (maxSet w lam ∩ Icc 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (30 / lam) * ∫⁻ y in Ioc 0 (2 * Real.pi), ENNReal.ofReal (w y - lam / 2)) :
    ∫⁻ l in Ioi (0:ℝ), volume (maxSet w (√(c * l)) ∩ Icc 0 (2 * Real.pi)) ≤
      ∫⁻ y in Ioc 0 (2 * Real.pi), ENNReal.ofReal (120 / c * w y ^ 2) := by
  calc _ ≤ ∫⁻ l in Ioi (0:ℝ), ∫⁻ y in Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (30 / √(c * l)) * ENNReal.ofReal (w y - √(c * l) / 2) := by
        refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
        have hl' : 0 < √(c * l) := Real.sqrt_pos.2 (mul_pos hc hl)
        refine (hweak _ hl').trans ?_
        rw [lintegral_const_mul]
        exact (by fun_prop : Continuous fun y => w y - √(c * l) / 2).measurable.ennreal_ofReal
    _ = ∫⁻ y in Ioc 0 (2 * Real.pi), ∫⁻ l in Ioi (0:ℝ),
        ENNReal.ofReal (30 / √(c * l)) * ENNReal.ofReal (w y - √(c * l) / 2) := by
        rw [lintegral_lintegral_swap]
        apply Measurable.aemeasurable
        have := hw.measurable
        fun_prop
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        have hb : 0 ≤ 4 * w y ^ 2 / c := by have := hw0 y; positivity
        calc _ ≤ ∫⁻ l in Ioi (0:ℝ), (Ioc 0 (4 * w y ^ 2 / c)).indicator
              (fun l => ENNReal.ofReal (30 * w y / √c * l ^ (-(1/2) : ℝ))) l := by
              refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
              have hl0 : (0:ℝ) < l := hl
              have hl' : 0 < √(c * l) := Real.sqrt_pos.2 (mul_pos hc hl)
              by_cases h : l ∈ Ioc 0 (4 * w y ^ 2 / c)
              · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                have : 30 * w y / √c * l ^ (-(1/2) : ℝ) = 30 / √(c * l) * w y := by
                  rw [Real.rpow_neg hl0.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le]
                  field_simp
                rw [this]
                gcongr
                linarith
              · rw [indicator_of_notMem h]
                have h' : 4 * w y ^ 2 / c < l := by
                  by_contra hcon
                  exact h ⟨hl0, not_lt.1 hcon⟩
                rw [div_lt_iff₀ hc] at h'
                have : 2 * w y ≤ √(c * l) := by
                  apply Real.le_sqrt_of_sq_le
                  nlinarith
                rw [ENNReal.ofReal_of_nonpos (by linarith : w y - √(c * l) / 2 ≤ 0)]
                simp
          _ = ∫⁻ l in Ioc 0 (4 * w y ^ 2 / c), ENNReal.ofReal (30 * w y / √c * l ^ (-(1/2) : ℝ)) := by
              rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
              congr 2
              ext z; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; tauto
          _ = ENNReal.ofReal (120 / c * w y ^ 2) := by
              have hint : IntervalIntegrable (fun l : ℝ => 30 * w y / √c * l ^ (-(1/2) : ℝ)) volume 0 (4 * w y ^ 2 / c) :=
                (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
              rw [← ofReal_integral_eq_lintegral_ofReal
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 hint)]
              · congr 1
                rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
                  integral_rpow (Or.inl (by norm_num))]
                have h1 : (-(1/2) + 1 : ℝ) = 1/2 := by norm_num
                rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.zero_rpow (by norm_num)]
                have h2 : √(4 * w y ^ 2) = 2 * w y := by
                  rw [show 4 * w y ^ 2 = (2 * w y)^2 by ring, Real.sqrt_sq (by have := hw0 y; positivity)]
                rw [h2]
                have h3 : √c * √c = c := Real.mul_self_sqrt hc.le
                have h4 : 0 < √c := Real.sqrt_pos.2 hc
                field_simp
                nlinarith
              · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun l hl => ?_)
                have := hw0 y
                have := hl.1
                positivity

/-- kernel domination by parts -/
private lemma kernel_parts (w : ℝ → ℝ) (hw : Continuous w) (θ L d : ℝ) (hd : 0 < d) (hL : 0 ≤ L)
    (hθ : θ ∉ maxSet w L) :
    ∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2) * (w (θ + r) + w (θ - r)) ≤ Real.pi * L := by
  have hpi := Real.pi_pos
  have hW : ∀ r ∈ Icc 0 Real.pi, ∫ y in (θ - r)..(θ + r), w y ≤ 2 * r * L := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · simp [← h]
    · by_contra hcon
      exact hθ ⟨r, ⟨h, hr.2⟩, not_le.1 hcon⟩
  set Φ : ℝ → ℝ := fun r => 2 * r * L - ∫ y in (θ - r)..(θ + r), w y with hΦ
  have hΦ' : ∀ r, HasDerivAt Φ (2 * L - (w (θ + r) + w (θ - r))) r := by
    intro r
    have h1 : HasDerivAt (fun r => ∫ y in (0:ℝ)..(θ + r), w y) (w (θ + r)) r := by
      have := (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 (θ + r))
        hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).comp r ((hasDerivAt_id r).const_add θ)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun r => ∫ y in (0:ℝ)..(θ - r), w y) (-w (θ - r)) r := by
      have := (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 (θ - r))
        hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).comp r ((hasDerivAt_id r).const_sub θ)
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun r : ℝ => 2 * r * L) (2 * L) r := by
      simpa using ((hasDerivAt_id r).const_mul 2).mul_const L
    have h4 := h3.sub (h1.sub h2)
    have h5 : Φ = (fun r : ℝ => 2 * r * L) - ((fun r => ∫ y in (0:ℝ)..(θ + r), w y) - fun r => ∫ y in (0:ℝ)..(θ - r), w y) := by
      ext r
      simp only [hΦ, Pi.sub_apply]
      rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
    rw [h5]
    have h6 : 2 * L - (w (θ + r) + w (θ - r)) = 2 * L - (w (θ + r) - -w (θ - r)) := by ring
    rw [h6]
    exact h4
  have hk : ∀ r : ℝ, HasDerivAt (fun r : ℝ => d / (d^2 + r^2)) (-(2 * r * d) / (d^2 + r^2)^2) r := by
    intro r
    have h0 : d^2 + r^2 ≠ 0 := by positivity
    have := (hasDerivAt_const r d).div ((hasDerivAt_pow 2 r).const_add (d^2)) h0
    have h6 : -(2 * r * d) / (d^2 + r^2)^2 = (0 * (d ^ 2 + r ^ 2) - d * (((2:ℕ):ℝ) * r ^ (2 - 1))) / (d ^ 2 + r ^ 2) ^ 2 := by
      norm_num
      ring
    rw [h6]
    exact this
  have hcont : Continuous fun r : ℝ => -(2 * r * d) / (d^2 + r^2)^2 := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  have hcont2 : Continuous fun r : ℝ => d / (d^2 + r^2) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
    (fun r _ => hk r) (fun r _ => hΦ' r) (hcont.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun r => 2 * L - (w (θ + r) + w (θ - r))).intervalIntegrable _ _)
  have hneg : ∫ r in (0:ℝ)..Real.pi, -(2 * r * d) / (d^2 + r^2)^2 * Φ r ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hpi.le
    intro r hr
    rw [neg_nonneg]
    have h1 := hW r hr
    have h2 : 0 ≤ Φ r := by simp only [hΦ]; linarith
    have h3 : -(2 * r * d) / (d^2 + r^2)^2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have := hr.1
      nlinarith [mul_nonneg this hd.le]
    exact mul_nonpos_of_nonpos_of_nonneg h3 h2
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hΦpi : 0 ≤ Φ Real.pi := by
    have := hW Real.pi ⟨hpi.le, le_rfl⟩
    simp only [hΦ]; linarith
  have hge : 0 ≤ ∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2) * (2 * L - (w (θ + r) + w (θ - r))) := by
    rw [hparts, hΦ0]
    have : 0 ≤ d / (d^2 + Real.pi^2) * Φ Real.pi := by positivity
    linarith
  have hsplit : ∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2) * (2 * L - (w (θ + r) + w (θ - r))) =
      2 * L * (∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2)) - ∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2) * (w (θ + r) + w (θ - r)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · congr 1; ext r; ring
    · exact (hcont2.const_mul _).intervalIntegrable _ _
    · exact (hcont2.mul (by fun_prop)).intervalIntegrable _ _
  have hatan : ∫ r in (0:ℝ)..Real.pi, d / (d^2 + r^2) ≤ Real.pi / 2 := by
    have : ∀ r ∈ uIcc 0 Real.pi, HasDerivAt (fun r => Real.arctan (r / d)) (d / (d^2 + r^2)) r := by
      intro r _
      have := ((hasDerivAt_id r).div_const d).arctan
      convert this using 1
      simp only [id]
      field_simp
      try simp only [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (hcont2.intervalIntegrable _ _)]
    simp only [zero_div, Real.arctan_zero, sub_zero]
    exact (Real.arctan_lt_pi_div_two _).le
  rw [hsplit] at hge
  nlinarith [mul_le_mul_of_nonneg_left hatan hL]

private lemma expI_sub (a b : ℝ) : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
  rw [mul_sub, ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · ring

private lemma expI_dist (a b : ℝ) : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  rw [expI_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma expI_lower (a b : ℝ) (h : |a - b| ≤ Real.pi) :
    2 / Real.pi * |a - b| ≤ ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ := by
  rw [expI_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h2 : 2 / Real.pi * |(a - b) / 2| ≤ |Real.sin ((a - b) / 2)| := by
    apply Real.mul_abs_le_abs_sin
    rw [abs_div, abs_two]; linarith
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  rw [abs_div, abs_two] at h2
  linarith

private lemma cone_bound (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (ball 0 1))
    (hGc : Continuous fun t : ℝ => ‖G (Complex.exp (t * Complex.I))‖) (θ φ ρ L : ℝ) (hL : 0 ≤ L)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hφ : |φ - θ| ≤ 1 - ρ)
    (hθ : θ ∉ maxSet (fun t : ℝ => ‖G (Complex.exp (t * Complex.I))‖) L) :
    ‖G (ρ * Complex.exp (φ * Complex.I))‖ ≤ 26 * L := by
  have hpi := Real.pi_pos
  set w : ℝ → ℝ := fun t : ℝ => ‖G (Complex.exp (t * Complex.I))‖ with hw
  set z : ℂ := ρ * Complex.exp (φ * Complex.I) with hz
  have hznorm : ‖z‖ = ρ := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
  have hzb : z ∈ ball (0:ℂ) 1 := by simpa [hznorm] using hρ
  have hP := hG.circleAverage_poissonKernel_smul' hzb
  set d := 1 - ρ with hd
  have hd0 : 0 < d := by linarith
  have hker : ∀ ψ : ℝ, |ψ - θ| ≤ Real.pi →
      (1 - ρ^2) / ‖Complex.exp (ψ * Complex.I) - z‖^2 ≤ 52 * (d / (d^2 + (ψ - θ)^2)) := by
    intro ψ hψ
    set a := ‖Complex.exp (ψ * Complex.I) - z‖ with ha
    have h1 : d ≤ a := by
      have := norm_sub_norm_le (Complex.exp (ψ * Complex.I)) z
      rw [Complex.norm_exp_ofReal_mul_I, hznorm] at this
      exact this
    have h2 : ‖Complex.exp (θ * Complex.I) - z‖ ≤ 2 * d := by
      have e1 : Complex.exp (θ * Complex.I) - z = (Complex.exp (θ * Complex.I) - Complex.exp (φ * Complex.I)) +
          ((1 - ρ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by rw [hz]; push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hd0.le]
      have := expI_dist θ φ
      rw [abs_sub_comm] at this
      linarith
    have h3 := expI_lower ψ θ hψ
    have h4 : ‖Complex.exp (ψ * Complex.I) - Complex.exp (θ * Complex.I)‖ ≤ a + 2 * d := by
      have e1 : Complex.exp (ψ * Complex.I) - Complex.exp (θ * Complex.I) = (Complex.exp (ψ * Complex.I) - z) -
        (Complex.exp (θ * Complex.I) - z) := by ring
      rw [e1]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl h2)
    have h5 : |ψ - θ| ≤ 5 * a := by
      have h6 : 2 / Real.pi * |ψ - θ| ≤ 3 * a := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h6
      nlinarith [Real.pi_lt_d2]
    have h7 : (ψ - θ)^2 ≤ 25 * a^2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (ψ - θ)]
    have ha0 : 0 < a := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 1 - ρ^2 ≤ 2 * d := by rw [hd]; nlinarith
    have h9 : d^2 + (ψ - θ)^2 ≤ 26 * a^2 := by nlinarith
    have h10 : 0 ≤ 1 - ρ^2 := by nlinarith
    calc (1 - ρ^2) * (d^2 + (ψ - θ)^2) ≤ (2 * d) * (26 * a^2) := by gcongr
      _ = _ := by ring
  have hwc : Continuous w := hGc
  set k : ℝ → ℝ := fun ψ => (1 - ρ^2) / ‖Complex.exp (ψ * Complex.I) - z‖^2 * w ψ with hk
  have hne : ∀ ψ : ℝ, ‖Complex.exp (ψ * Complex.I) - z‖ ≠ 0 := by
    intro ψ h0
    have := norm_sub_norm_le (Complex.exp (ψ * Complex.I)) z
    rw [Complex.norm_exp_ofReal_mul_I, hznorm] at this
    linarith
  have hkc : Continuous k := by
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun ψ => pow_ne_zero _ (hne ψ)) hwc
  have hkper : Function.Periodic k (2 * Real.pi) := by
    intro ψ
    have : Complex.exp (((ψ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (ψ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hk, hw, this]
  have h1 : ‖G z‖ ≤ (2 * Real.pi)⁻¹ * ∫ ψ in (0:ℝ)..(2 * Real.pi), k ψ := by
    rw [← hP, Real.circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans (le_of_eq ?_)
    congr 1
    ext ψ
    have : 0 ≤ 1 - ρ^2 := by nlinarith
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, sub_zero, hznorm, norm_smul, hk, hw]
    rw [Complex.norm_exp_ofReal_mul_I, one_pow, norm_div, Real.norm_of_nonneg this, norm_pow, norm_norm]
  have h2 : ∫ ψ in (0:ℝ)..(2 * Real.pi), k ψ = ∫ r in (0:ℝ)..Real.pi, (k (θ + r) + k (θ - r)) := by
    have e1 := hkper.intervalIntegral_add_eq 0 (θ - Real.pi)
    rw [zero_add] at e1
    have i1 : IntervalIntegrable (fun r => k (θ + r)) volume 0 Real.pi := (hkc.comp (by fun_prop : Continuous fun r => θ + r)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => k (θ - r)) volume 0 Real.pi := (hkc.comp (by fun_prop : Continuous fun r => θ - r)).intervalIntegrable _ _
    rw [e1, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_comp_add_left (fun x => k x), intervalIntegral.integral_comp_sub_left (fun x => k x),
      add_zero, sub_zero, add_comm (∫ x in θ..(θ + Real.pi), k x), intervalIntegral.integral_add_adjacent_intervals (hkc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _)]
    congr 1; ring
  have h3 : ∫ r in (0:ℝ)..Real.pi, (k (θ + r) + k (θ - r)) ≤
      ∫ r in (0:ℝ)..Real.pi, 52 * (d / (d^2 + r^2) * (w (θ + r) + w (θ - r))) := by
    apply intervalIntegral.integral_mono_on hpi.le
    · exact ((hkc.comp (by fun_prop : Continuous fun r => θ + r)).add (hkc.comp (by fun_prop : Continuous fun r => θ - r))).intervalIntegrable _ _
    · refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.mul continuous_const (Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity) (by fun_prop))
    · intro r hr
      have e1 := hker (θ + r) (by simpa [abs_of_nonneg hr.1] using hr.2)
      have e2 := hker (θ - r) (by simpa [abs_of_nonneg hr.1] using hr.2)
      simp only [add_sub_cancel_left, sub_sub_cancel_left, neg_sq] at e1 e2
      have e3 : 0 ≤ w (θ + r) := norm_nonneg _
      have e4 : 0 ≤ w (θ - r) := norm_nonneg _
      simp only [hk]
      nlinarith [mul_le_mul_of_nonneg_right e1 e3, mul_le_mul_of_nonneg_right e2 e4]
  have h4 := kernel_parts w hwc θ L d hd0 hL hθ
  rw [intervalIntegral.integral_const_mul] at h3
  calc ‖G z‖ ≤ (2 * Real.pi)⁻¹ * (52 * (Real.pi * L)) := by
        refine h1.trans ?_
        rw [h2]
        gcongr
        linarith
    _ = 26 * L := by field_simp; ring



/-- Lipschitz estimate from the cone bound. -/
private lemma lip_of_cone (f : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (B : ℝ) (hB : 0 ≤ B)
    (θ θ' : ℝ)
    (h1 : ∀ φ ρ : ℝ, 0 ≤ ρ → ρ < 1 → |φ - θ| ≤ 1 - ρ → ‖deriv f (ρ * Complex.exp (φ * Complex.I))‖ ≤ B)
    (h2 : ∀ φ ρ : ℝ, 0 ≤ ρ → ρ < 1 → |φ - θ'| ≤ 1 - ρ → ‖deriv f (ρ * Complex.exp (φ * Complex.I))‖ ≤ B) :
    ‖f (Complex.exp (θ * Complex.I)) - f (Complex.exp (θ' * Complex.I))‖ ≤ 3 * B * |θ - θ'| := by
  have hopen : IsOpen (ball (0:ℂ) R) := isOpen_ball
  have hmem : ∀ ρ φ : ℝ, 0 ≤ ρ → ρ ≤ 1 → (ρ * Complex.exp (φ * Complex.I) : ℂ) ∈ ball (0:ℂ) R := by
    intro ρ φ h0 h1
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hd : ∀ z ∈ ball (0:ℂ) R, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hf z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  -- radial estimate
  have hrad : ∀ (φ : ℝ), (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ‖deriv f (ρ * Complex.exp (φ * Complex.I))‖ ≤ B) →
      ∀ ρ0 : ℝ, 0 ≤ ρ0 → ρ0 ≤ 1 → ‖f (Complex.exp (φ * Complex.I)) - f (ρ0 * Complex.exp (φ * Complex.I))‖ ≤ B * (1 - ρ0) := by
    intro φ hφ ρ0 h0 h1
    have hder : ∀ ρ ∈ Icc ρ0 1, HasDerivAt (fun ρ : ℝ => f (ρ * Complex.exp (φ * Complex.I)))
        (deriv f (ρ * Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I)) ρ := by
      intro ρ hρ
      have e1 : HasDerivAt (fun ρ : ℝ => (ρ * Complex.exp (φ * Complex.I) : ℂ)) (Complex.exp (φ * Complex.I)) ρ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const (Complex.exp (φ * Complex.I))
      exact (hd _ (hmem ρ φ (h0.trans hρ.1) hρ.2)).comp ρ e1
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun ρ : ℝ => f (ρ * Complex.exp (φ * Complex.I)))
      (f' := fun ρ : ℝ => deriv f (ρ * Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I)) (C := B) (a := ρ0) (b := 1)
      (fun ρ hρ => (hder ρ hρ).continuousAt.continuousWithinAt)
      (fun ρ hρ => (hder ρ (Ico_subset_Icc_self hρ)).hasDerivWithinAt)
      (fun ρ hρ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hφ ρ (h0.trans hρ.1) hρ.2) 1 ⟨h1, le_rfl⟩
    simpa using this
  set D := |θ - θ'| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  rcases eq_or_lt_of_le hD0 with h00 | hDpos
  · have : θ = θ' := by
      have := h00.symm
      rw [hD, abs_eq_zero] at this
      linarith
    rw [this]; simp; positivity
  -- choose ρ0
  set ρ0 : ℝ := max (1 - D) 0 with hρ0
  have hr0 : 0 ≤ ρ0 := le_max_right _ _
  have hr1 : ρ0 < 1 := max_lt (by linarith) one_pos
  have hr2 : 1 - ρ0 ≤ D := by have := le_max_left (1 - D) 0; linarith
  have e1 := hrad θ (fun ρ h0 h => h1 θ ρ h0 h (by simp; exact h.le)) ρ0 hr0 hr1.le
  have e2 := hrad θ' (fun ρ h0 h => h2 θ' ρ h0 h (by simp; exact h.le)) ρ0 hr0 hr1.le
  have e3 : ‖f (ρ0 * Complex.exp (θ * Complex.I)) - f (ρ0 * Complex.exp (θ' * Complex.I))‖ ≤ B * D := by
    rcases le_or_gt D 1 with hD1 | hD1
    · have hρ0' : ρ0 = 1 - D := max_eq_left (by linarith)
      have hder : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => f (ρ0 * Complex.exp (φ * Complex.I)))
          (deriv f (ρ0 * Complex.exp (φ * Complex.I)) * (ρ0 * (Complex.exp (φ * Complex.I) * Complex.I))) φ := by
        intro φ
        have e1 : HasDerivAt (fun φ : ℝ => (ρ0 * Complex.exp (φ * Complex.I) : ℂ)) (ρ0 * (Complex.exp (φ * Complex.I) * Complex.I)) φ := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I).cexp.const_mul (ρ0:ℂ)
          simpa using this
        exact (hd _ (hmem ρ0 φ hr0 hr1.le)).comp φ e1
      have := (convex_uIcc θ' θ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun φ : ℝ => f (ρ0 * Complex.exp (φ * Complex.I)))
        (C := B) (fun φ _ => (hder φ).hasDerivWithinAt) (fun φ hφ => by
          have h3 : |φ - θ| ≤ 1 - ρ0 := by
            rw [hρ0', sub_sub_cancel, hD]
            rw [abs_sub_comm φ θ]
            have := abs_sub_right_of_mem_uIcc hφ
            exact this
          have h4 := h1 φ ρ0 hr0 hr1 h3
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hr0]
          have h5 := norm_nonneg (deriv f (ρ0 * Complex.exp (φ * Complex.I)))
          nlinarith) left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using this
    · have hρ0' : ρ0 = 0 := max_eq_right (by linarith)
      rw [hρ0']; simp; positivity
  have e4 : f (Complex.exp (θ * Complex.I)) - f (Complex.exp (θ' * Complex.I)) =
      (f (Complex.exp (θ * Complex.I)) - f (ρ0 * Complex.exp (θ * Complex.I))) +
      (f (ρ0 * Complex.exp (θ * Complex.I)) - f (ρ0 * Complex.exp (θ' * Complex.I))) -
      (f (Complex.exp (θ' * Complex.I)) - f (ρ0 * Complex.exp (θ' * Complex.I))) := by ring
  rw [e4]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hr2 hB]

/-- a holomorphic square root of a nonvanishing function on a ball -/
private lemma exists_sqrt (F : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball 0 R)) (hF0 : ∀ z ∈ ball (0:ℂ) R, F z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ ∀ z ∈ ball (0:ℂ) R, F z = G z ^ 2 := by
  have hopen : IsOpen (ball (0:ℂ) R) := isOpen_ball
  have h0 : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hlog : DifferentiableOn ℂ (fun z => deriv F z / F z) (ball 0 R) := (hF.deriv hopen).div hF hF0
  obtain ⟨g, hg⟩ := hlog.isExactOn_ball
  have hgd : ∀ z ∈ ball (0:ℂ) R, HasDerivAt g (deriv F z / F z) z := hg
  have hFd : ∀ z ∈ ball (0:ℂ) R, HasDerivAt F (deriv F z) z := fun z hz =>
    ((hF z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hconst : ∀ z ∈ ball (0:ℂ) R, F z * Complex.exp (-g z) = F 0 * Complex.exp (-g 0) := by
    intro z hz
    have hder : ∀ z ∈ ball (0:ℂ) R, HasDerivAt (fun z => F z * Complex.exp (-g z)) 0 z := by
      intro z hz
      have h := (hFd z hz).mul (hgd z hz).neg.cexp
      have e : deriv F z * Complex.exp (-g z) + F z * (Complex.exp (-g z) * -(deriv F z / F z)) = 0 := by
        have := hF0 z hz
        field_simp
        ring
      rw [← e]
      exact h
    exact (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun z => F z * Complex.exp (-g z))
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen hopen hz]
        have := (hder z hz).hasFDerivAt.fderiv
        rw [this]; ext; simp) hz h0
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (F 0 * Complex.exp (-g 0)) (n := 2) (by norm_num)
  refine ⟨fun z => c * Complex.exp (g z / 2), ?_, ?_⟩
  · intro z hz
    exact ((hgd z hz).differentiableAt.div_const 2).cexp.const_mul c |>.differentiableWithinAt
  · intro z hz
    have h1 := hconst z hz
    rw [mul_pow, hc, ← h1, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have : -g z + ((2:ℕ):ℂ) * (g z / 2) = 0 := by push_cast; ring
    rw [this]; simp



private noncomputable def Fs {S : Type*} [MeasurableSpace S] (σ : Measure S) (t : S → ℝ) (z : ℂ) : ℂ :=
  ∫ s, (1 - z * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹ ∂σ

private lemma norm_expm (x : ℝ) : ‖Complex.exp (-(x : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

private lemma ker_lower (z : ℂ) (x : ℝ) : 1 - ‖z‖ ≤ ‖1 - z * Complex.exp (-(x : ℂ) * Complex.I)‖ := by
  have := norm_sub_norm_le (1:ℂ) (z * Complex.exp (-(x : ℂ) * Complex.I))
  rwa [norm_mul, norm_expm, mul_one, norm_one] at this

private lemma ker_ne (z : ℂ) (hz : ‖z‖ < 1) (x : ℝ) : 1 - z * Complex.exp (-(x : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := ker_lower z x
  rw [h, norm_zero] at this
  linarith

private lemma ker_bound (z : ℂ) (hz : ‖z‖ < 1) (x : ℝ) : ‖(1 - z * Complex.exp (-(x : ℂ) * Complex.I))⁻¹‖ ≤ (1 - ‖z‖)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by linarith) (ker_lower z x)

private lemma ker_re_pos (z : ℂ) (hz : ‖z‖ < 1) (x : ℝ) : 0 ≤ ((1 - z * Complex.exp (-(x : ℂ) * Complex.I))⁻¹).re := by
  rw [Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have := Complex.re_le_norm (z * Complex.exp (-(x : ℂ) * Complex.I))
  rw [norm_mul, norm_expm, mul_one] at this
  simp only [Complex.sub_re, Complex.one_re]
  linarith

section
variable {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsFiniteMeasure σ] (t : S → ℝ) (ht : Measurable t)
include ht

private lemma ker_meas (z : ℂ) : Measurable fun s => (1 - z * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹ := by
  fun_prop

private lemma ker_int (z : ℂ) (hz : ‖z‖ < 1) : Integrable (fun s => (1 - z * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹) σ :=
  Integrable.of_bound (ker_meas t ht z).aestronglyMeasurable ((1 - ‖z‖)⁻¹) (Filter.Eventually.of_forall fun s => ker_bound z hz (t s))

private lemma Fs_diff : DifferentiableOn ℂ (Fs σ t) (ball 0 1) := by
  intro z0 hz0
  have hz0' : ‖z0‖ < 1 := by simpa using hz0
  set ε := (1 - ‖z0‖) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hb : ∀ z ∈ ball z0 ε, ‖z‖ < 1 ∧ ε ≤ 1 - ‖z‖ := by
    intro z hz
    have h1 : ‖z - z0‖ < ε := by simpa [dist_eq_norm] using hz
    have h2 : ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := by simpa using norm_add_le (z - z0) z0
    constructor <;> linarith
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (𝕜 := ℂ)
    (F := fun z s => (1 - z * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹) (x₀ := z0) (s := ball z0 ε)
    (F' := fun z s => Complex.exp (-(t s : ℂ) * Complex.I) / (1 - z * Complex.exp (-(t s : ℂ) * Complex.I))^2)
    (bound := fun _ => (ε^2)⁻¹) (ball_mem_nhds z0 hε0)
    (Filter.Eventually.of_forall fun z => (ker_meas t ht z).aestronglyMeasurable)
    (ker_int σ t ht z0 hz0')
    (by apply Measurable.aestronglyMeasurable; fun_prop)
    (Filter.Eventually.of_forall fun s z hz => by
      obtain ⟨h1, h2⟩ := hb z hz
      rw [norm_div, norm_expm, norm_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε0.le (h2.trans (ker_lower z _)) 2))
    (integrable_const _)
    (Filter.Eventually.of_forall fun s z hz => by
      obtain ⟨h1, h2⟩ := hb z hz
      have e1 : HasDerivAt (fun z : ℂ => 1 - z * Complex.exp (-(t s : ℂ) * Complex.I)) (-(Complex.exp (-(t s : ℂ) * Complex.I))) z := by
        simpa using ((hasDerivAt_id z).mul_const (Complex.exp (-(t s : ℂ) * Complex.I))).const_sub 1
      have e2 := e1.inv (ker_ne z h1 _)
      rw [neg_neg] at e2
      exact e2)
  exact this.2.differentiableAt.differentiableWithinAt

private lemma Fs_re (z : ℂ) (hz : ‖z‖ < 1) : (Fs σ t z).re = ∫ s, ((1 - z * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹).re ∂σ := by
  have := integral_re (ker_int σ t ht z hz)
  exact this.symm

private lemma Fs_re_nonneg (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ (Fs σ t z).re := by
  rw [Fs_re σ t ht z hz]
  exact integral_nonneg fun s => ker_re_pos z hz _

omit ht in
private lemma Fs_zero : Fs σ t 0 = (σ.real univ : ℂ) := by
  simp [Fs]

private lemma mean_value (B : ℂ → ℂ) (hB : DifferentiableOn ℂ B (ball 0 1)) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫ θ in (0:ℝ)..(2 * Real.pi), (B (ρ * Complex.exp (θ * Complex.I))).re = 2 * Real.pi * (B 0).re := by
  have hsub : closedBall (0:ℂ) |ρ| ⊆ ball 0 1 := closedBall_subset_ball (by rwa [abs_of_nonneg h0])
  have hd : DiffContOnCl ℂ B (ball 0 |ρ|) := (hB.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have h := hd.circleAverage
  rw [Real.circleAverage_def] at h
  have hcont : Continuous fun θ : ℝ => B (circleMap 0 ρ θ) :=
    (hB.continuousOn).comp_continuous (continuous_circleMap 0 ρ) fun θ => by
      simp [abs_of_nonneg h0, h1]
  have h2 : ∫ θ in (0:ℝ)..(2 * Real.pi), B (circleMap 0 ρ θ) = (2 * Real.pi : ℝ) • B 0 := by
    rw [← h, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have h3 := congrArg Complex.re h2
  have h4 := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  simp only [Complex.reCLM_apply] at h4
  rw [← h4] at h3
  simpa [circleMap_zero] using h3

omit ht in
private lemma norm_z (ρ θ : ℝ) (h0 : 0 ≤ ρ) : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]

private lemma Fs_cont (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Continuous fun θ : ℝ => Fs σ t (ρ * Complex.exp (θ * Complex.I)) :=
  (Fs_diff σ t ht).continuousOn.comp_continuous (by fun_prop) fun θ => by
    rw [mem_ball_zero_iff, norm_z ρ θ h0]; exact h1

private lemma Fs_weak (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (l : ℝ) (hl : 0 < l) :
    volume {θ ∈ Ioc 0 (2 * Real.pi) | l ≤ ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖} ≤ ENNReal.ofReal (4 * Real.pi * σ.real univ / l) := by
  have hpi := Real.pi_pos
  set F := Fs σ t with hF
  have hre : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (F z).re := fun z hz => Fs_re_nonneg σ t ht z (by simpa using hz)
  have hne : ∀ z ∈ ball (0:ℂ) 1, F z + l ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp at this
    linarith [hre z hz]
  have hB : DifferentiableOn ℂ (fun z => F z / (F z + l)) (ball 0 1) :=
    (Fs_diff σ t ht).div ((Fs_diff σ t ht).add_const _) hne
  have hmv := mean_value t ht _ hB ρ h0 h1
  have hBre : ∀ z ∈ ball (0:ℂ) 1, (F z / (F z + l)).re = (‖F z‖^2 + l * (F z).re) / (‖F z‖^2 + 2 * l * (F z).re + l^2) := by
    intro z hz
    rw [Complex.div_re, ← add_div]
    have e1 : Complex.normSq (F z + l) = ‖F z‖^2 + 2 * l * (F z).re + l^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; simp; ring
    rw [e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1
    simp; ring
  have hBnn : ∀ θ : ℝ, 0 ≤ (F (ρ * Complex.exp (θ * Complex.I)) / (F (ρ * Complex.exp (θ * Complex.I)) + l)).re := by
    intro θ
    have hz : (ρ * Complex.exp (θ * Complex.I) : ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_z ρ θ h0]; exact h1
    rw [hBre _ hz]
    have := hre _ hz
    positivity
  have hBcont : Continuous fun θ : ℝ => (F (ρ * Complex.exp (θ * Complex.I)) / (F (ρ * Complex.exp (θ * Complex.I)) + l)).re :=
    Complex.continuous_re.comp (hB.continuousOn.comp_continuous (by fun_prop) fun θ => by
      rw [mem_ball_zero_iff, norm_z ρ θ h0]; exact h1)
  have h2 : ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (F (ρ * Complex.exp (θ * Complex.I)) / (F (ρ * Complex.exp (θ * Complex.I)) + l)).re
      = ENNReal.ofReal (2 * Real.pi * (F 0 / (F 0 + l)).re) := by
    rw [← hmv, intervalIntegral.integral_of_le (by positivity), ofReal_integral_eq_lintegral_ofReal]
    · exact (hBcont.intervalIntegrable 0 (2 * Real.pi)).1
    · exact Filter.Eventually.of_forall hBnn
  have h3 := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (f := fun θ : ℝ => ENNReal.ofReal (F (ρ * Complex.exp (θ * Complex.I)) / (F (ρ * Complex.exp (θ * Complex.I)) + l)).re)
    (hBcont.measurable.ennreal_ofReal.aemeasurable) (ENNReal.ofReal (1/2))
  rw [h2] at h3
  have h4 : volume {θ ∈ Ioc 0 (2 * Real.pi) | l ≤ ‖F (ρ * Complex.exp (θ * Complex.I))‖} ≤
      (volume.restrict (Ioc 0 (2 * Real.pi))) {θ : ℝ | ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (F (ρ * Complex.exp (θ * Complex.I)) / (F (ρ * Complex.exp (θ * Complex.I)) + l)).re} := by
    rw [Measure.restrict_apply' measurableSet_Ioc]
    apply measure_mono
    rintro θ ⟨hθ, hθ2⟩
    refine ⟨?_, hθ⟩
    apply ENNReal.ofReal_le_ofReal
    have hz : (ρ * Complex.exp (θ * Complex.I) : ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, norm_z ρ θ h0]; exact h1
    rw [hBre _ hz]
    have h5 := hre _ hz
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h6 : (F 0 / (F 0 + l)).re ≤ σ.real univ / l := by
    have hm : 0 ≤ σ.real univ := measureReal_nonneg
    rw [hF, Fs_zero, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left hm hl (by linarith)
  have h7 : volume {θ ∈ Ioc 0 (2 * Real.pi) | l ≤ ‖F (ρ * Complex.exp (θ * Complex.I))‖} = ENNReal.ofReal 2 * (ENNReal.ofReal (1/2) * volume {θ ∈ Ioc 0 (2 * Real.pi) | l ≤ ‖F (ρ * Complex.exp (θ * Complex.I))‖}) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [h7]
  calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * Real.pi * (σ.real univ / l)) := by
        gcongr
        refine (mul_le_mul_right h4 _).trans (h3.trans ?_)
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

private lemma Fs_sq (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ^ 2) ≤
      2 * ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ((Fs σ t (ρ * Complex.exp (θ * Complex.I))).re ^ 2) := by
  have hpi := Real.pi_pos
  have hc := Fs_cont σ t ht ρ h0 h1
  have hmv := mean_value t ht _ ((Fs_diff σ t ht).pow 2) ρ h0 h1
  have h2 : ∀ z : ℂ, ‖z‖^2 = 2 * z.re^2 - (z^2).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two z, Complex.mul_re]; ring
  have c1 : Continuous fun θ : ℝ => ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ^ 2 := by fun_prop
  have c2 : Continuous fun θ : ℝ => (Fs σ t (ρ * Complex.exp (θ * Complex.I))).re ^ 2 := (Complex.continuous_re.comp hc).pow 2
  have c3 : Continuous fun θ : ℝ => ((Fs σ t (ρ * Complex.exp (θ * Complex.I)))^2).re := Complex.continuous_re.comp (hc.pow 2)
  have h3 : ∫ θ in (0:ℝ)..(2 * Real.pi), ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ^ 2 ≤
      2 * ∫ θ in (0:ℝ)..(2 * Real.pi), (Fs σ t (ρ * Complex.exp (θ * Complex.I))).re ^ 2 := by
    simp_rw [h2]
    rw [intervalIntegral.integral_sub ((c2.const_mul 2).intervalIntegrable _ _) (c3.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    simp only [Pi.pow_apply] at hmv
    rw [hmv, Fs_zero, ← Complex.ofReal_pow, Complex.ofReal_re]
    have : 0 ≤ 2 * Real.pi * σ.real univ ^ 2 := by positivity
    linarith
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)] at h3
  rw [← ofReal_integral_eq_lintegral_ofReal (c1.intervalIntegrable 0 (2 * Real.pi)).1 (Filter.Eventually.of_forall fun θ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal (c2.intervalIntegrable 0 (2 * Real.pi)).1 (Filter.Eventually.of_forall fun θ => by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h3
end


private noncomputable def kk (ρ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - ρ * Complex.exp (y * Complex.I))⁻¹).re

private lemma kk_cont (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Continuous fun y : ℝ => ((1 - ρ * Complex.exp (y * Complex.I))⁻¹).re := by
  refine Complex.continuous_re.comp (Continuous.inv₀ (by fun_prop) fun y => ?_)
  intro h
  have h2 := norm_sub_norm_le (1:ℂ) (ρ * Complex.exp (y * Complex.I))
  rw [h, norm_z ρ y h0, norm_zero, norm_one] at h2
  linarith

private lemma kk_meas (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Measurable (kk ρ) :=
  (kk_cont ρ h0 h1).measurable.ennreal_ofReal

private lemma kk_per (ρ : ℝ) : Function.Periodic (kk ρ) (2 * Real.pi) := by
  intro y
  have : Complex.exp (((y + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (y * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [kk, this]

private lemma kk_int (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a : ℝ) :
    ∫⁻ y in Ioc a (a + 2 * Real.pi), kk ρ y = ENNReal.ofReal (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hc := kk_cont ρ h0 h1
  have hB : DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (ball 0 1) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.inv (by fun_prop) ?_)
    intro h
    have : z = 1 := by linear_combination -h
    simp [this] at hz
  have hmv := mean_value (S := Unit) (fun _ => 0) measurable_const _ hB ρ h0 h1
  have hnn : ∀ y : ℝ, 0 ≤ ((1 - ρ * Complex.exp (y * Complex.I))⁻¹).re := by
    intro y
    have := ker_re_pos (ρ * Complex.exp (y * Complex.I)) (by rw [norm_z ρ y h0]; exact h1) 0
    simpa using this
  have hp : Function.Periodic (fun y : ℝ => ((1 - ρ * Complex.exp (y * Complex.I))⁻¹).re) (2 * Real.pi) := by
    intro y
    have : Complex.exp (((y + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (y * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [this]
  have e := hp.intervalIntegral_add_eq a 0
  rw [zero_add, hmv] at e
  unfold kk
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.intervalIntegrable a (a + 2 * Real.pi)).1 (Filter.Eventually.of_forall hnn),
    ← intervalIntegral.integral_of_le (by linarith), e]
  simp

private lemma kk_int_left (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (c : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), kk ρ (θ - c) = ENNReal.ofReal (2 * Real.pi) := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight c).measurableEmbedding (kk ρ) (Ioc (-c) (-c + 2 * Real.pi))
  rw [kk_int ρ h0 h1] at h
  rw [← h]
  congr 2
  ext x; simp only [mem_Ioc, mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma kk_int_right (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (θ : ℝ) :
    ∫⁻ x in Ioc (-Real.pi) Real.pi, kk ρ (θ - x) ≤ ENNReal.ofReal (2 * Real.pi) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) θ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft θ).measurableEmbedding (kk ρ) (Ico (θ - Real.pi) (θ - Real.pi + 2 * Real.pi))
  rw [setLIntegral_congr Ico_ae_eq_Ioc, kk_int ρ h0 h1] at h
  rw [← h]
  refine lintegral_mono_set ?_
  intro x; simp only [mem_Ioc, mem_preimage, mem_Ico]; rintro ⟨h1, h2⟩; constructor <;> linarith

section
variable {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsFiniteMeasure σ] (t : S → ℝ) (ht : Measurable t)
  (V : S → ℝ≥0∞) (hV : Measurable V)
  (H : ∀ v : ℝ≥0∞, v ≠ ∞ → ∀ h : ℝ → ℝ≥0∞, Measurable h → ∫⁻ s in {s | V s ≤ v}, h (t s) ∂σ ≤ 2 * v * ∫⁻ x in Ioc (-Real.pi) Real.pi, h x)
include ht

private lemma Fs_re_eq (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (θ : ℝ) :
    ENNReal.ofReal (Fs σ t (ρ * Complex.exp (θ * Complex.I))).re = ∫⁻ s, kk ρ (θ - t s) ∂σ := by
  have hz : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := by rw [norm_z ρ θ h0]; exact h1
  have hi : Integrable (fun s => ((1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-(t s : ℂ) * Complex.I))⁻¹).re) σ := (ker_int σ t ht _ hz).re
  rw [Fs_re σ t ht _ hz, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun s => ker_re_pos _ hz _)]
  refine lintegral_congr fun s => ?_
  unfold kk
  congr 4
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

include hV H in
private lemma Fs_L2 (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (l : ℝ≥0∞) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖Fs (σ.restrict {s | V s ≤ l}) t (ρ * Complex.exp (θ * Complex.I))‖ ^ 2) ≤
      8 * ENNReal.ofReal (2 * Real.pi) ^ 2 * ∫⁻ s in {s | V s ≤ l}, V s ∂σ := by
  set σ' := σ.restrict {s | V s ≤ l} with hσ'
  have hkm := kk_meas ρ h0 h1
  have hSm : ∀ v, MeasurableSet {s | V s ≤ v} := fun v => measurableSet_le hV measurable_const
  have hH' : ∀ θ : ℝ, ∀ s, ∫⁻ s' in {s' | V s' ≤ V s}, kk ρ (θ - t s') ∂σ' ≤ 2 * V s * ENNReal.ofReal (2 * Real.pi) := by
    intro θ s
    by_cases hVs : V s = ∞
    · rw [hVs]
      have : (2 * ∞ * ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞) = ∞ := by
        rw [ENNReal.mul_top (by norm_num), ENNReal.top_mul]
        have := Real.pi_pos
        simpa using this
      rw [this]; exact le_top
    calc _ ≤ ∫⁻ s' in {s' | V s' ≤ V s}, kk ρ (θ - t s') ∂σ :=
          lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self) le_rfl
      _ ≤ 2 * V s * ∫⁻ x in Ioc (-Real.pi) Real.pi, kk ρ (θ - x) := H (V s) hVs (fun x => kk ρ (θ - x)) (by fun_prop)
      _ ≤ _ := by gcongr; exact kk_int_right ρ h0 h1 θ
  refine (Fs_sq σ' t ht ρ h0 h1).trans ?_
  have hpt : ∀ θ : ℝ, ENNReal.ofReal ((Fs σ' t (ρ * Complex.exp (θ * Complex.I))).re ^ 2) ≤
      4 * ENNReal.ofReal (2 * Real.pi) * ∫⁻ s, kk ρ (θ - t s) * V s ∂σ' := by
    intro θ
    have hz : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := by rw [norm_z ρ θ h0]; exact h1
    rw [ENNReal.ofReal_pow (Fs_re_nonneg σ' t ht _ hz), Fs_re_eq σ' t ht ρ h0 h1 θ]
    have hm : Measurable fun s => kk ρ (θ - t s) := by fun_prop
    set p : S → ℝ≥0∞ := fun s => kk ρ (θ - t s) with hp
    have hE : MeasurableSet {q : S × S | V q.2 ≤ V q.1} := measurableSet_le (hV.comp measurable_snd) (hV.comp measurable_fst)
    have hE' : MeasurableSet {q : S × S | V q.1 ≤ V q.2} := measurableSet_le (hV.comp measurable_fst) (hV.comp measurable_snd)
    have hind : ∀ s, ∫⁻ s', {s' | V s' ≤ V s}.indicator p s' ∂σ' = ∫⁻ s' in {s' | V s' ≤ V s}, p s' ∂σ' :=
      fun s => lintegral_indicator (hSm _) _
    obtain ⟨A, hA⟩ : ∃ A : S → S → ℝ≥0∞, A = fun s s' => p s * {s' | V s' ≤ V s}.indicator p s' := ⟨_, rfl⟩
    have hAm : Measurable (Function.uncurry A) := by
      have : Function.uncurry A = fun q : S × S => p q.1 * {q : S × S | V q.2 ≤ V q.1}.indicator (fun q => p q.2) q := by
        ext ⟨a, b⟩; simp [hA, Function.uncurry, indicator]
      rw [this]
      exact (hm.comp measurable_fst).mul ((hm.comp measurable_snd).indicator hE)
    calc (∫⁻ s, p s ∂σ') ^ 2 = ∫⁻ s, ∫⁻ s', p s * p s' ∂σ' ∂σ' := by
          rw [pow_two, ← lintegral_mul_const _ hm]
          refine lintegral_congr fun s => ?_
          rw [lintegral_const_mul _ hm]
      _ ≤ ∫⁻ s, ∫⁻ s', (A s s' + A s' s) ∂σ' ∂σ' := by
          refine lintegral_mono fun s => lintegral_mono fun s' => ?_
          simp only [hA, indicator, mem_ofPred_eq]
          rcases le_total (V s') (V s) with h | h
          · rw [if_pos h]; exact le_self_add
          · rw [if_pos h, mul_comm (p s) (p s')]; exact le_add_self
      _ = 2 * ∫⁻ s, ∫⁻ s', A s s' ∂σ' ∂σ' := by
          have m1 : ∀ s, Measurable (A s) := fun s => hAm.comp (measurable_prodMk_left (x := s))
          have e1 : ∀ s, ∫⁻ s', (A s s' + A s' s) ∂σ' = ∫⁻ s', A s s' ∂σ' + ∫⁻ s', A s' s ∂σ' := fun s => lintegral_add_left (m1 s) _
          have m2 : Measurable fun s => ∫⁻ s', A s s' ∂σ' := hAm.lintegral_prod_right'
          have e2 : ∫⁻ s, ∫⁻ s', A s s' ∂σ' ∂σ' = ∫⁻ s, ∫⁻ s', A s' s ∂σ' ∂σ' := lintegral_lintegral_swap hAm.aemeasurable
          rw [lintegral_congr e1, lintegral_add_left m2, ← e2, two_mul]
      _ ≤ 2 * ∫⁻ s, p s * (2 * V s * ENNReal.ofReal (2 * Real.pi)) ∂σ' := by
          gcongr with s
          simp only [hA]
          rw [lintegral_const_mul _ (hm.indicator (hSm _)), hind]
          gcongr
          exact hH' θ s
      _ = _ := by
          rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr fun s => ?_
          ring
  calc _ ≤ 2 * ∫⁻ θ in Ioc 0 (2 * Real.pi), 4 * ENNReal.ofReal (2 * Real.pi) * ∫⁻ s, kk ρ (θ - t s) * V s ∂σ' := by
        gcongr with θ; exact hpt θ
    _ = 2 * (4 * ENNReal.ofReal (2 * Real.pi) * ∫⁻ s, (∫⁻ θ in Ioc 0 (2 * Real.pi), kk ρ (θ - t s) * V s) ∂σ') := by
        have hmm : Measurable (Function.uncurry fun (θ : ℝ) (s : S) => kk ρ (θ - t s) * V s) := by
          simp only [Function.uncurry_def]; fun_prop
        have hmr : Measurable fun θ : ℝ => ∫⁻ s, kk ρ (θ - t s) * V s ∂σ' := hmm.lintegral_prod_right'
        rw [lintegral_const_mul _ hmr, lintegral_lintegral_swap hmm.aemeasurable]
    _ = _ := by
        have : ∀ s, ∫⁻ θ in Ioc 0 (2 * Real.pi), kk ρ (θ - t s) * V s = ENNReal.ofReal (2 * Real.pi) * V s := by
          intro s
          rw [lintegral_mul_const _ (by fun_prop), kk_int_left ρ h0 h1]
        simp_rw [this]
        rw [lintegral_const_mul _ hV]
        ring

include hV H in
/-- distributional estimate for the Cauchy-type integral. -/
private lemma F_lemma (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a : ℝ) (ha : 0 ≤ a) (W : Set ℝ) (hW : W ⊆ Ioc 0 (2 * Real.pi)) :
    ∫⁻ θ in W, ENNReal.ofReal ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤
      volume W * ENNReal.ofReal a + 32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * σ univ +
        ENNReal.ofReal (8 * Real.pi) * ∫⁻ l in Ioi a, σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l := by
  have hpi := Real.pi_pos
  have hc := Fs_cont σ t ht ρ h0 h1
  have hSm : ∀ v, MeasurableSet {s | V s ≤ v} := fun v => measurableSet_le hV measurable_const
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun θ => norm_nonneg _) hc.norm.measurable.aemeasurable]
  have hsplit : Ioi (0:ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha).symm
  rw [hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [add_assoc]
  gcongr
  · calc _ ≤ ∫⁻ _ in Ioc 0 a, volume W := by
          refine lintegral_mono fun l => ?_
          refine (measure_mono (subset_univ _)).trans ?_
          simp
      _ = _ := by simp
  · set m : ℝ → ℝ≥0∞ := fun l => ∫⁻ s in {s | V s ≤ ENNReal.ofReal l}, V s ∂σ with hm
    have key : ∀ l ∈ Ioi a, (volume.restrict W) {θ : ℝ | l < ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖} ≤
        32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * (ENNReal.ofReal (l^2)⁻¹ * m l) +
        ENNReal.ofReal (8 * Real.pi) * (σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l) := by
      intro l hl
      have hl0 : 0 < l := lt_of_le_of_lt ha hl
      set G := {s | V s ≤ ENNReal.ofReal l} with hG
      have hGc : Gᶜ = {s | ENNReal.ofReal l < V s} := by ext s; simp [hG]
      set F1 := fun θ : ℝ => Fs (σ.restrict G) t (ρ * Complex.exp (θ * Complex.I)) with hF1
      set F2 := fun θ : ℝ => Fs (σ.restrict Gᶜ) t (ρ * Complex.exp (θ * Complex.I)) with hF2
      have hadd : ∀ θ : ℝ, Fs σ t (ρ * Complex.exp (θ * Complex.I)) = F1 θ + F2 θ := by
        intro θ
        exact (integral_add_compl (hSm _) (ker_int σ t ht _ (by rw [norm_z ρ θ h0]; exact h1))).symm
      have hsub : {θ : ℝ | l < ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖} ∩ Ioc 0 (2 * Real.pi) ⊆
          {θ ∈ Ioc 0 (2 * Real.pi) | l/2 ≤ ‖F1 θ‖} ∪ {θ ∈ Ioc 0 (2 * Real.pi) | l/2 ≤ ‖F2 θ‖} := by
        rintro θ ⟨h2, h3⟩
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hcon
        have h4 := hcon.1 h3
        have h5 := hcon.2 h3
        simp only [mem_ofPred_eq] at h2
        rw [hadd] at h2
        linarith [norm_add_le (F1 θ) (F2 θ)]
      have hg : volume {θ ∈ Ioc 0 (2 * Real.pi) | l/2 ≤ ‖F1 θ‖} ≤ 32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * (ENNReal.ofReal (l^2)⁻¹ * m l) := by
        have c1 : Measurable fun θ => ENNReal.ofReal (‖F1 θ‖^2) := (((Fs_cont (σ.restrict G) t ht ρ h0 h1).norm.pow 2).measurable).ennreal_ofReal
        have e1 := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioc 0 (2 * Real.pi))) c1.aemeasurable (ENNReal.ofReal ((l/2)^2))
        have e2 := e1.trans (Fs_L2 σ t ht V hV H ρ h0 h1 (ENNReal.ofReal l))
        have e3 : volume {θ ∈ Ioc 0 (2 * Real.pi) | l/2 ≤ ‖F1 θ‖} ≤ (volume.restrict (Ioc 0 (2 * Real.pi))) {θ | ENNReal.ofReal ((l/2)^2) ≤ ENNReal.ofReal (‖F1 θ‖^2)} := by
          rw [Measure.restrict_apply' measurableSet_Ioc]
          apply measure_mono
          rintro θ ⟨h2, h3⟩
          exact ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h3 2), h2⟩
        have e4 : (1:ℝ≥0∞) = ENNReal.ofReal (4 * (l^2)⁻¹) * ENNReal.ofReal ((l/2)^2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]; congr 1; field_simp; norm_num
        calc _ ≤ _ := e3
          _ = ENNReal.ofReal (4 * (l^2)⁻¹) * (ENNReal.ofReal ((l/2)^2) * (volume.restrict (Ioc 0 (2 * Real.pi))) {θ | ENNReal.ofReal ((l/2)^2) ≤ ENNReal.ofReal (‖F1 θ‖^2)}) := by
              rw [← mul_assoc, ← e4, one_mul]
          _ ≤ ENNReal.ofReal (4 * (l^2)⁻¹) * (8 * ENNReal.ofReal (2 * Real.pi) ^ 2 * m l) := by gcongr
          _ = _ := by
              rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by simp]; ring
      have hb : volume {θ ∈ Ioc 0 (2 * Real.pi) | l/2 ≤ ‖F2 θ‖} ≤ ENNReal.ofReal (8 * Real.pi) * (σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l) := by
        refine (Fs_weak (σ.restrict Gᶜ) t ht ρ h0 h1 (l/2) (by positivity)).trans (le_of_eq ?_)
        rw [← hGc]
        have : σ Gᶜ = ENNReal.ofReal ((σ.restrict Gᶜ).real univ) := by simp [Measure.real]
        rw [this, ← ENNReal.ofReal_div_of_pos hl0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
      calc _ ≤ volume ({θ : ℝ | l < ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖} ∩ Ioc 0 (2 * Real.pi)) := by
            rw [← Measure.restrict_apply' measurableSet_Ioc]
            exact Measure.restrict_mono hW le_rfl _
        _ ≤ _ := (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hg hb))
    have hmS : MeasurableSet {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1} :=
      measurableSet_le (hV.comp measurable_snd) (measurable_fst.ennreal_ofReal)
    have hmm : Measurable m := by
      have : m = fun l => ∫⁻ s, {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => V q.2) (l, s) ∂σ := by
        ext l
        simp only [hm]
        rw [← lintegral_indicator (hSm _)]
        rfl
      rw [this]
      exact ((hV.comp measurable_snd).indicator hmS).lintegral_prod_right'
    refine (setLIntegral_mono' measurableSet_Ioi key).trans ?_
    have hm1 : Measurable fun l : ℝ => 32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * (ENNReal.ofReal (l^2)⁻¹ * m l) := by fun_prop
    rw [lintegral_add_left hm1, lintegral_const_mul _ (by fun_prop)]
    have hanti : Measurable fun l : ℝ => σ {s | ENNReal.ofReal l < V s} := by
      apply Antitone.measurable
      intro x y hxy
      apply measure_mono
      intro s hs
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hs
    have hdv : Measurable fun l : ℝ => σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l := hanti.div (by fun_prop)
    rw [lintegral_const_mul _ hdv]
    gcongr
    have hmi : ∀ l : ℝ, Measurable fun s => {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => V q.2) (l, s) :=
      fun l => ((hV.comp measurable_snd).indicator hmS).comp (measurable_prodMk_left (x := l))
    have hmj : ∀ s : S, Measurable fun l : ℝ => {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => V q.2) (l, s) :=
      fun s => ((hV.comp measurable_snd).indicator hmS).comp (measurable_prodMk_right (y := s))
    calc ∫⁻ l in Ioi a, ENNReal.ofReal (l^2)⁻¹ * m l
        = ∫⁻ l in Ioi a, ∫⁻ s, ENNReal.ofReal (l^2)⁻¹ * {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => V q.2) (l, s) ∂σ := by
          refine lintegral_congr fun l => ?_
          rw [lintegral_const_mul _ (hmi l)]
          congr 1
          simp only [hm]
          rw [← lintegral_indicator (hSm _)]
          rfl
      _ = ∫⁻ s, (∫⁻ l in Ioi a, ENNReal.ofReal (l^2)⁻¹ * {q : ℝ × S | V q.2 ≤ ENNReal.ofReal q.1}.indicator (fun q => V q.2) (l, s)) ∂σ := by
          rw [lintegral_lintegral_swap]
          apply Measurable.aemeasurable
          exact (by fun_prop : Measurable fun q : ℝ × S => ENNReal.ofReal (q.1^2)⁻¹).mul ((hV.comp measurable_snd).indicator hmS)
      _ ≤ ∫⁻ s, 1 ∂σ := by
          refine lintegral_mono fun s => ?_
          rcases eq_or_ne (V s) ∞ with hinf | hinf
          · refine le_trans (le_of_eq ?_) zero_le_one
            rw [lintegral_eq_zero_iff']
            · refine Filter.Eventually.of_forall fun l => ?_
              simp [indicator, hinf]
            · apply Measurable.aemeasurable
              exact (by fun_prop : Measurable fun l : ℝ => ENNReal.ofReal (l^2)⁻¹).mul (hmj s)
          · set v := (V s).toReal with hv
            have hVv : V s = ENNReal.ofReal v := (ENNReal.ofReal_toReal hinf).symm
            rcases (ENNReal.toReal_nonneg (a := V s)).eq_or_lt with h | hvpos
            · have : V s = 0 := by rw [hVv, hv, ← h]; simp
              simp [indicator, this]
            · change 0 < v at hvpos
              calc _ ≤ ∫⁻ l in Ioi (0:ℝ), (Ici v).indicator (fun l => ENNReal.ofReal (v * (l^2)⁻¹)) l := by
                    refine (lintegral_mono_set (Ioi_subset_Ioi ha)).trans ?_
                    refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
                    have hl' : (0:ℝ) < l := hl
                    simp only [indicator, mem_ofPred_eq, hVv, mem_Ici]
                    simp only [ENNReal.ofReal_le_ofReal_iff hl'.le]
                    split_ifs with h
                    · rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
                    · simp
                _ ≤ ∫⁻ l in Ici v, ENNReal.ofReal (v * (l^2)⁻¹) := by
                    rw [← lintegral_indicator measurableSet_Ici]
                    exact lintegral_mono' Measure.restrict_le_self le_rfl
                _ = ENNReal.ofReal (∫ l in Ioi v, v * l ^ (-2:ℝ)) := by
                    rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ofReal_integral_eq_lintegral_ofReal]
                    · refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
                      have hl' : (0:ℝ) < l := hvpos.trans hl
                      rw [Real.rpow_neg hl'.le]; norm_num
                    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hvpos).const_mul v
                    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun l hl => ?_)
                      have hl' : (0:ℝ) < l := hvpos.trans hl
                      positivity
                _ ≤ 1 := by
                    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hvpos, ← ENNReal.ofReal_one]
                    apply ENNReal.ofReal_le_ofReal
                    have : (-2 + 1 : ℝ) = -1 := by norm_num
                    rw [this, Real.rpow_neg_one]
                    field_simp
                    norm_num
      _ = σ univ := by simp
end


private lemma tail_sum (x : ℝ≥0∞) (τ : ℕ → ℝ≥0∞) (hτ : ∀ i, τ i = τ 0 * 2⁻¹ ^ i) :
    ∑' i, (if τ i < x then τ i else 0) ≤ 2 * x := by
  classical
  by_cases h : ∃ i, τ i < x
  · set i0 := Nat.find h with hi0
    have h1 : τ i0 < x := Nat.find_spec h
    have h2 : ∀ i, (if τ i < x then τ i else 0) ≤ if i0 ≤ i then τ i else 0 := by
      intro i
      split_ifs with h3 h4 h4
      · exact le_rfl
      · exact absurd (Nat.find_min' h h3) h4
      · exact zero_le
      · exact le_rfl
    calc _ ≤ ∑' i, (if i0 ≤ i then τ i else 0) := ENNReal.tsum_le_tsum h2
      _ = ∑' j, τ (j + i0) := by
          rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := i0)]
          · rw [Finset.sum_eq_zero, zero_add]
            · simp
            · intro i hi
              rw [if_neg (by simpa using hi)]
      _ = ∑' j, τ i0 * 2⁻¹ ^ j := by
          congr 1; ext j; rw [hτ (j + i0), hτ i0, pow_add]; ring
      _ = τ i0 * 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          congr 1
          rw [ENNReal.one_sub_inv_two, inv_inv]
      _ ≤ _ := by rw [mul_comm]; gcongr
  · push Not at h
    have : ∀ i, (if τ i < x then τ i else 0) = 0 := fun i => if_neg (not_lt.2 (h i))
    simp [this]

private lemma lower_level (u : ℝ → ℝ) (hu : Continuous u) (O : Set ℝ) (hO : IsOpen O) (l : ℝ≥0) (hl : 0 < l)
    (hL : LipschitzOnWith (l/2) u (Oᶜ)) (E : Set ℝ) (hEm : MeasurableSet E)
    (hE : ∀ E' ⊆ E, MeasurableSet E' → l * volume (u ⁻¹' E' ∩ Icc 0 (2 * Real.pi)) ≤ volume E')
    (J : ℕ → Set ℝ) (hJm : ∀ i, MeasurableSet (J i)) (hJd : Pairwise (Function.onFun Disjoint J))
    (hJ : ∀ i, ∀ s ∈ J i, ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) < volume ({θ | s < u θ} ∩ Icc 0 (2 * Real.pi)) ∧
      volume ({θ | s < u θ} ∩ Icc 0 (2 * Real.pi)) ≤ ENNReal.ofReal Real.pi) :
    ∑' i, (if volume (J i) < l * ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) then volume (E ∩ J i) else 0) ≤
      3 * l * volume (O ∩ Icc 0 (2 * Real.pi)) := by
  have hpi := Real.pi_pos
  set I := Icc 0 (2 * Real.pi) with hI
  set τ : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) with hτ
  have hτ' : ∀ i, τ i = τ 0 * 2⁻¹ ^ i := by
    intro i
    simp only [hτ]
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rcases le_or_gt (ENNReal.ofReal Real.pi) (volume (O ∩ I)) with hbig | hsmall
  · calc _ ≤ ∑' i, l * τ i := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          split_ifs with h
          · exact (measure_mono inter_subset_right).trans h.le
          · exact zero_le
      _ = l * (τ 0 * 2) := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          rw [tsum_congr hτ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      _ = l * ENNReal.ofReal Real.pi := by
          congr 1
          simp only [hτ]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ l * volume (O ∩ I) := by gcongr
      _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left zero_le (by norm_num)
  · have hIv : volume I = ENNReal.ofReal (2 * Real.pi) := by simp [hI]
    have hcomp : IsCompact (I \ O) := isCompact_Icc.diff hO
    have hne : (I \ O).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hcon
      rw [inter_eq_self_of_subset_right hcon, hIv] at hsmall
      rw [ENNReal.ofReal_lt_ofReal_iff hpi] at hsmall
      linarith
    obtain ⟨y, hy, hymax⟩ := hcomp.exists_isMaxOn hne hu.continuousOn
    obtain ⟨x, hx, hxmin⟩ := hcomp.exists_isMinOn hne hu.continuousOn
    have hmid : volume (E ∩ Icc (u x) (u y)) ≤ l * volume (O ∩ I) := by
      apply level_lemma u 0 (2 * Real.pi) (by positivity) O _ l hl hL x y hx.1 hy.1 hx.2 hy.2 inter_subset_right
      exact hE _ inter_subset_left (hEm.inter measurableSet_Icc)
    have hsub : ∀ i, (if volume (J i) < l * τ i then volume (E ∩ J i) else 0) ≤
        volume (E ∩ Icc (u x) (u y) ∩ J i) + l * (if τ i < volume (O ∩ I) then τ i else 0) := by
      intro i
      split_ifs with h1 h2 h2
      · refine le_add_left ((measure_mono inter_subset_right).trans h1.le)
      · rw [mul_zero, add_zero]
        apply measure_mono
        rintro s ⟨hsE, hsJ⟩
        refine ⟨⟨hsE, ?_, ?_⟩, hsJ⟩
        · by_contra hcon
          push Not at hcon
          have h3 := (hJ i s hsJ).2
          have h4 : I ⊆ ({θ | s < u θ} ∩ I) ∪ (O ∩ I) := by
            intro θ hθ
            by_cases hθO : θ ∈ O
            · exact Or.inr ⟨hθO, hθ⟩
            · exact Or.inl ⟨lt_of_lt_of_le hcon (hxmin ⟨hθ, hθO⟩), hθ⟩
          have h5 := (measure_mono h4).trans (measure_union_le (μ := volume) _ _)
          rw [hIv] at h5
          have h6 : volume ({θ | s < u θ} ∩ I) + volume (O ∩ I) < ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) h3) h3 hsmall
          rw [← ENNReal.ofReal_add hpi.le hpi.le, ← two_mul] at h6
          exact absurd (h5.trans_lt h6) (lt_irrefl _)
        · by_contra hcon
          push Not at hcon
          apply h2
          refine lt_of_lt_of_le (hJ i s hsJ).1 (measure_mono ?_)
          rintro θ ⟨hθ, hθI⟩
          refine ⟨?_, hθI⟩
          by_contra hθO
          have h3 : u θ ≤ u y := hymax ⟨hθI, hθO⟩
          have h4 : s < u θ := hθ
          linarith
      · exact zero_le
      · exact zero_le
    calc _ ≤ ∑' i, (volume (E ∩ Icc (u x) (u y) ∩ J i) + l * (if τ i < volume (O ∩ I) then τ i else 0)) := ENNReal.tsum_le_tsum hsub
      _ = ∑' i, volume (E ∩ Icc (u x) (u y) ∩ J i) + l * ∑' i, (if τ i < volume (O ∩ I) then τ i else 0) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ l * volume (O ∩ I) + l * (2 * volume (O ∩ I)) := by
          gcongr
          · rw [← measure_iUnion (fun i j hij => (hJd hij).mono inter_subset_right inter_subset_right)
              (fun i => (hEm.inter measurableSet_Icc).inter (hJm i))]
            exact (measure_mono (iUnion_subset fun i => inter_subset_left)).trans hmid
          · exact tail_sum _ τ hτ'
      _ = _ := by ring


private lemma one_sub_lower (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (z : ℂ) (hz : ‖z‖ = 1) : ‖1 - z‖ / 2 ≤ ‖1 - ρ * z‖ := by
  have e1 : 1 - z = (1 - ρ * z) - ((1 - ρ : ℝ) : ℂ) * z := by push_cast; ring
  have e2 := norm_sub_le (1 - ρ * z) (((1 - ρ : ℝ) : ℂ) * z)
  rw [← e1, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at e2
  have e3 := norm_sub_norm_le (1:ℂ) (ρ * z)
  rw [norm_mul, hz, mul_one, norm_one, Complex.norm_real, Real.norm_of_nonneg h0] at e3
  linarith

private lemma far_kernel (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ x θ m : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ τ) (hτ : 0 < τ)
    (hm : 4 * τ ≤ m) (hθm : 2 / Real.pi * m ≤ ‖Complex.exp (θ * Complex.I) - 1‖) :
    ‖(1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-((-x : ℝ) : ℂ) * Complex.I))⁻¹ -
      (1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-(x : ℂ) * Complex.I))⁻¹‖ ≤ 72 * τ / m^2 := by
  have hpi := Real.pi_pos
  have hm0 : 0 < m := by linarith
  have hlow : ∀ y : ℝ, |y| ≤ τ → m / 6 ≤ ‖1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-(y : ℂ) * Complex.I)‖ := by
    intro y hy
    have h2 : ‖Complex.exp (θ * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_expm, one_mul]
    have h3 := one_sub_lower ρ h0 h1 _ h2
    rw [mul_assoc]
    refine le_trans ?_ h3
    have h4 : ‖1 - Complex.exp (θ * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I)‖ = ‖Complex.exp (y * Complex.I) - Complex.exp (θ * Complex.I)‖ := by
      have : Complex.exp (y * Complex.I) - Complex.exp (θ * Complex.I) = Complex.exp (y * Complex.I) * (1 - Complex.exp (θ * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I)) := by
        have h5 : Complex.exp (y * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        linear_combination (-Complex.exp (θ * Complex.I)) * (1 - h5)  - (- Complex.exp (θ * Complex.I)) * (1:ℂ) + (-Complex.exp (θ * Complex.I)) * (1:ℂ)
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h4]
    have h5 := expI_dist y 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at h5
    have h6 : ‖Complex.exp (θ * Complex.I) - 1‖ ≤ ‖Complex.exp (y * Complex.I) - Complex.exp (θ * Complex.I)‖ + ‖Complex.exp (y * Complex.I) - 1‖ := by
      have : Complex.exp (θ * Complex.I) - 1 = -(Complex.exp (y * Complex.I) - Complex.exp (θ * Complex.I)) + (Complex.exp (y * Complex.I) - 1) := by ring
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    have h7 : 2 / Real.pi * m ≥ 0.63 * m := by
      apply mul_le_mul_of_nonneg_right _ hm0.le
      rw [le_div_iff₀ hpi]; nlinarith [Real.pi_lt_d2]
    linarith
  have hx' : |x| ≤ τ := by rwa [abs_of_nonneg hx0]
  have a1 := hlow x hx'
  have a2 := hlow (-x) (by rwa [abs_neg])
  set A := 1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-(x : ℂ) * Complex.I) with hA
  set B := 1 - (ρ * Complex.exp (θ * Complex.I)) * Complex.exp (-((-x : ℝ) : ℂ) * Complex.I) with hB
  have hA0 : 0 < ‖A‖ := by linarith
  have hB0 : 0 < ‖B‖ := by linarith
  have e : B⁻¹ - A⁻¹ = (A - B) / (B * A) := by
    have := norm_pos_iff.1 hA0
    have := norm_pos_iff.1 hB0
    field_simp
  have e2 : ‖A - B‖ ≤ 2 * τ := by
    have : A - B = (ρ * Complex.exp (θ * Complex.I)) * (Complex.exp (((x:ℝ):ℂ) * Complex.I) - Complex.exp (((-x : ℝ):ℂ) * Complex.I)) := by
      rw [hA, hB]; push_cast; ring_nf
    rw [this, norm_mul, norm_z ρ θ h0]
    have h8 := expI_dist x (-x)
    have h9 : |x - -x| = 2 * x := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    rw [h9] at h8
    nlinarith [norm_nonneg (Complex.exp (((x:ℝ):ℂ) * Complex.I) - Complex.exp (((-x : ℝ):ℂ) * Complex.I))]
  rw [e, norm_div, norm_mul]
  calc _ ≤ 2 * τ / (m/6 * (m/6)) := by gcongr
    _ = _ := by field_simp; ring

private lemma far_int (c : ℝ) (hc : 0 < c) :
    ∫⁻ θ in Ioi c, ENNReal.ofReal (1 / θ^2) ≤ ENNReal.ofReal (1 / c) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hc
  have h2 := integral_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) hc
  have e : ∫⁻ θ in Ioi c, ENNReal.ofReal (1 / θ^2) = ∫⁻ θ in Ioi c, ENNReal.ofReal (θ ^ (-2:ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun θ hθ => ?_
    have : (0:ℝ) < θ := hc.trans hθ
    rw [Real.rpow_neg this.le]; norm_num
  rw [e, ← ofReal_integral_eq_lintegral_ofReal h, h2]
  · apply le_of_eq; congr 1
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun l hl => ?_)
    have hl' : (0:ℝ) < l := hc.trans hl
    positivity

private lemma chunk_lemma {S : Type*} [MeasurableSpace S] (σ : Measure S) [IsFiniteMeasure σ] (t : S → ℝ) (ht : Measurable t)
    (V : S → ℝ≥0∞) (hV : Measurable V)
    (H : ∀ v : ℝ≥0∞, v ≠ ∞ → ∀ h : ℝ → ℝ≥0∞, Measurable h → ∫⁻ s in {s | V s ≤ v}, h (t s) ∂σ ≤ 2 * v * ∫⁻ x in Ioc (-Real.pi) Real.pi, h x)
    (H' : ∀ v : ℝ≥0∞, v ≠ ∞ → ∀ h : ℝ → ℝ≥0∞, Measurable h → ∫⁻ s in {s | V s ≤ v}, h (-t s) ∂σ ≤ 2 * v * ∫⁻ x in Ioc (-Real.pi) Real.pi, h x)
    (τ : ℝ) (hτ : 0 < τ) (htτ : ∀ᵐ s ∂σ, 0 ≤ t s ∧ t s ≤ τ) (a : ℝ) (ha : 0 ≤ a) (haσ : ENNReal.ofReal a * ENNReal.ofReal τ = σ univ)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I)) - Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤
      (52 + 64 * ENNReal.ofReal (2 * Real.pi) ^ 2) * σ univ +
        2 * ENNReal.ofReal (8 * Real.pi) * ∫⁻ l in Ioi a, σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l := by
  have hpi := Real.pi_pos
  set W : Set ℝ := Ioc 0 (2 * Real.pi) ∩ (Icc 0 (4 * τ) ∪ Icc (2 * Real.pi - 4 * τ) (2 * Real.pi)) with hW
  set W' : Set ℝ := Ioc 0 (2 * Real.pi) \ W with hW'
  have hWm : MeasurableSet W := by measurability
  set Q := ∫⁻ l in Ioi a, σ {s | ENNReal.ofReal l < V s} / ENNReal.ofReal l with hQ
  have hWv : volume W ≤ ENNReal.ofReal (8 * τ) := by
    refine (measure_mono inter_subset_right).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal; linarith
  have hWa : volume W * ENNReal.ofReal a ≤ 8 * σ univ := by
    refine (mul_le_mul_left hWv _).trans (le_of_eq ?_)
    rw [← haσ, ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 8 = 8 by simp]; ring
  have n1 := F_lemma σ t ht V hV H ρ h0 h1 a ha W inter_subset_left
  have n2 := F_lemma σ (fun s => -t s) ht.neg V hV H' ρ h0 h1 a ha W inter_subset_left
  have near : ∫⁻ θ in W, ENNReal.ofReal ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I)) - Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤
      (16 + 64 * ENNReal.ofReal (2 * Real.pi) ^ 2) * σ univ + 2 * ENNReal.ofReal (8 * Real.pi) * Q := by
    calc _ ≤ ∫⁻ θ in W, (ENNReal.ofReal ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I))‖ + ENNReal.ofReal ‖Fs σ t (ρ * Complex.exp (θ * Complex.I))‖) := by
          refine lintegral_mono fun θ => ?_
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ = _ := lintegral_add_left ((Fs_cont σ (fun s => -t s) ht.neg ρ h0 h1).norm.measurable.ennreal_ofReal) _
      _ ≤ _ := add_le_add n2 n1
      _ ≤ (8 * σ univ + 32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * σ univ + ENNReal.ofReal (8 * Real.pi) * Q) + (8 * σ univ + 32 * ENNReal.ofReal (2 * Real.pi) ^ 2 * σ univ + ENNReal.ofReal (8 * Real.pi) * Q) := by gcongr
      _ = _ := by ring
  have far : ∫⁻ θ in W', ENNReal.ofReal ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I)) - Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤ 36 * σ univ := by
    have hpt : ∀ θ ∈ W', ENNReal.ofReal ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I)) - Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤
        ENNReal.ofReal (72 * τ) * σ univ * ((Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) θ + (Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) (2 * Real.pi - θ)) := by
      intro θ hθ
      have hθ1 := hθ.1
      have hθ2 : 4 * τ < θ ∧ 4 * τ < 2 * Real.pi - θ := by
        have h3 := hθ.2
        simp only [hW, mem_inter_iff, not_and, mem_union, mem_Icc, not_or, not_le] at h3
        have h4 := h3 hθ1
        exact ⟨h4.1 hθ1.1.le, by by_contra hcon; have := h4.2 (by linarith); linarith [hθ1.2]⟩
      have hz : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := by rw [norm_z ρ θ h0]; exact h1
      rw [indicator_of_mem (show θ ∈ Ioi (4*τ) from hθ2.1), indicator_of_mem (show 2 * Real.pi - θ ∈ Ioi (4*τ) from hθ2.2)]
      obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℝ, 4 * τ ≤ m ∧ 2 / Real.pi * m ≤ ‖Complex.exp (θ * Complex.I) - 1‖ ∧ 1 / m^2 ≤ 1 / θ^2 + 1 / (2 * Real.pi - θ)^2 := by
        rcases le_total θ Real.pi with h | h
        · refine ⟨θ, hθ2.1.le, ?_, le_add_of_nonneg_right (by positivity)⟩
          have := expI_lower θ 0 (by rw [sub_zero, abs_of_nonneg hθ1.1.le]; exact h)
          simpa [abs_of_nonneg hθ1.1.le] using this
        · refine ⟨2 * Real.pi - θ, hθ2.2.le, ?_, le_add_of_nonneg_left (by positivity)⟩
          have := expI_lower θ (2 * Real.pi) (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ1.2])]; linarith)
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ1.2])] at this
          have h5 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by push_cast; exact Complex.exp_two_pi_mul_I
          rwa [h5] at this
      have hint : ‖Fs σ (fun s => -t s) (ρ * Complex.exp (θ * Complex.I)) - Fs σ t (ρ * Complex.exp (θ * Complex.I))‖ ≤ 72 * τ / m^2 * σ.real univ := by
        unfold Fs
        rw [← integral_sub (ker_int σ (fun s => -t s) ht.neg _ hz) (ker_int σ t ht _ hz)]
        apply norm_integral_le_of_norm_le_const
        filter_upwards [htτ] with s hs
        exact far_kernel ρ h0 h1 τ (t s) θ m hs.1 hs.2 hτ hm1 hm2
      have hσ : σ univ = ENNReal.ofReal (σ.real univ) := by simp [Measure.real]
      rw [hσ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine hint.trans ?_
      have hr : 0 ≤ σ.real univ := measureReal_nonneg
      calc 72 * τ / m^2 * σ.real univ = 72 * τ * σ.real univ * (1 / m^2) := by ring
        _ ≤ _ := by gcongr
    have hindm : Measurable ((Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2))) :=
      (by fun_prop : Measurable fun θ : ℝ => ENNReal.ofReal (1 / θ^2)).indicator measurableSet_Ioi
    have i1 : ∫⁻ θ, (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) θ ≤ ENNReal.ofReal (1 / (4 * τ)) := by
      rw [lintegral_indicator measurableSet_Ioi]; exact far_int _ (by linarith)
    calc _ ≤ ∫⁻ θ in W', ENNReal.ofReal (72 * τ) * σ univ * ((Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) θ + (Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) (2 * Real.pi - θ)) :=
          setLIntegral_mono' (measurableSet_Ioc.diff hWm) hpt
      _ ≤ ∫⁻ θ, ENNReal.ofReal (72 * τ) * σ univ * ((Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) θ + (Ioi (4 * τ)).indicator (fun θ => ENNReal.ofReal (1 / θ^2)) (2 * Real.pi - θ)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (72 * τ) * σ univ * ((∫⁻ θ, (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) θ) + ∫⁻ θ, (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) θ) := by
          have hm2 : Measurable fun θ : ℝ => (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) (2 * Real.pi - θ) := hindm.comp (by fun_prop)
          have hm3 : Measurable fun θ : ℝ => (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) θ + (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) (2 * Real.pi - θ) := hindm.add hm2
          rw [lintegral_const_mul _ hm3, lintegral_add_left hindm,
            lintegral_sub_left_eq_self (fun θ => (Ioi (4 * τ)).indicator (fun θ : ℝ => ENNReal.ofReal (1 / θ^2)) θ) (2 * Real.pi)]
      _ ≤ ENNReal.ofReal (72 * τ) * σ univ * (ENNReal.ofReal (1 / (4 * τ)) + ENNReal.ofReal (1 / (4 * τ))) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (36:ℝ≥0∞) = ENNReal.ofReal 36 by simp]
          congr 1; field_simp; norm_num
  have hU : Ioc 0 (2 * Real.pi) = W ∪ W' := by rw [hW', union_diff_cancel inter_subset_left]
  rw [hU]
  refine (lintegral_union_le _ _ _).trans ((add_le_add near far).trans (le_of_eq ?_))
  ring


open ProbabilityTheory in
private noncomputable def tt (μ : Measure ℝ) (s : ℝ) : ℝ := Real.pi * (1 - cdf μ s)

private noncomputable def VV (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s)⁻¹

open ProbabilityTheory in
private lemma tt_anti (μ : Measure ℝ) : Antitone (tt μ) := by
  intro a b hab
  have := monotone_cdf μ hab
  unfold tt
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

private lemma tt_meas (μ : Measure ℝ) : Measurable (tt μ) := (tt_anti μ).measurable

open ProbabilityTheory in
private lemma tt_mem (μ : Measure ℝ) (s : ℝ) : tt μ s ∈ Icc 0 Real.pi := by
  have h1 := cdf_nonneg μ s
  have h2 := cdf_le_one μ s
  have := Real.pi_pos
  unfold tt
  constructor <;> nlinarith

private lemma VV_meas (μ : Measure ℝ) : Measurable (VV μ) := by
  unfold VV
  exact ((Measure.measurable_rnDeriv μ volume).const_mul _).inv

open ProbabilityTheory in
private lemma H_lemma (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : Set ℝ) :
    ∀ v : ℝ≥0∞, v ≠ ∞ → ∀ h : ℝ → ℝ≥0∞, Measurable h → ∫⁻ s in {s | VV μ s ≤ v}, h (tt μ s) ∂(volume.restrict J) ≤ 2 * v * ∫⁻ x in Ioc (-Real.pi) Real.pi, h x := by
  intro v hv h hh
  have hpi := Real.pi_pos
  have hder : ∀ᵐ s, HasDerivAt (cdf μ) (μ.rnDeriv volume s).toReal s := by
    have := (cdf μ).ae_hasDerivAt
    rwa [measure_cdf] at this
  have hfin : ∀ᵐ s, μ.rnDeriv volume s < ∞ := Measure.rnDeriv_lt_top μ volume
  have hall := hder.and hfin
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hN : ∀ s ∉ N, HasDerivAt (cdf μ) (μ.rnDeriv volume s).toReal s ∧ μ.rnDeriv volume s < ∞ := by
    intro s hs
    by_contra hcon
    exact hs (hN1 hcon)
  set G := {s | VV μ s ≤ v} ∩ Nᶜ with hG
  have hVm : MeasurableSet {s | VV μ s ≤ v} := measurableSet_le (VV_meas μ) measurable_const
  have hGm : MeasurableSet G := hVm.inter hN2.compl
  have hae : ({s | VV μ s ≤ v} : Set ℝ) =ᵐ[volume] G := by
    have : (Nᶜ : Set ℝ) =ᵐ[volume] univ := by
      rw [ae_eq_univ, compl_compl]; exact hN3
    simpa using (Filter.EventuallyEq.refl _ ({s | VV μ s ≤ v} : Set ℝ)).inter this.symm
  calc _ ≤ ∫⁻ s in {s | VV μ s ≤ v}, h (tt μ s) := by
        refine lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self) le_rfl
    _ = ∫⁻ s in G, h (tt μ s) := setLIntegral_congr hae
    _ ≤ ∫⁻ s in G, 2 * v * (ENNReal.ofReal (- -(Real.pi * (μ.rnDeriv volume s).toReal)) * h (tt μ s)) := by
        refine setLIntegral_mono' hGm fun s hs => ?_
        have hs1 : (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s)⁻¹ ≤ v := hs.1
        have hs2 := (hN s hs.2).2
        have h2 : ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs2.ne
        have h3 : ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s ≠ 0 := by
          intro h0
          rw [h0, ENNReal.inv_zero] at hs1
          exact hv (top_le_iff.1 hs1)
        have h4 : 1 ≤ v * (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s) := by
          rw [← ENNReal.inv_mul_cancel h3 h2]
          gcongr
        rw [neg_neg, ENNReal.ofReal_mul hpi.le, ENNReal.ofReal_toReal hs2.ne]
        calc h (tt μ s) = 1 * h (tt μ s) := (one_mul _).symm
          _ ≤ v * (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s) * h (tt μ s) := by gcongr
          _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp]; ring
    _ = 2 * v * ∫⁻ s in G, (ENNReal.ofReal (- -(Real.pi * (μ.rnDeriv volume s).toReal)) * h (tt μ s)) := by
        rw [lintegral_const_mul]
        have := Measure.measurable_rnDeriv μ volume
        have := tt_meas μ
        fun_prop
    _ = 2 * v * ∫⁻ x in tt μ '' G, h x := by
        rw [lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn hGm (f := tt μ) (f' := fun s => -(Real.pi * (μ.rnDeriv volume s).toReal)) _ ((tt_anti μ).antitoneOn _)]
        intro s hs
        have := ((hN s hs.2).1.const_sub 1).const_mul Real.pi
        refine HasDerivAt.hasDerivWithinAt ?_
        have e : -(Real.pi * (μ.rnDeriv volume s).toReal) = Real.pi * -(μ.rnDeriv volume s).toReal := by ring
        rw [e]
        exact this
    _ ≤ _ := by
        gcongr
        rintro _ ⟨s, -, rfl⟩
        have := tt_mem μ s
        exact ⟨by linarith [this.1], this.2⟩

private lemma H_lemma' (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : Set ℝ) :
    ∀ v : ℝ≥0∞, v ≠ ∞ → ∀ h : ℝ → ℝ≥0∞, Measurable h → ∫⁻ s in {s | VV μ s ≤ v}, h (-tt μ s) ∂(volume.restrict J) ≤ 2 * v * ∫⁻ x in Ioc (-Real.pi) Real.pi, h x := by
  intro v hv h hh
  refine (H_lemma μ J v hv (fun x => h (-x)) (by fun_prop)).trans (le_of_eq ?_)
  congr 1
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding h (Ico (-Real.pi) Real.pi)
  rw [setLIntegral_congr (Ico_ae_eq_Ioc (a := -Real.pi) (b := Real.pi))] at e
  rw [← e]
  congr 2
  ext x; simp only [mem_Ioc, mem_preimage, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma E_lemma (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ N : Set ℝ, MeasurableSet N ∧ volume Nᶜ = 0 ∧ ∀ l : ℝ≥0, ∀ E' ⊆ {s | (l : ℝ≥0∞) < VV μ s} ∩ N, MeasurableSet E' →
      l * (ENNReal.ofReal (2 * Real.pi) * μ E') ≤ volume E' := by
  obtain ⟨N, hN, h1, h2⟩ := Measure.mutuallySingular_singularPart μ volume
  refine ⟨N, hN, h2, fun l E' hE' hm => ?_⟩
  have e1 : μ E' = ∫⁻ s in E', μ.rnDeriv volume s := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add μ volume]
    rw [Measure.add_apply, withDensity_apply _ hm, measure_mono_null (hE'.trans inter_subset_right) h1, zero_add]
  rw [e1, ← lintegral_const_mul _ (Measure.measurable_rnDeriv μ volume), ← lintegral_const_mul _ ((Measure.measurable_rnDeriv μ volume).const_mul _)]
  calc _ ≤ ∫⁻ s in E', 1 := by
        refine setLIntegral_mono' hm fun s hs => ?_
        have h3 : (l : ℝ≥0∞) < (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s)⁻¹ := (hE' hs).1
        calc _ ≤ (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s)⁻¹ * (ENNReal.ofReal (2 * Real.pi) * μ.rnDeriv volume s) := by gcongr
          _ ≤ 1 := ENNReal.inv_mul_le_one _
    _ = _ := by simp

private lemma maxSet_open (w : ℝ → ℝ) (hw : Continuous w) (lam : ℝ) : IsOpen (maxSet w lam) := by
  have : maxSet w lam = ⋃ r ∈ Ioc 0 Real.pi, {x | 2 * r * lam < ∫ y in (x - r)..(x + r), w y} := by
    ext x; simp [maxSet]
  rw [this]
  refine isOpen_biUnion fun r _ => isOpen_lt continuous_const ?_
  have h : ∀ x, ∫ y in (x - r)..(x + r), w y = (∫ y in (0:ℝ)..(x + r), w y) - ∫ y in (0:ℝ)..(x - r), w y := fun x =>
    (intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)).symm
  simp_rw [h]
  have h2 : Continuous fun b => ∫ y in (0:ℝ)..b, w y := intervalIntegral.continuous_primitive (fun a b => hw.intervalIntegrable a b) 0
  exact (h2.comp (by fun_prop)).sub (h2.comp (by fun_prop))

/-- the exceptional sets attached to a smooth boundary curve -/
private lemma exc_sets (f : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hf0 : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0) :
    ∃ O : ℝ → Set ℝ, (∀ l, IsOpen (O l)) ∧
      (∀ l : ℝ≥0, 0 < l → LipschitzOnWith (l/2) (fun θ : ℝ => (f (Complex.exp (θ * Complex.I))).re) ((O l)ᶜ)) ∧
      ∫⁻ l in Ioi (0:ℝ), volume (O l ∩ Icc 0 (2 * Real.pi)) ≤ ENNReal.ofReal (120 * 4056) * ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖deriv f (Complex.exp (θ * Complex.I))‖ := by
  have hopen : IsOpen (ball (0:ℂ) R) := isOpen_ball
  obtain ⟨G, hG, hGf⟩ := exists_sqrt (deriv f) R (by linarith) (hf.deriv hopen) hf0
  have hmem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ ball (0:ℂ) R := fun θ => by
    rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
  set w : ℝ → ℝ := fun θ => ‖G (Complex.exp (θ * Complex.I))‖ with hw
  have hwc : Continuous w := (hG.continuousOn.comp_continuous (by fun_prop) hmem).norm
  have hper : Function.Periodic w (2 * Real.pi) := by
    intro ψ
    have : Complex.exp (((ψ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (ψ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hw, this]
  have hGd : DiffContOnCl ℂ G (ball 0 1) := by
    refine (hG.mono ?_).diffContOnCl
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball hR)
  refine ⟨fun l => maxSet w (√(4056⁻¹ * l)), fun l => maxSet_open w hwc _, ?_, ?_⟩
  · intro l hl
    apply LipschitzOnWith.of_dist_le_mul
    intro θ hθ θ' hθ'
    have hl' : (0:ℝ) < l := hl
    have key : ∀ θ ∈ (maxSet w (√(4056⁻¹ * (l:ℝ))))ᶜ, ∀ φ ρ : ℝ, 0 ≤ ρ → ρ < 1 → |φ - θ| ≤ 1 - ρ → ‖deriv f (ρ * Complex.exp (φ * Complex.I))‖ ≤ l / 6 := by
      intro θ hθ φ ρ h0 h1 h2
      have h3 := cone_bound G hGd hwc θ φ ρ (√(4056⁻¹ * l)) (Real.sqrt_nonneg _) h0 h1 h2 hθ
      rw [hGf _ (by rw [mem_ball_zero_iff, norm_z ρ φ h0]; linarith), norm_pow]
      calc _ ≤ (26 * √(4056⁻¹ * l))^2 := by gcongr
        _ = l / 6 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h4 := lip_of_cone f R hR hf (l/6) (by positivity) θ θ' (key θ hθ) (key θ' hθ')
    rw [Real.dist_eq, Real.dist_eq, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h4.trans (le_of_eq ?_))
    push_cast; ring
  · refine (maximal_L2 w hwc (fun x => norm_nonneg _) 4056⁻¹ (by norm_num) (fun lam hlam => weak_type w hwc hper lam hlam)).trans (le_of_eq ?_)
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun θ => ?_
      rw [hGf _ (hmem θ), ← ENNReal.ofReal_mul (by norm_num), norm_pow]
      congr 1; simp only [hw]; ring
    · have : Continuous fun θ : ℝ => ‖deriv f (Complex.exp (θ * Complex.I))‖ := ((hf.deriv hopen).continuousOn.comp_continuous (by fun_prop) hmem).norm
      exact this.measurable.ennreal_ofReal


private noncomputable def PP (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖deriv f (Complex.exp (θ * Complex.I))‖

private noncomputable def C1 : ℝ≥0∞ := 52 + 64 * ENNReal.ofReal (2 * Real.pi) ^ 2
private noncomputable def C2 : ℝ≥0∞ := 2 * ENNReal.ofReal (8 * Real.pi)
private noncomputable def CC : ℝ≥0∞ := C1 + C2 * (3 * ENNReal.ofReal (120 * 4056))

private lemma CC_lt : CC < ∞ := by
  unfold CC C1 C2
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)⟩

private lemma osc_bound (f : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (x y : ℝ)
    (hx : x ∈ Icc 0 (2 * Real.pi)) (hy : y ∈ Icc 0 (2 * Real.pi)) :
    ENNReal.ofReal ‖f (Complex.exp (x * Complex.I)) - f (Complex.exp (y * Complex.I))‖ ≤ PP f := by
  wlog hxy : y ≤ x generalizing x y
  · rw [norm_sub_rev]; exact this y x hy hx (le_of_not_ge hxy)
  have hopen : IsOpen (ball (0:ℂ) R) := isOpen_ball
  have hmem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ ball (0:ℂ) R := fun θ => by
    rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
  have hdc : Continuous fun θ : ℝ => deriv f (Complex.exp (θ * Complex.I)) := (hf.deriv hopen).continuousOn.comp_continuous (by fun_prop) hmem
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => f (Complex.exp (θ * Complex.I))) (deriv f (Complex.exp (θ * Complex.I)) * (Complex.exp (θ * Complex.I) * Complex.I)) θ := by
    intro θ
    have e1 : HasDerivAt (fun φ : ℝ => (Complex.exp (φ * Complex.I) : ℂ)) (Complex.exp (θ * Complex.I) * Complex.I) θ := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
      simpa using this
    exact (((hf _ (hmem θ)).differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt).comp θ e1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x) (fun θ _ => hd θ)
    ((hdc.mul (by fun_prop)).intervalIntegrable _ _)
  rw [← h1]
  have h2 := intervalIntegral.norm_integral_le_integral_norm (f := fun θ : ℝ => deriv f (Complex.exp (θ * Complex.I)) * (Complex.exp (θ * Complex.I) * Complex.I)) (μ := volume) hxy
  have h3 : ∀ θ : ℝ, ‖deriv f (Complex.exp (θ * Complex.I)) * (Complex.exp (θ * Complex.I) * Complex.I)‖ = ‖deriv f (Complex.exp (θ * Complex.I))‖ := by
    intro θ; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I]; ring
  simp_rw [h3] at h2
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [intervalIntegral.integral_of_le hxy, ofReal_integral_eq_lintegral_ofReal (hdc.norm.intervalIntegrable _ _).1 (Filter.Eventually.of_forall fun θ => norm_nonneg _)]
  exact lintegral_mono_set (Ioc_subset_Ioc hy.1 hx.2)

open ProbabilityTheory in
private lemma tt_vol (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ → ℝ)
    (hμ : ∀ E, MeasurableSet E → ENNReal.ofReal (2 * Real.pi) * μ E = volume (u ⁻¹' E ∩ Icc 0 (2 * Real.pi))) (s : ℝ) :
    volume ({θ | s < u θ} ∩ Icc 0 (2 * Real.pi)) = ENNReal.ofReal (2 * tt μ s) := by
  have h1 := hμ (Ioi s) measurableSet_Ioi
  have h2 : μ (Ioi s) = ENNReal.ofReal (1 - cdf μ s) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, ENNReal.ofReal_sub _ (cdf_nonneg μ s), ENNReal.ofReal_one]
  rw [h2, ← ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)] at h1
  rw [show {θ | s < u θ} = u ⁻¹' (Ioi s) from rfl, ← h1]
  congr 1; unfold tt; ring

private lemma top_lemma (f : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hf0 : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ E, MeasurableSet E → ENNReal.ofReal (2 * Real.pi) * μ E = volume ((fun θ : ℝ => (f (Complex.exp (θ * Complex.I))).re) ⁻¹' E ∩ Icc 0 (2 * Real.pi)))
    (B : Set ℝ) (hBm : MeasurableSet B) (hB : ∀ s ∈ B, 0 < tt μ s ∧ tt μ s ≤ Real.pi / 2) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖Fs (volume.restrict B) (fun s => -tt μ s) (ρ * Complex.exp (θ * Complex.I)) -
      Fs (volume.restrict B) (tt μ) (ρ * Complex.exp (θ * Complex.I))‖ ≤ CC * PP f := by
  classical
  have hpi := Real.pi_pos
  set u : ℝ → ℝ := fun θ : ℝ => (f (Complex.exp (θ * Complex.I))).re with hu
  have hmem : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ ball (0:ℂ) R := fun θ => by
    rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
  have huc : Continuous u := Complex.continuous_re.comp (hf.continuousOn.comp_continuous (by fun_prop) hmem)
  have htm := tt_meas μ
  have hvol := tt_vol μ u hμ
  -- volume of B
  have hBvol : volume B ≤ PP f := by
    have hne : (Icc 0 (2 * Real.pi)).Nonempty := ⟨0, by constructor <;> linarith⟩
    obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn hne huc.continuousOn
    obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn hne huc.continuousOn
    have hsub : B ⊆ Icc (u x) (u y) := by
      intro s hs
      obtain ⟨h2, h3⟩ := hB s hs
      constructor
      · by_contra hcon
        push Not at hcon
        have : {θ | s < u θ} ∩ Icc 0 (2 * Real.pi) = Icc 0 (2 * Real.pi) :=
          inter_eq_right.2 fun θ hθ => lt_of_lt_of_le hcon (hxmin hθ)
        have h4 := hvol s
        rw [this, Real.volume_Icc, ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h4
        linarith
      · by_contra hcon
        push Not at hcon
        have : {θ | s < u θ} ∩ Icc 0 (2 * Real.pi) = ∅ := by
          ext θ
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h5 h6
          have : u θ ≤ u y := hymax h6
          linarith
        have h4 := hvol s
        rw [this, measure_empty] at h4
        have := ENNReal.ofReal_eq_zero.1 h4.symm
        linarith
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (osc_bound f R hR hf y x hy hx)
    simp only [hu, ← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rcases eq_or_ne (PP f) ∞ with hP | hP
  · have : CC * PP f = ∞ := by
      rw [hP]; apply ENNReal.mul_top
      unfold CC C1; simp
    rw [this]; exact le_top
  have hBfin : volume B ≠ ∞ := ne_top_of_le_ne_top hP hBvol
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin.lt_top⟩
  set τ : ℕ → ℝ := fun i => Real.pi * 2⁻¹ ^ (i+1) with hτ
  have hτ0 : ∀ i, 0 < τ i := fun i => by positivity
  set J : ℕ → Set ℝ := fun i => B ∩ {s | τ i / 2 < tt μ s ∧ tt μ s ≤ τ i} with hJ
  have hJm : ∀ i, MeasurableSet (J i) := fun i => hBm.inter ((measurableSet_lt measurable_const htm).inter (measurableSet_le htm measurable_const))
  have hJd : Pairwise (Function.onFun Disjoint J) := by
    have key : ∀ i j, i < j → Disjoint (J i) (J j) := by
      intro i j hij
      rw [disjoint_left]
      rintro s ⟨-, h2, h3⟩ ⟨-, h4, h5⟩
      have : τ j ≤ τ i / 2 := by
        simp only [hτ]
        have : (2⁻¹:ℝ)^(j+1) ≤ 2⁻¹^(i+1+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [pow_succ (2⁻¹:ℝ) (i+1)] at this
        nlinarith
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hJU : B = ⋃ i, J i := by
    ext s
    simp only [mem_iUnion]
    constructor
    · intro hs
      obtain ⟨h2, h3⟩ := hB s hs
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := tt μ s / (Real.pi/2)) (y := (2⁻¹:ℝ)) (by positivity)
        (by rw [div_le_one (by positivity)]; exact h3) (by norm_num) (by norm_num)
      refine ⟨n, hs, ?_, ?_⟩
      · rw [lt_div_iff₀ (by positivity)] at hn1
        simp only [hτ]; linarith
      · rw [div_le_iff₀ (by positivity)] at hn2
        simp only [hτ]; rw [pow_succ]; linarith
    · rintro ⟨i, hi⟩; exact hi.1
  have hJfin : ∀ i, volume (J i) ≠ ∞ := fun i => ne_top_of_le_ne_top hBfin (measure_mono inter_subset_left)
  haveI hfinJ : ∀ i, IsFiniteMeasure (volume.restrict (J i)) := fun i => ⟨by simpa using (hJfin i).lt_top⟩
  set D : ℕ → ℝ → ℂ := fun i θ => Fs (volume.restrict (J i)) (fun s => -tt μ s) (ρ * Complex.exp (θ * Complex.I)) -
      Fs (volume.restrict (J i)) (tt μ) (ρ * Complex.exp (θ * Complex.I)) with hD
  have hDc : ∀ i, Continuous (D i) := fun i => (Fs_cont _ _ htm.neg ρ h0 h1).sub (Fs_cont _ _ htm ρ h0 h1)
  have hsum : ∀ θ : ℝ, HasSum (fun i => D i θ) (Fs (volume.restrict B) (fun s => -tt μ s) (ρ * Complex.exp (θ * Complex.I)) -
      Fs (volume.restrict B) (tt μ) (ρ * Complex.exp (θ * Complex.I))) := by
    intro θ
    have hz : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := by rw [norm_z ρ θ h0]; exact h1
    have i1 := ker_int (volume.restrict B) (fun s => -tt μ s) htm.neg _ hz
    have i2 := ker_int (volume.restrict B) (tt μ) htm _ hz
    have g1 := hasSum_integral_iUnion (μ := volume) hJm hJd (by rw [← hJU]; exact i1)
    have g2 := hasSum_integral_iUnion (μ := volume) hJm hJd (by rw [← hJU]; exact i2)
    rw [← hJU] at g1 g2
    exact g1.sub g2
  set a : ℕ → ℝ := fun i => (volume (J i)).toReal / τ i with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => div_nonneg ENNReal.toReal_nonneg (hτ0 i).le
  have haτ : ∀ i, ENNReal.ofReal (a i) * ENNReal.ofReal (τ i) = volume (J i) := by
    intro i
    rw [← ENNReal.ofReal_mul (ha0 i)]
    simp only [ha]
    rw [div_mul_cancel₀ _ (hτ0 i).ne', ENNReal.ofReal_toReal (hJfin i)]
  set Q : ℕ → ℝ≥0∞ := fun i => ∫⁻ l in Ioi (a i), (volume.restrict (J i)) {s | ENNReal.ofReal l < VV μ s} / ENNReal.ofReal l with hQ
  have hchunk : ∀ i, ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖D i θ‖ ≤ C1 * volume (J i) + C2 * Q i := by
    intro i
    have := chunk_lemma (volume.restrict (J i)) (tt μ) htm (VV μ) (VV_meas μ) (H_lemma μ (J i)) (H_lemma' μ (J i)) (τ i) (hτ0 i)
      ((ae_restrict_iff' (hJm i)).2 (Filter.Eventually.of_forall fun s hs => ⟨(hB s hs.1).1.le, hs.2.2⟩)) (a i) (ha0 i)
      (by rw [haτ, Measure.restrict_apply_univ]) ρ h0 h1
    rw [Measure.restrict_apply_univ] at this
    exact this
  -- the sum of the Q's
  obtain ⟨O, hO1, hO2, hO3⟩ := exc_sets f R hR hf hf0
  obtain ⟨N, hN1, hN2, hN3⟩ := E_lemma μ
  have hQsum : ∑' i, Q i ≤ 3 * (ENNReal.ofReal (120 * 4056) * PP f) := by
    have hanti : ∀ i, Measurable fun l : ℝ => (volume.restrict (J i)) {s | ENNReal.ofReal l < VV μ s} := by
      intro i
      apply Antitone.measurable
      intro x y hxy
      apply measure_mono
      intro s hs
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hs
    have hq1 : ∀ i, Q i = ∫⁻ l in Ioi (0:ℝ), (Ioi (a i)).indicator (fun l => (volume.restrict (J i)) {s | ENNReal.ofReal l < VV μ s} / ENNReal.ofReal l) l := by
      intro i
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi (ha0 i))]
    have hmi : ∀ i, Measurable ((Ioi (a i)).indicator (fun l : ℝ => (volume.restrict (J i)) {s | ENNReal.ofReal l < VV μ s} / ENNReal.ofReal l)) :=
      fun i => ((hanti i).div (by fun_prop)).indicator measurableSet_Ioi
    rw [tsum_congr hq1, ← lintegral_tsum fun i => (hmi i).aemeasurable]
    calc _ ≤ ∫⁻ l in Ioi (0:ℝ), 3 * volume (O l ∩ Icc 0 (2 * Real.pi)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun l hl => ?_
          have hl0 : (0:ℝ) < l := hl
          set L : ℝ≥0 := ⟨l, hl0.le⟩ with hL
          have hLl : ENNReal.ofReal l = (L : ℝ≥0∞) := by rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hl0.le]; rfl
          have hEm : MeasurableSet ({s | (L : ℝ≥0∞) < VV μ s} ∩ N) := (measurableSet_lt measurable_const (VV_meas μ)).inter hN1
          have key := lower_level u huc (O l) (hO1 l) L hl0 (hO2 L hl0) ({s | (L : ℝ≥0∞) < VV μ s} ∩ N) hEm
            (fun E' hE' hm => by rw [← hμ E' hm]; exact hN3 L E' hE' hm) J hJm hJd (fun i s hs => by
              rw [hvol s]
              refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith [(hB s hs.1).2])⟩
              have : Real.pi * 2⁻¹ ^ (i+1) / 2 < tt μ s := hs.2.1
              rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [(hB s hs.1).1])]
              linarith)
          have hLne : (L : ℝ≥0∞) ≠ 0 := by rw [← hLl]; simpa using hl0
          calc _ = ∑' i, (if volume (J i) < L * ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) then volume ({s | (L : ℝ≥0∞) < VV μ s} ∩ N ∩ J i) else 0) * (L : ℝ≥0∞)⁻¹ := by
                refine tsum_congr fun i => ?_
                have hiff : l ∈ Ioi (a i) ↔ volume (J i) < L * ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) := by
                  rw [← haτ i, ← hLl, mem_Ioi]
                  have h7 : ENNReal.ofReal (τ i) ≠ 0 := by simpa using hτ0 i
                  rw [show ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) = ENNReal.ofReal (τ i) from rfl, ENNReal.mul_lt_mul_iff_left h7 ENNReal.ofReal_ne_top, ENNReal.ofReal_lt_ofReal_iff hl0]
                by_cases h : l ∈ Ioi (a i)
                · rw [indicator_of_mem h, if_pos (hiff.1 h), hLl, div_eq_mul_inv]
                  congr 1
                  rw [Measure.restrict_apply (measurableSet_lt measurable_const (VV_meas μ))]
                  apply le_antisymm
                  · have : {s | (L : ℝ≥0∞) < VV μ s} ∩ J i ⊆ ({s | (L : ℝ≥0∞) < VV μ s} ∩ N ∩ J i) ∪ Nᶜ := by
                      rintro s ⟨h8, h9⟩
                      by_cases hsN : s ∈ N
                      · exact Or.inl ⟨⟨h8, hsN⟩, h9⟩
                      · exact Or.inr hsN
                    refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
                    rw [hN2, add_zero]
                  · exact measure_mono (inter_subset_inter_left _ inter_subset_left)
                · rw [indicator_of_notMem h, if_neg (fun h8 => h (hiff.2 h8)), zero_mul]
            _ = (∑' i, (if volume (J i) < L * ENNReal.ofReal (Real.pi * 2⁻¹ ^ (i+1)) then volume ({s | (L : ℝ≥0∞) < VV μ s} ∩ N ∩ J i) else 0)) * (L : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
            _ ≤ (3 * L * volume (O l ∩ Icc 0 (2 * Real.pi))) * (L : ℝ≥0∞)⁻¹ := by gcongr
            _ = 3 * volume (O l ∩ Icc 0 (2 * Real.pi)) * (L * (L : ℝ≥0∞)⁻¹) := by ring
            _ = _ := by rw [ENNReal.mul_inv_cancel hLne ENNReal.coe_ne_top, mul_one]
      _ = 3 * ∫⁻ l in Ioi (0:ℝ), volume (O l ∩ Icc 0 (2 * Real.pi)) := lintegral_const_mul' _ _ (by simp)
      _ ≤ _ := by gcongr; exact hO3
  calc _ ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi), ∑' i, ENNReal.ofReal ‖D i θ‖ := by
        refine lintegral_mono fun θ => ?_
        simp only
        rw [← (hsum θ).tsum_eq]
        simp only [ofReal_norm_eq_enorm]
        exact enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖D i θ‖ :=
        lintegral_tsum fun i => (hDc i).norm.measurable.ennreal_ofReal.aemeasurable
    _ ≤ ∑' i, (C1 * volume (J i) + C2 * Q i) := ENNReal.tsum_le_tsum hchunk
    _ = C1 * volume B + C2 * ∑' i, Q i := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← measure_iUnion hJd hJm, ← hJU]
    _ ≤ C1 * PP f + C2 * (3 * (ENNReal.ofReal (120 * 4056) * PP f)) := by gcongr
    _ = _ := by unfold CC; ring

/-- difference of the two Cauchy integrals -/
private noncomputable def HH (R : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  Fs (volume.restrict (Icc (-R) R)) (fun s => -tt μ s) z - Fs (volume.restrict (Icc (-R) R)) (tt μ) z

open ProbabilityTheory in
private lemma quantile_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 < R) (hμ : μ (Icc (-R) R)ᶜ = 0) (x : ℝ) (hx : x ∈ Ioo 0 Real.pi) :
    quantile μ (1 - x / Real.pi) = -R + (volume.restrict (Icc (-R) R)).real {s | x < tt μ s} := by
  have hpi := Real.pi_pos
  set y := 1 - x / Real.pi with hy
  have hy0 : 0 < y := by rw [hy, sub_pos, div_lt_one hpi]; exact hx.2
  have hy1 : y < 1 := by rw [hy]; linarith [div_pos hx.1 hpi]
  have hiff : ∀ s, x < tt μ s ↔ cdf μ s < y := by
    intro s
    unfold tt
    rw [hy]
    constructor
    · intro h
      have : x / Real.pi < 1 - cdf μ s := by rw [div_lt_iff₀ hpi]; linarith
      linarith
    · intro h
      have : x / Real.pi < 1 - cdf μ s := by linarith
      rw [div_lt_iff₀ hpi] at this; linarith
  set A := {s : ℝ | ENNReal.ofReal y ≤ μ (Iic s)} with hA
  have hA' : ∀ s, s ∈ A ↔ y ≤ cdf μ s := by
    intro s
    simp only [hA, mem_ofPred_eq]
    rw [← ofReal_cdf, ENNReal.ofReal_le_ofReal_iff (cdf_nonneg μ s)]
  have hRA : R ∈ A := by
    have : μ (Iic R) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Iic]
      refine measure_mono_null ?_ hμ
      intro s hs hs'
      exact hs hs'.2
    simp only [hA, mem_ofPred_eq, this]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy1.le
  have hlow : ∀ s ∈ A, -R ≤ s := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have : μ (Iic s) = 0 := by
      refine measure_mono_null ?_ hμ
      intro w hw hw'
      have h1 : w ≤ s := hw
      linarith [hw'.1]
    simp only [hA, mem_ofPred_eq, this, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hs
    linarith
  have hbdd : BddBelow A := ⟨-R, hlow⟩
  have hq : quantile μ y = sInf A := rfl
  rw [hq]
  set q := sInf A with hqd
  have hq1 : -R ≤ q := le_csInf ⟨R, hRA⟩ hlow
  have hq2 : q ≤ R := csInf_le hbdd hRA
  have hs1 : Ico (-R) q ⊆ {s | x < tt μ s} ∩ Icc (-R) R := by
    intro s hs
    refine ⟨?_, hs.1, by linarith [hs.2]⟩
    change x < tt μ s
    rw [hiff]
    by_contra hcon
    exact absurd (csInf_le hbdd ((hA' s).2 (not_lt.1 hcon))) (not_le.2 hs.2)
  have hs2 : {s | x < tt μ s} ∩ Icc (-R) R ⊆ Icc (-R) q := by
    rintro s ⟨h1, h2⟩
    refine ⟨h2.1, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, hws⟩ := exists_lt_of_csInf_lt ⟨R, hRA⟩ hcon
    have h3 := (hA' w).1 hw
    have h4 := monotone_cdf μ hws.le
    have h5 := (hiff s).1 h1
    linarith
  have hv : volume ({s | x < tt μ s} ∩ Icc (-R) R) = ENNReal.ofReal (q + R) := by
    apply le_antisymm
    · refine (measure_mono hs2).trans (le_of_eq ?_); rw [Real.volume_Icc]; congr 1; ring
    · refine le_trans (le_of_eq ?_) (measure_mono hs1); rw [Real.volume_Ico]; congr 1; ring
  rw [Measure.real, Measure.restrict_apply (measurableSet_lt measurable_const (tt_meas μ)), hv, ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma coeff_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 < R) (hμ : μ (Icc (-R) R)ᶜ = 0) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * grossCoeff μ (n+1) = 2 / Real.pi * ∫ s in Icc (-R) R, Real.sin ((n+1 : ℕ) * tt μ s) := by
  have hpi := Real.pi_pos
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsin : ∀ y : ℝ, ∫ x in (0:ℝ)..y, Real.cos ((n+1 : ℕ) * x) = Real.sin ((n+1 : ℕ) * y) / (n+1 : ℕ) := by
    intro y
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn]
    simp [div_eq_inv_mul]
  unfold grossCoeff
  have e1 : ∫ x in (0:ℝ)..Real.pi, quantile μ (1 - x / Real.pi) * Real.cos ((n+1 : ℕ) * x) =
      ∫ x in Ioo 0 Real.pi, (∫ s in Icc (-R) R, {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) (x, s)) + (-R) * Real.cos ((n+1 : ℕ) * x) := by
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [quantile_eq μ R hR hμ x hx]
    have : ∫ s in Icc (-R) R, {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) (x, s) = (volume.restrict (Icc (-R) R)).real {s | x < tt μ s} * Real.cos ((n+1 : ℕ) * x) := by
      have e : (fun s => {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) (x, s)) = {s | x < tt μ s}.indicator (fun _ => Real.cos ((n+1 : ℕ) * x)) := by
        ext s; simp [indicator]
      rw [e, integral_indicator (measurableSet_lt measurable_const (tt_meas μ)), setIntegral_const, smul_eq_mul]
    rw [this]; ring
  have hpm : MeasurableSet {p : ℝ × ℝ | p.1 < tt μ p.2} := measurableSet_lt measurable_fst ((tt_meas μ).comp measurable_snd)
  have hintp : Integrable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) p) ((volume.restrict (Ioo 0 Real.pi)).prod (volume.restrict (Icc (-R) R))) := by
    refine Integrable.of_bound ((by fun_prop : Measurable fun p : ℝ × ℝ => Real.cos ((n+1 : ℕ) * p.1)).indicator hpm).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    exact Real.abs_cos_le_one _
  rw [e1, integral_add hintp.integral_prod_left ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self),
    integral_integral_swap hintp, ← integral_Ioc_eq_integral_Ioo (f := fun x => (-R) * Real.cos ((n+1 : ℕ) * x)), ← intervalIntegral.integral_of_le hpi.le,
    intervalIntegral.integral_const_mul, hsin, Real.sin_nat_mul_pi, zero_div, mul_zero, add_zero]
  have e2 : ∀ s, ∫ x in Ioo 0 Real.pi, {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) (x, s) = Real.sin ((n+1 : ℕ) * tt μ s) / (n+1 : ℕ) := by
    intro s
    have ht := tt_mem μ s
    have e : (fun x => {p : ℝ × ℝ | p.1 < tt μ p.2}.indicator (fun p => Real.cos ((n+1 : ℕ) * p.1)) (x, s)) = (Iio (tt μ s)).indicator (fun x => Real.cos ((n+1 : ℕ) * x)) := by
      ext x; simp [indicator]
    rw [e, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, ← hsin, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    congr 2
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_le ht.2⟩
  simp_rw [e2]
  rw [integral_div]
  field_simp

private lemma gross_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 < R) (hμ : μ (Icc (-R) R)ᶜ = 0) (z : ℂ) (hz : ‖z‖ < 1) :
    z * deriv (grossMap μ) z = (1 / (Real.pi * Complex.I)) * HH R μ z ∧ ‖deriv (grossMap μ) z‖ ≤ 2 / Real.pi * (2 * R) * (1 - ‖z‖)⁻¹ := by
  have hpi := Real.pi_pos
  haveI : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
  have htm := tt_meas μ
  set b : ℕ → ℂ := fun n => ((((n+1 : ℕ) : ℝ) * grossCoeff μ (n+1) : ℝ) : ℂ) with hb
  have hbn : ∀ n, ‖b n‖ ≤ 2 / Real.pi * (2 * R) := by
    intro n
    simp only [hb]
    rw [Complex.norm_real, coeff_eq μ R hR hμ n, norm_mul, Real.norm_of_nonneg (by positivity)]
    gcongr
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-R) R) (f := fun s => Real.sin ((n+1 : ℕ) * tt μ s)) (C := 1) (by simp) (fun s _ => Real.abs_sin_le_one _)
    refine this.trans (le_of_eq ?_)
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- derivative of the power series
  obtain ⟨r, hr1, hr2⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hr1.le
  have hder : HasDerivAt (grossMap μ) (∑' n, b n * z ^ n) z := by
    refine hasDerivAt_tsum_of_isPreconnected (u := fun n => 2 / Real.pi * (2 * R) * r ^ n) (t := ball (0:ℂ) r) (g := fun n z => (grossCoeff μ (n + 1) : ℂ) * z ^ (n + 1)) (g' := fun n z => b n * z ^ n) (y₀ := 0)
      ((summable_geometric_of_lt_one hr0 hr2).mul_left _) isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ (mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hr1)) ?_ (by simpa using hr1)
    · intro n y _
      have := (hasDerivAt_pow (n+1) y).const_mul (grossCoeff μ (n + 1) : ℂ)
      have ee : b n * y ^ n = (grossCoeff μ (n + 1) : ℂ) * (((n+1 : ℕ) : ℂ) * y ^ (n + 1 - 1)) := by
        simp only [hb, Nat.add_sub_cancel]; push_cast; ring
      rw [ee]; exact this
    · intro n y hy
      have hy' : ‖y‖ ≤ r := by simpa using (le_of_lt (mem_ball_zero_iff.1 hy))
      rw [norm_mul, norm_pow]
      gcongr
      exact hbn n
    · simpa using summable_zero
  rw [hder.deriv]
  refine ⟨?_, tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 / Real.pi * (2 * R))) fun n => by
    rw [norm_mul, norm_pow]; gcongr; exact hbn n⟩
  -- exchange sum and integral
  have hkey : ∀ s, HasSum (fun n : ℕ => (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)) ((2 * Complex.I)⁻¹ * ((1 - z * Complex.exp (-((-tt μ s : ℝ) : ℂ) * Complex.I))⁻¹ - (1 - z * Complex.exp (-(tt μ s : ℂ) * Complex.I))⁻¹)) := by
    intro s
    have g : ∀ x : ℝ, HasSum (fun n : ℕ => (z * Complex.exp (-(x : ℂ) * Complex.I)) ^ (n+1)) ((1 - z * Complex.exp (-(x : ℂ) * Complex.I))⁻¹ - 1) := by
      intro x
      have h1 : ‖z * Complex.exp (-(x : ℂ) * Complex.I)‖ < 1 := by rw [norm_mul, norm_expm, mul_one]; exact hz
      have h2 := hasSum_geometric_of_norm_lt_one h1
      have h3 := (hasSum_nat_add_iff' 1).2 h2
      simpa using h3
    have h4 := ((g (-tt μ s)).sub (g (tt μ s))).mul_left (2 * Complex.I)⁻¹
    have ef : (fun n : ℕ => (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)) = fun n : ℕ => (2 * Complex.I)⁻¹ *
        ((z * Complex.exp (-((-tt μ s : ℝ) : ℂ) * Complex.I)) ^ (n + 1) - (z * Complex.exp (-(tt μ s : ℂ) * Complex.I)) ^ (n + 1)) := by
      ext n
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_sin, Complex.sin]
      have e1 : ((n+1 : ℕ) : ℂ) * (-((-tt μ s : ℝ) : ℂ) * Complex.I) = ((((n+1 : ℕ) : ℝ) * tt μ s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : ((n+1 : ℕ) : ℂ) * (-(tt μ s : ℂ) * Complex.I) = -((((n+1 : ℕ) : ℝ) * tt μ s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e1, e2]
      have hI : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by rw [mul_inv, Complex.inv_I]; ring
      rw [hI]; ring
    rw [ef]
    have ev : ∀ a b : ℂ, (2 * Complex.I)⁻¹ * (a - b) = (2 * Complex.I)⁻¹ * (a - 1 - (b - 1)) := fun a b => by ring
    rw [ev]
    exact h4
  have hs1 : HasSum (fun n : ℕ => ∫ s in Icc (-R) R, (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)) (∫ s in Icc (-R) R, ∑' n : ℕ, (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)) := by
    have hbd : ∀ n s, ‖(Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)‖ ≤ ‖z‖ ^ (n+1) := by
      intro n s
      rw [norm_mul, norm_pow, Complex.norm_real]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    have hme : ∀ n : ℕ, Measurable fun s => (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1) := fun n => by fun_prop
    refine hasSum_integral_of_summable_integral_norm (fun n => Integrable.of_bound (hme n).aestronglyMeasurable _ (Filter.Eventually.of_forall (hbd n))) ?_
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) (fun n => ?_) (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ * (2 * R))))
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-R) R) (f := fun s => ‖(Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1)‖) (C := ‖z‖^(n+1)) (by simp) (fun s _ => by rw [norm_norm]; exact hbd n s)
    refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have e1 : z * ∑' n, b n * z ^ n = (2 / Real.pi : ℝ) * ∑' n : ℕ, ∫ s in Icc (-R) R, (Real.sin ((n+1 : ℕ) * tt μ s) : ℂ) * z ^ (n+1) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hb]
    rw [coeff_eq μ R hR hμ n, integral_mul_const, integral_complex_ofReal]
    push_cast; ring
  rw [e1, hs1.tsum_eq]
  simp_rw [fun s => (hkey s).tsum_eq]
  rw [integral_const_mul, integral_sub (ker_int _ (fun s => -tt μ s) htm.neg _ hz) (ker_int _ (tt μ) htm _ hz)]
  unfold HH Fs
  push_cast
  field_simp

private lemma lint_shift_pi (g : ℝ → ℝ≥0∞) (hg : Function.Periodic g (2 * Real.pi)) :
    ∫⁻ y in Ioc 0 (2 * Real.pi), g (y + Real.pi) ≤ 3 * ∫⁻ y in Ioc 0 (2 * Real.pi), g y := by
  have hpi := Real.pi_pos
  have h := (measurePreserving_add_right (volume : Measure ℝ) Real.pi).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) g (Ioc Real.pi (3 * Real.pi))
  refine le_trans ?_ (lint_three g hg)
  calc _ = ∫⁻ y in Ioc Real.pi (3 * Real.pi), g y := by
        rw [← h]
        congr 2
        ext x; simp only [mem_Ioc, mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    _ ≤ _ := lintegral_mono_set (by
        intro x hx; simp only [mem_Ioc] at *; constructor <;> linarith [hx.1, hx.2])

open ProbabilityTheory in
/-- the main comparison for smooth boundary curves -/
private lemma full_lemma (f : ℂ → ℂ) (R : ℝ) (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R)) (hf0 : ∀ z ∈ ball (0:ℂ) R, deriv f z ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ E, MeasurableSet E → ENNReal.ofReal (2 * Real.pi) * μ E = volume ((fun θ : ℝ => (f (Complex.exp (θ * Complex.I))).re) ⁻¹' E ∩ Icc 0 (2 * Real.pi)))
    (K : ℝ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖HH K μ (ρ * Complex.exp (θ * Complex.I))‖ ≤ 4 * (CC * PP f) := by
  have hpi := Real.pi_pos
  have htm := tt_meas μ
  set I0 := Icc (-K) K with hI0
  haveI hI0f : IsFiniteMeasure (volume.restrict I0) := ⟨by simp [hI0]⟩
  -- the reflected measure
  set ν : Measure ℝ := μ.map (fun x => -x) with hν
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have htn := tt_meas ν
  have hrefl : ∀ s, μ {-s} = 0 → tt ν s = Real.pi - tt μ (-s) := by
    intro s hs
    unfold tt
    rw [cdf_eq_real, cdf_eq_real, hν, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have e1 : (fun x : ℝ => -x) ⁻¹' Iic s = Ici (-s) := by ext x; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    have e2 : μ.real (Ici (-s)) = μ.real (Ioi (-s)) := by
      have : Ici (-s) = {-s} ∪ Ioi (-s) := by ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [this, Measure.real, Measure.real]
      congr 1
      apply le_antisymm
      · refine (measure_union_le _ _).trans ?_; rw [hs, zero_add]
      · exact measure_mono subset_union_right
    have e3 : μ.real (Ioi (-s)) = 1 - μ.real (Iic (-s)) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [e1, e2, e3]; ring
  have hatoms : {s : ℝ | μ {s} ≠ 0}.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun s : ℝ => ({s} : Set ℝ)) (fun s => measurableSet_singleton s) (fun a b hab => by simpa [Function.onFun] using hab)
    refine this.mono fun s hs => ?_
    exact pos_iff_ne_zero.2 hs
  set At : Set ℝ := {s : ℝ | μ {-s} ≠ 0} with hAt
  have hAtc : At.Countable := by
    have : At = (fun s => -s) ⁻¹' {s : ℝ | μ {s} ≠ 0} := rfl
    rw [this]; exact hatoms.preimage neg_injective
  set A : Set ℝ := I0 ∩ {s | 0 < tt μ s ∧ tt μ s ≤ Real.pi / 2} with hA
  set B : Set ℝ := (I0 ∩ {s | 0 < tt ν s ∧ tt ν s < Real.pi / 2}) \ At with hB
  have hAm : MeasurableSet A := measurableSet_Icc.inter ((measurableSet_lt measurable_const htm).inter (measurableSet_le htm measurable_const))
  have hBm : MeasurableSet B := (measurableSet_Icc.inter ((measurableSet_lt measurable_const htn).inter (measurableSet_lt htn measurable_const))).diff hAtc.measurableSet
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt (by simp [hI0])⟩
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono (diff_subset.trans inter_subset_left)).trans_lt (by simp [hI0])⟩
  have n1 := top_lemma f R hR hf hf0 μ hμ A hAm (fun s hs => hs.2) ρ h0 h1
  have hderneg : ∀ z, deriv (fun z => -f z) z = -deriv f z := fun z => deriv.fun_neg
  have n2 := top_lemma (fun z => -f z) R hR hf.neg (fun z hz => by rw [hderneg]; exact neg_ne_zero.2 (hf0 z hz)) ν (fun E hE => by
    rw [hν, Measure.map_apply (by fun_prop) hE, hμ _ (hE.preimage (by fun_prop))]; rfl) B hBm (fun s hs => ⟨hs.1.2.1, hs.1.2.2.le⟩) ρ h0 h1
  have hPP : PP (fun z => -f z) = PP f := by
    unfold PP; simp_rw [hderneg, norm_neg]
  rw [hPP] at n2
  -- pointwise kernels
  set k : ℝ → ℂ → ℂ := fun x z => (1 - z * Complex.exp (-((-x : ℝ) : ℂ) * Complex.I))⁻¹ - (1 - z * Complex.exp (-(x : ℂ) * Complex.I))⁻¹ with hk
  have hFk : ∀ (S : Set ℝ) [IsFiniteMeasure (volume.restrict S)] (m : Measure ℝ) (z : ℂ), ‖z‖ < 1 →
      Fs (volume.restrict S) (fun s => -tt m s) z - Fs (volume.restrict S) (tt m) z = ∫ s in S, k (tt m s) z := by
    intro S _ m z hz
    unfold Fs
    rw [← integral_sub (ker_int _ (fun s => -tt m s) (tt_meas m).neg _ hz) (ker_int _ (tt m) (tt_meas m) _ hz)]
  have hkint : ∀ (S : Set ℝ) [IsFiniteMeasure (volume.restrict S)] (m : Measure ℝ) (z : ℂ), ‖z‖ < 1 → IntegrableOn (fun s => k (tt m s) z) S := by
    intro S _ m z hz
    exact (ker_int _ (fun s => -tt m s) (tt_meas m).neg _ hz).sub (ker_int _ (tt m) (tt_meas m) _ hz)
  have hkrefl : ∀ x z, k (Real.pi - x) z = - k x (-z) := by
    intro x z
    simp only [hk]
    have e1 : Complex.exp (-((-(Real.pi - x) : ℝ) : ℂ) * Complex.I) = - Complex.exp (-(x : ℂ) * Complex.I) := by
      have : (-((-(Real.pi - x) : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I + -(x : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have e2 : Complex.exp (-((Real.pi - x : ℝ) : ℂ) * Complex.I) = - Complex.exp (-((-x : ℝ) : ℂ) * Complex.I) := by
      have : (-((Real.pi - x : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) + -((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [e1, e2]
    simp only [mul_neg, neg_mul]; ring
  have hk0 : ∀ z, k 0 z = 0 := by intro z; simp [hk]
  have hkpi : ∀ z, k Real.pi z = 0 := by
    intro z
    have := hkrefl 0 z
    rw [sub_zero, hk0, neg_zero] at this; exact this
  have hsplit : ∀ z : ℂ, ‖z‖ < 1 → HH K μ z = (∫ s in A, k (tt μ s) z) - ∫ s in B, k (tt ν s) (-z) := by
    intro z hz
    have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
    unfold HH
    rw [hFk I0 μ z hz]
    have hdi := integral_inter_add_diff (μ := volume) (s := I0) (t := {s | 0 < tt μ s ∧ tt μ s ≤ Real.pi / 2}) ((measurableSet_lt measurable_const htm).inter (measurableSet_le htm measurable_const)) (hkint I0 μ z hz)
    rw [← hdi, sub_eq_add_neg]
    congr 1
    set D := I0 \ {s | 0 < tt μ s ∧ tt μ s ≤ Real.pi / 2} with hD
    have hDm : MeasurableSet D := measurableSet_Icc.diff ((measurableSet_lt measurable_const htm).inter (measurableSet_le htm measurable_const))
    rw [← integral_neg, ← integral_indicator hDm, ← integral_indicator hBm, ← integral_neg_eq_self (D.indicator _)]
    refine integral_congr_ae ?_
    have hAt0 : volume At = 0 := hAtc.measure_zero _
    filter_upwards [compl_mem_ae_iff.2 hAt0] with s hs
    have hs0 : μ {-s} = 0 := by by_contra hcon; exact hs hcon
    have hr := hrefl s hs0
    have hm := tt_mem μ (-s)
    have hI : -s ∈ I0 ↔ s ∈ I0 := by simp only [hI0, mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have hval : k (tt μ (-s)) z = - k (tt ν s) (-z) := by
      rw [← hkrefl]; congr 1; rw [hr]; ring
    by_cases hsI : s ∈ I0
    · by_cases hsB : s ∈ B
      · rw [indicator_of_mem hsB, indicator_of_mem]
        · exact hval
        · refine ⟨hI.2 hsI, fun h => ?_⟩
          have := hsB.1.2.2
          have h2 := h.2
          linarith
      · rw [indicator_of_notMem hsB]
        by_cases hsD : -s ∈ D
        · rw [indicator_of_mem hsD]
          have hn : ¬ (0 < tt ν s ∧ tt ν s < Real.pi / 2) := fun h => hsB ⟨⟨hsI, h⟩, hs⟩
          have hd := hsD.2
          simp only [mem_ofPred_eq, not_and, not_le] at hd
          rcases hm.1.eq_or_lt with h | h
          · rw [← h, hk0]
          · have h3 := hd h
            have h4 : tt μ (-s) = Real.pi := by
              by_contra hcon
              have h5 : tt μ (-s) < Real.pi := lt_of_le_of_ne hm.2 hcon
              exact hn ⟨by linarith, by linarith⟩
            rw [h4, hkpi]
        · rw [indicator_of_notMem hsD]
    · rw [indicator_of_notMem (fun h => hsI (hI.1 h.1)), indicator_of_notMem (fun h => hsI h.1.1)]
  set g2 : ℝ → ℝ≥0∞ := fun θ => ENNReal.ofReal ‖∫ s in B, k (tt ν s) (ρ * Complex.exp (θ * Complex.I))‖ with hg2
  have hz : ∀ θ : ℝ, ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := fun θ => by rw [norm_z ρ θ h0]; exact h1
  have hneg : ∀ θ : ℝ, -(ρ * Complex.exp (θ * Complex.I) : ℂ) = ρ * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) := by
    intro θ; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hg2p : Function.Periodic g2 (2 * Real.pi) := by
    intro ψ
    have : Complex.exp (((ψ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (ψ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hg2, this]
  have m1 : Measurable fun θ : ℝ => ENNReal.ofReal ‖∫ s in A, k (tt μ s) (ρ * Complex.exp (θ * Complex.I))‖ := by
    have : (fun θ : ℝ => ∫ s in A, k (tt μ s) (ρ * Complex.exp (θ * Complex.I))) = fun θ : ℝ => Fs (volume.restrict A) (fun s => -tt μ s) (ρ * Complex.exp (θ * Complex.I)) - Fs (volume.restrict A) (tt μ) (ρ * Complex.exp (θ * Complex.I)) := by
      ext θ; exact (hFk A μ _ (hz θ)).symm
    have hc : Continuous fun θ : ℝ => ∫ s in A, k (tt μ s) (ρ * Complex.exp (θ * Complex.I)) := by
      rw [this]; exact (Fs_cont _ _ htm.neg ρ h0 h1).sub (Fs_cont _ _ htm ρ h0 h1)
    exact hc.norm.measurable.ennreal_ofReal
  calc _ ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi), (ENNReal.ofReal ‖∫ s in A, k (tt μ s) (ρ * Complex.exp (θ * Complex.I))‖ + g2 (θ + Real.pi)) := by
        refine lintegral_mono fun θ => ?_
        simp only [hg2]
        rw [hsplit _ (hz θ), hneg, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ = _ := lintegral_add_left m1 _
    _ ≤ CC * PP f + 3 * (CC * PP f) := by
        gcongr
        · refine le_trans (le_of_eq ?_) n1
          refine lintegral_congr fun θ => ?_
          rw [hFk A μ _ (hz θ)]
        · refine (lint_shift_pi g2 hg2p).trans ?_
          gcongr
          refine le_trans (le_of_eq ?_) n2
          refine lintegral_congr fun θ => ?_
          simp only [hg2]
          rw [hFk B ν _ (hz θ)]
    _ = _ := by ring

open ProbabilityTheory Filter
open scoped Topology

private noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |2 * x - 1|)
private noncomputable def ramp (x : ℝ) : ℝ := min 1 (max 0 x)
private noncomputable def cc (n : ℕ) : ℝ := (√2)⁻¹ ^ n / 2

private abbrev Idx := ℕ ⊕ (ℕ × ℕ)
private abbrev Om := Idx → ℝ
private noncomputable def P0 : Measure Om := Measure.infinitePi fun _ : Idx => gaussianReal 0 1
private instance : IsProbabilityMeasure P0 := by unfold P0; infer_instance

private lemma tent_cont : Continuous tent := by unfold tent; fun_prop
private lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop
private lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _
private lemma tent_le (x : ℝ) : tent x ≤ 1 := by
  unfold tent; exact max_le zero_le_one (by linarith [abs_nonneg (2 * x - 1)])
private lemma tent_zero (x : ℝ) (h : x ≤ 0 ∨ 1 ≤ x) : tent x = 0 := by
  unfold tent; apply max_eq_left
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
private lemma ramp_zero (x : ℝ) (h : x ≤ 0) : ramp x = 0 := by unfold ramp; rw [max_eq_left h]; simp
private lemma ramp_one (x : ℝ) (h : 1 ≤ x) : ramp x = 1 := by
  unfold ramp; rw [max_eq_right (by linarith), min_eq_left h]
private lemma ramp_id (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1) : ramp x = x := by
  unfold ramp; rw [max_eq_right h, min_eq_right h1]

private lemma cc_pos (n : ℕ) : 0 < cc n := by unfold cc; positivity
private lemma cc_sq (n : ℕ) : cc n * cc n = 2⁻¹ ^ n / 4 := by
  unfold cc
  have : (√2)⁻¹ * (√2)⁻¹ = (2:ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  calc _ = ((√2)⁻¹ * (√2)⁻¹) ^ n / 4 := by rw [mul_pow]; ring
    _ = _ := by rw [this]

/-- basis functions -/
private noncomputable def phi : Idx → ℝ → ℝ
  | Sum.inl k, t => ramp (t - k)
  | Sum.inr (n, k), t => cc n * tent (2 ^ n * t - k)

private lemma phi_cont (j : Idx) : Continuous (phi j) := by
  rcases j with k | ⟨n, k⟩
  · exact ramp_cont.comp (by fun_prop)
  · exact continuous_const.mul (tent_cont.comp (by fun_prop))

/-- the bridge covariance -/
private noncomputable def bb (x y : ℝ) : ℝ := min x y - x * y

private lemma bb_split (x y : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1) :
    bb x y = tent x * tent y / 4 + (if (x < 1/2 ↔ y < 1/2) then 2⁻¹ * bb (if x < 1/2 then 2 * x else 2 * x - 1) (if y < 1/2 then 2 * y else 2 * y - 1) else 0) := by
  have t1 : ∀ x : ℝ, 0 ≤ x → x < 1/2 → tent x = 2 * x := by
    intro x h0 h1; unfold tent; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  have t2 : ∀ x : ℝ, 1/2 ≤ x → x < 1 → tent x = 2 - 2 * x := by
    intro x h0 h1; unfold tent; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  unfold bb
  by_cases h1 : x < 1/2 <;> by_cases h2 : y < 1/2
  · rw [t1 x hx h1, t1 y hy h2]; simp only [h1, h2, if_true]
    rw [← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]; ring
  · rw [t1 x hx h1, t2 y (by linarith) hy1]; simp only [h1, h2, true_iff, if_false]
    rw [min_eq_left (by linarith)]; ring
  · rw [t2 x (by linarith) hx1, t1 y hy h2]; simp only [h1, h2, iff_true, if_false]
    rw [min_eq_right (by linarith)]; ring
  · rw [t2 x (by linarith) hx1, t2 y (by linarith) hy1]; simp only [h1, h2, if_false, if_true]
    rw [min_sub_sub_right, ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]; ring

/-- the remainder after `n` levels -/
private noncomputable def rem (n : ℕ) (s t : ℝ) : ℝ :=
  if ⌊2 ^ n * s⌋₊ = ⌊2 ^ n * t⌋₊ then 2⁻¹ ^ n * bb (2 ^ n * s - ⌊2 ^ n * s⌋₊) (2 ^ n * t - ⌊2 ^ n * t⌋₊) else 0

private lemma floor_two (x : ℝ) (hx : 0 ≤ x) : ⌊2 * x⌋₊ = if x - ⌊x⌋₊ < 1/2 then 2 * ⌊x⌋₊ else 2 * ⌊x⌋₊ + 1 := by
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  split_ifs with h
  · rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  · rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith

private lemma level_sum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (K : ℕ) (hK : x < K) :
    ∑ k ∈ Finset.range K, tent (x - k) * tent (y - k) = if ⌊x⌋₊ = ⌊y⌋₊ then tent (x - ⌊x⌋₊) * tent (y - ⌊y⌋₊) else 0 := by
  have hz : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, k ≠ ⌊x⌋₊ → tent (x - k) = 0 := by
    intro x hx k hk
    apply tent_zero
    rcases lt_or_gt_of_ne hk with h | h
    · right
      have h1 := Nat.floor_le hx
      have : (k:ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast h
      linarith
    · left
      have h2 := Nat.lt_floor_add_one x
      have : (⌊x⌋₊:ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
  rw [Finset.sum_eq_single ⌊x⌋₊]
  · split_ifs with h
    · rw [h]
    · rw [hz y hy _ h, mul_zero]
  · intro k _ hk; rw [hz x hx k hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 ((Nat.floor_lt hx).2 hK)) h

private lemma rem_step (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (K : ℕ) (hK : 2 ^ n * s < K) :
    rem n s t = ∑ k ∈ Finset.range K, phi (Sum.inr (n, k)) s * phi (Sum.inr (n, k)) t + rem (n+1) s t := by
  set x := 2 ^ n * s with hx
  set y := 2 ^ n * t with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have e1 : ∑ k ∈ Finset.range K, phi (Sum.inr (n, k)) s * phi (Sum.inr (n, k)) t = 2⁻¹ ^ n / 4 * ∑ k ∈ Finset.range K, tent (x - k) * tent (y - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [phi]
    rw [← cc_sq, ← hx, ← hy]; ring
  have e2 : (2:ℝ) ^ (n+1) * s = 2 * x := by rw [hx, pow_succ]; ring
  have e3 : (2:ℝ) ^ (n+1) * t = 2 * y := by rw [hy, pow_succ]; ring
  rw [e1, level_sum x y hx0 hy0 K hK]
  unfold rem
  rw [e2, e3, ← hx, ← hy, floor_two x hx0, floor_two y hy0]
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy0
  have h4 := Nat.lt_floor_add_one y
  by_cases h : ⌊x⌋₊ = ⌊y⌋₊
  · rw [if_pos h, if_pos h, bb_split (x - ⌊x⌋₊) (y - ⌊y⌋₊) (by linarith) (by linarith) (by linarith) (by linarith)]
    rw [h] at h1 h2 ⊢
    by_cases c1 : x - ⌊y⌋₊ < 1/2 <;> by_cases c2 : y - ⌊y⌋₊ < 1/2
    · simp only [c1, c2, if_true, iff_self, eq_self]
      rw [pow_succ]; push_cast
      rw [show 2 * x - 2 * (⌊y⌋₊:ℝ) = 2 * (x - ⌊y⌋₊) by ring, show 2 * y - 2 * (⌊y⌋₊:ℝ) = 2 * (y - ⌊y⌋₊) by ring]; ring
    · simp only [c1, c2, if_true, if_false, true_iff]
      rw [if_neg (by omega)]; ring
    · simp only [c1, c2, if_true, if_false, iff_true]
      rw [if_neg (by omega)]; ring
    · simp only [c1, c2, if_false, if_true, iff_self, eq_self]
      rw [pow_succ]; push_cast
      rw [show 2 * x - (2 * (⌊y⌋₊:ℝ) + 1) = 2 * (x - ⌊y⌋₊) - 1 by ring, show 2 * y - (2 * (⌊y⌋₊:ℝ) + 1) = 2 * (y - ⌊y⌋₊) - 1 by ring]; ring
  · rw [if_neg h, if_neg h, if_neg (by split_ifs <;> omega)]; ring

private lemma ramp_sum (s : ℝ) (hs : 0 ≤ s) (g : ℕ → ℝ) (K : ℕ) (hK : s < K) :
    ∑ k ∈ Finset.range K, ramp (s - k) * g k = ∑ k ∈ Finset.range ⌊s⌋₊, g k + (s - ⌊s⌋₊) * g ⌊s⌋₊ := by
  have h1 := Nat.floor_le hs
  have h2 := Nat.lt_floor_add_one s
  have hlt : ⌊s⌋₊ + 1 ≤ K := (Nat.floor_lt hs).2 hK
  rw [← Finset.sum_subset (Finset.range_mono hlt) (fun k _ hk => by
    rw [Finset.mem_range, not_lt] at hk
    have : (⌊s⌋₊:ℝ) + 1 ≤ k := by exact_mod_cast hk
    rw [ramp_zero _ (by linarith), zero_mul]), Finset.sum_range_succ, ramp_id _ (by linarith) (by linarith)]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have : (k:ℝ) + 1 ≤ ⌊s⌋₊ := by exact_mod_cast Finset.mem_range.1 hk
  rw [ramp_one _ (by linarith), one_mul]

private lemma base_sum (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (K : ℕ) (hK : s < K) :
    min s t = ∑ k ∈ Finset.range K, phi (Sum.inl k) s * phi (Sum.inl k) t + rem 0 s t := by
  have ht : 0 ≤ t := hs.trans hst
  simp only [phi]
  rw [ramp_sum s hs (fun k => ramp (t - k)) K hK]
  have h1 := Nat.floor_le hs
  have h2 := Nat.lt_floor_add_one s
  have h3 := Nat.floor_le ht
  have h4 := Nat.lt_floor_add_one t
  have e : ∑ k ∈ Finset.range ⌊s⌋₊, ramp (t - k) = ⌊s⌋₊ := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro k hk
      have : (k:ℝ) + 1 ≤ ⌊s⌋₊ := by exact_mod_cast Finset.mem_range.1 hk
      exact ramp_one _ (by linarith)
  rw [e, min_eq_left hst]
  unfold rem bb
  simp only [pow_zero, one_mul]
  split_ifs with h
  · rw [h] at *
    rw [ramp_id _ (by linarith) (by linarith), min_eq_left (by linarith)]; ring
  · have h5 : ⌊s⌋₊ + 1 ≤ ⌊t⌋₊ := lt_of_le_of_ne (Nat.floor_mono hst) h
    have h6 : (⌊s⌋₊:ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast h5
    rw [ramp_one _ (by linarith)]; ring

/-- index sets of partial sums -/
private def FF (N : ℕ) : Finset Idx :=
  (Finset.range N).disjSum ((Finset.range N).sigma (fun n => Finset.range (2 ^ n * N)) |>.map ⟨fun p => (p.1, p.2), fun a b h => by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl⟩)

private lemma sum_FF (N : ℕ) (g : Idx → ℝ) : ∑ j ∈ FF N, g j =
    ∑ k ∈ Finset.range N, g (Sum.inl k) + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n * N), g (Sum.inr (n, k)) := by
  unfold FF
  rw [Finset.sum_disjSum, Finset.sum_map, Finset.sum_sigma]
  rfl

private lemma cov_sum (N : ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsN : s < N) (htN : t < N) :
    |min s t - ∑ j ∈ FF N, phi j s * phi j t| ≤ 2⁻¹ ^ N := by
  wlog hst : s ≤ t generalizing s t
  · have := this t s ht hs htN hsN (le_of_not_ge hst)
    rw [min_comm]; simp_rw [mul_comm (phi _ s)]; exact this
  have h1 : ∀ M ≤ N, min s t = ∑ k ∈ Finset.range N, phi (Sum.inl k) s * phi (Sum.inl k) t +
      ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (2 ^ n * N), phi (Sum.inr (n, k)) s * phi (Sum.inr (n, k)) t + rem M s t := by
    intro M
    induction M with
    | zero => intro _; rw [Finset.sum_range_zero, add_zero]; exact base_sum s t hs hst N hsN
    | succ M ih =>
      intro hM
      rw [ih (by omega), Finset.sum_range_succ, rem_step M s t hs ht (2 ^ M * N) (by push_cast; gcongr)]
      ring
  rw [sum_FF, h1 N le_rfl]
  rw [add_sub_cancel_left]
  unfold rem
  split_ifs with h
  · have a1 := Nat.floor_le (show 0 ≤ (2:ℝ)^N * s by positivity)
    have a2 := Nat.lt_floor_add_one ((2:ℝ)^N * s)
    have a3 := Nat.floor_le (show 0 ≤ (2:ℝ)^N * t by positivity)
    have a4 := Nat.lt_floor_add_one ((2:ℝ)^N * t)
    set x := (2:ℝ) ^ N * s - ⌊(2:ℝ) ^ N * s⌋₊
    set y := (2:ℝ) ^ N * t - ⌊(2:ℝ) ^ N * t⌋₊
    have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y ≤ 1 := by linarith
    have hb : |bb x y| ≤ 1 := by
      unfold bb
      rw [abs_le]
      rcases le_total x y with h | h
      · rw [min_eq_left h]; constructor <;> nlinarith
      · rw [min_eq_right h]; constructor <;> nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hb
  · rw [abs_zero]; positivity

private noncomputable def BN (N : ℕ) (ω : Om) (t : ℝ) : ℝ := ∑ j ∈ FF N, phi j t * ω j

private lemma BN_cont (N : ℕ) (ω : Om) : Continuous (BN N ω) := by
  unfold BN
  exact continuous_finset_sum _ fun j _ => (phi_cont j).mul continuous_const

private lemma BN_meas (N : ℕ) (t : ℝ) : Measurable fun ω => BN N ω t := by
  unfold BN; fun_prop

private noncomputable def rr : ℝ := (6/5) * (√2)⁻¹

private lemma rr_nonneg : 0 ≤ rr := by unfold rr; positivity
private lemma rr_lt : rr < 1 := by
  unfold rr
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma good_event : ∀ᵐ ω ∂P0, ∀ᶠ n : ℕ in atTop, ∀ k < 4 ^ n, |ω (Sum.inr (n, k))| ≤ (6/5 : ℝ) ^ n := by
  set M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|x| ^ 8) ∂(gaussianReal 0 1) with hM
  have hMfin : M ≠ ∞ := by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).integrable_norm_pow (by norm_num)
    have h2 := h1.lintegral_lt_top
    simpa [hM, Real.norm_eq_abs] using h2.ne
  have hone : ∀ n k, P0 {ω : Om | (6/5 : ℝ) ^ n < |ω (Sum.inr (n, k))|} ≤ M * ENNReal.ofReal (((6/5 : ℝ) ^ 8)⁻¹ ^ n) := by
    intro n k
    have hmp : MeasurePreserving (fun ω : Om => ω (Sum.inr (n, k))) P0 (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) (Sum.inr (n, k))
    have hset : MeasurableSet {x : ℝ | (6/5 : ℝ) ^ n < |x|} := measurableSet_lt measurable_const (by fun_prop)
    have e1 : P0 {ω : Om | (6/5 : ℝ) ^ n < |ω (Sum.inr (n, k))|} = gaussianReal 0 1 {x : ℝ | (6/5 : ℝ) ^ n < |x|} :=
      hmp.measure_preimage hset.nullMeasurableSet
    rw [e1]
    have e2 := mul_meas_ge_le_lintegral₀ (μ := gaussianReal 0 1) (f := fun x : ℝ => ENNReal.ofReal (|x| ^ 8)) (by fun_prop) (ENNReal.ofReal (((6/5 : ℝ) ^ n) ^ 8))
    have hpos : (0:ℝ) < ((6/5 : ℝ) ^ n) ^ 8 := by positivity
    have e3 : gaussianReal 0 1 {x : ℝ | (6/5 : ℝ) ^ n < |x|} ≤ gaussianReal 0 1 {x : ℝ | ENNReal.ofReal (((6/5 : ℝ) ^ n) ^ 8) ≤ ENNReal.ofReal (|x| ^ 8)} := by
      apply measure_mono
      intro x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (le_of_lt hx) 8)
    calc _ ≤ _ := e3
      _ = ENNReal.ofReal (((6/5 : ℝ) ^ 8)⁻¹ ^ n) * (ENNReal.ofReal (((6/5 : ℝ) ^ n) ^ 8) * gaussianReal 0 1 {x : ℝ | ENNReal.ofReal (((6/5 : ℝ) ^ n) ^ 8) ≤ ENNReal.ofReal (|x| ^ 8)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have : (((6/5 : ℝ) ^ 8)⁻¹ ^ n) * (((6/5 : ℝ) ^ n) ^ 8) = 1 := by
            rw [← pow_mul, mul_comm n 8, pow_mul, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
          rw [this]; simp
      _ ≤ ENNReal.ofReal (((6/5 : ℝ) ^ 8)⁻¹ ^ n) * M := by gcongr
      _ = _ := mul_comm _ _
  set A : ℕ → Set Om := fun n => ⋃ k ∈ Finset.range (4 ^ n), {ω : Om | (6/5 : ℝ) ^ n < |ω (Sum.inr (n, k))|} with hA
  have hAn : ∀ n, P0 (A n) ≤ M * ENNReal.ofReal ((4 * ((6/5 : ℝ) ^ 8)⁻¹) ^ n) := by
    intro n
    calc _ ≤ ∑ k ∈ Finset.range (4 ^ n), P0 {ω : Om | (6/5 : ℝ) ^ n < |ω (Sum.inr (n, k))|} := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (4 ^ n), M * ENNReal.ofReal (((6/5 : ℝ) ^ 8)⁻¹ ^ n) := Finset.sum_le_sum fun k _ => hone n k
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
        rw [show ENNReal.ofReal ((4:ℝ) ^ n) = ((4 ^ n : ℕ) : ℝ≥0∞) by rw [← ENNReal.ofReal_natCast]; push_cast; rfl]
        ring
  have hsum : ∑' n, P0 (A n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hAn)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hMfin ?_
    have hs : Summable fun n : ℕ => (4 * ((6/5 : ℝ) ^ 8)⁻¹) ^ n := summable_geometric_of_lt_one (by positivity) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn k hk
  by_contra hcon
  exact hn (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (not_le.1 hcon))

private lemma BN_step (ω : Om) (N : ℕ) (hN : ∀ k < 4 ^ N, |ω (Sum.inr (N, k))| ≤ (6/5 : ℝ) ^ N) (t : ℝ) (ht : 0 ≤ t) (htN : t < N) :
    dist (BN N ω t) (BN (N+1) ω t) ≤ 1 * rr ^ N := by
  have hext : ∀ n K K' : ℕ, 2 ^ n * t < K → K ≤ K' → ∑ k ∈ Finset.range K, phi (Sum.inr (n, k)) t * ω (Sum.inr (n, k)) = ∑ k ∈ Finset.range K', phi (Sum.inr (n, k)) t * ω (Sum.inr (n, k)) := by
    intro n K K' h1 h2
    refine Finset.sum_subset (Finset.range_mono h2) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    have : (K:ℝ) ≤ k := by exact_mod_cast hk
    simp only [phi]
    rw [tent_zero _ (Or.inl (by linarith))]; ring
  have e0 : ∑ k ∈ Finset.range (N+1), phi (Sum.inl k) t * ω (Sum.inl k) = ∑ k ∈ Finset.range N, phi (Sum.inl k) t * ω (Sum.inl k) := by
    rw [Finset.sum_range_succ]
    simp only [phi]
    rw [ramp_zero _ (by linarith)]; ring
  have e1 : BN (N+1) ω t = BN N ω t + ∑ k ∈ Finset.range (2 ^ N * (N+1)), phi (Sum.inr (N, k)) t * ω (Sum.inr (N, k)) := by
    unfold BN
    rw [sum_FF, sum_FF, e0, Finset.sum_range_succ, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (hext n (2^n*N) (2^n*(N+1)) (by push_cast; gcongr) (by gcongr; omega)).symm
  rw [e1, dist_self_add_right, one_mul]
  have hx : 0 ≤ (2:ℝ)^N * t := by positivity
  have hfl : (⌊(2:ℝ)^N * t⌋₊) < 4 ^ N := by
    rw [Nat.floor_lt hx]
    have h1 : (N:ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    push_cast
    calc (2:ℝ)^N * t < 2^N * 2^N := by gcongr; linarith
      _ = 4 ^ N := by rw [← mul_pow]; norm_num
  rw [Finset.sum_eq_single ⌊(2:ℝ)^N * t⌋₊]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hN _ hfl
    have h2 : |phi (Sum.inr (N, ⌊(2:ℝ)^N * t⌋₊)) t| ≤ (√2)⁻¹ ^ N := by
      simp only [phi]
      rw [abs_mul, abs_of_pos (cc_pos N), abs_of_nonneg (tent_nonneg _)]
      have h3 := tent_le (2 ^ N * t - ⌊(2:ℝ)^N * t⌋₊)
      have h4 := tent_nonneg (2 ^ N * t - ⌊(2:ℝ)^N * t⌋₊)
      have h5 : (0:ℝ) ≤ (√2)⁻¹ ^ N := by positivity
      unfold cc
      nlinarith
    calc _ ≤ (√2)⁻¹ ^ N * (6/5) ^ N := by gcongr
      _ = _ := by unfold rr; rw [mul_pow]; ring
  · intro k _ hk
    simp only [phi]
    rw [tent_zero]
    · ring
    · rcases lt_or_gt_of_ne hk with h | h
      · right
        have h1 := Nat.floor_le hx
        have : (k:ℝ) + 1 ≤ ⌊(2:ℝ)^N * t⌋₊ := by exact_mod_cast h
        linarith
      · left
        have h2 := Nat.lt_floor_add_one ((2:ℝ)^N * t)
        have : (⌊(2:ℝ)^N * t⌋₊:ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith
  · intro h
    exfalso; apply h
    rw [Finset.mem_range, Nat.floor_lt hx]
    push_cast
    gcongr; linarith

/-- the Brownian path -/
private noncomputable def BB (t : ℝ≥0) (ω : Om) : ℝ := limsup (fun N => BN N ω t) atTop

private lemma BB_meas (t : ℝ≥0) : Measurable (BB t) := by
  unfold BB
  exact Measurable.limsup fun N => BN_meas N t

private lemma BB_good : ∀ᵐ ω ∂P0, (∀ t : ℝ≥0, Tendsto (fun N => BN N ω t) atTop (𝓝 (BB t ω))) ∧ Continuous fun t => BB t ω := by
  filter_upwards [good_event] with ω hω
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hω
  have hstep : ∀ (T : ℕ) (t : ℝ≥0), (t:ℝ) ≤ T → ∀ n, dist (BN (n + (N0 + T + 1)) ω t) (BN (n + 1 + (N0 + T + 1)) ω t) ≤ rr ^ (N0 + T + 1) * rr ^ n := by
    intro T t ht n
    have := BN_step ω (n + (N0 + T + 1)) (hN0 _ (by omega)) t t.2 (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg N0 : (0:ℝ) ≤ N0)])
    rw [one_mul, pow_add, mul_comm] at this
    rw [show n + 1 + (N0 + T + 1) = n + (N0 + T + 1) + 1 by ring]
    exact this
  have hlim : ∀ t : ℝ≥0, Tendsto (fun N => BN N ω t) atTop (𝓝 (BB t ω)) := by
    intro t
    obtain ⟨T, hT⟩ := exists_nat_ge (t:ℝ)
    have hc := cauchySeq_of_le_geometric rr _ rr_lt (hstep T t hT)
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
    have hb' : Tendsto (fun N => BN N ω t) atTop (𝓝 b) := (tendsto_add_atTop_iff_nat (f := fun N => BN N ω t) (N0 + T + 1)).1 hb
    have : BB t ω = b := hb'.limsup_eq
    rw [this]; exact hb'
  refine ⟨hlim, ?_⟩
  rw [continuous_iff_continuousAt]
  intro t0
  obtain ⟨T, hT⟩ := exists_nat_ge ((t0:ℝ) + 1)
  have hunif : TendstoUniformlyOn (fun n (t : ℝ≥0) => BN (n + (N0 + T + 1)) ω t) (fun t => BB t ω) atTop {t : ℝ≥0 | (t:ℝ) < T} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => rr ^ (N0 + T + 1) * rr ^ n / (1 - rr)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one rr_nonneg rr_lt).const_mul (rr ^ (N0 + T + 1))).div_const (1 - rr)
      simpa using this
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn t ht
    have h2 := dist_le_of_le_geometric_of_tendsto rr _ rr_lt (hstep T t (le_of_lt ht)) ((tendsto_add_atTop_iff_nat (f := fun N => BN N ω t) (N0 + T + 1)).2 (hlim t)) n
    rw [dist_comm]
    exact h2.trans_lt hn
  have hco : ContinuousOn (fun t => BB t ω) {t : ℝ≥0 | (t:ℝ) < T} :=
    hunif.continuousOn (Frequently.of_forall fun n => ((BN_cont _ ω).comp NNReal.continuous_coe).continuousOn)
  exact hco.continuousAt ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds (by change (t0:ℝ) < T; linarith))

private lemma sum_law (F : Finset Idx) (d : Idx → ℝ) :
    P0.map (fun ω : Om => ∑ j ∈ F, d j * ω j) = gaussianReal 0 (∑ j ∈ F, (d j)^2).toNNReal := by
  classical
  have hind : iIndepFun (fun (j : Idx) (ω : Om) => d j * ω j) P0 :=
    iIndepFun_infinitePi (P := fun _ : Idx => gaussianReal 0 1) (X := fun j x => d j * x) (fun j => by fun_prop)
  have hone : ∀ j, P0.map (fun ω : Om => d j * ω j) = gaussianReal 0 ((d j)^2).toNNReal := by
    intro j
    have hmp : MeasurePreserving (fun ω : Om => ω j) P0 (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : Idx => gaussianReal 0 1) j
    have e : (fun ω : Om => d j * ω j) = (fun x => d j * x) ∘ (fun ω : Om => ω j) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hmp.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg (d j))]
  induction F using Finset.induction_on with
  | empty => simp [Measure.map_const]
  | insert a F ha ih =>
    have h1 : IndepFun (fun ω : Om => d a * ω a) (fun ω : Om => ∑ j ∈ F, d j * ω j) P0 := by
      have := (hind.indepFun_finset_sum_of_notMem (fun j => by fun_prop) ha).symm
      convert this using 1
      ext ω; simp
    have h2 := gaussianReal_add_gaussianReal_of_indepFun h1 (hone a) ih
    have e : (fun ω : Om => ∑ j ∈ insert a F, d j * ω j) = (fun ω : Om => d a * ω a) + (fun ω : Om => ∑ j ∈ F, d j * ω j) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [e, h2, Finset.sum_insert ha, Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp

private lemma combo_law {ι : Type*} [Fintype ι] (c : ι → ℝ) (t : ι → ℝ≥0) :
    P0.map (fun ω : Om => ∑ i, c i * BB (t i) ω) = gaussianReal 0 (∑ i, ∑ k, c i * c k * min (t i : ℝ) (t k)).toNNReal := by
  set v : ℝ := ∑ i, ∑ k, c i * c k * min (t i : ℝ) (t k) with hv
  set dd : ℕ → ℝ := fun N => ∑ j ∈ FF N, (∑ i, c i * phi j (t i))^2 with hdd
  have hYm : Measurable (fun ω : Om => ∑ i, c i * BB (t i) ω) := Finset.measurable_sum _ fun i _ => (BB_meas _).const_mul _
  have hYNm : ∀ N, Measurable (fun ω : Om => ∑ i, c i * BN N ω (t i)) := fun N => Finset.measurable_sum _ fun i _ => (BN_meas N _).const_mul _
  have hYN : ∀ N, P0.map (fun ω : Om => ∑ i, c i * BN N ω (t i)) = gaussianReal 0 (dd N).toNNReal := by
    intro N
    rw [hdd, ← sum_law (FF N) (fun j => ∑ i, c i * phi j (t i))]
    congr 1; ext ω
    simp only [BN, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hdlim : Tendsto dd atTop (𝓝 v) := by
    have e : ∀ N, dd N = ∑ i, ∑ k, c i * c k * ∑ j ∈ FF N, phi j (t i) * phi j (t k) := by
      intro N
      have e0 : ∀ j, (∑ i, c i * phi j (t i))^2 = ∑ i, ∑ k, (c i * phi j (t i)) * (c k * phi j (t k)) := fun j => by
        rw [pow_two, Finset.sum_mul_sum]
      simp only [hdd]
      rw [Finset.sum_congr rfl fun j _ => e0 j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [funext e]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun k _ => Tendsto.const_mul _ ?_
    rw [tendsto_iff_dist_tendsto_zero]
    obtain ⟨M, hM⟩ := exists_nat_gt (max (t i : ℝ) (t k))
    refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹:ℝ)) (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop M] with N hN
    have hN' : (M:ℝ) ≤ N := by exact_mod_cast hN
    rw [dist_comm, Real.dist_eq]
    exact cov_sum N (t i) (t k) (t i).2 (t k).2 (by linarith [le_max_left (t i : ℝ) (t k)]) (by linarith [le_max_right (t i : ℝ) (t k)])
  have hdnn : ∀ N, 0 ≤ dd N := fun N => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hvnn : 0 ≤ v := ge_of_tendsto' hdlim hdnn
  haveI : IsProbabilityMeasure (P0.map (fun ω : Om => ∑ i, c i * BB (t i) ω)) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  apply Measure.ext_of_charFun
  ext x
  have h1 : Tendsto (fun N => charFun (P0.map (fun ω : Om => ∑ i, c i * BN N ω (t i))) x) atTop (𝓝 (charFun (P0.map (fun ω : Om => ∑ i, c i * BB (t i) ω)) x)) := by
    simp_rw [charFun_apply_real]
    have e1 : ∀ Y : Om → ℝ, Measurable Y → ∫ y, Complex.exp (x * y * Complex.I) ∂(P0.map Y) = ∫ ω, Complex.exp (x * Y ω * Complex.I) ∂P0 := by
      intro Y hY
      rw [integral_map hY.aemeasurable (by fun_prop)]
    rw [e1 _ hYm]
    simp_rw [fun N => e1 _ (hYNm N)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_) (integrable_const _) (fun N => Eventually.of_forall fun ω => ?_) ?_
    · have := hYNm N
      apply Measurable.aestronglyMeasurable; fun_prop
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [BB_good] with ω hω
      have h2 : Tendsto (fun N => ∑ i, c i * BN N ω (t i)) atTop (𝓝 (∑ i, c i * BB (t i) ω)) :=
        tendsto_finset_sum _ fun i _ => (hω.1 (t i)).const_mul _
      have h3 : Continuous fun y : ℝ => Complex.exp (x * y * Complex.I) := by fun_prop
      exact (h3.tendsto _).comp h2
  refine tendsto_nhds_unique h1 ?_
  simp_rw [hYN, charFun_gaussianReal]
  have h4 : Continuous fun w : ℝ => Complex.exp (x * (0:ℝ) * Complex.I - (w:ℂ) * x^2 / 2) := by fun_prop
  have h5 := (h4.tendsto v).comp hdlim
  simp only [Real.coe_toNNReal _ hvnn]
  refine h5.congr fun N => ?_
  simp [Real.coe_toNNReal _ (hdnn N)]

private lemma BB_gauss : IsGaussianProcess BB P0 where
  hasGaussianLaw I := by
    refine ⟨⟨fun L => ?_⟩⟩
    have hm : Measurable (fun ω : Om => I.restrict (BB · ω)) := measurable_pi_lambda _ fun i => BB_meas _
    have hL : ∀ x : I → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 := by
        rw [← Pi.single_smul]; simp
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have e : (P0.map (fun ω : Om => I.restrict (BB · ω))).map L = gaussianReal 0 (∑ i : I, ∑ k : I, L (Pi.single i 1) * L (Pi.single k 1) * min ((i:ℝ≥0) : ℝ) (k:ℝ≥0)).toNNReal := by
      rw [Measure.map_map L.continuous.measurable hm, ← combo_law (fun i : I => L (Pi.single i 1)) (fun i : I => (i:ℝ≥0))]
      congr 1; ext ω
      simp only [Function.comp_apply]
      rw [hL]; rfl
    have hmean : ∫ x, L x ∂(P0.map (fun ω : Om => I.restrict (BB · ω))) = 0 := by
      have := integral_map (μ := P0.map (fun ω : Om => I.restrict (BB · ω))) L.continuous.measurable.aemeasurable (f := fun y : ℝ => y) (by fun_prop)
      rw [← this, e]; exact integral_id_gaussianReal
    have hvar : Var[L; P0.map (fun ω : Om => I.restrict (BB · ω))] = (∑ i : I, ∑ k : I, L (Pi.single i 1) * L (Pi.single k 1) * min ((i:ℝ≥0) : ℝ) (k:ℝ≥0)).toNNReal := by
      have := variance_id_map (μ := P0.map (fun ω : Om => I.restrict (BB · ω))) (X := L) L.continuous.measurable.aemeasurable
      rw [← this, e]; exact variance_id_gaussianReal
    rw [e, hmean, hvar, Real.toNNReal_coe]

private lemma BB_var (t : ℝ≥0) : P0[BB t] = 0 ∧ Var[BB t; P0] = t := by
  have h := combo_law (ι := Unit) (fun _ => 1) (fun _ => t)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, min_self, Real.toNNReal_coe] at h
  have hl : HasLaw (BB t) (gaussianReal 0 t) P0 := ⟨(BB_meas t).aemeasurable, h⟩
  exact ⟨by rw [hl.integral_eq, integral_id_gaussianReal], by rw [hl.variance_eq, variance_id_gaussianReal]⟩

private lemma BB_brownian : IsBrownianReal BB P0 where
  toIsPreBrownianReal := by
    refine BB_gauss.isPreBrownianReal_of_covariance (fun t => (BB_var t).1) fun s t hst => ?_
    have h := combo_law (ι := Bool) (fun _ => 1) (fun b => if b then s else t)
    simp only [Fintype.sum_bool, one_mul, if_true, Bool.false_eq_true, if_false, min_self] at h
    have hst' : (s:ℝ) ≤ t := hst
    rw [min_eq_left hst', min_eq_right hst'] at h
    have hl : HasLaw (BB s + BB t) (gaussianReal 0 (↑s + ↑s + (↑s + ↑t) : ℝ).toNNReal) P0 := ⟨((BB_meas s).add (BB_meas t)).aemeasurable, h⟩
    have h1 := hl.variance_eq
    rw [variance_id_gaussianReal, variance_add (BB_gauss.hasGaussianLaw_eval s).memLp_two (BB_gauss.hasGaussianLaw_eval t).memLp_two,
      (BB_var s).2, (BB_var t).2, Real.coe_toNNReal _ (by positivity)] at h1
    linarith
  cont := BB_good.mono fun ω h => h.2
/-- planar Gaussian of variance `e` in each coordinate -/
private noncomputable def gam (e : ℝ≥0) : Measure ℂ :=
  ((gaussianReal 0 e).prod (gaussianReal 0 e)).map (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I)

private lemma gam_meas : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) := by fun_prop

private instance (e : ℝ≥0) : IsProbabilityMeasure (gam e) := Measure.isProbabilityMeasure_map gam_meas.aemeasurable

/-- tail bound: fourth moments -/
private lemma gam_tail (e : ℝ≥0) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ≥0, (gam e).real {g | d ≤ ‖g‖} ≤ C * e ^ 2 := by
  set M : ℝ := ∫ x, x ^ 4 ∂(gaussianReal 0 1) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => by positivity
  refine ⟨2 * M / (d/2)^4, by positivity, fun e => ?_⟩
  have h1 : ∀ e : ℝ≥0, (gaussianReal 0 e).real {x | d/2 ≤ |x|} ≤ M / (d/2)^4 * e^2 := by
    intro e
    have e0 : gaussianReal 0 e = (gaussianReal 0 1).map (fun x => √(e:ℝ) * x) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt e.2]
    have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [id, Real.norm_eq_abs]
      exact Even.pow_abs (by decide) x
    have hset : MeasurableSet {x : ℝ | d/2 ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
    rw [e0, map_measureReal_apply (by fun_prop) hset]
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun x : ℝ => (√(e:ℝ) * x) ^ 4)
      (Eventually.of_forall fun x => by positivity) (by simpa [mul_pow] using hint.const_mul ((√(e:ℝ))^4)) ((d/2)^4)
    have h3 : ∫ x, (√(e:ℝ) * x) ^ 4 ∂(gaussianReal 0 1) = e^2 * M := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
      congr 1
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg e)]
    rw [h3] at h2
    have h4 : (gaussianReal 0 1).real ((fun x => √(e:ℝ) * x) ⁻¹' {x | d/2 ≤ |x|}) ≤ (gaussianReal 0 1).real {x | (d/2)^4 ≤ (√(e:ℝ) * x) ^ 4} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      have hx' : d/2 ≤ |√(e:ℝ) * x| := hx
      have := pow_le_pow_left₀ (by positivity) hx' 4
      rwa [Even.pow_abs (by decide)] at this
    have hd4 : 0 < (d/2)^4 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hd4]
    nlinarith
  have hset : MeasurableSet {g : ℂ | d ≤ ‖g‖} := measurableSet_le measurable_const measurable_norm
  unfold gam
  rw [map_measureReal_apply gam_meas hset]
  have hs : (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ⁻¹' {g | d ≤ ‖g‖} ⊆ (Prod.fst ⁻¹' {x : ℝ | d/2 ≤ |x|}) ∪ (Prod.snd ⁻¹' {x : ℝ | d/2 ≤ |x|}) := by
    rintro ⟨a, b⟩ h
    by_contra hcon
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le] at hcon h
    have : ‖(a : ℂ) + b * Complex.I‖ ≤ |a| + |b| := by
      refine (norm_add_le _ _).trans ?_
      simp
    linarith [hcon.1, hcon.2]
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have hset2 : MeasurableSet {x : ℝ | d/2 ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have e1 : ((gaussianReal 0 e).prod (gaussianReal 0 e)).real (Prod.fst ⁻¹' {x : ℝ | d/2 ≤ |x|}) = (gaussianReal 0 e).real {x : ℝ | d/2 ≤ |x|} :=
    congrArg ENNReal.toReal (measurePreserving_fst.measure_preimage hset2.nullMeasurableSet)
  have e2 : ((gaussianReal 0 e).prod (gaussianReal 0 e)).real (Prod.snd ⁻¹' {x : ℝ | d/2 ≤ |x|}) = (gaussianReal 0 e).real {x : ℝ | d/2 ≤ |x|} :=
    congrArg ENNReal.toReal (measurePreserving_snd.measure_preimage hset2.nullMeasurableSet)
  rw [e1, e2]
  have := h1 e
  calc _ ≤ _ := add_le_add this this
    _ = _ := by ring

/-- mean value property against a planar Gaussian, up to its tail -/
private lemma gauss_mean (h : ℂ → ℝ) (hh : Measurable h) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (z : ℂ) (d : ℝ) (hd : 0 < d)
    (hmv : ∀ r ∈ Ioo 0 d, ∫ θ in (-Real.pi)..Real.pi, h (z + r * Complex.exp (θ * Complex.I)) = 2 * Real.pi * h z) (e : ℝ≥0) (he : e ≠ 0) :
    |∫ g, (h (z + g) - h z) ∂(gam e)| ≤ 2 * M * (gam e).real {g | d ≤ ‖g‖} := by
  have hpi := Real.pi_pos
  have he' : (0:ℝ) < e := lt_of_le_of_ne e.2 (fun h => he (by ext; exact h.symm))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  set S : Set ℂ := {g | d ≤ ‖g‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hbd : ∀ g, |h (z + g) - h z| ≤ 2 * M := fun g => by
    have := abs_sub (h (z+g)) (h z); linarith [hM (z+g), hM z]
  have hmeas : Measurable fun g => h (z + g) - h z := (hh.comp (by fun_prop)).sub_const _
  have hint : Integrable (fun g => h (z + g) - h z) (gam e) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (2 * M) (Eventually.of_forall fun g => hbd g)
  have hzero : ∫ g in Sᶜ, (h (z + g) - h z) ∂(gam e) = 0 := by
    have hden : ∫ g in Sᶜ, (h (z + g) - h z) ∂(gam e) = ∫ g : ℂ, Sᶜ.indicator (fun g => h (z + g) - h z) g * ((2 * Real.pi * e)⁻¹ * Real.exp (-‖g‖^2 / (2 * e))) := by
      rw [← integral_indicator hSm.compl]
      unfold gam
      rw [integral_map gam_meas.aemeasurable (hmeas.indicator hSm.compl).aestronglyMeasurable,
        gaussianReal_of_var_ne_zero _ he, prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
        integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun p => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
      rw [← (Complex.volume_preserving_equiv_real_prod.symm).integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding, ← Measure.volume_eq_prod]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have e1 : (Complex.measurableEquivRealProd.symm p) = (p.1 : ℂ) + p.2 * Complex.I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
      simp only [e1, smul_eq_mul]
      rw [mul_comm]
      congr 1
      rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF]
      unfold gaussianPDFReal
      have e2 : ‖(p.1 : ℂ) + p.2 * Complex.I‖^2 = p.1^2 + p.2^2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      rw [e2, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
      congr 2; ring
    rw [hden, ← Complex.integral_comp_polarCoord_symm]
    have hpt : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := polarCoord_target
    simp only [Complex.polarCoord_symm_apply]
    rw [hpt, Measure.volume_eq_prod, setIntegral_prod]
    · refine (setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Ioi fun r hr => ?_).trans (by simp)
      have hr' : (0:ℝ) < r := hr
      have hn : ∀ θ : ℝ, ‖(r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)‖ = r := by
        intro θ
        rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.le]
      simp_rw [hn]
      by_cases hrd : r < d
      · have hi : ∀ θ : ℝ, Sᶜ.indicator (fun g => h (z + g) - h z) ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = h (z + r * Complex.exp (θ * Complex.I)) - h z := by
          intro θ
          rw [indicator_of_mem]
          · rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
          · simp only [hS, mem_compl_iff, mem_ofPred_eq, not_le]; rw [hn]; exact hrd
        simp_rw [hi]
        have h1 := hmv r ⟨hr', hrd⟩
        have h2 : ∫ θ in Ioo (-Real.pi) Real.pi, (h (z + r * Complex.exp (θ * Complex.I)) - h z) = 0 := by
          have i1 : IntegrableOn (fun θ : ℝ => h (z + r * Complex.exp (θ * Complex.I))) (Ioo (-Real.pi) Real.pi) :=
            Measure.integrableOn_of_bounded (M := M) (by simp) (hh.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun θ => hM _)
          rw [integral_sub i1 (by simp), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), h1]
          simp [hpi.le]; ring
        calc _ = ∫ θ in Ioo (-Real.pi) Real.pi, (r * ((2 * Real.pi * e)⁻¹ * Real.exp (-r^2 / (2 * e)))) * (h (z + r * Complex.exp (θ * Complex.I)) - h z) := by
              refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
              simp only [smul_eq_mul]; ring
          _ = 0 := by rw [integral_const_mul, h2, mul_zero]
      · have hi : ∀ θ : ℝ, Sᶜ.indicator (fun g => h (z + g) - h z) ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = 0 := by
          intro θ
          rw [indicator_of_notMem]
          simp only [hS, mem_compl_iff, mem_ofPred_eq, not_not]; rw [hn]; exact not_lt.1 hrd
        simp_rw [hi]; simp
    · have b1 : Integrable (fun x : ℝ => x * Real.exp (-(2 * (e:ℝ))⁻¹ * x^2)) := integrable_mul_exp_neg_mul_sq (by positivity)
      have b2 : Integrable (fun p : ℝ × ℝ => (p.1 * Real.exp (-(2 * (e:ℝ))⁻¹ * p.1^2)) * (2 * M * (2 * Real.pi * e)⁻¹)) ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
        (b1.restrict (s := Ioi 0)).mul_prod (integrable_const (2 * M * (2 * Real.pi * e)⁻¹))
      rw [IntegrableOn, ← Measure.prod_restrict]
      refine b2.mono' ?_ ?_
      · have m1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by fun_prop
        have m2 := (hmeas.indicator hSm.compl).comp m1
        have m3 : Measurable fun p : ℝ × ℝ => p.1 • (Sᶜ.indicator (fun g => h (z + g) - h z) ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) * ((2 * Real.pi * e)⁻¹ * Real.exp (-‖(p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)‖^2 / (2 * e)))) := by
          refine measurable_fst.smul (m2.mul ?_)
          fun_prop
        exact m3.aestronglyMeasurable
      · rw [Measure.prod_restrict]
        refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2 (Eventually.of_forall fun p hp => ?_)
        have hr' : (0:ℝ) < p.1 := hp.1
        have hn : ‖(p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)‖ = p.1 := by
          rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.le]
        rw [hn, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hr'.le, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * (e:ℝ))⁻¹ * Real.exp (-p.1^2 / (2 * e)))]
        have h5 : ‖Sᶜ.indicator (fun g => h (z + g) - h z) ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I))‖ ≤ 2 * M := by
          refine (norm_indicator_le_norm_self _ _).trans (hbd _)
        have h6 : -p.1^2 / (2 * (e:ℝ)) = -(2 * (e:ℝ))⁻¹ * p.1^2 := by field_simp
        rw [h6]
        calc _ ≤ p.1 * (2 * M * ((2 * Real.pi * (e:ℝ))⁻¹ * Real.exp (-(2 * (e:ℝ))⁻¹ * p.1^2))) := by gcongr
          _ = _ := by ring
  rw [← integral_add_compl hSm hint, hzero, add_zero]
  have := norm_setIntegral_le_of_norm_le_const (μ := gam e) (s := S) (measure_lt_top _ _) (fun g _ => (Real.norm_eq_abs _).trans_le (hbd g))
  exact this

private lemma deriv_ne (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) (z0 : ℂ) (hz0 : z0 ∈ ball (0:ℂ) 1) :
    deriv f z0 ≠ 0 := by
  intro hd
  have hnb : ball (0:ℂ) 1 ∈ 𝓝 z0 := isOpen_ball.mem_nhds hz0
  have hfa : AnalyticAt ℂ f z0 := hf.analyticAt hnb
  have han : AnalyticAt ℂ (fun z => f z - f z0) z0 := hfa.sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 z0, f z - f z0 = 0 := by
    intro h
    have h2 : ∀ᶠ z in 𝓝[≠] z0, z = z0 := by
      filter_upwards [(h.and hnb).filter_mono nhdsWithin_le_nhds] with z hz
      exact hinj hz.2 hz0 (sub_eq_zero.1 hz.1)
    obtain ⟨z, hz1, hz2⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hz2 hz1
  obtain ⟨n, g, hg, hg0, hfg⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hn2 : 2 ≤ n := by
    by_contra hcon
    push Not at hcon
    interval_cases n
    · have := hfg.self_of_nhds
      simp at this; exact hg0 this.symm
    · have h1 : HasDerivAt (fun z => (z - z0) ^ 1 • g z) (g z0) z0 := by
        have := ((hasDerivAt_id z0).sub_const z0).mul hg.differentiableAt.hasDerivAt
        have e : (fun z => (z - z0) ^ 1 • g z) = (fun x => x - z0) * g := by ext z; simp
        rw [e]
        simpa using this
      have h2 : HasDerivAt (fun z => f z - f z0) (g z0) z0 := h1.congr_of_eventuallyEq hfg
      have h3 : HasDerivAt (fun z => f z - f z0) (deriv f z0) z0 := hfa.differentiableAt.hasDerivAt.sub_const _
      exact hg0 ((h2.unique h3).trans hd)
  have hn0 : n ≠ 0 := by omega
  set r : ℂ → ℂ := fun z => (g z / g z0) ^ ((n:ℂ)⁻¹) with hr
  have hr1 : r z0 = 1 := by simp [hr, div_self hg0]
  have hra : AnalyticAt ℂ r z0 := by
    refine (hg.div analyticAt_const hg0).cpow analyticAt_const ?_
    simp [div_self hg0]
  set φ : ℂ → ℂ := fun z => (z - z0) * r z with hφ
  have hφs : HasStrictDerivAt φ 1 z0 := by
    have h1 : AnalyticAt ℂ φ z0 := (analyticAt_id.sub analyticAt_const).mul hra
    have h2 : HasDerivAt φ 1 z0 := by
      have := ((hasDerivAt_id z0).sub_const z0).mul hra.differentiableAt.hasDerivAt
      have e : φ = (fun x => x - z0) * r := rfl
      rw [e]
      simpa [hr1] using this
    have h3 := h1.hasStrictDerivAt
    rwa [h2.deriv] at h3
  have hφ0 : φ z0 = 0 := by simp [hφ]
  have hmap : Filter.map φ (𝓝 z0) = 𝓝 0 := by rw [hφs.map_nhds_eq one_ne_zero, hφ0]
  have hpow : ∀ z, φ z ^ n * g z0 = (z - z0) ^ n * g z := by
    intro z
    simp only [hφ, hr]
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hn0, mul_assoc, div_mul_cancel₀ _ hg0]
  set N : Set ℂ := {z | f z - f z0 = (z - z0) ^ n • g z} ∩ ball 0 1 with hN
  have hNn : N ∈ 𝓝 z0 := inter_mem hfg hnb
  have hI : φ '' N ∈ 𝓝 (0:ℂ) := by rw [← hmap]; exact image_mem_map hNn
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hω
  have hprim : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn0
  have hI2 : (fun w => ω * w) ⁻¹' (φ '' N) ∈ 𝓝 (0:ℂ) := by
    have : Tendsto (fun w => ω * w) (𝓝 0) (𝓝 0) := by
      exact (by fun_prop : Continuous fun w : ℂ => ω * w).tendsto' 0 0 (by simp)
    exact this hI
  have hex : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ∈ φ '' N ∧ ω * w ∈ φ '' N :=
    ((show ∀ᶠ w in 𝓝 (0:ℂ), w ∈ φ '' N from hI).and (show ∀ᶠ w in 𝓝 (0:ℂ), ω * w ∈ φ '' N from hI2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w, ⟨⟨z1, hz1, hw1⟩, ⟨z2, hz2, hw2⟩⟩, hw0⟩ := (hex.and self_mem_nhdsWithin).exists
  have e1 : f z1 - f z0 = w ^ n * g z0 := by rw [← hw1, hpow]; exact hz1.1
  have e2 : f z2 - f z0 = w ^ n * g z0 := by
    have : f z2 - f z0 = (ω * w) ^ n * g z0 := by rw [← hw2, hpow]; exact hz2.1
    rw [this, mul_pow, hprim.pow_eq_one, one_mul]
  have e3 : z1 = z2 := hinj hz1.2 hz2.2 (by linear_combination e1 - e2)
  have e4 : w = ω * w := by
    calc w = φ z1 := hw1.symm
      _ = φ z2 := by rw [e3]
      _ = ω * w := hw2
  have e5 : ω = 1 := by
    have : (ω - 1) * w = 0 := by linear_combination -e4
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exact absurd h hw0
  exact hprim.ne_one (by omega) e5

private lemma trig_approx (q : ℝ → ℝ) (hq : Continuous q) (hper : Function.Periodic q (2 * Real.pi)) (η : ℝ) (hη : 0 < η) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ θ : ℝ, |(F (Complex.exp (θ * Complex.I))).re - q θ| ≤ η := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set Q : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x => ((hper.lift x : ℝ) : ℂ), Complex.continuous_ofReal.comp (continuous_coinduced_dom.2 (show Continuous (hper.lift ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) from hq))⟩ with hQ
  have hQv : ∀ θ : ℝ, Q (θ : AddCircle (2 * Real.pi)) = (q θ : ℂ) := fun θ => by simp [hQ]
  have hmem : Q ∈ (Submodule.span ℂ (range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hpd⟩ := Metric.mem_closure_iff.1 hmem η hη
  have hF : ∀ p ∈ Submodule.span ℂ (range (@fourier (2 * Real.pi))), ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ θ : ℝ, (F (Complex.exp (θ * Complex.I))).re = (p (θ : AddCircle (2 * Real.pi))).re := by
    intro p hp
    have hgen : ∀ (c : ℂ) (n : ℤ), ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ θ : ℝ, (F (Complex.exp (θ * Complex.I))).re = (c * fourier n (θ : AddCircle (2 * Real.pi))).re := by
      intro c n
      have hfo : ∀ θ : ℝ, fourier n (θ : AddCircle (2 * Real.pi)) = Complex.exp (n * (θ * Complex.I)) := by
        intro θ
        rw [fourier_coe_apply]
        congr 1
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast; field_simp
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · refine ⟨fun z => c * z ^ m, by fun_prop, fun θ => ?_⟩
        change (c * Complex.exp (θ * Complex.I) ^ m).re = _
        rw [hfo, ← Complex.exp_nat_mul]; simp
      · refine ⟨fun z => (starRingEnd ℂ c) * z ^ m, by fun_prop, fun θ => ?_⟩
        change (starRingEnd ℂ c * Complex.exp (θ * Complex.I) ^ m).re = _
        rw [hfo, ← Complex.exp_nat_mul, ← Complex.conj_re]
        congr 1
        rw [map_mul, Complex.conj_conj, ← Complex.exp_conj]
        congr 2
        simp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨F, h1, h2⟩ := hgen 1 n
      exact ⟨F, h1, fun θ => by rw [h2, one_mul]⟩
    | zero => exact ⟨fun _ => 0, by fun_prop, fun θ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨F, h1, h2⟩ := hx
      obtain ⟨G, h3, h4⟩ := hy
      exact ⟨fun z => F z + G z, h1.add h3, fun θ => by simp [h2, h4]⟩
    | smul c x hx' hx =>
      clear hx
      induction hx' using Submodule.span_induction generalizing c with
      | mem x hx =>
        obtain ⟨n, rfl⟩ := hx
        obtain ⟨F, h1, h2⟩ := hgen c n
        exact ⟨F, h1, fun θ => by rw [h2]; rfl⟩
      | zero => exact ⟨fun _ => 0, by fun_prop, fun θ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨F, h1, h2⟩ := hx c
        obtain ⟨G, h3, h4⟩ := hy c
        exact ⟨fun z => F z + G z, h1.add h3, fun θ => by simp only [Complex.add_re, h2, h4, smul_add]; rfl⟩
      | smul d x _ hx =>
        obtain ⟨F, h1, h2⟩ := hx (c * d)
        exact ⟨F, h1, fun θ => by rw [h2, smul_smul]⟩
  obtain ⟨F, h1, h2⟩ := hF p hp
  refine ⟨F, h1, fun θ => ?_⟩
  rw [h2]
  have h3 := (ContinuousMap.dist_apply_le_dist (f := Q) (g := p) (θ : AddCircle (2 * Real.pi))).trans hpd.le
  rw [hQv, dist_comm, dist_eq_norm] at h3
  have h4 := (Complex.abs_re_le_norm _).trans h3
  simpa using h4

/-- harmonic comparison function for the domain `f (ball 0 ρ)` -/
private lemma hfun (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ h : ℂ → ℝ, ∃ M δ : ℝ, Measurable h ∧ (∀ z, |h z| ≤ M) ∧ 0 < δ ∧
      (∀ z ∈ f '' ball 0 ρ, ∀ r ∈ Ioo 0 δ, ∫ θ in (-Real.pi)..Real.pi, h (z + r * Complex.exp (θ * Complex.I)) = 2 * Real.pi * h z) ∧
      (∀ w ∉ f '' ball 0 ρ, ∀ v ∈ f '' ball 0 ρ, ‖w - v‖ < δ → |h w - φ w.re| ≤ η) ∧
      |2 * Real.pi * h 0 - ∫ θ in (0:ℝ)..(2 * Real.pi), φ (f (ρ * Complex.exp (θ * Complex.I))).re| ≤ 2 * Real.pi * η := by
  classical
  have hpi := Real.pi_pos
  have hopen : ∀ s ⊆ ball (0:ℂ) 1, IsOpen s → IsOpen (f '' s) := by
    intro s hs hso
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hsd : HasStrictDerivAt f (deriv f z) z := (hf.analyticAt (isOpen_ball.mem_nhds (hs hz))).hasStrictDerivAt
    rw [← hsd.map_nhds_eq (deriv_ne f hf hinj z (hs hz))]
    exact image_mem_map (hso.mem_nhds hz)
  have hzρ : ∀ (r θ : ℝ), 0 ≤ r → ‖(r * Complex.exp (θ * Complex.I) : ℂ)‖ = r := by
    intro r θ h0
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  have hqc : Continuous fun θ : ℝ => φ (f (ρ * Complex.exp (θ * Complex.I))).re :=
    hφ.comp (Complex.continuous_re.comp (hf.continuousOn.comp_continuous (by fun_prop) fun θ => by rw [mem_ball_zero_iff, hzρ ρ θ hρ0.le]; exact hρ1))
  obtain ⟨F, hF, hFq⟩ := trig_approx (fun θ : ℝ => φ (f (ρ * Complex.exp (θ * Complex.I))).re) hqc (by
    intro ψ
    have : Complex.exp (((ψ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (ψ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [this]) (η/2) (by positivity)
  set D := ball (0:ℂ) 1 with hD
  set U := f '' D with hU
  have hUo : IsOpen U := hopen D subset_rfl isOpen_ball
  set g := Function.invFunOn f D with hg
  have hgm : ∀ w ∈ U, g w ∈ D ∧ f (g w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hgf : ∀ z ∈ D, g (f z) = z := fun z hz => hinj (hgm _ ⟨z, hz, rfl⟩).1 hz (hgm _ ⟨z, hz, rfl⟩).2
  have hgc : ContinuousOn g U := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hgf z hz]
    intro s hs
    have h1 : f '' (interior s ∩ D) ∈ 𝓝 (f z) := (hopen _ inter_subset_right (isOpen_interior.inter isOpen_ball)).mem_nhds ⟨z, ⟨mem_interior_iff_mem_nhds.2 hs, hz⟩, rfl⟩
    change g ⁻¹' s ∈ 𝓝 (f z)
    refine Filter.mem_of_superset h1 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, hgf y hy.2]; exact interior_subset hy.1
  have hgd : DifferentiableOn ℂ g U := by
    rintro _ ⟨z, hz, rfl⟩
    have hd : HasDerivAt f (deriv f z) (g (f z)) := by rw [hgf z hz]; exact (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (HasDerivAt.of_local_left_inverse (hgc.continuousAt (hUo.mem_nhds ⟨z, hz, rfl⟩)) hd (deriv_ne f hf hinj z hz)
      (Filter.mem_of_superset (hUo.mem_nhds ⟨z, hz, rfl⟩) fun w hw => (hgm w hw).2)).differentiableAt.differentiableWithinAt
  set H : ℂ → ℂ := fun w => F (g w / ρ) with hH
  have hHd : DifferentiableOn ℂ H U := hF.comp_differentiableOn (hgd.div_const _)
  set h : ℂ → ℝ := fun w => if w ∈ U then (H w).re else 0 with hh
  have hhm : Measurable h := by
    have : h = U.piecewise (fun w => (H w).re) (fun _ => 0) := rfl
    rw [this]
    exact ContinuousOn.measurable_piecewise (Complex.continuous_re.comp_continuousOn hHd.continuousOn) continuousOn_const hUo.measurableSet
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) (1/ρ)).exists_bound_of_continuousOn hF.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity)))
  -- a slightly larger radius
  have hcs : ContinuousOn (fun z : ℂ => |(F (z / ρ)).re - φ (f z).re|) D := by
    refine ContinuousOn.abs (ContinuousOn.sub ?_ ?_)
    · exact (Complex.continuous_re.comp (hF.continuous.comp (by fun_prop))).continuousOn
    · exact hφ.comp_continuousOn (Complex.continuous_re.comp_continuousOn hf.continuousOn)
  set G : Set ℂ := D ∩ (fun z : ℂ => |(F (z / ρ)).re - φ (f z).re|) ⁻¹' (Iio η) with hG
  have hGo : IsOpen G := hcs.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hSG : sphere (0:ℂ) ρ ⊆ G := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa using hz
    have hze : z = ρ * Complex.exp (Complex.arg z * Complex.I) := by rw [← hzn]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
    refine ⟨by rw [hD, mem_ball_zero_iff, hzn]; exact hρ1, ?_⟩
    have h1 := hFq (Complex.arg z)
    rw [← hze] at h1
    have h2 : z / ρ = Complex.exp (Complex.arg z * Complex.I) := by
      have : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      rw [div_eq_iff this, mul_comm]; exact hze
    simp only [mem_preimage, mem_Iio]
    rw [h2]; linarith
  have hKo : IsOpen (f '' (ball 0 ρ ∪ G)) := hopen _ (union_subset (ball_subset_ball hρ1.le) inter_subset_left) (isOpen_ball.union hGo)
  have hK : IsCompact (f '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono (closedBall_subset_ball hρ1))
  have hKs : f '' closedBall 0 ρ ⊆ f '' (ball 0 ρ ∪ G) := by
    apply image_mono
    rw [← ball_union_sphere]; exact union_subset_union_right _ hSG
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_thickening_subset_open hKo hKs
  have hUs : f '' (ball 0 ρ ∪ G) ⊆ U := image_mono (union_subset (ball_subset_ball hρ1.le) inter_subset_left)
  have hVK : f '' ball 0 ρ ⊆ f '' closedBall 0 ρ := image_mono ball_subset_closedBall
  have h0U : (0:ℂ) ∈ U := ⟨0, mem_ball_self one_pos, hf0⟩
  have hg00 : g 0 = 0 := by have := hgf 0 (mem_ball_self one_pos); rwa [hf0] at this
  refine ⟨h, M, δ, hhm, ?_, hδ, ?_, ?_, ?_⟩
  · intro w
    simp only [hh]
    split_ifs with hw
    · refine (Complex.abs_re_le_norm _).trans (hM _ ?_)
      have := (hgm w hw).1
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      rw [hD, mem_ball_zero_iff] at this
      gcongr
    · simpa using hM0
  · intro z hz r hr
    have hcb : closedBall z r ⊆ U := by
      intro w hw
      apply hUs; apply hδs
      rw [mem_thickening_iff]
      exact ⟨z, hVK hz, lt_of_le_of_lt hw hr.2⟩
    have hd : DiffContOnCl ℂ H (ball z |r|) := by
      rw [abs_of_pos hr.1]
      exact (hHd.mono (closure_ball_subset_closedBall.trans hcb)).diffContOnCl
    have h1 := hd.circleAverage
    rw [Real.circleAverage_def] at h1
    have hin : ∀ θ : ℝ, circleMap z r θ ∈ U := fun θ => hcb (circleMap_mem_closedBall z hr.1.le θ)
    have hcont : Continuous fun θ : ℝ => H (circleMap z r θ) := hHd.continuousOn.comp_continuous (continuous_circleMap z r) hin
    have h2 : ∫ θ in (0:ℝ)..(2 * Real.pi), H (circleMap z r θ) = (2 * Real.pi : ℝ) • H z := by
      rw [← h1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have h3 := congrArg Complex.re h2
    have h4 := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simp only [Complex.reCLM_apply] at h4
    rw [← h4] at h3
    have hzU : z ∈ U := hcb (mem_closedBall_self hr.1.le)
    have h5 : ∀ θ : ℝ, h (z + r * Complex.exp (θ * Complex.I)) = (H (circleMap z r θ)).re := by
      intro θ
      have := hin θ
      simp only [hh, circleMap] at this ⊢
      rw [if_pos this]
    simp_rw [h5]
    have hp : Function.Periodic (fun θ : ℝ => (H (circleMap z r θ)).re) (2 * Real.pi) := fun θ => by simp only [periodic_circleMap z r θ]
    have h6 := hp.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h6
    rw [h6, h3]
    simp only [hh, if_pos hzU, Complex.real_smul, Complex.re_ofReal_mul]
  · intro w hw v hv hwv
    have h1 : w ∈ f '' (ball 0 ρ ∪ G) := hδs (mem_thickening_iff.2 ⟨v, hVK hv, by rwa [dist_eq_norm]⟩)
    obtain ⟨z, hz | hz, rfl⟩ := h1
    · exact absurd ⟨z, hz, rfl⟩ hw
    · have hzD : z ∈ D := hz.1
      have h2 : |(F (z / ρ)).re - φ (f z).re| < η := hz.2
      simp only [hh, if_pos (show f z ∈ U from ⟨z, hzD, rfl⟩), hH]
      rw [hgf z hzD]; exact h2.le
  · have h1 : h 0 = (F 0).re := by simp only [hh, if_pos h0U, hH, hg00, zero_div]
    have hd : DiffContOnCl ℂ F (ball 0 |(1:ℝ)|) := hF.diffContOnCl
    have h2 := hd.circleAverage
    rw [Real.circleAverage_def] at h2
    have hcont : Continuous fun θ : ℝ => F (circleMap 0 1 θ) := hF.continuous.comp (continuous_circleMap 0 1)
    have h3 : ∫ θ in (0:ℝ)..(2 * Real.pi), F (circleMap 0 1 θ) = (2 * Real.pi : ℝ) • F 0 := by
      rw [← h2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have h4 := congrArg Complex.re h3
    have h5 := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simp only [Complex.reCLM_apply] at h5
    rw [← h5, Complex.real_smul, Complex.re_ofReal_mul] at h4
    have i1 : IntervalIntegrable (fun θ : ℝ => (F (circleMap 0 1 θ)).re) volume 0 (2 * Real.pi) := (Complex.continuous_re.comp hcont).intervalIntegrable _ _
    rw [h1, ← h4, ← intervalIntegral.integral_sub i1 (hqc.intervalIntegrable _ _)]
    have h6 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := η) (f := fun θ : ℝ => (F (circleMap 0 1 θ)).re - φ (f (ρ * Complex.exp (θ * Complex.I))).re) (fun θ _ => by
      have := hFq θ
      simp only [circleMap_zero, Complex.ofReal_one, one_mul, Real.norm_eq_abs]
      linarith)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h6
    linarith

private lemma indep_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {O : Type*} [MeasurableSpace O] (Q : Measure O) [IsProbabilityMeasure Q]
    (a : O → A) (b : O → B) (ha : Measurable a) (hb : Measurable b) (hab : IndepFun a b Q) :
    IndepFun (fun ω : O × O => (a ω.1, a ω.2)) (fun ω : O × O => (b ω.1, b ω.2)) (Q.prod Q) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  have ma : Measurable (fun ω : O × O => (a ω.1, a ω.2)) := by fun_prop
  have mb : Measurable (fun ω : O × O => (b ω.1, b ω.2)) := by fun_prop
  rw [Measure.prod_apply ((ma hS).inter (mb hT)), Measure.prod_apply (ma hS), Measure.prod_apply (mb hT)]
  set u : A → ℝ≥0∞ := fun x => Q {ω | (x, a ω) ∈ S} with hu
  set v : B → ℝ≥0∞ := fun x => Q {ω | (x, b ω) ∈ T} with hv
  have mu : Measurable u := by
    have : MeasurableSet {p : A × O | (p.1, a p.2) ∈ S} := (by fun_prop : Measurable fun p : A × O => (p.1, a p.2)) hS
    exact measurable_measure_prodMk_left this
  have mv : Measurable v := by
    have : MeasurableSet {p : B × O | (p.1, b p.2) ∈ T} := (by fun_prop : Measurable fun p : B × O => (p.1, b p.2)) hT
    exact measurable_measure_prodMk_left this
  have h1 : ∀ x : O, Q (Prod.mk x ⁻¹' ((fun ω : O × O => (a ω.1, a ω.2)) ⁻¹' S ∩ (fun ω : O × O => (b ω.1, b ω.2)) ⁻¹' T)) = u (a x) * v (b x) := by
    intro x
    exact hab.measure_inter_preimage_eq_mul {y | (a x, y) ∈ S} {y | (b x, y) ∈ T} (measurable_prodMk_left hS) (measurable_prodMk_left hT)
  simp_rw [h1]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (mu.comp ha) (mv.comp hb) (hab.comp mu mv)

private abbrev O2 := Om × Om
private noncomputable def P2 : Measure O2 := P0.prod P0
private instance : IsProbabilityMeasure P2 := by unfold P2; infer_instance

private noncomputable def ZZ (t : ℝ≥0) (ω : O2) : ℂ := (BB t ω.1 : ℂ) + (BB t ω.2 : ℂ) * Complex.I

private lemma ZZ_meas (t : ℝ≥0) : Measurable (ZZ t) := by
  have := BB_meas t
  unfold ZZ; fun_prop

private lemma ZZ_good : ∀ᵐ ω ∂P2, Continuous (fun t => ZZ t ω) ∧ ZZ 0 ω = 0 := by
  have h0 : ∀ᵐ ω ∂P0, Continuous (fun t => BB t ω) ∧ BB 0 ω = 0 := BB_brownian.cont.and BB_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ ω ∂P2, Continuous (fun t => BB t ω.1) ∧ BB 0 ω.1 = 0 := (measurePreserving_fst (μ := P0) (ν := P0)).quasiMeasurePreserving.ae h0
  have h2 : ∀ᵐ ω ∂P2, Continuous (fun t => BB t ω.2) ∧ BB 0 ω.2 = 0 := (measurePreserving_snd (μ := P0) (ν := P0)).quasiMeasurePreserving.ae h0
  filter_upwards [h1, h2] with ω a b
  have ha := a.1
  have hb := b.1
  constructor
  · unfold ZZ; fun_prop
  · simp [ZZ, a.2, b.2]

/-- stopped index -/
private noncomputable def idx (V : Set ℂ) (e : ℝ≥0) (ω : O2) : ℕ → ℕ
  | 0 => 0
  | m+1 => by classical exact if ∀ j ≤ m, ZZ (j * e) ω ∈ V then m+1 else idx V e ω m

private lemma idx_full (V : Set ℂ) (e : ℝ≥0) (ω : O2) (m : ℕ) (h : ∀ j < m, ZZ (j * e) ω ∈ V) : idx V e ω m = m := by
  cases m with
  | zero => rfl
  | succ m => simp only [idx]; rw [if_pos (fun j hj => h j (by omega))]

private lemma idx_meas (V : Set ℂ) (hV : MeasurableSet V) (e : ℝ≥0) (m : ℕ) : Measurable (fun ω => ZZ (idx V e ω m * e) ω) := by
  classical
  induction m with
  | zero => simpa [idx] using ZZ_meas 0
  | succ m ih =>
    have hA : MeasurableSet {ω | ∀ j ≤ m, ZZ (j * e) ω ∈ V} := by
      have : {ω | ∀ j ≤ m, ZZ (j * e) ω ∈ V} = ⋂ j ∈ Finset.range (m+1), (ZZ (j * e)) ⁻¹' V := by
        ext ω; simp [Nat.lt_succ_iff]
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ => ZZ_meas _ hV
    have e1 : (fun ω => ZZ (idx V e ω (m+1) * e) ω) = fun ω => if ω ∈ {ω | ∀ j ≤ m, ZZ (j * e) ω ∈ V} then ZZ ((m+1 : ℕ) * e) ω else ZZ (idx V e ω m * e) ω := by
      ext ω
      simp only [idx, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [e1]
    exact Measurable.ite hA (ZZ_meas _) ih

private lemma step_bound (V : Set ℂ) (hV : MeasurableSet V) (h : ℂ → ℝ) (hh : Measurable h) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (d : ℝ) (hd : 0 < d)
    (hmv : ∀ z ∈ V, ∀ r ∈ Ioo 0 d, ∫ θ in (-Real.pi)..Real.pi, h (z + r * Complex.exp (θ * Complex.I)) = 2 * Real.pi * h z) (e : ℝ≥0) (he : e ≠ 0) (m : ℕ) :
    |∫ ω, h (ZZ (idx V e ω (m+1) * e) ω) ∂P2 - ∫ ω, h (ZZ (idx V e ω m * e) ω) ∂P2| ≤ 2 * M * (gam e).real {g | d ≤ ‖g‖} := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set t0 : ℝ≥0 := m * e with ht0
  set a : Om → (Set.Iic t0 → ℝ) := fun ω t => BB t ω with ha
  set b : Om → ℝ := fun ω => BB (t0 + e) ω - BB t0 ω with hb
  have mam : Measurable a := measurable_pi_lambda _ fun t => BB_meas _
  have mbm : Measurable b := (BB_meas _).sub (BB_meas _)
  have hab : IndepFun a b P0 := by
    have h1 := BB_brownian.toIsPreBrownianReal.indepFun_shift t0
    exact (h1.comp (φ := fun f : ℝ≥0 → ℝ => f e) (ψ := id) (measurable_pi_apply e) measurable_id).symm
  have hind := indep_prod P0 a b mam mbm hab
  set ξ : O2 → ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) := fun ω => (a ω.1, a ω.2) with hξ
  set G : O2 → ℂ := fun ω => (b ω.1 : ℂ) + (b ω.2 : ℂ) * Complex.I with hG
  have mξ : Measurable ξ := by fun_prop
  have mG : Measurable G := by fun_prop
  have hind2 : IndepFun ξ G P2 := hind.comp (φ := id) (ψ := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) measurable_id (by fun_prop)
  have hblaw : P0.map b = gaussianReal 0 e := ((BB_brownian.toIsPreBrownianReal.shift t0).hasLaw_eval e).map_eq
  have hGlaw : P2.map G = gam e := by
    unfold gam P2
    rw [← hblaw, Measure.map_prod_map _ _ mbm mbm, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hjle : ∀ j ≤ m, (j:ℝ≥0) * e ≤ t0 := fun j hj => by rw [ht0]; gcongr
  set zf : ∀ t : Set.Iic t0, ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) → ℂ := fun t p => (p.1 t : ℂ) + (p.2 t : ℂ) * Complex.I with hzf
  have mzf : ∀ t, Measurable (zf t) := fun t => by simp only [hzf]; fun_prop
  set wf : ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) → ℂ := zf ⟨t0, Set.mem_Iic.2 le_rfl⟩ with hwf
  set Af : Set ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) := ⋂ j : Fin (m+1), (zf ⟨(j:ℕ) * e, hjle j (Nat.lt_succ_iff.1 j.2)⟩) ⁻¹' V with hAf
  have mAf : MeasurableSet Af := MeasurableSet.iInter fun j => mzf _ hV
  have hAiff : ∀ ω, (∀ j ≤ m, ZZ (j * e) ω ∈ V) ↔ ξ ω ∈ Af := by
    intro ω
    simp only [hAf, mem_iInter, mem_preimage]
    exact ⟨fun h j => h j (Nat.lt_succ_iff.1 j.2), fun h j hj => h ⟨j, Nat.lt_succ_iff.2 hj⟩⟩
  have hwV : ∀ p ∈ Af, wf p ∈ V := fun p hp => by
    have := mem_iInter.1 hp ⟨m, Nat.lt_succ_self m⟩
    exact this
  set Φ : ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) × ℂ → ℝ := fun q => (Prod.fst ⁻¹' Af).indicator (fun q : ((Set.Iic t0 → ℝ) × (Set.Iic t0 → ℝ)) × ℂ => h (wf q.1 + q.2) - h (wf q.1)) q with hΦ
  have mΦ : Measurable Φ := by
    refine Measurable.indicator ?_ (measurable_fst mAf)
    have := mzf ⟨t0, Set.mem_Iic.2 le_rfl⟩
    exact (hh.comp (((mzf ⟨t0, Set.mem_Iic.2 le_rfl⟩).comp measurable_fst).add measurable_snd)).sub (hh.comp ((mzf ⟨t0, Set.mem_Iic.2 le_rfl⟩).comp measurable_fst))
  have hbd : ∀ z w, |h z - h w| ≤ 2 * M := fun z w => by have := abs_sub (h z) (h w); linarith [hM z, hM w]
  have hΦb : ∀ q, ‖Φ q‖ ≤ 2 * M := fun q => (norm_indicator_le_norm_self _ _).trans ((Real.norm_eq_abs _).trans_le (hbd _ _))
  have hi : ∀ k, Integrable (fun ω => h (ZZ (idx V e ω k * e) ω)) P2 := fun k =>
    Integrable.of_bound (hh.comp (idx_meas V hV e k)).aestronglyMeasurable M (Eventually.of_forall fun ω => hM _)
  have hdiff : ∀ ω, h (ZZ (idx V e ω (m+1) * e) ω) - h (ZZ (idx V e ω m * e) ω) = Φ (ξ ω, G ω) := by
    intro ω
    simp only [hΦ, indicator, mem_preimage]
    by_cases hA : ∀ j ≤ m, ZZ (j * e) ω ∈ V
    · rw [if_pos ((hAiff ω).1 hA), idx_full V e ω (m+1) (fun j hj => hA j (by omega)), idx_full V e ω m (fun j hj => hA j (by omega))]
      have e1 : wf (ξ ω) = ZZ (m * e) ω := rfl
      have e2 : wf (ξ ω) + G ω = ZZ ((m+1 : ℕ) * e) ω := by
        have : ((m+1 : ℕ) : ℝ≥0) * e = t0 + e := by rw [ht0]; push_cast; ring
        rw [this, e1]
        simp only [ZZ, hG, hb]; push_cast; ring
      rw [e2, e1]
    · rw [if_neg (fun h => hA ((hAiff ω).2 h))]
      simp only [idx]
      rw [if_neg hA, sub_self]
  rw [← integral_sub (hi _) (hi _), integral_congr_ae (Eventually.of_forall hdiff)]
  have hlaw : P2.map (fun ω => (ξ ω, G ω)) = (P2.map ξ).prod (gam e) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mξ.aemeasurable mG.aemeasurable).1 hind2, hGlaw]
  haveI : IsProbabilityMeasure (P2.map ξ) := Measure.isProbabilityMeasure_map mξ.aemeasurable
  rw [← integral_map (φ := fun ω => (ξ ω, G ω)) (f := Φ) (by fun_prop) mΦ.aestronglyMeasurable, hlaw,
    integral_prod _ (Integrable.of_bound mΦ.aestronglyMeasurable (2 * M) (Eventually.of_forall hΦb))]
  have hinner : ∀ p, ‖∫ g, Φ (p, g) ∂(gam e)‖ ≤ 2 * M * (gam e).real {g | d ≤ ‖g‖} := by
    intro p
    by_cases hp : p ∈ Af
    · have : ∀ g, Φ (p, g) = h (wf p + g) - h (wf p) := fun g => by simp only [hΦ]; rw [indicator_of_mem (show (p, g) ∈ Prod.fst ⁻¹' Af from hp)]
      simp_rw [this]
      exact gauss_mean h hh M hM (wf p) d hd (hmv _ (hwV p hp)) e he
    · have : ∀ g, Φ (p, g) = 0 := fun g => by simp only [hΦ]; rw [indicator_of_notMem (show (p, g) ∉ Prod.fst ⁻¹' Af from hp)]
      simp_rw [this]
      simp only [integral_zero, norm_zero]; positivity
  have := norm_integral_le_of_norm_le_const (μ := P2.map ξ) (Eventually.of_forall hinner)
  simpa using this

private lemma mart_bound (V : Set ℂ) (hV : MeasurableSet V) (h : ℂ → ℝ) (hh : Measurable h) (M : ℝ) (hM : ∀ z, |h z| ≤ M) (d : ℝ) (hd : 0 < d)
    (hmv : ∀ z ∈ V, ∀ r ∈ Ioo 0 d, ∫ θ in (-Real.pi)..Real.pi, h (z + r * Complex.exp (θ * Complex.I)) = 2 * Real.pi * h z) :
    Tendsto (fun n : ℕ => ∫ ω, h (ZZ (idx V (((n:ℝ≥0)+1)^2)⁻¹ ω ((n+1)^3) * (((n:ℝ≥0)+1)^2)⁻¹) ω) ∂P2) atTop (𝓝 (h 0)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, hC0, hC⟩ := gam_tail 1 d hd
  have hind : ∀ e : ℝ≥0, e ≠ 0 → ∀ m : ℕ, |∫ ω, h (ZZ (idx V e ω m * e) ω) ∂P2 - h 0| ≤ m * (2 * M * (C * e^2)) := by
    intro e he m
    induction m with
    | zero =>
      have : ∫ ω, h (ZZ (idx V e ω 0 * e) ω) ∂P2 = h 0 := by
        rw [integral_congr_ae (g := fun _ => h 0)]
        · simp
        · filter_upwards [ZZ_good] with ω hω
          simp [idx, hω.2]
      rw [this]; simp
    | succ m ih =>
      have h1 := step_bound V hV h hh M hM d hd hmv e he m
      have h2 := mul_le_mul_of_nonneg_left (hC e) (by positivity : 0 ≤ 2 * M)
      have h3 := abs_sub_le (∫ ω, h (ZZ (idx V e ω (m+1) * e) ω) ∂P2) (∫ ω, h (ZZ (idx V e ω m * e) ω) ∂P2) (h 0)
      push_cast
      linarith
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 2 * M * C * (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * M * C)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  refine (hind _ (by positivity) _).trans (le_of_eq ?_)
  push_cast
  field_simp

private noncomputable def ee (n : ℕ) : ℝ≥0 := (((n:ℝ≥0)+1)^2)⁻¹

private lemma ee_tendsto : Tendsto (fun n => (ee n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 / ((n:ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  refine h1.congr fun n => ?_
  unfold ee; push_cast; rw [one_div, inv_pow]

private lemma ee_pos (n : ℕ) : 0 < ee n := by unfold ee; positivity

private lemma idx_spec (V : Set ℂ) (e : ℝ≥0) (ω : O2) (m k : ℕ) (hk : k ≤ m) (hkV : ZZ (k * e) ω ∉ V) (h0 : ZZ 0 ω ∈ V) :
    ∃ i, idx V e ω m = i + 1 ∧ i + 1 ≤ k ∧ ZZ ((i + 1 : ℕ) * e) ω ∉ V ∧ ZZ (i * e) ω ∈ V := by
  classical
  have hex : ∃ k : ℕ, ZZ (k * e) ω ∉ V := ⟨k, hkV⟩
  set N := Nat.find hex with hN
  have hN1 : ZZ (N * e) ω ∉ V := Nat.find_spec hex
  have hN2 : ∀ j < N, ZZ (j * e) ω ∈ V := fun j hj => not_not.1 (Nat.find_min hex hj)
  have hNk : N ≤ k := Nat.find_min' hex hkV
  have hN0 : N ≠ 0 := by
    intro h; rw [h] at hN1; simp at hN1; exact hN1 h0
  have hidx : ∀ m, N ≤ m → idx V e ω m = N := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact idx_full V e ω N hN2
    | succ m hm ih =>
      simp only [idx]
      rw [if_neg (fun h => hN1 (h N hm)), ih]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  refine ⟨i, by rw [hidx m (hNk.trans hk), hi], by rw [← Nat.succ_eq_add_one, ← hi]; exact hNk, by rw [← Nat.succ_eq_add_one, ← hi]; exact hN1, hN2 i (by omega)⟩

/-- pathwise description of the discretely stopped path -/
private lemma path_lemma (V K : Set ℂ) (hVK : V ⊆ K) (hK : IsClosed K) (h0V : (0:ℂ) ∈ V) (ω : O2)
    (hc : Continuous fun t => ZZ t ω) (h0 : ZZ 0 ω = 0) (τ : ℝ≥0) (hτ : ZZ τ ω ∉ K) (δ : ℝ) (hδ : 0 < δ) (σ : ℝ≥0) (hσ : ∀ t ≤ σ, ZZ t ω ∈ V) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℝ≥0, ∃ v ∈ V, ZZ (idx V (ee n) ω ((n+1)^3) * ee n) ω = ZZ t ω ∧ σ < t ∧ (t:ℝ) ≤ τ + δ ∧ ZZ t ω ∉ V ∧ ‖ZZ t ω - v‖ < δ := by
  -- a neighbourhood of τ outside K
  have hnb : ∀ᶠ t in 𝓝 τ, ZZ t ω ∉ K := (hc.tendsto τ).eventually (hK.isOpen_compl.mem_nhds hτ)
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hnb
  -- uniform continuity on a compact interval
  have huc := (isCompact_Icc (a := (0:ℝ≥0)) (b := τ + 1)).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨κ, hκ, hκs⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  have hsmall : ∀ᶠ n : ℕ in atTop, (ee n : ℝ) < min (min η κ) (min δ 1) := ee_tendsto.eventually (gt_mem_nhds (by positivity))
  have hbig : ∀ᶠ n : ℕ in atTop, (τ:ℝ) + 1 ≤ (n:ℝ) + 1 := by
    obtain ⟨T, hT⟩ := exists_nat_ge (τ:ℝ)
    filter_upwards [eventually_ge_atTop T] with n hn
    have : (T:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [hsmall, hbig] with n hn hn2
  have hen : (0:ℝ) < ee n := ee_pos n
  have hn' := lt_min_iff.1 hn
  have ha := lt_min_iff.1 hn'.1
  have hb := lt_min_iff.1 hn'.2
  set k : ℕ := ⌈(τ:ℝ) / ee n⌉₊ with hk
  have hk1 : (τ:ℝ) ≤ k * ee n := by have := Nat.le_ceil ((τ:ℝ) / ee n); rwa [div_le_iff₀ hen] at this
  have hk2 : (k:ℝ) * ee n < τ + ee n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (τ:ℝ) / ee n by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hen] at this
    linarith
  have hkK : ZZ (k * ee n) ω ∉ K := by
    apply hηs
    rw [NNReal.dist_eq]; push_cast
    rw [abs_of_nonneg (by linarith)]; linarith
  have hkm : k ≤ (n+1)^3 := by
    have h3 : (n+1:ℝ)^3 * ee n = n + 1 := by unfold ee; push_cast; field_simp
    have : (k:ℝ) * ee n ≤ (n+1:ℝ)^3 * ee n := by rw [h3]; linarith
    have := le_of_mul_le_mul_right this hen
    exact_mod_cast this
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := idx_spec V (ee n) ω ((n+1)^3) k hkm (fun h => hkK (hVK h)) (by rw [h0]; exact h0V)
  have hik : ((i+1:ℕ):ℝ) * ee n ≤ k * ee n := by
    have : ((i+1:ℕ):ℝ) ≤ k := by exact_mod_cast hi2
    gcongr
  refine ⟨((i+1:ℕ):ℝ≥0) * ee n, ZZ (i * ee n) ω, hi4, by rw [hi1], ?_, ?_, hi3, ?_⟩
  · by_contra hcon
    exact hi3 (hσ _ (not_lt.1 hcon))
  · push_cast at hik ⊢; linarith
  · rw [← dist_eq_norm]
    push_cast at hik
    apply hκs
    · refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    · refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe]; push_cast; nlinarith
    · rw [NNReal.dist_eq]; push_cast
      have : ((i:ℝ)+1) * ee n - i * ee n = ee n := by ring
      rw [this, abs_of_pos hen]; exact ha.2

/-- the law of the real part at the exit time is the limit of the laws of `Re f` on circles -/
private lemma exit_limit (U : Set ℂ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) (hf0 : f 0 = 0)
    (hU : f '' ball 0 1 = U) (hUo : IsOpen U) (T : O2 → ℝ≥0) (hT : ∀ᵐ ω ∂P2, ZZ (T ω) ω ∉ U ∧ ∀ t < T ω, ZZ t ω ∈ U)
    (X : O2 → ℝ) (hX : ∀ᵐ ω ∂P2, X ω = (ZZ (T ω) ω).re) (hXm : Measurable X)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (Mφ : ℝ) (hMφ : ∀ x, |φ x| ≤ Mφ) (ρ : ℕ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j < 1) (hρ : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun j => ∫ θ in (0:ℝ)..(2 * Real.pi), φ (f (ρ j * Complex.exp (θ * Complex.I))).re) atTop (𝓝 (2 * Real.pi * ∫ ω, φ (X ω) ∂P2)) := by
  have hpi := Real.pi_pos
  have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
  choose h M δ hhm hhM hδ hmv hbd hval using fun j : ℕ => hfun f hf hinj hf0 φ hφ (ρ j) (hρ0 j) (hρ1 j) (1 / ((j:ℝ) + 1)) (by positivity)
  set V : ℕ → Set ℂ := fun j => f '' ball 0 (ρ j) with hV
  set K : ℕ → Set ℂ := fun j => f '' closedBall 0 (ρ j) with hK
  have hopen : ∀ j, IsOpen (V j) := by
    intro j
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ∈ ball (0:ℂ) 1 := ball_subset_ball (hρ1 j).le hz
    have hsd : HasStrictDerivAt f (deriv f z) z := (hf.analyticAt (isOpen_ball.mem_nhds hz1)).hasStrictDerivAt
    rw [← hsd.map_nhds_eq (deriv_ne f hf hinj z hz1)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have hVK : ∀ j, V j ⊆ K j := fun j => image_mono ball_subset_closedBall
  have hKc : ∀ j, IsClosed (K j) := fun j => ((isCompact_closedBall _ _).image_of_continuousOn (hf.continuousOn.mono (closedBall_subset_ball (hρ1 j)))).isClosed
  have hKU : ∀ j, K j ⊆ U := fun j => by rw [← hU]; exact image_mono (closedBall_subset_ball (hρ1 j))
  have h0V : ∀ j, (0:ℂ) ∈ V j := fun j => ⟨0, mem_ball_self (hρ0 j), hf0⟩
  set Y : ℕ → ℕ → O2 → ℂ := fun j n ω => ZZ (idx (V j) (ee n) ω ((n+1)^3) * ee n) ω with hY
  have hYm : ∀ j n, Measurable (Y j n) := fun j n => idx_meas (V j) (hopen j).measurableSet (ee n) _
  have hmart : ∀ j, Tendsto (fun n => ∫ ω, h j (Y j n ω) ∂P2) atTop (𝓝 (h j 0)) := fun j =>
    mart_bound (V j) (hopen j).measurableSet (h j) (hhm j) (M j) (hhM j) (δ j) (hδ j) (hmv j)
  -- the pathwise error
  set E : ℕ → ℕ → O2 → ℝ≥0∞ := fun j n ω => ENNReal.ofReal |h j (Y j n ω) - φ (X ω)| with hE
  have hEm : ∀ j n, Measurable (E j n) := by
    intro j n
    have h1 : Measurable (fun ω => h j (Y j n ω)) := (hhm j).comp (hYm j n)
    have h2 : Measurable (fun ω => φ (X ω)) := hφ.measurable.comp hXm
    exact (continuous_abs.measurable.comp (h1.sub h2)).ennreal_ofReal
  have hb2 : ∀ᵐ ω ∂P2, ∀ j, ∀ᶠ n in atTop, |h j (Y j n ω) - φ (X ω)| ≤ 1 + 2 * Mφ := by
    filter_upwards [ZZ_good, hT] with ω h1 h2 j
    have hp := path_lemma (V j) (K j) (hVK j) (hKc j) (h0V j) ω h1.1 h1.2 (T ω) (fun h => h2.1 (hKU j h)) (δ j) (hδ j) 0 (fun t ht => by
      rw [nonpos_iff_eq_zero.1 ht, h1.2]; exact h0V j)
    filter_upwards [hp] with n hn
    obtain ⟨t, v, hv, e1, e2, e3, e4, e5⟩ := hn
    have a1 := hbd j (ZZ t ω) e4 v hv e5
    have a3 : 1 / ((j:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    simp only [hY]
    rw [e1]
    have := abs_sub_le (h j (ZZ t ω)) (φ (ZZ t ω).re) (φ (X ω))
    have a4 := abs_sub (φ (ZZ t ω).re) (φ (X ω))
    linarith [hMφ (ZZ t ω).re, hMφ (X ω)]
  have hpath : ∀ᵐ ω ∂P2, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ᶠ n in atTop, |h j (Y j n ω) - φ (X ω)| ≤ η := by
    filter_upwards [ZZ_good, hT, hX] with ω h1 h2 h3 η hη
    have hcφ : Tendsto (fun t => φ (ZZ t ω).re) (𝓝 (T ω)) (𝓝 (φ (X ω))) := by
      rw [h3]; exact ((hφ.comp (Complex.continuous_re.comp h1.1)).tendsto (T ω))
    obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff.1 (hcφ.eventually (Metric.ball_mem_nhds _ (half_pos hη)))
    -- the path before the exit time is inside V j for j large
    set σ : ℝ≥0 := T ω - Real.toNNReal (κ/2) with hσ
    have hT0 : 0 < T ω := by
      rcases eq_or_lt_of_le (zero_le (a := T ω)) with h | h
      · exfalso; apply h2.1; rw [← h, h1.2, ← hU]; exact ⟨0, mem_ball_self one_pos, hf0⟩
      · exact h
    have hσT : σ < T ω := tsub_lt_self hT0 (by simpa using hκ)
    have hcomp : IsCompact ((fun t => ZZ t ω) '' Icc 0 σ) := isCompact_Icc.image h1.1
    have hcov : ∀ᶠ j in atTop, ∀ t ≤ σ, ZZ t ω ∈ V j := by
      set g := Function.invFunOn f (ball 0 1) with hg
      -- compactness through an increasing union
      have hsub : (fun t => ZZ t ω) '' Icc 0 σ ⊆ ⋃ j, V j := by
        rintro _ ⟨t, ht, rfl⟩
        have : ZZ t ω ∈ U := h2.2 t (ht.2.trans_lt hσT)
        rw [← hU] at this
        obtain ⟨z, hz, hzt⟩ := this
        obtain ⟨j, hj⟩ := (hρ.eventually (lt_mem_nhds (mem_ball_zero_iff.1 hz))).exists
        exact mem_iUnion.2 ⟨j, z, mem_ball_zero_iff.2 hj, hzt⟩
      obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover V hopen hsub
      have hev : ∀ᶠ j in atTop, ∀ i ∈ F, ρ i < ρ j := by
        rw [Filter.eventually_all_finset]
        exact fun i _ => hρ.eventually (lt_mem_nhds (hρ1 i))
      filter_upwards [hev] with j hj t ht
      obtain ⟨i, hi, hit⟩ := mem_iUnion₂.1 (hF ⟨t, ⟨zero_le, ht⟩, rfl⟩)
      exact image_mono (ball_subset_ball (hj i hi).le) hit
    have hsm : ∀ᶠ j : ℕ in atTop, 1 / ((j:ℝ) + 1) < η / 2 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hcov, hsm] with j hj hj2
    have hp := path_lemma (V j) (K j) (hVK j) (hKc j) (h0V j) ω h1.1 h1.2 (T ω) (fun h => h2.1 (hKU j h)) (min (δ j) (κ/2)) (lt_min (hδ j) (half_pos hκ)) σ hj
    filter_upwards [hp] with n hn
    obtain ⟨t, v, hv, e1, e2, e3, e4, e5⟩ := hn
    have a1 := hbd j (ZZ t ω) e4 v hv (e5.trans_le (min_le_left _ _))
    have a2 : |φ (ZZ t ω).re - φ (X ω)| < η / 2 := by
      have := hκs (y := t) (by
        rw [NNReal.dist_eq, abs_lt]
        have e6 := min_le_right (δ j) (κ/2)
        have e7 : (T ω : ℝ) - κ/2 ≤ σ := by
          rw [hσ, NNReal.sub_def, Real.coe_toNNReal']
          refine le_trans ?_ (le_max_left _ _)
          rw [Real.coe_toNNReal _ (by positivity)]
        have e8 : (σ:ℝ) < t := e2
        constructor <;> linarith)
      rwa [Real.dist_eq] at this
    simp only [hY]
    rw [e1]
    have := abs_sub_le (h j (ZZ t ω)) (φ (ZZ t ω).re) (φ (X ω))
    linarith
  -- integrate
  have hlims : ∀ j, ENNReal.ofReal |h j 0 - ∫ ω, φ (X ω) ∂P2| ≤ ∫⁻ ω, limsup (fun n => E j n ω) atTop ∂P2 := by
    intro j
    have hi1 : ∀ n, Integrable (fun ω => h j (Y j n ω)) P2 := fun n => Integrable.of_bound ((hhm j).comp (hYm j n)).aestronglyMeasurable (M j) (Eventually.of_forall fun ω => hhM j _)
    have hi2 : Integrable (fun ω => φ (X ω)) P2 := Integrable.of_bound (hφ.measurable.comp hXm).aestronglyMeasurable Mφ (Eventually.of_forall fun ω => hMφ _)
    have h1 : Tendsto (fun n => ENNReal.ofReal |∫ ω, h j (Y j n ω) ∂P2 - ∫ ω, φ (X ω) ∂P2|) atTop (𝓝 (ENNReal.ofReal |h j 0 - ∫ ω, φ (X ω) ∂P2|)) :=
      ENNReal.tendsto_ofReal ((hmart j).sub_const _).abs
    rw [← h1.limsup_eq]
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)) (limsup_lintegral_le (fun _ => ENNReal.ofReal (M j + Mφ)) (hEm j) (fun n => Eventually.of_forall fun ω => ?_) (by simp))
    · change ENNReal.ofReal |∫ ω, h j (Y j n ω) ∂P2 - ∫ ω, φ (X ω) ∂P2| ≤ _
      rw [← integral_sub (hi1 n) hi2]
      refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans ?_
      exact (ofReal_integral_eq_lintegral_ofReal ((hi1 n).sub hi2).abs (Eventually.of_forall fun ω => abs_nonneg _)).le
    · apply ENNReal.ofReal_le_ofReal
      exact (abs_sub _ _).trans (add_le_add (hhM j _) (hMφ _))
  have hzero : Tendsto (fun j => ∫⁻ ω, limsup (fun n => E j n ω) atTop ∂P2) atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := P2) (F := fun j ω => limsup (fun n => E j n ω) atTop) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (1 + 2 * Mφ)) (fun j => Measurable.limsup (hEm j)) (fun j => ?_) (by simp) ?_
    · simpa using hdom
    · filter_upwards [hb2] with ω hω
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hω j] with n hn
      exact ENNReal.ofReal_le_ofReal hn
    · filter_upwards [hpath] with ω hω
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases eq_or_ne ε ∞ with hinf | hinf
      · exact Eventually.of_forall fun j => by rw [hinf]; exact le_top
      · have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf
        filter_upwards [hω _ hε'] with j hj
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hj] with n hn
        exact (ENNReal.ofReal_le_ofReal hn).trans (by rw [ENNReal.ofReal_toReal hinf])
  have hh0 : Tendsto (fun j => h j 0) atTop (𝓝 (∫ ω, φ (X ω) ∂P2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun j => zero_le) hlims
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h2.congr fun j => ?_
    simp [Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hh1 := (hh0.const_mul (2 * Real.pi))
  have hdiff : Tendsto (fun j => (∫ θ in (0:ℝ)..(2 * Real.pi), φ (f (ρ j * Complex.exp (θ * Complex.I))).re) - 2 * Real.pi * h j 0) atTop (𝓝 0) := by
    have hs : Tendsto (fun j : ℕ => 2 * Real.pi * (1 / ((j:ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * Real.pi)
    refine squeeze_zero_norm (fun j => ?_) hs
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hval j
  simpa using hdiff.add hh1

private lemma brown_comp {O : Type} [MeasurableSpace O] (Q : Measure O) [IsProbabilityMeasure Q] (p : O → Om) (hp : MeasurePreserving p Q P0) :
    IsBrownianReal (fun t ω => BB t (p ω)) Q where
  hasLaw I := by
    have h := BB_brownian.toIsPreBrownianReal.hasLaw I
    refine ⟨?_, ?_⟩
    · exact (measurable_pi_lambda _ fun i => (BB_meas _).comp hp.measurable).aemeasurable
    · have hm : Measurable (fun ω : Om => I.restrict fun x => BB x ω) := measurable_pi_lambda _ fun i => BB_meas _
      rw [← h.map_eq, ← hp.map_eq, Measure.map_map hm hp.measurable]
      rfl
  cont := hp.quasiMeasurePreserving.ae BB_brownian.cont

private lemma cdf_tendsto (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ φ : ℝ → ℝ, Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) → Tendsto (fun j => ∫ x, φ x ∂(ν j)) atTop (𝓝 (∫ x, φ x ∂μ))) (s : ℝ) (hs : μ {s} = 0) :
    Tendsto (fun j => tt (ν j) s) atTop (𝓝 (tt μ s)) := by
  let νs : ℕ → ProbabilityMeasure ℝ := fun j => ⟨ν j, inferInstance⟩
  let μs : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hw : Tendsto νs atTop (𝓝 μs) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_
    intro φ
    exact h φ φ.continuous ⟨‖φ‖, fun x => φ.norm_coe_le_norm x⟩
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw (E := Iic s) (by
    rw [frontier_Iic]; exact hs)
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ (Iic s))).comp h1
  unfold tt
  simp_rw [cdf_eq_real]
  exact (h2.const_sub 1).const_mul Real.pi

private lemma HH_tendsto (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ s, μ {s} = 0 → Tendsto (fun j => tt (ν j) s) atTop (𝓝 (tt μ s))) (R : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun j => HH R (ν j) z) atTop (𝓝 (HH R μ z)) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
  have hatoms : {s : ℝ | μ {s} ≠ 0}.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun s : ℝ => ({s} : Set ℝ)) (fun s => measurableSet_singleton s) (fun a b hab => by simpa [Function.onFun] using hab)
    exact this.mono fun s hs => pos_iff_ne_zero.2 hs
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (-R) R)), Tendsto (fun j => tt (ν j) s) atTop (𝓝 (tt μ s)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (hatoms.measure_zero volume)] with s hs
    exact h s (by by_contra hcon; exact hs hcon)
  have hcont : Continuous fun x : ℝ => (1 - z * Complex.exp (-(x : ℂ) * Complex.I))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => ker_ne z hz x
  have key : ∀ (c : ℝ → ℝ), Continuous c → Tendsto (fun j => Fs (volume.restrict (Icc (-R) R)) (fun s => c (tt (ν j) s)) z) atTop (𝓝 (Fs (volume.restrict (Icc (-R) R)) (fun s => c (tt μ s)) z)) := by
    intro c hc
    unfold Fs
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 - ‖z‖)⁻¹) (fun j => ?_) (integrable_const _) (fun j => Eventually.of_forall fun s => ker_bound z hz _) ?_
    · exact (ker_meas (fun s => c (tt (ν j) s)) (hc.measurable.comp (tt_meas _)) z).aestronglyMeasurable
    · filter_upwards [hae] with s hs
      exact ((hcont.comp hc).tendsto _).comp hs
  exact (key (fun x => -x) continuous_neg).sub (key (fun x => x) continuous_id)

private lemma final_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 < R) (hμ : μ (Icc (-R) R)ᶜ = 0) (A : ℝ≥0∞) (hA : A < ∞)
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 → ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖HH R μ (r * Complex.exp (θ * Complex.I))‖ ≤ A) :
    hardyPerimeter (grossMap μ) < ⊤ := by
  have hpi := Real.pi_pos
  set C : ℝ := 2 / Real.pi * (2 * R) * 2 with hC
  refine lt_of_le_of_lt (b := A + ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal C) ?_ (ENNReal.add_lt_top.2 ⟨hA, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  unfold hardyPerimeter
  refine iSup₂_le fun r hr => ?_
  have hzn : ∀ θ : ℝ, ‖(r * Complex.exp (θ * Complex.I) : ℂ)‖ = r := fun θ => norm_z r θ hr.1
  rcases le_or_gt r (1/2) with h1 | h1
  · refine le_trans ?_ le_add_self
    calc _ ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal C := by
          refine lintegral_mono fun θ => ?_
          rw [← ofReal_norm_eq_enorm]
          apply ENNReal.ofReal_le_ofReal
          refine (gross_deriv μ R hR hμ _ (by rw [hzn]; exact hr.2)).2.trans ?_
          rw [hzn, hC]
          gcongr
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      _ = _ := by simp [mul_comm]
  · refine le_trans ?_ (le_trans (h r hr.1 hr.2) le_self_add)
    refine lintegral_mono fun θ => ?_
    rw [← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    have h2 := congrArg norm (gross_deriv μ R hR hμ (r * Complex.exp (θ * Complex.I)) (by rw [hzn]; exact hr.2)).1
    rw [norm_mul, hzn, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hpi.le] at h2
    have h3 : 1 / Real.pi * ‖HH R μ (r * Complex.exp (θ * Complex.I))‖ ≤ 1 / 2 * ‖HH R μ (r * Complex.exp (θ * Complex.I))‖ := by
      gcongr; exact Real.two_le_pi
    nlinarith [norm_nonneg (deriv (grossMap μ) (r * Complex.exp (θ * Complex.I)))]

/-- Affirmative answer to the question. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23461.main := by
  intro μ _ hcen hnd hbdd hm
  have hpi := Real.pi_pos
  obtain ⟨R0, hR0⟩ := hbdd
  set R : ℝ := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hμR : μ (Icc (-R) R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _))) hR0
  unfold minConformalPerimeter at hm
  obtain ⟨U, hm⟩ := iInf_lt_iff.1 hm
  obtain ⟨hU, hm⟩ := iInf_lt_iff.1 hm
  unfold conformalPerimeter at hm
  obtain ⟨f, hm⟩ := iInf_lt_iff.1 hm
  obtain ⟨hfn, hm⟩ := iInf_lt_iff.1 hm
  obtain ⟨hf, hinj, hfU, hf0, -, -⟩ := hfn
  obtain ⟨hUo, -, -, -, h0U, hBM⟩ := hU
  -- the constructed planar Brownian motion
  have hB := hBM O2 P2 (fun t ω => BB t ω.1) (fun t ω => BB t ω.2)
    (brown_comp P2 Prod.fst measurePreserving_fst) (brown_comp P2 Prod.snd measurePreserving_snd)
    (indepFun_prod (X := fun ω t => BB t ω) (Y := fun ω t => BB t ω) (measurable_pi_lambda _ BB_meas) (measurable_pi_lambda _ BB_meas))
  obtain ⟨hexit, hlaw⟩ := hB
  set T : O2 → ℝ≥0 := exitTime (fun t ω => (BB t ω.1 : ℂ) + (BB t ω.2 : ℂ) * Complex.I) U with hTdef
  set X : O2 → ℝ := fun ω => BB (T ω) ω.1 with hXdef
  have hXae : AEMeasurable X P2 := by
    by_contra hcon
    rw [Measure.map_of_not_aemeasurable hcon] at hlaw
    exact IsProbabilityMeasure.ne_zero μ hlaw.symm
  have hT : ∀ᵐ ω ∂P2, ZZ (T ω) ω ∉ U ∧ ∀ t < T ω, ZZ t ω ∈ U := by
    filter_upwards [ZZ_good, hexit] with ω h1 h2
    have hcl : IsClosed {t : ℝ≥0 | ZZ t ω ∉ U} := hUo.isClosed_compl.preimage h1.1
    refine ⟨hcl.csInf_mem h2 (OrderBot.bddBelow _), fun t ht => ?_⟩
    by_contra hcon
    exact absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t : ℝ≥0 | ZZ t ω ∉ U} from hcon)) (not_le.2 ht)
  have hX' : ∀ᵐ ω ∂P2, hXae.mk X ω = (ZZ (T ω) ω).re := by
    filter_upwards [hXae.ae_eq_mk] with ω h
    rw [← h]; simp [ZZ, hXdef]
  have hlaw' : P2.map (hXae.mk X) = μ := by rw [← hlaw]; exact (Measure.map_congr hXae.ae_eq_mk).symm
  -- radii
  set ρ : ℕ → ℝ := fun j => 1 - 1 / ((j:ℝ) + 2) with hρdef
  have hρ2 : ∀ j : ℕ, 1 / ((j:ℝ) + 2) ≤ 1/2 := fun j => by
    apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hρ0 : ∀ j, 0 < ρ j := fun j => by have := hρ2 j; simp only [hρdef]; linarith
  have hρ1 : ∀ j, ρ j < 1 := fun j => by
    have : 0 < 1 / ((j:ℝ) + 2) := by positivity
    simp only [hρdef]; linarith
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => 1 / ((j:ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat (f := fun j : ℕ => 1 / ((j:ℝ) + 1)) 1).2 tendsto_one_div_add_atTop_nhds_zero_nat
      refine this.congr fun j => ?_
      push_cast; congr 1; ring
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    exact h2
  -- smooth approximations
  set fj : ℕ → ℂ → ℂ := fun j z => f (ρ j * z) with hfj
  have hRj : ∀ j, 1 < 1 / ρ j := fun j => by rw [lt_div_iff₀ (hρ0 j)]; linarith [hρ1 j]
  have hmaps : ∀ j, ∀ z ∈ ball (0:ℂ) (1 / ρ j), (ρ j * z : ℂ) ∈ ball (0:ℂ) 1 := by
    intro j z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 j).le]
    rw [lt_div_iff₀ (hρ0 j)] at hz; linarith
  have hfjd : ∀ j, DifferentiableOn ℂ (fj j) (ball 0 (1 / ρ j)) := fun j => hf.comp (by fun_prop) (hmaps j)
  have hfjder : ∀ j, ∀ z ∈ ball (0:ℂ) (1 / ρ j), deriv (fj j) z = ρ j * deriv f (ρ j * z) := by
    intro j z hz
    have h1 : HasDerivAt f (deriv f (ρ j * z)) (ρ j * z) := (hf.differentiableAt (isOpen_ball.mem_nhds (hmaps j z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (ρ j * z : ℂ)) (ρ j) z := by simpa using (hasDerivAt_id z).const_mul (ρ j : ℂ)
    exact (h1.comp z h2).deriv.trans (mul_comm _ _)
  have hfj0 : ∀ j, ∀ z ∈ ball (0:ℂ) (1 / ρ j), deriv (fj j) z ≠ 0 := by
    intro j z hz
    rw [hfjder j z hz]
    exact mul_ne_zero (by exact_mod_cast (hρ0 j).ne') (deriv_ne f hf hinj _ (hmaps j z hz))
  have hcirc : ∀ j, ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ ball (0:ℂ) (1 / ρ j) := fun j θ => by
    rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hRj j
  have hPP : ∀ j, PP (fj j) ≤ hardyPerimeter f := by
    intro j
    unfold PP hardyPerimeter
    refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0:ℝ) 1) => ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ₑ) (ρ j) ⟨(hρ0 j).le, hρ1 j⟩)
    refine lintegral_mono fun θ => ?_
    rw [hfjder j _ (hcirc j θ), ← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 j).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 j).le
  set u : ℕ → ℝ → ℝ := fun j θ => (fj j (Complex.exp (θ * Complex.I))).re with hu
  have huc : ∀ j, Continuous (u j) := fun j => Complex.continuous_re.comp ((hfjd j).continuousOn.comp_continuous (by fun_prop) (hcirc j))
  have h2pi : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simpa using hpi
  set ν : ℕ → Measure ℝ := fun j => (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume.restrict (Icc 0 (2 * Real.pi))).map (u j) with hν
  have hνE : ∀ j E, MeasurableSet E → ENNReal.ofReal (2 * Real.pi) * ν j E = volume (u j ⁻¹' E ∩ Icc 0 (2 * Real.pi)) := by
    intro j E hE
    simp only [hν, Measure.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel h2pi ENNReal.ofReal_ne_top, one_mul, Measure.map_apply (huc j).measurable hE, Measure.restrict_apply ((huc j).measurable hE)]
  haveI hνp : ∀ j, IsProbabilityMeasure (ν j) := fun j => ⟨by
    simp only [hν, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (huc j).measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.inv_mul_cancel h2pi ENNReal.ofReal_ne_top]⟩
  have hfull : ∀ j, ∀ r : ℝ, 0 ≤ r → r < 1 → ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖HH R (ν j) (r * Complex.exp (θ * Complex.I))‖ ≤ 4 * (CC * hardyPerimeter f) := by
    intro j r h0 h1
    refine (full_lemma (fj j) (1 / ρ j) (hRj j) (hfjd j) (hfj0 j) (ν j) (hνE j) R r h0 h1).trans ?_
    gcongr; exact hPP j
  -- weak convergence
  have hweak : ∀ φ : ℝ → ℝ, Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) → Tendsto (fun j => ∫ x, φ x ∂(ν j)) atTop (𝓝 (∫ x, φ x ∂μ)) := by
    rintro φ hφ ⟨M, hM⟩
    have h1 := exit_limit U f hf hinj hf0 hfU hUo T hT (hXae.mk X) hX' hXae.measurable_mk φ hφ M hM ρ hρ0 hρ1 hρ
    have h2 : ∫ ω, φ (hXae.mk X ω) ∂P2 = ∫ x, φ x ∂μ := by
      rw [← hlaw', integral_map hXae.measurable_mk.aemeasurable hφ.aestronglyMeasurable]
    rw [h2] at h1
    have h3 := h1.const_mul (2 * Real.pi)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h3
    refine h3.congr fun j => ?_
    simp only [hν]
    rw [integral_smul_measure, integral_map (huc j).measurable.aemeasurable hφ.aestronglyMeasurable, intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hHH := fun z hz => HH_tendsto ν μ (fun s hs => cdf_tendsto ν μ hweak s hs) R z hz
  refine final_bound μ R hR hμR (4 * (CC * hardyPerimeter f)) (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top CC_lt hm)) fun r h0 h1 => ?_
  have hzn : ∀ θ : ℝ, ‖(r * Complex.exp (θ * Complex.I) : ℂ)‖ < 1 := fun θ => by rw [norm_z r θ h0]; exact h1
  haveI : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp⟩
  calc _ = ∫⁻ θ in Ioc 0 (2 * Real.pi), liminf (fun j => ENNReal.ofReal ‖HH R (ν j) (r * Complex.exp (θ * Complex.I))‖) atTop := by
        refine lintegral_congr fun θ => ?_
        exact ((ENNReal.tendsto_ofReal (hHH _ (hzn θ)).norm).liminf_eq).symm
    _ ≤ liminf (fun j => ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖HH R (ν j) (r * Complex.exp (θ * Complex.I))‖) atTop := by
        refine lintegral_liminf_le fun j => ?_
        exact (((Fs_cont _ _ (tt_meas (ν j)).neg r h0 h1).sub (Fs_cont _ _ (tt_meas (ν j)) r h0 h1)).norm.measurable).ennreal_ofReal
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨j, hj⟩ := hb.exists
        exact hj.trans (hfull j r h0 h1)
