import OMAStatements.S_mo_27334

-- Problem: mo-27334
-- Credit: @deepqntm

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution
open OMA.S_mo_27334

namespace WeakLimitOfAverages

private noncomputable def pairing (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x, g x * f (x + s)

private noncomputable def averaged (f g : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ x, g x * ((1 / (2 * h)) * ∫ t in (x - h)..(x + h), f t)

private theorem pairing_eq_convolution (f g : ℝ → ℝ) :
    pairing f g = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => g (-x)) := by
  funext s
  rw [pairing, convolution_mul, ← integral_add_right_eq_self
    (fun t => f t * g (-(s - t))) s]
  congr 1
  funext x
  rw [show -(s - (x + s)) = x by ring, mul_comm]

private theorem pairing_deriv {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (s : ℝ) :
    HasDerivAt (pairing f g) (-pairing f (deriv g) s) s := by
  have hc' : HasCompactSupport (fun x : ℝ => g (-x)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  have hg' : ContDiff ℝ 1 (fun x : ℝ => g (-x)) := hg.comp (contDiff_id.neg)
  have hderiv (x : ℝ) : deriv (fun x : ℝ => g (-x)) x = -deriv g (-x) := by
    simpa [Function.comp_def] using (((hg.differentiable one_ne_zero (-x)).hasDerivAt).comp x
      (hasDerivAt_neg x)).deriv
  rw [pairing_eq_convolution f g, pairing_eq_convolution f (deriv g)]
  have hcderiv := HasCompactSupport.hasDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hf hc' hg' s
  have he : (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] deriv (fun x => g (-x))) s =
      -(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => deriv g (-x))) s := by
    simp only [convolution_mul, hderiv, mul_neg, integral_neg]
  rwa [he] at hcderiv

private theorem continuous_pairing {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) : Continuous (pairing f g) := by
  rw [pairing_eq_convolution]
  have hc' : HasCompactSupport (fun x : ℝ => g (-x)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  exact hc'.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hg.comp continuous_neg)

/-- Fubini for the translates tested on a compact support. The restriction
of the translation parameter to a bounded interval allows a compact cutoff of f. -/
private theorem integral_pairing {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, pairing f g s) = ∫ x, g x * ∫ t in (x + a)..(x + b), f t := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  let B := R + max |a| |b|
  let K := Icc (-B) B
  let fK := K.indicator f
  have hfK : Integrable fK :=
    (hf.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hgI : Integrable g := hg.integrable_of_hasCompactSupport hc
  have change_integrand :
      ∀ p : ℝ × ℝ, p.1 ∈ uIoc a b → g p.2 * fK (p.2 + p.1) = g p.2 * f (p.2 + p.1) := by
    intro ⟨s, x⟩ hs
    by_cases h : g x = 0
    · simp [h]
    have hx : |x| ≤ R := by
      simpa [Real.dist_eq] using hR (subset_tsupport g h)
    rw [uIoc_of_le hab] at hs
    have hs' : |s| ≤ max |a| |b| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : -max |a| |b| ≤ a := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
        exact this.trans hs.1.le
      · exact hs.2.trans ((le_abs_self _).trans (le_max_right _ _))
    have hxK : x + s ∈ K := abs_le.mp ((abs_add_le x s).trans (add_le_add hx hs'))
    simp only [fK, indicator_of_mem hxK]
  have hfull : Integrable (fun p : ℝ × ℝ => g p.2 * fK (p.2 + p.1))
      ((volume : Measure ℝ).prod volume) := by
    have hp := (measurePreserving_prod_add_swap_right (volume : Measure ℝ) volume)
      |>.integrable_comp_of_integrable (hgI.mul_prod hfK)
    change Integrable (fun z : ℝ × ℝ => g z.2 * fK (z.1 + z.2)) (volume.prod volume) at hp
    simpa only [add_comm] using hp
  have hsum : Integrable (Function.uncurry (fun s x : ℝ => g x * f (x + s)))
      ((volume.restrict (uIoc a b)).prod volume) := by
    have hrestrict : ((volume.restrict (uIoc a b)).prod volume : Measure (ℝ × ℝ)) =
        ((volume : Measure ℝ).prod volume).restrict (uIoc a b ×ˢ (univ : Set ℝ)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hrestrict]
    exact (hfull.mono_measure Measure.restrict_le_self).congr (by
      filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)] with p hp
      exact change_integrand p hp.1)
  simp only [pairing]
  rw [intervalIntegral_integral_swap hsum]
  congr 1
  funext x
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_left]

private theorem integral_pairing_centered {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) {a b : ℝ} (hab : a < b) :
    (∫ s in a..b, pairing f g s) =
      (b - a) * averaged f (fun t => g (t - (a + b) / 2)) ((b - a) / 2) := by
  let c := (a + b) / 2
  let h := (b - a) / 2
  change _ = (b - a) * averaged f (fun t => g (t - c)) h
  rw [integral_pairing hf hg hc hab.le, averaged, ← integral_const_mul,
    ← integral_add_right_eq_self (fun t => (b - a) *
      (g (t - c) * ((1 / (2 * h)) * ∫ u in (t - h)..(t + h), f u))) c]
  congr 1
  funext x
  have hc₁ : x + c - h = x + a := by dsimp [c, h]; ring
  have hc₂ : x + c + h = x + b := by dsimp [c, h]; ring
  rw [add_sub_cancel_right, hc₁, hc₂]
  have hh : 2 * h = b - a := by dsimp [h]; ring
  rw [hh]
  field_simp [sub_ne_zero.mpr hab.ne']

private theorem pairing_difference {f g : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hg : IsTest g) {s : ℝ} (hs : 0 < s) :
    pairing f g s - pairing f g 0 =
      -s * averaged f (fun t => deriv g (t - s / 2)) (s / 2) := by
  have hd : Continuous (deriv g) := hg.1.continuous_deriv (by simp)
  have hc : HasCompactSupport (deriv g) := hg.2.deriv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := pairing f g) (f' := fun t => -pairing f (deriv g) t) (a := 0) (b := s)
    (fun t _ => pairing_deriv hf (hg.1.of_le (by simp)) hg.2 t)
    ((continuous_pairing hf hd hc).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, integral_pairing_centered hf hd hc hs] at hftc
  simpa only [zero_add, sub_zero, neg_mul] using hftc.symm

private theorem test_translate {g : ℝ → ℝ} (hg : IsTest g) (c : ℝ) :
    IsTest (fun x => g (x - c)) :=
  ⟨hg.1.comp (contDiff_id.sub contDiff_const),
    by simpa [Function.comp_def, sub_eq_add_neg] using
      hg.2.comp_homeomorph (Homeomorph.addRight (-c))⟩

private theorem test_deriv {g : ℝ → ℝ} (hg : IsTest g) : IsTest (deriv g) := by
  have hd : ContDiff ℝ (∞ + 1) g := by simpa using hg.1
  exact ⟨hd.deriv', hg.2.deriv⟩

/-- Baire category upgrades the pointwise eventual bounds to one bound on an interval. -/
private theorem bounded_on_interval (P : ℝ → ℝ → ℝ) (l₀ d : ℝ) (hd : 0 < d)
    (hP : ∀ l, Continuous (P l))
    (hlim : ∀ s ∈ Ioo 0 d, ∃ L, Tendsto (fun l => P l s) (𝓝[≠] l₀) (𝓝 L)) :
    ∃ a b C : ℝ, 0 < a ∧ a < b ∧ b < d ∧
      ∀ᶠ l in 𝓝[≠] l₀, ∀ s ∈ Icc a b, ‖P l s‖ ≤ C := by
  let J := Ioo (0 : ℝ) d
  let : BaireSpace J := isOpen_Ioo.baireSpace
  let : Nonempty J := nonempty_subtype.mpr (nonempty_Ioo.mpr hd)
  let near (n : ℕ) := ball l₀ (1 / ((n : ℝ) + 1)) ∩ ({l₀} : Set ℝ)ᶜ
  let layers (n : ℕ) : Set J :=
    ⋂ (l : ℝ) (_ : l ∈ near n), {s : J | ‖P l s.val‖ ≤ (n : ℝ)}
  have hclosed (n : ℕ) : IsClosed (layers n) :=
    isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (((hP l).comp continuous_subtype_val).norm) continuous_const
  have hcover : ⋃ n, layers n = univ := by
    apply eq_univ_of_forall
    intro s
    obtain ⟨L, hL⟩ := hlim s.val s.property
    have hbound : ∀ᶠ l in 𝓝[≠] l₀, ‖P l s.val‖ ≤ ‖L‖ + 1 :=
      (hL.norm.eventually_lt (tendsto_const_nhds (x := ‖L‖ + 1)) (by linarith)).mono
        fun _ h => h.le
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp hbound
    obtain ⟨n, hn⟩ := exists_nat_gt (max (‖L‖ + 1) (1 / ε))
    have hn' := lt_of_le_of_lt (le_max_right (‖L‖ + 1) (1 / ε)) hn
    have hrad : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hh := (div_lt_iff₀ hε).mp hn'
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith [mul_comm (n : ℝ) ε]
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [layers, mem_iInter, mem_ofPred_eq]
    intro l hl
    have hnear : l ∈ ball l₀ ε ∩ ({l₀} : Set ℝ)ᶜ :=
      ⟨ball_subset_ball hrad hl.1, hl.2⟩
    exact (hb hnear).trans ((le_max_left (‖L‖ + 1) (1 / ε)).trans hn.le)
  obtain ⟨n, s, hs⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hopen : IsOpen (Subtype.val '' interior (layers n) : Set ℝ) :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).isOpenMap _ isOpen_interior
  obtain ⟨a, b, _, haball, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hopen.mem_nhds (mem_image_of_mem Subtype.val hs))
  have hJ : Icc a b ⊆ J := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := hsub ht
    exact z.property
  have hab : a < b := by
    have hi : s.val ∈ interior (Icc a b) := mem_interior_iff_mem_nhds.mpr haball
    rw [interior_Icc] at hi
    exact hi.1.trans hi.2
  refine ⟨a, b, n, (hJ (left_mem_Icc.mpr hab.le)).1, hab,
    (hJ (right_mem_Icc.mpr hab.le)).2, ?_⟩
  have hl : ∀ᶠ l in 𝓝[≠] l₀, l ∈ near n :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity))) self_mem_nhdsWithin
  filter_upwards [hl] with l hln t ht
  obtain ⟨z, hz, rfl⟩ := hsub ht
  have hz' := interior_subset hz
  simp only [layers, mem_iInter, mem_ofPred_eq] at hz'
  exact hz' l hln

end WeakLimitOfAverages

open WeakLimitOfAverages

theorem OMA.solution : type_of% @OMA.S_mo_27334.main := by
  classical
  intro f l₀ hf
  rintro ⟨U, hU, _⟩ g hg
  obtain ⟨d, hd, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  change 0 < d at hd
  have haverage (h : ℝ) (hh : h ∈ Ioo 0 d) (φ : ℝ → ℝ) (hφ : IsTest φ) :
      Tendsto (fun l => averaged (f l) φ h) (𝓝[≠] l₀) (𝓝 (U h φ)) := hsmall hh φ hφ
  let P (l s : ℝ) := pairing (f l) g s - pairing (f l) g 0
  have hcont (l : ℝ) : Continuous (P l) :=
    (continuous_pairing (hf l) hg.1.continuous hg.2).sub continuous_const
  have hlim (s : ℝ) (hs : s ∈ Ioo 0 (2 * d)) :
      ∃ L, Tendsto (fun l => P l s) (𝓝[≠] l₀) (𝓝 L) := by
    let ψ := fun t => deriv g (t - s / 2)
    refine ⟨-s * U (s / 2) ψ, ?_⟩
    have hh : s / 2 ∈ Ioo 0 d := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ((haverage _ hh ψ (test_translate (test_deriv hg) _)).const_mul (-s)).congr ?_
    intro l
    exact (pairing_difference (hf l) hg hs.1).symm
  obtain ⟨a, b, C, ha, hab, hb, hbound⟩ := bounded_on_interval P l₀ (2 * d)
    (by linarith) hcont hlim
  have hinterval : Icc a b ⊆ Ioo 0 (2 * d) :=
    fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  let L (s : ℝ) := if hs : s ∈ Ioo 0 (2 * d) then (hlim s hs).choose else 0
  have hDL : Tendsto (fun l => ∫ s in a..b, P l s) (𝓝[≠] l₀) (𝓝 (∫ s in a..b, L s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun l => (hcont l).aestronglyMeasurable
    · exact hbound.mono fun l hl => ae_of_all _ fun s hs => hl s (by
        rw [uIoc_of_le hab.le] at hs
        exact Ioc_subset_Icc_self hs)
    · exact intervalIntegrable_const
    · apply ae_of_all
      intro s hs
      rw [uIoc_of_le hab.le] at hs
      have h := hinterval (Ioc_subset_Icc_self hs)
      simpa only [L, dif_pos h] using (hlim s h).choose_spec
  let c := (a + b) / 2
  let h := (b - a) / 2
  let ψ := fun t => g (t - c)
  have hh : h ∈ Ioo 0 d := by
    dsimp [h]
    exact ⟨by linarith, by linarith⟩
  have hAL : Tendsto (fun l => ∫ s in a..b, pairing (f l) g s)
      (𝓝[≠] l₀) (𝓝 ((b - a) * U h ψ)) := by
    refine ((haverage h hh ψ (test_translate hg c)).const_mul (b - a)).congr ?_
    intro l
    exact (integral_pairing_centered (hf l) hg.1.continuous hg.2 hab).symm
  refine ⟨((b - a) * U h ψ - ∫ s in a..b, L s) / (b - a), ?_⟩
  refine ((hAL.sub hDL).div_const (b - a)).congr ?_
  intro l
  have hsub : (∫ s in a..b, P l s) =
      (∫ s in a..b, pairing (f l) g s) - (b - a) * pairing (f l) g 0 := by
    unfold P
    rw [intervalIntegral.integral_sub
      ((continuous_pairing (hf l) hg.1.continuous hg.2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  change ((∫ s in a..b, pairing (f l) g s) - (∫ s in a..b, P l s)) / (b - a) = _
  rw [hsub, sub_sub_cancel]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [mul_comm (b - a), mul_div_cancel_right₀ _ hne]
  simp [pairing, mul_comm]
