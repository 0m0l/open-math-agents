import OMAStatements.S_mo_202399

open Filter Function Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace OMA.P_mo_202399

open OMA.S_mo_202399

private lemma centre_mem : centre ∈ halfPlane := by norm_num [centre, halfPlane]

private lemma halfPlane_open : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma analytic_series (x : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n ≠ 0, ‖x n‖ ≤ M) :
    AnalyticOnNhd ℂ (LSeries x) halfPlane := by
  have h : LSeries.abscissaOfAbsConv x ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      fun _ hy ↦ LSeriesSummable_of_bounded_of_one_lt_real hM hy
  intro z hz
  exact LSeries_analyticOnNhd x z (h.trans_lt (EReal.coe_lt_coe_iff.mpr hz))

private lemma product_germ (x : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n ≠ 0, ‖x n‖ ≤ M) {d : ℂ → ℤ} (hd : d centre = 0) :
    HasFPowerSeriesAt (multiplier d * LSeries x) (productSeries x d) centre := by
  have ha := analytic_series x hM centre centre_mem
  have hb : AnalyticAt ℂ (multiplier d) centre :=
    Function.FactorizedRational.analyticAt (hd.symm ▸ le_refl (0 : ℤ))
  have hx : LSeries.abscissaOfAbsConv x < centre.re := by
    refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun _ hy ↦ LSeriesSummable_of_bounded_of_one_lt_real hM hy)).trans_lt ?_
    exact EReal.coe_lt_coe_iff.mpr centre_mem
  unfold productSeries productCoefficient
  simp_rw [moment, ← LSeries_iteratedDeriv _ hx,
    ← iteratedDeriv_mul hb.contDiffAt ha.contDiffAt]
  exact (hb.mul ha).hasFPowerSeriesAt

private lemma eqOn_normal_forms {f g : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hU : IsPreconnected U) (hc : c ∈ U) (he : f =ᶠ[𝓝 c] g) :
    EqOn f g U := by
  intro z hz
  have ho : meromorphicOrderAt (f - g) c = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
    simp [Pi.sub_apply, hw]
  have hzorder : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hzorder
    exact ((hf.meromorphicOn.sub hg.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      hU hz hc hzorder) ho
  have hsub := meromorphicOrderAt_eq_top_iff.mp hzorder
  have he' : f =ᶠ[𝓝[≠] z] g := by
    filter_upwards [hsub] with w hw
    exact sub_eq_zero.mp hw
  exact (((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz)).mp he').eq_of_nhds

private lemma radius_test_of_extension (x : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n ≠ 0, ‖x n‖ ≤ M) {F : ℂ → ℂ}
    (hF : Meromorphic F) (hEq : EqOn F (LSeries x) halfPlane)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ d : ℂ → ℤ, d.HasFiniteSupport ∧ (∀ a, 0 ≤ d a) ∧ d centre = 0 ∧
      (r : ℝ≥0∞) ≤ (productSeries x d).radius := by
  let K := Metric.closedBall centre (r : ℝ)
  have hcentre : centre ∈ K := Metric.mem_closedBall_self r.coe_nonneg
  let D := MeromorphicOn.divisor F K
  let d (z : ℂ) : ℤ := max 0 (-D z)
  have hfin : d.HasFiniteSupport := by
    apply (D.finiteSupport (isCompact_closedBall centre (r : ℝ))).subset
    intro z hz
    apply Function.mem_support.mpr
    intro h
    exact Function.mem_support.mp hz (by simp [d, h])
  have hpos (z : ℂ) : 0 ≤ d z := le_max_left _ _
  have he : F =ᶠ[𝓝 centre] LSeries x :=
    (halfPlane_open.eventually_mem centre_mem).mono hEq
  have hFa : AnalyticAt ℂ F centre := (analytic_series x hM _ centre_mem).congr he.symm
  have hdc : d centre = 0 := by
    have h : 0 ≤ D centre := by
      rw [MeromorphicOn.divisor_apply hF.meromorphicOn hcentre]
      exact WithTop.untop₀_nonneg.mpr hFa.meromorphicOrderAt_nonneg
    exact max_eq_left (neg_nonpos.mpr h)
  let G := multiplier d * F
  have hma (z : ℂ) : AnalyticAt ℂ (multiplier d) z :=
    Function.FactorizedRational.analyticAt (hpos z)
  have hg : MeromorphicOn G K := fun z _ ↦ (hma z).meromorphicAt.mul (hF z)
  let A := toMeromorphicNFOn G K
  have hA : AnalyticOnNhd ℂ A K := by
    intro z hz
    rw [analyticAt_congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hg hz)]
    apply (hg z hz).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
    rw [meromorphicOrderAt_mul (hma z).meromorphicAt (hF z), multiplier,
      Function.FactorizedRational.meromorphicOrderAt_eq d hfin]
    cases ho : meromorphicOrderAt F z with
    | top => simp
    | coe k =>
      have hdz : d z = max 0 (-k) := by
        simp [d, D, MeromorphicOn.divisor_apply hF.meromorphicOn hz, ho]
      rw [← WithTop.coe_add, WithTop.coe_nonneg, hdz]
      omega
  have hAg : A =ᶠ[𝓝 centre] G := by
    have hGa : AnalyticAt ℂ G centre := (hma centre).mul hFa
    exact ((hA centre hcentre).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hGa.meromorphicNFAt).mp (hg.toMeromorphicNFOn_eq_self_on_nhdsNE hcentre)
  have hAP := hA.differentiableOn.hasFPowerSeriesOnBall hr
  have hmatch : A =ᶠ[𝓝 centre] multiplier d * LSeries x :=
    hAg.trans (he.mono fun z hz ↦ by simp [G, Pi.mul_apply, hz])
  have hseries := hAP.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (product_germ x hM hdc) hmatch
  exact ⟨d, hfin, hpos, hdc, hseries ▸ hAP.r_le⟩

private def disk (r : ℝ≥0) : Set ℂ := Metric.eball centre (r : ℝ≥0∞)

private lemma centre_disk {r : ℝ≥0} (hr : 0 < r) : centre ∈ disk r := by
  simp [disk, hr]

private lemma exists_disk (z : ℂ) : ∃ r : ℝ≥0, 0 < r ∧ z ∈ disk r := by
  obtain ⟨r, hr⟩ := exists_gt (nndist z centre)
  refine ⟨r, zero_le.trans_lt hr, ?_⟩
  rw [disk, Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe]
  exact hr

private lemma disk_extension (x : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n ≠ 0, ‖x n‖ ≤ M) {r : ℝ≥0} (hr : 0 < r)
    {d : ℂ → ℤ} (hd : ∀ a, 0 ≤ d a) (hdc : d centre = 0)
    (hR : (r : ℝ≥0∞) ≤ (productSeries x d).radius) :
    ∃ q : ℂ → ℂ, MeromorphicNFOn q (disk r) ∧ q =ᶠ[𝓝 centre] LSeries x := by
  let p := productSeries x d
  let A (z : ℂ) := p.sum (z - centre)
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  have hp : HasFPowerSeriesOnBall A p centre (r : ℝ≥0∞) := by
    have h := ((p.hasFPowerSeriesOnBall (hr'.trans_le hR)).comp_sub centre).mono hr' hR
    simpa [A] using h
  have ha := hp.analyticOnNhd
  let q (z : ℂ) := A z / multiplier d z
  have hb (z : ℂ) : AnalyticAt ℂ (multiplier d) z :=
    Function.FactorizedRational.analyticAt (hd z)
  have hnz : multiplier d centre ≠ 0 := Function.FactorizedRational.ne_zero hdc
  have hq : MeromorphicOn q (disk r) := fun z hz ↦
    (ha z hz).meromorphicAt.div (hb z).meromorphicAt
  have hqa : AnalyticAt ℂ q centre := (ha centre (centre_disk hr)).div (hb centre) hnz
  obtain ⟨u, hu⟩ := product_germ x hM hdc
  have hmin : 0 < min (r : ℝ≥0∞) u := lt_min hr' hu.r_pos
  have he : A =ᶠ[𝓝 centre] multiplier d * LSeries x :=
    Filter.mem_of_superset (Metric.eball_mem_nhds centre hmin)
      ((hp.mono hmin inf_le_left).unique (hu.mono hmin inf_le_right))
  have hlocal : q =ᶠ[𝓝 centre] LSeries x := by
    filter_upwards [he, (hb centre).continuousAt.eventually_ne hnz] with z hz hnz'
    exact (div_eq_iff hnz').mpr (by simpa [Pi.mul_apply, mul_comm] using hz)
  refine ⟨toMeromorphicNFOn q (disk r), meromorphicNFOn_toMeromorphicNFOn _ _, ?_⟩
  have hnf := meromorphicNFOn_toMeromorphicNFOn q (disk r) (centre_disk hr)
  exact ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hqa.meromorphicNFAt).mp
    (hq.toMeromorphicNFOn_eq_self_on_nhdsNE (centre_disk hr))).trans hlocal

private lemma extension_of_radius_test (x : ℕ → ℂ) {M : ℝ}
    (hM : ∀ n ≠ 0, ‖x n‖ ≤ M)
    (h : ∀ r : ℝ≥0, 0 < r → ∃ d : ℂ → ℤ, d.HasFiniteSupport ∧
      (∀ a, 0 ≤ d a) ∧ d centre = 0 ∧
      (r : ℝ≥0∞) ≤ (productSeries x d).radius) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧ EqOn F (LSeries x) halfPlane := by
  classical
  have hdisk (r : {r : ℝ≥0 // 0 < r}) :
      ∃ q : ℂ → ℂ, MeromorphicNFOn q (disk r) ∧ q =ᶠ[𝓝 centre] LSeries x := by
    obtain ⟨d, _, hpos, hdc, hR⟩ := h r r.property
    exact disk_extension x hM r.property hpos hdc hR
  choose Q hQ hlocal using hdisk
  have hagree (r t : {r : ℝ≥0 // 0 < r}) :
      EqOn (Q r) (Q t) (disk r ∩ disk t) :=
    eqOn_normal_forms (fun {_} hz ↦ hQ r hz.1) (fun {_} hz ↦ hQ t hz.2)
      (((convex_eball _ _).inter (convex_eball _ _)).isPreconnected)
      ⟨centre_disk r.property, centre_disk t.property⟩ ((hlocal r).trans (hlocal t).symm)
  have hcover (z : ℂ) : ∃ r : {r : ℝ≥0 // 0 < r}, z ∈ disk r := by
    obtain ⟨r, hr, hz⟩ := exists_disk z
    exact ⟨⟨r, hr⟩, hz⟩
  choose R hR using hcover
  let F (z : ℂ) := Q (R z) z
  have hpatch (r : {r : ℝ≥0 // 0 < r}) : EqOn F (Q r) (disk r) :=
    fun z hz ↦ hagree (R z) r ⟨hR z, hz⟩
  have hpatch_nhds (r : {r : ℝ≥0 // 0 < r}) {z : ℂ} (hz : z ∈ disk r) :
      F =ᶠ[𝓝 z] Q r := (Metric.isOpen_eball.eventually_mem hz).mono (hpatch r)
  have hF (z : ℂ) : MeromorphicNFAt F z :=
    (meromorphicNFAt_congr (hpatch_nhds (R z) (hR z))).mpr (hQ _ (hR z))
  refine ⟨F, fun z ↦ (hF z).meromorphicAt, ?_⟩
  exact eqOn_normal_forms (fun {z} _ ↦ hF z) (analytic_series x hM).meromorphicNFOn
    (convex_halfSpace_re_gt _).isPreconnected centre_mem
    ((hpatch_nhds (R centre) (hR centre)).trans (hlocal (R centre)))

end OMA.P_mo_202399

open OMA.S_mo_202399 OMA.P_mo_202399 in
theorem OMA.solution : type_of% @OMA.S_mo_202399.main := by
  intro x ⟨M, hM⟩
  constructor
  · rintro ⟨F, hF, hEq⟩ r hr
    have hlt : r < r + 1 := lt_add_of_pos_right r zero_lt_one
    obtain ⟨d, hfin, hpos, hdc, hR⟩ :=
      radius_test_of_extension x hM hF hEq (r + 1) (hr.trans hlt)
    have hlt' : (r : ℝ≥0∞) < ((r + 1 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr hlt
    obtain ⟨C, _, hC⟩ := (productSeries x d).norm_mul_pow_le_of_lt_radius (hlt'.trans_le hR)
    refine ⟨d, hfin, hpos, hdc, C, ?_⟩
    simpa only [productSeries, FormalMultilinearSeries.ofScalars_norm] using hC
  · intro h
    apply extension_of_radius_test x hM
    intro r hr
    obtain ⟨d, hfin, hpos, hdc, C, hC⟩ := h r hr
    refine ⟨d, hfin, hpos, hdc, (productSeries x d).le_radius_of_bound C ?_⟩
    simpa only [productSeries, FormalMultilinearSeries.ofScalars_norm] using hC
