import OMAStatements.S_mo_475915

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace D7Cap475915

abbrev E := EuclideanSpace ℝ (Fin 3)

def K : Set E := closedBall 0 1

noncomputable def SC : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) 2 + 1

noncomputable def lower : ℝ≥0∞ :=
  ((volume K) ^ (1 / (6 : ℝ)) / (SC : ℝ≥0∞)) ^ 2

lemma lower_pos : 0 < lower := by
  have hK : 0 < volume K := measure_closedBall_pos volume (0 : E) (by norm_num)
  have hS : (SC : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  unfold lower
  exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt
    (ENNReal.div_pos (ne_of_gt (ENNReal.rpow_pos hK measure_closedBall_lt_top.ne)) hS)))

lemma lower_ne_top : lower ≠ ∞ := by
  have hK : volume K ≠ ∞ := measure_closedBall_lt_top.ne
  have hS : (SC : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show SC ≠ 0 by unfold SC; positivity)
  unfold lower
  finiteness

lemma lower_energy {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hA : ∀ x ∈ K, 1 ≤ u x) :
    lower ≤ ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E) h1 hc
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num) (by simp [E]) (by simp [E]; norm_num)
  simp only [ENNReal.coe_ofNat] at hsob
  have hi : eLpNorm (K.indicator (fun _ : E => (1 : ℝ))) 6 volume ≤ eLpNorm u 6 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, norm_one, Real.norm_eq_abs]
      exact (hA x hx).trans (le_abs_self _)
    · simp [indicator_of_notMem hx]
  have hL : (volume K) ^ (1 / (6 : ℝ)) ≤
      (SC : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
    have hh := eLpNorm_indicator_const (μ := (volume : Measure E)) (p := 6)
      (c := (1 : ℝ)) (s := K) isClosed_closedBall.measurableSet (by norm_num) (by norm_num)
    have hbi : (volume K) ^ (1 / (6 : ℝ)) ≤ eLpNorm u 6 volume := by
      simpa only [hh, enorm_one, one_mul, ENNReal.toReal_ofNat] using hi
    apply hbi.trans (hsob.trans _)
    gcongr
    exact_mod_cast (show eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) 2 ≤ SC by
      unfold SC; exact le_add_of_nonneg_right zero_le_one)
  have hS0 : (SC : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show SC ≠ 0 by unfold SC; positivity)
  have hdiv := (ENNReal.div_le_iff' hS0 ENNReal.coe_ne_top).mpr hL
  have hpow := pow_le_pow_left' hdiv 2
  have he : (eLpNorm (fderiv ℝ u) 2 volume) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
    have hh := eLpNorm_nnreal_pow_eq_lintegral
      (μ := (volume : Measure E)) (f := fderiv ℝ u) (p := (2 : ℝ≥0)) (by norm_num)
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, Real.rpow_two,
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using hh
  exact hpow.trans_eq he

lemma lower_energy_on {u : E → ℝ} {U : Set E}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) (hA : ∀ x ∈ K, 1 ≤ u x) :
    lower ≤ ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
  have hsub : Function.support (fun x => ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ))) ⊆ U := by
    intro x hx
    apply hs
    by_contra hn
    have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
    have hzero : ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) = 0 := by
      rw [hz]
      simp only [norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_zero]
    exact hx hzero
  rw [setLIntegral_eq_of_support_subset hsub]
  exact lower_energy hu hc hA

def box (r h : ℝ) : Set E :=
  {x | ∀ i : Fin 3, |x i| ≤ if i = 2 then h else r}

lemma box_measurable (r h : ℝ) : MeasurableSet (box r h) := by
  simp only [box, setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

lemma box_volume (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    volume (box r h) = ENNReal.ofReal (8 * r ^ 2 * h) := by
  let b : Fin 3 → ℝ := fun i => if i = 2 then h else r
  have hb : MeasurableSet (Icc (-b) b) := measurableSet_Icc
  have he : box r h = WithLp.ofLp ⁻¹' Icc (-b) b := by
    ext x
    simp only [box, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.neg_apply]
    simp only [← forall_and, ← abs_le, b]
  rw [he, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hb.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_three, b, Fin.isValue, ↓reduceIte, Pi.neg_apply]
  norm_num only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_true]
  have h2r : r - -r = 2*r := by ring
  have h2h : h - -h = 2*h := by ring
  simp only [h2r, h2h]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r*(2*r))]
  congr 1
  ring





def cyl (r h : ℝ) : Set E :=
  {x | Real.sqrt ((x 0)^2 + (x 1)^2) < r ∧ |x 2| < h}

lemma cyl_measurable (r h : ℝ) : MeasurableSet (cyl r h) := by
  change MeasurableSet ({x : E | Real.sqrt ((x 0)^2 + (x 1)^2) < r} ∩ {x : E | |x 2| < h})
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (measurableSet_lt (by fun_prop) measurable_const)

lemma cyl_subset_box (r h : ℝ) : cyl r h ⊆ box r h := by
  intro x hx
  have h0 : |x 0| < r := calc
    |x 0| = Real.sqrt ((x 0)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x 0)^2 + (x 1)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 1)])
    _ < r := hx.1
  have h1 : |x 1| < r := calc
    |x 1| = Real.sqrt ((x 1)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x 0)^2 + (x 1)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0)])
    _ < r := hx.1
  intro i
  fin_cases i
  · simpa using h0.le
  · simpa using h1.le
  · simpa using hx.2.le

lemma half_box_subset_cyl (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    box (r / 2) (h / 2) ⊆ cyl r h := by
  intro x hx
  have h0 : |x 0| ≤ r / 2 := by simpa using hx 0
  have h1 : |x 1| ≤ r / 2 := by simpa using hx 1
  have h2 : |x 2| ≤ h / 2 := by simpa using hx 2
  have hs0 : (x 0)^2 ≤ (r / 2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 0)) (by positivity)).mpr h0
  have hs1 : (x 1)^2 ≤ (r / 2)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 1)) (by positivity)).mpr h1
  constructor
  · have hs := Real.sq_sqrt (show 0 ≤ (x 0)^2 + (x 1)^2 by positivity)
    have hn := Real.sqrt_nonneg ((x 0)^2 + (x 1)^2)
    nlinarith [sq_pos_of_pos hr]
  · linarith

lemma cyl_volume_lower (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    ENNReal.ofReal (r ^ 2 * h) ≤ volume (cyl r h) := by
  have he : ENNReal.ofReal (r ^ 2 * h) = volume (box (r / 2) (h / 2)) := by
    rw [box_volume _ _ (by positivity) (by positivity)]
    congr 1
    ring
  rw [he]
  exact measure_mono (half_box_subset_cyl r h hr hh)

lemma cyl_volume_ne_top (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    volume (cyl r h) ≠ ∞ := by
  apply ne_top_of_le_ne_top (by simp : ENNReal.ofReal (8 * r ^ 2 * h) ≠ ∞)
  rw [← box_volume r h hr hh]
  exact measure_mono (cyl_subset_box r h)

lemma slab_lintegral_bound {r h H M : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hM : 0 ≤ M)
    {f : E → ℝ} (hbound : ∀ x ∈ cyl r h, f x ≤ M)
    (hzero : ∀ x ∈ cyl r h, H < |x 2| → f x = 0) :
    (∫⁻ x in cyl r h, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (8 * M * r^2 * H) := by
  have hi : ∀ᵐ x ∂volume.restrict (cyl r h), ENNReal.ofReal (f x) ≤
      (box r H).indicator (fun _ => ENNReal.ofReal M) x := by
    filter_upwards [ae_restrict_mem (cyl_measurable r h)] with x hx
    by_cases hz : |x 2| ≤ H
    · have hb : x ∈ box r H := by
        intro i
        by_cases hi : i = 2
        · simpa [hi] using hz
        · simpa only [if_neg hi] using (cyl_subset_box r h hx i).trans_eq (if_neg hi)
      rw [indicator_of_mem hb]
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    · rw [hzero x hx (lt_of_not_ge hz)]
      simp
  calc
    (∫⁻ x in cyl r h, ENNReal.ofReal (f x)) ≤
        ∫⁻ x in cyl r h, (box r H).indicator (fun _ => ENNReal.ofReal M) x := lintegral_mono_ae hi
    _ ≤ ∫⁻ x, (box r H).indicator (fun _ => ENNReal.ofReal M) x :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (8 * M * r^2 * H) := by
      rw [lintegral_indicator_const (box_measurable r H), box_volume r H hr hH,
        ← ENNReal.ofReal_mul hM]
      congr 1
      ring

lemma slab_average_bound {r h ell : ℝ} (hr : 0 < r) (hh : 0 < h) (hell : 0 ≤ ell)
    {f : E → ℝ} (hbound : ∀ x ∈ cyl r h, f x ≤ 1)
    (hzero : ∀ x ∈ cyl r h, 2*ell < |x 2| → f x = 0) :
    (∫⁻ x in cyl r h, ENNReal.ofReal (f x)) / volume (cyl r h) ≤
      ENNReal.ofReal (16 * ell / h) := by
  have hnum := slab_lintegral_bound hr.le (show 0 ≤ 2 * ell by positivity) zero_le_one hbound hzero
  have hden := cyl_volume_lower r h hr hh
  have hdiv : (∫⁻ x in cyl r h, ENNReal.ofReal (f x)) / volume (cyl r h) ≤
      ENNReal.ofReal (8 * 1 * r^2 * (2*ell)) / ENNReal.ofReal (r^2*h) := by
    gcongr
  apply hdiv.trans_eq
  rw [← ENNReal.ofReal_div_of_pos (show 0 < r^2*h by positivity)]
  congr 1
  field_simp
  ring



noncomputable def beta : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def zmap (ell : ℝ) : E →L[ℝ] ℝ :=
  ell⁻¹ • EuclideanSpace.proj 2

noncomputable def profile (ell : ℝ) (x : E) : ℝ := beta (zmap ell x)

lemma zmap_apply (ell : ℝ) (x : E) : zmap ell x = x 2 / ell := by
  simp only [zmap, ContinuousLinearMap.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  ring

lemma profile_smooth (ell : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (profile ell) :=
  beta.contDiff.comp (zmap ell).contDiff

lemma beta_deriv_bound : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖fderiv ℝ beta t‖ ≤ M := by
  have hc : HasCompactSupport (fderiv ℝ (beta : ℝ → ℝ)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) (f := (beta : ℝ → ℝ)) beta.hasCompactSupport
  have hb : ContDiff ℝ (⊤ : ℕ∞) (beta : ℝ → ℝ) := beta.contDiff
  have hcont : Continuous (fderiv ℝ (beta : ℝ → ℝ)) := hb.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hcont
  refine ⟨|B| + 1, by positivity, fun t => (hB t).trans ?_⟩
  linarith [le_abs_self B]

lemma proj_norm_le : ‖(EuclideanSpace.proj 2 : E →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x 2‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x (2 : Fin 3)

lemma zmap_norm_le {ell : ℝ} (hell : 0 < ell) : ‖zmap ell‖ ≤ 1 / ell := by
  rw [zmap, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hell, one_div]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left proj_norm_le (inv_nonneg.mpr hell.le)

lemma profile_fderiv (ell : ℝ) (x : E) :
    fderiv ℝ (profile ell) x = (fderiv ℝ beta (zmap ell x)).comp (zmap ell) := by
  change fderiv ℝ (fun y : E => beta (zmap ell y)) x = _
  have hb : ContDiff ℝ (⊤ : ℕ∞) (beta : ℝ → ℝ) := beta.contDiff
  simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
    fderiv_comp x (hb.differentiable (by simp) _) (zmap ell).differentiableAt

lemma profile_deriv_bound {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ‖fderiv ℝ beta t‖ ≤ M) (x : E) :
    ‖fderiv ℝ (profile ell) x‖ ≤ M / ell := by
  rw [profile_fderiv]
  calc
    ‖(fderiv ℝ beta (zmap ell x)).comp (zmap ell)‖ ≤
        ‖fderiv ℝ beta (zmap ell x)‖ * ‖zmap ell‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * (1 / ell) := mul_le_mul (hbound _) (zmap_norm_le hell) (norm_nonneg _) hM
    _ = M / ell := by ring

lemma profile_deriv_zero {ell : ℝ} (hell : 0 < ell) {x : E}
    (hx : 2 * ell < |x 2|) : fderiv ℝ (profile ell) x = 0 := by
  have hgt : 2 < |zmap ell x| := by
    rw [zmap_apply, abs_div, abs_of_pos hell]
    exact (lt_div_iff₀ hell).mpr hx
  have hn : zmap ell x ∉ tsupport beta := by
    rw [beta.tsupport_eq]
    simpa only [mem_closedBall, Real.dist_eq, sub_zero, beta] using not_le_of_gt hgt
  rw [profile_fderiv, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
  exact ContinuousLinearMap.zero_comp _

lemma profile_zero {ell : ℝ} (hell : 0 < ell) {x : E}
    (hx : 2 * ell < |x 2|) : profile ell x = 0 := by
  apply beta.zero_of_le_dist
  change 2 ≤ dist (zmap ell x) 0
  rw [Real.dist_eq, sub_zero, zmap_apply, abs_div, abs_of_pos hell]
  exact (le_div_iff₀ hell).mpr hx.le

lemma profile_one {ell : ℝ} (hell : 1 ≤ ell) {x : E} (hx : x ∈ K) : profile ell x = 1 := by
  have hpos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hxnorm : ‖x‖ ≤ 1 := by simpa only [K, mem_closedBall, dist_zero_right] using hx
  have hcoord : |x 2| ≤ 1 := (PiLp.norm_apply_le x (2 : Fin 3)).trans hxnorm
  apply beta.one_of_mem_closedBall
  change dist (zmap ell x) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, zmap_apply, abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (hcoord.trans hell)

lemma profile_energy_bound {r h ell M : ℝ} (hr : 0 ≤ r) (hell : 0 < ell) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ‖fderiv ℝ beta t‖ ≤ M) :
    (∫⁻ x in cyl r h, ENNReal.ofReal (‖fderiv ℝ (profile ell) x‖ ^ (2 : ℝ))) ≤
      ENNReal.ofReal (16 * M^2 * r^2 / ell) := by
  simp only [Real.rpow_two]
  have hb : ∀ x ∈ cyl r h, ‖fderiv ℝ (profile ell) x‖ ^ 2 ≤ (M / ell)^2 := by
    intro x _
    exact pow_le_pow_left₀ (norm_nonneg _) (profile_deriv_bound hell hM hbound x) 2
  have hz : ∀ x ∈ cyl r h, 2*ell < |x 2| → ‖fderiv ℝ (profile ell) x‖ ^ 2 = 0 := by
    intro x _ hx
    rw [profile_deriv_zero hell hx]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have he := slab_lintegral_bound hr (show 0 ≤ 2*ell by positivity) (sq_nonneg (M/ell)) hb hz
  apply he.trans_eq
  congr 1
  field_simp
  ring

lemma profile_average_bound {r h ell : ℝ} (hr : 0 < r) (hh : 0 < h) (hell : 0 < ell) :
    (∫⁻ x in cyl r h, ENNReal.ofReal (|profile ell x| ^ (6 : ℝ))) / volume (cyl r h) ≤
      ENNReal.ofReal (16 * ell / h) := by
  simp only [Real.rpow_ofNat]
  apply slab_average_bound hr hh hell.le
  · intro x _
    have hp : |profile ell x| ≤ 1 := by
      change |beta (zmap ell x)| ≤ 1
      rw [abs_of_nonneg beta.nonneg]
      exact beta.le_one
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (profile ell x)) hp 6
  · intro x _ hx
    simp only [profile_zero hell hx, abs_zero, zero_pow (by decide : 6 ≠ 0)]



noncomputable def capacity (U : Set E) : ℝ≥0∞ :=
  ⨅ (u : E → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x ∈ K, 1 ≤ u x),
    ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ))

lemma lower_le_capacity (U : Set E) : lower ≤ capacity U := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  exact lower_energy_on hu.1 hu.2.1 hu.2.2.1 hu.2.2.2

lemma K_subset_cyl {r h : ℝ} (hr : 1 < r) (hh : 1 < h) : K ⊆ cyl r h := by
  intro x hx
  have hn : ‖x‖ ≤ 1 := by simpa only [K, mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnn := norm_nonneg x
  have hrt := Real.sq_sqrt (show 0 ≤ (x 0)^2 + (x 1)^2 by positivity)
  have hrn := Real.sqrt_nonneg ((x 0)^2 + (x 1)^2)
  constructor
  · have : Real.sqrt ((x 0)^2 + (x 1)^2) ≤ 1 := by nlinarith [sq_nonneg (x 2)]
    exact this.trans_lt hr
  · exact ((PiLp.norm_apply_le x (2 : Fin 3)).trans hn).trans_lt hh

structure Counter where
  r : ℕ → ℝ
  h : ℕ → ℝ
  u : ℕ → E → ℝ
  r_mono : Monotone r
  h_mono : Monotone h
  r_tendsto : Tendsto r atTop atTop
  h_tendsto : Tendsto h atTop atTop
  contains : ∀ k, K ⊆ cyl (r k) (h k)
  smooth : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) (cyl (r k) (h k))
  value : ∀ k, ∀ x ∈ K, 1 ≤ u k x
  energy : ∀ k, (∫⁻ x in cyl (r k) (h k), ENNReal.ofReal (‖fderiv ℝ (u k) x‖ ^ (2 : ℝ))) ≤
    ENNReal.ofReal (1/2 : ℝ) * capacity (cyl (r k) (h k))
  average_limit : Tendsto (fun k =>
    (∫⁻ x in cyl (r k) (h k), ENNReal.ofReal (|u k x| ^ (6 : ℝ))) /
      volume (cyl (r k) (h k))) atTop (𝓝 0)

lemma counter : Nonempty Counter := by
  obtain ⟨M, hM, hMb⟩ := beta_deriv_bound
  let c : ℝ := lower.toReal
  have hc : 0 < c := ENNReal.toReal_pos lower_pos.ne' lower_ne_top
  have hcoe : ENNReal.ofReal c = lower := ENNReal.ofReal_toReal lower_ne_top
  let D : ℝ := 1 + 32 * M^2 / c
  have hD1 : 1 ≤ D := by dsimp [D]; exact le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hDc : 32 * M^2 ≤ c * D := by
    have he : c * D = c + 32 * M^2 := by dsimp [D]; field_simp
    rw [he]
    linarith
  let r : ℕ → ℝ := fun k => (k : ℝ) + 2
  let ell : ℕ → ℝ := fun k => D * (r k)^4
  let h : ℕ → ℝ := fun k => D * (r k)^8
  have hr1 : ∀ k, 1 < r k := by
    intro k
    dsimp [r]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hr : ∀ k, 0 < r k := fun k => zero_lt_one.trans (hr1 k)
  have hp4 : ∀ k, 1 ≤ (r k)^4 := by
    intro k
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (hr1 k).le 4
  have hp8 : ∀ k, 1 < (r k)^8 := by
    intro k
    simpa only [one_pow] using pow_lt_pow_left₀ (hr1 k) zero_le_one (by decide : 8 ≠ 0)
  have hell1 : ∀ k, 1 ≤ ell k := by
    intro k
    exact (show (1 : ℝ) = 1*1 by ring).trans_le
      (mul_le_mul hD1 (hp4 k) zero_le_one hD.le)
  have hell : ∀ k, 0 < ell k := fun k => zero_lt_one.trans_le (hell1 k)
  have hh1 : ∀ k, 1 < h k := by
    intro k
    exact (hp8 k).trans_le (le_mul_of_one_le_left (by positivity) hD1)
  have hrmono : Monotone r := by
    intro i j hij
    exact add_le_add (show (i : ℝ) ≤ j by exact_mod_cast hij) le_rfl
  have hrt : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hht : Tendsto h atTop atTop :=
    ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp hrt).const_mul_atTop hD
  refine ⟨{
    r := r
    h := h
    u := fun k => profile (ell k)
    r_mono := hrmono
    h_mono := ?_
    r_tendsto := hrt
    h_tendsto := hht
    contains := fun k => K_subset_cyl (hr1 k) (hh1 k)
    smooth := fun k => (profile_smooth (ell k)).contDiffOn
    value := fun k x hx => (profile_one (hell1 k) hx).ge
    energy := ?_
    average_limit := ?_
  }⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).le (hrmono hij) 8) hD.le
  · intro k
    apply (profile_energy_bound (hr k).le (hell k) hM.le hMb).trans
    have hsq1 : 1 ≤ (r k)^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (hr1 k).le 2
    have h24 : (r k)^2 ≤ (r k)^4 := by
      calc
        (r k)^2 = (r k)^2 * 1 := by ring
        _ ≤ (r k)^2 * (r k)^2 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = (r k)^4 := by ring
    have he : 16 * M^2 * (r k)^2 / ell k ≤ c/2 := by
      apply (div_le_iff₀ (hell k)).mpr
      have hb : 16*M^2 ≤ (c/2)*D := by nlinarith [hDc]
      have hs := mul_le_mul hb h24 (sq_nonneg (r k)) (by positivity : 0 ≤ (c/2)*D)
      simpa only [ell, mul_assoc] using hs
    apply (ENNReal.ofReal_le_ofReal he).trans
    calc
      ENNReal.ofReal (c/2) = ENNReal.ofReal (1/2 : ℝ) * lower := by
        rw [← hcoe, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (1/2 : ℝ) * capacity (cyl (r k) (h k)) :=
        by gcongr; exact lower_le_capacity _
  · have hupper : ∀ k,
        (∫⁻ x in cyl (r k) (h k), ENNReal.ofReal (|profile (ell k) x| ^ (6 : ℝ))) /
          volume (cyl (r k) (h k)) ≤ ENNReal.ofReal (16 / (r k)^4) := by
      intro k
      apply (profile_average_bound (hr k) (zero_lt_one.trans (hh1 k)) (hell k)).trans_eq
      congr 1
      dsimp [ell, h]
      field_simp
    have hlimit : Tendsto (fun k => ENNReal.ofReal (16 / (r k)^4)) atTop (𝓝 0) := by
      have ht := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hrt).const_div_atTop (16 : ℝ)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
      (fun _ => bot_le) hupper


end D7Cap475915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475915.main) := by
  intro H
  obtain ⟨c⟩ := D7Cap475915.counter
  have hsets (r h : ℝ) : OMA.S_mo_475915.cyl 2 r h = D7Cap475915.cyl r h := by
    ext x
    simp [OMA.S_mo_475915.cyl, D7Cap475915.cyl, Fin.sum_univ_two]
  have hp := H 2 (2 : ℝ) (by norm_num) (by norm_num)
    (1/2) (by norm_num) (by norm_num) D7Cap475915.K
    (by simpa only [D7Cap475915.K] using isCompact_closedBall (0 : D7Cap475915.E) (1 : ℝ))
    ⟨0, by simp [D7Cap475915.K]⟩ c.r c.h c.r_mono c.h_mono c.r_tendsto c.h_tendsto
    (by intro k; rw [hsets]; exact c.contains k) c.u
    (by intro k; rw [hsets]; exact c.smooth k) c.value
    (by
      intro k
      simpa only [hsets, OMA.S_mo_475915.cap, D7Cap475915.capacity] using c.energy k)
  norm_num only at hp
  simp_rw [hsets] at hp
  rw [c.average_limit.liminf_eq] at hp
  exact lt_irrefl (0 : ℝ≥0∞) hp
