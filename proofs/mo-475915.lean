import OMAStatements.S_mo_475915

open Set MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace D7Cap475915

abbrev q0 := EuclideanSpace ℝ (Fin 3)

def q1 : Set q0 := closedBall 0 1

noncomputable def q2 : ℝ≥0 :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure q0) 2 + 1

noncomputable def q3 : ℝ≥0∞ :=
  ((volume q1) ^ (1 / (6 : ℝ)) / (q2 : ℝ≥0∞)) ^ 2

lemma q4 : 0 < q3 := by
  have hK : 0 < volume q1 := measure_closedBall_pos volume (0 : q0) (by norm_num)
  have hS : (q2 : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  unfold q3
  exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt
    (ENNReal.div_pos (ne_of_gt (ENNReal.rpow_pos hK measure_closedBall_lt_top.ne)) hS)))

lemma q5 : q3 ≠ ∞ := by
  have hK : volume q1 ≠ ∞ := measure_closedBall_lt_top.ne
  have hS : (q2 : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show q2 ≠ 0 by unfold q2; positivity)
  unfold q3
  finiteness

lemma q6 {u : q0 → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hA : ∀ x ∈ q1, 1 ≤ u x) :
    q3 ≤ ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure q0) h1 hc
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num) (by simp [q0]) (by simp [q0]; norm_num)
  simp only [ENNReal.coe_ofNat] at hsob
  have hi : eLpNorm (q1.indicator (fun _ : q0 => (1 : ℝ))) 6 volume ≤ eLpNorm u 6 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ q1
    · simp only [indicator_of_mem hx, norm_one, Real.norm_eq_abs]
      exact (hA x hx).trans (le_abs_self _)
    · simp [indicator_of_notMem hx]
  have hL : (volume q1) ^ (1 / (6 : ℝ)) ≤
      (q2 : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
    have hh := eLpNorm_indicator_const (μ := (volume : Measure q0)) (p := 6)
      (c := (1 : ℝ)) (s := q1) isClosed_closedBall.measurableSet (by norm_num) (by norm_num)
    have hbi : (volume q1) ^ (1 / (6 : ℝ)) ≤ eLpNorm u 6 volume := by
      simpa only [hh, enorm_one, one_mul, ENNReal.toReal_ofNat] using hi
    apply hbi.trans (hsob.trans _)
    gcongr
    exact_mod_cast (show eLpNormLESNormFDerivOfEqInnerConst (volume : Measure q0) 2 ≤ q2 by
      unfold q2; exact le_add_of_nonneg_right zero_le_one)
  have hS0 : (q2 : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show q2 ≠ 0 by unfold q2; positivity)
  have hdiv := (ENNReal.div_le_iff' hS0 ENNReal.coe_ne_top).mpr hL
  have hpow := pow_le_pow_left' hdiv 2
  have he : (eLpNorm (fderiv ℝ u) 2 volume) ^ 2 =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
    have hh := eLpNorm_nnreal_pow_eq_lintegral
      (μ := (volume : Measure q0)) (f := fderiv ℝ u) (p := (2 : ℝ≥0)) (by norm_num)
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, Real.rpow_two,
      ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)] using hh
  exact hpow.trans_eq he

lemma q7 {u : q0 → ℝ} {U : Set q0}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) (hA : ∀ x ∈ q1, 1 ≤ u x) :
    q3 ≤ ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ)) := by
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
  exact q6 hu hc hA

def q8 (r h : ℝ) : Set q0 :=
  {x | ∀ i : Fin 3, |x i| ≤ if i = 2 then h else r}

lemma q9 (r h : ℝ) : MeasurableSet (q8 r h) := by
  simp only [q8, setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

lemma q10 (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    volume (q8 r h) = ENNReal.ofReal (8 * r ^ 2 * h) := by
  let b : Fin 3 → ℝ := fun i => if i = 2 then h else r
  have hb : MeasurableSet (Icc (-b) b) := measurableSet_Icc
  have he : q8 r h = WithLp.ofLp ⁻¹' Icc (-b) b := by
    ext x
    simp only [q8, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.neg_apply]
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





def q11 (r h : ℝ) : Set q0 :=
  {x | Real.sqrt ((x 0)^2 + (x 1)^2) < r ∧ |x 2| < h}

lemma q12 (r h : ℝ) : MeasurableSet (q11 r h) := by
  change MeasurableSet ({x : q0 | Real.sqrt ((x 0)^2 + (x 1)^2) < r} ∩ {x : q0 | |x 2| < h})
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (measurableSet_lt (by fun_prop) measurable_const)

lemma q13 (r h : ℝ) : q11 r h ⊆ q8 r h := by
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

lemma q14 (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    q8 (r / 2) (h / 2) ⊆ q11 r h := by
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

lemma q15 (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    ENNReal.ofReal (r ^ 2 * h) ≤ volume (q11 r h) := by
  have he : ENNReal.ofReal (r ^ 2 * h) = volume (q8 (r / 2) (h / 2)) := by
    rw [q10 _ _ (by positivity) (by positivity)]
    congr 1
    ring
  rw [he]
  exact measure_mono (q14 r h hr hh)

lemma q16 (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    volume (q11 r h) ≠ ∞ := by
  apply ne_top_of_le_ne_top (by simp : ENNReal.ofReal (8 * r ^ 2 * h) ≠ ∞)
  rw [← q10 r h hr hh]
  exact measure_mono (q13 r h)

lemma q17 {r h H M : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H) (hM : 0 ≤ M)
    {f : q0 → ℝ} (hbound : ∀ x ∈ q11 r h, f x ≤ M)
    (hzero : ∀ x ∈ q11 r h, H < |x 2| → f x = 0) :
    (∫⁻ x in q11 r h, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal (8 * M * r^2 * H) := by
  have hi : ∀ᵐ x ∂volume.restrict (q11 r h), ENNReal.ofReal (f x) ≤
      (q8 r H).indicator (fun _ => ENNReal.ofReal M) x := by
    filter_upwards [ae_restrict_mem (q12 r h)] with x hx
    by_cases hz : |x 2| ≤ H
    · have hb : x ∈ q8 r H := by
        intro i
        by_cases hi : i = 2
        · simpa [hi] using hz
        · simpa only [if_neg hi] using (q13 r h hx i).trans_eq (if_neg hi)
      rw [indicator_of_mem hb]
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    · rw [hzero x hx (lt_of_not_ge hz)]
      simp
  calc
    (∫⁻ x in q11 r h, ENNReal.ofReal (f x)) ≤
        ∫⁻ x in q11 r h, (q8 r H).indicator (fun _ => ENNReal.ofReal M) x := lintegral_mono_ae hi
    _ ≤ ∫⁻ x, (q8 r H).indicator (fun _ => ENNReal.ofReal M) x :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (8 * M * r^2 * H) := by
      rw [lintegral_indicator_const (q9 r H), q10 r H hr hH,
        ← ENNReal.ofReal_mul hM]
      congr 1
      ring

lemma q18 {r h ell : ℝ} (hr : 0 < r) (hh : 0 < h) (hell : 0 ≤ ell)
    {f : q0 → ℝ} (hbound : ∀ x ∈ q11 r h, f x ≤ 1)
    (hzero : ∀ x ∈ q11 r h, 2*ell < |x 2| → f x = 0) :
    (∫⁻ x in q11 r h, ENNReal.ofReal (f x)) / volume (q11 r h) ≤
      ENNReal.ofReal (16 * ell / h) := by
  have hnum := q17 hr.le (show 0 ≤ 2 * ell by positivity) zero_le_one hbound hzero
  have hden := q15 r h hr hh
  have hdiv : (∫⁻ x in q11 r h, ENNReal.ofReal (f x)) / volume (q11 r h) ≤
      ENNReal.ofReal (8 * 1 * r^2 * (2*ell)) / ENNReal.ofReal (r^2*h) := by
    gcongr
  apply hdiv.trans_eq
  rw [← ENNReal.ofReal_div_of_pos (show 0 < r^2*h by positivity)]
  congr 1
  field_simp
  ring



noncomputable def q19 : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def q20 (ell : ℝ) : q0 →L[ℝ] ℝ :=
  ell⁻¹ • EuclideanSpace.proj 2

noncomputable def q21 (ell : ℝ) (x : q0) : ℝ := q19 (q20 ell x)

lemma q22 (ell : ℝ) (x : q0) : q20 ell x = x 2 / ell := by
  simp only [q20, ContinuousLinearMap.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  ring

lemma q23 (ell : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (q21 ell) :=
  q19.contDiff.comp (q20 ell).contDiff

lemma q24 : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖fderiv ℝ q19 t‖ ≤ M := by
  have hc : HasCompactSupport (fderiv ℝ (q19 : ℝ → ℝ)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) (f := (q19 : ℝ → ℝ)) q19.hasCompactSupport
  have hb : ContDiff ℝ (⊤ : ℕ∞) (q19 : ℝ → ℝ) := q19.contDiff
  have hcont : Continuous (fderiv ℝ (q19 : ℝ → ℝ)) := hb.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hcont
  refine ⟨|B| + 1, by positivity, fun t => (hB t).trans ?_⟩
  linarith [le_abs_self B]

lemma q25 : ‖(EuclideanSpace.proj 2 : q0 →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x 2‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x (2 : Fin 3)

lemma q26 {ell : ℝ} (hell : 0 < ell) : ‖q20 ell‖ ≤ 1 / ell := by
  rw [q20, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hell, one_div]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left q25 (inv_nonneg.mpr hell.le)

lemma q27 (ell : ℝ) (x : q0) :
    fderiv ℝ (q21 ell) x = (fderiv ℝ q19 (q20 ell x)).comp (q20 ell) := by
  change fderiv ℝ (fun y : q0 => q19 (q20 ell y)) x = _
  have hb : ContDiff ℝ (⊤ : ℕ∞) (q19 : ℝ → ℝ) := q19.contDiff
  simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using
    fderiv_comp x (hb.differentiable (by simp) _) (q20 ell).differentiableAt

lemma q28 {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ‖fderiv ℝ q19 t‖ ≤ M) (x : q0) :
    ‖fderiv ℝ (q21 ell) x‖ ≤ M / ell := by
  rw [q27]
  calc
    ‖(fderiv ℝ q19 (q20 ell x)).comp (q20 ell)‖ ≤
        ‖fderiv ℝ q19 (q20 ell x)‖ * ‖q20 ell‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * (1 / ell) := mul_le_mul (hbound _) (q26 hell) (norm_nonneg _) hM
    _ = M / ell := by ring

lemma q29 {ell : ℝ} (hell : 0 < ell) {x : q0}
    (hx : 2 * ell < |x 2|) : fderiv ℝ (q21 ell) x = 0 := by
  have hgt : 2 < |q20 ell x| := by
    rw [q22, abs_div, abs_of_pos hell]
    exact (lt_div_iff₀ hell).mpr hx
  have hn : q20 ell x ∉ tsupport q19 := by
    rw [q19.tsupport_eq]
    simpa only [mem_closedBall, Real.dist_eq, sub_zero, q19] using not_le_of_gt hgt
  rw [q27, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
  exact ContinuousLinearMap.zero_comp _

lemma q30 {ell : ℝ} (hell : 0 < ell) {x : q0}
    (hx : 2 * ell < |x 2|) : q21 ell x = 0 := by
  apply q19.zero_of_le_dist
  change 2 ≤ dist (q20 ell x) 0
  rw [Real.dist_eq, sub_zero, q22, abs_div, abs_of_pos hell]
  exact (le_div_iff₀ hell).mpr hx.le

lemma q31 {ell : ℝ} (hell : 1 ≤ ell) {x : q0} (hx : x ∈ q1) : q21 ell x = 1 := by
  have hpos : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hxnorm : ‖x‖ ≤ 1 := by simpa only [q1, mem_closedBall, dist_zero_right] using hx
  have hcoord : |x 2| ≤ 1 := (PiLp.norm_apply_le x (2 : Fin 3)).trans hxnorm
  apply q19.one_of_mem_closedBall
  change dist (q20 ell x) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, q22, abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (hcoord.trans hell)

lemma q32 {r h ell M : ℝ} (hr : 0 ≤ r) (hell : 0 < ell) (hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ‖fderiv ℝ q19 t‖ ≤ M) :
    (∫⁻ x in q11 r h, ENNReal.ofReal (‖fderiv ℝ (q21 ell) x‖ ^ (2 : ℝ))) ≤
      ENNReal.ofReal (16 * M^2 * r^2 / ell) := by
  simp only [Real.rpow_two]
  have hb : ∀ x ∈ q11 r h, ‖fderiv ℝ (q21 ell) x‖ ^ 2 ≤ (M / ell)^2 := by
    intro x _
    exact pow_le_pow_left₀ (norm_nonneg _) (q28 hell hM hbound x) 2
  have hz : ∀ x ∈ q11 r h, 2*ell < |x 2| → ‖fderiv ℝ (q21 ell) x‖ ^ 2 = 0 := by
    intro x _ hx
    rw [q29 hell hx]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have he := q17 hr (show 0 ≤ 2*ell by positivity) (sq_nonneg (M/ell)) hb hz
  apply he.trans_eq
  congr 1
  field_simp
  ring

lemma q33 {r h ell : ℝ} (hr : 0 < r) (hh : 0 < h) (hell : 0 < ell) :
    (∫⁻ x in q11 r h, ENNReal.ofReal (|q21 ell x| ^ (6 : ℝ))) / volume (q11 r h) ≤
      ENNReal.ofReal (16 * ell / h) := by
  simp only [Real.rpow_ofNat]
  apply q18 hr hh hell.le
  · intro x _
    have hp : |q21 ell x| ≤ 1 := by
      change |q19 (q20 ell x)| ≤ 1
      rw [abs_of_nonneg q19.nonneg]
      exact q19.le_one
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (q21 ell x)) hp 6
  · intro x _ hx
    simp only [q30 hell hx, abs_zero, zero_pow (by decide : 6 ≠ 0)]



noncomputable def q34 (U : Set q0) : ℝ≥0∞ :=
  ⨅ (u : q0 → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      ∀ x ∈ q1, 1 ≤ u x),
    ∫⁻ x in U, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ (2 : ℝ))

lemma q35 (U : Set q0) : q3 ≤ q34 U := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  exact q7 hu.1 hu.2.1 hu.2.2.1 hu.2.2.2

lemma q36 {r h : ℝ} (hr : 1 < r) (hh : 1 < h) : q1 ⊆ q11 r h := by
  intro x hx
  have hn : ‖x‖ ≤ 1 := by simpa only [q1, mem_closedBall, dist_zero_right] using hx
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
  u : ℕ → q0 → ℝ
  r_mono : Monotone r
  h_mono : Monotone h
  r_tendsto : Tendsto r atTop atTop
  h_tendsto : Tendsto h atTop atTop
  contains : ∀ k, q1 ⊆ q11 (r k) (h k)
  smooth : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) (q11 (r k) (h k))
  value : ∀ k, ∀ x ∈ q1, 1 ≤ u k x
  energy : ∀ k, (∫⁻ x in q11 (r k) (h k), ENNReal.ofReal (‖fderiv ℝ (u k) x‖ ^ (2 : ℝ))) ≤
    ENNReal.ofReal (1/2 : ℝ) * q34 (q11 (r k) (h k))
  average_limit : Tendsto (fun k =>
    (∫⁻ x in q11 (r k) (h k), ENNReal.ofReal (|u k x| ^ (6 : ℝ))) /
      volume (q11 (r k) (h k))) atTop (𝓝 0)

lemma q37 : Nonempty Counter := by
  obtain ⟨M, hM, hMb⟩ := q24
  let c : ℝ := q3.toReal
  have hc : 0 < c := ENNReal.toReal_pos q4.ne' q5
  have hcoe : ENNReal.ofReal c = q3 := ENNReal.ofReal_toReal q5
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
    u := fun k => q21 (ell k)
    r_mono := hrmono
    h_mono := ?_
    r_tendsto := hrt
    h_tendsto := hht
    contains := fun k => q36 (hr1 k) (hh1 k)
    smooth := fun k => (q23 (ell k)).contDiffOn
    value := fun k x hx => (q31 (hell1 k) hx).ge
    energy := ?_
    average_limit := ?_
  }⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).le (hrmono hij) 8) hD.le
  · intro k
    apply (q32 (hr k).le (hell k) hM.le hMb).trans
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
      ENNReal.ofReal (c/2) = ENNReal.ofReal (1/2 : ℝ) * q3 := by
        rw [← hcoe, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (1/2 : ℝ) * q34 (q11 (r k) (h k)) :=
        by gcongr; exact q35 _
  · have hupper : ∀ k,
        (∫⁻ x in q11 (r k) (h k), ENNReal.ofReal (|q21 (ell k) x| ^ (6 : ℝ))) /
          volume (q11 (r k) (h k)) ≤ ENNReal.ofReal (16 / (r k)^4) := by
      intro k
      apply (q33 (hr k) (zero_lt_one.trans (hh1 k)) (hell k)).trans_eq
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
  obtain ⟨c⟩ := D7Cap475915.q37
  have hsets (r h : ℝ) : OMA.S_mo_475915.cyl 2 r h = D7Cap475915.q11 r h := by
    ext x
    simp [OMA.S_mo_475915.cyl, D7Cap475915.q11, Fin.sum_univ_two]
  have hp := H 2 (2 : ℝ) (by norm_num) (by norm_num)
    (1/2) (by norm_num) (by norm_num) D7Cap475915.q1
    (by simpa only [D7Cap475915.q1] using isCompact_closedBall (0 : D7Cap475915.q0) (1 : ℝ))
    ⟨0, by simp [D7Cap475915.q1]⟩ c.r c.h c.r_mono c.h_mono c.r_tendsto c.h_tendsto
    (by intro k; rw [hsets]; exact c.contains k) c.u
    (by intro k; rw [hsets]; exact c.smooth k) c.value
    (by
      intro k
      simpa only [hsets, OMA.S_mo_475915.cap, D7Cap475915.q34] using c.energy k)
  norm_num only at hp
  simp_rw [hsets] at hp
  rw [c.average_limit.liminf_eq] at hp
  exact lt_irrefl (0 : ℝ≥0∞) hp
