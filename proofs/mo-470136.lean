import OMAStatements.S_mo_470136
import Mathlib

/-!
For real exponents, the triangle-angle simplex is carried into logarithms of
side ratios by an injective map of Jacobian determinant one. A positive
dilation by an exponent scales area by its square. The change of variables
follows fedja and GH from MO:
https://mathoverflow.net/a/469523 and https://mathoverflow.net/a/469736.

For complex exponents,
the ordinary triangle inequality gives inclusion, and an open neighborhood
of an isosceles triangle gives the strict loss of volume.
-/

namespace OMA.P_mo_470136

open OMA.S_mo_470136 MeasureTheory Real

lemma chord_nonneg (s t : ℝ) : 0 ≤ chord s t := by
  unfold chord; positivity

lemma holds_mono (a b x y z : ℝ) (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Holds ((a : ℂ) + (b : ℂ) * Complex.I) x y z → Holds (a : ℂ) x y z := by
  unfold Holds
  intro h
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have nrm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ = t ^ a := by
    intro t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg ht (by rw [hre]; linarith), hre]
  have r : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ^ (a : ℂ) = ((t ^ a : ℝ) : ℂ) :=
    fun t ht => (Complex.ofReal_cpow ht a).symm
  rw [r z hz, r x hx, r y hy, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg hz _),
    Real.norm_of_nonneg (add_nonneg (rpow_nonneg hx _) (rpow_nonneg hy _))]
  calc z ^ a = ‖(z : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ := (nrm z hz).symm
    _ ≤ _ := h
    _ ≤ _ := norm_add_le _ _
    _ = x ^ a + y ^ a := by rw [nrm x hx, nrm y hy]

lemma event_mono (a b : ℝ) (ha : 1 ≤ a) (θ : Fin 3 → ℝ) :
    Event ((a : ℂ) + (b : ℂ) * Complex.I) θ → Event (a : ℂ) θ := by
  unfold Event
  dsimp only
  split_ifs <;> exact holds_mono a b _ _ _ ha (chord_nonneg _ _) (chord_nonneg _ _)
    (chord_nonneg _ _)

/-- The norm of `A^c + B^c` when `b log (B/A) = π`. -/
lemma norm_cpow_sum (a b A B : ℝ) (ha : 1 ≤ a) (hA : 0 < A) (hAB : A < B)
    (hπ : b * Real.log (B / A) = π) :
    ‖(A : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (B : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ =
      B ^ a - A ^ a := by
  set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hc
  set r := B / A with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hA]; exact hAB
  have hr0 : 0 < r := by linarith
  have hBr : B = A * r := by rw [hr]; field_simp
  have hrc : (r : ℂ) ^ c = -((r ^ a : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr0.ne'), ← Complex.ofReal_log hr0.le]
    have : (Real.log r : ℂ) * c = ((a * Real.log r : ℝ) : ℂ) + (π : ℂ) * Complex.I := by
      rw [hc, ← hπ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hr0, mul_comm (Real.log r) a]
    ring
  have hBc : (B : ℂ) ^ c = (A : ℂ) ^ c * (r : ℂ) ^ c := by
    rw [hBr, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hr0.le]
  have hnA : ‖(A : ℂ) ^ c‖ = A ^ a := by
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hA.le (by rw [hc]; simp; linarith)]
    rw [hc]; simp
  rw [hBc, hrc]
  have : (A : ℂ) ^ c + (A : ℂ) ^ c * -((r ^ a : ℝ) : ℂ) = (A : ℂ) ^ c * ((1 - r ^ a : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, norm_mul, hnA, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by have := Real.one_lt_rpow hr1 (by linarith : (0 : ℝ) < a); linarith), hBr,
    Real.mul_rpow hA.le hr0.le]
  ring

lemma holds_real_iff (a x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Holds (a : ℂ) x y z ↔ z ^ a ≤ x ^ a + y ^ a := by
  unfold Holds
  have r : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ^ (a : ℂ) = ((t ^ a : ℝ) : ℂ) :=
    fun t ht => (Complex.ofReal_cpow ht a).symm
  rw [r z hz, r x hx, r y hy, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg hz _),
    Real.norm_of_nonneg (add_nonneg (rpow_nonneg hx _) (rpow_nonneg hy _))]

open OMA.S_mo_470136 Real Set MeasureTheory
open scoped ENNReal Pointwise
open MeasureTheory.Measure

noncomputable section

abbrev Plane := Fin 2 → ℝ

def angleDomain : Set Plane := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < π}

abbrev logSin (t : ℝ) : ℝ := Real.log (Real.sin t)

def logRatios (p : Plane) : Plane :=
  fun i => logSin (p 0 + p 1) - logSin (p i)

def ctn (t : ℝ) : ℝ := cos t / sin t

def jac (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := ctn (p 0 + p 1)
  !![c - ctn (p 0), c; c, c - ctn (p 1)]

def jacL (p : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin' (jac p)).toContinuousLinearMap

lemma angle_pos {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) : 0 < p i := by
  fin_cases i
  exacts [hp.1, hp.2.1]

lemma angle_lt {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) : p i < π := by
  have ⟨h0, h1, hs⟩ := hp
  fin_cases i
  · change p 0 < π; linarith
  · change p 1 < π; linarith

lemma angle_sin_pos {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) : 0 < sin (p i) :=
  sin_pos_of_pos_of_lt_pi (angle_pos hp i) (angle_lt hp i)

lemma angle_sin_sum_pos {p : Plane} (hp : p ∈ angleDomain) : 0 < sin (p 0 + p 1) :=
  sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2

lemma hasDerivAt_logSin {t : ℝ} (ht : sin t ≠ 0) : HasDerivAt logSin (ctn t) t := by
  simpa [logSin, ctn, Function.comp_def, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_log ht).comp t (Real.hasDerivAt_sin t)

lemma jacL_apply (p v : Plane) (i : Fin 2) :
    jacL p v i = ctn (p 0 + p 1) * (v 0 + v 1) - ctn (p i) * v i := by
  fin_cases i <;>
    simp [jacL, jac, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma logRatios_deriv (p : Plane) (hp : p ∈ angleDomain) :
    HasFDerivAt logRatios (jacL p) p := by
  let e (i : Fin 2) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcoord (i : Fin 2) : HasFDerivAt (fun q => logRatios q i)
      ((e i).comp (jacL p)) p := by
    have h := ((hasDerivAt_logSin (angle_sin_sum_pos hp).ne').comp_hasFDerivAt p
      ((e 0).hasFDerivAt.add (e 1).hasFDerivAt)).sub
        ((hasDerivAt_logSin (angle_sin_pos hp i).ne').comp_hasFDerivAt p (e i).hasFDerivAt)
    have he : (e i).comp (jacL p) =
        ctn (p 0 + p 1) • (e 0 + e 1) - ctn (p i) • e i := by
      ext v
      simp [e, jacL_apply, smul_eq_mul, mul_add]
    rw [he]
    exact h
  have he : jacL p = ContinuousLinearMap.pi (fun i : Fin 2 =>
      (e i).comp (jacL p)) := by
    ext v i
    rfl
  rw [he]
  exact hasFDerivAt_pi.mpr hcoord

lemma jac_det (p : Plane) (hp : p ∈ angleDomain) : (jacL p).det = 1 := by
  change LinearMap.det (Matrix.toLin' (jac p)) = 1
  rw [LinearMap.det_toLin']
  simp [jac, Matrix.det_fin_two, ctn]
  have h0 := (angle_sin_pos hp 0).ne'
  have h1 := (angle_sin_pos hp 1).ne'
  have hs := (angle_sin_sum_pos hp).ne'
  field_simp
  rw [Real.cos_add, Real.sin_add]
  ring

lemma angleDomain_measurable : MeasurableSet angleDomain := by
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_lt ((measurable_pi_apply 0).add (measurable_pi_apply 1))
        measurable_const))

lemma sin_cos_formula (A B : ℝ) :
    sin (A + B) ^ 2 + sin B ^ 2 - sin A ^ 2 =
      2 * sin (A + B) * sin B * cos A := by
  rw [sin_add]
  linear_combination sin A ^ 2 * (cos_sq_add_sin_sq B) -
    sin B ^ 2 * (cos_sq_add_sin_sq A)

def sideRatios (p : Plane) (i : Fin 2) : ℝ :=
  sin (p i) / sin (p 0 + p 1)

lemma sideRatios_pos {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) : 0 < sideRatios p i :=
  div_pos (angle_sin_pos hp i) (angle_sin_sum_pos hp)

lemma exp_neg_logRatios {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) :
    Real.exp (-logRatios p i) = sideRatios p i := by
  simp only [logRatios, logSin, neg_sub, Real.exp_sub, Real.exp_log (angle_sin_pos hp i),
    Real.exp_log (angle_sin_sum_pos hp), sideRatios]

lemma sideRatios_cos {p : Plane} (hp : p ∈ angleDomain) (i : Fin 2) :
    1 + sideRatios p (1 - i) ^ 2 - sideRatios p i ^ 2 =
      2 * sideRatios p (1 - i) * cos (p i) := by
  have hs := (angle_sin_sum_pos hp).ne'
  fin_cases i
  · change 1 + sideRatios p 1 ^ 2 - sideRatios p 0 ^ 2 =
      2 * sideRatios p 1 * cos (p 0)
    unfold sideRatios
    field_simp
    linear_combination sin_cos_formula (p 0) (p 1)
  · change 1 + sideRatios p 0 ^ 2 - sideRatios p 1 ^ 2 =
      2 * sideRatios p 0 * cos (p 1)
    unfold sideRatios
    field_simp
    linear_combination (by simpa only [add_comm (p 1) (p 0)] using sin_cos_formula (p 1) (p 0) :
      sin (p 0 + p 1) ^ 2 + sin (p 0) ^ 2 - sin (p 1) ^ 2 =
        2 * sin (p 0 + p 1) * sin (p 0) * cos (p 1))

lemma logRatios_inj : InjOn logRatios angleDomain := by
  intro p hp q hq he
  have hr (i : Fin 2) : sideRatios p i = sideRatios q i := by
    rw [← exp_neg_logRatios hp, ← exp_neg_logRatios hq, he]
  funext i
  apply strictAntiOn_cos.injOn ⟨(angle_pos hp i).le, (angle_lt hp i).le⟩
    ⟨(angle_pos hq i).le, (angle_lt hq i).le⟩
  have eqp := sideRatios_cos hp i
  have eqq := sideRatios_cos hq i
  rw [← hr, ← hr] at eqq
  have hh : (2 * sideRatios p (1 - i)) * cos (p i) =
      (2 * sideRatios p (1 - i)) * cos (q i) := eqp.symm.trans eqq
  exact mul_left_cancel₀ (by positivity [sideRatios_pos hp (1 - i)]) hh

lemma cosineBounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : 1 < x + y) (hx' : x < 1 + y) (hy' : y < 1 + x) :
    (1 + y ^ 2 - x ^ 2) / (2 * y) ∈ Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 2 * y := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (show 0 < 1 + y - x by linarith)
      (show 0 < 1 + y + x by positivity)]
  · rw [div_lt_iff₀ hden]
    nlinarith [mul_pos (show 0 < x + y - 1 by linarith)
      (show 0 < x + 1 - y by linarith)]

lemma exists_angles (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : 1 < x + y) (hx' : x < 1 + y) (hy' : y < 1 + x) :
    ∃ p ∈ angleDomain, sideRatios p 0 = x ∧ sideRatios p 1 = y := by
  let cA := (1 + y ^ 2 - x ^ 2) / (2 * y)
  let cB := (1 + x ^ 2 - y ^ 2) / (2 * x)
  let A := arccos cA
  let B := arccos cB
  have hca := cosineBounds x y hx hy hxy hx' hy'
  have hcb := cosineBounds y x hy hx (by linarith) hy' hx'
  have ha0 : 0 < A := arccos_pos.mpr hca.2
  have hap : A < π := arccos_lt_pi.mpr hca.1
  have hb0 : 0 < B := arccos_pos.mpr hcb.2
  have hbp : B < π := arccos_lt_pi.mpr hcb.1
  have hsA := sin_pos_of_pos_of_lt_pi ha0 hap
  have hsB := sin_pos_of_pos_of_lt_pi hb0 hbp
  have hcA : cos A = cA := cos_arccos hca.1.le hca.2.le
  have hcB : cos B = cB := cos_arccos hcb.1.le hcb.2.le
  have hCA : 2 * y * cos A = 1 + y ^ 2 - x ^ 2 := by
    rw [hcA]; dsimp [cA]; field_simp
  have hCB : 2 * x * cos B = 1 + x ^ 2 - y ^ 2 := by
    rw [hcB]; dsimp [cB]; field_simp
  have hsq : (x * sin B) ^ 2 = (y * sin A) ^ 2 := by
    nlinarith [congrArg (fun r : ℝ => r ^ 2) hCA, congrArg (fun r : ℝ => r ^ 2) hCB,
      congrArg (fun r : ℝ => x ^ 2 * r) (sin_sq_add_cos_sq B),
      congrArg (fun r : ℝ => y ^ 2 * r) (sin_sq_add_cos_sq A)]
  have heq : x * sin B = y * sin A := by
    nlinarith [mul_pos hx hsB, mul_pos hy hsA, sq_nonneg (x * sin B - y * sin A)]
  have hs : x * sin (A + B) = sin A := by
    rw [sin_add]
    calc
      _ = sin A * (x * cos B) + cos A * (x * sin B) := by ring
      _ = sin A * (x * cos B + y * cos A) := by rw [heq]; ring
      _ = _ := by rw [show x * cos B + y * cos A = 1 by linarith]; ring
  have hsAB : 0 < sin (A + B) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hx.le h]
  have hAB : A + B < π := by
    by_contra! h
    have ht := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ A + B - π by linarith)
      (show A + B - π ≤ π by linarith)
    rw [show A + B = (A + B - π) + π by ring, sin_add_pi] at hsAB
    linarith
  refine ⟨![A, B], ⟨ha0, hb0, hAB⟩, ?_, ?_⟩
  · change sin A / sin (A + B) = x
    exact (div_eq_iff hsAB.ne').2 hs.symm
  · change sin B / sin (A + B) = y
    apply (div_eq_iff hsAB.ne').2
    apply mul_left_cancel₀ hx.ne'
    calc
      x * sin B = y * sin A := heq
      _ = x * (y * sin (A + B)) := by rw [← hs]; ring

lemma volume_logRatios (s : Set Plane) (hs : MeasurableSet s) (hsub : s ⊆ angleDomain)
    (hinj : InjOn logRatios angleDomain) : volume (logRatios '' s) = volume s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun p hp => (logRatios_deriv p (hsub hp)).hasFDerivWithinAt) (hinj.mono hsub)]
  calc
    _ = ∫⁻ p in s, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hs
      intro p hp
      simp [jac_det p (hsub hp)]
    _ = _ := by simp

def TriangleLE (x y z : ℝ) : Prop :=
  x ≤ y + z ∧ y ≤ z + x ∧ z ≤ x + y

def TriangleLT (x y z : ℝ) : Prop :=
  x < y + z ∧ y < z + x ∧ z < x + y

def angleEvent (a : ℝ) : Set Plane :=
  {p ∈ angleDomain | TriangleLE (sideRatios p 0 ^ a) (sideRatios p 1 ^ a) 1}

lemma angleEvent_measurable (a : ℝ) : MeasurableSet (angleEvent a) := by
  have h (i : Fin 2) : Measurable (fun p : Plane => sideRatios p i ^ a) :=
    ((Real.continuous_sin.measurable.comp (measurable_pi_apply i)).div
      (Real.continuous_sin.measurable.comp ((measurable_pi_apply 0).add
        (measurable_pi_apply 1)))).pow_const a
  exact angleDomain_measurable.inter
    ((measurableSet_le (h 0) ((h 1).add measurable_const)).inter
      ((measurableSet_le (h 1) (measurable_const.add (h 0))).inter
        (measurableSet_le measurable_const ((h 0).add (h 1)))))

lemma triangle_rpow_lt {x y z a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : b < a) (hb : 0 < b) (h : x ^ a ≤ y ^ a + z ^ a) :
    x ^ b < y ^ b + z ^ b := by
  rcases le_or_gt x y with hxy | hxy
  · have := Real.rpow_le_rpow hx.le hxy hb.le
    linarith [Real.rpow_pos_of_pos hz b]
  rcases le_or_gt x z with hxz | hxz
  · have := Real.rpow_le_rpow hx.le hxz hb.le
    linarith [Real.rpow_pos_of_pos hy b]
  have h1 := Real.rpow_lt_rpow_of_exponent_gt (div_pos hy hx) ((div_lt_one hx).2 hxy) hab
  have h2 := Real.rpow_lt_rpow_of_exponent_gt (div_pos hz hx) ((div_lt_one hx).2 hxz) hab
  rw [Real.div_rpow hy.le hx.le, Real.div_rpow hy.le hx.le] at h1
  rw [Real.div_rpow hz.le hx.le, Real.div_rpow hz.le hx.le] at h2
  have h3 : 1 ≤ y ^ a / x ^ a + z ^ a / x ^ a := by
    rw [← add_div, le_div_iff₀ (Real.rpow_pos_of_pos hx a), one_mul]
    exact h
  have h4 : 1 < y ^ b / x ^ b + z ^ b / x ^ b := by linarith
  rwa [← add_div, lt_div_iff₀ (Real.rpow_pos_of_pos hx b), one_mul] at h4

lemma triangle_rpow_strict {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hab : b < a) (hb : 0 < b) (h : TriangleLE (x ^ a) (y ^ a) 1) :
    TriangleLT (x ^ b) (y ^ b) 1 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  exact ⟨by simpa using triangle_rpow_lt hx hy h1 hab hb (by simpa using h.1),
    by simpa using triangle_rpow_lt hy h1 hx hab hb (by simpa using h.2.1),
    by simpa using triangle_rpow_lt h1 hx hy hab hb (by simpa using h.2.2)⟩

lemma powered_logRatios_subset (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    b • (logRatios '' angleEvent a) ⊆ logRatios '' angleDomain := by
  rw [← image_smul]
  rintro w ⟨v, ⟨p, hp, rfl⟩, rfl⟩
  have hx := sideRatios_pos hp.1 0
  have hy := sideRatios_pos hp.1 1
  have h := triangle_rpow_strict hx hy hab hb hp.2
  obtain ⟨q, hq, hq0, hq1⟩ := exists_angles _ _ (Real.rpow_pos_of_pos hx b)
    (Real.rpow_pos_of_pos hy b) h.2.2 (by linarith [h.1]) h.2.1
  refine ⟨q, hq, ?_⟩
  funext i
  have hi : sideRatios q i = sideRatios p i ^ b := by
    fin_cases i
    exacts [hq0, hq1]
  apply neg_injective
  apply Real.exp_injective
  rw [exp_neg_logRatios hq, hi, ← exp_neg_logRatios hp.1, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  congr 1
  change -logRatios p i * b = -(b * logRatios p i)
  ring

lemma finrank_plane : Module.finrank ℝ Plane = 2 := by simp [Plane]

lemma volume_angleEvent_le (a : ℝ) (ha : 0 < a) :
    volume (angleEvent a) ≤ volume angleDomain / ENNReal.ofReal (a ^ 2) := by
  have hfinite : ENNReal.ofReal (a ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpos : ENNReal.ofReal (a ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.le_div_iff_mul_le (.inl hpos) (.inl hfinite)).2
  have hb (b : ℝ) (hb : 0 < b) (hab : b < a) :
      volume (angleEvent a) * ENNReal.ofReal (b ^ 2) ≤ volume angleDomain := by
    have h := measure_mono (μ := (volume : Measure Plane)) (powered_logRatios_subset a b hb hab)
    rw [addHaar_smul, finrank_plane, abs_of_nonneg (sq_nonneg _),
      volume_logRatios _ (angleEvent_measurable _) (fun _ hp => hp.1) logRatios_inj,
      volume_logRatios _ angleDomain_measurable (fun _ hp => hp) logRatios_inj, mul_comm] at h
    exact h
  have hcont : Continuous fun b : ℝ => ENNReal.ofReal (b ^ 2) :=
    ENNReal.continuous_ofReal.comp (continuous_id.pow 2)
  have he : ∀ᶠ b in nhdsWithin a (Iio a), 0 < b ∧ b < a :=
    (eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.eventually_mem ha)).and
      self_mem_nhdsWithin
  have hc : Filter.Tendsto (fun b : ℝ => volume (angleEvent a) * ENNReal.ofReal (b ^ 2))
      (nhdsWithin a (Iio a)) (nhds (volume (angleEvent a) * ENNReal.ofReal (a ^ 2))) :=
    ENNReal.Tendsto.const_mul (hcont.continuousAt.continuousWithinAt.tendsto) (.inl hpos)
  exact le_of_tendsto hc (he.mono fun b hb' => hb b hb'.1 hb'.2)

lemma volume_angleDomain_le :
    volume angleDomain ≤ ENNReal.ofReal (π ^ 2 / 2) := by
  let c : Plane := fun _ => π / 2
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.homothety c (-1 : ℝ)
  let box : Set Plane := Set.pi univ (fun _ => Ioo 0 π)
  have f_apply (p : Plane) (i : Fin 2) : f p i = π - p i := by
    change (-1 : ℝ) * (p i - π / 2) + π / 2 = π - p i
    ring
  have hdis : Disjoint angleDomain (f '' angleDomain) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨h0, h1, hsum⟩ ⟨p, hp, rfl⟩
    rw [f_apply, f_apply] at hsum
    linarith [hp.2.2]
  have hbox : angleDomain ∪ f '' angleDomain ⊆ box := by
    rintro p (hp | ⟨q, hq, rfl⟩) i hi
    · exact ⟨angle_pos hp i, angle_lt hp i⟩
    · rw [f_apply]
      exact ⟨by linarith [angle_lt hq i], by linarith [angle_pos hq i]⟩
  have hvol : volume (f '' angleDomain) = volume angleDomain := by
    simp [f]
  have h : volume angleDomain + volume angleDomain ≤ ENNReal.ofReal (π ^ 2) := calc
    _ = volume (angleDomain ∪ f '' angleDomain) := by
      rw [union_comm, measure_union hdis.symm angleDomain_measurable, hvol]
    _ ≤ volume box := measure_mono hbox
    _ = _ := by
      change volume (Set.pi univ (fun _ : Fin 2 => Ioo 0 π)) = _
      rw [MeasureTheory.volume_pi_pi]
      simp [Real.volume_Ioo, ENNReal.ofReal_pow Real.pi_pos.le]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  apply (ENNReal.le_div_iff_mul_le (by simp) (by simp)).2
  simpa only [mul_two] using h

lemma volume_angleEvent_bound (a : ℝ) (ha : 0 < a) :
    volume (angleEvent a) ≤ ENNReal.ofReal (π ^ 2 / (2 * a ^ 2)) := by
  refine (volume_angleEvent_le a ha).trans ((ENNReal.div_le_div_right volume_angleDomain_le _).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos (show 0 < a ^ 2 by positivity)]
  congr 1
  ring

lemma triangleLE_swap (x y z : ℝ) : TriangleLE x y z ↔ TriangleLE y x z := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact
    ⟨by linarith, by linarith, by linarith⟩

lemma triangleLE_rotate (x y z : ℝ) : TriangleLE x y z ↔ TriangleLE y z x := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact
    ⟨by linarith, by linarith, by linarith⟩

lemma triangleLE_mul {x y z k : ℝ} (hk : 0 < k) :
    TriangleLE (k * x) (k * y) (k * z) ↔ TriangleLE x y z := by
  unfold TriangleLE
  simp only [← mul_add, mul_le_mul_iff_right₀ hk]

def angleBox {n : ℕ} : Set (Fin n → ℝ) := Set.pi univ (fun _ => Ico 0 (2 * π))

def anchored (a : ℝ) : Set Plane :=
  {u | TriangleLE (chord 0 (u 0) ^ a) (chord (u 0) (u 1) ^ a) (chord 0 (u 1) ^ a)}

lemma chord_sym (x y : ℝ) : chord x y = chord y x := by
  rw [chord, chord, show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg, abs_neg]

lemma ordered_mem_angleEvent {a x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < 2 * π)
    (h : TriangleLE (chord 0 x ^ a) (chord x y ^ a) (chord 0 y ^ a)) :
    ![x / 2, (y - x) / 2] ∈ angleEvent a := by
  let p : Plane := ![x / 2, (y - x) / 2]
  have h0 : p 0 = x / 2 := rfl
  have h1 : p 1 = (y - x) / 2 := rfl
  have hs : p 0 + p 1 = y / 2 := by rw [h0, h1]; ring
  have hp : p ∈ angleDomain := by
    change 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < π
    rw [h0, h1]
    constructor
    · linarith
    constructor <;> linarith
  have hsp := angle_sin_sum_pos hp
  have he0 : chord 0 x = 2 * sin (p 0) := by
    rw [chord, h0, show (0 - x) / 2 = -(x / 2) by ring, sin_neg, abs_neg]
    exact congrArg (2 * ·) (abs_of_pos (by simpa only [h0] using angle_sin_pos hp 0))
  have he1 : chord x y = 2 * sin (p 1) := by
    rw [chord, h1, show (x - y) / 2 = -((y - x) / 2) by ring, sin_neg, abs_neg]
    exact congrArg (2 * ·) (abs_of_pos (by simpa only [h1] using angle_sin_pos hp 1))
  have hes : chord 0 y = 2 * sin (p 0 + p 1) := by
    rw [chord, hs, show (0 - y) / 2 = -(y / 2) by ring, sin_neg, abs_neg]
    exact congrArg (2 * ·) (abs_of_pos (by simpa only [hs] using hsp))
  rw [he0, he1, hes] at h
  have he (i : Fin 2) : 2 * sin (p i) = (2 * sin (p 0 + p 1)) * sideRatios p i := by
    unfold sideRatios
    field_simp
  rw [he 0, he 1, Real.mul_rpow (by positivity) (sideRatios_pos hp 0).le,
    Real.mul_rpow (by positivity) (sideRatios_pos hp 1).le] at h
  have hk : 0 < (2 * sin (p 0 + p 1)) ^ a := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨hp, (triangleLE_mul hk).1 (by simpa only [mul_one] using h)⟩

def matPlane (M : Matrix (Fin 2) (Fin 2) ℝ) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin' M

lemma volume_matPlane (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Set Plane) :
    volume (matPlane M '' s) = ENNReal.ofReal |M.det| * volume s := by
  rw [matPlane, addHaar_image_linearMap, LinearMap.det_toLin']

lemma anchored_volume_le (a : ℝ) :
    volume (anchored a ∩ angleBox) ≤ 8 * volume (angleEvent a) := by
  let m₁ := matPlane !![(2 : ℝ), 0; 2, 2]
  let m₂ := matPlane !![(2 : ℝ), 2; 2, 0]
  let z₁ := matPlane !![(0 : ℝ), 0; 1, 0]
  let z₂ := matPlane !![(1 : ℝ), 0; 0, 0]
  let z₃ := matPlane !![(1 : ℝ), 0; 1, 0]
  have hz₁ : volume (z₁ '' univ) = 0 := by
    dsimp only [z₁]; rw [volume_matPlane]; norm_num [Matrix.det_fin_two]
  have hz₂ : volume (z₂ '' univ) = 0 := by
    dsimp only [z₂]; rw [volume_matPlane]; norm_num [Matrix.det_fin_two]
  have hz₃ : volume (z₃ '' univ) = 0 := by
    dsimp only [z₃]; rw [volume_matPlane]; norm_num [Matrix.det_fin_two]
  have hm₁ : volume (m₁ '' angleEvent a) = 4 * volume (angleEvent a) := by
    dsimp only [m₁]; rw [volume_matPlane]; norm_num [Matrix.det_fin_two]
  have hm₂ : volume (m₂ '' angleEvent a) = 4 * volume (angleEvent a) := by
    dsimp only [m₂]; rw [volume_matPlane]; norm_num [Matrix.det_fin_two]
  have hsub : anchored a ∩ angleBox ⊆
      (m₁ '' angleEvent a ∪ m₂ '' angleEvent a) ∪
        (z₁ '' univ ∪ (z₂ '' univ ∪ z₃ '' univ)) := by
    rintro u ⟨hu, hb⟩
    have hu0 := hb 0 (mem_univ _)
    have hu1 := hb 1 (mem_univ _)
    have hvec (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) (i : Fin 2) :
        matPlane M ![x, y] i = M i 0 * x + M i 1 * y := by
      simp [matPlane, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases eq_or_lt_of_le hu0.1 with h0 | h0
    · right; left
      refine ⟨![u 1, 0], mem_univ _, ?_⟩
      funext i
      fin_cases i <;> simp [z₁, hvec, ← h0]
    rcases eq_or_lt_of_le hu1.1 with h1 | h1
    · right; right; left
      refine ⟨![u 0, 0], mem_univ _, ?_⟩
      funext i
      fin_cases i <;> simp [z₂, hvec, ← h1]
    rcases lt_trichotomy (u 0) (u 1) with h | h | h
    · left; left
      refine ⟨![u 0 / 2, (u 1 - u 0) / 2], ordered_mem_angleEvent h0 h hu1.2 hu, ?_⟩
      funext i
      fin_cases i <;> simp [m₁, hvec] <;> ring
    · right; right; right
      refine ⟨![u 0, 0], mem_univ _, ?_⟩
      funext i
      fin_cases i <;> simp [z₃, hvec, ← h]
    · have hrev : TriangleLE (chord 0 (u 1) ^ a) (chord (u 1) (u 0) ^ a) (chord 0 (u 0) ^ a) := by
        rw [chord_sym (u 1) (u 0)]
        exact ⟨by linarith [hu.2.2], by linarith [hu.2.1], by linarith [hu.1]⟩
      left; right
      refine ⟨![u 1 / 2, (u 0 - u 1) / 2], ordered_mem_angleEvent h1 h hu0.2 hrev, ?_⟩
      funext i
      fin_cases i <;> simp [m₂, hvec] <;> ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hz : volume (z₁ '' univ ∪ (z₂ '' univ ∪ z₃ '' univ)) = 0 := by
    have h := (measure_union_le (μ := (volume : Measure Plane)) (z₂ '' univ) (z₃ '' univ))
    rw [hz₂, hz₃, add_zero, nonpos_iff_eq_zero] at h
    have h' := measure_union_le (μ := (volume : Measure Plane)) (z₁ '' univ) (z₂ '' univ ∪ z₃ '' univ)
    rwa [hz₁, h, add_zero, nonpos_iff_eq_zero] at h'
  rw [hz, add_zero]
  refine (measure_union_le _ _).trans_eq ?_
  rw [hm₁, hm₂, ← add_mul]
  norm_num

abbrev Ang := AddCircle (2 * π)

instance angPos : Fact (0 < 2 * π) := ⟨by positivity⟩

def repr (t : Ang) : ℝ := ((AddCircle.equivIco (2 * π) 0 t : Ico 0 (0 + 2 * π)) : ℝ)

lemma repr_measurable : Measurable repr :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) 0).measurable

lemma repr_coe (t : Ang) : (repr t : Ang) = t :=
  (AddCircle.equivIco (2 * π) 0).symm_apply_apply t

lemma repr_of_mem {x : ℝ} (h : x ∈ Ico 0 (2 * π)) : repr (x : Ang) = x := by
  unfold repr
  rw [AddCircle.equivIco_coe_eq (by simpa only [zero_add] using h : x ∈ Ico 0 (0 + 2 * π))]

lemma chord_congr {x y u v : ℝ} (h : ((x - y : ℝ) : Ang) = ((u - v : ℝ) : Ang)) :
    chord x y = chord u v := by
  unfold chord
  congr 1
  change ((x - y : ℝ) : Real.Angle) = ((u - v : ℝ) : Real.Angle) at h
  have hh : (2 : ℕ) • (((x - y) / 2 : ℝ) : Real.Angle) =
      (2 : ℕ) • (((u - v) / 2 : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_nsmul, ← Real.Angle.coe_nsmul]
    simpa only [two_nsmul, show (x - y) / 2 + (x - y) / 2 = x - y by ring,
      show (u - v) / 2 + (u - v) / 2 = u - v by ring] using h
  exact Real.Angle.abs_sin_eq_of_two_nsmul_eq hh

def q {n : ℕ} (p : Fin n → ℝ) : Fin n → Ang := fun i => (p i : Ang)

lemma q_preserving (n : ℕ) :
    MeasurePreserving (@q n) ((volume : Measure (Fin n → ℝ)).restrict angleBox) volume := by
  unfold angleBox
  change MeasurePreserving (@q n) ((Measure.pi (fun _ => volume)).restrict _) (Measure.pi (fun _ => volume))
  rw [Measure.restrict_pi_pi]
  apply measurePreserving_pi
  intro i
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * π) 0

lemma volume_preimage_q {n : ℕ} {S : Set (Fin n → Ang)} (hS : MeasurableSet S) :
    volume (q ⁻¹' S ∩ angleBox) = volume S := by
  rw [← Measure.restrict_apply ((q_preserving n).measurable hS), ← (q_preserving n).map_eq,
    Measure.map_apply (q_preserving n).measurable hS]

def circleAnchor (a : ℝ) : Set (Fin 2 → Ang) :=
  (fun t i => repr (t i)) ⁻¹' anchored a

lemma anchored_measurable (a : ℝ) : MeasurableSet (anchored a) := by
  have hm (f g : Plane → ℝ) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun u => chord (f u) (g u) ^ a) := by
    unfold chord
    exact (measurable_const.mul (Real.continuous_sin.measurable.comp
      ((hf.sub hg).div_const 2)).abs).pow_const a
  exact (measurableSet_le (hm _ _ measurable_const (measurable_pi_apply 0))
      ((hm _ _ (measurable_pi_apply 0) (measurable_pi_apply 1)).add
        (hm _ _ measurable_const (measurable_pi_apply 1)))).inter
    ((measurableSet_le (hm _ _ (measurable_pi_apply 0) (measurable_pi_apply 1))
      ((hm _ _ measurable_const (measurable_pi_apply 1)).add
        (hm _ _ measurable_const (measurable_pi_apply 0)))).inter
      (measurableSet_le (hm _ _ measurable_const (measurable_pi_apply 1))
        ((hm _ _ measurable_const (measurable_pi_apply 0)).add
          (hm _ _ (measurable_pi_apply 0) (measurable_pi_apply 1)))))

lemma circleAnchor_measurable (a : ℝ) : MeasurableSet (circleAnchor a) :=
  (measurable_pi_iff.mpr (fun i => repr_measurable.comp (measurable_pi_apply i)))
    (anchored_measurable a)

lemma circleAnchor_volume (a : ℝ) :
    volume (circleAnchor a) = volume (anchored a ∩ angleBox) := by
  rw [← volume_preimage_q (circleAnchor_measurable a)]
  congr 1
  ext u
  constructor <;> rintro ⟨hu, hb⟩
  · have he : (fun i => repr (q u i)) = u :=
      funext fun i => repr_of_mem (hb i (mem_univ i))
    have hh : (fun i => repr (q u i)) ∈ anchored a := hu
    exact ⟨he ▸ hh, hb⟩
  · have he : (fun i => repr (q u i)) = u :=
      funext fun i => repr_of_mem (hb i (mem_univ i))
    refine ⟨?_, hb⟩
    change (fun i => repr (q u i)) ∈ anchored a
    rwa [he]

def anchorMap (t : Fin 3 → Ang) : Fin 2 → Ang := fun i => t i.succ - t 0

lemma anchor_preserving :
    MeasurePreserving (fun t : Fin 3 → Ang => (t 0, anchorMap t)) volume
      ((volume : Measure Ang).prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ang) 0
  have he : MeasurePreserving e volume
      ((volume : Measure Ang).prod (volume : Measure (Fin 2 → Ang))) :=
    volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving
      (fun p : Ang × (Fin 2 → Ang) => (p.1, p.2 - (fun _ => p.1)))
      ((volume : Measure Ang).prod (volume : Measure (Fin 2 → Ang)))
      ((volume : Measure Ang).prod (volume : Measure (Fin 2 → Ang))) := by
    refine (MeasurePreserving.id (volume : Measure Ang)).skew_product
      (g := fun (t : Ang) (p : Fin 2 → Ang) => p - fun _ => t) ?_ ?_
    · exact measurable_snd.sub (measurable_pi_iff.mpr fun _ => measurable_fst)
    · exact Filter.Eventually.of_forall fun t => map_sub_right_eq_self volume (fun _ => t)
  exact hg.comp he

lemma anchor_preimage_volume (S : Set (Fin 2 → Ang)) (hS : MeasurableSet S) :
    volume (anchorMap ⁻¹' S) = ENNReal.ofReal (2 * π) * volume S := by
  have hm : MeasurableSet ((univ : Set Ang) ×ˢ S) := MeasurableSet.prod MeasurableSet.univ hS
  have h := anchor_preserving
  rw [← AddCircle.measure_univ (2 * π), ← Measure.prod_prod, ← h.map_eq,
    Measure.map_apply h.measurable hm]
  congr 1
  ext t
  simp

lemma anchor_chords (θ : Fin 3 → ℝ) :
    let u : Plane := fun i => repr (anchorMap (q θ) i)
    chord 0 (u 0) = chord (θ 0) (θ 1) ∧
      chord (u 0) (u 1) = chord (θ 1) (θ 2) ∧
      chord 0 (u 1) = chord (θ 0) (θ 2) := by
  dsimp only
  have he (i : Fin 2) : ((repr (anchorMap (q θ) i) : ℝ) : Ang) = (θ i.succ : Ang) - (θ 0 : Ang) :=
    repr_coe _
  refine ⟨chord_congr ?_, chord_congr ?_, chord_congr ?_⟩
  all_goals
    simp only [AddCircle.coe_sub, AddCircle.coe_zero, he]
    abel_nf <;> exact add_comm _ _

lemma event_triangle (a : ℝ) (ha : 0 ≤ a) (θ : Fin 3 → ℝ)
    (h : Event (a : ℂ) θ) :
    TriangleLE (chord (θ 0) (θ 1) ^ a) (chord (θ 1) (θ 2) ^ a) (chord (θ 0) (θ 2) ^ a) := by
  let A := chord (θ 0) (θ 1)
  let B := chord (θ 0) (θ 2)
  let C := chord (θ 1) (θ 2)
  have hA : 0 ≤ A := chord_nonneg _ _
  have hB : 0 ≤ B := chord_nonneg _ _
  have hC : 0 ≤ C := chord_nonneg _ _
  change (if A ≤ C ∧ B ≤ C then Holds (a : ℂ) A B C else
    if A ≤ B then Holds (a : ℂ) A C B else Holds (a : ℂ) B C A) at h
  change TriangleLE (A ^ a) (C ^ a) (B ^ a)
  have hpA := Real.rpow_nonneg hA a
  have hpB := Real.rpow_nonneg hB a
  have hpC := Real.rpow_nonneg hC a
  split_ifs at h with hlarge hAB
  · have hh := (holds_real_iff a _ _ _ hA hB hC).1 h
    exact ⟨by linarith [Real.rpow_le_rpow hA hlarge.1 ha],
      by linarith, by linarith [Real.rpow_le_rpow hB hlarge.2 ha]⟩
  · have hCB : C ≤ B := by
      by_contra! hCB
      exact hlarge ⟨hAB.trans hCB.le, hCB.le⟩
    have hh := (holds_real_iff a _ _ _ hA hC hB).1 h
    exact ⟨by linarith [Real.rpow_le_rpow hA hAB ha],
      by linarith [Real.rpow_le_rpow hC hCB ha], hh⟩
  · have hBA := le_of_lt (lt_of_not_ge hAB)
    have hCA : C ≤ A := by
      by_contra! hCA
      exact hlarge ⟨hCA.le, hBA.trans hCA.le⟩
    have hh := (holds_real_iff a _ _ _ hB hC hA).1 h
    exact ⟨by linarith, by linarith [Real.rpow_le_rpow hC hCA ha],
      by linarith [Real.rpow_le_rpow hB hBA ha]⟩

lemma real_formula (a : ℝ) (ha : 1 ≤ a) :
    volume {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ≤
      ENNReal.ofReal ((2 * π) ^ 3 / a ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hs : {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ⊆
      q ⁻¹' (anchorMap ⁻¹' circleAnchor a) ∩ angleBox := by
    rintro θ ⟨hb, he⟩
    refine ⟨?_, fun i _ => hb i⟩
    change TriangleLE (chord 0 (repr (anchorMap (q θ) 0)) ^ a)
      (chord (repr (anchorMap (q θ) 0)) (repr (anchorMap (q θ) 1)) ^ a)
      (chord 0 (repr (anchorMap (q θ) 1)) ^ a)
    obtain ⟨h0, h1, h2⟩ := anchor_chords θ
    rw [h0, h1, h2]
    exact event_triangle a ha0.le θ he
  have hm : MeasurableSet (anchorMap ⁻¹' circleAnchor a) :=
    ((measurable_snd.comp anchor_preserving.measurable) : Measurable anchorMap)
      (circleAnchor_measurable a)
  refine (measure_mono hs).trans ?_
  rw [volume_preimage_q hm, anchor_preimage_volume _ (circleAnchor_measurable a), circleAnchor_volume]
  calc
    _ ≤ ENNReal.ofReal (2 * π) * (8 * volume (angleEvent a)) :=
      mul_le_mul' le_rfl (anchored_volume_le a)
    _ ≤ ENNReal.ofReal (2 * π) * (8 * ENNReal.ofReal (π ^ 2 / (2 * a ^ 2))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (volume_angleEvent_bound a ha0))
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
      congr 1
      ring


end

lemma holds_cpx_iff (a b x y z : ℝ) (ha : 1 ≤ a) (hz : 0 ≤ z) :
    Holds ((a : ℂ) + (b : ℂ) * Complex.I) x y z ↔
      z ^ a ≤ ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (y : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  unfold Holds
  rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hz (by simp; linarith)]
  simp

lemma chord_cont : Continuous fun p : ℝ × ℝ => chord p.1 p.2 := by
  unfold chord; fun_prop

/-- The point: an inscribed triangle with chords `2 sin t < 2 cos (t/2) = 2 cos (t/2)` and
`b log (cos (t/2) / sin t) = π`. -/
lemma good_t (b : ℝ) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ π / 3 ∧ b * Real.log (Real.cos (t / 2) / Real.sin t) = π := by
  set t1 := min (π / 3) ((1 / 2) * Real.exp (-(π / b))) with ht1
  have ht1pos : 0 < t1 := lt_min (by positivity) (by positivity)
  have ht1le : t1 ≤ π / 3 := min_le_left _ _
  have hsin : ∀ t, 0 < t → t ≤ π / 3 → 0 < Real.sin t := fun t h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcos : ∀ t, 0 < t → t ≤ π / 3 → 0 < Real.cos (t / 2) := fun t h1 h2 =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let g : ℝ → ℝ := fun t => b * Real.log (Real.cos (t / 2) / Real.sin t)
  have hg : ContinuousOn g (Set.Icc t1 (π / 3)) := by
    intro t ht
    have h1 := hsin t (by linarith [ht.1]) ht.2
    have h2 := hcos t (by linarith [ht.1]) ht.2
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt (fun t => Real.cos (t / 2) / Real.sin t) t := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop) h1.ne'
    exact (this.log (div_pos h2 h1).ne').const_mul b
  have hgb : g (π / 3) = 0 := by
    simp only [g]
    rw [show π / 3 / 2 = π / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_three, div_self
      (by positivity), Real.log_one, mul_zero]
  have hga : π ≤ g t1 := by
    simp only [g]
    have h1 := hsin t1 ht1pos ht1le
    have h2 : 1 / 2 ≤ Real.cos (t1 / 2) := by
      have : Real.cos (π / 3) ≤ Real.cos (t1 / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at this; exact this
    have h3 : Real.sin t1 ≤ t1 := Real.sin_le ht1pos.le
    have h4 : t1 ≤ (1 / 2) * Real.exp (-(π / b)) := min_le_right _ _
    have h5 : Real.exp (π / b) ≤ Real.cos (t1 / 2) / Real.sin t1 := by
      rw [le_div_iff₀ h1]
      have : Real.exp (π / b) * Real.exp (-(π / b)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (π / b), Real.exp_pos (-(π / b))]
    have h6 := Real.log_le_log (Real.exp_pos _) h5
    rw [Real.log_exp] at h6
    have := mul_le_mul_of_nonneg_left h6 hb.le
    rw [mul_div_cancel₀ _ hb.ne'] at this
    exact this
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' ht1le hg ⟨by rw [hgb]; positivity, hga⟩
  exact ⟨t, by linarith [ht.1], ht.2, hgt⟩

/-- The point of the strict set: all six strict inequalities hold there. -/
lemma point_facts (a b : ℝ) (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ θs : Fin 3 → ℝ, (∀ i, θs i ∈ Set.Ioo 0 (2 * π)) ∧
      0 < chord (θs 0) (θs 1) ∧ 0 < chord (θs 0) (θs 2) ∧ 0 < chord (θs 1) (θs 2) ∧
      chord (θs 0) (θs 1) < chord (θs 0) (θs 2) ∧ chord (θs 0) (θs 1) < chord (θs 1) (θs 2) ∧
      chord (θs 1) (θs 2) ^ a < chord (θs 0) (θs 1) ^ a + chord (θs 0) (θs 2) ^ a ∧
      chord (θs 0) (θs 2) ^ a < chord (θs 0) (θs 1) ^ a + chord (θs 1) (θs 2) ^ a ∧
      ‖(chord (θs 0) (θs 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (chord (θs 0) (θs 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ < chord (θs 1) (θs 2) ^ a ∧
      ‖(chord (θs 0) (θs 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) +
        (chord (θs 1) (θs 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
          chord (θs 0) (θs 2) ^ a := by
  obtain ⟨t, ht0, ht3, htπ⟩ := good_t b hb
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let θs : Fin 3 → ℝ := ![π / 2 - t, π / 2 + t, 3 * π / 2]
  have q0 : θs 0 = π / 2 - t := rfl
  have q1 : θs 1 = π / 2 + t := rfl
  have q2 : θs 2 = 3 * π / 2 := rfl
  have hA : chord (θs 0) (θs 1) = 2 * Real.sin t := by
    rw [chord, q0, q1, show (π / 2 - t - (π / 2 + t)) / 2 = -t by ring, Real.sin_neg, abs_neg,
      abs_of_pos hsin]
  have hB : chord (θs 0) (θs 2) = 2 * Real.cos (t / 2) := by
    rw [chord, q0, q2, show (π / 2 - t - 3 * π / 2) / 2 = -(t / 2 + π / 2) by ring, Real.sin_neg,
      abs_neg, Real.sin_add_pi_div_two, abs_of_pos hcos]
  have hC : chord (θs 1) (θs 2) = 2 * Real.cos (t / 2) := by
    rw [chord, q1, q2, show (π / 2 + t - 3 * π / 2) / 2 = t / 2 - π / 2 by ring,
      Real.sin_sub_pi_div_two, abs_neg, abs_of_pos hcos]
  set A0 := 2 * Real.sin t
  set B0 := 2 * Real.cos (t / 2)
  have hA0 : 0 < A0 := by positivity
  have hratio : B0 / A0 = Real.cos (t / 2) / Real.sin t := by
    simp only [A0, B0]; field_simp
  have hAB : A0 < B0 := by
    have h1 : 0 < Real.log (B0 / A0) := by
      rw [hratio]
      by_contra h
      rw [not_lt] at h
      have := mul_nonpos_of_nonneg_of_nonpos hb.le h
      linarith
    have h2 : 1 < B0 / A0 := by
      by_contra h
      rw [not_lt] at h
      have := Real.log_nonpos (div_pos (by positivity) hA0).le h
      linarith
    rwa [one_lt_div hA0] at h2
  have hnorm := norm_cpow_sum a b A0 B0 ha hA0 hAB (by rw [hratio]; exact htπ)
  have hApow := Real.rpow_pos_of_pos hA0 a
  refine ⟨θs, ?_, ?_⟩
  · intro i
    fin_cases i
    · show θs 0 ∈ Set.Ioo 0 (2 * π)
      rw [q0]; constructor <;> linarith
    · show θs 1 ∈ Set.Ioo 0 (2 * π)
      rw [q1]; constructor <;> linarith
    · show θs 2 ∈ Set.Ioo 0 (2 * π)
      rw [q2]; constructor <;> linarith
  rw [hA, hB, hC, hnorm]
  refine ⟨hA0, by linarith, by linarith, hAB, hAB, by linarith, by linarith, by linarith,
    by linarith⟩

lemma strict_set (a b : ℝ) (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ D : Set (Fin 3 → ℝ), MeasurableSet D ∧ 0 < volume D ∧
      D ⊆ {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ∧
      ∀ θ ∈ D, ¬ Event ((a : ℂ) + (b : ℂ) * Complex.I) θ := by
  obtain ⟨θs, hbox, hA', hB', hC', f1, f2, f3, f4, f5, f6⟩ := point_facts a b ha hb
  -- continuity of the six quantities at θs
  have hc01 : Continuous fun θ : Fin 3 → ℝ => chord (θ 0) (θ 1) := by
    unfold chord; fun_prop
  have hc02 : Continuous fun θ : Fin 3 → ℝ => chord (θ 0) (θ 2) := by
    unfold chord; fun_prop
  have hc12 : Continuous fun θ : Fin 3 → ℝ => chord (θ 1) (θ 2) := by
    unfold chord; fun_prop
  have hslit : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.2 hx
  have hcpx : ∀ f g : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous g → 0 < f θs → 0 < g θs →
      ContinuousAt (fun θ => ‖(f θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (g θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖) θs := by
    intro f g hf hg hf0 hg0
    have h1 : ContinuousAt (fun θ => (f θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)) θs :=
      (Complex.continuous_ofReal.comp hf).continuousAt.cpow continuousAt_const (hslit _ hf0)
    have h2 : ContinuousAt (fun θ => (g θ : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)) θs :=
      (Complex.continuous_ofReal.comp hg).continuousAt.cpow continuousAt_const (hslit _ hg0)
    exact (h1.add h2).norm
  have hrp : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous fun θ => f θ ^ a := fun f hf =>
    hf.rpow_const fun _ => Or.inr (by linarith)
  have e1 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 1) < chord (θ 0) (θ 2) :=
    hc01.continuousAt.eventually_lt hc02.continuousAt f1
  have e2 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 1) < chord (θ 1) (θ 2) :=
    hc01.continuousAt.eventually_lt hc12.continuousAt f2
  have e3 : ∀ᶠ θ in nhds θs, chord (θ 1) (θ 2) ^ a <
      chord (θ 0) (θ 1) ^ a + chord (θ 0) (θ 2) ^ a :=
    (hrp _ hc12).continuousAt.eventually_lt ((hrp _ hc01).add (hrp _ hc02)).continuousAt f3
  have e4 : ∀ᶠ θ in nhds θs, chord (θ 0) (θ 2) ^ a <
      chord (θ 0) (θ 1) ^ a + chord (θ 1) (θ 2) ^ a :=
    (hrp _ hc02).continuousAt.eventually_lt ((hrp _ hc01).add (hrp _ hc12)).continuousAt f4
  have e5 : ∀ᶠ θ in nhds θs, ‖(chord (θ 0) (θ 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (chord (θ 0) (θ 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
      chord (θ 1) (θ 2) ^ a :=
    (hcpx _ _ hc01 hc02 hA' hB').eventually_lt (hrp _ hc12).continuousAt f5
  have e6 : ∀ᶠ θ in nhds θs, ‖(chord (θ 0) (θ 1) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (chord (θ 1) (θ 2) : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ <
      chord (θ 0) (θ 2) ^ a :=
    (hcpx _ _ hc01 hc12 hA' hC').eventually_lt (hrp _ hc02).continuousAt f6
  have e7 : ∀ᶠ θ in nhds θs, ∀ i, θ i ∈ Set.Ioo 0 (2 * π) := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (isOpen_Ioo.mem_nhds (hbox i))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  refine ⟨Metric.ball θs ε, measurableSet_ball, Metric.measure_ball_pos _ _ hε, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hball θ hθ
    refine ⟨fun i => Set.Ioo_subset_Ico_self (h7 i), ?_⟩
    unfold Event
    dsimp only
    split_ifs with hx hy
    · exact (holds_real_iff a _ _ _ (chord_nonneg _ _) (chord_nonneg _ _)
        (chord_nonneg _ _)).2 h3.le
    · exact (holds_real_iff a _ _ _ (chord_nonneg _ _) (chord_nonneg _ _)
        (chord_nonneg _ _)).2 h4.le
    · exact absurd h1.le hy
  · intro θ hθ hE
    obtain ⟨h1, h2, -, -, h5, h6, -⟩ := hball θ hθ
    unfold Event at hE
    dsimp only at hE
    split_ifs at hE with hx hy
    · rw [holds_cpx_iff a b _ _ _ ha (chord_nonneg _ _)] at hE
      linarith
    · rw [holds_cpx_iff a b _ _ _ ha (chord_nonneg _ _)] at hE
      linarith
    · exact hy h1.le

end OMA.P_mo_470136

open OMA.P_mo_470136 in
theorem OMA.solution : type_of% @OMA.S_mo_470136.main := by
  intro a b ha hb
  obtain ⟨D, hDm, hDpos, hDR, hDE⟩ := strict_set a b ha hb
  set E := {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
    OMA.S_mo_470136.Event ((a : ℂ) + (b : ℂ) * Complex.I) θ} with hE
  set R := {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi)) ∧
    OMA.S_mo_470136.Event (a : ℂ) θ} with hR
  have hER : E ⊆ R := fun θ h => ⟨h.1, event_mono a b ha θ h.2⟩
  have hdisj : Disjoint E D := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    exact hDE θ h2 h1.2
  have h1 : MeasureTheory.volume E + MeasureTheory.volume D ≤ MeasureTheory.volume R := by
    rw [← MeasureTheory.measure_union hdisj hDm]
    exact MeasureTheory.measure_mono (Set.union_subset hER hDR)
  have h2 := real_formula a ha
  have hEfin : MeasureTheory.volume E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((MeasureTheory.measure_mono hER).trans h2)
  have hlt : MeasureTheory.volume E < ENNReal.ofReal ((2 * Real.pi) ^ 3 / a ^ 2) :=
    calc MeasureTheory.volume E < MeasureTheory.volume E + MeasureTheory.volume D :=
          ENNReal.lt_add_right hEfin hDpos.ne'
      _ ≤ _ := h1
      _ ≤ _ := h2
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
  unfold OMA.S_mo_470136.prob
  rw [div_lt_iff₀ hpi]
  have := ENNReal.toReal_lt_of_lt_ofReal hlt
  calc _ < (2 * Real.pi) ^ 3 / a ^ 2 := this
    _ = 1 / a ^ 2 * (2 * Real.pi) ^ 3 := by ring
