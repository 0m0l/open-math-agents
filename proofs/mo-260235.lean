import OMAStatements.S_mo_260235
import Mathlib

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

namespace OMA.Aux260235

noncomputable def bd (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I • (∫ y : ℝ in c..d, f (b + y * I)) - I • (∫ y : ℝ in c..d, f (a + y * I))

noncomputable def edgeInv (a b c : ℝ) : ℂ :=
  (((Real.log (b ^ 2 + c ^ 2) - Real.log (a ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) -
    I * ((Real.arctan (b / c) - Real.arctan (a / c) : ℝ) : ℂ)

lemma ne_zero_of_im {x c : ℝ} (hc : c ≠ 0) : (x : ℂ) + c * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hc this

lemma deriv_eq (x c : ℝ) (hc : c ≠ 0) :
    ((((2 * x) / (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) - I * (((1 / c) / (1 + (x / c) ^ 2) : ℝ) : ℂ)
      = ((x : ℂ) + c * I)⁻¹ := by
  have hp : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h1 : ((((2 * x) / (x ^ 2 + c ^ 2)) / 2 : ℝ)) = x / (x ^ 2 + c ^ 2) := by
    field_simp
  have h2 : ((1 / c) / (1 + (x / c) ^ 2) : ℝ) = c / (x ^ 2 + c ^ 2) := by
    field_simp
    ring
  rw [h1, h2]
  symm
  apply inv_eq_of_mul_eq_one_left
  have hpc : ((x : ℂ) ^ 2 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma integral_edge_inv (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x : ℝ in a..b, ((x : ℂ) + c * I)⁻¹ = edgeInv a b c := by
  unfold edgeInv
  have key : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (((Real.log (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) -
      I * ((Real.arctan (x / c) : ℝ) : ℂ)) (((x : ℂ) + c * I)⁻¹) x := by
    intro x
    have hp : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    rw [← deriv_eq x c hc]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
        (((2 * x) / (x ^ 2 + c ^ 2)) / 2) x := by
      have := ((((hasDerivAt_pow 2 x)).add_const (c ^ 2)).log hp).div_const 2
      refine this.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / c)) ((1 / c) / (1 + (x / c) ^ 2)) x := by
      have := ((hasDerivAt_id x).div_const c).arctan
      refine this.congr_deriv ?_
      simp only [id]
      ring
    exact (h1.ofReal_comp).sub (h2.ofReal_comp.const_mul I)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => key x)]
  · push_cast
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x _
      exact ne_zero_of_im hc

lemma vert_inv (b y : ℝ) : ((b : ℂ) + y * I)⁻¹ = -I * ((y : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ := by
  have : (b : ℂ) + y * I = I * ((y : ℂ) + ((-b : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [this, mul_inv]
  have : I⁻¹ = -I := Complex.inv_I
  rw [this]

lemma arctan_add_inv_pos {u : ℝ} (hu : 0 < u) : Real.arctan u + Real.arctan (1 / u) = Real.pi / 2 := by
  rw [one_div, Real.arctan_inv_of_pos hu]
  ring

lemma arctan_add_inv_neg {u : ℝ} (hu : u < 0) :
    Real.arctan u + Real.arctan (1 / u) = -(Real.pi / 2) := by
  rw [one_div, Real.arctan_inv_of_neg hu]
  ring

theorem bd_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bd (fun z => z⁻¹) a b c d = 2 * Real.pi * I := by
  unfold bd
  simp only [smul_eq_mul]
  have e1 : ∫ y : ℝ in c..d, ((b : ℂ) + y * I)⁻¹ = -I * edgeInv c d (-b) := by
    simp_rw [vert_inv b]
    rw [intervalIntegral.integral_const_mul, integral_edge_inv c d (-b) (by linarith)]
  have e2 : ∫ y : ℝ in c..d, ((a : ℂ) + y * I)⁻¹ = -I * edgeInv c d (-a) := by
    simp_rw [vert_inv a]
    rw [intervalIntegral.integral_const_mul, integral_edge_inv c d (-a) (by linarith)]
  rw [e1, e2, integral_edge_inv a b c hc.ne, integral_edge_inv a b d hd.ne']
  unfold edgeInv
  -- arctan identities
  have t1 : Real.arctan (b / d) + Real.arctan (d / b) = Real.pi / 2 := by
    have := arctan_add_inv_pos (div_pos hb hd); rwa [one_div_div] at this
  have t2 : Real.arctan (b / c) + Real.arctan (c / b) = -(Real.pi / 2) := by
    have := arctan_add_inv_neg (div_neg_of_pos_of_neg hb hc); rwa [one_div_div] at this
  have t3 : Real.arctan (a / c) + Real.arctan (c / a) = Real.pi / 2 := by
    have := arctan_add_inv_pos (div_pos_of_neg_of_neg ha hc); rwa [one_div_div] at this
  have t4 : Real.arctan (a / d) + Real.arctan (d / a) = -(Real.pi / 2) := by
    have := arctan_add_inv_neg (div_neg_of_neg_of_pos ha hd); rwa [one_div_div] at this
  have n1 : Real.arctan (d / -b) = -Real.arctan (d / b) := by rw [div_neg, Real.arctan_neg]
  have n2 : Real.arctan (c / -b) = -Real.arctan (c / b) := by rw [div_neg, Real.arctan_neg]
  have n3 : Real.arctan (d / -a) = -Real.arctan (d / a) := by rw [div_neg, Real.arctan_neg]
  have n4 : Real.arctan (c / -a) = -Real.arctan (c / a) := by rw [div_neg, Real.arctan_neg]
  rw [n1, n2, n3, n4]
  have s1 : (-b) ^ 2 = b ^ 2 := by ring
  have s2 : (-a) ^ 2 = a ^ 2 := by ring
  rw [s1, s2, add_comm (d ^ 2) (b ^ 2), add_comm (d ^ 2) (a ^ 2), add_comm (c ^ 2) (b ^ 2),
    add_comm (c ^ 2) (a ^ 2)]
  generalize Real.arctan (b / c) = p1 at *
  generalize Real.arctan (c / b) = p2 at *
  generalize Real.arctan (a / c) = p3 at *
  generalize Real.arctan (c / a) = p4 at *
  generalize Real.arctan (b / d) = p5 at *
  generalize Real.arctan (d / b) = p6 at *
  generalize Real.arctan (a / d) = p7 at *
  generalize Real.arctan (d / a) = p8 at *
  generalize Real.log (a ^ 2 + c ^ 2) = q1
  generalize Real.log (b ^ 2 + c ^ 2) = q2
  generalize Real.log (a ^ 2 + d ^ 2) = q3
  generalize Real.log (b ^ 2 + d ^ 2) = q4
  apply Complex.ext
  · simp
    ring_nf
  · simp
    linear_combination t1 - t2 + t3 - t4


def edgeOK (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b ∧
  IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d ∧
  IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d

lemma ii_horiz (f : ℂ → ℂ) (a b c : ℝ) (S : Set ℂ) (hf : ContinuousOn f S)
    (hS : ∀ x ∈ [[a, b]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (by fun_prop) (fun x hx => hS x hx)

lemma ii_vert (f : ℂ → ℂ) (b c d : ℝ) (S : Set ℂ) (hf : ContinuousOn f S)
    (hS : ∀ y ∈ [[c, d]], (b : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (by fun_prop) (fun x hx => hS x hx)

lemma ne_zero_of_re {b y : ℝ} (hb : b ≠ 0) : (b : ℂ) + y * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hb this

lemma edgeOK_of_contOn (f : ℂ → ℂ) {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : ContinuousOn f ([[a, b]] ×ℂ [[c, d]] \ {0})) : edgeOK f a b c d := by
  refine ⟨ii_horiz f a b c _ hf ?_, ii_horiz f a b d _ hf ?_, ii_vert f b c d _ hf ?_,
    ii_vert f a c d _ hf ?_⟩
  · intro x hx
    refine ⟨?_, ne_zero_of_im hc⟩
    simp [mem_reProdIm, hx]
  · intro x hx
    refine ⟨?_, ne_zero_of_im hd⟩
    simp [mem_reProdIm, hx]
  · intro y hy
    refine ⟨?_, ne_zero_of_re hb⟩
    simp [mem_reProdIm, hy]
  · intro y hy
    refine ⟨?_, ne_zero_of_re ha⟩
    simp [mem_reProdIm, hy]

lemma bd_add (f g : ℂ → ℂ) {a b c d : ℝ} (hf : edgeOK f a b c d) (hg : edgeOK g a b c d) :
    bd (fun z => f z + g z) a b c d = bd f a b c d + bd g a b c d := by
  unfold bd
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

lemma bd_sub (f g : ℂ → ℂ) {a b c d : ℝ} (hf : edgeOK f a b c d) (hg : edgeOK g a b c d) :
    bd (fun z => f z - g z) a b c d = bd f a b c d - bd g a b c d := by
  unfold bd
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

lemma bd_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    bd (fun z => k * f z) a b c d = k * bd f a b c d := by
  unfold bd
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

lemma bd_congr (f g : ℂ → ℂ) {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ z, z ≠ 0 → f z = g z) : bd f a b c d = bd g a b c d := by
  unfold bd
  have e1 : (fun x : ℝ => f (x + c * I)) = fun x : ℝ => g (x + c * I) :=
    funext fun x => h _ (ne_zero_of_im hc)
  have e2 : (fun x : ℝ => f (x + d * I)) = fun x : ℝ => g (x + d * I) :=
    funext fun x => h _ (ne_zero_of_im hd)
  have e3 : (fun y : ℝ => f (b + y * I)) = fun y : ℝ => g (b + y * I) :=
    funext fun y => h _ (ne_zero_of_re hb)
  have e4 : (fun y : ℝ => f (a + y * I)) = fun y : ℝ => g (a + y * I) :=
    funext fun y => h _ (ne_zero_of_re ha)
  rw [e1, e2, e3, e4]

lemma bd_zero (ψ : ℂ → ℂ) (a b c d : ℝ) (Hc : ContinuousOn ψ ([[a, b]] ×ℂ [[c, d]]))
    (Hd : ∀ z ∈ [[a, b]] ×ℂ [[c, d]], z ≠ 0 → DifferentiableAt ℂ ψ z) : bd ψ a b c d = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable ψ
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) {0} (countable_singleton 0) (by simpa using Hc)
    (fun x hx => Hd x (by
      have h1 := hx.1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h1
      exact reProdIm_subset_iff.2 (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h1)
      hx.2)
  simpa [bd] using this

theorem bd_cauchy (Φ : ℂ → ℂ) (R : ℝ) {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hd : 0 < d) (hΦ : ∀ z ∈ [[a, b]] ×ℂ [[c, d]], DifferentiableAt ℂ Φ z) :
    bd (fun z => Φ z * (z⁻¹ + z / R ^ 2)) a b c d = 2 * Real.pi * I * Φ 0 := by
  have h0 : (0 : ℂ) ∈ [[a, b]] ×ℂ [[c, d]] := by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp [hc.le], by simp [hd.le]⟩⟩
  rw [bd_congr _ (fun z => (dslope Φ 0 z + Φ z * z / R ^ 2) + Φ 0 * z⁻¹) ha.ne hb.ne' hc.ne hd.ne'
    (fun z hz => by
      rw [dslope_of_ne _ hz, slope_def_field]
      field_simp
      ring)]
  have hψc : ContinuousOn (fun z => dslope Φ 0 z + Φ z * z / R ^ 2) ([[a, b]] ×ℂ [[c, d]]) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.add
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact continuousAt_dslope_same.2 (hΦ 0 h0)
      · exact (continuousAt_dslope_of_ne hz0).2 (hΦ z hz).continuousAt
    · exact (((hΦ z hz).continuousAt).mul continuousAt_id).div_const _
  rw [bd_add _ _ (edgeOK_of_contOn _ ha.ne hb.ne' hc.ne hd.ne' (hψc.mono sdiff_subset))
    (edgeOK_of_contOn _ ha.ne hb.ne' hc.ne hd.ne' ?_)]
  · rw [bd_const_mul, bd_inv ha hb hc hd, bd_zero _ a b c d hψc ?_]
    · ring
    · intro z hz hz0
      apply DifferentiableAt.add
      · exact (differentiableAt_dslope_of_ne hz0).2 (hΦ z hz)
      · exact ((hΦ z hz).mul differentiableAt_id).div_const _
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (continuousAt_inv₀ hz.2)


/-! Newman part A: definitions and basic bounds -/

noncomputable def gT (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∫ u in (0 : ℝ)..T, f u * cexp (-z * u)

noncomputable def lap (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), f u * cexp (-z * u)

noncomputable def KK (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / R ^ 2

lemma norm_cexp_neg_mul (z : ℂ) (u : ℝ) : ‖cexp (-z * u)‖ = Real.exp (-z.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma norm_cexp_mul (z : ℂ) (T : ℝ) : ‖cexp (z * T)‖ = Real.exp (z.re * T) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma integrand_bound (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) (z : ℂ) (u : ℝ) :
    ‖f u * cexp (-z * u)‖ ≤ Real.exp (-z.re * u) := by
  rw [norm_mul, norm_cexp_neg_mul]
  exact mul_le_of_le_one_left (by positivity) (hf1 u)

lemma intOn (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (a : ℝ) : IntegrableOn (fun u => f u * cexp (-z * u)) (Ioi a) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi a hz) ?_ ?_
  · exact (hfm.mul (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun u => integrand_bound f hf1 z u)

lemma tail_eq (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (T : ℝ) : lap f z - gT f T z = ∫ u in Ioi T, f u * cexp (-z * u) := by
  rw [lap, gT, ← intervalIntegral.integral_interval_add_Ioi (intOn f hfm hf1 hz 0)
    (intOn f hfm hf1 hz T)]
  ring

lemma Bplus (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (T : ℝ) : ‖lap f z - gT f T z‖ * Real.exp (z.re * T) ≤ 1 / z.re := by
  rw [tail_eq f hfm hf1 hz T]
  have h1 : ‖∫ u in Ioi T, f u * cexp (-z * u)‖ ≤ ∫ u in Ioi T, Real.exp (-z.re * u) :=
    norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi T hz)
      (Eventually.of_forall (fun u => integrand_bound f hf1 z u))
  have h2 : ∫ u in Ioi T, Real.exp (-z.re * u) = Real.exp (-z.re * T) / z.re := by
    rw [integral_exp_mul_Ioi (by linarith) T]
    rw [div_neg, neg_div, neg_neg]
  rw [h2] at h1
  calc ‖∫ u in Ioi T, f u * cexp (-z * u)‖ * Real.exp (z.re * T)
      ≤ Real.exp (-z.re * T) / z.re * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / z.re := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        simp

lemma integral_exp_neg (x T : ℝ) (hx : x ≠ 0) :
    ∫ u in (0 : ℝ)..T, Real.exp (-x * u) = (Real.exp (-x * T) - 1) / (-x) := by
  have key : ∀ u : ℝ, HasDerivAt (fun u => Real.exp (-x * u) / (-x)) (Real.exp (-x * u)) u := by
    intro u
    have := (((hasDerivAt_id u).const_mul (-x)).exp).div_const (-x)
    refine this.congr_deriv ?_
    field_simp
    simp
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => key u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

lemma Bminus (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : z.re < 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖gT f T z‖ * Real.exp (z.re * T) ≤ 1 / (-z.re) := by
  have h1 : ‖gT f T z‖ ≤ ∫ u in (0 : ℝ)..T, Real.exp (-z.re * u) :=
    intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall (fun u _ => integrand_bound f hf1 z u))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_exp_neg _ _ hz.ne] at h1
  calc ‖gT f T z‖ * Real.exp (z.re * T)
      ≤ (Real.exp (-z.re * T) - 1) / (-z.re) * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 - Real.exp (z.re * T)) / (-z.re) := by
        rw [div_mul_eq_mul_div, sub_mul, ← Real.exp_add]
        simp
    _ ≤ 1 / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [Real.exp_pos (z.re * T)]

lemma gT_diff (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (T : ℝ) :
    Differentiable ℂ (gT f T) := by
  intro z0
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun u : ℝ => f u * cexp (-w * u))
      (volume.restrict (Ι 0 T)) := fun w => (hfm.mul (by fun_prop)).aestronglyMeasurable
  have hint : IntervalIntegrable (fun u : ℝ => f u * cexp (-z0 * u)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun u => Real.exp (-z0.re * u))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hmeas z0) (Eventually.of_forall (fun u => integrand_bound f hf1 z0 u))
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := T)
    (F := fun w u => f u * cexp (-w * u)) (F' := fun w u => f u * (cexp (-w * u) * (-u)))
    (x₀ := z0) (s := Metric.ball z0 1)
    (bound := fun u => Real.exp ((‖z0‖ + 1) * |u|) * |u|)
    (Metric.ball_mem_nhds z0 one_pos) (Eventually.of_forall hmeas) hint
    ((hfm.mul (by fun_prop)).aestronglyMeasurable) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  · exact this.2.differentiableAt
  · refine Eventually.of_forall (fun t _ w hw => ?_)
    rw [norm_mul, norm_mul, norm_cexp_neg_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hw' : ‖w‖ ≤ ‖z0‖ + 1 := by
      have := norm_sub_norm_le w z0
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have hre : -w.re * t ≤ (‖z0‖ + 1) * |t| := by
      have a1 : -w.re * t ≤ |w.re| * |t| := by
        rw [← abs_mul]
        have := neg_abs_le (w.re * t)
        linarith [le_abs_self (w.re * t)]
      have a2 : |w.re| ≤ ‖z0‖ + 1 := (Complex.abs_re_le_norm w).trans hw'
      nlinarith [abs_nonneg t]
    calc ‖f t‖ * (Real.exp (-w.re * t) * |t|) ≤ 1 * (Real.exp ((‖z0‖ + 1) * |t|) * |t|) := by
          apply mul_le_mul (hf1 t) _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hre) (abs_nonneg t)
      _ = Real.exp ((‖z0‖ + 1) * |t|) * |t| := one_mul _
  · refine Eventually.of_forall (fun t _ w _ => ?_)
    have := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul (f t)
    refine this.congr_deriv ?_
    simp

lemma norm_add_mul_I' (x y : ℝ) : ‖(x : ℂ) + y * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]

lemma K_horiz {R : ℝ} (hR : 0 < R) (x y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hy; nlinarith
  have hz : (x : ℂ) + y * I ≠ 0 := ne_zero_of_im hy0
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have hy' : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : KK R ((x : ℂ) + y * I) = ((R : ℂ) ^ 2 + ((x : ℂ) + y * I) ^ 2) /
      ((R : ℂ) ^ 2 * ((x : ℂ) + y * I)) := by
    unfold KK
    field_simp
  have e2 : (R : ℂ) ^ 2 + ((x : ℂ) + y * I) ^ 2 = (x : ℂ) * ((x : ℂ) + (2 * y : ℝ) * I) := by
    push_cast
    linear_combination (-1 : ℂ) * hy' + (y : ℂ) ^ 2 * I_sq
  have e : KK R ((x : ℂ) + y * I) = (x : ℂ) * ((x : ℂ) + (2 * y : ℝ) * I) /
      ((R : ℂ) ^ 2 * ((x : ℂ) + y * I)) := by rw [e1, e2]
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_add_mul_I', norm_add_mul_I']
  have hpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (x ^ 2 + (2 * y) ^ 2) ≤ 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [show (2 : ℝ) * Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt (4 * (x ^ 2 + y ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] ]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  have : |x| * Real.sqrt (x ^ 2 + (2 * y) ^ 2) ≤ |x| * (2 * Real.sqrt (x ^ 2 + y ^ 2)) :=
    mul_le_mul_of_nonneg_left hle (abs_nonneg x)
  nlinarith [abs_nonneg x, pow_pos hR 2]

lemma K_vert {R : ℝ} (hR : 0 < R) (s y : ℝ) (hs : |s| = R) (hy : |y| ≤ R) :
    ‖KK R ((s : ℂ) + y * I)‖ ≤ 3 / R := by
  unfold KK
  have hn1 : R ≤ ‖(s : ℂ) + y * I‖ := by
    rw [norm_add_mul_I']
    rw [← hs]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hn2 : ‖(s : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖(s : ℂ) + y * I‖ ≤ ‖(s : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |s| + |y| := by simp
      _ ≤ 2 * R := by linarith
  have hz : 0 < ‖(s : ℂ) + y * I‖ := lt_of_lt_of_le hR hn1
  calc ‖((s : ℂ) + y * I)⁻¹ + ((s : ℂ) + y * I) / (R : ℂ) ^ 2‖
      ≤ ‖((s : ℂ) + y * I)⁻¹‖ + ‖((s : ℂ) + y * I) / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖(s : ℂ) + y * I‖ + ‖(s : ℂ) + y * I‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          one_div]
    _ ≤ 1 / R + 2 * R / R ^ 2 := by
        gcongr
    _ = 3 / R := by
        field_simp
        ring


/-! Newman part B: assembly -/

lemma iiH (f : ℂ → ℂ) (a b y : ℝ) (h : ∀ x ∈ [[a, b]], ContinuousAt f ((x : ℂ) + y * I)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + y * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (ContinuousAt.comp (g := f) (f := fun x : ℝ => (x : ℂ) + y * I) (h x hx)
    (by fun_prop)).continuousWithinAt

lemma iiV (f : ℂ → ℂ) (x c d : ℝ) (h : ∀ y ∈ [[c, d]], ContinuousAt f ((x : ℂ) + y * I)) :
    IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  exact (ContinuousAt.comp (g := f) (f := fun y : ℝ => (x : ℂ) + y * I) (h y hy)
    (by fun_prop)).continuousWithinAt

lemma cexp_tendsto_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun T : ℝ => cexp (z * T)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_cexp_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hz)

lemma dct_edge (φ : ℂ → ℂ) (p : ℝ → ℂ) (hp : Continuous p) (a b : ℝ)
    (hφ : ∀ t ∈ [[a, b]], ContinuousAt φ (p t)) (hre : ∀ t ∈ [[a, b]], (p t).re ≤ 0)
    (hz : ∀ t ∈ [[a, b]], (p t).re < 0 ∨ φ (p t) = 0) :
    Tendsto (fun T : ℝ => ∫ t in a..b, φ (p t) * cexp (p t * T)) atTop (𝓝 0) := by
  have hc : ContinuousOn (fun t => φ (p t)) [[a, b]] := fun t ht =>
    ((hφ t ht).comp hp.continuousAt).continuousWithinAt
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := a) (b := b) (l := atTop) (f := fun _ => (0 : ℂ))
    (F := fun (T : ℝ) t => φ (p t) * cexp (p t * T)) (fun t => ‖φ (p t)‖) ?_ ?_ ?_ ?_
  · simpa using key
  · refine Eventually.of_forall (fun T => ?_)
    have : ContinuousOn (fun t => φ (p t) * cexp (p t * T)) [[a, b]] :=
      hc.mul (by fun_prop)
    exact (this.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall (fun t ht => ?_)
    rw [norm_mul, norm_cexp_mul]
    have h1 : Real.exp ((p t).re * T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (hre t (uIoc_subset_uIcc ht)) hT
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · exact (hc.norm).intervalIntegrable
  · refine Eventually.of_forall (fun t ht => ?_)
    rcases hz t (uIoc_subset_uIcc ht) with h | h
    · simpa using (cexp_tendsto_zero h).const_mul (φ (p t))
    · simp [h]

lemma bnd_HP (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) {R : ℝ} (hR : 0 < R) (T y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)) *
      cexp (((x : ℂ) + y * I) * T) * (((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 2 / R := by
  have key : ∀ x ∈ Ι (0 : ℝ) R, ‖(G ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)) *
      cexp (((x : ℂ) + y * I) * T) * (((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 2 / R ^ 2 := by
    intro x hx
    rw [uIoc_of_le hR.le] at hx
    have hx0 : 0 < x := hx.1
    have hre : ((x : ℂ) + y * I).re = x := by simp
    rw [← hlap _ (by rw [hre]; exact hx0), norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bplus f hfm hf1 (z := (x : ℂ) + y * I) (by rw [hre]; exact hx0) T
    rw [hre] at h1
    have h2 : ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := K_horiz hR x y hy
    unfold KK at h2
    rw [abs_of_pos hx0] at h2
    calc ‖lap f ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)‖ * Real.exp (x * T) *
          ‖((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2‖ ≤ (1 / x) * (2 * x / R ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_zero, abs_of_pos hR] at this
  calc _ ≤ 2 / R ^ 2 * R := this
    _ = 2 / R := by field_simp

lemma bnd_VP (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    ‖∫ y : ℝ in (-R)..R, (G ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)) *
      cexp (((R : ℂ) + y * I) * T) * (((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 6 / R := by
  have key : ∀ y ∈ Ι (-R) R, ‖(G ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)) *
      cexp (((R : ℂ) + y * I) * T) * (((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 3 / R ^ 2 := by
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hre : ((R : ℂ) + y * I).re = R := by simp
    rw [← hlap _ (by rw [hre]; exact hR), norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bplus f hfm hf1 (z := (R : ℂ) + y * I) (by rw [hre]; exact hR) T
    rw [hre] at h1
    have h2 : ‖KK R ((R : ℂ) + y * I)‖ ≤ 3 / R := K_vert hR R y (abs_of_pos hR) hy'
    unfold KK at h2
    calc ‖lap f ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)‖ * Real.exp (R * T) *
          ‖((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2‖ ≤ (1 / R) * (3 / R) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 3 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)] at this
  calc _ ≤ 3 / R ^ 2 * (R + R) := this
    _ = 6 / R := by field_simp; ring

lemma bnd_HS (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T)
    (y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖∫ x : ℝ in (-R)..0, gT f T ((x : ℂ) + y * I) * KK R ((x : ℂ) + y * I) *
      cexp (((x : ℂ) + y * I) * T)‖ ≤ 2 / R := by
  have key : ∀ x ∈ Ι (-R) 0, ‖gT f T ((x : ℂ) + y * I) * KK R ((x : ℂ) + y * I) *
      cexp (((x : ℂ) + y * I) * T)‖ ≤ 2 / R ^ 2 := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hre : ((x : ℂ) + y * I).re = x := by simp
    rw [norm_mul, norm_mul, norm_cexp_mul, hre]
    have h2 : ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := K_horiz hR x y hy
    rcases lt_or_eq_of_le hx.2 with hx0 | hx0
    · have h1 := Bminus f hf1 (z := (x : ℂ) + y * I) (by rw [hre]; exact hx0) hT
      rw [hre] at h1
      rw [abs_of_neg hx0] at h2
      calc ‖gT f T ((x : ℂ) + y * I)‖ * ‖KK R ((x : ℂ) + y * I)‖ * Real.exp (x * T)
          = (‖gT f T ((x : ℂ) + y * I)‖ * Real.exp (x * T)) * ‖KK R ((x : ℂ) + y * I)‖ := by ring
        _ ≤ (1 / (-x)) * (2 * (-x) / R ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_of_lt (one_div_pos.2 (by linarith)))
        _ = 2 / R ^ 2 := by
          have : x ≠ 0 := by linarith
          field_simp
    · subst hx0
      rw [abs_zero, mul_zero, zero_div] at h2
      have : ‖KK R (((0 : ℝ) : ℂ) + y * I)‖ = 0 := le_antisymm h2 (norm_nonneg _)
      rw [this, mul_zero, zero_mul]
      positivity
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, zero_add, abs_of_pos hR] at this
  calc _ ≤ 2 / R ^ 2 * R := this
    _ = 2 / R := by field_simp

lemma bnd_VS (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ y : ℝ in (-R)..R, gT f T (((-R : ℝ) : ℂ) + y * I) * KK R (((-R : ℝ) : ℂ) + y * I) *
      cexp ((((-R : ℝ) : ℂ) + y * I) * T)‖ ≤ 6 / R := by
  have key : ∀ y ∈ Ι (-R) R, ‖gT f T (((-R : ℝ) : ℂ) + y * I) * KK R (((-R : ℝ) : ℂ) + y * I) *
      cexp ((((-R : ℝ) : ℂ) + y * I) * T)‖ ≤ 3 / R ^ 2 := by
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hre : (((-R : ℝ) : ℂ) + y * I).re = -R := by simp
    rw [norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bminus f hf1 (z := ((-R : ℝ) : ℂ) + y * I) (by rw [hre]; linarith) hT
    rw [hre, neg_neg] at h1
    have h2 : ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ ≤ 3 / R :=
      K_vert hR (-R) y (by rw [abs_neg, abs_of_pos hR]) hy'
    calc ‖gT f T (((-R : ℝ) : ℂ) + y * I)‖ * ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ * Real.exp (-R * T)
        = (‖gT f T (((-R : ℝ) : ℂ) + y * I)‖ * Real.exp (-R * T)) *
            ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ := by ring
      _ ≤ (1 / R) * (3 / R) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 3 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)] at this
  calc _ ≤ 3 / R ^ 2 * (R + R) := this
    _ = 6 / R := by field_simp; ring

lemma KK_diff (R : ℝ) {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (KK R) z := by
  unfold KK
  exact (differentiableAt_inv hz).add (differentiableAt_id.div_const _)

lemma tri (a b c d e g q : ℂ) :
    ‖(a - b + I * c) + q - (d - e - I * g)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖q‖ + ‖d‖ + ‖e‖ + ‖g‖ := by
  have h1 := norm_sub_le (a - b + I * c + q) (d - e - I * g)
  have h2 := norm_add_le (a - b + I * c) q
  have h3 := norm_add_le (a - b) (I * c)
  have h4 := norm_sub_le a b
  have h5 := norm_sub_le (d - e) (I * g)
  have h6 := norm_sub_le d e
  rw [norm_mul, norm_I, one_mul] at h3 h5
  linarith

lemma assemble (hh A B : ℂ → ℂ) (R δ : ℝ) (c : ℂ) (hAB : ∀ z, hh z = A z - B z)
    (ih1 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (ih2 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume 0 R)
    (ih3 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (ih4 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + (R : ℂ) * I)) volume 0 R)
    (iA1 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (iA2 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (iA3 : IntervalIntegrable (fun y : ℝ => A (((-δ : ℝ) : ℂ) + y * I)) volume (-R) R)
    (iB1 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (iB2 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (iB3 : IntervalIntegrable (fun y : ℝ => B (((-δ : ℝ) : ℂ) + y * I)) volume (-R) R)
    (iB4 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-R) (-δ))
    (iB5 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + (R : ℂ) * I)) volume (-R) (-δ))
    (hC : bd hh (-δ) R (-R) R = c) (hB0 : bd B (-R) (-δ) (-R) R = 0) :
    c = ((∫ x : ℝ in (0 : ℝ)..R, hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, hh ((x : ℂ) + (R : ℂ) * I)) +
          I * ∫ y : ℝ in (-R)..R, hh ((R : ℂ) + y * I)) +
        ((∫ x : ℝ in (-δ)..0, A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + (R : ℂ) * I)) -
          I * ∫ y : ℝ in (-R)..R, A (((-δ : ℝ) : ℂ) + y * I)) -
        ((∫ x : ℝ in (-R)..0, B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-R)..0, B ((x : ℂ) + (R : ℂ) * I)) -
          I * ∫ y : ℝ in (-R)..R, B (((-R : ℝ) : ℂ) + y * I)) := by
  unfold bd at hC hB0
  simp only [smul_eq_mul] at hC hB0
  rw [← intervalIntegral.integral_add_adjacent_intervals ih1 ih2,
    ← intervalIntegral.integral_add_adjacent_intervals ih3 ih4] at hC
  have e1 : ∫ x : ℝ in (-δ)..0, hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        ∫ x : ℝ in (-δ)..0, B ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub iA1 iB1]
    congr 1
    funext x
    exact hAB _
  have e2 : ∫ x : ℝ in (-δ)..0, hh ((x : ℂ) + (R : ℂ) * I) =
      (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + (R : ℂ) * I)) -
        ∫ x : ℝ in (-δ)..0, B ((x : ℂ) + (R : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub iA2 iB2]
    congr 1
    funext x
    exact hAB _
  have e3 : ∫ y : ℝ in (-R)..R, hh (((-δ : ℝ) : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, A (((-δ : ℝ) : ℂ) + y * I)) -
        ∫ y : ℝ in (-R)..R, B (((-δ : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_sub iA3 iB3]
    congr 1
    funext x
    exact hAB _
  rw [e1, e2, e3] at hC
  rw [← intervalIntegral.integral_add_adjacent_intervals iB4 iB1,
    ← intervalIntegral.integral_add_adjacent_intervals iB5 iB2]
  linear_combination (-1 : ℂ) * hC + hB0

theorem newman (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hHalf : ∀ z : ℂ, 0 ≤ z.re → z ∈ U) (hG : DifferentiableOn ℂ G U)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) :
    Tendsto (fun T => gT f T 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 10 / ε with hRdef
  have hR : 0 < R := by positivity
  -- the strip
  obtain ⟨δ, hδ, hδR, hrect⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, -δ ≤ z.re → |z.im| ≤ R → z ∈ U := by
    have hS : IsCompact (Icc (0 : ℝ) 0 ×ℂ Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
    have hSU : Icc (0 : ℝ) 0 ×ℂ Icc (-R) R ⊆ U := fun z hz => hHalf z (by
      have := hz.1; simp at this; linarith)
    obtain ⟨δ0, hδ0, hth⟩ := hS.exists_cthickening_subset_open hU hSU
    refine ⟨min δ0 (R / 2), by positivity, by
      have := min_le_right δ0 (R / 2); linarith, fun z hz1 hz2 => ?_⟩
    rcases le_or_gt 0 z.re with h0 | h0
    · exact hHalf z h0
    · apply hth
      apply Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0
      · simp only [mem_reProdIm, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, mul_im, add_zero, mem_Icc, le_refl, and_self, true_and]
        exact abs_le.1 hz2
      · rw [dist_eq_norm]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0]
        have := min_le_left δ0 (R / 2)
        linarith
  -- continuity facts
  have hGc : ∀ z ∈ U, ContinuousAt G z := fun z hz =>
    (hG.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hKc : ∀ z : ℂ, z ≠ 0 → ContinuousAt (KK R) z := fun z hz => by
    unfold KK
    exact (continuousAt_inv₀ hz).add (continuousAt_id.div_const _)
  have hgTc : ∀ T z, ContinuousAt (gT f T) z := fun T z =>
    (gT_diff f hfm hf1 T z).continuousAt
  -- the main estimate for a fixed T ≥ 0
  set Q : ℝ → ℂ := fun T =>
    (∫ x : ℝ in (-δ)..0, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * KK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        cexp (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * T)) -
    (∫ x : ℝ in (-δ)..0, G ((x : ℂ) + (R : ℂ) * I) * KK R ((x : ℂ) + (R : ℂ) * I) *
        cexp (((x : ℂ) + (R : ℂ) * I) * T)) -
    I * ∫ y : ℝ in (-R)..R, G (((-δ : ℝ) : ℂ) + y * I) * KK R (((-δ : ℝ) : ℂ) + y * I) *
        cexp ((((-δ : ℝ) : ℂ) + y * I) * T) with hQ
  have hmem : ∀ x y : ℝ, -δ ≤ x → |y| ≤ R → (x : ℂ) + y * I ∈ U := fun x y hx hy =>
    hrect _ (by simpa using hx) (by simpa using hy)
  have habs1 : |(-R)| ≤ R := by rw [abs_neg, abs_of_pos hR]
  have habs2 : |R| ≤ R := by rw [abs_of_pos hR]
  have hφ : ∀ z ∈ U, z ≠ 0 → ContinuousAt (fun z => G z * KK R z) z := fun z hz hz0 =>
    (hGc z hz).mul (hKc z hz0)
  have hKzero : ∀ y : ℝ, y ^ 2 = R ^ 2 → KK R (((0 : ℝ) : ℂ) + y * I) = 0 := by
    intro y hy
    have := K_horiz hR 0 y hy
    rw [abs_zero, mul_zero, zero_div] at this
    exact norm_le_zero_iff.1 this
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    have t1 := dct_edge (fun z => G z * KK R z) (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I)
      (by fun_prop) (-δ) 0 (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem t (-R) ht.1 habs1) (ne_zero_of_im (by linarith)))
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simpa using ht.2)
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        rcases lt_or_eq_of_le ht.2 with h | h
        · left; simpa using h
        · right
          subst h
          show G _ * KK R (((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I) = 0
          rw [hKzero (-R) (by ring), mul_zero])
    have t2 := dct_edge (fun z => G z * KK R z) (fun x : ℝ => (x : ℂ) + (R : ℂ) * I)
      (by fun_prop) (-δ) 0 (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem t R ht.1 habs2) (ne_zero_of_im (by linarith)))
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simpa using ht.2)
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        rcases lt_or_eq_of_le ht.2 with h | h
        · left; simpa using h
        · right
          subst h
          show G _ * KK R (((0 : ℝ) : ℂ) + (R : ℂ) * I) = 0
          rw [hKzero R rfl, mul_zero])
    have t3 := dct_edge (fun z => G z * KK R z) (fun y : ℝ => ((-δ : ℝ) : ℂ) + y * I)
      (by fun_prop) (-R) R (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem (-δ) t le_rfl (abs_le.2 ht)) (ne_zero_of_re (by linarith)))
      (fun t ht => by simp; linarith)
      (fun t ht => by left; simp; linarith)
    have := (t1.sub t2).sub (t3.const_mul I)
    rw [mul_zero, sub_zero, sub_zero] at this
    exact this
  have hmain : ∀ T : ℝ, 0 ≤ T → 2 * Real.pi * ‖G 0 - gT f T 0‖ ≤ 20 / R + ‖Q T‖ := by
    intro T hT
    have hΦd : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]],
        DifferentiableAt ℂ (fun z => (G z - gT f T z) * cexp (z * T)) z := by
      intro z hz
      rw [mem_reProdIm, uIcc_of_le (by linarith : -δ ≤ R), uIcc_of_le (by linarith : -R ≤ R)] at hz
      have hzU : z ∈ U := hrect z hz.1.1 (abs_le.2 hz.2)
      exact ((hG.differentiableAt (hU.mem_nhds hzU)).sub (gT_diff f hfm hf1 T z)).mul
        ((differentiableAt_id.mul_const _).cexp)
    have hC := bd_cauchy (fun z => (G z - gT f T z) * cexp (z * T)) R (a := -δ) (b := R)
      (c := -R) (d := R) (by linarith) hR (by linarith) hR hΦd
    have hΦ0 : (G 0 - gT f T 0) * cexp (0 * (T : ℂ)) = G 0 - gT f T 0 := by simp
    beta_reduce at hC
    rw [hΦ0] at hC
    have cB : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun z => gT f T z * KK R z * cexp (z * T)) z :=
      fun z hz => ((hgTc T z).mul (hKc z hz)).mul (by fun_prop)
    have cA : ∀ z ∈ U, z ≠ 0 → ContinuousAt (fun z => G z * KK R z * cexp (z * T)) z :=
      fun z hzU hz => ((hGc z hzU).mul (hKc z hz)).mul (by fun_prop)
    have chh : ∀ z ∈ U, z ≠ 0 → ContinuousAt
        (fun z => (G z - gT f T z) * cexp (z * T) * (z⁻¹ + z / R ^ 2)) z :=
      fun z hzU hz => (((hGc z hzU).sub (hgTc T z)).mul (by fun_prop)).mul
        ((continuousAt_inv₀ hz).add (continuousAt_id.div_const _))
    have hB0 : bd (fun z => gT f T z * KK R z * cexp (z * T)) (-R) (-δ) (-R) R = 0 := by
      apply bd_zero
      · intro z hz
        rw [mem_reProdIm, uIcc_of_le (by linarith : -R ≤ -δ)] at hz
        have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith [hz.1.2]
        exact (cB z hz0).continuousWithinAt
      · intro z _ hz0
        exact ((gT_diff f hfm hf1 T z).mul (KK_diff R hz0)).mul
          ((differentiableAt_id.mul_const _).cexp)
    have hmR : ∀ x : ℝ, x ∈ [[-δ, (0 : ℝ)]] → -δ ≤ x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; exact hx.1
    have hmR' : ∀ x : ℝ, x ∈ [[(0 : ℝ), R]] → -δ ≤ x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]
    have hRne : (-R : ℝ) ≠ 0 := by linarith
    have hRne' : (R : ℝ) ≠ 0 := by linarith
    have hδne : (-δ : ℝ) ≠ 0 := by linarith
    have E := assemble (fun z => (G z - gT f T z) * cexp (z * T) * (z⁻¹ + z / R ^ 2))
      (fun z => G z * KK R z * cexp (z * T)) (fun z => gT f T z * KK R z * cexp (z * T)) R δ
      _ (fun z => by simp only [KK]; ring)
      (iiH _ _ _ _ fun x hx => chh _ (hmem x (-R) (hmR x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x (-R) (hmR' x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x R (hmR x hx) habs2) (ne_zero_of_im hRne'))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x R (hmR' x hx) habs2) (ne_zero_of_im hRne'))
      (iiH _ _ _ _ fun x hx => cA _ (hmem x (-R) (hmR x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => cA _ (hmem x R (hmR x hx) habs2) (ne_zero_of_im hRne'))
      (iiV _ _ _ _ fun y hy => cA _ (hmem (-δ) y le_rfl (by
        rw [uIcc_of_le (by linarith)] at hy; exact abs_le.2 hy)) (ne_zero_of_re hδne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne'))
      (iiV _ _ _ _ fun y _ => cB _ (ne_zero_of_re hδne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne'))
      hC hB0
    beta_reduce at E
    have b1 := bnd_HP f hfm hf1 G hlap hR T (-R) (by ring)
    have b2 := bnd_HP f hfm hf1 G hlap hR T R rfl
    have b3 := bnd_VP f hfm hf1 G hlap hR T
    have b4 := bnd_HS f hf1 hR hT (-R) (by ring)
    have b5 := bnd_HS f hf1 hR hT R rfl
    have b6 := bnd_VS f hf1 hR hT
    have hn := congrArg norm E
    have hn2 : ‖2 * (Real.pi : ℂ) * I * (G 0 - gT f T 0)‖ = 2 * Real.pi * ‖G 0 - gT f T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      norm_num
    rw [hn2] at hn
    rw [hn]
    refine le_trans (tri _ _ _ _ _ _ _) ?_
    rw [hQ]
    beta_reduce
    have : 20 / R = 2 / R + 2 / R + 6 / R + 2 / R + 2 / R + 6 / R := by ring
    rw [this]
    linarith
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hQlim) (2 * ε) (by positivity)
  refine ⟨max N1 0, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
  have hQT : ‖Q T‖ < 2 * ε := by
    have := hN1 T (le_trans (le_max_left _ _) hT)
    rwa [dist_zero_right] at this
  have h20 : 20 / R = 2 * ε := by
    rw [hRdef]; field_simp; ring
  have := hmain T hT0
  rw [dist_eq_norm, norm_sub_rev]
  have hpi := Real.pi_gt_three
  nlinarith [norm_nonneg (G 0 - gT f T 0)]


/-! Elementary part: the Moebius prefix sums -/

noncomputable def mR (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)

noncomputable def mC (x : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (d : ℂ)

lemma mC_eq (x : ℝ) : mC x = (mR x : ℂ) := by
  unfold mC mR
  push_cast
  rfl

lemma moebius_floor_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.moebius N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; lia
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h1
      exact absurd (Finset.mem_Ioc.2 ⟨Nat.one_pos, hN⟩) h1
  rw [h1] at h
  rw [hI]
  have h' := congrArg (Int.cast : ℤ → ℝ) h.symm
  push_cast at h'
  exact h'

lemma mR_nat_bound (N : ℕ) :
    |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set S := ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) with hS
  set r : ℕ → ℝ := fun d => (N : ℝ) / d - ((N / d : ℕ) : ℝ) with hr
  have hNS : (N : ℝ) * S = 1 + ∑ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d := by
    rw [← moebius_floor_sum N hN, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : (d : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hd).1
      exact_mod_cast (by lia : d ≠ 0)
    simp only [hr]
    field_simp
    ring
  have hr0 : ∀ d, 0 ≤ r d ∧ r d < 1 := by
    intro d
    simp only [hr]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have h1 := Nat.floor_div_eq_div (K := ℝ) N d
    have hpos : 0 ≤ (N : ℝ) / d := by positivity
    constructor
    · rw [← h1]; linarith [Nat.floor_le hpos]
    · rw [← h1]; linarith [Nat.lt_floor_add_one ((N : ℝ) / d)]
  have hr1 : r 1 = 0 := by simp [hr]
  have hsum : |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| ≤ N - 1 := by
    calc |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d|
        ≤ ∑ d ∈ Finset.Icc 1 N, |((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (1 - if d = 1 then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro d _
          rw [abs_mul]
          have hm : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          by_cases h : d = 1
          · subst h; rw [hr1]; simp
          · rw [if_neg h, abs_of_nonneg (hr0 d).1]
            have := (hr0 d).2
            nlinarith [abs_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℝ), (hr0 d).1]
      _ = N - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Finset.mem_Icc]
          rw [if_pos ⟨le_refl 1, hN⟩]
          push_cast
          ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : |(N : ℝ) * S| ≤ N := by
    rw [hNS]
    calc |1 + ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d|
        ≤ |(1 : ℝ)| + |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| :=
          abs_add_le _ _
      _ ≤ N := by rw [abs_one]; linarith
  rw [abs_mul, abs_of_pos hNpos] at this
  by_contra hc
  push Not at hc
  nlinarith

lemma mR_bound (x : ℝ) : |mR x| ≤ 1 := mR_nat_bound _

lemma mC_bound (x : ℝ) : ‖mC x‖ ≤ 1 := by
  rw [mC_eq, Complex.norm_real, Real.norm_eq_abs]
  exact mR_bound x

/-! The analytic function 1 / (z ζ(1+z)) -/

noncomputable def Hz (s : ℂ) : ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 s

lemma Hz_eq {s : ℂ} (hs : s ≠ 1) : Hz s = (s - 1) * riemannZeta s := by
  unfold Hz
  rw [Function.update_of_ne hs]

lemma Hz_one : Hz 1 = 1 := by
  unfold Hz
  rw [Function.update_self]

lemma Hz_diff_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Hz s := by
  have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hs] with t ht
  exact Hz_eq ht

lemma Hz_diff : Differentiable ℂ Hz := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Hz_diff_ne ht
    · show ContinuousAt (Function.update (fun s => (s - 1) * riemannZeta s) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  · exact Hz_diff_ne hs

lemma Hz_ne {s : ℂ} (hs : 1 ≤ s.re) : Hz s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [Hz_one]; exact one_ne_zero
  · rw [Hz_eq h1]
    exact mul_ne_zero (sub_ne_zero.2 h1) (riemannZeta_ne_zero_of_one_le_re hs)

noncomputable def Gz (z : ℂ) : ℂ := (Hz (1 + z))⁻¹

def Uz : Set ℂ := {z | Hz (1 + z) ≠ 0}

lemma Uz_open : IsOpen Uz :=
  isOpen_ne_fun (Hz_diff.continuous.comp (continuous_const.add continuous_id)) continuous_const

lemma Uz_half (z : ℂ) (hz : 0 ≤ z.re) : z ∈ Uz := by
  show Hz (1 + z) ≠ 0
  apply Hz_ne
  simp only [add_re, one_re]
  linarith

lemma Gz_diff : DifferentiableOn ℂ Gz Uz := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold Gz
  exact ((Hz_diff (1 + z)).comp z (differentiableAt_id.const_add 1)).inv hz

lemma Gz_zero : Gz 0 = 1 := by
  unfold Gz
  rw [add_zero, Hz_one, inv_one]

/-! The Laplace transform -/

noncomputable def fM (u : ℝ) : ℂ := mC (Real.exp u)

lemma lap_eq_mellin (z : ℂ) :
    lap fM z = ∫ t in Ioi (1 : ℝ), mC t * (t : ℂ) ^ (-(z + 1)) := by
  unfold lap fM
  have h := integral_comp_exp_Ioi (fun t : ℝ => mC t * (t : ℂ) ^ (-(z + 1))) 0
  rw [Real.exp_zero] at h
  rw [← h]
  congr 1
  funext u
  rw [Complex.real_smul, Complex.ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
    Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

lemma lap_fM (z : ℂ) (hz : 0 < z.re) : lap fM z = Gz z := by
  set f' : ℕ → ℂ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℂ) / (k : ℂ) with hf'
  have hterm : LSeries.term f' z = LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (z + 1) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hf']
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [cpow_add _ _ hn', cpow_one, div_div, mul_comm]
  have hS : LSeriesSummable f' z := by
    unfold LSeriesSummable
    rw [hterm]
    exact ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by simp; linarith)
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f' k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun n => ?_))
    rw [Real.rpow_zero, norm_one, mul_one]
    have := mC_bound (n : ℝ)
    unfold mC at this
    rwa [Nat.floor_natCast] at this
  have hL := LSeries_eq_mul_integral f' le_rfl hz hS hO
  have hL2 : LSeries f' z = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (z + 1) := by
    unfold LSeries
    rw [hterm]
  have hz1 : 1 < (z + 1).re := by simp; linarith
  have hζ := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz1] at hζ
  rw [lap_eq_mellin]
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  unfold Gz
  rw [Hz_eq (by intro h; apply hz0; linear_combination h), add_sub_cancel_left, add_comm 1 z]
  rw [hL2] at hL
  have hint : ∫ t in Ioi (1 : ℝ), mC t * (t : ℂ) ^ (-(z + 1)) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f' k) * (t : ℂ) ^ (-(z + 1)) := rfl
  rw [hint]
  have hζ0 : riemannZeta (z + 1) ≠ 0 := by
    intro h; rw [h, zero_mul] at hζ; exact zero_ne_one hζ
  rw [mul_inv, ← div_eq_inv_mul]
  field_simp
  linear_combination hζ - riemannZeta (z + 1) * hL

/-! Glue -/

lemma fM_meas : Measurable fM := by
  show Measurable ((fun n : ℕ => ∑ d ∈ Finset.Icc 1 n,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (d : ℂ)) ∘ (fun u : ℝ => ⌊Real.exp u⌋₊))
  exact measurable_from_nat.comp (Nat.measurable_floor.comp Real.measurable_exp)

lemma ind_mono (a : ℝ) : Monotone (fun u : ℝ => if a ≤ u then (1 : ℝ) else 0) := by
  intro u v huv
  simp only
  by_cases h1 : a ≤ u
  · rw [if_pos h1, if_pos (h1.trans huv)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

lemma ind_int (a T : ℝ) (ha : 0 ≤ a) (haT : a ≤ T) :
    ∫ u in (0 : ℝ)..T, (if a ≤ u then (1 : ℝ) else 0) = T - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals ((ind_mono a).intervalIntegrable)
    ((ind_mono a).intervalIntegrable)]
  have h1 : ∫ u in (0 : ℝ)..a, (if a ≤ u then (1 : ℝ) else 0) = ∫ u in (0 : ℝ)..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := a))] with u hu hmem
    rw [uIoc_of_le ha] at hmem
    have : u < a := lt_of_le_of_ne hmem.2 (by simpa using hu)
    rw [if_neg (not_le.2 this)]
  have h2 : ∫ u in a..T, (if a ≤ u then (1 : ℝ) else 0) = ∫ u in a..T, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall (fun u hmem => ?_)
    rw [uIoc_of_le haT] at hmem
    rw [if_pos hmem.1.le]
  rw [h1, h2]
  simp

lemma integral_mR (T : ℝ) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, mR (Real.exp u) = ∑ d ∈ Finset.Icc 1 ⌊Real.exp T⌋₊,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) * Real.log (Real.exp T / d) := by
  set N := ⌊Real.exp T⌋₊ with hN
  have hpt : EqOn (fun u => mR (Real.exp u)) (fun u => ∑ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) *
        (if Real.log d ≤ u then (1 : ℝ) else 0)) [[0, T]] := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    unfold mR
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hd : (0 : ℝ) < d := by exact_mod_cast h1
      have h3 : (d : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).1 h2
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · exact h2.trans (Nat.floor_le_floor (Real.exp_le_exp.2 hu.2))
      · exact (Real.log_le_iff_le_exp hd).2 h3
    · rintro ⟨⟨h1, _⟩, h3⟩
      have hd : (0 : ℝ) < d := by exact_mod_cast h1
      refine ⟨h1, ?_⟩
      exact (Nat.le_floor_iff (Real.exp_pos u).le).2 ((Real.log_le_iff_le_exp hd).1 h3)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d hd
    have h1 := (Finset.mem_Icc.1 hd).1
    have h2 := (Finset.mem_Icc.1 hd).2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast h1
    rw [intervalIntegral.integral_const_mul, ind_int _ _ (Real.log_nonneg (by exact_mod_cast h1))]
    · rw [Real.log_div (Real.exp_pos T).ne' hd0.ne', Real.log_exp]
    · have : (d : ℝ) ≤ Real.exp T := (Nat.le_floor_iff (Real.exp_pos T).le).1 h2
      exact (Real.log_le_iff_le_exp hd0).2 this
  · intro d _
    exact ((ind_mono _).intervalIntegrable).const_mul _

end OMA.Aux260235

open OMA.Aux260235 in
theorem OMA.solution : type_of% @OMA.S_mo_260235.main := by
  have hN := newman fM fM_meas (fun u => mC_bound _) Gz Uz Uz_open Uz_half Gz_diff
    (fun z hz => lap_fM z hz)
  rw [Gz_zero] at hN
  have hre := ((Complex.continuous_re.tendsto 1).comp hN).comp Real.tendsto_log_atTop
  rw [Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have e1 : gT fM (Real.log x) 0 = ((∫ u in (0 : ℝ)..Real.log x, mR (Real.exp u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    unfold gT
    apply intervalIntegral.integral_congr
    intro u _
    simp [fM, mC_eq]
  simp only [Function.comp_apply]
  rw [e1, Complex.ofReal_re, integral_mR _ hlog, Real.exp_log (by linarith)]
