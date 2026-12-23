import OMAStatements.S_mo_43880
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace OMA.Mo43880

open OMA.S_mo_43880 Complex
open scoped Topology

def tube : Set (CSpace 2) :=
  {z | (z 0).re ^ 2 + (z 1).re ^ 2 < 1}

theorem mem_tube_iff (z : CSpace 2) :
    z ∈ tube ↔ (z 0).re ^ 2 + (z 1).re ^ 2 < 1 := Iff.rfl

theorem tube_convexDomain : convexDomain 2 tube := by
  refine ⟨⟨0, by norm_num [tube]⟩, ?_, ?_⟩
  · have hcont (i : Fin 2) : Continuous (fun z : CSpace 2 => (z i).re) :=
      Complex.continuous_re.comp (continuous_apply i)
    exact isOpen_Iio.preimage (((hcont 0).pow 2).add ((hcont 1).pow 2))
  · apply convex_iff_add_mem.mpr
    intro x hx y hy a b ha hb hab
    rw [mem_tube_iff] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h₀ : (a * (x 0).re + b * (y 0).re) ^ 2 ≤
        a * (x 0).re ^ 2 + b * (y 0).re ^ 2 := by
      calc
        _ = (a + b) * (a * (x 0).re ^ 2 + b * (y 0).re ^ 2) -
            a * b * ((x 0).re - (y 0).re) ^ 2 := by ring
        _ ≤ _ := by
          rw [hab, one_mul]
          exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    have h₁ : (a * (x 1).re + b * (y 1).re) ^ 2 ≤
        a * (x 1).re ^ 2 + b * (y 1).re ^ 2 := by
      calc
        _ = (a + b) * (a * (x 1).re ^ 2 + b * (y 1).re ^ 2) -
            a * b * ((x 1).re - (y 1).re) ^ 2 := by ring
        _ ≤ _ := by
          rw [hab, one_mul]
          exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    have hsx := mul_nonneg ha (sub_nonneg.mpr hx.le)
    have hsy := mul_nonneg hb (sub_nonneg.mpr hy.le)
    rcases lt_or_eq_of_le ha with ha' | ha'
    · have hstrict := mul_pos ha' (sub_pos.mpr hx)
      nlinarith
    · have hb' : b = 1 := by linarith
      simpa [← ha', hb'] using hy

theorem tube_unbounded : ¬ Bornology.IsBounded tube := by
  intro h
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp h
  let z : CSpace 2 := fun _ => (↑(R + 1) : ℂ) * Complex.I
  have hz : z ∈ tube := by norm_num [tube, z, Complex.mul_re]
  have hcoord := (Complex.abs_im_le_norm (z 0)).trans
    ((norm_le_pi_norm z 0).trans (hR z hz))
  have hi : (z 0).im = R + 1 := by simp [z, Complex.mul_im]
  rw [hi] at hcoord
  linarith [le_abs_self (R + 1)]

theorem tube_re_lt_one {z : CSpace 2} (hz : z ∈ tube) (i : Fin 2) :
    (z i).re < 1 := by
  have h := (mem_tube_iff z).mp hz
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · nlinarith [sq_nonneg ((z 0).re - 1), sq_nonneg (z 1).re]
  · nlinarith [sq_nonneg ((z 1).re - 1), sq_nonneg (z 0).re]

theorem tube_noComplexLine : noComplexLine 2 tube := by
  intro a v hv
  funext i
  have hreal (d : ℂ) : (d * v i).re = 0 := by
    by_contra hne
    let r : ℝ := (2 - (a i).re) / (d * v i).re
    have hr : r * (d * v i).re = 2 - (a i).re := div_mul_cancel₀ _ hne
    have hlt := tube_re_lt_one (hv ((r : ℂ) * d)) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re,
      mul_assoc, Complex.mul_re (r : ℂ), Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hlt
    rw [hr] at hlt
    linarith
  apply Complex.ext
  · simpa using hreal 1
  · simpa using hreal Complex.I


def disk : Set ℂ := Metric.ball 0 1

noncomputable def c : ℝ := Real.pi / 2

theorem cpos : 0 < c := by unfold c; positivity

def strip : Set ℂ := {z | |z.re| < 1}

noncomputable def mob (a : ℝ) (z : ℂ) : ℂ := (z - a) / (z + a)

theorem mob_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ‖mob a z‖ < 1 := by
  have hn : z + (a : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [mob, norm_div, div_lt_one (norm_pos_iff.mpr hn)]
  have hs : ‖z - (a : ℂ)‖ ^ 2 < ‖z + (a : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
    nlinarith [mul_pos hz ha]
  nlinarith [norm_nonneg (z - (a : ℂ)), norm_nonneg (z + (a : ℂ))]

noncomputable def half (w : ℂ) : ℂ := (1 + w) / (1 - w)

theorem half_pos {w : ℂ} (hw : w ∈ disk) : 0 < (half w).re := by
  have hw' : ‖w‖ < 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using hw
  have hne : 1 - w ≠ 0 := by
    intro h
    have he : w = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hw'
  have hn : normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  have hid : (half w).re = (1 - normSq w) / normSq (1 - w) := by
    rw [half, Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_add, zero_sub, Complex.normSq_apply]
    ring
  rw [hid]
  exact div_pos (sub_pos.mpr hn) (Complex.normSq_pos.mpr hne)

noncomputable def param (w : ℂ) : ℂ := (I / (c : ℂ)) * log (half w)

theorem param_diff : DifferentiableOn ℂ param disk := by
  intro w hw
  have hne : 1 - w ≠ 0 := by
    intro h
    have he : w = 1 := (sub_eq_zero.mp h).symm
    simp [disk, he, Metric.mem_ball] at hw
  have hh : DifferentiableAt ℂ half w := by
    unfold half
    fun_prop (discharger := assumption)
  have hl := Complex.differentiableAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl (half_pos hw)))
  exact ((differentiableAt_const _).mul (hl.comp w hh)).differentiableWithinAt

theorem param_mem {w : ℂ} (hw : w ∈ disk) : param w ∈ strip := by
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (half_pos hw))
  have hre : (param w).re = -(half w).arg / c := by
    rw [param, div_mul_eq_mul_div, Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, div_eq_mul_inv]
    field_simp [cpos.ne']
    exact Complex.log_im _
  change |(param w).re| < 1
  rw [hre, abs_div, abs_neg, abs_of_pos cpos, div_lt_one cpos]
  exact harg

theorem param_zero : param 0 = 0 := by simp [param, half]

theorem param_real (L : ℝ) (hL : 0 ≤ L) :
    let A := Real.exp (c * L)
    let r := (A - 1) / (A + 1)
    0 ≤ r ∧ r < 1 ∧ param (r : ℂ) = (L : ℂ) * I := by
  dsimp only
  set A := Real.exp (c * L) with hA
  have hApos : 0 < A := Real.exp_pos _
  have hAone : 1 ≤ A := Real.one_le_exp (mul_nonneg cpos.le hL)
  have hAplus : 0 < A + 1 := by positivity
  refine ⟨div_nonneg (sub_nonneg.mpr hAone) hAplus.le, ?_, ?_⟩
  · rw [div_lt_one hAplus]
    linarith
  · have hh : half (↑((A - 1) / (A + 1)) : ℂ) = (A : ℂ) := by
      have hA' : (A : ℂ) + 1 ≠ 0 := by exact_mod_cast hAplus.ne'
      unfold half
      push_cast
      field_simp [hA']
      <;> ring
    rw [param, hh, ← Complex.ofReal_log hApos.le, hA, Real.log_exp]
    push_cast
    field_simp [show (c : ℂ) ≠ 0 by exact_mod_cast cpos.ne']
    <;> ring

-- Apply Schwarz on the disk after converting the vertical strip to a half-plane.
theorem halfplane_harnack {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    (hp : ∀ z ∈ strip, 0 < (f z).re) {L : ℝ} (hL : 0 ≤ L) :
    (f ((L : ℂ) * I)).re ≤ Real.exp (c * L) * (f 0).re := by
  let a := (f 0).re
  let g : ℂ → ℂ := fun z => f (param z) - (f 0).im * I
  have ha : 0 < a := hp 0 (by norm_num [strip])
  have hg (z : ℂ) (hz : z ∈ disk) : 0 < (g z).re := by
    simpa [g, Complex.mul_re] using hp (param z) (param_mem hz)
  have hg0 : g 0 = (a : ℂ) := by
    rw [show g 0 = f (param 0) - (↑(f 0).im : ℂ) * I from rfl, param_zero,
      sub_eq_iff_eq_add]
    exact (Complex.re_add_im (f 0)).symm
  let k := fun z => mob a (g z)
  have hk0 : k 0 = 0 := by simp [k, hg0, mob]
  have gd : DifferentiableOn ℂ g disk :=
    (hf.comp param_diff (fun _ hz => param_mem hz)).sub (differentiableOn_const _)
  have kd : DifferentiableOn ℂ k disk := by
    intro z hz
    have hne : g z + (a : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [hg z hz]
    exact ((gd z hz).sub (differentiableWithinAt_const _)).div
      ((gd z hz).add (differentiableWithinAt_const _)) hne
  obtain ⟨hr0, hr1, he⟩ := param_real L hL
  let A := Real.exp (c * L)
  let r := (A - 1) / (A + 1)
  change 0 ≤ r at hr0
  change r < 1 at hr1
  change param (r : ℂ) = _ at he
  have hrmem : (r : ℂ) ∈ disk := by simpa [disk, Metric.mem_ball, dist_zero_right, abs_of_nonneg hr0] using hr1
  have hb : ‖k (r : ℂ)‖ ≤ r := by
    have hmaps : Set.MapsTo k disk (Metric.closedBall (k 0) 1) := by
      intro z hz
      have hh := mob_bound ha (hg z hz)
      simpa [Metric.mem_closedBall, hk0, dist_zero_right, k] using hh.le
    have hh := Complex.dist_le_dist_of_mapsTo_ball kd hmaps hrmem
    simpa [hk0, dist_zero_right, abs_of_nonneg hr0] using hh
  let z := g (r : ℂ)
  have hzp : 0 < z.re := hg _ hrmem
  have hn : z + (a : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  change ‖mob a z‖ ≤ r at hb
  rw [mob, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  have hs : ‖z - (a : ℂ)‖ ^ 2 ≤ (r * ‖z + (a : ℂ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hs
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero, add_zero] at hs
  have hr2 : 0 ≤ 1 - r * r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1.le)]
  have hsq : (z.re - a) ^ 2 ≤ (r * (z.re + a)) ^ 2 := by
    nlinarith [mul_nonneg hr2 (sq_nonneg z.im)]
  have hlin : z.re - a ≤ r * (z.re + a) := by
    by_contra! h
    have hnon := mul_nonneg hr0 (add_nonneg hzp.le ha.le)
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < z.re - a + r * (z.re + a) by linarith)]
  have hApos : 0 < A := Real.exp_pos _
  have hAp : 0 < A + 1 := by positivity
  dsimp [r] at hlin
  rw [div_mul_eq_mul_div, le_div_iff₀ hAp] at hlin
  have hzre : z.re = (f ((L : ℂ) * I)).re := by simp [z, g, he, Complex.mul_re]
  rw [hzre] at hlin
  dsimp [a, A] at *
  nlinarith

def realVec (a b : ℝ) : CSpace 2 := fun i => if i = 0 then (a : ℂ) else (b : ℂ)

noncomputable def imagVec (x y : ℝ) : CSpace 2 := I • realVec x y

@[simp] theorem realVec_zero (a b : ℝ) : realVec a b 0 = (a : ℂ) := by simp [realVec]

@[simp] theorem realVec_one (a b : ℝ) : realVec a b 1 = (b : ℂ) := by simp [realVec]

theorem imag_mem (x y : ℝ) : imagVec x y ∈ tube := by
  simp [mem_tube_iff, imagVec, Pi.smul_apply, Complex.I_mul_re]

noncomputable def proj (a b : ℝ) : CSpace 2 →L[ℂ] ℂ :=
  (a : ℂ) • ContinuousLinearMap.proj 0 + (b : ℂ) • ContinuousLinearMap.proj 1

@[simp] theorem proj_apply (a b : ℝ) (z : CSpace 2) :
    proj a b z = (a : ℂ) * z 0 + (b : ℂ) * z 1 := rfl

theorem proj_strip {a b : ℝ} (hu : a^2 + b^2 = 1) {z : CSpace 2} (hz : z ∈ tube) :
    proj a b z ∈ strip := by
  rw [mem_tube_iff] at hz
  change |(proj a b z).re| < 1
  simp only [proj_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hid : (a * (z 0).re + b * (z 1).re)^2 +
      (a * (z 1).re - b * (z 0).re)^2 =
      (a^2 + b^2) * ((z 0).re^2 + (z 1).re^2) := by ring
  rw [hu, one_mul] at hid
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (a * (z 1).re - b * (z 0).re),
    sq_nonneg (a * (z 0).re + b * (z 1).re - 1),
    sq_nonneg (a * (z 0).re + b * (z 1).re + 1)]

theorem line_mem {a b : ℝ} (hu : a^2 + b^2 = 1) (x y : ℝ) {z : ℂ} (hz : z ∈ strip) :
    imagVec x y + z • realVec a b ∈ tube := by
  have hh : z.re ^ 2 < 1 := by
    have := (abs_lt.mp (show |z.re| < 1 from hz))
    nlinarith [mul_pos (show 0 < 1 - z.re by linarith) (show 0 < 1 + z.re by linarith)]
  rw [mem_tube_iff]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, imagVec, realVec_zero,
    realVec_one, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_add, Complex.mul_re,
    Complex.ofReal_re, mul_zero, sub_zero]
  simp only [Complex.I_re, zero_mul, zero_add]
  convert hh using 1
  calc
    _ = z.re ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ = _ := by rw [hu, mul_one]

theorem line_diff (x y a b : ℝ) :
    Differentiable ℂ (fun z : ℂ => imagVec x y + z • realVec a b) := by fun_prop

theorem exp_strip_pos {z : ℂ} (hz : z ∈ strip) :
    0 < (Complex.exp (-(I * (c : ℂ)) * z)).re := by
  have hh : -(I * (c : ℂ)) * z = (c : ℂ) * (-I * z) := by ring
  rw [hh, Complex.exp_re]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, zero_add, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im,
    neg_mul, one_mul, sub_neg_eq_add, zero_sub]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have hz' := abs_lt.mp (show |z.re| < 1 from hz)
  change -c < c * -z.re ∧ c * -z.re < c
  constructor <;> nlinarith [mul_pos cpos (show 0 < 1 - z.re by linarith),
    mul_pos cpos (show 0 < 1 + z.re by linarith)]

theorem exp_imag (t : ℝ) :
    Complex.exp (-(I * (c : ℂ)) * ((t : ℂ) * I)) = (Real.exp (c * t) : ℂ) := by
  rw [Complex.ofReal_exp]
  push_cast
  congr 1
  calc
    _ = -(I * I) * ((c : ℂ) * (t : ℂ)) := by ring
    _ = _ := by simp [Complex.I_mul_I]

-- A straight strip connecting the two imaginary points gives the sharp asymptotic estimate.
theorem log_harnack_from_ray {a b : ℝ} (hu : a^2 + b^2 = 1) {H : CSpace 2 → ℂ}
    (hH : DifferentiableOn ℂ H tube) (hpos : ∀ z ∈ tube, 0 < (H z).re)
    (hray : ∀ t : ℝ, H (imagVec (t * a) (t * b)) = (Real.exp (c * t) : ℂ))
    (x y : ℝ) : Real.exp (c * (a*x + b*y)) ≤ (H (imagVec x y)).re := by
  let A := (H (imagVec x y)).re
  have hA : 0 < A := hpos _ (imag_mem _ _)
  let d := a*x + b*y
  by_contra! hbad
  change A < Real.exp (c*d) at hbad
  let B := Real.log A / c
  have hB : B < d := by
    have hh := Real.log_lt_log hA hbad
    rw [Real.log_exp] at hh
    exact (div_lt_iff₀ cpos).mpr (by simpa [mul_comm] using hh)
  have hAc : A = Real.exp (c*B) := by
    dsimp [B]
    rw [← mul_div_assoc, mul_comm c, mul_div_cancel_right₀ _ cpos.ne', Real.exp_log hA]
  let R := x^2 + y^2 - B^2
  obtain ⟨t, ht⟩ := exists_gt (max (max B d) (R / (2*(d-B))))
  have htB : B < t := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) ht
  have htd : d < t := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) ht
  have htR : R / (2*(d-B)) < t := lt_of_le_of_lt (le_max_right _ _) ht
  let dx := t*a-x
  let dy := t*b-y
  let L := Real.sqrt (dx^2 + dy^2)
  have hLsq : L^2 = dx^2 + dy^2 := Real.sq_sqrt (by positivity)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hid : dx^2 + dy^2 = t^2 - 2*t*d + x^2 + y^2 := by
    unfold dx dy d
    linear_combination t^2 * hu
  have hLp : 0 < L := by
    by_contra! h
    have hl0 : L = 0 := le_antisymm h hL
    have hdx : dx = 0 := by rw [hl0] at hLsq; nlinarith [sq_nonneg dy]
    have hdy : dy = 0 := by rw [hl0] at hLsq; nlinarith [sq_nonneg dx]
    have htd' : t = d := by
      unfold d
      calc
        t = t * (a^2 + b^2) := by rw [hu, mul_one]
        _ = a*x + b*y := by linear_combination a * hdx + b * hdy
    linarith
  have hunit : (dx/L)^2 + (dy/L)^2 = 1 := by
    field_simp [hLp.ne']
    linarith
  let f : ℂ → ℂ := fun z => H (imagVec x y + z • realVec (dx/L) (dy/L))
  have hfd : DifferentiableOn ℂ f strip :=
    hH.comp (line_diff x y _ _).differentiableOn (fun _ hz => line_mem hunit x y hz)
  have hfp (z : ℂ) (hz : z ∈ strip) : 0 < (f z).re := hpos _ (line_mem hunit x y hz)
  have hf0 : (f 0).re = A := by simp [f, A]
  have hfL : f ((L : ℂ) * I) = (Real.exp (c*t) : ℂ) := by
    have hh : imagVec x y + ((L : ℂ) * I) • realVec (dx/L) (dy/L) =
        imagVec (t*a) (t*b) := by
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;>
        simp only [imagVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realVec_zero, realVec_one] <;>
        push_cast <;> field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hLp.ne'] <;>
        simp only [dx, dy, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
    exact (congrArg H hh).trans (hray t)
  have hh := halfplane_harnack hfd hfp hL
  rw [hf0, hfL, Complex.ofReal_re, hAc, ← Real.exp_add, Real.exp_le_exp] at hh
  have hlin : t - B ≤ L := by
    apply (mul_le_mul_iff_right₀ cpos).mp
    nlinarith [hh]
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr htB.le) hlin 2
  rw [hLsq, hid] at hs
  have hcontr := (div_lt_iff₀ (show 0 < 2*(d-B) by linarith)).mp htR
  dsimp [R] at hcontr
  nlinarith

-- The two ends of the strip together determine the map on the imaginary plane.
theorem strip_left_inverse {a b : ℝ} (hu : a^2 + b^2 = 1) {h : CSpace 2 → ℂ}
    (hd : DifferentiableOn ℂ h tube) (hm : Set.MapsTo h tube strip)
    (hs : ∀ z ∈ strip, h (z • realVec a b) = z) (x y : ℝ) :
    h (imagVec x y) = ((a*x + b*y : ℝ) : ℂ) * I := by
  let w := h (imagVec x y)
  let d := a*x + b*y
  have hw := hm (imag_mem x y)
  change w ∈ strip at hw
  have ray (t : ℝ) : h (imagVec (t*a) (t*b)) = (t : ℂ) * I := by
    convert hs ((t : ℂ) * I) (by simp [strip, Complex.mul_re]) using 2
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;>
      simp only [imagVec, Pi.smul_apply, smul_eq_mul, realVec_zero, realVec_one,
        Complex.ofReal_mul] <;> ring
  let H : CSpace 2 → ℂ := fun z => Complex.exp (-(I * (c : ℂ)) * h z)
  have hdH : DifferentiableOn ℂ H tube :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hd)
  have hpH (z : CSpace 2) (hz : z ∈ tube) : 0 < (H z).re := exp_strip_pos (hm hz)
  have hb₁ := log_harnack_from_ray hu hdH hpH
    (fun t => (congrArg (fun z : ℂ => Complex.exp (-(I * (c : ℂ)) * z)) (ray t)).trans
      (exp_imag t)) x y
  let J : CSpace 2 → ℂ := fun z => Complex.exp (-(I * (c : ℂ)) * (-h z))
  have hdJ : DifferentiableOn ℂ J tube :=
    Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hd.neg)
  have hpJ (z : CSpace 2) (hz : z ∈ tube) : 0 < (J z).re := by
    apply exp_strip_pos
    change |(-h z).re| < 1
    simpa only [Complex.neg_re, abs_neg] using (show |(h z).re| < 1 from hm hz)
  have hu' : (-a)^2 + (-b)^2 = 1 := by nlinarith
  have hb₂ := log_harnack_from_ray hu' hdJ hpJ (fun t => by
    have hr := ray (-t)
    simp only [neg_mul, mul_neg] at hr
    change Complex.exp (-(I * (c : ℂ)) * (-h (imagVec (t * -a) (t * -b)))) = _
    simp only [mul_neg] 
    rw [hr]
    simpa using exp_imag t) x y
  have hb₁' : Real.exp (c*d) ≤ Real.exp (c*w.im) * Real.cos (-(c*w.re)) := by
    convert hb₁ using 1
    simp [H, w, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hb₂' : Real.exp (-(c*d)) ≤ Real.exp (-(c*w.im)) * Real.cos (c*w.re) := by
    convert hb₂ using 1
    · congr 1
      dsimp [d]
      ring
    · simp [J, w, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hle₁ : Real.exp (c*d) ≤ Real.exp (c*w.im) :=
    hb₁'.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
  have hle₂ : Real.exp (-(c*d)) ≤ Real.exp (-(c*w.im)) :=
    hb₂'.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
  rw [Real.exp_le_exp] at hle₁ hle₂
  have him : w.im = d := by
    exact (mul_left_cancel₀ cpos.ne' (le_antisymm (by linarith : c*w.im ≤ c*d) hle₁))
  rw [him, Real.cos_neg] at hb₁'
  have hcos : Real.cos (c*w.re) = 1 := le_antisymm (Real.cos_le_one _)
    ((mul_le_mul_iff_right₀ (Real.exp_pos (c*d))).mp (by simpa [mul_comm] using hb₁'))
  have habs : |c * w.re| < Real.pi := by
    rw [abs_mul, abs_of_pos cpos]
    have hh : c * |w.re| < c * 1 := mul_lt_mul_of_pos_left hw cpos
    have hc : c < Real.pi := by unfold c; linarith [Real.pi_pos]
    linarith
  have harg : c * w.re = 0 := by
    by_contra hn
    have hz : (0:ℝ) < |c * w.re| := abs_pos.mpr hn
    have ht := Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show |c*w.re| ∈ Set.Icc 0 Real.pi from ⟨abs_nonneg _, habs.le⟩) hz
    rw [Real.cos_abs, Real.cos_zero, hcos] at ht
    exact (lt_irrefl _ ht)
  have hre : w.re = 0 := (mul_eq_zero.mp harg).resolve_left cpos.ne'
  exact Complex.ext (by simpa using hre) (by simpa using him)

theorem proj_unit {a b : ℝ} (hu : a^2 + b^2 = 1) (z : ℂ) :
    proj a b (z • realVec a b) = z := by
  have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast hu
  simp only [proj_apply, Pi.smul_apply, smul_eq_mul, realVec_zero, realVec_one]
  linear_combination z * hc

theorem proj_imag (a b x y : ℝ) :
    proj a b (imagVec x y) = ((a*x+b*y : ℝ) : ℂ) * I := by
  simp [imagVec, Pi.smul_apply]
  push_cast
  ring

@[simp] theorem realVec_zero_zero : realVec 0 0 = 0 := by
  funext i
  simp [realVec]

@[simp] theorem imagVec_zero_zero : imagVec 0 0 = 0 := by simp [imagVec]

theorem imagVec_scale (a b t : ℝ) :
    imagVec (t*a) (t*b) = ((t : ℂ)*I) • realVec a b := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [imagVec, Pi.smul_apply, Complex.ofReal_mul] <;> ring

structure Realization where
  E : Set (CSpace 2)
  hE : IsOpen E
  conv : Convex ℝ E
  bounded : Bornology.IsBounded E
  F : CSpace 2 → CSpace 2
  G : CSpace 2 → CSpace 2
  dF : DifferentiableOn ℂ F tube
  dG : DifferentiableOn ℂ G E
  mF : Set.MapsTo F tube E
  mG : Set.MapsTo G E tube
  invF : ∀ z ∈ tube, G (F z) = z
  invG : ∀ w ∈ E, F (G w) = w

namespace Realization

variable (R : Realization)

noncomputable def L (p : CSpace 2) : CSpace 2 →L[ℂ] CSpace 2 := fderiv ℂ R.G (R.F p)

noncomputable def M (p : CSpace 2) : CSpace 2 →L[ℂ] CSpace 2 := fderiv ℂ R.F p

theorem F_deriv {p : CSpace 2} (hp : p ∈ tube) :
    HasFDerivAt R.F (R.M p) p :=
  (R.dF.differentiableAt (tube_convexDomain.2.1.mem_nhds hp)).hasFDerivAt

theorem G_deriv {p : CSpace 2} (hp : p ∈ tube) :
    HasFDerivAt R.G (R.L p) (R.F p) :=
  (R.dG.differentiableAt (R.hE.mem_nhds (R.mF hp))).hasFDerivAt

theorem LM {p : CSpace 2} (hp : p ∈ tube) (v : CSpace 2) :
    R.L p (R.M p v) = v := by
  have hh : R.G ∘ R.F =ᶠ[nhds p] id :=
    (show Set.EqOn (R.G ∘ R.F) id tube from R.invF).eventuallyEq_of_mem
      (tube_convexDomain.2.1.mem_nhds hp)
  have hc := (R.G_deriv hp).comp p (R.F_deriv hp)
  have he := hc.fderiv.symm.trans (hh.fderiv_eq.trans (hasFDerivAt_id p).fderiv)
  exact congrArg (fun q : CSpace 2 →L[ℂ] CSpace 2 => q v) he

theorem ML {p : CSpace 2} (hp : p ∈ tube) (v : CSpace 2) :
    R.M p (R.L p v) = v := by
  have hh : R.F ∘ R.G =ᶠ[nhds (R.F p)] id :=
    (show Set.EqOn (R.F ∘ R.G) id R.E from R.invG).eventuallyEq_of_mem
      (R.hE.mem_nhds (R.mF hp))
  have hd : HasFDerivAt R.F (R.M p) (R.G (R.F p)) := by
    rw [R.invF p hp]
    exact R.F_deriv hp
  have hc := hd.comp (R.F p) (R.G_deriv hp)
  have he := hc.fderiv.symm.trans (hh.fderiv_eq.trans (hasFDerivAt_id (R.F p)).fderiv)
  exact congrArg (fun q : CSpace 2 →L[ℂ] CSpace 2 => q v) he

-- Convex combinations followed by the inverse give new left inverses of the same strip.
theorem proj_fiber {a b : ℝ} (hu : a^2 + b^2 = 1) (x y : ℝ) :
    let d := a*x + b*y
    let p := imagVec (d*a) (d*b)
    proj a b (R.L p (R.F (imagVec x y) - R.F p)) = 0 := by
  let d := a*x+b*y
  let p := imagVec (d*a) (d*b)
  let q := imagVec x y
  let P := proj a b
  let s : CSpace 2 → CSpace 2 := fun z => P z • realVec a b
  have hp : p ∈ tube := imag_mem _ _
  have hq : q ∈ tube := imag_mem _ _
  have hs : Set.MapsTo s tube tube := by
    intro z hz
    simpa [s, P] using line_mem hu 0 0 (proj_strip hu hz)
  have hds : DifferentiableOn ℂ s tube := by
    have hh : Differentiable ℂ (fun z : CSpace 2 => P z) := P.differentiable
    exact (hh.smul (differentiable_const _)).differentiableOn
  have hsq : s q = p := by
    change proj a b (imagVec x y) • realVec a b = _
    rw [proj_imag]
    exact (imagVec_scale a b d).symm
  let path : ℝ → CSpace 2 := fun t => R.F p + t • (R.F q - R.F p)
  have heq (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      P (R.G (path t)) = (d : ℂ) * I := by
    let m : CSpace 2 → CSpace 2 := fun z => (1-t) • R.F (s z) + t • R.F z
    have hmd : DifferentiableOn ℂ m tube := by
      have hh := R.dF.comp hds hs
      intro z hz
      exact ((hh z hz).const_smul (1-t)).add ((R.dF z hz).const_smul t)
    have hm : Set.MapsTo m tube R.E := by
      intro z hz
      exact R.conv (R.mF (hs hz)) (R.mF hz) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let h : CSpace 2 → ℂ := fun z => P (R.G (m z))
    have hd : DifferentiableOn ℂ h tube :=
      P.differentiable.comp_differentiableOn (R.dG.comp hmd hm)
    have hm' : Set.MapsTo h tube strip := fun z hz => proj_strip hu (R.mG (hm hz))
    have hfix (z : ℂ) (hz : z ∈ strip) : h (z • realVec a b) = z := by
      have hzs : z • realVec a b ∈ tube := by simpa using line_mem hu 0 0 hz
      have hs' : s (z • realVec a b) = z • realVec a b := by
        change proj a b (z • realVec a b) • realVec a b = _
        rw [proj_unit hu]
      have hms : m (z • realVec a b) = R.F (z • realVec a b) := by
        dsimp [m]
        rw [hs', ← add_smul, sub_add_cancel, one_smul]
      change proj a b (R.G (m (z • realVec a b))) = _
      rw [hms, R.invF _ hzs, proj_unit hu]
    have hit := strip_left_inverse hu hd hm' hfix x y
    have hmp : m q = path t := by
      dsimp [m, path]
      rw [hsq, sub_smul, one_smul, smul_sub]
      abel
    change P (R.G (m q)) = _ at hit
    rwa [hmp] at hit
  let v := R.F q - R.F p
  let T : ℝ →L[ℝ] CSpace 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have path0 : path 0 = R.F p := by simp [path]
  have hpath : HasFDerivAt path T 0 := by
    simpa [path, T, v] using (hasFDerivAt_const (R.F p) (0:ℝ)).add T.hasFDerivAt
  have hG := (R.G_deriv hp).restrictScalars ℝ
  rw [← path0] at hG
  have hP := (P.hasFDerivAt (x := R.G (path 0))).restrictScalars ℝ
  have hcurve := (hP.comp 0 (hG.comp 0 hpath)).hasFDerivWithinAt (s := Set.Icc (0:ℝ) 1)
  have hconst := (hasFDerivAt_const (𝕜 := ℝ) ((d : ℂ) * I) (0:ℝ)).hasFDerivWithinAt
    (s := Set.Icc (0:ℝ) 1)
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have huniq := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) 0 h0
  have hd0 := (hconst.congr heq (heq 0 h0)).fderivWithin huniq
  have hdc := hcurve.fderivWithin huniq
  have he := hdc.symm.trans hd0
  simpa [T, v, P, q] using congrArg (fun m : ℝ →L[ℝ] ℂ => m 1) he

noncomputable def N (x y : ℝ) : CSpace 2 :=
  (-I) • R.L 0 (R.F (imagVec x y) - R.F 0)

theorem N_transport (x y : ℝ) :
    I • R.M 0 (R.N x y) = R.F (imagVec x y) - R.F 0 := by
  have h0 : (0 : CSpace 2) ∈ tube := by simpa using imag_mem 0 0
  rw [N, map_smul, R.ML h0, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem N_nonzero {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) : R.N x y ≠ 0 := by
  intro hn
  have h := R.N_transport x y
  rw [hn, map_zero, smul_zero] at h
  have he := sub_eq_zero.mp h.symm
  have h0 : (0 : CSpace 2) ∈ tube := by simpa using imag_mem 0 0
  have hi : imagVec x y = 0 := (R.invF _ (imag_mem x y)).symm.trans
    ((congrArg R.G he).trans (R.invF _ h0))
  rcases hxy with hx | hy
  · have hh := congrArg (fun z : CSpace 2 => (z 0).im) hi
    simp [imagVec, Pi.smul_apply, Complex.I_mul_im] at hh
    exact hx hh
  · have hh := congrArg (fun z : CSpace 2 => (z 1).im) hi
    simp [imagVec, Pi.smul_apply, Complex.I_mul_im] at hh
    exact hy hh

theorem radial {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ k : ℂ, k • R.N x y = realVec x y := by
  let D := Real.sqrt (x^2 + y^2)
  have hDp : 0 < D := by
    apply Real.sqrt_pos_of_pos
    rcases hxy with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg x, sq_nonneg y]
  have hDsq : D^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hu : (y/D)^2 + (-x/D)^2 = 1 := by
    field_simp [hDp.ne']
    linarith
  have hf := R.proj_fiber hu x y
  have hz : y / D * x + (-x / D) * y = 0 := by field_simp; ring
  dsimp only at hf
  rw [hz, zero_mul, zero_mul, imagVec_zero_zero] at hf
  have hn : proj (y/D) (-x/D) (R.N x y) = 0 := by rw [N, map_smul, hf, smul_zero]
  have hn' : (y : ℂ) * R.N x y 0 = (x : ℂ) * R.N x y 1 := by
    simp only [proj_apply, Complex.ofReal_div, Complex.ofReal_neg] at hn
    field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast hDp.ne'] at hn
    linear_combination hn
  have hnz := R.N_nonzero hxy
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hxy.resolve_left (fun hn => hn hx)
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    have h0 : R.N x y 0 = 0 := by
      rw [show (x : ℂ) = 0 by exact_mod_cast hx, zero_mul] at hn'
      exact (mul_eq_zero.mp hn').resolve_left hyc
    have h1 : R.N x y 1 ≠ 0 := by
      intro h1
      apply hnz
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> assumption
    refine ⟨(y : ℂ) / R.N x y 1, ?_⟩
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [Pi.smul_apply, h0]
      exact_mod_cast hx.symm
    · simp [Pi.smul_apply, div_mul_cancel₀ _ h1]
  · have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h0 : R.N x y 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, eq_comm] at hn'
      have h1 := (mul_eq_zero.mp hn').resolve_left hxc
      apply hnz
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> assumption
    refine ⟨(x : ℂ) / R.N x y 0, ?_⟩
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [Pi.smul_apply, div_mul_cancel₀ _ h0]
    · simp only [Pi.smul_apply, smul_eq_mul, realVec_one]
      rw [div_mul_eq_mul_div, div_eq_iff h0]
      exact hn'.symm

theorem radial_all (x y : ℝ) : ∃ k : ℂ, k • R.N x y = realVec x y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact ⟨0, by simp [hx, hy]⟩
  · exact R.radial (Or.inr hy)
  · exact R.radial (Or.inl hx)
  · exact R.radial (Or.inl hx)

noncomputable def K (x y : ℝ) : ℂ := Classical.choose (R.radial_all x y)

theorem K_eq (x y : ℝ) : R.K x y • R.N x y = realVec x y :=
  Classical.choose_spec (R.radial_all x y)

-- A nonzero fiber gives an affine formula for the reciprocal radial factor.
theorem K_affine_on {a b d : ℝ} (hu : a^2+b^2=1) (hd : d ≠ 0) :
    ∃ U V : ℂ, ∀ x y : ℝ, a*x+b*y=d →
      R.K x y = U*(x : ℂ) + V*(y : ℂ) := by
  let p := imagVec (d*a) (d*b)
  have hp : p ∈ tube := imag_mem _ _
  let P := (proj a b).comp ((R.L p).comp (I • R.M 0))
  let C := proj a b (R.L p (R.F p - R.F 0))
  have hline (x y : ℝ) (hxy : a*x+b*y=d) : P (R.N x y) = C := by
    have hf := R.proj_fiber hu x y
    dsimp only at hf
    rw [hxy] at hf
    change proj a b (R.L p (R.F (imagVec x y) - R.F p)) = 0 at hf
    change proj a b (R.L p (I • R.M 0 (R.N x y))) = C
    rw [R.N_transport]
    simp only [map_sub] at hf ⊢
    rw [sub_eq_zero.mp hf]
    simp [C, map_sub]
    ring
  have hzero (hC : C = 0) (x y : ℝ) (hxy : a*x+b*y=d) : P (realVec x y) = 0 := by
    rw [← R.K_eq x y, map_smul, hline x y hxy, hC, smul_zero]
  have hC : C ≠ 0 := by
    intro hc
    let U := P (realVec 1 0)
    let V := P (realVec 0 1)
    have hpcalc (x y : ℝ) : P (realVec x y) = (x : ℂ)*U + (y : ℂ)*V := by
      have he : realVec x y = (x : ℂ) • realVec 1 0 + (y : ℂ) • realVec 0 1 := by
        funext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> simp [Pi.smul_apply]
      rw [he, map_add, map_smul, map_smul]
      rfl
    have h₁ := hzero hc (d*a) (d*b) (by linear_combination d * hu)
    have h₂ := hzero hc (d*a-b) (d*b+a) (by linear_combination d * hu)
    rw [hpcalc, Complex.ofReal_mul, Complex.ofReal_mul] at h₁
    rw [hpcalc, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_mul] at h₂
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    have h₃ : (a : ℂ)*U + (b : ℂ)*V = 0 := by
      apply (mul_eq_zero.mp _).resolve_left hdc
      linear_combination h₁
    have h₄ : -(b : ℂ)*U + (a : ℂ)*V = 0 := by linear_combination h₂ - h₁
    have huc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast hu
    have hU : U = 0 := by linear_combination (a : ℂ)*h₃ - (b : ℂ)*h₄ - U*huc
    have hV : V = 0 := by linear_combination (b : ℂ)*h₃ + (a : ℂ)*h₄ - V*huc
    have hz (v : CSpace 2) : P v = 0 := by
      have he : v = v 0 • realVec 1 0 + v 1 • realVec 0 1 := by
        funext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl <;> simp [Pi.smul_apply]
      nth_rw 1 [he]
      simp only [map_add, map_smul, show P (realVec 1 0) = 0 from hU,
        show P (realVec 0 1) = 0 from hV, smul_zero, add_zero]
    have h0 : (0 : CSpace 2) ∈ tube := by simpa using imag_mem 0 0
    have hh := hz (R.L 0 ((-I) • R.M p (realVec a b)))
    change proj a b (R.L p (I • R.M 0 (R.L 0 ((-I) • R.M p (realVec a b))))) = 0 at hh
    rw [R.ML h0, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, R.LM hp] at hh
    have he := proj_unit hu 1
    rw [one_smul] at he
    rw [he] at hh
    exact one_ne_zero hh
  refine ⟨P (realVec 1 0)/C, P (realVec 0 1)/C, ?_⟩
  intro x y hxy
  have he : realVec x y = (x : ℂ) • realVec 1 0 + (y : ℂ) • realVec 0 1 := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [Pi.smul_apply]
  have hk := congrArg P (R.K_eq x y)
  rw [map_smul, hline x y hxy, he, map_add, map_smul, map_smul] at hk
  simp only [smul_eq_mul] at hk
  field_simp [hC]
  linear_combination hk

theorem K_affine (R : Realization) :
    ∃ A B C : ℂ, ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      R.K x y = A + B*(x : ℂ) + C*(y : ℂ) := by
  have vertical (x : ℝ) (hx : x ≠ 0) : ∃ U V : ℂ, ∀ y : ℝ,
      R.K x y = U + V*(y : ℂ) := by
    obtain ⟨U, V, h⟩ := R.K_affine_on (a := 1) (b := 0) (by norm_num) hx
    exact ⟨U*x, V, fun y => h x y (by simp)⟩
  have horizontal (y : ℝ) (hy : y ≠ 0) : ∃ U V : ℂ, ∀ x : ℝ,
      R.K x y = U + V*(x : ℂ) := by
    obtain ⟨U, V, h⟩ := R.K_affine_on (a := 0) (b := 1) (by norm_num) hy
    refine ⟨V*y, U, fun x => ?_⟩
    rw [h x y (by simp), add_comm]
  obtain ⟨U₁, V₁, h₁⟩ := horizontal 1 one_ne_zero
  obtain ⟨U₂, V₂, h₂⟩ := horizontal (-1) (by norm_num)
  let A := (U₁+U₂)/2
  let B := (V₁+V₂)/2
  let C := (U₁-U₂)/2
  let D := (V₁-V₂)/2
  have poly (x y : ℝ) (hx : x ≠ 0) :
      R.K x y = A+B*(x : ℂ)+C*(y : ℂ)+D*(x : ℂ)*(y : ℂ) := by
    obtain ⟨U, V, h⟩ := vertical x hx
    calc
      R.K x y = (R.K x 1 + R.K x (-1))/2 +
          (R.K x 1 - R.K x (-1))/2 * (y : ℂ) := by
        rw [h y, h 1, h (-1)]
        push_cast
        ring
      _ = _ := by
        rw [h₁, h₂]
        unfold A B C D
        ring
  let s := Real.sqrt (1/2)
  have hsp : 0 < s := Real.sqrt_pos_of_pos (by norm_num)
  have hs : s^2+s^2=1 := by
    have hh : s^2 = (1:ℝ)/2 := Real.sq_sqrt (by norm_num)
    linarith
  obtain ⟨U, V, hdiag⟩ := R.K_affine_on hs hsp.ne'
  have hD₁ := hdiag 1 0 (by ring)
  have hD₂ := hdiag (-1) 2 (by ring)
  have hD₃ := hdiag 2 (-1) (by ring)
  rw [poly 1 0 (by norm_num)] at hD₁
  rw [poly (-1) 2 (by norm_num)] at hD₂
  rw [poly 2 (-1) (by norm_num)] at hD₃
  push_cast at hD₁ hD₂ hD₃
  have hD : D = 0 := by linear_combination (3*hD₁ - hD₂ - 2*hD₃)/6
  refine ⟨A,B,C,fun x y hxy => ?_⟩
  by_cases hx : x = 0
  · subst x
    obtain ⟨U', V', h'⟩ := horizontal y (hxy.resolve_left (fun hn => hn rfl))
    have hz₁ := poly 1 y one_ne_zero
    have hz₂ := poly (-1) y (by norm_num)
    rw [h' 1, hD] at hz₁
    rw [h' (-1), hD] at hz₂
    rw [h' 0]
    push_cast at hz₁ hz₂ ⊢
    linear_combination (hz₁ + hz₂)/2
  · simpa [hD] using poly x y hx

theorem N_axis_cont (R : Realization) :
    ContinuousAt (fun x : ℝ => R.N x 0 0) 0 := by
  have hi : Continuous (fun x : ℝ => imagVec x 0) := by
    apply continuous_pi
    intro i
    have hh : i = 0 ∨ i = 1 := by omega
    rcases hh with rfl | rfl
    · have hcont : Continuous (fun x : ℝ => I*(x : ℂ)) :=
        continuous_const.mul Complex.continuous_ofReal
      simpa [imagVec, Pi.smul_apply] using hcont
    · simpa [imagVec, Pi.smul_apply] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  have h0 : (0 : CSpace 2) ∈ tube := by simpa using imag_mem 0 0
  have hf := (R.F_deriv h0).continuousAt
  have hF : ContinuousAt (fun x : ℝ => R.F (imagVec x 0)) 0 := by
    have hf' : ContinuousAt R.F (imagVec 0 0) := by simpa using hf
    exact hf'.comp (f := fun x : ℝ => imagVec x 0) hi.continuousAt
  have hL := ((-I) • R.L 0).continuous
  have hn : ContinuousAt (fun x : ℝ => R.N x 0) 0 :=
    hL.continuousAt.comp (hF.sub continuousAt_const)
  exact (continuous_apply (0 : Fin 2)).continuousAt.comp hn

theorem realization_impossible (R : Realization) : False := by
  obtain ⟨A,B,C,h⟩ := R.K_affine
  let P := fun (x y : ℝ) => A+B*(x : ℂ)+C*(y : ℂ)
  have hp (x y : ℝ) : P x y • R.N x y = realVec x y := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [hx, hy, N]
      · change (A+B*(x : ℂ)+C*(y : ℂ)) • _ = _
        rw [← h x y (Or.inr hy)]
        exact R.K_eq x y
    · change (A+B*(x : ℂ)+C*(y : ℂ)) • _ = _
      rw [← h x y (Or.inl hx)]
      exact R.K_eq x y
  have hA : A ≠ 0 := by
    intro ha
    let f := fun x : ℝ => B * R.N x 0 0
    have hf : ContinuousAt f 0 := continuousAt_const.mul R.N_axis_cont
    have hf0 : f 0 = 0 := by simp [f, N]
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
    let t := δ / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htδ : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith
    have hh := hdist htδ
    have hcomp := congrArg (fun z : CSpace 2 => z 0) (hp t 0)
    simp only [P, ha, zero_add, Complex.ofReal_zero, mul_zero, add_zero, Pi.smul_apply,
      smul_eq_mul, realVec_zero] at hcomp
    have hft : f t = 1 := by
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      apply mul_left_cancel₀ ht'
      dsimp [f]
      linear_combination hcomp
    rw [hft, hf0] at hh
    simpa [dist_zero_right] using hh
  obtain ⟨Q,hQ⟩ := isBounded_iff_forall_norm_le.mp R.bounded
  have h0 : (0 : CSpace 2) ∈ tube := by simpa using imag_mem 0 0
  have hq : 0 ≤ Q := (norm_nonneg _).trans (hQ _ (R.mF h0))
  let M := ‖R.L 0‖ * (Q + ‖R.F 0‖)
  have hM : 0 ≤ M := by positivity
  have hn (x y : ℝ) : ‖R.N x y‖ ≤ M := by
    unfold N
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    apply (R.L 0).le_opNorm _ |>.trans
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hQ _ (R.mF (imag_mem x y))) le_rfl))
      (norm_nonneg _)
  have hbound (x y : ℝ) (i : Fin 2) : ‖realVec x y i‖ ≤ M * ‖P x y‖ := by
    calc
      _ ≤ ‖realVec x y‖ := norm_le_pi_norm _ _
      _ = ‖P x y‖ * ‖R.N x y‖ := by rw [← hp x y, norm_smul]
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hn x y) (norm_nonneg (P x y))
  have no_large (u : ℝ) (hu : ∀ t : ℝ, |t*u| ≤ M*‖A‖) : u = 0 := by
    by_contra hn
    have hh : 0 < |u| := abs_pos.mpr hn
    obtain ⟨t, ht⟩ := exists_gt (max 0 (M*‖A‖ / |u|))
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht1 := (div_lt_iff₀ hh).mp (lt_of_le_of_lt (le_max_right _ _) ht)
    have hc := hu t
    rw [abs_mul, abs_of_pos ht0] at hc
    exact (not_lt_of_ge hc) ht1
  have no_kernel (u v : ℝ) (hk : B*(u : ℂ)+C*(v : ℂ)=0) : u = 0 ∧ v = 0 := by
    have hP (t : ℝ) : P (t*u) (t*v) = A := by
      unfold P
      push_cast
      linear_combination (t : ℂ)*hk
    constructor <;> apply no_large <;> intro t
    · simpa [hP t, Complex.norm_real] using hbound (t*u) (t*v) 0
    · simpa [hP t, Complex.norm_real] using hbound (t*u) (t*v) 1
  let D := B.re*C.im-B.im*C.re
  by_cases hD : D = 0
  · by_cases hb : B = 0
    · have h' := no_kernel 1 0 (by simp [hb])
      exact one_ne_zero h'.1
    · by_cases hr : B.re = 0
      · have hi : B.im ≠ 0 := by
          intro h
          apply hb
          exact Complex.ext (by simpa using hr) (by simpa using h)
        have hk : B*(C.im : ℂ)+C*((-B.im : ℝ) : ℂ)=0 := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
              sub_zero, Complex.zero_re, Complex.zero_im]
          · linear_combination hD
          · ring
        exact hi (neg_eq_zero.mp (no_kernel _ _ hk).2)
      · have hk : B*(C.re : ℂ)+C*((-B.re : ℝ) : ℂ)=0 := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
              sub_zero, Complex.zero_re, Complex.zero_im]
          · ring
          · linear_combination -hD
        exact hr (neg_eq_zero.mp (no_kernel _ _ hk).2)
  · let x := (A.im*C.re-A.re*C.im)/D
    let y := (A.re*B.im-A.im*B.re)/D
    have hz : P x y = 0 := by
      apply Complex.ext <;>
        simp only [P, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
          sub_zero, Complex.zero_re, Complex.zero_im] <;>
        dsimp [x,y] <;> field_simp [hD] <;> unfold D <;> ring
    have hx : x = 0 := by
      have hx' := hbound x y 0
      simp only [realVec_zero, Complex.norm_real, hz, norm_zero, mul_zero] at hx'
      exact abs_eq_zero.mp (le_antisymm hx' (abs_nonneg _))
    have hy : y = 0 := by
      have hy' := hbound x y 1
      simp only [realVec_one, Complex.norm_real, hz, norm_zero, mul_zero] at hy'
      exact abs_eq_zero.mp (le_antisymm hy' (abs_nonneg _))
    exact hA (by simpa [P, hx, hy] using hz)

end Realization

theorem tube_no_bounded_convex :
    ¬ ∃ E : Set (CSpace 2), convexDomain 2 E ∧
      Bornology.IsBounded E ∧ biholomorphic 2 tube E := by
  rintro ⟨E, ⟨_, hE, hconv⟩, hbounded, F, G, hF, hG, hFE, hGE, hGF, hFG⟩
  exact Realization.realization_impossible ⟨E, hE, hconv, hbounded, F, G, hF, hG, hFE, hGE, hGF, hFG⟩

end OMA.Mo43880

theorem OMA.solution : type_of% @OMA.S_mo_43880.main := by
  exact ⟨2, OMA.Mo43880.tube, by decide, OMA.Mo43880.tube_convexDomain,
    OMA.Mo43880.tube_unbounded, OMA.Mo43880.tube_noComplexLine,
    OMA.Mo43880.tube_no_bounded_convex⟩
