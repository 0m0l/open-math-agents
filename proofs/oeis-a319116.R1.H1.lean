import OMAReductions.R_oeis_a319116_R1

-- Proof of oeis-a319116.R1.H1 (dominant pole approximation for 1/(exp(x) + pi/2)).
-- Strategy:
-- 1. Match formal PowerSeries.coeff n (exp + C (pi/2))^-1 with iteratedDeriv n f 0 / n!
--    for f(z) = (exp z + pi/2)^-1 via Leibniz rule (iteratedDeriv_mul).
-- 2. Relate f(z) near 0 to pi * cot(pi * (w0 + (-I / (2 * pi)) * z)) with w0 in the upper
--    half-plane, and apply Mathlib's iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow.
-- 3. Split off the two closest poles m = 0, -1 (giving the exact cosine main term) and bound
--    the remaining sum over |2m + 1| >= 3 by a telescoping 1/((k+2)*(k+3)) series.

namespace OMA.A319116H1Proof

open Filter Topology Complex Finset
open scoped Real

private noncomputable def α : ℝ := Real.log (Real.pi / 2)
private noncomputable def r0 : ℝ := Real.sqrt (α ^ 2 + Real.pi ^ 2)
private noncomputable def θ0 : ℝ := Real.arctan (Real.pi / α)
private noncomputable def gC (z : ℂ) : ℂ := Complex.exp z + (Real.pi / 2 : ℂ)
private noncomputable def fC (z : ℂ) : ℂ := (gC z)⁻¹
private noncomputable def w0 : ℂ := (1 / 2 : ℂ) + Complex.I * ((α : ℂ) / (2 * (Real.pi : ℂ)))
private noncomputable def cStep : ℂ := -Complex.I / (2 * (Real.pi : ℂ))

private lemma alpha_pos : 0 < α := by
  unfold α
  apply Real.log_pos
  linarith [Real.pi_gt_three]

private lemma r0_pos : 0 < r0 := by
  unfold r0
  exact Real.sqrt_pos.mpr (by positivity)

private lemma r0_le : r0 ≤ (11 / 10 : ℝ) * Real.pi := by
  unfold r0
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hal : α ≤ Real.pi / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hal0 : 0 < α := alpha_pos
  have hsq : α ^ 2 + Real.pi ^ 2 ≤ ((11 / 10 : ℝ) * Real.pi) ^ 2 := by
    nlinarith [sq_nonneg α]
  have hrhs : 0 ≤ (11 / 10 : ℝ) * Real.pi := by positivity
  exact (Real.sqrt_le_iff.mpr ⟨hrhs, hsq⟩)

private lemma w0_mem_uhp : w0 ∈ UpperHalfPlane.upperHalfPlaneSet := by
  show 0 < w0.im
  unfold w0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hal : 0 < α := alpha_pos
  have him : ((1 / 2 : ℂ) + Complex.I * ((α : ℂ) / (2 * (Real.pi : ℂ)))).im = α / (2 * Real.pi) := by
    have hcoe : ((α : ℂ) / (2 * (Real.pi : ℂ))) = ((α / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoe, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [him]
  positivity

-- Section 1: Match formal PowerSeries coefficients with iterated derivatives at 0.

private lemma iteratedDeriv_complex_exp (k : ℕ) (z : ℂ) :
    iteratedDeriv k Complex.exp z = Complex.exp z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k Complex.exp = Complex.exp := funext ih
    rw [heq, Complex.deriv_exp]

private lemma iteratedDeriv_const_succ (k : ℕ) (c z : ℂ) :
    iteratedDeriv (k + 1) (fun _ : ℂ => c) z = 0 := by
  induction k generalizing z with
  | zero => simp [iteratedDeriv_succ]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) (fun _ : ℂ => c) = fun _ => 0 := funext ih
    rw [hfun, deriv_const]

private lemma iteratedDeriv_gC (k : ℕ) :
    iteratedDeriv k gC 0 = if k = 0 then 1 + (Real.pi / 2 : ℂ) else 1 := by
  cases k with
  | zero => simp [gC]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hadd : gC = fun z => Complex.exp z + (Real.pi / 2 : ℂ) := rfl
    rw [hadd, iteratedDeriv_fun_add (Complex.contDiff_exp.contDiffAt) contDiffAt_const]
    rw [iteratedDeriv_complex_exp, Complex.exp_zero, iteratedDeriv_const_succ, add_zero]

private lemma gC_zero_ne : gC 0 ≠ 0 := by
  have hpos : (0 : ℝ) < 1 + Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h : gC 0 = ((1 + Real.pi / 2 : ℝ) : ℂ) := by
    simp [gC]
  rw [h]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma coeff_inv_eq_iteratedDeriv (n : ℕ) :
    ((PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ : ℝ) : ℂ) =
      iteratedDeriv n fC 0 / (n.factorial : ℂ) := by
  let ps : PowerSeries ℝ := PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2)
  have hps0 : PowerSeries.constantCoeff ps ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + Real.pi / 2 := by linarith [Real.pi_gt_three]
    have : PowerSeries.constantCoeff ps = 1 + Real.pi / 2 := by
      simp [ps, PowerSeries.constantCoeff_exp]
    rw [this]
    exact hpos.ne'
  have hmulR : ps * ps⁻¹ = 1 := PowerSeries.mul_inv_cancel ps hps0
  let psC : PowerSeries ℂ := PowerSeries.map (algebraMap ℝ ℂ) ps
  let psiC : PowerSeries ℂ := PowerSeries.map (algebraMap ℝ ℂ) ps⁻¹
  let SC : PowerSeries ℂ := PowerSeries.mk (fun k => iteratedDeriv k fC 0 / (k.factorial : ℂ))
  have hpsC_coeff : ∀ k : ℕ, PowerSeries.coeff k psC = iteratedDeriv k gC 0 / (k.factorial : ℂ) := by
    intro k
    rw [PowerSeries.coeff_map, iteratedDeriv_gC k]
    cases k with
    | zero =>
      simp [ps, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
    | succ k =>
      simp [ps, PowerSeries.coeff_exp]
  have hmulC : psC * psiC = 1 := by
    change PowerSeries.map (algebraMap ℝ ℂ) ps * PowerSeries.map (algebraMap ℝ ℂ) ps⁻¹ = 1
    rw [← map_mul, hmulR, map_one]
  have hmulS : psC * SC = 1 := by
    ext k
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i psC * PowerSeries.coeff j SC)]
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    apply mul_left_cancel₀ hfac_ne
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.factorial : ℂ) * (PowerSeries.coeff i psC * PowerSeries.coeff (k - i) SC) =
          (k.choose i : ℂ) * iteratedDeriv i gC 0 * iteratedDeriv (k - i) fC 0 := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hpsC_coeff i]
      simp only [SC, PowerSeries.coeff_mk]
      have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hki_ne : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      rw [← hch]
      field_simp [hi_ne, hki_ne]
    rw [Finset.sum_congr rfl hterm]
    have hg_cd : ContDiffAt ℂ k gC 0 :=
      (Complex.contDiff_exp.add contDiff_const).contDiffAt
    have hf_cd : ContDiffAt ℂ k fC 0 := hg_cd.inv gC_zero_ne
    have hleib := (iteratedDeriv_mul (f := gC) (g := fC) hg_cd hf_cd).symm
    rw [hleib]
    have hev : (gC * fC) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
      have hcont : ContinuousAt gC 0 := hg_cd.continuousAt
      filter_upwards [hcont.eventually_ne gC_zero_ne] with z hz
      exact mul_inv_cancel₀ hz
    rw [hev.iteratedDeriv_eq k]
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_const_succ, PowerSeries.coeff_one]
      simp
  have hEq : psiC = SC := by
    calc psiC = psiC * 1 := (mul_one psiC).symm
      _ = psiC * (psC * SC) := by rw [hmulS]
      _ = (psC * psiC) * SC := by ring
      _ = 1 * SC := by rw [hmulC]
      _ = SC := one_mul SC
  have hcn := congrArg (PowerSeries.coeff n) hEq
  simpa [psiC, SC, PowerSeries.coeff_map, PowerSeries.coeff_mk] using hcn

-- Section 2: Cotangent representation of fC near 0 and iterated derivative formula.

private lemma cot_representation_near_zero :
    fC =ᶠ[𝓝 (0 : ℂ)]
      fun z => (1 / (Real.pi : ℂ)) +
        (Complex.I / (Real.pi : ℂ) ^ 2) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (w0 + cStep * z))) := by
  have hg_cont : ContinuousAt gC 0 := (Complex.continuous_exp.add continuous_const).continuousAt
  filter_upwards [hg_cont.eventually_ne gC_zero_ne] with z hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (w0 + cStep * z) =
      (Real.pi : ℂ) * Complex.I + (-(α : ℂ) + z) := by
    unfold w0 cStep
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hexp_val : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w0 + cStep * z)) =
      -(2 / (Real.pi : ℂ)) * Complex.exp z := by
    rw [hexp_arg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_add, Complex.exp_neg]
    have hα : Complex.exp (α : ℂ) = (Real.pi : ℂ) / 2 := by
      rw [← Complex.ofReal_exp]
      unfold α
      rw [Real.exp_log (by positivity : 0 < Real.pi / 2)]
      push_cast; rfl
    rw [hα]
    field_simp [hpi]
  rw [Complex.cot_pi_eq_exp_ratio, hexp_val]
  unfold gC at hz
  unfold fC gC
  have h1 : -(2 / (Real.pi : ℂ)) * Complex.exp z + 1 =
      ((Real.pi : ℂ) - 2 * Complex.exp z) / (Real.pi : ℂ) := by
    field_simp [hpi]
    ring
  have h2 : 1 - -(2 / (Real.pi : ℂ)) * Complex.exp z =
      ((Real.pi : ℂ) + 2 * Complex.exp z) / (Real.pi : ℂ) := by
    field_simp [hpi]
    ring
  have h3 : Complex.exp z + (Real.pi : ℂ) / 2 =
      ((Real.pi : ℂ) + 2 * Complex.exp z) / 2 := by
    ring
  have hne : (Real.pi : ℂ) + 2 * Complex.exp z ≠ 0 := by
    intro h
    apply hz
    rw [h3, h, zero_div]
  rw [h1, h2, h3]
  field_simp [hpi, hI, hne]
  ring

private lemma iteratedDeriv_comp_mul_at {n : ℕ} {h : ℂ → ℂ} {c : ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hh : ContDiffOn ℂ n h s) :
    ∀ z, c * z ∈ s →
      iteratedDeriv n (fun x => h (c * x)) z = c ^ n * iteratedDeriv n h (c * z) := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hcont_n : ContDiffOn ℂ n h s := hh.of_le (by exact_mod_cast Nat.le_succ n)
    have heq : iteratedDeriv n (fun x => h (c * x)) =ᶠ[𝓝 z]
        fun x => c ^ n * iteratedDeriv n h (c * x) := by
      have hopen : IsOpen {x : ℂ | c * x ∈ s} := hs.preimage (continuous_const.mul continuous_id)
      filter_upwards [hopen.mem_nhds hz] with x hx
      exact ih hcont_n x hx
    rw [iteratedDeriv_succ, heq.deriv_eq, iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n h) (c * z) := by
      have h1 := hh.differentiableOn_iteratedDerivWithin (m := n)
        (by exact_mod_cast Nat.lt_succ_self n) hs.uniqueDiffOn
      have heq' : iteratedDerivWithin n h s =ᶠ[𝓝 (c * z)] iteratedDeriv n h := by
        filter_upwards [hs.mem_nhds hz] with y hy
        exact iteratedDerivWithin_of_isOpen hs hy
      exact (h1.differentiableAt (hs.mem_nhds hz)).congr_of_eventuallyEq heq'.symm
    have hd : HasDerivAt (fun x => c ^ n * iteratedDeriv n h (c * x))
        (c ^ n * (deriv (iteratedDeriv n h) (c * z) * c)) z := by
      have h1 : HasDerivAt (fun x : ℂ => c * x) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      exact (hdiff.hasDerivAt.comp z h1).const_mul (c ^ n)
    rw [hd.deriv]
    ring

private lemma coeff_eq_tsum_poles {n : ℕ} (hn : 1 ≤ n) :
    ((PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ : ℝ) : ℂ) =
      ∑' m : ℤ, (2 / (Real.pi : ℂ)) /
        ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) ^ (n + 1) := by
  rw [coeff_inv_eq_iteratedDeriv n]
  rw [cot_representation_near_zero.iteratedDeriv_eq n]
  let cotPi : ℂ → ℂ := fun u => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)
  have hcot_cd : ContDiffOn ℂ n cotPi UpperHalfPlane.upperHalfPlaneSet := by
    intro u hu
    exact ContDiffWithinAt.mul contDiffWithinAt_const
      (cot_pi_mul_contDiffWithinAt n (UpperHalfPlane.coe_mem_integerComplement ⟨u, hu⟩))
  let shifted : ℂ → ℂ := fun y => cotPi (w0 + y)
  have hs_open : IsOpen {y : ℂ | w0 + y ∈ UpperHalfPlane.upperHalfPlaneSet} :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage (continuous_const.add continuous_id)
  have hshifted_cd : ContDiffOn ℂ n shifted {y : ℂ | w0 + y ∈ UpperHalfPlane.upperHalfPlaneSet} := by
    intro y hy
    have hcomp := (hcot_cd (w0 + y) hy).comp y
      ((contDiff_const.add contDiff_id).contDiffWithinAt) (fun _ hz => hz)
    exact hcomp
  have hzero_mem : cStep * 0 ∈ {y : ℂ | w0 + y ∈ UpperHalfPlane.upperHalfPlaneSet} := by
    simpa using w0_mem_uhp
  have hadd_cd : ContDiffAt ℂ n (fun z => (Complex.I / (Real.pi : ℂ) ^ 2) * cotPi (w0 + cStep * z)) 0 := by
    have hinner : ContDiffAt ℂ n (fun z => w0 + cStep * z) 0 :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    have hcot_at : ContDiffAt ℂ n cotPi (w0 + cStep * 0) :=
      (hcot_cd _ (by simpa using w0_mem_uhp)).contDiffAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simpa using w0_mem_uhp))
    have hcomp : ContDiffAt ℂ n (cotPi ∘ fun z => w0 + cStep * z) 0 := hcot_at.comp 0 hinner
    exact contDiffAt_const.mul hcomp
  have hstep1 : iteratedDeriv n (fun z => (1 / (Real.pi : ℂ)) +
      (Complex.I / (Real.pi : ℂ) ^ 2) * cotPi (w0 + cStep * z)) 0 =
      (Complex.I / (Real.pi : ℂ) ^ 2) * iteratedDeriv n (fun z => cotPi (w0 + cStep * z)) 0 := by
    rw [iteratedDeriv_fun_add contDiffAt_const hadd_cd]
    have hconst0 : iteratedDeriv n (fun _ : ℂ => (1 / (Real.pi : ℂ))) 0 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact iteratedDeriv_const_succ m _ 0
    rw [hconst0, zero_add, iteratedDeriv_const_mul_field]
  have hstep2 : iteratedDeriv n (fun z => cotPi (w0 + cStep * z)) 0 =
      cStep ^ n * iteratedDeriv n cotPi w0 := by
    change iteratedDeriv n (fun z => shifted (cStep * z)) 0 = _
    rw [iteratedDeriv_comp_mul_at hs_open hshifted_cd 0 hzero_mem, mul_zero]
    have hsh := congrFun (iteratedDeriv_comp_const_add n cotPi w0) 0
    simpa [shifted] using congrArg (cStep ^ n * ·) hsh
  have hstep3 : iteratedDeriv n cotPi w0 =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * ∑' m : ℤ, 1 / (w0 + (m : ℂ)) ^ (n + 1) := by
    rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet w0_mem_uhp]
    exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hn w0_mem_uhp
  change iteratedDeriv n (fun z => (1 / (Real.pi : ℂ)) +
      (Complex.I / (Real.pi : ℂ) ^ 2) * cotPi (w0 + cStep * z)) 0 / (n.factorial : ℂ) = _
  rw [hstep1, hstep2, hstep3]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcoeff_simp : (Complex.I / (Real.pi : ℂ) ^ 2) * (cStep ^ n *
      ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ∑' m : ℤ, 1 / (w0 + (m : ℂ)) ^ (n + 1))) /
      (n.factorial : ℂ) =
      ((Complex.I / (Real.pi : ℂ) ^ 2) * (Complex.I / (2 * (Real.pi : ℂ))) ^ n) *
        ∑' m : ℤ, 1 / (w0 + (m : ℂ)) ^ (n + 1) := by
    have hc : cStep ^ n * (-1 : ℂ) ^ n = (Complex.I / (2 * (Real.pi : ℂ))) ^ n := by
      rw [← mul_pow]
      congr 1
      unfold cStep
      ring
    have h1 : cStep ^ n * ((-1 : ℂ) ^ n * (n.factorial : ℂ) *
        ∑' m : ℤ, 1 / (w0 + (m : ℂ)) ^ (n + 1)) =
        (Complex.I / (2 * (Real.pi : ℂ))) ^ n * (n.factorial : ℂ) *
          ∑' m : ℤ, 1 / (w0 + (m : ℂ)) ^ (n + 1) := by
      rw [← hc]
      ring
    rw [h1]
    field_simp [hfac_ne]
  rw [hcoeff_simp, ← tsum_mul_left]
  congr 1
  ext m
  have hw_fac : w0 + (m : ℂ) =
      (Complex.I / (2 * (Real.pi : ℂ))) *
        ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) := by
    unfold w0
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hw_fac, mul_pow, pow_succ (Complex.I / (2 * (Real.pi : ℂ))) n]
  have hbase_ne : (Complex.I / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero hI (mul_ne_zero (by norm_num) hpi)
  have hpow_ne : (Complex.I / (2 * (Real.pi : ℂ))) ^ n ≠ 0 := pow_ne_zero n hbase_ne
  field_simp [hpi, hI, hbase_ne, hpow_ne]

-- Section 3: Evaluate the two dominant poles m = 0 and m = -1.

private lemma pole_polar_pos :
    (α : ℂ) + Complex.I * (Real.pi : ℂ) = (r0 : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) := by
  have hal : 0 < α := alpha_pos
  have hr : 0 < r0 := r0_pos
  have hsqrt : Real.sqrt (1 + (Real.pi / α) ^ 2) = r0 / α := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    unfold r0
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hal.ne']
  have hcos : Real.cos θ0 = α / r0 := by
    unfold θ0
    rw [Real.cos_arctan, hsqrt]
    field_simp [hal.ne', hr.ne']
  have hsin : Real.sin θ0 = Real.pi / r0 := by
    unfold θ0
    rw [Real.sin_arctan, hsqrt]
    field_simp [hal.ne', hr.ne']
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

private lemma pole_polar_neg :
    (α : ℂ) - Complex.I * (Real.pi : ℂ) = (r0 : ℂ) * Complex.exp (-((θ0 : ℂ) * Complex.I)) := by
  have hal : 0 < α := alpha_pos
  have hr : 0 < r0 := r0_pos
  have hsqrt : Real.sqrt (1 + (Real.pi / α) ^ 2) = r0 / α := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    unfold r0
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hal.ne']
  have hcos : Real.cos θ0 = α / r0 := by
    unfold θ0
    rw [Real.cos_arctan, hsqrt]
    field_simp [hal.ne', hr.ne']
  have hsin : Real.sin θ0 = Real.pi / r0 := by
    unfold θ0
    rw [Real.sin_arctan, hsqrt]
    field_simp [hal.ne', hr.ne']
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

private lemma dominant_poles_sum (n : ℕ) :
    (2 / (Real.pi : ℂ)) / ((α : ℂ) - Complex.I * ((2 * (0 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) ^ (n + 1) +
    (2 / (Real.pi : ℂ)) / ((α : ℂ) - Complex.I * ((2 * (-1 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) ^ (n + 1) =
      (((4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0) : ℝ) : ℂ) := by
  have h0 : ((α : ℂ) - Complex.I * ((2 * (0 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) =
      (r0 : ℂ) * Complex.exp (-((θ0 : ℂ) * Complex.I)) := by
    simpa using pole_polar_neg
  have h1 : ((α : ℂ) - Complex.I * ((2 * (-1 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) =
      (r0 : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) := by
    have : ((α : ℂ) - Complex.I * ((2 * (-1 : ℤ) + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) =
        (α : ℂ) + Complex.I * (Real.pi : ℂ) := by
      push_cast; ring
    rw [this]
    exact pole_polar_pos
  rw [h0, h1, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hr : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hinv_pos : (Complex.exp (((n + 1 : ℕ) : ℂ) * ((θ0 : ℂ) * Complex.I)))⁻¹ =
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hinv_neg : (Complex.exp (((n + 1 : ℕ) : ℂ) * (-((θ0 : ℂ) * Complex.I))))⁻¹ =
      Complex.exp (((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hcosC : (((Real.cos (((n + 1 : ℕ) : ℝ) * θ0)) : ℝ) : ℂ) =
      (Complex.exp (((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I) +
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast; ring
  have hrew1 : (2 / (Real.pi : ℂ)) / ((r0 : ℂ) ^ (n + 1) * Complex.exp (((n + 1 : ℕ) : ℂ) * -((θ0 : ℂ) * Complex.I))) =
      (2 / (Real.pi : ℂ)) / (r0 : ℂ) ^ (n + 1) * Complex.exp (((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _), hinv_neg]
  have hrew2 : (2 / (Real.pi : ℂ)) / ((r0 : ℂ) ^ (n + 1) * Complex.exp (((n + 1 : ℕ) : ℂ) * ((θ0 : ℂ) * Complex.I))) =
      (2 / (Real.pi : ℂ)) / (r0 : ℂ) ^ (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I)) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _), hinv_pos]
  rw [hrew1, hrew2]
  have hrhs : (((4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0) : ℝ) : ℂ) =
      (4 / (Real.pi : ℂ)) / (r0 : ℂ) ^ (n + 1) *
        ((Complex.exp (((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I) +
          Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ0 : ℂ) * Complex.I))) / 2) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hcosC]
  rw [hrhs]
  field_simp [hr, hpi]
  ring

-- Section 4: Telescoping tail bound for all n >= 2.

private lemma hasSum_telescope :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) =
      1 / 2 - 1 / ((N : ℝ) + 2) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 3 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 1 + 2 = (N : ℝ) + 3 := by ring
      rw [h3]
      field_simp [h1, h2]
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have hinf : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hinf
  simpa using tendsto_const_nhds.sub htend

private lemma tail_sum_bound {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))) ∧
    ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) ≤
      (1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8) := by
  have hterm_le : ∀ k : ℕ,
      (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1)) ≤
        (1 / 3 : ℝ) ^ (n - 2) * ((1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)))) := by
    intro k
    have h3 : (3 : ℝ) ^ (n - 2) ≤ (2 * (k : ℝ) + 5) ^ (n - 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - 2)
    have hcub : 4 * ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ (2 * (k : ℝ) + 5) ^ 3 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg (k : ℝ)]
    have hsplit : (2 * (k : ℝ) + 5) ^ (n + 1) =
        (2 * (k : ℝ) + 5) ^ (n - 2) * (2 * (k : ℝ) + 5) ^ 3 := by
      rw [← pow_add, show n - 2 + 3 = n + 1 by omega]
    have hprod : (3 : ℝ) ^ (n - 2) * (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤
        (2 * (k : ℝ) + 5) ^ (n + 1) := by
      rw [hsplit]
      exact mul_le_mul h3 hcub (by positivity) (by positivity)
    have h1 : (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1)) ≤
        1 / ((3 : ℝ) ^ (n - 2) * (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3))) :=
      one_div_le_one_div_of_le (by positivity) hprod
    refine h1.trans_eq ?_
    rw [one_div_pow]
    field_simp
  have hdom_sum : Summable (fun k : ℕ =>
      (1 / 3 : ℝ) ^ (n - 2) * ((1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))))) :=
    (hasSum_telescope.summable.mul_left _).mul_left _
  have hshift_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm_le hdom_sum
  have hfull_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))) := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ => (1 : ℝ) / ((2 * ((k + 1 : ℕ) : ℝ) + 3) ^ (n + 1))) =
        (fun k : ℕ => (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1))) := by
      ext k; congr 2; push_cast; ring
    rwa [heq]
  refine ⟨hfull_sum, ?_⟩
  rw [hfull_sum.tsum_eq_zero_add]
  have hzero : (1 : ℝ) / ((2 * ((0 : ℕ) : ℝ) + 3) ^ (n + 1)) = (1 / 3 : ℝ) ^ (n - 2) * (1 / 27) := by
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [one_div_pow, show (27 : ℝ) = 3 ^ 3 by norm_num, one_div_mul_one_div, ← pow_add,
      show n - 2 + 3 = n + 1 by omega]
  have hshift_eq : (∑' k : ℕ, (1 : ℝ) / ((2 * ((k + 1 : ℕ) : ℝ) + 3) ^ (n + 1))) =
      ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1)) := by
    congr 1; ext k; push_cast; ring_nf
  rw [hzero, hshift_eq]
  have htsum_le : (∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 5) ^ (n + 1))) ≤
      ∑' k : ℕ, (1 / 3 : ℝ) ^ (n - 2) * ((1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)))) :=
    hshift_sum.tsum_le_tsum hterm_le hdom_sum
  have heval : (∑' k : ℕ, (1 / 3 : ℝ) ^ (n - 2) * ((1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))))) =
      (1 / 3 : ℝ) ^ (n - 2) * (1 / 8) := by
    rw [tsum_mul_left, tsum_mul_left, hasSum_telescope.tsum_eq]
    ring
  linarith

private lemma pole_term_norm_le {n : ℕ} (m : ℤ) (hm : (3 : ℝ) ≤ |(2 * (m : ℝ) + 1)|) :
    ‖(2 / (Real.pi : ℂ)) /
      ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) ^ (n + 1)‖ ≤
      (2 / Real.pi) / (|(2 * (m : ℝ) + 1)| * Real.pi) ^ (n + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have him : ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)).im =
      -((2 * (m : ℝ) + 1) * Real.pi) := by
    push_cast
    simp [Complex.sub_im, Complex.mul_im]
  have hnorm_ge : |(2 * (m : ℝ) + 1)| * Real.pi ≤
      ‖(α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ))
    rw [him, abs_neg, abs_mul, abs_of_pos hpi] at h1
    exact h1
  rw [norm_div, norm_pow, norm_div, (by norm_num : ‖(2 : ℂ)‖ = 2),
    Complex.norm_real, Real.norm_of_nonneg hpi.le]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hnorm_ge (n + 1))

end OMA.A319116H1Proof

theorem OMA.solution : OMA.R_oeis_a319116_R1.H1 := by
  intro n hn
  open OMA.A319116H1Proof in
  let term : ℤ → ℂ := fun m =>
    (2 / (Real.pi : ℂ)) /
      ((α : ℂ) - Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) ^ (n + 1)
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨htail_sum, htail_le⟩ := tail_sum_bound hn
  have hpos_bound : ∀ k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖ ≤
      (2 / Real.pi) / Real.pi ^ (n + 1) * ((1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))) := by
    intro k
    have hm : (3 : ℝ) ≤ |(2 * (((k + 1 : ℕ) : ℤ) : ℝ) + 1)| := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := pole_term_norm_le (n := n) ((k + 1 : ℕ) : ℤ) hm
    refine h1.trans_eq ?_
    have habs : |(2 * (((k + 1 : ℕ) : ℤ) : ℝ) + 1)| = 2 * (k : ℝ) + 3 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [habs, mul_pow]
    field_simp [hpi.ne']
  have hneg_bound : ∀ k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖ ≤
      (2 / Real.pi) / Real.pi ^ (n + 1) * ((1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1))) := by
    intro k
    let m : ℤ := -((k + 2 : ℕ) : ℤ)
    have habs : |(2 * (m : ℝ) + 1)| = 2 * (k : ℝ) + 3 := by
      simp only [m]
      push_cast
      have hneg : 2 * -((k : ℝ) + 2) + 1 = -(2 * (k : ℝ) + 3) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    have hm : (3 : ℝ) ≤ |(2 * (m : ℝ) + 1)| := by
      rw [habs]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := pole_term_norm_le (n := n) m hm
    refine h1.trans_eq ?_
    rw [habs, mul_pow]
    field_simp [hpi.ne']
  have hsum_pos_shift : Summable (fun k : ℕ => term ((k + 1 : ℕ) : ℤ)) :=
    Summable.of_norm_bounded (htail_sum.mul_left _) hpos_bound
  have hsum_neg_shift : Summable (fun k : ℕ => term (-((k + 2 : ℕ) : ℤ))) :=
    Summable.of_norm_bounded (htail_sum.mul_left _) hneg_bound
  have hsum_nat : Summable (fun k : ℕ => term (k : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_pos_shift
  have hsum_neg : Summable (fun k : ℕ => term (-((k : ℤ) + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact hsum_neg_shift
  have hcoeff := coeff_eq_tsum_poles (n := n) (by omega)
  change ((PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ : ℝ) : ℂ) =
      ∑' m : ℤ, term m at hcoeff
  rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg,
    hsum_nat.tsum_eq_zero_add, hsum_neg.tsum_eq_zero_add] at hcoeff
  have hneg_shift_eq : (∑' k : ℕ, term (-(((k + 1 : ℕ) : ℤ) + 1))) =
      ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)) := rfl
  rw [hneg_shift_eq] at hcoeff
  have hdom : term 0 + term (-1) =
      (((4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0) : ℝ) : ℂ) :=
    dominant_poles_sum n
  have hdiffC :
      (((PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ -
        (4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0) : ℝ) : ℂ)) =
      (∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))) := by
    rw [Complex.ofReal_sub, hcoeff, ← hdom]
    have h0' : term ((0 : ℕ) : ℤ) = term 0 := rfl
    have h1' : term (-(((0 : ℕ) : ℤ) + 1)) = term (-1) := rfl
    rw [h0', h1']
    ring
  have habs_eq : |PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ -
        (4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0)| =
      ‖(∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)))‖ := by
    rw [← hdiffC, Complex.norm_real, Real.norm_eq_abs]
  change |PowerSeries.coeff n (PowerSeries.exp ℝ + PowerSeries.C (Real.pi / 2))⁻¹ -
        (4 / Real.pi) / r0 ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * θ0)| ≤
      (4 / Real.pi) / r0 ^ (n + 1) * (1 / 2 : ℝ) ^ n
  rw [habs_eq]
  have htri : ‖(∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)))‖ ≤
      (∑' k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖) + (∑' k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖) :=
    (norm_add_le _ _).trans (add_le_add (norm_tsum_le_tsum_norm hsum_pos_shift.norm)
      (norm_tsum_le_tsum_norm hsum_neg_shift.norm))
  have hb1 : (∑' k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖) ≤
      (2 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) := by
    rw [← tsum_mul_left]
    exact hsum_pos_shift.norm.tsum_le_tsum hpos_bound (htail_sum.mul_left _)
  have hb2 : (∑' k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖) ≤
      (2 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) := by
    rw [← tsum_mul_left]
    exact hsum_neg_shift.norm.tsum_le_tsum hneg_bound (htail_sum.mul_left _)
  have hsum_bd : ‖(∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)))‖ ≤
      (4 / Real.pi) / Real.pi ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) := by
    have h1 : (∑' k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖) + (∑' k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖) ≤
        (4 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) := by
      calc (∑' k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖) + (∑' k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖)
          ≤ (2 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) +
            (2 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) :=
            add_le_add hb1 hb2
        _ = (4 / Real.pi) / Real.pi ^ (n + 1) * ∑' k : ℕ, (1 : ℝ) / ((2 * (k : ℝ) + 3) ^ (n + 1)) := by
            ring
    exact (htri.trans h1).trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
  refine hsum_bd.trans ?_
  have hr_pos : 0 < r0 := r0_pos
  have hr_ratio : (r0 / Real.pi) ^ (n + 1) ≤ (11 / 10 : ℝ) ^ (n + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    exact (div_le_iff₀ hpi).mpr r0_le
  have hstep_pow : (11 / 10 : ℝ) ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) ≤
      (1 / 2 : ℝ) ^ n := by
    have hsplit1 : (11 / 10 : ℝ) ^ (n + 1) = (11 / 10 : ℝ) ^ 3 * (11 / 10 : ℝ) ^ (n - 2) := by
      rw [← pow_add, show 3 + (n - 2) = n + 1 by omega]
    have hsplit2 : (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]
    rw [hsplit1, hsplit2]
    have hmul : (11 / 10 : ℝ) ^ 3 * (11 / 10 : ℝ) ^ (n - 2) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) =
        ((11 / 10 : ℝ) ^ 3 * (1 / 27 + 1 / 8)) * (11 / 30 : ℝ) ^ (n - 2) := by
      rw [show (11 / 30 : ℝ) = (11 / 10 : ℝ) * (1 / 3 : ℝ) by norm_num, mul_pow]
      ring
    rw [hmul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) (n - 2))
      (by positivity) (by norm_num)
  have hkey : (r0 / Real.pi) ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) ≤ (1 / 2 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hr_ratio (by positivity)).trans hstep_pow
  have hdiv : 1 / Real.pi ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) ≤
      1 / r0 ^ (n + 1) * (1 / 2 : ℝ) ^ n := by
    rw [div_pow] at hkey
    have hmul := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ 1 / r0 ^ (n + 1) by positivity)
    have hcancel : 1 / r0 ^ (n + 1) * (r0 ^ (n + 1) / Real.pi ^ (n + 1) *
        ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8))) =
        1 / Real.pi ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) := by
      field_simp [hr_pos.ne', hpi.ne']
    rwa [hcancel] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 4 / Real.pi by positivity)
  have hL : 4 / Real.pi * (1 / Real.pi ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8))) =
      4 / Real.pi / Real.pi ^ (n + 1) * ((1 / 3 : ℝ) ^ (n - 2) * (1 / 27 + 1 / 8)) := by ring
  have hR : 4 / Real.pi * (1 / r0 ^ (n + 1) * (1 / 2 : ℝ) ^ n) =
      4 / Real.pi / r0 ^ (n + 1) * (1 / 2 : ℝ) ^ n := by ring
  linarith
