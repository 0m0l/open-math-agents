import OMAStatements.S_mo_261584
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
Fourier inversion for the lattice walk in MathOverflow question 261584.
Source: https://mathoverflow.net/questions/261584
-/

open OMA.S_mo_261584 Filter MeasureTheory Real Set
open scoped Topology BigOperators

private noncomputable def mean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

private lemma mean_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

private lemma mean_mul {ι : Type*} [Fintype ι] (k : ℝ) (f : ι → ℝ) :
    mean (fun i => k * f i) = k * mean f := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

private lemma mean_const {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℝ) :
    mean (fun _ : ι => k) = k := by
  simp [mean, mul_div_cancel_left₀, Fintype.card_ne_zero]

private lemma mean_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div]
  rw [mul_comm (Fintype.card ι : ℝ)]

private noncomputable def coord (m : ℕ) (i : Fin (2*m+1)) : ℝ := centered m i

private lemma range_sq_shift (n : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) - z)^2 =
      n * ((n : ℝ)-1) * (2*n-1) / 6 - z*n*(n-1) + n*z^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma range_shift (n : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) - z) = n * ((n : ℝ)-1) / 2 - n*z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma mean_coord (m : ℕ) : mean (coord m) = 0 := by
  simp only [mean, coord, centered, Int.cast_sub, Int.cast_natCast, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) - m),
    range_shift, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma mean_coord_sq (m : ℕ) : mean (fun i => coord m i ^ 2) = variance m := by
  simp only [mean, coord, centered, Int.cast_sub, Int.cast_natCast, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) - m)^2),
    range_sq_shift, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    variance]
  field_simp
  ring

private lemma mean_affine (m : ℕ) (r k : ℝ) :
    mean (fun i => (r * coord m i + k)^2) = r^2 * variance m + k^2 := by
  have h (x : ℝ) : (r*x+k)^2 = (r^2*x^2 + (2*r*k)*x) + k^2 := by ring
  simp only [h, mean_add, mean_mul, mean_coord_sq, mean_coord, mean_const, mul_zero, add_zero]

private lemma moment (a b c d : ℕ) (s t : ℝ) :
    mean (fun x => (s * (reTerm a b c d x : ℝ) + t * (imTerm a b c d x : ℝ))^2) =
    (variance a * variance c + variance b * variance d)*s^2 +
    (variance a * variance d + variance b * variance c)*t^2 := by
  rw [mean_prod]
  simp_rw [mean_prod (ι := Fin (2*b+1)), mean_prod (ι := Fin (2*c+1))]
  have co (m) (i) : ((centered m i : ℤ) : ℝ) = coord m i := rfl
  simp only [reTerm, imTerm, Int.cast_add, Int.cast_sub, Int.cast_mul, co]
  have h (A B C D : ℝ) : s*(A*C+B*D)+t*(A*D-B*C) =
      (s*B+t*A)*D + (s*A-t*B)*C := by ring
  simp only [h, mean_affine]
  simp only [mul_pow, mean_add, mean_const, mean_mul, mean_coord_sq]
  have weight (m : ℕ) (r k v : ℝ) :
      mean (fun i => (r*coord m i+k)^2*v) = v*(r^2*variance m+k^2) := by
    simp_rw [mul_comm _ v, mean_mul, mean_affine]
  have subform (A B : ℝ) : s*A-t*B = (-t)*B+s*A := by ring
  simp only [subform, weight, mean_mul, mean_add, mean_const, mul_pow, mean_coord_sq]
  ring

private noncomputable def phi (a b c d : ℕ) (s t : ℝ) :=
  mean (fun x => cos (s * reTerm a b c d x + t * imTerm a b c d x))

private lemma centered_rev (m : ℕ) (i : Fin (2*m+1)) :
    centered m i.rev = -centered m i := by
  simp only [centered, Fin.val_rev]
  omega

private lemma sin_cancel (a b c d : ℕ) (s t : ℝ) :
    ∑ x, sin (s * reTerm a b c d x + t * imTerm a b c d x) = 0 := by
  let e : Equiv.Perm (Sample a b c d) :=
    Fin.revPerm.prodCongr (Fin.revPerm.prodCongr (Equiv.refl _))
  let f (x : Sample a b c d) := sin (s * reTerm a b c d x + t * imTerm a b c d x)
  have he (x) : f (e x) = -f x := by
    change sin (s * ((centered a x.1.rev * centered c x.2.2.1 +
      centered b x.2.1.rev * centered d x.2.2.2 : ℤ) : ℝ) +
      t * ((centered a x.1.rev * centered d x.2.2.2 -
      centered b x.2.1.rev * centered c x.2.2.1 : ℤ) : ℝ)) = _
    rw [← sin_neg]
    congr 1
    simp only [centered_rev, reTerm, imTerm, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg]
    ring
  have H := Equiv.sum_comp e f
  simp only [he, Finset.sum_neg_distrib] at H
  change ∑ x, f x = 0
  linarith

private lemma cos_power_sum {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∑ i, sin (f i) = 0) (n : ℕ) :
    (∑ i, cos (f i))^n = ∑ x : Fin n → ι, cos (∑ i, f (x i)) := by
  classical
  let z (x : ι) := Complex.exp ((f x : ℂ) * Complex.I)
  have hz : ((∑ i, cos (f i) : ℝ) : ℂ) = ∑ i, z i := by
    apply Complex.ext
    · simp [z, Complex.re_sum, -Complex.ofReal_cos]
    · simp [z, Complex.im_sum, hf]
  have hp : (∑ i, z i)^n = ∑ x : Fin n → ι, Complex.exp (((∑ i, f (x i) : ℝ) : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    convert Finset.prod_univ_sum (κ := fun _ : Fin n => ι)
      (fun _ => Finset.univ) (fun _ i => z i) using 1 <;> simp [Fintype.piFinset_univ, z]
  have H := congrArg Complex.re ((congrArg (fun w : ℂ => w^n) hz).trans hp)
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum,
    Complex.exp_ofReal_mul_I_re] using H

private noncomputable def box (f : ℝ → ℝ) : ℝ :=
  (∫ x in -π..π, f x) / (2*π)

private lemma box_const (r : ℝ) : box (fun _ => r) = r := by
  simp [box, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀, Real.pi_ne_zero]

private lemma box_mean {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    box (fun s => mean (fun i => f i s)) = mean (fun i => box (f i)) := by
  simp only [box, mean, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun i _ => (hf i).intervalIntegrable _ _), ← Finset.sum_div]
  ring

private lemma box_cos (k : ℤ) (w : ℝ) :
    box (fun t => cos (w + t*k)) = if k = 0 then cos w else 0 := by
  split_ifs with hk
  · simp [hk, box_const]
  · have H := intervalIntegral.integral_comp_mul_add (a := -π) (b := π) cos
        (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0) w
    simp only [integral_cos, mul_neg, sin_add, sin_neg, cos_neg, sin_int_mul_pi,
      zero_mul, zero_add] at H
    simp [box, add_comm w, mul_comm _ (k : ℝ), H]

private lemma phi_power (a b c d n : ℕ) (s t : ℝ) :
    phi a b c d s t ^ n = mean (fun x : Fin n → Sample a b c d =>
      cos (s * (∑ i, reTerm a b c d (x i) : ℤ) + t * (∑ i, imTerm a b c d (x i) : ℤ))) := by
  simp only [phi, mean, div_pow, cos_power_sum _ (sin_cancel a b c d s t),
    Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]

private lemma inversion (a b c d n : ℕ) :
    box (fun s => box (fun t => phi a b c d s t ^ n)) = probZero a b c d n := by
  classical
  let R (x : Fin n → Sample a b c d) := ∑ i, reTerm a b c d (x i)
  let J (x : Fin n → Sample a b c d) := ∑ i, imTerm a b c d (x i)
  simp_rw [phi_power]
  change box (fun s => box (fun t => mean (fun x => cos (s*R x+t*J x)))) = _
  have inner (s : ℝ) := box_mean (fun x t => cos (s*R x+t*J x)) (by intro i; fun_prop)
  simp only [inner, box_cos]
  rw [box_mean (fun x s => if J x = 0 then cos (s*R x) else 0)
    (by intro i; split_ifs <;> fun_prop)]
  have he (x) : box (fun s => if J x = 0 then cos (s*R x) else 0) =
      if R x = 0 ∧ J x = 0 then 1 else 0 := by
    by_cases hj : J x = 0 <;> simp only [hj, if_true, if_false, and_true, and_false, box_const]
    simpa using box_cos (R x) 0
  simp only [he, mean, probZero, Finset.sum_boole, R, J]

private lemma scaled_zero (x : ℝ) :
    Tendsto (fun n : ℕ => x / √(n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma scaled_cos (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (cos (x / √(n : ℝ)) - 1)) atTop (𝓝 (-x^2/2)) := by
  have ht := continuous_sinc.continuousAt.tendsto.comp (scaled_zero (x/2))
  rw [sinc_zero] at ht
  have h := (tendsto_const_nhds (x := -x^2/2)).mul (ht.pow 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let y := (x/2) / √(n : ℝ)
  have hy : x / √(n : ℝ) = y + y := by dsimp [y]; ring
  have hsin : sinc y * y = sin y := by
    by_cases hz : y = 0 <;> simp [hz, sinc_of_ne_zero]
  have hs : (n : ℝ) * y^2 = x^2/4 := by
    dsimp [y]
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
    ring
  change -x^2/2 * sinc y ^ 2 = _
  rw [hy, Real.cos_add]
  nlinarith only [Real.sin_sq_add_cos_sq y,
    congrArg (fun z : ℝ => z^2) hsin,
    show (n : ℝ) * (cos y * cos y - sin y * sin y - 1) = -2 * n * sin y^2 by
      linear_combination (n : ℝ) * Real.sin_sq_add_cos_sq y,
    show (n : ℝ) * sin y^2 = sinc y^2 * (x^2/4) by rw [← hs, ← hsin]; ring]

private lemma scaled_phi {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    Tendsto (fun n : ℕ => (mean (fun i => cos (z i / √(n : ℝ))))^n)
      atTop (𝓝 (exp (-(mean (fun i => z i ^ 2))/2))) := by
  have h := (tendsto_finsetSum Finset.univ (fun i _ => scaled_cos (z i))).div_const
    (Fintype.card ι : ℝ)
  have h' : Tendsto (fun n : ℕ => (n : ℝ) * (mean (fun i => cos (z i / √(n : ℝ))) - 1))
      atTop (𝓝 (-(mean (fun i => z i^2))/2)) := by
    convert h using 1
    · ext n
      simp only [mean, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [Fintype.card_ne_zero]
    · simp [mean, ← Finset.sum_div, Finset.sum_neg_distrib]
      ring
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto h'

-- The zero sample controls the lower bound. A unit step controls the upper bound.
private lemma abs_mean_cos {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    {w : ℝ} (hw : |w| ≤ π) (h0 : ∃ i, f i = 0) (h1 : ∃ i, f i = w) :
    |mean (fun i => cos (f i))| ≤ 1 - (1 / ((Fintype.card ι : ℝ) * π^2))*w^2 := by
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have low := Finset.single_le_sum (s := Finset.univ) (f := fun k => 1 + cos (f k))
    (fun k _ => by linarith [neg_one_le_cos (f k)]) (Finset.mem_univ i)
  have high := Finset.single_le_sum (s := Finset.univ) (f := fun k => 1 - cos (f k))
    (fun k _ => sub_nonneg.mpr (cos_le_one _)) (Finset.mem_univ j)
  simp only [hi, cos_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at low
  simp only [hj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at high
  have hpi : 0 < π^2 := by positivity
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw' : w^2 ≤ π^2 := (sq_le_sq.mpr (by simpa [abs_of_pos pi_pos] using hw))
  have cosb := cos_le_one_sub_mul_cos_sq hw
  field_simp [hpi.ne'] at cosb
  apply abs_le.mpr
  constructor <;> unfold mean <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_right low hpi.le,
    mul_le_mul_of_nonneg_right high hpi.le]

private def win (n : ℕ) := Ioc (-π * √(n : ℝ)) (π * √(n : ℝ))

private lemma win_event (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ win n := by
  have H := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pi_pos
  filter_upwards [H.eventually_gt_atTop |x|] with n hn
  exact ⟨by dsimp at hn ⊢; rw [neg_mul]; linarith [neg_abs_le x],
    (le_abs_self x).trans hn.le⟩

private lemma win_abs {n : ℕ} {x : ℝ} (hx : x ∈ win n) :
    |x / √(n : ℝ)| ≤ π := by
  have hn : n ≠ 0 := by rintro rfl; simp [win] at hx
  have hp : 0 < √(n : ℝ) := by positivity
  rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨hx.1.le, hx.2⟩

private lemma cut_integral (n : ℕ) (f : ℝ → ℝ) :
    (∫ x in win n, f (x / √(n : ℝ))) = √(n : ℝ) * (∫ x in -π..π, f x) := by
  by_cases hn : n = 0
  · simp [hn, win]
  have hp : 0 < √(n : ℝ) := by positivity
  rw [win, ← intervalIntegral.integral_of_le (by nlinarith [mul_pos pi_pos hp]),
    intervalIntegral.integral_comp_div f hp.ne', mul_div_cancel_right₀ _ hp.ne',
    mul_div_cancel_right₀ _ hp.ne', smul_eq_mul]

private lemma limit_one (f : ℝ → ℝ) (hf : Continuous f) {u K : ℝ} (hK : 0 < K)
    (hb : ∀ s, |s| ≤ π → |f s| ≤ exp (-K*s^2))
    (hl : ∀ x, Tendsto (fun n : ℕ => f (x / √(n : ℝ)) ^ n) atTop
      (𝓝 (exp (-(u/2)*x^2)))) :
    Tendsto (fun n : ℕ => √(n : ℝ) * box (fun s => f s ^ n)) atTop
      (𝓝 (√(π / (u/2)) / (2*π))) := by
  classical
  let F (n : ℕ) := (win n).indicator (fun x => f (x / √(n : ℝ)) ^ n)
  have D := tendsto_integral_of_dominated_convergence (μ := volume) (F := F)
    (f := fun x => exp (-(u/2)*x^2)) (fun x => exp (-K*x^2))
    (fun n => (((hf.comp (continuous_id.div_const _)).pow n).measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
    (integrable_exp_neg_mul_sq hK) (fun n => ae_of_all _ (fun x => ?_))
    (ae_of_all _ (fun x => (hl x).congr' ?_))
  case refine_1 =>
    by_cases hx : x ∈ win n
    · have hp : 0 < (n : ℝ) := by
        by_contra! h
        have hn : n = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg n))
        simp [hn, win] at hx
      simp only [F, indicator_of_mem hx, Real.norm_eq_abs, abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hb _ (win_abs hx)) n).trans_eq ?_
      rw [← Real.exp_nat_mul, div_pow, Real.sq_sqrt hp.le]
      congr 1
      field_simp
    · simp [F, hx, exp_nonneg]
  case refine_2 =>
    filter_upwards [win_event x] with n hn
    simp [F, hn]
  have I (n : ℕ) : (∫ x, F n x) = √(n : ℝ) * (∫ s in -π..π, f s ^ n) := by
    exact (integral_indicator measurableSet_Ioc).trans (cut_integral n (fun s => f s ^ n))
  simpa only [I, integral_gaussian, box, mul_div_assoc] using D.div_const (2*π)

private lemma limit_two (f : ℝ → ℝ → ℝ) (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    {u v K : ℝ} (hK : 0 < K)
    (hb : ∀ s t, |s| ≤ π → |t| ≤ π → |f s t| ≤ exp (-K*(s^2+t^2)))
    (hl : ∀ x y, Tendsto (fun n : ℕ => f (x / √(n : ℝ)) (y / √(n : ℝ)) ^ n) atTop
      (𝓝 (exp (-(u/2)*x^2) * exp (-(v/2)*y^2)))) :
    Tendsto (fun n : ℕ => (n : ℝ) * box (fun s => box (fun t => f s t ^ n))) atTop
      (𝓝 (√(π / (u/2)) * √(π / (v/2)) / (2*π)^2)) := by
  classical
  let g (n : ℕ) (p : ℝ × ℝ) := f (p.1 / √(n : ℝ)) (p.2 / √(n : ℝ)) ^ n
  let F (n : ℕ) := (win n ×ˢ win n).indicator (g n)
  have hg (n : ℕ) : Continuous (g n) :=
    (hf.comp ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _))).pow n
  have hm (n : ℕ) : MeasurableSet (win n ×ˢ win n) := measurableSet_Ioc.prod measurableSet_Ioc
  have D := tendsto_integral_of_dominated_convergence (μ := volume.prod volume) (F := F)
    (f := fun p => exp (-(u/2)*p.1^2) * exp (-(v/2)*p.2^2))
    (fun p => exp (-K*p.1^2) * exp (-K*p.2^2))
    (fun n => ((hg n).measurable.indicator (hm n)).aestronglyMeasurable)
    ((integrable_exp_neg_mul_sq hK).mul_prod (integrable_exp_neg_mul_sq hK))
    (fun n => ae_of_all _ (fun p => ?_))
    (ae_of_all _ (fun p => (hl p.1 p.2).congr' ?_))
  case refine_1 =>
    by_cases hx : p ∈ win n ×ˢ win n
    · have hn : n ≠ 0 := by rintro rfl; simpa [win] using hx.1
      have hp : 0 < (n : ℝ) := by positivity
      simp only [F, g, indicator_of_mem hx, Real.norm_eq_abs, abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hb _ _ (win_abs hx.1) (win_abs hx.2)) n).trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, div_pow, div_pow, Real.sq_sqrt hp.le]
      congr 1
      field_simp
      ring
    · simp [F, hx, mul_nonneg (exp_nonneg _) (exp_nonneg _)]
  case refine_2 =>
    filter_upwards [win_event p.1, win_event p.2] with n h1 h2
    simp [F, g, show p ∈ win n ×ˢ win n from ⟨h1,h2⟩]
  have I (n : ℕ) : (∫ p, F n p ∂volume.prod volume) =
      (n : ℝ) * (∫ s in -π..π, ∫ t in -π..π, f s t ^ n) := by
    rw [show F n = _ from rfl, integral_indicator (hm n), setIntegral_prod (g n)]
    · change (∫ s in win n, ∫ t in win n, f (s / √(n : ℝ)) (t / √(n : ℝ)) ^ n) = _
      have inner (s : ℝ) := cut_integral n (fun t => f (s / √(n : ℝ)) t ^ n)
      simp only [inner, integral_const_mul]
      rw [cut_integral n (fun s => ∫ t in -π..π, f s t ^ n), ← mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
    · apply ((hg n).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  simp only [I, integral_prod_mul (fun x : ℝ => exp (-(u/2)*x^2)) (fun y : ℝ => exp (-(v/2)*y^2)), integral_gaussian] at D
  convert D.div_const ((2*π)^2) using 1
  ext n
  simp only [box, intervalIntegral.integral_div]
  ring

private def mid (m : ℕ) : Fin (2*m+1) := ⟨m, by omega⟩
private def up (m : ℕ) (h : 0 < m) : Fin (2*m+1) := ⟨m+1, by omega⟩
private def down (m : ℕ) (h : 0 < m) : Fin (2*m+1) := ⟨m-1, by omega⟩

private lemma mid_val (m : ℕ) : centered m (mid m) = 0 := by simp [centered, mid]
private lemma up_val (m : ℕ) (h : 0 < m) : centered m (up m h) = 1 := by simp [centered, up]
private lemma down_val (m : ℕ) (h : 0 < m) : centered m (down m h) = -1 := by
  simp [centered, down, Nat.cast_sub (show 1 ≤ m from h)]
private lemma centered_zero (i : Fin (2*0+1)) : centered 0 i = 0 := by
  unfold centered
  have := i.isLt
  omega

private lemma pos_axes {a b c d : ℕ} (h : 0 < variance a * variance c + variance b * variance d) :
    (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < d) := by
  by_contra! h'
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
    simp_all [variance]

private lemma nonneg_var (m : ℕ) : 0 ≤ variance m := by unfold variance; positivity

private lemma zero_axes {a b c d : ℕ} (h : variance a * variance c + variance b * variance d = 0) :
    (a = 0 ∨ c = 0) ∧ (b = 0 ∨ d = 0) := by
  have H (i j : ℕ) (hij : variance i * variance j = 0) : i = 0 ∨ j = 0 := by
    by_contra! H
    have hi : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H.1
    have hj : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero H.2
    have : 0 < variance i * variance j := by unfold variance; positivity
    linarith
  have h1 := mul_nonneg (nonneg_var a) (nonneg_var c)
  have h2 := mul_nonneg (nonneg_var b) (nonneg_var d)
  exact ⟨H a c (by linarith), H b d (by linarith)⟩

private lemma unit_re {a b c d : ℕ} (hu : 0 < variance a * variance c + variance b * variance d) :
    ∃ x, reTerm a b c d x = 1 ∧ imTerm a b c d x = 0 := by
  rcases pos_axes hu with ⟨ha,hc⟩ | ⟨hb,hd⟩
  · exact ⟨(up a ha, mid b, up c hc, mid d), by simp [reTerm, imTerm, mid_val, up_val]⟩
  · exact ⟨(mid a, up b hb, mid c, up d hd), by simp [reTerm, imTerm, mid_val, up_val]⟩

private lemma unit_im {a b c d : ℕ} (hv : 0 < variance a * variance d + variance b * variance c) :
    ∃ x, reTerm a b c d x = 0 ∧ imTerm a b c d x = 1 := by
  rcases pos_axes hv with ⟨ha,hd⟩ | ⟨hb,hc⟩
  · exact ⟨(up a ha, mid b, mid c, up d hd), by simp [reTerm, imTerm, mid_val, up_val]⟩
  · exact ⟨(mid a, down b hb, up c hc, mid d), by simp [reTerm, imTerm, mid_val, up_val, down_val]⟩

private lemma im_zero {a b c d : ℕ} (hv : variance a * variance d + variance b * variance c = 0)
    (x : Sample a b c d) : imTerm a b c d x = 0 := by
  obtain ⟨h1,h2⟩ := zero_axes hv
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [imTerm, centered_zero]

private lemma zero_prob (a b n : ℕ) : probZero a b 0 0 n = 1 := by
  classical
  simp [probZero, reTerm, imTerm, centered_zero]
  rintro (h | h) <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

private lemma gauss_one {u : ℝ} (hu : 0 < u) :
    √(π / (u/2)) / (2*π) = 1 / √(2*π*u) := by
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← Real.sqrt_mul (by positivity), one_mul]
  have h : π / (u/2) * (2*π*u) = (2*π)^2 := by field_simp
  rw [h, Real.sqrt_sq (by positivity)]

private lemma gauss_two {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    √(π / (u/2)) * √(π / (v/2)) / (2*π)^2 = 1 / (2*π*√(u*v)) := by
  rw [sq, ← div_mul_div_comm, gauss_one hu, gauss_one hv, div_mul_div_comm,
    one_mul, ← Real.sqrt_mul (by positivity)]
  have h : (2*π*u)*(2*π*v) = (2*π)^2*(u*v) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_261584.main := by
  intro a b c d hc hd u v
  let f := phi a b c d
  let K := 1 / ((Fintype.card (Sample a b c d) : ℝ) * π^2)
  have hK : 0 < K := by dsimp [K]; positivity
  have cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    dsimp [f, phi, mean]
    fun_prop
  have pt (x y : ℝ) : Tendsto (fun n : ℕ => f (x / √(n : ℝ)) (y / √(n : ℝ)) ^ n)
      atTop (𝓝 (exp (-(u*x^2+v*y^2)/2))) := by
    simpa only [f, phi, add_div, div_mul_eq_mul_div, moment, u, v] using
      scaled_phi (fun i => x * (reTerm a b c d i : ℝ) + y * (imTerm a b c d i : ℝ))
  have axis (s t w : ℝ) (hw : |w| ≤ π)
      (hwit : ∃ i, s * (reTerm a b c d i : ℝ) + t * (imTerm a b c d i : ℝ) = w) :
      |f s t| ≤ 1-K*w^2 := by
    apply abs_mean_cos _ hw _ hwit
    exact ⟨(mid a, mid b, mid c, mid d), by simp [reTerm, imTerm, mid_val]⟩
  have bx (hu : 0 < u) (s t : ℝ) (hs : |s| ≤ π) : |f s t| ≤ 1-K*s^2 := by
    obtain ⟨i,hi,hj⟩ := unit_re hu
    exact axis s t s hs ⟨i, by simp [hi,hj]⟩
  have inv (n) := inversion a b c d n
  have zeros (hu : u = 0) : c = 0 ∧ d = 0 := by
    obtain ⟨h1,h2⟩ := zero_axes hu
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hv
    have bd (s t : ℝ) (hs : |s| ≤ π) (ht : |t| ≤ π) :
        |f s t| ≤ exp (-(K/2)*(s^2+t^2)) := by
      obtain ⟨i,hi,hj⟩ := unit_im hv
      have hy := axis s t t ht ⟨i, by simp [hi,hj]⟩
      linarith [bx hu s t hs, Real.add_one_le_exp (-(K/2)*(s^2+t^2))]
    have H := limit_two f cont (u := u) (v := v) (K := K/2) (by positivity) bd
      (fun x y => by rw [← Real.exp_add]; convert pt x y using 3; ring)
    simpa only [f, inv, gauss_two hu hv] using H
  · intro hu hv
    have noY (s t : ℝ) : f s t = f s 0 := by simp [f, phi, im_zero hv]
    have I (n) : box (fun s => f s 0 ^ n) = probZero a b c d n := by
      rw [← inv]
      change _ = box (fun s => box (fun t => f s t ^ n))
      simp only [noY, box_const]
    have hc₀ : Continuous (fun s : ℝ => f s 0) := by
      dsimp [f, phi, mean]
      fun_prop
    have H := limit_one (fun s => f s 0) hc₀
      (u := u) hK (fun s hs => by linarith [bx hu s 0 hs, Real.add_one_le_exp (-K*s^2)])
      (fun x => by simpa [show ∀ z : ℝ, -(u*z^2)/2 = -(u/2)*z^2 by intro z; ring] using pt x 0)
    simpa only [I, gauss_one hu] using H
  · intro hu hv
    obtain ⟨h1,h2⟩ := zeros hu
    simp [v, h1, h2, variance] at hv
  · intro hu _ n
    obtain ⟨h1,h2⟩ := zeros hu
    simpa only [h1,h2] using zero_prob a b n
