import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1
import Mathlib

/-!
# Bessel certificate for Davies's unit-distance coloring bound

This proves the analytic certificate used in Section 8 (Lemma 8.2 and the proof of Theorem 1.4) of J. Davies,
arXiv:2610.12301. The normalized spherical integral is identified with its
Bessel series, its simple zeros control the sign of the finite product, and
Wronskian comparison and a Picone identity establish the limiting zero density.
For the uniform amplitude estimate we prove the integer-order Fourier formula
and Neumann's square product formula by absolutely convergent series,
Chu–Vandermonde convolution, and cosine moments.
-/
-- Credit: @masmt555


namespace DaviesBesselCertificate

open MeasureTheory Set Filter Finset
namespace DaviesSpherical

/- Poisson's integral for the normalized Bessel series and positivity for sufficiently
large order at any fixed real argument. Both conclusions use the even moments
of the same weight. -/
set_option maxHeartbeats 1500000 in
theorem spherical_integral_data :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ a x : ℝ, 0 ≤ a →
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1) := by


  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have moment_closed (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      ((4:ℝ)^n * n.factorial * (ascPochhammer ℝ n).eval (a+3/2)) * moment a n =
        ((2*n).factorial:ℝ) * moment a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hidx : 2*(n+1) = (2*n+1)+1 := by omega
      rw [pow_succ,Nat.factorial_succ,ascPochhammer_succ_eval,hidx,Nat.factorial_succ (2*n+1),
        Nat.factorial_succ (2*n)]
      push_cast
      calc
        _ = (2*(n:ℝ)+2)*(4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*
          ((2*n+2*a+3)*moment a (n+1)) := by ring
        _ = (2*(n:ℝ)+2)*(2*n+1)*((4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*moment a n) := by
          rw [moment_recurrence a ha]; ring
        _ = _ := by rw [ih]; ring

  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring

  have normalized_cosine (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) =
        ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2)) := by
    have hu := (cosine_moments a x ha).div_const (moment a 0)
    have hmass := (mass_positive a ha).ne'
    have denom : (∫ u in (-1:ℝ)..1, (1-u^2)^a) = moment a 0 := by simp [moment]
    rw [denom, ← hu.tsum_eq]
    apply tsum_congr
    intro n
    have hp := (ascPochhammer_pos n (a+3/2) (by linarith : 0 < a+3/2)).ne'
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have h2f : ((2*n).factorial:ℝ) ≠ 0 := by positivity
    have hc := moment_closed a ha n
    let p := (ascPochhammer ℝ n).eval (a+3/2)
    change 4^n * (n.factorial:ℝ) * p * moment a n = _ at hc
    change p ≠ 0 at hp
    have hpower : (-(x^2)/4)^n = ((-1:ℝ)^n*x^(2*n))/4^n := by
      rw [div_pow,show -(x^2) = (-1:ℝ)*x^2 by ring,mul_pow,pow_mul]
    rw [hpower]
    change ((-1:ℝ)^n*x^(2*n)/(2*n).factorial*moment a n)/moment a 0 =
      ((-1:ℝ)^n*x^(2*n)/4^n)/((n.factorial:ℝ)*p)
    generalize ((-1:ℝ)^n*x^(2*n)) = y
    field_simp [hmass,hp,hf,h2f]
    linear_combination y * hc




  have integral_positive_at_large_order (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*(2*a+3)) :
      0 < ∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have r := moment_recurrence a ha 0
    norm_num at r
    have hmass := mass_positive a ha
    have hM1 : 0 < moment a 1 := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    have hi : 0 < moment a 0 - x^2/2*moment a 1 := by nlinarith [mul_pos (sub_pos.mpr hx) hM1]
    apply hi.trans_le
    change (∫ u in (-1:ℝ)..1, u^(2*0)*w u) -
        x^2/2*(∫ u in (-1:ℝ)..1, u^(2*1)*w u) ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by change Continuous (fun u => Real.cos (x*u)*w u); fun_prop) _ _)
      intro u hu
      have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
      have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
      have bound := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) hw
      change _ ≤ Real.cos (x*u)*w u
      nlinarith only [bound]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have spherical_cone_start (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*a+3) :
      let F := (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)
      1/2 < F ∧ F ≤ 1 := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have cc : Continuous (fun u : ℝ => Real.cos (x*u)*w u) := by fun_prop
    have Wpos (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    let m := ∫ u in (-1:ℝ)..1,w u
    have hmass : 0 < m := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    let m2 := ∫ u in (-1:ℝ)..1,u^2*w u
    have hm : (2*a+3)*m2 = m := by
      simpa only [moment,w,Nat.cast_zero,zero_add,mul_zero,pow_zero,one_mul,Nat.reduceAdd,
        Nat.mul_one] using moment_recurrence a ha 0
    have h2pos : 0 < m2 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    change 1/2 < (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ∧ _ ≤ 1
    constructor
    · apply (lt_div_iff₀ hmass).mpr
      calc
        (1/2:ℝ)*m < m - x^2/2*m2 := by nlinarith [mul_pos (sub_pos.mpr hx) h2pos]
        _ ≤ _ := by
          dsimp only [m,m2]
          rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
          · apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (cc.intervalIntegrable _ _)
            intro u hu
            nlinarith only [mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) (Wpos u hu)]
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · change (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ≤ 1
      apply (div_le_one hmass).mpr
      apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (Wpos u hu) (Real.cos_le_one _)
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have eq (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x := by
    simpa only [B,show a+1/2+1=a+3/2 by ring] using normalized_cosine a x ha
  refine ⟨eq,?_,?_⟩
  rotate_left
  · intro a x ha hx
    change 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1
    rw [← eq a x ha]
    exact spherical_cone_start a x ha hx
  intro a x ha hx
  change 0 < B (a+1/2) x
  rw [← eq a x ha]
  apply div_pos (integral_positive_at_large_order a x ha hx)
  simpa only [moment,mul_zero,pow_zero,one_mul] using mass_positive a ha

end DaviesSpherical

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace DaviesSpherical

/- The derivative and contiguous identities below reuse the proof of the
trureturing contributors, D5/S3/Analytic/BesselRedheffer/Series.lean and the
Pochhammer shift of KummerRatio/Series.lean, commit
2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Their Apache License, Version 2.0, is available at
https://www.apache.org/licenses/LICENSE-2.0 .
The merged project proof proofs/arxiv-2410.17681.lean includes this material.
Here the auxiliary definitions and facts are local to a single auxiliary theorem. -/
set_option maxHeartbeats 2800000 in
theorem normalized_series_calculus :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ ν, B ν 0 = 1) ∧
    (∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x) ∧
    (∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x) := by
  let nbessel := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have pochhammer_shift (c : ℝ) (n : ℕ) :
      c * (ascPochhammer ℝ n).eval (c + 1) =
        (c + n) * (ascPochhammer ℝ n).eval c := by
    calc
      _ = (ascPochhammer ℝ (n + 1)).eval c := by
        simp [ascPochhammer_succ_left, Polynomial.eval_comp]
      _ = _ := by rw [ascPochhammer_succ_eval]; ring
  let coeff (b : ℝ) (n : ℕ) : ℝ :=
    1 / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval b)

  have coeff_zero_m4 (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

  have coeff_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = (1 / (b + n) / (n + 1)) * coeff b n := by
    have hp := (ascPochhammer_pos n b hb).ne'
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

  have summable_norm_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
      Summable (fun n => ‖coeff b n * t ^ n‖) := by
    have hi : Tendsto (fun n : ℕ => 1 / (b + (n : ℝ))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
    have hq : Tendsto (fun n : ℕ => (1 / (b + n) / (n + 1)) * t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, zero_mul] using
        (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const t
    apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    have hqn : Tendsto (fun n : ℕ => ‖(1 / (b + n) / (n + 1)) * t‖) atTop (𝓝 0) := by
      simpa using hq.norm
    filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    simp only [norm_norm]
    rw [coeff_succ hb, pow_succ]
    have he : ((1 / (b + (n : ℝ)) / (n + 1)) * coeff b n) * (t ^ n * t) =
        ((1 / (b + n) / (n + 1)) * t) * (coeff b n * t ^ n) := by ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

  have nbessel_zero (ν : ℝ) : nbessel ν 0 = 1 := by
    dsimp only [nbessel]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]

  let entire (b t : ℝ) : ℝ := ∑' n : ℕ, coeff b n * t ^ n

  have coeff_deriv_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      ((n : ℝ) + 1) * coeff b (n + 1) = 1 / b * coeff (b + 1) n := by
    have hp := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hb0 := hb.ne'
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

  have entire_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = 1 + ∑' n : ℕ, coeff b (n + 1) * t ^ (n + 1) := by
    simpa [entire, coeff_zero_m4] using (summable_norm_series hb t).of_norm.tsum_eq_zero_add

  have hasDerivAt_entire {b : ℝ} (hb : 0 < b) (t : ℝ) :
      HasDerivAt (entire b) (1 / b * entire (b + 1) t) t := by
    let R : ℝ := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let g : ℕ → ℝ → ℝ := fun n y => coeff b (n + 1) * y ^ (n + 1)
    let g' : ℕ → ℝ → ℝ := fun n y => 1 / b * coeff (b + 1) n * y ^ n
    let u : ℕ → ℝ := fun n => ‖1 / b‖ * ‖coeff (b + 1) n * R ^ n‖
    have hu : Summable u := (summable_norm_series (by linarith : 0 < b + 1) R).mul_left _
    have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
      intro n y hy
      have ht : HasDerivAt (fun z : ℝ => coeff b (n + 1) * z ^ (n + 1))
          (coeff b (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
        simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
          ((hasDerivAt_id y).pow (n + 1)).const_mul (coeff b (n + 1))
      convert ht using 1
      dsimp [g']
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, mul_comm (coeff b (n + 1)), coeff_deriv_m4 hb]
    have hbnd : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      dsimp [g', u]
      simp only [abs_mul, abs_pow, abs_of_pos hR]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) hyR n
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
    have ht : t ∈ Set.Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [le_abs_self t, neg_abs_le t]
    have hg0 : Summable (fun n => g n 0) := by simp [g]
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      hd hbnd h0 hg0 ht
    have he : (fun y => 1 + ∑' n, g n y) = entire b := by
      ext y
      exact (entire_tail hb y).symm
    have h := hd.const_add 1
    rw [he] at h
    convert h using 1 <;> (try rfl)
    dsimp [g', entire]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]

  have nbessel_eq_entire (ν x : ℝ) :
      nbessel ν x = entire (ν + 1) (-(x ^ 2) / 4) := by
    apply tsum_congr
    intro n
    simp only [coeff, div_eq_mul_inv, mul_comm, one_mul]

  have hasDerivAt_nbessel {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      HasDerivAt (nbessel ν) (-x / (2 * (ν + 1)) * nbessel (ν + 1) x) x := by
    have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1 <;> first | rfl | (simp; ring)
    have hh := (hasDerivAt_entire (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)).comp x hg
    simp only [Function.comp_def] at hh
    simp_rw [← nbessel_eq_entire] at hh
    convert hh using 1 <;> (try rfl)
    rw [nbessel_eq_entire (ν + 1)]
    have hν0 : ν + 1 ≠ 0 := by linarith
    field_simp

  have coeff_lower_shift_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = coeff (b + 1) (n + 1) +
        1 / (b * (b + 1)) * coeff (b + 2) n := by
    have hb0 := hb.ne'
    have hb1 : b + 1 ≠ 0 := by positivity
    have hp := (ascPochhammer_pos n b hb).ne'
    have hp1 := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hp2 := (ascPochhammer_pos n (b + 2) (by linarith)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hbn1 : b + 1 + (n : ℝ) ≠ 0 := by positivity
    have hrel := pochhammer_shift (b + 1) n
    have hrepl : (ascPochhammer ℝ n).eval (b + 2) =
        ((b + 1 + n) * (ascPochhammer ℝ n).eval (b + 1)) / (b + 1) := by
      apply (eq_div_iff hb1).mpr
      simpa only [show b + 1 + 1 = b + 2 by ring, mul_comm] using hrel
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show b + 1 + 1 = b + 2 by ring, hrepl]
    field_simp
    ring

  have entire_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = entire (b + 1) t + t / (b * (b + 1)) * entire (b + 2) t := by
    rw [entire_tail hb, entire_tail (by linarith : 0 < b + 1)]
    have he : (fun n : ℕ => coeff b (n + 1) * t ^ (n + 1)) =
        (fun n => coeff (b + 1) (n + 1) * t ^ (n + 1) +
          t / (b * (b + 1)) * (coeff (b + 2) n * t ^ n)) := by
      ext n
      rw [coeff_lower_shift_m4 hb, pow_succ]
      ring
    have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_series (by linarith : 0 < b + 1) t).of_norm
    have hs2 := (summable_norm_series (by linarith : 0 < b + 2) t).of_norm.mul_left
      (t / (b * (b + 1)))
    rw [he, hs1.tsum_add hs2, tsum_mul_left]
    dsimp only [entire]
    ring

  have nbessel_contiguous {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      nbessel ν x = nbessel (ν + 1) x -
        x ^ 2 / (4 * (ν + 1) * (ν + 2)) * nbessel (ν + 2) x := by
    simp_rw [nbessel_eq_entire]
    have he := entire_contiguous (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at he
    convert he using 1
    field_simp
    ring

  exact ⟨nbessel_zero, fun _ h => hasDerivAt_nbessel h, fun _ h => nbessel_contiguous h⟩

end DaviesSpherical

namespace DaviesSpherical

/-- A multiple positive zero would propagate to all larger integer translates of the
order. Positivity at fixed argument for large order precludes that possibility. -/
theorem zeros_simple_of_order_shift (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hpos : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hx : 0 < x) (hroot : B ν x = 0) :
    ∃ v ≠ 0, HasDerivAt (B ν) v x := by
  refine ⟨_,?_,hd ν (by linarith) x⟩
  intro hz
  have h1 : B (ν+1) x = 0 := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (neg_ne_zero.mpr hx.ne') (by nlinarith))
  have vanishes (n : ℕ) : B (ν+n) x = 0 ∧ B (ν+n+1) x = 0 := by
    induction n with
    | zero => simpa using And.intro hroot h1
    | succ n ih =>
      have h := hr (ν+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) x
      rw [ih.1,ih.2,zero_sub,zero_eq_neg] at h
      have hn : 0 < ν+(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h2 := (mul_eq_zero.mp h).resolve_left
        (div_ne_zero (pow_ne_zero 2 hx.ne') (by positivity))
      push_cast
      constructor
      · simpa only [add_assoc] using ih.2
      · convert h2 using 2
        ring
  obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
  have hp := hpos (ν+n-1/2) x (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [sub_add_cancel] at hp
  exact hp.ne' (vanishes n).1

end DaviesSpherical

namespace DaviesSpherical

/-- A backwards recurrence for the normalized Bessel series rules out positive
zeros up to the order. The large-order starting estimates come from its integral. -/
theorem positive_before_order (B : ℝ → ℝ → ℝ)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hstart : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hbound : x^2 ≤ (ν+1)*(ν+2)) :
    0 < B ν x := by
  let good (n : ℕ) := 0 < B (ν+n) x ∧ B (ν+n+1) x ≤ 2*B (ν+n) x
  have down (n : ℕ) (hg : good (n+1)) : good n := by
    let t := ν+n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ht : 0 < t := by dsimp [t]; linarith
    have hfactor : (ν+1)*(ν+2) ≤ (t+1)*(t+2) :=
      mul_le_mul (by dsimp [t]; linarith) (by dsimp [t]; linarith)
        (by linarith) (by linarith)
    have hq : 0 ≤ x^2/(4*(t+1)*(t+2)) := by positivity
    have hq' : x^2/(4*(t+1)*(t+2)) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbound.trans hfactor,show 1/4*(4*(t+1)*(t+2))=(t+1)*(t+2) by ring]
    have hg' : 0 < B (t+1) x ∧ B (t+2) x ≤ 2*B (t+1) x := by
      dsimp [good] at hg
      have eq1 : ν+((n+1:ℕ):ℝ) = t+1 := by dsimp [t]; push_cast; ring
      rw [eq1,show t+1+1=t+2 by ring] at hg
      exact hg
    have lo := mul_le_mul_of_nonneg_left hg'.2 hq
    have hi := mul_le_mul_of_nonneg_right hq' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg'.1.le)
    change 0 < B t x ∧ B (t+1) x ≤ 2*B t x
    rw [hr t (by linarith) x]
    constructor <;> linarith only [hg'.1,lo,hi]
  obtain ⟨N,hN⟩ := exists_nat_gt (x^2)
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have h0 := hstart (ν+N-1/2) x (by linarith) (by linarith)
  have h1 := hstart (ν+N+1-1/2) x (by linarith) (by linarith)
  rw [sub_add_cancel] at h0 h1
  have hgN : good N := ⟨by linarith [h0.1],by linarith [h0.1,h1.2]⟩
  have propagate (k : ℕ) : good k → good 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down k h)
  simpa only [Nat.cast_zero,add_zero] using (propagate N hgN).1

end DaviesSpherical

open Set Filter Finset
open scoped Topology
namespace DaviesSpherical

theorem enumerate_roots {f : ℝ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hc : Continuous f) (hpos : ∀ x ∈ Icc 0 ν, 0 < f x)
    (hsimple : ∀ x ∈ Ioc ν (2*ν), f x = 0 → ∃ v ≠ 0, HasDerivAt f v x) :
    ∃ (n : ℕ) (j : Fin n → ℝ), Function.Injective j ∧
      (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), f x = 0 ↔ ∃ i, j i = x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ f x = 0}, g z := by
  classical
  let Z := {x : ℝ | x ∈ Ioc ν (2*ν) ∧ f x = 0}
  have eq : Z = Icc 0 (2*ν) ∩ f ⁻¹' {0} := by
    ext x
    change (_ ∧ f x = 0) ↔ _ ∧ f x = 0
    constructor
    · rintro ⟨⟨hx,hu⟩,hz⟩
      exact ⟨⟨hν.trans hx.le,hu⟩,hz⟩
    · rintro ⟨⟨hx,hu⟩,hz⟩
      refine ⟨⟨?_,hu⟩,hz⟩
      by_contra! h
      exact (hpos x ⟨hx,h⟩).ne' hz
  have compact : IsCompact Z := eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have discrete : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    obtain ⟨v,hv,hd⟩ := hsimple x hx.1 hx.2
    rw [← disjoint_iff]
    apply Filter.disjoint_principal_right.mpr
    filter_upwards [hd.eventually_ne (c:=0) hv] with y hy
    exact fun hh => hy hh.2
  let _ : Fintype Z := (compact.finite discrete).fintype
  let e := (Fintype.equivFin Z).symm
  let j (i : Fin (Fintype.card Z)) : ℝ := (e i).val
  refine ⟨_,j,Subtype.val_injective.comp e.injective,fun i => (e i).property.1,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      have hZ : x ∈ Z := eq ▸ ⟨hx,h⟩
      exact ⟨e.symm ⟨x,hZ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hZ⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property.2
  · intro g
    change (∑ i, (fun z : Z => g z) (e i)) = ∑ᶠ z : Z, g z
    rw [finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun z : Z => g z)
end DaviesSpherical

open Set Filter Finset
namespace DaviesSpherical

/-- Removing simple roots on a real interval leaves a function of constant sign. -/
theorem sign_after_roots (U : ℝ) (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 U)) (h0 : 0 < f 0)
    (hS : ∀ r ∈ S, r ∈ Ioc 0 U)
    (hZ : ∀ x ∈ Icc 0 U, f x = 0 ↔ x ∈ S)
    (hsimple : ∀ r ∈ S, ∃ c ≠ 0, HasDerivAt f c r) :
    ∀ x ∈ Icc 0 U, 0 ≤ (∏ r ∈ S, (r-x)) * f x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro x hx
    suffices hh : 0 ≤ f x by simpa using hh
    by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1
      (hf.mono (Icc_subset_Icc_right hx.2)) (show 0 ∈ Icc (f x) (f 0) from ⟨hn.le,h0.le⟩)
    exact Finset.notMem_empty y ((hZ y ⟨hy.1,hy.2.trans hx.2⟩).mp he)
  | @insert r S hr ih =>
    have hrI := hS r (mem_insert_self _ _)
    have hrzero := (hZ r ⟨hrI.1.le,hrI.2⟩).mpr (mem_insert_self _ _)
    obtain ⟨cr,hcr,hdr⟩ := hsimple r (mem_insert_self _ _)
    let g (x : ℝ) : ℝ := -(dslope f r x)
    have decomp (x : ℝ) : f x = (r-x)*g x := by
      have e := sub_smul_dslope f r x
      simp only [smul_eq_mul,hrzero,sub_zero] at e
      dsimp only [g]
      linarith only [e,show (r-x) * -(dslope f r x) = (x-r)*dslope f r x by ring]
    have hg0 : 0 < g 0 := by
      rw [decomp 0,sub_zero] at h0
      exact pos_of_mul_pos_right h0 hrI.1.le
    have hgc : ContinuousOn g (Icc 0 U) := by
      intro y hy
      apply ContinuousWithinAt.neg
      by_cases h : y = r
      · subst y
        exact (continuousAt_dslope_same.mpr hdr.differentiableAt).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne h).mpr (hf y hy)
    have hgz (y : ℝ) (hy : y ∈ Icc 0 U) : g y = 0 ↔ y ∈ S := by
      by_cases h : y = r
      · subst y
        simp only [g,dslope_same,hdr.deriv,neg_eq_zero,hcr,hr]
      · have hfy : f y = 0 ↔ y ∈ S := by simpa [h] using hZ y hy
        rw [decomp y,mul_eq_zero] at hfy
        simpa [sub_ne_zero.mpr (Ne.symm h)] using hfy
    have hgder (y : ℝ) (hy : y ∈ S) : ∃ c ≠ 0, HasDerivAt g c y := by
      have hyne : y ≠ r := by rintro rfl; exact hr hy
      have hyI := hS y (mem_insert_of_mem hy)
      have gy := (hgz y ⟨hyI.1.le,hyI.2⟩).mpr hy
      obtain ⟨c,hc,dy⟩ := hsimple y (mem_insert_of_mem hy)
      have dg : DifferentiableAt ℝ g y :=
        ((differentiableAt_dslope_of_ne hyne).mpr dy.differentiableAt).neg
      refine ⟨_,?_,dg.hasDerivAt⟩
      intro h
      have eq := ((hasDerivAt_const y r).sub (hasDerivAt_id y)).mul dg.hasDerivAt
      have df := eq.congr_of_eventuallyEq (Eventually.of_forall decomp)
      exact hc (by simpa [gy,h] using dy.unique df)
    have inner := ih g hgc hg0 (fun y hy => hS y (mem_insert_of_mem hy)) hgz hgder
    intro x hx
    rw [prod_insert hr,decomp x]
    have hh := mul_nonneg (sq_nonneg (r-x)) (inner x hx)
    nlinarith only [hh]

end DaviesSpherical


open Set Filter Finset
open scoped Topology

/-- Uniform amplitude estimate for the normalized Bessel power series at the
orders d/2-1. In terms of the ordinary Bessel function this is |Jν(x)| ≤ 1. -/
def H1 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → ∀ x : ℝ, 0 < x →
    let ν := (d:ℝ)/2-1
    |B ν x| ≤ Real.Gamma (ν+1)*(2/x)^ν

/-- Large-order counting of the distinct positive zeros up to twice the order.
The limiting measure is the scaled zero distribution in Davies's argument. -/
def H2 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x = 0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ t in (1/4:ℝ)..1, f t*(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))


theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  classical
  intro amp count
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨d₁,hamp⟩ := amp
  obtain ⟨hB,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨hzero,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  have enumer (d : ℕ) : ∃ (l : ℕ) (j : Fin l → ℝ), 5 ≤ d →
      let ν := (d:ℝ)/2-1
      Function.Injective j ∧ (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), B ν x = 0 ↔ ∃ i, j i=x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x=0}, g z := by
    by_cases hd : 5 ≤ d
    · let ν : ℝ := (d:ℝ)/2-1
      have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd
      have hv : 1/2 ≤ ν := by dsimp [ν]; linarith
      have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
        (fun x => (hder ν (by linarith) x).continuousAt)
      have positive (x : ℝ) (hx : x ∈ Icc 0 ν) : 0 < B ν x := by
        apply DaviesSpherical.positive_before_order B hrec hstart ν x hv
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
      have simple (x : ℝ) (hx : x ∈ Ioc ν (2*ν)) (hz : B ν x=0) :
          ∃ v ≠ 0, HasDerivAt (B ν) v x :=
        DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x hv (by linarith [hx.1]) hz
      obtain ⟨l,j,h⟩ := DaviesSpherical.enumerate_roots (by linarith : 0 ≤ ν) hc positive simple
      exact ⟨l,j,fun _ => h⟩
    · exact ⟨0,Fin.elim0,fun h => (hd h).elim⟩
  choose L j hj using enumer
  refine ⟨max 5 d₁,L,j,?_,?_⟩
  swap
  · intro f hf
    apply (count f hf).congr'
    filter_upwards [eventually_ge_atTop 5] with d hd
    let ν : ℝ := (d:ℝ)/2-1
    exact congrArg (fun y : ℝ => ν⁻¹*y)
      (((hj d hd).2.2.2 (fun x : ℝ => f (ν^2/x^2))).symm)
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hd1 : d₁ ≤ d := by omega
  let ν : ℝ := (d:ℝ)/2-1
  let a : ℝ := ((d:ℝ)-3)/2
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1/2 ≤ ν := by dsimp [ν]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have horder : a+1/2 = ν := by dsimp [a,ν]; ring
  have hrepr (x : ℝ) :
      (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^a) = B ν x := by
    rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
    simpa only [horder] using hB a x ha
  obtain ⟨hinj,hrange,hroots,_⟩ := hj d hd5
  change (∀ i, ν < j d i ∧ j d i ≤ 2*ν) ∧ _ ∧ _
  refine ⟨hrange,?_,?_⟩
  · intro x hx
    change 0 ≤ (∏ i : Fin (L d), (1-x^2/(j d i)^2)) *
      ((∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a))
    rw [hrepr]
    let S := Finset.univ.image (j d)
    have hmem (r : ℝ) : r ∈ S ↔ ∃ i, j d i = r := by simp [S]
    have hSI (r : ℝ) (hr : r ∈ S) : r ∈ Ioc 0 (2*ν) := by
      obtain ⟨i,rfl⟩ := (hmem r).mp hr
      exact ⟨lt_trans (by linarith : 0 < ν) (hrange i).1,(hrange i).2⟩
    have hz (r : ℝ) (hr : r ∈ Icc 0 (2*ν)) : B ν r = 0 ↔ r ∈ S :=
      (hroots r hr).trans (hmem r).symm
    have hsimp (r : ℝ) (hr : r ∈ S) : ∃ c ≠ 0, HasDerivAt (B ν) c r := by
      have hy := hSI r hr
      exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν r hν hy.1
        ((hz r ⟨hy.1.le,hy.2⟩).mpr hr)
    have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
      (fun r => (hder ν (by linarith) r).continuousAt)
    have hinit : 0 < B ν 0 := by rw [show B ν 0 = 1 from hzero ν]; norm_num
    have nonneg := DaviesSpherical.sign_after_roots (2*ν) S (B ν) hc.continuousOn hinit hSI hz hsimp x hx
    dsimp only [S] at nonneg
    rw [Finset.prod_image hinj.injOn] at nonneg
    have fact (i : Fin (L d)) : 1-x^2/(j d i)^2=(j d i-x)*((j d i+x)/(j d i)^2) := by
      have hp : 0 < j d i := lt_trans (by linarith : 0 < ν) (hrange i).1
      field_simp
      ring
    have hp : 0 ≤ ∏ i : Fin (L d), (j d i+x)/(j d i)^2 := by
      apply Finset.prod_nonneg
      intro i _
      exact div_nonneg (add_nonneg (le_trans (by linarith : 0 ≤ ν) (hrange i).1.le) hx.1) (sq_nonneg _)
    simp_rw [fact]
    rw [Finset.prod_mul_distrib]
    linarith only [mul_nonneg nonneg hp,show (∏ i : Fin (L d), (j d i-x))*(∏ i : Fin (L d), (j d i+x)/(j d i)^2)*B ν x =
      ((∏ i : Fin (L d), (j d i-x))*B ν x)*(∏ i : Fin (L d), (j d i+x)/(j d i)^2) by ring]
  · intro x hx
    change |(∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a)| ≤ _
    rw [hrepr]
    exact hamp d hd1 x hx


open Set Finset
namespace DaviesSturm

/-- Packing points separated by one mesh width bounds their count. -/
theorem mesh_upper (S : Finset ℝ) (a b h : ℝ) (hh : 0 < h)
    (hS : ∀ x ∈ S, x ∈ Ioc a b) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y-x) :
    S.card ≤ ⌊(b-a)/h⌋₊+1 := by
  classical
  let idx (x : ℝ) := ⌊(x-a)/h⌋₊
  have hmem (x : ℝ) (hx : x ∈ S) : idx x ∈ range (⌊(b-a)/h⌋₊+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (hS x hx).2 _) hh.le))
  have inc (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hl : x < y) : idx x < idx y := by
    have hx0 : 0 ≤ (x-a)/h := div_nonneg (sub_nonneg.mpr (hS x hx).1.le) hh.le
    have hx1 := Nat.floor_le hx0
    have hg := hgap x hx y hy hl
    have h12 : (x-a)/h + 1 ≤ (y-a)/h := by
      apply (le_div_iff₀ hh).mpr
      rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
      linarith
    apply Nat.succ_le_iff.mp
    apply (Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr (hS y hy).1.le) hh.le)).mpr
    push_cast
    dsimp [idx]
    linarith only [hx1,h12]
  have inj : (S:Set ℝ).InjOn idx := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((inc x y hx hy h).ne he).elim
    · exact h
    · exact ((inc y x hy hx h).ne he.symm).elim
  simpa only [card_range] using card_le_card_of_injOn idx hmem inj

/-- A point in each full left-open mesh cell yields a lower count. -/
theorem mesh_lower (S : Finset ℝ) (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h)
    (hit : ∀ t : ℝ, a ≤ t → t+h ≤ b → ∃ z ∈ S, z ∈ Ioc t (t+h)) :
    ⌊(b-a)/h⌋₊ ≤ S.card := by
  classical
  let m := ⌊(b-a)/h⌋₊
  have ml : (m:ℝ)*h ≤ b-a :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le))
  have point (i : Fin m) : ∃ z ∈ S, z ∈ Ioc (a+i.val*h) (a+i.val*h+h) := by
    apply hit
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hh.le]
    · have hn : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_right hn hh.le]
  choose z hS hz using point
  have strict (i j : Fin m) (hij : i < j) : z i < z j := by
    have hn : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    nlinarith [(hz i).2,(hz j).1,mul_le_mul_of_nonneg_right hn hh.le]
  have inj : Function.Injective z := StrictMono.injective (fun i j hij => strict i j hij)
  let f (i : Fin m) : S := ⟨z i,hS i⟩
  have hinj : Function.Injective f := fun i j he => inj (congrArg Subtype.val he)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

/-- Comparison with a positive sine half-wave forces a zero in each
left-open, right-closed window. A zero at its left endpoint is harmless. -/
private theorem hit_when_positive (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t)
    (hend : 0 < y b) : ∃ t ∈ Ioc a b, y t=0 := by
  by_contra hn
  have yc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have zc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have ypos (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ y x := by
    by_contra! hneg
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.2
      (yc.mono (Icc_subset_Icc_left hx.1)) (show 0 ∈ Icc (y x) (y b) from ⟨hneg.le,hend.le⟩)
    have hxt : x < t := lt_of_le_of_ne ht.1 (fun h => hneg.ne (h ▸ he))
    exact hn ⟨t,⟨lt_of_le_of_lt hx.1 hxt,ht.2⟩,he⟩
  let s (t : ℝ) := Real.sin (k*(t-a))
  let c (t : ℝ) := Real.cos (k*(t-a))
  let W (t : ℝ) := z t*s t - y t*(k*c t)
  have Wc : ContinuousOn W (Icc a b) := by dsimp [W,s,c]; fun_prop
  have dW (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt W ((k^2-q t)*y t*s t) t := by
    have dt : HasDerivAt (fun u : ℝ => k*(u-a)) k t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul k
    convert ((hz t ht).mul dt.sin).sub ((hy t ht).mul (dt.cos.const_mul k)) using 1
    all_goals first | rfl | (dsimp [s]; ring)
  have mon : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) Wc
      (fun t ht => (dW t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have harg0 : 0 ≤ k*(t-a) := mul_nonneg hk.le (sub_nonneg.mpr ht.1.le)
    have hargπ : k*(t-a) ≤ Real.pi := hspan ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) hk.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hq t ht)) (ypos t ⟨ht.1.le,ht.2.le⟩)) (Real.sin_nonneg_of_nonneg_of_le_pi harg0 hargπ)
  have hh := mon (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [W,s,c] at hh
  rw [sub_self,mul_zero,Real.sin_zero,Real.cos_zero,hspan,Real.sin_pi,Real.cos_pi] at hh
  nlinarith [mul_pos hend hk,mul_nonneg (ypos a ⟨le_rfl,hab.le⟩) hk.le]

theorem zero_in_window (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t) :
    ∃ t ∈ Ioc a b, y t=0 := by
  rcases lt_trichotomy 0 (y b) with hp|he|hn
  · exact hit_when_positive y z q a b k hk hab hspan hy hz hq hp
  · exact ⟨b,⟨hab,le_rfl⟩,he.symm⟩
  · obtain ⟨t,ht,he⟩ := hit_when_positive (fun t => -y t) (fun t => -z t) q a b k hk hab hspan
      (fun t ht => (hy t ht).neg)
      (fun t ht => by convert (hz t ht).neg using 1 <;> first | rfl | ring)
      hq (neg_pos.mpr hn)
    exact ⟨t,ht,neg_eq_zero.mp he⟩

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

/-- Picone's identity gives separation of any two zeros, including when there
are other intermediate zeros. It suffices that the left zero be simple. -/
theorem gap_between_zeros (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, q t ≤ k^2) (ha : y a=0) (hb : y b=0) (hn : z a ≠ 0) :
    Real.pi ≤ k*(b-a) := by
  by_contra! small
  let θ (t : ℝ) := k*(t-(a+b)/2)
  let h (t : ℝ) := k*Real.tan (θ t)
  let E (t : ℝ) := y t*z t+h t*(y t)^2
  let D (t : ℝ) := (z t+h t*y t)^2+(k^2-q t)*(y t)^2
  have dE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (D t) t := by
    have mid : θ t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      dsimp [θ]
      constructor <;> nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.1),mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
    have hc := (Real.cos_pos_of_mem_Ioo mid).ne'
    have dθ : HasDerivAt θ k t := by simpa [θ] using ((hasDerivAt_id t).sub_const ((a+b)/2)).const_mul k
    have dh : HasDerivAt h (k^2+(h t)^2) t := by
      convert (((Real.hasDerivAt_tan hc).comp t dθ).const_mul k) using 1
      all_goals first | rfl | skip
      have hh : 1/(Real.cos (θ t))^2 = 1+(Real.tan (θ t))^2 :=
        (div_eq_iff (pow_ne_zero 2 hc)).mpr (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
      rw [hh]
      dsimp [h]
      ring
    convert ((hy t ht).mul (hz t ht)).add (dh.mul ((hy t ht).pow 2)) using 1
    all_goals first | rfl | (dsimp [D]; norm_num; ring)
  have mon : MonotoneOn E (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (dE t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dE t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hq t ht)) (sq_nonneg _))
  have al : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have bl : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have Ea : E a=0 := by simp [E,ha]
  have Eb : E b=0 := by simp [E,hb]
  have constant (t : ℝ) (ht : t ∈ Icc a b) : E t=0 := by
    have lo := mon al ht ht.1
    have hi := mon ht bl ht.2
    rw [Ea] at lo
    rw [Eb] at hi
    exact le_antisymm hi lo
  have dz : HasDerivWithinAt E 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0:ℝ)).congr_of_mem constant al
  have uq := uniqueDiffOn_Icc hab _ al
  have zero := ((dE a al).hasDerivWithinAt.derivWithin uq).symm.trans (dz.derivWithin uq)
  simp [D,ha,hn] at zero

end DaviesSturm

open Set Finset
namespace DaviesSturm

theorem ode_count_bounds (S : Finset ℝ) (y z q : ℝ → ℝ) (a b k K : ℝ)
    (hk : 0 < k) (hK : 0 < K) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t ∧ q t ≤ K^2)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc a b ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    ⌊(b-a)/(Real.pi/k)⌋₊ ≤ S.card ∧ S.card ≤ ⌊(b-a)/(Real.pi/K)⌋₊+1 := by
  have hl : 0 < Real.pi/k := div_pos Real.pi_pos hk
  have hU : 0 < Real.pi/K := div_pos Real.pi_pos hK
  constructor
  · apply mesh_lower S a b (Real.pi/k) hab hl
    intro t ht hb
    let c := t+Real.pi/k
    have htc : t < c := by dsimp [c]; linarith
    have hbc : c ≤ b := hb
    have sub : Icc t c ⊆ Icc a b := Icc_subset_Icc ht hb
    have qsub (u : ℝ) (hu : u ∈ Ioo t c) : k^2 ≤ q u :=
      (hq u ⟨lt_of_le_of_lt ht hu.1,lt_of_lt_of_le hu.2 hbc⟩).1
    obtain ⟨x,hx,he⟩ := zero_in_window y z q t c k hk htc
      (by dsimp [c]; field_simp; ring) (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu)) qsub
    exact ⟨x,(hS x).mpr ⟨⟨lt_of_le_of_lt ht hx.1,hx.2.trans hbc⟩,he⟩,hx⟩
  · apply mesh_upper S a b (Real.pi/K) hU (fun x hx => ((hS x).mp hx).1)
    intro x hx v hv hxv
    obtain ⟨hxa,hxz⟩ := (hS x).mp hx
    obtain ⟨hvb,hvz⟩ := (hS v).mp hv
    have sub : Icc x v ⊆ Icc a b := Icc_subset_Icc hxa.1.le hvb.2
    apply (div_le_iff₀ hK).mpr
    rw [mul_comm]
    exact gap_between_zeros y z q x v K hK hxv (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu))
      (fun u hu => (hq u ⟨hxa.1.trans hu.1,lt_of_lt_of_le hu.2 hvb.2⟩).2) hxz hvz (hs x hx)

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

/-- Explicit local density bounds at order v. The error in either normalized
count is at most 2/v, uniformly in the chosen subinterval of [1,2]. -/
theorem local_density (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (y z : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt z (-(1-(ν^2-1/4)/t^2)*y t) t)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν := by
  let c := ν^2-1/4
  let q (t : ℝ) := 1-c/t^2
  have vpos : 0 < ν := by linarith
  have apos : 0 < a := by linarith
  have bpos : 0 < b := apos.trans_le hab
  have cp : 0 ≤ c := by dsimp [c]; nlinarith [mul_nonneg (by linarith : 0 ≤ ν-1) (by linarith : 0 ≤ ν+1)]
  have qpos (t : ℝ) (ht : ν ≤ t) : 0 < q t := by
    have htpos := vpos.trans_le ht
    have hsq : ν^2 ≤ t^2 := by gcongr
    dsimp [q]
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos htpos)).mpr
    dsimp [c]
    linarith
  have qm {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : q s ≤ q t := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left cp (sq_pos_of_pos hs) (by gcongr)
  have va : ν ≤ ν*a := by nlinarith [mul_nonneg vpos.le (by linarith : 0 ≤ a-1)]
  have ab : ν*a ≤ ν*b := mul_le_mul_of_nonneg_left hab vpos.le
  let k := Real.sqrt (q (ν*a))
  let K := Real.sqrt (q (ν*b))
  have kp : 0 < k := Real.sqrt_pos.mpr (qpos _ va)
  have Kp : 0 < K := Real.sqrt_pos.mpr (qpos _ (va.trans ab))
  have kk : k^2=q (ν*a) := Real.sq_sqrt (qpos _ va).le
  have KK : K^2=q (ν*b) := Real.sq_sqrt (qpos _ (va.trans ab)).le
  have bounds := ode_count_bounds S y z q (ν*a) (ν*b) k K kp Kp ab hy hz
    (fun t ht => ⟨kk ▸ qm (vpos.trans_le va) ht.1.le,KK ▸ qm (lt_trans (vpos.trans_le va) ht.1) ht.2.le⟩) hS hs
  have qid (r : ℝ) (hr : 0 < r) : q (ν*r) = 1-1/r^2+1/(4*ν^2*r^2) := by
    dsimp [q,c]; field_simp; ring
  have nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ 1-1/r^2 := by
    apply sub_nonneg.mpr
    apply (div_le_one (sq_pos_of_pos (by linarith : 0 < r))).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ r-1) (by linarith : 0 ≤ r+1)]
  have hb1 : 1 ≤ b := ha.trans hab
  have L : Real.sqrt (1-1/a^2) ≤ k := by
    apply Real.sqrt_le_sqrt
    rw [qid a apos]; exact le_add_of_nonneg_right (by positivity)
  have R : K ≤ Real.sqrt (1-1/b^2)+1/(2*ν) := by
    have e := Real.sq_sqrt (nonneg b hb1)
    have hh : 1/(4*ν^2*b^2) ≤ 1/(4*ν^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*ν^2) (show 0 ≤ b^2-1 by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hb1])]
    rw [qid b bpos] at KK
    have t : (1/(2*ν))^2 = 1/(4*ν^2) := by ring
    apply (sq_le_sq₀ Kp.le (by positivity)).mp
    rw [add_sq,KK,e,t]
    linarith only [hh,mul_nonneg (Real.sqrt_nonneg (1-1/b^2)) (by positivity : 0 ≤ 1/(2*ν)),
      show 2*Real.sqrt (1-1/b^2)*(1/(2*ν))=2*(Real.sqrt (1-1/b^2)*(1/(2*ν))) by ring]
  have fL := Nat.lt_floor_add_one ((ν*b-ν*a)/(Real.pi/k))
  have fU := Nat.floor_le (div_nonneg (sub_nonneg.mpr ab) (div_pos Real.pi_pos Kp).le)
  have bL : ((⌊(ν*b-ν*a)/(Real.pi/k)⌋₊:ℕ):ℝ) ≤ S.card := by exact_mod_cast bounds.1
  have bU : (S.card:ℝ) ≤ (⌊(ν*b-ν*a)/(Real.pi/K)⌋₊:ℕ)+1 := by exact_mod_cast bounds.2
  have alg (t : ℝ) : (ν*b-ν*a)/(Real.pi/t) = ν*(b-a)*t/Real.pi := by rw [div_div_eq_mul_div]; ring
  rw [alg] at fL fU bL bU
  constructor
  · apply (le_div_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left L (mul_nonneg vpos.le (sub_nonneg.mpr hab))) Real.pi_pos.le
    calc
      _ = ν*(b-a)*Real.sqrt (1-1/a^2)/Real.pi-1  := by field_simp
      _ ≤ _ := by linarith
  · apply (div_le_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left R (mul_nonneg vpos.le (sub_nonneg.mpr hab))) Real.pi_pos.le
    have tiny : (b-a)/(2*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc
      _ ≤ ν*(b-a)*(Real.sqrt (1-1/b^2)+1/(2*ν))/Real.pi+1 := by linarith
      _ = ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi+(b-a)/(2*Real.pi)+1  := by field_simp
      _ ≤ ((b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν)*ν := by
        rw [add_mul,div_mul_cancel₀ _ vpos.ne']
        linarith only [tiny,show (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)*ν=ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi by ring]

end DaviesSturm

namespace DaviesSturm

theorem bessel_wave (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν : ℝ) (hν : 1/2 ≤ ν) :
    let y (x : ℝ) := x^(ν+1/2)*B ν x
    ∃ z : ℝ → ℝ, (∀ x : ℝ, 0 < x → HasDerivAt y (z x) x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt z (-(1-(ν^2-1/4)/x^2)*y x) x) := by
  let m := ν+1/2
  let u := B ν
  let v (x : ℝ) := -x/(2*(ν+1))*B (ν+1) x
  have hu (x : ℝ) : HasDerivAt u (v x) x := hd ν (by linarith) x
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt v (-(2*ν+1)/x * v x - u x) x := by
    have ht := (((hasDerivAt_id x).neg.div_const (2*(ν+1))).mul (hd (ν+1) (by linarith) x))
    have hν1 : ν+1 ≠ 0 := by linarith
    have hν2 : ν+2 ≠ 0 := by linarith
    convert ht using 1
    all_goals first | rfl | skip
    dsimp only [v,u,Pi.neg_apply,id_eq]
    rw [hr ν (by linarith) x,show ν+1+1=ν+2 by ring]
    field_simp [hx.ne',hν1,hν2]
    ring
  let w (x : ℝ) := x^m
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt w (w x*(m/x)) x := by
    convert Real.hasDerivAt_rpow_const (p:=m) (Or.inl hx.ne') using 1
    dsimp [w]
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  let z (x : ℝ) := w x*(m/x*u x+v x)
  refine ⟨z,?_,?_⟩
  · intro x hx
    convert (hw x hx).mul (hu x) using 1
    all_goals first | rfl | (dsimp only [z]; ring)
  · intro x hx
    have dm : HasDerivAt (fun t : ℝ => m/t) (-m/x^2) x := by
      convert (hasDerivAt_const x m).div (hasDerivAt_id x) hx.ne' using 1
      all_goals first | rfl | simp
    convert (hw x hx).mul (((dm.mul (hu x)).add (hv x hx))) using 1
    all_goals first | rfl | skip
    change -(1-(ν^2-1/4)/x^2)*(w x*u x) =
      w x*(m/x)*(m/x*u x+v x)+w x*((-m/x^2*u x+m/x*v x)+(-(2*ν+1)/x*v x-u x))
    dsimp only [m]
    field_simp [hx.ne']
    ring

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

theorem bessel_local_density (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ B ν t=0)
    (hs : ∀ t ∈ S, ∃ c ≠ 0, HasDerivAt (B ν) c t) :
    (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν := by
  let m := ν+1/2
  let y (x : ℝ) := x^m*B ν x
  obtain ⟨z,hy,hz⟩ := bessel_wave B hd hr ν (by linarith)
  have hA : 0 < ν*a := mul_pos (by linarith) (by linarith)
  have vanish (t : ℝ) (ht : 0 < t) : y t=0 ↔ B ν t=0 := by
    simp [y,(Real.rpow_pos_of_pos ht m).ne']
  apply local_density ν a b hν ha hab hb S y z (fun t ht => hy t (hA.trans_le ht.1))
    (fun t ht => hz t (hA.trans_le ht.1))
  · intro t
    rw [hS]
    exact and_congr_right (fun h => (vanish t (hA.trans h.1)).symm)
  · intro t hmem
    obtain ⟨c,hn,hc⟩ := hs t hmem
    obtain ⟨ht,he⟩ := (hS t).mp hmem
    have hp := hA.trans ht.1
    have d := (Real.hasDerivAt_rpow_const (p:=m) (Or.inl hp.ne')).mul hc
    have eq := (hy t hp).unique d
    rw [eq]
    simpa [he] using mul_ne_zero (Real.rpow_pos_of_pos hp m).ne' hn

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

/-- On a short interval, a uniform bound on the mass error gives a bound for
the integral of an arbitrary test function. -/
theorem cell_bound (W : Finset ℝ) (a b v M e : ℝ) (g r : ℝ → ℝ)
    (hab : a ≤ b) (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hgM : |g a| ≤ M) (hrM : ∀ x ∈ Icc a b, |r x| ≤ M)
    (hgvar : ∀ x ∈ Icc a b, |g x-g a| ≤ e)
    (hrvar : ∀ x ∈ Icc a b, |r x-r a| ≤ e)
    (hW : ∀ x ∈ W, x ∈ Icc a b)
    (low : (b-a)*r a-1/v ≤ W.card/v)
    (up : (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤ 4*M*e*(b-a)+4*M/v := by
  let l := b-a
  let mass : ℝ := W.card/v
  have hl : 0 ≤ l := sub_nonneg.mpr hab
  have hM0 : 0 ≤ M := by linarith
  have hb := Set.right_mem_Icc.mpr hab
  have upper : mass ≤ l*M+2/v := up.trans (by
    gcongr; exact (le_abs_self _).trans (hrM b hb))
  have md : |mass-l*r a| ≤ l*e+2/v := by
    apply abs_le.mpr
    have heps := mul_nonneg hl he
    have hro := (abs_le.mp (hrvar b hb)).2
    have hm := mul_le_mul_of_nonneg_left hro hl
    change l*r a-1/v ≤ mass at low
    change mass ≤ l*r b+2/v at up
    have hd : 1/v ≤ 2/v := div_le_div_of_nonneg_right (by norm_num) hv.le
    constructor <;> nlinarith only [low,up,hm,heps,hd]
  have sample : |(∑ x ∈ W,g x)/v - g a*mass| ≤ e*mass := by
    have hi := (Finset.abs_sum_le_sum_abs (s:=W) (f:=fun x => g x-g a)).trans
      (Finset.sum_le_sum (s:=W) (fun x hx => hgvar x (hW x hx)))
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
    dsimp [mass]
    rw [show (∑ x ∈ W,g x)/v - g a*(W.card/v) = ((∑ x ∈ W,g x) - W.card*g a)/v by ring,
      abs_div,abs_of_pos hv]
    exact (div_le_div_of_nonneg_right hi hv.le).trans_eq (by ring)
  have middle := (abs_mul (g a) (mass-l*r a)).le.trans (mul_le_mul hgM md (abs_nonneg _) hM0)
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : |g x*r x-g a*r a| ≤ 2*M*e := by
    have a1 := mul_le_mul (hgvar x hx) (hrM x hx) (abs_nonneg _) he
    have a2 := mul_le_mul hgM (hrvar x hx) (abs_nonneg _) hM0
    calc
      _ = |(g x-g a)*r x+g a*(r x-r a)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_mul]; linarith
  have integ : |(∫ x in a..b,g x*r x)-l*(g a*r a)| ≤ l*(2*M*e) := by
    have hi : IntervalIntegrable (fun x => g x*r x) volume a b := (hg.mul hr).intervalIntegrable_of_Icc hab
    rw [show l*(g a*r a) = ∫ _x in a..b, g a*r a by simp [l]; ring,← intervalIntegral.integral_sub hi intervalIntegrable_const]
    have hneg : ∀ x ∈ Icc a b, -(2*M*e) ≤ g x*r x - g a*r a := fun x hx => (abs_le.mp (hpoint x hx)).1
    have hpos : ∀ x ∈ Icc a b, g x*r x - g a*r a ≤ 2*M*e := fun x hx => (abs_le.mp (hpoint x hx)).2
    have hj := hi.sub (intervalIntegrable_const (c:=g a*r a))
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hj hneg
    have h2 := intervalIntegral.integral_mono_on hab hj intervalIntegrable_const hpos
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_neg] at h1 h2
    exact abs_le.mpr ⟨h1,h2⟩
  have hE := mul_le_mul_of_nonneg_left upper he
  have h2M : 2*e/v ≤ 2*M/v := by gcongr; linarith
  have tri : |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤
      |(∑ x ∈ W,g x)/v-g a*mass| + |g a*(mass-l*r a)| + |(∫ x in a..b,g x*r x)-l*(g a*r a)| := by
    have h := abs_sub_le ((∑ x ∈ W,g x)/v) (g a*mass) (∫ x in a..b,g x*r x)
    have h' := abs_sub_le (g a*mass) (l*(g a*r a)) (∫ x in a..b,g x*r x)
    rw [abs_sub_comm (l*(g a*r a))] at h'
    rw [show g a*mass-l*(g a*r a)=g a*(mass-l*r a) by ring] at h'
    linarith only [h,h']
  change _ ≤ 4*M*e*l+4*M/v
  calc
    _ ≤ _ := tri
    _ ≤ e*mass + M*(l*e+2/v) + l*(2*M*e) := by linarith only [sample,middle,integ]
    _ ≤ e*(l*M+2/v) + M*(l*e+2/v) + l*(2*M*e) := by linarith only [hE]
    _ = 4*M*e*l + 2*e/v + 2*M/v := by ring
    _ ≤ _ := by linarith only [h2M,show 4*M/v = 2*M/v+2*M/v by ring]

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

theorem mesh_bound (S : Finset ℝ) (v M e : ℝ) (g r : ℝ → ℝ)
    (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (hgM : ∀ x ∈ Set.Icc 1 2, |g x| ≤ M) (hrM : ∀ x ∈ Set.Icc 1 2, |r x| ≤ M)
    (N : ℕ) (hN : 0 < N)
    (hvar : ∀ x ∈ Set.Icc 1 2, ∀ y ∈ Set.Icc 1 2, |x-y| ≤ 1/(N:ℝ) →
      |g x-g y| ≤ e ∧ |r x-r y| ≤ e)
    (hS : ∀ x ∈ S, x ∈ Set.Ioc 1 2)
    (counts : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
      let W := S.filter (fun x => a < x ∧ x ≤ b)
      (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ S,g x)/v - ∫ x in (1:ℝ)..2, g x*r x| ≤ 4*M*e + 4*M*N/v := by
  classical
  let u (i : ℕ) : ℝ := 1 + i/(N:ℝ)
  let P (i : ℕ) := S.filter (fun x => x ≤ u i)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have u0 : u 0 = 1 := by simp [u]
  have uN : u N = 2 := by simp [u,hNR.ne']; norm_num
  have um (i j : ℕ) (hij : i ≤ j) : u i ≤ u j := by
    dsimp [u]; gcongr
  have ud (i : ℕ) : u (i+1)-u i = 1/(N:ℝ) := by simp [u]; ring
  have u1 (i : ℕ) : 1 ≤ u i := u0 ▸ um 0 i (Nat.zero_le _)
  have u2 (i : ℕ) (hi : i ≤ N) : u i ≤ 2 := uN ▸ um i N hi
  have accum (i : ℕ) (hi : i ≤ N) :
      |(∑ x ∈ P i,g x)/v - ∫ x in (1:ℝ)..u i,g x*r x| ≤
        4*M*e*(u i-1) + 4*M*i/v := by
    induction i with
    | zero =>
      have emp : P 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨h,hh⟩ := Finset.mem_filter.mp hx
        exact (hS x h).1.not_ge (u0 ▸ hh)
      simp [emp,u0]
    | succ i ih =>
      have ai := u1 i
      have ab := um i (i+1) (by omega)
      have bt := u2 (i+1) hi
      have ai' : u i ∈ Set.Icc (1:ℝ) 2 := ⟨ai,ab.trans bt⟩
      have sub : Set.Icc (u i) (u (i+1)) ⊆ Set.Icc (1:ℝ) 2 :=
        fun _ hx => ⟨ai.trans hx.1,hx.2.trans bt⟩
      let W := S.filter (fun x => u i < x ∧ x ≤ u (i+1))
      have prop (x : ℝ) (hx : x ∈ Set.Icc (u i) (u (i+1))) :
          |g x-g (u i)| ≤ e ∧ |r x-r (u i)| ≤ e := by
        apply hvar x (sub hx) (u i) ai'
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), ← ud i]
        linarith [hx.2]
      have c := counts (u i) (u (i+1)) ai ab bt
      have hcell := cell_bound W (u i) (u (i+1)) v M e g r ab hv hM he he1
        (hg.mono sub) (hr.mono sub) (hgM _ ai') (fun x hx => hrM x (sub hx))
        (fun x hx => (prop x hx).1) (fun x hx => (prop x hx).2)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.1.le,(Finset.mem_filter.mp hx).2.2⟩)
        c.1 c.2
      have split : P (i+1) = P i ∪ W := by
        ext x
        simp only [P,W,Finset.mem_filter,Finset.mem_union]
        constructor
        · rintro ⟨hs,hx⟩
          rcases le_or_gt x (u i) with h|h
          · exact Or.inl ⟨hs,h⟩
          · exact Or.inr ⟨hs,h,hx⟩
        · rintro (⟨hs,h⟩|⟨hs,_,h⟩)
          exact ⟨hs,h.trans ab⟩
          exact ⟨hs,h⟩
      have dis : Disjoint (P i) W := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
        (Finset.mem_filter.mp h₂).2.1.not_ge (Finset.mem_filter.mp h₁).2)
      have i₁ := (hg.mul hr).mono (Set.Icc_subset_Icc (le_refl _) ai'.2)
      have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (i₁.intervalIntegrable_of_Icc ai) (((hg.mul hr).mono sub).intervalIntegrable_of_Icc ab)
      simp only [Pi.mul_apply] at j
      have prv := ih (by omega)
      rw [split,Finset.sum_union dis,← j,add_div,add_sub_add_comm]
      refine (abs_add_le _ _).trans ?_
      push_cast
      nlinarith only [hcell,prv,show 4*M*((i:ℝ)+1)/v=4*M*i/v+4*M/v by ring]
  have endset : P N = S := by
    ext x
    simp only [P,Finset.mem_filter,uN,and_iff_left_iff_imp]
    exact fun h => (hS x h).2
  have h := accum N (le_refl _)
  rw [endset,uN] at h
  norm_num at h
  exact h

end DaviesSturm

open Filter Set Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem weak_of_counts (g r : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (F : ℕ → ℝ)
    (data : ∀ d : ℕ, 5 ≤ d →
      let v := (d:ℝ)/2-1
      ∃ S : Finset ℝ, F d = (∑ x ∈ S,g x)/v ∧
        (∀ x ∈ S,x ∈ Set.Ioc 1 2) ∧
        ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
          let W := S.filter (fun x => a < x ∧ x ≤ b)
          (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    Tendsto F atTop (𝓝 (∫ x in (1:ℝ)..2,g x*r x)) := by
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  let M := max 1 (max G R)
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := by linarith
  have hgM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |g x| ≤ M :=
    (hG x hx).trans ((le_max_left G R).trans (le_max_right _ _))
  have hrM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |r x| ≤ M :=
    (hR x hx).trans ((le_max_right G R).trans (le_max_right _ _))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let e := min 1 (ε/(16*M))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1 := min_le_left _ _
  have eε := (le_div_iff₀ (show 0 < 16*M by positivity)).mp (min_le_right 1 (ε/(16*M)))
  obtain ⟨δg,hδg,ug⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) e he
  obtain ⟨δr,hδr,ur⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hr) e he
  let δ := min δg δr
  have hδ : 0 < δ := lt_min hδg hδr
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNp : (0:ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have step : 1/(N:ℝ) < δ := (div_lt_iff₀ hNp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  have vary (x : ℝ) (hx : x ∈ Set.Icc 1 2) (y : ℝ) (hy : y ∈ Set.Icc 1 2)
      (hd : |x-y| ≤ 1/(N:ℝ)) : |g x-g y| ≤ e ∧ |r x-r y| ≤ e := by
    have dxy : dist x y < δ := (show dist x y ≤ 1/(N:ℝ) from hd).trans_lt step
    exact ⟨(ug x hx y hy (dxy.trans_le (min_le_left _ _))).le,
      (ur x hx y hy (dxy.trans_le (min_le_right _ _))).le⟩
  obtain ⟨D,hD⟩ := exists_nat_gt (2*(8*M*N/ε+1))
  refine ⟨max D 5,?_⟩
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hdD : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  let v := (d:ℝ)/2-1
  have hv : 8*M*N/ε < v := by dsimp [v]; linarith only [hD,hdD]
  have hv0 : 0 < v := lt_of_le_of_lt (by positivity) hv
  have small : 4*M*N/v < ε/2 := (div_lt_iff₀ hv0).mpr (by
    have h := (div_lt_iff₀ hε).mp hv
    linarith only [h,show v*ε=2*(ε/2*v) by ring])
  obtain ⟨S,eq,hS,count⟩ := data d hd5
  rw [Real.dist_eq,eq]
  have bound := mesh_bound S v M e g r hv0 hM he.le e1 hg hr hgM hrM N
    (by exact_mod_cast hNp) vary hS count
  have c : e*(16*M) ≤ ε := eε
  nlinarith only [bound,c,small,hε]

end DaviesSturm


open Set Filter Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem zero_distribution (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (positive : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Icc 0 ν, 0 < B ν x)
    (simple : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Ioc ν (2*ν), B ν x = 0 →
      ∃ c ≠ 0, HasDerivAt (B ν) c x)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ x in (1:ℝ)..2, f (1/x^2)*(Real.sqrt (1-1/x^2)/Real.pi))) := by
  classical
  let g (x : ℝ) := f (1/x^2)
  let r (x : ℝ) := Real.sqrt (1-1/x^2)/Real.pi
  have cn : ContinuousOn (fun x : ℝ => 1/x^2) (Set.Icc (1:ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (by linarith [hx.1]))
  have cg : ContinuousOn g (Set.Icc (1:ℝ) 2) := hf.comp_continuousOn cn
  have cr : ContinuousOn r (Set.Icc (1:ℝ) 2) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub cn)).div_const _
  apply weak_of_counts g r cg cr
  intro d hd5
  let ν : ℝ := (d:ℝ)/2-1
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1 ≤ ν := by dsimp [ν]; linarith
  have vp : 0 < ν := by linarith
  have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
    (fun x => (hd ν (by linarith) x).continuousAt)
  obtain ⟨n,j,hinj,hj,zeros,fsum⟩ :=
    DaviesSpherical.enumerate_roots vp.le hc (positive ν hν) (simple ν hν)
  let k (i : Fin n) := j i / ν
  have kinj : Function.Injective k := fun i l he => hinj ((div_left_inj' vp.ne').mp he)
  let S := Finset.univ.image k
  have memS (x : ℝ) : x ∈ S ↔ ∃ i, k i = x := by simp [S]
  have kinterval (i : Fin n) : k i ∈ Set.Ioc (1:ℝ) 2 := by
    obtain ⟨lo,up⟩ := hj i
    exact ⟨(lt_div_iff₀ vp).mpr (by simpa using lo),(div_le_iff₀ vp).mpr up⟩
  refine ⟨S,?_,?_,?_⟩
  · change ν⁻¹ * (∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2)) =
      (∑ x ∈ S,g x)/ν
    rw [← fsum (fun x : ℝ => f (ν^2/x^2))]
    dsimp only [S]
    rw [Finset.sum_image kinj.injOn]
    have term (i : Fin n) : f (ν^2/(j i)^2) = g (k i) := by
      dsimp [g,k]
      congr 1
      rw [div_pow, one_div_div]
    simp_rw [term]
    ring
  · intro x hx
    obtain ⟨i,rfl⟩ := (memS x).mp hx
    exact kinterval i
  · intro a b ha hab hb
    let W := S.filter (fun x => a < x ∧ x ≤ b)
    let T := W.image (fun x => ν*x)
    have ti : Function.Injective (fun x : ℝ => ν*x) := mul_right_injective₀ vp.ne'
    have htcard : T.card=W.card := Finset.card_image_of_injective _ ti
    have phys (t : ℝ) : t ∈ T ↔ t ∈ Set.Ioc (ν*a) (ν*b) ∧ B ν t=0 := by
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hs,lo,up⟩ := Finset.mem_filter.mp hx
        obtain ⟨i,rfl⟩ := (memS x).mp hs
        have eq : ν*k i = j i := by dsimp [k]; field_simp
        have xi := hj i
        have zz := (zeros (j i) ⟨vp.le.trans xi.1.le,xi.2⟩).mpr ⟨i,rfl⟩
        exact ⟨⟨mul_lt_mul_of_pos_left lo vp,mul_le_mul_of_nonneg_left up vp.le⟩,eq.symm ▸ zz⟩
      · rintro ⟨h,hz⟩
        have ax := mul_le_mul_of_nonneg_left ha vp.le
        have bx := mul_le_mul_of_nonneg_left hb vp.le
        have hI : t ∈ Set.Icc 0 (2*ν) := ⟨by linarith [h.1],by linarith [h.2]⟩
        obtain ⟨i,hi⟩ := (zeros t hI).mp hz
        have eq : ν*k i = t := by dsimp [k]; rw [hi]; field_simp
        refine Finset.mem_image.mpr ⟨k i,Finset.mem_filter.mpr ⟨(memS _).mpr ⟨i,rfl⟩,?_,?_⟩,eq⟩
        · exact (mul_lt_mul_iff_right₀ vp).mp (eq.symm ▸ h.1)
        · exact (mul_le_mul_iff_right₀ vp).mp (eq.symm ▸ h.2)
    have hsimp (x : ℝ) (hx : x ∈ T) : ∃ c ≠ 0, HasDerivAt (B ν) c x := by
      obtain ⟨⟨lo,up⟩,hz⟩ := (phys x).mp hx
      apply simple ν hν x _ hz
      have aa := mul_le_mul_of_nonneg_left ha vp.le
      have bb := mul_le_mul_of_nonneg_left hb vp.le
      exact ⟨by linarith,by linarith⟩
    have hh := bessel_local_density B hd hr ν a b hν ha hab hb T phys hsimp
    rw [htcard] at hh
    exact hh

end DaviesSturm


open MeasureTheory Set

namespace DaviesSpherical

theorem reciprocal_square_change (f : ℝ → ℝ) (_hf : Continuous f) :
    (∫ t in (1 : ℝ)..2, f (1 / t^2) * (Real.sqrt (1 - 1 / t^2) / Real.pi)) =
      ∫ u in (1 / 4 : ℝ)..1,
        f u * (Real.sqrt (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ))) := by
  let φ : ℝ → ℝ := fun t => 1 / t^2
  let dφ : ℝ → ℝ := fun t => -(2 / t^3)
  let g : ℝ → ℝ := fun u => f u * (Real.sqrt (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ)))
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have pos_closed {t : ℝ} (ht : t ∈ uIcc (1 : ℝ) 2) : 0 < t := by
    rw [uIcc_of_le h12] at ht
    exact lt_of_lt_of_le zero_lt_one ht.1
  have pos_open {t : ℝ} (ht : t ∈ Ioo (min (1 : ℝ) 2) (max 1 2)) : 0 < t := by
    rw [min_eq_left h12, max_eq_right h12] at ht
    exact lt_trans zero_lt_one ht.1
  have hc : ContinuousOn φ (uIcc (1 : ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (pos_closed ht).ne')
  have hd : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), HasDerivAt φ (dφ t) t := by
    intro t ht
    have ht0 := (pos_open ht).ne'
    have hh := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht0)
    apply hh.congr_deriv
    change (0 * t^2 - 1 * ((2 : ℝ) * t^(2-1))) / (t^2)^2 = -(2 / t^3)
    norm_num
    field_simp [ht0]
  have hn : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), dφ t ≤ 0 := by
    intro t ht
    have h := pos_open ht
    exact neg_nonpos.mpr (div_nonneg (by norm_num) (pow_nonneg h.le _))
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) hc hd hn
  have h1 : φ 1 = 1 := by norm_num [φ]
  have h2 : φ 2 = 1 / 4 := by norm_num [φ]
  calc
    _ = -(∫ t in (1 : ℝ)..2, (g ∘ φ) t * dφ t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 := pos_closed ht
      have hs : Real.sqrt (1 / t^2) = 1 / t := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq ht0.le]
      have hr : (1 / t^2) ^ (3 / 2 : ℝ) = 1 / t^3 := by
        rw [Real.rpow_div_two_eq_sqrt 3 (by positivity), hs]
        norm_num [one_div, inv_pow]
      dsimp [g, φ, dφ, Function.comp_def]
      rw [hr]
      field_simp [ht0.ne', Real.pi_ne_zero]
    _ = _ := by
      rw [sub, h1, h2, ← intervalIntegral.integral_symm]
end DaviesSpherical



theorem zero_counting_hypothesis : H2 := by
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n /
    ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨_,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨_,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  intro f hf
  rw [← DaviesSpherical.reciprocal_square_change f hf]
  apply DaviesSturm.zero_distribution B hder hrec _ _ f hf
  · intro ν hv x hx
    apply DaviesSpherical.positive_before_order B hrec hstart ν x (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
  · intro ν hv x hx hz
    exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x
      (by linarith) (by linarith [hx.1]) hz
end DaviesBesselCertificate

open Finset Polynomial
namespace OMA.DaviesProduct

noncomputable def coef (a : ℝ) (k : ℕ) : ℝ := 1/((k.factorial:ℝ)*Real.Gamma (a+k+1))

theorem gamma_shift (t : ℝ) (ht : 0 < t) (k : ℕ) :
    (ascPochhammer ℝ k).eval t * Real.Gamma t = Real.Gamma (t+k) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [ascPochhammer_succ_right]
    simp only [Polynomial.eval_mul,Polynomial.eval_add, Polynomial.eval_X,Polynomial.eval_natCast,
      Nat.cast_succ]
    rw [← add_assoc t,Real.Gamma_add_one (by positivity : t+(k:ℝ) ≠ 0),← h]
    ring

theorem gamma_choose (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    Ring.choose (t+k) k * ((k.factorial:ℝ)*Real.Gamma (t+1)) = Real.Gamma (t+k+1) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (t+1) k
  rw [Polynomial.ascPochhammer_smeval_eq_eval,nsmul_eq_mul,Ring.multichoose_eq,
    show t+1+k-1=t+k by ring] at h
  rw [← mul_assoc,mul_comm (Ring.choose _ _) _,h,gamma_shift _ (by linarith)]
  congr 1
  ring

theorem convolution (m k : ℕ) :
    (∑ p ∈ antidiagonal k, coef ((m:ℝ)/2) p.1 * coef ((m:ℝ)/2) p.2) =
    ((m+2*k).factorial:ℝ) /
      ((k.factorial:ℝ)*(m+k).factorial*(Real.Gamma ((m:ℝ)/2+k+1))^2) := by
  let a := (m:ℝ)/2
  have ha : 0 ≤ a := by positivity
  have gp (i : ℕ) : 0 < Real.Gamma (a+i+1) := Real.Gamma_pos_of_pos (by positivity)
  let G := Real.Gamma (a+k+1)
  have hG : G ≠ 0 := (gp k).ne'
  have hpair (p : ℕ × ℕ) (hp : p ∈ antidiagonal k) :
      coef a p.1 * coef a p.2 =
        Ring.choose (a+k) p.1 * Ring.choose (a+k) p.2 / G^2 := by
    obtain ⟨i,j⟩ := p
    have ij : i+j=k := by simpa using hp
    have eq1 : a+j+i=a+k := by rw [← ij]; push_cast; ring
    have eq2 : a+i+j=a+k := by rw [← ij]; push_cast; ring
    have h1 := gamma_choose (a+j) (by positivity) i
    have h2 := gamma_choose (a+i) (by positivity) j
    rw [eq1] at h1
    rw [eq2] at h2
    change _ = G at h1 h2
    dsimp only [coef,Prod.fst,Prod.snd]
    have F (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hG,(gp i).ne',(gp j).ne',F]
    have both := congrArg₂ (fun x y : ℝ => x*y) h1 h2
    nlinarith only [both]
  change (∑ p ∈ antidiagonal k, coef a p.1 * coef a p.2) = _ / (_ * G^2)
  rw [sum_congr rfl hpair,← sum_div,← Ring.add_choose_eq k (Commute.all _ _)]
  have eq : a+k+(a+k) = ((m+2*k:ℕ):ℝ) := by dsimp [a]; push_cast; ring
  rw [eq,Ring.choose_natCast]
  have hfac := Nat.add_choose_mul_factorial_mul_factorial (m+k) k
  rw [show m+k+k=m+2*k by omega] at hfac
  have fact : ((m+2*k).choose k:ℝ)*((m+k).factorial:ℝ)*(k.factorial:ℝ) =
      ((m+2*k).factorial:ℝ) := by exact_mod_cast hfac
  field_simp [hG]
  nlinarith only [fact]

end OMA.DaviesProduct

open Finset Polynomial
namespace OMA.DaviesProduct

theorem coef_summable (a z : ℝ) (ha : 0 ≤ a) :
    Summable (fun k : ℕ => ‖coef a k * z^k‖) := by
  have gl : 0 < Real.Gamma (a+1) := Real.Gamma_pos_of_pos (by positivity)
  have gp (n : ℕ) : 0 < Real.Gamma (a+n+1) := Real.Gamma_pos_of_pos (by positivity)
  have ge (n : ℕ) : Real.Gamma (a+1) ≤ Real.Gamma (a+n+1) := by
    induction n with
    | zero => simp
    | succ n h =>
      push_cast
      rw [show a+((n:ℝ)+1)+1=(a+n+1)+1 by ring,
        Real.Gamma_add_one (by positivity : a+(n:ℝ)+1 ≠ 0)]
      exact h.trans (le_mul_of_one_le_left (gp n).le (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((Real.summable_pow_div_factorial |z|).div_const (Real.Gamma (a+1)))
  intro n
  simp only [Real.norm_eq_abs,abs_mul,coef,abs_div,abs_one,abs_pow,
    abs_of_pos (show 0 < (n.factorial:ℝ)*Real.Gamma (a+n+1) by positivity)]
  rw [show 1/((n.factorial:ℝ)*Real.Gamma (a+n+1))*|z|^n =
    (|z|^n/n.factorial)/Real.Gamma (a+n+1) by ring]
  exact div_le_div_of_nonneg_left (by positivity) gl (ge n)

noncomputable def scaled (a c : ℝ) : ℝ := c^a * ∑' k : ℕ, coef a k * (-(c^2))^k

theorem scaled_series (a x : ℝ) (ha : 0 ≤ a) :
    scaled a (x/2) = (x/2)^a/Real.Gamma (a+1) *
      ∑' k : ℕ, (-(x^2)/4)^k / ((k.factorial:ℝ)*(ascPochhammer ℝ k).eval (a+1)) := by
  unfold scaled
  rw [div_mul_eq_mul_div, mul_div_assoc, ← tsum_div_const]
  congr 1
  apply tsum_congr
  intro k
  have h := gamma_shift (a+1) (by positivity) k
  rw [show a+1+k=a+k+1 by ring] at h
  simp only [coef,← h]
  rw [show -(x^2)/4= -((x/2)^2) by ring]
  ring

theorem square_series (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (scaled ((m:ℝ)/2) c)^2 = ∑' k : ℕ,
      ((-1:ℝ)^k * c^(m+2*k)) * ((m+2*k).factorial:ℝ) /
        ((k.factorial:ℝ)*(m+k).factorial*(Real.Gamma ((m:ℝ)/2+k+1))^2) := by
  let a := (m:ℝ)/2
  have ha : 0 ≤ a := by positivity
  have pw : (c^a)^2 = c^m := by
    rw [← Real.rpow_natCast (c^a) 2,← Real.rpow_mul hc,show a*(2:ℕ)= (m:ℝ) by dsimp [a]; ring,
      Real.rpow_natCast]
  unfold scaled
  change (c^a * ∑' k : ℕ,coef a k * (-(c^2))^k)^2=_
  rw [mul_pow,pw,pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (coef_summable a _ ha) (coef_summable a _ ha),← tsum_mul_left]
  apply tsum_congr
  intro k
  have fact (p : ℕ × ℕ) (hp : p ∈ antidiagonal k) :
      coef a p.1 * (-(c^2))^p.1 * (coef a p.2 * (-(c^2))^p.2) =
      (coef a p.1 * coef a p.2) * (-(c^2))^k := by
    have h : p.1+p.2=k := by simpa using hp
    rw [← h,pow_add]
    ring
  rw [sum_congr rfl fact,← Finset.sum_mul,convolution,
    show -(c^2)=(-1)*c^2 by ring,mul_pow,← pow_mul,pow_add]
  ring

end OMA.DaviesProduct

namespace OMA.DaviesAmplitude
open Complex MeasureTheory
open scoped Real

private noncomputable def phase (k : ℤ) (t : ℝ) : ℂ :=
  exp (I * k * t)

private noncomputable def expCoeff (z : ℝ) (n : ℕ) : ℂ :=
  (z:ℂ)^n / (n.factorial:ℂ)

private theorem phase_mul (k l : ℤ) (t : ℝ) :
    phase k t * phase l t = phase (k+l) t := by
  simp only [phase, ← exp_add, Int.cast_add]
  congr 1
  ring

private theorem phase_pow (k : ℤ) (t : ℝ) (j : ℕ) :
    phase k t ^j = phase (j*k) t := by
  simp only [phase, ← exp_nat_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  rw [phase, show I*k*t = (((k:ℝ)*t:ℝ):ℂ)*I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private theorem phase_hasSum (c : ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun j : ℕ => expCoeff c j * phase (j*k) t) (exp ((c:ℂ)*phase k t)) := by
  rw [Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*phase k t)).congr_fun
  intro j
  rw [← phase_pow, mul_pow]
  simp [expCoeff,div_eq_mul_inv]
  ring

/- Fourier orthogonality, adapted from Bastiaan J Braams, lean-DLMF,
   BesselIntegral.lean, commit 1585f72, Apache-2.0. -/
private theorem integral_phase (k : ℤ) :
    ∫ t in (0:ℝ)..2 * Real.pi, phase k t = if k=0 then (2*Real.pi:ℂ) else 0 := by
  unfold phase
  split_ifs with hk
  · simp [hk]
  · have hc : I*(k:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have h1 : exp (I*k*(2*Real.pi)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]
      ring_nf
    simp [h1]

set_option maxHeartbeats 900000 in
private theorem fourier_point (c : ℝ) (n : ℕ) (t : ℝ) :
    HasSum (fun ik : ℕ × ℕ => (expCoeff c ik.1 * expCoeff (-c) ik.2) *
      phase ((ik.1:ℤ) - ik.2 - n) t)
      ((exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let a : ℕ → ℂ := fun j => expCoeff c j * phase ((j:ℤ)*1) t
  let b : ℕ → ℂ := fun k => expCoeff (-c) k * phase ((k:ℤ)*(-1)) t
  have ha : HasSum a (exp ((c:ℂ)*phase 1 t)) := phase_hasSum c 1 t
  have hb : HasSum b (exp ((-c:ℝ)*phase (-1) t)) := phase_hasSum (-c) (-1) t
  have hab : Summable (fun ik : ℕ × ℕ => a ik.1 * b ik.2) :=
    summable_mul_of_summable_norm (f:=a) (g:=b) (summable_norm_iff.mpr ha.summable)
      (summable_norm_iff.mpr hb.summable)
  have h := (ha.mul hb hab).mul_right (phase (-(n:ℤ)) t)
  apply h.congr_fun
  rintro ⟨j,k⟩
  simp only [a,b,Int.mul_neg_one,mul_one]
  symm
  calc
    _ = (expCoeff c j * expCoeff (-c) k) *
       ((phase j t*phase (-(k:ℤ)) t)*phase (-(n:ℤ)) t) := by ring
    _ = _ := by rw [phase_mul,phase_mul]; simp only [sub_eq_add_neg]

private theorem norm_point (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖(exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t‖ = 1 := by
  rw [norm_mul, norm_phase, mul_one, ← exp_add, norm_exp]
  suffices h : (((c:ℂ)*phase 1 t) + (-c:ℝ)*phase (-1) t).re = 0 by rw [h,Real.exp_zero]
  simp [phase, add_re, mul_re, exp_re]

/-- The integral is the absolute convergent diagonal of the two exponential series. -/
private theorem integrated_diagonal (c : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (expCoeff c (k+n) * expCoeff (-c) k) * (2*Real.pi:ℂ))
      (∫ t in (0:ℝ)..2*Real.pi,
        (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let W : ℕ × ℕ → ℂ := fun ik => expCoeff c ik.1 * expCoeff (-c) ik.2
  let T : ℕ × ℕ → ℝ → ℂ := fun ik t => W ik * phase ((ik.1:ℤ)-ik.2-n) t
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hc (x : ℝ) : Summable (fun k => ‖expCoeff x k‖) :=
    summable_norm_iff.mpr (NormedSpace.expSeries_div_summable (x:ℂ))
  have hw : Summable (fun ik => ‖W ik‖) := (hc c).mul_norm (hc (-c))
  have hI : HasSum (fun ik => ∫ t in (0:ℝ)..2*Real.pi, T ik t)
      (∫ t in (0:ℝ)..2*Real.pi, f t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun ik _ => ‖W ik‖)
    · intro ik
      exact (show Continuous (T ik) by dsimp [T,phase]; fun_prop).aestronglyMeasurable
    · intro ik
      filter_upwards with t ht
      simp [T,norm_phase]
    · exact Filter.Eventually.of_forall fun _ _ => hw
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ => fourier_point c n t
  have term (ik : ℕ × ℕ) :
      (∫ t in (0:ℝ)..2*Real.pi, T ik t) = if ik.1 = ik.2+n then W ik*(2*Real.pi:ℂ) else 0 := by
    dsimp only [T]
    rw [intervalIntegral.integral_const_mul,integral_phase]
    have hz : (ik.1:ℤ)-ik.2-n=0 ↔ ik.1=ik.2+n := by omega
    by_cases mask : ik.1=ik.2+n <;> simp [hz,mask]
  let e : ℕ → ℕ × ℕ := fun k => (k+n,k)
  have inj : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have ho (ik : ℕ × ℕ) (he : ik ∉ Set.range e) : (∫ t in (0:ℝ)..2*Real.pi, T ik t) = 0 := by
    rw [term, if_neg]
    intro hh
    exact he ⟨ik.2,Prod.ext hh.symm rfl⟩
  have he := (inj.hasSum_iff ho).mpr hI
  apply he.congr_fun
  intro k
  simp only [Function.comp_apply, term, e, if_true, W]

/-- Integer-order classical Bessel functions are bounded by one on the real axis. -/
theorem integer_classical_bound (c : ℝ) (n : ℕ) :
    |∑' k : ℕ, (-1:ℝ)^k * c^(n+2*k) /
      ((k.factorial:ℝ)*(k+n).factorial)| ≤ 1 := by
  let s : ℝ := ∑' k : ℕ, (-1:ℝ)^k*c^(n+2*k)/((k.factorial:ℝ)*(k+n).factorial)
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hs : (s:ℂ)*(2*Real.pi) = ∫ t in (0:ℝ)..2*Real.pi, f t := by
    rw [← (integrated_diagonal c n).tsum_eq, tsum_mul_right]
    congr 1
    dsimp [s]
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    push_cast
    simp only [expCoeff, ofReal_neg]
    rw [show (-(c:ℂ))=(-1)*c by ring, mul_pow, pow_add, pow_add,
      show 2*k=k+k by omega, pow_add]
    ring
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (C:=1) (f:=f) (fun t _ => le_of_eq (norm_point c n t))
  rw [← hs, norm_mul, ← Complex.ofReal_ofNat (n:=2), ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, sub_zero,
    abs_of_pos Real.two_pi_pos, one_mul] at bound
  change |s| ≤ 1
  exact (mul_le_mul_iff_left₀ Real.two_pi_pos).mp (by simpa [mul_comm] using bound)

end OMA.DaviesAmplitude

open MeasureTheory
open scoped Real
namespace OMA.DaviesAmplitude

theorem cos_moment (s : ℕ) :
    (2 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi/2, Real.cos t ^ s) =
      (s.factorial : ℝ) / (2^s * (Real.Gamma ((s : ℝ)/2 + 1))^2) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    simp [Real.pi_ne_zero]
  | one =>
    have hg := Real.Gamma_add_one (by norm_num : (1/2 : ℝ) ≠ 0)
    rw [Real.Gamma_one_half_eq] at hg
    simp only [pow_one, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero,
      mul_one, Nat.factorial_one, Nat.cast_one, hg, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp
  | more n ih _ =>
    have hstep :
        (∫ t in (0 : ℝ)..Real.pi/2, Real.cos t ^ (n+2)) =
          ((n:ℝ)+1)/((n:ℝ)+2) * ∫ t in (0 : ℝ)..Real.pi/2, Real.cos t ^ n := by
      rw [integral_cos_pow n]
      simp
    have hg : Real.Gamma (((n+2:ℕ):ℝ) / 2 + 1) =
        ((n:ℝ) / 2 + 1) * Real.Gamma ((n:ℝ) / 2 + 1) := by
      rw [show ((n+2:ℕ):ℝ) / 2 = (n:ℝ)/2+1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hstep, mul_left_comm, ih, hg, Nat.factorial_succ (n+1), Nat.factorial_succ n, pow_add]
    push_cast
    have hn : (n:ℝ)+2 ≠ 0 := by positivity
    have hn' : (n:ℝ)/2+1 ≠ 0 := by positivity
    have gne := (Real.Gamma_pos_of_pos (by positivity : 0 < (n:ℝ) / 2 + 1)).ne'
    field_simp [hn, hn', gne]
    ring
end OMA.DaviesAmplitude


open MeasureTheory
namespace OMA.DaviesAmplitude

/-- Termwise integration of the integer-order factorial series on the cosine arc. -/
theorem integral_cos_series (m : ℕ) (x : ℝ) :
    (∑' k : ℕ, ((-1 : ℝ)^k * x^(m+2*k) / ((k.factorial : ℝ) * (m+k).factorial)) *
      ((2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2, Real.cos t ^ (m+2*k))) =
    (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2,
      ∑' k : ℕ, (-1 : ℝ)^k * (x*Real.cos t)^(m+2*k) /
        ((k.factorial : ℝ) * (m+k).factorial) := by
  let a : ℕ → ℝ := fun k => (-1 : ℝ)^k * x^(m+2*k) /
    ((k.factorial : ℝ) * (m+k).factorial)
  let b : ℕ → ℝ := fun k => |x|^m * ((|x|^2)^k / (k.factorial : ℝ))
  let F : ℕ → ℝ → ℝ := fun k t => a k * Real.cos t ^ (m+2*k)
  have sb : Summable b := (Real.summable_pow_div_factorial (|x|^2)).mul_left (|x|^m)
  have dom (k : ℕ) (t : ℝ) : ‖F k t‖ ≤ b k := by
    have cos_le : |Real.cos t| ^ (m+2*k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr
      ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩)
    have fac : (1:ℝ) ≤ (m+k).factorial := by exact_mod_cast Nat.factorial_pos (m+k)
    calc
      ‖F k t‖ = |a k| * |Real.cos t|^(m+2*k) := by simp [F, Real.norm_eq_abs]
      _ ≤ |a k| * 1 := mul_le_mul_of_nonneg_left cos_le (abs_nonneg _)
      _ = (|x|^(m+2*k) / k.factorial) / (m+k).factorial := by
        simp [a, abs_div, abs_mul, abs_pow, div_div]
      _ ≤ |x|^(m+2*k) / k.factorial := div_le_self (by positivity) fac
      _ = b k := by rw [pow_add, pow_mul]; dsimp [b]; ring
  have hi : HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..Real.pi/2, F k t)
      (∫ t in (0 : ℝ)..Real.pi/2, ∑' k : ℕ, F k t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => b k)
    · intro k
      exact (show Continuous (F k) by dsimp [F]; fun_prop).aestronglyMeasurable
    · exact fun k => Filter.Eventually.of_forall fun t _ => dom k t
    · exact Filter.Eventually.of_forall fun _ _ => sb
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ => (sb.of_norm_bounded fun k => dom k t).hasSum
  calc
    _ = (2/Real.pi) * ∑' k : ℕ, ∫ t in (0:ℝ)..Real.pi/2, F k t := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul]
      dsimp only [a]
      ring
    _ = _ := by
      rw [hi.tsum_eq]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      apply tsum_congr
      intro k
      dsimp only [F, a]
      rw [mul_pow]
      ring
end OMA.DaviesAmplitude


open Finset Polynomial MeasureTheory
namespace OMA.DaviesProduct

theorem product_representation (m : ℕ) (x : ℝ) (hx : 0 < x) :
    (scaled ((m:ℝ)/2) (x/2))^2 =
      (2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi/2,
        ∑' k : ℕ, (-1 : ℝ)^k * (x*Real.cos t)^(m+2*k) /
          ((k.factorial : ℝ) * (m+k).factorial) := by
  rw [square_series m _ (by positivity),← OMA.DaviesAmplitude.integral_cos_series]
  apply tsum_congr
  intro k
  rw [OMA.DaviesAmplitude.cos_moment]
  have h : ((m+2*k:ℕ):ℝ)/2+1 = (m:ℝ)/2+k+1 := by push_cast; ring
  rw [h,div_pow]
  ring

theorem amplitude_bound (m : ℕ) (x : ℝ) (hx : 0 < x) :
    |∑' k : ℕ, (-(x^2)/4)^k/((k.factorial:ℝ)*(ascPochhammer ℝ k).eval ((m:ℝ)/2+1))|
      ≤ Real.Gamma ((m:ℝ)/2+1)*(2/x)^((m:ℝ)/2) := by
  let a := (m:ℝ)/2
  let F (t : ℝ) := ∑' k : ℕ, (-1:ℝ)^k*(x*Real.cos t)^(m+2*k) /
    ((k.factorial:ℝ)*(m+k).factorial)
  have hf (t : ℝ) : |F t| ≤ 1 := by
    simpa only [F,Nat.add_comm m] using OMA.DaviesAmplitude.integer_classical_bound (x*Real.cos t) m
  have hint : |∫ t in (0:ℝ)..Real.pi/2,F t| ≤ 1*|Real.pi/2-0| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=Real.pi/2) (C:=1) (f:=F) (fun t _ => by simpa only [Real.norm_eq_abs] using hf t)
  have hb : (scaled a (x/2))^2 ≤ 1 := by
    rw [product_representation m x hx]
    change 2/Real.pi * (∫ t in (0:ℝ)..Real.pi/2, F t) ≤ 1
    rw [sub_zero,abs_of_pos (by positivity : 0<Real.pi/2),one_mul] at hint
    calc
      _ ≤ 2/Real.pi * (Real.pi/2) := by
        apply mul_le_mul_of_nonneg_left ((le_abs_self _).trans hint) (by positivity)
      _ = 1 := by field_simp
  have absb := (sq_le_one_iff_abs_le_one _).mp hb
  rw [scaled_series _ _ (by dsimp [a]; positivity),abs_mul,abs_of_pos
    (div_pos (Real.rpow_pos_of_pos (by linarith : 0 < x/2) a) (Real.Gamma_pos_of_pos (by dsimp [a]; positivity)))] at absb
  have hG : 0 < Real.Gamma (a+1) := Real.Gamma_pos_of_pos (by dsimp [a]; positivity)
  have hpow : 0 < (x/2)^a := Real.rpow_pos_of_pos (by linarith) _
  have inv : (2/x)^a = ((x/2)^a)⁻¹ := by
    rw [show 2/x = (x/2)⁻¹ by ring, Real.inv_rpow (by linarith : 0 ≤ x/2)]
  change _ ≤ Real.Gamma (a+1)*(2/x)^a
  rw [inv,← div_eq_mul_inv]
  apply (le_div_iff₀ hpow).mpr
  rw [div_mul_eq_mul_div] at absb
  have h := (div_le_iff₀ hG).mp absb
  linarith only [h]

end OMA.DaviesProduct

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  apply DaviesBesselCertificate.main _ DaviesBesselCertificate.zero_counting_hypothesis
  refine ⟨5,?_⟩
  intro d hd x hx
  have h : ((d-2:ℕ):ℝ)/2=(d:ℝ)/2-1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  simpa only [h] using OMA.DaviesProduct.amplitude_bound (d-2) x hx
