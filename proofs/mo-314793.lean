import OMAStatements.S_mo_314793
import Mathlib

open Finset Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval BigOperators
open OMA.S_mo_314793

private noncomputable def tail (u : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), (Nat.choose (m+n+1) j : ℝ) * u^(m+n+1-j) * (1-u)^j

private noncomputable def nb (u : ℝ) (m j : ℕ) : ℝ :=
  (Nat.choose (j+m) m : ℝ) * (1-u)^j * u^(m+1)

private theorem tail_succ (u : ℝ) (m n : ℕ) :
    tail u m (n+1) = tail u m n + nb u m (n+1) := by
  let N := m+n+1
  let v := 1-u
  let a (j : ℕ) := (Nat.choose N j : ℝ) * u^(N-j) * v^j
  let f (j : ℕ) := (Nat.choose (N+1) j : ℝ) * u^(N+1-j) * v^j
  have hsum : ∑ j ∈ range (n+2), f j =
      ∑ j ∈ range (n+2), u * a j + ∑ j ∈ range (n+1), v * a j := by
    rw [sum_range_succ' f, sum_range_succ' (fun j => u * a j)]
    have h0 : f 0 = u * a 0 := by
      simp [f, a, pow_succ, mul_comm]
    rw [h0, add_assoc, add_comm (u * a 0), ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n+1 := mem_range.mp hj
    have hsub : N - j = N - (j+1) + 1 := by dsimp [N]; omega
    simp only [f, a, Nat.choose_succ_succ, Nat.cast_add]
    rw [show N+1-(j+1) = N-j by omega, hsub, pow_succ u (N-(j+1)),
      pow_succ v j]
    ring
  change ∑ j ∈ range (n+2), f j = (∑ j ∈ range (n+1), a j) + nb u m (n+1)
  rw [hsum, ← mul_sum, ← mul_sum, sum_range_succ a]
  have hlast : u * a (n+1) = nb u m (n+1) := by
    have hsub : N - (n+1) = m := by dsimp [N]; omega
    have hchoose : N.choose (n+1) = N.choose m :=
      Nat.choose_symm_of_eq_add (show N = (n+1) + m by dsimp [N]; omega)
    simp only [a, hsub, hchoose, nb, v, pow_succ u m]
    rw [show n+1+m = N by dsimp [N]; omega]
    ring
  rw [mul_add, hlast]
  dsimp [v]
  ring

private theorem tail_eq_nb (u : ℝ) (m n : ℕ) :
    tail u m n = ∑ j ∈ range (n+1), nb u m j := by
  induction n with
  | zero =>
    simp [tail, nb]
  | succ n ih => rw [tail_succ, ih, sum_range_succ (nb u m) (n+1)]

private theorem wins_eq_tail (u : ℝ) (m n : ℕ) :
    (∑ j ∈ range (n+1), (Nat.choose (m+n+1) (m+1+j) : ℝ) *
      u^(m+1+j) * (1-u)^(n-j)) = tail u m n := by
  unfold tail
  rw [← sum_range_reflect (fun j => (Nat.choose (m+n+1) j : ℝ) *
    u^(m+n+1-j) * (1-u)^j) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have := mem_range.mp hj; omega
  have hchoose : (m+n+1).choose (m+1+j) = (m+n+1).choose (n-j) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hchoose, show n+1-1-j = n-j by omega, show m+n+1-(n-j) = m+1+j by omega]

private theorem wins_eq_nb (u : ℝ) (i j : ℕ) :
    winsGivenCounts u i j = ∑ l ∈ range (2*j+1), nb u (2*i) l := by
  exact (wins_eq_tail u (2*i) (2*j)).trans (tail_eq_nb u (2*i) (2*j))

private theorem nb_summable {u : ℝ} (hu : ‖1-u‖ < 1) (m : ℕ) : Summable (nb u m) := by
  change Summable (fun j => (Nat.choose (j+m) m : ℝ) * (1-u)^j * u^(m+1))
  exact (summable_choose_mul_geometric_of_norm_lt_one m hu).mul_right (u^(m+1))

private theorem nb_tsum {u : ℝ} (hu : 0 < u) (hu' : u < 1) (m : ℕ) :
    ∑' j, nb u m j = 1 := by
  have hv : ‖1-u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu')]; linarith
  change (∑' j, (Nat.choose (j+m) m : ℝ) * (1-u)^j * u^(m+1)) = 1
  rw [tsum_mul_right, tsum_choose_mul_geometric_of_norm_lt_one m hv,
    show 1 - (1-u) = u by ring, one_div, inv_mul_cancel₀ (pow_ne_zero _ hu.ne')]

private theorem tail_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (m n : ℕ) : 0 ≤ tail u m n := by
  rw [tail_eq_nb]
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hu') _))
    (pow_nonneg hu _)

private theorem tail_le_one {u : ℝ} (hu : 0 < u) (hu' : u < 1) (m n : ℕ) :
    tail u m n ≤ 1 := by
  have hv : ‖1-u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu')]; linarith
  rw [tail_eq_nb, ← nb_tsum hu hu' m]
  apply (nb_summable hv m).sum_le_tsum
  intro j _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hu'.le) _))
    (pow_nonneg hu.le _)

-- The negative-binomial coefficients combine with a geometric series by the Cauchy product.
private theorem tail_tsum_right {u s : ℝ} (hu : 0 < u) (hu' : u < 1) (hs : ‖s‖ < 1)
    (m : ℕ) :
    (∑' n, s^n * tail u m n) = ((u / (1-(1-u)*s))^(m+1)) / (1-s) := by
  let f (j : ℕ) := (Nat.choose (j+m) m : ℝ) * ((1-u)*s)^j * u^(m+1)
  have hv : ‖(1-u)*s‖ < 1 := by
    rw [norm_mul, Real.norm_eq_abs (1-u), abs_of_pos (sub_pos.mpr hu')]
    nlinarith [norm_nonneg s]
  have hf : Summable f := (summable_choose_mul_geometric_of_norm_lt_one m hv).mul_right _
  have hg := (hasSum_geometric_of_norm_lt_one hs).summable
  calc
    _ = ∑' n : ℕ, ∑ j ∈ range (n+1), f j * s^(n-j) := by
      apply tsum_congr
      intro n
      rw [tail_eq_nb, mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := by have := mem_range.mp hj; omega
      dsimp [f, nb]
      rw [mul_pow]
      have he : s^n = s^j*s^(n-j) := by rw [← pow_add, Nat.add_sub_of_le hj']
      rw [he]
      ring
    _ = (∑' j, f j) * (∑' k : ℕ, s^k) := by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.norm hg.norm]
      apply tsum_congr
      intro n
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f j * s^k) n).symm
    _ = _ := by
      dsimp [f]
      rw [tsum_mul_right, tsum_choose_mul_geometric_of_norm_lt_one m hv,
        tsum_geometric_of_norm_lt_one hs, div_pow]
      ring

private theorem tail_tsum {u r s : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, r^m * s^n * tail u m n) =
      u / ((1-s) * (1-u*r-(1-u)*s)) := by
  let z := u / (1-(1-u)*s)
  have h₁ : s < 1 := (le_abs_self s).trans_lt (by simpa [Real.norm_eq_abs] using hs)
  have hden : u < 1-(1-u)*s := by nlinarith
  have hz : 0 < z := div_pos hu (hu.trans hden)
  have hz' : z < 1 := (div_lt_one (hu.trans hden)).mpr hden
  have hrz : ‖r*z‖ < 1 := by
    rw [norm_mul, Real.norm_eq_abs z, abs_of_pos hz]
    nlinarith [norm_nonneg r]
  have hcos : 1-u*r-(1-u)*s ≠ 0 := by
    have hr' : r < 1 := (le_abs_self r).trans_lt (by simpa [Real.norm_eq_abs] using hr)
    have hp : 0 < 1-u*r-(1-u)*s := by nlinarith
    exact hp.ne'
  calc
    _ = ∑' m : ℕ, r^m * (z^(m+1) / (1-s)) := by
      apply tsum_congr
      intro m
      simp_rw [mul_assoc, tsum_mul_left, tail_tsum_right hu hu' hs m]
      rfl
    _ = (z / (1-s)) * ∑' m : ℕ, (r*z)^m := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      rw [pow_succ, mul_pow]
      ring
    _ = _ := by
      rw [tsum_geometric_of_norm_lt_one hrz]
      have hs' : 1-s ≠ 0 := sub_ne_zero.mpr h₁.ne'
      have hN : 1-(1-u)*s ≠ 0 := (hu.trans hden).ne'
      have he : 1-r*z = (1-u*r-(1-u)*s)/(1-(1-u)*s) := by
        dsimp [z]
        field_simp [hN]
        ring
      rw [he]
      dsimp [z]
      field_simp [hN, hs', hcos]

private noncomputable def semicircle (x : ℝ) : ℝ := Real.sqrt (1-x^2)

private noncomputable def moment (n : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^n * semicircle x

private theorem semicircle_continuous : Continuous semicircle := by
  unfold semicircle
  fun_prop

private theorem moment_odd (n : ℕ) : moment (2*n+1) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (a := (-1 : ℝ)) (b := 1) (fun x => x^(2*n+1) * semicircle x)
  have he (x : ℝ) : (-x)^(2*n+1) * semicircle (-x) =
      -(x^(2*n+1) * semicircle x) := by
    simp only [semicircle, neg_sq]
    rw [pow_succ (-x), pow_succ x, pow_mul, neg_sq, ← pow_mul]
    ring
  simp only [he, neg_neg, intervalIntegral.integral_neg] at h
  change -moment (2*n+1) = moment (2*n+1) at h
  linarith

-- Integration by parts gives the semicircle moments used in the Catalan expansion.
private theorem moment_recurrence (n : ℕ) :
    (n+4 : ℝ) * moment (n+2) = (n+1 : ℝ) * moment n := by
  let f (x : ℝ) := x^(n+1)
  let g (x : ℝ) := (1-x^2) * semicircle x
  let f' (x : ℝ) := (n+1 : ℝ) * x^n
  let g' (x : ℝ) := -3*x*semicircle x
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := (continuous_const.sub (continuous_id.pow 2)).mul semicircle_continuous
  have hf' : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt f (f' x) x := by
    intro x _
    simpa [f, f', Nat.cast_add] using hasDerivAt_pow (n+1) x
  have hg' : ∀ x ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt g (g' x) x := by
    intro x hx
    norm_num at hx
    have hx' : 0 < 1-x^2 := by nlinarith [mul_pos (by linarith : 0 < 1+x) (by linarith : 0 < 1-x)]
    have ht : HasDerivAt (fun y : ℝ => 1-y^2) (-2*x) x := by
      simpa only [Nat.reduceSub, Nat.cast_ofNat, pow_one, neg_mul] using
        (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have hh := ht.mul ((Real.hasDerivAt_sqrt hx'.ne').comp x ht)
    have hs : 0 < semicircle x := Real.sqrt_pos.2 hx'
    have hsq : semicircle x ^ 2 = 1-x^2 := Real.sq_sqrt hx'.le
    change HasDerivAt g ((-2*x)*semicircle x +
      (1-x^2) * ((1/(2*semicircle x)) * (-2*x))) x at hh
    have he : (-2*x)*semicircle x + (1-x^2) * ((1/(2*semicircle x)) * (-2*x)) =
        -3*x*semicircle x := by
      rw [← hsq]
      field_simp [hs.ne']
      ring
    rw [he] at hh
    exact hh
  have hfi : IntervalIntegrable f' volume (-1 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    dsimp [f']
    fun_prop
  have hgi : IntervalIntegrable g' volume (-1 : ℝ) 1 := by
    exact (((continuous_const.mul continuous_id).mul semicircle_continuous).intervalIntegrable _ _)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.continuousOn hg.continuousOn hf' hg' hfi hgi
  have hl : (∫ x in (-1 : ℝ)..1, f x * g' x) = -3 * moment (n+2) := by
    rw [moment, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    dsimp [f, g']
    rw [pow_succ x (n+1)]
    ring
  have hr : (∫ x in (-1 : ℝ)..1, f' x * g x) =
      (n+1 : ℝ) * (moment n - moment (n+2)) := by
    have hi (k : ℕ) : IntervalIntegrable (fun x => x^k*semicircle x) volume (-1 : ℝ) 1 :=
      ((continuous_id.pow k).mul semicircle_continuous).intervalIntegrable _ _
    rw [moment, moment, ← intervalIntegral.integral_sub (hi n) (hi (n+2)),
      ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    dsimp [f', g]
    rw [pow_add]
    ring
  rw [hl, hr] at hparts
  norm_num [f, g, semicircle] at hparts
  linarith

private theorem catalan_step (n : ℕ) :
    (n+2 : ℝ) * (catalan (n+1) : ℝ) = 2 * (2*n+1 : ℝ) * (catalan n : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n+1), ← succ_mul_catalan_eq_centralBinom n] at h
  have hc : (n+1 : ℝ) * ((n+2 : ℝ) * (catalan (n+1) : ℝ)) =
      2 * (2*n+1 : ℝ) * ((n+1 : ℝ) * (catalan n : ℝ)) := by exact_mod_cast h
  apply mul_left_cancel₀ (show (n+1 : ℝ) ≠ 0 by positivity)
  calc
    _ = _ := hc
    _ = _ := by ring

private theorem moment_even (n : ℕ) : moment (2*n) = (Real.pi/2) * (catalan n : ℝ) / 4^n := by
  induction n with
  | zero => simpa [moment, semicircle] using integral_sqrt_one_sub_sq
  | succ n ih =>
    have h := moment_recurrence (2*n)
    rw [ih] at h
    push_cast at h
    rw [show 2*(n+1) = 2*n+2 by omega, pow_succ]
    have hc := catalan_step n
    apply (mul_left_cancel₀ (show (2*(n : ℝ)+4) ≠ 0 by positivity))
    refine h.trans ?_
    have hp : (4 : ℝ)^n ≠ 0 := by positivity
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * Real.pi) hc]

private noncomputable def intervalMeasure : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)

private instance : IsFiniteMeasure intervalMeasure := by
  unfold intervalMeasure
  infer_instance

private theorem interval_measure_ae : ∀ᵐ x ∂intervalMeasure, x ∈ Icc (-1 : ℝ) 1 :=
  (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono Ioc_subset_Icc_self

private theorem integral_interval_eq (f : ℝ → ℝ) :
    (∫ x, f x ∂intervalMeasure) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rfl

private theorem integral_hasSum_with_bound {α ι : Type*} [MeasurableSpace α]
    [Countable ι] (μ : Measure α) [IsFiniteMeasure μ] (f : ι → α → ℝ) (b : ι → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hb : Summable b)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ b i) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) := by
  have hi (i : ι) : Integrable (f i) μ :=
    (integrable_const (b i)).mono' (hf i) (hbound i)
  apply hasSum_integral_of_summable_integral_norm hi
  apply ((hb.mul_left (μ.real univ)).of_nonneg_of_le _ _)
  · intro i
    exact integral_nonneg fun _ => norm_nonneg _
  · intro i
    have hc := integral_mono_ae (hi i).norm (integrable_const (b i)) (hbound i)
    simpa only [MeasureTheory.integral_const, smul_eq_mul] using hc

private noncomputable def density (p x : ℝ) : ℝ := (2*p/Real.pi) * semicircle x

private theorem density_continuous (p : ℝ) : Continuous (density p) :=
  continuous_const.mul semicircle_continuous

private theorem density_nonneg {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : 0 ≤ density p x := by
  unfold density semicircle
  positivity

private theorem density_bound {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    ‖density p x‖ ≤ 2*p/Real.pi := by
  rw [Real.norm_of_nonneg (density_nonneg hp x)]
  have hs : semicircle x ≤ 1 := by
    simpa only [semicircle, Real.sqrt_one] using
      (Real.sqrt_le_sqrt (show 1-x^2 ≤ 1 from sub_le_self _ (sq_nonneg x)))
  exact mul_le_of_le_one_right (by positivity) hs

private noncomputable def dm (p d : ℝ) (n : ℕ) : ℝ :=
  ∫ x, density p x * (d*x)^n ∂intervalMeasure

private theorem dm_eq (p d : ℝ) (n : ℕ) : dm p d n = (2*p/Real.pi) * d^n * moment n := by
  rw [dm, integral_interval_eq, moment, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp only [density, mul_pow]
  ring

private theorem dm_odd (p d : ℝ) (n : ℕ) : dm p d (2*n+1) = 0 := by
  rw [dm_eq, moment_odd, mul_zero]

private theorem hitMass_catalan (p : ℝ) (n : ℕ) :
    hitMass p n = (catalan n : ℝ) * p * (p*(1-p))^n := by
  have h : ((n : ℝ)+1) * (catalan n : ℝ) = (Nat.choose (2*n) n : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold hitMass
  push_cast
  rw [← h, mul_div_cancel_left₀ _ (show (n : ℝ)+1 ≠ 0 by positivity),
    pow_succ p n, mul_pow]
  ring

private theorem dm_even (p d : ℝ) (hd : d^2 = 4*p*(1-p)) (n : ℕ) :
    dm p d (2*n) = hitMass p n := by
  rw [dm_eq, moment_even, hitMass_catalan, pow_mul d 2 n, hd, mul_assoc (4 : ℝ) p,
    mul_pow (4 : ℝ)]
  have h4 : (4 : ℝ)^n ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, h4]

private noncomputable def cauchy (p d c : ℝ) : ℝ :=
  ∫ x, density p x / (c-d*x) ∂intervalMeasure

private theorem integral_cauchy_series {p d c : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hc : d < c) :
    HasSum (fun n : ℕ => dm p d n / c^(n+1)) (cauchy p d c) := by
  have hc' : 0 < c := hd.trans_lt hc
  have hr : ‖d/c‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hd hc'.le)]
    exact (div_lt_one hc').mpr hc
  let f (n : ℕ) (x : ℝ) := density p x / c * ((d/c)*x)^n
  let b (n : ℕ) := (2*p/Real.pi/c) * (d/c)^n
  have hfb : ∀ n, ∀ᵐ x ∂intervalMeasure, ‖f n x‖ ≤ b n := by
    intro n
    filter_upwards [interval_measure_ae] with x hx
    have hx' : ‖x‖ ≤ 1 := by rwa [Real.norm_eq_abs, abs_le]
    have hdc : 0 ≤ d/c := div_nonneg hd hc'.le
    change ‖density p x / c * ((d/c)*x)^n‖ ≤ (2*p/Real.pi/c) * (d/c)^n
    rw [norm_mul, norm_div, norm_pow, norm_mul, Real.norm_of_nonneg hdc,
      Real.norm_of_nonneg hc'.le]
    exact mul_le_mul (div_le_div_of_nonneg_right (density_bound hp x) hc'.le)
      (pow_le_pow_left₀ (mul_nonneg hdc (norm_nonneg x))
        (mul_le_of_le_one_right hdc hx') _) (pow_nonneg (mul_nonneg hdc (norm_nonneg x)) _)
      (by positivity)
  have hf (n : ℕ) : Continuous (f n) :=
    ((density_continuous p).div_const c).mul ((continuous_const.mul continuous_id).pow n)
  have hsum := integral_hasSum_with_bound intervalMeasure f b
    (fun n => (hf n).aestronglyMeasurable) ((hasSum_geometric_of_norm_lt_one hr).summable.mul_left _)
    hfb
  have hpoint : ∀ᵐ x ∂intervalMeasure, (∑' n, f n x) = density p x / (c-d*x) := by
    filter_upwards [interval_measure_ae] with x hx
    have hx' : ‖x‖ ≤ 1 := by rwa [Real.norm_eq_abs, abs_le]
    have hx'' : ‖(d/c)*x‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx').trans_lt hr
    have hpos : 0 < c-d*x := by
      have hdx : d*x ≤ d := mul_le_of_le_one_right hd hx.2
      linarith
    have hn : 1-(d/c)*x = (c-d*x)/c := by field_simp [hc'.ne']
    dsimp [f]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hx'', hn]
    field_simp [hc'.ne', hpos.ne']
  rw [integral_congr_ae hpoint] at hsum
  change HasSum (fun n => ∫ x, f n x ∂intervalMeasure) (cauchy p d c) at hsum
  have he (n : ℕ) : (∫ x, f n x ∂intervalMeasure) = dm p d n / c^(n+1) := by
    rw [dm, div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
    congr 1
    funext x
    dsimp [f]
    rw [show d/c*x = (d*x)/c by ring, div_pow, pow_succ c n]
    field_simp [hc'.ne']
  simpa only [he] using hsum

private theorem cauchy_series {p d c : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hc : d < c)
    (hdp : d^2 = 4*p*(1-p)) :
    HasSum (fun n : ℕ => hitMass p n / c^(2*n+1)) (cauchy p d c) := by
  have hs := integral_cauchy_series hp hd hc
  have hinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  have he : Summable (fun n : ℕ => dm p d (2*n)/c^(2*n+1)) :=
    hs.summable.comp_injective hinj
  have ho : Summable (fun n : ℕ => dm p d (2*n+1)/c^((2*n+1)+1)) := by
    simp only [dm_odd, zero_div, summable_zero]
  have ht := tsum_even_add_odd (f := fun n : ℕ => dm p d n / c^(n+1)) he ho
  simp only [dm_odd, zero_div, tsum_zero, add_zero, hs.tsum_eq, dm_even p d hdp] at ht
  have he' : Summable (fun n : ℕ => hitMass p n / c^(2*n+1)) := by
    simpa only [dm_even p d hdp] using he
  rw [← ht]
  exact he'.hasSum

private theorem cauchy_quadratic {p d c : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hc : d < c)
    (hdp : d^2 = 4*p*(1-p)) :
    (1-p) * (cauchy p d c)^2 = c * cauchy p d c - p := by
  let w (n : ℕ) := hitMass p n / c^(2*n+1)
  let t := p*(1-p)/c^2
  have hc' : c ≠ 0 := (hd.trans_lt hc).ne'
  have hs : HasSum w (cauchy p d c) := cauchy_series hp hd hc hdp
  have hw (n : ℕ) : w n = (p/c) * (catalan n : ℝ) * t^n := by
    dsimp [w,t]
    rw [hitMass_catalan, pow_succ c (2*n), pow_mul c 2 n, div_pow]
    field_simp [hc']
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.summable.norm hs.summable.norm
  rw [hs.tsum_eq, ← pow_two] at hmul
  have hcoef (n : ℕ) :
      (1-p) * (∑ ij ∈ HasAntidiagonal.antidiagonal n, w ij.1 * w ij.2) = c * w (n+1) := by
    have he : (∑ ij ∈ HasAntidiagonal.antidiagonal n, w ij.1 * w ij.2) =
        ((p/c)^2 * t^n) * (catalan (n+1) : ℝ) := by
      rw [catalan_succ', Nat.cast_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro ij hij
      have hsum : ij.1 + ij.2 = n := HasAntidiagonal.mem_antidiagonal.mp hij
      simp only [hw, Nat.cast_mul]
      rw [← hsum, pow_add]
      ring
    rw [he, hw (n+1), pow_succ t n]
    dsimp [t]
    field_simp [hc']
  have hz : w 0 = p/c := by simp [hw]
  calc
    _ = (1-p) * ∑' n, ∑ ij ∈ HasAntidiagonal.antidiagonal n, w ij.1 * w ij.2 := by rw [← hmul]
    _ = c * ∑' n : ℕ, w (n+1) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr hcoef
    _ = _ := by
      have h := hs.summable.tsum_eq_zero_add
      rw [hs.tsum_eq, hz] at h
      rw [show (∑' n : ℕ, w (n+1)) = cauchy p d c - p/c by linarith]
      field_simp [hc']

private theorem cauchy_integrable {p d c : ℝ} (hd : 0 ≤ d) (hc : d < c) :
    Integrable (fun x => density p x / (c-d*x)) intervalMeasure := by
  have hf : ContinuousOn (fun x => density p x / (c-d*x)) [[(-1 : ℝ), 1]] := by
    refine (density_continuous p).continuousOn.div ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hx' : d*x ≤ d := mul_le_of_le_one_right hd hx.2
      exact (show 0 < c-d*x by linarith).ne'
  exact (hf.intervalIntegrable).1

private theorem cauchy_anti {p d c e : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hc : d < c) (hce : c ≤ e) : cauchy p d e ≤ cauchy p d c := by
  apply integral_mono_ae (cauchy_integrable hd (hc.trans_le hce)) (cauchy_integrable hd hc)
  filter_upwards [interval_measure_ae] with x hx
  have hx' : d*x ≤ d := mul_le_of_le_one_right hd hx.2
  exact div_le_div_of_nonneg_left (density_nonneg hp x) (by linarith) (by linarith)

private theorem cauchy_value {p d c : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hd : 0 ≤ d)
    (hc : d < c) (hdp : d^2 = 4*p*(1-p)) :
    cauchy p d c = (c-Real.sqrt (c^2-d^2))/(2*(1-p)) := by
  let s (x : ℝ) := 2*(1-p)*cauchy p d x-x
  have hsq (x : ℝ) (hx : d < x) : s x ^ 2 = x^2-d^2 := by
    dsimp [s]
    have hq := cauchy_quadratic hp hd hx hdp
    linear_combination 4*(1-p)*hq + hdp
  have hn : s c ≤ 0 := by
    by_contra! hcpos
    let e := (d+c)/2
    have he : d < e := by dsimp [e]; linarith
    have hec : e < c := by dsimp [e]; linarith
    have hanti := cauchy_anti hp hd he hec.le
    have hmul := mul_le_mul_of_nonneg_left hanti (show 0 ≤ 2*(1-p) by linarith)
    have hslt : s c < s e := by dsimp [s]; linarith
    have hz1 : 0 < s e - s c := sub_pos.mpr hslt
    have hz2 : 0 < s e + s c := add_pos (hcpos.trans hslt) hcpos
    have hsc : s c ^ 2 < s e ^ 2 := by nlinarith [mul_pos hz1 hz2]
    rw [hsq _ hc, hsq _ he] at hsc
    have hz3 : 0 < c-e := sub_pos.mpr hec
    have hz4 : 0 < c+e := add_pos (hd.trans_lt hc) (hd.trans_lt he)
    nlinarith [mul_pos hz3 hz4]
  have hroot : Real.sqrt (c^2-d^2) = -s c := by
    rw [← hsq c hc, Real.sqrt_sq_eq_abs, abs_of_nonpos hn]
  rw [hroot, eq_div_iff (show 2*(1-p) ≠ 0 by linarith)]
  dsimp [s]
  ring

private theorem cauchy_one {p d : ℝ} (hp : 1/2 < p) (hp' : p < 1) (hd : 0 ≤ d)
    (hd' : d < 1) (hdp : d^2 = 4*p*(1-p)) : cauchy p d 1 = 1 := by
  rw [cauchy_value (by linarith : 0 ≤ p) hp' hd hd' hdp]
  have hsq : (1 : ℝ)^2-d^2 = (2*p-1)^2 := by rw [hdp]; ring
  rw [hsq, Real.sqrt_sq (by linarith : 0 ≤ 2*p-1)]
  exact (div_eq_one_iff_eq (show 2*(1-p) ≠ 0 by linarith)).mpr (by ring)

private noncomputable def pairMeasure : Measure (ℝ × ℝ) := intervalMeasure.prod intervalMeasure

private instance : IsFiniteMeasure pairMeasure := by
  unfold pairMeasure
  infer_instance

private theorem box_ae :
    ∀ᵐ x ∂pairMeasure, x.1 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1 := by
  refine (Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ =>
    x.1 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc (-1 : ℝ) 1) ?_).mpr ?_
  · exact (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  · filter_upwards [interval_measure_ae] with x hx
    exact interval_measure_ae.mono fun y hy => ⟨hx, hy⟩

private theorem restrict_norm_pow {d : ℝ} (hd : 0 ≤ d) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) : ‖(d*x)^n‖ ≤ d^n := by
  have hx' : ‖x‖ ≤ 1 := by rwa [Real.norm_eq_abs, abs_le]
  rw [norm_pow, norm_mul, Real.norm_of_nonneg hd]
  exact pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _)) (mul_le_of_le_one_right hd hx') _

private theorem times_geom_summable {d : ℝ} (hd : ‖d‖ < 1) (C : ℝ) :
    Summable (fun ij : ℕ × ℕ => C * (d^ij.1 * d^ij.2)) := by
  have h := (hasSum_geometric_of_norm_lt_one hd).summable.norm
  exact (summable_mul_of_summable_norm h h).mul_left C

private theorem tsum_even_only (f : ℕ → ℝ) (hs : Summable f)
    (hodd : ∀ i, f (2*i+1) = 0) : (∑' i, f i) = ∑' i : ℕ, f (2*i) := by
  have hE : Function.Injective (fun i : ℕ => 2*i) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  have hO : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have he : Summable (fun i : ℕ => f (2*i)) := hs.comp_injective hE
  have ho : Summable (fun i : ℕ => f (2*i+1)) := hs.comp_injective hO
  have h := tsum_even_add_odd (f := f) he ho
  simpa only [hodd, tsum_zero, add_zero] using h.symm

private theorem even_rows {a : ℕ × ℕ → ℝ} (ha : Summable a)
    (h1 : ∀ i j, a (2*i+1,j) = 0) (h2 : ∀ i j, a (i,2*j+1) = 0) :
    (∑' ij, a ij) = ∑' i : ℕ, ∑' j : ℕ, a (2*i,2*j) := by
  have ho : ∀ i : ℕ, (∑' j : ℕ, a (2*i+1,j)) = 0 := by
    intro i
    simp only [h1, tsum_zero]
  rw [ha.tsum_prod, tsum_even_only _ ha.prod ho]
  exact tsum_congr fun i => tsum_even_only _ (ha.prod_factor (2*i)) (h2 (2*i))

private noncomputable def pairTerm (p d u : ℝ) (ij : ℕ × ℕ) (xy : ℝ × ℝ) : ℝ :=
  (density p xy.1 * (d*xy.1)^ij.1) * (density p xy.2 * (d*xy.2)^ij.2) * tail u ij.1 ij.2

private noncomputable def pairRational (p d u : ℝ) (xy : ℝ × ℝ) : ℝ :=
  density p xy.1 * density p xy.2 *
    (u / ((1-d*xy.2)*(1-u*(d*xy.1)-(1-u)*(d*xy.2))))

private theorem pairTerm_bound {p d u : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hu : 0 < u) (hu' : u < 1) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (ij : ℕ × ℕ) :
    ‖pairTerm p d u ij (x,y)‖ ≤ (2*p/Real.pi)^2 * (d^ij.1 * d^ij.2) := by
  let C : ℝ := 2*p/Real.pi
  rw [pairTerm, norm_mul, norm_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (tail_nonneg hu.le hu'.le ij.1 ij.2)]
  have hb₁ := mul_le_mul (density_bound hp x) (restrict_norm_pow hd hx ij.1)
    (norm_nonneg _) (by positivity : 0 ≤ C)
  have hb₂ := mul_le_mul (density_bound hp y) (restrict_norm_pow hd hy ij.2)
    (norm_nonneg _) (by positivity : 0 ≤ C)
  have hbb := mul_le_mul hb₁ hb₂ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (by positivity : 0 ≤ C) (pow_nonneg hd _))
  exact (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (tail_le_one hu hu' _ _)).trans
    (hbb.trans_eq (by ring))

private theorem rational_eq {p d u : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hd' : d < 1)
    (hu : 0 < u) (hu' : u < 1) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (∑' ij, pairTerm p d u ij (x,y)) = pairRational p d u (x,y) := by
  let C : ℝ := 2*p/Real.pi
  have hdn : ‖d‖ < 1 := by simpa only [Real.norm_of_nonneg hd] using hd'
  have hs : Summable (fun ij => pairTerm p d u ij (x,y)) :=
    (times_geom_summable hdn (C^2)).of_norm_bounded (pairTerm_bound hp hd hu hu' hx hy)
  have hr : ‖d*x‖ < 1 := (by simpa only [pow_one] using restrict_norm_pow hd hx 1 :
    ‖d*x‖ ≤ d).trans_lt hd'
  have ht : ‖d*y‖ < 1 := (by simpa only [pow_one] using restrict_norm_pow hd hy 1 :
    ‖d*y‖ ≤ d).trans_lt hd'
  calc
    _ = ∑' i : ℕ, ∑' j : ℕ, pairTerm p d u (i,j) (x,y) := hs.tsum_prod
    _ = density p x * density p y *
        (∑' i : ℕ, ∑' j : ℕ, (d*x)^i * (d*y)^j * tail u i j) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      simp only [pairTerm]
      ring
    _ = _ := by rw [tail_tsum hu hu' hr ht]; rfl

-- Uniform geometric bounds permit integrating the entire double series.
private theorem series_to_pair {p d u : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hd' : d < 1)
    (hdp : d^2 = 4*p*(1-p)) (hu : 0 < u) (hu' : u < 1) :
    (∑' i : ℕ, ∑' j : ℕ, hitMass p i * hitMass p j * winsGivenCounts u i j) =
      ∫ xy, pairRational p d u xy ∂pairMeasure := by
  have hdn : ‖d‖ < 1 := by simpa only [Real.norm_of_nonneg hd] using hd'
  have hbound (ij : ℕ × ℕ) : ∀ᵐ xy ∂pairMeasure,
      ‖pairTerm p d u ij xy‖ ≤ (2*p/Real.pi)^2 * (d^ij.1 * d^ij.2) := by
    filter_upwards [box_ae] with xy hxy
    exact pairTerm_bound hp hd hu hu' hxy.1 hxy.2 ij
  have hcont (ij : ℕ × ℕ) : Continuous (pairTerm p d u ij) := by
    exact ((((density_continuous p).comp continuous_fst).mul
      ((continuous_const.mul continuous_fst).pow ij.1)).mul
      (((density_continuous p).comp continuous_snd).mul
      ((continuous_const.mul continuous_snd).pow ij.2))).mul continuous_const
  have hs := integral_hasSum_with_bound pairMeasure (pairTerm p d u)
    (fun ij : ℕ × ℕ => (2*p/Real.pi)^2 * (d^ij.1 * d^ij.2))
    (fun ij => (hcont ij).aestronglyMeasurable) (times_geom_summable hdn _) hbound
  have hpoint : (fun xy => ∑' ij, pairTerm p d u ij xy) =ᵐ[pairMeasure] pairRational p d u := by
    filter_upwards [box_ae] with xy hxy
    exact rational_eq hp hd hd' hu hu' hxy.1 hxy.2
  rw [integral_congr_ae hpoint] at hs
  have hi (ij : ℕ × ℕ) : (∫ xy, pairTerm p d u ij xy ∂pairMeasure) =
      dm p d ij.1 * dm p d ij.2 * tail u ij.1 ij.2 := by
    simp only [pairTerm, MeasureTheory.integral_mul_const]
    change (∫ xy, (density p xy.1 * (d*xy.1)^ij.1) *
        (density p xy.2 * (d*xy.2)^ij.2) ∂intervalMeasure.prod intervalMeasure) * _ = _
    exact congrArg (fun r : ℝ => r * tail u ij.1 ij.2)
      (integral_prod_mul (fun x => density p x * (d*x)^ij.1)
        (fun y => density p y * (d*y)^ij.2))
  have hsum : Summable (fun ij : ℕ × ℕ => dm p d ij.1 * dm p d ij.2 * tail u ij.1 ij.2) := by
    simpa only [hi] using hs.summable
  have h := even_rows hsum
    (fun i j => by simp only [dm_odd, zero_mul])
    (fun i j => by simp only [dm_odd, mul_zero, zero_mul])
  rw [← hs.tsum_eq]
  simp only [hi]
  rw [h]
  simp only [dm_even p d hdp]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  rw [wins_eq_nb, tail_eq_nb]

private noncomputable def clockKernel (p d v : ℝ) (xy : ℝ × ℝ) : ℝ :=
  let y := 1-d*xy.2
  (density p xy.2 / y) * (density p xy.1 / (1+y/v-d*xy.1))

private theorem clockKernel_integrable {p d v : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hd' : d < 1) (hv : 0 < v) : Integrable (clockKernel p d v) pairMeasure := by
  let C : ℝ := 2*p/Real.pi/(1-d)
  have hmeas : Measurable (clockKernel p d v) := by
    unfold clockKernel density semicircle
    fun_prop
  refine (integrable_const (C^2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [box_ae] with xy hxy
  have hdx : d*xy.1 ≤ d := mul_le_of_le_one_right hd hxy.1.2
  have hdy : d*xy.2 ≤ d := mul_le_of_le_one_right hd hxy.2.2
  have hb : 0 < 1-d := sub_pos.mpr hd'
  have hy : 0 < 1-d*xy.2 := by linarith
  have hpos : 0 ≤ (1-d*xy.2)/v := div_nonneg hy.le hv.le
  have h₁ : 1-d ≤ 1-d*xy.2 := by linarith
  have h₂ : 1-d ≤ 1+(1-d*xy.2)/v-d*xy.1 := by linarith
  change ‖(density p xy.2 / (1-d*xy.2)) *
    (density p xy.1 / (1+(1-d*xy.2)/v-d*xy.1))‖ ≤ C^2
  rw [norm_mul, norm_div, norm_div, Real.norm_of_nonneg hy.le,
    Real.norm_of_nonneg (hb.le.trans h₂), pow_two C]
  have hC : 0 ≤ 2*p/Real.pi := by positivity
  have ha₁ := (div_le_div_of_nonneg_right (density_bound hp xy.2) hy.le).trans
    (div_le_div_of_nonneg_left hC hb h₁)
  have ha₂ := (div_le_div_of_nonneg_right (density_bound hp xy.1) (hb.le.trans h₂)).trans
    (div_le_div_of_nonneg_left hC hb h₂)
  exact mul_le_mul ha₁ ha₂ (div_nonneg (norm_nonneg _) (hb.le.trans h₂)) (div_nonneg hC hb.le)

private theorem clockKernel_eq {p d v : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (hv : 0 < v) :
    pairRational p d (v/(1+v)) =ᵐ[pairMeasure] clockKernel p d v := by
  filter_upwards [box_ae] with xy hxy
  have hdx : d*xy.1 ≤ d := mul_le_of_le_one_right hd hxy.1.2
  have hdy : d*xy.2 ≤ d := mul_le_of_le_one_right hd hxy.2.2
  have hpos : 0 < 1-d*xy.2 := by linarith
  have hc : 0 < 1+(1-d*xy.2)/v-d*xy.1 := by
    linarith [div_pos hpos hv]
  have hv' : 0 < 1+v := by linarith
  have hu : 0 < v/(1+v) := div_pos hv hv'
  have h : 1-(v/(1+v))*(d*xy.1)-(1-(v/(1+v)))*(d*xy.2) =
      (v/(1+v))*(1+(1-d*xy.2)/v-d*xy.1) := by
    field_simp [hv.ne', hv'.ne']
    ring
  simp only [pairRational, clockKernel, h]
  field_simp [hpos.ne', hc.ne', hu.ne']

private theorem win_as_cauchy {p d v : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hd' : d < 1)
    (hdp : d^2 = 4*p*(1-p)) (hv : 0 < v) :
    winProbability p v = ∫ y, density p y / (1-d*y) * cauchy p d (1+(1-d*y)/v) ∂intervalMeasure := by
  have hv' : 0 < 1+v := by linarith
  have hu : 0 < v/(1+v) := div_pos hv hv'
  have hu' : v/(1+v) < 1 := by rw [div_lt_one hv']; linarith
  rw [winProbability, series_to_pair hp hd hd' hdp hu hu',
    integral_congr_ae (clockKernel_eq (p := p) hd hd' hv)]
  change (∫ xy, clockKernel p d v xy ∂intervalMeasure.prod intervalMeasure) = _
  rw [integral_prod_symm _ (clockKernel_integrable hp hd hd' hv)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  simp only [clockKernel, MeasureTheory.integral_const_mul, cauchy]

private noncomputable def weightedRoot (p d v y : ℝ) : ℝ :=
  let x := 1-d*y
  density p y / x * Real.sqrt ((x+v*(1-d)) * (x+v*(1+d)))

private theorem weightedRoot_integrable {p d v : ℝ} (hd : 0 ≤ d) (hd' : d < 1) :
    Integrable (weightedRoot p d v) intervalMeasure := by
  have hc : Continuous (fun y : ℝ => Real.sqrt ((1-d*y+v*(1-d))*(1-d*y+v*(1+d)))) := by
    fun_prop
  have hdiv : ContinuousOn (fun y => density p y / (1-d*y)) [[(-1 : ℝ), 1]] := by
    refine (density_continuous p).continuousOn.div ?_ ?_
    · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    · intro y hy
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
      have he : d*y ≤ d := mul_le_of_le_one_right hd hy.2
      exact (show 0 < 1-d*y by linarith).ne'
  exact ((hdiv.mul hc.continuousOn).intervalIntegrable).1

private theorem density_mass (p d : ℝ) (hdp : d^2 = 4*p*(1-p)) :
    (∫ y, density p y ∂intervalMeasure) = p := by
  simpa [dm, hitMass] using dm_even p d hdp 0

private theorem win_as_root_integral {p d v : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (hd : 0 ≤ d) (hd' : d < 1) (hdp : d^2 = 4*p*(1-p)) (hv : 0 < v) :
    winProbability p v = (1+p/v)/(2*(1-p)) -
      (∫ y, weightedRoot p d v y ∂intervalMeasure)/(2*(1-p)*v) := by
  rw [win_as_cauchy (by linarith : 0 ≤ p) hd hd' hdp hv]
  have hq : 0 < 2*(1-p) := by linarith
  have he : (fun y => density p y / (1-d*y) * cauchy p d (1+(1-d*y)/v)) =ᵐ[intervalMeasure]
      fun y => (density p y / (1-d*y) + density p y / v - weightedRoot p d v y / v) /
        (2*(1-p)) := by
    filter_upwards [interval_measure_ae] with y hy
    let x := 1-d*y
    have hx : 0 < x := by
      dsimp [x]
      linarith [mul_le_of_le_one_right hd hy.2]
    have hc : d < 1+x/v := by linarith [div_pos hx hv]
    have ha : 0 ≤ x+v*(1-d) := by positivity
    have hb : 0 ≤ x+v*(1+d) := by positivity
    change density p y / x * cauchy p d (1+x/v) =
      (density p y/x + density p y/v - (density p y/x *
        Real.sqrt ((x+v*(1-d))*(x+v*(1+d))))/v)/(2*(1-p))
    rw [cauchy_value (by linarith : 0 ≤ p) hp' hd hc hdp]
    have hrad : (1+x/v)^2-d^2 = ((x+v*(1-d))*(x+v*(1+d)))/v^2 := by
      field_simp [hv.ne']
      ring
    rw [hrad, Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_sq hv.le]
    field_simp [hx.ne', hv.ne', hq.ne']
  have h0 : Integrable (fun y => density p y / (1-d*y)) intervalMeasure :=
    cauchy_integrable hd hd'
  have hD : Integrable (density p) intervalMeasure := by
    exact ((density_continuous p).intervalIntegrable (-1 : ℝ) 1).1
  have hW := weightedRoot_integrable (p := p) (v := v) hd hd'
  rw [MeasureTheory.integral_congr_ae he, MeasureTheory.integral_div]
  let f (y : ℝ) := density p y / (1-d*y)
  let g (y : ℝ) := density p y / v
  let h (y : ℝ) := weightedRoot p d v y / v
  have hf : Integrable f intervalMeasure := h0
  have hg : Integrable g intervalMeasure := hD.div_const v
  have hh : Integrable h intervalMeasure := hW.div_const v
  change (∫ y, ((f+g)-h) y ∂intervalMeasure) / (2*(1-p)) = _
  have heq : (∫ y, ((f+g)-h) y ∂intervalMeasure) =
      (∫ y, f y ∂intervalMeasure) + (∫ y, g y ∂intervalMeasure) -
        (∫ y, h y ∂intervalMeasure) := by
    calc
      _ = (∫ y, (f+g) y ∂intervalMeasure) - (∫ y, h y ∂intervalMeasure) :=
        MeasureTheory.integral_sub (hf.add hg) hh
      _ = _ := congrArg (fun k : ℝ => k - (∫ y, h y ∂intervalMeasure))
        (MeasureTheory.integral_add hf hg)
  rw [heq]
  simp only [g, h, MeasureTheory.integral_div]
  change (cauchy p d 1 + (∫ y, density p y ∂intervalMeasure)/v -
    (∫ y, weightedRoot p d v y ∂intervalMeasure)/v)/(2*(1-p)) = _
  rw [cauchy_one hp hp' hd hd' hdp, density_mass p d hdp]
  field_simp [hq.ne', hv.ne']

private theorem root_to_lauricella {p d v : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (hv : 0 < v) :
    let a := 1-d
    let b := 1+d
    let h := b-a
    (∫ y, weightedRoot p d v y ∂intervalMeasure) =
      p/a * Real.sqrt (a*(1+v)*(a+v*b)) *
        lauricella (-h/a) (-h/(a*(1+v))) (-h/(a+v*b)) := by
  dsimp only
  let a : ℝ := 1-d
  let b : ℝ := 1+d
  let h : ℝ := b-a
  let A : ℝ := a*(1+v)
  let B : ℝ := a+v*b
  change (∫ y, weightedRoot p d v y ∂intervalMeasure) =
    p/a * Real.sqrt (A*B) * lauricella (-h/a) (-h/A) (-h/B)
  have ha : 0 < a := sub_pos.mpr hd'
  have hb : 0 < b := by dsimp [b]; linarith
  have hh : h = 2*d := by dsimp [h, a, b]; ring
  have hhpos : 0 ≤ h := by rw [hh]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hchange :
      (∫ y, weightedRoot p d v y ∂intervalMeasure) =
        2 * ∫ t in (0 : ℝ)..1, weightedRoot p d v (1-2*t) := by
    rw [integral_interval_eq]
    have he := intervalIntegral.integral_comp_mul_add
      (a := (0 : ℝ)) (b := 1) (c := -2) (weightedRoot p d v) (by norm_num) 1
    norm_num [smul_eq_mul] at he
    rw [intervalIntegral.integral_symm (a := (-1 : ℝ)) (b := 1)] at he
    have he' : (∫ t in (0 : ℝ)..1, weightedRoot p d v (1-2*t)) =
        (1/2 : ℝ) * ∫ t in (-1 : ℝ)..1, weightedRoot p d v t := by
      have hfun (t : ℝ) : 1-2*t = -(2*t)+1 := by ring
      simp_rw [hfun]
      linarith
    linarith
  let f (t : ℝ) := Real.sqrt (t*(1-t)) * Real.sqrt (1-(-h/A)*t) *
    Real.sqrt (1-(-h/B)*t)/(1-(-h/a)*t)
  have he (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      weightedRoot p d v (1-2*t) = (4*p/(Real.pi*a) * Real.sqrt (A*B))*f t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hX : 1-d*(1-2*t) = a+h*t := by rw [hh]; dsimp [a]; ring
    have hsemi : semicircle (1-2*t) = 2*Real.sqrt (t*(1-t)) := by
      rw [semicircle, show 1-(1-2*t)^2 = 4*(t*(1-t)) by ring,
        Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      norm_num
    have hXa : a+h*t+v*a = A*(1-(-h/A)*t) := by
      have hcancel : A * (-h/A*t) = -h*t := by field_simp [hA.ne']
      simp only [mul_sub, mul_one, hcancel]
      dsimp [A]
      ring
    have hXb : a+h*t+v*b = B*(1-(-h/B)*t) := by
      rw [mul_sub]
      have hcancel : B * (-h/B*t) = -h*t := by field_simp [hB.ne']
      rw [hcancel]
      dsimp [B]
      ring
    have hden : a+h*t = a*(1-(-h/a)*t) := by
      field_simp [ha.ne']
      ring
    have hZ {z : ℝ} (hz : 0 < z) : 0 < 1-(-h/z)*t := by
      have hnonpos : (-h/z)*t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hz.le) ht.1
      linarith
    have hfactor : Real.sqrt ((a+h*t+v*a)*(a+h*t+v*b)) =
        Real.sqrt (A*B) * Real.sqrt (1-(-h/A)*t) * Real.sqrt (1-(-h/B)*t) := by
      rw [hXa, hXb, show (A*(1-(-h/A)*t))*(B*(1-(-h/B)*t)) =
        (A*B)*((1-(-h/A)*t)*(1-(-h/B)*t)) by ring, Real.sqrt_mul (mul_nonneg hA.le hB.le),
        Real.sqrt_mul (hZ hA).le]
      ring
    simp only [weightedRoot, density, hsemi, hX]
    change (2*p/Real.pi)*(2*Real.sqrt (t*(1-t)))/(a+h*t) *
      Real.sqrt ((a+h*t+v*a)*(a+h*t+v*b)) = _
    rw [hfactor, hden]
    dsimp [f]
    field_simp [ha.ne', (hZ ha).ne', Real.pi_ne_zero]
    ring
  rw [hchange, intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul]
  change 2 * ((4*p/(Real.pi*a) * Real.sqrt (A*B)) * (∫ t in (0 : ℝ)..1, f t)) =
    p/a * Real.sqrt (A*B) * (8/Real.pi * (∫ t in (0 : ℝ)..1, f t))
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

private theorem hitMass_one (i : ℕ) : hitMass 1 i = if i = 0 then 1 else 0 := by
  cases i <;> simp [hitMass]

private theorem walk_p_one (v : ℝ) : winProbability 1 v = closedForm 1 v := by
  rw [winProbability, closedForm, if_pos rfl]
  rw [tsum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp [hitMass, winsGivenCounts]
    · intro i hi
      rw [hitMass_one i, if_neg hi, mul_zero, zero_mul]
  · intro i hi
    simp only [hitMass_one i, if_neg hi, zero_mul, tsum_zero]

theorem OMA.solution : type_of% @OMA.S_mo_314793.main := by
  intro p v hp hp' hv
  by_cases hEq : p = 1
  · subst p
    exact walk_p_one v
  have hp1 : p < 1 := lt_of_le_of_ne hp' hEq
  let d : ℝ := 2*Real.sqrt (p*(1-p))
  have hprod : 0 ≤ p*(1-p) := by positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdp : d^2 = 4*p*(1-p) := by
    dsimp only [d]
    rw [mul_pow, Real.sq_sqrt hprod]
    ring
  have hd' : d < 1 := by
    have hp2 : 0 < (2*p-1)^2 := sq_pos_of_pos (by linarith)
    by_contra! h
    nlinarith
  rw [win_as_root_integral hp hp1 hd hd' hdp hv, root_to_lauricella hd hd' hv,
    closedForm, if_neg hEq]
  let a : ℝ := 1-d
  let b : ℝ := 1+d
  let h : ℝ := b-a
  let q : ℝ := 1-p
  change (1+p/v)/(2*q) -
    (p/a * Real.sqrt (a*(1+v)*(a+v*b)) *
      lauricella (-h/a) (-h/(a*(1+v))) (-h/(a+v*b)))/(2*q*v) =
    (1+p/v)/(2*q) -
      h^2 * Real.sqrt (a*(1+v)*(a+v*b))/(32*q^2*v*a) *
        lauricella (-h/a) (-h/(a*(1+v))) (-h/(a+v*b))
  have ha : a ≠ 0 := (sub_pos.mpr hd').ne'
  have hq : q ≠ 0 := (sub_pos.mpr hp1).ne'
  have hh : h^2 = 16*p*q := by
    have hh' : h = 2*d := by dsimp [h, a, b]; ring
    rw [hh', mul_pow, hdp]
    dsimp [q]
    ring
  rw [hh]
  field_simp [ha, hq, hv.ne']
  ring
