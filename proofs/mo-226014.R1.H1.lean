import OMAReductions.R_mo_226014_R1

namespace PowerSumTrapezoid

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-- Two integrations by parts give a trapezoidal norm estimate on a unit interval. -/
theorem norm_unit_trapezoid_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a M : ℝ} {f f' f'' : ℝ → E}
    (first : ∀ x ∈ uIcc a (a + 1), HasDerivAt f (f' x) x)
    (second : ∀ x ∈ uIcc a (a + 1), HasDerivAt f' (f'' x) x)
    (continuous_second : ContinuousOn f'' (uIcc a (a + 1)))
    (bound : ∀ x ∈ uIcc a (a + 1), ‖f'' x‖ ≤ M) :
    ‖(1 / 2 : ℝ) • (f a + f (a + 1)) - ∫ x in a..a + 1, f x‖ ≤ M / 8 := by
  let k (x : ℝ) := (x - a) * (a + 1 - x) / 2
  let k' (x : ℝ) := a + 1 / 2 - x
  have dk (x : ℝ) : HasDerivAt k (k' x) x := by
    change HasDerivAt (fun y : ℝ => (y - a) * (a + 1 - y) / 2) (a + 1 / 2 - x) x
    have slope : (1 * (a + 1 - x) + (x - a) * (-1)) / 2 = a + 1 / 2 - x := by ring
    rw [← slope]
    exact (((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub (a + 1))).div_const 2
  have dk' (x : ℝ) : HasDerivAt k' (-1 : ℝ) x := by
    simpa [k'] using (hasDerivAt_id x).const_sub (a + 1 / 2)
  have ik' : IntervalIntegrable k' volume a (a + 1) :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have if' : IntervalIntegrable f' volume a (a + 1) :=
    ContinuousOn.intervalIntegrable (fun x hx => (second x hx).continuousAt.continuousWithinAt)
  have if'' : IntervalIntegrable f'' volume a (a + 1) :=
    continuous_second.intervalIntegrable
  have parts₁ := integral_smul_deriv_eq_deriv_smul (fun x _ => dk x) second ik' if''
  have parts₂ := integral_smul_deriv_eq_deriv_smul (fun x _ => dk' x) first
    (intervalIntegrable_const (c := (-1 : ℝ))) if'
  have kA : k a = 0 := by simp [k]
  have kB : k (a + 1) = 0 := by simp [k]
  have k'A : k' a = 1 / 2 := by dsimp [k']; ring
  have k'B : k' (a + 1) = -(1 / 2) := by dsimp [k']; ring
  rw [kA, kB, zero_smul, zero_smul, sub_self, zero_sub, parts₂, k'A, k'B] at parts₁
  simp only [neg_one_smul, intervalIntegral.integral_neg] at parts₁
  have eqError : (∫ x in a..a + 1, k x • f'' x) =
      (1 / 2 : ℝ) • (f a + f (a + 1)) - ∫ x in a..a + 1, f x := by
    rw [parts₁]
    module
  rw [← eqError]
  have integralBound := norm_integral_le_of_norm_le_const
      (a := a) (b := a + 1) (C := (1 / 8 : ℝ) * M) (f := fun x => k x • f'' x) (by
    intro x hx
    have hx' := uIoc_subset_uIcc hx
    have mem : x ∈ Icc a (a + 1) := by
      rwa [uIcc_of_le (by linarith)] at hx'
    have nonnegative : 0 ≤ k x := div_nonneg
      (mul_nonneg (sub_nonneg.mpr mem.1) (sub_nonneg.mpr mem.2)) (by norm_num)
    have small : k x ≤ 1 / 8 := by
      dsimp [k]
      nlinarith [sq_nonneg (x - a - 1 / 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg nonnegative]
    exact mul_le_mul small (bound x (uIoc_subset_uIcc hx)) (norm_nonneg _) (by norm_num))
  calc
    _ ≤ (1 / 8 : ℝ) * M * |(a + 1) - a| := integralBound
    _ = _ := by rw [show a + 1 - a = 1 by ring, abs_one]; ring

private theorem deriv_real_cpow {x : ℝ} (positive : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  rcases eq_or_ne r 0 with rfl | nonzero
  · simpa only [Complex.cpow_zero, zero_mul] using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const positive.ne' nonzero

/-- The unit-interval trapezoidal errors for complex powers decay fast
enough to be summable throughout the half-plane Re(s) > -1. -/
theorem power_unit_error (s : ℂ) (hs : -1 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖(1 / 2 : ℝ) • ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) -
      ∫ x in a..a + 1, (x : ℂ) ^ (-s)‖ ≤ ‖s * (s + 1)‖ * a ^ (-s.re - 2) / 8 := by
  have hpos (x : ℝ) (hx : x ∈ uIcc a (a + 1)) : 0 < x := by
    rw [uIcc_of_le (by linarith)] at hx
    exact ha.trans_le hx.1
  have df (x : ℝ) (hx : x ∈ uIcc a (a + 1)) :=
    deriv_real_cpow (hpos x hx) (-s)
  have ddf (x : ℝ) (hx : x ∈ uIcc a (a + 1)) :
      HasDerivAt (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1))
        (s * (s + 1) * (x : ℂ) ^ (-s - 2)) x := by
    have h := (deriv_real_cpow (hpos x hx) (-s - 1)).const_mul (-s)
    have eq : s * (s + 1) * (x : ℂ) ^ (-s - 2) =
        (-s) * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1)) := by
      rw [show -s - 1 - 1 = -s - 2 by ring]
      ring
    rw [eq]
    exact h
  have continuous_second : ContinuousOn (fun x : ℝ => s * (s + 1) * (x : ℂ) ^ (-s - 2))
      (uIcc a (a + 1)) := fun x hx =>
    ((deriv_real_cpow (hpos x hx) (-s - 2)).const_mul (s * (s + 1))).continuousAt.continuousWithinAt
  refine norm_unit_trapezoid_error df ddf continuous_second (fun x hx => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hpos x hx)]
  have realExponent : (-s - 2).re = -s.re - 2 := by norm_num [Complex.sub_re, Complex.neg_re]
  rw [realExponent]
  have hax : a ≤ x := by
    rw [uIcc_of_le (by linarith)] at hx
    exact hx.1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hax (by linarith)) (norm_nonneg _)

/-- The generalized harmonic sum with its integral and endpoint terms removed. -/
noncomputable def compensatedPartial (s : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) -
    (n : ℂ) ^ (1 - s) / (1 - s) - (n : ℂ) ^ (-s) / 2

theorem compensated_step_norm (s : ℂ) (hs : -1 < s.re) (hsOne : s ≠ 1) {n : ℕ} (hn : 0 < n) :
    ‖compensatedPartial s (n + 1) - compensatedPartial s n‖ ≤
      ‖s * (s + 1)‖ * (n : ℝ) ^ (-s.re - 2) / 8 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have endpoint : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have notin : n + 1 ∉ Finset.Icc 1 n := by simp
  have away : (0 : ℝ) ∉ uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [uIcc_of_le (by linarith)]
    simp [hnR.not_ge]
  have negNe : -s ≠ -1 := by
    intro eq
    apply hsOne
    linear_combination -eq
  have integral :
      (∫ x in (n : ℝ)..(n : ℝ) + 1, (x : ℂ) ^ (-s)) =
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) := by
    have h := integral_cpow (a := (n : ℝ)) (b := (n : ℝ) + 1) (r := -s) (Or.inr ⟨negNe, away⟩)
    simpa only [← sub_eq_neg_add, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Nat.cast_add, Nat.cast_one] using h
  have difference : compensatedPartial s (n + 1) - compensatedPartial s n =
      (1 / 2 : ℝ) • ((n : ℂ) ^ (-s) + (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) -
        ∫ x in (n : ℝ)..(n : ℝ) + 1, (x : ℂ) ^ (-s) := by
    rw [compensatedPartial, compensatedPartial, endpoint, Finset.sum_insert notin, integral]
    simp only [← Complex.cpow_neg, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  rw [difference]
  exact power_unit_error s hs hnR

/-- In the right half-plane of the trapezoidal argument, the compensated
sum converges to a limit. The limit has yet to be identified with zeta. -/
theorem compensated_converges (s : ℂ) (hs : -1 < s.re) (hsOne : s ≠ 1) :
    ∃ L : ℂ, Tendsto (fun n : ℕ => compensatedPartial s (n + 1)) atTop (𝓝 L) := by
  let d (n : ℕ) := ‖s * (s + 1)‖ * (↑(n + 1) : ℝ) ^ (-s.re - 2) / 8
  have summable : Summable d := by
    have powers := (Real.summable_nat_rpow (p := -s.re - 2)).mpr (by linarith)
    exact (((summable_nat_add_iff 1).mpr powers).mul_left ‖s * (s + 1)‖).div_const 8
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (fun n => ?_) summable)
  rw [dist_eq_norm, norm_sub_rev]
  exact compensated_step_norm s hs hsOne (Nat.succ_pos n)

private theorem rpow_tail_bound {p : ℝ} (hp : p < -1) (N : ℕ) (hN : 0 < N) :
    (∑' m : ℕ, (↑(m + N) : ℝ) ^ p) ≤ (1 + (-p - 1)⁻¹) * (N : ℝ) ^ (p + 1) := by
  have one_le : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have positive : 0 < (N : ℝ) := by exact_mod_cast hN
  have anti : AntitoneOn (fun x : ℝ => x ^ p) (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (positive.trans_le hx) hxy (by linarith)
  have bound := anti.tsum_comp_add_le_integral N (integrableOn_Ioi_rpow_of_lt hp positive)
    (fun x hx => Real.rpow_nonneg (positive.trans hx).le _)
  have sumSplit : (∑' m : ℕ, (↑(m + N) : ℝ) ^ p) =
      (N : ℝ) ^ p + ∑' m : ℕ, (↑(m + N + 1) : ℝ) ^ p := by
    have h := ((summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr hp)).tsum_eq_zero_add
    simpa [add_assoc, add_comm, add_left_comm] using h
  calc
    _ = _ := sumSplit
    _ ≤ (N : ℝ) ^ p + ∫ x in Ioi (N : ℝ), x ^ p := add_le_add le_rfl bound
    _ = (N : ℝ) ^ p + (N : ℝ) ^ (p + 1) / (-p - 1) := by
      rw [integral_Ioi_rpow_of_lt hp positive, show -p - 1 = -(p + 1) by ring,
        div_neg_eq_neg_div, neg_div]
    _ ≤ (N : ℝ) ^ (p + 1) + (N : ℝ) ^ (p + 1) / (-p - 1) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le one_le (by linarith)) le_rfl
    _ = _ := by ring

/-- The remainder tends to zero even after multiplication by the original
complex scaling factor. The limiting constant still needs identification. -/
theorem compensated_scaled_limit (s : ℂ) (hs : -1 < s.re) (hsOne : s ≠ 1) :
    ∃ L : ℂ, Tendsto (fun n : ℕ => compensatedPartial s (n + 1)) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (n : ℂ) ^ s * (compensatedPartial s n - L)) atTop (𝓝 0) := by
  obtain ⟨L, limit⟩ := compensated_converges s hs hsOne
  let p : ℝ := -s.re - 2
  let K : ℝ := ‖s * (s + 1)‖ / 8
  let d (n : ℕ) := K * (↑(n + 1) : ℝ) ^ p
  have hp : p < -1 := by dsimp [p]; linarith
  have hK : 0 ≤ K := by positivity
  have sd : Summable d :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)).mul_left K
  let f (n : ℕ) := compensatedPartial s (n + 1)
  have steps (n : ℕ) : dist (f n) (f (n + 1)) ≤ d n := by
    rw [dist_eq_norm, norm_sub_rev]
    simpa only [d, f, K, p, div_mul_eq_mul_div] using
      compensated_step_norm s hs hsOne (Nat.succ_pos n)
  have tail (n : ℕ) :
      ‖compensatedPartial s (n + 1) - L‖ ≤ K * ((1 + (-p - 1)⁻¹) * (↑(n + 1) : ℝ) ^ (p + 1)) := by
    calc
      _ ≤ ∑' m, d (n + m) := by
        simpa only [dist_eq_norm, f] using dist_le_tsum_of_dist_le_of_tendsto d steps sd limit n
      _ = K * (∑' m : ℕ, (↑(m + (n + 1)) : ℝ) ^ p) := by
        simp only [d, tsum_mul_left, add_assoc, add_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_tail_bound hp (n + 1) (Nat.succ_pos n)) hK
  refine ⟨L, limit, (tendsto_add_atTop_iff_nat 1).1 ?_⟩
  let C := K * (1 + (-p - 1)⁻¹)
  have inverseLimit : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop zero_lt_one).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have tendsZero : Tendsto (fun n : ℕ => C * (↑(n + 1) : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using inverseLimit.const_mul C
  refine squeeze_zero_norm (fun n => ?_) tendsZero
  have positive : 0 < (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos positive]
  calc
    _ ≤ (↑(n + 1) : ℝ) ^ s.re * (K * ((1 + (-p - 1)⁻¹) * (↑(n + 1) : ℝ) ^ (p + 1))) :=
      mul_le_mul_of_nonneg_left (tail n) (Real.rpow_nonneg positive.le _)
    _ = C * ((↑(n + 1) : ℝ) ^ s.re * (↑(n + 1) : ℝ) ^ (p + 1)) := by dsimp [C]; ring
    _ = _ := by rw [← Real.rpow_add positive, show s.re + (p + 1) = -1 by dsimp [p]; ring]

end PowerSumTrapezoid

namespace PowerSumZeta

open Complex Filter MeasureTheory Set PowerSumTrapezoid
open scoped Topology

/-- Multiply the compensated partial sum by 1 - s and express the result
without division, so that each approximant is analytic even at the pole. -/
noncomputable def poleRemovedPartial (s : ℂ) (n : ℕ) : ℂ :=
  (1 - s) * ((∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) - (n : ℂ) ^ (-s) / 2) -
    (n : ℂ) ^ (1 - s)

private theorem poleRemoved_eq {s : ℂ} (hs : s ≠ 1) (n : ℕ) :
    poleRemovedPartial s n = (1 - s) * compensatedPartial s n := by
  have hn : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  unfold poleRemovedPartial compensatedPartial
  simp only [mul_sub]
  rw [mul_div_cancel₀ _ hn]
  ring

noncomputable def poleRemovedIncrement (n : ℕ) (s : ℂ) : ℂ :=
  poleRemovedPartial s (n + 2) - poleRemovedPartial s (n + 1)

private theorem poleRemovedIncrement_norm {s : ℂ} (hs : -1 < s.re) (n : ℕ) :
    ‖poleRemovedIncrement n s‖ ≤ (‖1 - s‖ * (‖s * (s + 1)‖ / 8)) *
      (↑(n + 1) : ℝ) ^ (-s.re - 2) := by
  rcases eq_or_ne s 1 with rfl | neOne
  · simp [poleRemovedIncrement, poleRemovedPartial]
  · unfold poleRemovedIncrement
    rw [poleRemoved_eq neOne, poleRemoved_eq neOne, ← mul_sub, norm_mul]
    calc
      _ ≤ ‖1 - s‖ * (‖s * (s + 1)‖ * (↑(n + 1) : ℝ) ^ (-s.re - 2) / 8) :=
        mul_le_mul_of_nonneg_left (compensated_step_norm s hs neOne (Nat.succ_pos n)) (norm_nonneg _)
      _ = _ := by ring

private theorem poleRemovedIncrement_summable {s : ℂ} (hs : -1 < s.re) :
    Summable (fun n : ℕ => poleRemovedIncrement n s) := by
  have powers := (Real.summable_nat_rpow (p := -s.re - 2)).mpr (by linarith)
  exact (((summable_nat_add_iff 1).mpr powers).mul_left (‖1 - s‖ * (‖s * (s + 1)‖ / 8))).of_norm_bounded
    (poleRemovedIncrement_norm hs)

private theorem poleRemovedIncrement_uniform :
    SummableLocallyUniformlyOn poleRemovedIncrement {s : ℂ | -1 < s.re} := by
  apply SummableLocallyUniformlyOn_of_locally_bounded (isOpen_lt continuous_const Complex.continuous_re)
  intro K hK compact
  by_cases nonempty : K.Nonempty
  · obtain ⟨z, hz, minimal⟩ := compact.exists_isMinOn nonempty Complex.continuous_re.continuousOn
    let B (s : ℂ) := ‖1 - s‖ * (‖s * (s + 1)‖ / 8)
    have continuousB : Continuous B := by dsimp [B]; fun_prop
    obtain ⟨M, hM⟩ := (compact.image continuousB).bddAbove
    have right : -1 < z.re := hK hz
    have p : -z.re - 2 < -1 := by linarith
    have sums := ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr p)).mul_left (max M 0)
    refine ⟨fun n : ℕ => max M 0 * (↑(n + 1) : ℝ) ^ (-z.re - 2), sums, fun n s hmem => ?_⟩
    have hBs : B s ≤ max M 0 := (hM (mem_image_of_mem _ hmem)).trans (le_max_left ..)
    have hmin : z.re ≤ s.re := minimal hmem
    have hone : (1 : ℝ) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact (poleRemovedIncrement_norm (hK hmem) n).trans
      (mul_le_mul hBs (Real.rpow_le_rpow_of_exponent_le hone (by linarith))
        (Real.rpow_nonneg (zero_le_one.trans hone) _) (le_max_right ..))
  · exact ⟨fun _ => 0, summable_zero, fun _ s hs => (nonempty ⟨s, hs⟩).elim⟩

private theorem positive_nat_cpow_differentiable {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ s) := by
  have nonzero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [Complex.cpow_def_of_ne_zero nonzero]
  fun_prop

private theorem poleRemoved_differentiable {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s => poleRemovedPartial s n) := by
  have powers := positive_nat_cpow_differentiable hn
  have negPower : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) := powers.comp differentiable_neg
  have subPower : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (1 - s)) :=
    powers.comp (by fun_prop)
  have series : Differentiable ℂ (fun s : ℂ => ∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) := by
    simp_rw [← Complex.cpow_neg]
    apply Differentiable.fun_sum
    intro j hj
    exact (positive_nat_cpow_differentiable (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hj).1)).comp
      differentiable_neg
  unfold poleRemovedPartial
  fun_prop

noncomputable def poleRemovedLimit (s : ℂ) : ℂ :=
  (∑' n, poleRemovedIncrement n s) + poleRemovedPartial s 1

private theorem poleRemovedLimit_differentiable :
    DifferentiableOn ℂ poleRemovedLimit {s : ℂ | -1 < s.re} := by
  apply DifferentiableOn.add
  · exact poleRemovedIncrement_uniform.differentiableOn (isOpen_lt continuous_const Complex.continuous_re)
      (fun n s _ => ((poleRemoved_differentiable (show 0 < n + 2 by omega)).sub
        (poleRemoved_differentiable (Nat.succ_pos n))).differentiableAt)
  · exact (poleRemoved_differentiable (by decide : 0 < (1 : ℕ))).differentiableOn

private theorem tendsto_poleRemovedLimit {s : ℂ} (hs : -1 < s.re) :
    Tendsto (fun n : ℕ => poleRemovedPartial s (n + 1)) atTop (𝓝 (poleRemovedLimit s)) := by
  unfold poleRemovedLimit
  have sums := (poleRemovedIncrement_summable hs).hasSum.tendsto_sum_nat
  apply (sums.add_const (poleRemovedPartial s 1)).congr
  intro n
  have telescopes :
      (∑ i ∈ Finset.range n, poleRemovedIncrement i s) =
        poleRemovedPartial s (n + 1) - poleRemovedPartial s 1 :=
    Finset.sum_range_sub (fun m => poleRemovedPartial s (m + 1)) n
  rw [telescopes, sub_add_cancel]

private theorem tendsto_dirichlet_partials {s : ℂ} (right : 1 < s.re) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) atTop (𝓝 (riemannZeta s)) := by
  have summable : Summable (fun j : ℕ => (1 : ℂ) / (j + 1 : ℂ) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun j : ℕ => (1 : ℂ) / (j : ℂ) ^ s) 1).2
        (Complex.summable_one_div_nat_cpow.mpr right)
  have limit := summable.hasSum.tendsto_sum_nat
  rw [← zeta_eq_tsum_one_div_nat_add_one_cpow right] at limit
  apply limit.congr
  intro n
  have interval : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext j; simp
  rw [interval, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [one_div, Nat.cast_add, Nat.cast_one, add_comm]

private theorem tendsto_cpow_succ_zero {s : ℂ} (negative : s.re < 0) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℂ) ^ s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have natT : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have powers := (tendsto_rpow_neg_atTop (neg_pos.mpr negative)).comp natT
  simp only [neg_neg] at powers
  apply powers.congr
  intro n
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos n)]
  rfl

private theorem negative_zeta₁_eq {s : ℂ} (neOne : s ≠ 1) :
    -riemannZeta₁ s = (1 - s) * riemannZeta s := by
  have nonzero : s - 1 ≠ 0 := sub_ne_zero.mpr neOne
  rw [riemannZeta_eq_inv_sub_mul neOne]
  field_simp [nonzero]
  ring

private theorem poleRemovedLimit_eq_right {s : ℂ} (right : 1 < s.re) :
    poleRemovedLimit s = -riemannZeta₁ s := by
  have neOne : s ≠ 1 := by intro eq; norm_num [eq] at right
  have strip : -1 < s.re := by linarith
  have series := (tendsto_add_atTop_iff_nat 1).2 (tendsto_dirichlet_partials right)
  have endpoint := (tendsto_cpow_succ_zero (s := -s) (by simp; linarith)).div_const (2 : ℂ)
  have integral := tendsto_cpow_succ_zero (s := 1 - s) (by simp; linarith)
  have poleLimit : Tendsto (fun n : ℕ => poleRemovedPartial s (n + 1)) atTop
      (𝓝 ((1 - s) * riemannZeta s)) := by
    simpa only [poleRemovedPartial, zero_div, sub_zero] using
      ((series.sub endpoint).const_mul (1 - s)).sub integral
  rw [negative_zeta₁_eq neOne]
  exact tendsto_nhds_unique (tendsto_poleRemovedLimit strip) poleLimit

private theorem poleRemovedLimit_eq {s : ℂ} (hs : -1 < s.re) :
    poleRemovedLimit s = -riemannZeta₁ s := by
  let U : Set ℂ := {s : ℂ | -1 < s.re}
  have openU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hLimit : AnalyticOnNhd ℂ poleRemovedLimit U :=
    poleRemovedLimit_differentiable.analyticOnNhd openU
  have hZeta : AnalyticOnNhd ℂ (fun s => -riemannZeta₁ s) U :=
    differentiable_riemannZeta₁.neg.differentiableOn.analyticOnNhd openU
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have agree : poleRemovedLimit =ᶠ[𝓝 (2 : ℂ)] (fun s => -riemannZeta₁ s) := by
    have near : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [near] with z hz
    exact poleRemovedLimit_eq_right hz
  exact hLimit.eqOn_of_preconnected_of_eventuallyEq hZeta (convex_halfSpace_re_gt _).isPreconnected
    h₂ agree hs

/-- The two-term zeta asymptotic with a vanishing scaled remainder. -/
theorem power_sum_zeta_asymptotic (s : ℂ) (hs : -1 < s.re) (neOne : s ≠ 1) :
    Tendsto (fun n : ℕ => (n : ℂ) ^ s * (∑ j ∈ Finset.Icc 1 n, ((j : ℂ) ^ s)⁻¹) -
        riemannZeta s * (n : ℂ) ^ s - (n : ℂ) / (1 - s) - 1 / 2) atTop (𝓝 0) := by
  obtain ⟨L, unscaled, scaled⟩ := compensated_scaled_limit s hs neOne
  have pole : Tendsto (fun n : ℕ => poleRemovedPartial s (n + 1)) atTop (𝓝 ((1 - s) * L)) := by
    apply (unscaled.const_mul (1 - s)).congr
    intro n
    exact (poleRemoved_eq neOne _).symm
  have weighted : (1 - s) * L = (1 - s) * riemannZeta s := by
    rw [← negative_zeta₁_eq neOne, ← poleRemovedLimit_eq hs]
    exact tendsto_nhds_unique pole (tendsto_poleRemovedLimit hs)
  have identity : L = riemannZeta s := mul_left_cancel₀ (sub_ne_zero.mpr neOne.symm) weighted
  apply scaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have nonzero : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have first : (n : ℂ) ^ s * (n : ℂ) ^ (1 - s) = n := by
    rw [← Complex.cpow_add _ _ nonzero, show s + (1 - s) = 1 by ring, Complex.cpow_one]
  have second : (n : ℂ) ^ s * (n : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ nonzero, add_neg_cancel, Complex.cpow_zero]
  rw [identity, compensatedPartial, mul_sub, mul_sub, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
    first, second]
  ring

end PowerSumZeta

theorem OMA.solution : OMA.R_mo_226014_R1.H1 := by
  exact PowerSumZeta.power_sum_zeta_asymptotic
