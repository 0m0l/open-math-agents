import OMAStatements.S_mo_97040

namespace OMA.P_mo_97040

open OMA.S_mo_97040 MeasureTheory Set Filter Topology

/-! ### Section 1: Basic properties of `weight`, `sinc`, moments, and `entry` -/

lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioc a b ×ˢ Ioc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap
    (by rw [Measure.prod_restrict]; exact hf)

lemma abs_tsum_le_of_le {u m : ℕ → ℝ} (hm : Summable m) (h : ∀ k, |u k| ≤ m k) :
    |∑' k, u k| ≤ ∑' k, m k := by
  have hnu : Summable (fun k => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (Real.norm_eq_abs _).trans_le (h k)) hm
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hnu)).trans
    (hnu.tsum_le_tsum (fun k => (Real.norm_eq_abs _).trans_le (h k)) hm)

lemma intervalIntegrable_prod_left {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioc a b ×ˢ Ioc c d) volume) :
    IntervalIntegrable (fun x => ∫ y in c..d, f x y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hf' : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact hf'.integral_prod_left.congr
    (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hcd).symm)

lemma intervalIntegrable_prod_right {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℝ}
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioc a b ×ˢ Ioc c d) volume) :
    IntervalIntegrable (fun y => ∫ x in a..b, f x y) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  have hf' : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  exact hf'.integral_prod_right.congr
    (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hab).symm)

lemma continuousOn_primitive_right {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ y in x..b, f y) (Icc a b) := by
  have hp := intervalIntegral.continuousOn_primitive_interval' hf right_mem_uIcc
  rw [uIcc_of_le hab] at hp
  exact hp.neg.congr fun x _ => by simp [intervalIntegral.integral_symm b x]

lemma continuousOn_weight {r : ℝ} (hr : 1 ≤ r) : ContinuousOn (weight r) (Icc 0 1) := by
  have ha : 0 ≤ r ^ 2 - 1 := by nlinarith
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr ha

lemma weight_nonneg {r x : ℝ} (hx : x ≤ 1) : 0 ≤ weight r x :=
  Real.rpow_nonneg (sub_nonneg.mpr hx) _

lemma weight_pos {r x : ℝ} (hx : x < 1) : 0 < weight r x :=
  Real.rpow_pos_of_pos (sub_pos.mpr hx) _

lemma weight_le_one {r x : ℝ} (hr : 1 ≤ r) (hx : x ∈ Icc 0 1) : weight r x ≤ 1 :=
  Real.rpow_le_one (sub_nonneg.mpr hx.2) (by linarith [hx.1]) (by nlinarith)

lemma weight_max_le_sqrt_mul {r x y : ℝ} (hr : 1 ≤ r) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    weight r (max x y) ≤ Real.sqrt (weight r x) * Real.sqrt (weight r y) := by
  have ha : 0 ≤ r ^ 2 - 1 := by nlinarith
  have h1 : weight r (max x y) ≤ weight r x :=
    Real.rpow_le_rpow (sub_nonneg.mpr (max_le hx.2 hy.2))
      (sub_le_sub_left (le_max_left x y) 1) ha
  have h2 : weight r (max x y) ≤ weight r y :=
    Real.rpow_le_rpow (sub_nonneg.mpr (max_le hx.2 hy.2))
      (sub_le_sub_left (le_max_right x y) 1) ha
  have hnn : 0 ≤ weight r (max x y) := weight_nonneg (max_le hx.2 hy.2)
  rw [← Real.sqrt_mul (weight_nonneg hx.2), ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h1 h2 hnn (weight_nonneg hx.2))

lemma integral_one_sub_rpow {s : ℝ} (hs : -1 < s) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, (1 - x) ^ s) = ((1 - a) ^ (s + 1) - (1 - b) ^ (s + 1)) / (s + 1) := by
  have hs1 : 0 < s + 1 := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hb with rfl | hblt
  · -- Improper / continuous antiderivative on [a, 1] via `integral_eq_sub_of_hasDerivAt_of_le`
    let F : ℝ → ℝ := fun x => -((1 - x) ^ (s + 1)) / (s + 1)
    have hFc : ContinuousOn F (Icc a 1) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ => Or.inr hs1.le).neg).div_const (s + 1)
    have hFd : ∀ x ∈ Ioo a 1, HasDerivAt F ((1 - x) ^ s) x := fun x hx => by
      have hpos : 0 < 1 - x := sub_pos.mpr hx.2
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      refine ((h1.rpow_const (p := s + 1) (Or.inl hpos.ne')).neg.div_const (s + 1)).congr_deriv ?_
      have hne : s + 1 ≠ 0 := hs1.ne'
      rw [add_sub_cancel_right]; field_simp [hne]
    have hint : IntervalIntegrable (fun x => (1 - x) ^ s) volume a 1 := by
      have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - a)
        hs).comp_sub_left 1
      simpa only [sub_zero, sub_sub_cancel] using hcomp.symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hFc hFd hint]
    simp only [F, sub_self, Real.zero_rpow hs1.ne']; ring
  · let F : ℝ → ℝ := fun x => -((1 - x) ^ (s + 1)) / (s + 1)
    have hFc : ContinuousOn F (Icc a b) :=
      (((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ => Or.inr hs1.le).neg).div_const (s + 1)
    have hFd : ∀ x ∈ Ioo a b, HasDerivAt F ((1 - x) ^ s) x := fun x hx => by
      have hpos : 0 < 1 - x := by linarith [hx.2, hblt]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      refine ((h1.rpow_const (Or.inl hpos.ne')).neg.div_const (s + 1)).congr_deriv ?_
      have hne : s + 1 ≠ 0 := hs1.ne'
      rw [add_sub_cancel_right]; field_simp [hne]
    have hint : IntervalIntegrable (fun x => (1 - x) ^ s) volume a b :=
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx => Or.inl (sub_ne_zero.mpr
          (by dsimp; linarith [hx.2, hblt]))).intervalIntegrable_of_Icc hlt.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hFc hFd hint]
    dsimp [F]; ring

lemma moment_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < moment r m := by
  unfold moment
  refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) ?_
  refine Finset.prod_pos fun j _ => by positivity

lemma moment_le_one {r : ℝ} (hr : 1 ≤ r) (m : ℕ) : moment r m ≤ 1 := by
  unfold moment
  have hden_pos : 0 < ∏ j ∈ Finset.range (m + 1), (r ^ 2 + (j : ℝ)) :=
    Finset.prod_pos fun j _ => by have : 0 ≤ (j : ℝ) := j.cast_nonneg; nlinarith
  rw [div_le_one hden_pos]
  have hfac : ∀ n : ℕ, (n.factorial : ℝ) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, Nat.cast_mul]; push_cast; ring
  have hprod : ∏ j ∈ Finset.range (m + 1), (r ^ 2 + (j : ℝ)) ≥
      ∏ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => by nlinarith
  have hsplit : ∏ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) =
      (∏ j ∈ Finset.range m, ((j : ℝ) + 1)) * ((m : ℝ) + 1) := Finset.prod_range_succ _ m
  rw [hfac m]
  have hp_nn : 0 ≤ ∏ j ∈ Finset.range m, ((j : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ => by positivity
  have hm_nn : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

lemma moment_succ (r : ℝ) (hr : 0 < r) (m : ℕ) :
    moment r (m + 1) = ((m + 1 : ℝ) / (r ^ 2 + (m + 1 : ℝ))) * moment r m := by
  unfold moment
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : r ^ 2 + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (∏ j ∈ Finset.range (m + 1), (r ^ 2 + (j : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun j _ => by positivity).ne'
  push_cast at h1 ⊢
  field_simp [h1, h2]

lemma integral_weight_pow {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    (∫ x in (0 : ℝ)..1, weight r x * x ^ m) = moment r m := by
  have hr0 : 0 < r := by linarith
  have ha : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hr2 : 0 < r ^ 2 := by positivity
  induction m with
  | zero =>
      simp only [pow_zero, mul_one, weight]
      rw [integral_one_sub_rpow (by linarith) zero_le_one le_rfl]
      unfold moment
      simp [sub_add_cancel, Real.zero_rpow hr2.ne']
  | succ k ih =>
      -- Integration by parts on F(x) = -(1 - x)^(r^2) * x^(k+1) / r^2
      let F : ℝ → ℝ := fun x => -((1 - x) ^ (r ^ 2)) * x ^ (k + 1) / (r ^ 2)
      let g : ℝ → ℝ := fun x =>
        weight r x * x ^ (k + 1) - ((k + 1 : ℝ) / r ^ 2) * ((1 - x) ^ (r ^ 2) * x ^ k)
      have hFc : ContinuousOn F (Icc 0 1) :=
        ((((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ => Or.inr hr2.le).neg).mul (continuousOn_id.pow (k + 1))).div_const (r ^ 2)
      have hFd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g x) x := fun x hx => by
        have hpos : 0 < 1 - x := sub_pos.mpr hx.2
        have h1 : HasDerivAt (fun t : ℝ => -((1 - t) ^ (r ^ 2)))
            (r ^ 2 * (1 - x) ^ (r ^ 2 - 1)) x := by
          have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
            simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
          exact (hs.rpow_const (Or.inl hpos.ne')).neg.congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
          simpa using hasDerivAt_pow (k + 1) x
        refine ((h1.mul h2).div_const (r ^ 2)).congr_deriv ?_
        dsimp [g, weight]; push_cast; field_simp [hr2.ne']; ring
      have hc1 : ContinuousOn (fun x => weight r x * x ^ (k + 1)) (Icc 0 1) :=
        (continuousOn_weight hr).mul (continuousOn_id.pow (k + 1))
      have hc0 : ContinuousOn (fun x => weight r x * x ^ k) (Icc 0 1) :=
        (continuousOn_weight hr).mul (continuousOn_id.pow k)
      have hc2 : ContinuousOn (fun x : ℝ => (1 - x) ^ (r ^ 2) * x ^ k) (Icc 0 1) :=
        (((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ => Or.inr hr2.le).mul (continuous_pow k).continuousOn)
      have hgi : IntervalIntegrable g volume 0 1 :=
        (ContinuousOn.sub hc1 (continuousOn_const.mul hc2)).intervalIntegrable_of_Icc zero_le_one
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hFd hgi
      have hF0 : F 0 = 0 := by simp [F]
      have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow hr2.ne']
      rw [hF1, hF0, sub_zero] at hftc
      have hsplit : (∫ x in (0 : ℝ)..1, (1 - x) ^ (r ^ 2) * x ^ k) =
          (∫ x in (0 : ℝ)..1, weight r x * x ^ k) -
            ∫ x in (0 : ℝ)..1, weight r x * x ^ (k + 1) := by
        rw [← intervalIntegral.integral_sub (hc0.intervalIntegrable_of_Icc zero_le_one)
          (hc1.intervalIntegrable_of_Icc zero_le_one)]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le zero_le_one] at hx
        have hsub : (1 - x) ^ (r ^ 2) = weight r x * (1 - x) := by
          dsimp [weight]
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · simp [Real.zero_rpow hr2.ne']
          · have h1 := Real.rpow_add (sub_pos.mpr hlt) (r ^ 2 - 1) 1
            rw [sub_add_cancel, Real.rpow_one] at h1; exact h1
        rw [hsub]; ring
      have hi_c1 : IntervalIntegrable (fun x => weight r x * x ^ (k + 1)) volume 0 1 :=
        hc1.intervalIntegrable_of_Icc zero_le_one
      have hi_c2 : IntervalIntegrable
          (fun x => ((k : ℝ) + 1) / r ^ 2 * ((1 - x) ^ (r ^ 2) * x ^ k)) volume 0 1 :=
        (hc2.intervalIntegrable_of_Icc zero_le_one).const_mul _
      dsimp only [g] at hftc
      rw [intervalIntegral.integral_sub hi_c1 hi_c2,
          intervalIntegral.integral_const_mul, hsplit, ih] at hftc
      rw [moment_succ r hr0 k]
      set I1 := ∫ x in (0 : ℝ)..1, weight r x * x ^ (k + 1)
      have hden : r ^ 2 + ((k : ℝ) + 1) ≠ 0 := by positivity
      have hlin : (r ^ 2 + ((k : ℝ) + 1)) * I1 = ((k : ℝ) + 1) * moment r k := by
        have := congrArg (fun z => r ^ 2 * z) hftc
        have hmul : r ^ 2 * (((k : ℝ) + 1) / r ^ 2 * (moment r k - I1)) =
            ((k : ℝ) + 1) * (moment r k - I1) := by field_simp [hr2.ne']
        linarith
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hden, mul_comm I1]
      exact hlin.symm

lemma integral_pow_one_sub_pow (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero,
        integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
      push_cast
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      field_simp [ha1, haf]
  | succ k ih =>
      let F : ℝ → ℝ := fun t => t ^ (a + 1) * (1 - t) ^ (k + 1) / (a + 1 : ℝ)
      let g : ℝ → ℝ := fun t =>
        t ^ a * (1 - t) ^ (k + 1) - ((k + 1 : ℝ) / (a + 1 : ℝ)) * (t ^ (a + 1) * (1 - t) ^ k)
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hFd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => s ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t := by
          simpa using hasDerivAt_pow (a + 1) t
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (k + 1))
            (-(((k + 1 : ℕ) : ℝ) * (1 - t) ^ k)) t := by
          have hs : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          exact ((hasDerivAt_pow (k + 1) (1 - t)).comp t hs).congr_deriv
            (by rw [Nat.add_sub_cancel]; ring)
        refine ((h1.mul h2).div_const ((a : ℝ) + 1)).congr_deriv ?_
        dsimp [g]; push_cast; field_simp [ha1.ne']; ring
      have hc1 : IntervalIntegrable (fun t : ℝ => t ^ a * (1 - t) ^ (k + 1)) volume 0 1 :=
        ((continuous_pow a).mul ((continuous_const.sub continuous_id).pow (k +
          1))).intervalIntegrable 0 1
      have hc2 : IntervalIntegrable (fun t : ℝ => t ^ (a + 1) * (1 - t) ^ k) volume 0 1 :=
        ((continuous_pow (a + 1)).mul ((continuous_const.sub continuous_id).pow
          k)).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hc1.sub (hc2.const_mul _))
      have hF0 : F 0 = 0 := by simp [F]
      have hF1 : F 1 = 0 := by simp [F]
      rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub hc1 (hc2.const_mul _),
          intervalIntegral.integral_const_mul, ih (a + 1)] at hftc
      have heq : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (k + 1)) =
          ((k + 1 : ℝ) / (a + 1 : ℝ)) *
            (((a + 1).factorial * k.factorial : ℝ) / ((a + 1 + k + 1).factorial : ℝ)) :=
        eq_of_sub_eq_zero hftc
      rw [heq, show a + 1 + k + 1 = a + (k + 1) + 1 by omega,
          Nat.factorial_succ a, Nat.factorial_succ k]
      push_cast; field_simp [ha1.ne']

lemma integral_pow_sub_pow (a b : ℕ) (x : ℝ) :
    (∫ v in (0 : ℝ)..x, v ^ a * (x - v) ^ b) =
      ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) * x ^ (a + b + 1) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hsub := intervalIntegral.integral_comp_mul_left (fun t : ℝ => t ^ a * (x - t) ^ b)
      (a := (0 : ℝ)) (b := 1) hx
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    have hfactor : (∫ t in (0 : ℝ)..1, (x * t) ^ a * (x - x * t) ^ b) =
        x ^ (a + b) * ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : x - x * t = x * (1 - t) := by ring
      rw [this, mul_pow, mul_pow, pow_add]; ring
    have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
    have h1 : (∫ v in (0 : ℝ)..x, v ^ a * (x - v) ^ b) =
        x * (x ^ (a + b) * ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) := by
      rw [← hfactor]
      have := congrArg (fun z => x * z) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at this
      exact this.symm
    rw [h1, integral_pow_one_sub_pow, pow_succ]; ring

/-- Power series of `Real.sinc`: `sinc u = ∑' k, (-1)^k * u^(2*k) / (2*k+1)!`. -/
lemma hasSum_sinc (u : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
      (Real.sinc u) := by
  by_cases hu : u = 0
  · subst hu
    rw [Real.sinc_zero]
    have hs : HasSum
        (fun k : ℕ => (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (0 : ℕ) * (0 : ℝ) ^ (2 * 0) / ((2 * 0 + 1).factorial : ℝ)) :=
      hasSum_single 0 fun k hk => by simp [zero_pow (by omega : 2 * k ≠ 0)]
    simpa using hs
  · rw [Real.sinc_of_ne_zero hu]
    have hsin : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        (Real.sin u) := by
      have hre := Complex.reCLM.hasSum (Complex.hasSum_sin (u : ℂ))
      rw [Complex.reCLM_apply, Complex.sin_ofReal_re] at hre
      have hfn : (fun k : ℕ => Complex.reCLM
          ((-1 : ℂ) ^ k * (u : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ))) =
          fun k : ℕ => (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
        ext k; push_cast [← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div]
        exact Complex.ofReal_re _
      simpa only [hfn] using hre
    have heq_fn : (fun k : ℕ => (-1 : ℝ) ^ k * u ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) * u⁻¹) =
        fun k : ℕ => (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
      ext k; rw [pow_succ u (2 * k)]; field_simp [hu]
    have hmul := hsin.mul_right u⁻¹
    rwa [heq_fn, ← div_eq_mul_inv] at hmul

/-- Uniform geometric-factorial tail bound on the `sinc` series on `[-R, R]`. -/
lemma sinc_series_norm_le {R u : ℝ} (hu : |u| ≤ R) (k : ℕ) :
    |(-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k + 1).factorial : ℝ)| ≤
      R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
  have hfp : |((2 * k + 1).factorial : ℝ)| = ((2 * k + 1).factorial : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k + 1)))
  rw [abs_div, hfp, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, one_mul, abs_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu (2 * k))
    (Nat.cast_nonneg _)

/-- Normalized quadratic excess `(score c r f - 1)` with the removable singularity resolved. -/
noncomputable def quadExcess (c r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (c - 1) * (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) +
    2 * r * c * ∫ x in (0 : ℝ)..1, weight r x * f x *
      ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)

lemma sin_div_eq_sinc_mul {c v : ℝ} (hv : v ≠ 0) :
    Real.sin (Real.pi * c * v) / v = Real.pi * c * Real.sinc (Real.pi * c * v) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : Real.pi * c * v ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hv
    rw [Real.sinc_of_ne_zero hne]
    field_simp [hne, hv]

lemma score_eq_sinc (c r : ℝ) (f : ℝ → ℝ) :
    score c r f = c + 2 * r * c * ∫ x in (0 : ℝ)..1, weight r x * f x *
      ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v) := by
  unfold score
  have hinner : ∀ x : ℝ,
      (∫ v in (0 : ℝ)..x, Real.sin (Real.pi * c * v) / v * f (x - v)) =
        (Real.pi * c) * ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v) := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have h0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with v hv _
    rw [sin_div_eq_sinc_mul hv, mul_assoc]
  have hpull : (∫ x in (0 : ℝ)..1, weight r x * f x *
      ((Real.pi * c) * ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v))) =
      (Real.pi * c) * ∫ x in (0 : ℝ)..1, weight r x * f x *
        ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  simp_rw [hinner]
  rw [hpull]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma score_sub_one_of_norm {c r : ℝ} {f : ℝ → ℝ}
    (hn : (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) = 1) :
    score c r f - 1 = quadExcess c r f := by
  rw [score_eq_sinc, quadExcess, hn]; ring

lemma entry_eq_integral {r : ℝ} (hr : 1 ≤ r) (c : ℝ) (i j : ℕ) :
    entry c r i j = (c - 1) * (∫ x in (0 : ℝ)..1, weight r x * x ^ i * x ^ j) +
      2 * r * c * ∫ x in (0 : ℝ)..1, weight r x * x ^ i *
        ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j := by
  unfold entry
  have h1 : (∫ x in (0 : ℝ)..1, weight r x * x ^ i * x ^ j) = moment r (i + j) := by
    rw [← integral_weight_pow hr (i + j)]
    refine intervalIntegral.integral_congr fun x _ => by rw [pow_add, mul_assoc]
  rw [h1]
  congr 1
  let R : ℝ := |Real.pi * c|
  let term : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * Real.pi ^ (2 * k) * c ^ (2 * k + 1) *
      (j.factorial : ℝ) * moment r (i + j + 2 * k + 1) /
      ((2 * k + 1 : ℕ) * ((2 * k + j + 1).factorial : ℝ))
  have hM_sum : Summable (fun k : ℕ => R ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) := by
    have hexp : Summable (fun n : ℕ => R ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial R
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hexp.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega))
    dsimp
    exact div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  -- For each x ∈ [0, 1], evaluate the inner integral by uniform convergence of finite sums
  have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) =
        ∑' k : ℕ, ((-1 : ℝ) ^ k * (Real.pi * c) ^ (2 * k) * (j.factorial : ℝ) /
          ((2 * k + 1 : ℕ) * ((2 * k + j + 1).factorial : ℝ))) * x ^ (2 * k + j + 1) := by
    intro x hx
    let fk : ℕ → ℝ → ℝ := fun k v =>
      ((-1 : ℝ) ^ k * (Real.pi * c * v) ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) * (x - v) ^ j
    have hfk_int : ∀ k, (∫ v in (0 : ℝ)..x, fk k v) =
        ((-1 : ℝ) ^ k * (Real.pi * c) ^ (2 * k) * (j.factorial : ℝ) /
          ((2 * k + 1 : ℕ) * ((2 * k + j + 1).factorial : ℝ))) * x ^ (2 * k + j + 1) := by
      intro k
      have heq : (∫ v in (0 : ℝ)..x, fk k v) =
          ((-1 : ℝ) ^ k * (Real.pi * c) ^ (2 * k) / ((2 * k + 1).factorial : ℝ)) *
            ∫ v in (0 : ℝ)..x, v ^ (2 * k) * (x - v) ^ j := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_
        dsimp [fk]; rw [mul_pow]; ring
      rw [heq, integral_pow_sub_pow, Nat.factorial_succ (2 * k)]
      have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hbig : ((2 * k + j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast at h2k1 ⊢
      field_simp [hfac_ne, h2k1, hbig]
    have hfk_bound : ∀ k, ∀ v ∈ Icc (0 : ℝ) x,
        |fk k v| ≤ R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
      intro k v hv
      dsimp [fk]; rw [abs_mul]
      have h1 : |(-1 : ℝ) ^ k * (Real.pi * c * v) ^ (2 * k) / ((2 * k + 1).factorial : ℝ)| ≤
          R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
        refine sinc_series_norm_le ?_ k
        rw [abs_mul, abs_of_nonneg hv.1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hv.2.trans hx.2)
      have h2 : |(x - v) ^ j| ≤ 1 := by
        rw [abs_pow, abs_of_nonneg (sub_nonneg.mpr hv.2)]
        exact pow_le_one₀ (sub_nonneg.mpr hv.2) (by linarith [hv.1, hx.2])
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    have hsum_int : HasSum (fun k => ∫ v in (0 : ℝ)..x, fk k v)
        (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) := by
      refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs]
          refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
          calc (∫ v in (0 : ℝ)..x, |fk k v|)
              ≤ ∫ _v in (0 : ℝ)..x, R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) :=
                intervalIntegral.integral_mono_on (μ := volume) hx.1
                  ((((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 *
                    k))).div_const
                    _).mul ((continuous_const.sub continuous_id).pow j)).abs.intervalIntegrable 0 x)
                  intervalIntegrable_const (hfk_bound k)
            _ ≤ R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
                simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                exact mul_le_of_le_one_left (by positivity) hx.2) hM_sum
      · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        have htail : Tendsto (fun N => ∑' k, R ^ (2 * (k + N)) / ((2 * (k + N) + 1).factorial : ℝ))
            atTop (nhds 0) :=
          tendsto_sum_nat_add (fun k => R ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
        rcases (Metric.tendsto_atTop.mp htail ε hε) with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hfk_ci : ∀ k, IntervalIntegrable (fk k) volume 0 x := fun k =>
          (((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 * k))).div_const
            _).mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 x
        have hsinc_i : IntervalIntegrable
            (fun v => Real.sinc (Real.pi * c * v) * (x - v) ^ j) volume 0 x :=
          ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
            ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 x
        have hsum_ci : IntervalIntegrable (fun v => ∑ k ∈ Finset.range n, fk k v) volume 0 x :=
          (continuous_finsetSum (Finset.range n) fun k _ =>
            ((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 * k))).div_const
              _).mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 x
        rw [← intervalIntegral.integral_finsetSum (fun k _ => hfk_ci k),
            ← intervalIntegral.integral_sub hsum_ci hsinc_i]
        have hpt : ∀ v ∈ Icc (0 : ℝ) x,
            |Real.sinc (Real.pi * c * v) * (x - v) ^ j - ∑ k ∈ Finset.range n, fk k v| ≤
              ∑' k, R ^ (2 * (k + n)) / ((2 * (k + n) + 1).factorial : ℝ) := by
          intro v hv
          have hvs : HasSum (fun k => fk k v) (Real.sinc (Real.pi * c * v) * (x - v) ^ j) :=
            (hasSum_sinc (Real.pi * c * v)).mul_right ((x - v) ^ j)
          have hsub_s : Real.sinc (Real.pi * c * v) * (x - v) ^ j -
              ∑ k ∈ Finset.range n, fk k v = ∑' k, fk (k + n) v := by
            rw [← hvs.tsum_eq, ← hvs.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
          rw [hsub_s]
          exact abs_tsum_le_of_le (hM_sum.comp_injective (add_left_injective n))
            fun k => hfk_bound (k + n) v hv
        have hdiff_c : Continuous (fun v =>
            |(∑ k ∈ Finset.range n, fk k v) - Real.sinc (Real.pi * c * v) * (x - v) ^ j|) :=
          ((continuous_finsetSum _ fun k _ =>
              ((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 * k))).div_const
                _).mul ((continuous_const.sub continuous_id).pow j)).sub
            ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
              ((continuous_const.sub continuous_id).pow j))).abs
        have h1le := (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
          (intervalIntegral.integral_mono_on (μ := volume) hx.1
            (hdiff_c.intervalIntegrable 0 x) intervalIntegrable_const
            fun v hv => by rw [abs_sub_comm]; exact hpt v hv)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1le
        have hnn : 0 ≤ ∑' k, R ^ (2 * (k + n)) / ((2 * (k + n) + 1).factorial : ℝ) :=
          tsum_nonneg fun _ => by positivity
        have hltε : ∑' k, R ^ (2 * (k + n)) / ((2 * (k + n) + 1).factorial : ℝ) < ε := by
          have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
        exact lt_of_le_of_lt (h1le.trans (mul_le_of_le_one_left hnn hx.2)) hltε
    simp_rw [hfk_int] at hsum_int
    exact hsum_int.tsum_eq.symm
  -- Now exchange outer integral ∫_0^1 weight r x * x^i * (...) dx with ∑' k!
  let ck : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * (Real.pi * c) ^ (2 * k) * (j.factorial : ℝ) /
      ((2 * k + 1 : ℕ) * ((2 * k + j + 1).factorial : ℝ))
  have hck_bd : ∀ k, |ck k| ≤ R ^ (2 * k) / ((2 * k + 1).factorial : ℝ) := by
    intro k
    dsimp [ck]
    have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + j + 1).factorial : ℝ) := by
      positivity
    have hjf : |(j.factorial : ℝ)| = (j.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one,
        one_pow, one_mul, abs_pow, hjf]
    have hle : (j.factorial : ℝ) * ((2 * k + 1).factorial : ℝ) ≤
        ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + j + 1).factorial : ℝ) := by
      have h1 : j.factorial * (2 * k).factorial ≤ (2 * k + j).factorial := by
        have := Nat.choose_pos (show j ≤ 2 * k + j by omega)
        have hmul := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * k + j by omega)
        rw [Nat.add_sub_cancel] at hmul
        nlinarith
      have h2 : (2 * k + 1) * (j.factorial * (2 * k).factorial) ≤
          (2 * k + 1) * (2 * k + j + 1).factorial :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.factorial_le (by omega)))
      have h3 : j.factorial * (2 * k + 1).factorial ≤ (2 * k + 1) * (2 * k + j + 1).factorial := by
        rw [Nat.factorial_succ (2 * k)]; linarith
      exact_mod_cast h3
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hRnn : 0 ≤ R ^ (2 * k) := by positivity
    dsimp [R]; nlinarith
  have hck_sum : Summable (fun k => |ck k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hck_bd hM_sum
  have houter : (∫ x in (0 : ℝ)..1, weight r x * x ^ i *
      (∑' k : ℕ, ck k * x ^ (2 * k + j + 1))) =
        ∑' k : ℕ, ck k * moment r (i + j + 2 * k + 1) := by
    have hterm_eq : ∀ k, (∫ x in (0 : ℝ)..1, weight r x * x ^ i * (ck k * x ^ (2 * k + j + 1))) =
        ck k * moment r (i + j + 2 * k + 1) := fun k => by
      rw [← integral_weight_pow hr (i + j + 2 * k + 1), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have : i + j + 2 * k + 1 = i + (2 * k + j + 1) := by omega
      rw [this, pow_add]; ring
    have hts : Summable (fun k => ck k * moment r (i + j + 2 * k + 1)) :=
      Summable.of_norm_bounded hck_sum fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (moment_pos (by linarith) _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (moment_le_one hr _)
    symm; refine hts.hasSum.tsum_eq.symm.trans ?_
    refine tendsto_nhds_unique hts.hasSum.tendsto_sum_nat ?_
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    rcases (Metric.tendsto_atTop.mp (tendsto_sum_nat_add fun k => |ck k|) ε hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hsum_eq : ∑ k ∈ Finset.range n, ck k * moment r (i + j + 2 * k + 1) =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n,
          weight r x * x ^ i * (ck k * x ^ (2 * k + j + 1)) := by
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => (hterm_eq k).symm
      · intro k _
        exact (((continuousOn_weight hr).mul (continuousOn_id.pow i)).mul
          (continuousOn_const.mul (continuousOn_id.pow _))).intervalIntegrable_of_Icc zero_le_one
    have htot_i : IntervalIntegrable
        (fun x => weight r x * x ^ i * ∑' k, ck k * x ^ (2 * k + j + 1)) volume 0 1 := by
      have hc_ts : ContinuousOn (fun x => ∑' k, ck k * x ^ (2 * k + j + 1)) (Icc 0 1) :=
        continuousOn_tsum (fun k => continuousOn_const.mul (continuousOn_id.pow _)) hck_sum
          fun k x hx => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
      exact (((continuousOn_weight hr).mul (continuousOn_id.pow i)).mul
        hc_ts).intervalIntegrable_of_Icc zero_le_one
    have hfin_i : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n,
        weight r x * x ^ i * (ck k * x ^ (2 * k + j + 1))) volume 0 1 :=
      (continuousOn_finsetSum (Finset.range n) fun k _ =>
        (((continuousOn_weight hr).mul (continuousOn_id.pow i)).mul
          (continuousOn_const.mul (continuousOn_id.pow _)))).intervalIntegrable_of_Icc zero_le_one
    rw [hsum_eq, ← intervalIntegral.integral_sub hfin_i htot_i]
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range n, weight r x * x ^ i * (ck k * x ^ (2 * k + j + 1))) -
          weight r x * x ^ i * ∑' k, ck k * x ^ (2 * k + j + 1)| ≤
          ∑' k, |ck (k + n)| := by
      intro x hx
      rw [abs_sub_comm, ← Finset.mul_sum, ← mul_sub, abs_mul]
      have hw1 : |weight r x * x ^ i| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (weight_nonneg hx.2), abs_pow, abs_of_nonneg hx.1]
        exact mul_le_one₀ (weight_le_one hr hx) (pow_nonneg hx.1 i) (pow_le_one₀ hx.1 hx.2)
      have hsx : Summable (fun k => ck k * x ^ (2 * k + j + 1)) :=
        Summable.of_norm_bounded hck_sum fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
      rw [← hsx.sum_add_tsum_nat_add n, add_sub_cancel_left]
      have htail_s : Summable (fun k => |ck (k + n)|) :=
        hck_sum.comp_injective (add_left_injective n)
      have hts_le : |∑' k, ck (k + n) * x ^ (2 * (k + n) + j + 1)| ≤ ∑' k, |ck (k + n)| :=
        abs_tsum_le_of_le htail_s fun k => by
          rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
      exact (mul_le_mul hw1 hts_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hle1 := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hfin_i.sub htot_i).abs
        intervalIntegrable_const hpt)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hle1
    have hnn : 0 ≤ ∑' k, |ck (k + n)| := tsum_nonneg fun _ => abs_nonneg _
    have hltε : ∑' k, |ck (k + n)| < ε := by
      have := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
    exact lt_of_le_of_lt hle1 hltε
  have hcongr : (∫ x in (0 : ℝ)..1, weight r x * x ^ i *
      ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) =
        ∫ x in (0 : ℝ)..1, weight r x * x ^ i * ∑' k, ck k * x ^ (2 * k + j + 1) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx; rw [hinner x hx]
  rw [hcongr, houter, mul_assoc (2 * r) c]
  congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
  dsimp [ck]; rw [mul_pow, pow_succ c (2 * k)]; ring

lemma polynomialTest_eq_quadExcess {r : ℝ} (hr : 1 ≤ r) (c : ℝ) (p : Polynomial ℚ) :
    polynomialTest c r p = quadExcess c r (fun x => Polynomial.aeval x p) := by
  unfold polynomialTest quadExcess
  have heval : ∀ x : ℝ, Polynomial.aeval x p = ∑ i ∈ p.support, (p.coeff i : ℝ) * x ^ i := by
    intro x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hni => ?_).symm
    have : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hni
    simp [this]
  simp_rw [entry_eq_integral hr c, mul_add, Finset.sum_add_distrib]
  congr 1
  · have hpull1 : (∑ i ∈ p.support, ∑ j ∈ p.support,
        (p.coeff i : ℝ) * (p.coeff j : ℝ) *
          ((c - 1) * ∫ x in (0 : ℝ)..1, weight r x * x ^ i * x ^ j)) =
        (c - 1) * ∑ i ∈ p.support, ∑ j ∈ p.support,
          ∫ x in (0 : ℝ)..1,
            ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i * x ^ j) := by
      simp_rw [Finset.mul_sum, ← intervalIntegral.integral_const_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hpull1]; congr 1
    have hcc : ∀ i j : ℕ, ContinuousOn
        (fun x => ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i * x ^ j)) (Icc 0 1) :=
      fun i j => continuousOn_const.mul (((continuousOn_weight hr).mul
        (continuousOn_id.pow i)).mul (continuousOn_id.pow j))
    have hsum_i : ∀ i : ℕ,
        (∑ j ∈ p.support, ∫ x in (0 : ℝ)..1,
          ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i * x ^ j)) =
        ∫ x in (0 : ℝ)..1, ∑ j ∈ p.support,
          ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i * x ^ j) :=
      fun i => (intervalIntegral.integral_finsetSum fun j _ =>
        (hcc i j).intervalIntegrable_of_Icc zero_le_one).symm
    simp_rw [hsum_i]
    rw [← intervalIntegral.integral_finsetSum fun i _ =>
      (continuousOn_finsetSum p.support fun j _ => hcc i j).intervalIntegrable_of_Icc zero_le_one]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [heval x, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hpull2 : (∑ i ∈ p.support, ∑ j ∈ p.support,
        (p.coeff i : ℝ) * (p.coeff j : ℝ) *
          (2 * r * c * ∫ x in (0 : ℝ)..1, weight r x * x ^ i *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j)) =
        2 * r * c * ∑ i ∈ p.support, ∑ j ∈ p.support,
          (p.coeff i : ℝ) * (p.coeff j : ℝ) *
            ∫ x in (0 : ℝ)..1, weight r x * x ^ i *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hpull2]; congr 1
    have hci : ∀ i j : ℕ, IntervalIntegrable (fun x => (p.coeff i : ℝ) * (p.coeff j : ℝ) *
        (weight r x * x ^ i * ∫ v in (0 : ℝ)..x,
          Real.sinc (Real.pi * c * v) * (x - v) ^ j)) volume 0 1 := by
      intro i j
      have hinc : Continuous (fun x =>
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) := by
        -- expand (x - v)^j by binomial theorem!
        have heq : (fun x => ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) =
            fun x => ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * x ^ m *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (-v) ^ (j - m) := by
          ext x
          have htm : ∀ m : ℕ, IntervalIntegrable
              (fun v => ((j.choose m : ℝ) * x ^ m) *
                (Real.sinc (Real.pi * c * v) * (-v) ^ (j - m))) volume 0 x := fun m =>
            (continuous_const.mul ((Real.continuous_sinc.comp
              (continuous_const.mul continuous_id)).mul
              (continuous_neg.pow _))).intervalIntegrable 0 x
          simp_rw [← intervalIntegral.integral_const_mul]
          rw [← intervalIntegral.integral_finsetSum fun m _ => htm m]
          refine intervalIntegral.integral_congr fun v _ => ?_
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [heq]
        refine continuous_finsetSum _ fun m _ =>
          (continuous_const.mul (continuous_pow m)).mul ?_
        exact intervalIntegral.continuous_primitive (fun a b =>
          ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
            (continuous_neg.pow _)).intervalIntegrable a b) 0
      exact (continuousOn_const.mul (((continuousOn_weight hr).mul (continuousOn_id.pow i)).mul
        hinc.continuousOn)).intervalIntegrable_of_Icc zero_le_one
    have hci' : ∀ i j : ℕ, IntervalIntegrable (fun x => ((p.coeff i : ℝ) * (p.coeff j : ℝ)) *
        (weight r x * x ^ i * ∫ v in (0 : ℝ)..x,
          Real.sinc (Real.pi * c * v) * (x - v) ^ j)) volume 0 1 := fun i j => hci i j
    have hpull_ij : ∀ i j : ℕ, (p.coeff i : ℝ) * (p.coeff j : ℝ) *
        (∫ x in (0 : ℝ)..1, weight r x * x ^ i *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) =
        ∫ x in (0 : ℝ)..1, ((p.coeff i : ℝ) * (p.coeff j : ℝ)) *
          (weight r x * x ^ i *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) :=
      fun _ _ => (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [hpull_ij]
    have hsi : ∀ i : ℕ, (∑ j ∈ p.support, ∫ x in (0 : ℝ)..1,
        ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j)) =
        ∫ x in (0 : ℝ)..1, ∑ j ∈ p.support,
          ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j) :=
      fun i => (intervalIntegral.integral_finsetSum fun j _ => hci' i j).symm
    simp_rw [hsi]
    have hsi_int : ∀ i : ℕ, IntervalIntegrable (fun x => ∑ j ∈ p.support,
        ((p.coeff i : ℝ) * (p.coeff j : ℝ)) * (weight r x * x ^ i *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j)) volume 0 1 :=
      fun i => (IntervalIntegrable.sum (μ := volume) (a := (0 : ℝ)) (b := 1) p.support
        fun j _ => hci' i j).congr fun x _ => by simp [Finset.sum_apply]
    rw [← intervalIntegral.integral_finsetSum fun i _ => hsi_int i]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [heval x]
    have hinner_eq : (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * Polynomial.aeval (x - v) p) =
        ∑ j ∈ p.support, (p.coeff j : ℝ) *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * (x - v) ^ j := by
      simp_rw [heval, Finset.mul_sum]
      have hj_i : ∀ j : ℕ, IntervalIntegrable
          (fun v => Real.sinc (Real.pi * c * v) * ((p.coeff j : ℝ) * (x - v) ^ j))
          volume 0 x := fun j =>
        ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.mul ((continuous_const.sub continuous_id).pow
            j))).intervalIntegrable 0 x
      rw [intervalIntegral.integral_finsetSum fun j _ => hj_i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by ring
    rw [hinner_eq, Finset.mul_sum (a := weight r x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Section 2: Explicit rational witness for `c₀ < 10309527 / 20000000` -/

private lemma witness_ak_bounds :
    let r : ℝ := ((75 / 61 : ℚ) : ℝ)
    let q : Fin 5 → ℚ := ![250, 222, -35, -61, 11]
    let ak : ℕ → ℝ := fun k => ∑ d ∈ Finset.range 9,
      moment r (d + 2 * k + 1) * ∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = d then
          (q i : ℝ) * (q j : ℝ) *
            (1 / ∏ l ∈ Finset.range (2 * k + 1), (((j : ℕ) + 1 + l : ℕ) : ℝ))
        else 0
    (74242893 : ℝ) / 10000000000 < ak 4 ∧
    ak 5 < (512024 : ℝ) / 10000000000 ∧
    (2596 : ℝ) / 10000000000 < ak 6 := by
  intro r q ak
  have hq0 : q 0 = 250 := rfl
  have hq1 : q 1 = 222 := rfl
  have hq2 : q 2 = -35 := rfl
  have hq3 : q 3 = -61 := rfl
  have hq4 : q 4 = 11 := rfl
  have hfin3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hfin4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [ak]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
      Fin.isValue, hq0, hq1, hq2, hq3, hq4, Fin.val_zero, Fin.val_one, Fin.val_two,
      hfin3, hfin4, moment, r, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num

lemma exists_trialParameter_lt :
    ∃ c ∈ trialParameters, c < 10309527 / 20000000 := by
  let c : ℝ := 515476349 / 1000000000
  let rq : ℚ := 75 / 61
  let r : ℝ := (rq : ℝ)
  let q : Fin 5 → ℚ := ![250, 222, -35, -61, 11]
  let p : Polynomial ℚ := ∑ i : Fin 5, Polynomial.monomial (i : ℕ) (q i)
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hc_lt : c < 10309527 / 20000000 := by dsimp [c]; norm_num
  have hrq : (1 : ℚ) ≤ rq := by dsimp [rq]; norm_num
  have hr : (1 : ℝ) ≤ r := by dsimp [r]; exact_mod_cast hrq
  refine ⟨c, ⟨hc_pos, rq, hrq, p, ?_⟩, hc_lt⟩
  have hcoeff : ∀ i : Fin 5, p.coeff (i : ℕ) = q i := fun i => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i (fun b _ hb => if_neg (Fin.val_ne_of_ne hb))
      (fun h => False.elim (h (Finset.mem_univ i))), if_pos rfl]
  have hsupp : p.support ⊆ Finset.image (fun i : Fin 5 => (i : ℕ)) Finset.univ := by
    intro n hn
    rw [Polynomial.mem_support_iff] at hn
    by_contra hni
    apply hn
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun i _ => if_neg fun heq => hni ?_
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  have hpt_eq : polynomialTest c r p =
      ∑ i : Fin 5, ∑ j : Fin 5, (q i : ℝ) * (q j : ℝ) * entry c r i j := by
    unfold polynomialTest
    rw [Finset.sum_subset hsupp fun n _ hns => by
      have hz : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hns
      exact Finset.sum_eq_zero fun j _ => by rw [hz]; simp]
    have h2 : ∀ n, ∑ j ∈ p.support, (p.coeff n : ℝ) * (p.coeff j : ℝ) * entry c r n j =
        ∑ j ∈ Finset.image (fun i : Fin 5 => (i : ℕ)) Finset.univ,
          (p.coeff n : ℝ) * (p.coeff j : ℝ) * entry c r n j := fun n =>
      Finset.sum_subset hsupp fun m _ hms => by
        have hz : p.coeff m = 0 := Polynomial.notMem_support_iff.mp hms
        rw [hz]; simp
    simp_rw [h2, Finset.sum_image (fun a _ b _ h => Fin.ext h), hcoeff]
  rw [hpt_eq]
  -- Split each entry's tsum into range 8 + tail (k + 8)
  let tk : Fin 5 → Fin 5 → ℕ → ℝ := fun i j k =>
    (-1 : ℝ) ^ k * Real.pi ^ (2 * k) * c ^ (2 * k + 1) *
      ((j : ℕ).factorial : ℝ) * moment r ((i : ℕ) + (j : ℕ) + 2 * k + 1) /
      ((2 * k + 1 : ℕ) * ((2 * k + (j : ℕ) + 1).factorial : ℝ))
  have hpi_lo : (314159265358 : ℝ) / 100000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265359 : ℝ) / 100000000000 := by linarith [Real.pi_lt_d20]
  have hpic_sq : (Real.pi * c) ^ 2 ≤ 3 := by
    have h1 : 0 ≤ Real.pi * c := by positivity
    have h2 : Real.pi * c ≤ 164 / 100 := by
      have := mul_lt_mul'' (show Real.pi < 315 / 100 by linarith [hpi_hi])
        (show c < 52 / 100 by dsimp [c]; norm_num) Real.pi_pos.le hc_pos.le
      linarith
    calc (Real.pi * c) ^ 2 ≤ (164 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ ≤ 3 := by norm_num
  have htk_bd : ∀ i j k, |tk i j k| ≤ (3 : ℝ) ^ k / ((2 * k + 1 : ℕ) * ((2 * k + 1).factorial :
    ℝ)) := by
    intro i j k
    dsimp [tk]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos Real.pi_pos _), abs_of_pos (pow_pos hc_pos _),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        abs_of_pos (moment_pos (by linarith) _),
        abs_of_pos (by positivity)]
    have hpc : Real.pi ^ (2 * k) * c ^ (2 * k + 1) ≤ (3 : ℝ) ^ k := by
      rw [pow_succ c (2 * k), ← mul_assoc, ← mul_pow]
      have hpow : (Real.pi * c) ^ (2 * k) ≤ (3 : ℝ) ^ k := by
        rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hpic_sq k
      exact (mul_le_of_le_one_right (by positivity) (by dsimp [c]; norm_num : c ≤ 1)).trans hpow
    have hmom : moment r ((i : ℕ) + (j : ℕ) + 2 * k + 1) ≤ 1 := moment_le_one hr _
    have hfac : ((j : ℕ).factorial : ℝ) / ((2 * k + (j : ℕ) + 1).factorial : ℝ) ≤
        1 / ((2 * k + 1).factorial : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
      have h1 : (j : ℕ).factorial * (2 * k + 1).factorial ≤ (2 * k + 1 + (j : ℕ)).factorial := by
        have hch := Nat.choose_pos (show (j : ℕ) ≤ 2 * k + 1 + (j : ℕ) by omega)
        have hm := Nat.choose_mul_factorial_mul_factorial
          (show (j : ℕ) ≤ 2 * k + 1 + (j : ℕ) by omega)
        rw [Nat.add_sub_cancel] at hm; nlinarith
      rw [show 2 * k + (j : ℕ) + 1 = 2 * k + 1 + (j : ℕ) by omega]
      exact_mod_cast h1
    have hnum : Real.pi ^ (2 * k) * c ^ (2 * k + 1) * ((j : ℕ).factorial : ℝ) *
        moment r ((i : ℕ) + (j : ℕ) + 2 * k + 1) ≤ (3 : ℝ) ^ k * ((j : ℕ).factorial : ℝ) := by
      have h1 : Real.pi ^ (2 * k) * c ^ (2 * k + 1) * ((j : ℕ).factorial : ℝ) *
          moment r ((i : ℕ) + (j : ℕ) + 2 * k + 1) ≤
          Real.pi ^ (2 * k) * c ^ (2 * k + 1) * ((j : ℕ).factorial : ℝ) :=
        mul_le_of_le_one_right (by positivity) hmom
      exact h1.trans (mul_le_mul_of_nonneg_right hpc (Nat.cast_nonneg _))
    calc _ ≤ (3 : ℝ) ^ k * ((j : ℕ).factorial : ℝ) /
            ((2 * k + 1 : ℕ) * ((2 * k + (j : ℕ) + 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((3 : ℝ) ^ k / (2 * k + 1 : ℕ)) *
            (((j : ℕ).factorial : ℝ) / ((2 * k + (j : ℕ) + 1).factorial : ℝ)) := by ring
      _ ≤ ((3 : ℝ) ^ k / (2 * k + 1 : ℕ)) * (1 / ((2 * k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (3 : ℝ) ^ k / ((2 * k + 1 : ℕ) * ((2 * k + 1).factorial : ℝ)) := by ring
  set N17 : ℕ := (17 : ℕ).factorial with hN17_def
  have hF17_pos : (0 : ℝ) < (N17 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 17)
  have hgeom_bd : ∀ m : ℕ,
      (3 : ℝ) ^ (m + 8) / ((2 * (m + 8) + 1 : ℕ) * ((2 * (m + 8) + 1).factorial : ℝ)) ≤
        ((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * ((1 : ℝ) / 114) ^ m := by
    intro m
    have hfac_step : ∀ n : ℕ,
        (3 : ℝ) ^ (n + 8) / ((2 * (n + 8) + 1).factorial : ℝ) ≤
          ((3 : ℝ) ^ 8 / (N17 : ℝ)) * ((1 : ℝ) / 114) ^ n := by
      intro n; induction n with
      | zero => simp [hN17_def]
      | succ n ih =>
          let M : ℕ := 2 * (n + 8) + 1
          have hM17 : 17 ≤ M := by dsimp [M]; omega
          have hidx : 2 * (n + 1 + 8) + 1 = M + 2 := by dsimp [M]; omega
          have hstep : ((M + 2).factorial : ℝ) =
              (((M + 2) * (M + 1) : ℕ) : ℝ) * (M.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          let D : ℝ := (((M + 2) * (M + 1) : ℕ) : ℝ)
          have hD_ge : (342 : ℝ) ≤ D := by
            dsimp [D]
            have hnat : 342 ≤ (M + 2) * (M + 1) :=
              Nat.mul_le_mul (by omega : 19 ≤ M + 2) (by omega : 18 ≤ M + 1)
            exact_mod_cast hnat
          have hD_pos : 0 < D := by linarith
          have h3_div : (3 : ℝ) / D ≤ 1 / 114 := by
            rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
          change (3 : ℝ) ^ (n + 8 + 1) / ((2 * (n + 1 + 8) + 1).factorial : ℝ) ≤ _
          rw [hidx, hstep, pow_succ (3 : ℝ)]
          change (3 : ℝ) ^ (n + 8) * 3 / (D * (M.factorial : ℝ)) ≤ _
          rw [show (3 : ℝ) ^ (n + 8) * 3 / (D * (M.factorial : ℝ)) =
            ((3 : ℝ) ^ (n + 8) / (M.factorial : ℝ)) * (3 / D) by ring]
          have h1 : 0 ≤ (3 : ℝ) / D := div_nonneg (by norm_num) hD_pos.le
          have h2 : 0 ≤ ((3 : ℝ) ^ 8 / (N17 : ℝ)) * ((1 : ℝ) / 114) ^ n :=
            mul_nonneg (div_nonneg (by norm_num) hF17_pos.le) (by positivity)
          exact (mul_le_mul ih h3_div h1 h2).trans_eq (by rw [pow_succ]; ring)
    let K : ℝ := ((2 * (m + 8) + 1 : ℕ) : ℝ)
    have h17 : (17 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (show 17 ≤ 2 * (m + 8) + 1 by omega)
    let A : ℝ := (3 : ℝ) ^ (m + 8) / ((2 * (m + 8) + 1).factorial : ℝ)
    have hA_nn : 0 ≤ A := div_nonneg (by positivity) (Nat.cast_nonneg _)
    change (3 : ℝ) ^ (m + 8) / (K * ((2 * (m + 8) + 1).factorial : ℝ)) ≤ _
    calc (3 : ℝ) ^ (m + 8) / (K * ((2 * (m + 8) + 1).factorial : ℝ))
        = (1 / K) * A := by dsimp [A]; ring
      _ ≤ (1 / 17) * (((3 : ℝ) ^ 8 / (N17 : ℝ)) * ((1 : ℝ) / 114) ^ m) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) h17) (hfac_step m)
            hA_nn (by norm_num)
      _ = _ := by ring
  have htk_sum : ∀ i j, Summable (tk i j) := fun i j => by
    refine (summable_nat_add_iff 8).mp ?_
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 114 < 1)).mul_left _)
      fun m => by rw [Real.norm_eq_abs]; exact (htk_bd i j (m + 8)).trans (hgeom_bd m)
  have htail_ij : ∀ i j, |∑' m : ℕ, tk i j (m + 8)| ≤
      ((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * (114 / 113) := fun i j => by
    have hgs : Summable (fun m : ℕ =>
        ((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * ((1 : ℝ) / 114) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc |∑' m, tk i j (m + 8)|
        ≤ ∑' m, ((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * ((1 : ℝ) / 114) ^ m :=
          abs_tsum_le_of_le hgs (fun m => (htk_bd i j (m + 8)).trans (hgeom_bd m))
      _ = ((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * (114 / 113) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; norm_num
  -- Rewrite full sum = base + ∑ k ∈ range 8, mainTerm k + tail
  let ak : ℕ → ℝ := fun k => ∑ i : Fin 5, ∑ j : Fin 5,
    (q i : ℝ) * (q j : ℝ) * ((j : ℕ).factorial : ℝ) *
      moment r ((i : ℕ) + (j : ℕ) + 2 * k + 1) / ((2 * k + (j : ℕ) + 1).factorial : ℝ)
  let base : ℝ := (c - 1) * ∑ i : Fin 5, ∑ j : Fin 5,
    (q i : ℝ) * (q j : ℝ) * moment r ((i : ℕ) + (j : ℕ))
  let mainTerm : ℕ → ℝ := fun k =>
    2 * r * (-1 : ℝ) ^ k * Real.pi ^ (2 * k) * c ^ (2 * k + 1) * ak k / (2 * k + 1 : ℕ)
  let tail : ℝ := 2 * r * ∑ i : Fin 5, ∑ j : Fin 5,
    (q i : ℝ) * (q j : ℝ) * ∑' m : ℕ, tk i j (m + 8)
  have hdecomp : (∑ i : Fin 5, ∑ j : Fin 5, (q i : ℝ) * (q j : ℝ) * entry c r i j) =
      base + (∑ k ∈ Finset.range 8, mainTerm k) + tail := by
    have hent : ∀ i j : Fin 5, entry c r i j =
        (c - 1) * moment r ((i : ℕ) + (j : ℕ)) +
          2 * r * (∑ k ∈ Finset.range 8, tk i j k) +
          2 * r * ∑' m : ℕ, tk i j (m + 8) := fun i j => by
      unfold entry
      change (c - 1) * moment r _ + 2 * r * ∑' k, tk i j k = _
      rw [← (htk_sum i j).sum_add_tsum_nat_add 8]; ring
    simp_rw [hent, mul_add, Finset.sum_add_distrib]
    congr 1; congr 1
    · dsimp [base]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    · calc (∑ i : Fin 5, ∑ j : Fin 5,
            (q i : ℝ) * (q j : ℝ) * (2 * r * ∑ k ∈ Finset.range 8, tk i j k))
          = ∑ i : Fin 5, ∑ k ∈ Finset.range 8, ∑ j : Fin 5,
              (q i : ℝ) * (q j : ℝ) * (2 * r * tk i j k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range 8, ∑ i : Fin 5, ∑ j : Fin 5,
              (q i : ℝ) * (q j : ℝ) * (2 * r * tk i j k) := Finset.sum_comm
        _ = ∑ k ∈ Finset.range 8, mainTerm k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [mainTerm, ak, tk]
            simp_rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · dsimp [tail]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdecomp]
  -- Bound |tail| < 1 / 100000
  have htail_lt : |tail| < 1 / 100000 := by
    dsimp [tail]
    rw [abs_mul, abs_of_pos (by dsimp [r, rq]; norm_num)]
    have hsum_le : |∑ i : Fin 5, ∑ j : Fin 5, (q i : ℝ) * (q j : ℝ) * ∑' m, tk i j (m + 8)| ≤
        (∑ i : Fin 5, ∑ j : Fin 5, |(q i : ℝ) * (q j : ℝ)|) *
          (((3 : ℝ) ^ 8 / (17 * (N17 : ℝ))) * (114 / 113)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (htail_ij i j) (abs_nonneg _)
    have hSq : (∑ i : Fin 5, ∑ j : Fin 5, |(q i : ℝ) * (q j : ℝ)|) = 335241 := by
      simp [Fin.sum_univ_five, Fin.isValue, q]; norm_num
    rw [hSq] at hsum_le
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le (by dsimp [r, rq]; norm_num)) ?_
    rw [hN17_def]; dsimp [r, rq]; norm_num [Nat.factorial]
  -- Bound base and each mainTerm k for k = 0..7 using decoupled 10-digit rational bounds!
  have hq0 : q 0 = 250 := rfl
  have hq1 : q 1 = 222 := rfl
  have hq2 : q 2 = -35 := rfl
  have hq3 : q 3 = -61 := rfl
  have hq4 : q 4 = 11 := rfl
  have hfin3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have hfin4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hfr : ∀ a m : ℕ, ((a.factorial : ℝ) / ((m + a + 1).factorial : ℝ)) =
      1 / ∏ l ∈ Finset.range (m + 1), ((a + 1 + l : ℕ) : ℝ) := fun a m => by
    have hprod : ∀ t : ℕ, ((t + a).factorial : ℝ) =
        (a.factorial : ℝ) * ∏ l ∈ Finset.range t, ((a + 1 + l : ℕ) : ℝ) := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
          rw [show t + 1 + a = (t + a) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
              ih, Finset.prod_range_succ, show a + 1 + t = t + a + 1 by omega]
          ring
    rw [show m + a + 1 = (m + 1) + a by omega, hprod (m + 1)]
    have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [haf]
  have hbase : (-338561885393229 : ℝ) / 10000000000 < base := by
    dsimp [base, c, r, rq, moment]
    simp only [Fin.sum_univ_five, Fin.isValue, hq0, hq1, hq2, hq3, hq4,
      Fin.val_zero, Fin.val_one, Fin.val_two, hfin3, hfin4,
      Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
    norm_num
  have heven : ∀ (k : ℕ) (a_lo b_lo : ℝ), Even k → 0 < a_lo → a_lo < ak k →
      b_lo < 2 * r * ((314159265358 : ℝ) / 100000000000) ^ (2 * k) * c ^ (2 * k + 1) * a_lo /
        (2 * k + 1 : ℕ) → b_lo < mainTerm k := by
    intro k a_lo b_lo hk halo hak hblo
    refine lt_of_lt_of_le hblo ?_
    dsimp [mainTerm]
    rw [hk.neg_one_pow, mul_one]
    have hp : ((314159265358 : ℝ) / 100000000000) ^ (2 * k) ≤ Real.pi ^ (2 * k) :=
      pow_le_pow_left₀ (by norm_num) hpi_lo.le _
    have hr_nn : 0 ≤ 2 * r := by dsimp [r, rq]; norm_num
    have hc_nn : 0 ≤ c ^ (2 * k + 1) := pow_nonneg hc_pos.le _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hr_nn) hc_nn)
      hak.le halo.le (by positivity)
  have hodd : ∀ (k : ℕ) (a_hi b_lo : ℝ), Odd k → 0 < a_hi → ak k < a_hi →
      b_lo < -(2 * r * ((314159265359 : ℝ) / 100000000000) ^ (2 * k) * c ^ (2 * k + 1) * a_hi /
        (2 * k + 1 : ℕ)) → b_lo < mainTerm k := by
    intro k a_hi b_lo hk hahi hak hblo
    refine lt_of_lt_of_le hblo ?_
    dsimp [mainTerm]
    rw [hk.neg_one_pow, mul_neg, mul_one, neg_mul, neg_mul, neg_mul, neg_div, neg_le_neg_iff]
    by_cases hak_nn : 0 ≤ ak k
    · have hp : Real.pi ^ (2 * k) ≤ ((314159265359 : ℝ) / 100000000000) ^ (2 * k) :=
        pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le _
      have hr_nn : 0 ≤ 2 * r := by dsimp [r, rq]; norm_num
      have hc_nn : 0 ≤ c ^ (2 * k + 1) := pow_nonneg hc_pos.le _
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hr_nn) hc_nn)
        hak.le hak_nn (by positivity)
    · have hneg : 2 * r * Real.pi ^ (2 * k) * c ^ (2 * k + 1) * ak k / (2 * k + 1 : ℕ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by dsimp [r, rq]; positivity) (le_of_not_ge hak_nn))
          (by positivity)
      exact hneg.trans (by dsimp [r, rq]; positivity)
  -- Helper: evaluate `ak k` fast by factoring out `moment r (d + 2*k + 1)`
  have hak_eval : ∀ k : ℕ, ak k = ∑ d ∈ Finset.range 9,
      moment r (d + 2 * k + 1) * ∑ i : Fin 5, ∑ j : Fin 5,
        if (i : ℕ) + (j : ℕ) = d then
          (q i : ℝ) * (q j : ℝ) *
            (1 / ∏ l ∈ Finset.range (2 * k + 1), (((j : ℕ) + 1 + l : ℕ) : ℝ))
        else 0 := fun k => by
    simp_rw [← hfr _ (2 * k)]
    symm
    calc (∑ d ∈ Finset.range 9, moment r (d + 2 * k + 1) * ∑ i : Fin 5, ∑ j : Fin 5,
            if (i : ℕ) + (j : ℕ) = d then
              (q i : ℝ) * (q j : ℝ) * (((j : ℕ).factorial : ℝ) /
                ((2 * k + (j : ℕ) + 1).factorial : ℝ)) else 0)
        = ∑ i : Fin 5, ∑ d ∈ Finset.range 9, ∑ j : Fin 5,
            moment r (d + 2 * k + 1) * (if (i : ℕ) + (j : ℕ) = d then
              (q i : ℝ) * (q j : ℝ) * (((j : ℕ).factorial : ℝ) /
                ((2 * k + (j : ℕ) + 1).factorial : ℝ)) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ d ∈ Finset.range 9,
            moment r (d + 2 * k + 1) * (if (i : ℕ) + (j : ℕ) = d then
              (q i : ℝ) * (q j : ℝ) * (((j : ℕ).factorial : ℝ) /
                ((2 * k + (j : ℕ) + 1).factorial : ℝ)) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ak k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single ((i : ℕ) + (j : ℕ))
            (fun d _ hd => by simp [Ne.symm hd])
            (fun h => False.elim (h (Finset.mem_range.mpr (by omega))))]
          simp only [↓reduceIte]; ring
  have hk0 : (357255376555012 : ℝ) / 10000000000 < mainTerm 0 :=
    heven 0 (281843877831093 / 10000000000) _ Even.zero (by norm_num)
      (by rw [show ak 0 = _ from hak_eval 0]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
            Fin.isValue, hq0, hq1, hq2, hq3, hq4, Fin.val_zero, Fin.val_one, Fin.val_two,
            hfin3, hfin4, moment, r, rq, Finset.prod_range_succ,
            Finset.prod_range_zero]
          norm_num)
      (by dsimp [r, rq, c]; norm_num)
  have hk1 : (-19513404072974 : ℝ) / 10000000000 < mainTerm 1 :=
    hodd 1 (17610305557990 / 10000000000) _ odd_one (by norm_num)
      (by rw [show ak 1 = _ from hak_eval 1]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
            Fin.isValue, hq0, hq1, hq2, hq3, hq4, Fin.val_zero, Fin.val_one, Fin.val_two,
            hfin3, hfin4, moment, r, rq, Finset.prod_range_succ,
            Finset.prod_range_zero]
          norm_num)
      (by dsimp [r, rq, c]; norm_num)
  have hk2 : (843878376129 : ℝ) / 10000000000 < mainTerm 2 :=
    heven 2 (483999851918 / 10000000000) _ ⟨1, rfl⟩ (by norm_num)
      (by rw [show ak 2 = _ from hak_eval 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
            Fin.isValue, hq0, hq1, hq2, hq3, hq4, Fin.val_zero, Fin.val_one, Fin.val_two,
            hfin3, hfin4, moment, r, rq, Finset.prod_range_succ,
            Finset.prod_range_zero]
          norm_num)
      (by dsimp [r, rq, c]; norm_num)
  have hk3 : (-24452515670 : ℝ) / 10000000000 < mainTerm 3 :=
    hodd 3 (7486860112 / 10000000000) _ ⟨1, rfl⟩ (by norm_num)
      (by rw [show ak 3 = _ from hak_eval 3]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
            Fin.isValue, hq0, hq1, hq2, hq3, hq4, Fin.val_zero, Fin.val_one, Fin.val_two,
            hfin3, hfin4, moment, r, rq, Finset.prod_range_succ,
            Finset.prod_range_zero]
          norm_num)
      (by dsimp [r, rq, c]; norm_num)
  rcases witness_ak_bounds with ⟨hak4, hak5, hak6⟩
  have hk4 : (494596994 : ℝ) / 10000000000 < mainTerm 4 :=
    heven 4 (74242893 / 10000000000) _ ⟨2, rfl⟩ (by norm_num)
      (by rwa [hak_eval 4]) (by dsimp [r, rq, c]; norm_num)
  have hk5 : (-7319043 : ℝ) / 10000000000 < mainTerm 5 :=
    hodd 5 (512024 / 10000000000) _ ⟨2, rfl⟩ (by norm_num)
      (by rwa [hak_eval 5]) (by dsimp [r, rq, c]; norm_num)
  have hk6 : (82339 : ℝ) / 10000000000 < mainTerm 6 :=
    heven 6 (2596 / 10000000000) _ ⟨3, rfl⟩ (by norm_num)
      (by rwa [hak_eval 6]) (by dsimp [r, rq, c]; norm_num)
  have hk7 : (-186000 : ℝ) / 10000000000 < mainTerm 7 := by
    refine hodd 7 (257 / 1000000000) _ ⟨3, rfl⟩ (by norm_num) ?_ (by dsimp [r, rq, c]; norm_num)
    generalize hN15 : (15 : ℕ).factorial = N15
    have hN15_pos : (0 : ℝ) < (N15 : ℝ) := by
      rw [← hN15]; exact Nat.cast_pos.mpr (Nat.factorial_pos 15)
    have hak7_le : ak 7 ≤ ∑ i : Fin 5, ∑ j : Fin 5,
        |(q i : ℝ)| * |(q j : ℝ)| * (1 / (N15 : ℝ)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      have hm_le : |moment r ((i : ℕ) + (j : ℕ) + 2 * 7 + 1)| ≤ 1 := by
        rw [abs_of_pos (moment_pos (zero_lt_one.trans_le hr) _)]; exact moment_le_one hr _
      generalize hFj : ((j : ℕ).factorial : ℝ) / ((2 * 7 + (j : ℕ) + 1).factorial : ℝ) = fj
      have hfj_nn : 0 ≤ fj := by
        rw [← hFj]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hf_le : fj ≤ 1 / (N15 : ℝ) := by
        have hle_nat : (j : ℕ).factorial * N15 ≤ (15 + (j : ℕ)).factorial := by
          rw [← hN15]
          have hstep : ∀ t : ℕ, t.factorial * (15 : ℕ).factorial ≤ (15 + t).factorial := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
                rw [Nat.factorial_succ, Nat.mul_assoc, Nat.add_succ, Nat.factorial_succ]
                exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_add_left t 15)) ih
          exact hstep (j : ℕ)
        rw [← hFj, show 2 * 7 + (j : ℕ) + 1 = 15 + (j : ℕ) by omega,
            div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) hN15_pos, one_mul]
        exact_mod_cast hle_nat
      have hrw : (q i : ℝ) * (q j : ℝ) * ((j : ℕ).factorial : ℝ) *
            moment r ((i : ℕ) + (j : ℕ) + 2 * 7 + 1) / ((2 * 7 + (j : ℕ) + 1).factorial : ℝ) =
          (q i : ℝ) * (q j : ℝ) * fj * moment r ((i : ℕ) + (j : ℕ) + 2 * 7 + 1) := by
        rw [← hFj]; ring
      rw [hrw, abs_mul, abs_mul, abs_mul, abs_of_nonneg hfj_nn]
      have hqij_nn : 0 ≤ |(q i : ℝ)| * |(q j : ℝ)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hinv_nn : 0 ≤ 1 / (N15 : ℝ) := div_nonneg zero_le_one hN15_pos.le
      calc |(q i : ℝ)| * |(q j : ℝ)| * fj * |moment r ((i : ℕ) + (j : ℕ) + 2 * 7 + 1)|
          ≤ |(q i : ℝ)| * |(q j : ℝ)| * (1 / (N15 : ℝ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf_le hqij_nn) hm_le
              (abs_nonneg _) (mul_nonneg hqij_nn hinv_nn)
        _ = _ := mul_one _
    refine lt_of_le_of_lt hak7_le ?_
    have hsq_sum : (∑ i : Fin 5, ∑ j : Fin 5,
        |(q i : ℝ)| * |(q j : ℝ)| * (1 / (N15 : ℝ))) =
        ((∑ i : Fin 5, |(q i : ℝ)|) ^ 2) / (N15 : ℝ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hsq_sum]
    have hq_abs : (∑ i : Fin 5, |(q i : ℝ)|) = 579 := by
      simp only [Fin.sum_univ_five, Fin.isValue, hq0, hq1, hq2, hq3, hq4]; norm_num
    rw [hq_abs, ← hN15]; norm_num [Nat.factorial]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have htail_ge : -(1 / 100000 : ℝ) < tail := (abs_lt.mp htail_lt).1
  linarith

/-! ### Section 3: Symmetrization, positive-definiteness, and Weierstrass density -/

lemma score_eq_double_integral {r : ℝ} (hr : 1 ≤ r) (c : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    score c r f = c + r * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y := by
  rw [score_eq_sinc]
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ => weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) *
        f p.1 * f p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hw : ContinuousOn (fun p : ℝ × ℝ => weight r (max p.1 p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
        fun p hp => ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
    have hs : ContinuousOn (fun p : ℝ × ℝ => Real.sinc (Real.pi * c * (p.1 - p.2)))
        (Icc 0 1 ×ˢ Icc 0 1) :=
      (Real.continuous_sinc.comp (continuous_const.mul
        (continuous_fst.sub continuous_snd))).continuousOn
    have hf1 : ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      hf.comp continuous_fst.continuousOn fun _ hp => hp.1
    have hf2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hf.comp continuous_snd.continuousOn fun _ hp => hp.2
    exact (((hw.mul continuousOn_const).mul hs).mul hf1).mul hf2
  let J : ℝ := ∫ x in (0 : ℝ)..1, weight r x * f x *
    ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y
  have hsub_v : (∫ x in (0 : ℝ)..1, weight r x * f x *
      ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) = J := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u => Real.sinc (Real.pi * c * u) * f (x - u)) x (a := (0 : ℝ)) (b := x)
    simp only [sub_self, sub_zero] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun y _ => by
      rw [show x - (x - y) = y by ring])
  rw [hsub_v]
  -- Split ∫_0^1 ∫_0^1 = lower (y ≤ x) + upper (x ≤ y), swap upper to equal lower = c * J!
  have hsplit : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) =
        c * J + ∫ x in (0 : ℝ)..1, ∫ y in x..1,
          weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1,
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) =
        c * (weight r x * f x * ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y) +
          ∫ y in x..1, weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y := by
      intro x hx
      have hyc : ContinuousOn (fun y =>
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) (Icc 0 1) :=
        (((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
          fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩).mul continuousOn_const).mul
          (Real.continuous_sinc.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
          continuousOn_const).mul hf
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hyc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
        ((hyc.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
      congr 1
      · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.1] at hy; rw [max_eq_left hy.2]; ring
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.2] at hy; rw [max_eq_right hy.1]
    have hi1 : IntervalIntegrable (fun x => c * (weight r x * f x *
        ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y)) volume 0 1 := by
      -- continuous on [0, 1] since total and second part are continuous; direct continuity:
      have hc_l : ContinuousOn (fun x =>
          ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y) (Icc 0 1) := by
        intro x₀ hx₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
        let M' : ℝ := max M 0 + 1
        have hM' : 0 < M' := by positivity
        have hsc_c : ContinuousOn (fun t : ℝ => Real.sinc (Real.pi * c * t)) (Icc (-1) 1) :=
          (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
        have huc := isCompact_Icc.uniformContinuousOn_of_continuous hsc_c
            (s := Icc (-1 : ℝ) 1)
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / (2 * M')) (by positivity) with ⟨δ₁,
          hδ₁, hδ₁b⟩
        let δ : ℝ := min δ₁ (ε / (2 * M'))
        refine ⟨δ, lt_min hδ₁ (by positivity), fun x hx hxd => ?_⟩
        rw [Real.dist_eq] at hxd ⊢
        have hi_x : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → ∀ z : ℝ,
            IntervalIntegrable (fun y => Real.sinc (Real.pi * c * (z - y)) * f y) volume a b :=
          fun a b ha hb z => (((Real.continuous_sinc.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            (hf.mono (uIcc_subset_Icc ha hb))).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_x 0 x₀ ⟨le_rfl, zero_le_one⟩ hx₀ x) (hi_x x₀ x hx₀ hx x),
          add_comm, add_sub_assoc]
        have hb1 : |∫ y in x₀..x, Real.sinc (Real.pi * c * (x - y)) * f y| ≤ M' * |x - x₀| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          have hyI : y ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx₀ hx (uIoc_subset_uIcc hy)
          rw [Real.norm_eq_abs, abs_mul]
          have hfy : |f y| ≤ M' := (by simpa using hM y hyI : |f y| ≤ M).trans
            (by dsimp [M']; linarith [le_max_left M 0])
          exact (mul_le_mul (Real.abs_sinc_le_one _) hfy (abs_nonneg _) zero_le_one).trans
            (one_mul _).le
        have hb2 : |(∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x - y)) * f y) -
            ∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x₀ - y)) * f y| ≤ ε / 2 := by
          rw [← intervalIntegral.integral_sub (hi_x 0 x₀ ⟨le_rfl, zero_le_one⟩ hx₀ x)
            (hi_x 0 x₀ ⟨le_rfl, zero_le_one⟩ hx₀ x₀), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            fun y hy => ?_).trans ?_
          · have hyI : y ∈ Icc (0 : ℝ) 1 :=
              uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx₀ (uIoc_subset_uIcc hy)
            rw [← sub_mul, Real.norm_eq_abs, abs_mul]
            have hdlt : |Real.sinc (Real.pi * c * (x - y)) -
                Real.sinc (Real.pi * c * (x₀ - y))| ≤ ε / (2 * M') :=
              (hδ₁b (x - y) ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩
                (x₀ - y) ⟨by linarith [hx₀.1, hyI.2], by linarith [hx₀.2, hyI.1]⟩
                (by rw [Real.dist_eq, show x - y - (x₀ - y) = x - x₀ by ring]
                    exact lt_of_lt_of_le hxd (min_le_left _ _))).le
            have hfy : |f y| ≤ M' := (by simpa using hM y hyI : |f y| ≤ M).trans
              (by dsimp [M']; linarith [le_max_left M 0])
            exact (mul_le_mul hdlt hfy (abs_nonneg _) (by positivity)).trans
              (by field_simp [hM'.ne']; exact le_rfl)
          · rw [sub_zero, abs_of_nonneg hx₀.1]
            exact mul_le_of_le_one_right (by positivity) hx₀.2
        have hlt1 : M' * |x - x₀| < ε / 2 := by
          have : |x - x₀| < ε / (2 * M') := lt_of_lt_of_le hxd (min_le_right _ _)
          calc M' * |x - x₀| < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left this hM'
            _ = ε / 2 := by field_simp [hM'.ne']
        exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
      exact (continuousOn_const.mul (((continuousOn_weight hr).mul hf).mul
        hc_l)).intervalIntegrable_of_Icc zero_le_one
    have htot_i : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1,
        weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) volume 0 1 := by
      have htot_c : ContinuousOn (fun x => ∫ y in (0 : ℝ)..1,
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) (Icc 0 1) := by
        have huc := isCompact_Icc.prod isCompact_Icc |>.uniformContinuousOn_of_continuous hK_cont
        intro x₀ hx₀
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδb⟩
        refine ⟨δ, hδ, fun x hx hxd => ?_⟩
        have hiy : ∀ z ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun y =>
            weight r (max z y) * c * Real.sinc (Real.pi * c * (z - y)) * f z * f y) volume 0 1 :=
          fun z hz => (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy => ⟨hz, hy⟩).intervalIntegrable_of_Icc zero_le_one
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hiy x hx) (hiy x₀ hx₀)]
        rw [← Real.norm_eq_abs]
        refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_)
          (show _ < ε by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hε)
        have hyI : y ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at hy; exact ⟨hy.1.le, hy.2⟩
        exact (hδb (x, y) ⟨hx, hyI⟩ (x₀, y) ⟨hx₀, hyI⟩ (by simpa [Prod.dist_eq] using hxd)).le
      exact htot_c.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x => ∫ y in x..1,
        weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) volume 0 1 := by
      refine (htot_i.sub hi1).congr fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      linarith [hpt x ⟨hx.1.le, hx.2⟩]
    calc _ = ∫ x in (0 : ℝ)..1,
            (c * (weight r x * f x * ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y) +
              ∫ y in x..1, weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) :=
          intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx; exact hpt x hx
      _ = c * J + ∫ x in (0 : ℝ)..1, ∫ y in x..1,
            weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y := by
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  -- Swap the upper triangle via Fubini on `Icc 0 1 ×ˢ Icc 0 1` with indicator `{x ≤ y}`!
  have hupper : (∫ x in (0 : ℝ)..1, ∫ y in x..1,
      weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) = c * J := by
    let ψ : ℝ × ℝ → ℝ :=
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p =>
        weight r p.2 * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2
    have hψ_int : IntegrableOn ψ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
      have hbase_c : ContinuousOn (fun p : ℝ × ℝ =>
          weight r p.2 * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
          (Icc 0 1 ×ˢ Icc 0 1) :=
        (((((continuousOn_weight hr).comp continuous_snd.continuousOn fun _ h => h.2).mul
          continuousOn_const).mul ((Real.continuous_sinc.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd))).continuousOn)).mul
          (hf.comp continuous_fst.continuousOn fun _ h => h.1)).mul
          (hf.comp continuous_snd.continuousOn fun _ h => h.2)
      have hint_cc : IntegrableOn (fun p : ℝ × ℝ =>
          weight r p.2 * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
          (Ioc 0 1 ×ˢ Ioc 0 1) :=
        (hbase_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact hint_cc.indicator (isClosed_le continuous_fst continuous_snd).measurableSet
    have hswap := intervalIntegral_swap zero_le_one zero_le_one (f := fun x y => ψ (x, y)) hψ_int
    have hlhs : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ψ (x, y)) =
        ∫ x in (0 : ℝ)..1, ∫ y in x..1,
          weight r y * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.2]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by rw [ae_iff]; simp
      filter_upwards [hne] with y hyx
      by_cases hy : y ∈ Ioc (0 : ℝ) 1
      · by_cases hxy : x ≤ y
        · have hy2 : y ∈ Ioc x 1 := ⟨lt_of_le_of_ne hxy hyx.symm, hy.2⟩
          simp [ψ, hy, hy2, hxy]
        · have hy2 : y ∉ Ioc x 1 := fun h => hxy h.1.le
          simp [ψ, hy, hy2, hxy]
      · have hy2 : y ∉ Ioc x 1 := fun h => hy ⟨lt_of_le_of_lt hx.1 h.1, h.2⟩
        simp [ψ, hy, hy2]
    have hrhs : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ψ (x, y)) = c * J := by
      dsimp [J]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hy.1,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ioc (0 : ℝ) 1
      · by_cases hxy : x ≤ y
        · have hx2 : x ∈ Ioc 0 y := ⟨hx.1, hxy⟩
          have hsinc : Real.sinc (Real.pi * c * (x - y)) = Real.sinc (Real.pi * c * (y - x)) := by
            rw [show Real.pi * c * (x - y) = -(Real.pi * c * (y - x)) by ring, Real.sinc_neg]
          have hmem : (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} := hxy
          rw [indicator_of_mem hx, indicator_of_mem hx2]; dsimp only [ψ]
          rw [indicator_of_mem hmem, hsinc]; ring
        · have hx2 : x ∉ Ioc 0 y := fun h => hxy h.2
          simp [ψ, hx, hx2, hxy]
      · have hx2 : x ∉ Ioc 0 y := fun h => hx ⟨h.1, h.2.trans hy.2⟩
        simp [ψ, hx, hx2]
    rw [← hlhs, hswap, hrhs]
  rw [hsplit, hupper]; ring

/-- Cosine representation: `c₂ * sinc(π c₂ d) - c₁ * sinc(π c₁ d) = ∫ u in c₁..c₂, cos(π u d)`. -/
lemma mul_sinc_sub_eq_integral_cos (c₁ c₂ d : ℝ) :
    c₂ * Real.sinc (Real.pi * c₂ * d) - c₁ * Real.sinc (Real.pi * c₁ * d) =
      ∫ u in c₁..c₂, Real.cos (Real.pi * u * d) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hpid : Real.pi * d ≠ 0 := mul_ne_zero Real.pi_ne_zero hd
    let F : ℝ → ℝ := fun u => Real.sin (Real.pi * u * d) / (Real.pi * d)
    have hF : ∀ u : ℝ, F u = u * Real.sinc (Real.pi * u * d) := fun u => by
      by_cases hu : u = 0
      · subst hu; simp [F]
      · have hne : Real.pi * u * d ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hu) hd
        rw [Real.sinc_of_ne_zero hne]; dsimp [F]; field_simp [hne, hpid]
    have hFd : ∀ u ∈ Set.uIcc c₁ c₂, HasDerivAt F (Real.cos (Real.pi * u * d)) u := fun u _ => by
      have hlin : HasDerivAt (fun s : ℝ => Real.pi * s * d) (Real.pi * d) u := by
        simpa [mul_comm, mul_left_comm] using ((hasDerivAt_id' u).const_mul Real.pi).mul_const d
      exact ((Real.hasDerivAt_sin _).comp u hlin).div_const (Real.pi * d) |>.congr_deriv
        (by field_simp [hpid])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul
        continuous_const)).intervalIntegrable c₁ c₂), hF, hF]

/-- Positive-definiteness of the kernel `weight r (max x y) * cos(π u (x - y))` for `r ≥ 1`. -/
lemma cosine_kernel_nonneg {r : ℝ} (hr : 1 ≤ r) (u : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    0 ≤ ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y := by
  let fc : ℝ → ℝ := fun t => Real.cos (Real.pi * u * t) * f t
  let fs : ℝ → ℝ := fun t => Real.sin (Real.pi * u * t) * f t
  have hfc : ContinuousOn fc (Icc 0 1) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hfs : ContinuousOn fs (Icc 0 1) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  let Fc : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, fc t
  let Fs : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, fs t
  let G : ℝ → ℝ := fun x => Fc x ^ 2 + Fs x ^ 2
  have hG_nn : ∀ x, 0 ≤ G x := fun x => by dsimp [G]; positivity
  have hG0 : G 0 = 0 := by simp [G, Fc, Fs]
  have hGd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (2 * (fc x * Fc x + fs x * Fs x)) x := fun x hx => by
    have hFcd : HasDerivAt Fc (fc x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfc.mono Ioo_subset_Icc_self) x hx)
        (hfc.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hFsd : HasDerivAt Fs (fs x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hfs.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfs.mono Ioo_subset_Icc_self) x hx)
        (hfs.continuousAt (Icc_mem_nhds hx.1 hx.2))
    exact ((hFcd.pow 2).fun_add (hFsd.pow 2)).congr_deriv (by ring)
  have hGc : ContinuousOn G (Icc 0 1) := by
    have h1 : ContinuousOn Fc (Icc 0 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    have h2 : ContinuousOn Fs (Icc 0 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfs.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    exact (h1.pow 2).add (h2.pow 2)
  -- Express the double integral as ∫_0^1 weight r x * G'(x) dx!
  have hdouble : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) =
        ∫ x in (0 : ℝ)..1, weight r x * (2 * (fc x * Fc x + fs x * Fs x)) := by
    have htrig : ∀ x y : ℝ, Real.cos (Real.pi * u * (x - y)) * f x * f y =
        fc x * fc y + fs x * fs y := fun x y => by
      rw [show Real.pi * u * (x - y) = Real.pi * u * x - Real.pi * u * y by ring,
          Real.cos_sub]; dsimp [fc, fs]; ring
    have hsym : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) →
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, weight r (max x y) * g x * g y) =
          2 * ∫ x in (0 : ℝ)..1, weight r x * g x * ∫ y in (0 : ℝ)..x, g y := by
      intro g hg
      -- Use Fubini on {x ≤ y} and {y ≤ x}
      let ψ : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p => weight r p.2 * g p.1 * g p.2
      have hbc : ContinuousOn (fun p : ℝ × ℝ => weight r p.2 * g p.1 * g p.2)
          (Icc 0 1 ×ˢ Icc 0 1) :=
        (((continuousOn_weight hr).comp continuous_snd.continuousOn fun _ h => h.2).mul
          (hg.comp continuous_fst.continuousOn fun _ h => h.1)).mul
          (hg.comp continuous_snd.continuousOn fun _ h => h.2)
      have hψi : IntegrableOn ψ (Ioc 0 1 ×ˢ Ioc 0 1) :=
        ((hbc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
          (isClosed_le continuous_fst continuous_snd).measurableSet
      have hsw := intervalIntegral_swap zero_le_one zero_le_one (f := fun x y => ψ (x, y)) hψi
      have hgi : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, g y) (Icc 0 1) := by
        simpa only [uIcc_of_le zero_le_one] using
          intervalIntegral.continuousOn_primitive_interval' (μ := volume)
            (hg.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      have hl : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ψ (x, y)) =
          ∫ y in (0 : ℝ)..1, weight r y * g y * ∫ x in (0 : ℝ)..y, g x := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le zero_le_one] at hy
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le hy.1, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Ioc (0 : ℝ) 1
        · by_cases hxy : x ≤ y
          · have hx2 : x ∈ Ioc 0 y := ⟨hx.1, hxy⟩
            have hmem : (x, y) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} := hxy
            rw [indicator_of_mem hx, indicator_of_mem hx2]; dsimp only [ψ]
            rw [indicator_of_mem hmem]; ring
          · simp [ψ, hx, hxy, show x ∉ Ioc 0 y from fun h => hxy h.2]
        · simp [ψ, hx, show x ∉ Ioc 0 y from fun h => hx ⟨h.1, h.2.trans hy.2⟩]
      have htot : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, weight r (max x y) * g x * g y) =
          (∫ x in (0 : ℝ)..1, weight r x * g x * ∫ y in (0 : ℝ)..x, g y) +
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ψ (x, y) := by
        have hi_a : IntervalIntegrable (fun x => weight r x * g x * ∫ y in (0 : ℝ)..x, g y)
            volume 0 1 := (((continuousOn_weight hr).mul hg).mul hgi).intervalIntegrable_of_Icc
              zero_le_one
        have hi_b : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, ψ (x, y)) volume 0 1 := by
          have : ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, ψ (x, y)) =
              ∫ y in x..1, weight r y * g x * g y := fun x hx => by
            rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.2,
                ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae ?_
            filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ x by rw [ae_iff]; simp] with y hyx
            by_cases hy : y ∈ Ioc (0 : ℝ) 1
            · by_cases hxy : x ≤ y
              · simp [ψ, hy, hxy, show y ∈ Ioc x 1 from ⟨lt_of_le_of_ne hxy hyx.symm, hy.2⟩]
              · simp [ψ, hy, hxy, show y ∉ Ioc x 1 from fun h => hxy h.1.le]
            · simp [ψ, hy, show y ∉ Ioc x 1 from fun h => hy ⟨lt_of_le_of_lt hx.1 h.1, h.2⟩]
          have hprim : ContinuousOn (fun x => ∫ y in x..1, weight r y * g y) (Icc 0 1) := by
            exact continuousOn_primitive_right zero_le_one (((continuousOn_weight hr).mul
              hg).intervalIntegrable_of_Icc zero_le_one)
          refine ((hg.mul hprim).intervalIntegrable_of_Icc zero_le_one).congr fun x hx => ?_
          rw [uIoc_of_le zero_le_one] at hx
          rw [this x ⟨hx.1.le, hx.2⟩]
          have hpull : g x * (∫ y in x..1, weight r y * g y) =
              ∫ y in x..1, weight r y * g x * g y := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun y _ => by ring
          exact hpull
        rw [← intervalIntegral.integral_add hi_a hi_b]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le zero_le_one] at hx
        have h1 : weight r x * g x * (∫ y in (0 : ℝ)..x, g y) =
            ∫ y in (0 : ℝ)..x, weight r (max x y) * g x * g y := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hx.1] at hy; rw [max_eq_left hy.2]
        have h2 : (∫ y in (0 : ℝ)..1, ψ (x, y)) =
            ∫ y in x..1, weight r (max x y) * g x * g y := by
          rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.2,
              ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ x by rw [ae_iff]; simp] with y hyx
          by_cases hy : y ∈ Ioc (0 : ℝ) 1
          · by_cases hxy : x ≤ y
            · simp [ψ, hy, hxy,
                show y ∈ Ioc x 1 from ⟨lt_of_le_of_ne hxy hyx.symm, hy.2⟩]
            · simp [ψ, hy, hxy, show y ∉ Ioc x 1 from fun h => hxy h.1.le]
          · simp [ψ, hy, show y ∉ Ioc x 1 from fun h => hy ⟨lt_of_le_of_lt hx.1 h.1, h.2⟩]
        rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals]
        · exact ((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
            fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2 (hy.2.trans hx.2)⟩).mul
              continuousOn_const).mul
            (hg.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
        · exact ((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
            fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩).mul continuousOn_const).mul
            (hg.mono (Icc_subset_Icc_left hx.1))).intervalIntegrable_of_Icc hx.2
      rw [htot, hsw, hl]; ring
    have hsplit_cs : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) =
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, weight r (max x y) * fc x * fc y) +
            ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, weight r (max x y) * fs x * fs y := by
      have hint_g : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) →
          IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, weight r (max x y) * g x * g y)
            volume 0 1 := fun g hg => by
        have hprim1 : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, g y) (Icc 0 1) := by
          simpa only [uIcc_of_le zero_le_one] using
            intervalIntegral.continuousOn_primitive_interval' (μ := volume)
              (hg.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
        have hprim2 : ContinuousOn (fun x => ∫ y in x..1, weight r y * g y) (Icc 0 1) := by
          exact continuousOn_primitive_right zero_le_one (((continuousOn_weight hr).mul
            hg).intervalIntegrable_of_Icc zero_le_one)
        refine ((((continuousOn_weight hr).mul hg).mul hprim1 |>.add
          (hg.mul hprim2)).intervalIntegrable_of_Icc zero_le_one).congr fun x hx => ?_
        rw [uIoc_of_le zero_le_one] at hx
        have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        have h1 : weight r x * g x * (∫ y in (0 : ℝ)..x, g y) =
            ∫ y in (0 : ℝ)..x, weight r (max x y) * g x * g y := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hx'.1] at hy; rw [max_eq_left hy.2]
        have h2 : g x * (∫ y in x..1, weight r y * g y) =
            ∫ y in x..1, weight r (max x y) * g x * g y := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [uIcc_of_le hx'.2] at hy; rw [max_eq_right hy.1]; ring
        dsimp
        have hw_c : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → p ≤ q →
            IntervalIntegrable (fun y => weight r (max x y) * g x * g y) volume p q :=
          fun hp hq hpq =>
            ((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
              fun y hy => ⟨le_max_of_le_left hx'.1, max_le hx'.2 (hy.2.trans hq.2)⟩).mul
              continuousOn_const).mul
              (hg.mono fun y hy => ⟨hp.1.trans hy.1, hy.2.trans
                hq.2⟩)).intervalIntegrable_of_Icc hpq
        rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
          (hw_c ⟨le_rfl, zero_le_one⟩ hx' hx'.1) (hw_c hx' ⟨zero_le_one, le_rfl⟩ hx'.2)]
      rw [← intervalIntegral.integral_add (hint_g fc hfc) (hint_g fs hfs)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      have hiy : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) →
          IntervalIntegrable (fun y => weight r (max x y) * g x * g y) volume 0 1 := fun g hg =>
        ((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
          fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩).mul continuousOn_const).mul
          hg).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_add (hiy fc hfc) (hiy fs hfs)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have := htrig x y
      calc weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y
          = weight r (max x y) * (Real.cos (Real.pi * u * (x - y)) * f x * f y) := by ring
        _ = weight r (max x y) * (fc x * fc y + fs x * fs y) := by rw [this]
        _ = _ := by ring
    rw [hsplit_cs, hsym fc hfc, hsym fs hfs]
    have hFc_c : ContinuousOn Fc (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
    have hFs_c : ContinuousOn Fs (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfs.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
    have hiFc : IntervalIntegrable (fun x => weight r x * fc x * Fc x) volume 0 1 :=
      (((continuousOn_weight hr).mul hfc).mul hFc_c).intervalIntegrable_of_Icc zero_le_one
    have hiFs : IntervalIntegrable (fun x => weight r x * fs x * Fs x) volume 0 1 :=
      (((continuousOn_weight hr).mul hfs).mul hFs_c).intervalIntegrable_of_Icc zero_le_one
    rw [← mul_add, ← intervalIntegral.integral_add hiFc hiFs,
        ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by dsimp [Fc, Fs]; ring
  rw [hdouble]
  -- Now prove ∫_0^1 weight r x * G'(x) dx ≥ 0 by IBP on [0, b] as b → 1⁻!
  let gd : ℝ → ℝ := fun x => 2 * (fc x * Fc x + fs x * Fs x)
  have hgd_c : ContinuousOn gd (Icc 0 1) := by
    have hFc_c : ContinuousOn Fc (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
    have hFs_c : ContinuousOn Fs (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hfs.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
    exact continuousOn_const.mul ((hfc.mul hFc_c).add (hfs.mul hFs_c))
  have hibp_nn : ∀ b ∈ Ioo (0 : ℝ) 1, 0 ≤ ∫ x in (0 : ℝ)..b, weight r x * gd x := by
    intro b hb
    let H : ℝ → ℝ := fun x => weight r x * G x
    have ha : 0 ≤ r ^ 2 - 1 := by nlinarith
    have hHc : ContinuousOn H (Icc 0 b) :=
      ((continuousOn_weight hr).mul hGc).mono (Icc_subset_Icc_right hb.2.le)
    have hHd : ∀ x ∈ Ioo (0 : ℝ) b,
        HasDerivAt H (weight r x * gd x - (r ^ 2 - 1) * (1 - x) ^ (r ^ 2 - 2) * G x) x := by
      intro x hx
      have hpos : 0 < 1 - x := by linarith [hx.2, hb.2]
      have hwd : HasDerivAt (weight r) (-(r ^ 2 - 1) * (1 - x) ^ (r ^ 2 - 2)) x := by
        have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        exact (hs.rpow_const (Or.inl hpos.ne')).congr_deriv
          (by rw [show r ^ 2 - 1 - 1 = r ^ 2 - 2 by ring]; ring)
      exact (hwd.mul (hGd x ⟨hx.1, lt_trans hx.2 hb.2⟩)).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun x => weight r x * gd x) volume 0 b :=
      (((continuousOn_weight hr).mul hgd_c).mono
        (Icc_subset_Icc_right hb.2.le)).intervalIntegrable_of_Icc hb.1.le
    have hi2 : IntervalIntegrable (fun x => (r ^ 2 - 1) * (1 - x) ^ (r ^ 2 - 2) * G x) volume 0 b :=
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx => Or.inl (sub_ne_zero.mpr (by dsimp; linarith [hx.2, hb.2])))).mul
        (hGc.mono (Icc_subset_Icc_right hb.2.le))).intervalIntegrable_of_Icc hb.1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hHc hHd (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2] at hftc
    have hH0 : H 0 = 0 := by simp [H, hG0]
    have hHb : 0 ≤ H b := mul_nonneg (weight_nonneg hb.2.le) (hG_nn b)
    have hint2 : 0 ≤ ∫ x in (0 : ℝ)..b, (r ^ 2 - 1) * (1 - x) ^ (r ^ 2 - 2) * G x :=
      intervalIntegral.integral_nonneg (μ := volume) hb.1.le fun x hx =>
        mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (by linarith [hx.2, hb.2]) _)) (hG_nn x)
    linarith
  have hprim_c : ContinuousWithinAt (fun b => ∫ x in (0 : ℝ)..b, weight r x * gd x) (Iio 1) 1 := by
    have hc : ContinuousOn (fun b => ∫ x in (0 : ℝ)..b, weight r x * gd x) (Icc 0 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (((continuousOn_weight hr).mul hgd_c).intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
      rwa [uIcc_of_le zero_le_one] at hp
    exact (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun b hb => ⟨hb.1.le, hb.2.le⟩)
  exact ge_of_tendsto (hx := nhdsLT_neBot 1) hprim_c
    (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) hibp_nn)

/-- Two-sided Lipschitz/monotonicity law for `c ↦ score c r f`:
for `c₁ ≤ c₂`, `r ≥ 1`, and continuous `f` on `[0, 1]`,
`c₂ - c₁ ≤ score c₂ r f - score c₁ r f ≤ (c₂ - c₁) * (1 + r * ∫_0^1 weight r x * (f x)^2 dx)`. -/
lemma score_sub_bounds {r : ℝ} (hr : 1 ≤ r) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    c₂ - c₁ ≤ score c₂ r f - score c₁ r f ∧
      score c₂ r f - score c₁ r f ≤
        (c₂ - c₁) * (1 + r * ∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) := by
  let Q : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y
  have hdiff : score c₂ r f - score c₁ r f = (c₂ - c₁) + r * ∫ u in c₁..c₂, Q u := by
    rw [score_eq_double_integral hr c₂ hf, score_eq_double_integral hr c₁ hf]
    have hK : ∀ c : ℝ, ContinuousOn (fun p : ℝ × ℝ =>
        weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
        (Icc 0 1 ×ˢ Icc 0 1) := fun c =>
      (((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
        fun _ h => ⟨le_max_of_le_left h.1.1, max_le h.1.2 h.2.2⟩).mul continuousOn_const).mul
        ((Real.continuous_sinc.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd))).continuousOn)).mul
        (hf.comp continuous_fst.continuousOn fun _ h => h.1)).mul
        (hf.comp continuous_snd.continuousOn fun _ h => h.2)
    -- Jointly continuous 3-argument integrand (u, x, y) on [c₁, c₂] × [0, 1] × [0, 1]!
    have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ =>
        weight r (max q.2.1 q.2.2) * Real.cos (Real.pi * q.1 * (q.2.1 - q.2.2)) *
          f q.2.1 * f q.2.2) (Icc c₁ c₂ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) :=
      (((((continuousOn_weight hr).comp
        ((continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd)).continuousOn
        fun _ h => ⟨le_max_of_le_left h.2.1.1, max_le h.2.1.2 h.2.2.2⟩).mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul
          ((continuous_fst.comp continuous_snd).sub
            (continuous_snd.comp continuous_snd)))).continuousOn).mul
        (hf.comp (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.2.1)).mul
        (hf.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2.2))
    -- Swap ∫_u and ∫_x, then ∫_u and ∫_y!
    have hsw1 : (∫ u in c₁..c₂, Q u) = ∫ x in (0 : ℝ)..1, ∫ u in c₁..c₂, ∫ y in (0 : ℝ)..1,
        weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y := by
      refine intervalIntegral_swap hc zero_le_one ?_
      -- Continuity of (u, x) ↦ ∫_0^1 ... dy on [c₁, c₂] × [0, 1]
      have hc2 : ContinuousOn (fun ux : ℝ × ℝ => ∫ y in (0 : ℝ)..1,
          weight r (max ux.2 y) * Real.cos (Real.pi * ux.1 * (ux.2 - y)) * f ux.2 * f y)
          (Icc c₁ c₂ ×ˢ Icc 0 1) := by
        have huc := (isCompact_Icc.prod (isCompact_Icc.prod
          isCompact_Icc)).uniformContinuousOn_of_continuous h3
        intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδb⟩
        refine ⟨δ, hδ, fun p hp hpd => ?_⟩
        have hiy : ∀ q ∈ Icc c₁ c₂ ×ˢ Icc (0 : ℝ) 1, IntervalIntegrable (fun y =>
            weight r (max q.2 y) * Real.cos (Real.pi * q.1 * (q.2 - y)) * f q.2 * f y) volume 0 1 :=
          fun q hq => (h3.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy => ⟨hq.1, hq.2, hy⟩).intervalIntegrable_of_Icc zero_le_one
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hiy p hp) (hiy p₀ hp₀)]
        rw [← Real.norm_eq_abs]
        refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_)
          (show _ < ε by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hε)
        rw [uIoc_of_le zero_le_one] at hy
        exact (hδb (p.1, p.2, y) ⟨hp.1, hp.2, hy.1.le, hy.2⟩
          (p₀.1, p₀.2, y) ⟨hp₀.1, hp₀.2, hy.1.le, hy.2⟩
          (by rw [Prod.dist_eq] at hpd ⊢
              simp [Prod.dist_eq] at hpd ⊢; exact hpd)).le
      exact (hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hsw2 : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫ u in c₁..c₂, ∫ y in (0 : ℝ)..1,
          weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) =
        (∫ y in (0 : ℝ)..1,
          weight r (max x y) * c₂ * Real.sinc (Real.pi * c₂ * (x - y)) * f x * f y) -
        ∫ y in (0 : ℝ)..1,
          weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y := by
      intro x hx
      have hc_uy : ContinuousOn (fun uy : ℝ × ℝ =>
          weight r (max x uy.2) * Real.cos (Real.pi * uy.1 * (x - uy.2)) * f x * f uy.2)
          (Icc c₁ c₂ ×ˢ Icc 0 1) :=
        ((((continuousOn_weight hr).comp
          (continuous_const.max continuous_snd).continuousOn
          fun _ h => ⟨le_max_of_le_left hx.1, max_le hx.2 h.2.2⟩).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul
            (continuous_const.sub continuous_snd))).continuousOn).mul
          continuousOn_const).mul
          (hf.comp continuous_snd.continuousOn fun _ h => h.2)
      rw [intervalIntegral_swap hc zero_le_one
        ((hc_uy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
      have hiy : ∀ c : ℝ, IntervalIntegrable (fun y =>
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) volume 0 1 :=
        fun c => ((hK c).comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨hx, hy⟩).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub (hiy c₂) (hiy c₁)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hpull : (∫ u in c₁..c₂,
          weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) =
          (weight r (max x y) * f x * f y) * ∫ u in c₁..c₂, Real.cos (Real.pi * u * (x - y)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by ring
      rw [hpull, ← mul_sinc_sub_eq_integral_cos]; ring
    have hix : ∀ c : ℝ, IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1,
        weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) volume 0 1 := by
      intro c
      have hcx : ContinuousOn (fun x => ∫ y in (0 : ℝ)..1,
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) (Icc 0 1) := by
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hK c)
        intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδb⟩
        refine ⟨δ, hδ, fun x hx hxd => ?_⟩
        have hiy : ∀ z ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun y =>
            weight r (max z y) * c * Real.sinc (Real.pi * c * (z - y)) * f z * f y) volume 0 1 :=
          fun z hz => ((hK c).comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy => ⟨hz, hy⟩).intervalIntegrable_of_Icc zero_le_one
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hiy x hx) (hiy x₀ hx₀)]
        rw [← Real.norm_eq_abs]
        refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_)
          (show _ < ε by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hε)
        rw [uIoc_of_le zero_le_one] at hy
        exact (hδb (x, y) ⟨hx, hy.1.le, hy.2⟩ (x₀, y) ⟨hx₀, hy.1.le, hy.2⟩
          (by simpa [Prod.dist_eq] using hxd)).le
      exact hcx.intervalIntegrable_of_Icc zero_le_one
    have hint_eq : (∫ u in c₁..c₂, Q u) =
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          weight r (max x y) * c₂ * Real.sinc (Real.pi * c₂ * (x - y)) * f x * f y) -
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y := by
      rw [hsw1, ← intervalIntegral.integral_sub (hix c₂) (hix c₁)]
      exact intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; exact hsw2 x hx
    rw [hint_eq]; ring
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ ∫ u in c₁..c₂, Q u :=
      intervalIntegral.integral_nonneg (μ := volume) hc fun u _ => cosine_kernel_nonneg hr u hf
    have : 0 ≤ r * ∫ u in c₁..c₂, Q u := mul_nonneg (by linarith) hnn
    linarith
  · -- Upper bound: Q u ≤ ∫_0^1 weight r x * (f x)^2 dx for every u!
    set N := ∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2
    have hQ_le : ∀ u : ℝ, Q u ≤ N := fun u => by
      let h : ℝ → ℝ := fun x => Real.sqrt (weight r x) * |f x|
      have hhc : ContinuousOn h (Icc 0 1) :=
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_weight hr)).mul hf.abs
      have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
          (∫ y in (0 : ℝ)..1,
            weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) ≤
            h x * ∫ y in (0 : ℝ)..1, h y := fun x hx => by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          ((((((continuousOn_weight hr).comp (continuous_const.max continuous_id).continuousOn
            fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩).mul
            (Real.continuous_cos.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).continuousOn).mul
            continuousOn_const).mul hf).intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul hhc).intervalIntegrable_of_Icc zero_le_one) fun y hy => ?_
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg (max_le hx.2 hy.2))]
        have h1 : weight r (max x y) * |Real.cos (Real.pi * u * (x - y))| ≤
            Real.sqrt (weight r x) * Real.sqrt (weight r y) :=
          (mul_le_of_le_one_right (weight_nonneg (max_le hx.2 hy.2)) (Real.abs_cos_le_one _)).trans
            (weight_max_le_sqrt_mul hr hx hy)
        calc _ ≤ (Real.sqrt (weight r x) * Real.sqrt (weight r y)) * |f x| * |f y| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
                (abs_nonneg _)
          _ = h x * h y := by dsimp [h]; ring
      have hQ1 : Q u ≤ (∫ x in (0 : ℝ)..1, h x) ^ 2 := by
        have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (by
            have hK : ContinuousOn (fun p : ℝ × ℝ =>
                weight r (max p.1 p.2) * Real.cos (Real.pi * u * (p.1 - p.2)) * f p.1 * f p.2)
                (Icc 0 1 ×ˢ Icc 0 1) :=
              (((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
                fun _ hp => ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩).mul
                (Real.continuous_cos.comp (continuous_const.mul
                  (continuous_fst.sub continuous_snd))).continuousOn).mul
                (hf.comp continuous_fst.continuousOn fun _ hp => hp.1)).mul
                (hf.comp continuous_snd.continuousOn fun _ hp => hp.2))
            have hcx : ContinuousOn (fun x => ∫ y in (0 : ℝ)..1,
                weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) (Icc 0 1) := by
              have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK
              intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
              rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδb⟩
              refine ⟨δ, hδ, fun x hx hxd => ?_⟩
              have hiy : ∀ z ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun y =>
                  weight r (max z y) * Real.cos (Real.pi * u * (z - y)) * f z * f y) volume 0 1 :=
                fun z hz => (hK.comp (continuous_const.prodMk continuous_id).continuousOn
                  fun y hy => ⟨hz, hy⟩).intervalIntegrable_of_Icc zero_le_one
              rw [Real.dist_eq, ← intervalIntegral.integral_sub (hiy x hx) (hiy x₀ hx₀)]
              rw [← Real.norm_eq_abs]
              refine lt_of_le_of_lt
                (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_)
                (show _ < ε by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hε)
              rw [uIoc_of_le zero_le_one] at hy
              exact (hδb (x, y) ⟨hx, hy.1.le, hy.2⟩ (x₀, y) ⟨hx₀, hy.1.le, hy.2⟩
                (by simpa [Prod.dist_eq] using hxd)).le
            exact hcx.intervalIntegrable_of_Icc zero_le_one)
          ((hhc.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one) hpt
        have hmc : (∫ x in (0 : ℝ)..1, h x * (∫ y in (0 : ℝ)..1, h y)) =
            (∫ x in (0 : ℝ)..1, h x) ^ 2 := by
          rw [intervalIntegral.integral_mul_const, sq]
        exact hle.trans_eq hmc
      -- Cauchy-Schwarz: (∫_0^1 h x)^2 ≤ ∫_0^1 (h x)^2 = N!
      have hcs : (∫ x in (0 : ℝ)..1, h x) ^ 2 ≤ N := by
        set I := ∫ x in (0 : ℝ)..1, h x
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (h x - I) ^ 2 :=
          intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun x _ => sq_nonneg _
        have hexp : (∫ x in (0 : ℝ)..1, (h x - I) ^ 2) = N - I ^ 2 := by
          have hh2 : (∫ x in (0 : ℝ)..1, (h x) ^ 2) = N :=
            intervalIntegral.integral_congr fun x hx => by
              rw [uIcc_of_le zero_le_one] at hx
              dsimp [h]; rw [mul_pow, Real.sq_sqrt (weight_nonneg hx.2), sq_abs]
          have hhi : IntervalIntegrable h volume 0 1 :=
            hhc.intervalIntegrable_of_Icc zero_le_one
          have hh2i : IntervalIntegrable (fun x => (h x) ^ 2) volume 0 1 :=
            (hhc.pow 2).intervalIntegrable_of_Icc zero_le_one
          have heq : (fun x => (h x - I) ^ 2) = fun x => (h x) ^ 2 - 2 * I * h x + I ^ 2 := by
            ext x; ring
          rw [heq, intervalIntegral.integral_add (hh2i.sub (hhi.const_mul _))
            intervalIntegrable_const,
            intervalIntegral.integral_sub hh2i (hhi.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
            sub_zero, one_smul, hh2]; ring
        linarith
      exact hQ1.trans hcs
    have hQc : IntervalIntegrable Q volume c₁ c₂ := by
      have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ =>
          weight r (max q.2.1 q.2.2) * Real.cos (Real.pi * q.1 * (q.2.1 - q.2.2)) *
            f q.2.1 * f q.2.2) (Icc c₁ c₂ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) :=
        (((((continuousOn_weight hr).comp
          ((continuous_fst.comp continuous_snd).max
            (continuous_snd.comp continuous_snd)).continuousOn
          fun _ h => ⟨le_max_of_le_left h.2.1.1, max_le h.2.1.2 h.2.2.2⟩).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).mul
            ((continuous_fst.comp continuous_snd).sub
              (continuous_snd.comp continuous_snd)))).continuousOn).mul
          (hf.comp (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.2.1)).mul
          (hf.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2.2))
      have huc := (isCompact_Icc.prod
        (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous h3
      have hQ_con : ContinuousOn Q (Icc c₁ c₂) := by
        intro u₀ hu₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδb⟩
        refine ⟨δ, hδ, fun u hu hud => ?_⟩
        have hpt_d : ∀ x ∈ Icc (0 : ℝ) 1,
            |(∫ y in (0 : ℝ)..1,
                weight r (max x y) * Real.cos (Real.pi * u * (x - y)) * f x * f y) -
              ∫ y in (0 : ℝ)..1,
                weight r (max x y) * Real.cos (Real.pi * u₀ * (x - y)) * f x * f y| ≤ ε / 2 := by
          intro x hx
          have hiy : ∀ v ∈ Icc c₁ c₂, IntervalIntegrable (fun y =>
              weight r (max x y) * Real.cos (Real.pi * v * (x - y)) * f x * f y) volume 0 1 :=
            fun v hv => (h3.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id)).continuousOn
              fun y hy => ⟨hv, hx, hy⟩).intervalIntegrable_of_Icc zero_le_one
          rw [← intervalIntegral.integral_sub (hiy u hu) (hiy u₀ hu₀), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            fun y hy => ?_).trans_eq (by rw [sub_zero, abs_of_pos one_pos, mul_one])
          rw [uIoc_of_le zero_le_one] at hy
          exact (hδb (u, x, y) ⟨hu, hx, hy.1.le, hy.2⟩ (u₀, x, y) ⟨hu₀, hx, hy.1.le, hy.2⟩
            (by simpa [Prod.dist_eq] using hud)).le
        have hix : ∀ v ∈ Icc c₁ c₂, IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1,
            weight r (max x y) * Real.cos (Real.pi * v * (x - y)) * f x * f y) volume 0 1 := by
          intro v hv
          have hcx : ContinuousOn (fun x => ∫ y in (0 : ℝ)..1,
              weight r (max x y) * Real.cos (Real.pi * v * (x - y)) * f x * f y) (Icc 0 1) := by
            intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro η hη
            rcases Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη) with ⟨ρ, hρ, hρb⟩
            refine ⟨ρ, hρ, fun x hx hxd => ?_⟩
            have hiy : ∀ z ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun y =>
                weight r (max z y) * Real.cos (Real.pi * v * (z - y)) * f z * f y) volume 0 1 :=
              fun z hz => (h3.comp (continuous_const.prodMk
                (continuous_const.prodMk continuous_id)).continuousOn
                fun y hy => ⟨hv, hz, hy⟩).intervalIntegrable_of_Icc zero_le_one
            rw [Real.dist_eq, ← intervalIntegral.integral_sub (hiy x hx) (hiy x₀ hx₀)]
            rw [← Real.norm_eq_abs]
            refine lt_of_le_of_lt
              (intervalIntegral.norm_integral_le_of_norm_le_const (C := η / 2) fun y hy => ?_)
              (by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hη)
            rw [uIoc_of_le zero_le_one] at hy
            exact (hρb (v, x, y) ⟨hv, hx, hy.1.le, hy.2⟩ (v, x₀, y) ⟨hv, hx₀, hy.1.le, hy.2⟩
              (by simpa [Prod.dist_eq] using hxd)).le
          exact hcx.intervalIntegrable_of_Icc zero_le_one
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hix u hu) (hix u₀ hu₀)]
        rw [← Real.norm_eq_abs]
        refine lt_of_le_of_lt
          (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun x hx => ?_)
          (by rw [sub_zero, abs_of_pos one_pos, mul_one]; exact half_lt_self hε)
        rw [uIoc_of_le zero_le_one] at hx
        exact hpt_d x ⟨hx.1.le, hx.2⟩
      exact hQ_con.intervalIntegrable_of_Icc hc
    have hint_le : (∫ u in c₁..c₂, Q u) ≤ (c₂ - c₁) * N := by
      have := intervalIntegral.integral_mono_on (μ := volume) hc hQc
        intervalIntegrable_const fun u _ => hQ_le u
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
    have hmul : r * ∫ u in c₁..c₂, Q u ≤ r * ((c₂ - c₁) * N) :=
      mul_le_mul_of_nonneg_left hint_le (by linarith)
    linarith

/-- Any Lipschitz function on `Icc 0 1` has `BoundedVariationOn` and `MemLp 2` on `Icc 0 1`. -/
lemma boundedVariationOn_of_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|) :
    BoundedVariationOn f (Icc 0 1) := by
  unfold BoundedVariationOn eVariationOn
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : ENNReal.ofReal L < ⊤))
  refine iSup_le fun p => ?_
  rcases p with ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
  dsimp only
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (u (i + 1) - u i)) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal
            ((hf (u (i + 1)) (hu_mem _) (u i) (hu_mem _)).trans_eq
              (by rw [abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * (u (i + 1) - u i)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg hL (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))).symm
    _ = ENNReal.ofReal (L * (u n - u 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => u k) n]
    _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right hL (by linarith [(hu_mem n).2, (hu_mem 0).1]))

lemma admissible_of_lipschitz {r : ℝ} (hr : 1 ≤ r) {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hn : (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) = 1) :
    Admissible r f := by
  have hfc : ContinuousOn f (Icc 0 1) := by
    intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hyd => ?_⟩
    rw [Real.dist_eq] at hyd ⊢
    calc |f y - f x| ≤ L * |y - x| := hf y hy x hx
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hyd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  refine ⟨hr, hfc, boundedVariationOn_of_lipschitz hL hf, ?_, hn⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  exact MemLp.of_bound (hfc.aestronglyMeasurable measurableSet_Icc) M
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hM x hx)

/-- Exact equivalence: `c ∈ trialParameters ↔ 0 < c ∧ Feasible c`! -/
lemma mem_trialParameters_iff (c : ℝ) : c ∈ trialParameters ↔ 0 < c ∧ Feasible c := by
  constructor
  · rintro ⟨hc, rq, hrq, p, hpos⟩
    refine ⟨hc, (rq : ℝ), ?_⟩
    have hr : (1 : ℝ) ≤ (rq : ℝ) := by exact_mod_cast hrq
    let g : ℝ → ℝ := fun x => Polynomial.aeval x p
    have hgc : Continuous g := Polynomial.continuous_aeval p
    rw [polynomialTest_eq_quadExcess hr c p] at hpos
    set N := ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2
    have hN_nn : 0 ≤ N := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x hx => mul_nonneg (weight_nonneg hx.2) (sq_nonneg _)
    have hN_pos : 0 < N := by
      refine lt_of_le_of_ne hN_nn fun h0 => ?_
      have hzero : ∀ x ∈ Ioo (0 : ℝ) 1, g x = 0 := by
        intro x hx
        have hcont : ContinuousOn (fun t => weight (rq : ℝ) t * (g t) ^ 2) (Icc 0 1) :=
          (continuousOn_weight hr).mul (hgc.pow 2).continuousOn
        have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ weight (rq : ℝ) t * (g t) ^ 2 :=
          fun t ht => mul_nonneg (weight_nonneg ht.2) (sq_nonneg _)
        have hvan : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1),
            weight (rq : ℝ) t * (g t) ^ 2 = 0 := by
          refine (integral_eq_zero_iff_of_nonneg_ae ?_
            (hcont.intervalIntegrable_of_Icc zero_le_one).1).mp
            (by have h0' : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2) = 0 := h0.symm
                rwa [intervalIntegral.integral_of_le zero_le_one] at h0')
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hnn t ⟨ht.1.le, ht.2⟩
        have hopen : IsOpen {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ weight (rq : ℝ) t * (g t) ^ 2 ≠ 0} := by
          have hc' : ContinuousOn (fun t => weight (rq : ℝ) t * (g t) ^ 2) (Ioo 0 1) :=
            hcont.mono Ioo_subset_Icc_self
          exact hc'.isOpen_inter_preimage isOpen_Ioo isOpen_ne
        by_contra hgx
        have hpos_x : weight (rq : ℝ) x * (g x) ^ 2 ≠ 0 :=
          (mul_pos (weight_pos hx.2) (sq_pos_of_ne_zero hgx)).ne'
        have hne_set : ({t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
            weight (rq : ℝ) t * (g t) ^ 2 ≠ 0}).Nonempty := ⟨x, hx, hpos_x⟩
        have hmeas_pos : 0 < volume {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
            weight (rq : ℝ) t * (g t) ^ 2 ≠ 0} := hopen.measure_pos volume hne_set
        have hsub : {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ weight (rq : ℝ) t * (g t) ^ 2 ≠ 0} ⊆
            {t : ℝ | ¬ (t ∈ Ioc (0 : ℝ) 1 → weight (rq : ℝ) t * (g t) ^ 2 = 0)} :=
          fun t ⟨ht, hne⟩ h => hne (h ⟨ht.1, ht.2.le⟩)
        rw [ae_restrict_iff' measurableSet_Ioc] at hvan
        exact hmeas_pos.ne' (measure_mono_null hsub (ae_iff.mp hvan))
      have hgx_all : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := fun x hx => by
        have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
        rw [← hcl] at hx
        exact isClosed_eq hgc continuous_const |>.closure_subset_iff.mpr hzero hx
      have hqe0 : quadExcess c (rq : ℝ) g = 0 := by
        unfold quadExcess
        have h1 : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2) = 0 :=
          (intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx; simp [hgx_all x hx]).trans
            intervalIntegral.integral_zero
        have h2 : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v)) = 0 :=
          (intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx; simp [hgx_all x hx]).trans
            intervalIntegral.integral_zero
        simp [h1, h2]
      linarith
    let s : ℝ := (Real.sqrt N)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    let f : ℝ → ℝ := fun x => s * g x
    have hnorm : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (f x) ^ 2) = 1 := by
      have : (fun x => weight (rq : ℝ) x * (f x) ^ 2) =
          fun x => s ^ 2 * (weight (rq : ℝ) x * (g x) ^ 2) := by ext x; dsimp [f]; ring
      rw [this, intervalIntegral.integral_const_mul]
      change s ^ 2 * N = 1
      dsimp [s]; rw [inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
    -- f is C^1 (polynomial), hence Lipschitz on [0, 1]
    let pR : Polynomial ℝ := p.map (algebraMap ℚ ℝ)
    have hg_eq : ∀ z : ℝ, g z = pR.eval z := fun z => by
      simp [g, pR, Polynomial.aeval_def, Polynomial.eval_map]
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const.mul pR.derivative.continuous).continuousOn
    let L' : ℝ := max L 0
    have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L' * |x - y| := by
      intro x hx y hy
      have hfd : ∀ z : ℝ, HasDerivAt f (s * pR.derivative.eval z) z := fun z => by
        have h1 : f = fun w => s * pR.eval w := funext fun w => by simp [f, hg_eq w]
        rw [h1]; exact (pR.hasDerivAt z).const_mul s
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => (hfd z).hasDerivWithinAt)
        (fun z hz => (by simpa using hL z hz : ‖s * pR.derivative.eval z‖ ≤ L).trans
          (le_max_left L 0)) (convex_Icc 0 1) hy hx
      simpa only [Real.norm_eq_abs] using this
    refine ⟨f, admissible_of_lipschitz hr (le_max_right L 0) hlip hnorm, ?_⟩
    have hsc : score c (rq : ℝ) f - 1 = s ^ 2 * quadExcess c (rq : ℝ) g := by
      rw [score_sub_one_of_norm hnorm]
      unfold quadExcess
      have h1 : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (f x) ^ 2) =
          s ^ 2 * ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by dsimp [f]; ring
      have h2 : (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * f x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) =
          s ^ 2 * ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have : (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) =
            s * ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ => by dsimp [f]; ring
        rw [this]; dsimp [f]; ring
      rw [h1, h2]; ring
    have : 0 < score c (rq : ℝ) f - 1 := by rw [hsc]; exact mul_pos (sq_pos_of_pos hs_pos) hpos
    linarith
  · rintro ⟨hc, r, f, ⟨hr, hfc, _, _, hfn⟩, hsc⟩
    refine ⟨hc, ?_⟩
    have hqe_pos : 0 < quadExcess c r f := by
      rw [← score_sub_one_of_norm hfn]; linarith
    -- Step 1: perturb r ≥ 1 to a rational rq ≥ 1 (with rq ≥ r) using DCT as rq → r⁺!
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    let M' : ℝ := max M 0 + 1
    have hM' : 0 < M' := by positivity
    have hf_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M' := fun x hx =>
      (by simpa using hM x hx : |f x| ≤ M).trans (by dsimp [M']; linarith [le_max_left M 0])
    have hr_cont : Tendsto (fun r' : ℝ => quadExcess c r' f) (nhdsWithin r (Ioi r))
        (nhds (quadExcess c r f)) := by
      unfold quadExcess
      have hw_tend : ∀ x ∈ Ioo (0 : ℝ) 1,
          Tendsto (fun r' : ℝ => weight r' x) (nhdsWithin r (Ioi r)) (nhds (weight r x)) :=
        fun x hx => by
          have hc : Continuous (fun r' : ℝ => (1 - x) ^ (r' ^ 2 - 1)) :=
            continuous_const.rpow ((continuous_pow 2).sub continuous_const)
              fun _ => Or.inl (sub_pos.mpr hx.2).ne'
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hdct : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M' ^ 2) →
          Tendsto (fun r' : ℝ => ∫ x in (0 : ℝ)..1, weight r' x * g x)
            (nhdsWithin r (Ioi r)) (nhds (∫ x in (0 : ℝ)..1, weight r x * g x)) := by
        intro g hgc hgbd
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => M' ^ 2) ?_ ?_ ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with r' (hr' : r < r')
          exact (((continuousOn_weight (hr.trans hr'.le)).mul hgc).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [self_mem_nhdsWithin] with r' (hr' : r < r')
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg hx.2)]
          exact (mul_le_mul (weight_le_one (hr.trans hr'.le) ⟨hx.1.le, hx.2⟩)
            (hgbd x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) zero_le_one).trans (one_mul _).le
        · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        · have hne1 : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 1), x ≠ 1 := by
            refine ae_restrict_of_ae ?_; rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with x hx hx1
          exact (hw_tend x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).mul tendsto_const_nhds
      have h1 := hdct (fun x => (f x) ^ 2) (hfc.pow 2) fun x hx => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_le x hx) 2
      let h : ℝ → ℝ := fun x => f x * ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)
      have hhc : ContinuousOn h (Icc 0 1) := by
        refine hfc.mul ?_
        have hsub : ∀ x, (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) =
            ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * f y := fun x => by
          have hc_sub := intervalIntegral.integral_comp_sub_left
            (fun y => Real.sinc (Real.pi * c * y) * f (x - y)) x (a := (0 : ℝ)) (b := x)
          simp only [sub_self, sub_zero] at hc_sub
          exact hc_sub.symm.trans
            (intervalIntegral.integral_congr fun y _ => by rw [show x - (x - y) = y by ring])
        simp_rw [hsub]
        have hsc_c : ContinuousOn (fun t : ℝ => Real.sinc (Real.pi * c * t)) (Icc (-1) 1) :=
          (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
        have huc := isCompact_Icc.uniformContinuousOn_of_continuous hsc_c
            (s := Icc (-1 : ℝ) 1)
        intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
        rcases Metric.uniformContinuousOn_iff.mp huc (ε / (2 * M')) (by positivity) with
          ⟨δ₁, hδ₁, hδ₁b⟩
        refine ⟨min δ₁ (ε / (2 * M')), lt_min hδ₁ (by positivity), fun x hx hxd => ?_⟩
        rw [Real.dist_eq] at hxd ⊢
        have hi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
            IntervalIntegrable (fun y => Real.sinc (Real.pi * c * (z - y)) * f y) volume a b :=
          fun a ha b hb z => (((Real.continuous_sinc.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            (hfc.mono (uIcc_subset_Icc ha hb))).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x) (hi x₀ hx₀ x hx x), add_comm, add_sub_assoc]
        have hb1 : |∫ y in x₀..x, Real.sinc (Real.pi * c * (x - y)) * f y| < ε / 2 := by
          rw [← Real.norm_eq_abs]
          refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_)
            (show M' * |x - x₀| < ε / 2 by
              calc M' * |x - x₀| < M' * (ε / (2 * M')) :=
                    mul_lt_mul_of_pos_left (lt_of_lt_of_le hxd (min_le_right _ _)) hM'
                _ = ε / 2 := by field_simp [hM'.ne'])
          have hyI := uIcc_subset_Icc hx₀ hx (uIoc_subset_uIcc hy)
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sinc_le_one _) (hf_le y hyI) (abs_nonneg _) zero_le_one).trans
            (one_mul _).le
        have hb2 : |(∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x - y)) * f y) -
            ∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x₀ - y)) * f y| ≤ ε / 2 := by
          rw [← intervalIntegral.integral_sub (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x)
            (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x₀), ← Real.norm_eq_abs]
          refine le_trans
            (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun y hy => ?_)
            (by rw [sub_zero, abs_of_nonneg hx₀.1]
                exact mul_le_of_le_one_right (by positivity) hx₀.2)
          have hyI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx₀ (uIoc_subset_uIcc hy)
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          have hd := (hδ₁b (x - y) ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩
            (x₀ - y) ⟨by linarith [hx₀.1, hyI.2], by linarith [hx₀.2, hyI.1]⟩
            (by rw [Real.dist_eq, show x - y - (x₀ - y) = x - x₀ by ring]
                exact lt_of_lt_of_le hxd (min_le_left _ _))).le
          exact (mul_le_mul hd (hf_le y hyI) (abs_nonneg _) (by positivity)).trans
            (by field_simp [hM'.ne']; exact le_rfl)
        exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
      have hhbd : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ M' ^ 2 := fun x hx => by
        dsimp [h]; rw [abs_mul, sq]
        refine mul_le_mul (hf_le x hx) ?_ (abs_nonneg _) hM'.le
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M') fun v hv => ?_).trans
          (by rw [sub_zero, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right hM'.le hx.2)
        rw [uIoc_of_le hx.1] at hv
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_sinc_le_one _) (hf_le (x - v) ⟨by linarith [hv.2],
          by linarith [hv.1, hx.2]⟩) (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have h2 := hdct h hhc hhbd
      have hr_id : Tendsto (fun r' : ℝ => 2 * r' * c)
          (nhdsWithin r (Ioi r)) (nhds (2 * r * c)) :=
        (((continuous_const.mul continuous_id).mul continuous_const).continuousAt
          (x := r)).tendsto.mono_left nhdsWithin_le_nhds
      have h2m : Tendsto (fun r' : ℝ => 2 * r' * c * ∫ x in (0 : ℝ)..1, weight r' x * (f x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)))
          (nhdsWithin r (Ioi r)) (nhds (2 * r * c * ∫ x in (0 : ℝ)..1, weight r x * (f x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)))) := hr_id.mul h2
      simp_rw [← mul_assoc (weight _ _) (f _)] at h2m
      exact (h1.const_mul (c - 1)).add h2m
    have hev := hr_cont.eventually (Ioi_mem_nhds hqe_pos)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δr, hδr, hδrb⟩
    obtain ⟨rq, hrq_gt, hrq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right r hδr)
    have hrq1 : (1 : ℚ) ≤ rq := by exact_mod_cast hr.trans hrq_gt.le
    have hr1 : (1 : ℝ) ≤ (rq : ℝ) := by exact_mod_cast hrq1
    have hqe_rq : 0 < quadExcess c (rq : ℝ) f :=
      hδrb ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hrq_gt)]; linarith,
            hrq_gt⟩
    -- Step 2: approximate f uniformly on [0, 1] by `p : Polynomial ℚ`!
    let η : ℝ := quadExcess c (rq : ℝ) f
    let K : ℝ := (|c - 1| + 2 * (rq : ℝ) * c) * (2 * M' + 1) + 1
    have hK_pos : 0 < K := by positivity
    let ε : ℝ := min (1 / 2) (η / (2 * K))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hfc (ε / 2) (half_pos hε)
    -- Round each coefficient of P to ℚ within ε / (2 * (P.natDegree + 1))!
    let Ndeg : ℕ := P.natDegree + 1
    have hq_ex : ∀ i : ℕ, ∃ a : ℚ, |(a : ℝ) - P.coeff i| < ε / (2 * (Ndeg : ℝ)) :=
      fun i => by
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
          (show P.coeff i < P.coeff i + ε / (2 * (Ndeg : ℝ)) from
            lt_add_of_pos_right _ (by dsimp [Ndeg]; positivity))
        exact ⟨a, by rw [abs_of_pos (sub_pos.mpr ha1)]; linarith⟩
    choose qa hqa using hq_ex
    let p : Polynomial ℚ := ∑ i ∈ Finset.range Ndeg, Polynomial.monomial i (qa i)
    have hpf : ∀ x ∈ Icc (0 : ℝ) 1, |Polynomial.aeval x p - f x| < ε := by
      intro x hx
      have hpP : |Polynomial.aeval x p - P.eval x| < ε / 2 := by
        have h1 : Polynomial.aeval x p = ∑ i ∈ Finset.range Ndeg, (qa i : ℝ) * x ^ i := by
          simp [p, map_sum, Polynomial.aeval_monomial]
        have h2 : P.eval x = ∑ i ∈ Finset.range Ndeg, P.coeff i * x ^ i :=
          (Polynomial.eval_eq_sum_range' (p := P) (n := Ndeg) (by dsimp [Ndeg]; omega) x)
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
        have hlt_sum : ∑ i ∈ Finset.range Ndeg, |(qa i : ℝ) * x ^ i - P.coeff i * x ^ i| <
            ∑ _i ∈ Finset.range Ndeg, ε / (2 * (Ndeg : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty
            (Finset.nonempty_range_iff.mpr (by dsimp [Ndeg]; omega))
            fun i _ => ?_
          rw [← sub_mul, abs_mul, abs_pow, abs_of_nonneg hx.1]
          exact lt_of_le_of_lt
            (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)) (hqa i)
        refine lt_of_lt_of_le hlt_sum ?_
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hNne : (Ndeg : ℝ) ≠ 0 := by dsimp [Ndeg]; positivity
        field_simp [hNne]; exact le_rfl
      have hPf : |P.eval x - f x| < ε / 2 := hP x hx
      calc |Polynomial.aeval x p - f x|
          = |(Polynomial.aeval x p - P.eval x) + (P.eval x - f x)| := congrArg abs (by ring)
        _ ≤ |Polynomial.aeval x p - P.eval x| + |P.eval x - f x| := abs_add_le _ _
        _ < ε := by linarith
    refine ⟨rq, hrq1, p, ?_⟩
    rw [polynomialTest_eq_quadExcess hr1 c p]
    let g : ℝ → ℝ := fun x => Polynomial.aeval x p
    have hg_le : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M' + 1 := fun x hx => by
      have h1 := hpf x hx
      have h2 : ε ≤ 1 / 2 := min_le_left _ _
      have h3 := hf_le x hx
      calc |g x| = |(g x - f x) + f x| := congrArg abs (by ring)
        _ ≤ |g x - f x| + |f x| := abs_add_le _ _
        _ ≤ M' + 1 := by linarith
    have hdiff_qe : |quadExcess c (rq : ℝ) g - quadExcess c (rq : ℝ) f| ≤ K * ε := by
      unfold quadExcess
      have hd1 : |(∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2) -
          ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (f x) ^ 2| ≤ (2 * M' + 1) * ε := by
        have hdg : IntervalIntegrable (fun x => weight (rq : ℝ) x * (g x) ^ 2) volume 0 1 :=
          ((continuousOn_weight hr1).mul
            ((Polynomial.continuous_aeval p).pow 2).continuousOn).intervalIntegrable_of_Icc
            zero_le_one
        have hdf : IntervalIntegrable (fun x => weight (rq : ℝ) x * (f x) ^ 2) volume 0 1 :=
          ((continuousOn_weight hr1).mul (hfc.pow 2)).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_sub hdg hdf, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M' + 1) * ε)
          fun x hx => ?_).trans_eq (by rw [sub_zero, abs_of_pos one_pos, mul_one])
        rw [uIoc_of_le zero_le_one] at hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        rw [← mul_sub, show (g x) ^ 2 - (f x) ^ 2 = (g x - f x) * (g x + f x) by ring,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg hx.2)]
        have hsum : |g x + f x| ≤ 2 * M' + 1 :=
          (abs_add_le _ _).trans (by linarith [hg_le x hxI, hf_le x hxI])
        calc _ ≤ 1 * (ε * (2 * M' + 1)) :=
              mul_le_mul (weight_le_one hr1 hxI)
                (mul_le_mul (hpf x hxI).le hsum (abs_nonneg _) hε.le) (by positivity) zero_le_one
          _ = (2 * M' + 1) * ε := by ring
      have hd2 : |(∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v)) -
          ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * f x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)| ≤ (2 * M' + 1) * ε := by
        have hci : ∀ (u : ℝ → ℝ), ContinuousOn u (Icc 0 1) →
            IntervalIntegrable (fun x => weight (rq : ℝ) x * u x *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * u (x - v)) volume 0 1 := by
          intro u huc
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
          let B' := max B 0 + 1
          have hB' : 0 < B' := by positivity
          have hinc : ContinuousOn (fun x =>
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * u (x - v)) (Icc 0 1) := by
            have hsub : ∀ x, (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * u (x - v)) =
                ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c * (x - y)) * u y := fun x => by
              have hc_sub := intervalIntegral.integral_comp_sub_left
                (fun y => Real.sinc (Real.pi * c * y) * u (x - y)) x (a := (0 : ℝ)) (b := x)
              simp only [sub_self, sub_zero] at hc_sub
              exact hc_sub.symm.trans
                (intervalIntegral.integral_congr fun y _ => by rw [show x - (x - y) = y by ring])
            simp_rw [hsub]
            have huc_s : UniformContinuousOn
                (fun t : ℝ => Real.sinc (Real.pi * c * t)) (Icc (-1) 1) :=
              isCompact_Icc.uniformContinuousOn_of_continuous
                (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
            intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro η' hη'
            rcases Metric.uniformContinuousOn_iff.mp huc_s (η' / (2 * B')) (by positivity) with
              ⟨δ₁, hδ₁, hδ₁b⟩
            refine ⟨min δ₁ (η' / (2 * B')), lt_min hδ₁ (by positivity), fun x hx hxd => ?_⟩
            rw [Real.dist_eq] at hxd ⊢
            have hi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
                IntervalIntegrable (fun y => Real.sinc (Real.pi * c * (z - y)) * u y) volume a b :=
              fun a ha b hb z => (((Real.continuous_sinc.comp (continuous_const.mul
                (continuous_const.sub continuous_id))).continuousOn).mul
                (huc.mono (uIcc_subset_Icc ha hb))).intervalIntegrable
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x) (hi x₀ hx₀ x hx x), add_comm, add_sub_assoc]
            have hub : ∀ y ∈ Icc (0 : ℝ) 1, |u y| ≤ B' := fun y hy =>
              (by simpa using hB y hy : |u y| ≤ B).trans (by dsimp [B']; linarith [le_max_left B 0])
            have hb1 : |∫ y in x₀..x, Real.sinc (Real.pi * c * (x - y)) * u y| < η' / 2 := by
              rw [← Real.norm_eq_abs]
              refine lt_of_le_of_lt
                (intervalIntegral.norm_integral_le_of_norm_le_const (C := B') fun y hy => ?_)
                (calc B' * |x - x₀| < B' * (η' / (2 * B')) :=
                      mul_lt_mul_of_pos_left (lt_of_lt_of_le hxd (min_le_right _ _)) hB'
                  _ = η' / 2 := by field_simp [hB'.ne'])
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (Real.abs_sinc_le_one _)
                (hub y (uIcc_subset_Icc hx₀ hx (uIoc_subset_uIcc hy)))
                (abs_nonneg _) zero_le_one).trans (one_mul _).le
            have hb2 : |(∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x - y)) * u y) -
                ∫ y in (0 : ℝ)..x₀, Real.sinc (Real.pi * c * (x₀ - y)) * u y| ≤ η' / 2 := by
              rw [← intervalIntegral.integral_sub (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x)
                (hi 0 ⟨le_rfl, zero_le_one⟩ x₀ hx₀ x₀), ← Real.norm_eq_abs]
              refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η' / 2)
                fun y hy => ?_).trans
                (by rw [sub_zero, abs_of_nonneg hx₀.1]
                    exact mul_le_of_le_one_right (by positivity) hx₀.2)
              have hyI := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx₀ (uIoc_subset_uIcc hy)
              rw [← sub_mul, Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (hδ₁b (x - y) ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩
                (x₀ - y) ⟨by linarith [hx₀.1, hyI.2], by linarith [hx₀.2, hyI.1]⟩
                (by rw [Real.dist_eq, show x - y - (x₀ - y) = x - x₀ by ring]
                    exact lt_of_lt_of_le hxd (min_le_left _ _))).le (hub y hyI)
                (abs_nonneg _) (by positivity)).trans (by field_simp [hB'.ne']; exact le_rfl)
            exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
          exact (((continuousOn_weight hr1).mul huc).mul hinc).intervalIntegrable_of_Icc zero_le_one
        rw [← intervalIntegral.integral_sub
          (hci g (Polynomial.continuous_aeval p).continuousOn) (hci f hfc), ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (2 * M' + 1) * ε)
          fun x hx => ?_).trans_eq (by rw [sub_zero, abs_of_pos one_pos, mul_one])
        rw [uIoc_of_le zero_le_one] at hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        set Ig := ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v)
        set If := ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)
        have hIdiff : |Ig - If| ≤ ε := by
          dsimp [Ig, If]
          have higv : IntervalIntegrable
              (fun v => Real.sinc (Real.pi * c * v) * g (x - v)) volume 0 x :=
            ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
              ((Polynomial.continuous_aeval p).comp
                (continuous_const.sub continuous_id))).intervalIntegrable 0 x
          have hifv : IntervalIntegrable
              (fun v => Real.sinc (Real.pi * c * v) * f (x - v)) volume 0 x :=
            ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn.mul
              (hfc.comp (continuous_const.sub continuous_id).continuousOn fun v hv => by
                have hv' : v ∈ Icc (0 : ℝ) x := by rwa [uIcc_of_le hxI.1] at hv
                exact ⟨sub_nonneg.mpr hv'.2, (sub_le_self x hv'.1).trans hxI.2⟩)).intervalIntegrable
          rw [← intervalIntegral.integral_sub higv hifv, ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun v hv => ?_).trans
            (by rw [sub_zero, abs_of_nonneg hxI.1]; exact mul_le_of_le_one_right hε.le hxI.2)
          rw [uIoc_of_le hxI.1] at hv
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sinc_le_one _)
            (hpf (x - v) ⟨by linarith [hv.2], by linarith [hv.1, hxI.2]⟩).le
            (abs_nonneg _) zero_le_one).trans (one_mul _).le
        have hIg_le : |Ig| ≤ M' + 1 := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M' + 1)
            fun v hv => ?_).trans
            (by rw [sub_zero, abs_of_nonneg hxI.1]
                exact mul_le_of_le_one_right (by positivity) hxI.2)
          rw [uIoc_of_le hxI.1] at hv; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (Real.abs_sinc_le_one _)
            (hg_le (x - v) ⟨by linarith [hv.2], by linarith [hv.1, hxI.2]⟩)
            (abs_nonneg _) zero_le_one).trans (one_mul _).le
        have hdecomp_x : weight (rq : ℝ) x * g x * Ig - weight (rq : ℝ) x * f x * If =
            weight (rq : ℝ) x * ((g x - f x) * Ig + f x * (Ig - If)) := by ring
        rw [Real.norm_eq_abs, hdecomp_x, abs_mul, abs_of_nonneg (weight_nonneg hx.2)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one hr1 hxI)).trans ?_
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p1 : |g x - f x| * |Ig| ≤ ε * (M' + 1) :=
          mul_le_mul (hpf x hxI).le hIg_le (abs_nonneg _) hε.le
        have p2 : |f x| * |Ig - If| ≤ M' * ε :=
          mul_le_mul (hf_le x hxI) hIdiff (abs_nonneg _) hM'.le
        linarith
      have hsub : ((c - 1) * (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2) +
          2 * (rq : ℝ) * c * ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v)) -
        ((c - 1) * (∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (f x) ^ 2) +
          2 * (rq : ℝ) * c * ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * f x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) =
        (c - 1) * ((∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (g x) ^ 2) -
          ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * (f x) ^ 2) +
        (2 * (rq : ℝ) * c) * ((∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * g (x - v)) -
          ∫ x in (0 : ℝ)..1, weight (rq : ℝ) x * f x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c * v) * f (x - v)) := by ring
      rw [hsub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (rq : ℝ) * c)]
      have b1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (c - 1))
      have b2 := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 2 * (rq : ℝ) * c)
      dsimp [K]; nlinarith
    have hKε : K * ε ≤ η / 2 := by
      have : ε ≤ η / (2 * K) := min_le_right _ _
      calc K * ε ≤ K * (η / (2 * K)) := mul_le_mul_of_nonneg_left this hK_pos.le
        _ = η / 2 := by field_simp [hK_pos.ne']
    have hge := (abs_le.mp (hdiff_qe.trans hKε)).1
    dsimp [η] at hge hqe_rq; linarith

/-! ### Section 4: Large-`r` Schur bound (`r ≥ 10`) and Hilbert-Schmidt lower bound `1 / 2 < c₀` -/

/-- Large-`r` Schur bound: for `r ≥ 10`, `0 < c ≤ 3 / 5`, and `Admissible r f`,
`score c r f ≤ 9 / 10 < 1`. -/
lemma score_le_of_large_r {r c : ℝ} (hr : 10 ≤ r) (hc0 : 0 < c) (hc1 : c ≤ 3 / 5)
    {f : ℝ → ℝ} (hf : Admissible r f) :
    score c r f ≤ 9 / 10 := by
  have hr1 : 1 ≤ r := by linarith
  rcases hf with ⟨_, hfc, _, _, hfn⟩
  rw [score_eq_double_integral hr1 c hfc]
  -- Bound the symmetric double integral by 2 * ∫_0^1 ∫_0^x ... and restrict to [0, b] as b → 1⁻!
  let u : ℝ → ℝ := fun x => Real.sqrt (weight r x) * |f x|
  have huc : ContinuousOn u (Icc 0 1) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_weight hr1)).mul hfc.abs
  have hu_sq : ∀ b ∈ Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..b, (u x) ^ 2) ≤ 1 := fun b hb => by
    rw [← hfn]
    have h1 : (∫ x in (0 : ℝ)..b, (u x) ^ 2) = ∫ x in (0 : ℝ)..b, weight r x * (f x) ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hb.1] at hx
        dsimp [u]; rw [mul_pow, Real.sq_sqrt (weight_nonneg (hx.2.trans hb.2)), sq_abs]
    rw [h1]
    have hci : ContinuousOn (fun x => weight r x * (f x) ^ 2) (Icc 0 1) :=
      (continuousOn_weight hr1).mul (hfc.pow 2)
    have hrem : 0 ≤ ∫ x in b..1, weight r x * (f x) ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) hb.2
        fun x hx => mul_nonneg (weight_nonneg hx.2) (sq_nonneg _)
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hci.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1)
      ((hci.mono (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc hb.2)
    linarith [hfn, hrem, hsp]
  have hschur_b : ∀ b ∈ Ioo (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b,
        weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) ≤
        c * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by
    intro b hb
    -- Pointwise Schur AM-GM with `(1 - x)^(-1/2)`:
    -- Pointwise bound by `(1/2) * (S(x, y) * u(y)^2 + S(y, x) * u(x)^2)` on `[0, b]^2`
    let S : ℝ → ℝ → ℝ := fun x y =>
      if y ≤ x then ((1 - x) / (1 - y)) ^ (r ^ 2 / 2 - 1)
      else ((1 - y) / (1 - x)) ^ (r ^ 2 / 2)
    have hpt : ∀ x ∈ Icc (0 : ℝ) b, ∀ y ∈ Icc (0 : ℝ) b,
        weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y ≤
          (c / 2) * (S x y * (u y) ^ 2 + S y x * (u x) ^ 2) := by
      intro x hx y hy
      have hxp : 0 < 1 - x := by linarith [hx.2, hb.2]
      have hyp : 0 < 1 - y := by linarith [hy.2, hb.2]
      have hcore : weight r (max x y) * |f x| * |f y| ≤
          (1 / 2) * (S x y * (u y) ^ 2 + S y x * (u x) ^ 2) := by
        have hw_id : ∀ z w : ℝ, 0 < 1 - z → 0 < 1 - w → w ≤ z →
            weight r z * |f z| * |f w| ≤
              (1 / 2) * (((1 - z) / (1 - w)) ^ (r ^ 2 / 2 - 1) * (u w) ^ 2 +
                ((1 - z) / (1 - w)) ^ (r ^ 2 / 2) * (u z) ^ 2) := by
          intro z w hzp hwp hwz
          have hrat_pos : 0 < (1 - z) / (1 - w) := div_pos hzp hwp
          let A : ℝ := ((1 - z) / (1 - w)) ^ (r ^ 2 / 4 - 1 / 2) * u w
          let B : ℝ := ((1 - z) / (1 - w)) ^ (r ^ 2 / 4) * u z
          have hAB : A * B = weight r z * |f z| * |f w| := by
            dsimp [A, B, u, weight]
            have h1 : ((1 - z) / (1 - w)) ^ (r ^ 2 / 4 - 1 / 2) *
                ((1 - z) / (1 - w)) ^ (r ^ 2 / 4) =
                ((1 - z) / (1 - w)) ^ ((r ^ 2 - 1) / 2) := by
              rw [← Real.rpow_add hrat_pos]; congr 1; ring
            have h2 : Real.sqrt ((1 - z) ^ (r ^ 2 - 1)) = (1 - z) ^ ((r ^ 2 - 1) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hzp.le]; congr 1; ring
            have h3 : Real.sqrt ((1 - w) ^ (r ^ 2 - 1)) = (1 - w) ^ ((r ^ 2 - 1) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hwp.le]; congr 1; ring
            have h4 : ((1 - z) / (1 - w)) ^ ((r ^ 2 - 1) / 2) *
                (1 - w) ^ ((r ^ 2 - 1) / 2) * (1 - z) ^ ((r ^ 2 - 1) / 2) =
                (1 - z) ^ (r ^ 2 - 1) := by
              rw [Real.div_rpow hzp.le hwp.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hwp _).ne',
                  ← Real.rpow_add hzp]; congr 1; ring
            calc _ = (((1 - z) / (1 - w)) ^ (r ^ 2 / 4 - 1 / 2) *
                      ((1 - z) / (1 - w)) ^ (r ^ 2 / 4)) *
                      Real.sqrt ((1 - w) ^ (r ^ 2 - 1)) *
                      Real.sqrt ((1 - z) ^ (r ^ 2 - 1)) * |f z| * |f w| := by ring
              _ = _ := by rw [h1, h2, h3, h4]
          have hA2 : A ^ 2 = ((1 - z) / (1 - w)) ^ (r ^ 2 / 2 - 1) * (u w) ^ 2 := by
            dsimp [A]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hrat_pos.le]
            congr 1; push_cast; ring
          have hB2 : B ^ 2 = ((1 - z) / (1 - w)) ^ (r ^ 2 / 2) * (u z) ^ 2 := by
            dsimp [B]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hrat_pos.le]
            congr 1; push_cast; ring
          have hamgm : A * B ≤ (1 / 2) * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
          rwa [hAB, hA2, hB2] at hamgm
        rcases le_total y x with hyx | hxy
        · rw [max_eq_left hyx]
          by_cases heq : x = y
          · subst heq; simp only [S, le_rfl, ↓reduceIte, div_self hxp.ne', Real.one_rpow]
            dsimp [u]; rw [mul_pow, Real.sq_sqrt (weight_nonneg (hx.2.trans hb.2.le)), sq_abs]
            have : weight r x * |f x| * |f x| = weight r x * (f x) ^ 2 := by
              rw [mul_assoc, ← sq, sq_abs]
            linarith
          · have hny : ¬ x ≤ y := fun h => heq (le_antisymm h hyx)
            simp only [S, hyx, hny, ↓reduceIte]
            exact hw_id x y hxp hyp hyx
        · rw [max_eq_right hxy]
          by_cases heq : x = y
          · subst heq; simp only [S, le_rfl, ↓reduceIte, div_self hxp.ne', Real.one_rpow]
            dsimp [u]; rw [mul_pow, Real.sq_sqrt (weight_nonneg (hx.2.trans hb.2.le)), sq_abs]
            have : weight r x * |f x| * |f x| = weight r x * (f x) ^ 2 := by
              rw [mul_assoc, ← sq, sq_abs]
            linarith
          · have hnx : ¬ y ≤ x := fun h => heq (le_antisymm hxy h)
            simp only [S, hxy, hnx, ↓reduceIte]
            have h := hw_id y x hyp hxp hxy
            linarith
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (weight_nonneg (max_le (hx.2.trans hb.2.le) (hy.2.trans hb.2.le))),
          abs_of_pos hc0]
      calc _ ≤ weight r (max x y) * c * 1 * |f x| * |f y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _)
                (mul_nonneg (weight_nonneg (max_le (hx.2.trans hb.2.le) (hy.2.trans hb.2.le)))
                  hc0.le))
              (abs_nonneg _)) (abs_nonneg _)
        _ = c * (weight r (max x y) * |f x| * |f y|) := by ring
        _ ≤ c * ((1 / 2) * (S x y * (u y) ^ 2 + S y x * (u x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcore hc0.le
        _ = _ := by ring
    -- Row integral bound: for every y ∈ [0, b], ∫_0^b S x y dx ≤ 2 / r^2 + 2 / (r^2 - 2)!
    have hS_row : ∀ y ∈ Icc (0 : ℝ) b,
        (∫ x in (0 : ℝ)..b, S x y) ≤ 2 / r ^ 2 + 2 / (r ^ 2 - 2) := by
      intro y hy
      have hyp : 0 < 1 - y := by linarith [hy.2, hb.2]
      have hbp : 0 < 1 - b := sub_pos.mpr hb.2
      have hi1 : IntervalIntegrable (fun x => S x y) volume 0 y := by
        have hc : ContinuousOn (fun x => ((1 - y) / (1 - x)) ^ (r ^ 2 / 2)) (Icc 0 y) :=
          (continuousOn_const.div ((continuous_const.sub continuous_id).continuousOn)
            fun x hx => sub_ne_zero.mpr (by dsimp; linarith [hx.2, hyp])).rpow_const
            fun _ _ => Or.inr (by positivity)
        refine (hc.intervalIntegrable_of_Icc hy.1).congr fun x hx => ?_
        rw [uIoc_of_le hy.1] at hx
        by_cases heq : x = y
        · subst heq; simp [S, div_self hyp.ne']
        · have hny : ¬ y ≤ x := not_le.mpr (lt_of_le_of_ne hx.2 heq)
          simp [S, hny]
      have hi2 : IntervalIntegrable (fun x => S x y) volume y b := by
        have hc : ContinuousOn (fun x => ((1 - x) / (1 - y)) ^ (r ^ 2 / 2 - 1)) (Icc y b) :=
          ((continuousOn_const.sub continuousOn_id).div_const _).rpow_const
            fun _ _ => Or.inr (by nlinarith)
        refine (hc.intervalIntegrable_of_Icc hy.2).congr fun x hx => ?_
        rw [uIoc_of_le hy.2] at hx; simp [S, hx.1.le]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hb_right : (∫ x in y..b, S x y) ≤ 2 / r ^ 2 := by
        have heq : (∫ x in y..b, S x y) =
            ((1 - y) ^ (-(r ^ 2 / 2 - 1))) * ∫ x in y..b, (1 - x) ^ (r ^ 2 / 2 - 1) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hy.2] at hx
          have hxp : 0 ≤ 1 - x := by linarith [hx.2, hbp]
          dsimp only [S]; rw [if_pos hx.1, Real.div_rpow hxp hyp.le,
            Real.rpow_neg hyp.le, div_eq_mul_inv, mul_comm]
        rw [heq, integral_one_sub_rpow (by nlinarith) hy.2 hb.2.le,
            show r ^ 2 / 2 - 1 + 1 = r ^ 2 / 2 by ring]
        have hdrop : (1 - y) ^ (r ^ 2 / 2) - (1 - b) ^ (r ^ 2 / 2) ≤ (1 - y) ^ (r ^ 2 / 2) :=
          sub_le_self _ (Real.rpow_nonneg hbp.le _)
        calc _ ≤ (1 - y) ^ (-(r ^ 2 / 2 - 1)) * ((1 - y) ^ (r ^ 2 / 2) / (r ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdrop (by positivity))
                (Real.rpow_nonneg hyp.le _)
          _ = (1 - y) / (r ^ 2 / 2) := by
              rw [← mul_div_assoc, ← Real.rpow_add hyp,
                  show -(r ^ 2 / 2 - 1) + r ^ 2 / 2 = 1 by ring, Real.rpow_one]
          _ ≤ 1 / (r ^ 2 / 2) := div_le_div_of_nonneg_right (by linarith [hy.1]) (by positivity)
          _ = 2 / r ^ 2 := by ring
      have hb_left : (∫ x in (0 : ℝ)..y, S x y) ≤ 2 / (r ^ 2 - 2) := by
        have heq : (∫ x in (0 : ℝ)..y, S x y) =
            (1 - y) ^ (r ^ 2 / 2) * ∫ x in (0 : ℝ)..y, (1 - x) ^ (-(r ^ 2 / 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ y by rw [ae_iff]; simp] with x hxy hx
          rw [uIoc_of_le hy.1] at hx
          have hny : ¬ y ≤ x := not_le.mpr (lt_of_le_of_ne hx.2 hxy)
          have hxp : 0 ≤ 1 - x := by linarith [hx.2, hyp]
          dsimp only [S]; rw [if_neg hny, Real.div_rpow hyp.le hxp,
            Real.rpow_neg hxp, div_eq_mul_inv]
        -- Direct FTC for (1 - x)^(-r^2/2) on [0, y] (y < 1)
        have hftc : (∫ x in (0 : ℝ)..y, (1 - x) ^ (-(r ^ 2 / 2))) =
            ((1 - y) ^ (1 - r ^ 2 / 2) - 1) / (r ^ 2 / 2 - 1) := by
          let F : ℝ → ℝ := fun x => (1 - x) ^ (1 - r ^ 2 / 2) / (r ^ 2 / 2 - 1)
          have hden : 0 < r ^ 2 / 2 - 1 := by nlinarith
          have hFd : ∀ x ∈ Set.uIcc (0 : ℝ) y, HasDerivAt F ((1 - x) ^ (-(r ^ 2 / 2))) x := by
            intro x hx; rw [uIcc_of_le hy.1] at hx
            have hxp : 0 < 1 - x := by linarith [hx.2, hyp]
            have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
              simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
            refine ((hs.rpow_const (p := 1 - r ^ 2 / 2) (Or.inl hxp.ne')).div_const
              _).congr_deriv ?_
            rw [show 1 - r ^ 2 / 2 - 1 = -(r ^ 2 / 2) by ring]
            have hr22 : r ^ 2 - 2 ≠ 0 := by linarith
            field_simp [hden.ne', hr22]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
            (((continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
              Or.inl (sub_ne_zero.mpr
                (by dsimp; rw [uIcc_of_le hy.1] at hx; linarith [hx.2, hyp]))).intervalIntegrable)]
          simp [F, sub_div]
        rw [heq, hftc]
        have hden : 0 < r ^ 2 / 2 - 1 := by nlinarith
        have hdrop : (1 - y) ^ (1 - r ^ 2 / 2) - 1 ≤ (1 - y) ^ (1 - r ^ 2 / 2) := by linarith
        calc _ ≤ (1 - y) ^ (r ^ 2 / 2) * ((1 - y) ^ (1 - r ^ 2 / 2) / (r ^ 2 / 2 - 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdrop hden.le)
                (Real.rpow_nonneg hyp.le _)
          _ = (1 - y) / (r ^ 2 / 2 - 1) := by
              rw [← mul_div_assoc, ← Real.rpow_add hyp,
                  show r ^ 2 / 2 + (1 - r ^ 2 / 2) = 1 by ring, Real.rpow_one]
          _ ≤ 1 / (r ^ 2 / 2 - 1) := div_le_div_of_nonneg_right (by linarith [hy.1]) hden.le
          _ = 2 / (r ^ 2 - 2) := by field_simp [hden.ne', (show r ^ 2 - 2 ≠ 0 by nlinarith)]
      linarith [hb_left, hb_right]
    -- Integrate `hpt` over `(x, y) ∈ [0, b]^2` and use Fubini on `S x y * (u y)^2`!
    have hS_int : IntegrableOn (fun p : ℝ × ℝ => S p.1 p.2) (Ioc 0 b ×ˢ Ioc 0 b) := by
      have h1 : IntegrableOn (fun p : ℝ × ℝ => ((1 - p.1) / (1 - p.2)) ^ (r ^ 2 / 2 - 1))
          (Ioc 0 b ×ˢ Ioc 0 b) :=
        (((((continuous_const.sub continuous_fst).continuousOn.div
          (continuous_const.sub continuous_snd).continuousOn
          fun p hp => sub_ne_zero.mpr (by dsimp; linarith [hp.2.2, hb.2])).rpow_const
          fun _ _ => Or.inr (by nlinarith)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      have h2 : IntegrableOn (fun p : ℝ × ℝ => ((1 - p.2) / (1 - p.1)) ^ (r ^ 2 / 2))
          (Ioc 0 b ×ˢ Ioc 0 b) :=
        (((((continuous_const.sub continuous_snd).continuousOn.div
          (continuous_const.sub continuous_fst).continuousOn
          fun p hp => sub_ne_zero.mpr (by dsimp; linarith [hp.1.2, hb.2])).rpow_const
          fun _ _ => Or.inr (by positivity)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      have hpc : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        (isClosed_le continuous_snd continuous_fst).measurableSet
      exact Integrable.mono' (h1.norm.add h2.norm)
        (Measurable.ite hpc
          (((measurable_const.sub measurable_fst).div
            (measurable_const.sub measurable_snd)).pow_const _)
          (((measurable_const.sub measurable_snd).div
            (measurable_const.sub measurable_fst)).pow_const _)).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          dsimp only [S]; split_ifs
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _))
    have hSu1 : IntegrableOn (fun p : ℝ × ℝ => S p.1 p.2 * (u p.2) ^ 2) (Ioc 0 b ×ˢ Ioc 0 b) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((huc.pow 2).mono (Icc_subset_Icc_right hb.2.le))
      have hu2m : AEStronglyMeasurable (fun p : ℝ × ℝ => (u p.2) ^ 2)
          (volume.restrict (Ioc 0 b ×ˢ Ioc 0 b)) :=
        (((huc.pow 2).comp continuous_snd.continuousOn
          fun _ h => ⟨h.2.1.le, h.2.2.trans hb.2.le⟩).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc))
      refine Integrable.mono' (hS_int.norm.mul_const (max B 0))
        (hS_int.aestronglyMeasurable.mul hu2m) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hB p.2 ⟨hp.2.1.le, hp.2.2⟩).trans (le_max_left B 0)) (norm_nonneg _)
    have hsum1 : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, S x y * (u y) ^ 2) ≤
        2 / r ^ 2 + 2 / (r ^ 2 - 2) := by
      rw [intervalIntegral_swap hb.1.le hb.1.le hSu1]
      have hcongr : (∫ y in (0 : ℝ)..b, ∫ x in (0 : ℝ)..b, S x y * (u y) ^ 2) =
          ∫ y in (0 : ℝ)..b, (u y) ^ 2 * ∫ x in (0 : ℝ)..b, S x y :=
        intervalIntegral.integral_congr fun y _ => by
          rw [intervalIntegral.integral_mul_const, mul_comm]
      rw [hcongr]
      have hle : (∫ y in (0 : ℝ)..b, (u y) ^ 2 * ∫ x in (0 : ℝ)..b, S x y) ≤
          ∫ y in (0 : ℝ)..b, (u y) ^ 2 * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by
        refine intervalIntegral.integral_mono_on (μ := volume) hb.1.le ?_
          ((((huc.pow 2).mono (Icc_subset_Icc_right hb.2.le)).mul
            continuousOn_const).intervalIntegrable_of_Icc hb.1.le)
          fun y hy => mul_le_mul_of_nonneg_left (hS_row y hy) (sq_nonneg _)
        exact (intervalIntegrable_prod_right hb.1.le hb.1.le hSu1).congr fun y _ => by
          rw [intervalIntegral.integral_mul_const, mul_comm]
      rw [intervalIntegral.integral_mul_const] at hle
      exact hle.trans (mul_le_of_le_one_left (add_nonneg (by positivity) (div_nonneg zero_le_two
        (by nlinarith)))
        (hu_sq b ⟨hb.1.le, hb.2.le⟩))
    have hsum2 : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, S y x * (u x) ^ 2) ≤
        2 / r ^ 2 + 2 / (r ^ 2 - 2) := by
      have hcongr : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, S y x * (u x) ^ 2) =
          ∫ x in (0 : ℝ)..b, (u x) ^ 2 * ∫ y in (0 : ℝ)..b, S y x :=
        intervalIntegral.integral_congr fun x _ => by
          rw [intervalIntegral.integral_mul_const, mul_comm]
      rw [hcongr]
      have hle : (∫ x in (0 : ℝ)..b, (u x) ^ 2 * ∫ y in (0 : ℝ)..b, S y x) ≤
          ∫ x in (0 : ℝ)..b, (u x) ^ 2 * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by
        refine intervalIntegral.integral_mono_on (μ := volume) hb.1.le ?_
          ((((huc.pow 2).mono (Icc_subset_Icc_right hb.2.le)).mul
            continuousOn_const).intervalIntegrable_of_Icc hb.1.le)
          fun x hx => mul_le_mul_of_nonneg_left (hS_row x hx) (sq_nonneg _)
        exact (intervalIntegrable_prod_right hb.1.le hb.1.le hSu1).congr fun z _ => by
          rw [intervalIntegral.integral_mul_const, mul_comm]
      rw [intervalIntegral.integral_mul_const] at hle
      exact hle.trans (mul_le_of_le_one_left (add_nonneg (by positivity) (div_nonneg zero_le_two
        (by nlinarith)))
        (hu_sq b ⟨hb.1.le, hb.2.le⟩))
    -- Combine hsum1 and hsum2!
    have hK_c : ContinuousOn (fun p : ℝ × ℝ =>
        weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      (((((continuousOn_weight hr1).comp (continuous_fst.max continuous_snd).continuousOn
        fun _ h => ⟨le_max_of_le_left h.1.1, max_le h.1.2 h.2.2⟩).mul continuousOn_const).mul
        (Real.continuous_sinc.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd))).continuousOn).mul
        (hfc.comp continuous_fst.continuousOn fun _ h => h.1)).mul
        (hfc.comp continuous_snd.continuousOn fun _ h => h.2)
    have hSu_y : ∀ x ∈ Icc (0 : ℝ) b,
        IntervalIntegrable (fun y => S x y * (u y) ^ 2) volume 0 b := fun x hx => by
      have h1 : IntervalIntegrable (fun y => S x y * (u y) ^ 2) volume 0 x := by
        have hc : ContinuousOn (fun y => ((1 - x) / (1 - y)) ^ (r ^ 2 / 2 - 1) * (u y) ^ 2)
            (Icc 0 x) :=
          (((continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun y hy => sub_ne_zero.mpr (by dsimp; linarith [hy.2, hx.2, hb.2])).rpow_const
            fun _ _ => Or.inr (by nlinarith)).mul
            ((huc.pow 2).mono (Icc_subset_Icc_right (hx.2.trans hb.2.le))))
        exact (hc.intervalIntegrable_of_Icc hx.1).congr fun y hy => by
          rw [uIoc_of_le hx.1] at hy; simp [S, hy.2]
      have h2 : IntervalIntegrable (fun y => S x y * (u y) ^ 2) volume x b := by
        have hc : ContinuousOn (fun y => ((1 - y) / (1 - x)) ^ (r ^ 2 / 2) * (u y) ^ 2) (Icc x b) :=
          ((((continuousOn_const.sub continuousOn_id).div_const _).rpow_const
            fun _ _ => Or.inr (by positivity)).mul
            ((huc.pow 2).mono fun y hy => ⟨hx.1.trans hy.1, hy.2.trans hb.2.le⟩))
        exact (hc.intervalIntegrable_of_Icc hx.2).congr fun y hy => by
          rw [uIoc_of_le hx.2] at hy; simp [S, not_le.mpr hy.1]
      exact h1.trans h2
    have hSy_y : ∀ x ∈ Icc (0 : ℝ) b,
        IntervalIntegrable (fun y => S y x * (u x) ^ 2) volume 0 b := fun x hx => by
      have h1 : IntervalIntegrable (fun y => S y x) volume 0 x := by
        have hc : ContinuousOn (fun y => ((1 - x) / (1 - y)) ^ (r ^ 2 / 2)) (Icc 0 x) :=
          (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun y hy => sub_ne_zero.mpr (by dsimp; linarith [hy.2, hx.2, hb.2])).rpow_const
            fun _ _ => Or.inr (by positivity)
        exact (hc.intervalIntegrable_of_Icc hx.1).congr fun y hy => by
          rw [uIoc_of_le hx.1] at hy
          by_cases heq : y = x
          · subst heq; simp [S, div_self (show 1 - y ≠ 0 by linarith [hx.2, hb.2])]
          · simp [S, not_le.mpr (lt_of_le_of_ne hy.2 heq)]
      have h2 : IntervalIntegrable (fun y => S y x) volume x b := by
        have hc : ContinuousOn (fun y => ((1 - y) / (1 - x)) ^ (r ^ 2 / 2 - 1)) (Icc x b) :=
          ((continuousOn_const.sub continuousOn_id).div_const _).rpow_const
            fun _ _ => Or.inr (by nlinarith)
        exact (hc.intervalIntegrable_of_Icc hx.2).congr fun y hy => by
          rw [uIoc_of_le hx.2] at hy; simp [S, hy.1.le]
      exact (h1.trans h2).mul_const _
    have hpt_x : ∀ x ∈ Icc (0 : ℝ) b,
        (∫ y in (0 : ℝ)..b,
          weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) ≤
          (c / 2) * ((∫ y in (0 : ℝ)..b, S x y * (u y) ^ 2) +
            ∫ y in (0 : ℝ)..b, S y x * (u x) ^ 2) := fun x hx => by
      rw [← intervalIntegral.integral_add (hSu_y x hx) (hSy_y x hx),
          ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (μ := volume) hb.1.le
        ((hK_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨⟨hx.1, hx.2.trans hb.2.le⟩, ⟨hy.1, hy.2.trans
            hb.2.le⟩⟩).intervalIntegrable_of_Icc
          hb.1.le)
        (((hSu_y x hx).add (hSy_y x hx)).const_mul _) fun y hy => hpt x hx y hy
    have hi_lhs : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b,
        weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le]
      have hi2 : IntegrableOn (fun p : ℝ × ℝ =>
          weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
          (Ioc 0 b ×ˢ Ioc 0 b) :=
        (hK_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hb.2.le))
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hb.2.le)))
      have hi2' : Integrable (fun p : ℝ × ℝ =>
          weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2)
          ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b))) := by
        rwa [Measure.prod_restrict]
      exact hi2'.integral_prod_left.congr
        (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hb.1.le).symm)
    have hi_s1 : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b, S x y * (u y) ^ 2) volume 0 b := by
      exact intervalIntegrable_prod_left hb.1.le hb.1.le hSu1
    have hi_s2 : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b, S y x * (u x) ^ 2) volume 0 b := by
      exact intervalIntegrable_prod_right hb.1.le hb.1.le hSu1
    have htot := intervalIntegral.integral_mono_on (μ := volume) hb.1.le hi_lhs
      ((hi_s1.add hi_s2).const_mul _) hpt_x
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_s1 hi_s2] at htot
    refine htot.trans ?_
    have : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, S x y * (u y) ^ 2) +
        (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, S y x * (u x) ^ 2) ≤
        2 * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by linarith
    calc _ ≤ (c / 2) * (2 * (2 / r ^ 2 + 2 / (r ^ 2 - 2))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = c * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by ring
  -- Take b → 1⁻!
  have hlim : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      weight r (max x y) * c * Real.sinc (Real.pi * c * (x - y)) * f x * f y) ≤
      c * (2 / r ^ 2 + 2 / (r ^ 2 - 2)) := by
    let Φ : ℝ × ℝ → ℝ := fun p =>
      weight r (max p.1 p.2) * c * Real.sinc (Real.pi * c * (p.1 - p.2)) * f p.1 * f p.2
    have hΦc : ContinuousOn Φ (Icc 0 1 ×ˢ Icc 0 1) :=
      (((((continuousOn_weight hr1).comp (continuous_fst.max continuous_snd).continuousOn
        fun _ h => ⟨le_max_of_le_left h.1.1, max_le h.1.2 h.2.2⟩).mul continuousOn_const).mul
        (Real.continuous_sinc.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd))).continuousOn).mul
        (hfc.comp continuous_fst.continuousOn fun _ h => h.1)).mul
        (hfc.comp continuous_snd.continuousOn fun _ h => h.2)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦc
    let B' : ℝ := max B 0 + 1
    have htend : Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Φ (x, y))
        (nhdsWithin 1 (Ioo 0 1))
        (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ (x, y))) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      refine ⟨ε / (3 * B'), by positivity, fun b hb hbd => ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb.2)] at hbd
      have hBbd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |Φ (x, y)| ≤ B' := fun x hx y hy =>
        (by simpa using hB (x, y) ⟨hx, hy⟩ : |Φ (x, y)| ≤ B).trans
          (by dsimp [B']; linarith [le_max_left B 0])
      have hiy : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          IntervalIntegrable (fun y => Φ (x, y)) volume p q := fun x hx p hp q hq =>
        (hΦc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨hx, uIcc_subset_Icc hp hq hy⟩).intervalIntegrable
      have hix : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) 1,
          IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..d, Φ (x, y)) volume p q := by
        intro p hp q hq d hd
        have hsub_pq := uIcc_subset_Icc hp hq
        have h1 : IntegrableOn Φ (uIoc p q ×ˢ Ioc 0 d) :=
          (hΦc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono (uIoc_subset_uIcc.trans hsub_pq)
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hd.2)))
        rw [intervalIntegrable_iff]
        have h1' : Integrable (fun z : ℝ × ℝ => Φ (z.1, z.2))
            ((volume.restrict (uIoc p q)).prod (volume.restrict (Ioc 0 d))) := by
          rwa [Measure.prod_restrict]
        exact h1'.integral_prod_left.congr
          (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hd.1).symm)
      have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
      have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rw [Real.dist_eq, abs_sub_comm,
          ← intervalIntegral.integral_add_adjacent_intervals (hix 0 h0I b hbI 1 h1I)
            (hix b hbI 1 h1I 1 h1I),
          add_sub_right_comm,
          ← intervalIntegral.integral_sub (hix 0 h0I b hbI 1 h1I) (hix 0 h0I b hbI b hbI)]
      have hd1 : |∫ x in (0 : ℝ)..b, ((∫ y in (0 : ℝ)..1, Φ (x, y)) - ∫ y in (0 : ℝ)..b, Φ (x,
        y))| ≤
          B' * (1 - b) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B' * (1 - b))
          fun x hx => ?_).trans
          (by rw [sub_zero, abs_of_pos hb.1]
              exact mul_le_of_le_one_right
                (mul_nonneg (by dsimp [B']; positivity) (sub_nonneg.mpr hb.2.le)) hb.2.le)
        rw [uIoc_of_le hb.1.le] at hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hb.2.le⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals (hiy x hxI 0 h0I b hbI)
          (hiy x hxI b hbI 1 h1I), add_sub_cancel_left]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B') fun y hy => ?_).trans
          (by rw [abs_of_pos (sub_pos.mpr hb.2)])
        rw [uIoc_of_le hb.2.le] at hy
        exact hBbd x hxI y ⟨hb.1.le.trans hy.1.le, hy.2⟩
      have hd2 : |∫ x in b..1, ∫ y in (0 : ℝ)..1, Φ (x, y)| ≤ B' * (1 - b) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans
          (by rw [abs_of_pos (sub_pos.mpr hb.2)])
        rw [uIoc_of_le hb.2.le] at hx
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_).trans_eq
          (by rw [sub_zero, abs_of_pos one_pos, mul_one])
        rw [uIoc_of_le zero_le_one] at hy
        exact hBbd x ⟨hb.1.le.trans hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩
      have hlt : 2 * (B' * (1 - b)) < ε := by
        have hB'p : 0 < B' := by dsimp [B']; positivity
        calc 2 * (B' * (1 - b)) < 2 * (B' * (ε / (3 * B'))) := by nlinarith
          _ = 2 * ε / 3 := by field_simp [hB'p.ne']
          _ < ε := by linarith
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    have hnb : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
      have : nhdsWithin (1 : ℝ) (Ioo 0 1) = nhdsWithin 1 (Iio 1) :=
        nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds one_pos)
          (by ext x; simp [and_comm])
      rw [this]; exact nhdsLT_neBot 1
    exact le_of_tendsto (hx := hnb) htend (Filter.mem_of_superset self_mem_nhdsWithin hschur_b)
  have hmul : r * (c * (2 / r ^ 2 + 2 / (r ^ 2 - 2))) ≤ (1 / 2) * c := by
    have hr0 : 0 < r := by linarith
    have hr2 : 0 < r ^ 2 - 2 := by nlinarith
    have h1 : 2 / r ≤ 1 / 5 := by rw [div_le_div_iff₀ hr0 (by norm_num)]; linarith
    have h2 : 2 * r / (r ^ 2 - 2) ≤ 3 / 10 := by
      rw [div_le_div_iff₀ hr2 (by norm_num)]; nlinarith
    have heq : r * (c * (2 / r ^ 2 + 2 / (r ^ 2 - 2))) = c * (2 / r + 2 * r / (r ^ 2 - 2)) := by
      field_simp [hr0.ne', hr2.ne']
    rw [heq]; nlinarith
  have := mul_le_mul_of_nonneg_left hlim (by linarith : 0 ≤ r)
  linarith

/-- Quantitative strict bound `sinc u ^ 2 ≤ 1 - u ^ 2 / 6` for `|u| ≤ 7 / 4`. -/
lemma sinc_sq_le_of_abs_le_two {u : ℝ} (hu : |u| ≤ 7 / 4) :
    (Real.sinc u) ^ 2 ≤ 1 - u ^ 2 / 6 := by
  have hwlog : ∀ t : ℝ, 0 ≤ t → t ≤ 7 / 4 → 0 ≤ Real.sinc t ∧ Real.sinc t ≤ 1 - t ^ 2 / 10 := by
    intro t ht0 ht2
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simp
    · rw [Real.sinc_of_ne_zero htp.ne']
      have hsin_pos : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_gt_three])
      -- Prove `sin t ≤ t - t^3 / 6 + t^5 / 120` on `[0, 2]` by 5-step monotonicity!
      have h1 : ∀ s ≥ 0, 1 - s ^ 2 / 2 ≤ Real.cos s := fun s hs => by
        have h : ∀ x ≥ 0, Real.sin x ≤ x := fun x hx => Real.sin_le hx
        let φ : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
        have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const
            2))).continuousOn
          (fun x _ => (Real.differentiableAt_cos.sub
            ((differentiableAt_const _).sub
              ((differentiableAt_pow 2).div_const 2))).differentiableWithinAt)
          (fun x hx => by
            have hxp : 0 ≤ x := interior_subset hx
            have hd : HasDerivAt φ (-Real.sin x + x) x :=
              ((Real.hasDerivAt_cos x).fun_sub
                ((hasDerivAt_const x (1 : ℝ)).fun_sub
                  ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
            rw [hd.deriv]; linarith [h x hxp])
        have := hmono self_mem_Ici hs hs; simp [φ] at this; linarith
      have h2 : ∀ s ≥ 0, s - s ^ 3 / 6 ≤ Real.sin s := fun s hs => by
        let φ : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
        have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const
            6))).continuousOn
          (fun x _ => (Real.differentiableAt_sin.sub
            (differentiableAt_id.sub ((differentiableAt_pow 3).div_const
              6))).differentiableWithinAt)
          (fun x hx => by
            have hd : HasDerivAt φ (Real.cos x - (1 - x ^ 2 / 2)) x :=
              ((Real.hasDerivAt_sin x).fun_sub
                ((hasDerivAt_id' x).fun_sub
                  ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
            rw [hd.deriv]; linarith [h1 x (interior_subset hx)])
        have := hmono self_mem_Ici hs hs; simp [φ] at this; linarith
      have h3 : ∀ s ≥ 0, Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := fun s hs => by
        let φ : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
        have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
            ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
          (fun x _ => ((((differentiableAt_const _).sub ((differentiableAt_pow 2).div_const 2)).add
            ((differentiableAt_pow 4).div_const 24)).sub
            Real.differentiableAt_cos).differentiableWithinAt)
          (fun x hx => by
            have hd : HasDerivAt φ (-x + x ^ 3 / 6 + Real.sin x) x :=
              ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
                ((hasDerivAt_pow 4 x).div_const 24)).fun_sub
                (Real.hasDerivAt_cos x)).congr_deriv (by ring)
            rw [hd.deriv]; linarith [h2 x (interior_subset hx)])
        have := hmono self_mem_Ici hs hs; simp [φ] at this; linarith
      have h4 : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
        let φ : ℝ → ℝ := fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x
        have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
            ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
          (fun x _ => (((differentiableAt_id.sub ((differentiableAt_pow 3).div_const 6)).add
            ((differentiableAt_pow 5).div_const 120)).sub
            Real.differentiableAt_sin).differentiableWithinAt)
          (fun x hx => by
            have hd : HasDerivAt φ (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x :=
              ((((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 6)).fun_add
                ((hasDerivAt_pow 5 x).div_const 120)).fun_sub
                (Real.hasDerivAt_sin x)).congr_deriv (by ring)
            rw [hd.deriv]; linarith [h3 x (interior_subset hx)])
        have := hmono (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) ht0 ht0; simp [φ] at this; linarith
      refine ⟨div_nonneg hsin_pos htp.le, (div_le_iff₀ htp).mpr ?_⟩
      have ht2_sq : t ^ 2 ≤ 49 / 16 := by nlinarith
      have hcube : 0 ≤ t ^ 3 := by positivity
      nlinarith
  have habs_eq : Real.sinc |u| = Real.sinc u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinc_neg]
  rcases hwlog |u| (abs_nonneg u) hu with ⟨h0, h1⟩
  rw [← habs_eq]
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [hsq] at h1
  have hu2_le : u ^ 2 ≤ 49 / 16 := by
    have : |u| ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    linarith
  have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
  have hexp : (1 - u ^ 2 / 10) ^ 2 = 1 - u ^ 2 / 5 + (u ^ 2) ^ 2 / 100 := by ring
  have hpr : Real.sinc |u| ^ 2 ≤ (1 - u ^ 2 / 10) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- Hilbert-Schmidt lower bound: `score (1/2 + 1/500000) r f < 1` for all `Admissible r f`, hence
every `c ∈ trialParameters` satisfies `1/2 + 1/500000 ≤ c` (in particular `1/2 < c₀`)! -/
lemma not_feasible_half_plus : ¬ Feasible (1 / 2 + 1 / 500000) := by
  set c₁ : ℝ := 1 / 2 + 1 / 500000
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; norm_num
  rintro ⟨r, f, hf, hsc⟩
  by_cases hr10 : 10 ≤ r
  · have hle9 : score c₁ r f ≤ 9 / 10 :=
      score_le_of_large_r hr10 hc₁_pos (by dsimp [c₁]; norm_num) hf
    exact not_lt_of_ge (hle9.trans (by norm_num : (9 / 10 : ℝ) ≤ 1)) hsc
  · have hr_lt : r < 10 := lt_of_not_ge hr10
    rcases hf with ⟨hr, hfc, _, _, hfn⟩
    rw [score_eq_double_integral hr c₁ hfc] at hsc
    -- Double Cauchy-Schwarz on `[0, b]^2` (`b < 1`):
    -- `(∫_0^b ∫_0^b w_r(max x y) c₁ sinc(π c₁ (x - y)) f x f y)^2`
    --   `≤ c₁^2 * ∫_0^b ∫_0^b (w_r(max x y)^2 / (w_r x * w_r y)) * sinc(π c₁ (x - y))^2`
    --   `≤ c₁^2 * 2 * ∫_0^1 ∫_0^x ((1 - x)/(1 - y))^(r^2 - 1) * (1 - (x - y)^2 / 3)`!
    have hsinc_bd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        (Real.sinc (Real.pi * c₁ * (x - y))) ^ 2 ≤ 1 - (x - y) ^ 2 / 3 := by
      intro x hx y hy
      have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hu : |Real.pi * c₁ * (x - y)| ≤ 7 / 4 := by
        rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hc₁_pos)]
        have : Real.pi * c₁ ≤ 7 / 4 := by dsimp [c₁]; linarith [Real.pi_lt_d2]
        exact (mul_le_of_le_one_right (by positivity) hxy).trans this
      refine (sinc_sq_le_of_abs_le_two hu).trans ?_
      have hpc2 : (2 : ℝ) ≤ (Real.pi * c₁) ^ 2 := by
        have hlo : (3 / 2 : ℝ) ≤ Real.pi * c₁ := by dsimp [c₁]; linarith [Real.pi_gt_three]
        calc (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
          _ ≤ (Real.pi * c₁) ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
      have hmul := mul_le_mul_of_nonneg_right hpc2 (sq_nonneg (x - y))
      rw [show (Real.pi * c₁ * (x - y)) ^ 2 = (Real.pi * c₁) ^ 2 * (x - y) ^ 2 by ring]
      have hdiv : (x - y) ^ 2 / 3 ≤ (Real.pi * c₁) ^ 2 * (x - y) ^ 2 / 6 := by
        calc (x - y) ^ 2 / 3 = 2 * (x - y) ^ 2 / 6 := by ring
          _ ≤ (Real.pi * c₁) ^ 2 * (x - y) ^ 2 / 6 :=
              div_le_div_of_nonneg_right hmul (by norm_num)
      exact sub_le_sub_left hdiv 1
    -- Compute the Hilbert-Schmidt upper bound explicitly!
    have hhs_eval : ∀ b ∈ Ioo (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b,
          ((weight r (max x y)) ^ 2 / (weight r x * weight r y)) * (1 - (x - y) ^ 2 / 3)) ≤
        (1 / r ^ 2) * (1 - 1 / (3 * (r ^ 2 + 1) * (r ^ 2 + 2))) := by
      intro b hb
      -- Equal to 2 * ∫_0^b (1 - y)^(-(r^2-1)) * (∫_y^b (1 - x)^(r^2-1) * (1 - (x - y)^2 / 3) dx) dy
      -- ≤ 2 * ∫_0^1 (1 - y)^(-(r^2-1)) * (∫_y^1 (1 - x)^(r^2-1) * (1 - (x - y)^2 / 3) dx) dy!
      have hinner_1 : ∀ y ∈ Ico (0 : ℝ) 1,
          (∫ x in y..1, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3)) =
            (1 - y) ^ (r ^ 2) / r ^ 2 -
              (2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2))) * (1 - y) ^ (r ^ 2 + 2) := by
        intro y hy
        have hyp : 0 < 1 - y := sub_pos.mpr hy.2
        have hr2 : 0 < r ^ 2 := by positivity
        -- Write (x - y)^2 = ((1 - y) - (1 - x))^2 = (1 - y)^2 - 2*(1 - y)*(1 - x) + (1 - x)^2!
        have ha : -1 < r ^ 2 - 1 := by nlinarith
        have h0 := integral_one_sub_rpow ha hy.2.le le_rfl
        have h1 := integral_one_sub_rpow (s := r ^ 2) (by linarith) hy.2.le le_rfl
        have h2 := integral_one_sub_rpow (s := r ^ 2 + 1) (by linarith) hy.2.le le_rfl
        simp only [sub_self, sub_add_cancel, Real.zero_rpow hr2.ne',
          Real.zero_rpow (show r ^ 2 + 1 ≠ 0 by positivity),
          Real.zero_rpow (show r ^ 2 + 1 + 1 ≠ 0 by positivity), sub_zero] at h0 h1 h2
        have hci : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun x => (1 - x) ^ s) volume y 1 :=
          fun s hs => ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ => Or.inr hs).intervalIntegrable_of_Icc hy.2.le
        have hrew : (fun x => (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3)) =ᶠ[ae
          (volume.restrict (Ioc y 1))]
            fun x => (1 - (1 - y) ^ 2 / 3) * (1 - x) ^ (r ^ 2 - 1) +
              (2 * (1 - y) / 3) * (1 - x) ^ (r ^ 2) - (1 / 3) * (1 - x) ^ (r ^ 2 + 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · simp [Real.zero_rpow hr2.ne', Real.zero_rpow (show r ^ 2 + 1 ≠ 0 by positivity)]; ring
          · have hxp : 0 < 1 - x := sub_pos.mpr hlt
            have p1 : (1 - x) ^ (r ^ 2) = (1 - x) ^ (r ^ 2 - 1) * (1 - x) := by
              rw [← Real.rpow_add_one hxp.ne', sub_add_cancel]
            have p2 : (1 - x) ^ (r ^ 2 + 1) = (1 - x) ^ (r ^ 2 - 1) * (1 - x) ^ 2 := by
              rw [show (1 - x) ^ (r ^ 2 + 1) = (1 - x) ^ (r ^ 2) * (1 - x) from
              Real.rpow_add_one hxp.ne' (r ^ 2), p1]; ring
            rw [p1, p2]; ring
        have hcongr : (∫ x in y..1, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3)) =
            ∫ x in y..1, ((1 - (1 - y) ^ 2 / 3) * (1 - x) ^ (r ^ 2 - 1) +
              (2 * (1 - y) / 3) * (1 - x) ^ (r ^ 2) - (1 / 3) * (1 - x) ^ (r ^ 2 + 1)) := by
          rw [intervalIntegral.integral_of_le hy.2.le, intervalIntegral.integral_of_le hy.2.le]
          exact integral_congr_ae hrew
        have ha0 : 0 ≤ r ^ 2 - 1 := by nlinarith
        rw [hcongr,
            intervalIntegral.integral_sub (((hci _ ha0).const_mul _).add ((hci _
              hr2.le).const_mul _))
              ((hci _ (by positivity)).const_mul _),
            intervalIntegral.integral_add ((hci _ ha0).const_mul _) ((hci _ hr2.le).const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, h0, h1, h2,
            show r ^ 2 + 1 + 1 = r ^ 2 + 2 by ring]
        have ep2 : (1 - y) ^ (r ^ 2 + 2) = (1 - y) ^ (r ^ 2) * (1 - y) ^ 2 := by
          rw [← Real.rpow_natCast (1 - y) 2, ← Real.rpow_add hyp]; push_cast; rfl
        have ep1 : (1 - y) ^ (r ^ 2 + 1) = (1 - y) ^ (r ^ 2) * (1 - y) := by
          rw [← Real.rpow_add_one hyp.ne']
        rw [ep1, ep2]
        field_simp [hr2.ne', (show r ^ 2 + 1 ≠ 0 by positivity),
          (show r ^ 2 + 2 ≠ 0 by positivity)]
        ring
      -- For y ∈ [0, b], ∫_y^b ≤ ∫_y^1 since integrand ≥ 0!
      let Ψ : ℝ × ℝ → ℝ := fun p =>
        ((weight r (max p.1 p.2)) ^ 2 / (weight r p.1 * weight r p.2)) * (1 - (p.1 - p.2) ^ 2 / 3)
      have hΨ_nn : ∀ p ∈ Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) b, 0 ≤ Ψ p := fun p hp =>
        mul_nonneg (div_nonneg (sq_nonneg _)
          (mul_nonneg (weight_nonneg (hp.1.2.trans hb.2.le)) (weight_nonneg (hp.2.2.trans
            hb.2.le))))
          (by
            have h1 : |p.1 - p.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2, hb.2],
              by linarith [hp.1.2, hp.2.1, hb.2]⟩
            have h2 : (p.1 - p.2) ^ 2 ≤ 1 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
            linarith)
      have hΨc : ContinuousOn Ψ (Icc 0 b ×ˢ Icc 0 b) :=
        ((((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
          fun _ h => ⟨le_max_of_le_left h.1.1, max_le (h.1.2.trans hb.2.le) (h.2.2.trans
            hb.2.le)⟩).pow 2).div
          (((continuousOn_weight hr).comp continuous_fst.continuousOn
            fun _ h => ⟨h.1.1, h.1.2.trans hb.2.le⟩).mul
            ((continuousOn_weight hr).comp continuous_snd.continuousOn
              fun _ h => ⟨h.2.1, h.2.2.trans hb.2.le⟩))
          fun p hp => (mul_pos (weight_pos (lt_of_le_of_lt hp.1.2 hb.2))
            (weight_pos (lt_of_le_of_lt hp.2.2 hb.2))).ne')).mul
          (continuousOn_const.sub (((continuous_fst.sub continuous_snd).pow 2).div_const
            3).continuousOn))
      have hΨ_symm : ∀ x y, Ψ (x, y) = Ψ (y, x) := fun x y => by
        dsimp [Ψ]; rw [max_comm, mul_comm (weight r x)]; ring
      -- Split into y ≤ x and x ≤ y; by symmetry = 2 * ∫_0^b (∫_y^b Ψ(x, y) dx) dy!
      have hhalf : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Ψ (x, y)) =
          2 * ∫ y in (0 : ℝ)..b, ∫ x in y..b, Ψ (x, y) := by
        let ψu : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 ≤ p.2}.indicator Ψ
        have hψi : IntegrableOn ψu (Ioc 0 b ×ˢ Ioc 0 b) :=
          ((hΨc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
            (isClosed_le continuous_fst continuous_snd).measurableSet
        have hsw := intervalIntegral_swap hb.1.le hb.1.le (f := fun x y => ψu (x, y)) hψi
        have hu1 : ∀ x ∈ Icc (0 : ℝ) b, (∫ y in (0 : ℝ)..b, ψu (x, y)) = ∫ y in x..b, Ψ (x, y) := by
          intro x hx
          rw [intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_of_le hx.2,
              ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [show ∀ᵐ y : ℝ ∂volume, y ≠ x by rw [ae_iff]; simp] with y hyx
          by_cases hy : y ∈ Ioc (0 : ℝ) b
          · by_cases hxy : x ≤ y
            · simp [ψu, hy, hxy, show y ∈ Ioc x b from ⟨lt_of_le_of_ne hxy hyx.symm, hy.2⟩]
            · simp [ψu, hy, hxy, show y ∉ Ioc x b from fun h => hxy h.1.le]
          · simp [ψu, hy, show y ∉ Ioc x b from fun h => hy ⟨lt_of_le_of_lt hx.1 h.1, h.2⟩]
        have hu2 : ∀ y ∈ Icc (0 : ℝ) b, (∫ x in (0 : ℝ)..b, ψu (x, y)) = ∫ x in (0 : ℝ)..y, Ψ
          (y, x) := by
          intro y hy
          rw [intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_of_le hy.1,
              ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Ioc (0 : ℝ) b
          · by_cases hxy : x ≤ y
            · simp [ψu, hx, hxy, show x ∈ Ioc 0 y from ⟨hx.1, hxy⟩, hΨ_symm x y]
            · simp [ψu, hx, hxy, show x ∉ Ioc 0 y from fun h => hxy h.2]
          · simp [ψu, hx, show x ∉ Ioc 0 y from fun h => hx ⟨h.1, h.2.trans hy.2⟩]
        have hi_u : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b, ψu (x, y)) volume 0 b := by
          exact intervalIntegrable_prod_left hb.1.le hb.1.le hψi
        have hi_l : IntervalIntegrable (fun y => ∫ x in (0 : ℝ)..b, ψu (x, y)) volume 0 b := by
          exact intervalIntegrable_prod_right hb.1.le hb.1.le hψi
        have htot : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Ψ (x, y)) =
            (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, ψu (y, x)) +
              ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, ψu (x, y) := by
          rw [← intervalIntegral.integral_add hi_l hi_u]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hb.1.le] at hx
          rw [hu2 x hx, hu1 x hx, intervalIntegral.integral_add_adjacent_intervals
            (f := fun y => Ψ (x, y))
            ((hΨc.comp ((continuous_const.prodMk continuous_id)).continuousOn
              fun y hy => ⟨hx, ⟨hy.1, hy.2.trans hx.2⟩⟩).intervalIntegrable_of_Icc hx.1)
            ((hΨc.comp ((continuous_const.prodMk continuous_id)).continuousOn
              fun y hy => ⟨hx, ⟨hx.1.trans hy.1, hy.2⟩⟩).intervalIntegrable_of_Icc hx.2)]
        rw [htot, ← hsw]
        have h1 : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, ψu (x, y)) =
            ∫ y in (0 : ℝ)..b, ∫ x in y..b, Ψ (x, y) :=
          intervalIntegral.integral_congr fun y hy => by
            rw [uIcc_of_le hb.1.le] at hy
            rw [hu1 y hy]; exact intervalIntegral.integral_congr fun x _ => hΨ_symm y x
        rw [h1]; ring
      change (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Ψ (x, y)) ≤ _
      rw [hhalf]
      have hpt_y : ∀ y ∈ Icc (0 : ℝ) b, (∫ x in y..b, Ψ (x, y)) ≤
          (1 - y) / r ^ 2 - (2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2))) * (1 - y) ^ 3 := by
        intro y hy
        have hyp : 0 < 1 - y := by linarith [hy.2, hb.2]
        have hsimp : (∫ x in y..b, Ψ (x, y)) =
            (weight r y)⁻¹ * ∫ x in y..b, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hy.2] at hx
          have hwx : weight r x ≠ 0 := (weight_pos (lt_of_le_of_lt hx.2 hb.2)).ne'
          have hwy : weight r y ≠ 0 := (weight_pos (lt_of_le_of_lt hy.2 hb.2)).ne'
          dsimp [Ψ]; rw [max_eq_left hx.1]; unfold weight at hwx hwy ⊢
          field_simp [hwx, hwy]
        have hmono_b : (∫ x in y..b, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3)) ≤
            ∫ x in y..1, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3) := by
          have hc : ContinuousOn (fun x => (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3))
              (Icc y 1) :=
            ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ =>
              Or.inr (by nlinarith)).mul
              (continuousOn_const.sub (((continuousOn_id.sub continuousOn_const).pow
                2).div_const 3))
          rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hc.mono (Icc_subset_Icc_right hb.2.le)).intervalIntegrable_of_Icc hy.2)
            ((hc.mono (Icc_subset_Icc_left hy.2)).intervalIntegrable_of_Icc hb.2.le)]
          have hrem : 0 ≤ ∫ x in b..1, (1 - x) ^ (r ^ 2 - 1) * (1 - (x - y) ^ 2 / 3) :=
            intervalIntegral.integral_nonneg (μ := volume) hb.2.le fun x hx =>
              mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
                (by
                  have h1 : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2, hb.2],
                    by linarith [hx.2, hy.1, hb.2]⟩
                  have h2 : (x - y) ^ 2 ≤ 1 := by
                    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
                  linarith)
          linarith
        rw [hsimp]
        refine (mul_le_mul_of_nonneg_left hmono_b (inv_nonneg.mpr (weight_nonneg (by
          linarith [hyp] : y ≤ 1)))).trans
          (le_of_eq ?_)
        rw [hinner_1 y ⟨hy.1, lt_of_le_of_lt hy.2 hb.2⟩]
        unfold weight
        have h1 : ((1 - y) ^ (r ^ 2 - 1))⁻¹ * (1 - y) ^ (r ^ 2) = 1 - y := by
          rw [← Real.rpow_neg hyp.le, ← Real.rpow_add hyp,
              show -(r ^ 2 - 1) + r ^ 2 = 1 by ring, Real.rpow_one]
        have h3 : ((1 - y) ^ (r ^ 2 - 1))⁻¹ * (1 - y) ^ (r ^ 2 + 2) = (1 - y) ^ 3 := by
          rw [← Real.rpow_neg hyp.le, ← Real.rpow_add hyp,
              show -(r ^ 2 - 1) + (r ^ 2 + 2) = ((3 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
        calc ((1 - y) ^ (r ^ 2 - 1))⁻¹ * ((1 - y) ^ (r ^ 2) / r ^ 2 -
              2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2)) * (1 - y) ^ (r ^ 2 + 2))
            = (((1 - y) ^ (r ^ 2 - 1))⁻¹ * (1 - y) ^ (r ^ 2)) / r ^ 2 -
              2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2)) *
                (((1 - y) ^ (r ^ 2 - 1))⁻¹ * (1 - y) ^ (r ^ 2 + 2)) := by ring
          _ = _ := by rw [h1, h3]
      let rhs : ℝ → ℝ := fun y =>
        (1 - y) / r ^ 2 - (2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2))) * (1 - y) ^ 3
      have hrhs_nn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ rhs y := fun y hy => by
        dsimp [rhs]
        have h1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
        have h2 : (1 - y) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        have h3 : 2 / (3 * (r ^ 2 + 1) * (r ^ 2 + 2)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have heq : (1 - y) / r ^ 2 -
            2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2)) * (1 - y) ^ 3 =
            ((1 - y) / r ^ 2) * (1 - (2 / (3 * (r ^ 2 + 1) * (r ^ 2 + 2))) * (1 - y) ^ 2) := by
          field_simp [(show r ^ 2 ≠ 0 by positivity), (show r ^ 2 + 1 ≠ 0 by positivity),
            (show r ^ 2 + 2 ≠ 0 by positivity)]
        rw [heq]; exact mul_nonneg (by positivity) (by nlinarith)
      have hrhs_c : Continuous rhs :=
        ((continuous_const.sub continuous_id).div_const _).sub
          (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
      have hi_ly : IntervalIntegrable (fun y => ∫ x in y..b, Ψ (x, y)) volume 0 b := by
        let ψl : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator Ψ
        have hψi : IntegrableOn ψl (Ioc 0 b ×ˢ Ioc 0 b) :=
          ((hΨc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).indicator
            (isClosed_le continuous_snd continuous_fst).measurableSet
        refine (intervalIntegrable_prod_right hb.1.le hb.1.le
          (f := fun x y => ψl (x, y)) hψi).congr fun y hy => ?_
        rw [uIoc_of_le hb.1.le] at hy
        rw [intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_of_le hy.2,
            ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ y by rw [ae_iff]; simp] with x hxy
        by_cases hx : x ∈ Ioc (0 : ℝ) b
        · by_cases hyx : y ≤ x
          · have hx2 : x ∈ Ioc y b := ⟨lt_of_le_of_ne hyx hxy.symm, hx.2⟩
            have hmem : (x, y) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hyx
            rw [indicator_of_mem hx, indicator_of_mem hx2]; dsimp only [ψl]
            rw [indicator_of_mem hmem]
          · have hx2 : x ∉ Ioc y b := fun h => hyx h.1.le
            have hmem : (x, y) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := hyx
            rw [indicator_of_mem hx, indicator_of_notMem hx2]; dsimp only [ψl]
            rw [indicator_of_notMem hmem]
        · have hx2 : x ∉ Ioc y b := fun h => hx ⟨lt_of_lt_of_le hy.1 h.1.le, h.2⟩
          rw [indicator_of_notMem hx, indicator_of_notMem hx2]
      have hle1 : (∫ y in (0 : ℝ)..b, ∫ x in y..b, Ψ (x, y)) ≤ ∫ y in (0 : ℝ)..1, rhs y := by
        calc (∫ y in (0 : ℝ)..b, ∫ x in y..b, Ψ (x, y))
            ≤ ∫ y in (0 : ℝ)..b, rhs y :=
              intervalIntegral.integral_mono_on (μ := volume) hb.1.le hi_ly
                (hrhs_c.intervalIntegrable 0 b) hpt_y
          _ ≤ ∫ y in (0 : ℝ)..1, rhs y := by
              rw [← intervalIntegral.integral_add_adjacent_intervals
                (hrhs_c.intervalIntegrable 0 b) (hrhs_c.intervalIntegrable b 1)]
              have := intervalIntegral.integral_nonneg (μ := volume) hb.2.le
                fun y hy => hrhs_nn y ⟨hb.1.le.trans hy.1, hy.2⟩
              linarith
      have heval_rhs : (∫ y in (0 : ℝ)..1, rhs y) =
          (1 / (2 * r ^ 2)) - 1 / (6 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2)) := by
        dsimp [rhs]
        have hr1i : IntervalIntegrable (fun y : ℝ => (1 - y) / r ^ 2) volume 0 1 :=
          ((continuous_const.sub continuous_id).div_const _).intervalIntegrable 0 1
        have hr2i : IntervalIntegrable
            (fun y : ℝ => 2 / (3 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2)) * (1 - y) ^ 3)
            volume 0 1 :=
          (continuous_const.mul
            ((continuous_const.sub continuous_id).pow 3)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub hr1i hr2i,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
        have i1 : (∫ y in (0 : ℝ)..1, (1 - y)) = 1 / 2 := by
          have h := integral_one_sub_rpow (s := 1) (by norm_num) zero_le_one le_rfl
          simp only [Real.rpow_one] at h
          exact h.trans (by norm_num)
        have i3 : (∫ y in (0 : ℝ)..1, (1 - y) ^ 3) = 1 / 4 := by
          have h := integral_one_sub_rpow (s := 3) (by norm_num) zero_le_one le_rfl
          have hp3 : ∀ y : ℝ, (1 - y) ^ (3 : ℝ) = (1 - y) ^ 3 := fun y =>
            Real.rpow_natCast (1 - y) 3
          simp only [hp3] at h
          exact h.trans (by norm_num)
        rw [i1, i3]
        field_simp [(show r ^ 2 ≠ 0 by positivity), (show r ^ 2 + 1 ≠ 0 by positivity),
          (show r ^ 2 + 2 ≠ 0 by positivity)]; ring
      rw [heval_rhs] at hle1
      have : 2 * (1 / (2 * r ^ 2) - 1 / (6 * r ^ 2 * (r ^ 2 + 1) * (r ^ 2 + 2))) =
          1 / r ^ 2 * (1 - 1 / (3 * (r ^ 2 + 1) * (r ^ 2 + 2))) := by
        field_simp [(show r ^ 2 ≠ 0 by positivity), (show r ^ 2 + 1 ≠ 0 by positivity),
          (show r ^ 2 + 2 ≠ 0 by positivity)]
        ring
      linarith
    -- Now apply double Cauchy-Schwarz on `[0, b]^2` and pass b → 1⁻!
    let η : ℝ := 1 - 1 / (3 * 101 * 102)
    have hcs_b : ∀ b ∈ Ioo (0 : ℝ) 1,
        (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b,
          weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y) ≤
        (c₁ / r) * Real.sqrt η := by
      intro b hb
      let kxy : ℝ → ℝ → ℝ := fun x y =>
        (weight r (max x y) / (Real.sqrt (weight r x) * Real.sqrt (weight r y))) *
          |Real.sinc (Real.pi * c₁ * (x - y))|
      let ux : ℝ → ℝ := fun x => Real.sqrt (weight r x) * |f x|
      have hux_sq : (∫ x in (0 : ℝ)..b, (ux x) ^ 2) ≤ 1 := by
        rw [← hfn]
        have h1 : (∫ x in (0 : ℝ)..b, (ux x) ^ 2) = ∫ x in (0 : ℝ)..b, weight r x * (f x) ^ 2 :=
          intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le hb.1.le] at hx
            dsimp [ux]; rw [mul_pow, Real.sq_sqrt (weight_nonneg (hx.2.trans hb.2.le)), sq_abs]
        rw [h1]
        have hci : ContinuousOn (fun x => weight r x * (f x) ^ 2) (Icc 0 1) :=
          (continuousOn_weight hr).mul (hfc.pow 2)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hci.mono (Icc_subset_Icc_right hb.2.le)).intervalIntegrable_of_Icc hb.1.le)
          ((hci.mono (Icc_subset_Icc_left hb.1.le)).intervalIntegrable_of_Icc hb.2.le)]
        have hrem_nn : 0 ≤ ∫ x in b..1, weight r x * (f x) ^ 2 :=
          intervalIntegral.integral_nonneg (μ := volume) hb.2.le
            fun x hx => mul_nonneg (weight_nonneg (r := r) hx.2) (sq_nonneg (f x))
        linarith [hrem_nn]
      -- 1D CS via `0 ≤ ∫ (a - t * b)^2`: `2 * t * ∫ a * b ≤ ∫ a^2 + t^2 * ∫ b^2`!
      let τ : ℝ := r / Real.sqrt η
      have hτ_pos : 0 < τ := div_pos (by linarith) (Real.sqrt_pos.mpr (by dsimp [η]; norm_num))
      have hamgm : ∀ x ∈ Icc (0 : ℝ) b, ∀ y ∈ Icc (0 : ℝ) b,
          weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y ≤
            (c₁ / 2) * (τ * (kxy x y) ^ 2 + τ⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2)) := by
        intro x hx y hy
        have hwx : 0 < Real.sqrt (weight r x) :=
          Real.sqrt_pos.mpr (weight_pos (lt_of_le_of_lt hx.2 hb.2))
        have hwy : 0 < Real.sqrt (weight r y) :=
          Real.sqrt_pos.mpr (weight_pos (lt_of_le_of_lt hy.2 hb.2))
        have hprod : kxy x y * (ux x * ux y) =
            weight r (max x y) * |Real.sinc (Real.pi * c₁ * (x - y))| * |f x| * |f y| := by
          dsimp [kxy, ux]; field_simp [hwx.ne', hwy.ne']
        have hsq_nn : 0 ≤ (Real.sqrt τ * kxy x y - (Real.sqrt τ)⁻¹ * (ux x * ux y)) ^ 2 :=
          sq_nonneg _
        have h2ab : kxy x y * (ux x * ux y) ≤
            (1 / 2) * (τ * (kxy x y) ^ 2 + τ⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2)) := by
          have hs2 : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ_pos.le
          have hsi : Real.sqrt τ * (Real.sqrt τ)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hτ_pos).ne'
          have hexp : (Real.sqrt τ * kxy x y - (Real.sqrt τ)⁻¹ * (ux x * ux y)) ^ 2 =
              τ * (kxy x y) ^ 2 + τ⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2) -
                2 * (kxy x y * (ux x * ux y)) := by
            calc _ = (Real.sqrt τ) ^ 2 * (kxy x y) ^ 2 +
                    ((Real.sqrt τ) ^ 2)⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2) -
                    2 * (Real.sqrt τ * (Real.sqrt τ)⁻¹) * (kxy x y * (ux x * ux y)) := by
                  rw [← inv_pow]; ring
              _ = _ := by rw [hs2, hsi]; ring
          linarith
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (weight_nonneg (max_le (hx.2.trans hb.2.le) (hy.2.trans hb.2.le))),
            abs_of_pos hc₁_pos]
        calc _ = c₁ * (kxy x y * (ux x * ux y)) := by rw [hprod]; ring
          _ ≤ c₁ * ((1 / 2) * (τ * (kxy x y) ^ 2 + τ⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2))) :=
              mul_le_mul_of_nonneg_left h2ab hc₁_pos.le
          _ = _ := by ring
      -- Bound ∫_0^b ∫_0^b (kxy x y)^2 ≤ η / r^2!
      have hk2_le : ∀ x ∈ Icc (0 : ℝ) b, ∀ y ∈ Icc (0 : ℝ) b,
          (kxy x y) ^ 2 ≤ ((weight r (max x y)) ^ 2 / (weight r x * weight r y)) *
            (1 - (x - y) ^ 2 / 3) := fun x hx y hy => by
        dsimp [kxy]
        rw [mul_pow, sq_abs, div_pow, mul_pow,
            Real.sq_sqrt (weight_nonneg (hx.2.trans hb.2.le)),
            Real.sq_sqrt (weight_nonneg (hy.2.trans hb.2.le))]
        exact mul_le_mul_of_nonneg_left
          (hsinc_bd x ⟨hx.1, hx.2.trans hb.2.le⟩ y ⟨hy.1, hy.2.trans hb.2.le⟩)
          (div_nonneg (sq_nonneg _) (mul_nonneg (weight_nonneg (hx.2.trans hb.2.le))
            (weight_nonneg (hy.2.trans hb.2.le))))
      have hη_ge : 1 - 1 / (3 * (r ^ 2 + 1) * (r ^ 2 + 2)) ≤ η := by
        dsimp [η]; refine sub_le_sub_left ?_ 1
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : r ^ 2 ≤ 100 := by nlinarith
        nlinarith
      have hbig : ∀ x ∈ Icc (0 : ℝ) b, ∀ y ∈ Icc (0 : ℝ) b,
          weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y ≤
            (c₁ / 2) * (τ * (((weight r (max x y)) ^ 2 / (weight r x * weight r y)) *
              (1 - (x - y) ^ 2 / 3)) + τ⁻¹ * ((ux x) ^ 2 * (ux y) ^ 2)) :=
        fun x hx y hy => (hamgm x hx y hy).trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left (hk2_le x hx y hy) hτ_pos.le) _)
          (by positivity))
      -- Integrate `hbig` over `y ∈ [0, b]` then `x ∈ [0, b]` (all continuous on `[0, b]^2`!)
      let Lf : ℝ × ℝ → ℝ := fun p =>
        weight r (max p.1 p.2) * c₁ * Real.sinc (Real.pi * c₁ * (p.1 - p.2)) * f p.1 * f p.2
      let R1 : ℝ × ℝ → ℝ := fun p =>
        ((weight r (max p.1 p.2)) ^ 2 / (weight r p.1 * weight r p.2)) * (1 - (p.1 - p.2) ^ 2 / 3)
      have hLc : ContinuousOn Lf (Icc 0 b ×ˢ Icc 0 b) :=
        (((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
          fun _ h => ⟨le_max_of_le_left h.1.1, max_le (h.1.2.trans hb.2.le)
            (h.2.2.trans hb.2.le)⟩).mul continuousOn_const).mul
          (Real.continuous_sinc.comp (continuous_const.mul
            (continuous_fst.sub continuous_snd))).continuousOn).mul
          (hfc.comp continuous_fst.continuousOn fun _ h => ⟨h.1.1, h.1.2.trans hb.2.le⟩)).mul
          (hfc.comp continuous_snd.continuousOn fun _ h => ⟨h.2.1, h.2.2.trans hb.2.le⟩)
      have hR1c : ContinuousOn R1 (Icc 0 b ×ˢ Icc 0 b) :=
        (((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
          fun _ h => ⟨le_max_of_le_left h.1.1, max_le (h.1.2.trans hb.2.le)
            (h.2.2.trans hb.2.le)⟩).pow 2).div
          (((continuousOn_weight hr).comp continuous_fst.continuousOn
            fun _ h => ⟨h.1.1, h.1.2.trans hb.2.le⟩).mul
            ((continuousOn_weight hr).comp continuous_snd.continuousOn
              fun _ h => ⟨h.2.1, h.2.2.trans hb.2.le⟩))
          fun p hp => (mul_pos (weight_pos (lt_of_le_of_lt hp.1.2 hb.2))
            (weight_pos (lt_of_le_of_lt hp.2.2 hb.2))).ne')).mul
          (continuousOn_const.sub (((continuous_fst.sub continuous_snd).pow 2).div_const
            3).continuousOn)
      have huxc : ContinuousOn (fun x => (ux x) ^ 2) (Icc 0 b) :=
        (((Real.continuous_sqrt.comp_continuousOn (continuousOn_weight hr)).mul hfc.abs).pow 2).mono
          (Icc_subset_Icc_right hb.2.le)
      have hint_2d : ∀ (G : ℝ × ℝ → ℝ), ContinuousOn G (Icc 0 b ×ˢ Icc 0 b) →
          IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..b, G (x, y)) volume 0 b := fun G hGc => by
        exact intervalIntegrable_prod_left hb.1.le hb.1.le
          ((hGc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      have hstep : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Lf (x, y)) ≤
          (c₁ / 2) * (τ * (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, R1 (x, y)) +
            τ⁻¹ * (∫ x in (0 : ℝ)..b, (ux x) ^ 2) ^ 2) := by
        have hle := intervalIntegral.integral_mono_on (μ := volume) hb.1.le (hint_2d Lf hLc)
          ((((hint_2d R1 hR1c).const_mul τ).add
            (((huxc.intervalIntegrable_of_Icc hb.1.le).mul_const
              (∫ y in (0 : ℝ)..b, (ux y) ^ 2)).const_mul τ⁻¹)).const_mul (c₁ / 2))
          fun x hx => by
            rw [← intervalIntegral.integral_const_mul (ux x ^ 2),
                ← intervalIntegral.integral_const_mul τ,
                ← intervalIntegral.integral_const_mul τ⁻¹,
                ← intervalIntegral.integral_add
                  (f := fun y => τ * R1 (x, y))
                  (g := fun y => τ⁻¹ * (ux x ^ 2 * ux y ^ 2))
                  (((hR1c.comp ((continuous_const.prodMk continuous_id)).continuousOn
                    fun y hy => ⟨hx, hy⟩).intervalIntegrable_of_Icc hb.1.le).const_mul τ)
                  (((huxc.intervalIntegrable_of_Icc hb.1.le).const_mul (ux x ^ 2)).const_mul τ⁻¹),
                ← intervalIntegral.integral_const_mul (c₁ / 2)]
            exact intervalIntegral.integral_mono_on (μ := volume) hb.1.le
              ((hLc.comp (continuous_const.prodMk continuous_id).continuousOn
                fun y hy => ⟨hx, hy⟩).intervalIntegrable_of_Icc hb.1.le)
              ((((hR1c.comp (continuous_const.prodMk continuous_id).continuousOn
                fun y hy => ⟨hx, hy⟩).intervalIntegrable_of_Icc hb.1.le).const_mul τ).add
                (((huxc.intervalIntegrable_of_Icc hb.1.le).const_mul _).const_mul τ⁻¹)
                  |>.const_mul _)
              fun y hy => hbig x hx y hy
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add ((hint_2d R1 hR1c).const_mul τ)
              (((huxc.intervalIntegrable_of_Icc hb.1.le).mul_const _).const_mul τ⁻¹),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_mul_const, ← sq] at hle
        exact hle
      have hR1_le : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, R1 (x, y)) ≤ η / r ^ 2 :=
        (hhs_eval b hb).trans
          (by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hη_ge (sq_nonneg r))
      have hu4_le : (∫ x in (0 : ℝ)..b, (ux x) ^ 2) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..b, (ux x) ^ 2 :=
          intervalIntegral.integral_nonneg (μ := volume) hb.1.le fun _ _ => sq_nonneg _
        nlinarith
      refine hstep.trans ?_
      have h1 : τ * (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, R1 (x, y)) ≤ τ * (η / r ^ 2) :=
        mul_le_mul_of_nonneg_left hR1_le hτ_pos.le
      have h2 : τ⁻¹ * (∫ x in (0 : ℝ)..b, (ux x) ^ 2) ^ 2 ≤ τ⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr hτ_pos.le) hu4_le
      have hsimp : (c₁ / 2) * (τ * (η / r ^ 2) + τ⁻¹) = (c₁ / r) * Real.sqrt η := by
        have hηp : 0 < Real.sqrt η := Real.sqrt_pos.mpr (by dsimp [η]; norm_num)
        have hrp : 0 < r := by linarith
        have hs2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt (by dsimp [η]; norm_num)
        dsimp [τ]; rw [inv_div]
        field_simp [hηp.ne', hrp.ne']
        rw [hs2]; ring
      calc _ ≤ (c₁ / 2) * (τ * (η / r ^ 2) + τ⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (c₁ / r) * Real.sqrt η := hsimp
    -- Pass b → 1⁻!
    have hlim : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        weight r (max x y) * c₁ * Real.sinc (Real.pi * c₁ * (x - y)) * f x * f y) ≤
        (c₁ / r) * Real.sqrt η := by
      let Φ : ℝ × ℝ → ℝ := fun p =>
        weight r (max p.1 p.2) * c₁ * Real.sinc (Real.pi * c₁ * (p.1 - p.2)) * f p.1 * f p.2
      have hΦc : ContinuousOn Φ (Icc 0 1 ×ˢ Icc 0 1) :=
        (((((continuousOn_weight hr).comp (continuous_fst.max continuous_snd).continuousOn
          fun _ h => ⟨le_max_of_le_left h.1.1, max_le h.1.2 h.2.2⟩).mul continuousOn_const).mul
          (Real.continuous_sinc.comp (continuous_const.mul
            (continuous_fst.sub continuous_snd))).continuousOn).mul
          (hfc.comp continuous_fst.continuousOn fun _ h => h.1)).mul
          (hfc.comp continuous_snd.continuousOn fun _ h => h.2)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hΦc
      let B' : ℝ := max B 0 + 1
      have htend : Tendsto (fun b : ℝ => ∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, Φ (x, y))
          (nhdsWithin 1 (Ioo 0 1)) (nhds (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ (x, y))) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        refine ⟨ε / (3 * B'), by positivity, fun b hb hbd => ?_⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb.2)] at hbd
        have hBbd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |Φ (x, y)| ≤ B' := fun x hx y hy =>
          (by simpa using hB (x, y) ⟨hx, hy⟩ : |Φ (x, y)| ≤ B).trans
            (by dsimp [B']; linarith [le_max_left B 0])
        have hiy : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
            IntervalIntegrable (fun y => Φ (x, y)) volume p q := fun x hx p hp q hq =>
          (hΦc.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy => ⟨hx, uIcc_subset_Icc hp hq hy⟩).intervalIntegrable
        have hix : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc (0 : ℝ) 1,
            IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..d, Φ (x, y)) volume p q := by
          intro p hp q hq d hd
          have h1 : IntegrableOn Φ (uIoc p q ×ˢ Ioc 0 d) :=
            (hΦc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hp hq))
                (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hd.2)))
          rw [intervalIntegrable_iff]
          have h1' : Integrable (fun z : ℝ × ℝ => Φ (z.1, z.2))
              ((volume.restrict (uIoc p q)).prod (volume.restrict (Ioc 0 d))) := by
            rwa [Measure.prod_restrict]
          exact h1'.integral_prod_left.congr
            (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hd.1).symm)
        have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
        have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        rw [Real.dist_eq, abs_sub_comm,
            ← intervalIntegral.integral_add_adjacent_intervals (hix 0 h0I b hbI 1 h1I)
              (hix b hbI 1 h1I 1 h1I), add_sub_right_comm,
            ← intervalIntegral.integral_sub (hix 0 h0I b hbI 1 h1I) (hix 0 h0I b hbI b hbI)]
        have hB'p : 0 < B' := by dsimp [B']; positivity
        have hd1 : |∫ x in (0 : ℝ)..b,
            ((∫ y in (0 : ℝ)..1, Φ (x, y)) - ∫ y in (0 : ℝ)..b, Φ (x, y))| ≤ B' * (1 - b) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B' * (1 - b))
            fun x hx => ?_).trans
            (by rw [sub_zero, abs_of_pos hb.1]
                exact mul_le_of_le_one_right
                  (mul_nonneg hB'p.le (sub_nonneg.mpr hb.2.le)) hb.2.le)
          rw [uIoc_of_le hb.1.le] at hx
          have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hb.2.le⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals (hiy x hxI 0 h0I b hbI)
            (hiy x hxI b hbI 1 h1I), add_sub_cancel_left]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B') fun y hy => ?_).trans
            (by rw [abs_of_pos (sub_pos.mpr hb.2)])
          rw [uIoc_of_le hb.2.le] at hy
          exact hBbd x hxI y ⟨hb.1.le.trans hy.1.le, hy.2⟩
        have hd2 : |∫ x in b..1, ∫ y in (0 : ℝ)..1, Φ (x, y)| ≤ B' * (1 - b) := by
          rw [← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B') fun x hx => ?_).trans
            (by rw [abs_of_pos (sub_pos.mpr hb.2)])
          rw [uIoc_of_le hb.2.le] at hx
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B')
            fun y hy => ?_).trans_eq (by rw [sub_zero, abs_of_pos one_pos, mul_one])
          rw [uIoc_of_le zero_le_one] at hy
          exact hBbd x ⟨hb.1.le.trans hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩
        have hlt : 2 * (B' * (1 - b)) < ε := calc
          2 * (B' * (1 - b)) < 2 * (B' * (ε / (3 * B'))) := by nlinarith
          _ = 2 * ε / 3 := by field_simp [hB'p.ne']
          _ < ε := by linarith
        exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
      have hnb : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := by
        have : nhdsWithin (1 : ℝ) (Ioo 0 1) = nhdsWithin 1 (Iio 1) :=
          nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds one_pos) (by ext x; simp [and_comm])
        rw [this]; exact nhdsLT_neBot 1
      exact le_of_tendsto (hx := hnb) htend (Filter.mem_of_superset self_mem_nhdsWithin hcs_b)
    have hsc_le : c₁ + r * ((c₁ / r) * Real.sqrt η) ≤ 1 := by
      have hrp : r ≠ 0 := by linarith
      have : r * ((c₁ / r) * Real.sqrt η) = c₁ * Real.sqrt η := by field_simp [hrp]
      rw [this]
      have hsqrt_lt : Real.sqrt η < 1 - 1 / 100000 := by
        rw [Real.sqrt_lt' (by norm_num)]; dsimp [η]; norm_num
      have hmul : c₁ * Real.sqrt η < c₁ * (1 - 1 / 100000) :=
        mul_lt_mul_of_pos_left hsqrt_lt hc₁_pos
      have hval : c₁ + c₁ * (1 - 1 / 100000) ≤ 1 := by dsimp [c₁]; norm_num
      exact (add_le_add_right hmul.le c₁).trans hval
    have hrm := mul_le_mul_of_nonneg_left hlim (by linarith : 0 ≤ r)
    exact not_lt_of_ge ((add_le_add_right hrm c₁).trans hsc_le) hsc

lemma lowerBounds_trialParameters : (1 / 2 + 1 / 500000 : ℝ) ∈ lowerBounds trialParameters := by
  intro c hc
  rw [mem_trialParameters_iff] at hc
  by_contra hlt
  have hle : c ≤ 1 / 2 + 1 / 500000 := le_of_not_ge hlt
  rcases hc.2 with ⟨r, f, hf, hsc⟩
  have hmono := (score_sub_bounds hf.1 hle hf.2.1).1
  exact not_feasible_half_plus ⟨r, f, hf, by linarith⟩

/-! ### Section 5: Threshold `c₀`, PSD-compactness extremizer `(r₀, f₀)`, and Fredholm equation -/

noncomputable def c₀ : ℝ := sInf trialParameters

lemma isGLB_c₀ : IsGLB trialParameters c₀ :=
  isGLB_csInf
    (let ⟨c, hc, _⟩ := exists_trialParameter_lt; ⟨c, hc⟩)
    ⟨1 / 2 + 1 / 500000, lowerBounds_trialParameters⟩

lemma c₀_ge : (1 / 2 + 1 / 500000 : ℝ) ≤ c₀ :=
  isGLB_c₀.2 lowerBounds_trialParameters

lemma half_lt_c₀ : (1 / 2 : ℝ) < c₀ := by linarith [c₀_ge]

lemma c₀_pos : 0 < c₀ := by linarith [half_lt_c₀]

lemma c₀_lt : c₀ < 10309527 / 20000000 := by
  rcases exists_trialParameter_lt with ⟨c, hc, hlt⟩
  exact (isGLB_c₀.1 hc).trans_lt hlt

lemma c₀_le_52 : c₀ ≤ 52 / 100 := by linarith [c₀_lt]

lemma one_sub_c₀_pos : 0 < 1 - c₀ := by linarith [c₀_lt]

lemma not_feasible_c₀ : ¬ Feasible c₀ := by
  rintro ⟨r, f, hf, hsc⟩
  have hr : 1 ≤ r := hf.1
  have hfc : ContinuousOn f (Icc 0 1) := hf.2.1
  have hfn : (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) = 1 := hf.2.2.2.2
  have hgap : 0 < score c₀ r f - 1 := sub_pos.mpr hsc
  have hr1 : 0 < 1 + r := by linarith
  let δ : ℝ := min (c₀ / 2) ((score c₀ r f - 1) / (2 * (1 + r)))
  have hδ_pos : 0 < δ := lt_min (half_pos c₀_pos) (div_pos hgap (by positivity))
  have hδ_le1 : δ ≤ c₀ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (score c₀ r f - 1) / (2 * (1 + r)) := min_le_right _ _
  let c' : ℝ := c₀ - δ
  have hc'_pos : 0 < c' := by dsimp [c']; linarith [c₀_pos]
  have hc'_le : c' ≤ c₀ := by dsimp [c']; linarith
  have hup := (score_sub_bounds hr hc'_le hfc).2
  rw [hfn, mul_one, show c₀ - c' = δ by dsimp [c']; ring] at hup
  have hδr : δ * (1 + r) ≤ (score c₀ r f - 1) / 2 := by
    have := mul_le_mul_of_nonneg_right hδ_le2 hr1.le
    have hne : (1 + r) ≠ 0 := hr1.ne'
    calc δ * (1 + r) ≤ (score c₀ r f - 1) / (2 * (1 + r)) * (1 + r) := this
      _ = (score c₀ r f - 1) / 2 := by field_simp [hne]
  have hsc' : 1 < score c' r f := by linarith
  have hmem : c' ∈ trialParameters := (mem_trialParameters_iff c').mpr ⟨hc'_pos, r, f, hf, hsc'⟩
  have hle : c₀ ≤ c' := isGLB_c₀.1 hmem
  dsimp [c'] at hle
  linarith

lemma feasible_of_c₀_lt {c : ℝ} (hc : c₀ < c) : Feasible c := by
  have hnot : c ∉ lowerBounds trialParameters := fun hlb => not_le.mpr hc (isGLB_c₀.2 hlb)
  simp only [lowerBounds, Set.mem_ofPred_eq, not_forall] at hnot
  rcases hnot with ⟨c', hc', hlt⟩
  replace hlt : c' < c := lt_of_not_ge hlt
  rcases (mem_trialParameters_iff c').mp hc' with ⟨_, r, f, hf, hsc'⟩
  refine ⟨r, f, hf, ?_⟩
  have hlo := (score_sub_bounds hf.1 hlt.le hf.2.1).1
  linarith

lemma sinc_neg (u : ℝ) : Real.sinc (-u) = Real.sinc u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr hu), Real.sinc_of_ne_zero hu,
        Real.sin_neg, neg_div_neg_eq]

lemma sinc_eq_integral_cos (u : ℝ) :
    Real.sinc u = ∫ t in (0 : ℝ)..1, Real.cos (u * t) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [Real.sinc_of_ne_zero hu]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.sin (u * s) / u) (Real.cos (u * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => u * s) u t := by
        simpa using (hasDerivAt_id' t).const_mul u
      have h2 := (Real.hasDerivAt_sin (u * t)).comp t h1
      refine (h2.div_const u).congr_deriv ?_
      field_simp [hu]
    have hi : IntervalIntegrable (fun t : ℝ => Real.cos (u * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp

lemma abs_sinc_sub_le (a b : ℝ) : |Real.sinc a - Real.sinc b| ≤ |a - b| := by
  rw [sinc_eq_integral_cos a, sinc_eq_integral_cos b]
  have ha : IntervalIntegrable (fun t : ℝ => Real.cos (a * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hb : IntervalIntegrable (fun t : ℝ => Real.cos (b * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub ha hb]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hdiff : IntervalIntegrable
      (fun t : ℝ => |Real.cos (a * t) - Real.cos (b * t)|) volume 0 1 :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).abs.intervalIntegrable 0 1
  calc (∫ t in (0 : ℝ)..1, |Real.cos (a * t) - Real.cos (b * t)|)
      ≤ ∫ _t in (0 : ℝ)..1, |a - b| :=
        intervalIntegral.integral_mono_on (μ := volume) zero_le_one hdiff
          intervalIntegrable_const fun t ht => by
            refine (Real.abs_cos_sub_cos_le (a * t) (b * t)).trans ?_
            rw [show a * t - b * t = (a - b) * t by ring, abs_mul, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_right (abs_nonneg _) ht.2
    _ = |a - b| := by simp

lemma one_sub_rpow_le {s α : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hα : 0 ≤ α) :
    1 - s ^ α ≤ max 1 α * (1 - s) := by
  by_cases h1 : α ≤ 1
  · have hge : s ≤ s ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs0 hs1 h1
    calc 1 - s ^ α ≤ 1 * (1 - s) := by linarith
      _ ≤ max 1 α * (1 - s) := mul_le_mul_of_nonneg_right (le_max_left 1 α) (by linarith)
  · replace h1 : 1 < α := lt_of_not_ge h1
    have hd : ∀ t ∈ Icc s 1, HasDerivAt (fun u : ℝ => u ^ α) (α * t ^ (α - 1)) t := fun t ht =>
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hs0 ht.1).ne')
    have hdb : ∀ t ∈ Icc s 1, ‖α * t ^ (α - 1)‖ ≤ α := fun t ht => by
      have htp : 0 < t := lt_of_lt_of_le hs0 ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα (Real.rpow_nonneg htp.le _))]
      exact mul_le_of_le_one_right hα (Real.rpow_le_one htp.le ht.2 (by linarith))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hdb (convex_Icc s 1)
      (left_mem_Icc.mpr hs1) (right_mem_Icc.mpr hs1)
    rw [Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs1)] at hmvt
    have hle : 1 - s ^ α ≤ α * (1 - s) := (le_abs_self _).trans hmvt
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right 1 α) (by linarith))

lemma integral_mul_le_sqrt {a b : ℝ → ℝ}
    (ha2 : IntervalIntegrable (fun y => (a y) ^ 2) volume 0 1)
    (hb2 : IntervalIntegrable (fun y => (b y) ^ 2) volume 0 1)
    (hab : IntervalIntegrable (fun y => |a y * b y|) volume 0 1) :
    (∫ y in (0 : ℝ)..1, |a y * b y|) ≤
      Real.sqrt (∫ y in (0 : ℝ)..1, (a y) ^ 2) *
        Real.sqrt (∫ y in (0 : ℝ)..1, (b y) ^ 2) := by
  set A := ∫ y in (0 : ℝ)..1, (a y) ^ 2
  set B := ∫ y in (0 : ℝ)..1, (b y) ^ 2
  set I := ∫ y in (0 : ℝ)..1, |a y * b y|
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun _ _ => sq_nonneg _
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun _ _ => abs_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → 2 * I ≤ t * A + t⁻¹ * B := fun t ht => by
    have h1 : 2 * I = ∫ y in (0 : ℝ)..1, 2 * |a y * b y| :=
      (intervalIntegral.integral_const_mul 2 _).symm
    have h2 : t * A + t⁻¹ * B = ∫ y in (0 : ℝ)..1, (t * (a y) ^ 2 + t⁻¹ * (b y) ^ 2) := by
      rw [intervalIntegral.integral_add (ha2.const_mul t) (hb2.const_mul t⁻¹),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h1, h2]
    refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hab.const_mul 2)
      ((ha2.const_mul t).add (hb2.const_mul t⁻¹)) fun y _ => ?_
    have hsq : 0 ≤ (Real.sqrt t * |a y| - (Real.sqrt t)⁻¹ * |b y|) ^ 2 := sq_nonneg _
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hexp : (Real.sqrt t * |a y| - (Real.sqrt t)⁻¹ * |b y|) ^ 2 =
        t * (a y) ^ 2 + t⁻¹ * (b y) ^ 2 - 2 * |a y * b y| := by
      have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hsi2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hs2]
      have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst
      rw [abs_mul]
      calc (Real.sqrt t * |a y| - (Real.sqrt t)⁻¹ * |b y|) ^ 2
          = Real.sqrt t ^ 2 * |a y| ^ 2 + (Real.sqrt t)⁻¹ ^ 2 * |b y| ^ 2 -
              2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (|a y| * |b y|) := by ring
        _ = t * (a y) ^ 2 + t⁻¹ * (b y) ^ 2 - 2 * (|a y| * |b y|) := by
              rw [hs2, hsi2, hmul, sq_abs, sq_abs]; ring
    linarith
  have hle_eps : ∀ ε : ℝ, 0 < ε → I ≤ Real.sqrt (A + ε) * Real.sqrt (B + ε) := fun ε hε => by
    have hAp : 0 < A + ε := by linarith
    have hBp : 0 < B + ε := by linarith
    let t : ℝ := Real.sqrt (B + ε) / Real.sqrt (A + ε)
    have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hBp) (Real.sqrt_pos.mpr hAp)
    have hq := hquad t ht
    have h1 : t * A ≤ t * (A + ε) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h2 : t⁻¹ * B ≤ t⁻¹ * (B + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr ht).le
    have he1 : t * (A + ε) = Real.sqrt (A + ε) * Real.sqrt (B + ε) := by
      dsimp [t]
      have hne : Real.sqrt (A + ε) ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
      have hs : Real.sqrt (A + ε) * Real.sqrt (A + ε) = A + ε := Real.mul_self_sqrt hAp.le
      calc Real.sqrt (B + ε) / Real.sqrt (A + ε) * (A + ε)
          = Real.sqrt (B + ε) / Real.sqrt (A + ε) *
              (Real.sqrt (A + ε) * Real.sqrt (A + ε)) := by rw [hs]
        _ = Real.sqrt (A + ε) * Real.sqrt (B + ε) := by field_simp [hne]
    have he2 : t⁻¹ * (B + ε) = Real.sqrt (A + ε) * Real.sqrt (B + ε) := by
      dsimp [t]; rw [inv_div]
      have hne : Real.sqrt (B + ε) ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
      have hs : Real.sqrt (B + ε) * Real.sqrt (B + ε) = B + ε := Real.mul_self_sqrt hBp.le
      calc Real.sqrt (A + ε) / Real.sqrt (B + ε) * (B + ε)
          = Real.sqrt (A + ε) / Real.sqrt (B + ε) *
              (Real.sqrt (B + ε) * Real.sqrt (B + ε)) := by rw [hs]
        _ = Real.sqrt (A + ε) * Real.sqrt (B + ε) := by field_simp [hne]
    linarith
  have htend : Tendsto (fun ε : ℝ => Real.sqrt (A + ε) * Real.sqrt (B + ε))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt A * Real.sqrt B)) := by
    have hca : Continuous (fun ε : ℝ => Real.sqrt (A + ε) * Real.sqrt (B + ε)) :=
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    simpa using (hca.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (hx := nhdsGT_neBot (0 : ℝ)) htend
    (Filter.mem_of_superset self_mem_nhdsWithin hle_eps)

/-- Symmetric normalized Fredholm kernel on `[0, 1) × [0, 1)` at the threshold `c₀`. -/
noncomputable def normKer (r x y : ℝ) : ℝ :=
  if x < 1 ∧ y < 1 then
    r * c₀ * ((1 - max x y) / (1 - min x y)) ^ ((r ^ 2 - 1) / 2) *
      Real.sinc (Real.pi * c₀ * (x - y))
  else 0

lemma normKer_symm (r x y : ℝ) : normKer r x y = normKer r y x := by
  unfold normKer
  by_cases h : x < 1 ∧ y < 1
  · have h' : y < 1 ∧ x < 1 := ⟨h.2, h.1⟩
    rw [if_pos h, if_pos h', max_comm, min_comm,
        show Real.pi * c₀ * (y - x) = -(Real.pi * c₀ * (x - y)) by ring, sinc_neg]
  · have h' : ¬ (y < 1 ∧ x < 1) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
    rw [if_neg h, if_neg h']

lemma abs_normKer_le {r : ℝ} (hr : 1 ≤ r) (x y : ℝ) : |normKer r x y| ≤ r * c₀ := by
  have hrc : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
  unfold normKer
  split_ifs with h
  · have hmin : 0 < 1 - min x y := sub_pos.mpr (min_lt_iff.mpr (Or.inl h.1))
    have hmax : 0 < 1 - max x y := sub_pos.mpr (max_lt h.1 h.2)
    have hrat0 : 0 ≤ (1 - max x y) / (1 - min x y) := div_nonneg hmax.le hmin.le
    have hrat1 : (1 - max x y) / (1 - min x y) ≤ 1 :=
      (div_le_one hmin).mpr (sub_le_sub_left (min_le_max) 1)
    have hα : 0 ≤ (r ^ 2 - 1) / 2 := by nlinarith
    have hrp : ((1 - max x y) / (1 - min x y)) ^ ((r ^ 2 - 1) / 2) ≤ 1 :=
      Real.rpow_le_one hrat0 hrat1 hα
    rw [abs_mul, abs_mul, abs_of_nonneg hrc, abs_of_nonneg (Real.rpow_nonneg hrat0 _)]
    calc r * c₀ * ((1 - max x y) / (1 - min x y)) ^ ((r ^ 2 - 1) / 2) *
          |Real.sinc (Real.pi * c₀ * (x - y))|
        ≤ r * c₀ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp hrc) (Real.abs_sinc_le_one _)
            (abs_nonneg _) (mul_nonneg hrc zero_le_one)
      _ = r * c₀ := by ring
  · simpa using hrc

lemma abs_normKer_le_six {r : ℝ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10) (x y : ℝ) :
    |normKer r x y| ≤ 6 :=
  (abs_normKer_le hr1 x y).trans (by nlinarith [c₀_le_52, c₀_pos])

lemma measurable_normKer (r : ℝ) : Measurable (fun p : ℝ × ℝ => normKer r p.1 p.2) := by
  unfold normKer
  refine Measurable.ite
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet ?_ measurable_const
  exact ((measurable_const.mul
    (((measurable_const.sub (measurable_fst.max measurable_snd)).div
      (measurable_const.sub (measurable_fst.min measurable_snd))).pow_const _)).mul
    (Real.continuous_sinc.measurable.comp
      (measurable_const.mul (measurable_fst.sub measurable_snd))))

lemma continuousOn_normKer {r : ℝ} (hr : 1 ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => normKer r p.1 p.2) (Iio 1 ×ˢ Iio 1) := by
  have hα : 0 ≤ (r ^ 2 - 1) / 2 := by nlinarith
  have hinner : ContinuousOn (fun p : ℝ × ℝ =>
      r * c₀ * ((1 - max p.1 p.2) / (1 - min p.1 p.2)) ^ ((r ^ 2 - 1) / 2) *
        Real.sinc (Real.pi * c₀ * (p.1 - p.2))) (Iio 1 ×ˢ Iio 1) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ => 1 - max p.1 p.2) (Iio 1 ×ˢ Iio 1) :=
      (continuous_const.sub (continuous_fst.max continuous_snd)).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ => 1 - min p.1 p.2) (Iio 1 ×ˢ Iio 1) :=
      (continuous_const.sub (continuous_fst.min continuous_snd)).continuousOn
    have hdiv : ContinuousOn
        (fun p : ℝ × ℝ => (1 - max p.1 p.2) / (1 - min p.1 p.2)) (Iio 1 ×ˢ Iio 1) :=
      hnum.div hden fun p hp => (sub_pos.mpr (min_lt_iff.mpr (Or.inl hp.1))).ne'
    exact (continuousOn_const.mul (hdiv.rpow_const fun _ _ => Or.inr hα)).mul
      (Real.continuous_sinc.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).continuousOn
  exact hinner.congr fun p hp => if_pos ⟨hp.1, hp.2⟩

lemma sqrt_weight_mul_normKer {r x y : ℝ} (hx : x < 1) (hy : y < 1) :
    Real.sqrt (weight r x) * Real.sqrt (weight r y) * normKer r x y =
      r * (weight r (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y))) := by
  have hxp : 0 < 1 - x := sub_pos.mpr hx
  have hyp : 0 < 1 - y := sub_pos.mpr hy
  have hmin : 0 < 1 - min x y := sub_pos.mpr (min_lt_iff.mpr (Or.inl hx))
  have hmax : 0 < 1 - max x y := sub_pos.mpr (max_lt hx hy)
  have hsw : ∀ z : ℝ, 0 < 1 - z → Real.sqrt (weight r z) = (1 - z) ^ ((r ^ 2 - 1) / 2) :=
    fun z hz => by
      unfold weight; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le]; congr 1; ring
  rw [normKer, if_pos ⟨hx, hy⟩, hsw x hxp, hsw y hyp, Real.div_rpow hmax.le hmin.le]
  have hprod : (1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) *
      ((1 - max x y) ^ ((r ^ 2 - 1) / 2) / (1 - min x y) ^ ((r ^ 2 - 1) / 2)) =
      weight r (max x y) := by
    unfold weight
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy]
      have hne : (1 - x) ^ ((r ^ 2 - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hxp _).ne'
      calc (1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) *
            ((1 - y) ^ ((r ^ 2 - 1) / 2) / (1 - x) ^ ((r ^ 2 - 1) / 2))
          = (1 - y) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) := by field_simp [hne]
        _ = (1 - y) ^ (r ^ 2 - 1) := by rw [← Real.rpow_add hyp]; congr 1; ring
    · rw [max_eq_left hyx, min_eq_right hyx]
      have hne : (1 - y) ^ ((r ^ 2 - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hyp _).ne'
      calc (1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) *
            ((1 - x) ^ ((r ^ 2 - 1) / 2) / (1 - y) ^ ((r ^ 2 - 1) / 2))
          = (1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - x) ^ ((r ^ 2 - 1) / 2) := by field_simp [hne]
        _ = (1 - x) ^ (r ^ 2 - 1) := by rw [← Real.rpow_add hxp]; congr 1; ring
  calc (1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) *
        (r * c₀ * ((1 - max x y) ^ ((r ^ 2 - 1) / 2) / (1 - min x y) ^ ((r ^ 2 - 1) / 2)) *
          Real.sinc (Real.pi * c₀ * (x - y)))
      = r * (((1 - x) ^ ((r ^ 2 - 1) / 2) * (1 - y) ^ ((r ^ 2 - 1) / 2) *
          ((1 - max x y) ^ ((r ^ 2 - 1) / 2) / (1 - min x y) ^ ((r ^ 2 - 1) / 2))) *
          c₀ * Real.sinc (Real.pi * c₀ * (x - y))) := by ring
    _ = r * (weight r (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y))) := by rw [hprod]

/-- Bounded continuous functions on `[0, 1)` (the natural domain for `normOp`). -/
def BddContIco (v : ℝ → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ContinuousOn v (Ico 0 1) ∧ ∀ x ∈ Ico (0 : ℝ) 1, |v x| ≤ B

lemma intervalIntegrable_of_bddContIco {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B) :
    IntervalIntegrable v volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' (integrableOn_const (C := B) (hs := measure_Ioo_lt_top.ne))
    ((hv.2.1.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact hv.2.2 x ⟨hx.1.le, hx.2⟩

lemma bddContIco_sq {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B) :
    BddContIco (fun x => (v x) ^ 2) (B ^ 2) :=
  ⟨sq_nonneg B, hv.2.1.pow 2, fun x hx => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv.2.2 x hx) 2⟩

noncomputable def normOp (r : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, normKer r x y * v y

lemma intervalIntegrable_normKer_mul {r : ℝ} (hr : 1 ≤ r) {v : ℝ → ℝ} {B : ℝ}
    (hv : BddContIco v B) (x : ℝ) :
    IntervalIntegrable (fun y => normKer r x y * v y) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hkm : Measurable (fun y => normKer r x y) :=
    (measurable_normKer r).comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono'
    (integrableOn_const (C := r * c₀ * B) (hs := measure_Ioo_lt_top.ne))
    (hkm.aestronglyMeasurable.mul
      ((hv.2.1.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_normKer_le hr x y) (hv.2.2 y ⟨hy.1.le, hy.2⟩)
    (abs_nonneg _) (mul_nonneg (by linarith) c₀_pos.le)

lemma bddContIco_normOp {r : ℝ} (hr : 1 ≤ r) {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B) :
    BddContIco (normOp r v) (r * c₀ * B) := by
  have hrc : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
  refine ⟨mul_nonneg hrc hv.1, ?_, ?_⟩
  · intro x hx
    rw [ContinuousWithinAt]
    have hvm : AEStronglyMeasurable v (volume.restrict (Ioc 0 1)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (hv.2.1.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
    have hae_lt : ∀ᵐ y : ℝ ∂volume.restrict (Ioc 0 1), y ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [h1] with y hy hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hy⟩
    have heq_op : normOp r v = fun x' => ∫ y in Ioc (0 : ℝ) 1, normKer r x' y * v y :=
      funext fun _ => intervalIntegral.integral_of_le zero_le_one
    rw [heq_op]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun x' y => normKer r x' y * v y) (fun _ => r * c₀ * B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x' =>
        ((measurable_normKer r).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hvm
    · exact Eventually.of_forall fun x' => by
        filter_upwards [hae_lt] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_normKer_le hr x' y) (hv.2.2 y ⟨hy.1.le, hy.2⟩)
          (abs_nonneg _) hrc
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [hae_lt] with y hy
      have hkc : ContinuousAt (fun x' : ℝ => normKer r x' y) x := by
        have h1 : ContinuousAt (fun p : ℝ × ℝ => normKer r p.1 p.2) (x, y) :=
          (continuousOn_normKer hr).continuousAt
            ((isOpen_Iio.prod isOpen_Iio).mem_nhds ⟨hx.2, hy.2⟩)
        have h2 : ContinuousAt (fun x' : ℝ => (x', y)) x :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact ContinuousAt.comp (f := fun x' : ℝ => (x', y))
          (g := fun p : ℝ × ℝ => normKer r p.1 p.2) h1 h2
      exact (hkc.tendsto.mono_left nhdsWithin_le_nhds).mul_const (v y)
  · intro x _
    unfold normOp
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    calc (∫ y in (0 : ℝ)..1, |normKer r x y * v y|)
        ≤ ∫ _y in (0 : ℝ)..1, r * c₀ * B := by
          rw [intervalIntegral.integral_of_le zero_le_one,
              intervalIntegral.integral_of_le zero_le_one]
          refine setIntegral_mono_ae_restrict
            ((intervalIntegrable_normKer_mul hr hv x).abs.1)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          change ∀ᵐ y : ℝ ∂volume.restrict (Ioc 0 1), _ ≤ _
          rw [ae_restrict_iff' measurableSet_Ioc]
          have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [h1] with y hy hmem
          rw [abs_mul]
          exact mul_le_mul (abs_normKer_le hr x y)
            (hv.2.2 y ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hy⟩) (abs_nonneg _) hrc
      _ = r * c₀ * B := by simp

lemma abs_normOp_le_sqrt {r : ℝ} (hr : 1 ≤ r) {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B)
    (x : ℝ) :
    |normOp r v x| ≤ r * c₀ * Real.sqrt (∫ y in (0 : ℝ)..1, (v y) ^ 2) := by
  have hrc : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
  have hkm : Measurable (fun y => normKer r x y) :=
    (measurable_normKer r).comp (measurable_const.prodMk measurable_id)
  have hk2 : IntervalIntegrable (fun y => (normKer r x y) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono'
      (integrableOn_const (C := (r * c₀) ^ 2) (hs := measure_Ioc_lt_top.ne))
      (hkm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_normKer_le hr x y) 2
  have hv2 : IntervalIntegrable (fun y => (v y) ^ 2) volume 0 1 :=
    intervalIntegrable_of_bddContIco (bddContIco_sq hv)
  have hkv : IntervalIntegrable (fun y => |normKer r x y * v y|) volume 0 1 :=
    (intervalIntegrable_normKer_mul hr hv x).abs
  have hcs := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (integral_mul_le_sqrt hk2 hv2 hkv)
  have hk2_le : (∫ y in (0 : ℝ)..1, (normKer r x y) ^ 2) ≤ (r * c₀) ^ 2 := by
    calc (∫ y in (0 : ℝ)..1, (normKer r x y) ^ 2)
        ≤ ∫ _y in (0 : ℝ)..1, (r * c₀) ^ 2 :=
          intervalIntegral.integral_mono_on (μ := volume) zero_le_one hk2
            intervalIntegrable_const fun y _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_normKer_le hr x y) 2
      _ = (r * c₀) ^ 2 := by simp
  have hsq : Real.sqrt (∫ y in (0 : ℝ)..1, (normKer r x y) ^ 2) ≤ r * c₀ :=
    (Real.sqrt_le_sqrt hk2_le).trans (by rw [Real.sqrt_sq hrc])
  exact hcs.trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _))

lemma normOp_inner_symm {r : ℝ} (hr : 1 ≤ r) {u v : ℝ → ℝ} {Bu Bv : ℝ}
    (hu : BddContIco u Bu) (hv : BddContIco v Bv) :
    (∫ x in (0 : ℝ)..1, u x * normOp r v x) =
      ∫ x in (0 : ℝ)..1, normOp r u x * v x := by
  have hrc : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
  have hint : IntegrableOn (fun p : ℝ × ℝ => u p.1 * (normKer r p.1 p.2 * v p.2))
      (Ioc 0 1 ×ˢ Ioc 0 1) volume := by
    have hsub : IntegrableOn (fun p : ℝ × ℝ => u p.1 * (normKer r p.1 p.2 * v p.2))
        (Ioo 0 1 ×ˢ Ioo 0 1) volume := by
      have hum : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.1)
          (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 1)) :=
        ((hu.2.1.mono Ioo_subset_Ico_self).comp continuous_fst.continuousOn
          fun _ hp => hp.1).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      have hvm : AEStronglyMeasurable (fun p : ℝ × ℝ => v p.2)
          (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 1)) :=
        ((hv.2.1.mono Ioo_subset_Ico_self).comp continuous_snd.continuousOn
          fun _ hp => hp.2).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      refine Integrable.mono'
        (integrableOn_const (C := Bu * (r * c₀ * Bv)) (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne))
        (hum.mul ((measurable_normKer r).aestronglyMeasurable.mul hvm)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hu.2.2 p.1 ⟨hp.1.1.le, hp.1.2⟩)
        (mul_le_mul (abs_normKer_le hr p.1 p.2) (hv.2.2 p.2 ⟨hp.2.1.le, hp.2.2⟩)
          (abs_nonneg _) hrc) (by positivity) hu.1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hsub
  have h1 : (∫ x in (0 : ℝ)..1, u x * normOp r v x) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u x * (normKer r x y * v y) :=
    intervalIntegral.integral_congr fun x _ => by
      simp only [normOp, intervalIntegral.integral_const_mul]
  rw [h1, intervalIntegral_swap zero_le_one zero_le_one hint]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have h2 : (∫ x in (0 : ℝ)..1, u x * (normKer r x y * v y)) =
      (∫ x in (0 : ℝ)..1, normKer r y x * u x) * v y := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [normKer_symm r x y]; ring
  exact h2

/-- Quadratic form identity connecting `normOp` to `score c₀`. -/
lemma normOp_quad_sqrt_weight {r : ℝ} (hr : 1 ≤ r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, (Real.sqrt (weight r x) * f x) *
      normOp r (fun y => Real.sqrt (weight r y) * f y) x) = score c₀ r f - c₀ := by
  rw [score_eq_double_integral hr c₀ hf, add_sub_cancel_left,
      ← intervalIntegral.integral_const_mul]
  have hae : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  have hxl : x < 1 := lt_of_le_of_ne hx.2 hx1
  unfold normOp
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy
  have hyl : y < 1 := lt_of_le_of_ne hy.2 hy1
  have hid := sqrt_weight_mul_normKer (r := r) hxl hyl
  calc Real.sqrt (weight r x) * f x * (normKer r x y * (Real.sqrt (weight r y) * f y))
      = (Real.sqrt (weight r x) * Real.sqrt (weight r y) * normKer r x y) * f x * f y := by ring
    _ = r * (weight r (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f x * f y) := by
          rw [hid]; ring

/-- Two-sided threshold quadratic bound `0 ≤ ⟨v, T_r v⟩ ≤ (1 - c₀) ‖v‖₂²` for all `r ≥ 1`
and all bounded continuous `v` on `[0, 1)`. -/
lemma normOp_quad_bounds {r : ℝ} (hr : 1 ≤ r) {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B) :
    0 ≤ (∫ x in (0 : ℝ)..1, v x * normOp r v x) ∧
      (∫ x in (0 : ℝ)..1, v x * normOp r v x) ≤ (1 - c₀) * ∫ x in (0 : ℝ)..1, (v x) ^ 2 := by
  -- Step 1: true for `w = √(weight r) * f` with `f` continuous on `[0, 1]`
  have hcont_case : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      0 ≤ score c₀ r f - c₀ ∧
        score c₀ r f - c₀ ≤ (1 - c₀) * ∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2 := by
    intro f hfc
    have hlo : 0 ≤ score c₀ r f - c₀ := by
      have hm := (score_sub_bounds hr c₀_pos.le hfc).1
      have hs0 : score 0 r f = 0 := by
        rw [score_eq_double_integral hr 0 hfc]; simp
      linarith
    refine ⟨hlo, ?_⟩
    by_contra hgt
    replace hgt : (1 - c₀) * (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) <
        score c₀ r f - c₀ := lt_of_not_ge hgt
    have hqe : 0 < quadExcess c₀ r f := by
      unfold quadExcess
      have hs := score_eq_sinc c₀ r f
      linarith
    -- Approximate `f` uniformly on `[0, 1]` by a real polynomial `P` (Lipschitz → Admissible)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    let M₁ : ℝ := max M 0 + 1
    have hM₁ : 0 < M₁ := by positivity
    have hf_le : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M₁ := fun x hx =>
      (by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans
        (by dsimp [M₁]; linarith [le_max_left M 0])
    let K : ℝ := (|c₀ - 1| + 2 * r * c₀) * (2 * M₁ + 1)
    have hK : 0 < K := mul_pos (by have := c₀_pos; positivity) (by positivity)
    let η : ℝ := min 1 (quadExcess c₀ r f / (2 * K))
    have hη_pos : 0 < η := lt_min one_pos (div_pos hqe (by positivity))
    let F : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨(Icc 0 1).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hfc⟩
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 F η hη_pos
    let g : ℝ → ℝ := fun x => P.eval x
    have hgc : Continuous g := P.continuous
    have hfg : ∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| ≤ η := fun x hx => by
      have h1 := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ ⟨x, hx⟩) hP
      simpa [F, g, Real.norm_eq_abs] using h1.le
    have hg_le : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M₁ + 1 := fun x hx => by
      have h1 := hfg x hx
      have h2 := hf_le x hx
      have h3 : η ≤ 1 := min_le_left _ _
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hdiff1 : |(∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2) -
        (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2)| ≤ (2 * M₁ + 1) * η := by
      have hi1 : IntervalIntegrable (fun x => weight r x * (g x) ^ 2) volume 0 1 :=
        ((continuousOn_weight hr).mul (hgc.pow 2).continuousOn).intervalIntegrable_of_Icc
          zero_le_one
      have hi2 : IntervalIntegrable (fun x => weight r x * (f x) ^ 2) volume 0 1 :=
        ((continuousOn_weight hr).mul (hfc.pow 2)).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      calc (∫ x in (0 : ℝ)..1, |weight r x * (g x) ^ 2 - weight r x * (f x) ^ 2|)
          ≤ ∫ _x in (0 : ℝ)..1, (2 * M₁ + 1) * η :=
            intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hi1.sub hi2).abs
              intervalIntegrable_const fun x hx => by
                rw [show weight r x * (g x) ^ 2 - weight r x * (f x) ^ 2 =
                  weight r x * (g x + f x) * (g x - f x) by ring, abs_mul, abs_mul,
                  abs_of_nonneg (weight_nonneg hx.2)]
                have hsum : |g x + f x| ≤ 2 * M₁ + 1 :=
                  (abs_add_le _ _).trans (by linarith [hg_le x hx, hf_le x hx])
                calc weight r x * |g x + f x| * |g x - f x|
                    ≤ 1 * (2 * M₁ + 1) * η :=
                      mul_le_mul (mul_le_mul (weight_le_one hr hx) hsum (abs_nonneg _)
                        zero_le_one) (hfg x hx) (abs_nonneg _) (by positivity)
                  _ = (2 * M₁ + 1) * η := by ring
        _ = (2 * M₁ + 1) * η := by simp
    have hdiff2 : |(∫ x in (0 : ℝ)..1, weight r x * g x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)) -
        (∫ x in (0 : ℝ)..1, weight r x * f x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * f (x - v))| ≤
        (2 * M₁ + 1) * η := by
      have hin_c : ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 1) →
          ContinuousOn (fun x => ∫ v in (0 : ℝ)..x,
            Real.sinc (Real.pi * c₀ * v) * h (x - v)) (Icc 0 1) := fun h hhc => by
        have heq : ∀ x ∈ Icc (0 : ℝ) 1,
            (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * h (x - v)) =
              ∫ u in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * (x - u)) * h u := fun x _ => by
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun u => Real.sinc (Real.pi * c₀ * u) * h (x - u)) x (a := (0 : ℝ)) (b := x)
          simp only [sub_self, sub_zero] at hcomp
          exact hcomp.symm.trans (intervalIntegral.integral_congr fun u _ => by
            rw [show x - (x - u) = u by ring])
        refine ContinuousOn.congr ?_ fun x hx => heq x hx
        intro x₀ hx₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hhc
        let B₁ : ℝ := max B₀ 0 + 1
        have hB₁ : 0 < B₁ := by positivity
        have hh_le : ∀ u ∈ Icc (0 : ℝ) 1, |h u| ≤ B₁ := fun u hu =>
          (by simpa [Real.norm_eq_abs] using hB₀ u hu : |h u| ≤ B₀).trans
            (by dsimp [B₁]; linarith [le_max_left B₀ 0])
        let δ : ℝ := ε / (2 * B₁ * (1 + Real.pi * c₀))
        have hδ : 0 < δ := div_pos hε (by have := c₀_pos; have := Real.pi_pos; positivity)
        refine ⟨δ, hδ, fun x hx hdx => ?_⟩
        rw [Real.dist_eq] at hdx ⊢
        have hi_x : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
            ∀ z : ℝ, IntervalIntegrable
              (fun u => Real.sinc (Real.pi * c₀ * (z - u)) * h u) volume a b :=
          fun a b ha hb z =>
            ((Real.continuous_sinc.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).continuousOn.mul
              (hhc.mono (uIcc_subset_Icc ha hb))).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hi_x 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ x) (hi_x x₀ x hx₀ hx x),
            add_sub_right_comm,
            ← intervalIntegral.integral_sub (hi_x 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ x)
              (hi_x 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ x₀)]
        have hp1 : |∫ u in (0 : ℝ)..x₀,
            (Real.sinc (Real.pi * c₀ * (x - u)) * h u -
              Real.sinc (Real.pi * c₀ * (x₀ - u)) * h u)| ≤
            Real.pi * c₀ * B₁ * |x - x₀| := by
          refine (intervalIntegral.abs_integral_le_integral_abs hx₀.1).trans ?_
          calc _ ≤ ∫ _u in (0 : ℝ)..x₀, Real.pi * c₀ * B₁ * |x - x₀| :=
                intervalIntegral.integral_mono_on (μ := volume) hx₀.1
                  ((hi_x 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ x).sub
                    (hi_x 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ x₀)).abs
                  intervalIntegrable_const fun u hu => by
                    rw [← sub_mul, abs_mul]
                    have hs : |Real.sinc (Real.pi * c₀ * (x - u)) -
                        Real.sinc (Real.pi * c₀ * (x₀ - u))| ≤ Real.pi * c₀ * |x - x₀| :=
                      (abs_sinc_sub_le _ _).trans (by
                        rw [show Real.pi * c₀ * (x - u) - Real.pi * c₀ * (x₀ - u) =
                          Real.pi * c₀ * (x - x₀) by ring, abs_mul,
                          abs_of_pos (mul_pos Real.pi_pos c₀_pos)])
                    calc _ ≤ (Real.pi * c₀ * |x - x₀|) * B₁ :=
                          mul_le_mul hs (hh_le u ⟨hu.1, hu.2.trans hx₀.2⟩) (abs_nonneg _)
                            (by have := c₀_pos; have := Real.pi_pos; positivity)
                      _ = Real.pi * c₀ * B₁ * |x - x₀| := by ring
            _ ≤ Real.pi * c₀ * B₁ * |x - x₀| := by
                simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                exact mul_le_of_le_one_left
                  (by have := c₀_pos; have := Real.pi_pos; positivity) hx₀.2
        have hp2 : |∫ u in x₀..x, Real.sinc (Real.pi * c₀ * (x - u)) * h u| ≤
            B₁ * |x - x₀| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hu' : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx₀ hx (uIoc_subset_uIcc hu)
          exact (mul_le_mul (Real.abs_sinc_le_one _) (hh_le u hu') (abs_nonneg _)
            zero_le_one).trans (one_mul _).le
        have htot : B₁ * (1 + Real.pi * c₀) * |x - x₀| < ε / 2 := by
          have hc1 : 0 < B₁ * (1 + Real.pi * c₀) := by
            have := c₀_pos; have := Real.pi_pos; positivity
          calc B₁ * (1 + Real.pi * c₀) * |x - x₀|
              < B₁ * (1 + Real.pi * c₀) * δ := mul_lt_mul_of_pos_left hdx hc1
            _ = ε / 2 := by
                have h1p : 1 + Real.pi * c₀ ≠ 0 := by
                  have := Real.pi_pos; have := c₀_pos; positivity
                dsimp [δ]; field_simp [hB₁.ne', h1p]
        have hsum_le : Real.pi * c₀ * B₁ * |x - x₀| + B₁ * |x - x₀| =
            B₁ * (1 + Real.pi * c₀) * |x - x₀| := by ring
        have hcomb := (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq hsum_le)
        exact lt_of_le_of_lt hcomb (htot.trans (half_lt_self hε))
      have hig : IntervalIntegrable (fun x => weight r x * g x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)) volume 0 1 :=
        (((continuousOn_weight hr).mul hgc.continuousOn).mul
          (hin_c g hgc.continuousOn)).intervalIntegrable_of_Icc zero_le_one
      have hif : IntervalIntegrable (fun x => weight r x * f x *
          ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * f (x - v)) volume 0 1 :=
        (((continuousOn_weight hr).mul hfc).mul
          (hin_c f hfc)).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub hig hif]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      calc _ ≤ ∫ _x in (0 : ℝ)..1, (2 * M₁ + 1) * η :=
            intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hig.sub hif).abs
              intervalIntegrable_const fun x hx => by
                set Ig := ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)
                set If := ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * f (x - v)
                have hIg : |Ig| ≤ M₁ + 1 := by
                  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
                  have hi : IntervalIntegrable
                      (fun v => |Real.sinc (Real.pi * c₀ * v) * g (x - v)|) volume 0 x :=
                    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
                      (hgc.comp (continuous_const.sub continuous_id))).abs.intervalIntegrable 0 x
                  calc _ ≤ ∫ _v in (0 : ℝ)..x, (M₁ + 1) :=
                        intervalIntegral.integral_mono_on (μ := volume) hx.1 hi
                          intervalIntegrable_const fun v hv => by
                            rw [abs_mul]
                            exact (mul_le_mul (Real.abs_sinc_le_one _)
                              (hg_le (x - v) ⟨by linarith [hv.2], by linarith [hv.1, hx.2]⟩)
                              (abs_nonneg _) zero_le_one).trans (one_mul _).le
                    _ ≤ M₁ + 1 := by
                        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                        exact mul_le_of_le_one_left (by positivity) hx.2
                have hIgf : |Ig - If| ≤ η := by
                  have h1 : IntervalIntegrable
                      (fun v => Real.sinc (Real.pi * c₀ * v) * g (x - v)) volume 0 x :=
                    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).mul
                      (hgc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 x
                  have h2 : IntervalIntegrable
                      (fun v => Real.sinc (Real.pi * c₀ * v) * f (x - v)) volume 0 x :=
                    ((Real.continuous_sinc.comp
                      (continuous_const.mul continuous_id)).continuousOn.mul
                      (hfc.comp (continuous_const.sub continuous_id).continuousOn fun v hv => by
                        rw [uIcc_of_le hx.1] at hv
                        exact ⟨sub_nonneg.mpr hv.2,
                          (sub_le_self x hv.1).trans hx.2⟩)).intervalIntegrable
                  dsimp [Ig, If]
                  rw [← intervalIntegral.integral_sub h1 h2]
                  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
                  calc _ ≤ ∫ _v in (0 : ℝ)..x, η :=
                        intervalIntegral.integral_mono_on (μ := volume) hx.1 (h1.sub h2).abs
                          intervalIntegrable_const fun v hv => by
                            rw [← mul_sub, abs_mul]
                            exact (mul_le_mul (Real.abs_sinc_le_one _)
                              (hfg (x - v) ⟨by linarith [hv.2], by linarith [hv.1, hx.2]⟩)
                              (abs_nonneg _) zero_le_one).trans (one_mul _).le
                    _ ≤ η := by
                        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                        exact mul_le_of_le_one_left hη_pos.le hx.2
                rw [show weight r x * g x * Ig - weight r x * f x * If =
                  weight r x * ((g x - f x) * Ig + f x * (Ig - If)) by ring,
                  abs_mul, abs_of_nonneg (weight_nonneg hx.2)]
                have hsum : |(g x - f x) * Ig + f x * (Ig - If)| ≤ (2 * M₁ + 1) * η := by
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_mul, abs_mul]
                  have p1 : |g x - f x| * |Ig| ≤ η * (M₁ + 1) :=
                    mul_le_mul (hfg x hx) hIg (abs_nonneg _) hη_pos.le
                  have p2 : |f x| * |Ig - If| ≤ M₁ * η :=
                    mul_le_mul (hf_le x hx) hIgf (abs_nonneg _) hM₁.le
                  linarith
                exact (mul_le_mul (weight_le_one hr hx) hsum (abs_nonneg _)
                  zero_le_one).trans (one_mul _).le
        _ = (2 * M₁ + 1) * η := by simp
    have hqe_diff : |quadExcess c₀ r g - quadExcess c₀ r f| ≤ K * η := by
      unfold quadExcess
      rw [show (c₀ - 1) * (∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2) +
            2 * r * c₀ * (∫ x in (0 : ℝ)..1, weight r x * g x *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)) -
          ((c₀ - 1) * (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2) +
            2 * r * c₀ * (∫ x in (0 : ℝ)..1, weight r x * f x *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * f (x - v))) =
          (c₀ - 1) * ((∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2) -
            (∫ x in (0 : ℝ)..1, weight r x * (f x) ^ 2)) +
          (2 * r * c₀) * ((∫ x in (0 : ℝ)..1, weight r x * g x *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)) -
            (∫ x in (0 : ℝ)..1, weight r x * f x *
              ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * f (x - v))) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by have := c₀_pos; positivity : 0 < 2 * r * c₀)]
      have p1 := mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg (c₀ - 1))
      have p2 := mul_le_mul_of_nonneg_left hdiff2 (by have := c₀_pos; positivity : 0 ≤ 2 * r * c₀)
      dsimp [K]; linarith
    have hKη : K * η ≤ quadExcess c₀ r f / 2 := by
      have hle : η ≤ quadExcess c₀ r f / (2 * K) := min_le_right _ _
      calc K * η ≤ K * (quadExcess c₀ r f / (2 * K)) := mul_le_mul_of_nonneg_left hle hK.le
        _ = quadExcess c₀ r f / 2 := by field_simp [hK.ne']
    have hqe_g : 0 < quadExcess c₀ r g := by linarith [(abs_le.mp hqe_diff).1]
    -- Normalize `g` (which is a polynomial, hence C¹ and Lipschitz on `[0, 1]`) → `Feasible c₀`!
    set N := ∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2
    have hN_nn : 0 ≤ N := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun x hx => mul_nonneg (weight_nonneg hx.2) (sq_nonneg _)
    have hN_pos : 0 < N := by
      refine lt_of_le_of_ne hN_nn fun h0 => ?_
      have hcont : ContinuousOn (fun t => weight r t * (g t) ^ 2) (Icc 0 1) :=
        (continuousOn_weight hr).mul (hgc.pow 2).continuousOn
      have hvan : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1), weight r t * (g t) ^ 2 = 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_
          (hcont.intervalIntegrable_of_Icc zero_le_one).1).mp
          (by have h0' : (∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2) = 0 := h0.symm
              rwa [intervalIntegral.integral_of_le zero_le_one] at h0')
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (weight_nonneg ht.2) (sq_nonneg _)
      rw [ae_restrict_iff' measurableSet_Ioc] at hvan
      have hzero : ∀ x ∈ Ioo (0 : ℝ) 1, g x = 0 := fun x hx => by
        by_contra hgx
        have hopen : IsOpen {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ weight r t * (g t) ^ 2 ≠ 0} :=
          (hcont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_ne
        have hpos_m : 0 < volume {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ weight r t * (g t) ^ 2 ≠ 0} :=
          hopen.measure_pos volume ⟨x, hx, (mul_pos (weight_pos hx.2) (sq_pos_of_ne_zero hgx)).ne'⟩
        have hsub : {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ weight r t * (g t) ^ 2 ≠ 0} ⊆
            {t : ℝ | ¬ (t ∈ Ioc (0 : ℝ) 1 → weight r t * (g t) ^ 2 = 0)} :=
          fun t ⟨ht, hne⟩ hh => hne (hh ⟨ht.1, ht.2.le⟩)
        exact hpos_m.ne' (measure_mono_null hsub (ae_iff.mp hvan))
      have hgall : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := fun x hx => by
        rw [← closure_Ioo (zero_ne_one' ℝ)] at hx
        exact (isClosed_eq hgc continuous_const).closure_subset_iff.mpr hzero hx
      have hqe0 : quadExcess c₀ r g = 0 := by
        unfold quadExcess
        have z1 : (∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2) = 0 :=
          (intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx; simp [hgall x hx]).trans
            intervalIntegral.integral_zero
        have z2 : (∫ x in (0 : ℝ)..1, weight r x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v)) = 0 :=
          (intervalIntegral.integral_congr fun x hx => by
            rw [uIcc_of_le zero_le_one] at hx; simp [hgall x hx]).trans
            intervalIntegral.integral_zero
        simp [z1, z2]
      linarith
    let s : ℝ := (Real.sqrt N)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    let h : ℝ → ℝ := fun x => s * g x
    have hnorm : (∫ x in (0 : ℝ)..1, weight r x * (h x) ^ 2) = 1 := by
      have heq : (fun x => weight r x * (h x) ^ 2) =
          fun x => s ^ 2 * (weight r x * (g x) ^ 2) := by ext x; dsimp [h]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      dsimp [s]; rw [inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const.mul P.derivative.continuous).continuousOn
    let L₁ : ℝ := max L₀ 0
    have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |h x - h y| ≤ L₁ * |x - y| := by
      intro x hx y hy
      have hd : ∀ z : ℝ, HasDerivAt h (s * P.derivative.eval z) z :=
        fun z => (P.hasDerivAt z).const_mul s
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => (hd z).hasDerivWithinAt)
        (fun z hz => (hL₀ z hz).trans (le_max_left L₀ 0)) (convex_Icc 0 1) hy hx
      simpa only [Real.norm_eq_abs] using hmvt
    have hadm : Admissible r h := admissible_of_lipschitz hr (le_max_right L₀ 0) hlip hnorm
    have hsc_h : score c₀ r h - 1 = s ^ 2 * quadExcess c₀ r g := by
      rw [score_sub_one_of_norm hnorm]
      unfold quadExcess
      have e1 : (∫ x in (0 : ℝ)..1, weight r x * (h x) ^ 2) =
          s ^ 2 * ∫ x in (0 : ℝ)..1, weight r x * (g x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by dsimp [h]; ring
      have e2 : (∫ x in (0 : ℝ)..1, weight r x * h x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * h (x - v)) =
          s ^ 2 * ∫ x in (0 : ℝ)..1, weight r x * g x *
            ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have e3 : (∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * h (x - v)) =
            s * ∫ v in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * v) * g (x - v) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun v _ => by dsimp [h]; ring
        rw [e3]; dsimp [h]; ring
      rw [e1, e2]; ring
    exact not_feasible_c₀ ⟨r, h, hadm, by
      have : 0 < score c₀ r h - 1 := by rw [hsc_h]; exact mul_pos (sq_pos_of_pos hs_pos) hqe_g
      linarith⟩
  -- Step 2: approximate any `BddContIco v B` by compactly supported `χ_m * v` on `[0, 1)` via DCT
  let b : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 3)
  let d : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 4)
  have hbd : ∀ m : ℕ, 0 < b m ∧ b m < d m ∧ d m < 1 := fun m => by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [b]
      have : (1 : ℝ) / ((m : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    · dsimp [b, d]
      have : (1 : ℝ) / ((m : ℝ) + 4) < 1 / ((m : ℝ) + 3) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    · dsimp [d]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 4) by positivity]
  let χ : ℕ → ℝ → ℝ := fun m x => max 0 (min 1 ((d m - x) / (d m - b m)))
  have hχ_c : ∀ m, Continuous (χ m) := fun m =>
    continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const _))
  have hχ_01 : ∀ m x, 0 ≤ χ m x ∧ χ m x ≤ 1 := fun m x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ m x, x ≤ b m → χ m x = 1 := fun m x hx => by
    dsimp [χ]
    have hpos : 0 < d m - b m := sub_pos.mpr (hbd m).2.1
    have hge : 1 ≤ (d m - x) / (d m - b m) := (one_le_div hpos).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hχ_zero : ∀ m x, d m ≤ x → χ m x = 0 := fun m x hx => by
    dsimp [χ]
    have hpos : 0 < d m - b m := sub_pos.mpr (hbd m).2.1
    have hle : (d m - x) / (d m - b m) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  let fm : ℕ → ℝ → ℝ := fun m x =>
    if x < 1 then χ m x * v x / Real.sqrt (weight r x) else 0
  have hfm_c : ∀ m, ContinuousOn (fm m) (Icc 0 1) := fun m => by
    intro x hx
    by_cases hxd : x ≤ d m
    · have hmid : d m < (d m + 1) / 2 := by linarith [(hbd m).2.2]
      have hmid1 : (d m + 1) / 2 < 1 := by linarith [(hbd m).2.2]
      have hsub_c : ContinuousOn (fun z => χ m z * v z / Real.sqrt (weight r z))
          (Ico 0 ((d m + 1) / 2)) :=
        (((hχ_c m).continuousOn.mul (hv.2.1.mono fun z hz => ⟨hz.1, hz.2.trans hmid1⟩)).div
          ((Real.continuous_sqrt.comp_continuousOn (continuousOn_weight hr)).mono
            fun z hz => ⟨hz.1, (hz.2.trans hmid1).le⟩)
          fun z hz => (Real.sqrt_pos.mpr (weight_pos (hz.2.trans hmid1))).ne')
      have hcongr : ContinuousOn (fm m) (Ico 0 ((d m + 1) / 2)) :=
        hsub_c.congr fun z hz => if_pos (hz.2.trans hmid1)
      have hcw := hcongr.continuousWithinAt ⟨hx.1, lt_of_le_of_lt hxd hmid⟩
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin hcw ?_
      rw [mem_nhdsWithin]
      refine ⟨Iio ((d m + 1) / 2), isOpen_Iio, lt_of_le_of_lt hxd hmid, fun z hz => ⟨hz.2.1, hz.1⟩⟩
    · replace hxd : d m < x := lt_of_not_ge hxd
      have hzero_c : ContinuousOn (fm m) (Ioi (d m)) :=
        continuousOn_const.congr fun z (hz : d m < z) => by
          dsimp [fm]
          split_ifs with hz1
          · rw [hχ_zero m z hz.le, zero_mul, zero_div]
          · rfl
      exact (hzero_c.continuousAt (isOpen_Ioi.mem_nhds hxd)).continuousWithinAt
  have hvm_eq : ∀ m, ∀ x ∈ Ico (0 : ℝ) 1,
      Real.sqrt (weight r x) * fm m x = χ m x * v x := fun m x hx => by
    dsimp [fm]; rw [if_pos hx.2]
    have hne : Real.sqrt (weight r x) ≠ 0 := (Real.sqrt_pos.mpr (weight_pos hx.2)).ne'
    field_simp [hne]
  have hvm_bc : ∀ m, BddContIco (fun x => χ m x * v x) B := fun m =>
    ⟨hv.1, (hχ_c m).continuousOn.mul hv.2.1, fun x hx => by
      rw [abs_mul, abs_of_nonneg (hχ_01 m x).1]
      exact (mul_le_mul (hχ_01 m x).2 (hv.2.2 x hx) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le⟩
  have hstep : ∀ m : ℕ,
      0 ≤ (∫ x in (0 : ℝ)..1, (χ m x * v x) * normOp r (fun y => χ m y * v y) x) ∧
        (∫ x in (0 : ℝ)..1, (χ m x * v x) * normOp r (fun y => χ m y * v y) x) ≤
          (1 - c₀) * ∫ x in (0 : ℝ)..1, (χ m x * v x) ^ 2 := fun m => by
    have hq := hcont_case (fm m) (hfm_c m)
    rw [← normOp_quad_sqrt_weight hr (hfm_c m)] at hq
    have hae : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have he1 : (∫ x in (0 : ℝ)..1, (Real.sqrt (weight r x) * fm m x) *
          normOp r (fun y => Real.sqrt (weight r y) * fm m y) x) =
        ∫ x in (0 : ℝ)..1, (χ m x * v x) * normOp r (fun y => χ m y * v y) x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with x hx1 hx
      rw [uIoc_of_le zero_le_one] at hx
      rw [hvm_eq m x ⟨hx.1.le, lt_of_le_of_ne hx.2 hx1⟩]
      congr 1
      unfold normOp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with y hy1 hy
      rw [uIoc_of_le zero_le_one] at hy
      rw [hvm_eq m y ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]
    have he2 : (∫ x in (0 : ℝ)..1, weight r x * (fm m x) ^ 2) =
        ∫ x in (0 : ℝ)..1, (χ m x * v x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with x hx1 hx
      rw [uIoc_of_le zero_le_one] at hx
      have hxl : x < 1 := lt_of_le_of_ne hx.2 hx1
      rw [← hvm_eq m x ⟨hx.1.le, hxl⟩, mul_pow, Real.sq_sqrt (weight_nonneg hxl.le)]
    rwa [he1, he2] at hq
  have hχ_tend : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun m => χ m x) atTop (nhds 1) := fun x hx => by
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ m in atTop, 1 = χ m x
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - x))
    refine ⟨N, fun m hm => (hχ_one m x ?_).symm⟩
    dsimp [b]
    have hxp : 0 < 1 - x := sub_pos.mpr hx.2
    have hlt : 1 / ((m : ℝ) + 3) < 1 - x := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * (1 - x) := (div_lt_iff₀ hxp).mp hN
      have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith
    linarith
  have hae_ioo : ∀ᵐ z : ℝ ∂volume.restrict (Ioc 0 1), z ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [h1] with z hz hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hz⟩
  have hrc : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
  have ht_op : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun m => normOp r (fun y => χ m y * v y) x) atTop (nhds (normOp r v x)) := by
    intro x _
    simp only [normOp, intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => r * c₀ * B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun m =>
        (intervalIntegrable_normKer_mul hr (hvm_bc m) x).1.aestronglyMeasurable
    · exact Eventually.of_forall fun m => by
        filter_upwards [hae_ioo] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_normKer_le hr x y) ((hvm_bc m).2.2 y ⟨hy.1.le, hy.2⟩)
          (abs_nonneg _) hrc
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [hae_ioo] with y hy
      simpa using ((hχ_tend y hy).mul_const (v y)).const_mul (normKer r x y)
  have ht_lhs : Tendsto
      (fun m => ∫ x in (0 : ℝ)..1, (χ m x * v x) * normOp r (fun y => χ m y * v y) x)
      atTop (nhds (∫ x in (0 : ℝ)..1, v x * normOp r v x)) := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => B * (r * c₀ * B)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun m => by
        have h1 := (intervalIntegrable_of_bddContIco (hvm_bc m)).1.aestronglyMeasurable
        have h2 := (intervalIntegrable_of_bddContIco
          (bddContIco_normOp hr (hvm_bc m))).1.aestronglyMeasurable
        exact h1.mul h2
    · exact Eventually.of_forall fun m => by
        filter_upwards [hae_ioo] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hvm_bc m).2.2 x ⟨hx.1.le, hx.2⟩)
          ((bddContIco_normOp hr (hvm_bc m)).2.2 x ⟨hx.1.le, hx.2⟩) (abs_nonneg _) hv.1
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [hae_ioo] with x hx
      simpa using ((hχ_tend x hx).mul_const (v x)).mul (ht_op x hx)
  have ht_rhs : Tendsto (fun m => (1 - c₀) * ∫ x in (0 : ℝ)..1, (χ m x * v x) ^ 2)
      atTop (nhds ((1 - c₀) * ∫ x in (0 : ℝ)..1, (v x) ^ 2)) := by
    refine Filter.Tendsto.const_mul (1 - c₀) ?_
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ 2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun m =>
        (intervalIntegrable_of_bddContIco (bddContIco_sq (hvm_bc m))).1.aestronglyMeasurable
    · exact Eventually.of_forall fun m => by
        filter_upwards [hae_ioo] with x hx
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hvm_bc m).2.2 x ⟨hx.1.le, hx.2⟩) 2
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [hae_ioo] with x hx
      simpa using ((hχ_tend x hx).mul_const (v x)).pow 2
  exact ⟨ge_of_tendsto ht_lhs (Eventually.of_forall fun m => (hstep m).1),
    le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall fun m => (hstep m).2)⟩

/-- Positive-semidefinite operator defect inequality:
`‖T_r v - (1 - c₀) v‖₂² ≤ (1 - c₀) (1 - c₀ - ⟨v, T_r v⟩)` whenever `‖v‖₂ = 1`. -/
lemma normOp_sub_sq_le {r : ℝ} (hr : 1 ≤ r) {v : ℝ → ℝ} {B : ℝ} (hv : BddContIco v B)
    (hvn : (∫ x in (0 : ℝ)..1, (v x) ^ 2) = 1) :
    (∫ x in (0 : ℝ)..1, (normOp r v x - (1 - c₀) * v x) ^ 2) ≤
      (1 - c₀) * (1 - c₀ - ∫ x in (0 : ℝ)..1, v x * normOp r v x) := by
  let g : ℝ → ℝ := normOp r v
  have hg : BddContIco g (r * c₀ * B) := bddContIco_normOp hr hv
  set S := ∫ x in (0 : ℝ)..1, v x * g x
  set G := ∫ x in (0 : ℝ)..1, (g x) ^ 2
  set H := ∫ x in (0 : ℝ)..1, g x * normOp r g x
  have hS_nn : 0 ≤ S := (normOp_quad_bounds hr hv).1
  have hG_nn : 0 ≤ G := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    fun _ _ => sq_nonneg _
  have hH_bds := normOp_quad_bounds hr hg
  have hH_le : H ≤ (1 - c₀) * G := hH_bds.2
  -- Integrability helpers
  have hiv2 : IntervalIntegrable (fun x => (v x) ^ 2) volume 0 1 :=
    intervalIntegrable_of_bddContIco (bddContIco_sq hv)
  have hig2 : IntervalIntegrable (fun x => (g x) ^ 2) volume 0 1 :=
    intervalIntegrable_of_bddContIco (bddContIco_sq hg)
  have hmul_int : ∀ {p q : ℝ → ℝ} {Bp Bq : ℝ}, BddContIco p Bp → BddContIco q Bq →
      IntervalIntegrable (fun x => p x * q x) volume 0 1 := fun hp hq =>
    intervalIntegrable_of_bddContIco ⟨mul_nonneg hp.1 hq.1, hp.2.1.mul hq.2.1, fun x hx => by
      rw [abs_mul]; exact mul_le_mul (hp.2.2 x hx) (hq.2.2 x hx) (abs_nonneg _) hp.1⟩
  have hivg : IntervalIntegrable (fun x => v x * g x) volume 0 1 := hmul_int hv hg
  -- Quadratic polynomial `0 ≤ S - 2 t G + t² H` for all `t : ℝ`
  have hpoly : ∀ t : ℝ, 0 ≤ S - 2 * t * G + t ^ 2 * H := fun t => by
    let wt : ℝ → ℝ := fun x => v x - t * g x
    have hwt : BddContIco wt (B + |t| * (r * c₀ * B)) :=
      ⟨add_nonneg hv.1 (mul_nonneg (abs_nonneg t) hg.1),
        hv.2.1.sub (continuousOn_const.mul hg.2.1), fun x hx => by
        dsimp [wt]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        exact add_le_add (hv.2.2 x hx) (mul_le_mul_of_nonneg_left (hg.2.2 x hx) (abs_nonneg _))⟩
    have hnn := (normOp_quad_bounds hr hwt).1
    have hop_lin : ∀ x : ℝ, normOp r wt x = g x - t * normOp r g x := fun x => by
      change (∫ y in (0 : ℝ)..1, normKer r x y * (v y - t * g y)) =
        g x - t * ∫ y in (0 : ℝ)..1, normKer r x y * g y
      simp_rw [mul_sub, mul_left_comm (normKer r x _) t]
      rw [intervalIntegral.integral_sub (intervalIntegrable_normKer_mul hr hv x)
            ((intervalIntegrable_normKer_mul hr hg x).const_mul t),
          intervalIntegral.integral_const_mul]
      rfl
    have htg := bddContIco_normOp hr hg
    have hexp : (∫ x in (0 : ℝ)..1, wt x * normOp r wt x) =
        S - t * (∫ x in (0 : ℝ)..1, v x * normOp r g x) - t * G + t ^ 2 * H := by
      have heq : (fun x => wt x * normOp r wt x) = fun x =>
          (v x * g x - t * (v x * normOp r g x)) - t * (g x) ^ 2 +
            t ^ 2 * (g x * normOp r g x) := by
        ext x; rw [hop_lin x]; dsimp [wt]; ring
      have hi1 := hmul_int hv htg
      have hi2 := hmul_int hg htg
      rw [heq,
          intervalIntegral.integral_add
            ((hivg.sub (hi1.const_mul t)).sub (hig2.const_mul t)) (hi2.const_mul (t ^ 2)),
          intervalIntegral.integral_sub (hivg.sub (hi1.const_mul t)) (hig2.const_mul t),
          intervalIntegral.integral_sub hivg (hi1.const_mul t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    have hsym : (∫ x in (0 : ℝ)..1, v x * normOp r g x) = G := by
      rw [normOp_inner_symm hr hv hg]
      exact intervalIntegral.integral_congr fun x _ => sq (g x) |>.symm
    rw [hexp, hsym] at hnn
    linarith
  have hG_le : G ≤ (1 - c₀) * S := by
    rcases eq_or_lt_of_le hG_nn with hG0 | hGp
    · rw [← hG0]; exact mul_nonneg one_sub_c₀_pos.le hS_nn
    · have hHp : 0 < H := by
        refine lt_of_le_of_ne hH_bds.1 fun hH0 => ?_
        have hp := hpoly ((S + 1) / (2 * G))
        rw [← hH0, mul_zero, add_zero] at hp
        have hne : G ≠ 0 := hGp.ne'
        have hcalc : 2 * ((S + 1) / (2 * G)) * G = S + 1 := by field_simp [hne]
        linarith
      have hp := hpoly (G / H)
      have hne : H ≠ 0 := hHp.ne'
      have hsimp : S - 2 * (G / H) * G + (G / H) ^ 2 * H = S - G ^ 2 / H := by
        field_simp [hne]; ring
      rw [hsimp] at hp
      have hG2 : G ^ 2 ≤ S * H := by
        have : G ^ 2 / H ≤ S := by linarith
        rwa [div_le_iff₀ hHp] at this
      have hG2' : G * G ≤ ((1 - c₀) * S) * G := by
        calc G * G = G ^ 2 := (sq G).symm
          _ ≤ S * H := hG2
          _ ≤ S * ((1 - c₀) * G) := mul_le_mul_of_nonneg_left hH_le hS_nn
          _ = ((1 - c₀) * S) * G := by ring
      exact le_of_mul_le_mul_right hG2' hGp
  have hlhs : (∫ x in (0 : ℝ)..1, (g x - (1 - c₀) * v x) ^ 2) =
      G - 2 * (1 - c₀) * S + (1 - c₀) ^ 2 := by
    have heq : (fun x => (g x - (1 - c₀) * v x) ^ 2) =
        fun x => ((g x) ^ 2 - (2 * (1 - c₀)) * (v x * g x)) + (1 - c₀) ^ 2 * (v x) ^ 2 := by
      ext x; ring
    rw [heq,
        intervalIntegral.integral_add (hig2.sub (hivg.const_mul _)) (hiv2.const_mul _),
        intervalIntegral.integral_sub hig2 (hivg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hvn, mul_one]
  rw [hlhs]
  nlinarith [one_sub_c₀_pos]

/-- Uniform Hölder-1/2 equicontinuity of `normOp r v` on `[0, 1 - δ]` for `r ∈ [1, 10]`
and `‖v‖₂ = 1`. -/
lemma normOp_holder_on {r : ℝ} (hr1 : 1 ≤ r) (hr10 : r ≤ 10) {v : ℝ → ℝ} {B : ℝ}
    (hv : BddContIco v B) (hvn : (∫ x in (0 : ℝ)..1, (v x) ^ 2) = 1)
    {δ : ℝ} (hδ0 : 0 < δ) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Icc 0 (1 - δ)) (hx₂ : x₂ ∈ Icc 0 (1 - δ)) :
    |normOp r v x₁ - normOp r v x₂| ≤
      Real.sqrt (144 + (12 + 300 / δ) ^ 2) * Real.sqrt |x₁ - x₂| := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [abs_sub_comm (normOp r v x₁), abs_sub_comm x₁]
    exact this hx₂ hx₁ (le_of_not_ge hle)
  have hx₁_lt : x₁ < 1 := by linarith [hx₁.2]
  have hx₂_lt : x₂ < 1 := by linarith [hx₂.2]
  have h1x₁ : δ ≤ 1 - x₁ := by linarith [hx₁.2]
  have h1x₂ : δ ≤ 1 - x₂ := by linarith [hx₂.2]
  have hdx0 : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hle
  have hdx1 : x₂ - x₁ ≤ 1 := by linarith [hx₁.1, hx₂.2]
  let L : ℝ := 12 + 300 / δ
  have hL : 0 ≤ L := by positivity
  let α : ℝ := (r ^ 2 - 1) / 2
  have hα0 : 0 ≤ α := by dsimp [α]; nlinarith
  have hα50 : max 1 α ≤ 50 := max_le (by norm_num) (by dsimp [α]; nlinarith)
  have hrc6 : r * c₀ ≤ 6 := by nlinarith [c₀_le_52, c₀_pos]
  have hpic2 : Real.pi * c₀ ≤ 2 := by nlinarith [Real.pi_lt_d4, c₀_le_52, c₀_pos]
  let s : ℝ := (1 - x₂) / (1 - x₁)
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1sa : 1 - s ^ α ≤ (50 / δ) * (x₂ - x₁) := by
    have h1 := one_sub_rpow_le hs0 hs1 hα0
    have h2 : 1 - s = (x₂ - x₁) / (1 - x₁) := by
      dsimp [s]; field_simp [(show (0 : ℝ) < 1 - x₁ by linarith).ne']; ring
    have h3 : (x₂ - x₁) / (1 - x₁) ≤ (x₂ - x₁) / δ :=
      div_le_div_of_nonneg_left hdx0 hδ0 h1x₁
    calc 1 - s ^ α ≤ max 1 α * (1 - s) := h1
      _ ≤ 50 * ((x₂ - x₁) / δ) :=
          mul_le_mul hα50 (h2 ▸ h3) (sub_nonneg.mpr hs1) (by norm_num)
      _ = (50 / δ) * (x₂ - x₁) := by ring
  have hpt : ∀ y ∈ Ioo (0 : ℝ) 1,
      (normKer r x₁ y - normKer r x₂ y) ^ 2 ≤
        L ^ 2 * (x₂ - x₁) ^ 2 + (Icc x₁ x₂).indicator (fun _ => (144 : ℝ)) y := by
    intro y hy
    by_cases hmid : y ∈ Icc x₁ x₂
    · rw [Set.indicator_of_mem hmid]
      have hbd : |normKer r x₁ y - normKer r x₂ y| ≤ 12 :=
        (abs_sub _ _).trans (by
          linarith [abs_normKer_le_six hr1 hr10 x₁ y, abs_normKer_le_six hr1 hr10 x₂ y])
      have hsq : (normKer r x₁ y - normKer r x₂ y) ^ 2 ≤ 144 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans (by norm_num)
      have hnn : 0 ≤ L ^ 2 * (x₂ - x₁) ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hmid, add_zero]
      have hoff : |normKer r x₁ y - normKer r x₂ y| ≤ L * (x₂ - x₁) := by
        rw [normKer, if_pos ⟨hx₁_lt, hy.2⟩, normKer, if_pos ⟨hx₂_lt, hy.2⟩]
        set p₁ := ((1 - max x₁ y) / (1 - min x₁ y)) ^ α
        set p₂ := ((1 - max x₂ y) / (1 - min x₂ y)) ^ α
        set q₁ := Real.sinc (Real.pi * c₀ * (x₁ - y))
        set q₂ := Real.sinc (Real.pi * c₀ * (x₂ - y))
        have hq_diff : |q₁ - q₂| ≤ 2 * (x₂ - x₁) :=
          (abs_sinc_sub_le _ _).trans (by
            rw [show Real.pi * c₀ * (x₁ - y) - Real.pi * c₀ * (x₂ - y) =
              -(Real.pi * c₀ * (x₂ - x₁)) by ring, abs_neg, abs_mul,
              abs_of_pos (mul_pos Real.pi_pos c₀_pos), abs_of_nonneg hdx0]
            exact mul_le_mul_of_nonneg_right hpic2 hdx0)
        have hp2_le : |p₂| ≤ 1 := by
          have hm1 : 0 < 1 - min x₂ y := sub_pos.mpr (min_lt_iff.mpr (Or.inl hx₂_lt))
          have hm2 : 0 < 1 - max x₂ y := sub_pos.mpr (max_lt hx₂_lt hy.2)
          rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg hm2.le hm1.le) _)]
          exact Real.rpow_le_one (div_nonneg hm2.le hm1.le)
            ((div_le_one hm1).mpr (sub_le_sub_left min_le_max 1)) hα0
        have hp_diff : |p₁ - p₂| ≤ (50 / δ) * (x₂ - x₁) := by
          have hylt_or : y < x₁ ∨ x₂ < y := by
            by_cases h1 : y < x₁
            · exact Or.inl h1
            · exact Or.inr (lt_of_not_ge fun h2 => hmid ⟨le_of_not_gt h1, h2⟩)
          rcases hylt_or with hylt | hygt
          · dsimp [p₁, p₂]
            rw [max_eq_left hylt.le, min_eq_right hylt.le,
                max_eq_left (hylt.le.trans hle), min_eq_right (hylt.le.trans hle)]
            have hfac : (1 - x₂) / (1 - y) = ((1 - x₁) / (1 - y)) * s := by
              dsimp [s]
              field_simp [(show (0 : ℝ) < 1 - x₁ by linarith).ne', (sub_pos.mpr hy.2).ne']
            have hr0 : 0 ≤ (1 - x₁) / (1 - y) :=
              div_nonneg (by linarith) (sub_pos.mpr hy.2).le
            have hr1' : (1 - x₁) / (1 - y) ≤ 1 :=
              (div_le_one (sub_pos.mpr hy.2)).mpr (by linarith)
            rw [hfac, Real.mul_rpow hr0 hs0.le,
                show ((1 - x₁) / (1 - y)) ^ α - ((1 - x₁) / (1 - y)) ^ α * s ^ α =
                  ((1 - x₁) / (1 - y)) ^ α * (1 - s ^ α) by ring,
                abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0 _),
                abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hs0.le hs1 hα0))]
            exact (mul_le_of_le_one_left
              (sub_nonneg.mpr (Real.rpow_le_one hs0.le hs1 hα0))
              (Real.rpow_le_one hr0 hr1' hα0)).trans h1sa
          · dsimp [p₁, p₂]
            rw [max_eq_right (hle.trans hygt.le), min_eq_left (hle.trans hygt.le),
                max_eq_right hygt.le, min_eq_left hygt.le]
            have hfac : (1 - y) / (1 - x₁) = ((1 - y) / (1 - x₂)) * s := by
              dsimp [s]
              field_simp [(show (0 : ℝ) < 1 - x₁ by linarith).ne',
                (show (0 : ℝ) < 1 - x₂ by linarith).ne']
            have hr0 : 0 ≤ (1 - y) / (1 - x₂) :=
              div_nonneg (sub_pos.mpr hy.2).le (by linarith)
            have hr1' : (1 - y) / (1 - x₂) ≤ 1 :=
              (div_le_one (by linarith)).mpr (by linarith)
            rw [hfac, Real.mul_rpow hr0 hs0.le, abs_sub_comm,
                show ((1 - y) / (1 - x₂)) ^ α - ((1 - y) / (1 - x₂)) ^ α * s ^ α =
                  ((1 - y) / (1 - x₂)) ^ α * (1 - s ^ α) by ring,
                abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0 _),
                abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hs0.le hs1 hα0))]
            exact (mul_le_of_le_one_left
              (sub_nonneg.mpr (Real.rpow_le_one hs0.le hs1 hα0))
              (Real.rpow_le_one hr0 hr1' hα0)).trans h1sa
        have hrc0 : 0 ≤ r * c₀ := mul_nonneg (by linarith) c₀_pos.le
        rw [show r * c₀ * p₁ * q₁ - r * c₀ * p₂ * q₂ =
          r * c₀ * ((p₁ - p₂) * q₁ + p₂ * (q₁ - q₂)) by ring,
          abs_mul, abs_of_nonneg hrc0]
        have hsum : |(p₁ - p₂) * q₁ + p₂ * (q₁ - q₂)| ≤ (2 + 50 / δ) * (x₂ - x₁) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have b1 : |p₁ - p₂| * |q₁| ≤ (50 / δ) * (x₂ - x₁) :=
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)).trans hp_diff
          have b2 : |p₂| * |q₁ - q₂| ≤ 2 * (x₂ - x₁) :=
            (mul_le_of_le_one_left (abs_nonneg _) hp2_le).trans hq_diff
          linarith
        calc r * c₀ * |(p₁ - p₂) * q₁ + p₂ * (q₁ - q₂)|
            ≤ 6 * ((2 + 50 / δ) * (x₂ - x₁)) :=
              mul_le_mul hrc6 hsum (abs_nonneg _) (by norm_num)
          _ = L * (x₂ - x₁) := by dsimp [L]; ring
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hoff 2
  -- Apply Cauchy-Schwarz to `∫_0^1 (normKer r x₁ y - normKer r x₂ y) * v y`
  have hdiff_eq : normOp r v x₁ - normOp r v x₂ =
      ∫ y in (0 : ℝ)..1, (normKer r x₁ y - normKer r x₂ y) * v y := by
    unfold normOp
    rw [← intervalIntegral.integral_sub (intervalIntegrable_normKer_mul hr1 hv x₁)
      (intervalIntegrable_normKer_mul hr1 hv x₂)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hk_m : Measurable (fun y => normKer r x₁ y - normKer r x₂ y) :=
    ((measurable_normKer r).comp (measurable_const.prodMk measurable_id)).sub
      ((measurable_normKer r).comp (measurable_const.prodMk measurable_id))
  have hk2 : IntervalIntegrable (fun y => (normKer r x₁ y - normKer r x₂ y) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := 144) (hs := measure_Ioc_lt_top.ne))
      (hk_m.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hb : |normKer r x₁ y - normKer r x₂ y| ≤ 12 :=
      (abs_sub _ _).trans (by
        linarith [abs_normKer_le_six hr1 hr10 x₁ y, abs_normKer_le_six hr1 hr10 x₂ y])
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
  have hv2 : IntervalIntegrable (fun y => (v y) ^ 2) volume 0 1 :=
    intervalIntegrable_of_bddContIco (bddContIco_sq hv)
  have hkv : IntervalIntegrable
      (fun y => |(normKer r x₁ y - normKer r x₂ y) * v y|) volume 0 1 := by
    have hsub := (intervalIntegrable_normKer_mul hr1 hv x₁).sub
      (intervalIntegrable_normKer_mul hr1 hv x₂)
    exact (hsub.congr fun y _ => by ring).abs
  rw [hdiff_eq]
  have hcs := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (integral_mul_le_sqrt hk2 hv2 hkv)
  rw [hvn, Real.sqrt_one, mul_one] at hcs
  have hind_int : IntegrableOn ((Icc x₁ x₂).indicator (fun _ => (144 : ℝ))) (Ioc 0 1) volume :=
    (integrableOn_const (C := (144 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Icc
  have hk2_int_le : (∫ y in (0 : ℝ)..1, (normKer r x₁ y - normKer r x₂ y) ^ 2) ≤
      (144 + L ^ 2) * (x₂ - x₁) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hrhs_int : IntegrableOn
        (fun y => L ^ 2 * (x₂ - x₁) ^ 2 + (Icc x₁ x₂).indicator (fun _ => (144 : ℝ)) y)
        (Ioc 0 1) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hind_int
    have hmono : (∫ y in Ioc (0 : ℝ) 1, (normKer r x₁ y - normKer r x₂ y) ^ 2) ≤
        ∫ y in Ioc (0 : ℝ) 1,
          (L ^ 2 * (x₂ - x₁) ^ 2 + (Icc x₁ x₂).indicator (fun _ => (144 : ℝ)) y) := by
      refine setIntegral_mono_ae_restrict hk2.1 hrhs_int ?_
      change ∀ᵐ y : ℝ ∂volume.restrict (Ioc 0 1), _ ≤ _
      rw [ae_restrict_iff' measurableSet_Ioc]
      have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [h1] with y hy hmem
      exact hpt y ⟨hmem.1, lt_of_le_of_ne hmem.2 hy⟩
    have heval : (∫ y in Ioc (0 : ℝ) 1,
        (L ^ 2 * (x₂ - x₁) ^ 2 + (Icc x₁ x₂).indicator (fun _ => (144 : ℝ)) y)) ≤
        L ^ 2 * (x₂ - x₁) ^ 2 + 144 * (x₂ - x₁) := by
      rw [integral_add (integrableOn_const (C := L ^ 2 * (x₂ - x₁) ^ 2)
        (hs := measure_Ioc_lt_top.ne)) hind_int]
      have hc1 : (∫ _y in Ioc (0 : ℝ) 1, L ^ 2 * (x₂ - x₁) ^ 2) = L ^ 2 * (x₂ - x₁) ^ 2 := by
        simp
      have hc2 : (∫ y in Ioc (0 : ℝ) 1, (Icc x₁ x₂).indicator (fun _ => (144 : ℝ)) y) ≤
          144 * (x₂ - x₁) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            measureReal_restrict_apply measurableSet_Icc]
        have hmr : volume.real (Icc x₁ x₂ ∩ Ioc (0 : ℝ) 1) ≤ x₂ - x₁ :=
          (measureReal_mono inter_subset_left measure_Icc_lt_top.ne).trans_eq
            (Real.volume_real_Icc_of_le hle)
        exact (mul_le_mul_of_nonneg_right hmr (by norm_num)).trans_eq (mul_comm _ _)
      linarith
    have hsq_le : (x₂ - x₁) ^ 2 ≤ x₂ - x₁ := by nlinarith
    have : L ^ 2 * (x₂ - x₁) ^ 2 ≤ L ^ 2 * (x₂ - x₁) :=
      mul_le_mul_of_nonneg_left hsq_le (sq_nonneg L)
    linarith
  calc |∫ y in (0 : ℝ)..1, (normKer r x₁ y - normKer r x₂ y) * v y|
      ≤ Real.sqrt ((144 + L ^ 2) * (x₂ - x₁)) := hcs.trans (Real.sqrt_le_sqrt hk2_int_le)
    _ = Real.sqrt (144 + L ^ 2) * Real.sqrt |x₁ - x₂| := by
        rw [Real.sqrt_mul (by positivity), abs_sub_comm, abs_of_nonneg hdx0]

/-- Diagonal Arzelà-Ascoli extraction on `[0, 1)` for uniformly bounded, locally uniformly
Hölder-1/2 sequences. -/
lemma arzela_ascoli_Ico {g : ℕ → ℝ → ℝ}
    (hbdd : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, |g n x| ≤ 6)
    (hhold : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ x₁ ∈ Icc 0 (1 - δ), ∀ x₂ ∈ Icc 0 (1 - δ),
        |g n x₁ - g n x₂| ≤ C * Real.sqrt |x₁ - x₂|) :
    ∃ (σ : ℕ → ℕ) (gLim : ℝ → ℝ), StrictMono σ ∧ BddContIco gLim 6 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun k => g (σ k) x) atTop (nhds (gLim x)) := by
  let D : Type := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < 1}
  have : Nonempty D := ⟨⟨0, by simp⟩⟩
  have : Countable D := Subtype.countable
  obtain ⟨e, he⟩ := exists_surjective_nat D
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ (ψ : ℕ → ℕ) (a : ℝ), StrictMono ψ ∧
        Tendsto (fun k => g (φ (ψ k)) (e m : ℚ)) atTop (nhds a) := by
    intro m φ _
    have hmem : ∀ k, g (φ k) (e m : ℚ) ∈ Icc (-6 : ℝ) 6 := fun k =>
      abs_le.mp (hbdd (φ k) (e m : ℚ) (e m).2)
    obtain ⟨a, _, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨ψ, a, hψ, hlim⟩
  choose ψ aLim hψ hlim using hstep
  let chain : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ ψ m prev.1 prev.2, prev.2.comp (hψ m prev.1 prev.2)⟩
  let σ : ℕ → ℕ := fun k => (chain k).1 k
  have hchain_succ : ∀ m j, (chain (m + 1)).1 j =
      (chain m).1 (ψ m (chain m).1 (chain m).2 j) := fun _ _ => rfl
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
    dsimp only [σ]; rw [hchain_succ]
    have hsm_ψ : StrictMono (ψ k (chain k).1 (chain k).2) := hψ k (chain k).1 (chain k).2
    exact (chain k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hsm_ψ.id_le (k + 1)))
  have htail : ∀ d m : ℕ, ∃ t : ℕ, m + d ≤ t ∧ σ (m + d) = (chain m).1 t := by
    intro d
    induction d with
    | zero => intro m; exact ⟨m, le_rfl, rfl⟩
    | succ d ih =>
        intro m
        obtain ⟨t', ht', heq⟩ := ih (m + 1)
        let prev := chain m
        let t : ℕ := ψ m prev.1 prev.2 t'
        have ht_ge : m + (d + 1) ≤ t := by
          have : t' ≤ t := (hψ m prev.1 prev.2).id_le t'
          omega
        refine ⟨t, ht_ge, ?_⟩
        rw [show m + (d + 1) = m + 1 + d by omega, heq, hchain_succ]
  have hrat_conv : ∀ m : ℕ,
      Tendsto (fun k => g (σ k) (e m : ℚ)) atTop (nhds (aLim m (chain m).1 (chain m).2)) := by
    intro m
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hl := Metric.tendsto_atTop.mp (hlim m (chain m).1 (chain m).2) ε hε
    rcases hl with ⟨N, hN⟩
    refine ⟨max (m + 1) N, fun k hk => ?_⟩
    have hkm : m + 1 ≤ k := (le_max_left _ _).trans hk
    have hkN : N ≤ k := (le_max_right _ _).trans hk
    obtain ⟨t, htk, heq⟩ := htail (k - (m + 1)) (m + 1)
    rw [show m + 1 + (k - (m + 1)) = k by omega] at htk heq
    rw [heq, hchain_succ]
    exact hN t (hkN.trans htk)
  -- Pointwise Cauchy on all `x ∈ Ico 0 1` by 3-ε with rational density + uniform Hölder-1/2
  have hcauchy : ∀ x ∈ Ico (0 : ℝ) 1, ∃ y : ℝ,
      Tendsto (fun k => g (σ k) x) atTop (nhds y) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    let δ : ℝ := (1 - x) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hx.2)
    have hx_sub : x ∈ Icc 0 (1 - δ) := ⟨hx.1, by dsimp [δ]; linarith [hx.2]⟩
    obtain ⟨C, hC, hCh⟩ := hhold δ hδ
    let C₁ : ℝ := C + 1
    have hC₁ : 0 < C₁ := by positivity
    let η : ℝ := min δ ((ε / (3 * C₁)) ^ 2)
    have hη : 0 < η := lt_min hδ (sq_pos_of_pos (div_pos hε (by positivity)))
    obtain ⟨q, hqx, hqhi⟩ := exists_rat_btwn (lt_add_of_pos_right x hη)
    have hq_sub : (q : ℝ) ∈ Icc 0 (1 - δ) :=
      ⟨hx.1.trans hqx.le, by have : η ≤ δ := min_le_left _ _; dsimp [δ] at *; linarith⟩
    have hq_d : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < 1 := ⟨hq_sub.1, by linarith [hq_sub.2]⟩
    obtain ⟨m, hm⟩ := he ⟨q, hq_d⟩
    have hqm : ((e m : D).1 : ℝ) = (q : ℝ) := congrArg (fun z : D => (z.1 : ℝ)) hm
    have hdist_lt : C * Real.sqrt |x - (q : ℝ)| < ε / 3 := by
      have h1 : |x - (q : ℝ)| < (ε / (3 * C₁)) ^ 2 := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqx)]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _)
      have h2 : Real.sqrt |x - (q : ℝ)| ≤ ε / (3 * C₁) :=
        (Real.sqrt_le_sqrt h1.le).trans (by rw [Real.sqrt_sq (by positivity)])
      calc C * Real.sqrt |x - (q : ℝ)|
          ≤ C * (ε / (3 * C₁)) := mul_le_mul_of_nonneg_left h2 hC
        _ < C₁ * (ε / (3 * C₁)) :=
            mul_lt_mul_of_pos_right (by dsimp [C₁]; linarith) (by positivity)
        _ = ε / 3 := by field_simp [hC₁.ne']
    have hqc := Metric.cauchySeq_iff.mp (hrat_conv m).cauchySeq (ε / 3) (by linarith)
    rcases hqc with ⟨N, hN⟩
    refine ⟨N, fun k hk j hj => ?_⟩
    rw [Real.dist_eq]
    have h1 : |g (σ k) x - g (σ k) (q : ℝ)| ≤ C * Real.sqrt |x - (q : ℝ)| :=
      hCh (σ k) x hx_sub (q : ℝ) hq_sub
    have h2 : |g (σ k) (q : ℝ) - g (σ j) (q : ℝ)| < ε / 3 := by
      have := hN k hk j hj; rwa [Real.dist_eq, hqm] at this
    have h3 : |g (σ j) (q : ℝ) - g (σ j) x| ≤ C * Real.sqrt |x - (q : ℝ)| := by
      rw [abs_sub_comm]; exact hCh (σ j) x hx_sub (q : ℝ) hq_sub
    have htri : |g (σ k) x - g (σ j) x| ≤
        |g (σ k) x - g (σ k) (q : ℝ)| + |g (σ k) (q : ℝ) - g (σ j) (q : ℝ)| +
          |g (σ j) (q : ℝ) - g (σ j) x| := by
      have hid : g (σ k) x - g (σ j) x =
          (g (σ k) x - g (σ k) (q : ℝ)) + (g (σ k) (q : ℝ) - g (σ j) (q : ℝ)) +
            (g (σ j) (q : ℝ) - g (σ j) x) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  let gLim : ℝ → ℝ := fun x =>
    if hx : x ∈ Ico (0 : ℝ) 1 then Classical.choose (hcauchy x hx) else 0
  have hgLim_tend : ∀ x ∈ Ico (0 : ℝ) 1,
      Tendsto (fun k => g (σ k) x) atTop (nhds (gLim x)) := fun x hx => by
    dsimp [gLim]; rw [dif_pos hx]; exact Classical.choose_spec (hcauchy x hx)
  refine ⟨σ, gLim, hσ, ⟨by norm_num, ?_, ?_⟩, hgLim_tend⟩
  · -- Continuity of `gLim` on `Ico 0 1` from inherited Hölder-1/2 bound
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ : ℝ := (1 - x) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hx.2)
    obtain ⟨C, hC, hCh⟩ := hhold δ hδ
    let C₁ : ℝ := C + 1
    have hC₁ : 0 < C₁ := by positivity
    let η : ℝ := min δ ((ε / C₁) ^ 2)
    have hη : 0 < η := lt_min hδ (sq_pos_of_pos (div_pos hε hC₁))
    refine ⟨η, hη, fun y hy hdy => ?_⟩
    rw [Real.dist_eq] at hdy ⊢
    have hηδ : η ≤ δ := min_le_left _ _
    have hx_s : x ∈ Icc 0 (1 - δ) := ⟨hx.1, by dsimp [δ]; linarith [hx.2]⟩
    have hy_s : y ∈ Icc 0 (1 - δ) :=
      ⟨hy.1, by have := (abs_lt.mp hdy).2; dsimp [δ] at *; linarith⟩
    have hlim_le : |gLim y - gLim x| ≤ C * Real.sqrt |y - x| :=
      le_of_tendsto (((hgLim_tend y hy).sub (hgLim_tend x hx)).abs)
        (Eventually.of_forall fun k => hCh (σ k) y hy_s x hx_s)
    have hsq_lt : |y - x| ≤ (ε / C₁) ^ 2 := hdy.le.trans (min_le_right _ _)
    have hrt_le : Real.sqrt |y - x| ≤ ε / C₁ :=
      (Real.sqrt_le_sqrt hsq_lt).trans (by rw [Real.sqrt_sq (by positivity)])
    calc |gLim y - gLim x|
        ≤ C * (ε / C₁) := hlim_le.trans (mul_le_mul_of_nonneg_left hrt_le hC)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_right (by dsimp [C₁]; linarith) (div_pos hε hC₁)
      _ = ε := mul_div_cancel₀ ε hC₁.ne'
  · intro x hx
    exact le_of_tendsto (hgLim_tend x hx).abs
      (Eventually.of_forall fun k => hbdd (σ k) x hx)

/-- Existence of a normalized `L²` eigenfunction `(r₀, u₀)` at `c₀`:
`r₀ ∈ [1, 10]`, `u₀` bounded continuous on `[0, 1)`, `∫_0^1 u₀² = 1`, and
`(1 - c₀) u₀(x) = normOp r₀ u₀ x` for all `x ∈ [0, 1)`. -/
lemma exists_normOp_eigenfunction :
    ∃ (r₀ : ℝ) (u₀ : ℝ → ℝ), 1 ≤ r₀ ∧ r₀ ≤ 10 ∧
      BddContIco u₀ (6 / (1 - c₀)) ∧
      (∫ x in (0 : ℝ)..1, (u₀ x) ^ 2) = 1 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, (1 - c₀) * u₀ x = normOp r₀ u₀ x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 100)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 / 100 := fun n =>
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hex : ∀ n : ℕ, ∃ (r : ℝ) (f : ℝ → ℝ),
      Admissible r f ∧ 1 < score (c₀ + ε n) r f := fun n =>
    feasible_of_c₀_lt (lt_add_of_pos_right c₀ (hε_pos n))
  choose rseq fseq hadm hsc using hex
  have hr_mem : ∀ n, rseq n ∈ Icc (1 : ℝ) 10 := fun n => by
    refine ⟨(hadm n).1, ?_⟩
    by_contra hgt
    have hge : 10 ≤ rseq n := (lt_of_not_ge hgt).le
    have hc_hi : c₀ + ε n ≤ 3 / 5 := by
      have h1 : c₀ ≤ 52 / 100 := c₀_le_52
      have h2 : ε n ≤ 1 / 100 := hε_le n
      linarith
    have hle : score (c₀ + ε n) (rseq n) (fseq n) ≤ 9 / 10 :=
      score_le_of_large_r hge (add_pos c₀_pos (hε_pos n)) hc_hi (hadm n)
    have hgt1 : 1 < score (c₀ + ε n) (rseq n) (fseq n) := hsc n
    linarith
  obtain ⟨r₀, hr₀, ρ, hρ, hr_tend⟩ := isCompact_Icc.tendsto_subseq hr_mem
  let useq : ℕ → ℝ → ℝ := fun n x =>
    if x ∈ Icc (0 : ℝ) 1 then Real.sqrt (weight (rseq (ρ n)) x) * fseq (ρ n) x else 0
  have hu_bc : ∀ n, ∃ B, BddContIco (useq n) B := fun n => by
    have hfc := (hadm (ρ n)).2.1
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    refine ⟨max M 0, le_max_right _ _, ?_, fun x hx => ?_⟩
    · have hc : ContinuousOn
          (fun x => Real.sqrt (weight (rseq (ρ n)) x) * fseq (ρ n) x) (Ico 0 1) :=
        ((Real.continuous_sqrt.comp_continuousOn
          (continuousOn_weight (hr_mem (ρ n)).1)).mul hfc).mono Ico_subset_Icc_self
      exact hc.congr fun x hx => if_pos (Ico_subset_Icc_self hx)
    · dsimp [useq]
      rw [if_pos (Ico_subset_Icc_self hx), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hw1 : Real.sqrt (weight (rseq (ρ n)) x) ≤ 1 :=
        Real.sqrt_le_one.mpr (weight_le_one (hr_mem (ρ n)).1 (Ico_subset_Icc_self hx))
      have hfm : |fseq (ρ n) x| ≤ max M 0 :=
        (by simpa [Real.norm_eq_abs] using hM x (Ico_subset_Icc_self hx) : |fseq (ρ n) x| ≤ M).trans
          (le_max_left M 0)
      exact (mul_le_mul hw1 hfm (abs_nonneg _) zero_le_one).trans (one_mul _).le
  choose Bu hBu using hu_bc
  have hu_norm : ∀ n, (∫ x in (0 : ℝ)..1, (useq n x) ^ 2) = 1 := fun n => by
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans (hadm (ρ n)).2.2.2.2
    rw [uIcc_of_le zero_le_one] at hx
    dsimp [useq]; rw [if_pos hx, mul_pow, Real.sq_sqrt (weight_nonneg hx.2)]
  let gseq : ℕ → ℝ → ℝ := fun n => normOp (rseq (ρ n)) (useq n)
  have hdefect : ∀ n,
      (∫ x in (0 : ℝ)..1, (gseq n x - (1 - c₀) * useq n x) ^ 2) ≤ 11 * ε (ρ n) := fun n => by
    have hrn := hr_mem (ρ n)
    have hfn := (hadm (ρ n)).2.2.2.2
    have hfc := (hadm (ρ n)).2.1
    have hle_c : c₀ ≤ c₀ + ε (ρ n) := le_add_of_nonneg_right (hε_pos (ρ n)).le
    have hup := (score_sub_bounds hrn.1 hle_c hfc).2
    rw [hfn, mul_one, add_sub_cancel_left] at hup
    have hsc0 : 1 - 11 * ε (ρ n) ≤ score c₀ (rseq (ρ n)) (fseq (ρ n)) := by
      have : ε (ρ n) * (1 + rseq (ρ n)) ≤ 11 * ε (ρ n) := by
        nlinarith [hrn.2, hε_pos (ρ n)]
      linarith [hsc (ρ n)]
    have hquad_eq : (∫ x in (0 : ℝ)..1, useq n x * gseq n x) =
        score c₀ (rseq (ρ n)) (fseq (ρ n)) - c₀ := by
      rw [← normOp_quad_sqrt_weight hrn.1 hfc]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      dsimp [useq, gseq]
      rw [if_pos hx]
      congr 1
      unfold normOp
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      dsimp only; rw [if_pos hy]
    have hpsd := normOp_sub_sq_le hrn.1 (hBu n) (hu_norm n)
    change (∫ x in (0 : ℝ)..1, (gseq n x - (1 - c₀) * useq n x) ^ 2) ≤ _ at hpsd
    rw [hquad_eq] at hpsd
    have hgap : 1 - c₀ - (score c₀ (rseq (ρ n)) (fseq (ρ n)) - c₀) ≤ 11 * ε (ρ n) := by
      linarith
    have h1c : 1 - c₀ ≤ 1 := by linarith [c₀_pos]
    calc (∫ x in (0 : ℝ)..1, (gseq n x - (1 - c₀) * useq n x) ^ 2)
        ≤ (1 - c₀) * (11 * ε (ρ n)) :=
          hpsd.trans (mul_le_mul_of_nonneg_left hgap one_sub_c₀_pos.le)
      _ ≤ 1 * (11 * ε (ρ n)) :=
          mul_le_mul_of_nonneg_right h1c (mul_nonneg (by norm_num) (hε_pos (ρ n)).le)
      _ = 11 * ε (ρ n) := one_mul _
  have hg_bdd : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, |gseq n x| ≤ 6 := fun n x _ => by
    have h := abs_normOp_le_sqrt (hr_mem (ρ n)).1 (hBu n) x
    rw [hu_norm n, Real.sqrt_one, mul_one] at h
    exact h.trans (by nlinarith [(hr_mem (ρ n)).2, c₀_le_52, c₀_pos])
  have hg_hold : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ x₁ ∈ Icc 0 (1 - δ), ∀ x₂ ∈ Icc 0 (1 - δ),
        |gseq n x₁ - gseq n x₂| ≤ C * Real.sqrt |x₁ - x₂| := fun δ hδ =>
    ⟨Real.sqrt (144 + (12 + 300 / δ) ^ 2), Real.sqrt_nonneg _, fun n x₁ hx₁ x₂ hx₂ =>
      normOp_holder_on (hr_mem (ρ n)).1 (hr_mem (ρ n)).2 (hBu n) (hu_norm n) hδ hx₁ hx₂⟩
  obtain ⟨σ, gLim, hσ, hgLim, hg_tend⟩ := arzela_ascoli_Ico hg_bdd hg_hold
  let u₀ : ℝ → ℝ := fun x => gLim x / (1 - c₀)
  have hu₀ : BddContIco u₀ (6 / (1 - c₀)) :=
    ⟨div_nonneg (by norm_num) one_sub_c₀_pos.le, hgLim.2.1.div_const _, fun x hx => by
      dsimp [u₀]; rw [abs_div, abs_of_pos one_sub_c₀_pos]
      exact div_le_div_of_nonneg_right (hgLim.2.2 x hx) one_sub_c₀_pos.le⟩
  refine ⟨r₀, u₀, hr₀.1, hr₀.2, hu₀, ?_, ?_⟩
  -- Common `L²` convergence `∫_0^1 (useq (σ k) - u₀)² → 0`
  all_goals
    have hae_ioo : ∀ᵐ z : ℝ ∂volume.restrict (Ioc 0 1), z ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have h1 : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [h1] with z hz hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hz⟩
    have hg_bc : ∀ n, BddContIco (gseq n) (rseq (ρ n) * c₀ * Bu n) :=
      fun n => bddContIco_normOp (hr_mem (ρ n)).1 (hBu n)
    have hg_l2 : Tendsto (fun k => ∫ x in (0 : ℝ)..1, (gseq (σ k) x - gLim x) ^ 2)
        atTop (nhds 0) := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      rw [show (nhds (0 : ℝ)) = nhds (∫ _x in Ioc (0 : ℝ) 1, (0 : ℝ)) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (144 : ℝ)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun k =>
          (((intervalIntegrable_of_bddContIco (hg_bc (σ k))).1.aestronglyMeasurable.sub
            (intervalIntegrable_of_bddContIco hgLim).1.aestronglyMeasurable).pow 2)
      · exact Eventually.of_forall fun k => by
          filter_upwards [hae_ioo] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hb : |gseq (σ k) x - gLim x| ≤ 12 :=
            (abs_sub _ _).trans (by
              linarith [hg_bdd (σ k) x ⟨hx.1.le, hx.2⟩, hgLim.2.2 x ⟨hx.1.le, hx.2⟩])
          exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards [hae_ioo] with x hx
        have ht := ((hg_tend x ⟨hx.1.le, hx.2⟩).sub_const (gLim x)).pow 2
        simpa using ht
    have hε_tend : Tendsto (fun k => 11 * ε (ρ (σ k))) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => 11 * (1 / ((m : ℝ) + 100))) atTop (nhds 0) := by
        have hd : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 100)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa using hd.const_mul (11 : ℝ)
      exact h1.comp (hρ.tendsto_atTop.comp hσ.tendsto_atTop)
    have hu_l2 : Tendsto (fun k => ∫ x in (0 : ℝ)..1, (useq (σ k) x - u₀ x) ^ 2)
        atTop (nhds 0) := by
      have hup_t : Tendsto (fun k => (2 / (1 - c₀) ^ 2) *
          (11 * ε (ρ (σ k)) + ∫ x in (0 : ℝ)..1, (gseq (σ k) x - gLim x) ^ 2))
          atTop (nhds 0) := by
        simpa using (hε_tend.add hg_l2).const_mul (2 / (1 - c₀) ^ 2)
      refine squeeze_zero
        (fun k => intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ => sq_nonneg _)
        (fun k => ?_) hup_t
      have hdiff_bc : ∀ {p q : ℝ → ℝ} {Bp Bq : ℝ}, BddContIco p Bp → BddContIco q Bq →
          IntervalIntegrable (fun x => (p x - q x) ^ 2) volume 0 1 := fun hp hq =>
        intervalIntegrable_of_bddContIco (bddContIco_sq
          ⟨add_nonneg hp.1 hq.1, hp.2.1.sub hq.2.1, fun x hx =>
            (abs_sub _ _).trans (add_le_add (hp.2.2 x hx) (hq.2.2 x hx))⟩)
      have hi_u := hdiff_bc (hBu (σ k)) hu₀
      have hi_d := hdiff_bc (hg_bc (σ k))
        (q := fun x => (1 - c₀) * useq (σ k) x)
        (Bq := (1 - c₀) * Bu (σ k)) ⟨mul_nonneg one_sub_c₀_pos.le (hBu (σ k)).1,
          continuousOn_const.mul (hBu (σ k)).2.1, fun x hx => by
            rw [abs_mul, abs_of_pos one_sub_c₀_pos]
            exact mul_le_mul_of_nonneg_left ((hBu (σ k)).2.2 x hx) one_sub_c₀_pos.le⟩
      have hi_g := hdiff_bc (hg_bc (σ k)) hgLim
      have hpt_le : (∫ x in (0 : ℝ)..1, (useq (σ k) x - u₀ x) ^ 2) ≤
          (2 / (1 - c₀) ^ 2) *
            ((∫ x in (0 : ℝ)..1, (gseq (σ k) x - (1 - c₀) * useq (σ k) x) ^ 2) +
              (∫ x in (0 : ℝ)..1, (gseq (σ k) x - gLim x) ^ 2)) := by
        rw [← intervalIntegral.integral_add hi_d hi_g, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (μ := volume) zero_le_one hi_u
          ((hi_d.add hi_g).const_mul _) fun x _ => ?_
        have hne : (1 - c₀) ≠ 0 := one_sub_c₀_pos.ne'
        have hid : useq (σ k) x - u₀ x =
            ((gseq (σ k) x - gLim x) - (gseq (σ k) x - (1 - c₀) * useq (σ k) x)) / (1 - c₀) := by
          dsimp [u₀]; field_simp [hne]; ring
        rw [hid, div_pow]
        have h2sq : ((gseq (σ k) x - gLim x) - (gseq (σ k) x - (1 - c₀) * useq (σ k) x)) ^ 2 ≤
            2 * ((gseq (σ k) x - (1 - c₀) * useq (σ k) x) ^ 2 +
              (gseq (σ k) x - gLim x) ^ 2) := by
          nlinarith [sq_nonneg
            ((gseq (σ k) x - gLim x) + (gseq (σ k) x - (1 - c₀) * useq (σ k) x))]
        calc _ ≤ 2 * ((gseq (σ k) x - (1 - c₀) * useq (σ k) x) ^ 2 +
                  (gseq (σ k) x - gLim x) ^ 2) / (1 - c₀) ^ 2 :=
              div_le_div_of_nonneg_right h2sq (sq_nonneg _)
          _ = _ := by ring
      exact hpt_le.trans (mul_le_mul_of_nonneg_left
        (add_le_add (hdefect (σ k)) le_rfl) (by positivity))
  · -- Goal 1: `∫_0^1 (u₀ x)² = 1`
    set I₀ := ∫ x in (0 : ℝ)..1, (u₀ x) ^ 2
    have hI₀_nn : 0 ≤ I₀ := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      fun _ _ => sq_nonneg _
    have hdiff_t : Tendsto (fun _ : ℕ => |(1 : ℝ) - I₀|) atTop (nhds 0) := by
      have hup_t : Tendsto
          (fun k => Real.sqrt (∫ x in (0 : ℝ)..1, (useq (σ k) x - u₀ x) ^ 2) *
            Real.sqrt (2 * (1 + I₀))) atTop (nhds 0) := by
        have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp hu_l2).mul_const
          (Real.sqrt (2 * (1 + I₀)))
        simpa using hs
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hup_t
      have hiu := intervalIntegrable_of_bddContIco (bddContIco_sq (hBu (σ k)))
      have hi0 := intervalIntegrable_of_bddContIco (bddContIco_sq hu₀)
      have hsub_bc : BddContIco (fun x => useq (σ k) x - u₀ x) (Bu (σ k) + 6 / (1 - c₀)) :=
        ⟨add_nonneg (hBu (σ k)).1 hu₀.1, (hBu (σ k)).2.1.sub hu₀.2.1, fun x hx =>
          (abs_sub _ _).trans (add_le_add ((hBu (σ k)).2.2 x hx) (hu₀.2.2 x hx))⟩
      have hadd_bc : BddContIco (fun x => useq (σ k) x + u₀ x) (Bu (σ k) + 6 / (1 - c₀)) :=
        ⟨add_nonneg (hBu (σ k)).1 hu₀.1, (hBu (σ k)).2.1.add hu₀.2.1, fun x hx =>
          (abs_add_le _ _).trans (add_le_add ((hBu (σ k)).2.2 x hx) (hu₀.2.2 x hx))⟩
      have h1eq : (1 : ℝ) - I₀ =
          ∫ x in (0 : ℝ)..1, (useq (σ k) x - u₀ x) * (useq (σ k) x + u₀ x) := by
        have hsub_eq : (∫ x in (0 : ℝ)..1, (useq (σ k) x) ^ 2) - I₀ =
            ∫ x in (0 : ℝ)..1, (useq (σ k) x - u₀ x) * (useq (σ k) x + u₀ x) := by
          rw [← intervalIntegral.integral_sub hiu hi0]
          exact intervalIntegral.integral_congr fun x _ => by ring
        rwa [hu_norm (σ k)] at hsub_eq
      rw [h1eq]
      have hprod_i : IntervalIntegrable
          (fun x => |(useq (σ k) x - u₀ x) * (useq (σ k) x + u₀ x)|) volume 0 1 :=
        (intervalIntegrable_of_bddContIco ⟨mul_nonneg hsub_bc.1 hadd_bc.1,
          hsub_bc.2.1.mul hadd_bc.2.1, fun x hx => by
            change |(useq (σ k) x - u₀ x) * (useq (σ k) x + u₀ x)| ≤ _
            rw [abs_mul]
            exact mul_le_mul (hsub_bc.2.2 x hx) (hadd_bc.2.2 x hx)
              (abs_nonneg _) hsub_bc.1⟩).abs
      have hcs := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (integral_mul_le_sqrt
          (intervalIntegrable_of_bddContIco (bddContIco_sq hsub_bc))
          (intervalIntegrable_of_bddContIco (bddContIco_sq hadd_bc)) hprod_i)
      have hadd_le : (∫ x in (0 : ℝ)..1, (useq (σ k) x + u₀ x) ^ 2) ≤ 2 * (1 + I₀) := by
        calc (∫ x in (0 : ℝ)..1, (useq (σ k) x + u₀ x) ^ 2)
            ≤ ∫ x in (0 : ℝ)..1, 2 * ((useq (σ k) x) ^ 2 + (u₀ x) ^ 2) :=
              intervalIntegral.integral_mono_on (μ := volume) zero_le_one
                (intervalIntegrable_of_bddContIco (bddContIco_sq hadd_bc))
                ((hiu.add hi0).const_mul 2)
                fun x _ => by nlinarith [sq_nonneg (useq (σ k) x - u₀ x)]
          _ = 2 * (1 + I₀) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hiu hi0,
                  hu_norm (σ k)]
      exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hadd_le) (Real.sqrt_nonneg _))
    have h0 : |(1 : ℝ) - I₀| = 0 := tendsto_nhds_unique tendsto_const_nhds hdiff_t
    linarith [abs_eq_zero.mp h0]
  · -- Goal 2: `(1 - c₀) * u₀ x = normOp r₀ u₀ x` for all `x ∈ [0, 1)`
    intro x hx
    have hlhs : (1 - c₀) * u₀ x = gLim x := mul_div_cancel₀ _ one_sub_c₀_pos.ne'
    rw [hlhs]
    have hrk_t : Tendsto (fun k => rseq (ρ (σ k))) atTop (nhds r₀) :=
      hr_tend.comp hσ.tendsto_atTop
    have hker_l2 : Tendsto
        (fun k => ∫ y in (0 : ℝ)..1, (normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) ^ 2)
        atTop (nhds 0) := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      rw [show (nhds (0 : ℝ)) = nhds (∫ _y in Ioc (0 : ℝ) 1, (0 : ℝ)) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (144 : ℝ)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun k =>
          ((((measurable_normKer _).comp (measurable_const.prodMk measurable_id)).sub
            ((measurable_normKer _).comp (measurable_const.prodMk measurable_id))).pow_const
            2).aestronglyMeasurable
      · exact Eventually.of_forall fun k => by
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hb : |normKer (rseq (ρ (σ k))) x y - normKer r₀ x y| ≤ 12 :=
            (abs_sub _ _).trans (by
              linarith [abs_normKer_le_six (hr_mem (ρ (σ k))).1 (hr_mem (ρ (σ k))).2 x y,
                abs_normKer_le_six hr₀.1 hr₀.2 x y])
          exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards [hae_ioo] with y hy
        have hpos_rat : 0 < (1 - max x y) / (1 - min x y) :=
          div_pos (sub_pos.mpr (max_lt hx.2 hy.2))
            (sub_pos.mpr (min_lt_iff.mpr (Or.inl hx.2)))
        have hrc : Continuous (fun r' : ℝ =>
            r' * c₀ * ((1 - max x y) / (1 - min x y)) ^ ((r' ^ 2 - 1) / 2) *
              Real.sinc (Real.pi * c₀ * (x - y))) :=
          ((continuous_id.mul continuous_const).mul
            (continuous_const.rpow
              (((continuous_pow 2).sub continuous_const).div_const 2)
              fun _ => Or.inl hpos_rat.ne')).mul continuous_const
        have hkt : Tendsto (fun k => normKer (rseq (ρ (σ k))) x y)
            atTop (nhds (normKer r₀ x y)) := by
          have ht := (hrc.continuousAt (x := r₀)).tendsto.comp hrk_t
          rw [normKer, if_pos ⟨hx.2, hy.2⟩]
          exact ht.congr fun k => (if_pos ⟨hx.2, hy.2⟩).symm
        simpa using (hkt.sub_const (normKer r₀ x y)).pow 2
    have hgk_to_op : Tendsto (fun k => gseq (σ k) x) atTop (nhds (normOp r₀ u₀ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hup_t : Tendsto (fun k =>
          Real.sqrt (∫ y in (0 : ℝ)..1, (normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) ^ 2) +
            6 * Real.sqrt (∫ y in (0 : ℝ)..1, (useq (σ k) y - u₀ y) ^ 2))
          atTop (nhds 0) := by
        have t1 := Real.continuous_sqrt.continuousAt.tendsto.comp hker_l2
        have t2 := (Real.continuous_sqrt.continuousAt.tendsto.comp hu_l2).const_mul 6
        simpa using t1.add t2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hup_t
      rw [Real.norm_eq_abs]
      have hsplit : gseq (σ k) x - normOp r₀ u₀ x =
          (∫ y in (0 : ℝ)..1,
            (normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) * useq (σ k) y) +
          normOp r₀ (fun y => useq (σ k) y - u₀ y) x := by
        dsimp [gseq, normOp]
        have i1 := intervalIntegrable_normKer_mul (hr_mem (ρ (σ k))).1 (hBu (σ k)) x
        have i2 := intervalIntegrable_normKer_mul hr₀.1 (hBu (σ k)) x
        have i3 := intervalIntegrable_normKer_mul hr₀.1 hu₀ x
        have e1 : (∫ y in (0 : ℝ)..1,
              (normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) * useq (σ k) y) =
            (∫ y in (0 : ℝ)..1, normKer (rseq (ρ (σ k))) x y * useq (σ k) y) -
              (∫ y in (0 : ℝ)..1, normKer r₀ x y * useq (σ k) y) := by
          rw [← intervalIntegral.integral_sub i1 i2]
          exact intervalIntegral.integral_congr fun y _ => by ring
        have e2 : (∫ y in (0 : ℝ)..1, normKer r₀ x y * (useq (σ k) y - u₀ y)) =
            (∫ y in (0 : ℝ)..1, normKer r₀ x y * useq (σ k) y) -
              (∫ y in (0 : ℝ)..1, normKer r₀ x y * u₀ y) := by
          rw [← intervalIntegral.integral_sub i2 i3]
          exact intervalIntegral.integral_congr fun y _ => by ring
        linarith
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have hkm : Measurable (fun y => normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) :=
          ((measurable_normKer _).comp (measurable_const.prodMk measurable_id)).sub
            ((measurable_normKer _).comp (measurable_const.prodMk measurable_id))
        have hk2 : IntervalIntegrable
            (fun y => (normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) ^ 2) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          refine Integrable.mono' (integrableOn_const (C := 144) (hs := measure_Ioc_lt_top.ne))
            (hkm.pow_const 2).aestronglyMeasurable ?_
          filter_upwards with y
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hb : |normKer (rseq (ρ (σ k))) x y - normKer r₀ x y| ≤ 12 :=
            (abs_sub _ _).trans (by
              linarith [abs_normKer_le_six (hr_mem (ρ (σ k))).1 (hr_mem (ρ (σ k))).2 x y,
                abs_normKer_le_six hr₀.1 hr₀.2 x y])
          exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
        have hku : IntervalIntegrable
            (fun y => |(normKer (rseq (ρ (σ k))) x y - normKer r₀ x y) * useq (σ k) y|)
            volume 0 1 :=
          (((intervalIntegrable_normKer_mul (hr_mem (ρ (σ k))).1 (hBu (σ k)) x).sub
            (intervalIntegrable_normKer_mul hr₀.1 (hBu (σ k)) x)).congr
            fun y _ => by ring).abs
        have hcs := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
          (integral_mul_le_sqrt hk2
            (intervalIntegrable_of_bddContIco (bddContIco_sq (hBu (σ k)))) hku)
        rwa [hu_norm (σ k), Real.sqrt_one, mul_one] at hcs
      · have hsub_bc : BddContIco (fun y => useq (σ k) y - u₀ y) (Bu (σ k) + 6 / (1 - c₀)) :=
          ⟨add_nonneg (hBu (σ k)).1 hu₀.1, (hBu (σ k)).2.1.sub hu₀.2.1, fun y hy =>
            (abs_sub _ _).trans (add_le_add ((hBu (σ k)).2.2 y hy) (hu₀.2.2 y hy))⟩
        exact (abs_normOp_le_sqrt hr₀.1 hsub_bc x).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [hr₀.2, c₀_le_52, c₀_pos])
            (Real.sqrt_nonneg _))
    exact tendsto_nhds_unique (hg_tend x hx) hgk_to_op

/-- Bootstrap of any `|f(x)| ≤ C (1 - x)^{-a/2}` solution of the Fredholm equation to a uniform
bound `|f(x)| ≤ M` on `[0, 1)` in `⌈(2/3) a⌉` steps of exponent gain `3/4`. -/
lemma bootstrap_fredholm_bound {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Ico 0 1))
    (hineq : ∀ x ∈ Ico (0 : ℝ) 1,
      (∀ b ∈ Ico x 1, IntervalIntegrable (fun y => (1 - y) ^ a * |f y|) volume x b) →
      |f x| ≤ K * ((∫ y in (0 : ℝ)..x, |f y|) +
        (1 - x) ^ (-a) * ∫ y in x..1, (1 - y) ^ a * |f y|)) :
    ∀ (n : ℕ) (β : ℝ), 0 ≤ β → β ≤ a / 2 → β ≤ (3 / 4) * (n : ℝ) →
      (∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) 1, |f x| ≤ C * (1 - x) ^ (-β)) →
      ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Ico (0 : ℝ) 1, |f x| ≤ M := by
  intro n
  induction n with
  | zero =>
      intro β hβ0 _ hβn ⟨C, hC, hfC⟩
      have hβz : β = 0 := by simp at hβn; linarith
      refine ⟨C, hC, fun x hx => ?_⟩
      simpa [hβz] using hfC x hx
  | succ n ih =>
      intro β hβ0 hβa hβn ⟨C, hC, hfC⟩
      have hsub_int : ∀ x ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico x 1,
          IntervalIntegrable (fun y => (1 - y) ^ a * |f y|) volume x b := fun x hx b hb =>
        (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr ha).mul
          (hfc.abs.mono fun y hy => ⟨hx.1.trans hy.1, hy.2.trans_lt
            hb.2⟩)).intervalIntegrable_of_Icc
          hb.1
      have htail_bd : ∀ x ∈ Ico (0 : ℝ) 1,
          (1 - x) ^ (-a) * (∫ y in x..1, (1 - y) ^ a * |f y|) ≤ C * (1 - x) ^ (1 - β) := by
        intro x hx
        have hxp : 0 < 1 - x := sub_pos.mpr hx.2
        have hab : -1 < a - β := by linarith
        have hab1 : 1 ≤ a - β + 1 := by linarith
        have hmaj : IntervalIntegrable (fun y => C * (1 - y) ^ (a - β)) volume x 1 := by
          have hc : ContinuousOn (fun y => C * (1 - y) ^ (a - β)) (Icc x 1) :=
            continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ => Or.inr (by linarith))
          exact hc.intervalIntegrable_of_Icc hx.2.le
        have hf_ii : IntervalIntegrable (fun y => (1 - y) ^ a * |f y|) volume x 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le]
          have hcm : ContinuousOn (fun y => (1 - y) ^ a * |f y|) (Ioo x 1) :=
            (((continuous_const.sub continuous_id).continuousOn.rpow_const
              fun _ _ => Or.inr ha).mul
              (hfc.abs.mono fun y hy => ⟨hx.1.trans hy.1.le, hy.2⟩))
          refine Integrable.mono' (hmaj.1.mono_set Ioo_subset_Ioc_self)
            (hcm.aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          have hyp : 0 < 1 - y := sub_pos.mpr hy.2
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hyp a), abs_abs]
          calc (1 - y) ^ a * |f y|
              ≤ (1 - y) ^ a * (C * (1 - y) ^ (-β)) :=
                mul_le_mul_of_nonneg_left (hfC y ⟨hx.1.trans hy.1.le, hy.2⟩)
                  (Real.rpow_nonneg hyp.le a)
            _ = C * (1 - y) ^ (a - β) := by
                rw [mul_left_comm, ← Real.rpow_add hyp, ← sub_eq_add_neg]
        have hint_le : (∫ y in x..1, (1 - y) ^ a * |f y|) ≤
            C * (1 - x) ^ (a - β + 1) := by
          calc (∫ y in x..1, (1 - y) ^ a * |f y|)
              ≤ ∫ y in x..1, C * (1 - y) ^ (a - β) := by
                rw [intervalIntegral.integral_of_le hx.2.le,
                    intervalIntegral.integral_of_le hx.2.le]
                refine setIntegral_mono_ae_restrict hf_ii.1 hmaj.1 ?_
                change ∀ᵐ y : ℝ ∂volume.restrict (Ioc x 1), _ ≤ _
                rw [ae_restrict_iff' measurableSet_Ioc]
                have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
                filter_upwards [h1] with y hy hmem
                have hyl : y < 1 := lt_of_le_of_ne hmem.2 hy
                have hyp : 0 < 1 - y := sub_pos.mpr hyl
                calc (1 - y) ^ a * |f y|
                    ≤ (1 - y) ^ a * (C * (1 - y) ^ (-β)) :=
                      mul_le_mul_of_nonneg_left (hfC y ⟨hx.1.trans hmem.1.le, hyl⟩)
                        (Real.rpow_nonneg hyp.le a)
                  _ = C * (1 - y) ^ (a - β) := by
                      rw [mul_left_comm, ← Real.rpow_add hyp, ← sub_eq_add_neg]
            _ = C * ((1 - x) ^ (a - β + 1) / (a - β + 1)) := by
                rw [intervalIntegral.integral_const_mul,
                    integral_one_sub_rpow hab hx.2.le le_rfl, sub_self,
                    Real.zero_rpow (by linarith), sub_zero]
            _ ≤ C * (1 - x) ^ (a - β + 1) :=
                mul_le_mul_of_nonneg_left
                  (div_le_self (Real.rpow_nonneg hxp.le _) hab1) hC.le
        calc (1 - x) ^ (-a) * (∫ y in x..1, (1 - y) ^ a * |f y|)
            ≤ (1 - x) ^ (-a) * (C * (1 - x) ^ (a - β + 1)) :=
              mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hxp.le _)
          _ = C * (1 - x) ^ (1 - β) := by
              rw [mul_left_comm, ← Real.rpow_add hxp]; congr 1; ring
      by_cases hle : β ≤ 3 / 4
      · -- Terminal step: `|f x| ≤ 5 K C` on `[0, 1)`
        refine ⟨5 * K * C, by positivity, fun x hx => ?_⟩
        have hxp : 0 < 1 - x := sub_pos.mpr hx.2
        have hhead : (∫ y in (0 : ℝ)..x, |f y|) ≤ 4 * C := by
          have hfi : IntervalIntegrable (fun y => |f y|) volume 0 x :=
            (hfc.abs.mono fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩).intervalIntegrable_of_Icc hx.1
          have hgi : IntervalIntegrable (fun y => C * (1 - y) ^ (-(3 / 4 : ℝ))) volume 0 x :=
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
              fun y hy => Or.inl (sub_ne_zero.mpr (hy.2.trans_lt
                hx.2).ne'))).intervalIntegrable_of_Icc
              hx.1
          calc (∫ y in (0 : ℝ)..x, |f y|)
              ≤ ∫ y in (0 : ℝ)..x, C * (1 - y) ^ (-(3 / 4 : ℝ)) :=
                intervalIntegral.integral_mono_on (μ := volume) hx.1 hfi hgi fun y hy => by
                  have hyp : 0 < 1 - y := sub_pos.mpr (hy.2.trans_lt hx.2)
                  have hy1 : 1 - y ≤ 1 := by linarith [hy.1]
                  exact (hfC y ⟨hy.1, hy.2.trans_lt hx.2⟩).trans
                    (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_ge hyp hy1 (by linarith)) hC.le)
            _ = C * ((1 - (1 - x) ^ (1 / 4 : ℝ)) / (1 / 4 : ℝ)) := by
                rw [intervalIntegral.integral_const_mul,
                    integral_one_sub_rpow (by norm_num) hx.1 hx.2.le]
                norm_num
            _ ≤ 4 * C := by
                have hnn : 0 ≤ (1 - x) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hxp.le _
                nlinarith
        have htail : (1 - x) ^ (-a) * (∫ y in x..1, (1 - y) ^ a * |f y|) ≤ C :=
          (htail_bd x hx).trans
            (mul_le_of_le_one_right hC.le
              (Real.rpow_le_one hxp.le (by linarith [hx.1]) (by linarith)))
        calc |f x| ≤ K * (4 * C + C) :=
              (hineq x hx (hsub_int x hx)).trans
                (mul_le_mul_of_nonneg_left (add_le_add hhead htail) hK.le)
          _ = 5 * K * C := by ring
      · -- Inductive step: reduce `β` to `β' = β - 3/4 > 0`
        replace hle : 3 / 4 < β := lt_of_not_ge hle
        let β' : ℝ := β - 3 / 4
        have hβ'0 : 0 < β' := by dsimp [β']; linarith
        refine ih β' hβ'0.le (by dsimp [β']; linarith)
          (by dsimp [β']; push_cast at hβn; linarith) ?_
        refine ⟨K * C * (1 / β' + 1), by positivity, fun x hx => ?_⟩
        have hxp : 0 < 1 - x := sub_pos.mpr hx.2
        have hx1 : 1 - x ≤ 1 := by linarith [hx.1]
        have hhead : (∫ y in (0 : ℝ)..x, |f y|) ≤ (C / β') * (1 - x) ^ (-β') := by
          have hfi : IntervalIntegrable (fun y => |f y|) volume 0 x :=
            (hfc.abs.mono fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩).intervalIntegrable_of_Icc hx.1
          have hgi : IntervalIntegrable (fun y => C * (1 - y) ^ (-β' - 1)) volume 0 x :=
            (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
              fun y hy => Or.inl (sub_ne_zero.mpr (hy.2.trans_lt
                hx.2).ne'))).intervalIntegrable_of_Icc
              hx.1
          have hftc : (∫ y in (0 : ℝ)..x, (1 - y) ^ (-β' - 1)) =
              ((1 - x) ^ (-β') - 1) / β' := by
            have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x,
                HasDerivAt (fun t : ℝ => (1 - t) ^ (-β') / β')
                  ((1 - y) ^ (-β' - 1)) y := fun y hy => by
              rw [uIcc_of_le hx.1] at hy
              have hyp : 0 < 1 - y := sub_pos.mpr (hy.2.trans_lt hx.2)
              have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
                simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
              have hr := (Real.hasDerivAt_rpow_const (p := -β') (Or.inl hyp.ne')).comp y hs
              refine (hr.div_const β').congr_deriv ?_
              field_simp [hβ'0.ne']
            have hi : IntervalIntegrable (fun y => (1 - y) ^ (-β' - 1)) volume 0 x :=
              ((continuousOn_const.sub continuousOn_id).rpow_const
                fun y hy => Or.inl (sub_ne_zero.mpr (hy.2.trans_lt
                  hx.2).ne')).intervalIntegrable_of_Icc hx.1
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
            simp [sub_div]
          calc (∫ y in (0 : ℝ)..x, |f y|)
              ≤ ∫ y in (0 : ℝ)..x, C * (1 - y) ^ (-β' - 1) :=
                intervalIntegral.integral_mono_on (μ := volume) hx.1 hfi hgi fun y hy => by
                  have hyp : 0 < 1 - y := sub_pos.mpr (hy.2.trans_lt hx.2)
                  have hy1 : 1 - y ≤ 1 := by linarith [hy.1]
                  exact (hfC y ⟨hy.1, hy.2.trans_lt hx.2⟩).trans
                    (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_ge hyp hy1 (by dsimp [β']; linarith)) hC.le)
            _ = C * (((1 - x) ^ (-β') - 1) / β') := by
                rw [intervalIntegral.integral_const_mul, hftc]
            _ ≤ (C / β') * (1 - x) ^ (-β') := by
                have : ((1 - x) ^ (-β') - 1) / β' ≤ (1 - x) ^ (-β') / β' :=
                  div_le_div_of_nonneg_right (by linarith) hβ'0.le
                calc C * (((1 - x) ^ (-β') - 1) / β')
                    ≤ C * ((1 - x) ^ (-β') / β') := mul_le_mul_of_nonneg_left this hC.le
                  _ = (C / β') * (1 - x) ^ (-β') := by ring
        have htail : (1 - x) ^ (-a) * (∫ y in x..1, (1 - y) ^ a * |f y|) ≤
            C * (1 - x) ^ (-β') :=
          (htail_bd x hx).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hxp hx1 (by dsimp [β']; linarith)) hC.le)
        calc |f x| ≤ K * ((C / β') * (1 - x) ^ (-β') + C * (1 - x) ^ (-β')) :=
              (hineq x hx (hsub_int x hx)).trans
                (mul_le_mul_of_nonneg_left (add_le_add hhead htail) hK.le)
          _ = K * C * (1 / β' + 1) * (1 - x) ^ (-β') := by ring

/-- Complete proof of the main theorem `the theorem`. -/
theorem main_proof :
    ∃ c₀' r₀ : ℝ, ∃ f₀ : ℝ → ℝ,
      1 / 2 < c₀' ∧ c₀' < 10309527 / 20000000 ∧ IsGLB trialParameters c₀' ∧
      Admissible r₀ f₀ ∧ score c₀' r₀ f₀ = 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (1 - c₀') * weight r₀ x * f₀ x =
        r₀ * ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀' *
          Real.sinc (Real.pi * c₀' * (x - y)) * f₀ y) ∧
      (∀ c : ℝ, 0 < c → (Feasible c ↔ c₀' < c)) ∧
      (∀ c : ℝ, c₀' < c → 1 < score c r₀ f₀) := by
  obtain ⟨r₀, u₀, hr₀, hr₀10, hu₀, hu₀_norm, hu₀_eq⟩ := exists_normOp_eigenfunction
  let a : ℝ := r₀ ^ 2 - 1
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  let f_raw : ℝ → ℝ := fun x => if x < 1 then (1 - x) ^ (-a / 2) * u₀ x else 0
  have hf_raw_c : ContinuousOn f_raw (Ico 0 1) :=
    (((continuousOn_const.sub continuousOn_id).rpow_const
      fun x (hx : x ∈ Ico 0 1) => Or.inl (sub_ne_zero.mpr hx.2.ne')).mul hu₀.2.1).congr
      fun x hx => if_pos hx.2
  have hu_eq_f : ∀ x ∈ Ico (0 : ℝ) 1, Real.sqrt (weight r₀ x) * f_raw x = u₀ x := fun x hx => by
    have hxp : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp [f_raw]; rw [if_pos hx.2, ← mul_assoc]
    have h1 : Real.sqrt (weight r₀ x) * (1 - x) ^ (-a / 2) = 1 := by
      unfold weight
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp,
          show (r₀ ^ 2 - 1) * (1 / 2) + -a / 2 = 0 by dsimp [a]; ring, Real.rpow_zero]
    rw [h1, one_mul]
  -- Exact Fredholm equation on `[0, 1)` for `f_raw`
  have hfred_raw : ∀ x ∈ Ico (0 : ℝ) 1,
      IntervalIntegrable (fun y => weight r₀ (max x y) * c₀ *
        Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) volume 0 1 ∧
      (1 - c₀) * weight r₀ x * f_raw x =
        r₀ * ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y := by
    intro x hx
    have hsw_pos : 0 < Real.sqrt (weight r₀ x) := Real.sqrt_pos.mpr (weight_pos hx.2)
    have hr₀_pos : 0 < r₀ := by linarith
    have hae : ∀ᵐ y : ℝ ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
    have hcongr_fn : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
        weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y =
          (Real.sqrt (weight r₀ x) / r₀) * (normKer r₀ x y * u₀ y) := by
      filter_upwards [hae] with y hy1 hy
      rw [uIoc_of_le zero_le_one] at hy
      have hyl : y < 1 := lt_of_le_of_ne hy.2 hy1
      rw [← hu_eq_f y ⟨hy.1.le, hyl⟩]
      have hid := sqrt_weight_mul_normKer (r := r₀) hx.2 hyl
      calc weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y
          = (r₀ * (weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)))) *
              f_raw y / r₀ := by field_simp [hr₀_pos.ne']
        _ = (Real.sqrt (weight r₀ x) * Real.sqrt (weight r₀ y) * normKer r₀ x y) *
              f_raw y / r₀ := by rw [hid]
        _ = (Real.sqrt (weight r₀ x) / r₀) *
              (normKer r₀ x y * (Real.sqrt (weight r₀ y) * f_raw y)) := by ring
    have hii : IntervalIntegrable (fun y => weight r₀ (max x y) * c₀ *
        Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) volume 0 1 :=
      ((intervalIntegrable_normKer_mul hr₀ hu₀ x).const_mul
        (Real.sqrt (weight r₀ x) / r₀)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          (by filter_upwards [hcongr_fn] with y hy hmem; exact (hy hmem).symm))
    refine ⟨hii, ?_⟩
    have hint_eq := intervalIntegral.integral_congr_ae hcongr_fn
    rw [hint_eq, intervalIntegral.integral_const_mul]
    change _ = r₀ * ((Real.sqrt (weight r₀ x) / r₀) * normOp r₀ u₀ x)
    rw [← hu₀_eq x hx, ← hu_eq_f x hx]
    have hsq : Real.sqrt (weight r₀ x) * Real.sqrt (weight r₀ x) = weight r₀ x :=
      Real.mul_self_sqrt (weight_nonneg hx.2.le)
    calc (1 - c₀) * weight r₀ x * f_raw x
        = (1 - c₀) * (Real.sqrt (weight r₀ x) * Real.sqrt (weight r₀ x)) * f_raw x := by
            rw [hsq]
      _ = r₀ * (Real.sqrt (weight r₀ x) / r₀ *
            ((1 - c₀) * (Real.sqrt (weight r₀ x) * f_raw x))) := by
            field_simp [hr₀_pos.ne']
  -- Bootstrap `f_raw` to a uniform bound `|f_raw x| ≤ M` on `[0, 1)`
  let κ : ℝ := r₀ * c₀ / (1 - c₀)
  have hκ_pos : 0 < κ := div_pos (mul_pos (by linarith) c₀_pos) one_sub_c₀_pos
  have hf_boot_ineq : ∀ x ∈ Ico (0 : ℝ) 1,
      (∀ b ∈ Ico x 1, IntervalIntegrable (fun y => (1 - y) ^ a * |f_raw y|) volume x b) →
      |f_raw x| ≤ κ * ((∫ y in (0 : ℝ)..x, |f_raw y|) +
        (1 - x) ^ (-a) * ∫ y in x..1, (1 - y) ^ a * |f_raw y|) := by
    intro x hx _
    have hxp : 0 < 1 - x := sub_pos.mpr hx.2
    have hwx : 0 < weight r₀ x := weight_pos hx.2
    rcases hfred_raw x hx with ⟨hii, heq⟩
    have hf_eq : f_raw x = (r₀ / ((1 - c₀) * weight r₀ x)) *
        ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y := by
      have hne : (1 - c₀) * weight r₀ x ≠ 0 := (mul_pos one_sub_c₀_pos hwx).ne'
      rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm (f_raw x)]; exact heq
    have habs_i : IntervalIntegrable
        (fun y => weight r₀ (max x y) * |f_raw y|) volume 0 1 := by
      have hmaj : IntervalIntegrable (fun y => (1 - y) ^ (a / 2) * (6 / (1 - c₀))) volume 0 1 :=
        (((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ => Or.inr (by linarith)).mul continuousOn_const).intervalIntegrable_of_Icc
          zero_le_one
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hwm : ContinuousOn (fun y => weight r₀ (max x y) * |f_raw y|) (Ioo 0 1) :=
        (((continuousOn_weight hr₀).comp (continuous_const.max continuous_id).continuousOn
          fun y hy => ⟨le_max_of_le_left hx.1, max_le hx.2.le hy.2.le⟩).mul
          (hf_raw_c.abs.mono Ioo_subset_Ico_self))
      refine Integrable.mono' (hmaj.1.mono_set Ioo_subset_Ioc_self)
        (hwm.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hyp : 0 < 1 - y := sub_pos.mpr hy.2
      have hmp : 0 < 1 - max x y := sub_pos.mpr (max_lt hx.2 hy.2)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg (max_le hx.2.le hy.2.le)),
          abs_abs]
      dsimp [f_raw]; rw [if_pos hy.2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hyp _)]
      have hw_le : weight r₀ (max x y) ≤ (1 - y) ^ a := by
        unfold weight
        exact Real.rpow_le_rpow hmp.le (sub_le_sub_left (le_max_right x y) 1) ha
      calc weight r₀ (max x y) * ((1 - y) ^ (-a / 2) * |u₀ y|)
          ≤ (1 - y) ^ a * ((1 - y) ^ (-a / 2) * (6 / (1 - c₀))) :=
            mul_le_mul hw_le
              (mul_le_mul_of_nonneg_left (hu₀.2.2 y ⟨hy.1.le, hy.2⟩) (Real.rpow_nonneg hyp.le _))
              (by positivity) (Real.rpow_nonneg hyp.le _)
        _ = (1 - y) ^ (a / 2) * (6 / (1 - c₀)) := by
            rw [← mul_assoc, ← Real.rpow_add hyp]; congr 2; ring
    have hint_le : |∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y| ≤
        c₀ * ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * |f_raw y| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (intervalIntegral.integral_mono_on (μ := volume) zero_le_one hii.abs
          (habs_i.const_mul c₀) fun y hy => ?_)
      rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (weight_nonneg (max_le hx.2.le hy.2)), abs_of_pos c₀_pos]
      calc weight r₀ (max x y) * c₀ * |Real.sinc (Real.pi * c₀ * (x - y))| * |f_raw y|
          ≤ weight r₀ (max x y) * c₀ * 1 * |f_raw y| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _)
                (mul_nonneg (weight_nonneg (max_le hx.2.le hy.2)) c₀_pos.le))
              (abs_nonneg _)
        _ = c₀ * (weight r₀ (max x y) * |f_raw y|) := by ring
    have hi_l : IntervalIntegrable (fun y => weight r₀ (max x y) * |f_raw y|) volume 0 x :=
      habs_i.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1, hx.2.le⟩))
    have hi_r : IntervalIntegrable (fun y => weight r₀ (max x y) * |f_raw y|) volume x 1 :=
      habs_i.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1, hx.2.le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r] at hint_le
    have heq_l : (∫ y in (0 : ℝ)..x, weight r₀ (max x y) * |f_raw y|) =
        weight r₀ x * ∫ y in (0 : ℝ)..x, |f_raw y| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx.1] at hy; rw [max_eq_left hy.2]
    have heq_r : (∫ y in x..1, weight r₀ (max x y) * |f_raw y|) =
        ∫ y in x..1, (1 - y) ^ a * |f_raw y| :=
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx.2.le] at hy; rw [max_eq_right hy.1]; rfl
    rw [heq_l, heq_r] at hint_le
    rw [hf_eq, abs_mul, abs_of_pos (div_pos (by linarith) (mul_pos one_sub_c₀_pos hwx))]
    have hw_inv : (weight r₀ x)⁻¹ = (1 - x) ^ (-a) := by
      unfold weight; rw [← Real.rpow_neg hxp.le]
    calc (r₀ / ((1 - c₀) * weight r₀ x)) *
          |∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
            Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y|
        ≤ (r₀ / ((1 - c₀) * weight r₀ x)) *
            (c₀ * (weight r₀ x * (∫ y in (0 : ℝ)..x, |f_raw y|) +
              (∫ y in x..1, (1 - y) ^ a * |f_raw y|))) :=
          mul_le_mul_of_nonneg_left hint_le
            (div_nonneg (by linarith) (mul_pos one_sub_c₀_pos hwx).le)
      _ = κ * ((∫ y in (0 : ℝ)..x, |f_raw y|) +
            (weight r₀ x)⁻¹ * ∫ y in x..1, (1 - y) ^ a * |f_raw y|) := by
          dsimp [κ]; field_simp [one_sub_c₀_pos.ne', hwx.ne']
      _ = κ * ((∫ y in (0 : ℝ)..x, |f_raw y|) +
            (1 - x) ^ (-a) * ∫ y in x..1, (1 - y) ^ a * |f_raw y|) := by rw [hw_inv]
  obtain ⟨M, hM_pos, hf_raw_le⟩ := bootstrap_fredholm_bound ha hκ_pos hf_raw_c hf_boot_ineq
    (Nat.ceil ((4 / 3 : ℝ) * (a / 2))) (a / 2) (by linarith) le_rfl
    (by
      have hceil : (4 / 3 : ℝ) * (a / 2) ≤ (Nat.ceil ((4 / 3 : ℝ) * (a / 2)) : ℝ) :=
        Nat.le_ceil _
      linarith)
    ⟨6 / (1 - c₀), div_pos (by norm_num) one_sub_c₀_pos, fun x hx => by
      dsimp [f_raw]; rw [if_pos hx.2, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _), mul_comm]
      rw [show -a / 2 = -(a / 2) by ring]
      exact mul_le_mul_of_nonneg_right (hu₀.2.2 x hx)
        (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)⟩
  have hf_raw_all : ∀ x ∈ Icc (0 : ℝ) 1, |f_raw x| ≤ M := fun x hx => by
    by_cases hx1 : x < 1
    · exact hf_raw_le x ⟨hx.1, hx1⟩
    · have : x = 1 := le_antisymm hx.2 (le_of_not_gt hx1)
      subst this; simp [f_raw, hM_pos.le]
  have hf_raw_bc : BddContIco f_raw M := ⟨hM_pos.le, hf_raw_c, hf_raw_le⟩
  -- Define continuous globally Lipschitz extension `f₀` on `Icc 0 1`
  let partA : ℝ → ℝ := fun x =>
    ∫ y in (0 : ℝ)..x, Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y
  let partB : ℝ → ℝ := fun x =>
    if x < 1 then
      (1 - x) ^ (-a) * ∫ y in x..1,
        (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y
    else 0
  let f₀ : ℝ → ℝ := fun x => κ * (partA x + partB x)
  have hf₀_eq_raw : ∀ x ∈ Ico (0 : ℝ) 1, f₀ x = f_raw x := fun x hx => by
    have hxp : 0 < 1 - x := sub_pos.mpr hx.2
    have hwx : 0 < weight r₀ x := weight_pos hx.2
    rcases hfred_raw x hx with ⟨hii, heq⟩
    have hi_l : IntervalIntegrable (fun y => weight r₀ (max x y) * c₀ *
        Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) volume 0 x :=
      hii.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1, hx.2.le⟩))
    have hi_r : IntervalIntegrable (fun y => weight r₀ (max x y) * c₀ *
        Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) volume x 1 :=
      hii.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1, hx.2.le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r] at heq
    have hl : (∫ y in (0 : ℝ)..x, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) =
        c₀ * weight r₀ x * partA x := by
      dsimp [partA]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx.1] at hy; rw [max_eq_left hy.2]; ring
    have hr' : (∫ y in x..1, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y) =
        c₀ * ∫ y in x..1, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx.2.le] at hy; rw [max_eq_right hy.1]; unfold weight; dsimp [a]; ring
    rw [hl, hr'] at heq
    dsimp [f₀, partB]; rw [if_pos hx.2]
    have hwinv : (1 - x) ^ (-a) = (weight r₀ x)⁻¹ := by
      unfold weight; rw [← Real.rpow_neg hxp.le]
    rw [hwinv]
    dsimp [κ]
    have hne1 : 1 - c₀ ≠ 0 := one_sub_c₀_pos.ne'
    have hne2 : weight r₀ x ≠ 0 := hwx.ne'
    field_simp [hne1, hne2] at heq ⊢
    linarith
  -- Global Lipschitz bound on `partA` on `[0, 1]`
  have hA_ii : ∀ z p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable
        (fun y => Real.sinc (Real.pi * c₀ * (z - y)) * f_raw y) volume p q := by
    intro z p q hp hq
    have h01 : IntervalIntegrable
        (fun y => Real.sinc (Real.pi * c₀ * (z - y)) * f_raw y) volume 0 1 :=
      intervalIntegrable_of_bddContIco ⟨hM_pos.le,
        (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hf_raw_c,
        fun y hy => by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_sinc_le_one _) (hf_raw_le y hy)
            (abs_nonneg _) zero_le_one).trans (one_mul _).le⟩
    exact h01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hp hq)
  have hA_lip : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, x₁ ≤ x₂ →
      |partA x₂ - partA x₁| ≤ M * (1 + Real.pi * c₀) * (x₂ - x₁) := by
    intro x₁ hx₁ x₂ hx₂ hle
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    dsimp [partA]
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hA_ii x₂ 0 x₁ h0 hx₁) (hA_ii x₂ x₁ x₂ hx₁ hx₂),
        add_sub_right_comm,
        ← intervalIntegral.integral_sub (hA_ii x₂ 0 x₁ h0 hx₁) (hA_ii x₁ 0 x₁ h0 hx₁)]
    have hp1 : |∫ y in (0 : ℝ)..x₁,
        (Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y -
          Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y)| ≤
        M * (Real.pi * c₀) * (x₂ - x₁) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hx₁.1).trans ?_
      calc _ ≤ ∫ _y in (0 : ℝ)..x₁, M * (Real.pi * c₀) * (x₂ - x₁) :=
            intervalIntegral.integral_mono_on (μ := volume) hx₁.1
              ((hA_ii x₂ 0 x₁ h0 hx₁).sub (hA_ii x₁ 0 x₁ h0 hx₁)).abs
              intervalIntegrable_const fun y hy => by
                rw [← sub_mul, abs_mul]
                have hs : |Real.sinc (Real.pi * c₀ * (x₂ - y)) -
                    Real.sinc (Real.pi * c₀ * (x₁ - y))| ≤ Real.pi * c₀ * (x₂ - x₁) :=
                  (abs_sinc_sub_le _ _).trans (by
                    rw [show Real.pi * c₀ * (x₂ - y) - Real.pi * c₀ * (x₁ - y) =
                      Real.pi * c₀ * (x₂ - x₁) by ring, abs_mul,
                      abs_of_pos (mul_pos Real.pi_pos c₀_pos),
                      abs_of_nonneg (sub_nonneg.mpr hle)])
                calc _ ≤ (Real.pi * c₀ * (x₂ - x₁)) * M :=
                      mul_le_mul hs (hf_raw_all y ⟨hy.1, hy.2.trans hx₁.2⟩) (abs_nonneg _)
                        (mul_nonneg (mul_pos Real.pi_pos c₀_pos).le (sub_nonneg.mpr hle))
                  _ = M * (Real.pi * c₀) * (x₂ - x₁) := by ring
        _ ≤ M * (Real.pi * c₀) * (x₂ - x₁) := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            exact mul_le_of_le_one_left
              (mul_nonneg (mul_nonneg hM_pos.le (mul_pos Real.pi_pos c₀_pos).le)
                (sub_nonneg.mpr hle)) hx₁.2
    have hp2 : |∫ y in x₁..x₂, Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y| ≤
        M * (x₂ - x₁) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
      calc _ ≤ ∫ _y in x₁..x₂, M :=
            intervalIntegral.integral_mono_on (μ := volume) hle (hA_ii x₂ x₁ x₂ hx₁ hx₂).abs
              intervalIntegrable_const fun y hy => by
                rw [abs_mul]
                exact (mul_le_mul (Real.abs_sinc_le_one _)
                  (hf_raw_all y ⟨hx₁.1.trans hy.1, hy.2.trans hx₂.2⟩)
                  (abs_nonneg _) zero_le_one).trans (one_mul _).le
        _ = M * (x₂ - x₁) := by simp [mul_comm]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ M * (Real.pi * c₀) * (x₂ - x₁) + M * (x₂ - x₁) := add_le_add hp1 hp2
      _ = M * (1 + Real.pi * c₀) * (x₂ - x₁) := by ring
  -- Global Lipschitz bound on `partB` on `[0, 1]`
  have hB_ii : ∀ z p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable
        (fun y => (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (z - y)) * f_raw y) volume p q := by
    intro z p q hp hq
    have h01 : IntervalIntegrable
        (fun y => (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (z - y)) * f_raw y) volume 0 1 :=
      intervalIntegrable_of_bddContIco ⟨hM_pos.le,
        ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr ha).mul
          (Real.continuous_sinc.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul hf_raw_c),
        fun y hy => by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hy.2).le a)]
          have h1 : (1 - y) ^ a ≤ 1 :=
            Real.rpow_le_one (sub_pos.mpr hy.2).le (by linarith [hy.1]) ha
          calc (1 - y) ^ a * |Real.sinc (Real.pi * c₀ * (z - y))| * |f_raw y|
              ≤ (1 * 1) * M :=
                mul_le_mul (mul_le_mul h1 (Real.abs_sinc_le_one _) (abs_nonneg _) zero_le_one)
                  (hf_raw_le y hy) (abs_nonneg _) (by norm_num)
            _ = M := by ring⟩
    exact h01.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hp hq)
  have hB_tail_le : ∀ x ∈ Ico (0 : ℝ) 1,
      |∫ y in x..1, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x - y)) * f_raw y| ≤
        M * ((1 - x) ^ (a + 1) / (a + 1)) := fun x hx => by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hmaj : IntervalIntegrable (fun y => M * (1 - y) ^ a) volume x 1 :=
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ => Or.inr ha)).intervalIntegrable_of_Icc hx.2.le
    refine (intervalIntegral.abs_integral_le_integral_abs hx.2.le).trans ?_
    calc _ ≤ ∫ y in x..1, M * (1 - y) ^ a :=
          intervalIntegral.integral_mono_on (μ := volume) hx.2.le
            (hB_ii x x 1 (Ico_subset_Icc_self hx) h1).abs hmaj fun y hy => by
              have hyp : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hyp a), mul_comm M]
              calc (1 - y) ^ a * |Real.sinc (Real.pi * c₀ * (x - y))| * |f_raw y|
                  ≤ (1 - y) ^ a * 1 * M :=
                    mul_le_mul
                      (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (Real.rpow_nonneg hyp a))
                      (hf_raw_all y ⟨hx.1.trans hy.1, hy.2⟩) (abs_nonneg _)
                      (mul_nonneg (Real.rpow_nonneg hyp a) zero_le_one)
                _ = (1 - y) ^ a * M := by ring
      _ = M * ((1 - x) ^ (a + 1) / (a + 1)) := by
          rw [intervalIntegral.integral_const_mul,
              integral_one_sub_rpow (by linarith) hx.2.le le_rfl, sub_self,
              Real.zero_rpow (by linarith), sub_zero]
  have hB_lip : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, x₁ ≤ x₂ →
      |partB x₂ - partB x₁| ≤ M * (2 + Real.pi * c₀) * (x₂ - x₁) := by
    intro x₁ hx₁ x₂ hx₂ hle
    have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    by_cases hx₂1 : x₂ < 1
    · have hx₁1 : x₁ < 1 := lt_of_le_of_lt hle hx₂1
      have h1x₁ : 0 < 1 - x₁ := sub_pos.mpr hx₁1
      have h1x₂ : 0 < 1 - x₂ := sub_pos.mpr hx₂1
      rw [abs_sub_comm]
      dsimp [partB]
      rw [if_pos hx₁1, if_pos hx₂1]
      set I₁ := ∫ y in x₁..1, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y
      set I₂ := ∫ y in x₂..1, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y
      rw [show (1 - x₁) ^ (-a) * I₁ - (1 - x₂) ^ (-a) * I₂ =
        (1 - x₁) ^ (-a) * (I₁ - I₂) + ((1 - x₁) ^ (-a) - (1 - x₂) ^ (-a)) * I₂ by ring]
      have hterm1 : |(1 - x₁) ^ (-a) * (I₁ - I₂)| ≤ M * (1 + Real.pi * c₀) * (x₂ - x₁) := by
        have hI_split : I₁ - I₂ =
            (∫ y in x₁..x₂, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y) +
            (∫ y in x₂..1, ((1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y -
              (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y)) := by
          dsimp [I₁, I₂]
          rw [← intervalIntegral.integral_add_adjacent_intervals
                (hB_ii x₁ x₁ x₂ hx₁ hx₂) (hB_ii x₁ x₂ 1 hx₂ h1mem),
              add_sub_assoc,
              ← intervalIntegral.integral_sub (hB_ii x₁ x₂ 1 hx₂ h1mem)
                (hB_ii x₂ x₂ 1 hx₂ h1mem)]
        have hq1 : |∫ y in x₁..x₂,
            (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y| ≤
            (1 - x₁) ^ a * M * (x₂ - x₁) := by
          refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
          calc _ ≤ ∫ _y in x₁..x₂, (1 - x₁) ^ a * M :=
                intervalIntegral.integral_mono_on (μ := volume) hle
                  (hB_ii x₁ x₁ x₂ hx₁ hx₂).abs intervalIntegrable_const
                  fun y hy => by
                    have hyp : 0 ≤ 1 - y := by linarith [hy.2, hx₂1]
                    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hyp a)]
                    have hya : (1 - y) ^ a ≤ (1 - x₁) ^ a :=
                      Real.rpow_le_rpow hyp (by linarith [hy.1]) ha
                    calc (1 - y) ^ a * |Real.sinc (Real.pi * c₀ * (x₁ - y))| * |f_raw y|
                        ≤ (1 - x₁) ^ a * 1 * M :=
                          mul_le_mul (mul_le_mul hya (Real.abs_sinc_le_one _) (abs_nonneg _)
                            (Real.rpow_nonneg h1x₁.le a))
                            (hf_raw_all y ⟨hx₁.1.trans hy.1, hy.2.trans hx₂.2⟩)
                            (abs_nonneg _) (by positivity)
                      _ = (1 - x₁) ^ a * M := by ring
            _ = (1 - x₁) ^ a * M * (x₂ - x₁) := by
                simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hq2 : |∫ y in x₂..1,
            ((1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y -
              (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y)| ≤
            (1 - x₁) ^ a * (M * (Real.pi * c₀) * (x₂ - x₁)) := by
          refine (intervalIntegral.abs_integral_le_integral_abs hx₂.2).trans ?_
          calc _ ≤ ∫ _y in x₂..1, (1 - x₁) ^ a * (M * (Real.pi * c₀) * (x₂ - x₁)) :=
                intervalIntegral.integral_mono_on (μ := volume) hx₂.2
                  ((hB_ii x₁ x₂ 1 hx₂ h1mem).sub (hB_ii x₂ x₂ 1 hx₂ h1mem)).abs
                  intervalIntegrable_const fun y hy => by
                    have hyp : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
                    have hya : (1 - y) ^ a ≤ (1 - x₁) ^ a :=
                      Real.rpow_le_rpow hyp (by linarith [hy.1]) ha
                    have hs : |Real.sinc (Real.pi * c₀ * (x₁ - y)) -
                        Real.sinc (Real.pi * c₀ * (x₂ - y))| ≤ Real.pi * c₀ * (x₂ - x₁) :=
                      (abs_sinc_sub_le _ _).trans (by
                        rw [show Real.pi * c₀ * (x₁ - y) - Real.pi * c₀ * (x₂ - y) =
                          -(Real.pi * c₀ * (x₂ - x₁)) by ring, abs_neg, abs_mul,
                          abs_of_pos (mul_pos Real.pi_pos c₀_pos),
                          abs_of_nonneg (sub_nonneg.mpr hle)])
                    rw [show (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y -
                          (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₂ - y)) * f_raw y =
                        (1 - y) ^ a *
                          ((Real.sinc (Real.pi * c₀ * (x₁ - y)) -
                            Real.sinc (Real.pi * c₀ * (x₂ - y))) * f_raw y) by ring,
                        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hyp a)]
                    refine mul_le_mul hya ?_ (by positivity) (Real.rpow_nonneg h1x₁.le a)
                    calc _ ≤ (Real.pi * c₀ * (x₂ - x₁)) * M :=
                          mul_le_mul hs (hf_raw_all y ⟨hx₂.1.trans hy.1, hy.2⟩) (abs_nonneg _)
                            (mul_nonneg (mul_pos Real.pi_pos c₀_pos).le (sub_nonneg.mpr hle))
                      _ = M * (Real.pi * c₀) * (x₂ - x₁) := by ring
            _ ≤ (1 - x₁) ^ a * (M * (Real.pi * c₀) * (x₂ - x₁)) := by
                simp only [intervalIntegral.integral_const, smul_eq_mul]
                exact mul_le_of_le_one_left
                  (mul_nonneg (Real.rpow_nonneg h1x₁.le a)
                    (mul_nonneg (mul_nonneg hM_pos.le (mul_pos Real.pi_pos c₀_pos).le)
                      (sub_nonneg.mpr hle))) (by linarith [hx₂.1])
        have hcan : (1 - x₁) ^ (-a) * (1 - x₁) ^ a = 1 := by
          rw [← Real.rpow_add h1x₁, neg_add_cancel, Real.rpow_zero]
        have hI_le : |I₁ - I₂| ≤ (1 - x₁) ^ a * M * (x₂ - x₁) +
            (1 - x₁) ^ a * (M * (Real.pi * c₀) * (x₂ - x₁)) := by
          rw [hI_split]; exact (abs_add_le _ _).trans (add_le_add hq1 hq2)
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1x₁ _)]
        calc (1 - x₁) ^ (-a) * |I₁ - I₂|
            ≤ (1 - x₁) ^ (-a) * ((1 - x₁) ^ a * M * (x₂ - x₁) +
                (1 - x₁) ^ a * (M * (Real.pi * c₀) * (x₂ - x₁))) :=
              mul_le_mul_of_nonneg_left hI_le (Real.rpow_nonneg h1x₁.le _)
          _ = ((1 - x₁) ^ (-a) * (1 - x₁) ^ a) * (M * (1 + Real.pi * c₀) * (x₂ - x₁)) := by ring
          _ = M * (1 + Real.pi * c₀) * (x₂ - x₁) := by rw [hcan, one_mul]
      have hterm2 : |((1 - x₁) ^ (-a) - (1 - x₂) ^ (-a)) * I₂| ≤ M * (x₂ - x₁) := by
        rw [abs_mul, abs_sub_comm]
        have hle_na : (1 - x₁) ^ (-a) ≤ (1 - x₂) ^ (-a) := by
          rw [Real.rpow_neg h1x₁.le, Real.rpow_neg h1x₂.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1x₂ a)
            (Real.rpow_le_rpow h1x₂.le (by linarith) ha)
        rw [abs_of_nonneg (sub_nonneg.mpr hle_na)]
        let s : ℝ := (1 - x₂) / (1 - x₁)
        have hs0 : 0 < s := div_pos h1x₂ h1x₁
        have hs1 : s ≤ 1 := (div_le_one h1x₁).mpr (by linarith)
        have hprod_id : ((1 - x₂) ^ (-a) - (1 - x₁) ^ (-a)) * (1 - x₂) ^ (a + 1) =
            (1 - s ^ a) * (1 - x₂) := by
          have c1 : (1 - x₂) ^ (-a) * (1 - x₂) ^ (a + 1) = 1 - x₂ := by
            rw [← Real.rpow_add h1x₂, show -a + (a + 1) = 1 by ring, Real.rpow_one]
          have c2 : (1 - x₁) ^ (-a) * (1 - x₂) ^ (a + 1) = s ^ a * (1 - x₂) := by
            dsimp [s]
            rw [Real.div_rpow h1x₂.le h1x₁.le, Real.rpow_add h1x₂ a 1, Real.rpow_one,
                Real.rpow_neg h1x₁.le]
            ring
          linarith
        have h1sa : 1 - s ^ a ≤ (a + 1) * ((x₂ - x₁) / (1 - x₁)) := by
          have h1 := one_sub_rpow_le hs0 hs1 ha
          have h2 : max 1 a ≤ a + 1 := max_le (by linarith) (by linarith)
          have h3 : 1 - s = (x₂ - x₁) / (1 - x₁) := by
            dsimp [s]; field_simp [h1x₁.ne']; ring
          exact h1.trans (h3 ▸ mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hs1))
        have ha1 : 0 < a + 1 := by linarith
        calc ((1 - x₂) ^ (-a) - (1 - x₁) ^ (-a)) * |I₂|
            ≤ ((1 - x₂) ^ (-a) - (1 - x₁) ^ (-a)) * (M * ((1 - x₂) ^ (a + 1) / (a + 1))) :=
              mul_le_mul_of_nonneg_left (hB_tail_le x₂ ⟨hx₂.1, hx₂1⟩) (sub_nonneg.mpr hle_na)
          _ = (M / (a + 1)) * (((1 - x₂) ^ (-a) - (1 - x₁) ^ (-a)) * (1 - x₂) ^ (a + 1)) := by
              ring
          _ = (M / (a + 1)) * ((1 - s ^ a) * (1 - x₂)) := by rw [hprod_id]
          _ ≤ (M / (a + 1)) * (((a + 1) * ((x₂ - x₁) / (1 - x₁))) * (1 - x₂)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1sa h1x₂.le) (by positivity)
          _ = M * s * (x₂ - x₁) := by dsimp [s]; field_simp [ha1.ne', h1x₁.ne']
          _ ≤ M * 1 * (x₂ - x₁) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hM_pos.le)
                (sub_nonneg.mpr hle)
          _ = M * (x₂ - x₁) := by ring
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ M * (1 + Real.pi * c₀) * (x₂ - x₁) + M * (x₂ - x₁) := add_le_add hterm1 hterm2
        _ = M * (2 + Real.pi * c₀) * (x₂ - x₁) := by ring
    · have hx₂_eq : x₂ = 1 := le_antisymm hx₂.2 (le_of_not_gt hx₂1)
      subst hx₂_eq
      by_cases hx₁1 : x₁ < 1
      · have h1x₁ : 0 < 1 - x₁ := sub_pos.mpr hx₁1
        dsimp [partB]
        rw [if_neg (lt_irrefl 1), if_pos hx₁1, zero_sub, abs_neg, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos h1x₁ _)]
        have hcan : (1 - x₁) ^ (-a) * (1 - x₁) ^ (a + 1) = 1 - x₁ := by
          rw [← Real.rpow_add h1x₁, show -a + (a + 1) = 1 by ring, Real.rpow_one]
        have ha1 : 1 ≤ a + 1 := by linarith
        calc (1 - x₁) ^ (-a) *
              |∫ y in x₁..1, (1 - y) ^ a * Real.sinc (Real.pi * c₀ * (x₁ - y)) * f_raw y|
            ≤ (1 - x₁) ^ (-a) * (M * ((1 - x₁) ^ (a + 1) / (a + 1))) :=
              mul_le_mul_of_nonneg_left (hB_tail_le x₁ ⟨hx₁.1, hx₁1⟩)
                (Real.rpow_nonneg h1x₁.le _)
          _ = M * (((1 - x₁) ^ (-a) * (1 - x₁) ^ (a + 1)) / (a + 1)) := by ring
          _ = M * ((1 - x₁) / (a + 1)) := by rw [hcan]
          _ ≤ M * (1 - x₁) := mul_le_mul_of_nonneg_left (div_le_self h1x₁.le ha1) hM_pos.le
          _ ≤ M * (2 + Real.pi * c₀) * (1 - x₁) := by
              have hge1 : 1 ≤ 2 + Real.pi * c₀ := by linarith [mul_pos Real.pi_pos c₀_pos]
              calc M * (1 - x₁) = M * 1 * (1 - x₁) := by ring
                _ ≤ M * (2 + Real.pi * c₀) * (1 - x₁) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hge1 hM_pos.le) h1x₁.le
      · have hx₁_eq : x₁ = 1 := le_antisymm hx₁.2 (le_of_not_gt hx₁1)
        subst hx₁_eq; simp
  -- Assemble global Lipschitz property, `Admissible r₀ f₀`, Fredholm equation, and threshold!
  let L₀ : ℝ := κ * (M * (3 + 2 * Real.pi * c₀))
  have hL₀ : 0 ≤ L₀ := by
    dsimp [L₀]; have := Real.pi_pos; have := c₀_pos; positivity
  have hf₀_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f₀ x - f₀ y| ≤ L₀ * |x - y| := by
    have hord : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, x₁ ≤ x₂ →
        |f₀ x₂ - f₀ x₁| ≤ L₀ * (x₂ - x₁) := fun x₁ hx₁ x₂ hx₂ hle => by
      dsimp [f₀, L₀]
      rw [show κ * (partA x₂ + partB x₂) - κ * (partA x₁ + partB x₁) =
        κ * ((partA x₂ - partA x₁) + (partB x₂ - partB x₁)) by ring,
        abs_mul, abs_of_pos hκ_pos]
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hκ_pos.le
      exact (abs_add_le _ _).trans (by
        linarith [hA_lip x₁ hx₁ x₂ hx₂ hle, hB_lip x₁ hx₁ x₂ hx₂ hle])
    intro x hx y hy
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hord y hy x hx hyx
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hord x hx y hy hxy
  have hae1 : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := by rw [ae_iff]; simp
  have hf₀_norm : (∫ x in (0 : ℝ)..1, weight r₀ x * (f₀ x) ^ 2) = 1 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans hu₀_norm
    filter_upwards [hae1] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hxl : x < 1 := lt_of_le_of_ne hx.2 hx1
    rw [hf₀_eq_raw x ⟨hx.1.le, hxl⟩, ← hu_eq_f x ⟨hx.1.le, hxl⟩,
        mul_pow, Real.sq_sqrt (weight_nonneg hxl.le)]
  have hf₀_adm : Admissible r₀ f₀ := admissible_of_lipschitz hr₀ hL₀ hf₀_lip hf₀_norm
  have hf₀_fred : ∀ x ∈ Ico (0 : ℝ) 1,
      (1 - c₀) * weight r₀ x * f₀ x =
        r₀ * ∫ y in (0 : ℝ)..1, weight r₀ (max x y) * c₀ *
          Real.sinc (Real.pi * c₀ * (x - y)) * f₀ y := fun x hx => by
    rw [hf₀_eq_raw x hx, (hfred_raw x hx).2]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae1] with y hy1 hy
    rw [uIoc_of_le zero_le_one] at hy
    rw [hf₀_eq_raw y ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]
  have hf₀_score : score c₀ r₀ f₀ = 1 := by
    rw [score_eq_double_integral hr₀ c₀ hf₀_adm.2.1, ← intervalIntegral.integral_const_mul]
    have hint_eq : (∫ x in (0 : ℝ)..1, r₀ * ∫ y in (0 : ℝ)..1,
          weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f₀ x * f₀ y) =
        ∫ x in (0 : ℝ)..1, (1 - c₀) * (weight r₀ x * (f₀ x) ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae1] with x hx1 hx
      rw [uIoc_of_le zero_le_one] at hx
      have hxl : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hpull : (∫ y in (0 : ℝ)..1,
            weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f₀ x * f₀ y) =
          f₀ x * ∫ y in (0 : ℝ)..1,
            weight r₀ (max x y) * c₀ * Real.sinc (Real.pi * c₀ * (x - y)) * f₀ y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ => by ring
      rw [hpull, ← mul_assoc, mul_comm r₀ (f₀ x), mul_assoc, ← hf₀_fred x ⟨hx.1.le, hxl⟩]
      ring
    rw [hint_eq, intervalIntegral.integral_const_mul, hf₀_norm, mul_one]
    ring
  have hf₀_gt : ∀ c : ℝ, c₀ < c → 1 < score c r₀ f₀ := fun c hc => by
    have hlo := (score_sub_bounds hr₀ hc.le hf₀_adm.2.1).1
    linarith [hf₀_score]
  have hfeas_iff : ∀ c : ℝ, 0 < c → (Feasible c ↔ c₀ < c) := fun c _ => by
    refine ⟨fun ⟨r, f, hf, hsc⟩ => ?_, fun hc => ⟨r₀, f₀, hf₀_adm, hf₀_gt c hc⟩⟩
    by_contra hle
    replace hle : c ≤ c₀ := le_of_not_gt hle
    have hlo := (score_sub_bounds hf.1 hle hf.2.1).1
    exact not_feasible_c₀ ⟨r, f, hf, by linarith⟩
  exact ⟨c₀, r₀, f₀, half_lt_c₀, c₀_lt, isGLB_c₀, hf₀_adm, hf₀_score,
    fun x hx => hf₀_fred x ⟨hx.1.le, hx.2⟩, hfeas_iff, hf₀_gt⟩

end OMA.P_mo_97040

theorem OMA.solution : type_of% @OMA.S_mo_97040.main :=
  OMA.P_mo_97040.main_proof
