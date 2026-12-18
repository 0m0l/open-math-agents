import OMAReductions.R_arxiv_2009_04379_R1

-- Step arxiv-2009.04379.R1.H1: hypothesis H1 of reduction arxiv-2009.04379.R1
-- Credit: @para1lel
-- Following the elliptic reduction of @artnoage, arXiv:2009.04379, R1.

noncomputable section
open Real Polynomial Filter MeasureTheory
open scoped Topology
namespace SunMoment
open OMA.S_arxiv_2009_04379

private lemma central_step (k : ℕ) : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
    2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

private lemma sin_moment (k : ℕ) :
    (∫ u in (0:ℝ)..π / 2, sin u ^ (2*k)) = π / 2 * Nat.centralBinom k / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, integral_sin_pow, ih, sin_zero, cos_pi_div_two, zero_pow (by omega),
      zero_mul, mul_zero, sub_self, zero_div, zero_add, pow_succ]
    push_cast
    field_simp
    linear_combination -2 * central_step k

-- The shift (X+d)² + (b-2d)X gives both moments, with d=1 and d=-4.
private lemma moment (k : ℕ) (b d : ℤ) :
    (∫ u in (0:ℝ)..π / 2, ((b : ℝ) - 2*d + 4*d*sin u ^ 2)^k) = π / 2 * T k b (d^2) := by
  have heq : (X ^ 2 + C b * X + C (d^2) : ℤ[X]) = (X+C d)^2 + C (b-2*d) * X := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    ring
  unfold T
  rw [heq, add_pow, finsetSum_coeff, Int.cast_sum, Finset.mul_sum]
  simp_rw [show ∀ u : ℝ, (b : ℝ) - 2*d + 4*d*sin u ^ 2 = 4*d*sin u ^ 2 + ((b:ℝ)-2*d)
    from fun u => add_comm _ _, add_pow (4 * (d : ℝ) * sin _ ^ 2) ((b : ℝ) - 2*d) k]
  rw [intervalIntegral.integral_finsetSum (by intros; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have hshift (p : ℤ[X]) : (p * X ^ (k - j)).coeff k = p.coeff j := by
    simpa only [Nat.add_sub_of_le hj'] using coeff_mul_X_pow p (k-j) j
  have hcoef : (((X + C d) ^ 2) ^ j * (C (b - 2*d) * X) ^ (k - j) * (k.choose j : ℤ[X]) : ℤ[X]).coeff k =
      d ^ j * j.centralBinom * (b - 2*d) ^ (k-j) * (k.choose j : ℤ) := by
    rw [coeff_mul_natCast, ← pow_mul, mul_pow, ← C_pow, ← mul_assoc,
        hshift,
        coeff_mul_C, coeff_X_add_C_pow, show 2*j-j = j by omega, Nat.centralBinom_eq_two_mul_choose]
  rw [hcoef]
  simp_rw [mul_pow, ← pow_mul (sin _) 2 j, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, sin_moment]
  push_cast
  field_simp

-- Weight the self-convolution by its index, reflect it, and use the one-step recurrence.
private lemma convolution (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (i.centralBinom : ℝ) * (n-i).centralBinom = 4^n := by
  let w (m i : ℕ) : ℝ := i * ((i.centralBinom : ℝ) * (m-i).centralBinom)
  have hw (m : ℕ) :
      2 * (∑ i ∈ Finset.range (m+1), w m i) =
      m * ∑ i ∈ Finset.range (m+1), (i.centralBinom : ℝ) * (m-i).centralBinom := by
    rw [two_mul]
    nth_rw 1 [← Finset.sum_range_reflect (w m) (m+1)]
    rw [Nat.add_sub_cancel,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by simpa using hi
    dsimp [w]
    rw [Nat.sub_sub_self hi', Nat.cast_sub hi']
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (∑ i ∈ Finset.range (n+1+1), w (n+1) i) =
        4 * (∑ i ∈ Finset.range (n+1), w n i) +
        2 * ∑ i ∈ Finset.range (n+1), (i.centralBinom : ℝ) * (n-i).centralBinom := by
      rw [Finset.sum_range_succ', show w (n+1) 0 = 0 by simp [w], add_zero,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [w]
      rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one, ← mul_assoc, central_step]
      ring
    apply mul_left_cancel₀ (show (((n+1:ℕ) : ℝ)) ≠ 0 by positivity)
    rw [← hw, hstep, ih, pow_succ]
    have h := hw n
    rw [ih] at h
    push_cast
    linear_combination 4 * h

private def Cb (x : ℝ) (k : ℕ) : ℝ := k.centralBinom * x ^ k

private lemma Cb_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Cb x k ≤ (4*x)^k := by
  rw [Cb, mul_pow]
  gcongr
  exact_mod_cast Nat.centralBinom_le_four_pow k

private lemma generating {x : ℝ} (hx : 0 ≤ x) (hx' : 4*x < 1) :
    HasSum (Cb x) (1 / √(1-4*x)) := by
  have hg := hasSum_geometric_of_lt_one (by positivity) hx'
  have hs := Summable.of_nonneg_of_le (fun k => show 0 ≤ Cb x k by unfold Cb; positivity)
    (Cb_le hx) hg.summable
  rw [hs.hasSum_iff]
  have he : (∑' k, Cb x k)^2 = (1-4*x)⁻¹ := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.norm hs.norm, ← hg.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← convolution, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simpa using hi
    unfold Cb
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi']
  have hn : 0 ≤ ∑' k, Cb x k := tsum_nonneg fun k => by unfold Cb; positivity
  rw [← Real.sqrt_sq hn, he, Real.sqrt_inv, one_div]

private lemma weighted {x : ℝ} (hx : 0 ≤ x) (hx' : 4*x < 1) :
    HasSum (fun k : ℕ => (4290 * (k:ℝ) + 367) * Cb x k)
      (2145 / (√(1-4*x))^3 - 1778 / √(1-4*x)) := by
  have h := generating hx hx'
  have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one (r := 4*x)
    (by rw [Real.norm_of_nonneg (by positivity)]; exact hx')
  let w : ℕ → ℝ := fun k => k * Cb x k
  have hw : Summable w := Summable.of_nonneg_of_le
    (fun k => by dsimp [w, Cb]; positivity)
    (fun k => mul_le_mul_of_nonneg_left (Cb_le hx k) (Nat.cast_nonneg k)) hgeo.summable
  have hstep : HasSum w (4*x*(∑' k, w k) + 2*x*(1 / √(1-4*x))) := by
    have hs : HasSum (fun k => w (k+1)) (4*x*(∑' k, w k) + 2*x*(1 / √(1-4*x))) := by
      refine ((hw.hasSum.mul_left (4*x)).add (h.mul_left (2*x))).congr_fun fun k => ?_
      dsimp [w, Cb]
      rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, central_step, pow_succ]
      ring
    simpa [w] using (hasSum_nat_add_iff 1 (f := w)).mp hs
  have hp : 0 < 1 - 4*x := by linarith
  have he : (∑' k, w k) = 2*x / (√(1-4*x))^3 := by
    rw [pow_succ, Real.sq_sqrt hp.le, eq_div_iff (by positivity)]
    have heq := hstep.tsum_eq
    field_simp at heq
    linarith
  have hw' := hw.hasSum
  rw [he] at hw'
  convert! (hw'.mul_left 4290).add (h.mul_left 367) using 1
  · ext k; dsimp [w]; ring
  · rw [pow_succ, Real.sq_sqrt hp.le]
    field_simp
    ring

private def rad (m u : ℝ) := √(1-m*sin u^2)

private lemma inside {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1) (u : ℝ) : 0 < 1-m*sin u^2 := by
  have h := mul_le_mul_of_nonneg_left (sin_sq_le_one u) hm
  linarith

-- A total derivative eliminates the cubic power of the square root.
private lemma elliptic {m : ℝ} (hm : 0 ≤ m) (hm' : m < 1) :
    (∫ u in (0:ℝ)..π/2, rad m u) =
    (1-m) * (∫ u in (0:ℝ)..π/2, 1 / (rad m u)^3) := by
  have hn (u : ℝ) : rad m u ≠ 0 := (Real.sqrt_pos.mpr (inside hm hm' u)).ne'
  have hc : Continuous (rad m) := by unfold rad; fun_prop
  have hi : Continuous (fun u => (1:ℝ) / (rad m u)^3) :=
    continuous_const.div (hc.pow 3) fun u => pow_ne_zero _ (hn u)
  let F (u : ℝ) := m * sin u * cos u / rad m u
  have hd (u : ℝ) : HasDerivAt F (rad m u - (1-m) * (1 / (rad m u)^3)) u := by
    have h := ((((hasDerivAt_sin u).const_mul m).mul (hasDerivAt_cos u)).div
      (((((hasDerivAt_sin u).pow 2).const_mul m).const_sub 1).sqrt
         (inside hm hm' u).ne') (hn u))
    convert! h using 1
    have hn' := hn u
    change rad m u - (1-m)*(1/(rad m u)^3) =
      ((m*cos u*cos u + m*sin u*(-sin u))*rad m u -
         (m*sin u*cos u)* (-(m*((2:ℕ) * sin u^(2-1:ℕ)*cos u)) / (2*rad m u))) / (rad m u)^2
    have hr : (rad m u)^2 = 1-m*sin u^2 := Real.sq_sqrt (inside hm hm' u).le
    have hcos : cos u ^ 2 = 1 - sin u ^ 2 := by linarith [sin_sq_add_cos_sq u]
    norm_num
    field_simp
    ring_nf
    simp only [show (rad m u)^4 = ((rad m u)^2)^2 by ring, hr, hcos]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := π/2) (fun u _ => hd u)
    ((hc.sub (continuous_const.mul hi)).intervalIntegrable _ _)
  have hc' : Continuous (fun u => (1-m) * (1 / (rad m u)^3)) := continuous_const.mul hi
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h
  simpa [F, sub_eq_zero] using h

private lemma exchange {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {M : ℕ → ℝ}
    (hc : ∀ k, Continuous (F k)) (hb : ∀ k u, ‖F k u‖ ≤ M k) (hs : Summable M)
    (hg : ∀ u, HasSum (fun k => F k u) (G u)) :
    HasSum (fun k => ∫ u in (0:ℝ)..π/2, F k u) (∫ u in (0:ℝ)..π/2, G u) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => M k)
    (fun k => (hc k).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun u _ => hb k u)
    (Filter.Eventually.of_forall fun _ _ => hs) intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ => hg u)

private def A (u : ℝ) := 12 + 4*sin u^2
private def B (v : ℝ) := 25 - 16*sin v^2
private def D (v : ℝ) := 121 + 48*sin v^2
private def M (v : ℝ) := B v / D v
private def Xval (u v : ℝ) := A u * B v / 3136
private def term (k : ℕ) (u v : ℝ) := (4290*(k:ℝ)+367)*Cb (Xval u v) k
private def bound (k : ℕ) := (4290*(k:ℝ)+367)*Cb (400 / 3136) k

private lemma bounds (u v : ℝ) : 0 ≤ Xval u v ∧ Xval u v ≤ 400 / 3136 := by
  have hA : 0 ≤ A u := by unfold A; positivity
  have hB : 0 ≤ B v := by unfold B; linarith [sin_sq_le_one v]
  have ha : A u ≤ 16 := by unfold A; linarith [sin_sq_le_one u]
  have hb : B v ≤ 25 := by unfold B; linarith [sq_nonneg (sin v)]
  unfold Xval
  exact ⟨by positivity, div_le_div_of_nonneg_right (by nlinarith [mul_le_mul ha hb hB (by norm_num)])
    (by norm_num)⟩

private lemma term_bound (k : ℕ) (u v : ℝ) : ‖term k u v‖ ≤ bound k := by
  obtain ⟨ha,hb⟩ := bounds u v
  unfold term bound Cb
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

private lemma bound_sum : Summable bound :=
  (weighted (x := 400 / 3136) (by norm_num) (by norm_num)).summable

private def kernel (u v : ℝ) := 2145 / (√(1-4*Xval u v))^3 - 1778 / √(1-4*Xval u v)

private lemma inner (k : ℕ) (v : ℝ) :
    (∫ u in (0:ℝ)..π/2, term k u v) =
      (4290*(k:ℝ)+367) / 3136^k * k.centralBinom * (π/2 * T k 14 1) * B v ^ k := by
  have hm : (∫ u in (0:ℝ)..π/2, A u ^ k) = π/2 * T k 14 1 := by
    have h := moment k 14 1
    norm_num at h
    exact h
  rw [← hm, mul_assoc, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp [term, Cb, Xval]
  rw [div_pow, mul_pow]
  ring

private lemma outer (k : ℕ) :
    (4/π^2) * (∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, term k u v) =
    (4290*(k:ℝ)+367) / 3136^k *
      ((Nat.choose (2*k) k : ℝ) * T k 14 1 * T k 17 16) := by
  have hm : (∫ v in (0:ℝ)..π/2, B v ^ k) = π/2 * T k 17 16 := by
    have h := moment k 17 (-4)
    norm_num at h
    exact h
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul, hm, Nat.centralBinom_eq_two_mul_choose]
  field_simp [Real.pi_ne_zero]
  ring

-- |A B| ≤ 400 provides the same summable majorant for both integrations.
private lemma integrate : HasSum
    (fun k => ∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, term k u v)
    (∫ v in (0:ℝ)..π/2, ∫ u in (0:ℝ)..π/2, kernel u v) := by
  apply exchange (M := fun k => bound k * |π/2 - 0|)
  · intro k; simp_rw [inner]; unfold B; fun_prop
  · intro k v
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => term_bound k u v
  · exact bound_sum.mul_right _
  · intro v
    refine exchange ?_ (fun k u => term_bound k u v) bound_sum ?_
    · intro k; unfold term Cb Xval A; fun_prop
    · intro u
      obtain ⟨hx,hx'⟩ := bounds u v
      exact weighted hx (by linarith)

private lemma m_bound (v : ℝ) : 0 ≤ M v ∧ M v < 1 := by
  have hD : 0 < D v := by unfold D; positivity
  unfold M
  exact ⟨div_nonneg (by unfold B; linarith [sin_sq_le_one v]) hD.le,
    (div_lt_one hD).mpr (by unfold B D; linarith [sq_nonneg (sin v)])⟩

private lemma kernel_eq (u v : ℝ) : kernel u v =
    (2145 * 14^3 / (√(D v))^3) * (1 / (rad (M v) u)^3) -
    (1778 * 14 / √(D v)) * (1 / rad (M v) u) := by
  have hD : 0 < D v := by unfold D; positivity
  have he : 1 - 4*Xval u v = D v * (1-M v * sin u^2) / 196 := by
    unfold M Xval
    field_simp
    unfold D A B
    ring
  unfold kernel rad
  have hi := inside (m_bound v).1 (m_bound v).2 u
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_mul hD.le,
      show √(196:ℝ) = 14 from by norm_num]
  field_simp

private def integrand (v : ℝ) :=
  (1 / √(D v)) * ((15015 / (3 + 2 * sin v^2)) * (∫ u in (0:ℝ)..π/2, rad (M v) u) -
      2032 * (∫ u in (0:ℝ)..π/2, 1 / rad (M v) u))

private lemma reduce (v : ℝ) :
    (∫ u in (0:ℝ)..π/2, kernel u v) = (49/4) * integrand v := by
  have hD : 0 < D v := by unfold D; positivity
  have hr : Continuous (rad (M v)) := by unfold rad; fun_prop
  obtain ⟨hm,hlt⟩ := m_bound v
  have hn (u : ℝ) : rad (M v) u ≠ 0 := (Real.sqrt_pos.mpr (inside hm hlt u)).ne'
  have h₁ : Continuous (fun u =>
      (2145 * 14^3 / (√(D v))^3) * (1 / (rad (M v) u)^3)) :=
    continuous_const.mul (continuous_const.div (hr.pow 3) fun u => pow_ne_zero _ (hn u))
  have h₂ : Continuous (fun u => (1778 * 14 / √(D v)) * (1 / rad (M v) u)) :=
    continuous_const.mul (continuous_const.div hr hn)
  simp_rw [kernel_eq]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integrand,
    elliptic hm hlt, show (√(D v))^3 = D v * √(D v) from by rw [pow_succ, Real.sq_sqrt hD.le]]
  have hd : 1 - M v = 32 * (3 + 2 * sin v^2) / D v := by
    unfold M
    field_simp
    unfold D B
    ring
  rw [hd]
  field_simp
  ring

private lemma series : HasSum
    (fun k : ℕ => (4290 * (k:ℝ) + 367) / 3136^k *
      ((Nat.choose (2*k) k : ℝ) * T k 14 1 * T k 17 16))
    ((49 / π^2) * (∫ v in (0:ℝ)..π/2, integrand v)) := by
  have h := integrate.mul_left (4/π^2)
  simp_rw [outer, reduce, intervalIntegral.integral_const_mul] at h
  convert! h using 1
  ring

end SunMoment

theorem OMA.solution : OMA.R_arxiv_2009_04379_R1.H1 := by
  exact SunMoment.series

