import OMAStatements.S_mo_412017

open MeasureTheory Set OMA.S_mo_412017
open scoped Interval

namespace SignedCosineIntegral

noncomputable def triangleIntegral (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..(Real.pi-x),
    (Real.pi - x - y) * weight a x * weight a y

private theorem fixed_integral_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {l r : ℝ} (h : l ≤ r) : Continuous (fun x => ∫ y in l..r, f x y) := by
  simp_rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc

private theorem splitting_min (t : ℝ) :
    min t (2 * Real.pi - t) = t - 2 * max 0 (t - Real.pi) := by
  by_cases ht : t ≤ Real.pi
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private theorem affinePart_zero (a : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (x-y) * weight a x * weight a y) = 0 := by
  let L : ℝ := 2 * Real.pi
  let M := ∫ y in (0 : ℝ)..L, weight a y
  let N := ∫ y in (0 : ℝ)..L, y * weight a y
  have hw : Continuous (weight a) := by unfold weight; fun_prop
  have hd : Continuous (fun y => y * weight a y) := continuous_id.mul hw
  change (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, (x-y) * weight a x * weight a y) = 0
  have h (x : ℝ) : (∫ y in (0 : ℝ)..L, (x-y) * weight a x * weight a y) =
      (x * weight a x) * M - weight a x * N := by
    have e (y : ℝ) : (x-y) * weight a x * weight a y =
        (x * weight a x) * weight a y - weight a x * (y * weight a y) := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (f := fun y => (x * weight a x) * weight a y)
      (g := fun y => weight a x * (y * weight a y))
      ((continuous_const.mul hw).intervalIntegrable _ _)
      ((continuous_const.mul hd).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (f := fun x => x * weight a x * M)
    (g := fun x => weight a x * N)
    ((hd.mul continuous_const).intervalIntegrable _ _)
    ((hw.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  change N * M - M * N = 0
  ring

private theorem weight_reflect (a x : ℝ) : weight a (2 * Real.pi - x) = weight a x := by
  simp [weight, Real.cos_two_pi_sub]

private theorem clip_split (a x : ℝ) (hx : x ∈ Icc 0 (2 * Real.pi)) :
    (∫ y in (0 : ℝ)..(2 * Real.pi),
       max 0 (Real.pi-x-y) * weight a x * weight a y) =
    if x ≤ Real.pi then
      (∫ y in (0 : ℝ)..(Real.pi-x), (Real.pi-x-y) * weight a x * weight a y)
    else 0 := by
  let f (y : ℝ) := max 0 (Real.pi-x-y) * weight a x * weight a y
  have hf : Continuous f := by unfold f weight; fun_prop
  by_cases h : x ≤ Real.pi
  · rw [if_pos h]
    have h₀ : 0 ≤ Real.pi-x := sub_nonneg.mpr h
    have h₁ : Real.pi-x ≤ 2*Real.pi := by linarith [hx.1, Real.pi_pos]
    change (∫ y in (0 : ℝ)..(2 * Real.pi), f y) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (Real.pi-x)) (hf.intervalIntegrable (Real.pi-x) _)]
    have hl : (∫ y in (0 : ℝ)..(Real.pi-x), f y) =
        ∫ y in (0 : ℝ)..(Real.pi-x), (Real.pi-x-y) * weight a x * weight a y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le h₀] at hy
      simp only [f, max_eq_right (sub_nonneg.mpr hy.2)]
    have hr : (∫ y in (Real.pi-x)..(2*Real.pi), f y) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le h₁] at hy
      simp [f, max_eq_left (sub_nonpos.mpr hy.1)]
    rw [hl, hr, add_zero]
  · rw [if_neg h]
    calc
      _ = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by positivity : 0 ≤ 2*Real.pi)] at hy
        have hh : Real.pi-x-y ≤ 0 := by linarith [hy.1, lt_of_not_ge h]
        simp [max_eq_left hh]
      _ = 0 := by simp

theorem rect_eq_triangle (a : ℝ) : rectIntegral a = -2 * triangleIntegral a := by
  let L : ℝ := 2 * Real.pi
  let f (x y : ℝ) := (x-y) * weight a x * weight a y
  let g (x y : ℝ) := max 0 (x-y-Real.pi) * weight a x * weight a y
  have hf : Continuous (Function.uncurry f) := by unfold Function.uncurry f weight; fun_prop
  have hg : Continuous (Function.uncurry g) := by unfold Function.uncurry g weight; fun_prop
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hc := fixed_integral_continuous (f := f) hf hL
  have hd := fixed_integral_continuous (f := g) hg hL
  have hx (x : ℝ) : (∫ y in (0 : ℝ)..L, min (x-y) (L-(x-y)) * weight a x * weight a y) =
      (∫ y in (0 : ℝ)..L, f x y) - 2 * (∫ y in (0 : ℝ)..L, g x y) := by
    have he (y : ℝ) : min (x-y) (L-(x-y)) * weight a x * weight a y =
        f x y - 2 * g x y := by
      dsimp [L, f, g]
      rw [splitting_min]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub (f := f x) (g := fun y => 2 * g x y)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul (hg.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  unfold rectIntegral
  change (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, min (x-y) (L-(x-y)) * weight a x * weight a y) = _
  simp_rw [hx]
  rw [intervalIntegral.integral_sub (f := fun x => ∫ y in (0 : ℝ)..L, f x y)
      (g := fun x => 2 * ∫ y in (0 : ℝ)..L, g x y) (hc.intervalIntegrable _ _)
      ((continuous_const.mul hd).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      affinePart_zero a, zero_sub]
  rw [neg_mul]
  congr 1
  let k (x y : ℝ) := max 0 (Real.pi-x-y) * weight a x * weight a y
  have hk : Continuous (Function.uncurry k) := by unfold Function.uncurry k weight; fun_prop
  have hs : (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g x y) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, g (L-x) y := by
    symm
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun x => ∫ y in (0 : ℝ)..L, g x y) (a := 0) (b := L) L)
  rw [hs]
  have hpoint (x y : ℝ) : g (L-x) y = k x y := by
    dsimp [g, k, L]
    rw [weight_reflect, show 2*Real.pi-x-y-Real.pi = Real.pi-x-y by ring]
  simp_rw [hpoint]
  have hd' := fixed_integral_continuous hk hL
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd'.intervalIntegrable 0 Real.pi) (hd'.intervalIntegrable Real.pi L)]
  have he : (∫ x in Real.pi..L, ∫ y in (0 : ℝ)..L, k x y) = 0 := by
    calc
      _ = ∫ _ in Real.pi..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x h
        rw [uIcc_of_le (by dsimp [L]; linarith [Real.pi_pos])] at h
        have hx' : x ∈ Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le.trans h.1, h.2⟩
        change (∫ y in (0 : ℝ)..(2 * Real.pi),
          max 0 (Real.pi-x-y) * weight a x * weight a y) = 0
        rw [clip_split a x hx']
        by_cases h' : x ≤ Real.pi
        · have hEq : x = Real.pi := le_antisymm h' h.1
          simp [hEq]
        · simp [h']
      _ = 0 := by simp
  rw [he, add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro x h
  rw [uIcc_of_le Real.pi_pos.le] at h
  have hx' : x ∈ Icc 0 (2 * Real.pi) := ⟨h.1, h.2.trans (by linarith [Real.pi_pos])⟩
  change (∫ y in (0 : ℝ)..(2 * Real.pi),
    max 0 (Real.pi-x-y) * weight a x * weight a y) = _
  rw [clip_split a x hx', if_pos h.2]

theorem integral_ramp_cos (b q : ℝ) (hq : q ≠ 0) :
    (∫ y in (0 : ℝ)..b, (b-y) * Real.cos (q*y)) = (1-Real.cos (q*b))/q^2 := by
  let F (y : ℝ) := (b-y)*Real.sin (q*y)/q - Real.cos (q*y)/q^2
  have hd (y : ℝ) : HasDerivAt F ((b-y)*Real.cos (q*y)) y := by
    have hlinear : HasDerivAt (fun z : ℝ => q*z) q y := by
      simpa using (hasDerivAt_id y).const_mul q
    have hsin := hlinear.sin
    have hcos := hlinear.cos
    have hsub : HasDerivAt (fun z : ℝ => b-z) (-1) y := (hasDerivAt_id y).const_sub b
    have h := ((hsub.mul hsin).div_const q).sub (hcos.div_const (q^2))
    convert h using 1
    all_goals first | rfl | (field_simp [hq]; ring)
  have hc : Continuous (fun y : ℝ => (b-y) * Real.cos (q*y)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)]
  simp [F, sub_div]
  ring

private theorem integral_cos_int (k : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ)*x)) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hc : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [if_neg hk, intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos]
    simp [Real.sin_int_mul_pi]

private theorem integral_cos_cos (m n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ)*x)*Real.cos ((n : ℝ)*x)) =
      if m = n then if m = 0 then Real.pi else Real.pi/2 else 0 := by
  have h (x : ℝ) : Real.cos ((m : ℝ)*x)*Real.cos ((n : ℝ)*x) =
      (1/2 : ℝ) * (Real.cos ((((m : ℤ)-n : ℤ) : ℝ)*x) + Real.cos ((((m : ℤ)+n : ℤ) : ℝ)*x)) := by
    push_cast
    rw [sub_mul, add_mul, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (f := fun x => Real.cos ((((m : ℤ)-n : ℤ) : ℝ)*x))
    (g := fun x => Real.cos ((((m : ℤ)+n : ℤ) : ℝ)*x))
    ((by fun_prop : Continuous (fun x : ℝ => Real.cos ((((m : ℤ)-n : ℤ) : ℝ)*x))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => Real.cos ((((m : ℤ)+n : ℤ) : ℝ)*x))).intervalIntegrable _ _),
    integral_cos_int, integral_cos_int]
  by_cases hmn : m = n
  · subst n
    by_cases hm : m = 0
    · subst m
      simp
      ring
    · have hsum : (m : ℤ) + (m : ℤ) ≠ 0 := by omega
      simp [hm, hsum]
      ring
  · have hsum : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
    have hdiff : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsum, hdiff]

private theorem integral_ramp (b : ℝ) :
    (∫ y in (0 : ℝ)..b, b-y) = b^2/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => b) (g := fun y => y)
    (continuous_const.intervalIntegrable 0 b) (continuous_id.intervalIntegrable 0 b),
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  ring

private theorem integral_ramp_sq_cos (q : ℝ) (hq : q ≠ 0) (hs : Real.sin (q*Real.pi) = 0) :
    (∫ x in (0 : ℝ)..Real.pi, (Real.pi-x)^2/2 * Real.cos (q*x)) = Real.pi/q^2 := by
  let F (x : ℝ) := (Real.pi-x)^2/2 * Real.sin (q*x)/q -
    (Real.pi-x)*Real.cos (q*x)/q^2 - Real.sin (q*x)/q^3
  have hd (x : ℝ) : HasDerivAt F ((Real.pi-x)^2/2 * Real.cos (q*x)) x := by
    have hl : HasDerivAt (fun z : ℝ => q*z) q x := by
      simpa using (hasDerivAt_id x).const_mul q
    have hsx := hl.sin
    have hcx := hl.cos
    have hsub : HasDerivAt (fun z : ℝ => Real.pi-z) (-1) x := (hasDerivAt_id x).const_sub _
    have h := ((((hsub.pow 2).div_const 2).mul hsx).div_const q).sub
      ((hsub.mul hcx).div_const (q^2)) |>.sub (hsx.div_const (q^3))
    convert h using 1
    all_goals first | rfl | (simp only [Pi.pow_apply, Nat.reduceSub]; field_simp [hq]; ring)
  have hc : Continuous (fun x : ℝ => (Real.pi-x)^2/2 * Real.cos (q*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp [F, hs]

theorem triangular_cosines (m n : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..(Real.pi-x),
      (Real.pi-x-y) * Real.cos ((m : ℝ)*x) * Real.cos ((n : ℝ)*y)) = cosineKernel m n := by
  have hi (x : ℝ) : (∫ y in (0 : ℝ)..(Real.pi-x),
      (Real.pi-x-y) * Real.cos ((m : ℝ)*x) * Real.cos ((n : ℝ)*y)) =
    Real.cos ((m : ℝ)*x) * (∫ y in (0 : ℝ)..(Real.pi-x),
      (Real.pi-x-y) * Real.cos ((n : ℝ)*y)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext y
    ring
  simp_rw [hi]
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, integral_ramp]
    by_cases hm : m = 0
    · subst m
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, cosineKernel, if_true]
      simp_rw [div_eq_mul_inv]
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2)
        (a := 0) (b := Real.pi) Real.pi
      rw [intervalIntegral.integral_mul_const]
      simp [sub_self, sub_zero, integral_pow] at h
      rw [h]
      ring
    · rw [show cosineKernel m 0 = Real.pi/(m : ℝ)^2 by simp [cosineKernel, hm] ]
      simpa only [mul_comm] using integral_ramp_sq_cos (m : ℝ) (by exact_mod_cast hm)
        (Real.sin_nat_mul_pi m)
  · have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp_rw [integral_ramp_cos _ _ hnc, mul_sub ((n : ℝ)), Real.cos_nat_mul_pi_sub]
    have hs (x : ℝ) :
        Real.cos ((m : ℝ)*x) * ((1-(-1 : ℝ)^n*Real.cos ((n : ℝ)*x))/(n : ℝ)^2) =
        ((Real.cos ((m : ℝ)*x)) - (-1 : ℝ)^n *
          (Real.cos ((m : ℝ)*x)*Real.cos ((n : ℝ)*x))) * ((n : ℝ)^2)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    simp_rw [hs]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun x => Real.cos ((m : ℝ)*x))
        (g := fun x => (-1 : ℝ)^n * (Real.cos ((m : ℝ)*x)*Real.cos ((n : ℝ)*x)))
        ((by fun_prop : Continuous (fun x : ℝ => Real.cos ((m : ℝ)*x))).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => (-1 : ℝ)^n *
          (Real.cos ((m : ℝ)*x)*Real.cos ((n : ℝ)*x)))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos_cos]
    have hsingle (k : ℕ) : (∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ)*x)) =
        if k = 0 then Real.pi else 0 := by exact_mod_cast integral_cos_int (k : ℤ)
    rw [hsingle]
    by_cases hm : m = 0
    · subst m
      simp [cosineKernel, hn, Ne.symm hn, div_eq_mul_inv]
    · by_cases hmn : m = n
      · simp [cosineKernel, hn, hmn, div_eq_mul_inv]
        ring
      · simp [cosineKernel, hn, hm, hmn]

private theorem cos_frequency (p : ℕ × ℕ) (x : ℝ) :
    Real.cos ((frequency p : ℝ)*x) = Real.cos (((p.1 : ℝ) - p.2)*x) := by
  by_cases hp : p.2 ≤ p.1
  · simp [frequency, Nat.dist_eq_sub_of_le_right hp, Nat.cast_sub hp]
  · have hq : p.1 ≤ p.2 := le_of_lt (lt_of_not_ge hp)
    rw [frequency, Nat.dist_eq_sub_of_le hq, Nat.cast_sub hq,
      ← Real.cos_neg (((p.1 : ℝ) - p.2)*x)]
    congr 1
    ring

theorem summable_pairCoefficient (a : ℝ) : Summable (fun p => ‖pairCoefficient a p‖) := by
  have h : Summable (fun n => ‖expCoefficient a n‖) :=
    NormedSpace.norm_expSeries_div_summable (a/2 : ℝ)
  exact h.mul_norm h

private theorem complex_exp_sum (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem hasSum_exp_pair (z u : ℂ) : HasSum
    (fun p : ℕ × ℕ => z^p.1/(p.1.factorial : ℂ) * (u^p.2/(p.2.factorial : ℂ)))
    (Complex.exp z * Complex.exp u) := by
  let f (z : ℂ) (n : ℕ) := z^n/(n.factorial : ℂ)
  have hg (z : ℂ) : Summable (fun n => ‖f z n‖) := NormedSpace.norm_expSeries_div_summable z
  have h : Summable (fun p : ℕ × ℕ => f z p.1 * f u p.2) :=
    summable_mul_of_summable_norm (f := f z) (g := f u) (hg z) (hg u)
  exact HasSum.mul (f := f z) (g := f u) (complex_exp_sum z) (complex_exp_sum u) h

private theorem exp_pair_value (a x : ℝ) :
    (Complex.exp (((a/2 : ℝ) : ℂ) * Complex.exp ((x : ℂ)*Complex.I)) *
      Complex.exp (((a/2 : ℝ) : ℂ) * Complex.exp (-((x : ℂ)*Complex.I)))).re = weight a x := by
  have hn : -((x : ℂ)*Complex.I) = ((-x : ℝ) : ℂ) * Complex.I := by simp
  rw [← Complex.exp_add, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  have h : ((a/2 : ℝ) : ℂ) * (Complex.cos (x : ℂ) + Complex.sin (x : ℂ)*Complex.I) +
      ((a/2 : ℝ) : ℂ) * (Complex.cos ((-x : ℝ) : ℂ) + Complex.sin ((-x : ℝ) : ℂ)*Complex.I) =
      ((a * Real.cos x : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_cos]
    push_cast
    ring
  rw [h, ← Complex.ofReal_exp, Complex.ofReal_re, weight]

private theorem exp_pair_coefficient (a x : ℝ) (p : ℕ × ℕ) :
    (((((a/2 : ℝ) : ℂ) * Complex.exp ((x : ℂ)*Complex.I))^p.1/(p.1.factorial : ℂ)) *
      ((((a/2 : ℝ) : ℂ) * Complex.exp (-((x : ℂ)*Complex.I)))^p.2/(p.2.factorial : ℂ))).re =
      pairCoefficient a p * Real.cos ((frequency p : ℝ)*x) := by
  let t : ℂ := (x : ℂ) * Complex.I
  let z : ℂ := ((a/2 : ℝ) : ℂ) * Complex.exp t
  let u : ℂ := ((a/2 : ℝ) : ℂ) * Complex.exp (-t)
  change ((z^p.1/(p.1.factorial : ℂ))*(u^p.2/(p.2.factorial : ℂ))).re = _
  have he : (z^p.1/(p.1.factorial : ℂ))*(u^p.2/(p.2.factorial : ℂ)) =
      (pairCoefficient a p : ℂ) * Complex.exp (((p.1 : ℂ) - p.2) * t) := by
    dsimp only [z,u,pairCoefficient,expCoefficient]
    push_cast
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, sub_mul]
    rw [sub_eq_add_neg, Complex.exp_add, mul_neg]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cos_frequency]
  have ht : (((p.1 : ℂ) - p.2) * t) =
      ((((p.1 : ℝ) - p.2)*x : ℝ) : ℂ) * Complex.I := by push_cast; simp [t, mul_assoc]
  rw [ht, Complex.exp_ofReal_mul_I_re]

theorem hasSum_weight_cosines (a x : ℝ) :
    HasSum (fun p : ℕ × ℕ => pairCoefficient a p * Real.cos ((frequency p : ℝ)*x)) (weight a x) := by
  let z : ℂ := ((a/2 : ℝ) : ℂ) * Complex.exp ((x : ℂ)*Complex.I)
  let u : ℂ := ((a/2 : ℝ) : ℂ) * Complex.exp (-((x : ℂ)*Complex.I))
  have hr := Complex.hasSum_re (hasSum_exp_pair z u)
  change HasSum (fun p : ℕ × ℕ => (z^p.1/(p.1.factorial : ℂ) * (u^p.2/(p.2.factorial : ℂ))).re)
    (Complex.exp z * Complex.exp u).re at hr
  rw [show (Complex.exp z * Complex.exp u).re = weight a x from exp_pair_value a x,
    show (fun p : ℕ × ℕ => (z^p.1/(p.1.factorial : ℂ) * (u^p.2/(p.2.factorial : ℂ))).re) = _
      from funext (exp_pair_coefficient a x)] at hr
  exact hr

private noncomputable def cosineTerm (a : ℝ) (p : ℕ × ℕ) (x : ℝ) : ℝ :=
  pairCoefficient a p * Real.cos ((frequency p : ℝ)*x)

private noncomputable def integrandTerm (a : ℝ) (p : FrequencyPair) (x y : ℝ) : ℝ :=
  (Real.pi-x-y) * (cosineTerm a p.1 x * cosineTerm a p.2 y)

private noncomputable def termBound (a : ℝ) (p : FrequencyPair) : ℝ :=
  ‖pairCoefficient a p.1‖ * ‖pairCoefficient a p.2‖

private theorem summable_termBound (a : ℝ) : Summable (termBound a) :=
  (summable_pairCoefficient a).mul_of_nonneg (summable_pairCoefficient a)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private theorem termBound_nonneg (a : ℝ) (p : FrequencyPair) : 0 ≤ termBound a p := by
  unfold termBound
  positivity

private theorem norm_cosineTerm_le (a x : ℝ) (p : ℕ × ℕ) :
    ‖cosineTerm a p x‖ ≤ ‖pairCoefficient a p‖ := by
  rw [cosineTerm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private theorem summable_norm_cosineTerm (a x : ℝ) : Summable fun p => ‖cosineTerm a p x‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cosineTerm_le a x) (summable_pairCoefficient a)

private theorem norm_integrandTerm_le (a : ℝ) (p : FrequencyPair) {x y : ℝ}
    (hx : x ∈ Icc 0 Real.pi) (hy : y ∈ Ioc 0 (Real.pi-x)) :
    ‖integrandTerm a p x y‖ ≤ Real.pi * termBound a p := by
  have hr : ‖Real.pi-x-y‖ ≤ Real.pi := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    linarith [hx.1, hy.1]
  unfold integrandTerm termBound
  rw [norm_mul, norm_mul]
  gcongr
  · exact norm_cosineTerm_le a x p.1
  · exact norm_cosineTerm_le a y p.2

private theorem hasSum_integrandTerm (a x y : ℝ) :
    HasSum (fun p => integrandTerm a p x y) ((Real.pi-x-y) * weight a x * weight a y) := by
  simpa only [integrandTerm, cosineTerm, mul_assoc] using
    ((hasSum_weight_cosines a x).mul (hasSum_weight_cosines a y)
      (summable_mul_of_summable_norm (summable_norm_cosineTerm a x)
        (summable_norm_cosineTerm a y))).mul_left (Real.pi-x-y)

private theorem hasSum_inner (a : ℝ) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    HasSum (fun p => ∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y)
      (∫ y in (0 : ℝ)..(Real.pi-x), (Real.pi-x-y) * weight a x * weight a y) := by
  have h₀ : 0 ≤ Real.pi-x := sub_nonneg.mpr hx.2
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun p _ => Real.pi * termBound a p)
  · intro p
    have hc : Continuous (integrandTerm a p x) := by unfold integrandTerm cosineTerm; fun_prop
    exact hc.aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall fun y hy => norm_integrandTerm_le a p hx (uIoc_of_le h₀ ▸ hy)
  · exact Filter.Eventually.of_forall fun _ _ => (summable_termBound a).mul_left Real.pi
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun y _ => hasSum_integrandTerm a x y

private theorem continuous_inner (a : ℝ) (p : FrequencyPair) :
    Continuous (fun x => ∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y) := by
  let m := frequency p.1
  let n := frequency p.2
  let c := pairCoefficient a p.1 * pairCoefficient a p.2
  have h (x : ℝ) : (∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y) =
      (c * Real.cos ((m : ℝ)*x)) *
        ∫ y in (0 : ℝ)..(Real.pi-x), (Real.pi-x-y) * Real.cos ((n : ℝ)*y) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext y
    unfold integrandTerm cosineTerm c m n
    ring
  simp_rw [h]
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, integral_ramp]
    fun_prop
  · have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp_rw [integral_ramp_cos _ _ hnc]
    fun_prop

private theorem norm_inner_le (a : ℝ) (p : FrequencyPair) {x : ℝ} (hx : x ∈ Icc 0 Real.pi) :
    ‖∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y‖ ≤ Real.pi^2 * termBound a p := by
  have h₀ := sub_nonneg.mpr hx.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.pi * termBound a p)
    (fun y hy => norm_integrandTerm_le a p hx (uIoc_of_le h₀ ▸ hy))
  apply h.trans
  rw [sub_zero, abs_of_nonneg h₀]
  calc
    _ ≤ (Real.pi * termBound a p) * Real.pi :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) (mul_nonneg Real.pi_pos.le (termBound_nonneg _ _))
    _ = _ := by ring

private theorem integral_integrandTerm (a : ℝ) (p : FrequencyPair) :
    (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y) =
      seriesTerm a p := by
  let c := pairCoefficient a p.1 * pairCoefficient a p.2
  have h (x y : ℝ) : integrandTerm a p x y =
      c * ((Real.pi-x-y) * Real.cos ((frequency p.1 : ℝ)*x) * Real.cos ((frequency p.2 : ℝ)*y)) := by
    unfold integrandTerm cosineTerm c
    ring
  simp_rw [h, intervalIntegral.integral_const_mul]
  rw [triangular_cosines]
  rfl

theorem factorial_series (a : ℝ) :
    Summable (fun p => ‖seriesTerm a p‖) ∧
    rectIntegral a = -2 * ∑' p, seriesTerm a p := by
  have ho : HasSum
      (fun p => ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y)
      (triangleIntegral a) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun p _ => Real.pi^2 * termBound a p)
    · intro p
      exact (continuous_inner a p).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall fun x hx =>
        norm_inner_le a p (Ioc_subset_Icc_self (uIoc_of_le Real.pi_pos.le ▸ hx))
    · exact Filter.Eventually.of_forall fun _ _ => (summable_termBound a).mul_left (Real.pi^2)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun _ hx =>
        hasSum_inner a (Ioc_subset_Icc_self (uIoc_of_le Real.pi_pos.le ▸ hx))
  simp_rw [integral_integrandTerm] at ho
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_termBound a).mul_left (Real.pi^3))
    intro p
    rw [← integral_integrandTerm]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
      (f := fun x => ∫ y in (0 : ℝ)..(Real.pi-x), integrandTerm a p x y)
      (C := Real.pi^2 * termBound a p)
      (fun _ hx => norm_inner_le a p (Ioc_subset_Icc_self (uIoc_of_le Real.pi_pos.le ▸ hx)))
    apply hb.trans
    rw [sub_zero, abs_of_nonneg Real.pi_pos.le]
    ring_nf
    rfl
  · rw [rect_eq_triangle, ho.tsum_eq]

end SignedCosineIntegral

theorem OMA.solution : type_of% @OMA.S_mo_412017.main :=
  SignedCosineIntegral.factorial_series
