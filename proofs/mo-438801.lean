import OMAStatements.S_mo_438801

open OMA.S_mo_438801 MeasureTheory Set Filter Real
open scoped Topology

namespace OMA.P_mo_438801

noncomputable def D (a x y : ℝ) := (a-x)^2+y^2
noncomputable def u (a x y : ℝ) := 1 / (4 * D a x y ^ 2)

lemma dx (a x y : ℝ) : HasDerivAt (fun t => D a t y) (-2*(a-x)) x := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun t : ℝ => a-t) (-1) x := hi.const_sub a
  have h' := (h.pow 2).add_const (y^2)
  change HasDerivAt (fun t => D a t y) _ x at h'
  exact h'.congr_deriv (by norm_num <;> ring)

lemma dy (a x y : ℝ) : HasDerivAt (fun t => D a x t) (2*y) y := by
  have h : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
  have h' := (h.pow 2).const_add ((a-x)^2)
  change HasDerivAt (fun t => D a x t) _ y at h'
  exact h'.congr_deriv (by norm_num <;> ring)

lemma grad (a x y : ℝ) (h : 0 < D a x y) :
    euclideanGradient (u a) x y = ((a-x)/D a x y ^ 3, -y/D a x y ^ 3) := by
  have hx := dx a x y
  have hy := dy a x y
  have Hx := (hasDerivAt_const x (1:ℝ)).div ((hx.pow 2).const_mul 4) (by change 4 * D a x y ^ 2 ≠ 0; positivity)
  have Hy := (hasDerivAt_const y (1:ℝ)).div ((hy.pow 2).const_mul 4) (by change 4 * D a x y ^ 2 ≠ 0; positivity)
  unfold euclideanGradient
  congr 1
  · calc
      deriv (fun t => u a t y) x = _ := Hx.deriv
      _ = (a-x)/D a x y ^ 3 := by dsimp; field_simp <;> ring
  · calc
      deriv (u a x) y = _ := Hy.deriv
      _ = -y/D a x y ^ 3 := by dsimp; field_simp <;> ring

lemma wt (a x y : ℝ) (h : 0 < D a x y) : weight (u a) x y = D a x y ^ 2 := by
  unfold weight euclideanGradientNorm
  rw [grad a x y h]
  simp only [Prod.fst, Prod.snd, div_pow, neg_pow, Even.neg_pow (by decide : Even (2:ℕ))]
  rw [← add_div, ← show D a x y = (a-x)^2+y^2 from rfl, ← pow_mul]
  have he : (D a x y) ^ (3*2 : ℕ) = (D a x y ^ 3)^2 := by ring
  rw [he, Real.sqrt_div (le_of_lt h), Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_sub h, ← Real.rpow_mul h.le]
  norm_num

lemma fl (a x y : ℝ) (h : 0 < D a x y) :
    flux (u a) x y = ((a-x)/D a x y, -y/D a x y) := by
  unfold flux
  rw [wt a x y h, grad a x y h]
  simp only [Prod.fst, Prod.snd]
  congr 1 <;> field_simp <;> ring

lemma harm (a : ℝ) (ha : 1 < a) : isPHarmonicNearDisk (u a) := by
  have hcont : Continuous (fun z : ℝ × ℝ => D a z.1 z.2) := by unfold D; fun_prop
  refine ⟨{z | 0 < D a z.1 z.2}, isOpen_lt continuous_const hcont, ?_, ?_, ?_⟩
  · intro x y h
    change 0 < D a x y
    unfold D
    nlinarith [sq_nonneg (a-x), sq_nonneg y, sq_nonneg (x-1)]
  · unfold u
    apply ContDiffOn.div
    · fun_prop
    · unfold D; fun_prop
    · intro z hz
      change 0 < D a z.1 z.2 at hz
      positivity
  · intro x y h
    change 0 < D a x y at h
    have hx := dx a x y
    have hy := dy a x y
    have hx' := ((hasDerivAt_const x a).sub (hasDerivAt_id x)).div hx h.ne'
    have hy' := ((hasDerivAt_id y).neg).div hy h.ne'
    have h1 : ∀ᶠ t in 𝓝 x, 0 < D a t y := ContinuousAt.eventually_lt continuousAt_const hx.continuousAt h
    have h2 : ∀ᶠ t in 𝓝 y, 0 < D a x t := ContinuousAt.eventually_lt continuousAt_const hy.continuousAt h
    have e1 := hx'.congr_of_eventuallyEq (h1.mono fun t ht => congrArg Prod.fst (fl a t y ht))
    have e2 := hy'.congr_of_eventuallyEq (h2.mono fun t ht => congrArg Prod.snd (fl a x t ht))
    unfold fluxDivergence
    rw [e1.deriv, e2.deriv]
    dsimp
    field_simp
    unfold D
    ring

noncomputable def Q (a t : ℝ) := D a (cos t) (sin t)
lemma qform (a t : ℝ) : Q a t = (a-1)^2+2*a*(1-cos t) := by
  unfold Q D
  nlinarith [sin_sq_add_cos_sq t]

lemma qpos (a : ℝ) (ha : 1 < a) (t : ℝ) : 0 < Q a t := by
  rw [qform]
  nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr (cos_le_one t))]

lemma surf (f : ℂ → ℝ) : surfaceIntegral f = ∫ t in -π..π, f (circleMap 0 1 t) := by
  unfold surfaceIntegral
  simp [deriv_circleMap, norm_mul, norm_circleMap_zero]

lemma mean_eq (a : ℝ) : unweightedMean (u a) = (∫ t in -π..π, 1/(4*Q a t^2))/(2*π) := by
  unfold unweightedMean
  rw [surf]
  simp [circleMap_zero_re, circleMap_zero_im, u, Q]

lemma dev_eq (a : ℝ) (ha : 1 < a) :
    weightedDeviation (u a) = ∫ t in -π..π, (1/(4*Q a t^2)-unweightedMean (u a))^2 * Q a t^2 := by
  unfold weightedDeviation
  rw [surf]
  simp only [circleMap_zero_re, circleMap_zero_im, one_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [wt _ _ _ (qpos a ha t)]
  rfl

lemma en_eq (a : ℝ) (ha : 1 < a) :
    weightedEnergy (u a) = ∫ t in -π..π, a^2*sin t^2 / Q a t^4 := by
  unfold weightedEnergy
  rw [surf]
  apply intervalIntegral.integral_congr
  intro t ht
  unfold tangentDerivative
  simp only [circleMap_zero_re, circleMap_zero_im, one_mul]
  rw [grad _ _ _ (qpos a ha t), wt _ _ _ (qpos a ha t)]
  change (-( (a-cos t)/Q a t^3)*sin t + (-sin t/Q a t^3)*cos t)^2 * Q a t^2 = _
  field_simp
  ring

lemma int_bounds {f : ℝ → ℝ} (hf : Continuous f) {l r k : ℝ} (hlr : l ≤ r)
    (h : ∀ t ∈ Icc l r, f t ≤ k) : (∫ t in l..r, f t) ≤ (r-l)*k := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) hlr (hf.intervalIntegrable l r)
    (continuous_const.intervalIntegrable l r) h

lemma int_lower {f : ℝ → ℝ} (hf : Continuous f) {l r k : ℝ} (hlr : l ≤ r)
    (h : ∀ t ∈ Icc l r, k ≤ f t) : (r-l)*k ≤ (∫ t in l..r, f t) := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) hlr
    (continuous_const.intervalIntegrable l r) (hf.intervalIntegrable l r) h

end OMA.P_mo_438801

open OMA.P_mo_438801

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438801.main) := by
  rintro ⟨C,hC,H⟩
  let s : ℝ := 1/(10000000000*(C+1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1/4 := by dsimp [s]; apply (div_le_iff₀ (by positivity)).2; nlinarith
  have hsmall : 10000000000*C*s < 1 := by dsimp [s]; field_simp; nlinarith
  let a : ℝ := 1+s^2
  have ha : 1 < a := by dsimp [a]; nlinarith [sq_pos_of_pos hs]
  have ha' : a ≤ 2 := by dsimp [a]; nlinarith
  have qp := qpos a ha
  have qc : Continuous (Q a) := by unfold Q D; fun_prop
  have qlow (t : ℝ) : s^4 ≤ Q a t := by
    rw [qform]
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ 1+s^2 by positivity) (sub_nonneg.mpr (cos_le_one t))]
  have pb : (3:ℝ) < π ∧ π < 4 := ⟨pi_gt_three, pi_lt_four⟩
  let f : ℝ → ℝ := fun t => 1/(4*Q a t^2)
  have fc : Continuous f := continuous_const.div (continuous_const.mul (qc.pow 2)) (fun t => by have := qp t; positivity)
  have fn (t : ℝ) : 0 ≤ f t := by dsimp [f]; positivity
  have mlo : 1/(288*s^6) ≤ unweightedMean (u a) := by
    have b : ∀ t ∈ Icc 0 (s^2), 1/(36*s^8) ≤ f t := by
      intro t ht
      have hq : Q a t ≤ 3*s^4 := by
        rw [qform]
        have hh := one_sub_sq_div_two_le_cos (x := t)
        have ht2 : t^2 ≤ s^4 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht.2)]
        have h1 := mul_le_mul_of_nonneg_left (show 1-cos t ≤ t^2/2 by linarith) (show 0 ≤ 2*a by positivity)
        have h2 := mul_le_mul_of_nonneg_right ha' (sq_nonneg t)
        dsimp [a] at *
        nlinarith
      dsimp [f]
      apply (div_le_div_iff₀ (by positivity) (by have := qp t; positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3*s^4+Q a t by have := qp t; positivity)]
    have I := int_lower fc (sq_nonneg s) b
    have J := intervalIntegral.integral_mono_interval (μ := volume) (show -π ≤ 0 by linarith) (sq_nonneg s)
      (show s^2 ≤ π by nlinarith) (ae_of_all _ fn) (fc.intervalIntegrable (-π) π)
    rw [mean_eq]
    change 1/(288*s^6) ≤ (∫ t in -π..π, f t)/(2*π)
    apply (le_div_iff₀ (by positivity)).2
    have hscale : s^2*(1/(36*s^8)) = 1/(36*s^6) := by field_simp <;> ring
    rw [sub_zero, hscale] at I
    calc
      1/(288*s^6)*(2*π) ≤ 1/(36*s^6) := by
        have : 0 < s^6 := by positivity
        field_simp
        nlinarith
      _ ≤ _ := I.trans J
  let m := unweightedMean (u a)
  have ml : 1/(288*s^6) ≤ m := mlo
  have mpos : 0 < m := lt_of_lt_of_le (by positivity) ml
  have mh : 1/2 ≤ m := by
    apply le_trans _ ml
    apply (le_div_iff₀ (by positivity)).2
    have hh : s^6 ≤ (1/4 : ℝ)^6 := pow_le_pow_left₀ hs.le hs' _
    norm_num at hh
    linarith
  let g : ℝ → ℝ := fun t => (f t-m)^2*Q a t^2
  have gc : Continuous g := ((fc.sub continuous_const).pow 2).mul (qc.pow 2)
  have gd : ∀ t ∈ Icc (π/2) π, m^2/4 ≤ g t := by
    intro t ht
    have hc := cos_nonpos_of_pi_div_two_le_of_le (ht.1) (show t ≤ π+π/2 by linarith [ht.2])
    have hq : 1 ≤ Q a t := by rw [qform]; nlinarith [mul_nonneg (show 0 ≤ a by linarith) (neg_nonneg.mpr hc)]
    have hf : f t ≤ 1/4 := by dsimp [f]; apply (div_le_div_iff₀ (by have := qp t; positivity) (by norm_num)).2; nlinarith [sq_nonneg (Q a t-1)]
    have hh : m^2/4 ≤ (f t-m)^2 := by nlinarith [mul_nonneg (show 0 ≤ m/2-f t by linarith) (show 0 ≤ 3*m/2-f t by linarith)]
    exact hh.trans (by dsimp [g]; nlinarith [mul_nonneg (sq_nonneg (f t-m)) (show 0 ≤ Q a t^2-1 by nlinarith [sq_nonneg (Q a t-1)])])
  have DI := int_lower gc (show π/2 ≤ π by linarith) gd
  have DJ := intervalIntegral.integral_mono_interval (μ := volume) (show -π ≤ π/2 by linarith) (show π/2 ≤ π by linarith) le_rfl
    (ae_of_all _ (fun t => show 0 ≤ g t by dsimp [g]; positivity)) (gc.intervalIntegrable (-π) π)
  have db : m^2/4 ≤ weightedDeviation (u a) := by
    rw [dev_eq a ha]
    exact (show m^2/4 ≤ (π-π/2)*(m^2/4) by nlinarith [mul_nonneg (sq_nonneg m) (show 0 ≤ π/2-1 by linarith)]).trans (DI.trans DJ)
  let e : ℝ → ℝ := fun t => a^2*sin t^2 / Q a t^4
  have ec : Continuous e := (continuous_const.mul (continuous_sin.pow 2)).div (qc.pow 4) (fun t => by have := qp t; positivity)
  have ebd (t : ℝ) : e t ≤ 4/Q a t^3 := by
    dsimp [e]
    have hsin : sin t^2 ≤ Q a t := by unfold Q D; linarith [sq_nonneg (a-cos t)]
    have hA : a^2 ≤ 4 := by nlinarith
    have hmul := mul_le_mul hA hsin (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
    apply (div_le_div_iff₀ (by have := qp t; positivity) (by have := qp t; positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hmul (show 0 ≤ Q a t^3 by have := qp t; positivity)]
  have ecentral (t : ℝ) : e t ≤ 4/s^12 := by
    apply (ebd t).trans
    apply (div_le_div_iff₀ (by have := qp t; positivity) (by positivity)).2
    have hp := pow_le_pow_left₀ (show 0 ≤ s^4 by positivity) (qlow t) 3
    nlinarith
  have eouter (t : ℝ) (ht : |t| ≤ π) (ht' : s ≤ |t|) : e t ≤ 256/s^11 := by
    have hco := cos_le_one_sub_mul_cos_sq ht
    have ht2 : s^2 ≤ t^2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hs.le ht' 2
    have hpi : π^2 ≤ 16 := by nlinarith
    have h1 : t^2/8 ≤ 2/π^2*t^2 := by
      have hh : (1:ℝ)/8 ≤ 2/π^2 := by apply (le_div_iff₀ (by positivity)).2; linarith
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]
    have hq : s^2/4 ≤ Q a t := by
      rw [qform]
      nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (sub_nonneg.mpr (cos_le_one t)), sq_nonneg (a-1)]
    have hp := pow_le_pow_left₀ (show 0 ≤ s^2/4 by positivity) hq 3
    have hp' : s^11 ≤ s^6 := by
      have hh : s^5 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le (show s ≤ 1 by linarith) 5
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ s^6 by positivity)]
    apply (ebd t).trans
    apply (div_le_div_iff₀ (by have := qp t; positivity) (by positivity)).2
    nlinarith
  have L := int_bounds ec (show -π ≤ -s by linarith) (k := 256/s^11) (fun t ht => eouter t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩) (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]))
  have M := int_bounds ec (show -s ≤ s by linarith) (k := 4/s^12) (fun t _ => ecentral t)
  have R := int_bounds ec (show s ≤ π by linarith) (k := 256/s^11) (fun t ht => eouter t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1))
  have eb : weightedEnergy (u a) ≤ 2056/s^11 := by
    rw [en_eq a ha]
    change (∫ t in -π..π, e t) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (ec.intervalIntegrable (-π) (-s)) (ec.intervalIntegrable (-s) π),
      ← intervalIntegral.integral_add_adjacent_intervals (ec.intervalIntegrable (-s) s) (ec.intervalIntegrable s π)]
    have hmid : (s- -s)*(4/s^12)=8/s^11 := by field_simp <;> ring
    rw [hmid] at M
    have LL := L.trans (mul_le_mul_of_nonneg_right (show -s- -π ≤ 4 by linarith) (show 0 ≤ 256/s^11 by positivity))
    have RR := R.trans (mul_le_mul_of_nonneg_right (show π-s ≤ 4 by linarith) (show 0 ≤ 256/s^11 by positivity))
    exact (add_le_add LL (add_le_add M RR)).trans_eq (by ring)
  have H' := (db.trans (H (u a) (harm a ha))).trans (mul_le_mul_of_nonneg_left eb hC)
  have hm2 := pow_le_pow_left₀ (show 0 ≤ 1/(288*s^6) by positivity) ml 2
  have bad : (1/(288*s^6))^2/4 ≤ C*(2056/s^11) := by linarith
  have hbad1 : 1/(4*(288*s^6)^2) = (1/(288*s^6))^2/4 := by field_simp <;> ring
  rw [← hbad1, ← mul_div_assoc] at bad
  have bad' := (div_le_div_iff₀ (show 0 < 4* (288*s^6)^2 by positivity) (show 0 < s^11 by positivity)).1 bad
  have hbad2 : C*2056*(4*(288*s^6)^2) = (4*288^2*2056*C*s)*s^11 := by ring
  rw [one_mul, hbad2] at bad'
  have bad'' : 1 ≤ 4*288^2*2056*C*s := by
    apply le_of_mul_le_mul_right _ (show 0 < s^11 by positivity)
    simpa only [one_mul] using bad'
  nlinarith [mul_nonneg hC hs.le]
