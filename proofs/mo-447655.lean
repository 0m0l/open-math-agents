import OMAStatements.S_mo_447655

open OMA.S_mo_447655
open MeasureTheory Set Filter Topology Function
open scoped ContDiff Interval

namespace OMA.P_mo_447655

noncomputable def U (x : ℝ) := Real.smoothTransition (4*x-1) * Real.sinh (x-1)
noncomputable def G := deriv U
noncomputable def F (x : ℝ) := U x - deriv G x

lemma smoothU : ContDiff ℝ ∞ U := by
  unfold U
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.contDiff_sinh.comp (by fun_prop))

lemma smoothG : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.mp smoothU |>.2

lemma smoothF : ContDiff ℝ ∞ F := smoothU.sub (contDiff_infty_iff_deriv.mp smoothG).2

lemma zeroU (x : ℝ) (hx : x < 1/4) : U x = 0 := by
  unfold U
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma rightU (x : ℝ) (hx : 1/2 < x) : U x = Real.sinh (x-1) := by
  unfold U
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma zeroG (x : ℝ) (hx : x < 1/4) : G x = 0 := by
  have e : U =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Iio_mem_nhds hx] with y hy using zeroU y hy
  simpa [G] using e.deriv_eq

lemma rightG (x : ℝ) (hx : 1/2 < x) : G x = Real.cosh (x-1) := by
  have e : U =ᶠ[𝓝 x] (fun y => Real.sinh (y-1)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using rightU y hy
  rw [G, e.deriv_eq]
  simpa using ((Real.hasDerivAt_sinh (x-1)).comp x ((hasDerivAt_id x).sub_const 1)).deriv

lemma zeroF (x : ℝ) (hx : x ∉ Icc (1/4 : ℝ) (1/2)) : F x = 0 := by
  have h : x < 1/4 ∨ 1/2 < x := by by_contra hn; push_neg at hn; exact hx ⟨hn.1, hn.2⟩
  rcases h with h | h
  · have e : G =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds h] with y hy using zeroG y hy
    simp [F, zeroU x h, e.deriv_eq]
  · have e : G =ᶠ[𝓝 x] (fun y => Real.cosh (y-1)) := by
      filter_upwards [Ioi_mem_nhds h] with y hy using rightG y hy
    rw [F, rightU x h, e.deriv_eq]
    have d := ((Real.hasDerivAt_cosh (x-1)).comp x ((hasDerivAt_id x).sub_const 1)).deriv
    simpa using congrArg (fun y => Real.sinh (x-1) - y) d

lemma U1 : U 1 = 0 := by rw [rightU 1 (by norm_num)]; norm_num

lemma profile_interval (h : ℝ → ℝ) (x : ℝ) (hx : x ∈ Icc 0 1) :
    profile h x = ∫ y in 1..x, h y := by
  rw [profile, if_pos hx.2, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.2,
    Measure.restrict_restrict measurableSet_Ioi]
  rw [show Ioi x ∩ Ioc (0:ℝ) 1 = Ioc x 1 by
    apply Set.ext; intro y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · intro a; exact ⟨a.1,a.2.2⟩
    · intro a; exact ⟨a.1,lt_of_le_of_lt hx.1 a.1,a.2⟩]

lemma profile_eq (x : ℝ) (hx : x ∈ Icc 0 1) : profile G x = U x := by
  rw [profile_interval G x hx, G, intervalIntegral.integral_deriv_of_contDiffOn_uIcc
    ((smoothU.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)]
  simp [U1, G]

lemma profile_right (x : ℝ) (hx : 1 ≤ x) : profile G x = 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x; rw [profile_eq 1 (by norm_num), U1]
  · simp [profile, not_le.mpr h]

lemma continuousProfile : ContinuousOn (profile G) (Icc 0 2) := by
  apply (smoothU.continuous.comp (continuous_id.min continuous_const : Continuous fun x : ℝ => min x 1)).continuousOn.congr
  intro x hx
  by_cases h : x ≤ 1
  · simpa [min_eq_left h] using profile_eq x ⟨hx.1,h⟩
  · simp [min_eq_right (le_of_not_ge h), U1, profile_right x (le_of_not_ge h)]

lemma restricted_eq {f h : ℝ → ℝ} (e : EqOn f h (Ioc 0 1)) :
    (∫ x, f x ∂localMeasure) = ∫ x, h x ∂localMeasure :=
  setIntegral_congr_fun measurableSet_Ioc e

lemma weak : HasMixedWeakDerivative (profile G) G := by
  intro φ hs ht
  have dφ := (contDiff_infty_iff_deriv.mp hs).2
  have dU := (contDiff_infty_iff_deriv.mp smoothU).1
  have d := (contDiff_infty_iff_deriv.mp hs).1
  have b := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (dU x).hasDerivAt) (fun x _ => (d x).hasDerivAt)
    (smoothG.continuous.intervalIntegrable 0 1) (dφ.continuous.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at b
  rw [restricted_eq (h := fun x => U x * deriv φ x) (fun x hx => by rw [profile_eq x ⟨hx.1.le,hx.2⟩])]
  simpa [U1, ht 0 (by norm_num), G] using b

lemma variational (h : ℝ → ℝ) (hh : DerivativeData h) :
    (∫ x, G x * h x ∂localMeasure) +
      (∫ x, (profile G x - F x) * profile h x ∂localMeasure) = 0 := by
  let P (x : ℝ) := ∫ y in 1..x, h y
  have ih : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hh.1
  have acP : AbsolutelyContinuousOnInterval P 0 1 :=
    ih.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have acG : AbsolutelyContinuousOnInterval G 0 1 :=
    (smoothG.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have eqh : ∀ᵐ x ∂localMeasure, deriv P x = h x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ih.ae_hasDerivAt_integral] with x hx hx'
    exact (hx (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact ⟨hx'.1.le,hx'.2⟩) 1 (by simp)).deriv
  have b := acG.integral_mul_deriv_eq_deriv_mul acP
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at b
  change (∫ x, G x * deriv P x ∂localMeasure) = _ at b
  rw [integral_congr_ae (eqh.mono fun x hx => by rw [hx])] at b
  rw [restricted_eq (f := fun x => (profile G x - F x) * profile h x) (h := fun x => deriv G x * P x) (fun x hx => by
    change (profile G x - F x) * profile h x = deriv G x * P x
    rw [profile_eq x ⟨hx.1.le,hx.2⟩, profile_interval h x ⟨hx.1.le,hx.2⟩, F]; dsimp [P]; ring)]
  simp [P, zeroG 0 (by norm_num)] at b
  linarith

noncomputable def Q (n : ℕ) (x : ℝ) := G x * Real.smoothTransition ((n:ℝ)*(1-x))

lemma smoothQ (n : ℕ) : ContDiff ℝ ∞ (Q n) := by
  unfold Q
  exact smoothG.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma approximation : HasMixedApproximation (profile G) G := by
  let E (n : ℕ) (x : ℝ) := |Q n x-G x| + (Q n x-G x)^2
  have cE (n : ℕ) : Continuous (E n) := by
    have c := (smoothQ n).continuous.sub smoothG.continuous
    exact c.abs.add (c.pow 2)
  have bound (n : ℕ) (x : ℝ) : |Q n x - G x| ≤ |G x| := by
    rw [Q, ← mul_sub_one, abs_mul]
    have h₁ := Real.smoothTransition.nonneg ((n:ℝ)*(1-x))
    have h₂ := Real.smoothTransition.le_one ((n:ℝ)*(1-x))
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have lim : Tendsto (fun n => ∫ x, E n x ∂localMeasure) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence (μ := localMeasure)
      (F := E) (f := fun _ => (0:ℝ)) (fun x => |G x| + (G x)^2)
      (fun n => (cE n).aestronglyMeasurable)
      (show Integrable (fun x => |G x| + (G x)^2) localMeasure from
        (show Continuous (fun x => |G x| + (G x)^2) from smoothG.continuous.abs.add (smoothG.continuous.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [E]; positivity)]
        have h := bound n x
        have h' := abs_nonneg (Q n x - G x)
        have h'' := abs_nonneg (G x)
        nlinarith [sq_abs (Q n x-G x), sq_abs (G x)])
      (by
        have a : ∀ᵐ x ∂localMeasure, x < 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff] ] with x hx hx'
          exact lt_of_le_of_ne hx'.2 hx
        filter_upwards [a] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(1-x))] with n hn
        have h : 1 ≤ (n:ℝ)*(1-x) := (div_le_iff₀ (by linarith : 0 < 1-x)).mp hn
        simp [E, Q, Real.smoothTransition.one_of_one_le h]))
  intro ε hε
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  let v (x : ℝ) := ∫ y in 1..x, Q n y
  have dv (x : ℝ) : HasDerivAt v (Q n x) x :=
    intervalIntegral.integral_hasDerivAt_right ((smoothQ n).continuous.intervalIntegrable 1 x)
      (smoothQ n).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter (smoothQ n).continuous.continuousAt
  have dv' : deriv v = Q n := funext fun x => (dv x).deriv
  have cv : ContDiff ℝ ∞ v := contDiff_infty_iff_deriv.mpr ⟨fun x => (dv x).differentiableAt, dv' ▸ smoothQ n⟩
  have vz (x : ℝ) (hx : 1 ≤ x) : v x = 0 := by
    unfold v
    rw [intervalIntegral.integral_of_le hx]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hb : (n:ℝ)*(1-y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [hy.1])
    simp [Q, Real.smoothTransition.zero_of_nonpos hb]
  have iE : Integrable (E n) localMeasure := (cE n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ce : Continuous (fun x => Q n x-G x) := (smoothQ n).continuous.sub smoothG.continuous
  refine ⟨v, cv, vz, ?_, ?_⟩
  · intro x hx
    by_cases h : x ≤ 1
    · rw [profile_interval G x ⟨hx.1,h⟩, show v x = ∫ y in 1..x, Q n y from rfl,
        ← intervalIntegral.integral_sub ((smoothQ n).continuous.intervalIntegrable _ _)
          (smoothG.continuous.intervalIntegrable _ _), intervalIntegral.integral_symm,
        abs_neg, intervalIntegral.integral_of_le h]
      apply lt_of_le_of_lt _ hn
      calc
        |∫ y in Ioc x 1, (Q n y-G y)| ≤ ∫ y in Ioc x 1, |Q n y-G y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioc x 1)) (fun y => Q n y-G y)
        _ ≤ ∫ y, |Q n y-G y| ∂localMeasure :=
          setIntegral_mono_set (ce.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (ae_of_all _ fun y => abs_nonneg _) (ae_of_all _ fun y hy => ⟨lt_of_le_of_lt hx.1 hy.1,hy.2⟩)
        _ ≤ ∫ y, E n y ∂localMeasure :=
          integral_mono (ce.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self) iE (fun y => by dsimp [E]; linarith [sq_nonneg (Q n y-G y)])
    · rw [vz x (le_of_not_ge h), profile_right x (le_of_not_ge h)]; simpa
  · rw [dv']
    exact lt_of_le_of_lt (integral_mono ((ce.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) iE
      (fun x => by dsimp [E]; linarith [abs_nonneg (Q n x-G x)])) hn

lemma noSmooth : ¬ ∃ v : ℝ → ℝ, ContDiffOn ℝ 1 v (Ioo 0 2) ∧
    v =ᵐ[volume.restrict (Ioo 0 2)] profile G := by
  rintro ⟨v, hv, he⟩
  have e := Measure.eqOn_Ioo_of_ae_eq volume he hv.continuousOn (continuousProfile.mono Ioo_subset_Icc_self)
  have d := (hv.differentiableOn (by norm_num) 1 (by norm_num)).differentiableAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have a : HasDerivWithinAt v (G 1) (Icc (1/2) 1) 1 := by
    refine ((contDiff_infty_iff_deriv.mp smoothU).1 1).hasDerivAt.hasDerivWithinAt.congr_of_mem ?_ (by norm_num)
    intro x hx
    rw [e (show x ∈ Ioo 0 2 from ⟨by linarith [hx.1],by linarith [hx.2]⟩), profile_eq x ⟨by linarith [hx.1],hx.2⟩]
  have b : HasDerivWithinAt v 0 (Icc 1 (3/2)) 1 := by
    refine (hasDerivAt_const (x := (1:ℝ)) (c := (0:ℝ))).hasDerivWithinAt.congr_of_mem ?_ (by norm_num)
    intro x hx
    rw [e (show x ∈ Ioo 0 2 from ⟨by linarith [hx.1],by linarith [hx.2]⟩),profile_right x hx.1]
  have a' := a.derivWithin (uniqueDiffOn_Icc (by norm_num : (1/2:ℝ) < 1) 1 (by norm_num))
  have b' := b.derivWithin (uniqueDiffOn_Icc (by norm_num : (1:ℝ) < 3/2) 1 (by norm_num))
  rw [d.derivWithin (uniqueDiffOn_Icc (by norm_num : (1/2:ℝ) < 1) 1 (by norm_num))] at a'
  rw [d.derivWithin (uniqueDiffOn_Icc (by norm_num : (1:ℝ) < 3/2) 1 (by norm_num))] at b'
  rw [rightG 1 (by norm_num)] at a'
  norm_num at a'
  linarith

end OMA.P_mo_447655

open OMA.P_mo_447655

theorem OMA.solution : type_of% @OMA.S_mo_447655.main := by
  refine ⟨F, G, smoothF, ?_, ?_, ⟨?_, ?_⟩, continuousProfile, weak, approximation, variational, noSmooth⟩
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx => by
      by_contra h; exact hx (zeroF x h))
  · intro x hx
    exact zeroF x (fun h => hx ⟨by linarith [h.1],by linarith [h.2]⟩)
  · exact smoothG.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (smoothG.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
