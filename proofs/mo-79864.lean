import OMAStatements.S_mo_79864

namespace HilbertKernel
open OMA.S_mo_79864 Set MeasureTheory Filter Real
open scoped Topology ENNReal

private noncomputable def t (x : ℝ) := min |x| 1
private noncomputable def q (x : ℝ) := -log (t x)
private noncomputable def A (x : ℝ) := (2 + q x + t x)/3
private noncomputable def B (x : ℝ) := (1 + q x + 2*t x)/3
private noncomputable def F (x : ℝ) := x * A x

private lemma t_nonneg (x : ℝ) : 0 ≤ t x := le_min (abs_nonneg _) zero_le_one
private lemma t_le (x : ℝ) : t x ≤ 1 := min_le_right _ _
private lemma q_nonneg (x : ℝ) : 0 ≤ q x := neg_nonneg.mpr (Real.log_nonpos (t_nonneg x) (t_le x))
private lemma B_bound (x : ℝ) : (1+q x)/3 ≤ B x := by dsimp [B]; linarith [t_nonneg x]
private lemma B_pos (x : ℝ) : 0 < B x := by linarith [B_bound x,q_nonneg x]
private lemma A_bound (x : ℝ) : B x ≤ A x ∧ A x ≤ B x + 1 := by
  dsimp [A,B]; constructor <;> linarith [t_le x,t_nonneg x]
private lemma F_neg (x : ℝ) : F (-x) = -F x := by simp [F,A,q,t]
private lemma B_neg (x : ℝ) : B (-x) = B x := by simp [B,q,t]
private lemma F_out {x : ℝ} (hx : 1 ≤ |x|) : F x = x := by norm_num [F,A,q,t,min_eq_right hx]
private lemma B_out {x : ℝ} (hx : 1 ≤ |x|) : B x = 1 := by norm_num [B,q,t,min_eq_right hx]
private lemma F_in {x : ℝ} (hx : |x| ≤ 1) : F x = (2*x - x*log x + x*|x|)/3 := by
  simp only [F,A,q,t,min_eq_left hx,Real.log_abs]; ring
private lemma continuous_F : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : F =ᶠ[𝓝 0] (fun y : ℝ => (2*y-y*log y+y*|y|)/3) := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt (continuousAt_const (y := 1))
        (by norm_num : |(0:ℝ)|<1)] with y hy using F_in hy.le
    exact (show Continuous (fun y : ℝ => (2*y-y*log y+y*|y|)/3) from
      (((continuous_const.mul continuous_id).sub Real.continuous_mul_log).add
        (continuous_id.mul continuous_abs)).div_const _).continuousAt.congr_of_eventuallyEq he
  · have ht : 0 < t x := lt_min (abs_pos.mpr hx) zero_lt_one
    unfold F A q t
    fun_prop (disch := exact ht.ne')

private lemma positive_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (B x) x := by
  let f (y : ℝ) := (2*y-y*log y+y*y)/3
  have hform {y : ℝ} (hy : 0<y) (h : y≤1) : F y = f y := by
    simpa only [f,abs_of_pos hy] using F_in (x := y) (by rwa [abs_of_pos hy])
  have hf : HasDerivAt f ((1-log x+2*x)/3) x := by
    convert! (((hasDerivAt_id x).const_mul 2 |>.sub (Real.hasDerivAt_mul_log hx.ne')).add
      ((hasDerivAt_id x).mul (hasDerivAt_id x))).div_const 3 using 1 <;> simp [f] <;> ring
  rcases lt_trichotomy x 1 with hx'|rfl|hx'
  · have hB : B x = (1-log x+2*x)/3 := by simp [B,q,t,abs_of_pos hx,min_eq_left hx'.le,sub_eq_add_neg]
    rw [hB]
    apply hf.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx,eventually_lt_nhds hx'] with y hy hy' using hform hy hy'.le
  · have hi : HasDerivWithinAt F 1 (Iic 1) 1 := by
      have hf' : HasDerivAt f 1 1 := by convert hf using 1 <;> norm_num
      apply hf'.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hx)] with y hy hy' using hform hy' hy
      · exact hform hx le_rfl
    have ho : HasDerivWithinAt F 1 (Ici 1) 1 := by
      apply (hasDerivAt_id (1:ℝ)).hasDerivWithinAt.congr
      · intro y hy; exact F_out (hy.trans (le_abs_self _))
      · exact F_out (by norm_num)
    simpa [B_out (x := 1) (by norm_num),Iic_union_Ici] using hi.union ho
  · rw [B_out (hx'.le.trans (le_abs_self x))]
    apply (hasDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx'] with y hy using F_out (hy.le.trans (le_abs_self y))

private lemma dF {x : ℝ} (hx : x ≠ 0) : HasDerivAt F (B x) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hh := ((positive_deriv (neg_pos.mpr h)).comp x (hasDerivAt_id x).neg).neg
    change HasDerivAt (fun y => -F (-y)) (-(B (-x) * -1)) x at hh
    simpa only [F_neg,neg_neg,B_neg,mul_neg_one] using hh
  · exact positive_deriv h

private lemma F_mono : StrictMono F := by
  have h : StrictMonoOn F (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _) continuous_F.continuousOn
    (by intro x hx; rw [interior_Ici] at hx; rw [(positive_deriv hx).deriv]; exact B_pos x)
  intro x y hxy
  by_cases hx : 0 ≤ x
  · exact h hx (hx.trans hxy.le) hxy
  by_cases hy : y ≤ 0
  · have hv := h (neg_nonneg.mpr hy) (neg_nonneg.mpr (le_of_not_ge hx)) (neg_lt_neg hxy)
    simpa only [F_neg,neg_lt_neg_iff] using hv
  · dsimp [F]
    exact (mul_neg_of_neg_of_pos (lt_of_not_ge hx) ((B_pos x).trans_le (A_bound x).1)).trans
      (mul_pos (lt_of_not_ge hy) ((B_pos y).trans_le (A_bound y).1))

private lemma F_surj : Function.Surjective F := by
  intro y
  let m := max 1 |y|
  have hm : (1:ℝ) ≤ m := le_max_left _ _
  have hpos : 0 ≤ m := by linarith
  have hl : F (-m) = -m := F_out (by simpa [abs_of_nonneg hpos] using hm)
  have hr : F m = m := F_out (by simpa [abs_of_nonneg hpos] using hm)
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (show -m ≤ m by linarith) continuous_F.continuousOn
    (show y ∈ Icc (F (-m)) (F m) by rw [hl,hr]; exact ⟨by linarith [neg_abs_le y,le_max_right 1 |y|],
      (le_abs_self _).trans (le_max_right _ _)⟩)
  exact ⟨x,he⟩

private noncomputable def homeo := (F_mono.orderIsoOfSurjective F F_surj).toHomeomorph

private lemma homeo_coe : (homeo : ℝ → ℝ) = F := rfl

private lemma B_meas : Measurable B := by unfold B q t; fun_prop

private lemma density : volume.map homeo.symm = volume.withDensity (fun x => ENNReal.ofReal (B x)) := by
  ext s hs
  let U := s \ {0}
  have hu : MeasurableSet U := hs.diff (measurableSet_singleton _)
  have hU : U =ᵐ[volume] s := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 from volume.ae_ne 0] with x hx
    change (x ∈ U) = (x ∈ s)
    simp [U,hx]
  have hi : homeo '' U =ᵐ[volume] homeo '' s := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ homeo 0 from volume.ae_ne _] with x hx
    change (x ∈ homeo '' U) = (x ∈ homeo '' s)
    simp only [U,Set.image_sdiff homeo.injective,Set.image_singleton,Set.mem_sdiff,Set.mem_singleton_iff,hx,not_false_eq_true,and_true]
  rw [Measure.map_apply homeo.symm.continuous.measurable hs,MeasureTheory.withDensity_apply _ hs]
  change volume (homeo.symm ⁻¹' s) = _
  rw [← Homeomorph.image_eq_preimage_symm,← measure_congr hi,← setLIntegral_congr hU]
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (f := F) (f' := B) hu
    (fun x hx => (dF hx.2).hasDerivWithinAt) F_mono.injective.injOn (fun _ => 1)
  simpa only [homeo_coe,lintegral_const,Measure.restrict_apply_univ,one_mul,abs_of_pos (B_pos _),mul_one] using hh
private lemma q_diff {y x : ℝ} (hy : 0<y) (h : y≤x) :
    0 ≤ q y - q x ∧ q y-q x ≤ log x - log y ∧ 0 ≤ t x-t y ∧ t x-t y ≤ q y-q x := by
  have hx := hy.trans_le h
  have ha : 0 < t y := lt_min (abs_pos.mpr hy.ne') zero_lt_one
  have hb : 0 < t x := lt_min (abs_pos.mpr hx.ne') zero_lt_one
  have hab : t y ≤ t x := by simpa [t,abs_of_pos hy,abs_of_pos hx] using min_le_min_right 1 h
  have hl := Real.log_le_log ha hab
  have hrat := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hrat
  have hd : t x-t y ≤ (t x-t y)/t x := (le_div_iff₀ hb).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr hab) (t_le x))
  have hlast : t x-t y ≤ log (t x)-log (t y) := by
    have he : (t x-t y)/t x = 1-t y/t x := by field_simp
    rw [he] at hd
    linarith
  refine ⟨by dsimp [q]; linarith,?_,sub_nonneg.mpr hab,by dsimp [q]; linarith⟩
  by_cases h₁ : x ≤ 1
  · simp [q,t,abs_of_pos hx,abs_of_pos hy,min_eq_left h₁,min_eq_left (h.trans h₁)]
  by_cases h₂ : y ≤ 1
  · simp [q,t,abs_of_pos hx,abs_of_pos hy,min_eq_right (le_of_not_ge h₁),min_eq_left h₂]
    linarith [Real.log_nonneg (le_of_not_ge h₁)]
  · simp [q,t,abs_of_pos hx,abs_of_pos hy,min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂),Real.log_le_log hy h]

private lemma oscill {y x u v : ℝ} (hy : 0<y) (hu : u ∈ Icc y x) (hv : v ∈ Icc y x) :
    |B u - B v| ≤ log x-log y := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm]; exact this hv hu (le_of_not_ge huv)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := q_diff (hy.trans_le hu.1) huv
  have h₅ := Real.log_le_log hy hu.1
  have h₆ := Real.log_le_log (hy.trans_le hv.1) hv.2
  rw [abs_le]
  dsimp [B]; constructor <;> linarith

private lemma sqrt_between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ √(a*b) ∧ √(a*b) ≤ max a b := by
  wlog h : a ≤ b generalizing a b
  · simpa [mul_comm,min_comm,max_comm] using this hb ha (le_of_not_ge h)
  rw [min_eq_left h,max_eq_right h]
  constructor
  · simpa only [Real.sqrt_mul_self ha] using Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
  · simpa only [Real.sqrt_mul_self hb] using Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hb)

private lemma closeness {a b m δ : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h₁ : |m-a| ≤ δ) (h₂ : |m-b| ≤ δ) : |m-√(a*b)| ≤ δ := by
  obtain ⟨hl,hr⟩ := sqrt_between ha hb
  rw [abs_le] at h₁ h₂ ⊢
  exact ⟨by have := max_le (show a ≤ m + δ by linarith) (show b ≤ m + δ by linarith); linarith,
    by have := le_min (show m - δ ≤ a by linarith) (show m - δ ≤ b by linarith); linarith⟩

private lemma log_ratio_bound {x y : ℝ} (hy : 0<y) (hyx : y<x) :
    (log x-log y)/(x-y) ≤ (1+(log x-log y))/x := by
  have hx := hy.trans hyx
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hh
  have he := (le_div_iff₀ hy).mp (show log x-log y+1 ≤ x/y by linarith)
  rw [div_le_div_iff₀ (sub_pos.mpr hyx) hx]
  nlinarith

private lemma same {x y : ℝ} (hy : 0<y) (hyx : y<x) :
    |kernel F B (x,y)| ≤ 3*(1+(log x-log y))/(x*(1+q x)) := by
  have hx := hy.trans hyx
  obtain ⟨c,hc,hm⟩ := exists_hasDerivAt_eq_slope F B hyx continuous_F.continuousOn
    (fun u hu => positive_deriv (hy.trans hu.1))
  have hc' := Ioo_subset_Icc_self hc
  have hq := (q_diff (hy.trans hc.1) hc.2.le).1
  have hB : (1+q x)/3 ≤ B c := by linarith [B_bound c]
  have hClose := closeness (B_pos x).le (B_pos y).le
    (oscill hy hc' (right_mem_Icc.mpr hyx.le)) (oscill hy hc' (left_mem_Icc.mpr hyx.le))
  have hm' := (eq_div_iff (sub_ne_zero.mpr hyx.ne')).mp hm
  have hn := (B_pos c).ne'
  have hd := sub_pos.mpr hyx
  have he : kernel F B (x,y) = (B c - √(B x*B y))/(x-y)/B c := by
    unfold kernel
    dsimp only
    rw [← hm']
    field_simp
  rw [he,abs_div,abs_div,abs_of_pos hd,abs_of_pos (B_pos c)]
  have hden : 0 < (1+q x)/3 := by linarith [q_nonneg x]
  have hn₁ : 0 ≤ (1+(log x-log y))/x := div_nonneg (by linarith [Real.log_le_log hy hyx.le]) hx.le
  calc _ ≤ ((log x-log y)/(x-y))/B c := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hClose hd.le) (B_pos c).le
       _ ≤ ((1+(log x-log y))/x)/B c := div_le_div_of_nonneg_right (log_ratio_bound hy hyx) (B_pos c).le
       _ ≤ ((1+(log x-log y))/x)/((1+q x)/3) := div_le_div_of_nonneg_left hn₁ hden hB
       _ = _ := by field_simp

private lemma opposite {x y : ℝ} (hy : 0<y) (hyx : y≤x) :
    |kernel F B (x,-y)| ≤ 3*(1+(log x-log y))/(x*(1+q x)) := by
  have hx := hy.trans_le hyx
  let m := (F x+F y)/(x+y)
  have hsum := add_pos hx hy
  have hmx : m = (x*A x + y*A y)/(x+y) := rfl
  have hlow : (1+q x)/3 ≤ m := by
    rw [hmx,le_div_iff₀ hsum]
    have h₁ : (1+q x)/3 ≤ A x := (B_bound _).trans (A_bound _).1
    have h₂ : (1+q x)/3 ≤ A y := by linarith [(q_diff hy hyx).1,B_bound y,(A_bound y).1]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hx.le,mul_le_mul_of_nonneg_left h₂ hy.le]
  have hmpos : 0 < m := by linarith [q_nonneg x]
  have hc (v : ℝ) (hv : v ∈ Icc y x) : |m-B v| ≤ 1+(log x-log y) := by
    have h₁ := abs_le.mp (oscill hy (right_mem_Icc.mpr hyx) hv)
    have h₂ := abs_le.mp (oscill hy (left_mem_Icc.mpr hyx) hv)
    obtain ⟨hax,hax'⟩ := A_bound x
    obtain ⟨hay,hay'⟩ := A_bound y
    have he := (eq_div_iff hsum.ne').mp hmx
    rw [abs_le]; constructor
    · apply le_of_mul_le_mul_right (a := x+y) _ hsum
      nlinarith [mul_le_mul_of_nonneg_left (show B v-(1+(log x-log y)) ≤ A x by linarith) hx.le,
        mul_le_mul_of_nonneg_left (show B v-(1+(log x-log y)) ≤ A y by linarith) hy.le]
    · apply le_of_mul_le_mul_right (a := x+y) _ hsum
      nlinarith [mul_le_mul_of_nonneg_left (show A x ≤ B v+(1+(log x-log y)) by linarith) hx.le,
        mul_le_mul_of_nonneg_left (show A y ≤ B v+(1+(log x-log y)) by linarith) hy.le]
  have hClose := closeness (B_pos x).le (B_pos y).le (hc _ (right_mem_Icc.mpr hyx)) (hc _ (left_mem_Icc.mpr hyx))
  have he : kernel F B (x,-y) = (m - √(B x*B y))/(x+y)/m := by
    unfold kernel; dsimp only
    rw [F_neg,B_neg,sub_neg_eq_add,sub_neg_eq_add,← (div_mul_cancel₀ (F x+F y) hsum.ne')]
    change 1/(x+y)-_/(m*(x+y)) = _
    field_simp
  rw [he,abs_div,abs_div,abs_of_pos hsum,abs_of_pos hmpos]
  have hden : 0 < (1+q x)/3 := by linarith [q_nonneg x]
  have hnum : 0 ≤ 1+(log x-log y) := by linarith [Real.log_le_log hy hyx]
  calc _ ≤ ((1+(log x-log y))/(x+y))/m := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hClose hsum.le) hmpos.le
       _ ≤ ((1+(log x-log y))/x)/m := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hnum hx (by linarith)) hmpos.le
       _ ≤ ((1+(log x-log y))/x)/((1+q x)/3) := div_le_div_of_nonneg_left (div_nonneg hnum hx.le) hden hlow
       _ = _ := by field_simp
private noncomputable def weight (x : ℝ) := 225*x^(-3/2:ℝ)/(1+q x)^2
private noncomputable def M (p : ℝ × ℝ) :=
  if 0 < p.2 ∧ p.2 ≤ min p.1 1 then weight p.1 * p.2^(-1/2:ℝ) else 0

private lemma weight_pos {x : ℝ} (hx : 0 < x) : 0 < weight x := by
  unfold weight; positivity [q_nonneg x]

private lemma M_nonneg (p : ℝ × ℝ) : 0 ≤ M p := by
  unfold M; split_ifs with h
  · exact mul_nonneg (weight_pos (h.1.trans_le (h.2.trans (min_le_left _ _)))).le (Real.rpow_nonneg h.1.le _)
  · rfl

private lemma pow_bound {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (3*(1+(log x-log y))/(x*(1+q x)))^2 ≤ weight x * y^(-1/2:ℝ) := by
  have hx := hy.trans_le hyx
  have hr := div_pos hx hy
  have hq : 0 < 1+q x := by linarith [q_nonneg x]
  have h₁ := Real.log_le_rpow_div hr.le (show (0:ℝ)<1/4 by norm_num)
  have h₂ := Real.one_le_rpow ((one_le_div hy).mpr hyx) (show (0:ℝ)≤1/4 by norm_num)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  have he : 1+(log x-log y) ≤ 5*(x/y)^(1/4:ℝ) := by linarith
  have hp : 0 ≤ 3*(1+(log x-log y))/(x*(1+q x)) :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith [Real.log_le_log hy hyx])) (mul_pos hx hq).le
  calc _ ≤ (3*(5*(x/y)^(1/4:ℝ))/(x*(1+q x)))^2 := by gcongr
       _ = weight x * y^(-1/2:ℝ) := by
         rw [div_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hr.le _ 2]
         norm_num only [Nat.cast_ofNat,show (1/4:ℝ)*2=1/2 by norm_num]
         rw [Real.div_rpow hx.le hy.le,
           Real.rpow_neg hy.le]
         unfold weight
         rw [show (-3/2:ℝ)=1/2-2 by norm_num,Real.rpow_sub hx,Real.rpow_two]
         simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
         ring

private lemma M_meas : Measurable M := by
  unfold M weight q t
  apply Measurable.ite _ (by fun_prop) (by fun_prop)
  exact (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.min measurable_const))

private lemma section_eq (x : ℝ) : (fun y => M (x,y)) =
    (Ioc 0 (min x 1)).indicator (fun y => weight x*y^(-1/2:ℝ)) := by
  funext y; simp [M,Set.indicator,Set.mem_Ioc]

private lemma section_integrable (x : ℝ) : Integrable (fun y => M (x,y)) := by
  rw [section_eq,integrable_indicator_iff measurableSet_Ioc]
  by_cases hx : 0 < x
  · apply Integrable.const_mul
    rw [← IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff (lt_min hx zero_lt_one)]
    norm_num
  · rw [Ioc_eq_empty_of_le ((min_le_left x 1).trans (le_of_not_gt hx))]
    simp

private lemma inner_value {x : ℝ} (hx : 0 < x) :
    (∫ y : ℝ, ‖M (x,y)‖) = weight x * (2*(min x 1)^(1/2:ℝ)) := by
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (M_nonneg _)]
  rw [section_eq,integral_indicator measurableSet_Ioc,integral_const_mul,
    ← intervalIntegral.integral_of_le (le_min hx.le zero_le_one),integral_rpow (Or.inl (by norm_num))]
  norm_num <;> ring_nf <;> simp

private lemma near_int : IntegrableOn (fun x : ℝ => 1 / (x*(1-log x)^2)) (Ioc 0 1) := by
  let g (x : ℝ) := if x = 0 then 0 else (1-log x)⁻¹
  have der {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
      HasDerivAt g (1/(x*(1-log x)^2)) x := by
    have hn : 0 < 1-log x := by linarith [Real.log_nonpos hx.le h₁]
    have dh := (((Real.hasDerivAt_log hx.ne').const_sub 1).inv hn.ne').congr_of_eventuallyEq (f₁ := g)
    apply (show HasDerivAt g _ x from dh ?_).congr_deriv
    · field_simp
    · filter_upwards [eventually_ne_nhds hx.ne'] with z hz
      simp [g,hz]
  apply intervalIntegral.integrableOn_deriv_of_nonneg (g := g)
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x
      apply ContinuousAt.continuousWithinAt
      rw [continuousAt_iff_punctured_nhds]
      have ht : Tendsto (fun x : ℝ => 1-log x) (𝓝[≠] 0) atTop := by
        simpa [sub_eq_add_neg] using ((tendsto_const_nhds (x := (1:ℝ))).add_atTop (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsNE_zero))
      simpa only [g,if_pos rfl] using (tendsto_inv_atTop_zero.comp ht).congr'
        (eventuallyEq_nhdsWithin_of_eqOn (fun z hz => by simp [g,Function.comp_def,show z ≠ 0 from hz]))
    · exact (der h hx.2).continuousAt.continuousWithinAt
  · exact fun x hx => der hx.1 hx.2.le
  · intro x hx; exact div_nonneg zero_le_one (mul_nonneg hx.1.le (sq_nonneg _))

private lemma M_int : Integrable M (volume.prod volume) := by
  rw [integrable_prod_iff M_meas.aestronglyMeasurable]
  refine ⟨.of_forall section_integrable,?_⟩
  let s := Ioc (0:ℝ) 1
  let f := fun x : ℝ => 450*(1 / (x*(1-log x)^2))
  let g := fun x : ℝ => 450*x^(-3/2:ℝ)
  have hf : Integrable (s.indicator f) := (integrable_indicator_iff measurableSet_Ioc).mpr (near_int.const_mul 450)
  have hg : Integrable ((Ioi 1).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one).const_mul 450)
  apply (hf.add hg).congr
  apply Filter.Eventually.of_forall
  intro x
  change s.indicator f x + (Ioi 1).indicator g x = ∫ y : ℝ, ‖M (x,y)‖
  by_cases hx : 0<x
  · rw [inner_value hx]
    by_cases h : x≤1
    · have hs : x ∈ s := ⟨hx,h⟩
      simp only [Pi.add_apply,indicator_of_mem hs,indicator_of_notMem (show x ∉ Ioi 1 by exact not_lt.mpr h),
        add_zero,min_eq_left h]
      have he := Real.rpow_add hx (-3/2) (1/2)
      rw [show (-3/2:ℝ) + 1/2 = -1 by norm_num,Real.rpow_neg_one] at he
      simp only [f,weight,q,t,abs_of_pos hx,min_eq_left h,sub_eq_add_neg]
      calc _ = 450 * x⁻¹ / (1 + -log x)^2 := by simp only [div_eq_mul_inv,mul_inv_rev,one_mul]; ring
           _ = _ := by rw [he]; ring
    · have hs : x ∉ s := fun hx' => h hx'.2
      simp [hs,lt_of_not_ge h,g,weight,q,t,abs_of_pos hx,min_eq_right (le_of_not_ge h),s,
        show ¬ (0<x ∧ x≤1) from fun z => h z.2]
      ring
  · have hn : ∀ y : ℝ, M (x,y) = 0 := by
      intro y
      exact if_neg (fun h => hx (h.1.trans_le (h.2.trans (min_le_left _ _))))
    simp [hn,s,Set.indicator_of_notMem (show x ∉ Ioc 0 1 from fun h => hx h.1),
      Set.indicator_of_notMem (show x ∉ Ioi 1 from fun h => hx (zero_lt_one.trans h))]

private lemma kernel_flip (x y : ℝ) : kernel F B (-x,-y) = -kernel F B (x,y) := by
  simp only [kernel,F_neg,B_neg,neg_sub_neg]
  rw [← neg_sub x y,← neg_sub (F x) (F y)]
  simp only [div_neg]; ring

private lemma kernel_swap (x y : ℝ) : kernel F B (y,x) = -kernel F B (x,y) := by
  unfold kernel; dsimp only
  rw [← neg_sub x y,← neg_sub (F x) (F y),mul_comm (B y)]
  simp only [div_neg]; ring

private lemma kernel_out {x y : ℝ} (hx : 1 ≤ |x|) (hy : 1 ≤ |y|) :
    kernel F B (x,y) = 0 := by simp [kernel,F_out hx,F_out hy,B_out hx,B_out hy]

private lemma oriented {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : |y| ≤ |x|) :
    (kernel F B (x,y))^2 ≤ M (|x|,|y|) := by
  by_cases h₁ : 1 < |y|
  · rw [kernel_out (h₁.le.trans hyx) h₁.le]; simpa using M_nonneg (|x|,|y|)
  have hmem : 0 < |y| ∧ |y| ≤ min |x| 1 := ⟨abs_pos.mpr hy,le_min hyx (le_of_not_gt h₁)⟩
  change _ ≤ if _ then _ else _
  rw [if_pos hmem]
  have hh : |kernel F B (x,y)| ≤ 3*(1+(log |x|-log |y|))/(|x| * (1+q |x|)) := by
    wlog h : 0<x generalizing x y
    · have hx' : 0 < -x := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hx)
      have h' := this (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy) (by simpa using hyx)
        (by simpa using h₁) (by simpa using hmem) hx'
      simpa only [kernel_flip,abs_neg] using h'
    rw [abs_of_pos h] at hyx ⊢
    rcases lt_or_gt_of_ne hy with hy'|hy'
    · rw [abs_of_neg hy'] at hyx ⊢
      simpa only [neg_neg] using opposite (neg_pos.mpr hy') hyx
    · rw [abs_of_pos hy'] at hyx ⊢
      rcases hyx.eq_or_lt with hEq|hLt
      · subst x
        simp only [kernel,sub_self,div_zero,abs_zero,add_zero,mul_one]
        exact div_nonneg (by norm_num) (mul_nonneg hy'.le (by linarith [q_nonneg y]))
      · exact same hy' hLt
  exact (show (kernel F B (x,y))^2 ≤ (3*(1+(log |x|-log |y|))/(|x| * (1+q |x|)))^2 by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2).trans (pow_bound (abs_pos.mpr hy) hyx)

private lemma M_abs_int : Integrable (fun p : ℝ × ℝ => M (|p.1|,|p.2|)) (volume.prod volume) := by
  have hi := MeasurePreserving.id (volume : Measure ℝ)
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h₂ := (hi.prod hn).integrable_comp_of_integrable M_int
  have h₃ := (hn.prod hi).integrable_comp_of_integrable M_int
  have h₄ := (hn.prod hn).integrable_comp_of_integrable M_int
  apply (((M_int.add h₂).add h₃).add h₄).mono' (M_meas.comp (by fun_prop)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  rintro ⟨x,y⟩
  change ‖M (|x|,|y|)‖ ≤ M (x,y)+M (x,-y)+M (-x,y)+M (-x,-y)
  rw [Real.norm_of_nonneg (M_nonneg _)]
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k <;>
    simp [abs_of_nonneg,abs_of_nonpos,h,k] <;>
    linarith [M_nonneg (x,y),M_nonneg (x,-y),M_nonneg (-x,y),M_nonneg (-x,-y)]

private lemma kernel_mem : MemLp (kernel F B) 2 (volume.prod volume) := by
  have hk : Measurable (kernel F B) := by
    have hb := B_meas
    have hf := continuous_F.measurable
    unfold kernel; fun_prop
  rw [memLp_two_iff_integrable_sq hk.aestronglyMeasurable]
  have hi := M_abs_int.add (Measure.measurePreserving_swap.integrable_comp_of_integrable M_abs_int)
  apply hi.mono' ((hk.pow_const 2).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (volume.ae_ne (0:ℝ)),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (volume.ae_ne (0:ℝ))] with p hx hy
  rcases p with ⟨x,y⟩
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  change ‖(kernel F B (x,y))^2‖ ≤ M (|x|,|y|)+M (|y|,|x|)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total |y| |x| with h|h
  · linarith [oriented hx hy h,M_nonneg (|y|,|x|)]
  · have hh := oriented hy hx h
    rw [kernel_swap,even_two.neg_pow] at hh
    linarith [M_nonneg (|x|,|y|)]

private lemma not_c1 : ¬ ContDiff ℝ 1 F := by
  intro hc
  apply Real.not_DifferentiableAt_log_mul_zero
  have h : HasDerivAt (fun x : ℝ => x*|x|) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hh : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    apply hh.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_)
    intro x hx
    simp [slope_def_field,show x ≠ 0 from hx]
  have hv : DifferentiableAt ℝ (fun x : ℝ => 2*x+x*|x|-3*F x) 0 :=
    (((differentiableAt_const (c := (2:ℝ))).mul differentiableAt_id).add h.differentiableAt).sub
      ((differentiableAt_const (c := (3:ℝ))).mul ((hc.differentiable (by decide)) 0))
  apply hv.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt (continuousAt_const (y := 1))
    (by norm_num : |(0:ℝ)|<1)] with y hy
  change y*log y = 2*y+y*|y|-3*F y
  rw [F_in hy.le]; ring

end HilbertKernel

open HilbertKernel MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79864.main) := by
  intro hall
  apply not_c1
  apply hall homeo
  · exact ⟨1,zero_lt_one,fun _ h => F_out h.le⟩
  · rw [density]; exact withDensity_absolutelyContinuous _ _
  · rw [density]; apply withDensity_absolutelyContinuous' (B_meas.ennreal_ofReal.aemeasurable)
    exact Filter.Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr (B_pos x)).ne')
  · exact ⟨B,B_meas,fun x => (B_pos x).le,density,kernel_mem⟩
