import OMAStatements.S_mo_263095

namespace CutHilbert
open OMA.S_mo_263095 Set MeasureTheory Filter SchwartzMap FourierTransform
open scoped Topology SchwartzMap ENNReal

private lemma pos_ae (u : space) : positive u =ᵐ[volume] (Ioi (0:ℝ)).indicator u :=
  MemLp.coeFn_toLp _

private lemma pos_sub (u v : space) : positive (u-v) = positive u-positive v := by
  apply Lp.ext
  filter_upwards [pos_ae (u-v),pos_ae u,pos_ae v,Lp.coeFn_sub u v,Lp.coeFn_sub (positive u) (positive v)] with x h a b c d
  change (u-v) x = u x-v x at c
  change (positive u-positive v) x = positive u x-positive v x at d
  rw [d,h,a,b]
  by_cases hx : x∈Ioi (0:ℝ) <;> simp only [Set.indicator,hx,if_true,if_false,c,sub_self]

private lemma pos_norm (u : space) : ‖positive u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [pos_ae u] with x h
  by_cases hx : x∈Ioi (0:ℝ) <;> simp [h,Set.indicator,hx]

private lemma pos_idem (u : space) : positive (positive u) = positive u := by
  apply Lp.ext
  filter_upwards [pos_ae (positive u),pos_ae u] with x h k
  by_cases hx : x∈Ioi (0:ℝ) <;> simp [h,k,Set.indicator,hx]

private lemma pos_neg (u : space) : positive (-u) = -positive u := by
  apply Lp.ext
  filter_upwards [pos_ae (-u),pos_ae u,Lp.coeFn_neg u,Lp.coeFn_neg (positive u)] with x h a b c
  change (-u) x = -(u x) at b
  change (-positive u) x = -(positive u x) at c
  rw [c,h,a]
  by_cases hx : x∈Ioi (0:ℝ) <;> simp only [Set.indicator,hx,if_true,if_false,b,neg_zero]

private lemma split_sq (u : space) : ‖u‖^2 = ‖positive u‖^2 + ‖u-positive u‖^2 := by
  have h : inner ℂ (positive u) (u-positive u) = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [pos_ae u,Lp.coeFn_sub u (positive u)] with x hp hs
    change (u-positive u) x = u x-positive u x at hs
    rw [hs,hp]
    by_cases hx : x∈Ioi (0:ℝ) <;> simp [Set.indicator,hx]
  simpa only [show positive u+(u-positive u) = u by abel,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

private lemma full_sub (u v : space) : full (u-v) = full u-full v := by
  let e := Lp.fourierTransformₗᵢ ℝ ℂ
  change e.symm (e (u-v) - (2:ℂ) • positive (e (u-v))) = e.symm (e u- (2:ℂ) • positive (e u)) - e.symm (e v-(2:ℂ) • positive (e v))
  rw [map_sub e u v,pos_sub,smul_sub,← map_sub e.symm]
  congr 1; abel

private lemma full_norm (u : space) : ‖full u‖ ≤ 3*‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc _ ≤ ‖𝓕 u‖+‖(2:ℂ) • positive (𝓕 u)‖ := norm_sub_le ..
       _ ≤ _ := by rw [norm_smul]; norm_num; linarith [pos_norm (𝓕 u),Lp.norm_fourier_eq u]

private lemma pos_action {K : space →L[ℂ] space} (hK : represents K) (u : space) :
    positive (K (positive u)) = positive (full (positive u)) := by
  apply Lp.ext
  have hz (x : ℝ) : (∫ y in Ioc (-x) 0, positive u y / ((x-y : ℝ):ℂ)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (pos_ae u)] with y hy he
    simp [he,Set.indicator_of_notMem (show y ∉ Ioi (0:ℝ) from not_lt.mpr hy.2)]
  filter_upwards [pos_ae (K (positive u)),pos_ae (full (positive u)),hK (positive u)] with x a b hv
  by_cases hx : x∈Ioi (0:ℝ)
  · have e := hv.1 hx
    rw [pos_idem,hz,mul_zero,add_zero] at e
    simpa only [a,b,Set.indicator_of_mem hx] using e
  · simp [a,b,Set.indicator,hx]

private lemma leakage {K : space →L[ℂ] space} (hK : represents K) (hN : ‖K‖ = 1)
    {v : space} (hv : full v = -v) :
    ‖K (positive v)-positive (K (positive v))‖^2 ≤ 6*‖v‖*‖v-positive v‖ := by
  let w := K (positive v)
  have hw : ‖w‖ ≤ ‖positive v‖ := by simpa [w,hN] using K.le_opNorm (positive v)
  have hd : ‖positive v‖-‖positive w‖ ≤ 3*‖v-positive v‖ := by
    calc _ = ‖positive (full v)‖-‖positive (full (positive v))‖ := by rw [hv,pos_neg,norm_neg,← pos_action hK]
         _ ≤ ‖positive (full v)-positive (full (positive v))‖ := norm_sub_norm_le _ _
         _ ≤ 3*‖v-positive v‖ := by rw [← pos_sub,← full_sub]; exact (pos_norm _).trans (full_norm _)
  have hsum : ‖positive v‖+‖positive w‖ ≤ 2*‖v‖ := by linarith [pos_norm v,pos_norm w]
  have hd' : 0 ≤ ‖positive v‖-‖positive w‖ := by linarith [pos_norm w]
  change ‖w-positive w‖^2 ≤ _
  nlinarith [split_sq w,mul_le_mul hd hsum (by positivity) (by positivity),sq_le_sq' (by linarith [norm_nonneg w,norm_nonneg (positive v)]) hw]

private noncomputable def shift (f : 𝓢(ℝ,ℂ)) (a : ℝ) : 𝓢(ℝ,ℂ) := f.compSubConstCLM ℂ a
private lemma shift_apply (f : 𝓢(ℝ,ℂ)) (a x : ℝ) : shift f a x = f (x-a) := rfl
private lemma sub_pres (a : ℝ) : MeasurePreserving (fun x : ℝ => x-a) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
private lemma shift_norm (f : 𝓢(ℝ,ℂ)) (a : ℝ) : ‖(shift f a).toLp 2‖ = ‖f.toLp 2‖ := by
  have he : (shift f a).toLp 2 = Lp.compMeasurePreserving _ (sub_pres a) (f.toLp 2) := by
    apply Lp.ext
    filter_upwards [(shift f a).coeFn_toLp 2,Lp.coeFn_compMeasurePreserving (f.toLp 2) (sub_pres a),
      (sub_pres a).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2)] with x h k e
    exact h.trans (e.symm.trans k.symm)
  rw [he,Lp.norm_compMeasurePreserving]

private lemma shift_eigen {f : 𝓢(ℝ,ℂ)} (hf : ∀ x ≤ 0, (𝓕 f) x = 0) (a : ℝ) :
    full ((shift f a).toLp 2) = -(shift f a).toLp 2 := by
  let w := (shift f a).toLp 2
  have hf' (x : ℝ) (hx : x ≤ 0) : (𝓕 (shift f a)) x = 0 := by
    have eq := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₛₗ ℝ (E := ℝ)) (f : ℝ → ℂ) (-a)) x
    change (𝓕 (fun t : ℝ => f (t-a))) x = 0
    change 𝓕 (fun t : ℝ => f (t + -a)) x = _ • (𝓕 f) x at eq
    rw [hf x hx,smul_zero] at eq
    exact eq
  have hp : positive (𝓕 w) = 𝓕 w := by
    apply Lp.ext
    have hw : 𝓕 w = (𝓕 (shift f a)).toLp 2 := SchwartzMap.toLp_fourier_eq _
    filter_upwards [pos_ae (𝓕 w),(𝓕 (shift f a)).coeFn_toLp 2] with x h v
    rw [h]
    by_cases hx : x∈Ioi (0:ℝ)
    · simp [Set.indicator,hx]
    · simp [Set.indicator,hx,hw,v,hf' x (le_of_not_gt hx)]
  change 𝓕⁻ (𝓕 w - (2:ℂ) • positive (𝓕 w)) = -w
  rw [hp,show 𝓕 w - (2:ℂ) • 𝓕 w = -𝓕 w by module]
  simp

private noncomputable def cubic (f : 𝓢(ℝ,ℂ)) := smulLeftCLM ℂ (fun x : ℝ => (x:ℂ)^3) f
private lemma tail_bound (f : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0 < a) :
    a^3 * ‖(shift f a).toLp 2 volume-positive ((shift f a).toLp 2 volume)‖ ≤ ‖(cubic f).toLp 2 volume‖ := by
  let w : space := (shift f a).toLp 2 volume
  have hi : ‖((a^3:ℝ):ℂ) • (w-positive w)‖ ≤ ‖(shift (cubic f) a).toLp 2 volume‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul (c := ((a^3:ℝ):ℂ)) (w-positive w),Lp.coeFn_sub w (positive w),pos_ae w,
      (shift f a).coeFn_toLp 2,(shift (cubic f) a).coeFn_toLp 2] with x h₁ h₂ h₃ h₄ h₅
    change (((a^3:ℝ):ℂ) • (w-positive w)) x = ((a^3:ℝ):ℂ) * ((w-positive w) x) at h₁
    change (w-positive w) x = w x-positive w x at h₂
    change w x = f (x-a) at h₄
    rw [h₁,h₂,h₃,h₅,shift_apply,cubic,smulLeftCLM_apply_apply (by fun_prop)]
    by_cases hx : x∈Ioi (0:ℝ)
    · simp [Set.indicator,hx]; positivity
    · have hn : ¬ 0 < x := hx
      have hxa : a ≤ |x-a| := by rw [abs_of_nonpos (by linarith [le_of_not_gt hn] : x-a≤0)]; linarith [le_of_not_gt hn]
      simp only [Set.indicator_of_notMem hx,sub_zero,h₄,norm_mul,norm_smul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_pow,abs_of_pos ha]
      gcongr
  simpa [w,norm_smul,abs_of_pos ha,shift_norm] using hi

private lemma profile : ∃ f : 𝓢(ℝ,ℂ), f ≠ 0 ∧ ∀ x ≤ 0, (𝓕 f) x = 0 := by
  let b : ContDiffBump (2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let g : 𝓢(ℝ,ℂ) := (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕⁻ g,?_,?_⟩
  · intro h
    have hh := congrArg (fun z : 𝓢(ℝ,ℂ) => (𝓕 z) 2) h
    rw [fourier_fourierInv_eq,show 𝓕 (0 : 𝓢(ℝ,ℂ)) = 0 from (fourierCLM ℂ _).map_zero] at hh
    change (b 2:ℂ) = 0 at hh
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hh
    norm_num at hh
  · intro x hx
    rw [fourier_fourierInv_eq]
    change (b x:ℂ)=0
    rw [b.zero_of_le_dist (by change 1 ≤ dist x 2; rw [Real.dist_eq,abs_of_nonpos (by linarith)]; linarith)]
    simp

private lemma reflect_pres (a : ℝ) : MeasurePreserving (fun x : ℝ => -x-a) volume volume :=
  (sub_pres a).comp (Measure.measurePreserving_neg volume)

private noncomputable def packet (f : 𝓢(ℝ,ℂ)) (n : ℕ) : space := (shift f n).toLp 2 volume
private noncomputable def response (K : space →L[ℂ] space) (f : 𝓢(ℝ,ℂ)) (n : ℕ) : space :=
  let w := K (positive (packet f n))
  (n:ℂ) • Lp.compMeasurePreserving _ (reflect_pres n) (w-positive w)

private lemma vanish {K : space →L[ℂ] space} (hK : represents K) (hN : ‖K‖ = 1)
    {f : 𝓢(ℝ,ℂ)} (hf : ∀ x ≤ 0, (𝓕 f) x = 0) :
    Tendsto (response K f) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun n : ℕ => ‖response K f n‖^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (g := fun n : ℕ => 6*‖f.toLp 2 volume‖*‖(cubic f).toLp 2 volume‖/(n:ℝ))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := leakage hK hN (shift_eigen hf (n:ℝ))
      rw [shift_norm] at h
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have ht := tail_bound f hn'
      unfold response; dsimp only
      rw [norm_smul,Complex.norm_natCast,Lp.norm_compMeasurePreserving,mul_pow,le_div_iff₀ hn']
      unfold packet
      nlinarith [mul_le_mul_of_nonneg_left h (pow_pos hn' 3).le,
        mul_le_mul_of_nonneg_left ht (show 0 ≤ 6*‖f.toLp 2 volume‖ by positivity)]
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

private lemma limit_integral (f : 𝓢(ℝ,ℂ)) (s : ℝ) :
    Tendsto (fun n : ℕ => ∫ t in Ioi s, (((n:ℝ)/(2*n+s+t):ℝ):ℂ) * f t) atTop
      (𝓝 ((1/2:ℂ) * ∫ t in Ioi s, f t)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact .of_forall fun n => (show Measurable (fun t : ℝ => (((n:ℝ)/(2*n+s+t):ℝ):ℂ) * f t) from by fun_prop).aestronglyMeasurable
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 (-2*s))] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hn₁ := (le_max_left 1 (-2*s)).trans hn
    have hn₂ := (le_max_right 1 (-2*s)).trans hn
    have hd : 0 < 2*(n:ℝ)+s+t := by linarith [show s<t from ht]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hd).mpr (by linarith [show s<t from ht]))
  · exact f.integrable.norm.integrableOn
  · apply Eventually.of_forall
    intro t
    apply Tendsto.mul _ tendsto_const_nhds
    have hv : Tendsto (fun n : ℕ => (2+(s+t)/(n:ℝ))⁻¹) atTop (𝓝 (2:ℝ)⁻¹) := by
      apply Tendsto.inv₀ _ (by norm_num)
      simpa using (tendsto_const_nhds (x := (2:ℝ))).add (tendsto_const_nhds.div_atTop (a := s+t) tendsto_natCast_atTop_atTop)
    have hh : Tendsto (fun n : ℕ => (n:ℝ)/(2*n+s+t)) atTop (𝓝 (2:ℝ)⁻¹) := by
      apply hv.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show 2+(s+t)/(n:ℝ)=(2*n+s+t)/n by field_simp; ring,inv_div]
    convert (Complex.continuous_ofReal.tendsto _).comp hh using 1 <;> simp [Function.comp_def,one_div]

private lemma change_origin (g : ℝ → ℂ) (s a : ℝ) :
    (∫ y in Ioi (s+a), g (y-a)) = ∫ t in Ioi s, g t := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
  convert integral_sub_right_eq_self ((Ioi s).indicator g) a (μ := volume) using 1
  congr 1; funext y
  by_cases h : s+a<y
  · simp [Set.indicator,h,show s<y-a by linarith]
  · simp [Set.indicator,h,show ¬s<y-a by linarith]

private lemma response_ae {K : space →L[ℂ] space} (hK : represents K) (f : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ∀ᵐ s : ℝ ∂volume, 0 < s+n →
      response K f n s = -factor * ∫ t in Ioi s, (((n:ℝ)/(2*n+s+t):ℝ):ℂ) * f t := by
  let u := positive (packet f n)
  let w := K u
  let T := fun s : ℝ => -s-n
  have hp : MeasurePreserving T volume volume := reflect_pres _
  have hs := Lp.coeFn_smul (c := (n:ℂ)) (Lp.compMeasurePreserving T hp (w-positive w))
  have ht := Lp.coeFn_compMeasurePreserving (w-positive w) hp
  have he := hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub w (positive w))
  have hh := hp.quasiMeasurePreserving.ae_eq_comp (pos_ae w)
  have hk := hp.quasiMeasurePreserving.tendsto_ae (hK u)
  filter_upwards [hs,ht,he,hh,hk] with s a b c d e
  intro hn
  have hT : T s < 0 := by dsimp [T]; linarith
  change response K f n s = (n:ℂ) * (Lp.compMeasurePreserving T hp (w-positive w)) s at a
  change (Lp.compMeasurePreserving T hp (w-positive w)) s = (w-positive w) (T s) at b
  change (w-positive w) (T s) = w (T s)-positive w (T s) at c
  change positive w (T s) = (Ioi (0:ℝ)).indicator w (T s) at d
  rw [a,b,c,d,Set.indicator_of_notMem (show T s ∉ Ioi (0:ℝ) from not_lt.mpr hT.le),sub_zero]
  have ex := e.2 hT
  change w (T s) = factor * ∫ y in Ioi (-(T s)), u y / ((T s-y:ℝ):ℂ) at ex
  rw [ex,show -(T s)=s+n by dsimp [T]; ring]
  have eq : (∫ y in Ioi (s+n),u y / ((T s-y:ℝ):ℂ)) =
      ∫ t in Ioi s, f t / ((-(2*n+s+t):ℝ):ℂ) := by
    rw [← change_origin (fun t => f t / ((-(2*n+s+t):ℝ):ℂ)) s n]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (pos_ae (packet f n)),
      ae_restrict_of_ae ((shift f (n:ℝ)).coeFn_toLp 2 volume)] with y hy h₁ h₂
    change u y = _ at h₁
    rw [h₁,indicator_of_mem (show y∈Ioi (0:ℝ) from hn.trans hy)]
    change (shift f n).toLp 2 volume y / _ = _
    rw [h₂,shift_apply,show T s-y = -(2*n+s+(y-n)) by dsimp [T]; ring]
  rw [eq,← mul_assoc,mul_comm (n:ℂ) factor,mul_assoc,← integral_const_mul]
  rw [neg_mul,← mul_neg,← integral_neg]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  push_cast; simp only [div_neg,neg_mul,mul_neg]; ring

private lemma tail_zero_forces {f : 𝓢(ℝ,ℂ)} (h : ∀ᵐ s : ℝ ∂volume, (∫ t in Ioi s, f t) = 0) :
    f = 0 := by
  let F := fun s : ℝ => ∫ t in Ioi s, f t
  have hF : F = fun s => (∫ t in Ioi (0:ℝ), f t) - ∫ t in (0:ℝ)..s, f t := by
    funext s
    have e := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0:ℝ)) (b := s) (μ := volume) f.integrable.integrableOn f.integrable.integrableOn
    change _ = _ - _
    rw [← e]; abel
  have hc : Continuous F := by rw [hF]; exact continuous_const.sub (intervalIntegral.continuous_primitive (fun _ _ => f.integrable.intervalIntegrable) 0)
  have hall : F = 0 := (hc.ae_eq_iff_eq volume continuous_const).mp h
  ext s
  have he (b : ℝ) : (∫ t in (0:ℝ)..b, f t) = 0 := by
    have h₁ := congrFun hall 0
    have h₂ := congrFun hall b
    rw [hF] at h₁ h₂
    simp only [intervalIntegral.integral_same,sub_zero,Pi.zero_apply] at h₁ h₂
    simpa [h₁] using h₂
  have hh := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := s) f.integrable.intervalIntegrable
    f.continuous.stronglyMeasurable.stronglyMeasurableAtFilter f.continuous.continuousAt
  rw [show (fun b : ℝ => ∫ t in (0:ℝ)..b, f t) = 0 from funext he] at hh
  simpa using hh.deriv.symm

end CutHilbert

open OMA.S_mo_263095 CutHilbert MeasureTheory Set Filter in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263095.main) := by
  rintro ⟨K,hK,hN⟩
  obtain ⟨f,hf,hpos⟩ := profile
  obtain ⟨ns,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (vanish hK hN hpos)).exists_seq_tendsto_ae
  apply hf
  apply tail_zero_forces
  filter_upwards [ha,ae_all_iff.mpr (response_ae hK f),Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with s hs he hz
  have htail := ((tendsto_const_nhds (x := -factor)).mul (limit_integral f s)).comp hm.tendsto_atTop
  have lim : Tendsto (fun k => response K f (ns k) s) atTop (𝓝 (-factor*((1/2:ℂ)*∫ t in Ioi s, f t))) := by
    apply htail.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop).eventually_gt_atTop (-s)] with k hk
    change -s < (ns k:ℝ) at hk
    exact (he (ns k) (by linarith)).symm
  have eq := tendsto_nhds_unique lim hs
  rw [hz] at eq
  have hn : factor ≠ 0 := inv_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  simpa [hn] using eq
