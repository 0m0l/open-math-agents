import OMAStatements.S_mo_122615

namespace GammaProfile
open Real Filter MeasureTheory Set OMA.S_mo_122615
open scoped Topology

noncomputable def E (q : ℝ) := exp q - 1 - q
noncomputable def H (q : ℝ) := (1+q)*log (1+q)-q
noncomputable def K (r v : ℝ) := exp (-(r^2 * E (v/r)))
noncomputable def J (r v : ℝ) := if 0 < 1+v/r then exp (-(r^2 * H (v/r))) else 0
noncomputable def G (v : ℝ) := exp (-(v^2/2))
noncomputable def D (v : ℝ) := exp (1/4-|v|/4)

lemma quadratic {f g : ℝ → ℝ} (h0 : f 0=0) (h1 : g 0=0)
    (hd : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (g x) x) (hg : HasDerivAt g 1 0) :
    Tendsto (fun q ↦ f q / q^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have d := hg.tendsto_slope_zero
  simp only [zero_add,h1,sub_zero,smul_eq_mul] at d
  have df : HasDerivAt f (g 0) 0 := hd.self_of_nhds
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun x : ℝ ↦ 2*x)
  · exact hd.filter_mono nhdsWithin_le_nhds
  · filter_upwards with x
    simpa using (hasDerivAt_pow 2 x)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  · simpa [h0] using df.continuousAt.continuousWithinAt.tendsto (s := {0}ᶜ)
  · simpa [Pi.pow_def] using ((continuous_id.pow 2 : Continuous (fun x : ℝ ↦ x^2)).continuousWithinAt (s := {(0:ℝ)}ᶜ) (x := 0)).tendsto
  · convert d.div_const 2 using 1
    ext x
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma equad : Tendsto (fun q ↦ E q / q^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  apply quadratic (g := fun q ↦ exp q-1)
  · simp [E]
  · simp
  · filter_upwards with x
    unfold E
    simpa [Pi.sub_def] using (((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x))
  · simpa using ((hasDerivAt_exp 0).sub_const 1)

lemma hquad : Tendsto (fun q ↦ H q / q^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have d (x : ℝ) := (hasDerivAt_id x).const_add 1
  apply quadratic (g := fun q ↦ log (1+q))
  · simp [H]
  · simp
  · filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with x hx
    have hn : 1+x ≠ 0 := by linarith
    convert ((d x).mul ((d x).log hn)).sub (hasDerivAt_id x) using 1
    all_goals first | rfl | (simp only [id_eq]; field_simp [hn] <;> ring)
  · simpa using ((d 0).log (by norm_num : 1+(0:ℝ)≠0))

lemma small {c : ℝ → ℝ} {u : ℝ} (hc : Tendsto c atTop (𝓝 u)) :
    Tendsto (fun r ↦ c r / r) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using hc.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

lemma scale {f c : ℝ → ℝ} {u : ℝ} (h0 : f 0=0)
    (hf : Tendsto (fun q ↦ f q / q^2) (𝓝[≠] 0) (𝓝 (1/2)))
    (hc : Tendsto c atTop (𝓝 u)) :
    Tendsto (fun r ↦ r^2 * f (c r/r)) atTop (𝓝 (u^2/2)) := by
  let A (q : ℝ) := if q=0 then (1/2:ℝ) else f q/q^2
  have ha : ContinuousAt A 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simp only [A,if_pos rfl]
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (if_neg (show q≠0 from hq)).symm
  have ht := (hc.pow 2).mul (ha.tendsto.comp (small hc))
  have hh : Tendsto (fun r ↦ (c r)^2*A (c r/r)) atTop (𝓝 (u^2/2)) := by
    simpa only [Function.comp_apply,Function.comp_def,show A 0=1/2 by simp [A],div_eq_mul_inv,one_mul] using ht
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change (c r)^2*(if c r/r=0 then 1/2 else f (c r/r)/(c r/r)^2)=_
  split_ifs with h
  · have : c r=0 := (div_eq_zero_iff.mp h).resolve_right hr.ne'
    simp [this,h0]
  · have hn : c r ≠ 0 := fun hh ↦ h (by simp [hh])
    field_simp [hn]

lemma epos (q : ℝ) : 0≤ E q := by unfold E; linarith [add_one_le_exp q]
lemma hpos {q : ℝ} (hq : 0<1+q) : 0≤ H q := by
  unfold H
  linarith [self_sub_one_le_mul_log hq.le]

lemma eshrink (t q : ℝ) (ht : 0≤t) (ht' : t≤1) : E (t*q) ≤ t*E q := by
  have h := convexOn_exp.2 (show (0:ℝ) ∈ univ from trivial) (show q ∈ univ from trivial) (show 0≤1-t by linarith) ht (by ring)
  simp [smul_eq_mul] at h
  unfold E
  linarith

lemma hshrink (t q : ℝ) (ht : 0≤t) (ht' : t≤1) (hq : 0<1+q) :
    H (t*q) ≤ t*H q := by
  have h := convexOn_mul_log.2 (show (1:ℝ) ∈ Ici 0 by norm_num) (show 1+q ∈ Ici 0 from hq.le) (show 0≤1-t by linarith) ht (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at h
  rw [show 1-t+t*(1+q)=1+t*q by ring] at h
  unfold H
  linarith

lemma edges {f : ℝ → ℝ} (h0 : f 0=0)
    (hf : Tendsto (fun q ↦ f q/q^2) (𝓝[≠] 0) (𝓝 (1/2))) :
    ∀ᶠ r in atTop, 1/4 ≤ r^2 * f (1/r) ∧ 1/4 ≤ r^2 * f (-1/r) := by
  have p := scale h0 hf (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ)))
  have m := scale h0 hf (tendsto_const_nhds (x := (-1:ℝ)) (f := (atTop : Filter ℝ)))
  exact (p.eventually (le_mem_nhds (by norm_num))).and (m.eventually (le_mem_nhds (by norm_num)))

lemma envelope {f : ℝ → ℝ} {r v : ℝ} (hp : 0≤f (v/r))
    (ha : 1/4 ≤ r^2*f (1/r) ∧ 1/4 ≤ r^2*f (-1/r))
    (hs : ∀ t : ℝ, 0≤t → t≤1 → f (t*(v/r)) ≤ t*f (v/r)) :
    exp (-(r^2*f (v/r))) ≤ D v := by
  apply exp_le_exp.mpr
  by_cases hv : |v| ≤ 1
  · nlinarith [mul_nonneg (sq_nonneg r) hp]
  have hv' : 0 < |v| := by linarith
  have h := hs |v|⁻¹ (inv_nonneg.mpr hv'.le) (inv_le_one_of_one_le₀ (by linarith))
  have hm : |v| * f (|v|⁻¹*(v/r)) ≤ f (v/r) := by
    simpa only [← mul_assoc,mul_inv_cancel₀ hv'.ne',one_mul] using mul_le_mul_of_nonneg_left h hv'.le
  have hsg : 1/4 ≤ r^2 * f (|v|⁻¹*(v/r)) := by
    rcases le_or_gt 0 v with hvp|hvn
    · rw [abs_of_nonneg hvp,show v⁻¹*(v/r)=1/r by field_simp [show v≠0 by intro hh; simp [hh] at hv]]
      exact ha.1
    · rw [abs_of_neg hvn,show (-v)⁻¹*(v/r)= -1/r by field_simp [hvn.ne]]
      exact ha.2
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg r),
    mul_le_mul_of_nonneg_left hsg hv'.le, abs_nonneg v]

lemma kbound : ∀ᶠ r in atTop, ∀ v, K r v ≤ D v := by
  filter_upwards [edges (show E 0=0 by simp [E]) equad] with r hr v
  exact envelope (epos _) hr (fun t ht ht' ↦ eshrink t _ ht ht')

lemma jbound : ∀ᶠ r in atTop, ∀ v, ‖J r v‖ ≤ D v := by
  filter_upwards [edges (show H 0=0 by simp [H]) hquad] with r hr v
  unfold J
  split_ifs with h
  · rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact envelope (hpos h) hr (fun t ht ht' ↦ hshrink t _ ht ht' h)
  · simpa [D] using (exp_pos (1/4-|v|/4)).le

lemma klim {c : ℝ → ℝ} {u : ℝ} (hc : Tendsto c atTop (𝓝 u)) :
    Tendsto (fun r ↦ K r (c r)) atTop (𝓝 (G u)) :=
  Real.continuous_exp.continuousAt.tendsto.comp (scale (show E 0=0 by simp [E]) equad hc).neg

lemma jlim (v : ℝ) : Tendsto (fun r ↦ J r v) atTop (𝓝 (G v)) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (scale (show H 0=0 by simp [H]) hquad (tendsto_const_nhds (x := v))).neg
  apply h.congr'
  filter_upwards [(small (tendsto_const_nhds (x := v))).eventually (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))]
    with r hr
  exact (if_pos (show 0<1+v/r by linarith)).symm

lemma expoInt {b : ℝ} (hb : 0<b) (m : ℕ) :
    Integrable (fun v : ℝ ↦ |v|^m * exp (-b*|v|)) := by
  have hi : IntegrableOn (fun v : ℝ ↦ v^m * exp (-b*v)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (m:ℝ)) (p := 1) (by have := Nat.cast_nonneg (α := ℝ) m; linarith : -1<(m:ℝ)) (by norm_num) hb
  have hr : IntegrableOn (fun v : ℝ ↦ |v|^m * exp (-b*|v|)) (Ioi 0) :=
    hi.congr_fun (fun v hv ↦ by simp [abs_of_pos (show 0<v from hv)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0:ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hr⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using hr

lemma intD (m : ℕ) : Integrable (fun v : ℝ ↦ |v|^m*D v) := by
  convert (expoInt (show (0:ℝ)<1/4 by norm_num) m).const_mul (exp (1/4)) using 1
  ext v
  rw [D,sub_eq_add_neg,exp_add]
  rw [show -(1/4:ℝ)*|v| = -(|v|/4) by ring]
  ring

lemma km (r : ℝ) : Measurable (K r) := by unfold K E; fun_prop
lemma jm (r : ℝ) : Measurable (J r) := by
  unfold J H
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) <;> fun_prop

lemma zlim : Tendsto (fun r ↦ ∫ v, K r v) atTop (𝓝 (∫ v, G v)) := by
  apply tendsto_integral_filter_of_dominated_convergence D
    (.of_forall fun r ↦ (km r).aestronglyMeasurable)
  · filter_upwards [kbound] with r hr
    exact .of_forall fun v ↦ by simpa [K,Real.norm_eq_abs] using hr v
  · simpa using intD 0
  · exact .of_forall fun _ ↦ klim tendsto_const_nhds

lemma newzlim : Tendsto (fun r ↦ ∫ v, J r v) atTop (𝓝 (∫ v, G v)) := by
  apply tendsto_integral_filter_of_dominated_convergence D
    (.of_forall fun r ↦ (jm r).aestronglyMeasurable)
    (jbound.mono fun _ h ↦ .of_forall h)
    (by simpa using intD 0) (.of_forall jlim)

lemma pow_bound {r : ℝ} (hr : ∀ v, K r v ≤ D v) (v : ℝ) (m : ℕ) :
    ‖v^m*K r v‖ ≤ |v|^m*D v := by
  rw [Real.norm_eq_abs, abs_mul,abs_pow,abs_of_pos (show 0<K r v from exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hr v) (by positivity)

lemma totalMoment (m : ℕ) : Tendsto (fun r ↦ ∫ v : ℝ, v^m*K r v) atTop
    (𝓝 (∫ v : ℝ, v^m*G v)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun v ↦ |v|^m*D v)
  · exact .of_forall fun r ↦ ((measurable_id.pow_const m).mul (km r)).aestronglyMeasurable
  · exact kbound.mono fun r hr ↦ .of_forall fun v ↦ pow_bound hr v m
  · exact intD m
  · exact .of_forall fun _ ↦ tendsto_const_nhds.mul (klim tendsto_const_nhds)

lemma tailMoment {c : ℝ → ℝ} {u : ℝ} (hc : Tendsto c atTop (𝓝 u)) (m : ℕ) :
    Tendsto (fun r ↦ ∫ v in Ioi (c r), v^m*K r v) atTop (𝓝 (∫ v in Ioi u, v^m*G v)) := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  apply tendsto_integral_filter_of_dominated_convergence (fun v ↦ |v|^m*D v)
  · exact .of_forall fun r ↦ (((measurable_id.pow_const m).mul (km r)).indicator measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [kbound] with r hr
    apply Eventually.of_forall
    intro v
    by_cases h : v ∈ Ioi (c r)
    · simpa [indicator_of_mem h] using pow_bound hr v m
    · simp [indicator_of_notMem h,D]; positivity
  · exact intD m
  · filter_upwards [volume.ae_ne u] with v hv
    rcases lt_or_gt_of_ne hv with h|h
    · simp only [indicator_of_notMem (show v ∉ Ioi u from not_lt.mpr h.le)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hc.eventually (lt_mem_nhds h)] with r hr
      exact (indicator_of_notMem (show v ∉ Ioi (c r) from not_lt.mpr hr.le) _).symm
    · simp only [indicator_of_mem (show v ∈ Ioi u from h)]
      apply ((tendsto_const_nhds (x := v^m)).mul (klim (tendsto_const_nhds (x := v)))).congr'
      filter_upwards [hc.eventually (gt_mem_nhds h)] with r hr
      exact (indicator_of_mem (show v ∈ Ioi (c r) from hr) (fun y ↦ y^m*K r y)).symm

lemma gaussianPos : 0 < ∫ v, G v := by
  have he : G = fun v : ℝ ↦ exp (-(1/2:ℝ)*v^2) := by ext v; unfold G; congr 1; ring
  rw [he, integral_gaussian]
  positivity

lemma totalFirst : (∫ v : ℝ, v*G v)=0 := by
  have h := integral_neg_eq_self (fun v : ℝ ↦ v*G v) (μ := volume)
  simp only [G,neg_sq,neg_mul,integral_neg] at h
  unfold G
  linarith

lemma tailFirst (u : ℝ) : (∫ v in Ioi u, v*G v)= G u := by
  have h : (fun v : ℝ ↦ v*G v) = fun v ↦ v*exp (-(1/2:ℝ)*v^2) := by
    ext v; unfold G; congr 2; ring
  have ht := tendsto_exp_atBot.comp ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
    (show -(1/2:ℝ)<0 by norm_num))
  have ht' : Tendsto (fun v ↦ -G v) atTop (𝓝 0) := by
    convert ht.neg using 1
    · ext v; unfold G; congr 2; dsimp; ring
    · simp
  have hd (v : ℝ) : HasDerivAt (fun x ↦ -G x) (v*G v) v := by
    have aux := (((hasDerivAt_pow 2 v).div_const 2).neg.exp).neg
    convert! aux using 1 <;> dsimp [G] <;> ring
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hd v)
    (show IntegrableOn (fun v ↦ v*G v) (Ioi u) by rw [h]; exact (integrable_mul_exp_neg_mul_sq (by norm_num)).integrableOn) ht'

noncomputable def tilt (r : ℝ) (S : Set ℝ) (h : ℝ) :=
  ∫ v in S, exp (h*v)*K r v

lemma tiltDeriv {r : ℝ} (hr : ∀ v, K r v ≤ D v) (S : Set ℝ) :
    HasDerivAt (tilt r S) (∫ v in S, v*K r v) 0 := by
  let B (v : ℝ) := |v| * exp (1/4-|v|/8)
  have bi : Integrable B := by
    convert (expoInt (show (0:ℝ)<1/8 by norm_num) 1).const_mul (exp (1/4)) using 1
    ext v
    simp only [B,pow_one,sub_eq_add_neg,exp_add]
    rw [show -(1/8:ℝ)*|v| = -(|v|/8) by ring]
    ring
  have ki : Integrable (K r) := by
    have hD : Integrable D volume := by simpa using intD 0
    refine hD.mono' (km r).aestronglyMeasurable ?_
    exact .of_forall fun v ↦ by simpa [K,Real.norm_eq_abs] using hr v
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := fun h v : ℝ ↦ exp (h*v)*K r v) (F' := fun h v : ℝ ↦ v*(exp (h*v)*K r v))
    (bound := B) (Ioo_mem_nhds (show -(1/8:ℝ)<0 by norm_num) (show (0:ℝ)<1/8 by norm_num))
    (Eventually.of_forall fun h ↦ ((by fun_prop : Measurable (fun v : ℝ ↦ exp (h*v))).mul (km r)).aestronglyMeasurable)
    (by simpa [IntegrableOn] using ki.integrableOn (s := S))
    (by simpa [Pi.mul_def] using (measurable_id.mul (km r)).aestronglyMeasurable (μ := volume.restrict S))
    (Eventually.of_forall fun v h hh ↦ ?_) bi.integrableOn
    (Eventually.of_forall fun v h _ ↦ ?_)
  · unfold tilt
    simpa using h.2
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos (exp_pos _) (show 0<K r v from exp_pos _))]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg v)
    calc
      _ ≤ exp (h*v)*D v := mul_le_mul_of_nonneg_left (hr v) (exp_pos _).le
      _ ≤ exp (1/4-|v|/8) := by
        rw [D,← exp_add,exp_le_exp]
        have hhv : |h| ≤ 1/8 := abs_le.mpr ⟨hh.1.le,hh.2.le⟩
        have hh' := mul_le_mul_of_nonneg_right hhv (abs_nonneg v)
        nlinarith [le_abs_self (h*v),abs_mul h v]
  · convert! ((((hasDerivAt_id h).mul_const v).exp).mul_const (K r v)) using 1 <;>
      dsimp <;> ring


lemma cutoffPos {r : ℝ} (hr : 0<r) (v : ℝ) : 0<cutoff r v :=
  mul_pos (sq_pos_of_pos hr) (exp_pos _)

lemma cutoffMono {r : ℝ} (hr : 0<r) : StrictMono (cutoff r) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (div_lt_div_of_pos_right hab hr)) (sq_pos_of_pos hr)

lemma cutoffOnto {r t : ℝ} (hr : 0<r) (ht : 0<t) :
    cutoff r (r*log (t/r^2))=t := by
  unfold cutoff
  rw [mul_div_cancel_left₀ _ hr.ne',exp_log (div_pos ht (sq_pos_of_pos hr))]
  field_simp

lemma cutUniv {r : ℝ} (hr : 0<r) : cutoff r '' univ = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨v,-,rfl⟩
    exact cutoffPos hr v
  · intro ht
    exact ⟨_,trivial,cutoffOnto hr ht⟩

lemma cutIoi {r : ℝ} (hr : 0<r) (c : ℝ) : cutoff r '' Ioi c = Ioi (cutoff r c) := by
  ext t
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact cutoffMono hr hv
  · intro ht
    have h := cutoffOnto hr ((cutoffPos hr c).trans ht)
    exact ⟨_,(cutoffMono hr).lt_iff_lt.mp (h.symm ▸ (show cutoff r c<t from ht)),h⟩

lemma gammaSub {r : ℝ} (hr : 0<r) (y : ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫ t in cutoff r '' S, t^(y-1)*exp (-t)) =
      (exp (y*log (r^2)-r^2)/r) * tilt r S ((y-r^2)/r) := by
  have hd (v : ℝ) : HasDerivAt (cutoff r) (cutoff r v/r) v := by
    unfold cutoff
    convert! ((((hasDerivAt_id v).div_const r).exp).const_mul (r^2)) using 1 <;> dsimp <;> ring
  rw [integral_image_eq_integral_abs_deriv_smul hs (fun v _ ↦ (hd v).hasDerivWithinAt)
    (cutoffMono hr).injective.injOn,tilt,← integral_const_mul]
  apply setIntegral_congr_fun hs
  intro v _
  have ht := cutoffPos hr v
  dsimp only
  rw [abs_of_pos (div_pos ht hr),smul_eq_mul,rpow_def_of_pos ht]
  have ha : log (cutoff r v) = log (r^2)+v/r := by
    rw [cutoff,log_mul (sq_pos_of_pos hr).ne' (exp_pos _).ne',log_exp]
  have hl : cutoff r v / r = exp (log (cutoff r v)) / r := by rw [exp_log ht]
  rw [hl, ha, K]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  simp only [← exp_add]
  congr 1
  unfold cutoff E
  field_simp
  ring

lemma Qtilt {r : ℝ} (hr : 0<r) (c y : ℝ) :
    Q y (cutoff r c) = tilt r (Ioi c) ((y-r^2)/r) / tilt r univ ((y-r^2)/r) := by
  unfold Q
  rw [← cutIoi hr c,← cutUniv hr,gammaSub hr y measurableSet_Ioi,gammaSub hr y MeasurableSet.univ]
  exact mul_div_mul_left _ _ (div_ne_zero (exp_pos _).ne' hr.ne')

lemma derivative {r : ℝ} (hr : 0<r) (hb : ∀ v, K r v≤D v) (hz : (∫ v, K r v)≠0) (c : ℝ) :
    r*deriv (fun x ↦ Q x (cutoff r c)) (r^2) =
      ((∫ v in Ioi c, v*K r v)*(∫ v, K r v) - (∫ v in Ioi c, K r v)*(∫ v, v*K r v)) /
      (∫ v, K r v)^2 := by
  have h0 (S : Set ℝ) : tilt r S 0 = ∫ v in S, K r v := by simp [tilt]
  have h := (tiltDeriv hb (Ioi c)).div (tiltDeriv hb univ) (by simpa [h0] using hz)
  have hh := ((hasDerivAt_id (r^2)).sub_const (r^2)).div_const r
  have hc := h.comp_of_eq (r^2) hh (by simp)
  have he : (fun x ↦ Q x (cutoff r c)) =
      ((fun w ↦ tilt r (Ioi c) w / tilt r univ w) ∘ (fun x ↦ (x-r^2)/r)) := by
    ext x; exact Qtilt hr c x
  simp only [Pi.div_def,id_eq] at hc
  rw [he,hc.deriv]
  simp [h0]
  field_simp

lemma normSub {r : ℝ} (hr : 0<r) :
    (∫ y in Ioi 0, weight y (r^2)) = r*(∫ v, J r v) := by
  let f (v : ℝ) := r^2+r*v
  have hm : StrictMono f := by intro a b hab; dsimp [f]; nlinarith [mul_lt_mul_of_pos_left hab hr]
  have img : f '' Ioi (-r) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change 0<r^2+r*x
      nlinarith [mul_lt_mul_of_pos_left (show -r<x from hx) hr]
    · intro hy
      have h : 0<y := hy
      refine ⟨(y-r^2)/r, (lt_div_iff₀ hr).mpr (by nlinarith),?_⟩
      dsimp [f]; field_simp; ring
  have d (v : ℝ) : HasDerivAt f r v := by
    unfold f
    simpa [id_eq] using (((hasDerivAt_id v).const_mul r).const_add (r^2))
  have j : J r = (Ioi (-r)).indicator (fun v ↦ exp (-(r^2*H (v/r)))) := by
    ext v
    have h : 0<1+v/r ↔ -r<v := by
      have hh := lt_div_iff₀ (a := (-1:ℝ)) (b := v) hr
      simp only [neg_one_mul] at hh
      constructor <;> intro h
      · exact hh.mp (by linarith)
      · linarith [hh.mpr h]
    simp [J,indicator,h,Set.mem_Ioi]
  rw [← img,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ ↦ (d v).hasDerivWithinAt) hm.injective.injOn,j,integral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  rw [abs_of_pos hr,smul_eq_mul]
  congr 1
  unfold weight H
  have hp : 0<1+v/r := by have := (lt_div_iff₀ hr).mpr (show (-1:ℝ)*r<v by simpa using hv); linarith
  have he : f v=r^2*(1+v/r) := by dsimp [f]; field_simp
  rw [he,log_mul (sq_pos_of_pos hr).ne' hp.ne']
  congr 1
  ring

lemma weightCut {r : ℝ} (hr : 0<r) (v : ℝ) :
    weight (r^2) (cutoff r v) = K r v := by
  unfold weight cutoff K E
  rw [log_mul (sq_pos_of_pos hr).ne' (exp_pos _).ne', log_exp]
  congr 1
  ring

lemma derivativeLim {c : ℝ → ℝ} {u : ℝ} (hc : Tendsto c atTop (𝓝 u)) :
    Tendsto (fun r ↦ r*deriv (fun x ↦ Q x (cutoff r (c r))) (r^2)) atTop
      (𝓝 (G u / ∫ v, G v)) := by
  have m : Tendsto (fun r ↦ ∫ v : ℝ, v*K r v) atTop (𝓝 0) := by
    simpa [totalFirst] using totalMoment 1
  have t : Tendsto (fun r ↦ ∫ v in Ioi (c r), v*K r v) atTop (𝓝 (G u)) := by
    simpa [tailFirst] using tailMoment hc 1
  have p : Tendsto (fun r ↦ ∫ v in Ioi (c r), K r v) atTop (𝓝 (∫ v in Ioi u, G v)) := by
    simpa using tailMoment hc 0
  have h := ((t.mul zlim).sub (p.mul m)).div (zlim.pow 2) (pow_ne_zero 2 gaussianPos.ne')
  have he : (G u*(∫ v, G v) - (∫ v in Ioi u, G v)*0)/(∫ v, G v)^2 =
      G u / (∫ v, G v) := by field_simp [gaussianPos.ne'] <;> ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),kbound,zlim.eventually (lt_mem_nhds gaussianPos)] with r hr hb hz
  exact (derivative hr hb (ne_of_gt hz) (c r)).symm

lemma normalizationLim {c : ℝ → ℝ} {u : ℝ} (hc : Tendsto c atTop (𝓝 u)) :
    Tendsto (fun r ↦ (∫ y in Ioi 0, weight y (cutoff r (c r)))/r) atTop (𝓝 (∫ v, G v)) := by
  let a (r : ℝ) := exp ((c r/r)/2)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((small hc).div_const 2)
  have ht : Tendsto (fun r ↦ r*a r) atTop atTop :=
    tendsto_id.atTop_mul_pos (by norm_num : (0:ℝ)<1) ha
  have hj := ha.mul (newzlim.comp ht)
  rw [one_mul] at hj
  apply hj.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hρ : 0<r*a r := mul_pos hr (exp_pos _)
  have he : cutoff r (c r) = (r*a r)^2 := by
    rw [mul_pow,cutoff]; congr 1
    dsimp [a]
    rw [pow_two,← exp_add]; congr 1; ring
  rw [he,normSub hρ]
  dsimp [Function.comp_apply]
  field_simp


end GammaProfile

open GammaProfile OMA.S_mo_122615 Real MeasureTheory Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_122615.main := by
  intro c u hc
  have hg : G u ≠ 0 := (exp_pos _).ne'
  have h := ((derivativeLim hc).mul (normalizationLim hc)).div (klim hc) hg
  rw [div_mul_cancel₀ _ gaussianPos.ne',div_self hg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [density,weightCut hr]
  simp only [Pi.div_apply]
  field_simp

