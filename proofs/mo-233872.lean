import OMAStatements.S_mo_233872
open MeasureTheory Filter Topology FourierTransform
open scoped BigOperators ENNReal NNReal ContDiff SchwartzMap Pointwise
namespace OMA.P_mo_233872
open Complex (I continuous_conj norm_real ofReal_re ofReal_im reCLM reCLM_apply mul_re add_re add_im mul_im sub_re abs_re_le_norm continuous_re continuous_ofReal norm_def normSq_apply)
open Real (exp sqrt Gamma rpow_nonneg rpow_pos_of_pos rpow_add rpow_mul rpow_le_rpow norm_of_nonneg norm_eq_abs exp_pos mul_rpow rpow_one rpow_two rpow_neg zero_rpow rpow_natCast rpow_add_of_nonneg continuous_exp continuous_rpow_const sq_sqrt sqrt_eq_rpow exp_le_exp exp_add one_le_rpow dist_eq measurable_exp rpow_sub div_rpow rpow_le_one rpow_lt_rpow exp_neg exp_le_one_iff rpow_le_rpow_of_nonpos rpow_le_rpow_of_exponent_le rpow_neg_one pi_pos Gamma_pos_of_pos abs_cos_le_one continuousOn_exp)
open Metric (ball closedBall mem_ball mem_closedBall isOpen_ball ball_subset_ball ball_mem_nhds mem_ball_self ball_subset_closedBall closedBall_subset_ball)
open Set (Ioi Ioc Icc Ioo mem_Ioi mem_Ioc subset_univ univ mem_union mem_iUnion₂ disjoint_left mapsTo_univ)
open ENNReal (ofReal ofReal_mul ofReal_le_ofReal ofReal_rpow_of_nonneg ofReal_pos ofReal_add ofReal_one ofReal_zero mul_lt_top rpow_lt_top_of_nonneg ofReal_lt_top toReal_mul toReal_rpow toReal_pos toReal_nonneg toReal_mono toReal_ofReal ofReal_toReal toReal_add)
open ContinuousLinearMap (integral_apply opNorm_le_bound)
open List (map_cons sum_cons prod_cons map_nil prod_nil mem_map)
open Finset (single_le_sum sum_nonneg)
open OMA.S_mo_233872
private noncomputable def h_0:L2 →L[ℂ] L2 :=
 (Lp.fourierTransformₗᵢ R3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap
private noncomputable def h_22:L2 →L[ℂ] L2 :=
 (Lp.fourierTransformₗᵢ R3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
private lemma h_21 (u:L2):h_0 u = (𝓕 u:L2):=rfl
private lemma fourierInvCLM_apply (u:L2):h_22 u = (𝓕⁻ u:L2):=rfl
private lemma h_30 (u:L2):‖h_0 u‖ = ‖u‖:=Lp.norm_fourier_eq u
private lemma h_64 (u:L2):‖h_22 u‖ = ‖u‖ :=
 (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map u
private lemma h_44 (u:L2):h_22 (h_0 u) = u :=
 (Lp.fourierTransformₗᵢ R3 ℂ).symm_apply_apply u
private lemma h_63 (u:L2):h_0 (h_22 u) = u :=
 (Lp.fourierTransformₗᵢ R3 ℂ).apply_symm_apply u
private lemma coeFn_finset_sum {ι:Type*} (s:Finset ι) (f:ι → L2) :
  ((∑ i ∈ s, f i:L2):R3 → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, (f i:R3 → ℂ) x:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  filter_upwards [Lp.coeFn_zero ℂ 2 (μ:=(volume:Measure R3))] with x hx
  exact hx
 | @insert a s ha ih =>
  rw [Finset.sum_insert ha]
  filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s,f i),ih] with x hx1 hx2
  rw [hx1,Pi.add_apply,hx2,Finset.sum_insert ha]
private lemma h_1 {f:R3 → ℂ} (hf:MemLp f 2 volume) :
  Integrable (fun x => ‖f x‖^2) volume:=by
 have hlt:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hf.2
 have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
 rw [h2] at hlt
 refine ⟨hf.aestronglyMeasurable.norm.pow 2,?_⟩
 rw [HasFiniteIntegral]
 have heq:(fun x => ‖‖f x‖^2‖ₑ) = fun x => ‖f x‖ₑ^(2:ℝ):=by
  ext x
  rw [← ofReal_norm, norm_of_nonneg (sq_nonneg _), ← ofReal_norm,
   ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
 rwa [heq]
private lemma h_17 {f:R3 → ℂ}
  (hm:AEStronglyMeasurable f volume) (hsq:Integrable (fun x => ‖f x‖^2) volume) :
  MemLp f 2 volume:=by
 refine ⟨hm,?_⟩
 rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
 have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
 rw [h2]
 have heq:(fun x => ‖f x‖ₑ^(2:ℝ)) = fun x => ‖‖f x‖^2‖ₑ:=by
  ext x
  rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two,
   ← ofReal_norm, norm_of_nonneg (sq_nonneg _)]
 rw [heq]
 exact hsq.hasFiniteIntegral
private lemma h_7 {f g:R3 → ℂ}
  (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) :
  Integrable (fun x => f x*g x) volume:=by
 have hdom:Integrable (fun x => (1/2:ℝ)*(‖f x‖^2+‖g x‖^2)) volume :=
  ((h_1 hf).add (h_1 hg)).const_mul _
 refine hdom.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
 rw [norm_mul]
 nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
private lemma h_8 {f:R3 → ℂ} (hf:MemLp f 2 volume) :
  ‖hf.toLp f‖ = sqrt (∫ x:R3, ‖f x‖^2):=by
 rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
  eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
 have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
 rw [h2]
 have heq:(fun x => ‖f x‖ₑ^(2:ℝ)) = fun x => ofReal (‖f x‖^2):=by
  ext x
  rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),rpow_two]
 rw [heq, ← ofReal_integral_eq_lintegral_ofReal (h_1 hf)
  (ae_of_all _ fun _ => sq_nonneg _),
  ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
  toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
  ← sqrt_eq_rpow]
private lemma h_24 (u:L2) :
  ‖u‖^2 = ∫ x:R3, ‖(u:R3 → ℂ) x‖^2:=by
 have h1:=h_8 (Lp.memLp u)
 rw [Lp.toLp_coeFn] at h1
 rw [h1,sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
private lemma h_37 {f g:R3 → ℂ}
  (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) :
  ‖∫ x:R3, f x*g x‖ ≤ ‖hf.toLp f‖*‖hg.toLp g‖:=by
 have hfc:MemLp (fun x => starRingEnd ℂ (f x)) 2 volume :=
  hf.mono (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
   (ae_of_all _ fun x => by simp)
 have hinner:@inner ℂ L2 _ (hfc.toLp (fun x => starRingEnd ℂ (f x))) (hg.toLp g) =
   ∫ x:R3, f x*g x:=by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hfc.coeFn_toLp,hg.coeFn_toLp] with x h1 h2
  rw [h1,h2,RCLike.inner_apply];simp [mul_comm]
 have hnorm_c:‖hfc.toLp (fun x => starRingEnd ℂ (f x))‖ = ‖hf.toLp f‖:=by
  rw [h_8 hfc,h_8 hf]
  congr 1;refine integral_congr_ae (ae_of_all _ fun x => by simp)
 rw [← hinner,← hnorm_c]
 exact norm_inner_le_norm _ _
private lemma h_25 {m f:R3 → ℂ} {C:ℝ} (hC:0 ≤ C)
  (hm:AEStronglyMeasurable m volume) (hbd:∀ x, ‖m x‖ ≤ C) (hf:MemLp f 2 volume) :
  MemLp (fun x => m x*f x) 2 volume:=by
 refine (hf.const_mul (C:ℂ)).mono (hm.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
 rw [norm_mul,norm_mul,norm_real,norm_of_nonneg hC]
 exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
private lemma norm_toLp_mul_le {m f:R3 → ℂ} {C:ℝ} (hC:0 ≤ C)
  (hm:AEStronglyMeasurable m volume) (hbd:∀ x, ‖m x‖ ≤ C) (hf:MemLp f 2 volume) :
  ‖(h_25 hC hm hbd hf).toLp (fun x => m x*f x)‖ ≤ C*‖hf.toLp f‖:=by
 rw [h_8,h_8]
 have hle:∫ x:R3, ‖m x*f x‖^2 ≤ C^2*∫ x:R3, ‖f x‖^2:=by
  rw [← integral_const_mul]
  refine integral_mono (h_1 (h_25 hC hm hbd hf))
   ((h_1 hf).const_mul (C^2)) fun x => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2) (sq_nonneg _)
 calc
  sqrt (∫ x:R3, ‖m x*f x‖^2) ≤ sqrt (C^2*∫ x:R3, ‖f x‖^2) :=
   Real.sqrt_le_sqrt hle
  _ = C*sqrt (∫ x:R3, ‖f x‖^2):=by
   rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]
private noncomputable def mulOp (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C):L2 →L[ℂ] L2 :=
 LinearMap.mkContinuous
  {
   toFun:=fun u => (h_25 hC hm hbd (Lp.memLp u)).toLp (fun x => m x*u x)
   map_add':=fun u v => by
    refine Lp.ext ?_
    filter_upwards [(h_25 hC hm hbd (Lp.memLp (u+v))).coeFn_toLp,
     Lp.coeFn_add (h_25 hC hm hbd (Lp.memLp u) |>.toLp _)
      (h_25 hC hm hbd (Lp.memLp v) |>.toLp _),
     (h_25 hC hm hbd (Lp.memLp u)).coeFn_toLp,
     (h_25 hC hm hbd (Lp.memLp v)).coeFn_toLp,
     Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
    rw [h1,h2,Pi.add_apply,h3,h4,h5,Pi.add_apply,mul_add]
   map_smul':=fun c u => by
    refine Lp.ext ?_
    filter_upwards [(h_25 hC hm hbd (Lp.memLp (c • u))).coeFn_toLp,
     Lp.coeFn_smul c (h_25 hC hm hbd (Lp.memLp u) |>.toLp _),
     (h_25 hC hm hbd (Lp.memLp u)).coeFn_toLp,
     Lp.coeFn_smul c u] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h2,Pi.smul_apply,h3,h4,Pi.smul_apply,smul_eq_mul,smul_eq_mul];ring }
  C
  (fun u => by
   have h:=norm_toLp_mul_le hC hm hbd (Lp.memLp u)
   simpa [Lp.toLp_coeFn] using h)
private lemma h_42 (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C) (u:L2) :
  (mulOp m hm hC hbd u:R3 → ℂ) =ᵐ[volume] fun x => m x*u x :=
 (h_25 hC hm hbd (Lp.memLp u)).coeFn_toLp
private lemma norm_mulOp_le (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C) :
  ‖mulOp m hm hC hbd‖ ≤ C :=
 LinearMap.mkContinuous_norm_le _ hC _
private noncomputable def fmOp (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C):L2 →L[ℂ] L2 :=
 h_22.comp ((mulOp m hm hC hbd).comp h_0)
private lemma coeFn_fourier_fmOp (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C) (u:L2) :
  (h_0 (fmOp m hm hC hbd u):R3 → ℂ) =ᵐ[volume] fun ξ => m ξ*(h_0 u:R3 → ℂ) ξ:=by
 have h:h_0 (fmOp m hm hC hbd u) = mulOp m hm hC hbd (h_0 u):=by
  dsimp [fmOp];exact h_63 _
 rw [h];exact h_42 m hm hC hbd (h_0 u)
private lemma norm_fmOp_le (m:R3 → ℂ) (hm:AEStronglyMeasurable m volume)
  {C:ℝ} (hC:0 ≤ C) (hbd:∀ x, ‖m x‖ ≤ C) :
  ‖fmOp m hm hC hbd‖ ≤ C:=by
 refine opNorm_le_bound _ hC fun u => ?_
 change ‖h_22 (mulOp m hm hC hbd (h_0 u))‖ ≤ C*‖u‖
 rw [h_64]
 calc
  ‖mulOp m hm hC hbd (h_0 u)‖ ≤ ‖mulOp m hm hC hbd‖*‖h_0 u‖ :=
   ContinuousLinearMap.le_opNorm _ _
  _ ≤ C*‖u‖:=by
   rw [h_30]
   exact mul_le_mul_of_nonneg_right (norm_mulOp_le m hm hC hbd) (norm_nonneg _)
private lemma h_41 {w:R3 → ℂ}
  (hw_loc:∀ R:ℝ, 0 < R → MemLp ((ball (0:R3) R).indicator w) 2 volume)
  (h0:∀ g:𝓢(R3, ℂ), ∫ x:R3, g x*w x = 0) :
  w =ᵐ[volume] 0:=by
 have hball:∀ k:ℕ, ∀ᵐ x ∂volume, x ∈ closedBall (0:R3) ((k:ℝ)+1) → w x = 0:=by
  intro k
  let b:ContDiffBump (0:R3) :=
   { rIn:=(k:ℝ)+1, rOut:=(k:ℝ)+2, rIn_pos:=by positivity, rIn_lt_rOut:=by linarith }
  have hb_cd:ContDiff ℝ (⊤:ℕ∞) (fun x:R3 => (b x:ℂ)) :=
   Complex.ofRealCLM.contDiff.comp (b.contDiff (n:=(⊤:ℕ∞)))
  have hb_cs:HasCompactSupport (fun x:R3 => (b x:ℂ)):=by
   refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) ((k:ℝ)+2)) fun x hx => ?_
   rw [mem_closedBall]
   by_contra hlt;push Not at hlt
   exact hx (by simp [b.zero_of_le_dist hlt.le])
  let bw:R3 → ℂ:=fun x => (b x:ℂ)*w x
  have hbw_mem:MemLp bw 2 volume:=by
   have hres:=hw_loc ((k:ℝ)+2) (by positivity)
   have heq:bw = fun x => (b x:ℂ)*(ball (0:R3) ((k:ℝ)+2)).indicator w x:=by
    ext x
    by_cases hx:x ∈ ball (0:R3) ((k:ℝ)+2)
    · rw [Set.indicator_of_mem hx]
    ·
     rw [Set.indicator_of_notMem hx,mul_zero]
     have hge:(k:ℝ)+2 ≤ dist x 0:=by simpa [mem_ball] using hx
     simp [bw,b.zero_of_le_dist hge]
   rw [heq]
   refine h_25 zero_le_one hb_cd.continuous.aestronglyMeasurable (fun x => ?_) hres
   rw [norm_real,norm_of_nonneg b.nonneg];exact b.le_one
  have hbwc_mem:MemLp (fun x => starRingEnd ℂ (bw x)) 2 volume :=
   hbw_mem.mono (continuous_conj.comp_aestronglyMeasurable hbw_mem.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp)
  let u:L2:=hbwc_mem.toLp (fun x => starRingEnd ℂ (bw x))
  have hinner_zero:∀ ζ:𝓢(R3, ℂ), @inner ℂ L2 _ u (ζ.toLp 2) = 0:=by
   intro ζ
   rw [L2.inner_def]
   have hcongr:(∫ x:R3, inner ℂ (u x) ((ζ.toLp 2:L2) x)) =
     ∫ x:R3, ((b x:ℂ)*ζ x)*w x:=by
    refine integral_congr_ae ?_
    filter_upwards [hbwc_mem.coeFn_toLp,ζ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1,h2,RCLike.inner_apply]
    simp only [RingHomCompTriple.comp_apply,RingHom.id_apply,bw];ring
   rw [hcongr]
   exact h0 ((hb_cs.mul_right).toSchwartzMap (hb_cd.mul (ζ.smooth ⊤)))
  have hu_zero:u = 0:=by
   have hcl:∀ v:L2, @inner ℂ L2 _ u v = 0:=fun v =>
    DenseRange.induction_on (p:=fun v:L2 => @inner ℂ L2 _ u v = 0)
     (SchwartzMap.denseRange_toLpCLM (E:=R3) (F := ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top)
     v (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hinner_zero
   exact inner_self_eq_zero.mp (hcl u)
  have hbw_ae:bw =ᵐ[volume] 0:=by
   have h1:(u:R3 → ℂ) =ᵐ[volume] 0:=by rw [hu_zero];exact Lp.coeFn_zero ℂ 2 volume
   filter_upwards [hbwc_mem.coeFn_toLp,h1] with x hx1 hx2
   have:starRingEnd ℂ (bw x) = 0:=hx1.symm.trans hx2
   simpa using congrArg (starRingEnd ℂ) this
  filter_upwards [hbw_ae] with x hx hmem
  have hbx:b x = 1:=b.one_of_mem_closedBall hmem
  simpa [bw,hbx] using hx
 filter_upwards [ae_all_iff.mpr hball] with x hx
 obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
 exact hx k (by rw [mem_closedBall,dist_zero_right];linarith)
private lemma h_27 {x:ℝ≥0∞} {y z:ℝ} (hy:0 ≤ y) (hz:0 ≤ z) :
  x^(y+z) = x^y*x^z :=
 ENNReal.rpow_add_of_nonneg y z hy hz
private lemma h_19 (y:R3) :
  MeasurePreserving (fun x:R3 => x - y) volume volume:=by
 have h:(fun x:R3 => x - y) = fun x => x+(-y):=by ext x;abel
 rw [h];exact measurePreserving_add_right volume (-y)
private lemma h_23 :
  MeasurePreserving (fun p:R3 × R3 => (p.1 - p.2, p.2))
   (volume.prod volume) (volume.prod volume):=by
 classical
 have hm:Measurable (fun p:R3 × R3 => (p.1 - p.2, p.2)) :=
  (measurable_fst.sub measurable_snd).prodMk measurable_snd
 refine ⟨hm,(Measure.prod_eq fun s t hs ht => ?_).symm⟩
 rw [Measure.map_apply hm (hs.prod ht)]
 rw [Measure.prod_apply_symm (hm (hs.prod ht))]
 have hslice:∀ y:R3, volume ((fun x:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t))) =
   if y ∈ t then volume s else 0:=fun y => by
  by_cases hy:y ∈ t
  ·
   rw [if_pos hy]
   have heq:(fun x:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) =
     (fun x:R3 => x - y) ⁻¹' s:=by ext x;simp [hy]
   rw [heq]
   exact (h_19 y).measure_preimage hs.nullMeasurableSet
  ·
   rw [if_neg hy]
   have heq:(fun x:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) = ∅:=by
    ext x;simp [hy]
   rw [heq,measure_empty]
 simp_rw [hslice]
 have hind:(fun y:R3 => if y ∈ t then volume s else 0) = t.indicator (fun _ => volume s):=by
  ext y;simp [Set.indicator]
 rw [hind,lintegral_indicator ht,setLIntegral_const,mul_comm]
private def measurableEquiv_sub_prod:(R3 × R3) ≃ᵐ (R3 × R3) where
 toFun:=fun p => (p.1 - p.2, p.2)
 invFun:=fun q => (q.1+q.2, q.2)
 left_inv:=fun p => by simp
 right_inv:=fun q => by simp
 measurable_toFun:=(measurable_fst.sub measurable_snd).prodMk measurable_snd
 measurable_invFun:=(measurable_fst.add measurable_snd).prodMk measurable_snd
private lemma measurePreserving_fst_sub_prod :
  MeasurePreserving (fun p:R3 × R3 => (p.1, p.1 - p.2))
   (volume.prod volume) (volume.prod volume):=by
 classical
 have hm:Measurable (fun p:R3 × R3 => (p.1, p.1 - p.2)) :=
  measurable_fst.prodMk (measurable_fst.sub measurable_snd)
 refine ⟨hm,(Measure.prod_eq fun s t hs ht => ?_).symm⟩
 rw [Measure.map_apply hm (hs.prod ht),Measure.prod_apply (hm (hs.prod ht))]
 have hslice:∀ x:R3, volume ((fun y:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t))) =
   if x ∈ s then volume t else 0:=fun x => by
  by_cases hx:x ∈ s
  ·
   rw [if_pos hx]
   have heq:(fun y:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t)) =
     (fun y:R3 => x - y) ⁻¹' t:=by ext y;simp [hx]
   rw [heq];exact (Measure.measurePreserving_sub_left volume x).measure_preimage ht.nullMeasurableSet
  ·
   rw [if_neg hx]
   have heq:(fun y:R3 => (x, y)) ⁻¹' ((fun p:R3 × R3 => (p.1, p.1 - p.2)) ⁻¹' (s ×ˢ t)) = ∅:=by
    ext y;simp [hx]
   rw [heq,measure_empty]
 simp_rw [hslice]
 have hind:(fun x:R3 => if x ∈ s then volume t else 0) = s.indicator (fun _ => volume t):=by
  ext x;simp [Set.indicator]
 rw [hind,lintegral_indicator hs,setLIntegral_const,mul_comm]
private def measurableEquiv_fst_sub_prod:(R3 × R3) ≃ᵐ (R3 × R3) where
 toFun:=fun p => (p.1, p.1 - p.2)
 invFun:=fun q => (q.1, q.1 - q.2)
 left_inv:=fun p => by simp
 right_inv:=fun q => by simp
 measurable_toFun:=measurable_fst.prodMk (measurable_fst.sub measurable_snd)
 measurable_invFun:=measurable_fst.prodMk (measurable_fst.sub measurable_snd)
private lemma lintegral_convolution_le {k u:R3 → ℝ≥0∞}
  (hk:AEMeasurable k volume) (hu:AEMeasurable u volume)
  {p q r:ℝ} (hp:1 < p) (hq:1 < q) (hr:1 < r)
  (hrel:1/p+1/q = 1+1/r) :
  (∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^r)^(1/r) ≤
   (∫⁻ x:R3, k x^q)^(1/q)*(∫⁻ x:R3, u x^p)^(1/p):=by
 have hp0:0 < p:=by linarith
 have hq0:0 < q:=by linarith
 have hr0:0 < r:=by linarith
 let p':ℝ:=p/(p - 1)
 let q':ℝ:=q/(q - 1)
 have hp':1 < p':=by dsimp [p'];rw [one_lt_div (by linarith)];linarith
 have hq':1 < q':=by dsimp [q'];rw [one_lt_div (by linarith)];linarith
 have h1p':1/p' = 1 - 1/p:=by
  dsimp [p'];field_simp [hp0.ne',(by linarith:p - 1 ≠ 0)]
 have h1q':1/q' = 1 - 1/q:=by
  dsimp [q'];field_simp [hq0.ne',(by linarith:q - 1 ≠ 0)]
 have hs_pos:0 < 1/r+1/p':=by positivity
 let s:ℝ:=(1/r+1/p')⁻¹
 have hs_inv:1/s = 1/r+1/p':=by dsimp [s];rw [one_div,inv_inv]
 have hs_gt1:1 < s:=by
  dsimp [s];rw [one_lt_inv_iff₀];exact ⟨hs_pos,by linarith [show 0 < 1/q' by positivity]⟩
 have hsq':s.HolderConjugate q':=by
  rw [Real.holderConjugate_iff]
  refine ⟨hs_gt1,?_⟩
  rw [← one_div,← one_div];linarith
 have hrs_gt1:1 < r/s:=by
  rw [one_lt_div (by linarith)]
  have h1:1/r < 1/s:=by linarith [show 0 < 1/p' by positivity]
  rwa [one_div_lt_one_div hr0 (by linarith)] at h1
 have hrp'_conj:(r/s).HolderConjugate (p'/s):=by
  rw [Real.holderConjugate_iff]
  refine ⟨hrs_gt1,?_⟩
  rw [← one_div,← one_div]
  have h1:1/(r/s)+1/(p'/s) = s*(1/r+1/p'):=by
   field_simp [hr0.ne',(by linarith:0 < p').ne',(by linarith:0 < s).ne']
  rw [h1,← hs_inv];field_simp [(by linarith:0 < s).ne']
 have hk_exp:1 - q/r = q/p':=by
  have h1:1/q - 1/r = 1/p':=by linarith
  calc 1 - q/r = q*(1/q - 1/r):=by field_simp [hq0.ne']
   _ = q*(1/p'):=by rw [h1]
   _ = q/p':=by ring
 have hu_exp:1 - p/r = p/q':=by
  have h1:1/p - 1/r = 1/q':=by linarith
  calc 1 - p/r = p*(1/p - 1/r):=by field_simp [hp0.ne']
   _ = p*(1/q'):=by rw [h1]
   _ = p/q':=by ring
 have hpt:∀ x:R3,
   ∫⁻ y:R3, k (x - y)*u y ≤
    (∫⁻ y:R3, k (x - y)^q*u y^p)^(1/r) *
    (∫⁻ y:R3, k (x - y)^q)^(1/p') *
    (∫⁻ y:R3, u y^p)^(1/q'):=fun x => by
  have hk_sub:AEMeasurable (fun y:R3 => k (x - y)) volume :=
   hk.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hsplit:∀ y:R3, k (x - y)*u y =
    ((k (x - y)^(q/r)*u y^(p/r))*k (x - y)^(q/p'))*u y^(p/q'):=fun y => by
   have h1:k (x - y)^(q/r)*k (x - y)^(q/p') = k (x - y):=by
    rw [← h_27 (by positivity) (by positivity), ← hk_exp,
     add_sub_cancel, ENNReal.rpow_one]
   have h2:u y^(p/r)*u y^(p/q') = u y:=by
    rw [← h_27 (by positivity) (by positivity), ← hu_exp,
     add_sub_cancel, ENNReal.rpow_one]
   calc
    k (x - y)*u y = (k (x - y)^(q/r)*k (x - y)^(q/p'))*(u y^(p/r)*u y^(p/q')):=by
     rw [h1,h2]
    _ = ((k (x - y)^(q/r)*u y^(p/r))*k (x - y)^(q/p'))*u y^(p/q'):=by ring
  simp_rw [hsplit]
  have hstep1:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hsq'
   (((hk_sub.pow_const (q/r)).mul (hu.pow_const (p/r))).mul (hk_sub.pow_const (q/p')))
   (hu.pow_const (p/q'))
  simp only [Pi.mul_apply] at hstep1
  have hu_pow:(fun y:R3 => (u y^(p/q'))^q') = fun y => u y^p:=by
   ext y;rw [← ENNReal.rpow_mul,div_mul_cancel₀ _ (by linarith:q' ≠ 0)]
  rw [hu_pow] at hstep1
  have hstep2:(∫⁻ y:R3, ((k (x - y)^(q/r)*u y^(p/r))*k (x - y)^(q/p'))^s)^(1/s) ≤
    (∫⁻ y:R3, k (x - y)^q*u y^p)^(1/r)*(∫⁻ y:R3, k (x - y)^q)^(1/p'):=by
   have hpow_s:∀ y:R3, ((k (x - y)^(q/r)*u y^(p/r))*k (x - y)^(q/p'))^s =
     (k (x - y)^(q/r)*u y^(p/r))^s*(k (x - y)^(q/p'))^s:=fun y =>
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
   simp_rw [hpow_s]
   have h2:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrp'_conj
    (((hk_sub.pow_const (q/r)).mul (hu.pow_const (p/r))).pow_const s)
    ((hk_sub.pow_const (q/p')).pow_const s)
   simp only [Pi.mul_apply] at h2
   have ha1:(fun y:R3 => ((k (x - y)^(q/r)*u y^(p/r))^s)^(r/s)) =
     fun y => k (x - y)^q*u y^p:=by
    ext y
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (by linarith:s ≠ 0),
     ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
     div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hr0.ne']
   have ha2:(fun y:R3 => ((k (x - y)^(q/p'))^s)^(p'/s)) =
     fun y => k (x - y)^q:=by
    ext y
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (by linarith:s ≠ 0),
     ← ENNReal.rpow_mul, div_mul_cancel₀ _ (by linarith:p' ≠ 0)]
   rw [ha1,ha2] at h2
   calc
    (∫⁻ y:R3, (k (x - y)^(q/r)*u y^(p/r))^s*(k (x - y)^(q/p'))^s)^(1/s)
     ≤ ((∫⁻ y:R3, k (x - y)^q*u y^p)^(1/(r/s)) *
       (∫⁻ y:R3, k (x - y)^q)^(1/(p'/s)))^(1/s) :=
      ENNReal.rpow_le_rpow h2 (by positivity)
    _ = (∫⁻ y:R3, k (x - y)^q*u y^p)^(1/r)*(∫⁻ y:R3, k (x - y)^q)^(1/p'):=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
      congr 2 <;> field_simp [hr0.ne',(by linarith:0 < p').ne',(by linarith:0 < s).ne']
  exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 zero_le)
 have hk_trans:∀ x:R3, ∫⁻ y:R3, k (x - y)^q = ∫⁻ z:R3, k z^q:=fun x =>
  (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => k z^q)
 have hprod_m:AEMeasurable (Function.uncurry fun x y:R3 => k (x - y)^q*u y^p) (volume.prod volume) :=
  (((hk.comp_fst).comp_quasiMeasurePreserving h_23.quasiMeasurePreserving).pow_const q).mul
   (hu.comp_snd.pow_const p)
 have hker_int:∫⁻ x:R3, ∫⁻ y:R3, k (x - y)^q*u y^p =
   (∫⁻ z:R3, k z^q)*(∫⁻ y:R3, u y^p):=by
  rw [lintegral_lintegral_swap hprod_m]
  have hinner:∀ y:R3, ∫⁻ x:R3, k (x - y)^q*u y^p = (∫⁻ z:R3, k z^q)*u y^p:=fun y => by
   have hm_x:AEMeasurable (fun x:R3 => k (x - y)^q) volume :=
    (hk.comp_quasiMeasurePreserving (h_19 y).quasiMeasurePreserving).pow_const q
   rw [lintegral_mul_const'' _ hm_x]
   congr 1
   exact (h_19 y).lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding (fun z => k z^q)
  simp_rw [hinner]
  rw [lintegral_const_mul'' _ (hu.pow_const p)]
 have hpow_int:∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^r ≤
   (∫⁻ z:R3, k z^q)^(r/q)*(∫⁻ y:R3, u y^p)^(r/p):=by
  calc
   ∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^r
    ≤ ∫⁻ x:R3, ((∫⁻ y:R3, k (x - y)^q*u y^p)^(1/r) *
      ((∫⁻ z:R3, k z^q)^(1/p')*(∫⁻ y:R3, u y^p)^(1/q')))^r:=by
     refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le
     have:=hpt x;rw [hk_trans x,mul_assoc] at this;exact this
   _ = ∫⁻ x:R3, (∫⁻ y:R3, k (x - y)^q*u y^p) *
      (((∫⁻ z:R3, k z^q)^(r/p'))*((∫⁻ y:R3, u y^p)^(r/q'))):=by
     refine lintegral_congr fun x => ?_
     rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_eq_div, one_div_mul_eq_div]
   _ = (∫⁻ x:R3, ∫⁻ y:R3, k (x - y)^q*u y^p) *
      (((∫⁻ z:R3, k z^q)^(r/p'))*((∫⁻ y:R3, u y^p)^(r/q'))) :=
     lintegral_mul_const'' _ hprod_m.lintegral_prod_right'
   _ = (∫⁻ z:R3, k z^q)^(1+r/p')*(∫⁻ y:R3, u y^p)^(1+r/q'):=by
     rw [hker_int]
     have h1:(∫⁻ z:R3, k z^q)*(∫⁻ z:R3, k z^q)^(r/p') = (∫⁻ z:R3, k z^q)^(1+r/p'):=by
      conv_lhs => lhs;rw [← ENNReal.rpow_one (∫⁻ z:R3,k z^q)]
      rw [← h_27 zero_le_one (by positivity)]
     have h2:(∫⁻ y:R3, u y^p)*(∫⁻ y:R3, u y^p)^(r/q') = (∫⁻ y:R3, u y^p)^(1+r/q'):=by
      conv_lhs => lhs;rw [← ENNReal.rpow_one (∫⁻ y:R3,u y^p)]
      rw [← h_27 zero_le_one (by positivity)]
     calc
      ((∫⁻ z:R3, k z^q)*∫⁻ y:R3, u y^p) *
        ((∫⁻ z:R3, k z^q)^(r/p')*(∫⁻ y:R3, u y^p)^(r/q'))
       = ((∫⁻ z:R3, k z^q)*(∫⁻ z:R3, k z^q)^(r/p')) *
        ((∫⁻ y:R3, u y^p)*(∫⁻ y:R3, u y^p)^(r/q')):=by ring
      _ = _:=by rw [h1,h2]
   _ = (∫⁻ z:R3, k z^q)^(r/q)*(∫⁻ y:R3, u y^p)^(r/p):=by
     congr 2
     ·
      have:1/r+1/p' = 1/q:=by linarith
      calc 1+r/p' = r*(1/r+1/p'):=by field_simp [hr0.ne']
       _ = r*(1/q):=by rw [this]
       _ = r/q:=by ring
     ·
      have:1/r+1/q' = 1/p:=by linarith
      calc 1+r/q' = r*(1/r+1/q'):=by field_simp [hr0.ne']
       _ = r*(1/p):=by rw [this]
       _ = r/p:=by ring
 calc
  (∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^r)^(1/r)
   ≤ ((∫⁻ z:R3, k z^q)^(r/q)*(∫⁻ y:R3, u y^p)^(r/p))^(1/r) :=
    ENNReal.rpow_le_rpow hpow_int (by positivity)
  _ = (∫⁻ z:R3, k z^q)^(1/q)*(∫⁻ y:R3, u y^p)^(1/p):=by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
    congr 2 <;> field_simp [hr0.ne',hq0.ne',hp0.ne']
private lemma lintegral_convolution_L1_L2 {k u:R3 → ℝ≥0∞}
  (hk:AEMeasurable k volume) (hu:AEMeasurable u volume) :
  ∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^(2:ℝ) ≤
   (∫⁻ z:R3, k z)^(2:ℝ)*(∫⁻ y:R3, u y^(2:ℝ)):=by
 have hpt:∀ x:R3, (∫⁻ y:R3, k (x - y)*u y)^(2:ℝ) ≤
   (∫⁻ z:R3, k z)*(∫⁻ y:R3, k (x - y)*u y^(2:ℝ)):=fun x => by
  have hk_sub:AEMeasurable (fun y:R3 => k (x - y)) volume :=
   hk.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hsplit:∀ y:R3, k (x - y)*u y =
    k (x - y)^((1:ℝ)/2)*(k (x - y)^((1:ℝ)/2)*u y):=fun y => by
   rw [← mul_assoc,← h_27 (by norm_num) (by norm_num)]
   norm_num
  simp_rw [hsplit]
  have hcs:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
   (hk_sub.pow_const ((1:ℝ)/2)) ((hk_sub.pow_const ((1:ℝ)/2)).mul hu)
  simp only [Pi.mul_apply] at hcs
  have hsq1:(fun y:R3 => (k (x - y)^((1:ℝ)/2))^(2:ℝ)) = fun y => k (x - y):=by
   ext y;rw [← ENNReal.rpow_mul];norm_num
  have hsq2:(fun y:R3 => (k (x - y)^((1:ℝ)/2)*u y)^(2:ℝ)) =
    fun y => k (x - y)*u y^(2:ℝ):=by
   ext y;rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul];norm_num
  rw [hsq1,hsq2] at hcs
  have hk_tr:∫⁻ y:R3, k (x - y) = ∫⁻ z:R3, k z :=
   (Measure.measurePreserving_sub_left volume x).lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding k
  rw [hk_tr] at hcs
  calc
   (∫⁻ y:R3, k (x - y)^((1:ℝ)/2)*(k (x - y)^((1:ℝ)/2)*u y))^(2:ℝ)
    ≤ ((∫⁻ z:R3, k z)^(1/(2:ℝ))*(∫⁻ y:R3, k (x - y)*u y^(2:ℝ))^(1/(2:ℝ)))^(2:ℝ) :=
     ENNReal.rpow_le_rpow hcs (by norm_num)
   _ = (∫⁻ z:R3, k z)*(∫⁻ y:R3, k (x - y)*u y^(2:ℝ)):=by
     rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
     norm_num
 have hprod_m:AEMeasurable (Function.uncurry fun x y:R3 => k (x - y)*u y^(2:ℝ)) (volume.prod volume) :=
  ((hk.comp_fst).comp_quasiMeasurePreserving h_23.quasiMeasurePreserving).mul (hu.comp_snd.pow_const 2)
 calc
  ∫⁻ x:R3, (∫⁻ y:R3, k (x - y)*u y)^(2:ℝ)
   ≤ ∫⁻ x:R3, (∫⁻ z:R3, k z)*(∫⁻ y:R3, k (x - y)*u y^(2:ℝ)):=lintegral_mono hpt
  _ = (∫⁻ z:R3, k z)*∫⁻ x:R3, ∫⁻ y:R3, k (x - y)*u y^(2:ℝ) :=
    lintegral_const_mul'' _ hprod_m.lintegral_prod_right'
  _ = (∫⁻ z:R3, k z)*((∫⁻ z:R3, k z)*(∫⁻ y:R3, u y^(2:ℝ))):=by
    congr 1
    rw [lintegral_lintegral_swap hprod_m]
    have hinner:∀ y:R3, ∫⁻ x:R3, k (x - y)*u y^(2:ℝ) = (∫⁻ z:R3, k z)*u y^(2:ℝ):=fun y => by
     have hm_x:AEMeasurable (fun x:R3 => k (x - y)) volume :=
      hk.comp_quasiMeasurePreserving (h_19 y).quasiMeasurePreserving
     rw [lintegral_mul_const'' _ hm_x]
     congr 1
     exact (h_19 y).lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding k
    simp_rw [hinner]
    exact lintegral_const_mul'' _ (hu.pow_const 2)
  _ = (∫⁻ z:R3, k z)^(2:ℝ)*(∫⁻ y:R3, u y^(2:ℝ)):=by
    rw [← mul_assoc,ENNReal.rpow_two,sq]
private lemma h_54 {k u:R3 → ℂ} (hk:Integrable k volume) (hu:MemLp u 2 volume) :
  MemLp (fun x:R3 => ∫ y:R3, k (x - y)*u y) 2 volume:=by
 have hm_prod:AEStronglyMeasurable (fun p:R3 × R3 => k (p.1 - p.2)*u p.2) (volume.prod volume) :=
  ((hk.aestronglyMeasurable.comp_fst).comp_measurePreserving h_23).mul
   hu.aestronglyMeasurable.comp_snd
 have hm_conv:AEStronglyMeasurable (fun x:R3 => ∫ y:R3, k (x - y)*u y) volume :=
  hm_prod.integral_prod_right'
 refine ⟨hm_conv,?_⟩
 rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
 have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
 rw [h2]
 have hle:∫⁻ x:R3, ‖∫ y:R3, k (x - y)*u y‖ₑ^(2:ℝ) ≤
   (∫⁻ z:R3, ‖k z‖ₑ)^(2:ℝ)*∫⁻ y:R3, ‖u y‖ₑ^(2:ℝ):=by
  refine (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)).trans
   (lintegral_convolution_L1_L2 hk.aestronglyMeasurable.enorm hu.aestronglyMeasurable.enorm)
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun y => enorm_mul _ _
 have hk_fin:∫⁻ z:R3, ‖k z‖ₑ < ⊤:=hk.hasFiniteIntegral
 have hu_fin:∫⁻ y:R3, ‖u y‖ₑ^(2:ℝ) < ⊤:=by
  have hlt:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hu.2
  rwa [h2] at hlt
 exact hle.trans_lt (mul_lt_top (rpow_lt_top_of_nonneg (by norm_num) hk_fin.ne) hu_fin)
private lemma fourier_L2_eq_integral {v:R3 → ℂ} (hv1:Integrable v volume) (hv2:MemLp v 2 volume) :
  (h_0 (hv2.toLp v):R3 → ℂ) =ᵐ[volume]
   fun ξ => ∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • v x:=by
 let F:R3 → ℂ:=fun ξ => ∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • v x
 have hF_bd:∀ ξ:R3, ‖F ξ‖ ≤ ∫ x:R3, ‖v x‖:=fun ξ => by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only;rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
 have hF_cont:Continuous F:=by
  refine continuous_of_dominated (bound:=fun x => ‖v x‖) ?_ ?_ hv1.norm ?_
  ·
   intro ξ
   exact (Real.continuous_fourierChar.comp (Continuous.neg (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
    hv1.aestronglyMeasurable
  ·
   intro ξ;refine ae_of_all _ fun x => ?_
   rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
  ·
   refine ae_of_all _ fun x => ?_
   exact (Real.continuous_fourierChar.comp (Continuous.neg (continuous_const.inner continuous_id))).smul continuous_const
 let w:R3 → ℂ:=fun ξ => (h_0 (hv2.toLp v):R3 → ℂ) ξ - F ξ
 have hw_loc:∀ R:ℝ, 0 < R → MemLp ((ball (0:R3) R).indicator w) 2 volume:=fun R _ => by
  have h1:MemLp ((ball (0:R3) R).indicator (h_0 (hv2.toLp v):R3 → ℂ)) 2 volume :=
   (Lp.memLp _).indicator isOpen_ball.measurableSet
  have h2:MemLp ((ball (0:R3) R).indicator F) 2 volume:=by
   have hfin:volume (ball (0:R3) R) < ⊤:=MeasureTheory.measure_ball_lt_top
   have hconst:MemLp ((ball (0:R3) R).indicator (fun _:R3 => ((∫ x:R3, ‖v x‖:ℝ):ℂ))) 2 volume :=
    memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hfin.ne)
   refine hconst.mono (hF_cont.aestronglyMeasurable.indicator isOpen_ball.measurableSet) (ae_of_all _ fun ξ => ?_)
   by_cases hξ:ξ ∈ ball (0:R3) R
   ·
    rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_real,
     norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hF_bd ξ
   · simp [hξ]
  have hsub:(ball (0:R3) R).indicator w =
    (ball (0:R3) R).indicator (h_0 (hv2.toLp v):R3 → ℂ) -
    (ball (0:R3) R).indicator F:=by
   ext ξ;by_cases hξ:ξ ∈ ball (0:R3) R <;> simp [w,hξ]
  rw [hsub];exact h1.sub h2
 have hw_orth:∀ g:𝓢(R3, ℂ), ∫ ξ:R3, g ξ*w ξ = 0:=fun g => by
  have hi1:Integrable (fun ξ:R3 => g ξ*(h_0 (hv2.toLp v):R3 → ℂ) ξ) volume :=
   h_7 (g.memLp 2 volume) (Lp.memLp _)
  have hi2:Integrable (fun ξ:R3 => g ξ*F ξ) volume :=
   (g.integrable.norm.const_mul (∫ x:R3, ‖v x‖)).mono'
    (g.continuous.aestronglyMeasurable.mul hF_cont.aestronglyMeasurable)
    (ae_of_all _ fun ξ => by rw [norm_mul,mul_comm];exact mul_le_mul_of_nonneg_right (hF_bd ξ) (norm_nonneg _))
  have hsplit:(fun ξ => g ξ*w ξ) =
    fun ξ => g ξ*(h_0 (hv2.toLp v):R3 → ℂ) ξ - g ξ*F ξ:=by
   ext ξ;dsimp [w];ring
  rw [hsplit,integral_sub hi1 hi2]
  have hL:(∫ ξ:R3, g ξ*(h_0 (hv2.toLp v):R3 → ℂ) ξ) = ∫ x:R3, (𝓕 g) x*v x:=by
   have h1:(∫ ξ:R3, g ξ*(h_0 (hv2.toLp v):R3 → ℂ) ξ) =
     ((h_0 (hv2.toLp v):L2):𝓢'(R3, ℂ)) g:=by
    rw [Lp.toTemperedDistribution_apply];rfl
   rw [h1, h_21, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
   refine integral_congr_ae ?_
   filter_upwards [hv2.coeFn_toLp] with x hx
   rw [hx,smul_eq_mul]
  have hR:(∫ x:R3, (𝓕 g) x*v x) = ∫ ξ:R3, g ξ*F ξ:=by
   have hprod_int:Integrable (fun p:R3 × R3 => Real.fourierChar (-inner ℝ p.1 p.2) • (g p.2*v p.1))
     (volume.prod volume):=by
    have hdom:Integrable (fun p:R3 × R3 => ‖v p.1‖*‖g p.2‖) (volume.prod volume) :=
     hv1.norm.mul_prod g.integrable.norm
    have hmeas:AEStronglyMeasurable (fun p:R3 × R3 =>
      Real.fourierChar (-inner ℝ p.1 p.2) • (g p.2*v p.1)) (volume.prod volume) :=
     (Real.continuous_fourierChar.comp (Continuous.neg (continuous_fst.inner continuous_snd))).aestronglyMeasurable.smul
      ((g.continuous.comp continuous_snd).aestronglyMeasurable.mul hv1.aestronglyMeasurable.comp_fst)
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,norm_mul,mul_comm]
   have h1:(∫ x:R3, (𝓕 g) x*v x) =
     ∫ x:R3, ∫ ξ:R3, Real.fourierChar (-inner ℝ x ξ) • (g ξ*v x):=by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only;rw [SchwartzMap.fourier_coe,Real.fourier_eq,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,real_inner_comm];ring
   have h2:(∫ ξ:R3, g ξ*F ξ) =
     ∫ ξ:R3, ∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • (g ξ*v x):=by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [F];rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];ring
   rw [h1,h2,integral_integral_swap hprod_int]
  rw [hL,hR,sub_self]
 filter_upwards [h_41 hw_loc hw_orth] with ξ hξ
 exact sub_eq_zero.mp hξ
private lemma continuous_fourier_of_integrable {k:R3 → ℂ} (hk:Integrable k volume) :
  Continuous (𝓕 k):=by
 have heq:𝓕 k = fun ξ:R3 => ∫ z:R3, Real.fourierChar (-inner ℝ z ξ) • k z:=by
  ext ξ;exact Real.fourier_eq k ξ
 rw [heq]
 refine continuous_of_dominated (bound:=fun z => ‖k z‖) ?_ ?_ hk.norm ?_
 ·
  intro ξ
  exact (Real.continuous_fourierChar.comp (Continuous.neg (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
   hk.aestronglyMeasurable
 ·
  intro ξ;refine ae_of_all _ fun z => ?_
  rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
 ·
  refine ae_of_all _ fun z => ?_
  exact (Real.continuous_fourierChar.comp (Continuous.neg (continuous_const.inner continuous_id))).smul continuous_const
private lemma integral_mul_fourierCLM_eq {m:R3 → ℂ} (hm1:Integrable m volume) (hm2:MemLp m 2 volume) (v:L2) :
  ∫ ξ:R3, m ξ*(h_0 v:R3 → ℂ) ξ =
  ∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*(v:R3 → ℂ) y:=by
 have hfm2:MemLp (fun y:R3 => ∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ) 2 volume:=by
  have heq_f:(h_0 (hm2.toLp m):R3 → ℂ) =ᵐ[volume]
    fun y:R3 => ∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ:=by
   filter_upwards [fourier_L2_eq_integral hm1 hm2] with y hy
   rw [hy];refine integral_congr_ae (ae_of_all _ fun ξ => by dsimp only;rw [real_inner_comm])
  exact (Lp.memLp (h_0 (hm2.toLp m))).ae_eq heq_f
 let L1:L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
   {
    toFun:=fun u => ∫ ξ:R3, m ξ*(h_0 u:R3 → ℂ) ξ
    map_add':=fun v1 v2 => by
     rw [map_add h_0, ← integral_add (h_7 hm2 (Lp.memLp _))
      (h_7 hm2 (Lp.memLp _))]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_add (h_0 v1) (h_0 v2)] with ξ hξ
     rw [hξ,Pi.add_apply,mul_add]
    map_smul':=fun c v1 => by
     rw [map_smul h_0,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_smul c (h_0 v1)] with ξ hξ
     rw [hξ,Pi.smul_apply,smul_eq_mul];ring }
   ‖hm2.toLp m‖
   (fun u => by
    have h:=h_37 hm2 (Lp.memLp (h_0 u))
    simpa [Lp.toLp_coeFn,h_30] using h)
 let L2':L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
   {
    toFun:=fun u => ∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*(u:R3 → ℂ) y
    map_add':=fun v1 v2 => by
     rw [← integral_add (h_7 hfm2 (Lp.memLp _))
      (h_7 hfm2 (Lp.memLp _))]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_add v1 v2] with y hy
     rw [hy,Pi.add_apply,mul_add]
    map_smul':=fun c v1 => by
     rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_smul c v1] with y hy
     rw [hy,Pi.smul_apply,smul_eq_mul];ring }
   ‖hfm2.toLp _‖
   (fun u => by
    have h:=h_37 hfm2 (Lp.memLp u)
    simpa [Lp.toLp_coeFn] using h)
 change L1 v = L2' v
 refine DenseRange.induction_on (p:=fun u:L2 => L1 u = L2' u)
  (SchwartzMap.denseRange_toLpCLM (E:=R3) (F := ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top)
  v (isClosed_eq L1.continuous L2'.continuous) fun ζ => ?_
 change ∫ ξ:R3, m ξ*(h_0 (ζ.toLp 2):R3 → ℂ) ξ =
  ∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*((ζ.toLp 2:L2):R3 → ℂ) y
 have hFζ:(h_0 (ζ.toLp 2):R3 → ℂ) =ᵐ[volume] fun ξ => (𝓕 ζ:𝓢(R3, ℂ)) ξ:=by
  rw [h_21,SchwartzMap.toLp_fourier_eq]
  exact (𝓕 ζ:𝓢(R3, ℂ)).coeFn_toLp 2 volume
 have hLHS:(∫ ξ:R3, m ξ*(h_0 (ζ.toLp 2):R3 → ℂ) ξ) =
   ∫ ξ:R3, ∫ y:R3, Real.fourierChar (-inner ℝ y ξ) • (m ξ*ζ y):=by
  have h1:(∫ ξ:R3, m ξ*(h_0 (ζ.toLp 2):R3 → ℂ) ξ) =
    ∫ ξ:R3, m ξ*(𝓕 ζ:𝓢(R3, ℂ)) ξ:=by
   refine integral_congr_ae ?_
   filter_upwards [hFζ] with ξ hξ;rw [hξ]
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only;rw [SchwartzMap.fourier_coe,Real.fourier_eq,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];ring
 have hRHS:(∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*((ζ.toLp 2:L2):R3 → ℂ) y) =
   ∫ y:R3, ∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • (m ξ*ζ y):=by
  have h1:(∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*((ζ.toLp 2:L2):R3 → ℂ) y) =
    ∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*ζ y:=by
   refine integral_congr_ae ?_
   filter_upwards [ζ.coeFn_toLp 2 volume] with y hy;rw [hy]
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only;rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];ring
 have hprod_mζ:Integrable (fun p:R3 × R3 => Real.fourierChar (-inner ℝ p.2 p.1) • (m p.1*ζ p.2))
   (volume.prod volume):=by
  have hdom:Integrable (fun p:R3 × R3 => ‖m p.1‖*‖ζ p.2‖) (volume.prod volume) :=
   hm1.norm.mul_prod ζ.integrable.norm
  have hm':AEStronglyMeasurable (fun p:R3 × R3 =>
    Real.fourierChar (-inner ℝ p.2 p.1) • (m p.1*ζ p.2)) (volume.prod volume) :=
   (Real.continuous_fourierChar.comp (Continuous.neg (continuous_snd.inner continuous_fst))).aestronglyMeasurable.smul
    (hm1.aestronglyMeasurable.comp_fst.mul (ζ.continuous.comp continuous_snd).aestronglyMeasurable)
  refine hdom.mono' hm' (ae_of_all _ fun p => ?_)
  rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,norm_mul]
 rw [hLHS,hRHS,integral_integral_swap hprod_mζ]
private lemma h_58 {k u:R3 → ℂ} (hk:Integrable k volume) (hu:MemLp u 2 volume) :
  (h_0 ((h_54 hk hu).toLp (fun x => ∫ y:R3, k (x - y)*u y)):R3 → ℂ) =ᵐ[volume]
   fun ξ => 𝓕 k ξ*(h_0 (hu.toLp u):R3 → ℂ) ξ:=by
 let ku:R3 → ℂ:=fun x => ∫ y:R3, k (x - y)*u y
 have hku_mem:MemLp ku 2 volume:=h_54 hk hu
 have hFk_bd:∀ ξ:R3, ‖𝓕 k ξ‖ ≤ ∫ z:R3, ‖k z‖:=fun ξ => by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only;rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul]
 have hFk_cont:Continuous (𝓕 k):=continuous_fourier_of_integrable hk
 let rhs:R3 → ℂ:=fun ξ => 𝓕 k ξ*(h_0 (hu.toLp u):R3 → ℂ) ξ
 have hrhs_mem:MemLp rhs 2 volume :=
  h_25 (integral_nonneg fun _ => norm_nonneg _) hFk_cont.aestronglyMeasurable hFk_bd (Lp.memLp _)
 let w:R3 → ℂ:=fun ξ => (h_0 (hku_mem.toLp ku):R3 → ℂ) ξ - rhs ξ
 have hw_loc:∀ R:ℝ, 0 < R → MemLp ((ball (0:R3) R).indicator w) 2 volume:=fun R _ =>
  ((Lp.memLp (h_0 (hku_mem.toLp ku))).sub hrhs_mem).indicator isOpen_ball.measurableSet
 have hw_orth:∀ g:𝓢(R3, ℂ), ∫ ξ:R3, g ξ*w ξ = 0:=fun g => by
  have hi1:Integrable (fun ξ:R3 => g ξ*(h_0 (hku_mem.toLp ku):R3 → ℂ) ξ) volume :=
   h_7 (g.memLp 2 volume) (Lp.memLp _)
  have hi2:Integrable (fun ξ:R3 => g ξ*rhs ξ) volume :=
   h_7 (g.memLp 2 volume) hrhs_mem
  have hsplit:(fun ξ => g ξ*w ξ) =
    fun ξ => g ξ*(h_0 (hku_mem.toLp ku):R3 → ℂ) ξ - g ξ*rhs ξ:=by
   ext ξ;dsimp [w];ring
  rw [hsplit,integral_sub hi1 hi2]
  have hL:(∫ ξ:R3, g ξ*(h_0 (hku_mem.toLp ku):R3 → ℂ) ξ) =
    ∫ x:R3, (𝓕 g) x*ku x:=by
   have h1:(∫ ξ:R3, g ξ*(h_0 (hku_mem.toLp ku):R3 → ℂ) ξ) =
     ((h_0 (hku_mem.toLp ku):L2):𝓢'(R3, ℂ)) g:=by
    rw [Lp.toTemperedDistribution_apply];rfl
   rw [h1, h_21, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
   refine integral_congr_ae ?_
   filter_upwards [hku_mem.coeFn_toLp] with x hx
   rw [hx,smul_eq_mul]
  have hR:(∫ ξ:R3, g ξ*rhs ξ) = ∫ x:R3, (𝓕 g) x*ku x:=by
   have hFg_conv:∀ y:R3, ∫ z:R3, (𝓕 g) (z+y)*k z =
     ∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • (g ξ*𝓕 k ξ):=fun y => by
    have hp1:Integrable (fun p:R3 × R3 => Real.fourierChar (-inner ℝ (p.1+y) p.2) • (g p.2*k p.1))
      (volume.prod volume):=by
     have hdom:Integrable (fun p:R3 × R3 => ‖k p.1‖*‖g p.2‖) (volume.prod volume) :=
      hk.norm.mul_prod g.integrable.norm
     have hm:AEStronglyMeasurable (fun p:R3 × R3 =>
       Real.fourierChar (-inner ℝ (p.1+y) p.2) • (g p.2*k p.1)) (volume.prod volume):=by
      have hchar:Continuous (fun p:R3 × R3 => Real.fourierChar (-inner ℝ (p.1+y) p.2)) :=
       Real.continuous_fourierChar.comp (Continuous.neg ((continuous_fst.add continuous_const).inner continuous_snd))
      exact hchar.aestronglyMeasurable.smul ((g.continuous.comp continuous_snd).aestronglyMeasurable.mul
       hk.aestronglyMeasurable.comp_fst)
     refine hdom.mono' hm (ae_of_all _ fun p => ?_)
     rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,norm_mul,mul_comm]
    have h1:(∫ z:R3, (𝓕 g) (z+y)*k z) =
      ∫ z:R3, ∫ ξ:R3, Real.fourierChar (-inner ℝ (z+y) ξ) • (g ξ*k z):=by
     refine integral_congr_ae (ae_of_all _ fun z => ?_)
     dsimp only;rw [SchwartzMap.fourier_coe,Real.fourier_eq,← integral_mul_const]
     refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
     dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul,real_inner_comm];ring
    have h2:(∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • (g ξ*𝓕 k ξ)) =
      ∫ ξ:R3, ∫ z:R3, Real.fourierChar (-inner ℝ (z+y) ξ) • (g ξ*k z):=by
     refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
     dsimp only
     rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul,
      ← integral_const_mul (g ξ), ← integral_const_mul ((Real.fourierChar (-inner ℝ y ξ):ℂ))]
     refine integral_congr_ae (ae_of_all _ fun z => ?_)
     dsimp only
     have hadd:Real.fourierChar (-inner ℝ (z+y) ξ) =
       Real.fourierChar (-inner ℝ y ξ)*Real.fourierChar (-inner ℝ z ξ):=by
      rw [inner_add_left,neg_add,AddChar.map_add_eq_mul,mul_comm]
     rw [hadd, Circle.smul_def, Circle.smul_def, Circle.coe_mul,
      smul_eq_mul, smul_eq_mul];ring
    rw [h1,h2,integral_integral_swap hp1]
   have hprod_xy:Integrable (fun p:R3 × R3 => (𝓕 g) p.1*(k (p.1 - p.2)*u p.2)) (volume.prod volume):=by
    have hmp:=h_23
    have h1:Integrable (fun q:R3 × R3 => ‖(𝓕 g) (q.1+q.2)‖*(‖k q.1‖*‖u q.2‖)) (volume.prod volume):=by
     have hL2_shift:∀ z:R3, ∫ y:R3, ‖(𝓕 g) (z+y)‖*‖u y‖ ≤ ‖(𝓕 g).toLp 2‖*‖hu.toLp u‖:=fun z => by
      have hsh:MemLp (fun y:R3 => (‖(𝓕 g) (z+y)‖:ℂ)) 2 volume:=by
       have hbase:MemLp (fun y:R3 => (𝓕 g) (z+y)) 2 volume :=
        ((𝓕 g).memLp 2 volume).comp_measurePreserving (measurePreserving_add_left volume z)
       exact hbase.mono (continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable.norm)
        (ae_of_all _ fun y => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
      have hu_n:MemLp (fun y:R3 => (‖u y‖:ℂ)) 2 volume :=
       hu.mono (continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable.norm)
        (ae_of_all _ fun y => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
      have hcs:=h_37 hsh hu_n
      have hint_real:Integrable (fun y:R3 => ‖(𝓕 g) (z+y)‖*‖u y‖) volume :=
       (h_7 (((𝓕 g).memLp 2 volume).comp_measurePreserving
        (measurePreserving_add_left volume z)) hu).norm.congr (ae_of_all _ fun y => norm_mul _ _)
      have heq_int:‖∫ y:R3, (‖(𝓕 g) (z+y)‖:ℂ)*(‖u y‖:ℂ)‖ =
        ∫ y:R3, ‖(𝓕 g) (z+y)‖*‖u y‖:=by
       have hfun:(fun y:R3 => (‖(𝓕 g) (z+y)‖:ℂ)*(‖u y‖:ℂ)) =
         fun y:R3 => Complex.ofRealCLM (‖(𝓕 g) (z+y)‖*‖u y‖):=by ext y;simp
       rw [hfun,ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real]
       simp [norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [heq_int] at hcs
      have hn1:‖hsh.toLp (fun y => (‖(𝓕 g) (z+y)‖:ℂ))‖ = ‖(𝓕 g).toLp 2‖:=by
       have hFg_norm:‖(𝓕 g).toLp 2 volume‖ = sqrt (∫ x:R3, ‖(𝓕 g) x‖^2):=by
        have h0:=h_8 (Lp.memLp ((𝓕 g).toLp 2 volume))
        rw [Lp.toLp_coeFn] at h0
        rw [h0];congr 1
        refine integral_congr_ae ?_
        filter_upwards [(𝓕 g).coeFn_toLp 2 volume] with x hx;rw [hx]
       rw [h_8,hFg_norm]
       congr 1
       have hcomp:=(measurePreserving_add_left volume z).integral_comp
        (MeasurableEquiv.addLeft z).measurableEmbedding (fun x:R3 => ‖(𝓕 g) x‖^2)
       rw [← hcomp]
       refine integral_congr_ae (ae_of_all _ fun y => ?_)
       dsimp only;rw [norm_real,norm_of_nonneg (norm_nonneg _)]
      have hn2:‖hu_n.toLp (fun y => (‖u y‖:ℂ))‖ = ‖hu.toLp u‖:=by
       rw [h_8,h_8]
       congr 1;refine integral_congr_ae (ae_of_all _ fun y => ?_)
       dsimp only;rw [norm_real,norm_of_nonneg (norm_nonneg _)]
      rwa [hn1,hn2] at hcs
     have hm1:AEStronglyMeasurable (fun q:R3 × R3 => ‖(𝓕 g) (q.1+q.2)‖*(‖k q.1‖*‖u q.2‖)) (volume.prod volume) :=
      (((𝓕 g).continuous.comp (continuous_fst.add continuous_snd)).norm.aestronglyMeasurable).mul
       (hk.norm.aestronglyMeasurable.comp_fst.mul hu.aestronglyMeasurable.norm.comp_snd)
     rw [integrable_prod_iff hm1]
     refine ⟨ae_of_all _ fun z => ?_,?_⟩
     ·
      have hint_real:Integrable (fun y:R3 => ‖(𝓕 g) (z+y)‖*‖u y‖) volume :=
       (h_7 (((𝓕 g).memLp 2 volume).comp_measurePreserving
        (measurePreserving_add_left volume z)) hu).norm.congr (ae_of_all _ fun y => norm_mul _ _)
      exact (hint_real.const_mul ‖k z‖).congr (ae_of_all _ fun y => by ring)
     ·
      refine (hk.norm.const_mul (‖(𝓕 g).toLp 2‖*‖hu.toLp u‖)).mono'
       (hm1.norm.integral_prod_right') (ae_of_all _ fun z => ?_)
      rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hclean:(∫ x:R3, ‖‖(𝓕 g) (z+x)‖*(‖k z‖*‖u x‖)‖) =
        ‖k z‖*∫ y:R3, ‖(𝓕 g) (z+y)‖*‖u y‖:=by
       rw [← integral_const_mul]
       refine integral_congr_ae (ae_of_all _ fun y => ?_)
       dsimp only;rw [norm_of_nonneg (by positivity)];ring
      dsimp only
      rw [hclean,mul_comm]
      exact mul_le_mul_of_nonneg_right (hL2_shift z) (norm_nonneg _)
    have hcomp_int:Integrable (fun p:R3 × R3 => ‖(𝓕 g) p.1‖*(‖k (p.1 - p.2)‖*‖u p.2‖)) (volume.prod volume):=by
     have h:=(hmp.integrable_comp_emb measurableEquiv_sub_prod.measurableEmbedding).mpr h1
     refine h.congr (ae_of_all _ fun p => ?_)
     dsimp only [Function.comp_apply];rw [sub_add_cancel]
    refine hcomp_int.mono'
     (((𝓕 g).continuous.comp continuous_fst).aestronglyMeasurable.mul
      (((hk.aestronglyMeasurable.comp_fst).comp_measurePreserving hmp).mul hu.aestronglyMeasurable.comp_snd))
     (ae_of_all _ fun p => by rw [norm_mul,norm_mul])
   have hku_swap:(∫ x:R3, (𝓕 g) x*ku x) = ∫ y:R3, (∫ z:R3, (𝓕 g) (z+y)*k z)*u y:=by
    have h1:(∫ x:R3, (𝓕 g) x*ku x) = ∫ x:R3, ∫ y:R3, (𝓕 g) x*(k (x - y)*u y):=by
     refine integral_congr_ae (ae_of_all _ fun x => ?_)
     dsimp only [ku];rw [← integral_const_mul]
    rw [h1,integral_integral_swap hprod_xy]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only;rw [← integral_mul_const]
    have htr:=(measurePreserving_add_right volume y).integral_comp
     (MeasurableEquiv.addRight y).measurableEmbedding (fun x:R3 => (𝓕 g) x*(k (x - y)*u y))
    rw [← htr]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only;rw [add_sub_cancel_right];ring
   rw [hku_swap]
   simp_rw [hFg_conv]
   let m:R3 → ℂ:=fun ξ => g ξ*𝓕 k ξ
   have hm1:Integrable m volume :=
    (g.integrable.norm.const_mul (∫ z:R3, ‖k z‖)).mono'
     (g.continuous.aestronglyMeasurable.mul hFk_cont.aestronglyMeasurable)
     (ae_of_all _ fun ξ => by rw [norm_mul,mul_comm];exact mul_le_mul_of_nonneg_right (hFk_bd ξ) (norm_nonneg _))
   have hm2:MemLp m 2 volume :=
    (h_25 (integral_nonneg fun _ => norm_nonneg _) hFk_cont.aestronglyMeasurable hFk_bd (g.memLp 2 volume)).ae_eq
     (ae_of_all _ fun ξ => mul_comm _ _)
   have hu_eq:=integral_mul_fourierCLM_eq hm1 hm2 (hu.toLp u)
   have h1:(∫ ξ:R3, g ξ*rhs ξ) = ∫ ξ:R3, m ξ*(h_0 (hu.toLp u):R3 → ℂ) ξ:=by
    refine integral_congr_ae (ae_of_all _ fun ξ => by dsimp [rhs,m];ring)
   have h2:(∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*(hu.toLp u:R3 → ℂ) y) =
     ∫ y:R3, (∫ ξ:R3, Real.fourierChar (-inner ℝ y ξ) • m ξ)*u y:=by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with y hy;rw [hy]
   rw [h1,hu_eq,h2]
  rw [hL,hR,sub_self]
 filter_upwards [h_41 hw_loc hw_orth] with ξ hξ
 exact sub_eq_zero.mp hξ
private noncomputable def heatK (t:ℝ) (x:R3):ℝ :=
 (4*Real.pi*t)^(-(3:ℝ)/2)*exp (-‖x‖^2/(4*t))
private lemma heatK_pos {t:ℝ} (ht:0 < t) (x:R3):0 < heatK t x:=by
 dsimp [heatK];positivity
private lemma h_2 {t:ℝ} (ht:0 < t) (x:R3):0 ≤ heatK t x :=
 (heatK_pos ht x).le
private lemma h_6 {t:ℝ}:Continuous (heatK t):=by
 unfold heatK;fun_prop
private lemma h_40:Measurable (fun p:ℝ × R3 => heatK p.1 p.2):=by
 unfold heatK;fun_prop
private lemma h_62 {x:R3} {s:Set ℝ} (hs:∀ t ∈ s, t ≠ 0) :
  ContinuousOn (fun t:ℝ => heatK t x) s:=by
 unfold heatK
 refine ContinuousOn.mul ?_ ?_
 ·
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
  have:=hs t ht;positivity
 ·
  refine continuous_exp.comp_continuousOn ?_
  refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
  have:=hs t ht;positivity
private lemma heatK_neg (t:ℝ) (x:R3):heatK t (-x) = heatK t x:=by
 simp [heatK]
private lemma h_28 {a:ℝ} (ha:0 < a) :
  Integrable (fun x:R3 => exp (-a*‖x‖^2)) volume:=by
 have h1:Integrable (fun x:Fin 3 → ℝ => exp (-a*∑ i:Fin 3, (x i)^2)) volume:=by
  have hprod:(fun x:Fin 3 → ℝ => exp (-a*∑ i:Fin 3, (x i)^2)) =
    fun x => ∏ i:Fin 3, exp (-a*(x i)^2):=by
   ext x;rw [Finset.mul_sum,Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod (f:=fun _ x => exp (-a*x^2)) fun _ =>
   integrable_exp_neg_mul_sq ha
 have hcomp:=(PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding |>.mpr h1
 refine hcomp.congr (ae_of_all _ fun x => ?_)
 dsimp only [Function.comp_apply]
 congr 2
 rw [EuclideanSpace.norm_sq_eq]
 refine Finset.sum_congr rfl fun i _ => by rw [norm_eq_abs,sq_abs]
private lemma h_5 {t:ℝ} (ht:0 < t):Integrable (heatK t) volume:=by
 have h1:=(h_28 (a:=(4*t)⁻¹) (by positivity)).const_mul
  ((4*Real.pi*t)^(-(3:ℝ)/2))
 refine h1.congr (ae_of_all _ fun x => ?_)
 dsimp [heatK];congr 2;ring
private lemma h_43 {t:ℝ} (ht:0 < t) (ξ:R3) :
  𝓕 (fun x:R3 => (heatK t x:ℂ)) ξ = ((exp (-4*Real.pi^2*t*‖ξ‖^2):ℝ):ℂ):=by
 let b:ℂ:=(((4*t)⁻¹:ℝ):ℂ)
 have hb:0 < b.re:=by dsimp [b];positivity
 have hg:=fourier_gaussian_innerProductSpace (V:=R3) hb ξ
 have hfin:Module.finrank ℝ R3 = 3:=finrank_euclideanSpace_fin
 rw [hfin] at hg
 have hfun:(fun x:R3 => (heatK t x:ℂ)) =
   fun x => (((4*Real.pi*t)^(-(3:ℝ)/2):ℝ):ℂ)*Complex.exp (-b*(‖x‖:ℂ)^2):=by
  ext x;dsimp [heatK,b]
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2;push_cast;ring
 have hF_const:𝓕 (fun x:R3 => (heatK t x:ℂ)) ξ =
   (((4*Real.pi*t)^(-(3:ℝ)/2):ℝ):ℂ) *
    𝓕 (fun v:R3 => Complex.exp (-b*(‖v‖:ℂ)^2)) ξ:=by
  rw [hfun,Real.fourier_eq,Real.fourier_eq,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only;rw [Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];ring
 rw [hF_const,hg]
 have hpi_b:(↑Real.pi/b)^((3:ℕ)/2:ℂ) = (((4*Real.pi*t)^((3:ℝ)/2):ℝ):ℂ):=by
  have hdiv:(↑Real.pi/b) = ((4*Real.pi*t:ℝ):ℂ):=by
   dsimp [b];push_cast;field_simp [ht.ne']
  have h32:((3:ℕ)/2:ℂ) = (((3:ℝ)/2:ℝ):ℂ):=by norm_num
  rw [hdiv,h32,← Complex.ofReal_cpow (by positivity:0 ≤ 4*Real.pi*t)]
 have hcancel:(((4*Real.pi*t)^(-(3:ℝ)/2):ℝ):ℂ) *
   (((4*Real.pi*t)^((3:ℝ)/2):ℝ):ℂ) = 1:=by
  rw [← Complex.ofReal_mul,← rpow_add (by positivity)]
  norm_num
 rw [hpi_b,← mul_assoc,hcancel,one_mul,Complex.ofReal_exp]
 congr 1;dsimp [b];push_cast;field_simp [ht.ne']
private lemma h_29 {t:ℝ} (ht:0 < t):∫ x:R3, heatK t x = 1:=by
 have h:=h_43 ht 0
 rw [Real.fourier_eq] at h
 have hL:(∫ x:R3, Real.fourierChar (-inner ℝ x (0:R3)) • (heatK t x:ℂ)) =
   ((∫ x:R3, heatK t x:ℝ):ℂ):=by
  have h1:(fun x:R3 => Real.fourierChar (-inner ℝ x (0:R3)) • (heatK t x:ℂ)) =
    fun x => Complex.ofRealCLM (heatK t x):=by
   ext x;simp
  rw [h1,ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM (h_5 ht)]
  rfl
 rw [hL] at h
 have hR:exp (-4*Real.pi^2*t*‖(0:R3)‖^2) = 1:=by simp
 rw [hR] at h
 exact Complex.ofReal_injective h
private lemma integral_heatK_rpow {t p:ℝ} (ht:0 < t) (hp:0 < p) :
  ∫ x:R3, (heatK t x)^p = p^(-(3:ℝ)/2)*(4*Real.pi*t)^(-(3:ℝ)/2*(p - 1)):=by
 have hfun:(fun x:R3 => (heatK t x)^p) =
   fun x => (p^(-(3:ℝ)/2)*(4*Real.pi*t)^(-(3:ℝ)/2*(p - 1)))*heatK (t/p) x:=by
  ext x;dsimp [heatK]
  rw [mul_rpow (by positivity) (exp_pos _).le, ← rpow_mul (by positivity),
   ← Real.exp_mul]
  have hexp:(-‖x‖^2/(4*t))*p = -‖x‖^2/(4*(t/p)):=by
   field_simp [ht.ne',hp.ne']
  rw [hexp,← mul_assoc]
  congr 1
  have h4tp:4*Real.pi*(t/p) = (4*Real.pi*t)*p⁻¹:=by field_simp [hp.ne']
  conv_rhs => rw [h4tp];rhs;rw [mul_rpow (by positivity) (by positivity),Real.inv_rpow hp.le,← rpow_neg hp.le]
  have hmul:(4*Real.pi*t)^(-(3:ℝ)/2*(p - 1))*(4*Real.pi*t)^(-(3:ℝ)/2) =
    (4*Real.pi*t)^(-(3:ℝ)/2*p):=by
   rw [← rpow_add (by positivity)];congr 1;ring
  have hpcan:p^(-(3:ℝ)/2)*p^(-(-(3:ℝ)/2)) = 1:=by
   rw [← rpow_add hp];norm_num
  calc
   (4*Real.pi*t)^(-(3:ℝ)/2*p)
    = (4*Real.pi*t)^(-(3:ℝ)/2*(p - 1))*(4*Real.pi*t)^(-(3:ℝ)/2):=hmul.symm
   _ = 1*((4*Real.pi*t)^(-(3:ℝ)/2*(p - 1))*(4*Real.pi*t)^(-(3:ℝ)/2)):=(one_mul _).symm
   _ = p^(-(3:ℝ)/2)*p^(-(-(3:ℝ)/2)) *
     ((4*Real.pi*t)^(-(3:ℝ)/2*(p - 1))*(4*Real.pi*t)^(-(3:ℝ)/2)):=by rw [hpcan]
   _ = p^(-(3:ℝ)/2)*(4*Real.pi*t)^(-(3:ℝ)/2*(p - 1)) *
     ((4*Real.pi*t)^(-(3:ℝ)/2)*p^(-(-(3:ℝ)/2))):=by ring
 rw [hfun,integral_const_mul,h_29 (div_pos ht hp),mul_one]
private lemma h_60 {a:ℝ} (ha:0 < a) :
  ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*(1 - exp (-a*t))) =
   ofReal (2*sqrt Real.pi*sqrt a):=by
 have hftc:∀ t:ℝ, 0 < t →
   ofReal (t^(-(3:ℝ)/2)*(1 - exp (-a*t))) =
    ∫⁻ s in Ioo (0:ℝ) a, ofReal (t^(-(1:ℝ)/2)*exp (-(s*t))):=fun t ht => by
  have h1:∫ s in (0:ℝ)..a, t*exp (-(s*t)) = 1 - exp (-a*t):=by
   have hderiv:∀ s ∈ Set.uIcc (0:ℝ) a,
     HasDerivAt (fun u:ℝ => -exp (-(u*t))) (t*exp (-(s*t))) s:=fun s _ => by
    have h2:HasDerivAt (fun u:ℝ => -(u*t)) (-t) s:=by
     simpa using ((hasDerivAt_id s).mul_const t).fun_neg
    have h3:=(Real.hasDerivAt_exp _).comp s h2
    simpa [mul_comm] using h3.fun_neg
   have hcont:ContinuousOn (fun u:ℝ => t*exp (-(u*t))) (Set.uIcc 0 a):=by fun_prop
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
   simp only [zero_mul,neg_zero,Real.exp_zero,sub_neg_eq_add]
   ring
  have hint_s:IntegrableOn (fun s:ℝ => t^(-(1:ℝ)/2)*exp (-(s*t))) (Ioo 0 a) volume :=
   (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun _ => by positivity)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha.le]
  have hpow:t^(-(1:ℝ)/2) = t^(-(3:ℝ)/2)*t:=by
   conv_rhs => rhs;rw [← rpow_one t]
   rw [← rpow_add ht];norm_num
  simp_rw [hpow,mul_assoc]
  rw [intervalIntegral.integral_const_mul,h1]
 rw [setLIntegral_congr_fun measurableSet_Ioi hftc]
 have hmeas:AEMeasurable (Function.uncurry fun t s:ℝ =>
   ofReal (t^(-(1:ℝ)/2)*exp (-(s*t))))
   ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) a))):=by
  have hc:Measurable (fun p:ℝ × ℝ => ofReal (p.1^(-(1:ℝ)/2)*exp (-(p.2*p.1)))) :=
   ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).mul
    (measurable_exp.comp (measurable_snd.mul measurable_fst).neg))
  exact hc.aemeasurable
 rw [lintegral_lintegral_swap hmeas]
 have hinner:∀ s ∈ Ioo (0:ℝ) a,
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(1:ℝ)/2)*exp (-(s*t))) =
    ofReal (sqrt Real.pi*s^(-(1:ℝ)/2)):=fun s hs => by
  have hgam:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(1:ℝ)/2) (r:=s) (by norm_num) hs.1
  have hint_t:IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-(s*t))) (Ioi 0) volume:=by
   have h1:IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-(s*t))) (Ioc 0 1) volume:=by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r:=(1:ℝ)/2 - 1) (by norm_num) (a:=0) (b:=1)).1).mono'
     (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le)]
    have hexp:exp (-(s*t)) ≤ 1:=exp_le_one_iff.mpr (by nlinarith [hs.1,ht.1])
    simpa using mul_le_mul_of_nonneg_left hexp (rpow_nonneg ht.1.le _)
   have h2:IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-(s*t))) (Ioi 1) volume:=by
    have hexp_int:IntegrableOn (fun t:ℝ => exp (-s*t)) (Ioi 1) volume :=
     (integrableOn_exp_mul_Ioi (by linarith [hs.1]:-s < 0) 1)
    refine hexp_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1:(1:ℝ) ≤ t:=ht.le
    rw [norm_of_nonneg (by positivity)]
    have hpow_le:t^((1:ℝ)/2 - 1) ≤ 1:=by
     rw [show (1:ℝ)/2 - 1 = -((1:ℝ)/2) by ring,rpow_neg (by positivity)]
     exact inv_le_one_of_one_le₀ (one_le_rpow ht1 (by norm_num))
    have heq:-(s*t) = -s*t:=by ring
    rw [heq];simpa using mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le
   have hunion:Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1:=by
    ext t;simp only [mem_Ioi,mem_union,mem_Ioc];constructor
    · intro h;by_cases h1:t ≤ 1;exact Or.inl ⟨h,h1⟩;exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨h,_⟩ | h);exact h;linarith
   rw [hunion];exact h1.union h2
  have hpow_eq:(-(1:ℝ)/2) = (1:ℝ)/2 - 1:=by ring
  rw [hpow_eq, ← ofReal_integral_eq_lintegral_ofReal hint_t
   (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le),
   hgam, Real.Gamma_one_half_eq]
  congr 1
  rw [one_div,Real.inv_rpow hs.1.le,← rpow_neg hs.1.le]
  ring
 rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
 have hint_s:IntegrableOn (fun s:ℝ => sqrt Real.pi*s^(-(1:ℝ)/2)) (Ioo 0 a) volume:=by
  have h1:=(intervalIntegral.intervalIntegrable_rpow' (r := -(1:ℝ)/2) (by norm_num) (a:=0) (b:=a)).1
  exact (h1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
 rw [← ofReal_integral_eq_lintegral_ofReal hint_s
  (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg hs.1.le _))]
 congr 1
 rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
  intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
 rw [zero_rpow (by norm_num),sub_zero]
 have hhalf:-(1:ℝ)/2+1 = 1/2:=by ring
 rw [hhalf,← sqrt_eq_rpow]
 ring
private noncomputable def h_49 (f:L2):ℝ≥0∞ :=
 ∫⁻ ξ:R3, ofReal (sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2)
private noncomputable def h_56 (f:L2):ℝ≥0∞ :=
 (∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2)) +
  ofReal (4*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)
private lemma h_16 (f:L2):MemHHalf f ↔ h_49 f < ⊤:=by
 have hm:AEStronglyMeasurable (fun ξ:R3 =>
   sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2) volume :=
  (by fun_prop:Continuous fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).aestronglyMeasurable.mul
   ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2)
 constructor
 ·
  intro hf
  rw [MemHHalf,← h_21] at hf
  have hfin:=hf.hasFiniteIntegral
  refine (le_of_eq ?_).trans_lt hfin
  refine lintegral_congr fun ξ => ?_
  rw [← ofReal_norm,norm_of_nonneg (by positivity)]
 ·
  intro hlt
  rw [MemHHalf,← h_21]
  refine ⟨hm,?_⟩
  rw [HasFiniteIntegral]
  have heq:(fun ξ:R3 => ‖sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2‖ₑ) =
    fun ξ => ofReal (sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2):=by
   ext ξ;rw [← ofReal_norm,norm_of_nonneg (by positivity)]
  rwa [heq]
private lemma h_20 {f:L2} (hf:MemHHalf f) :
  hHalfEnergy f = (h_49 f).toReal:=by
 rw [MemHHalf,← h_21] at hf
 dsimp [hHalfEnergy,h_49]
 rw [← h_21, ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => by positivity),
  toReal_ofReal (integral_nonneg fun _ => by positivity)]
private lemma heatK_dirichlet_slice (f:L2) {t:ℝ} (ht:0 < t) :
  ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) =
   ofReal (2*∫ ξ:R3, (1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2):=by
 let kC:R3 → ℂ:=fun x => (heatK t x:ℂ)
 have hkC_int:Integrable kC volume:=(h_5 ht).ofReal
 have hconv_mem:MemLp (fun x:R3 => ∫ y:R3, kC (x - y)*(f:R3 → ℂ) y) 2 volume :=
  h_54 hkC_int (Lp.memLp f)
 let Gf:L2:=hconv_mem.toLp (fun x => ∫ y:R3, kC (x - y)*(f:R3 → ℂ) y)
 have hFGf:(h_0 Gf:R3 → ℂ) =ᵐ[volume]
   fun ξ => ((exp (-4*Real.pi^2*t*‖ξ‖^2):ℝ):ℂ)*(h_0 f:R3 → ℂ) ξ:=by
  have h1:=h_58 hkC_int (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h1
  filter_upwards [h1] with ξ hξ
  rw [hξ,h_43 ht ξ]
 have hinner_eq:(@inner ℂ L2 _ f Gf).re =
   ∫ ξ:R3, exp (-4*Real.pi^2*t*‖ξ‖^2)*‖(h_0 f:R3 → ℂ) ξ‖^2:=by
  have hpl:=(Lp.inner_fourier_eq f Gf).symm
  rw [← h_21,← h_21] at hpl
  rw [hpl,L2.inner_def]
  have hint:Integrable (fun ξ:R3 => inner ℂ ((h_0 f:R3 → ℂ) ξ) ((h_0 Gf:R3 → ℂ) ξ)) volume :=
   L2.integrable_inner (h_0 f) (h_0 Gf)
  rw [← reCLM_apply,← reCLM.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [hFGf] with ξ hξ
  have heq:(((exp (-4*Real.pi^2*t*‖ξ‖^2):ℝ):ℂ)*(h_0 f:R3 → ℂ) ξ) *
    starRingEnd ℂ ((h_0 f:R3 → ℂ) ξ) =
    ((exp (-4*Real.pi^2*t*‖ξ‖^2)*‖(h_0 f:R3 → ℂ) ξ‖^2:ℝ):ℂ):=by
   rw [mul_assoc,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul]
  rw [hξ,reCLM_apply,RCLike.inner_apply,heq,ofReal_re]
 have hprod_x:Integrable (fun p:R3 × R3 => heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1‖^2) (volume.prod volume):=by
  have h1:Integrable (fun q:R3 × R3 => ‖(f:R3 → ℂ) q.1‖^2*heatK t q.2) (volume.prod volume) :=
   (h_1 (Lp.memLp f)).mul_prod (h_5 ht)
  have hcomp:=(measurePreserving_fst_sub_prod.integrable_comp_emb
   measurableEquiv_fst_sub_prod.measurableEmbedding).mpr h1
  exact hcomp.congr (ae_of_all _ fun p => by dsimp only [Function.comp_apply];ring)
 have hprod_y:Integrable (fun p:R3 × R3 => heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2) (volume.prod volume):=by
  have h1:Integrable (fun q:R3 × R3 => heatK t q.1*‖(f:R3 → ℂ) q.2‖^2) (volume.prod volume) :=
   (h_5 ht).mul_prod (h_1 (Lp.memLp f))
  exact (h_23.integrable_comp_emb
   measurableEquiv_sub_prod.measurableEmbedding).mpr h1
 have hprod_cross:Integrable (fun p:R3 × R3 =>
   (heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)) (volume.prod volume):=by
  have hdom:Integrable (fun p:R3 × R3 =>
    (1/2:ℝ)*(heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1‖^2 +
     heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2)) (volume.prod volume) :=
   (hprod_x.add hprod_y).const_mul _
  have hm:AEStronglyMeasurable (fun p:R3 × R3 =>
    (heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)) (volume.prod volume) :=
   (continuous_ofReal.comp (h_6.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
    ((continuous_conj.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable).comp_fst.mul
     (Lp.memLp f).aestronglyMeasurable.comp_snd)
  refine hdom.mono' hm (ae_of_all _ fun p => ?_)
  rw [norm_mul,norm_mul,norm_real,norm_of_nonneg (h_2 ht _),RCLike.norm_conj]
  have hk_nn:=h_2 ht (p.1 - p.2)
  nlinarith [sq_nonneg (‖(f:R3 → ℂ) p.1‖ - ‖(f:R3 → ℂ) p.2‖)]
 have hprod_diff:Integrable (fun p:R3 × R3 => heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)
   (volume.prod volume):=by
  have hdom:=(hprod_x.add hprod_y).const_mul 2
  have hm:AEStronglyMeasurable (fun p:R3 × R3 => heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)
    (volume.prod volume) :=
   (h_6.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
    (((Lp.memLp f).aestronglyMeasurable.comp_fst.sub (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2)
  refine hdom.mono' hm (ae_of_all _ fun p => ?_)
  dsimp only [Pi.add_apply]
  rw [norm_of_nonneg (mul_nonneg (h_2 ht _) (sq_nonneg _))]
  have h1:‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖ ≤ ‖(f:R3 → ℂ) p.1‖+‖(f:R3 → ℂ) p.2‖:=norm_sub_le _ _
  have h2:‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2 ≤ 2*(‖(f:R3 → ℂ) p.1‖^2+‖(f:R3 → ℂ) p.2‖^2):=by
   nlinarith [sq_nonneg (‖(f:R3 → ℂ) p.1‖ - ‖(f:R3 → ℂ) p.2‖),norm_nonneg ((f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2)]
  have hk_nn:=h_2 ht (p.1 - p.2)
  nlinarith
 have hL_eq:∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) =
   ofReal (∫ p:R3 × R3, heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2 ∂(volume.prod volume)):=by
  rw [ofReal_integral_eq_lintegral_ofReal hprod_diff (ae_of_all _ fun p => mul_nonneg (h_2 ht _) (sq_nonneg _)),
   lintegral_prod (f:=fun p:R3 × R3 => ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2))
    (ENNReal.measurable_ofReal.comp_aemeasurable hprod_diff.aestronglyMeasurable.aemeasurable)]
 rw [hL_eq]
 congr 1
 have hexpand:∀ p:R3 × R3,
   heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2 =
    (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1‖^2 +
    heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2) -
    2*((heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)).re:=fun p => by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
   Complex.normSq_sub]
  simp [normSq_apply,mul_re];ring
 have hxy_int:Integrable (fun p:R3 × R3 => heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1‖^2 +
   heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2) (volume.prod volume):=hprod_x.add hprod_y
 have hcr_int:Integrable (fun p:R3 × R3 =>
   2*((heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)).re) (volume.prod volume) :=
  hprod_cross.re.const_mul 2
 simp_rw [hexpand]
 rw [integral_sub hxy_int hcr_int,integral_add hprod_x hprod_y,integral_const_mul]
 have hIx:∫ p:R3 × R3, heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1‖^2 ∂(volume.prod volume) = ‖f‖^2:=by
  rw [integral_prod _ hprod_x,h_24]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only;rw [integral_mul_const]
  have htr:=(Measure.measurePreserving_sub_left volume x).integral_comp
   (MeasurableEquiv.subLeft x).measurableEmbedding (heatK t)
  rw [htr,h_29 ht,one_mul]
 have hIy:∫ p:R3 × R3, heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2 ∂(volume.prod volume) = ‖f‖^2:=by
  rw [integral_prod_symm _ hprod_y,h_24]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only;rw [integral_mul_const]
  have htr:=(h_19 y).integral_comp
   (MeasurableEquiv.subRight y).measurableEmbedding (heatK t)
  rw [htr,h_29 ht,one_mul]
 have hIcross:∫ p:R3 × R3, ((heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)).re
   ∂(volume.prod volume) = (@inner ℂ L2 _ f Gf).re:=by
  calc
   ∫ p:R3 × R3, ((heatK t (p.1 - p.2):ℂ)*(starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2)).re
     ∂(volume.prod volume)
    = reCLM (∫ p:R3 × R3, (heatK t (p.1 - p.2):ℂ) *
      (starRingEnd ℂ ((f:R3 → ℂ) p.1)*(f:R3 → ℂ) p.2) ∂(volume.prod volume)) :=
     reCLM.integral_comp_comm hprod_cross
   _ = reCLM (@inner ℂ L2 _ f Gf):=by
     congr 1
     rw [integral_prod _ hprod_cross,L2.inner_def]
     refine integral_congr_ae ?_
     filter_upwards [hconv_mem.coeFn_toLp] with x hx
     rw [hx,RCLike.inner_apply,← integral_mul_const]
     refine integral_congr_ae (ae_of_all _ fun y => ?_)
     dsimp only [kC];ring
   _ = (@inner ℂ L2 _ f Gf).re:=rfl
 rw [hIx,hIy,hIcross,hinner_eq]
 have hpl_norm:‖f‖^2 = ∫ ξ:R3, ‖(h_0 f:R3 → ℂ) ξ‖^2:=by
  rw [← h_30 f,h_24]
 rw [hpl_norm]
 have hi1:Integrable (fun ξ:R3 => ‖(h_0 f:R3 → ℂ) ξ‖^2) volume :=
  h_1 (Lp.memLp _)
 have hi2:Integrable (fun ξ:R3 => exp (-4*Real.pi^2*t*‖ξ‖^2)*‖(h_0 f:R3 → ℂ) ξ‖^2) volume:=by
  refine hi1.mono' ((by fun_prop:Continuous fun ξ:R3 => exp (-4*Real.pi^2*t*‖ξ‖^2)).aestronglyMeasurable.mul
   hi1.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_of_nonneg (by positivity)]
  have hle:exp (-4*Real.pi^2*t*‖ξ‖^2) ≤ 1:=by
   have h0:0 ≤ 4*Real.pi^2*t*‖ξ‖^2:=by positivity
   exact exp_le_one_iff.mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_right hle (sq_nonneg _)
 have hsub:(∫ ξ:R3, (1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2) =
   (∫ ξ:R3, ‖(h_0 f:R3 → ℂ) ξ‖^2) -
   ∫ ξ:R3, exp (-4*Real.pi^2*t*‖ξ‖^2)*‖(h_0 f:R3 → ℂ) ξ‖^2:=by
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
 rw [hsub];ring
private lemma h_32 (f:L2):h_49 f = h_56 f:=by
 have hnorm_enn:∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2) =
   ∫⁻ ξ:R3, ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2):=by
  rw [← ofReal_integral_eq_lintegral_ofReal (h_1 (Lp.memLp f))
    (ae_of_all _ fun _ => sq_nonneg _),
   ← ofReal_integral_eq_lintegral_ofReal (h_1 (Lp.memLp (h_0 f)))
    (ae_of_all _ fun _ => sq_nonneg _),
   ← h_24, ← h_24, h_30]
 have h1_id:(1:ℝ≥0∞) = ofReal (2*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))):=by
  have h:=h_60 (a:=1) zero_lt_one
  simp only [neg_one_mul,Real.sqrt_one,mul_one] at h
  rw [h,← ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ofReal_one]
 have hterm1:∫⁻ ξ:R3, ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2) =
   ofReal (2*sqrt Real.pi)⁻¹ *
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))) *
     ∫⁻ ξ:R3, ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2):=by
  conv_lhs => rw [← one_mul (∫⁻ ξ:R3,ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2)),h1_id,mul_assoc]
  congr 1
  rw [lintegral_mul_const _ (by fun_prop)]
 have hterm2:ofReal (4*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) =
   ofReal (2*sqrt Real.pi)⁻¹ *
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ ξ:R3, ofReal ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2):=by
  have hcongr:∀ t ∈ Ioi (0:ℝ),
    ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) =
    ofReal 2*(ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ ξ:R3, ofReal ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2)):=by
   intro t ht
   have ht0:0 < t:=ht
   rw [heatK_dirichlet_slice f ht0]
   have hi:Integrable (fun ξ:R3 => (1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2) volume:=by
    refine (h_1 (Lp.memLp (h_0 f))).mono'
     (((continuous_const.sub (by fun_prop)).aestronglyMeasurable).mul
      ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun ξ => ?_)
    have h0:0 ≤ 4*Real.pi^2*t*‖ξ‖^2:=by positivity
    have hle1:0 ≤ 1 - exp (-4*Real.pi^2*t*‖ξ‖^2) :=
     sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have hle2:1 - exp (-4*Real.pi^2*t*‖ξ‖^2) ≤ 1:=by linarith [exp_pos (-4*Real.pi^2*t*‖ξ‖^2)]
    rw [norm_of_nonneg (mul_nonneg hle1 (sq_nonneg _))]
    simpa using mul_le_mul_of_nonneg_right hle2 (sq_nonneg _)
   conv_lhs => rhs;rw [ofReal_mul (by norm_num)]
   rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ξ => mul_nonneg
     (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      have h0:0 ≤ 4*Real.pi^2*t*‖ξ‖^2:=by positivity
      linarith))) (sq_nonneg _))]
   ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul'' _ (by
   have hm1:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))) (volume.restrict (Ioi 0)) :=
    (by fun_prop:Measurable fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))).aemeasurable
   have hm2:AEMeasurable (Function.uncurry fun t:ℝ => fun ξ:R3 =>
     ofReal ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2))
     ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
    (((by fun_prop:Measurable fun p:ℝ × R3 => 1 - exp (-4*Real.pi^2*p.1*‖p.2‖^2)).aemeasurable).mul
     (((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable.comp_snd)).ennreal_ofReal
   exact hm1.mul hm2.lintegral_prod_right')]
  rw [← mul_assoc,← ofReal_mul (by positivity)]
  congr 2;field_simp [Real.sqrt_pos.mpr pi_pos |>.ne'];ring
 have hm_a:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))) *
   ∫⁻ ξ:R3, ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2)) (volume.restrict (Ioi 0)) :=
  ((by fun_prop:Measurable fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t)))).aemeasurable).mul_const _
 have hcomb:h_56 f = ofReal (2*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ∫⁻ ξ:R3,
    ofReal (t^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖ξ‖^2+1)*t)) *
     ‖(h_0 f:R3 → ℂ) ξ‖^2):=by
  dsimp [h_56]
  rw [hnorm_enn,hterm1,hterm2,← mul_add,← lintegral_add_left' hm_a]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0:0 < t:=ht
  have hpull1:ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))) *
    ∫⁻ ξ:R3, ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2) =
    ∫⁻ ξ:R3, ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))*‖(h_0 f:R3 → ℂ) ξ‖^2):=by
   have hm1:AEMeasurable (fun ξ:R3 => ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2)) volume :=
    ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
   rw [← lintegral_const_mul'' _ hm1]
   refine lintegral_congr fun ξ => ?_
   rw [← ofReal_mul (mul_nonneg (rpow_nonneg ht0.le _) (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))]
  have hpull2:ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ ξ:R3, ofReal ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2) =
    ∫⁻ ξ:R3, ofReal (t^(-(3:ℝ)/2)*exp (-t) *
     ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2)):=by
   have hm2:AEMeasurable (fun ξ:R3 => ofReal ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2)) volume :=
    (((by fun_prop:Measurable fun ξ:R3 => 1 - exp (-4*Real.pi^2*t*‖ξ‖^2)).aemeasurable).mul
     ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable).ennreal_ofReal
   rw [← lintegral_const_mul'' _ hm2]
   refine lintegral_congr fun ξ => ?_
   rw [← ofReal_mul (by positivity)]
  have hm_ξ1:AEMeasurable (fun ξ:R3 => ofReal (t^(-(3:ℝ)/2)*(1 - exp (-t))*‖(h_0 f:R3 → ℂ) ξ‖^2)) volume :=
   (aemeasurable_const.mul ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable).ennreal_ofReal
  rw [hpull1,hpull2,← lintegral_add_left' hm_ξ1]
  refine lintegral_congr fun ξ => ?_
  have h0:0 ≤ 4*Real.pi^2*t*‖ξ‖^2:=by positivity
  have hnn1:0 ≤ t^(-(3:ℝ)/2)*(1 - exp (-t))*‖(h_0 f:R3 → ℂ) ξ‖^2 :=
   mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))) (sq_nonneg _)
  have hnn2:0 ≤ t^(-(3:ℝ)/2)*exp (-t) *
    ((1 - exp (-4*Real.pi^2*t*‖ξ‖^2))*‖(h_0 f:R3 → ℂ) ξ‖^2) :=
   mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (sq_nonneg _))
  rw [← ofReal_add hnn1 hnn2]
  congr 1
  have hexp_mul:exp (-t)*exp (-4*Real.pi^2*t*‖ξ‖^2) =
    exp (-(4*Real.pi^2*‖ξ‖^2+1)*t):=by
   rw [← exp_add];congr 1;ring
  rw [← hexp_mul];ring
 rw [hcomb]
 have hm_prod:AEMeasurable (Function.uncurry fun t:ℝ => fun ξ:R3 =>
   ofReal (t^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖ξ‖^2+1)*t)) *
    ‖(h_0 f:R3 → ℂ) ξ‖^2)) ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
  (((by fun_prop:Measurable fun p:ℝ × R3 =>
   p.1^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖p.2‖^2+1)*p.1))).aemeasurable).mul
   (((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable.comp_snd)).ennreal_ofReal
 rw [lintegral_lintegral_swap hm_prod]
 have hinner_ξ:∀ ξ:R3,
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖ξ‖^2+1)*t)) *
    ‖(h_0 f:R3 → ℂ) ξ‖^2) =
   ofReal (2*sqrt Real.pi) *
    ofReal (sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2):=fun ξ => by
  have hsplit:∀ t ∈ Ioi (0:ℝ),
    ofReal (t^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖ξ‖^2+1)*t)) *
     ‖(h_0 f:R3 → ℂ) ξ‖^2) =
    ofReal (t^(-(3:ℝ)/2)*(1 - exp (-(4*Real.pi^2*‖ξ‖^2+1)*t))) *
     ofReal (‖(h_0 f:R3 → ℂ) ξ‖^2):=fun t ht => by
   have ht0:0 < t:=ht
   have h0:0 ≤ (4*Real.pi^2*‖ξ‖^2+1)*t:=by positivity
   exact ofReal_mul (mul_nonneg (rpow_nonneg ht0.le _)
    (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))
  rw [setLIntegral_congr_fun measurableSet_Ioi hsplit, lintegral_mul_const _ (by fun_prop),
   h_60 (a:=4*Real.pi^2*‖ξ‖^2+1) (by positivity),
   ← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]
  congr 1;ring
 simp_rw [hinner_ξ]
 have hm_final:AEMeasurable (fun ξ:R3 =>
   ofReal (sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 f:R3 → ℂ) ξ‖^2)) volume :=
  (((by fun_prop:Measurable fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).aemeasurable).mul
   ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2).aemeasurable).ennreal_ofReal
 rw [lintegral_const_mul'' _ hm_final,
  ← mul_assoc, ← ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
  ofReal_one, one_mul]
 rfl
private lemma ennreal_const_mul_liminf {c:ℝ≥0∞} (hc:c ≠ ⊤) (u:ℕ → ℝ≥0∞) :
  c*liminf u atTop = liminf (fun n => c*u n) atTop:=by
 rw [Filter.liminf_eq_iSup_iInf_of_nat,Filter.liminf_eq_iSup_iInf_of_nat,ENNReal.mul_iSup]
 refine iSup_congr fun n => ?_
 by_cases h0:c = 0
 ·
  subst h0
  simp only [zero_mul]
  exact le_antisymm (le_iInf fun _ => le_iInf fun _ => le_rfl) (iInf_le_of_le n (iInf_le _ le_rfl))
 ·
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i => le_iInf fun hi => mul_le_mul_of_nonneg_left (biInf_le u hi) zero_le
  ·
   rw [mul_comm c,← ENNReal.div_le_iff h0 hc]
   refine le_iInf fun i => le_iInf fun hi => ?_
   rw [ENNReal.div_le_iff h0 hc,mul_comm]
   exact biInf_le (fun j => c*u j) hi
private lemma ennreal_liminf_add_le (u v:ℕ → ℝ≥0∞) :
  liminf u atTop+liminf v atTop ≤ liminf (fun n => u n+v n) atTop:=by
 rw [Filter.liminf_eq_iSup_iInf_of_nat,Filter.liminf_eq_iSup_iInf_of_nat,Filter.liminf_eq_iSup_iInf_of_nat]
 have hmono_u:Monotone (fun n:ℕ => ⨅ i ≥ n, u i):=fun a b hab =>
  biInf_mono fun i hi => le_trans hab hi
 have hmono_v:Monotone (fun n:ℕ => ⨅ i ≥ n, v i):=fun a b hab =>
  biInf_mono fun i hi => le_trans hab hi
 rw [ENNReal.iSup_add_iSup_of_monotone hmono_u hmono_v]
 refine iSup_mono fun n => le_iInf fun i => le_iInf fun hi => add_le_add ?_ ?_
 · exact biInf_le u hi
 · exact biInf_le v hi
private lemma hHalfEnn_abs_le (f:L2) :
  h_49 (((Lp.memLp f).mono (continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable.norm)
   (ae_of_all _ fun x => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])).toLp
    (fun x => (‖(f:R3 → ℂ) x‖:ℂ))) ≤ h_49 f:=by
 let hmem:=(Lp.memLp f).mono (continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable.norm)
  (ae_of_all _ fun x => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
 let g:L2:=hmem.toLp (fun x => (‖(f:R3 → ℂ) x‖:ℂ))
 rw [h_32,h_32]
 dsimp [h_56]
 refine add_le_add ?_ (mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht =>
  mul_le_mul_of_nonneg_left ?_ zero_le)) zero_le)
 ·
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx,norm_real,norm_of_nonneg (norm_nonneg _)]
 ·
  have hpair:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
    ofReal (heatK t (p.1 - p.2)*‖(g:R3 → ℂ) p.1 - (g:R3 → ℂ) p.2‖^2) ≤
    ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2):=by
   filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae hmem.coeFn_toLp] with p h1 h2
   rw [h1,h2]
   refine ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (h_2 ht _))
   rw [← Complex.ofReal_sub,norm_real,norm_eq_abs]
   exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have hprod_ae:=Measure.ae_ae_of_ae_prod hpair
  refine lintegral_mono_ae ?_
  filter_upwards [hprod_ae] with x hx
  exact lintegral_mono_ae hx
private lemma h_61 {fn:ℕ → L2} {f:L2}
  (hlim:∀ᵐ x ∂volume, Tendsto (fun n => (fn n:R3 → ℂ) x) atTop (𝓝 ((f:R3 → ℂ) x))) :
  h_49 f ≤ liminf (fun n => h_49 (fn n)) atTop:=by
 simp_rw [h_32]
 dsimp [h_56]
 have h1:∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2) ≤
   liminf (fun n => ∫⁻ x:R3, ofReal (‖(fn n:R3 → ℂ) x‖^2)) atTop:=by
  have hpt:∀ᵐ x ∂volume, ofReal (‖(f:R3 → ℂ) x‖^2) =
    liminf (fun n => ofReal (‖(fn n:R3 → ℂ) x‖^2)) atTop:=by
   filter_upwards [hlim] with x hx
   exact ((ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).continuousAt.tendsto.comp hx).liminf_eq.symm
  rw [lintegral_congr_ae hpt]
  exact lintegral_liminf_le' fun n =>
   ((Lp.memLp (fn n)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
 have h2:∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) ≤
   liminf (fun n => ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2)) atTop:=by
  have hprod_lim:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
    Tendsto (fun n => ‖(fn n:R3 → ℂ) p.1 - (fn n:R3 → ℂ) p.2‖^2) atTop
     (𝓝 (‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)):=by
   filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlim,
    Measure.quasiMeasurePreserving_snd.ae hlim] with p h1 h2
   exact (continuous_norm.pow 2).continuousAt.tendsto.comp (h1.sub h2)
  have hinner_fatou:∀ t:ℝ, 0 < t →
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) ≤
    liminf (fun n => ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2)) atTop:=by
   intro t _
   have hm_n:∀ n:ℕ, AEMeasurable (fun p:R3 × R3 =>
     ofReal (heatK t (p.1 - p.2)*‖(fn n:R3 → ℂ) p.1 - (fn n:R3 → ℂ) p.2‖^2)) (volume.prod volume):=fun n =>
    ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
     ((((Lp.memLp (fn n)).aestronglyMeasurable.comp_fst.sub
      (Lp.memLp (fn n)).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal
   have hm_f:AEMeasurable (fun p:R3 × R3 =>
     ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)) (volume.prod volume) :=
    ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
     ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
      (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal
   conv_rhs => arg 1;ext n;rw [← lintegral_prod _ (hm_n n)]
   rw [← lintegral_prod _ hm_f]
   have hpt:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
     ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2) =
     liminf (fun n => ofReal (heatK t (p.1 - p.2)*‖(fn n:R3 → ℂ) p.1 - (fn n:R3 → ℂ) p.2‖^2)) atTop:=by
    filter_upwards [hprod_lim] with p hp
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hp)).liminf_eq.symm
   rw [lintegral_congr_ae hpt]
   exact lintegral_liminf_le' hm_n
  have hstep1:∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) ≤
    ∫⁻ t in Ioi (0:ℝ), liminf (fun n => ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2)) atTop:=by
   refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => ?_)
   rw [← ennreal_const_mul_liminf ENNReal.ofReal_ne_top]
   exact mul_le_mul_of_nonneg_left (hinner_fatou t ht) zero_le
  refine hstep1.trans (lintegral_liminf_le' fun n => ?_)
  have hm_t:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))) (volume.restrict (Ioi 0)) :=
   (by fun_prop:Measurable fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))).aemeasurable
  have hm_slice:AEMeasurable (fun t:ℝ =>
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2))
    (volume.restrict (Ioi 0)):=by
   have hm_hk:Measurable (fun q:ℝ × (R3 × R3) => heatK q.1 (q.2.1 - q.2.2)) :=
    h_40.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
   have hm3:AEMeasurable (Function.uncurry fun t:ℝ => fun p:R3 × R3 =>
     ofReal (heatK t (p.1 - p.2)*‖(fn n:R3 → ℂ) p.1 - (fn n:R3 → ℂ) p.2‖^2))
     ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod volume)) :=
    (hm_hk.aemeasurable.mul
     ((((Lp.memLp (fn n)).aestronglyMeasurable.comp_fst.sub
      (Lp.memLp (fn n)).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable.comp_snd)).ennreal_ofReal
   have heq:(fun t:ℝ => ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2)) =
     fun t => ∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - p.2)*‖(fn n:R3 → ℂ) p.1 - (fn n:R3 → ℂ) p.2‖^2) ∂(volume.prod volume):=by
    ext t
    exact (lintegral_prod _ (((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
      ((((Lp.memLp (fn n)).aestronglyMeasurable.comp_fst.sub
       (Lp.memLp (fn n)).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal)).symm
   rw [heq];exact hm3.lintegral_prod_right'
  exact hm_t.mul hm_slice
 have h2':ofReal (4*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2) ≤
   liminf (fun n => ofReal (4*sqrt Real.pi)⁻¹ *
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(fn n:R3 → ℂ) x - (fn n:R3 → ℂ) y‖^2)) atTop:=by
  rw [← ennreal_const_mul_liminf ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left h2 zero_le
 exact (add_le_add h1 h2').trans (ennreal_liminf_add_le _ _)
private noncomputable def h_4 (α:ℝ) (x:R3):ℝ :=
 (Gamma (α/2))⁻¹*∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-t)*heatK t x
private lemma h_18 {α:ℝ} (hα:0 < α) (x:R3):0 ≤ h_4 α x:=by
 dsimp [h_4]
 refine mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hα)).le)
  (setIntegral_nonneg measurableSet_Ioi fun t ht => by
   exact mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (h_2 ht x))
private lemma h_13 {a:ℝ} (ha:0 < a) :
  IntegrableOn (fun t:ℝ => t^(a - 1)*exp (-t)) (Ioi 0) volume:=by
 have h1:IntegrableOn (fun t:ℝ => t^(a - 1)*exp (-t)) (Ioc 0 1) volume:=by
  have hrpow:=(intervalIntegral.intervalIntegrable_rpow' (r:=a - 1) (by linarith) (a:=0) (b:=1)).1
  refine hrpow.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le)]
  have hexp:exp (-t) ≤ 1:=exp_le_one_iff.mpr (by linarith [ht.1])
  simpa using mul_le_mul_of_nonneg_left hexp (rpow_nonneg ht.1.le _)
 have h2:IntegrableOn (fun t:ℝ => t^(a - 1)*exp (-t)) (Ioi 1) volume:=by
  let k:ℕ:=Nat.ceil a
  have hk:a - 1 ≤ (k:ℝ):=by have:=Nat.le_ceil a;dsimp [k];linarith
  have hdom:IntegrableOn (fun t:ℝ => (2^k*(k.factorial:ℝ))*exp (-(1/2:ℝ)*t)) (Ioi 1) volume :=
   (integrableOn_exp_mul_Ioi (by norm_num:-(1/2:ℝ) < 0) 1).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0 < t:=lt_trans zero_lt_one ht
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)]
  have hpow:t^(a - 1) ≤ t^k:=by
   rw [← rpow_natCast];exact rpow_le_rpow_of_exponent_le ht.le hk
  have hexp_k:(t/2)^k/(k.factorial:ℝ) ≤ exp (t/2) :=
   Real.pow_div_factorial_le_exp (t/2) (by positivity) k
  have htk:t^k ≤ (2^k*(k.factorial:ℝ))*exp (t/2):=by
   rw [div_pow,div_le_iff₀ (by positivity)] at hexp_k
   have h2k:(2:ℝ)^k > 0:=by positivity
   calc
    t^k = t^k/2^k*2^k:=by field_simp [h2k.ne']
    _ ≤ exp (t/2)*(k.factorial:ℝ)*2^k :=
     mul_le_mul_of_nonneg_right hexp_k (by positivity)
    _ = (2^k*(k.factorial:ℝ))*exp (t/2):=by ring
  have hexp_split:exp (t/2)*exp (-t) = exp (-(1/2:ℝ)*t):=by
   rw [← exp_add];congr 1;ring
  calc
   t^(a - 1)*exp (-t) ≤ t^k*exp (-t):=mul_le_mul_of_nonneg_right hpow (exp_pos _).le
   _ ≤ (2^k*(k.factorial:ℝ))*exp (t/2)*exp (-t) :=
     mul_le_mul_of_nonneg_right htk (exp_pos _).le
   _ = (2^k*(k.factorial:ℝ))*exp (-(1/2:ℝ)*t):=by rw [mul_assoc,hexp_split]
 have hunion:Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1:=by
  ext t;simp only [mem_Ioi,mem_union,mem_Ioc];constructor
  · intro h;by_cases h1':t ≤ 1;exact Or.inl ⟨h,h1'⟩;exact Or.inr (lt_of_not_ge h1')
  · rintro (⟨h,_⟩ | h);exact h;linarith
 rw [hunion];exact h1.union h2
private lemma h_35 {α:ℝ} (hα:0 < α) {x:R3} (hx:x ≠ 0) :
  IntegrableOn (fun t:ℝ => t^(α/2 - 1)*exp (-t)*heatK t x) (Ioi 0) volume:=by
 have hx_pos:0 < ‖x‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hx)
 have h1:IntegrableOn (fun t:ℝ => t^(α/2 - 1)*exp (-t)*heatK t x) (Ioc 0 1) volume:=by
  let m:ℕ:=Nat.ceil (5/2 - α/2)+1
  have hm_ge:5/2 - α/2 ≤ (m:ℝ):=by
   have:=Nat.le_ceil (5/2 - α/2);dsimp [m];push_cast;linarith
  let M:ℝ:=(4*Real.pi)^(-(3:ℝ)/2)*((m.factorial:ℝ)*(4/‖x‖^2)^m)
  refine (integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=M)).mono'
   ((((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.1.ne').mul
    (continuous_exp.comp continuous_neg).continuousOn).mul
    (h_62 fun t ht => ht.1.ne')).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le) (h_2 ht.1 x))]
  dsimp [heatK,M]
  rw [mul_rpow (by positivity) ht.1.le]
  have hexp1:exp (-t) ≤ 1:=exp_le_one_iff.mpr (by linarith [ht.1])
  have hpow_comb:t^(α/2 - 1)*t^(-(3:ℝ)/2) = t^(α/2 - 5/2):=by
   rw [← rpow_add ht.1];congr 1;ring
  have hpow_le:t^(α/2 - 5/2) ≤ t^(-(m:ℝ)) :=
   Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  have ht0:0 < t:=ht.1
  let s:ℝ:=‖x‖^2/(4*t)
  have hs_pos:0 < s:=by dsimp [s];positivity
  have hfac:=Real.pow_div_factorial_le_exp s hs_pos.le m
  have htm_exp:t^(-(m:ℝ))*exp (-‖x‖^2/(4*t)) ≤ (m.factorial:ℝ)*(4/‖x‖^2)^m:=by
   have h1':s^m*exp (-s) ≤ (m.factorial:ℝ):=by
    rw [exp_neg,mul_inv_le_iff₀ (exp_pos s),mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hfac
   have h2':t^(-(m:ℝ)) = s^m*(4/‖x‖^2)^m:=by
    rw [rpow_neg ht.1.le,rpow_natCast,← inv_pow,← mul_pow]
    congr 1;dsimp [s];field_simp [ht.1.ne',hx_pos.ne']
   have hneg_s:-‖x‖^2/(4*t) = -s:=by dsimp [s];ring
   rw [h2',hneg_s,mul_assoc,mul_comm ((4/‖x‖^2)^m),← mul_assoc]
   exact mul_le_mul_of_nonneg_right h1' (by positivity)
  calc
   t^(α/2 - 1)*exp (-t)*((4*Real.pi)^(-(3:ℝ)/2)*t^(-(3:ℝ)/2)*exp (-‖x‖^2/(4*t)))
    = (4*Real.pi)^(-(3:ℝ)/2)*exp (-t)*((t^(α/2 - 1)*t^(-(3:ℝ)/2))*exp (-‖x‖^2/(4*t))):=by ring
   _ ≤ (4*Real.pi)^(-(3:ℝ)/2)*1*(t^(-(m:ℝ))*exp (-‖x‖^2/(4*t))):=by
     rw [hpow_comb]
     refine mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      (mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le)
      (mul_nonneg (rpow_nonneg ht.1.le _) (exp_pos _).le) (by positivity)
   _ ≤ (4*Real.pi)^(-(3:ℝ)/2)*((m.factorial:ℝ)*(4/‖x‖^2)^m):=by
     rw [mul_one];exact mul_le_mul_of_nonneg_left htm_exp (by positivity)
 have h2:IntegrableOn (fun t:ℝ => t^(α/2 - 1)*exp (-t)*heatK t x) (Ioi 1) volume:=by
  have hdom:IntegrableOn (fun t:ℝ => (4*Real.pi)^(-(3:ℝ)/2)*(t^(α/2 - 1)*exp (-t))) (Ioi 1) volume :=
   ((h_13 (half_pos hα)).mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul _
  refine hdom.mono'
   ((((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').mul
    (continuous_exp.comp continuous_neg).continuousOn).mul
    (h_62 fun t ht => (lt_trans zero_lt_one ht).ne')).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0 < t:=lt_trans zero_lt_one ht
  rw [norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) (h_2 ht0 x))]
  dsimp [heatK]
  rw [mul_rpow (by positivity) ht0.le]
  have h1':t^(-(3:ℝ)/2) ≤ 1:=by
   rw [show -(3:ℝ)/2 = -((3:ℝ)/2) by ring,rpow_neg ht0.le]
   exact inv_le_one_of_one_le₀ (one_le_rpow ht.le (by norm_num))
  have h2':exp (-‖x‖^2/(4*t)) ≤ 1:=by
   have h0:0 ≤ ‖x‖^2/(4*t):=by positivity
   exact exp_le_one_iff.mpr (by rw [neg_div];linarith)
  have h3':t^(-(3:ℝ)/2)*exp (-‖x‖^2/(4*t)) ≤ 1:=by nlinarith [exp_pos (-‖x‖^2/(4*t))]
  have hnn:0 ≤ t^(α/2 - 1)*exp (-t)*(4*Real.pi)^(-(3:ℝ)/2):=by positivity
  calc
   t^(α/2 - 1)*exp (-t)*((4*Real.pi)^(-(3:ℝ)/2)*t^(-(3:ℝ)/2)*exp (-‖x‖^2/(4*t)))
    = (t^(α/2 - 1)*exp (-t)*(4*Real.pi)^(-(3:ℝ)/2))*(t^(-(3:ℝ)/2)*exp (-‖x‖^2/(4*t))):=by ring
   _ ≤ (t^(α/2 - 1)*exp (-t)*(4*Real.pi)^(-(3:ℝ)/2))*1:=mul_le_mul_of_nonneg_left h3' hnn
   _ = (4*Real.pi)^(-(3:ℝ)/2)*(t^(α/2 - 1)*exp (-t)):=by ring
 have hunion:Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1:=by
  ext t;simp only [mem_Ioi,mem_union,mem_Ioc];constructor
  · intro h;by_cases h1':t ≤ 1;exact Or.inl ⟨h,h1'⟩;exact Or.inr (lt_of_not_ge h1')
  · rintro (⟨h,_⟩ | h);exact h;linarith
 rw [hunion];exact h1.union h2
private lemma besselK_pos_of_ne_zero {α:ℝ} (hα:0 < α) {x:R3} (hx:x ≠ 0) :
  0 < h_4 α x:=by
 dsimp [h_4]
 refine mul_pos (inv_pos.mpr (Gamma_pos_of_pos (half_pos hα))) ?_
 have hint:=h_35 hα hx
 let c0:ℝ:=min (1:ℝ) ((2:ℝ)^(α/2 - 1))*exp (-2) *
  ((4*Real.pi*2)^(-(3:ℝ)/2)*exp (-‖x‖^2/4))
 have hc0:0 < c0:=by dsimp [c0];positivity
 have hsub:Ioo (1:ℝ) 2 ⊆ Ioi (0:ℝ):=fun t ht => lt_trans zero_lt_one ht.1
 have hle1:∫ t in Ioo (1:ℝ) 2, c0 ≤
   ∫ t in Ioo (1:ℝ) 2, t^(α/2 - 1)*exp (-t)*heatK t x:=by
  refine setIntegral_mono_on (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) (hint.mono_set hsub)
   measurableSet_Ioo fun t ht => ?_
  have ht0:0 < t:=lt_trans zero_lt_one ht.1
  have hp1:min (1:ℝ) ((2:ℝ)^(α/2 - 1)) ≤ t^(α/2 - 1):=by
   by_cases hsign:0 ≤ α/2 - 1
   · exact (min_le_left _ _).trans (one_le_rpow ht.1.le hsign)
   ·
    push Not at hsign
    exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos ht0 ht.2.le hsign.le)
  have hp2:exp (-2) ≤ exp (-t):=exp_le_exp.mpr (by linarith [ht.2])
  have hp3:(4*Real.pi*2)^(-(3:ℝ)/2) ≤ (4*Real.pi*t)^(-(3:ℝ)/2) :=
   rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht.2,pi_pos]) (by norm_num)
  have hp4:exp (-‖x‖^2/4) ≤ exp (-‖x‖^2/(4*t)):=by
   refine exp_le_exp.mpr ?_
   have hdiv:‖x‖^2/(4*t) ≤ ‖x‖^2/4 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [ht.1])
   rw [neg_div,neg_div];linarith
  have hK:(4*Real.pi*2)^(-(3:ℝ)/2)*exp (-‖x‖^2/4) ≤ heatK t x :=
   mul_le_mul hp3 hp4 (exp_pos _).le (by positivity)
  exact mul_le_mul (mul_le_mul hp1 hp2 (exp_pos _).le (by positivity)) hK (by positivity) (by positivity)
 have hle2:∫ t in Ioo (1:ℝ) 2, t^(α/2 - 1)*exp (-t)*heatK t x ≤
   ∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-t)*heatK t x :=
  setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
   mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (h_2 ht x))
   hsub.eventuallyLE
 have hc_eval:∫ t in Ioo (1:ℝ) 2, c0 = c0:=by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, show (2:ℝ) - 1 = 1 by norm_num,
   toReal_ofReal zero_le_one, one_smul]
 linarith
private lemma h_51 {α:ℝ} (hα:0 < α) :
  Integrable (fun p:ℝ × R3 => p.1^(α/2 - 1)*exp (-p.1)*heatK p.1 p.2)
   ((volume.restrict (Ioi (0:ℝ))).prod volume):=by
 have hm:AEStronglyMeasurable (fun p:ℝ × R3 => p.1^(α/2 - 1)*exp (-p.1)*heatK p.1 p.2)
   ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
  (((measurable_fst.pow_const _).mul (measurable_exp.comp measurable_fst.neg)).mul h_40).aestronglyMeasurable
 rw [integrable_prod_iff hm]
 refine ⟨?_,?_⟩
 ·
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (h_5 ht).const_mul _
 ·
  refine (h_13 (half_pos hα)).congr_fun (fun t ht => ?_) measurableSet_Ioi
  have hnn:∀ x:R3, 0 ≤ t^(α/2 - 1)*exp (-t)*heatK t x:=fun x =>
   mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (h_2 ht x)
  have hnorm:(fun x:R3 => ‖t^(α/2 - 1)*exp (-t)*heatK t x‖) =
    fun x => (t^(α/2 - 1)*exp (-t))*heatK t x:=by
   ext x;rw [norm_of_nonneg (hnn x)]
  rw [hnorm,integral_const_mul,h_29 ht,mul_one]
private lemma h_11 {α:ℝ} (hα:0 < α):Integrable (h_4 α) volume:=by
 have hp:=h_51 hα
 have hint_x:Integrable (fun x:R3 => ∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-t)*heatK t x) volume :=
  hp.integral_prod_right
 exact hint_x.const_mul _
private lemma integral_besselK {α:ℝ} (hα:0 < α):∫ x:R3, h_4 α x = 1:=by
 dsimp [h_4]
 rw [integral_const_mul,← integral_integral_swap (h_51 hα)]
 have hinner:∀ t ∈ Ioi (0:ℝ),
   ∫ x:R3, t^(α/2 - 1)*exp (-t)*heatK t x = t^(α/2 - 1)*exp (-t):=fun t ht => by
  rw [integral_const_mul,h_29 ht,mul_one]
 rw [setIntegral_congr_fun measurableSet_Ioi hinner]
 have hgam:Gamma (α/2) = ∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-t):=by
  rw [Real.Gamma_eq_integral (half_pos hα)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
 rw [← hgam,inv_mul_cancel₀ (Gamma_pos_of_pos (half_pos hα)).ne']
private lemma fourier_besselK_complex {α:ℝ} (hα:0 < α) (ξ:R3) :
  𝓕 (fun x:R3 => (h_4 α x:ℂ)) ξ =
   (((4*Real.pi^2*‖ξ‖^2+1)^(-(α/2)):ℝ):ℂ):=by
 have hp:Integrable (fun p:ℝ × R3 =>
   Real.fourierChar (-inner ℝ p.2 ξ) • ((p.1^(α/2 - 1)*exp (-p.1)*heatK p.1 p.2:ℝ):ℂ))
   ((volume.restrict (Ioi (0:ℝ))).prod volume):=by
  have hm:AEStronglyMeasurable (fun p:ℝ × R3 =>
    Real.fourierChar (-inner ℝ p.2 ξ) • ((p.1^(α/2 - 1)*exp (-p.1)*heatK p.1 p.2:ℝ):ℂ))
    ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
   (Real.continuous_fourierChar.comp (Continuous.neg (continuous_snd.inner continuous_const))).aestronglyMeasurable.smul
    (continuous_ofReal.comp_aestronglyMeasurable (h_51 hα).aestronglyMeasurable)
  refine (h_51 hα).norm.mono' hm (ae_of_all _ fun p => ?_)
  rw [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,norm_real]
 rw [Real.fourier_eq]
 have hL:(∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • (h_4 α x:ℂ)) =
   ((Gamma (α/2))⁻¹:ℂ)*∫ x:R3, ∫ t in Ioi (0:ℝ),
    Real.fourierChar (-inner ℝ x ξ) • ((t^(α/2 - 1)*exp (-t)*heatK t x:ℝ):ℂ):=by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hae_nz:∀ᵐ x:R3 ∂volume, x ≠ 0:=by
   rw [ae_iff];simp
  filter_upwards [hae_nz] with x hx
  dsimp [h_4]
  rw [Complex.ofReal_mul]
  have hci:((∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-t)*heatK t x:ℝ):ℂ) =
    ∫ t in Ioi (0:ℝ), ((t^(α/2 - 1)*exp (-t)*heatK t x:ℝ):ℂ) :=
   (Complex.ofRealCLM.integral_comp_comm (h_35 hα hx)).symm
  rw [hci, Circle.smul_def, smul_eq_mul, ← mul_assoc,
   mul_comm ((Real.fourierChar (-inner ℝ x ξ):ℂ)), mul_assoc,
   Complex.ofReal_inv, ← integral_const_mul ((Real.fourierChar (-inner ℝ x ξ):ℂ))]
  congr 1
 rw [hL,← integral_integral_swap hp]
 have hinner:∀ t ∈ Ioi (0:ℝ),
   (∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • ((t^(α/2 - 1)*exp (-t)*heatK t x:ℝ):ℂ)) =
    (((t^(α/2 - 1)*exp (-((4*Real.pi^2*‖ξ‖^2+1)*t)):ℝ):ℂ)):=fun t ht => by
  have h1:(∫ x:R3, Real.fourierChar (-inner ℝ x ξ) • ((t^(α/2 - 1)*exp (-t)*heatK t x:ℝ):ℂ)) =
    ((t^(α/2 - 1)*exp (-t):ℝ):ℂ)*𝓕 (fun x:R3 => (heatK t x:ℂ)) ξ:=by
   rw [Real.fourier_eq,← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun x => ?_)
   dsimp only;rw [Complex.ofReal_mul,Circle.smul_def,Circle.smul_def,smul_eq_mul,smul_eq_mul];ring
  rw [h1,h_43 ht ξ,← Complex.ofReal_mul]
  congr 1;rw [mul_assoc,← exp_add];congr 2;ring
 rw [setIntegral_congr_fun measurableSet_Ioi hinner]
 have hint_t:IntegrableOn (fun t:ℝ => t^(α/2 - 1)*exp (-((4*Real.pi^2*‖ξ‖^2+1)*t))) (Ioi 0) volume:=by
  refine (h_13 (half_pos hα)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0 < t:=ht
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg ht0.le _)
  have h0:0 ≤ 4*Real.pi^2*‖ξ‖^2*t:=by positivity
  linarith
 have hcast:(∫ t in Ioi (0:ℝ), ((t^(α/2 - 1)*exp (-((4*Real.pi^2*‖ξ‖^2+1)*t)):ℝ):ℂ)) =
   ((∫ t in Ioi (0:ℝ), t^(α/2 - 1)*exp (-((4*Real.pi^2*‖ξ‖^2+1)*t)):ℝ):ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hint_t
 rw [hcast,Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hα) (by positivity),← Complex.ofReal_inv,← Complex.ofReal_mul]
 congr 1
 rw [one_div,Real.inv_rpow (by positivity),← rpow_neg (by positivity)]
 field_simp [(Gamma_pos_of_pos (half_pos hα)).ne']
private lemma memLp_besselK_of_lt {α q γ:ℝ} (hα:0 < α) (hq:1 < q)
  (hγ1:-1 < (q/(q - 1))*γ)
  (hγ2:-1 < q*(α/2 - 1 - γ) - (3/2:ℝ)*(q - 1)) :
  MemLp (h_4 α) (ofReal q) volume:=by
 have hq0:0 < q:=by linarith
 let q':ℝ:=q/(q - 1)
 have hq'_pos:0 < q':=by dsimp [q'];positivity
 have hqq':q'.HolderConjugate q:=by
  rw [Real.holderConjugate_iff]
  refine ⟨by dsimp [q'];rw [one_lt_div (by linarith)];linarith,?_⟩
  dsimp [q'];field_simp [hq0.ne',(by linarith:q - 1 ≠ 0)];ring
 refine ⟨(h_11 hα).aestronglyMeasurable,?_⟩
 rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top,
  toReal_ofReal hq0.le]
 let cG:ℝ:=(Gamma (α/2))⁻¹
 have hcG:0 < cG:=inv_pos.mpr (Gamma_pos_of_pos (half_pos hα))
 have hpt:∀ x:R3, ‖h_4 α x‖ₑ^q ≤
   ofReal (cG^q) *
    (∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)))^(q/q') *
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q):=by
  intro x
  have hle1:‖h_4 α x‖ₑ ≤ ofReal cG *
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(α/2 - 1)*exp (-t)*heatK t x):=by
   dsimp [h_4]
   rw [enorm_mul,← ofReal_norm,norm_of_nonneg hcG.le]
   refine mul_le_mul_of_nonneg_left ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)) zero_le
   refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   rw [← ofReal_norm,norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (h_2 ht x))]
  have hsplit:∀ t ∈ Ioi (0:ℝ),
    ofReal (t^(α/2 - 1)*exp (-t)*heatK t x) =
     ofReal (t^γ*exp (-t/q')) *
     ofReal (t^(α/2 - 1 - γ)*exp (-t/q)*heatK t x):=fun t ht => by
   have ht0:0 < t:=ht
   rw [← ofReal_mul (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)]
   congr 1
   have hpow:t^γ*t^(α/2 - 1 - γ) = t^(α/2 - 1):=by
    rw [← rpow_add ht0];congr 1;ring
   have hexp:exp (-t/q')*exp (-t/q) = exp (-t):=by
    rw [← exp_add]
    have h1:1/q'+1/q = 1:=by simpa [one_div] using hqq'.inv_add_inv_eq_one
    congr 1
    calc -t/q' + -t/q = -t*(1/q'+1/q):=by ring
     _ = -t:=by rw [h1,mul_one]
   calc
    t^(α/2 - 1)*exp (-t)*heatK t x
     = (t^γ*t^(α/2 - 1 - γ))*(exp (-t/q')*exp (-t/q))*heatK t x:=by rw [hpow,hexp]
    _ = t^γ*exp (-t/q')*(t^(α/2 - 1 - γ)*exp (-t/q)*heatK t x):=by ring
  have hm_t2:Measurable (fun t:ℝ => ofReal (t^(α/2 - 1 - γ)*exp (-t/q)*heatK t x)) :=
   ENNReal.measurable_ofReal.comp
    (((measurable_id.pow_const _).mul (measurable_exp.comp (measurable_id.neg.div_const _))).mul
     (h_40.comp (measurable_id.prodMk measurable_const)))
  have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (0:ℝ))) hqq'
   (by fun_prop:Measurable fun t:ℝ => ofReal (t^γ*exp (-t/q'))).aemeasurable
   hm_t2.aemeasurable
  have h1':∫⁻ t in Ioi (0:ℝ), ofReal (t^γ*exp (-t/q'))^q' =
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)):=by
   refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   have ht0:0 < t:=ht
   rw [ofReal_rpow_of_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) hq'_pos.le,
    mul_rpow (rpow_nonneg ht0.le _) (exp_pos _).le,
    ← rpow_mul ht0.le, ← Real.exp_mul, mul_comm γ q', div_mul_cancel₀ _ hq'_pos.ne']
  have h2':∫⁻ t in Ioi (0:ℝ), ofReal (t^(α/2 - 1 - γ)*exp (-t/q)*heatK t x)^q =
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q):=by
   refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   have ht0:0 < t:=ht
   rw [ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) (h_2 ht0 x)) hq0.le,
    mul_rpow (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) (h_2 ht0 x),
    mul_rpow (rpow_nonneg ht0.le _) (exp_pos _).le,
    ← rpow_mul ht0.le, ← Real.exp_mul, mul_comm (α/2 - 1 - γ) q, div_mul_cancel₀ _ hq0.ne']
  rw [h1',h2'] at hhold
  calc
   ‖h_4 α x‖ₑ^q
    ≤ (ofReal cG *
      ((∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)))^(1/q') *
       (∫⁻ t in Ioi (0:ℝ), ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q))^(1/q)))^q:=by
     refine ENNReal.rpow_le_rpow (hle1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)) hq0.le
     rw [setLIntegral_congr_fun measurableSet_Ioi hsplit]
     exact hhold
   _ = ofReal (cG^q) *
      (∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)))^(q/q') *
      ∫⁻ t in Ioi (0:ℝ), ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q):=by
     rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ofReal_rpow_of_nonneg hcG.le hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, one_div_mul_eq_div, mul_assoc]
 have hI1_lt:∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)) < ⊤:=by
  have hint:=h_13 (a:=q'*γ+1) (by linarith)
  simp only [add_sub_cancel_right] at hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint
   (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)]
  exact ofReal_lt_top
 have hm_xt:Measurable (fun p:R3 × ℝ =>
   ofReal (p.2^(q*(α/2 - 1 - γ))*exp (-p.2)*(heatK p.2 p.1)^q)) :=
  ENNReal.measurable_ofReal.comp
   (((measurable_snd.pow_const _).mul (measurable_exp.comp measurable_snd.neg)).mul
    ((h_40.comp (measurable_snd.prodMk measurable_fst)).pow_const _))
 have hI2_lt:∫⁻ x:R3, ∫⁻ t in Ioi (0:ℝ),
   ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q) < ⊤:=by
  rw [lintegral_lintegral_swap hm_xt.aemeasurable]
  have hinner:∀ t ∈ Ioi (0:ℝ),
    ∫⁻ x:R3, ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q) =
     ofReal (q^(-(3:ℝ)/2)*(4*Real.pi)^(-(3:ℝ)/2*(q - 1)) *
      (t^(q*(α/2 - 1 - γ) - (3/2:ℝ)*(q - 1))*exp (-t))):=fun t ht => by
   have ht0:0 < t:=ht
   have hi_x:Integrable (fun x:R3 => (heatK t x)^q) volume:=by
    have h1':=(h_28 (a:=q/(4*t)) (by positivity)).const_mul
     (((4*Real.pi*t)^(-(3:ℝ)/2))^q)
    refine h1'.congr (ae_of_all _ fun x => ?_)
    dsimp [heatK]
    rw [mul_rpow (by positivity) (exp_pos _).le,← Real.exp_mul]
    congr 2;ring
   rw [← ofReal_integral_eq_lintegral_ofReal (hi_x.const_mul _)
    (ae_of_all _ fun x => mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)
     (rpow_nonneg (h_2 ht0 x) _)),
    integral_const_mul, integral_heatK_rpow ht0 hq0]
   congr 1
   rw [mul_rpow (by positivity) ht0.le]
   have hpow_comb:t^(q*(α/2 - 1 - γ))*t^(-(3:ℝ)/2*(q - 1)) =
     t^(q*(α/2 - 1 - γ) - (3/2:ℝ)*(q - 1)):=by
    rw [← rpow_add ht0];congr 1;ring
   calc
    t^(q*(α/2 - 1 - γ))*exp (-t)*(q^(-(3:ℝ)/2)*((4*Real.pi)^(-(3:ℝ)/2*(q - 1))*t^(-(3:ℝ)/2*(q - 1))))
     = q^(-(3:ℝ)/2)*(4*Real.pi)^(-(3:ℝ)/2*(q - 1)) *
       ((t^(q*(α/2 - 1 - γ))*t^(-(3:ℝ)/2*(q - 1)))*exp (-t)):=by ring
    _ = _:=by rw [hpow_comb]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hint_t:=(h_13 (a:=q*(α/2 - 1 - γ) - (3/2:ℝ)*(q - 1)+1)
   (by linarith)).const_mul (q^(-(3:ℝ)/2)*(4*Real.pi)^(-(3:ℝ)/2*(q - 1)))
  simp only [add_sub_cancel_right] at hint_t
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
   (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (by positivity) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le))]
  exact ofReal_lt_top
 calc
  ∫⁻ x:R3, ‖h_4 α x‖ₑ^q
   ≤ ∫⁻ x:R3, (ofReal (cG^q) *
     (∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)))^(q/q')) *
     ∫⁻ t in Ioi (0:ℝ), ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q) :=
    lintegral_mono hpt
  _ = (ofReal (cG^q) *
     (∫⁻ t in Ioi (0:ℝ), ofReal (t^(q'*γ)*exp (-t)))^(q/q')) *
     ∫⁻ x:R3, ∫⁻ t in Ioi (0:ℝ),
      ofReal (t^(q*(α/2 - 1 - γ))*exp (-t)*(heatK t x)^q) :=
    lintegral_const_mul _ hm_xt.lintegral_prod_right'
  _ < ⊤:=mul_lt_top
    (mul_lt_top ofReal_lt_top (rpow_lt_top_of_nonneg (by positivity) hI1_lt.ne))
    hI2_lt
private lemma h_66:MemLp (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume :=
 memLp_besselK_of_lt (α:=1/2) (q:=8/7) (γ := -7/64)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma h_26:MemLp (h_4 1) (ofReal ((4:ℝ)/3)) volume :=
 memLp_besselK_of_lt (α:=1) (q:=4/3) (γ := -3/16)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma eLpNorm_r_le_of_fourier_bessel {α q r:ℝ} (hα:0 < α) (hq:1 < q) (hr:1 < r)
  (hrel:1/(2:ℝ)+1/q = 1+1/r) {f:L2}
  (hf:Integrable (fun ξ:R3 => (4*Real.pi^2*‖ξ‖^2+1)^α*‖(h_0 f:R3 → ℂ) ξ‖^2) volume) :
  eLpNorm (f:R3 → ℂ) (ofReal r) volume ≤
   eLpNorm (h_4 α) (ofReal q) volume *
    ofReal (sqrt (∫ ξ:R3, (4*Real.pi^2*‖ξ‖^2+1)^α*‖(h_0 f:R3 → ℂ) ξ‖^2)):=by
 have hq0:0 < q:=by linarith
 have hr0:0 < r:=by linarith
 let w:R3 → ℂ:=fun ξ =>
  (((4*Real.pi^2*‖ξ‖^2+1)^(α/2):ℝ):ℂ)*(h_0 f:R3 → ℂ) ξ
 have hw_sq:∀ ξ:R3, ‖w ξ‖^2 = (4*Real.pi^2*‖ξ‖^2+1)^α*‖(h_0 f:R3 → ℂ) ξ‖^2:=fun ξ => by
  dsimp [w]
  rw [norm_mul, mul_pow, norm_real, norm_of_nonneg (by positivity),
   ← rpow_natCast, ← rpow_mul (by positivity)]
  have h2:α/2*(2:ℕ) = α:=by push_cast;ring
  rw [h2]
 have hw_mem:MemLp w 2 volume:=by
  refine h_17
   ((continuous_ofReal.comp
    ((by fun_prop:Continuous fun ξ:R3 => 4*Real.pi^2*‖ξ‖^2+1).rpow_const fun _ =>
     Or.inr (half_pos hα).le)).aestronglyMeasurable.mul
    (Lp.memLp (h_0 f)).aestronglyMeasurable) ?_
  exact hf.congr (ae_of_all _ fun ξ => (hw_sq ξ).symm)
 let u:L2:=h_22 (hw_mem.toLp w)
 have hu_norm:‖u‖ = sqrt (∫ ξ:R3, (4*Real.pi^2*‖ξ‖^2+1)^α*‖(h_0 f:R3 → ℂ) ξ‖^2):=by
  dsimp [u];rw [h_64,h_8 hw_mem]
  congr 1;exact integral_congr_ae (ae_of_all _ hw_sq)
 have hkC_int:Integrable (fun x:R3 => (h_4 α x:ℂ)) volume :=
  (h_11 hα).ofReal
 have hf_eq_conv:(f:R3 → ℂ) =ᵐ[volume] fun x:R3 => ∫ y:R3, (h_4 α (x - y):ℂ)*(u:R3 → ℂ) y:=by
  have hconv_mem:=h_54 hkC_int (Lp.memLp u)
  have hFconv:=h_58 hkC_int (Lp.memLp u)
  rw [Lp.toLp_coeFn] at hFconv
  have hFu_ae:(h_0 u:R3 → ℂ) =ᵐ[volume] w:=by
   have hFu:h_0 u = hw_mem.toLp w:=h_63 _
   rw [hFu];exact hw_mem.coeFn_toLp
  have hFeq:h_0 (hconv_mem.toLp (fun x => ∫ y:R3, (h_4 α (x - y):ℂ)*(u:R3 → ℂ) y)) =
    h_0 f:=by
   refine Lp.ext ?_
   filter_upwards [hFconv,hFu_ae] with ξ h1 h2
   rw [h1,h2,fourier_besselK_complex hα ξ]
   dsimp [w]
   rw [← mul_assoc,← Complex.ofReal_mul,← rpow_add (by positivity),neg_add_cancel,Real.rpow_zero]
   simp
  have hEq:hconv_mem.toLp (fun x => ∫ y:R3, (h_4 α (x - y):ℂ)*(u:R3 → ℂ) y) = f:=by
   have:=congrArg h_22 hFeq
   rwa [h_44,h_44] at this
  rw [← hEq];exact hconv_mem.coeFn_toLp
 rw [eLpNorm_congr_ae hf_eq_conv,
  eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
  eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
  toReal_ofReal hr0.le, toReal_ofReal hq0.le]
 have hyoung:=lintegral_convolution_le
  (k:=fun x => ‖h_4 α x‖ₑ) (u:=fun y => ‖(u:R3 → ℂ) y‖ₑ)
  (h_11 hα).aestronglyMeasurable.enorm
  (Lp.memLp u).aestronglyMeasurable.enorm
  (p:=2) (q:=q) (r:=r) (by norm_num) hq hr hrel
 have hle1:(∫⁻ x:R3, ‖∫ y:R3, (h_4 α (x - y):ℂ)*(u:R3 → ℂ) y‖ₑ^r)^(1/r) ≤
   (∫⁻ x:R3, (∫⁻ y:R3, ‖h_4 α (x - y)‖ₑ*‖(u:R3 → ℂ) y‖ₑ)^r)^(1/r):=by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le) (by positivity)
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun y => ?_
  rw [enorm_mul,← ofReal_norm,norm_real,ofReal_norm]
 have hu_enn:(∫⁻ x:R3, ‖(u:R3 → ℂ) x‖ₑ^(2:ℝ))^(1/(2:ℝ)) =
   ofReal (sqrt (∫ ξ:R3, (4*Real.pi^2*‖ξ‖^2+1)^α*‖(h_0 f:R3 → ℂ) ξ‖^2)):=by
  have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
  have hu_el:eLpNorm (u:R3 → ℂ) 2 volume = ofReal ‖u‖:=by
   rw [Lp.norm_def,ofReal_toReal (Lp.eLpNorm_ne_top u)]
  rw [← hu_norm,← hu_el,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),h2]
 exact (hle1.trans hyoung).trans (by rw [hu_enn])
private lemma h_45 {f:L2} (hf:MemHHalf f) :
  eLpNorm (f:R3 → ℂ) (ofReal ((8:ℝ)/3)) volume ≤
   eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume *
    ofReal (sqrt (hHalfEnergy f)):=by
 rw [MemHHalf,← h_21] at hf
 have h1:=eLpNorm_r_le_of_fourier_bessel (α:=1/2) (q:=8/7) (r:=8/3) (f:=f)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (hf.congr (ae_of_all _ fun ξ => by dsimp only;rw [sqrt_eq_rpow]))
 simpa [hHalfEnergy,← h_21,sqrt_eq_rpow] using h1
private lemma h_70 {f:R3 → ℂ} (hm:AEStronglyMeasurable f volume) :
  eLpNorm f (ofReal ((5:ℝ)/2)) volume ≤
   (eLpNorm f 2 volume)^((1:ℝ)/5) *
    (eLpNorm f (ofReal ((8:ℝ)/3)) volume)^((4:ℝ)/5):=by
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
  eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
  eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
  toReal_ofReal (by norm_num), toReal_ofReal (by norm_num)]
 have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
 rw [h2]
 have hconj:((4:ℝ)).HolderConjugate ((4:ℝ)/3):=by
  rw [Real.holderConjugate_iff];norm_num
 have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
  (hm.enorm.pow_const ((1:ℝ)/2)) (hm.enorm.pow_const (2:ℝ))
 have hL:∫⁻ x:R3, ‖f x‖ₑ^((5:ℝ)/2) =
   ∫⁻ x:R3, ‖f x‖ₑ^((1:ℝ)/2)*‖f x‖ₑ^(2:ℝ):=by
  refine lintegral_congr fun x => ?_
  rw [← h_27 (by norm_num) (by norm_num)]
  congr 1;norm_num
 have hR1:∫⁻ x:R3, (‖f x‖ₑ^((1:ℝ)/2))^(4:ℝ) = ∫⁻ x:R3, ‖f x‖ₑ^(2:ℝ):=by
  refine lintegral_congr fun x => ?_;rw [← ENNReal.rpow_mul];norm_num
 have hR2:∫⁻ x:R3, (‖f x‖ₑ^(2:ℝ))^((4:ℝ)/3) = ∫⁻ x:R3, ‖f x‖ₑ^((8:ℝ)/3):=by
  refine lintegral_congr fun x => ?_;rw [← ENNReal.rpow_mul];norm_num
 rw [hR1,hR2] at hhold
 calc
  (∫⁻ x:R3, ‖f x‖ₑ^((5:ℝ)/2))^(1/((5:ℝ)/2))
   ≤ ((∫⁻ x:R3, ‖f x‖ₑ^(2:ℝ))^(1/(4:ℝ)) *
     (∫⁻ x:R3, ‖f x‖ₑ^((8:ℝ)/3))^(1/((4:ℝ)/3)))^(1/((5:ℝ)/2)):=by
    rw [hL];exact ENNReal.rpow_le_rpow hhold (by positivity)
  _ = ((∫⁻ x:R3, ‖f x‖ₑ^(2:ℝ))^(1/(2:ℝ)))^((1:ℝ)/5) *
    ((∫⁻ x:R3, ‖f x‖ₑ^((8:ℝ)/3))^(1/((8:ℝ)/3)))^((4:ℝ)/5):=by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
     ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
private lemma h_46 {f:L2} (hf:MemHHalf f) :
  ‖f‖^2 ≤ hHalfEnergy f:=by
 rw [MemHHalf,← h_21] at hf
 rw [← h_30 f,h_24]
 dsimp [hHalfEnergy];rw [← h_21]
 refine integral_mono (h_1 (Lp.memLp _)) hf fun ξ => ?_
 have hge:(1:ℝ) ≤ sqrt (4*Real.pi^2*‖ξ‖^2+1):=by
  conv_lhs => rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity:(0:ℝ) ≤ 4*Real.pi^2*‖ξ‖^2))
 simpa using mul_le_mul_of_nonneg_right hge (sq_nonneg ‖(h_0 f:R3 → ℂ) ξ‖)
private lemma hHalfEnergy_nonneg (f:L2):0 ≤ hHalfEnergy f :=
 integral_nonneg fun _ => by positivity
private lemma h_75 {f:L2} (hf:MemHHalf f) :
  eLpNorm (f:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume ≤
   (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume)^((4:ℝ)/5) *
    ofReal (sqrt (hHalfEnergy f)):=by
 have hinterp:=h_70 (Lp.memLp f).aestronglyMeasurable
 have h2_le:eLpNorm (f:R3 → ℂ) 2 volume ≤ ofReal (sqrt (hHalfEnergy f)):=by
  have hnorm:eLpNorm (f:R3 → ℂ) 2 volume = ofReal ‖f‖:=by
   rw [Lp.norm_def,ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [hnorm]
  exact ofReal_le_ofReal (by
   calc ‖f‖ = sqrt (‖f‖^2):=(Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ sqrt (hHalfEnergy f):=Real.sqrt_le_sqrt (h_46 hf))
 have h83_le:=h_45 hf
 calc
  eLpNorm (f:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume
   ≤ (ofReal (sqrt (hHalfEnergy f)))^((1:ℝ)/5) *
    (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume *
     ofReal (sqrt (hHalfEnergy f)))^((4:ℝ)/5) :=
    hinterp.trans (mul_le_mul' (ENNReal.rpow_le_rpow h2_le (by positivity))
     (ENNReal.rpow_le_rpow h83_le (by positivity)))
  _ = (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume)^((4:ℝ)/5) *
    ofReal (sqrt (hHalfEnergy f)):=by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    calc
     ofReal (sqrt (hHalfEnergy f))^((1:ℝ)/5) *
       (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume^((4:ℝ)/5) *
        ofReal (sqrt (hHalfEnergy f))^((4:ℝ)/5))
      = eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume^((4:ℝ)/5) *
       (ofReal (sqrt (hHalfEnergy f))^((1:ℝ)/5) *
        ofReal (sqrt (hHalfEnergy f))^((4:ℝ)/5)):=by ring
     _ = _:=by
       rw [← h_27 (by norm_num) (by norm_num)]
       norm_num
private lemma h_36 {f:L2} (hf:MemHHalf f) :
  MemLp (f:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume:=by
 refine ⟨(Lp.memLp f).aestronglyMeasurable,?_⟩
 refine (h_75 hf).trans_lt ?_
 exact mul_lt_top
  (rpow_lt_top_of_nonneg (by positivity) h_66.2.ne) ofReal_lt_top
private lemma lp52NormSq_pos {f:L2} (hf:MemHHalf f) (hne:f ≠ 0):0 < lp52NormSq f:=by
 dsimp [lp52NormSq]
 refine sq_pos_of_pos (toReal_pos ?_ (h_36 hf).2.ne)
 intro h0
 have hae:(f:R3 → ℂ) =ᵐ[volume] 0 :=
  (eLpNorm_eq_zero_iff (Lp.memLp f).aestronglyMeasurable (ofReal_pos.mpr (by norm_num)).ne').mp h0
 exact hne (Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 volume).symm))
private lemma lp52NormSq_le_const_mul_hHalfEnergy {f:L2} (hf:MemHHalf f) :
  lp52NormSq f ≤
   (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((8:ℝ)/5) *
    hHalfEnergy f:=by
 dsimp [lp52NormSq]
 have hle:=h_75 hf
 have htoReal:(eLpNorm (f:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal ≤
   (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((4:ℝ)/5) *
    sqrt (hHalfEnergy f):=by
  have h1:=toReal_mono
   (ENNReal.mul_ne_top (rpow_lt_top_of_nonneg (by positivity) h_66.2.ne).ne ENNReal.ofReal_ne_top) hle
  rwa [toReal_mul,← toReal_rpow,toReal_ofReal (Real.sqrt_nonneg _)] at h1
 calc
  (eLpNorm (f:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal^2
   ≤ ((eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((4:ℝ)/5) *
     sqrt (hHalfEnergy f))^2 :=
    pow_le_pow_left₀ toReal_nonneg htoReal 2
  _ = ((eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((4:ℝ)/5))^2 *
    (sqrt (hHalfEnergy f))^2:=mul_pow _ _ _
  _ = (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((8:ℝ)/5) *
    hHalfEnergy f:=by
    rw [← rpow_natCast, ← rpow_mul toReal_nonneg,
     sq_sqrt (hHalfEnergy_nonneg f)]
    norm_num
private lemma besselK_87_norm_pos :
  0 < (eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal:=by
 refine toReal_pos ?_ h_66.2.ne
 intro h0
 have hae:h_4 (1/2) =ᵐ[volume] 0 :=
  (eLpNorm_eq_zero_iff (h_11 (by norm_num)).aestronglyMeasurable (by positivity)).mp h0
 have hnz:∀ᵐ x:R3 ∂volume, x ≠ 0:=by rw [ae_iff];simp
 have hbot:∀ᵐ x:R3 ∂volume, False:=by
  filter_upwards [hae,hnz] with x h1 h2
  exact (besselK_pos_of_ne_zero (by norm_num) h2).ne' h1
 have hvol:volume (univ:Set R3) = 0:=by
  have:(∅:Set R3) =ᵐ[volume] univ:=by
   filter_upwards [hbot] with x hx;exact hx.elim
  rw [← measure_congr this,measure_empty]
 have hpos:(0:ℝ≥0∞) < volume (ball (0:R3) 1) :=
  Metric.measure_ball_pos volume 0 zero_lt_one
 exact hpos.ne' (measure_mono_null (subset_univ _) hvol)
private lemma sobolevSet_nonempty :
  ({ q:ℝ | ∃ f:L2, MemHHalf f ∧ f ≠ 0 ∧ q = hHalfEnergy f/lp52NormSq f }).Nonempty:=by
 let g:R3 → ℂ:=fun x => (heatK 1 x:ℂ)
 have hg_mem:MemLp g 2 volume:=by
  refine h_17
   (continuous_ofReal.comp h_6).aestronglyMeasurable ?_
  have h1:=(h_28 (a:=1/2) (by norm_num)).const_mul
   (((4*Real.pi*1)^(-(3:ℝ)/2))^2)
  refine h1.congr (ae_of_all _ fun x => ?_)
  dsimp [g,heatK]
  rw [norm_real,norm_of_nonneg (by positivity),mul_pow,← Real.exp_nat_mul]
  congr 2;ring
 let f:L2:=hg_mem.toLp g
 have hFf:(h_0 f:R3 → ℂ) =ᵐ[volume] fun ξ => ((exp (-4*Real.pi^2*‖ξ‖^2):ℝ):ℂ):=by
  have hL1:Integrable g volume:=(h_5 zero_lt_one).ofReal
  have h1:=fourier_L2_eq_integral hL1 hg_mem
  filter_upwards [h1] with ξ hξ
  rw [hξ,← Real.fourier_eq,h_43 zero_lt_one ξ];simp
 have hf_H:MemHHalf f:=by
  rw [MemHHalf,← h_21]
  have hdom:Integrable (fun ξ:R3 => (2*Real.pi*‖ξ‖+1)*exp (-8*Real.pi^2*‖ξ‖^2)) volume:=by
   have hbd:Integrable (fun ξ:R3 => (2*Real.pi+1)*exp (-4*Real.pi^2*‖ξ‖^2)) volume :=
    ((h_28 (a:=4*Real.pi^2) (by positivity)).const_mul (2*Real.pi+1)).congr
     (ae_of_all _ fun ξ => by ring_nf)
   refine hbd.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
   rw [norm_of_nonneg (by positivity)]
   have hle_n:‖ξ‖ ≤ exp (4*Real.pi^2*‖ξ‖^2):=by
    have h1:=Real.add_one_le_exp (4*Real.pi^2*‖ξ‖^2)
    have hpi:(1:ℝ) ≤ 4*Real.pi^2:=by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
   have h1:2*Real.pi*‖ξ‖+1 ≤ (2*Real.pi+1)*exp (4*Real.pi^2*‖ξ‖^2):=by
    have he1:1 ≤ exp (4*Real.pi^2*‖ξ‖^2):=Real.one_le_exp (by positivity)
    nlinarith [pi_pos]
   have hexp:exp (4*Real.pi^2*‖ξ‖^2)*exp (-8*Real.pi^2*‖ξ‖^2) =
     exp (-4*Real.pi^2*‖ξ‖^2):=by rw [← exp_add];congr 1;ring
   calc
    (2*Real.pi*‖ξ‖+1)*exp (-8*Real.pi^2*‖ξ‖^2)
     ≤ (2*Real.pi+1)*exp (4*Real.pi^2*‖ξ‖^2)*exp (-8*Real.pi^2*‖ξ‖^2) :=
      mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = (2*Real.pi+1)*exp (-4*Real.pi^2*‖ξ‖^2):=by rw [mul_assoc,hexp]
  refine hdom.mono' ((by fun_prop:Continuous fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).aestronglyMeasurable.mul
   ((Lp.memLp (h_0 f)).aestronglyMeasurable.norm.pow 2)) ?_
  filter_upwards [hFf] with ξ hξ
  rw [hξ, norm_real, norm_of_nonneg (exp_pos _).le,
   norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
  have hsq:sqrt (4*Real.pi^2*‖ξ‖^2+1) ≤ 2*Real.pi*‖ξ‖+1:=by
   rw [Real.sqrt_le_left (by positivity)];nlinarith [pi_pos,norm_nonneg ξ]
  have heq:(2:ℕ)*(-4*Real.pi^2*‖ξ‖^2) = -8*Real.pi^2*‖ξ‖^2:=by push_cast;ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq (exp_pos _).le
 have hf_ne:f ≠ 0:=by
  intro h0
  have h1:(f:R3 → ℂ) =ᵐ[volume] 0:=by rw [h0];exact Lp.coeFn_zero ℂ 2 volume
  have hbot:∀ᵐ x:R3 ∂volume, False:=by
   filter_upwards [hg_mem.coeFn_toLp,h1] with x hx1 hx2
   have hgx:g x = 0:=hx1.symm.trans hx2
   have hpos:0 < heatK 1 x:=heatK_pos zero_lt_one x
   exact hpos.ne' (Complex.ofReal_eq_zero.mp hgx)
  have hvol:volume (univ:Set R3) = 0:=by
   have:(∅:Set R3) =ᵐ[volume] univ:=by filter_upwards [hbot] with x hx;exact hx.elim
   rw [← measure_congr this,measure_empty]
  exact (Metric.measure_ball_pos volume (0:R3) zero_lt_one).ne' (measure_mono_null (subset_univ _) hvol)
 exact ⟨hHalfEnergy f/lp52NormSq f,f,hf_H,hf_ne,rfl⟩
private lemma h_34:0 < sobolevInf:=by
 let c0:ℝ:=((eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal^((8:ℝ)/5))⁻¹
 have hc0:0 < c0:=inv_pos.mpr (rpow_pos_of_pos besselK_87_norm_pos _)
 have hlb:∀ q ∈ { q:ℝ | ∃ f:L2, MemHHalf f ∧ f ≠ 0 ∧ q = hHalfEnergy f/lp52NormSq f }, c0 ≤ q:=by
  rintro q ⟨f,hf,hne,rfl⟩
  have hpos:=lp52NormSq_pos hf hne
  have hle:=lp52NormSq_le_const_mul_hHalfEnergy hf
  rw [le_div_iff₀ hpos]
  dsimp [c0]
  rw [inv_mul_le_iff₀ (rpow_pos_of_pos besselK_87_norm_pos _)]
  linarith
 exact lt_of_lt_of_le hc0 (le_csInf sobolevSet_nonempty hlb)
private lemma sobolevInf_le {f:L2} (hf:MemHHalf f) (hne:f ≠ 0) :
  sobolevInf ≤ hHalfEnergy f/lp52NormSq f:=by
 refine csInf_le ⟨0,?_⟩ ⟨f,hf,hne,rfl⟩
 rintro q ⟨g,hg,hgne,rfl⟩
 exact div_nonneg (hHalfEnergy_nonneg g) (lp52NormSq_pos hg hgne).le
private lemma fourierInv_L2_eq_integral {v:R3 → ℂ} (hv1:Integrable v volume) (hv2:MemLp v 2 volume) :
  (h_22 (hv2.toLp v):R3 → ℂ) =ᵐ[volume]
   fun x => ∫ ξ:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*v ξ:=by
 let F:R3 → ℂ:=fun x => ∫ ξ:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*v ξ
 have hF_bd:∀ x:R3, ‖F x‖ ≤ ∫ ξ:R3, ‖v ξ‖:=fun x => by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only;rw [norm_mul]
  have hexp1:‖Complex.exp (2*Real.pi*I*inner ℝ ξ x)‖ = 1:=by
   have:(2*↑Real.pi*I*↑(inner ℝ ξ x):ℂ) = ((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*I:=by
    push_cast;ring
   rw [this,Complex.norm_exp_ofReal_mul_I]
  rw [hexp1,one_mul]
 have hF_meas:AEStronglyMeasurable F volume:=by
  have hcont:Continuous F:=by
   refine continuous_of_dominated (bound:=fun ξ => ‖v ξ‖) ?_ ?_ hv1.norm ?_
   ·
    intro x
    exact (Complex.continuous_exp.comp
     (continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
     hv1.aestronglyMeasurable
   ·
    intro x;refine ae_of_all _ fun ξ => ?_
    rw [norm_mul]
    have:(2*↑Real.pi*I*↑(inner ℝ ξ x):ℂ) = ((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*I:=by
     push_cast;ring
    rw [this,Complex.norm_exp_ofReal_mul_I,one_mul]
   ·
    refine ae_of_all _ fun ξ => ?_
    exact (Complex.continuous_exp.comp
     (continuous_const.mul (continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul continuous_const
  exact hcont.aestronglyMeasurable
 let w:R3 → ℂ:=fun x => (h_22 (hv2.toLp v):R3 → ℂ) x - F x
 have hw_loc:∀ R:ℝ, 0 < R → MemLp ((ball (0:R3) R).indicator w) 2 volume:=by
  intro R _
  have h1:MemLp ((ball (0:R3) R).indicator (h_22 (hv2.toLp v):R3 → ℂ)) 2 volume :=
   (Lp.memLp (h_22 (hv2.toLp v))).indicator isOpen_ball.measurableSet
  have h2:MemLp ((ball (0:R3) R).indicator F) 2 volume:=by
   have hfin:volume (ball (0:R3) R) < ⊤:=MeasureTheory.measure_ball_lt_top
   have hconst:MemLp ((ball (0:R3) R).indicator (fun _:R3 => ((∫ ξ:R3, ‖v ξ‖:ℝ):ℂ))) 2 volume :=
    memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hfin.ne)
   refine hconst.mono (hF_meas.indicator isOpen_ball.measurableSet) (ae_of_all _ fun x => ?_)
   by_cases hx:x ∈ ball (0:R3) R
   ·
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_real,
     norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hF_bd x
   · simp [hx]
  exact (h1.sub h2).ae_eq (ae_of_all _ fun x => by by_cases hx:x ∈ ball (0:R3) R <;> simp [w,hx])
 have hw_orth:∀ g:𝓢(R3, ℂ), ∫ x:R3, g x*w x = 0:=by
  intro g
  have hi1:Integrable (fun x:R3 => g x*(h_22 (hv2.toLp v):R3 → ℂ) x) volume :=
   h_7 (g.memLp 2 volume) (Lp.memLp _)
  have hi2:Integrable (fun x:R3 => g x*F x) volume :=
   (g.integrable.norm.const_mul (∫ ξ:R3, ‖v ξ‖)).mono'
    (g.continuous.aestronglyMeasurable.mul hF_meas)
    (ae_of_all _ fun x => by
     rw [norm_mul,mul_comm]
     exact mul_le_mul_of_nonneg_right (hF_bd x) (norm_nonneg _))
  have hsplit:(fun x => g x*w x) =
    fun x => g x*(h_22 (hv2.toLp v):R3 → ℂ) x - g x*F x:=by
   ext x;dsimp [w];ring
  rw [hsplit,integral_sub hi1 hi2]
  have hL:(∫ x:R3, g x*(h_22 (hv2.toLp v):R3 → ℂ) x) =
    ∫ ξ:R3, (𝓕⁻ g) ξ*v ξ:=by
   have h1:(∫ x:R3, g x*(h_22 (hv2.toLp v):R3 → ℂ) x) =
     ((h_22 (hv2.toLp v):L2):𝓢'(R3, ℂ)) g:=by
    rw [Lp.toTemperedDistribution_apply];rfl
   rw [h1, fourierInvCLM_apply, ← Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
   refine integral_congr_ae ?_
   filter_upwards [hv2.coeFn_toLp] with ξ hξ
   rw [hξ,smul_eq_mul]
  have hR:(∫ ξ:R3, (𝓕⁻ g) ξ*v ξ) = ∫ x:R3, g x*F x:=by
   have hprod_int:Integrable (fun p:R3 × R3 =>
     Complex.exp (2*Real.pi*I*inner ℝ p.1 p.2)*(g p.2*v p.1)) (volume.prod volume):=by
    have hdom:Integrable (fun p:R3 × R3 => ‖v p.1‖*‖g p.2‖) (volume.prod volume) :=
     hv1.norm.mul_prod g.integrable.norm
    have hmeas:AEStronglyMeasurable (fun p:R3 × R3 =>
      Complex.exp (2*Real.pi*I*inner ℝ p.1 p.2)*(g p.2*v p.1)) (volume.prod volume) :=
     ((Complex.continuous_exp.comp (continuous_const.mul
      (continuous_ofReal.comp (continuous_fst.inner continuous_snd)))).aestronglyMeasurable.mul
      ((g.continuous.comp continuous_snd).aestronglyMeasurable.mul hv1.aestronglyMeasurable.comp_fst))
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    rw [norm_mul,norm_mul]
    have:(2*↑Real.pi*I*↑(inner ℝ p.1 p.2):ℂ) = ((2*Real.pi*inner ℝ p.1 p.2:ℝ):ℂ)*I:=by
     push_cast;ring
    rw [this,Complex.norm_exp_ofReal_mul_I,one_mul,mul_comm]
   have h1:(∫ ξ:R3, (𝓕⁻ g) ξ*v ξ) =
     ∫ ξ:R3, ∫ x:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*(g x*v ξ):=by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,real_inner_comm]
    push_cast;ring
   have h2:(∫ x:R3, g x*F x) =
     ∫ x:R3, ∫ ξ:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*(g x*v ξ):=by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp [F]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
   rw [h1,h2,integral_integral_swap hprod_int]
  rw [hL,hR,sub_self]
 filter_upwards [h_41 hw_loc hw_orth] with x hx
 exact sub_eq_zero.mp hx
private lemma approx_mul_fmOp_finRank
  {g h:R3 → ℂ} {Mg Mh:ℝ} (hMg:0 ≤ Mg) (hMh:0 ≤ Mh)
  (hg_m:AEStronglyMeasurable g volume) (hh_m:AEStronglyMeasurable h volume)
  (hg_bd:∀ x, ‖g x‖ ≤ Mg) (hh_bd:∀ ξ, ‖h ξ‖ ≤ Mh)
  (hg_van:∀ δ > 0, ∃ R > 0, ∀ x:R3, R ≤ ‖x‖ → ‖g x‖ ≤ δ)
  (hh_van:∀ δ > 0, ∃ S > 0, ∀ ξ:R3, S ≤ ‖ξ‖ → ‖h ξ‖ ≤ δ)
  {ε:ℝ} (hε:0 < ε) :
  ∃ (N:ℕ) (v:Fin N → L2) (w:Fin N → (L2 →L[ℂ] ℂ)),
   ‖(mulOp g hg_m hMg hg_bd).comp (fmOp h hh_m hMh hh_bd) -
    ∑ j:Fin N, (w j).smulRight (v j)‖ < ε:=by
 let T:L2 →L[ℂ] L2:=(mulOp g hg_m hMg hg_bd).comp (fmOp h hh_m hMh hh_bd)
 obtain ⟨R,hR_pos,hR_bd⟩:=hg_van (ε/(4*(Mh+1))) (by positivity)
 obtain ⟨S,hS_pos,hS_bd⟩:=hh_van (ε/(4*(Mg+1))) (by positivity)
 let gR:R3 → ℂ:=(ball (0:R3) R).indicator g
 let hS:R3 → ℂ:=(ball (0:R3) S).indicator h
 have hgR_m:AEStronglyMeasurable gR volume:=hg_m.indicator isOpen_ball.measurableSet
 have hhS_m:AEStronglyMeasurable hS volume:=hh_m.indicator isOpen_ball.measurableSet
 have hgR_bd:∀ x, ‖gR x‖ ≤ Mg:=fun x => by
  dsimp only [gR]
  by_cases hx:x ∈ ball (0:R3) R
  · rw [Set.indicator_of_mem hx];exact hg_bd x
  · rw [Set.indicator_of_notMem hx,norm_zero];exact hMg
 have hhS_bd:∀ ξ, ‖hS ξ‖ ≤ Mh:=fun ξ => by
  dsimp only [hS]
  by_cases hξ:ξ ∈ ball (0:R3) S
  · rw [Set.indicator_of_mem hξ];exact hh_bd ξ
  · rw [Set.indicator_of_notMem hξ,norm_zero];exact hMh
 let T1:L2 →L[ℂ] L2:=(mulOp gR hgR_m hMg hgR_bd).comp (fmOp h hh_m hMh hh_bd)
 let T2:L2 →L[ℂ] L2:=(mulOp gR hgR_m hMg hgR_bd).comp (fmOp hS hhS_m hMh hhS_bd)
 have hT_T1:‖T - T1‖ ≤ ε/4:=by
  have hdiff_eq:T - T1 = (mulOp (g - gR) (hg_m.sub hgR_m) (by positivity:0 ≤ ε/(4*(Mh+1)))
    (fun x => by
     by_cases hx:x ∈ ball (0:R3) R
     · simp [gR,hx];positivity
     ·
      simp only [Pi.sub_apply,gR,Set.indicator_of_notMem hx,sub_zero]
      exact hR_bd x (by simpa [mem_ball] using hx))).comp (fmOp h hh_m hMh hh_bd):=by
   ext1 u
   simp only [T,T1,sub_apply,ContinuousLinearMap.comp_apply]
   refine Lp.ext ?_
   filter_upwards [Lp.coeFn_sub (mulOp g hg_m hMg hg_bd (fmOp h hh_m hMh hh_bd u))
     (mulOp gR hgR_m hMg hgR_bd (fmOp h hh_m hMh hh_bd u)),
    h_42 g hg_m hMg hg_bd _, h_42 gR hgR_m hMg hgR_bd _,
    h_42 (g - gR) _ _ _ _] with x a1 a2 a3 a4
   rw [a1,Pi.sub_apply,a2,a3,a4,Pi.sub_apply];ring
  rw [hdiff_eq]
  calc
   ‖_‖ ≤ (ε/(4*(Mh+1)))*Mh :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
     (mul_le_mul (norm_mulOp_le _ _ _ _) (norm_fmOp_le _ _ _ _) (norm_nonneg _) (by positivity))
   _ ≤ (ε/(4*(Mh+1)))*(Mh+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   _ = ε/4:=by field_simp [(by linarith:Mh+1 ≠ 0)]
 have hT1_T2:‖T1 - T2‖ ≤ ε/4:=by
  have hdiff_eq:T1 - T2 = (mulOp gR hgR_m hMg hgR_bd).comp
    (fmOp (h - hS) (hh_m.sub hhS_m) (by positivity:0 ≤ ε/(4*(Mg+1)))
     (fun ξ => by
      by_cases hξ:ξ ∈ ball (0:R3) S
      · simp [hS,hξ];positivity
      ·
       simp only [Pi.sub_apply,hS,Set.indicator_of_notMem hξ,sub_zero]
       exact hS_bd ξ (by simpa [mem_ball] using hξ))):=by
   ext1 u
   simp only [T1,T2,sub_apply,ContinuousLinearMap.comp_apply,fmOp]
   rw [← map_sub (mulOp gR hgR_m hMg hgR_bd),← map_sub h_22]
   congr 2;refine Lp.ext ?_
   filter_upwards [Lp.coeFn_sub (mulOp h hh_m hMh hh_bd (h_0 u))
     (mulOp hS hhS_m hMh hhS_bd (h_0 u)),
    h_42 h hh_m hMh hh_bd _, h_42 hS hhS_m hMh hhS_bd _,
    h_42 (h - hS) _ _ _ _] with ξ a1 a2 a3 a4
   rw [a1,Pi.sub_apply,a2,a3,a4,Pi.sub_apply];ring
  rw [hdiff_eq]
  calc
   ‖_‖ ≤ Mg*(ε/(4*(Mg+1))) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
     (mul_le_mul (norm_mulOp_le _ _ _ _) (norm_fmOp_le _ _ _ _) (norm_nonneg _) hMg)
   _ ≤ (Mg+1)*(ε/(4*(Mg+1))):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   _ = ε/4:=by field_simp [(by linarith:Mg+1 ≠ 0)]
 let A:ℝ:=2*Real.pi*R*S
 have hA_pos:0 < A:=by dsimp [A];positivity
 have hvolR_fin:volume (ball (0:R3) R) < ⊤:=MeasureTheory.measure_ball_lt_top
 have hvolS_fin:volume (ball (0:R3) S) < ⊤:=MeasureTheory.measure_ball_lt_top
 let vR:ℝ:=sqrt (volume (ball (0:R3) R)).toReal
 let vS:ℝ:=sqrt (volume (ball (0:R3) S)).toReal
 let C_fac:ℝ:=(Mg*vR)*(Mh*vS)+1
 have hCfac_pos:0 < C_fac:=by dsimp [C_fac,vR,vS];positivity
 have hlim_tay:Tendsto (fun K:ℕ => A^K/(K.factorial:ℝ)*2*C_fac) atTop (𝓝 0):=by
  simpa using ((Real.summable_pow_div_factorial A).tendsto_atTop_zero.mul_const 2).mul_const C_fac
 obtain ⟨K1,hK1⟩:=(Metric.tendsto_atTop.mp hlim_tay (ε/4) (by positivity))
 obtain ⟨K2,hK2⟩:=exists_nat_gt (2*A)
 let K:ℕ:=max K1 K2
 have hK_half:A/((K.succ:ℕ):ℝ) ≤ 1/2:=by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1:2*A < (K:ℝ):=lt_of_lt_of_le hK2 (Nat.cast_le.mpr (le_max_right _ _))
  have h2:(K:ℝ) ≤ ((K.succ:ℕ):ℝ):=Nat.cast_le.mpr (Nat.le_succ K)
  linarith
 have hK_err:A^K/(K.factorial:ℝ)*2*C_fac < ε/4:=by
  have h:=hK1 K (le_max_left _ _)
  rw [dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h
  exact h
 let Idx:Type := Σ m:Fin K, (Fin m.1 → Fin 3)
 let eIdx:Idx ≃ Fin (Fintype.card Idx):=Fintype.equivFin Idx
 let vFn:Idx → R3 → ℂ:=fun p x =>
  ((2*Real.pi*I)^p.1.1/(p.1.1.factorial:ℂ))*gR x*∏ t:Fin p.1.1, (x (p.2 t):ℂ)
 have hv_mem:∀ p:Idx, MemLp (vFn p) 2 volume:=fun p => by
  have hconst:MemLp ((ball (0:R3) R).indicator
    (fun _:R3 => (((2*Real.pi)^p.1.1/(p.1.1.factorial:ℝ)*Mg*R^p.1.1:ℝ):ℂ))) 2 volume :=
   memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hvolR_fin.ne)
  have hmeas:AEStronglyMeasurable (vFn p) volume :=
   (aestronglyMeasurable_const.mul hgR_m).mul
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ =>
     (continuous_ofReal.comp ((EuclideanSpace.proj (p.2 t)).continuous)).aestronglyMeasurable)
  refine hconst.mono hmeas (ae_of_all _ fun x => ?_)
  by_cases hx:x ∈ ball (0:R3) R
  ·
   rw [Set.indicator_of_mem hx,norm_real,norm_of_nonneg (by positivity)]
   dsimp [vFn]
   rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_prod,
    Complex.norm_I, mul_one, norm_real, norm_of_nonneg pi_pos.le,
    Complex.norm_natCast]
   have h2n:‖(2:ℂ)‖ = 2:=by norm_num
   rw [h2n]
   have hprod_le:∏ t:Fin p.1.1, ‖(x (p.2 t):ℂ)‖ ≤ R^p.1.1:=by
    calc
     ∏ t:Fin p.1.1, ‖(x (p.2 t):ℂ)‖ ≤ ∏ _t:Fin p.1.1, R :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => by
       rw [norm_real]
       have hlt:‖x‖ < R:=by simpa [mem_ball] using hx
       exact (PiLp.norm_apply_le x (p.2 t)).trans hlt.le
     _ = R^p.1.1:=by simp
   have h1:(2*Real.pi)^p.1.1/(p.1.1.factorial:ℝ)*‖gR x‖ ≤
     (2*Real.pi)^p.1.1/(p.1.1.factorial:ℝ)*Mg :=
    mul_le_mul_of_nonneg_left (hgR_bd x) (by positivity)
   exact mul_le_mul h1 hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · simp [vFn,gR,hx]
 let wFn:Idx → R3 → ℂ:=fun p ξ => hS ξ*∏ t:Fin p.1.1, (ξ (p.2 t):ℂ)
 have hw_mem:∀ p:Idx, MemLp (wFn p) 2 volume:=fun p => by
  have hconst:MemLp ((ball (0:R3) S).indicator (fun _:R3 => ((Mh*S^p.1.1:ℝ):ℂ))) 2 volume :=
   memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hvolS_fin.ne)
  have hmeas:AEStronglyMeasurable (wFn p) volume :=
   hhS_m.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ =>
    (continuous_ofReal.comp ((EuclideanSpace.proj (p.2 t)).continuous)).aestronglyMeasurable)
  refine hconst.mono hmeas (ae_of_all _ fun ξ => ?_)
  by_cases hξ:ξ ∈ ball (0:R3) S
  ·
   rw [Set.indicator_of_mem hξ,norm_real,norm_of_nonneg (by positivity)]
   dsimp [wFn];rw [norm_mul,norm_prod]
   have hprod_le:∏ t:Fin p.1.1, ‖(ξ (p.2 t):ℂ)‖ ≤ S^p.1.1:=by
    calc
     ∏ t:Fin p.1.1, ‖(ξ (p.2 t):ℂ)‖ ≤ ∏ _t:Fin p.1.1, S :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => by
       rw [norm_real]
       have hlt:‖ξ‖ < S:=by simpa [mem_ball] using hξ
       exact (PiLp.norm_apply_le ξ (p.2 t)).trans hlt.le
     _ = S^p.1.1:=by simp
   exact mul_le_mul (hhS_bd ξ) hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMh
  · simp [wFn,hS,hξ]
 let wCLM:Idx → (L2 →L[ℂ] ℂ):=fun p =>
  LinearMap.mkContinuous
   {
    toFun:=fun u => ∫ ξ:R3, wFn p ξ*(h_0 u:R3 → ℂ) ξ
    map_add':=fun u1 u2 => by
     rw [map_add h_0]
     have h1:=h_7 (hw_mem p) (Lp.memLp (h_0 u1))
     have h2:=h_7 (hw_mem p) (Lp.memLp (h_0 u2))
     rw [← integral_add h1 h2]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_add (h_0 u1) (h_0 u2)] with ξ hξ
     rw [hξ,Pi.add_apply,mul_add]
    map_smul':=fun c u => by
     rw [map_smul h_0,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
     refine integral_congr_ae ?_
     filter_upwards [Lp.coeFn_smul c (h_0 u)] with ξ hξ
     rw [hξ,Pi.smul_apply,smul_eq_mul];ring }
   ‖(hw_mem p).toLp (wFn p)‖
   (fun u => by
    have h:=h_37 (hw_mem p) (Lp.memLp (h_0 u))
    simpa [Lp.toLp_coeFn,h_30] using h)
 let vVec:Fin (Fintype.card Idx) → L2:=fun j => (hv_mem (eIdx.symm j)).toLp (vFn (eIdx.symm j))
 let wVec:Fin (Fintype.card Idx) → (L2 →L[ℂ] ℂ):=fun j => wCLM (eIdx.symm j)
 let Fop:L2 →L[ℂ] L2:=∑ j:Fin (Fintype.card Idx), (wVec j).smulRight (vVec j)
 have hT2_F:‖T2 - Fop‖ < ε/4:=by
  have hle:‖T2 - Fop‖ ≤ A^K/(K.factorial:ℝ)*2*C_fac:=by
   refine opNorm_le_bound _ (by positivity) fun u => ?_
   let hFu:R3 → ℂ:=fun ξ => hS ξ*(h_0 u:R3 → ℂ) ξ
   have hhFu_mem2:MemLp hFu 2 volume:=h_25 hMh hhS_m hhS_bd (Lp.memLp (h_0 u))
   have hhS_mem2:MemLp hS 2 volume:=by
    have hconst:MemLp ((ball (0:R3) S).indicator (fun _:R3 => (Mh:ℂ))) 2 volume :=
     memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hvolS_fin.ne)
    refine hconst.mono hhS_m (ae_of_all _ fun ξ => ?_)
    by_cases hξ:ξ ∈ ball (0:R3) S
    · rw [Set.indicator_of_mem hξ,norm_real,norm_of_nonneg hMh];exact hhS_bd ξ
    · simp [hS,hξ]
   have hhFu_int:Integrable hFu volume:=h_7 hhS_mem2 (Lp.memLp (h_0 u))
   have hT2u_ae:(T2 u:R3 → ℂ) =ᵐ[volume]
     fun x => gR x*∫ ξ:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ:=by
    have hinv:(h_22 (mulOp hS hhS_m hMh hhS_bd (h_0 u)):R3 → ℂ) =ᵐ[volume]
      fun x => ∫ ξ:R3, Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ:=by
     have heq:mulOp hS hhS_m hMh hhS_bd (h_0 u) = hhFu_mem2.toLp hFu:=rfl
     rw [heq];exact fourierInv_L2_eq_integral hhFu_int hhFu_mem2
    filter_upwards [h_42 gR hgR_m hMg hgR_bd _,hinv] with x h1 h2
    change (mulOp gR hgR_m hMg hgR_bd (h_22 (mulOp hS hhS_m hMh hhS_bd (h_0 u))):R3 → ℂ) x = _
    rw [h1,h2]
   let P_tay:R3 → R3 → ℂ:=fun x ξ =>
    ∑ m ∈ Finset.range K, (2*Real.pi*I*(inner ℝ ξ x:ℂ))^m/(m.factorial:ℂ)
   have hFopu_ae:(Fop u:R3 → ℂ) =ᵐ[volume]
     fun x => gR x*∫ ξ:R3, P_tay x ξ*hFu ξ:=by
    have hsum1:(Fop u:R3 → ℂ) =ᵐ[volume]
      fun x => ∑ p:Idx, wCLM p u*vFn p x:=by
     have h1:Fop u = ∑ p:Idx, (wCLM p u) • (hv_mem p).toLp (vFn p):=by
      dsimp [Fop,vVec,wVec]
      rw [FunLike.coe_sum,Finset.sum_apply]
      exact Fintype.sum_equiv eIdx.symm _ _ fun j => rfl
     rw [h1]
     have hae_all:∀ p:Idx, (((wCLM p u) • (hv_mem p).toLp (vFn p):L2):R3 → ℂ) =ᵐ[volume]
       fun x => wCLM p u*vFn p x:=fun p => by
      filter_upwards [Lp.coeFn_smul (wCLM p u) ((hv_mem p).toLp (vFn p)),(hv_mem p).coeFn_toLp] with x a1 a2
      rw [a1,Pi.smul_apply,a2,smul_eq_mul]
     filter_upwards [coeFn_finset_sum Finset.univ (fun p:Idx => (wCLM p u) • (hv_mem p).toLp (vFn p)),
      ae_all_iff.mpr hae_all] with x hx1 hx2
     rw [hx1];exact Finset.sum_congr rfl fun p _ => hx2 p
    filter_upwards [hsum1] with x hx
    rw [hx]
    have hP_exp:∀ ξ:R3, P_tay x ξ*hFu ξ =
      ∑ p:Idx, (((2*Real.pi*I)^p.1.1/(p.1.1.factorial:ℂ)) *
       (∏ t:Fin p.1.1, (x (p.2 t):ℂ)))*(wFn p ξ*(h_0 u:R3 → ℂ) ξ):=fun ξ => by
     dsimp [P_tay]
     rw [Finset.sum_mul, (Fin.sum_univ_eq_sum_range (fun m =>
      (2*Real.pi*I*(inner ℝ ξ x:ℂ))^m/(m.factorial:ℂ)*hFu ξ) K).symm,
      Fintype.sum_sigma]
     refine Finset.sum_congr rfl fun m _ => ?_
     have hinner_eq:(inner ℝ ξ x:ℂ) = ∑ j:Fin 3, (ξ j:ℂ)*(x j:ℂ):=by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,mul_comm]
     rw [mul_pow,hinner_eq,Fintype.sum_pow,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
     refine Finset.sum_congr rfl fun s _ => ?_
     rw [Finset.prod_mul_distrib];dsimp [wFn,hFu];ring
    have hi_p:∀ p:Idx, Integrable (fun ξ:R3 =>
      (((2*Real.pi*I)^p.1.1/(p.1.1.factorial:ℂ)) *
       (∏ t:Fin p.1.1, (x (p.2 t):ℂ)))*(wFn p ξ*(h_0 u:R3 → ℂ) ξ)) volume:=fun p =>
     (h_7 (hw_mem p) (Lp.memLp (h_0 u))).const_mul _
    simp_rw [hP_exp]
    rw [integral_finsetSum Finset.univ fun p _ => hi_p p,Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul];dsimp [wCLM,vFn];ring
   have hdiff_pt:∀ᵐ x ∂volume,
     ‖((T2 - Fop) u:R3 → ℂ) x‖ ≤
      (A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖)*‖gR x‖:=by
    filter_upwards [Lp.coeFn_sub (T2 u) (Fop u),hT2u_ae,hFopu_ae] with x hsub h1 h2
    change ‖(T2 u - Fop u:L2) x‖ ≤ _
    rw [hsub,Pi.sub_apply,h1,h2]
    by_cases hx:x ∈ ball (0:R3) R
    ·
     have hx_lt:‖x‖ < R:=by simpa [mem_ball] using hx
     rw [← mul_sub,norm_mul]
     have hi_exp:Integrable (fun ξ:R3 => Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ) volume:=by
      refine hhFu_int.norm.mono'
       ((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
        hhFu_int.aestronglyMeasurable)
       (ae_of_all _ fun ξ => ?_)
      rw [norm_mul]
      have:(2*↑Real.pi*I*↑(inner ℝ ξ x):ℂ) = ((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*I:=by
       push_cast;ring
      rw [this,Complex.norm_exp_ofReal_mul_I,one_mul]
     have hi_P:Integrable (fun ξ:R3 => P_tay x ξ*hFu ξ) volume:=by
      have h1':Integrable (fun ξ:R3 => ∑ m ∈ Finset.range K,
        ((2*Real.pi*I*(inner ℝ ξ x:ℂ))^m/(m.factorial:ℂ))*hFu ξ) volume:=by
       refine integrable_finsetSum _ fun m _ => ?_
       have hP_bd:∀ ξ:R3, ‖((2*Real.pi*I*(inner ℝ ξ x:ℂ))^m/(m.factorial:ℂ))*hFu ξ‖ ≤
         (A^m/(m.factorial:ℝ))*‖hFu ξ‖:=fun ξ => by
        by_cases hξ:ξ ∈ ball (0:R3) S
        ·
         have hξ_lt:‖ξ‖ < S:=by simpa [mem_ball] using hξ
         rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
         refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ m)
          (Nat.cast_nonneg _)) (norm_nonneg _)
         have h2π:‖(2:ℂ)*↑Real.pi*I*↑(inner ℝ ξ x)‖ = 2*Real.pi * |inner ℝ ξ x| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_real,
           norm_real, norm_of_nonneg pi_pos.le, norm_eq_abs];norm_num
         rw [h2π]
         have hcs : |inner ℝ ξ x| ≤ R*S :=
          (abs_real_inner_le_norm ξ x).trans (by nlinarith [norm_nonneg ξ,norm_nonneg x])
         dsimp [A];nlinarith [pi_pos]
        · simp [hFu,hS,hξ]
       exact (hhFu_int.norm.const_mul (A^m/(m.factorial:ℝ))).mono'
        ((((continuous_const.mul (continuous_ofReal.comp
         (continuous_id.inner continuous_const))).pow m).div_const _).aestronglyMeasurable.mul
         hhFu_int.aestronglyMeasurable)
        (ae_of_all _ hP_bd)
      exact h1'.congr (ae_of_all _ fun ξ => by dsimp [P_tay];rw [Finset.sum_mul])
     rw [← integral_sub hi_exp hi_P]
     have hint_le:‖∫ ξ:R3, (Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ - P_tay x ξ*hFu ξ)‖ ≤
       A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖:=by
      have hrem_int:Integrable (fun ξ:R3 =>
        (A^K/(K.factorial:ℝ)*2)*(‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖)) volume :=
       (hhFu_int.norm.congr (ae_of_all _ fun ξ => by dsimp [hFu];exact norm_mul _ _)).const_mul _
      have h1':‖∫ ξ:R3, (Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ - P_tay x ξ*hFu ξ)‖ ≤
        ∫ ξ:R3, (A^K/(K.factorial:ℝ)*2)*(‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖):=by
       refine (norm_integral_le_integral_norm _).trans (integral_mono (hi_exp.sub hi_P).norm hrem_int fun ξ => ?_)
       rw [← sub_mul,norm_mul]
       by_cases hξ:ξ ∈ ball (0:R3) S
       ·
        have hξ_lt:‖ξ‖ < S:=by simpa [mem_ball] using hξ
        have hz_le:‖(2*↑Real.pi*I*(inner ℝ ξ x:ℂ):ℂ)‖ ≤ A:=by
         have h2π:‖(2:ℂ)*↑Real.pi*I*↑(inner ℝ ξ x)‖ = 2*Real.pi * |inner ℝ ξ x| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_real,
           norm_real, norm_of_nonneg pi_pos.le, norm_eq_abs];norm_num
         rw [h2π]
         have hcs : |inner ℝ ξ x| ≤ R*S :=
          (abs_real_inner_le_norm ξ x).trans (by nlinarith [norm_nonneg ξ,norm_nonneg x])
         dsimp [A];nlinarith [pi_pos]
        have hhalf:‖(2*↑Real.pi*I*(inner ℝ ξ x:ℂ):ℂ)‖/((K.succ:ℕ):ℝ) ≤ 1/2 :=
         (div_le_div_of_nonneg_right hz_le (by positivity)).trans hK_half
        have htb:=Complex.exp_bound' hhalf
        have htb':‖Complex.exp (2*↑Real.pi*I*(inner ℝ ξ x:ℂ)) - P_tay x ξ‖ ≤
          A^K/(K.factorial:ℝ)*2 :=
         htb.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz_le K) (Nat.cast_nonneg _))
          (by norm_num))
        dsimp [hFu];rw [norm_mul]
        exact mul_le_mul_of_nonneg_right htb' (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       · simp [hFu,hS,hξ]
      rw [integral_const_mul] at h1'
      have hcs_u:∫ ξ:R3, ‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖ ≤ (Mh*vS)*‖u‖:=by
       have hS_norm:‖hhS_mem2.toLp hS‖ ≤ Mh*vS:=by
        rw [h_8 hhS_mem2]
        have hle_s:∫ ξ:R3, ‖hS ξ‖^2 ≤ Mh^2*(volume (ball (0:R3) S)).toReal:=by
         have h1s:∫ ξ:R3, ‖hS ξ‖^2 ≤
           ∫ ξ:R3, (ball (0:R3) S).indicator (fun _:R3 => Mh^2) ξ:=by
          refine integral_mono (h_1 hhS_mem2)
           ((integrableOn_const hvolS_fin.ne).integrable_indicator isOpen_ball.measurableSet) fun ξ => ?_
          by_cases hξ:ξ ∈ ball (0:R3) S
          · rw [Set.indicator_of_mem hξ];exact pow_le_pow_left₀ (norm_nonneg _) (hhS_bd ξ) 2
          · simp [hS,hξ]
         rw [integral_indicator isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul] at h1s
         have:(volume.real (ball (0:R3) S))*Mh^2 = Mh^2*(volume (ball (0:R3) S)).toReal:=by
          rw [Measure.real,mul_comm]
         linarith
        calc
         sqrt (∫ ξ:R3, ‖hS ξ‖^2) ≤ sqrt (Mh^2*(volume (ball (0:R3) S)).toReal) :=
          Real.sqrt_le_sqrt hle_s
         _ = Mh*vS:=by rw [Real.sqrt_mul (sq_nonneg Mh),Real.sqrt_sq hMh]
       have hnhS:MemLp (fun ξ:R3 => (‖hS ξ‖:ℂ)) 2 volume :=
        hhS_mem2.mono (continuous_ofReal.comp_aestronglyMeasurable hhS_mem2.aestronglyMeasurable.norm)
         (ae_of_all _ fun ξ => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
       have hnhFu:MemLp (fun ξ:R3 => (‖(h_0 u:R3 → ℂ) ξ‖:ℂ)) 2 volume :=
        (Lp.memLp (h_0 u)).mono
         (continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp (h_0 u)).aestronglyMeasurable.norm)
         (ae_of_all _ fun ξ => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
       have hcs':=h_37 hnhS hnhFu
       have hint_real:Integrable (fun ξ:R3 => ‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖) volume :=
        hhFu_int.norm.congr (ae_of_all _ fun ξ => by dsimp [hFu];exact norm_mul _ _)
       have heq_int:‖∫ ξ:R3, (‖hS ξ‖:ℂ)*(‖(h_0 u:R3 → ℂ) ξ‖:ℂ)‖ =
         ∫ ξ:R3, ‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖:=by
        have hfun:(fun ξ:R3 => (‖hS ξ‖:ℂ)*(‖(h_0 u:R3 → ℂ) ξ‖:ℂ)) =
          fun ξ:R3 => Complex.ofRealCLM (‖hS ξ‖*‖(h_0 u:R3 → ℂ) ξ‖):=by
         ext ξ;simp
        rw [hfun,ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real]
        simp [norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
       rw [heq_int] at hcs'
       have hn1:‖hnhS.toLp (fun ξ:R3 => (‖hS ξ‖:ℂ))‖ = ‖hhS_mem2.toLp hS‖:=by
        rw [h_8,h_8];congr 1
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only;rw [norm_real,norm_of_nonneg (norm_nonneg _)]
       have hn2:‖hnhFu.toLp (fun ξ:R3 => (‖(h_0 u:R3 → ℂ) ξ‖:ℂ))‖ = ‖u‖:=by
        have hu_eq:‖h_0 u‖ = sqrt (∫ ξ:R3, ‖(h_0 u:R3 → ℂ) ξ‖^2):=by
         have h1:=h_8 (Lp.memLp (h_0 u))
         rwa [Lp.toLp_coeFn] at h1
        rw [h_8,← h_30 u,hu_eq]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        dsimp only;rw [norm_real,norm_of_nonneg (norm_nonneg _)]
       rw [hn1,hn2] at hcs'
       exact hcs'.trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg u))
      calc
       _ ≤ (A^K/(K.factorial:ℝ)*2)*((Mh*vS)*‖u‖) :=
        h1'.trans (mul_le_mul_of_nonneg_left hcs_u (by positivity))
       _ = A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖:=by ring
     calc
      ‖gR x‖*‖∫ ξ:R3, (Complex.exp (2*Real.pi*I*inner ℝ ξ x)*hFu ξ - P_tay x ξ*hFu ξ)‖
       ≤ ‖gR x‖*(A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖) :=
        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
      _ = (A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖)*‖gR x‖:=mul_comm _ _
    · simp [gR,hx]
   have hgR_mem2:MemLp gR 2 volume:=by
    have hconst:MemLp ((ball (0:R3) R).indicator (fun _:R3 => (Mg:ℂ))) 2 volume :=
     memLp_indicator_const 2 isOpen_ball.measurableSet _ (Or.inr hvolR_fin.ne)
    refine hconst.mono hgR_m (ae_of_all _ fun x => ?_)
    by_cases hx:x ∈ ball (0:R3) R
    · rw [Set.indicator_of_mem hx,norm_real,norm_of_nonneg hMg];exact hgR_bd x
    · simp [gR,hx]
   have hgR_norm:‖hgR_mem2.toLp gR‖ ≤ Mg*vR:=by
    rw [h_8 hgR_mem2]
    have hle_r:∫ x:R3, ‖gR x‖^2 ≤ Mg^2*(volume (ball (0:R3) R)).toReal:=by
     have h1r:∫ x:R3, ‖gR x‖^2 ≤
       ∫ x:R3, (ball (0:R3) R).indicator (fun _:R3 => Mg^2) x:=by
      refine integral_mono (h_1 hgR_mem2)
       ((integrableOn_const hvolR_fin.ne).integrable_indicator isOpen_ball.measurableSet) fun x => ?_
      by_cases hx:x ∈ ball (0:R3) R
      · rw [Set.indicator_of_mem hx];exact pow_le_pow_left₀ (norm_nonneg _) (hgR_bd x) 2
      · simp [gR,hx]
     rw [integral_indicator isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul] at h1r
     have:(volume.real (ball (0:R3) R))*Mg^2 = Mg^2*(volume (ball (0:R3) R)).toReal:=by
      rw [Measure.real,mul_comm]
     linarith
    calc
     sqrt (∫ x:R3, ‖gR x‖^2) ≤ sqrt (Mg^2*(volume (ball (0:R3) R)).toReal) :=
      Real.sqrt_le_sqrt hle_r
     _ = Mg*vR:=by rw [Real.sqrt_mul (sq_nonneg Mg),Real.sqrt_sq hMg]
   let c_err:ℝ:=A^K/(K.factorial:ℝ)*2*(Mh*vS)*‖u‖
   have hc_nn:0 ≤ c_err:=by dsimp [c_err,vS];positivity
   have hsq_le:∫ x:R3, ‖((T2 - Fop) u:R3 → ℂ) x‖^2 ≤ c_err^2*∫ x:R3, ‖gR x‖^2:=by
    rw [← integral_const_mul]
    refine integral_mono_ae (h_1 (Lp.memLp _))
     ((h_1 hgR_mem2).const_mul (c_err^2)) ?_
    filter_upwards [hdiff_pt] with x hx
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [mul_pow] at hsq
   have hn_eq:‖(T2 - Fop) u‖ = sqrt (∫ x:R3, ‖((T2 - Fop) u:R3 → ℂ) x‖^2):=by
    have h1:=h_8 (Lp.memLp ((T2 - Fop) u))
    rwa [Lp.toLp_coeFn] at h1
   rw [hn_eq]
   calc
    sqrt (∫ x:R3, ‖((T2 - Fop) u:R3 → ℂ) x‖^2)
     ≤ sqrt (c_err^2*∫ x:R3, ‖gR x‖^2):=Real.sqrt_le_sqrt hsq_le
    _ = c_err*‖hgR_mem2.toLp gR‖:=by
      rw [Real.sqrt_mul (sq_nonneg c_err),Real.sqrt_sq hc_nn,h_8 hgR_mem2]
    _ ≤ c_err*(Mg*vR):=mul_le_mul_of_nonneg_left hgR_norm hc_nn
    _ = A^K/(K.factorial:ℝ)*2*((Mg*vR)*(Mh*vS))*‖u‖:=by dsimp [c_err];ring
    _ ≤ A^K/(K.factorial:ℝ)*2*C_fac*‖u‖:=by
      have hle_c:(Mg*vR)*(Mh*vS) ≤ C_fac:=by dsimp [C_fac];linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_c (by positivity)) (norm_nonneg u)
  exact lt_of_le_of_lt hle hK_err
 refine ⟨Fintype.card Idx,vVec,wVec,?_⟩
 change ‖T - Fop‖ < ε
 have htri:T - Fop = (T - T1)+(T1 - T2)+(T2 - Fop):=by abel
 calc
  ‖T - Fop‖ ≤ ‖T - T1‖+‖T1 - T2‖+‖T2 - Fop‖:=by
   rw [htri]
   exact (norm_add_le ((T - T1)+(T1 - T2)) (T2 - Fop)).trans
    (add_le_add (norm_add_le (T - T1) (T1 - T2)) le_rfl)
  _ < ε/4+ε/4+ε/4:=by linarith
  _ < ε:=by linarith
private def h_65 (R E:ℝ):Set L2 :=
 {
  g:L2 |
  (∀ᵐ x ∂volume, 0 ≤ ((g:R3 → ℂ) x).re ∧ ((g:R3 → ℂ) x).im = 0) ∧
  (∀ᵐ x ∂volume, R ≤ ‖x‖ → (g:R3 → ℂ) x = 0) ∧
  lp52NormSq g = 1 ∧
  h_49 g ≤ ofReal E }
private lemma isCompact_sublevelSet {R E:ℝ} (hR:0 < R) (hE:0 < E) :
  IsCompact (h_65 R E):=by
 rw [isCompact_iff_totallyBounded_isComplete]
 refine ⟨?_,IsClosed.isComplete ?_⟩
 ·
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let g_cut:R3 → ℂ:=(ball (0:R3) R).indicator (fun _ => (1:ℂ))
  have hg_m:AEStronglyMeasurable g_cut volume :=
   aestronglyMeasurable_const.indicator isOpen_ball.measurableSet
  have hg_bd:∀ x:R3, ‖g_cut x‖ ≤ 1:=fun x => by
   dsimp [g_cut];by_cases hx:x ∈ ball (0:R3) R <;> simp [hx]
  have hg_van:∀ δ > 0, ∃ R' > 0, ∀ x:R3, R' ≤ ‖x‖ → ‖g_cut x‖ ≤ δ:=fun δ hδ =>
   ⟨R, hR, fun x hx => by
    have hnot:x ∉ ball (0:R3) R:=by simpa [mem_ball] using not_lt.mpr hx
    simp [g_cut,hnot,hδ.le]⟩
  let h_mult:R3 → ℂ:=fun ξ => (((4*Real.pi^2*‖ξ‖^2+1)^(-(1:ℝ)/4):ℝ):ℂ)
  have hh_cont:Continuous h_mult :=
   continuous_ofReal.comp
    ((by fun_prop:Continuous fun ξ:R3 => 4*Real.pi^2*‖ξ‖^2+1).rpow_const
     fun ξ => Or.inl (by positivity:(4*Real.pi^2*‖ξ‖^2+1) ≠ 0))
  have hh_bd:∀ ξ:R3, ‖h_mult ξ‖ ≤ 1:=fun ξ => by
   dsimp [h_mult]
   rw [norm_real, norm_of_nonneg (by positivity),
    show -(1:ℝ)/4 = -((1:ℝ)/4) by ring, rpow_neg (by positivity)]
   exact inv_le_one_of_one_le₀ (one_le_rpow (le_add_of_nonneg_left (by positivity:(0:ℝ) ≤ 4*Real.pi^2*‖ξ‖^2)) (by norm_num))
  have hh_van:∀ δ > 0, ∃ S > 0, ∀ ξ:R3, S ≤ ‖ξ‖ → ‖h_mult ξ‖ ≤ δ:=fun δ hδ => by
   let S:ℝ:=max 1 (δ^(-2:ℝ))
   refine ⟨S,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun ξ hξ => ?_⟩
   dsimp [h_mult]
   rw [norm_real, norm_of_nonneg (by positivity),
    show -(1:ℝ)/4 = -((1:ℝ)/4) by ring, rpow_neg (by positivity)]
   have hge1:δ^(-4:ℝ) ≤ 4*Real.pi^2*‖ξ‖^2+1:=by
    have hδ2:δ^(-2:ℝ) ≤ ‖ξ‖:=(le_max_right _ _).trans hξ
    have hsq:(δ^(-2:ℝ))^(2:ℝ) ≤ ‖ξ‖^(2:ℝ) :=
     rpow_le_rpow (by positivity) hδ2 (by norm_num)
    rw [← rpow_mul hδ.le,show (-2:ℝ)*2 = -4 by norm_num,rpow_two] at hsq
    have hpi:(1:ℝ) ≤ 4*Real.pi^2:=by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖ξ‖]
   have hpow:=rpow_le_rpow (by positivity) hge1 (by norm_num:(0:ℝ) ≤ 1/4)
   rw [← rpow_mul hδ.le,show (-4:ℝ)*(1/4) = -1 by norm_num,rpow_neg_one] at hpow
   exact (inv_anti₀ (inv_pos.mpr hδ) hpow).trans (by rw [inv_inv])
  let T:L2 →L[ℂ] L2:=(mulOp g_cut hg_m zero_le_one hg_bd).comp (fmOp h_mult hh_cont.aestronglyMeasurable zero_le_one hh_bd)
  obtain ⟨N,v,w,hTF⟩:=approx_mul_fmOp_finRank zero_le_one zero_le_one
   hg_m hh_cont.aestronglyMeasurable hg_bd hh_bd hg_van hh_van
   (ε := ε/(4*(sqrt E+1))) (by positivity)
  let Fop:L2 →L[ℂ] L2:=∑ j:Fin N, (w j).smulRight (v j)
  let Bbox:Set (Fin N → ℂ):=Set.pi univ fun j => closedBall (0:ℂ) (‖w j‖*sqrt E)
  have hB_cpt:IsCompact Bbox :=
   isCompact_univ_pi fun j => isCompact_closedBall (0:ℂ) (‖w j‖*sqrt E)
  let linMap:(Fin N → ℂ) → L2:=fun c => ∑ j:Fin N, c j • v j
  have hlin_cont:Continuous linMap :=
   continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hImg_tb:TotallyBounded (linMap '' Bbox):=(hB_cpt.image hlin_cont).totallyBounded
  obtain ⟨t,ht_fin,ht_cov⟩:=Metric.totallyBounded_iff.mp hImg_tb (ε/2) (by positivity)
  refine ⟨t,ht_fin,fun g hg => ?_⟩
  rcases hg with ⟨_,hsupp,_,hEnn⟩
  have hg_H:MemHHalf g:=(h_16 g).mpr (hEnn.trans_lt ofReal_lt_top)
  have hg_E:hHalfEnergy g ≤ E:=by
   rw [h_20 hg_H]
   exact (toReal_mono ENNReal.ofReal_ne_top hEnn).trans (by rw [toReal_ofReal hE.le])
  let wFn:R3 → ℂ:=fun ξ => (((4*Real.pi^2*‖ξ‖^2+1)^((1:ℝ)/4):ℝ):ℂ)*(h_0 g:R3 → ℂ) ξ
  have hw_sq:∀ ξ:R3, ‖wFn ξ‖^2 = sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 g:R3 → ℂ) ξ‖^2:=fun ξ => by
   dsimp [wFn]
   rw [norm_mul, mul_pow, norm_real, norm_of_nonneg (by positivity),
    ← rpow_natCast, ← rpow_mul (by positivity)]
   have h2:(1:ℝ)/4*(2:ℕ) = 1/2:=by norm_num
   rw [h2,← sqrt_eq_rpow]
  have hw_mem:MemLp wFn 2 volume:=by
   refine h_17
    ((continuous_ofReal.comp
     ((by fun_prop:Continuous fun ξ:R3 => 4*Real.pi^2*‖ξ‖^2+1).rpow_const fun _ => Or.inr (by norm_num))).aestronglyMeasurable.mul
     (Lp.memLp (h_0 g)).aestronglyMeasurable) ?_
   rw [MemHHalf,← h_21] at hg_H
   exact hg_H.congr (ae_of_all _ fun ξ => (hw_sq ξ).symm)
  let u:L2:=h_22 (hw_mem.toLp wFn)
  have hu_norm:‖u‖ ≤ sqrt E:=by
   dsimp [u];rw [h_64,h_8 hw_mem]
   refine Real.sqrt_le_sqrt ?_
   have heq:(∫ ξ:R3, ‖wFn ξ‖^2) = hHalfEnergy g:=by
    dsimp [hHalfEnergy];rw [← h_21];exact integral_congr_ae (ae_of_all _ hw_sq)
   rw [heq];exact hg_E
  have hTu:T u = g:=by
   have hfm:fmOp h_mult hh_cont.aestronglyMeasurable zero_le_one hh_bd u = g:=by
    dsimp [fmOp,u];rw [h_63]
    have hmul:mulOp h_mult hh_cont.aestronglyMeasurable zero_le_one hh_bd (hw_mem.toLp wFn) = h_0 g:=by
     refine Lp.ext ?_
     filter_upwards [h_42 h_mult hh_cont.aestronglyMeasurable zero_le_one hh_bd (hw_mem.toLp wFn),
      hw_mem.coeFn_toLp] with ξ h1 h2
     rw [h1,h2];dsimp [h_mult,wFn]
     rw [← mul_assoc,← Complex.ofReal_mul,← rpow_add (by positivity)]
     norm_num
    rw [hmul,h_44]
   change mulOp g_cut hg_m zero_le_one hg_bd (fmOp h_mult hh_cont.aestronglyMeasurable zero_le_one hh_bd u) = g
   rw [hfm]
   refine Lp.ext ?_
   filter_upwards [h_42 g_cut hg_m zero_le_one hg_bd g,hsupp] with x h1 h2
   rw [h1]
   by_cases hx:x ∈ ball (0:R3) R
   · simp [g_cut,hx]
   ·
    have hge:R ≤ ‖x‖:=by simpa [mem_ball] using hx
    simp [g_cut,hx,h2 hge]
  have hFu_mem:Fop u ∈ linMap '' Bbox:=by
   refine ⟨fun j => w j u,fun j _ => ?_,?_⟩
   ·
    rw [mem_closedBall,dist_zero_right]
    exact (ContinuousLinearMap.le_opNorm (w j) u).trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _))
   · dsimp [linMap,Fop];rw [FunLike.coe_sum,Finset.sum_apply];rfl
  obtain ⟨y,hy_t,hy_ball⟩:=mem_iUnion₂.mp (ht_cov hFu_mem)
  refine mem_iUnion₂.mpr ⟨y,hy_t,?_⟩
  rw [mem_ball] at hy_ball ⊢
  have hdist_TF:dist g (Fop u) < ε/2:=by
   rw [← hTu,dist_eq_norm,← sub_apply]
   calc
    ‖(T - Fop) u‖ ≤ ‖T - Fop‖*‖u‖:=ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖T - Fop‖*(sqrt E+1):=mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε/(4*(sqrt E+1)))*(sqrt E+1) :=
      mul_lt_mul_of_pos_right hTF (by positivity)
    _ = ε/4:=by field_simp [(by positivity:sqrt E+1 ≠ 0)]
    _ < ε/2:=by linarith
  exact (dist_triangle g (Fop u) y).trans_lt (by linarith)
 ·
  rw [← isSeqClosed_iff_isClosed]
  intro gn g hgn hlim
  have hmeas_lim:TendstoInMeasure volume (fun n => (gn n:R3 → ℂ)) atTop (g:R3 → ℂ):=by
   refine tendstoInMeasure_of_tendsto_eLpNorm (p:=2) (by norm_num)
    (fun n => (Lp.memLp (gn n)).aestronglyMeasurable) (Lp.memLp g).aestronglyMeasurable ?_
   have hnorm0:Tendsto (fun n => ‖gn n - g‖) atTop (𝓝 0):=by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
   have heq:(fun n => eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) 2 volume) = fun n => ofReal ‖gn n - g‖:=by
    ext n
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub (gn n) g), Lp.norm_def,
     ofReal_toReal (Lp.eLpNorm_ne_top (gn n - g))]
   rw [heq]
   have h1:Tendsto (fun n => ofReal ‖gn n - g‖) atTop (𝓝 (ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
   rwa [ofReal_zero] at h1
  obtain ⟨ns,hns_mono,hns_ae⟩:=hmeas_lim.exists_seq_tendsto_ae
  have hnonneg:∀ᵐ x ∂volume, 0 ≤ ((g:R3 → ℂ) x).re ∧ ((g:R3 → ℂ) x).im = 0:=by
   have hall:=ae_all_iff.mpr fun k => (hgn (ns k)).1
   filter_upwards [hall,hns_ae] with x hx hlimx
   refine ⟨ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hlimx)
     (Eventually.of_forall fun k => (hx k).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlimx)
     ((tendsto_const_nhds (x:=(0:ℝ))).congr fun k => (hx k).2.symm)⟩
  have hsupp:∀ᵐ x ∂volume, R ≤ ‖x‖ → (g:R3 → ℂ) x = 0:=by
   have hall:=ae_all_iff.mpr fun k => (hgn (ns k)).2.1
   filter_upwards [hall,hns_ae] with x hx hlimx hR_le
   exact tendsto_nhds_unique hlimx ((tendsto_const_nhds (x:=(0:ℂ))).congr fun k => (hx k hR_le).symm)
  have hEnn:h_49 g ≤ ofReal E:=by
   refine (h_61 hns_ae).trans ?_
   rw [Filter.liminf_eq_iSup_iInf_of_nat]
   exact iSup_le fun n => iInf_le_of_le n (iInf_le_of_le le_rfl (hgn (ns n)).2.2.2)
  have hg_H:MemHHalf g:=(h_16 g).mpr (hEnn.trans_lt ofReal_lt_top)
  have hg_E:hHalfEnergy g ≤ E:=by
   rw [h_20 hg_H]
   exact (toReal_mono ENNReal.ofReal_ne_top hEnn).trans (by rw [toReal_ofReal hE.le])
  have h52_lim:Tendsto (fun n => (eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((5:ℝ)/2)) volume).toReal)
    atTop (𝓝 0):=by
   let C87:ℝ:=(eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal
   have h83_bd:∀ n:ℕ, eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((8:ℝ)/3)) volume ≤
     ofReal (2*C87*sqrt E):=fun n => by
    have hgn_H:MemHHalf (gn n):=(h_16 _).mpr ((hgn n).2.2.2.trans_lt ofReal_lt_top)
    have hgn_E:hHalfEnergy (gn n) ≤ E:=by
     rw [h_20 hgn_H]
     exact (toReal_mono ENNReal.ofReal_ne_top (hgn n).2.2.2).trans (by rw [toReal_ofReal hE.le])
    have htri:=eLpNorm_sub_le (Lp.memLp (gn n)).aestronglyMeasurable (Lp.memLp g).aestronglyMeasurable
     (show (1:ℝ≥0∞) ≤ ofReal ((8:ℝ)/3) by rw [← ofReal_one];exact ofReal_le_ofReal (by norm_num))
    have hb1:=(h_45 hgn_H).trans
     (mul_le_mul_of_nonneg_left (ofReal_le_ofReal (Real.sqrt_le_sqrt hgn_E)) zero_le)
    have hb2:=(h_45 hg_H).trans
     (mul_le_mul_of_nonneg_left (ofReal_le_ofReal (Real.sqrt_le_sqrt hg_E)) zero_le)
    have hC_eq:eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume = ofReal C87 :=
     (ofReal_toReal h_66.2.ne).symm
    calc
     eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((8:ℝ)/3)) volume
      ≤ ofReal C87*ofReal (sqrt E)+ofReal C87*ofReal (sqrt E):=by
       rw [← hC_eq];exact htri.trans (add_le_add hb1 hb2)
     _ = ofReal (2*C87*sqrt E):=by
       rw [← ofReal_mul toReal_nonneg,← ofReal_add (by positivity) (by positivity)]
       congr 1;ring
   have hdom:Tendsto (fun n => ‖gn n - g‖^((1:ℝ)/5)*(2*C87*sqrt E)^((4:ℝ)/5)) atTop (𝓝 0):=by
    have h0:Tendsto (fun n => ‖gn n - g‖) atTop (𝓝 0):=by
     simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
    have hp:Tendsto (fun n => ‖gn n - g‖^((1:ℝ)/5)) atTop (𝓝 ((0:ℝ)^((1:ℝ)/5))) :=
     (continuous_rpow_const (by norm_num:(0:ℝ) ≤ 1/5)).continuousAt.tendsto.comp h0
    rw [zero_rpow (by norm_num)] at hp
    simpa using hp.mul_const ((2*C87*sqrt E)^((4:ℝ)/5))
   refine squeeze_zero (fun _ => toReal_nonneg) (fun n => ?_) hdom
   have hinterp:=h_70 ((Lp.memLp (gn n)).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable)
   have h2_eq:eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) 2 volume = ofReal ‖gn n - g‖:=by
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub (gn n) g),Lp.norm_def,ofReal_toReal (Lp.eLpNorm_ne_top _)]
   have hle_enn:eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((5:ℝ)/2)) volume ≤
     ofReal (‖gn n - g‖^((1:ℝ)/5)*(2*C87*sqrt E)^((4:ℝ)/5)):=by
    rw [ofReal_mul (by positivity), ← ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
     ← ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← h2_eq]
    exact hinterp.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (h83_bd n) (by norm_num)) zero_le)
   exact (toReal_mono ENNReal.ofReal_ne_top hle_enn).trans
    (by rw [toReal_ofReal (by positivity)])
  have hlp52:lp52NormSq g = 1:=by
   have h1_52:(1:ℝ≥0∞) ≤ ofReal ((5:ℝ)/2):=by
    rw [← ofReal_one];exact ofReal_le_ofReal (by norm_num)
   have hnorm_lim:Tendsto (fun n => (eLpNorm (gn n:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal)
     atTop (𝓝 (eLpNorm (g:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal):=by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h52_lim δ hδ
    refine ⟨N,fun n hn => ?_⟩
    have hd:=hN n hn
    rw [dist_eq,sub_zero,abs_of_nonneg toReal_nonneg] at hd
    have hgn_H:MemHHalf (gn n):=(h_16 _).mpr ((hgn n).2.2.2.trans_lt ofReal_lt_top)
    have hgn_52:=(h_36 hgn_H).2.ne
    have hg_52:=(h_36 hg_H).2.ne
    have hsub_52:eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((5:ℝ)/2)) volume ≠ ⊤ :=
     ((eLpNorm_sub_le (Lp.memLp (gn n)).aestronglyMeasurable (Lp.memLp g).aestronglyMeasurable h1_52).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(h_36 hgn_H).2,(h_36 hg_H).2⟩)).ne
    have hle1:(eLpNorm (gn n:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal ≤
      (eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((5:ℝ)/2)) volume).toReal +
      (eLpNorm (g:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal:=by
     have heq:(gn n:R3 → ℂ) = ((gn n:R3 → ℂ) - (g:R3 → ℂ))+(g:R3 → ℂ):=by ext x;simp
     have ht:=eLpNorm_add_le ((Lp.memLp (gn n)).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable)
      (Lp.memLp g).aestronglyMeasurable h1_52
     rw [← heq] at ht
     have ht':=toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub_52,hg_52⟩) ht
     rwa [toReal_add hsub_52 hg_52] at ht'
    have hle2:(eLpNorm (g:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal ≤
      (eLpNorm ((gn n:R3 → ℂ) - (g:R3 → ℂ)) (ofReal ((5:ℝ)/2)) volume).toReal +
      (eLpNorm (gn n:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal:=by
     have heq:(g:R3 → ℂ) = -((gn n:R3 → ℂ) - (g:R3 → ℂ))+(gn n:R3 → ℂ):=by ext x;simp
     have ht:=eLpNorm_add_le (((Lp.memLp (gn n)).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable).neg)
      (Lp.memLp (gn n)).aestronglyMeasurable h1_52
     rw [← heq,eLpNorm_neg] at ht
     have ht':=toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub_52,hgn_52⟩) ht
     rwa [toReal_add hsub_52 hgn_52] at ht'
    rw [dist_eq,abs_lt];constructor <;> linarith
   have hsq_lim:=hnorm_lim.pow 2
   have hconst:(fun n => (eLpNorm (gn n:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal^2) = fun _ => (1:ℝ):=by
    ext n;exact (hgn n).2.2.1
   rw [hconst] at hsq_lim
   exact tendsto_nhds_unique hsq_lim tendsto_const_nhds
  exact ⟨hnonneg,hsupp,hlp52,hEnn⟩
private noncomputable def cutR (R:ℝ) (x:R3):ℝ :=
 max 0 (min 1 (2 - ‖x‖/R))
private lemma h_79 (R:ℝ) (x:R3):0 ≤ cutR R x:=le_max_left _ _
private lemma cutR_le_one (R:ℝ) (x:R3):cutR R x ≤ 1 :=
 max_le zero_le_one (min_le_left _ _)
private lemma cutR_eq_one {R:ℝ} (hR:0 < R) {x:R3} (hx:‖x‖ ≤ R):cutR R x = 1:=by
 dsimp [cutR]
 have h1:1 ≤ 2 - ‖x‖/R:=by have:‖x‖/R ≤ 1:=(div_le_one hR).mpr hx;linarith
 rw [min_eq_left h1,max_eq_right zero_le_one]
private lemma cutR_eq_zero {R:ℝ} (hR:0 < R) {x:R3} (hx:2*R ≤ ‖x‖):cutR R x = 0:=by
 dsimp [cutR]
 have h1:2 - ‖x‖/R ≤ 0:=by have:2 ≤ ‖x‖/R:=(le_div_iff₀ hR).mpr hx;linarith
 rw [min_eq_right (h1.trans zero_le_one),max_eq_left h1]
private lemma cutR_lip {R:ℝ} (hR:0 < R) (x y:R3) :
  |cutR R x - cutR R y| ≤ ‖x - y‖/R:=by
 have hclamp:∀ a b:ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
  rw [abs_le];constructor <;>
  ·
   rcases le_total 1 a with ha1 | ha1 <;> rcases le_total 1 b with hb1 | hb1 <;>
   rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 b with hb0 | hb0 <;>
   simp [ha1,hb1,ha0,hb0] <;>
   linarith [le_abs_self (a - b),neg_le_abs (a - b)]
 refine (hclamp _ _).trans ?_
 have hsub:(2 - ‖x‖/R) - (2 - ‖y‖/R) = (‖y‖ - ‖x‖)/R:=by ring
 rw [hsub,abs_div,abs_of_pos hR]
 exact div_le_div_of_nonneg_right (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) hR.le
private lemma h_50 {t:ℝ} (ht:0 < t) (z:R3) :
  heatK t z*‖z‖^2 ≤ (8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) z:=by
 dsimp [heatK]
 let u:ℝ:=‖z‖^2/(4*t)
 have hu_nn:0 ≤ u:=by dsimp [u];positivity
 have hexp_u:u*exp (-u) ≤ 2*exp (-(u/2)):=by
  have h1:u/2 ≤ exp (u/2):=by linarith [Real.add_one_le_exp (u/2)]
  have h2:u*exp (-(u/2)) ≤ 2:=by
   rw [exp_neg,mul_inv_le_iff₀ (exp_pos _)];linarith
  have h3:exp (-u) = exp (-(u/2))*exp (-(u/2)):=by
   rw [← exp_add];congr 1;ring
  rw [h3,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
 have hnorm_exp:‖z‖^2*exp (-‖z‖^2/(4*t)) ≤ 8*t*exp (-‖z‖^2/(4*(2*t))):=by
  have h1:‖z‖^2 = 4*t*u:=by dsimp [u];field_simp [ht.ne']
  have h2:-‖z‖^2/(4*t) = -u:=by dsimp [u];ring
  have h3:-‖z‖^2/(4*(2*t)) = -(u/2):=by dsimp [u];ring
  rw [h2,h3,h1,mul_assoc]
  calc
   4*t*(u*exp (-u)) ≤ 4*t*(2*exp (-(u/2))) :=
    mul_le_mul_of_nonneg_left hexp_u (by positivity)
   _ = 8*t*exp (-(u/2)):=by ring
 have h4pi:(4*Real.pi*t)^(-(3:ℝ)/2) = (2:ℝ)^((3:ℝ)/2)*(4*Real.pi*(2*t))^(-(3:ℝ)/2):=by
  have hmul:4*Real.pi*(2*t) = 2*(4*Real.pi*t):=by ring
  have h4pt_nn:0 ≤ 4*Real.pi*t:=by positivity
  conv_rhs => rhs;rw [hmul,mul_rpow (by norm_num) h4pt_nn]
  rw [← mul_assoc,← rpow_add (by norm_num:(0:ℝ) < 2)]
  norm_num
 calc
  (4*Real.pi*t)^(-(3:ℝ)/2)*exp (-‖z‖^2/(4*t))*‖z‖^2
   = (4*Real.pi*t)^(-(3:ℝ)/2)*(‖z‖^2*exp (-‖z‖^2/(4*t))):=by ring
  _ ≤ (4*Real.pi*t)^(-(3:ℝ)/2)*(8*t*exp (-‖z‖^2/(4*(2*t)))) :=
    mul_le_mul_of_nonneg_left hnorm_exp (by positivity)
  _ = 8*(2:ℝ)^((3:ℝ)/2)*t*((4*Real.pi*(2*t))^(-(3:ℝ)/2)*exp (-‖z‖^2/(4*(2*t)))):=by
    rw [h4pi];ring
private noncomputable def h_52 (R:ℝ) (f:L2):L2 :=
 mulOp (fun x => (cutR R x:ℂ))
  (continuous_ofReal.comp (by unfold cutR;fun_prop)).aestronglyMeasurable
  zero_le_one (fun x => by rw [norm_real,norm_of_nonneg (h_79 R x)];exact cutR_le_one R x) f
private lemma hHalfEnn_cutRL2_le {f:L2} (hf:MemHHalf f) {R:ℝ} (hR:1 ≤ R) :
  h_49 (h_52 R f) ≤ ofReal
   ((1+1/R)*hHalfEnergy f+(2*(2:ℝ)^((3:ℝ)/2)*(1+R)/R^2)*‖f‖^2):=by
 have hR0:0 < R:=lt_of_lt_of_le zero_lt_one hR
 rw [h_32]
 have hcut_ae:(h_52 R f:R3 → ℂ) =ᵐ[volume] fun x => (cutR R x:ℂ)*(f:R3 → ℂ) x :=
  h_42 _ _ _ _ f
 have hL2_le:∫⁻ x:R3, ofReal (‖(h_52 R f:R3 → ℂ) x‖^2) ≤
   ofReal (1+1/R)*∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2):=by
  have h1:∫⁻ x:R3, ofReal (‖(h_52 R f:R3 → ℂ) x‖^2) ≤
    ∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2):=by
   refine lintegral_mono_ae ?_
   filter_upwards [hcut_ae] with x hx
   rw [hx,norm_mul,norm_real,norm_of_nonneg (h_79 R x)]
   refine ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (h_79 R x) (norm_nonneg _)) ?_ 2)
   simpa using mul_le_mul_of_nonneg_right (cutR_le_one R x) (norm_nonneg _)
  calc
   _ ≤ 1*∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2):=by simpa using h1
   _ ≤ ofReal (1+1/R)*∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2):=by
     refine mul_le_mul_of_nonneg_right ?_ zero_le
     rw [← ofReal_one];exact ofReal_le_ofReal (by linarith [show 0 < 1/R by positivity])
 have hslice_le:∀ t:ℝ, 0 < t →
   ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(h_52 R f:R3 → ℂ) x - (h_52 R f:R3 → ℂ) y‖^2) ≤
   ofReal (1+1/R) *
    (∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) +
   ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2):=by
  intro t ht
  have hpt:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
    ofReal (heatK t (p.1 - p.2)*‖(h_52 R f:R3 → ℂ) p.1 - (h_52 R f:R3 → ℂ) p.2‖^2) ≤
    ofReal ((1+1/R)*(heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)) +
    ofReal (((1+R)/R^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2)*‖(f:R3 → ℂ) p.2‖^2):=by
   filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcut_ae,
    Measure.quasiMeasurePreserving_snd.ae hcut_ae] with p h1 h2
   rw [h1, h2, ← ofReal_add
    (mul_nonneg (by positivity) (mul_nonneg (h_2 ht _) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (h_2 ht _) (sq_nonneg _))) (sq_nonneg _))]
   refine ofReal_le_ofReal ?_
   have hdecomp:(cutR R p.1:ℂ)*(f:R3 → ℂ) p.1 - (cutR R p.2:ℂ)*(f:R3 → ℂ) p.2 =
     (cutR R p.1:ℂ)*((f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2) +
     ((cutR R p.1 - cutR R p.2:ℝ):ℂ)*(f:R3 → ℂ) p.2:=by push_cast;ring
   have hnorm_le:‖(cutR R p.1:ℂ)*(f:R3 → ℂ) p.1 - (cutR R p.2:ℂ)*(f:R3 → ℂ) p.2‖ ≤
     ‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖+(‖p.1 - p.2‖/R)*‖(f:R3 → ℂ) p.2‖:=by
    rw [hdecomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    ·
     rw [norm_mul,norm_real,norm_of_nonneg (h_79 R p.1)]
     simpa using mul_le_mul_of_nonneg_right (cutR_le_one R p.1) (norm_nonneg _)
    ·
     rw [norm_mul,norm_real,norm_eq_abs]
     exact mul_le_mul_of_nonneg_right (cutR_lip hR0 p.1 p.2) (norm_nonneg _)
   let a:ℝ:=‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖
   let b:ℝ:=(‖p.1 - p.2‖/R)*‖(f:R3 → ℂ) p.2‖
   have hsq_ab:(a+b)^2 ≤ (1+1/R)*a^2+(1+R)*b^2:=by
    have hmul:R*((1+1/R)*a^2+(1+R)*b^2 - (a+b)^2) = (a - R*b)^2:=by
     field_simp [hR0.ne'];ring
    have hnn:0 ≤ (1+1/R)*a^2+(1+R)*b^2 - (a+b)^2:=by
     have:0 ≤ R*((1+1/R)*a^2+(1+R)*b^2 - (a+b)^2):=by
      rw [hmul];exact sq_nonneg _
     exact nonneg_of_mul_nonneg_right this hR0
    linarith
   have hsq_le:‖(cutR R p.1:ℂ)*(f:R3 → ℂ) p.1 - (cutR R p.2:ℂ)*(f:R3 → ℂ) p.2‖^2 ≤
     (1+1/R)*a^2+((1+R)/R^2)*‖p.1 - p.2‖^2*‖(f:R3 → ℂ) p.2‖^2:=by
    have hb_sq:(1+R)*b^2 = ((1+R)/R^2)*‖p.1 - p.2‖^2*‖(f:R3 → ℂ) p.2‖^2:=by
     dsimp [b];ring
    rw [← hb_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hsq_ab
   have hk_nn:=h_2 ht (p.1 - p.2)
   calc
    heatK t (p.1 - p.2)*‖(cutR R p.1:ℂ)*(f:R3 → ℂ) p.1 - (cutR R p.2:ℂ)*(f:R3 → ℂ) p.2‖^2
     ≤ heatK t (p.1 - p.2)*((1+1/R)*a^2+((1+R)/R^2)*‖p.1 - p.2‖^2*‖(f:R3 → ℂ) p.2‖^2) :=
      mul_le_mul_of_nonneg_left hsq_le hk_nn
    _ = (1+1/R)*(heatK t (p.1 - p.2)*a^2) +
      ((1+R)/R^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2)*‖(f:R3 → ℂ) p.2‖^2:=by ring
  have hm_cut:AEMeasurable (fun p:R3 × R3 =>
    ofReal (heatK t (p.1 - p.2)*‖(h_52 R f:R3 → ℂ) p.1 - (h_52 R f:R3 → ℂ) p.2‖^2)) (volume.prod volume) :=
   ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
    ((((Lp.memLp (h_52 R f)).aestronglyMeasurable.comp_fst.sub
     (Lp.memLp (h_52 R f)).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal
  have hm_f:AEMeasurable (fun p:R3 × R3 =>
    ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2)) (volume.prod volume) :=
   ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
    ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
     (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal
  have hm_t1:AEMeasurable (fun p:R3 × R3 =>
    ofReal ((1+1/R)*(heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2))) (volume.prod volume) :=
   (aemeasurable_const.mul ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
    ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
     (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable))).ennreal_ofReal
  have h2nd:∫⁻ p:R3 × R3, ofReal (((1+R)/R^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2)*‖(f:R3 → ℂ) p.2‖^2)
    ∂(volume.prod volume) ≤
    ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2):=by
   have hdom_le:∀ p:R3 × R3,
     ofReal (((1+R)/R^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2)*‖(f:R3 → ℂ) p.2‖^2) ≤
     ofReal (((1+R)/R^2)*(8*(2:ℝ)^((3:ℝ)/2)*t)) *
      (ofReal (heatK (2*t) (p.1 - p.2))*ofReal (‖(f:R3 → ℂ) p.2‖^2)):=fun p => by
    rw [← ofReal_mul (h_2 (by positivity) _),← ofReal_mul (by positivity)]
    refine ofReal_le_ofReal ?_
    have hkn:=h_50 ht (p.1 - p.2)
    have hnn:0 ≤ ((1+R)/R^2)*‖(f:R3 → ℂ) p.2‖^2:=by positivity
    calc
     ((1+R)/R^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2)*‖(f:R3 → ℂ) p.2‖^2
      = (((1+R)/R^2)*‖(f:R3 → ℂ) p.2‖^2)*(heatK t (p.1 - p.2)*‖p.1 - p.2‖^2):=by ring
     _ ≤ (((1+R)/R^2)*‖(f:R3 → ℂ) p.2‖^2)*((8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) (p.1 - p.2)) :=
       mul_le_mul_of_nonneg_left hkn hnn
     _ = ((1+R)/R^2)*(8*(2:ℝ)^((3:ℝ)/2)*t)*(heatK (2*t) (p.1 - p.2)*‖(f:R3 → ℂ) p.2‖^2):=by ring
   have hm_rhs:AEMeasurable (fun p:R3 × R3 =>
     ofReal (heatK (2*t) (p.1 - p.2))*ofReal (‖(f:R3 → ℂ) p.2‖^2)) (volume.prod volume) :=
    ((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.ennreal_ofReal).mul
     (((Lp.memLp f).aestronglyMeasurable.norm.pow 2).aemeasurable.comp_snd.ennreal_ofReal)
   refine (lintegral_mono hdom_le).trans (le_of_eq ?_)
   rw [lintegral_const_mul'' _ hm_rhs,lintegral_prod_symm _ hm_rhs]
   have hinner:∀ y:R3, ∫⁻ x:R3, ofReal (heatK (2*t) (x - y))*ofReal (‖(f:R3 → ℂ) y‖^2) =
     ofReal (‖(f:R3 → ℂ) y‖^2):=fun y => by
    have hm_h:Measurable (fun x:R3 => ofReal (heatK (2*t) (x - y))) :=
     ENNReal.measurable_ofReal.comp (h_6.comp (continuous_id.sub continuous_const)).measurable
    rw [lintegral_mul_const _ hm_h,
     (h_19 y).lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding
      (fun z => ofReal (heatK (2*t) z)),
     ← ofReal_integral_eq_lintegral_ofReal (h_5 (by positivity))
      (ae_of_all _ fun z => h_2 (by positivity) z),
     h_29 (by positivity), ofReal_one, one_mul]
   simp_rw [hinner]
   rw [← ofReal_integral_eq_lintegral_ofReal (h_1 (Lp.memLp f))
    (ae_of_all _ fun _ => sq_nonneg _), ← h_24, ← ofReal_mul (by positivity)]
  rw [← lintegral_prod _ hm_cut]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hm_t1]
  refine add_le_add ?_ h2nd
  have heq1:(fun p:R3 × R3 => ofReal ((1+1/R)*(heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2))) =
    fun p => ofReal (1+1/R)*ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2):=by
   ext p;exact ofReal_mul (by positivity)
  rw [heq1,lintegral_const_mul'' _ hm_f,lintegral_prod _ hm_f]
 have h2nd_t:ofReal (4*sqrt Real.pi)⁻¹ *
   ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
    ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2) =
   ofReal ((2*(2:ℝ)^((3:ℝ)/2)*(1+R)/R^2)*‖f‖^2):=by
  have hcongr:∀ t ∈ Ioi (0:ℝ),
    ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2) =
    ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2))*‖f‖^2) *
     ofReal (t^((1:ℝ)/2 - 1)*exp (-t)):=fun t ht => by
   have ht0:0 < t:=ht
   rw [← ofReal_mul (by positivity),← ofReal_mul (by positivity)]
   congr 1
   have hpow:t^(-(3:ℝ)/2)*t = t^((1:ℝ)/2 - 1):=by
    conv_lhs => rhs;rw [← rpow_one t]
    rw [← rpow_add ht0];norm_num
   calc
    t^(-(3:ℝ)/2)*exp (-t)*((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2)
     = (1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2))*‖f‖^2*((t^(-(3:ℝ)/2)*t)*exp (-t)):=by ring
    _ = _:=by rw [hpow]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
   lintegral_const_mul _ (by fun_prop),
   ← ofReal_integral_eq_lintegral_ofReal (h_13 (by norm_num:(0:ℝ) < 1/2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)]
  have hgam:∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t) = sqrt Real.pi:=by
   rw [← Real.Gamma_one_half_eq,Real.Gamma_eq_integral (by norm_num)]
   exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  rw [hgam,← ofReal_mul (by positivity),← ofReal_mul (by positivity)]
  congr 1;field_simp [(Real.sqrt_pos.mpr pi_pos).ne'];ring
 have hm_dir:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
   (ofReal (1+1/R) *
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)))
   (volume.restrict (Ioi 0)):=by
  have hm_t:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))) (volume.restrict (Ioi 0)) :=
   (by fun_prop:Measurable fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))).aemeasurable
  have hm_hk:Measurable (fun q:ℝ × (R3 × R3) => heatK q.1 (q.2.1 - q.2.2)) :=
   h_40.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
  have hm3:AEMeasurable (Function.uncurry fun t:ℝ => fun p:R3 × R3 =>
    ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2))
    ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod volume)) :=
   (hm_hk.aemeasurable.mul
    ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
     (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable.comp_snd)).ennreal_ofReal
  have heq:(fun t:ℝ => ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) =
    fun t => ∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2) ∂(volume.prod volume):=by
   ext t
   exact (lintegral_prod _ (((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
    ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
     (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal)).symm
  refine hm_t.mul (aemeasurable_const.mul ?_)
  rw [heq];exact hm3.lintegral_prod_right'
 have hdir_le:h_56 (h_52 R f) ≤
   ofReal (1+1/R)*h_56 f +
   ofReal ((2*(2:ℝ)^((3:ℝ)/2)*(1+R)/R^2)*‖f‖^2):=by
  dsimp [h_56]
  have hstep_t:∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(h_52 R f:R3 → ℂ) x - (h_52 R f:R3 → ℂ) y‖^2) ≤
    ofReal (1+1/R)*(∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) +
    ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2):=by
   have h1:∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
      ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(h_52 R f:R3 → ℂ) x - (h_52 R f:R3 → ℂ) y‖^2) ≤
     ∫⁻ t in Ioi (0:ℝ),
      (ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       (ofReal (1+1/R) *
        ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) +
       ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       ofReal ((1+R)/R^2*(8*(2:ℝ)^((3:ℝ)/2)*t)*‖f‖^2)) :=
    setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => by
     rw [← mul_add];exact mul_le_mul_of_nonneg_left (hslice_le t ht) zero_le)
   rw [lintegral_add_left' hm_dir] at h1
   refine h1.trans (add_le_add (le_of_eq ?_) le_rfl)
   have heq_m:(fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
     (ofReal (1+1/R) *
      ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2))) =
     fun t => ofReal (1+1/R)*(ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
      ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)):=by
    ext t;ring
   rw [heq_m, lintegral_const_mul'' _ (by
    have hm_t:AEMeasurable (fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))) (volume.restrict (Ioi 0)) :=
     (by fun_prop:Measurable fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t))).aemeasurable
    have hm_hk:Measurable (fun q:ℝ × (R3 × R3) => heatK q.1 (q.2.1 - q.2.2)) :=
     h_40.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
    have hm3:AEMeasurable (Function.uncurry fun t:ℝ => fun p:R3 × R3 =>
      ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.prod volume)) :=
     (hm_hk.aemeasurable.mul
      ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
       (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable.comp_snd)).ennreal_ofReal
    have heq_f:(fun t:ℝ => ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) =
      fun t => ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       ∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - p.2)*‖(f:R3 → ℂ) p.1 - (f:R3 → ℂ) p.2‖^2) ∂(volume.prod volume):=by
     ext t;congr 1
     exact (lintegral_prod _ (((h_6.comp (continuous_fst.sub continuous_snd)).aemeasurable.mul
      ((((Lp.memLp f).aestronglyMeasurable.comp_fst.sub
       (Lp.memLp f).aestronglyMeasurable.comp_snd).norm.pow 2).aemeasurable)).ennreal_ofReal)).symm
    rw [heq_f];exact hm_t.mul hm3.lintegral_prod_right')]
  have hmul_t:=mul_le_mul_of_nonneg_left hstep_t (zero_le:(0:ℝ≥0∞) ≤ ofReal (4*sqrt Real.pi)⁻¹)
  rw [mul_add,h2nd_t] at hmul_t
  calc
   (∫⁻ x:R3, ofReal (‖(h_52 R f:R3 → ℂ) x‖^2)) +
     ofReal (4*sqrt Real.pi)⁻¹ *
      ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(h_52 R f:R3 → ℂ) x - (h_52 R f:R3 → ℂ) y‖^2)
    ≤ ofReal (1+1/R)*(∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2)) +
     (ofReal (4*sqrt Real.pi)⁻¹*(ofReal (1+1/R) *
      ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
       ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) +
      ofReal ((2*(2:ℝ)^((3:ℝ)/2)*(1+R)/R^2)*‖f‖^2)) :=
     add_le_add hL2_le hmul_t
   _ = ofReal (1+1/R)*((∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2)) +
      ofReal (4*sqrt Real.pi)⁻¹ *
       ∫⁻ t in Ioi (0:ℝ), ofReal (t^(-(3:ℝ)/2)*exp (-t)) *
        ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(f:R3 → ℂ) x - (f:R3 → ℂ) y‖^2)) +
     ofReal ((2*(2:ℝ)^((3:ℝ)/2)*(1+R)/R^2)*‖f‖^2):=by ring
 refine hdir_le.trans (le_of_eq ?_)
 rw [← h_32,
  show h_49 f = ofReal (hHalfEnergy f) by
   rw [h_20 hf,ofReal_toReal ((h_16 f).mp hf).ne],
  ← ofReal_mul (by positivity),
  ← ofReal_add (mul_nonneg (by positivity) (hHalfEnergy_nonneg f)) (by positivity)]
private lemma h_9 {g:L2} (hg:MemHHalf g) :
  Integrable (fun x:R3 => ‖(g:R3 → ℂ) x‖^((5:ℝ)/2)) volume:=by
 have hlt52:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
  (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mp (h_36 hg).2
 rw [toReal_ofReal (by norm_num)] at hlt52
 refine ⟨(continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
  (Lp.memLp g).aestronglyMeasurable.norm, ?_⟩
 rw [HasFiniteIntegral]
 have heq:(fun x:R3 => ‖‖(g:R3 → ℂ) x‖^((5:ℝ)/2)‖ₑ) =
   fun x => ‖(g:R3 → ℂ) x‖ₑ^((5:ℝ)/2):=by
  ext x;rw [← ofReal_norm, norm_of_nonneg (by positivity), ← ofReal_norm,
   ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
 rwa [heq]
private lemma exists_sublevel_near_inf {ε:ℝ} (hε:0 < ε) :
  ∃ R > 0, ∃ g:L2, g ∈ h_65 R (sobolevInf+ε):=by
 have hlt:sobolevInf < sobolevInf+ε/2:=by linarith
 obtain ⟨q, ⟨f0,hf0_H,hf0_ne,rfl⟩, hq_lt⟩:=exists_lt_of_csInf_lt sobolevSet_nonempty hlt
 let hmem_abs:=(Lp.memLp f0).mono
  (continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp f0).aestronglyMeasurable.norm)
  (ae_of_all _ fun x => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])
 let f:L2:=hmem_abs.toLp (fun x => (‖(f0:R3 → ℂ) x‖:ℂ))
 have hf_H:MemHHalf f:=(h_16 f).mpr
  ((hHalfEnn_abs_le f0).trans_lt ((h_16 f0).mp hf0_H))
 have hf_E:hHalfEnergy f ≤ hHalfEnergy f0:=by
  rw [h_20 hf_H,h_20 hf0_H]
  exact toReal_mono ((h_16 f0).mp hf0_H).ne (hHalfEnn_abs_le f0)
 have hf_52:lp52NormSq f = lp52NormSq f0:=by
  dsimp [lp52NormSq];congr 2
  rw [eLpNorm_congr_ae hmem_abs.coeFn_toLp]
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
  rw [norm_real,norm_of_nonneg (norm_nonneg _)]
 have hf_52_pos:0 < lp52NormSq f:=hf_52 ▸ lp52NormSq_pos hf0_H hf0_ne
 have hf_rat:hHalfEnergy f/lp52NormSq f < sobolevInf+ε/2 :=
  (div_le_div_of_nonneg_right hf_E hf_52_pos.le).trans_lt (hf_52 ▸ hq_lt)
 have h52_lim:Tendsto (fun n:ℕ => lp52NormSq (h_52 ((n:ℝ)+1) f)) atTop (𝓝 (lp52NormSq f)):=by
  have hpow:Tendsto (fun n:ℕ => ∫ x:R3, ‖(h_52 ((n:ℝ)+1) f:R3 → ℂ) x‖^((5:ℝ)/2))
    atTop (𝓝 (∫ x:R3, ‖(f:R3 → ℂ) x‖^((5:ℝ)/2))):=by
   refine tendsto_integral_of_dominated_convergence (fun x => ‖(f:R3 → ℂ) x‖^((5:ℝ)/2))
    (fun n => (continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
     (Lp.memLp (h_52 ((n:ℝ)+1) f)).aestronglyMeasurable.norm)
    (h_9 hf_H) (fun n => ?_) ?_
   ·
    filter_upwards [h_42 (fun x => (cutR ((n:ℝ)+1) x:ℂ)) _ _ _ f] with x hx
    dsimp only [h_52]
    rw [hx, norm_of_nonneg (by positivity), norm_mul, norm_real,
     norm_of_nonneg (h_79 _ x)]
    refine rpow_le_rpow (mul_nonneg (h_79 _ x) (norm_nonneg _)) ?_ (by norm_num)
    simpa using mul_le_mul_of_nonneg_right (cutR_le_one _ x) (norm_nonneg _)
   ·
    have hcut_ae:∀ n:ℕ, (h_52 ((n:ℝ)+1) f:R3 → ℂ) =ᵐ[volume]
      fun x => (cutR ((n:ℝ)+1) x:ℂ)*(f:R3 → ℂ) x:=fun n => h_42 _ _ _ _ f
    have hall:=ae_all_iff.mpr hcut_ae
    filter_upwards [hall] with x hx
    obtain ⟨N,hN⟩:=exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀:=N) fun n hn => ?_
    have hle:‖x‖ ≤ (n:ℝ)+1:=by
     have:(N:ℝ) ≤ (n:ℝ):=Nat.cast_le.mpr hn
     linarith
    rw [hx n,cutR_eq_one (by positivity) hle];simp
  have hcont:Continuous (fun t:ℝ => (t^((2:ℝ)/5))^2) :=
   (continuous_rpow_const (by norm_num)).pow 2
  have hconv:=hcont.continuousAt.tendsto.comp hpow
  have hlp_eq:∀ g:L2, MemHHalf g →
    lp52NormSq g = ((∫ x:R3, ‖(g:R3 → ℂ) x‖^((5:ℝ)/2))^((2:ℝ)/5))^2:=fun g hg => by
   dsimp [lp52NormSq];congr 1
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num), show (1:ℝ)/((5:ℝ)/2) = 2/5 by norm_num]
   have heq:(fun x:R3 => ‖(g:R3 → ℂ) x‖ₑ^((5:ℝ)/2)) =
     fun x => ofReal (‖(g:R3 → ℂ) x‖^((5:ℝ)/2)):=by
    ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
   rw [heq, ← ofReal_integral_eq_lintegral_ofReal (h_9 hg)
    (ae_of_all _ fun _ => by positivity),
    ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by norm_num),
    toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  have hfn_H:∀ n:ℕ, MemHHalf (h_52 ((n:ℝ)+1) f):=fun n =>
   (h_16 _).mpr ((hHalfEnn_cutRL2_le hf_H (by linarith)).trans_lt ofReal_lt_top)
  rw [← hlp_eq f hf_H] at hconv
  exact hconv.congr fun n => (hlp_eq _ (hfn_H n)).symm
 let Ebd:ℕ → ℝ:=fun n =>
  (1+1/((n:ℝ)+1))*hHalfEnergy f +
  (2*(2:ℝ)^((3:ℝ)/2)*(1+((n:ℝ)+1))/((n:ℝ)+1)^2)*‖f‖^2
 have hEbd_lim:Tendsto Ebd atTop (𝓝 (hHalfEnergy f)):=by
  have hinv:Tendsto (fun n:ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
   tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1:Tendsto (fun n:ℕ => (1+1/((n:ℝ)+1))*hHalfEnergy f) atTop (𝓝 (hHalfEnergy f)):=by
   have h1':=((tendsto_const_nhds (x:=(1:ℝ))).add hinv).mul_const (hHalfEnergy f)
   rw [add_zero,one_mul] at h1'
   exact h1'.congr fun n => by rw [one_div]
  have h2:Tendsto (fun n:ℕ => (2*(2:ℝ)^((3:ℝ)/2)*(1+((n:ℝ)+1))/((n:ℝ)+1)^2)*‖f‖^2)
    atTop (𝓝 0):=by
   have heq:(fun n:ℕ => (2*(2:ℝ)^((3:ℝ)/2)*(1+((n:ℝ)+1))/((n:ℝ)+1)^2)*‖f‖^2) =
     fun n:ℕ => (2*(2:ℝ)^((3:ℝ)/2)*‖f‖^2)*(((n:ℝ)+1)⁻¹*((n:ℝ)+1)⁻¹+((n:ℝ)+1)⁻¹):=by
    ext n;field_simp [(by positivity:(n:ℝ)+1 ≠ 0)]
   rw [heq]
   simpa using ((hinv.mul hinv).add hinv).const_mul (2*(2:ℝ)^((3:ℝ)/2)*‖f‖^2)
  simpa [Ebd] using h1.add h2
 have hrat_lim:Tendsto (fun n:ℕ => Ebd n/lp52NormSq (h_52 ((n:ℝ)+1) f)) atTop
   (𝓝 (hHalfEnergy f/lp52NormSq f)) :=
  hEbd_lim.div h52_lim hf_52_pos.ne'
 have hev1:∀ᶠ n:ℕ in atTop, 0 < lp52NormSq (h_52 ((n:ℝ)+1) f) :=
  h52_lim.eventually (Ioi_mem_nhds hf_52_pos)
 have hev2:∀ᶠ n:ℕ in atTop, Ebd n/lp52NormSq (h_52 ((n:ℝ)+1) f) < sobolevInf+ε :=
  hrat_lim.eventually (Iio_mem_nhds (lt_trans hf_rat (by linarith)))
 obtain ⟨n,hn_pos,hn_lt⟩:=(hev1.and hev2).exists
 let R:ℝ:=(n:ℝ)+1
 let h:L2:=h_52 R f
 have hc_pos:0 < sqrt (lp52NormSq h):=Real.sqrt_pos.mpr hn_pos
 let c:ℝ:=(sqrt (lp52NormSq h))⁻¹
 have hc_p:0 < c:=inv_pos.mpr hc_pos
 let cC:ℂ:=(c:ℂ)
 let g:L2:=cC • h
 refine ⟨2*R,by dsimp [R];positivity,g,?_,?_,?_,?_⟩
 ·
  filter_upwards [Lp.coeFn_smul cC h,h_42 (fun x => (cutR R x:ℂ)) _ _ _ f,hmem_abs.coeFn_toLp]
   with x hx1 hx2 hx3
  dsimp only [g,cC] at hx1 ⊢
  rw [hx1,Pi.smul_apply,smul_eq_mul]
  dsimp only [h,h_52]
  rw [hx2,hx3]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im,
   zero_mul, mul_zero, sub_zero, add_zero]
  exact ⟨mul_nonneg hc_p.le (mul_nonneg (h_79 R x) (norm_nonneg _)),trivial⟩
 ·
  filter_upwards [Lp.coeFn_smul cC h,h_42 (fun x => (cutR R x:ℂ)) _ _ _ f] with x hx1 hx2 hge
  dsimp only [g,cC] at hx1 ⊢
  rw [hx1,Pi.smul_apply,smul_eq_mul]
  dsimp only [h,h_52]
  rw [hx2, cutR_eq_zero (by dsimp [R];positivity) hge]
  simp
 ·
  dsimp only [lp52NormSq,g]
  rw [eLpNorm_congr_ae (Lp.coeFn_smul cC h), eLpNorm_const_smul,
   toReal_mul, ← ofReal_norm]
  dsimp only [cC]
  rw [norm_real,norm_of_nonneg hc_p.le,toReal_ofReal hc_p.le,mul_pow]
  dsimp [c];rw [inv_pow,sq_sqrt hn_pos.le]
  exact inv_mul_cancel₀ hn_pos.ne'
 ·
  have hgh:h_49 g = ofReal (c^2)*h_49 h:=by
   dsimp only [h_49,g]
   have hm_h:AEMeasurable (fun ξ:R3 => ofReal
     (sqrt (4*Real.pi^2*‖ξ‖^2+1)*‖(h_0 h:R3 → ℂ) ξ‖^2)) volume :=
    ((by fun_prop:Measurable fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).aemeasurable.mul
     ((Lp.memLp (h_0 h)).aestronglyMeasurable.norm.pow 2).aemeasurable).ennreal_ofReal
   rw [map_smul h_0,← lintegral_const_mul'' _ hm_h]
   refine lintegral_congr_ae ?_
   filter_upwards [Lp.coeFn_smul cC (h_0 h)] with ξ hξ
   rw [hξ,Pi.smul_apply,norm_smul]
   dsimp only [cC]
   rw [norm_real, norm_of_nonneg hc_p.le, mul_pow,
    ← ofReal_mul (sq_nonneg c)]
   congr 1;ring
  rw [hgh]
  have hE_h:=hHalfEnn_cutRL2_le hf_H (by dsimp [R];linarith:1 ≤ R)
  calc
   ofReal (c^2)*h_49 h
    ≤ ofReal (c^2)*ofReal (Ebd n):=mul_le_mul_of_nonneg_left hE_h zero_le
   _ = ofReal (Ebd n/lp52NormSq h):=by
     rw [← ofReal_mul (sq_nonneg c)];congr 1
     dsimp [c];rw [inv_pow,sq_sqrt hn_pos.le,div_eq_inv_mul]
   _ ≤ ofReal (sobolevInf+ε):=ofReal_le_ofReal hn_lt.le
private lemma volume_ball_ge_cube {r:ℝ} (hr:0 < r) :
  ofReal (r^3) ≤ volume (ball (0:R3) r):=by
 let I:Set ℝ:=Icc (-(r/2)) (r/2)
 let Q:Set (Fin 3 → ℝ):=Set.pi univ fun _:Fin 3 => I
 let Q3:Set R3:=(WithLp.ofLp:R3 → (Fin 3 → ℝ)) ⁻¹' Q
 have hsub:Q3 ⊆ ball (0:R3) r:=fun x hx => by
  rw [mem_ball,dist_zero_right]
  have hsq:‖x‖^2 < r^2:=by
   rw [EuclideanSpace.norm_sq_eq]
   have hle:∑ i:Fin 3, ‖x i‖^2 ≤ ∑ _i:Fin 3, (r/2)^2 :=
    Finset.sum_le_sum fun i _ => by
     have hi:=hx i (Set.mem_univ i)
     rw [norm_eq_abs,sq_abs]
     have hab : |x i| ≤ r/2:=abs_le.mpr hi
     nlinarith [sq_abs (x i),abs_nonneg (x i)]
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
   nlinarith
  nlinarith [norm_nonneg x]
 have hQ_meas:MeasurableSet Q:=MeasurableSet.univ_pi fun _ => measurableSet_Icc
 have hvol_Q3:volume Q3 = ofReal (r^3):=by
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hQ_meas.nullMeasurableSet]
  dsimp [Q,I]
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, add_halves, Finset.prod_const,
   Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hr.le]
 exact hvol_Q3 ▸ measure_mono hsub
private lemma strauss_radial_bound {h:ℝ → ℝ} {f:L2}
  (hnn:∀ r:ℝ, 0 < r → 0 ≤ h r)
  (hanti:AntitoneOn h (Ioi 0))
  (hae:∀ᵐ x ∂volume, (f:R3 → ℂ) x = (h ‖x‖:ℂ))
  {r:ℝ} (hr:0 < r) :
  h r ≤ ‖f‖*r^(-(3:ℝ)/2):=by
 have hsq:r^3*(h r)^2 ≤ ‖f‖^2:=by
  have hvol_enn:ofReal (r^3*(h r)^2) ≤ ∫⁻ x:R3, ofReal (‖(f:R3 → ℂ) x‖^2):=by
   have h1:ofReal (r^3*(h r)^2) ≤ volume (ball (0:R3) r)*ofReal ((h r)^2):=by
    rw [ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (volume_ball_ge_cube hr) zero_le
   refine h1.trans ?_
   rw [mul_comm,← setLIntegral_const (ball (0:R3) r) (ofReal ((h r)^2))]
   refine (setLIntegral_mono_ae' isOpen_ball.measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
   have hnz:∀ᵐ x:R3 ∂volume, x ≠ 0:=by rw [ae_iff];simp
   filter_upwards [hae,hnz] with x hx hx0 hx_ball
   rw [hx,norm_real,norm_of_nonneg (hnn _ (norm_pos_iff.mpr hx0))]
   refine ofReal_le_ofReal (pow_le_pow_left₀ (hnn r hr) ?_ 2)
   have hlt:‖x‖ < r:=by simpa [mem_ball] using hx_ball
   exact hanti (norm_pos_iff.mpr hx0) hr hlt.le
  rw [← ofReal_integral_eq_lintegral_ofReal (h_1 (Lp.memLp f))
   (ae_of_all _ fun _ => sq_nonneg _), ← h_24] at hvol_enn
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖f‖)).mp hvol_enn
 have h1:(h r)^2 ≤ (‖f‖*r^(-(3:ℝ)/2))^2:=by
  conv_rhs =>
   rw [mul_pow, ← rpow_natCast (r^(-(3:ℝ)/2)) 2, ← rpow_mul hr.le,
    show -(3:ℝ)/2*(2:ℕ) = -3 by norm_num, rpow_neg hr.le,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  rw [mul_comm (‖f‖^2),← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith
 have:=Real.sqrt_le_sqrt h1
 rwa [Real.sqrt_sq (hnn r hr),Real.sqrt_sq (by positivity)] at this
private noncomputable def linRefl (u:R3) (hu:‖u‖ = 1):R3 ≃ₗᵢ[ℝ] R3 where
 toLinearEquiv :=
  {
   toFun:=fun x => x - (2*inner ℝ x u) • u
   map_add':=fun x y => by rw [inner_add_left,mul_add,add_smul];abel
   map_smul':=fun a x => by
    simp only [RingHom.id_apply,inner_smul_left,RCLike.conj_to_real,smul_sub,smul_smul];ring_nf
   invFun:=fun x => x - (2*inner ℝ x u) • u
   left_inv:=fun x => by
    dsimp only
    have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    rw [inner_sub_left,inner_smul_left,RCLike.conj_to_real,hu2];simp only [mul_one]
    have h:2*(inner ℝ x u - 2*inner ℝ x u) = -(2*inner ℝ x u):=by ring
    rw [h,neg_smul];abel
   right_inv:=fun x => by
    dsimp only
    have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
    rw [inner_sub_left,inner_smul_left,RCLike.conj_to_real,hu2];simp only [mul_one]
    have h:2*(inner ℝ x u - 2*inner ℝ x u) = -(2*inner ℝ x u):=by ring
    rw [h,neg_smul];abel }
 norm_map':=fun x => by
  change ‖x - (2*inner ℝ x u) • u‖ = ‖x‖
  have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have hsq:‖x - (2*inner ℝ x u) • u‖^2 = ‖x‖^2:=by
   rw [norm_sub_sq_real, norm_smul, norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one,
    inner_smul_right];ring
  nlinarith [norm_nonneg (x - (2*inner ℝ x u) • u),norm_nonneg x]
private noncomputable def refl (u:R3) (c:ℝ) (x:R3):R3 :=
 x - (2*(inner ℝ x u - c)) • u
private lemma h_55 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (x:R3) :
  refl u c (refl u c x) = x:=by
 have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
 dsimp [refl]
 rw [inner_sub_left,inner_smul_left,RCLike.conj_to_real,hu2,mul_one]
 have h:2*(inner ℝ x u - 2*(inner ℝ x u - c) - c) = -(2*(inner ℝ x u - c)):=by ring
 rw [h,neg_smul];abel
private lemma h_68 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (x:R3) :
  inner ℝ (refl u c x) u = 2*c - inner ℝ x u:=by
 have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
 dsimp [refl]
 rw [inner_sub_left,inner_smul_left,RCLike.conj_to_real,hu2];ring
private lemma h_78 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (x:R3) :
  ‖refl u c x‖^2 - ‖x‖^2 = 4*c*(c - inner ℝ x u):=by
 dsimp [refl]
 rw [norm_sub_sq_real, norm_smul, norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one,
  inner_smul_right];ring
private lemma dist_refl_sq_sub {u:R3} (hu:‖u‖ = 1) (c:ℝ) (x y:R3) :
  ‖x - refl u c y‖^2 - ‖x - y‖^2 = 4*(c - inner ℝ x u)*(c - inner ℝ y u):=by
 have heq:x - refl u c y = (x - y)+(2*(inner ℝ y u - c)) • u:=by dsimp [refl];abel
 rw [heq, norm_add_sq_real, norm_smul, norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one,
  inner_smul_right, inner_sub_left];ring
private lemma h_48 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (x y:R3) :
  ‖refl u c x - refl u c y‖ = ‖x - y‖:=by
 have heq:refl u c x - refl u c y = linRefl u hu (x - y):=by
  dsimp [refl,linRefl]
  rw [inner_sub_left,mul_sub,mul_sub,mul_sub,sub_smul,sub_smul,sub_smul];abel
 rw [heq,(linRefl u hu).norm_map]
private lemma h_15 {u:R3} (hu:‖u‖ = 1) (c:ℝ) :
  MeasurePreserving (refl u c) volume volume:=by
 have hcomp:refl u c = (fun z:R3 => z+(2*c) • u) ∘ (linRefl u hu):=by
  funext x;dsimp [refl,linRefl]
  have h1:(2*(inner ℝ x u - c)) • u = (2*inner ℝ x u) • u - (2*c) • u:=by
   rw [mul_sub,sub_smul]
  rw [h1];abel
 rw [hcomp]
 exact (measurePreserving_add_right volume ((2*c) • u)).comp ((linRefl u hu).measurePreserving)
private noncomputable def h_31 {u:R3} (hu:‖u‖ = 1) (c:ℝ):R3 ≃ᵐ R3 where
 toFun:=refl u c
 invFun:=refl u c
 left_inv:=h_55 hu c
 right_inv:=h_55 hu c
 measurable_toFun:=by change Measurable (refl u c);unfold refl;fun_prop
 measurable_invFun:=by change Measurable (refl u c);unfold refl;fun_prop
private lemma h_39 {u:R3} (hu:‖u‖ = 1) (c:ℝ) :
  volume { x:R3 | inner ℝ x u = c } = 0:=by
 let S:Submodule ℝ R3:=(Submodule.span ℝ ({u}:Set R3))ᗮ
 have hne_top:S ≠ ⊤:=by
  intro htop
  have hu_mem:u ∈ S:=by rw [htop];trivial
  have h0:inner ℝ u u = 0:=by
   have:=(Submodule.mem_orthogonal _ u).mp hu_mem u (Submodule.subset_span (Set.mem_singleton u))
   exact this
  rw [real_inner_self_eq_norm_sq,hu,one_pow] at h0
  norm_num at h0
 have hS0:volume (S:Set R3) = 0:=Measure.addHaar_submodule volume S hne_top
 have hpre:{ x:R3 | inner ℝ x u = c } = (fun x:R3 => x - c • u) ⁻¹' (S:Set R3):=by
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,SetLike.mem_coe,S,Submodule.mem_orthogonal]
  constructor
  ·
   intro h w hw
   obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hw
   have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
   rw [inner_smul_left,inner_sub_right,inner_smul_right,hu2,real_inner_comm,h];ring
  ·
   intro h
   have h1:=h u (Submodule.subset_span (Set.mem_singleton u))
   have hu2:inner ℝ u u = 1:=by rw [real_inner_self_eq_norm_sq,hu,one_pow]
   rw [inner_sub_right,inner_smul_right,hu2,real_inner_comm] at h1
   linarith
 rw [hpre,(h_19 (c • u)).measure_preimage S.closed_of_finiteDimensional.measurableSet.nullMeasurableSet,hS0]
private noncomputable def h_33 (u:R3) (c:ℝ) (f:R3 → ℝ) (x:R3):ℝ :=
 if inner ℝ x u < c then max (f x) (f (refl u c x))
 else if c < inner ℝ x u then min (f x) (f (refl u c x))
 else f x
private lemma h_69 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (g:L2) :
  MemLp (fun x:R3 => (h_33 u c (fun y => ((g:R3 → ℂ) y).re) x:ℂ)) 2 volume:=by
 let f:R3 → ℝ:=fun y => ((g:R3 → ℂ) y).re
 have hf_mem:MemLp f 2 volume:=reCLM.comp_memLp g
 have hf_refl:MemLp (fun x => f (refl u c x)) 2 volume :=
  hf_mem.comp_measurePreserving (h_15 hu c)
 have hdom:MemLp (fun x => ((|f x| + |f (refl u c x)| : ℝ):ℂ)) 2 volume:=by
  have h1:=(hf_mem.norm.add hf_refl.norm)
  exact h1.mono (continuous_ofReal.comp_aestronglyMeasurable h1.aestronglyMeasurable)
   (ae_of_all _ fun x => by
    dsimp only [Pi.add_apply]
    rw [norm_real, norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
     norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
     norm_eq_abs, norm_eq_abs])
 have hm_f:AEStronglyMeasurable f volume:=hf_mem.aestronglyMeasurable
 have hm_r:AEStronglyMeasurable (fun x => f (refl u c x)) volume:=hf_refl.aestronglyMeasurable
 have hm_p:AEStronglyMeasurable (h_33 u c f) volume:=by
  have hs1:MeasurableSet { x:R3 | inner ℝ x u < c } :=
   isOpen_lt (continuous_id.inner continuous_const) continuous_const |>.measurableSet
  have hs2:MeasurableSet { x:R3 | c < inner ℝ x u } :=
   isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
  have h1:=AEStronglyMeasurable.piecewise hs1 (hm_f.sup hm_r).restrict
   (AEStronglyMeasurable.piecewise hs2 (hm_f.inf hm_r).restrict.restrict hm_f.restrict.restrict)
  exact h1.congr (ae_of_all _ fun x => rfl)
 refine hdom.mono (continuous_ofReal.comp_aestronglyMeasurable hm_p) (ae_of_all _ fun x => ?_)
 rw [norm_real, norm_real, norm_eq_abs,
  norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
 dsimp [h_33]
 split_ifs
 · exact abs_max_le_max_abs_abs.trans (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
 · exact abs_min_le_max_abs_abs.trans (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
 · exact le_add_of_nonneg_right (abs_nonneg _)
private noncomputable def polarL2 {u:R3} (hu:‖u‖ = 1) (c:ℝ) (g:L2):L2 :=
 (h_69 hu c g).toLp (fun x => (h_33 u c (fun y => ((g:R3 → ℂ) y).re) x:ℂ))
private lemma lintegral_polar_rpow_eq {u:R3} (hu:‖u‖ = 1) (c:ℝ) {g:L2}
  (hnn:∀ᵐ x ∂volume, 0 ≤ ((g:R3 → ℂ) x).re ∧ ((g:R3 → ℂ) x).im = 0)
  {p:ℝ} (_hp:0 < p) :
  ∫⁻ x:R3, ‖(polarL2 hu c g:R3 → ℂ) x‖ₑ^p = ∫⁻ x:R3, ‖(g:R3 → ℂ) x‖ₑ^p:=by
 let f:R3 → ℝ:=fun y => ((g:R3 → ℂ) y).re
 let Hpos:Set R3 := { x:R3 | inner ℝ x u < c }
 let Hneg:Set R3 := { x:R3 | c < inner ℝ x u }
 have hHpos_m:MeasurableSet Hpos:=(isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
 have hHneg_m:MeasurableSet Hneg:=(isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
 have hdisj:Disjoint Hpos Hneg:=disjoint_left.mpr fun x h1 h2 => by
  change inner ℝ x u < c at h1;change c < inner ℝ x u at h2;linarith
 have hunion_ae:(Hpos ∪ Hneg:Set R3) =ᵐ[volume] univ:=by
  have hc:(Hpos ∪ Hneg)ᶜ = { x:R3 | inner ℝ x u = c }:=by
   ext x;simp only [Set.mem_compl_iff,mem_union,Set.mem_ofPred_eq,Hpos,Hneg]
   constructor
   · intro h;push Not at h;linarith
   · intro h;rintro (h1 | h2) <;> linarith
  rw [ae_eq_univ,hc];exact h_39 hu c
 have hsplit:∀ φ:R3 → ℝ≥0∞, ∫⁻ x:R3, φ x = (∫⁻ x in Hpos, φ x)+∫⁻ x in Hneg, φ x:=fun φ => by
  rw [← lintegral_union hHneg_m hdisj,← setLIntegral_univ]
  exact setLIntegral_congr hunion_ae.symm
 have hrefl_pre:refl u c ⁻¹' Hneg = Hpos:=by
  ext x;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Hpos,Hneg,h_68 hu c x]
  constructor <;> intro h <;> linarith
 have hfold:∀ φ:R3 → ℝ≥0∞, ∫⁻ x in Hneg, φ x = ∫⁻ x in Hpos, φ (refl u c x):=fun φ => by
  have h1:=(h_15 hu c).setLIntegral_comp_preimage_emb
   (h_31 hu c).measurableEmbedding φ Hneg
  rw [hrefl_pre] at h1;exact h1.symm
 have hcoe_p:(polarL2 hu c g:R3 → ℂ) =ᵐ[volume] fun x => (h_33 u c f x:ℂ) :=
  (h_69 hu c g).coeFn_toLp
 have hcoe_g:∀ᵐ x ∂volume, ‖(g:R3 → ℂ) x‖ₑ = ofReal (f x):=by
  filter_upwards [hnn] with x hx
  rw [← ofReal_norm]
  have hre:(g:R3 → ℂ) x = (f x:ℂ):=Complex.ext rfl (by simp [hx.2])
  rw [hre,norm_real,norm_of_nonneg hx.1]
 have hf_nn:∀ᵐ x ∂volume, 0 ≤ f x:=hnn.mono fun _ h => h.1
 have hf_nn_r:∀ᵐ x ∂volume, 0 ≤ f (refl u c x) :=
  (h_15 hu c).quasiMeasurePreserving.ae hf_nn
 have hL:∫⁻ x:R3, ‖(polarL2 hu c g:R3 → ℂ) x‖ₑ^p =
   ∫⁻ x in Hpos, (ofReal (max (f x) (f (refl u c x)))^p +
    ofReal (min (f x) (f (refl u c x)))^p):=by
  rw [lintegral_congr_ae (hcoe_p.mono fun x hx => by rw [hx]), hsplit, hfold]
  have hA:∫⁻ x in Hpos, ‖(h_33 u c f x:ℂ)‖ₑ^p =
    ∫⁻ x in Hpos, ofReal (max (f x) (f (refl u c x)))^p:=by
   refine lintegral_congr_ae ?_
   filter_upwards [ae_restrict_of_ae hf_nn,ae_restrict_of_ae hf_nn_r,ae_restrict_mem hHpos_m] with x h1 h2 hx
   have hpx:h_33 u c f x = max (f x) (f (refl u c x)):=if_pos hx
   rw [hpx,← ofReal_norm,norm_real,norm_of_nonneg (le_max_of_le_left h1)]
  have hB:∫⁻ x in Hpos, ‖(h_33 u c f (refl u c x):ℂ)‖ₑ^p =
    ∫⁻ x in Hpos, ofReal (min (f x) (f (refl u c x)))^p:=by
   refine lintegral_congr_ae ?_
   filter_upwards [ae_restrict_of_ae hf_nn,ae_restrict_of_ae hf_nn_r,ae_restrict_mem hHpos_m] with x h1 h2 hx
   have hgt:c < inner ℝ (refl u c x) u:=by rw [h_68 hu c x];change inner ℝ x u < c at hx;linarith
   have hpx:h_33 u c f (refl u c x) = min (f x) (f (refl u c x)):=by
    dsimp [h_33];rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,h_55 hu c x,min_comm]
   rw [hpx,← ofReal_norm,norm_real,norm_of_nonneg (le_min h1 h2)]
  have hm_max:AEMeasurable (fun x:R3 => ofReal (max (f x) (f (refl u c x)))^p) (volume.restrict Hpos) :=
   (((reCLM.comp_memLp g).aestronglyMeasurable.aemeasurable.sup
    ((reCLM.comp_memLp g).comp_measurePreserving (h_15 hu c)).aestronglyMeasurable.aemeasurable).ennreal_ofReal.pow_const p).restrict
  rw [hA,hB,← lintegral_add_left' hm_max]
 have hR:∫⁻ x:R3, ‖(g:R3 → ℂ) x‖ₑ^p =
   ∫⁻ x in Hpos, (ofReal (f x)^p+ofReal (f (refl u c x))^p):=by
  have hm_f:AEMeasurable (fun x:R3 => ofReal (f x)^p) (volume.restrict Hpos) :=
   ((reCLM.comp_memLp g).aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const p).restrict
  rw [lintegral_congr_ae (hcoe_g.mono fun x hx => by rw [hx]), hsplit, hfold, ← lintegral_add_left' hm_f]
 rw [hL,hR]
 refine setLIntegral_congr_fun hHpos_m fun x _ => ?_
 rcases le_total (f x) (f (refl u c x)) with h | h <;> simp [h,add_comm]
private lemma polarL2_mem_sublevelSet {R E:ℝ} {u:R3} (hu:‖u‖ = 1) {c:ℝ} (hc:0 < c)
  {g:L2} (hg:g ∈ h_65 R E) :
  polarL2 hu c g ∈ h_65 R E:=by
 rcases hg with ⟨hnn,hsupp,h52,hEnn⟩
 let f:R3 → ℝ:=fun y => ((g:R3 → ℂ) y).re
 have hcoe_p:(polarL2 hu c g:R3 → ℂ) =ᵐ[volume] fun x => (h_33 u c f x:ℂ) :=
  (h_69 hu c g).coeFn_toLp
 have hf_nn:∀ᵐ x ∂volume, 0 ≤ f x:=hnn.mono fun _ h => h.1
 have hf_nn_r:∀ᵐ x ∂volume, 0 ≤ f (refl u c x) :=
  (h_15 hu c).quasiMeasurePreserving.ae hf_nn
 have hsupp_r:∀ᵐ x ∂volume, R ≤ ‖refl u c x‖ → (g:R3 → ℂ) (refl u c x) = 0 :=
  (h_15 hu c).quasiMeasurePreserving.ae hsupp
 refine ⟨?_,?_,?_,?_⟩
 ·
  filter_upwards [hcoe_p,hf_nn,hf_nn_r] with x hx h1 h2
  rw [hx,ofReal_re,ofReal_im]
  refine ⟨?_,rfl⟩
  dsimp [h_33];split_ifs
  · exact le_max_of_le_left h1
  · exact le_min h1 h2
  · exact h1
 ·
  filter_upwards [hcoe_p,hsupp,hsupp_r,hf_nn,hf_nn_r] with x hx hs1 hs2 h1 h2 hR_le
  rw [hx,Complex.ofReal_eq_zero]
  have hfx0:f x = 0:=by dsimp [f];rw [hs1 hR_le];rfl
  dsimp [h_33];split_ifs with hlt hgt
  ·
   have hnorm_gt:‖x‖ < ‖refl u c x‖:=by
    have hsq:=h_78 hu c x
    have:0 < 4*c*(c - inner ℝ x u):=mul_pos (by positivity) (sub_pos.mpr hlt)
    nlinarith [norm_nonneg x,norm_nonneg (refl u c x)]
   have hfr0:f (refl u c x) = 0:=by dsimp [f];rw [hs2 (hR_le.trans hnorm_gt.le)];rfl
   rw [hfx0,hfr0,max_self]
  · rw [hfx0,min_eq_left h2]
  · exact hfx0
 ·
  dsimp [lp52NormSq]
  have h52_eq:eLpNorm (polarL2 hu c g:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume =
    eLpNorm (g:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume:=by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)]
   rw [lintegral_polar_rpow_eq hu c hnn (by norm_num)]
  rw [h52_eq];exact h52
 ·
  refine le_trans ?_ hEnn
  rw [h_32,h_32]
  dsimp [h_56]
  have hL2_eq:∫⁻ x:R3, ofReal (‖(polarL2 hu c g:R3 → ℂ) x‖^2) =
    ∫⁻ x:R3, ofReal (‖(g:R3 → ℂ) x‖^2):=by
   have heq:∀ v:L2, (fun x:R3 => ofReal (‖(v:R3 → ℂ) x‖^2)) = fun x => ‖(v:R3 → ℂ) x‖ₑ^(2:ℝ):=fun v => by
    ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),rpow_two]
   rw [heq,heq]
   exact lintegral_polar_rpow_eq hu c hnn (by norm_num)
  refine add_le_add (le_of_eq hL2_eq) (mul_le_mul_of_nonneg_left
   (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => mul_le_mul_of_nonneg_left ?_ zero_le)) zero_le)
  have ht0:0 < t:=ht
  let Hpos:Set R3 := { x:R3 | inner ℝ x u < c }
  let Hneg:Set R3 := { x:R3 | c < inner ℝ x u }
  have hHpos_m:MeasurableSet Hpos:=(isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hHneg_m:MeasurableSet Hneg:=(isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hdisj:Disjoint Hpos Hneg:=disjoint_left.mpr fun x h1 h2 => by
   change inner ℝ x u < c at h1;change c < inner ℝ x u at h2;linarith
  have hunion_ae:(Hpos ∪ Hneg:Set R3) =ᵐ[volume] univ:=by
   have hc':(Hpos ∪ Hneg)ᶜ = { x:R3 | inner ℝ x u = c }:=by
    ext x;simp only [Set.mem_compl_iff,mem_union,Set.mem_ofPred_eq,Hpos,Hneg]
    constructor
    · intro h;push Not at h;linarith
    · intro h;rintro (h1 | h2) <;> linarith
   rw [ae_eq_univ,hc'];exact h_39 hu c
  have hrefl_pre:refl u c ⁻¹' Hneg = Hpos:=by
   ext x;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Hpos,Hneg,h_68 hu c x]
   constructor <;> intro h <;> linarith
  have hfold4:∀ (φ:R3 → ℝ) (hm_φ:AEStronglyMeasurable φ volume),
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*(φ x - φ y)^2) =
    ∫⁻ x in Hpos, ∫⁻ y in Hpos,
     ofReal
      (heatK t (x - y)*((φ x - φ y)^2+(φ (refl u c x) - φ (refl u c y))^2) +
       heatK t (x - refl u c y)*((φ x - φ (refl u c y))^2+(φ (refl u c x) - φ y)^2)):=by
   intro φ hm_φ
   have hm_φr:AEStronglyMeasurable (fun x => φ (refl u c x)) volume :=
    hm_φ.comp_measurePreserving (h_15 hu c)
   have hmeas_q:∀ (ψ₁ ψ₂:R3 → ℝ) (K:R3 × R3 → ℝ),
     AEStronglyMeasurable ψ₁ volume → AEStronglyMeasurable ψ₂ volume → Continuous K →
     AEMeasurable (fun p:R3 × R3 => ofReal (K p*(ψ₁ p.1 - ψ₂ p.2)^2))
      ((volume.restrict Hpos).prod (volume.restrict Hpos)):=fun ψ₁ ψ₂ K h1 h2 hK =>
    ((hK.aemeasurable.mul (((h1.comp_fst.sub h2.comp_snd).pow 2).aemeasurable)).ennreal_ofReal).mono_measure
     (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
   have hK1_c:Continuous (fun p:R3 × R3 => heatK t (p.1 - p.2)) :=
    h_6.comp (continuous_fst.sub continuous_snd)
   have hK2_c:Continuous (fun p:R3 × R3 => heatK t (p.1 - refl u c p.2)) :=
    h_6.comp (continuous_fst.sub ((by unfold refl;fun_prop:Continuous (refl u c)).comp continuous_snd))
   have hq1:=hmeas_q φ φ _ hm_φ hm_φ hK1_c
   have hq2:=hmeas_q φ (fun y => φ (refl u c y)) _ hm_φ hm_φr hK2_c
   have hq3:=hmeas_q (fun x => φ (refl u c x)) φ _ hm_φr hm_φ hK2_c
   have hq4:=hmeas_q (fun x => φ (refl u c x)) (fun y => φ (refl u c y)) _ hm_φr hm_φr hK1_c
   have hq12:AEMeasurable (fun p:R3 × R3 =>
     ofReal (heatK t (p.1 - p.2)*(φ p.1 - φ p.2)^2) +
     ofReal (heatK t (p.1 - refl u c p.2)*(φ p.1 - φ (refl u c p.2))^2))
     ((volume.restrict Hpos).prod (volume.restrict Hpos)):=hq1.add hq2
   have hq34:AEMeasurable (fun p:R3 × R3 =>
     ofReal (heatK t (p.1 - refl u c p.2)*(φ (refl u c p.1) - φ p.2)^2) +
     ofReal (heatK t (p.1 - p.2)*(φ (refl u c p.1) - φ (refl u c p.2))^2))
     ((volume.restrict Hpos).prod (volume.restrict Hpos)):=hq3.add hq4
   have hq1234:AEMeasurable (fun p:R3 × R3 =>
     (ofReal (heatK t (p.1 - p.2)*(φ p.1 - φ p.2)^2) +
      ofReal (heatK t (p.1 - refl u c p.2)*(φ p.1 - φ (refl u c p.2))^2)) +
     (ofReal (heatK t (p.1 - refl u c p.2)*(φ (refl u c p.1) - φ p.2)^2) +
      ofReal (heatK t (p.1 - p.2)*(φ (refl u c p.1) - φ (refl u c p.2))^2)))
     ((volume.restrict Hpos).prod (volume.restrict Hpos)):=hq12.add hq34
   have hK_sym1:∀ x y:R3, heatK t (refl u c x - refl u c y) = heatK t (x - y):=fun x y => by
    dsimp [heatK];rw [h_48 hu c x y]
   have hK_sym2:∀ x y:R3, heatK t (refl u c x - y) = heatK t (x - refl u c y):=fun x y => by
    dsimp [heatK];conv_lhs => rw [← h_55 hu c y,h_48 hu c x (refl u c y)]
   have hsplit1:∀ ψ:R3 → ℝ≥0∞, ∫⁻ z:R3, ψ z = (∫⁻ z in Hpos, ψ z)+∫⁻ z in Hpos, ψ (refl u c z):=fun ψ => by
    rw [← setLIntegral_univ,setLIntegral_congr hunion_ae.symm,lintegral_union hHneg_m hdisj]
    congr 1
    have h1:=(h_15 hu c).setLIntegral_comp_preimage_emb
     (h_31 hu c).measurableEmbedding ψ Hneg
    rw [hrefl_pre] at h1;exact h1.symm
   calc
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*(φ x - φ y)^2)
     = (∫⁻ x in Hpos, ∫⁻ y:R3, ofReal (heatK t (x - y)*(φ x - φ y)^2)) +
      (∫⁻ x in Hpos, ∫⁻ y:R3, ofReal (heatK t (refl u c x - y)*(φ (refl u c x) - φ y)^2)) :=
      hsplit1 _
    _ = (∫⁻ x in Hpos, ((∫⁻ y in Hpos, ofReal (heatK t (x - y)*(φ x - φ y)^2)) +
       ∫⁻ y in Hpos, ofReal (heatK t (x - refl u c y)*(φ x - φ (refl u c y))^2))) +
      (∫⁻ x in Hpos, ((∫⁻ y in Hpos, ofReal (heatK t (refl u c x - y)*(φ (refl u c x) - φ y)^2)) +
       ∫⁻ y in Hpos, ofReal (heatK t (refl u c x - refl u c y)*(φ (refl u c x) - φ (refl u c y))^2))):=by
      congr 1 <;> refine setLIntegral_congr_fun hHpos_m fun x _ => hsplit1 _
    _ = (∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - p.2)*(φ p.1 - φ p.2)^2)
       ∂((volume.restrict Hpos).prod (volume.restrict Hpos))) +
      (∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - refl u c p.2)*(φ p.1 - φ (refl u c p.2))^2)
       ∂((volume.restrict Hpos).prod (volume.restrict Hpos))) +
      ((∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - refl u c p.2)*(φ (refl u c p.1) - φ p.2)^2)
       ∂((volume.restrict Hpos).prod (volume.restrict Hpos))) +
       (∫⁻ p:R3 × R3, ofReal (heatK t (p.1 - p.2)*(φ (refl u c p.1) - φ (refl u c p.2))^2)
       ∂((volume.restrict Hpos).prod (volume.restrict Hpos)))):=by
      simp_rw [hK_sym1,hK_sym2]
      rw [lintegral_add_left' hq1.lintegral_prod_right',
       lintegral_add_left' hq3.lintegral_prod_right',
       ← lintegral_prod _ hq1, ← lintegral_prod _ hq2,
       ← lintegral_prod _ hq3, ← lintegral_prod _ hq4]
    _ = ∫⁻ p:R3 × R3,
       ((ofReal (heatK t (p.1 - p.2)*(φ p.1 - φ p.2)^2) +
        ofReal (heatK t (p.1 - refl u c p.2)*(φ p.1 - φ (refl u c p.2))^2)) +
        (ofReal (heatK t (p.1 - refl u c p.2)*(φ (refl u c p.1) - φ p.2)^2) +
        ofReal (heatK t (p.1 - p.2)*(φ (refl u c p.1) - φ (refl u c p.2))^2)))
       ∂((volume.restrict Hpos).prod (volume.restrict Hpos)):=by
      rw [← lintegral_add_left' hq1,← lintegral_add_left' hq3,← lintegral_add_left' hq12]
    _ = ∫⁻ x in Hpos, ∫⁻ y in Hpos,
       ofReal
        (heatK t (x - y)*((φ x - φ y)^2+(φ (refl u c x) - φ (refl u c y))^2) +
         heatK t (x - refl u c y)*((φ x - φ (refl u c y))^2+(φ (refl u c x) - φ y)^2)):=by
      have hsum_eq:∀ p:R3 × R3,
        (ofReal (heatK t (p.1 - p.2)*(φ p.1 - φ p.2)^2) +
         ofReal (heatK t (p.1 - refl u c p.2)*(φ p.1 - φ (refl u c p.2))^2)) +
        (ofReal (heatK t (p.1 - refl u c p.2)*(φ (refl u c p.1) - φ p.2)^2) +
         ofReal (heatK t (p.1 - p.2)*(φ (refl u c p.1) - φ (refl u c p.2))^2)) =
        ofReal
         (heatK t (p.1 - p.2)*((φ p.1 - φ p.2)^2+(φ (refl u c p.1) - φ (refl u c p.2))^2) +
          heatK t (p.1 - refl u c p.2)*((φ p.1 - φ (refl u c p.2))^2+(φ (refl u c p.1) - φ p.2)^2)):=fun p => by
       rw [← ofReal_add (mul_nonneg (h_2 ht0 _) (sq_nonneg _)) (mul_nonneg (h_2 ht0 _) (sq_nonneg _)),
        ← ofReal_add (mul_nonneg (h_2 ht0 _) (sq_nonneg _)) (mul_nonneg (h_2 ht0 _) (sq_nonneg _)),
        ← ofReal_add (add_nonneg (mul_nonneg (h_2 ht0 _) (sq_nonneg _)) (mul_nonneg (h_2 ht0 _) (sq_nonneg _)))
         (add_nonneg (mul_nonneg (h_2 ht0 _) (sq_nonneg _)) (mul_nonneg (h_2 ht0 _) (sq_nonneg _)))]
       congr 1;ring
      rw [lintegral_prod _ hq1234]
      refine setLIntegral_congr_fun hHpos_m fun x _ =>
       setLIntegral_congr_fun hHpos_m fun y _ => hsum_eq (x, y)
  have hL_real:∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(polarL2 hu c g:R3 → ℂ) x - (polarL2 hu c g:R3 → ℂ) y‖^2) =
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*(h_33 u c f x - h_33 u c f y)^2):=by
   have hpair:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
     ofReal (heatK t (p.1 - p.2)*‖(polarL2 hu c g:R3 → ℂ) p.1 - (polarL2 hu c g:R3 → ℂ) p.2‖^2) =
     ofReal (heatK t (p.1 - p.2)*(h_33 u c f p.1 - h_33 u c f p.2)^2):=by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoe_p,Measure.quasiMeasurePreserving_snd.ae hcoe_p] with p h1 h2
    rw [h1,h2,← Complex.ofReal_sub,norm_real,norm_eq_abs,sq_abs]
   refine lintegral_congr_ae ?_
   filter_upwards [Measure.ae_ae_of_ae_prod hpair] with x hx
   exact lintegral_congr_ae hx
  have hR_real:∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*‖(g:R3 → ℂ) x - (g:R3 → ℂ) y‖^2) =
    ∫⁻ x:R3, ∫⁻ y:R3, ofReal (heatK t (x - y)*(f x - f y)^2):=by
   have hre_ae:∀ᵐ x ∂volume, (g:R3 → ℂ) x = (f x:ℂ):=hnn.mono fun x hx => Complex.ext rfl (by simp [hx.2])
   have hpair:∀ᵐ p:R3 × R3 ∂(volume.prod volume),
     ofReal (heatK t (p.1 - p.2)*‖(g:R3 → ℂ) p.1 - (g:R3 → ℂ) p.2‖^2) =
     ofReal (heatK t (p.1 - p.2)*(f p.1 - f p.2)^2):=by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hre_ae,Measure.quasiMeasurePreserving_snd.ae hre_ae] with p h1 h2
    rw [h1,h2,← Complex.ofReal_sub,norm_real,norm_eq_abs,sq_abs]
   refine lintegral_congr_ae ?_
   filter_upwards [Measure.ae_ae_of_ae_prod hpair] with x hx
   exact lintegral_congr_ae hx
  have hm_f:AEStronglyMeasurable f volume:=(reCLM.comp_memLp g).aestronglyMeasurable
  have hm_pf:AEStronglyMeasurable (h_33 u c f) volume :=
   (continuous_re.comp_aestronglyMeasurable (h_69 hu c g).aestronglyMeasurable).congr
    (ae_of_all _ fun x => rfl)
  rw [hL_real,hR_real,hfold4 (h_33 u c f) hm_pf,hfold4 f hm_f]
  refine setLIntegral_mono_ae' hHpos_m (ae_of_all _ fun x hx =>
   setLIntegral_mono_ae' hHpos_m (ae_of_all _ fun y hy => ofReal_le_ofReal ?_))
  have hx_lt:inner ℝ x u < c:=hx
  have hy_lt:inner ℝ y u < c:=hy
  have hK_ge:heatK t (x - refl u c y) ≤ heatK t (x - y):=by
   dsimp [heatK]
   refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
   have hd:=dist_refl_sq_sub hu c x y
   have hpos_d:0 < 4*(c - inner ℝ x u)*(c - inner ℝ y u) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx_lt)) (sub_pos.mpr hy_lt)
   have hle_sq:‖x - y‖^2 ≤ ‖x - refl u c y‖^2:=by linarith
   rw [neg_div,neg_div]
   exact neg_le_neg (div_le_div_of_nonneg_right hle_sq (by positivity))
  have hpx:h_33 u c f x = max (f x) (f (refl u c x)):=if_pos hx_lt
  have hpy:h_33 u c f y = max (f y) (f (refl u c y)):=if_pos hy_lt
  have hpxr:h_33 u c f (refl u c x) = min (f x) (f (refl u c x)):=by
   have hgt:c < inner ℝ (refl u c x) u:=by rw [h_68 hu c x];linarith
   dsimp [h_33];rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,h_55 hu c x,min_comm]
  have hpyr:h_33 u c f (refl u c y) = min (f y) (f (refl u c y)):=by
   have hgt:c < inner ℝ (refl u c y) u:=by rw [h_68 hu c y];linarith
   dsimp [h_33];rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,h_55 hu c y,min_comm]
  rw [hpx,hpy,hpxr,hpyr]
  rcases le_total (f x) (f (refl u c x)) with h1 | h1 <;>
  rcases le_total (f y) (f (refl u c y)) with h2 | h2
  · simp only [max_eq_right h1,max_eq_right h2,min_eq_left h1,min_eq_left h2];linarith
  ·
   simp only [max_eq_right h1,max_eq_left h2,min_eq_left h1,min_eq_right h2]
   have hprod:0 ≤ (heatK t (x - y) - heatK t (x - refl u c y)) *
     ((f (refl u c x) - f x)*(f y - f (refl u c y))) :=
    mul_nonneg (sub_nonneg.mpr hK_ge) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
   nlinarith
  ·
   simp only [max_eq_left h1,max_eq_right h2,min_eq_right h1,min_eq_left h2]
   have hprod:0 ≤ (heatK t (x - y) - heatK t (x - refl u c y)) *
     ((f x - f (refl u c x))*(f (refl u c y) - f y)) :=
    mul_nonneg (sub_nonneg.mpr hK_ge) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
   nlinarith
  · simp only [max_eq_left h1,max_eq_left h2,min_eq_right h1,min_eq_right h2];linarith
private noncomputable def h_76 (g:L2):ℝ :=
 ∫ x:R3, ((g:R3 → ℂ) x).re*exp (-‖x‖^2)
private lemma continuous_gaussMom:Continuous h_76:=by
 have hexp2:MemLp (fun x:R3 => (exp (-‖x‖^2):ℂ)) 2 volume:=by
  refine h_17 (by fun_prop) ?_
  have h1:=h_28 (a:=2) (by norm_num)
  refine h1.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_real,norm_of_nonneg (exp_pos _).le,← Real.exp_nat_mul];congr 1;ring
 have hlip:∀ g₁ g₂:L2, ‖h_76 g₁ - h_76 g₂‖ ≤ ‖hexp2.toLp (fun x => (exp (-‖x‖^2):ℂ))‖*‖g₁ - g₂‖:=by
  intro g₁ g₂
  have hi:∀ g:L2, Integrable (fun x:R3 => ((g:R3 → ℂ) x).re*exp (-‖x‖^2)) volume:=fun g =>
   (h_7 (Lp.memLp g) hexp2).norm.mono'
    ((reCLM.comp_memLp g).aestronglyMeasurable.mul
     (by fun_prop:Continuous fun x:R3 => exp (-‖x‖^2)).aestronglyMeasurable)
    (ae_of_all _ fun x => by
     rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), norm_mul, norm_real,
      norm_of_nonneg (exp_pos _).le]
     exact mul_le_mul_of_nonneg_right (abs_re_le_norm _) (exp_pos _).le)
  dsimp [h_76]
  rw [← integral_sub (hi g₁) (hi g₂)]
  have hle1:‖∫ x:R3, (((g₁:R3 → ℂ) x).re*exp (-‖x‖^2) - ((g₂:R3 → ℂ) x).re*exp (-‖x‖^2))‖ ≤
    ∫ x:R3, ‖(g₁ - g₂:L2) x‖*exp (-‖x‖^2):=by
   refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ((hi g₁).sub (hi g₂)).norm
    ((h_7 (Lp.memLp (g₁ - g₂)) hexp2).norm.congr (ae_of_all _ fun x => by
     dsimp only;rw [norm_mul,norm_real,norm_of_nonneg (exp_pos _).le])) ?_)
   filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
   rw [← sub_mul,norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),hx,Pi.sub_apply,← sub_re]
   exact mul_le_mul_of_nonneg_right (abs_re_le_norm _) (exp_pos _).le
  have hcs:=h_37 hexp2
   ((Lp.memLp (g₁ - g₂)).mono (continuous_ofReal.comp_aestronglyMeasurable (Lp.memLp (g₁ - g₂)).aestronglyMeasurable.norm)
    (ae_of_all _ fun x => by rw [norm_real,norm_of_nonneg (norm_nonneg _)]))
  have hint_r:Integrable (fun x:R3 => exp (-‖x‖^2)*‖(g₁ - g₂:L2) x‖) volume :=
   (h_7 hexp2 (Lp.memLp (g₁ - g₂))).norm.congr (ae_of_all _ fun x => by
    dsimp only;rw [norm_mul,norm_real,norm_of_nonneg (exp_pos _).le])
  have heq_i:‖∫ x:R3, (exp (-‖x‖^2):ℂ)*(‖(g₁ - g₂:L2) x‖:ℂ)‖ =
    ∫ x:R3, ‖(g₁ - g₂:L2) x‖*exp (-‖x‖^2):=by
   have hfun:(fun x:R3 => (exp (-‖x‖^2):ℂ)*(‖(g₁ - g₂:L2) x‖:ℂ)) =
     fun x => Complex.ofRealCLM (exp (-‖x‖^2)*‖(g₁ - g₂:L2) x‖):=by ext x;simp
   rw [hfun,ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_r]
   simp only [Complex.ofRealCLM_apply, norm_real,
    norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _))]
   exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [heq_i] at hcs
  have hnorm_n:‖((Lp.memLp (g₁ - g₂)).mono (continuous_ofReal.comp_aestronglyMeasurable
    (Lp.memLp (g₁ - g₂)).aestronglyMeasurable.norm)
    (ae_of_all _ fun x => by rw [norm_real,norm_of_nonneg (norm_nonneg _)])).toLp
    (fun x => (‖(g₁ - g₂:L2) x‖:ℂ))‖ = ‖g₁ - g₂‖:=by
   rw [h_8,
    show ‖g₁ - g₂‖ = sqrt (∫ x:R3, ‖(g₁ - g₂:L2) x‖^2) by
     have h1:=h_8 (Lp.memLp (g₁ - g₂));rwa [Lp.toLp_coeFn] at h1]
   congr 1;refine integral_congr_ae (ae_of_all _ fun x => by
    dsimp only;rw [norm_real,norm_of_nonneg (norm_nonneg _)])
  rw [hnorm_n] at hcs
  exact hle1.trans hcs
 let K:ℝ≥0:=⟨‖hexp2.toLp (fun x => (exp (-‖x‖^2):ℂ))‖,norm_nonneg _⟩
 exact (LipschitzWith.of_dist_le_mul (K:=K) fun g₁ g₂ => by
  rw [dist_eq_norm,dist_eq_norm];exact hlip g₁ g₂).continuous
private lemma polar_ae_le_of_isMaxOn_gaussMom {R E:ℝ} {g:L2}
  (hg:g ∈ h_65 R E) (hmax:IsMaxOn h_76 (h_65 R E) g)
  {u:R3} (hu:‖u‖ = 1) {c:ℝ} (hc:0 < c) :
  ∀ᵐ x ∂(volume.restrict { x:R3 | inner ℝ x u < c }),
   ((g:R3 → ℂ) (refl u c x)).re ≤ ((g:R3 → ℂ) x).re:=by
 let f:R3 → ℝ:=fun x => ((g:R3 → ℂ) x).re
 let Hpos:Set R3 := { x:R3 | inner ℝ x u < c }
 let Hneg:Set R3 := { x:R3 | c < inner ℝ x u }
 have hHpos_m:MeasurableSet Hpos:=(isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
 have hHneg_m:MeasurableSet Hneg:=(isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
 have hdisj:Disjoint Hpos Hneg:=disjoint_left.mpr fun x h1 h2 => by
  change inner ℝ x u < c at h1;change c < inner ℝ x u at h2;linarith
 have hunion_ae:(Hpos ∪ Hneg:Set R3) =ᵐ[volume] univ:=by
  have hc':(Hpos ∪ Hneg)ᶜ = { x:R3 | inner ℝ x u = c }:=by
   ext x;simp only [Set.mem_compl_iff,mem_union,Set.mem_ofPred_eq,Hpos,Hneg]
   constructor
   · intro h;push Not at h;linarith
   · intro h;rintro (h1 | h2) <;> linarith
  rw [ae_eq_univ,hc'];exact h_39 hu c
 have hrefl_pre:refl u c ⁻¹' Hneg = Hpos:=by
  ext x;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Hpos,Hneg,h_68 hu c x]
  constructor <;> intro h <;> linarith
 have hexp2:MemLp (fun x:R3 => (exp (-‖x‖^2):ℂ)) 2 volume:=by
  refine h_17 (by fun_prop) ?_
  refine (h_28 (a:=2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_real,norm_of_nonneg (exp_pos _).le,← Real.exp_nat_mul];congr 1;ring
 have hi_g:∀ v:L2, Integrable (fun x:R3 => ((v:R3 → ℂ) x).re*exp (-‖x‖^2)) volume:=fun v =>
  (h_7 (Lp.memLp v) hexp2).norm.mono'
   ((reCLM.comp_memLp v).aestronglyMeasurable.mul
    (by fun_prop:Continuous fun x:R3 => exp (-‖x‖^2)).aestronglyMeasurable)
   (ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), norm_mul, norm_real,
     norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (abs_re_le_norm _) (exp_pos _).le)
 let p:L2:=polarL2 hu c g
 have hp_mem:p ∈ h_65 R E:=polarL2_mem_sublevelSet hu hc hg
 have hle0:h_76 p - h_76 g ≤ 0:=sub_nonpos.mpr (hmax hp_mem)
 have hdiff_int:Integrable (fun x:R3 => (h_33 u c f x - f x)*exp (-‖x‖^2)) volume:=by
  have hsub:=(hi_g p).sub (hi_g g)
  refine hsub.congr ?_
  filter_upwards [(h_69 hu c g).coeFn_toLp] with x hx
  dsimp only [Pi.sub_apply,p,f,polarL2];rw [hx,ofReal_re];ring
 have hdiff_eq:h_76 p - h_76 g =
   ∫ x in Hpos, (exp (-‖x‖^2) - exp (-‖refl u c x‖^2))*max 0 (f (refl u c x) - f x):=by
  have h1:h_76 p - h_76 g = ∫ x:R3, (h_33 u c f x - f x)*exp (-‖x‖^2):=by
   dsimp [h_76];rw [← integral_sub (hi_g p) (hi_g g)]
   refine integral_congr_ae ?_
   filter_upwards [(h_69 hu c g).coeFn_toLp] with x hx
   dsimp only [p,f,polarL2];rw [hx,ofReal_re];ring
  rw [h1, ← setIntegral_univ, setIntegral_congr_set hunion_ae.symm,
   setIntegral_union hdisj hHneg_m hdiff_int.integrableOn hdiff_int.integrableOn]
  have hneg_fold:∫ x in Hneg, (h_33 u c f x - f x)*exp (-‖x‖^2) =
    ∫ x in Hpos, (h_33 u c f (refl u c x) - f (refl u c x))*exp (-‖refl u c x‖^2):=by
   have htr:=(h_15 hu c).setIntegral_preimage_emb
    (h_31 hu c).measurableEmbedding (fun x => (h_33 u c f x - f x)*exp (-‖x‖^2)) Hneg
   rw [hrefl_pre] at htr;exact htr.symm
  have hi_neg_r:IntegrableOn (fun x => (h_33 u c f (refl u c x) - f (refl u c x))*exp (-‖refl u c x‖^2)) Hpos volume:=by
   have h1':=((h_15 hu c).integrable_comp_emb (h_31 hu c).measurableEmbedding).mpr hdiff_int
   exact h1'.integrableOn
  rw [hneg_fold,← integral_add hdiff_int.integrableOn hi_neg_r]
  refine setIntegral_congr_fun hHpos_m fun x hx => ?_
  have hlt:inner ℝ x u < c:=hx
  have hgt:c < inner ℝ (refl u c x) u:=by rw [h_68 hu c x];linarith
  have hpx:h_33 u c f x = max (f x) (f (refl u c x)):=if_pos hlt
  have hpxr:h_33 u c f (refl u c x) = min (f x) (f (refl u c x)):=by
   dsimp [h_33];rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,h_55 hu c x,min_comm]
  rw [hpx,hpxr]
  rcases le_total (f x) (f (refl u c x)) with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_right (sub_nonneg.mpr h)];ring
  · rw [max_eq_left h,min_eq_right h,max_eq_left (sub_nonpos.mpr h)];ring
 have hint_pos:IntegrableOn (fun x => (exp (-‖x‖^2) - exp (-‖refl u c x‖^2))*max 0 (f (refl u c x) - f x)) Hpos volume:=by
  have hi_neg_r:IntegrableOn (fun x => (h_33 u c f (refl u c x) - f (refl u c x))*exp (-‖refl u c x‖^2)) Hpos volume :=
   (((h_15 hu c).integrable_comp_emb (h_31 hu c).measurableEmbedding).mpr hdiff_int).integrableOn
  refine (hdiff_int.integrableOn.add hi_neg_r).congr_fun (fun x hx => ?_) hHpos_m
  have hlt:inner ℝ x u < c:=hx
  have hgt:c < inner ℝ (refl u c x) u:=by rw [h_68 hu c x];linarith
  have hpx:h_33 u c f x = max (f x) (f (refl u c x)):=if_pos hlt
  have hpxr:h_33 u c f (refl u c x) = min (f x) (f (refl u c x)):=by
   dsimp [h_33];rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,h_55 hu c x,min_comm]
  dsimp only [Pi.add_apply];rw [hpx,hpxr]
  rcases le_total (f x) (f (refl u c x)) with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_right (sub_nonneg.mpr h)];ring
  · rw [max_eq_left h,min_eq_right h,max_eq_left (sub_nonpos.mpr h)];ring
 have hnn_int:∀ x ∈ Hpos, 0 ≤ (exp (-‖x‖^2) - exp (-‖refl u c x‖^2))*max 0 (f (refl u c x) - f x):=fun x hx => by
  have hsq:=h_78 hu c x
  have hpos_d:0 < 4*c*(c - inner ℝ x u):=mul_pos (by positivity) (sub_pos.mpr hx)
  have hlt_e:exp (-‖refl u c x‖^2) < exp (-‖x‖^2):=Real.exp_lt_exp.mpr (by linarith)
  exact mul_nonneg (sub_nonneg.mpr hlt_e.le) (le_max_left _ _)
 have hint_eq0:∫ x in Hpos, (exp (-‖x‖^2) - exp (-‖refl u c x‖^2))*max 0 (f (refl u c x) - f x) = 0 :=
  le_antisymm (hdiff_eq ▸ hle0) (setIntegral_nonneg hHpos_m hnn_int)
 have hae0:=(integral_eq_zero_iff_of_nonneg_ae
  (ae_restrict_of_forall_mem hHpos_m hnn_int) hint_pos).mp hint_eq0
 filter_upwards [hae0,ae_restrict_mem hHpos_m] with x hx0 hx
 have hsq:=h_78 hu c x
 have hpos_d:0 < 4*c*(c - inner ℝ x u):=mul_pos (by positivity) (sub_pos.mpr hx)
 have hlt_e:0 < exp (-‖x‖^2) - exp (-‖refl u c x‖^2) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
 have hm0:max 0 (f (refl u c x) - f x) = 0:=(mul_eq_zero.mp hx0).resolve_left hlt_e.ne'
 have hle':f (refl u c x) - f x ≤ 0:=hm0 ▸ le_max_right 0 _
 linarith
private noncomputable def e0:R3:=EuclideanSpace.single 0 (1:ℝ)
private lemma norm_e0:‖e0‖ = 1:=by
 dsimp [e0];rw [PiLp.norm_single];norm_num
private lemma exists_radial_sublevel {R E:ℝ} (hR:0 < R) (hE:0 < E)
  (hne:(h_65 R E).Nonempty) :
  ∃ (g:L2) (gRad:ℝ → ℝ),
   g ∈ h_65 R E ∧
   (∀ r:ℝ, 0 < r → 0 ≤ gRad r) ∧
   AntitoneOn gRad (Ioi 0) ∧
   (∀ᵐ x ∂volume, (g:R3 → ℂ) x = (gRad ‖x‖:ℂ)):=by
 obtain ⟨g,hg_mem,hg_max⟩:=(isCompact_sublevelSet hR hE).exists_isMaxOn hne continuous_gaussMom.continuousOn
 let f:R3 → ℝ:=fun x => ((g:R3 → ℂ) x).re
 have hf_int:Integrable f volume:=by
  have:Fact (volume (ball (0:R3) R) < ⊤):=⟨MeasureTheory.measure_ball_lt_top⟩
  have h1:Integrable (fun x:R3 => (ball (0:R3) R).indicator f x) volume :=
   (integrable_indicator_iff isOpen_ball.measurableSet).mpr
    (((reCLM.comp_memLp g).restrict (ball (0:R3) R)).integrable one_le_two)
  refine h1.congr ?_
  filter_upwards [hg_mem.2.1] with x hx
  by_cases hbx:x ∈ ball (0:R3) R
  · rw [Set.indicator_of_mem hbx]
  ·
   rw [Set.indicator_of_notMem hbx];dsimp [f]
   have hge:R ≤ ‖x‖:=by simpa [mem_ball] using hbx
   rw [hx hge];rfl
 let moll:ℝ → R3 → ℝ:=fun ε x => ∫ y:R3, heatK ε (x - y)*f y
 have hmoll_cont:∀ {ε:ℝ}, 0 < ε → Continuous (moll ε):=fun {ε} hε => by
  refine continuous_of_dominated (bound:=fun y => (4*Real.pi*ε)^(-(3:ℝ)/2)*‖f y‖) ?_ ?_ (hf_int.norm.const_mul _) ?_
  ·
   intro x
   exact (h_6.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  ·
   intro x;refine ae_of_all _ fun y => ?_
   rw [norm_mul,norm_of_nonneg (h_2 hε _)]
   refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
   dsimp [heatK]
   have hexp:exp (-‖x - y‖^2/(4*ε)) ≤ 1:=by
    have h0:0 ≤ ‖x - y‖^2/(4*ε):=by positivity
    exact exp_le_one_iff.mpr (by rw [neg_div];linarith)
   simpa using mul_le_mul_of_nonneg_left hexp (by positivity)
  · refine ae_of_all _ fun y => (h_6.comp (continuous_id.sub continuous_const)).mul continuous_const
 have hmoll_nn:∀ {ε:ℝ}, 0 < ε → ∀ x:R3, 0 ≤ moll ε x:=fun {ε} hε x =>
  integral_nonneg_of_ae (hg_mem.1.mono fun y hy => mul_nonneg (h_2 hε _) hy.1)
 have hmoll_anti_lt:∀ {ε:ℝ}, 0 < ε → ∀ x₁ x₂:R3, ‖x₁‖ < ‖x₂‖ → moll ε x₂ ≤ moll ε x₁:=by
  intro ε hε x₁ x₂ hlt
  have hd_ne:x₂ - x₁ ≠ 0:=by intro h0;have:=sub_eq_zero.mp h0;subst this;linarith
  have hd_pos:0 < ‖x₂ - x₁‖:=norm_pos_iff.mpr hd_ne
  let u:R3:=‖x₂ - x₁‖⁻¹ • (x₂ - x₁)
  have hu:‖u‖ = 1:=by dsimp [u];rw [norm_smul,norm_of_nonneg (by positivity),inv_mul_cancel₀ hd_pos.ne']
  let c:ℝ:=(‖x₂‖^2 - ‖x₁‖^2)/(2*‖x₂ - x₁‖)
  have hc:0 < c:=by
   dsimp [c];refine div_pos ?_ (by positivity)
   nlinarith [norm_nonneg x₁,norm_nonneg x₂]
  have hx1_inner:inner ℝ x₁ u - c = -(‖x₂ - x₁‖/2):=by
   dsimp [u,c]
   rw [inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq]
   have hsq:‖x₂ - x₁‖^2 = ‖x₂‖^2 - 2*inner ℝ x₁ x₂+‖x₁‖^2:=by
    rw [norm_sub_sq_real,real_inner_comm]
   field_simp [hd_pos.ne'];linarith
  have hx1_Hpos:inner ℝ x₁ u < c:=by linarith
  have hrefl_x1:refl u c x₁ = x₂:=by
   dsimp [refl];rw [hx1_inner]
   have h1:2 * -(‖x₂ - x₁‖/2) = -‖x₂ - x₁‖:=by ring
   rw [h1,neg_smul,sub_neg_eq_add];dsimp [u]
   rw [smul_smul,mul_inv_cancel₀ hd_pos.ne',one_smul];abel
  let Hpos:Set R3 := { y:R3 | inner ℝ y u < c }
  let Hneg:Set R3 := { y:R3 | c < inner ℝ y u }
  have hHpos_m:MeasurableSet Hpos:=(isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hHneg_m:MeasurableSet Hneg:=(isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hdisj:Disjoint Hpos Hneg:=disjoint_left.mpr fun y h1 h2 => by
   change inner ℝ y u < c at h1;change c < inner ℝ y u at h2;linarith
  have hunion_ae:(Hpos ∪ Hneg:Set R3) =ᵐ[volume] univ:=by
   have hc':(Hpos ∪ Hneg)ᶜ = { y:R3 | inner ℝ y u = c }:=by
    ext y;simp only [Set.mem_compl_iff,mem_union,Set.mem_ofPred_eq,Hpos,Hneg]
    constructor
    · intro h;push Not at h;linarith
    · intro h;rintro (h1 | h2) <;> linarith
   rw [ae_eq_univ,hc'];exact h_39 hu c
  have hrefl_pre:refl u c ⁻¹' Hneg = Hpos:=by
   ext y;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Hpos,Hneg,h_68 hu c y]
   constructor <;> intro h <;> linarith
  have hi_k:∀ x:R3, Integrable (fun y:R3 => heatK ε (x - y)*f y) volume:=fun x =>
   (hf_int.norm.const_mul ((4*Real.pi*ε)^(-(3:ℝ)/2))).mono'
    ((h_6.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (ae_of_all _ fun y => by
     rw [norm_mul,norm_of_nonneg (h_2 hε _)]
     refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
     dsimp [heatK]
     have hexp:exp (-‖x - y‖^2/(4*ε)) ≤ 1:=by
      have h0:0 ≤ ‖x - y‖^2/(4*ε):=by positivity
      exact exp_le_one_iff.mpr (by rw [neg_div];linarith)
     simpa using mul_le_mul_of_nonneg_left hexp (by positivity))
  have hsub_eq:moll ε x₁ - moll ε x₂ =
    ∫ y in Hpos, (heatK ε (x₁ - y) - heatK ε (x₁ - refl u c y))*(f y - f (refl u c y)):=by
   have hsub_i:Integrable (fun y:R3 => heatK ε (x₁ - y)*f y - heatK ε (x₂ - y)*f y) volume :=
    (hi_k x₁).sub (hi_k x₂)
   dsimp [moll]
   rw [← integral_sub (hi_k x₁) (hi_k x₂), ← setIntegral_univ, setIntegral_congr_set hunion_ae.symm,
    setIntegral_union hdisj hHneg_m hsub_i.integrableOn hsub_i.integrableOn]
   have hfold:∫ y in Hneg, (heatK ε (x₁ - y)*f y - heatK ε (x₂ - y)*f y) =
     ∫ y in Hpos, (heatK ε (x₁ - refl u c y)*f (refl u c y) - heatK ε (x₂ - refl u c y)*f (refl u c y)):=by
    have htr:=(h_15 hu c).setIntegral_preimage_emb
     (h_31 hu c).measurableEmbedding
     (fun y => heatK ε (x₁ - y)*f y - heatK ε (x₂ - y)*f y) Hneg
    rw [hrefl_pre] at htr;exact htr.symm
   have hi_r:IntegrableOn (fun y => heatK ε (x₁ - refl u c y)*f (refl u c y) - heatK ε (x₂ - refl u c y)*f (refl u c y)) Hpos volume :=
    (((h_15 hu c).integrable_comp_emb (h_31 hu c).measurableEmbedding).mpr
     ((hi_k x₁).sub (hi_k x₂))).integrableOn
   rw [hfold,← integral_add hsub_i.integrableOn hi_r]
   refine setIntegral_congr_fun hHpos_m fun y _ => ?_
   have hK_eq1:heatK ε (x₂ - y) = heatK ε (x₁ - refl u c y):=by
    dsimp [heatK];rw [← hrefl_x1]
    conv_lhs => rw [← h_55 hu c y,h_48 hu c x₁ (refl u c y)]
   have hK_eq2:heatK ε (x₂ - refl u c y) = heatK ε (x₁ - y):=by
    dsimp [heatK];rw [← hrefl_x1,h_48 hu c x₁ y]
   rw [hK_eq1,hK_eq2];ring
  have hnn_int:0 ≤ moll ε x₁ - moll ε x₂:=by
   rw [hsub_eq]
   refine integral_nonneg_of_ae ?_
   filter_upwards [polar_ae_le_of_isMaxOn_gaussMom hg_mem hg_max hu hc,ae_restrict_mem hHpos_m] with y hy_le hy
   have hK_ge:heatK ε (x₁ - refl u c y) ≤ heatK ε (x₁ - y):=by
    dsimp [heatK]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have hd:=dist_refl_sq_sub hu c x₁ y
    have hpos_d:0 < 4*(c - inner ℝ x₁ u)*(c - inner ℝ y u) :=
     mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx1_Hpos)) (sub_pos.mpr hy)
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) (by positivity))
   exact mul_nonneg (sub_nonneg.mpr hK_ge) (sub_nonneg.mpr hy_le)
  linarith
 have hmoll_anti:∀ {ε:ℝ}, 0 < ε → ∀ x₁ x₂:R3, ‖x₁‖ ≤ ‖x₂‖ → moll ε x₂ ≤ moll ε x₁:=by
  intro ε hε x₁ x₂ hle
  rcases eq_or_lt_of_le hle with heq | hlt
  ·
   by_cases hx2:x₂ = 0
   · subst hx2;have hx1:x₁ = 0:=norm_eq_zero.mp (by simpa using heq);subst hx1;exact le_rfl
   ·
    have hx2_pos:0 < ‖x₂‖:=norm_pos_iff.mpr hx2
    have hseq:Tendsto (fun n:ℕ => moll ε ((1+((n:ℝ)+1)⁻¹) • x₂)) atTop (𝓝 (moll ε x₂)):=by
     have hs:Tendsto (fun n:ℕ => (1+((n:ℝ)+1)⁻¹) • x₂) atTop (𝓝 (((1:ℝ)+0) • x₂)) :=
      ((tendsto_const_nhds (x:=(1:ℝ))).add
       (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).smul_const x₂
     rw [add_zero,one_smul] at hs
     exact (hmoll_cont hε).continuousAt.tendsto.comp hs
    refine le_of_tendsto hseq (Eventually.of_forall fun n => hmoll_anti_lt hε x₁ _ ?_)
    rw [norm_smul,norm_of_nonneg (by positivity),heq]
    have hinv:0 < ((n:ℝ)+1)⁻¹:=by positivity
    nlinarith
  · exact hmoll_anti_lt hε x₁ x₂ hlt
 have hmoll_rad:∀ {ε:ℝ}, 0 < ε → ∀ x:R3, moll ε x = moll ε (‖x‖ • e0):=fun {ε} hε x => by
  have hn:‖‖x‖ • e0‖ = ‖x‖:=by rw [norm_smul,norm_of_nonneg (norm_nonneg _),norm_e0,mul_one]
  exact le_antisymm (hmoll_anti hε _ _ hn.le) (hmoll_anti hε _ _ hn.ge)
 let mollC:ℕ → R3 → ℂ:=fun n x => ∫ y:R3, (heatK (((n:ℝ)+1)⁻¹) (x - y):ℂ)*(g:R3 → ℂ) y
 have hmollC_mem:∀ n:ℕ, MemLp (mollC n) 2 volume:=fun n =>
  h_54 (h_5 (by positivity)).ofReal (Lp.memLp g)
 let mL2:ℕ → L2:=fun n => (hmollC_mem n).toLp (mollC n)
 have hmollC_eq:∀ n:ℕ, ∀ x:R3, mollC n x = (moll (((n:ℝ)+1)⁻¹) x:ℂ):=fun n x => by
  dsimp [mollC,moll]
  have hi:Integrable (fun y:R3 => heatK (((n:ℝ)+1)⁻¹) (x - y)*f y) volume :=
   (hf_int.norm.const_mul ((4*Real.pi*((n:ℝ)+1)⁻¹)^(-(3:ℝ)/2))).mono'
    ((h_6.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (ae_of_all _ fun y => by
     rw [norm_mul,norm_of_nonneg (h_2 (by positivity) _)]
     refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
     dsimp [heatK]
     have hexp:exp (-‖x - y‖^2/(4*((n:ℝ)+1)⁻¹)) ≤ 1:=by
      have h0:0 ≤ ‖x - y‖^2/(4*((n:ℝ)+1)⁻¹):=by positivity
      exact exp_le_one_iff.mpr (by rw [neg_div];linarith)
     simpa using mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [← Complex.ofRealCLM_apply,← Complex.ofRealCLM.integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [hg_mem.1] with y hy
  have hgy:(g:R3 → ℂ) y = (f y:ℂ):=Complex.ext rfl (by simp [hy.2])
  simp [hgy]
 have hmL2_norm_le:∀ n:ℕ, ‖mL2 n‖ ≤ ‖g‖:=fun n => by
  rw [← h_30 (mL2 n), ← h_30 g,
   show ‖h_0 (mL2 n)‖ = sqrt (∫ ξ:R3, ‖(h_0 (mL2 n):R3 → ℂ) ξ‖^2) by
    have h1:=h_8 (Lp.memLp (h_0 (mL2 n)));rwa [Lp.toLp_coeFn] at h1,
   show ‖h_0 g‖ = sqrt (∫ ξ:R3, ‖(h_0 g:R3 → ℂ) ξ‖^2) by
    have h1:=h_8 (Lp.memLp (h_0 g));rwa [Lp.toLp_coeFn] at h1]
  refine Real.sqrt_le_sqrt (integral_mono_ae (h_1 (Lp.memLp _))
   (h_1 (Lp.memLp _)) ?_)
  have hF:(h_0 (mL2 n):R3 → ℂ) =ᵐ[volume]
    fun ξ => 𝓕 (fun x => (heatK (((n:ℝ)+1)⁻¹) x:ℂ)) ξ*(h_0 g:R3 → ℂ) ξ:=by
   have h0:=h_58 (h_5 (by positivity:0 < ((n:ℝ)+1)⁻¹)).ofReal (Lp.memLp g)
   rw [Lp.toLp_coeFn] at h0;exact h0
  filter_upwards [hF] with ξ hξ
  rw [hξ, h_43 (by positivity) ξ, norm_mul, norm_real,
   norm_of_nonneg (exp_pos _).le, mul_pow]
  have hle1:exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2) ≤ 1:=by
   have h0:0 ≤ 4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2:=by positivity
   exact exp_le_one_iff.mpr (by linarith)
  have hsq1:exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2)^2 ≤ 1:=by nlinarith [exp_pos (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2)]
  simpa using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
 have hmL2_lim:Tendsto mL2 atTop (𝓝 g):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim:Tendsto (fun n:ℕ => ‖mL2 n - g‖^2) atTop (𝓝 0):=by
   have hpl:∀ n:ℕ, ‖mL2 n - g‖^2 =
     ∫ ξ:R3, (1 - exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2))^2*‖(h_0 g:R3 → ℂ) ξ‖^2:=fun n => by
    rw [← h_30 (mL2 n - g),h_24,map_sub h_0]
    have hF:(h_0 (mL2 n):R3 → ℂ) =ᵐ[volume]
      fun ξ => 𝓕 (fun x => (heatK (((n:ℝ)+1)⁻¹) x:ℂ)) ξ*(h_0 g:R3 → ℂ) ξ:=by
     have h0:=h_58 (h_5 (by positivity:0 < ((n:ℝ)+1)⁻¹)).ofReal (Lp.memLp g)
     rw [Lp.toLp_coeFn] at h0;exact h0
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h_0 (mL2 n)) (h_0 g),hF] with ξ hsub hξ
    rw [hsub,Pi.sub_apply,hξ,h_43 (by positivity) ξ]
    have hfac:(((exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2):ℝ):ℂ)*(h_0 g:R3 → ℂ) ξ -
      (h_0 g:R3 → ℂ) ξ) =
      (((exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2) - 1:ℝ):ℂ))*(h_0 g:R3 → ℂ) ξ:=by
     push_cast;ring
    rw [hfac,norm_mul,norm_real,norm_eq_abs,mul_pow,sq_abs]
    ring
   simp_rw [hpl]
   have h0:(0:ℝ) = ∫ _ξ:R3, (0:ℝ):=by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun ξ => ‖(h_0 g:R3 → ℂ) ξ‖^2)
    (fun n => ((by fun_prop:Continuous fun ξ:R3 => (1 - exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2))^2).aestronglyMeasurable.mul
     ((Lp.memLp (h_0 g)).aestronglyMeasurable.norm.pow 2)))
    (h_1 (Lp.memLp _))
    (fun n => ae_of_all _ fun ξ => by
     rw [norm_of_nonneg (by positivity)]
     have h0':0 ≤ 4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2:=by positivity
     have he1:exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2) ≤ 1:=exp_le_one_iff.mpr (by linarith)
     have hsq1:(1 - exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2))^2 ≤ 1:=by
      nlinarith [exp_pos (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2)]
     simpa using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _))
    (ae_of_all _ fun ξ => by
     have hinv:Tendsto (fun n:ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
     have harg:Tendsto (fun n:ℕ => -4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2) atTop (𝓝 0):=by
      have h1:=(hinv.const_mul (-4*Real.pi^2)).mul_const (‖ξ‖^2)
      simpa only [mul_zero,zero_mul] using h1
     have hexp:Tendsto (fun n:ℕ => (1 - exp (-4*Real.pi^2*((n:ℝ)+1)⁻¹*‖ξ‖^2))^2) atTop (𝓝 ((1 - exp 0)^2)) :=
      ((tendsto_const_nhds.sub (continuous_exp.continuousAt.tendsto.comp harg)).pow 2)
     simp only [Real.exp_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hexp
     simpa using hexp.mul_const (‖(h_0 g:R3 → ℂ) ξ‖^2))
  have hsqrt:Tendsto (fun n:ℕ => sqrt (‖mL2 n - g‖^2)) atTop (𝓝 (sqrt 0)) :=
   Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
 have hmeas_lim:TendstoInMeasure volume (fun n => (mL2 n:R3 → ℂ)) atTop (g:R3 → ℂ):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p:=2) (by norm_num)
   (fun n => (Lp.memLp (mL2 n)).aestronglyMeasurable) (Lp.memLp g).aestronglyMeasurable ?_
  have hnorm0:Tendsto (fun n => ‖mL2 n - g‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp hmL2_lim
  have heq:(fun n => eLpNorm ((mL2 n:R3 → ℂ) - (g:R3 → ℂ)) 2 volume) = fun n => ofReal ‖mL2 n - g‖:=by
   ext n;rw [← eLpNorm_congr_ae (Lp.coeFn_sub (mL2 n) g),Lp.norm_def,ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [heq]
  have h1:Tendsto (fun n => ofReal ‖mL2 n - g‖) atTop (𝓝 (ofReal 0)) :=
   ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
  rwa [ofReal_zero] at h1
 obtain ⟨ns,_,hns_ae⟩:=hmeas_lim.exists_seq_tendsto_ae
 let gRadEnn:ℝ → ℝ≥0∞:=fun r => liminf (fun k => ofReal (moll (((ns k:ℝ)+1)⁻¹) (r • e0))) atTop
 let gRad:ℝ → ℝ:=fun r => (gRadEnn r).toReal
 have hgRad_bd:∀ {r:ℝ}, 0 < r → gRadEnn r ≤ ofReal (‖g‖*r^(-(3:ℝ)/2)):=fun {r} hr => by
  dsimp only [gRadEnn]
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun n => iInf_le_of_le n (iInf_le_of_le le_rfl (ofReal_le_ofReal ?_))
  have hstr:=strauss_radial_bound (h:=fun s => moll (((ns n:ℝ)+1)⁻¹) (s • e0)) (f:=mL2 (ns n))
   (fun s _ => hmoll_nn (by positivity) _)
   (fun s₁ hs₁ s₂ hs₂ hle => hmoll_anti (by positivity) _ _ (by
    rw [norm_smul,norm_smul,norm_of_nonneg hs₁.le,norm_of_nonneg hs₂.le,norm_e0,mul_one,mul_one];exact hle))
   ((hmollC_mem (ns n)).coeFn_toLp.mono fun x hx => by rw [hx,hmollC_eq,hmoll_rad (by positivity) x])
   hr
  exact hstr.trans (mul_le_mul_of_nonneg_right (hmL2_norm_le (ns n)) (rpow_nonneg hr.le _))
 refine ⟨g,gRad,hg_mem,fun _ _ => toReal_nonneg,?_,?_⟩
 ·
  intro r₁ hr₁ r₂ hr₂ hle
  have hmono:gRadEnn r₂ ≤ gRadEnn r₁:=by
   dsimp [gRadEnn];rw [Filter.liminf_eq_iSup_iInf_of_nat,Filter.liminf_eq_iSup_iInf_of_nat]
   refine iSup_mono fun n => iInf_mono fun i => iInf_mono fun _ => ofReal_le_ofReal ?_
   exact hmoll_anti (by positivity) _ _ (by
    rw [norm_smul,norm_smul,norm_of_nonneg hr₁.le,norm_of_nonneg hr₂.le,norm_e0,mul_one,mul_one];exact hle)
  exact toReal_mono ((hgRad_bd hr₁).trans_lt ofReal_lt_top).ne hmono
 ·
  have hall:=ae_all_iff.mpr fun k:ℕ => (hmollC_mem (ns k)).coeFn_toLp
  filter_upwards [hns_ae,hall,hg_mem.1] with x hlimx hcoe hxnn
  have hlim_re:Tendsto (fun k => moll (((ns k:ℝ)+1)⁻¹) (‖x‖ • e0)) atTop (𝓝 (((g:R3 → ℂ) x).re)):=by
   have h1:Tendsto (fun k => ((mL2 (ns k):R3 → ℂ) x).re) atTop (𝓝 (((g:R3 → ℂ) x).re)) :=
    continuous_re.continuousAt.tendsto.comp hlimx
   exact h1.congr fun k => by rw [hcoe k,hmollC_eq,ofReal_re,hmoll_rad (by positivity) x]
  have hlim_enn:gRadEnn ‖x‖ = ofReal (((g:R3 → ℂ) x).re) :=
   (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_re).liminf_eq
  have hgRad_eq:gRad ‖x‖ = ((g:R3 → ℂ) x).re:=by
   dsimp [gRad];rw [hlim_enn,toReal_ofReal hxnn.1]
  exact Complex.ext (by simp [hgRad_eq]) (by simp [hxnn.2])
private lemma volume_sphere_eq_zero (r:ℝ):volume { x:R3 | ‖x‖ = r } = 0:=by
 by_cases hr:r ≤ 0
 ·
  refine measure_mono_null (t:=({0}:Set R3)) (fun x hx => ?_) (by simp)
  rw [Set.mem_singleton_iff,← norm_eq_zero]
  exact le_antisymm (hx.le.trans hr) (norm_nonneg x)
 ·
  push Not at hr
  let S:Set R3 := { x:R3 | ‖x‖ = r }
  have hS_meas:MeasurableSet S:=(isClosed_eq continuous_norm continuous_const).measurableSet
  by_contra hne0
  have hpos:0 < volume S:=pos_iff_ne_zero.mpr hne0
  have hfin:volume (ball (0:R3) (2*r)) < ⊤:=MeasureTheory.measure_ball_lt_top
  have hball_ge:∀ N:ℕ, (N:ℝ≥0∞)*volume S ≤ volume (ball (0:R3) (2*r)):=fun N => by
   let t:Fin N → ℝ:=fun k => 1+((k:ℝ)+1)/((N:ℝ)+1)
   have ht_ge1:∀ k:Fin N, 1 < t k:=fun k => by dsimp [t];linarith [show 0 < ((k:ℝ)+1)/((N:ℝ)+1) by positivity]
   have ht_lt2:∀ k:Fin N, t k < 2:=fun k => by
    dsimp [t]
    have hk:(k:ℝ)+1 < (N:ℝ)+1:=by exact_mod_cast Nat.succ_lt_succ k.2
    have:((k:ℝ)+1)/((N:ℝ)+1) < 1:=(div_lt_one (by positivity)).mpr hk
    linarith
   have hsub:(⋃ k:Fin N, t k • S) ⊆ ball (0:R3) (2*r):=by
    intro x hx
    obtain ⟨k,y,hy,rfl⟩:=Set.mem_iUnion.mp hx
    rw [mem_ball, dist_zero_right, norm_smul, norm_of_nonneg (by linarith [ht_ge1 k]), hy]
    nlinarith [ht_lt2 k]
   have hdisj:Pairwise (Function.onFun Disjoint fun k:Fin N => t k • S):=by
    intro i j hij
    dsimp only [Function.onFun]
    rw [disjoint_left]
    rintro x ⟨y₁,hy₁,rfl⟩ ⟨y₂,hy₂,hxy⟩
    have hn1:‖t i • y₁‖ = t i*r:=by rw [norm_smul, norm_of_nonneg (by linarith [ht_ge1 i]), hy₁]
    have hn2:‖t j • y₂‖ = t j*r:=by rw [norm_smul, norm_of_nonneg (by linarith [ht_ge1 j]), hy₂]
    have hteq:t i = t j:=mul_right_cancel₀ hr.ne' (hn1.symm.trans ((congrArg norm hxy).symm.trans hn2))
    dsimp [t] at hteq
    have hkeq:(i:ℝ) = (j:ℝ):=by
     have h1:((i:ℝ)+1)/((N:ℝ)+1) = ((j:ℝ)+1)/((N:ℝ)+1):=add_left_cancel hteq
     have h2:(i:ℝ)+1 = (j:ℝ)+1:=by
      have hne:(N:ℝ)+1 ≠ 0:=by positivity
      exact (div_left_inj' hne).mp h1
     linarith
    exact hij (Fin.ext (Nat.cast_injective hkeq))
   have hmeas_k:∀ k:Fin N, MeasurableSet (t k • S):=fun k => by
    have hne:t k ≠ 0:=by linarith [ht_ge1 k]
    exact MeasurableSet.const_smul_of_ne_zero hS_meas hne
   have hsum:∑ k:Fin N, volume (t k • S) ≤ volume (ball (0:R3) (2*r)):=by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun k _ => hmeas_k k)]
    exact measure_mono (Set.iUnion₂_subset fun k _ => (Set.subset_iUnion (fun j:Fin N => t j • S) k).trans hsub)
   have hge_k:∀ k:Fin N, volume S ≤ volume (t k • S):=fun k => by
    rw [Measure.addHaar_smul volume (t k) S]
    have hfin3:Module.finrank ℝ R3 = 3:=finrank_euclideanSpace_fin
    rw [hfin3]
    have h1le:(1:ℝ≥0∞) ≤ ofReal |t k^3| := by
     rw [← ofReal_one]
     refine ofReal_le_ofReal ?_
     rw [abs_of_pos (pow_pos (by linarith [ht_ge1 k]) 3)]
     exact one_le_pow₀ (ht_ge1 k).le
    simpa using mul_le_mul_of_nonneg_right h1le (zero_le:(0:ℝ≥0∞) ≤ volume S)
   calc
    (N:ℝ≥0∞)*volume S = ∑ _k:Fin N, volume S:=by simp
    _ ≤ ∑ k:Fin N, volume (t k • S):=Finset.sum_le_sum fun k _ => hge_k k
    _ ≤ volume (ball (0:R3) (2*r)):=hsum
  have hS_fin:volume S ≠ ⊤:=by
   have h1:=hball_ge 1;rw [Nat.cast_one,one_mul] at h1;exact (h1.trans_lt hfin).ne
  obtain ⟨N,hN⟩:=exists_nat_gt ((volume (ball (0:R3) (2*r))).toReal/(volume S).toReal)
  have hN_le:=toReal_mono hfin.ne (hball_ge N)
  rw [toReal_mul,ENNReal.toReal_natCast] at hN_le
  have hSp:0 < (volume S).toReal:=toReal_pos hne0 hS_fin
  have hlt:=(div_lt_iff₀ hSp).mp hN
  linarith
private lemma helly_selection_radial {φ:ℕ → ℝ → ℝ} {M:ℝ} (_hM:0 ≤ M)
  (hnn:∀ n:ℕ, ∀ r:ℝ, 0 < r → 0 ≤ φ n r)
  (hanti:∀ n:ℕ, AntitoneOn (φ n) (Ioi 0))
  (hbd:∀ n:ℕ, ∀ r:ℝ, 0 < r → φ n r ≤ M*r^(-(3:ℝ)/2)) :
  ∃ (ns:ℕ → ℕ) (h:ℝ → ℝ),
   StrictMono ns ∧
   (∀ r:ℝ, 0 < r → 0 ≤ h r) ∧
   AntitoneOn h (Ioi 0) ∧
   (∀ r:ℝ, 0 < r → h r ≤ M*r^(-(3:ℝ)/2)) ∧
   (∀ᵐ x:R3 ∂volume, Tendsto (fun m => φ (ns m) ‖x‖) atTop (𝓝 (h ‖x‖))):=by
 let Qpos := { q:ℚ // (0:ℚ) < q }
 have hQne:Nonempty Qpos:=⟨⟨1,by norm_num⟩⟩
 obtain ⟨qSeq,hqSurj⟩:=exists_surjective_nat Qpos
 let step:∀ (k:ℕ) (s:ℕ → ℕ), StrictMono s →
   { p:(ℕ → ℕ) × ℝ // StrictMono p.1 ∧ Tendsto (fun m => φ (s (p.1 m)) (qSeq k:ℝ)) atTop (𝓝 p.2) } :=
  fun k s _ => by
   have hq_pos:(0:ℝ) < (qSeq k:ℝ):=by exact_mod_cast (qSeq k).2
   have hmem:∀ m:ℕ, φ (s m) (qSeq k:ℝ) ∈ Icc 0 (M*(qSeq k:ℝ)^(-(3:ℝ)/2)):=fun m =>
    ⟨hnn _ _ hq_pos,hbd _ _ hq_pos⟩
   have h:=isCompact_Icc.tendsto_subseq hmem
   let a:ℝ:=Classical.choose h
   have ha:∃ p:ℕ → ℕ, StrictMono p ∧ Tendsto ((fun n => φ (s n) (qSeq k:ℝ)) ∘ p) atTop (𝓝 a) :=
    (Classical.choose_spec h).2
   exact ⟨(Classical.choose ha,a),(Classical.choose_spec ha).1,(Classical.choose_spec ha).2⟩
 let build:ℕ → { s:ℕ → ℕ // StrictMono s } :=
  Nat.rec ⟨id,strictMono_id⟩ fun k prev =>
   let st:=step k prev.1 prev.2
   ⟨prev.1 ∘ st.1.1,prev.2.comp st.2.1⟩
 have hbuild_conv:∀ k:ℕ, ∃ L:ℝ, Tendsto (fun m => φ ((build (k+1)).1 m) (qSeq k:ℝ)) atTop (𝓝 L):=fun k =>
  ⟨(step k (build k).1 (build k).2).1.2,(step k (build k).1 (build k).2).2.2⟩
 have hbuild_sub:∀ k j:ℕ, ∃ r:ℕ → ℕ, StrictMono r ∧ (build (k+j)).1 = (build k).1 ∘ r:=by
  intro k j
  induction j with
  | zero => exact ⟨id,strictMono_id,rfl⟩
  | succ j ih =>
   obtain ⟨r,hr_mono,hr_eq⟩:=ih
   let st:=step (k+j) (build (k+j)).1 (build (k+j)).2
   refine ⟨r ∘ st.1.1,hr_mono.comp st.2.1,?_⟩
   change (build (k+j)).1 ∘ st.1.1 = (build k).1 ∘ (r ∘ st.1.1)
   exact congrArg (· ∘ st.1.1) hr_eq
 let ns:ℕ → ℕ:=fun m => (build (m+1)).1 m
 have hns_mono:StrictMono ns:=by
  refine strictMono_nat_of_lt_succ fun m => ?_
  dsimp [ns]
  let st:=step (m+1) (build (m+1)).1 (build (m+1)).2
  change (build (m+1)).1 m < (build (m+1)).1 (st.1.1 (m+1))
  exact (build (m+1)).2 (lt_of_lt_of_le (Nat.lt_succ_self m) (st.2.1.id_le (m+1)))
 have hconv_q:∀ q:Qpos, ∃ L:ℝ, Tendsto (fun m => φ (ns m) (q:ℝ)) atTop (𝓝 L):=fun q => by
  obtain ⟨k,rfl⟩:=hqSurj q
  obtain ⟨L,hL⟩:=hbuild_conv k
  refine ⟨L,?_⟩
  rw [← tendsto_add_atTop_iff_nat k]
  have hidx:∀ j:ℕ, ∃ idx:ℕ, ns (j+k) = (build (k+1)).1 idx ∧ j+k ≤ idx:=fun j => by
   obtain ⟨r,hr_mono,hr_eq⟩:=hbuild_sub (k+1) j
   have hadd:k+1+j = j+k+1:=by omega
   refine ⟨r (j+k),?_,hr_mono.id_le _⟩
   dsimp [ns]
   rw [← hadd,hr_eq];rfl
  let idx:ℕ → ℕ:=fun j => Classical.choose (hidx j)
  have hidx_eq:∀ j:ℕ, ns (j+k) = (build (k+1)).1 (idx j):=fun j => (Classical.choose_spec (hidx j)).1
  have hidx_lim:Tendsto idx atTop atTop :=
   Filter.tendsto_atTop_atTop.mpr fun b => ⟨b,fun j hj => hj.trans ((Nat.le_add_right j k).trans (Classical.choose_spec (hidx j)).2)⟩
  have hcomp:=hL.comp hidx_lim
  simpa [Function.comp_def,hidx_eq] using hcomp
 let ψ:Qpos → ℝ:=fun q => Classical.choose (hconv_q q)
 have hψ_lim:∀ q:Qpos, Tendsto (fun m => φ (ns m) (q:ℝ)) atTop (𝓝 (ψ q)):=fun q =>
  Classical.choose_spec (hconv_q q)
 have hψ_nn:∀ q:Qpos, 0 ≤ ψ q:=fun q =>
  ge_of_tendsto (hψ_lim q) (Eventually.of_forall fun m => hnn _ _ (by exact_mod_cast q.2))
 have hψ_bd:∀ q:Qpos, ψ q ≤ M*(q:ℝ)^(-(3:ℝ)/2):=fun q =>
  le_of_tendsto (hψ_lim q) (Eventually.of_forall fun m => hbd _ _ (by exact_mod_cast q.2))
 have hψ_anti:∀ q₁ q₂:Qpos, (q₁:ℝ) ≤ (q₂:ℝ) → ψ q₂ ≤ ψ q₁:=fun q₁ q₂ hle =>
  le_of_tendsto_of_tendsto (hψ_lim q₂) (hψ_lim q₁)
   (Eventually.of_forall fun m => hanti _ (mem_Ioi.mpr (by exact_mod_cast q₁.2))
    (mem_Ioi.mpr (by exact_mod_cast q₂.2)) hle)
 let h:ℝ → ℝ:=fun r => sInf { y:ℝ | ∃ q:Qpos, (q:ℝ) ≤ r ∧ y = ψ q }
 have hS_ne:∀ {r:ℝ}, 0 < r → ({ y:ℝ | ∃ q:Qpos, (q:ℝ) ≤ r ∧ y = ψ q }).Nonempty:=fun {r} hr => by
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hr
  exact ⟨ψ ⟨q,by exact_mod_cast hq1⟩, ⟨q,by exact_mod_cast hq1⟩, hq2.le, rfl⟩
 have hS_bdd:∀ r:ℝ, BddBelow { y:ℝ | ∃ q:Qpos, (q:ℝ) ≤ r ∧ y = ψ q }:=fun r =>
  ⟨0, by rintro y ⟨q,_,rfl⟩;exact hψ_nn q⟩
 have hh_nn:∀ r:ℝ, 0 < r → 0 ≤ h r:=fun r hr =>
  le_csInf (hS_ne hr) (by rintro y ⟨q,_,rfl⟩;exact hψ_nn q)
 have hh_anti:AntitoneOn h (Ioi 0):=fun r₁ hr₁ r₂ hr₂ hle =>
  csInf_le_csInf (hS_bdd r₂) (hS_ne hr₁) (by rintro y ⟨q,hqr,rfl⟩;exact ⟨q,hqr.trans hle,rfl⟩)
 have hh_le_ψ:∀ {r:ℝ} {q:Qpos}, (q:ℝ) ≤ r → h r ≤ ψ q:=fun {r} {q} hqr =>
  csInf_le (hS_bdd r) ⟨q,hqr,rfl⟩
 have hψ_le_h:∀ {r:ℝ} {q:Qpos}, 0 < r → r ≤ (q:ℝ) → ψ q ≤ h r:=fun {r} {q} hr hrq =>
  le_csInf (hS_ne hr) (by rintro y ⟨q',hq'r,rfl⟩;exact hψ_anti q' q (hq'r.trans hrq))
 have hh_bd:∀ r:ℝ, 0 < r → h r ≤ M*r^(-(3:ℝ)/2):=fun r hr => by
  by_contra hlt;push Not at hlt
  have hcont:ContinuousAt (fun t:ℝ => M*t^(-(3:ℝ)/2)) r :=
   continuousAt_const.mul (Real.continuousAt_rpow_const r _ (Or.inl hr.ne'))
  have hev:=hcont.eventually (Iio_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ,hδ,hδ_lt⟩:=hev
  obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (max_lt (half_lt_self hr) (sub_lt_self r hδ))
  have hq_pos:(0:ℝ) < q:=lt_trans (half_pos hr) (lt_of_le_of_lt (le_max_left _ _) hq1)
  have hdist:dist (q:ℝ) r < δ:=by
   rw [dist_eq,abs_lt];constructor
   · linarith [le_max_right (r/2) (r - δ)]
   · linarith
  have h1:=hh_le_ψ (q:=⟨q,by exact_mod_cast hq_pos⟩) hq2.le
  have h2:=hψ_bd ⟨q,by exact_mod_cast hq_pos⟩
  have h3:=hδ_lt hdist
  linarith
 let H:ℝ → ℝ:=fun t => h (exp t)
 have hH_anti:Antitone H:=fun t₁ t₂ hle =>
  hh_anti (exp_pos t₁) (exp_pos t₂) (exp_le_exp.mpr hle)
 have hdisc_cnt:Set.Countable { r:ℝ | 0 < r ∧ ¬ ContinuousAt h r }:=by
  have hH_cnt:Set.Countable { t:ℝ | ¬ ContinuousAt H t }:=hH_anti.countable_not_continuousAt
  refine (hH_cnt.image exp).mono fun r ⟨hr,hnc⟩ => ?_
  refine ⟨Real.log r,?_,Real.exp_log hr⟩
  intro hc
  apply hnc
  have h1:ContinuousAt (H ∘ Real.log) r:=hc.comp (Real.continuousAt_log hr.ne')
  refine h1.congr ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  dsimp [Function.comp_def,H];rw [Real.exp_log hs]
 have hconv_cont:∀ r:ℝ, 0 < r → ContinuousAt h r → Tendsto (fun m => φ (ns m) r) atTop (𝓝 (h r)):=by
  intro r hr hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev:=hc.eventually (ball_mem_nhds (h r) hε)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ,hδ,hδ_ball⟩:=hev
  obtain ⟨q₀,hq₀1,hq₀2⟩:=exists_rat_btwn (max_lt (half_lt_self hr) (sub_lt_self r hδ))
  obtain ⟨q₁,hq₁1,hq₁2⟩:=exists_rat_btwn hq₀2
  obtain ⟨q₂,hq₂1,hq₂2⟩:=exists_rat_btwn (lt_add_of_pos_right r hδ)
  have hq₀_pos:(0:ℝ) < q₀:=lt_trans (half_pos hr) (lt_of_le_of_lt (le_max_left _ _) hq₀1)
  have hq₁_pos:(0:ℝ) < q₁:=lt_trans hq₀_pos hq₁1
  have hq₂_pos:(0:ℝ) < q₂:=lt_trans hr hq₂1
  let Q₁:Qpos:=⟨q₁,by exact_mod_cast hq₁_pos⟩
  let Q₂:Qpos:=⟨q₂,by exact_mod_cast hq₂_pos⟩
  have hq₀_lt:h q₀ < h r+ε:=by
   have hd:dist (q₀:ℝ) r < δ:=by
    rw [dist_eq,abs_lt];constructor <;> linarith [le_max_right (r/2) (r - δ)]
   have hb:=hδ_ball hd;rw [dist_eq,abs_lt] at hb;linarith
  have hq₂_gt:h r - ε < h q₂:=by
   have hd:dist (q₂:ℝ) r < δ:=by rw [dist_eq,abs_lt];constructor <;> linarith
   have hb:=hδ_ball hd;rw [dist_eq,abs_lt] at hb;linarith
  have hψ1_lt:ψ Q₁ < h r+ε:=(hψ_le_h hq₀_pos hq₁1.le).trans_lt hq₀_lt
  have hψ2_gt:h r - ε < ψ Q₂:=hq₂_gt.trans_le (hh_le_ψ (r:=(q₂:ℝ)) (q:=Q₂) le_rfl)
  have hev1:∀ᶠ m in atTop, φ (ns m) (Q₁:ℝ) < h r+ε:=(hψ_lim Q₁).eventually (Iio_mem_nhds hψ1_lt)
  have hev2:∀ᶠ m in atTop, h r - ε < φ (ns m) (Q₂:ℝ):=(hψ_lim Q₂).eventually (Ioi_mem_nhds hψ2_gt)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hev1.and hev2)
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨hm1,hm2⟩:=hN m hm
  have hle1:φ (ns m) r ≤ φ (ns m) (Q₁:ℝ):=hanti _ hq₁_pos hr hq₁2.le
  have hle2:φ (ns m) (Q₂:ℝ) ≤ φ (ns m) r:=hanti _ hr hq₂_pos hq₂1.le
  rw [dist_eq,abs_lt];constructor <;> linarith
 have hae_conv:∀ᵐ x:R3 ∂volume, Tendsto (fun m => φ (ns m) ‖x‖) atTop (𝓝 (h ‖x‖)):=by
  have hbad:volume (({0}:Set R3) ∪ ⋃ r ∈ { r:ℝ | 0 < r ∧ ¬ ContinuousAt h r }, { x:R3 | ‖x‖ = r }) = 0:=by
   refine measure_union_null (by simp) ?_
   exact measure_biUnion_null_iff hdisc_cnt |>.mpr fun r _ => volume_sphere_eq_zero r
  have hgood:∀ᵐ x:R3 ∂volume, x ∉ ({0}:Set R3) ∪ ⋃ r ∈ { r:ℝ | 0 < r ∧ ¬ ContinuousAt h r }, { x:R3 | ‖x‖ = r }:=by
   rw [ae_iff];exact measure_mono_null (fun x hx => not_not.mp hx) hbad
  filter_upwards [hgood] with x hx
  have hx0:x ≠ 0:=fun h0 => hx (Or.inl h0)
  have hr_pos:0 < ‖x‖:=norm_pos_iff.mpr hx0
  have hcont:ContinuousAt h ‖x‖:=by
   by_contra hnc
   exact hx (Or.inr (mem_iUnion₂.mpr ⟨‖x‖, ⟨hr_pos,hnc⟩, rfl⟩))
  exact hconv_cont ‖x‖ hr_pos hcont
 exact ⟨ns,h,hns_mono,hh_nn,hh_anti,hh_bd,hae_conv⟩
private lemma exists_radial_minimizer :
  ∃ (f0:L2) (f0Rad:ℝ → ℝ),
   MemHHalf f0 ∧
   f0 ≠ 0 ∧
   lp52NormSq f0 = 1 ∧
   hHalfEnergy f0 = sobolevInf ∧
   (∀ r:ℝ, 0 < r → 0 ≤ f0Rad r) ∧
   AntitoneOn f0Rad (Ioi 0) ∧
   (∀ᵐ x ∂volume, (f0:R3 → ℂ) x = (f0Rad ‖x‖:ℂ)):=by
 have hstep:∀ k:ℕ, ∃ (g:L2) (gRad:ℝ → ℝ),
   (∀ᵐ x ∂volume, 0 ≤ ((g:R3 → ℂ) x).re ∧ ((g:R3 → ℂ) x).im = 0) ∧
   lp52NormSq g = 1 ∧
   h_49 g ≤ ofReal (sobolevInf+((k:ℝ)+1)⁻¹) ∧
   (∀ r:ℝ, 0 < r → 0 ≤ gRad r) ∧
   AntitoneOn gRad (Ioi 0) ∧
   (∀ᵐ x ∂volume, (g:R3 → ℂ) x = (gRad ‖x‖:ℂ)):=fun k => by
  obtain ⟨R,hR,g0,hg0⟩:=exists_sublevel_near_inf (ε:=((k:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨g,gRad,hg,hnn,hanti,hae⟩:=exists_radial_sublevel hR
   (add_pos h_34 (by positivity)) ⟨g0,hg0⟩
  exact ⟨g,gRad,hg.1,hg.2.2.1,hg.2.2.2,hnn,hanti,hae⟩
 let g:ℕ → L2:=fun k => Classical.choose (hstep k)
 let φ:ℕ → ℝ → ℝ:=fun k => Classical.choose (Classical.choose_spec (hstep k))
 have hg_spec:∀ k:ℕ,
   (∀ᵐ x ∂volume, 0 ≤ ((g k:R3 → ℂ) x).re ∧ ((g k:R3 → ℂ) x).im = 0) ∧
   lp52NormSq (g k) = 1 ∧
   h_49 (g k) ≤ ofReal (sobolevInf+((k:ℝ)+1)⁻¹) ∧
   (∀ r:ℝ, 0 < r → 0 ≤ φ k r) ∧
   AntitoneOn (φ k) (Ioi 0) ∧
   (∀ᵐ x ∂volume, (g k:R3 → ℂ) x = (φ k ‖x‖:ℂ)):=fun k =>
  Classical.choose_spec (Classical.choose_spec (hstep k))
 let E0:ℝ:=sobolevInf+1
 have hE0_pos:0 < E0:=add_pos h_34 zero_lt_one
 have hg_H:∀ k:ℕ, MemHHalf (g k):=fun k =>
  (h_16 _).mpr ((hg_spec k).2.2.1.trans_lt ofReal_lt_top)
 have hg_E:∀ k:ℕ, hHalfEnergy (g k) ≤ E0:=fun k => by
  rw [h_20 (hg_H k)]
  have hle:h_49 (g k) ≤ ofReal E0:=(hg_spec k).2.2.1.trans (ofReal_le_ofReal (by
   dsimp [E0];have:((k:ℝ)+1)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith);linarith))
  exact (toReal_mono ENNReal.ofReal_ne_top hle).trans (by rw [toReal_ofReal hE0_pos.le])
 have hg_L2:∀ k:ℕ, ‖g k‖ ≤ sqrt E0:=fun k => by
  have hsq:=(h_46 (hg_H k)).trans (hg_E k)
  have:=Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at this
 have hφ_bd:∀ k:ℕ, ∀ r:ℝ, 0 < r → φ k r ≤ sqrt E0*r^(-(3:ℝ)/2):=fun k r hr =>
  (strauss_radial_bound (hg_spec k).2.2.2.1 (hg_spec k).2.2.2.2.1 (hg_spec k).2.2.2.2.2 hr).trans
   (mul_le_mul_of_nonneg_right (hg_L2 k) (rpow_nonneg hr.le _))
 obtain ⟨ns,h,hns_mono,hh_nn,hh_anti,hh_bd,hh_ae⟩ :=
  helly_selection_radial (Real.sqrt_nonneg E0) (fun k => (hg_spec k).2.2.2.1)
   (fun k => (hg_spec k).2.2.2.2.1) hφ_bd
 have hgn_ae:∀ᵐ x ∂volume, Tendsto (fun m => (g (ns m):R3 → ℂ) x) atTop (𝓝 ((h ‖x‖:ℂ))):=by
  have hall:=ae_all_iff.mpr fun m => (hg_spec (ns m)).2.2.2.2.2
  filter_upwards [hall,hh_ae] with x hx hlim
  have heq:(fun m => (g (ns m):R3 → ℂ) x) = fun m => (φ (ns m) ‖x‖:ℂ):=by ext m;exact hx m
  rw [heq];exact continuous_ofReal.continuousAt.tendsto.comp hlim
 have hf0_mem2:MemLp (fun x:R3 => (h ‖x‖:ℂ)) 2 volume:=by
  have hm:AEStronglyMeasurable (fun x:R3 => (h ‖x‖:ℂ)) volume :=
   aestronglyMeasurable_of_tendsto_ae atTop (fun m => (Lp.memLp (g (ns m))).aestronglyMeasurable) hgn_ae
  refine ⟨hm,?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h2:(2:ℝ≥0∞).toReal = 2:=by norm_num
  rw [h2]
  have hfatou:∫⁻ x:R3, ‖(h ‖x‖:ℂ)‖ₑ^(2:ℝ) ≤ liminf (fun m => ∫⁻ x:R3, ‖(g (ns m):R3 → ℂ) x‖ₑ^(2:ℝ)) atTop:=by
   have hpt:∀ᵐ x ∂volume, ‖(h ‖x‖:ℂ)‖ₑ^(2:ℝ) = liminf (fun m => ‖(g (ns m):R3 → ℂ) x‖ₑ^(2:ℝ)) atTop:=by
    filter_upwards [hgn_ae] with x hx
    have hc:Continuous (fun z:ℂ => ‖z‖ₑ^(2:ℝ)):=by
     have:(fun z:ℂ => ‖z‖ₑ^(2:ℝ)) = fun z => ofReal (‖z‖^2):=by
      ext z;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),rpow_two]
     rw [this];exact ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
    exact (hc.continuousAt.tendsto.comp hx).liminf_eq.symm
   rw [lintegral_congr_ae hpt]
   exact lintegral_liminf_le' fun m => (Lp.memLp (g (ns m))).aestronglyMeasurable.enorm.pow_const 2
  refine hfatou.trans_lt (lt_of_le_of_lt ?_ (ofReal_lt_top (r:=E0)))
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun n => iInf_le_of_le n (iInf_le_of_le le_rfl ?_)
  have heq:∫⁻ x:R3, ‖(g (ns n):R3 → ℂ) x‖ₑ^(2:ℝ) = ofReal (‖g (ns n)‖^2):=by
   have h1:(fun x:R3 => ‖(g (ns n):R3 → ℂ) x‖ₑ^(2:ℝ)) = fun x => ofReal (‖(g (ns n):R3 → ℂ) x‖^2):=by
    ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),rpow_two]
   rw [h1, ← ofReal_integral_eq_lintegral_ofReal (h_1 (Lp.memLp _))
    (ae_of_all _ fun _ => sq_nonneg _), ← h_24]
  rw [heq];exact ofReal_le_ofReal ((h_46 (hg_H (ns n))).trans (hg_E (ns n)))
 let f0:L2:=hf0_mem2.toLp (fun x => (h ‖x‖:ℂ))
 have hf0_ae:(f0:R3 → ℂ) =ᵐ[volume] fun x => (h ‖x‖:ℂ):=hf0_mem2.coeFn_toLp
 have hf0_lim:∀ᵐ x ∂volume, Tendsto (fun m => (g (ns m):R3 → ℂ) x) atTop (𝓝 ((f0:R3 → ℂ) x)):=by
  filter_upwards [hgn_ae,hf0_ae] with x h1 h2;rwa [h2]
 have hf0_Enn:h_49 f0 ≤ ofReal sobolevInf:=by
  refine (h_61 hf0_lim).trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hε_top:ε = ⊤
  · subst hε_top;simp
  have hε_pos:0 < ε.toReal:=toReal_pos hε.ne' hε_top
  obtain ⟨N,hN⟩:=exists_nat_gt ε.toReal⁻¹
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun n => iInf_le_of_le (max n N) (iInf_le_of_le (le_max_left _ _) ?_)
  have hle_m:=(hg_spec (ns (max n N))).2.2.1
  refine hle_m.trans ?_
  have hinv_le:((ns (max n N):ℝ)+1)⁻¹ ≤ ε.toReal:=by
   have h1:(N:ℝ) ≤ (ns (max n N):ℝ):=Nat.cast_le.mpr ((le_max_right n N).trans (hns_mono.id_le _))
   have h2:ε.toReal⁻¹ < (ns (max n N):ℝ)+1:=by linarith
   exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by
    have:=(inv_lt_iff_one_lt_mul₀ hε_pos).mp h2;linarith)
  rw [← ofReal_toReal hε_top,← ofReal_add h_34.le hε_pos.le]
  exact ofReal_le_ofReal (by linarith)
 have hf0_H:MemHHalf f0:=(h_16 f0).mpr (hf0_Enn.trans_lt ofReal_lt_top)
 have hf0_E_le:hHalfEnergy f0 ≤ sobolevInf:=by
  rw [h_20 hf0_H]
  exact (toReal_mono ENNReal.ofReal_ne_top hf0_Enn).trans (by rw [toReal_ofReal h_34.le])
 have hf0_52_int:∫ x:R3, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2) = 1:=by
  let C87:ℝ:=(eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume).toReal
  have h83_unif:∀ m:ℕ, ∫⁻ x:R3, ‖(g (ns m):R3 → ℂ) x‖ₑ^((8:ℝ)/3) ≤
    ofReal ((C87*sqrt E0)^((8:ℝ)/3)):=fun m => by
   have h1:=(h_45 (hg_H (ns m))).trans
    (mul_le_mul_of_nonneg_left (ofReal_le_ofReal (Real.sqrt_le_sqrt (hg_E (ns m)))) zero_le)
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)] at h1
   have hC_eq:eLpNorm (h_4 (1/2)) (ofReal ((8:ℝ)/7)) volume = ofReal C87 :=
    (ofReal_toReal h_66.2.ne).symm
   rw [hC_eq,← ofReal_mul toReal_nonneg] at h1
   have hpow:=ENNReal.rpow_le_rpow h1 (by norm_num:(0:ℝ) ≤ 8/3)
   rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one,
    ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hpow
   exact hpow
  have hgm_52:∀ m:ℕ, ∫ x:R3, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) = 1:=fun m => by
   have hlp:=(hg_spec (ns m)).2.1
   dsimp [lp52NormSq] at hlp
   have hto1:(eLpNorm (g (ns m):R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal = 1:=by
    nlinarith [toReal_nonneg (a:=eLpNorm (g (ns m):R3 → ℂ) (ofReal ((5:ℝ)/2)) volume)]
   have hg_int:=h_9 (hg_H (ns m))
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)] at hto1
   have heq:(fun x:R3 => ‖(g (ns m):R3 → ℂ) x‖ₑ^((5:ℝ)/2)) =
     fun x => ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)):=by
    ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
   rw [heq, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ => by positivity),
    ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
    toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => by positivity) _)] at hto1
   have hpow:=congrArg (fun t:ℝ => t^((5:ℝ)/2)) hto1
   rw [← rpow_mul (integral_nonneg fun _ => by positivity), one_div_mul_cancel (by norm_num),
    rpow_one, Real.one_rpow] at hpow
   exact hpow
  have hf0_int52:=h_9 hf0_H
  have hle1:∫ x:R3, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2) ≤ 1:=by
   have hfat:∫⁻ x:R3, ofReal (‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)) ≤
     liminf (fun m => ∫⁻ x:R3, ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2))) atTop:=by
    have hpt:∀ᵐ x ∂volume, ofReal (‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)) =
      liminf (fun m => ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2))) atTop:=by
     filter_upwards [hf0_lim] with x hx
     exact ((ENNReal.continuous_ofReal.comp ((continuous_rpow_const (by norm_num)).comp continuous_norm)).continuousAt.tendsto.comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    exact lintegral_liminf_le' fun m =>
     (h_9 (hg_H (ns m))).aestronglyMeasurable.aemeasurable.ennreal_ofReal
   have hgm_enn:∀ m:ℕ, ∫⁻ x:R3, ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)) = 1:=fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal (h_9 (hg_H (ns m)))
     (ae_of_all _ fun _ => by positivity), hgm_52 m, ofReal_one]
   simp_rw [hgm_enn] at hfat
   rw [← ofReal_integral_eq_lintegral_ofReal hf0_int52 (ae_of_all _ fun _ => by positivity),
    Filter.liminf_const, ← ofReal_one] at hfat
   exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hfat
  have hge1:1 ≤ ∫ x:R3, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2):=by
   refine le_of_forall_pos_le_add fun ε hε => ?_
   let v1:ℝ:=(volume (ball (0:R3) 1)).toReal
   have hv1_nn:0 ≤ v1:=toReal_nonneg
   let K_in:ℝ:=(v1^((1:ℝ)/16))*(C87*sqrt E0)^((5:ℝ)/2)
   have hKin_nn:0 ≤ K_in:=by dsimp [K_in];positivity
   let δ:ℝ:=min (1/2) ((ε/(3*(K_in+1)))^((16:ℝ)/3))
   have hδ_pos:0 < δ:=lt_min (by norm_num) (rpow_pos_of_pos (by positivity) _)
   have hδ_le1:δ ≤ 1/2:=min_le_left _ _
   let K_out:ℝ:=E0^((5:ℝ)/4)
   let R:ℝ:=max 2 ((3*(K_out+1)/ε)^((4:ℝ)/3))
   have hR_ge2:2 ≤ R:=le_max_left _ _
   have hδ_lt_R:δ < R:=by linarith
   let Aset:Set R3:=ball (0:R3) R \ ball (0:R3) δ
   have hA_meas:MeasurableSet Aset:=isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
   have hBδ_le:∀ m:ℕ, ∫ x in ball (0:R3) δ, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) ≤ ε/3:=fun m => by
    have hvol_δ:volume (ball (0:R3) δ) = ofReal (δ^3)*volume (ball (0:R3) 1):=by
     have hsmul:ball (0:R3) δ = δ • ball (0:R3) 1:=by
      ext x;simp only [mem_ball,dist_zero_right,Set.mem_smul_set]
      constructor
      ·
       intro hx;refine ⟨δ⁻¹ • x,?_,by rw [smul_smul,mul_inv_cancel₀ hδ_pos.ne',one_smul]⟩
       rw [norm_smul,norm_of_nonneg (by positivity)];exact (inv_mul_lt_one₀ hδ_pos).mpr hx
      · rintro ⟨y,hy,rfl⟩;rw [norm_smul,norm_of_nonneg hδ_pos.le];nlinarith
     rw [hsmul,Measure.addHaar_smul volume δ (ball (0:R3) 1)]
     have hfin3:Module.finrank ℝ R3 = 3:=finrank_euclideanSpace_fin
     rw [hfin3,abs_of_pos (pow_pos hδ_pos 3)]
    have hconj:((16:ℝ)).HolderConjugate ((16:ℝ)/15):=by
     rw [Real.holderConjugate_iff];norm_num
    have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0:R3) δ)) hconj
     (aemeasurable_const (b:=(1:ℝ≥0∞)))
     ((Lp.memLp (g (ns m))).aestronglyMeasurable.enorm.pow_const ((5:ℝ)/2)).restrict
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
     Measure.restrict_apply_univ] at hhold
    have hpow_eq:∀ x:R3, (‖(g (ns m):R3 → ℂ) x‖ₑ^((5:ℝ)/2))^((16:ℝ)/15) =
      ‖(g (ns m):R3 → ℂ) x‖ₑ^((8:ℝ)/3):=fun x => by rw [← ENNReal.rpow_mul];norm_num
    simp_rw [hpow_eq] at hhold
    have hle_enn:∫⁻ x in ball (0:R3) δ, ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)) ≤
      ofReal (ε/3):=by
     have heq1:(fun x:R3 => ofReal (‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2))) =
       fun x => ‖(g (ns m):R3 → ℂ) x‖ₑ^((5:ℝ)/2):=by
      ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
     rw [heq1]
     have hsub_le:=(setLIntegral_le_lintegral (ball (0:R3) δ)
      (fun x => ‖(g (ns m):R3 → ℂ) x‖ₑ^((8:ℝ)/3))).trans (h83_unif m)
     calc
      ∫⁻ x in ball (0:R3) δ, ‖(g (ns m):R3 → ℂ) x‖ₑ^((5:ℝ)/2)
       ≤ volume (ball (0:R3) δ)^(1/(16:ℝ)) *
        (ofReal ((C87*sqrt E0)^((8:ℝ)/3)))^(1/((16:ℝ)/15)) :=
        hhold.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hsub_le (by norm_num)) zero_le)
      _ = ofReal (δ^((3:ℝ)/16)*K_in):=by
        rw [hvol_δ,
         show volume (ball (0:R3) 1) = ofReal v1 from
          (ofReal_toReal MeasureTheory.measure_ball_lt_top.ne).symm,
         ← ofReal_mul (by positivity),
         ofReal_rpow_of_nonneg (by positivity) (by norm_num),
         ofReal_rpow_of_nonneg (by positivity) (by norm_num),
         ← ofReal_mul (by positivity), mul_rpow (by positivity) hv1_nn,
         ← rpow_natCast δ 3, ← rpow_mul hδ_pos.le, ← rpow_mul (by positivity)]
        congr 1;dsimp [K_in];ring_nf
      _ ≤ ofReal (ε/3):=by
        refine ofReal_le_ofReal ?_
        have hδ_p:δ^((3:ℝ)/16) ≤ ε/(3*(K_in+1)):=by
         have h1:δ ≤ (ε/(3*(K_in+1)))^((16:ℝ)/3):=min_le_right _ _
         have h2:=rpow_le_rpow hδ_pos.le h1 (by norm_num:(0:ℝ) ≤ 3/16)
         rwa [← rpow_mul (by positivity),show (16:ℝ)/3*(3/16) = 1 by norm_num,rpow_one] at h2
        calc
         δ^((3:ℝ)/16)*K_in ≤ (ε/(3*(K_in+1)))*(K_in+1) :=
          mul_le_mul hδ_p (by linarith) hKin_nn (by positivity)
         _ = ε/3:=by field_simp [(by linarith:K_in+1 ≠ 0)]
    rw [← ofReal_integral_eq_lintegral_ofReal (h_9 (hg_H (ns m))).integrableOn
     (ae_of_all _ fun _ => by positivity)] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
   have hBRc_le:∀ m:ℕ, ∫ x in (ball (0:R3) R)ᶜ, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) ≤ ε/3:=fun m => by
    have hdom_le:∀ᵐ x ∂(volume.restrict (ball (0:R3) R)ᶜ),
      ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) ≤
      (sqrt E0*R^(-(3:ℝ)/2))^((1:ℝ)/2)*‖(g (ns m):R3 → ℂ) x‖^2:=by
     filter_upwards [ae_restrict_of_ae (hg_spec (ns m)).2.2.2.2.2,ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx hxR
     have hgeR:R ≤ ‖x‖:=by simpa [mem_ball] using hxR
     have hx_pos:0 < ‖x‖:=lt_of_lt_of_le (by linarith) hgeR
     have hval:‖(g (ns m):R3 → ℂ) x‖ ≤ sqrt E0*R^(-(3:ℝ)/2):=by
      rw [hx,norm_real,norm_of_nonneg ((hg_spec (ns m)).2.2.2.1 _ hx_pos)]
      exact ((hg_spec (ns m)).2.2.2.2.1 (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hx_pos) hgeR).trans
       (hφ_bd (ns m) R (by linarith))
     have h52_split:‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) =
       ‖(g (ns m):R3 → ℂ) x‖^((1:ℝ)/2)*‖(g (ns m):R3 → ℂ) x‖^2:=by
      rw [← rpow_natCast ‖_‖ 2,← rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
      congr 1;norm_num
     rw [h52_split]
     exact mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) hval (by norm_num)) (sq_nonneg _)
    have hg_int:=h_9 (hg_H (ns m))
    calc
     ∫ x in (ball (0:R3) R)ᶜ, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)
      ≤ ∫ x in (ball (0:R3) R)ᶜ, (sqrt E0*R^(-(3:ℝ)/2))^((1:ℝ)/2)*‖(g (ns m):R3 → ℂ) x‖^2 :=
       integral_mono_ae hg_int.integrableOn ((h_1 (Lp.memLp _)).const_mul _).integrableOn hdom_le
     _ = (sqrt E0*R^(-(3:ℝ)/2))^((1:ℝ)/2)*∫ x in (ball (0:R3) R)ᶜ, ‖(g (ns m):R3 → ℂ) x‖^2 :=
       integral_const_mul _ _
     _ ≤ (sqrt E0*R^(-(3:ℝ)/2))^((1:ℝ)/2)*‖g (ns m)‖^2:=by
       refine mul_le_mul_of_nonneg_left ?_ (by positivity)
       rw [h_24]
       exact setIntegral_le_integral (h_1 (Lp.memLp _)) (ae_of_all _ fun _ => sq_nonneg _)
     _ ≤ (sqrt E0*R^(-(3:ℝ)/2))^((1:ℝ)/2)*E0 :=
       mul_le_mul_of_nonneg_left ((h_46 (hg_H (ns m))).trans (hg_E (ns m))) (by positivity)
     _ = K_out*R^(-(3:ℝ)/4):=by
       rw [mul_rpow (Real.sqrt_nonneg _) (rpow_nonneg (by linarith) _),
        sqrt_eq_rpow, ← rpow_mul hE0_pos.le, ← rpow_mul (by linarith),
        mul_assoc, mul_comm (R^_), ← mul_assoc]
       conv_lhs => lhs;rhs;rw [← rpow_one E0]
       rw [← rpow_add hE0_pos]
       dsimp [K_out];congr 2 <;> norm_num
     _ ≤ ε/3:=by
       have hR_ge:(3*(K_out+1)/ε)^((4:ℝ)/3) ≤ R:=le_max_right _ _
       have hRp:(3*(K_out+1)/ε) ≤ R^((3:ℝ)/4):=by
        have h1:=rpow_le_rpow (by positivity) hR_ge (by norm_num:(0:ℝ) ≤ 3/4)
        rwa [← rpow_mul (by positivity),show (4:ℝ)/3*(3/4) = 1 by norm_num,rpow_one] at h1
       have hRinv:R^(-(3:ℝ)/4) ≤ ε/(3*(K_out+1)):=by
        rw [show -(3:ℝ)/4 = -((3:ℝ)/4) by ring,rpow_neg (by linarith)]
        exact (inv_anti₀ (by positivity) hRp).trans (by rw [inv_div])
       calc
        K_out*R^(-(3:ℝ)/4) ≤ (K_out+1)*(ε/(3*(K_out+1))) :=
         mul_le_mul (by linarith) hRinv (by positivity) (by positivity)
        _ = ε/3:=by field_simp [(by dsimp [K_out];positivity:K_out+1 ≠ 0)]
   have hA_lim:Tendsto (fun m:ℕ => ∫ x in Aset, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)) atTop
     (𝓝 (∫ x in Aset, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2))):=by
    refine tendsto_integral_of_dominated_convergence (fun _ => (sqrt E0*δ^(-(3:ℝ)/2))^((5:ℝ)/2))
     (fun m => (h_9 (hg_H (ns m))).aestronglyMeasurable.restrict)
     (integrableOn_const (hs:=(measure_mono Set.sdiff_subset |>.trans_lt MeasureTheory.measure_ball_lt_top).ne))
     (fun m => ?_) ?_
    ·
     filter_upwards [ae_restrict_of_ae (hg_spec (ns m)).2.2.2.2.2,ae_restrict_mem hA_meas] with x hx hxA
     have hgeδ:δ ≤ ‖x‖:=by simpa [mem_ball] using hxA.2
     have hx_pos:0 < ‖x‖:=lt_of_lt_of_le hδ_pos hgeδ
     rw [norm_of_nonneg (by positivity)]
     refine rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
     rw [hx,norm_real,norm_of_nonneg ((hg_spec (ns m)).2.2.2.1 _ hx_pos)]
     exact ((hg_spec (ns m)).2.2.2.2.1 hδ_pos hx_pos hgeδ).trans (hφ_bd (ns m) δ hδ_pos)
    ·
     filter_upwards [ae_restrict_of_ae hf0_lim] with x hx
     exact ((continuous_rpow_const (by norm_num)).comp continuous_norm).continuousAt.tendsto.comp hx
   have hA_ge:∀ m:ℕ, 1 - 2*(ε/3) ≤ ∫ x in Aset, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2):=fun m => by
    have hg_int:=h_9 (hg_H (ns m))
    have htot:∫ x:R3, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2) =
      (∫ x in ball (0:R3) δ, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)) +
      (∫ x in Aset, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)) +
      (∫ x in (ball (0:R3) R)ᶜ, ‖(g (ns m):R3 → ℂ) x‖^((5:ℝ)/2)):=by
     have hu1:ball (0:R3) δ ∪ Aset = ball (0:R3) R :=
      Set.union_sdiff_cancel (ball_subset_ball hδ_lt_R.le)
     have hd1:Disjoint (ball (0:R3) δ) Aset:=disjoint_sdiff_self_right
     rw [← setIntegral_union hd1 hA_meas hg_int.integrableOn hg_int.integrableOn, hu1,
      integral_add_compl isOpen_ball.measurableSet hg_int]
    linarith [hgm_52 m,htot,hBδ_le m,hBRc_le m]
   have hA_f0_ge:1 - 2*(ε/3) ≤ ∫ x in Aset, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2) :=
    ge_of_tendsto hA_lim (Eventually.of_forall hA_ge)
   have hA_le_all:∫ x in Aset, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2) ≤ ∫ x:R3, ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2) :=
    setIntegral_le_integral hf0_int52 (ae_of_all _ fun _ => by positivity)
   linarith
  exact le_antisymm hle1 hge1
 have hf0_52:lp52NormSq f0 = 1:=by
  dsimp [lp52NormSq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)]
  have hf0_int52:=h_9 hf0_H
  have heq:(fun x:R3 => ‖(f0:R3 → ℂ) x‖ₑ^((5:ℝ)/2)) =
    fun x => ofReal (‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)):=by
   ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf0_int52 (ae_of_all _ fun _ => by positivity),
   hf0_52_int, ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_pow]
 have hf0_ne:f0 ≠ 0:=by
  intro h0;have hlp0:lp52NormSq f0 = 0:=by
   dsimp [lp52NormSq];rw [h0,eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),eLpNorm_zero];simp
  linarith
 have hf0_E:hHalfEnergy f0 = sobolevInf:=by
  have hge:=sobolevInf_le hf0_H hf0_ne
  rw [hf0_52,div_one] at hge
  exact le_antisymm hf0_E_le hge
 exact ⟨f0,h,hf0_H,hf0_ne,hf0_52,hf0_E,hh_nn,hh_anti,hf0_ae⟩
private noncomputable def h_10 (u:R3 → ℝ) (x:R3):ℝ :=
 ∫ y:R3, h_4 1 (x - y)*u y
private lemma besselK_neg {α:ℝ} (x:R3):h_4 α (-x) = h_4 α x:=by
 dsimp [h_4];congr 1
 exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [heatK_neg]
private lemma h_3 (x:R3) :
  MeasurePreserving (fun y:R3 => x - y) volume volume :=
 Measure.measurePreserving_sub_left volume x
private lemma h_47 {α:ℝ} (hα:0 < α) {x y:R3}
  (hx:x ≠ 0) (hy:y ≠ 0) (hle:‖x‖ ≤ ‖y‖) :
  h_4 α y ≤ h_4 α x:=by
 dsimp [h_4]
 refine mul_le_mul_of_nonneg_left
  (setIntegral_mono_on (h_35 hα hy) (h_35 hα hx)
   measurableSet_Ioi fun t ht => ?_)
  (inv_nonneg.mpr (Gamma_pos_of_pos (half_pos hα)).le)
 have ht0:0 < t:=ht
 refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)
 dsimp [heatK]
 refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
 have hsq:‖x‖^2 ≤ ‖y‖^2:=pow_le_pow_left₀ (norm_nonneg x) hle 2
 rw [neg_div,neg_div]
 exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
private lemma heatK_L1_shift_le {t:ℝ} (ht:0 < t) (h:R3) :
  ∫ z:R3, |heatK t (z+h) - heatK t z| ≤
   ((1+8*(2:ℝ)^((3:ℝ)/2))/2)*‖h‖*t^(-(1:ℝ)/2):=by
 have hint_diff:Integrable (fun z:R3 => |heatK t (z+h) - heatK t z|) volume :=
  (((h_5 ht).comp_add_right h).sub (h_5 ht)).abs
 have hpt:∀ z:R3, |heatK t (z+h) - heatK t z| ≤
   ∫ s in Ioc (0:ℝ) 1, (‖z+s • h‖*‖h‖/(2*t))*heatK t (z+s • h):=fun z => by
  let γ:ℝ → ℝ:=fun s => heatK t (z+s • h)
  let γ':ℝ → ℝ:=fun s => -(inner ℝ (z+s • h) h/(2*t))*heatK t (z+s • h)
  have hderiv:∀ s:ℝ, HasDerivAt γ (γ' s) s:=fun s => by
   have hsq_eq:(fun u:ℝ => ‖z+u • h‖^2) = fun u => ‖z‖^2+2*inner ℝ z h*u+‖h‖^2*u^2:=by
    ext u;rw [norm_add_sq_real,norm_smul,norm_eq_abs,mul_pow,sq_abs,inner_smul_right];ring
   have hd1:HasDerivAt (fun u:ℝ => ‖z+u • h‖^2) (2*inner ℝ (z+s • h) h) s:=by
    rw [hsq_eq]
    have h1:HasDerivAt (fun u:ℝ => ‖z‖^2+2*inner ℝ z h*u+‖h‖^2*u^2)
      (0+2*inner ℝ z h*1+‖h‖^2*(2*s^1)) s :=
     ((hasDerivAt_const s _).add ((hasDerivAt_id s).const_mul _)).add
      (((hasDerivAt_pow 2 s)).const_mul _)
    convert h1 using 1
    rw [inner_add_left,inner_smul_left,RCLike.conj_to_real,real_inner_self_eq_norm_sq];ring
   have hd2:HasDerivAt (fun u:ℝ => -‖z+u • h‖^2/(4*t))
     (-(inner ℝ (z+s • h) h/(2*t))) s :=
    ((hd1.neg).div_const (4*t)).congr_deriv (by field_simp [ht.ne'];ring)
   exact ((hd2.exp).const_mul ((4*Real.pi*t)^(-(3:ℝ)/2))).congr_deriv (by dsimp [γ',heatK];ring)
  have hftc:∫ s in (0:ℝ)..1, γ' s = γ 1 - γ 0 :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    ((by unfold γ' heatK;fun_prop:Continuous γ').intervalIntegrable 0 1)
  have hγ1:γ 1 = heatK t (z+h):=by dsimp [γ];rw [one_smul]
  have hγ0:γ 0 = heatK t z:=by dsimp [γ];simp
  rw [← hγ1,← hγ0,← hftc,intervalIntegral.integral_of_le zero_le_one]
  refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on
   ((by unfold γ' heatK;fun_prop:Continuous γ').continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm
   ((by unfold heatK;fun_prop:Continuous fun s:ℝ => (‖z+s • h‖*‖h‖/(2*t))*heatK t (z+s • h)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
   measurableSet_Ioc fun s _ => ?_
  dsimp [γ']
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity:0 < 2*t),
   abs_of_pos (heatK_pos ht _)]
  exact mul_le_mul_of_nonneg_right
   (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)) (h_2 ht _)
 have hdom_w:∀ w:R3, ‖w‖*heatK t w ≤
   sqrt t*heatK t w+(8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*heatK (2*t) w:=fun w => by
  have hst:0 < sqrt t:=Real.sqrt_pos.mpr ht
  have ht_sq:t/sqrt t = sqrt t:=by
   field_simp [hst.ne'];exact (sq_sqrt ht.le).symm
  have ham:‖w‖ ≤ sqrt t+‖w‖^2/sqrt t:=by
   have hsq:0 ≤ (‖w‖ - sqrt t)^2:=sq_nonneg _
   have h1:‖w‖*sqrt t ≤ t+‖w‖^2:=by nlinarith [sq_sqrt ht.le]
   have h2:‖w‖ ≤ (t+‖w‖^2)/sqrt t:=(le_div_iff₀ hst).mpr h1
   rw [add_div,ht_sq] at h2;exact h2
  have hdiv_eq:(8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) w/sqrt t =
    (8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*heatK (2*t) w:=by
   calc
    (8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) w/sqrt t
     = (8*(2:ℝ)^((3:ℝ)/2)*(t/sqrt t))*heatK (2*t) w:=by ring
    _ = (8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*heatK (2*t) w:=by rw [ht_sq]
  calc
   ‖w‖*heatK t w ≤ (sqrt t+‖w‖^2/sqrt t)*heatK t w :=
    mul_le_mul_of_nonneg_right ham (h_2 ht w)
   _ = sqrt t*heatK t w+(heatK t w*‖w‖^2)/sqrt t:=by ring
   _ ≤ sqrt t*heatK t w+((8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) w)/sqrt t :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (h_50 ht w) (Real.sqrt_nonneg t))
   _ = sqrt t*heatK t w+(8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*heatK (2*t) w:=by
    rw [hdiv_eq]
 have hi_w0:Integrable (fun w:R3 => ‖w‖*heatK t w) volume :=
  (((h_5 ht).const_mul (sqrt t)).add
   ((h_5 (by positivity:0 < 2*t)).const_mul (8*(2:ℝ)^((3:ℝ)/2)*sqrt t))).mono'
   (continuous_norm.mul h_6).aestronglyMeasurable
   (ae_of_all _ fun w => by rw [norm_of_nonneg (mul_nonneg (norm_nonneg w) (h_2 ht w))];exact hdom_w w)
 have hmom:∫ w:R3, ‖w‖*heatK t w ≤ (1+8*(2:ℝ)^((3:ℝ)/2))*sqrt t:=by
  calc
   ∫ w:R3, ‖w‖*heatK t w
    ≤ ∫ w:R3, (sqrt t*heatK t w+(8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*heatK (2*t) w) :=
     integral_mono hi_w0 (((h_5 ht).const_mul _).add ((h_5 (by positivity)).const_mul _)) hdom_w
   _ = sqrt t*(∫ w:R3, heatK t w)+(8*(2:ℝ)^((3:ℝ)/2)*sqrt t)*(∫ w:R3, heatK (2*t) w):=by
     rw [integral_add ((h_5 ht).const_mul _) ((h_5 (by positivity)).const_mul _),
      integral_const_mul, integral_const_mul]
   _ = (1+8*(2:ℝ)^((3:ℝ)/2))*sqrt t:=by
     rw [h_29 ht,h_29 (by positivity)];ring
 have hprod_enn:∫⁻ z:R3, ofReal |heatK t (z+h) - heatK t z| ≤
   ofReal (((1+8*(2:ℝ)^((3:ℝ)/2))/2)*‖h‖*t^(-(1:ℝ)/2)):=by
  have hm_f:Measurable (fun p:R3 × ℝ => ofReal ((‖p.1+p.2 • h‖*‖h‖/(2*t))*heatK t (p.1+p.2 • h))):=by
   unfold heatK;fun_prop
  calc
   ∫⁻ z:R3, ofReal |heatK t (z+h) - heatK t z|
    ≤ ∫⁻ z:R3, ∫⁻ s in Ioc (0:ℝ) 1,
      ofReal ((‖z+s • h‖*‖h‖/(2*t))*heatK t (z+s • h)):=by
     refine lintegral_mono fun z => (ofReal_le_ofReal (hpt z)).trans (le_of_eq ?_)
     exact ofReal_integral_eq_lintegral_ofReal
      ((by unfold heatK;fun_prop:Continuous fun s:ℝ => (‖z+s • h‖*‖h‖/(2*t))*heatK t (z+s • h)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun s => mul_nonneg (by positivity) (h_2 ht _))
   _ = ∫⁻ s in Ioc (0:ℝ) 1, ∫⁻ z:R3,
      ofReal ((‖z+s • h‖*‖h‖/(2*t))*heatK t (z+s • h)) :=
     lintegral_lintegral_swap hm_f.aemeasurable
   _ = ∫⁻ _s in Ioc (0:ℝ) 1, ∫⁻ w:R3,
      ofReal ((‖w‖*‖h‖/(2*t))*heatK t w):=by
     refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
     exact (measurePreserving_add_right volume (s • h)).lintegral_comp_emb
      (MeasurableEquiv.addRight (s • h)).measurableEmbedding
      (fun w => ofReal ((‖w‖*‖h‖/(2*t))*heatK t w))
   _ = ∫⁻ w:R3, ofReal ((‖w‖*‖h‖/(2*t))*heatK t w):=by
     rw [setLIntegral_const,Real.volume_Ioc];norm_num
   _ ≤ ofReal (((1+8*(2:ℝ)^((3:ℝ)/2))/2)*‖h‖*t^(-(1:ℝ)/2)):=by
     have hi_w:Integrable (fun w:R3 => (‖w‖*‖h‖/(2*t))*heatK t w) volume:=by
      have heq:(fun w:R3 => (‖w‖*‖h‖/(2*t))*heatK t w) =
        fun w => (‖h‖/(2*t))*(‖w‖*heatK t w):=by ext w;ring
      rw [heq];exact hi_w0.const_mul _
     rw [← ofReal_integral_eq_lintegral_ofReal hi_w (ae_of_all _ fun w => mul_nonneg (by positivity) (h_2 ht w))]
     refine ofReal_le_ofReal ?_
     have heq:(∫ w:R3, (‖w‖*‖h‖/(2*t))*heatK t w) = (‖h‖/(2*t))*∫ w:R3, ‖w‖*heatK t w:=by
      rw [← integral_const_mul];refine integral_congr_ae (ae_of_all _ fun w => by ring)
     rw [heq]
     calc
      (‖h‖/(2*t))*∫ w:R3, ‖w‖*heatK t w
       ≤ (‖h‖/(2*t))*((1+8*(2:ℝ)^((3:ℝ)/2))*sqrt t) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = ((1+8*(2:ℝ)^((3:ℝ)/2))/2)*‖h‖*t^(-(1:ℝ)/2):=by
        rw [sqrt_eq_rpow,show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,rpow_neg ht.le]
        have hst:t^((1:ℝ)/2) ≠ 0:=(rpow_pos_of_pos ht _).ne'
        have ht_eq:t = t^((1:ℝ)/2)*t^((1:ℝ)/2):=by
         rw [← rpow_add ht];norm_num
        conv_lhs => lhs;rhs;rw [ht_eq]
        field_simp [hst]
 rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => abs_nonneg _)] at hprod_enn
 exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod_enn
private lemma besselK_L1_shift_holder :
  ∃ C:ℝ, 0 ≤ C ∧ ∀ h:R3, ∫ z:R3, |h_4 1 (z+h) - h_4 1 z| ≤ C*‖h‖^((1:ℝ)/2):=by
 let A0:ℝ:=(1+8*(2:ℝ)^((3:ℝ)/2))/2
 have hA0_pos:0 < A0:=by dsimp [A0];positivity
 let C:ℝ:=(Gamma ((1:ℝ)/2))⁻¹*sqrt (2*A0) *
  ∫ t in Ioi (0:ℝ), t^((1:ℝ)/4 - 1)*exp (-t)
 have hI14:IntegrableOn (fun t:ℝ => t^((1:ℝ)/4 - 1)*exp (-t)) (Ioi 0) volume :=
  h_13 (by norm_num)
 have hC_nn:0 ≤ C:=by
  dsimp [C]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Gamma_pos_of_pos (by norm_num)).le) (Real.sqrt_nonneg _))
   (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)
 refine ⟨C,hC_nn,fun h => ?_⟩
 have hint_diff:Integrable (fun z:R3 => |h_4 1 (z+h) - h_4 1 z|) volume :=
  (((h_11 zero_lt_one).comp_add_right h).sub (h_11 zero_lt_one)).abs
 have hpt:∀ᵐ z:R3 ∂volume, |h_4 1 (z+h) - h_4 1 z| ≤
   (Gamma ((1:ℝ)/2))⁻¹ *
    ∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t) * |heatK t (z+h) - heatK t z| := by
  have hnz1:∀ᵐ z:R3 ∂volume, z ≠ 0:=by rw [ae_iff];simp
  have hnz2:∀ᵐ z:R3 ∂volume, z+h ≠ 0:=by
   have:{ z:R3 | z+h = 0 } = {-h}:=by ext z;simp [add_eq_zero_iff_eq_neg]
   rw [ae_iff];simp [this]
  filter_upwards [hnz1,hnz2] with z hz1 hz2
  dsimp [h_4]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (Gamma_pos_of_pos (by norm_num))),
   ← integral_sub (h_35 zero_lt_one hz2) (h_35 zero_lt_one hz1)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Gamma_pos_of_pos (by norm_num)).le)
  refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← mul_sub, norm_eq_abs, abs_mul,
   abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _))]
 have hle_enn:∫⁻ z:R3, ofReal |h_4 1 (z+h) - h_4 1 z| ≤
   ofReal (C*‖h‖^((1:ℝ)/2)):=by
  have hm_t:Measurable (fun p:R3 × ℝ => ofReal (p.2^((1:ℝ)/2 - 1)*exp (-p.2) * |heatK p.2 (p.1+h) - heatK p.2 p.1|)):=by
   refine ENNReal.measurable_ofReal.comp
    (((measurable_snd.pow_const _).mul (measurable_exp.comp measurable_snd.neg)).mul
     ((h_40.comp (measurable_snd.prodMk (measurable_fst.add measurable_const))).sub
      (h_40.comp (measurable_snd.prodMk measurable_fst))).abs)
  calc
   ∫⁻ z:R3, ofReal |h_4 1 (z+h) - h_4 1 z|
    ≤ ∫⁻ z:R3, ofReal (Gamma ((1:ℝ)/2))⁻¹ *
      ∫⁻ t in Ioi (0:ℝ), ofReal (t^((1:ℝ)/2 - 1)*exp (-t) * |heatK t (z+h) - heatK t z|):=by
     refine lintegral_mono_ae ?_
     have hnz1:∀ᵐ z:R3 ∂volume, z ≠ 0:=by rw [ae_iff];simp
     have hnz2:∀ᵐ z:R3 ∂volume, z+h ≠ 0:=by
      have:{ z:R3 | z+h = 0 } = {-h}:=by ext z;simp [add_eq_zero_iff_eq_neg]
      rw [ae_iff];simp [this]
     filter_upwards [hpt,hnz1,hnz2] with z hz hz1 hz2
     refine (ofReal_le_ofReal hz).trans (le_of_eq ?_)
     have hi_z:IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-t) * |heatK t (z+h) - heatK t z|) (Ioi 0) volume:=by
      refine ((h_35 zero_lt_one hz2).sub (h_35 zero_lt_one hz1)).abs.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Pi.sub_apply]
      rw [← mul_sub,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos ht _) (exp_pos _))]
     rw [ofReal_mul (inv_nonneg.mpr (Gamma_pos_of_pos (by norm_num)).le),
      ofReal_integral_eq_lintegral_ofReal hi_z
       (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le) (abs_nonneg _))]
   _ = ofReal (Gamma ((1:ℝ)/2))⁻¹ *
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ z:R3, ofReal (t^((1:ℝ)/2 - 1)*exp (-t) * |heatK t (z+h) - heatK t z|):=by
     rw [lintegral_const_mul'' _ (hm_t.aemeasurable.lintegral_prod_right'),lintegral_lintegral_swap hm_t.aemeasurable]
   _ ≤ ofReal (Gamma ((1:ℝ)/2))⁻¹ *
      ∫⁻ t in Ioi (0:ℝ), ofReal (sqrt (2*A0)*‖h‖^((1:ℝ)/2)*(t^((1:ℝ)/4 - 1)*exp (-t))):=by
     refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => ?_)) zero_le
     have ht0:0 < t:=ht
     have hI1:∫ z:R3, |heatK t (z+h) - heatK t z| ≤ 2:=by
      have hle:∫ z:R3, |heatK t (z+h) - heatK t z| ≤ ∫ z:R3, (heatK t (z+h)+heatK t z) :=
       integral_mono (((h_5 ht0).comp_add_right h).sub (h_5 ht0)).abs
        (((h_5 ht0).comp_add_right h).add (h_5 ht0))
        (fun z => (abs_sub _ _).trans (by rw [abs_of_pos (heatK_pos ht0 _),abs_of_pos (heatK_pos ht0 _)]))
      have htr:∫ z:R3, heatK t (z+h) = 1:=by
       rw [integral_add_right_eq_self (heatK t) h,h_29 ht0]
      rw [integral_add ((h_5 ht0).comp_add_right h) (h_5 ht0),htr,h_29 ht0] at hle
      linarith
     have hI2:∫ z:R3, |heatK t (z+h) - heatK t z| ≤ A0*‖h‖*t^(-(1:ℝ)/2):=heatK_L1_shift_le ht0 h
     have hIg:∫ z:R3, |heatK t (z+h) - heatK t z| ≤ sqrt (2*A0)*‖h‖^((1:ℝ)/2)*t^(-(1:ℝ)/4):=by
      have hnn:0 ≤ ∫ z:R3, |heatK t (z+h) - heatK t z| := integral_nonneg fun _ => abs_nonneg _
      have hsq:(∫ z:R3, |heatK t (z+h) - heatK t z|)^2 ≤ 2*(A0*‖h‖*t^(-(1:ℝ)/2)):=by
       rw [sq];exact mul_le_mul hI1 hI2 hnn (by norm_num)
      have hs:=Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hnn] at hs
      refine hs.trans (le_of_eq ?_)
      rw [show 2*(A0*‖h‖*t^(-(1:ℝ)/2)) = (2*A0)*‖h‖*t^(-(1:ℝ)/2) by ring,
       Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      conv_lhs => lhs;rhs;rw [sqrt_eq_rpow]
      conv_lhs => rhs;rw [sqrt_eq_rpow,← rpow_mul ht0.le]
      congr 2;norm_num
     have hint_t:Integrable (fun z:R3 => t^((1:ℝ)/2 - 1)*exp (-t) * |heatK t (z+h) - heatK t z|) volume :=
      ((((h_5 ht0).comp_add_right h).sub (h_5 ht0)).abs).const_mul _
     rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_of_all _ fun _ => mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) (abs_nonneg _)),
      integral_const_mul]
     refine ofReal_le_ofReal ?_
     calc
      t^((1:ℝ)/2 - 1)*exp (-t)*∫ z:R3, |heatK t (z+h) - heatK t z|
       ≤ t^((1:ℝ)/2 - 1)*exp (-t)*(sqrt (2*A0)*‖h‖^((1:ℝ)/2)*t^(-(1:ℝ)/4)) :=
        mul_le_mul_of_nonneg_left hIg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)
      _ = sqrt (2*A0)*‖h‖^((1:ℝ)/2)*((t^((1:ℝ)/2 - 1)*t^(-(1:ℝ)/4))*exp (-t)):=by ring
      _ = sqrt (2*A0)*‖h‖^((1:ℝ)/2)*(t^((1:ℝ)/4 - 1)*exp (-t)):=by
        rw [← rpow_add ht0];congr 3;norm_num
   _ = ofReal (C*‖h‖^((1:ℝ)/2)):=by
     rw [← ofReal_integral_eq_lintegral_ofReal (hI14.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (by positivity) (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)),
      integral_const_mul, ← ofReal_mul (inv_nonneg.mpr (Gamma_pos_of_pos (by norm_num)).le)]
     congr 1;dsimp [C];ring
 rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => abs_nonneg _)] at hle_enn
 exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (rpow_nonneg (norm_nonneg h) _))).mp hle_enn
private lemma besselConv_holder_half {u:R3 → ℝ} {M:ℝ} (hM:0 ≤ M)
  (hm:AEStronglyMeasurable u volume) (hbd:∀ᵐ y ∂volume, ‖u y‖ ≤ M) :
  ∃ C:ℝ, 0 ≤ C ∧ ∀ x₁ x₂:R3, |h_10 u x₁ - h_10 u x₂| ≤ C*‖x₁ - x₂‖^((1:ℝ)/2):=by
 obtain ⟨C0,hC0_nn,hC0⟩:=besselK_L1_shift_holder
 refine ⟨C0*M,mul_nonneg hC0_nn hM,fun x₁ x₂ => ?_⟩
 have hi:∀ x:R3, Integrable (fun y:R3 => h_4 1 (x - y)*u y) volume:=fun x =>
  (((h_11 zero_lt_one).comp_sub_left x).const_mul M).mono'
   (((h_11 zero_lt_one).comp_sub_left x).aestronglyMeasurable.mul hm)
   (hbd.mono fun y hy => by
    rw [norm_mul,norm_of_nonneg (h_18 zero_lt_one _)]
    exact (mul_le_mul_of_nonneg_left hy (h_18 zero_lt_one _)).trans (le_of_eq (mul_comm _ _)))
 dsimp [h_10]
 rw [← integral_sub (hi x₁) (hi x₂)]
 calc
  |∫ y:R3, (h_4 1 (x₁ - y)*u y - h_4 1 (x₂ - y)*u y)|
   ≤ ∫ y:R3, ‖h_4 1 (x₁ - y)*u y - h_4 1 (x₂ - y)*u y‖ :=
    norm_eq_abs _ ▸ norm_integral_le_integral_norm _
  _ ≤ ∫ y:R3, M * |h_4 1 (x₁ - y) - h_4 1 (x₂ - y)| := by
    refine integral_mono_ae ((hi x₁).sub (hi x₂)).norm
     ((((h_11 zero_lt_one).comp_sub_left x₁).sub
      ((h_11 zero_lt_one).comp_sub_left x₂)).abs.const_mul M) ?_
    filter_upwards [hbd] with y hy
    rw [← sub_mul,norm_mul,norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans (le_of_eq (mul_comm _ _))
  _ = M*∫ z:R3, |h_4 1 (z+(x₁ - x₂)) - h_4 1 z| := by
    rw [integral_const_mul];congr 1
    have htr:=(h_3 x₂).integral_comp
     (MeasurableEquiv.subLeft x₂).measurableEmbedding
     (fun z => |h_4 1 (z+(x₁ - x₂)) - h_4 1 z|)
    rw [← htr]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have harg:(x₂ - y)+(x₁ - x₂) = x₁ - y:=by abel
    rw [harg]
  _ ≤ M*(C0*‖x₁ - x₂‖^((1:ℝ)/2)):=mul_le_mul_of_nonneg_left (hC0 (x₁ - x₂)) hM
  _ = (C0*M)*‖x₁ - x₂‖^((1:ℝ)/2):=by ring
private lemma euler_lagrange_weak {f0:L2} {f0Rad:ℝ → ℝ}
  (hf0_H:MemHHalf f0) (hf0_52:lp52NormSq f0 = 1) (hf0_E:hHalfEnergy f0 = sobolevInf)
  (hf0_nn:∀ r:ℝ, 0 < r → 0 ≤ f0Rad r)
  (hf0_ae:(f0:R3 → ℂ) =ᵐ[volume] fun x => (f0Rad ‖x‖:ℂ))
  {ψ:L2} (hψ_H:MemHHalf ψ) :
  ∫ ξ:R3, sqrt (4*Real.pi^2*‖ξ‖^2+1) *
    (((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
     ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im) =
  sobolevInf*∫ x:R3, (f0Rad ‖x‖)^((3:ℝ)/2)*((ψ:R3 → ℂ) x).re:=by
 let w:R3 → ℝ:=fun ξ => sqrt (4*Real.pi^2*‖ξ‖^2+1)
 have hw_nn:∀ ξ:R3, 0 ≤ w ξ:=fun _ => Real.sqrt_nonneg _
 have hw_m:AEStronglyMeasurable w volume:=(by unfold w;fun_prop:Continuous w).aestronglyMeasurable
 let B:ℝ:=∫ ξ:R3, w ξ *
  (((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
   ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im)
 let J:ℝ:=∫ x:R3, (f0Rad ‖x‖)^((3:ℝ)/2)*((ψ:R3 → ℂ) x).re
 have hB_int:Integrable (fun ξ:R3 => w ξ *
   (((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
    ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im)) volume:=by
  refine ((hf0_H.add hψ_H).const_mul (1/2)).mono'
   (hw_m.mul (((reCLM.comp_memLp (h_0 f0)).aestronglyMeasurable.mul
    (reCLM.comp_memLp (h_0 ψ)).aestronglyMeasurable).add
    ((Complex.imCLM.comp_memLp (h_0 f0)).aestronglyMeasurable.mul
    (Complex.imCLM.comp_memLp (h_0 ψ)).aestronglyMeasurable))) (ae_of_all _ fun ξ => ?_)
  rw [norm_eq_abs,abs_mul,abs_of_nonneg (hw_nn ξ)]
  have hcs : |((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
    ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im| ≤
    (1/2)*(‖(h_0 f0:R3 → ℂ) ξ‖^2+‖(h_0 ψ:R3 → ℂ) ξ‖^2):=by
   have hn1:‖(h_0 f0:R3 → ℂ) ξ‖^2 = ((h_0 f0:R3 → ℂ) ξ).re^2+((h_0 f0:R3 → ℂ) ξ).im^2:=by
    rw [Complex.sq_norm,normSq_apply];ring
   have hn2:‖(h_0 ψ:R3 → ℂ) ξ‖^2 = ((h_0 ψ:R3 → ℂ) ξ).re^2+((h_0 ψ:R3 → ℂ) ξ).im^2:=by
    rw [Complex.sq_norm,normSq_apply];ring
   rw [hn1,hn2,abs_le];constructor <;>
   ·
    nlinarith [sq_nonneg (((h_0 f0:R3 → ℂ) ξ).re - ((h_0 ψ:R3 → ℂ) ξ).re),
     sq_nonneg (((h_0 f0:R3 → ℂ) ξ).re+((h_0 ψ:R3 → ℂ) ξ).re),
     sq_nonneg (((h_0 f0:R3 → ℂ) ξ).im - ((h_0 ψ:R3 → ℂ) ξ).im),
     sq_nonneg (((h_0 f0:R3 → ℂ) ξ).im+((h_0 ψ:R3 → ℂ) ξ).im)]
  calc
   w ξ * |((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
     ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im|
    ≤ w ξ*((1/2)*(‖(h_0 f0:R3 → ℂ) ξ‖^2+‖(h_0 ψ:R3 → ℂ) ξ‖^2)) :=
     mul_le_mul_of_nonneg_left hcs (hw_nn ξ)
   _ = (1/2)*(w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2+w ξ*‖(h_0 ψ:R3 → ℂ) ξ‖^2):=by ring
 have hmem_t:∀ t:ℝ, MemHHalf (f0+(t:ℂ) • ψ):=fun t => by
  let tC:ℂ:=(t:ℂ)
  change Integrable (fun ξ:R3 => w ξ*‖(h_0 (f0+tC • ψ):R3 → ℂ) ξ‖^2) volume
  refine (((hf0_H.add (hψ_H.const_mul (t^2))).const_mul 2)).mono'
   (hw_m.mul ((Lp.memLp (h_0 (f0+tC • ψ))).aestronglyMeasurable.norm.pow 2)) ?_
  rw [map_add h_0,map_smul h_0]
  filter_upwards [Lp.coeFn_add (h_0 f0) (tC • h_0 ψ),Lp.coeFn_smul tC (h_0 ψ)] with ξ h1 h2
  rw [norm_of_nonneg (mul_nonneg (hw_nn ξ) (sq_nonneg _)),h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul]
  have hsq:‖(h_0 f0:R3 → ℂ) ξ+tC*(h_0 ψ:R3 → ℂ) ξ‖^2 ≤
    2*(‖(h_0 f0:R3 → ℂ) ξ‖^2+t^2*‖(h_0 ψ:R3 → ℂ) ξ‖^2):=by
   have htri:=norm_add_le ((h_0 f0:R3 → ℂ) ξ) (tC*(h_0 ψ:R3 → ℂ) ξ)
   rw [norm_mul] at htri
   dsimp only [tC] at htri
   rw [norm_real,norm_eq_abs] at htri
   nlinarith [sq_nonneg (‖(h_0 f0:R3 → ℂ) ξ‖ - |t| * ‖(h_0 ψ:R3 → ℂ) ξ‖), sq_abs t,
    norm_nonneg ((h_0 f0:R3 → ℂ) ξ+tC*(h_0 ψ:R3 → ℂ) ξ)]
  calc
   w ξ*‖(h_0 f0:R3 → ℂ) ξ+tC*(h_0 ψ:R3 → ℂ) ξ‖^2
    ≤ w ξ*(2*(‖(h_0 f0:R3 → ℂ) ξ‖^2+t^2*‖(h_0 ψ:R3 → ℂ) ξ‖^2)) :=
     mul_le_mul_of_nonneg_left hsq (hw_nn ξ)
   _ = 2*(w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2+t^2*(w ξ*‖(h_0 ψ:R3 → ℂ) ξ‖^2)):=by ring
 have hE_eq:∀ t:ℝ, hHalfEnergy (f0+(t:ℂ) • ψ) = hHalfEnergy f0+2*t*B+t^2*hHalfEnergy ψ:=fun t => by
  let tC:ℂ:=(t:ℂ)
  change ∫ ξ:R3, w ξ*‖(h_0 (f0+tC • ψ):R3 → ℂ) ξ‖^2 =
   (∫ ξ:R3, w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2)+2*t*B +
   t^2*∫ ξ:R3, w ξ*‖(h_0 ψ:R3 → ℂ) ξ‖^2
  have hpt:(fun ξ:R3 => w ξ*‖(h_0 (f0+tC • ψ):R3 → ℂ) ξ‖^2) =ᵐ[volume]
    fun ξ => w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2 +
     (2*t)*(w ξ*(((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
      ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im)) +
     t^2*(w ξ*‖(h_0 ψ:R3 → ℂ) ξ‖^2):=by
   rw [map_add h_0,map_smul h_0]
   filter_upwards [Lp.coeFn_add (h_0 f0) (tC • h_0 ψ),Lp.coeFn_smul tC (h_0 ψ)] with ξ h1 h2
   rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, normSq_apply]
   dsimp only [tC]
   simp only [add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
   ring
  have hf0_H':Integrable (fun ξ:R3 => w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2) volume:=hf0_H
  have hψ_H':Integrable (fun ξ:R3 => w ξ*‖(h_0 ψ:R3 → ℂ) ξ‖^2) volume:=hψ_H
  have h12:Integrable (fun ξ:R3 => w ξ*‖(h_0 f0:R3 → ℂ) ξ‖^2 +
    (2*t)*(w ξ*(((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
     ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im))) volume :=
   hf0_H'.add (hB_int.const_mul _)
  rw [integral_congr_ae hpt, integral_add h12 (hψ_H'.const_mul _),
   integral_add hf0_H' (hB_int.const_mul _), integral_const_mul, integral_const_mul]
 have hdE:HasDerivAt (fun t:ℝ => hHalfEnergy (f0+(t:ℂ) • ψ)) (2*B) 0:=by
  have h1:(fun t:ℝ => hHalfEnergy (f0+(t:ℂ) • ψ)) = fun t => hHalfEnergy f0+2*B*t+hHalfEnergy ψ*t^2:=by
   ext t;rw [hE_eq t];ring
  rw [h1]
  have h2:HasDerivAt (fun t:ℝ => hHalfEnergy f0+2*B*t+hHalfEnergy ψ*t^2)
    (0+2*B*1+hHalfEnergy ψ*(2*(0:ℝ)^1)) 0 :=
   ((hasDerivAt_const (0:ℝ) _).add ((hasDerivAt_id (0:ℝ)).const_mul _)).add
    ((hasDerivAt_pow 2 (0:ℝ)).const_mul _)
  convert h2 using 1;ring
 let I:ℝ → ℝ:=fun t => ∫ x:R3, ‖(f0:R3 → ℂ) x+(t:ℂ)*(ψ:R3 → ℂ) x‖^((5:ℝ)/2)
 have hI0:I 0 = 1:=by
  have hlp:=hf0_52;dsimp [lp52NormSq] at hlp
  have hto1:(eLpNorm (f0:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal = 1:=by
   nlinarith [toReal_nonneg (a:=eLpNorm (f0:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)] at hto1
  have heq:(fun x:R3 => ‖(f0:R3 → ℂ) x‖ₑ^((5:ℝ)/2)) =
    fun x => ofReal (‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)):=by
   ext x;rw [← ofReal_norm,ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (h_9 hf0_H)
   (ae_of_all _ fun _ => by positivity),
   ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
   toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => by positivity) _)] at hto1
  have hpow:=congrArg (fun r:ℝ => r^((5:ℝ)/2)) hto1
  rw [← rpow_mul (integral_nonneg fun _ => by positivity), one_div_mul_cancel (by norm_num),
   rpow_one, Real.one_rpow] at hpow
  simpa [I] using hpow
 have hI_eq_lp:∀ t:ℝ, lp52NormSq (f0+(t:ℂ) • ψ) = (I t)^((4:ℝ)/5):=fun t => by
  let tC:ℂ:=(t:ℂ)
  let gt:L2:=f0+tC • ψ
  change (eLpNorm (gt:R3 → ℂ) (ofReal ((5:ℝ)/2)) volume).toReal^2 = (I t)^((4:ℝ)/5)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)]
  have hae_t:(fun x:R3 => ‖(gt:R3 → ℂ) x‖ₑ^((5:ℝ)/2)) =ᵐ[volume]
    fun x => ofReal (‖(f0:R3 → ℂ) x+tC*(ψ:R3 → ℂ) x‖^((5:ℝ)/2)):=by
   filter_upwards [Lp.coeFn_add f0 (tC • ψ),Lp.coeFn_smul tC ψ] with x h1 h2
   dsimp only [gt]
   rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← ofReal_norm,
    ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hi_t:Integrable (fun x:R3 => ‖(f0:R3 → ℂ) x+tC*(ψ:R3 → ℂ) x‖^((5:ℝ)/2)) volume:=by
   refine (h_9 (hmem_t t)).congr ?_
   filter_upwards [Lp.coeFn_add f0 (tC • ψ),Lp.coeFn_smul tC ψ] with x h1 h2
   dsimp only [tC] at h1 h2 ⊢
   rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul]
  rw [lintegral_congr_ae hae_t, ← ofReal_integral_eq_lintegral_ofReal hi_t (ae_of_all _ fun _ => by positivity),
   ofReal_rpow_of_nonneg (integral_nonneg fun _ => by positivity) (by positivity),
   toReal_ofReal (rpow_nonneg (integral_nonneg fun _ => by positivity) _),
   ← rpow_natCast _ 2, ← rpow_mul (integral_nonneg fun _ => by positivity)]
  congr 1;norm_num
 have hI_deriv:HasDerivAt I (((5:ℝ)/2)*J) 0:=by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq:∀ t:ℝ, t ≠ 0 →
    t⁻¹ • (I t - I 0) = ∫ x:R3, t⁻¹*(‖(f0:R3 → ℂ) x+(t:ℂ)*(ψ:R3 → ℂ) x‖^((5:ℝ)/2) -
     ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)):=fun t _ => by
   let tC:ℂ:=(t:ℂ)
   have hi_t:Integrable (fun x:R3 => ‖(f0:R3 → ℂ) x+tC*(ψ:R3 → ℂ) x‖^((5:ℝ)/2)) volume :=
    (h_9 (hmem_t t)).congr (by
     filter_upwards [Lp.coeFn_add f0 (tC • ψ),Lp.coeFn_smul tC ψ] with x h1 h2
     dsimp only [tC] at h1 h2 ⊢
     rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul])
   have hi0:Integrable (fun x:R3 => ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)) volume :=
    h_9 hf0_H
   dsimp only [I,smul_eq_mul]
   simp only [Complex.ofReal_zero,zero_mul,add_zero]
   rw [← integral_sub hi_t hi0,← integral_const_mul]
  have hlim_int:Tendsto (fun t:ℝ => ∫ x:R3, t⁻¹*(‖(f0:R3 → ℂ) x+(t:ℂ)*(ψ:R3 → ℂ) x‖^((5:ℝ)/2) -
    ‖(f0:R3 → ℂ) x‖^((5:ℝ)/2))) (𝓝[≠] 0)
    (𝓝 (∫ x:R3, ((5:ℝ)/2)*((f0Rad ‖x‖)^((3:ℝ)/2)*((ψ:R3 → ℂ) x).re))):=by
   refine tendsto_integral_filter_of_dominated_convergence
    (bound:=fun x => 10*(‖(f0:R3 → ℂ) x‖^((5:ℝ)/2)+‖(ψ:R3 → ℂ) x‖^((5:ℝ)/2))) ?_ ?_ ?_ ?_
   ·
    exact Eventually.of_forall fun t =>
     aestronglyMeasurable_const.mul
      (((continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
       ((Lp.memLp f0).aestronglyMeasurable.add (aestronglyMeasurable_const.mul (Lp.memLp ψ).aestronglyMeasurable)).norm).sub
       ((continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable (Lp.memLp f0).aestronglyMeasurable.norm))
   ·
    have hev1:∀ᶠ t:ℝ in 𝓝[≠] 0, |t| ≤ 1:=by
     filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) zero_lt_one)] with t ht
     rw [mem_ball,dist_eq,sub_zero] at ht;exact le_of_lt ht
    have hev:∀ᶠ t:ℝ in 𝓝[≠] 0, |t| ≤ 1 ∧ t ≠ 0:=hev1.and self_mem_nhdsWithin
    filter_upwards [hev] with t ⟨ht1,ht0⟩
    refine ae_of_all _ fun x => ?_
    let z:ℂ:=(f0:R3 → ℂ) x
    let v:ℂ:=(ψ:R3 → ℂ) x
    have hmvt : |‖z+(t:ℂ)*v‖^((5:ℝ)/2) - ‖z‖^((5:ℝ)/2)| ≤
      ((5:ℝ)/2)*(‖z‖+‖v‖)^((3:ℝ)/2)*(|t| * ‖v‖):=by
     let a:ℝ:=min ‖z‖ ‖z+(t:ℂ)*v‖
     let b:ℝ:=max ‖z‖ ‖z+(t:ℂ)*v‖
     have ha_nn:0 ≤ a:=le_min (norm_nonneg _) (norm_nonneg _)
     have htv_le:‖(t:ℂ)*v‖ ≤ ‖v‖:=by
      rw [norm_mul,norm_real,norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)
     have hb_le:b ≤ ‖z‖+‖v‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) ((norm_add_le z _).trans (add_le_add le_rfl htv_le))
     have hd_rpow:∀ s ∈ Icc a b, HasDerivAt (fun r:ℝ => r^((5:ℝ)/2)) (((5:ℝ)/2)*s^((3:ℝ)/2)) s:=fun s hs => by
      by_cases hs0:s = 0
      ·
       subst hs0;rw [zero_rpow (by norm_num),mul_zero,hasDerivAt_iff_tendsto_slope_zero]
       have h1:Tendsto (fun u:ℝ => |u| ^ ((3:ℝ)/2)) (𝓝[≠] 0) (𝓝 0):=by
        have:=((continuous_rpow_const (by norm_num:(0:ℝ) ≤ 3/2)).comp continuous_abs).continuousAt (x:=(0:ℝ)) |>.tendsto
        dsimp only [Function.comp_def] at this
        rw [abs_zero,zero_rpow (by norm_num)] at this
        exact this.mono_left nhdsWithin_le_nhds
       refine squeeze_zero_norm' ?_ h1
       filter_upwards [self_mem_nhdsWithin] with u hu
       rw [smul_eq_mul,zero_add,zero_rpow (by norm_num),sub_zero,norm_eq_abs,abs_mul,abs_inv]
       by_cases hu_nn:0 ≤ u
       ·
        rw [abs_of_nonneg (rpow_nonneg hu_nn _),abs_of_nonneg hu_nn]
        have hu_pos:0 < u:=lt_of_le_of_ne hu_nn (Ne.symm hu)
        rw [show u^((5:ℝ)/2) = u*u^((3:ℝ)/2) by
         conv_lhs => rw [show (5:ℝ)/2 = 1+3/2 by norm_num,rpow_add hu_pos,rpow_one]]
        have hcancel:u⁻¹*(u*u^((3:ℝ)/2)) = u^((3:ℝ)/2):=by field_simp [hu_pos.ne']
        exact hcancel.le
       ·
        push Not at hu_nn
        rw [Real.rpow_def_of_neg hu_nn,abs_mul,abs_of_pos (exp_pos _)]
        have hcos : |Real.cos (((5:ℝ)/2)*Real.pi)| ≤ 1:=abs_cos_le_one _
        have hpos:0 < -u:=neg_pos.mpr hu_nn
        have hexp:exp (Real.log u*((5:ℝ)/2)) = (-u)^((5:ℝ)/2):=by
         rw [← Real.log_neg_eq_log u,Real.rpow_def_of_pos hpos]
        rw [hexp,abs_of_neg hu_nn]
        calc
         (-u)⁻¹*((-u)^((5:ℝ)/2) * |Real.cos (((5:ℝ)/2)*Real.pi)|)
          ≤ (-u)⁻¹*((-u)^((5:ℝ)/2)*1) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (rpow_nonneg hpos.le _)) (by positivity)
         _ = (-u)^((3:ℝ)/2):=by
           rw [mul_one, show (-u)^((5:ℝ)/2) = (-u)*(-u)^((3:ℝ)/2) by
            conv_lhs => rw [show (5:ℝ)/2 = 1+3/2 by norm_num,rpow_add hpos,rpow_one]]
           have hu0:u ≠ 0:=hu
           field_simp [hu0,hpos.ne']
      ·
       have h1:=(hasDerivAt_id s).rpow_const (p:=(5:ℝ)/2) (Or.inl hs0)
       refine h1.congr_deriv ?_;rw [one_mul];dsimp only [id];congr 2;norm_num
     have hlip:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hd_rpow s hs).hasDerivWithinAt)
      (fun s hs => by
       rw [norm_of_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (ha_nn.trans hs.1) _))]
       exact mul_le_mul_of_nonneg_left (rpow_le_rpow (ha_nn.trans hs.1) (hs.2.trans hb_le) (by norm_num)) (by norm_num))
      (show ‖z‖ ∈ Icc a b from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show ‖z+(t:ℂ)*v‖ ∈ Icc a b from ⟨min_le_right _ _,le_max_right _ _⟩)
     rw [norm_eq_abs,norm_eq_abs] at hlip
     refine hlip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
     have hsub:=abs_norm_sub_norm_le (z+(t:ℂ)*v) z
     rw [add_sub_cancel_left,norm_mul,norm_real,norm_eq_abs] at hsub
     exact hsub
    rw [norm_eq_abs,abs_mul,abs_inv]
    calc
     |t|⁻¹ * |‖z+(t:ℂ)*v‖^((5:ℝ)/2) - ‖z‖^((5:ℝ)/2)|
      ≤ |t|⁻¹*(((5:ℝ)/2)*(‖z‖+‖v‖)^((3:ℝ)/2)*(|t| * ‖v‖)) :=
       mul_le_mul_of_nonneg_left hmvt (by positivity)
     _ = ((5:ℝ)/2)*((‖z‖+‖v‖)^((3:ℝ)/2)*‖v‖):=by
       field_simp [(abs_pos.mpr ht0).ne']
     _ ≤ 10*(‖z‖^((5:ℝ)/2)+‖v‖^((5:ℝ)/2)):=by
       let M0:ℝ:=max ‖z‖ ‖v‖
       have hM0:0 ≤ M0:=le_max_of_le_left (norm_nonneg z)
       have h1:(‖z‖+‖v‖)^((3:ℝ)/2)*‖v‖ ≤ (2*M0)^((3:ℝ)/2)*M0 :=
        mul_le_mul (rpow_le_rpow (by positivity) (by linarith [le_max_left ‖z‖ ‖v‖,le_max_right ‖z‖ ‖v‖]) (by norm_num))
         (le_max_right _ _) (norm_nonneg _) (by positivity)
       have h2:(2*M0)^((3:ℝ)/2)*M0 = (2:ℝ)^((3:ℝ)/2)*M0^((5:ℝ)/2):=by
        rw [mul_rpow (by norm_num) hM0,mul_assoc]
        conv_lhs => rhs;rhs;rw [← rpow_one M0]
        rw [← rpow_add_of_nonneg hM0 (by norm_num) (by norm_num)];congr 2;norm_num
       have h2le:(2:ℝ)^((3:ℝ)/2) ≤ 4:=by
        have:((2:ℝ)^((3:ℝ)/2))^2 = 8:=by
         rw [← rpow_natCast _ 2,← rpow_mul (by norm_num)];norm_num
        nlinarith [rpow_nonneg (by norm_num:(0:ℝ) ≤ 2) ((3:ℝ)/2)]
       have hM_le:M0^((5:ℝ)/2) ≤ ‖z‖^((5:ℝ)/2)+‖v‖^((5:ℝ)/2):=by
        rcases le_total ‖z‖ ‖v‖ with h | h
        · simp [M0,max_eq_right h];positivity
        · simp [M0,max_eq_left h];positivity
       nlinarith [rpow_nonneg hM0 ((5:ℝ)/2)]
   · exact ((h_9 hf0_H).add (h_9 hψ_H)).const_mul 10
   ·
    have hnz:∀ᵐ x:R3 ∂volume, x ≠ 0:=by rw [ae_iff];simp
    filter_upwards [hf0_ae,hnz] with x hx hx0
    have ha_nn:0 ≤ f0Rad ‖x‖:=hf0_nn ‖x‖ (norm_pos_iff.mpr hx0)
    rw [hx]
    let a:ℝ:=f0Rad ‖x‖
    let v:ℂ:=(ψ:R3 → ℂ) x
    suffices hda:HasDerivAt (fun t:ℝ => ‖(a:ℂ)+(t:ℂ)*v‖^((5:ℝ)/2))
      (((5:ℝ)/2)*(a^((3:ℝ)/2)*v.re)) 0 by
     have h:=hasDerivAt_iff_tendsto_slope_zero.mp hda
     simpa [smul_eq_mul] using h
    by_cases ha0:a = 0
    ·
     rw [ha0,zero_rpow (by norm_num),zero_mul,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
     have h1:Tendsto (fun t:ℝ => |t| ^ ((3:ℝ)/2)*‖v‖^((5:ℝ)/2)) (𝓝[≠] 0) (𝓝 0):=by
      have hc:Continuous (fun t:ℝ => |t| ^ ((3:ℝ)/2)*‖v‖^((5:ℝ)/2)) :=
       ((continuous_rpow_const (by norm_num:(0:ℝ) ≤ 3/2)).comp continuous_abs).mul continuous_const
      have:=hc.continuousAt (x:=(0:ℝ)) |>.tendsto
      rw [abs_zero,zero_rpow (by norm_num),zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
     refine squeeze_zero_norm' ?_ h1
     filter_upwards [self_mem_nhdsWithin] with t ht
     rw [smul_eq_mul, Complex.ofReal_zero, zero_add, zero_mul, add_zero, zero_add, norm_zero, zero_rpow (by norm_num),
      sub_zero, norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
      norm_mul, norm_real, norm_eq_abs, mul_rpow (abs_nonneg t) (norm_nonneg v)]
     have ht_pos:0 < |t| := abs_pos.mpr ht
     rw [show |t| ^ ((5:ℝ)/2) = |t| * |t| ^ ((3:ℝ)/2) by
      conv_lhs => rw [show (5:ℝ)/2 = 1+3/2 by norm_num,rpow_add ht_pos,rpow_one]]
     field_simp [ht_pos.ne'];exact le_rfl
    ·
     have ha_pos:0 < a:=lt_of_le_of_ne ha_nn (Ne.symm ha0)
     have hfn:(fun t:ℝ => ‖(a:ℂ)+(t:ℂ)*v‖^((5:ℝ)/2)) =
       fun t => ((a+t*v.re)^2+(t*v.im)^2)^((5:ℝ)/4):=by
      ext t
      have hnsq:‖(a:ℂ)+(t:ℂ)*v‖ = sqrt ((a+t*v.re)^2+(t*v.im)^2):=by
       rw [norm_def,normSq_apply]
       simp only [add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
       ring_nf
      rw [hnsq,sqrt_eq_rpow,← rpow_mul (by positivity)]
      congr 1;norm_num
     rw [hfn]
     have hg:HasDerivAt (fun t:ℝ => (a+t*v.re)^2+(t*v.im)^2) (2*a*v.re) 0:=by
      have h1:HasDerivAt (fun t:ℝ => a+t*v.re) v.re 0 :=
       ((hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).mul_const v.re)).congr_deriv (by ring)
      have h2:HasDerivAt (fun t:ℝ => t*v.im) v.im 0 :=
       ((hasDerivAt_id (0:ℝ)).mul_const v.im).congr_deriv (by ring)
      exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring)
     have hpos0:(a+0*v.re)^2+(0*v.im)^2 ≠ 0:=by simp [ha_pos.ne']
     refine (hg.rpow_const (p:=(5:ℝ)/4) (Or.inl hpos0)).congr_deriv ?_
     simp only [zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
     rw [← rpow_natCast a 2, ← rpow_mul ha_pos.le,
      show (2:ℕ)*((5:ℝ)/4 - 1) = 1/2 by norm_num]
     have ha32:a^((3:ℝ)/2) = a^((1:ℝ)/2)*a:=by
      conv_rhs => rhs;rw [← rpow_one a]
      rw [← rpow_add ha_pos];norm_num
     rw [ha32];ring
  rw [integral_const_mul] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add];exact (hslope_eq t ht).symm
 let F:ℝ → ℝ:=fun t => hHalfEnergy (f0+(t:ℂ) • ψ) - sobolevInf*(I t)^((4:ℝ)/5)
 have hdF:HasDerivAt F (2*(B - sobolevInf*J)) 0:=by
  have hdI45:HasDerivAt (fun t => (I t)^((4:ℝ)/5)) (2*J) 0:=by
   have h1:=hI_deriv.rpow_const (p:=(4:ℝ)/5) (Or.inl (by rw [hI0];norm_num))
   rw [hI0,Real.one_rpow] at h1
   exact h1.congr_deriv (by ring)
  exact (hdE.sub (hdI45.const_mul sobolevInf)).congr_deriv (by ring)
 have hmin:IsLocalMin F 0:=by
  have hcontI:ContinuousAt I 0:=hI_deriv.continuousAt
  have hev:∀ᶠ t:ℝ in 𝓝 0, 0 < I t:=hcontI.eventually (Ioi_mem_nhds (by rw [hI0];norm_num))
  filter_upwards [hev] with t ht_pos
  have hF0:F 0 = 0:=by
   dsimp only [F]
   rw [hI0,Real.one_rpow,mul_one,Complex.ofReal_zero,zero_smul,add_zero,hf0_E,sub_self]
  rw [hF0]
  let tC:ℂ:=(t:ℂ)
  let gt:L2:=f0+tC • ψ
  have hne:gt ≠ 0:=by
   intro h0
   have hlp0:lp52NormSq gt = 0:=by
    dsimp only [lp52NormSq];rw [h0,eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume),eLpNorm_zero];simp
   have hlp_eq:lp52NormSq gt = (I t)^((4:ℝ)/5):=hI_eq_lp t
   rw [hlp_eq] at hlp0
   have:0 < (I t)^((4:ℝ)/5):=rpow_pos_of_pos ht_pos _
   linarith
  have hge:sobolevInf ≤ hHalfEnergy gt/lp52NormSq gt:=sobolevInf_le (hmem_t t) hne
  have hlp_pos:0 < lp52NormSq gt:=by rw [hI_eq_lp t];exact rpow_pos_of_pos ht_pos _
  have hmul:=(le_div_iff₀ hlp_pos).mp hge
  change 0 ≤ hHalfEnergy gt - sobolevInf*(I t)^((4:ℝ)/5)
  rw [← hI_eq_lp t];linarith
 have hzero:2*(B - sobolevInf*J) = 0:=hmin.hasDerivAt_eq_zero hdF
 linarith
private lemma h_74 {u:R3 → ℝ} {p r:ℝ}
  (hp:1 < p) (hr:1 < r) (hpq:1/((4:ℝ)/3)+1/p = 1+1/r)
  (hu:MemLp u (ofReal p) volume) :
  MemLp (h_10 u) (ofReal r) volume:=by
 have hq:(1:ℝ) < 4/3:=by norm_num
 have hle:=lintegral_convolution_le
  (k:=fun x => ‖h_4 1 x‖ₑ) (u:=fun x => ‖u x‖ₑ)
  h_26.aestronglyMeasurable.enorm
  hu.aestronglyMeasurable.enorm
  hp hq hr (by linarith)
 have hB_fin:(∫⁻ x:R3, ‖h_4 1 x‖ₑ^((4:ℝ)/3))^(1/((4:ℝ)/3)) < ⊤:=by
  have h:=h_26.2
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)] at h
 have hu_fin:(∫⁻ x:R3, ‖u x‖ₑ^p)^(1/p) < ⊤:=by
  have h:=hu.2
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by linarith)] at h
 have hfin:(∫⁻ x:R3, (∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ*‖u y‖ₑ)^r)^(1/r) < ⊤ :=
  hle.trans_lt (mul_lt_top hB_fin hu_fin)
 have hm_prod:AEStronglyMeasurable (fun p:R3 × R3 => h_4 1 (p.1 - p.2)*u p.2) (volume.prod volume) :=
  ((h_26.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
   h_23.quasiMeasurePreserving)).mul hu.aestronglyMeasurable.comp_snd
 have hm_bc:AEStronglyMeasurable (h_10 u) volume:=hm_prod.integral_prod_right'
 refine ⟨hm_bc,?_⟩
 rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
  toReal_ofReal (by linarith)]
 refine (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by linarith)) (by positivity)).trans_lt hfin
 refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
 refine lintegral_congr fun y => enorm_mul _ _
private lemma euler_lagrange_bessel_ae {f0:L2} {f0Rad:ℝ → ℝ}
  (hf0_H:MemHHalf f0) (hf0_52:lp52NormSq f0 = 1) (hf0_E:hHalfEnergy f0 = sobolevInf)
  (hf0_nn:∀ r:ℝ, 0 < r → 0 ≤ f0Rad r)
  (hf0_ae:(f0:R3 → ℂ) =ᵐ[volume] fun x => (f0Rad ‖x‖:ℂ)) :
  (f0:R3 → ℂ) =ᵐ[volume] fun x => ((sobolevInf*h_10 (fun y => (f0Rad ‖y‖)^((3:ℝ)/2)) x:ℝ):ℂ):=by
 let u0:R3 → ℝ:=fun y => (f0Rad ‖y‖)^((3:ℝ)/2)
 have hu0_nn:∀ᵐ y:R3 ∂volume, 0 ≤ u0 y:=by
  have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
  filter_upwards [hnz] with y hy
  exact rpow_nonneg (hf0_nn ‖y‖ (norm_pos_iff.mpr hy)) _
 have hu0_53:MemLp u0 (ofReal ((5:ℝ)/3)) volume:=by
  have hm:AEStronglyMeasurable u0 volume:=by
   have hm1:AEStronglyMeasurable (fun y:R3 => ‖(f0:R3 → ℂ) y‖^((3:ℝ)/2)) volume :=
    (continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable (Lp.memLp f0).aestronglyMeasurable.norm
   refine hm1.congr ?_
   have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   filter_upwards [hf0_ae,hnz] with y hy hy0
   rw [hy,norm_real,norm_of_nonneg (hf0_nn ‖y‖ (norm_pos_iff.mpr hy0))]
  refine ⟨hm,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)]
  have hlt52:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
   (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mp (h_36 hf0_H).2
  rw [toReal_ofReal (by norm_num)] at hlt52
  have heq:∫⁻ y:R3, ‖u0 y‖ₑ^((5:ℝ)/3) = ∫⁻ y:R3, ‖(f0:R3 → ℂ) y‖ₑ^((5:ℝ)/2):=by
   refine lintegral_congr_ae ?_
   have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   filter_upwards [hf0_ae,hnz] with y hy hy0
   have ha:0 ≤ f0Rad ‖y‖:=hf0_nn ‖y‖ (norm_pos_iff.mpr hy0)
   dsimp [u0]
   rw [hy, ← ofReal_norm, ← ofReal_norm, norm_real, norm_of_nonneg ha,
    norm_of_nonneg (rpow_nonneg ha _),
    ofReal_rpow_of_nonneg (rpow_nonneg ha _) (by norm_num),
    ← rpow_mul ha, show ((3:ℝ)/2)*(5/3) = 5/2 by norm_num,
    ofReal_rpow_of_nonneg ha (by norm_num)]
  rw [heq];exact rpow_lt_top_of_nonneg (by positivity) hlt52.ne
 have hbc_207:MemLp (h_10 u0) (ofReal ((20:ℝ)/7)) volume :=
  h_74 (by norm_num) (by norm_num) (by norm_num) hu0_53
 let w:R3 → ℂ:=fun x => (f0:R3 → ℂ) x - ((sobolevInf*h_10 u0 x:ℝ):ℂ)
 have hw_loc:∀ R:ℝ, 0 < R → MemLp ((ball (0:R3) R).indicator w) 2 volume:=fun R _ => by
  have h1:MemLp ((ball (0:R3) R).indicator (f0:R3 → ℂ)) 2 volume :=
   (Lp.memLp f0).indicator isOpen_ball.measurableSet
  have h2:MemLp ((ball (0:R3) R).indicator (fun x => ((sobolevInf*h_10 u0 x:ℝ):ℂ))) 2 volume:=by
   have hbc_c:MemLp (fun x => ((sobolevInf*h_10 u0 x:ℝ):ℂ)) (ofReal ((20:ℝ)/7)) volume :=
    (hbc_207.const_mul sobolevInf).mono
     (continuous_ofReal.comp_aestronglyMeasurable (hbc_207.const_mul sobolevInf).aestronglyMeasurable)
     (ae_of_all _ fun x => by rw [norm_real])
   have:Fact (volume (ball (0:R3) R) < ⊤):=⟨MeasureTheory.measure_ball_lt_top⟩
   have hr:MemLp (fun x => ((sobolevInf*h_10 u0 x:ℝ):ℂ)) 2 (volume.restrict (ball (0:R3) R)) :=
    (hbc_c.restrict _).mono_exponent (by rw [show (2:ℝ≥0∞) = ofReal 2 by norm_num];exact ofReal_le_ofReal (by norm_num))
   exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet).mpr hr
  refine (h1.sub h2).ae_eq (ae_of_all _ fun x => ?_)
  dsimp [w];by_cases hx:x ∈ ball (0:R3) R <;> simp [hx]
 have hsch_re:∀ g:𝓢(R3, ℂ), (∫ x:R3, g x*w x).re = 0:=fun g => by
  let mR:R3 → ℝ:=fun ξ => (sqrt (4*Real.pi^2*‖ξ‖^2+1))⁻¹
  let m:R3 → ℂ:=fun ξ => (mR ξ:ℂ)
  have hm_cont:Continuous m :=
   continuous_ofReal.comp ((by fun_prop:Continuous fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).inv₀
    fun ξ => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hm_m:AEStronglyMeasurable m volume:=hm_cont.aestronglyMeasurable
  have hm_bd:∀ ξ:R3, ‖m ξ‖ ≤ 1:=fun ξ => by
   dsimp [m,mR];rw [norm_real,norm_of_nonneg (by positivity)]
   have hge1:(1:ℝ) ≤ sqrt (4*Real.pi^2*‖ξ‖^2+1):=by
    calc (1:ℝ) = sqrt 1:=Real.sqrt_one.symm
     _ ≤ sqrt (4*Real.pi^2*‖ξ‖^2+1):=Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4*Real.pi^2*‖ξ‖^2 by positivity])
   exact inv_le_one_of_one_le₀ hge1
  let gL2:L2:=g.toLp 2 volume
  let ψ:L2:=fmOp m hm_m zero_le_one hm_bd gL2
  have hψ_F:(h_0 ψ:R3 → ℂ) =ᵐ[volume] fun ξ => m ξ*(h_0 gL2:R3 → ℂ) ξ :=
   coeFn_fourier_fmOp m hm_m zero_le_one hm_bd gL2
  have hψ_H:MemHHalf ψ:=by
   refine (h_1 (Lp.memLp (h_0 gL2))).mono'
    (((by fun_prop:Continuous fun ξ:R3 => sqrt (4*Real.pi^2*‖ξ‖^2+1)).aestronglyMeasurable).mul
     ((Lp.memLp (h_0 ψ)).aestronglyMeasurable.norm.pow 2)) ?_
   filter_upwards [hψ_F] with ξ hξ
   have hs_pos:0 < sqrt (4*Real.pi^2*‖ξ‖^2+1):=Real.sqrt_pos.mpr (by positivity)
   have hs_ge1:1 ≤ sqrt (4*Real.pi^2*‖ξ‖^2+1):=by
    calc (1:ℝ) = sqrt 1:=Real.sqrt_one.symm
     _ ≤ sqrt (4*Real.pi^2*‖ξ‖^2+1):=Real.sqrt_le_sqrt (by linarith [show 0 ≤ 4*Real.pi^2*‖ξ‖^2 by positivity])
   rw [norm_of_nonneg (by positivity),← h_21,hξ,norm_mul,mul_pow]
   dsimp only [m,mR]
   have hsq:sqrt (4*Real.pi^2*‖ξ‖^2+1)*(sqrt (4*Real.pi^2*‖ξ‖^2+1))⁻¹^2 =
     (sqrt (4*Real.pi^2*‖ξ‖^2+1))⁻¹:=by field_simp [hs_pos.ne']
   rw [norm_real,norm_of_nonneg (inv_nonneg.mpr hs_pos.le),← mul_assoc,hsq]
   simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs_ge1) (sq_nonneg _)
  have hψ_conv:(ψ:R3 → ℂ) =ᵐ[volume] fun x => ∫ y:R3, (h_4 1 (x - y):ℂ)*g y:=by
   have hbkC:Integrable (fun x:R3 => (h_4 1 x:ℂ)) volume:=(h_11 zero_lt_one).ofReal
   have hconv_mem:=h_54 hbkC (g.memLp 2 volume)
   have hF_conv:=h_58 hbkC (g.memLp 2 volume)
   have hEq_g:(g.memLp 2 volume).toLp (g:R3 → ℂ) = gL2 :=
    Lp.ext ((g.memLp 2 volume).coeFn_toLp.trans (g.coeFn_toLp 2 volume).symm)
   rw [hEq_g] at hF_conv
   have hF_eq:h_0 ψ = h_0 (hconv_mem.toLp _):=by
    refine Lp.ext ?_
    filter_upwards [hψ_F,hF_conv] with ξ h1 h2
    rw [h1,h2,fourier_besselK_complex zero_lt_one ξ]
    have hsqrt:(4*Real.pi^2*‖ξ‖^2+1)^(-((1:ℝ)/2)) = (sqrt (4*Real.pi^2*‖ξ‖^2+1))⁻¹:=by
     rw [sqrt_eq_rpow,rpow_neg (by positivity)]
    rw [hsqrt]
   have hψ_eq:ψ = hconv_mem.toLp _:=by
    have:=congrArg h_22 hF_eq
    rwa [h_44,h_44] at this
   rw [hψ_eq];exact hconv_mem.coeFn_toLp
  have hLHS:∫ ξ:R3, sqrt (4*Real.pi^2*‖ξ‖^2+1) *
     (((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
      ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im) =
    (∫ x:R3, g x*(f0:R3 → ℂ) x).re:=by
   have hF_re:∫ ξ:R3, sqrt (4*Real.pi^2*‖ξ‖^2+1) *
      (((h_0 f0:R3 → ℂ) ξ).re*((h_0 ψ:R3 → ℂ) ξ).re +
       ((h_0 f0:R3 → ℂ) ξ).im*((h_0 ψ:R3 → ℂ) ξ).im) =
     (@inner ℂ L2 _ (h_0 gL2) (h_0 f0)).re:=by
    rw [L2.inner_def, ← reCLM_apply,
     ← reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hψ_F] with ξ hξ
    have hs_pos:0 < sqrt (4*Real.pi^2*‖ξ‖^2+1):=Real.sqrt_pos.mpr (by positivity)
    rw [hξ];dsimp only [m,mR]
    simp only [reCLM_apply, RCLike.inner_apply, mul_re, mul_im,
     ofReal_re, ofReal_im, Complex.conj_re, Complex.conj_im,
     zero_mul, sub_zero, add_zero]
    field_simp [hs_pos.ne'];ring
   have hpl:@inner ℂ L2 _ (h_0 gL2) (h_0 f0) = @inner ℂ L2 _ gL2 f0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map gL2 f0
   rw [hF_re, hpl, L2.inner_def, ← reCLM_apply,
    ← reCLM.integral_comp_comm (L2.integrable_inner _ _),
    ← reCLM_apply, ← reCLM.integral_comp_comm (h_7 (g.memLp 2 volume) (Lp.memLp f0))]
   refine integral_congr_ae ?_
   filter_upwards [g.coeFn_toLp 2 volume,hf0_ae] with x h1 h2
   rw [h1,h2]
   simp only [reCLM_apply, RCLike.inner_apply, mul_re, ofReal_re,
    ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
   ring
  have hg_bc_int:Integrable (fun y:R3 => g y*((h_10 u0 y:ℝ):ℂ)) volume:=by
   have hconj:((20:ℝ)/13).HolderConjugate ((20:ℝ)/7):=by rw [Real.holderConjugate_iff];norm_num
   have hg_2013:MemLp (fun y:R3 => g y) (ofReal ((20:ℝ)/13)) volume :=
    g.memLp (ofReal ((20:ℝ)/13)) volume
   have hbc_c:MemLp (fun y:R3 => ((h_10 u0 y:ℝ):ℂ)) (ofReal ((20:ℝ)/7)) volume :=
    hbc_207.mono (continuous_ofReal.comp_aestronglyMeasurable hbc_207.aestronglyMeasurable)
     (ae_of_all _ fun y => by rw [norm_real])
   refine ⟨g.continuous.aestronglyMeasurable.mul hbc_c.aestronglyMeasurable,?_⟩
   rw [HasFiniteIntegral]
   have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    hg_2013.aestronglyMeasurable.enorm hbc_c.aestronglyMeasurable.enorm
   have h1_lt:(∫⁻ y:R3, ‖g y‖ₑ^((20:ℝ)/13))^(1/((20:ℝ)/13)) < ⊤:=by
    have h:=hg_2013.2
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
     toReal_ofReal (by norm_num)] at h
   have h2_lt:(∫⁻ y:R3, ‖((h_10 u0 y:ℝ):ℂ)‖ₑ^((20:ℝ)/7))^(1/((20:ℝ)/7)) < ⊤:=by
    have h:=hbc_c.2
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
     toReal_ofReal (by norm_num)] at h
   refine (lintegral_mono fun y => le_of_eq (enorm_mul _ _)).trans_lt (hhold.trans_lt (mul_lt_top h1_lt h2_lt))
  have hRHS:∫ x:R3, u0 x*((ψ:R3 → ℂ) x).re =
    (∫ y:R3, g y*((h_10 u0 y:ℝ):ℂ)).re:=by
   have hg_bd:∀ y:R3, ‖g y‖ ≤ SchwartzMap.seminorm ℝ 0 0 g:=fun y => by
    simpa using SchwartzMap.le_seminorm ℝ 0 0 g y
   have hprod_int:Integrable (fun p:R3 × R3 => u0 p.1*(h_4 1 (p.1 - p.2)*(g p.2).re)) (volume.prod volume):=by
    have hbg_52:MemLp (fun x:R3 => ∫ y:R3, h_4 1 (x - y)*‖g y‖) (ofReal ((5:ℝ)/2)) volume:=by
     have hg_52:MemLp (fun y:R3 => ‖g y‖) (ofReal ((5:ℝ)/2)) volume :=
      (g.memLp (ofReal ((5:ℝ)/2)) volume).norm
     have hm_p:AEStronglyMeasurable (fun p:R3 × R3 => h_4 1 (p.1 - p.2)*‖g p.2‖) (volume.prod volume) :=
      ((h_26.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
       h_23.quasiMeasurePreserving)).mul hg_52.aestronglyMeasurable.comp_snd
     refine ⟨hm_p.integral_prod_right',?_⟩
     rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
      toReal_ofReal (by norm_num)]
     have h52_le:∀ x:R3, (∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ*‖g y‖ₑ)^((5:ℝ)/2) ≤
       ∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ*‖g y‖ₑ^((5:ℝ)/2):=fun x => by
      have hconj:((5:ℝ)/3).HolderConjugate ((5:ℝ)/2):=by rw [Real.holderConjugate_iff];norm_num
      have h1:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
       ((h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
        (h_3 x).quasiMeasurePreserving).pow_const ((3:ℝ)/5))
       (((h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
        (h_3 x).quasiMeasurePreserving).pow_const ((2:ℝ)/5)).mul
        g.continuous.aestronglyMeasurable.enorm)
      dsimp only [Function.comp_def,Pi.mul_apply] at h1
      have hsplit:∀ y:R3, ‖h_4 1 (x - y)‖ₑ*‖g y‖ₑ =
        ‖h_4 1 (x - y)‖ₑ^((3:ℝ)/5)*(‖h_4 1 (x - y)‖ₑ^((2:ℝ)/5)*‖g y‖ₑ):=fun y => by
       rw [← mul_assoc,← h_27 (by norm_num) (by norm_num)];norm_num
      have hB1:∫⁻ y:R3, (‖h_4 1 (x - y)‖ₑ^((3:ℝ)/5))^((5:ℝ)/3) = 1:=by
       have heq:(fun y:R3 => (‖h_4 1 (x - y)‖ₑ^((3:ℝ)/5))^((5:ℝ)/3)) =
         fun y => ofReal (h_4 1 (x - y)):=by
        ext y;rw [← ENNReal.rpow_mul, show (3:ℝ)/5*(5/3) = 1 by norm_num, ENNReal.rpow_one,
         ← ofReal_norm, norm_of_nonneg (h_18 zero_lt_one _)]
       rw [heq, (h_3 x).lintegral_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ofReal (h_4 1 z)),
        ← ofReal_integral_eq_lintegral_ofReal (h_11 zero_lt_one)
         (ae_of_all _ fun _ => h_18 zero_lt_one _), integral_besselK zero_lt_one, ofReal_one]
      simp_rw [hsplit]
      have hpow:=ENNReal.rpow_le_rpow h1 (by norm_num:(0:ℝ) ≤ 5/2)
      rw [hB1, ENNReal.one_rpow, one_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
       ENNReal.rpow_one] at hpow
      refine hpow.trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
       show (2:ℝ)/5*(5/2) = 1 by norm_num, ENNReal.rpow_one]
     have htot_lt:∫⁻ x:R3, (∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ*‖g y‖ₑ)^((5:ℝ)/2) < ⊤:=by
      refine (lintegral_mono h52_le).trans_lt ?_
      have hm_e:AEMeasurable (fun p:R3 × R3 => ‖h_4 1 (p.1 - p.2)‖ₑ*‖g p.2‖ₑ^((5:ℝ)/2)) (volume.prod volume) :=
       (h_26.aestronglyMeasurable.enorm.comp_fst.comp_quasiMeasurePreserving
        h_23.quasiMeasurePreserving).mul
        ((g.continuous.aestronglyMeasurable.enorm.pow_const _).comp_snd)
      rw [lintegral_lintegral_swap hm_e]
      have hinner:∀ y:R3, ∫⁻ x:R3, ‖h_4 1 (x - y)‖ₑ*‖g y‖ₑ^((5:ℝ)/2) = ‖g y‖ₑ^((5:ℝ)/2):=fun y => by
       have hm_b:AEMeasurable (fun x:R3 => ‖h_4 1 (x - y)‖ₑ) volume :=
        h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
         (h_19 y).quasiMeasurePreserving
       rw [lintegral_mul_const'' _ hm_b]
       have heq:∫⁻ x:R3, ‖h_4 1 (x - y)‖ₑ = 1:=by
        rw [(h_19 y).lintegral_comp_emb (MeasurableEquiv.subRight y).measurableEmbedding
         (fun z => ‖h_4 1 z‖ₑ)]
        have heq2:(fun z:R3 => ‖h_4 1 z‖ₑ) = fun z => ofReal (h_4 1 z):=by
         ext z;rw [← ofReal_norm,norm_of_nonneg (h_18 zero_lt_one _)]
        rw [heq2, ← ofReal_integral_eq_lintegral_ofReal (h_11 zero_lt_one)
         (ae_of_all _ fun _ => h_18 zero_lt_one _), integral_besselK zero_lt_one, ofReal_one]
       rw [heq,one_mul]
      simp_rw [hinner]
      have h52:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
       (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mp (g.memLp (ofReal ((5:ℝ)/2)) volume).2
      rwa [toReal_ofReal (by norm_num)] at h52
     refine (ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)) (by positivity)).trans_lt
      (rpow_lt_top_of_nonneg (by positivity) htot_lt.ne)
     refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => by
      rw [enorm_mul,enorm_norm]))
    have hm_p:AEStronglyMeasurable (fun p:R3 × R3 => u0 p.1*(h_4 1 (p.1 - p.2)*(g p.2).re)) (volume.prod volume) :=
     hu0_53.aestronglyMeasurable.comp_fst.mul
      (((h_26.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving
       h_23.quasiMeasurePreserving)).mul
       (continuous_re.comp g.continuous).aestronglyMeasurable.comp_snd)
    refine ⟨hm_p,?_⟩
    rw [HasFiniteIntegral,lintegral_prod _ hm_p.enorm]
    have hconj:((5:ℝ)/3).HolderConjugate ((5:ℝ)/2):=by rw [Real.holderConjugate_iff];norm_num
    have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
     hu0_53.aestronglyMeasurable.enorm hbg_52.aestronglyMeasurable.enorm
    have h1_lt:(∫⁻ x:R3, ‖u0 x‖ₑ^((5:ℝ)/3))^(1/((5:ℝ)/3)) < ⊤:=by
     have h:=hu0_53.2
     rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
      toReal_ofReal (by norm_num)] at h
    have h2_lt:(∫⁻ x:R3, ‖∫ y:R3, h_4 1 (x - y)*‖g y‖‖ₑ^((5:ℝ)/2))^(1/((5:ℝ)/2)) < ⊤:=by
     have h:=hbg_52.2
     rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
      toReal_ofReal (by norm_num)] at h
    refine (lintegral_mono fun x => ?_).trans_lt (hhold.trans_lt (mul_lt_top h1_lt h2_lt))
    have hm_y:AEMeasurable (fun y:R3 => ‖h_4 1 (x - y)‖ₑ*‖(g y).re‖ₑ) volume :=
     (h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
      (h_3 x).quasiMeasurePreserving).mul
      (continuous_re.comp g.continuous).aestronglyMeasurable.enorm
    rw [show (fun y:R3 => ‖u0 x*(h_4 1 (x - y)*(g y).re)‖ₑ) =
      fun y => ‖u0 x‖ₑ*(‖h_4 1 (x - y)‖ₑ*‖(g y).re‖ₑ) by ext y;simp [enorm_mul],
     lintegral_const_mul'' _ hm_y]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hi_bg:Integrable (fun y:R3 => h_4 1 (x - y)*‖g y‖) volume:=by
     refine (((h_11 zero_lt_one).comp_sub_left x).const_mul (SchwartzMap.seminorm ℝ 0 0 g)).mono'
      (((h_11 zero_lt_one).comp_sub_left x).aestronglyMeasurable.mul g.continuous.norm.aestronglyMeasurable)
      (ae_of_all _ fun y => by
       rw [norm_mul,norm_of_nonneg (h_18 zero_lt_one _),norm_of_nonneg (norm_nonneg _)]
       exact (mul_le_mul_of_nonneg_left (hg_bd y) (h_18 zero_lt_one _)).trans (le_of_eq (mul_comm _ _)))
    dsimp only
    rw [← ofReal_norm, norm_of_nonneg (integral_nonneg fun y => mul_nonneg (h_18 zero_lt_one _) (norm_nonneg _)),
     ofReal_integral_eq_lintegral_ofReal hi_bg (ae_of_all _ fun y => mul_nonneg (h_18 zero_lt_one _) (norm_nonneg _))]
    refine lintegral_mono fun y => ?_
    rw [ofReal_mul (h_18 zero_lt_one _),← ofReal_norm,norm_of_nonneg (h_18 zero_lt_one _)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← ofReal_norm,norm_eq_abs];exact ofReal_le_ofReal (abs_re_le_norm _)
   have hψ_re:(fun x:R3 => u0 x*((ψ:R3 → ℂ) x).re) =ᵐ[volume]
     fun x => ∫ y:R3, u0 x*(h_4 1 (x - y)*(g y).re):=by
    filter_upwards [hψ_conv] with x hx
    rw [hx,← reCLM_apply]
    have hi_y:Integrable (fun y:R3 => (h_4 1 (x - y):ℂ)*g y) volume:=by
     refine (((h_11 zero_lt_one).comp_sub_left x).const_mul (SchwartzMap.seminorm ℝ 0 0 g)).mono'
      ((((h_11 zero_lt_one).comp_sub_left x).ofReal).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
      (ae_of_all _ fun y => by
       rw [norm_mul,norm_real,norm_of_nonneg (h_18 zero_lt_one _)]
       exact (mul_le_mul_of_nonneg_left (hg_bd y) (h_18 zero_lt_one _)).trans (le_of_eq (mul_comm _ _)))
    rw [← reCLM.integral_comp_comm hi_y,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [reCLM_apply,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
   rw [integral_congr_ae hψ_re,integral_integral_swap hprod_int]
   rw [← reCLM_apply,← reCLM.integral_comp_comm hg_bc_int]
   refine integral_congr_ae (ae_of_all _ fun y => ?_)
   simp only [reCLM_apply,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
   dsimp [h_10]
   rw [← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun x => ?_)
   dsimp only;rw [show y - x = -(x - y) by abel,besselK_neg];ring
  have hel:=euler_lagrange_weak hf0_H hf0_52 hf0_E hf0_nn hf0_ae hψ_H
  rw [hLHS,hRHS] at hel
  have hi1:Integrable (fun x:R3 => g x*(f0:R3 → ℂ) x) volume :=
   h_7 (g.memLp 2 volume) (Lp.memLp f0)
  have hi2:Integrable (fun x:R3 => g x*((sobolevInf*h_10 u0 x:ℝ):ℂ)) volume:=by
   refine (hg_bc_int.const_mul (sobolevInf:ℂ)).congr (ae_of_all _ fun x => by push_cast;ring)
  have hsplit:(fun x:R3 => g x*w x) = fun x => g x*(f0:R3 → ℂ) x - g x*((sobolevInf*h_10 u0 x:ℝ):ℂ):=by
   ext x;dsimp [w];ring
  rw [hsplit,integral_sub hi1 hi2,sub_re]
  have hfac:(∫ x:R3, g x*((sobolevInf*h_10 u0 x:ℝ):ℂ)) =
    (sobolevInf:ℂ)*∫ x:R3, g x*((h_10 u0 x:ℝ):ℂ):=by
   rw [← integral_const_mul];refine integral_congr_ae (ae_of_all _ fun x => by push_cast;ring)
  rw [hfac,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  linarith
 have hw0:w =ᵐ[volume] 0:=by
  refine h_41 hw_loc fun g => ?_
  have hre:=hsch_re g
  have him:=hsch_re ((-I) • g)
  have hsm:(∫ x:R3, ((-I) • g) x*w x) = (-I)*∫ x:R3, g x*w x:=by
   rw [← integral_const_mul];refine integral_congr_ae (ae_of_all _ fun x => by simp [smul_eq_mul];ring)
  rw [hsm] at him
  simp only [mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
   zero_mul, neg_mul, one_mul, zero_sub, neg_neg] at him
  exact Complex.ext hre him
 filter_upwards [hw0] with x hx
 exact sub_eq_zero.mp hx
private lemma exists_canonical_minimizer :
  ∃ (fc:R3 → ℝ) (fcRad:ℝ → ℝ) (f0:L2) (M:ℝ),
   0 < M ∧
   MemHHalf f0 ∧
   f0 ≠ 0 ∧
   lp52NormSq f0 = 1 ∧
   hHalfEnergy f0 = sobolevInf ∧
   ((f0:R3 → ℂ) =ᵐ[volume] fun x => (fc x:ℂ)) ∧
   (∀ x:R3, fc x = fcRad ‖x‖) ∧
   (∀ r:ℝ, 0 ≤ r → 0 < fcRad r) ∧
   (∀ r₁ r₂:ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → fcRad r₂ ≤ fcRad r₁) ∧
   (∀ x:R3, 0 < fc x ∧ fc x ≤ M) ∧
   (∀ x:R3, fc x = sobolevInf*h_10 (fun y => (fc y)^((3:ℝ)/2)) x) ∧
   (∃ C ≥ 0, ∀ x₁ x₂:R3, |fc x₁ - fc x₂| ≤ C*‖x₁ - x₂‖^((1:ℝ)/2)):=by
 obtain ⟨f0,f0Rad,hf0_H,hf0_ne,hf0_52,hf0_E,hf0_nn,hf0_anti,hf0_ae⟩:=exists_radial_minimizer
 let u0:R3 → ℝ:=fun y => (f0Rad ‖y‖)^((3:ℝ)/2)
 let fc:R3 → ℝ:=fun x => sobolevInf*h_10 u0 x
 let fcRad:ℝ → ℝ:=fun r => fc (r • e0)
 have hEL:=euler_lagrange_bessel_ae hf0_H hf0_52 hf0_E hf0_nn hf0_ae
 have hf0_fc_ae:(f0:R3 → ℂ) =ᵐ[volume] fun x => (fc x:ℂ):=hEL
 have hrad_eq_fc:(fun x:R3 => f0Rad ‖x‖) =ᵐ[volume] fc:=by
  filter_upwards [hf0_ae,hf0_fc_ae] with x h1 h2
  exact Complex.ofReal_injective (h1.symm.trans h2)
 have hboot:∀ {r r':ℝ}, 3/2 < r → 1 < r' → 3/4+3/(2*r) = 1+1/r' →
   MemLp (fun x:R3 => f0Rad ‖x‖) (ofReal r) volume →
   MemLp (fun x:R3 => f0Rad ‖x‖) (ofReal r') volume:=fun {r r'} hr hr' heq hmem => by
  have hp:(1:ℝ) < 2*r/3:=by linarith
  have hu_p:MemLp u0 (ofReal (2*r/3)) volume:=by
   have hm:AEStronglyMeasurable u0 volume :=
    (continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hmem.aestronglyMeasurable
   refine ⟨hm,?_⟩
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by linarith)]
   have hlt:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).mp hmem.2
   rw [toReal_ofReal (by linarith)] at hlt
   have heq_l:∫⁻ y:R3, ‖u0 y‖ₑ^(2*r/3) = ∫⁻ y:R3, ‖f0Rad ‖y‖‖ₑ^r:=by
    refine lintegral_congr_ae ?_
    have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
    filter_upwards [hnz] with y hy0
    have ha:0 ≤ f0Rad ‖y‖:=hf0_nn ‖y‖ (norm_pos_iff.mpr hy0)
    dsimp [u0]
    rw [← ofReal_norm, ← ofReal_norm, norm_of_nonneg ha, norm_of_nonneg (rpow_nonneg ha _),
     ofReal_rpow_of_nonneg (rpow_nonneg ha _) (by linarith), ← rpow_mul ha,
     show ((3:ℝ)/2)*(2*r/3) = r by ring, ofReal_rpow_of_nonneg ha (by linarith)]
   rw [heq_l];exact rpow_lt_top_of_nonneg (by positivity) hlt.ne
  have hpq_eq:1/((4:ℝ)/3)+1/(2*r/3) = 1+1/r':=by
   have h1:(1:ℝ)/((4:ℝ)/3) = 3/4:=by norm_num
   have h2:(1:ℝ)/(2*r/3) = 3/(2*r):=by field_simp [(by linarith:r ≠ 0)]
   rw [h1,h2];exact heq
  have hbc_r':MemLp (h_10 u0) (ofReal r') volume :=
   h_74 hp hr' hpq_eq hu_p
  exact (hbc_r'.const_mul sobolevInf).ae_eq hrad_eq_fc.symm
 have hr52:MemLp (fun x:R3 => f0Rad ‖x‖) (ofReal ((5:ℝ)/2)) volume:=by
  refine ((h_36 hf0_H).mono
   (continuous_re.comp_aestronglyMeasurable (Lp.memLp f0).aestronglyMeasurable)
   (ae_of_all _ fun x => abs_re_le_norm _)).ae_eq ?_
  filter_upwards [hf0_ae] with x hx;rw [hx,ofReal_re]
 have hr207:=hboot (r:=5/2) (r':=20/7) (by norm_num) (by norm_num) (by norm_num) hr52
 have hr4011:=hboot (r:=20/7) (r':=40/11) (by norm_num) (by norm_num) (by norm_num) hr207
 have hr8013:=hboot (r:=40/11) (r':=80/13) (by norm_num) (by norm_num) (by norm_num) hr4011
 have hu0_4:MemLp u0 (ofReal (4:ℝ)) volume:=by
  have hm:AEStronglyMeasurable u0 volume :=
   (continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hr52.aestronglyMeasurable
  refine ⟨hm,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
   toReal_ofReal (by norm_num)]
  have hlt52:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
   (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mp hr52.2
  have hlt80:=(eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
   (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top).mp hr8013.2
  rw [toReal_ofReal (by norm_num)] at hlt52 hlt80
  have hpt:∀ᵐ y:R3 ∂volume, ‖u0 y‖ₑ^(4:ℝ) ≤ ‖f0Rad ‖y‖‖ₑ^((5:ℝ)/2)+‖f0Rad ‖y‖‖ₑ^((80:ℝ)/13):=by
   have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   filter_upwards [hnz] with y hy0
   have ha:0 ≤ f0Rad ‖y‖:=hf0_nn ‖y‖ (norm_pos_iff.mpr hy0)
   dsimp [u0]
   rw [← ofReal_norm, ← ofReal_norm, norm_of_nonneg ha, norm_of_nonneg (rpow_nonneg ha _),
    ofReal_rpow_of_nonneg (rpow_nonneg ha _) (by norm_num), ← rpow_mul ha,
    show ((3:ℝ)/2)*4 = 6 by norm_num,
    ofReal_rpow_of_nonneg ha (by norm_num), ofReal_rpow_of_nonneg ha (by norm_num),
    ← ofReal_add (rpow_nonneg ha _) (rpow_nonneg ha _)]
   refine ofReal_le_ofReal ?_
   by_cases ha1:f0Rad ‖y‖ ≤ 1
   ·
    by_cases ha0:f0Rad ‖y‖ = 0
    · simp [ha0]
    ·
     have hap:0 < f0Rad ‖y‖:=lt_of_le_of_ne ha (Ne.symm ha0)
     exact (Real.rpow_le_rpow_of_exponent_ge hap ha1 (by norm_num)).trans (le_add_of_nonneg_right (rpow_nonneg ha _))
   ·
    push Not at ha1
    exact (rpow_le_rpow_of_exponent_le ha1.le (by norm_num)).trans (le_add_of_nonneg_left (rpow_nonneg ha _))
  have hlt4:∫⁻ y:R3, ‖u0 y‖ₑ^(4:ℝ) < ⊤:=by
   refine (lintegral_mono_ae hpt).trans_lt ?_
   rw [lintegral_add_left' (hr52.aestronglyMeasurable.enorm.pow_const _)]
   exact ENNReal.add_lt_top.mpr ⟨hlt52,hlt80⟩
  exact rpow_lt_top_of_nonneg (by positivity) hlt4.ne
 have hi_u0:∀ x:R3, Integrable (fun y:R3 => h_4 1 (x - y)*u0 y) volume:=fun x => by
  have hm:AEStronglyMeasurable (fun y:R3 => h_4 1 (x - y)*u0 y) volume :=
   (h_26.aestronglyMeasurable.comp_quasiMeasurePreserving
    (h_3 x).quasiMeasurePreserving).mul hu0_4.aestronglyMeasurable
  refine ⟨hm,?_⟩
  rw [HasFiniteIntegral]
  have hconj:((4:ℝ)/3).HolderConjugate 4:=by rw [Real.holderConjugate_iff];norm_num
  have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
   (h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
    (h_3 x).quasiMeasurePreserving)
   hu0_4.aestronglyMeasurable.enorm
  dsimp only [Function.comp_def,Pi.mul_apply] at hhold
  have h1_lt:(∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ^((4:ℝ)/3))^(1/((4:ℝ)/3)) < ⊤:=by
   rw [(h_3 x).lintegral_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖h_4 1 z‖ₑ^((4:ℝ)/3))]
   have h:=h_26.2
   rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)] at h
  have h2_lt:(∫⁻ y:R3, ‖u0 y‖ₑ^(4:ℝ))^(1/(4:ℝ)) < ⊤:=by
   have h:=hu0_4.2
   rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)] at h
  refine (lintegral_mono fun y => le_of_eq (enorm_mul _ _)).trans_lt (hhold.trans_lt (mul_lt_top h1_lt h2_lt))
 let M:ℝ:=sobolevInf*((eLpNorm (h_4 1) (ofReal ((4:ℝ)/3)) volume).toReal *
   (eLpNorm u0 (ofReal (4:ℝ)) volume).toReal)+1
 have hM_pos:0 < M:=by
  dsimp [M];have hA:=h_34
  have h1:0 ≤ (eLpNorm (h_4 1) (ofReal ((4:ℝ)/3)) volume).toReal:=toReal_nonneg
  have h2:0 ≤ (eLpNorm u0 (ofReal (4:ℝ)) volume).toReal:=toReal_nonneg
  positivity
 have hfc_le_M:∀ x:R3, fc x ≤ M:=fun x => by
  have hconj:((4:ℝ)/3).HolderConjugate 4:=by rw [Real.holderConjugate_iff];norm_num
  have hhold:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
   (h_26.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
    (h_3 x).quasiMeasurePreserving)
   hu0_4.aestronglyMeasurable.enorm
  dsimp only [Function.comp_def,Pi.mul_apply] at hhold
  have hB_eq:(∫⁻ y:R3, ‖h_4 1 (x - y)‖ₑ^((4:ℝ)/3))^(1/((4:ℝ)/3)) =
    eLpNorm (h_4 1) (ofReal ((4:ℝ)/3)) volume:=by
   rw [(h_3 x).lintegral_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖h_4 1 z‖ₑ^((4:ℝ)/3)),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)]
  have hu_eq:(∫⁻ y:R3, ‖u0 y‖ₑ^(4:ℝ))^(1/(4:ℝ)) = eLpNorm u0 (ofReal (4:ℝ)) volume:=by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top,
    toReal_ofReal (by norm_num)]
  rw [hB_eq,hu_eq] at hhold
  have hbc_enn:ofReal (h_10 u0 x) ≤
    eLpNorm (h_4 1) (ofReal ((4:ℝ)/3)) volume*eLpNorm u0 (ofReal (4:ℝ)) volume:=by
   refine (ofReal_le_ofReal (le_abs_self _)).trans ?_
   rw [← norm_eq_abs,ofReal_norm]
   refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun y => le_of_eq (enorm_mul _ _)).trans hhold)
  have hbc_real:h_10 u0 x ≤ (eLpNorm (h_4 1) (ofReal ((4:ℝ)/3)) volume).toReal *
    (eLpNorm u0 (ofReal (4:ℝ)) volume).toReal:=by
   have h1:=toReal_mono (ENNReal.mul_ne_top h_26.2.ne hu0_4.2.ne) hbc_enn
   rw [toReal_mul] at h1
   have hnn:0 ≤ h_10 u0 x:=by
    dsimp [h_10];refine integral_nonneg_of_ae ?_
    have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
    filter_upwards [hnz] with y hy0
    exact mul_nonneg (h_18 zero_lt_one _) (rpow_nonneg (hf0_nn ‖y‖ (norm_pos_iff.mpr hy0)) _)
   rwa [toReal_ofReal hnn] at h1
  dsimp [fc,M]
  nlinarith [h_34]
 have hfc_pos:∀ x:R3, 0 < fc x:=fun x => by
  by_contra hle;push Not at hle
  have hnn_ae:∀ᵐ y:R3 ∂volume, 0 ≤ h_4 1 (x - y)*u0 y:=by
   have hnz:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   filter_upwards [hnz] with y hy0
   exact mul_nonneg (h_18 zero_lt_one _) (rpow_nonneg (hf0_nn ‖y‖ (norm_pos_iff.mpr hy0)) _)
  have h0:h_10 u0 x = 0 :=
   le_antisymm (nonpos_of_mul_nonpos_right hle h_34) (integral_nonneg_of_ae hnn_ae)
  have hae0:=(integral_eq_zero_iff_of_nonneg_ae hnn_ae (hi_u0 x)).mp h0
  have hf0_zero:f0 = 0:=by
   refine Lp.ext ?_
   have hnz0:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   have hnzx:∀ᵐ y:R3 ∂volume, x - y ≠ 0:=by
    have:{ y:R3 | x - y = 0 } = {x}:=by ext y;simp [sub_eq_zero,eq_comm]
    rw [ae_iff];simp [this]
   filter_upwards [hae0,hnz0,hnzx,hf0_ae,Lp.coeFn_zero ℂ 2 volume] with y hy0 hne0 hnex hfy h0y
   rw [hfy,h0y,Pi.zero_apply]
   have hu0_z:u0 y = 0:=(mul_eq_zero.mp hy0).resolve_left (besselK_pos_of_ne_zero zero_lt_one hnex).ne'
   have hf_z:f0Rad ‖y‖ = 0:=by
    by_contra hne
    have hpos:0 < f0Rad ‖y‖:=lt_of_le_of_ne (hf0_nn ‖y‖ (norm_pos_iff.mpr hne0)) (Ne.symm hne)
    exact (rpow_pos_of_pos hpos _).ne' hu0_z
   simp [hf_z]
  exact hf0_ne hf0_zero
 have hfc_eq_self:∀ x:R3, fc x = sobolevInf*h_10 (fun y => (fc y)^((3:ℝ)/2)) x:=fun x => by
  change sobolevInf*h_10 u0 x = sobolevInf*h_10 (fun y => (fc y)^((3:ℝ)/2)) x
  congr 1;dsimp [h_10]
  refine integral_congr_ae ?_
  filter_upwards [hrad_eq_fc] with y hy
  dsimp only [u0];rw [hy]
 have hu0_bd:∀ᵐ y:R3 ∂volume, ‖u0 y‖ ≤ M^((3:ℝ)/2):=by
  filter_upwards [hrad_eq_fc] with y hy
  dsimp only [u0];rw [hy,norm_of_nonneg (rpow_nonneg (hfc_pos y).le _)]
  exact rpow_le_rpow (hfc_pos y).le (hfc_le_M y) (by norm_num)
 obtain ⟨C0,hC0_nn,hC0⟩:=besselConv_holder_half (rpow_nonneg hM_pos.le _) hu0_4.aestronglyMeasurable hu0_bd
 have hfc_hol:∀ x₁ x₂:R3, |fc x₁ - fc x₂| ≤ (sobolevInf*C0)*‖x₁ - x₂‖^((1:ℝ)/2):=fun x₁ x₂ => by
  dsimp [fc];rw [← mul_sub,abs_mul,abs_of_pos h_34,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC0 x₁ x₂) h_34.le
 have hfc_cont:Continuous fc:=by
  rw [Metric.continuous_iff]
  intro x ε hε
  let K:ℝ:=sobolevInf*C0+1
  have hK_pos:0 < K:=by dsimp [K];linarith [mul_nonneg h_34.le hC0_nn]
  refine ⟨(ε/K)^2,by positivity,fun y hy => ?_⟩
  rw [dist_eq]
  calc
   |fc y - fc x| ≤ (sobolevInf*C0)*‖y - x‖^((1:ℝ)/2):=hfc_hol y x
   _ ≤ K*‖y - x‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (rpow_nonneg (norm_nonneg _) _)
   _ < K*((ε/K)^2)^((1:ℝ)/2):=by
     refine mul_lt_mul_of_pos_left (rpow_lt_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hy) (by norm_num)) hK_pos
   _ = ε:=by
     rw [← rpow_natCast (ε/K) 2, ← rpow_mul (by positivity),
      show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num, rpow_one]
     field_simp [hK_pos.ne']
 have hfc_anti_lt:∀ x₁ x₂:R3, ‖x₁‖ < ‖x₂‖ → fc x₂ ≤ fc x₁:=fun x₁ x₂ hlt => by
  have hd_ne:x₂ - x₁ ≠ 0:=by intro h0;have:=sub_eq_zero.mp h0;subst this;linarith
  have hd_pos:0 < ‖x₂ - x₁‖:=norm_pos_iff.mpr hd_ne
  let u:R3:=‖x₂ - x₁‖⁻¹ • (x₂ - x₁)
  have hu:‖u‖ = 1:=by dsimp [u];rw [norm_smul,norm_of_nonneg (by positivity),inv_mul_cancel₀ hd_pos.ne']
  let c:ℝ:=(‖x₂‖^2 - ‖x₁‖^2)/(2*‖x₂ - x₁‖)
  have hc:0 < c:=by dsimp [c];refine div_pos ?_ (by positivity);nlinarith [norm_nonneg x₁,norm_nonneg x₂]
  have hx1_inner:inner ℝ x₁ u - c = -(‖x₂ - x₁‖/2):=by
   dsimp [u,c];rw [inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq]
   have hsq:‖x₂ - x₁‖^2 = ‖x₂‖^2 - 2*inner ℝ x₁ x₂+‖x₁‖^2:=by
    rw [norm_sub_sq_real,real_inner_comm]
   field_simp [hd_pos.ne'];linarith
  have hx1_Hpos:inner ℝ x₁ u < c:=by linarith
  have hrefl_x1:refl u c x₁ = x₂:=by
   dsimp [refl];rw [hx1_inner]
   have h1:2 * -(‖x₂ - x₁‖/2) = -‖x₂ - x₁‖:=by ring
   rw [h1,neg_smul,sub_neg_eq_add];dsimp [u]
   rw [smul_smul,mul_inv_cancel₀ hd_pos.ne',one_smul];abel
  let Hpos:Set R3 := { y:R3 | inner ℝ y u < c }
  let Hneg:Set R3 := { y:R3 | c < inner ℝ y u }
  have hHpos_m:MeasurableSet Hpos:=(isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hHneg_m:MeasurableSet Hneg:=(isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hdisj:Disjoint Hpos Hneg:=disjoint_left.mpr fun y h1 h2 => by
   change inner ℝ y u < c at h1;change c < inner ℝ y u at h2;linarith
  have hunion_ae:(Hpos ∪ Hneg:Set R3) =ᵐ[volume] univ:=by
   have hc':(Hpos ∪ Hneg)ᶜ = { y:R3 | inner ℝ y u = c }:=by
    ext y;simp only [Set.mem_compl_iff,mem_union,Set.mem_ofPred_eq,Hpos,Hneg]
    constructor
    · intro h;push Not at h;linarith
    · intro h;rintro (h1 | h2) <;> linarith
   rw [ae_eq_univ,hc'];exact h_39 hu c
  have hrefl_pre:refl u c ⁻¹' Hneg = Hpos:=by
   ext y;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Hpos,Hneg,h_68 hu c y]
   constructor <;> intro h <;> linarith
  have hsub_eq:h_10 u0 x₁ - h_10 u0 x₂ =
    ∫ y in Hpos, (h_4 1 (x₁ - y) - h_4 1 (x₁ - refl u c y))*(u0 y - u0 (refl u c y)):=by
   have hsub_i:Integrable (fun y:R3 => h_4 1 (x₁ - y)*u0 y - h_4 1 (x₂ - y)*u0 y) volume :=
    (hi_u0 x₁).sub (hi_u0 x₂)
   dsimp [h_10]
   rw [← integral_sub (hi_u0 x₁) (hi_u0 x₂), ← setIntegral_univ, setIntegral_congr_set hunion_ae.symm,
    setIntegral_union hdisj hHneg_m hsub_i.integrableOn hsub_i.integrableOn]
   have hfold:∫ y in Hneg, (h_4 1 (x₁ - y)*u0 y - h_4 1 (x₂ - y)*u0 y) =
     ∫ y in Hpos, (h_4 1 (x₁ - refl u c y)*u0 (refl u c y) - h_4 1 (x₂ - refl u c y)*u0 (refl u c y)):=by
    have htr:=(h_15 hu c).setIntegral_preimage_emb
     (h_31 hu c).measurableEmbedding
     (fun y => h_4 1 (x₁ - y)*u0 y - h_4 1 (x₂ - y)*u0 y) Hneg
    rw [hrefl_pre] at htr;exact htr.symm
   have hi_r:IntegrableOn (fun y => h_4 1 (x₁ - refl u c y)*u0 (refl u c y) -
     h_4 1 (x₂ - refl u c y)*u0 (refl u c y)) Hpos volume :=
    (((h_15 hu c).integrable_comp_emb (h_31 hu c).measurableEmbedding).mpr
     ((hi_u0 x₁).sub (hi_u0 x₂))).integrableOn
   rw [hfold,← integral_add hsub_i.integrableOn hi_r]
   refine setIntegral_congr_ae hHpos_m ?_
   have hnz1:∀ᵐ y:R3 ∂volume, x₁ - y ≠ 0:=by
    have:{ y:R3 | x₁ - y = 0 } = {x₁}:=by ext y;simp [sub_eq_zero,eq_comm]
    rw [ae_iff];simp [this]
   have hnz2:∀ᵐ y:R3 ∂volume, x₂ - y ≠ 0:=by
    have:{ y:R3 | x₂ - y = 0 } = {x₂}:=by ext y;simp [sub_eq_zero,eq_comm]
    rw [ae_iff];simp [this]
   filter_upwards [hnz1,hnz2] with y h1 h2 _
   have hK_eq1:h_4 1 (x₂ - y) = h_4 1 (x₁ - refl u c y):=by
    have hn:‖x₂ - y‖ = ‖x₁ - refl u c y‖:=by
     rw [← hrefl_x1];conv_lhs => rw [← h_55 hu c y,h_48 hu c x₁ (refl u c y)]
    have hne':x₁ - refl u c y ≠ 0:=fun h0 => h2 (norm_eq_zero.mp (by rw [hn,h0,norm_zero]))
    exact le_antisymm (h_47 zero_lt_one hne' h2 hn.ge)
     (h_47 zero_lt_one h2 hne' hn.le)
   have hK_eq2:h_4 1 (x₂ - refl u c y) = h_4 1 (x₁ - y):=by
    have hn:‖x₂ - refl u c y‖ = ‖x₁ - y‖:=by rw [← hrefl_x1,h_48 hu c x₁ y]
    have hne':x₂ - refl u c y ≠ 0:=fun h0 => h1 (norm_eq_zero.mp (by rw [← hn,h0,norm_zero]))
    exact le_antisymm (h_47 zero_lt_one h1 hne' hn.ge)
     (h_47 zero_lt_one hne' h1 hn.le)
   rw [hK_eq1,hK_eq2];ring
  have hnn_int:0 ≤ h_10 u0 x₁ - h_10 u0 x₂:=by
   rw [hsub_eq]
   refine integral_nonneg_of_ae ?_
   have hnz0:∀ᵐ y:R3 ∂volume, y ≠ 0:=by rw [ae_iff];simp
   have hnz1:∀ᵐ y:R3 ∂volume, x₁ - y ≠ 0:=by
    have:{ y:R3 | x₁ - y = 0 } = {x₁}:=by ext y;simp [sub_eq_zero,eq_comm]
    rw [ae_iff];simp [this]
   have hnz2:∀ᵐ y:R3 ∂volume, x₁ - refl u c y ≠ 0:=by
    have:{ y:R3 | x₁ - refl u c y = 0 } = {x₂}:=by
     ext y;simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,sub_eq_zero]
     constructor
     · intro h;rw [← hrefl_x1,h,h_55 hu c y]
     · intro h;rw [h,← hrefl_x1,h_55 hu c x₁]
    rw [ae_iff];simp [this]
   filter_upwards [ae_restrict_of_ae hnz0, ae_restrict_of_ae hnz1, ae_restrict_of_ae hnz2,
    ae_restrict_mem hHpos_m] with y hy0 hy1 hy2 hy_mem
   have hK_ge:h_4 1 (x₁ - refl u c y) ≤ h_4 1 (x₁ - y):=by
    refine h_47 zero_lt_one hy1 hy2 ?_
    have hd:=dist_refl_sq_sub hu c x₁ y
    have hpos_d:0 < 4*(c - inner ℝ x₁ u)*(c - inner ℝ y u) :=
     mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx1_Hpos)) (sub_pos.mpr hy_mem)
    nlinarith [norm_nonneg (x₁ - y),norm_nonneg (x₁ - refl u c y)]
   have hu_ge:u0 (refl u c y) ≤ u0 y:=by
    have hsq:=h_78 hu c y
    have hpos_d:0 < 4*c*(c - inner ℝ y u):=mul_pos (by positivity) (sub_pos.mpr hy_mem)
    have hnorm_lt:‖y‖ < ‖refl u c y‖:=by nlinarith [norm_nonneg y,norm_nonneg (refl u c y)]
    have hy_pos:0 < ‖y‖:=norm_pos_iff.mpr hy0
    have hry_pos:0 < ‖refl u c y‖:=lt_trans hy_pos hnorm_lt
    dsimp [u0]
    exact rpow_le_rpow (hf0_nn _ hry_pos) (hf0_anti hy_pos hry_pos hnorm_lt.le) (by norm_num)
   exact mul_nonneg (sub_nonneg.mpr hK_ge) (sub_nonneg.mpr hu_ge)
  dsimp [fc]
  nlinarith [h_34]
 have hfc_anti:∀ x₁ x₂:R3, ‖x₁‖ ≤ ‖x₂‖ → fc x₂ ≤ fc x₁:=fun x₁ x₂ hle => by
  rcases eq_or_lt_of_le hle with heq | hlt
  ·
   by_cases hx2:x₂ = 0
   · subst hx2;have hx1:x₁ = 0:=norm_eq_zero.mp (by simpa using heq);subst hx1;exact le_rfl
   ·
    have hx2_pos:0 < ‖x₂‖:=norm_pos_iff.mpr hx2
    have hseq:Tendsto (fun n:ℕ => fc ((1+((n:ℝ)+1)⁻¹) • x₂)) atTop (𝓝 (fc x₂)):=by
     have hs:Tendsto (fun n:ℕ => (1+((n:ℝ)+1)⁻¹) • x₂) atTop (𝓝 (((1:ℝ)+0) • x₂)) :=
      ((tendsto_const_nhds (x:=(1:ℝ))).add
       (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).smul_const x₂
     rw [add_zero,one_smul] at hs
     exact hfc_cont.continuousAt.tendsto.comp hs
    refine le_of_tendsto hseq (Eventually.of_forall fun n => hfc_anti_lt x₁ _ ?_)
    rw [norm_smul,norm_of_nonneg (by positivity),heq]
    have hinv:0 < ((n:ℝ)+1)⁻¹:=by positivity
    nlinarith
  · exact hfc_anti_lt x₁ x₂ hlt
 have hfc_rad:∀ x:R3, fc x = fcRad ‖x‖:=fun x => by
  have hn:‖‖x‖ • e0‖ = ‖x‖:=by rw [norm_smul,norm_of_nonneg (norm_nonneg _),norm_e0,mul_one]
  exact le_antisymm (hfc_anti _ _ hn.le) (hfc_anti _ _ hn.ge)
 refine ⟨fc, fcRad, f0, M, hM_pos, hf0_H, hf0_ne, hf0_52, hf0_E, hf0_fc_ae, hfc_rad,
  fun r _ => hfc_pos (r • e0),
  fun r₁ r₂ hr₁ hle => hfc_anti (r₁ • e0) (r₂ • e0) (by
   rw [norm_smul,norm_smul,norm_of_nonneg hr₁,norm_of_nonneg (hr₁.trans hle),norm_e0,mul_one,mul_one];exact hle),
  fun x => ⟨hfc_pos x,hfc_le_M x⟩,
  hfc_eq_self,
  ⟨sobolevInf*C0,mul_nonneg h_34.le hC0_nn,hfc_hol⟩⟩
private noncomputable def ei (i:Fin 3):R3:=EuclideanSpace.single i (1:ℝ)
private lemma r3_basis_decomp (w:R3):w = ∑ i:Fin 3, (EuclideanSpace.proj i w) • ei i:=by
 ext j;simp [ei,EuclideanSpace.proj,Pi.single_apply]
private lemma clm_eq_sum_proj (L:R3 →L[ℝ] ℝ) :
  L = ∑ i:Fin 3, (L (ei i)) • (EuclideanSpace.proj i:R3 →L[ℝ] ℝ):=by
 ext w
 simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul]
 conv_lhs => rw [r3_basis_decomp w,map_sum]
 refine Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
private lemma clm_norm_le_sum_ei (L:R3 →L[ℝ] ℝ) :
  ‖L‖ ≤ ∑ i:Fin 3, |L (ei i)| := by
 refine opNorm_le_bound _ (sum_nonneg fun _ _ => abs_nonneg _) fun w => ?_
 conv_lhs => rw [clm_eq_sum_proj L]
 simp only [FunLike.coe_sum,Finset.sum_apply,smul_apply,smul_eq_mul,norm_eq_abs,Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
 rw [abs_mul]
 have hi : |EuclideanSpace.proj i w| ≤ ‖w‖:=by
  change |w.ofLp i| ≤ ‖w‖
  rw [← norm_eq_abs]
  exact PiLp.norm_apply_le w i
 exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
private lemma norm_innerSL (v:R3):‖innerSL ℝ v‖ = ‖v‖:=by
 refine le_antisymm (opNorm_le_bound _ (norm_nonneg v) fun w => by
  rw [innerSL_apply_apply,norm_eq_abs];exact abs_real_inner_le_norm v w) ?_
 by_cases hv:v = 0
 · simp [hv]
 ·
  have h:=(innerSL ℝ v).le_opNorm v
  rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,norm_of_nonneg (sq_nonneg _),sq] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)
private def h_14:ℕ → Set R3 → (R3 → ℝ) → Prop
 | 0, U, f =>
   ContinuousOn f U ∧
   ∀ K ⊆ U, IsCompact K → ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ C*‖x - y‖^((1:ℝ)/2)
 | k+1, U, f =>
   DifferentiableOn ℝ f U ∧
   ∀ v:R3, h_14 k U (fun x => fderiv ℝ f x v)
private lemma localCHolder_mono {k:ℕ} {U V:Set R3} (hsub:V ⊆ U) {f:R3 → ℝ}
  (h:h_14 k U f):h_14 k V f:=by
 induction k generalizing f with
 | zero => exact ⟨h.1.mono hsub,fun K hKV hK => h.2 K (hKV.trans hsub) hK⟩
 | succ k ih => exact ⟨h.1.mono hsub,fun v => ih (h.2 v)⟩
private lemma h_38 {k:ℕ} {U:Set R3} (hU:IsOpen U) {f g:R3 → ℝ}
  (heq:∀ x ∈ U, f x = g x) (hf:h_14 k U f):h_14 k U g:=by
 induction k generalizing f g with
 | zero =>
  refine ⟨hf.1.congr (fun x hx => (heq x hx).symm),fun K hKU hK => ?_⟩
  obtain ⟨C,hC,hC_bd⟩:=hf.2 K hKU hK
  exact ⟨C,hC,fun x hx y hy => by rw [← heq x (hKU hx),← heq y (hKU hy)];exact hC_bd x hx y hy⟩
 | succ k ih =>
  refine ⟨hf.1.congr (fun x hx => (heq x hx).symm),fun v => ?_⟩
  refine ih (fun x hx => ?_) (hf.2 v)
  have hev:f =ᶠ[𝓝 x] g:=Filter.eventually_of_mem (hU.mem_nhds hx) heq
  rw [hev.fderiv_eq]
private lemma h_59 {U:Set R3} (hU:IsOpen U) {f:R3 → ℝ}
  (hd:DifferentiableOn ℝ f U) (hfc:∀ v:R3, ContinuousOn (fun x => fderiv ℝ f x v) U) :
  h_14 0 U f:=by
 refine ⟨hd.continuousOn,fun K hKU hK => ?_⟩
 by_cases hKne:K.Nonempty
 ·
  have hball:∀ x:R3, ∃ r > 0, x ∈ K → closedBall x (2*r) ⊆ U:=fun x => by
   by_cases hx:x ∈ K
   ·
    obtain ⟨ε,hε,hsub⟩:=Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨ε/4,by positivity,fun _ => (closedBall_subset_ball (by linarith)).trans hsub⟩
   · exact ⟨1,zero_lt_one,fun h => absurd h hx⟩
  choose r hr_pos hr_sub using hball
  have hcov:K ⊆ ⋃ x ∈ K, ball x (r x):=fun x hx =>
   mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (hr_pos x)⟩
  obtain ⟨Sset,hSK,hSfin,hScov⟩:=hK.elim_finite_subcover_image
   (fun x (_:x ∈ K) => isOpen_ball (x:=x) (ε:=r x)) hcov
  let S:Finset R3:=hSfin.toFinset
  have hS_mem:∀ {s:R3}, s ∈ S ↔ s ∈ Sset:=fun {s} => Set.Finite.mem_toFinset hSfin
  have hSne:S.Nonempty:=by
   obtain ⟨x0,hx0⟩:=hKne
   obtain ⟨s,hs,_⟩:=mem_iUnion₂.mp (hScov hx0)
   exact ⟨s,hS_mem.mpr hs⟩
  let U2:Set R3 := ⋃ s ∈ S, closedBall s (2*r s)
  have hU2_sub:U2 ⊆ U:=Set.iUnion₂_subset fun s hs => hr_sub s (hSK (hS_mem.mp hs))
  have hU2_cpt:IsCompact U2:=S.isCompact_biUnion fun s _ => isCompact_closedBall s _
  have hU2_ne:U2.Nonempty:=by
   obtain ⟨s,hs⟩:=hSne
   exact ⟨s, mem_iUnion₂.mpr ⟨s,hs,Metric.mem_closedBall_self (by linarith [hr_pos s])⟩⟩
  have hsum_cont:ContinuousOn (fun x => ∑ i:Fin 3, |fderiv ℝ f x (ei i)|) U2 :=
   continuousOn_finsetSum _ fun i _ => ((hfc (ei i)).mono hU2_sub).abs
  obtain ⟨xm,_,hxm⟩:=hU2_cpt.exists_isMaxOn hU2_ne hsum_cont
  let Mdf:ℝ:=max 0 (∑ i:Fin 3, |fderiv ℝ f xm (ei i)|)
  obtain ⟨xf,_,hxf⟩:=hK.exists_isMaxOn hKne (hd.continuousOn.mono hKU).abs
  let Mf:ℝ:=max 0 |f xf|
  let rmin:ℝ:=S.inf' hSne r
  have hrmin_pos:0 < rmin:=(Finset.lt_inf'_iff hSne).mpr fun s _ => hr_pos s
  let rmax:ℝ:=S.sup' hSne fun s => 2*r s
  have hrmax_pos:0 < rmax:=lt_of_lt_of_le (by linarith [hr_pos hSne.choose])
   (Finset.le_sup' (f:=fun s => 2*r s) hSne.choose_spec)
  let C:ℝ:=max (Mdf*(2*rmax)^((1:ℝ)/2)) (2*Mf/rmin^((1:ℝ)/2))
  have hC_nn:0 ≤ C:=le_max_of_le_left (mul_nonneg (le_max_left _ _) (rpow_nonneg (by positivity) _))
  refine ⟨C,hC_nn,fun x hx y hy => ?_⟩
  obtain ⟨s,hs_set,hxs⟩:=mem_iUnion₂.mp (hScov hx)
  have hs:s ∈ S:=hS_mem.mpr hs_set
  by_cases hys:y ∈ closedBall s (2*r s)
  ·
   have hxs2:x ∈ closedBall s (2*r s) :=
    ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos s]) hxs)
   have hlip:‖f y - f x‖ ≤ Mdf*‖y - x‖:=by
    refine (convex_closedBall s (2*r s)).norm_image_sub_le_of_norm_fderiv_le
     (fun z hz => (hd.differentiableAt (hU.mem_nhds (hr_sub s (hSK hs_set) hz))))
     (fun z hz => (clm_norm_le_sum_ei _).trans ((hxm (mem_iUnion₂.mpr ⟨s,hs,hz⟩)).trans (le_max_right _ _)))
     hxs2 hys
   rw [norm_eq_abs,abs_sub_comm,norm_sub_rev] at hlip
   have hdist_le:‖x - y‖ ≤ 2*rmax:=by
    have h1:dist x y ≤ dist x s+dist s y:=dist_triangle x s y
    rw [dist_eq_norm] at h1
    have h2:dist x s ≤ 2*r s:=mem_closedBall.mp hxs2
    have h3:dist s y ≤ 2*r s:=by rw [dist_comm];exact mem_closedBall.mp hys
    have h4:2*r s ≤ rmax:=Finset.le_sup' (f:=fun s => 2*r s) hs
    linarith
   have hpow:‖x - y‖ ≤ (2*rmax)^((1:ℝ)/2)*‖x - y‖^((1:ℝ)/2):=by
    by_cases h0:‖x - y‖ = 0
    · simp [h0]
    ·
     have hp:0 < ‖x - y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
     have h1:‖x - y‖ = ‖x - y‖^((1:ℝ)/2)*‖x - y‖^((1:ℝ)/2):=by
      rw [← rpow_add hp];norm_num
     conv_lhs => rw [h1]
     exact mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le hdist_le (by norm_num)) (rpow_nonneg hp.le _)
   calc
    |f x - f y| ≤ Mdf*‖x - y‖:=hlip
    _ ≤ Mdf*((2*rmax)^((1:ℝ)/2)*‖x - y‖^((1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hpow (le_max_left _ _)
    _ = (Mdf*(2*rmax)^((1:ℝ)/2))*‖x - y‖^((1:ℝ)/2):=by ring
    _ ≤ C*‖x - y‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (norm_nonneg _) _)
  ·
   have hdist_ge:rmin ≤ ‖x - y‖:=by
    have h1:2*r s < dist y s:=not_le.mp (by simpa [mem_closedBall] using hys)
    have h2:dist x s < r s:=mem_ball.mp hxs
    have h3:dist y s ≤ dist y x+dist x s:=dist_triangle y x s
    have h4:rmin ≤ r s:=Finset.inf'_le r hs
    rw [dist_comm y x,dist_eq_norm x y] at h3;linarith
   have hfx : |f x| ≤ Mf:=(hxf hx).trans (le_max_right _ _)
   have hfy : |f y| ≤ Mf:=(hxf hy).trans (le_max_right _ _)
   have hbd : |f x - f y| ≤ 2*Mf:=(abs_sub _ _).trans (by linarith)
   have hpow:rmin^((1:ℝ)/2) ≤ ‖x - y‖^((1:ℝ)/2):=rpow_le_rpow hrmin_pos.le hdist_ge (by norm_num)
   calc
    |f x - f y| ≤ 2*Mf:=hbd
    _ = (2*Mf/rmin^((1:ℝ)/2))*rmin^((1:ℝ)/2):=by
      field_simp [(rpow_pos_of_pos hrmin_pos _).ne']
    _ ≤ (2*Mf/rmin^((1:ℝ)/2))*‖x - y‖^((1:ℝ)/2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ C*‖x - y‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (norm_nonneg _) _)
 · refine ⟨0, le_rfl, fun x hx => absurd ⟨x,hx⟩ hKne⟩
private lemma h_73 {k:ℕ} {U:Set R3} (hU:IsOpen U) {f:R3 → ℝ}
  (h:h_14 (k+1) U f):h_14 k U f:=by
 induction k generalizing f with
 | zero => exact h_59 hU h.1 fun v => (h.2 v).1
 | succ k ih => exact ⟨h.1,fun v => ih (h.2 v)⟩
private lemma h_77 {k:ℕ} {U:Set R3} (hU:IsOpen U) {f g:R3 → ℝ}
  (hf:h_14 k U f) (hg:h_14 k U g):h_14 k U (fun x => f x+g x):=by
 induction k generalizing f g with
 | zero =>
  refine ⟨hf.1.add hg.1,fun K hKU hK => ?_⟩
  obtain ⟨C1,hC1,h1⟩:=hf.2 K hKU hK
  obtain ⟨C2,hC2,h2⟩:=hg.2 K hKU hK
  refine ⟨C1+C2,add_nonneg hC1 hC2,fun x hx y hy => ?_⟩
  have heq:(f x+g x) - (f y+g y) = (f x - f y)+(g x - g y):=by ring
  rw [heq];calc
   |(f x - f y)+(g x - g y)| ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
   _ ≤ C1*‖x - y‖^((1:ℝ)/2)+C2*‖x - y‖^((1:ℝ)/2):=add_le_add (h1 x hx y hy) (h2 x hx y hy)
   _ = (C1+C2)*‖x - y‖^((1:ℝ)/2):=by ring
 | succ k ih =>
  refine ⟨hf.1.add hg.1,fun v => ?_⟩
  refine h_38 hU (fun x hx => ?_) (ih (hf.2 v) (hg.2 v))
  have hdf:=hf.1.differentiableAt (hU.mem_nhds hx)
  have hdg:=hg.1.differentiableAt (hU.mem_nhds hx)
  change fderiv ℝ f x v+fderiv ℝ g x v = fderiv ℝ (f+g) x v
  rw [fderiv_add hdf hdg,add_apply]
private lemma h_53 {k:ℕ} {U:Set R3} (hU:IsOpen U) (c:ℝ) {f:R3 → ℝ}
  (hf:h_14 k U f):h_14 k U (fun x => c*f x):=by
 induction k generalizing f with
 | zero =>
  refine ⟨continuousOn_const.mul hf.1,fun K hKU hK => ?_⟩
  obtain ⟨C,hC,h1⟩:=hf.2 K hKU hK
  refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun x hx y hy => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (h1 x hx y hy) (abs_nonneg _)
 | succ k ih =>
  refine ⟨(differentiableOn_const c).mul hf.1,fun v => ?_⟩
  refine h_38 hU (fun x hx => ?_) (ih (hf.2 v))
  have hdf:=hf.1.differentiableAt (hU.mem_nhds hx)
  have h1:=hdf.hasFDerivAt.const_mul c
  rw [h1.fderiv,smul_apply,smul_eq_mul]
private lemma localCHolder_mul {k:ℕ} {U:Set R3} (hU:IsOpen U) {f g:R3 → ℝ}
  (hf:h_14 k U f) (hg:h_14 k U g):h_14 k U (fun x => f x*g x):=by
 induction k generalizing f g with
 | zero =>
  refine ⟨hf.1.mul hg.1,fun K hKU hK => ?_⟩
  by_cases hKne:K.Nonempty
  ·
   obtain ⟨C1,hC1,h1⟩:=hf.2 K hKU hK
   obtain ⟨C2,hC2,h2⟩:=hg.2 K hKU hK
   obtain ⟨xf,_,hxf⟩:=hK.exists_isMaxOn hKne (hf.1.mono hKU).abs
   obtain ⟨xg,_,hxg⟩:=hK.exists_isMaxOn hKne (hg.1.mono hKU).abs
   let Mf:ℝ:=max 0 |f xf|
   let Mg:ℝ:=max 0 |g xg|
   refine ⟨Mf*C2+Mg*C1, add_nonneg (mul_nonneg (le_max_left _ _) hC2) (mul_nonneg (le_max_left _ _) hC1),
    fun x hx y hy => ?_⟩
   have heq:f x*g x - f y*g y = f x*(g x - g y)+(f x - f y)*g y:=by ring
   rw [heq];calc
    |f x*(g x - g y)+(f x - f y)*g y|
     ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      rw [← abs_mul,← abs_mul];exact abs_add_le _ _
    _ ≤ Mf*(C2*‖x - y‖^((1:ℝ)/2))+(C1*‖x - y‖^((1:ℝ)/2))*Mg :=
      add_le_add (mul_le_mul ((hxf hx).trans (le_max_right _ _)) (h2 x hx y hy) (abs_nonneg _) (le_max_left _ _))
       (mul_le_mul (h1 x hx y hy) ((hxg hy).trans (le_max_right _ _)) (abs_nonneg _) (mul_nonneg hC1 (rpow_nonneg (norm_nonneg _) _)))
    _ = (Mf*C2+Mg*C1)*‖x - y‖^((1:ℝ)/2):=by ring
  · exact ⟨0, le_rfl, fun x hx => absurd ⟨x,hx⟩ hKne⟩
 | succ k ih =>
  refine ⟨hf.1.mul hg.1,fun v => ?_⟩
  have hf0:=h_73 hU hf
  have hg0:=h_73 hU hg
  refine h_38 hU (fun x hx => ?_)
   (h_77 hU (ih hf0 (hg.2 v)) (ih (hf.2 v) hg0))
  have hdf:=hf.1.differentiableAt (hU.mem_nhds hx)
  have hdg:=hg.1.differentiableAt (hU.mem_nhds hx)
  have h1:=hdf.hasFDerivAt.mul hdg.hasFDerivAt
  change f x*fderiv ℝ g x v+fderiv ℝ f x v*g x = fderiv ℝ (f*g) x v
  rw [h1.fderiv,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul];ring
private lemma localCHolder_comp_pos {k:ℕ} {U:Set R3} (hU:IsOpen U) {f:R3 → ℝ}
  (hf:h_14 k U f) (hpos:∀ x ∈ U, 0 < f x)
  {h:ℝ → ℝ} (hh:ContDiffOn ℝ (⊤:ℕ∞) h (Ioi 0)) :
  h_14 k U (fun x => h (f x)):=by
 induction k generalizing h with
 | zero =>
  refine ⟨hh.continuousOn.comp hf.1 (fun x hx => hpos x hx),fun K hKU hK => ?_⟩
  by_cases hKne:K.Nonempty
  ·
   obtain ⟨C,hC,h1⟩:=hf.2 K hKU hK
   obtain ⟨xmin,hxminK,hxmin⟩:=hK.exists_isMinOn hKne (hf.1.mono hKU)
   obtain ⟨xmax,hxmaxK,hxmax⟩:=hK.exists_isMaxOn hKne (hf.1.mono hKU)
   let a:ℝ:=f xmin
   let b:ℝ:=f xmax
   have ha_pos:0 < a:=hpos xmin (hKU hxminK)
   have hab:a ≤ b:=hxmin hxmaxK
   have hsubI:Icc a b ⊆ Ioi 0:=fun t ht => lt_of_lt_of_le ha_pos ht.1
   have hdh_cont:ContinuousOn (deriv h) (Icc a b) :=
    ((hh.deriv_of_isOpen (m:=0) isOpen_Ioi (by simp)).continuousOn).mono hsubI
   obtain ⟨td,_,htd⟩:=isCompact_Icc.exists_isMaxOn ⟨a,le_rfl,hab⟩ hdh_cont.abs
   let L:ℝ:=max 0 |deriv h td|
   refine ⟨L*C,mul_nonneg (le_max_left _ _) hC,fun x hx y hy => ?_⟩
   have hfx:f x ∈ Icc a b:=⟨hxmin hx,hxmax hx⟩
   have hfy:f y ∈ Icc a b:=⟨hxmin hy,hxmax hy⟩
   have hlip:‖h (f y) - h (f x)‖ ≤ L*‖f y - f x‖:=by
    refine (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
     (fun t ht => ((hh.differentiableOn (by simp) t (hsubI ht)).differentiableAt (Ioi_mem_nhds (hsubI ht))))
     (fun t ht => by rw [norm_eq_abs];exact (htd ht).trans (le_max_right _ _))
     hfx hfy
   rw [norm_eq_abs,norm_eq_abs,abs_sub_comm,abs_sub_comm (f y)] at hlip
   exact hlip.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (h1 x hx y hy) (le_max_left _ _))
  · exact ⟨0, le_rfl, fun x hx => absurd ⟨x,hx⟩ hKne⟩
 | succ k ih =>
  have hd:DifferentiableOn ℝ (fun x => h (f x)) U:=fun x hx =>
   (((hh.differentiableOn (by simp) (f x) (hpos x hx)).differentiableAt (Ioi_mem_nhds (hpos x hx))).comp x
    (hf.1.differentiableAt (hU.mem_nhds hx))).differentiableWithinAt
  refine ⟨hd,fun v => ?_⟩
  have hf0:=h_73 hU hf
  have hdh:ContDiffOn ℝ (⊤:ℕ∞) (deriv h) (Ioi 0) :=
   hh.deriv_of_isOpen (m:=(⊤:ℕ∞)) isOpen_Ioi (by norm_cast)
  refine h_38 hU (fun x hx => ?_) (localCHolder_mul hU (ih hf0 hdh) (hf.2 v))
  have hdhx:HasDerivAt h (deriv h (f x)) (f x) :=
   ((hh.differentiableOn (by simp) (f x) (hpos x hx)).differentiableAt (Ioi_mem_nhds (hpos x hx))).hasDerivAt
  have hdfx:=(hf.1.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hcomp:=hdhx.comp_hasFDerivAt x hdfx
  change deriv h (f x)*fderiv ℝ f x v = fderiv ℝ (h ∘ f) x v
  rw [hcomp.fderiv,smul_apply,smul_eq_mul]
private lemma localCHolder_of_contDiff {k:ℕ} {f:R3 → ℝ} (hf:ContDiff ℝ (⊤:ℕ∞) f) :
  h_14 k univ f:=by
 induction k generalizing f with
 | zero =>
  exact h_59 isOpen_univ (hf.differentiable (by simp)).differentiableOn
   fun v => ((hf.fderiv_right (m:=0) (by simp)).continuous.clm_apply continuous_const).continuousOn
 | succ k ih =>
  refine ⟨(hf.differentiable (by simp)).differentiableOn,fun v => ?_⟩
  exact ih ((hf.fderiv_right (m:=(⊤:ℕ∞)) (by norm_cast)).clm_apply contDiff_const)
private lemma localCHolder_univ_of_forall_ball {k:ℕ} {f:R3 → ℝ}
  (h:∀ x₀:R3, h_14 k (ball x₀ 1) f):h_14 k univ f:=by
 induction k generalizing f with
 | zero =>
  have hcont:Continuous f:=continuous_iff_continuousAt.mpr fun x =>
   ((h x).1.continuousAt (ball_mem_nhds x zero_lt_one))
  refine ⟨hcont.continuousOn,fun K _ hK => ?_⟩
  by_cases hKne:K.Nonempty
  ·
   have hcov:K ⊆ ⋃ x ∈ K, ball x (1/2):=fun x hx =>
    mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (by norm_num)⟩
   obtain ⟨Sset,_,hSfin,hScov⟩:=hK.elim_finite_subcover_image
    (fun x (_:x ∈ K) => isOpen_ball (x:=x) (ε:=(1:ℝ)/2)) hcov
   let S:Finset R3:=hSfin.toFinset
   have hCs:∀ s:R3, ∃ C ≥ 0, ∀ x ∈ closedBall s (3/4), ∀ y ∈ closedBall s (3/4),
     |f x - f y| ≤ C*‖x - y‖^((1:ℝ)/2):=fun s =>
    (h s).2 (closedBall s (3/4)) (closedBall_subset_ball (by norm_num)) (isCompact_closedBall s _)
   choose Cs hCs_nn hCs_bd using hCs
   obtain ⟨xf,_,hxf⟩:=hK.exists_isMaxOn hKne hcont.abs.continuousOn
   let Mf:ℝ:=max 0 |f xf|
   let C:ℝ:=max (S.sum Cs) (4*Mf)
   refine ⟨C,le_max_of_le_left (sum_nonneg fun s _ => hCs_nn s),fun x hx y hy => ?_⟩
   by_cases hclose:‖x - y‖ < 1/4
   ·
    obtain ⟨s,hs_set,hxs⟩:=mem_iUnion₂.mp (hScov hx)
    have hs:s ∈ S:=(Set.Finite.mem_toFinset hSfin).mpr hs_set
    have hxs3:x ∈ closedBall s (3/4):=ball_subset_closedBall (ball_subset_ball (by norm_num) hxs)
    have hys3:y ∈ closedBall s (3/4):=by
     rw [mem_closedBall]
     have h1:dist y s ≤ dist y x+dist x s:=dist_triangle y x s
     rw [dist_comm y x,dist_eq_norm x y] at h1
     linarith [mem_ball.mp hxs]
    exact (hCs_bd s x hxs3 y hys3).trans (mul_le_mul_of_nonneg_right
     ((single_le_sum (fun t _ => hCs_nn t) hs).trans (le_max_left _ _)) (rpow_nonneg (norm_nonneg _) _))
   ·
    push Not at hclose
    have hpow:(1:ℝ)/2 ≤ ‖x - y‖^((1:ℝ)/2):=by
     have h4:((1:ℝ)/4)^((1:ℝ)/2) = (1:ℝ)/2:=by
      rw [← sqrt_eq_rpow,show (1:ℝ)/4 = ((1:ℝ)/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
     conv_lhs => rw [← h4]
     exact rpow_le_rpow (by norm_num) hclose (by norm_num)
    have hfx : |f x| ≤ Mf:=(hxf hx).trans (le_max_right _ _)
    have hfy : |f y| ≤ Mf:=(hxf hy).trans (le_max_right _ _)
    have hbd : |f x - f y| ≤ 2*Mf:=(abs_sub _ _).trans (by linarith)
    have h1:2*Mf ≤ (4*Mf)*‖x - y‖^((1:ℝ)/2):=by nlinarith [le_max_left (0:ℝ) |f xf|]
    exact (hbd.trans h1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (norm_nonneg _) _))
  · exact ⟨0, le_rfl, fun x hx => absurd ⟨x,hx⟩ hKne⟩
 | succ k ih =>
  refine ⟨fun x _ => ((h x).1.differentiableAt (ball_mem_nhds x zero_lt_one)).differentiableWithinAt,
   fun v => ih fun x₀ => (h x₀).2 v⟩
private lemma h_67 {k:ℕ} {f:R3 → ℝ} (h:h_14 k univ f) :
  ContDiff ℝ k f:=by
 induction k generalizing f with
 | zero => exact contDiff_zero.mpr (continuousOn_univ.mp h.1)
 | succ k ih =>
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
  refine ⟨differentiableOn_univ.mp h.1,fun hc => by simp at hc,?_⟩
  have hsum:fderiv ℝ f = fun x => ∑ i:Fin 3, (fderiv ℝ f x (ei i)) • (EuclideanSpace.proj i:R3 →L[ℝ] ℝ):=by
   ext x w;exact congrArg (fun L:R3 →L[ℝ] ℝ => L w) (clm_eq_sum_proj (fderiv ℝ f x))
  rw [hsum]
  exact ContDiff.sum fun i _ => (ih (h.2 (ei i))).smul contDiff_const
private lemma h_71 {t p:ℝ} (ht:0 < t) (hp0:0 ≤ p) (hp2:p ≤ 2) :
  Integrable (fun z:R3 => ‖z‖^p*heatK t z) volume ∧
  ∫ z:R3, ‖z‖^p*heatK t z ≤ (1+8*(2:ℝ)^((3:ℝ)/2))*t^(p/2):=by
 have hdom:∀ z:R3, ‖z‖^p*heatK t z ≤
   t^(p/2)*heatK t z+(8*(2:ℝ)^((3:ℝ)/2)*t^(p/2))*heatK (2*t) z:=fun z => by
  let s:ℝ:=‖z‖/sqrt t
  have hs_nn:0 ≤ s:=by dsimp [s];positivity
  have hs_le:s^p ≤ 1+s^2:=by
   by_cases h1:s ≤ 1
   ·
    by_cases h0:s = 0
    ·
     rcases eq_or_lt_of_le hp0 with rfl | hp'
     · simp [h0]
     · simp [h0,zero_rpow hp'.ne']
    ·
     have hsp:0 < s:=lt_of_le_of_ne hs_nn (Ne.symm h0)
     exact (rpow_le_one hsp.le h1 hp0).trans (le_add_of_nonneg_right (sq_nonneg s))
   ·
    push Not at h1
    have h2:s^p ≤ s^(2:ℝ):=rpow_le_rpow_of_exponent_le h1.le hp2
    rw [rpow_two] at h2;linarith
  have hzp:‖z‖^p ≤ t^(p/2)+t^(p/2 - 1)*‖z‖^2:=by
   have hst:0 < sqrt t:=Real.sqrt_pos.mpr ht
   have heq1:‖z‖^p = t^(p/2)*s^p:=by
    dsimp [s];rw [div_rpow (norm_nonneg z) hst.le,sqrt_eq_rpow,← rpow_mul ht.le]
    have hne:t^(p/2) ≠ 0:=(rpow_pos_of_pos ht _).ne'
    rw [show (1:ℝ)/2*p = p/2 by ring];field_simp [hne]
   have heq2:t^(p/2)*s^2 = t^(p/2 - 1)*‖z‖^2:=by
    dsimp [s];rw [div_pow, sq_sqrt ht.le, show p/2 - 1 = p/2+(-1:ℝ) by ring,
     rpow_add ht, rpow_neg_one];ring
   calc
    ‖z‖^p = t^(p/2)*s^p:=heq1
    _ ≤ t^(p/2)*(1+s^2):=mul_le_mul_of_nonneg_left hs_le (rpow_nonneg ht.le _)
    _ = t^(p/2)+t^(p/2 - 1)*‖z‖^2:=by rw [mul_add,mul_one,heq2]
  calc
   ‖z‖^p*heatK t z ≤ (t^(p/2)+t^(p/2 - 1)*‖z‖^2)*heatK t z :=
    mul_le_mul_of_nonneg_right hzp (h_2 ht z)
   _ = t^(p/2)*heatK t z+t^(p/2 - 1)*(heatK t z*‖z‖^2):=by ring
   _ ≤ t^(p/2)*heatK t z+t^(p/2 - 1)*((8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) z) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_50 ht z) (rpow_nonneg ht.le _))
   _ = t^(p/2)*heatK t z+(8*(2:ℝ)^((3:ℝ)/2)*t^(p/2))*heatK (2*t) z:=by
    have ht1:t^(p/2 - 1)*t = t^(p/2):=by
     conv_lhs => rhs;rw [← rpow_one t]
     rw [← rpow_add ht];congr 1;ring
    calc
     t^(p/2)*heatK t z+t^(p/2 - 1)*(8*(2:ℝ)^((3:ℝ)/2)*t*heatK (2*t) z)
      = t^(p/2)*heatK t z+(8*(2:ℝ)^((3:ℝ)/2)*(t^(p/2 - 1)*t))*heatK (2*t) z:=by ring
     _ = _:=by rw [ht1]
 have hi:Integrable (fun z:R3 => ‖z‖^p*heatK t z) volume :=
  (((h_5 ht).const_mul (t^(p/2))).add
   ((h_5 (t:=2*t) (by positivity)).const_mul (8*(2:ℝ)^((3:ℝ)/2)*t^(p/2)))).mono'
   (((continuous_rpow_const hp0).comp continuous_norm).mul h_6).aestronglyMeasurable
   (ae_of_all _ fun z => by rw [norm_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg z) _) (h_2 ht z))];exact hdom z)
 refine ⟨hi,?_⟩
 calc
  ∫ z:R3, ‖z‖^p*heatK t z
   ≤ ∫ z:R3, (t^(p/2)*heatK t z+(8*(2:ℝ)^((3:ℝ)/2)*t^(p/2))*heatK (2*t) z) :=
    integral_mono hi (((h_5 ht).const_mul _).add ((h_5 (t:=2*t) (by positivity)).const_mul _)) hdom
  _ = t^(p/2)*(∫ z:R3, heatK t z)+(8*(2:ℝ)^((3:ℝ)/2)*t^(p/2))*(∫ z:R3, heatK (2*t) z):=by
    rw [integral_add ((h_5 ht).const_mul _) ((h_5 (t:=2*t) (by positivity)).const_mul _),
     integral_const_mul, integral_const_mul]
  _ = (1+8*(2:ℝ)^((3:ℝ)/2))*t^(p/2):=by
    rw [h_29 ht,h_29 (t:=2*t) (by positivity)];ring
private lemma heatK_rpow_moments {t:ℝ} (ht:0 < t) :
  (Integrable (fun z:R3 => ‖z‖^((1:ℝ)/2)*heatK t z) volume ∧
   ∫ z:R3, ‖z‖^((1:ℝ)/2)*heatK t z ≤ (1+8*(2:ℝ)^((3:ℝ)/2))*t^((1:ℝ)/4)) ∧
  (Integrable (fun z:R3 => ‖z‖^((3:ℝ)/2)*heatK t z) volume ∧
   ∫ z:R3, ‖z‖^((3:ℝ)/2)*heatK t z ≤ (1+8*(2:ℝ)^((3:ℝ)/2))*t^((3:ℝ)/4)) ∧
  (Integrable (fun z:R3 => ‖z‖^((5:ℝ)/2)*heatK t z) volume ∧
   ∫ z:R3, ‖z‖^((5:ℝ)/2)*heatK t z ≤ (8*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*t^((5:ℝ)/4)):=by
 have h12:=h_71 ht (p:=1/2) (by norm_num) (by norm_num)
 have h32:=h_71 ht (p:=3/2) (by norm_num) (by norm_num)
 have h12_2t:=h_71 (t:=2*t) (by positivity) (p:=1/2) (by norm_num) (by norm_num)
 have h52_dom:∀ z:R3, ‖z‖^((5:ℝ)/2)*heatK t z ≤
   (8*(2:ℝ)^((3:ℝ)/2)*t)*(‖z‖^((1:ℝ)/2)*heatK (2*t) z):=fun z => by
  have hsplit:‖z‖^((5:ℝ)/2) = ‖z‖^((1:ℝ)/2)*‖z‖^2:=by
   rw [← rpow_natCast ‖z‖ 2,← rpow_add_of_nonneg (norm_nonneg z) (by norm_num) (by norm_num)]
   congr 1;norm_num
  rw [hsplit,mul_assoc,mul_comm (‖z‖^2)]
  calc
   ‖z‖^((1:ℝ)/2)*(heatK t z*‖z‖^2)
    ≤ ‖z‖^((1:ℝ)/2)*((8*(2:ℝ)^((3:ℝ)/2)*t)*heatK (2*t) z) :=
     mul_le_mul_of_nonneg_left (h_50 ht z) (rpow_nonneg (norm_nonneg z) _)
   _ = (8*(2:ℝ)^((3:ℝ)/2)*t)*(‖z‖^((1:ℝ)/2)*heatK (2*t) z):=by ring
 have hi52:Integrable (fun z:R3 => ‖z‖^((5:ℝ)/2)*heatK t z) volume :=
  (h12_2t.1.const_mul _).mono'
   (((continuous_rpow_const (by norm_num)).comp continuous_norm).mul h_6).aestronglyMeasurable
   (ae_of_all _ fun z => by rw [norm_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg z) _) (h_2 ht z))];exact h52_dom z)
 have h52_le:∫ z:R3, ‖z‖^((5:ℝ)/2)*heatK t z ≤
   (8*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*t^((5:ℝ)/4):=by
  calc
   ∫ z:R3, ‖z‖^((5:ℝ)/2)*heatK t z
    ≤ ∫ z:R3, (8*(2:ℝ)^((3:ℝ)/2)*t)*(‖z‖^((1:ℝ)/2)*heatK (2*t) z) :=
     integral_mono hi52 (h12_2t.1.const_mul _) h52_dom
   _ = (8*(2:ℝ)^((3:ℝ)/2)*t)*∫ z:R3, ‖z‖^((1:ℝ)/2)*heatK (2*t) z:=integral_const_mul _ _
   _ ≤ (8*(2:ℝ)^((3:ℝ)/2)*t)*((1+8*(2:ℝ)^((3:ℝ)/2))*(2*t)^(((1:ℝ)/2)/2)) :=
     mul_le_mul_of_nonneg_left h12_2t.2 (by positivity)
   _ = (8*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*t^((5:ℝ)/4):=by
     rw [show ((1:ℝ)/2)/2 = 1/4 by norm_num,mul_rpow (by norm_num) ht.le]
     have h2p:(2:ℝ)^((3:ℝ)/2)*(2:ℝ)^((1:ℝ)/4) = (2:ℝ)^((7:ℝ)/4):=by
      rw [← rpow_add (by norm_num:(0:ℝ) < 2)];norm_num
     have htp:t*t^((1:ℝ)/4) = t^((5:ℝ)/4):=by
      conv_lhs => lhs;rw [← rpow_one t]
      rw [← rpow_add ht];norm_num
     calc
      8*(2:ℝ)^((3:ℝ)/2)*t*((1+8*(2:ℝ)^((3:ℝ)/2))*((2:ℝ)^((1:ℝ)/4)*t^((1:ℝ)/4)))
       = 8*((2:ℝ)^((3:ℝ)/2)*(2:ℝ)^((1:ℝ)/4))*(1+8*(2:ℝ)^((3:ℝ)/2))*(t*t^((1:ℝ)/4)):=by ring
      _ = _:=by rw [h2p,htp]
 exact ⟨⟨h12.1,by convert h12.2 using 2;norm_num⟩, ⟨h32.1,by convert h32.2 using 2;norm_num⟩, ⟨hi52,h52_le⟩⟩
private lemma hasFDerivAt_norm_sq_R3 (z:R3) :
  HasFDerivAt (fun x:R3 => ‖x‖^2) ((2:ℝ) • innerSL ℝ z) z:=by
 have h1:=(hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
 have hfun:(fun x:R3 => inner ℝ (id x) (id x)) = fun x => ‖x‖^2:=by
  ext x;exact real_inner_self_eq_norm_sq x
 rw [hfun] at h1
 refine h1.congr_fderiv ?_
 ext v;simp [innerSL_apply_apply,real_inner_comm];ring
private lemma hasFDerivAt_heatK {t:ℝ} (ht:0 < t) (z:R3) :
  HasFDerivAt (heatK t) ((-(heatK t z/(2*t))) • innerSL ℝ z) z:=by
 have hd_arg:HasFDerivAt (fun x:R3 => -‖x‖^2/(4*t)) ((-(1/(2*t))) • innerSL ℝ z) z:=by
  have h1:HasFDerivAt (fun x:R3 => -‖x‖^2/(4*t)) _ z :=
   (((hasFDerivAt_norm_sq_R3 z).neg).mul_const ((4*t)⁻¹)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => by dsimp only [Pi.neg_apply];rw [div_eq_mul_inv])
  refine h1.congr_fderiv ?_
  ext v;simp only [smul_apply,neg_apply,smul_eq_mul,innerSL_apply_apply]
  field_simp [ht.ne'];ring
 refine ((hd_arg.exp).const_mul ((4*Real.pi*t)^(-(3:ℝ)/2))).congr_fderiv ?_
 ext v;simp only [smul_apply,smul_eq_mul,innerSL_apply_apply];dsimp [heatK];ring
private lemma heatK_ball_dom {t:ℝ} (ht:0 < t) (x₀:R3) {x y:R3} (hx:x ∈ ball x₀ 1) :
  heatK t (x - y) ≤ (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y):=by
 dsimp [heatK]
 have h4pi:(4*Real.pi*t)^(-(3:ℝ)/2) = (2:ℝ)^((3:ℝ)/2)*(4*Real.pi*(2*t))^(-(3:ℝ)/2):=by
  have hmul:4*Real.pi*(2*t) = 2*(4*Real.pi*t):=by ring
  conv_rhs => rhs;rw [hmul,mul_rpow (by norm_num) (by positivity)]
  rw [← mul_assoc,← rpow_add (by norm_num:(0:ℝ) < 2)];norm_num
 have hdist:‖x₀ - y‖^2 ≤ 2*‖x - y‖^2+2:=by
  have h1:‖x₀ - y‖ ≤ ‖x - y‖+‖x₀ - x‖:=by
   have heq:(x - y)+(x₀ - x) = x₀ - y:=by abel
   simpa [heq] using norm_add_le (x - y) (x₀ - x)
  have h2:‖x₀ - x‖ ≤ 1:=by
   rw [norm_sub_rev];exact le_of_lt (by simpa [mem_ball,dist_eq_norm] using hx)
  nlinarith [sq_nonneg (‖x - y‖ - 1),norm_nonneg (x₀ - y),norm_nonneg (x - y)]
 have hexp:exp (-‖x - y‖^2/(4*t)) ≤ exp (1/(2*t))*exp (-‖x₀ - y‖^2/(4*(2*t))):=by
  rw [← exp_add];refine exp_le_exp.mpr ?_
  have hdiv:(2*‖x - y‖^2+2 - ‖x₀ - y‖^2)/(8*t) ≥ 0:=div_nonneg (by linarith) (by positivity)
  have heq:1/(2*t) + -‖x₀ - y‖^2/(4*(2*t)) - -‖x - y‖^2/(4*t) =
    (2*‖x - y‖^2+4 - ‖x₀ - y‖^2)/(8*t):=by field_simp [ht.ne'];ring
  linarith [div_nonneg (by linarith:0 ≤ 2*‖x - y‖^2+4 - ‖x₀ - y‖^2) (by positivity:0 ≤ 8*t)]
 rw [h4pi]
 calc
  (2:ℝ)^((3:ℝ)/2)*(4*Real.pi*(2*t))^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(4*t))
   ≤ (2:ℝ)^((3:ℝ)/2)*(4*Real.pi*(2*t))^(-(3:ℝ)/2) *
     (exp (1/(2*t))*exp (-‖x₀ - y‖^2/(4*(2*t)))) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  _ = _:=by ring
private lemma h_57 {w:R3 → ℝ} {M L:ℝ} (hM:0 ≤ M) (hL:0 ≤ L)
  (hw_c:Continuous w) (hw_bd:∀ y:R3, |w y| ≤ M)
  (hw_hol:∀ x y:R3, |w y - w x| ≤ L*‖y - x‖^((1:ℝ)/2))
  {t:ℝ} (ht:0 < t) :
  let g:=fun x:R3 => ∫ y:R3, heatK t (x - y)*w y
  let L1:R3 → R3 →L[ℝ] ℝ:=fun x =>
   ∫ y:R3, ((-(heatK t (x - y)*w y/(2*t))) • innerSL ℝ (x - y))
  (∀ x:R3, HasFDerivAt g (L1 x) x) ∧
  (∀ x e:R3, |L1 x e| ≤ ((1+8*(2:ℝ)^((3:ℝ)/2))/2)*L*‖e‖*t^(-(1:ℝ)/4)) ∧
  (∀ x₁ x₂ e:R3, |L1 x₁ e - L1 x₂ e| ≤
   (3*(1+8*(2:ℝ)^((3:ℝ)/2))*(1+(2:ℝ)^((7:ℝ)/4)))*L*‖e‖*t^(-(3:ℝ)/4)*‖x₁ - x₂‖):=by
 have hdiff_gen:∀ (φ:R3 → ℝ) (Mφ:ℝ), 0 ≤ Mφ → Continuous φ → (∀ y:R3, |φ y| ≤ Mφ) →
   (∀ x:R3,
    Integrable (fun y:R3 => (-(heatK t (x - y)*φ y/(2*t))) • innerSL ℝ (x - y)) volume ∧
    HasFDerivAt (fun z:R3 => ∫ y:R3, heatK t (z - y)*φ y)
     (∫ y:R3, (-(heatK t (x - y)*φ y/(2*t))) • innerSL ℝ (x - y)) x) ∧
   (∀ (x e:R3),
    let F2:R3 → R3 → R3 →L[ℝ] ℝ:=fun z y =>
     ((-(heatK t (z - y)*φ y/(2*t))) • innerSL ℝ e) +
     ((inner ℝ (z - y) e*heatK t (z - y)*φ y/(4*t^2)) • innerSL ℝ (z - y))
    Integrable (F2 x) volume ∧
    HasFDerivAt (fun z:R3 => ∫ y:R3, (-(inner ℝ (z - y) e)/(2*t))*heatK t (z - y)*φ y)
     (∫ y:R3, F2 x y) x):=fun φ Mφ hMφ hφc hφb => by
  have hpoly_int:∀ (x₀:R3) (k:ℕ), k ≤ 2 →
    Integrable (fun y:R3 => (‖x₀ - y‖+1)^k*heatK (2*t) (x₀ - y)) volume:=fun x₀ k hk => by
   have hdom:∀ z:R3, (‖z‖+1)^k*heatK (2*t) z ≤
     4*heatK (2*t) z+4*(8*(2:ℝ)^((3:ℝ)/2)*(2*t))*heatK (2*(2*t)) z:=fun z => by
    have h1:(‖z‖+1)^k ≤ 4+4*‖z‖^2:=by
     interval_cases k <;> nlinarith [sq_nonneg (‖z‖ - 1),norm_nonneg z]
    calc
     (‖z‖+1)^k*heatK (2*t) z ≤ (4+4*‖z‖^2)*heatK (2*t) z :=
      mul_le_mul_of_nonneg_right h1 (h_2 (by positivity) z)
     _ = 4*heatK (2*t) z+4*(heatK (2*t) z*‖z‖^2):=by ring
     _ ≤ 4*heatK (2*t) z+4*((8*(2:ℝ)^((3:ℝ)/2)*(2*t))*heatK (2*(2*t)) z) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_50 (by positivity) z) (by norm_num))
     _ = _:=by ring
   have hi_z:Integrable (fun z:R3 => (‖z‖+1)^k*heatK (2*t) z) volume :=
    (((h_5 (t:=2*t) (by positivity)).const_mul 4).add
     ((h_5 (t:=2*(2*t)) (by positivity)).const_mul
      (4*(8*(2:ℝ)^((3:ℝ)/2)*(2*t))))).mono'
     (((continuous_norm.add continuous_const).pow k).mul h_6).aestronglyMeasurable
     (ae_of_all _ fun z => by
      rw [norm_of_nonneg (mul_nonneg (by positivity) (h_2 (t:=2*t) (by positivity) z))]
      exact hdom z)
   exact hi_z.comp_sub_left x₀
  constructor
  ·
   intro x₀
   let C1:ℝ:=(2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ/(2*t)
   have hc1:Continuous (fun y:R3 => (-(heatK t (x₀ - y)*φ y/(2*t))) • innerSL ℝ (x₀ - y)) :=
    (((h_6.comp (continuous_const.sub continuous_id) |>.mul hφc).div_const _).neg).smul
     ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
   have hbd1:∀ y x:R3, x ∈ ball x₀ 1 →
     ‖(-(heatK t (x - y)*φ y/(2*t))) • innerSL ℝ (x - y)‖ ≤
      C1*((‖x₀ - y‖+1)^1*heatK (2*t) (x₀ - y)):=fun y x hx => by
    rw [norm_smul, norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity:0 < 2*t),
     abs_mul, abs_of_nonneg (h_2 ht _), norm_innerSL]
    have hxy:‖x - y‖ ≤ ‖x₀ - y‖+1:=by
     have h1:‖x - y‖ ≤ ‖x₀ - y‖+‖x - x₀‖:=by
      have heq:(x₀ - y)+(x - x₀) = x - y:=by abel
      simpa [heq] using norm_add_le (x₀ - y) (x - x₀)
     have h2:‖x - x₀‖ ≤ 1:=le_of_lt (by simpa [mem_ball,dist_eq_norm] using hx)
     linarith
    have hK:=heatK_ball_dom ht x₀ hx (y:=y)
    have hK2:0 ≤ heatK (2*t) (x₀ - y):=h_2 (t:=2*t) (by positivity) _
    calc
     heatK t (x - y) * |φ y| / (2*t)*‖x - y‖
      ≤ ((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y))*Mφ/(2*t)*(‖x₀ - y‖+1) :=
       mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hK (hφb y) (abs_nonneg _) (by positivity)) (by positivity))
        hxy (norm_nonneg _) (by positivity)
     _ = C1*((‖x₀ - y‖+1)^1*heatK (2*t) (x₀ - y)):=by dsimp [C1];ring
   refine ⟨((hpoly_int x₀ 1 (by norm_num)).const_mul C1).mono' hc1.aestronglyMeasurable
     (ae_of_all _ fun y => hbd1 y x₀ (mem_ball_self zero_lt_one)), ?_⟩
   refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z y => heatK t (z - y)*φ y)
    (F':=fun z y => (-(heatK t (z - y)*φ y/(2*t))) • innerSL ℝ (z - y))
    (s:=ball x₀ 1) (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (h_6.comp (continuous_const.sub continuous_id) |>.mul hφc).aestronglyMeasurable)
    (((h_5 ht).comp_sub_left x₀).const_mul Mφ |>.mono'
     ((h_6.comp (continuous_const.sub continuous_id) |>.mul hφc).aestronglyMeasurable)
     (ae_of_all _ fun y => by
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (h_2 ht _)]
      exact (mul_le_mul_of_nonneg_left (hφb y) (h_2 ht _)).trans (le_of_eq (mul_comm _ _))))
    hc1.aestronglyMeasurable
    (ae_of_all _ hbd1)
    ((hpoly_int x₀ 1 (by norm_num)).const_mul C1)
    (ae_of_all _ fun y x _ => by
     have hd1:=(hasFDerivAt_heatK ht (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
     refine (hd1.mul_const (φ y)).congr_fderiv ?_
     ext v;simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply];ring)
  ·
   intro x₀ e
   let F2:R3 → R3 → R3 →L[ℝ] ℝ:=fun z y =>
    ((-(heatK t (z - y)*φ y/(2*t))) • innerSL ℝ e) +
    ((inner ℝ (z - y) e*heatK t (z - y)*φ y/(4*t^2)) • innerSL ℝ (z - y))
   let C2:ℝ:=(2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(2*t)+1/(4*t^2))
   have hhi0:Integrable (fun y:R3 => (-(inner ℝ (x₀ - y) e)/(2*t))*heatK t (x₀ - y)*φ y) volume:=by
    have hdom_y:∀ y:R3, ‖(-(inner ℝ (x₀ - y) e)/(2*t))*heatK t (x₀ - y)*φ y‖ ≤
      (Mφ*‖e‖/(2*t))*((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t)))*((‖x₀ - y‖+1)^1*heatK (2*t) (x₀ - y)):=fun y => by
     rw [norm_eq_abs, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity:0 < 2*t),
      abs_of_nonneg (h_2 ht _)]
     have hK:=heatK_ball_dom ht x₀ (mem_ball_self zero_lt_one) (y:=y)
     have hnn1:0 ≤ (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y) :=
      mul_nonneg (by positivity) (h_2 (t:=2*t) (by positivity) _)
     calc
      |inner ℝ (x₀ - y) e| / (2*t)*heatK t (x₀ - y) * |φ y|
       ≤ (‖x₀ - y‖*‖e‖/(2*t))*((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y))*Mφ :=
        mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)) hK (h_2 ht _) (by positivity))
         (hφb y) (abs_nonneg _) (by positivity)
      _ ≤ ((‖x₀ - y‖+1)*‖e‖/(2*t))*((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y))*Mφ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
         (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)) (by positivity)) hnn1) hMφ
      _ = _:=by ring
    exact ((hpoly_int x₀ 1 (by norm_num)).const_mul _).mono'
     ((((((continuous_const.sub continuous_id).inner continuous_const).neg.div_const _).mul
      (h_6.comp (continuous_const.sub continuous_id))).mul hφc).aestronglyMeasurable)
     (ae_of_all _ hdom_y)
   have hc2:Continuous (F2 x₀) :=
    ((((h_6.comp (continuous_const.sub continuous_id) |>.mul hφc).div_const _).neg).smul continuous_const).add
     ((((((continuous_const.sub continuous_id).inner continuous_const).mul
      (h_6.comp (continuous_const.sub continuous_id))).mul hφc).div_const _).smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)))
   have hbd2:∀ y x:R3, x ∈ ball x₀ 1 → ‖F2 x y‖ ≤
     C2*((‖x₀ - y‖+1)^0*heatK (2*t) (x₀ - y)+(‖x₀ - y‖+1)^2*heatK (2*t) (x₀ - y)):=fun y x hx => by
    have hxy:‖x - y‖ ≤ ‖x₀ - y‖+1:=by
     have h1:‖x - y‖ ≤ ‖x₀ - y‖+‖x - x₀‖:=by
      have heq:(x₀ - y)+(x - x₀) = x - y:=by abel
      simpa [heq] using norm_add_le (x₀ - y) (x - x₀)
     linarith [le_of_lt (by simpa [mem_ball,dist_eq_norm] using hx:‖x - x₀‖ < 1)]
    have hK:=heatK_ball_dom ht x₀ hx (y:=y)
    have hK2:0 ≤ heatK (2*t) (x₀ - y):=h_2 (t:=2*t) (by positivity) _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_neg, abs_div, abs_div,
     abs_of_pos (by positivity:0 < 2*t), abs_of_pos (by positivity:0 < 4*t^2),
     abs_mul, abs_mul, abs_mul, abs_of_nonneg (h_2 ht _), norm_innerSL, norm_innerSL]
    have h1:heatK t (x - y) * |φ y| / (2*t)*‖e‖ ≤
      (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(2*t)) *
       ((‖x₀ - y‖+1)^0*heatK (2*t) (x₀ - y)):=by
     have:=mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul hK (hφb y) (abs_nonneg _) (by positivity)) (by positivity:0 ≤ 2*t))
      (norm_nonneg e)
     linarith [show (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y)*Mφ/(2*t)*‖e‖ =
      (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(2*t))*((‖x₀ - y‖+1)^0*heatK (2*t) (x₀ - y)) by ring]
    have h2 : |inner ℝ (x - y) e| * heatK t (x - y) * |φ y| / (4*t^2)*‖x - y‖ ≤
      (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(4*t^2)) *
       ((‖x₀ - y‖+1)^2*heatK (2*t) (x₀ - y)):=by
     have hsq:‖x - y‖*‖x - y‖ ≤ (‖x₀ - y‖+1)^2:=by rw [sq];exact mul_le_mul hxy hxy (norm_nonneg _) (by positivity)
     have hnn_k:0 ≤ (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(4*t^2))*heatK (2*t) (x₀ - y) :=
      mul_nonneg (by positivity) hK2
     calc
      |inner ℝ (x - y) e| * heatK t (x - y) * |φ y| / (4*t^2)*‖x - y‖
       ≤ (‖x - y‖*‖e‖)*((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*heatK (2*t) (x₀ - y))*Mφ/(4*t^2)*‖x - y‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
         (mul_le_mul (mul_le_mul (abs_real_inner_le_norm _ _) hK (h_2 ht _) (by positivity))
          (hφb y) (abs_nonneg _) (by positivity)) (by positivity)) (norm_nonneg _)
      _ = ((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(4*t^2))*heatK (2*t) (x₀ - y))*(‖x - y‖*‖x - y‖):=by ring
      _ ≤ ((2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖*(1/(4*t^2))*heatK (2*t) (x₀ - y))*(‖x₀ - y‖+1)^2 :=
        mul_le_mul_of_nonneg_left hsq hnn_k
      _ = _:=by ring
    calc
     _ ≤ _:=add_le_add h1 h2
     _ ≤ C2*((‖x₀ - y‖+1)^0*heatK (2*t) (x₀ - y)+(‖x₀ - y‖+1)^2*heatK (2*t) (x₀ - y)):=by
       dsimp [C2]
       have hP:0 ≤ (2:ℝ)^((3:ℝ)/2)*exp (1/(2*t))*Mφ*‖e‖:=by positivity
       have hK0:0 ≤ (‖x₀ - y‖+1)^0*heatK (2*t) (x₀ - y):=mul_nonneg (by positivity) hK2
       have hK2':0 ≤ (‖x₀ - y‖+1)^2*heatK (2*t) (x₀ - y):=mul_nonneg (by positivity) hK2
       nlinarith [mul_nonneg hP (mul_nonneg (show 0 ≤ 1/(2*t) by positivity) hK2'),
        mul_nonneg hP (mul_nonneg (show 0 ≤ 1/(4*t^2) by positivity) hK0)]
   refine ⟨(((hpoly_int x₀ 0 (by norm_num)).add (hpoly_int x₀ 2 le_rfl)).const_mul C2).mono' hc2.aestronglyMeasurable
     (ae_of_all _ fun y => hbd2 y x₀ (mem_ball_self zero_lt_one)), ?_⟩
   refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z y => (-(inner ℝ (z - y) e)/(2*t))*heatK t (z - y)*φ y)
    (F':=F2) (s:=ball x₀ 1) (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun z =>
     ((((((continuous_const.sub continuous_id).inner continuous_const).neg.div_const _).mul
      (h_6.comp (continuous_const.sub continuous_id))).mul hφc).aestronglyMeasurable))
    hhi0
    hc2.aestronglyMeasurable
    (ae_of_all _ hbd2)
    (((hpoly_int x₀ 0 (by norm_num)).add (hpoly_int x₀ 2 le_rfl)).const_mul C2)
    (ae_of_all _ fun y x _ => by
     have hd_in:HasFDerivAt (fun z:R3 => -(inner ℝ (z - y) e)/(2*t)) ((-(1/(2*t))) • innerSL ℝ e) x:=by
      have h1:HasFDerivAt (fun z:R3 => -(inner ℝ (z - y) e)/(2*t)) _ x :=
       (((innerSL ℝ e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).neg.mul_const ((2*t)⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by dsimp only [Function.comp_def,Pi.neg_apply,id];rw [innerSL_apply_apply,real_inner_comm,div_eq_mul_inv])
      refine h1.congr_fderiv ?_
      ext v;simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
       ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply];ring
     have hd_hk:=(hasFDerivAt_heatK ht (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
     refine ((hd_in.mul hd_hk).mul_const (φ y)).congr_fderiv ?_
     ext v;dsimp [F2]
     simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply];ring)
 have hw_d:=hdiff_gen w M hM hw_c hw_bd
 have h1_d:=hdiff_gen (fun _ => (1:ℝ)) 1 zero_le_one continuous_const (fun _ => by norm_num)
 have hL1_zero:∀ x e:R3, ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y) = 0:=fun x e => by
  have hconst:(fun z:R3 => ∫ y:R3, heatK t (z - y)*(1:ℝ)) = fun _ => (1:ℝ):=by
   ext z;simp only [mul_one]
   rw [(h_3 z).integral_comp (MeasurableEquiv.subLeft z).measurableEmbedding (heatK t),
    h_29 ht]
  have hd:=(h1_d.1 x).2
  rw [hconst] at hd
  have h0:=hd.unique (hasFDerivAt_const (1:ℝ) x)
  have h1:=congrArg (fun L:R3 →L[ℝ] ℝ => L e) h0
  rw [integral_apply (h1_d.1 x).1 e,zero_apply] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,mul_one];ring
 have hL2_zero:∀ x e e':R3,
   ∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
    (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e') = 0:=fun x e e' => by
  have hconst:(fun z:R3 => ∫ y:R3, (-(inner ℝ (z - y) e)/(2*t))*heatK t (z - y)*(1:ℝ)) = fun _ => (0:ℝ):=by
   ext z;simp only [mul_one];exact hL1_zero z e
  have hd:=(h1_d.2 x e).2
  rw [hconst] at hd
  have h0:=hd.unique (hasFDerivAt_const (0:ℝ) x)
  have h1:=congrArg (fun L:R3 →L[ℝ] ℝ => L e') h0
  rw [integral_apply (h1_d.2 x e).1 e',zero_apply] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,mul_one]
 have hmom:=heatK_rpow_moments ht
 refine ⟨fun x => (hw_d.1 x).2,?_,?_⟩
 ·
  intro x e
  rw [integral_apply (hw_d.1 x).1 e]
  have heq1:(∫ y:R3, (-(heatK t (x - y)*w y/(2*t)) • innerSL ℝ (x - y)) e) =
    ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*(w y - w x):=by
   have hi1:Integrable (fun y:R3 => (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w y) volume:=by
    refine ((hw_d.1 x).1.apply_continuousLinearMap e).congr (ae_of_all _ fun y => ?_)
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply];ring
   have hi2:Integrable (fun y:R3 => (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w x) volume:=by
    refine (((h1_d.1 x).1.apply_continuousLinearMap e).mul_const (w x)).congr (ae_of_all _ fun y => ?_)
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,mul_one];ring
   have hsub0:∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w x = 0:=by
    rw [integral_mul_const,hL1_zero x e,zero_mul]
   calc
    ∫ y:R3, (-(heatK t (x - y)*w y/(2*t)) • innerSL ℝ (x - y)) e
     = ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w y :=
      integral_congr_ae (ae_of_all _ fun y => by
       simp only [smul_apply,smul_eq_mul,innerSL_apply_apply];ring)
    _ = (∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w y) -
      (∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w x):=by rw [hsub0,sub_zero]
    _ = ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*(w y - w x):=by
      rw [← integral_sub hi1 hi2];exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [heq1]
  have hdom_i:Integrable (fun y:R3 => (L*‖e‖/(2*t))*(‖x - y‖^((3:ℝ)/2)*heatK t (x - y))) volume :=
   (hmom.2.1.1.comp_sub_left x).const_mul _
  have hpt1:∀ y:R3, ‖(-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*(w y - w x)‖ ≤
    (L*‖e‖/(2*t))*(‖x - y‖^((3:ℝ)/2)*heatK t (x - y)):=fun y => by
   rw [norm_eq_abs, abs_mul, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity:0 < 2*t), abs_of_nonneg (h_2 ht _)]
   have h32:‖x - y‖*‖x - y‖^((1:ℝ)/2) = ‖x - y‖^((3:ℝ)/2):=by
    conv_lhs => lhs;rw [← rpow_one ‖x - y‖]
    rw [← rpow_add_of_nonneg (norm_nonneg _) zero_le_one (by norm_num)];norm_num
   have hh:=hw_hol x y;rw [norm_sub_rev] at hh
   calc
    |inner ℝ (x - y) e| / (2*t)*heatK t (x - y) * |w y - w x|
     ≤ (‖x - y‖*‖e‖/(2*t))*heatK t (x - y)*(L*‖x - y‖^((1:ℝ)/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity))
       (h_2 ht _)) hh (abs_nonneg _) (mul_nonneg (by positivity) (h_2 ht _))
    _ = (L*‖e‖/(2*t))*((‖x - y‖*‖x - y‖^((1:ℝ)/2))*heatK t (x - y)):=by ring
    _ = _:=by rw [h32]
  refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  have hi_lhs:Integrable (fun y:R3 => ‖(-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*(w y - w x)‖) volume :=
   hdom_i.mono'
    ((((((continuous_const.sub continuous_id).inner continuous_const).neg.div_const _).mul
     (h_6.comp (continuous_const.sub continuous_id))).mul (hw_c.sub continuous_const)).norm.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_norm];exact hpt1 y)
  calc
   ∫ y:R3, ‖(-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*(w y - w x)‖
    ≤ ∫ y:R3, (L*‖e‖/(2*t))*(‖x - y‖^((3:ℝ)/2)*heatK t (x - y)) :=
     integral_mono hi_lhs hdom_i hpt1
   _ = (L*‖e‖/(2*t))*∫ z:R3, ‖z‖^((3:ℝ)/2)*heatK t z:=by
     rw [integral_const_mul, (h_3 x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖z‖^((3:ℝ)/2)*heatK t z)]
   _ ≤ (L*‖e‖/(2*t))*((1+8*(2:ℝ)^((3:ℝ)/2))*t^((3:ℝ)/4)) :=
     mul_le_mul_of_nonneg_left hmom.2.1.2 (by positivity)
   _ = ((1+8*(2:ℝ)^((3:ℝ)/2))/2)*L*‖e‖*t^(-(1:ℝ)/4):=by
     have htq:t^((3:ℝ)/4)/t = t^(-(1:ℝ)/4):=by
      rw [div_eq_mul_inv,← rpow_neg_one t,← rpow_add ht];norm_num
     calc
      L*‖e‖/(2*t)*((1+8*(2:ℝ)^((3:ℝ)/2))*t^((3:ℝ)/4))
       = ((1+8*(2:ℝ)^((3:ℝ)/2))/2)*L*‖e‖*(t^((3:ℝ)/4)/t):=by ring
      _ = _:=by rw [htq]
 ·
  intro x₁ x₂ e
  have hL1_eq:(fun x:R3 => (∫ y:R3, (-(heatK t (x - y)*w y/(2*t))) • innerSL ℝ (x - y)) e) =
    fun x => ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w y:=by
   ext x;rw [integral_apply (hw_d.1 x).1 e]
   refine integral_congr_ae (ae_of_all _ fun y => by
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply];ring)
  rw [show (∫ y:R3, (-(heatK t (x₁ - y)*w y/(2*t))) • innerSL ℝ (x₁ - y)) e =
    ∫ y:R3, (-(inner ℝ (x₁ - y) e)/(2*t))*heatK t (x₁ - y)*w y from congrFun hL1_eq x₁,
   show (∫ y:R3, (-(heatK t (x₂ - y)*w y/(2*t))) • innerSL ℝ (x₂ - y)) e =
    ∫ y:R3, (-(inner ℝ (x₂ - y) e)/(2*t))*heatK t (x₂ - y)*w y from congrFun hL1_eq x₂]
  let φ1:R3 → ℝ:=fun x => ∫ y:R3, (-(inner ℝ (x - y) e)/(2*t))*heatK t (x - y)*w y
  let C_lip:ℝ:=(3*(1+8*(2:ℝ)^((3:ℝ)/2))*(1+(2:ℝ)^((7:ℝ)/4)))*L*‖e‖*t^(-(3:ℝ)/4)
  have hC_nn:0 ≤ C_lip:=by dsimp [C_lip];positivity
  have hfd_bd:∀ x:R3, ‖fderiv ℝ φ1 x‖ ≤ C_lip:=fun x => by
   rw [(hw_d.2 x e).2.fderiv]
   refine opNorm_le_bound _ hC_nn fun e' => ?_
   rw [integral_apply (hw_d.2 x e).1 e',norm_eq_abs]
   have hsub_eq:(∫ y:R3, ((-(heatK t (x - y)*w y/(2*t))) • innerSL ℝ e +
      (inner ℝ (x - y) e*heatK t (x - y)*w y/(4*t^2)) • innerSL ℝ (x - y)) e') =
     ∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*(w y - w x):=by
    have hi1:Integrable (fun y:R3 => (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w y) volume:=by
     refine ((hw_d.2 x e).1.apply_continuousLinearMap e').congr (ae_of_all _ fun y => ?_)
     simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply];ring
    have hi2:Integrable (fun y:R3 => (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w x) volume:=by
     refine (((h1_d.2 x e).1.apply_continuousLinearMap e').mul_const (w x)).congr (ae_of_all _ fun y => ?_)
     simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,mul_one]
    have hsub0:∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w x = 0:=by
     rw [integral_mul_const,hL2_zero x e e',zero_mul]
    calc
     _ = ∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
       (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w y :=
      integral_congr_ae (ae_of_all _ fun y => by
       simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply];ring)
     _ = (∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
       (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w y) -
       (∫ y:R3, (-(heatK t (x - y)/(2*t))*inner ℝ e e' +
       (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*w x):=by rw [hsub0,sub_zero]
     _ = _:=by rw [← integral_sub hi1 hi2];exact integral_congr_ae (ae_of_all _ fun y => by ring)
   rw [hsub_eq]
   have hdom_2:Integrable (fun y:R3 =>
     (L*‖e‖*‖e'‖/(2*t))*(‖x - y‖^((1:ℝ)/2)*heatK t (x - y)) +
     (L*‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^((5:ℝ)/2)*heatK t (x - y))) volume :=
    ((hmom.1.1.comp_sub_left x).const_mul _).add ((hmom.2.2.1.comp_sub_left x).const_mul _)
   have hpt2:∀ y:R3,
     ‖(-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*(w y - w x)‖ ≤
     (L*‖e‖*‖e'‖/(2*t))*(‖x - y‖^((1:ℝ)/2)*heatK t (x - y)) +
     (L*‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^((5:ℝ)/2)*heatK t (x - y)):=fun y => by
    rw [norm_eq_abs,abs_mul]
    have hh:=hw_hol x y;rw [norm_sub_rev] at hh
    have htri : |-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e'| ≤
      (‖e‖*‖e'‖/(2*t))*heatK t (x - y)+(‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^2*heatK t (x - y)):=by
     refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
     ·
      rw [abs_mul,abs_neg,abs_div,abs_of_nonneg (h_2 ht _),abs_of_pos (by positivity:0 < 2*t)]
      calc
       heatK t (x - y)/(2*t) * |inner ℝ e e'| ≤ heatK t (x - y)/(2*t)*(‖e‖*‖e'‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm e e') (div_nonneg (h_2 ht _) (by positivity))
       _ = _:=by ring
     ·
      rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (h_2 ht _),abs_of_pos (by positivity:0 < 4*t^2)]
      have h1:=mul_le_mul (abs_real_inner_le_norm (x - y) e) (abs_real_inner_le_norm (x - y) e') (abs_nonneg _) (by positivity)
      calc
       |inner ℝ (x - y) e| * heatK t (x - y)/(4*t^2) * |inner ℝ (x - y) e'|
        = (heatK t (x - y)/(4*t^2))*(|inner ℝ (x - y) e| * |inner ℝ (x - y) e'|):=by ring
       _ ≤ (heatK t (x - y)/(4*t^2))*((‖x - y‖*‖e‖)*(‖x - y‖*‖e'‖)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (h_2 ht _) (by positivity))
       _ = _:=by ring
    have h52:‖x - y‖^2*‖x - y‖^((1:ℝ)/2) = ‖x - y‖^((5:ℝ)/2):=by
     rw [← rpow_natCast ‖x - y‖ 2,← rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
     congr 1;norm_num
    have htri_nn:0 ≤ (‖e‖*‖e'‖/(2*t))*heatK t (x - y)+(‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^2*heatK t (x - y)) :=
     add_nonneg (mul_nonneg (by positivity) (h_2 ht _))
      (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (h_2 ht _)))
    calc
     _ ≤ ((‖e‖*‖e'‖/(2*t))*heatK t (x - y)+(‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^2*heatK t (x - y))) *
       (L*‖x - y‖^((1:ℝ)/2)) :=
      mul_le_mul htri hh (abs_nonneg _) htri_nn
     _ = (L*‖e‖*‖e'‖/(2*t))*(‖x - y‖^((1:ℝ)/2)*heatK t (x - y)) +
       (L*‖e‖*‖e'‖/(4*t^2))*((‖x - y‖^2*‖x - y‖^((1:ℝ)/2))*heatK t (x - y)):=by ring
     _ = _:=by rw [h52]
   have hi_lhs:Integrable (fun y:R3 =>
     ‖(-(heatK t (x - y)/(2*t))*inner ℝ e e' +
      (inner ℝ (x - y) e*heatK t (x - y)/(4*t^2))*inner ℝ (x - y) e')*(w y - w x)‖) volume:=by
    refine hdom_2.mono' ?_ (ae_of_all _ fun y => by rw [norm_norm];exact hpt2 y)
    exact (((((h_6.comp (continuous_const.sub continuous_id) |>.div_const _).neg.mul continuous_const).add
     (((((continuous_const.sub continuous_id).inner continuous_const).mul
      (h_6.comp (continuous_const.sub continuous_id))).div_const _).mul
      ((continuous_const.sub continuous_id).inner continuous_const))).mul (hw_c.sub continuous_const)).norm.aestronglyMeasurable)
   refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
   calc
    _ ≤ ∫ y:R3, ((L*‖e‖*‖e'‖/(2*t))*(‖x - y‖^((1:ℝ)/2)*heatK t (x - y)) +
      (L*‖e‖*‖e'‖/(4*t^2))*(‖x - y‖^((5:ℝ)/2)*heatK t (x - y))) :=
     integral_mono hi_lhs hdom_2 hpt2
    _ = (L*‖e‖*‖e'‖/(2*t))*(∫ z:R3, ‖z‖^((1:ℝ)/2)*heatK t z) +
      (L*‖e‖*‖e'‖/(4*t^2))*(∫ z:R3, ‖z‖^((5:ℝ)/2)*heatK t z):=by
     rw [integral_add ((hmom.1.1.comp_sub_left x).const_mul _) ((hmom.2.2.1.comp_sub_left x).const_mul _),
      integral_const_mul, integral_const_mul,
      (h_3 x).integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖z‖^((1:ℝ)/2)*heatK t z),
      (h_3 x).integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun z => ‖z‖^((5:ℝ)/2)*heatK t z)]
    _ ≤ (L*‖e‖*‖e'‖/(2*t))*((1+8*(2:ℝ)^((3:ℝ)/2))*t^((1:ℝ)/4)) +
      (L*‖e‖*‖e'‖/(4*t^2))*((8*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*t^((5:ℝ)/4)) :=
     add_le_add (mul_le_mul_of_nonneg_left hmom.1.2 (by positivity)) (mul_le_mul_of_nonneg_left hmom.2.2.2 (by positivity))
    _ ≤ C_lip*‖e'‖:=by
     have ht1:t^((1:ℝ)/4)/t = t^(-(3:ℝ)/4):=by
      rw [div_eq_mul_inv,← rpow_neg_one t,← rpow_add ht];norm_num
     have ht2:t^((5:ℝ)/4)/t^2 = t^(-(3:ℝ)/4):=by
      rw [div_eq_mul_inv,← rpow_natCast t 2,← rpow_neg ht.le,← rpow_add ht];norm_num
     have heq1:(L*‖e‖*‖e'‖/(2*t))*((1+8*(2:ℝ)^((3:ℝ)/2))*t^((1:ℝ)/4)) =
       ((1/2)*(1+8*(2:ℝ)^((3:ℝ)/2)))*L*‖e‖*t^(-(3:ℝ)/4)*‖e'‖:=by
      rw [← ht1];ring
     have heq2:(L*‖e‖*‖e'‖/(4*t^2))*((8*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*t^((5:ℝ)/4)) =
       (2*(2:ℝ)^((7:ℝ)/4)*(1+8*(2:ℝ)^((3:ℝ)/2)))*L*‖e‖*t^(-(3:ℝ)/4)*‖e'‖:=by
      rw [← ht2];ring
     rw [heq1,heq2];dsimp [C_lip]
     nlinarith [show 0 ≤ (1+8*(2:ℝ)^((3:ℝ)/2))*L*‖e‖*t^(-(3:ℝ)/4)*‖e'‖ by positivity,
      show (0:ℝ) ≤ (2:ℝ)^((7:ℝ)/4) by positivity]
  have hlip:=convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := φ1)
   (fun x _ => (hw_d.2 x e).2.differentiableAt) (fun x _ => hfd_bd x) (Set.mem_univ x₂) (Set.mem_univ x₁)
  simpa [norm_eq_abs,φ1] using hlip
private lemma besselConv_localCHolder_one_global {w:R3 → ℝ} {M L:ℝ} (hM:0 ≤ M) (hL:0 ≤ L)
  (hw_c:Continuous w) (hw_bd:∀ y:R3, |w y| ≤ M)
  (hw_hol:∀ x y:R3, |w y - w x| ≤ L*‖y - x‖^((1:ℝ)/2)) :
  h_14 1 univ (h_10 w):=by
 let g:ℝ → R3 → ℝ:=fun t x => ∫ y:R3, heatK t (x - y)*w y
 let L1:ℝ → R3 → R3 →L[ℝ] ℝ:=fun t x =>
  ∫ y:R3, ((-(heatK t (x - y)*w y/(2*t))) • innerSL ℝ (x - y))
 let A1:ℝ:=(1+8*(2:ℝ)^((3:ℝ)/2))/2
 let A2:ℝ:=3*(1+8*(2:ℝ)^((3:ℝ)/2))*(1+(2:ℝ)^((7:ℝ)/4))
 have hbc_eq:∀ x:R3, h_10 w x =
   (Gamma ((1:ℝ)/2))⁻¹*∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t)*g t x:=fun x => by
  have hprod_int:Integrable (fun p:ℝ × R3 => p.1^((1:ℝ)/2 - 1)*exp (-p.1)*heatK p.1 (x - p.2)*w p.2)
    ((volume.restrict (Ioi (0:ℝ))).prod volume):=by
   have hm_p:Measurable (fun p:ℝ × R3 => p.1^((1:ℝ)/2 - 1)*exp (-p.1)*heatK p.1 (x - p.2)*w p.2) :=
    (((measurable_fst.pow_const _).mul (measurable_exp.comp measurable_fst.neg)).mul
     (h_40.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd)))).mul
     (hw_c.measurable.comp measurable_snd)
   refine ⟨hm_p.aestronglyMeasurable,?_⟩
   rw [HasFiniteIntegral,lintegral_prod _ hm_p.enorm.aemeasurable]
   have hle:∫⁻ t in Ioi (0:ℝ), ∫⁻ y:R3,
      ‖t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y)*w y‖ₑ ≤
     ofReal (M*∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t)):=by
    calc
     _ ≤ ∫⁻ t in Ioi (0:ℝ), ofReal (M*(t^((1:ℝ)/2 - 1)*exp (-t))):=by
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht => ?_)
      have ht0:0 < t:=ht
      have h1:∀ y:R3, ‖t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y)*w y‖ₑ ≤
        ofReal (M*(t^((1:ℝ)/2 - 1)*exp (-t)))*ofReal (heatK t (x - y)):=fun y => by
       rw [← ofReal_norm, norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _),
        abs_of_nonneg (h_2 ht0 _), ← ofReal_mul (by positivity)]
       refine ofReal_le_ofReal ?_
       calc
        t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y) * |w y|
         ≤ t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y)*M :=
          mul_le_mul_of_nonneg_left (hw_bd y)
           (mul_nonneg (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le) (h_2 ht0 _))
        _ = M*(t^((1:ℝ)/2 - 1)*exp (-t))*heatK t (x - y):=by ring
      refine (lintegral_mono h1).trans (le_of_eq ?_)
      have hm_k:Measurable (fun y:R3 => ofReal (heatK t (x - y))) :=
       ENNReal.measurable_ofReal.comp (h_6.comp (continuous_const.sub continuous_id)).measurable
      rw [lintegral_const_mul _ hm_k,
       (h_3 x).lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding
        (fun z => ofReal (heatK t z)),
       ← ofReal_integral_eq_lintegral_ofReal (h_5 ht0) (ae_of_all _ fun _ => h_2 ht0 _),
       h_29 ht0, ofReal_one, mul_one]
     _ = ofReal (M*∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t)):=by
      rw [← ofReal_integral_eq_lintegral_ofReal ((h_13 (by norm_num)).const_mul M)
       (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg hM (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)),
       integral_const_mul]
   exact hle.trans_lt ofReal_lt_top
  dsimp [h_10,g]
  have hL_eq:(∫ y:R3, h_4 1 (x - y)*w y) =
    (Gamma ((1:ℝ)/2))⁻¹*∫ y:R3, ∫ t in Ioi (0:ℝ),
     t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y)*w y:=by
   rw [← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun y => ?_)
   dsimp [h_4];rw [mul_assoc,← integral_mul_const]
  have hswap:=integral_integral_swap (f:=fun t y => t^((1:ℝ)/2 - 1)*exp (-t)*heatK t (x - y)*w y)
   (μ:=volume.restrict (Ioi (0:ℝ))) (ν:=volume) hprod_int
  rw [hL_eq,← hswap]
  congr 1;refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← integral_const_mul];exact integral_congr_ae (ae_of_all _ fun y => by ring)
 have hg_cont_t:∀ x:R3, ContinuousOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-t)*g t x) (Ioi 0):=fun x => by
  have hg_c:ContinuousOn (fun t:ℝ => g t x) (Ioi 0):=by
   intro t₀ ht₀
   have ht₀0:0 < t₀:=ht₀
   refine continuousWithinAt_of_dominated (bound:=fun y => M*((2:ℝ)^((3:ℝ)/2) *
     (4*Real.pi*(t₀/2))^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(8*t₀)))) ?_ ?_ ?_ ?_
   · exact Eventually.of_forall fun t => (h_6.comp (continuous_const.sub continuous_id) |>.mul hw_c).aestronglyMeasurable
   ·
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (half_lt_self ht₀0) (lt_two_mul_self ht₀0))] with t ht
    have ht0:0 < t:=lt_trans (half_pos ht₀0) ht.1
    refine ae_of_all _ fun y => ?_
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (h_2 ht0 _)]
    dsimp [heatK]
    have h1:(4*Real.pi*t)^(-(3:ℝ)/2) ≤ (4*Real.pi*(t₀/2))^(-(3:ℝ)/2) :=
     rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht.1,pi_pos]) (by norm_num)
    have h2:exp (-‖x - y‖^2/(4*t)) ≤ exp (-‖x - y‖^2/(8*t₀)):=by
     refine exp_le_exp.mpr ?_;rw [neg_div,neg_div]
     exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2]))
    have h3:(1:ℝ) ≤ (2:ℝ)^((3:ℝ)/2):=one_le_rpow (by norm_num) (by norm_num)
    calc
     (4*Real.pi*t)^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(4*t)) * |w y|
      ≤ (4*Real.pi*(t₀/2))^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(8*t₀))*M :=
       mul_le_mul (mul_le_mul h1 h2 (exp_pos _).le (by positivity)) (hw_bd y) (abs_nonneg _) (by positivity)
     _ ≤ M*((2:ℝ)^((3:ℝ)/2)*((4*Real.pi*(t₀/2))^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(8*t₀)))):=by
       nlinarith [mul_nonneg hM (mul_nonneg (by positivity:0 ≤ (4*Real.pi*(t₀/2))^(-(3:ℝ)/2)) (exp_pos (-‖x - y‖^2/(8*t₀))).le)]
     _ = _:=by ring
   ·
    have h_int:Integrable (fun y:R3 => exp (-‖x - y‖^2/(8*t₀))) volume :=
     ((h_28 (a:=1/(8*t₀)) (by positivity)).comp_sub_left x).congr
      (ae_of_all _ fun y => by dsimp only;congr 1;ring)
    exact (h_int.const_mul _).const_mul _
   · exact ae_of_all _ fun y => (h_62 (fun t ht => ht.ne') t₀ ht₀).mul continuousWithinAt_const
  exact ((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.ne').mul
   (continuous_exp.comp continuous_neg).continuousOn).mul hg_c
 have hL1_cont_t:∀ x:R3, ContinuousOn (fun t:ℝ => (t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x) (Ioi 0):=fun x => by
  have hL1_c:ContinuousOn (fun t:ℝ => L1 t x) (Ioi 0):=by
   intro t₀ ht₀
   have ht₀0:0 < t₀:=ht₀
   refine continuousWithinAt_of_dominated (bound:=fun y =>
     (M/t₀*(4*Real.pi*(t₀/2))^(-(3:ℝ)/2))*(‖x - y‖*exp (-‖x - y‖^2/(8*t₀)))) ?_ ?_ ?_ ?_
   ·
    refine Eventually.of_forall fun t => ?_
    have hc:Continuous (fun y:R3 => (-(heatK t (x - y)*w y/(2*t))) • innerSL ℝ (x - y)) :=
     (((h_6.comp (continuous_const.sub continuous_id) |>.mul hw_c).div_const _).neg).smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
    exact hc.aestronglyMeasurable
   ·
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (half_lt_self ht₀0) (lt_two_mul_self ht₀0))] with t ht
    have ht0:0 < t:=lt_trans (half_pos ht₀0) ht.1
    refine ae_of_all _ fun y => ?_
    rw [norm_smul, norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity:0 < 2*t),
     abs_mul, abs_of_nonneg (h_2 ht0 _), norm_innerSL]
    dsimp [heatK]
    have h1:(4*Real.pi*t)^(-(3:ℝ)/2) ≤ (4*Real.pi*(t₀/2))^(-(3:ℝ)/2) :=
     rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht.1,pi_pos]) (by norm_num)
    have h2:exp (-‖x - y‖^2/(4*t)) ≤ exp (-‖x - y‖^2/(8*t₀)):=by
     refine exp_le_exp.mpr ?_;rw [neg_div,neg_div]
     exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2]))
    have h3:(2*t)⁻¹ ≤ t₀⁻¹:=inv_anti₀ ht₀0 (by linarith [ht.1])
    calc
     (4*Real.pi*t)^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(4*t)) * |w y| / (2*t)*‖x - y‖
      = (2*t)⁻¹*((4*Real.pi*t)^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(4*t)) * |w y|)*‖x - y‖:=by ring
     _ ≤ t₀⁻¹*((4*Real.pi*(t₀/2))^(-(3:ℝ)/2)*exp (-‖x - y‖^2/(8*t₀))*M)*‖x - y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul h3 (mul_le_mul (mul_le_mul h1 h2 (exp_pos _).le (by positivity))
       (hw_bd y) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)
     _ = _:=by ring
   ·
    have hdom_z:Integrable (fun z:R3 => ‖z‖*exp (-‖z‖^2/(8*t₀))) volume:=by
     have h1:Integrable (fun z:R3 => ‖z‖*heatK (2*t₀) z) volume:=by
      have hm32:=(heatK_rpow_moments (t:=2*t₀) (by positivity)).2.1.1
      have hle:∀ z:R3, ‖z‖*heatK (2*t₀) z ≤ heatK (2*t₀) z+‖z‖^((3:ℝ)/2)*heatK (2*t₀) z:=fun z => by
       have hkn:0 ≤ heatK (2*t₀) z:=h_2 (t:=2*t₀) (by positivity) z
       by_cases h1':‖z‖ ≤ 1
       ·
        exact (mul_le_mul_of_nonneg_right h1' hkn).trans
         (by linarith [mul_nonneg (rpow_nonneg (norm_nonneg z) ((3:ℝ)/2)) hkn])
       ·
        push Not at h1'
        have hp:‖z‖ ≤ ‖z‖^((3:ℝ)/2):=by
         conv_lhs => rw [← rpow_one ‖z‖]
         exact rpow_le_rpow_of_exponent_le h1'.le (by norm_num)
        exact (mul_le_mul_of_nonneg_right hp hkn).trans (le_add_of_nonneg_left hkn)
      exact ((h_5 (t:=2*t₀) (by positivity)).add hm32).mono'
       (continuous_norm.mul h_6).aestronglyMeasurable
       (ae_of_all _ fun z => by
        rw [norm_of_nonneg (mul_nonneg (norm_nonneg z) (h_2 (t:=2*t₀) (by positivity) z))]
        exact hle z)
     refine (h1.const_mul ((4*Real.pi*(2*t₀))^((3:ℝ)/2))).congr (ae_of_all _ fun z => ?_)
     dsimp [heatK];rw [show 4*(2*t₀) = 8*t₀ by ring, ← mul_assoc, mul_comm ((4*Real.pi*(2*t₀))^_),
      mul_assoc, ← mul_assoc ((4*Real.pi*(2*t₀))^_), ← rpow_add (by positivity)]
     norm_num
    exact (hdom_z.comp_sub_left x).const_mul _
   ·
    refine ae_of_all _ fun y => ?_
    have hc1:ContinuousWithinAt (fun t:ℝ => -(heatK t (x - y)*w y/(2*t))) (Ioi 0) t₀ :=
     (((h_62 (fun t ht => ht.ne') t₀ ht₀).mul continuousWithinAt_const).div
      (continuousWithinAt_const.mul continuousWithinAt_id) (mul_pos two_pos ht₀0).ne').neg
    exact hc1.smul continuousWithinAt_const
  exact ((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ht.ne').mul
   (continuous_exp.comp continuous_neg).continuousOn).smul hL1_c
 have hbc_diff:∀ x₀:R3,
   IntegrableOn (fun t:ℝ => (t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x₀) (Ioi 0) volume ∧
   HasFDerivAt (h_10 w)
    ((Gamma ((1:ℝ)/2))⁻¹ • ∫ t in Ioi (0:ℝ), (t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x₀) x₀:=fun x₀ => by
  have hL1_bd:∀ t ∈ Ioi (0:ℝ), ∀ x:R3,
    ‖(t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x‖ ≤ (A1*L)*(t^((1:ℝ)/4 - 1)*exp (-t)):=fun t ht x => by
   have ht0:0 < t:=ht
   rw [norm_smul,norm_eq_abs,abs_of_pos (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _))]
   have hL1_norm:‖L1 t x‖ ≤ A1*L*t^(-(1:ℝ)/4) :=
    opNorm_le_bound _ (by dsimp [A1];positivity) fun e => by
     dsimp only [L1]
     have hbd:=(h_57 hM hL hw_c hw_bd hw_hol ht0).2.1 x e
     rw [norm_eq_abs];exact hbd.trans (le_of_eq (by dsimp [A1];ring))
   calc
    t^((1:ℝ)/2 - 1)*exp (-t)*‖L1 t x‖
     ≤ t^((1:ℝ)/2 - 1)*exp (-t)*(A1*L*t^(-(1:ℝ)/4)) :=
      mul_le_mul_of_nonneg_left hL1_norm (by positivity)
    _ = (A1*L)*((t^((1:ℝ)/2 - 1)*t^(-(1:ℝ)/4))*exp (-t)):=by ring
    _ = (A1*L)*(t^((1:ℝ)/4 - 1)*exp (-t)):=by rw [← rpow_add ht0];congr 3;norm_num
  have hL1_int:IntegrableOn (fun t:ℝ => (t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x₀) (Ioi 0) volume :=
   ((h_13 (by norm_num:(0:ℝ) < 1/4)).const_mul (A1*L)).mono'
    ((hL1_cont_t x₀).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hL1_bd t ht x₀)
  have hmain:=hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume.restrict (Ioi (0:ℝ)))
   (F:=fun x t => t^((1:ℝ)/2 - 1)*exp (-t)*g t x)
   (F':=fun x t => (t^((1:ℝ)/2 - 1)*exp (-t)) • L1 t x)
   (s:=ball x₀ 1) (ball_mem_nhds x₀ zero_lt_one)
   (Eventually.of_forall fun x => (hg_cont_t x).aestronglyMeasurable measurableSet_Ioi)
   ((h_13 (by norm_num:(0:ℝ) < 1/2)).const_mul M |>.mono'
    ((hg_cont_t x₀).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
     have ht0:0 < t:=ht
     rw [norm_eq_abs,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _))]
     have hgx : |g t x₀| ≤ M:=by
      dsimp [g];refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      calc
       ∫ y:R3, ‖heatK t (x₀ - y)*w y‖ ≤ ∫ y:R3, M*heatK t (x₀ - y) :=
        integral_mono (((h_5 ht0).comp_sub_left x₀).const_mul M |>.mono'
         ((h_6.comp (continuous_const.sub continuous_id) |>.mul hw_c).norm.aestronglyMeasurable)
         (ae_of_all _ fun y => by
          rw [norm_norm,norm_eq_abs,abs_mul,abs_of_nonneg (h_2 ht0 _)]
          exact (mul_le_mul_of_nonneg_left (hw_bd y) (h_2 ht0 _)).trans (le_of_eq (mul_comm _ _))))
         (((h_5 ht0).comp_sub_left x₀).const_mul M) (fun y => by
          rw [norm_eq_abs,abs_mul,abs_of_nonneg (h_2 ht0 _)]
          exact (mul_le_mul_of_nonneg_left (hw_bd y) (h_2 ht0 _)).trans (le_of_eq (mul_comm _ _)))
       _ = M:=by
        rw [integral_const_mul, (h_3 x₀).integral_comp
         (MeasurableEquiv.subLeft x₀).measurableEmbedding (heatK t), h_29 ht0, mul_one]
     exact (mul_le_mul_of_nonneg_left hgx (mul_nonneg (rpow_nonneg ht0.le _) (exp_pos _).le)).trans
      (le_of_eq (mul_comm _ _))))
   ((hL1_cont_t x₀).aestronglyMeasurable measurableSet_Ioi)
   (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x _ => hL1_bd t ht x)
   ((h_13 (by norm_num:(0:ℝ) < 1/4)).const_mul (A1*L))
   (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht x _ =>
    ((h_57 hM hL hw_c hw_bd hw_hol ht).1 x).const_mul _)
  refine ⟨hL1_int,?_⟩
  have hfun:h_10 w = fun x => (Gamma ((1:ℝ)/2))⁻¹ *
    ∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t)*g t x:=funext hbc_eq
  rw [hfun]
  exact hmain.const_mul _
 have hfderiv_hol:∀ e:R3, ∃ C ≥ 0, ∀ x₁ x₂:R3,
   |fderiv ℝ (h_10 w) x₁ e - fderiv ℝ (h_10 w) x₂ e| ≤ C*‖x₁ - x₂‖^((1:ℝ)/2):=fun e => by
  let C:ℝ:=(Gamma ((1:ℝ)/2))⁻¹*(8*A1+4*A2)*L*‖e‖
  refine ⟨C,by dsimp [C,A1,A2];positivity,fun x₁ x₂ => ?_⟩
  by_cases heq:x₁ = x₂
  · subst heq;simp
  have hd_pos:0 < ‖x₁ - x₂‖:=norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  let h:ℝ:=‖x₁ - x₂‖
  have hh2_pos:0 < h^2:=sq_pos_of_pos hd_pos
  have hfd_eval:∀ x:R3, fderiv ℝ (h_10 w) x e =
    (Gamma ((1:ℝ)/2))⁻¹*∫ t in Ioi (0:ℝ), t^((1:ℝ)/2 - 1)*exp (-t)*L1 t x e:=fun x => by
   rw [(hbc_diff x).2.fderiv, smul_apply, smul_eq_mul,
    integral_apply (hbc_diff x).1 e]
   rfl
  have hi_e:∀ x:R3, IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-t)*L1 t x e) (Ioi 0) volume:=fun x =>
   ((hbc_diff x).1.apply_continuousLinearMap e).congr (ae_of_all _ fun t => rfl)
  rw [hfd_eval x₁, hfd_eval x₂, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (Gamma_pos_of_pos (by norm_num))),
   ← integral_sub (hi_e x₁) (hi_e x₂)]
  have hunion:Ioi (0:ℝ) = Ioc 0 (h^2) ∪ Ioi (h^2):=by
   ext t;simp only [mem_Ioi,mem_union,mem_Ioc];constructor
   · intro ht;by_cases hle:t ≤ h^2;exact Or.inl ⟨ht,hle⟩;exact Or.inr (lt_of_not_ge hle)
   · rintro (⟨ht,_⟩ | ht);exact ht;exact lt_trans hh2_pos ht
  have hdisj:Disjoint (Ioc (0:ℝ) (h^2)) (Ioi (h^2)) :=
   disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2
  have hsub_int:IntegrableOn (fun t:ℝ => t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)) (Ioi 0) volume :=
   ((hi_e x₁).sub (hi_e x₂)).congr (ae_of_all _ fun t => by dsimp only [Pi.sub_apply];ring)
  have hsplit:(∫ t in Ioi (0:ℝ), (t^((1:ℝ)/2 - 1)*exp (-t)*L1 t x₁ e -
     t^((1:ℝ)/2 - 1)*exp (-t)*L1 t x₂ e)) =
    (∫ t in Ioc 0 (h^2), t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)) +
    (∫ t in Ioi (h^2), t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)):=by
   rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t => t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)) (fun t _ => by ring), hunion,
    setIntegral_union hdisj measurableSet_Ioi (hsub_int.mono_set (hunion ▸ Set.subset_union_left))
     (hsub_int.mono_set (hunion ▸ Set.subset_union_right))]
  rw [hsplit]
  have hI_small : |∫ t in Ioc 0 (h^2), t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)| ≤
    (8*A1*L*‖e‖)*h^((1:ℝ)/2):=by
   have hint_p:IntegrableOn (fun t:ℝ => (2*A1*L*‖e‖)*t^(-(3:ℝ)/4)) (Ioc 0 (h^2)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(3:ℝ)/4) (by norm_num) (a:=0) (b:=h^2)).1.const_mul _
   refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
   calc
    _ ≤ ∫ t in Ioc 0 (h^2), (2*A1*L*‖e‖)*t^(-(3:ℝ)/4):=by
     refine setIntegral_mono_on (hsub_int.mono_set (hunion ▸ Set.subset_union_left)).norm hint_p measurableSet_Ioc fun t ht => ?_
     have ht0:0 < t:=ht.1
     rw [norm_eq_abs,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _))]
     have hbd:=h_57 hM hL hw_c hw_bd hw_hol ht0
     have hdL : |L1 t x₁ e - L1 t x₂ e| ≤ 2*A1*L*‖e‖*t^(-(1:ℝ)/4):=by
      have:=(abs_sub _ _).trans (add_le_add (hbd.2.1 x₁ e) (hbd.2.1 x₂ e));dsimp [A1] at *;linarith
     have he1:exp (-t) ≤ 1:=exp_le_one_iff.mpr (by linarith)
     calc
      t^((1:ℝ)/2 - 1)*exp (-t) * |L1 t x₁ e - L1 t x₂ e|
       ≤ t^((1:ℝ)/2 - 1)*1*(2*A1*L*‖e‖*t^(-(1:ℝ)/4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (rpow_nonneg ht0.le _)) hdL (abs_nonneg _) (by positivity)
      _ = (2*A1*L*‖e‖)*(t^((1:ℝ)/2 - 1)*t^(-(1:ℝ)/4)):=by ring
      _ = (2*A1*L*‖e‖)*t^(-(3:ℝ)/4):=by rw [← rpow_add ht0];congr 2;norm_num
    _ = (2*A1*L*‖e‖)*∫ t in (0:ℝ)..(h^2), t^(-(3:ℝ)/4):=by
     rw [integral_const_mul,intervalIntegral.integral_of_le hh2_pos.le]
    _ = (8*A1*L*‖e‖)*h^((1:ℝ)/2):=by
     rw [integral_rpow (Or.inl (by norm_num:-(1:ℝ) < -(3:ℝ)/4)),
      zero_rpow (by norm_num), sub_zero,
      show -(3:ℝ)/4+1 = 1/4 by norm_num,
      ← rpow_natCast h 2, ← rpow_mul hd_pos.le,
      show ((2:ℕ):ℝ)*(1/4) = 1/2 by norm_num]
     ring
  have hI_large : |∫ t in Ioi (h^2), t^((1:ℝ)/2 - 1)*exp (-t)*(L1 t x₁ e - L1 t x₂ e)| ≤
    (4*A2*L*‖e‖)*h^((1:ℝ)/2):=by
   have hint_p:IntegrableOn (fun t:ℝ => (A2*L*‖e‖*h)*t^(-(5:ℝ)/4)) (Ioi (h^2)) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num:-(5:ℝ)/4 < -1) hh2_pos).const_mul _
   refine (norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
   calc
    _ ≤ ∫ t in Ioi (h^2), (A2*L*‖e‖*h)*t^(-(5:ℝ)/4):=by
     refine setIntegral_mono_on (hsub_int.mono_set (hunion ▸ Set.subset_union_right)).norm hint_p measurableSet_Ioi fun t ht => ?_
     have ht0:0 < t:=lt_trans hh2_pos ht
     rw [norm_eq_abs,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos ht0 _) (exp_pos _))]
     have hbd:=(h_57 hM hL hw_c hw_bd hw_hol ht0).2.2 x₁ x₂ e
     have he1:exp (-t) ≤ 1:=exp_le_one_iff.mpr (by linarith)
     calc
      t^((1:ℝ)/2 - 1)*exp (-t) * |L1 t x₁ e - L1 t x₂ e|
       ≤ t^((1:ℝ)/2 - 1)*1*(A2*L*‖e‖*t^(-(3:ℝ)/4)*h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (rpow_nonneg ht0.le _)) hbd (abs_nonneg _) (by positivity)
      _ = (A2*L*‖e‖*h)*(t^((1:ℝ)/2 - 1)*t^(-(3:ℝ)/4)):=by ring
      _ = (A2*L*‖e‖*h)*t^(-(5:ℝ)/4):=by rw [← rpow_add ht0];congr 2;norm_num
    _ = (A2*L*‖e‖*h)*∫ t in Ioi (h^2), t^(-(5:ℝ)/4):=integral_const_mul _ _
    _ = (4*A2*L*‖e‖)*h^((1:ℝ)/2):=by
     have hh_pos:0 < h:=hd_pos
     have hh_eq:(h^2)^(-(1:ℝ)/4) = h^(-(1:ℝ)/2):=by
      rw [← rpow_natCast h 2,← rpow_mul hh_pos.le];congr 1;norm_num
     have hhp:h*h^(-(1:ℝ)/2) = h^((1:ℝ)/2):=by
      conv_lhs => lhs;rw [← rpow_one h]
      rw [← rpow_add hh_pos];congr 1;norm_num
     rw [integral_Ioi_rpow_of_lt (by norm_num:-(5:ℝ)/4 < -1) hh2_pos,
      show -(5:ℝ)/4+1 = -(1:ℝ)/4 by norm_num, hh_eq]
     calc
      A2*L*‖e‖*h*(-h^(-(1:ℝ)/2)/(-(1:ℝ)/4))
       = 4*A2*L*‖e‖*(h*h^(-(1:ℝ)/2)):=by ring
      _ = _:=by rw [hhp]
  calc
   (Gamma ((1:ℝ)/2))⁻¹ * |((∫ t in Ioc 0 (h^2), _)+∫ t in Ioi (h^2), _)|
    ≤ (Gamma ((1:ℝ)/2))⁻¹*((8*A1*L*‖e‖)*h^((1:ℝ)/2)+(4*A2*L*‖e‖)*h^((1:ℝ)/2)) :=
     mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hI_small hI_large))
      (inv_nonneg.mpr (Gamma_pos_of_pos (by norm_num)).le)
   _ = C*h^((1:ℝ)/2):=by dsimp [C];ring
 refine ⟨fun x _ => (hbc_diff x).2.differentiableAt.differentiableWithinAt,fun e => ?_⟩
 obtain ⟨C,hC_nn,hC⟩:=hfderiv_hol e
 refine ⟨?_, fun _ _ _ => ⟨C,hC_nn,fun x _ y _ => hC x y⟩⟩
 refine Continuous.continuousOn (Metric.continuous_iff.mpr fun x ε hε => ?_)
 let K:ℝ:=C+1
 have hK:0 < K:=by dsimp [K];linarith
 refine ⟨(ε/K)^2,by positivity,fun y hy => ?_⟩
 rw [dist_eq]
 calc
  |fderiv ℝ (h_10 w) y e - fderiv ℝ (h_10 w) x e|
   ≤ C*‖y - x‖^((1:ℝ)/2):=hC y x
  _ ≤ K*‖y - x‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (rpow_nonneg (norm_nonneg _) _)
  _ < K*((ε/K)^2)^((1:ℝ)/2) :=
    mul_lt_mul_of_pos_left (rpow_lt_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hy) (by norm_num)) hK
  _ = ε:=by
    rw [← rpow_natCast (ε/K) 2, ← rpow_mul (by positivity),
     show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num, rpow_one]
    field_simp [hK.ne']
private lemma besselConv_localCHolder_succ {k:ℕ} {w:R3 → ℝ}
  (hsupp:HasCompactSupport w) (hw:h_14 k univ w) :
  h_14 (k+1) univ (h_10 w):=by
 induction k generalizing w with
 | zero =>
  have hw_c:Continuous w:=continuousOn_univ.mp hw.1
  obtain ⟨R,hR_sub⟩:=hsupp.isCompact.isBounded.subset_ball (0:R3)
  let R0:ℝ:=max R 1
  have hR0:1 ≤ R0:=le_max_right _ _
  obtain ⟨C,hC_nn,hC⟩:=hw.2 (closedBall (0:R3) (R0+1)) (subset_univ _) (isCompact_closedBall _ _)
  obtain ⟨xm,_,hxm⟩:=(isCompact_closedBall (0:R3) (R0+1)).exists_isMaxOn
   ⟨0,Metric.mem_closedBall_self (by positivity)⟩ hw_c.abs.continuousOn
  let M:ℝ:=max 0 |w xm|
  have hbd:∀ y:R3, |w y| ≤ M:=fun y => by
   by_cases hy:y ∈ closedBall (0:R3) (R0+1)
   · exact (hxm hy).trans (le_max_right _ _)
   ·
    have hnot:y ∉ tsupport w:=fun h => hy (ball_subset_closedBall (ball_subset_ball (by dsimp [R0];linarith [le_max_left R 1]) (hR_sub h)))
    rw [image_eq_zero_of_notMem_tsupport hnot,abs_zero];exact le_max_left _ _
  have hhol:∀ x y:R3, |w y - w x| ≤ (max C M)*‖y - x‖^((1:ℝ)/2):=fun x y => by
   by_cases hx:x ∈ closedBall (0:R3) (R0+1)
   ·
    by_cases hy:y ∈ closedBall (0:R3) (R0+1)
    · exact (hC y hy x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (norm_nonneg _) _))
    ·
     have hwy:w y = 0:=image_eq_zero_of_notMem_tsupport fun h =>
      hy (ball_subset_closedBall (ball_subset_ball (by dsimp [R0];linarith [le_max_left R 1]) (hR_sub h)))
     by_cases hx0:x ∈ ball (0:R3) R0
     ·
      have hdist:1 ≤ ‖y - x‖:=by
       have h1:R0+1 < ‖y‖:=not_le.mp (by simpa [mem_closedBall,dist_zero_right] using hy)
       have h2:‖x‖ < R0:=by simpa [mem_ball,dist_zero_right] using hx0
       have h3:‖y‖ ≤ ‖y - x‖+‖x‖:=by simpa [sub_add_cancel] using norm_add_le (y - x) x
       linarith
      rw [hwy,zero_sub,abs_neg]
      calc
       |w x| ≤ M:=hbd x
       _ ≤ M*‖y - x‖^((1:ℝ)/2):=by
        have hM_nn:0 ≤ M:=le_max_left _ _
        simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_rpow hdist (by norm_num:(0:ℝ) ≤ 1/2)) hM_nn
       _ ≤ max C M*‖y - x‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (norm_nonneg _) _)
     ·
      have hwx:w x = 0:=image_eq_zero_of_notMem_tsupport fun h =>
       hx0 (ball_subset_ball (le_max_left R 1) (hR_sub h))
      rw [hwy,hwx,sub_self,abs_zero];exact mul_nonneg (le_max_of_le_left hC_nn) (rpow_nonneg (norm_nonneg _) _)
   ·
    by_cases hy:y ∈ closedBall (0:R3) (R0+1)
    ·
     have hwx:w x = 0:=image_eq_zero_of_notMem_tsupport fun h =>
      hx (ball_subset_closedBall (ball_subset_ball (by dsimp [R0];linarith [le_max_left R 1]) (hR_sub h)))
     by_cases hy0:y ∈ ball (0:R3) R0
     ·
      have hdist:1 ≤ ‖y - x‖:=by
       have h1:R0+1 < ‖x‖:=not_le.mp (by simpa [mem_closedBall,dist_zero_right] using hx)
       have h2:‖y‖ < R0:=by simpa [mem_ball,dist_zero_right] using hy0
       have h3:‖x‖ ≤ ‖x - y‖+‖y‖:=by simpa [sub_add_cancel] using norm_add_le (x - y) y
       rw [norm_sub_rev] at h3;linarith
      rw [hwx,sub_zero]
      calc
       |w y| ≤ M:=hbd y
       _ ≤ M*‖y - x‖^((1:ℝ)/2):=by
        have hM_nn:0 ≤ M:=le_max_left _ _
        simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_rpow hdist (by norm_num:(0:ℝ) ≤ 1/2)) hM_nn
       _ ≤ max C M*‖y - x‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (norm_nonneg _) _)
     ·
      have hwy:w y = 0:=image_eq_zero_of_notMem_tsupport fun h =>
       hy0 (ball_subset_ball (le_max_left R 1) (hR_sub h))
      rw [hwy,hwx,sub_self,abs_zero];exact mul_nonneg (le_max_of_le_left hC_nn) (rpow_nonneg (norm_nonneg _) _)
    ·
     have hwx:w x = 0:=image_eq_zero_of_notMem_tsupport fun h =>
      hx (ball_subset_closedBall (ball_subset_ball (by dsimp [R0];linarith [le_max_left R 1]) (hR_sub h)))
     have hwy:w y = 0:=image_eq_zero_of_notMem_tsupport fun h =>
      hy (ball_subset_closedBall (ball_subset_ball (by dsimp [R0];linarith [le_max_left R 1]) (hR_sub h)))
     rw [hwy,hwx,sub_self,abs_zero];exact mul_nonneg (le_max_of_le_left hC_nn) (rpow_nonneg (norm_nonneg _) _)
  exact besselConv_localCHolder_one_global (le_max_left _ _) (le_max_of_le_left hC_nn) hw_c hbd hhol
 | succ k ih =>
  have hw_d:Differentiable ℝ w:=differentiableOn_univ.mp hw.1
  have hw_c1:ContDiff ℝ (1:ℕ) w :=
   (h_67 hw).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have hfd_cont:Continuous (fderiv ℝ w):=hw_c1.continuous_fderiv (by norm_num)
  have hfd_supp:HasCompactSupport (fderiv ℝ w):=hsupp.fderiv ℝ
  have hbd_cpt:∀ {E:Type} [NormedAddCommGroup E] {g:R3 → E}, Continuous g → HasCompactSupport g →
    ∃ M ≥ 0, ∀ x:R3, ‖g x‖ ≤ M:=fun {E} _ {g} hgc hgs => by
   by_cases hne:(tsupport g).Nonempty
   ·
    obtain ⟨xm,_,hxm⟩:=hgs.isCompact.exists_isMaxOn hne hgc.norm.continuousOn
    refine ⟨‖g xm‖,norm_nonneg _,fun x => ?_⟩
    by_cases hx:x ∈ tsupport g
    · exact hxm hx
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];exact norm_nonneg _
   ·
    refine ⟨0,le_rfl,fun x => ?_⟩
    have hx:x ∉ tsupport g:=fun h => hne ⟨x,h⟩
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  obtain ⟨Mdf,hMdf_nn,hMdf⟩:=hbd_cpt hfd_cont hfd_supp
  have hbc_tr:∀ x:R3, h_10 w x = ∫ z:R3, h_4 1 z*w (x - z):=fun x => by
   dsimp [h_10]
   rw [← (h_3 x).integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding
    (fun z => h_4 1 z*w (x - z))]
   exact integral_congr_ae (ae_of_all _ fun y => by simp [sub_sub_cancel])
  have hbc_diff:∀ x₀:R3,
    Integrable (fun z:R3 => h_4 1 z • fderiv ℝ w (x₀ - z)) volume ∧
    HasFDerivAt (h_10 w) (∫ z:R3, h_4 1 z • fderiv ℝ w (x₀ - z)) x₀:=fun x₀ => by
   obtain ⟨Mw,hMw_nn,hMw⟩:=hbd_cpt hw_c1.continuous hsupp
   have hm_df:AEStronglyMeasurable (fun z:R3 => h_4 1 z • fderiv ℝ w (x₀ - z)) volume :=
    (h_11 zero_lt_one).aestronglyMeasurable.smul
     (hfd_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
   have hbd_df:∀ z x:R3, ‖h_4 1 z • fderiv ℝ w (x - z)‖ ≤ Mdf*h_4 1 z:=fun z x => by
    rw [norm_smul,norm_of_nonneg (h_18 zero_lt_one z)]
    exact (mul_le_mul_of_nonneg_left (hMdf (x - z)) (h_18 zero_lt_one z)).trans (le_of_eq (mul_comm _ _))
   refine ⟨((h_11 zero_lt_one).const_mul Mdf).mono' hm_df (ae_of_all _ fun z => hbd_df z x₀),?_⟩
   rw [show h_10 w = fun x => ∫ z:R3,h_4 1 z*w (x - z) from funext hbc_tr]
   refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x z => h_4 1 z*w (x - z))
    (F':=fun x z => h_4 1 z • fderiv ℝ w (x - z))
    (s:=ball x₀ 1) (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x => (h_11 zero_lt_one).aestronglyMeasurable.mul
     ((hw_c1.continuous).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (((h_11 zero_lt_one).const_mul Mw).mono'
     ((h_11 zero_lt_one).aestronglyMeasurable.mul
      ((hw_c1.continuous).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
     (ae_of_all _ fun z => by
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (h_18 zero_lt_one z)]
      exact (mul_le_mul_of_nonneg_left (by simpa [norm_eq_abs] using hMw (x₀ - z))
       (h_18 zero_lt_one z)).trans (le_of_eq (mul_comm _ _))))
    hm_df
    (ae_of_all _ fun z x _ => hbd_df z x)
    ((h_11 zero_lt_one).const_mul Mdf)
    (ae_of_all _ fun z x _ => by
     have hd:=((hw_d (x - z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul (h_4 1 z)
     refine hd.congr_fderiv ?_
     ext v;simp)
  refine ⟨fun x _ => (hbc_diff x).2.differentiableAt.differentiableWithinAt,fun v => ?_⟩
  have hv_supp:HasCompactSupport (fun y:R3 => fderiv ℝ w y v) :=
   hfd_supp.comp_left (g:=fun L:R3 →L[ℝ] ℝ => L v) (zero_apply v)
  refine h_38 isOpen_univ (fun x _ => ?_) (ih hv_supp (hw.2 v))
  rw [(hbc_diff x).2.fderiv,integral_apply (hbc_diff x).1 v]
  have htr:=(h_3 x).integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding
   (fun z => h_4 1 z*fderiv ℝ w (x - z) v)
  dsimp [h_10]
  rw [show (fun z => (h_4 1 z • fderiv ℝ w (x - z)) v) = fun z => h_4 1 z*fderiv ℝ w (x - z) v from
   funext fun z => by simp [smul_eq_mul], ← htr]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [sub_sub_cancel]
private noncomputable def h_12 (L:List R3) (z:R3):ℝ:=(L.map (fun v => inner ℝ z v)).prod
private lemma polyProd_abs_le (L:List R3) (z:R3) :
  |h_12 L z| ≤ (L.map norm).prod*‖z‖^L.length:=by
 induction L with
 | nil => simp [h_12]
 | cons v L ih =>
  simp only [h_12,map_cons,prod_cons,List.length_cons,pow_succ,abs_mul]
  calc
   |inner ℝ z v| * |h_12 L z| ≤ (‖z‖*‖v‖)*((L.map norm).prod*‖z‖^L.length) :=
    mul_le_mul (abs_real_inner_le_norm z v) ih (abs_nonneg _) (by positivity)
   _ = ‖v‖*(L.map norm).prod*(‖z‖^L.length*‖z‖):=by ring
private lemma polyProd_hasFDeriv (L:List R3) :
  ∃ terms:List (R3 × List R3),
   (∀ z:R3, HasFDerivAt (h_12 L)
    ((terms.map fun p => (h_12 p.2 z) • innerSL ℝ p.1).sum) z) ∧
   (∀ p ∈ terms, p.2.length+1 = L.length):=by
 induction L with
 | nil =>
  refine ⟨[],fun z => ?_,fun _ h => by simp at h⟩
  exact (hasFDerivAt_const (1:ℝ) z).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [h_12])
 | cons v L ih =>
  obtain ⟨terms,hterms,hlen⟩:=ih
  refine ⟨(v,L) :: terms.map (fun p => (p.1,v :: p.2)),fun z => ?_,?_⟩
  ·
   have h1:HasFDerivAt (fun x:R3 => inner ℝ x v) (innerSL ℝ v) z:=by
    simpa [innerSL_apply_apply,real_inner_comm] using (innerSL ℝ v).hasFDerivAt (x:=z)
   have hprod:HasFDerivAt (h_12 (v :: L)) _ z :=
    (h1.mul (hterms z)).congr_of_eventuallyEq
     (Eventually.of_forall fun x => by simp [h_12])
   refine hprod.congr_fderiv ?_
   ext e
   have hmap:∀ (ts:List (R3 × List R3)),
     ((ts.map fun p => (inner ℝ z v*h_12 p.2 z) • innerSL ℝ p.1).sum) e =
     inner ℝ z v*((ts.map fun p => (h_12 p.2 z) • innerSL ℝ p.1).sum) e:=fun ts => by
    induction ts with
    | nil => simp
    | cons p ts iht =>
     simp only [map_cons, sum_cons, add_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, iht];ring
   have heq_m:(List.map ((fun p:R3 × List R3 => (h_12 p.2 z) • innerSL ℝ p.1) ∘
      fun p => (p.1, v :: p.2)) terms) =
     terms.map fun p => (inner ℝ z v*h_12 p.2 z) • innerSL ℝ p.1:=by
    refine List.map_congr_left fun p _ => by simp [h_12]
   simp only [map_cons, sum_cons, List.map_map, heq_m, add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply]
   rw [hmap terms];ring
  ·
   intro p hp
   rcases List.mem_cons.mp hp with rfl | hp'
   · simp
   ·
    obtain ⟨q,hq,rfl⟩:=mem_map.mp hp'
    simp [hlen q hq]
private noncomputable def offDiag (m:ℕ) (L:List R3) (h:R3 → ℝ) (x:R3):ℝ :=
 ∫ t in Ioi (0:ℝ), t^(-(m:ℝ) - 2)*exp (-t) *
  ∫ y:R3, h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y
private lemma h_72 (q:ℝ) :
  IntegrableOn (fun t:ℝ => t^q*exp (-(1:ℝ)/(128*t))*exp (-t)) (Ioi 0) volume:=by
 let N1:ℕ:=Nat.ceil (max 0 (-q))
 have hqN1:0 ≤ q+(N1:ℝ):=by have:=Nat.le_ceil (max 0 (-q));linarith [le_max_right (0:ℝ) (-q)]
 let N2:ℕ:=Nat.ceil (q+(N1:ℝ))
 have hqN2:q+(N1:ℝ) ≤ (N2:ℝ):=Nat.le_ceil _
 let C:ℝ:=((N1.factorial:ℝ)*(128:ℝ)^N1)*(1+2^N2*(N2.factorial:ℝ))
 have hm:AEStronglyMeasurable (fun t:ℝ => t^q*exp (-(1:ℝ)/(128*t))*exp (-t))
   (volume.restrict (Ioi 0)):=by
  refine (((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (mem_Ioi.mp ht).ne').mul
   (continuousOn_exp.comp (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    fun t ht => (mul_pos (by norm_num:(0:ℝ) < 128) ht).ne') (mapsTo_univ _ _))).mul
   (continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
 refine ((integrableOn_exp_mul_Ioi (by norm_num:-(1/2:ℝ) < 0) 0).const_mul C).mono' hm ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht0:0 < t:=ht
 rw [norm_of_nonneg (by positivity)]
 have hexp_inv:exp (-(1:ℝ)/(128*t)) ≤ (N1.factorial:ℝ)*(128*t)^N1:=by
  have h1:=Real.pow_div_factorial_le_exp (1/(128*t)) (by positivity) N1
  rw [neg_div,exp_neg,inv_le_comm₀ (exp_pos _) (by positivity)]
  have h2:(1/(128*t))^N1 = ((128*t)^N1)⁻¹:=by rw [one_div,inv_pow]
  rw [h2,div_eq_mul_inv] at h1
  have h3:((N1.factorial:ℝ)*(128*t)^N1)⁻¹ = ((128*t)^N1)⁻¹*(N1.factorial:ℝ)⁻¹:=by
   rw [mul_inv,mul_comm]
  rw [h3];exact h1
 have hstep1:t^q*exp (-(1:ℝ)/(128*t)) ≤ ((N1.factorial:ℝ)*(128:ℝ)^N1)*t^(q+(N1:ℝ)):=by
  calc
   t^q*exp (-(1:ℝ)/(128*t))
    ≤ t^q*((N1.factorial:ℝ)*(128*t)^N1):=mul_le_mul_of_nonneg_left hexp_inv (by positivity)
   _ = ((N1.factorial:ℝ)*(128:ℝ)^N1)*(t^q*t^(N1:ℝ)):=by rw [mul_pow,rpow_natCast];ring
   _ = ((N1.factorial:ℝ)*(128:ℝ)^N1)*t^(q+(N1:ℝ)):=by rw [← rpow_add ht0]
 have hstep2:t^(q+(N1:ℝ))*exp (-t) ≤ (1+2^N2*(N2.factorial:ℝ))*exp (-(1/2:ℝ)*t):=by
  have hpow_le:t^(q+(N1:ℝ)) ≤ 1+t^N2:=by
   by_cases ht1:t ≤ 1
   · exact (rpow_le_one ht0.le ht1 hqN1).trans (le_add_of_nonneg_right (by positivity))
   ·
    push Not at ht1
    have hle:=rpow_le_rpow_of_exponent_le ht1.le hqN2
    rw [rpow_natCast] at hle
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  have htN2:t^N2*exp (-(1/2:ℝ)*t) ≤ 2^N2*(N2.factorial:ℝ):=by
   have h1:=Real.pow_div_factorial_le_exp (t/2) (by positivity) N2
   have h2:(t/2)^N2*exp (-(t/2)) ≤ (N2.factorial:ℝ):=by
    rw [exp_neg,mul_inv_le_iff₀ (exp_pos _),mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N2))).mp h1
   have h3:t^N2*exp (-(1/2:ℝ)*t) = 2^N2*((t/2)^N2*exp (-(t/2))):=by
    rw [div_pow,show -(1/2:ℝ)*t = -(t/2) by ring]
    have h2p:(2:ℝ)^N2 ≠ 0:=by positivity
    field_simp [h2p]
   rw [h3];exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hexp_s:exp (-t) = exp (-(1/2:ℝ)*t)*exp (-(1/2:ℝ)*t):=by
   rw [← exp_add];congr 1;ring
  have he1:exp (-(1/2:ℝ)*t) ≤ 1:=exp_le_one_iff.mpr (by linarith)
  calc
   t^(q+(N1:ℝ))*exp (-t)
    ≤ (1+t^N2)*(exp (-(1/2:ℝ)*t)*exp (-(1/2:ℝ)*t)):=by
     rw [← hexp_s];exact mul_le_mul_of_nonneg_right hpow_le (exp_pos _).le
   _ = (exp (-(1/2:ℝ)*t)+t^N2*exp (-(1/2:ℝ)*t))*exp (-(1/2:ℝ)*t):=by ring
   _ ≤ (1+2^N2*(N2.factorial:ℝ))*exp (-(1/2:ℝ)*t) :=
     mul_le_mul_of_nonneg_right (add_le_add he1 htN2) (exp_pos _).le
 calc
  t^q*exp (-(1:ℝ)/(128*t))*exp (-t)
   ≤ ((N1.factorial:ℝ)*(128:ℝ)^N1)*(t^(q+(N1:ℝ))*exp (-t)):=by
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hstep1 (exp_pos _).le
  _ ≤ ((N1.factorial:ℝ)*(128:ℝ)^N1)*((1+2^N2*(N2.factorial:ℝ))*exp (-(1/2:ℝ)*t)) :=
    mul_le_mul_of_nonneg_left hstep2 (by positivity)
  _ = C*exp (-(1/2:ℝ)*t):=by dsimp [C];ring
private lemma offDiag_dom_y {x₀:R3} (d:ℕ) {t:ℝ} (ht:0 < t)
  {x:R3} (hx:x ∈ ball x₀ (5/4)) {y:R3} (hy:y ∉ ball x₀ (3/2)) :
  ‖x - y‖^d*exp (-‖x - y‖^2/(4*t)) ≤
   (2^d*(d.factorial:ℝ)*(288*t)^((d:ℝ)/2)*exp (-(1:ℝ)/(128*t))) *
    exp (-‖x₀ - y‖^2/(576*t)):=by
 have hy_ge:(3:ℝ)/2 ≤ ‖x₀ - y‖:=by
  have:¬ ‖y - x₀‖ < 3/2:=by simpa [mem_ball,dist_eq_norm] using hy
  rw [norm_sub_rev] at this;linarith
 have hx_lt:‖x - x₀‖ < 5/4:=by simpa [mem_ball,dist_eq_norm] using hx
 have hxy_ge:(1:ℝ)/6*‖x₀ - y‖ ≤ ‖x - y‖:=by
  have h1:‖x₀ - y‖ ≤ ‖x - x₀‖+‖x - y‖:=by
   have heq:(x₀ - x)+(x - y) = x₀ - y:=by abel
   simpa [heq,norm_sub_rev x₀ x] using norm_add_le (x₀ - x) (x - y)
  linarith
 have hxy_le:‖x - y‖ ≤ 2*‖x₀ - y‖:=by
  have h1:‖x - y‖ ≤ ‖x - x₀‖+‖x₀ - y‖:=by
   have heq:(x - x₀)+(x₀ - y) = x - y:=by abel
   simpa [heq] using norm_add_le (x - x₀) (x₀ - y)
  linarith
 have hexp1:exp (-‖x - y‖^2/(4*t)) ≤
   exp (-(1:ℝ)/(128*t))*exp (-‖x₀ - y‖^2/(576*t))*exp (-‖x₀ - y‖^2/(576*t)):=by
  rw [← exp_add,← exp_add]
  refine exp_le_exp.mpr ?_
  have hsq1:(1:ℝ)/36*‖x₀ - y‖^2 ≤ ‖x - y‖^2:=by
   have:=pow_le_pow_left₀ (by positivity) hxy_ge 2;linarith
  have hsq2:(9:ℝ)/4 ≤ ‖x₀ - y‖^2:=by
   have:=pow_le_pow_left₀ (by norm_num) hy_ge 2;linarith
  have hnum:(1:ℝ)/(128*t)+‖x₀ - y‖^2/(576*t)+‖x₀ - y‖^2/(576*t) ≤ ‖x - y‖^2/(4*t):=by
   have hsum:(1:ℝ)/(128*t)+‖x₀ - y‖^2/(576*t)+‖x₀ - y‖^2/(576*t) =
     ((9:ℝ)/4+‖x₀ - y‖^2)/(288*t):=by field_simp [ht.ne'];ring
   rw [hsum]
   have hle':((9:ℝ)/4+‖x₀ - y‖^2)/(288*t) ≤ (2*‖x₀ - y‖^2)/(288*t) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
   have heq':(2*‖x₀ - y‖^2)/(288*t) = ((1:ℝ)/36*‖x₀ - y‖^2)/(4*t):=by
    field_simp [ht.ne'];ring
   exact hle'.trans (heq' ▸ div_le_div_of_nonneg_right hsq1 (by positivity))
  rw [neg_div,neg_div,neg_div];linarith
 let u:ℝ:=‖x₀ - y‖^2/(288*t)
 have hu_nn:0 ≤ u:=by dsimp [u];positivity
 have hpow_u:u^((d:ℝ)/2) ≤ (d.factorial:ℝ)*exp (u/2):=by
  have hfac:u^d/(d.factorial:ℝ) ≤ exp u:=Real.pow_div_factorial_le_exp u hu_nn d
  have h1:u^d ≤ (d.factorial:ℝ)*exp u:=(div_le_iff₀ (by positivity)).mp hfac |>.trans (by rw [mul_comm])
  have h2:=Real.sqrt_le_sqrt h1
  have hl:sqrt (u^d) = u^((d:ℝ)/2):=by
   rw [sqrt_eq_rpow,← rpow_natCast u d,← rpow_mul hu_nn];congr 1;ring
  have hr:sqrt ((d.factorial:ℝ)*exp u) ≤ (d.factorial:ℝ)*exp (u/2):=by
   have hsqe:sqrt (exp u) = exp (u/2):=by
    rw [← Real.sqrt_sq (exp_pos (u/2)).le,sq,← exp_add,add_halves]
   rw [Real.sqrt_mul (by positivity),hsqe]
   have hsf:sqrt (d.factorial:ℝ) ≤ (d.factorial:ℝ):=by
    have hge1:(1:ℝ) ≤ (d.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos d
    nlinarith [sq_sqrt (by positivity:(0:ℝ) ≤ d.factorial),Real.sqrt_nonneg (d.factorial:ℝ)]
   exact mul_le_mul_of_nonneg_right hsf (exp_pos _).le
  linarith
 have hnorm_d:‖x₀ - y‖^d = (288*t)^((d:ℝ)/2)*u^((d:ℝ)/2):=by
  dsimp [u];rw [div_rpow (sq_nonneg _) (by positivity), ← rpow_natCast ‖x₀ - y‖ 2,
   ← rpow_mul (norm_nonneg _), show ((2:ℕ):ℝ)*((d:ℝ)/2) = (d:ℝ) by ring, rpow_natCast]
  have hne:(288*t)^((d:ℝ)/2) ≠ 0:=(rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hne]
 have hexp_half:exp (u/2)*exp (-‖x₀ - y‖^2/(576*t)) = 1:=by
  dsimp [u];rw [← exp_add];convert Real.exp_zero;field_simp [ht.ne'];ring
 calc
  ‖x - y‖^d*exp (-‖x - y‖^2/(4*t))
   ≤ (2*‖x₀ - y‖)^d*(exp (-(1:ℝ)/(128*t))*exp (-‖x₀ - y‖^2/(576*t)) *
     exp (-‖x₀ - y‖^2/(576*t))) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy_le d) hexp1 (exp_pos _).le (by positivity)
  _ = 2^d*(288*t)^((d:ℝ)/2)*exp (-(1:ℝ)/(128*t)) *
    (u^((d:ℝ)/2)*exp (-‖x₀ - y‖^2/(576*t)))*exp (-‖x₀ - y‖^2/(576*t)):=by
    rw [mul_pow,hnorm_d];ring
  _ ≤ 2^d*(288*t)^((d:ℝ)/2)*exp (-(1:ℝ)/(128*t)) *
    ((d.factorial:ℝ)*exp (u/2)*exp (-‖x₀ - y‖^2/(576*t)))*exp (-‖x₀ - y‖^2/(576*t)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_right hpow_u (exp_pos _).le) (by positivity)) (exp_pos _).le
  _ = (2^d*(d.factorial:ℝ)*(288*t)^((d:ℝ)/2)*exp (-(1:ℝ)/(128*t))) *
    exp (-‖x₀ - y‖^2/(576*t)):=by
    rw [mul_assoc (d.factorial:ℝ),hexp_half,mul_one];ring
private lemma offDiag_localCHolder {x₀:R3} {h:R3 → ℝ} {M:ℝ} (hM:0 ≤ M)
  (hh_m:AEStronglyMeasurable h volume) (hh_bd:∀ y:R3, |h y| ≤ M)
  (hh_zero:∀ y ∈ ball x₀ (3/2), h y = 0) :
  ∀ (k m:ℕ) (L:List R3), h_14 k (ball x₀ 1) (offDiag m L h):=by
 have hgauss_eq:∀ {t:ℝ}, 0 < t → ∀ y:R3,
   exp (-‖x₀ - y‖^2/(576*t)) = (576*Real.pi*t)^((3:ℝ)/2)*heatK (144*t) (x₀ - y) :=
  fun {t} ht y => by
   dsimp [heatK]
   rw [show 4*Real.pi*(144*t) = 576*Real.pi*t by ring,
    show 4*(144*t) = 576*t by ring, ← mul_assoc, ← rpow_add (by positivity),
    show (3:ℝ)/2 + -(3:ℝ)/2 = 0 by ring, Real.rpow_zero, one_mul]
 have hgauss_int:∀ {t:ℝ}, 0 < t →
   Integrable (fun y:R3 => exp (-‖x₀ - y‖^2/(576*t))) volume ∧
   ∫ y:R3, exp (-‖x₀ - y‖^2/(576*t)) = (576*Real.pi*t)^((3:ℝ)/2):=fun {t} ht => by
  have heq:(fun y:R3 => exp (-‖x₀ - y‖^2/(576*t))) =
    fun y => (576*Real.pi*t)^((3:ℝ)/2)*heatK (144*t) (x₀ - y):=funext (hgauss_eq ht)
  rw [heq]
  refine ⟨((h_5 (t:=144*t) (by positivity)).comp_sub_left x₀).const_mul _,?_⟩
  rw [integral_const_mul, (h_3 x₀).integral_comp
   (MeasurableEquiv.subLeft x₀).measurableEmbedding (heatK (144*t)), h_29 (t:=144*t) (by positivity), mul_one]
 have hpoly_cont:∀ (L:List R3), Continuous (h_12 L):=fun L => by
  induction L with
  | nil =>
   change Continuous (fun _:R3 => (1:ℝ))
   exact continuous_const
  | cons v L ih =>
   change Continuous (fun z:R3 => inner ℝ z v*h_12 L z)
   exact (continuous_id.inner continuous_const).mul ih
 have hinner_int:∀ (L:List R3) {t:ℝ}, 0 < t → ∀ x ∈ ball x₀ (5/4),
   Integrable (fun y:R3 => h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y) volume ∧
   ‖∫ y:R3, h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y‖ ≤
    ((L.map norm).prod*M*(2^L.length*(L.length.factorial:ℝ)*(288:ℝ)^((L.length:ℝ)/2) *
     (576*Real.pi)^((3:ℝ)/2))) *
     (t^((L.length:ℝ)/2+3/2)*exp (-(1:ℝ)/(128*t))):=fun L {t} ht x hx => by
  let C0:ℝ:=(L.map norm).prod*M*(2^L.length*(L.length.factorial:ℝ)*(288*t)^((L.length:ℝ)/2) *
    exp (-(1:ℝ)/(128*t)))
  have hLp_nn:0 ≤ (L.map norm).prod:=List.prod_nonneg fun r hr => by
   obtain ⟨v,_,rfl⟩:=mem_map.mp hr;exact norm_nonneg v
  have hpt:∀ y:R3, ‖h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y‖ ≤
    C0*exp (-‖x₀ - y‖^2/(576*t)):=fun y => by
   by_cases hy:y ∈ ball x₀ (3/2)
   · rw [hh_zero y hy,mul_zero,norm_zero];dsimp [C0];positivity
   ·
    rw [norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    calc
     |h_12 L (x - y)| * exp (-‖x - y‖^2/(4*t)) * |h y|
      ≤ ((L.map norm).prod*‖x - y‖^L.length)*exp (-‖x - y‖^2/(4*t))*M :=
       mul_le_mul (mul_le_mul_of_nonneg_right (polyProd_abs_le L _) (exp_pos _).le) (hh_bd y) (abs_nonneg _) (by positivity)
     _ = (L.map norm).prod*M*(‖x - y‖^L.length*exp (-‖x - y‖^2/(4*t))):=by ring
     _ ≤ (L.map norm).prod*M*((2^L.length*(L.length.factorial:ℝ)*(288*t)^((L.length:ℝ)/2) *
        exp (-(1:ℝ)/(128*t)))*exp (-‖x₀ - y‖^2/(576*t))) :=
       mul_le_mul_of_nonneg_left (offDiag_dom_y L.length ht hx hy) (by positivity)
     _ = C0*exp (-‖x₀ - y‖^2/(576*t)):=by dsimp [C0];ring
  have hm_y:AEStronglyMeasurable (fun y:R3 => h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y) volume :=
   ((((hpoly_cont L).comp (continuous_const.sub continuous_id)).mul
    (continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _))).aestronglyMeasurable).mul hh_m
  have hi:Integrable (fun y:R3 => h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y) volume :=
   ((hgauss_int ht).1.const_mul C0).mono' hm_y (ae_of_all _ hpt)
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  calc
   ∫ y:R3, ‖h_12 L (x - y)*exp (-‖x - y‖^2/(4*t))*h y‖
    ≤ ∫ y:R3, C0*exp (-‖x₀ - y‖^2/(576*t)) :=
     integral_mono hi.norm ((hgauss_int ht).1.const_mul C0) hpt
   _ = C0*(576*Real.pi*t)^((3:ℝ)/2):=by rw [integral_const_mul,(hgauss_int ht).2]
   _ = ((L.map norm).prod*M*(2^L.length*(L.length.factorial:ℝ)*(288:ℝ)^((L.length:ℝ)/2) *
      (576*Real.pi)^((3:ℝ)/2))) *
      (t^((L.length:ℝ)/2+3/2)*exp (-(1:ℝ)/(128*t))):=by
     dsimp [C0]
     rw [mul_rpow (by norm_num) ht.le,mul_rpow (by positivity) ht.le,rpow_add ht];ring
 have hoff_t_int:∀ (m':ℕ) (L':List R3), ∀ z ∈ ball x₀ (5/4),
   IntegrableOn (fun t:ℝ => t^(-(m':ℝ) - 2)*exp (-t) *
    ∫ y:R3, h_12 L' (z - y)*exp (-‖z - y‖^2/(4*t))*h y) (Ioi 0) volume:=fun m' L' z hz => by
  have hm_inner:AEStronglyMeasurable (fun t:ℝ => ∫ y:R3, h_12 L' (z - y)*exp (-‖z - y‖^2/(4*t))*h y)
    (volume.restrict (Ioi 0)):=by
   refine AEStronglyMeasurable.integral_prod_right' (f:=fun p:ℝ × R3 =>
    h_12 L' (z - p.2)*exp (-‖z - p.2‖^2/(4*p.1))*h p.2) ?_
   have h1:AEStronglyMeasurable (fun p:ℝ × R3 => h_12 L' (z - p.2)*exp (-‖z - p.2‖^2/(4*p.1)))
     (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)) :=
    ((((hpoly_cont L').comp (continuous_const.sub continuous_snd)).measurable).mul
     (measurable_exp.comp ((((continuous_const.sub continuous_snd).norm.pow 2).neg.measurable).div
      (measurable_const.mul measurable_fst)))).aestronglyMeasurable
   exact h1.mul hh_m.comp_snd
  have hpref:AEStronglyMeasurable (fun t:ℝ => t^(-(m':ℝ) - 2)*exp (-t)) (volume.restrict (Ioi 0)) :=
   ((measurable_id.pow_const _).mul (measurable_exp.comp measurable_neg)).aestronglyMeasurable
  refine ((h_72 (-(m':ℝ) - 2+(L'.length:ℝ)/2+3/2)).const_mul
   ((L'.map norm).prod*M*(2^L'.length*(L'.length.factorial:ℝ)*(288:ℝ)^((L'.length:ℝ)/2) *
    (576*Real.pi)^((3:ℝ)/2)))).mono' (hpref.mul hm_inner) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0:0 < t:=ht
  rw [norm_mul,norm_of_nonneg (by positivity)]
  calc
   t^(-(m':ℝ) - 2)*exp (-t)*‖∫ y:R3, h_12 L' (z - y)*exp (-‖z - y‖^2/(4*t))*h y‖
    ≤ t^(-(m':ℝ) - 2)*exp (-t)*(((L'.map norm).prod*M*(2^L'.length*(L'.length.factorial:ℝ) *
      (288:ℝ)^((L'.length:ℝ)/2)*(576*Real.pi)^((3:ℝ)/2))) *
      (t^((L'.length:ℝ)/2+3/2)*exp (-(1:ℝ)/(128*t)))) :=
     mul_le_mul_of_nonneg_left (hinner_int L' ht0 z hz).2 (by positivity)
   _ = ((L'.map norm).prod*M*(2^L'.length*(L'.length.factorial:ℝ)*(288:ℝ)^((L'.length:ℝ)/2) *
      (576*Real.pi)^((3:ℝ)/2))) *
      (t^(-(m':ℝ) - 2+(L'.length:ℝ)/2+3/2)*exp (-(1:ℝ)/(128*t))*exp (-t)):=by
     have ht_eq:t^(-(m':ℝ) - 2)*t^((L'.length:ℝ)/2+3/2) =
       t^(-(m':ℝ) - 2+(L'.length:ℝ)/2+3/2):=by
      rw [← rpow_add ht0];congr 1;ring
     rw [← ht_eq];ring
 have hoff_diff:∀ (m:ℕ) (L:List R3),
   ∃ terms:List (R3 × List R3),
    DifferentiableOn ℝ (offDiag m L h) (ball x₀ (5/4)) ∧
    ∀ x ∈ ball x₀ (5/4), ∀ v:R3,
     fderiv ℝ (offDiag m L h) x v =
      (terms.map fun p => inner ℝ p.1 v*offDiag m p.2 h x).sum -
       (1/2:ℝ)*offDiag (m+1) (v :: L) h x:=fun m L => by
  obtain ⟨terms,hterms,hlen⟩:=polyProd_hasFDeriv L
  have hLp_nn:∀ L':List R3, 0 ≤ (L'.map norm).prod:=fun L' =>
   List.prod_nonneg fun r hr => by obtain ⟨u,_,rfl⟩:=mem_map.mp hr;exact norm_nonneg u
  let dF:ℝ → R3 → R3 → R3 →L[ℝ] ℝ:=fun t z y =>
   (exp (-‖z - y‖^2/(4*t))*h y) •
    ((terms.map fun p => (h_12 p.2 (z - y)) • innerSL ℝ p.1).sum -
     (h_12 L (z - y)/(2*t)) • innerSL ℝ (z - y))
  have hdF_bd:∀ {t:ℝ}, 0 < t → ∀ z ∈ ball x₀ (5/4), ∀ y:R3,
    ‖dF t z y‖ ≤
     (((terms.map fun p => (p.2.map norm).prod*‖p.1‖ *
      (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))).sum +
      (L.map norm).prod/(2*t) *
       (2^(L.length+1)*((L.length+1).factorial:ℝ)*(288*t)^(((L.length+1:ℕ):ℝ)/2))) *
      M*exp (-(1:ℝ)/(128*t)))*exp (-‖x₀ - y‖^2/(576*t)):=fun {t} ht z hz y => by
   have hts_nn:0 ≤ (terms.map fun p => (p.2.map norm).prod*‖p.1‖ *
     (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))).sum :=
    List.sum_nonneg fun r hr => by
     obtain ⟨p,_,rfl⟩:=mem_map.mp hr
     exact mul_nonneg (mul_nonneg (hLp_nn p.2) (norm_nonneg p.1)) (by positivity)
   by_cases hy:y ∈ ball x₀ (3/2)
   ·
    dsimp [dF];rw [hh_zero y hy,mul_zero,zero_smul,norm_zero]
    have:=hLp_nn L;positivity
   ·
    dsimp [dF]
    rw [norm_smul,norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    have hsub_le:‖(terms.map fun p => (h_12 p.2 (z - y)) • innerSL ℝ p.1).sum -
      (h_12 L (z - y)/(2*t)) • innerSL ℝ (z - y)‖ ≤
      (terms.map fun p => (p.2.map norm).prod*‖p.1‖*‖z - y‖^p.2.length).sum +
       (L.map norm).prod/(2*t)*‖z - y‖^(L.length+1):=by
     refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
     ·
      have hsum_le:∀ ts:List (R3 × List R3),
        ‖(ts.map fun p => (h_12 p.2 (z - y)) • innerSL ℝ p.1).sum‖ ≤
        (ts.map fun p => (p.2.map norm).prod*‖p.1‖*‖z - y‖^p.2.length).sum:=fun ts => by
       induction ts with
       | nil => simp
       | cons p ts iht =>
        simp only [map_cons,sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ iht)
        rw [norm_smul,norm_eq_abs,norm_innerSL]
        calc
         |h_12 p.2 (z - y)| * ‖p.1‖ ≤ ((p.2.map norm).prod*‖z - y‖^p.2.length)*‖p.1‖ :=
          mul_le_mul_of_nonneg_right (polyProd_abs_le p.2 _) (norm_nonneg _)
         _ = (p.2.map norm).prod*‖p.1‖*‖z - y‖^p.2.length:=by ring
      exact hsum_le terms
     ·
      rw [norm_smul,norm_eq_abs,abs_div,abs_of_pos (by positivity:0 < 2*t),norm_innerSL,pow_succ]
      calc
       |h_12 L (z - y)| / (2*t)*‖z - y‖
        ≤ ((L.map norm).prod*‖z - y‖^L.length)/(2*t)*‖z - y‖ :=
         mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (polyProd_abs_le L _) (by positivity)) (norm_nonneg _)
       _ = (L.map norm).prod/(2*t)*(‖z - y‖^L.length*‖z - y‖):=by ring
    have hdom_sum:∀ ts:List (R3 × List R3),
      exp (-‖z - y‖^2/(4*t))*(ts.map fun p => (p.2.map norm).prod*‖p.1‖*‖z - y‖^p.2.length).sum ≤
      (ts.map fun p => (p.2.map norm).prod*‖p.1‖ *
       (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))).sum *
       exp (-(1:ℝ)/(128*t))*exp (-‖x₀ - y‖^2/(576*t)):=fun ts => by
     induction ts with
     | nil => simp
     | cons p ts iht =>
      simp only [map_cons,sum_cons,mul_add,add_mul]
      refine add_le_add ?_ iht
      have hd:=offDiag_dom_y p.2.length ht hz hy
      calc
       exp (-‖z - y‖^2/(4*t))*((p.2.map norm).prod*‖p.1‖*‖z - y‖^p.2.length)
        = (p.2.map norm).prod*‖p.1‖*(‖z - y‖^p.2.length*exp (-‖z - y‖^2/(4*t))):=by ring
       _ ≤ (p.2.map norm).prod*‖p.1‖ *
          ((2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2) *
           exp (-(1:ℝ)/(128*t)))*exp (-‖x₀ - y‖^2/(576*t))) :=
         mul_le_mul_of_nonneg_left hd (mul_nonneg (hLp_nn p.2) (norm_nonneg p.1))
       _ = _:=by ring
    have hdom_sec:exp (-‖z - y‖^2/(4*t))*((L.map norm).prod/(2*t)*‖z - y‖^(L.length+1)) ≤
      ((L.map norm).prod/(2*t)*(2^(L.length+1)*((L.length+1).factorial:ℝ) *
       (288*t)^(((L.length+1:ℕ):ℝ)/2))) *
       exp (-(1:ℝ)/(128*t))*exp (-‖x₀ - y‖^2/(576*t)):=by
     have hd:=offDiag_dom_y (L.length+1) ht hz hy
     calc
      exp (-‖z - y‖^2/(4*t))*((L.map norm).prod/(2*t)*‖z - y‖^(L.length+1))
       = (L.map norm).prod/(2*t)*(‖z - y‖^(L.length+1)*exp (-‖z - y‖^2/(4*t))):=by ring
      _ ≤ (L.map norm).prod/(2*t) *
         ((2^(L.length+1)*((L.length+1).factorial:ℝ)*(288*t)^(((L.length+1:ℕ):ℝ)/2) *
          exp (-(1:ℝ)/(128*t)))*exp (-‖x₀ - y‖^2/(576*t))) :=
        mul_le_mul_of_nonneg_left hd (div_nonneg (hLp_nn L) (by positivity))
      _ = _:=by ring
    have hstep:=mul_le_mul (mul_le_mul_of_nonneg_left (hh_bd y) (exp_pos (-‖z - y‖^2/(4*t))).le) hsub_le (norm_nonneg _) (by positivity)
    have hcomb:=add_le_add (hdom_sum terms) hdom_sec
    calc
     exp (-‖z - y‖^2/(4*t)) * |h y| * ‖_‖
      ≤ exp (-‖z - y‖^2/(4*t))*M*_:=hstep
     _ = M*(exp (-‖z - y‖^2/(4*t))*_+exp (-‖z - y‖^2/(4*t))*_):=by ring
     _ ≤ M*_:=mul_le_mul_of_nonneg_left hcomb hM
     _ = _:=by ring
  have hy_diff:∀ {t:ℝ}, 0 < t → ∀ x ∈ ball x₀ (5/4),
    Integrable (fun y:R3 => dF t x y) volume ∧
    HasFDerivAt (fun z:R3 => ∫ y:R3, h_12 L (z - y)*exp (-‖z - y‖^2/(4*t))*h y)
     (∫ y:R3, dF t x y) x:=fun {t} ht x hx => by
   let ε:ℝ:=(5/4 - ‖x - x₀‖)/2
   have hx_lt:‖x - x₀‖ < 5/4:=by simpa [mem_ball,dist_eq_norm] using hx
   have hε:0 < ε:=by dsimp [ε];linarith
   have hball_sub:ball x ε ⊆ ball x₀ (5/4):=fun z hz => by
    rw [mem_ball,dist_eq_norm] at hz ⊢
    have h1:‖z - x₀‖ ≤ ‖z - x‖+‖x - x₀‖:=by
     have heq:(z - x)+(x - x₀) = z - x₀:=by abel
     simpa [heq] using norm_add_le (z - x) (x - x₀)
    dsimp [ε] at hz;linarith
   have hsum_cont:Continuous (fun y:R3 => (terms.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum):=by
    have:∀ ts:List (R3 × List R3), Continuous (fun y:R3 => (ts.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum):=fun ts => by
     induction ts with
     | nil => simpa using continuous_const
     | cons p ts iht =>
      simp only [map_cons,sum_cons]
      exact (((hpoly_cont p.2).comp (continuous_const.sub continuous_id)).smul continuous_const).add iht
    exact this terms
   have hdF_m:AEStronglyMeasurable (fun y:R3 => dF t x y) volume:=by
    have h1:AEStronglyMeasurable (fun y:R3 => exp (-‖x - y‖^2/(4*t))*h y) volume :=
     (continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)).aestronglyMeasurable.mul hh_m
    have h2:Continuous (fun y:R3 => (terms.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum -
      (h_12 L (x - y)/(2*t)) • innerSL ℝ (x - y)) :=
     hsum_cont.sub ((((hpoly_cont L).comp (continuous_const.sub continuous_id)).div_const _).smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)))
    exact h1.smul h2.aestronglyMeasurable
   have hm_z:∀ z:R3, AEStronglyMeasurable (fun y:R3 => h_12 L (z - y)*exp (-‖z - y‖^2/(4*t))*h y) volume:=fun z =>
    ((((hpoly_cont L).comp (continuous_const.sub continuous_id)).mul
     (continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _))).aestronglyMeasurable).mul hh_m
   refine ⟨((hgauss_int ht).1.const_mul _).mono' hdF_m (ae_of_all _ fun y => hdF_bd ht x hx y),?_⟩
   refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun z y => h_12 L (z - y)*exp (-‖z - y‖^2/(4*t))*h y)
    (F':=fun z y => dF t z y)
    (s:=ball x ε) (ball_mem_nhds x hε)
    (Eventually.of_forall hm_z)
    (hinner_int L ht x hx).1
    hdF_m
    (ae_of_all _ fun y z hz => hdF_bd ht z (hball_sub hz) y)
    ((hgauss_int ht).1.const_mul _)
    (ae_of_all _ fun y z _ => by
     have hd1:=(hterms (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
     have hd_exp:HasFDerivAt (fun w:R3 => exp (-‖w - y‖^2/(4*t)))
       ((-(exp (-‖z - y‖^2/(4*t))/(2*t))) • innerSL ℝ (z - y)) z:=by
      have hsq:HasFDerivAt (fun w:R3 => ‖w - y‖^2) ((2:ℝ) • innerSL ℝ (z - y)) z:=by
       have h1:=(hasFDerivAt_norm_sq_R3 (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
       refine h1.congr_fderiv ?_
       ext v;simp [innerSL_apply_apply]
      have h2:HasFDerivAt (fun w:R3 => exp (-‖w - y‖^2/(4*t))) _ z :=
       (((hsq.neg).mul_const ((4*t)⁻¹)).exp).congr_of_eventuallyEq
        (Eventually.of_forall fun w => by dsimp only [Function.comp_def,Pi.neg_apply];congr 1)
      refine h2.congr_fderiv ?_
      ext v;simp only [smul_apply,neg_apply,Pi.neg_apply,smul_eq_mul,innerSL_apply_apply]
      rw [show -‖z - y‖^2*(4*t)⁻¹ = -‖z - y‖^2/(4*t) by rw [div_eq_mul_inv]];ring
     refine ((hd1.mul hd_exp).mul_const (h y)).congr_fderiv ?_
     ext v;dsimp [dF]
     simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply];ring)
  let g_t:ℝ → R3 → ℝ:=fun t z => t^(-(m:ℝ) - 2)*exp (-t) *
   ∫ y:R3, h_12 L (z - y)*exp (-‖z - y‖^2/(4*t))*h y
  let dg_t:ℝ → R3 → R3 →L[ℝ] ℝ:=fun t z => (t^(-(m:ℝ) - 2)*exp (-t)) • ∫ y:R3, dF t z y
  let bound_t:ℝ → ℝ:=fun t =>
   t^(-(m:ℝ) - 2)*exp (-t) *
    ((((terms.map fun p => (p.2.map norm).prod*‖p.1‖ *
     (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))).sum +
     (L.map norm).prod/(2*t) *
      (2^(L.length+1)*((L.length+1).factorial:ℝ)*(288*t)^(((L.length+1:ℕ):ℝ)/2))) *
     M*exp (-(1:ℝ)/(128*t)))*(576*Real.pi*t)^((3:ℝ)/2))
  have hbound_t_int:IntegrableOn bound_t (Ioi 0) volume:=by
   have hterm_int:∀ (c q:ℝ), IntegrableOn (fun t:ℝ => c*(t^q*exp (-(1:ℝ)/(128*t))*exp (-t)))
     (Ioi 0) volume:=fun c q => (h_72 q).const_mul c
   have hsum_int:∀ ts:List (R3 × List R3),
     IntegrableOn (fun t:ℝ => t^(-(m:ℝ) - 2)*exp (-t) *
      ((ts.map fun p => (p.2.map norm).prod*‖p.1‖ *
       (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))).sum *
       M*exp (-(1:ℝ)/(128*t))*(576*Real.pi*t)^((3:ℝ)/2)))
      (Ioi 0) volume:=fun ts => by
    induction ts with
    | nil => simp
    | cons p ts iht =>
     have h1:IntegrableOn (fun t:ℝ => t^(-(m:ℝ) - 2)*exp (-t) *
       (((p.2.map norm).prod*‖p.1‖ *
        (2^p.2.length*(p.2.length.factorial:ℝ)*(288*t)^((p.2.length:ℝ)/2))) *
        M*exp (-(1:ℝ)/(128*t))*(576*Real.pi*t)^((3:ℝ)/2)))
       (Ioi 0) volume:=by
      refine (hterm_int ((p.2.map norm).prod*‖p.1‖*2^p.2.length*(p.2.length.factorial:ℝ) *
       (288:ℝ)^((p.2.length:ℝ)/2)*M*(576*Real.pi)^((3:ℝ)/2))
       (-(m:ℝ) - 2+(p.2.length:ℝ)/2+3/2)).congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0:0 < t:=ht
      dsimp only
      rw [mul_rpow (by norm_num) ht0.le, mul_rpow (by positivity) ht0.le,
       rpow_add ht0, rpow_add ht0];ring
     refine (h1.add iht).congr_fun (fun t _ => ?_) measurableSet_Ioi
     simp only [map_cons,sum_cons,Pi.add_apply];ring
   have hsec_int:IntegrableOn (fun t:ℝ => t^(-(m:ℝ) - 2)*exp (-t) *
     (((L.map norm).prod/(2*t)*(2^(L.length+1)*((L.length+1).factorial:ℝ) *
      (288*t)^(((L.length+1:ℕ):ℝ)/2))) *
      M*exp (-(1:ℝ)/(128*t))*(576*Real.pi*t)^((3:ℝ)/2)))
     (Ioi 0) volume:=by
    refine (hterm_int ((L.map norm).prod/2*2^(L.length+1)*((L.length+1).factorial:ℝ) *
     (288:ℝ)^(((L.length+1:ℕ):ℝ)/2)*M*(576*Real.pi)^((3:ℝ)/2))
     (-(m:ℝ) - 2 - 1+((L.length+1:ℕ):ℝ)/2+3/2)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0:0 < t:=ht
    dsimp only
    rw [mul_rpow (by norm_num) ht0.le, mul_rpow (by positivity) ht0.le,
     rpow_add ht0, rpow_add ht0, rpow_sub ht0, rpow_one]
    field_simp [ht0.ne']
   refine ((hsum_int terms).add hsec_int).congr_fun (fun t _ => ?_) measurableSet_Ioi
   dsimp only [bound_t,Pi.add_apply];ring
  have hg_int_x:∀ z ∈ ball x₀ (5/4), IntegrableOn (fun t => g_t t z) (Ioi 0) volume :=
   fun z hz => hoff_t_int m L z hz
  have hdiff_at:∀ x ∈ ball x₀ (5/4),
    IntegrableOn (fun t:ℝ => dg_t t x) (Ioi 0) volume ∧
    HasFDerivAt (offDiag m L h) (∫ t in Ioi (0:ℝ), dg_t t x) x:=by
   intro x hx
   let ε:ℝ:=(5/4 - ‖x - x₀‖)/2
   have hx_lt:‖x - x₀‖ < 5/4:=by simpa [mem_ball,dist_eq_norm] using hx
   have hε:0 < ε:=by dsimp [ε];linarith
   have hball_sub:ball x ε ⊆ ball x₀ (5/4):=fun z hz => by
    rw [mem_ball,dist_eq_norm] at hz ⊢
    have h1:‖z - x₀‖ ≤ ‖z - x‖+‖x - x₀‖:=by
     have heq:(z - x)+(x - x₀) = z - x₀:=by abel
     simpa [heq] using norm_add_le (z - x) (x - x₀)
    dsimp [ε] at hz;linarith
   have hdg_m:AEStronglyMeasurable (fun t:ℝ => dg_t t x) (volume.restrict (Ioi 0)):=by
    have hm_inner:AEStronglyMeasurable (fun t:ℝ => ∫ y:R3, dF t x y) (volume.restrict (Ioi 0)):=by
     refine AEStronglyMeasurable.integral_prod_right' (f:=fun p:ℝ × R3 => dF p.1 x p.2) ?_
     have h1:AEStronglyMeasurable (fun p:ℝ × R3 => exp (-‖x - p.2‖^2/(4*p.1)))
       (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)) :=
      (measurable_exp.comp ((((continuous_const.sub continuous_snd).norm.pow 2).neg.measurable).div
       (measurable_const.mul measurable_fst))).aestronglyMeasurable
     have h2:AEStronglyMeasurable (fun p:ℝ × R3 =>
       (terms.map fun q => (h_12 q.2 (x - p.2)) • innerSL ℝ q.1).sum -
        (h_12 L (x - p.2)/(2*p.1)) • innerSL ℝ (x - p.2))
       (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)):=by
      have hsum_m:∀ ts:List (R3 × List R3), Measurable (fun p:ℝ × R3 =>
        (ts.map fun q => (h_12 q.2 (x - p.2)) • innerSL ℝ q.1).sum):=fun ts => by
       induction ts with
       | nil => simp
       | cons q ts iht =>
        simp only [map_cons,sum_cons]
        exact ((((hpoly_cont q.2).comp (continuous_const.sub continuous_snd)).measurable).smul measurable_const).add iht
      exact ((hsum_m terms).sub
       (((((hpoly_cont L).comp (continuous_const.sub continuous_snd)).measurable).div
        (measurable_const.mul measurable_fst)).smul
        (((innerSL ℝ).continuous.comp (continuous_const.sub continuous_snd)).measurable))).aestronglyMeasurable
     exact (h1.mul hh_m.comp_snd).smul h2
    have hpref:AEStronglyMeasurable (fun t:ℝ => t^(-(m:ℝ) - 2)*exp (-t)) (volume.restrict (Ioi 0)) :=
     ((measurable_id.pow_const _).mul (measurable_exp.comp measurable_neg)).aestronglyMeasurable
    exact hpref.smul hm_inner
   have hev_m:∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun t => g_t t z) (volume.restrict (Ioi 0)):=by
    filter_upwards [ball_mem_nhds x hε] with z hz
    exact (hg_int_x z (hball_sub hz)).aestronglyMeasurable
   have hev_bd:∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball x ε, ‖dg_t t z‖ ≤ bound_t t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0:0 < t:=ht
    dsimp [dg_t,bound_t]
    rw [norm_smul,norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    calc
     ∫ y:R3, ‖dF t z y‖ ≤ ∫ y:R3, _*exp (-‖x₀ - y‖^2/(576*t)) :=
      integral_mono (hy_diff ht0 z (hball_sub hz)).1.norm ((hgauss_int ht0).1.const_mul _)
       (hdF_bd ht0 z (hball_sub hz))
     _ = _*(576*Real.pi*t)^((3:ℝ)/2):=by rw [integral_const_mul,(hgauss_int ht0).2]
   have hev_fd:∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ z ∈ ball x ε, HasFDerivAt (g_t t) (dg_t t z) z:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    exact ((hy_diff ht z (hball_sub hz)).2.const_mul (t^(-(m:ℝ) - 2)*exp (-t)))
   refine ⟨hbound_t_int.mono' hdg_m (hev_bd.mono fun t ht => ht x (mem_ball_self hε)),?_⟩
   exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun z t => g_t t z) (F':=fun z t => dg_t t z)
    (s:=ball x ε) (ball_mem_nhds x hε) hev_m (hg_int_x x hx) hdg_m hev_bd hbound_t_int hev_fd
  refine ⟨terms,fun x hx => (hdiff_at x hx).2.differentiableAt.differentiableWithinAt,fun x hx v => ?_⟩
  rw [(hdiff_at x hx).2.fderiv,integral_apply (hdiff_at x hx).1 v]
  have hpt_t:∀ t ∈ Ioi (0:ℝ), dg_t t x v =
    (terms.map fun p => inner ℝ p.1 v*(t^(-(m:ℝ) - 2)*exp (-t) *
     ∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y)).sum -
    (1/2:ℝ)*(t^(-((m+1:ℕ):ℝ) - 2)*exp (-t) *
     ∫ y:R3, h_12 (v :: L) (x - y)*exp (-‖x - y‖^2/(4*t))*h y):=fun t ht => by
   have ht0:0 < t:=ht
   dsimp [dg_t]
   rw [smul_apply,smul_eq_mul,integral_apply (hy_diff ht0 x hx).1 v]
   have hsub_y:(∫ y:R3, dF t x y v) =
     (terms.map fun p => inner ℝ p.1 v*∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y).sum -
     (1/(2*t))*∫ y:R3, h_12 (v :: L) (x - y)*exp (-‖x - y‖^2/(4*t))*h y:=by
    have hsum_y:∀ ts:List (R3 × List R3),
      Integrable (fun y:R3 => (exp (-‖x - y‖^2/(4*t))*h y) *
       ((ts.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum) v) volume ∧
      (∫ y:R3, (exp (-‖x - y‖^2/(4*t))*h y) *
       ((ts.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum) v) =
      (ts.map fun p => inner ℝ p.1 v *
       ∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y).sum:=fun ts => by
     induction ts with
     | nil => simp
     | cons p ts iht =>
      simp only [map_cons,sum_cons,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,mul_add]
      have hi1:Integrable (fun y:R3 => (exp (-‖x - y‖^2/(4*t))*h y) *
        (h_12 p.2 (x - y)*inner ℝ p.1 v)) volume :=
       ((hinner_int p.2 ht0 x hx).1.const_mul (inner ℝ p.1 v)).congr (ae_of_all _ fun y => by ring)
      refine ⟨hi1.add iht.1,?_⟩
      rw [integral_add hi1 iht.1,iht.2];congr 1
      rw [← integral_const_mul];exact integral_congr_ae (ae_of_all _ fun y => by ring)
    have hi2:Integrable (fun y:R3 => (exp (-‖x - y‖^2/(4*t))*h y) *
      ((h_12 L (x - y)/(2*t))*inner ℝ (x - y) v)) volume :=
     ((hinner_int (v :: L) ht0 x hx).1.const_mul (1/(2*t))).congr (ae_of_all _ fun y => by
      simp only [h_12,map_cons,prod_cons];ring)
    have hrew:(fun y:R3 => dF t x y v) = fun y =>
      (exp (-‖x - y‖^2/(4*t))*h y)*((terms.map fun p => (h_12 p.2 (x - y)) • innerSL ℝ p.1).sum) v -
      (exp (-‖x - y‖^2/(4*t))*h y)*((h_12 L (x - y)/(2*t))*inner ℝ (x - y) v):=by
     ext y;dsimp [dF]
     simp only [smul_apply,sub_apply,smul_eq_mul,innerSL_apply_apply];ring
    rw [hrew,integral_sub (hsum_y terms).1 hi2,(hsum_y terms).2];congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h_12,map_cons,prod_cons];ring
   rw [hsub_y,mul_sub]
   have hmul_sum:∀ ts:List (R3 × List R3),
     (t^(-(m:ℝ) - 2)*exp (-t)) *
      (ts.map fun p => inner ℝ p.1 v*∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y).sum =
     (ts.map fun p => inner ℝ p.1 v*(t^(-(m:ℝ) - 2)*exp (-t) *
      ∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y)).sum:=fun ts => by
    induction ts with
    | nil => simp
    | cons p ts iht => simp only [map_cons,sum_cons,mul_add,iht];ring
   rw [hmul_sum terms];congr 1
   have hpow_m:t^(-(m:ℝ) - 2)/t = t^(-((m+1:ℕ):ℝ) - 2):=by
    rw [div_eq_mul_inv,← rpow_neg_one t,← rpow_add ht0];congr 1;push_cast;ring
   let Jv:ℝ:=∫ y:R3, h_12 (v :: L) (x - y)*exp (-‖x - y‖^2/(4*t))*h y
   calc
    t^(-(m:ℝ) - 2)*exp (-t)*((1/(2*t))*Jv)
     = (1/2:ℝ)*((t^(-(m:ℝ) - 2)/t)*exp (-t)*Jv):=by ring
    _ = (1/2:ℝ)*(t^(-((m+1:ℕ):ℝ) - 2)*exp (-t)*Jv):=by rw [hpow_m]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt_t]
  have hsum_t:∀ ts:List (R3 × List R3),
    IntegrableOn (fun t:ℝ => (ts.map fun p => inner ℝ p.1 v*(t^(-(m:ℝ) - 2)*exp (-t) *
     ∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y)).sum) (Ioi 0) volume ∧
    (∫ t in Ioi (0:ℝ), (ts.map fun p => inner ℝ p.1 v*(t^(-(m:ℝ) - 2)*exp (-t) *
     ∫ y:R3, h_12 p.2 (x - y)*exp (-‖x - y‖^2/(4*t))*h y)).sum) =
    (ts.map fun p => inner ℝ p.1 v*offDiag m p.2 h x).sum:=fun ts => by
   induction ts with
   | nil => simp
   | cons p ts iht =>
    simp only [map_cons,sum_cons]
    have hi_p:=(hoff_t_int m p.2 x hx).const_mul (inner ℝ p.1 v)
    refine ⟨hi_p.add iht.1,?_⟩
    rw [integral_add hi_p iht.1,integral_const_mul,iht.2];rfl
  have hi_sec:=(hoff_t_int (m+1) (v :: L) x hx).const_mul (1/2:ℝ)
  rw [integral_sub (hsum_t terms).1 hi_sec,(hsum_t terms).2,integral_const_mul];rfl
 have hsub1:ball x₀ 1 ⊆ ball x₀ (5/4):=ball_subset_ball (by norm_num)
 intro k
 induction k with
 | zero =>
  intro m L
  obtain ⟨terms,hdiff,hfd⟩:=hoff_diff m L
  refine localCHolder_mono hsub1 (h_59 isOpen_ball hdiff fun v => ?_)
  have hcont_sum:∀ ts:List (R3 × List R3),
    ContinuousOn (fun x:R3 => (ts.map fun p => inner ℝ p.1 v*offDiag m p.2 h x).sum) (ball x₀ (5/4)):=fun ts => by
   induction ts with
   | nil => simpa using continuousOn_const
   | cons p ts iht =>
    simp only [map_cons,sum_cons]
    obtain ⟨_,hdp,_⟩:=hoff_diff m p.2
    exact (continuousOn_const.mul hdp.continuousOn).add iht
  obtain ⟨_,hd_sec,_⟩:=hoff_diff (m+1) (v :: L)
  exact ((hcont_sum terms).sub (continuousOn_const.mul hd_sec.continuousOn)).congr fun x hx => hfd x hx v
 | succ k ih =>
  intro m L
  obtain ⟨terms,hdiff,hfd⟩:=hoff_diff m L
  refine ⟨hdiff.mono hsub1,fun v => ?_⟩
  have hloc_sum:∀ ts:List (R3 × List R3),
    h_14 k (ball x₀ 1) (fun x:R3 => (ts.map fun p => inner ℝ p.1 v*offDiag m p.2 h x).sum):=fun ts => by
   induction ts with
   | nil =>
    simpa using (localCHolder_of_contDiff (k:=k) (contDiff_const (c:=(0:ℝ))) |> localCHolder_mono (subset_univ _))
   | cons p ts iht =>
    simp only [map_cons,sum_cons]
    exact h_77 isOpen_ball (h_53 isOpen_ball _ (ih m p.2)) iht
  have hcomb:h_14 k (ball x₀ 1) (fun x:R3 =>
    (terms.map fun p => inner ℝ p.1 v*offDiag m p.2 h x).sum +
    (-(1/2:ℝ))*offDiag (m+1) (v :: L) h x) :=
   h_77 isOpen_ball (hloc_sum terms) (h_53 isOpen_ball _ (ih (m+1) (v :: L)))
  exact h_38 isOpen_ball (fun x hx => by rw [hfd x (hsub1 hx) v];ring) hcomb
private lemma besselConv_offDiag_localCHolder {x₀:R3} {h:R3 → ℝ} {M:ℝ} (hM:0 ≤ M)
  (hh_m:AEStronglyMeasurable h volume) (hh_bd:∀ y:R3, |h y| ≤ M)
  (hh_zero:∀ y ∈ ball x₀ (3/2), h y = 0) (k:ℕ) :
  h_14 k (ball x₀ 1) (h_10 h):=by
 have heq:∀ x ∈ ball x₀ 1,
   h_10 h x = ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2))*offDiag 0 [] h x:=fun x hx => by
  have hx5:x ∈ ball x₀ (5/4):=ball_subset_ball (by norm_num) hx
  let F:ℝ → R3 → ℝ:=fun t y => t^(-(0:ℝ) - 2)*exp (-t) *
   (h_12 [] (x - y)*exp (-‖x - y‖^2/(4*t))*h y)
  have hF_m:AEStronglyMeasurable (Function.uncurry F) (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)):=by
   have h1:AEStronglyMeasurable (fun p:ℝ × R3 => p.1^(-(0:ℝ) - 2)*exp (-p.1) *
     exp (-‖x - p.2‖^2/(4*p.1))) (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)) :=
    (((measurable_fst.pow_const _).mul (measurable_exp.comp measurable_fst.neg)).mul
     (measurable_exp.comp ((((continuous_const.sub continuous_snd).norm.pow 2).neg.measurable).div
      (measurable_const.mul measurable_fst)))).aestronglyMeasurable
   exact (h1.mul hh_m.comp_snd).congr (ae_of_all _ fun p => by
    dsimp [Function.uncurry,F,h_12];rw [map_nil,prod_nil,one_mul];ring)
  have hF_int:Integrable (Function.uncurry F) (((volume:Measure ℝ).restrict (Ioi 0)).prod (volume:Measure R3)):=by
   rw [integrable_prod_iff hF_m]
   have hdom_t:∀ t ∈ Ioi (0:ℝ),
     Integrable (fun y:R3 => F t y) volume ∧
     ∫ y:R3, ‖F t y‖ ≤ (M*(576*Real.pi)^((3:ℝ)/2)) *
      (t^(-(1:ℝ)/2)*exp (-(1:ℝ)/(128*t))*exp (-t)):=fun t ht => by
    have ht0:0 < t:=ht
    have hg_eq:∀ y:R3, exp (-‖x₀ - y‖^2/(576*t)) =
      (576*Real.pi*t)^((3:ℝ)/2)*heatK (144*t) (x₀ - y):=fun y => by
     dsimp [heatK];rw [show 4*Real.pi*(144*t) = 576*Real.pi*t by ring,
      show 4*(144*t) = 576*t by ring, ← mul_assoc, ← rpow_add (by positivity),
      show (3:ℝ)/2 + -(3:ℝ)/2 = 0 by ring, Real.rpow_zero, one_mul]
    have hgi:Integrable (fun y:R3 => exp (-‖x₀ - y‖^2/(576*t))) volume :=
     (((h_5 (t:=144*t) (by positivity)).comp_sub_left x₀).const_mul _).congr
      (ae_of_all _ fun y => (hg_eq y).symm)
    have hpt:∀ y:R3, ‖F t y‖ ≤
      (M*t^(-(0:ℝ) - 2)*exp (-t)*exp (-(1:ℝ)/(128*t))) *
       exp (-‖x₀ - y‖^2/(576*t)):=fun y => by
     by_cases hy:y ∈ ball x₀ (3/2)
     · dsimp only [F];rw [hh_zero y hy,mul_zero,mul_zero,norm_zero];positivity
     ·
      dsimp only [F,h_12]
      rw [map_nil, prod_nil, one_mul, norm_eq_abs, abs_mul, abs_mul, abs_mul,
       abs_of_pos (rpow_pos_of_pos ht0 _), abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have hd0:=offDiag_dom_y 0 ht0 hx5 hy
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, zero_div, Real.rpow_zero,
       one_mul, mul_one] at hd0
      calc
       t^(-(0:ℝ) - 2)*exp (-t)*(exp (-‖x - y‖^2/(4*t)) * |h y|)
        ≤ t^(-(0:ℝ) - 2)*exp (-t) *
          ((exp (-(1:ℝ)/(128*t))*exp (-‖x₀ - y‖^2/(576*t)))*M) :=
         mul_le_mul_of_nonneg_left (mul_le_mul hd0 (hh_bd y) (abs_nonneg _) (by positivity)) (by positivity)
       _ = _:=by ring
    have hm_y:AEStronglyMeasurable (fun y:R3 => F t y) volume:=by
     have hc:Continuous (fun y:R3 => (t^(-(0:ℝ) - 2)*exp (-t))*exp (-‖x - y‖^2/(4*t))) :=
      continuous_const.mul (continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _))
     exact (hc.aestronglyMeasurable.mul hh_m).congr (ae_of_all _ fun y => by
      dsimp [F,h_12];rw [map_nil,prod_nil,one_mul];ring)
    have hi_y:=(hgi.const_mul _).mono' hm_y (ae_of_all _ hpt)
    refine ⟨hi_y,?_⟩
    calc
     ∫ y:R3, ‖F t y‖
      ≤ ∫ y:R3, (M*t^(-(0:ℝ) - 2)*exp (-t)*exp (-(1:ℝ)/(128*t))) *
        exp (-‖x₀ - y‖^2/(576*t)):=integral_mono hi_y.norm (hgi.const_mul _) hpt
     _ = (M*t^(-(0:ℝ) - 2)*exp (-t)*exp (-(1:ℝ)/(128*t))) *
        (576*Real.pi*t)^((3:ℝ)/2):=by
       rw [integral_const_mul]
       congr 1
       rw [show (fun y:R3 => exp (-‖x₀ - y‖^2/(576*t))) =
         fun y => (576*Real.pi*t)^((3:ℝ)/2)*heatK (144*t) (x₀ - y) from funext hg_eq,
        integral_const_mul, (h_3 x₀).integral_comp
         (MeasurableEquiv.subLeft x₀).measurableEmbedding (heatK (144*t)), h_29 (t:=144*t) (by positivity), mul_one]
     _ = (M*(576*Real.pi)^((3:ℝ)/2)) *
        (t^(-(1:ℝ)/2)*exp (-(1:ℝ)/(128*t))*exp (-t)):=by
       rw [mul_rpow (by positivity) ht0.le]
       have ht_comb:t^(-(0:ℝ) - 2)*t^((3:ℝ)/2) = t^(-(1:ℝ)/2):=by
        rw [← rpow_add ht0];norm_num
       calc
        M*t^(-(0:ℝ) - 2)*exp (-t)*exp (-(1:ℝ)/(128*t)) *
          ((576*Real.pi)^((3:ℝ)/2)*t^((3:ℝ)/2))
         = (M*(576*Real.pi)^((3:ℝ)/2)) *
           ((t^(-(0:ℝ) - 2)*t^((3:ℝ)/2))*exp (-(1:ℝ)/(128*t))*exp (-t)):=by ring
        _ = _:=by rw [ht_comb]
   refine ⟨?_,?_⟩
   · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact (hdom_t t ht).1
   ·
    refine ((h_72 (-(1:ℝ)/2)).const_mul (M*(576*Real.pi)^((3:ℝ)/2))).mono'
     hF_m.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hdom_t t ht).2
  have hswap:=integral_integral_swap hF_int
  dsimp [h_10,offDiag]
  rw [← integral_const_mul]
  have hpt_y:∀ y:R3, h_4 1 (x - y)*h y =
    ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2))*∫ t in Ioi (0:ℝ), F t y:=fun y => by
   dsimp [h_4,heatK,F,h_12]
   rw [mul_assoc,← integral_mul_const,mul_assoc]
   congr 1;rw [← integral_const_mul]
   refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   have ht0:0 < t:=ht
   rw [map_nil,prod_nil,one_mul,mul_rpow (by positivity) ht0.le]
   have ht_eq:t^((1:ℝ)/2 - 1)*t^(-(3:ℝ)/2) = t^(-(0:ℝ) - 2):=by
    rw [← rpow_add ht0];norm_num
   calc
    t^((1:ℝ)/2 - 1)*exp (-t)*((4*Real.pi)^(-(3:ℝ)/2)*t^(-(3:ℝ)/2) *
      exp (-‖x - y‖^2/(4*t)))*h y
     = (4*Real.pi)^(-(3:ℝ)/2)*((t^((1:ℝ)/2 - 1)*t^(-(3:ℝ)/2)) *
       exp (-t)*(exp (-‖x - y‖^2/(4*t))*h y)):=by ring
    _ = _:=by rw [ht_eq]
  calc
   ∫ y:R3, h_4 1 (x - y)*h y
    = ∫ y:R3, ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2))*∫ t in Ioi (0:ℝ), F t y :=
     integral_congr_ae (ae_of_all _ hpt_y)
   _ = ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2))*∫ y:R3, ∫ t in Ioi (0:ℝ), F t y :=
     integral_const_mul _ _
   _ = ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2))*∫ t in Ioi (0:ℝ), ∫ y:R3, F t y:=by
     rw [← hswap]
   _ = ∫ t in Ioi (0:ℝ), ((Gamma ((1:ℝ)/2))⁻¹*(4*Real.pi)^(-(3:ℝ)/2)) *
      (t^(-((0:ℕ):ℝ) - 2)*exp (-t)*∫ y:R3, h_12 [] (x - y)*exp (-‖x - y‖^2/(4*t))*h y):=by
     rw [integral_const_mul]
     congr 1;refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
     dsimp [F];simp only [Nat.cast_zero];rw [integral_const_mul]
 exact h_38 isOpen_ball (fun x hx => (heq x hx).symm)
  (h_53 isOpen_ball _ (offDiag_localCHolder hM hh_m hh_bd hh_zero k 0 []))
end OMA.P_mo_233872
theorem OMA.solution:type_of% @OMA.S_mo_233872.main:=by
 open OMA.S_mo_233872 OMA.P_mo_233872 MeasureTheory in
 obtain ⟨fc, fcRad, f0, M, hM_pos, hf0_H, hf0_ne, hf0_52, hf0_E, hf0_fc_ae,
  hfc_rad, hfcRad_pos, hfcRad_anti, hfc_bd, hfc_eq, ⟨Ch,hCh_nn,hfc_hol⟩⟩:=exists_canonical_minimizer
 have hfc_cont:Continuous fc:=by
  rw [Metric.continuous_iff]
  intro x ε hε
  let K:ℝ:=Ch+1
  have hK_pos:0 < K:=by dsimp [K];linarith
  refine ⟨(ε/K)^2,by positivity,fun y hy => ?_⟩
  rw [Real.dist_eq]
  calc
   |fc y - fc x| ≤ Ch*‖y - x‖^((1:ℝ)/2):=hfc_hol y x
   _ ≤ K*‖y - x‖^((1:ℝ)/2):=mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (Real.rpow_nonneg (norm_nonneg _) _)
   _ < K*((ε/K)^2)^((1:ℝ)/2) :=
     mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hy) (by norm_num)) hK_pos
   _ = ε:=by
     rw [← Real.rpow_natCast (ε/K) 2, ← Real.rpow_mul (by positivity),
      show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num, Real.rpow_one]
     field_simp [hK_pos.ne']
 have hpow32_smooth:ContDiffOn ℝ (⊤:ℕ∞) (fun t:ℝ => t^((3:ℝ)/2)) (Set.Ioi 0) :=
  fun t ht => (contDiffAt_id.rpow_const_of_ne (Set.mem_Ioi.mp ht).ne').contDiffWithinAt
 have hfc_local:∀ k:ℕ, h_14 k Set.univ fc:=fun k => by
  induction k with
  | zero => exact ⟨hfc_cont.continuousOn, fun _ _ _ => ⟨Ch,hCh_nn,fun x _ y _ => hfc_hol x y⟩⟩
  | succ k ih =>
   refine localCHolder_univ_of_forall_ball fun x₀ => ?_
   let B:ContDiffBump x₀:=⟨3/2,2,by norm_num,by norm_num⟩
   let w:R3 → ℝ:=fun y => B y*(fc y)^((3:ℝ)/2)
   let h:R3 → ℝ:=fun y => (1 - B y)*(fc y)^((3:ℝ)/2)
   have hpow_loc:h_14 k Set.univ (fun y => (fc y)^((3:ℝ)/2)) :=
    localCHolder_comp_pos isOpen_univ ih (fun y _ => (hfc_bd y).1) hpow32_smooth
   have hw_loc:h_14 k Set.univ w :=
    localCHolder_mul isOpen_univ (localCHolder_of_contDiff B.contDiff) hpow_loc
   have hw_supp:HasCompactSupport w:=B.hasCompactSupport.mul_right
   have hbw_loc:h_14 (k+1) (Metric.ball x₀ 1) (h_10 w) :=
    localCHolder_mono (Set.subset_univ _) (besselConv_localCHolder_succ hw_supp hw_loc)
   have hh_cont:Continuous h :=
    (continuous_const.sub B.continuous).mul ((Real.continuous_rpow_const (by norm_num)).comp hfc_cont)
   have hh_bd:∀ y:R3, |h y| ≤ M^((3:ℝ)/2):=fun y => by
    dsimp [h]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr B.le_one),
     abs_of_nonneg (Real.rpow_nonneg (hfc_bd y).1.le _)]
    have h1:1 - B y ≤ 1:=by linarith [B.nonneg (x:=y)]
    have h2:(fc y)^((3:ℝ)/2) ≤ M^((3:ℝ)/2) :=
     Real.rpow_le_rpow (hfc_bd y).1.le (hfc_bd y).2 (by norm_num)
    calc
     (1 - B y)*(fc y)^((3:ℝ)/2) ≤ 1*M^((3:ℝ)/2) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (hfc_bd y).1.le _) zero_le_one
     _ = M^((3:ℝ)/2):=one_mul _
   have hh_zero:∀ y ∈ Metric.ball x₀ (3/2), h y = 0:=fun y hy => by
    dsimp [h];rw [B.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),sub_self,zero_mul]
   have hbh_loc:h_14 (k+1) (Metric.ball x₀ 1) (h_10 h) :=
    besselConv_offDiag_localCHolder (Real.rpow_nonneg hM_pos.le _) hh_cont.aestronglyMeasurable hh_bd hh_zero (k+1)
   have hsplit:∀ x:R3, fc x = sobolevInf*(h_10 w x+h_10 h x):=fun x => by
    rw [hfc_eq x];congr 1
    dsimp [h_10]
    have hi_w:Integrable (fun y:R3 => h_4 1 (x - y)*w y) volume:=by
     refine (((h_11 zero_lt_one).comp_sub_left x).const_mul (M^((3:ℝ)/2))).mono'
      ((((h_11 zero_lt_one).comp_sub_left x).aestronglyMeasurable).mul
       (B.continuous.mul ((Real.continuous_rpow_const (by norm_num)).comp hfc_cont)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h_18 zero_lt_one _)]
     have hw_le : |w y| ≤ M^((3:ℝ)/2):=by
      dsimp [w];rw [abs_mul,abs_of_nonneg B.nonneg,abs_of_nonneg (Real.rpow_nonneg (hfc_bd y).1.le _)]
      calc
       B y*(fc y)^((3:ℝ)/2) ≤ 1*M^((3:ℝ)/2) :=
        mul_le_mul B.le_one (Real.rpow_le_rpow (hfc_bd y).1.le (hfc_bd y).2 (by norm_num))
         (Real.rpow_nonneg (hfc_bd y).1.le _) zero_le_one
       _ = M^((3:ℝ)/2):=one_mul _
     exact (mul_le_mul_of_nonneg_left hw_le (h_18 zero_lt_one _)).trans (le_of_eq (mul_comm _ _))
    have hi_h:Integrable (fun y:R3 => h_4 1 (x - y)*h y) volume:=by
     refine (((h_11 zero_lt_one).comp_sub_left x).const_mul (M^((3:ℝ)/2))).mono'
      ((((h_11 zero_lt_one).comp_sub_left x).aestronglyMeasurable).mul hh_cont.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h_18 zero_lt_one _)]
     exact (mul_le_mul_of_nonneg_left (hh_bd y) (h_18 zero_lt_one _)).trans (le_of_eq (mul_comm _ _))
    rw [← integral_add hi_w hi_h]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp [w,h];ring
   exact h_38 Metric.isOpen_ball (fun x _ => (hsplit x).symm)
    (h_53 Metric.isOpen_ball _ (h_77 Metric.isOpen_ball hbw_loc hbh_loc))
 have hfc_smooth:ContDiff ℝ (⊤:ℕ∞) fc :=
  contDiff_infty.mpr fun k => h_67 (hfc_local k)
 have h2:MemLp (fun x:R3 => (fc x:ℂ)) 2 volume:=(Lp.memLp f0).ae_eq hf0_fc_ae
 have hfLp_eq:h2.toLp (fun x:R3 => (fc x:ℂ)) = f0 :=
  Lp.ext ((MemLp.coeFn_toLp h2).trans hf0_fc_ae.symm)
 refine ⟨fc,fcRad,hfc_smooth,hfc_rad,hfcRad_pos,hfcRad_anti,h2,?_⟩
 dsimp only
 rw [hfLp_eq,hf0_E,hf0_52,div_one]
 exact ⟨hf0_H,hf0_ne,h_34,rfl⟩
