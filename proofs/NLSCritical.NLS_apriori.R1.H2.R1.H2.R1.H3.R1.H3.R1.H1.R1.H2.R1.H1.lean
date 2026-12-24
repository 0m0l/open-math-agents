import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1`
(Killip-Visan 2012, Proposition 3.2 at `q = ∞`: double-Duhamel local mass estimate on balls).
Credit: @ssydyc2
-/

namespace OMA.EndpointStrichartz
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
private abbrev Sln:=NLSCritical.LocalSchwartzSolution
private abbrev oR:=ENNReal.ofReal
private lemma cNR (x:ℝ):‖(x:ℂ)‖=‖x‖:=Complex.norm_real x
private lemma cOR:Continuous ((↑):ℝ→ℂ):=Complex.continuous_ofReal
private lemma eOR:Continuous oR:=ENNReal.continuous_ofReal
private lemma rCE:Continuous Real.exp:=Real.continuous_exp
private lemma cCE:Continuous Complex.exp:=Complex.continuous_exp
private lemma cCC:Continuous (starRingEnd ℂ):=Complex.continuous_conj
private lemma cfC:Continuous Real.fourierChar:=Real.continuous_fourierChar
private lemma cNZ {x:ℝ}:(x:ℂ)≠0↔x≠0:=Complex.ofReal_ne_zero
private lemma nCj (z:ℂ):‖starRingEnd ℂ z‖=‖z‖:=Complex.norm_conj z
private lemma fCa (t:ℝ):(Real.fourierChar t:ℂ)=Complex.exp (↑(2*π*t)*Complex.I):=Real.fourierChar_apply t
private lemma rN {r:ℝ} (h:0 ≤ r):‖r‖=r:=Real.norm_of_nonneg h
private lemma oRm {p q:ℝ} (hp:0 ≤ p):oR (p*q)=oR p*oR q:=ENNReal.ofReal_mul hp
private lemma oRa {p q:ℝ} (hp:0 ≤ p) (hq:0 ≤ q):oR (p+q)=oR p+oR q:=ENNReal.ofReal_add hp hq
private lemma oRp {p x:ℝ} (hp:0 ≤ p) (hx:0 ≤ x):oR p^x=oR (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
private lemma oRl {p q:ℝ} (h:p ≤ q):oR p ≤ oR q:=ENNReal.ofReal_le_ofReal h
private lemma oRt {a:ℝ≥0∞} (h:a≠⊤):oR a.toReal=a:=ENNReal.ofReal_toReal h
private lemma toR {p:ℝ} (hp:0 ≤ p):(oR p).toReal=p:=ENNReal.toReal_ofReal hp
private lemma oRz:oR 0=0:=ENNReal.ofReal_zero
private lemma oR1:oR 1=1:=ENNReal.ofReal_one
private lemma oRpw {p:ℝ} (hp:0 ≤ p) (n:ℕ):oR (p^n)=oR p^n:=ENNReal.ofReal_pow hp n
private lemma oRpos {p:ℝ}:0 < oR p↔0 < p:=ENNReal.ofReal_pos
private lemma oNt {p:ℝ}:oR p≠⊤:=ENNReal.ofReal_ne_top
private lemma oRN {E:Type*} [SeminormedAddCommGroup E] (x:E):oR ‖x‖=‖x‖ₑ:=ofReal_norm x
private lemma rNN {x:ℝ} (hx:0 ≤ x) (y:ℝ):0 ≤ x^y:=Real.rpow_nonneg hx y
private lemma rLP {x y z:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hz:0 ≤ z):x^z ≤ y^z:=Real.rpow_le_rpow hx hxy hz
private lemma rP2 (x:ℝ):x^(2:ℝ)=x^2:=Real.rpow_two x
private lemma mIcc {a b:ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
private lemma mIoo {a b:ℝ}:MeasurableSet (Ioo a b):=measurableSet_Ioo
private lemma mIoc {a b:ℝ}:MeasurableSet (Ioc a b):=measurableSet_Ioc
private lemma mIoi {a:ℝ}:MeasurableSet (Ioi a):=measurableSet_Ioi
private lemma mCB {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α] {x:α} {ε:ℝ}:MeasurableSet (closedBall x ε):=measurableSet_closedBall
private lemma mLe {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a ≤ g a}:=measurableSet_le hf hg
private lemma mLt {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a < g a}:=measurableSet_lt hf hg
private lemma sEM {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
private lemma cSmd (z:Circle) (w:ℂ):z•w=(z:ℂ)*w:=by rw [Circle.smul_def,smul_eq_mul]
private lemma mFst {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.fst α β):=measurable_fst
private lemma mSnd {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.snd α β):=measurable_snd
private lemma mId {α:Type*} [MeasurableSpace α]:Measurable (@id α):=measurable_id
private lemma cFst {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.fst α β):=continuous_fst
private lemma cSnd {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.snd α β):=continuous_snd
private lemma cId {α:Type*} [TopologicalSpace α]:Continuous (@id α):=continuous_id
private lemma cN {E:Type*} [SeminormedAddCommGroup E]:Continuous (fun x:E=>‖x‖):=continuous_norm
private lemma iM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∈s) (f:α→β):s.indicator f a=f a:=Set.indicator_of_mem h f
private lemma iNM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∉s) (f:α→β):s.indicator f a=0:=Set.indicator_of_notMem h f
private lemma oF {α:Type*} {p:α→Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
private lemma nN {E:Type*} [SeminormedAddCommGroup E] (x:E):0 ≤ ‖x‖:=norm_nonneg x
private lemma nM {α:Type*} [SeminormedRing α] [NormMulClass α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
private lemma nA {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a+b‖ ≤ ‖a‖+‖b‖:=norm_add_le a b
private lemma nS {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a - b‖ ≤ ‖a‖+‖b‖:=norm_sub_le a b
private lemma sN (x:ℝ):0 ≤ x^2:=sq_nonneg x
private lemma mR {a b c:ℝ} (h:a ≤ b) (hc:0 ≤ c):a*c ≤ b*c:=mul_le_mul_of_nonneg_right h hc
private lemma mL {a b c:ℝ} (h:b ≤ c) (ha:0 ≤ a):a*b ≤ a*c:=mul_le_mul_of_nonneg_left h ha
private lemma pLP {a b:ℝ} (ha:0 ≤ a) (h:a ≤ b) (n:ℕ):a^n ≤ b^n:=pow_le_pow_left₀ ha h n
private lemma dZR {E:Type*} [SeminormedAddCommGroup E] (a:E):dist a 0=‖a‖:=dist_zero_right a
private lemma iN {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℝ} (h:∀ x,0 ≤ f x):0 ≤ ∫ x,f x ∂μ:=integral_nonneg h
private lemma iCA {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:α→E} (h:f=ᵐ[μ] g):∫ x,f x ∂μ=∫ x,g x ∂μ:=integral_congr_ae h
private lemma iInd {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f:α→E}:∫ a,s.indicator f a ∂μ=∫ a in s,f a ∂μ:=integral_indicator hs
private lemma iiIff {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {f:α→E} (hs:MeasurableSet s):Integrable (s.indicator f) μ↔IntegrableOn f s μ:=integrable_indicator_iff hs
private lemma iMN {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ} (hf:0 ≤ᵐ[μ] f) (hg:Integrable g μ) (h:f ≤ᵐ[μ] g):∫ x,f x ∂μ ≤ ∫ x,g x ∂μ:=integral_mono_of_nonneg hf hg h
private lemma oFi {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℝ} (h1:Integrable f μ) (h2:0 ≤ᵐ[μ] f):oR (∫ x,f x ∂μ)=∫⁻ x,oR (f x) ∂μ:=ofReal_integral_eq_lintegral_ofReal h1 h2
private lemma nIL {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:α→E):‖∫ x,f x ∂μ‖ ≤ ∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm f
private lemma lC {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:∀ x,f x=g x):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr h
private lemma lM {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:∀ x,f x ≤ g x):∫⁻ x,f x ∂μ ≤ ∫⁻ x,g x ∂μ:=lintegral_mono h
private lemma lCA {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:f=ᵐ[μ] g):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr_ae h
private lemma lInd {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s) (f:α→ℝ≥0∞):∫⁻ a,s.indicator f a ∂μ=∫⁻ a in s,f a ∂μ:=lintegral_indicator hs f
private lemma lSwp {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β} [SFinite μ] [SFinite ν] {f:α→β→ℝ≥0∞} (hf:AEMeasurable (uncurry f) (μ.prod ν)):∫⁻ x,∫⁻ y,f x y ∂ν ∂μ=∫⁻ y,∫⁻ x,f x y ∂μ ∂ν:=lintegral_lintegral_swap hf
private lemma cC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {b:β}:Continuous (fun _:α=>b):=continuous_const
private lemma mC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {b:β}:Measurable (fun _:α=>b):=measurable_const
private lemma iCM {α:Type*} [MeasurableSpace α] {μ:Measure α} {𝕜:Type*} [RCLike 𝕜] (c:𝕜) (f:α→𝕜):∫ x,c*f x ∂μ=c*∫ x,f x ∂μ:=integral_const_mul c f
private lemma lCM {α:Type*} [MeasurableSpace α] {μ:Measure α} (c:ℝ≥0∞) (f:α→ℝ≥0∞) (hc:c≠⊤):∫⁻ x,c*f x ∂μ=c*∫⁻ x,f x ∂μ:=lintegral_const_mul' c f hc
private lemma sLM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α→ℝ≥0∞} (hs:MeasurableSet s) (h:∀ x∈s,f x ≤ g x):∫⁻ x in s,f x ∂μ ≤ ∫⁻ x in s,g x ∂μ:=setLIntegral_mono' hs h
private lemma sIN {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f:α→ℝ} (hs:MeasurableSet s) (h:∀ x∈s,0 ≤ f x):0 ≤ ∫ x in s,f x ∂μ:=setIntegral_nonneg hs h
private lemma sIM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α→ℝ} (hf:IntegrableOn f s μ) (hg:IntegrableOn g s μ) (hs:MeasurableSet s) (h:∀ x∈s,f x ≤ g x):∫ x in s,f x ∂μ ≤ ∫ x in s,g x ∂μ:=setIntegral_mono_on hf hg hs h
private lemma aRM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s):∀ᵐ x ∂μ.restrict s,x∈s:=ae_restrict_mem hs
private lemma iOC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {C:E} (hs:μ s≠⊤):IntegrableOn (fun _:α=>C) s μ:=integrableOn_const hs
private lemma eLpR {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {f:α→E} {p:ℝ≥0∞} {μ:Measure α} (hp0:p≠0) (hp:p≠⊤):eLpNorm f p μ=(∫⁻ a,‖f a‖ₑ^p.toReal ∂μ)^(1/p.toReal):=eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open Metric
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev qa:=Lp (α:=R3) ℂ 2 (volume:Measure R3)
private abbrev FT:=Lp.fourierTransformₗᵢ R3 ℂ
def q2 (t:ℝ) (ξ:R3):ℂ :=
 Complex.exp ((-(4*π^2*t*‖ξ‖^2):ℝ)*Complex.I)
lemma qf (t:ℝ) (ξ:R3):‖q2 t ξ‖=1:=by
 unfold q2
 exact Complex.norm_exp_ofReal_mul_I _
lemma qu (t:ℝ):Measurable (q2 t):=by
 unfold q2
 exact cCE.measurable.comp ((cOR.measurable.comp ((mC.mul (cN.measurable.pow_const 2)).neg)).mul mC)
lemma qe (t:ℝ):Continuous (q2 t):=by
 unfold q2
 exact cCE.comp ((cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC)
lemma v4 (ξ:R3):q2 0 ξ=1:=by
 simp [q2]
lemma v9 (t s:ℝ) (ξ:R3) :
  q2 (t+s) ξ=q2 t ξ*q2 s ξ:=by
 simp only [q2,← Complex.exp_add]
 congr 1;push_cast;ring
lemma v6 (t:ℝ) (ξ:R3) :
  starRingEnd ℂ (q2 t ξ)=q2 (-t) ξ:=by
 simp only [q2,← Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
 push_cast;ring
lemma qn (t:ℝ) (g:qa) :
  MemLp (fun ξ=>q2 t ξ*(g:R3→ℂ) ξ) 2 volume:=by
 refine (Lp.memLp g).mono ?_ ?_
 ·exact (qu t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
 ·exact oF fun ξ=>by rw [nM,qf,one_mul]
def qc (t:ℝ):qa →ₗᵢ[ℂ] qa where
 toFun g:=(qn t g).toLp (fun ξ=>q2 t ξ*(g:R3→ℂ) ξ)
 map_add' g₁ g₂:=by
  apply Lp.ext
  filter_upwards [(qn t (g₁+g₂)).coeFn_toLp,(qn t g₁).coeFn_toLp,(qn t g₂).coeFn_toLp,Lp.coeFn_add g₁ g₂,Lp.coeFn_add ((qn t g₁).toLp _) ((qn t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
  rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
 map_smul' c g:=by
  apply Lp.ext
  filter_upwards [(qn t (c • g)).coeFn_toLp,(qn t g).coeFn_toLp,Lp.coeFn_smul c g,Lp.coeFn_smul c ((qn t g).toLp _)] with ξ h1 h2 h3 h4
  rw [h1,RingHom.id_apply,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM]
  ring
 norm_map' g:=by
  simp only [Lp.norm_def,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  refine (eLpNorm_congr_ae (qn t g).coeFn_toLp).trans ?_
  refine eLpNorm_congr_norm_ae (oF fun ξ=>?_)
  rw [nM,qf,one_mul]
lemma qk (t:ℝ) (g:qa) :
  (qc t g:R3→ℂ) =ᵐ[volume] fun ξ=>q2 t ξ*(g:R3→ℂ) ξ :=
 (qn t g).coeFn_toLp
lemma zQ (g:qa):qc 0 g=g:=by
 apply Lp.ext
 filter_upwards [qk 0 g] with ξ hξ
 rw [hξ,v4,one_mul]
lemma zR (t s:ℝ) (g:qa) :
  qc t (qc s g)=qc (t+s) g:=by
 apply Lp.ext
 filter_upwards [qk t (qc s g),qk s g,qk (t+s) g] with ξ h1 h2 h3
 rw [h1,h2,h3,v9,mul_assoc]
lemma zK (t:ℝ) (g₁ g₂:qa) :
  inner ℂ (qc t g₁) g₂=inner ℂ g₁ (qc (-t) g₂):=by
 rw [L2.inner_def,L2.inner_def]
 refine iCA ?_
 filter_upwards [qk t g₁,qk (-t) g₂] with ξ h1 h2
 rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,v6]
 ring
def q0 (t:ℝ):qa →ₗᵢ[ℂ] qa :=
 ((FT).symm.toLinearIsometry.comp (qc t)).comp
  (FT).toLinearIsometry
lemma vd (f:qa):q0 0 f=f:=by
 simp [q0,zQ]
lemma qz (t s:ℝ) (f:qa) :
  q0 t (q0 s f)=q0 (t+s) f:=by
 simp [q0,zR]
lemma qZ (t:ℝ) (f g:qa) :
  inner ℂ (q0 t f) g=inner ℂ f (q0 (-t) g):=by
 have h1:q0 t f=(FT).symm (qc t (FT f)):=rfl
 have h2:q0 (-t) g=(FT).symm (qc (-t) (FT g)):=rfl
 rw [h1,h2,← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,zK,← (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def zm (t:ℝ) (f:R3→ℂ):R3→ℂ :=
 if h:MemLp f 2 volume then (q0 t (h.toLp f):R3→ℂ) else 0
lemma wh (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 volume) :
  zm t f=(q0 t (hf.toLp f):R3→ℂ):=by
 simp [zm,hf]
lemma zw (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 volume) :
  ∫⁻ x,oR (‖zm t f x‖^2)=∫⁻ x,oR (‖f x‖^2):=by
 rw [wh t hf]
 have hnorm:‖q0 t (hf.toLp f)‖=‖hf.toLp f‖:=(q0 t).norm_map _
 have hsq:∀ g:qa,∫⁻ x,oR (‖(g:R3→ℂ) x‖^2) = oR (‖g‖^2):=fun g=>by
  have he:=Lp.norm_def g
  have h2:eLpNorm (g:R3→ℂ) 2 volume = (∫⁻ x,oR (‖(g:R3→ℂ) x‖^2))^(1 / 2:ℝ):=by
   rw [eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1
   refine lC fun x=>?_
   rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
  have hfin:eLpNorm (g:R3→ℂ) 2 volume ≠ ⊤:=Lp.eLpNorm_ne_top g
  rw [he,oRpw ENNReal.toReal_nonneg,oRt hfin,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
 rw [hsq,hnorm,← hsq]
 refine lCA ?_
 filter_upwards [hf.coeFn_toLp] with x hx
 rw [hx]
lemma qd (r:ℝ):‖(fourierChar r:ℂ)‖=1 :=
 mem_sphere_zero_iff_norm.mp (fourierChar r).2
lemma qI {f:R3→ℂ} (hf1:Integrable f volume) (hf2:MemLp f 2 volume) :
  ((FT (hf2.toLp f):qa):R3→ℂ) =ᵐ[volume] 𝓕 f:=by
 have hFf_cont:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂ hf1
 have hFf_bdd:∀ ξ,‖𝓕 f ξ‖ ≤ ∫ x,‖f x‖:=fun ξ=>by
  rw [Real.fourier_eq]
  calc
   ‖∫ x,fourierChar (-⟪x,ξ⟫_ℝ) • f x‖
    ≤ ∫ x,‖fourierChar (-⟪x,ξ⟫_ℝ) • f x‖:=nIL _
   _=∫ x,‖f x‖:=by
     refine iCA (oF fun x=>?_)
     simp [Circle.smul_def,qd]
 have hdiff_loc:LocallyIntegrable (fun ξ=>((FT (hf2.toLp f):qa):R3→ℂ) ξ - 𝓕 f ξ) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
 suffices hzero:(fun ξ=>((FT (hf2.toLp f):qa):R3→ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
  filter_upwards [hzero] with ξ hξ;exact sub_eq_zero.mp hξ
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp=>?_
 let ψ:SchwartzMap R3 ℂ :=
  (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
 have hψ_apply:∀ ξ,(ψ:R3→ℂ) ξ=(g ξ:ℂ):=fun _=>rfl
 have hψ_real:∀ ξ,starRingEnd ℂ ((ψ:R3→ℂ) ξ)=(g ξ:ℂ):=fun ξ=>by
  rw [hψ_apply,Complex.conj_ofReal]
 have hinner_eq:inner ℂ (ψ.toLp 2 volume) (FT (hf2.toLp f)) =
   ∫ ξ,g ξ • 𝓕 f ξ:=by
  have hadj:inner ℂ (ψ.toLp 2 volume) (FT (hf2.toLp f)) =
    inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f):=by
   have h1:=(FT).symm.inner_map_map (ψ.toLp 2 volume) (FT (hf2.toLp f))
   rw [LinearIsometryEquiv.symm_apply_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourierInv_eq ψ
  rw [hadj,L2.inner_def]
  have hL2_int:∫ x,inner ℂ (((𝓕⁻ ψ).toLp 2 volume:R3→ℂ) x) ((hf2.toLp f:R3→ℂ) x) =
    ∫ x,starRingEnd ℂ (((𝓕⁻ ψ:SchwartzMap R3 ℂ):R3→ℂ) x)*f x:=by
   refine iCA ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume,hf2.coeFn_toLp] with x h1 h2
   rw [h1,h2,RCLike.inner_apply,mul_comm]
  rw [hL2_int]
  have hconj_finv:∀ x,starRingEnd ℂ (((𝓕⁻ ψ:SchwartzMap R3 ℂ):R3→ℂ) x) =
    ∫ ξ,fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ):=fun x=>by
   rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
   rw [← integral_conj]
   refine iCA (oF fun ξ=>?_)
   simp only [cSmd,map_mul,hψ_real]
   congr 1
   rw [fCa,fCa,← Complex.exp_conj]
   congr 1;simp [real_inner_comm x ξ,mul_comm,map_ofNat]
  simp_rw [hconj_finv]
  have hprod_int:Integrable (uncurry fun x ξ:R3 =>
    (fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x) (volume.prod volume):=by
   have hm:AEStronglyMeasurable (uncurry fun x ξ:R3 =>
     (fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x) (volume.prod volume):=by
    have hc1:Continuous (fun p:R3 × R3=>fourierChar (-⟪p.1,p.2⟫_ℝ) • (g p.2:ℂ)) :=
     (cfC.comp (continuous_inner.neg)).smul
      (cOR.comp (hg_smth.continuous.comp cSnd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hdom:Integrable (uncurry fun x ξ:R3=>‖f x‖*‖(g ξ:ℂ)‖) (volume.prod volume) :=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (oF fun ⟨x,ξ⟩=>?_)
   simp [uncurry,Circle.smul_def,qd,mul_comm]
  have hfub:∫ x,(∫ ξ,fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x =
    ∫ ξ,(g ξ:ℂ)*𝓕 f ξ:=by
   have hpull:∀ x,(∫ ξ,fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x =
     ∫ ξ,(fourierChar (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x :=
    fun x=>(integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine iCA (oF fun ξ=>?_)
   dsimp only
   rw [Real.fourier_eq,← iCM]
   refine iCA (oF fun x=>?_)
   simp only [cSmd];ring
  rw [hfub]
  refine iCA (oF fun ξ=>?_)
  dsimp only;rw [Complex.real_smul]
 have hinner_lhs:inner ℂ (ψ.toLp 2 volume) (FT (hf2.toLp f)) =
   ∫ ξ,g ξ • ((FT (hf2.toLp f):qa):R3→ℂ) ξ:=by
  rw [L2.inner_def]
  refine iCA ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
  rw [hξ,RCLike.inner_apply,hψ_real,Complex.real_smul,mul_comm]
 have hint1:Integrable (fun ξ=>g ξ • ((FT (hf2.toLp f):qa):R3→ℂ) ξ) volume:=by
  have h1:Integrable (fun ξ=>(ψ:R3→ℂ) ξ*((FT (hf2.toLp f):qa):R3→ℂ) ξ) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (oF fun ξ=>?_)
  dsimp only;rw [hψ_apply,Complex.real_smul]
 have hint2:Integrable (fun ξ=>g ξ • 𝓕 f ξ) volume:=by
  refine (ψ.integrable.norm.const_mul (∫ x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
  ·exact oF fun ξ=>by
    rw [norm_smul,Real.norm_eq_abs,hψ_apply,cNR,Real.norm_eq_abs,mul_comm]
    exact mR (hFf_bdd ξ) (abs_nonneg _)
 have hsub_eq:∫ ξ,g ξ • (((FT (hf2.toLp f):qa):R3→ℂ) ξ - 𝓕 f ξ) = (∫ ξ,g ξ • ((FT (hf2.toLp f):qa):R3→ℂ) ξ) -
   ∫ ξ,g ξ • 𝓕 f ξ:=by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq,← hinner_lhs,hinner_eq,sub_self]
lemma qo {g:R3→ℂ} (hg1:Integrable g volume) (hg2:MemLp g 2 volume) :
  (((FT).symm (hg2.toLp g):qa):R3→ℂ) =ᵐ[volume] 𝓕⁻ g:=by
 have hFg_cont:Continuous (𝓕⁻ g):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂.neg hg1
 have hFg_bdd:∀ x,‖𝓕⁻ g x‖ ≤ ∫ ξ,‖g ξ‖:=fun x=>by
  rw [Real.fourierInv_eq]
  refine (nIL _).trans_eq ?_
  refine iCA (oF fun ξ=>?_)
  simp [Circle.smul_def,qd]
 have hdiff_loc:LocallyIntegrable (fun x=>(((FT).symm (hg2.toLp g):qa):R3→ℂ) x - 𝓕⁻ g x) volume :=
  ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
 suffices hzero:(fun x=>(((FT).symm (hg2.toLp g):qa):R3→ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
  filter_upwards [hzero] with x hx;exact sub_eq_zero.mp hx
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp=>?_
 let ψ:SchwartzMap R3 ℂ :=
  (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
 have hψ_apply:∀ x,(ψ:R3→ℂ) x=(h x:ℂ):=fun _=>rfl
 have hψ_real:∀ x,starRingEnd ℂ ((ψ:R3→ℂ) x)=(h x:ℂ):=fun x=>Complex.conj_ofReal _
 have hinner_eq:inner ℂ (ψ.toLp 2 volume) ((FT).symm (hg2.toLp g)) =
   ∫ x,h x • 𝓕⁻ g x:=by
  have hadj:inner ℂ (ψ.toLp 2 volume) ((FT).symm (hg2.toLp g)) =
    inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g):=by
   have h1:=(FT).inner_map_map (ψ.toLp 2 volume) ((FT).symm (hg2.toLp g))
   rw [LinearIsometryEquiv.apply_symm_apply] at h1
   rw [← h1]
   congr 1
   exact SchwartzMap.toLp_fourier_eq ψ
  rw [hadj,L2.inner_def]
  have hL2_int:∫ ξ,inner ℂ (((𝓕 ψ).toLp 2 volume:R3→ℂ) ξ) ((hg2.toLp g:R3→ℂ) ξ) =
    ∫ ξ,starRingEnd ℂ (((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ)*g ξ:=by
   refine iCA ?_
   filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume,hg2.coeFn_toLp] with ξ h1 h2
   rw [h1,h2,RCLike.inner_apply,mul_comm]
  rw [hL2_int]
  have hconj_f:∀ ξ,starRingEnd ℂ (((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ) =
    ∫ x,fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ):=fun ξ=>by
   rw [SchwartzMap.fourier_coe,Real.fourier_eq,← integral_conj]
   refine iCA (oF fun x=>?_)
   simp only [cSmd,map_mul,hψ_real]
   congr 1
   rw [fCa,fCa,← Complex.exp_conj]
   congr 1;simp [mul_comm,map_ofNat]
  simp_rw [hconj_f]
  have hprod_int:Integrable (uncurry fun ξ x:R3 =>
    (fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ) (volume.prod volume):=by
   have hm:AEStronglyMeasurable (uncurry fun ξ x:R3 =>
     (fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ) (volume.prod volume):=by
    have hc1:Continuous (fun p:R3 × R3=>fourierChar ⟪p.2,p.1⟫_ℝ • (h p.2:ℂ)) :=
     (cfC.comp (continuous_inner.comp (cSnd.prodMk cFst))).smul
      (cOR.comp (hh_smth.continuous.comp cSnd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hdom:Integrable (uncurry fun ξ x:R3=>‖g ξ‖*‖(h x:ℂ)‖) (volume.prod volume) :=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (oF fun ⟨ξ,x⟩=>?_)
   simp [uncurry,Circle.smul_def,qd,mul_comm]
  have hfub:∫ ξ,(∫ x,fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ =
    ∫ x,(h x:ℂ)*𝓕⁻ g x:=by
   have hpull:∀ ξ,(∫ x,fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ =
     ∫ x,(fourierChar ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ :=
    fun ξ=>(integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine iCA (oF fun x=>?_)
   dsimp only
   rw [Real.fourierInv_eq,← iCM]
   refine iCA (oF fun ξ=>?_)
   simp only [cSmd,real_inner_comm ξ x];ring
  rw [hfub]
  refine iCA (oF fun x=>?_)
  dsimp only;rw [Complex.real_smul]
 have hinner_lhs:inner ℂ (ψ.toLp 2 volume) ((FT).symm (hg2.toLp g)) =
   ∫ x,h x • (((FT).symm (hg2.toLp g):qa):R3→ℂ) x:=by
  rw [L2.inner_def]
  refine iCA ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
  rw [hx,RCLike.inner_apply,hψ_real,Complex.real_smul,mul_comm]
 have hint1:Integrable (fun x=>h x • (((FT).symm (hg2.toLp g):qa):R3→ℂ) x) volume:=by
  have h1:Integrable (fun x=>(ψ:R3→ℂ) x*(((FT).symm (hg2.toLp g):qa):R3→ℂ) x) volume :=
   (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
  refine h1.congr (oF fun x=>?_)
  dsimp only;rw [hψ_apply,Complex.real_smul]
 have hint2:Integrable (fun x=>h x • 𝓕⁻ g x) volume:=by
  refine (ψ.integrable.norm.const_mul (∫ ξ,‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
  ·exact oF fun x=>by
    rw [norm_smul,Real.norm_eq_abs,hψ_apply,cNR,Real.norm_eq_abs,mul_comm]
    exact mR (hFg_bdd x) (abs_nonneg _)
 have hsub_eq:∫ x,h x • ((((FT).symm (hg2.toLp g):qa):R3→ℂ) x - 𝓕⁻ g x) = (∫ x,h x • (((FT).symm (hg2.toLp g):qa):R3→ℂ) x) -
   ∫ x,h x • 𝓕⁻ g x:=by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq,← hinner_lhs,hinner_eq,sub_self]
lemma qx {c:ℝ} (hc:0 < c) (x₀:R3) :
  Integrable (fun x:R3=>Real.exp (-c*‖x - x₀‖^2)) volume:=by
 have h1:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=R3) (b:=(c:ℂ)) (by simpa using hc) (0:ℂ) (0:R3)
 have h2:Integrable (fun x:R3=>Real.exp (-c*‖x‖^2)) volume:=by
  refine h1.norm.congr (oF fun x=>?_)
  simp only [zero_mul,add_zero,Complex.norm_exp,← Complex.ofReal_pow,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
 exact h2.comp_sub_right x₀
lemma wv {t:ℝ} (ht:t ≠ 0) {f:R3→ℂ}
  (hf1:Integrable f volume) (hf2:MemLp f 2 volume) :
  (q0 t (hf2.toLp f):R3→ℂ) =ᵐ[volume]
   fun x=>((π:ℂ) / (((4*π^2:ℝ):ℂ)*((t:ℂ)*Complex.I)))^((3:ℂ) / 2) *∫ y:R3,Complex.exp (Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ))*f y:=by
 have hFf_eq:((FT (hf2.toLp f):qa):R3→ℂ) =ᵐ[volume] 𝓕 f :=
  qI hf1 hf2
 have hFf_L2:MemLp (𝓕 f) 2 volume:=(Lp.memLp _).ae_eq hFf_eq
 have hFf_cont:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂ hf1
 let b:ℕ→ℂ:=fun n=>((4*π^2:ℝ):ℂ)*(((1 / ((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*Complex.I)
 have hb_re:∀ n,0 < (b n).re:=fun n=>by
  dsimp only [b];rw [Complex.re_ofReal_mul];simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero]
  positivity
 have hb_norm_ge:∀ n,4*π^2*|t| ≤ ‖b n‖:=fun n=>by
  dsimp only [b]
  rw [nM,cNR,rN (by positivity:(0:ℝ) ≤ 4*π^2)]
  refine mL ?_ (by positivity)
  calc
   |t|=|(((1 / ((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*Complex.I).im|:=by simp
   _ ≤ ‖(((1 / ((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*Complex.I)‖:=Complex.abs_im_le_norm _
 let m:ℕ→R3→ℂ:=fun n ξ=>Complex.exp (-(b n)*((‖ξ‖:ℂ)^2))
 have hm_cont:∀ n,Continuous (m n):=fun n =>
  cCE.comp (cC.mul ((cOR.comp cN).pow 2))
 have hm_norm_le:∀ n ξ,‖m n ξ‖ ≤ 1:=fun n ξ=>by
  dsimp only [m];rw [Complex.norm_exp];apply Real.exp_le_one_iff.mpr
  have hre:(-(b n)*((‖ξ‖:ℂ)^2)).re=-((b n).re*‖ξ‖^2):=by
   rw [← Complex.ofReal_pow,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hre];nlinarith only [hb_re n,sN ‖ξ‖]
 have hm_int:∀ n,Integrable (m n) volume:=fun n=>by
  have hgauss:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=R3) (hb_re n) (0:ℂ) (0:R3)
  exact hgauss.congr (oF fun ξ=>by simp [m])
 let g:ℕ→R3→ℂ:=fun n ξ=>m n ξ*𝓕 f ξ
 have hFf_bdd:∀ ξ,‖𝓕 f ξ‖ ≤ ∫ y,‖f y‖:=fun ξ=>by
  rw [Real.fourier_eq]
  calc
   ‖∫ y,fourierChar (-⟪y,ξ⟫_ℝ) • f y‖
    ≤ ∫ y,‖fourierChar (-⟪y,ξ⟫_ℝ) • f y‖:=nIL _
   _=∫ y,‖f y‖:=iCA (oF fun y=>by
     dsimp only;rw [cSmd,nM,qd,one_mul])
 have hg1:∀ n,Integrable (g n) volume:=fun n =>
  ((hm_int n).norm.mul_const (∫ y,‖f y‖)).mono' ((hm_cont n).mul hFf_cont).aestronglyMeasurable
   (oF fun ξ=>by
    dsimp only [g];rw [nM];exact mL (hFf_bdd ξ) (nN _))
 have hg2:∀ n,MemLp (g n) 2 volume:=fun n =>
  hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (oF fun ξ=>by
   dsimp only [g];rw [nM];exact mul_le_of_le_one_left (nN _) (hm_norm_le n ξ))
 have hker_eq:∀ n (w:R3),𝓕 (m n) w = ((π:ℂ) / b n)^((3:ℂ) / 2)*Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2) / b n):=fun n w=>by
  have hgf:=fourier_gaussian_innerProductSpace (V:=R3) (hb_re n) w
  have hdim:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
  rw [hdim] at hgf;exact hgf
 have hfinv_eq:∀ n (x:R3),𝓕⁻ (g n) x=∫ y,𝓕 (m n) (y - x)*f y:=fun n x=>by
  have hprod_int:Integrable (uncurry fun ξ y:R3 =>
    fourierChar ⟪x,ξ⟫_ℝ • (m n ξ*(fourierChar (-⟪y,ξ⟫_ℝ) • f y))) (volume.prod volume):=by
   have hc1:Continuous (fun p:R3 × R3 =>
     fourierChar ⟪x,p.1⟫_ℝ • (m n p.1*(fourierChar (-⟪p.2,p.1⟫_ℝ):ℂ))) :=
    (cfC.comp (cC.inner cFst)).smul
     (((hm_cont n).comp cFst).mul
      (continuous_subtype_val.comp (cfC.comp ((cSnd.inner cFst).neg))))
   have heq:(uncurry fun ξ y:R3 =>
     fourierChar ⟪x,ξ⟫_ℝ • (m n ξ*(fourierChar (-⟪y,ξ⟫_ℝ) • f y))) =
     fun p:R3 × R3=>(fourierChar ⟪x,p.1⟫_ℝ • (m n p.1*(fourierChar (-⟪p.2,p.1⟫_ℝ):ℂ)))*f p.2:=by
    ext ⟨ξ,y⟩;simp [uncurry,Circle.smul_def,mul_assoc]
   rw [heq]
   refine ((hm_int n).norm.mul_prod hf1.norm).mono' (hc1.aestronglyMeasurable.mul hf1.aestronglyMeasurable.comp_snd) (oF fun ⟨ξ,y⟩=>by simp [Circle.smul_def,qd])
  rw [Real.fourierInv_eq]
  have hinner:∀ ξ,fourierChar ⟪ξ,x⟫_ℝ • g n ξ =
    ∫ y,fourierChar ⟪x,ξ⟫_ℝ • (m n ξ*(fourierChar (-⟪y,ξ⟫_ℝ) • f y)):=fun ξ=>by
   dsimp only [g];rw [real_inner_comm ξ x,Real.fourier_eq,cSmd,← iCM,← iCM]
   refine iCA (oF fun y=>by simp only [cSmd])
  simp_rw [hinner]
  rw [integral_integral_swap hprod_int]
  refine iCA (oF fun y=>?_)
  dsimp only;rw [Real.fourier_eq,← integral_mul_const]
  refine iCA (oF fun ξ=>?_)
  dsimp only;simp only [cSmd]
  have hchar:(fourierChar ⟪x,ξ⟫_ℝ:ℂ)*(fourierChar (-⟪y,ξ⟫_ℝ):ℂ) = (fourierChar (-⟪ξ,y - x⟫_ℝ):ℂ):=by
   rw [fCa,fCa,fCa,← Complex.exp_add]
   congr 1;rw [inner_sub_right,real_inner_comm ξ y,real_inner_comm ξ x];push_cast;ring
  calc
   (fourierChar ⟪x,ξ⟫_ℝ:ℂ)*(m n ξ*((fourierChar (-⟪y,ξ⟫_ℝ):ℂ)*f y))
    = ((fourierChar ⟪x,ξ⟫_ℝ:ℂ)*(fourierChar (-⟪y,ξ⟫_ℝ):ℂ))*m n ξ*f y:=by ring
   _=(fourierChar (-⟪ξ,y - x⟫_ℝ):ℂ)*m n ξ*f y:=by rw [hchar]
 set b0:ℂ:=((4*π^2:ℝ):ℂ)*((t:ℂ)*Complex.I)
 have hb0_ne:b0 ≠ 0:=mul_ne_zero (cNZ.mpr (by positivity)) (mul_ne_zero (cNZ.mpr ht) Complex.I_ne_zero)
 have hb_lim:Tendsto b atTop (𝓝 b0):=by
  have h1n:Tendsto (fun n:ℕ=>((1 / ((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 0) :=
   (cOR.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h:=(tendsto_const_nhds (x:=((4*π^2:ℝ):ℂ))).mul (h1n.add (tendsto_const_nhds (x:=(t:ℂ)*Complex.I)))
  simpa [b,b0] using h
 have hdiv_slit:(π:ℂ) / b0 ∈ Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];right
  have heq:(π:ℂ) / b0=((1 / (4*π*t):ℝ):ℂ)*(-Complex.I):=by
   dsimp only [b0];push_cast
   field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero]
   rw [Complex.I_sq];ring
  rw [heq];simp [pi_ne_zero,ht]
 have hker_bdd:∀ n (w:R3),‖𝓕 (m n) w‖ ≤ (4*π*|t|)^(-(3 / 2:ℝ)):=fun n w=>by
  rw [hker_eq n w,nM]
  have hexp_le:‖Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2) / b n)‖ ≤ 1:=by
   rw [Complex.norm_exp];apply Real.exp_le_one_iff.mpr
   have hre:(-(π:ℂ)^2*((‖w‖:ℂ)^2) / b n).re =
     -(π^2*‖w‖^2*(b n).re / Complex.normSq (b n)):=by
    have hnum_eq:-(π:ℂ)^2*((‖w‖:ℂ)^2)=((-(π^2*‖w‖^2):ℝ):ℂ):=by push_cast;ring
    rw [div_eq_mul_inv,hnum_eq,Complex.re_ofReal_mul,Complex.inv_re];ring
   rw [hre];linarith [div_nonneg (mul_nonneg (by positivity:(0:ℝ) ≤ π^2*‖w‖^2) (hb_re n).le) (Complex.normSq_nonneg (b n))]
  have hpow_le:‖((π:ℂ) / b n)^((3:ℂ) / 2)‖ ≤ (4*π*|t|)^(-(3 / 2:ℝ)):=by
   have hdiv_ne:(π:ℂ) / b n ≠ 0:=div_ne_zero (cNZ.mpr pi_ne_zero) (fun h0=>by have:=hb_re n;rw [h0,Complex.zero_re] at this;exact lt_irrefl 0 this)
   rw [Complex.cpow_def_of_ne_zero hdiv_ne,Complex.norm_exp,
    show ((3:ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.log_re,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne),norm_div,cNR,rN pi_pos.le,
    rpow_neg (by positivity),← inv_rpow (by positivity)]
   refine rLP (by positivity) ?_ (by norm_num)
   have hbn_pos:0 < ‖b n‖:=lt_of_lt_of_le (by positivity) (hb_norm_ge n)
   rw [div_le_iff₀ hbn_pos,inv_mul_eq_div,le_div_iff₀ (by positivity:(0:ℝ) < 4*π*|t|)]
   nlinarith only [hb_norm_ge n,pi_pos,abs_pos.mpr ht]
  exact (mul_le_of_le_one_right (nN _) hexp_le).trans hpow_le
 have hpoint_lim:∀ x:R3,Tendsto (fun n:ℕ=>𝓕⁻ (g n) x) atTop (𝓝 (((π:ℂ) / b0)^((3:ℂ) / 2) *∫ y:R3,Complex.exp (Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ))*f y)):=fun x=>by
  simp_rw [hfinv_eq]
  rw [← iCM]
  refine tendsto_integral_of_dominated_convergence (fun y=>(4*π*|t|)^(-(3 / 2:ℝ))*‖f y‖) (fun n=>by
    have hc:Continuous (fun y:R3=>𝓕 (m n) (y - x)):=by
     simp_rw [hker_eq]
     exact cC.mul (cCE.comp ((cC.mul ((cOR.comp (cId.sub cC).norm).pow 2)).div_const _))
    exact hc.aestronglyMeasurable.mul hf1.aestronglyMeasurable)
   (hf1.norm.const_mul _)
   (fun n=>oF fun y=>by rw [nM];exact mR (hker_bdd n (y - x)) (nN _))
   (oF fun y=>?_)
  have hpow_lim:Tendsto (fun n:ℕ=>((π:ℂ) / b n)^((3:ℂ) / 2)) atTop (𝓝 (((π:ℂ) / b0)^((3:ℂ) / 2))):=by
   have hdiv_lim:Tendsto (fun n:ℕ=>(π:ℂ) / b n) atTop (𝓝 ((π:ℂ) / b0)) :=
    tendsto_const_nhds.div hb_lim hb0_ne
   have hlog_lim:Tendsto (fun n:ℕ=>Complex.log ((π:ℂ) / b n)) atTop (𝓝 (Complex.log ((π:ℂ) / b0))) :=
    (continuousAt_clog hdiv_slit).tendsto.comp hdiv_lim
   have hexp_lim':=(cCE.tendsto _).comp (hlog_lim.mul_const ((3:ℂ) / 2))
   have hdiv0_ne:(π:ℂ) / b0 ≠ 0:=div_ne_zero (cNZ.mpr pi_ne_zero) hb0_ne
   rw [← Complex.cpow_def_of_ne_zero hdiv0_ne] at hexp_lim'
   refine hexp_lim'.congr fun n=>?_
   have hdivn_ne:(π:ℂ) / b n ≠ 0:=div_ne_zero (cNZ.mpr pi_ne_zero) (fun h0=>by have:=hb_re n;rw [h0,Complex.zero_re] at this;exact lt_irrefl 0 this)
   exact (Complex.cpow_def_of_ne_zero hdivn_ne _).symm
  have hexp_arg:-(π:ℂ)^2*((‖y - x‖:ℂ)^2) / b0 =
    Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ):=by
   rw [norm_sub_rev y x];dsimp only [b0];push_cast
   field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero]
   rw [Complex.I_sq];ring
  have hexp_lim:Tendsto (fun n:ℕ=>Complex.exp (-(π:ℂ)^2*((‖y - x‖:ℂ)^2) / b n)) atTop (𝓝 (Complex.exp (Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ)))):=by
   rw [← hexp_arg]
   exact (cCE.tendsto _).comp (tendsto_const_nhds.div hb_lim hb0_ne)
  have hmul_lim:=hpow_lim.mul (hexp_lim.mul_const (f y))
  refine hmul_lim.congr fun n=>?_
  rw [hker_eq n (y - x)];ring
 have hL2_tendsto:Tendsto (fun n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop (𝓝 (q0 t (hf2.toLp f))):=by
  change Tendsto (fun n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop
   (𝓝 ((FT).symm (qc t (FT (hf2.toLp f)))))
  refine ((FT).symm.continuous.tendsto _).comp ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq:∀ n:ℕ,‖(hg2 n).toLp (g n) - qc t (FT (hf2.toLp f))‖^2 =
    ∫ ξ,‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2:=fun n=>by
   have hsub_ae:(((hg2 n).toLp (g n) - qc t (FT (hf2.toLp f)):qa):R3→ℂ) =ᵐ[volume] fun ξ=>(m n ξ - q2 t ξ)*𝓕 f ξ:=by
    filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _,(hg2 n).coeFn_toLp,qk t _,hFf_eq] with ξ h1 h2 h3 h4
    rw [h1,Pi.sub_apply,h2,h3,h4];dsimp only [g];ring
   have hmem_sub:=(Lp.memLp ((hg2 n).toLp (g n) - qc t (FT (hf2.toLp f)))).ae_eq hsub_ae
   have h2:eLpNorm (((hg2 n).toLp (g n) - qc t (FT (hf2.toLp f)):qa):R3→ℂ) 2 volume = (∫⁻ ξ,oR (‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2))^(1 / 2:ℝ):=by
    rw [eLpNorm_congr_ae hsub_ae,eLpR (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat];congr 1
    refine lC fun ξ=>by rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
   rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
    ← oFi hmem_sub.norm.integrable_sq (oF fun _=>sN _),
    toR (iN fun _=>sN _)]
  have hsq_lim:Tendsto (fun n:ℕ=>∫ ξ,‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2) atTop (𝓝 0):=by
   rw [show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
   refine tendsto_integral_of_dominated_convergence (fun ξ=>4*‖𝓕 f ξ‖^2) (fun n=>(((hm_cont n).sub (qe t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable) (hFf_L2.norm.integrable_sq.const_mul 4) (fun n=>oF fun ξ=>by
     rw [rN (sN _),nM,mul_pow]
     have hle:‖m n ξ - q2 t ξ‖ ≤ 2:=(nS _ _).trans (by linarith [hm_norm_le n ξ,qf t ξ])
     exact mR (by nlinarith only [hle,nN (m n ξ - q2 t ξ)]) (sN _))
    (oF fun ξ=>by
     have hm_lim:Tendsto (fun n:ℕ=>m n ξ) atTop (𝓝 (q2 t ξ)):=by
      have h:=(cCE.tendsto _).comp ((hb_lim.neg).mul_const ((‖ξ‖:ℂ)^2))
      have heq_lim:Complex.exp (-b0*((‖ξ‖:ℂ)^2))=q2 t ξ:=by
       unfold q2;dsimp only [b0];congr 1;push_cast;ring
      rw [heq_lim] at h
      exact h
     simpa using ((hm_lim.sub (tendsto_const_nhds (x:=q2 t ξ))).mul_const (𝓕 f ξ)).norm.pow 2)
  have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n=>by dsimp only [Function.comp_apply];rw [← hnorm_sq n,Real.sqrt_sq (nN _)]
 have hsubseq:TendstoInMeasure volume (fun n:ℕ=>(((FT).symm ((hg2 n).toLp (g n)):qa):R3→ℂ))
   atTop ((q0 t (hf2.toLp f):qa):R3→ℂ):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (fun n=>Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h2:=(eOR.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
  rw [oRz] at h2
  exact h2.congr fun n=>by
   dsimp only [Function.comp_apply];rw [Lp.norm_def,oRt (Lp.eLpNorm_ne_top _)]
   exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
 obtain ⟨φ,hφ_mono,hφ_ae⟩:=hsubseq.exists_seq_tendsto_ae
 have hfinv_all:∀ᵐ x,∀ n:ℕ,(((FT).symm ((hg2 (φ n)).toLp (g (φ n))):qa):R3→ℂ) x=𝓕⁻ (g (φ n)) x :=
  ae_all_iff.mpr fun n=>qo (hg1 (φ n)) (hg2 (φ n))
 filter_upwards [hφ_ae,hfinv_all] with x hx_lim hx_eq
 have hx1:Tendsto (fun n=>𝓕⁻ (g (φ n)) x) atTop (𝓝 (((q0 t (hf2.toLp f):qa):R3→ℂ) x)) :=
  hx_lim.congr fun n=>hx_eq n
 exact tendsto_nhds_unique hx1 ((hpoint_lim x).comp hφ_mono.tendsto_atTop)
lemma wW {t:ℝ} (ht:t ≠ 0) {f:R3→ℂ}
  (hf1:Integrable f volume) (hf2:MemLp f 2 volume) :
  ∀ᵐ x,‖zm t f x‖ ≤ (4*π*|t|)^(-(3 / 2:ℝ))*∫ y,‖f y‖:=by
 rw [wh t hf2]
 have hconv:=wv ht hf1 hf2
 set z0:ℂ:=(π:ℂ) / ((4*π^2:ℝ)*((t:ℂ)*Complex.I))
 have hz0_norm:‖z0‖=(4*π*|t|)⁻¹:=by
  dsimp only [z0]
  rw [norm_div,nM,nM,Complex.norm_I,mul_one,cNR,cNR,cNR,rN pi_pos.le,rN (by positivity),Real.norm_eq_abs]
  have hpi:π ≠ 0:=pi_pos.ne'
  have ht':|t| ≠ 0:=abs_pos.mpr ht |>.ne'
  field_simp [hpi,ht']
 have hz0_ne:z0 ≠ 0:=by rw [← norm_ne_zero_iff,hz0_norm];positivity
 have habs:‖z0^((3:ℂ) / 2)‖=(4*π*|t|)^(-(3 / 2:ℝ)):=by
  rw [Complex.cpow_def_of_ne_zero hz0_ne,Complex.norm_exp]
  have hre:(Complex.log z0*((3:ℂ) / 2)).re=Real.log ‖z0‖*(3 / 2:ℝ):=by
   rw [Complex.mul_re,Complex.log_re,show ((3:ℂ) / 2).re=3 / 2 by norm_num,
    show ((3:ℂ) / 2).im=0 by norm_num,mul_zero,sub_zero]
  rw [hre,hz0_norm,Real.log_inv,neg_mul,← mul_neg,← Real.rpow_def_of_pos (by positivity:(0:ℝ) < 4*π*|t|)]
 refine hconv.mono fun x hx=>?_
 dsimp only at hx ⊢
 rw [hx,nM,habs]
 refine mL ?_ (by positivity)
 calc
  ‖∫ y:R3,Complex.exp (Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ))*f y‖
   ≤ ∫ y:R3,‖Complex.exp (Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ))*f y‖ :=
    nIL _
  _=∫ y:R3,‖f y‖:=by
    refine iCA (oF fun y=>?_)
    dsimp only
    rw [nM,show Complex.I*((‖x - y‖^2:ℝ):ℂ) / ((4*t:ℝ):ℂ) =
      ((‖x - y‖^2 / (4*t):ℝ):ℂ)*Complex.I by push_cast;ring,
     Complex.norm_exp_ofReal_mul_I,one_mul]
private lemma qL (f:qa):MemLp (fun x=>starRingEnd ℂ ((f:R3→ℂ) x)) 2 volume :=
 (Lp.memLp f).norm.mono' (cCC.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable)
  (oF fun x=>by simp)
def w8:qa →L[ℝ] qa :=
 LinearMap.mkContinuous
  {toFun:=fun f=>(qL f).toLp (fun x=>starRingEnd ℂ ((f:R3→ℂ) x))
   map_add':=fun f g=>by
    apply Lp.ext
    filter_upwards [(qL (f+g)).coeFn_toLp,(qL f).coeFn_toLp,(qL g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qL f).toLp _) ((qL g).toLp _)] with x h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,map_add]
   map_smul':=fun r f=>by
    apply Lp.ext
    filter_upwards [(qL (r • f)).coeFn_toLp,(qL f).coeFn_toLp,Lp.coeFn_smul r f,Lp.coeFn_smul r ((qL f).toLp _)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply] at h4 ⊢
    rw [h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal] }
  1
  (fun f=>by
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
   rw [one_mul,Lp.norm_def,Lp.norm_def]
   refine le_of_eq (congr_arg ENNReal.toReal ?_)
   rw [eLpNorm_congr_ae (qL f).coeFn_toLp]
   exact eLpNorm_congr_norm_ae (oF fun x=>nCj _))
lemma qT (f:qa) :
  ((w8 f:qa):R3→ℂ) =ᵐ[volume] fun x=>starRingEnd ℂ ((f:R3→ℂ) x) :=
 (qL f).coeFn_toLp
lemma wR (f:qa):‖w8 f‖=‖f‖:=by
 rw [Lp.norm_def,Lp.norm_def]
 congr 1;rw [eLpNorm_congr_ae (qT f)]
 exact eLpNorm_congr_norm_ae (oF fun x=>nCj _)
lemma vi (f g:qa):⟪w8 f,w8 g⟫_ℂ=⟪g,f⟫_ℂ:=by
 rw [L2.inner_def,L2.inner_def]
 refine iCA ?_
 filter_upwards [qT f,qT g] with x hf hg
 rw [hf,hg,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,mul_comm]
lemma wD (t:ℝ) (f:qa):w8 (q0 t f)=q0 (-t) (w8 f):=by
 have hdense:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hc1:Continuous (fun w:qa=>w8 (q0 t w)) :=
  w8.continuous.comp (q0 t).continuous
 have hc2:Continuous (fun w:qa=>q0 (-t) (w8 w)) :=
  (q0 (-t)).continuous.comp w8.continuous
 refine congrFun (hdense.equalizer hc1 hc2 (funext fun ψ=>?_)) f
 dsimp only [Function.comp_apply,SchwartzMap.toLpCLM_apply]
 let ψc:R3→ℂ:=fun x=>starRingEnd ℂ ((ψ:R3→ℂ) x)
 have hψc1:Integrable ψc volume :=
  ψ.integrable.norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF fun x=>by simp [ψc])
 have hψc2:MemLp ψc 2 volume :=
  (ψ.memLp 2 volume).norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF fun x=>by simp [ψc])
 have hconj_eq:w8 (ψ.toLp 2 volume)=hψc2.toLp ψc:=by
  apply Lp.ext
  filter_upwards [qT (ψ.toLp 2 volume),ψ.coeFn_toLp 2 volume,hψc2.coeFn_toLp] with x h1 h2 h3
  rw [h1,h2,h3]
 have hFψc:∀ ξ:R3,𝓕 ψc ξ=starRingEnd ℂ (𝓕 (ψ:R3→ℂ) (-ξ)):=fun ξ=>by
  rw [Real.fourier_eq,Real.fourier_eq,← integral_conj]
  refine iCA (oF fun x=>?_)
  dsimp only [ψc]
  rw [Circle.smul_def,cSmd,sEM,map_mul,fCa,fCa,← Complex.exp_conj]
  congr 2;rw [inner_neg_right,neg_neg,map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
 have hF1:Integrable (fun ξ:R3=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ) volume:=by
  have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) volume:=by
   rw [← SchwartzMap.fourier_coe ψ];exact (𝓕 ψ).integrable
  refine hFψ.norm.mono' ((qu t).aestronglyMeasurable.mul hFψ.aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul])
 have hF1_2:MemLp (fun ξ:R3=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ) 2 volume:=by
  have hFψ2:MemLp (𝓕 (ψ:R3→ℂ)) 2 volume:=by
   rw [← SchwartzMap.fourier_coe ψ];exact (𝓕 ψ).memLp 2 volume
  exact hFψ2.norm.mono' ((qu t).aestronglyMeasurable.mul hFψ2.aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul])
 have hF2:Integrable (fun ξ:R3=>q2 (-t) ξ*𝓕 ψc ξ) volume:=by
  have h1:Integrable (fun ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) volume:=by
   have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) volume:=by
    rw [← SchwartzMap.fourier_coe ψ];exact (𝓕 ψ).integrable
   exact hFψ.norm.comp_neg
  refine h1.mono' ((qu (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul,hFψc,nCj])
 have hF2_2:MemLp (fun ξ:R3=>q2 (-t) ξ*𝓕 ψc ξ) 2 volume:=by
  have hFψ2:MemLp (fun ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) 2 volume:=by
   have h:MemLp (𝓕 (ψ:R3→ℂ)) 2 volume:=by
    rw [← SchwartzMap.fourier_coe ψ];exact (𝓕 ψ).memLp 2 volume
   exact h.norm.comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact hFψ2.mono' ((qu (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul,hFψc,nCj])
 have hU1:((q0 t (ψ.toLp 2 volume):qa):R3→ℂ) =ᵐ[volume]
   𝓕⁻ (fun ξ=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ):=by
  have heq:q0 t (ψ.toLp 2 volume)=(FT).symm (hF1_2.toLp _):=by
   change (FT).symm (qc t _)=_
   congr 1;apply Lp.ext
   have hFψ_ae:(((FT).toLinearIsometry.toLinearMap (ψ.toLp 2 volume):qa):R3→ℂ) =ᵐ[volume]
     𝓕 (ψ:R3→ℂ):=qI ψ.integrable (ψ.memLp 2 volume)
   filter_upwards [qk t _,hFψ_ae,hF1_2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1,h2,h3]
  rw [heq];exact qo hF1 hF1_2
 have hU2:((q0 (-t) (w8 (ψ.toLp 2 volume)):qa):R3→ℂ) =ᵐ[volume]
   𝓕⁻ (fun ξ=>q2 (-t) ξ*𝓕 ψc ξ):=by
  rw [hconj_eq]
  have heq:q0 (-t) (hψc2.toLp ψc)=(FT).symm (hF2_2.toLp _):=by
   change (FT).symm (qc (-t) _)=_
   congr 1;apply Lp.ext
   have hFψc_ae:(((FT).toLinearIsometry.toLinearMap (hψc2.toLp ψc):qa):R3→ℂ) =ᵐ[volume]
     𝓕 ψc:=qI hψc1 hψc2
   filter_upwards [qk (-t) _,hFψc_ae,hF2_2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1,h2,h3]
  rw [heq];exact qo hF2 hF2_2
 apply Lp.ext
 filter_upwards [qT (q0 t (ψ.toLp 2 volume)),hU1,hU2] with x h1 h2 h3
 rw [h1,h2,h3,Real.fourierInv_eq,Real.fourierInv_eq,← integral_conj,← integral_neg_eq_self _ volume]
 refine iCA (oF fun ξ=>?_)
 dsimp only
 rw [hFψc,Circle.smul_def,cSmd,sEM,map_mul,map_mul,fCa,fCa,← Complex.exp_conj]
 have hsm:starRingEnd ℂ (q2 t (-ξ))=q2 (-t) ξ:=by
  dsimp only [q2];rw [← Complex.exp_conj,norm_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1;push_cast;ring
 rw [hsm];congr 2;rw [inner_neg_left,map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qE (f:qa):Continuous (fun t:ℝ=>q0 t f):=by
 rw [continuous_iff_continuousAt]
 intro t₀
 rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
 set g:qa:=FT f
 have hnorm_sq:∀ t:ℝ,‖q0 t f - q0 t₀ f‖^2 =
   ∫ ξ,‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2:=fun t=>by
  have h1:‖q0 t f - q0 t₀ f‖=‖qc t g - qc t₀ g‖:=by
   have hsub:q0 t f - q0 t₀ f = (FT).symm (qc t g - qc t₀ g):=by
    rw [map_sub];rfl
   rw [hsub,(FT).symm.norm_map]
  rw [h1]
  have hsub_ae:((qc t g - qc t₀ g:qa):R3→ℂ) =ᵐ[volume] fun ξ=>(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ:=by
   filter_upwards [Lp.coeFn_sub (qc t g) (qc t₀ g),qk t g,qk t₀ g] with ξ h1 h2 h3
   rw [h1,Pi.sub_apply,h2,h3];ring
  have hmem:=(Lp.memLp (qc t g - qc t₀ g)).ae_eq hsub_ae
  have h2:eLpNorm ((qc t g - qc t₀ g:qa):R3→ℂ) 2 volume = (∫⁻ ξ,oR (‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2))^(1 / 2:ℝ):=by
   rw [eLpNorm_congr_ae hsub_ae,eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1
   refine lC fun ξ=>?_
   rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
  have hsq:‖qc t g - qc t₀ g‖^2 = (∫⁻ ξ,oR (‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2)).toReal:=by
   rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
   norm_num
  rw [hsq,← oFi hmem.norm.integrable_sq
   (oF fun _=>sN _),
   toR (iN fun _=>sN _)]
 have hsq_lim:Tendsto (fun t:ℝ=>∫ ξ,‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2) (𝓝 t₀) (𝓝 0):=by
  have hdom:Integrable (fun ξ=>4*‖(g:R3→ℂ) ξ‖^2) volume :=
   (Lp.memLp g).norm.integrable_sq.const_mul 4
  have h0:(0:ℝ)=∫ _ξ:R3,(0:ℝ):=by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ=>4*‖(g:R3→ℂ) ξ‖^2)
   ?_ ?_ hdom ?_
  ·exact oF fun t =>
    (((qe t).sub (qe t₀)).aestronglyMeasurable.mul
     (Lp.aestronglyMeasurable g)).norm.pow 2
  ·exact oF fun t=>oF fun ξ=>by
    rw [rN (sN _),nM,mul_pow]
    have hle:‖q2 t ξ - q2 t₀ ξ‖ ≤ 2:=by
     calc
      ‖q2 t ξ - q2 t₀ ξ‖ ≤ ‖q2 t ξ‖+‖q2 t₀ ξ‖:=nS _ _
      _=2:=by rw [qf,qf];norm_num
    have hsq:‖q2 t ξ - q2 t₀ ξ‖^2 ≤ 4:=by
     nlinarith [nN (q2 t ξ - q2 t₀ ξ)]
    exact mR hsq (sN _)
  ·refine oF fun ξ=>?_
   have hc:Continuous (fun t:ℝ=>q2 t ξ):=by
    unfold q2
    exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
   have h1:=(((hc.tendsto t₀).sub (tendsto_const_nhds (x:=q2 t₀ ξ))).mul_const ((g:R3→ℂ) ξ)).norm.pow 2
   simpa using h1
 have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
 rw [Real.sqrt_zero] at hsqrt
 refine hsqrt.congr fun t=>?_
 dsimp only [Function.comp_apply]
 rw [← hnorm_sq t,Real.sqrt_sq (nN _)]
lemma wE {X:Type*} [MeasurableSpace X] {μ:Measure X}
  {t:X→ℝ} {F:X→qa}
  (ht:AEStronglyMeasurable t μ) (hF:AEStronglyMeasurable F μ) :
  AEStronglyMeasurable (fun x=>q0 (t x) (F x)) μ:=by
 let t₀:=ht.mk t
 let F₀:=hF.mk F
 have ht₀:=ht.stronglyMeasurable_mk
 have hF₀:=hF.stronglyMeasurable_mk
 refine ⟨fun x=>q0 (t₀ x) (F₀ x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop
   (f:=fun n x=>q0 (ht₀.approx n x) (hF₀.approx n x))
   (fun n=>((ht₀.approx n).pair (hF₀.approx n) |>.map
    (fun p:ℝ × qa=>q0 p.1 p.2)).stronglyMeasurable) ?_
  rw [tendsto_pi_nhds]
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1:=Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε / 2) (by linarith)
  have h2:=Metric.tendsto_atTop.mp (((qE (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x)) (ε / 2) (by linarith)
  obtain ⟨N₁,hN₁⟩:=h1
  obtain ⟨N₂,hN₂⟩:=h2
  refine ⟨max N₁ N₂,fun n hn=>?_⟩
  have ha:dist (q0 (ht₀.approx n x) (hF₀.approx n x)) (q0 (ht₀.approx n x) (F₀ x)) < ε / 2:=by
   rw [dist_eq_norm,← map_sub,(q0 _).norm_map,← dist_eq_norm]
   exact hN₁ n (le_trans (le_max_left _ _) hn)
  have hb:dist (q0 (ht₀.approx n x) (F₀ x)) (q0 (t₀ x) (F₀ x)) < ε / 2 :=
   hN₂ n (le_trans (le_max_right _ _) hn)
  exact (dist_triangle _ _ _).trans_lt (by linarith)
 ·filter_upwards [ht.ae_eq_mk,hF.ae_eq_mk] with x h1 h2
  rw [h1,h2]
lemma q1 {F:ℝ→qa} {μ:Measure ℝ}
  (hF:AEStronglyMeasurable F μ) :
  AEStronglyMeasurable (fun s=>q0 (-s) (F s)) μ :=
 wE continuous_neg.aestronglyMeasurable hF
lemma qb {F:ℝ→qa} {E:Set ℝ}
  (hF:IntegrableOn F E volume) :
  IntegrableOn (fun s=>q0 (-s) (F s)) E volume :=
 hF.norm.mono' (q1 hF.aestronglyMeasurable)
  (oF fun s=>by rw [(q0 (-s)).norm_map])
def w0 (r:ℝ) (v:qa):ℝ≥0∞ :=
 ∫⁻ x,oR (‖(v:R3→ℂ) x‖^r)
def wQ (r:ℝ) (v:qa):ℝ≥0∞ :=
 (w0 r v)^(1 / r)
lemma zX {r:ℝ} (hr:0 < r) {v:ℕ→qa} {w:qa}
  (hlim:Tendsto v atTop (𝓝 w)) :
  w0 r w ≤ atTop.liminf (fun n=>w0 r (v n)):=by
 by_cases htop:atTop.liminf (fun n=>w0 r (v n))=⊤
 ·rw [htop];exact le_top
 obtain ⟨φ,hφ_lim,hφ_atTop⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=fun n=>w0 r (v n))
 have hvφ:Tendsto (v ∘ φ) atTop (𝓝 w):=hlim.comp hφ_atTop
 have hmeas:TendstoInMeasure volume (fun n=>((v (φ n):qa):R3→ℂ)) atTop ((w:R3→ℂ)):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (fun n=>Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  have h1:=tendsto_iff_norm_sub_tendsto_zero.mp hvφ
  have h2:=(eOR.tendsto 0).comp h1
  rw [oRz] at h2
  refine h2.congr fun n=>?_
  dsimp only [Function.comp_apply]
  rw [Lp.norm_def,oRt (Lp.eLpNorm_ne_top _)]
  exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
 obtain ⟨ψ,hψ_mono,hψ_ae⟩:=hmeas.exists_seq_tendsto_ae
 have hfatou:w0 r w ≤ atTop.liminf (fun n=>w0 r (v (φ (ψ n)))):=by
  unfold w0
  have hpt:(fun x=>oR (‖(w:R3→ℂ) x‖^r)) =ᵐ[volume] fun x=>atTop.liminf (fun n=>oR (‖(v (φ (ψ n)):R3→ℂ) x‖^r)):=by
   filter_upwards [hψ_ae] with x hx
   have hc:Continuous (fun z:ℂ=>oR (‖z‖^r)) :=
    eOR.comp (cN.rpow_const fun _=>Or.inr hr.le)
   exact ((hc.tendsto _).comp hx).liminf_eq.symm
  rw [lCA hpt]
  exact lintegral_liminf_le' fun n =>
   (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
 have hsub_lim:atTop.liminf (fun n=>w0 r (v (φ (ψ n)))) =
   atTop.liminf (fun n=>w0 r (v n)) :=
  (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
 rw [hsub_lim] at hfatou
 exact hfatou
lemma zE {r:ℝ} (hr:0 < r) (c:ℝ≥0∞) :
  IsClosed {v:qa | w0 r v ≤ c}:=by
 rw [← isSeqClosed_iff_isClosed]
 intro v w hv hlim
 exact (zX hr hlim).trans (Filter.liminf_le_of_frequently_le' (oF hv).frequently)
lemma w6 {r:ℝ} (hr:0 < r) {X:Type*} [MeasurableSpace X]
  {f:X→qa} (hf:StronglyMeasurable f) :
  Measurable (fun x=>wQ r (f x)):=by
 let _:MeasurableSpace qa:=borel qa
 have _:BorelSpace qa:=⟨rfl⟩
 have hm_pow:Measurable (w0 r):=by
  refine measurable_of_Ioi fun c=>?_
  have hopen:IsOpen (w0 r ⁻¹' Ioi c):=by
   have heq:w0 r ⁻¹' Ioi c={v:qa | w0 r v ≤ c}ᶜ:=by
    ext v;simp [mem_Ioi,not_le]
   rw [heq]
   exact (zE hr c).isOpen_compl
  exact hopen.measurableSet
 exact (hm_pow.pow_const (1 / r)).comp hf.measurable
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q4 (f:R3→ℂ):qa :=
 if h:MemLp f 2 volume then h.toLp f else 0
lemma qg {f:R3→ℂ} (hf:MemLp f 2 volume):(q4 f:R3→ℂ) =ᵐ[volume] f:=by
 simp only [q4,dif_pos hf];exact hf.coeFn_toLp
lemma vn {f g:R3→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) :
  q4 (f+g)=q4 f+q4 g:=by
 apply Lp.ext
 filter_upwards [qg (hf.add hg),Lp.coeFn_add (q4 f) (q4 g),qg hf,qg hg] with x h1 h2 h3 h4
 rw [h1,h2,Pi.add_apply,Pi.add_apply,h3,h4]
lemma z6:q4 (0:R3→ℂ)=0:=by
 apply Lp.ext
 filter_upwards [qg (MemLp.zero (p:=2) (μ:=volume)),Lp.coeFn_zero ℂ 2 (volume:Measure R3)] with x h1 h2
 rw [h1,h2]
lemma zt {ι:Type*} (S:Finset ι) (f:ι→R3→ℂ)
  (hf:∀ i ∈ S,MemLp (f i) 2 volume) :
  q4 (fun x=>∑ i ∈ S,f i x)=∑ i ∈ S,q4 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q4 (fun _:R3=>(0:ℂ))=0 from z6)
 | insert a s ha ih =>
  have hfa:MemLp (f a) 2 volume:=hf a (Finset.mem_insert_self a s)
  have hfs:MemLp (fun x=>∑ i ∈ s,f i x) 2 volume :=
   memLp_finset_sum s fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have heq:(fun x=>∑ i ∈ insert a s,f i x)=f a+(fun x=>∑ i ∈ s,f i x):=by
   ext x;simp [Finset.sum_insert ha]
  rw [heq,vn hfa hfs,Finset.sum_insert ha,ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma wf {f:R3→ℂ} (hf:MemLp f 2 volume) :
  ‖q4 f‖^2=∫ x:R3,‖f x‖^2:=by
 have hae:=qg hf
 have h2:eLpNorm ((q4 f:qa):R3→ℂ) 2 volume = (∫⁻ x:R3,oR (‖f x‖^2))^(1 / 2:ℝ):=by
  rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1;refine lC fun x=>?_
  rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
 rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
  show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
  ← oFi hf.norm.integrable_sq (oF fun _=>sN _),
  toR (iN fun _=>sN _)]
lemma q7 {h:ℝ→R3→ℂ}
  (hm:Measurable (uncurry h)) (h2:∀ s,MemLp (h s) 2 volume) :
  StronglyMeasurable (fun s=>q4 (h s)):=by
 classical
 haveI:Fact ((1:ℝ≥0∞) ≤ 2):=⟨by norm_num⟩
 haveI:Fact ((2:ℝ≥0∞) ≠ ⊤):=⟨by norm_num⟩
 haveI:SecondCountableTopology qa:=MeasureTheory.Lp.SecondCountableTopology (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))
 let _:MeasurableSpace qa:=borel qa
 have _:BorelSpace qa:=⟨rfl⟩
 have hdist:∀ v:qa,Measurable (fun s=>dist (q4 (h s)) v):=by
  intro v
  set v₀:R3→ℂ:=(Lp.aestronglyMeasurable v).mk (v:R3→ℂ)
  have hv_ae:(v:R3→ℂ) =ᵐ[volume] v₀:=(Lp.aestronglyMeasurable v).ae_eq_mk
  have hv₀_m:Measurable v₀:=(Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hnorm_sq:Measurable (fun s=>‖q4 (h s)‖^2):=by
   have heq:(fun s=>‖q4 (h s)‖^2)=fun s =>
     (∫⁻ x:R3,oR (‖h s x‖^2)).toReal:=by
    ext s
    rw [wf (h2 s),← oFi (h2 s).norm.integrable_sq
     (oF fun _=>sN _),
     toR (iN fun _=>sN _)]
   rw [heq]
   refine Measurable.ennreal_toReal ?_
   exact Measurable.lintegral_prod_right' (eOR.measurable.comp ((cN.measurable.comp hm).pow_const 2))
  have hinner:Measurable (fun s=>(⟪v,q4 (h s)⟫_ℂ).re):=by
   have heq:(fun s=>(⟪v,q4 (h s)⟫_ℂ).re) = fun s=>∫ x:R3,(starRingEnd ℂ (v₀ x)*h s x).re:=by
    ext s
    rw [L2.inner_def]
    have hint:Integrable (fun x:R3=>⟪(v:R3→ℂ) x,(q4 (h s):R3→ℂ) x⟫_ℂ) volume :=
     L2.integrable_inner v (q4 (h s))
    change Complex.reCLM (∫ x:R3,⟪(v:R3→ℂ) x,(q4 (h s):R3→ℂ) x⟫_ℂ)=_
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine iCA ?_
    filter_upwards [hv_ae,qg (h2 s)] with x hx1 hx2
    rw [hx1,hx2]
    simp [RCLike.inner_apply',mul_comm]
   rw [heq]
   have hprod_sm:StronglyMeasurable (fun p:ℝ × R3=>(starRingEnd ℂ (v₀ p.2)*h p.1 p.2).re) :=
    (Complex.continuous_re.measurable.comp
     (((cCC.measurable.comp (hv₀_m.comp mSnd)).mul hm))).stronglyMeasurable
   exact hprod_sm.integral_prod_right.measurable
  have hformula:(fun s=>dist (q4 (h s)) v) = fun s=>Real.sqrt (‖q4 (h s)‖^2 - 2*(⟪v,q4 (h s)⟫_ℂ).re+‖v‖^2):=by
   ext s
   rw [dist_eq_norm]
   have hsq:‖q4 (h s) - v‖^2=‖q4 (h s)‖^2 - 2*(⟪v,q4 (h s)⟫_ℂ).re+‖v‖^2:=by
    rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_eq_complex_re]
    have hsym:(⟪q4 (h s),v⟫_ℂ).re=(⟪v,q4 (h s)⟫_ℂ).re:=by
     rw [← inner_conj_symm,Complex.conj_re]
    rw [hsym]
   rw [← hsq,Real.sqrt_sq (nN _)]
  rw [hformula]
  exact Real.continuous_sqrt.measurable.comp ((hnorm_sq.sub (mC.mul hinner)).add mC)
 have hmeas:Measurable (fun s=>q4 (h s)):=by
  refine measurable_of_isOpen fun U hU=>?_
  let d:ℕ→qa:=TopologicalSpace.denseSeq qa
  have hd:DenseRange d:=TopologicalSpace.denseRange_denseSeq qa
  let I:Set (ℕ × ℕ):={p | Metric.ball (d p.1) ((p.2:ℝ)+1)⁻¹ ⊆ U}
  have hU_eq:U=⋃ p:ℕ × ℕ,if p ∈ I then Metric.ball (d p.1) ((p.2:ℝ)+1)⁻¹ else ∅:=by
   ext x
   simp only [Set.mem_iUnion]
   constructor
   ·intro hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x hx
    obtain ⟨m,hm⟩:=exists_nat_gt (2 / r)
    have hm1:(2:ℝ) / ((m:ℝ)+1) < r:=by
     rw [div_lt_iff₀ (by positivity)]
     have:2 < (m:ℝ)*r:=(div_lt_iff₀ hr).mp hm
     nlinarith
    have hrad:(0:ℝ) < ((m:ℝ)+1)⁻¹:=by positivity
    obtain ⟨_,⟨n,rfl⟩,hn⟩:=Metric.mem_closure_iff.mp (hd x) ((m:ℝ)+1)⁻¹ hrad
    refine ⟨(n,m),?_⟩
    have hmemI:(n,m) ∈ I:=by
     intro y hy
     apply hball
     rw [mem_ball] at hy ⊢
     calc
      dist y x ≤ dist y (d n)+dist (d n) x:=dist_triangle _ _ _
      _=dist y (d n)+dist x (d n):=by rw [dist_comm (d n) x]
      _ < ((m:ℝ)+1)⁻¹+((m:ℝ)+1)⁻¹:=add_lt_add hy hn
      _=2 / ((m:ℝ)+1):=by ring
      _ < r:=hm1
    rw [if_pos hmemI,mem_ball]
    exact hn
   ·rintro ⟨p,hp⟩
    by_cases hmem:p ∈ I
    ·rw [if_pos hmem] at hp;exact hmem hp
    ·rw [if_neg hmem] at hp;exact False.elim hp
  rw [hU_eq,Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun p=>?_
  by_cases hmem:p ∈ I
  ·rw [if_pos hmem]
   exact mLt (hdist (d p.1)) mC
  ·rw [if_neg hmem];simp
 exact hmeas.stronglyMeasurable
lemma wj {t s:ℝ} (hts:t ≠ s) {u v:qa}
  (hu1:Integrable (u:R3→ℂ) volume) (hv1:Integrable (v:R3→ℂ) volume) :
  ‖⟪q0 (-s) u,q0 (-t) v⟫_ℂ‖ ≤
   (4*π*|t - s|)^(-(3 / 2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by
 have hts0:t - s ≠ 0:=sub_ne_zero.mpr hts
 have hrew:⟪q0 (-s) u,q0 (-t) v⟫_ℂ=⟪q0 (t - s) u,v⟫_ℂ:=by
  rw [qZ,qz,show -(-s)+-t=-(t - s) by ring,← qZ]
 rw [hrew,L2.inner_def]
 have hdisp:=wW hts0 hu1 (Lp.memLp u)
 have hsf:zm (t - s) (u:R3→ℂ) =ᵐ[volume] (q0 (t - s) u:R3→ℂ):=by
  have h:=wh (t - s) (Lp.memLp u)
  rw [Lp.toLp_coeFn u (Lp.memLp u)] at h
  exact Filter.EventuallyEq.of_eq h
 have hbd:∀ᵐ x:R3 ∂volume,‖⟪(q0 (t - s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖ ≤ ((4*π*|t - s|)^(-(3 / 2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖:=by
  filter_upwards [hdisp,hsf] with x h1 h2
  rw [← h2,RCLike.inner_apply',nM,RCLike.norm_conj]
  exact mR h1 (nN _)
 calc
  ‖∫ x:R3,⟪(q0 (t - s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖
   ≤ ∫ x:R3,‖⟪(q0 (t - s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖ :=
    nIL _
  _ ≤ ∫ x:R3,((4*π*|t - s|)^(-(3 / 2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖ :=
    integral_mono_ae (L2.integrable_inner _ _).norm (hv1.norm.const_mul _) hbd
  _=(4*π*|t - s|)^(-(3 / 2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by
    rw [iCM,mul_assoc]
lemma vb (j:ℤ) {p q:ℝ→ℝ} (hp_m:Measurable p) (hq_m:Measurable q)
  (hp_nn:∀ s,0 ≤ p s) (hq_nn:∀ t,0 ≤ q t)
  (hp2:Integrable (fun s=>p s^2) volume) (hq2:Integrable (fun t=>q t^2) volume) :
  ∫ t:ℝ,(∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t) ≤
   (2:ℝ)^j*Real.sqrt (∫ s,p s^2)*Real.sqrt (∫ t,q t^2):=by
 set D:Set (ℝ × ℝ):={z | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}
 have hD_m:MeasurableSet D :=
  (mLe mC (mFst.sub mSnd)).inter
   (mLt (mFst.sub mSnd) mC)
 have h2j:(0:ℝ) < (2:ℝ)^j:=by positivity
 have h2j1:(2:ℝ)^(j+1) - (2:ℝ)^j=(2:ℝ)^j:=by
  rw [zpow_add_one₀ (by norm_num:(2:ℝ) ≠ 0)];ring
 have hlen:∀ t:ℝ,(volume (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j))).toReal=(2:ℝ)^j:=fun t=>by
  rw [Real.volume_Ioc,toR (by linarith)]
  linarith [h2j1]
 have hlen':∀ s:ℝ,(volume (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=fun s=>by
  rw [Real.volume_Ico,toR (by linarith)]
  linarith [h2j1]
 have hp2_prod:Integrable (fun z:ℝ × ℝ=>D.indicator (fun z=>p z.2^2) z) (volume.prod volume):=by
  rw [integrable_prod_iff' (by
   exact ((hp_m.comp mSnd).pow_const 2).indicator hD_m |>.aestronglyMeasurable)]
  refine ⟨oF fun s=>?_,?_⟩
  ·have heq:(fun t:ℝ=>D.indicator (fun z=>p z.2^2) (t,s)) =
     (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
    ext t;simp only [indicator,D,mem_setOf_eq,Set.mem_Ico]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [heq]
   exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have heq:(fun s:ℝ=>∫ t:ℝ,‖D.indicator (fun z=>p z.2^2) (t,s)‖) =
     fun s=>(2:ℝ)^j*p s^2:=by
    ext s
    have hpt:(fun t:ℝ=>‖D.indicator (fun z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
     ext t;simp only [indicator,D,mem_setOf_eq,Set.mem_Ico]
     have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
     ·rw [if_pos h,if_pos (hiff.mp h),rN (sN _)]
     ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h')),norm_zero]
    rw [hpt,iInd measurableSet_Ico,setIntegral_const,sEM,Measure.real,hlen' s]
   rw [heq];exact hp2.const_mul _
 have hq2_prod:Integrable (fun z:ℝ × ℝ=>D.indicator (fun z=>q z.1^2) z) (volume.prod volume):=by
  rw [integrable_prod_iff (by
   exact ((hq_m.comp mFst).pow_const 2).indicator hD_m |>.aestronglyMeasurable)]
  refine ⟨oF fun t=>?_,?_⟩
  ·have heq:(fun s:ℝ=>D.indicator (fun z=>q z.1^2) (t,s)) =
     (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)).indicator (fun _=>q t^2):=by
    ext s;simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [heq]
   exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
  ·have heq:(fun t:ℝ=>∫ s:ℝ,‖D.indicator (fun z=>q z.1^2) (t,s)‖) =
     fun t=>(2:ℝ)^j*q t^2:=by
    ext t
    have hpt:(fun s:ℝ=>‖D.indicator (fun z=>q z.1^2) (t,s)‖) = (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)).indicator (fun _=>q t^2):=by
     ext s;simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
     have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
     ·rw [if_pos h,if_pos (hiff.mp h),rN (sN _)]
     ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h')),norm_zero]
    rw [hpt,iInd mIoc,setIntegral_const,sEM,Measure.real,hlen t]
   rw [heq];exact hq2.const_mul _
 have hpq_prod:Integrable (fun z:ℝ × ℝ=>D.indicator (fun z=>p z.2*q z.1) z) (volume.prod volume):=by
  refine ((hp2_prod.add hq2_prod).const_mul (1 / 2:ℝ)).mono' (((hp_m.comp mSnd).mul (hq_m.comp mFst)).indicator hD_m).aestronglyMeasurable (oF fun z=>?_)
  dsimp only [Pi.add_apply]
  by_cases hz:z ∈ D
  ·rw [iM hz,iM hz,iM hz,rN (mul_nonneg (hp_nn _) (hq_nn _))]
   nlinarith [sN (p z.2 - q z.1)]
  ·simp [iNM hz]
 have hP_int:∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2^2) z ∂(volume.prod volume) = (2:ℝ)^j*∫ s,p s^2:=by
  rw [integral_prod_symm _ hp2_prod]
  have heq:(fun s:ℝ=>∫ t:ℝ,D.indicator (fun z=>p z.2^2) (t,s)) = fun s=>(2:ℝ)^j*p s^2:=by
   ext s
   have hpt:(fun t:ℝ=>D.indicator (fun z=>p z.2^2) (t,s)) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
    ext t;simp only [indicator,D,mem_setOf_eq,Set.mem_Ico]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [hpt,iInd measurableSet_Ico,setIntegral_const,sEM,Measure.real,hlen' s]
  rw [heq,iCM]
 have hQ_int:∫ z:ℝ × ℝ,D.indicator (fun z=>q z.1^2) z ∂(volume.prod volume) = (2:ℝ)^j*∫ t,q t^2:=by
  rw [integral_prod _ hq2_prod]
  have heq:(fun t:ℝ=>∫ s:ℝ,D.indicator (fun z=>q z.1^2) (t,s)) = fun t=>(2:ℝ)^j*q t^2:=by
   ext t
   have hpt:(fun s:ℝ=>D.indicator (fun z=>q z.1^2) (t,s)) = (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)).indicator (fun _=>q t^2):=by
    ext s;simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [hpt,iInd mIoc,setIntegral_const,sEM,Measure.real,hlen t]
  rw [heq,iCM]
 have hPQ_eq:∫ t:ℝ,(∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t) =
   ∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume):=by
  rw [integral_prod _ hpq_prod]
  congr 1;ext t
  rw [← iInd mIoc]
  congr 1;ext s
  simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
  have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
  ·rw [if_pos (hiff.mp h),if_pos h]
  ·rw [if_neg (fun h'=>h (hiff.mpr h')),if_neg h]
 rw [hPQ_eq]
 have hlam:∀ lam > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume) ≤ (lam / 2)*((2:ℝ)^j*∫ s,p s^2)+(1 / (2*lam))*((2:ℝ)^j*∫ t,q t^2):=by
  intro lam hlam_pos
  calc
   ∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume)
    ≤ ∫ z:ℝ × ℝ,((lam / 2)*D.indicator (fun z=>p z.2^2) z +
      (1 / (2*lam))*D.indicator (fun z=>q z.1^2) z) ∂(volume.prod volume):=by
     refine integral_mono hpq_prod ((hp2_prod.const_mul _).add (hq2_prod.const_mul _)) fun z=>?_
     by_cases hz:z ∈ D
     ·rw [iM hz,iM hz,iM hz]
      have hsq:0 ≤ (lam*p z.2 - q z.1)^2:=sN _
      have hdiv:0 ≤ (lam*p z.2 - q z.1)^2 / (2*lam):=div_nonneg hsq (by positivity)
      have hexp:(lam / 2)*p z.2^2+(1 / (2*lam))*q z.1^2 - p z.2*q z.1 =
        (lam*p z.2 - q z.1)^2 / (2*lam):=by field_simp [hlam_pos.ne'];ring
      linarith
     ·simp [iNM hz]
   _=(lam / 2)*((2:ℝ)^j*∫ s,p s^2)+(1 / (2*lam))*((2:ℝ)^j*∫ t,q t^2):=by
     rw [integral_add (hp2_prod.const_mul _) (hq2_prod.const_mul _),
      iCM,iCM,hP_int,hQ_int]
 set A:=∫ s,p s^2
 set B:=∫ t,q t^2
 have hA:0 ≤ A:=iN fun _=>sN _
 have hB:0 ≤ B:=iN fun _=>sN _
 by_cases hA0:A=0
 ·have hle:∀ ε > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume) ≤ ε:=by
   intro ε hε
   set lam:=(2:ℝ)^j*B / ε+1
   have hlam_pos:0 < lam:=by positivity
   have h1:=hlam lam hlam_pos
   rw [hA0,mul_zero,mul_zero,zero_add] at h1
   refine h1.trans ?_
   rw [one_div_mul_eq_div,div_le_iff₀ (by positivity:0 < 2*lam)]
   have:(2:ℝ)^j*B < ε*lam:=by
    dsimp only [lam]
    have:ε*((2:ℝ)^j*B / ε+1)=(2:ℝ)^j*B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have h0:∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume) ≤ 0:=by
   by_contra hgt;push_neg at hgt
   linarith [hle _ (half_pos hgt)]
  rw [hA0,Real.sqrt_zero,mul_zero,zero_mul];exact h0
 ·by_cases hB0:B=0
  ·have hle:∀ ε > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume) ≤ ε:=by
    intro ε hε
    set lam:=ε / ((2:ℝ)^j*A+1)
    have hlam_pos:0 < lam:=by positivity
    have h1:=hlam lam hlam_pos
    rw [hB0,mul_zero,mul_zero,add_zero] at h1
    refine h1.trans ?_
    have:lam*((2:ℝ)^j*A) ≤ ε:=by
     dsimp only [lam]
     rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
     nlinarith
    linarith
   have h0:∫ z:ℝ × ℝ,D.indicator (fun z=>p z.2*q z.1) z ∂(volume.prod volume) ≤ 0:=by
    by_contra hgt;push_neg at hgt
    linarith [hle _ (half_pos hgt)]
   rw [hB0,Real.sqrt_zero,mul_zero];exact h0
  ·have hA_pos:0 < A:=lt_of_le_of_ne hA (Ne.symm hA0)
   have hB_pos:0 < B:=lt_of_le_of_ne hB (Ne.symm hB0)
   set lam:=Real.sqrt B / Real.sqrt A
   have hlam_pos:0 < lam:=div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
   refine (hlam lam hlam_pos).trans_eq ?_
   have hsqA:Real.sqrt A*Real.sqrt A=A:=Real.mul_self_sqrt hA
   have hsqB:Real.sqrt B*Real.sqrt B=B:=Real.mul_self_sqrt hB
   have hAs_ne:Real.sqrt A ≠ 0:=(Real.sqrt_pos.mpr hA_pos).ne'
   have hBs_ne:Real.sqrt B ≠ 0:=(Real.sqrt_pos.mpr hB_pos).ne'
   dsimp only [lam]
   field_simp [hAs_ne,hBs_ne]
   nlinarith [hsqA,hsqB]
def Tj (j:ℤ) (P Q:ℝ→qa):ℂ :=
 ∫ t:ℝ,∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ
lemma ve (j:ℤ) {P Q:ℝ→qa}
  (hP_int:Integrable P volume) (hQ_int:Integrable Q volume)
  (hP1:∀ s,Integrable ((P s:qa):R3→ℂ) volume)
  (hQ1:∀ t,Integrable ((Q t:qa):R3→ℂ) volume)
  (hP1_L2:Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) volume)
  (hQ1_L2:Integrable (fun t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2) volume) :
  ‖Tj j P Q‖ ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(j:ℝ) / 2) *Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *Real.sqrt (∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by
 let P₀:=hP_int.aestronglyMeasurable.mk P
 let Q₀:=hQ_int.aestronglyMeasurable.mk Q
 have hP₀_sm:StronglyMeasurable P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hQ₀_sm:StronglyMeasurable Q₀:=hQ_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hP₀_ae:P =ᵐ[volume] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk
 have hQ₀_ae:Q =ᵐ[volume] Q₀:=hQ_int.aestronglyMeasurable.ae_eq_mk
 let p:ℝ→ℝ:=fun s=>(wQ 1 (P₀ s)).toReal
 let q:ℝ→ℝ:=fun t=>(wQ 1 (Q₀ t)).toReal
 have hp_m:Measurable p:=(w6 one_pos hP₀_sm).ennreal_toReal
 have hq_m:Measurable q:=(w6 one_pos hQ₀_sm).ennreal_toReal
 have hp_ae:∀ᵐ s,p s=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
  filter_upwards [hP₀_ae] with s hs
  dsimp only [p];rw [← hs]
  unfold wQ w0
  simp only [div_one,ENNReal.rpow_one,Real.rpow_one]
  rw [← oFi (hP1 s).norm (oF fun _=>nN _),toR (iN fun _=>nN _)]
 have hq_ae:∀ᵐ t,q t=∫ x:R3,‖(Q t:R3→ℂ) x‖:=by
  filter_upwards [hQ₀_ae] with t ht
  dsimp only [q];rw [← ht]
  unfold wQ w0
  simp only [div_one,ENNReal.rpow_one,Real.rpow_one]
  rw [← oFi (hQ1 t).norm (oF fun _=>nN _),toR (iN fun _=>nN _)]
 have hp2:Integrable (fun s=>p s^2) volume :=
  hP1_L2.congr (hp_ae.mono fun s hs=>by dsimp only;rw [hs])
 have hq2:Integrable (fun t=>q t^2) volume :=
  hQ1_L2.congr (hq_ae.mono fun t ht=>by dsimp only;rw [ht])
 have h2j_pos:(0:ℝ) < (2:ℝ)^j:=by positivity
 have hC:∀ t s:ℝ,s ∈ Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j) →‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *((∫ x:R3,‖(P s:R3→ℂ) x‖)*(∫ x:R3,‖(Q t:R3→ℂ) x‖)):=by
  intro t s hs
  have hts_ge:(2:ℝ)^j ≤ t - s:=by linarith [hs.2]
  have hts_pos:0 < t - s:=lt_of_lt_of_le h2j_pos hts_ge
  have hts_ne:t ≠ s:=sub_ne_zero.mp hts_pos.ne'
  have h1:=wj hts_ne (hP1 s) (hQ1 t)
  have habs:|t - s|=t - s:=abs_of_pos hts_pos
  rw [habs] at h1
  have hpow_le:(4*π*(t - s))^(-(3 / 2:ℝ)) ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2):=by
   rw [mul_rpow (by positivity) hts_pos.le]
   refine mL ?_ (by positivity)
   calc
    (t - s)^(-(3 / 2:ℝ)) ≤ ((2:ℝ)^j)^(-(3 / 2:ℝ)) :=
      rpow_le_rpow_of_nonpos h2j_pos hts_ge (by norm_num)
    _=(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2):=by
      rw [← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];congr 1;ring
  refine h1.trans ?_
  rw [mul_assoc]
  exact mR hpow_le (mul_nonneg (iN fun _=>nN _) (iN fun _=>nN _))
 have hinner_int:∀ t:ℝ,IntegrableOn (fun s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume:=fun t=>by
  have hsm:AEStronglyMeasurable (fun s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (volume.restrict (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j))) :=
   (q1 hP_int.aestronglyMeasurable.restrict).inner
    aestronglyMeasurable_const
  refine ((hP_int.norm.const_mul ‖Q t‖).integrableOn).mono' hsm (oF fun s=>?_)
  calc
   ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=norm_inner_le_norm _ _
   _=‖Q t‖*‖P s‖:=by rw [(q0 (-s)).norm_map,(q0 (-t)).norm_map,mul_comm]
 have hp_int_loc:∀ t:ℝ,IntegrableOn (fun s=>p s*q t) (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume:=fun t=>by
  have hp_Ioc:IntegrableOn p (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume:=by
   have h1:IntegrableOn (fun s=>(1:ℝ)+p s^2) (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume :=
    (iOC (hs:=measure_Ioc_lt_top.ne)).add hp2.integrableOn
   exact h1.mono' hp_m.aestronglyMeasurable (oF fun s=>by
    rw [rN ENNReal.toReal_nonneg];nlinarith [sN (p s - 1)])
  exact hp_Ioc.mul_const (q t)
 have houter_int:Integrable (fun t=>∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t) volume:=by
  have hD_m:MeasurableSet {z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)} :=
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have hlen:∀ t:ℝ,(volume (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j))).toReal=(2:ℝ)^j:=fun t=>by
   rw [Real.volume_Ioc,toR (by rw [zpow_add_one₀ (by norm_num)];linarith)]
   rw [zpow_add_one₀ (by norm_num)];ring
  have hlen':∀ s:ℝ,(volume (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=fun s=>by
   rw [Real.volume_Ico,toR (by rw [zpow_add_one₀ (by norm_num)];linarith)]
   rw [zpow_add_one₀ (by norm_num)];ring
  have hprod_p:Integrable (fun z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>p z.2^2) z) (volume.prod volume):=by
   rw [integrable_prod_iff' (by
   have hsm:Measurable (fun z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) z) :=
    ((hp_m.comp mSnd).pow_const 2).indicator hD_m
   exact hsm.aestronglyMeasurable)]
   refine ⟨oF fun s=>?_,?_⟩
   ·have heq:(fun t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
      (fun z=>p z.2^2) (t,s)) =
      (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
     ext t;simp only [indicator,mem_setOf_eq,Set.mem_Ico]
     have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
     ·rw [if_pos h,if_pos (hiff.mp h)]
     ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
    rw [heq];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
   ·have heq:(fun s:ℝ=>∫ t:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
      (fun z=>p z.2^2) (t,s)‖)=fun s=>(2:ℝ)^j*p s^2:=by
     ext s
     have hpt:(fun t:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
      ext t;simp only [indicator,mem_setOf_eq,Set.mem_Ico]
      have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
      ·rw [if_pos h,if_pos (hiff.mp h),rN (sN _)]
      ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h')),norm_zero]
     rw [hpt,iInd measurableSet_Ico,setIntegral_const,sEM,Measure.real,hlen' s]
    rw [heq];exact hp2.const_mul _
  have hprod_q:Integrable (fun z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>q z.1^2) z) (volume.prod volume):=by
   rw [integrable_prod_iff (by
   have hsm:Measurable (fun z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>q z.1^2) z) :=
    ((hq_m.comp mFst).pow_const 2).indicator hD_m
   exact hsm.aestronglyMeasurable)]
   refine ⟨oF fun t=>?_,?_⟩
   ·have heq:(fun s:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
      (fun z=>q z.1^2) (t,s)) =
      (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)).indicator (fun _=>q t^2):=by
     ext s;simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
     have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
     ·rw [if_pos h,if_pos (hiff.mp h)]
     ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
    rw [heq];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
   ·have heq:(fun t:ℝ=>∫ s:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
      (fun z=>q z.1^2) (t,s)‖)=fun t=>(2:ℝ)^j*q t^2:=by
     ext t
     have hpt:(fun s:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>q z.1^2) (t,s)‖) = (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)).indicator (fun _=>q t^2):=by
      ext s;simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
      have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
      ·rw [if_pos h,if_pos (hiff.mp h),rN (sN _)]
      ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h')),norm_zero]
     rw [hpt,iInd mIoc,setIntegral_const,sEM,Measure.real,hlen t]
    rw [heq];exact hq2.const_mul _
  have hprod_pq:Integrable (fun z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>p z.2*q z.1) z) (volume.prod volume):=by
   refine ((hprod_p.add hprod_q).const_mul (1 / 2:ℝ)).mono' (((hp_m.comp mSnd).mul (hq_m.comp mFst)).indicator hD_m).aestronglyMeasurable (oF fun z=>?_)
   dsimp only [Pi.add_apply]
   by_cases hz:z ∈ ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}:Set (ℝ × ℝ))
   ·rw [iM hz,iM hz,iM hz,rN (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    nlinarith [sN (p z.2 - q z.1)]
   ·simp [iNM hz]
  refine hprod_pq.integral_prod_left.congr (oF fun t=>?_)
  dsimp only;rw [← iInd mIoc]
  congr 1;ext s
  simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
  have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
  ·rw [if_pos h,if_pos (hiff.mp h)]
  ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
 have houter_norm_int:Integrable (fun t=>‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) volume:=by
  have hprod_sm:AEStronglyMeasurable (fun z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (volume.prod volume):=by
   have hD_m:MeasurableSet {z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)} :=
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   refine (AEStronglyMeasurable.inner ?_ ?_).indicator hD_m
   ·exact (q1 hP_int.aestronglyMeasurable).comp_snd
   ·exact (q1 hQ_int.aestronglyMeasurable).comp_fst
  have hsm:AEStronglyMeasurable (fun t=>∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) volume:=by
   refine hprod_sm.integral_prod_right'.congr (oF fun t=>?_)
   dsimp only;rw [← iInd mIoc]
   congr 1;ext s
   simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
   have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
   ·rw [if_pos h,if_pos (hiff.mp h)]
   ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
  have hbd_ae:∀ᵐ t,‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t:=by
   filter_upwards [hq_ae] with t hqt
   calc
    ‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
      ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
      ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
    _ ≤ ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
      ((4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2))*(p s*q t):=by
     refine integral_mono_ae (hinner_int t).norm ((hp_int_loc t).const_mul _) ?_
     filter_upwards [aRM mIoc,ae_restrict_of_ae hp_ae] with s hs hps
     rw [hps,hqt];exact hC t s hs
    _=(4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
      ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t:=iCM _ _
  exact (houter_int.const_mul _).mono' hsm.norm (hbd_ae.mono fun t ht=>by
   rwa [rN (nN _)])
 have hbd_ae:∀ᵐ t,‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t:=by
  filter_upwards [hq_ae] with t hqt
  calc
   ‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
     ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
   _ ≤ ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
     ((4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2))*(p s*q t):=by
    refine integral_mono_ae (hinner_int t).norm ((hp_int_loc t).const_mul _) ?_
    filter_upwards [aRM mIoc,ae_restrict_of_ae hp_ae] with s hs hps
    rw [hps,hqt];exact hC t s hs
   _=(4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
     ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t:=iCM _ _
 have hschur:=vb j hp_m hq_m (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) hp2 hq2
 have hp_sq_eq:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2 :=
  iCA (hp_ae.mono fun s hs=>by dsimp only;rw [hs])
 have hq_sq_eq:∫ t,q t^2=∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2 :=
  iCA (hq_ae.mono fun t ht=>by dsimp only;rw [ht])
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _ ≤ ∫ t,(4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
     ∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t :=
    integral_mono_ae houter_norm_int (houter_int.const_mul _) hbd_ae
  _=(4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
     ∫ t,∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s*q t :=
    iCM _ _
  _ ≤ (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
     ((2:ℝ)^j*Real.sqrt (∫ s,p s^2)*Real.sqrt (∫ t,q t^2)) :=
    mL hschur (by positivity)
  _=(4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(j:ℝ) / 2) *
     Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
     Real.sqrt (∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by
    rw [hp_sq_eq,hq_sq_eq]
    have hexp:(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2)*(2:ℝ)^j=(2:ℝ)^(-(j:ℝ) / 2):=by
     rw [← rpow_intCast (2:ℝ) j,← rpow_add (by norm_num:(0:ℝ) < 2)]
     congr 1;ring
    calc
     (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2) *
       ((2:ℝ)^j*Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
        Real.sqrt (∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2))
      = (4*π)^(-(3 / 2:ℝ))*((2:ℝ)^(-(3:ℝ)*(j:ℝ) / 2)*(2:ℝ)^j) *
       Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
       Real.sqrt (∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by ring
     _=_:=by rw [hexp]
lemma wT {a b:ℝ→ℝ}
  (ha_m:AEStronglyMeasurable a volume) (hb_m:AEStronglyMeasurable b volume)
  (ha_nn:∀ t,0 ≤ a t) (hb_nn:∀ t,0 ≤ b t)
  (ha2:Integrable (fun t=>a t^2) volume) (hb2:Integrable (fun t=>b t^2) volume) :
  ∫ t,a t*b t ≤ Real.sqrt (∫ t,a t^2)*Real.sqrt (∫ t,b t^2):=by
 have hab:Integrable (fun t=>a t*b t) volume:=by
  refine ((ha2.add hb2).const_mul (1 / 2:ℝ)).mono' (ha_m.mul hb_m) (oF fun t=>?_)
  dsimp only [Pi.add_apply]
  rw [rN (mul_nonneg (ha_nn t) (hb_nn t))]
  nlinarith [sN (a t - b t)]
 set A:=∫ t,a t^2
 set B:=∫ t,b t^2
 have hA:0 ≤ A:=iN fun _=>sN _
 have hB:0 ≤ B:=iN fun _=>sN _
 have hlam:∀ lam > (0:ℝ),∫ t,a t*b t ≤ (lam / 2)*A+(1 / (2*lam))*B:=fun lam hlam_pos=>by
  calc
   ∫ t,a t*b t
    ≤ ∫ t,((lam / 2)*a t^2+(1 / (2*lam))*b t^2):=by
     refine integral_mono hab ((ha2.const_mul _).add (hb2.const_mul _)) fun t=>?_
     have hsq:0 ≤ (lam*a t - b t)^2 / (2*lam):=div_nonneg (sN _) (by positivity)
     have hexp:(lam / 2)*a t^2+(1 / (2*lam))*b t^2 - a t*b t =
       (lam*a t - b t)^2 / (2*lam):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(lam / 2)*A+(1 / (2*lam))*B:=by
     rw [integral_add (ha2.const_mul _) (hb2.const_mul _),iCM,iCM]
 by_cases hA0:A=0
 ·have hle:∀ ε > (0:ℝ),∫ t,a t*b t ≤ ε:=fun ε hε=>by
   set lam:=B / ε+1
   have h1:=hlam lam (by positivity)
   rw [hA0,mul_zero,zero_add] at h1
   refine h1.trans ?_
   rw [one_div_mul_eq_div,div_le_iff₀ (by positivity:0 < 2*lam)]
   have:B < ε*lam:=by
    dsimp only [lam];have:ε*(B / ε+1)=B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have h0:∫ t,a t*b t ≤ 0:=by by_contra hgt;push_neg at hgt;linarith [hle _ (half_pos hgt)]
  rw [hA0,Real.sqrt_zero,zero_mul];exact h0
 ·by_cases hB0:B=0
  ·have hle:∀ ε > (0:ℝ),∫ t,a t*b t ≤ ε:=fun ε hε=>by
    set lam:=ε / (A+1)
    have h1:=hlam lam (by positivity)
    rw [hB0,mul_zero,add_zero] at h1
    refine h1.trans ?_
    have:lam*A ≤ ε:=by
     dsimp only [lam];rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];nlinarith
    linarith
   have h0:∫ t,a t*b t ≤ 0:=by by_contra hgt;push_neg at hgt;linarith [hle _ (half_pos hgt)]
   rw [hB0,Real.sqrt_zero,mul_zero];exact h0
  ·have hA_pos:0 < A:=lt_of_le_of_ne hA (Ne.symm hA0)
   have hB_pos:0 < B:=lt_of_le_of_ne hB (Ne.symm hB0)
   set lam:=Real.sqrt B / Real.sqrt A
   refine (hlam lam (div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos))).trans_eq ?_
   have hsqA:=Real.mul_self_sqrt hA
   have hsqB:=Real.mul_self_sqrt hB
   have hAs_ne:Real.sqrt A ≠ 0:=(Real.sqrt_pos.mpr hA_pos).ne'
   have hBs_ne:Real.sqrt B ≠ 0:=(Real.sqrt_pos.mpr hB_pos).ne'
   dsimp only [lam];field_simp [hAs_ne,hBs_ne];nlinarith [hsqA,hsqB]
lemma wS {E:Set ℝ} {L s:ℝ} (hL:0 < L)
  (hEsub:∀ r ∈ E,|r - s| ≤ L) :
  ∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))) ≤ oR (4*L^(1 / 2:ℝ)):=by
 have hsub:E ⊆ Icc (s - L) (s+L):=fun r hr=>by
  have h:=abs_le.mp (hEsub r hr)
  exact ⟨by linarith,by linarith⟩
 have hmono:=lintegral_mono_set (μ:=volume) (f:=fun r:ℝ=>oR (|r - s|^(-(1 / 2:ℝ)))) hsub
 refine hmono.trans ?_
 have hint_pos_ii:IntervalIntegrable (fun u:ℝ=>u^(-(1 / 2:ℝ))) volume 0 L :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:ℝ) < -(1 / 2:ℝ))
 have hint_pos:IntegrableOn (fun u:ℝ=>u^(-(1 / 2:ℝ))) (Ioc 0 L) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hint_pos_ii
 have hval_pos:∫ u in Ioc 0 L,u^(-(1 / 2:ℝ))=2*L^(1 / 2:ℝ):=by
  rw [← intervalIntegral.integral_of_le hL.le,integral_rpow (Or.inl (by norm_num:-(1:ℝ) < -(1 / 2:ℝ)))]
  norm_num [Real.zero_rpow (by norm_num:(1 / 2:ℝ) ≠ 0)];ring
 let g1:ℝ→ℝ:=(Ioc 0 L).indicator (fun u:ℝ=>u^(-(1 / 2:ℝ)))
 have hg1:Integrable g1 volume:=(iiIff mIoc).mpr hint_pos
 have hg2:Integrable (fun u:ℝ=>g1 (-u)) volume:=hg1.comp_neg
 have hsum_int:Integrable (fun u:ℝ=>g1 u+g1 (-u)) volume:=hg1.add hg2
 have hsum_val:∫ u:ℝ,(g1 u+g1 (-u))=4*L^(1 / 2:ℝ):=by
  rw [integral_add hg1 hg2,integral_neg_eq_self g1 volume,iInd mIoc,hval_pos];ring
 have hsh_int:Integrable (fun r:ℝ=>g1 (r - s)+g1 (-(r - s))) volume:=hsum_int.comp_sub_right s
 have hsh_val:∫ r:ℝ,(g1 (r - s)+g1 (-(r - s)))=4*L^(1 / 2:ℝ):=by
  rw [integral_sub_right_eq_self (fun u=>g1 u+g1 (-u)) s,hsum_val]
 have hae_eq:(fun r:ℝ=>(Icc (s - L) (s+L)).indicator (fun r=>|r - s|^(-(1 / 2:ℝ))) r) =ᵐ[volume] fun r:ℝ=>g1 (r - s)+g1 (-(r - s)):=by
  have hne:∀ᵐ r:ℝ ∂volume,r ≠ s:=measure_mono_null (fun r hr=>by simpa using hr) (measure_singleton s)
  filter_upwards [hne] with r hrs
  by_cases hmem:r ∈ Icc (s - L) (s+L)
  ·rw [iM hmem]
   rcases lt_or_gt_of_ne hrs with hlt | hgt
   ·have h1:r - s ∉ Ioc 0 L:=fun h=>not_lt.mpr h.1.le (sub_neg.mpr hlt)
    have h2:-(r - s) ∈ Ioc 0 L:=⟨by linarith,by linarith [hmem.1]⟩
    simp only [g1,iNM h1,iM h2,zero_add]
    rw [abs_of_neg (sub_neg.mpr hlt)]
   ·have h1:r - s ∈ Ioc 0 L:=⟨sub_pos.mpr hgt,by linarith [hmem.2]⟩
    have h2:-(r - s) ∉ Ioc 0 L:=fun h=>by linarith [h.1]
    simp only [g1,iM h1,iNM h2,add_zero]
    rw [abs_of_pos (sub_pos.mpr hgt)]
  ·rw [iNM hmem]
   have h1:r - s ∉ Ioc 0 L:=fun h=>hmem ⟨by linarith [h.1,hL],by linarith [h.2]⟩
   have h2:-(r - s) ∉ Ioc 0 L:=fun h=>hmem ⟨by linarith [h.2],by linarith [h.1,hL]⟩
   simp only [g1,iNM h1,iNM h2,add_zero]
 have hint_sh:IntegrableOn (fun r:ℝ=>|r - s|^(-(1 / 2:ℝ))) (Icc (s - L) (s+L)) volume :=
  (iiIff mIcc).mp (hsh_int.congr hae_eq.symm)
 have hval_sh:∫ r in Icc (s - L) (s+L),|r - s|^(-(1 / 2:ℝ))=4*L^(1 / 2:ℝ):=by
  rw [← iInd mIcc,iCA hae_eq,hsh_val]
 rw [← hval_sh,oFi hint_sh
  (oF fun _=>rNN (abs_nonneg _) _)]
lemma zc {E:Set ℝ} (hEm:MeasurableSet E) {L:ℝ} (hL:0 < L)
  (hEdiam:∀ s ∈ E,∀ r ∈ E,|r - s| ≤ L)
  {P:ℝ→qa} (hP_int:IntegrableOn P E volume)
  (hP1:∀ s ∈ E,Integrable (P s:R3→ℂ) volume)
  {p:ℝ→ℝ} (hp_m:Measurable p) (hp_nn:∀ s,0 ≤ p s)
  (hp_ae:∀ᵐ s ∂(volume.restrict E),p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ))
  (hp2_int:IntegrableOn (fun s=>p s^2) E volume) :
  ‖∫ s in E,q0 (-s) (P s)‖ ≤
   2*(4*π)^(-(1 / 4:ℝ))*L^(1 / 4:ℝ)*Real.sqrt (∫ s in E,p s^2):=by
 set v:qa:=∫ s in E,q0 (-s) (P s)
 have hE_int:IntegrableOn (fun s=>q0 (-s) (P s)) E volume :=
  qb hP_int
 have hinner_eq:⟪v,v⟫_ℂ=∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ:=by
  let Lv:qa →L[ℝ] ℂ :=
   {toLinearMap :=
     {toFun:=fun w=>⟪w,v⟫_ℂ
      map_add':=fun w1 w2=>inner_add_left w1 w2 v
      map_smul':=fun r w=>by
       simp only [RingHom.id_apply]
       change ⟪(r:ℂ) • w,v⟫_ℂ=(r:ℂ)*⟪w,v⟫_ℂ
       rw [inner_smul_left,Complex.conj_ofReal] }
    cont:=cId.inner cC }
  have h1:⟪v,v⟫_ℂ=∫ s in E,⟪q0 (-s) (P s),v⟫_ℂ:=(Lv.integral_comp_comm hE_int).symm
  rw [h1]
  refine setIntegral_congr_fun hEm fun s _=>?_
  exact ((innerSL ℂ (q0 (-s) (P s))).integral_comp_comm hE_int).symm
 have hnorm_sq_eq:‖v‖^2=‖⟪v,v⟫_ℂ‖:=by
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (nN v)]
 have hprod_int:Integrable (fun z:ℝ × ℝ=>‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖) ((volume.restrict E).prod (volume.restrict E)):=by
  have hsm:AEStronglyMeasurable (fun z:ℝ × ℝ=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ) ((volume.restrict E).prod (volume.restrict E)) :=
   AEStronglyMeasurable.inner
    (q1 hP_int.aestronglyMeasurable).comp_fst
    (q1 hP_int.aestronglyMeasurable).comp_snd
  exact (hP_int.norm.mul_prod hP_int.norm).mono' hsm.norm (oF fun z=>by
   rw [rN (nN _)]
   calc
    ‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖
     ≤ ‖q0 (-z.1) (P z.1)‖*‖q0 (-z.2) (P z.2)‖:=norm_inner_le_norm _ _
    _=‖P z.1‖*‖P z.2‖:=by rw [(q0 _).norm_map,(q0 _).norm_map])
 have hsq_le_int:‖v‖^2 ≤ ∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
  rw [hnorm_sq_eq,hinner_eq]
  calc
   ‖∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
    ≤ ∫ s in E,‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=nIL _
   _ ≤ ∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
     have h1:IntegrableOn (fun s=>‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖) E volume:=by
      have hsm:AEStronglyMeasurable (fun s=>∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ) (volume.restrict E):=by
       have hp:AEStronglyMeasurable (fun z:ℝ × ℝ=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ)
         ((volume.restrict E).prod (volume.restrict E)) :=
        AEStronglyMeasurable.inner
         (q1 hP_int.aestronglyMeasurable).comp_fst
         (q1 hP_int.aestronglyMeasurable).comp_snd
       exact hp.integral_prod_right'
      exact hprod_int.integral_prod_left.mono' hsm.norm (oF fun s=>by
       rw [rN (nN _)];exact nIL _)
     exact integral_mono h1 hprod_int.integral_prod_left fun s=>nIL _
 have hsq_le_lint:oR (‖v‖^2) ≤
   ∫⁻ s in E,∫⁻ r in E,oR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
  refine (oRl hsq_le_int).trans ?_
  rw [oFi hprod_int.integral_prod_left
   (oF fun s=>iN fun _=>nN _)]
  refine lintegral_mono_ae ?_
  filter_upwards [hprod_int.prod_right_ae] with s hs
  rw [oFi hs (oF fun _=>nN _)]
 have hpt_bound:∀ᵐ s ∂(volume.restrict E),∀ᵐ r ∂(volume.restrict E),oR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ oR ((4*π)^(-(1 / 2:ℝ)) / 2) *(oR (|r - s|^(-(1 / 2:ℝ))*p s^2) +oR (|r - s|^(-(1 / 2:ℝ))*p r^2)):=by
  filter_upwards [aRM hEm,hp_ae] with s hs hps
  have hne_ae:∀ᵐ r ∂(volume.restrict E),r ≠ s :=
   ae_restrict_of_ae (measure_mono_null (fun r hr=>by simpa using hr) (measure_singleton s))
  filter_upwards [aRM hEm,hp_ae,hne_ae] with r hr hpr hrs
  have hL2:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ ‖P s‖*‖P r‖:=by
   calc
    ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
     ≤ ‖q0 (-s) (P s)‖*‖q0 (-r) (P r)‖:=norm_inner_le_norm _ _
    _=‖P s‖*‖P r‖:=by rw [(q0 _).norm_map,(q0 _).norm_map]
  have hL1:=wj hrs (hP1 s hs) (hP1 r hr)
  have h1_pow:=rLP (nN _) hL1 (by norm_num:(0:ℝ) ≤ 1 / 3)
  have h2_pow:=rLP (nN _) hL2 (by norm_num:(0:ℝ) ≤ 2 / 3)
  have hrs_pos:0 < |r - s|:=abs_pos.mpr (sub_ne_zero.mpr hrs)
  have hps_nn:0 ≤ ∫ x:R3,‖(P s:R3→ℂ) x‖:=iN fun _=>nN _
  have hpr_nn:0 ≤ ∫ x:R3,‖(P r:R3→ℂ) x‖:=iN fun _=>nN _
  have hgeom:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ (4*π)^(-(1 / 2:ℝ))*|r - s|^(-(1 / 2:ℝ))*(p s*p r):=by
   have hself:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ =
     ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^(1 / 3:ℝ) *
     ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^(2 / 3:ℝ):=by
    by_cases h0:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖=0
    ·rw [h0,Real.zero_rpow (by norm_num),zero_mul]
    ·rw [← rpow_add (lt_of_le_of_ne (nN _) (Ne.symm h0))];norm_num
   rw [hself]
   have hmul:=mul_le_mul h1_pow h2_pow (rNN (nN _) _) (by positivity)
   refine hmul.trans_eq ?_
   have hps_eq:(∫ x:R3,‖(P s:R3→ℂ) x‖)^(1 / 3:ℝ)*‖P s‖^(2 / 3:ℝ)=p s:=by
    have hsq:((∫ x:R3,‖(P s:R3→ℂ) x‖)^(1 / 3:ℝ)*‖P s‖^(2 / 3:ℝ))^2=p s^2:=by
     rw [hps,mul_pow,← rpow_natCast _ 2,← rpow_mul hps_nn,← rpow_natCast _ 2,← rpow_mul (nN _)]
     norm_num
    nlinarith only [hsq,hp_nn s,mul_nonneg (rNN hps_nn (1 / 3:ℝ)) (rNN (nN (P s)) (2 / 3:ℝ))]
   have hpr_eq:(∫ x:R3,‖(P r:R3→ℂ) x‖)^(1 / 3:ℝ)*‖P r‖^(2 / 3:ℝ)=p r:=by
    have hsq:((∫ x:R3,‖(P r:R3→ℂ) x‖)^(1 / 3:ℝ)*‖P r‖^(2 / 3:ℝ))^2=p r^2:=by
     rw [hpr,mul_pow,← rpow_natCast _ 2,← rpow_mul hpr_nn,← rpow_natCast _ 2,← rpow_mul (nN _)]
     norm_num
    nlinarith only [hsq,hp_nn r,mul_nonneg (rNN hpr_nn (1 / 3:ℝ)) (rNN (nN (P r)) (2 / 3:ℝ))]
   have h4pi:((4*π*|r - s|)^(-(3 / 2:ℝ)))^(1 / 3:ℝ) = (4*π)^(-(1 / 2:ℝ))*|r - s|^(-(1 / 2:ℝ)):=by
    rw [← rpow_mul (by positivity),show -(3 / 2:ℝ)*(1 / 3:ℝ)=-(1 / 2:ℝ) by norm_num,mul_rpow (by positivity) hrs_pos.le]
   rw [mul_rpow (by positivity) hpr_nn,mul_rpow (by positivity) hps_nn,h4pi,mul_rpow (nN _) (nN _)]
   rw [← hps_eq,← hpr_eq];ring
  have hamgm:p s*p r ≤ (p s^2+p r^2) / 2:=by nlinarith only [sN (p s - p r)]
  have htot:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ ((4*π)^(-(1 / 2:ℝ)) / 2)*(|r - s|^(-(1 / 2:ℝ))*p s^2+|r - s|^(-(1 / 2:ℝ))*p r^2):=by
   calc
    _ ≤ (4*π)^(-(1 / 2:ℝ))*|r - s|^(-(1 / 2:ℝ))*((p s^2+p r^2) / 2) :=
      hgeom.trans (mL hamgm (by positivity))
    _=_:=by ring
  refine (oRl htot).trans_eq ?_
  rw [oRm (by positivity),oRa (by positivity) (by positivity)]
 have hm_term:∀ (f:ℝ × ℝ→ℝ),Measurable f →AEMeasurable (fun z:ℝ × ℝ=>oR (|z.2 - z.1|^(-(1 / 2:ℝ))*f z^2)) ((volume.restrict E).prod (volume.restrict E)):=fun f hf =>
  eOR.measurable.comp_aemeasurable
   ((((continuous_abs.measurable.comp (mSnd.sub mFst)).pow_const _).mul
    (hf.pow_const 2)).aemeasurable)
 have hterm_le:∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2) ≤ oR (4*L^(1 / 2:ℝ))*oR (∫ s in E,p s^2):=by
  have hsplit:∀ s:ℝ,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2) = oR (p s^2)*∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))):=fun s=>by
   rw [← lCM _ _ oNt]
   refine lC fun r=>by rw [mul_comm,oRm (by positivity)]
  simp_rw [hsplit]
  calc
   ∫⁻ s in E,oR (p s^2)*∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ)))
    ≤ ∫⁻ s in E,oR (p s^2)*oR (4*L^(1 / 2:ℝ)) :=
     sLM hEm fun s hs=>mul_le_mul' le_rfl (wS hL (hEdiam s hs))
   _=oR (4*L^(1 / 2:ℝ))*∫⁻ s in E,oR (p s^2):=by
     rw [← lCM _ _ oNt]
     refine lC fun s=>mul_comm _ _
   _=oR (4*L^(1 / 2:ℝ))*oR (∫ s in E,p s^2):=by
     rw [oFi hp2_int (oF fun _=>sN _)]
 have hterm_swap:∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p r^2) =
   ∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2):=by
  rw [lSwp (hm_term (fun z=>p z.2) (hp_m.comp mSnd))]
  refine lC fun s=>lC fun r=>?_
  rw [abs_sub_comm]
 have hdouble:oR (‖v‖^2) ≤ oR (4*(4*π)^(-(1 / 2:ℝ))*L^(1 / 2:ℝ)*∫ s in E,p s^2):=by
  calc
   oR (‖v‖^2)
    ≤ ∫⁻ s in E,∫⁻ r in E,oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
      (oR (|r - s|^(-(1 / 2:ℝ))*p s^2) +
      oR (|r - s|^(-(1 / 2:ℝ))*p r^2)) :=
     hsq_le_lint.trans (lintegral_mono_ae (hpt_bound.mono fun s hs=>lintegral_mono_ae hs))
   _=oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
      ((∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2)) +
      (∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p r^2))):=by
     have h1:∀ s,∫⁻ r in E,oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
       (oR (|r - s|^(-(1 / 2:ℝ))*p s^2) +
       oR (|r - s|^(-(1 / 2:ℝ))*p r^2)) =
       oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
       ((∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2)) +
       (∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p r^2))):=fun s=>by
      have hm1:Measurable (fun r:ℝ=>oR (|r - s|^(-(1 / 2:ℝ))*p s^2)) :=
       eOR.measurable.comp
        (((continuous_abs.measurable.comp (mId.sub mC)).pow_const _).mul mC)
      rw [lCM _ _ oNt,lintegral_add_left' hm1.aemeasurable]
     simp_rw [h1]
     rw [lCM _ _ oNt,
      lintegral_add_left' (Measurable.lintegral_prod_right' (f:=fun z:ℝ × ℝ =>
       oR (|z.2 - z.1|^(-(1 / 2:ℝ))*p z.1^2))
       (eOR.measurable.comp
        (((continuous_abs.measurable.comp (mSnd.sub mFst)).pow_const _).mul
         ((hp_m.comp mFst).pow_const 2)))).aemeasurable]
   _=oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
      (2*∫⁻ s in E,∫⁻ r in E,oR (|r - s|^(-(1 / 2:ℝ))*p s^2)):=by
     rw [hterm_swap,two_mul]
   _ ≤ oR ((4*π)^(-(1 / 2:ℝ)) / 2) *
      (2*(oR (4*L^(1 / 2:ℝ))*oR (∫ s in E,p s^2))) :=
     mul_le_mul' le_rfl (mul_le_mul' le_rfl hterm_le)
   _=oR (4*(4*π)^(-(1 / 2:ℝ))*L^(1 / 2:ℝ)*∫ s in E,p s^2):=by
     have hpint_nn:0 ≤ ∫ s in E,p s^2:=iN fun _=>sN _
     rw [show (2:ℝ≥0∞)=oR 2 by norm_num,
      ← oRm (by positivity),← oRm (by norm_num),
      ← oRm (by positivity)]
     congr 1;ring
 have hsq_real:‖v‖^2 ≤ 4*(4*π)^(-(1 / 2:ℝ))*L^(1 / 2:ℝ)*∫ s in E,p s^2 :=
  (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (iN fun _=>sN _))).mp hdouble
 have hsqrt:=Real.sqrt_le_sqrt hsq_real
 rw [Real.sqrt_sq (nN v)] at hsqrt
 refine hsqrt.trans_eq ?_
 have hpint_nn:0 ≤ ∫ s in E,p s^2:=iN fun _=>sN _
 rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
  show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
  Real.sqrt_eq_rpow ((4*π)^(-(1 / 2:ℝ))),← rpow_mul (by positivity),
  show -(1 / 2:ℝ)*(1 / 2:ℝ)=-(1 / 4:ℝ) by norm_num,
  Real.sqrt_eq_rpow (L^(1 / 2:ℝ)),← rpow_mul hL.le,
  show (1 / 2:ℝ)*(1 / 2:ℝ)=1 / 4 by norm_num]
lemma zu :
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ→qa),Integrable P volume→Integrable Q volume →(∀ s,Integrable (P s:R3→ℂ) volume) →Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) volume →Integrable (fun t=>‖Q t‖^2) volume →‖Tj j P Q‖ ≤ C*(2:ℝ)^(3*(j:ℝ) / 4) *Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) *Real.sqrt (∫ t,‖Q t‖^2):=by
 set C43:ℝ:=2*(4*π)^(-(1 / 4:ℝ))
 have hC43_pos:0 < C43:=by positivity
 refine ⟨C43,hC43_pos,fun j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩
 let P₀:=hP_int.aestronglyMeasurable.mk P
 have hP₀_sm:StronglyMeasurable P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hP₀_ae:P =ᵐ[volume] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk
 let p:ℝ→ℝ:=fun s=>(wQ 1 (P₀ s)).toReal^(1 / 3:ℝ)*‖P₀ s‖^(2 / 3:ℝ)
 have hp_m:Measurable p :=
  ((w6 one_pos hP₀_sm).ennreal_toReal.pow_const _).mul
   (hP₀_sm.norm.measurable.pow_const _)
 have hp_nn:∀ s,0 ≤ p s:=fun s=>mul_nonneg (rNN ENNReal.toReal_nonneg _) (rNN (nN _) _)
 have hp_sq_ae:∀ᵐ s,p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ):=by
  filter_upwards [hP₀_ae] with s hs
  dsimp only [p];rw [← hs]
  have hL1:(wQ 1 (P s)).toReal=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
   unfold wQ w0
   simp only [div_one,rpow_one,ENNReal.rpow_one]
   rw [← oFi (hP1 s).norm (oF fun _=>nN _),toR (iN fun _=>nN _)]
  rw [hL1,mul_pow,← rpow_natCast _ 2,← rpow_mul (iN fun _=>nN _),← rpow_natCast _ 2,← rpow_mul (nN _)]
  norm_num
 have hp2_int:Integrable (fun s=>p s^2) volume :=
  hP12_L2.congr (hp_sq_ae.mono fun s hs=>hs.symm)
 have h2j_pos:(0:ℝ) < (2:ℝ)^j:=by positivity
 have h2j1:(2:ℝ)^(j+1) - (2:ℝ)^j=(2:ℝ)^j:=by
  rw [zpow_add_one₀ (by norm_num:(2:ℝ) ≠ 0)];ring
 let a:ℝ→ℝ:=fun t=>Real.sqrt (∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),p s^2)
 have hD_m:MeasurableSet {z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)} :=
  (mLe mC (mFst.sub mSnd)).inter
   (mLt (mFst.sub mSnd) mC)
 have hlen':∀ s:ℝ,(volume (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=fun s=>by
  rw [Real.volume_Ico,toR (by linarith)];linarith [h2j1]
 have hp2_prod:Integrable (fun z:ℝ × ℝ =>
   ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
    (fun z=>p z.2^2) z) (volume.prod volume):=by
  rw [integrable_prod_iff' (by
   have hsm:Measurable (fun z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) z) :=
    ((hp_m.comp mSnd).pow_const 2).indicator hD_m
   exact hsm.aestronglyMeasurable)]
  refine ⟨oF fun s=>?_,?_⟩
  ·have heq:(fun t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>p z.2^2) (t,s)) =
     (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
    ext t;simp only [indicator,mem_setOf_eq,Set.mem_Ico]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [heq];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have heq:(fun s:ℝ=>∫ t:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>p z.2^2) (t,s)‖)=fun s=>(2:ℝ)^j*p s^2:=by
    ext s
    have hpt:(fun t:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
     ext t;simp only [indicator,mem_setOf_eq,Set.mem_Ico]
     have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
     ·rw [if_pos h,if_pos (hiff.mp h),rN (sN _)]
     ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h')),norm_zero]
    rw [hpt,iInd measurableSet_Ico,setIntegral_const,sEM,Measure.real,hlen' s]
   rw [heq];exact hp2_int.const_mul _
 have ha2_int:Integrable (fun t=>a t^2) volume:=by
  refine hp2_prod.integral_prod_left.congr (oF fun t=>?_)
  dsimp only [a]
  rw [Real.sq_sqrt (sIN mIoc fun _ _=>sN _),← iInd mIoc]
  congr 1;ext s
  simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
  have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
  ·rw [if_pos h,if_pos (hiff.mp h)]
  ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
 have ha_sm:AEStronglyMeasurable a volume:=by
  have heq:a=fun t=>Real.sqrt (a t^2):=by ext t;exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  rw [heq];exact Real.continuous_sqrt.comp_aestronglyMeasurable ha2_int.aestronglyMeasurable
 have ha2_eq:∫ t,a t^2=(2:ℝ)^j*∫ s,p s^2:=by
  have h1:∫ t,a t^2=∫ z:ℝ × ℝ,({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) z ∂(volume.prod volume):=by
   rw [integral_prod _ hp2_prod]
   congr 1;ext t
   dsimp only [a];rw [Real.sq_sqrt (sIN mIoc fun _ _=>sN _),← iInd mIoc]
   congr 1;ext s
   simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
   have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
   ·rw [if_pos (hiff.mp h),if_pos h]
   ·rw [if_neg (fun h'=>h (hiff.mpr h')),if_neg h]
  rw [h1,integral_prod_symm _ hp2_prod]
  have heq:(fun s:ℝ=>∫ t:ℝ,({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) (t,s))=fun s=>(2:ℝ)^j*p s^2:=by
   ext s
   have hpt:(fun t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator (fun z=>p z.2^2) (t,s)) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (fun _=>p s^2):=by
    ext t;simp only [indicator,mem_setOf_eq,Set.mem_Ico]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j ≤ t∧t < s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [hpt,iInd measurableSet_Ico,setIntegral_const,sEM,Measure.real,hlen' s]
  rw [heq,iCM]
 have hinner_bd:∀ t:ℝ,‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤
   C43*(2:ℝ)^((j:ℝ) / 4)*(a t*‖Q t‖):=by
  intro t
  set E:=Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)
  have hE_int:IntegrableOn (fun s=>q0 (-s) (P s)) E volume :=
   qb hP_int.integrableOn
  have hpull:(∫ s in E,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) =
    ⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
   let L:qa →L[ℝ] ℂ :=
    {toLinearMap :=
      {toFun:=fun v=>⟪v,q0 (-t) (Q t)⟫_ℂ
       map_add':=fun v w=>inner_add_left v w _
       map_smul':=fun r v=>by
        simp only [RingHom.id_apply]
        change ⟪(r:ℂ) • v,q0 (-t) (Q t)⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (Q t)⟫_ℂ
        rw [inner_smul_left,Complex.conj_ofReal] }
     cont:=cId.inner cC }
   exact L.integral_comp_comm hE_int
  rw [hpull]
  have hcs:‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤
    ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=norm_inner_le_norm _ _
    _=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by rw [(q0 (-t)).norm_map]
  have hEdiam:∀ s ∈ E,∀ r ∈ E,|r - s| ≤ (2:ℝ)^j:=fun s hs r hr =>
   abs_le.mpr ⟨by linarith [hs.1,hs.2,hr.1,hr.2,h2j1],by linarith [hs.1,hs.2,hr.1,hr.2,h2j1]⟩
  have hnorm_real:=zc mIoc h2j_pos hEdiam
   hP_int.integrableOn (fun s _=>hP1 s) hp_m hp_nn (ae_restrict_of_ae hp_sq_ae) hp2_int.integrableOn
  have h2pow:((2:ℝ)^j)^(1 / 4:ℝ)=(2:ℝ)^((j:ℝ) / 4):=by
   rw [← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];congr 1;ring
  rw [h2pow] at hnorm_real
  calc
   ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=hcs
   _ ≤ (C43*(2:ℝ)^((j:ℝ) / 4)*a t)*‖Q t‖:=mR hnorm_real (nN _)
   _=C43*(2:ℝ)^((j:ℝ) / 4)*(a t*‖Q t‖):=by ring
 have haQ_int:Integrable (fun t=>a t*‖Q t‖) volume:=by
  refine ((ha2_int.add hQ2_L2).const_mul (1 / 2:ℝ)).mono' (ha_sm.mul hQ_int.aestronglyMeasurable.norm) (oF fun t=>?_)
  dsimp only [Pi.add_apply]
  rw [rN (mul_nonneg (Real.sqrt_nonneg _) (nN _))]
  nlinarith [sN (a t - ‖Q t‖)]
 have houter_norm_int:Integrable (fun t=>‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) volume:=by
  have hprod_sm:AEStronglyMeasurable (fun z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}).indicator
     (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (volume.prod volume) :=
   (AEStronglyMeasurable.inner
    (q1 hP_int.aestronglyMeasurable).comp_snd
    (q1 hQ_int.aestronglyMeasurable).comp_fst).indicator hD_m
  have hsm:AEStronglyMeasurable (fun t=>∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) volume:=by
   refine hprod_sm.integral_prod_right'.congr (oF fun t=>?_)
   dsimp only;rw [← iInd mIoc]
   congr 1;ext s
   simp only [indicator,mem_setOf_eq,Set.mem_Ioc]
   have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
   ·rw [if_pos h,if_pos (hiff.mp h)]
   ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
  exact (haQ_int.const_mul _).mono' hsm.norm (oF fun t=>by
   rw [rN (nN _)];exact hinner_bd t)
 have hcs_t:=wT ha_sm hQ_int.aestronglyMeasurable.norm (fun _=>Real.sqrt_nonneg _) (fun _=>nN _) ha2_int hQ2_L2
 have hp_sq_eq:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ) :=
  iCA hp_sq_ae
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _ ≤ ∫ t,C43*(2:ℝ)^((j:ℝ) / 4)*(a t*‖Q t‖) :=
    integral_mono houter_norm_int (haQ_int.const_mul _) hinner_bd
  _=C43*(2:ℝ)^((j:ℝ) / 4)*∫ t,a t*‖Q t‖:=iCM _ _
  _ ≤ C43*(2:ℝ)^((j:ℝ) / 4)*(Real.sqrt (∫ t,a t^2)*Real.sqrt (∫ t,‖Q t‖^2)) :=
    mL hcs_t (by positivity)
  _=C43*(2:ℝ)^(3*(j:ℝ) / 4) *
     Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) *
     Real.sqrt (∫ t,‖Q t‖^2):=by
    rw [ha2_eq,Real.sqrt_mul h2j_pos.le,hp_sq_eq]
    have hsq2:Real.sqrt ((2:ℝ)^j)=(2:ℝ)^((j:ℝ) / 2):=by
     rw [Real.sqrt_eq_rpow,← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];congr 1;ring
    rw [hsq2]
    have hexp:(2:ℝ)^((j:ℝ) / 4)*(2:ℝ)^((j:ℝ) / 2)=(2:ℝ)^(3*(j:ℝ) / 4):=by
     rw [← rpow_add (by norm_num:(0:ℝ) < 2)];congr 1;ring
    calc
     C43*(2:ℝ)^((j:ℝ) / 4) *
       ((2:ℝ)^((j:ℝ) / 2) *
        Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) *
        Real.sqrt (∫ t,‖Q t‖^2))
      = C43*((2:ℝ)^((j:ℝ) / 4)*(2:ℝ)^((j:ℝ) / 2)) *
        Real.sqrt (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) *
        Real.sqrt (∫ t,‖Q t‖^2):=by ring
     _=_:=by rw [hexp]
lemma v5 :
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ→qa),Integrable P volume→Integrable Q volume →Integrable (fun s=>‖P s‖^2) volume →(∀ t,Integrable (Q t:R3→ℂ) volume) →Integrable (fun t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q t‖^(4 / 3:ℝ)) volume →‖Tj j P Q‖ ≤ C*(2:ℝ)^(3*(j:ℝ) / 4) *Real.sqrt (∫ s,‖P s‖^2) *Real.sqrt (∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q t‖^(4 / 3:ℝ)):=by
 obtain ⟨C,hC,hbd⟩:=zu
 refine ⟨C,hC,fun j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩
 let P':ℝ→qa:=fun s=>w8 (Q (-s))
 let Q':ℝ→qa:=fun t=>w8 (P (-t))
 have hP'_int:Integrable P' volume:=w8.integrable_comp hQ_int.comp_neg
 have hQ'_int:Integrable Q' volume:=w8.integrable_comp hP_int.comp_neg
 have hP'1:∀ s,Integrable (P' s:R3→ℂ) volume:=fun s =>
  ((hQ1 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hQ1 (-s)).aestronglyMeasurable)
   (oF fun x=>by simp)).congr (qT (Q (-s))).symm
 have hP'1_eq:∀ s,∫ x:R3,‖(P' s:R3→ℂ) x‖=∫ x:R3,‖(Q (-s):R3→ℂ) x‖:=fun s =>
  iCA ((qT (Q (-s))).mono fun x hx=>by dsimp only;rw [hx,nCj])
 have hP'12:Integrable (fun s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P' s‖^(4 / 3:ℝ)) volume:=by
  have heq:(fun s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P' s‖^(4 / 3:ℝ)) = fun s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q (-s)‖^(4 / 3:ℝ):=by
   ext s;rw [hP'1_eq s,wR]
  rw [heq];exact hQ12_L2.comp_neg
 have hQ'2:Integrable (fun t=>‖Q' t‖^2) volume:=by
  have heq:(fun t=>‖Q' t‖^2)=fun t=>‖P (-t)‖^2:=by ext t;rw [wR]
  rw [heq];exact hP2_L2.comp_neg
 have hTj_eq:Tj j P Q=Tj j P' Q':=by
  set D:Set (ℝ × ℝ):={z | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}
  have hD_m:MeasurableSet D :=
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have hprod_int:Integrable (fun z:ℝ × ℝ =>
    D.indicator (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (volume.prod volume):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 hP_int.aestronglyMeasurable).comp_snd (q1 hQ_int.aestronglyMeasurable).comp_fst).indicator hD_m
   refine (hQ_int.norm.mul_prod hP_int.norm).mono' hsm (oF fun z=>?_)
   by_cases hz:z ∈ D
   ·rw [iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=norm_inner_le_norm _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw [(q0 _).norm_map,(q0 _).norm_map,mul_comm]
   ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
  have hrew1:Tj j P Q=∫ z:ℝ × ℝ,D.indicator (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(volume.prod volume):=by
   rw [integral_prod _ hprod_int];dsimp only [Tj]
   refine iCA (oF fun t=>?_)
   dsimp only;rw [← iInd mIoc];congr 1;ext s
   simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
   by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
   ·rw [if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw [if_neg (fun h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  let e:ℝ × ℝ ≃ᵐ ℝ × ℝ :=
   (MeasurableEquiv.prodComm).trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ))
  have he_mp:MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
   Measure.measurePreserving_swap.trans
    ((Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume))
  rw [hrew1,← he_mp.integral_comp e.measurableEmbedding]
  have hprod2:Integrable (fun z:ℝ × ℝ =>
    D.indicator (fun z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z) (volume.prod volume):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 hP'_int.aestronglyMeasurable).comp_snd (q1 hQ'_int.aestronglyMeasurable).comp_fst).indicator hD_m
   refine (hQ'_int.norm.mul_prod hP'_int.norm).mono' hsm (oF fun z=>?_)
   by_cases hz:z ∈ D
   ·rw [iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P' z.2)‖*‖q0 (-z.1) (Q' z.1)‖:=norm_inner_le_norm _ _
     _=‖Q' z.1‖*‖P' z.2‖:=by rw [(q0 _).norm_map,(q0 _).norm_map,mul_comm]
   ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
  have hrew2:Tj j P' Q'=∫ z:ℝ × ℝ,D.indicator (fun z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z ∂(volume.prod volume):=by
   rw [integral_prod _ hprod2];dsimp only [Tj]
   refine iCA (oF fun t=>?_)
   dsimp only;rw [← iInd mIoc];congr 1;ext s
   simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
   by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
   ·rw [if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw [if_neg (fun h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  rw [hrew2]
  refine iCA (oF fun z=>?_)
  dsimp only
  have he_app:e z=(-z.2,-z.1):=rfl
  rw [he_app]
  have hD_eq:((-z.2,-z.1) ∈ D)↔(z ∈ D):=by
   simp only [D,mem_setOf_eq,sub_neg_eq_add,show -z.2+z.1=z.1 - z.2 by ring]
  by_cases hz:z ∈ D
  ·rw [iM (hD_eq.mpr hz),iM hz]
   dsimp only [P',Q']
   rw [neg_neg,neg_neg,← wD z.2,← wD z.1,vi]
  ·rw [iNM (fun h=>hz (hD_eq.mp h)),iNM hz]
 rw [hTj_eq]
 have h:=hbd j P' Q' hP'_int hQ'_int hP'1 hP'12 hQ'2
 have hI1:∫ s,(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P' s‖^(4 / 3:ℝ) =
   ∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q t‖^(4 / 3:ℝ):=by
  have heq:(fun s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P' s‖^(4 / 3:ℝ)) = fun s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q (-s)‖^(4 / 3:ℝ):=by
   ext s;rw [hP'1_eq s,wR]
  rw [heq]
  exact integral_neg_eq_self (fun t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2 / 3:ℝ)*‖Q t‖^(4 / 3:ℝ)) volume
 have hI2:∫ t,‖Q' t‖^2=∫ s,‖P s‖^2:=by
  have heq:(fun t=>‖Q' t‖^2)=fun t=>‖P (-t)‖^2:=by ext t;rw [wR]
  rw [heq];exact integral_neg_eq_self (fun s=>‖P s‖^2) volume
 rw [hI1,hI2] at h;linarith only [h]
lemma v3 (S:Finset ℤ) (k m:ℤ) :
  ∑ j ∈ S,min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
   ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5)) ≤
  7*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25):=by
 set X:ℝ:=((k:ℝ)+(m:ℝ)) / 5
 set Y:ℝ:=min (k:ℝ) (m:ℝ) / 5
 have hXY:X - 2*Y=|(k:ℝ) - (m:ℝ)| / 5:=by
  dsimp only [X,Y]
  rcases le_total (k:ℝ) (m:ℝ) with hkm | hmk
  ·rw [min_eq_left hkm,abs_of_nonpos (by linarith)];ring
  ·rw [min_eq_right hmk,abs_of_nonneg (by linarith)];ring
 set jstar:ℝ:=-(8 / 5:ℝ)*X - (4 / 5:ℝ)*Y
 set m0:ℤ:=Int.floor jstar
 have hm0_le:(m0:ℝ) ≤ jstar:=Int.floor_le jstar
 have hm0_gt:jstar < (m0:ℝ)+1:=Int.lt_floor_add_one jstar
 have hval1:-jstar / 2 - X=-|(k:ℝ) - (m:ℝ)| / 25:=by
  dsimp only [jstar];linarith [hXY]
 have hval2:3*jstar / 4+(X+Y)=-|(k:ℝ) - (m:ℝ)| / 25:=by
  dsimp only [jstar];linarith [hXY]
 have hgeom:∀ (r:ℝ),0 ≤ r → r < 1→∀ (T:Finset ℕ),∑ n ∈ T,r^n ≤ (1 - r)⁻¹:=by
  intro r hr0 hr1 T
  obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=by
   refine ⟨(T.sup id)+1,fun n hn=>Finset.mem_range.mpr ?_⟩
   exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
  calc
   ∑ n ∈ T,r^n ≤ ∑ n ∈ Finset.range N,r^n :=
     Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _=>pow_nonneg hr0 _)
   _=(1 - r^N) / (1 - r):=by
     rw [geom_sum_eq hr1.ne,← neg_div_neg_eq];ring
   _ ≤ 1 / (1 - r):=div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)
   _=(1 - r)⁻¹:=one_div _
 set S_hi:=S.filter (fun j=>m0 < j)
 set S_lo:=S.filter (fun j=>j ≤ m0)
 have hsplit:∑ j ∈ S,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y))) = (∑ j ∈ S_hi,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y)))) +(∑ j ∈ S_lo,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y)))):=by
  have hdisj:Disjoint S_hi S_lo :=
   Finset.disjoint_filter.mpr fun j _ h1 h2=>not_lt_of_ge h2 h1
  have hunion:S_hi ∪ S_lo=S:=by
   ext j;simp only [S_hi,S_lo,Finset.mem_union,Finset.mem_filter]
   constructor
   ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   ·intro h;rcases lt_or_ge m0 j with hlt | hge
    ·exact Or.inl ⟨h,hlt⟩
    ·exact Or.inr ⟨h,hge⟩
  rw [← Finset.sum_union hdisj,hunion]
 have hr1_lt:(2:ℝ)^(-(1 / 2:ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hr2_lt:(2:ℝ)^(-(3 / 4:ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hinv1:(1 - (2:ℝ)^(-(1 / 2:ℝ)))⁻¹ ≤ 4:=by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have hsq:((2:ℝ)^(-(1 / 2:ℝ)))^2=1 / 2:=by
   rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];norm_num
  have hlt34:(2:ℝ)^(-(1 / 2:ℝ)) ≤ 3 / 4:=by
   nlinarith [sN ((2:ℝ)^(-(1 / 2:ℝ)) - 3 / 4),rNN (by norm_num:(0:ℝ) ≤ 2) (-(1 / 2:ℝ))]
  linarith
 have hinv2:(1 - (2:ℝ)^(-(3 / 4:ℝ)))⁻¹ ≤ 3:=by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h4:((2:ℝ)^(-(3 / 4:ℝ)))^4=1 / 8:=by
   rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];norm_num
  have hle23:(2:ℝ)^(-(3 / 4:ℝ)) ≤ 2 / 3:=by
   have hpos:0 ≤ (2:ℝ)^(-(3 / 4:ℝ)):=by positivity
   by_contra hgt;push_neg at hgt
   have hpow4:(2 / 3:ℝ)^4 < ((2:ℝ)^(-(3 / 4:ℝ)))^4 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   rw [h4] at hpow4;norm_num at hpow4
  linarith
 have hhi:∑ j ∈ S_hi,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y))) ≤
   4*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25):=by
  let φ:ℤ→ℕ:=fun j=>(j - (m0+1)).toNat
  have hinj:Set.InjOn φ (S_hi:Set ℤ):=by
   intro j1 hj1 j2 hj2 heq
   have h1:m0+1 ≤ j1:=Int.add_one_le_of_lt (Finset.mem_filter.mp hj1).2
   have h2:m0+1 ≤ j2:=Int.add_one_le_of_lt (Finset.mem_filter.mp hj2).2
   dsimp only [φ] at heq
   have h1':((j1 - (m0+1)).toNat:ℤ)=j1 - (m0+1):=Int.toNat_of_nonneg (by omega)
   have h2':((j2 - (m0+1)).toNat:ℤ)=j2 - (m0+1):=Int.toNat_of_nonneg (by omega)
   omega
  calc
   ∑ j ∈ S_hi,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y)))
    ≤ ∑ j ∈ S_hi,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*((2:ℝ)^(-(1 / 2:ℝ)))^(φ j):=by
     refine Finset.sum_le_sum fun j hj=>(min_le_left _ _).trans ?_
     have hj_ge:m0+1 ≤ j:=Int.add_one_le_of_lt (Finset.mem_filter.mp hj).2
     have hφ_cast:(φ j:ℝ)=(j:ℝ) - ((m0:ℝ)+1):=by
      dsimp only [φ]
      have h1:((j - (m0+1)).toNat:ℤ)=j - (m0+1):=Int.toNat_of_nonneg (by omega)
      have h2:((j - (m0+1)).toNat:ℝ)=((j - (m0+1):ℤ):ℝ):=by exact_mod_cast h1
      rw [h2];push_cast;ring
     rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_add (by norm_num:(0:ℝ) < 2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) ?_
     rw [hφ_cast,← hval1];linarith
   _=(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*∑ j ∈ S_hi,((2:ℝ)^(-(1 / 2:ℝ)))^(φ j):=by
     rw [Finset.mul_sum]
   _=(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*∑ n ∈ S_hi.image φ,((2:ℝ)^(-(1 / 2:ℝ)))^n:=by
     rw [Finset.sum_image hinj]
   _ ≤ (2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(1 - (2:ℝ)^(-(1 / 2:ℝ)))⁻¹ :=
     mL (hgeom _ (by positivity) hr1_lt _) (by positivity)
   _ ≤ 4*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25):=by
     rw [mul_comm 4];exact mL hinv1 (by positivity)
 have hlo:∑ j ∈ S_lo,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y))) ≤
   3*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25):=by
  let ψ:ℤ→ℕ:=fun j=>(m0 - j).toNat
  have hinj:Set.InjOn ψ (S_lo:Set ℤ):=by
   intro j1 hj1 j2 hj2 heq
   have h1:j1 ≤ m0:=(Finset.mem_filter.mp hj1).2
   have h2:j2 ≤ m0:=(Finset.mem_filter.mp hj2).2
   dsimp only [ψ] at heq
   have h1':((m0 - j1).toNat:ℤ)=m0 - j1:=Int.toNat_of_nonneg (by omega)
   have h2':((m0 - j2).toNat:ℤ)=m0 - j2:=Int.toNat_of_nonneg (by omega)
   omega
  calc
   ∑ j ∈ S_lo,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y)))
    ≤ ∑ j ∈ S_lo,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*((2:ℝ)^(-(3 / 4:ℝ)))^(ψ j):=by
     refine Finset.sum_le_sum fun j hj=>(min_le_right _ _).trans ?_
     have hj_le:j ≤ m0:=(Finset.mem_filter.mp hj).2
     have hψ_cast:(ψ j:ℝ)=(m0:ℝ) - (j:ℝ):=by
      dsimp only [ψ]
      have h1:((m0 - j).toNat:ℤ)=m0 - j:=Int.toNat_of_nonneg (by omega)
      have h2:((m0 - j).toNat:ℝ)=((m0 - j:ℤ):ℝ):=by exact_mod_cast h1
      rw [h2];push_cast;ring
     rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_add (by norm_num:(0:ℝ) < 2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) ?_
     rw [hψ_cast,← hval2];linarith
   _=(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*∑ j ∈ S_lo,((2:ℝ)^(-(3 / 4:ℝ)))^(ψ j):=by
     rw [Finset.mul_sum]
   _=(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*∑ n ∈ S_lo.image ψ,((2:ℝ)^(-(3 / 4:ℝ)))^n:=by
     rw [Finset.sum_image hinj]
   _ ≤ (2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(1 - (2:ℝ)^(-(3 / 4:ℝ)))⁻¹ :=
     mL (hgeom _ (by positivity) hr2_lt _) (by positivity)
   _ ≤ 3*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25):=by
     rw [mul_comm 3];exact mL hinv2 (by positivity)
 have heq_arg:((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5=X+Y:=by dsimp only [X,Y];ring
 rw [heq_arg]
 change ∑ j ∈ S,min ((2:ℝ)^(-(j:ℝ) / 2 - X)) ((2:ℝ)^(3*(j:ℝ) / 4+(X+Y))) ≤ _
 rw [hsplit];linarith
lemma vc (K₀:ℕ) {A B:ℤ→ℝ} (hA:∀ k,0 ≤ A k) (hB:∀ m,0 ≤ B m) :
  ∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(A k*B m) ≤
  80*Real.sqrt (∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,A k^2) *Real.sqrt (∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,B m^2):=by
 set S:=Finset.Icc (-(K₀:ℤ)) K₀
 set r:ℝ:=(2:ℝ)^(-(1 / 25:ℝ))
 have hr0:0 ≤ r:=by positivity
 have hr_lt:r < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hinv_r:(1 - r)⁻¹ ≤ 39:=by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have hr_le:r ≤ 38 / 39:=by
   by_contra hgt;push_neg at hgt
   have h25:(38 / 39:ℝ)^25 < r^25:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   have hr25:r^25=1 / 2:=by
    dsimp only [r];rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];norm_num
   rw [hr25] at h25
   norm_num at h25
  linarith
 have hrow:∀ k:ℤ,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) ≤ 80:=by
  intro k
  have hgeom:∀ (T:Finset ℕ),∑ n ∈ T,r^n ≤ (1 - r)⁻¹:=by
   intro T
   obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N :=
    ⟨(T.sup id)+1,fun n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
   calc
    ∑ n ∈ T,r^n ≤ ∑ n ∈ Finset.range N,r^n :=
      Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _=>pow_nonneg hr0 _)
    _=(1 - r^N) / (1 - r):=by rw [geom_sum_eq hr_lt.ne,← neg_div_neg_eq];ring
    _ ≤ 1 / (1 - r):=div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)
    _=(1 - r)⁻¹:=one_div _
  set S1:=S.filter (fun m=>k ≤ m)
  set S2:=S.filter (fun m=>m < k)
  have hsplit:∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) = (∑ m ∈ S1,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)) +(∑ m ∈ S2,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)):=by
   have hdisj:Disjoint S1 S2:=Finset.disjoint_filter.mpr fun m _ h1 h2=>not_lt_of_ge h1 h2
   have hunion:S1 ∪ S2=S:=by
    ext m;simp only [S1,S2,Finset.mem_union,Finset.mem_filter]
    constructor
    ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    ·intro h;rcases le_or_gt k m with hle | hlt
     ·exact Or.inl ⟨h,hle⟩
     ·exact Or.inr ⟨h,hlt⟩
   rw [← Finset.sum_union hdisj,hunion]
  have h1:∑ m ∈ S1,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) ≤ (1 - r)⁻¹:=by
   let φ:ℤ→ℕ:=fun m=>(m - k).toNat
   have hinj:Set.InjOn φ (S1:Set ℤ):=by
    intro m1 hm1 m2 hm2 heq
    have h1':=(Finset.mem_filter.mp hm1).2
    have h2':=(Finset.mem_filter.mp hm2).2
    dsimp only [φ] at heq
    have a1:((m1 - k).toNat:ℤ)=m1 - k:=Int.toNat_of_nonneg (by omega)
    have a2:((m2 - k).toNat:ℤ)=m2 - k:=Int.toNat_of_nonneg (by omega)
    omega
   have heq:∑ m ∈ S1,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)=∑ m ∈ S1,r^(φ m):=by
    refine Finset.sum_congr rfl fun m hm=>?_
    have hkm:k ≤ m:=(Finset.mem_filter.mp hm).2
    have hφ:(φ m:ℝ)=(m:ℝ) - (k:ℝ):=by
     dsimp only [φ]
     have a1:((m - k).toNat:ℤ)=m - k:=Int.toNat_of_nonneg (by omega)
     have a2:((m - k).toNat:ℝ)=((m - k:ℤ):ℝ):=by exact_mod_cast a1
     rw [a2];push_cast;ring
    have habs:|(k:ℝ) - (m:ℝ)|=(m:ℝ) - (k:ℝ):=by
     rw [abs_of_nonpos (by exact_mod_cast (show k - m ≤ 0 by omega))];ring
    dsimp only [r]
    rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),hφ,habs];congr 1;ring
   rw [heq,← Finset.sum_image hinj];exact hgeom _
  have h2:∑ m ∈ S2,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) ≤ (1 - r)⁻¹:=by
   let ψ:ℤ→ℕ:=fun m=>(k - m).toNat
   have hinj:Set.InjOn ψ (S2:Set ℤ):=by
    intro m1 hm1 m2 hm2 heq
    have h1':=(Finset.mem_filter.mp hm1).2
    have h2':=(Finset.mem_filter.mp hm2).2
    dsimp only [ψ] at heq
    have a1:((k - m1).toNat:ℤ)=k - m1:=Int.toNat_of_nonneg (by omega)
    have a2:((k - m2).toNat:ℤ)=k - m2:=Int.toNat_of_nonneg (by omega)
    omega
   have heq:∑ m ∈ S2,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)=∑ m ∈ S2,r^(ψ m):=by
    refine Finset.sum_congr rfl fun m hm=>?_
    have hmk:m < k:=(Finset.mem_filter.mp hm).2
    have hψ:(ψ m:ℝ)=(k:ℝ) - (m:ℝ):=by
     dsimp only [ψ]
     have a1:((k - m).toNat:ℤ)=k - m:=Int.toNat_of_nonneg (by omega)
     have a2:((k - m).toNat:ℝ)=((k - m:ℤ):ℝ):=by exact_mod_cast a1
     rw [a2];push_cast;ring
    have habs:|(k:ℝ) - (m:ℝ)|=(k:ℝ) - (m:ℝ) :=
     abs_of_nonneg (by exact_mod_cast (show 0 ≤ k - m by omega))
    dsimp only [r]
    rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),hψ,habs];congr 1;ring
   rw [heq,← Finset.sum_image hinj];exact hgeom _
  rw [hsplit];linarith
 have hlam:∀ lam > (0:ℝ),∑ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(A k*B m) ≤
    80*((lam / 2)*(∑ k ∈ S,A k^2)+(1 / (2*lam))*(∑ m ∈ S,B m^2)):=by
  intro lam hlam_pos
  calc
   ∑ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(A k*B m)
    ≤ ∑ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) *
      ((lam / 2)*A k^2+(1 / (2*lam))*B m^2):=by
     refine Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun m _ =>
      mL ?_ (by positivity)
     have hsq:0 ≤ (lam*A k - B m)^2 / (2*lam):=div_nonneg (sN _) (by positivity)
     have hexp:(lam / 2)*A k^2+(1 / (2*lam))*B m^2 - A k*B m =
       (lam*A k - B m)^2 / (2*lam):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(lam / 2)*(∑ k ∈ S,A k^2*∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)) +
     (1 / (2*lam))*(∑ m ∈ S,B m^2*∑ k ∈ S,(2:ℝ)^(-|(m:ℝ) - (k:ℝ)| / 25)):=by
     have h1:∀ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25) *
       ((lam / 2)*A k^2+(1 / (2*lam))*B m^2) =
       (lam / 2)*(A k^2*∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)) +
       (1 / (2*lam))*∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*B m^2:=fun k _=>by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have:∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(lam / 2*A k^2) =
        lam / 2*(A k^2*∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)):=by
       rw [← Finset.sum_mul];ring
      have h2':∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(1 / (2*lam)*B m^2) =
        1 / (2*lam)*∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*B m^2:=by
       rw [Finset.mul_sum];refine Finset.sum_congr rfl fun m _=>by ring
      rw [this,h2']
     rw [Finset.sum_congr rfl h1,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
     congr 2
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun m _=>?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun k _=>?_
     rw [abs_sub_comm];ring
   _ ≤ (lam / 2)*(∑ k ∈ S,A k^2*80)+(1 / (2*lam))*(∑ m ∈ S,B m^2*80):=by
     refine add_le_add
      (mL (Finset.sum_le_sum fun k _=>mL (hrow k) (sN _)) (by positivity))
      (mL (Finset.sum_le_sum fun m _=>mL (hrow m) (sN _)) (by positivity))
   _=80*((lam / 2)*(∑ k ∈ S,A k^2)+(1 / (2*lam))*(∑ m ∈ S,B m^2)):=by
     rw [← Finset.sum_mul,← Finset.sum_mul];ring
 set SA:=∑ k ∈ S,A k^2
 set SB:=∑ m ∈ S,B m^2
 have hSA:0 ≤ SA:=Finset.sum_nonneg fun _ _=>sN _
 have hSB:0 ≤ SB:=Finset.sum_nonneg fun _ _=>sN _
 by_cases hSA0:SA=0
 ·have hA0:∀ k ∈ S,A k=0:=fun k hk =>
   sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sN _)).mp hSA0 k hk)
  rw [hSA0,Real.sqrt_zero,mul_zero,zero_mul]
  have:∑ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(A k*B m)=0 :=
   Finset.sum_eq_zero fun k hk=>Finset.sum_eq_zero fun m _=>by rw [hA0 k hk,zero_mul,mul_zero]
  linarith
 ·by_cases hSB0:SB=0
  ·have hB0:∀ m ∈ S,B m=0:=fun m hm =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sN _)).mp hSB0 m hm)
   rw [hSB0,Real.sqrt_zero,mul_zero]
   have:∑ k ∈ S,∑ m ∈ S,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(A k*B m)=0 :=
    Finset.sum_eq_zero fun k _=>Finset.sum_eq_zero fun m hm=>by rw [hB0 m hm,mul_zero,mul_zero]
   linarith
  ·have hSA_pos:0 < SA:=lt_of_le_of_ne hSA (Ne.symm hSA0)
   have hSB_pos:0 < SB:=lt_of_le_of_ne hSB (Ne.symm hSB0)
   set lam:=Real.sqrt SB / Real.sqrt SA
   refine (hlam lam (div_pos (Real.sqrt_pos.mpr hSB_pos) (Real.sqrt_pos.mpr hSA_pos))).trans_eq ?_
   have hsqA:=Real.mul_self_sqrt hSA
   have hsqB:=Real.mul_self_sqrt hSB
   have hAs_ne:Real.sqrt SA ≠ 0:=(Real.sqrt_pos.mpr hSA_pos).ne'
   have hBs_ne:Real.sqrt SB ≠ 0:=(Real.sqrt_pos.mpr hSB_pos).ne'
   dsimp only [lam];field_simp [hAs_ne,hBs_ne];nlinarith [hsqA,hsqB]
def q6 (F:ℝ→R3→ℂ) (k:ℤ) (s:ℝ) (x:R3):ℂ :=
 let c:=(∫ y:R3,‖F s y‖^(6 / 5:ℝ))^(5 / 6:ℝ)
 if 0 < c∧(2:ℝ)^k*c ≤ ‖F s x‖∧‖F s x‖ < (2:ℝ)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma ws :
  ∃ C_KT > (0:ℝ),∀ (a b:ℝ),a ≤ b→∀ (F G:ℝ→R3→ℂ),Measurable (uncurry F)→Measurable (uncurry G) →(∀ s ∉ Icc a b,F s=0)→(∀ t ∉ Icc a b,G t=0) →(∀ s,MemLp (F s) 2 volume)→(∀ t,MemLp (G t) 2 volume) →Integrable (fun s=>‖q4 (F s)‖) volume→Integrable (fun t=>‖q4 (G t)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →
   (∀ t,Integrable (fun x:R3=>‖G t x‖^(6 / 5:ℝ)) volume) →
   Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →
   Integrable (fun t=>(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →
   ‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q4 (F s)),q0 (-t) (q4 (G t))⟫_ℂ‖ ≤
    C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
 obtain ⟨C32,hC32_pos,hTj_32_2⟩:=zu
 obtain ⟨C23,hC23_pos,hTj_2_32⟩:=v5
 set C0:ℝ:=max ((4*π)^(-(3 / 2:ℝ))) (max C32 C23)
 have hC0_pos:0 < C0:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
 set C_KT:ℝ:=4*C0*7*80
 have hCKT_pos:0 < C_KT:=by positivity
 refine ⟨C_KT,hCKT_pos,fun a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩
 let cF:ℝ→ℝ:=fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
 let cG:ℝ→ℝ:=fun t=>(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
 have hcF_m:Measurable cF:=by
  have h1:Measurable (fun s=>∫ x:R3,‖F s x‖^(6 / 5:ℝ)) :=
   ((cN.measurable.comp hFm).pow_const (6 / 5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5 / 6:ℝ)
 have hcG_m:Measurable cG:=by
  have h1:Measurable (fun t=>∫ x:R3,‖G t x‖^(6 / 5:ℝ)) :=
   ((cN.measurable.comp hGm).pow_const (6 / 5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5 / 6:ℝ)
 have hatom_props:∀ (H:ℝ→R3→ℂ),Measurable (uncurry H) →(∀ s ∉ Icc a b,H s=0) →(∀ s,MemLp (H s) 2 volume) →(∀ s,Integrable (fun x:R3=>‖H s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →
   let cH:ℝ→ℝ:=fun s=>(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
   let α:ℤ→ℝ→ℝ:=fun k s =>
    if 0 < cH s then (2:ℝ)^((6:ℝ)*(k:ℝ) / 5) *(volume {x:R3 | (2:ℝ)^k*cH s ≤ ‖H s x‖∧‖H s x‖ < (2:ℝ)^(k+1)*cH s}).toReal else 0
   ∀ k:ℤ,Measurable (uncurry (q6 H k)) ∧(∀ s,MemLp (q6 H k s) 2 volume) ∧Integrable (fun s=>q4 (q6 H k s)) volume ∧Measurable (α k) ∧(∀ s,0 ≤ α k s∧α k s ≤ 1) ∧Integrable (fun s=>cH s^2*α k s) volume ∧(∀ s,Integrable (q6 H k s) volume) ∧(∀ s,Integrable (fun x:R3=>‖q6 H k s x‖^(3 / 2:ℝ)) volume) ∧Integrable (fun s=>(∫ x:R3,‖q6 H k s x‖)^2) volume ∧
    Integrable (fun s=>(∫ x:R3,‖q6 H k s x‖^(3 / 2:ℝ))^(4 / 3:ℝ)) volume ∧
    Integrable (fun s=>‖q4 (q6 H k s)‖^2) volume ∧
    (∫ s,(∫ x:R3,‖q6 H k s x‖)^2) ≤ 4*((2:ℝ)^(-(k:ℝ) / 5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,(∫ x:R3,‖q6 H k s x‖^(3 / 2:ℝ))^(4 / 3:ℝ)) ≤ 4*((2:ℝ)^((k:ℝ) / 5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,‖q4 (q6 H k s)‖^2) ≤ 4*((2:ℝ)^(2*(k:ℝ) / 5))^2*∫ s,cH s^2*α k s:=by
  intro H hHm hHsupp hH2 hH65 hH65_L2 cH α k
  have hcH_m:Measurable cH :=
   (((cN.measurable.comp hHm).pow_const (6 / 5:ℝ)).stronglyMeasurable.integral_prod_right.measurable).pow_const (5 / 6:ℝ)
  have hcH_nn:∀ s,0 ≤ cH s:=fun s=>rNN (iN fun _=>rNN (nN _) _) _
  have hcH_sq:∀ s,cH s^2=(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=fun s=>by
   dsimp only [cH];rw [← rpow_natCast,← rpow_mul (iN fun _=>rNN (nN _) _)]
   congr 1;norm_num
  have hcH_65:∀ s,cH s^(6 / 5:ℝ)=∫ x:R3,‖H s x‖^(6 / 5:ℝ):=fun s=>by
   dsimp only [cH];rw [← rpow_mul (iN fun _=>rNN (nN _) _)]
   norm_num
  let Sset:Set (ℝ × R3):={p | 0 < cH p.1∧(2:ℝ)^k*cH p.1 ≤ ‖H p.1 p.2‖∧‖H p.1 p.2‖ < (2:ℝ)^(k+1)*cH p.1}
  have hSset_m:MeasurableSet Sset :=
   (mLt mC (hcH_m.comp mFst)).inter
    ((mLe (mC.mul (hcH_m.comp mFst)) (cN.measurable.comp hHm)).inter
     (mLt (cN.measurable.comp hHm) (mC.mul (hcH_m.comp mFst))))
  have hkt_m:Measurable (uncurry (q6 H k)):=by
   have heq:uncurry (q6 H k)=Sset.indicator (uncurry H):=by
    ext ⟨s,x⟩;simp [q6,Sset,cH,indicator]
   rw [heq];exact hHm.indicator hSset_m
  have hkt_le:∀ s x,‖q6 H k s x‖ ≤ ‖H s x‖:=fun s x=>by
   dsimp only [q6];split_ifs
   ·exact le_rfl
   ·rw [norm_zero];exact nN _
  have hkt2:∀ s,MemLp (q6 H k s) 2 volume:=fun s =>
   (hH2 s).mono (hkt_m.comp (mC.prodMk mId)).aestronglyMeasurable
    (oF fun x=>hkt_le s x)
  let Ek:ℝ→Set R3:=fun s=>{x:R3 | (2:ℝ)^k*cH s ≤ ‖H s x‖∧‖H s x‖ < (2:ℝ)^(k+1)*cH s}
  have hEk_m:∀ s,MeasurableSet (Ek s):=fun s =>
   (mLe mC (cN.measurable.comp (hHm.comp (mC.prodMk mId)))).inter
    (mLt (cN.measurable.comp (hHm.comp (mC.prodMk mId))) mC)
  have hvol_le:∀ s,0 < cH s→volume (Ek s) ≤ oR ((2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)):=fun s hcs=>by
   have hmarkov:oR (((2:ℝ)^k*cH s)^(6 / 5:ℝ))*volume (Ek s) ≤
     ∫⁻ x,oR (‖H s x‖^(6 / 5:ℝ)):=by
    calc
     oR (((2:ℝ)^k*cH s)^(6 / 5:ℝ))*volume (Ek s)
      = ∫⁻ x in Ek s,oR (((2:ℝ)^k*cH s)^(6 / 5:ℝ)):=by
       rw [setLIntegral_const]
     _ ≤ ∫⁻ x in Ek s,oR (‖H s x‖^(6 / 5:ℝ)):=by
       refine sLM (hEk_m s) fun x hx=>oRl ?_
       exact rLP (by positivity) hx.1 (by norm_num)
     _ ≤ ∫⁻ x,oR (‖H s x‖^(6 / 5:ℝ)):=setLIntegral_le_lintegral _ _
   have hint_eq:∫⁻ x,oR (‖H s x‖^(6 / 5:ℝ))=oR (cH s^(6 / 5:ℝ)):=by
    rw [← oFi (hH65 s) (oF fun _=>rNN (nN _) _),hcH_65 s]
   rw [hint_eq,mul_rpow (by positivity) hcs.le,oRm (by positivity)] at hmarkov
   have hc_ne0:oR (cH s^(6 / 5:ℝ)) ≠ 0 :=
    (oRpos.mpr (rpow_pos_of_pos hcs _)).ne'
   have hc_top:oR (cH s^(6 / 5:ℝ)) ≠ ⊤:=oNt
   have h2_pos:(0:ℝ) < ((2:ℝ)^k)^(6 / 5:ℝ):=by positivity
   have h2_ne0:oR (((2:ℝ)^k)^(6 / 5:ℝ)) ≠ 0:=(oRpos.mpr h2_pos).ne'
   have hmul:oR (((2:ℝ)^k)^(6 / 5:ℝ))*volume (Ek s) ≤ 1:=by
    have h1:oR (cH s^(6 / 5:ℝ))*(oR (((2:ℝ)^k)^(6 / 5:ℝ))*volume (Ek s)) ≤ oR (cH s^(6 / 5:ℝ))*1:=by
     rw [mul_one,← mul_assoc,mul_comm (oR (cH s^(6 / 5:ℝ)))]
     exact hmarkov
    exact (ENNReal.mul_le_mul_iff_right hc_ne0 hc_top).mp h1
   calc
    volume (Ek s)
     = (oR (((2:ℝ)^k)^(6 / 5:ℝ)))⁻¹ *
       (oR (((2:ℝ)^k)^(6 / 5:ℝ))*volume (Ek s)):=by
      rw [← mul_assoc,ENNReal.inv_mul_cancel h2_ne0 oNt,one_mul]
    _ ≤ (oR (((2:ℝ)^k)^(6 / 5:ℝ)))⁻¹*1:=by gcongr
    _=oR ((2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)):=by
      rw [mul_one,← ENNReal.ofReal_inv_of_pos h2_pos]
      congr 1
      rw [← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_neg (by norm_num:(0:ℝ) ≤ 2)]
      congr 1;ring
  have hα_m':Measurable (α k):=by
   have heq:α k=fun s=>(2:ℝ)^((6:ℝ)*(k:ℝ) / 5) *(∫⁻ x:R3,Sset.indicator (fun _=>(1:ℝ≥0∞)) (s,x)).toReal:=by
    ext s;dsimp only [α]
    by_cases hcs:0 < cH s
    ·rw [if_pos hcs];congr 2
     rw [← lintegral_indicator_one (hEk_m s)]
     refine lC fun x=>?_;simp [indicator,Ek,Sset,hcs]
    ·rw [if_neg hcs]
     have h0:∀ x,Sset.indicator (fun _=>(1:ℝ≥0∞)) (s,x)=0:=fun x=>by
      simp [indicator,Sset,hcs]
     simp [h0]
   rw [heq]
   exact mC.mul (Measurable.lintegral_prod_right' (mC.indicator hSset_m)).ennreal_toReal
  have hα_bd:∀ s,0 ≤ α k s∧α k s ≤ 1:=fun s=>by
   dsimp only [α]
   by_cases hcs:0 < cH s
   ·rw [if_pos hcs]
    refine ⟨by positivity,?_⟩
    have hv:=ENNReal.toReal_mono oNt (hvol_le s hcs)
    rw [toR (by positivity)] at hv
    calc
     (2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*(volume (Ek s)).toReal
      ≤ (2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*(2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5) :=
       mL hv (by positivity)
     _=1:=by rw [← rpow_add (by norm_num:(0:ℝ) < 2),show (6:ℝ)*(k:ℝ) / 5+-(6:ℝ)*(k:ℝ) / 5=0 by ring,rpow_zero]
   ·rw [if_neg hcs];exact ⟨le_rfl,zero_le_one⟩
  have hα_int:Integrable (fun s=>cH s^2*α k s) volume:=by
   have hc2_int:Integrable (fun s=>cH s^2) volume :=
    hH65_L2.congr (oF fun s=>(hcH_sq s).symm)
   refine hc2_int.mono' ((hcH_m.pow_const 2).mul hα_m').aestronglyMeasurable (oF fun s=>?_)
   rw [rN (mul_nonneg (sN _) (hα_bd s).1)]
   exact mul_le_of_le_one_right (sN _) (hα_bd s).2
  have hLp_pt:∀ (p:ℝ),1 ≤ p→p ≤ 2→∀ s,Integrable (fun x:R3=>‖q6 H k s x‖^p) volume ∧(∫ x:R3,‖q6 H k s x‖^p)^(2 / p) ≤
     4*((2:ℝ)^((k:ℝ)*(1 - 6 / (5*p))))^2*(cH s^2*α k s):=by
   intro p hp1 hp2 s
   have hp0:0 < p:=by linarith
   by_cases hcs:0 < cH s
   ·have hvol_fin:volume (Ek s) ≠ ⊤:=(lt_of_le_of_lt (hvol_le s hcs) ENNReal.ofReal_lt_top).ne
    have hdom:Integrable (fun x:R3=>(Ek s).indicator (fun _=>((2:ℝ)^(k+1)*cH s)^p) x) volume :=
     (iiIff (hEk_m s)).mpr (iOC (hs:=hvol_fin))
    have hkt_s_m:Measurable (q6 H k s):=hkt_m.comp (mC.prodMk mId)
    have hle_pt:∀ x,‖q6 H k s x‖^p ≤ (Ek s).indicator (fun _=>((2:ℝ)^(k+1)*cH s)^p) x:=fun x=>by
     by_cases hx:x ∈ Ek s
     ·rw [iM hx]
      have heq:q6 H k s x=H s x:=by dsimp only [q6];rw [if_pos ⟨hcs,hx.1,hx.2⟩]
      rw [heq];exact rLP (nN _) hx.2.le hp0.le
     ·rw [iNM hx]
      have heq:q6 H k s x=0:=by
       dsimp only [q6];rw [if_neg (fun h=>hx ⟨h.2.1,h.2.2⟩)]
      rw [heq,norm_zero,Real.zero_rpow hp0.ne']
    have hint_p:Integrable (fun x:R3=>‖q6 H k s x‖^p) volume :=
     hdom.mono' ((cN.measurable.comp hkt_s_m).pow_const p).aestronglyMeasurable
      (oF fun x=>by rw [rN (rNN (nN _) _)];exact hle_pt x)
    refine ⟨hint_p,?_⟩
    have hint_le:∫ x:R3,‖q6 H k s x‖^p ≤ ((2:ℝ)^(k+1)*cH s)^p*(volume (Ek s)).toReal:=by
     calc
      ∫ x:R3,‖q6 H k s x‖^p
       ≤ ∫ x:R3,(Ek s).indicator (fun _=>((2:ℝ)^(k+1)*cH s)^p) x :=
        integral_mono hint_p hdom hle_pt
      _=((2:ℝ)^(k+1)*cH s)^p*(volume (Ek s)).toReal:=by
        rw [iInd (hEk_m s),setIntegral_const,sEM,Measure.real,mul_comm]
    have hvol_eq:(volume (Ek s)).toReal=(2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)*α k s:=by
     dsimp only [α];rw [if_pos hcs,← mul_assoc,← rpow_add (by norm_num:(0:ℝ) < 2),
      show -(6:ℝ)*(k:ℝ) / 5+(6:ℝ)*(k:ℝ) / 5=0 by ring,rpow_zero,one_mul]
    rw [hvol_eq] at hint_le
    have hrew:((2:ℝ)^(k+1)*cH s)^p*((2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)*α k s) = (2:ℝ)^p*(2:ℝ)^((k:ℝ)*(p - 6 / 5))*cH s^p*α k s:=by
     rw [zpow_add_one₀ (by norm_num:(2:ℝ) ≠ 0),mul_comm ((2:ℝ)^k) 2,mul_assoc,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hcs.le,← rpow_intCast (2:ℝ) k,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
     have:(2:ℝ)^((k:ℝ)*p)*(2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)=(2:ℝ)^((k:ℝ)*(p - 6 / 5)):=by
      rw [← rpow_add (by norm_num:(0:ℝ) < 2)];congr 1;ring
     calc
      (2:ℝ)^p*((2:ℝ)^((k:ℝ)*p)*cH s^p)*((2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5)*α k s)
       = (2:ℝ)^p*((2:ℝ)^((k:ℝ)*p)*(2:ℝ)^(-(6:ℝ)*(k:ℝ) / 5))*cH s^p*α k s:=by ring
      _=_:=by rw [this]
    rw [hrew] at hint_le
    calc
     (∫ x:R3,‖q6 H k s x‖^p)^(2 / p)
      ≤ ((2:ℝ)^p*(2:ℝ)^((k:ℝ)*(p - 6 / 5))*cH s^p*α k s)^(2 / p) :=
       rLP (iN fun _=>rNN (nN _) _) hint_le (by positivity)
     _=4*((2:ℝ)^((k:ℝ)*(1 - 6 / (5*p))))^2*cH s^2*(α k s)^(2 / p):=by
       rw [mul_rpow (by positivity) (hα_bd s).1,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),
        ← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_mul (by norm_num:(0:ℝ) ≤ 2),
        ← rpow_mul (hcH_nn s)]
       have h1:p*(2 / p)=2:=by field_simp [hp0.ne']
       have h2:(2:ℝ)^(p*(2 / p))=4:=by rw [h1];norm_num
       have h3:(2:ℝ)^((k:ℝ)*(p - 6 / 5)*(2 / p))=((2:ℝ)^((k:ℝ)*(1 - 6 / (5*p))))^2:=by
        rw [← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)];congr 1;field_simp [hp0.ne'];ring
       have h4:cH s^(p*(2 / p))=cH s^2:=by rw [h1,rpow_two]
       rw [h2,h3,h4]
     _ ≤ 4*((2:ℝ)^((k:ℝ)*(1 - 6 / (5*p))))^2*(cH s^2*α k s):=by
       rw [mul_assoc (4*_)]
       refine mL (mL ?_ (sN _)) (by positivity)
       have hge1:(1:ℝ) ≤ 2 / p:=(one_le_div hp0).mpr hp2
       calc
        (α k s)^(2 / p) ≤ (α k s)^(1:ℝ) :=
          rpow_le_rpow_of_exponent_ge' (hα_bd s).1 (hα_bd s).2 zero_le_one hge1
        _=α k s:=rpow_one _
   ·have h0:∀ x,q6 H k s x=0:=fun x=>by dsimp only [q6];rw [if_neg (fun h=>hcs h.1)]
    have h0p:∀ x:R3,‖q6 H k s x‖^p=0:=fun x=>by simp [h0 x,Real.zero_rpow hp0.ne']
    simp_rw [h0p]
    refine ⟨integrable_zero _ _ _,?_⟩
    rw [integral_zero,Real.zero_rpow (by positivity:(2 / p:ℝ) ≠ 0)]
    exact mul_nonneg (by positivity) (mul_nonneg (sN _) (hα_bd s).1)
  have h1_int:∀ s,Integrable (q6 H k s) volume:=fun s=>by
   have h:=(hLp_pt 1 le_rfl (by norm_num) s).1
   have hm:AEStronglyMeasurable (q6 H k s) volume :=
    (hkt_m.comp (mC.prodMk mId)).aestronglyMeasurable
   exact (h.congr (oF fun x=>by dsimp only;rw [rpow_one])).mono' hm (oF fun _=>le_rfl)
  have h32_int:∀ s,Integrable (fun x:R3=>‖q6 H k s x‖^(3 / 2:ℝ)) volume:=fun s =>
   (hLp_pt (3 / 2) (by norm_num) (by norm_num) s).1
  have hL1_L2_int:Integrable (fun s=>(∫ x:R3,‖q6 H k s x‖)^2) volume:=by
   have hsm:AEStronglyMeasurable (fun s=>(∫ x:R3,‖q6 H k s x‖)^2) volume :=
    ((show StronglyMeasurable (fun p:ℝ × R3=>‖q6 H k p.1 p.2‖) from
     (cN.measurable.comp hkt_m).stronglyMeasurable).integral_prod_right.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(-(k:ℝ) / 5))^2)).mono' hsm (oF fun s=>?_)
   rw [rN (sN _)]
   have h:=(hLp_pt 1 le_rfl (by norm_num) s).2
   simp only [rpow_one,div_one,rpow_two] at h
   rwa [show (k:ℝ)*(1 - 6 / (5*1))=-(k:ℝ) / 5 by ring] at h
  have hL32_L2_int:Integrable (fun s=>(∫ x:R3,‖q6 H k s x‖^(3 / 2:ℝ))^(4 / 3:ℝ)) volume:=by
   have hsm:AEStronglyMeasurable (fun s=>(∫ x:R3,‖q6 H k s x‖^(3 / 2:ℝ))^(4 / 3:ℝ)) volume :=
    (((show StronglyMeasurable (fun p:ℝ × R3=>‖q6 H k p.1 p.2‖^(3 / 2:ℝ)) from
     ((cN.measurable.comp hkt_m).pow_const (3 / 2:ℝ)).stronglyMeasurable).integral_prod_right.measurable).pow_const (4 / 3:ℝ)).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^((k:ℝ) / 5))^2)).mono' hsm (oF fun s=>?_)
   rw [rN (rNN (iN fun _=>rNN (nN _) _) _)]
   have h:=(hLp_pt (3 / 2) (by norm_num) (by norm_num) s).2
   rwa [show (2:ℝ) / (3 / 2:ℝ)=4 / 3 by norm_num,show (k:ℝ)*(1 - 6 / (5*(3 / 2:ℝ)))=(k:ℝ) / 5 by ring] at h
  have hL2_L2_int:Integrable (fun s=>‖q4 (q6 H k s)‖^2) volume:=by
   have hsm:AEStronglyMeasurable (fun s=>‖q4 (q6 H k s)‖^2) volume :=
    ((q7 hkt_m hkt2).norm.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(2*(k:ℝ) / 5))^2)).mono' hsm (oF fun s=>?_)
   rw [rN (sN _),wf (hkt2 s)]
   have h:=(hLp_pt 2 (by norm_num) le_rfl s).2
   simp only [rpow_two,div_self (by norm_num:(2:ℝ) ≠ 0),rpow_one] at h
   rwa [show (k:ℝ)*(1 - 6 / (5*2:ℝ))=2*(k:ℝ) / 5 by ring] at h
  have hL2_L1_int:Integrable (fun s=>q4 (q6 H k s)) volume:=by
   have hsm:AEStronglyMeasurable (fun s=>q4 (q6 H k s)) volume :=
    (q7 hkt_m hkt2).aestronglyMeasurable
   have hsupp:∀ s ∉ Icc a b,q4 (q6 H k s)=0:=fun s hs=>by
    have h0:q6 H k s=0:=by ext x;simp [q6,hHsupp s hs]
    rw [h0,z6]
   have hdom:Integrable (fun s=>(Icc a b).indicator (fun s=>1+‖q4 (q6 H k s)‖^2) s) volume :=
    (iiIff mIcc).mpr
     ((iOC (hs:=measure_Icc_lt_top.ne)).add hL2_L2_int.integrableOn)
   refine hdom.mono' hsm (oF fun s=>?_)
   by_cases hs:s ∈ Icc a b
   ·rw [iM hs];nlinarith [sN (‖q4 (q6 H k s)‖ - 1)]
   ·rw [iNM hs,hsupp s hs,norm_zero]
  have hL1_bd:(∫ s,(∫ x:R3,‖q6 H k s x‖)^2) ≤ 4*((2:ℝ)^(-(k:ℝ) / 5))^2*∫ s,cH s^2*α k s:=by
   rw [← iCM]
   refine integral_mono hL1_L2_int (hα_int.const_mul _) fun s=>?_
   have h:=(hLp_pt 1 le_rfl (by norm_num) s).2
   simp only [rpow_one,div_one,rpow_two] at h
   rwa [show (k:ℝ)*(1 - 6 / (5*1))=-(k:ℝ) / 5 by ring] at h
  have hL32_bd:(∫ s,(∫ x:R3,‖q6 H k s x‖^(3 / 2:ℝ))^(4 / 3:ℝ)) ≤
    4*((2:ℝ)^((k:ℝ) / 5))^2*∫ s,cH s^2*α k s:=by
   rw [← iCM]
   refine integral_mono hL32_L2_int (hα_int.const_mul _) fun s=>?_
   have h:=(hLp_pt (3 / 2) (by norm_num) (by norm_num) s).2
   rwa [show (2:ℝ) / (3 / 2:ℝ)=4 / 3 by norm_num,show (k:ℝ)*(1 - 6 / (5*(3 / 2:ℝ)))=(k:ℝ) / 5 by ring] at h
  have hL2_bd:(∫ s,‖q4 (q6 H k s)‖^2) ≤ 4*((2:ℝ)^(2*(k:ℝ) / 5))^2*∫ s,cH s^2*α k s:=by
   rw [← iCM]
   refine integral_mono hL2_L2_int (hα_int.const_mul _) fun s=>?_
   rw [wf (hkt2 s)]
   have h:=(hLp_pt 2 (by norm_num) le_rfl s).2
   simp only [rpow_two,div_self (by norm_num:(2:ℝ) ≠ 0),rpow_one] at h
   rwa [show (k:ℝ)*(1 - 6 / (5*2:ℝ))=2*(k:ℝ) / 5 by ring] at h
  exact ⟨hkt_m,hkt2,hL2_L1_int,hα_m',hα_bd,hα_int,h1_int,h32_int,hL1_L2_int,hL32_L2_int,hL2_L2_int,hL1_bd,hL32_bd,hL2_bd⟩
 have hFp:=hatom_props F hFm hFsupp hF2 hF65 hF65_L2
 have hGp:=hatom_props G hGm hGsupp hG2 hG65 hG65_L2
 let αF:ℤ→ℝ→ℝ:=fun k s =>
  if 0 < cF s then (2:ℝ)^((6:ℝ)*(k:ℝ) / 5) *(volume {x:R3 | (2:ℝ)^k*cF s ≤ ‖F s x‖∧‖F s x‖ < (2:ℝ)^(k+1)*cF s}).toReal else 0
 let αG:ℤ→ℝ→ℝ:=fun m t =>
  if 0 < cG t then (2:ℝ)^((6:ℝ)*(m:ℝ) / 5) *(volume {x:R3 | (2:ℝ)^m*cG t ≤ ‖G t x‖∧‖G t x‖ < (2:ℝ)^(m+1)*cG t}).toReal else 0
 have hsum_α_le:∀ (H:ℝ→R3→ℂ),Measurable (uncurry H) →(∀ s,Integrable (fun x:R3=>‖H s x‖^(6 / 5:ℝ)) volume) →∀ (S:Finset ℤ) (s:ℝ),
   let cH:=(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
   ∑ k ∈ S,(if 0 < cH then (2:ℝ)^((6:ℝ)*(k:ℝ) / 5) *(volume {x:R3 | (2:ℝ)^k*cH ≤ ‖H s x‖∧‖H s x‖ < (2:ℝ)^(k+1)*cH}).toReal else 0) ≤ 1:=by
  intro H hHm hH65 S s cH
  by_cases hcs:0 < cH
  ·simp only [if_pos hcs]
   let Ek:ℤ→Set R3:=fun k=>{x:R3 | (2:ℝ)^k*cH ≤ ‖H s x‖∧‖H s x‖ < (2:ℝ)^(k+1)*cH}
   have hEk_m:∀ k,MeasurableSet (Ek k):=fun k =>
    (mLe mC (cN.measurable.comp (hHm.comp (mC.prodMk mId)))).inter
     (mLt (cN.measurable.comp (hHm.comp (mC.prodMk mId))) mC)
   have hdisj:PairwiseDisjoint (S:Set ℤ) Ek:=by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·have hle:k1+1 ≤ k2:=Int.add_one_le_of_lt hlt
     have:(2:ℝ)^(k1+1)*cH ≤ (2:ℝ)^k2*cH :=
      mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) hle) hcs.le
     linarith [h1.2,h2.1]
    ·have hle:k2+1 ≤ k1:=Int.add_one_le_of_lt hgt
     have:(2:ℝ)^(k2+1)*cH ≤ (2:ℝ)^k1*cH :=
      mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) hle) hcs.le
     linarith [h2.2,h1.1]
   have hle_int:∀ k ∈ S,(2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*cH^(6 / 5:ℝ)*(volume (Ek k)).toReal ≤
     ∫ x in Ek k,‖H s x‖^(6 / 5:ℝ):=by
    intro k _
    have hvol_fin:volume (Ek k) ≠ ⊤:=by
     have hmarkov:oR (((2:ℝ)^k*cH)^(6 / 5:ℝ))*volume (Ek k) ≤
       ∫⁻ x,oR (‖H s x‖^(6 / 5:ℝ)):=by
      calc
       _=∫⁻ x in Ek k,oR (((2:ℝ)^k*cH)^(6 / 5:ℝ)):=by rw [setLIntegral_const]
       _ ≤ ∫⁻ x in Ek k,oR (‖H s x‖^(6 / 5:ℝ)) :=
        sLM (hEk_m k) fun x hx=>oRl (rLP (by positivity) hx.1 (by norm_num))
       _ ≤ _:=setLIntegral_le_lintegral _ _
     have hfin:∫⁻ x,oR (‖H s x‖^(6 / 5:ℝ)) < ⊤:=by
      rw [← oFi (hH65 s) (oF fun _=>rNN (nN _) _)]
      exact ENNReal.ofReal_lt_top
     intro htop;rw [htop,ENNReal.mul_top (oRpos.mpr (by positivity)).ne'] at hmarkov
     exact not_top_lt (lt_of_le_of_lt hmarkov hfin)
    have hconst:(2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*cH^(6 / 5:ℝ)=((2:ℝ)^k*cH)^(6 / 5:ℝ):=by
     rw [mul_rpow (by positivity) hcs.le,← rpow_intCast (2:ℝ) k,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
     congr 2;ring
    rw [hconst]
    calc
     ((2:ℝ)^k*cH)^(6 / 5:ℝ)*(volume (Ek k)).toReal
      = ∫ _x in Ek k,((2:ℝ)^k*cH)^(6 / 5:ℝ):=by
       rw [setIntegral_const,sEM,Measure.real,mul_comm]
     _ ≤ ∫ x in Ek k,‖H s x‖^(6 / 5:ℝ):=by
       refine sIM (iOC (hs:=hvol_fin)) (hH65 s).integrableOn (hEk_m k) fun x hx=>?_
       exact rLP (by positivity) hx.1 (by norm_num)
   have hsum_le:cH^(6 / 5:ℝ)*∑ k ∈ S,(2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*(volume (Ek k)).toReal ≤
     cH^(6 / 5:ℝ):=by
    calc
     cH^(6 / 5:ℝ)*∑ k ∈ S,(2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*(volume (Ek k)).toReal
      = ∑ k ∈ S,(2:ℝ)^((6:ℝ)*(k:ℝ) / 5)*cH^(6 / 5:ℝ)*(volume (Ek k)).toReal:=by
       rw [Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by ring
     _ ≤ ∑ k ∈ S,∫ x in Ek k,‖H s x‖^(6 / 5:ℝ):=Finset.sum_le_sum hle_int
     _=∫ x in ⋃ k ∈ S,Ek k,‖H s x‖^(6 / 5:ℝ) :=
       (integral_biUnion_finset S (fun k _=>hEk_m k) hdisj (fun k _=>(hH65 s).integrableOn)).symm
     _ ≤ ∫ x,‖H s x‖^(6 / 5:ℝ) :=
       setIntegral_le_integral (hH65 s) (oF fun _=>rNN (nN _) _)
     _=cH^(6 / 5:ℝ):=by
       dsimp only [cH];rw [← rpow_mul (iN fun _=>rNN (nN _) _)];norm_num
   exact le_of_mul_le_mul_left (by simpa [mul_one] using hsum_le) (rpow_pos_of_pos hcs (6 / 5:ℝ))
  ·simp only [if_neg hcs,Finset.sum_const_zero];exact zero_le_one
 let AF:ℤ→ℝ:=fun k=>Real.sqrt (∫ s,cF s^2*αF k s)
 let BG:ℤ→ℝ:=fun m=>Real.sqrt (∫ t,cG t^2*αG m t)
 have hsum_H:∀ (H:ℝ→R3→ℂ) (hHm:Measurable (uncurry H)) (hHsupp:∀ s ∉ Icc a b,H s=0) (hH65:∀ s,Integrable (fun x:R3=>‖H s x‖^(6 / 5:ℝ)) volume) (hH65_L2:Integrable (fun s=>(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume),
   let cH:ℝ→ℝ:=fun s=>(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
   let α:ℤ→ℝ→ℝ:=fun k s =>
    if 0 < cH s then (2:ℝ)^((6:ℝ)*(k:ℝ) / 5) *(volume {x:R3 | (2:ℝ)^k*cH s ≤ ‖H s x‖∧‖H s x‖ < (2:ℝ)^(k+1)*cH s}).toReal else 0
   (∀ k s,0 ≤ α k s)→(∀ k,Integrable (fun s=>cH s^2*α k s) volume) →
   ∀ K₀:ℕ,∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,(Real.sqrt (∫ s,cH s^2*α k s))^2 ≤
    ∫ s in Icc a b,(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
  intro H hHm hHsupp hH65 hH65_L2 cH α hα_nn hα_int K₀
  set S:=Finset.Icc (-(K₀:ℤ)) K₀
  have heq_sq:∀ k ∈ S,(Real.sqrt (∫ s,cH s^2*α k s))^2=∫ s,cH s^2*α k s:=fun k _ =>
   Real.sq_sqrt (iN fun s=>mul_nonneg (sN _) (hα_nn k s))
  rw [Finset.sum_congr rfl heq_sq,← integral_finset_sum S (fun k _=>hα_int k)]
  have hle:∫ s,∑ k ∈ S,cH s^2*α k s ≤ ∫ s,(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
   refine integral_mono (integrable_finset_sum S fun k _=>hα_int k) hH65_L2 fun s=>?_
   rw [← Finset.mul_sum]
   have h1:=hsum_α_le H hHm hH65 S s
   have hc2:cH s^2=(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
    dsimp only [cH];rw [← rpow_natCast,← rpow_mul (iN fun _=>rNN (nN _) _)]
    congr 1;norm_num
   rw [← hc2];exact mul_le_of_le_one_right (sN _) h1
  refine hle.trans_eq ?_
  rw [← iInd mIcc]
  congr 1;ext s
  by_cases hs:s ∈ Icc a b
  ·rw [iM hs]
  ·rw [iNM hs,hHsupp s hs]
   simp [Real.zero_rpow (by norm_num:(6 / 5:ℝ) ≠ 0),Real.zero_rpow (by norm_num:(5 / 3:ℝ) ≠ 0)]
 have hsum_AF:∀ K₀:ℕ,∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,AF k^2 ≤
   ∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
  hsum_H F hFm hFsupp hF65 hF65_L2 (fun k s=>((hFp k).2.2.2.2.1 s).1) (fun k=>(hFp k).2.2.2.2.2.1)
 have hsum_BG:∀ K₀:ℕ,∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,BG m^2 ≤
   ∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
  hsum_H G hGm hGsupp hG65 hG65_L2 (fun m t=>((hGp m).2.2.2.2.1 t).1) (fun m=>(hGp m).2.2.2.2.2.1)
 have hTj_atom:∀ j k m:ℤ,‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖ ≤
    4*C0*min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
     ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5)) *
    (AF k*BG m):=by
  intro j k m
  have hFk:=hFp k
  have hGm':=hGp m
  have hF_L1:Real.sqrt (∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(k:ℝ) / 5)*AF k:=by
   have heq:(∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^2) =
     ∫ s,(∫ x:R3,‖q6 F k s x‖)^2:=by
    congr 1;ext s;congr 1
    exact iCA ((qg (hFk.2.1 s)).mono fun x hx=>by dsimp only;rw [hx])
   rw [heq]
   calc
    Real.sqrt (∫ s,(∫ x:R3,‖q6 F k s x‖)^2)
     ≤ Real.sqrt (4*((2:ℝ)^(-(k:ℝ) / 5))^2*∫ s,cF s^2*αF k s) :=
      Real.sqrt_le_sqrt hFk.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(k:ℝ) / 5)*AF k:=by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
       show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
       Real.sqrt_sq (by positivity)]
  have hG_L1:Real.sqrt (∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(m:ℝ) / 5)*BG m:=by
   have heq:(∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^2) =
     ∫ t,(∫ x:R3,‖q6 G m t x‖)^2:=by
    congr 1;ext t;congr 1
    exact iCA ((qg (hGm'.2.1 t)).mono fun x hx=>by dsimp only;rw [hx])
   rw [heq]
   calc
    Real.sqrt (∫ t,(∫ x:R3,‖q6 G m t x‖)^2)
     ≤ Real.sqrt (4*((2:ℝ)^(-(m:ℝ) / 5))^2*∫ t,cG t^2*αG m t) :=
      Real.sqrt_le_sqrt hGm'.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(m:ℝ) / 5)*BG m:=by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
       show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
       Real.sqrt_sq (by positivity)]
  have hF_L2:Real.sqrt (∫ s,‖q4 (q6 F k s)‖^2) ≤ 2*(2:ℝ)^(2*(k:ℝ) / 5)*AF k:=by
   calc
    Real.sqrt (∫ s,‖q4 (q6 F k s)‖^2)
     ≤ Real.sqrt (4*((2:ℝ)^(2*(k:ℝ) / 5))^2*∫ s,cF s^2*αF k s) :=
      Real.sqrt_le_sqrt hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(k:ℝ) / 5)*AF k:=by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
       show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
       Real.sqrt_sq (by positivity)]
  have hG_L2:Real.sqrt (∫ t,‖q4 (q6 G m t)‖^2) ≤ 2*(2:ℝ)^(2*(m:ℝ) / 5)*BG m:=by
   calc
    Real.sqrt (∫ t,‖q4 (q6 G m t)‖^2)
     ≤ Real.sqrt (4*((2:ℝ)^(2*(m:ℝ) / 5))^2*∫ t,cG t^2*αG m t) :=
      Real.sqrt_le_sqrt hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(m:ℝ) / 5)*BG m:=by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
       show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],
       Real.sqrt_sq (by positivity)]
  have hbd1:‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖ ≤
    4*C0*(2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5)*(AF k*BG m):=by
   have h1:=ve j hFk.2.2.1 hGm'.2.2.1 (fun s=>(hFk.2.2.2.2.2.2.1 s).congr (qg (hFk.2.1 s)).symm) (fun t=>(hGm'.2.2.2.2.2.2.1 t).congr (qg (hGm'.2.1 t)).symm) (hFk.2.2.2.2.2.2.2.2.1.congr (oF fun s=>by
     dsimp only;congr 1;exact iCA ((qg (hFk.2.1 s)).symm.mono fun x hx=>by dsimp only;rw [hx])))
    (hGm'.2.2.2.2.2.2.2.2.1.congr (oF fun t=>by
     dsimp only;congr 1;exact iCA ((qg (hGm'.2.1 t)).symm.mono fun x hx=>by dsimp only;rw [hx])))
   refine h1.trans ?_
   have hC01:(4*π)^(-(3 / 2:ℝ)) ≤ C0:=le_max_left _ _
   calc
    (4*π)^(-(3 / 2:ℝ))*(2:ℝ)^(-(j:ℝ) / 2) *
      Real.sqrt (∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^2) *
      Real.sqrt (∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^2)
     ≤ C0*(2:ℝ)^(-(j:ℝ) / 2)*(2*(2:ℝ)^(-(k:ℝ) / 5)*AF k) *
      (2*(2:ℝ)^(-(m:ℝ) / 5)*BG m):=by
      gcongr
    _=4*C0*((2:ℝ)^(-(j:ℝ) / 2)*(2:ℝ)^(-(k:ℝ) / 5)*(2:ℝ)^(-(m:ℝ) / 5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5)*(AF k*BG m):=by
      rw [← rpow_add (by norm_num:(0:ℝ) < 2),← rpow_add (by norm_num:(0:ℝ) < 2)]
      congr 2;ring
  have hL12_from_12:∀ (P:ℝ→qa) (I1 I2:ℝ),Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) volume →Integrable (fun s=>‖P s‖^2) volume →AEStronglyMeasurable (fun s=>∫ x:R3,‖(P s:R3→ℂ) x‖) volume →AEStronglyMeasurable (fun s=>‖P s‖) volume →(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) ≤ I1 →(∫ s,‖P s‖^2) ≤ I2 →0 ≤ I1→0 ≤ I2 →
    Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) volume ∧
    (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) ≤
     I1^(1 / 3:ℝ)*I2^(2 / 3:ℝ):=by
   intro P I1 I2 h1i h2i h1m h2m h1b h2b hI1 hI2
   have hdom:Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2+‖P s‖^2) volume:=h1i.add h2i
   have hpt_le:∀ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ) ≤ (∫ x:R3,‖(P s:R3→ℂ) x‖)^2+‖P s‖^2:=fun s=>by
    set a:=∫ x:R3,‖(P s:R3→ℂ) x‖
    set b:=‖P s‖
    have ha:0 ≤ a:=iN fun _=>nN _
    have hb:0 ≤ b:=nN _
    rcases le_total a b with h | h
    ·calc
      a^(2 / 3:ℝ)*b^(4 / 3:ℝ) ≤ b^(2 / 3:ℝ)*b^(4 / 3:ℝ) :=
       mR (rLP ha h (by norm_num)) (rNN hb _)
      _=b^2:=by
       by_cases hb0:b=0
       ·rw [hb0,Real.zero_rpow (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw [← rpow_add (lt_of_le_of_ne hb (Ne.symm hb0))];norm_num
      _ ≤ a^2+b^2:=le_add_of_nonneg_left (sN _)
    ·calc
      a^(2 / 3:ℝ)*b^(4 / 3:ℝ) ≤ a^(2 / 3:ℝ)*a^(4 / 3:ℝ) :=
       mL (rLP hb h (by norm_num)) (rNN ha _)
      _=a^2:=by
       by_cases ha0:a=0
       ·rw [ha0,Real.zero_rpow (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw [← rpow_add (lt_of_le_of_ne ha (Ne.symm ha0))];norm_num
      _ ≤ a^2+b^2:=le_add_of_nonneg_right (sN _)
   have hint:Integrable (fun s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) volume :=
    hdom.mono' (((h1m.aemeasurable.pow_const _).mul (h2m.aemeasurable.pow_const _)).aestronglyMeasurable) (oF fun s=>by
     rw [rN (mul_nonneg (rNN (iN fun _=>nN _) _) (rNN (nN _) _))]
     exact hpt_le s)
   refine ⟨hint,?_⟩
   have hconj:Real.HolderConjugate 3 (3 / 2:ℝ):=by rw [Real.holderConjugate_iff];constructor <;> norm_num
   have hhol:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj ((h1m.aemeasurable.pow_const (2 / 3:ℝ)).ennreal_ofReal) ((h2m.aemeasurable.pow_const (4 / 3:ℝ)).ennreal_ofReal)
   have hlhs:∫⁻ s,oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) = oR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) :=
    (oFi hint (oF fun _=>by positivity)).symm
   have hfac1:(∫⁻ s,(oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)))^(3:ℝ))^(1 / 3:ℝ) ≤ oR (I1^(1 / 3:ℝ)):=by
    have heq:∀ s,(oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)))^(3:ℝ) = oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^2):=fun s=>by
     rw [oRp (by positivity) (by norm_num),← rpow_mul (iN fun _=>nN _)];norm_num
    simp_rw [heq]
    rw [← oFi h1i (oF fun _=>sN _),oRp (iN fun _=>sN _) (by norm_num)]
    exact oRl (rLP (iN fun _=>sN _) h1b (by norm_num))
   have hfac2:(∫⁻ s,(oR (‖P s‖^(4 / 3:ℝ)))^(3 / 2:ℝ))^(1 / (3 / 2:ℝ)) ≤ oR (I2^(2 / 3:ℝ)):=by
    have heq:∀ s,(oR (‖P s‖^(4 / 3:ℝ)))^(3 / 2:ℝ)=oR (‖P s‖^2):=fun s=>by
     rw [oRp (by positivity) (by norm_num),← rpow_mul (nN _)];norm_num
    simp_rw [heq]
    rw [← oFi h2i (oF fun _=>sN _),
     show (1:ℝ) / (3 / 2:ℝ)=2 / 3 by norm_num,
     oRp (iN fun _=>sN _) (by norm_num)]
    exact oRl (rLP (iN fun _=>sN _) h2b (by norm_num))
   have hcomb:oR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) ≤ oR (I1^(1 / 3:ℝ)*I2^(2 / 3:ℝ)):=by
    rw [← hlhs,oRm (rNN hI1 _)]
    have hrew:∀ s,oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ)*‖P s‖^(4 / 3:ℝ)) = oR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2 / 3:ℝ))*oR (‖P s‖^(4 / 3:ℝ)):=fun s =>
     oRm (by positivity)
    simp_rw [hrew]
    exact hhol.trans (mul_le_mul' hfac1 hfac2)
   exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rNN hI1 _) (rNN hI2 _))).mp hcomb
  have hF_12:=hL12_from_12 (fun s=>q4 (q6 F k s)) (4*((2:ℝ)^(-(k:ℝ) / 5))^2*∫ s,cF s^2*αF k s) (4*((2:ℝ)^(2*(k:ℝ) / 5))^2*∫ s,cF s^2*αF k s) (hFk.2.2.2.2.2.2.2.2.1.congr (oF fun s=>by
    dsimp only;congr 1;exact iCA ((qg (hFk.2.1 s)).symm.mono fun x hx=>by dsimp only;rw [hx])))
   hFk.2.2.2.2.2.2.2.2.2.2.1
   (((show Measurable (uncurry fun s x=>‖q6 F k s x‖) from cN.measurable.comp hFk.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF fun s=>iCA ((qg (hFk.2.1 s)).symm.mono fun x hx=>by dsimp only;rw [hx])))
   hFk.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^2)=∫ s,(∫ x:R3,‖q6 F k s x‖)^2:=by
     congr 1;ext s;congr 1;exact iCA ((qg (hFk.2.1 s)).mono fun x hx=>by dsimp only;rw [hx])
    rw [heq];exact hFk.2.2.2.2.2.2.2.2.2.2.2.1)
   hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mul_nonneg (by positivity) (iN fun s=>mul_nonneg (sN _) (hFk.2.2.2.2.1 s).1))
   (mul_nonneg (by positivity) (iN fun s=>mul_nonneg (sN _) (hFk.2.2.2.2.1 s).1))
  have hG_12:=hL12_from_12 (fun t=>q4 (q6 G m t)) (4*((2:ℝ)^(-(m:ℝ) / 5))^2*∫ t,cG t^2*αG m t) (4*((2:ℝ)^(2*(m:ℝ) / 5))^2*∫ t,cG t^2*αG m t) (hGm'.2.2.2.2.2.2.2.2.1.congr (oF fun t=>by
    dsimp only;congr 1;exact iCA ((qg (hGm'.2.1 t)).symm.mono fun x hx=>by dsimp only;rw [hx])))
   hGm'.2.2.2.2.2.2.2.2.2.2.1
   (((show Measurable (uncurry fun t x=>‖q6 G m t x‖) from cN.measurable.comp hGm'.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF fun t=>iCA ((qg (hGm'.2.1 t)).symm.mono fun x hx=>by dsimp only;rw [hx])))
   hGm'.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^2)=∫ t,(∫ x:R3,‖q6 G m t x‖)^2:=by
     congr 1;ext t;congr 1;exact iCA ((qg (hGm'.2.1 t)).mono fun x hx=>by dsimp only;rw [hx])
    rw [heq];exact hGm'.2.2.2.2.2.2.2.2.2.2.2.1)
   hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mul_nonneg (by positivity) (iN fun t=>mul_nonneg (sN _) (hGm'.2.2.2.2.1 t).1))
   (mul_nonneg (by positivity) (iN fun t=>mul_nonneg (sN _) (hGm'.2.2.2.2.1 t).1))
  have hgeom_eq:∀ (r:ℤ) (I:ℝ),0 ≤ I →Real.sqrt ((4*((2:ℝ)^(-(r:ℝ) / 5))^2*I)^(1 / 3:ℝ) *(4*((2:ℝ)^(2*(r:ℝ) / 5))^2*I)^(2 / 3:ℝ)) =
    2*(2:ℝ)^((r:ℝ) / 5)*Real.sqrt I:=fun r I hI=>by
   have h1:(4*((2:ℝ)^(-(r:ℝ) / 5))^2*I)^(1 / 3:ℝ) *(4*((2:ℝ)^(2*(r:ℝ) / 5))^2*I)^(2 / 3:ℝ) = (2*(2:ℝ)^((r:ℝ) / 5))^2*I:=by
    rw [mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity)]
    have hI1:I ^ (1 / 3:ℝ)*I ^ (2 / 3:ℝ)=I:=by
     by_cases h0:I=0
     ·rw [h0,Real.zero_rpow (by norm_num),zero_mul]
     ·rw [← rpow_add (lt_of_le_of_ne hI (Ne.symm h0))];norm_num
    have h4:(4:ℝ)^(1 / 3:ℝ)*(4:ℝ)^(2 / 3:ℝ)=4:=by
     rw [← rpow_add (by norm_num:(0:ℝ) < 4)];norm_num
    have h2a:(((2:ℝ)^(-(r:ℝ) / 5))^2)^(1 / 3:ℝ)=(2:ℝ)^(-2*(r:ℝ) / 15):=by
     rw [← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
     congr 1;ring
    have h2b:(((2:ℝ)^(2*(r:ℝ) / 5))^2)^(2 / 3:ℝ)=(2:ℝ)^(8*(r:ℝ) / 15):=by
     rw [← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ) ≤ 2),← rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
     congr 1;ring
    have h2c:(2:ℝ)^(-2*(r:ℝ) / 15)*(2:ℝ)^(8*(r:ℝ) / 15)=((2:ℝ)^((r:ℝ) / 5))^2:=by
     rw [← rpow_add (by norm_num:(0:ℝ) < 2),← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
     congr 1;ring
    rw [h2a,h2b]
    calc
     (4:ℝ)^(1 / 3:ℝ)*(2:ℝ)^(-2*(r:ℝ) / 15)*I ^ (1 / 3:ℝ) *
       ((4:ℝ)^(2 / 3:ℝ)*(2:ℝ)^(8*(r:ℝ) / 15)*I ^ (2 / 3:ℝ))
      = ((4:ℝ)^(1 / 3:ℝ)*(4:ℝ)^(2 / 3:ℝ)) *
       ((2:ℝ)^(-2*(r:ℝ) / 15)*(2:ℝ)^(8*(r:ℝ) / 15)) *
       (I ^ (1 / 3:ℝ)*I ^ (2 / 3:ℝ)):=by ring
     _=4*((2:ℝ)^((r:ℝ) / 5))^2*I:=by rw [h4,h2c,hI1]
     _=(2*(2:ℝ)^((r:ℝ) / 5))^2*I:=by ring
   rw [h1,Real.sqrt_mul (sN _),Real.sqrt_sq (by positivity)]
  have hF_L12_bd:Real.sqrt (∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^(2 / 3:ℝ) *‖q4 (q6 F k s)‖^(4 / 3:ℝ)) ≤ 2*(2:ℝ)^((k:ℝ) / 5)*AF k :=
   (Real.sqrt_le_sqrt hF_12.2).trans_eq (hgeom_eq k _ (iN fun s=>mul_nonneg (sN _) (hFk.2.2.2.2.1 s).1))
  have hG_L12_bd:Real.sqrt (∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^(2 / 3:ℝ) *‖q4 (q6 G m t)‖^(4 / 3:ℝ)) ≤ 2*(2:ℝ)^((m:ℝ) / 5)*BG m :=
   (Real.sqrt_le_sqrt hG_12.2).trans_eq (hgeom_eq m _ (iN fun t=>mul_nonneg (sN _) (hGm'.2.2.2.2.1 t).1))
  have hbd2:‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+2*(m:ℝ)) / 5)*(AF k*BG m):=by
   have h2:=hTj_32_2 j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))
    hFk.2.2.1 hGm'.2.2.1
    (fun s=>(hFk.2.2.2.2.2.2.1 s).congr (qg (hFk.2.1 s)).symm)
    hF_12.1 hGm'.2.2.2.2.2.2.2.2.2.2.1
   refine h2.trans ?_
   have hC02:C32 ≤ C0:=(le_max_left _ _).trans (le_max_right _ _)
   calc
    C32*(2:ℝ)^(3*(j:ℝ) / 4) *
      Real.sqrt (∫ s,(∫ x:R3,‖((q4 (q6 F k s):qa):R3→ℂ) x‖)^(2 / 3:ℝ) *
       ‖q4 (q6 F k s)‖^(4 / 3:ℝ)) *
      Real.sqrt (∫ t,‖q4 (q6 G m t)‖^2)
     ≤ C0*(2:ℝ)^(3*(j:ℝ) / 4)*(2*(2:ℝ)^((k:ℝ) / 5)*AF k) *
      (2*(2:ℝ)^(2*(m:ℝ) / 5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ) / 4)*(2:ℝ)^((k:ℝ) / 5)*(2:ℝ)^(2*(m:ℝ) / 5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+2*(m:ℝ)) / 5)*(AF k*BG m):=by
      rw [← rpow_add (by norm_num:(0:ℝ) < 2),← rpow_add (by norm_num:(0:ℝ) < 2)]
      congr 2;ring
  have hbd3:‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ) / 4+(2*(k:ℝ)+(m:ℝ)) / 5)*(AF k*BG m):=by
   have h3:=hTj_2_32 j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))
    hFk.2.2.1 hGm'.2.2.1 hFk.2.2.2.2.2.2.2.2.2.2.1
    (fun t=>(hGm'.2.2.2.2.2.2.1 t).congr (qg (hGm'.2.1 t)).symm)
    hG_12.1
   refine h3.trans ?_
   have hC03:C23 ≤ C0:=(le_max_right _ _).trans (le_max_right _ _)
   calc
    C23*(2:ℝ)^(3*(j:ℝ) / 4) *
      Real.sqrt (∫ s,‖q4 (q6 F k s)‖^2) *
      Real.sqrt (∫ t,(∫ x:R3,‖((q4 (q6 G m t):qa):R3→ℂ) x‖)^(2 / 3:ℝ) *
       ‖q4 (q6 G m t)‖^(4 / 3:ℝ))
     ≤ C0*(2:ℝ)^(3*(j:ℝ) / 4)*(2*(2:ℝ)^(2*(k:ℝ) / 5)*AF k) *
      (2*(2:ℝ)^((m:ℝ) / 5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ) / 4)*(2:ℝ)^(2*(k:ℝ) / 5)*(2:ℝ)^((m:ℝ) / 5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ) / 4+(2*(k:ℝ)+(m:ℝ)) / 5)*(AF k*BG m):=by
      rw [← rpow_add (by norm_num:(0:ℝ) < 2),← rpow_add (by norm_num:(0:ℝ) < 2)]
      congr 2;ring
  have hbd23:‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5)*(AF k*BG m):=by
   rcases le_total (k:ℝ) (m:ℝ) with hkm | hmk
   ·rw [min_eq_left hkm,show (k:ℝ)+(m:ℝ)+(k:ℝ)=2*(k:ℝ)+(m:ℝ) by ring];exact hbd3
   ·rw [min_eq_right hmk,show (k:ℝ)+(m:ℝ)+(m:ℝ)=(k:ℝ)+2*(m:ℝ) by ring];exact hbd2
  rw [mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact le_min hbd1 hbd23
 let FK:ℕ→ℝ→R3→ℂ:=fun K₀ s x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 F k s x
 let GK:ℕ→ℝ→R3→ℂ:=fun K₀ t x=>∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 G m t x
 have hFK_toL2:∀ K₀ s,q4 (FK K₀ s)=∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 F k s):=fun K₀ s =>
  zt _ _ (fun k _=>(hFp k).2.1 s)
 have hGK_toL2:∀ K₀ t,q4 (GK K₀ t)=∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 G m t):=fun K₀ t =>
  zt _ _ (fun m _=>(hGp m).2.1 t)
 have hfin_bound:∀ J₀ K₀:ℕ,‖∑ j ∈ Finset.Icc (-(J₀:ℤ)) J₀,Tj j (fun s=>q4 (FK K₀ s)) (fun t=>q4 (GK K₀ t))‖ ≤
    C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
  intro J₀ K₀
  set SJ:=Finset.Icc (-(J₀:ℤ)) J₀
  set SK:=Finset.Icc (-(K₀:ℤ)) K₀
  have hTj_expand:∀ j:ℤ,Tj j (fun s=>q4 (FK K₀ s)) (fun t=>q4 (GK K₀ t)) =
     ∑ k ∈ SK,∑ m ∈ SK,Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t)):=by
   intro j
   unfold Tj
   have hinner:∀ t:ℝ,(∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (q4 (FK K₀ s)),q0 (-t) (q4 (GK K₀ t))⟫_ℂ) =
     ∑ k ∈ SK,∑ m ∈ SK,∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ:=by
    intro t
    have hpt:∀ s,⟪q0 (-s) (q4 (FK K₀ s)),q0 (-t) (q4 (GK K₀ t))⟫_ℂ =
      ∑ k ∈ SK,∑ m ∈ SK,⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ:=fun s=>by
     rw [hFK_toL2,hGK_toL2,map_sum,map_sum,sum_inner]
     refine Finset.sum_congr rfl fun k _=>inner_sum _ _ _
    simp_rw [hpt]
    have hint_km:∀ k ∈ SK,∀ m ∈ SK,IntegrableOn (fun s=>⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ) (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume:=fun k _ m _=>by
     have hsm:AEStronglyMeasurable (fun s=>⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ) (volume.restrict (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j))) :=
      (q1 (hFp k).2.2.1.aestronglyMeasurable.restrict).inner
       aestronglyMeasurable_const
     have hdom:IntegrableOn (fun s=>‖q4 (q6 G m t)‖*‖q4 (q6 F k s)‖) (Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j)) volume :=
      ((hFp k).2.2.1.norm.const_mul ‖q4 (q6 G m t)‖).integrableOn
     exact hdom.mono' hsm (oF fun s =>
      calc
       ‖⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ‖
        ≤ ‖q0 (-s) (q4 (q6 F k s))‖*‖q0 (-t) (q4 (q6 G m t))‖:=norm_inner_le_norm _ _
       _=‖q4 (q6 G m t)‖*‖q4 (q6 F k s)‖:=by rw [(q0 (-s)).norm_map,(q0 (-t)).norm_map,mul_comm])
    rw [integral_finset_sum SK (fun k hk=>integrable_finset_sum SK (fun m hm=>hint_km k hk m hm))]
    refine Finset.sum_congr rfl fun k hk=>integral_finset_sum SK (fun m hm=>hint_km k hk m hm)
   simp_rw [hinner]
   have houter_km:∀ k ∈ SK,∀ m ∈ SK,Integrable (fun t=>∫ s in Ioc (t - (2:ℝ)^(j+1)) (t - (2:ℝ)^j),⟪q0 (-s) (q4 (q6 F k s)),q0 (-t) (q4 (q6 G m t))⟫_ℂ) volume:=fun k _ m _=>by
    set D:Set (ℝ × ℝ):={z | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}
    have hD_m:MeasurableSet D :=
     (mLe mC (mFst.sub mSnd)).inter
      (mLt (mFst.sub mSnd) mC)
    have hprod:Integrable (fun z:ℝ × ℝ =>
      D.indicator (fun z=>⟪q0 (-z.2) (q4 (q6 F k z.2)),q0 (-z.1) (q4 (q6 G m z.1))⟫_ℂ) z)
      (volume.prod volume):=by
     have hsm:AEStronglyMeasurable (fun z:ℝ × ℝ =>
       D.indicator (fun z=>⟪q0 (-z.2) (q4 (q6 F k z.2)),q0 (-z.1) (q4 (q6 G m z.1))⟫_ℂ) z)
       (volume.prod volume) :=
      (AEStronglyMeasurable.inner (𝕜:=ℂ)
       (q1 (hFp k).2.2.1.aestronglyMeasurable).comp_snd
       (q1 (hGp m).2.2.1.aestronglyMeasurable).comp_fst).indicator hD_m
     refine ((hGp m).2.2.1.norm.mul_prod (hFp k).2.2.1.norm).mono' hsm (oF fun z=>?_)
     by_cases hz:z ∈ D
     ·rw [iM hz]
      calc
       _ ≤ ‖q0 (-z.2) (q4 (q6 F k z.2))‖*‖q0 (-z.1) (q4 (q6 G m z.1))‖:=norm_inner_le_norm _ _
       _=‖q4 (q6 G m z.1)‖*‖q4 (q6 F k z.2)‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
     ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
    refine hprod.integral_prod_left.congr (oF fun t=>?_)
    dsimp only;rw [← iInd mIoc];congr 1;ext s
    simp only [indicator,D,mem_setOf_eq,Set.mem_Ioc]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos h,if_pos (hiff.mp h)]
    ·rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
   rw [integral_finset_sum SK (fun k hk=>integrable_finset_sum SK (fun m hm=>houter_km k hk m hm))]
   refine Finset.sum_congr rfl fun k hk=>integral_finset_sum SK (fun m hm=>houter_km k hk m hm)
  calc
   ‖∑ j ∈ SJ,Tj j (fun s=>q4 (FK K₀ s)) (fun t=>q4 (GK K₀ t))‖
    = ‖∑ k ∈ SK,∑ m ∈ SK,∑ j ∈ SJ,
      Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖:=by
     congr 1
     simp_rw [hTj_expand]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun k _=>Finset.sum_comm
   _ ≤ ∑ k ∈ SK,∑ m ∈ SK,∑ j ∈ SJ,
      ‖Tj j (fun s=>q4 (q6 F k s)) (fun t=>q4 (q6 G m t))‖:=by
     refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _=>?_)
     exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _=>norm_sum_le _ _)
   _ ≤ ∑ k ∈ SK,∑ m ∈ SK,∑ j ∈ SJ,
      (4*C0*min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
       ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5)) *
       (AF k*BG m)) :=
     Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun m _=>Finset.sum_le_sum fun j _=>hTj_atom j k m
   _ ≤ ∑ k ∈ SK,∑ m ∈ SK,(4*C0*7)*((2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(AF k*BG m)):=by
     refine Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun m _=>?_
     have hpull:(∑ j ∈ SJ,
       4*C0*min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
        ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5)) *
        (AF k*BG m)) =
       (4*C0)*(∑ j ∈ SJ,
        min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
         ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5))) *
        (AF k*BG m):=by
      rw [← Finset.sum_mul,← Finset.mul_sum]
     rw [hpull]
     have hjsum:=v3 SJ k m
     calc
      (4*C0)*(∑ j ∈ SJ,
        min ((2:ℝ)^(-(j:ℝ) / 2 - ((k:ℝ)+(m:ℝ)) / 5))
         ((2:ℝ)^(3*(j:ℝ) / 4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ)) / 5))) *
        (AF k*BG m)
       ≤ (4*C0)*(7*(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25))*(AF k*BG m):=by
        have hAB_nn:0 ≤ AF k*BG m:=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        exact mR (mL hjsum (by positivity)) hAB_nn
      _=(4*C0*7)*((2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(AF k*BG m)):=by ring
   _=(4*C0*7)*∑ k ∈ SK,∑ m ∈ SK,(2:ℝ)^(-|(k:ℝ) - (m:ℝ)| / 25)*(AF k*BG m):=by
     rw [Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>(Finset.mul_sum _ _ _).symm
   _ ≤ (4*C0*7)*(80*Real.sqrt (∑ k ∈ SK,AF k^2)*Real.sqrt (∑ m ∈ SK,BG m^2)) :=
     mL (vc K₀ (fun _=>Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _)) (by positivity)
   _ ≤ C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
     have h1:=Real.sqrt_le_sqrt (hsum_AF K₀)
     have h2:=Real.sqrt_le_sqrt (hsum_BG K₀)
     dsimp only [C_KT]
     calc
      (4*C0*7)*(80*Real.sqrt (∑ k ∈ SK,AF k^2)*Real.sqrt (∑ m ∈ SK,BG m^2))
       = (4*C0*7*80)*Real.sqrt (∑ k ∈ SK,AF k^2)*Real.sqrt (∑ m ∈ SK,BG m^2):=by ring
      _ ≤ (4*C0*7*80) *
        Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *
        Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by gcongr
 have hret_K:∀ K₀:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q4 (FK K₀ s)),q0 (-t) (q4 (GK K₀ t))⟫_ℂ‖ ≤
    C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
  intro K₀
  set SK:=Finset.Icc (-(K₀:ℤ)) K₀
  have hFK_int:Integrable (fun s=>q4 (FK K₀ s)) volume:=by
   have heq:(fun s=>q4 (FK K₀ s))=fun s=>∑ k ∈ SK,q4 (q6 F k s):=funext (hFK_toL2 K₀)
   rw [heq];exact integrable_finset_sum SK fun k _=>(hFp k).2.2.1
  have hGK_int:Integrable (fun t=>q4 (GK K₀ t)) volume:=by
   have heq:(fun t=>q4 (GK K₀ t))=fun t=>∑ m ∈ SK,q4 (q6 G m t):=funext (hGK_toL2 K₀)
   rw [heq];exact integrable_finset_sum SK fun m _=>(hGp m).2.2.1
  have hFK_supp:∀ s ∉ Icc a b,q4 (FK K₀ s)=0:=fun s hs=>by
   have h0:FK K₀ s=0:=by
    ext x;dsimp only [FK];exact Finset.sum_eq_zero fun k _=>by simp [q6,hFsupp s hs]
   rw [h0,z6]
  have hGK_supp:∀ t ∉ Icc a b,q4 (GK K₀ t)=0:=fun t ht=>by
   have h0:GK K₀ t=0:=by
    ext x;dsimp only [GK];exact Finset.sum_eq_zero fun m _=>by simp [q6,hGsupp t ht]
   rw [h0,z6]
  let Φ:ℝ × ℝ→ℂ:=fun z=>⟪q0 (-z.2) (q4 (FK K₀ z.2)),q0 (-z.1) (q4 (GK K₀ z.1))⟫_ℂ
  have hΦ_int:Integrable Φ (volume.prod volume):=by
   have hsm:AEStronglyMeasurable Φ (volume.prod volume) :=
    AEStronglyMeasurable.inner
     (q1 hFK_int.aestronglyMeasurable).comp_snd
     (q1 hGK_int.aestronglyMeasurable).comp_fst
   refine (hGK_int.norm.mul_prod hFK_int.norm).mono' hsm (oF fun z=>?_)
   calc
    ‖Φ z‖ ≤ ‖q0 (-z.2) (q4 (FK K₀ z.2))‖*‖q0 (-z.1) (q4 (GK K₀ z.1))‖:=norm_inner_le_norm _ _
    _=‖q4 (GK K₀ z.1)‖*‖q4 (FK K₀ z.2)‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
  let DJ:ℕ→Set (ℝ × ℝ):=fun J₀=>{z | (2:ℝ)^(-(J₀:ℤ)) ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^((J₀:ℤ)+1)}
  let Dpos:Set (ℝ × ℝ):={z | 0 < z.1 - z.2}
  have hDJ_m:∀ J₀,MeasurableSet (DJ J₀):=fun J₀ =>
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have hDpos_m:MeasurableSet Dpos:=mLt mC (mFst.sub mSnd)
  have hsum_eq:∀ J₀:ℕ,∑ j ∈ Finset.Icc (-(J₀:ℤ)) J₀,Tj j (fun s=>q4 (FK K₀ s)) (fun t=>q4 (GK K₀ t)) =
     ∫ z:ℝ × ℝ,(DJ J₀).indicator Φ z ∂(volume.prod volume):=by
   intro J₀
   let Dj:ℤ→Set (ℝ × ℝ):=fun j=>{z | (2:ℝ)^j ≤ z.1 - z.2∧z.1 - z.2 < (2:ℝ)^(j+1)}
   have hDj_m:∀ j,MeasurableSet (Dj j):=fun j =>
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   have hTj_prod:∀ j:ℤ,Tj j (fun s=>q4 (FK K₀ s)) (fun t=>q4 (GK K₀ t)) =
     ∫ z:ℝ × ℝ,(Dj j).indicator Φ z ∂(volume.prod volume):=fun j=>by
    rw [integral_prod _ (hΦ_int.indicator (hDj_m j))]
    unfold Tj;congr 1;ext t
    rw [← iInd mIoc];congr 1;ext s
    simp only [indicator,Dj,Φ,mem_setOf_eq,Set.mem_Ioc]
    have hiff:((2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)) ↔(t - (2:ℝ)^(j+1) < s∧s ≤ t - (2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j ≤ t - s∧t - s < (2:ℝ)^(j+1)
    ·rw [if_pos (hiff.mp h),if_pos h]
    ·rw [if_neg (fun h'=>h (hiff.mpr h')),if_neg h]
   simp_rw [hTj_prod]
   rw [← integral_finset_sum _ (fun j _=>hΦ_int.indicator (hDj_m j))]
   congr 1;ext z
   by_cases hz:z ∈ DJ J₀
   ·rw [iM hz]
    have hpos:0 < z.1 - z.2:=lt_of_lt_of_le (by positivity) hz.1
    set j0:ℤ:=Int.floor (Real.logb 2 (z.1 - z.2))
    have hj0_mem:j0 ∈ Finset.Icc (-(J₀:ℤ)) J₀:=by
     rw [Finset.mem_Icc]
     have hlog_zpow:∀ n:ℤ,Real.logb 2 ((2:ℝ)^n)=(n:ℝ):=fun n=>by
      rw [← rpow_intCast,Real.logb_rpow (by norm_num) (by norm_num)]
     have hlog1:(-(J₀:ℤ):ℝ) ≤ Real.logb 2 (z.1 - z.2):=by
      have:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ) < 2) (by positivity) hz.1
      rw [hlog_zpow] at this;push_cast at this ⊢;exact this
     have hlog2:Real.logb 2 (z.1 - z.2) < ((J₀:ℤ)+1:ℝ):=by
      have:=Real.logb_lt_logb (by norm_num:(1:ℝ) < 2) hpos hz.2
      rw [hlog_zpow] at this;push_cast at this ⊢;exact this
     exact ⟨Int.le_floor.mpr (by exact_mod_cast hlog1),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast hlog2))⟩
    have hz_j0:z ∈ Dj j0:=by
     refine ⟨?_,?_⟩
     ·have h1:(j0:ℝ) ≤ Real.logb 2 (z.1 - z.2):=Int.floor_le _
      have h2:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) h1
      rwa [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) hpos] at h2
     ·have h1:Real.logb 2 (z.1 - z.2) < (j0:ℝ)+1:=Int.lt_floor_add_one _
      have h2:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ) < 2) h1
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos,← show ((j0+1:ℤ):ℝ)=(j0:ℝ)+1 by push_cast;ring,rpow_intCast] at h2
    rw [Finset.sum_eq_single j0]
    ·rw [iM hz_j0]
    ·intro j _ hne
     rw [iNM]
     intro hzj
     rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have hle:j+1 ≤ j0:=Int.add_one_le_of_lt hlt
      have:(2:ℝ)^(j+1) ≤ (2:ℝ)^j0:=zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) hle
      linarith [hzj.2,hz_j0.1]
     ·have hle:j0+1 ≤ j:=Int.add_one_le_of_lt hgt
      have:(2:ℝ)^(j0+1) ≤ (2:ℝ)^j:=zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) hle
      linarith [hz_j0.2,hzj.1]
    ·intro hnot;exact absurd hj0_mem hnot
   ·rw [iNM hz]
    refine Finset.sum_eq_zero fun j hj=>?_
    rw [iNM]
    intro hzj
    apply hz
    rw [Finset.mem_Icc] at hj
    exact ⟨(zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) hj.1).trans hzj.1,lt_of_lt_of_le hzj.2 (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) (by omega))⟩
  have hlim_J:Tendsto (fun J₀:ℕ=>∫ z:ℝ × ℝ,(DJ J₀).indicator Φ z ∂(volume.prod volume))
    atTop (𝓝 (∫ z:ℝ × ℝ,Dpos.indicator Φ z ∂(volume.prod volume))):=by
   refine tendsto_integral_of_dominated_convergence (fun z=>‖Φ z‖) (fun J₀=>(hΦ_int.indicator (hDJ_m J₀)).aestronglyMeasurable)
    hΦ_int.norm
    (fun J₀=>oF fun z=>by
     by_cases hz:z ∈ DJ J₀ <;> simp [indicator,hz])
    (oF fun z=>?_)
   by_cases hz:z ∈ Dpos
   ·rw [iM hz]
    change Tendsto _ _ _
    have hz':0 < z.1 - z.2:=hz
    obtain ⟨N1,hN1⟩:=exists_nat_gt (z.1 - z.2)
    obtain ⟨N2,hN2⟩:=exists_nat_gt ((z.1 - z.2)⁻¹)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N1 N2,fun J₀ hJ₀=>?_⟩)
    have hmem:z ∈ DJ J₀:=by
     have h1:(2:ℝ)^(-(J₀:ℤ)) ≤ z.1 - z.2:=by
      have hJ2:(N2:ℝ) ≤ (J₀:ℝ):=by exact_mod_cast (le_max_right N1 N2).trans hJ₀
      have hpow:(J₀:ℝ) < (2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have hinv_lt:(z.1 - z.2)⁻¹ < (2:ℝ)^J₀:=lt_trans (lt_of_lt_of_le hN2 hJ2) hpow
      rw [zpow_neg,zpow_natCast]
      exact le_of_lt ((inv_lt_comm₀ hz' (by positivity:(0:ℝ) < (2:ℝ)^J₀)).mp hinv_lt)
     have h2:z.1 - z.2 < (2:ℝ)^((J₀:ℤ)+1):=by
      have hJ1:(N1:ℝ) ≤ (J₀:ℝ):=by exact_mod_cast (le_max_left N1 N2).trans hJ₀
      have hpow:(J₀:ℝ) < (2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have hpow1:(2:ℝ)^J₀ ≤ (2:ℝ)^((J₀:ℤ)+1):=by
       rw [zpow_add_one₀ (by norm_num:(2:ℝ) ≠ 0),zpow_natCast];linarith [pow_pos (by norm_num:(0:ℝ) < 2) J₀]
      linarith
     exact ⟨h1,h2⟩
    dsimp only;rw [iM hmem]
   ·rw [iNM hz]
    refine tendsto_const_nhds.congr fun J₀=>?_
    rw [iNM]
    intro hmem;exact hz (lt_of_lt_of_le (by positivity) hmem.1)
  have hDpos_eq:∫ z:ℝ × ℝ,Dpos.indicator Φ z ∂(volume.prod volume) =
    ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q4 (FK K₀ s)),q0 (-t) (q4 (GK K₀ t))⟫_ℂ:=by
   rw [integral_prod _ (hΦ_int.indicator hDpos_m),← iInd mIcc]
   congr 1;ext t
   by_cases ht:t ∈ Icc a b
   ·rw [iM ht,← iInd mIoo]
    have hcongr:(fun s=>Dpos.indicator Φ (t,s)) =ᵐ[volume] (Ioo a t).indicator (fun s=>⟪q0 (-s) (q4 (FK K₀ s)),q0 (-t) (q4 (GK K₀ t))⟫_ℂ):=by
     have ha_ae:∀ᵐ s:ℝ ∂volume,s ≠ a:=by
      rw [ae_iff];simp
     filter_upwards [ha_ae] with s hsa
     simp only [indicator,Dpos,Φ,mem_setOf_eq,mem_Ioo]
     by_cases hst:s < t
     ·rw [if_pos (sub_pos.mpr hst)]
      by_cases hsa':a < s
      ·rw [if_pos ⟨hsa',hst⟩]
      ·rw [if_neg (fun h=>hsa' h.1)]
       have hs_not:s ∉ Icc a b:=fun hs=>hsa (le_antisymm (not_lt.mp hsa') hs.1)
       rw [hFK_supp s hs_not,map_zero,inner_zero_left]
     ·rw [if_neg (fun h=>hst (sub_pos.mp h)),if_neg (fun h=>hst h.2)]
    exact iCA hcongr
   ·rw [iNM ht]
    have h0:∀ s,Dpos.indicator Φ (t,s)=0:=fun s=>by
     by_cases h:(t,s) ∈ Dpos
     ·rw [iM h];dsimp only [Φ];rw [hGK_supp t ht,map_zero,inner_zero_right]
     ·rw [iNM h]
    simp [h0]
  rw [← hDpos_eq]
  have hnorm_lim:=hlim_J.norm
  refine le_of_tendsto hnorm_lim (oF fun J₀=>?_)
  rw [← hsum_eq J₀]
  exact hfin_bound J₀ K₀
 let Φfull:ℝ × ℝ→ℂ:=fun z=>⟪q0 (-z.2) (q4 (F z.2)),q0 (-z.1) (q4 (G z.1))⟫_ℂ
 let ΦK:ℕ→ℝ × ℝ→ℂ:=fun K₀ z=>⟪q0 (-z.2) (q4 (FK K₀ z.2)),q0 (-z.1) (q4 (GK K₀ z.1))⟫_ℂ
 have hF_toL2_int:Integrable (fun s=>q4 (F s)) volume :=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hG_toL2_int:Integrable (fun t=>q4 (G t)) volume :=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hHK_le:∀ (H:ℝ→R3→ℂ) (K₀:ℕ) (s:ℝ) (x:R3),‖∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x‖ ≤ ‖H s x‖:=fun H K₀ s x=>by
  set cH:ℝ:=(∫ y:R3,‖H s y‖^(6 / 5:ℝ))^(5 / 6:ℝ)
  by_cases hcs:0 < cH
  ·by_cases hfx:H s x=0
   ·have h0:∀ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x=0:=fun k _=>by
     dsimp only [q6];split_ifs <;> [exact hfx;rfl]
    rw [Finset.sum_eq_zero h0,hfx]
   ·have hpos:0 < ‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖ / cH))
    have huniq:∀ k:ℤ,k ≠ k0→q6 H k s x=0:=fun k hne=>by
     dsimp only [q6];rw [if_neg];rintro ⟨_,h1,h2⟩
     have hk0_1:(2:ℝ)^k0*cH ≤ ‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) (Int.floor_le (Real.logb 2 (‖H s x‖ / cH)))
      rw [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos hpos hcs)] at this
      exact (le_div_iff₀ hcs).mp this
     have hk0_2:‖H s x‖ < (2:ℝ)^(k0+1)*cH:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ) < 2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖ / cH)))
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hpos hcs),← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) (Int.add_one_le_of_lt hlt)) hcs.le
      linarith
     ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) (Int.add_one_le_of_lt hgt)) hcs.le
      linarith
    by_cases hk0:k0 ∈ Finset.Icc (-(K₀:ℤ)) K₀
    ·rw [Finset.sum_eq_single k0 (fun k _ hne=>huniq k hne) (fun h=>absurd hk0 h)]
     dsimp only [q6];split_ifs
     ·exact le_rfl
     ·rw [norm_zero];exact nN _
    ·rw [Finset.sum_eq_zero (fun k hk=>huniq k (fun heq=>hk0 (heq ▸ hk))),norm_zero]
     exact nN _
  ·have h0:∀ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x=0:=fun k _=>by
    dsimp only [q6];rw [if_neg (fun h=>hcs h.1)]
   rw [Finset.sum_eq_zero h0,norm_zero];exact nN _
 have hHK_norm_le:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 volume) (hHk2:∀ k s,MemLp (q6 H k s) 2 volume) (K₀:ℕ) (s:ℝ),‖q4 (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x)‖ ≤ ‖q4 (H s)‖:=fun H hH2 hHk2 K₀ s=>by
  have hmemK:MemLp (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x) 2 volume :=
   memLp_finset_sum _ fun k _=>hHk2 k s
  have hsq:‖q4 (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x)‖^2 ≤ ‖q4 (H s)‖^2:=by
   rw [wf hmemK,wf (hH2 s)]
   exact integral_mono hmemK.norm.integrable_sq (hH2 s).norm.integrable_sq fun x =>
    pLP (nN _) (hHK_le H K₀ s x) 2
  nlinarith [nN (q4 (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x)),nN (q4 (H s))]
 have hHK_tendsto:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 volume) (hH65:∀ s,Integrable (fun x:R3=>‖H s x‖^(6 / 5:ℝ)) volume) (hHk2:∀ k s,MemLp (q6 H k s) 2 volume) (s:ℝ),Tendsto (fun K₀:ℕ=>q4 (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x)) atTop (𝓝 (q4 (H s))):=by
  intro H hH2 hH65 hHk2 s
  let HK:ℕ→R3→ℂ:=fun K₀ x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x
  set cH:ℝ:=(∫ x:R3,‖H s x‖^(6 / 5:ℝ))^(5 / 6:ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hcs:0 < cH
  ·have hsq:∀ K₀:ℕ,‖q4 (HK K₀) - q4 (H s)‖^2=∫ x:R3,‖HK K₀ x - H s x‖^2:=fun K₀=>by
    have hmemK:MemLp (HK K₀) 2 volume:=memLp_finset_sum _ fun k _=>hHk2 k s
    have hmem_sub:MemLp (fun x=>HK K₀ x - H s x) 2 volume:=hmemK.sub (hH2 s)
    have heq:q4 (HK K₀) - q4 (H s)=q4 (fun x=>HK K₀ x - H s x):=by
     apply Lp.ext
     filter_upwards [Lp.coeFn_sub (q4 (HK K₀)) (q4 (H s)),qg hmemK,qg (hH2 s),qg hmem_sub] with x h1 h2 h3 h4
     rw [h1,Pi.sub_apply,h2,h3,h4]
    rw [heq,wf hmem_sub]
   have hsq_lim:Tendsto (fun K₀:ℕ=>∫ x:R3,‖HK K₀ x - H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x=>4*‖H s x‖^2) (fun K₀=>((memLp_finset_sum _ fun k _=>hHk2 k s).sub (hH2 s)).norm.integrable_sq.aestronglyMeasurable) ((hH2 s).norm.integrable_sq.const_mul 4) (fun K₀=>oF fun x=>by
      rw [rN (sN _)]
      have hle:‖HK K₀ x - H s x‖ ≤ 2*‖H s x‖:=(nS _ _).trans (by linarith [hHK_le H K₀ s x])
      nlinarith [pLP (nN _) hle 2])
     (oF fun x=>?_)
    by_cases hfx:H s x=0
    ·refine tendsto_const_nhds.congr fun K₀=>?_
     have h0':HK K₀ x=0:=Finset.sum_eq_zero fun k _=>by dsimp only [q6];split_ifs <;> [exact hfx;rfl]
     simp [h0',hfx]
    ·have hpos:0 < ‖H s x‖:=norm_pos_iff.mpr hfx
     set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖ / cH))
     refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k0.natAbs,fun K₀ hK₀=>?_⟩)
     have hk0_mem:k0 ∈ Finset.Icc (-(K₀:ℤ)) K₀:=by rw [Finset.mem_Icc];omega
     have hk0_1:(2:ℝ)^k0*cH ≤ ‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) (Int.floor_le (Real.logb 2 (‖H s x‖ / cH)))
      rw [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos hpos hcs)] at this
      exact (le_div_iff₀ hcs).mp this
     have hk0_2:‖H s x‖ < (2:ℝ)^(k0+1)*cH:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ) < 2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖ / cH)))
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hpos hcs),← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     have hHK_eq:HK K₀ x=H s x:=by
      dsimp only [HK]
      rw [Finset.sum_eq_single k0]
      ·dsimp only [q6];rw [if_pos ⟨hcs,hk0_1,hk0_2⟩]
      ·intro k _ hne
       dsimp only [q6];rw [if_neg];rintro ⟨_,h1,h2⟩
       rcases lt_or_gt_of_ne hne with hlt | hgt
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) (Int.add_one_le_of_lt hlt)) hcs.le
        linarith
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ) ≤ 2) (Int.add_one_le_of_lt hgt)) hcs.le
        linarith
      ·intro h;exact absurd hk0_mem h
     simp [hHK_eq]
   have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
   rw [Real.sqrt_zero] at hsqrt
   exact hsqrt.congr fun K₀=>by dsimp only [Function.comp_apply];rw [← hsq K₀,Real.sqrt_sq (nN _)]
  ·have hc0:∫ x:R3,‖H s x‖^(6 / 5:ℝ)=0:=by
    have hnn:0 ≤ ∫ x:R3,‖H s x‖^(6 / 5:ℝ):=iN fun _=>rNN (nN _) _
    by_contra hne
    exact hcs (rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hne)) _)
   have hae0:H s =ᵐ[volume] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (fun _=>rNN (nN _) _) (hH65 s)).mp hc0
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    by_contra hne
    exact (rpow_pos_of_pos (norm_pos_iff.mpr hne) (6 / 5:ℝ)).ne' hx
   have hH0:q4 (H s)=0:=by
    apply Lp.ext
    filter_upwards [qg (hH2 s),hae0,Lp.coeFn_zero ℂ 2 (volume:Measure R3)] with x h1 h2 h3
    rw [h1,h2,h3]
   have hHK0:∀ K₀,q4 (HK K₀)=0:=fun K₀=>by
    have h0:HK K₀=0:=by ext x;exact Finset.sum_eq_zero fun k _=>by dsimp only [q6];rw [if_neg (fun h=>hcs h.1)]
    rw [h0,z6]
   have h0seq:(fun K₀:ℕ=>‖q4 (fun x=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q6 H k s x) - q4 (H s)‖) = fun _=>0:=funext fun K₀=>by change ‖q4 (HK K₀) - q4 (H s)‖=0;rw [hHK0 K₀,hH0,sub_self,norm_zero]
   rw [h0seq];exact tendsto_const_nhds
 have hFK_norm_le:∀ K₀ s,‖q4 (FK K₀ s)‖ ≤ ‖q4 (F s)‖:=hHK_norm_le F hF2 (fun k s=>(hFp k).2.1 s)
 have hGK_norm_le:∀ K₀ t,‖q4 (GK K₀ t)‖ ≤ ‖q4 (G t)‖:=hHK_norm_le G hG2 (fun m t=>(hGp m).2.1 t)
 have hFK_tendsto:∀ s:ℝ,Tendsto (fun K₀=>q4 (FK K₀ s)) atTop (𝓝 (q4 (F s))) :=
  hHK_tendsto F hF2 hF65 (fun k s=>(hFp k).2.1 s)
 have hGK_tendsto:∀ t:ℝ,Tendsto (fun K₀=>q4 (GK K₀ t)) atTop (𝓝 (q4 (G t))) :=
  hHK_tendsto G hG2 hG65 (fun m t=>(hGp m).2.1 t)
 let Tset:Set (ℝ × ℝ):={z | z.1 ∈ Icc a b∧z.2 ∈ Ioo a z.1}
 have hTset_m:MeasurableSet Tset :=
  (mIcc.preimage mFst).inter
   ((mLt mC mSnd).inter (mLt mSnd mFst))
 have hlim_K:Tendsto (fun K₀:ℕ=>∫ z:ℝ × ℝ,Tset.indicator (ΦK K₀) z ∂(volume.prod volume))
   atTop (𝓝 (∫ z:ℝ × ℝ,Tset.indicator Φfull z ∂(volume.prod volume))):=by
  refine tendsto_integral_of_dominated_convergence (fun z=>‖q4 (G z.1)‖*‖q4 (F z.2)‖) (fun K₀=>?_) (hGL1.mul_prod hFL1) (fun K₀=>oF fun z=>?_) (oF fun z=>?_)
  ·have hFK_sm:AEStronglyMeasurable (fun s=>q4 (FK K₀ s)) volume:=by
    have heq:(fun s=>q4 (FK K₀ s))=fun s=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 F k s):=funext (hFK_toL2 K₀)
    rw [heq];exact (integrable_finset_sum _ fun k _=>(hFp k).2.2.1).aestronglyMeasurable
   have hGK_sm:AEStronglyMeasurable (fun t=>q4 (GK K₀ t)) volume:=by
    have heq:(fun t=>q4 (GK K₀ t))=fun t=>∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 G m t):=funext (hGK_toL2 K₀)
    rw [heq];exact (integrable_finset_sum _ fun m _=>(hGp m).2.2.1).aestronglyMeasurable
   exact (AEStronglyMeasurable.inner (q1 hFK_sm).comp_snd (q1 hGK_sm).comp_fst).indicator hTset_m
  ·by_cases hz:z ∈ Tset
   ·rw [iM hz]
    calc
     ‖ΦK K₀ z‖
      ≤ ‖q0 (-z.2) (q4 (FK K₀ z.2))‖*‖q0 (-z.1) (q4 (GK K₀ z.1))‖:=norm_inner_le_norm _ _
     _=‖q4 (GK K₀ z.1)‖*‖q4 (FK K₀ z.2)‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
     _ ≤ ‖q4 (G z.1)‖*‖q4 (F z.2)‖ :=
       mul_le_mul (hGK_norm_le K₀ z.1) (hFK_norm_le K₀ z.2) (nN _) (nN _)
   ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
  ·by_cases hz:z ∈ Tset
   ·simp only [iM hz,ΦK,Φfull]
    have h1:Tendsto (fun K₀=>q0 (-z.2) (q4 (FK K₀ z.2))) atTop (𝓝 (q0 (-z.2) (q4 (F z.2)))) :=
     ((q0 (-z.2)).continuous.tendsto _).comp (hFK_tendsto z.2)
    have h2:Tendsto (fun K₀=>q0 (-z.1) (q4 (GK K₀ z.1))) atTop (𝓝 (q0 (-z.1) (q4 (G z.1)))) :=
     ((q0 (-z.1)).continuous.tendsto _).comp (hGK_tendsto z.1)
    exact h1.inner h2
   ·simp [iNM hz]
 have hrew_prod:∀ (P Q:ℝ→qa),Integrable P volume→Integrable Q volume →∫ z:ℝ × ℝ,Tset.indicator (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(volume.prod volume) =
   ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
  intro P Q hP hQ
  have hprod_int:Integrable (fun z:ℝ × ℝ =>
    Tset.indicator (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (volume.prod volume):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 hP.aestronglyMeasurable).comp_snd (q1 hQ.aestronglyMeasurable).comp_fst).indicator hTset_m
   refine (hQ.norm.mul_prod hP.norm).mono' hsm (oF fun z=>?_)
   by_cases hz:z ∈ Tset
   ·rw [iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=norm_inner_le_norm _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
   ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
  rw [integral_prod _ hprod_int,← iInd mIcc]
  congr 1;ext t
  by_cases ht:t ∈ Icc a b
  ·rw [iM ht,← iInd mIoo]
   congr 1;ext s
   simp only [indicator,Tset,mem_setOf_eq,ht,true_and]
  ·rw [iNM ht]
   have h0:∀ s,Tset.indicator (fun z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) (t,s)=0:=fun s=>by
    rw [iNM];intro h;exact ht h.1
   simp [h0]
 rw [← hrew_prod (fun s=>q4 (F s)) (fun t=>q4 (G t)) hF_toL2_int hG_toL2_int]
 refine le_of_tendsto hlim_K.norm (oF fun K₀=>?_)
 have hFK_int:Integrable (fun s=>q4 (FK K₀ s)) volume:=by
  have heq:(fun s=>q4 (FK K₀ s))=fun s=>∑ k ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 F k s):=funext (hFK_toL2 K₀)
  rw [heq];exact integrable_finset_sum _ fun k _=>(hFp k).2.2.1
 have hGK_int:Integrable (fun t=>q4 (GK K₀ t)) volume:=by
  have heq:(fun t=>q4 (GK K₀ t))=fun t=>∑ m ∈ Finset.Icc (-(K₀:ℤ)) K₀,q4 (q6 G m t):=funext (hGK_toL2 K₀)
  rw [heq];exact integrable_finset_sum _ fun m _=>(hGp m).2.2.1
 rw [hrew_prod _ _ hFK_int hGK_int]
 exact hret_K K₀
lemma zl :
  ∃ C_D > (0:ℝ),∀ (a b:ℝ),a ≤ b→∀ (F:ℝ→R3→ℂ),Measurable (uncurry F) →(∀ s ∉ Icc a b,F s=0) →(∀ s,MemLp (F s) 2 volume) →Integrable (fun s=>‖q4 (F s)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →‖∫ s in Icc a b,q0 (-s) (q4 (F s))‖^2 ≤
    C_D*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=ws
 refine ⟨2*C_KT,by positivity,fun a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩
 have hF_int:Integrable (fun s=>q4 (F s)) volume :=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hUF_int:IntegrableOn (fun s=>q0 (-s) (q4 (F s))) (Icc a b) volume :=
  qb hF_int.integrableOn
 set V:qa:=∫ s in Icc a b,q0 (-s) (q4 (F s))
 have hV_sq:(‖V‖^2:ℝ) = (∫ t in Icc a b,∫ s in Icc a b,⟪q0 (-s) (q4 (F s)),q0 (-t) (q4 (F t))⟫_ℂ).re:=by
  have h1:(‖V‖^2:ℝ)=(⟪V,V⟫_ℂ).re:=by
   rw [inner_self_eq_norm_sq_to_K];norm_cast
  rw [h1]
  congr 1
  have h2:⟪V,V⟫_ℂ=∫ t in Icc a b,⟪V,q0 (-t) (q4 (F t))⟫_ℂ :=
   ((innerSL ℂ V).integral_comp_comm hUF_int).symm
  rw [h2]
  refine setIntegral_congr_fun mIcc fun t _=>?_
  let L:qa →L[ℝ] ℂ :=
   {toLinearMap :=
     {toFun:=fun v=>⟪v,q0 (-t) (q4 (F t))⟫_ℂ
      map_add':=fun v w=>inner_add_left v w _
      map_smul':=fun r v=>by
       simp only [RingHom.id_apply]
       change ⟪(r:ℂ) • v,q0 (-t) (q4 (F t))⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (q4 (F t))⟫_ℂ
       rw [inner_smul_left,Complex.conj_ofReal] }
    cont:=cId.inner cC }
  exact (L.integral_comp_comm hUF_int).symm
 let Φ:ℝ × ℝ→ℂ:=fun z=>⟪q0 (-z.2) (q4 (F z.2)),q0 (-z.1) (q4 (F z.1))⟫_ℂ
 have hΦ_int:IntegrableOn Φ (Icc a b ×ˢ Icc a b) (volume.prod volume):=by
  have hsm:AEStronglyMeasurable Φ ((volume.prod volume).restrict (Icc a b ×ˢ Icc a b)) :=
   (AEStronglyMeasurable.inner
    (q1 hF_int.aestronglyMeasurable).comp_snd
    (q1 hF_int.aestronglyMeasurable).comp_fst).restrict
  refine (hFL1.mul_prod hFL1).integrableOn.mono' hsm (oF fun z=>?_)
  calc
   ‖Φ z‖ ≤ ‖q0 (-z.2) (q4 (F z.2))‖*‖q0 (-z.1) (q4 (F z.1))‖:=norm_inner_le_norm _ _
   _=‖q4 (F z.1)‖*‖q4 (F z.2)‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
 have hsplit:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) = (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)) +starRingEnd ℂ (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
  have hprod_eq:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) =
    ∫ z in Icc a b ×ˢ Icc a b,Φ z ∂(volume.prod volume):=by
   exact (setIntegral_prod Φ hΦ_int).symm
  let T1:Set (ℝ × ℝ):={z | z.1 ∈ Icc a b∧z.2 ∈ Ioo a z.1}
  let T2:Set (ℝ × ℝ):={z | z.2 ∈ Icc a b∧z.1 ∈ Ioo a z.2}
  have hT1_m:MeasurableSet T1 :=
   (mIcc.preimage mFst).inter
    ((mLt mC mSnd).inter (mLt mSnd mFst))
  have hT2_m:MeasurableSet T2 :=
   (mIcc.preimage mSnd).inter
    ((mLt mC mFst).inter (mLt mFst mSnd))
  have hdisj:Disjoint T1 T2:=disjoint_left.mpr fun z h1 h2=>by linarith [h1.2.2,h2.2.2]
  have hT1_sub:T1 ⊆ Icc a b ×ˢ Icc a b:=fun z hz=>⟨hz.1,hz.2.1.le,hz.2.2.le.trans hz.1.2⟩
  have hT2_sub:T2 ⊆ Icc a b ×ˢ Icc a b:=fun z hz=>⟨⟨hz.2.1.le,hz.2.2.le.trans hz.1.2⟩,hz.1⟩
  have hvol_diff:(volume.prod volume) ((Icc a b ×ˢ Icc a b) \ (T1 ∪ T2))=0:=by
   have hsub:(Icc a b ×ˢ Icc a b) \ (T1 ∪ T2) ⊆ ({z:ℝ × ℝ | z.1=z.2} ∪ {z:ℝ × ℝ | z.1=a} ∪ {z:ℝ × ℝ | z.2=a}):=by
    intro z ⟨hz,hnot⟩
    simp only [mem_union,mem_setOf_eq]
    by_contra hall;push_neg at hall
    rcases hall with ⟨⟨hne,h1a⟩,h2a⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    ·exact hnot (Or.inr ⟨hz.2,lt_of_le_of_ne hz.1.1 (Ne.symm h1a),hlt⟩)
    ·exact hnot (Or.inl ⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm h2a),hgt⟩)
   refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
   ·have hm:MeasurableSet {z:ℝ × ℝ | z.1=z.2}:=isClosed_eq cFst cSnd |>.measurableSet
    rw [Measure.prod_apply hm]
    have h0:∀ t:ℝ,volume (Prod.mk t ⁻¹' {z:ℝ × ℝ | z.1=z.2})=0:=fun t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.1=z.2}={t}:=by ext s;simp [eq_comm]
     rw [this];simp
    simp [h0]
   ·have hm:MeasurableSet {z:ℝ × ℝ | z.1=a}:=isClosed_eq cFst cC |>.measurableSet
    rw [Measure.prod_apply_symm hm]
    have h0:∀ s:ℝ,volume ((fun t=>(t,s)) ⁻¹' {z:ℝ × ℝ | z.1=a})=0:=fun s=>by
     have:(fun t=>(t,s)) ⁻¹' {z:ℝ × ℝ | z.1=a}={a}:=by ext t;simp
     rw [this];simp
    simp [h0]
   ·have hm:MeasurableSet {z:ℝ × ℝ | z.2=a}:=isClosed_eq cSnd cC |>.measurableSet
    rw [Measure.prod_apply hm]
    have h0:∀ t:ℝ,volume (Prod.mk t ⁻¹' {z:ℝ × ℝ | z.2=a})=0:=fun t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.2=a}={a}:=by ext s;simp
     rw [this];simp
    simp [h0]
  have hae_set:(Icc a b ×ˢ Icc a b:Set (ℝ × ℝ)) =ᵐ[volume.prod volume] ((T1 ∪ T2:Set (ℝ × ℝ))):=by
   refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_,hvol_diff⟩)
   have h0:(T1 ∪ T2) \ (Icc a b ×ˢ Icc a b)=∅ :=
    Set.diff_eq_empty.mpr (Set.union_subset hT1_sub hT2_sub)
   rw [h0,measure_empty]
  have hT1_eq:∫ z in T1,Φ z ∂(volume.prod volume)=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s):=by
   rw [← iInd hT1_m,integral_prod _ (hΦ_int.mono_set hT1_sub |> fun h=>(iiIff hT1_m).mpr h),← iInd mIcc]
   congr 1;ext t
   by_cases ht:t ∈ Icc a b
   ·rw [iM ht,← iInd mIoo]
    congr 1;ext s
    simp only [indicator,T1,mem_setOf_eq,ht,true_and]
   ·rw [iNM ht]
    have h0:∀ s,T1.indicator Φ (t,s)=0:=fun s=>by
     rw [iNM];intro h;exact ht h.1
    simp [h0]
  have hT2_eq:∫ z in T2,Φ z ∂(volume.prod volume)=starRingEnd ℂ (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
   have hconj:starRingEnd ℂ (∫ z in T1,Φ z ∂(volume.prod volume)) =
     ∫ z in T1,starRingEnd ℂ (Φ z) ∂(volume.prod volume) :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hΦ_int.mono_set hT1_sub)).symm
   rw [← hT1_eq,hconj,← iInd hT2_m,← iInd hT1_m]
   rw [integral_prod_symm _ ((iiIff hT2_m).mpr (hΦ_int.mono_set hT2_sub)),integral_prod _ ((iiIff hT1_m).mpr (show IntegrableOn (fun z=>starRingEnd ℂ (Φ z)) T1 (volume.prod volume) from Complex.conjCLE.toContinuousLinearMap.integrable_comp (hΦ_int.mono_set hT1_sub)))]
   congr 1;ext s;congr 1;ext t
   simp only [indicator,T1,T2,mem_setOf_eq]
   by_cases h:s ∈ Icc a b∧t ∈ Ioo a s
   ·rw [if_pos h,if_pos h];dsimp only [Φ];rw [inner_conj_symm]
   ·rw [if_neg h,if_neg h]
  rw [hprod_eq,setIntegral_congr_set hae_set,setIntegral_union hdisj hT2_m (hΦ_int.mono_set hT1_sub) (hΦ_int.mono_set hT2_sub),hT1_eq,hT2_eq]
 rw [hV_sq,hsplit]
 set Z:ℂ:=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)
 have hre:(Z+starRingEnd ℂ Z).re=2*Z.re:=by simp;ring
 rw [hre]
 have hZ_bd:=hbil a b hab F F hFm hFm hFsupp hFsupp hF2 hF2 hFL1 hFL1 hF65 hF65 hF65_L2 hF65_L2
 have hnn:0 ≤ ∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
  sIN mIcc fun _ _=>rNN (iN fun _=>rNN (nN _) _) _
 calc
  2*Z.re ≤ 2*‖Z‖:=mL (Complex.re_le_norm Z) (by norm_num)
  _ ≤ 2*(C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) *
      Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) :=
    mL hZ_bd (by norm_num)
  _=(2*C_KT)*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
    rw [mul_assoc C_KT,Real.mul_self_sqrt hnn];ring
lemma wu {a b M_bd:ℝ} (hab:a ≤ b) (hM:0 ≤ M_bd)
  {v:ℝ→R3→ℂ} (hv_m:Measurable (uncurry v))
  (hdual:∀ (G:ℝ→R3→ℂ),Measurable (uncurry G) →(∀ t ∉ Icc a b,G t=0) →(∀ t,MemLp (G t) 2 volume) →Integrable (fun t=>‖q4 (G t)‖) volume →(∀ t,Integrable (fun x:R3=>‖G t x‖^(6 / 5:ℝ)) volume) →Integrable (fun t=>(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →(∀ t ∈ Icc a b,Integrable (fun x:R3=>starRingEnd ℂ (v t x)*G t x) volume) →
   (∫ t in Icc a b,∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) ≤
    M_bd*Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) :
  ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
   oR (M_bd^2):=by
 have htrunc:∀ (R N:ℕ) (k:ℕ),
   let Rn:ℝ:=(R:ℝ)+1
   let Nn:ℝ:=(N:ℝ)+1
   let ε:ℝ:=((k:ℝ)+1)⁻¹
   let vMN:ℝ→R3→ℂ:=fun t x=>if ‖x‖ ≤ Rn∧‖v t x‖ ≤ Nn then v t x else 0
   let A:ℝ→ℝ:=fun t=>(∫ x:R3,‖vMN t x‖^6)^(1 / 3:ℝ)
   ∫ t in Icc a b,(if ε ≤ A t then A t else 0) ≤ M_bd^2:=by
  intro R N k Rn Nn ε vMN A
  have hRn:0 < Rn:=by positivity
  have hNn:0 < Nn:=by positivity
  have hε:0 < ε:=by positivity
  let Sball:Set (ℝ × R3):={p | ‖p.2‖ ≤ Rn∧‖v p.1 p.2‖ ≤ Nn}
  have hSball_m:MeasurableSet Sball :=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have hvMN_m:Measurable (uncurry vMN):=by
   have heq:uncurry vMN=Sball.indicator (uncurry v):=by
    ext ⟨t,x⟩;simp [vMN,Sball,indicator]
   rw [heq];exact hv_m.indicator hSball_m
  have hA_m:Measurable A :=
   (((cN.measurable.comp hvMN_m).pow_const 6).stronglyMeasurable.integral_prod_right.measurable).pow_const (1 / 3:ℝ)
  have hA_nn:∀ t,0 ≤ A t:=fun t=>rNN (iN fun _=>pow_nonneg (nN _) 6) _
  have hA_bd:∀ t,A t ≤ (Nn^6*(volume (closedBall (0:R3) Rn)).toReal)^(1 / 3:ℝ):=fun t=>by
   refine rLP (iN fun _=>pow_nonneg (nN _) 6) ?_ (by norm_num)
   have hdom:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>Nn^6) x) volume :=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   have hint_v:Integrable (fun x:R3=>‖vMN t x‖^6) volume :=
    hdom.mono' ((cN.measurable.comp (hvMN_m.comp (mC.prodMk mId))).pow_const 6).aestronglyMeasurable
     (oF fun x=>by
      rw [rN (pow_nonneg (nN _) 6)]
      by_cases hx:‖x‖ ≤ Rn
      ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
       rw [iM hxb];dsimp only [vMN]
       split_ifs with h
       ·exact pLP (nN _) h.2 6
       ·rw [norm_zero,zero_pow (by norm_num)];positivity
      ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
       rw [iNM hxb];dsimp only [vMN]
       rw [if_neg (fun h=>hx h.1),norm_zero,zero_pow (by norm_num)])
   calc
    ∫ x:R3,‖vMN t x‖^6
     ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (fun _=>Nn^6) x :=
      integral_mono hint_v hdom fun x=>by
       by_cases hx:‖x‖ ≤ Rn
       ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
        rw [iM hxb];dsimp only [vMN]
        split_ifs with h
        ·exact pLP (nN _) h.2 6
        ·rw [norm_zero,zero_pow (by norm_num)];positivity
       ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
        rw [iNM hxb];dsimp only [vMN]
        rw [if_neg (fun h=>hx h.1),norm_zero,zero_pow (by norm_num)]
    _=Nn^6*(volume (closedBall (0:R3) Rn)).toReal:=by
      rw [iInd mCB,setIntegral_const,sEM,Measure.real,mul_comm]
  let Eε:Set ℝ:={t | t ∈ Icc a b∧ε ≤ A t}
  have hEε_m:MeasurableSet Eε:=mIcc.inter (mLe mC hA_m)
  let G:ℝ→R3→ℂ:=fun t x =>
   if t ∈ Eε then ((A t^(-2:ℝ)*‖vMN t x‖^4:ℝ):ℂ)*vMN t x else 0
  have hG_m:Measurable (uncurry G):=by
   have heq:uncurry G=(Eε ×ˢ (univ:Set R3)).indicator (fun p:ℝ × R3=>((A p.1^(-2:ℝ)*‖vMN p.1 p.2‖^4:ℝ):ℂ)*vMN p.1 p.2):=by
    ext ⟨t,x⟩;simp [G,indicator]
   rw [heq]
   refine Measurable.indicator ?_ (hEε_m.prod MeasurableSet.univ)
   exact (cOR.measurable.comp (((hA_m.comp mFst).pow_const (-2:ℝ)).mul ((cN.measurable.comp hvMN_m).pow_const 4))).mul hvMN_m
  have hG_supp:∀ t ∉ Icc a b,G t=0:=fun t ht=>by
   ext x;dsimp only [G];rw [if_neg (fun h=>ht h.1)];rfl
  have hG_bd:∀ t x,‖G t x‖ ≤ if t ∈ Icc a b∧‖x‖ ≤ Rn then ε^(-2:ℝ)*Nn^5 else 0:=fun t x=>by
   dsimp only [G]
   by_cases hte:t ∈ Eε
   ·rw [if_pos hte]
    by_cases hx:‖x‖ ≤ Rn
    ·rw [if_pos ⟨hte.1,hx⟩]
     have hA_inv:A t^(-2:ℝ) ≤ ε^(-2:ℝ) :=
      rpow_le_rpow_of_nonpos hε hte.2 (by norm_num)
     have hv_le:‖vMN t x‖ ≤ Nn:=by
      dsimp only [vMN];split_ifs with h
      ·exact h.2
      ·rw [norm_zero];exact hNn.le
     rw [nM,cNR,rN (mul_nonneg (rNN (hA_nn t) _) (pow_nonneg (nN _) 4))]
     calc
      A t^(-2:ℝ)*‖vMN t x‖^4*‖vMN t x‖
       = A t^(-2:ℝ)*‖vMN t x‖^5:=by ring
      _ ≤ ε^(-2:ℝ)*Nn^5:=mul_le_mul hA_inv (pLP (nN _) hv_le 5) (by positivity) (by positivity)
    ·rw [if_neg (fun h=>hx h.2)]
     have h0:vMN t x=0:=by dsimp only [vMN];rw [if_neg (fun h=>hx h.1)]
     simp [h0]
   ·rw [if_neg hte,norm_zero];split_ifs
    ·positivity
    ·exact le_rfl
  have hG_mem2:∀ t,MemLp (G t) 2 volume:=fun t=>by
   have hm:AEStronglyMeasurable (G t) volume :=
    (hG_m.comp (mC.prodMk mId)).aestronglyMeasurable
   have hdom:MemLp (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>(ε^(-2:ℝ)*Nn^5:ℝ)) x) 2 volume:=by
    rw [memLp_indicator_iff_restrict mCB]
    haveI:IsFiniteMeasure (volume.restrict (closedBall (0:R3) Rn)):=⟨by rw [Measure.restrict_apply_univ];exact measure_closedBall_lt_top⟩
    exact memLp_const _
   refine hdom.mono hm (oF fun x=>?_)
   have h1:=hG_bd t x
   by_cases hx:‖x‖ ≤ Rn
   ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iM hxb,rN (by positivity)]
    refine h1.trans ?_;split_ifs
    ·exact le_rfl
    ·positivity
   ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iNM hxb,norm_zero]
    refine h1.trans ?_;rw [if_neg (fun h=>hx h.2)]
  have hG_L1:Integrable (fun t=>‖q4 (G t)‖) volume:=by
   have hsm:AEStronglyMeasurable (fun t=>‖q4 (G t)‖) volume:=(q7 hG_m hG_mem2).norm.aestronglyMeasurable
   set C_g:=Real.sqrt ((ε^(-2:ℝ)*Nn^5)^2*(volume (closedBall (0:R3) Rn)).toReal)
   have hdom:Integrable (fun t=>(Icc a b).indicator (fun _=>C_g) t) volume :=
    (iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne))
   refine hdom.mono' hsm (oF fun t=>?_)
   rw [rN (nN _)]
   by_cases ht:t ∈ Icc a b
   ·rw [iM ht]
    have hsq:‖q4 (G t)‖^2 ≤ (ε^(-2:ℝ)*Nn^5)^2*(volume (closedBall (0:R3) Rn)).toReal:=by
     rw [wf (hG_mem2 t)]
     have hdomx:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>(ε^(-2:ℝ)*Nn^5)^2) x) volume :=
      (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
     calc
      ∫ x:R3,‖G t x‖^2
       ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (fun _=>(ε^(-2:ℝ)*Nn^5)^2) x :=
        integral_mono (hG_mem2 t).norm.integrable_sq hdomx fun x=>by
         have h1:=hG_bd t x
         by_cases hx:‖x‖ ≤ Rn
         ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
          rw [iM hxb];rw [if_pos ⟨ht,hx⟩] at h1
          exact pLP (nN _) h1 2
         ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
          rw [iNM hxb];rw [if_neg (fun h=>hx h.2)] at h1
          have:‖G t x‖=0:=le_antisymm h1 (nN _)
          rw [this];norm_num
      _=(ε^(-2:ℝ)*Nn^5)^2*(volume (closedBall (0:R3) Rn)).toReal:=by
        rw [iInd mCB,setIntegral_const,sEM,Measure.real,mul_comm]
    calc
     ‖q4 (G t)‖=Real.sqrt (‖q4 (G t)‖^2):=(Real.sqrt_sq (nN _)).symm
     _ ≤ C_g:=Real.sqrt_le_sqrt hsq
   ·rw [iNM ht,hG_supp t ht,z6,norm_zero]
  have hG_65:∀ t,Integrable (fun x:R3=>‖G t x‖^(6 / 5:ℝ)) volume:=fun t=>by
   have hm:AEStronglyMeasurable (fun x:R3=>‖G t x‖^(6 / 5:ℝ)) volume :=
    ((cN.measurable.comp (hG_m.comp (mC.prodMk mId))).pow_const (6 / 5:ℝ)).aestronglyMeasurable
   have hdom:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>(ε^(-2:ℝ)*Nn^5)^(6 / 5:ℝ)) x) volume :=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine hdom.mono' hm (oF fun x=>?_)
   rw [rN (rNN (nN _) _)]
   have h1:=hG_bd t x
   by_cases hx:‖x‖ ≤ Rn
   ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iM hxb]
    have h1':‖G t x‖ ≤ ε^(-2:ℝ)*Nn^5:=h1.trans (by split_ifs <;> [exact le_rfl;positivity])
    exact rLP (nN _) h1' (by norm_num)
   ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iNM hxb]
    rw [if_neg (fun h=>hx h.2)] at h1
    have:‖G t x‖=0:=le_antisymm h1 (nN _)
    rw [this,Real.zero_rpow (by norm_num)]
  have hG_norm65_eq:∀ t,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)=if t ∈ Eε then A t else 0:=fun t=>by
   by_cases hte:t ∈ Eε
   ·rw [if_pos hte]
    have hAt_pos:0 < A t:=lt_of_lt_of_le hε hte.2
    have hpt:∀ x,‖G t x‖^(6 / 5:ℝ)=A t^(-(12 / 5:ℝ))*‖vMN t x‖^6:=fun x=>by
     dsimp only [G];rw [if_pos hte,nM,cNR,rN (mul_nonneg (rNN (hA_nn t) _) (pow_nonneg (nN _) 4)),mul_assoc,show ‖vMN t x‖^4*‖vMN t x‖=‖vMN t x‖^5 by ring,mul_rpow (rNN (hA_nn t) _) (pow_nonneg (nN _) 5),← rpow_mul (hA_nn t),← rpow_natCast ‖vMN t x‖ 5,← rpow_mul (nN _)]
     norm_num [rpow_natCast]
    simp_rw [hpt]
    rw [iCM]
    have hA3:∫ x:R3,‖vMN t x‖^6=A t^(3:ℝ):=by
     dsimp only [A];rw [← rpow_mul (iN fun _=>pow_nonneg (nN _) 6)];norm_num
    rw [hA3,← rpow_add hAt_pos,← rpow_mul hAt_pos.le]
    norm_num
   ·rw [if_neg hte]
    have h0:∀ x,‖G t x‖^(6 / 5:ℝ)=0:=fun x=>by
     dsimp only [G];rw [if_neg hte,norm_zero,Real.zero_rpow (by norm_num)]
    simp [h0,Real.zero_rpow (by norm_num:(5 / 3:ℝ) ≠ 0)]
  have hG_65_L2:Integrable (fun t=>(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume:=by
   simp_rw [hG_norm65_eq]
   have hdom:Integrable (fun t=>(Icc a b).indicator (fun _=>(Nn^6*(volume (closedBall (0:R3) Rn)).toReal)^(1 / 3:ℝ)) t) volume :=
    (iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne))
   refine hdom.mono' ((hA_m.ite hEε_m mC).aestronglyMeasurable) (oF fun t=>?_)
   by_cases hte:t ∈ Eε
   ·rw [if_pos hte,iM hte.1,rN (hA_nn t)]
    exact hA_bd t
   ·rw [if_neg hte,norm_zero];by_cases ht:t ∈ Icc a b
    ·rw [iM ht];positivity
    ·rw [iNM ht]
  have hpair_int:∀ t ∈ Icc a b,Integrable (fun x:R3=>starRingEnd ℂ (v t x)*G t x) volume:=fun t ht=>by
   have hm:AEStronglyMeasurable (fun x:R3=>starRingEnd ℂ (v t x)*G t x) volume :=
    ((cCC.measurable.comp (hv_m.comp (mC.prodMk mId))).mul
     (hG_m.comp (mC.prodMk mId))).aestronglyMeasurable
   have hdom:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>Nn*(ε^(-2:ℝ)*Nn^5)) x) volume :=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine hdom.mono' hm (oF fun x=>?_)
   rw [nM,RCLike.norm_conj]
   by_cases hte:t ∈ Eε
   ·by_cases hxv:‖x‖ ≤ Rn∧‖v t x‖ ≤ Nn
    ·have hxb:x ∈ closedBall (0:R3) Rn:=mem_closedBall.mpr (by rw [dZR];exact hxv.1)
     rw [iM hxb]
     have h1:=hG_bd t x;rw [if_pos ⟨ht,hxv.1⟩] at h1
     exact mul_le_mul hxv.2 h1 (nN _) hNn.le
    ·have h0:G t x=0:=by dsimp only [G,vMN];rw [if_pos hte,if_neg hxv,mul_zero]
     rw [h0,norm_zero,mul_zero];by_cases hx:x ∈ closedBall (0:R3) Rn
     ·rw [iM hx];positivity
     ·rw [iNM hx]
   ·have h0:G t x=0:=by dsimp only [G];rw [if_neg hte]
    rw [h0,norm_zero,mul_zero];by_cases hx:x ∈ closedBall (0:R3) Rn
    ·rw [iM hx];positivity
    ·rw [iNM hx]
  have hpair_eq:∀ t ∈ Icc a b,(∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re)=if ε ≤ A t then A t else 0:=fun t ht=>by
   by_cases hεA:ε ≤ A t
   ·have hte:t ∈ Eε:=⟨ht,hεA⟩
    rw [if_pos hεA]
    have hAt_pos:0 < A t:=lt_of_lt_of_le hε hεA
    have hpt:∀ x,(starRingEnd ℂ (v t x)*G t x).re=A t^(-2:ℝ)*‖vMN t x‖^6:=fun x=>by
     dsimp only [G];rw [if_pos hte]
     by_cases hxv:‖x‖ ≤ Rn∧‖v t x‖ ≤ Nn
     ·have hv_eq:vMN t x=v t x:=by dsimp only [vMN];rw [if_pos hxv]
      rw [hv_eq]
      have hmul:starRingEnd ℂ (v t x)*(((A t^(-2:ℝ)*‖v t x‖^4:ℝ):ℂ)*v t x) = ((A t^(-2:ℝ)*‖v t x‖^4:ℝ):ℂ)*(starRingEnd ℂ (v t x)*v t x):=by ring
      rw [hmul,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
     ·have hv_eq:vMN t x=0:=by dsimp only [vMN];rw [if_neg hxv]
      simp [hv_eq]
    simp_rw [hpt]
    rw [iCM]
    have hA3:∫ x:R3,‖vMN t x‖^6=A t^(3:ℝ):=by
     dsimp only [A];rw [← rpow_mul (iN fun _=>pow_nonneg (nN _) 6)];norm_num
    rw [hA3,← rpow_add hAt_pos];norm_num
   ·have hte:t ∉ Eε:=fun h=>hεA h.2
    rw [if_neg hεA]
    have h0:∀ x,(starRingEnd ℂ (v t x)*G t x).re=0:=fun x=>by dsimp only [G];rw [if_neg hte,mul_zero,Complex.zero_re]
    simp [h0]
  have hdu:=hdual G hG_m hG_supp hG_mem2 hG_L1 hG_65 hG_65_L2 hpair_int
  have hlhs_eq:(∫ t in Icc a b,∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) =
    ∫ t in Icc a b,(if ε ≤ A t then A t else 0) :=
   setIntegral_congr_fun mIcc hpair_eq
  have hrhs_eq:(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) =
    ∫ t in Icc a b,(if ε ≤ A t then A t else 0):=by
   refine setIntegral_congr_fun mIcc fun t ht=>?_
   rw [hG_norm65_eq t]
   by_cases hεA:ε ≤ A t
   ·rw [if_pos ⟨ht,hεA⟩,if_pos hεA]
   ·rw [if_neg (fun h=>hεA h.2),if_neg hεA]
  rw [hlhs_eq,hrhs_eq] at hdu
  set Ival:=∫ t in Icc a b,(if ε ≤ A t then A t else 0)
  have hI_nn:0 ≤ Ival:=sIN mIcc fun t _=>by split_ifs <;> [exact hA_nn t;exact le_rfl]
  by_cases hI0:Ival=0
  ·rw [hI0];exact sN M_bd
  ·have hI_pos:0 < Ival:=lt_of_le_of_ne hI_nn (Ne.symm hI0)
   have hsq:Real.sqrt Ival ≤ M_bd:=by
    have h1:Real.sqrt Ival*Real.sqrt Ival ≤ M_bd*Real.sqrt Ival:=by
     rwa [Real.mul_self_sqrt hI_nn]
    exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr hI_pos)
   calc
    Ival=(Real.sqrt Ival)^2:=(Real.sq_sqrt hI_nn).symm
    _ ≤ M_bd^2:=pLP (Real.sqrt_nonneg _) hsq 2
 have hstep_RN:∀ R N:ℕ,
   let Rn:ℝ:=(R:ℝ)+1
   let Nn:ℝ:=(N:ℝ)+1
   let vMN:ℝ→R3→ℂ:=fun t x=>if ‖x‖ ≤ Rn∧‖v t x‖ ≤ Nn then v t x else 0
   ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖vMN t x‖^6))^(1 / 3:ℝ) ≤ oR (M_bd^2):=by
  intro R N Rn Nn vMN
  let A:ℝ→ℝ:=fun t=>(∫ x:R3,‖vMN t x‖^6)^(1 / 3:ℝ)
  let Sball:Set (ℝ × R3):={p | ‖p.2‖ ≤ Rn∧‖v p.1 p.2‖ ≤ Nn}
  have hSball_m:MeasurableSet Sball :=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have hvMN_m:Measurable (uncurry vMN):=by
   have heq:uncurry vMN=Sball.indicator (uncurry v):=by
    ext ⟨t,x⟩;simp [vMN,Sball,indicator]
   rw [heq];exact hv_m.indicator hSball_m
  have hA_m:Measurable A :=
   (((cN.measurable.comp hvMN_m).pow_const 6).stronglyMeasurable.integral_prod_right.measurable).pow_const (1 / 3:ℝ)
  have hA_nn:∀ t,0 ≤ A t:=fun t=>rNN (iN fun _=>pow_nonneg (nN _) 6) _
  have hvMN_int:∀ t,Integrable (fun x:R3=>‖vMN t x‖^6) volume:=fun t=>by
   have hdom:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>Nn^6) x) volume :=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine hdom.mono' ((cN.measurable.comp (hvMN_m.comp (mC.prodMk mId))).pow_const 6).aestronglyMeasurable (oF fun x=>?_)
   rw [rN (pow_nonneg (nN _) 6)]
   by_cases hx:‖x‖ ≤ Rn
   ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iM hxb];dsimp only [vMN]
    split_ifs with h
    ·exact pLP (nN _) h.2 6
    ·rw [norm_zero,zero_pow (by norm_num)];positivity
   ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw [iNM hxb];dsimp only [vMN]
    rw [if_neg (fun h=>hx h.1),norm_zero,zero_pow (by norm_num)]
  have hA_eq:∀ t,(∫⁻ x:R3,oR (‖vMN t x‖^6))^(1 / 3:ℝ)=oR (A t):=fun t=>by
   rw [← oFi (hvMN_int t) (oF fun _=>pow_nonneg (nN _) 6),oRp (iN fun _=>pow_nonneg (nN _) 6) (by norm_num)]
  simp_rw [hA_eq]
  let f:ℕ→ℝ→ℝ≥0∞:=fun k t=>oR (if ((k:ℝ)+1)⁻¹ ≤ A t then A t else 0)
  have hf_m:∀ k,Measurable (f k):=fun k =>
   eOR.measurable.comp (hA_m.ite (mLe mC hA_m) mC)
  have hf_mono:Monotone f:=fun k1 k2 hle t=>by
   dsimp only [f]
   refine oRl ?_
   have hinv:((k2:ℝ)+1)⁻¹ ≤ ((k1:ℝ)+1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
   by_cases h1:((k1:ℝ)+1)⁻¹ ≤ A t
   ·rw [if_pos h1,if_pos (hinv.trans h1)]
   ·rw [if_neg h1];split_ifs <;> [exact hA_nn t;exact le_rfl]
  have hsup_eq:(fun t=>oR (A t))=fun t=>⨆ k:ℕ,f k t:=by
   ext t
   by_cases hAt0:A t=0
   ·rw [hAt0,oRz]
    symm;refine le_antisymm (iSup_le fun k=>?_) bot_le
    dsimp only [f];rw [hAt0,if_neg (not_le_of_gt (by positivity:(0:ℝ) < ((k:ℝ)+1)⁻¹)),oRz]
   ·have hAt_pos:0 < A t:=lt_of_le_of_ne (hA_nn t) (Ne.symm hAt0)
    refine le_antisymm ?_ (iSup_le fun k=>oRl (by split_ifs <;> [exact le_rfl;exact hA_nn t]))
    obtain ⟨k,hk⟩:=exists_nat_gt (A t)⁻¹
    have hle_k:((k:ℝ)+1)⁻¹ ≤ A t:=by
     have h1:(A t)⁻¹ < (k:ℝ)+1:=by linarith
     exact le_of_lt ((inv_lt_comm₀ hAt_pos (by positivity:(0:ℝ) < (k:ℝ)+1)).mp h1)
    refine le_trans ?_ (le_iSup (fun k=>f k t) k)
    dsimp only [f];rw [if_pos hle_k]
  rw [hsup_eq,lintegral_iSup hf_m hf_mono]
  refine iSup_le fun k=>?_
  have hint_k:IntegrableOn (fun t=>if ((k:ℝ)+1)⁻¹ ≤ A t then A t else 0) (Icc a b) volume:=by
   have hbd_A:∀ t,A t ≤ (Nn^6*(volume (closedBall (0:R3) Rn)).toReal)^(1 / 3:ℝ):=fun t=>by
    refine rLP (iN fun _=>pow_nonneg (nN _) 6) ?_ (by norm_num)
    have hdom:Integrable (fun x:R3=>(closedBall (0:R3) Rn).indicator (fun _=>Nn^6) x) volume :=
     (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
    calc
     ∫ x:R3,‖vMN t x‖^6
      ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (fun _=>Nn^6) x :=
       integral_mono (hvMN_int t) hdom fun x=>by
        by_cases hx:‖x‖ ≤ Rn
        ·have hxb:x ∈ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
         rw [iM hxb];dsimp only [vMN]
         split_ifs with h <;> [exact pLP (nN _) h.2 6;(rw [norm_zero,zero_pow (by norm_num)];positivity)]
        ·have hxb:x ∉ closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
         rw [iNM hxb];dsimp only [vMN];rw [if_neg (fun h=>hx h.1),norm_zero,zero_pow (by norm_num)]
     _=Nn^6*(volume (closedBall (0:R3) Rn)).toReal:=by
       rw [iInd mCB,setIntegral_const,sEM,Measure.real,mul_comm]
   refine (iOC (C:=(Nn^6*(volume (closedBall (0:R3) Rn)).toReal)^(1 / 3:ℝ)) (hs:=measure_Icc_lt_top.ne)).mono' (hA_m.ite (mLe mC hA_m) mC).aestronglyMeasurable (oF fun t=>?_)
   split_ifs
   ·rw [rN (hA_nn t)];exact hbd_A t
   ·rw [norm_zero];positivity
  rw [← oFi hint_k
   (oF fun t=>by
    change (0:ℝ) ≤ if ((k:ℝ)+1)⁻¹ ≤ A t then A t else 0
    split_ifs
    ·exact hA_nn t
    ·exact le_rfl)]
  exact oRl (htrunc R N k)
 let g:ℕ→ℝ→ℝ≥0∞:=fun n t =>
  (∫⁻ x:R3,oR (‖if ‖x‖ ≤ (n:ℝ)+1∧‖v t x‖ ≤ (n:ℝ)+1 then v t x else 0‖^6))^(1 / 3:ℝ)
 have hg_m:∀ n,Measurable (g n):=fun n=>by
  let Sn:Set (ℝ × R3):={p | ‖p.2‖ ≤ (n:ℝ)+1∧‖v p.1 p.2‖ ≤ (n:ℝ)+1}
  have hSn:MeasurableSet Sn :=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have hvn:Measurable (fun p:ℝ × R3=>oR (‖Sn.indicator (uncurry v) p‖^6)) :=
   eOR.measurable.comp ((cN.measurable.comp (hv_m.indicator hSn)).pow_const 6)
  have heq:g n=fun t=>(∫⁻ x:R3,oR (‖Sn.indicator (uncurry v) (t,x)‖^6))^(1 / 3:ℝ):=by
   ext t;dsimp only [g];congr 1;refine lC fun x=>?_
   by_cases h1:‖x‖ ≤ (n:ℝ)+1∧‖v t x‖ ≤ (n:ℝ)+1
   ·simp only [Sn,indicator,mem_setOf_eq,uncurry,h1,↓reduceIte]
   ·simp only [Sn,indicator,mem_setOf_eq,uncurry,h1,↓reduceIte]
  rw [heq];exact (Measurable.lintegral_prod_right' hvn).pow_const (1 / 3:ℝ)
 have hg_mono:Monotone g:=fun n1 n2 hle t=>by
  dsimp only [g]
  refine ENNReal.rpow_le_rpow (lM fun x=>oRl ?_) (by norm_num)
  have hle':(n1:ℝ)+1 ≤ (n2:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
  by_cases h1:‖x‖ ≤ (n1:ℝ)+1∧‖v t x‖ ≤ (n1:ℝ)+1
  ·rw [if_pos h1,if_pos ⟨h1.1.trans hle',h1.2.trans hle'⟩]
  ·rw [if_neg h1,norm_zero,zero_pow (by norm_num)];exact pow_nonneg (nN _) 6
 have hsup_g:(fun t=>(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ))=fun t=>⨆ n:ℕ,g n t:=by
  ext t
  let h:ℕ→R3→ℝ≥0∞:=fun n x =>
   oR (‖if ‖x‖ ≤ (n:ℝ)+1∧‖v t x‖ ≤ (n:ℝ)+1 then v t x else 0‖^6)
  have hh_m:∀ n,Measurable (h n):=fun n=>by
   let Sn:Set R3:={x | ‖x‖ ≤ (n:ℝ)+1∧‖v t x‖ ≤ (n:ℝ)+1}
   have hvt:Measurable (v t):=hv_m.comp (mC.prodMk mId)
   have hSn:MeasurableSet Sn :=
    (mLe cN.measurable mC).inter
     (mLe (cN.measurable.comp hvt) mC)
   have heq:h n=fun x=>oR (‖Sn.indicator (v t) x‖^6):=by
    ext x
    by_cases h1:‖x‖ ≤ (n:ℝ)+1∧‖v t x‖ ≤ (n:ℝ)+1
    ·simp only [h,Sn,indicator,mem_setOf_eq,h1,↓reduceIte]
    ·simp only [h,Sn,indicator,mem_setOf_eq,h1,↓reduceIte]
   rw [heq];exact eOR.measurable.comp ((cN.measurable.comp (hvt.indicator hSn)).pow_const 6)
  have hh_mono:Monotone h:=fun n1 n2 hle x=>by
   dsimp only [h];refine oRl ?_
   have hle':(n1:ℝ)+1 ≤ (n2:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
   by_cases h1:‖x‖ ≤ (n1:ℝ)+1∧‖v t x‖ ≤ (n1:ℝ)+1
   ·rw [if_pos h1,if_pos ⟨h1.1.trans hle',h1.2.trans hle'⟩]
   ·rw [if_neg h1,norm_zero,zero_pow (by norm_num)];exact pow_nonneg (nN _) 6
  have hsup_h:(fun x=>oR (‖v t x‖^6))=fun x=>⨆ n:ℕ,h n x:=by
   ext x
   refine le_antisymm ?_ (iSup_le fun n=>oRl (by
    split_ifs <;> [exact le_rfl;(rw [norm_zero,zero_pow (by norm_num)];exact pow_nonneg (nN _) 6)]))
   obtain ⟨n,hn⟩:=exists_nat_ge (max ‖x‖ ‖v t x‖)
   refine le_trans ?_ (le_iSup (fun n=>h n x) n)
   dsimp only [h]
   have h1:‖x‖ ≤ (n:ℝ)+1:=(le_max_left _ _).trans (hn.trans (by linarith))
   have h2:‖v t x‖ ≤ (n:ℝ)+1:=(le_max_right _ _).trans (hn.trans (by linarith))
   rw [if_pos ⟨h1,h2⟩]
  rw [hsup_h,lintegral_iSup hh_m hh_mono]
  have hcont:Continuous (fun z:ℝ≥0∞=>z^(1 / 3:ℝ)):=ENNReal.continuous_rpow_const
  have hmono_r:Monotone (fun z:ℝ≥0∞=>z^(1 / 3:ℝ)):=fun a b hab=>ENNReal.rpow_le_rpow hab (by norm_num)
  exact hmono_r.map_iSup_of_continuousAt hcont.continuousAt (by simp [g,h])
 rw [hsup_g,lintegral_iSup hg_m hg_mono]
 exact iSup_le fun n=>hstep_RN n n
lemma wK :
  ∃ C_H > (0:ℝ),∀ (a b:ℝ),a ≤ b→∀ (f:qa) (v:ℝ→R3→ℂ),Measurable (uncurry v) →(∀ t ∈ Icc a b,(q0 t f:R3→ℂ) =ᵐ[volume] v t) →∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_H*‖f‖^2):=by
 obtain ⟨C_D,hCD_pos,hdual⟩:=zl
 refine ⟨C_D,hCD_pos,fun a b hab f v hvm hvae=>?_⟩
 set M_bd:ℝ:=Real.sqrt C_D*‖f‖
 have hM_nn:0 ≤ M_bd:=mul_nonneg (Real.sqrt_nonneg _) (nN _)
 have hM_sq:M_bd^2=C_D*‖f‖^2:=by
  dsimp only [M_bd];rw [mul_pow,Real.sq_sqrt hCD_pos.le]
 rw [← hM_sq]
 refine wu hab hM_nn hvm fun G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have hG_int:Integrable (fun t=>q4 (G t)) volume :=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hUG_int:IntegrableOn (fun t=>q0 (-t) (q4 (G t))) (Icc a b) volume :=
  qb hG_int.integrableOn
 have hinner_eq:(∫ t in Icc a b,∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) = (⟪f,∫ t in Icc a b,q0 (-t) (q4 (G t))⟫_ℂ).re:=by
  have hpt:∀ t ∈ Icc a b,(∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) = (⟪f,q0 (-t) (q4 (G t))⟫_ℂ).re:=fun t ht=>by
   have h1:⟪f,q0 (-t) (q4 (G t))⟫_ℂ=⟪q0 t f,q4 (G t)⟫_ℂ:=by
    rw [qZ]
   rw [h1,L2.inner_def]
   change _=Complex.reCLM (∫ x:R3,_)
   rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
   refine iCA ?_
   filter_upwards [hvae t ht,qg (hG2 t)] with x hx1 hx2
   rw [hx1,hx2];simp [RCLike.inner_apply',mul_comm]
  rw [setIntegral_congr_fun mIcc hpt]
  have hpull:(⟪f,∫ t in Icc a b,q0 (-t) (q4 (G t))⟫_ℂ) =
    ∫ t in Icc a b,⟪f,q0 (-t) (q4 (G t))⟫_ℂ :=
   (innerSL ℂ f).integral_comp_comm hUG_int |>.symm
  rw [hpull]
  change _=Complex.reCLM (∫ t in Icc a b,(innerSL ℂ f) (q0 (-t) (q4 (G t))))
  rw [← Complex.reCLM.integral_comp_comm ((innerSL ℂ f).integrable_comp hUG_int)]
  rfl
 rw [hinner_eq]
 have hdu:=hdual a b hab G hGm hGsupp hG2 hGL1 hG65 hG65_L2
 have hnorm_du:‖∫ t in Icc a b,q0 (-t) (q4 (G t))‖ ≤
   Real.sqrt C_D*Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
  calc
   ‖∫ t in Icc a b,q0 (-t) (q4 (G t))‖
    = Real.sqrt (‖∫ t in Icc a b,q0 (-t) (q4 (G t))‖^2):=(Real.sqrt_sq (nN _)).symm
   _ ≤ Real.sqrt (C_D*∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=Real.sqrt_le_sqrt hdu
   _=Real.sqrt C_D*Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) :=
     Real.sqrt_mul hCD_pos.le _
 calc
  (⟪f,∫ t in Icc a b,q0 (-t) (q4 (G t))⟫_ℂ).re
   ≤ ‖⟪f,∫ t in Icc a b,q0 (-t) (q4 (G t))⟫_ℂ‖:=Complex.re_le_norm _
  _ ≤ ‖f‖*‖∫ t in Icc a b,q0 (-t) (q4 (G t))‖:=norm_inner_le_norm _ _
  _ ≤ ‖f‖*(Real.sqrt C_D*Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) :=
    mL hnorm_du (nN _)
  _=M_bd*Real.sqrt (∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
    dsimp only [M_bd];ring
lemma wk :
  ∃ C_R > (0:ℝ),∀ (a b:ℝ),a ≤ b→∀ (F:ℝ→R3→ℂ) (v:ℝ→R3→ℂ),Measurable (uncurry F) →(∀ s ∉ Icc a b,F s=0) →(∀ s,MemLp (F s) 2 volume) →Integrable (fun s=>‖q4 (F s)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →Measurable (uncurry v) →
   (∀ t ∈ Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q4 (F s))):qa):R3→ℂ) =ᵐ[volume] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=ws
 refine ⟨C_KT^2,by positivity,fun a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩
 have hF_int:Integrable (fun s=>q4 (F s)) volume :=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hF_nn:0 ≤ ∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
  sIN mIcc fun _ _=>rNN (iN fun _=>rNN (nN _) _) _
 set M_bd:ℝ:=C_KT*Real.sqrt (∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ))
 have hM_nn:0 ≤ M_bd:=mul_nonneg hCKT_pos.le (Real.sqrt_nonneg _)
 have hM_sq:M_bd^2=C_KT^2*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
  dsimp only [M_bd];rw [mul_pow,Real.sq_sqrt hF_nn]
 rw [← hM_sq]
 refine wu hab hM_nn hvm fun G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have hG_int:Integrable (fun t=>q4 (G t)) volume :=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hinner_eq:(∫ t in Icc a b,∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) = (∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q4 (F s)),q0 (-t) (q4 (G t))⟫_ℂ).re:=by
  have hpt:∀ t ∈ Icc a b,(∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) = (∫ s in Ioo a t,⟪q0 (-s) (q4 (F s)),q0 (-t) (q4 (G t))⟫_ℂ).re:=fun t ht=>by
   have hUF_t:IntegrableOn (fun s=>q0 (-s) (q4 (F s))) (Icc a t) volume :=
    qb hF_int.integrableOn
   have h1:(∫ x:R3,(starRingEnd ℂ (v t x)*G t x).re) = (⟪q0 t (∫ s in Icc a t,q0 (-s) (q4 (F s))),q4 (G t)⟫_ℂ).re:=by
    rw [L2.inner_def]
    change _=Complex.reCLM (∫ x:R3,_)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine iCA ?_
    filter_upwards [hvae t ht,qg (hG2 t)] with x hx1 hx2
    rw [hx1,hx2];simp [RCLike.inner_apply',mul_comm]
   rw [h1]
   congr 1
   rw [qZ]
   let L:qa →L[ℝ] ℂ :=
    {toLinearMap :=
      {toFun:=fun w=>⟪w,q0 (-t) (q4 (G t))⟫_ℂ
       map_add':=fun w1 w2=>inner_add_left w1 w2 _
       map_smul':=fun r w=>by
        simp only [RingHom.id_apply]
        change ⟪(r:ℂ) • w,q0 (-t) (q4 (G t))⟫_ℂ=(r:ℂ)*⟪w,q0 (-t) (q4 (G t))⟫_ℂ
        rw [inner_smul_left,Complex.conj_ofReal] }
     cont:=cId.inner cC }
   change L (∫ s in _,_)=_
   rw [← L.integral_comp_comm hUF_t]
   exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
  rw [setIntegral_congr_fun mIcc hpt]
  have houter_int:IntegrableOn (fun t=>∫ s in Ioo a t,⟪q0 (-s) (q4 (F s)),q0 (-t) (q4 (G t))⟫_ℂ) (Icc a b) volume:=by
   let Tset:Set (ℝ × ℝ):={z | z.1 ∈ Icc a b∧z.2 ∈ Ioo a z.1}
   have hTset_m:MeasurableSet Tset :=
    (mIcc.preimage mFst).inter
     ((mLt mC mSnd).inter (mLt mSnd mFst))
   have hprod:Integrable (fun z:ℝ × ℝ =>
     Tset.indicator (fun z=>⟪q0 (-z.2) (q4 (F z.2)),q0 (-z.1) (q4 (G z.1))⟫_ℂ) z) (volume.prod volume):=by
    have hsm:AEStronglyMeasurable (fun z:ℝ × ℝ =>
      Tset.indicator (fun z=>⟪q0 (-z.2) (q4 (F z.2)),q0 (-z.1) (q4 (G z.1))⟫_ℂ) z) (volume.prod volume) :=
     (AEStronglyMeasurable.inner (𝕜:=ℂ)
      (q1 hF_int.aestronglyMeasurable).comp_snd
      (q1 hG_int.aestronglyMeasurable).comp_fst).indicator hTset_m
    refine (hGL1.mul_prod hFL1).mono' hsm (oF fun z=>?_)
    by_cases hz:z ∈ Tset
    ·rw [iM hz]
     calc
      _ ≤ ‖q0 (-z.2) (q4 (F z.2))‖*‖q0 (-z.1) (q4 (G z.1))‖:=norm_inner_le_norm _ _
      _=‖q4 (G z.1)‖*‖q4 (F z.2)‖:=by rw [(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
    ·rw [iNM hz,norm_zero];exact mul_nonneg (nN _) (nN _)
   refine hprod.integral_prod_left.integrableOn.congr_fun (fun t ht=>?_) mIcc
   dsimp only;rw [← iInd mIoo]
   congr 1;ext s;simp only [indicator,Tset,mem_setOf_eq,ht,true_and]
  change _=Complex.reCLM (∫ t in Icc a b,_)
  rw [← Complex.reCLM.integral_comp_comm houter_int]
  rfl
 rw [hinner_eq]
 exact (Complex.re_le_norm _).trans (hbil a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2)
lemma vm {f:R3→ℂ} (hf:MemLp f 2 volume) :
  w8 (q4 f)=q4 (fun x=>starRingEnd ℂ (f x)):=by
 have hfc:MemLp (fun x=>starRingEnd ℂ (f x)) 2 volume :=
  hf.norm.mono' (cCC.comp_aestronglyMeasurable hf.aestronglyMeasurable)
   (oF fun x=>by simp)
 apply Lp.ext
 filter_upwards [qT (q4 f),qg hf,qg hfc] with x h1 h2 h3
 rw [h1,h2,h3]
lemma wX :
  ∃ C_R > (0:ℝ),∀ (a b:ℝ),a ≤ b→∀ (F:ℝ→R3→ℂ) (v:ℝ→R3→ℂ),Measurable (uncurry F) →(∀ s ∉ Icc a b,F s=0) →(∀ s,MemLp (F s) 2 volume) →Integrable (fun s=>‖q4 (F s)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →Measurable (uncurry v) →
   (∀ t ∈ Icc a b,((q0 t (∫ s in Icc t b,q0 (-s) (q4 (F s))):qa):R3→ℂ) =ᵐ[volume] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
 obtain ⟨C_R,hCR,hRet⟩:=wk
 refine ⟨C_R,hCR,fun a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩
 let F':ℝ→R3→ℂ:=fun s x=>starRingEnd ℂ (F (-s) x)
 let v':ℝ→R3→ℂ:=fun t x=>starRingEnd ℂ (v (-t) x)
 have hF'm:Measurable (uncurry F') :=
  cCC.measurable.comp (hFm.comp (mFst.neg.prodMk mSnd))
 have hv'm:Measurable (uncurry v') :=
  cCC.measurable.comp (hvm.comp (mFst.neg.prodMk mSnd))
 have hF'supp:∀ s ∉ Icc (-b) (-a),F' s=0:=fun s hs=>by
  have hns:-s ∉ Icc a b:=fun h=>hs ⟨by linarith [h.2],by linarith [h.1]⟩
  ext x;dsimp only [F'];rw [hFsupp (-s) hns];simp
 have hF'2:∀ s,MemLp (F' s) 2 volume:=fun s =>
  (hF2 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hF2 (-s)).aestronglyMeasurable)
   (oF fun x=>by simp [F'])
 have hF'_toL2:∀ s,q4 (F' s)=w8 (q4 (F (-s))):=fun s=>(vm (hF2 (-s))).symm
 have hF'L1:Integrable (fun s=>‖q4 (F' s)‖) volume:=by
  have heq:(fun s=>‖q4 (F' s)‖)=fun s=>‖q4 (F (-s))‖:=by ext s;rw [hF'_toL2,wR]
  rw [heq];exact hFL1.comp_neg
 have hF'65:∀ s,Integrable (fun x:R3=>‖F' s x‖^(6 / 5:ℝ)) volume:=fun s =>
  (hF65 (-s)).congr (oF fun x=>by dsimp only [F'];rw [nCj])
 have hF'65_L2:Integrable (fun s=>(∫ x:R3,‖F' s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume:=by
  have heq:(fun s=>(∫ x:R3,‖F' s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) = fun s=>(∫ x:R3,‖F (-s) x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
   ext s;congr 1;exact iCA (oF fun x=>by dsimp only [F'];rw [nCj])
  rw [heq];exact hF65_L2.comp_neg
 have hF_int:Integrable (fun s=>q4 (F s)) volume :=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF fun _=>le_rfl)
 have hv'ae:∀ t ∈ Icc (-b) (-a),((q0 t (∫ s in Icc (-b) t,q0 (-s) (q4 (F' s))):qa):R3→ℂ) =ᵐ[volume] v' t:=fun t ht=>by
  have hnt:-t ∈ Icc a b:=⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hEq:q0 t (∫ s in Icc (-b) t,q0 (-s) (q4 (F' s))) =
    w8 (q0 (-t) (∫ τ in Icc (-t) b,q0 (-τ) (q4 (F τ)))):=by
   rw [wD,neg_neg]
   congr 1
   have hUF_int:IntegrableOn (fun τ=>q0 (-τ) (q4 (F τ))) (Icc (-t) b) volume :=
    qb hF_int.integrableOn
   rw [← w8.integral_comp_comm hUF_int,← iInd mIcc,← iInd mIcc,← integral_neg_eq_self _ volume]
   refine iCA (oF fun s=>?_)
   dsimp only
   have hmem:(-s ∈ Icc (-b) t)↔(s ∈ Icc (-t) b):=by
    simp only [mem_Icc];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
   by_cases hs:s ∈ Icc (-t) b
   ·rw [iM (hmem.mpr hs),iM hs,neg_neg,hF'_toL2,neg_neg,wD,neg_neg]
   ·rw [iNM (fun h=>hs (hmem.mp h)),iNM hs]
  rw [hEq]
  filter_upwards [qT _,hvae (-t) hnt] with x h1 h2
  rw [h1,h2]
 have hret:=hRet (-b) (-a) (by linarith only [hab]) F' v' hF'm hF'supp hF'2 hF'L1 hF'65 hF'65_L2 hv'm hv'ae
 have hLHS:∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) =
   ∫⁻ t in Icc (-b) (-a),(∫⁻ x:R3,oR (‖v' t x‖^6))^(1 / 3:ℝ):=by
  rw [← lInd mIcc,← lInd mIcc,← (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  refine lC fun t=>?_
  have hmem:(-t ∈ Icc a b)↔(t ∈ Icc (-b) (-a)):=by
   simp only [mem_Icc];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases ht:t ∈ Icc (-b) (-a)
  ·rw [iM (hmem.mpr ht),iM ht]
   congr 1;refine lC fun x=>by dsimp only [v'];rw [nCj]
  ·rw [iNM (fun h=>ht (hmem.mp h)),iNM ht]
 have hRHS:∫ s in Icc (-b) (-a),(∫ x:R3,‖F' s x‖^(6 / 5:ℝ))^(5 / 3:ℝ) =
   ∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
  rw [← iInd mIcc,← iInd mIcc,← integral_neg_eq_self _ volume]
  refine iCA (oF fun s=>?_)
  dsimp only
  have hmem:(-s ∈ Icc (-b) (-a))↔(s ∈ Icc a b):=by
   simp only [mem_Icc];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases hs:s ∈ Icc a b
  ·rw [iM (hmem.mpr hs),iM hs]
   congr 1;exact iCA (oF fun x=>by dsimp only [F'];rw [neg_neg,nCj])
  ·rw [iNM (fun h=>hs (hmem.mp h)),iNM hs]
 rw [hLHS,← hRHS];exact hret
end EndpointStrichartz
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open Metric
section WeakDuhamel
open MeasureTheory Filter Set Real Complex EuclideanGeometry FourierTransform Laplacian
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)
open scoped RealInnerProductSpace InnerProductSpace
def q3 (ψ:SchwartzMap R3 ℂ) (τ:ℝ) (x:R3):ℂ :=
 ∫ ξ,fourierChar ⟪ξ,x⟫_ℝ • (q2 τ ξ*((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ)
def q5 (ψ:SchwartzMap R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ :=
 ∫ ξ,fourierChar ⟪ξ,x⟫_ℝ •
  (((2*π*ξ j:ℝ):ℂ)*Complex.I*q2 τ ξ*((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ)
def qp (ψ:SchwartzMap R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ :=
 ∫ ξ,fourierChar ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ)
def qj (ψ:SchwartzMap R3 ℂ) (τ:ℝ) (x:R3):ℂ :=
 ∫ ξ,fourierChar ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I*q2 τ ξ*((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ)
lemma zp (ψ:SchwartzMap R3 ℂ) (τ:ℝ) :
  ContDiff ℝ 2 (q3 ψ τ):=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have h1:=VectorFourier.contDiff_fourierIntegral (V:=R3) (W:=R3) (E:=ℂ) (N:=2) (μ:=volume) (-innerSL ℝ) (f:=fun ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) (fun n _=>by
   have hdom:Integrable (fun ξ:R3=>‖ξ‖^n*‖(Fψ:R3→ℂ) ξ‖) volume :=
    Fψ.integrable_pow_mul volume n
   refine hdom.congr (oF fun ξ=>?_)
   dsimp only
   rw [nM,qf,one_mul])
 have heq:VectorFourier.fourierIntegral fourierChar volume (-innerSL ℝ).toLinearMap₁₂ (fun ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ)=q3 ψ τ:=by
  ext x
  unfold VectorFourier.fourierIntegral q3
  refine iCA (oF fun ξ=>?_)
  simp [Fψ]
 rwa [heq] at h1
lemma qH (ψ:SchwartzMap R3 ℂ) (τ:ℝ) :
  (q0 τ (ψ.toLp 2 volume):R3→ℂ) =ᵐ[volume] q3 ψ τ:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have h1:q0 τ (ψ.toLp 2 volume) = (FT).symm (qc τ (Fψ.toLp 2 volume)):=by
  show (FT).symm (qc τ (FT (ψ.toLp 2 volume)))=_
  congr 2
  exact SchwartzMap.toLp_fourier_eq ψ
 have hg1:Integrable (fun ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) volume:=by
  refine Fψ.integrable.norm.mono' ((qu τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul])
 have hg2:MemLp (fun ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) 2 volume:=by
  refine (Fψ.memLp 2 volume).mono ((qu τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF fun ξ=>by rw [nM,qf,one_mul])
 have heq_lp:qc τ (Fψ.toLp 2 volume) =
   hg2.toLp (fun ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
  apply Lp.ext
  filter_upwards [qk τ (Fψ.toLp 2 volume),SchwartzMap.coeFn_toLp Fψ 2 volume,hg2.coeFn_toLp] with ξ ha hb hc
  rw [ha,hb,hc]
 rw [h1,heq_lp]
 refine (qo hg1 hg2).trans (oF fun x=>?_)
 exact Real.fourierInv_eq _ _
lemma qD (ψ:SchwartzMap R3 ℂ) :
  Continuous (uncurry (q3 ψ)):=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 refine continuous_of_dominated (bound:=fun ξ=>‖(Fψ:R3→ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
 ·intro ⟨τ,x⟩
  exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((qe τ).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF fun ξ=>by
   simp [Fψ,Circle.smul_def,qd,qf]
 ·refine oF fun ξ=>?_
  have hc_mult:Continuous (fun τ:ℝ=>q2 τ ξ):=by
   unfold q2
   exact cCE.comp ((continuous_ofReal.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (continuous_fourierChar.comp (cC.inner cSnd)).smul ((hc_mult.comp cFst).mul cC)
lemma wq (ψ:SchwartzMap R3 ℂ) (j:Fin 3) :
  Continuous (uncurry (q5 ψ j)):=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hdom:Integrable (fun ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2*π)
 refine continuous_of_dominated (bound:=fun ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (fun ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*Complex.I)) :=
   (continuous_ofReal.comp (cC.mul (PiLp.continuous_apply 2 _ j))).mul cC
  exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF fun ξ=>by
   simp only [cSmd,nM,qd,Complex.norm_I,qf,one_mul,mul_one,norm_real,norm_eq_abs,pow_one]
   rw [abs_of_pos two_pos,abs_of_pos pi_pos]
   have hle:|ξ j| ≤ ‖ξ‖:=by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
   calc 2*π*|ξ j| * ‖((𝓕 ψ:SchwartzMap R3 ℂ):R3→ℂ) ξ‖
     = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by dsimp only [Fψ];ring
    _ ≤ (2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖) :=
      mL (mR hle (nN _)) (by positivity)
 ·refine oF fun ξ=>?_
  have hc_mult:Continuous (fun τ:ℝ=>q2 τ ξ):=by
   unfold q2
   exact cCE.comp ((continuous_ofReal.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (continuous_fourierChar.comp (cC.inner cSnd)).smul (((cC.mul (hc_mult.comp cFst))).mul cC)
lemma wp (ψ:SchwartzMap R3 ℂ) :
  Continuous (uncurry (qj ψ)):=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hdom:Integrable (fun ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2)
 refine continuous_of_dominated (bound:=fun ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (fun ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I)) :=
   (continuous_ofReal.comp ((cC.mul (cN.pow 2)).neg)).mul cC
  exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF fun ξ=>by
   simp only [cSmd,nM,qd,Complex.norm_I,qf,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg]
   rw [abs_of_nonneg (by positivity),mul_assoc]
 ·refine oF fun ξ=>?_
  have hc_mult:Continuous (fun τ:ℝ=>q2 τ ξ):=by
   unfold q2
   exact cCE.comp ((continuous_ofReal.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (continuous_fourierChar.comp (cC.inner cSnd)).smul (((cC.mul (hc_mult.comp cFst))).mul cC)
lemma z4 (ψ:SchwartzMap R3 ℂ) (τ:ℝ) (x:R3) :
  HasDerivAt (fun s=>q3 ψ s x) (qj ψ τ x) τ:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hdom:Integrable (fun ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2)
 have hres:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) Filter.univ_mem (F:=fun s ξ=>fourierChar ⟪ξ,x⟫_ℝ • (q2 s ξ*(Fψ:R3→ℂ) ξ)) (F':=fun s ξ=>fourierChar ⟪ξ,x⟫_ℝ • (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I*q2 s ξ*(Fψ:R3→ℂ) ξ)) (bound:=fun ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) (oF fun s =>
   ((continuous_fourierChar.comp (cId.inner cC)).smul
    ((qe s).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (cId.inner cC)).smul
    ((qe τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF fun ξ=>by simp [Circle.smul_def,qd,qf]))
  (by
   have hcξ:Continuous (fun ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I)) :=
    (continuous_ofReal.comp ((cC.mul (cN.pow 2)).neg)).mul cC
   exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF fun ξ s _=>by
   simp only [cSmd,nM,qd,Complex.norm_I,qf,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg]
   rw [abs_of_nonneg (by positivity),mul_assoc])
  hdom
  (oF fun ξ s _=>by
   have harg:HasDerivAt (fun r:ℝ=>((-(4*π^2*r*‖ξ‖^2):ℝ):ℂ)*Complex.I) (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I) s:=by
    have h1:HasDerivAt (fun r:ℝ=>-(4*π^2*r*‖ξ‖^2)) (-(4*π^2*‖ξ‖^2)) s:=by
     have h0:HasDerivAt (fun r:ℝ=>-(4*π^2*‖ξ‖^2)*r) (-(4*π^2*‖ξ‖^2)) s:=by
      simpa using (hasDerivAt_id s).const_mul (-(4*π^2*‖ξ‖^2))
     have heq:(fun r:ℝ=>-(4*π^2*r*‖ξ‖^2))=fun r=>-(4*π^2*‖ξ‖^2)*r:=by
      ext r;ring
     rwa [heq]
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
    exact h2
   have hexp:HasDerivAt (fun r:ℝ=>q2 r ξ) (q2 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I)) s :=
    harg.cexp
   have h2:=(hexp.mul_const ((Fψ:R3→ℂ) ξ)).const_mul (fourierChar ⟪ξ,x⟫_ℝ:ℂ)
   have hfun_eq:(fun r:ℝ=>(fourierChar ⟪ξ,x⟫_ℝ:ℂ)*(q2 r ξ*(Fψ:R3→ℂ) ξ)) = (fun r:ℝ=>fourierChar ⟪ξ,x⟫_ℝ • (q2 r ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp [Circle.smul_def]
   have hval_eq:(fourierChar ⟪ξ,x⟫_ℝ:ℂ) *(q2 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I)*(Fψ:R3→ℂ) ξ) =
     fourierChar ⟪ξ,x⟫_ℝ •
      (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I*q2 s ξ*(Fψ:R3→ℂ) ξ):=by
    simp only [cSmd];ring
   rw [← hfun_eq,← hval_eq]
   exact h2)
 exact hres.2
set_option maxHeartbeats 600000 in
lemma w7 (ψ:SchwartzMap R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3) :
  HasDerivAt (fun s:ℝ=>q3 ψ τ (x+s • single j (1:ℝ)))
   (q5 ψ j τ x) 0:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hdom:Integrable (fun ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2*π)
 have hres:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=fun s ξ=>fourierChar ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (q2 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=fun s ξ=>fourierChar ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*Complex.I*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=fun ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) (oF fun s =>
   ((continuous_fourierChar.comp (cId.inner cC)).smul
    ((qe τ).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (cId.inner cC)).smul
    ((qe τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF fun ξ=>by simp [Circle.smul_def,qd,qf]))
  (by
   have hcξ:Continuous (fun ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*Complex.I)) :=
    (continuous_ofReal.comp (cC.mul (PiLp.continuous_apply 2 _ j))).mul cC
   exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF fun ξ s _=>by
   simp only [cSmd,nM,qd,Complex.norm_I,qf,one_mul,mul_one,norm_real,norm_eq_abs,pow_one]
   rw [abs_of_pos two_pos,abs_of_pos pi_pos]
   have hle:|ξ j| ≤ ‖ξ‖:=by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
   calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
     = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
    _ ≤ (2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖) :=
      mL (mR hle (nN _)) (by positivity))
  hdom
  (oF fun ξ s _=>by
   have hinner:∀ r:ℝ,⟪ξ,x+r • single j (1:ℝ)⟫_ℝ=⟪ξ,x⟫_ℝ+r*ξ j:=fun r=>by
    rw [inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have hchar_eq:∀ r:ℝ,(fourierChar ⟪ξ,x+r • single j (1:ℝ)⟫_ℝ:ℂ) =
     Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)):=fun r=>by
    rw [fCa,hinner r];congr 1;push_cast;ring
   have harg:HasDerivAt (fun r:ℝ=>2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) (((2*π*ξ j:ℝ):ℂ)*Complex.I) s:=by
    have h1:HasDerivAt (fun r:ℝ=>⟪ξ,x⟫_ℝ+r*ξ j) (ξ j) s:=by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ,x⟫_ℝ
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2*π*Complex.I)
    have hvd:(2*↑π*Complex.I)*(Complex.ofRealCLM (ξ j)) = (((2*π*ξ j:ℝ):ℂ)*Complex.I):=by
     rw [Complex.ofRealCLM_apply];push_cast;ring
    rwa [hvd] at h2
   have hexp:=harg.cexp.mul_const (q2 τ ξ*(Fψ:R3→ℂ) ξ)
   have hfun_eq:(fun r:ℝ=>Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *(q2 τ ξ*(Fψ:R3→ℂ) ξ)) = (fun r:ℝ=>fourierChar ⟪ξ,x+r • single j 1⟫_ℝ • (q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only [cSmd,hchar_eq r]
   have hval_eq:Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*Complex.I)*(q2 τ ξ*(Fψ:R3→ℂ) ξ) =
     fourierChar ⟪ξ,x+s • single j 1⟫_ℝ •
      (((2*π*ξ j:ℝ):ℂ)*Complex.I*q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only [cSmd,hchar_eq s];ring
   rw [← hfun_eq,← hval_eq];exact hexp)
 have h2:=hres.2
 simp only [zero_smul,add_zero] at h2
 exact h2
lemma wG (ψ:SchwartzMap R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3) :
  HasDerivAt (fun s:ℝ=>q5 ψ j τ (x+s • single j (1:ℝ)))
   (qp ψ j τ x) 0:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hdom:Integrable (fun ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2)
 have hres:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=fun s ξ=>fourierChar ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*Complex.I*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=fun s ξ=>fourierChar ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=fun ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖))
  (oF fun s=>by
   have hcξ:Continuous (fun ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*Complex.I)) :=
    (continuous_ofReal.comp (cC.mul (PiLp.continuous_apply 2 _ j))).mul cC
   exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (by
   have hdom1:Integrable (fun ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2*π)
   have hcξ:Continuous (fun ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*Complex.I)) :=
    (continuous_ofReal.comp (cC.mul (PiLp.continuous_apply 2 _ j))).mul cC
   refine hdom1.mono' ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable (oF fun ξ=>by
     simp only [cSmd,nM,qd,Complex.norm_I,qf,one_mul,mul_one,norm_real,norm_eq_abs,pow_one]
     rw [abs_of_pos two_pos,abs_of_pos pi_pos]
     have hle:|ξ j| ≤ ‖ξ‖:=by
      simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
     calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
       = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
      _ ≤ (2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖) :=
        mL (mR hle (nN _)) (by positivity)))
  (by
   have hcξ:Continuous (fun ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) :=
    continuous_ofReal.comp ((cC.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
   exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF fun ξ s _=>by
   simp only [cSmd,nM,qd,qf,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg]
   rw [abs_of_nonneg (by positivity),mul_assoc]
   have hle:(ξ j)^2 ≤ ‖ξ‖^2:=by
    have h1:|ξ j| ≤ ‖ξ‖:=by simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
    nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
   exact mL (mR hle (nN _)) (by positivity))
  hdom
  (oF fun ξ s _=>by
   have hinner:∀ r:ℝ,⟪ξ,x+r • single j (1:ℝ)⟫_ℝ=⟪ξ,x⟫_ℝ+r*ξ j:=fun r=>by
    rw [inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have hchar_eq:∀ r:ℝ,(fourierChar ⟪ξ,x+r • single j (1:ℝ)⟫_ℝ:ℂ) =
     Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)):=fun r=>by
    rw [fCa,hinner r];congr 1;push_cast;ring
   have harg:HasDerivAt (fun r:ℝ=>2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) (((2*π*ξ j:ℝ):ℂ)*Complex.I) s:=by
    have h1:HasDerivAt (fun r:ℝ=>⟪ξ,x⟫_ℝ+r*ξ j) (ξ j) s:=by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ,x⟫_ℝ
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2*π*Complex.I)
    have hvd:(2*↑π*Complex.I)*(Complex.ofRealCLM (ξ j)) = (((2*π*ξ j:ℝ):ℂ)*Complex.I):=by
     rw [Complex.ofRealCLM_apply];push_cast;ring
    rwa [hvd] at h2
   have hexp:=harg.cexp.mul_const ((((2*π*ξ j:ℝ):ℂ)*Complex.I)*q2 τ ξ*(Fψ:R3→ℂ) ξ)
   have hfun_eq:(fun r:ℝ=>Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *((((2*π*ξ j:ℝ):ℂ)*Complex.I)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) = (fun r:ℝ=>fourierChar ⟪ξ,x+r • single j 1⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*Complex.I*q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only [cSmd,hchar_eq r]
   have hval_eq:Complex.exp (2*π*Complex.I*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*Complex.I) *((((2*π*ξ j:ℝ):ℂ)*Complex.I)*q2 τ ξ*(Fψ:R3→ℂ) ξ) =
     fourierChar ⟪ξ,x+s • single j 1⟫_ℝ •
      (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only [cSmd,hchar_eq s]
    have hI2:Complex.I*Complex.I=-1:=Complex.I_mul_I
    push_cast
    calc Complex.exp (2*π*Complex.I*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (2*↑π*↑(ξ j)*Complex.I)*(2*↑π*↑(ξ j)*Complex.I*q2 τ ξ*Fψ ξ)
      = Complex.exp (2*π*Complex.I*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (4*↑π^2*↑(ξ j)^2*(Complex.I*Complex.I)*q2 τ ξ*Fψ ξ):=by ring
     _=Complex.exp (2*π*Complex.I*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (-(4*↑π^2*↑(ξ j)^2)*q2 τ ξ*Fψ ξ):=by rw [hI2];ring
   rw [← hfun_eq,← hval_eq];exact hexp)
 have h2:=hres.2
 simp only [zero_smul,add_zero] at h2
 exact h2
lemma wJ (ψ:SchwartzMap R3 ℂ) (τ:ℝ) (x:R3) :
  qj ψ τ x=Complex.I*∑ j:Fin 3,qp ψ j τ x:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 have hint_j:∀ j:Fin 3,Integrable (fun ξ:R3 =>
   fourierChar ⟪ξ,x⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) volume:=by
  intro j
  have hdom:Integrable (fun ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2)
  have hcξ:Continuous (fun ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) :=
   continuous_ofReal.comp ((cC.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
  refine hdom.mono' ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe τ)).mul Fψ.continuous)).aestronglyMeasurable (oF fun ξ=>by
    simp only [cSmd,nM,qd,qf,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg]
    rw [abs_of_nonneg (by positivity),mul_assoc]
    have hle:(ξ j)^2 ≤ ‖ξ‖^2:=by
     have h1:|ξ j| ≤ ‖ξ‖:=by simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
     nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
    exact mL (mR hle (nN _)) (by positivity))
 unfold qj qp
 rw [← integral_finsetSum _ fun j _=>hint_j j,← iCM]
 refine iCA (oF fun ξ=>?_)
 have hnorm_sq:∑ j:Fin 3,(ξ j)^2=‖ξ‖^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [norm_eq_abs,sq_abs]
 simp only [cSmd,Finset.mul_sum]
 have hsum_c:(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) = (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)):=by
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← hnorm_sq,Finset.sum_neg_distrib,← Finset.mul_sum]
 calc (fourierChar ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*Complex.I*q2 τ ξ*(Fψ:R3→ℂ) ξ)
   = Complex.I*((fourierChar ⟪ξ,x⟫_ℝ:ℂ)*(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) *
     q2 τ ξ*(Fψ:R3→ℂ) ξ):=by rw [hsum_c];ring
  _=∑ j:Fin 3,Complex.I*((fourierChar ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*(ξ j)^2):ℝ):ℂ) *
     q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>by ring
lemma wa (ψ:SchwartzMap R3 ℂ) (τ:ℝ) :
  Integrable (fun x:R3=>‖q3 ψ τ x‖^2) volume ∧
  ∫ x:R3,‖q3 ψ τ x‖^2=‖ψ.toLp 2 volume‖^2:=by
 have hae:=qH ψ τ
 have hmem:MemLp (q3 ψ τ) 2 volume:=(Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq,?_⟩
 have h1:∫⁻ x,oR (‖q3 ψ τ x‖^2) =
   ∫⁻ x,oR (‖(ψ.toLp 2 volume:R3→ℂ) x‖^2):=by
  have h2:=zw τ (Lp.memLp (ψ.toLp 2 volume))
  rw [wh τ (Lp.memLp _),Lp.toLp_coeFn] at h2
  rw [← h2]
  refine lCA ?_
  filter_upwards [hae] with x hx;rw [hx]
 have h2:∫⁻ x,oR (‖(ψ.toLp 2 volume:R3→ℂ) x‖^2) = oR (‖ψ.toLp 2 volume‖^2):=by
  have hlp:eLpNorm (ψ.toLp 2 volume:R3→ℂ) 2 volume = (∫⁻ x,oR (‖(ψ.toLp 2 volume:R3→ℂ) x‖^2))^(1 / 2:ℝ):=by
   rw [eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1;refine lC fun x=>?_
   rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
  rw [Lp.norm_def,oRpw toReal_nonneg,oRt (Lp.eLpNorm_ne_top _),hlp,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
 rw [h2,← oFi hmem.norm.integrable_sq
  (oF fun _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN fun _=>sN _) (sN _)).mp h1
lemma zg (ψ:SchwartzMap R3 ℂ) (j:Fin 3) :
  ∃ M:ℝ,0 ≤ M∧∀ τ:ℝ,Integrable (fun x:R3=>‖q5 ψ j τ x‖^2) volume ∧∫ x:R3,‖q5 ψ j τ x‖^2=M:=by
 let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
 let g0:R3→ℂ:=fun ξ=>(((2*π*ξ j:ℝ):ℂ)*Complex.I)*(Fψ:R3→ℂ) ξ
 have hg0_cont:Continuous g0 :=
  ((continuous_ofReal.comp (cC.mul (PiLp.continuous_apply 2 _ j))).mul cC).mul Fψ.continuous
 have hg0_L1:Integrable g0 volume:=by
  have hdom:Integrable (fun ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 1).const_mul (2*π)
  refine hdom.mono' hg0_cont.aestronglyMeasurable (oF fun ξ=>?_)
  dsimp only [g0]
  simp only [nM,Complex.norm_I,mul_one,norm_real,norm_eq_abs,pow_one]
  rw [abs_of_pos two_pos,abs_of_pos pi_pos]
  have hle:|ξ j| ≤ ‖ξ‖:=by simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
  calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
    = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
   _ ≤ (2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖) :=
     mL (mR hle (nN _)) (by positivity)
 have hg0_L2:MemLp g0 2 volume:=by
  rw [memLp_two_iff_integrable_sq_norm hg0_cont.aestronglyMeasurable]
  obtain ⟨C,hC⟩:=Fψ.decay' 0 0
  set B:=max C 0
  have hdom:Integrable (fun ξ:R3=>(4*π^2*B)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2*B)
  refine hdom.mono' (hg0_cont.norm.pow 2).aestronglyMeasurable (oF fun ξ=>?_)
  rw [norm_of_nonneg (sN _)]
  dsimp only [g0]
  simp only [nM,Complex.norm_I,mul_one,norm_real,norm_eq_abs,mul_pow]
  rw [abs_of_pos two_pos,abs_of_pos pi_pos,sq_abs]
  have hB:‖(Fψ:R3→ℂ) ξ‖ ≤ B:=by
   have hx:=hC ξ;simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hx
   exact hx.trans (le_max_left _ _)
  have hle:(ξ j)^2 ≤ ‖ξ‖^2:=by
   have h1:|ξ j| ≤ ‖ξ‖:=by simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
   nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
  have hle2:(ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2 ≤ B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by
   calc (ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2
     = (ξ j)^2*‖(Fψ:R3→ℂ) ξ‖*‖(Fψ:R3→ℂ) ξ‖:=by ring
    _ ≤ ‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖*B :=
      mul_le_mul (mR hle (nN _)) hB (nN _) (by positivity)
    _=B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by ring
  calc 2^2*π^2*(ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2
    = 4*π^2*((ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2):=by ring
   _ ≤ 4*π^2*(B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) :=
     mL hle2 (by positivity)
   _=4*π^2*B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by ring
 refine ⟨‖hg0_L2.toLp g0‖^2,sN _,fun τ=>?_⟩
 let gτ:R3→ℂ:=fun ξ=>q2 τ ξ*g0 ξ
 have hgτ_L1:Integrable gτ volume :=
  hg0_L1.norm.mono' ((qu τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (oF fun ξ=>by dsimp only [gτ];rw [nM,qf,one_mul])
 have hgτ_L2:MemLp gτ 2 volume :=
  hg0_L2.mono ((qu τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (oF fun ξ=>by dsimp only [gτ];rw [nM,qf,one_mul])
 have hae:(((FT).symm (hgτ_L2.toLp gτ):qa):R3→ℂ) =ᵐ[volume]
   q5 ψ j τ:=by
  refine (qo hgτ_L1 hgτ_L2).trans (oF fun x=>?_)
  rw [Real.fourierInv_eq]
  unfold q5
  refine iCA (oF fun ξ=>?_)
  dsimp only [gτ,g0]
  congr 1;ring
 have hmem:MemLp (q5 ψ j τ) 2 volume:=(Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq,?_⟩
 have hnorm_eq:‖(FT).symm (hgτ_L2.toLp gτ)‖=‖hg0_L2.toLp g0‖:=by
  rw [(FT).symm.norm_map]
  have hmult:hgτ_L2.toLp gτ=qc τ (hg0_L2.toLp g0):=by
   apply Lp.ext
   filter_upwards [hgτ_L2.coeFn_toLp,qk τ (hg0_L2.toLp g0),hg0_L2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1,h2,h3]
  rw [hmult,(qc τ).norm_map]
 have h1:∫⁻ x,oR (‖q5 ψ j τ x‖^2) = oR (‖hg0_L2.toLp g0‖^2):=by
  rw [← hnorm_eq]
  have hcongr:∫⁻ x,oR (‖q5 ψ j τ x‖^2) =
    ∫⁻ x,oR (‖(((FT).symm (hgτ_L2.toLp gτ):qa):R3→ℂ) x‖^2):=by
   refine lCA ?_
   filter_upwards [hae] with x hx;rw [hx]
  rw [hcongr]
  have hlp:eLpNorm (((FT).symm (hgτ_L2.toLp gτ):qa):R3→ℂ) 2 volume = (∫⁻ x,oR (‖(((FT).symm (hgτ_L2.toLp gτ):qa):R3→ℂ) x‖^2))^(1 / 2:ℝ):=by
   rw [eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1;refine lC fun x=>?_
   rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
  rw [Lp.norm_def,oRpw toReal_nonneg,oRt (Lp.eLpNorm_ne_top _),hlp,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
 rw [← oFi hmem.norm.integrable_sq
  (oF fun _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN fun _=>sN _) (sN _)).mp h1
lemma wC {u:R3→ℂ} (hu:ContDiff ℝ 2 u) (x:R3) :
  Δ u x=∑ j:Fin 3,deriv (fun s:ℝ=>deriv (fun r:ℝ=>u ((x+s • single j 1) +r • single j 1)) 0) 0:=by
 have hlap:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)) x
 rw [hlap]
 refine Finset.sum_congr rfl fun j _=>?_
 rw [EuclideanSpace.basisFun_apply]
 set v:R3:=single j 1
 rw [iteratedFDeriv_two_apply]
 have h1:∀ y:R3,deriv (fun r:ℝ=>u (y+r • v)) 0=fderiv ℝ u y v:=fun y=>by
  have hline:HasDerivAt (fun r:ℝ=>y+r • v) v 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt u (fderiv ℝ u y) (y+(0:ℝ) • v):=by
   rw [zero_smul,add_zero]
   exact (hu.differentiable (by norm_num) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 simp_rw [h1]
 have hfd_u:ContDiff ℝ 1 (fderiv ℝ u):=hu.fderiv_right (m:=1) (by norm_num)
 have hline:HasDerivAt (fun s:ℝ=>x+s • v) v 0:=by
  simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
 have hfd2:HasFDerivAt (fun y:R3=>fderiv ℝ u y v) ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x+(0:ℝ) • v):=by
  rw [zero_smul,add_zero]
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x (hfd_u.differentiable (by simp) x).hasFDerivAt
 have hcomp:HasDerivAt (fun s:ℝ=>fderiv ℝ u (x+s • v) v) (fderiv ℝ (fderiv ℝ u) x v v) 0:=by
  simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
 exact hcomp.deriv.symm
lemma qi {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f:R3→F} (hf:HasCompactSupport f) (v:R3) :
  HasCompactSupport (fun x=>fderiv ℝ f x v) :=
 (hf.fderiv ℝ).comp_left (g:=fun L:R3 →L[ℝ] F=>L v) rfl
lemma qh {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f:R3→F} (hf:ContDiff ℝ 2 f) (v:R3) :
  ContDiff ℝ 1 (fun x=>fderiv ℝ f x v) :=
 (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
lemma va {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HasCompactSupport g)
  (hu:ContDiff ℝ 2 u) (j:Fin 3) (x₀:R3) :
  ∫ t:ℝ,g (x₀+t • single j (1:ℝ)) *fderiv ℝ (fun y=>fderiv ℝ u y (single j (1:ℝ)))
     (x₀+t • single j (1:ℝ)) (single j (1:ℝ)) =
  ∫ t:ℝ,fderiv ℝ (fun y=>fderiv ℝ g y (single j (1:ℝ)))
     (x₀+t • single j (1:ℝ)) (single j (1:ℝ)) *
    u (x₀+t • single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ)
 let dg:R3→ℂ:=fun y=>fderiv ℝ g y v
 let d2g:R3→ℂ:=fun y=>fderiv ℝ dg y v
 let du:R3→ℂ:=fun y=>fderiv ℝ u y v
 let d2u:R3→ℂ:=fun y=>fderiv ℝ du y v
 have hdg_cd:ContDiff ℝ 1 dg:=qh hg v
 have hdu_cd:ContDiff ℝ 1 du:=qh hu v
 have hdg_cont:Continuous dg:=hdg_cd.continuous
 have hd2g_cont:Continuous d2g:=(hdg_cd.continuous_fderiv (by simp)).clm_apply cC
 have hdu_cont:Continuous du:=hdu_cd.continuous
 have hd2u_cont:Continuous d2u:=(hdu_cd.continuous_fderiv (by simp)).clm_apply cC
 have hdg_supp:HasCompactSupport dg:=qi hg_supp v
 have hd2g_supp:HasCompactSupport d2g:=qi hdg_supp v
 let a:ℝ→ℂ:=fun t=>g (x₀+t • v)
 let a':ℝ→ℂ:=fun t=>dg (x₀+t • v)
 let a'':ℝ→ℂ:=fun t=>d2g (x₀+t • v)
 let b:ℝ→ℂ:=fun t=>u (x₀+t • v)
 let b':ℝ→ℂ:=fun t=>du (x₀+t • v)
 let b'':ℝ→ℂ:=fun t=>d2u (x₀+t • v)
 have hline_at:∀ t:ℝ,HasDerivAt (fun s:ℝ=>x₀+s • v) v t:=fun t=>by
  simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
 have ha_der:∀ t,HasDerivAt a (a' t) t:=fun t =>
  (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have ha'_der:∀ t,HasDerivAt a' (a'' t) t:=fun t =>
  (hdg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb_der:∀ t,HasDerivAt b (b' t) t:=fun t =>
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb'_der:∀ t,HasDerivAt b' (b'' t) t:=fun t =>
  (hdu_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hsupp_slice:∀ {φ:R3→ℂ},HasCompactSupport φ→HasCompactSupport (fun t:ℝ=>φ (x₀+t • v)):=by
  intro φ hφ
  obtain ⟨R,hR⟩:=hφ.isBounded.subset_closedBall (0:R3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(max R 0+‖x₀‖)) (b:=max R 0+‖x₀‖)) ?_
  intro t ht
  have hmem:x₀+t • v ∈ tsupport φ:=subset_tsupport φ ht
  have hleR:‖x₀+t • v‖ ≤ R:=by simpa [mem_closedBall,dZR] using hR hmem
  have habs:|t| ≤ ‖x₀+t • v‖+‖x₀‖:=by
   have h1:|t|=‖t • v‖:=by
    rw [norm_smul,norm_eq_abs,PiLp.norm_single,norm_one,mul_one]
   calc |t|=‖t • v‖:=h1
    _=‖(x₀+t • v) - x₀‖:=by congr 1;abel
    _ ≤ ‖x₀+t • v‖+‖x₀‖:=nS (x₀+t • v) x₀
  exact abs_le.mp (by linarith [le_max_left R 0])
 have hcont_line:Continuous (fun t:ℝ=>x₀+t • v):=cC.add (cId.smul cC)
 have ha_supp:HasCompactSupport a:=hsupp_slice hg_supp
 have ha'_supp:HasCompactSupport a':=hsupp_slice hdg_supp
 have ha''_supp:HasCompactSupport a'':=hsupp_slice hd2g_supp
 have step1:∫ t:ℝ,a t*b'' t=- ∫ t:ℝ,a' t*b' t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _=>ha_der t) (fun t _=>hb'_der t)
   (((hg.continuous.comp hcont_line).mul (hd2u_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hg.continuous.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
 have step2:∫ t:ℝ,a' t*b' t=- ∫ t:ℝ,a'' t*b t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _=>ha'_der t) (fun t _=>hb_der t)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hd2g_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha''_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
 rw [step1,step2,neg_neg]
lemma zL {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HasCompactSupport g)
  (hu:ContDiff ℝ 2 u) (j:Fin 3) :
  ∫ x:R3,g x *deriv (fun s:ℝ=>deriv (fun r:ℝ=>u ((x+s • single j 1) +r • single j 1)) 0) 0 =
  ∫ x:R3,deriv (fun s:ℝ=>deriv (fun r:ℝ=>g ((x+s • single j 1) +r • single j 1)) 0) 0*u x:=by
 set v:R3:=single j (1:ℝ)
 have hd1:∀ (f:R3→ℂ),ContDiff ℝ 1 f→∀ y:R3,deriv (fun r:ℝ=>f (y+r • v)) 0=fderiv ℝ f y v:=fun f hf y=>by
  have hline:HasDerivAt (fun r:ℝ=>y+r • v) v 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt f (fderiv ℝ f y) (y+(0:ℝ) • v):=by
   rw [zero_smul,add_zero];exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 have hd2:∀ (f:R3→ℂ),ContDiff ℝ 2 f→∀ y:R3,deriv (fun s:ℝ=>deriv (fun r:ℝ=>f ((y+s • v)+r • v)) 0) 0 =
    fderiv ℝ (fun z=>fderiv ℝ f z v) y v:=fun f hf y=>by
  simp_rw [hd1 f (hf.of_le (by norm_num))]
  exact hd1 (fun z=>fderiv ℝ f z v) (qh hf v) y
 simp_rw [hd2 u hu,hd2 g hg]
 have hdg_cd:ContDiff ℝ 1 (fun y=>fderiv ℝ g y v):=qh hg v
 have hdu_cd:ContDiff ℝ 1 (fun y=>fderiv ℝ u y v):=qh hu v
 have hd2g_cont:Continuous (fun y:R3=>fderiv ℝ (fun z=>fderiv ℝ g z v) y v) :=
  (hdg_cd.continuous_fderiv (by simp)).clm_apply cC
 have hd2u_cont:Continuous (fun y:R3=>fderiv ℝ (fun z=>fderiv ℝ u z v) y v) :=
  (hdu_cd.continuous_fderiv (by simp)).clm_apply cC
 have hd2g_supp:HasCompactSupport (fun y:R3=>fderiv ℝ (fun z=>fderiv ℝ g z v) y v) :=
  qi (qi hg_supp v) v
 have hint_lhs:Integrable (fun x:R3=>g x*fderiv ℝ (fun z=>fderiv ℝ u z v) x v) volume :=
  (hg.continuous.mul hd2u_cont).integrable_of_hasCompactSupport (hg_supp.mul_right)
 have hint_rhs:Integrable (fun x:R3=>fderiv ℝ (fun z=>fderiv ℝ g z v) x v*u x) volume :=
  (hd2g_cont.mul hu.continuous).integrable_of_hasCompactSupport (hd2g_supp.mul_right)
 let e_j:R3 ≃ᵐ ℝ × (Fin 2→ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
   (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) j)
 have he_mp:MeasurePreserving e_j (volume:Measure R3) ((volume:Measure ℝ).prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) j)
 have hrewrite:∀ (F:R3→ℂ),Integrable F volume →∫ x:R3,F x=∫ y:Fin 2→ℝ,∫ t:ℝ,F (e_j.symm (t,y)):=fun F hF=>by
  rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
  have hF':Integrable (fun p:ℝ × (Fin 2→ℝ)=>F (e_j.symm p)) (volume.prod volume) :=
   (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
  rw [integral_prod_symm _ hF']
 rw [hrewrite _ hint_lhs,hrewrite _ hint_rhs]
 refine iCA (oF fun y=>?_)
 have hslice:∀ t:ℝ,e_j.symm (t,y)=e_j.symm (0,y)+t • v:=fun t=>by
  ext i
  dsimp only [e_j,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
  by_cases hij:i=j
  ·subst hij;simp [v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp [v,Fin.succAbove_ne]
 have hL:∫ t:ℝ,g (e_j.symm (t,y))*fderiv ℝ (fun z=>fderiv ℝ u z v) (e_j.symm (t,y)) v =
   ∫ t:ℝ,g (e_j.symm (0,y)+t • v)*fderiv ℝ (fun z=>fderiv ℝ u z v) (e_j.symm (0,y)+t • v) v :=
  iCA (oF fun t=>by dsimp only;rw [hslice t])
 have hR:∫ t:ℝ,fderiv ℝ (fun z=>fderiv ℝ g z v) (e_j.symm (t,y)) v*u (e_j.symm (t,y)) =
   ∫ t:ℝ,fderiv ℝ (fun z=>fderiv ℝ g z v) (e_j.symm (0,y)+t • v) v*u (e_j.symm (0,y)+t • v) :=
  iCA (oF fun t=>by dsimp only;rw [hslice t])
 dsimp only
 rw [hL,hR]
 exact va hg hg_supp hu j (e_j.symm (0,y))
def ql:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=one_pos
 rIn_lt_rOut:=by norm_num
def q9 (R:ℝ) (x:R3):ℝ :=
 ql (R⁻¹ • x)
lemma qm (R:ℝ):ContDiff ℝ 2 (q9 R) :=
 (ql.contDiff (n:=2)).comp (contDiff_id.const_smul R⁻¹)
lemma qN (R:ℝ) (x:R3):0 ≤ q9 R x:=ql.nonneg
lemma qO (R:ℝ) (x:R3):q9 R x ≤ 1:=ql.le_one
lemma qJ {R:ℝ} (hR:0 < R) {x:R3} (hx:‖x‖ ≤ R) :
  q9 R x=1:=by
 apply ql.one_of_mem_closedBall
 simp only [ql,mem_closedBall,dZR,norm_smul,norm_eq_abs,abs_inv,abs_of_pos hR,inv_mul_le_iff₀ hR,mul_one]
 exact hx
lemma qv {R:ℝ} (hR:0 < R) {x:R3} (hx:2*R ≤ ‖x‖) :
  q9 R x=0:=by
 apply ql.zero_of_le_dist
 simp only [ql,dZR,norm_smul,norm_eq_abs,abs_inv,abs_of_pos hR,le_inv_mul_iff₀ hR]
 linarith
lemma qU {R:ℝ} (hR:0 < R):HasCompactSupport (q9 R):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) ?_
 intro x hx
 simp only [mem_closedBall,dZR]
 by_contra hgt;push Not at hgt
 exact hx (qv hR hgt.le)
lemma qQ {R:ℝ} (hR:0 < R) (j:Fin 3) {x:R3}
  (hor:‖x‖ < R ∨ 2*R < ‖x‖) :
  deriv (fun s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧
  deriv (fun s:ℝ=>deriv (fun r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0:=by
 set v:R3:=single j (1:ℝ)
 have hev_const:∃ c:ℝ,q9 R =ᶠ[𝓝 x] fun _=>c:=by
  rcases hor with hlt | hgt
  ·refine ⟨1,Filter.eventually_of_mem
    ((Metric.isOpen_ball (x:=(0:R3)) (ε:=R)).mem_nhds
     (by simpa [mem_ball,dZR] using hlt)) fun y hy=>?_⟩
   exact qJ hR (by rw [mem_ball,dZR] at hy;exact hy.le)
  ·refine ⟨0,Filter.eventually_of_mem
    ((Metric.isClosed_closedBall (x:=(0:R3)) (ε:=2*R)).isOpen_compl.mem_nhds
     (by simp [mem_closedBall,dZR,not_le.mpr hgt])) fun y hy=>?_⟩
   exact qv hR (by simp [mem_closedBall,dZR] at hy;linarith)
 obtain ⟨c,hc⟩:=hev_const
 have hd1_zero:∀ᶠ y in 𝓝 x,deriv (fun s:ℝ=>q9 R (y+s • v)) 0=0:=by
  filter_upwards [hc.eventually_nhds] with y hy
  have h1:(fun s:ℝ=>q9 R (y+s • v)) =ᶠ[𝓝 (0:ℝ)] fun _=>c:=by
   have hcont:Tendsto (fun s:ℝ=>y+s • v) (𝓝 (0:ℝ)) (𝓝 (y+(0:ℝ) • v)) :=
    (cC.add (cId.smul cC)).continuousAt
   rw [zero_smul,add_zero] at hcont
   exact hcont.eventually hy
  rw [h1.deriv_eq,deriv_const]
 refine ⟨hd1_zero.self_of_nhds,?_⟩
 have h2:(fun s:ℝ=>deriv (fun r:ℝ=>q9 R ((x+s • v)+r • v)) 0) =ᶠ[𝓝 (0:ℝ)] fun _=>0:=by
  have hcont:Tendsto (fun s:ℝ=>x+s • v) (𝓝 (0:ℝ)) (𝓝 (x+(0:ℝ) • v)) :=
   (cC.add (cId.smul cC)).continuousAt
  rw [zero_smul,add_zero] at hcont
  exact hcont.eventually hd1_zero
 rw [h2.deriv_eq,deriv_const]
lemma zs :
  ∃ M:ℝ,0 < M∧∀ (R:ℝ),0 < R→∀ (j:Fin 3) (x:R3),(‖x‖ < R ∨ 2*R < ‖x‖ →deriv (fun s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧deriv (fun s:ℝ=>deriv (fun r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0) ∧
   |deriv (fun s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0| ≤ M / R ∧
   |deriv (fun s:ℝ=>deriv (fun r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0| ≤ M / R^2:=by
 have hχ_cd:ContDiff ℝ 2 ql:=ql.contDiff (n:=2)
 have hbd1:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,|fderiv ℝ ql y (single j (1:ℝ))| ≤ M:=by
  intro j
  have hc:Continuous (fun y:R3=>fderiv ℝ ql y (single j (1:ℝ))) :=
   (qh hχ_cd (single j (1:ℝ))).continuous
  have hsupp:HasCompactSupport (fun y:R3=>fderiv ℝ ql y (single j (1:ℝ))) :=
   qi ql.hasCompactSupport _
  obtain ⟨M,hM⟩:=hsupp.exists_bound_of_continuous hc
  exact ⟨M,fun y=>by simpa [norm_eq_abs] using hM y⟩
 have hbd2:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,
   |fderiv ℝ (fun z=>fderiv ℝ ql z (single j (1:ℝ))) y
    (single j (1:ℝ))| ≤ M:=by
  intro j
  set v:R3:=single j (1:ℝ)
  have hd1_cd:ContDiff ℝ 1 (fun z=>fderiv ℝ ql z v):=qh hχ_cd v
  have hc:Continuous (fun y:R3=>fderiv ℝ (fun z=>fderiv ℝ ql z v) y v) :=
   (hd1_cd.continuous_fderiv (by simp)).clm_apply cC
  have hsupp:HasCompactSupport (fun y:R3=>fderiv ℝ (fun z=>fderiv ℝ ql z v) y v) :=
   qi (qi ql.hasCompactSupport v) v
  obtain ⟨M,hM⟩:=hsupp.exists_bound_of_continuous hc
  exact ⟨M,fun y=>by simpa [norm_eq_abs] using hM y⟩
 choose M1 hM1 using hbd1
 choose M2 hM2 using hbd2
 set M:ℝ:=max 1 (Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ fun j:Fin 3=>max (M1 j) (M2 j))
 have hM_pos:0 < M:=lt_of_lt_of_le one_pos (le_max_left _ _)
 have hM1_le:∀ j:Fin 3,M1 j ≤ M:=fun j =>
  (le_max_left _ _).trans ((Finset.le_sup' (fun k:Fin 3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 have hM2_le:∀ j:Fin 3,M2 j ≤ M:=fun j =>
  (le_max_right _ _).trans ((Finset.le_sup' (fun k:Fin 3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 refine ⟨M,hM_pos,fun R hR j x=>?_⟩
 set v:R3:=single j (1:ℝ)
 have hd1_eq:∀ y:R3,deriv (fun s:ℝ=>q9 R (y+s • v)) 0 =
   R⁻¹*fderiv ℝ ql (R⁻¹ • y) v:=fun y=>by
  have hline:HasDerivAt (fun s:ℝ=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (fun s:ℝ=>y+s • v) v 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add y
   exact h1.const_smul R⁻¹
  have hfd:HasFDerivAt ql (fderiv ℝ ql (R⁻¹ • y)) (R⁻¹ • (y+(0:ℝ) • v)):=by
   rw [zero_smul,add_zero];exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have hcomp:=hfd.comp_hasDerivAt 0 hline
  change deriv (ql ∘ fun s:ℝ=>R⁻¹ • (y+s • v)) 0=_
  rw [hcomp.deriv,map_smul,sEM]
 have hd2_eq:deriv (fun s:ℝ=>deriv (fun r:ℝ=>q9 R ((x+s • v)+r • v)) 0) 0 =
   R⁻¹*R⁻¹*fderiv ℝ (fun z=>fderiv ℝ ql z v) (R⁻¹ • x) v:=by
  simp_rw [hd1_eq]
  have hline:HasDerivAt (fun s:ℝ=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (fun s:ℝ=>x+s • v) v 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
   exact h1.const_smul R⁻¹
  have hd1_cd:ContDiff ℝ 1 (fun z=>fderiv ℝ ql z v):=qh hχ_cd v
  have hfd2:HasFDerivAt (fun z:R3=>fderiv ℝ ql z v) (fderiv ℝ (fun z=>fderiv ℝ ql z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:ℝ) • v)):=by
   rw [zero_smul,add_zero]
   exact (hd1_cd.differentiable (by simp) _).hasFDerivAt
  have hcomp:=(hfd2.comp_hasDerivAt 0 hline).const_mul R⁻¹
  have hval:R⁻¹*(fderiv ℝ (fun z=>fderiv ℝ ql z v) (R⁻¹ • x) (R⁻¹ • v)) =
    R⁻¹*R⁻¹*fderiv ℝ (fun z=>fderiv ℝ ql z v) (R⁻¹ • x) v:=by
   rw [map_smul,sEM];ring
  rw [← hval]
  exact hcomp.deriv
 refine ⟨fun hor=>qQ hR j hor,?_,?_⟩
 ·rw [hd1_eq x,abs_mul,abs_inv,abs_of_pos hR,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM1 j _).trans (hM1_le j)) hR.le
 ·rw [hd2_eq,abs_mul,abs_mul,abs_inv,abs_of_pos hR,← sq,inv_pow,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM2 j _).trans (hM2_le j)) (sN R)
lemma wM {l:ℝ} (s:Sln l) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  MemLp (s.u t) 2 volume:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht
 rw [hf]
 exact f.memLp 2 volume
lemma qy {l:ℝ} (s:Sln l) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  MemLp (fun x=>‖s.u t x‖^4*s.u t x) 2 volume:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht
 rw [hf]
 obtain ⟨C,hC⟩:=f.decay' 0 0
 set M:=max C 0
 have hM:∀ x,‖(f:R3→ℂ) x‖ ≤ M:=fun x=>by
  have hx:=hC x;simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at hx
  exact hx.trans (le_max_left _ _)
 have hmem:MemLp (fun x:R3=>(M^4:ℝ) • (f:R3→ℂ) x) 2 volume :=
  (f.memLp 2 volume).const_smul (M^4)
 refine hmem.mono ?_ (oF fun x=>?_)
 ·exact (((continuous_ofReal.comp f.continuous.norm).pow 4).mul f.continuous).aestronglyMeasurable
 ·rw [nM,norm_pow,norm_real,norm_of_nonneg (nN _),norm_smul,norm_of_nonneg (by positivity)]
  exact mR (pLP (nN _) (hM x) 4) (nN _)
open Classical in
def zv {l:ℝ} (s:Sln l) (t:ℝ):qa :=
 if h:MemLp (s.u t) 2 volume then h.toLp (s.u t) else 0
open Classical in
def qt {l:ℝ} (s:Sln l) (t:ℝ):qa :=
 if h:MemLp (fun x=>‖s.u t x‖^4*s.u t x) 2 volume then
  h.toLp (fun x=>‖s.u t x‖^4*s.u t x) else 0
lemma vh {l:ℝ} (s:Sln l) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  (zv s t:R3→ℂ) =ᵐ[volume] s.u t:=by
 have h:=wM s ht
 simp only [zv,dif_pos h]
 exact h.coeFn_toLp
lemma zA {l:ℝ} (s:Sln l) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  (qt s t:R3→ℂ) =ᵐ[volume] fun x=>‖s.u t x‖^4*s.u t x:=by
 have h:=qy s ht
 simp only [qt,dif_pos h]
 exact h.coeFn_toLp
lemma zI {l:ℝ} (s:Sln l) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  ‖qt s t‖^2=∫ x:R3,‖s.u t x‖^10:=by
 have h:=qy s ht
 have hae:=zA s ht
 have hsq_eq:∀ x:R3,‖(‖s.u t x‖^4:ℂ)*s.u t x‖^2=‖s.u t x‖^10:=fun x=>by
  rw [nM,norm_pow,norm_real,norm_of_nonneg (nN _)];ring
 have hint:Integrable (fun x:R3=>‖s.u t x‖^10) volume :=
  h.norm.integrable_sq.congr (oF fun x=>by dsimp only;exact hsq_eq x)
 have h2:eLpNorm (qt s t:R3→ℂ) 2 volume = (∫⁻ x:R3,oR (‖s.u t x‖^10))^(1 / 2:ℝ):=by
  rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1;refine lC fun x=>?_
  rw [← oRN,oRp (nN _) (by norm_num),rpow_two,hsq_eq]
 rw [Lp.norm_def,← toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
  show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
  ← oFi hint (oF fun _=>by positivity),
  toR (iN fun _=>by positivity)]
open Classical in
lemma qG {l:ℝ} (s:Sln l) :
  IntegrableOn (qt s) (Icc (-l) l) volume:=by
 have hcont_u:ContinuousOn (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.continuousOn
 let fn:ℕ→ℝ→R3→ℂ:=fun n τ x =>
  ((q9 ((n:ℝ)+1) x:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)
 have hfn_L2:∀ n:ℕ,∀ τ ∈ Icc (-l) l,MemLp (fn n τ) 2 volume:=fun n τ hτ=>by
  refine (qy s hτ).mono ?_ (oF fun x=>?_)
  ·have hc_x:Continuous (s.u τ):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw [hf];exact f.continuous
   exact ((continuous_ofReal.comp (qm ((n:ℝ)+1)).continuous).mul (((continuous_ofReal.comp hc_x.norm).pow 4).mul hc_x)).aestronglyMeasurable
  ·dsimp only [fn]
   rw [nM,norm_real,norm_of_nonneg (qN _ _)]
   exact mul_le_of_le_one_left (nN _) (qO _ _)
 let NLn:ℕ→ℝ→qa:=fun n τ =>
  if h:MemLp (fn n τ) 2 volume then h.toLp (fn n τ) else 0
 have hNLn_cont:∀ n:ℕ,ContinuousOn (NLn n) (Icc (-l) l):=by
  intro n
  set R:ℝ:=(n:ℝ)+1
  have hR:0 < R:=by positivity
  have hcomp:IsCompact (Icc (-l) l ×ˢ closedBall (0:R3) (2*R)) :=
   isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩:=hcomp.exists_bound_of_continuousOn (hcont_u.mono (prod_mono_right (subset_univ _)))
  set B0:=max B 0
  have hB0:∀ τ ∈ Icc (-l) l,∀ x ∈ closedBall (0:R3) (2*R),‖s.u τ x‖ ≤ B0:=fun τ hτ x hx =>
   (hB (τ,x) ⟨hτ,hx⟩).trans (le_max_left _ _)
  have hball_int:Integrable (fun x:R3=>if ‖x‖ ≤ 2*R then (1:ℝ) else 0) volume:=by
   have hind:(fun x:R3=>if ‖x‖ ≤ 2*R then (1:ℝ) else 0) = (closedBall (0:R3) (2*R)).indicator (fun _=>(1:ℝ)):=by
    ext x;simp [indicator,mem_closedBall,dZR]
   rw [hind]
   exact (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
  intro τ₀ hτ₀
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hsq:∀ τ ∈ Icc (-l) l,‖NLn n τ - NLn n τ₀‖^2=∫ x:R3,‖fn n τ x - fn n τ₀ x‖^2:=fun τ hτ=>by
   have h1:=hfn_L2 n τ hτ
   have h0:=hfn_L2 n τ₀ hτ₀
   have hae:((NLn n τ - NLn n τ₀:qa):R3→ℂ) =ᵐ[volume] fun x=>fn n τ x - fn n τ₀ x:=by
    simp only [NLn,dif_pos h1,dif_pos h0]
    filter_upwards [Lp.coeFn_sub (h1.toLp (fn n τ)) (h0.toLp (fn n τ₀)),h1.coeFn_toLp,h0.coeFn_toLp] with x ha hb hc
    rw [ha,Pi.sub_apply,hb,hc]
   have hmem:=(Lp.memLp (NLn n τ - NLn n τ₀)).ae_eq hae
   have h2:eLpNorm ((NLn n τ - NLn n τ₀:qa):R3→ℂ) 2 volume = (∫⁻ x:R3,oR (‖fn n τ x - fn n τ₀ x‖^2))^(1 / 2:ℝ):=by
    rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1;refine lC fun x=>?_
    rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
   rw [Lp.norm_def,← toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
    ← oFi hmem.norm.integrable_sq (oF fun _=>sN _),
    toR (iN fun _=>sN _)]
  have hsq_lim:Tendsto (fun τ=>∫ x:R3,‖fn n τ x - fn n τ₀ x‖^2) (𝓝[Icc (-l) l] τ₀) (𝓝 0):=by
   have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw [h0]
   refine tendsto_integral_filter_of_dominated_convergence (fun x=>(2*B0^5)^2*if ‖x‖ ≤ 2*R then (1:ℝ) else 0) (eventually_nhdsWithin_of_forall fun τ hτ =>
     (((hfn_L2 n τ hτ).aestronglyMeasurable.sub (hfn_L2 n τ₀ hτ₀).aestronglyMeasurable).norm.pow 2))
    (eventually_nhdsWithin_of_forall fun τ hτ=>oF fun x=>by
     rw [norm_of_nonneg (sN _)]
     by_cases hx:‖x‖ ≤ 2*R
     ·rw [if_pos hx,mul_one]
      have hxB:x ∈ closedBall (0:R3) (2*R):=by simpa [mem_closedBall,dZR]
      have hle:‖fn n τ x - fn n τ₀ x‖ ≤ 2*B0^5:=by
       have hpt:∀ σ ∈ Icc (-l) l,‖fn n σ x‖ ≤ B0^5:=fun σ hσ=>by
        dsimp only [fn]
        rw [nM,nM,norm_pow,norm_real,norm_real,norm_of_nonneg (qN _ _),norm_of_nonneg (nN _)]
        calc
         q9 R x*(‖s.u σ x‖^4*‖s.u σ x‖)
          ≤ 1*(B0^4*B0):=mul_le_mul (qO _ _)
           (mul_le_mul (pLP (nN _) (hB0 σ hσ x hxB) 4) (hB0 σ hσ x hxB)
            (nN _) (by positivity)) (by positivity) zero_le_one
         _=B0^5:=by ring
       exact (nS _ _).trans (by linarith [hpt τ hτ,hpt τ₀ hτ₀])
      exact pLP (nN _) hle 2
     ·rw [if_neg hx,mul_zero]
      have hχ0:q9 ((n:ℝ)+1) x=0:=qv hR (le_of_not_ge hx)
      simp [fn,hχ0])
    (hball_int.const_mul _)
    (oF fun x=>by
     have hc_t:ContinuousOn (fun τ=>s.u τ x) (Icc (-l) l) :=
      hcont_u.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ=>⟨hτ,mem_univ x⟩)
     have hc_fn:ContinuousOn (fun τ=>fn n τ x) (Icc (-l) l) :=
      continuousOn_const.mul (((continuous_ofReal.comp_continuousOn hc_t.norm).pow 4).mul hc_t)
     have h1:=((hc_fn τ₀ hτ₀).tendsto.sub (tendsto_const_nhds (x:=fn n τ₀ x))).norm.pow 2
     simpa using h1)
  have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (eventually_nhdsWithin_of_forall fun τ hτ=>?_)
  dsimp only [Function.comp_apply]
  rw [← hsq τ hτ,Real.sqrt_sq (nN _)]
 have hNLn_tendsto:∀ τ ∈ Icc (-l) l,Tendsto (fun n=>NLn n τ) atTop (𝓝 (qt s τ)):=by
  intro τ hτ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq:∀ n:ℕ,‖NLn n τ - qt s τ‖^2 =
    ∫ x:R3,(1 - q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=fun n=>by
   have h1:=hfn_L2 n τ hτ
   have h2:=qy s hτ
   have hae:((NLn n τ - qt s τ:qa):R3→ℂ) =ᵐ[volume] fun x=>((q9 ((n:ℝ)+1) x - 1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x):=by
    simp only [NLn,dif_pos h1,qt,dif_pos h2]
    filter_upwards [Lp.coeFn_sub (h1.toLp (fn n τ)) (h2.toLp (fun x=>‖s.u τ x‖^4*s.u τ x)),h1.coeFn_toLp,h2.coeFn_toLp] with x ha hb hc
    rw [ha,Pi.sub_apply,hb,hc];dsimp only [fn];push_cast;ring
   have hmem:=(Lp.memLp (NLn n τ - qt s τ)).ae_eq hae
   have hpt:∀ x:R3,‖((q9 ((n:ℝ)+1) x - 1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)‖^2 = (1 - q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=fun x=>by
    rw [nM,nM,norm_pow,norm_real,norm_real,norm_eq_abs,norm_of_nonneg (nN _),mul_pow,sq_abs]
    ring
   have hint:Integrable (fun x:R3=>(1 - q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10) volume :=
    hmem.norm.integrable_sq.congr (oF fun x=>by dsimp only;exact hpt x)
   have he:eLpNorm ((NLn n τ - qt s τ:qa):R3→ℂ) 2 volume = (∫⁻ x:R3,oR ((1 - q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10))^(1 / 2:ℝ):=by
    rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1;refine lC fun x=>?_
    rw [← oRN,oRp (nN _) (by norm_num),rpow_two,hpt]
   rw [Lp.norm_def,← toReal_pow,he,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
    ← oFi hint (oF fun _=>by positivity),
    toR (iN fun _=>by positivity)]
  have hdom:Integrable (fun x:R3=>‖s.u τ x‖^10) volume:=by
   have h:=(qy s hτ).norm.integrable_sq
   refine h.congr (oF fun x=>?_)
   dsimp only;rw [nM,norm_pow,norm_real,norm_of_nonneg (nN _)];ring
  have hsq_lim:Tendsto (fun n:ℕ=>∫ x:R3,(1 - q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10)
    atTop (𝓝 0):=by
   have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun x=>‖s.u τ x‖^10) (fun n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ
     rw [hf]
     exact (((cC.sub (qm _).continuous).pow 2).mul (f.continuous.norm.pow 10)).aestronglyMeasurable)
    hdom
    (fun n=>oF fun x=>by
     rw [norm_of_nonneg (by positivity)]
     have hle1:(1 - q9 ((n:ℝ)+1) x)^2 ≤ 1:=by
      have h0:=qN ((n:ℝ)+1) x
      have h1:=qO ((n:ℝ)+1) x
      nlinarith
     exact mul_le_of_le_one_left (by positivity) hle1)
    (oF fun x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
     refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn=>?_⟩)
     have hle:‖x‖ ≤ (n:ℝ)+1:=by
      have:(N:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only
     rw [qJ (by positivity) hle];ring)
  have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n=>?_
  dsimp only [Function.comp_apply]
  rw [← hsq n,Real.sqrt_sq (nN _)]
 have hm:AEStronglyMeasurable (qt s) (volume.restrict (Icc (-l) l)) :=
  aestronglyMeasurable_of_tendsto_ae atTop
   (fun n=>(hNLn_cont n).aestronglyMeasurable mIcc)
   (ae_restrict_of_forall_mem mIcc hNLn_tendsto)
 have hdom:IntegrableOn (fun τ=>1+∫ x:R3,‖s.u τ x‖^10) (Icc (-l) l) volume :=
  (iOC (hs:=measure_Icc_lt_top.ne)).add s.L10_loc
 refine hdom.mono' hm (ae_restrict_of_forall_mem mIcc fun τ hτ=>?_)
 have hsq_eq:=zI s hτ
 have hle:‖qt s τ‖ ≤ 1+‖qt s τ‖^2:=by nlinarith [sN (‖qt s τ‖ - 1)]
 linarith
lemma qr (ψ:SchwartzMap R3 ℂ) (τ:ℝ) :
  Continuous (q3 ψ τ):=by
 have h:q3 ψ τ=uncurry (q3 ψ) ∘ Prod.mk τ:=rfl
 rw [h]
 exact (qD ψ).comp (Continuous.prodMk_right τ)
lemma wd (ψ:SchwartzMap R3 ℂ) (j:Fin 3) (τ:ℝ) :
  Continuous (q5 ψ j τ):=by
 have h:q5 ψ j τ=uncurry (q5 ψ j) ∘ Prod.mk τ:=rfl
 rw [h]
 exact (wq ψ j).comp (Continuous.prodMk_right τ)
lemma wU (ψ:SchwartzMap R3 ℂ) (τ:ℝ) :
  Continuous (qj ψ τ):=by
 have h:qj ψ τ=uncurry (qj ψ) ∘ Prod.mk τ:=rfl
 rw [h]
 exact (wp ψ).comp (Continuous.prodMk_right τ)
def qw (R:ℝ) (j:Fin 3) (x:R3):ℝ :=
 deriv (fun a:ℝ=>q9 R (x+a • single j (1:ℝ))) 0
def qX (R:ℝ) (j:Fin 3) (x:R3):ℝ :=
 deriv (fun a:ℝ=>qw R j (x+a • single j (1:ℝ))) 0
lemma za (R:ℝ) (j:Fin 3) (x:R3) :
  qw R j x=fderiv ℝ (q9 R) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ)
 have hline:HasDerivAt (fun a:ℝ=>x+a • v) v 0:=by
  simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) x) (x+(0:ℝ) • v):=by
  rw [zero_smul,add_zero];exact ((qm R).differentiable (by norm_num) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 hline).deriv
lemma wn (R:ℝ) (j:Fin 3):ContDiff ℝ 1 (qw R j):=by
 have heq:qw R j=fun x=>fderiv ℝ (q9 R) x (single j (1:ℝ)) :=
  funext (za R j)
 rw [heq]
 exact qh (qm R) _
lemma z2 (R:ℝ) (j:Fin 3):Continuous (qw R j) :=
 (wn R j).continuous
lemma z9 (R:ℝ) (j:Fin 3) (x:R3) :
  qX R j x=fderiv ℝ (qw R j) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ)
 have hline:HasDerivAt (fun a:ℝ=>x+a • v) v 0:=by
  simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (qw R j) (fderiv ℝ (qw R j) x) (x+(0:ℝ) • v):=by
  rw [zero_smul,add_zero];exact ((wn R j).differentiable (by simp) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 hline).deriv
lemma z1 (R:ℝ) (j:Fin 3):Continuous (qX R j):=by
 have heq:qX R j=fun x=>fderiv ℝ (qw R j) x (single j (1:ℝ)) :=
  funext (z9 R j)
 rw [heq]
 exact ((wn R j).continuous_fderiv (by simp)).clm_apply cC
lemma qK {a b R:ℝ} (_hR:0 < R) {H:ℝ→R3→ℂ}
  (hH_cont:ContinuousOn (uncurry H) (Icc a b ×ˢ univ))
  (hH_supp:∀ τ ∈ Icc a b,∀ x:R3,2*R < ‖x‖→H τ x=0) :
  ContinuousOn (fun τ=>∫ x:R3,H τ x) (Icc a b):=by
 have hcomp:IsCompact (Icc a b ×ˢ closedBall (0:R3) (2*R)) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)
 obtain ⟨B,hB⟩:=hcomp.exists_bound_of_continuousOn (hH_cont.mono (prod_mono_right (subset_univ _)))
 set B0:=max B 0
 have hball_int:Integrable ((closedBall (0:R3) (2*R)).indicator (fun _=>B0)) volume :=
  (iiIff mCB).mpr
   (iOC (hs:=measure_closedBall_lt_top.ne))
 intro τ₀ hτ₀
 refine tendsto_integral_filter_of_dominated_convergence ((closedBall (0:R3) (2*R)).indicator (fun _=>B0)) (eventually_nhdsWithin_of_forall fun τ hτ=>by
   have hc:Continuous (H τ):=continuousOn_univ.mp (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x _=>⟨hτ,mem_univ x⟩))
   exact hc.aestronglyMeasurable)
  (eventually_nhdsWithin_of_forall fun τ hτ=>oF fun x=>by
   by_cases hx:x ∈ closedBall (0:R3) (2*R)
   ·rw [iM hx]
    exact (hB (τ,x) ⟨hτ,hx⟩).trans (le_max_left _ _)
   ·rw [iNM hx]
    have hgt:2*R < ‖x‖:=by
     simpa [mem_closedBall,dZR,not_le] using hx
    rw [hH_supp τ hτ x hgt,norm_zero])
  hball_int
  (oF fun x=>by
   have hc:ContinuousOn (fun τ=>H τ x) (Icc a b) :=
    hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ=>⟨hτ,mem_univ x⟩)
   exact (hc τ₀ hτ₀).tendsto)
lemma zT (f:SchwartzMap R3 ℂ) :
  ∫ x:R3,‖(f:R3→ℂ) x‖^2 / (‖x‖^2+1) ≤
   4*∫ x:R3,∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
 have hf_diff:∀ x:R3,DifferentiableAt ℝ (f:R3→ℂ) x:=fun x =>
  (f.smooth 1).differentiable (by norm_num) x
 have hnorm_sq_eq:∀ x:R3,‖x‖^2=∑ j:Fin 3,(x j)^2:=fun x=>by
  rw [EuclideanSpace.norm_sq_eq];exact Finset.sum_congr rfl fun j _=>by rw [Real.norm_eq_abs,sq_abs]
 have hdf_int:∀ j:Fin 3,Integrable (fun x:R3=>‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) volume:=fun j =>
  (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume |>.norm.integrable_sq
 have hf2_int:Integrable (fun x:R3=>‖(f:R3→ℂ) x‖^2) volume :=
  (f.memLp 2 volume).norm.integrable_sq
 have hcoord_ibp:∀ j:Fin 3,∫ x:R3,((‖x‖^2+1 - 2*(x j)^2) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
   - ∫ x:R3,(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ):=fun j=>by
  set v:R3:=single j (1:ℝ)
  let a:R3→ℝ:=fun x=>x j / (‖x‖^2+1)
  let a':R3→ℝ:=fun x=>(‖x‖^2+1 - 2*(x j)^2) / (‖x‖^2+1)^2
  let b:R3→ℝ:=fun x=>‖(f:R3→ℂ) x‖^2
  let b':R3→ℝ:=fun x=>2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x v⟫_ℝ
  have ha_bd:∀ x:R3,|a x| ≤ 1:=fun x=>by
   dsimp only [a];rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < ‖x‖^2+1),div_le_one (by positivity)]
   have hxj:|x j| ≤ ‖x‖:=by
    have:=PiLp.norm_apply_le x j;simpa [Real.norm_eq_abs] using this
   nlinarith only [sN (‖x‖ - 1),hxj,abs_nonneg (x j)]
  have ha'_bd:∀ x:R3,|a' x| ≤ 2:=fun x=>by
   dsimp only [a'];rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < (‖x‖^2+1)^2),div_le_iff₀ (by positivity)]
   have hxj:(x j)^2 ≤ ‖x‖^2:=by
    rw [hnorm_sq_eq];exact Finset.single_le_sum (fun i _=>sN (x i)) (Finset.mem_univ j)
   have h1:‖x‖^2+1 - 2*(x j)^2 ≤ 2*(‖x‖^2+1)^2:=by
    nlinarith only [sN ‖x‖,sN (x j)]
   have h2:-(2*(‖x‖^2+1)^2) ≤ ‖x‖^2+1 - 2*(x j)^2:=by
    nlinarith only [hxj,sN ‖x‖]
   exact abs_le.mpr ⟨h2,h1⟩
  have ha_cont:Continuous a:=(PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (fun x=>by positivity)
  have ha'_cont:Continuous a' :=
   (((cN.pow 2).add cC).sub
    (cC.mul ((PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) j).pow 2))).div
    (((cN.pow 2).add cC).pow 2) (fun x=>by positivity)
  have hb_cont:Continuous b:=f.continuous.norm.pow 2
  have hb'_cont:Continuous b' :=
   cC.mul (f.continuous.inner
    (SchwartzMap.evalCLM ℝ R3 ℂ v (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous)
  have hab_int:Integrable (fun x=>a x*b x) volume :=
   hf2_int.mono' (ha_cont.mul hb_cont).aestronglyMeasurable (oF fun x=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)]
    exact mul_le_of_le_one_left (sN _) (ha_bd x))
  have ha'b_int:Integrable (fun x=>a' x*b x) volume :=
   (hf2_int.const_mul 2).mono' (ha'_cont.mul hb_cont).aestronglyMeasurable (oF fun x=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)]
    exact mR (ha'_bd x) (sN _))
  have hab'_int:Integrable (fun x=>a x*b' x) volume:=by
   refine (hf2_int.add (hdf_int j)).mono' (ha_cont.mul hb'_cont).aestronglyMeasurable (oF fun x=>?_)
   rw [Real.norm_eq_abs,abs_mul]
   have hb'le:|b' x| ≤ ‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x v‖^2:=by
    dsimp only [b'];rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    have hcs:|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x v⟫_ℝ| ≤
      ‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x v‖:=abs_real_inner_le_norm _ _
    nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖ - ‖fderiv ℝ (f:R3→ℂ) x v‖)]
   exact (mul_le_of_le_one_left (abs_nonneg _) (ha_bd x)).trans hb'le
  let e_j:R3 ≃ᵐ ℝ × (Fin 2→ℝ) :=
   (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) j)
  have he_mp:MeasurePreserving e_j (volume:Measure R3) ((volume:Measure ℝ).prod volume) :=
   (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) j)
  have hrew:∀ (F:R3→ℝ),Integrable F volume →∫ x:R3,F x=∫ y:Fin 2→ℝ,∫ t:ℝ,F (e_j.symm (t,y)):=fun F hF=>by
   rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
   exact integral_prod_symm _ ((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF)
  rw [hrew _ ha'b_int,hrew _ hab'_int,← integral_neg]
  refine iCA ?_
  have h1:=((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hab_int).prod_left_ae
  have h2:=((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr ha'b_int).prod_left_ae
  have h3:=((he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hab'_int).prod_left_ae
  filter_upwards [h1,h2,h3] with y hy1 hy2 hy3
  have hslice:∀ t:ℝ,e_j.symm (t,y)=e_j.symm (0,y)+t • v:=fun t=>by
   ext i
   dsimp only [e_j,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply]
   simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
   by_cases hij:i=j
   ·subst hij;simp [v]
   ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp [v,Fin.succAbove_ne]
  set x₀:R3:=e_j.symm (0,y)
  have hline:∀ t:ℝ,HasDerivAt (fun s:ℝ=>x₀+s • v) v t:=fun t=>by
   simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
  have ha_der:∀ t:ℝ,HasDerivAt (fun s=>a (e_j.symm (s,y))) (a' (e_j.symm (t,y))) t:=fun t=>by
   have hcoord:∀ s:ℝ,(e_j.symm (s,y)) j=s:=fun s=>by
    rw [hslice s];simp [x₀,v,e_j,MeasurableEquiv.piFinSuccAbove_symm_apply]
   have hnsq:∀ s:ℝ,‖e_j.symm (s,y)‖^2=s^2+‖x₀‖^2:=fun s=>by
    rw [hslice s,norm_add_sq_real,norm_smul,Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one,sq_abs,inner_smul_right,EuclideanSpace.inner_single_right,one_mul]
    have hx0j:x₀ j=0:=by dsimp only [x₀,e_j];simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [hx0j,add_comm]
   have heq:(fun s:ℝ=>a (e_j.symm (s,y)))=fun s=>s / (s^2+(‖x₀‖^2+1)):=by
    ext s;dsimp only [a];rw [hcoord s,hnsq s];ring
   rw [heq]
   have hd1:HasDerivAt (fun s:ℝ=>s^2+(‖x₀‖^2+1)) (2*t) t:=by
    simpa using ((hasDerivAt_pow 2 t).add_const (‖x₀‖^2+1))
   have hd:=(hasDerivAt_id t).div hd1 (by positivity:t^2+(‖x₀‖^2+1) ≠ 0)
   exact hd.congr_deriv (by dsimp only [a',id];rw [hcoord t,hnsq t];ring)
  have hb_der:∀ t:ℝ,HasDerivAt (fun s=>b (e_j.symm (s,y))) (b' (e_j.symm (t,y))) t:=fun t=>by
   have heq:(fun s:ℝ=>b (e_j.symm (s,y)))=fun s=>‖(f:R3→ℂ) (x₀+s • v)‖^2:=by
    ext s;dsimp only [b];rw [hslice s]
   rw [heq]
   have hfd:HasDerivAt (fun s=>(f:R3→ℂ) (x₀+s • v)) (fderiv ℝ (f:R3→ℂ) (x₀+t • v) v) t :=
    (hf_diff (x₀+t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
   have hnsq:=hfd.norm_sq
   dsimp only [b'];rw [hslice t];simpa [real_inner_comm] using hnsq
  have hibp:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _=>ha_der t) (fun t _=>hb_der t) hy3 hy2 hy1
  linarith only [hibp]
 have hsum_eq:∫ x:R3,((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
   ∫ x:R3,∑ j:Fin 3,-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ):=by
  have hL:∫ x:R3,((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
    ∑ j:Fin 3,∫ x:R3,((‖x‖^2+1 - 2*(x j)^2) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by
   rw [← integral_finset_sum]
   ·refine iCA (oF fun x=>?_)
    dsimp only
    rw [← Finset.sum_mul,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← hnorm_sq_eq x]
    congr 1;push_cast;ring
   ·intro j _
    refine (hf2_int.const_mul 2).mono' (((((cN.pow 2).add cC).sub (cC.mul ((PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (fun x=>(by positivity:(0:ℝ) < (‖x‖^2+1)^2).ne')).mul (f.continuous.norm.pow 2)).aestronglyMeasurable (oF fun x=>?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)]
    have hxj:(x j)^2 ≤ ‖x‖^2:=by
     rw [hnorm_sq_eq];exact Finset.single_le_sum (fun i _=>sN (x i)) (Finset.mem_univ j)
    have hbd:|(‖x‖^2+1 - 2*(x j)^2) / (‖x‖^2+1)^2| ≤ 2:=by
     rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < (‖x‖^2+1)^2),div_le_iff₀ (by positivity)]
     exact abs_le.mpr ⟨by nlinarith only [hxj,sN ‖x‖],by nlinarith only [sN ‖x‖,sN (x j)]⟩
    exact mR hbd (sN _)
  rw [hL]
  simp_rw [hcoord_ibp]
  rw [Finset.sum_neg_distrib,← integral_finset_sum]
  ·rw [← integral_neg];refine iCA (oF fun x=>?_)
   dsimp only;rw [← Finset.sum_neg_distrib];refine Finset.sum_congr rfl fun j _=>by ring
  ·intro j _
   refine (hf2_int.add (hdf_int j)).mono' ((((PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (fun x=>(by positivity:(0:ℝ) < ‖x‖^2+1).ne')).mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous))).aestronglyMeasurable) (oF fun x=>?_)
   rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
   have hxj:|x j / (‖x‖^2+1)| ≤ 1:=by
    rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < ‖x‖^2+1),div_le_one (by positivity)]
    have h:=PiLp.norm_apply_le x j;simp only [Real.norm_eq_abs] at h
    nlinarith only [sN (‖x‖ - 1),h,abs_nonneg (x j)]
   have hcs:=abs_real_inner_le_norm ((f:R3→ℂ) x) (fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ)))
   have h2:2*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ| ≤
     ‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
    nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖ - ‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
   exact (mul_le_of_le_one_left (by positivity) hxj).trans h2
 have hpt:∀ x:R3,∑ j:Fin 3,-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤ (1 / 2)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +2*∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=fun x=>by
  have hterm:∀ j:Fin 3,-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤ (1 / 2)*((x j)^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=fun j=>by
   have h1:-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤
     2*(|x j| / (‖x‖^2+1))*‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖:=by
    calc
     _ ≤ |-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ)|:=le_abs_self _
     _=2*(|x j| / (‖x‖^2+1))*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ|:=by
       rw [abs_mul,abs_neg,abs_div,abs_of_pos (by positivity:(0:ℝ) < ‖x‖^2+1),abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
       ring
     _ ≤ 2*(|x j| / (‖x‖^2+1))*(‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖) :=
       mL (abs_real_inner_le_norm _ _) (by positivity)
     _=_:=by ring
   have hsq:((|x j| / (‖x‖^2+1))*‖(f:R3→ℂ) x‖)^2=((x j)^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by
    rw [mul_pow,div_pow,sq_abs]
   have hamgm:2*((|x j| / (‖x‖^2+1))*‖(f:R3→ℂ) x‖)*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖ ≤ (1 / 2)*((|x j| / (‖x‖^2+1))*‖(f:R3→ℂ) x‖)^2+2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
    nlinarith only [sN ((|x j| / (‖x‖^2+1))*‖(f:R3→ℂ) x‖ - 2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
   rw [hsq] at hamgm
   linarith only [h1,hamgm]
  calc
   _ ≤ ∑ j:Fin 3,((1 / 2)*((x j)^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +
      2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2):=Finset.sum_le_sum fun j _=>hterm j
   _=(1 / 2)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +
      2*∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
     rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_div,← hnorm_sq_eq x]
 have hint_lhs:Integrable (fun x:R3=>‖(f:R3→ℂ) x‖^2 / (‖x‖^2+1)) volume :=
  hf2_int.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC)
   (fun x=>(by positivity:(0:ℝ) < ‖x‖^2+1).ne')).aestronglyMeasurable
   (oF fun x=>by
    rw [rN (by positivity)]
    exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have hint_div:Integrable (fun x:R3=>((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) volume :=
  (hf2_int.const_mul 3).mono'
   (((((cN.pow 2).add cC).div (((cN.pow 2).add cC).pow 2)
    (fun x=>(by positivity:(0:ℝ) < (‖x‖^2+1)^2).ne')).mul
    (f.continuous.norm.pow 2))).aestronglyMeasurable
   (oF fun x=>by
    rw [rN (by positivity)]
    have h1:(‖x‖^2+3) / (‖x‖^2+1)^2 ≤ 3:=by
     rw [div_le_iff₀ (by positivity)];nlinarith only [sN ‖x‖]
    exact mR h1 (sN _))
 have hint_half:Integrable (fun x:R3=>(1 / 2:ℝ)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) volume :=
  hf2_int.mono'
   (((cC.mul ((cN.pow 2).div (((cN.pow 2).add cC).pow 2)
    (fun x=>(by positivity:(0:ℝ) < (‖x‖^2+1)^2).ne'))).mul
    (f.continuous.norm.pow 2))).aestronglyMeasurable
   (oF fun x=>by
    rw [rN (by positivity)]
    have h1:(1 / 2:ℝ)*(‖x‖^2 / (‖x‖^2+1)^2) ≤ 1:=by
     have:‖x‖^2 / (‖x‖^2+1)^2 ≤ 1:=by rw [div_le_one (by positivity)];nlinarith only [sN ‖x‖]
     linarith only [this]
    exact mul_le_of_le_one_left (sN _) h1)
 have hint_grad:Integrable (fun x:R3=>∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) volume :=
  integrable_finset_sum _ fun j _=>hdf_int j
 have hint_rhs:Integrable (fun x:R3 =>
   ∑ j:Fin 3,-(x j / (‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ)) volume:=by
  refine integrable_finset_sum _ fun j _=>?_
  refine (hf2_int.add (hdf_int j)).mono' ((((PiLp.continuous_apply 2 (fun _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (fun x=>(by positivity:(0:ℝ) < ‖x‖^2+1).ne')).neg.mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous))).aestronglyMeasurable) (oF fun x=>?_)
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
  have hxj:|x j / (‖x‖^2+1)| ≤ 1:=by
   rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < ‖x‖^2+1),div_le_one (by positivity)]
   have h:=PiLp.norm_apply_le x j;simp only [Real.norm_eq_abs] at h
   nlinarith only [sN (‖x‖ - 1),h,abs_nonneg (x j)]
  have hcs:=abs_real_inner_le_norm ((f:R3→ℂ) x) (fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ)))
  have h2:2*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ| ≤
    ‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
   nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖ - ‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
  exact (mul_le_of_le_one_left (by positivity) hxj).trans h2
 have hle_int:∫ x:R3,((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 ≤ (∫ x:R3,(1 / 2:ℝ)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) +2*∫ x:R3,∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
  rw [hsum_eq,← iCM,← integral_add hint_half (hint_grad.const_mul 2)]
  exact integral_mono hint_rhs (hint_half.add (hint_grad.const_mul 2)) hpt
 have hcomb:∫ x:R3,(1 / 2:ℝ)*(‖(f:R3→ℂ) x‖^2 / (‖x‖^2+1)) ≤
   ∫ x:R3,(((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 -
    (1 / 2:ℝ)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2):=by
  refine integral_mono (hint_lhs.const_mul _) (hint_div.sub hint_half) fun x=>?_
  have hpos:0 < (‖x‖^2+1)^2:=by positivity
  have hrew:((‖x‖^2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 - (1 / 2:ℝ)*(‖x‖^2 / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 = ((‖x‖^2 / 2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by ring
  rw [hrew]
  have hcoef:(1 / 2:ℝ)*(1 / (‖x‖^2+1)) ≤ (‖x‖^2 / 2+3) / (‖x‖^2+1)^2:=by
   rw [← mul_div_mul_comm,one_mul,div_le_div_iff₀ (by positivity) hpos];nlinarith only [sN ‖x‖]
  calc
   (1 / 2:ℝ)*(‖(f:R3→ℂ) x‖^2 / (‖x‖^2+1))
    = ((1 / 2:ℝ)*(1 / (‖x‖^2+1)))*‖(f:R3→ℂ) x‖^2:=by ring
   _ ≤ ((‖x‖^2 / 2+3) / (‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 :=
     mR hcoef (sN _)
 rw [iCM,integral_sub hint_div hint_half] at hcomb
 linarith only [hcomb,hle_int]
lemma zD {l:ℝ} (s:Sln l) :
    ∃ MH:ℝ,0 ≤ MH∧∀ τ ∈ Icc (-l) l,∫ x:R3,‖s.u τ x‖^2 / (‖x‖^2+1) ≤ MH:=by
  obtain ⟨v,hv⟩:=s.C0H1
  obtain ⟨Mv,hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.continuous.norm.continuousOn (s:=Icc (-l) l))
  set M0:ℝ:=max Mv 0
  refine ⟨12*M0^2,by positivity,fun τ hτ=>?_⟩
  obtain ⟨f,hf⟩:=s.schwartz τ hτ
  rw [hf]
  refine (zT f).trans ?_
  have hL2_v:∫ x:R3,‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2=‖v τ‖^2:=by
    have h2:eLpNorm (v τ:R3→(R3 →L[ℝ] ℂ)) 2 volume = (∫⁻ x:R3,oR (‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2))^(1 / 2:ℝ):=by
      rw [eLpR (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat];congr 1
      refine lC fun x=>by
        rw [← oRN,oRp (nN _) (by norm_num),rpow_two]
    rw [Lp.norm_def,← toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
      show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
      ← oFi (Lp.memLp (v τ)).norm.integrable_sq (oF fun _=>sN _),
      toR (iN fun _=>sN _)]
  have hterm:∀ j:Fin 3,∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2 ≤ M0^2:=fun j=>by
    have h1:∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2 ≤
        ∫ x:R3,‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2:=by
      refine integral_mono_ae ((SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume |>.norm.integrable_sq) (Lp.memLp (v τ)).norm.integrable_sq ?_
      filter_upwards [hv τ hτ] with x hx
      rw [← hf,hx]
      have hle:‖((v τ:R3→(R3 →L[ℝ] ℂ)) x) (single j (1:ℝ))‖ ≤ ‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖:=by
        calc _ ≤ ‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖*‖single j (1:ℝ)‖:=ContinuousLinearMap.le_opNorm _ _
          _=_:=by rw [PiLp.norm_single,norm_one,mul_one]
      exact pLP (nN _) hle 2
    rw [hL2_v] at h1
    have hnv:‖v τ‖ ≤ M0:=by
      have h:=hMv τ hτ;rw [rN (nN _)] at h
      exact h.trans (le_max_left _ _)
    exact h1.trans (pLP (nN _) hnv 2)
  have hdf_int:∀ j:Fin 3,Integrable (fun x:R3=>‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) volume:=fun j =>
    (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume |>.norm.integrable_sq
  rw [integral_finset_sum _ fun j _=>hdf_int j]
  have hsum:∑ j:Fin 3,∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2 ≤ 3*M0^2:=by
    calc _ ≤ ∑ _j:Fin 3,M0^2:=Finset.sum_le_sum fun j _=>hterm j
      _=3*M0^2:=by simp
  linarith only [hsum]
lemma z3 {R:ℝ} (hR:1 ≤ R) {g u:R3→ℂ}
    (hg_m:AEStronglyMeasurable g volume) (hu_m:AEStronglyMeasurable u volume)
    (hu_int:Integrable (fun x:R3=>‖u x‖^2 / (‖x‖^2+1)) volume) :
    ∫⁻ x in {x:R3 | R ≤ ‖x‖∧‖x‖ ≤ 2*R},oR (‖g x‖*‖u x‖) ≤
      (∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖g x‖^2))^(1 / 2:ℝ) *
      oR (Real.sqrt (5*∫ x:R3,‖u x‖^2 / (‖x‖^2+1))) *
      oR R:=by
  let A:Set R3:={x:R3 | R ≤ ‖x‖∧‖x‖ ≤ 2*R}
  have hA_m:MeasurableSet A :=
    (mLe mC cN.measurable).inter
      (mLe cN.measurable mC)
  have hcs:∫⁻ x in A,oR (‖g x‖*‖u x‖) ≤ (∫⁻ x in A,oR (‖g x‖^2))^(1 / 2:ℝ) *(∫⁻ x in A,oR (‖u x‖^2))^(1 / 2:ℝ):=by
    have hconj:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h1:=lintegral_mul_le_Lp_mul_Lq (volume.restrict A) hconj (hg_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self) (hu_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
    refine (lM fun x=>by rw [oRm (nN _)];rfl).trans (h1.trans ?_)
    refine mul_le_mul' ?_ ?_
    · refine ENNReal.rpow_le_rpow (lM fun x=>?_) (by norm_num)
      rw [oRp (nN _) (by norm_num),rpow_two]
    · refine ENNReal.rpow_le_rpow (lM fun x=>?_) (by norm_num)
      rw [oRp (nN _) (by norm_num),rpow_two]
  have hu2_le:∫⁻ x in A,oR (‖u x‖^2) ≤ oR (5*R^2*∫ x:R3,‖u x‖^2 / (‖x‖^2+1)):=by
    rw [oRm (by positivity),oFi hu_int (oF fun _=>by positivity),← lCM _ _ oNt]
    refine (sLM hA_m fun x hx=>?_).trans (setLIntegral_le_lintegral A _)
    rw [← oRm (by positivity)]
    refine oRl ?_
    have hx2:‖x‖^2+1 ≤ 5*R^2:=by nlinarith only [hx.2,hR,nN x]
    have hpos:0 < ‖x‖^2+1:=by positivity
    rw [mul_div_assoc',le_div_iff₀ hpos]
    nlinarith only [hx2,sN ‖u x‖]
  have hu2_half:(∫⁻ x in A,oR (‖u x‖^2))^(1 / 2:ℝ) ≤ oR (Real.sqrt (5*∫ x:R3,‖u x‖^2 / (‖x‖^2+1)))*oR R:=by
    refine (ENNReal.rpow_le_rpow hu2_le (by norm_num:(0:ℝ) ≤ 1 / 2)).trans_eq ?_
    have hint_nn:0 ≤ ∫ x:R3,‖u x‖^2 / (‖x‖^2+1):=iN fun _=>by positivity
    rw [oRp (by positivity) (by norm_num),← Real.sqrt_eq_rpow,← oRm (Real.sqrt_nonneg _)]
    congr 1
    rw [show 5*R^2*∫ x:R3,‖u x‖^2 / (‖x‖^2+1) =
        (5*∫ x:R3,‖u x‖^2 / (‖x‖^2+1))*R^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by linarith only [hR])]
  have hg_le:(∫⁻ x in A,oR (‖g x‖^2))^(1 / 2:ℝ) ≤ (∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖g x‖^2))^(1 / 2:ℝ) :=
    ENNReal.rpow_le_rpow (lintegral_mono_set fun _ hx=>hx.1) (by norm_num)
  calc ∫⁻ x in A,oR (‖g x‖*‖u x‖)
      ≤ _:=hcs
    _ ≤ (∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖g x‖^2))^(1 / 2:ℝ) *
        (oR (Real.sqrt (5*∫ x:R3,‖u x‖^2 / (‖x‖^2+1)))*oR R) :=
        mul_le_mul' hg_le hu2_half
    _=_:=by ring
def w9 {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t R σ:ℝ):ℂ :=
 ∫ x:R3,(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x)*s.u σ x
def we {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t R σ:ℝ):ℂ :=
 ∑ j:Fin 3,∫ x:R3,((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (σ - t) x))*s.u σ x
def wH {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t R σ:ℝ):ℂ :=
 ∫ x:R3,(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)
lemma zx {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {R:ℝ} (hR:0 < R) :
  ContinuousOn (w9 s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (fun p:ℝ × R3=>q3 ψ (p.1 - t) p.2) :=
  (qD ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine qK hR (H:=fun σ x=>(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x)*s.u σ x) ?_ ?_
 ·exact (((continuous_ofReal.comp ((qm R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx;rw [qv hR hx.le,Complex.ofReal_zero,zero_mul,zero_mul]
lemma wN {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {R:ℝ} (hR:0 < R) :
  ContinuousOn (wH s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (fun p:ℝ × R3=>q3 ψ (p.1 - t) p.2) :=
  (qD ψ).comp ((cFst.sub cC).prodMk cSnd)
 have hcont_u:=s.smooth.continuousOn
 refine qK hR (H:=fun σ x=>(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)) ?_ ?_
 ·exact (((continuous_ofReal.comp ((qm R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul
   (((continuous_ofReal.comp_continuousOn hcont_u.norm).pow 4).mul hcont_u)
 ·intro σ _ x hx;rw [qv hR hx.le,Complex.ofReal_zero,zero_mul,zero_mul]
lemma wF {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {R:ℝ} (hR:0 < R) :
  ContinuousOn (we s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (fun p:ℝ × R3=>q3 ψ (p.1 - t) p.2) :=
  (qD ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine continuousOn_finsetSum _ fun j _=>?_
 have hD1:Continuous (fun p:ℝ × R3=>q5 ψ j (p.1 - t) p.2) :=
  (wq ψ j).comp ((cFst.sub cC).prodMk cSnd)
 refine qK hR (H:=fun σ x=>((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (σ - t) x))*s.u σ x) ?_ ?_
 ·exact ((((continuous_ofReal.comp ((z1 R j).comp cSnd)).mul
   (cCC.comp hφ)).add
   ((cC.mul (continuous_ofReal.comp ((z2 R j).comp cSnd))).mul
    (cCC.comp hD1))).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx
  have h0:=qQ hR j (Or.inr hx)
  change qw R j x=0∧qX R j x=0 at h0
  rw [h0.1,h0.2];simp
lemma ze {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {R:ℝ} (hR:0 < R) {τ:ℝ} (hτ:τ ∈ Ioo (-l) l) :
  HasDerivAt (w9 s ψ t R)
   (∫ x:R3,(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (τ - t) x)*s.u τ x +starRingEnd ℂ (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) τ:=by
 have hτ_icc:τ ∈ Icc (-l) l:=Ioo_subset_Icc_self hτ
 set ε:ℝ:=min (τ - (-l)) (l - τ) / 2
 have hε_pos:0 < ε:=by
  dsimp only [ε];have h1:0 < τ - (-l):=by linarith [hτ.1]
  have h2:0 < l - τ:=by linarith [hτ.2]
  linarith [lt_min h1 h2]
 have hIcc_sub_Ioo:Icc (τ - ε) (τ+ε) ⊆ Ioo (-l) l:=fun σ hσ=>by
  have h1:ε ≤ (τ - (-l)) / 2:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have h2:ε ≤ (l - τ) / 2:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  exact ⟨by linarith [hσ.1,hτ.1],by linarith [hσ.2,hτ.2]⟩
 have hball_sub_Icc:Metric.ball τ ε ⊆ Icc (τ - ε) (τ+ε):=fun σ hσ=>by
  rw [mem_ball,Real.dist_eq,abs_lt] at hσ
  exact ⟨by linarith,by linarith⟩
 have hopen_prod:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set R3)):=isOpen_Ioo.prod isOpen_univ
 have hu_cd_open:ContDiffOn ℝ 2 (uncurry s.u) (Ioo (-l) l ×ˢ univ) :=
  (s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (prod_mono_left Ioo_subset_Icc_self)
 have hu_fd_cont:ContinuousOn (fun p:ℝ × R3=>fderiv ℝ (uncurry s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=by
  have hcd1:ContDiffOn ℝ 1 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=hu_cd_open.of_le (by norm_num)
  have h1:ContinuousOn (fderiv ℝ (uncurry s.u)) (Ioo (-l) l ×ˢ univ) :=
   (hcd1.continuousOn_fderivWithin hopen_prod.uniqueDiffOn (by simp)).congr fun p hp =>
    (fderivWithin_of_isOpen hopen_prod hp).symm
  exact h1.clm_apply continuousOn_const
 have hu_hasDeriv:∀ σ ∈ Ioo (-l) l,∀ x:R3,HasDerivAt (fun r:ℝ=>s.u r x) (fderiv ℝ (uncurry s.u) (σ,x) (1,0)) σ:=fun σ hσ x=>by
  have hdiff:DifferentiableAt ℝ (uncurry s.u) (σ,x) :=
   (hu_cd_open.differentiableOn (by norm_num)).differentiableAt
    (hopen_prod.mem_nhds ⟨hσ,mem_univ x⟩)
  exact hdiff.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ x))
 let K:Set (ℝ × R3):=Icc (τ - ε) (τ+ε) ×ˢ closedBall (0:R3) (2*R)
 have hK_comp:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
 have hK_sub:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono hIcc_sub_Ioo (subset_univ _)
 obtain ⟨Bu,hBu⟩:=hK_comp.exists_bound_of_continuousOn (hu_cd_open.continuousOn.mono hK_sub)
 obtain ⟨But,hBut⟩:=hK_comp.exists_bound_of_continuousOn (hu_fd_cont.mono hK_sub)
 have hφ_cont:Continuous (fun p:ℝ × R3=>q3 ψ (p.1 - t) p.2) :=
  (qD ψ).comp ((cFst.sub cC).prodMk cSnd)
 have hφt_cont:Continuous (fun p:ℝ × R3=>qj ψ (p.1 - t) p.2) :=
  (wp ψ).comp ((cFst.sub cC).prodMk cSnd)
 obtain ⟨Bφ,hBφ⟩:=hK_comp.exists_bound_of_continuousOn hφ_cont.continuousOn
 obtain ⟨Bφt,hBφt⟩:=hK_comp.exists_bound_of_continuousOn hφt_cont.continuousOn
 set M0:ℝ:=max Bφt 0*max Bu 0+max Bφ 0*max But 0
 have hdom_int:Integrable ((closedBall (0:R3) (2*R)).indicator (fun _=>M0)) volume :=
  (iiIff mCB).mpr
   (iOC (hs:=measure_closedBall_lt_top.ne))
 have hdiff_int:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=τ) (s:=Metric.ball τ ε) (ball_mem_nhds τ hε_pos) (F:=fun σ x=>(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (σ - t) x)*s.u σ x) (F':=fun σ x=>(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (σ - t) x)*s.u σ x +starRingEnd ℂ (q3 ψ (σ - t) x)*fderiv ℝ (uncurry s.u) (σ,x) (1,0)))
  (bound:=(closedBall (0:R3) (2*R)).indicator (fun _=>M0))
  (Filter.eventually_of_mem (ball_mem_nhds τ hε_pos) fun σ hσ=>by
   have hσ_icc:σ ∈ Icc (-l) l:=Ioo_subset_Icc_self (hIcc_sub_Ioo (hball_sub_Icc hσ))
   obtain ⟨f,hf⟩:=s.schwartz σ hσ_icc;rw [hf]
   have h1:Continuous (q3 ψ (σ - t)):=qr ψ (σ - t)
   exact (((continuous_ofReal.comp (qm R).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  (by
   obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw [hf]
   have h1:Continuous (q3 ψ (τ - t)):=qr ψ (τ - t)
   exact (((continuous_ofReal.comp (qm R).continuous).mul (cCC.comp h1)).mul f.continuous).integrable_of_hasCompactSupport ((((qU hR).comp_left Complex.ofReal_zero).mul_right).mul_right))
  (by
   have h1:Continuous (q3 ψ (τ - t)):=qr ψ (τ - t)
   have h2:Continuous (qj ψ (τ - t)):=wU ψ (τ - t)
   have h3:Continuous (fun x=>s.u τ x):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw [hf];exact f.continuous
   have h4:Continuous (fun x=>fderiv ℝ (uncurry s.u) (τ,x) (1,0)) :=
    continuous_iff_continuousAt.mpr fun x =>
     (hu_fd_cont.continuousAt (hopen_prod.mem_nhds ⟨hτ,mem_univ x⟩)).comp
      (cC.prodMk cId).continuousAt
   exact ((continuous_ofReal.comp (qm R).continuous).mul (((cCC.comp h2).mul h3).add ((cCC.comp h1).mul h4))).aestronglyMeasurable)
  (oF fun x σ hσ=>by
   by_cases hx:x ∈ closedBall (0:R3) (2*R)
   ·rw [iM hx]
    have hpK:(σ,x) ∈ K:=⟨hball_sub_Icc hσ,hx⟩
    rw [nM,norm_real,norm_of_nonneg (qN R x)]
    refine (mul_le_of_le_one_left (nN _) (qO R x)).trans ((nA _ _).trans ?_)
    rw [nM,nM,nCj,nCj]
    exact add_le_add (mul_le_mul ((hBφt (σ,x) hpK).trans (le_max_left _ _)) ((hBu (σ,x) hpK).trans (le_max_left _ _)) (nN _) (le_max_right _ _)) (mul_le_mul ((hBφ (σ,x) hpK).trans (le_max_left _ _)) ((hBut (σ,x) hpK).trans (le_max_left _ _)) (nN _) (le_max_right _ _))
   ·rw [iNM hx]
    have hgt:2*R ≤ ‖x‖:=by
     have:¬ ‖x‖ ≤ 2*R:=by simpa [mem_closedBall,dZR] using hx
     linarith
    rw [qv hR hgt,Complex.ofReal_zero,zero_mul,norm_zero])
  hdom_int
  (oF fun x σ hσ=>by
   have hσ_ioo:σ ∈ Ioo (-l) l:=hIcc_sub_Ioo (hball_sub_Icc hσ)
   have hφ_der:HasDerivAt (fun r:ℝ=>starRingEnd ℂ (q3 ψ (r - t) x)) (starRingEnd ℂ (qj ψ (σ - t) x)) σ:=by
    have hsub:HasDerivAt (fun r:ℝ=>r - t) 1 σ:=(hasDerivAt_id σ).sub_const t
    have h1:HasDerivAt (fun r:ℝ=>q3 ψ (r - t) x) (qj ψ (σ - t) x) σ:=by
     simpa [Function.comp_def] using (z4 ψ (σ - t) x).scomp σ hsub
    simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt σ h1
   have hprod:=(hφ_der.mul (hu_hasDeriv σ hσ_ioo x)).const_mul (q9 R x:ℂ)
   exact hprod.congr_of_eventuallyEq (oF fun r=>by simp [Pi.mul_apply,mul_assoc]))
 have heq:(∫ x:R3,(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (τ - t) x)*s.u τ x +starRingEnd ℂ (q3 ψ (τ - t) x)*fderiv ℝ (uncurry s.u) (τ,x) (1,0))) =
   ∫ x:R3,(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (τ - t) x)*s.u τ x +starRingEnd ℂ (q3 ψ (τ - t) x)*deriv (s.u · x) τ) :=
  iCA (oF fun x=>by dsimp only;rw [(hu_hasDeriv τ hτ x).deriv])
 rw [← heq]
 exact hdiff_int.2
lemma zM {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {R:ℝ} (hR:0 < R) {τ:ℝ} (hτ:τ ∈ Icc (-l) l) :
  (∫ x:R3,(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (τ - t) x)*s.u τ x +starRingEnd ℂ (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) =
  Complex.I*we s ψ t R τ - Complex.I*wH s ψ t R τ:=by
 obtain ⟨f,hf⟩:=s.schwartz τ hτ
 have hu_cd2:ContDiff ℝ 2 (s.u τ):=by rw [hf];exact f.smooth 2
 have hu_cont:Continuous (s.u τ):=hu_cd2.continuous
 let g:R3→ℂ:=fun x=>(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x)
 have hg_cd2:ContDiff ℝ 2 g :=
  (Complex.ofRealCLM.contDiff.comp (qm R)).mul
   (Complex.conjCLE.contDiff.comp (zp ψ (τ - t)))
 have hg_supp:HasCompactSupport g :=
  ((qU hR).comp_left Complex.ofReal_zero).mul_right
 have hdt_u:∀ x:R3,deriv (s.u · x) τ =
   Complex.I*Δ (s.u τ) x - Complex.I*(‖s.u τ x‖^4*s.u τ x):=fun x=>by
  have hmul:=congrArg (fun z:ℂ=>-Complex.I*z) (s.solution τ hτ x)
  simp only [mul_add,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul] at hmul
  linear_combination hmul
 have hdt_φ:∀ x:R3,starRingEnd ℂ (qj ψ (τ - t) x) =
   -Complex.I*∑ j:Fin 3,starRingEnd ℂ (qp ψ j (τ - t) x):=fun x=>by
  rw [wJ,map_mul,Complex.conj_I,map_sum]
 have hpt_rewrite:∀ x:R3,(q9 R x:ℂ) *(starRingEnd ℂ (qj ψ (τ - t) x)*s.u τ x +starRingEnd ℂ (q3 ψ (τ - t) x)*deriv (s.u · x) τ) =
   Complex.I*(∑ j:Fin 3,(g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x)) -
   Complex.I*((q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) *(‖s.u τ x‖^4*s.u τ x)):=fun x=>by
  rw [hdt_u x,hdt_φ x,wC hu_cd2 x]
  have hsum_eq:(q9 R x:ℂ)*(-Complex.I*∑ j:Fin 3,starRingEnd ℂ (qp ψ j (τ - t) x))*s.u τ x +(q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) *(Complex.I*∑ j:Fin 3,deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0) =
    Complex.I*∑ j:Fin 3,(g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x):=by
   simp only [g,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub]
   rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun j _=>by ring
  linear_combination hsum_eq
 have hD2_c:∀ j:Fin 3,Continuous (fun x=>qp ψ j (τ - t) x):=fun j=>by
  let Fψ:SchwartzMap R3 ℂ:=𝓕 ψ
  have hdom:Integrable (fun ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4*π^2)
  refine continuous_of_dominated (bound:=fun ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ hdom ?_
  ·intro x
   have hcξ:Continuous (fun ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) :=
    continuous_ofReal.comp ((cC.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
   exact ((continuous_fourierChar.comp (cId.inner cC)).smul ((hcξ.mul (qe (τ - t))).mul Fψ.continuous)).aestronglyMeasurable
  ·intro x
   exact oF fun ξ=>by
    simp only [cSmd,nM,qd,qf,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg]
    rw [abs_of_nonneg (by positivity),mul_assoc]
    have hle:(ξ j)^2 ≤ ‖ξ‖^2:=by
     have h1:|ξ j| ≤ ‖ξ‖:=by simpa [norm_eq_abs] using PiLp.norm_apply_le (p:=2) ξ j
     nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
    exact mL (mR hle (nN _)) (by positivity)
  ·exact oF fun ξ =>
    (continuous_fourierChar.comp (cC.inner cId)).smul cC
 have hd2_eq:∀ (f0:R3→ℂ),ContDiff ℝ 2 f0→∀ (j:Fin 3) (x:R3),deriv (fun a:ℝ=>deriv (fun b:ℝ=>f0 ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 =
   fderiv ℝ (fun y=>fderiv ℝ f0 y (single j (1:ℝ))) x (single j (1:ℝ)) :=
  fun f0 hf0 j x=>by
   set v:R3:=single j (1:ℝ)
   have hd1:∀ y:R3,deriv (fun b:ℝ=>f0 (y+b • v)) 0=fderiv ℝ f0 y v:=fun y=>by
    have hline:HasDerivAt (fun b:ℝ=>y+b • v) v 0:=by
     simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add y
    have hfd:HasFDerivAt f0 (fderiv ℝ f0 y) (y+(0:ℝ) • v):=by
     rw [zero_smul,add_zero];exact (hf0.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).deriv
   simp_rw [hd1]
   have hline:HasDerivAt (fun a:ℝ=>x+a • v) v 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
   have hcd1:=qh hf0 v
   have hfd:HasFDerivAt (fun y=>fderiv ℝ f0 y v) (fderiv ℝ (fun y=>fderiv ℝ f0 y v) x) (x+(0:ℝ) • v):=by
    rw [zero_smul,add_zero];exact (hcd1.differentiable (by simp) x).hasFDerivAt
   exact (hfd.comp_hasDerivAt 0 hline).deriv
 have hint_A:∀ j:Fin 3,Integrable (fun x:R3 =>
   g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0) volume:=fun j=>by
  simp_rw [hd2_eq (s.u τ) hu_cd2 j]
  exact (hg_cd2.continuous.mul (((qh hu_cd2 _).continuous_fderiv (by simp)).clm_apply
   cC)).integrable_of_hasCompactSupport hg_supp.mul_right
 have hint_B:∀ j:Fin 3,Integrable (fun x:R3 =>
   (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x) volume:=fun j =>
  (((continuous_ofReal.comp (qm R).continuous).mul
   (cCC.comp (hD2_c j))).mul hu_cont).integrable_of_hasCompactSupport
    ((((qU hR).comp_left Complex.ofReal_zero).mul_right).mul_right)
 have hint_N:Integrable (fun x:R3 =>
   (q9 R x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x)) volume :=
  (hg_cd2.continuous.mul (((continuous_ofReal.comp hu_cont.norm).pow 4).mul hu_cont)).integrable_of_hasCompactSupport
   hg_supp.mul_right
 have hint_sum:Integrable (fun x:R3=>∑ j:Fin 3,(g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x)) volume :=
  integrable_finsetSum _ fun j _=>(hint_A j).sub (hint_B j)
 rw [iCA (oF hpt_rewrite),integral_sub (hint_sum.const_mul Complex.I) (hint_N.const_mul Complex.I),iCM,iCM]
 have hsum_int:∫ x:R3,∑ j:Fin 3,(g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x) =
   ∑ j:Fin 3,∫ x:R3,(g x*deriv (fun a:ℝ=>deriv (fun b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
    (q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x)*s.u τ x) :=
  integral_finsetSum Finset.univ fun j _=>(hint_A j).sub (hint_B j)
 rw [hsum_int]
 congr 2
 refine Finset.sum_congr rfl fun j _=>?_
 rw [integral_sub (hint_A j) (hint_B j),zL hg_cd2 hg_supp hu_cd2 j]
 set v:R3:=single j (1:ℝ)
 have hχ_d1:∀ y:R3,HasDerivAt (fun b:ℝ=>(q9 R (y+b • v):ℂ)) ((qw R j y:ℝ):ℂ) 0:=fun y=>by
  have hline:HasDerivAt (fun b:ℝ=>y+b • v) v 0:=by
   simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) y) (y+(0:ℝ) • v):=by
   rw [zero_smul,add_zero];exact ((qm R).differentiable (by norm_num) y).hasFDerivAt
  have hreal:=hfd.comp_hasDerivAt 0 hline
  have hd:fderiv ℝ (q9 R) y v=qw R j y:=(za R j y).symm
  rw [hd] at hreal
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
 have hg_d1:∀ y:R3,deriv (fun b:ℝ=>g (y+b • v)) 0 = (qw R j y:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) y) +(q9 R y:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) y):=fun y=>by
  have hφ_d1:HasDerivAt (fun b:ℝ=>starRingEnd ℂ (q3 ψ (τ - t) (y+b • v))) (starRingEnd ℂ (q5 ψ j (τ - t) y)) 0 :=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (w7 ψ j (τ - t) y)
  have hd:=((hχ_d1 y).mul hφ_d1).deriv
  change deriv (fun b:ℝ=>g (y+b • v)) 0=_ at hd
  simpa only [zero_smul,add_zero] using hd
 have hg_d2:∀ x:R3,deriv (fun a:ℝ=>deriv (fun b:ℝ=>g ((x+a • v)+b • v)) 0) 0 = (qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) x) +(q9 R x:ℂ)*starRingEnd ℂ (qp ψ j (τ - t) x):=fun x=>by
  simp_rw [hg_d1]
  have hχ_d2:HasDerivAt (fun a:ℝ=>(qw R j (x+a • v):ℂ)) (qX R j x:ℂ) 0:=by
   have hline:HasDerivAt (fun a:ℝ=>x+a • v) v 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
   have hfd:HasFDerivAt (qw R j) (fderiv ℝ (qw R j) x) (x+(0:ℝ) • v):=by
    rw [zero_smul,add_zero];exact ((wn R j).differentiable (by simp) x).hasFDerivAt
   have hreal:=hfd.comp_hasDerivAt 0 hline
   have hd:fderiv ℝ (qw R j) x v=qX R j x:=(z9 R j x).symm
   rw [hd] at hreal
   exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
  have hφ_d1:HasDerivAt (fun a:ℝ=>starRingEnd ℂ (q3 ψ (τ - t) (x+a • v))) (starRingEnd ℂ (q5 ψ j (τ - t) x)) 0 :=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (w7 ψ j (τ - t) x)
  have hφ_d2:HasDerivAt (fun a:ℝ=>starRingEnd ℂ (q5 ψ j (τ - t) (x+a • v))) (starRingEnd ℂ (qp ψ j (τ - t) x)) 0 :=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wG ψ j (τ - t) x)
  have hd:=((hχ_d2.mul hφ_d1).add ((hχ_d1 x).mul hφ_d2)).deriv
  change deriv (fun a:ℝ =>
   (qw R j (x+a • v):ℂ)*starRingEnd ℂ (q3 ψ (τ - t) (x+a • v)) +
   (q9 R (x+a • v):ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) (x+a • v))) 0=_ at hd
  rw [hd];simp only [zero_smul,add_zero];ring
 have hint_g2u:Integrable (fun x:R3 =>
   deriv (fun a:ℝ=>deriv (fun b:ℝ=>g ((x+a • v)+b • v)) 0) 0*s.u τ x) volume:=by
  dsimp only [v]
  simp_rw [hd2_eq g hg_cd2 j]
  exact ((((qh hg_cd2 _).continuous_fderiv (by simp)).clm_apply cC).mul
   hu_cont).integrable_of_hasCompactSupport
   ((qi (qi hg_supp _) _).mul_right)
 rw [← integral_sub hint_g2u (hint_B j)]
 refine iCA (oF fun x=>?_)
 dsimp only;rw [hg_d2 x];ring
lemma zU {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) {t:ℝ} (ht:t ∈ Icc (-l) l) {R:ℝ} (hR:0 < R) :
  w9 s ψ t R t - w9 s ψ t R 0 =
   Complex.I*(∫ τ in (0:ℝ)..t,we s ψ t R τ) -
   Complex.I*(∫ τ in (0:ℝ)..t,wH s ψ t R τ):=by
 have h0_icc:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hF_cont:=zx s ψ t hR
 have hErr_int:IntervalIntegrable (we s ψ t R) volume 0 t :=
  ((wF s ψ t hR).mono (Set.uIcc_subset_Icc h0_icc ht)).intervalIntegrable
 have hN_int:IntervalIntegrable (wH s ψ t R) volume 0 t :=
  ((wN s ψ t hR).mono (Set.uIcc_subset_Icc h0_icc ht)).intervalIntegrable
 have hder:∀ τ ∈ Ioo (-l) l,HasDerivAt (w9 s ψ t R) (Complex.I*we s ψ t R τ - Complex.I*wH s ψ t R τ) τ:=fun τ hτ=>by
  rw [← zM s ψ t hR (Ioo_subset_Icc_self hτ)]
  exact ze s ψ t hR hτ
 have hftc:∫ τ in (0:ℝ)..t,(Complex.I*we s ψ t R τ - Complex.I*wH s ψ t R τ) =
   w9 s ψ t R t - w9 s ψ t R 0:=by
  rcases le_total 0 t with hle | hle
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (hF_cont.mono (Icc_subset_Icc h0_icc.1 ht.2))
    (fun τ hτ=>hder τ ⟨by linarith [hτ.1,ht.1,ht.2],by linarith [hτ.2,ht.2]⟩)
    ((hErr_int.const_mul Complex.I).sub (hN_int.const_mul Complex.I))
  ·rw [intervalIntegral.integral_symm]
   have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hF_cont.mono (Icc_subset_Icc ht.1 h0_icc.2)) (fun τ hτ=>hder τ ⟨by linarith [hτ.1,ht.1],by linarith [hτ.2,ht.1,ht.2]⟩) (((hErr_int.const_mul Complex.I).sub (hN_int.const_mul Complex.I)).symm)
   rw [h1];ring
 rw [← hftc,intervalIntegral.integral_sub (hErr_int.const_mul Complex.I) (hN_int.const_mul Complex.I),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zi {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {σ:ℝ} (hσ:σ ∈ Icc (-l) l) :
  Tendsto (fun n:ℕ=>w9 s ψ t ((n:ℝ)+1) σ)
   atTop (𝓝 (inner ℂ (q0 (σ - t) (ψ.toLp 2 volume)) (zv s σ))):=by
 unfold w9
 have hinner:inner ℂ (q0 (σ - t) (ψ.toLp 2 volume)) (zv s σ) =
   ∫ x:R3,starRingEnd ℂ (q3 ψ (σ - t) x)*s.u σ x:=by
  rw [L2.inner_def]
  refine iCA ?_
  filter_upwards [qH ψ (σ - t),vh s hσ] with x h1 h2
  rw [h1,h2,RCLike.inner_apply,mul_comm]
 rw [hinner]
 have hdom:Integrable (fun x:R3=>‖q3 ψ (σ - t) x‖*‖s.u σ x‖) volume :=
  ((Lp.memLp (q0 (σ - t) (ψ.toLp 2 volume))).ae_eq (qH ψ (σ - t))).norm.integrable_mul
   (wM s hσ).norm
 refine tendsto_integral_of_dominated_convergence (fun x=>‖q3 ψ (σ - t) x‖*‖s.u σ x‖) (fun n=>by
   obtain ⟨f,hf⟩:=s.schwartz σ hσ;rw [hf]
   have h1:Continuous (q3 ψ (σ - t)):=qr ψ (σ - t)
   exact (((continuous_ofReal.comp (qm ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  hdom
  (fun n=>oF fun x=>by
   rw [nM,nM,norm_real,norm_of_nonneg (qN _ _),nCj]
   exact mR (mul_le_of_le_one_left (nN _) (qO _ _)) (nN _))
  (oF fun x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
   refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn=>?_⟩)
   have hle:‖x‖ ≤ (n:ℝ)+1:=by
    have:(N:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
    linarith
   dsimp only
   rw [qJ (by positivity) hle,Complex.ofReal_one,one_mul])
lemma zV {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  Tendsto (fun n:ℕ=>∫ τ in (0:ℝ)..t,wH s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))))):=by
 have h0_icc:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hNL_int_0t:IntervalIntegrable (fun τ=>q0 (-τ) (qt s τ)) volume 0 t :=
  ((qb (qG s)).mono_set (Set.uIcc_subset_Icc h0_icc ht)).intervalIntegrable
 have htarget:inner ℂ (ψ.toLp 2 volume) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))) =
   ∫ τ in (0:ℝ)..t,inner ℂ (q0 (τ - t) (ψ.toLp 2 volume)) (qt s τ):=by
  have h1:inner ℂ (ψ.toLp 2 volume) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))) =
    innerSL ℂ (q0 (-t) (ψ.toLp 2 volume)) (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ)):=by
   dsimp only [innerSL_apply_apply];rw [qZ,neg_neg]
  rw [h1,← (innerSL ℂ (q0 (-t) (ψ.toLp 2 volume))).intervalIntegral_comp_comm hNL_int_0t]
  refine intervalIntegral.integral_congr fun τ _=>?_
  dsimp only [innerSL_apply_apply]
  rw [← qZ τ,qz,show τ+-t=τ - t by ring]
 rw [htarget]
 have hint_dom:IntegrableOn (fun τ=>‖ψ.toLp 2 volume‖*‖qt s τ‖) (Icc (-l) l) volume :=
  (qG s).norm.const_mul ‖ψ.toLp 2 volume‖
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun τ=>‖ψ.toLp 2 volume‖*‖qt s τ‖) (oF fun n =>
   ((wN s ψ t (by positivity:(0:ℝ) < (n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h0_icc ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF fun n=>oF fun τ hτ=>by
   have hτ_icc:τ ∈ Icc (-l) l:=Set.uIcc_subset_Icc h0_icc ht (Set.uIoc_subset_uIcc hτ)
   have hmem_φ:MemLp (q3 ψ (τ - t)) 2 volume :=
    (Lp.memLp _).ae_eq (qH ψ (τ - t))
   have hmem_nl:MemLp (fun x=>‖s.u τ x‖^4*s.u τ x) 2 volume:=qy s hτ_icc
   have h1:‖wH s ψ t ((n:ℝ)+1) τ‖ ≤
     ∫ x:R3,‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖:=by
    refine (nIL _).trans (iMN (oF fun _=>nN _) (hmem_φ.norm.integrable_mul hmem_nl.norm) (oF fun x=>by
      dsimp only
      rw [nM,nM,norm_real,norm_of_nonneg (qN _ _),nCj]
      exact mR (mul_le_of_le_one_left (nN _) (qO _ _)) (nN _)))
   have hcs:∫ x:R3,‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖ ≤
     ‖ψ.toLp 2 volume‖*‖qt s τ‖:=by
    have hconj:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj (oF fun _=>nN _) (oF fun _=>nN _) (by rw [ENNReal.ofReal_ofNat];exact hmem_φ.norm) (by rw [ENNReal.ofReal_ofNat];exact hmem_nl.norm)
    simp only [rpow_two] at h
    refine h.trans_eq ?_
    rw [(wa ψ (τ - t)).2]
    have hnl_sq:∫ x:R3,‖(‖s.u τ x‖^4:ℂ)*s.u τ x‖^2=‖qt s τ‖^2:=by
     rw [zI s hτ_icc]
     refine iCA (oF fun x=>?_)
     dsimp only
     rw [nM,norm_pow,norm_real,norm_of_nonneg (nN _)];ring
    rw [hnl_sq,← rpow_natCast ‖ψ.toLp 2 volume‖ 2,← rpow_natCast ‖qt s τ‖ 2,← rpow_mul (nN _),← rpow_mul (nN _)]
    norm_num
   exact h1.trans hcs)
  (hint_dom.mono_set (Set.uIcc_subset_Icc h0_icc ht)).intervalIntegrable
  (oF fun τ hτ=>by
   unfold wH
   have hτ_icc:τ ∈ Icc (-l) l:=Set.uIcc_subset_Icc h0_icc ht (Set.uIoc_subset_uIcc hτ)
   have hinner:inner ℂ (q0 (τ - t) (ψ.toLp 2 volume)) (qt s τ) =
     ∫ x:R3,starRingEnd ℂ (q3 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x):=by
    rw [L2.inner_def]
    refine iCA ?_
    filter_upwards [qH ψ (τ - t),zA s hτ_icc] with x h1 h2
    rw [h1,h2,RCLike.inner_apply,mul_comm]
   rw [hinner]
   have hdom:Integrable (fun x:R3=>‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖) volume :=
    ((Lp.memLp (q0 (τ - t) (ψ.toLp 2 volume))).ae_eq (qH ψ (τ - t))).norm.integrable_mul
     (qy s hτ_icc).norm
   refine tendsto_integral_of_dominated_convergence _ (fun n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw [hf]
     have h1:Continuous (q3 ψ (τ - t)):=qr ψ (τ - t)
     exact (((continuous_ofReal.comp (qm ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul (((continuous_ofReal.comp f.continuous.norm).pow 4).mul f.continuous)).aestronglyMeasurable)
    hdom
    (fun n=>oF fun x=>by
     rw [nM,nM,norm_real,norm_of_nonneg (qN _ _),nCj]
     exact mR (mul_le_of_le_one_left (nN _) (qO _ _)) (nN _))
    (oF fun x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
     refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn=>?_⟩)
     have hle:‖x‖ ≤ (n:ℝ)+1:=by
      have:(N:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only
     rw [qJ (by positivity) hle,Complex.ofReal_one,one_mul]))
lemma z5 {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) (t:ℝ) {M MH:ℝ} (hM_pos:0 < M) (hMH_nn:0 ≤ MH)
  (hMH:∀ τ ∈ Icc (-l) l,∫ x:R3,‖s.u τ x‖^2 / (‖x‖^2+1) ≤ MH)
  (hχ_bd:∀ (R:ℝ),0 < R→∀ (j:Fin 3) (x:R3),(‖x‖ < R ∨ 2*R < ‖x‖→qw R j x=0∧qX R j x=0) ∧
   |qw R j x| ≤ M / R∧|qX R j x| ≤ M / R^2)
  (hD1_int:∀ (j:Fin 3) (σ:ℝ),Integrable (fun x:R3=>‖q5 ψ j σ x‖^2) volume)
  {R:ℝ} (hR:1 ≤ R) {τ:ℝ} (hτ:τ ∈ Icc (-l) l) :
  ‖we s ψ t R τ‖ ≤
   ∑ j:Fin 3,(M / R*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH) +2*M*(∫ x in {x:R3 | R ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) *Real.sqrt (5*MH)):=by
 have hR_pos:0 < R:=by linarith only [hR]
 refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_)
 obtain ⟨f,hf⟩:=s.schwartz τ hτ
 have hu_m:AEStronglyMeasurable (s.u τ) volume:=by rw [hf];exact f.continuous.aestronglyMeasurable
 have hu_int:Integrable (fun x:R3=>‖s.u τ x‖^2 / (‖x‖^2+1)) volume:=by
  rw [hf]
  refine (f.memLp 2 volume).norm.integrable_sq.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (fun x=>(by positivity:(0:ℝ) < ‖x‖^2+1).ne')).aestronglyMeasurable (oF fun x=>by rw [rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have hφ_m:AEStronglyMeasurable (q3 ψ (τ - t)) volume :=
  (qr ψ (τ - t)).aestronglyMeasurable
 have hD1_m:AEStronglyMeasurable (q5 ψ j (τ - t)) volume :=
  (wd ψ j (τ - t)).aestronglyMeasurable
 let A:Set R3:={x:R3 | R ≤ ‖x‖∧‖x‖ ≤ 2*R}
 have hA_m:MeasurableSet A :=
  (mLe mC cN.measurable).inter
   (mLe cN.measurable mC)
 have h1:oR ‖∫ x:R3,((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) x))*s.u τ x‖ ≤ oR (M / R^2)*(∫⁻ x in A,oR (‖q3 ψ (τ - t) x‖*‖s.u τ x‖)) +oR (2*M / R)*(∫⁻ x in A,oR (‖q5 ψ j (τ - t) x‖*‖s.u τ x‖)):=by
  have hint_err:Integrable (fun x:R3 =>
    ((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) x))*s.u τ x) volume:=by
   have hc:Continuous (fun x:R3 =>
     ((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) x))*s.u τ x):=by
    have hφ_c:Continuous (q3 ψ (τ - t)):=qr ψ (τ - t)
    have hD1_c:Continuous (q5 ψ j (τ - t)):=wd ψ j (τ - t)
    have hu_c:Continuous (s.u τ):=by rw [hf];exact f.continuous
    exact (((continuous_ofReal.comp (z1 R j)).mul (cCC.comp hφ_c)).add ((cC.mul (continuous_ofReal.comp (z2 R j))).mul (cCC.comp hD1_c))).mul hu_c
   refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) fun x hx=>?_)
   by_contra hnot
   have hgt:2*R < ‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hnot
   have h0:=(hχ_bd R hR_pos j x).1 (Or.inr hgt)
   exact hx (by dsimp only;rw [h0.1,h0.2];simp)
  refine (oRl (nIL _)).trans ?_
  have hm1:AEMeasurable (fun a:R3=>oR (M / R^2) *oR (‖q3 ψ (τ - t) a‖*‖s.u τ a‖)) (volume.restrict A) :=
   aemeasurable_const.mul ((hφ_m.norm.mul hu_m.norm).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
  rw [oFi hint_err.norm (oF fun _=>nN _),← lCM _ _ oNt,← lCM _ _ oNt,← lintegral_add_left' hm1,← lInd hA_m]
  refine lM fun x=>?_
  by_cases hx:x ∈ A
  ·rw [iM hx]
   have hbd:=hχ_bd R hR_pos j x
   have hpt:‖((qX R j x:ℂ)*starRingEnd ℂ (q3 ψ (τ - t) x) +2*(qw R j x:ℂ)*starRingEnd ℂ (q5 ψ j (τ - t) x))*s.u τ x‖ ≤ (M / R^2)*(‖q3 ψ (τ - t) x‖*‖s.u τ x‖) +(2*M / R)*(‖q5 ψ j (τ - t) x‖*‖s.u τ x‖):=by
    rw [nM]
    refine (mR (nA _ _) (nN _)).trans ?_
    rw [add_mul,nM,nM,nM,norm_real,norm_real,nCj,nCj,norm_eq_abs,norm_eq_abs,Complex.norm_ofNat]
    refine add_le_add ?_ ?_
    ·rw [mul_assoc];exact mR hbd.2.2 (by positivity)
    ·have h2:2*|qw R j x| ≤ 2*M / R:=by
      have:=mL hbd.2.1 (by norm_num:(0:ℝ) ≤ 2)
      linarith [show 2*(M / R)=2*M / R by ring]
     rw [mul_assoc (2*|qw R j x|)]
     exact mR h2 (by positivity)
   refine (oRl hpt).trans_eq ?_
   rw [oRa (by positivity) (by positivity),oRm (p:=M / R^2) (by positivity),oRm (p:=2*M / R) (by positivity)]
  ·rw [iNM hx]
   have hor:‖x‖ < R ∨ 2*R < ‖x‖:=by
    simp only [A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx
   have h0:=(hχ_bd R hR_pos j x).1 hor
   rw [h0.1,h0.2];simp
 have hA_φ:=z3 hR hφ_m hu_m hu_int
 have hA_D1:=z3 hR hD1_m hu_m hu_int
 have huH_le:oR (Real.sqrt (5*∫ x:R3,‖s.u τ x‖^2 / (‖x‖^2+1))) ≤ oR (Real.sqrt (5*MH)) :=
  oRl (Real.sqrt_le_sqrt (mL (hMH τ hτ) (by norm_num)))
 have hφ_le:(∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖q3 ψ (τ - t) x‖^2))^(1 / 2:ℝ) ≤ oR ‖ψ.toLp 2 volume‖:=by
  have h2:∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖q3 ψ (τ - t) x‖^2) ≤ oR (‖ψ.toLp 2 volume‖^2):=by
   rw [← (wa ψ (τ - t)).2,oFi (wa ψ (τ - t)).1
     (oF fun _=>sN _)]
   exact setLIntegral_le_lintegral _ _
  refine (ENNReal.rpow_le_rpow h2 (by norm_num:(0:ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [oRp (sN _) (by norm_num),← rpow_natCast ‖ψ.toLp 2 volume‖ 2,← rpow_mul (nN _)]
  norm_num
 have hD1_eq:(∫⁻ x in {x:R3 | R ≤ ‖x‖},oR (‖q5 ψ j (τ - t) x‖^2))^(1 / 2:ℝ) = oR ((∫ x in {x:R3 | R ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ)):=by
  rw [← oFi (hD1_int j (τ - t)).integrableOn
   (oF fun _=>sN _),
   oRp (iN fun _=>sN _) (by norm_num)]
 have hterm1:oR (M / R^2)*(∫⁻ x in A,oR (‖q3 ψ (τ - t) x‖*‖s.u τ x‖)) ≤ oR (M / R*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH)):=by
  refine (mul_le_mul' le_rfl hA_φ).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hφ_le huH_le) le_rfl)).trans_eq ?_
  rw [← oRm (by positivity),← oRm (by positivity),← oRm (by positivity)]
  congr 1;field_simp [hR_pos.ne']
 have hterm2:oR (2*M / R)*(∫⁻ x in A,oR (‖q5 ψ j (τ - t) x‖*‖s.u τ x‖)) ≤ oR (2*M*(∫ x in {x:R3 | R ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) *Real.sqrt (5*MH)):=by
  refine (mul_le_mul' le_rfl hA_D1).trans ?_
  rw [hD1_eq]
  refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl huH_le) le_rfl)).trans_eq ?_
  rw [← oRm (by positivity),← oRm (by positivity),← oRm (by positivity)]
  congr 1;field_simp [hR_pos.ne']
 have htot:=h1.trans (add_le_add hterm1 hterm2)
 rw [← oRa (by positivity) (by positivity)] at htot
 exact (ofReal_le_ofReal_iff (by positivity)).mp htot
lemma zG {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  Tendsto (fun n:ℕ=>∫ τ in (0:ℝ)..t,we s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 0):=by
 have h0_icc:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 obtain ⟨M,hM_pos,hχ_bd⟩:=zs
 obtain ⟨MH,hMH_nn,hMH⟩:=zD s
 choose MD1 hMD1_nn hMD1 using fun j:Fin 3=>zg ψ j
 set M_D1_max:ℝ:=Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ fun j:Fin 3=>Real.sqrt (MD1 j)
 set C_dom:ℝ:=3*(M*‖ψ.toLp 2 volume‖+2*M*M_D1_max)*Real.sqrt (5*MH)
 have hpt:∀ (n:ℕ) (τ:ℝ),τ ∈ Icc (-l) l →‖we s ψ t ((n:ℝ)+1) τ‖ ≤
    ∑ j:Fin 3,(M / ((n:ℝ)+1)*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) *Real.sqrt (5*MH)):=fun n τ hτ =>
  z5 s ψ t hM_pos hMH_nn hMH hχ_bd (fun j σ=>(hMD1 j σ).1)
   (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hτ
 have h0:(0:ℂ)=∫ _τ in (0:ℝ)..t,(0:ℂ):=by simp
 rw [h0]
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>C_dom) (oF fun n =>
   ((wF s ψ t (by positivity:(0:ℝ) < (n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h0_icc ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF fun n=>oF fun τ hτ=>by
   have hτ_icc:τ ∈ Icc (-l) l:=Set.uIcc_subset_Icc h0_icc ht (Set.uIoc_subset_uIcc hτ)
   refine (hpt n τ hτ_icc).trans ?_
   have hR_ge1:(1:ℝ) ≤ (n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have hsum_le:∑ j:Fin 3,(M / ((n:ℝ)+1)*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) *Real.sqrt (5*MH)) ≤
     ∑ _j:Fin 3,((M*‖ψ.toLp 2 volume‖+2*M*M_D1_max)*Real.sqrt (5*MH)):=by
    refine Finset.sum_le_sum fun j _=>?_
    have h1:M / ((n:ℝ)+1) ≤ M:=div_le_self (by positivity) hR_ge1
    have h2:(∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) ≤ M_D1_max:=by
     have hle:∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2 ≤ MD1 j:=by
      rw [← (hMD1 j (τ - t)).2]
      exact setIntegral_le_integral (hMD1 j (τ - t)).1 (oF fun _=>sN _)
     have hr:=rLP (iN fun _=>sN _) hle (by norm_num:(0:ℝ) ≤ 1 / 2)
     rw [← Real.sqrt_eq_rpow (MD1 j)] at hr
     exact hr.trans (Finset.le_sup' (fun k:Fin 3=>Real.sqrt (MD1 k)) (Finset.mem_univ j))
    have hA:M / ((n:ℝ)+1)*‖ψ.toLp 2 volume‖ ≤ M*‖ψ.toLp 2 volume‖ :=
     mR h1 (nN _)
    have hB:2*M*(∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) ≤
      2*M*M_D1_max:=mL h2 (by positivity)
    have hC:0 ≤ Real.sqrt (5*MH):=Real.sqrt_nonneg _
    nlinarith
   exact hsum_le.trans_eq (by simp [C_dom];ring))
  intervalIntegrable_const
  (oF fun τ hτ=>by
   have hτ_icc:τ ∈ Icc (-l) l:=Set.uIcc_subset_Icc h0_icc ht (Set.uIoc_subset_uIcc hτ)
   rw [tendsto_zero_iff_norm_tendsto_zero]
   refine squeeze_zero (fun _=>nN _) (fun n=>hpt n τ hτ_icc) ?_
   have hzero:(0:ℝ)=∑ _j:Fin 3,(0:ℝ):=by simp
   rw [hzero]
   refine tendsto_finsetSum _ fun j _=>?_
   have h1:Tendsto (fun n:ℕ=>M / ((n:ℝ)+1)*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH)) atTop (𝓝 0):=by
    have hmul:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖ψ.toLp 2 volume‖*Real.sqrt (5*MH))
    rw [mul_zero] at hmul
    exact hmul.congr fun n=>by ring
   have htail:Tendsto (fun n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)
     atTop (𝓝 0):=by
    have h0':(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw [h0']
    have hrewrite:(fun n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2) = fun n:ℕ=>∫ x:R3,({x:R3 | (n:ℝ)+1 ≤ ‖x‖}).indicator (fun x=>‖q5 ψ j (τ - t) x‖^2) x:=by
     ext n;rw [iInd (mLe mC cN.measurable)]
    rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun x=>‖q5 ψ j (τ - t) x‖^2) (fun n=>(hMD1 j (τ - t)).1.aestronglyMeasurable.indicator (mLe mC cN.measurable)) (hMD1 j (τ - t)).1 (fun n=>oF fun x=>by
      rw [norm_of_nonneg (Set.indicator_nonneg (fun _ _=>sN _) _)]
      exact Set.indicator_le_self' (fun _ _=>sN _) x)
     (oF fun x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,fun n hn=>?_⟩)
      have hlt:‖x‖ < (n:ℝ)+1:=by
       have:(N:ℝ) ≤ (n:ℝ):=by exact_mod_cast hn
       linarith
      dsimp only
      exact (iNM (by simp [not_le.mpr hlt]) _).symm)
   have h2:Tendsto (fun n:ℕ=>2*M *(∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ) *Real.sqrt (5*MH)) atTop (𝓝 0):=by
    have hr:Tendsto (fun n:ℕ =>
      (∫ x in {x:R3 | (n:ℝ)+1 ≤ ‖x‖},‖q5 ψ j (τ - t) x‖^2)^(1 / 2:ℝ))
      atTop (𝓝 0):=by
     have:=(Real.continuous_sqrt.tendsto 0).comp htail
     rw [Real.sqrt_zero] at this
     exact this.congr fun n=>by dsimp only [Function.comp_apply];rw [Real.sqrt_eq_rpow]
    have hmul:=hr.const_mul (2*M*Real.sqrt (5*MH))
    rw [mul_zero] at hmul
    exact hmul.congr fun n=>by ring
   simpa using h1.add h2)
lemma vj {l:ℝ} (s:Sln l)
  (ψ:SchwartzMap R3 ℂ) {t:ℝ} (ht:t ∈ Icc (-l) l) :
  inner ℂ (ψ.toLp 2 volume) (zv s t) =
   inner ℂ (ψ.toLp 2 volume)
    (q0 t (zv s 0) - Complex.I • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))):=by
 have h0_icc:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hlhs_lim:Tendsto (fun n:ℕ =>
   w9 s ψ t ((n:ℝ)+1) t - w9 s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) (zv s t) - inner ℂ (ψ.toLp 2 volume) (q0 t (zv s 0)))):=by
  have h1:=zi s ψ t ht
  have h2:=zi s ψ t h0_icc
  rw [sub_self,vd] at h1
  rw [zero_sub,qZ,neg_neg] at h2
  exact h1.sub h2
 have hrhs_lim:Tendsto (fun n:ℕ =>
   w9 s ψ t ((n:ℝ)+1) t - w9 s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (-Complex.I*inner ℂ (ψ.toLp 2 volume)
    (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))))):=by
  have h1:=((zG s ψ ht).const_mul Complex.I).sub ((zV s ψ ht).const_mul Complex.I)
  simp only [mul_zero,zero_sub,← neg_mul] at h1
  exact h1.congr fun n=>(zU s ψ ht (by positivity)).symm
 have heq:=tendsto_nhds_unique hlhs_lim hrhs_lim
 rw [inner_sub_right,inner_smul_right]
 linear_combination heq
lemma zJ {l:ℝ} (s:Sln l)
  {t:ℝ} (ht:t ∈ Icc (-l) l) :
  zv s t=q0 t (zv s 0) -
   Complex.I • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ)):=by
 set rhs:qa:=q0 t (zv s 0) -
  Complex.I • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))
 suffices h0:zv s t - rhs=0 from sub_eq_zero.mp h0
 rw [← inner_self_eq_zero (𝕜:=ℂ)]
 have hdense:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hzero_on:∀ ψ:SchwartzMap R3 ℂ,inner ℂ (ψ.toLp 2 volume) (zv s t - rhs)=0:=fun ψ=>by
  rw [inner_sub_right,vj s ψ ht,sub_self]
 have hcont:Continuous (fun v:qa=>inner ℂ v (zv s t - rhs)) :=
  cId.inner cC
 exact congrFun (hdense.equalizer hcont cC (funext hzero_on)) (zv s t - rhs)
lemma wZ {l:ℝ} (s:Sln l)
  {t₀ t:ℝ} (ht₀:t₀ ∈ Icc (-l) l) (ht:t ∈ Icc (-l) l) :
  zv s t=q0 (t - t₀) (zv s t₀) -
   Complex.I • q0 t (∫ τ in t₀..t,q0 (-τ) (qt s τ)):=by
 have h1:=zJ s ht
 have h2:=congr_arg (q0 (t - t₀)) (zJ s ht₀)
 simp only [map_sub,map_smul,qz,sub_add_cancel] at h2
 have hint_all:IntegrableOn (fun τ=>q0 (-τ) (qt s τ)) (Icc (-l) l) volume :=
  qb (qG s)
 have h0_l:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hii':∀ a b:ℝ,a ∈ Icc (-l) l→b ∈ Icc (-l) l →IntervalIntegrable (fun τ=>q0 (-τ) (qt s τ)) volume a b:=fun a b ha hb=>by
  rcases le_total a b with hab | hba
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hint_all.mono_set (Icc_subset_Icc ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (hint_all.mono_set (Icc_subset_Icc hb.1 ha.2))).symm
 have hadj:=intervalIntegral.integral_add_adjacent_intervals (hii' 0 t₀ h0_l ht₀) (hii' t₀ t ht₀ ht)
 have hsub_int:(∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ)) - (∫ τ in (0:ℝ)..t₀,q0 (-τ) (qt s τ)) =
   ∫ τ in t₀..t,q0 (-τ) (qt s τ):=(eq_sub_of_add_eq' hadj).symm
 calc zv s t
   = q0 (t - t₀) (zv s t₀)+(zv s t - q0 (t - t₀) (zv s t₀)):=by abel
  _=q0 (t - t₀) (zv s t₀) -
     Complex.I • q0 t ((∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ)) -
      (∫ τ in (0:ℝ)..t₀,q0 (-τ) (qt s τ))):=by
    rw [h1,h2,map_sub,smul_sub];abel
  _=q0 (t - t₀) (zv s t₀) -
     Complex.I • q0 t (∫ τ in t₀..t,q0 (-τ) (qt s τ)):=by rw [hsub_int]
lemma zN {l:ℝ} (s:Sln l)
  {a t:ℝ} (ha:a ∈ Icc (-l) l) (ht:t ∈ Icc (-l) l) (hat:a ≤ t) :
  zv s t=q0 (t - a) (zv s a) -
   Complex.I • q0 t (∫ τ in Ioc a t,q0 (-τ) (qt s τ)):=by
 rw [wZ s ha ht,intervalIntegral.integral_of_le hat]
lemma zF {l:ℝ} (s:Sln l)
  {t b:ℝ} (ht:t ∈ Icc (-l) l) (hb:b ∈ Icc (-l) l) (htb:t ≤ b) :
  zv s t=q0 (t - b) (zv s b) +Complex.I • q0 t (∫ τ in Ioc t b,q0 (-τ) (qt s τ)):=by
 rw [wZ s hb ht,intervalIntegral.integral_symm,intervalIntegral.integral_of_le htb,map_neg,smul_neg,sub_neg_eq_add]
lemma qC (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C) (f:qa) :
    MemLp (fun ξ=>m ξ*(f:R3→ℂ) ξ) 2 volume:=by
  have hC0:0 ≤ max C 0:=le_max_right _ _
  refine ((Lp.memLp f).norm.const_mul (max C 0)).mono' (hm_meas.mul (Lp.memLp f).aestronglyMeasurable) (oF fun ξ=>?_)
  rw [nM]
  exact mR ((hm_bd ξ).trans (le_max_left _ _)) (nN _)
def wV (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C):qa →L[ℂ] qa :=
  LinearMap.mkContinuous
    { toFun:=fun f=>(qC m hm_meas hm_bd f).toLp (fun ξ=>m ξ*(f:R3→ℂ) ξ)
      map_add':=fun f g=>by
        apply Lp.ext
        filter_upwards [(qC m hm_meas hm_bd (f+g)).coeFn_toLp,(qC m hm_meas hm_bd f).coeFn_toLp,(qC m hm_meas hm_bd g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qC m hm_meas hm_bd f).toLp _) ((qC m hm_meas hm_bd g).toLp _)]
          with ξ h1 h2 h3 h4 h5
        rw [h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply];ring
      map_smul':=fun c f=>by
        apply Lp.ext
        filter_upwards [(qC m hm_meas hm_bd (c • f)).coeFn_toLp,(qC m hm_meas hm_bd f).coeFn_toLp,Lp.coeFn_smul c f,Lp.coeFn_smul c ((qC m hm_meas hm_bd f).toLp _)] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring }
    (max C 0)
    (fun f=>by
      have hC0:0 ≤ max C 0:=le_max_right _ _
      dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
      rw [Lp.norm_def,Lp.norm_def]
      have hle:eLpNorm ((qC m hm_meas hm_bd f).toLp (fun ξ=>m ξ*(f:R3→ℂ) ξ):R3→ℂ) 2 volume ≤ oR (max C 0)*eLpNorm (f:R3→ℂ) 2 volume:=by
        rw [eLpNorm_congr_ae (qC m hm_meas hm_bd f).coeFn_toLp]
        calc eLpNorm (fun ξ=>m ξ*(f:R3→ℂ) ξ) 2 volume
            ≤ eLpNorm (fun ξ=>(max C 0:ℝ) • (f:R3→ℂ) ξ) 2 volume :=
              eLpNorm_mono_ae (oF fun ξ=>by
                rw [nM,norm_smul,rN hC0]
                exact mR ((hm_bd ξ).trans (le_max_left _ _)) (nN _))
          _=oR (max C 0)*eLpNorm (f:R3→ℂ) 2 volume:=by
              have hsm:=eLpNorm_const_smul (max C 0) (f:R3→ℂ) 2 volume
              rw [Real.enorm_eq_ofReal hC0] at hsm;exact hsm
      calc (eLpNorm _ 2 volume).toReal
          ≤ (oR (max C 0)*eLpNorm (f:R3→ℂ) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top oNt (Lp.eLpNorm_ne_top f)) hle
        _=max C 0*(eLpNorm (f:R3→ℂ) 2 volume).toReal:=by
            rw [ENNReal.toReal_mul,toR hC0])
lemma wg (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C) (f:qa) :
    ((wV m hm_meas hm_bd f:qa):R3→ℂ) =ᵐ[volume] fun ξ=>m ξ*(f:R3→ℂ) ξ :=
  (qC m hm_meas hm_bd f).coeFn_toLp
def w5 (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C):qa →L[ℂ] qa :=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp
    (wV m hm_meas hm_bd)).comp
    (FT).toLinearIsometry.toContinuousLinearMap
lemma qF (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C) (f:qa) :
    w5 m hm_meas hm_bd f =
      (FT).symm (wV m hm_meas hm_bd (FT f)):=rfl
lemma qV (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C) (t:ℝ) (f:qa) :
    w5 m hm_meas hm_bd (q0 t f)=q0 t (w5 m hm_meas hm_bd f):=by
  rw [qF,qF]
  change (FT).symm
      (wV m hm_meas hm_bd ((FT)
        ((FT).symm (qc t (FT f))))) =
    (FT).symm
      (qc t ((FT)
        ((FT).symm (wV m hm_meas hm_bd (FT f)))))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply Lp.ext
  filter_upwards [wg m hm_meas hm_bd _,wg m hm_meas hm_bd _,qk t _,qk t _] with ξ h1 h2 h3 h4
  rw [h1,h4,h3,h2];ring
lemma wA (m:R3→ℂ) {C:ℝ} (hm_meas:AEStronglyMeasurable m volume)
    (hm_bd:∀ ξ:R3,‖m ξ‖ ≤ C) (f:SchwartzMap R3 ℂ) :
    ((w5 m hm_meas hm_bd (f.toLp 2 volume):qa):R3→ℂ) =ᵐ[volume]
      fourierInv (fun ξ=>m ξ*fourier (f:R3→ℂ) ξ):=by
  set Ff:SchwartzMap R3 ℂ:=fourier f
  have hC0:0 ≤ max C 0:=le_max_right _ _
  have hg_mem:MemLp (fun ξ=>m ξ*(Ff:R3→ℂ) ξ) 2 volume:=by
    refine ((Ff.memLp 2 volume).norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF fun ξ=>?_)
    rw [nM]
    exact mR ((hm_bd ξ).trans (le_max_left _ _)) (nN _)
  have hg_int:Integrable (fun ξ=>m ξ*(Ff:R3→ℂ) ξ) volume:=by
    refine (Ff.integrable.norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF fun ξ=>?_)
    rw [nM]
    exact mR ((hm_bd ξ).trans (le_max_left _ _)) (nN _)
  have hM_eq:w5 m hm_meas hm_bd (f.toLp 2 volume) = (FT).symm (hg_mem.toLp (fun ξ=>m ξ*(Ff:R3→ℂ) ξ)):=by
    rw [qF]
    congr 1
    apply Lp.ext
    have hFlp:((FT (f.toLp 2 volume):qa):R3→ℂ) =ᵐ[volume] (Ff:R3→ℂ):=by
      have h1:=qI f.integrable (f.memLp 2 volume)
      exact h1
    filter_upwards [wg m hm_meas hm_bd _,hg_mem.coeFn_toLp,hFlp] with ξ h1 h2 h3
    rw [h1,h2,h3]
  rw [hM_eq]
  exact qo hg_int hg_mem
end WeakDuhamel
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open Metric
section DoubleDuhamelProp32
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
lemma zh {v a b c d:qa} (h1:v=a+b) (h2:v=c+d) :
  ‖v‖^2 ≤ ‖a‖^2+‖c‖^2+2*‖⟪b,d⟫_ℂ‖:=by
 have hb:b=v - a:=eq_sub_of_add_eq' h1.symm
 have hd:d=v - c:=eq_sub_of_add_eq' h2.symm
 have hnn:0 ≤ ‖v - (a+c)‖^2:=sN _
 have hexp1:‖v - (a+c)‖^2 =
   ‖v‖^2 - 2*(⟪v,a⟫_ℂ).re - 2*(⟪v,c⟫_ℂ).re+‖a‖^2+‖c‖^2+2*(⟪a,c⟫_ℂ).re:=by
  rw [norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_add_right]
  simp only [RCLike.re_eq_complex_re,Complex.add_re];ring
 have hexp2:(⟪b,d⟫_ℂ).re=‖v‖^2 - (⟪v,a⟫_ℂ).re - (⟪v,c⟫_ℂ).re+(⟪a,c⟫_ℂ).re:=by
  rw [hb,hd,inner_sub_left,inner_sub_right,inner_sub_right,inner_self_eq_norm_sq_to_K]
  have hsym:(⟪a,v⟫_ℂ).re=(⟪v,a⟫_ℂ).re:=by
   rw [← inner_conj_symm,Complex.conj_re]
  have hvre:(((‖v‖:ℂ)^2)).re=‖v‖^2:=by
   rw [← Complex.ofReal_pow,Complex.ofReal_re]
  simp only [Complex.sub_re,RCLike.ofReal_eq_complex_ofReal,hvre,hsym];ring
 have hre_le:(⟪b,d⟫_ℂ).re ≤ ‖⟪b,d⟫_ℂ‖:=Complex.re_le_norm _
 linarith only [hnn,hexp1,hexp2,hre_le]
lemma zd {ρ s' τ':ℝ} (hρ:0 < ρ) (hs':0 < s') (hτ':0 < τ')
  (x:R3) {u v:qa} (hu1:Integrable (u:R3→ℂ) volume) (hv1:Integrable (v:R3→ℂ) volume) :
  ‖∫ y:R3,((Real.exp (-‖y - x‖^2 / (2*ρ^2)):ℝ):ℂ) *starRingEnd ℂ ((q0 s' u:R3→ℂ) y)*(q0 (-τ') v:R3→ℂ) y‖ ≤
   (4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *(4*(s' / ρ^2)^2*(τ' / ρ^2)^2+(s' / ρ^2+τ' / ρ^2)^2)^(-(3 / 4:ℝ)) *(∫ z:R3,‖(u:R3→ℂ) z‖)*(∫ z':R3,‖(v:R3→ℂ) z'‖):=by
 have hu_conv:=wv hs'.ne' hu1 (Lp.memLp u)
 have hv_conv:=wv (neg_ne_zero.mpr hτ'.ne') hv1 (Lp.memLp v)
 rw [Lp.toLp_coeFn] at hu_conv hv_conv
 set cs:ℂ:=((π:ℂ) / (((4*π^2:ℝ):ℂ)*((s':ℂ)*Complex.I)))^((3:ℂ) / 2)
 set cτ:ℂ:=((π:ℂ) / (((4*π^2:ℝ):ℂ)*(((-τ':ℝ):ℂ)*Complex.I)))^((3:ℂ) / 2)
 have hcs_norm:‖cs‖=(4*π*s')^(-(3 / 2:ℝ)):=by
  dsimp only [cs]
  have hne:(π:ℂ) / (((4*π^2:ℝ):ℂ)*((s':ℂ)*Complex.I)) ≠ 0 :=
   div_ne_zero (cNZ.mpr pi_ne_zero)
    (mul_ne_zero (cNZ.mpr (by positivity)) (mul_ne_zero (cNZ.mpr hs'.ne') Complex.I_ne_zero))
  rw [Complex.cpow_def_of_ne_zero hne,Complex.norm_exp,show ((3:ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.log_re,← Real.rpow_def_of_pos (norm_pos_iff.mpr hne),norm_div,nM,nM,cNR,cNR,cNR,Complex.norm_I,mul_one,rN pi_pos.le,rN (by positivity:(0:ℝ) ≤ 4*π^2),rN hs'.le,
   rpow_neg (by positivity),← inv_rpow (by positivity)]
  congr 1;field_simp [pi_ne_zero,hs'.ne']
 have hcτ_norm:‖cτ‖=(4*π*τ')^(-(3 / 2:ℝ)):=by
  dsimp only [cτ]
  have hne:(π:ℂ) / (((4*π^2:ℝ):ℂ)*(((-τ':ℝ):ℂ)*Complex.I)) ≠ 0 :=
   div_ne_zero (cNZ.mpr pi_ne_zero)
    (mul_ne_zero (cNZ.mpr (by positivity)) (mul_ne_zero (cNZ.mpr (neg_ne_zero.mpr hτ'.ne')) Complex.I_ne_zero))
  rw [Complex.cpow_def_of_ne_zero hne,Complex.norm_exp,show ((3:ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.log_re,← Real.rpow_def_of_pos (norm_pos_iff.mpr hne),norm_div,nM,nM,cNR,cNR,cNR,Complex.norm_I,mul_one,rN pi_pos.le,rN (by positivity:(0:ℝ) ≤ 4*π^2),
   Real.norm_eq_abs,abs_neg,abs_of_pos hτ',rpow_neg (by positivity),← inv_rpow (by positivity)]
  congr 1;field_simp [pi_ne_zero,hτ'.ne']
 set w:R3→ℝ:=fun y=>Real.exp (-‖y - x‖^2 / (2*ρ^2))
 have hw_int:Integrable w volume:=by
  have h:=qx (by positivity:(0:ℝ) < 1 / (2*ρ^2)) x
  exact h.congr (oF fun y=>by dsimp only [w];congr 1;ring)
 let K3:R3→R3→R3→ℂ:=fun y z z' =>
  ((w y:ℝ):ℂ) *Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ)) *Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))
 have hK3_norm:∀ y z z',‖K3 y z z'‖=w y:=fun y z z'=>by
  dsimp only [K3]
  have he1:‖Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))‖=1:=by
   rw [Complex.norm_exp]
   have:(-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ)).re=0:=by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,mul_assoc,← Complex.ofReal_mul,neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,neg_zero]
   rw [this,Real.exp_zero]
  have he2:‖Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))‖=1:=by
   rw [Complex.norm_exp]
   have:(-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ)).re=0:=by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,mul_assoc,← Complex.ofReal_mul,neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,neg_zero]
   rw [this,Real.exp_zero]
  rw [nM,nM,cNR,rN (Real.exp_nonneg _),he1,he2,mul_one,mul_one]
 have heq_y:(fun y:R3=>((w y:ℝ):ℂ)*starRingEnd ℂ ((q0 s' u:R3→ℂ) y)*(q0 (-τ') v:R3→ℂ) y) =ᵐ[volume] fun y=>(starRingEnd ℂ cs*cτ)*∫ p:R3 × R3,K3 y p.1 p.2*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2) ∂(volume.prod volume):=by
  filter_upwards [hu_conv,hv_conv] with y hyu hyv
  rw [hyu,hyv,map_mul]
  have hconj_int:starRingEnd ℂ (∫ z:R3,Complex.exp (Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*(u:R3→ℂ) z) =
    ∫ z:R3,Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*starRingEnd ℂ ((u:R3→ℂ) z):=by
   rw [← integral_conj]
   refine iCA (oF fun z=>?_)
   dsimp only;rw [map_mul,← Complex.exp_conj,map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  rw [hconj_int]
  have hneg_tau:∀ z':R3,Complex.exp (Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*-τ':ℝ):ℂ)) =
    Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ)):=fun z'=>by
   congr 1;push_cast;ring
  simp_rw [hneg_tau]
  have hprod_p:(∫ z:R3,Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*starRingEnd ℂ ((u:R3→ℂ) z)) *(∫ z':R3,Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))*(v:R3→ℂ) z') =
    ∫ p:R3 × R3,(Complex.exp (-Complex.I*((‖y - p.1‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*starRingEnd ℂ ((u:R3→ℂ) p.1)) *(Complex.exp (-Complex.I*((‖y - p.2‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))*(v:R3→ℂ) p.2) ∂(volume.prod volume) :=
   (integral_prod_mul _ _).symm
  have h1:((w y:ℝ):ℂ)*(starRingEnd ℂ cs *(∫ z:R3,Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*starRingEnd ℂ ((u:R3→ℂ) z))) *(cτ*∫ z':R3,Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))*(v:R3→ℂ) z') = (starRingEnd ℂ cs*cτ)*(((w y:ℝ):ℂ) *((∫ z:R3,Complex.exp (-Complex.I*((‖y - z‖^2:ℝ):ℂ) / ((4*s':ℝ):ℂ))*starRingEnd ℂ ((u:R3→ℂ) z)) *
     (∫ z':R3,Complex.exp (-Complex.I*((‖y - z'‖^2:ℝ):ℂ) / ((4*τ':ℝ):ℂ))*(v:R3→ℂ) z'))):=by ring
  rw [h1,hprod_p,← iCM]
  congr 1;refine iCA (oF fun p=>?_);dsimp only [K3];ring
 rw [iCA heq_y,iCM,nM,nM,RCLike.norm_conj,hcs_norm,hcτ_norm]
 have hF_int:Integrable (fun q:R3 × (R3 × R3) =>
   K3 q.1 q.2.1 q.2.2*(starRingEnd ℂ ((u:R3→ℂ) q.2.1)*(v:R3→ℂ) q.2.2))
   (volume.prod (volume.prod volume)):=by
  have hK3_cont:Continuous (fun q:R3 × (R3 × R3)=>K3 q.1 q.2.1 q.2.2):=by
   dsimp only [K3]
   refine ((cOR.comp (rCE.comp (((cFst.sub cC).norm.pow 2).neg.div_const _))).mul (cCE.comp ((cC.mul (cOR.comp ((cFst.sub (cFst.comp cSnd)).norm.pow 2))).div_const _))).mul (cCE.comp ((cC.mul (cOR.comp ((cFst.sub (cSnd.comp cSnd)).norm.pow 2))).div_const _))
  have hdom:Integrable (fun q:R3 × (R3 × R3)=>w q.1*(‖(u:R3→ℂ) q.2.1‖*‖(v:R3→ℂ) q.2.2‖)) (volume.prod (volume.prod volume)) :=
   hw_int.mul_prod (hu1.norm.mul_prod hv1.norm)
  have hsm:AEStronglyMeasurable (fun q:R3 × (R3 × R3) =>
    K3 q.1 q.2.1 q.2.2*(starRingEnd ℂ ((u:R3→ℂ) q.2.1)*(v:R3→ℂ) q.2.2))
    (volume.prod (volume.prod volume)) :=
   hK3_cont.aestronglyMeasurable.mul
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable hu1.aestronglyMeasurable).comp_fst.mul
     hv1.aestronglyMeasurable.comp_snd |>.comp_snd)
  refine hdom.mono' hsm (oF fun q=>?_)
  have hbn:‖K3 q.1 q.2.1 q.2.2*(starRingEnd ℂ ((u:R3→ℂ) q.2.1)*(v:R3→ℂ) q.2.2)‖ =
    w q.1*(‖(u:R3→ℂ) q.2.1‖*‖(v:R3→ℂ) q.2.2‖):=by
   rw [nM,hK3_norm,nM,RCLike.norm_conj]
  exact hbn.le
 rw [integral_integral_swap hF_int]
 set α:ℂ:=((1 / (2*ρ^2):ℝ):ℂ)+Complex.I*((1 / (4*s')+1 / (4*τ'):ℝ):ℂ)
 have hα_re:0 < α.re:=by
  dsimp only [α];simp only [Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero]
  positivity
 have hα_norm:‖α‖=Real.sqrt ((1 / (2*ρ^2))^2+(1 / (4*s')+1 / (4*τ'))^2):=by
  rw [Complex.norm_def,Complex.normSq_apply]
  have hre:α.re=1 / (2*ρ^2):=by
   dsimp only [α];simp only [Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,add_zero]
  have him:α.im=1 / (4*s')+1 / (4*τ'):=by
   dsimp only [α];simp only [Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,zero_add]
  rw [hre,him];congr 1;ring
 have hy_bd:∀ z z':R3,‖∫ y:R3,K3 y z z'‖ ≤ (π / ‖α‖)^(3 / 2:ℝ):=fun z z'=>by
  have hshift:∫ y:R3,K3 y z z'=∫ u:R3,K3 (u+x) z z' :=
   (integral_add_right_eq_self (fun y=>K3 y z z') x).symm
  rw [hshift]
  set p1:R3:=z - x
  set p2:R3:=z' - x
  set β:R3:=(1 / (2*s')) • p1+(1 / (2*τ')) • p2
  set c0:ℂ:=Complex.exp (-Complex.I*(((‖p1‖^2 / (4*s')+‖p2‖^2 / (4*τ'):ℝ):ℂ)))
  have hc0_norm:‖c0‖=1:=by
   dsimp only [c0];rw [Complex.norm_exp]
   have hre:(-Complex.I*(((‖p1‖^2 / (4*s')+‖p2‖^2 / (4*τ'):ℝ):ℂ))).re=0:=by
    rw [neg_mul,Complex.neg_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,neg_zero]
   rw [hre,Real.exp_zero]
  have hK_rew:∀ u:R3,K3 (u+x) z z' =
    c0*(fourierChar (-⟪u,(-(1 / (2*π))) • β⟫_ℝ) • Complex.exp (-α*((‖u‖:ℂ)^2))):=fun u=>by
   dsimp only [K3,w,c0]
   rw [add_sub_cancel_right,cSmd,fCa,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
   congr 1
   have h1:‖u+x - z‖^2=‖u‖^2 - 2*⟪u,p1⟫_ℝ+‖p1‖^2:=by
    rw [show u+x - z=u - p1 by dsimp only [p1];abel,norm_sub_sq_real]
   have h2:‖u+x - z'‖^2=‖u‖^2 - 2*⟪u,p2⟫_ℝ+‖p2‖^2:=by
    rw [show u+x - z'=u - p2 by dsimp only [p2];abel,norm_sub_sq_real]
   have h3:-⟪u,(-(1 / (2*π))) • β⟫_ℝ=(1 / (2*π))*((1 / (2*s'))*⟪u,p1⟫_ℝ+(1 / (2*τ'))*⟪u,p2⟫_ℝ):=by
    rw [inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right];ring
   rw [h1,h2,h3];dsimp only [α]
   push_cast;field_simp [pi_ne_zero,hs'.ne',hτ'.ne',hρ.ne'];ring
  simp_rw [hK_rew]
  rw [iCM,nM,hc0_norm,one_mul,← Real.fourier_eq]
  have hgf:=fourier_gaussian_innerProductSpace (V:=R3) hα_re ((-(1 / (2*π))) • β)
  have hdim:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
  rw [hdim] at hgf
  rw [hgf,nM]
  have hexp_le:‖Complex.exp (-(π:ℂ)^2*((‖(-(1 / (2*π))) • β‖:ℂ)^2) / α)‖ ≤ 1:=by
   rw [Complex.norm_exp];apply Real.exp_le_one_iff.mpr
   have hre:(-(π:ℂ)^2*((‖(-(1 / (2*π))) • β‖:ℂ)^2) / α).re =
     -(π^2*‖(-(1 / (2*π))) • β‖^2*α.re / Complex.normSq α):=by
    have hnum:-(π:ℂ)^2*((‖(-(1 / (2*π))) • β‖:ℂ)^2) = ((-(π^2*‖(-(1 / (2*π))) • β‖^2):ℝ):ℂ):=by push_cast;ring
    rw [div_eq_mul_inv,hnum,Complex.re_ofReal_mul,Complex.inv_re];ring
   rw [hre]
   exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by positivity) hα_re.le) (Complex.normSq_nonneg α))
  have hpow_eq:‖((π:ℂ) / α)^(((3:ℕ):ℂ) / 2)‖=(π / ‖α‖)^(3 / 2:ℝ):=by
   have hne:(π:ℂ) / α ≠ 0:=div_ne_zero (cNZ.mpr pi_ne_zero) (fun h0=>by rw [h0,Complex.zero_re] at hα_re;exact lt_irrefl 0 hα_re)
   rw [Complex.cpow_def_of_ne_zero hne,Complex.norm_exp,show (((3:ℕ):ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.log_re,← Real.rpow_def_of_pos (norm_pos_iff.mpr hne),norm_div,cNR,rN pi_pos.le]
  rw [hpow_eq];exact mul_le_of_le_one_right (by positivity) hexp_le
 have houter:‖∫ p:R3 × R3,(∫ y:R3,K3 y p.1 p.2*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2)) ∂(volume.prod volume)‖ ≤ (π / ‖α‖)^(3 / 2:ℝ)*((∫ z:R3,‖(u:R3→ℂ) z‖)*(∫ z':R3,‖(v:R3→ℂ) z'‖)):=by
  have h1:∀ p:R3 × R3,(∫ y:R3,K3 y p.1 p.2*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2)) = (∫ y:R3,K3 y p.1 p.2)*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2):=fun p =>
   integral_mul_const (starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2) (fun y=>K3 y p.1 p.2)
  simp_rw [h1]
  calc
   ‖∫ p:R3 × R3,(∫ y:R3,K3 y p.1 p.2)*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2) ∂(volume.prod volume)‖
    ≤ ∫ p:R3 × R3,‖(∫ y:R3,K3 y p.1 p.2)*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2)‖ ∂(volume.prod volume) :=
     nIL _
   _ ≤ ∫ p:R3 × R3,(π / ‖α‖)^(3 / 2:ℝ)*(‖(u:R3→ℂ) p.1‖*‖(v:R3→ℂ) p.2‖) ∂(volume.prod volume):=by
     refine iMN (oF fun _=>nN _)
      ((hu1.norm.mul_prod hv1.norm).const_mul _) (oF fun p=>?_)
     dsimp only;rw [nM,nM,RCLike.norm_conj]
     exact mR (hy_bd p.1 p.2) (mul_nonneg (nN _) (nN _))
   _=(π / ‖α‖)^(3 / 2:ℝ)*((∫ z:R3,‖(u:R3→ℂ) z‖)*(∫ z':R3,‖(v:R3→ℂ) z'‖)):=by
     rw [iCM,integral_prod_mul (fun z:R3=>‖(u:R3→ℂ) z‖) (fun z':R3=>‖(v:R3→ℂ) z'‖)]
 have hpref_eq:(4*π*s')^(-(3 / 2:ℝ))*(4*π*τ')^(-(3 / 2:ℝ))*(π / ‖α‖)^(3 / 2:ℝ) = (4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *(4*(s' / ρ^2)^2*(τ' / ρ^2)^2+(s' / ρ^2+τ' / ρ^2)^2)^(-(3 / 4:ℝ)):=by
  have hα_pos:0 < ‖α‖:=norm_pos_iff.mpr (fun h0=>by rw [h0,Complex.zero_re] at hα_re;exact lt_irrefl 0 hα_re)
  set Q:ℝ:=4*(s' / ρ^2)^2*(τ' / ρ^2)^2+(s' / ρ^2+τ' / ρ^2)^2
  have hQ_pos:0 < Q:=by dsimp only [Q];positivity
  have hinner_sq:(4*s'*τ'*‖α‖)^2=ρ^4*Q:=by
   dsimp only [Q];rw [hα_norm,mul_pow,Real.sq_sqrt (by positivity)]
   field_simp [hρ.ne',hs'.ne',hτ'.ne'];ring
  have h4st:4*s'*τ'*‖α‖=ρ^2*Q^(1 / 2:ℝ):=by
   have hsq:Real.sqrt (ρ^4*Q)=4*s'*τ'*‖α‖ :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr (by rw [← sq,hinner_sq])
   rw [← hsq,Real.sqrt_eq_rpow,mul_rpow (by positivity) hQ_pos.le,← rpow_natCast ρ 4,← rpow_mul hρ.le,show (4:ℕ)*(1 / 2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
  have hLHS:(4*π*s')^(-(3 / 2:ℝ))*(4*π*τ')^(-(3 / 2:ℝ))*(π / ‖α‖)^(3 / 2:ℝ) = (4*π)^(-(3 / 2:ℝ))*(4*s'*τ'*‖α‖)^(-(3 / 2:ℝ)):=by
   rw [div_rpow pi_pos.le hα_pos.le,div_eq_mul_inv (π^(3 / 2:ℝ)) (‖α‖^(3 / 2:ℝ)),← rpow_neg hα_pos.le,mul_rpow (by positivity) hs'.le,mul_rpow (by positivity) hτ'.le,mul_rpow (by positivity) hα_pos.le,mul_rpow (by positivity) hτ'.le,mul_rpow (by positivity) hs'.le,mul_rpow (by norm_num:(0:ℝ) ≤ 4) pi_pos.le]
   have hpi:(π:ℝ)^(-(3 / 2:ℝ))*(π:ℝ)^(3 / 2:ℝ)=1:=by
    rw [← rpow_add pi_pos];norm_num
   calc
    ((4:ℝ)^(-(3 / 2:ℝ))*π^(-(3 / 2:ℝ)))*s'^(-(3 / 2:ℝ)) *
      (((4:ℝ)^(-(3 / 2:ℝ))*π^(-(3 / 2:ℝ)))*τ'^(-(3 / 2:ℝ))) *
      (π^(3 / 2:ℝ)*‖α‖^(-(3 / 2:ℝ)))
     = ((4:ℝ)^(-(3 / 2:ℝ))*π^(-(3 / 2:ℝ)))*(π^(-(3 / 2:ℝ))*π^(3 / 2:ℝ)) *
      (((4:ℝ)^(-(3 / 2:ℝ))*s'^(-(3 / 2:ℝ)))*τ'^(-(3 / 2:ℝ))*‖α‖^(-(3 / 2:ℝ))):=by ring
    _=_:=by rw [hpi,mul_one]
  rw [hLHS,h4st,mul_rpow (sN ρ) (rNN hQ_pos.le _)]
  have hρ3:(ρ^2)^(-(3 / 2:ℝ))=ρ^(-(3:ℝ)):=by
   rw [← rpow_natCast ρ 2,← rpow_mul hρ.le];norm_num
  have hQ34:(Q^(1 / 2:ℝ))^(-(3 / 2:ℝ))=Q^(-(3 / 4:ℝ)):=by
   rw [← rpow_mul hQ_pos.le];norm_num
  rw [hρ3,hQ34,mul_assoc]
 calc
  (4*π*s')^(-(3 / 2:ℝ))*(4*π*τ')^(-(3 / 2:ℝ)) *
    ‖∫ p:R3 × R3,(∫ y:R3,K3 y p.1 p.2*(starRingEnd ℂ ((u:R3→ℂ) p.1)*(v:R3→ℂ) p.2)) ∂(volume.prod volume)‖
   ≤ (4*π*s')^(-(3 / 2:ℝ))*(4*π*τ')^(-(3 / 2:ℝ)) *
     ((π / ‖α‖)^(3 / 2:ℝ)*((∫ z:R3,‖(u:R3→ℂ) z‖)*(∫ z':R3,‖(v:R3→ℂ) z'‖))) :=
    mL houter (by positivity)
  _=((4*π*s')^(-(3 / 2:ℝ))*(4*π*τ')^(-(3 / 2:ℝ))*(π / ‖α‖)^(3 / 2:ℝ)) *
     (∫ z:R3,‖(u:R3→ℂ) z‖)*(∫ z':R3,‖(v:R3→ℂ) z'‖):=by ring
  _=_:=by rw [hpref_eq]
lemma wo {ρ:ℝ} (hρ:0 < ρ) :
  ∫⁻ s' in Ioi (0:ℝ),∫⁻ τ' in Ioi (0:ℝ),oR ((4*(s' / ρ^2)^2*(τ' / ρ^2)^2+(s' / ρ^2+τ' / ρ^2)^2)^(-(3 / 4:ℝ))) ≤
   oR (22*ρ^4):=by
 set L:ℝ:=ρ^2
 have hL:0 < L:=sq_pos_of_pos hρ
 have h0L:∫⁻ u in Ioc (0:ℝ) L,oR (u^(-(3 / 4:ℝ)))=oR (4*L^(1 / 4:ℝ)):=by
  have hii:IntervalIntegrable (fun u:ℝ=>u^(-(3 / 4:ℝ))) volume 0 L :=
   intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:ℝ) < -(3 / 4:ℝ))
  have hint:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hii
  have hval:∫ u in Ioc (0:ℝ) L,u^(-(3 / 4:ℝ))=4*L^(1 / 4:ℝ):=by
   rw [← intervalIntegral.integral_of_le hL.le,integral_rpow (Or.inl (by norm_num:-(1:ℝ) < -(3 / 4:ℝ)))]
   norm_num [Real.zero_rpow (by norm_num:(1 / 4:ℝ) ≠ 0)];ring
  have hnn:∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) L),0 ≤ u^(-(3 / 4:ℝ)) :=
   (aRM mIoc).mono fun u hu=>rNN hu.1.le _
  calc
   ∫⁻ u in Ioc (0:ℝ) L,oR (u^(-(3 / 4:ℝ)))
    = oR (∫ u in Ioc (0:ℝ) L,u^(-(3 / 4:ℝ))) :=
     (oFi hint hnn).symm
   _=oR (4*L^(1 / 4:ℝ)):=by rw [hval]
 have hLinf:∫⁻ u in Ioi L,oR (u^(-(3 / 2:ℝ)))=oR (2*L^(-(1 / 2:ℝ))):=by
  have hint:=integrableOn_Ioi_rpow_of_lt (by norm_num:-(3 / 2:ℝ) < -1) hL
  have hval:∫ u in Ioi L,u^(-(3 / 2:ℝ))=2*L^(-(1 / 2:ℝ)):=by
   rw [integral_Ioi_rpow_of_lt (by norm_num:-(3 / 2:ℝ) < -1) hL];norm_num;ring
  have hnn:∀ᵐ u ∂volume.restrict (Ioi L),0 ≤ u^(-(3 / 2:ℝ)) :=
   (aRM mIoi).mono fun u hu=>rNN (hL.trans hu).le _
  calc
   ∫⁻ u in Ioi L,oR (u^(-(3 / 2:ℝ)))
    = oR (∫ u in Ioi L,u^(-(3 / 2:ℝ))) :=
     (oFi hint hnn).symm
   _=oR (2*L^(-(1 / 2:ℝ))):=by rw [hval]
 have hsplit:∀ f:ℝ→ℝ≥0∞,∫⁻ u in Ioi (0:ℝ),f u = (∫⁻ u in Ioc (0:ℝ) L,f u)+(∫⁻ u in Ioi L,f u):=fun f=>by
  rw [← lintegral_union mIoi (disjoint_left.mpr fun u h1 h2=>not_lt.mpr h1.2 h2),Ioc_union_Ioi_eq_Ioi hL.le]
 set K:ℝ→ℝ→ℝ≥0∞:=fun s' τ' =>
  oR ((4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2)^(-(3 / 4:ℝ)))
 have hQ1:∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ' ≤ oR (16*L^2):=by
  calc
   ∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ'
    ≤ ∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioc (0:ℝ) L,
      oR (L^(3 / 2:ℝ))*(oR (s'^(-(3 / 4:ℝ)))*oR (τ'^(-(3 / 4:ℝ)))):=by
     refine sLM mIoc fun s' hs'=>sLM mIoc fun τ' hτ'=>?_
     rw [← oRm (rNN hs'.1.le _),← oRm (rNN hL.le _)]
     refine oRl ?_
     have hα:0 < s' / L:=div_pos hs'.1 hL
     have hβ:0 < τ' / L:=div_pos hτ'.1 hL
     have h1:(s' / L)*(τ' / L) ≤ 4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2:=by
      nlinarith only [sN (s' / L - τ' / L),hα,hβ]
     calc
      (4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2)^(-(3 / 4:ℝ))
       ≤ ((s' / L)*(τ' / L))^(-(3 / 4:ℝ)):=rpow_le_rpow_of_nonpos (mul_pos hα hβ) h1 (by norm_num)
      _=(s' / L)^(-(3 / 4:ℝ))*(τ' / L)^(-(3 / 4:ℝ)):=mul_rpow hα.le hβ.le
      _=(s'^(-(3 / 4:ℝ)) / L^(-(3 / 4:ℝ)))*(τ'^(-(3 / 4:ℝ)) / L^(-(3 / 4:ℝ))):=by
        rw [div_rpow hs'.1.le hL.le,div_rpow hτ'.1.le hL.le]
      _=L^(3 / 2:ℝ)*(s'^(-(3 / 4:ℝ))*τ'^(-(3 / 4:ℝ))):=by
        rw [rpow_neg hL.le,div_inv_eq_mul,div_inv_eq_mul]
        have hL32:L^(3 / 4:ℝ)*L^(3 / 4:ℝ)=L^(3 / 2:ℝ):=by
         rw [← rpow_add hL];norm_num
        calc
         s'^(-(3 / 4:ℝ))*L^(3 / 4:ℝ)*(τ'^(-(3 / 4:ℝ))*L^(3 / 4:ℝ))
          = (L^(3 / 4:ℝ)*L^(3 / 4:ℝ))*(s'^(-(3 / 4:ℝ))*τ'^(-(3 / 4:ℝ))):=by ring
         _=_:=by rw [hL32]
   _=oR (L^(3 / 2:ℝ))*(oR (4*L^(1 / 4:ℝ))*oR (4*L^(1 / 4:ℝ))):=by
     simp_rw [lCM _ _ oNt,h0L]
     rw [lintegral_mul_const' _ _ oNt,h0L]
   _=oR (16*L^2):=by
     rw [← oRm (by positivity),← oRm (by positivity)]
     congr 1
     have hL2:L^(3 / 2:ℝ)*L^(1 / 4:ℝ)*L^(1 / 4:ℝ)=L^2:=by
      rw [← rpow_add hL,← rpow_add hL];norm_num
     linarith only [show L^(3 / 2:ℝ)*(4*L^(1 / 4:ℝ)*(4*L^(1 / 4:ℝ))) =
      16*(L^(3 / 2:ℝ)*L^(1 / 4:ℝ)*L^(1 / 4:ℝ)) by ring,hL2]
 have hQ2:∫⁻ s' in Ioi L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ' ≤ oR (2*L^2):=by
  calc
   ∫⁻ s' in Ioi L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ'
    ≤ ∫⁻ s' in Ioi L,∫⁻ _τ' in Ioc (0:ℝ) L,oR (L^(3 / 2:ℝ))*oR (s'^(-(3 / 2:ℝ))):=by
     refine sLM mIoi fun s' hs'=>sLM mIoc fun τ' hτ'=>?_
     have hs0:0 < s':=hL.trans hs'
     rw [← oRm (rNN hL.le _)]
     refine oRl ?_
     have h1:(s' / L)^2 ≤ 4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2:=by
      have:0 < s' / L:=div_pos hs0 hL
      have:0 < τ' / L:=div_pos hτ'.1 hL
      nlinarith only [this,‹0 < s' / L›]
     calc
      (4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2)^(-(3 / 4:ℝ))
       ≤ ((s' / L)^2)^(-(3 / 4:ℝ)):=rpow_le_rpow_of_nonpos (sq_pos_of_pos (div_pos hs0 hL)) h1 (by norm_num)
      _=(s' / L)^(-(3 / 2:ℝ)):=by rw [← rpow_natCast (s' / L) 2,← rpow_mul (div_pos hs0 hL).le];norm_num
      _=L^(3 / 2:ℝ)*s'^(-(3 / 2:ℝ)):=by
        rw [div_rpow hs0.le hL.le,rpow_neg hL.le,div_inv_eq_mul,mul_comm]
   _=oR L*(oR (L^(3 / 2:ℝ))*oR (2*L^(-(1 / 2:ℝ)))):=by
     simp_rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm _ (oR L)]
     rw [lCM _ _ oNt,lCM _ _ oNt,hLinf]
   _=oR (2*L^2):=by
     rw [← oRm (by positivity),← oRm hL.le]
     congr 1
     have hL2:L*(L^(3 / 2:ℝ)*L^(-(1 / 2:ℝ)))=L^2:=by
      rw [← rpow_add hL,show (3 / 2:ℝ)+-(1 / 2:ℝ)=1 by norm_num,rpow_one];ring
     linarith only [show L*(L^(3 / 2:ℝ)*(2*L^(-(1 / 2:ℝ)))) =
      2*(L*(L^(3 / 2:ℝ)*L^(-(1 / 2:ℝ)))) by ring,hL2]
 have hKm:Measurable (fun p:ℝ × ℝ=>K p.1 p.2) :=
  eOR.measurable.comp
   ((((mC.mul ((mFst.div_const L).pow_const 2)).mul ((mSnd.div_const L).pow_const 2)).add
    (((mFst.div_const L).add (mSnd.div_const L)).pow_const 2)).pow_const _)
 have hQ3:∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioi L,K s' τ' ≤ oR (2*L^2):=by
  rw [lSwp hKm.aemeasurable]
  refine (le_of_eq (lC fun τ'=>lC fun s'=>?_)).trans hQ2
  dsimp only [K];congr 2;ring
 have hQ4:∫⁻ s' in Ioi L,∫⁻ τ' in Ioi L,K s' τ' ≤ oR (2*L^2):=by
  calc
   ∫⁻ s' in Ioi L,∫⁻ τ' in Ioi L,K s' τ'
    ≤ ∫⁻ s' in Ioi L,∫⁻ τ' in Ioi L,oR (4^(-(3 / 4:ℝ))*L^3) *
      (oR (s'^(-(3 / 2:ℝ)))*oR (τ'^(-(3 / 2:ℝ)))):=by
     refine sLM mIoi fun s' hs'=>sLM mIoi fun τ' hτ'=>?_
     have hs0:0 < s':=hL.trans hs'
     have hτ0:0 < τ':=hL.trans hτ'
     rw [← oRm (rNN hs0.le _),← oRm (by positivity)]
     refine oRl ?_
     have h1:4*(s' / L)^2*(τ' / L)^2 ≤ 4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2 :=
      le_add_of_nonneg_right (sN _)
     have hα:0 < s' / L:=div_pos hs0 hL
     have hβ:0 < τ' / L:=div_pos hτ0 hL
     calc
      (4*(s' / L)^2*(τ' / L)^2+(s' / L+τ' / L)^2)^(-(3 / 4:ℝ))
       ≤ (4*(s' / L)^2*(τ' / L)^2)^(-(3 / 4:ℝ)) :=
        rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _=4^(-(3 / 4:ℝ))*((s' / L)^(-(3 / 2:ℝ))*(τ' / L)^(-(3 / 2:ℝ))):=by
        rw [mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) (by positivity),
         ← rpow_natCast (s' / L) 2,← rpow_mul hα.le,← rpow_natCast (τ' / L) 2,← rpow_mul hβ.le]
        norm_num;ring
      _=(4^(-(3 / 4:ℝ))*L^3)*(s'^(-(3 / 2:ℝ))*τ'^(-(3 / 2:ℝ))):=by
        rw [div_rpow hs0.le hL.le,div_rpow hτ0.le hL.le,rpow_neg hL.le,div_inv_eq_mul,div_inv_eq_mul]
        have hL3:L^(3 / 2:ℝ)*L^(3 / 2:ℝ)=L^3:=by
         rw [← rpow_add hL,show (3 / 2:ℝ)+(3 / 2:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
        calc
         4^(-(3 / 4:ℝ))*(s'^(-(3 / 2:ℝ))*L^(3 / 2:ℝ)*(τ'^(-(3 / 2:ℝ))*L^(3 / 2:ℝ)))
          = (4^(-(3 / 4:ℝ))*(L^(3 / 2:ℝ)*L^(3 / 2:ℝ)))*(s'^(-(3 / 2:ℝ))*τ'^(-(3 / 2:ℝ))):=by ring
         _=_:=by rw [hL3]
   _=oR (4^(-(3 / 4:ℝ))*L^3) *
      (oR (2*L^(-(1 / 2:ℝ)))*oR (2*L^(-(1 / 2:ℝ)))):=by
     simp_rw [lCM _ _ oNt,hLinf]
     rw [lintegral_mul_const' _ _ oNt,hLinf]
   _ ≤ oR (2*L^2):=by
     rw [← oRm (by positivity),← oRm (by positivity)]
     refine oRl ?_
     have h4:(4:ℝ)^(-(3 / 4:ℝ))*4=4^(1 / 4:ℝ):=by
      conv_lhs=>rhs;rw [show (4:ℝ)=(4:ℝ)^(1:ℝ) by norm_num]
      rw [← rpow_add (by norm_num:(0:ℝ) < 4)];norm_num
     have h4le:(4:ℝ)^(1 / 4:ℝ) ≤ 2:=by
      have hpow:((4:ℝ)^(1 / 4:ℝ))^4 ≤ (2:ℝ)^4:=by
       rw [← rpow_natCast _ 4,← rpow_mul (by norm_num:(0:ℝ) ≤ 4)];norm_num
      nlinarith only [sN ((4:ℝ)^(1 / 4:ℝ) - 2),rNN (by norm_num:(0:ℝ) ≤ 4) (1 / 4:ℝ),hpow]
     have hL2:L^3*(L^(-(1 / 2:ℝ))*L^(-(1 / 2:ℝ)))=L^2:=by
      rw [← rpow_add hL,show -(1 / 2:ℝ)+-(1 / 2:ℝ)=-(1:ℝ) by norm_num,rpow_neg_one]
      field_simp [hL.ne']
     have hrew:(4:ℝ)^(-(3 / 4:ℝ))*L^3*(2*L^(-(1 / 2:ℝ))*(2*L^(-(1 / 2:ℝ)))) = ((4:ℝ)^(-(3 / 4:ℝ))*4)*(L^3*(L^(-(1 / 2:ℝ))*L^(-(1 / 2:ℝ)))):=by ring
     rw [hrew,h4,hL2]
     exact mR h4le (sN L)
 have hsplit2:∫⁻ s' in Ioi (0:ℝ),∫⁻ τ' in Ioi (0:ℝ),K s' τ' = ((∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ') +(∫⁻ s' in Ioc (0:ℝ) L,∫⁻ τ' in Ioi L,K s' τ')) +((∫⁻ s' in Ioi L,∫⁻ τ' in Ioc (0:ℝ) L,K s' τ') +(∫⁻ s' in Ioi L,∫⁻ τ' in Ioi L,K s' τ')):=by
  rw [hsplit (fun s'=>∫⁻ τ' in Ioi (0:ℝ),K s' τ')]
  have hadd_in:∀ s',∫⁻ τ' in Ioi (0:ℝ),K s' τ' = (∫⁻ τ' in Ioc (0:ℝ) L,K s' τ')+(∫⁻ τ' in Ioi L,K s' τ'):=fun s'=>hsplit (K s')
  simp_rw [hadd_in]
  have hm_int:∀ S:Set ℝ,Measurable (fun s'=>∫⁻ τ' in S,K s' τ'):=fun S =>
   Measurable.lintegral_prod_right' (f:=fun p:ℝ × ℝ=>K p.1 p.2) hKm
  rw [lintegral_add_left (hm_int _),lintegral_add_left (hm_int _)]
 rw [hsplit2]
 calc
  _ ≤ (oR (16*L^2)+oR (2*L^2)) +
      (oR (2*L^2)+oR (2*L^2)) :=
    add_le_add (add_le_add hQ1 hQ3) (add_le_add hQ2 hQ4)
  _=oR (22*ρ^4):=by
    rw [← oRa (by positivity) (by positivity),← oRa (by positivity) (by positivity),
     ← oRa (by positivity) (by positivity)]
    congr 1;dsimp only [L];ring
end DoubleDuhamelProp32
section DoubleDuhamelMollifierAndMain
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
lemma wy (f:qa):‖f‖^2=∫ x:R3,‖(f:R3→ℂ) x‖^2:=by
 have h2:eLpNorm (f:R3→ℂ) 2 volume=(∫⁻ x:R3,oR (‖(f:R3→ℂ) x‖^2))^(1 / 2:ℝ):=by
  rw [eLpR (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat];congr 1
  refine lC fun x=>by
   rw [← oRN,oRp (nN _) (by norm_num),rP2]
 rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
  show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
  ← oFi (Lp.memLp f).norm.integrable_sq (oF fun _=>sN _),
  toR (iN fun _=>sN _)]
def mM (M:ℝ) (ξ:R3):ℂ :=
 ((Real.exp (-4*π^2*‖ξ‖^2 / M^2):ℝ):ℂ)
def gM (M:ℝ) (x:R3):ℝ :=
 (M^2 / (4*π))^(3 / 2:ℝ)*Real.exp (-M^2*‖x‖^2 / 4)
lemma qA (M:ℝ):Continuous (mM M) :=
 cOR.comp
  (rCE.comp (((cC.mul (cN.pow 2)).div_const _)))
lemma qY (M:ℝ) (ξ:R3):‖mM M ξ‖ ≤ 1:=by
 dsimp only [mM]
 rw [cNR,rN (Real.exp_nonneg _),Real.exp_le_one_iff]
 have h1:0 ≤ 4*π^2*‖ξ‖^2 / M^2:=by positivity
 linarith [show -4*π^2*‖ξ‖^2 / M^2=-(4*π^2*‖ξ‖^2 / M^2) by ring]
lemma vo {M:ℝ} (hM:0 < M) (x:R3):0 < gM M x:=by
 dsimp only [gM];positivity
lemma w4 {M:ℝ} (hM:0 < M) (x:R3):0 ≤ gM M x:=(vo hM x).le
lemma vg {M:ℝ} (hM:0 < M) (x:R3):gM M x ≤ (M^2 / (4*π))^(3 / 2:ℝ):=by
 dsimp only [gM]
 have hexp:Real.exp (-M^2*‖x‖^2 / 4) ≤ 1:=by
  rw [Real.exp_le_one_iff]
  have:0 ≤ M^2*‖x‖^2 / 4:=by positivity
  linarith [show -M^2*‖x‖^2 / 4=-(M^2*‖x‖^2 / 4) by ring]
 exact mul_le_of_le_one_right (by positivity) hexp
lemma qq (M:ℝ):Continuous (gM M) :=
 cC.mul (rCE.comp ((cC.mul (cN.pow 2)).div_const _))
lemma wP {M:ℝ} (hM:0 < M):Integrable (gM M) volume:=by
 have h:=qx (by positivity:(0:ℝ) < M^2 / 4) (0:R3)
 refine (h.const_mul ((M^2 / (4*π))^(3 / 2:ℝ))).congr (oF fun x=>?_)
 dsimp only [gM];rw [sub_zero];congr 2;ring
lemma v8 {M:ℝ} (hM:0 < M) (ξ:R3) :
  𝓕 (fun x:R3=>((gM M x:ℝ):ℂ)) ξ=mM M ξ:=by
 set b:ℂ:=((M^2 / 4:ℝ):ℂ)
 have hb_re:0 < b.re:=by dsimp only [b];rw [Complex.ofReal_re];positivity
 have hgf:=fourier_gaussian_innerProductSpace (V:=R3) hb_re ξ
 have hdim:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
 rw [hdim] at hgf
 have hLHS:𝓕 (fun x:R3=>((gM M x:ℝ):ℂ)) ξ = (((M^2 / (4*π))^(3 / 2:ℝ):ℝ):ℂ) *𝓕 (fun x:R3=>Complex.exp (-b*((‖x‖:ℂ)^2))) ξ:=by
  rw [Real.fourier_eq,Real.fourier_eq,← iCM]
  refine iCA (oF fun x=>?_)
  simp only [cSmd,gM,b,Complex.ofReal_mul,Complex.ofReal_exp]
  have hexp:-((M^2 / 4:ℝ):ℂ)*((‖x‖:ℂ)^2)=(((-M^2*‖x‖^2 / 4:ℝ):ℂ)):=by
   push_cast;ring
  rw [hexp];ring
 rw [hLHS,hgf]
 have hpref:(((M^2 / (4*π))^(3 / 2:ℝ):ℝ):ℂ)*((π:ℂ) / b)^(((3:ℕ):ℂ) / 2)=1:=by
  have hdiv:(π:ℂ) / b=(((4*π / M^2:ℝ):ℂ)):=by
   dsimp only [b];push_cast;field_simp [hM.ne']
  rw [hdiv,show (((3:ℕ):ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,← Complex.ofReal_cpow (by positivity:(0:ℝ) ≤ 4*π / M^2),← Complex.ofReal_mul,← Real.mul_rpow (by positivity) (by positivity)]
  have h1:(M^2 / (4*π))*(4*π / M^2)=1:=by field_simp [hM.ne',pi_ne_zero]
  rw [h1,Real.one_rpow,Complex.ofReal_one]
 rw [← mul_assoc,hpref,one_mul]
 dsimp only [mM,b]
 rw [Complex.ofReal_exp];congr 1;push_cast;field_simp [hM.ne']
lemma vl {M:ℝ} (hM:0 < M):∫ x:R3,gM M x=1:=by
 have hf0:=v8 hM (0:R3)
 rw [Real.fourier_eq] at hf0
 have h1:(∫ x:R3,fourierChar (-⟪x,(0:R3)⟫_ℝ) • ((gM M x:ℝ):ℂ)) = (((∫ x:R3,gM M x:ℝ):ℂ)):=by
  have hsimp:(fun x:R3=>fourierChar (-⟪x,(0:R3)⟫_ℝ) • ((gM M x:ℝ):ℂ)) = fun x=>Complex.ofRealCLM (gM M x):=by
   ext x;simp [Circle.smul_def]
  rw [hsimp,Complex.ofRealCLM.integral_comp_comm (wP hM)];rfl
 rw [h1] at hf0
 have hre:=congr_arg Complex.re hf0
 simpa [mM] using hre
lemma zq {M:ℝ} (hM:0 < M):∫⁻ x:R3,oR (gM M x)=1:=by
 rw [← oFi (wP hM) (oF (w4 hM)),vl hM,oR1]
lemma zY {M:ℝ} (hM:0 < M) (x:R3) :
  MemLp (fun y:R3=>((gM M (x - y):ℝ):ℂ)) 2 volume:=by
 set C:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
 have hint_shift:Integrable (fun y:R3=>gM M (x - y)) volume :=
  (wP hM).comp_sub_left x
 have hsq_int:Integrable (fun y:R3=>‖((gM M (x - y):ℝ):ℂ)‖^2) volume:=by
  refine (hint_shift.const_mul C).mono' (((cOR.comp ((qq M).comp (cC.sub cId))).norm.pow 2).aestronglyMeasurable) (oF fun y=>?_)
  rw [rN (sN _),cNR,rN (w4 hM _),sq]
  exact mR (vg hM _) (w4 hM _)
 refine ⟨(cOR.comp ((qq M).comp (cC.sub cId))).aestronglyMeasurable,?_⟩
 rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
 simp only [ENNReal.toReal_ofNat,one_div]
 refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
 have hrew:(∫⁻ y:R3,‖((gM M (x - y):ℝ):ℂ)‖ₑ^(2:ℝ)) =
   ∫⁻ y:R3,oR (‖((gM M (x - y):ℝ):ℂ)‖^2) :=
  lC fun y=>by
   rw [← oRN,oRp (nN _) (by norm_num),rP2]
 rw [hrew,← oFi hsq_int (oF fun _=>sN _)]
 exact oNt
def qR {M:ℝ} (hM:0 < M) (x:R3):qa :=
 (zY hM x).toLp (fun y=>((gM M (x - y):ℝ):ℂ))
lemma zz {M:ℝ} (hM:0 < M) (x:R3) :
  ((qR hM x:qa):R3→ℂ) =ᵐ[volume] fun y=>((gM M (x - y):ℝ):ℂ) :=
 (zY hM x).coeFn_toLp
lemma qW {M:ℝ} (hM:0 < M):Continuous (qR hM):=by
 rw [continuous_iff_continuousAt]
 intro x₀
 rw [Metric.continuousAt_iff']
 intro ε hε
 set C:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
 have hdom_int:Integrable (fun y:R3=>(2*C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8))^2) volume:=by
  have h:=qx (by positivity:(0:ℝ) < M^2 / 4) x₀
  have heq:(fun y:R3=>(2*C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8))^2) = fun y:R3=>(2*C*Real.exp (M^2 / 4))^2*Real.exp (-(M^2 / 4)*‖y - x₀‖^2):=by
   ext y
   rw [mul_pow,← Real.exp_nat_mul,norm_sub_rev y x₀]
   congr 2;push_cast;ring
  rw [heq];exact h.const_mul _
 have hlim:Tendsto (fun x:R3=>∫ y:R3,‖((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ)‖^2) (𝓝 x₀) (𝓝 0):=by
  rw [show (0:ℝ)=∫ _y:R3,(0:ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun y:R3=>(2*C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8))^2) (oF fun x =>
    (((cOR.comp ((qq M).comp (cC.sub cId))).sub
     (cOR.comp ((qq M).comp (cC.sub cId)))).norm.pow 2).aestronglyMeasurable)
   ?_ hdom_int (oF fun y=>?_)
  ·filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
   refine oF fun y=>?_
   rw [rN (sN _)]
   have hdist:‖x - x₀‖ ≤ 1:=(mem_ball.mp hx).le
   have htri:‖x₀ - y‖^2 ≤ 2*‖x - y‖^2+2:=by
    have h1:‖x₀ - y‖ ≤ ‖x - y‖+‖x - x₀‖:=by
     calc
      ‖x₀ - y‖=‖(x - y) - (x - x₀)‖:=by congr 1;abel
      _ ≤ ‖x - y‖+‖x - x₀‖:=nS _ _
    nlinarith only [sN (‖x - y‖ - 1),nN (x₀ - y),nN (x - y),hdist,h1]
   have hbd1:gM M (x - y) ≤ C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8):=by
    dsimp only [gM]
    rw [mul_assoc,← Real.exp_add]
    refine mL (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [htri,sN M]
   have hbd2:gM M (x₀ - y) ≤ C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8):=by
    dsimp only [gM]
    rw [mul_assoc,← Real.exp_add]
    refine mL (Real.exp_le_exp.mpr ?_) (by positivity)
    have h1:0 ≤ M^2*‖x₀ - y‖^2:=by positivity
    have h2:0 ≤ M^2:=sN M
    linarith only [h1,h2]
   have hsub:‖((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ)‖ ≤
     2*C*Real.exp (M^2 / 4)*Real.exp (-M^2*‖x₀ - y‖^2 / 8):=by
    calc
     _ ≤ ‖((gM M (x - y):ℝ):ℂ)‖+‖((gM M (x₀ - y):ℝ):ℂ)‖:=nS _ _
     _=gM M (x - y)+gM M (x₀ - y):=by
       rw [cNR,cNR,rN (w4 hM _),rN (w4 hM _)]
     _ ≤ _:=by linarith only [hbd1,hbd2]
   exact pLP (nN _) hsub 2
  ·have hc:Continuous (fun x:R3=>‖((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ)‖^2) :=
    (((cOR.comp ((qq M).comp (cId.sub cC))).sub cC).norm.pow 2)
   simpa using hc.tendsto x₀
 have hnorm_sq:∀ x:R3,‖qR hM x - qR hM x₀‖^2 =
   ∫ y:R3,‖((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ)‖^2:=fun x=>by
  have hae:((qR hM x - qR hM x₀:qa):R3→ℂ) =ᵐ[volume] fun y=>((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ):=by
   filter_upwards [Lp.coeFn_sub (qR hM x) (qR hM x₀),zz hM x,zz hM x₀]
    with y h1 h2 h3
   rw [h1,Pi.sub_apply,h2,h3]
  have hmem:=(Lp.memLp (qR hM x - qR hM x₀)).ae_eq hae
  have h2:eLpNorm ((qR hM x - qR hM x₀:qa):R3→ℂ) 2 volume = (∫⁻ y:R3,oR (‖((gM M (x - y):ℝ):ℂ) - ((gM M (x₀ - y):ℝ):ℂ)‖^2))^(1 / 2:ℝ):=by
   rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat];congr 1
   refine lC fun y=>by
    rw [← oRN,oRp (nN _) (by norm_num),rP2]
  rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
   show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
   ← oFi hmem.norm.integrable_sq (oF fun _=>sN _),
   toR (iN fun _=>sN _)]
 have hball:=(Metric.tendsto_nhds.mp hlim) (ε^2) (sq_pos_of_pos hε)
 filter_upwards [hball] with x hx
 rw [Real.dist_eq,sub_zero,abs_of_nonneg (iN fun _=>sN _),← hnorm_sq x] at hx
 rw [dist_eq_norm]
 nlinarith only [sN (‖qR hM x - qR hM x₀‖ - ε),nN (qR hM x - qR hM x₀),hx,hε]
def PM (M:ℝ):qa →L[ℂ] qa :=
 w5 (mM M) (qA M).aestronglyMeasurable (qY M)
lemma qB (M t:ℝ) (f:qa) :
  PM M (q0 t f)=q0 t (PM M f) :=
 qV (mM M) (qA M).aestronglyMeasurable (qY M) t f
lemma wr (M:ℝ) (f:qa):‖PM M f‖ ≤ ‖f‖:=by
 dsimp only [PM]
 rw [qF,LinearIsometryEquiv.norm_map]
 have hle:‖wV (mM M) (qA M).aestronglyMeasurable (qY M)‖ ≤ max 1 0 :=
  LinearMap.mkContinuous_norm_le _ (le_max_right _ _) _
 calc
  ‖wV (mM M) (qA M).aestronglyMeasurable (qY M) (FT f)‖
   ≤ ‖wV (mM M) (qA M).aestronglyMeasurable (qY M)‖*‖FT f‖ :=
    ContinuousLinearMap.le_opNorm _ _
  _ ≤ max 1 0*‖FT f‖:=mR hle (nN _)
  _=‖f‖:=by rw [max_eq_left (by norm_num:(0:ℝ) ≤ 1),one_mul,LinearIsometryEquiv.norm_map]
lemma qM {M:ℝ} (hM:0 < M) (f:qa) :
  ((PM M f:qa):R3→ℂ) =ᵐ[volume] fun x=>⟪qR hM x,f⟫_ℂ:=by
 set Ff:qa:=FT f
 have hm_L2:MemLp (mM M) 2 volume:=by
  have h:=qx (by positivity:(0:ℝ) < 8*π^2 / M^2) (0:R3)
  have hsq:Integrable (fun ξ:R3=>‖mM M ξ‖^2) volume:=by
   refine h.congr (oF fun ξ=>?_)
   dsimp only [mM]
   rw [sub_zero,cNR,rN (Real.exp_nonneg _),← Real.exp_nat_mul]
   congr 1;push_cast;ring
  refine ⟨(qA M).aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hrew:(∫⁻ ξ:R3,‖mM M ξ‖ₑ^(2:ℝ))=∫⁻ ξ:R3,oR (‖mM M ξ‖^2) :=
   lC fun ξ=>by
    rw [← oRN,oRp (nN _) (by norm_num),rP2]
  rw [hrew,← oFi hsq (oF fun _=>sN _)]
  exact oNt
 have hprod_int:Integrable (fun ξ:R3=>mM M ξ*(Ff:R3→ℂ) ξ) volume:=by
  have h1:=L2.integrable_inner (𝕜:=ℂ) (hm_L2.toLp (mM M)) Ff
  refine h1.norm.mono' ((qA M).aestronglyMeasurable.mul (Lp.memLp Ff).aestronglyMeasurable) ?_
  filter_upwards [hm_L2.coeFn_toLp] with ξ hξ
  rw [hξ,RCLike.inner_apply',nM,nM,RCLike.norm_conj,mul_comm]
 have hprod_L2:MemLp (fun ξ:R3=>mM M ξ*(Ff:R3→ℂ) ξ) 2 volume :=
  qC (mM M) (qA M).aestronglyMeasurable (qY M) Ff
 have hPM_eq:PM M f=(FT).symm (hprod_L2.toLp (fun ξ=>mM M ξ*(Ff:R3→ℂ) ξ)):=by
  dsimp only [PM];rw [qF];rfl
 rw [hPM_eq]
 have hinv:=qo hprod_int hprod_L2
 refine hinv.mono fun x hx=>?_
 dsimp only
 rw [hx,Real.fourierInv_eq]
 have hgM_hat:((FT (qR hM x):qa):R3→ℂ) =ᵐ[volume] fun ξ=>fourierChar (-⟪x,ξ⟫_ℝ) • mM M ξ:=by
  have h1:Integrable (fun y:R3=>((gM M (x - y):ℝ):ℂ)) volume :=
   Complex.ofRealCLM.integrable_comp ((wP hM).comp_sub_left x)
  have hF:=qI h1 (zY hM x)
  refine hF.mono fun ξ hξ=>?_
  dsimp only [qR]
  rw [hξ,Real.fourier_eq]
  have hsub:∫ y:R3,fourierChar (-⟪y,ξ⟫_ℝ) • ((gM M (x - y):ℝ):ℂ) =
    ∫ u:R3,fourierChar (-⟪x - u,ξ⟫_ℝ) • ((gM M u:ℝ):ℂ):=by
   have h:=integral_sub_left_eq_self (fun y:R3=>fourierChar (-⟪y,ξ⟫_ℝ) • ((gM M (x - y):ℝ):ℂ)) volume x
   rw [← h];refine iCA (oF fun u=>by dsimp only;rw [sub_sub_cancel])
  rw [hsub,← v8 hM ξ,Real.fourier_eq]
  have hsm:fourierChar (-⟪x,ξ⟫_ℝ) • ∫ u:R3,fourierChar (-⟪u,ξ⟫_ℝ) • ((gM M u:ℝ):ℂ) =
    ∫ u:R3,fourierChar (-⟪x,ξ⟫_ℝ) • (fourierChar (-⟪u,ξ⟫_ℝ) • ((gM M u:ℝ):ℂ)):=by
   rw [cSmd,← iCM]
   refine iCA (oF fun u=>by simp [cSmd])
  rw [hsm]
  have heven:=integral_neg_eq_self (fun u:R3=>fourierChar (-⟪x - u,ξ⟫_ℝ) • ((gM M u:ℝ):ℂ)) volume
  rw [← heven]
  refine iCA (oF fun u=>?_)
  dsimp only
  have hg_even:gM M (-u)=gM M u:=by dsimp only [gM];rw [norm_neg]
  rw [hg_even,Circle.smul_def,Circle.smul_def,cSmd,sEM,sEM,← mul_assoc,fCa,fCa,fCa,← Complex.exp_add]
  congr 2;rw [sub_neg_eq_add,inner_add_left];push_cast;ring
 have hpl:⟪qR hM x,f⟫_ℂ=⟪FT (qR hM x),Ff⟫_ℂ :=
  ((FT).inner_map_map (qR hM x) f).symm
 rw [hpl,L2.inner_def]
 refine iCA ?_
 filter_upwards [hgM_hat] with ξ hξ
 rw [hξ,RCLike.inner_apply',Circle.smul_def,cSmd,sEM,map_mul]
 have hconj_m:starRingEnd ℂ (mM M ξ)=mM M ξ:=by dsimp only [mM];exact Complex.conj_ofReal _
 have hconj_c:starRingEnd ℂ (fourierChar (-⟪x,ξ⟫_ℝ):ℂ)=(fourierChar ⟪ξ,x⟫_ℝ:ℂ):=by
  rw [fCa,fCa,← Complex.exp_conj]
  congr 1;rw [map_mul,Complex.conj_ofReal,Complex.conj_I,real_inner_comm ξ x];push_cast;ring
 rw [hconj_m,hconj_c];ring
lemma ww {M:ℝ} (hM:0 < M) (x:R3) (f:qa) :
  ⟪qR hM x,f⟫_ℂ=∫ y:R3,((gM M (x - y):ℝ):ℂ)*(f:R3→ℂ) y:=by
 rw [L2.inner_def]
 refine iCA ?_
 filter_upwards [zz hM x] with y hy
 rw [hy,RCLike.inner_apply',Complex.conj_ofReal,mul_comm]
lemma zj {M:ℝ} (hM:0 < M) {h:R3→ℂ} (hh:Integrable h volume) :
  Integrable (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) volume ∧
  ∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ ≤ ∫ y:R3,‖h y‖:=by
 have hsm:AEStronglyMeasurable (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) volume :=
  ((cOR.comp ((qq M).comp (cFst.sub cSnd))).aestronglyMeasurable.mul
   hh.aestronglyMeasurable.comp_snd).integral_prod_right'
 have hlint:∫⁻ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ ≤ ∫⁻ y:R3,‖h y‖ₑ:=by
  have hpt:∀ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ ≤
    ∫⁻ y:R3,oR (gM M (x - y))*‖h y‖ₑ:=fun x=>by
   refine (enorm_integral_le_lintegral_enorm _).trans (lM fun y=>?_)
   rw [enorm_mul,← oRN,cNR,rN (w4 hM _)]
  calc
   ∫⁻ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ
    ≤ ∫⁻ x:R3,∫⁻ y:R3,oR (gM M (x - y))*‖h y‖ₑ:=lM hpt
   _=∫⁻ y:R3,∫⁻ x:R3,oR (gM M (x - y))*‖h y‖ₑ :=
     lSwp
      ((eOR.measurable.comp ((qq M).measurable.comp
       (mFst.sub mSnd))).aemeasurable.mul hh.aestronglyMeasurable.enorm.comp_snd)
   _=∫⁻ y:R3,‖h y‖ₑ:=by
     refine lC fun y=>?_
     have hm1:Measurable (fun x:R3=>oR (gM M (x - y))) :=
      eOR.measurable.comp ((qq M).measurable.comp (mId.sub mC))
     rw [lintegral_mul_const _ hm1,lintegral_sub_right_eq_self (fun u=>oR (gM M u)) y,
      zq hM,one_mul]
 have hint:Integrable (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) volume :=
  ⟨hsm,hlint.trans_lt hh.hasFiniteIntegral⟩
 refine ⟨hint,?_⟩
 have h1:oR (∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖) ≤ oR (∫ y:R3,‖h y‖):=by
  rw [oFi hint.norm (oF fun _=>nN _),oFi hh.norm (oF fun _=>nN _)]
  simpa only [oRN] using hlint
 exact (ENNReal.ofReal_le_ofReal_iff (iN fun _=>nN _)).mp h1
lemma zB {M:ℝ} (hM:0 < M) {h:R3→ℂ} (hh_m:AEStronglyMeasurable h volume)
  (hh65:Integrable (fun y:R3=>‖h y‖^(6 / 5:ℝ)) volume) :
  Integrable (fun x:R3=>‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) volume ∧
  ∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ) ≤
   ∫ y:R3,‖h y‖^(6 / 5:ℝ):=by
 have hsm:AEStronglyMeasurable (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) volume :=
  ((cOR.comp ((qq M).comp (cFst.sub cSnd))).aestronglyMeasurable.mul
   hh_m.comp_snd).integral_prod_right'
 have hconj:Real.HolderConjugate (6 / 5:ℝ) 6:=by
  constructor <;> norm_num
 have hpt:∀ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) ≤
   ∫⁻ y:R3,oR (gM M (x - y))*oR (‖h y‖^(6 / 5:ℝ)):=fun x=>by
  have hnorm:‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ ≤
    ∫⁻ y:R3,(oR (gM M (x - y))^(5 / 6:ℝ)*‖h y‖ₑ) *(oR (gM M (x - y))^(1 / 6:ℝ)):=by
   refine (enorm_integral_le_lintegral_enorm _).trans (lM fun y=>?_)
   rw [enorm_mul,← oRN,cNR,rN (w4 hM _)]
   have hsplit:oR (gM M (x - y)) = oR (gM M (x - y))^(5 / 6:ℝ)*oR (gM M (x - y))^(1 / 6:ℝ):=by
    rw [← ENNReal.rpow_add_of_nonneg (5 / 6:ℝ) (1 / 6:ℝ) (by norm_num) (by norm_num),
     show (5 / 6:ℝ)+(1 / 6:ℝ)=1 by norm_num,ENNReal.rpow_one]
   conv_lhs=>rw [hsplit]
   ring_nf;exact le_rfl
  have hhol:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (f:=fun y=>oR (gM M (x - y))^(5 / 6:ℝ)*‖h y‖ₑ) (g:=fun y=>oR (gM M (x - y))^(1 / 6:ℝ)) (((eOR.measurable.comp ((qq M).measurable.comp (mC.sub mId))).pow_const _).aemeasurable.mul hh_m.enorm) (((eOR.measurable.comp ((qq M).measurable.comp (mC.sub mId))).pow_const _).aemeasurable)
  have hq_one:(∫⁻ y:R3,(oR (gM M (x - y))^(1 / 6:ℝ))^(6:ℝ))^(1 / 6:ℝ)=1:=by
   have hrew:(fun y:R3=>(oR (gM M (x - y))^(1 / 6:ℝ))^(6:ℝ)) = fun y=>oR (gM M (x - y)):=by
    ext y;rw [← ENNReal.rpow_mul];norm_num
   rw [hrew,lintegral_sub_left_eq_self (fun u=>oR (gM M u)) x,zq hM,ENNReal.one_rpow]
  rw [hq_one,mul_one] at hhol
  have hle1:=hnorm.trans hhol
  have hpow:=ENNReal.rpow_le_rpow hle1 (by norm_num:(0:ℝ) ≤ 6 / 5)
  rw [← ENNReal.rpow_mul,show (1 / (6 / 5:ℝ))*(6 / 5:ℝ)=1 by norm_num,ENNReal.rpow_one] at hpow
  calc
   oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ))
    = ‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ^(6 / 5:ℝ):=by
     rw [← oRN,oRp (nN _) (by norm_num)]
   _ ≤ ∫⁻ y:R3,(oR (gM M (x - y))^(5 / 6:ℝ)*‖h y‖ₑ)^(6 / 5:ℝ):=hpow
   _=∫⁻ y:R3,oR (gM M (x - y))*oR (‖h y‖^(6 / 5:ℝ)):=by
     refine lC fun y=>?_
     rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_mul,
      show (5 / 6:ℝ)*(6 / 5:ℝ)=1 by norm_num,ENNReal.rpow_one,
      ← oRN,oRp (nN _) (by norm_num)]
 have hlint:∫⁻ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) ≤
   ∫⁻ y:R3,oR (‖h y‖^(6 / 5:ℝ)):=by
  calc
   ∫⁻ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ))
    ≤ ∫⁻ x:R3,∫⁻ y:R3,oR (gM M (x - y))*oR (‖h y‖^(6 / 5:ℝ)) :=
     lM hpt
   _=∫⁻ y:R3,∫⁻ x:R3,oR (gM M (x - y))*oR (‖h y‖^(6 / 5:ℝ)) :=
     lSwp
      ((eOR.measurable.comp ((qq M).measurable.comp
       (mFst.sub mSnd))).aemeasurable.mul
       (eOR.measurable.comp_aemeasurable
        ((hh_m.norm.aemeasurable.pow_const _).comp_snd)))
   _=∫⁻ y:R3,oR (‖h y‖^(6 / 5:ℝ)):=by
     refine lC fun y=>?_
     have hm1:Measurable (fun x:R3=>oR (gM M (x - y))) :=
      eOR.measurable.comp ((qq M).measurable.comp (mId.sub mC))
     rw [lintegral_mul_const _ hm1,lintegral_sub_right_eq_self (fun u=>oR (gM M u)) y,
      zq hM,one_mul]
 have hint:Integrable (fun x:R3=>‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) volume:=by
  refine ⟨(hsm.norm.aemeasurable.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq:(∫⁻ x:R3,‖‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)‖ₑ) =
    ∫⁻ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) :=
   lC fun x=>Real.enorm_eq_ofReal (rNN (nN _) _)
  rw [heq]
  calc
   _ ≤ ∫⁻ y:R3,oR (‖h y‖^(6 / 5:ℝ)):=hlint
   _=oR (∫ y:R3,‖h y‖^(6 / 5:ℝ)) :=
     (oFi hh65 (oF fun _=>rNN (nN _) _)).symm
   _ < ⊤:=ENNReal.ofReal_lt_top
 refine ⟨hint,?_⟩
 have h1:oR (∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^(6 / 5:ℝ)) ≤ oR (∫ y:R3,‖h y‖^(6 / 5:ℝ)):=by
  rw [oFi hint (oF fun _=>rNN (nN _) _),oFi hh65 (oF fun _=>rNN (nN _) _)]
  exact hlint
 exact (ENNReal.ofReal_le_ofReal_iff (iN fun _=>rNN (nN _) _)).mp h1
lemma wO {M:ℝ} (hM:0 < M) {h:R3→ℂ} (hh:Integrable h volume) :
  MemLp (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) 2 volume ∧
  ‖q4 (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y)‖ ≤
   Real.sqrt ((M^2 / (4*π))^(3 / 2:ℝ))*∫ y:R3,‖h y‖:=by
 obtain ⟨hL1,hL1_le⟩:=zj hM hh
 set CM:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
 have hCM_nn:0 ≤ CM:=by positivity
 have hLinf:∀ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ ≤ CM*∫ y:R3,‖h y‖:=fun x=>by
  calc
   ‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖
    ≤ ∫ y:R3,‖((gM M (x - y):ℝ):ℂ)*h y‖:=nIL _
   _ ≤ ∫ y:R3,CM*‖h y‖:=by
     refine iMN (oF fun _=>nN _) (hh.norm.const_mul CM)
      (oF fun y=>?_)
     dsimp only;rw [nM,cNR,rN (w4 hM _)]
     exact mR (vg hM _) (nN _)
   _=CM*∫ y:R3,‖h y‖:=iCM _ _
 have hsq_int:Integrable (fun x:R3=>‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2) volume:=by
  refine (hL1.norm.const_mul (CM*∫ y:R3,‖h y‖)).mono' (hL1.aestronglyMeasurable.norm.pow 2) (oF fun x=>?_)
  rw [rN (sN _),sq]
  exact mR (hLinf x) (nN _)
 have hmem:MemLp (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y) 2 volume:=by
  refine ⟨hL1.aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hrew:(∫⁻ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ₑ^(2:ℝ)) =
    ∫⁻ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2) :=
   lC fun x=>by
    rw [← oRN,oRp (nN _) (by norm_num),rP2]
  rw [hrew,← oFi hsq_int (oF fun _=>sN _)]
  exact oNt
 refine ⟨hmem,?_⟩
 have hsq_eq:‖q4 (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y)‖^2 =
   ∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2:=by
  have h2:eLpNorm (q4 (fun x:R3=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y):R3→ℂ) 2 volume = (∫⁻ x:R3,oR (‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2))^(1 / 2:ℝ):=by
   rw [eLpNorm_congr_ae (qg hmem),eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat];congr 1
   refine lC fun x=>by
    rw [← oRN,oRp (nN _) (by norm_num),rP2]
  rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
   show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
   ← oFi hsq_int (oF fun _=>sN _),
   toR (iN fun _=>sN _)]
 have hsq_le:∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2 ≤ (Real.sqrt CM*∫ y:R3,‖h y‖)^2:=by
  calc
   ∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖^2
    ≤ ∫ x:R3,(CM*∫ y:R3,‖h y‖)*‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ :=
     integral_mono hsq_int (hL1.norm.const_mul _) fun x=>by
      rw [sq];exact mR (hLinf x) (nN _)
   _=(CM*∫ y:R3,‖h y‖)*∫ x:R3,‖∫ y:R3,((gM M (x - y):ℝ):ℂ)*h y‖ :=
     iCM _ _
   _ ≤ (CM*∫ y:R3,‖h y‖)*∫ y:R3,‖h y‖ :=
     mL hL1_le (mul_nonneg hCM_nn (iN fun _=>nN _))
   _=(Real.sqrt CM*∫ y:R3,‖h y‖)^2:=by rw [mul_pow,Real.sq_sqrt hCM_nn];ring
 rw [← hsq_eq] at hsq_le
 have hsqrt:=Real.sqrt_le_sqrt hsq_le
 rwa [Real.sqrt_sq (nN _),Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (iN fun _=>nN _))] at hsqrt
lemma vf (f:qa) :
  Tendsto (fun n:ℕ=>PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f)) atTop (𝓝 f):=by
 set Ff:qa:=FT f
 rw [tendsto_iff_norm_sub_tendsto_zero]
 have hnorm_sq:∀ n:ℕ,‖PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f) - f‖^2 =
   ∫ ξ:R3,‖(mM ((n:ℝ)+1) ξ^2 - 1)*(Ff:R3→ℂ) ξ‖^2:=fun n=>by
  have hpl:‖PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f) - f‖ =
    ‖FT (PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f) - f)‖ :=
   ((FT).norm_map _).symm
  rw [hpl,map_sub]
  have hae:((FT (PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f)) - Ff:qa):R3→ℂ) =ᵐ[volume] fun ξ=>(mM ((n:ℝ)+1) ξ^2 - 1)*(Ff:R3→ℂ) ξ:=by
   have hPM1:FT (PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f)) =
     wV (mM ((n:ℝ)+1)) (qA _).aestronglyMeasurable (qY _)
      (wV (mM ((n:ℝ)+1)) (qA _).aestronglyMeasurable (qY _) Ff):=by
    dsimp only [PM]
    rw [qF,LinearIsometryEquiv.apply_symm_apply,qF,LinearIsometryEquiv.apply_symm_apply]
   rw [hPM1]
   filter_upwards [Lp.coeFn_sub _ Ff,wg (mM ((n:ℝ)+1)) (qA _).aestronglyMeasurable (qY _) _,wg (mM ((n:ℝ)+1)) (qA _).aestronglyMeasurable (qY _) Ff] with ξ h1 h2 h3
   rw [h1,Pi.sub_apply,h2,h3];ring
  have hmem:=(Lp.memLp (FT (PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f)) - Ff)).ae_eq hae
  have h2:eLpNorm ((FT (PM ((n:ℝ)+1) (PM ((n:ℝ)+1) f)) - Ff:qa):R3→ℂ) 2 volume = (∫⁻ ξ:R3,oR (‖(mM ((n:ℝ)+1) ξ^2 - 1)*(Ff:R3→ℂ) ξ‖^2))^(1 / 2:ℝ):=by
   rw [eLpNorm_congr_ae hae,eLpR (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat];congr 1
   refine lC fun ξ=>by
    rw [← oRN,oRp (nN _) (by norm_num),rP2]
  rw [Lp.norm_def,← ENNReal.toReal_pow,h2,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
   show (1 / 2:ℝ)*(2:ℕ)=1 by norm_num,ENNReal.rpow_one,
   ← oFi hmem.norm.integrable_sq (oF fun _=>sN _),
   toR (iN fun _=>sN _)]
 have hsq_lim:Tendsto (fun n:ℕ=>∫ ξ:R3,‖(mM ((n:ℝ)+1) ξ^2 - 1)*(Ff:R3→ℂ) ξ‖^2) atTop (𝓝 0):=by
  rw [show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun ξ=>4*‖(Ff:R3→ℂ) ξ‖^2) (fun n=>(((((qA _).pow 2).sub cC).aestronglyMeasurable.mul (Lp.memLp Ff).aestronglyMeasurable).norm.pow 2)) ((Lp.memLp Ff).norm.integrable_sq.const_mul 4) (fun n=>oF fun ξ=>by
    rw [rN (sN _),nM,mul_pow]
    have hm1:‖mM ((n:ℝ)+1) ξ^2‖ ≤ 1:=by
     rw [norm_pow];exact pow_le_one₀ (nN _) (qY _ _)
    have hle:‖mM ((n:ℝ)+1) ξ^2 - 1‖ ≤ 2 :=
     (nS _ _).trans (by rw [norm_one];linarith only [hm1])
    exact mR (by nlinarith only [hle,nN (mM ((n:ℝ)+1) ξ^2 - 1)]) (sN _))
   (oF fun ξ=>by
    have hm_lim:Tendsto (fun n:ℕ=>mM ((n:ℝ)+1) ξ) atTop (𝓝 1):=by
     have h1:Tendsto (fun n:ℕ=>(-4*π^2*‖ξ‖^2) / (((n:ℝ)+1)^2)) atTop (𝓝 0):=by
      have hinv:Tendsto (fun n:ℕ=>(1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
      have hsq:=(hinv.mul hinv).const_mul (-4*π^2*‖ξ‖^2)
      rw [mul_zero,mul_zero] at hsq
      refine hsq.congr fun n=>?_;field_simp
     have hexp1:Tendsto (fun n:ℕ=>Real.exp ((-4*π^2*‖ξ‖^2) / (((n:ℝ)+1)^2))) atTop (𝓝 (Real.exp 0)) :=
      (rCE.tendsto 0).comp h1
     rw [Real.exp_zero] at hexp1
     have hexp2:Tendsto (fun n:ℕ=>((Real.exp ((-4*π^2*‖ξ‖^2) / (((n:ℝ)+1)^2)):ℝ):ℂ)) atTop (𝓝 1):=by
      have:=(cOR.tendsto 1).comp hexp1
      rwa [Complex.ofReal_one] at this
     exact hexp2
    have h2:=((hm_lim.pow 2).sub (tendsto_const_nhds (x:=(1:ℂ)))).mul_const ((Ff:R3→ℂ) ξ)
    simpa [sub_self,zero_mul] using h2.norm.pow 2)
 have hsqrt:=(Real.continuous_sqrt.tendsto 0).comp hsq_lim
 rw [Real.sqrt_zero] at hsqrt
 exact hsqrt.congr fun n=>by dsimp only [Function.comp_apply];rw [← hnorm_sq n,Real.sqrt_sq (nN _)]
def v1 (ρ:ℝ) (x y:R3):ℂ :=
 ((Real.exp (-‖y - x‖^2 / (4*ρ^2)):ℝ):ℂ)
lemma zo (ρ:ℝ) (x:R3):Continuous (v1 ρ x) :=
 cOR.comp
  (rCE.comp ((((cId.sub cC).norm.pow 2).neg).div_const _))
lemma zH (ρ:ℝ) (x y:R3):‖v1 ρ x y‖ ≤ 1:=by
 dsimp only [v1]
 rw [cNR,rN (Real.exp_nonneg _),Real.exp_le_one_iff]
 have h1:0 ≤ ‖y - x‖^2 / (4*ρ^2):=by positivity
 linarith [show -‖y - x‖^2 / (4*ρ^2)=-(‖y - x‖^2 / (4*ρ^2)) by ring]
def q8 (ρ:ℝ) (x:R3):qa →L[ℂ] qa :=
 wV (v1 ρ x) (zo ρ x).aestronglyMeasurable (zH ρ x)
lemma z7 (ρ:ℝ) (x:R3) (f:qa) :
  ((q8 ρ x f:qa):R3→ℂ) =ᵐ[volume] fun y=>v1 ρ x y*(f:R3→ℂ) y :=
 wg (v1 ρ x) (zo ρ x).aestronglyMeasurable (zH ρ x) f
lemma zn (ρ:ℝ) (x:R3) (f:qa) :
  ‖q8 ρ x f‖^2=∫ y:R3,Real.exp (-‖y - x‖^2 / (2*ρ^2))*‖(f:R3→ℂ) y‖^2:=by
 have hpt:∀ᵐ y:R3,‖(q8 ρ x f:R3→ℂ) y‖^2 =
   Real.exp (-‖y - x‖^2 / (2*ρ^2))*‖(f:R3→ℂ) y‖^2:=by
  filter_upwards [z7 ρ x f] with y hy
  rw [hy,nM,mul_pow]
  dsimp only [v1]
  rw [cNR,rN (Real.exp_nonneg _),← Real.exp_nat_mul]
  congr 2;push_cast;ring
 rw [wy];exact iCA hpt
lemma zS (ρ:ℝ) (x:R3) (f g:qa) :
  ⟪q8 ρ x f,q8 ρ x g⟫_ℂ =
   ∫ y:R3,((Real.exp (-‖y - x‖^2 / (2*ρ^2)):ℝ):ℂ) *starRingEnd ℂ ((f:R3→ℂ) y)*(g:R3→ℂ) y:=by
 rw [L2.inner_def]
 refine iCA ?_
 filter_upwards [z7 ρ x f,z7 ρ x g] with y hf hg
 rw [hf,hg,RCLike.inner_apply',map_mul]
 dsimp only [v1]
 rw [Complex.conj_ofReal]
 have hexp:((Real.exp (-‖y - x‖^2 / (4*ρ^2)):ℝ):ℂ)*((Real.exp (-‖y - x‖^2 / (4*ρ^2)):ℝ):ℂ) = ((Real.exp (-‖y - x‖^2 / (2*ρ^2)):ℝ):ℂ):=by
  rw [← Complex.ofReal_mul,← Real.exp_add];congr 2;ring
 rw [← hexp];ring
lemma v0 {ρ:ℝ} (hρ:0 < ρ) (x:R3) (f:qa) :
  ∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2 ≤
   Real.exp (1 / 2:ℝ)*‖q8 ρ x f‖^2:=by
 rw [zn,← iCM]
 have hS:MeasurableSet {y:R3 | ‖y - x‖ ≤ ρ} :=
  mLe (cId.sub cC).norm.measurable mC
 rw [← iInd hS]
 have hint_rhs:Integrable (fun y:R3=>Real.exp (1 / 2:ℝ)*(Real.exp (-‖y - x‖^2 / (2*ρ^2))*‖(f:R3→ℂ) y‖^2)) volume:=by
  refine ((Lp.memLp f).norm.integrable_sq.const_mul (Real.exp (1 / 2:ℝ))).mono' (((rCE.comp ((((cId.sub cC).norm.pow 2).neg).div_const _)).aestronglyMeasurable.mul ((Lp.memLp f).norm.aestronglyMeasurable.pow 2)).const_mul _) (oF fun y=>?_)
  rw [rN (by positivity)]
  have hexp:Real.exp (-‖y - x‖^2 / (2*ρ^2)) ≤ 1:=by
   rw [Real.exp_le_one_iff]
   have:0 ≤ ‖y - x‖^2 / (2*ρ^2):=by positivity
   linarith [show -‖y - x‖^2 / (2*ρ^2)=-(‖y - x‖^2 / (2*ρ^2)) by ring]
  exact mL (mul_le_of_le_one_left (sN _) hexp) (Real.exp_pos _).le
 refine integral_mono ((Lp.memLp f).norm.integrable_sq.indicator hS) hint_rhs fun y=>?_
 by_cases hy:y ∈ {y:R3 | ‖y - x‖ ≤ ρ}
 ·rw [iM hy,← mul_assoc,← Real.exp_add]
  have hge:1 ≤ Real.exp (1 / 2+-‖y - x‖^2 / (2*ρ^2)):=by
   rw [Real.one_le_exp_iff]
   have hsq:‖y - x‖^2 ≤ ρ^2:=pLP (nN _) hy 2
   have hdiv:‖y - x‖^2 / (2*ρ^2) ≤ 1 / 2:=by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only [hsq]
   linarith [show -‖y - x‖^2 / (2*ρ^2)=-(‖y - x‖^2 / (2*ρ^2)) by ring]
  exact le_mul_of_one_le_left (sN _) hge
 ·rw [iNM hy];positivity
private lemma zkρ2 {ρ:ℝ} (hρ:0 < ρ) :
  ∫ u:R3,Real.exp (-(3 / (4*ρ^2))*‖u‖^2)=((4*π / 3)*ρ^2)^(3 / 2:ℝ):=by
 have hg_int:Integrable (fun u:R3=>Real.exp (-(3 / (4*ρ^2))*‖u‖^2)) volume:=by
  have h:=qx (by positivity:(0:ℝ) < 3 / (4*ρ^2)) (0:R3)
  exact h.congr (oF fun u=>by dsimp only;rw [sub_zero])
 set b:ℂ:=((3 / (4*ρ^2):ℝ):ℂ)
 have hb_re:0 < b.re:=by dsimp only [b];rw [Complex.ofReal_re];positivity
 have hgf:=fourier_gaussian_innerProductSpace (V:=R3) hb_re (0:R3)
 have hdim:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
 rw [hdim] at hgf
 have hLHS:𝓕 (fun u:R3=>Complex.exp (-b*((‖u‖:ℂ)^2))) (0:R3) = (((∫ u:R3,Real.exp (-(3 / (4*ρ^2))*‖u‖^2):ℝ):ℂ)):=by
  rw [Real.fourier_eq]
  have hsimp:(fun u:R3=>fourierChar (-⟪u,(0:R3)⟫_ℝ) • Complex.exp (-b*((‖u‖:ℂ)^2))) = fun u=>Complex.ofRealCLM (Real.exp (-(3 / (4*ρ^2))*‖u‖^2)):=by
   ext u
   have hfc0:(fourierChar (0:ℝ):ℂ)=1:=by simp [fCa]
   rw [inner_zero_right,neg_zero,cSmd,hfc0,one_mul]
   dsimp only [b];rw [Complex.ofRealCLM_apply,Complex.ofReal_exp]
   congr 1;push_cast;ring
  rw [hsimp,Complex.ofRealCLM.integral_comp_comm hg_int];rfl
 rw [hLHS] at hgf
 have hRHS:((π:ℂ) / b)^(((3:ℕ):ℂ) / 2)*Complex.exp (-(π:ℂ)^2*((‖(0:R3)‖:ℂ)^2) / b) = (((((4*π / 3)*ρ^2)^(3 / 2:ℝ):ℝ):ℂ)):=by
  simp only [norm_zero,Complex.ofReal_zero,zero_pow (by norm_num:2 ≠ 0),mul_zero,zero_div,Complex.exp_zero,mul_one]
  have hdiv:(π:ℂ) / b=(((4*π / 3)*ρ^2:ℝ):ℂ):=by
   dsimp only [b];push_cast;field_simp [hρ.ne']
  rw [hdiv,show (((3:ℕ):ℂ) / 2)=((3 / 2:ℝ):ℂ) by push_cast;rfl,← Complex.ofReal_cpow (by positivity)]
 rw [hRHS] at hgf
 exact_mod_cast congr_arg Complex.re hgf
lemma wI {ρ:ℝ} (hρ:0 < ρ) (x:R3) (f:qa) {v:R3→ℂ}
  (hfv:(f:R3→ℂ) =ᵐ[volume] v) :
  oR (‖q8 ρ x f‖^2) ≤
   oR ((4*π / 3)*ρ^2)*(∫⁻ y:R3,oR (‖v y‖^6))^(1 / 3:ℝ):=by
 rw [zn]
 have hint:Integrable (fun y:R3=>Real.exp (-‖y - x‖^2 / (2*ρ^2))*‖(f:R3→ℂ) y‖^2) volume:=by
  refine ((Lp.memLp f).norm.integrable_sq).mono' ((rCE.comp ((((cId.sub cC).norm.pow 2).neg).div_const _)).aestronglyMeasurable.mul ((Lp.memLp f).norm.aestronglyMeasurable.pow 2)) (oF fun y=>?_)
  rw [rN (by positivity)]
  have hexp:Real.exp (-‖y - x‖^2 / (2*ρ^2)) ≤ 1:=by
   rw [Real.exp_le_one_iff]
   have:0 ≤ ‖y - x‖^2 / (2*ρ^2):=by positivity
   linarith [show -‖y - x‖^2 / (2*ρ^2)=-(‖y - x‖^2 / (2*ρ^2)) by ring]
  exact mul_le_of_le_one_left (sN _) hexp
 rw [oFi hint (oF fun _=>by positivity)]
 have hcongr:(∫⁻ y:R3,oR (Real.exp (-‖y - x‖^2 / (2*ρ^2))*‖(f:R3→ℂ) y‖^2)) =
   ∫⁻ y:R3,oR (Real.exp (-‖y - x‖^2 / (2*ρ^2)))*oR (‖v y‖^2):=by
  refine lCA (hfv.mono fun y hy=>?_)
  dsimp only;rw [hy,oRm (Real.exp_nonneg _)]
 rw [hcongr]
 have hconj:Real.HolderConjugate (3 / 2:ℝ) 3:=by constructor <;> norm_num
 have hvm:AEStronglyMeasurable v volume:=(Lp.memLp f).aestronglyMeasurable.congr hfv
 have hgm:Measurable (fun y:R3=>oR (Real.exp (-‖y - x‖^2 / (2*ρ^2)))) :=
  eOR.measurable.comp
   (rCE.measurable.comp
    (((((cId.sub cC).norm.pow 2).neg).div_const (2*ρ^2)).measurable))
 have hhol:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (f:=fun y:R3=>oR (Real.exp (-‖y - x‖^2 / (2*ρ^2)))) (g:=fun y:R3=>oR (‖v y‖^2))
  hgm.aemeasurable
  (eOR.measurable.comp_aemeasurable (hvm.norm.aemeasurable.pow_const 2))
 have hgp:(∫⁻ y:R3,(oR (Real.exp (-‖y - x‖^2 / (2*ρ^2))))^(3 / 2:ℝ))^(1 / (3 / 2:ℝ)) = oR ((4*π / 3)*ρ^2):=by
  have hshift:∫⁻ y:R3,(oR (Real.exp (-‖y - x‖^2 / (2*ρ^2))))^(3 / 2:ℝ) =
    ∫⁻ u:R3,oR (Real.exp (-(3 / (4*ρ^2))*‖u‖^2)):=by
   have h1:(fun y:R3=>(oR (Real.exp (-‖y - x‖^2 / (2*ρ^2))))^(3 / 2:ℝ)) = fun y=>oR (Real.exp (-(3 / (4*ρ^2))*‖y - x‖^2)):=by
    ext y
    rw [oRp (Real.exp_nonneg _) (by norm_num:(0:ℝ) ≤ 3 / 2),← Real.exp_mul]
    congr 2;ring
   rw [h1,lintegral_sub_right_eq_self (fun u=>oR (Real.exp (-(3 / (4*ρ^2))*‖u‖^2))) x]
  have hg_int:Integrable (fun u:R3=>Real.exp (-(3 / (4*ρ^2))*‖u‖^2)) volume:=by
   have h:=qx (by positivity:(0:ℝ) < 3 / (4*ρ^2)) (0:R3)
   exact h.congr (oF fun u=>by dsimp only;rw [sub_zero])
  calc
   (∫⁻ y:R3,(oR (Real.exp (-‖y - x‖^2 / (2*ρ^2))))^(3 / 2:ℝ))^(1 / (3 / 2:ℝ))
    = (oR (∫ u:R3,Real.exp (-(3 / (4*ρ^2))*‖u‖^2)))^(1 / (3 / 2:ℝ)):=by
     rw [hshift,oFi hg_int (oF fun _=>Real.exp_nonneg _)]
   _=oR (((4*π / 3)*ρ^2)^(3 / 2:ℝ))^(1 / (3 / 2:ℝ)):=by
     rw [zkρ2 hρ]
   _=oR ((((4*π / 3)*ρ^2)^(3 / 2:ℝ))^(1 / (3 / 2:ℝ))) :=
     oRp (by positivity) (by norm_num)
   _=oR ((4*π / 3)*ρ^2):=by
     rw [← Real.rpow_mul (by positivity),show (3 / 2:ℝ)*(1 / (3 / 2:ℝ))=1 by norm_num,Real.rpow_one]
 have hv6:(∫⁻ y:R3,(oR (‖v y‖^2))^(3:ℝ))^(1 / 3:ℝ) = (∫⁻ y:R3,oR (‖v y‖^6))^(1 / 3:ℝ):=by
  congr 1;refine lC fun y=>?_
  rw [oRp (sN _) (by norm_num:(0:ℝ) ≤ 3),← Real.rpow_natCast ‖v y‖ 2,← Real.rpow_mul (nN _)]
  congr 1;norm_num
 rw [hgp,hv6] at hhol
 exact hhol
private lemma wl {a b:ℝ} {Kρ:ℝ→ℝ→ℝ≥0∞}
  (hKρ_m:Measurable (fun p:ℝ × ℝ=>Kρ p.1 p.2)) {B:ℝ≥0∞}
  (hKρ_int:∫⁻ s' in Ioi (0:ℝ),∫⁻ τ' in Ioi (0:ℝ),Kρ s' τ' ≤ B)
  {g:ℝ→ℝ≥0∞} (hg_m:Measurable g) :
  ∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s ≤
   B*∫⁻ s in Icc a b,g s:=by
 have hrew:(∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s) =
   ∫⁻ t in Icc a b,∫⁻ s in Icc a b,({p:ℝ × ℝ | p.2 < p.1}).indicator (fun p=>g p.2*∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)) (t,s):=by
  refine setLIntegral_congr_fun mIcc fun t ht=>?_
  rw [← lInd mIoo,← lInd mIcc]
  refine lCA ?_
  have hne:∀ᵐ s:ℝ ∂volume,s ≠ a:=measure_mono_null (fun s hs=>by simpa using hs) (measure_singleton a)
  filter_upwards [hne] with s hsa
  by_cases h1:s ∈ Ioo a t
  ·have hs_icc:s ∈ Icc a b:=⟨h1.1.le,h1.2.le.trans ht.2⟩
   have hmτ:Measurable (fun τ:ℝ=>Kρ (t - s) (τ - t)) :=
    hKρ_m.comp (mC.prodMk (mId.sub mC))
   rw [iM h1,iM hs_icc,iM (show (t,s) ∈ {p:ℝ × ℝ | p.2 < p.1} from h1.2),lintegral_mul_const _ hmτ,mul_comm]
  ·rw [iNM h1]
   by_cases hs_icc:s ∈ Icc a b
   ·rw [iM hs_icc,iNM]
    intro hst;exact h1 ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm hsa),hst⟩
   ·rw [iNM hs_icc]
 rw [hrew]
 have hm_in:Measurable (fun p:ℝ × ℝ=>∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)):=by
  have heq:(fun p:ℝ × ℝ=>∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)) = fun p=>∫⁻ τ:ℝ,({q:(ℝ × ℝ) × ℝ | q.1.1 < q.2∧q.2 < b}).indicator (fun q=>Kρ (q.1.1 - q.1.2) (q.2 - q.1.1)) (p,τ):=by
   ext p;rw [← lInd mIoo];refine lC fun τ=>?_
   simp only [indicator,mem_Ioo,mem_setOf_eq]
  rw [heq]
  exact Measurable.lintegral_prod_right' ((hKρ_m.comp (((mFst.comp mFst).sub (mSnd.comp mFst)).prodMk (mSnd.sub (mFst.comp mFst)))).indicator ((mLt (mFst.comp mFst) mSnd).inter (mLt mSnd mC)))
 have hm_sw:Measurable (fun p:ℝ × ℝ =>
   ({p:ℝ × ℝ | p.2 < p.1}).indicator (fun p=>g p.2*∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)) p) :=
  ((hg_m.comp mSnd).mul hm_in).indicator (mLt mSnd mFst)
 rw [lSwp hm_sw.aemeasurable]
 calc
  ∫⁻ s in Icc a b,∫⁻ t in Icc a b,
    ({p:ℝ × ℝ | p.2 < p.1}).indicator (fun p=>g p.2*∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)) (t,s)
   ≤ ∫⁻ s in Icc a b,g s*B:=by
    refine sLM mIcc fun s _=>?_
    have hpull:(∫⁻ t in Icc a b,({p:ℝ × ℝ | p.2 < p.1}).indicator
      (fun p=>g p.2*∫⁻ τ in Ioo p.1 b,Kρ (p.1 - p.2) (τ - p.1)) (t,s)) =
      g s*∫⁻ t in Icc a b,({t:ℝ | s < t}).indicator (fun t=>∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)) t:=by
     have hmt:Measurable (fun t:ℝ=>({t:ℝ | s < t}).indicator (fun t=>∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)) t) :=
      (hm_in.comp (mId.prodMk mC)).indicator (mLt mC mId)
     rw [← lintegral_const_mul _ hmt]
     refine lC fun t=>?_
     by_cases hst:s < t
     ·rw [iM (show (t,s) ∈ {p:ℝ × ℝ | p.2 < p.1} from hst),
       iM (show t ∈ {t:ℝ | s < t} from hst)]
     ·rw [iNM (show (t,s) ∉ {p:ℝ × ℝ | p.2 < p.1} from hst),
       iNM (show t ∉ {t:ℝ | s < t} from hst),mul_zero]
    rw [hpull]
    refine mul_le_mul' le_rfl ?_
    have hin_le:∀ t:ℝ,s < t→∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t) ≤ ∫⁻ τ' in Ioi (0:ℝ),Kρ (t - s) τ':=fun t _=>by
     have hsh:∫⁻ τ' in Ioi (0:ℝ),Kρ (t - s) τ'=∫⁻ τ in Ioi t,Kρ (t - s) (τ - t):=by
      rw [← lInd mIoi,← lInd mIoi,
       ← lintegral_sub_right_eq_self (fun u=>(Ioi (0:ℝ)).indicator (Kρ (t - s)) u) t]
      refine lC fun τ=>?_
      simp only [indicator,mem_Ioi,sub_pos]
     rw [hsh];exact lintegral_mono_set fun τ hτ=>hτ.1
    calc
     ∫⁻ t in Icc a b,({t:ℝ | s < t}).indicator (fun t=>∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)) t
      ≤ ∫⁻ t in Ioi s,∫⁻ τ' in Ioi (0:ℝ),Kρ (t - s) τ':=by
       rw [← lInd mIcc,← lInd mIoi]
       refine lM fun t=>?_
       by_cases hst:s < t
       ·rw [iM (show t ∈ Ioi s from hst)]
        by_cases ht:t ∈ Icc a b
        ·rw [iM ht,iM (show t ∈ {t:ℝ | s < t} from hst)];exact hin_le t hst
        ·rw [iNM ht];exact bot_le
       ·rw [iNM (show t ∉ Ioi s from hst)]
        by_cases ht:t ∈ Icc a b
        ·rw [iM ht,iNM (show t ∉ {t:ℝ | s < t} from hst)]
        ·rw [iNM ht]
     _=∫⁻ s' in Ioi (0:ℝ),∫⁻ τ' in Ioi (0:ℝ),Kρ s' τ':=by
       rw [← lInd mIoi,← lInd mIoi,
        ← lintegral_sub_right_eq_self (fun u=>(Ioi (0:ℝ)).indicator (fun s'=>∫⁻ τ' in Ioi (0:ℝ),Kρ s' τ') u) s]
       refine lC fun t=>?_
       simp only [indicator,mem_Ioi,sub_pos]
     _ ≤ B:=hKρ_int
  _=B*∫⁻ s in Icc a b,g s:=by
    rw [lintegral_mul_const _ hg_m,mul_comm]
private lemma wY {a b:ℝ} {Kρ:ℝ→ℝ→ℝ≥0∞}
  (hKρ_m:Measurable (fun p:ℝ × ℝ=>Kρ p.1 p.2)) {B:ℝ≥0∞}
  (hKρ_int:∫⁻ s' in Ioi (0:ℝ),∫⁻ τ' in Ioi (0:ℝ),Kρ s' τ' ≤ B)
  {g:ℝ→ℝ≥0∞} (hg_m:Measurable g) :
  ∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g τ ≤
   B*∫⁻ τ in Icc a b,g τ:=by
 have hneg_Icc:∀ (u v:ℝ) (f:ℝ→ℝ≥0∞),∫⁻ x in Icc u v,f x=∫⁻ x in Icc (-v) (-u),f (-x):=fun u v f=>by
  rw [← lInd mIcc,← lInd mIcc,← (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  refine lC fun x=>?_
  have hm:(-x ∈ Icc u v)↔(x ∈ Icc (-v) (-u)):=by
   simp only [mem_Icc];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases hx:x ∈ Icc (-v) (-u)
  ·rw [iM (hm.mpr hx),iM hx]
  ·rw [iNM (fun h=>hx (hm.mp h)),iNM hx]
 have hneg_Ioo:∀ (u v:ℝ) (f:ℝ→ℝ≥0∞),∫⁻ x in Ioo u v,f x=∫⁻ x in Ioo (-v) (-u),f (-x):=fun u v f=>by
  rw [← lInd mIoo,← lInd mIoo,← (Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  refine lC fun x=>?_
  have hm:(-x ∈ Ioo u v)↔(x ∈ Ioo (-v) (-u)):=by
   simp only [mem_Ioo];constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases hx:x ∈ Ioo (-v) (-u)
  ·rw [iM (hm.mpr hx),iM hx]
  ·rw [iNM (fun h=>hx (hm.mp h)),iNM hx]
 let K':ℝ→ℝ→ℝ≥0∞:=fun u v=>Kρ v u
 have hK'_m:Measurable (fun p:ℝ × ℝ=>K' p.1 p.2):=hKρ_m.comp (mSnd.prodMk mFst)
 have hK'_int:∫⁻ u in Ioi (0:ℝ),∫⁻ v in Ioi (0:ℝ),K' u v ≤ B:=by
  rw [lSwp hK'_m.aemeasurable];exact hKρ_int
 have h1:=wl hK'_m hK'_int (hg_m.comp measurable_neg) (a:=-b) (b:=-a)
 have hLHS:(∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g τ) =
   ∫⁻ t' in Icc (-b) (-a),∫⁻ s' in Ioo (-b) t',∫⁻ τ' in Ioo t' (-a),K' (t' - s') (τ' - t')*g (-s'):=by
  rw [hneg_Icc a b];refine lC fun t'=>?_
  rw [lSwp ((hKρ_m.comp ((mC.sub mFst).prodMk (mSnd.sub mC))).mul (hg_m.comp mSnd)).aemeasurable]
  rw [hneg_Ioo (-t') b,neg_neg]
  refine lC fun s'=>?_
  rw [hneg_Ioo a (-t'),neg_neg]
  refine lC fun τ'=>?_
  dsimp only [K'];congr 2 <;> ring
 rw [hLHS,hneg_Icc a b];exact h1
lemma wL {a b ρ:ℝ} (_hab:a ≤ b) (hρ:0 < ρ)
  {f:ℝ→ℝ} (hf_m:Measurable f) (_hf_nn:∀ s,0 ≤ f s)
  (hf2_int:IntegrableOn (fun s=>f s^2) (Icc a b) volume) :
  ∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,oR ((4*((t - s) / ρ^2)^2*((τ - t) / ρ^2)^2 +((t - s) / ρ^2+(τ - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f s*f τ)) ≤
   oR (22*ρ^4*∫ s in Icc a b,f s^2):=by
 let Kρ:ℝ→ℝ→ℝ≥0∞:=fun s' τ' =>
  oR ((4*(s' / ρ^2)^2*(τ' / ρ^2)^2+(s' / ρ^2+τ' / ρ^2)^2)^(-(3 / 4:ℝ)))
 have hKρ_m:Measurable (fun p:ℝ × ℝ=>Kρ p.1 p.2) :=
  eOR.measurable.comp
   ((((mC.mul ((mFst.div_const (ρ^2)).pow_const 2)).mul
    ((mSnd.div_const (ρ^2)).pow_const 2)).add
    (((mFst.div_const (ρ^2)).add (mSnd.div_const (ρ^2))).pow_const 2)).pow_const _)
 let g:ℝ→ℝ≥0∞:=fun s=>oR (f s^2 / 2)
 have hg_m:Measurable g:=eOR.measurable.comp ((hf_m.pow_const 2).div_const 2)
 have hg_int:∫⁻ s in Icc a b,g s=oR ((∫ s in Icc a b,f s^2) / 2):=by
  rw [← integral_div,oFi (hf2_int.div_const 2) (oF fun _=>by positivity)]
 have hHalf1:=wl hKρ_m (wo hρ) hg_m (a:=a) (b:=b)
 have hHalf2:=wY hKρ_m (wo hρ) hg_m (a:=a) (b:=b)
 have hstep1:∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,oR ((4*((t - s) / ρ^2)^2*((τ - t) / ρ^2)^2 +((t - s) / ρ^2+(τ - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f s*f τ)) ≤ (∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s) +(∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g τ):=by
  have hpt:∀ t s τ:ℝ,oR ((4*((t - s) / ρ^2)^2*((τ - t) / ρ^2)^2 +((t - s) / ρ^2+(τ - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f s*f τ)) ≤
    Kρ (t - s) (τ - t)*g s+Kρ (t - s) (τ - t)*g τ:=fun t s τ=>by
   dsimp only [Kρ,g]
   rw [← mul_add,← oRa (by positivity) (by positivity),← oRm (by positivity)]
   refine oRl (mL ?_ (by positivity))
   nlinarith only [sN (f s - f τ)]
  have hm_t:Measurable (fun t:ℝ=>∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s):=by
   let S3:Set (ℝ × ℝ × ℝ):={z | a < z.2.1∧z.2.1 < z.1∧z.1 < z.2.2∧z.2.2 < b}
   have hS3:MeasurableSet S3 :=
    (mLt mC (mFst.comp mSnd)).inter
     ((mLt (mFst.comp mSnd) mFst).inter
      ((mLt mFst (mSnd.comp mSnd)).inter
       (mLt (mSnd.comp mSnd) mC)))
   have heq:(fun t:ℝ=>∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s) = fun t=>∫⁻ s:ℝ,∫⁻ τ:ℝ,S3.indicator (fun z=>Kρ (z.1 - z.2.1) (z.2.2 - z.1)*g z.2.1) (t,s,τ):=by
    ext t;rw [← lInd mIoo];refine lC fun s=>?_
    by_cases hs:s ∈ Ioo a t
    ·rw [iM hs,← lInd mIoo];refine lC fun τ=>?_
     simp only [indicator,S3,mem_Ioo,mem_setOf_eq,hs.1,hs.2,true_and]
    ·rw [iNM hs];symm
     have h0:∀ τ:ℝ,S3.indicator (fun z=>Kρ (z.1 - z.2.1) (z.2.2 - z.1)*g z.2.1) (t,s,τ)=0:=fun τ=>by
      rw [iNM];intro h;exact hs ⟨h.1,h.2.1⟩
     simp [h0]
   rw [heq]
   have hg3:Measurable (fun z:ℝ × ℝ × ℝ=>Kρ (z.1 - z.2.1) (z.2.2 - z.1)*g z.2.1) :=
    (hKρ_m.comp ((mFst.sub (mFst.comp mSnd)).prodMk
     ((mSnd.comp mSnd).sub mFst))).mul
     (hg_m.comp (mFst.comp mSnd))
   have hg1:Measurable (fun p:ℝ × ℝ=>∫⁻ τ:ℝ,S3.indicator (fun z=>Kρ (z.1 - z.2.1) (z.2.2 - z.1)*g z.2.1) (p.1,p.2,τ)) :=
    Measurable.lintegral_prod_right' (f:=fun q:(ℝ × ℝ) × ℝ=>S3.indicator (fun z=>Kρ (z.1 - z.2.1) (z.2.2 - z.1)*g z.2.1) (q.1.1,q.1.2,q.2))
     ((hg3.indicator hS3).comp ((mFst.comp mFst).prodMk ((mSnd.comp mFst).prodMk mSnd)))
   exact Measurable.lintegral_prod_right' hg1
  have h1:∀ t,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,(Kρ (t - s) (τ - t)*g s+Kρ (t - s) (τ - t)*g τ) = (∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s) +(∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g τ):=fun t=>by
   have hin:∀ s,∫⁻ τ in Ioo t b,(Kρ (t - s) (τ - t)*g s+Kρ (t - s) (τ - t)*g τ) = (∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s)+(∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g τ):=fun s =>
    lintegral_add_left ((hKρ_m.comp (mC.prodMk (mId.sub mC))).mul mC) _
   simp_rw [hin]
   have hm_s:Measurable (fun s:ℝ=>∫⁻ τ in Ioo t b,Kρ (t - s) (τ - t)*g s) :=
    Measurable.lintegral_prod_right' (f:=fun p:ℝ × ℝ=>Kρ (t - p.1) (p.2 - t)*g p.1)
     ((hKρ_m.comp ((mC.sub mFst).prodMk (mSnd.sub mC))).mul
      (hg_m.comp mFst))
   exact lintegral_add_left hm_s _
  calc
   _ ≤ ∫⁻ t in Icc a b,∫⁻ s in Ioo a t,∫⁻ τ in Ioo t b,(Kρ (t - s) (τ - t)*g s+Kρ (t - s) (τ - t)*g τ) :=
     lM fun t=>lM fun s=>lM fun τ=>hpt t s τ
   _=_:=by simp_rw [h1];exact lintegral_add_left hm_t _
 calc
  _ ≤ (oR (22*ρ^4)*∫⁻ s in Icc a b,g s) +
      (oR (22*ρ^4)*∫⁻ s in Icc a b,g s):=hstep1.trans (add_le_add hHalf1 hHalf2)
  _=oR (22*ρ^4*∫ s in Icc a b,f s^2):=by
    have hnn:0 ≤ ∫ s in Icc a b,f s^2:=sIN mIcc fun _ _=>sN _
    rw [hg_int,← oRm (by positivity),← oRa (by positivity) (by positivity)]
    congr 1;ring
private def vk (ξ:R3):ℝ :=
 Real.smoothTransition ((4 - ‖ξ‖^2) / 3)
private def zO (n:ℤ) (ξ:R3):ℂ :=
 ((1 - vk (((2:ℝ)^n)⁻¹ • ξ):ℝ):ℂ)
private lemma z8 (n:ℤ):Continuous (zO n) :=
 cOR.comp
  (cC.sub (Real.smoothTransition.continuous.comp
   ((cC.sub ((continuous_const_smul (((2:ℝ)^n)⁻¹)).norm.pow 2)).div_const 3)))
private lemma zy (n:ℤ) (ξ:R3):‖zO n ξ‖ ≤ 1:=by
 dsimp only [zO,vk]
 rw [cNR,Real.norm_eq_abs,abs_le]
 have h0:=Real.smoothTransition.nonneg ((4 - ‖((2:ℝ)^n)⁻¹ • ξ‖^2) / 3)
 have h1:=Real.smoothTransition.le_one ((4 - ‖((2:ℝ)^n)⁻¹ • ξ‖^2) / 3)
 constructor <;> linarith
private def wi (n:ℤ):qa →L[ℂ] qa :=
 w5 (zO n) (z8 n).aestronglyMeasurable (zy n)
private def qS (f:SchwartzMap R3 ℂ):SchwartzMap R3 ℂ :=
 SchwartzMap.smulLeftCLM ℂ (fun x:R3=>((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)) f
private lemma wm (f:SchwartzMap R3 ℂ) (x:R3) :
  (qS f:R3→ℂ) x=((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)*(f:R3→ℂ) x:=by
 have hconj:Function.HasTemperateGrowth (fun y:R3=>starRingEnd ℂ ((f:R3→ℂ) y)) :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp f.hasTemperateGrowth
 have hg2:Function.HasTemperateGrowth (fun y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ)):=by
  have heq:(fun y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ)) = fun y=>(f:R3→ℂ) y*starRingEnd ℂ ((f:R3→ℂ) y):=by
   ext y;rw [Complex.mul_conj',Complex.ofReal_pow]
  rw [heq];exact f.hasTemperateGrowth.mul hconj
 have hg4:Function.HasTemperateGrowth (fun y:R3=>((‖(f:R3→ℂ) y‖^4:ℝ):ℂ)):=by
  have heq:(fun y:R3=>((‖(f:R3→ℂ) y‖^4:ℝ):ℂ)) = (fun y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ))^2:=by
   ext y;simp only [Pi.pow_apply];push_cast;ring
  rw [heq];exact hg2.pow 2
 unfold qS
 rw [SchwartzMap.smulLeftCLM_apply_apply hg4 f x];simp only [sEM]
private lemma v7 {l:ℝ} (s:Sln l) (n:ℤ)
  {t:ℝ} (ht:t ∈ Icc (-l) l) :
  ((wi n (zv s t):qa):R3→ℂ) =ᵐ[volume]
   fourierInv (fun ξ=>zO n ξ*fourier (s.u t) ξ):=by
 obtain ⟨fs,hfs⟩:=s.schwartz t ht
 have hu_eq:zv s t=fs.toLp 2 volume:=by
  apply Lp.ext
  filter_upwards [vh s ht,SchwartzMap.coeFn_toLp fs 2 volume] with x h1 h2
  rw [h1,h2,hfs]
 rw [hu_eq,hfs]
 exact wA (zO n) (z8 n).aestronglyMeasurable (zy n) fs
private lemma zW {l:ℝ} (s:Sln l) (n:ℤ)
  {t:ℝ} (ht:t ∈ Icc (-l) l) :
  ((wi n (qt s t):qa):R3→ℂ) =ᵐ[volume]
   fourierInv (fun ξ=>zO n ξ*fourier (fun y=>((‖s.u t y‖^4:ℝ):ℂ)*s.u t y) ξ):=by
 obtain ⟨fs,hfs⟩:=s.schwartz t ht
 set qs:=qS fs
 have hqs_eq:(qs:R3→ℂ)=fun y=>((‖s.u t y‖^4:ℝ):ℂ)*s.u t y:=by
  ext y;rw [wm,hfs]
 have hNL_eq:qt s t=qs.toLp 2 volume:=by
  apply Lp.ext
  filter_upwards [zA s ht,SchwartzMap.coeFn_toLp qs 2 volume] with x h1 h2
  rw [h1,h2,hqs_eq];push_cast;rfl
 rw [hNL_eq,← hqs_eq]
 exact wA (zO n) (z8 n).aestronglyMeasurable (zy n) qs
end DoubleDuhamelMollifierAndMain
section DoubleDuhamelMain
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
lemma wt {S:Set ℝ} {g:ℝ→qa} (hg:ContinuousOn g S) :
  ContinuousOn (fun t:ℝ=>q0 t (g t)) S:=by
 intro t₀ ht₀
 rw [ContinuousWithinAt,Metric.tendsto_nhds]
 intro ε hε
 have ht:=(Metric.continuousAt_iff'.mp ((qE (g t₀)).continuousAt (x:=t₀))) (ε / 2) (half_pos hε)
 have hg':=(Metric.tendsto_nhds.mp (hg t₀ ht₀)) (ε / 2) (half_pos hε)
 filter_upwards [nhdsWithin_le_nhds ht,hg'] with t ht1 hg1
 rw [dist_eq_norm]
 calc
  ‖q0 t (g t) - q0 t₀ (g t₀)‖
   = ‖q0 t (g t - g t₀)+(q0 t (g t₀) - q0 t₀ (g t₀))‖:=by
    rw [map_sub];congr 1;abel
  _ ≤ ‖q0 t (g t - g t₀)‖+‖q0 t (g t₀) - q0 t₀ (g t₀)‖:=nA _ _
  _=dist (g t) (g t₀)+dist (q0 t (g t₀)) (q0 t₀ (g t₀)):=by
    rw [(q0 t).norm_map,dist_eq_norm,dist_eq_norm]
  _ < ε / 2+ε / 2:=add_lt_add hg1 ht1
  _=ε:=add_halves ε
lemma wB {g:ℝ→qa} (hg:Continuous g) :
  Continuous (fun t:ℝ=>q0 t (g t)) :=
 continuousOn_univ.mp (wt hg.continuousOn)
lemma wc {S:Set R3} (hS:MeasurableSet S) (f g:qa) :
  |(∫ y in S,‖(f:R3→ℂ) y‖^2) - (∫ y in S,‖(g:R3→ℂ) y‖^2)| ≤
   ‖f - g‖*(‖f‖+‖g‖):=by
 let mS:R3→ℂ:=S.indicator (fun _=>(1:ℂ))
 have hmS_m:AEStronglyMeasurable mS volume:=aestronglyMeasurable_const.indicator hS
 have hmS_bd:∀ y:R3,‖mS y‖ ≤ 1:=fun y=>by
  dsimp only [mS];by_cases hy:y ∈ S
  ·rw [iM hy,norm_one]
  ·rw [iNM hy,norm_zero];norm_num
 set T:qa →L[ℂ] qa:=wV mS hmS_m hmS_bd
 have hT_norm:∀ h:qa,‖T h‖ ≤ ‖h‖:=fun h=>by
  have hle:‖T‖ ≤ max 1 0:=LinearMap.mkContinuous_norm_le _ (le_max_right _ _) _
  calc
   ‖T h‖ ≤ ‖T‖*‖h‖:=ContinuousLinearMap.le_opNorm _ _
   _ ≤ max 1 0*‖h‖:=mR hle (nN _)
   _=‖h‖:=by rw [max_eq_left (by norm_num:(0:ℝ) ≤ 1),one_mul]
 have hT_sq:∀ h:qa,∫ y in S,‖(h:R3→ℂ) y‖^2=‖T h‖^2:=fun h=>by
  rw [wy,← iInd hS]
  refine iCA ((wg mS hmS_m hmS_bd h).mono fun y hy=>?_)
  dsimp only [T];rw [hy];dsimp only [mS]
  by_cases hyS:y ∈ S
  ·rw [iM hyS,iM hyS,one_mul]
  ·rw [iNM hyS,iNM hyS,zero_mul,norm_zero,zero_pow (by norm_num)]
 rw [hT_sq f,hT_sq g,show ‖T f‖^2 - ‖T g‖^2=(‖T f‖ - ‖T g‖)*(‖T f‖+‖T g‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (nN _) (nN _))]
 have h1:|‖T f‖ - ‖T g‖| ≤ ‖f - g‖:=by
  calc
   |‖T f‖ - ‖T g‖| ≤ ‖T f - T g‖:=abs_norm_sub_norm_le _ _
   _=‖T (f - g)‖:=by rw [map_sub]
   _ ≤ ‖f - g‖:=hT_norm (f - g)
 exact mul_le_mul h1 (add_le_add (hT_norm f) (hT_norm g)) (add_nonneg (nN _) (nN _)) (nN _)
lemma w3 (ρ:ℝ) (f:qa) :
  BddAbove (range fun x:R3=>∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2):=by
 refine ⟨‖f‖^2,?_⟩;rintro _ ⟨x,rfl⟩;rw [wy]
 exact setIntegral_le_integral (Lp.memLp f).norm.integrable_sq (oF fun _=>sN _)
lemma wz (ρ:ℝ) (f:qa) :
  oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2) =
   ⨆ x:R3,oR (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2):=by
 refine le_antisymm ?_ (iSup_le fun x=>oRl (le_ciSup (w3 ρ f) x))
 by_cases htop:(⨆ x:R3,oR (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2))=⊤
 ·rw [htop];exact le_top
 ·rw [← oRt htop]
  refine oRl (ciSup_le fun x=>?_)
  have hx:=le_iSup (fun x:R3=>oR (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(f:R3→ℂ) y‖^2)) x
  rw [← oRt htop] at hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
lemma wb {a b ρ:ℝ} {w:ℝ→qa} (hw:ContinuousOn w (Icc a b)) :
  ContinuousOn (fun t=>⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t:R3→ℂ) y‖^2) (Icc a b):=by
 have hbdd:∀ t:ℝ,BddAbove (range fun x:R3=>∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t:R3→ℂ) y‖^2) :=
  fun t=>w3 ρ (w t)
 have hdiff:∀ t₁ t₂:ℝ,
   |(⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t₁:R3→ℂ) y‖^2) -
   (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t₂:R3→ℂ) y‖^2)| ≤
   ‖w t₁ - w t₂‖*(‖w t₁‖+‖w t₂‖):=fun t₁ t₂=>by
  have hone:∀ u v:ℝ,(⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w u:R3→ℂ) y‖^2) - (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w v:R3→ℂ) y‖^2) ≤
    ‖w u - w v‖*(‖w u‖+‖w v‖):=fun u v=>by
   rw [sub_le_iff_le_add]
   refine ciSup_le fun x=>?_
   have hS:MeasurableSet {y:R3 | ‖y - x‖ ≤ ρ} :=
    mLe (cId.sub cC).norm.measurable mC
   have h1:=(le_abs_self _).trans (wc hS (w u) (w v))
   have h2:∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w v:R3→ℂ) y‖^2 ≤
     ⨆ x':R3,∫ y in {y:R3 | ‖y - x'‖ ≤ ρ},‖(w v:R3→ℂ) y‖^2 :=
    le_ciSup (hbdd v) x
   linarith only [h1,h2]
  rw [abs_le];constructor
  ·have h:=hone t₂ t₁;rw [norm_sub_rev,add_comm ‖w t₂‖ ‖w t₁‖] at h;linarith only [h]
  ·exact hone t₁ t₂
 intro t₀ ht₀
 rw [ContinuousWithinAt,Metric.tendsto_nhds]
 intro ε hε
 have hlim_w:=Metric.tendsto_nhds.mp (hw t₀ ht₀)
 have hnorm_lim:=hlim_w 1 zero_lt_one
 set M0:ℝ:=2*‖w t₀‖+2
 have hM0_pos:0 < M0:=by positivity
 have hε_lim:=hlim_w (ε / M0) (div_pos hε hM0_pos)
 filter_upwards [hnorm_lim,hε_lim] with t ht1 ht2
 rw [Real.dist_eq]
 rw [dist_eq_norm] at ht1 ht2
 have hwt:‖w t‖ ≤ ‖w t₀‖+1:=by
  have:=norm_sub_norm_le (w t) (w t₀);linarith only [this,ht1]
 calc
  |(⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t:R3→ℂ) y‖^2) -
    (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(w t₀:R3→ℂ) y‖^2)|
   ≤ ‖w t - w t₀‖*(‖w t‖+‖w t₀‖):=hdiff t t₀
  _ ≤ ‖w t - w t₀‖*M0:=mL (by linarith only [hwt]) (nN _)
  _ < (ε / M0)*M0:=mul_lt_mul_of_pos_right ht2 hM0_pos
  _=ε:=div_mul_cancel₀ ε hM0_pos.ne'
lemma qP {g:ℝ→qa} (hg:Integrable g volume) (a:ℝ) :
  Continuous (fun t:ℝ=>∫ τ in a..t,g τ):=by
 have hreal:Continuous (fun t:ℝ=>∫ τ in a..t,‖g τ‖) :=
  intervalIntegral.continuous_primitive (fun u w=>hg.norm.intervalIntegrable) a
 rw [Metric.continuous_iff] at hreal ⊢
 intro t₀ ε hε
 obtain ⟨δ,hδ,hball⟩:=hreal t₀ ε hε
 refine ⟨δ,hδ,fun t ht=>?_⟩
 have h1:=hball t ht
 rw [dist_eq_norm,sub_eq_add_neg,add_comm,← intervalIntegral.integral_symm a t₀,intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable]
 rw [Real.dist_eq,sub_eq_add_neg,add_comm,← intervalIntegral.integral_symm a t₀,intervalIntegral.integral_add_adjacent_intervals hg.norm.intervalIntegrable hg.norm.intervalIntegrable] at h1
 rcases le_total t₀ t with hle | hle
 ·exact (intervalIntegral.norm_integral_le_integral_norm hle).trans_lt ((le_abs_self _).trans_lt h1)
 ·rw [intervalIntegral.integral_symm,norm_neg]
  rw [intervalIntegral.integral_symm,abs_neg] at h1
  exact (intervalIntegral.norm_integral_le_integral_norm hle).trans_lt ((le_abs_self _).trans_lt h1)
lemma zZ {l:ℝ} (s:Sln l) :
  ContinuousOn (zv s) (Icc (-l) l):=by
 have hint_all:IntegrableOn (fun τ=>q0 (-τ) (qt s τ)) (Icc (-l) l) volume :=
  qb (qG s)
 have hprim:ContinuousOn (fun t=>∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ)) (Icc (-l) l):=by
  have hint_ind:Integrable (fun τ=>(Icc (-l) l).indicator (fun τ=>q0 (-τ) (qt s τ)) τ) volume :=
   (iiIff mIcc).mpr hint_all
  have hc:Continuous (fun t=>∫ τ in (0:ℝ)..t,(Icc (-l) l).indicator (fun τ=>q0 (-τ) (qt s τ)) τ) :=
   qP hint_ind 0
  refine hc.continuousOn.congr fun t ht=>?_
  have h0:(0:ℝ) ∈ Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  refine intervalIntegral.integral_congr fun τ hτ=>?_
  have hτ_icc:τ ∈ Icc (-l) l:=by
   rcases le_total 0 t with h0t | ht0
   ·rw [uIcc_of_le h0t] at hτ;exact ⟨h0.1.trans hτ.1,hτ.2.trans ht.2⟩
   ·rw [uIcc_of_ge ht0] at hτ;exact ⟨ht.1.trans hτ.1,hτ.2.trans h0.2⟩
  rw [iM hτ_icc]
 have hc_rhs:ContinuousOn (fun t=>q0 t (zv s 0) -
   Complex.I • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qt s τ))) (Icc (-l) l) :=
  (qE (zv s 0)).continuousOn.sub
   ((continuous_const_smul Complex.I).comp_continuousOn (wt hprim))
 exact hc_rhs.congr fun t ht=>zJ s ht
end DoubleDuhamelMain
section DoubleDuhamelTheoremMain
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
open Classical
private lemma zb (f:SchwartzMap R3 ℂ) :
  Integrable (fun x:R3=>‖(f:R3→ℂ) x‖^(6 / 5:ℝ)) volume:=by
 have hdom:Integrable (fun x:R3=>‖(f:R3→ℂ) x‖+‖(f:R3→ℂ) x‖^2) volume :=
  f.integrable.norm.add (f.memLp 2 volume).norm.integrable_sq
 refine hdom.mono' (f.continuous.norm.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable (oF fun x=>?_)
 rw [rN (rNN (nN _) _)]
 set r:ℝ:=‖(f:R3→ℂ) x‖
 have hr:0 ≤ r:=nN _
 rcases le_total r 1 with hle | hge
 ·have h1:r^(6 / 5:ℝ) ≤ r:=by
   rcases eq_or_lt_of_le hr with hr0 | hpos
   ·rw [← hr0,Real.zero_rpow (by norm_num)]
   ·calc
     r^(6 / 5:ℝ) ≤ r^(1:ℝ):=Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num)
     _=r:=Real.rpow_one r
  linarith only [h1,sN r]
 ·have h1:r^(6 / 5:ℝ) ≤ r^2:=by
   calc
    r^(6 / 5:ℝ) ≤ r^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    _=r^2:=by rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  linarith only [h1,hr]
private lemma zP (n:ℤ) (f:SchwartzMap R3 ℂ) :
  ∃ g:SchwartzMap R3 ℂ,(g:R3→ℂ)=fourierInv (fun ξ=>zO n ξ*fourier (f:R3→ℂ) ξ):=by
 set M:ℝ:=(2:ℝ)^n
 have hM:0 < M:=by positivity
 let mLe:R3→ℂ:=fun ξ=>((vk (M⁻¹ • ξ):ℝ):ℂ)
 have hmLe_cd:ContDiff ℝ ∞ mLe:=by
  have hnorm:ContDiff ℝ ∞ (fun ξ:R3=>‖M⁻¹ • ξ‖^2):=by
   have heq:(fun ξ:R3=>‖M⁻¹ • ξ‖^2)=fun ξ=>⟪M⁻¹ • ξ,M⁻¹ • ξ⟫_ℝ:=by
    ext ξ;rw [real_inner_self_eq_norm_sq]
   rw [heq]
   have hl:ContDiff ℝ ∞ (fun ξ:R3=>M⁻¹ • ξ):=contDiff_id.const_smul M⁻¹
   exact hl.inner ℝ hl
  have hphi:ContDiff ℝ ∞ (fun ξ:R3=>vk (M⁻¹ • ξ)) :=
   Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnorm).div_const 3)
  exact Complex.ofRealCLM.contDiff.comp hphi
 have hmLe_cs:HasCompactSupport mLe:=by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*M)) fun ξ hξ=>?_
  rw [mem_closedBall,dZR]
  by_contra hgt
  push_neg at hgt
  have h1:2 ≤ ‖M⁻¹ • ξ‖:=by
   rw [norm_smul,rN (inv_nonneg.mpr hM.le),inv_mul_eq_div,le_div_iff₀ hM]
   linarith only [hgt]
  have h2:(4 - ‖M⁻¹ • ξ‖^2) / 3 ≤ 0:=by nlinarith only [h1]
  have h0:mLe ξ=0:=by
   dsimp only [mLe,vk]
   rw [Real.smoothTransition.zero_of_nonpos h2,Complex.ofReal_zero]
  exact hξ h0
 let mLeS:SchwartzMap R3 ℂ:=hmLe_cs.toSchwartzMap hmLe_cd
 let fLow:SchwartzMap R3 ℂ :=
  fourierInv (SchwartzMap.smulLeftCLM ℂ (mLeS:R3→ℂ) (fourier f))
 refine ⟨f - fLow,?_⟩
 ext x
 have h1:(f:R3→ℂ) x=fourierInv (fourier (f:R3→ℂ)) x:=by
  have h:=congrFun (congr_arg (fun h:SchwartzMap R3 ℂ=>(h:R3→ℂ)) ((FourierTransform.fourierCLE ℂ (SchwartzMap R3 ℂ)).symm_apply_apply f)) x
  change (fourierInv (fourier f):R3→ℂ) x=(f:R3→ℂ) x at h
  rw [congrFun (SchwartzMap.fourierInv_coe _) x,SchwartzMap.fourier_coe] at h
  exact h.symm
 have h2:(fLow:R3→ℂ) x=fourierInv (fun ξ=>mLe ξ*fourier (f:R3→ℂ) ξ) x:=by
  dsimp only [fLow]
  rw [congrFun (SchwartzMap.fourierInv_coe _) x]
  refine congr_arg (fun h:R3→ℂ=>fourierInv h x) (funext fun ξ=>?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply mLeS.hasTemperateGrowth,sEM,
   congrFun (SchwartzMap.fourier_coe f) ξ]
  rfl
 rw [SchwartzMap.sub_apply,h1,h2]
 have hint1:Integrable (fourier (f:R3→ℂ)) volume:=by
  have hF:(fourier f:R3→ℂ)=fourier (f:R3→ℂ):=SchwartzMap.fourier_coe f
  rw [← hF];exact (fourier f).integrable
 have hint2:Integrable (fun ξ=>mLe ξ*fourier (f:R3→ℂ) ξ) volume:=by
  have hF:(SchwartzMap.smulLeftCLM ℂ (mLeS:R3→ℂ) (fourier f):R3→ℂ) = fun ξ=>mLe ξ*fourier (f:R3→ℂ) ξ:=by
   ext ξ
   rw [SchwartzMap.smulLeftCLM_apply_apply mLeS.hasTemperateGrowth,sEM,
    congrFun (SchwartzMap.fourier_coe f) ξ]
   rfl
  rw [← hF];exact (SchwartzMap.smulLeftCLM ℂ (mLeS:R3→ℂ) (fourier f)).integrable
 have hsub_int:(∫ ξ:R3,fourierChar ⟪ξ,x⟫_ℝ • fourier (f:R3→ℂ) ξ) - (∫ ξ:R3,fourierChar ⟪ξ,x⟫_ℝ • (mLe ξ*fourier (f:R3→ℂ) ξ)) =
   ∫ ξ:R3,(fourierChar ⟪ξ,x⟫_ℝ • fourier (f:R3→ℂ) ξ -
    fourierChar ⟪ξ,x⟫_ℝ • (mLe ξ*fourier (f:R3→ℂ) ξ)) :=
  (integral_sub
   (hint1.norm.mono' ((cfC.comp (cId.inner cC)).aestronglyMeasurable.smul hint1.aestronglyMeasurable)
    (oF fun ξ=>by
     show ‖fourierChar ⟪ξ,x⟫_ℝ • fourier (f:R3→ℂ) ξ‖ ≤ ‖fourier (f:R3→ℂ) ξ‖
     rw [cSmd,nM,qd,one_mul]))
   (hint2.norm.mono' ((cfC.comp (cId.inner cC)).aestronglyMeasurable.smul hint2.aestronglyMeasurable)
    (oF fun ξ=>by
     show ‖fourierChar ⟪ξ,x⟫_ℝ • (mLe ξ*fourier (f:R3→ℂ) ξ)‖ ≤ ‖mLe ξ*fourier (f:R3→ℂ) ξ‖
     rw [cSmd,nM,qd,one_mul]))).symm
 rw [Real.fourierInv_eq,Real.fourierInv_eq,Real.fourierInv_eq,hsub_int]
 refine iCA (oF fun ξ=>?_)
 simp only [cSmd,zO,mLe,Complex.ofReal_sub,Complex.ofReal_one]
 ring
private lemma wx {α β:Type*} [TopologicalSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
  {S:Set α} (hS:MeasurableSet S) {g:α→β} (hg:ContinuousOn g S) :
  Measurable (S.indicator g):=by
 refine measurable_of_isOpen fun U hU=>?_
 have hopen_sub:IsOpen ((Subtype.val:S→α) ⁻¹' (g ⁻¹' U)) :=
  (continuousOn_iff_continuous_restrict.mp hg).isOpen_preimage U hU
 rw [isOpen_induced_iff] at hopen_sub
 obtain ⟨V,hV_open,hV_eq⟩:=hopen_sub
 have hpre:S.indicator g ⁻¹' U=(S ∩ V) ∪ (Sᶜ ∩ {x:α | (0:β) ∈ U}):=by
  ext x
  by_cases hx:x ∈ S
  ·simp only [mem_preimage,iM hx,mem_union,mem_inter_iff,mem_compl_iff,not_true_eq_false,false_and,or_false,hx,true_and]
   have hx':(⟨x,hx⟩:S) ∈ (Subtype.val:S→α) ⁻¹' V↔(⟨x,hx⟩:S) ∈ (Subtype.val:S→α) ⁻¹' (g ⁻¹' U):=by
    rw [hV_eq]
   exact hx'.symm
  ·simp only [mem_preimage,iNM hx,mem_union,mem_inter_iff,mem_compl_iff,hx,false_and,false_or,not_false_eq_true,true_and,mem_setOf_eq]
 rw [hpre]
 exact (hS.inter hV_open.measurableSet).union (hS.compl.inter (MeasurableSet.const _))
private lemma zC {M a b:ℝ} (hM:0 < M)
  {E:Set ℝ} (hEm:MeasurableSet E) (hEsub:E ⊆ Icc a b)
  {F:ℝ→R3→ℂ}
  (hFs:∀ t ∈ Icc a b,∃ Fs:SchwartzMap R3 ℂ,F t=Fs)
  (hFc:ContinuousOn (fun p:ℝ × R3=>F p.1 p.2) (Icc a b ×ˢ univ)) :
  Measurable (uncurry fun s x=>if s ∈ E then ∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s y else 0):=by
 let gR:ℕ→ℝ × R3→ℂ:=fun R p =>
  ∫ y in closedBall (0:R3) (R:ℝ),((gM M (p.2 - y):ℝ):ℂ)*F p.1 y
 let FR:ℕ→ℝ × R3→ℂ:=fun R=>(E ×ˢ univ).indicator (gR R)
 have hFR_meas:∀ R:ℕ,Measurable (FR R):=fun R=>by
  have hcont:ContinuousOn (gR R) (Icc a b ×ˢ univ):=by
   have hK:IsCompact (Icc a b ×ˢ closedBall (0:R3) (R:ℝ)) :=
    isCompact_Icc.prod (isCompact_closedBall (0:R3) (R:ℝ))
   obtain ⟨BF,hBF⟩:=hK.exists_bound_of_continuousOn (hFc.mono (prod_mono_right (subset_univ _)))
   set BF0:ℝ:=max BF 0
   set CM:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
   intro p₀ hp₀
   rw [ContinuousWithinAt]
   refine tendsto_integral_filter_of_dominated_convergence (fun _=>CM*BF0) ?_ ?_ (iOC (by exact measure_closedBall_lt_top.ne)) ?_
   ·filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨Fs,hFs'⟩:=hFs p.1 hp.1
    rw [hFs']
    exact ((cOR.comp ((qq M).comp (cC.sub cId))).mul
     Fs.continuous).aestronglyMeasurable
   ·filter_upwards [self_mem_nhdsWithin] with p hp
    filter_upwards [aRM mCB] with y hy
    rw [nM,cNR,rN (w4 hM _)]
    exact mul_le_mul (vg hM _) ((hBF (p.1,y) ⟨hp.1,hy⟩).trans (le_max_left _ _)) (nN _) (by positivity)
   ·filter_upwards [aRM mCB] with y _
    have hc1:ContinuousWithinAt (fun p:ℝ × R3=>((gM M (p.2 - y):ℝ):ℂ)) (Icc a b ×ˢ univ) p₀ :=
     (cOR.comp ((qq M).comp (cSnd.sub cC))).continuousWithinAt
    have hc2:ContinuousWithinAt (fun p:ℝ × R3=>F p.1 y) (Icc a b ×ˢ univ) p₀:=by
     have hmap:ContinuousWithinAt (fun p:ℝ × R3=>(p.1,y)) (Icc a b ×ˢ univ) p₀ :=
      (cFst.prodMk cC).continuousWithinAt
     have hmaps:MapsTo (fun p:ℝ × R3=>(p.1,y)) (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) :=
      fun p hp=>⟨hp.1,trivial⟩
     exact show ContinuousWithinAt ((fun q:ℝ × R3=>F q.1 q.2) ∘ fun p:ℝ × R3=>(p.1,y)) (Icc a b ×ˢ univ) p₀ from
      ContinuousWithinAt.comp (hFc (p₀.1,y) ⟨hp₀.1,trivial⟩) hmap hmaps
    exact hc1.mul hc2
  exact wx (hEm.prod MeasurableSet.univ) (hcont.mono (prod_mono_left hEsub))
 have hlim:∀ p:ℝ × R3,Tendsto (fun R:ℕ=>FR R p) atTop (𝓝 (uncurry (fun s x=>if s ∈ E then ∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s y else 0) p)):=fun p=>by
  dsimp only [FR,gR,uncurry]
  by_cases hp:p.1 ∈ E
  ·have hpmem:p ∈ E ×ˢ (univ:Set R3):=⟨hp,trivial⟩
   simp_rw [iM hpmem,if_pos hp]
   obtain ⟨Fs,hFs'⟩:=hFs p.1 (hEsub hp)
   set CM:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
   have heq_ind:∀ R:ℕ,∫ y in closedBall (0:R3) (R:ℝ),((gM M (p.2 - y):ℝ):ℂ)*F p.1 y =
     ∫ y:R3,(closedBall (0:R3) (R:ℝ)).indicator (fun y=>((gM M (p.2 - y):ℝ):ℂ)*F p.1 y) y :=
    fun R=>(iInd mCB).symm
   simp_rw [heq_ind]
   refine tendsto_integral_of_dominated_convergence (fun y=>CM*‖F p.1 y‖) (fun R=>by
     rw [hFs']
     exact (((cOR.comp ((qq M).comp (cC.sub cId))).mul
      Fs.continuous).aestronglyMeasurable).indicator mCB)
    (by rw [hFs'];exact Fs.integrable.norm.const_mul CM)
    (fun R=>oF fun y=>by
     by_cases hy:y ∈ closedBall (0:R3) (R:ℝ)
     ·rw [iM hy,nM,cNR,rN (w4 hM _)]
      exact mR (vg hM _) (nN _)
     ·rw [iNM hy,norm_zero];positivity)
    (oF fun y=>by
     refine tendsto_const_nhds.congr' ?_
     obtain ⟨R₀,hR₀⟩:=exists_nat_ge ‖y‖
     filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
     have hy:y ∈ closedBall (0:R3) (R:ℝ):=by
      rw [mem_closedBall,dZR]
      exact hR₀.trans (Nat.cast_le.mpr hR)
     exact (iM hy (fun y:R3=>((gM M (p.2 - y):ℝ):ℂ)*F p.1 y)).symm)
  ·have hpmem:p ∉ E ×ˢ (univ:Set R3):=fun h=>hp h.1
   simp_rw [iNM hpmem,if_neg hp]
   exact tendsto_const_nhds
 exact measurable_of_tendsto_metrizable hFR_meas (tendsto_pi_nhds.mpr hlim)
set_option maxHeartbeats 600000 in
private lemma zf {a b ρ:ℝ} (hρ:0 < ρ)
  (gF:ℝ→qa) (f1:ℝ→ℝ)
  (hgF_int:Integrable gF volume)
  (hgF_L1:∀ᵐ s' ∂volume,s' ∈ Icc a b →Integrable ((gF s':qa):R3→ℂ) volume∧∫ z:R3,‖((gF s':qa):R3→ℂ) z‖ ≤ f1 s')
  {t:ℝ} (ht:t ∈ Ioo a b) (x:R3) :
  oR ‖⟪q8 ρ x (-Complex.I • q0 t (∫ τ in Icc a t,q0 (-τ) (gF τ))),q8 ρ x (Complex.I • q0 t (∫ τ in Icc t b,q0 (-τ) (gF τ)))⟫_ℂ‖ ≤
   oR ((4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *∫⁻ s' in Ioo a t,∫⁻ τ' in Ioo t b,oR ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f1 s'*f1 τ')):=by
 have hUF_int1:IntegrableOn (fun s'=>q0 (-s') (gF s')) (Ioo a t) volume :=
  qb hgF_int.integrableOn
 have hUF_int2:IntegrableOn (fun τ'=>q0 (-τ') (gF τ')) (Ioo t b) volume :=
  qb hgF_int.integrableOn
 set A_op:qa →L[ℂ] qa:=(q8 ρ x).comp (q0 t).toContinuousLinearMap
 have hA_apply:∀ w:qa,A_op w=q8 ρ x (q0 t w):=fun _=>rfl
 have hb_eq:q8 ρ x (-Complex.I • q0 t (∫ τ in Icc a t,q0 (-τ) (gF τ))) =
   -Complex.I • ∫ s' in Ioo a t,A_op (q0 (-s') (gF s')):=by
  rw [map_smul,← setIntegral_congr_set Ioo_ae_eq_Icc,← hA_apply,← A_op.integral_comp_comm hUF_int1]
 have hd_eq:q8 ρ x (Complex.I • q0 t (∫ τ in Icc t b,q0 (-τ) (gF τ))) =
   Complex.I • ∫ τ' in Ioo t b,A_op (q0 (-τ') (gF τ')):=by
  rw [map_smul,← setIntegral_congr_set Ioo_ae_eq_Icc,← hA_apply,← A_op.integral_comp_comm hUF_int2]
 have hnorm_in:‖⟪q8 ρ x (-Complex.I • q0 t (∫ τ in Icc a t,q0 (-τ) (gF τ))),q8 ρ x (Complex.I • q0 t (∫ τ in Icc t b,q0 (-τ) (gF τ)))⟫_ℂ‖ =
   ‖∫ s' in Ioo a t,∫ τ' in Ioo t b,⟪q8 ρ x (q0 (t - s') (gF s')),q8 ρ x (q0 (t - τ') (gF τ'))⟫_ℂ‖:=by
  rw [hb_eq,hd_eq,inner_smul_left,inner_smul_right,nM,nM,RCLike.norm_conj,norm_neg,Complex.norm_I,one_mul,one_mul]
  congr 1
  set w2:qa:=∫ τ' in Ioo t b,A_op (q0 (-τ') (gF τ'))
  let L1:qa →L[ℝ] ℂ :=
   {toLinearMap :=
     {toFun:=fun u=>⟪u,w2⟫_ℂ
      map_add':=fun u1 u2=>inner_add_left u1 u2 w2
      map_smul':=fun r u=>by
       simp only [RingHom.id_apply]
       change ⟪(r:ℂ) • u,w2⟫_ℂ=(r:ℂ)*⟪u,w2⟫_ℂ
       rw [inner_smul_left,Complex.conj_ofReal] }
    cont:=cId.inner cC }
  change L1 (∫ s' in Ioo a t,A_op (q0 (-s') (gF s')))=_
  rw [← L1.integral_comp_comm (A_op.integrable_comp hUF_int1)]
  refine setIntegral_congr_fun mIoo fun s' _=>?_
  dsimp only [L1,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,w2]
  change (innerSL ℂ (A_op (q0 (-s') (gF s'))))
    (∫ τ' in Ioo t b,A_op (q0 (-τ') (gF τ')))=_
  rw [← (innerSL ℂ (A_op (q0 (-s') (gF s')))).integral_comp_comm (A_op.integrable_comp hUF_int2)]
  refine setIntegral_congr_fun mIoo fun τ' _=>?_
  change ⟪A_op (q0 (-s') (gF s')),A_op (q0 (-τ') (gF τ'))⟫_ℂ=_
  rw [hA_apply,hA_apply,qz,qz,← sub_eq_add_neg,← sub_eq_add_neg]
 rw [hnorm_in]
 have hprod_int:Integrable (fun z:ℝ × ℝ =>
   ‖⟪q8 ρ x (q0 (t - z.1) (gF z.1)),q8 ρ x (q0 (t - z.2) (gF z.2))⟫_ℂ‖)
   ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))):=by
  have hsm1:AEStronglyMeasurable (fun s'=>A_op (q0 (-s') (gF s'))) (volume.restrict (Ioo a t)) :=
   (A_op.integrable_comp hUF_int1).aestronglyMeasurable
  have hsm2:AEStronglyMeasurable (fun τ'=>A_op (q0 (-τ') (gF τ'))) (volume.restrict (Ioo t b)) :=
   (A_op.integrable_comp hUF_int2).aestronglyMeasurable
  have hsm:AEStronglyMeasurable (fun z:ℝ × ℝ =>
    ⟪q8 ρ x (q0 (t - z.1) (gF z.1)),q8 ρ x (q0 (t - z.2) (gF z.2))⟫_ℂ)
    ((volume.restrict (Ioo a t)).prod (volume.restrict (Ioo t b))):=by
   have heq:(fun z:ℝ × ℝ =>
     ⟪q8 ρ x (q0 (t - z.1) (gF z.1)),q8 ρ x (q0 (t - z.2) (gF z.2))⟫_ℂ) =
     fun z=>⟪A_op (q0 (-z.1) (gF z.1)),A_op (q0 (-z.2) (gF z.2))⟫_ℂ:=by
    ext z;rw [hA_apply,hA_apply,qz,qz,← sub_eq_add_neg,← sub_eq_add_neg]
   rw [heq];exact AEStronglyMeasurable.inner hsm1.comp_fst hsm2.comp_snd
  refine ((A_op.integrable_comp hUF_int1).norm.mul_prod (A_op.integrable_comp hUF_int2).norm).mono' hsm.norm (oF fun z=>?_)
  rw [rN (nN _)]
  have h1:A_op (q0 (-z.1) (gF z.1))=q8 ρ x (q0 (t - z.1) (gF z.1)):=by
   rw [hA_apply,qz,← sub_eq_add_neg]
  have h2:A_op (q0 (-z.2) (gF z.2))=q8 ρ x (q0 (t - z.2) (gF z.2)):=by
   rw [hA_apply,qz,← sub_eq_add_neg]
  rw [h1,h2];exact norm_inner_le_norm _ _
 have hle_dbl:‖∫ s' in Ioo a t,∫ τ' in Ioo t b,⟪q8 ρ x (q0 (t - s') (gF s')),q8 ρ x (q0 (t - τ') (gF τ'))⟫_ℂ‖ ≤
   ∫ s' in Ioo a t,∫ τ' in Ioo t b,‖⟪q8 ρ x (q0 (t - s') (gF s')),q8 ρ x (q0 (t - τ') (gF τ'))⟫_ℂ‖:=by
  calc
   _ ≤ ∫ s' in Ioo a t,‖∫ τ' in Ioo t b,
      ⟪q8 ρ x (q0 (t - s') (gF s')),
       q8 ρ x (q0 (t - τ') (gF τ'))⟫_ℂ‖:=nIL _
   _ ≤ ∫ s' in Ioo a t,∫ τ' in Ioo t b,
      ‖⟪q8 ρ x (q0 (t - s') (gF s')),
       q8 ρ x (q0 (t - τ') (gF τ'))⟫_ℂ‖:=by
     refine iMN (oF fun _=>nN _)
      hprod_int.integral_prod_left (oF fun s'=>nIL _)
 refine (oRl hle_dbl).trans ?_
 rw [oFi hprod_int.integral_prod_left
  (oF fun _=>iN fun _=>nN _),
  ← lCM _ _ oNt]
 refine lintegral_mono_ae ?_
 filter_upwards [hprod_int.prod_right_ae,aRM mIoo,ae_restrict_of_ae hgF_L1] with s' hs'_int hs'_ioo hs'_L1
 rw [oFi hs'_int (oF fun _=>nN _),← lCM _ _ oNt]
 refine lintegral_mono_ae ?_
 filter_upwards [aRM mIoo,ae_restrict_of_ae hgF_L1] with τ' hτ'_ioo hτ'_L1
 obtain ⟨hu1,hu1_le⟩:=hs'_L1 ⟨hs'_ioo.1.le,hs'_ioo.2.le.trans ht.2.le⟩
 obtain ⟨hv1,hv1_le⟩:=hτ'_L1 ⟨ht.1.le.trans hτ'_ioo.1.le,hτ'_ioo.2.le⟩
 rw [← oRm (by positivity)]
 refine oRl ?_
 rw [zS,show t - τ'=-(τ' - t) by ring]
 have hker:=zd hρ (sub_pos.mpr hs'_ioo.2) (sub_pos.mpr hτ'_ioo.1) x hu1 hv1
 refine hker.trans ?_
 have hmul:(∫ z:R3,‖((gF s':qa):R3→ℂ) z‖)*(∫ z':R3,‖((gF τ':qa):R3→ℂ) z'‖) ≤
   f1 s'*f1 τ' :=
  mul_le_mul hu1_le hv1_le (iN fun _=>nN _)
   ((iN fun _=>nN _).trans hu1_le)
 calc
  (4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *
    (4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +
     ((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ)) *
    (∫ z:R3,‖((gF s':qa):R3→ℂ) z‖)*(∫ z':R3,‖((gF τ':qa):R3→ℂ) z'‖)
   = (4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *
     ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +
      ((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ)) *
      ((∫ z:R3,‖((gF s':qa):R3→ℂ) z‖)*(∫ z':R3,‖((gF τ':qa):R3→ℂ) z'‖))):=by ring
  _ ≤ _:=mL (mL hmul (by positivity)) (by positivity)
set_option maxHeartbeats 1200000 in
open Classical in
private lemma zr
  {C_H C_R1 C_R2 C_S C_P:ℝ}
  (hCH:0 < C_H) (hCR1:0 < C_R1) (hCR2:0 < C_R2)
  (hCS_pos:0 < C_S) (hCH_le:C_H ≤ C_S) (hCR1_le:C_R1 ≤ C_S) (hCR2_le:C_R2 ≤ C_S)
  (hCP1:4*(4*π / 3)*Real.exp (1 / 2:ℝ)*C_S ≤ C_P)
  (hCP2:44*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ)) ≤ C_P)
  (hHom:∀ (a b:ℝ),a ≤ b→∀ (f:qa) (v:ℝ→R3→ℂ),Measurable (uncurry v) →(∀ t ∈ Icc a b,((q0 t f:qa):R3→ℂ) =ᵐ[volume] v t) →∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_H*‖f‖^2))
  (hRet:∀ (a b:ℝ),a ≤ b→∀ (F v:ℝ→R3→ℂ),Measurable (uncurry F)→(∀ s ∉ Icc a b,F s=0) →(∀ s,MemLp (F s) 2 volume)→Integrable (fun s=>‖q4 (F s)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →Measurable (uncurry v) →
   (∀ t ∈ Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q4 (F s))):qa):R3→ℂ) =ᵐ[volume] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_R1*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)))
  (hAdv:∀ (a b:ℝ),a ≤ b→∀ (F v:ℝ→R3→ℂ),Measurable (uncurry F)→(∀ s ∉ Icc a b,F s=0) →(∀ s,MemLp (F s) 2 volume)→Integrable (fun s=>‖q4 (F s)‖) volume →(∀ s,Integrable (fun x:R3=>‖F s x‖^(6 / 5:ℝ)) volume) →Integrable (fun s=>(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume →Measurable (uncurry v) →
   (∀ t ∈ Icc a b,((q0 t (∫ s in Icc t b,q0 (-s) (q4 (F s))):qa):R3→ℂ) =ᵐ[volume] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,oR (‖v t x‖^6))^(1 / 3:ℝ) ≤
    oR (C_R2*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6 / 5:ℝ))^(5 / 3:ℝ)))
  {l:ℝ} (s:Sln l)
  {a b:ℝ} (ha:-l ≤ a) (hab':a ≤ b) (hb:b ≤ l) (n:ℤ)
  (F G:ℝ→R3→ℂ)
  (hG_eq:∀ t x,G t x=fourierInv (fun ξ=>zO n ξ*fourier (fun y=>((‖s.u t y‖^4:ℝ):ℂ)*s.u t y) ξ) x - F t x)
  (hFs:∀ t ∈ Icc a b,∃ f:SchwartzMap R3 ℂ,F t=f)
  (hFc:ContinuousOn (fun p:ℝ × R3=>F p.1 p.2) (Icc a b ×ˢ univ))
  (hFint:IntegrableOn (fun t:ℝ=>(∫ x:R3,‖F t x‖)^2) (Icc a b) volume)
  (hGint:IntegrableOn (fun t:ℝ=>(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) (Icc a b) volume)
  {ρ:ℝ} (hρ:0 < ρ)
  (E:Set ℝ) (hEm:MeasurableSet E) (hEsub:E ⊆ Icc a b)
  (NL_ind NL_mk:ℝ→qa)
  (hNL_ind_def:∀ τ,NL_ind τ=(Icc a b).indicator (fun τ'=>wi n (qt s τ')) τ)
  (hNL_ind_int:Integrable NL_ind volume)
  (hNL_mk_sm:StronglyMeasurable NL_mk)
  (hE_eq:∀ τ ∈ E,NL_mk τ=wi n (qt s τ))
  (hE_ae:∀ᵐ τ ∂volume,τ ∈ E↔τ ∈ Icc a b)
  (hG_schwartz:∀ t ∈ Icc a b,∃ Gs:SchwartzMap R3 ℂ,G t=Gs)
  (f1_raw f1:ℝ→ℝ)
  (hf1_raw_def:∀ t,f1_raw t=(Icc a b).indicator (fun τ=>∫ x:R3,‖F τ x‖) t)
  (hf1_raw_int:Integrable f1_raw volume)
  (hf1_m:Measurable f1) (hf1_nn:∀ t,0 ≤ f1 t)
  (hf1_ae:∀ᵐ t ∂volume,f1 t=f1_raw t)
  (hf1_sq_int:IntegrableOn (fun t=>f1 t^2) (Icc a b) volume)
  (hf1_sq_eq:∫ t in Icc a b,f1 t^2=∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2)
  (hva_sq:‖wi n (zv s a)‖^2=∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2)
  (hvb_sq:‖wi n (zv s b)‖^2=∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2)
  (M:ℝ) (hM:0 < M) :
  ∫⁻ t in Icc a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(PM M (PM M (wi n (zv s t))):R3→ℂ) y‖^2) ≤
  oR (C_P*(ρ^2*((∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2) +(∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2) +(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) +ρ*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2))):=by
 set v:ℝ→qa:=fun t=>wi n (zv s t)
 set B_rhs:ℝ:=C_P*(ρ^2*((∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2) +(∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2) +(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) +ρ*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2))
 set CM:ℝ:=(M^2 / (4*π))^(3 / 2:ℝ)
 set v2:ℝ→qa:=fun t=>PM M (PM M (v t))
 let FM:ℝ→R3→ℂ:=fun s' x=>if s' ∈ E then ∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s' y else 0
 let NLM:ℝ→R3→ℂ:=fun s' x=>if s' ∈ E then ⟪qR hM x,NL_mk s'⟫_ℂ else 0
 let GM:ℝ→R3→ℂ:=fun s' x=>NLM s' x - FM s' x
 have hFM_m:Measurable (uncurry FM):=zC hM hEm hEsub hFs hFc
 have hNLM_m:Measurable (uncurry NLM):=by
  have h1:Measurable (fun p:ℝ × R3=>⟪qR hM p.2,NL_mk p.1⟫_ℂ) :=
   (((qW hM).stronglyMeasurable.comp_measurable mSnd).inner
    (hNL_mk_sm.comp_measurable mFst)).measurable
  have heq:uncurry NLM=(E ×ˢ univ).indicator (fun p:ℝ × R3=>⟪qR hM p.2,NL_mk p.1⟫_ℂ):=by
   ext ⟨s',x⟩;simp only [uncurry,NLM,indicator,mem_prod,mem_univ,and_true]
  rw [heq];exact h1.indicator (hEm.prod MeasurableSet.univ)
 have hGM_m:Measurable (uncurry GM):=hNLM_m.sub hFM_m
 have hGM_eq_conv:∀ s' ∈ E,∀ x:R3,GM s' x=∫ y:R3,((gM M (x - y):ℝ):ℂ)*G s' y:=fun s' hs' x=>by
  dsimp only [GM,NLM,FM]
  rw [if_pos hs',if_pos hs',hE_eq s' hs',ww hM x]
  have hNL_coe:=zW s n ⟨ha.trans (hEsub hs').1,(hEsub hs').2.trans hb⟩
  have h1:∫ y:R3,((gM M (x - y):ℝ):ℂ)*(wi n (qt s s'):R3→ℂ) y =
    ∫ y:R3,((gM M (x - y):ℝ):ℂ)*fourierInv (fun ξ=>zO n ξ*fourier (fun z=>((‖s.u s' z‖^4:ℝ):ℂ)*s.u s' z) ξ) y :=
   iCA (hNL_coe.mono fun y hy=>by dsimp only;rw [hy])
  rw [h1]
  obtain ⟨Fs,hFs'⟩:=hFs s' (hEsub hs')
  obtain ⟨fs,hfs⟩:=s.schwartz s' ⟨ha.trans (hEsub hs').1,(hEsub hs').2.trans hb⟩
  obtain ⟨gNL,hgNL⟩:=zP n (qS fs)
  have hq:(qS fs:R3→ℂ)=fun z=>((‖s.u s' z‖^4:ℝ):ℂ)*s.u s' z:=by
   ext z;rw [wm,hfs]
  have hint1:Integrable (fun y:R3=>((gM M (x - y):ℝ):ℂ) *fourierInv (fun ξ=>zO n ξ*fourier (fun z=>((‖s.u s' z‖^4:ℝ):ℂ)*s.u s' z) ξ) y) volume:=by
   rw [← hq,← hgNL]
   refine (gNL.integrable.norm.const_mul CM).mono' ((cOR.comp ((qq M).comp (cC.sub cId))).aestronglyMeasurable.mul
     gNL.continuous.aestronglyMeasurable)
    (oF fun y=>by
     rw [nM,cNR,rN (w4 hM _)]
     exact mR (vg hM _) (nN _))
  have hint2:Integrable (fun y:R3=>((gM M (x - y):ℝ):ℂ)*F s' y) volume:=by
   rw [hFs']
   refine (Fs.integrable.norm.const_mul CM).mono' ((cOR.comp ((qq M).comp (cC.sub cId))).aestronglyMeasurable.mul
     Fs.continuous.aestronglyMeasurable)
    (oF fun y=>by
     rw [nM,cNR,rN (w4 hM _)]
     exact mR (vg hM _) (nN _))
  rw [← integral_sub hint1 hint2]
  refine iCA (oF fun y=>?_)
  dsimp only;rw [hG_eq s' y];ring
 have hFM2_mem:∀ s':ℝ,MemLp (FM s') 2 volume:=fun s'=>by
  by_cases hs':s' ∈ E
  ·have heq:FM s'=fun x=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s' y:=by
    ext x;dsimp only [FM];rw [if_pos hs']
   rw [heq];obtain ⟨Fs,hFs'⟩:=hFs s' (hEsub hs');rw [hFs']
   exact (wO hM Fs.integrable).1
  ·have heq:FM s'=0:=by ext x;dsimp only [FM];rw [if_neg hs'];rfl
   rw [heq];exact MemLp.zero
 have hGM2_mem:∀ s':ℝ,MemLp (GM s') 2 volume:=fun s'=>by
  by_cases hs':s' ∈ E
  ·have heq:GM s'=fun x=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*G s' y:=funext (hGM_eq_conv s' hs')
   rw [heq];obtain ⟨Gs,hGs'⟩:=hG_schwartz s' (hEsub hs');rw [hGs']
   exact (wO hM Gs.integrable).1
  ·have heq:GM s'=0:=by ext x;dsimp only [GM,NLM,FM];rw [if_neg hs',if_neg hs',sub_zero];rfl
   rw [heq];exact MemLp.zero
 have hFM_toL2_sm:StronglyMeasurable (fun s'=>q4 (FM s')) :=
  q7 hFM_m hFM2_mem
 have hGM_toL2_sm:StronglyMeasurable (fun s'=>q4 (GM s')) :=
  q7 hGM_m hGM2_mem
 have hFM_norm_int:Integrable (fun s'=>‖q4 (FM s')‖) volume:=by
  refine (hf1_raw_int.const_mul (Real.sqrt CM)).mono' hFM_toL2_sm.norm.aestronglyMeasurable (oF fun s'=>?_)
  rw [rN (nN _),hf1_raw_def]
  by_cases hs':s' ∈ E
  ·have heq:FM s'=fun x=>∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s' y:=by
    ext x;dsimp only [FM];rw [if_pos hs']
   rw [heq,iM (hEsub hs')]
   obtain ⟨Fs,hFs'⟩:=hFs s' (hEsub hs');rw [hFs']
   exact (wO hM Fs.integrable).2
  ·have heq:FM s'=0:=by ext x;dsimp only [FM];rw [if_neg hs'];rfl
   rw [heq]
   have h0:q4 (0:R3→ℂ)=0:=by
    apply Lp.ext;exact (qg MemLp.zero).trans (Lp.coeFn_zero ℂ 2 volume).symm
   rw [h0,norm_zero]
   refine mul_nonneg (Real.sqrt_nonneg _) ?_
   by_cases h:s' ∈ Icc a b
   ·rw [iM h];exact iN fun _=>nN _
   ·rw [iNM h]
 have hGM_sum_eq:∀ s' ∈ E,q4 (GM s')+q4 (FM s')=PM M (wi n (qt s s')):=fun s' hs'=>by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (q4 (GM s')) (q4 (FM s')),qg (hGM2_mem s'),qg (hFM2_mem s'),qM hM (wi n (qt s s'))] with x h1 h2 h3 h4
  rw [h1,Pi.add_apply,h2,h3,h4]
  dsimp only [GM,NLM];rw [if_pos hs',hE_eq s' hs'];ring
 have hGM_norm_int:Integrable (fun s'=>‖q4 (GM s')‖) volume:=by
  refine (hNL_ind_int.norm.add hFM_norm_int).mono' hGM_toL2_sm.norm.aestronglyMeasurable (oF fun s'=>?_)
  rw [rN (nN _)]
  dsimp only [Pi.add_apply]
  by_cases hs':s' ∈ E
  ·have hsub:q4 (GM s')=PM M (wi n (qt s s')) - q4 (FM s') :=
    eq_sub_of_add_eq (hGM_sum_eq s' hs')
   rw [hsub,hNL_ind_def,iM (hEsub hs')]
   have h1:=wr M (wi n (qt s s'))
   have h2:=nS (PM M (wi n (qt s s'))) (q4 (FM s'))
   linarith only [h1,h2]
  ·have heq:GM s'=0:=by ext x;dsimp only [GM,NLM,FM];rw [if_neg hs',if_neg hs',sub_zero];rfl
   rw [heq]
   have h0:q4 (0:R3→ℂ)=0:=by
    apply Lp.ext;exact (qg MemLp.zero).trans (Lp.coeFn_zero ℂ 2 volume).symm
   rw [h0,norm_zero];exact add_nonneg (nN _) (nN _)
 let FM2:ℝ→R3→ℂ:=fun s' x=>if s' ∈ E then ⟪qR hM x,q4 (FM s')⟫_ℂ else 0
 let GM2:ℝ→R3→ℂ:=fun s' x=>if s' ∈ E then ⟪qR hM x,q4 (GM s')⟫_ℂ else 0
 have hGM2_m:Measurable (uncurry GM2):=by
  have h1:Measurable (fun p:ℝ × R3=>⟪qR hM p.2,q4 (GM p.1)⟫_ℂ) :=
   (((qW hM).stronglyMeasurable.comp_measurable mSnd).inner
    (hGM_toL2_sm.comp_measurable mFst)).measurable
  have heq:uncurry GM2=(E ×ˢ univ).indicator (fun p:ℝ × R3=>⟪qR hM p.2,q4 (GM p.1)⟫_ℂ):=by
   ext ⟨s',x⟩;simp only [uncurry,GM2,indicator,mem_prod,mem_univ,and_true]
  rw [heq];exact h1.indicator (hEm.prod MeasurableSet.univ)
 have hGM2_supp:∀ s' ∉ Icc a b,GM2 s'=0:=fun s' hs'=>by
  ext x;dsimp only [GM2];rw [if_neg (fun h=>hs' (hEsub h))];rfl
 have hGM2_toL2:∀ s':ℝ,q4 (GM2 s')=PM M (q4 (GM s'))∧MemLp (GM2 s') 2 volume:=fun s'=>by
  by_cases hs':s' ∈ E
  ·have hae:((PM M (q4 (GM s')):qa):R3→ℂ) =ᵐ[volume] GM2 s':=by
    refine (qM hM (q4 (GM s'))).mono fun x hx=>?_
    dsimp only [GM2];rw [if_pos hs'];exact hx
   have hmem:MemLp (GM2 s') 2 volume:=(Lp.memLp (PM M (q4 (GM s')))).ae_eq hae
   refine ⟨?_,hmem⟩
   apply Lp.ext
   filter_upwards [qg hmem,hae] with x h1 h2;rw [h1,← h2]
  ·have h0:GM2 s'=0:=by ext x;dsimp only [GM2];rw [if_neg hs'];rfl
   have hG0:GM s'=0:=by ext x;dsimp only [GM,NLM,FM];rw [if_neg hs',if_neg hs',sub_zero];rfl
   have ht0:q4 (0:R3→ℂ)=0:=by
    apply Lp.ext;exact (qg MemLp.zero).trans (Lp.coeFn_zero ℂ 2 volume).symm
   rw [h0,hG0,ht0,map_zero];exact ⟨rfl,MemLp.zero⟩
 have hFM2_toL2:∀ s':ℝ,q4 (FM2 s')=PM M (q4 (FM s'))∧MemLp (FM2 s') 2 volume:=fun s'=>by
  by_cases hs':s' ∈ E
  ·have hae:((PM M (q4 (FM s')):qa):R3→ℂ) =ᵐ[volume] FM2 s':=by
    refine (qM hM (q4 (FM s'))).mono fun x hx=>?_
    dsimp only [FM2];rw [if_pos hs'];exact hx
   have hmem:MemLp (FM2 s') 2 volume:=(Lp.memLp (PM M (q4 (FM s')))).ae_eq hae
   refine ⟨?_,hmem⟩
   apply Lp.ext
   filter_upwards [qg hmem,hae] with x h1 h2;rw [h1,← h2]
  ·have h0:FM2 s'=0:=by ext x;dsimp only [FM2];rw [if_neg hs'];rfl
   have hF0:FM s'=0:=by ext x;dsimp only [FM];rw [if_neg hs'];rfl
   have ht0:q4 (0:R3→ℂ)=0:=by
    apply Lp.ext;exact (qg MemLp.zero).trans (Lp.coeFn_zero ℂ 2 volume).symm
   rw [h0,hF0,ht0,map_zero];exact ⟨rfl,MemLp.zero⟩
 have hGM2_norm_int:Integrable (fun s'=>‖q4 (GM2 s')‖) volume:=by
  refine hGM_norm_int.mono' (q7 hGM2_m (fun s'=>(hGM2_toL2 s').2)).norm.aestronglyMeasurable (oF fun s'=>?_)
  rw [rN (nN _),(hGM2_toL2 s').1]
  exact wr M _
 have hGM2_65:∀ s':ℝ,Integrable (fun x:R3=>‖GM2 s' x‖^(6 / 5:ℝ)) volume ∧∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ) ≤ (Icc a b).indicator (fun τ=>∫ x:R3,‖G τ x‖^(6 / 5:ℝ)) s':=fun s'=>by
  by_cases hs':s' ∈ E
  ·have heq2:∀ x,GM2 s' x=∫ y:R3,((gM M (x - y):ℝ):ℂ)*GM s' y:=fun x=>by
    dsimp only [GM2];rw [if_pos hs',ww hM x]
    exact iCA ((qg (hGM2_mem s')).mono fun y hy=>by dsimp only;rw [hy])
   have heq1:∀ x,GM s' x=∫ y:R3,((gM M (x - y):ℝ):ℂ)*G s' y:=hGM_eq_conv s' hs'
   obtain ⟨Gs,hGs'⟩:=hG_schwartz s' (hEsub hs')
   have hGs_65:=zb Gs
   rw [← hGs'] at hGs_65
   have hGs_m:AEStronglyMeasurable (G s') volume:=by rw [hGs'];exact Gs.continuous.aestronglyMeasurable
   obtain ⟨h1_int,h1_le⟩:=zB hM hGs_m hGs_65
   simp_rw [← heq1] at h1_int h1_le
   obtain ⟨h2_int,h2_le⟩:=zB hM (hGM2_mem s').aestronglyMeasurable h1_int
   simp_rw [← heq2] at h2_int h2_le
   rw [iM (hEsub hs')]
   exact ⟨h2_int,h2_le.trans h1_le⟩
  ·have h0:GM2 s'=0:=by ext x;dsimp only [GM2];rw [if_neg hs'];rfl
   rw [h0]
   have hz:(fun x:R3=>‖(0:R3→ℂ) x‖^(6 / 5:ℝ))=fun _=>(0:ℝ):=by
    ext x;simp [Real.zero_rpow (by norm_num:(6 / 5:ℝ) ≠ 0)]
   rw [hz]
   refine ⟨integrable_zero _ _ _,?_⟩
   rw [integral_zero]
   by_cases h:s' ∈ Icc a b
   ·rw [iM h];exact iN fun _=>rNN (nN _) _
   ·rw [iNM h]
 have hGM2_65_L2:Integrable (fun s'=>(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume:=by
  have hsm:AEStronglyMeasurable (fun s'=>(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) volume:=by
   have hm1:Measurable (fun s'=>∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ)) :=
    ((cN.measurable.comp hGM2_m).pow_const _).stronglyMeasurable.integral_prod_right.measurable
   exact (hm1.pow_const _).aestronglyMeasurable
  refine ((iiIff mIcc).mpr hGint).mono' hsm (oF fun s'=>?_)
  rw [rN (rNN (iN fun _=>rNN (nN _) _) _)]
  have hle:=(hGM2_65 s').2
  by_cases h:s' ∈ Icc a b
  ·rw [iM h] at hle ⊢
   exact rLP (iN fun _=>rNN (nN _) _) hle (by norm_num)
  ·rw [iNM h] at hle ⊢
   have h0:∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ)=0 :=
    le_antisymm hle (iN fun _=>rNN (nN _) _)
   rw [h0,Real.zero_rpow (by norm_num)]
 have hGM2_L2L65_le:∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) ≤
   ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ):=by
  refine sIM hGM2_65_L2.integrableOn hGint mIcc fun s' hs'=>?_
  have hle:=(hGM2_65 s').2
  rw [iM hs'] at hle
  exact rLP (iN fun _=>rNN (nN _) _) hle (by norm_num)
 have hFM2_L1:∀ s' ∈ E,Integrable ((q4 (FM2 s'):qa):R3→ℂ) volume ∧∫ x:R3,‖((q4 (FM2 s'):qa):R3→ℂ) x‖ ≤ ∫ x:R3,‖F s' x‖:=fun s' hs'=>by
  have heq2:∀ x,FM2 s' x=∫ y:R3,((gM M (x - y):ℝ):ℂ)*FM s' y:=fun x=>by
   dsimp only [FM2];rw [if_pos hs',ww hM x]
   exact iCA ((qg (hFM2_mem s')).mono fun y hy=>by dsimp only;rw [hy])
  have heq1:∀ x,FM s' x=∫ y:R3,((gM M (x - y):ℝ):ℂ)*F s' y:=fun x=>by
   dsimp only [FM];rw [if_pos hs']
  obtain ⟨Fs,hFs'⟩:=hFs s' (hEsub hs')
  have hFs_int:Integrable (F s') volume:=by rw [hFs'];exact Fs.integrable
  obtain ⟨h1_int,h1_le⟩:=zj hM hFs_int
  simp_rw [← heq1] at h1_int h1_le
  obtain ⟨h2_int,h2_le⟩:=zj hM h1_int
  simp_rw [← heq2] at h2_int h2_le
  have hae:=qg (hFM2_toL2 s').2
  refine ⟨h2_int.congr hae.symm,?_⟩
  have hint_eq:∫ x:R3,‖((q4 (FM2 s'):qa):R3→ℂ) x‖=∫ x:R3,‖FM2 s' x‖ :=
   iCA (hae.mono fun x hx=>by dsimp only;rw [hx])
  rw [hint_eq]
  exact h2_le.trans h1_le
 have hGM_int:Integrable (fun τ=>q4 (GM τ)) volume :=
  hGM_norm_int.mono' hGM_toL2_sm.aestronglyMeasurable (oF fun _=>le_rfl)
 have hFM_int:Integrable (fun τ=>q4 (FM τ)) volume :=
  hFM_norm_int.mono' hFM_toL2_sm.aestronglyMeasurable (oF fun _=>le_rfl)
 have hGM2_int:Integrable (fun τ=>q4 (GM2 τ)) volume:=by
  have heq:(fun τ=>q4 (GM2 τ))=fun τ=>PM M (q4 (GM τ)):=funext fun τ=>(hGM2_toL2 τ).1
  rw [heq];exact (PM M).integrable_comp hGM_int
 have hFM2_int:Integrable (fun τ=>q4 (FM2 τ)) volume:=by
  have heq:(fun τ=>q4 (FM2 τ))=fun τ=>PM M (q4 (FM τ)):=funext fun τ=>(hFM2_toL2 τ).1
  rw [heq];exact (PM M).integrable_comp hFM_int
 let a_hom:ℝ→qa:=fun t=>q0 (t - a) (v2 a)
 let c_hom:ℝ→qa:=fun t=>q0 (t - b) (v2 b)
 let w_G_fwd:ℝ→qa:=fun t=>q0 t (∫ τ in a..t,q0 (-τ) (q4 (GM τ)))
 let w_G_bwd:ℝ→qa:=fun t=>q0 t (∫ τ in t..b,q0 (-τ) (q4 (GM τ)))
 let a_G:ℝ→qa:=fun t=>q0 t (∫ τ in Icc a t,q0 (-τ) (q4 (GM2 τ)))
 let c_G:ℝ→qa:=fun t=>q0 t (∫ τ in Icc t b,q0 (-τ) (q4 (GM2 τ)))
 let b_F:ℝ→qa:=fun t=>-Complex.I • q0 t (∫ τ in Icc a t,q0 (-τ) (q4 (FM2 τ)))
 let d_F:ℝ→qa:=fun t=>Complex.I • q0 t (∫ τ in Icc t b,q0 (-τ) (q4 (FM2 τ)))
 let va_hom:ℝ→R3→ℂ:=fun t x=>⟪qR hM x,q0 (t - a) (PM M (v a))⟫_ℂ
 let vc_hom:ℝ→R3→ℂ:=fun t x=>⟪qR hM x,q0 (t - b) (PM M (v b))⟫_ℂ
 let va_G:ℝ→R3→ℂ:=fun t x=>⟪qR hM x,w_G_fwd t⟫_ℂ
 let vc_G:ℝ→R3→ℂ:=fun t x=>⟪qR hM x,w_G_bwd t⟫_ℂ
 have hUG_int:Integrable (fun τ=>q0 (-τ) (q4 (GM τ))) volume :=
  integrableOn_univ.mp (qb (E:=univ) hGM_int.integrableOn)
 have hva_hom_m:Measurable (uncurry va_hom) :=
  (((qW hM).comp cSnd).inner
   ((qE _).comp (cFst.sub cC))).measurable
 have hvc_hom_m:Measurable (uncurry vc_hom) :=
  (((qW hM).comp cSnd).inner
   ((qE _).comp (cFst.sub cC))).measurable
 have hwfwd_cont:Continuous w_G_fwd :=
  wB (qP hUG_int a)
 have hwbwd_cont:Continuous w_G_bwd:=by
  have hprim:Continuous (fun t=>∫ τ in t..b,q0 (-τ) (q4 (GM τ))):=by
   have h1:Continuous (fun t=>-(∫ τ in b..t,q0 (-τ) (q4 (GM τ)))) :=
    (qP hUG_int b).neg
   exact h1.congr fun t=>(intervalIntegral.integral_symm b t).symm
  exact wB hprim
 have hva_G_m:Measurable (uncurry va_G) :=
  (((qW hM).comp cSnd).inner (hwfwd_cont.comp cFst)).measurable
 have hvc_G_m:Measurable (uncurry vc_G) :=
  (((qW hM).comp cSnd).inner (hwbwd_cont.comp cFst)).measurable
 have ha_hom_ae:∀ t ∈ Icc a b,((q0 t (q0 (-a) (v2 a)):qa):R3→ℂ) =ᵐ[volume] va_hom t:=fun t _=>by
  have h1:q0 t (q0 (-a) (v2 a))=PM M (q0 (t - a) (PM M (v a))):=by
   rw [qz,← sub_eq_add_neg,qB]
  rw [h1];exact qM hM _
 have hc_hom_ae:∀ t ∈ Icc a b,((q0 t (q0 (-b) (v2 b)):qa):R3→ℂ) =ᵐ[volume] vc_hom t:=fun t _=>by
  have h1:q0 t (q0 (-b) (v2 b))=PM M (q0 (t - b) (PM M (v b))):=by
   rw [qz,← sub_eq_add_neg,qB]
  rw [h1];exact qM hM _
 have ha_G_eq:∀ t ∈ Icc a b,a_G t=PM M (w_G_fwd t):=fun t ht=>by
  dsimp only [a_G,w_G_fwd]
  rw [qB,intervalIntegral.integral_of_le ht.1,setIntegral_congr_set Ioc_ae_eq_Icc,← (PM M).integral_comp_comm hUG_int.integrableOn]
  congr 1;refine setIntegral_congr_fun mIcc fun τ _=>?_
  rw [qB,(hGM2_toL2 τ).1]
 have hc_G_eq:∀ t ∈ Icc a b,c_G t=PM M (w_G_bwd t):=fun t ht=>by
  dsimp only [c_G,w_G_bwd]
  rw [qB,intervalIntegral.integral_of_le ht.2,setIntegral_congr_set Ioc_ae_eq_Icc,← (PM M).integral_comp_comm hUG_int.integrableOn]
  congr 1;refine setIntegral_congr_fun mIcc fun τ _=>?_
  rw [qB,(hGM2_toL2 τ).1]
 have ha_G_ae:∀ t ∈ Icc a b,((a_G t:qa):R3→ℂ) =ᵐ[volume] va_G t:=fun t ht=>by
  rw [ha_G_eq t ht];exact qM hM _
 have hc_G_ae:∀ t ∈ Icc a b,((c_G t:qa):R3→ℂ) =ᵐ[volume] vc_G t:=fun t ht=>by
  rw [hc_G_eq t ht];exact qM hM _
 have hduh_fwd:∀ t ∈ Icc a b,v2 t=(a_hom t - Complex.I • a_G t)+b_F t:=fun t ht=>by
  have hd:=zN s ⟨ha,hab'.trans hb⟩ ⟨ha.trans ht.1,ht.2.trans hb⟩ ht.1
  set T:qa →L[ℂ] qa:=(PM M).comp ((PM M).comp (wi n))
  have hTd:=congr_arg T hd
  have hT_schrod:∀ r w,T (q0 r w)=q0 r (T w):=fun r w=>by
   dsimp only [T,ContinuousLinearMap.comp_apply,wi]
   rw [qV,qB,qB]
  have hUNL_int:IntegrableOn (fun τ=>q0 (-τ) (qt s τ)) (Ioc a t) volume :=
   (qb (qG s)).mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha (ht.2.trans hb)))
  rw [map_sub,map_smul,hT_schrod,hT_schrod,← T.integral_comp_comm hUNL_int] at hTd
  have hint_eq:∫ τ in Ioc a t,T (q0 (-τ) (qt s τ)) = (∫ τ in Icc a t,q0 (-τ) (q4 (GM2 τ))) +(∫ τ in Icc a t,q0 (-τ) (q4 (FM2 τ))):=by
   rw [setIntegral_congr_set Ioc_ae_eq_Icc,← integral_add (qb hGM2_int.integrableOn)
     (qb hFM2_int.integrableOn)]
   refine setIntegral_congr_ae mIcc ?_
   filter_upwards [hE_ae] with τ hτ hτ_at
   have hτE:τ ∈ E:=hτ.mpr ⟨hτ_at.1,hτ_at.2.trans ht.2⟩
   rw [hT_schrod,← map_add]
   congr 1
   dsimp only [T,ContinuousLinearMap.comp_apply]
   rw [(hGM2_toL2 τ).1,(hFM2_toL2 τ).1,← map_add,hGM_sum_eq τ hτE]
  rw [hint_eq,map_add,smul_add] at hTd
  change v2 t=a_hom t - (Complex.I • a_G t+Complex.I • q0 t (∫ τ in Icc a t,q0 (-τ) (q4 (FM2 τ)))) at hTd
  dsimp only [b_F];rw [hTd,neg_smul];abel
 have hduh_bwd:∀ t ∈ Icc a b,v2 t=(c_hom t+Complex.I • c_G t)+d_F t:=fun t ht=>by
  have hd:=zF s ⟨ha.trans ht.1,ht.2.trans hb⟩ ⟨ha.trans hab',hb⟩ ht.2
  set T:qa →L[ℂ] qa:=(PM M).comp ((PM M).comp (wi n))
  have hTd:=congr_arg T hd
  have hT_schrod:∀ r w,T (q0 r w)=q0 r (T w):=fun r w=>by
   dsimp only [T,ContinuousLinearMap.comp_apply,wi]
   rw [qV,qB,qB]
  have hUNL_int:IntegrableOn (fun τ=>q0 (-τ) (qt s τ)) (Ioc t b) volume :=
   (qb (qG s)).mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc (ha.trans ht.1) hb))
  rw [map_add,map_smul,hT_schrod,hT_schrod,← T.integral_comp_comm hUNL_int] at hTd
  have hint_eq:∫ τ in Ioc t b,T (q0 (-τ) (qt s τ)) = (∫ τ in Icc t b,q0 (-τ) (q4 (GM2 τ))) +(∫ τ in Icc t b,q0 (-τ) (q4 (FM2 τ))):=by
   rw [setIntegral_congr_set Ioc_ae_eq_Icc,← integral_add (qb hGM2_int.integrableOn)
     (qb hFM2_int.integrableOn)]
   refine setIntegral_congr_ae mIcc ?_
   filter_upwards [hE_ae] with τ hτ hτ_tb
   have hτE:τ ∈ E:=hτ.mpr ⟨ht.1.trans hτ_tb.1,hτ_tb.2⟩
   rw [hT_schrod,← map_add]
   congr 1
   dsimp only [T,ContinuousLinearMap.comp_apply]
   rw [(hGM2_toL2 τ).1,(hFM2_toL2 τ).1,← map_add,hGM_sum_eq τ hτE]
  rw [hint_eq,map_add,smul_add] at hTd
  change v2 t=c_hom t+(Complex.I • c_G t+d_F t) at hTd
  rw [hTd];abel
 have hcross_le:∀ t ∈ Ioo a b,∀ x:R3,oR ‖⟪q8 ρ x (b_F t),q8 ρ x (d_F t)⟫_ℂ‖ ≤ oR ((4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *∫⁻ s' in Ioo a t,∫⁻ τ' in Ioo t b,oR ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f1 s'*f1 τ')):=fun t ht x =>
  zf hρ (fun s'=>q4 (FM2 s')) f1 hFM2_int
   (by
    filter_upwards [hE_ae,hf1_ae] with s' hs'_E hs'_f1 hs'_icc
    obtain ⟨h1,h2⟩:=hFM2_L1 s' (hs'_E.mpr hs'_icc)
    refine ⟨h1,h2.trans_eq ?_⟩
    rw [hs'_f1,hf1_raw_def,iM hs'_icc])
   ht x
 have hpt_t:∀ t ∈ Ioo a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v2 t:R3→ℂ) y‖^2) ≤ oR (2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2) *((∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖vc_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖vc_G t y‖^6))^(1 / 3:ℝ)) +oR (2*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *
     ∫⁻ s' in Ioo a t,∫⁻ τ' in Ioo t b,oR ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f1 s'*f1 τ')):=fun t ht=>by
  have ht_icc:t ∈ Icc a b:=Ioo_subset_Icc_self ht
  rw [wz ρ (v2 t)]
  refine iSup_le fun x=>?_
  have hdd:=zh (congr_arg (q8 ρ x) (hduh_fwd t ht_icc) |>.trans (map_add _ _ _)) (congr_arg (q8 ρ x) (hduh_bwd t ht_icc) |>.trans (map_add _ _ _))
  have ha_sq:‖q8 ρ x (a_hom t - Complex.I • a_G t)‖^2 ≤
    2*‖q8 ρ x (a_hom t)‖^2+2*‖q8 ρ x (a_G t)‖^2:=by
   rw [map_sub,map_smul]
   have htri:‖q8 ρ x (a_hom t) - Complex.I • q8 ρ x (a_G t)‖ ≤
     ‖q8 ρ x (a_hom t)‖+‖q8 ρ x (a_G t)‖:=by
    calc
     _ ≤ ‖q8 ρ x (a_hom t)‖+‖Complex.I • q8 ρ x (a_G t)‖:=nS _ _
     _=_:=by rw [norm_smul,Complex.norm_I,one_mul]
   nlinarith only [sN (‖q8 ρ x (a_hom t)‖ - ‖q8 ρ x (a_G t)‖),htri,nN (q8 ρ x (a_hom t) - Complex.I • q8 ρ x (a_G t)),nN (q8 ρ x (a_hom t)),nN (q8 ρ x (a_G t))]
  have hc_sq:‖q8 ρ x (c_hom t+Complex.I • c_G t)‖^2 ≤
    2*‖q8 ρ x (c_hom t)‖^2+2*‖q8 ρ x (c_G t)‖^2:=by
   rw [map_add,map_smul]
   have htri:‖q8 ρ x (c_hom t)+Complex.I • q8 ρ x (c_G t)‖ ≤
     ‖q8 ρ x (c_hom t)‖+‖q8 ρ x (c_G t)‖:=by
    calc
     _ ≤ ‖q8 ρ x (c_hom t)‖+‖Complex.I • q8 ρ x (c_G t)‖:=nA _ _
     _=_:=by rw [norm_smul,Complex.norm_I,one_mul]
   nlinarith only [sN (‖q8 ρ x (c_hom t)‖ - ‖q8 ρ x (c_G t)‖),htri,nN (q8 ρ x (c_hom t)+Complex.I • q8 ρ x (c_G t)),nN (q8 ρ x (c_hom t)),nN (q8 ρ x (c_G t))]
  have hball:=v0 hρ x (v2 t)
  have htot:∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v2 t:R3→ℂ) y‖^2 ≤
    Real.exp (1 / 2:ℝ)*(2*‖q8 ρ x (a_hom t)‖^2+2*‖q8 ρ x (a_G t)‖^2 +2*‖q8 ρ x (c_hom t)‖^2+2*‖q8 ρ x (c_G t)‖^2) +
    (2*Real.exp (1 / 2:ℝ))*‖⟪q8 ρ x (b_F t),q8 ρ x (d_F t)⟫_ℂ‖:=by
   have hepos:0 < Real.exp (1 / 2:ℝ):=Real.exp_pos _
   nlinarith only [hball,hdd,ha_sq,hc_sq,hepos]
  refine (oRl htot).trans ?_
  rw [oRa (by positivity) (by positivity),oRm (by positivity),oRm (by positivity)]
  refine add_le_add ?_ ?_
  ·have hL6_1:=wI hρ x (a_hom t) (v:=va_hom t) (by
    have h1:a_hom t=q0 t (q0 (-a) (v2 a)):=by
     dsimp only [a_hom];rw [qz,← sub_eq_add_neg]
    rw [h1];exact ha_hom_ae t ht_icc)
   have hL6_2:=wI hρ x (a_G t) (ha_G_ae t ht_icc)
   have hL6_3:=wI hρ x (c_hom t) (v:=vc_hom t) (by
    have h1:c_hom t=q0 t (q0 (-b) (v2 b)):=by
     dsimp only [c_hom];rw [qz,← sub_eq_add_neg]
    rw [h1];exact hc_hom_ae t ht_icc)
   have hL6_4:=wI hρ x (c_G t) (hc_G_ae t ht_icc)
   rw [show 2*‖q8 ρ x (a_hom t)‖^2+2*‖q8 ρ x (a_G t)‖^2 +2*‖q8 ρ x (c_hom t)‖^2+2*‖q8 ρ x (c_G t)‖^2 =
     2*(‖q8 ρ x (a_hom t)‖^2+‖q8 ρ x (a_G t)‖^2 +‖q8 ρ x (c_hom t)‖^2+‖q8 ρ x (c_G t)‖^2) by ring,
    oRm (by norm_num),
    oRa (by positivity) (by positivity),
    oRa (by positivity) (by positivity),
    oRa (by positivity) (by positivity)]
   calc
    oR (Real.exp (1 / 2:ℝ))*(oR 2 *
      (oR (‖q8 ρ x (a_hom t)‖^2)+oR (‖q8 ρ x (a_G t)‖^2) +
      oR (‖q8 ρ x (c_hom t)‖^2)+oR (‖q8 ρ x (c_G t)‖^2)))
     ≤ oR (Real.exp (1 / 2:ℝ))*(oR 2 *
      (oR ((4*π / 3)*ρ^2)*(∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ) +
      oR ((4*π / 3)*ρ^2)*(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ) +
      oR ((4*π / 3)*ρ^2)*(∫⁻ y:R3,oR (‖vc_hom t y‖^6))^(1 / 3:ℝ) +
      oR ((4*π / 3)*ρ^2)*(∫⁻ y:R3,oR (‖vc_G t y‖^6))^(1 / 3:ℝ))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add hL6_1 hL6_2) hL6_3) hL6_4))
    _=_:=by
      rw [← mul_add,← mul_add,← mul_add,← mul_assoc,← mul_assoc,
       ← oRm (by positivity),← oRm (by positivity)]
      congr 2;ring
  ·calc
    oR (2*Real.exp (1 / 2:ℝ))*oR ‖⟪q8 ρ x (b_F t),q8 ρ x (d_F t)⟫_ℂ‖
     ≤ oR (2*Real.exp (1 / 2:ℝ)) *
      (oR ((4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *
       ∫⁻ s' in Ioo a t,∫⁻ τ' in Ioo t b,
        oR ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +
         ((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f1 s'*f1 τ'))) :=
      mul_le_mul' le_rfl (hcross_le t ht x)
    _=_:=by
      rw [← mul_assoc,← oRm (by positivity)];congr 2;ring
 have hL6_m:∀ (w:ℝ→R3→ℂ),Measurable (uncurry w) →Measurable (fun t:ℝ=>(∫⁻ y:R3,oR (‖w t y‖^6))^(1 / 3:ℝ)):=fun w hw =>
  (Measurable.lintegral_prod_right' (f:=fun p:ℝ × R3=>oR (‖w p.1 p.2‖^6))
   (eOR.measurable.comp ((cN.measurable.comp hw).pow_const 6))).pow_const _
 have hint_le:∫⁻ t in Icc a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v2 t:R3→ℂ) y‖^2) ≤ oR (2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2) *((∫⁻ t in Icc a b,(∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ)) +(∫⁻ t in Icc a b,(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ)) +(∫⁻ t in Icc a b,(∫⁻ y:R3,oR (‖vc_hom t y‖^6))^(1 / 3:ℝ)) +
    (∫⁻ t in Icc a b,(∫⁻ y:R3,oR (‖vc_G t y‖^6))^(1 / 3:ℝ))) +
   oR (2*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *∫⁻ t in Icc a b,∫⁻ s' in Ioo a t,∫⁻ τ' in Ioo t b,oR ((4*((t - s') / ρ^2)^2*((τ' - t) / ρ^2)^2 +((t - s') / ρ^2+(τ' - t) / ρ^2)^2)^(-(3 / 4:ℝ))*(f1 s'*f1 τ')):=by
  have hae_t:∀ᵐ t ∂volume.restrict (Icc a b),t ∈ Ioo a b:=by
   rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
   exact aRM mIoo
  have h1:=lintegral_mono_ae (hae_t.mono fun t ht=>hpt_t t ht)
  refine h1.trans_eq ?_
  have hm1:=hL6_m va_hom hva_hom_m
  have hm2:=hL6_m va_G hva_G_m
  have hm3:=hL6_m vc_hom hvc_hom_m
  have hm4:=hL6_m vc_G hvc_G_m
  have hm12:Measurable (fun t:ℝ=>(∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ)):=hm1.add hm2
  have hm123:Measurable (fun t:ℝ=>(∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖vc_hom t y‖^6))^(1 / 3:ℝ)):=hm12.add hm3
  have hm_all:Measurable (fun t:ℝ =>
    oR (2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2) *((∫⁻ y:R3,oR (‖va_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖va_G t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖vc_hom t y‖^6))^(1 / 3:ℝ) +(∫⁻ y:R3,oR (‖vc_G t y‖^6))^(1 / 3:ℝ))) :=
   (hm123.add hm4).const_mul _
  rw [lintegral_add_left hm_all,lCM _ _ oNt,lCM _ _ oNt,lintegral_add_left hm123,lintegral_add_left hm12,lintegral_add_left hm1]
 have hS1:=hHom a b hab' (q0 (-a) (v2 a)) va_hom hva_hom_m ha_hom_ae
 have hS2:=hRet a b hab' GM2 va_G hGM2_m hGM2_supp (fun s'=>(hGM2_toL2 s').2)
  hGM2_norm_int (fun s'=>(hGM2_65 s').1) hGM2_65_L2 hva_G_m ha_G_ae
 have hS3:=hHom a b hab' (q0 (-b) (v2 b)) vc_hom hvc_hom_m hc_hom_ae
 have hS4:=hAdv a b hab' GM2 vc_G hGM2_m hGM2_supp (fun s'=>(hGM2_toL2 s').2)
  hGM2_norm_int (fun s'=>(hGM2_65 s').1) hGM2_65_L2 hvc_G_m hc_G_ae
 have hS5:=wL hab' hρ hf1_m hf1_nn hf1_sq_int
 have hnorm_v2a:‖q0 (-a) (v2 a)‖^2 ≤ ‖v a‖^2:=by
  rw [(q0 (-a)).norm_map]
  exact pLP (nN _) ((wr M _).trans (wr M _)) 2
 have hnorm_v2b:‖q0 (-b) (v2 b)‖^2 ≤ ‖v b‖^2:=by
  rw [(q0 (-b)).norm_map]
  exact pLP (nN _) ((wr M _).trans (wr M _)) 2
 refine hint_le.trans ?_
 calc
  _ ≤ oR (2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2) *
      (oR (C_H*‖q0 (-a) (v2 a)‖^2) +
      oR (C_R1*∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) +
      oR (C_H*‖q0 (-b) (v2 b)‖^2) +
      oR (C_R2*∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) +
     oR (2*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ))) *
      oR (22*ρ^4*∫ s' in Icc a b,f1 s'^2) :=
    add_le_add (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4))
     (mul_le_mul' le_rfl hS5)
  _ ≤ oR B_rhs:=by
    have hGnn:0 ≤ ∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
     sIN mIcc fun _ _=>rNN (iN fun _=>rNN (nN _) _) _
    have hGnn':0 ≤ ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
     sIN mIcc fun _ _=>rNN (iN fun _=>rNN (nN _) _) _
    have hFnn:0 ≤ ∫ s' in Icc a b,(∫ x:R3,‖F s' x‖)^2 :=
     sIN mIcc fun _ _=>sN _
    rw [hf1_sq_eq,← oRa (by positivity) (by positivity),
     ← oRa (by positivity) (by positivity),
     ← oRa (by positivity) (by positivity),
     ← oRm (by positivity),← oRm (by positivity),
     ← oRa (by positivity) (by positivity)]
    refine oRl ?_
    have hρ_pow:ρ^(-(3:ℝ))*ρ^4=ρ:=by
     rw [← rpow_natCast ρ 4,← rpow_add hρ];norm_num
    have hterm1:2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2 *
      (C_H*‖q0 (-a) (v2 a)‖^2 +
      C_R1*(∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) +
      C_H*‖q0 (-b) (v2 b)‖^2 +
      C_R2*(∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) ≤
      C_P*(ρ^2*(‖v a‖^2+‖v b‖^2 +
       ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ))):=by
     have hsum_le:C_H*‖q0 (-a) (v2 a)‖^2 +
       C_R1*(∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) +
       C_H*‖q0 (-b) (v2 b)‖^2 +
       C_R2*(∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)) ≤
       2*C_S*(‖v a‖^2+‖v b‖^2 +
        ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ)):=by
      have h1:C_H*‖q0 (-a) (v2 a)‖^2 ≤ C_S*‖v a‖^2 :=
       mul_le_mul hCH_le hnorm_v2a (sN _) hCS_pos.le
      have h2:C_H*‖q0 (-b) (v2 b)‖^2 ≤ C_S*‖v b‖^2 :=
       mul_le_mul hCH_le hnorm_v2b (sN _) hCS_pos.le
      have h3:C_R1*∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) ≤
        C_S*∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
       mul_le_mul hCR1_le hGM2_L2L65_le hGnn hCS_pos.le
      have h4:C_R2*∫ s' in Icc a b,(∫ x:R3,‖GM2 s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) ≤
        C_S*∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
       mul_le_mul hCR2_le hGM2_L2L65_le hGnn hCS_pos.le
      nlinarith only [h1,h2,h3,h4,hCS_pos,sN ‖v a‖,sN ‖v b‖]
     calc
      _ ≤ 2*(4*π / 3)*Real.exp (1 / 2:ℝ)*ρ^2 *
        (2*C_S*(‖v a‖^2+‖v b‖^2 +
         ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) :=
        mL hsum_le (by positivity)
      _=(4*(4*π / 3)*Real.exp (1 / 2:ℝ)*C_S) *
        (ρ^2*(‖v a‖^2+‖v b‖^2 +
         ∫ s' in Icc a b,(∫ x:R3,‖G s' x‖^(6 / 5:ℝ))^(5 / 3:ℝ))):=by ring
      _ ≤ _:=mR hCP1 (by positivity)
    have hterm2:2*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *(22*ρ^4*∫ s' in Icc a b,(∫ x:R3,‖F s' x‖)^2) ≤
      C_P*(ρ*∫ s' in Icc a b,(∫ x:R3,‖F s' x‖)^2):=by
     have hrew:2*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))*ρ^(-(3:ℝ)) *(22*ρ^4*∫ s' in Icc a b,(∫ x:R3,‖F s' x‖)^2) = (44*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ))) *((ρ^(-(3:ℝ))*ρ^4)*∫ s' in Icc a b,(∫ x:R3,‖F s' x‖)^2):=by ring
     rw [hrew,hρ_pow]
     exact mR hCP2 (by positivity)
    dsimp only [B_rhs];rw [← hva_sq,← hvb_sq];linarith only [hterm1,hterm2]
set_option maxHeartbeats 600000 in
open Classical in
theorem main:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1:=by
 obtain ⟨C_H,hCH,hHom⟩:=wK
 obtain ⟨C_R1,hCR1,hRet⟩:=wk
 obtain ⟨C_R2,hCR2,hAdv⟩:=wX
 set C_S:ℝ:=max C_H (max C_R1 C_R2)
 have hCS_pos:0 < C_S:=lt_of_lt_of_le hCH (le_max_left _ _)
 have hCH_le:C_H ≤ C_S:=le_max_left _ _
 have hCR1_le:C_R1 ≤ C_S:=(le_max_left _ _).trans (le_max_right _ _)
 have hCR2_le:C_R2 ≤ C_S:=(le_max_right _ _).trans (le_max_right _ _)
 set C_P:ℝ:=max (4*(4*π / 3)*Real.exp (1 / 2:ℝ)*C_S) (44*Real.exp (1 / 2:ℝ)*(4*π)^(-(3 / 2:ℝ)))
 have hCP_pos:0 < C_P:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
 refine ⟨C_P,hCP_pos,?_⟩
 intro l hl s a b ha hab hb n F hFs hFc hFint G hGint ρ hρ
 have hab':a ≤ b:=hab.le
 set v:ℝ→qa:=fun t=>wi n (zv s t)
 have hv_cont:ContinuousOn v (Icc a b) :=
  ((wi n).continuous.comp_continuousOn (zZ s)).mono (Icc_subset_Icc ha hb)
 have hv_coe:∀ t ∈ Icc a b,((v t:qa):R3→ℂ) =ᵐ[volume]
   fourierInv (fun ξ=>zO n ξ*fourier (s.u t) ξ):=fun t ht =>
  v7 s n ⟨ha.trans ht.1,ht.2.trans hb⟩
 have hva_sq:‖v a‖^2=∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2:=by
  rw [wy (v a)]
  exact iCA ((hv_coe a ⟨le_rfl,hab'⟩).mono fun x hx=>by dsimp only;rw [hx])
 have hvb_sq:‖v b‖^2=∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2:=by
  rw [wy (v b)]
  exact iCA ((hv_coe b ⟨hab',le_rfl⟩).mono fun x hx=>by dsimp only;rw [hx])
 set B_rhs:ℝ:=C_P*(ρ^2*((∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2) +(∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2) +(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ))) +ρ*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2))
 have hB_nn:0 ≤ B_rhs:=by
  have h1:0 ≤ ∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u a) ξ) x‖^2:=iN fun _=>sN _
  have h2:0 ≤ ∫ x:R3,‖fourierInv (fun ξ=>zO n ξ*fourier (s.u b) ξ) x‖^2:=iN fun _=>sN _
  have h3:0 ≤ ∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6 / 5:ℝ))^(5 / 3:ℝ) :=
   sIN mIcc fun _ _=>rNN (iN fun _=>rNN (nN _) _) _
  have h4:0 ≤ ∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2:=sIN mIcc fun _ _=>sN _
  positivity
 have hNL_int:IntegrableOn (fun τ=>wi n (qt s τ)) (Icc a b) volume :=
  IntegrableOn.mono_set ((wi n).integrable_comp (qG s)) (Icc_subset_Icc ha hb)
 let NL_ind:ℝ→qa:=(Icc a b).indicator (fun τ=>wi n (qt s τ))
 have hNL_ind_int:Integrable NL_ind volume:=(iiIff mIcc).mpr hNL_int
 let NL_mk:ℝ→qa:=hNL_ind_int.aestronglyMeasurable.mk NL_ind
 have hNL_mk_sm:StronglyMeasurable NL_mk:=hNL_ind_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hNL_mk_ae:NL_ind =ᵐ[volume] NL_mk:=hNL_ind_int.aestronglyMeasurable.ae_eq_mk
 have hbad_null:volume {τ:ℝ | τ ∈ Icc a b∧NL_mk τ ≠ wi n (qt s τ)}=0:=by
  refine measure_mono_null (fun τ hτ=>?_) (ae_iff.mp hNL_mk_ae)
  change NL_ind τ ≠ NL_mk τ
  dsimp only [NL_ind];rw [iM hτ.1];exact hτ.2.symm
 obtain ⟨N_bad,hN_sub,hN_meas,hN_null⟩:=exists_measurable_superset_of_null hbad_null
 set E:Set ℝ:=Icc a b \ N_bad
 have hEm:MeasurableSet E:=mIcc.diff hN_meas
 have hEsub:E ⊆ Icc a b:=diff_subset
 have hE_eq:∀ τ ∈ E,NL_mk τ=wi n (qt s τ):=fun τ hτ=>by
  by_contra hne;exact hτ.2 (hN_sub ⟨hτ.1,hne⟩)
 have hE_ae:∀ᵐ τ ∂volume,τ ∈ E↔τ ∈ Icc a b:=by
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with τ hτ
  exact ⟨fun h=>h.1,fun h=>⟨h,hτ⟩⟩
 have hG_schwartz:∀ t ∈ Icc a b,∃ Gs:SchwartzMap R3 ℂ,G t=Gs:=fun t ht=>by
  obtain ⟨fs,hfs⟩:=s.schwartz t ⟨ha.trans ht.1,ht.2.trans hb⟩
  obtain ⟨gNL,hgNL⟩:=zP n (qS fs)
  obtain ⟨Fs,hFs'⟩:=hFs t ht
  refine ⟨gNL - Fs,?_⟩
  ext x
  change fourierInv (fun ξ=>zO n ξ*fourier (fun y=>((‖s.u t y‖^4:ℝ):ℂ)*s.u t y) ξ) x - F t x =
   (gNL:R3→ℂ) x - (Fs:R3→ℂ) x
  have hq:(qS fs:R3→ℂ)=fun y=>((‖s.u t y‖^4:ℝ):ℂ)*s.u t y:=by
   ext y;rw [wm,hfs]
  rw [hgNL,hq,hFs']
 have hF1_int_ab:IntegrableOn (fun t:ℝ=>∫ x:R3,‖F t x‖) (Icc a b) volume:=by
  have h1:IntegrableOn (fun t:ℝ=>1+(∫ x:R3,‖F t x‖)^2) (Icc a b) volume :=
   (iOC (by exact measure_Icc_lt_top.ne)).add hFint
  have hsm:AEStronglyMeasurable (fun t:ℝ=>∫ x:R3,‖F t x‖) (volume.restrict (Icc a b)):=by
   have hsq_sm:=hFint.aestronglyMeasurable
   have hsqrt_sm:AEStronglyMeasurable (fun t:ℝ=>Real.sqrt ((∫ x:R3,‖F t x‖)^2)) (volume.restrict (Icc a b)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hsq_sm
   refine hsqrt_sm.congr (oF fun t=>?_)
   exact Real.sqrt_sq (iN fun _=>nN _)
  refine h1.mono' hsm (oF fun t=>?_)
  rw [rN (iN fun _=>nN _)]
  nlinarith only [sN ((∫ x:R3,‖F t x‖) - 1)]
 let f1_raw:ℝ→ℝ:=(Icc a b).indicator (fun t=>∫ x:R3,‖F t x‖)
 have hf1_raw_int:Integrable f1_raw volume:=(iiIff mIcc).mpr hF1_int_ab
 let f1:ℝ→ℝ:=fun t=>max 0 (hf1_raw_int.aestronglyMeasurable.mk f1_raw t)
 have hf1_m:Measurable f1:=mC.max hf1_raw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
 have hf1_nn:∀ t,0 ≤ f1 t:=fun t=>le_max_left _ _
 have hf1_ae:∀ᵐ t ∂volume,f1 t=f1_raw t:=by
  filter_upwards [hf1_raw_int.aestronglyMeasurable.ae_eq_mk] with t ht
  dsimp only [f1];rw [← ht,max_eq_right]
  dsimp only [f1_raw]
  by_cases h:t ∈ Icc a b
  ·rw [iM h];exact iN fun _=>nN _
  ·rw [iNM h]
 have hf1_sq_int:IntegrableOn (fun t=>f1 t^2) (Icc a b) volume:=by
  refine hFint.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae hf1_ae,aRM mIcc] with t ht htm
  rw [ht];dsimp only [f1_raw];rw [iM htm]
 have hf1_sq_eq:∫ t in Icc a b,f1 t^2=∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2:=by
  refine setIntegral_congr_ae mIcc ?_
  filter_upwards [hf1_ae] with t ht htm
  rw [ht];dsimp only [f1_raw];rw [iM htm]
 have hM_bound:∀ (M:ℝ),0 < M →∫⁻ t in Icc a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(PM M (PM M (v t)):R3→ℂ) y‖^2) ≤ oR B_rhs:=fun M hM =>
  zr hCH hCR1 hCR2 hCS_pos hCH_le hCR1_le hCR2_le (le_max_left _ _) (le_max_right _ _)
   hHom hRet hAdv s ha hab' hb n F G (fun _ _=>rfl) hFs hFc hFint hGint hρ
   E hEm hEsub NL_ind NL_mk (fun _=>rfl) hNL_ind_int hNL_mk_sm hE_eq hE_ae hG_schwartz
   f1_raw f1 (fun _=>rfl) hf1_raw_int hf1_m hf1_nn hf1_ae hf1_sq_int hf1_sq_eq hva_sq hvb_sq M hM
 let Φ:ℕ→ℝ→ℝ≥0∞:=fun k t =>
  oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t)):R3→ℂ) y‖^2)
 have hΦ_am:∀ k:ℕ,AEMeasurable (Φ k) (volume.restrict (Icc a b)):=fun k=>by
  have hwk:ContinuousOn (fun t=>PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t))) (Icc a b) :=
   ((PM ((k:ℝ)+1)).continuous.comp (PM ((k:ℝ)+1)).continuous).comp_continuousOn hv_cont
  exact eOR.measurable.comp_aemeasurable ((wb hwk).aestronglyMeasurable mIcc).aemeasurable
 have hpt_liminf:∀ t ∈ Icc a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2) ≤
    liminf (fun k=>Φ k t) atTop:=fun t _=>by
  rw [wz ρ (v t)]
  refine iSup_le fun x=>?_
  have hball_tend:Tendsto (fun k:ℕ=>∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t)):R3→ℂ) y‖^2) atTop (𝓝 (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2)):=by
   rw [Metric.tendsto_nhds]
   intro ε hε
   have htend:=vf (v t)
   have hM0_pos:0 < 2*‖v t‖+1:=by positivity
   have h1:=(Metric.tendsto_nhds.mp htend) (ε / (2*‖v t‖+1)) (div_pos hε hM0_pos)
   filter_upwards [h1] with k hk
   rw [Real.dist_eq]
   rw [dist_eq_norm] at hk
   have hS:MeasurableSet {y:R3 | ‖y - x‖ ≤ ρ} :=
    mLe (cId.sub cC).norm.measurable mC
   have hdiff:=wc hS (PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t))) (v t)
   have hkn:‖PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t))‖ ≤ ‖v t‖ :=
    (wr _ _).trans (wr _ _)
   calc
    _ ≤ ‖PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t)) - v t‖ *
      (‖PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t))‖+‖v t‖):=hdiff
    _ ≤ ‖PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t)) - v t‖*(2*‖v t‖+1) :=
      mL (by linarith only [hkn]) (nN _)
    _ < (ε / (2*‖v t‖+1))*(2*‖v t‖+1):=mul_lt_mul_of_pos_right hk hM0_pos
    _=ε:=div_mul_cancel₀ ε hM0_pos.ne'
  have hof_tend:Tendsto (fun k:ℕ=>oR (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(PM ((k:ℝ)+1) (PM ((k:ℝ)+1) (v t)):R3→ℂ) y‖^2)) atTop (𝓝 (oR (∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2))) :=
   (eOR.tendsto _).comp hball_tend
  rw [← hof_tend.liminf_eq]
  refine liminf_le_liminf (oF fun k=>?_) (by isBoundedDefault) (by isBoundedDefault)
  dsimp only [Φ]
  exact oRl (le_ciSup (w3 ρ _) x)
 have hlint_v:∫⁻ t in Icc a b,oR (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2) ≤ oR B_rhs:=by
  calc
   _ ≤ ∫⁻ t in Icc a b,liminf (fun k=>Φ k t) atTop:=sLM mIcc hpt_liminf
   _ ≤ liminf (fun k=>∫⁻ t in Icc a b,Φ k t) atTop:=lintegral_liminf_le' hΦ_am
   _ ≤ oR B_rhs:=liminf_le_of_frequently_le'
     (oF fun k:ℕ=>hM_bound ((k:ℝ)+1) (by positivity)).frequently
 have hcont_lhs:ContinuousOn (fun t=>⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2) (Icc a b) :=
  wb hv_cont
 have hint_lhs:IntegrableOn (fun t=>⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2) (Icc a b) volume :=
  hcont_lhs.integrableOn_Icc
 have hnn_lhs:∀ t ∈ Icc a b,0 ≤ ⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2:=fun t _=>by
  exact (sIN (mLe (cId.sub cC).norm.measurable mC) fun _ _=>sN _).trans (le_ciSup (w3 ρ (v t)) (0:R3))
 have hcongr_lhs:∀ t ∈ Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖fourierInv (fun ξ=>zO n ξ*fourier (s.u t) ξ) y‖^2) = (⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2):=fun t ht=>by
  congr 1;ext x
  exact iCA (ae_restrict_of_ae ((hv_coe t ht).symm.mono fun y hy=>by dsimp only;rw [hy]))
 change ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖fourierInv (fun ξ=>zO n ξ*fourier (s.u t) ξ) y‖^2) ≤ B_rhs
 rw [setIntegral_congr_fun mIcc hcongr_lhs]
 have hof:oR (∫ t in Icc a b,⨆ x:R3,∫ y in {y:R3 | ‖y - x‖ ≤ ρ},‖(v t:R3→ℂ) y‖^2) ≤ oR B_rhs:=by
  rw [oFi hint_lhs ((aRM mIcc).mono hnn_lhs)]
  exact hlint_v
 exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hof
end DoubleDuhamelTheoremMain
end
end OMA.EndpointStrichartz

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 :=
  OMA.EndpointStrichartz.main
