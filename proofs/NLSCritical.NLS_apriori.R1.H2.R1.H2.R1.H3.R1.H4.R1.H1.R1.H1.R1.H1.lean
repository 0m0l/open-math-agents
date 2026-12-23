import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1`
(Killip-Visan 2012, Lemma 2.1: Besov endpoint Strichartz estimate on dyadic frequency projections).
Credit: @ssydyc2
-/

namespace OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
abbrev Sln:=NLSCritical.LocalSchwartzSolution
abbrev eR:=ENNReal.ofReal
abbrev FT:=Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ
abbrev vl {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev IgO {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f:α→E) (s:Set α) (μ:Measure α:=by volume_tac):=IntegrableOn f s μ
abbrev ASM {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α→β) (μ:Measure α:=by volume_tac):=AEStronglyMeasurable f μ
abbrev SMs {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α→β):=StronglyMeasurable f
abbrev Msb {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α→β):=Measurable f
abbrev MsS {α:Type*} [MeasurableSpace α] (s:Set α):=MeasurableSet s
abbrev SW:=SchwartzMap
abbrev fC:=Real.fourierChar
abbrev sR:=starRingEnd ℂ
abbrev cI:=Complex.I
abbrev HCS {α β:Type*} [TopologicalSpace α] [Zero β] (f:α→β):=HasCompactSupport f
abbrev MS:=MeasurableSpace
abbrev fIcc {α:Type*} [Preorder α] [LocallyFiniteOrder α] (a b:α):=Finset.Icc a b
lemma cNR (x:ℝ):‖(x:ℂ)‖=‖x‖:=Complex.norm_real x
lemma cOR:Continuous ((↑):ℝ→ℂ):=Complex.continuous_ofReal
lemma eOR:Continuous eR:=ENNReal.continuous_ofReal
lemma rCE:Continuous Real.exp:=Real.continuous_exp
lemma cCE:Continuous Complex.exp:=Complex.continuous_exp
lemma cCC:Continuous (starRingEnd ℂ):=Complex.continuous_conj
lemma cfC:Continuous Real.fourierChar:=Real.continuous_fourierChar
lemma cNZ {x:ℝ}:(x:ℂ)≠0↔x≠0:=Complex.ofReal_ne_zero
lemma nCj (z:ℂ):‖starRingEnd ℂ z‖=‖z‖:=Complex.norm_conj z
lemma fCa (t:ℝ):(Real.fourierChar t:ℂ)=Complex.exp (↑(2*π*t)*Complex.I):=Real.fourierChar_apply t
lemma rN {r:ℝ} (h:0≤r):‖r‖=r:=Real.norm_of_nonneg h
lemma eRm {p q:ℝ} (hp:0≤p):eR (p*q)=eR p*eR q:=ENNReal.ofReal_mul hp
lemma eRa {p q:ℝ} (hp:0≤p) (hq:0≤q):eR (p+q)=eR p+eR q:=ENNReal.ofReal_add hp hq
lemma eRp {p x:ℝ} (hp:0≤p) (hx:0≤x):eR p^x=eR (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
lemma eRl {p q:ℝ} (h:p≤q):eR p≤eR q:=ENNReal.ofReal_le_ofReal h
lemma eRt {a:ℝ≥0∞} (h:a≠⊤):eR a.toReal=a:=ENNReal.ofReal_toReal h
lemma toR {p:ℝ} (hp:0≤p):(eR p).toReal=p:=ENNReal.toReal_ofReal hp
lemma eRz:eR 0=0:=ENNReal.ofReal_zero
lemma eR1:eR 1=1:=ENNReal.ofReal_one
lemma eRpw {p:ℝ} (hp:0≤p) (n:ℕ):eR (p^n)=eR p^n:=ENNReal.ofReal_pow hp n
lemma eRpos {p:ℝ}:0<eR p↔0<p:=ENNReal.ofReal_pos
lemma eNt {p:ℝ}:eR p≠⊤:=ENNReal.ofReal_ne_top
lemma eRN {E:Type*} [SeminormedAddCommGroup E] (x:E):eR ‖x‖=‖x‖ₑ:=ofReal_norm x
lemma rNN {x:ℝ} (hx:0≤x) (y:ℝ):0≤x^y:=Real.rpow_nonneg hx y
lemma rLP {x y z:ℝ} (hx:0≤x) (hxy:x≤y) (hz:0≤z):x^z≤y^z:=Real.rpow_le_rpow hx hxy hz
lemma rP2 (x:ℝ):x^(2:ℝ)=x^2:=Real.rpow_two x
lemma mIcc {a b:ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
lemma mIoo {a b:ℝ}:MeasurableSet (Ioo a b):=measurableSet_Ioo
lemma mIoc {a b:ℝ}:MeasurableSet (Ioc a b):=measurableSet_Ioc
lemma mIoi {a:ℝ}:MeasurableSet (Ioi a):=measurableSet_Ioi
lemma mCB {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α] {x:α} {ε:ℝ}:MeasurableSet (closedBall x ε):=measurableSet_closedBall
lemma mLe {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a≤g a}:=measurableSet_le hf hg
lemma mLt {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a<g a}:=measurableSet_lt hf hg
lemma sEM {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
lemma cSmd (z:Circle) (w:ℂ):z•w=(z:ℂ)*w:=by rw[Circle.smul_def,smul_eq_mul]
lemma mFst {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.fst α β):=measurable_fst
lemma mSnd {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.snd α β):=measurable_snd
lemma mId {α:Type*} [MeasurableSpace α]:Measurable (@id α):=measurable_id
lemma cFst {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.fst α β):=continuous_fst
lemma cSnd {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.snd α β):=continuous_snd
lemma cId {α:Type*} [TopologicalSpace α]:Continuous (@id α):=continuous_id
lemma cN {E:Type*} [SeminormedAddCommGroup E]:Continuous (λ x:E=>‖x‖):=continuous_norm
lemma iM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∈s) (f:α→β):s.indicator f a=f a:=Set.indicator_of_mem h f
lemma iNM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∉s) (f:α→β):s.indicator f a=0:=Set.indicator_of_notMem h f
lemma oF {α:Type*} {p:α→Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma nN {E:Type*} [SeminormedAddCommGroup E] (x:E):0≤‖x‖:=norm_nonneg x
lemma nM {α:Type*} [SeminormedRing α] [NormMulClass α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma nA {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a+b‖≤‖a‖+‖b‖:=norm_add_le a b
lemma nS {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a-b‖≤‖a‖+‖b‖:=norm_sub_le a b
lemma sN (x:ℝ):0≤x^2:=sq_nonneg x
lemma mR {a b c:ℝ} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
lemma mL {a b c:ℝ} (h:b≤c) (ha:0≤a):a*b≤a*c:=mul_le_mul_of_nonneg_left h ha
lemma pLP {a b:ℝ} (ha:0≤a) (h:a≤b) (n:ℕ):a^n≤b^n:=pow_le_pow_left₀ ha h n
lemma dZR {E:Type*} [SeminormedAddCommGroup E] (a:E):dist a 0=‖a‖:=dist_zero_right a
lemma iN {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℝ} (h:∀ x,0≤f x):0≤∫ x,f x ∂μ:=integral_nonneg h
lemma iCA {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:α→E} (h:f=ᵐ[μ] g):∫ x,f x ∂μ=∫ x,g x ∂μ:=integral_congr_ae h
lemma iInd {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f:α→E}:∫ a,s.indicator f a ∂μ=∫ a in s,f a ∂μ:=integral_indicator hs
lemma iiIff {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {f:α→E} (hs:MeasurableSet s):Integrable (s.indicator f) μ↔IntegrableOn f s μ:=integrable_indicator_iff hs
lemma iMN {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ} (hf:0≤ᵐ[μ] f) (hg:Integrable g μ) (h:f≤ᵐ[μ] g):∫ x,f x ∂μ≤∫ x,g x ∂μ:=integral_mono_of_nonneg hf hg h
lemma eFi {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℝ} (h1:Integrable f μ) (h2:0≤ᵐ[μ] f):eR (∫ x,f x ∂μ)=∫⁻ x,eR (f x) ∂μ:=ofReal_integral_eq_lintegral_ofReal h1 h2
lemma nIL {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:α→E):‖∫ x,f x ∂μ‖≤∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm f
lemma lC {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:∀ x,f x=g x):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr h
lemma lM {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:∀ x,f x≤g x):∫⁻ x,f x ∂μ≤∫⁻ x,g x ∂μ:=lintegral_mono h
lemma lCA {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ≥0∞} (h:f=ᵐ[μ] g):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr_ae h
lemma lInd {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s) (f:α→ℝ≥0∞):∫⁻ a,s.indicator f a ∂μ=∫⁻ a in s,f a ∂μ:=lintegral_indicator hs f
lemma lSwp {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β} [SFinite μ] [SFinite ν] {f:α→β→ℝ≥0∞} (hf:AEMeasurable (uncurry f) (μ.prod ν)):∫⁻ x,∫⁻ y,f x y ∂ν ∂μ=∫⁻ y,∫⁻ x,f x y ∂μ ∂ν:=lintegral_lintegral_swap hf
lemma cC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {b:β}:Continuous (λ _:α=>b):=continuous_const
lemma mC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {b:β}:Measurable (λ _:α=>b):=measurable_const
lemma iCM {α:Type*} [MeasurableSpace α] {μ:Measure α} {𝕜:Type*} [RCLike 𝕜] (c:𝕜) (f:α→𝕜):∫ x,c*f x ∂μ=c*∫ x,f x ∂μ:=integral_const_mul c f
lemma lCM {α:Type*} [MeasurableSpace α] {μ:Measure α} (c:ℝ≥0∞) (f:α→ℝ≥0∞) (hc:c≠⊤):∫⁻ x,c*f x ∂μ=c*∫⁻ x,f x ∂μ:=lintegral_const_mul' c f hc
lemma sLM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α→ℝ≥0∞} (hs:MeasurableSet s) (h:∀ x∈s,f x≤g x):∫⁻ x in s,f x ∂μ≤∫⁻ x in s,g x ∂μ:=setLIntegral_mono' hs h
lemma sIN {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f:α→ℝ} (hs:MeasurableSet s) (h:∀ x∈s,0≤f x):0≤∫ x in s,f x ∂μ:=setIntegral_nonneg hs h
lemma sIM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α→ℝ} (hf:IntegrableOn f s μ) (hg:IntegrableOn g s μ) (hs:MeasurableSet s) (h:∀ x∈s,f x≤g x):∫ x in s,f x ∂μ≤∫ x in s,g x ∂μ:=setIntegral_mono_on hf hg hs h
lemma aRM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s):∀ᵐ x ∂μ.restrict s,x∈s:=ae_restrict_mem hs
lemma iOC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {C:E} (hs:μ s≠⊤):IntegrableOn (λ _:α=>C) s μ:=integrableOn_const hs
lemma eLpR {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {f:α→E} {p:ℝ≥0∞} {μ:Measure α} (hp0:p≠0) (hp:p≠⊤):eLpNorm f p μ=(∫⁻ a,‖f a‖ₑ^p.toReal ∂μ)^(1/p.toReal):=eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
lemma mN {a b:ℝ} (ha:0≤a) (hb:0≤b):0≤a*b:=mul_nonneg ha hb
lemma nZ {E:Type*} [SeminormedAddCommGroup E]:‖(0:E)‖=0:=norm_zero
lemma rSqN (x:ℝ):0≤√x:=Real.sqrt_nonneg x
lemma rSqS {x:ℝ} (hx:0≤x):√(x^2)=x:=Real.sqrt_sq hx
lemma rSqL {x y:ℝ} (h:x≤y):√x≤√y:=Real.sqrt_le_sqrt h
lemma rSqM {x:ℝ} (hx:0≤x) (y:ℝ):√(x*y)=√x*√y:=Real.sqrt_mul hx y
lemma rZR {y:ℝ} (hy:y≠0):(0:ℝ)^y=0:=Real.zero_rpow hy
lemma rNA (x:ℝ):‖x‖=|x|:=Real.norm_eq_abs x
lemma lML {α:Type*} [LinearOrder α] (a b:α):a ≤ max a b:=le_max_left a b
lemma lMR {α:Type*} [LinearOrder α] (a b:α):b ≤ max a b:=le_max_right a b
lemma fSC {ι M:Type*} [AddCommMonoid M] {s₁ s₂:Finset ι} {f g:ι→M} (h:s₁=s₂) (hfg:∀ x∈s₂,f x=g x):∑ x∈s₁,f x=∑ x∈s₂,g x:=Finset.sum_congr h hfg
lemma fSL {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f g:ι→N} {s:Finset ι} (h:∀ i∈s,f i≤g i):∑ i∈s,f i≤∑ i∈s,g i:=Finset.sum_le_sum h
lemma fMS {ι R:Type*} [NonUnitalNonAssocSemiring R] (s:Finset ι) (f:ι→R) (a:R):a*∑ i∈s,f i=∑ i∈s,a*f i:=Finset.mul_sum s f a
lemma fSN {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f:ι→N} {s:Finset ι} (h:∀ i∈s,0≤f i):0≤∑ i∈s,f i:=Finset.sum_nonneg h
lemma fSZ {ι M:Type*} [AddCommMonoid M] {f:ι→M} {s:Finset ι} (h:∀ x∈s,f x=0):∑ x∈s,f x=0:=Finset.sum_eq_zero h
lemma fSA {ι M:Type*} [AddCommMonoid M] {f g:ι→M} {s:Finset ι}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=Finset.sum_add_distrib
lemma iFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} (s:Finset ι) {f:ι→α→E} (hf:∀ i∈s,Integrable (f i) μ):Integrable (λ a=>∑ i∈s,f i a) μ:=integrable_finsetSum s hf
lemma intFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} (s:Finset ι) {f:ι→α→E} (hf:∀ i∈s,Integrable (f i) μ):∫ a,∑ i∈s,f i a ∂μ=∑ i∈s,∫ a,f i a ∂μ:=integral_finsetSum s hf
lemma sICF {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f g:α→E} (h:EqOn f g s):∫ x in s,f x ∂μ=∫ x in s,g x ∂μ:=setIntegral_congr_fun hs h
lemma iMo {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ} (hf:Integrable f μ) (hg:Integrable g μ) (h:f≤g):∫ a,f a ∂μ≤∫ a,g a ∂μ:=integral_mono hf hg h
lemma aRoM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {p:α→Prop} (hs:MeasurableSet s) (h:∀ x∈s,p x):∀ᵐ x ∂μ.restrict s,p x:=ae_restrict_of_forall_mem hs h
lemma nILN {𝕜 E:Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y:E):‖@inner 𝕜 E _ x y‖≤‖x‖*‖y‖:=norm_inner_le_norm x y
lemma cCjR (r:ℝ):starRingEnd ℂ (r:ℂ)=(r:ℂ):=Complex.conj_ofReal r
lemma cO0:((0:ℝ):ℂ)=0:=Complex.ofReal_zero
lemma mL1 {a b:ℝ} (ha:0≤a) (hb:b≤1):a*b≤a:=mul_le_of_le_one_right ha hb
lemma mL1L {a b:ℝ} (ha:0≤a) (hb:b≤1):b*a≤a:=mul_le_of_le_one_left ha hb
lemma pNN {a:ℝ} (ha:0≤a) (n:ℕ):0≤a^n:=pow_nonneg ha n
lemma sIC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s:Set α} (c:E):∫ _ in s,c ∂μ=μ.real s•c:=setIntegral_const c
lemma eRnc (x:ℝ≥0∞) (n:ℕ):x^(n:ℝ)=x^n:=ENNReal.rpow_natCast x n
lemma eR1' (x:ℝ≥0∞):x^(1:ℝ)=x:=ENNReal.rpow_one x
lemma eRM' (x:ℝ≥0∞) (y z:ℝ):x^(y*z)=(x^y)^z:=ENNReal.rpow_mul x y z
lemma rRN (x:ℝ) (n:ℕ):x^(n:ℝ)=x^n:=Real.rpow_natCast x n
lemma rRM {x:ℝ} (hx:0≤x) (y z:ℝ):x^(y*z)=(x^y)^z:=Real.rpow_mul hx y z
lemma lpA {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):AEStronglyMeasurable f μ:=Lp.aestronglyMeasurable f
lemma lpM {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):MemLp f p μ:=Lp.memLp f
lemma lpN {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):‖f‖=(eLpNorm f p μ).toReal:=Lp.norm_def f
lemma dLD {a b c:ℝ} (h:a≤b) (hc:0≤c):a/c≤b/c:=div_le_div_of_nonneg_right h hc
lemma iA1 {a b:ℤ} (h:a<b):a+1≤b:=Int.add_one_le_of_lt h
lemma iTN {n:ℤ} (hn:0≤n):(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn
lemma sFC (f:SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ):⇑(fourier f)=fourier (⇑f):=SchwartzMap.fourier_coe f
lemma fIv {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f:V→E) (w:V):𝓕⁻ f w=∫ v,Real.fourierChar (⟪v,w⟫)•f v:=Real.fourierInv_eq f w
lemma aOP {a:ℝ} (ha:0<a):|a|=a:=abs_of_pos ha
lemma eCA {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {f g:α→E} {p:ℝ≥0∞} {μ:Measure α} (h:f=ᵐ[μ] g):eLpNorm f p μ=eLpNorm g p μ:=eLpNorm_congr_ae h
lemma pCA {ι:Type*} [Fintype ι] (p:ℝ≥0∞) (β:ι→Type*) [∀ i,TopologicalSpace (β i)] (i:ι):Continuous (λ f:PiLp p β=>f i):=PiLp.continuous_apply p β i
lemma pNL {ι:Type*} [Fintype ι] {p:ℝ≥0∞} [Fact (1≤p)] {β:ι→Type*} [∀ i,SeminormedAddCommGroup (β i)] (x:PiLp p β) (i:ι):‖x i‖≤‖x‖:=PiLp.norm_apply_le x i
lemma hDI {𝕜:Type*} [NontriviallyNormedField 𝕜] (x:𝕜):HasDerivAt id 1 x:=hasDerivAt_id x
lemma nIF0 {𝕜 E F:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f:E→F} {x:E}:‖iteratedFDeriv 𝕜 0 f x‖=‖f x‖:=norm_iteratedFDeriv_zero
lemma iIOL {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:ℝ→E} {μ:Measure ℝ} {a b:ℝ} (h:a≤b):∫ x in a..b,f x ∂μ=∫ x in Ioc a b,f x ∂μ:=intervalIntegral.integral_of_le h
lemma fSLS {ι M:Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {s₁ s₂:Finset ι} {f:ι→M} (h:s₁⊆s₂) (hf:∀ i∈s₂,i∉s₁→0≤f i):∑ i∈s₁,f i≤∑ i∈s₂,f i:=Finset.sum_le_sum_of_subset_of_nonneg h hf
lemma tDOM {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:ℕ→α→E} {f:α→E} (bound:α→ℝ) (hF:∀ n,AEStronglyMeasurable (F n) μ) (hb:Integrable bound μ) (hbd:∀ n,∀ᵐ a ∂μ,‖F n a‖≤bound a) (hlim:∀ᵐ a ∂μ,Tendsto (λ n=>F n a) atTop (𝓝 (f a))):Tendsto (λ n=>∫ a,F n a ∂μ) atTop (𝓝 (∫ a,f a ∂μ)):=tendsto_integral_of_dominated_convergence bound hF hb hbd hlim
end
end OMA.CA

namespace OMA.EndpointStrichartz
noncomputable section
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
def q2 (t:ℝ) (ξ:R3):ℂ:=
 Complex.exp ((-(4*π^2*t*‖ξ‖^2):ℝ)*cI)
lemma qe (t:ℝ) (ξ:R3):‖q2 t ξ‖=1:=by
 unfold q2;exact Complex.norm_exp_ofReal_mul_I _
lemma qx (t:ℝ):Msb (q2 t):=by
 unfold q2;exact cCE.measurable.comp ((cOR.measurable.comp ((mC.mul (cN.measurable.pow_const 2)).neg)).mul mC)
lemma qd (t:ℝ):Continuous (q2 t):=by
 unfold q2;exact cCE.comp ((cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC)
lemma vq (ξ:R3):q2 0 ξ=1:=by simp[q2]
lemma vx (t s:ℝ) (ξ:R3):
  q2 (t+s) ξ=q2 t ξ*q2 s ξ:=by
 simp only[q2,← Complex.exp_add];congr 1;push_cast;ring
lemma vs (t:ℝ) (ξ:R3):
  sR (q2 t ξ)=q2 (-t) ξ:=by
 simp only[q2,← Complex.exp_conj];congr 1;simp only[map_mul,cCjR,Complex.conj_I];push_cast;ring
lemma qs (t:ℝ) (g:L2R3):
  MemLp (λ ξ=>q2 t ξ*(g:R3→ℂ) ξ) 2 vl:=by
 refine (lpM g).mono ?_ ?_
 ·exact (qx t).aestronglyMeasurable.mul (lpA g)
 ·exact oF λ ξ=>by rw[nM,qe,one_mul]
def qa (t:ℝ):L2R3 →ₗᵢ[ℂ] L2R3 where
 toFun g:=(qs t g).toLp (λ ξ=>q2 t ξ*(g:R3→ℂ) ξ)
 map_add' g₁ g₂:=by
  apply Lp.ext;filter_upwards [(qs t (g₁+g₂)).coeFn_toLp,(qs t g₁).coeFn_toLp,(qs t g₂).coeFn_toLp,Lp.coeFn_add g₁ g₂,Lp.coeFn_add ((qs t g₁).toLp _) ((qs t g₂).toLp _)] with ξ h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
 map_smul' c g:=by
  apply Lp.ext;filter_upwards [(qs t (c • g)).coeFn_toLp,(qs t g).coeFn_toLp,Lp.coeFn_smul c g,Lp.coeFn_smul c ((qs t g).toLp _)] with ξ h1 h2 h3 h4;rw[h1,RingHom.id_apply,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring
 norm_map' g:=by
  simp only[lpN,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (eCA (qs t g).coeFn_toLp).trans ?_;refine eLpNorm_congr_norm_ae (oF λ ξ=>?_);rw[nM,qe,one_mul]
lemma qn (t:ℝ) (g:L2R3):
  (qa t g:R3→ℂ) =ᵐ[vl] λ ξ=>q2 t ξ*(g:R3→ℂ) ξ:=
 (qs t g).coeFn_toLp
lemma vb (g:L2R3):qa 0 g=g:=by
 apply Lp.ext;filter_upwards [qn 0 g] with ξ hξ;rw[hξ,vq,one_mul]
lemma vc (t s:ℝ) (g:L2R3):
  qa t (qa s g)=qa (t+s) g:=by
 apply Lp.ext;filter_upwards [qn t (qa s g),qn s g,qn (t+s) g] with ξ h1 h2 h3;rw[h1,h2,h3,vx,mul_assoc]
lemma v1 (t:ℝ) (g₁ g₂:L2R3):
  inner ℂ (qa t g₁) g₂=inner ℂ g₁ (qa (-t) g₂):=by
 rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [qn t g₁,qn (-t) g₂] with ξ h1 h2;rw[h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,vs];ring
def q0 (t:ℝ):L2R3 →ₗᵢ[ℂ] L2R3:=
 ((FT).symm.toLinearIsometry.comp (qa t)).comp
  (FT).toLinearIsometry
lemma vC (f:L2R3):q0 0 f=f:=by simp[q0,vb]
lemma z1 (t s:ℝ) (f:L2R3):
  q0 t (q0 s f)=q0 (t+s) f:=by
 simp[q0,vc]
lemma wf (t:ℝ) (f g:L2R3):
  inner ℂ (q0 t f) g=inner ℂ f (q0 (-t) g):=by
 have h1:q0 t f=(FT).symm (qa t (FT f)):=rfl;have h2:q0 (-t) g=(FT).symm (qa (-t) (FT g)):=rfl;rw[h1,h2,← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,v1,← (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def zz (t:ℝ) (f:R3→ℂ):R3→ℂ:=
 if h:MemLp f 2 vl then (q0 t (h.toLp f):R3→ℂ) else 0
lemma wq (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 vl):
  zz t f=(q0 t (hf.toLp f):R3→ℂ):=by
 simp[zz,hf]
lemma zG (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 vl):
  ∫⁻ x,eR (‖zz t f x‖^2)=∫⁻ x,eR (‖f x‖^2):=by
 rw[wq t hf];have h0:‖q0 t (hf.toLp f)‖=‖hf.toLp f‖:=(q0 t).norm_map _
 have hsq:∀ g:L2R3,∫⁻ x,eR (‖(g:R3→ℂ) x‖^2) = eR (‖g‖^2):=λ g=>by
  have he:=lpN g
  have h2:eLpNorm (g:R3→ℂ) 2 vl = (∫⁻ x,eR (‖(g:R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  have h1:eLpNorm (g:R3→ℂ) 2 vl≠⊤:=Lp.eLpNorm_ne_top g;rw[he,eRpw ENNReal.toReal_nonneg,eRt h1,h2,← eRnc,← eRM'];norm_num
 rw[hsq,h0,← hsq];refine lCA ?_;filter_upwards [hf.coeFn_toLp] with x hx;rw[hx]
lemma qb (r:ℝ):‖(fC r:ℂ)‖=1:=
 mem_sphere_zero_iff_norm.mp (fC r).2
lemma qD {f:R3→ℂ} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f:=by
 have h0:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂ hf1
 have ha:∀ ξ,‖𝓕 f ξ‖≤∫ x,‖f x‖:=λ ξ=>by
  rw[Real.fourier_eq]
  calc
   ‖∫ x,fC (-⟪x,ξ⟫_ℝ) • f x‖
    ≤ ∫ x,‖fC (-⟪x,ξ⟫_ℝ) • f x‖:=nIL _
   _=∫ x,‖f x‖:=by
     refine iCA (oF λ x=>?_)
     simp[Circle.smul_def,qb]
 have h7:LocallyIntegrable (λ ξ=>((FT (hf2.toLp f):L2R3):R3→ℂ) ξ - 𝓕 f ξ) vl:=
  ((lpM _).locallyIntegrable (by norm_num)).sub h0.locallyIntegrable
 suffices hzero:(λ ξ=>((FT (hf2.toLp f):L2R3):R3→ℂ) ξ - 𝓕 f ξ) =ᵐ[vl] 0 by
  filter_upwards [hzero] with ξ hξ;exact sub_eq_zero.mp hξ
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero h7 λ g hg_smth hg_supp=>?_
 let ψ:SW R3 ℂ:=
  (hg_supp.comp_left cO0).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
 have hψ_apply:∀ ξ,(ψ:R3→ℂ) ξ=(g ξ:ℂ):=λ _=>rfl
 have hψ_real:∀ ξ,sR ((ψ:R3→ℂ) ξ)=(g ξ:ℂ):=λ ξ=>by
  rw[hψ_apply,cCjR]
 have h6:inner ℂ (ψ.toLp 2 vl) (FT (hf2.toLp f)) =
   ∫ ξ,g ξ • 𝓕 f ξ:=by
  have hg:inner ℂ (ψ.toLp 2 vl) (FT (hf2.toLp f)) =
    inner ℂ ((𝓕⁻ ψ).toLp 2 vl) (hf2.toLp f):=by
   have h1:=(FT).symm.inner_map_map (ψ.toLp 2 vl) (FT (hf2.toLp f));rw[LinearIsometryEquiv.symm_apply_apply] at h1;rw[← h1];congr 1;exact SchwartzMap.toLp_fourierInv_eq ψ
  rw[hg,L2.inner_def]
  have h9:∫ x,inner ℂ (((𝓕⁻ ψ).toLp 2 vl:R3→ℂ) x) ((hf2.toLp f:R3→ℂ) x) =
    ∫ x,sR (((𝓕⁻ ψ:SW R3 ℂ):R3→ℂ) x)*f x:=by
   refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 vl,hf2.coeFn_toLp] with x h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
  rw[h9]
  have h4:∀ x,sR (((𝓕⁻ ψ:SW R3 ℂ):R3→ℂ) x) =
    ∫ ξ,fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ):=λ x=>by
   rw[SchwartzMap.fourierInv_coe,fIv];rw[← integral_conj];refine iCA (oF λ ξ=>?_);simp only[cSmd,map_mul,hψ_real];congr 1;rw[fCa,fCa,← Complex.exp_conj];congr 1;simp[real_inner_comm x ξ,mul_comm,map_ofNat]
  simp_rw [h4]
  have h5:Integrable (uncurry λ x ξ:R3 =>
    (fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x) (vl.prod vl):=by
   have hm:ASM (uncurry λ x ξ:R3 =>
     (fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x) (vl.prod vl):=by
    have hc1:Continuous (λ p:R3 × R3=>fC (-⟪p.1,p.2⟫_ℝ) • (g p.2:ℂ)):=
     (cfC.comp (continuous_inner.neg)).smul
      (cOR.comp (hg_smth.continuous.comp cSnd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hf:Integrable (uncurry λ x ξ:R3=>‖f x‖*‖(g ξ:ℂ)‖) (vl.prod vl):=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hf.mono' hm (oF λ ⟨x,ξ⟩=>?_);simp[uncurry,Circle.smul_def,qb,mul_comm]
  have he:∫ x,(∫ ξ,fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x =
    ∫ ξ,(g ξ:ℂ)*𝓕 f ξ:=by
   have hb:∀ x,(∫ ξ,fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x =
     ∫ ξ,(fC (-⟪x,ξ⟫_ℝ) • (g ξ:ℂ))*f x:=
    λ x=>(integral_mul_const _ _).symm
   simp_rw [hb];rw[integral_integral_swap h5];refine iCA (oF λ ξ=>?_);dsimp only;rw[Real.fourier_eq,← iCM];refine iCA (oF λ x=>?_);simp only[cSmd];ring
  rw[he];refine iCA (oF λ ξ=>?_);dsimp only;rw[Complex.real_smul]
 have h3:inner ℂ (ψ.toLp 2 vl) (FT (hf2.toLp f)) =
   ∫ ξ,g ξ • ((FT (hf2.toLp f):L2R3):R3→ℂ) ξ:=by
  rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp ψ 2 vl] with ξ hξ;rw[hξ,RCLike.inner_apply,hψ_real,Complex.real_smul,mul_comm]
 have hd:Integrable (λ ξ=>g ξ • ((FT (hf2.toLp f):L2R3):R3→ℂ) ξ) vl:=by
  have h1:Integrable (λ ξ=>(ψ:R3→ℂ) ξ*((FT (hf2.toLp f):L2R3):R3→ℂ) ξ) vl:=
   (ψ.memLp 2 vl).integrable_mul (lpM _)
  refine h1.congr (oF λ ξ=>?_);dsimp only;rw[hψ_apply,Complex.real_smul]
 have hc:Integrable (λ ξ=>g ξ • 𝓕 f ξ) vl:=by
  refine (ψ.integrable.norm.const_mul (∫ x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul h0).aestronglyMeasurable
  ·exact oF λ ξ=>by
    rw[norm_smul,rNA,hψ_apply,cNR,rNA,mul_comm];exact mR (ha ξ) (abs_nonneg _)
 have h8:∫ ξ,g ξ • (((FT (hf2.toLp f):L2R3):R3→ℂ) ξ - 𝓕 f ξ) = (∫ ξ,g ξ • ((FT (hf2.toLp f):L2R3):R3→ℂ) ξ) -
   ∫ ξ,g ξ • 𝓕 f ξ:=by
  simp_rw [smul_sub];exact integral_sub hd hc
 rw[h8,← h3,h6,sub_self]
lemma qt {g:R3→ℂ} (hg1:Integrable g vl) (hg2:MemLp g 2 vl):
  (((FT).symm (hg2.toLp g):L2R3):R3→ℂ) =ᵐ[vl] 𝓕⁻ g:=by
 have h0:Continuous (𝓕⁻ g):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂.neg hg1
 have ha:∀ x,‖𝓕⁻ g x‖≤∫ ξ,‖g ξ‖:=λ x=>by
  rw[fIv];refine (nIL _).trans_eq ?_;refine iCA (oF λ ξ=>?_);simp[Circle.smul_def,qb]
 have h6:LocallyIntegrable (λ x=>(((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x - 𝓕⁻ g x) vl:=
  ((lpM _).locallyIntegrable (by norm_num)).sub h0.locallyIntegrable
 suffices hzero:(λ x=>(((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x - 𝓕⁻ g x) =ᵐ[vl] 0 by
  filter_upwards [hzero] with x hx;exact sub_eq_zero.mp hx
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero h6 λ h hh_smth hh_supp=>?_
 let ψ:SW R3 ℂ:=
  (hh_supp.comp_left cO0).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
 have hψ_apply:∀ x,(ψ:R3→ℂ) x=(h x:ℂ):=λ _=>rfl;have hψ_real:∀ x,sR ((ψ:R3→ℂ) x)=(h x:ℂ):=λ x=>cCjR _
 have h5:inner ℂ (ψ.toLp 2 vl) ((FT).symm (hg2.toLp g)) =
   ∫ x,h x • 𝓕⁻ g x:=by
  have hg:inner ℂ (ψ.toLp 2 vl) ((FT).symm (hg2.toLp g)) =
    inner ℂ ((𝓕 ψ).toLp 2 vl) (hg2.toLp g):=by
   have h1:=(FT).inner_map_map (ψ.toLp 2 vl) ((FT).symm (hg2.toLp g));rw[LinearIsometryEquiv.apply_symm_apply] at h1;rw[← h1];congr 1;exact SchwartzMap.toLp_fourier_eq ψ
  rw[hg,L2.inner_def]
  have h9:∫ ξ,inner ℂ (((𝓕 ψ).toLp 2 vl:R3→ℂ) ξ) ((hg2.toLp g:R3→ℂ) ξ) =
    ∫ ξ,sR (((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)*g ξ:=by
   refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 vl,hg2.coeFn_toLp] with ξ h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
  rw[h9]
  have h8:∀ ξ,sR (((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ) =
    ∫ x,fC ⟪x,ξ⟫_ℝ • (h x:ℂ):=λ ξ=>by
   rw[sFC,Real.fourier_eq,← integral_conj];refine iCA (oF λ x=>?_);simp only[cSmd,map_mul,hψ_real];congr 1;rw[fCa,fCa,← Complex.exp_conj];congr 1;simp[mul_comm,map_ofNat]
  simp_rw [h8]
  have h4:Integrable (uncurry λ ξ x:R3 =>
    (fC ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ) (vl.prod vl):=by
   have hm:ASM (uncurry λ ξ x:R3 =>
     (fC ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ) (vl.prod vl):=by
    have hc1:Continuous (λ p:R3 × R3=>fC ⟪p.2,p.1⟫_ℝ • (h p.2:ℂ)):=
     (cfC.comp (continuous_inner.comp (cSnd.prodMk cFst))).smul
      (cOR.comp (hh_smth.continuous.comp cSnd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hf:Integrable (uncurry λ ξ x:R3=>‖g ξ‖*‖(h x:ℂ)‖) (vl.prod vl):=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hf.mono' hm (oF λ ⟨ξ,x⟩=>?_);simp[uncurry,Circle.smul_def,qb,mul_comm]
  have he:∫ ξ,(∫ x,fC ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ =
    ∫ x,(h x:ℂ)*𝓕⁻ g x:=by
   have hb:∀ ξ,(∫ x,fC ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ =
     ∫ x,(fC ⟪x,ξ⟫_ℝ • (h x:ℂ))*g ξ:=
    λ ξ=>(integral_mul_const _ _).symm
   simp_rw [hb];rw[integral_integral_swap h4];refine iCA (oF λ x=>?_);dsimp only;rw[fIv,← iCM];refine iCA (oF λ ξ=>?_);simp only[cSmd,real_inner_comm ξ x];ring
  rw[he];refine iCA (oF λ x=>?_);dsimp only;rw[Complex.real_smul]
 have h3:inner ℂ (ψ.toLp 2 vl) ((FT).symm (hg2.toLp g)) =
   ∫ x,h x • (((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x:=by
  rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp ψ 2 vl] with x hx;rw[hx,RCLike.inner_apply,hψ_real,Complex.real_smul,mul_comm]
 have hd:Integrable (λ x=>h x • (((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x) vl:=by
  have h1:Integrable (λ x=>(ψ:R3→ℂ) x*(((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x) vl:=
   (ψ.memLp 2 vl).integrable_mul (lpM _)
  refine h1.congr (oF λ x=>?_);dsimp only;rw[hψ_apply,Complex.real_smul]
 have hc:Integrable (λ x=>h x • 𝓕⁻ g x) vl:=by
  refine (ψ.integrable.norm.const_mul (∫ ξ,‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul h0).aestronglyMeasurable
  ·exact oF λ x=>by
    rw[norm_smul,rNA,hψ_apply,cNR,rNA,mul_comm];exact mR (ha x) (abs_nonneg _)
 have h7:∫ x,h x • ((((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x - 𝓕⁻ g x) = (∫ x,h x • (((FT).symm (hg2.toLp g):L2R3):R3→ℂ) x) -
   ∫ x,h x • 𝓕⁻ g x:=by
  simp_rw [smul_sub];exact integral_sub hd hc
 rw[h7,← h3,h5,sub_self]
lemma zU {t:ℝ} (ht:t≠0) {f:R3→ℂ}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  (q0 t (hf2.toLp f):R3→ℂ) =ᵐ[vl]
   λ x=>((π:ℂ)/(((4*π^2:ℝ):ℂ)*((t:ℂ)*cI)))^((3:ℂ)/2) *∫ y:R3,Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ))*f y:=by
 have hz:((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f:=
  qD hf1 hf2
 have p0:MemLp (𝓕 f) 2 vl:=(lpM _).ae_eq hz
 have h8:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂ hf1
 let b:ℕ→ℂ:=λ n=>((4*π^2:ℝ):ℂ)*(((1/((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*cI)
 have h9:∀ n,0<(b n).re:=λ n=>by
  dsimp only [b];rw[Complex.re_ofReal_mul];simp only[Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero];positivity
 have h7:∀ n,4*π^2*|t|≤‖b n‖:=λ n=>by
  dsimp only [b];rw[nM,cNR,rN (by positivity:(0:ℝ)≤4*π^2)];refine mL ?_ (by positivity)
  calc
   |t|=|(((1/((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*cI).im|:=by simp
   _≤‖(((1/((n:ℝ)+1):ℝ):ℂ)+(t:ℂ)*cI)‖:=Complex.abs_im_le_norm _
 let m:ℕ→R3→ℂ:=λ n ξ=>Complex.exp (-(b n)*((‖ξ‖:ℂ)^2))
 have h5:∀ n,Continuous (m n):=λ n =>
  cCE.comp (cC.mul ((cOR.comp cN).pow 2))
 have h6:∀ n ξ,‖m n ξ‖≤1:=λ n ξ=>by
  dsimp only [m];rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have hre:(-(b n)*((‖ξ‖:ℂ)^2)).re=-((b n).re*‖ξ‖^2):=by rw[← Complex.ofReal_pow,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw[hre];nlinarith only [h9 n,sN ‖ξ‖]
 have hp:∀ n,Integrable (m n) vl:=λ n=>by
  have pc:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=R3) (h9 n) (0:ℂ) (0:R3);exact pc.congr (oF λ ξ=>by simp[m])
 let g:ℕ→R3→ℂ:=λ n ξ=>m n ξ*𝓕 f ξ
 have p8:∀ ξ,‖𝓕 f ξ‖≤∫ y,‖f y‖:=λ ξ=>by
  rw[Real.fourier_eq]
  calc
   ‖∫ y,fC (-⟪y,ξ⟫_ℝ) • f y‖
    ≤ ∫ y,‖fC (-⟪y,ξ⟫_ℝ) • f y‖:=nIL _
   _=∫ y,‖f y‖:=iCA (oF λ y=>by
     dsimp only;rw[cSmd,nM,qb,one_mul])
 have hg1:∀ n,Integrable (g n) vl:=λ n =>
  ((hp n).norm.mul_const (∫ y,‖f y‖)).mono' ((h5 n).mul h8).aestronglyMeasurable
   (oF λ ξ=>by
    dsimp only [g];rw[nM];exact mL (p8 ξ) (nN _))
 have hg2:∀ n,MemLp (g n) 2 vl:=λ n =>
  p0.mono ((h5 n).mul h8).aestronglyMeasurable (oF λ ξ=>by
   dsimp only [g];rw[nM];exact mL1L (nN _) (h6 n ξ))
 have ha:∀ n (w:R3),𝓕 (m n) w = ((π:ℂ)/b n)^((3:ℂ)/2)*Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n):=λ n w=>by
  have hgf:=fourier_gaussian_innerProductSpace (V:=R3) (h9 n) w
  have pe:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
  rw[pe] at hgf;exact hgf
 have hs:∀ n (x:R3),𝓕⁻ (g n) x=∫ y,𝓕 (m n) (y-x)*f y:=λ n x=>by
  have hi:Integrable (uncurry λ ξ y:R3 =>
    fC ⟪x,ξ⟫_ℝ • (m n ξ*(fC (-⟪y,ξ⟫_ℝ) • f y))) (vl.prod vl):=by
   have hc1:Continuous (λ p:R3 × R3 =>
     fC ⟪x,p.1⟫_ℝ • (m n p.1*(fC (-⟪p.2,p.1⟫_ℝ):ℂ))):=
    (cfC.comp (cC.inner cFst)).smul
     (((h5 n).comp cFst).mul
      (continuous_subtype_val.comp (cfC.comp ((cSnd.inner cFst).neg))))
   have heq:(uncurry λ ξ y:R3 =>
     fC ⟪x,ξ⟫_ℝ • (m n ξ*(fC (-⟪y,ξ⟫_ℝ) • f y))) =
     λ p:R3 × R3=>(fC ⟪x,p.1⟫_ℝ • (m n p.1*(fC (-⟪p.2,p.1⟫_ℝ):ℂ)))*f p.2:=by
    ext ⟨ξ,y⟩;simp[uncurry,Circle.smul_def,mul_assoc]
   rw[heq];refine ((hp n).norm.mul_prod hf1.norm).mono' (hc1.aestronglyMeasurable.mul hf1.aestronglyMeasurable.comp_snd) (oF λ ⟨ξ,y⟩=>by simp[Circle.smul_def,qb])
  rw[fIv]
  have pb:∀ ξ,fC ⟪ξ,x⟫_ℝ • g n ξ =
    ∫ y,fC ⟪x,ξ⟫_ℝ • (m n ξ*(fC (-⟪y,ξ⟫_ℝ) • f y)):=λ ξ=>by
   dsimp only [g];rw[real_inner_comm ξ x,Real.fourier_eq,cSmd,← iCM,← iCM];refine iCA (oF λ y=>by simp only[cSmd])
  simp_rw [pb];rw[integral_integral_swap hi];refine iCA (oF λ y=>?_);dsimp only;rw[Real.fourier_eq,← integral_mul_const];refine iCA (oF λ ξ=>?_);dsimp only;simp only[cSmd]
  have pd:(fC ⟪x,ξ⟫_ℝ:ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ) = (fC (-⟪ξ,y-x⟫_ℝ):ℂ):=by
   rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm ξ y,real_inner_comm ξ x];push_cast;ring
  calc
   (fC ⟪x,ξ⟫_ℝ:ℂ)*(m n ξ*((fC (-⟪y,ξ⟫_ℝ):ℂ)*f y))
    = ((fC ⟪x,ξ⟫_ℝ:ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ))*m n ξ*f y:=by ring
   _=(fC (-⟪ξ,y-x⟫_ℝ):ℂ)*m n ξ*f y:=by rw[pd]
 set b0:ℂ:=((4*π^2:ℝ):ℂ)*((t:ℂ)*cI);have hf:b0≠0:=mul_ne_zero (cNZ.mpr (by positivity)) (mul_ne_zero (cNZ.mpr ht) Complex.I_ne_zero)
 have he:Tendsto b atTop (𝓝 b0):=by
  have h1n:Tendsto (λ n:ℕ=>((1/((n:ℝ)+1):ℝ):ℂ)) atTop (𝓝 0):=
   (cOR.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h:=(tendsto_const_nhds (x:=((4*π^2:ℝ):ℂ))).mul (h1n.add (tendsto_const_nhds (x:=(t:ℂ)*cI)));simpa [b,b0] using h
 have hk:(π:ℂ)/b0∈Complex.slitPlane:=by
  rw[Complex.mem_slitPlane_iff];right
  have heq:(π:ℂ)/b0=((1/(4*π*t):ℝ):ℂ)*(-cI):=by
   dsimp only [b0];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  rw[heq];simp[pi_ne_zero,ht]
 have hr:∀ n (w:R3),‖𝓕 (m n) w‖≤(4*π*|t|)^(-(3/2:ℝ)):=λ n w=>by
  rw[ha n w,nM]
  have p5:‖Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n)‖≤1:=by
   rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr
   have hre:(-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n).re =
     -(π^2*‖w‖^2*(b n).re/Complex.normSq (b n)):=by
    have p4:-(π:ℂ)^2*((‖w‖:ℂ)^2)=((-(π^2*‖w‖^2):ℝ):ℂ):=by push_cast;ring
    rw[div_eq_mul_inv,p4,Complex.re_ofReal_mul,Complex.inv_re];ring
   rw[hre];linarith [div_nonneg (mN (by positivity:(0:ℝ)≤π^2*‖w‖^2) (h9 n).le) (Complex.normSq_nonneg (b n))]
  have p3:‖((π:ℂ)/b n)^((3:ℂ)/2)‖≤(4*π*|t|)^(-(3/2:ℝ)):=by
   have hh:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=h9 n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this)
   rw[Complex.cpow_def_of_ne_zero hh,Complex.norm_exp,
    show ((3:ℂ)/2)=((3/2:ℝ):ℂ) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.log_re,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hh),norm_div,cNR,rN pi_pos.le,
    rpow_neg (by positivity),← inv_rpow (by positivity)]
   refine rLP (by positivity) ?_ (by norm_num);have p7:0<‖b n‖:=lt_of_lt_of_le (by positivity) (h7 n);rw[div_le_iff₀ p7,inv_mul_eq_div,le_div_iff₀ (by positivity:(0:ℝ)<4*π*|t|)];nlinarith only [h7 n,pi_pos,abs_pos.mpr ht]
  exact (mL1 (nN _) p5).trans p3
 have hd:∀ x:R3,Tendsto (λ n:ℕ=>𝓕⁻ (g n) x) atTop (𝓝 (((π:ℂ)/b0)^((3:ℂ)/2) *∫ y:R3,Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ))*f y)):=λ x=>by
  simp_rw [hs];rw[← iCM]
  refine tDOM (λ y=>(4*π*|t|)^(-(3/2:ℝ))*‖f y‖) (λ n=>by
    have hc:Continuous (λ y:R3=>𝓕 (m n) (y-x)):=by
     simp_rw [ha];exact cC.mul (cCE.comp ((cC.mul ((cOR.comp (cId.sub cC).norm).pow 2)).div_const _))
    exact hc.aestronglyMeasurable.mul hf1.aestronglyMeasurable)
   (hf1.norm.const_mul _)
   (λ n=>oF λ y=>by rw[nM];exact mR (hr n (y-x)) (nN _))
   (oF λ y=>?_)
  have hl:Tendsto (λ n:ℕ=>((π:ℂ)/b n)^((3:ℂ)/2)) atTop (𝓝 (((π:ℂ)/b0)^((3:ℂ)/2))):=by
   have hx:Tendsto (λ n:ℕ=>(π:ℂ)/b n) atTop (𝓝 ((π:ℂ)/b0)):=
    tendsto_const_nhds.div he hf
   have hq:Tendsto (λ n:ℕ=>Complex.log ((π:ℂ)/b n)) atTop (𝓝 (Complex.log ((π:ℂ)/b0))):=
    (continuousAt_clog hk).tendsto.comp hx
   have hexp_lim':=(cCE.tendsto _).comp (hq.mul_const ((3:ℂ)/2));have hy:(π:ℂ)/b0≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) hf;rw[← Complex.cpow_def_of_ne_zero hy] at hexp_lim';refine hexp_lim'.congr λ n=>?_;have hw:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=h9 n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this)
   exact (Complex.cpow_def_of_ne_zero hw _).symm
  have hv:-(π:ℂ)^2*((‖y-x‖:ℂ)^2)/b0 =
    cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ):=by
   rw[norm_sub_rev y x];dsimp only [b0];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  have hu:Tendsto (λ n:ℕ=>Complex.exp (-(π:ℂ)^2*((‖y-x‖:ℂ)^2)/b n)) atTop (𝓝 (Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ)))):=by
   rw[← hv];exact (cCE.tendsto _).comp (tendsto_const_nhds.div he hf)
  have hn:=hl.mul (hu.mul_const (f y));refine hn.congr λ n=>?_;rw[ha n (y-x)];ring
 have hb:Tendsto (λ n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop (𝓝 (q0 t (hf2.toLp f))):=by
  change Tendsto (λ n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop
   (𝓝 ((FT).symm (qa t (FT (hf2.toLp f)))))
  refine ((FT).symm.continuous.tendsto _).comp ?_;rw[tendsto_iff_norm_sub_tendsto_zero]
  have hm:∀ n:ℕ,‖(hg2 n).toLp (g n)-qa t (FT (hf2.toLp f))‖^2 =
    ∫ ξ,‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2:=λ n=>by
   have hg:(((hg2 n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>(m n ξ - q2 t ξ)*𝓕 f ξ:=by
    filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _,(hg2 n).coeFn_toLp,qn t _,hz] with ξ h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4];dsimp only [g];ring
   have ho:=(lpM ((hg2 n).toLp (g n)-qa t (FT (hf2.toLp f)))).ae_eq hg
   have h2:eLpNorm (((hg2 n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):R3→ℂ) 2 vl = (∫⁻ ξ,eR (‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2))^(1/2:ℝ):=by
    rw[eCA hg,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>by rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi ho.norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have p2:Tendsto (λ n:ℕ=>∫ ξ,‖(m n ξ - q2 t ξ)*𝓕 f ξ‖^2) atTop (𝓝 0):=by
   rw[show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
   refine tDOM (λ ξ=>4*‖𝓕 f ξ‖^2) (λ n=>(((h5 n).sub (qd t)).mul h8).norm.pow 2 |>.aestronglyMeasurable) (p0.norm.integrable_sq.const_mul 4) (λ n=>oF λ ξ=>by
     rw[rN (sN _),nM,mul_pow];have hle:‖m n ξ - q2 t ξ‖≤2:=(nS _ _).trans (by linarith [h6 n ξ,qe t ξ]);exact mR (by nlinarith only [hle,nN (m n ξ - q2 t ξ)]) (sN _))
    (oF λ ξ=>by
     have pa:Tendsto (λ n:ℕ=>m n ξ) atTop (𝓝 (q2 t ξ)):=by
      have h:=(cCE.tendsto _).comp ((he.neg).mul_const ((‖ξ‖:ℂ)^2));have p6:Complex.exp (-b0*((‖ξ‖:ℂ)^2))=q2 t ξ:=by unfold q2;dsimp only [b0];congr 1;push_cast;ring
      rw[p6] at h;exact h
     simpa using ((pa.sub (tendsto_const_nhds (x:=q2 t ξ))).mul_const (𝓕 f ξ)).norm.pow 2)
  have p9:=(Real.continuous_sqrt.tendsto 0).comp p2;rw[Real.sqrt_zero] at p9;exact p9.congr λ n=>by dsimp only [Function.comp_apply];rw[← hm n,rSqS (nN _)]
 have p1:TendstoInMeasure vl (λ n:ℕ=>(((FT).symm ((hg2 n).toLp (g n)):L2R3):R3→ℂ))
   atTop ((q0 t (hf2.toLp f):L2R3):R3→ℂ):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have h2:=(eOR.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hb);rw[eRz] at h2
  exact h2.congr λ n=>by
   dsimp only [Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨φ,hφ_mono,hφ_ae⟩:=p1.exists_seq_tendsto_ae
 have hj:∀ᵐ x,∀ n:ℕ,(((FT).symm ((hg2 (φ n)).toLp (g (φ n))):L2R3):R3→ℂ) x=𝓕⁻ (g (φ n)) x:=
  ae_all_iff.mpr λ n=>qt (hg1 (φ n)) (hg2 (φ n))
 filter_upwards [hφ_ae,hj] with x hx_lim hx_eq
 have hx1:Tendsto (λ n=>𝓕⁻ (g (φ n)) x) atTop (𝓝 (((q0 t (hf2.toLp f):L2R3):R3→ℂ) x)):=
  hx_lim.congr λ n=>hx_eq n
 exact tendsto_nhds_unique hx1 ((hd x).comp hφ_mono.tendsto_atTop)
lemma z7 {t:ℝ} (ht:t≠0) {f:R3→ℂ}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  ∀ᵐ x,‖zz t f x‖≤(4*π*|t|)^(-(3/2:ℝ))*∫ y,‖f y‖:=by
 rw[wq t hf2];have h2:=zU ht hf1 hf2;set z0:ℂ:=(π:ℂ)/((4*π^2:ℝ)*((t:ℂ)*cI))
 have h0:‖z0‖=(4*π*|t|)⁻¹:=by
  dsimp only [z0];rw[norm_div,nM,nM,Complex.norm_I,mul_one,cNR,cNR,cNR,rN pi_pos.le,rN (by positivity),rNA];have hpi:π≠0:=pi_pos.ne';have ht':|t|≠0:=abs_pos.mpr ht |>.ne';field_simp [hpi,ht']
 have h1:z0≠0:=by rw[← norm_ne_zero_iff,h0];positivity
 have h3:‖z0^((3:ℂ)/2)‖=(4*π*|t|)^(-(3/2:ℝ)):=by
  rw[Complex.cpow_def_of_ne_zero h1,Complex.norm_exp]
  have hre:(Complex.log z0*((3:ℂ)/2)).re=Real.log ‖z0‖*(3/2:ℝ):=by
   rw[Complex.mul_re,Complex.log_re,show ((3:ℂ)/2).re=3/2 by norm_num,
    show ((3:ℂ)/2).im=0 by norm_num,mul_zero,sub_zero]
  rw[hre,h0,Real.log_inv,neg_mul,← mul_neg,← Real.rpow_def_of_pos (by positivity:(0:ℝ)<4*π*|t|)]
 refine h2.mono λ x hx=>?_;dsimp only at hx ⊢;rw[hx,nM,h3];refine mL ?_ (by positivity)
 calc
  ‖∫ y:R3,Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ))*f y‖
   ≤ ∫ y:R3,‖Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ))*f y‖:=
    nIL _
  _=∫ y:R3,‖f y‖:=by
    refine iCA (oF λ y=>?_)
    dsimp only
    rw[nM,show cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ) =
      ((‖x-y‖^2/(4*t):ℝ):ℂ)*cI by push_cast;ring,
     Complex.norm_exp_ofReal_mul_I,one_mul]
private lemma qS (f:L2R3):MemLp (λ x=>sR ((f:R3→ℂ) x)) 2 vl:=
 (lpM f).norm.mono' (cCC.comp_aestronglyMeasurable (lpM f).aestronglyMeasurable)
  (oF λ x=>by simp)
def wF:L2R3 →L[ℝ] L2R3:=
 LinearMap.mkContinuous
  {toFun:=λ f=>(qS f).toLp (λ x=>sR ((f:R3→ℂ) x))
   map_add':=λ f g=>by
    apply Lp.ext;filter_upwards [(qS (f+g)).coeFn_toLp,(qS f).coeFn_toLp,(qS g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qS f).toLp _) ((qS g).toLp _)] with x h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,map_add]
   map_smul':=λ r f=>by
    apply Lp.ext;filter_upwards [(qS (r • f)).coeFn_toLp,(qS f).coeFn_toLp,Lp.coeFn_smul r f,Lp.coeFn_smul r ((qS f).toLp _)] with x h1 h2 h3 h4;simp only[RingHom.id_apply] at h4 ⊢;rw[h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,cCjR] }
  1
  (λ f=>by
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk];rw[one_mul,lpN,lpN];refine le_of_eq (congr_arg ENNReal.toReal ?_);rw[eCA (qS f).coeFn_toLp];exact eLpNorm_congr_norm_ae (oF λ x=>nCj _))
lemma wp (f:L2R3):
  ((wF f:L2R3):R3→ℂ) =ᵐ[vl] λ x=>sR ((f:R3→ℂ) x):=
 (qS f).coeFn_toLp
lemma zo (f:L2R3):‖wF f‖=‖f‖:=by
 rw[lpN,lpN];congr 1;rw[eCA (wp f)];exact eLpNorm_congr_norm_ae (oF λ x=>nCj _)
lemma vG (f g:L2R3):⟪wF f,wF g⟫_ℂ=⟪g,f⟫_ℂ:=by
 rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [wp f,wp g] with x hf hg;rw[hf,hg,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,mul_comm]
lemma zF (t:ℝ) (f:L2R3):wF (q0 t f)=q0 (-t) (wF f):=by
 have h6:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (vl:Measure R3)):=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hc1:Continuous (λ w:L2R3=>wF (q0 t w)):=
  wF.continuous.comp (q0 t).continuous
 have hc2:Continuous (λ w:L2R3=>q0 (-t) (wF w)):=
  (q0 (-t)).continuous.comp wF.continuous
 refine congrFun (h6.equalizer hc1 hc2 (funext λ ψ=>?_)) f;dsimp only [Function.comp_apply,SchwartzMap.toLpCLM_apply];let ψc:R3→ℂ:=λ x=>sR ((ψ:R3→ℂ) x)
 have hψc1:Integrable ψc vl:=
  ψ.integrable.norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF λ x=>by simp[ψc])
 have hψc2:MemLp ψc 2 vl:=
  (ψ.memLp 2 vl).norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF λ x=>by simp[ψc])
 have h0:wF (ψ.toLp 2 vl)=hψc2.toLp ψc:=by
  apply Lp.ext;filter_upwards [wp (ψ.toLp 2 vl),ψ.coeFn_toLp 2 vl,hψc2.coeFn_toLp] with x h1 h2 h3;rw[h1,h2,h3]
 have hFψc:∀ ξ:R3,𝓕 ψc ξ=sR (𝓕 (ψ:R3→ℂ) (-ξ)):=λ ξ=>by
  rw[Real.fourier_eq,Real.fourier_eq,← integral_conj];refine iCA (oF λ x=>?_);dsimp only [ψc];rw[Circle.smul_def,cSmd,sEM,map_mul,fCa,fCa,← Complex.exp_conj];congr 2;rw[inner_neg_right,neg_neg,map_mul,cCjR,Complex.conj_I];push_cast;ring
 have hF1:Integrable (λ ξ:R3=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ) vl:=by
  have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) vl:=by rw[← sFC ψ];exact (𝓕 ψ).integrable
  refine hFψ.norm.mono' ((qx t).aestronglyMeasurable.mul hFψ.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul])
 have h5:MemLp (λ ξ:R3=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ) 2 vl:=by
  have hFψ2:MemLp (𝓕 (ψ:R3→ℂ)) 2 vl:=by rw[← sFC ψ];exact (𝓕 ψ).memLp 2 vl
  exact hFψ2.norm.mono' ((qx t).aestronglyMeasurable.mul hFψ2.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul])
 have hF2:Integrable (λ ξ:R3=>q2 (-t) ξ*𝓕 ψc ξ) vl:=by
  have h1:Integrable (λ ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) vl:=by
   have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) vl:=by rw[← sFC ψ];exact (𝓕 ψ).integrable
   exact hFψ.norm.comp_neg
  refine h1.mono' ((qx (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul,hFψc,nCj])
 have h4:MemLp (λ ξ:R3=>q2 (-t) ξ*𝓕 ψc ξ) 2 vl:=by
  have hFψ2:MemLp (λ ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) 2 vl:=by
   have h:MemLp (𝓕 (ψ:R3→ℂ)) 2 vl:=by rw[← sFC ψ];exact (𝓕 ψ).memLp 2 vl
   exact h.norm.comp_measurePreserving (Measure.measurePreserving_neg vl)
  exact hFψ2.mono' ((qx (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul,hFψc,nCj])
 have hU1:((q0 t (ψ.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
   𝓕⁻ (λ ξ=>q2 t ξ*𝓕 (ψ:R3→ℂ) ξ):=by
  have heq:q0 t (ψ.toLp 2 vl)=(FT).symm (h5.toLp _):=by
   change (FT).symm (qa t _)=_;congr 1;apply Lp.ext
   have hFψ_ae:(((FT).toLinearIsometry.toLinearMap (ψ.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
     𝓕 (ψ:R3→ℂ):=qD ψ.integrable (ψ.memLp 2 vl)
   filter_upwards [qn t _,hFψ_ae,h5.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[heq];exact qt hF1 h5
 have hU2:((q0 (-t) (wF (ψ.toLp 2 vl)):L2R3):R3→ℂ) =ᵐ[vl]
   𝓕⁻ (λ ξ=>q2 (-t) ξ*𝓕 ψc ξ):=by
  rw[h0]
  have heq:q0 (-t) (hψc2.toLp ψc)=(FT).symm (h4.toLp _):=by
   change (FT).symm (qa (-t) _)=_;congr 1;apply Lp.ext
   have hFψc_ae:(((FT).toLinearIsometry.toLinearMap (hψc2.toLp ψc):L2R3):R3→ℂ) =ᵐ[vl]
     𝓕 ψc:=qD hψc1 hψc2
   filter_upwards [qn (-t) _,hFψc_ae,h4.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[heq];exact qt hF2 h4
 apply Lp.ext;filter_upwards [wp (q0 t (ψ.toLp 2 vl)),hU1,hU2] with x h1 h2 h3;rw[h1,h2,h3,fIv,fIv,← integral_conj,← integral_neg_eq_self _ vl];refine iCA (oF λ ξ=>?_);dsimp only;rw[hFψc,Circle.smul_def,cSmd,sEM,map_mul,map_mul,fCa,fCa,← Complex.exp_conj]
 have hsm:sR (q2 t (-ξ))=q2 (-t) ξ:=by
  dsimp only [q2];rw[← Complex.exp_conj,norm_neg,map_mul,cCjR,Complex.conj_I];congr 1;push_cast;ring
 rw[hsm];congr 2;rw[inner_neg_left,map_mul,cCjR,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qZ (f:L2R3):Continuous (λ t:ℝ=>q0 t f):=by
 rw[continuous_iff_continuousAt];intro t₀;rw[ContinuousAt,tendsto_iff_norm_sub_tendsto_zero];set g:L2R3:=FT f
 have h5:∀ t:ℝ,‖q0 t f-q0 t₀ f‖^2 =
   ∫ ξ,‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2:=λ t=>by
  have h1:‖q0 t f-q0 t₀ f‖=‖qa t g-qa t₀ g‖:=by
   have h8:q0 t f-q0 t₀ f = (FT).symm (qa t g-qa t₀ g):=by
    rw[map_sub];rfl
   rw[h8,(FT).symm.norm_map]
  rw[h1]
  have h4:((qa t g-qa t₀ g:L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ:=by
   filter_upwards [Lp.coeFn_sub (qa t g) (qa t₀ g),qn t g,qn t₀ g] with ξ h1 h2 h3;rw[h1,Pi.sub_apply,h2,h3];ring
  have h9:=(lpM (qa t g-qa t₀ g)).ae_eq h4
  have h2:eLpNorm ((qa t g-qa t₀ g:L2R3):R3→ℂ) 2 vl = (∫⁻ ξ,eR (‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
   rw[eCA h4,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  have hsq:‖qa t g-qa t₀ g‖^2 = (∫⁻ ξ,eR (‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2)).toReal:=by
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM'];norm_num
  rw[hsq,← eFi h9.norm.integrable_sq
   (oF λ _=>sN _),
   toR (iN λ _=>sN _)]
 have h6:Tendsto (λ t:ℝ=>∫ ξ,‖(q2 t ξ - q2 t₀ ξ)*(g:R3→ℂ) ξ‖^2) (𝓝 t₀) (𝓝 0):=by
  have ha:Integrable (λ ξ=>4*‖(g:R3→ℂ) ξ‖^2) vl:=
   (lpM g).norm.integrable_sq.const_mul 4
  have h0:(0:ℝ)=∫ _ξ:R3,(0:ℝ):=by simp
  rw[h0]
  refine tendsto_integral_filter_of_dominated_convergence (λ ξ=>4*‖(g:R3→ℂ) ξ‖^2)
   ?_ ?_ ha ?_
  ·exact oF λ t =>
    (((qd t).sub (qd t₀)).aestronglyMeasurable.mul
     (lpA g)).norm.pow 2
  ·exact oF λ t=>oF λ ξ=>by
    rw[rN (sN _),nM,mul_pow]
    have hle:‖q2 t ξ - q2 t₀ ξ‖≤2:=by
     calc
      ‖q2 t ξ - q2 t₀ ξ‖≤‖q2 t ξ‖+‖q2 t₀ ξ‖:=nS _ _
      _=2:=by rw[qe,qe];norm_num
    have hsq:‖q2 t ξ - q2 t₀ ξ‖^2≤4:=by nlinarith [nN (q2 t ξ - q2 t₀ ξ)]
    exact mR hsq (sN _)
  ·refine oF λ ξ=>?_
   have hc:Continuous (λ t:ℝ=>q2 t ξ):=by
    unfold q2;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
   have h1:=(((hc.tendsto t₀).sub (tendsto_const_nhds (x:=q2 t₀ ξ))).mul_const ((g:R3→ℂ) ξ)).norm.pow 2;simpa using h1
 have h7:=(Real.continuous_sqrt.tendsto 0).comp h6;rw[Real.sqrt_zero] at h7;refine h7.congr λ t=>?_;dsimp only [Function.comp_apply];rw[← h5 t,rSqS (nN _)]
lemma wL {X:Type*} [MS X] {μ:Measure X}
  {t:X→ℝ} {F:X → L2R3}
  (ht:ASM t μ) (hF:ASM F μ):
  ASM (λ x=>q0 (t x) (F x)) μ:=by
 let t₀:=ht.mk t;let F₀:=hF.mk F;have ht₀:=ht.stronglyMeasurable_mk;have hF₀:=hF.stronglyMeasurable_mk;refine ⟨λ x=>q0 (t₀ x) (F₀ x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop
   (f:=λ n x=>q0 (ht₀.approx n x) (hF₀.approx n x))
   (λ n=>((ht₀.approx n).pair (hF₀.approx n) |>.map
    (λ p:ℝ × L2R3=>q0 p.1 p.2)).stronglyMeasurable) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro ε hε;have h1:=Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε/2) (by linarith);have h2:=Metric.tendsto_atTop.mp (((qZ (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x)) (ε/2) (by linarith);obtain ⟨N₁,hN₁⟩:=h1;obtain ⟨N₂,hN₂⟩:=h2;refine ⟨max N₁ N₂,λ n hn=>?_⟩
  have ha:dist (q0 (ht₀.approx n x) (hF₀.approx n x)) (q0 (ht₀.approx n x) (F₀ x))<ε/2:=by
   rw[dist_eq_norm,← map_sub,(q0 _).norm_map,← dist_eq_norm];exact hN₁ n (le_trans (lML _ _) hn)
  have hb:dist (q0 (ht₀.approx n x) (F₀ x)) (q0 (t₀ x) (F₀ x))<ε/2:=
   hN₂ n (le_trans (lMR _ _) hn)
  exact (dist_triangle _ _ _).trans_lt (by linarith)
 ·filter_upwards [ht.ae_eq_mk,hF.ae_eq_mk] with x h1 h2
  rw[h1,h2]
lemma q1 {F:ℝ → L2R3} {μ:Measure ℝ}
  (hF:ASM F μ):
  ASM (λ s=>q0 (-s) (F s)) μ:=
 wL continuous_neg.aestronglyMeasurable hF
lemma qh {F:ℝ → L2R3} {E:Set ℝ}
  (hF:IgO F E vl):
  IgO (λ s=>q0 (-s) (F s)) E vl:=
 hF.norm.mono' (q1 hF.aestronglyMeasurable)
  (oF λ s=>by rw[(q0 (-s)).norm_map])
def wh (r:ℝ) (v:L2R3):ℝ≥0∞:=
 ∫⁻ x,eR (‖(v:R3→ℂ) x‖^r)
def z2 (r:ℝ) (v:L2R3):ℝ≥0∞:=
 (wh r v)^(1/r)
lemma vj {r:ℝ} (hr:0<r) {v:ℕ → L2R3} {w:L2R3}
  (hlim:Tendsto v atTop (𝓝 w)):
  wh r w≤atTop.liminf (λ n=>wh r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>wh r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨φ,hφ_lim,hφ_atTop⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>wh r (v n));have hvφ:Tendsto (v ∘ φ) atTop (𝓝 w):=hlim.comp hφ_atTop
 have h4:TendstoInMeasure vl (λ n=>((v (φ n):L2R3):R3→ℂ)) atTop ((w:R3→ℂ)):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have h1:=tendsto_iff_norm_sub_tendsto_zero.mp hvφ;have h2:=(eOR.tendsto 0).comp h1;rw[eRz] at h2;refine h2.congr λ n=>?_;dsimp only [Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨ψ,hψ_mono,hψ_ae⟩:=h4.exists_seq_tendsto_ae
 have h3:wh r w≤atTop.liminf (λ n=>wh r (v (φ (ψ n)))):=by
  unfold wh
  have hpt:(λ x=>eR (‖(w:R3→ℂ) x‖^r)) =ᵐ[vl] λ x=>atTop.liminf (λ n=>eR (‖(v (φ (ψ n)):R3→ℂ) x‖^r)):=by
   filter_upwards [hψ_ae] with x hx
   have hc:Continuous (λ z:ℂ=>eR (‖z‖^r)):=
    eOR.comp (cN.rpow_const λ _=>Or.inr hr.le)
   exact ((hc.tendsto _).comp hx).liminf_eq.symm
  rw[lCA hpt]
  exact lintegral_liminf_le' λ n =>
   (((lpA _).norm.aemeasurable).pow_const r).ennreal_ofReal
 have h0:atTop.liminf (λ n=>wh r (v (φ (ψ n)))) =
   atTop.liminf (λ n=>wh r (v n)):=
  (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
 rw[h0] at h3;exact h3
lemma zV {r:ℝ} (hr:0<r) (c:ℝ≥0∞):
  IsClosed {v:L2R3 | wh r v≤c}:=by
 rw[← isSeqClosed_iff_isClosed];intro v w hv hlim;exact (vj hr hlim).trans (Filter.liminf_le_of_frequently_le' (oF hv).frequently)
lemma wj {r:ℝ} (hr:0<r) {X:Type*} [MS X]
  {f:X → L2R3} (hf:SMs f):
  Msb (λ x=>z2 r (f x)):=by
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩
 have h0:Msb (wh r):=by
  refine measurable_of_Ioi λ c=>?_
  have h1:IsOpen (wh r ⁻¹' Ioi c):=by
   have heq:wh r ⁻¹' Ioi c={v:L2R3 | wh r v≤c}ᶜ:=by ext v;simp[mem_Ioi,not_le]
   rw[heq];exact (zV hr c).isOpen_compl
  exact h1.measurableSet
 exact (h0.pow_const (1/r)).comp hf.measurable
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q6 (f:R3→ℂ):L2R3:=
 if h:MemLp f 2 vl then h.toLp f else 0
lemma qm {f:R3→ℂ} (hf:MemLp f 2 vl):(q6 f:R3→ℂ) =ᵐ[vl] f:=by simp only[q6,dif_pos hf];exact hf.coeFn_toLp
lemma vP {f g:R3→ℂ} (hf:MemLp f 2 vl) (hg:MemLp g 2 vl):
  q6 (f+g)=q6 f+q6 g:=by
 apply Lp.ext;filter_upwards [qm (hf.add hg),Lp.coeFn_add (q6 f) (q6 g),qm hf,qm hg] with x h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,Pi.add_apply,h3,h4]
lemma wt:q6 (0:R3→ℂ)=0:=by
 apply Lp.ext;filter_upwards [qm (MemLp.zero (p:=2) (μ:=vl)),Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x h1 h2;rw[h1,h2]
lemma zD {ι:Type*} (S:Finset ι) (f:ι→R3→ℂ)
  (hf:∀ i∈S,MemLp (f i) 2 vl):
  q6 (λ x=>∑ i∈S,f i x)=∑ i∈S,q6 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q6 (λ _:R3=>(0:ℂ))=0 from wt)
 | insert a s ha ih =>
  have hfa:MemLp (f a) 2 vl:=hf a (Finset.mem_insert_self a s)
  have hfs:MemLp (λ x=>∑ i∈s,f i x) 2 vl:=
   memLp_finset_sum s λ i hi=>hf i (Finset.mem_insert_of_mem hi)
  have heq:(λ x=>∑ i∈insert a s,f i x)=f a+(λ x=>∑ i∈s,f i x):=by ext x;simp[Finset.sum_insert ha]
  rw[heq,vP hfa hfs,Finset.sum_insert ha,ih (λ i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma w6 {f:R3→ℂ} (hf:MemLp f 2 vl):
  ‖q6 f‖^2=∫ x:R3,‖f x‖^2:=by
 have hae:=qm hf
 have h2:eLpNorm ((q6 f:L2R3):R3→ℂ) 2 vl = (∫⁻ x:R3,eR (‖f x‖^2))^(1/2:ℝ):=by
  rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
 rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
  show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi hf.norm.integrable_sq (oF λ _=>sN _),
  toR (iN λ _=>sN _)]
lemma q7 {h:ℝ→R3→ℂ}
  (hm:Msb (uncurry h)) (h2:∀ s,MemLp (h s) 2 vl):
  SMs (λ s=>q6 (h s)):=by
 classical
 haveI:Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
 haveI:Fact ((2:ℝ≥0∞)≠⊤):=⟨by norm_num⟩
 haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=ℂ) (p:=2) (μ:=(vl:Measure R3))
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩
 have h8:∀ v:L2R3,Msb (λ s=>dist (q6 (h s)) v):=by
  intro v;set v₀:R3→ℂ:=(lpA v).mk (v:R3→ℂ);have h5:(v:R3→ℂ) =ᵐ[vl] v₀:=(lpA v).ae_eq_mk;have hv₀_m:Msb v₀:=(lpA v).stronglyMeasurable_mk.measurable
  have h1:Msb (λ s=>‖q6 (h s)‖^2):=by
   have heq:(λ s=>‖q6 (h s)‖^2)=λ s =>
     (∫⁻ x:R3,eR (‖h s x‖^2)).toReal:=by
    ext s
    rw[w6 (h2 s),← eFi (h2 s).norm.integrable_sq
     (oF λ _=>sN _),
     toR (iN λ _=>sN _)]
   rw[heq];refine Measurable.ennreal_toReal ?_;exact Measurable.lintegral_prod_right' (eOR.measurable.comp ((cN.measurable.comp hm).pow_const 2))
  have h4:Msb (λ s=>(⟪v,q6 (h s)⟫_ℂ).re):=by
   have heq:(λ s=>(⟪v,q6 (h s)⟫_ℂ).re) = λ s=>∫ x:R3,(sR (v₀ x)*h s x).re:=by
    ext s;rw[L2.inner_def]
    have hc:Integrable (λ x:R3=>⟪(v:R3→ℂ) x,(q6 (h s):R3→ℂ) x⟫_ℂ) vl:=
     L2.integrable_inner v (q6 (h s))
    change Complex.reCLM (∫ x:R3,⟪(v:R3→ℂ) x,(q6 (h s):R3→ℂ) x⟫_ℂ)=_;rw[← Complex.reCLM.integral_comp_comm hc];refine iCA ?_;filter_upwards [h5,qm (h2 s)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
   rw[heq]
   have h0:SMs (λ p:ℝ × R3=>(sR (v₀ p.2)*h p.1 p.2).re):=
    (Complex.continuous_re.measurable.comp
     (((cCC.measurable.comp (hv₀_m.comp mSnd)).mul hm))).stronglyMeasurable
   exact h0.integral_prod_right.measurable
  have h3:(λ s=>dist (q6 (h s)) v) = λ s=>√(‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_ℂ).re+‖v‖^2):=by
   ext s;rw[dist_eq_norm]
   have hsq:‖q6 (h s)-v‖^2=‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_ℂ).re+‖v‖^2:=by
    rw[norm_sub_sq (𝕜:=ℂ),RCLike.re_eq_complex_re];have ha:(⟪q6 (h s),v⟫_ℂ).re=(⟪v,q6 (h s)⟫_ℂ).re:=by rw[← inner_conj_symm,Complex.conj_re]
    rw[ha]
   rw[← hsq,rSqS (nN _)]
  rw[h3];exact Real.continuous_sqrt.measurable.comp ((h1.sub (mC.mul h4)).add mC)
 have h7:Msb (λ s=>q6 (h s)):=by
  refine measurable_of_isOpen λ U hU=>?_;let d:ℕ → L2R3:=TopologicalSpace.denseSeq L2R3;have hd:DenseRange d:=TopologicalSpace.denseRange_denseSeq L2R3;let I:Set (ℕ × ℕ):={p | Metric.ball (d p.1) ((p.2:ℝ)+1)⁻¹ ⊆ U}
  have h9:U=⋃ p:ℕ × ℕ,if p∈I then Metric.ball (d p.1) ((p.2:ℝ)+1)⁻¹ else ∅:=by
   ext x;simp only[Set.mem_iUnion];constructor
   ·intro hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x hx;obtain ⟨m,hm⟩:=exists_nat_gt (2/r)
    have hm1:(2:ℝ)/((m:ℝ)+1)<r:=by
     rw[div_lt_iff₀ (by positivity)]
     have:2<(m:ℝ)*r:=(div_lt_iff₀ hr).mp hm
     nlinarith
    have hb:(0:ℝ)<((m:ℝ)+1)⁻¹:=by positivity
    obtain ⟨_,⟨n,rfl⟩,hn⟩:=Metric.mem_closure_iff.mp (hd x) ((m:ℝ)+1)⁻¹ hb;refine ⟨(n,m),?_⟩
    have h6:(n,m)∈I:=by
     intro y hy;apply hball;rw[mem_ball] at hy ⊢
     calc
      dist y x≤dist y (d n)+dist (d n) x:=dist_triangle _ _ _
      _=dist y (d n)+dist x (d n):=by rw[dist_comm (d n) x]
      _<((m:ℝ)+1)⁻¹+((m:ℝ)+1)⁻¹:=add_lt_add hy hn
      _=2/((m:ℝ)+1):=by ring
      _<r:=hm1
    rw[if_pos h6,mem_ball];exact hn
   ·rintro ⟨p,hp⟩
    by_cases hmem:p∈I
    ·rw[if_pos hmem] at hp;exact hmem hp
    ·rw[if_neg hmem] at hp;exact False.elim hp
  rw[h9,Set.preimage_iUnion];refine MeasurableSet.iUnion λ p=>?_
  by_cases hmem:p∈I
  ·rw[if_pos hmem]
   exact mLt (h8 (d p.1)) mC
  ·rw[if_neg hmem];simp
 exact h7.stronglyMeasurable
lemma wr {t s:ℝ} (hts:t≠s) {u v:L2R3}
  (hu1:Integrable (u:R3→ℂ) vl) (hv1:Integrable (v:R3→ℂ) vl):
  ‖⟪q0 (-s) u,q0 (-t) v⟫_ℂ‖ ≤
   (4*π*|t-s|)^(-(3/2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by
 have h3:t-s≠0:=sub_ne_zero.mpr hts;have h4:⟪q0 (-s) u,q0 (-t) v⟫_ℂ=⟪q0 (t-s) u,v⟫_ℂ:=by rw[wf,z1,show -(-s)+-t=-(t-s) by ring,← wf]
 rw[h4,L2.inner_def];have h0:=z7 h3 hu1 (lpM u)
 have hsf:zz (t-s) (u:R3→ℂ) =ᵐ[vl] (q0 (t-s) u:R3→ℂ):=by
  have h:=wq (t-s) (lpM u);rw[Lp.toLp_coeFn u (lpM u)] at h;exact Filter.EventuallyEq.of_eq h
 have hbd:∀ᵐ x:R3 ∂vl,‖⟪(q0 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖ ≤ ((4*π*|t-s|)^(-(3/2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖:=by
  filter_upwards [h0,hsf] with x h1 h2;rw[← h2,RCLike.inner_apply',nM,RCLike.norm_conj];exact mR h1 (nN _)
 calc
  ‖∫ x:R3,⟪(q0 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖
   ≤ ∫ x:R3,‖⟪(q0 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖:=
    nIL _
  _≤∫ x:R3,((4*π*|t-s|)^(-(3/2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖:=
    integral_mono_ae (L2.integrable_inner _ _).norm (hv1.norm.const_mul _) hbd
  _=(4*π*|t-s|)^(-(3/2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by rw[iCM,mul_assoc]
lemma vA (j:ℤ) {p q:ℝ→ℝ} (hp_m:Msb p) (hq_m:Msb q)
  (hp_nn:∀ s,0≤p s) (hq_nn:∀ t,0≤q t)
  (hp2:Integrable (λ s=>p s^2) vl) (hq2:Integrable (λ t=>q t^2) vl):
  ∫ t:ℝ,(∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t) ≤
   (2:ℝ)^j*√(∫ s,p s^2)*√(∫ t,q t^2):=by
 set D:Set (ℝ × ℝ):={z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
 have he:MsS D:=
  (mLe mC (mFst.sub mSnd)).inter
   (mLt (mFst.sub mSnd) mC)
 have h2j:(0:ℝ)<(2:ℝ)^j:=by positivity
 have hi:(2:ℝ)^(j+1)-(2:ℝ)^j=(2:ℝ)^j:=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0)];ring
 have hh:∀ t:ℝ,(vl (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))).toReal=(2:ℝ)^j:=λ t=>by
  rw[Real.volume_Ioc,toR (by linarith)];linarith [hi]
 have hlen':∀ s:ℝ,(vl (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=λ s=>by
  rw[Real.volume_Ico,toR (by linarith)];linarith [hi]
 have h6:Integrable (λ z:ℝ × ℝ=>D.indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   exact ((hp_m.comp mSnd).pow_const 2).indicator he |>.aestronglyMeasurable)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have heq:(λ t:ℝ=>D.indicator (λ z=>p z.2^2) (t,s)) =
     (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mem_setOf_eq,Set.mem_Ico];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h4.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h'))]
   rw[heq];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have heq:(λ s:ℝ=>∫ t:ℝ,‖D.indicator (λ z=>p z.2^2) (t,s)‖) =
     λ s=>(2:ℝ)^j*p s^2:=by
    ext s
    have hpt:(λ t:ℝ=>‖D.indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,D,mem_setOf_eq,Set.mem_Ico];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
     ·rw[if_pos h,if_pos (h4.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h')),nZ]
    rw[hpt,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
   rw[heq];exact hp2.const_mul _
 have h5:Integrable (λ z:ℝ × ℝ=>D.indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff (by
   exact ((hq_m.comp mFst).pow_const 2).indicator he |>.aestronglyMeasurable)]
  refine ⟨oF λ t=>?_,?_⟩
  ·have heq:(λ s:ℝ=>D.indicator (λ z=>q z.1^2) (t,s)) =
     (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h4.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h'))]
   rw[heq];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
  ·have heq:(λ t:ℝ=>∫ s:ℝ,‖D.indicator (λ z=>q z.1^2) (t,s)‖) =
     λ t=>(2:ℝ)^j*q t^2:=by
    ext t
    have hpt:(λ s:ℝ=>‖D.indicator (λ z=>q z.1^2) (t,s)‖) = (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
     ·rw[if_pos h,if_pos (h4.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h')),nZ]
    rw[hpt,iInd mIoc,sIC,sEM,Measure.real,hh t]
   rw[heq];exact hq2.const_mul _
 have h7:Integrable (λ z:ℝ × ℝ=>D.indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
  refine ((h6.add h5).const_mul (1/2:ℝ)).mono' (((hp_m.comp mSnd).mul (hq_m.comp mFst)).indicator he).aestronglyMeasurable (oF λ z=>?_);dsimp only [Pi.add_apply]
  by_cases hz:z∈D
  ·rw[iM hz,iM hz,iM hz,rN (mN (hp_nn _) (hq_nn _))]
   nlinarith [sN (p z.2-q z.1)]
  ·simp[iNM hz]
 have hc:∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2^2) z ∂(vl.prod vl) = (2:ℝ)^j*∫ s,p s^2:=by
  rw[integral_prod_symm _ h6]
  have heq:(λ s:ℝ=>∫ t:ℝ,D.indicator (λ z=>p z.2^2) (t,s)) = λ s=>(2:ℝ)^j*p s^2:=by
   ext s
   have hpt:(λ t:ℝ=>D.indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mem_setOf_eq,Set.mem_Ico];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h4.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h'))]
   rw[hpt,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
  rw[heq,iCM]
 have hb:∫ z:ℝ × ℝ,D.indicator (λ z=>q z.1^2) z ∂(vl.prod vl) = (2:ℝ)^j*∫ t,q t^2:=by
  rw[integral_prod _ h5]
  have heq:(λ t:ℝ=>∫ s:ℝ,D.indicator (λ z=>q z.1^2) (t,s)) = λ t=>(2:ℝ)^j*q t^2:=by
   ext t
   have hpt:(λ s:ℝ=>D.indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h4.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h4.mpr h'))]
   rw[hpt,iInd mIoc,sIC,sEM,Measure.real,hh t]
  rw[heq,iCM]
 have hd:∫ t:ℝ,(∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t) =
   ∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl):=by
  rw[integral_prod _ h7];congr 1;ext t;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have h4:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
  ·rw[if_pos (h4.mp h),if_pos h]
  ·rw[if_neg (λ h'=>h (h4.mpr h')),if_neg h]
 rw[hd]
 have ha:∀ lam > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl) ≤ (lam/2)*((2:ℝ)^j*∫ s,p s^2)+(1/(2*lam))*((2:ℝ)^j*∫ t,q t^2):=by
  intro lam h3
  calc
   ∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)
    ≤ ∫ z:ℝ × ℝ,((lam/2)*D.indicator (λ z=>p z.2^2) z +
      (1/(2*lam))*D.indicator (λ z=>q z.1^2) z) ∂(vl.prod vl):=by
     refine iMo h7 ((h6.const_mul _).add (h5.const_mul _)) λ z=>?_
     by_cases hz:z∈D
     ·rw[iM hz,iM hz,iM hz]
      have hsq:0≤(lam*p z.2-q z.1)^2:=sN _
      have hdiv:0≤(lam*p z.2-q z.1)^2/(2*lam):=div_nonneg hsq (by positivity)
      have hexp:(lam/2)*p z.2^2+(1/(2*lam))*q z.1^2-p z.2*q z.1 =
        (lam*p z.2-q z.1)^2/(2*lam):=by field_simp [h3.ne'];ring
      linarith
     ·simp[iNM hz]
   _=(lam/2)*((2:ℝ)^j*∫ s,p s^2)+(1/(2*lam))*((2:ℝ)^j*∫ t,q t^2):=by
     rw[integral_add (h6.const_mul _) (h5.const_mul _),
      iCM,iCM,hc,hb]
 set A:=∫ s,p s^2;set B:=∫ t,q t^2;have hA:0≤A:=iN λ _=>sN _;have hB:0≤B:=iN λ _=>sN _
 by_cases hA0:A=0
 ·have hle:∀ ε > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤ε:=by
   intro ε hε;set lam:=(2:ℝ)^j*B/ε+1;have h3:0<lam:=by positivity
   have h1:=ha lam h3;rw[hA0,mul_zero,mul_zero,zero_add] at h1;refine h1.trans ?_;rw[one_div_mul_eq_div,div_le_iff₀ (by positivity:0<2*lam)]
   have:(2:ℝ)^j*B<ε*lam:=by
    dsimp only [lam]
    have:ε*((2:ℝ)^j*B/ε+1)=(2:ℝ)^j*B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have h0:∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤0:=by
   by_contra hgt;push_neg at hgt
   linarith [hle _ (half_pos hgt)]
  rw[hA0,Real.sqrt_zero,mul_zero,zero_mul];exact h0
 ·by_cases hB0:B=0
  ·have hle:∀ ε > (0:ℝ),∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤ε:=by
    intro ε hε;set lam:=ε/((2:ℝ)^j*A+1);have h3:0<lam:=by positivity
    have h1:=ha lam h3;rw[hB0,mul_zero,mul_zero,add_zero] at h1;refine h1.trans ?_
    have:lam*((2:ℝ)^j*A)≤ε:=by
     dsimp only [lam];rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)];nlinarith
    linarith
   have h0:∫ z:ℝ × ℝ,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤0:=by
    by_contra hgt;push_neg at hgt
    linarith [hle _ (half_pos hgt)]
   rw[hB0,Real.sqrt_zero,mul_zero];exact h0
  ·have h9:0<A:=lt_of_le_of_ne hA (Ne.symm hA0)
   have h8:0<B:=lt_of_le_of_ne hB (Ne.symm hB0);set lam:=√B/√A;have h3:0<lam:=div_pos (Real.sqrt_pos.mpr h8) (Real.sqrt_pos.mpr h9);refine (ha lam h3).trans_eq ?_;have hk:√A*√A=A:=Real.mul_self_sqrt hA;have hj:√B*√B=B:=Real.mul_self_sqrt hB;have hg:√A≠0:=(Real.sqrt_pos.mpr h9).ne';have hf:√B≠0:=(Real.sqrt_pos.mpr h8).ne';dsimp only [lam]
   field_simp [hg,hf];nlinarith [hk,hj]
def Tj (j:ℤ) (P Q:ℝ → L2R3):ℂ:=
 ∫ t:ℝ,∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ
lemma vD (j:ℤ) {P Q:ℝ → L2R3}
  (hP_int:Integrable P vl) (hQ_int:Integrable Q vl)
  (hP1:∀ s,Integrable ((P s:L2R3):R3→ℂ) vl)
  (hQ1:∀ t,Integrable ((Q t:L2R3):R3→ℂ) vl)
  (hP1_L2:Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) vl)
  (hQ1_L2:Integrable (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2) vl):
  ‖Tj j P Q‖≤(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(j:ℝ)/2) *√(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *√(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by
 let P₀:=hP_int.aestronglyMeasurable.mk P;let Q₀:=hQ_int.aestronglyMeasurable.mk Q;have hP₀_sm:SMs P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk;have hQ₀_sm:SMs Q₀:=hQ_int.aestronglyMeasurable.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk
 have hQ₀_ae:Q =ᵐ[vl] Q₀:=hQ_int.aestronglyMeasurable.ae_eq_mk;let p:ℝ→ℝ:=λ s=>(z2 1 (P₀ s)).toReal;let q:ℝ→ℝ:=λ t=>(z2 1 (Q₀ t)).toReal;have hl:Msb p:=(wj one_pos hP₀_sm).ennreal_toReal;have ho:Msb q:=(wj one_pos hQ₀_sm).ennreal_toReal
 have ha:∀ᵐ s,p s=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
  filter_upwards [hP₀_ae] with s hs;dsimp only [p];rw[← hs];unfold z2 wh;simp only[div_one,eR1',Real.rpow_one];rw[← eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have h9:∀ᵐ t,q t=∫ x:R3,‖(Q t:R3→ℂ) x‖:=by
  filter_upwards [hQ₀_ae] with t ht;dsimp only [q];rw[← ht];unfold z2 wh;simp only[div_one,eR1',Real.rpow_one];rw[← eFi (hQ1 t).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have hp2:Integrable (λ s=>p s^2) vl:=
  hP1_L2.congr (ha.mono λ s hs=>by dsimp only;rw[hs])
 have hq2:Integrable (λ t=>q t^2) vl:=
  hQ1_L2.congr (h9.mono λ t ht=>by dsimp only;rw[ht])
 have hb:(0:ℝ)<(2:ℝ)^j:=by positivity
 have hC:∀ t s:ℝ,s∈Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j) → ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *((∫ x:R3,‖(P s:R3→ℂ) x‖)*(∫ x:R3,‖(Q t:R3→ℂ) x‖)):=by
  intro t s hs;have hc:(2:ℝ)^j≤t-s:=by linarith [hs.2]
  have h7:0<t-s:=lt_of_lt_of_le hb hc;have hm:t≠s:=sub_ne_zero.mp h7.ne';have h1:=wr hm (hP1 s) (hQ1 t);have hu:|t-s|=t-s:=aOP h7;rw[hu] at h1
  have hk:(4*π*(t-s))^(-(3/2:ℝ)) ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2):=by
   rw[mul_rpow (by positivity) h7.le];refine mL ?_ (by positivity)
   calc
    (t-s)^(-(3/2:ℝ))≤((2:ℝ)^j)^(-(3/2:ℝ)):=
      rpow_le_rpow_of_nonpos hb hc (by norm_num)
    _=(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2):=by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
  refine h1.trans ?_;rw[mul_assoc];exact mR hk (mN (iN λ _=>nN _) (iN λ _=>nN _))
 have h6:∀ t:ℝ,IgO (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=λ t=>by
  have hsm:ASM (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (vl.restrict (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))):=
   (q1 hP_int.aestronglyMeasurable.restrict).inner
    aestronglyMeasurable_const
  refine ((hP_int.norm.const_mul ‖Q t‖).integrableOn).mono' hsm (oF λ s=>?_)
  calc
   ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
   _=‖Q t‖*‖P s‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mul_comm]
 have h4:∀ t:ℝ,IgO (λ s=>p s*q t) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=λ t=>by
  have hp:IgO p (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=by
   have h1:IgO (λ s=>(1:ℝ)+p s^2) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=
    (iOC (hs:=measure_Ioc_lt_top.ne)).add hp2.integrableOn
   exact h1.mono' hl.aestronglyMeasurable (oF λ s=>by
    rw[rN ENNReal.toReal_nonneg];nlinarith [sN (p s-1)])
  exact hp.mul_const (q t)
 have h5:Integrable (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t) vl:=by
  have hh:MsS {z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}:=
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have hq:∀ t:ℝ,(vl (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))).toReal=(2:ℝ)^j:=λ t=>by
   rw[Real.volume_Ioc,toR (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have hlen':∀ s:ℝ,(vl (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=λ s=>by
   rw[Real.volume_Ico,toR (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have hj:Integrable (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>p z.2^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff' (by
   have hsm:Msb (λ z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) z):=
    ((hl.comp mSnd).pow_const 2).indicator hh
   exact hsm.aestronglyMeasurable)];refine ⟨oF λ s=>?_,?_⟩
   ·have heq:(λ t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
      (λ z=>p z.2^2) (t,s)) =
      (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mem_setOf_eq,Set.mem_Ico];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
     ·rw[if_pos h,if_pos (h0.mp h)]
     ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
    rw[heq];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
   ·have heq:(λ s:ℝ=>∫ t:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
      (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:ℝ)^j*p s^2:=by
     ext s
     have hpt:(λ t:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
      ext t;simp only[indicator,mem_setOf_eq,Set.mem_Ico];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
      ·rw[if_pos h,if_pos (h0.mp h),rN (sN _)]
      ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h')),nZ]
     rw[hpt,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
    rw[heq];exact hp2.const_mul _
  have hi:Integrable (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>q z.1^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff (by
   have hsm:Msb (λ z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>q z.1^2) z):=
    ((ho.comp mFst).pow_const 2).indicator hh
   exact hsm.aestronglyMeasurable)];refine ⟨oF λ t=>?_,?_⟩
   ·have heq:(λ s:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
      (λ z=>q z.1^2) (t,s)) =
      (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
     ·rw[if_pos h,if_pos (h0.mp h)]
     ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
    rw[heq];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
   ·have heq:(λ t:ℝ=>∫ s:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
      (λ z=>q z.1^2) (t,s)‖)=λ t=>(2:ℝ)^j*q t^2:=by
     ext t
     have hpt:(λ s:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖) = (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)).indicator (λ _=>q t^2):=by
      ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
      ·rw[if_pos h,if_pos (h0.mp h),rN (sN _)]
      ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h')),nZ]
     rw[hpt,iInd mIoc,sIC,sEM,Measure.real,hq t]
    rw[heq];exact hq2.const_mul _
  have hf:Integrable (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
   refine ((hj.add hi).const_mul (1/2:ℝ)).mono' (((hl.comp mSnd).mul (ho.comp mFst)).indicator hh).aestronglyMeasurable (oF λ z=>?_);dsimp only [Pi.add_apply]
   by_cases hz:z∈({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}:Set (ℝ × ℝ))
   ·rw[iM hz,iM hz,iM hz,rN (mN ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    nlinarith [sN (p z.2-q z.1)]
   ·simp[iNM hz]
  refine hf.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
  ·rw[if_pos h,if_pos (h0.mp h)]
  ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) vl:=by
  have he:ASM (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hh:MsS {z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}:=
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   refine (AEStronglyMeasurable.inner ?_ ?_).indicator hh
   ·exact (q1 hP_int.aestronglyMeasurable).comp_snd
   ·exact (q1 hQ_int.aestronglyMeasurable).comp_fst
  have hsm:ASM (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) vl:=by
   refine he.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos h,if_pos (h0.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
  have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=by
   filter_upwards [h9] with t hqt
   calc
    ‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
    _≤∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ((4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2))*(p s*q t):=by
     refine integral_mono_ae (h6 t).norm ((h4 t).const_mul _) ?_
     filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs hps
     rw[hps,hqt];exact hC t s hs
    _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
      ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=iCM _ _
  exact (h5.const_mul _).mono' hsm.norm (h8.mono λ t ht=>by
   rwa [rN (nN _)])
 have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=by
  filter_upwards [h9] with t hqt
  calc
   ‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
   _≤∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ((4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2))*(p s*q t):=by
    refine integral_mono_ae (h6 t).norm ((h4 t).const_mul _) ?_
    filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs hps
    rw[hps,hqt];exact hC t s hs
   _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
     ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=iCM _ _
 have hn:=vA j hl ho (λ _=>ENNReal.toReal_nonneg) (λ _=>ENNReal.toReal_nonneg) hp2 hq2
 have hg:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2:=
  iCA (ha.mono λ s hs=>by dsimp only;rw[hs])
 have hd:∫ t,q t^2=∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2:=
  iCA (h9.mono λ t ht=>by dsimp only;rw[ht])
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _≤∫ t,(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
     ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=
    integral_mono_ae h3 (h5.const_mul _) h8
  _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
     ∫ t,∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=
    iCM _ _
  _≤(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
     ((2:ℝ)^j*√(∫ s,p s^2)*√(∫ t,q t^2)):=
    mL hn (by positivity)
  _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(j:ℝ)/2) *
     √(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
     √(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by
    rw[hg,hd]
    have hr:(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2)*(2:ℝ)^j=(2:ℝ)^(-(j:ℝ)/2):=by
     rw[← rpow_intCast (2:ℝ) j,← rpow_add (by norm_num:(0:ℝ)<2)]
     congr 1;ring
    calc
     (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
       ((2:ℝ)^j*√(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
        √(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2))
      = (4*π)^(-(3/2:ℝ))*((2:ℝ)^(-(3:ℝ)*(j:ℝ)/2)*(2:ℝ)^j) *
       √(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *
       √(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by ring
     _=_:=by rw[hr]
lemma z5 {a b:ℝ→ℝ}
  (ha_m:ASM a vl) (hb_m:ASM b vl)
  (ha_nn:∀ t,0≤a t) (hb_nn:∀ t,0≤b t)
  (ha2:Integrable (λ t=>a t^2) vl) (hb2:Integrable (λ t=>b t^2) vl):
  ∫ t,a t*b t≤√(∫ t,a t^2)*√(∫ t,b t^2):=by
 have hab:Integrable (λ t=>a t*b t) vl:=by
  refine ((ha2.add hb2).const_mul (1/2:ℝ)).mono' (ha_m.mul hb_m) (oF λ t=>?_);dsimp only [Pi.add_apply];rw[rN (mN (ha_nn t) (hb_nn t))];nlinarith [sN (a t-b t)]
 set A:=∫ t,a t^2;set B:=∫ t,b t^2;have hA:0≤A:=iN λ _=>sN _;have hB:0≤B:=iN λ _=>sN _
 have h4:∀ lam > (0:ℝ),∫ t,a t*b t≤(lam/2)*A+(1/(2*lam))*B:=λ lam hlam_pos=>by
  calc
   ∫ t,a t*b t
    ≤ ∫ t,((lam/2)*a t^2+(1/(2*lam))*b t^2):=by
     refine iMo hab ((ha2.const_mul _).add (hb2.const_mul _)) λ t=>?_
     have hsq:0≤(lam*a t-b t)^2/(2*lam):=div_nonneg (sN _) (by positivity)
     have hexp:(lam/2)*a t^2+(1/(2*lam))*b t^2-a t*b t =
       (lam*a t-b t)^2/(2*lam):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(lam/2)*A+(1/(2*lam))*B:=by rw[integral_add (ha2.const_mul _) (hb2.const_mul _),iCM,iCM]
 by_cases hA0:A=0
 ·have hle:∀ ε > (0:ℝ),∫ t,a t*b t≤ε:=λ ε hε=>by
   set lam:=B/ε+1;have h1:=h4 lam (by positivity);rw[hA0,mul_zero,zero_add] at h1;refine h1.trans ?_;rw[one_div_mul_eq_div,div_le_iff₀ (by positivity:0<2*lam)]
   have:B<ε*lam:=by
    dsimp only [lam];have:ε*(B/ε+1)=B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have h0:∫ t,a t*b t≤0:=by by_contra hgt;push_neg at hgt;linarith [hle _ (half_pos hgt)]
  rw[hA0,Real.sqrt_zero,zero_mul];exact h0
 ·by_cases hB0:B=0
  ·have hle:∀ ε > (0:ℝ),∫ t,a t*b t≤ε:=λ ε hε=>by
    set lam:=ε/(A+1);have h1:=h4 lam (by positivity);rw[hB0,mul_zero,add_zero] at h1;refine h1.trans ?_
    have:lam*A≤ε:=by dsimp only [lam];rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)];nlinarith
    linarith
   have h0:∫ t,a t*b t≤0:=by by_contra hgt;push_neg at hgt;linarith [hle _ (half_pos hgt)]
   rw[hB0,Real.sqrt_zero,mul_zero];exact h0
  ·have h3:0<A:=lt_of_le_of_ne hA (Ne.symm hA0)
   have h2:0<B:=lt_of_le_of_ne hB (Ne.symm hB0);set lam:=√B/√A;refine (h4 lam (div_pos (Real.sqrt_pos.mpr h2) (Real.sqrt_pos.mpr h3))).trans_eq ?_;have h8:=Real.mul_self_sqrt hA;have h7:=Real.mul_self_sqrt hB;have h6:√A≠0:=(Real.sqrt_pos.mpr h3).ne';have h5:√B≠0:=(Real.sqrt_pos.mpr h2).ne'
   dsimp only [lam];field_simp [h6,h5];nlinarith [h8,h7]
lemma z4 {E:Set ℝ} {L s:ℝ} (hL:0<L)
  (hEsub:∀ r∈E,|r-s|≤L):
  ∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ)))≤eR (4*L^(1/2:ℝ)):=by
 have hd:E ⊆ Icc (s-L) (s+L):=λ r hr=>by
  have h:=abs_le.mp (hEsub r hr);exact ⟨by linarith,by linarith⟩
 have hc:=lintegral_mono_set (μ:=vl) (f:=λ r:ℝ=>eR (|r-s|^(-(1/2:ℝ)))) hd;refine hc.trans ?_
 have h0:IntervalIntegrable (λ u:ℝ=>u^(-(1/2:ℝ))) vl 0 L:=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:ℝ) < -(1/2:ℝ))
 have h6:IgO (λ u:ℝ=>u^(-(1/2:ℝ))) (Ioc 0 L) vl:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp h0
 have h3:∫ u in Ioc 0 L,u^(-(1/2:ℝ))=2*L^(1/2:ℝ):=by
  rw[← iIOL hL.le,integral_rpow (Or.inl (by norm_num:-(1:ℝ) < -(1/2:ℝ)))];norm_num [rZR (by norm_num:(1/2:ℝ)≠0)];ring
 let g1:ℝ→ℝ:=(Ioc 0 L).indicator (λ u:ℝ=>u^(-(1/2:ℝ)));have hg1:Integrable g1 vl:=(iiIff mIoc).mpr h6;have hg2:Integrable (λ u:ℝ=>g1 (-u)) vl:=hg1.comp_neg;have h5:Integrable (λ u:ℝ=>g1 u+g1 (-u)) vl:=hg1.add hg2;have h4:∫ u:ℝ,(g1 u+g1 (-u))=4*L^(1/2:ℝ):=by rw[integral_add hg1 hg2,integral_neg_eq_self g1 vl,iInd mIoc,h3];ring
 have ha:Integrable (λ r:ℝ=>g1 (r-s)+g1 (-(r-s))) vl:=h5.comp_sub_right s;have h9:∫ r:ℝ,(g1 (r-s)+g1 (-(r-s)))=4*L^(1/2:ℝ):=by rw[integral_sub_right_eq_self (λ u=>g1 u+g1 (-u)) s,h4]
 have h7:(λ r:ℝ=>(Icc (s-L) (s+L)).indicator (λ r=>|r-s|^(-(1/2:ℝ))) r) =ᵐ[vl] λ r:ℝ=>g1 (r-s)+g1 (-(r-s)):=by
  have hne:∀ᵐ r:ℝ ∂vl,r≠s:=measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s)
  filter_upwards [hne] with r hrs
  by_cases hmem:r∈Icc (s-L) (s+L)
  ·rw[iM hmem]
   rcases lt_or_gt_of_ne hrs with hlt | hgt
   ·have h1:r-s∉Ioc 0 L:=λ h=>not_lt.mpr h.1.le (sub_neg.mpr hlt)
    have h2:-(r-s)∈Ioc 0 L:=⟨by linarith,by linarith [hmem.1]⟩;simp only[g1,iNM h1,iM h2,zero_add];rw[abs_of_neg (sub_neg.mpr hlt)]
   ·have h1:r-s∈Ioc 0 L:=⟨sub_pos.mpr hgt,by linarith [hmem.2]⟩
    have h2:-(r-s)∉Ioc 0 L:=λ h=>by linarith [h.1]
    simp only[g1,iM h1,iNM h2,add_zero];rw[aOP (sub_pos.mpr hgt)]
  ·rw[iNM hmem]
   have h1:r-s∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.1,hL],by linarith [h.2]⟩;have h2:-(r-s)∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.2],by linarith [h.1,hL]⟩;simp only[g1,iNM h1,iNM h2,add_zero]
 have hb:IgO (λ r:ℝ=>|r-s|^(-(1/2:ℝ))) (Icc (s-L) (s+L)) vl:=
  (iiIff mIcc).mp (ha.congr h7.symm)
 have h8:∫ r in Icc (s-L) (s+L),|r-s|^(-(1/2:ℝ))=4*L^(1/2:ℝ):=by rw[← iInd mIcc,iCA h7,h9]
 rw[← h8,eFi hb
  (oF λ _=>rNN (abs_nonneg _) _)]
lemma zk {E:Set ℝ} (hEm:MsS E) {L:ℝ} (hL:0<L)
  (hEdiam:∀ s∈E,∀ r∈E,|r-s|≤L)
  {P:ℝ → L2R3} (hP_int:IgO P E vl)
  (hP1:∀ s∈E,Integrable (P s:R3→ℂ) vl)
  {p:ℝ→ℝ} (hp_m:Msb p) (hp_nn:∀ s,0≤p s)
  (hp_ae:∀ᵐ s ∂(vl.restrict E),p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ))
  (hp2_int:IgO (λ s=>p s^2) E vl):
  ‖∫ s in E,q0 (-s) (P s)‖ ≤
   2*(4*π)^(-(1/4:ℝ))*L^(1/4:ℝ)*√(∫ s in E,p s^2):=by
 set v:L2R3:=∫ s in E,q0 (-s) (P s)
 have he:IgO (λ s=>q0 (-s) (P s)) E vl:=
  qh hP_int
 have ha:⟪v,v⟫_ℂ=∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ:=by
  let Lv:L2R3 →L[ℝ] ℂ:=
   {toLinearMap:=
     {toFun:=λ w=>⟪w,v⟫_ℂ
      map_add':=λ w1 w2=>inner_add_left w1 w2 v
      map_smul':=λ r w=>by
       simp only[RingHom.id_apply];change ⟪(r:ℂ) • w,v⟫_ℂ=(r:ℂ)*⟪w,v⟫_ℂ;rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  have h1:⟪v,v⟫_ℂ=∫ s in E,⟪q0 (-s) (P s),v⟫_ℂ:=(Lv.integral_comp_comm he).symm;rw[h1];refine sICF hEm λ s _=>?_;exact ((innerSL ℂ (q0 (-s) (P s))).integral_comp_comm he).symm
 have h4:‖v‖^2=‖⟪v,v⟫_ℂ‖:=by rw[inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (nN v)]
 have h2:Integrable (λ z:ℝ × ℝ=>‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖) ((vl.restrict E).prod (vl.restrict E)):=by
  have hsm:ASM (λ z:ℝ × ℝ=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ) ((vl.restrict E).prod (vl.restrict E)):=
   AEStronglyMeasurable.inner
    (q1 hP_int.aestronglyMeasurable).comp_fst
    (q1 hP_int.aestronglyMeasurable).comp_snd
  exact (hP_int.norm.mul_prod hP_int.norm).mono' hsm.norm (oF λ z=>by
   rw[rN (nN _)]
   calc
    ‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖
     ≤ ‖q0 (-z.1) (P z.1)‖*‖q0 (-z.2) (P z.2)‖:=nILN _ _
    _=‖P z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map])
 have h6:‖v‖^2≤∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
  rw[h4,ha]
  calc
   ‖∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
    ≤ ∫ s in E,‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=nIL _
   _≤∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
     have h1:IgO (λ s=>‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖) E vl:=by
      have hsm:ASM (λ s=>∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ) (vl.restrict E):=by
       have hp:ASM (λ z:ℝ × ℝ=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ)
         ((vl.restrict E).prod (vl.restrict E)):=
        AEStronglyMeasurable.inner
         (q1 hP_int.aestronglyMeasurable).comp_fst
         (q1 hP_int.aestronglyMeasurable).comp_snd
       exact hp.integral_prod_right'
      exact h2.integral_prod_left.mono' hsm.norm (oF λ s=>by
       rw[rN (nN _)];exact nIL _)
     exact iMo h1 h2.integral_prod_left λ s=>nIL _
 have h3:eR (‖v‖^2) ≤
   ∫⁻ s in E,∫⁻ r in E,eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
  refine (eRl h6).trans ?_
  rw[eFi h2.integral_prod_left
   (oF λ s=>iN λ _=>nN _)]
  refine lintegral_mono_ae ?_;filter_upwards [h2.prod_right_ae] with s hs;rw[eFi hs (oF λ _=>nN _)]
 have h9:∀ᵐ s ∂(vl.restrict E),∀ᵐ r ∂(vl.restrict E),eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ eR ((4*π)^(-(1/2:ℝ))/2) *(eR (|r-s|^(-(1/2:ℝ))*p s^2) +eR (|r-s|^(-(1/2:ℝ))*p r^2)):=by
  filter_upwards [aRM hEm,hp_ae] with s hs hps
  have hn:∀ᵐ r ∂(vl.restrict E),r≠s:=
   ae_restrict_of_ae (measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s))
  filter_upwards [aRM hEm,hp_ae,hn] with r hr hpr hrs
  have hL2:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖≤‖P s‖*‖P r‖:=by
   calc
    ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
     ≤ ‖q0 (-s) (P s)‖*‖q0 (-r) (P r)‖:=nILN _ _
    _=‖P s‖*‖P r‖:=by rw[(q0 _).norm_map,(q0 _).norm_map]
  have hL1:=wr hrs (hP1 s hs) (hP1 r hr);have hq:=rLP (nN _) hL1 (by norm_num:(0:ℝ)≤1/3);have ho:=rLP (nN _) hL2 (by norm_num:(0:ℝ)≤2/3);have hg:0 < |r-s|:=abs_pos.mpr (sub_ne_zero.mpr hrs);have h7:0≤∫ x:R3,‖(P s:R3→ℂ) x‖:=iN λ _=>nN _;have h8:0≤∫ x:R3,‖(P r:R3→ℂ) x‖:=iN λ _=>nN _
  have hu:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ (4*π)^(-(1/2:ℝ))*|r-s|^(-(1/2:ℝ))*(p s*p r):=by
   have ht:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ =
     ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^(1/3:ℝ) *
     ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^(2/3:ℝ):=by
    by_cases h0:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖=0
    ·rw[h0,rZR (by norm_num),zero_mul]
    ·rw[← rpow_add (lt_of_le_of_ne (nN _) (Ne.symm h0))];norm_num
   rw[ht];have hx:=mul_le_mul hq ho (rNN (nN _) _) (by positivity);refine hx.trans_eq ?_
   have hl:(∫ x:R3,‖(P s:R3→ℂ) x‖)^(1/3:ℝ)*‖P s‖^(2/3:ℝ)=p s:=by
    have hsq:((∫ x:R3,‖(P s:R3→ℂ) x‖)^(1/3:ℝ)*‖P s‖^(2/3:ℝ))^2=p s^2:=by
     rw[hps,mul_pow,← rpow_natCast _ 2,← rpow_mul h7,← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num
    nlinarith only [hsq,hp_nn s,mN (rNN h7 (1/3:ℝ)) (rNN (nN (P s)) (2/3:ℝ))]
   have hm:(∫ x:R3,‖(P r:R3→ℂ) x‖)^(1/3:ℝ)*‖P r‖^(2/3:ℝ)=p r:=by
    have hsq:((∫ x:R3,‖(P r:R3→ℂ) x‖)^(1/3:ℝ)*‖P r‖^(2/3:ℝ))^2=p r^2:=by
     rw[hpr,mul_pow,← rpow_natCast _ 2,← rpow_mul h8,← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num
    nlinarith only [hsq,hp_nn r,mN (rNN h8 (1/3:ℝ)) (rNN (nN (P r)) (2/3:ℝ))]
   have hy:((4*π*|r-s|)^(-(3/2:ℝ)))^(1/3:ℝ) = (4*π)^(-(1/2:ℝ))*|r-s|^(-(1/2:ℝ)):=by
    rw[← rpow_mul (by positivity),show -(3/2:ℝ)*(1/3:ℝ)=-(1/2:ℝ) by norm_num,mul_rpow (by positivity) hg.le]
   rw[mul_rpow (by positivity) h8,mul_rpow (by positivity) h7,hy,mul_rpow (nN _) (nN _)];rw[← hl,← hm];ring
  have hv:p s*p r≤(p s^2+p r^2)/2:=by nlinarith only [sN (p s-p r)]
  have hw:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ ((4*π)^(-(1/2:ℝ))/2)*(|r-s|^(-(1/2:ℝ))*p s^2+|r-s|^(-(1/2:ℝ))*p r^2):=by
   calc
    _≤(4*π)^(-(1/2:ℝ))*|r-s|^(-(1/2:ℝ))*((p s^2+p r^2)/2):=
      hu.trans (mL hv (by positivity))
    _=_:=by ring
  refine (eRl hw).trans_eq ?_;rw[eRm (by positivity),eRa (by positivity) (by positivity)]
 have hh:∀ (f:ℝ × ℝ→ℝ),Msb f → AEMeasurable (λ z:ℝ × ℝ=>eR (|z.2-z.1|^(-(1/2:ℝ))*f z^2)) ((vl.restrict E).prod (vl.restrict E)):=λ f hf =>
  eOR.measurable.comp_aemeasurable
   ((((continuous_abs.measurable.comp (mSnd.sub mFst)).pow_const _).mul
    (hf.pow_const 2)).aemeasurable)
 have hb:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2) ≤ eR (4*L^(1/2:ℝ))*eR (∫ s in E,p s^2):=by
  have hk:∀ s:ℝ,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2) = eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))):=λ s=>by
   rw[← lCM _ _ eNt];refine lC λ r=>by rw[mul_comm,eRm (by positivity)]
  simp_rw [hk]
  calc
   ∫⁻ s in E,eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ)))
    ≤ ∫⁻ s in E,eR (p s^2)*eR (4*L^(1/2:ℝ)):=
     sLM hEm λ s hs=>mul_le_mul' le_rfl (z4 hL (hEdiam s hs))
   _=eR (4*L^(1/2:ℝ))*∫⁻ s in E,eR (p s^2):=by
     rw[← lCM _ _ eNt]
     refine lC λ s=>mul_comm _ _
   _=eR (4*L^(1/2:ℝ))*eR (∫ s in E,p s^2):=by rw[eFi hp2_int (oF λ _=>sN _)]
 have h5:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p r^2) =
   ∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2):=by
  rw[lSwp (hh (λ z=>p z.2) (hp_m.comp mSnd))];refine lC λ s=>lC λ r=>?_;rw[abs_sub_comm]
 have hi:eR (‖v‖^2) ≤ eR (4*(4*π)^(-(1/2:ℝ))*L^(1/2:ℝ)*∫ s in E,p s^2):=by
  calc
   eR (‖v‖^2)
    ≤ ∫⁻ s in E,∫⁻ r in E,eR ((4*π)^(-(1/2:ℝ))/2) *
      (eR (|r-s|^(-(1/2:ℝ))*p s^2) +
      eR (|r-s|^(-(1/2:ℝ))*p r^2)):=
     h3.trans (lintegral_mono_ae (h9.mono λ s hs=>lintegral_mono_ae hs))
   _=eR ((4*π)^(-(1/2:ℝ))/2) *
      ((∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2)) +
      (∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p r^2))):=by
     have h1:∀ s,∫⁻ r in E,eR ((4*π)^(-(1/2:ℝ))/2) *
       (eR (|r-s|^(-(1/2:ℝ))*p s^2) +
       eR (|r-s|^(-(1/2:ℝ))*p r^2)) =
       eR ((4*π)^(-(1/2:ℝ))/2) *
       ((∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2)) +
       (∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p r^2))):=λ s=>by
      have hm1:Msb (λ r:ℝ=>eR (|r-s|^(-(1/2:ℝ))*p s^2)):=
       eOR.measurable.comp
        (((continuous_abs.measurable.comp (mId.sub mC)).pow_const _).mul mC)
      rw[lCM _ _ eNt,lintegral_add_left' hm1.aemeasurable]
     simp_rw [h1]
     rw[lCM _ _ eNt,
      lintegral_add_left' (Measurable.lintegral_prod_right' (f:=λ z:ℝ × ℝ =>
       eR (|z.2-z.1|^(-(1/2:ℝ))*p z.1^2))
       (eOR.measurable.comp
        (((continuous_abs.measurable.comp (mSnd.sub mFst)).pow_const _).mul
         ((hp_m.comp mFst).pow_const 2)))).aemeasurable]
   _=eR ((4*π)^(-(1/2:ℝ))/2) *
      (2*∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:ℝ))*p s^2)):=by
     rw[h5,two_mul]
   _≤eR ((4*π)^(-(1/2:ℝ))/2) *
      (2*(eR (4*L^(1/2:ℝ))*eR (∫ s in E,p s^2))):=
     mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)
   _=eR (4*(4*π)^(-(1/2:ℝ))*L^(1/2:ℝ)*∫ s in E,p s^2):=by
     have hd:0≤∫ s in E,p s^2:=iN λ _=>sN _
     rw[show (2:ℝ≥0∞)=eR 2 by norm_num,
      ← eRm (by positivity),← eRm (by norm_num),
      ← eRm (by positivity)]
     congr 1;ring
 have hc:‖v‖^2≤4*(4*π)^(-(1/2:ℝ))*L^(1/2:ℝ)*∫ s in E,p s^2:=
  (ENNReal.ofReal_le_ofReal_iff (mN (by positivity) (iN λ _=>sN _))).mp hi
 have hj:=rSqL hc;rw[rSqS (nN v)] at hj;refine hj.trans_eq ?_;have hd:0≤∫ s in E,p s^2:=iN λ _=>sN _
 rw[rSqM (by positivity),rSqM (by positivity),rSqM (by norm_num),
  show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
  Real.sqrt_eq_rpow ((4*π)^(-(1/2:ℝ))),← rpow_mul (by positivity),
  show -(1/2:ℝ)*(1/2:ℝ)=-(1/4:ℝ) by norm_num,
  Real.sqrt_eq_rpow (L^(1/2:ℝ)),← rpow_mul hL.le,
  show (1/2:ℝ)*(1/2:ℝ)=1/4 by norm_num]
lemma zE:
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → (∀ s,Integrable (P s:R3→ℂ) vl) → Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) vl → Integrable (λ t=>‖Q t‖^2) vl → ‖Tj j P Q‖≤C*(2:ℝ)^(3*(j:ℝ)/4) *√(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) *√(∫ t,‖Q t‖^2):=by
 set C43:ℝ:=2*(4*π)^(-(1/4:ℝ));have he:0<C43:=by positivity
 refine ⟨C43,he,λ j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩;let P₀:=hP_int.aestronglyMeasurable.mk P;have hP₀_sm:SMs P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk;let p:ℝ→ℝ:=λ s=>(z2 1 (P₀ s)).toReal^(1/3:ℝ)*‖P₀ s‖^(2/3:ℝ)
 have hm:Msb p:=
  ((wj one_pos hP₀_sm).ennreal_toReal.pow_const _).mul
   (hP₀_sm.norm.measurable.pow_const _)
 have hl:∀ s,0≤p s:=λ s=>mN (rNN ENNReal.toReal_nonneg _) (rNN (nN _) _)
 have h4:∀ᵐ s,p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ):=by
  filter_upwards [hP₀_ae] with s hs;dsimp only [p];rw[← hs]
  have hL1:(z2 1 (P s)).toReal=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
   unfold z2 wh;simp only[div_one,rpow_one,eR1'];rw[← eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
  rw[hL1,mul_pow,← rpow_natCast _ 2,← rpow_mul (iN λ _=>nN _),← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num
 have h9:Integrable (λ s=>p s^2) vl:=
  hP12_L2.congr (h4.mono λ s hs=>hs.symm)
 have hb:(0:ℝ)<(2:ℝ)^j:=by positivity
 have hj:(2:ℝ)^(j+1)-(2:ℝ)^j=(2:ℝ)^j:=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0)];ring
 let a:ℝ→ℝ:=λ t=>√(∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s^2)
 have ho:MsS {z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}:=
  (mLe mC (mFst.sub mSnd)).inter
   (mLt (mFst.sub mSnd) mC)
 have hlen':∀ s:ℝ,(vl (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1)))).toReal=(2:ℝ)^j:=λ s=>by
  rw[Real.volume_Ico,toR (by linarith)];linarith [hj]
 have h5:Integrable (λ z:ℝ × ℝ =>
   ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
    (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   have hsm:Msb (λ z:ℝ × ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) z):=
    ((hm.comp mSnd).pow_const 2).indicator ho
   exact hsm.aestronglyMeasurable)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have heq:(λ t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>p z.2^2) (t,s)) =
     (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mem_setOf_eq,Set.mem_Ico];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h0.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
   rw[heq];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have heq:(λ s:ℝ=>∫ t:ℝ,‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:ℝ)^j*p s^2:=by
    ext s
    have hpt:(λ t:ℝ=>‖({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mem_setOf_eq,Set.mem_Ico];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
     ·rw[if_pos h,if_pos (h0.mp h),rN (sN _)]
     ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h')),nZ]
    rw[hpt,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
   rw[heq];exact h9.const_mul _
 have h8:Integrable (λ t=>a t^2) vl:=by
  refine h5.integral_prod_left.congr (oF λ t=>?_);dsimp only [a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
  ·rw[if_pos h,if_pos (h0.mp h)]
  ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
 have hf:ASM a vl:=by
  have heq:a=λ t=>√(a t^2):=by ext t;exact (rSqS (rSqN _)).symm
  rw[heq];exact Real.continuous_sqrt.comp_aestronglyMeasurable h8.aestronglyMeasurable
 have hg:∫ t,a t^2=(2:ℝ)^j*∫ s,p s^2:=by
  have h1:∫ t,a t^2=∫ z:ℝ × ℝ,({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) z ∂(vl.prod vl):=by
   rw[integral_prod _ h5];congr 1;ext t;dsimp only [a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos (h0.mp h),if_pos h]
   ·rw[if_neg (λ h'=>h (h0.mpr h')),if_neg h]
  rw[h1,integral_prod_symm _ h5]
  have heq:(λ s:ℝ=>∫ t:ℝ,({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:ℝ)^j*p s^2:=by
   ext s
   have hpt:(λ t:ℝ=>({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:ℝ)^j) (s+(2:ℝ)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mem_setOf_eq,Set.mem_Ico];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(s+(2:ℝ)^j≤t∧t<s+(2:ℝ)^(j+1)):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (h0.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
   rw[hpt,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
  rw[heq,iCM]
 have h7:∀ t:ℝ,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤
   C43*(2:ℝ)^((j:ℝ)/4)*(a t*‖Q t‖):=by
  intro t;set E:=Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)
  have hi:IgO (λ s=>q0 (-s) (P s)) E vl:=
   qh hP_int.integrableOn
  have hk:(∫ s in E,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) =
    ⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
   let L:L2R3 →L[ℝ] ℂ:=
    {toLinearMap:=
      {toFun:=λ v=>⟪v,q0 (-t) (Q t)⟫_ℂ
       map_add':=λ v w=>inner_add_left v w _
       map_smul':=λ r v=>by
        simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q0 (-t) (Q t)⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (Q t)⟫_ℂ;rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   exact L.integral_comp_comm hi
  rw[hk]
  have hcs:‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤
    ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
    _=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by rw[(q0 (-t)).norm_map]
  have hh:∀ s∈E,∀ r∈E,|r-s|≤(2:ℝ)^j:=λ s hs r hr =>
   abs_le.mpr ⟨by linarith [hs.1,hs.2,hr.1,hr.2,hj],by linarith [hs.1,hs.2,hr.1,hr.2,hj]⟩
  have h6:=zk mIoc hb hh
   hP_int.integrableOn (λ s _=>hP1 s) hm hl (ae_restrict_of_ae h4) h9.integrableOn
  have hp:((2:ℝ)^j)^(1/4:ℝ)=(2:ℝ)^((j:ℝ)/4):=by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
  rw[hp] at h6
  calc
   ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=hcs
   _≤(C43*(2:ℝ)^((j:ℝ)/4)*a t)*‖Q t‖:=mR h6 (nN _)
   _=C43*(2:ℝ)^((j:ℝ)/4)*(a t*‖Q t‖):=by ring
 have ha:Integrable (λ t=>a t*‖Q t‖) vl:=by
  refine ((h8.add hQ2_L2).const_mul (1/2:ℝ)).mono' (hf.mul hQ_int.aestronglyMeasurable.norm) (oF λ t=>?_);dsimp only [Pi.add_apply];rw[rN (mN (rSqN _) (nN _))];nlinarith [sN (a t-‖Q t‖)]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) vl:=by
  have hc:ASM (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=
   (AEStronglyMeasurable.inner
    (q1 hP_int.aestronglyMeasurable).comp_snd
    (q1 hQ_int.aestronglyMeasurable).comp_fst).indicator ho
  have hsm:ASM (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) vl:=by
   refine hc.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos h,if_pos (h0.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
  exact (ha.const_mul _).mono' hsm.norm (oF λ t=>by
   rw[rN (nN _)];exact h7 t)
 have hn:=z5 hf hQ_int.aestronglyMeasurable.norm (λ _=>rSqN _) (λ _=>nN _) h8 hQ2_L2
 have hd:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ):=
  iCA h4
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _≤∫ t,C43*(2:ℝ)^((j:ℝ)/4)*(a t*‖Q t‖):=
    iMo h3 (ha.const_mul _) h7
  _=C43*(2:ℝ)^((j:ℝ)/4)*∫ t,a t*‖Q t‖:=iCM _ _
  _≤C43*(2:ℝ)^((j:ℝ)/4)*(√(∫ t,a t^2)*√(∫ t,‖Q t‖^2)):=
    mL hn (by positivity)
  _=C43*(2:ℝ)^(3*(j:ℝ)/4) *
     √(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) *
     √(∫ t,‖Q t‖^2):=by
    rw[hg,rSqM hb.le,hd]
    have hq:√((2:ℝ)^j)=(2:ℝ)^((j:ℝ)/2):=by rw[Real.sqrt_eq_rpow,← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
    rw[hq]
    have ht:(2:ℝ)^((j:ℝ)/4)*(2:ℝ)^((j:ℝ)/2)=(2:ℝ)^(3*(j:ℝ)/4):=by rw[← rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
    calc
     C43*(2:ℝ)^((j:ℝ)/4) *
       ((2:ℝ)^((j:ℝ)/2) *
        √(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) *
        √(∫ t,‖Q t‖^2))
      = C43*((2:ℝ)^((j:ℝ)/4)*(2:ℝ)^((j:ℝ)/2)) *
        √(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) *
        √(∫ t,‖Q t‖^2):=by ring
     _=_:=by rw[ht]
lemma vr:
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → Integrable (λ s=>‖P s‖^2) vl → (∀ t,Integrable (Q t:R3→ℂ) vl) → Integrable (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)) vl → ‖Tj j P Q‖≤C*(2:ℝ)^(3*(j:ℝ)/4) *√(∫ s,‖P s‖^2) *√(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)):=by
 obtain ⟨C,hC,hbd⟩:=zE;refine ⟨C,hC,λ j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩;let P':ℝ → L2R3:=λ s=>wF (Q (-s));let Q':ℝ → L2R3:=λ t=>wF (P (-t));have h1:Integrable P' vl:=wF.integrable_comp hQ_int.comp_neg;have h0:Integrable Q' vl:=wF.integrable_comp hP_int.comp_neg
 have he:∀ s,Integrable (P' s:R3→ℂ) vl:=λ s =>
  ((hQ1 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hQ1 (-s)).aestronglyMeasurable)
   (oF λ x=>by simp)).congr (wp (Q (-s))).symm
 have h2:∀ s,∫ x:R3,‖(P' s:R3→ℂ) x‖=∫ x:R3,‖(Q (-s):R3→ℂ) x‖:=λ s =>
  iCA ((wp (Q (-s))).mono λ x hx=>by dsimp only;rw[hx,nCj])
 have hb:Integrable (λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) vl:=by
  have heq:(λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) = λ s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2/3:ℝ)*‖Q (-s)‖^(4/3:ℝ):=by
   ext s;rw[h2 s,zo]
  rw[heq];exact hQ12_L2.comp_neg
 have hd:Integrable (λ t=>‖Q' t‖^2) vl:=by
  have heq:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zo]
  rw[heq];exact hP2_L2.comp_neg
 have h7:Tj j P Q=Tj j P' Q':=by
  set D:Set (ℝ × ℝ):={z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
  have hc:MsS D:=
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have h3:Integrable (λ z:ℝ × ℝ =>
    D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 hP_int.aestronglyMeasurable).comp_snd (q1 hQ_int.aestronglyMeasurable).comp_fst).indicator hc;refine (hQ_int.norm.mul_prod hP_int.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _≤‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have h9:Tj j P Q=∫ z:ℝ × ℝ,D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl):=by
   rw[integral_prod _ h3];dsimp only [Tj];refine iCA (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc]
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw[if_neg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  let e:ℝ × ℝ ≃ᵐ ℝ × ℝ:=
   (MeasurableEquiv.prodComm).trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ))
  have ha:MeasurePreserving e (vl.prod vl) (vl.prod vl):=
   Measure.measurePreserving_swap.trans
    ((Measure.measurePreserving_neg vl).prod (Measure.measurePreserving_neg vl))
  rw[h9,← ha.integral_comp e.measurableEmbedding]
  have h5:Integrable (λ z:ℝ × ℝ =>
    D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 h1.aestronglyMeasurable).comp_snd (q1 h0.aestronglyMeasurable).comp_fst).indicator hc;refine (h0.norm.mul_prod h1.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _≤‖q0 (-z.2) (P' z.2)‖*‖q0 (-z.1) (Q' z.1)‖:=nILN _ _
     _=‖Q' z.1‖*‖P' z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have h8:Tj j P' Q'=∫ z:ℝ × ℝ,D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z ∂(vl.prod vl):=by
   rw[integral_prod _ h5];dsimp only [Tj];refine iCA (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc]
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw[if_neg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  rw[h8];refine iCA (oF λ z=>?_);dsimp only;have h6:e z=(-z.2,-z.1):=rfl;rw[h6];have h4:((-z.2,-z.1)∈D)↔(z∈D):=by simp only[D,mem_setOf_eq,sub_neg_eq_add,show -z.2+z.1=z.1-z.2 by ring]
  by_cases hz:z∈D
  ·rw[iM (h4.mpr hz),iM hz]
   dsimp only [P',Q'];rw[neg_neg,neg_neg,← zF z.2,← zF z.1,vG]
  ·rw[iNM (λ h=>hz (h4.mp h)),iNM hz]
 rw[h7];have h:=hbd j P' Q' h1 h0 he hb hd
 have hI1:∫ s,(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ) =
   ∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ):=by
  have heq:(λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) = λ s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2/3:ℝ)*‖Q (-s)‖^(4/3:ℝ):=by
   ext s;rw[h2 s,zo]
  rw[heq];exact integral_neg_eq_self (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)) vl
 have hI2:∫ t,‖Q' t‖^2=∫ s,‖P s‖^2:=by
  have heq:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zo]
  rw[heq];exact integral_neg_eq_self (λ s=>‖P s‖^2) vl
 rw[hI1,hI2] at h;linarith only [h]
lemma vp (S:Finset ℤ) (k m:ℤ):
  ∑ j∈S,min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
   ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) ≤
  7*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by
 set X:ℝ:=((k:ℝ)+(m:ℝ))/5;set Y:ℝ:=min (k:ℝ) (m:ℝ)/5
 have hXY:X-2*Y=|(k:ℝ)-(m:ℝ)|/5:=by
  dsimp only [X,Y];rcases le_total (k:ℝ) (m:ℝ) with hkm | hmk
  ·rw[min_eq_left hkm,abs_of_nonpos (by linarith)];ring
  ·rw[min_eq_right hmk,abs_of_nonneg (by linarith)];ring
 set h0:ℝ:=-(8/5:ℝ)*X-(4/5:ℝ)*Y;set m0:ℤ:=Int.floor h0;have hk:(m0:ℝ)≤h0:=Int.floor_le h0;have hl:h0<(m0:ℝ)+1:=Int.lt_floor_add_one h0;have hf:-h0/2-X=-|(k:ℝ)-(m:ℝ)|/25:=by dsimp only [h0];linarith [hXY]
 have he:3*h0/4+(X+Y)=-|(k:ℝ)-(m:ℝ)|/25:=by dsimp only [h0];linarith [hXY]
 have h8:∀ (r:ℝ),0≤r → r<1→∀ (T:Finset ℕ),∑ n∈T,r^n≤(1-r)⁻¹:=by
  intro r hr0 hr1 T
  obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=by
   refine ⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr ?_⟩;exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
  calc
   ∑ n∈T,r^n≤∑ n∈Finset.range N,r^n:=
     fSLS hN (λ _ _ _=>pNN hr0 _)
   _=(1-r^N)/(1-r):=by rw[geom_sum_eq hr1.ne,← neg_div_neg_eq];ring
   _≤1/(1-r):=dLD (by linarith [pNN hr0 N]) (by linarith)
   _=(1-r)⁻¹:=one_div _
 set h5:=S.filter (λ j=>m0<j);set h3:=S.filter (λ j=>j ≤ m0)
 have ha:∑ j∈S,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y))) = (∑ j∈h5,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))) +(∑ j∈h3,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))):=by
  have hi:Disjoint h5 h3:=
   Finset.disjoint_filter.mpr λ j _ h1 h2=>not_lt_of_ge h2 h1
  have h9:h5 ∪ h3=S:=by
   ext j;simp only[h5,h3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   ·intro h;rcases lt_or_ge m0 j with hlt | hge
    ·exact Or.inl ⟨h,hlt⟩
    ·exact Or.inr ⟨h,hge⟩
  rw[← Finset.sum_union hi,h9]
 have hc:(2:ℝ)^(-(1/2:ℝ))<1:=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hb:(2:ℝ)^(-(3/4:ℝ))<1:=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hh:(1-(2:ℝ)^(-(1/2:ℝ)))⁻¹≤4:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have hsq:((2:ℝ)^(-(1/2:ℝ)))^2=1/2:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];norm_num
  have hm:(2:ℝ)^(-(1/2:ℝ))≤3/4:=by nlinarith [sN ((2:ℝ)^(-(1/2:ℝ))-3/4),rNN (by norm_num:(0:ℝ)≤2) (-(1/2:ℝ))]
  linarith
 have hg:(1-(2:ℝ)^(-(3/4:ℝ)))⁻¹≤3:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have h4:((2:ℝ)^(-(3/4:ℝ)))^4=1/8:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];norm_num
  have ho:(2:ℝ)^(-(3/4:ℝ))≤2/3:=by
   have hpos:0≤(2:ℝ)^(-(3/4:ℝ)):=by positivity
   by_contra hgt;push_neg at hgt
   have h7:(2/3:ℝ)^4<((2:ℝ)^(-(3/4:ℝ)))^4:=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   rw[h4] at h7;norm_num at h7
  linarith
 have hhi:∑ j∈h5,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y))) ≤
   4*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by
  let φ:ℤ→ℕ:=λ j=>(j-(m0+1)).toNat
  have hd:Set.InjOn φ (h5:Set ℤ):=by
   intro j1 hj1 j2 hj2 heq;have h1:m0+1≤j1:=iA1 (Finset.mem_filter.mp hj1).2;have h2:m0+1≤j2:=iA1 (Finset.mem_filter.mp hj2).2;dsimp only [φ] at heq;have h1':((j1-(m0+1)).toNat:ℤ)=j1-(m0+1):=iTN (by omega);have h2':((j2-(m0+1)).toNat:ℤ)=j2-(m0+1):=iTN (by omega);omega
  calc
   ∑ j∈h5,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))
    ≤ ∑ j∈h5,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*((2:ℝ)^(-(1/2:ℝ)))^(φ j):=by
     refine fSL λ j hj=>(min_le_left _ _).trans ?_
     have hq:m0+1≤j:=iA1 (Finset.mem_filter.mp hj).2
     have hφ_cast:(φ j:ℝ)=(j:ℝ)-((m0:ℝ)+1):=by
      dsimp only [φ]
      have h1:((j-(m0+1)).toNat:ℤ)=j-(m0+1):=iTN (by omega)
      have h2:((j-(m0+1)).toNat:ℝ)=((j-(m0+1):ℤ):ℝ):=by exact_mod_cast h1
      rw[h2];push_cast;ring
     rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_add (by norm_num:(0:ℝ)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) ?_
     rw[hφ_cast,← hf];linarith
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ j∈h5,((2:ℝ)^(-(1/2:ℝ)))^(φ j):=by rw[fMS]
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ n∈h5.image φ,((2:ℝ)^(-(1/2:ℝ)))^n:=by rw[Finset.sum_image hd]
   _≤(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(1-(2:ℝ)^(-(1/2:ℝ)))⁻¹:=
     mL (h8 _ (by positivity) hc _) (by positivity)
   _≤4*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by rw[mul_comm 4];exact mL hh (by positivity)
 have hlo:∑ j∈h3,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y))) ≤
   3*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by
  let ψ:ℤ→ℕ:=λ j=>(m0-j).toNat
  have hd:Set.InjOn ψ (h3:Set ℤ):=by
   intro j1 hj1 j2 hj2 heq;have h1:j1 ≤ m0:=(Finset.mem_filter.mp hj1).2;have h2:j2 ≤ m0:=(Finset.mem_filter.mp hj2).2;dsimp only [ψ] at heq;have h1':((m0-j1).toNat:ℤ)=m0-j1:=iTN (by omega);have h2':((m0-j2).toNat:ℤ)=m0-j2:=iTN (by omega);omega
  calc
   ∑ j∈h3,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))
    ≤ ∑ j∈h3,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*((2:ℝ)^(-(3/4:ℝ)))^(ψ j):=by
     refine fSL λ j hj=>(min_le_right _ _).trans ?_
     have hp:j ≤ m0:=(Finset.mem_filter.mp hj).2
     have hψ_cast:(ψ j:ℝ)=(m0:ℝ)-(j:ℝ):=by
      dsimp only [ψ]
      have h1:((m0-j).toNat:ℤ)=m0-j:=iTN (by omega)
      have h2:((m0-j).toNat:ℝ)=((m0-j:ℤ):ℝ):=by exact_mod_cast h1
      rw[h2];push_cast;ring
     rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_add (by norm_num:(0:ℝ)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) ?_
     rw[hψ_cast,← he];linarith
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ j∈h3,((2:ℝ)^(-(3/4:ℝ)))^(ψ j):=by rw[fMS]
   _=(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*∑ n∈h3.image ψ,((2:ℝ)^(-(3/4:ℝ)))^n:=by rw[Finset.sum_image hd]
   _≤(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(1-(2:ℝ)^(-(3/4:ℝ)))⁻¹:=
     mL (h8 _ (by positivity) hb _) (by positivity)
   _≤3*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25):=by rw[mul_comm 3];exact mL hg (by positivity)
 have h6:((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5=X+Y:=by dsimp only [X,Y];ring
 rw[h6];change ∑ j∈S,min ((2:ℝ)^(-(j:ℝ)/2-X)) ((2:ℝ)^(3*(j:ℝ)/4+(X+Y)))≤_;rw[ha];linarith
lemma vB (K₀:ℕ) {A B:ℤ→ℝ} (hA:∀ k,0≤A k) (hB:∀ m,0≤B m):
  ∑ k∈fIcc (-(K₀:ℤ)) K₀,∑ m∈fIcc (-(K₀:ℤ)) K₀,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(A k*B m) ≤
  80*√(∑ k∈fIcc (-(K₀:ℤ)) K₀,A k^2) *√(∑ m∈fIcc (-(K₀:ℤ)) K₀,B m^2):=by
 set S:=fIcc (-(K₀:ℤ)) K₀;set r:ℝ:=(2:ℝ)^(-(1/25:ℝ));have hr0:0≤r:=by positivity
 have hc:r<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have hi:(1-r)⁻¹≤39:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)]
  have hj:r≤38/39:=by
   by_contra hgt;push_neg at hgt
   have h25:(38/39:ℝ)^25<r^25:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num);have hg:r^25=1/2:=by dsimp only [r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];norm_num
   rw[hg] at h25;norm_num at h25
  linarith
 have hb:∀ k:ℤ,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)≤80:=by
  intro k
  have h4:∀ (T:Finset ℕ),∑ n∈T,r^n≤(1-r)⁻¹:=by
   intro T
   obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=
    ⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
   calc
    ∑ n∈T,r^n≤∑ n∈Finset.range N,r^n:=
      fSLS hN (λ _ _ _=>pNN hr0 _)
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq hc.ne,← neg_div_neg_eq];ring
    _≤1/(1-r):=dLD (by linarith [pNN hr0 N]) (by linarith)
    _=(1-r)⁻¹:=one_div _
  set S1:=S.filter (λ m=>k ≤ m);set S2:=S.filter (λ m=>m<k)
  have h6:∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25) = (∑ m∈S1,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)) +(∑ m∈S2,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)):=by
   have hd:Disjoint S1 S2:=Finset.disjoint_filter.mpr λ m _ h1 h2=>not_lt_of_ge h1 h2
   have h5:S1 ∪ S2=S:=by
    ext m;simp only[S1,S2,Finset.mem_union,Finset.mem_filter];constructor
    ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    ·intro h;rcases le_or_gt k m with hle | hlt
     ·exact Or.inl ⟨h,hle⟩
     ·exact Or.inr ⟨h,hlt⟩
   rw[← Finset.sum_union hd,h5]
  have h1:∑ m∈S1,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)≤(1-r)⁻¹:=by
   let φ:ℤ→ℕ:=λ m=>(m-k).toNat
   have h7:Set.InjOn φ (S1:Set ℤ):=by
    intro m1 hm1 m2 hm2 heq;have h1':=(Finset.mem_filter.mp hm1).2;have h2':=(Finset.mem_filter.mp hm2).2;dsimp only [φ] at heq;have a1:((m1-k).toNat:ℤ)=m1-k:=iTN (by omega);have a2:((m2-k).toNat:ℤ)=m2-k:=iTN (by omega);omega
   have heq:∑ m∈S1,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)=∑ m∈S1,r^(φ m):=by
    refine fSC rfl λ m hm=>?_;have hkm:k ≤ m:=(Finset.mem_filter.mp hm).2
    have hφ:(φ m:ℝ)=(m:ℝ)-(k:ℝ):=by
     dsimp only [φ];have a1:((m-k).toNat:ℤ)=m-k:=iTN (by omega);have a2:((m-k).toNat:ℝ)=((m-k:ℤ):ℝ):=by exact_mod_cast a1
     rw[a2];push_cast;ring
    have h8:|(k:ℝ)-(m:ℝ)|=(m:ℝ)-(k:ℝ):=by rw[abs_of_nonpos (by exact_mod_cast (show k-m≤0 by omega))];ring
    dsimp only [r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2),hφ,h8];congr 1;ring
   rw[heq,← Finset.sum_image h7];exact h4 _
  have h2:∑ m∈S2,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)≤(1-r)⁻¹:=by
   let ψ:ℤ→ℕ:=λ m=>(k-m).toNat
   have h7:Set.InjOn ψ (S2:Set ℤ):=by
    intro m1 hm1 m2 hm2 heq;have h1':=(Finset.mem_filter.mp hm1).2;have h2':=(Finset.mem_filter.mp hm2).2;dsimp only [ψ] at heq;have a1:((k-m1).toNat:ℤ)=k-m1:=iTN (by omega);have a2:((k-m2).toNat:ℤ)=k-m2:=iTN (by omega);omega
   have heq:∑ m∈S2,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)=∑ m∈S2,r^(ψ m):=by
    refine fSC rfl λ m hm=>?_;have hmk:m<k:=(Finset.mem_filter.mp hm).2
    have hψ:(ψ m:ℝ)=(k:ℝ)-(m:ℝ):=by
     dsimp only [ψ];have a1:((k-m).toNat:ℤ)=k-m:=iTN (by omega);have a2:((k-m).toNat:ℝ)=((k-m:ℤ):ℝ):=by exact_mod_cast a1
     rw[a2];push_cast;ring
    have h8:|(k:ℝ)-(m:ℝ)|=(k:ℝ)-(m:ℝ):=
     abs_of_nonneg (by exact_mod_cast (show 0≤k-m by omega))
    dsimp only [r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2),hψ,h8];congr 1;ring
   rw[heq,← Finset.sum_image h7];exact h4 _
  rw[h6];linarith
 have hh:∀ lam > (0:ℝ),∑ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(A k*B m) ≤
    80*((lam/2)*(∑ k∈S,A k^2)+(1/(2*lam))*(∑ m∈S,B m^2)):=by
  intro lam hlam_pos
  calc
   ∑ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(A k*B m)
    ≤ ∑ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25) *
      ((lam/2)*A k^2+(1/(2*lam))*B m^2):=by
     refine fSL λ k _=>fSL λ m _ =>
      mL ?_ (by positivity)
     have hsq:0≤(lam*A k-B m)^2/(2*lam):=div_nonneg (sN _) (by positivity)
     have hexp:(lam/2)*A k^2+(1/(2*lam))*B m^2-A k*B m =
       (lam*A k-B m)^2/(2*lam):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(lam/2)*(∑ k∈S,A k^2*∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)) +
     (1/(2*lam))*(∑ m∈S,B m^2*∑ k∈S,(2:ℝ)^(-|(m:ℝ)-(k:ℝ)|/25)):=by
     have h1:∀ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25) *
       ((lam/2)*A k^2+(1/(2*lam))*B m^2) =
       (lam/2)*(A k^2*∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)) +
       (1/(2*lam))*∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*B m^2:=λ k _=>by
      simp_rw [mul_add,fSA]
      have:∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(lam/2*A k^2) =
        lam/2*(A k^2*∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)):=by
       rw[← Finset.sum_mul];ring
      have h2':∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(1/(2*lam)*B m^2) =
        1/(2*lam)*∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*B m^2:=by
       rw[fMS];refine fSC rfl λ m _=>by ring
      rw[this,h2']
     rw[fSC rfl h1,fSA,← fMS,← fMS]
     congr 2
     rw[Finset.sum_comm]
     refine fSC rfl λ m _=>?_
     rw[fMS]
     refine fSC rfl λ k _=>?_
     rw[abs_sub_comm];ring
   _≤(lam/2)*(∑ k∈S,A k^2*80)+(1/(2*lam))*(∑ m∈S,B m^2*80):=by
     refine add_le_add
      (mL (fSL λ k _=>mL (hb k) (sN _)) (by positivity))
      (mL (fSL λ m _=>mL (hb m) (sN _)) (by positivity))
   _=80*((lam/2)*(∑ k∈S,A k^2)+(1/(2*lam))*(∑ m∈S,B m^2)):=by rw[← Finset.sum_mul,← Finset.sum_mul];ring
 set SA:=∑ k∈S,A k^2;set SB:=∑ m∈S,B m^2;have hSA:0≤SA:=fSN λ _ _=>sN _;have hSB:0≤SB:=fSN λ _ _=>sN _
 by_cases hSA0:SA=0
 ·have hA0:∀ k∈S,A k=0:=λ k hk =>
   sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSA0 k hk)
  rw[hSA0,Real.sqrt_zero,mul_zero,zero_mul]
  have:∑ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(A k*B m)=0:=
   fSZ λ k hk=>fSZ λ m _=>by rw[hA0 k hk,zero_mul,mul_zero]
  linarith
 ·by_cases hSB0:SB=0
  ·have hB0:∀ m∈S,B m=0:=λ m hm =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSB0 m hm)
   rw[hSB0,Real.sqrt_zero,mul_zero]
   have:∑ k∈S,∑ m∈S,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(A k*B m)=0:=
    fSZ λ k _=>fSZ λ m hm=>by rw[hB0 m hm,mul_zero,mul_zero]
   linarith
  ·have h3:0<SA:=lt_of_le_of_ne hSA (Ne.symm hSA0)
   have h0:0<SB:=lt_of_le_of_ne hSB (Ne.symm hSB0);set lam:=√SB/√SA;refine (hh lam (div_pos (Real.sqrt_pos.mpr h0) (Real.sqrt_pos.mpr h3))).trans_eq ?_;have hf:=Real.mul_self_sqrt hSA;have he:=Real.mul_self_sqrt hSB;have ha:√SA≠0:=(Real.sqrt_pos.mpr h3).ne';have h9:√SB≠0:=(Real.sqrt_pos.mpr h0).ne'
   dsimp only [lam];field_simp [ha,h9];nlinarith [hf,he]
def q5 (F:ℝ→R3→ℂ) (k:ℤ) (s:ℝ) (x:R3):ℂ:=
 let c:=(∫ y:R3,‖F s y‖^(6/5:ℝ))^(5/6:ℝ)
 if 0<c∧(2:ℝ)^k*c≤‖F s x‖∧‖F s x‖<(2:ℝ)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma wz:
  ∃ C_KT > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F G:ℝ→R3→ℂ),Msb (uncurry F)→Msb (uncurry G) → (∀ s∉Icc a b,F s=0)→(∀ t∉Icc a b,G t=0) → (∀ s,MemLp (F s) 2 vl)→(∀ t,MemLp (G t) 2 vl) → Integrable (λ s=>‖q6 (F s)‖) vl→Integrable (λ t=>‖q6 (G t)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → (∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl) →
   Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   Integrable (λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   ‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_ℂ‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
 obtain ⟨C32,hC32_pos,hTj_32_2⟩:=zE;obtain ⟨C23,hC23_pos,hTj_2_32⟩:=vr;set C0:ℝ:=max ((4*π)^(-(3/2:ℝ))) (max C32 C23);have vz:0<C0:=lt_of_lt_of_le (by positivity) (lML _ _);set C_KT:ℝ:=4*C0*7*80;have pz:0<C_KT:=by positivity
 refine ⟨C_KT,pz,λ a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩;let cF:ℝ→ℝ:=λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/6:ℝ);let cG:ℝ→ℝ:=λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/6:ℝ)
 have xc:Msb cF:=by
  have h1:Msb (λ s=>∫ x:R3,‖F s x‖^(6/5:ℝ)):=
   ((cN.measurable.comp hFm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5/6:ℝ)
 have xb:Msb cG:=by
  have h1:Msb (λ t=>∫ x:R3,‖G t x‖^(6/5:ℝ)):=
   ((cN.measurable.comp hGm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5/6:ℝ)
 have he:∀ (H:ℝ→R3→ℂ),Msb (uncurry H) → (∀ s∉Icc a b,H s=0) → (∀ s,MemLp (H s) 2 vl) → (∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   let cH:ℝ→ℝ:=λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ)
   let α:ℤ→ℝ→ℝ:=λ k s =>
    if 0<cH s then (2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(vl {x:R3 | (2:ℝ)^k*cH s≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH s}).toReal else 0
   ∀ k:ℤ,Msb (uncurry (q5 H k)) ∧(∀ s,MemLp (q5 H k s) 2 vl) ∧Integrable (λ s=>q6 (q5 H k s)) vl ∧Msb (α k) ∧(∀ s,0≤α k s∧α k s≤1) ∧Integrable (λ s=>cH s^2*α k s) vl ∧(∀ s,Integrable (q5 H k s) vl) ∧(∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^(3/2:ℝ)) vl) ∧Integrable (λ s=>(∫ x:R3,‖q5 H k s x‖)^2) vl ∧Integrable (λ s=>(∫ x:R3,‖q5 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl ∧
    Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl ∧
    (∫ s,(∫ x:R3,‖q5 H k s x‖)^2)≤4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,(∫ x:R3,‖q5 H k s x‖^(3/2:ℝ))^(4/3:ℝ))≤4*((2:ℝ)^((k:ℝ)/5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,‖q6 (q5 H k s)‖^2)≤4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
  intro H hHm hHsupp hH2 hH65 hH65_L2 cH α k
  have pi:Msb cH:=
   (((cN.measurable.comp hHm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable).pow_const (5/6:ℝ)
  have v3:∀ s,0≤cH s:=λ s=>rNN (iN λ _=>rNN (nN _) _) _
  have v2:∀ s,cH s^2=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ):=λ s=>by
   dsimp only [cH];rw[← rpow_natCast,← rpow_mul (iN λ _=>rNN (nN _) _)];congr 1;norm_num
  have v4:∀ s,cH s^(6/5:ℝ)=∫ x:R3,‖H s x‖^(6/5:ℝ):=λ s=>by
   dsimp only [cH];rw[← rpow_mul (iN λ _=>rNN (nN _) _)];norm_num
  let pf:Set (ℝ × R3):={p | 0<cH p.1∧(2:ℝ)^k*cH p.1≤‖H p.1 p.2‖∧‖H p.1 p.2‖<(2:ℝ)^(k+1)*cH p.1}
  have pk:MsS pf:=
   (mLt mC (pi.comp mFst)).inter
    ((mLe (mC.mul (pi.comp mFst)) (cN.measurable.comp hHm)).inter
     (mLt (cN.measurable.comp hHm) (mC.mul (pi.comp mFst))))
  have hd:Msb (uncurry (q5 H k)):=by
   have heq:uncurry (q5 H k)=pf.indicator (uncurry H):=by ext ⟨s,x⟩;simp[q5,pf,cH,indicator]
   rw[heq];exact hHm.indicator pk
  have uv:∀ s x,‖q5 H k s x‖≤‖H s x‖:=λ s x=>by
   dsimp only [q5];split_ifs
   ·exact le_rfl
   ·rw[nZ];exact nN _
  have pq:∀ s,MemLp (q5 H k s) 2 vl:=λ s =>
   (hH2 s).mono (hd.comp (mC.prodMk mId)).aestronglyMeasurable
    (oF λ x=>uv s x)
  let Ek:ℝ→Set R3:=λ s=>{x:R3 | (2:ℝ)^k*cH s≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH s}
  have hi:∀ s,MsS (Ek s):=λ s =>
   (mLe mC (cN.measurable.comp (hHm.comp (mC.prodMk mId)))).inter
    (mLt (cN.measurable.comp (hHm.comp (mC.prodMk mId))) mC)
  have pg:∀ s,0<cH s→vl (Ek s)≤eR ((2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)):=λ s hcs=>by
   have h7:eR (((2:ℝ)^k*cH s)^(6/5:ℝ))*vl (Ek s) ≤
     ∫⁻ x,eR (‖H s x‖^(6/5:ℝ)):=by
    calc
     eR (((2:ℝ)^k*cH s)^(6/5:ℝ))*vl (Ek s)
      = ∫⁻ x in Ek s,eR (((2:ℝ)^k*cH s)^(6/5:ℝ)):=by rw[setLIntegral_const]
     _≤∫⁻ x in Ek s,eR (‖H s x‖^(6/5:ℝ)):=by
       refine sLM (hi s) λ x hx=>eRl ?_
       exact rLP (by positivity) hx.1 (by norm_num)
     _≤∫⁻ x,eR (‖H s x‖^(6/5:ℝ)):=setLIntegral_le_lintegral _ _
   have uc:∫⁻ x,eR (‖H s x‖^(6/5:ℝ))=eR (cH s^(6/5:ℝ)):=by
    rw[← eFi (hH65 s) (oF λ _=>rNN (nN _) _),v4 s]
   rw[uc,mul_rpow (by positivity) hcs.le,eRm (by positivity)] at h7
   have v1:eR (cH s^(6/5:ℝ))≠0:=
    (eRpos.mpr (rpow_pos_of_pos hcs _)).ne'
   have v0:eR (cH s^(6/5:ℝ))≠⊤:=eNt;have u0:(0:ℝ)<((2:ℝ)^k)^(6/5:ℝ):=by positivity
   have vb:eR (((2:ℝ)^k)^(6/5:ℝ))≠0:=(eRpos.mpr u0).ne'
   have hmul:eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)≤1:=by
    have h1:eR (cH s^(6/5:ℝ))*(eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)) ≤ eR (cH s^(6/5:ℝ))*1:=by
     rw[mul_one,← mul_assoc,mul_comm (eR (cH s^(6/5:ℝ)))];exact h7
    exact (ENNReal.mul_le_mul_iff_right v1 v0).mp h1
   calc
    vl (Ek s)
     = (eR (((2:ℝ)^k)^(6/5:ℝ)))⁻¹ *
       (eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)):=by
      rw[← mul_assoc,ENNReal.inv_mul_cancel vb eNt,one_mul]
    _≤(eR (((2:ℝ)^k)^(6/5:ℝ)))⁻¹*1:=by gcongr
    _=eR ((2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)):=by
      rw[mul_one,← ENNReal.ofReal_inv_of_pos u0]
      congr 1
      rw[← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_neg (by norm_num:(0:ℝ)≤2)]
      congr 1;ring
  have hα_m':Msb (α k):=by
   have heq:α k=λ s=>(2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(∫⁻ x:R3,pf.indicator (λ _=>(1:ℝ≥0∞)) (s,x)).toReal:=by
    ext s;dsimp only [α]
    by_cases hcs:0<cH s
    ·rw[if_pos hcs];congr 2
     rw[← lintegral_indicator_one (hi s)];refine lC λ x=>?_;simp[indicator,Ek,pf,hcs]
    ·rw[if_neg hcs]
     have h0:∀ x,pf.indicator (λ _=>(1:ℝ≥0∞)) (s,x)=0:=λ x=>by
      simp[indicator,pf,hcs]
     simp[h0]
   rw[heq];exact mC.mul (Measurable.lintegral_prod_right' (mC.indicator pk)).ennreal_toReal
  have hα_bd:∀ s,0≤α k s∧α k s≤1:=λ s=>by
   dsimp only [α]
   by_cases hcs:0<cH s
   ·rw[if_pos hcs]
    refine ⟨by positivity,?_⟩;have hv:=ENNReal.toReal_mono eNt (pg s hcs);rw[toR (by positivity)] at hv
    calc
     (2:ℝ)^((6:ℝ)*(k:ℝ)/5)*(vl (Ek s)).toReal
      ≤ (2:ℝ)^((6:ℝ)*(k:ℝ)/5)*(2:ℝ)^(-(6:ℝ)*(k:ℝ)/5):=
       mL hv (by positivity)
     _=1:=by rw[← rpow_add (by norm_num:(0:ℝ)<2),show (6:ℝ)*(k:ℝ)/5+-(6:ℝ)*(k:ℝ)/5=0 by ring,rpow_zero]
   ·rw[if_neg hcs];exact ⟨le_rfl,zero_le_one⟩
  have hα_int:Integrable (λ s=>cH s^2*α k s) vl:=by
   have ud:Integrable (λ s=>cH s^2) vl:=
    hH65_L2.congr (oF λ s=>(v2 s).symm)
   refine ud.mono' ((pi.pow_const 2).mul hα_m').aestronglyMeasurable (oF λ s=>?_);rw[rN (mN (sN _) (hα_bd s).1)];exact mL1 (sN _) (hα_bd s).2
  have h5:∀ (p:ℝ),1≤p→p≤2→∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^p) vl ∧(∫ x:R3,‖q5 H k s x‖^p)^(2/p) ≤
     4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*(cH s^2*α k s):=by
   intro p hp1 hp2 s;have hp0:0<p:=by linarith
   by_cases hcs:0<cH s
   ·have ho:vl (Ek s)≠⊤:=(lt_of_le_of_lt (pg s hcs) ENNReal.ofReal_lt_top).ne
    have p4:Integrable (λ x:R3=>(Ek s).indicator (λ _=>((2:ℝ)^(k+1)*cH s)^p) x) vl:=
     (iiIff (hi s)).mpr (iOC (hs:=ho))
    have u8:Msb (q5 H k s):=hd.comp (mC.prodMk mId)
    have pp:∀ x,‖q5 H k s x‖^p≤(Ek s).indicator (λ _=>((2:ℝ)^(k+1)*cH s)^p) x:=λ x=>by
     by_cases hx:x∈Ek s
     ·rw[iM hx]
      have heq:q5 H k s x=H s x:=by dsimp only [q5];rw[if_pos ⟨hcs,hx.1,hx.2⟩]
      rw[heq];exact rLP (nN _) hx.2.le hp0.le
     ·rw[iNM hx]
      have heq:q5 H k s x=0:=by dsimp only [q5];rw[if_neg (λ h=>hx ⟨h.2.1,h.2.2⟩)]
      rw[heq,nZ,rZR hp0.ne']
    have pr:Integrable (λ x:R3=>‖q5 H k s x‖^p) vl:=
     p4.mono' ((cN.measurable.comp u8).pow_const p).aestronglyMeasurable
      (oF λ x=>by rw[rN (rNN (nN _) _)];exact pp x)
    refine ⟨pr,?_⟩
    have p0:∫ x:R3,‖q5 H k s x‖^p≤((2:ℝ)^(k+1)*cH s)^p*(vl (Ek s)).toReal:=by
     calc
      ∫ x:R3,‖q5 H k s x‖^p
       ≤ ∫ x:R3,(Ek s).indicator (λ _=>((2:ℝ)^(k+1)*cH s)^p) x:=
        iMo pr p4 pp
      _=((2:ℝ)^(k+1)*cH s)^p*(vl (Ek s)).toReal:=by rw[iInd (hi s),sIC,sEM,Measure.real,mul_comm]
    have u1:(vl (Ek s)).toReal=(2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)*α k s:=by
     dsimp only [α];rw[if_pos hcs,← mul_assoc,← rpow_add (by norm_num:(0:ℝ)<2),
      show -(6:ℝ)*(k:ℝ)/5+(6:ℝ)*(k:ℝ)/5=0 by ring,rpow_zero,one_mul]
    rw[u1] at p0
    have up:((2:ℝ)^(k+1)*cH s)^p*((2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)*α k s) = (2:ℝ)^p*(2:ℝ)^((k:ℝ)*(p-6/5))*cH s^p*α k s:=by
     rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0),mul_comm ((2:ℝ)^k) 2,mul_assoc,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hcs.le,← rpow_intCast (2:ℝ) k,← rpow_mul (by norm_num:(0:ℝ)≤2)]
     have:(2:ℝ)^((k:ℝ)*p)*(2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)=(2:ℝ)^((k:ℝ)*(p-6/5)):=by rw[← rpow_add (by norm_num:(0:ℝ)<2)];congr 1;ring
     calc
      (2:ℝ)^p*((2:ℝ)^((k:ℝ)*p)*cH s^p)*((2:ℝ)^(-(6:ℝ)*(k:ℝ)/5)*α k s)
       = (2:ℝ)^p*((2:ℝ)^((k:ℝ)*p)*(2:ℝ)^(-(6:ℝ)*(k:ℝ)/5))*cH s^p*α k s:=by ring
      _=_:=by rw[this]
    rw[up] at p0
    calc
     (∫ x:R3,‖q5 H k s x‖^p)^(2/p)
      ≤ ((2:ℝ)^p*(2:ℝ)^((k:ℝ)*(p-6/5))*cH s^p*α k s)^(2/p):=
       rLP (iN λ _=>rNN (nN _) _) p0 (by positivity)
     _=4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*cH s^2*(α k s)^(2/p):=by
       rw[mul_rpow (by positivity) (hα_bd s).1,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),
        ← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_mul (by norm_num:(0:ℝ)≤2),
        ← rpow_mul (v3 s)]
       have h1:p*(2/p)=2:=by field_simp [hp0.ne']
       have h2:(2:ℝ)^(p*(2/p))=4:=by rw[h1];norm_num
       have h3:(2:ℝ)^((k:ℝ)*(p-6/5)*(2/p))=((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;field_simp [hp0.ne'];ring
       have h4:cH s^(p*(2/p))=cH s^2:=by rw[h1,rpow_two]
       rw[h2,h3,h4]
     _≤4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*(cH s^2*α k s):=by
       rw[mul_assoc (4*_)]
       refine mL (mL ?_ (sN _)) (by positivity)
       have x2:(1:ℝ)≤2/p:=(one_le_div hp0).mpr hp2
       calc
        (α k s)^(2/p)≤(α k s)^(1:ℝ):=
          rpow_le_rpow_of_exponent_ge' (hα_bd s).1 (hα_bd s).2 zero_le_one x2
        _=α k s:=rpow_one _
   ·have h0:∀ x,q5 H k s x=0:=λ x=>by dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
    have h0p:∀ x:R3,‖q5 H k s x‖^p=0:=λ x=>by simp[h0 x,rZR hp0.ne']
    simp_rw [h0p];refine ⟨integrable_zero _ _ _,?_⟩;rw[integral_zero,rZR (by positivity:(2/p:ℝ)≠0)];exact mN (by positivity) (mN (sN _) (hα_bd s).1)
  have vc:∀ s,Integrable (q5 H k s) vl:=λ s=>by
   have h:=(h5 1 le_rfl (by norm_num) s).1
   have hm:ASM (q5 H k s) vl:=
    (hd.comp (mC.prodMk mId)).aestronglyMeasurable
   exact (h.congr (oF λ x=>by dsimp only;rw[rpow_one])).mono' hm (oF λ _=>le_rfl)
  have ug:∀ s,Integrable (λ x:R3=>‖q5 H k s x‖^(3/2:ℝ)) vl:=λ s =>
   (h5 (3/2) (by norm_num) (by norm_num) s).1
  have hp:Integrable (λ s=>(∫ x:R3,‖q5 H k s x‖)^2) vl:=by
   have hsm:ASM (λ s=>(∫ x:R3,‖q5 H k s x‖)^2) vl:=
    ((show SMs (λ p:ℝ × R3=>‖q5 H k p.1 p.2‖) from
     (cN.measurable.comp hd).stronglyMeasurable).integral_prod_right.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(-(k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (sN _)];have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have hf:Integrable (λ s=>(∫ x:R3,‖q5 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl:=by
   have hsm:ASM (λ s=>(∫ x:R3,‖q5 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl:=
    (((show SMs (λ p:ℝ × R3=>‖q5 H k p.1 p.2‖^(3/2:ℝ)) from
     ((cN.measurable.comp hd).pow_const (3/2:ℝ)).stronglyMeasurable).integral_prod_right.measurable).pow_const (4/3:ℝ)).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^((k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (rNN (iN λ _=>rNN (nN _) _) _)];have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have h6:Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl:=by
   have hsm:ASM (λ s=>‖q6 (q5 H k s)‖^2) vl:=
    ((q7 hd pq).norm.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(2*(k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (sN _),w6 (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  have pe:Integrable (λ s=>q6 (q5 H k s)) vl:=by
   have hsm:ASM (λ s=>q6 (q5 H k s)) vl:=
    (q7 hd pq).aestronglyMeasurable
   have vf:∀ s∉Icc a b,q6 (q5 H k s)=0:=λ s hs=>by
    have h0:q5 H k s=0:=by ext x;simp[q5,hHsupp s hs]
    rw[h0,wt]
   have p4:Integrable (λ s=>(Icc a b).indicator (λ s=>1+‖q6 (q5 H k s)‖^2) s) vl:=
    (iiIff mIcc).mpr
     ((iOC (hs:=measure_Icc_lt_top.ne)).add h6.integrableOn)
   refine p4.mono' hsm (oF λ s=>?_)
   by_cases hs:s∈Icc a b
   ·rw[iM hs];nlinarith [sN (‖q6 (q5 H k s)‖-1)]
   ·rw[iNM hs,vf s hs,nZ]
  have v6:(∫ s,(∫ x:R3,‖q5 H k s x‖)^2)≤4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo hp (hα_int.const_mul _) λ s=>?_;have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have ue:(∫ s,(∫ x:R3,‖q5 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) ≤
    4*((2:ℝ)^((k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo hf (hα_int.const_mul _) λ s=>?_;have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have v5:(∫ s,‖q6 (q5 H k s)‖^2)≤4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo h6 (hα_int.const_mul _) λ s=>?_;rw[w6 (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  exact ⟨hd,pq,pe,hα_m',hα_bd,hα_int,vc,ug,hp,hf,h6,v6,ue,v5⟩
 have hFp:=he F hFm hFsupp hF2 hF65 hF65_L2;have hGp:=he G hGm hGsupp hG2 hG65 hG65_L2
 let αF:ℤ→ℝ→ℝ:=λ k s =>
  if 0<cF s then (2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(vl {x:R3 | (2:ℝ)^k*cF s≤‖F s x‖∧‖F s x‖<(2:ℝ)^(k+1)*cF s}).toReal else 0
 let αG:ℤ→ℝ→ℝ:=λ m t =>
  if 0<cG t then (2:ℝ)^((6:ℝ)*(m:ℝ)/5) *(vl {x:R3 | (2:ℝ)^m*cG t≤‖G t x‖∧‖G t x‖<(2:ℝ)^(m+1)*cG t}).toReal else 0
 have hsum_α_le:∀ (H:ℝ→R3→ℂ),Msb (uncurry H) → (∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) → ∀ (S:Finset ℤ) (s:ℝ),
   let cH:=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ)
   ∑ k∈S,(if 0<cH then (2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(vl {x:R3 | (2:ℝ)^k*cH≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH}).toReal else 0)≤1:=by
  intro H hHm hH65 S s cH
  by_cases hcs:0<cH
  ·simp only[if_pos hcs]
   let Ek:ℤ→Set R3:=λ k=>{x:R3 | (2:ℝ)^k*cH≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH}
   have hi:∀ k,MsS (Ek k):=λ k =>
    (mLe mC (cN.measurable.comp (hHm.comp (mC.prodMk mId)))).inter
     (mLt (cN.measurable.comp (hHm.comp (mC.prodMk mId))) mC)
   have vs:PairwiseDisjoint (S:Set ℤ) Ek:=by
    intro k1 _ k2 _ hne;dsimp only [Function.onFun];rw[disjoint_left];intro x h1 h2;rcases lt_or_gt_of_ne hne with hlt | hgt
    ·have hle:k1+1≤k2:=iA1 hlt
     have:(2:ℝ)^(k1+1)*cH≤(2:ℝ)^k2*cH:=
      mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) hle) hcs.le
     linarith [h1.2,h2.1]
    ·have hle:k2+1≤k1:=iA1 hgt
     have:(2:ℝ)^(k2+1)*cH≤(2:ℝ)^k1*cH:=
      mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) hle) hcs.le
     linarith [h2.2,h1.1]
   have u7:∀ k∈S,(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*cH^(6/5:ℝ)*(vl (Ek k)).toReal ≤
     ∫ x in Ek k,‖H s x‖^(6/5:ℝ):=by
    intro k _
    have ho:vl (Ek k)≠⊤:=by
     have h7:eR (((2:ℝ)^k*cH)^(6/5:ℝ))*vl (Ek k) ≤
       ∫⁻ x,eR (‖H s x‖^(6/5:ℝ)):=by
      calc
       _=∫⁻ x in Ek k,eR (((2:ℝ)^k*cH)^(6/5:ℝ)):=by rw[setLIntegral_const]
       _≤∫⁻ x in Ek k,eR (‖H s x‖^(6/5:ℝ)):=
        sLM (hi k) λ x hx=>eRl (rLP (by positivity) hx.1 (by norm_num))
       _≤_:=setLIntegral_le_lintegral _ _
     have x3:∫⁻ x,eR (‖H s x‖^(6/5:ℝ))<⊤:=by
      rw[← eFi (hH65 s) (oF λ _=>rNN (nN _) _)];exact ENNReal.ofReal_lt_top
     intro htop;rw[htop,ENNReal.mul_top (eRpos.mpr (by positivity)).ne'] at h7;exact not_top_lt (lt_of_le_of_lt h7 x3)
    have uy:(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*cH^(6/5:ℝ)=((2:ℝ)^k*cH)^(6/5:ℝ):=by
     rw[mul_rpow (by positivity) hcs.le,← rpow_intCast (2:ℝ) k,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 2;ring
    rw[uy]
    calc
     ((2:ℝ)^k*cH)^(6/5:ℝ)*(vl (Ek k)).toReal
      = ∫ _x in Ek k,((2:ℝ)^k*cH)^(6/5:ℝ):=by rw[sIC,sEM,Measure.real,mul_comm]
     _≤∫ x in Ek k,‖H s x‖^(6/5:ℝ):=by
       refine sIM (iOC (hs:=ho)) (hH65 s).integrableOn (hi k) λ x hx=>?_
       exact rLP (by positivity) hx.1 (by norm_num)
   have u2:cH^(6/5:ℝ)*∑ k∈S,(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*(vl (Ek k)).toReal ≤
     cH^(6/5:ℝ):=by
    calc
     cH^(6/5:ℝ)*∑ k∈S,(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*(vl (Ek k)).toReal
      = ∑ k∈S,(2:ℝ)^((6:ℝ)*(k:ℝ)/5)*cH^(6/5:ℝ)*(vl (Ek k)).toReal:=by rw[fMS];refine fSC rfl λ k _=>by ring
     _≤∑ k∈S,∫ x in Ek k,‖H s x‖^(6/5:ℝ):=fSL u7
     _=∫ x in ⋃ k∈S,Ek k,‖H s x‖^(6/5:ℝ):=
       (integral_biUnion_finset S (λ k _=>hi k) vs (λ k _=>(hH65 s).integrableOn)).symm
     _≤∫ x,‖H s x‖^(6/5:ℝ):=
       setIntegral_le_integral (hH65 s) (oF λ _=>rNN (nN _) _)
     _=cH^(6/5:ℝ):=by dsimp only [cH];rw[← rpow_mul (iN λ _=>rNN (nN _) _)];norm_num
   exact le_of_mul_le_mul_left (by simpa [mul_one] using u2) (rpow_pos_of_pos hcs (6/5:ℝ))
  ·simp only[if_neg hcs,Finset.sum_const_zero];exact zero_le_one
 let AF:ℤ→ℝ:=λ k=>√(∫ s,cF s^2*αF k s);let BG:ℤ→ℝ:=λ m=>√(∫ t,cG t^2*αG m t)
 have po:∀ (H:ℝ→R3→ℂ) (hHm:Msb (uncurry H)) (hHsupp:∀ s∉Icc a b,H s=0) (hH65:∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) (hH65_L2:Integrable (λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ)) vl),
   let cH:ℝ→ℝ:=λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ)
   let α:ℤ→ℝ→ℝ:=λ k s =>
    if 0<cH s then (2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(vl {x:R3 | (2:ℝ)^k*cH s≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH s}).toReal else 0
   (∀ k s,0≤α k s)→(∀ k,Integrable (λ s=>cH s^2*α k s) vl) →
   ∀ K₀:ℕ,∑ k∈fIcc (-(K₀:ℤ)) K₀,(√(∫ s,cH s^2*α k s))^2 ≤
    ∫ s in Icc a b,(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ):=by
  intro H hHm hHsupp hH65 hH65_L2 cH α hα_nn hα_int K₀;set S:=fIcc (-(K₀:ℤ)) K₀
  have ux:∀ k∈S,(√(∫ s,cH s^2*α k s))^2=∫ s,cH s^2*α k s:=λ k _ =>
   Real.sq_sqrt (iN λ s=>mN (sN _) (hα_nn k s))
  rw[fSC rfl ux,← intFS S (λ k _=>hα_int k)]
  have hle:∫ s,∑ k∈S,cH s^2*α k s≤∫ s,(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ):=by
   refine iMo (iFS S λ k _=>hα_int k) hH65_L2 λ s=>?_;rw[← fMS];have h1:=hsum_α_le H hHm hH65 S s
   have hc2:cH s^2=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ):=by
    dsimp only [cH];rw[← rpow_natCast,← rpow_mul (iN λ _=>rNN (nN _) _)];congr 1;norm_num
   rw[← hc2];exact mL1 (sN _) h1
  refine hle.trans_eq ?_;rw[← iInd mIcc];congr 1;ext s
  by_cases hs:s∈Icc a b
  ·rw[iM hs]
  ·rw[iNM hs,hHsupp s hs]
   simp[rZR (by norm_num:(6/5:ℝ)≠0),rZR (by norm_num:(5/3:ℝ)≠0)]
 have u5:∀ K₀:ℕ,∑ k∈fIcc (-(K₀:ℤ)) K₀,AF k^2 ≤
   ∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=
  po F hFm hFsupp hF65 hF65_L2 (λ k s=>((hFp k).2.2.2.2.1 s).1) (λ k=>(hFp k).2.2.2.2.2.1)
 have u4:∀ K₀:ℕ,∑ m∈fIcc (-(K₀:ℤ)) K₀,BG m^2 ≤
   ∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ):=
  po G hGm hGsupp hG65 hG65_L2 (λ m t=>((hGp m).2.2.2.2.1 t).1) (λ m=>(hGp m).2.2.2.2.2.1)
 have pu:∀ j k m:ℤ,‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ ≤
    4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
     ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
    (AF k*BG m):=by
  intro j k m;have hFk:=hFp k;have hGm':=hGp m
  have xg:√(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(k:ℝ)/5)*AF k:=by
   have heq:(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^2) =
     ∫ s,(∫ x:R3,‖q5 F k s x‖)^2:=by
    congr 1;ext s;congr 1;exact iCA ((qm (hFk.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
   rw[heq]
   calc
    √(∫ s,(∫ x:R3,‖q5 F k s x‖)^2)
     ≤ √(4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cF s^2*αF k s):=
      rSqL hFk.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(k:ℝ)/5)*AF k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xe:√(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(m:ℝ)/5)*BG m:=by
   have heq:(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^2) =
     ∫ t,(∫ x:R3,‖q5 G m t x‖)^2:=by
    congr 1;ext t;congr 1;exact iCA ((qm (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
   rw[heq]
   calc
    √(∫ t,(∫ x:R3,‖q5 G m t x‖)^2)
     ≤ √(4*((2:ℝ)^(-(m:ℝ)/5))^2*∫ t,cG t^2*αG m t):=
      rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(m:ℝ)/5)*BG m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xf:√(∫ s,‖q6 (q5 F k s)‖^2)≤2*(2:ℝ)^(2*(k:ℝ)/5)*AF k:=by
   calc
    √(∫ s,‖q6 (q5 F k s)‖^2)
     ≤ √(4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cF s^2*αF k s):=
      rSqL hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(k:ℝ)/5)*AF k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xd:√(∫ t,‖q6 (q5 G m t)‖^2)≤2*(2:ℝ)^(2*(m:ℝ)/5)*BG m:=by
   calc
    √(∫ t,‖q6 (q5 G m t)‖^2)
     ≤ √(4*((2:ℝ)^(2*(m:ℝ)/5))^2*∫ t,cG t^2*αG m t):=
      rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(m:ℝ)/5)*BG m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have x6:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ ≤
    4*C0*(2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
   have h1:=vD j hFk.2.2.1 hGm'.2.2.1 (λ s=>(hFk.2.2.2.2.2.2.1 s).congr (qm (hFk.2.1 s)).symm) (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qm (hGm'.2.1 t)).symm) (hFk.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
     dsimp only;congr 1;exact iCA ((qm (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
    (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
     dsimp only;congr 1;exact iCA ((qm (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   refine h1.trans ?_;have hC01:(4*π)^(-(3/2:ℝ))≤C0:=lML _ _
   calc
    (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(j:ℝ)/2) *
      √(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^2) *
      √(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^2)
     ≤ C0*(2:ℝ)^(-(j:ℝ)/2)*(2*(2:ℝ)^(-(k:ℝ)/5)*AF k) *
      (2*(2:ℝ)^(-(m:ℝ)/5)*BG m):=by
      gcongr
    _=4*C0*((2:ℝ)^(-(j:ℝ)/2)*(2:ℝ)^(-(k:ℝ)/5)*(2:ℝ)^(-(m:ℝ)/5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have h8:∀ (P:ℝ → L2R3) (I1 I2:ℝ),Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) vl → Integrable (λ s=>‖P s‖^2) vl → ASM (λ s=>∫ x:R3,‖(P s:R3→ℂ) x‖) vl → ASM (λ s=>‖P s‖) vl → (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) ≤ I1 → (∫ s,‖P s‖^2) ≤ I2 → 0 ≤ I1→0 ≤ I2 → Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) vl ∧
    (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) ≤
     I1^(1/3:ℝ)*I2^(2/3:ℝ):=by
   intro P I1 I2 h1i h2i h1m h2m h1b h2b hI1 hI2;have p4:Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2+‖P s‖^2) vl:=h1i.add h2i
   have ur:∀ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ) ≤ (∫ x:R3,‖(P s:R3→ℂ) x‖)^2+‖P s‖^2:=λ s=>by
    set a:=∫ x:R3,‖(P s:R3→ℂ) x‖;set b:=‖P s‖;have ha:0≤a:=iN λ _=>nN _;have hb:0≤b:=nN _;rcases le_total a b with h | h
    ·calc
      a^(2/3:ℝ)*b^(4/3:ℝ)≤b^(2/3:ℝ)*b^(4/3:ℝ):=
       mR (rLP ha h (by norm_num)) (rNN hb _)
      _=b^2:=by
       by_cases hb0:b=0
       ·rw[hb0,rZR (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw[← rpow_add (lt_of_le_of_ne hb (Ne.symm hb0))];norm_num
      _≤a^2+b^2:=le_add_of_nonneg_left (sN _)
    ·calc
      a^(2/3:ℝ)*b^(4/3:ℝ)≤a^(2/3:ℝ)*a^(4/3:ℝ):=
       mL (rLP hb h (by norm_num)) (rNN ha _)
      _=a^2:=by
       by_cases ha0:a=0
       ·rw[ha0,rZR (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw[← rpow_add (lt_of_le_of_ne ha (Ne.symm ha0))];norm_num
      _≤a^2+b^2:=le_add_of_nonneg_right (sN _)
   have vn:Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) vl:=
    p4.mono' (((h1m.aemeasurable.pow_const _).mul (h2m.aemeasurable.pow_const _)).aestronglyMeasurable) (oF λ s=>by
     rw[rN (mN (rNN (iN λ _=>nN _) _) (rNN (nN _) _))];exact ur s)
   refine ⟨vn,?_⟩;have vt:Real.HolderConjugate 3 (3/2:ℝ):=by rw[Real.holderConjugate_iff];constructor <;> norm_num
   have x1:=ENNReal.lintegral_mul_le_Lp_mul_Lq vl vt ((h1m.aemeasurable.pow_const (2/3:ℝ)).ennreal_ofReal) ((h2m.aemeasurable.pow_const (4/3:ℝ)).ennreal_ofReal)
   have x0:∫⁻ s,eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) = eR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)):=
    (eFi vn (oF λ _=>by positivity)).symm
   have vq:(∫⁻ s,(eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)))^(3:ℝ))^(1/3:ℝ) ≤ eR (I1^(1/3:ℝ)):=by
    have heq:∀ s,(eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)))^(3:ℝ) = eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^2):=λ s=>by
     rw[eRp (by positivity) (by norm_num),← rpow_mul (iN λ _=>nN _)];norm_num
    simp_rw [heq];rw[← eFi h1i (oF λ _=>sN _),eRp (iN λ _=>sN _) (by norm_num)];exact eRl (rLP (iN λ _=>sN _) h1b (by norm_num))
   have vo:(∫⁻ s,(eR (‖P s‖^(4/3:ℝ)))^(3/2:ℝ))^(1/(3/2:ℝ)) ≤ eR (I2^(2/3:ℝ)):=by
    have heq:∀ s,(eR (‖P s‖^(4/3:ℝ)))^(3/2:ℝ)=eR (‖P s‖^2):=λ s=>by
     rw[eRp (by positivity) (by norm_num),← rpow_mul (nN _)];norm_num
    simp_rw [heq]
    rw[← eFi h2i (oF λ _=>sN _),
     show (1:ℝ)/(3/2:ℝ)=2/3 by norm_num,
     eRp (iN λ _=>sN _) (by norm_num)]
    exact eRl (rLP (iN λ _=>sN _) h2b (by norm_num))
   have vu:eR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) ≤ eR (I1^(1/3:ℝ)*I2^(2/3:ℝ)):=by
    rw[← x0,eRm (rNN hI1 _)]
    have up:∀ s,eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) = eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ))*eR (‖P s‖^(4/3:ℝ)):=λ s =>
     eRm (by positivity)
    simp_rw [up];exact x1.trans (mul_le_mul' vq vo)
   exact (ENNReal.ofReal_le_ofReal_iff (mN (rNN hI1 _) (rNN hI2 _))).mp vu
  have um:=h8 (λ s=>q6 (q5 F k s)) (4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cF s^2*αF k s) (4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cF s^2*αF k s) (hFk.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
    dsimp only;congr 1;exact iCA ((qm (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hFk.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ s x=>‖q5 F k s x‖) from cN.measurable.comp hFk.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF λ s=>iCA ((qm (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hFk.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^2)=∫ s,(∫ x:R3,‖q5 F k s x‖)^2:=by congr 1;ext s;congr 1;exact iCA ((qm (hFk.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
    rw[heq];exact hFk.2.2.2.2.2.2.2.2.2.2.2.1)
   hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN (by positivity) (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
   (mN (by positivity) (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
  have ul:=h8 (λ t=>q6 (q5 G m t)) (4*((2:ℝ)^(-(m:ℝ)/5))^2*∫ t,cG t^2*αG m t) (4*((2:ℝ)^(2*(m:ℝ)/5))^2*∫ t,cG t^2*αG m t) (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
    dsimp only;congr 1;exact iCA ((qm (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ t x=>‖q5 G m t x‖) from cN.measurable.comp hGm'.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF λ t=>iCA ((qm (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^2)=∫ t,(∫ x:R3,‖q5 G m t x‖)^2:=by congr 1;ext t;congr 1;exact iCA ((qm (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
    rw[heq];exact hGm'.2.2.2.2.2.2.2.2.2.2.2.1)
   hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN (by positivity) (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
   (mN (by positivity) (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have p3:∀ (r:ℤ) (I:ℝ),0 ≤ I → √((4*((2:ℝ)^(-(r:ℝ)/5))^2*I)^(1/3:ℝ) *(4*((2:ℝ)^(2*(r:ℝ)/5))^2*I)^(2/3:ℝ)) =
    2*(2:ℝ)^((r:ℝ)/5)*√I:=λ r I hI=>by
   have h1:(4*((2:ℝ)^(-(r:ℝ)/5))^2*I)^(1/3:ℝ) *(4*((2:ℝ)^(2*(r:ℝ)/5))^2*I)^(2/3:ℝ) = (2*(2:ℝ)^((r:ℝ)/5))^2*I:=by
    rw[mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity)]
    have hI1:I ^ (1/3:ℝ)*I ^ (2/3:ℝ)=I:=by
     by_cases h0:I=0
     ·rw[h0,rZR (by norm_num),zero_mul]
     ·rw[← rpow_add (lt_of_le_of_ne hI (Ne.symm h0))];norm_num
    have h4:(4:ℝ)^(1/3:ℝ)*(4:ℝ)^(2/3:ℝ)=4:=by rw[← rpow_add (by norm_num:(0:ℝ)<4)];norm_num
    have h2a:(((2:ℝ)^(-(r:ℝ)/5))^2)^(1/3:ℝ)=(2:ℝ)^(-2*(r:ℝ)/15):=by
     rw[← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
    have h2b:(((2:ℝ)^(2*(r:ℝ)/5))^2)^(2/3:ℝ)=(2:ℝ)^(8*(r:ℝ)/15):=by
     rw[← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
    have h2c:(2:ℝ)^(-2*(r:ℝ)/15)*(2:ℝ)^(8*(r:ℝ)/15)=((2:ℝ)^((r:ℝ)/5))^2:=by
     rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
    rw[h2a,h2b]
    calc
     (4:ℝ)^(1/3:ℝ)*(2:ℝ)^(-2*(r:ℝ)/15)*I ^ (1/3:ℝ) *
       ((4:ℝ)^(2/3:ℝ)*(2:ℝ)^(8*(r:ℝ)/15)*I ^ (2/3:ℝ))
      = ((4:ℝ)^(1/3:ℝ)*(4:ℝ)^(2/3:ℝ)) *
       ((2:ℝ)^(-2*(r:ℝ)/15)*(2:ℝ)^(8*(r:ℝ)/15)) *
       (I ^ (1/3:ℝ)*I ^ (2/3:ℝ)):=by ring
     _=4*((2:ℝ)^((r:ℝ)/5))^2*I:=by rw[h4,h2c,hI1]
     _=(2*(2:ℝ)^((r:ℝ)/5))^2*I:=by ring
   rw[h1,rSqM (sN _),rSqS (by positivity)]
  have ve:√(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *‖q6 (q5 F k s)‖^(4/3:ℝ))≤2*(2:ℝ)^((k:ℝ)/5)*AF k:=
   (rSqL um.2).trans_eq (p3 k _ (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
  have vd:√(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *‖q6 (q5 G m t)‖^(4/3:ℝ))≤2*(2:ℝ)^((m:ℝ)/5)*BG m:=
   (rSqL ul.2).trans_eq (p3 m _ (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have x5:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+2*(m:ℝ))/5)*(AF k*BG m):=by
   have h2:=hTj_32_2 j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))
    hFk.2.2.1 hGm'.2.2.1
    (λ s=>(hFk.2.2.2.2.2.2.1 s).congr (qm (hFk.2.1 s)).symm)
    um.1 hGm'.2.2.2.2.2.2.2.2.2.2.1
   refine h2.trans ?_;have hC02:C32≤C0:=(lML _ _).trans (lMR _ _)
   calc
    C32*(2:ℝ)^(3*(j:ℝ)/4) *
      √(∫ s,(∫ x:R3,‖((q6 (q5 F k s):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *
       ‖q6 (q5 F k s)‖^(4/3:ℝ)) *
      √(∫ t,‖q6 (q5 G m t)‖^2)
     ≤ C0*(2:ℝ)^(3*(j:ℝ)/4)*(2*(2:ℝ)^((k:ℝ)/5)*AF k) *
      (2*(2:ℝ)^(2*(m:ℝ)/5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ)/4)*(2:ℝ)^((k:ℝ)/5)*(2:ℝ)^(2*(m:ℝ)/5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+2*(m:ℝ))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have x4:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+(2*(k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
   have h3:=hTj_2_32 j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))
    hFk.2.2.1 hGm'.2.2.1 hFk.2.2.2.2.2.2.2.2.2.2.1
    (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qm (hGm'.2.1 t)).symm)
    ul.1
   refine h3.trans ?_;have hC03:C23≤C0:=(lMR _ _).trans (lMR _ _)
   calc
    C23*(2:ℝ)^(3*(j:ℝ)/4) *
      √(∫ s,‖q6 (q5 F k s)‖^2) *
      √(∫ t,(∫ x:R3,‖((q6 (q5 G m t):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *
       ‖q6 (q5 G m t)‖^(4/3:ℝ))
     ≤ C0*(2:ℝ)^(3*(j:ℝ)/4)*(2*(2:ℝ)^(2*(k:ℝ)/5)*AF k) *
      (2*(2:ℝ)^((m:ℝ)/5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ)/4)*(2:ℝ)^(2*(k:ℝ)/5)*(2:ℝ)^((m:ℝ)/5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ)/4+(2*(k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have vv:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)*(AF k*BG m):=by
   rcases le_total (k:ℝ) (m:ℝ) with hkm | hmk
   ·rw[min_eq_left hkm,show (k:ℝ)+(m:ℝ)+(k:ℝ)=2*(k:ℝ)+(m:ℝ) by ring];exact x4
   ·rw[min_eq_right hmk,show (k:ℝ)+(m:ℝ)+(m:ℝ)=(k:ℝ)+2*(m:ℝ) by ring];exact x5
  rw[mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (mN (rSqN _) (rSqN _))];exact le_min x6 vv
 let FK:ℕ→ℝ→R3→ℂ:=λ K₀ s x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 F k s x;let GK:ℕ→ℝ→R3→ℂ:=λ K₀ t x=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q5 G m t x
 have hc:∀ K₀ s,q6 (FK K₀ s)=∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 F k s):=λ K₀ s =>
  zD _ _ (λ k _=>(hFp k).2.1 s)
 have h9:∀ K₀ t,q6 (GK K₀ t)=∑ m∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 G m t):=λ K₀ t =>
  zD _ _ (λ m _=>(hGp m).2.1 t)
 have pc:∀ J₀ K₀:ℕ,‖∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q6 (FK K₀ s)) (λ t=>q6 (GK K₀ t))‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro J₀ K₀;set SJ:=fIcc (-(J₀:ℤ)) J₀;set SK:=fIcc (-(K₀:ℤ)) K₀
  have pd:∀ j:ℤ,Tj j (λ s=>q6 (FK K₀ s)) (λ t=>q6 (GK K₀ t)) =
     ∑ k∈SK,∑ m∈SK,Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)):=by
   intro j;unfold Tj
   have uw:∀ t:ℝ,(∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (q6 (FK K₀ s)),q0 (-t) (q6 (GK K₀ t))⟫_ℂ) =
     ∑ k∈SK,∑ m∈SK,∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ:=by
    intro t
    have hpt:∀ s,⟪q0 (-s) (q6 (FK K₀ s)),q0 (-t) (q6 (GK K₀ t))⟫_ℂ =
      ∑ k∈SK,∑ m∈SK,⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ:=λ s=>by
     rw[hc,h9,map_sum,map_sum,sum_inner];refine fSC rfl λ k _=>inner_sum _ _ _
    simp_rw [hpt]
    have ph:∀ k∈SK,∀ m∈SK,IgO (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=λ k _ m _=>by
     have hsm:ASM (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ) (vl.restrict (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))):=
      (q1 (hFp k).2.2.1.aestronglyMeasurable.restrict).inner
       aestronglyMeasurable_const
     have p4:IgO (λ s=>‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=
      ((hFp k).2.2.1.norm.const_mul ‖q6 (q5 G m t)‖).integrableOn
     exact p4.mono' hsm (oF λ s =>
      calc
       ‖⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ‖
        ≤ ‖q0 (-s) (q6 (q5 F k s))‖*‖q0 (-t) (q6 (q5 G m t))‖:=nILN _ _
       _=‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mul_comm])
    rw[intFS SK (λ k hk=>iFS SK (λ m hm=>ph k hk m hm))];refine fSC rfl λ k hk=>intFS SK (λ m hm=>ph k hk m hm)
   simp_rw [uw]
   have hu:∀ k∈SK,∀ m∈SK,Integrable (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_ℂ) vl:=λ k _ m _=>by
    set D:Set (ℝ × ℝ):={z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
    have x9:MsS D:=
     (mLe mC (mFst.sub mSnd)).inter
      (mLt (mFst.sub mSnd) mC)
    have vh:Integrable (λ z:ℝ × ℝ =>
      D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_ℂ) z)
      (vl.prod vl):=by
     have hsm:ASM (λ z:ℝ × ℝ =>
       D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_ℂ) z)
       (vl.prod vl):=
      (AEStronglyMeasurable.inner (𝕜:=ℂ)
       (q1 (hFp k).2.2.1.aestronglyMeasurable).comp_snd
       (q1 (hGp m).2.2.1.aestronglyMeasurable).comp_fst).indicator x9
     refine ((hGp m).2.2.1.norm.mul_prod (hFp k).2.2.1.norm).mono' hsm (oF λ z=>?_)
     by_cases hz:z∈D
     ·rw[iM hz]
      calc
       _≤‖q0 (-z.2) (q6 (q5 F k z.2))‖*‖q0 (-z.1) (q6 (q5 G m z.1))‖:=nILN _ _
       _=‖q6 (q5 G m z.1)‖*‖q6 (q5 F k z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
     ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
    refine vh.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have ps:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (ps.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (ps.mpr h'))]
   rw[intFS SK (λ k hk=>iFS SK (λ m hm=>hu k hk m hm))];refine fSC rfl λ k hk=>intFS SK (λ m hm=>hu k hk m hm)
  calc
   ‖∑ j∈SJ,Tj j (λ s=>q6 (FK K₀ s)) (λ t=>q6 (GK K₀ t))‖
    = ‖∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     congr 1
     simp_rw [pd]
     rw[Finset.sum_comm]
     refine fSC rfl λ k _=>Finset.sum_comm
   _≤∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      ‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     refine (norm_sum_le _ _).trans (fSL λ k _=>?_)
     exact (norm_sum_le _ _).trans (fSL λ m _=>norm_sum_le _ _)
   _≤∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      (4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
       ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
       (AF k*BG m)):=
     fSL λ k _=>fSL λ m _=>fSL λ j _=>pu j k m
   _≤∑ k∈SK,∑ m∈SK,(4*C0*7)*((2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m)):=by
     refine fSL λ k _=>fSL λ m _=>?_
     have vg:(∑ j∈SJ,
       4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
        ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
        (AF k*BG m)) =
       (4*C0)*(∑ j∈SJ,
        min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
         ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5))) *
        (AF k*BG m):=by
      rw[← Finset.sum_mul,← fMS]
     rw[vg]
     have vm:=vp SJ k m
     calc
      (4*C0)*(∑ j∈SJ,
        min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
         ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5))) *
        (AF k*BG m)
       ≤ (4*C0)*(7*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25))*(AF k*BG m):=by
        have va:0≤AF k*BG m:=mN (rSqN _) (rSqN _)
        exact mR (mL vm (by positivity)) va
      _=(4*C0*7)*((2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m)):=by ring
   _=(4*C0*7)*∑ k∈SK,∑ m∈SK,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m):=by rw[fMS];refine fSC rfl λ k _=>(fMS _ _ _).symm
   _≤(4*C0*7)*(80*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2)):=
     mL (vB K₀ (λ _=>rSqN _) (λ _=>rSqN _)) (by positivity)
   _≤C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
     have h1:=rSqL (u5 K₀);have h2:=rSqL (u4 K₀);dsimp only [C_KT]
     calc
      (4*C0*7)*(80*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2))
       = (4*C0*7*80)*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2):=by ring
      _≤(4*C0*7*80) *
        √(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *
        √(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by gcongr
 have uq:∀ K₀:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (FK K₀ s)),q0 (-t) (q6 (GK K₀ t))⟫_ℂ‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro K₀;set SK:=fIcc (-(K₀:ℤ)) K₀
  have hn:Integrable (λ s=>q6 (FK K₀ s)) vl:=by
   have heq:(λ s=>q6 (FK K₀ s))=λ s=>∑ k∈SK,q6 (q5 F k s):=funext (hc K₀);rw[heq];exact iFS SK λ k _=>(hFp k).2.2.1
  have hl:Integrable (λ t=>q6 (GK K₀ t)) vl:=by
   have heq:(λ t=>q6 (GK K₀ t))=λ t=>∑ m∈SK,q6 (q5 G m t):=funext (h9 K₀);rw[heq];exact iFS SK λ m _=>(hGp m).2.2.1
  have px:∀ s∉Icc a b,q6 (FK K₀ s)=0:=λ s hs=>by
   have h0:FK K₀ s=0:=by ext x;dsimp only [FK];exact fSZ λ k _=>by simp[q5,hFsupp s hs]
   rw[h0,wt]
  have pw:∀ t∉Icc a b,q6 (GK K₀ t)=0:=λ t ht=>by
   have h0:GK K₀ t=0:=by ext x;dsimp only [GK];exact fSZ λ m _=>by simp[q5,hGsupp t ht]
   rw[h0,wt]
  let Φ:ℝ × ℝ→ℂ:=λ z=>⟪q0 (-z.2) (q6 (FK K₀ z.2)),q0 (-z.1) (q6 (GK K₀ z.1))⟫_ℂ
  have hΦ_int:Integrable Φ (vl.prod vl):=by
   have hsm:ASM Φ (vl.prod vl):=
    AEStronglyMeasurable.inner
     (q1 hn.aestronglyMeasurable).comp_snd
     (q1 hl.aestronglyMeasurable).comp_fst
   refine (hl.norm.mul_prod hn.norm).mono' hsm (oF λ z=>?_)
   calc
    ‖Φ z‖≤‖q0 (-z.2) (q6 (FK K₀ z.2))‖*‖q0 (-z.1) (q6 (GK K₀ z.1))‖:=nILN _ _
    _=‖q6 (GK K₀ z.1)‖*‖q6 (FK K₀ z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
  let DJ:ℕ→Set (ℝ × ℝ):=λ J₀=>{z | (2:ℝ)^(-(J₀:ℤ))≤z.1-z.2∧z.1-z.2<(2:ℝ)^((J₀:ℤ)+1)};let pb:Set (ℝ × ℝ):={z | 0<z.1-z.2}
  have vx:∀ J₀,MsS (DJ J₀):=λ J₀ =>
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have uf:MsS pb:=mLt mC (mFst.sub mSnd)
  have u3:∀ J₀:ℕ,∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q6 (FK K₀ s)) (λ t=>q6 (GK K₀ t)) =
     ∫ z:ℝ × ℝ,(DJ J₀).indicator Φ z ∂(vl.prod vl):=by
   intro J₀;let Dj:ℤ→Set (ℝ × ℝ):=λ j=>{z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
   have un:∀ j,MsS (Dj j):=λ j =>
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   have pt:∀ j:ℤ,Tj j (λ s=>q6 (FK K₀ s)) (λ t=>q6 (GK K₀ t)) =
     ∫ z:ℝ × ℝ,(Dj j).indicator Φ z ∂(vl.prod vl):=λ j=>by
    rw[integral_prod _ (hΦ_int.indicator (un j))];unfold Tj;congr 1;ext t;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,Dj,Φ,mem_setOf_eq,Set.mem_Ioc];have ps:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos (ps.mp h),if_pos h]
    ·rw[if_neg (λ h'=>h (ps.mpr h')),if_neg h]
   simp_rw [pt];rw[← intFS _ (λ j _=>hΦ_int.indicator (un j))];congr 1;ext z
   by_cases hz:z∈DJ J₀
   ·rw[iM hz]
    have hy:0<z.1-z.2:=lt_of_lt_of_le (by positivity) hz.1;set j0:ℤ:=Int.floor (Real.logb 2 (z.1-z.2))
    have ua:j0∈fIcc (-(J₀:ℤ)) J₀:=by
     rw[Finset.mem_Icc]
     have hw:∀ n:ℤ,Real.logb 2 ((2:ℝ)^n)=(n:ℝ):=λ n=>by
      rw[← rpow_intCast,Real.logb_rpow (by norm_num) (by norm_num)]
     have vk:(-(J₀:ℤ):ℝ)≤Real.logb 2 (z.1-z.2):=by
      have:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by positivity) hz.1
      rw[hw] at this;push_cast at this ⊢;exact this
     have vj:Real.logb 2 (z.1-z.2)<((J₀:ℤ)+1:ℝ):=by
      have:=Real.logb_lt_logb (by norm_num:(1:ℝ)<2) hy hz.2
      rw[hw] at this;push_cast at this ⊢;exact this
     exact ⟨Int.le_floor.mpr (by exact_mod_cast vk),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast vj))⟩
    have pn:z∈Dj j0:=by
     refine ⟨?_,?_⟩
     ·have h1:(j0:ℝ)≤Real.logb 2 (z.1-z.2):=Int.floor_le _
      have h2:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) h1;rwa [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) hy] at h2
     ·have h1:Real.logb 2 (z.1-z.2)<(j0:ℝ)+1:=Int.lt_floor_add_one _
      have h2:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) h1;rwa [Real.rpow_logb (by norm_num) (by norm_num) hy,← show ((j0+1:ℤ):ℝ)=(j0:ℝ)+1 by push_cast;ring,rpow_intCast] at h2
    rw[Finset.sum_eq_single j0]
    ·rw[iM pn]
    ·intro j _ hne
     rw[iNM];intro hzj;rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have hle:j+1≤j0:=iA1 hlt
      have:(2:ℝ)^(j+1)≤(2:ℝ)^j0:=zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) hle
      linarith [hzj.2,pn.1]
     ·have hle:j0+1≤j:=iA1 hgt
      have:(2:ℝ)^(j0+1)≤(2:ℝ)^j:=zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) hle
      linarith [pn.2,hzj.1]
    ·intro hnot;exact absurd ua hnot
   ·rw[iNM hz]
    refine fSZ λ j hj=>?_;rw[iNM];intro hzj;apply hz;rw[Finset.mem_Icc] at hj;exact ⟨(zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) hj.1).trans hzj.1,lt_of_lt_of_le hzj.2 (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (by omega))⟩
  have uu:Tendsto (λ J₀:ℕ=>∫ z:ℝ × ℝ,(DJ J₀).indicator Φ z ∂(vl.prod vl))
    atTop (𝓝 (∫ z:ℝ × ℝ,pb.indicator Φ z ∂(vl.prod vl))):=by
   refine tDOM (λ z=>‖Φ z‖) (λ J₀=>(hΦ_int.indicator (vx J₀)).aestronglyMeasurable)
    hΦ_int.norm
    (λ J₀=>oF λ z=>by
     by_cases hz:z∈DJ J₀ <;> simp[indicator,hz])
    (oF λ z=>?_)
   by_cases hz:z∈pb
   ·rw[iM hz]
    change Tendsto _ _ _;have hz':0<z.1-z.2:=hz;obtain ⟨N1,hN1⟩:=exists_nat_gt (z.1-z.2);obtain ⟨N2,hN2⟩:=exists_nat_gt ((z.1-z.2)⁻¹);refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N1 N2,λ J₀ hJ₀=>?_⟩)
    have us:z∈DJ J₀:=by
     have h1:(2:ℝ)^(-(J₀:ℤ))≤z.1-z.2:=by
      have hJ2:(N2:ℝ)≤(J₀:ℝ):=by exact_mod_cast (lMR N1 N2).trans hJ₀
      have vi:(J₀:ℝ)<(2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have ub:(z.1-z.2)⁻¹<(2:ℝ)^J₀:=lt_trans (lt_of_lt_of_le hN2 hJ2) vi;rw[zpow_neg,zpow_natCast];exact le_of_lt ((inv_lt_comm₀ hz' (by positivity:(0:ℝ)<(2:ℝ)^J₀)).mp ub)
     have h2:z.1-z.2<(2:ℝ)^((J₀:ℤ)+1):=by
      have hJ1:(N1:ℝ)≤(J₀:ℝ):=by exact_mod_cast (lML N1 N2).trans hJ₀
      have vi:(J₀:ℝ)<(2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have xa:(2:ℝ)^J₀≤(2:ℝ)^((J₀:ℤ)+1):=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];linarith [pow_pos (by norm_num:(0:ℝ)<2) J₀]
      linarith
     exact ⟨h1,h2⟩
    dsimp only;rw[iM us]
   ·rw[iNM hz]
    refine tendsto_const_nhds.congr λ J₀=>?_;rw[iNM];intro us;exact hz (lt_of_lt_of_le (by positivity) us.1)
  have py:∫ z:ℝ × ℝ,pb.indicator Φ z ∂(vl.prod vl) =
    ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (FK K₀ s)),q0 (-t) (q6 (GK K₀ t))⟫_ℂ:=by
   rw[integral_prod _ (hΦ_int.indicator uf),← iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,← iInd mIoo]
    have uz:(λ s=>pb.indicator Φ (t,s)) =ᵐ[vl] (Ioo a t).indicator (λ s=>⟪q0 (-s) (q6 (FK K₀ s)),q0 (-t) (q6 (GK K₀ t))⟫_ℂ):=by
     have vw:∀ᵐ s:ℝ ∂vl,s≠a:=by rw[ae_iff];simp
     filter_upwards [vw] with s hsa;simp only[indicator,pb,Φ,mem_setOf_eq,mem_Ioo]
     by_cases hst:s<t
     ·rw[if_pos (sub_pos.mpr hst)]
      by_cases hsa':a<s
      ·rw[if_pos ⟨hsa',hst⟩]
      ·rw[if_neg (λ h=>hsa' h.1)]
       have uo:s∉Icc a b:=λ hs=>hsa (le_antisymm (not_lt.mp hsa') hs.1);rw[px s uo,map_zero,inner_zero_left]
     ·rw[if_neg (λ h=>hst (sub_pos.mp h)),if_neg (λ h=>hst h.2)]
    exact iCA uz
   ·rw[iNM ht]
    have h0:∀ s,pb.indicator Φ (t,s)=0:=λ s=>by
     by_cases h:(t,s)∈pb
     ·rw[iM h];dsimp only [Φ];rw[pw t ht,map_zero,inner_zero_right]
     ·rw[iNM h]
    simp[h0]
  rw[← py];have pm:=uu.norm;refine le_of_tendsto pm (oF λ J₀=>?_);rw[← u3 J₀];exact pc J₀ K₀
 let Φfull:ℝ × ℝ→ℂ:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_ℂ;let ΦK:ℕ→ℝ × ℝ→ℂ:=λ K₀ z=>⟪q0 (-z.2) (q6 (FK K₀ z.2)),q0 (-z.1) (q6 (GK K₀ z.1))⟫_ℂ
 have p8:Integrable (λ s=>q6 (F s)) vl:=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have p5:Integrable (λ t=>q6 (G t)) vl:=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have pv:∀ (H:ℝ→R3→ℂ) (K₀:ℕ) (s:ℝ) (x:R3),‖∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x‖≤‖H s x‖:=λ H K₀ s x=>by
  set cH:ℝ:=(∫ y:R3,‖H s y‖^(6/5:ℝ))^(5/6:ℝ)
  by_cases hcs:0<cH
  ·by_cases hfx:H s x=0
   ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x=0:=λ k _=>by
     dsimp only [q5];split_ifs <;> [exact hfx;rfl]
    rw[fSZ h0,hfx]
   ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/cH))
    have uh:∀ k:ℤ,k≠k0→q5 H k s x=0:=λ k hne=>by
     dsimp only [q5];rw[if_neg];rintro ⟨_,h1,h2⟩
     have uk:(2:ℝ)^k0*cH≤‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) (Int.floor_le (Real.logb 2 (‖H s x‖/cH)))
      rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos hy hcs)] at this;exact (le_div_iff₀ hcs).mp this
     have uj:‖H s x‖<(2:ℝ)^(k0+1)*cH:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/cH)))
      rw[Real.rpow_logb (by norm_num) (by norm_num) (div_pos hy hcs),← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hlt)) hcs.le
      linarith
     ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hgt)) hcs.le
      linarith
    by_cases hk0:k0∈fIcc (-(K₀:ℤ)) K₀
    ·rw[Finset.sum_eq_single k0 (λ k _ hne=>uh k hne) (λ h=>absurd hk0 h)]
     dsimp only [q5];split_ifs
     ·exact le_rfl
     ·rw[nZ];exact nN _
    ·rw[fSZ (λ k hk=>uh k (λ heq=>hk0 (heq ▸ hk))),nZ]
     exact nN _
  ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x=0:=λ k _=>by
    dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
   rw[fSZ h0,nZ];exact nN _
 have hh:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 vl) (hHk2:∀ k s,MemLp (q5 H k s) 2 vl) (K₀:ℕ) (s:ℝ),‖q6 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x)‖≤‖q6 (H s)‖:=λ H hH2 hHk2 K₀ s=>by
  have p2:MemLp (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x) 2 vl:=
   memLp_finset_sum _ λ k _=>hHk2 k s
  have hsq:‖q6 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x)‖^2≤‖q6 (H s)‖^2:=by
   rw[w6 p2,w6 (hH2 s)]
   exact iMo p2.norm.integrable_sq (hH2 s).norm.integrable_sq λ x =>
    pLP (nN _) (pv H K₀ s x) 2
  nlinarith [nN (q6 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x)),nN (q6 (H s))]
 have hg:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 vl) (hH65:∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) (hHk2:∀ k s,MemLp (q5 H k s) 2 vl) (s:ℝ),Tendsto (λ K₀:ℕ=>q6 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x)) atTop (𝓝 (q6 (H s))):=by
  intro H hH2 hH65 hHk2 s;let HK:ℕ→R3→ℂ:=λ K₀ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x;set cH:ℝ:=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ);rw[tendsto_iff_norm_sub_tendsto_zero]
  by_cases hcs:0<cH
  ·have hsq:∀ K₀:ℕ,‖q6 (HK K₀)-q6 (H s)‖^2=∫ x:R3,‖HK K₀ x-H s x‖^2:=λ K₀=>by
    have p2:MemLp (HK K₀) 2 vl:=memLp_finset_sum _ λ k _=>hHk2 k s;have p1:MemLp (λ x=>HK K₀ x-H s x) 2 vl:=p2.sub (hH2 s)
    have heq:q6 (HK K₀)-q6 (H s)=q6 (λ x=>HK K₀ x-H s x):=by
     apply Lp.ext;filter_upwards [Lp.coeFn_sub (q6 (HK K₀)) (q6 (H s)),qm p2,qm (hH2 s),qm p1] with x h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4]
    rw[heq,w6 p1]
   have u6:Tendsto (λ K₀:ℕ=>∫ x:R3,‖HK K₀ x-H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw[h0]
    refine tDOM (λ x=>4*‖H s x‖^2) (λ K₀=>((memLp_finset_sum _ λ k _=>hHk2 k s).sub (hH2 s)).norm.integrable_sq.aestronglyMeasurable) ((hH2 s).norm.integrable_sq.const_mul 4) (λ K₀=>oF λ x=>by
      rw[rN (sN _)];have hle:‖HK K₀ x-H s x‖≤2*‖H s x‖:=(nS _ _).trans (by linarith [pv H K₀ s x]);nlinarith [pLP (nN _) hle 2])
     (oF λ x=>?_)
    by_cases hfx:H s x=0
    ·refine tendsto_const_nhds.congr λ K₀=>?_
     have h0':HK K₀ x=0:=fSZ λ k _=>by dsimp only [q5];split_ifs <;> [exact hfx;rfl]
     simp[h0',hfx]
    ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
     set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/cH));refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k0.natAbs,λ K₀ hK₀=>?_⟩);have u9:k0∈fIcc (-(K₀:ℤ)) K₀:=by rw[Finset.mem_Icc];omega
     have uk:(2:ℝ)^k0*cH≤‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) (Int.floor_le (Real.logb 2 (‖H s x‖/cH)))
      rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos hy hcs)] at this;exact (le_div_iff₀ hcs).mp this
     have uj:‖H s x‖<(2:ℝ)^(k0+1)*cH:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/cH)))
      rw[Real.rpow_logb (by norm_num) (by norm_num) (div_pos hy hcs),← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     have v7:HK K₀ x=H s x:=by
      dsimp only [HK];rw[Finset.sum_eq_single k0]
      ·dsimp only [q5];rw[if_pos ⟨hcs,uk,uj⟩]
      ·intro k _ hne
       dsimp only [q5];rw[if_neg];rintro ⟨_,h1,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hlt)) hcs.le
        linarith
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hgt)) hcs.le
        linarith
      ·intro h;exact absurd u9 h
     simp[v7]
   have ui:=(Real.continuous_sqrt.tendsto 0).comp u6;rw[Real.sqrt_zero] at ui;exact ui.congr λ K₀=>by dsimp only [Function.comp_apply];rw[← hsq K₀,rSqS (nN _)]
  ·have hc0:∫ x:R3,‖H s x‖^(6/5:ℝ)=0:=by
    have hnn:0≤∫ x:R3,‖H s x‖^(6/5:ℝ):=iN λ _=>rNN (nN _) _
    by_contra hne
    exact hcs (rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hne)) _)
   have x7:H s =ᵐ[vl] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (λ _=>rNN (nN _) _) (hH65 s)).mp hc0;filter_upwards [h] with x hx;simp only[Pi.zero_apply] at hx ⊢
    by_contra hne
    exact (rpow_pos_of_pos (norm_pos_iff.mpr hne) (6/5:ℝ)).ne' hx
   have hH0:q6 (H s)=0:=by
    apply Lp.ext;filter_upwards [qm (hH2 s),x7,Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x h1 h2 h3;rw[h1,h2,h3]
   have x8:∀ K₀,q6 (HK K₀)=0:=λ K₀=>by
    have h0:HK K₀=0:=by ext x;exact fSZ λ k _=>by dsimp only [q5];rw[if_neg (λ h=>hcs h.1)]
    rw[h0,wt]
   have vy:(λ K₀:ℕ=>‖q6 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 H k s x)-q6 (H s)‖) = λ _=>0:=funext λ K₀=>by change ‖q6 (HK K₀)-q6 (H s)‖=0;rw[x8 K₀,hH0,sub_self,nZ]
   rw[vy];exact tendsto_const_nhds
 have pa:∀ K₀ s,‖q6 (FK K₀ s)‖≤‖q6 (F s)‖:=hh F hF2 (λ k s=>(hFp k).2.1 s);have p7:∀ K₀ t,‖q6 (GK K₀ t)‖≤‖q6 (G t)‖:=hh G hG2 (λ m t=>(hGp m).2.1 t)
 have p9:∀ s:ℝ,Tendsto (λ K₀=>q6 (FK K₀ s)) atTop (𝓝 (q6 (F s))):=
  hg F hF2 hF65 (λ k s=>(hFp k).2.1 s)
 have p6:∀ t:ℝ,Tendsto (λ K₀=>q6 (GK K₀ t)) atTop (𝓝 (q6 (G t))):=
  hg G hG2 hG65 (λ m t=>(hGp m).2.1 t)
 let hq:Set (ℝ × ℝ):={z | z.1∈Icc a b∧z.2∈Ioo a z.1}
 have pj:MsS hq:=
  (mIcc.preimage mFst).inter
   ((mLt mC mSnd).inter (mLt mSnd mFst))
 have ut:Tendsto (λ K₀:ℕ=>∫ z:ℝ × ℝ,hq.indicator (ΦK K₀) z ∂(vl.prod vl))
   atTop (𝓝 (∫ z:ℝ × ℝ,hq.indicator Φfull z ∂(vl.prod vl))):=by
  refine tDOM (λ z=>‖q6 (G z.1)‖*‖q6 (F z.2)‖) (λ K₀=>?_) (hGL1.mul_prod hFL1) (λ K₀=>oF λ z=>?_) (oF λ z=>?_)
  ·have v9:ASM (λ s=>q6 (FK K₀ s)) vl:=by
    have heq:(λ s=>q6 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 F k s):=funext (hc K₀);rw[heq];exact (iFS _ λ k _=>(hFp k).2.2.1).aestronglyMeasurable
   have v8:ASM (λ t=>q6 (GK K₀ t)) vl:=by
    have heq:(λ t=>q6 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 G m t):=funext (h9 K₀);rw[heq];exact (iFS _ λ m _=>(hGp m).2.2.1).aestronglyMeasurable
   exact (AEStronglyMeasurable.inner (q1 v9).comp_snd (q1 v8).comp_fst).indicator pj
  ·by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     ‖ΦK K₀ z‖
      ≤ ‖q0 (-z.2) (q6 (FK K₀ z.2))‖*‖q0 (-z.1) (q6 (GK K₀ z.1))‖:=nILN _ _
     _=‖q6 (GK K₀ z.1)‖*‖q6 (FK K₀ z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
     _≤‖q6 (G z.1)‖*‖q6 (F z.2)‖:=
       mul_le_mul (p7 K₀ z.1) (pa K₀ z.2) (nN _) (nN _)
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  ·by_cases hz:z∈hq
   ·simp only[iM hz,ΦK,Φfull]
    have h1:Tendsto (λ K₀=>q0 (-z.2) (q6 (FK K₀ z.2))) atTop (𝓝 (q0 (-z.2) (q6 (F z.2)))):=
     ((q0 (-z.2)).continuous.tendsto _).comp (p9 z.2)
    have h2:Tendsto (λ K₀=>q0 (-z.1) (q6 (GK K₀ z.1))) atTop (𝓝 (q0 (-z.1) (q6 (G z.1)))):=
     ((q0 (-z.1)).continuous.tendsto _).comp (p6 z.1)
    exact h1.inner h2
   ·simp[iNM hz]
 have hr:∀ (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → ∫ z:ℝ × ℝ,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl) =
   ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
  intro P Q hP hQ
  have pl:Integrable (λ z:ℝ × ℝ =>
    hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q1 hP.aestronglyMeasurable).comp_snd (q1 hQ.aestronglyMeasurable).comp_fst).indicator pj;refine (hQ.norm.mul_prod hP.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     _≤‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  rw[integral_prod _ pl,← iInd mIcc];congr 1;ext t
  by_cases ht:t∈Icc a b
  ·rw[iM ht,← iInd mIoo]
   congr 1;ext s;simp only[indicator,hq,mem_setOf_eq,ht,true_and]
  ·rw[iNM ht]
   have h0:∀ s,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) (t,s)=0:=λ s=>by
    rw[iNM];intro h;exact ht h.1
   simp[h0]
 rw[← hr (λ s=>q6 (F s)) (λ t=>q6 (G t)) p8 p5];refine le_of_tendsto ut.norm (oF λ K₀=>?_)
 have hn:Integrable (λ s=>q6 (FK K₀ s)) vl:=by
  have heq:(λ s=>q6 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 F k s):=funext (hc K₀);rw[heq];exact iFS _ λ k _=>(hFp k).2.2.1
 have hl:Integrable (λ t=>q6 (GK K₀ t)) vl:=by
  have heq:(λ t=>q6 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q6 (q5 G m t):=funext (h9 K₀);rw[heq];exact iFS _ λ m _=>(hGp m).2.2.1
 rw[hr _ _ hn hl];exact uq K₀
lemma zx:
  ∃ C_D > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F:ℝ→R3→ℂ),Msb (uncurry F) → (∀ s∉Icc a b,F s=0) → (∀ s,MemLp (F s) 2 vl) → Integrable (λ s=>‖q6 (F s)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl → ‖∫ s in Icc a b,q0 (-s) (q6 (F s))‖^2 ≤
    C_D*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=wz;refine ⟨2*C_KT,by positivity,λ a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩
 have h5:Integrable (λ s=>q6 (F s)) vl:=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h6:IgO (λ s=>q0 (-s) (q6 (F s))) (Icc a b) vl:=
  qh h5.integrableOn
 set V:L2R3:=∫ s in Icc a b,q0 (-s) (q6 (F s))
 have hi:(‖V‖^2:ℝ) = (∫ t in Icc a b,∫ s in Icc a b,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (F t))⟫_ℂ).re:=by
  have h1:(‖V‖^2:ℝ)=(⟪V,V⟫_ℂ).re:=by rw[inner_self_eq_norm_sq_to_K];norm_cast
  rw[h1];congr 1
  have h2:⟪V,V⟫_ℂ=∫ t in Icc a b,⟪V,q0 (-t) (q6 (F t))⟫_ℂ:=
   ((innerSL ℂ V).integral_comp_comm h6).symm
  rw[h2];refine sICF mIcc λ t _=>?_
  let L:L2R3 →L[ℝ] ℂ:=
   {toLinearMap:=
     {toFun:=λ v=>⟪v,q0 (-t) (q6 (F t))⟫_ℂ
      map_add':=λ v w=>inner_add_left v w _
      map_smul':=λ r v=>by
       simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q0 (-t) (q6 (F t))⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (q6 (F t))⟫_ℂ;rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  exact (L.integral_comp_comm h6).symm
 let Φ:ℝ × ℝ→ℂ:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (F z.1))⟫_ℂ
 have hΦ_int:IgO Φ (Icc a b ×ˢ Icc a b) (vl.prod vl):=by
  have hsm:ASM Φ ((vl.prod vl).restrict (Icc a b ×ˢ Icc a b)):=
   (AEStronglyMeasurable.inner
    (q1 h5.aestronglyMeasurable).comp_snd
    (q1 h5.aestronglyMeasurable).comp_fst).restrict
  refine (hFL1.mul_prod hFL1).integrableOn.mono' hsm (oF λ z=>?_)
  calc
   ‖Φ z‖≤‖q0 (-z.2) (q6 (F z.2))‖*‖q0 (-z.1) (q6 (F z.1))‖:=nILN _ _
   _=‖q6 (F z.1)‖*‖q6 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
 have hd:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) = (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)) +sR (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
  have h9:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) =
    ∫ z in Icc a b ×ˢ Icc a b,Φ z ∂(vl.prod vl):=by
   exact (setIntegral_prod Φ hΦ_int).symm
  let T1:Set (ℝ × ℝ):={z | z.1∈Icc a b∧z.2∈Ioo a z.1};let T2:Set (ℝ × ℝ):={z | z.2∈Icc a b∧z.1∈Ioo a z.2}
  have h7:MsS T1:=
   (mIcc.preimage mFst).inter
    ((mLt mC mSnd).inter (mLt mSnd mFst))
  have ha:MsS T2:=
   (mIcc.preimage mSnd).inter
    ((mLt mC mFst).inter (mLt mFst mSnd))
  have hf:Disjoint T1 T2:=disjoint_left.mpr λ z h1 h2=>by linarith [h1.2.2,h2.2.2]
  have h3:T1 ⊆ Icc a b ×ˢ Icc a b:=λ z hz=>⟨hz.1,hz.2.1.le,hz.2.2.le.trans hz.1.2⟩;have h4:T2 ⊆ Icc a b ×ˢ Icc a b:=λ z hz=>⟨⟨hz.2.1.le,hz.2.2.le.trans hz.1.2⟩,hz.1⟩
  have h8:(vl.prod vl) ((Icc a b ×ˢ Icc a b) \ (T1 ∪ T2))=0:=by
   have hj:(Icc a b ×ˢ Icc a b) \ (T1 ∪ T2) ⊆ ({z:ℝ × ℝ | z.1=z.2} ∪ {z:ℝ × ℝ | z.1=a} ∪ {z:ℝ × ℝ | z.2=a}):=by
    intro z ⟨hz,hnot⟩;simp only[mem_union,mem_setOf_eq]
    by_contra hall;push_neg at hall
    rcases hall with ⟨⟨hne,h1a⟩,h2a⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
    ·exact hnot (Or.inr ⟨hz.2,lt_of_le_of_ne hz.1.1 (Ne.symm h1a),hlt⟩)
    ·exact hnot (Or.inl ⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm h2a),hgt⟩)
   refine measure_mono_null hj (measure_union_null (measure_union_null ?_ ?_) ?_)
   ·have hm:MsS {z:ℝ × ℝ | z.1=z.2}:=isClosed_eq cFst cSnd |>.measurableSet
    rw[Measure.prod_apply hm]
    have h0:∀ t:ℝ,vl (Prod.mk t ⁻¹' {z:ℝ × ℝ | z.1=z.2})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.1=z.2}={t}:=by ext s;simp[eq_comm]
     rw[this];simp
    simp[h0]
   ·have hm:MsS {z:ℝ × ℝ | z.1=a}:=isClosed_eq cFst cC |>.measurableSet
    rw[Measure.prod_apply_symm hm]
    have h0:∀ s:ℝ,vl ((λ t=>(t,s)) ⁻¹' {z:ℝ × ℝ | z.1=a})=0:=λ s=>by
     have:(λ t=>(t,s)) ⁻¹' {z:ℝ × ℝ | z.1=a}={a}:=by ext t;simp
     rw[this];simp
    simp[h0]
   ·have hm:MsS {z:ℝ × ℝ | z.2=a}:=isClosed_eq cSnd cC |>.measurableSet
    rw[Measure.prod_apply hm]
    have h0:∀ t:ℝ,vl (Prod.mk t ⁻¹' {z:ℝ × ℝ | z.2=a})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:ℝ × ℝ | z.2=a}={a}:=by ext s;simp
     rw[this];simp
    simp[h0]
  have hc:(Icc a b ×ˢ Icc a b:Set (ℝ × ℝ)) =ᵐ[vl.prod vl] ((T1 ∪ T2:Set (ℝ × ℝ))):=by
   refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_,h8⟩)
   have h0:(T1 ∪ T2) \ (Icc a b ×ˢ Icc a b)=∅:=
    Set.diff_eq_empty.mpr (Set.union_subset h3 h4)
   rw[h0,measure_empty]
  have hb:∫ z in T1,Φ z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s):=by
   rw[← iInd h7,integral_prod _ (hΦ_int.mono_set h3 |> λ h=>(iiIff h7).mpr h),← iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,← iInd mIoo]
    congr 1;ext s;simp only[indicator,T1,mem_setOf_eq,ht,true_and]
   ·rw[iNM ht]
    have h0:∀ s,T1.indicator Φ (t,s)=0:=λ s=>by
     rw[iNM];intro h;exact ht h.1
    simp[h0]
  have he:∫ z in T2,Φ z ∂(vl.prod vl)=sR (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
   have hg:sR (∫ z in T1,Φ z ∂(vl.prod vl)) =
     ∫ z in T1,sR (Φ z) ∂(vl.prod vl):=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hΦ_int.mono_set h3)).symm
   rw[← hb,hg,← iInd ha,← iInd h7];rw[integral_prod_symm _ ((iiIff ha).mpr (hΦ_int.mono_set h4)),integral_prod _ ((iiIff h7).mpr (show IgO (λ z=>sR (Φ z)) T1 (vl.prod vl) from Complex.conjCLE.toContinuousLinearMap.integrable_comp (hΦ_int.mono_set h3)))];congr 1;ext s;congr 1;ext t;simp only[indicator,T1,T2,mem_setOf_eq]
   by_cases h:s∈Icc a b∧t∈Ioo a s
   ·rw[if_pos h,if_pos h];dsimp only [Φ];rw[inner_conj_symm]
   ·rw[if_neg h,if_neg h]
  rw[h9,setIntegral_congr_set hc,setIntegral_union hf ha (hΦ_int.mono_set h3) (hΦ_int.mono_set h4),hb,he]
 rw[hi,hd];set Z:ℂ:=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s);have hre:(Z+sR Z).re=2*Z.re:=by simp;ring
 rw[hre];have hh:=hbil a b hab F F hFm hFm hFsupp hFsupp hF2 hF2 hFL1 hFL1 hF65 hF65 hF65_L2 hF65_L2
 have hnn:0≤∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=
  sIN mIcc λ _ _=>rNN (iN λ _=>rNN (nN _) _) _
 calc
  2*Z.re≤2*‖Z‖:=mL (Complex.re_le_norm Z) (by norm_num)
  _≤2*(C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *
      √(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ))):=
    mL hh (by norm_num)
  _=(2*C_KT)*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by rw[mul_assoc C_KT,Real.mul_self_sqrt hnn];ring
lemma wE {a b M_bd:ℝ} (hab:a≤b) (hM:0≤M_bd)
  {v:ℝ→R3→ℂ} (hv_m:Msb (uncurry v))
  (hdual:∀ (G:ℝ→R3→ℂ),Msb (uncurry G) → (∀ t∉Icc a b,G t=0) → (∀ t,MemLp (G t) 2 vl) → Integrable (λ t=>‖q6 (G t)‖) vl → (∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl) → Integrable (λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) vl → (∀ t∈Icc a b,Integrable (λ x:R3=>sR (v t x)*G t x) vl) → (∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) ≤
    M_bd*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ))):
  ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ) ≤
   eR (M_bd^2):=by
 have p0:∀ (R N:ℕ) (k:ℕ),
   let Rn:ℝ:=(R:ℝ)+1;let Nn:ℝ:=(N:ℝ)+1;let ε:ℝ:=((k:ℝ)+1)⁻¹;let vMN:ℝ→R3→ℂ:=λ t x=>if ‖x‖≤Rn∧‖v t x‖≤Nn then v t x else 0;let A:ℝ→ℝ:=λ t=>(∫ x:R3,‖vMN t x‖^6)^(1/3:ℝ)
   ∫ t in Icc a b,(if ε≤A t then A t else 0)≤M_bd^2:=by
  intro R N k Rn Nn ε vMN A;have hRn:0<Rn:=by positivity
  have hNn:0<Nn:=by positivity
  have hε:0<ε:=by positivity
  let ha:Set (ℝ × R3):={p | ‖p.2‖≤Rn∧‖v p.1 p.2‖≤Nn}
  have h9:MsS ha:=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have h6:Msb (uncurry vMN):=by
   have heq:uncurry vMN=ha.indicator (uncurry v):=by ext ⟨t,x⟩;simp[vMN,ha,indicator]
   rw[heq];exact hv_m.indicator h9
  have hd:Msb A:=
   (((cN.measurable.comp h6).pow_const 6).stronglyMeasurable.integral_prod_right.measurable).pow_const (1/3:ℝ)
  have h3:∀ t,0≤A t:=λ t=>rNN (iN λ _=>pNN (nN _) 6) _
  have pf:∀ t,A t≤(Nn^6*(vl (closedBall (0:R3) Rn)).toReal)^(1/3:ℝ):=λ t=>by
   refine rLP (iN λ _=>pNN (nN _) 6) ?_ (by norm_num)
   have h5:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>Nn^6) x) vl:=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   have p3:Integrable (λ x:R3=>‖vMN t x‖^6) vl:=
    h5.mono' ((cN.measurable.comp (h6.comp (mC.prodMk mId))).pow_const 6).aestronglyMeasurable
     (oF λ x=>by
      rw[rN (pNN (nN _) 6)]
      by_cases hx:‖x‖≤Rn
      ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
       rw[iM hxb];dsimp only [vMN];split_ifs with h
       ·exact pLP (nN _) h.2 6
       ·rw[nZ,zero_pow (by norm_num)];positivity
      ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
       rw[iNM hxb];dsimp only [vMN];rw[if_neg (λ h=>hx h.1),nZ,zero_pow (by norm_num)])
   calc
    ∫ x:R3,‖vMN t x‖^6
     ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (λ _=>Nn^6) x:=
      iMo p3 h5 λ x=>by
       by_cases hx:‖x‖≤Rn
       ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
        rw[iM hxb];dsimp only [vMN]
        split_ifs with h
        ·exact pLP (nN _) h.2 6
        ·rw[nZ,zero_pow (by norm_num)];positivity
       ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
        rw[iNM hxb];dsimp only [vMN]
        rw[if_neg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
    _=Nn^6*(vl (closedBall (0:R3) Rn)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mul_comm]
  let Eε:Set ℝ:={t | t∈Icc a b∧ε≤A t};have hEε_m:MsS Eε:=mIcc.inter (mLe mC hd)
  let G:ℝ→R3→ℂ:=λ t x =>
   if t∈Eε then ((A t^(-2:ℝ)*‖vMN t x‖^4:ℝ):ℂ)*vMN t x else 0
  have ho:Msb (uncurry G):=by
   have heq:uncurry G=(Eε ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>((A p.1^(-2:ℝ)*‖vMN p.1 p.2‖^4:ℝ):ℂ)*vMN p.1 p.2):=by
    ext ⟨t,x⟩;simp[G,indicator]
   rw[heq];refine Measurable.indicator ?_ (hEε_m.prod MeasurableSet.univ);exact (cOR.measurable.comp (((hd.comp mFst).pow_const (-2:ℝ)).mul ((cN.measurable.comp h6).pow_const 4))).mul h6
  have he:∀ t∉Icc a b,G t=0:=λ t ht=>by
   ext x;dsimp only [G];rw[if_neg (λ h=>ht h.1)];rfl
  have hf:∀ t x,‖G t x‖ ≤ if t∈Icc a b∧‖x‖≤Rn then ε^(-2:ℝ)*Nn^5 else 0:=λ t x=>by
   dsimp only [G]
   by_cases hte:t∈Eε
   ·rw[if_pos hte]
    by_cases hx:‖x‖≤Rn
    ·rw[if_pos ⟨hte.1,hx⟩]
     have p6:A t^(-2:ℝ)≤ε^(-2:ℝ):=
      rpow_le_rpow_of_nonpos hε hte.2 (by norm_num)
     have p7:‖vMN t x‖≤Nn:=by
      dsimp only [vMN];split_ifs with h
      ·exact h.2
      ·rw[nZ];exact hNn.le
     rw[nM,cNR,rN (mN (rNN (h3 t) _) (pNN (nN _) 4))]
     calc
      A t^(-2:ℝ)*‖vMN t x‖^4*‖vMN t x‖
       = A t^(-2:ℝ)*‖vMN t x‖^5:=by ring
      _≤ε^(-2:ℝ)*Nn^5:=mul_le_mul p6 (pLP (nN _) p7 5) (by positivity) (by positivity)
    ·rw[if_neg (λ h=>hx h.2)]
     have h0:vMN t x=0:=by dsimp only [vMN];rw[if_neg (λ h=>hx h.1)]
     simp[h0]
   ·rw[if_neg hte,nZ];split_ifs
    ·positivity
    ·exact le_rfl
  have h8:∀ t,MemLp (G t) 2 vl:=λ t=>by
   have hm:ASM (G t) vl:=
    (ho.comp (mC.prodMk mId)).aestronglyMeasurable
   have h5:MemLp (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>(ε^(-2:ℝ)*Nn^5:ℝ)) x) 2 vl:=by
    rw[memLp_indicator_iff_restrict mCB]
    haveI:IsFiniteMeasure (vl.restrict (closedBall (0:R3) Rn)):=⟨by rw[Measure.restrict_apply_univ];exact measure_closedBall_lt_top⟩
    exact memLp_const _
   refine h5.mono hm (oF λ x=>?_);have h1:=hf t x
   by_cases hx:‖x‖≤Rn
   ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iM hxb,rN (by positivity)];refine h1.trans ?_;split_ifs
    ·exact le_rfl
    ·positivity
   ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iNM hxb,nZ];refine h1.trans ?_;rw[if_neg (λ h=>hx h.2)]
  have pc:Integrable (λ t=>‖q6 (G t)‖) vl:=by
   have hsm:ASM (λ t=>‖q6 (G t)‖) vl:=(q7 ho h8).norm.aestronglyMeasurable;set C_g:=√((ε^(-2:ℝ)*Nn^5)^2*(vl (closedBall (0:R3) Rn)).toReal)
   have h5:Integrable (λ t=>(Icc a b).indicator (λ _=>C_g) t) vl:=
    (iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne))
   refine h5.mono' hsm (oF λ t=>?_);rw[rN (nN _)]
   by_cases ht:t∈Icc a b
   ·rw[iM ht]
    have hsq:‖q6 (G t)‖^2≤(ε^(-2:ℝ)*Nn^5)^2*(vl (closedBall (0:R3) Rn)).toReal:=by
     rw[w6 (h8 t)]
     have p9:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>(ε^(-2:ℝ)*Nn^5)^2) x) vl:=
      (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
     calc
      ∫ x:R3,‖G t x‖^2
       ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (λ _=>(ε^(-2:ℝ)*Nn^5)^2) x:=
        iMo (h8 t).norm.integrable_sq p9 λ x=>by
         have h1:=hf t x
         by_cases hx:‖x‖≤Rn
         ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
          rw[iM hxb];rw[if_pos ⟨ht,hx⟩] at h1
          exact pLP (nN _) h1 2
         ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
          rw[iNM hxb];rw[if_neg (λ h=>hx h.2)] at h1
          have:‖G t x‖=0:=le_antisymm h1 (nN _)
          rw[this];norm_num
      _=(ε^(-2:ℝ)*Nn^5)^2*(vl (closedBall (0:R3) Rn)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mul_comm]
    calc
     ‖q6 (G t)‖=√(‖q6 (G t)‖^2):=(rSqS (nN _)).symm
     _≤C_g:=rSqL hsq
   ·rw[iNM ht,he t ht,wt,nZ]
  have pd:∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl:=λ t=>by
   have hm:ASM (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl:=
    ((cN.measurable.comp (ho.comp (mC.prodMk mId))).pow_const (6/5:ℝ)).aestronglyMeasurable
   have h5:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>(ε^(-2:ℝ)*Nn^5)^(6/5:ℝ)) x) vl:=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine h5.mono' hm (oF λ x=>?_);rw[rN (rNN (nN _) _)];have h1:=hf t x
   by_cases hx:‖x‖≤Rn
   ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iM hxb];have h1':‖G t x‖≤ε^(-2:ℝ)*Nn^5:=h1.trans (by split_ifs <;> [exact le_rfl;positivity]);exact rLP (nN _) h1' (by norm_num)
   ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iNM hxb];rw[if_neg (λ h=>hx h.2)] at h1
    have:‖G t x‖=0:=le_antisymm h1 (nN _)
    rw[this,rZR (by norm_num)]
  have h7:∀ t,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)=if t∈Eε then A t else 0:=λ t=>by
   by_cases hte:t∈Eε
   ·rw[if_pos hte]
    have h4:0<A t:=lt_of_lt_of_le hε hte.2
    have hpt:∀ x,‖G t x‖^(6/5:ℝ)=A t^(-(12/5:ℝ))*‖vMN t x‖^6:=λ x=>by
     dsimp only [G];rw[if_pos hte,nM,cNR,rN (mN (rNN (h3 t) _) (pNN (nN _) 4)),mul_assoc,show ‖vMN t x‖^4*‖vMN t x‖=‖vMN t x‖^5 by ring,mul_rpow (rNN (h3 t) _) (pNN (nN _) 5),← rpow_mul (h3 t),← rpow_natCast ‖vMN t x‖ 5,← rpow_mul (nN _)]
     norm_num [rpow_natCast]
    simp_rw [hpt];rw[iCM];have hA3:∫ x:R3,‖vMN t x‖^6=A t^(3:ℝ):=by dsimp only [A];rw[← rpow_mul (iN λ _=>pNN (nN _) 6)];norm_num
    rw[hA3,← rpow_add h4,← rpow_mul h4.le];norm_num
   ·rw[if_neg hte]
    have h0:∀ x,‖G t x‖^(6/5:ℝ)=0:=λ x=>by
     dsimp only [G];rw[if_neg hte,nZ,rZR (by norm_num)]
    simp[h0,rZR (by norm_num:(5/3:ℝ)≠0)]
  have hp:Integrable (λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) vl:=by
   simp_rw [h7]
   have h5:Integrable (λ t=>(Icc a b).indicator (λ _=>(Nn^6*(vl (closedBall (0:R3) Rn)).toReal)^(1/3:ℝ)) t) vl:=
    (iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne))
   refine h5.mono' ((hd.ite hEε_m mC).aestronglyMeasurable) (oF λ t=>?_)
   by_cases hte:t∈Eε
   ·rw[if_pos hte,iM hte.1,rN (h3 t)]
    exact pf t
   ·rw[if_neg hte,nZ];by_cases ht:t∈Icc a b
    ·rw[iM ht];positivity
    ·rw[iNM ht]
  have hg:∀ t∈Icc a b,Integrable (λ x:R3=>sR (v t x)*G t x) vl:=λ t ht=>by
   have hm:ASM (λ x:R3=>sR (v t x)*G t x) vl:=
    ((cCC.measurable.comp (hv_m.comp (mC.prodMk mId))).mul
     (ho.comp (mC.prodMk mId))).aestronglyMeasurable
   have h5:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>Nn*(ε^(-2:ℝ)*Nn^5)) x) vl:=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine h5.mono' hm (oF λ x=>?_);rw[nM,RCLike.norm_conj]
   by_cases hte:t∈Eε
   ·by_cases hxv:‖x‖≤Rn∧‖v t x‖≤Nn
    ·have hxb:x∈closedBall (0:R3) Rn:=mem_closedBall.mpr (by rw[dZR];exact hxv.1)
     rw[iM hxb];have h1:=hf t x;rw[if_pos ⟨ht,hxv.1⟩] at h1;exact mul_le_mul hxv.2 h1 (nN _) hNn.le
    ·have h0:G t x=0:=by dsimp only [G,vMN];rw[if_pos hte,if_neg hxv,mul_zero]
     rw[h0,nZ,mul_zero];by_cases hx:x∈closedBall (0:R3) Rn
     ·rw[iM hx];positivity
     ·rw[iNM hx]
   ·have h0:G t x=0:=by dsimp only [G];rw[if_neg hte]
    rw[h0,nZ,mul_zero];by_cases hx:x∈closedBall (0:R3) Rn
    ·rw[iM hx];positivity
    ·rw[iNM hx]
  have hj:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re)=if ε≤A t then A t else 0:=λ t ht=>by
   by_cases hεA:ε≤A t
   ·have hte:t∈Eε:=⟨ht,hεA⟩
    rw[if_pos hεA];have h4:0<A t:=lt_of_lt_of_le hε hεA
    have hpt:∀ x,(sR (v t x)*G t x).re=A t^(-2:ℝ)*‖vMN t x‖^6:=λ x=>by
     dsimp only [G];rw[if_pos hte]
     by_cases hxv:‖x‖≤Rn∧‖v t x‖≤Nn
     ·have hh:vMN t x=v t x:=by dsimp only [vMN];rw[if_pos hxv]
      rw[hh];have pg:sR (v t x)*(((A t^(-2:ℝ)*‖v t x‖^4:ℝ):ℂ)*v t x) = ((A t^(-2:ℝ)*‖v t x‖^4:ℝ):ℂ)*(sR (v t x)*v t x):=by ring
      rw[pg,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re];ring
     ·have hh:vMN t x=0:=by dsimp only [vMN];rw[if_neg hxv]
      simp[hh]
    simp_rw [hpt];rw[iCM];have hA3:∫ x:R3,‖vMN t x‖^6=A t^(3:ℝ):=by dsimp only [A];rw[← rpow_mul (iN λ _=>pNN (nN _) 6)];norm_num
    rw[hA3,← rpow_add h4];norm_num
   ·have hte:t∉Eε:=λ h=>hεA h.2
    rw[if_neg hεA];have h0:∀ x,(sR (v t x)*G t x).re=0:=λ x=>by dsimp only [G];rw[if_neg hte,mul_zero,Complex.zero_re]
    simp[h0]
  have hdu:=hdual G ho he h8 pc pd hp hg
  have hv:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) =
    ∫ t in Icc a b,(if ε≤A t then A t else 0):=
   sICF mIcc hj
  have hr:(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) =
    ∫ t in Icc a b,(if ε≤A t then A t else 0):=by
   refine sICF mIcc λ t ht=>?_;rw[h7 t]
   by_cases hεA:ε≤A t
   ·rw[if_pos ⟨ht,hεA⟩,if_pos hεA]
   ·rw[if_neg (λ h=>hεA h.2),if_neg hεA]
  rw[hv,hr] at hdu;set hb:=∫ t in Icc a b,(if ε≤A t then A t else 0);have hl:0≤hb:=sIN mIcc λ t _=>by split_ifs <;> [exact h3 t;exact le_rfl]
  by_cases hI0:hb=0
  ·rw[hI0];exact sN M_bd
  ·have p5:0<hb:=lt_of_le_of_ne hl (Ne.symm hI0)
   have hsq:√hb≤M_bd:=by
    have h1:√hb*√hb≤M_bd*√hb:=by rwa [Real.mul_self_sqrt hl]
    exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr p5)
   calc
    hb=(√hb)^2:=(Real.sq_sqrt hl).symm
    _≤M_bd^2:=pLP (rSqN _) hsq 2
 have hi:∀ R N:ℕ,
   let Rn:ℝ:=(R:ℝ)+1;let Nn:ℝ:=(N:ℝ)+1;let vMN:ℝ→R3→ℂ:=λ t x=>if ‖x‖≤Rn∧‖v t x‖≤Nn then v t x else 0
   ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖vMN t x‖^6))^(1/3:ℝ)≤eR (M_bd^2):=by
  intro R N Rn Nn vMN;let A:ℝ→ℝ:=λ t=>(∫ x:R3,‖vMN t x‖^6)^(1/3:ℝ);let ha:Set (ℝ × R3):={p | ‖p.2‖≤Rn∧‖v p.1 p.2‖≤Nn}
  have h9:MsS ha:=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have h6:Msb (uncurry vMN):=by
   have heq:uncurry vMN=ha.indicator (uncurry v):=by ext ⟨t,x⟩;simp[vMN,ha,indicator]
   rw[heq];exact hv_m.indicator h9
  have hd:Msb A:=
   (((cN.measurable.comp h6).pow_const 6).stronglyMeasurable.integral_prod_right.measurable).pow_const (1/3:ℝ)
  have h3:∀ t,0≤A t:=λ t=>rNN (iN λ _=>pNN (nN _) 6) _
  have hc:∀ t,Integrable (λ x:R3=>‖vMN t x‖^6) vl:=λ t=>by
   have h5:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>Nn^6) x) vl:=
    (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   refine h5.mono' ((cN.measurable.comp (h6.comp (mC.prodMk mId))).pow_const 6).aestronglyMeasurable (oF λ x=>?_);rw[rN (pNN (nN _) 6)]
   by_cases hx:‖x‖≤Rn
   ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iM hxb];dsimp only [vMN];split_ifs with h
    ·exact pLP (nN _) h.2 6
    ·rw[nZ,zero_pow (by norm_num)];positivity
   ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
    rw[iNM hxb];dsimp only [vMN];rw[if_neg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
  have pe:∀ t,(∫⁻ x:R3,eR (‖vMN t x‖^6))^(1/3:ℝ)=eR (A t):=λ t=>by
   rw[← eFi (hc t) (oF λ _=>pNN (nN _) 6),eRp (iN λ _=>pNN (nN _) 6) (by norm_num)]
  simp_rw [pe];let f:ℕ→ℝ→ℝ≥0∞:=λ k t=>eR (if ((k:ℝ)+1)⁻¹≤A t then A t else 0)
  have pk:∀ k,Msb (f k):=λ k =>
   eOR.measurable.comp (hd.ite (mLe mC hd) mC)
  have hz:Monotone f:=λ k1 k2 hle t=>by
   dsimp only [f];refine eRl ?_
   have ph:((k2:ℝ)+1)⁻¹≤((k1:ℝ)+1)⁻¹:=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
   by_cases h1:((k1:ℝ)+1)⁻¹≤A t
   ·rw[if_pos h1,if_pos (ph.trans h1)]
   ·rw[if_neg h1];split_ifs <;> [exact h3 t;exact le_rfl]
  have hq:(λ t=>eR (A t))=λ t=>⨆ k:ℕ,f k t:=by
   ext t
   by_cases hAt0:A t=0
   ·rw[hAt0,eRz]
    symm;refine le_antisymm (iSup_le λ k=>?_) bot_le;dsimp only [f];rw[hAt0,if_neg (not_le_of_gt (by positivity:(0:ℝ)<((k:ℝ)+1)⁻¹)),eRz]
   ·have h4:0<A t:=lt_of_le_of_ne (h3 t) (Ne.symm hAt0)
    refine le_antisymm ?_ (iSup_le λ k=>eRl (by split_ifs <;> [exact le_rfl;exact h3 t]));obtain ⟨k,hk⟩:=exists_nat_gt (A t)⁻¹
    have p8:((k:ℝ)+1)⁻¹≤A t:=by
     have h1:(A t)⁻¹<(k:ℝ)+1:=by linarith
     exact le_of_lt ((inv_lt_comm₀ h4 (by positivity:(0:ℝ)<(k:ℝ)+1)).mp h1)
    refine le_trans ?_ (le_iSup (λ k=>f k t) k);dsimp only [f];rw[if_pos p8]
  rw[hq,lintegral_iSup pk hz];refine iSup_le λ k=>?_
  have p4:IgO (λ t=>if ((k:ℝ)+1)⁻¹≤A t then A t else 0) (Icc a b) vl:=by
   have pb:∀ t,A t≤(Nn^6*(vl (closedBall (0:R3) Rn)).toReal)^(1/3:ℝ):=λ t=>by
    refine rLP (iN λ _=>pNN (nN _) 6) ?_ (by norm_num)
    have h5:Integrable (λ x:R3=>(closedBall (0:R3) Rn).indicator (λ _=>Nn^6) x) vl:=
     (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
    calc
     ∫ x:R3,‖vMN t x‖^6
      ≤ ∫ x:R3,(closedBall (0:R3) Rn).indicator (λ _=>Nn^6) x:=
       iMo (hc t) h5 λ x=>by
        by_cases hx:‖x‖≤Rn
        ·have hxb:x∈closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
         rw[iM hxb];dsimp only [vMN]
         split_ifs with h <;> [exact pLP (nN _) h.2 6;(rw[nZ,zero_pow (by norm_num)];positivity)]
        ·have hxb:x∉closedBall (0:R3) Rn:=by rwa [mem_closedBall,dZR]
         rw[iNM hxb];dsimp only [vMN];rw[if_neg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
     _=Nn^6*(vl (closedBall (0:R3) Rn)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mul_comm]
   refine (iOC (C:=(Nn^6*(vl (closedBall (0:R3) Rn)).toReal)^(1/3:ℝ)) (hs:=measure_Icc_lt_top.ne)).mono' (hd.ite (mLe mC hd) mC).aestronglyMeasurable (oF λ t=>?_);split_ifs
   ·rw[rN (h3 t)];exact pb t
   ·rw[nZ];positivity
  rw[← eFi p4
   (oF λ t=>by
    change (0:ℝ) ≤ if ((k:ℝ)+1)⁻¹≤A t then A t else 0;split_ifs
    ·exact h3 t
    ·exact le_rfl)]
  exact eRl (p0 R N k)
 let g:ℕ→ℝ→ℝ≥0∞:=λ n t =>
  (∫⁻ x:R3,eR (‖if ‖x‖≤(n:ℝ)+1∧‖v t x‖≤(n:ℝ)+1 then v t x else 0‖^6))^(1/3:ℝ)
 have pj:∀ n,Msb (g n):=λ n=>by
  let Sn:Set (ℝ × R3):={p | ‖p.2‖≤(n:ℝ)+1∧‖v p.1 p.2‖≤(n:ℝ)+1}
  have hSn:MsS Sn:=
   (mLe (cN.measurable.comp mSnd) mC).inter
    (mLe (cN.measurable.comp hv_m) mC)
  have hvn:Msb (λ p:ℝ × R3=>eR (‖Sn.indicator (uncurry v) p‖^6)):=
   eOR.measurable.comp ((cN.measurable.comp (hv_m.indicator hSn)).pow_const 6)
  have heq:g n=λ t=>(∫⁻ x:R3,eR (‖Sn.indicator (uncurry v) (t,x)‖^6))^(1/3:ℝ):=by
   ext t;dsimp only [g];congr 1;refine lC λ x=>?_
   by_cases h1:‖x‖≤(n:ℝ)+1∧‖v t x‖≤(n:ℝ)+1
   ·simp only[Sn,indicator,mem_setOf_eq,uncurry,h1,↓reduceIte]
   ·simp only[Sn,indicator,mem_setOf_eq,uncurry,h1,↓reduceIte]
  rw[heq];exact (Measurable.lintegral_prod_right' hvn).pow_const (1/3:ℝ)
 have hy:Monotone g:=λ n1 n2 hle t=>by
  dsimp only [g];refine ENNReal.rpow_le_rpow (lM λ x=>eRl ?_) (by norm_num);have hle':(n1:ℝ)+1≤(n2:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
  by_cases h1:‖x‖≤(n1:ℝ)+1∧‖v t x‖≤(n1:ℝ)+1
  ·rw[if_pos h1,if_pos ⟨h1.1.trans hle',h1.2.trans hle'⟩]
  ·rw[if_neg h1,nZ,zero_pow (by norm_num)];exact pNN (nN _) 6
 have p2:(λ t=>(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ))=λ t=>⨆ n:ℕ,g n t:=by
  ext t
  let h:ℕ→R3→ℝ≥0∞:=λ n x =>
   eR (‖if ‖x‖≤(n:ℝ)+1∧‖v t x‖≤(n:ℝ)+1 then v t x else 0‖^6)
  have pi:∀ n,Msb (h n):=λ n=>by
   let Sn:Set R3:={x | ‖x‖≤(n:ℝ)+1∧‖v t x‖≤(n:ℝ)+1};have hvt:Msb (v t):=hv_m.comp (mC.prodMk mId)
   have hSn:MsS Sn:=
    (mLe cN.measurable mC).inter
     (mLe (cN.measurable.comp hvt) mC)
   have heq:h n=λ x=>eR (‖Sn.indicator (v t) x‖^6):=by
    ext x
    by_cases h1:‖x‖≤(n:ℝ)+1∧‖v t x‖≤(n:ℝ)+1
    ·simp only[h,Sn,indicator,mem_setOf_eq,h1,↓reduceIte]
    ·simp only[h,Sn,indicator,mem_setOf_eq,h1,↓reduceIte]
   rw[heq];exact eOR.measurable.comp ((cN.measurable.comp (hvt.indicator hSn)).pow_const 6)
  have hw:Monotone h:=λ n1 n2 hle x=>by
   dsimp only [h];refine eRl ?_;have hle':(n1:ℝ)+1≤(n2:ℝ)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
   by_cases h1:‖x‖≤(n1:ℝ)+1∧‖v t x‖≤(n1:ℝ)+1
   ·rw[if_pos h1,if_pos ⟨h1.1.trans hle',h1.2.trans hle'⟩]
   ·rw[if_neg h1,nZ,zero_pow (by norm_num)];exact pNN (nN _) 6
  have p1:(λ x=>eR (‖v t x‖^6))=λ x=>⨆ n:ℕ,h n x:=by
   ext x
   refine le_antisymm ?_ (iSup_le λ n=>eRl (by
    split_ifs <;> [exact le_rfl;(rw[nZ,zero_pow (by norm_num)];exact pNN (nN _) 6)]))
   obtain ⟨n,hn⟩:=exists_nat_ge (max ‖x‖ ‖v t x‖);refine le_trans ?_ (le_iSup (λ n=>h n x) n);dsimp only [h];have h1:‖x‖≤(n:ℝ)+1:=(lML _ _).trans (hn.trans (by linarith));have h2:‖v t x‖≤(n:ℝ)+1:=(lMR _ _).trans (hn.trans (by linarith));rw[if_pos ⟨h1,h2⟩]
  rw[p1,lintegral_iSup pi hw];have pa:Continuous (λ z:ℝ≥0∞=>z^(1/3:ℝ)):=ENNReal.continuous_rpow_const;have hu:Monotone (λ z:ℝ≥0∞=>z^(1/3:ℝ)):=λ a b hab=>ENNReal.rpow_le_rpow hab (by norm_num);exact hu.map_iSup_of_continuousAt pa.continuousAt (by simp[g,h])
 rw[p2,lintegral_iSup pj hy];exact iSup_le λ n=>hi n n
lemma wR:
  ∃ C_H > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (f:L2R3) (v:ℝ→R3→ℂ),Msb (uncurry v) → (∀ t∈Icc a b,(q0 t f:R3→ℂ) =ᵐ[vl] v t) → ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ) ≤
    eR (C_H*‖f‖^2):=by
 obtain ⟨C_D,hCD_pos,hdual⟩:=zx;refine ⟨C_D,hCD_pos,λ a b hab f v hvm hvae=>?_⟩;set h4:ℝ:=√C_D*‖f‖;have h8:0≤h4:=mN (rSqN _) (nN _);have h7:h4^2=C_D*‖f‖^2:=by dsimp only [h4];rw[mul_pow,Real.sq_sqrt hCD_pos.le]
 rw[← h7];refine wE hab h8 hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have h5:Integrable (λ t=>q6 (G t)) vl:=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h0:IgO (λ t=>q0 (-t) (q6 (G t))) (Icc a b) vl:=
  qh h5.integrableOn
 have h2:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_ℂ).re:=by
  have hpt:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,q0 (-t) (q6 (G t))⟫_ℂ).re:=λ t ht=>by
   have h1:⟪f,q0 (-t) (q6 (G t))⟫_ℂ=⟪q0 t f,q6 (G t)⟫_ℂ:=by rw[wf]
   rw[h1,L2.inner_def];change _=Complex.reCLM (∫ x:R3,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qm (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
  rw[sICF mIcc hpt]
  have h6:(⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_ℂ) =
    ∫ t in Icc a b,⟪f,q0 (-t) (q6 (G t))⟫_ℂ:=
   (innerSL ℂ f).integral_comp_comm h0 |>.symm
  rw[h6];change _=Complex.reCLM (∫ t in Icc a b,(innerSL ℂ f) (q0 (-t) (q6 (G t))));rw[← Complex.reCLM.integral_comp_comm ((innerSL ℂ f).integrable_comp h0)];rfl
 rw[h2];have hdu:=hdual a b hab G hGm hGsupp hG2 hGL1 hG65 hG65_L2
 have h3:‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖ ≤
   √C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  calc
   ‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖
    = √(‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖^2):=(rSqS (nN _)).symm
   _≤√(C_D*∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=rSqL hdu
   _=√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=
     rSqM hCD_pos.le _
 calc
  (⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_ℂ).re
   ≤ ‖⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_ℂ‖:=Complex.re_le_norm _
  _≤‖f‖*‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖:=nILN _ _
  _≤‖f‖*(√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ))):=
    mL h3 (nN _)
  _=h4*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by dsimp only [h4];ring
lemma z8:
  ∃ C_R > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F:ℝ→R3→ℂ) (v:ℝ→R3→ℂ),Msb (uncurry F) → (∀ s∉Icc a b,F s=0) → (∀ s,MemLp (F s) 2 vl) → Integrable (λ s=>‖q6 (F s)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl → Msb (uncurry v) → (∀ t∈Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q6 (F s))):L2R3):R3→ℂ) =ᵐ[vl] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ) ≤
    eR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=wz;refine ⟨C_KT^2,by positivity,λ a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩
 have h3:Integrable (λ s=>q6 (F s)) vl:=
  hFL1.mono' (q7 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have hc:0≤∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=
  sIN mIcc λ _ _=>rNN (iN λ _=>rNN (nN _) _) _
 set h7:ℝ:=C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ));have hb:0≤h7:=mN hCKT_pos.le (rSqN _);have ha:h7^2=C_KT^2*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by dsimp only [h7];rw[mul_pow,Real.sq_sqrt hc]
 rw[← ha];refine wE hab hb hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have h6:Integrable (λ t=>q6 (G t)) vl:=
  hGL1.mono' (q7 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h2:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_ℂ).re:=by
  have hpt:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_ℂ).re:=λ t ht=>by
   have h9:IgO (λ s=>q0 (-s) (q6 (F s))) (Icc a t) vl:=
    qh h3.integrableOn
   have h1:(∫ x:R3,(sR (v t x)*G t x).re) = (⟪q0 t (∫ s in Icc a t,q0 (-s) (q6 (F s))),q6 (G t)⟫_ℂ).re:=by
    rw[L2.inner_def];change _=Complex.reCLM (∫ x:R3,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qm (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
   rw[h1];congr 1;rw[wf]
   let L:L2R3 →L[ℝ] ℂ:=
    {toLinearMap:=
      {toFun:=λ w=>⟪w,q0 (-t) (q6 (G t))⟫_ℂ
       map_add':=λ w1 w2=>inner_add_left w1 w2 _
       map_smul':=λ r w=>by
        simp only[RingHom.id_apply];change ⟪(r:ℂ) • w,q0 (-t) (q6 (G t))⟫_ℂ=(r:ℂ)*⟪w,q0 (-t) (q6 (G t))⟫_ℂ;rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   change L (∫ s in _,_)=_;rw[← L.integral_comp_comm h9];exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
  rw[sICF mIcc hpt]
  have h0:IgO (λ t=>∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_ℂ) (Icc a b) vl:=by
   let h4:Set (ℝ × ℝ):={z | z.1∈Icc a b∧z.2∈Ioo a z.1}
   have h5:MsS h4:=
    (mIcc.preimage mFst).inter
     ((mLt mC mSnd).inter (mLt mSnd mFst))
   have h8:Integrable (λ z:ℝ × ℝ =>
     h4.indicator (λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_ℂ) z) (vl.prod vl):=by
    have hsm:ASM (λ z:ℝ × ℝ =>
      h4.indicator (λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_ℂ) z) (vl.prod vl):=
     (AEStronglyMeasurable.inner (𝕜:=ℂ)
      (q1 h3.aestronglyMeasurable).comp_snd
      (q1 h6.aestronglyMeasurable).comp_fst).indicator h5
    refine (hGL1.mul_prod hFL1).mono' hsm (oF λ z=>?_)
    by_cases hz:z∈h4
    ·rw[iM hz]
     calc
      _≤‖q0 (-z.2) (q6 (F z.2))‖*‖q0 (-z.1) (q6 (G z.1))‖:=nILN _ _
      _=‖q6 (G z.1)‖*‖q6 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mul_comm]
    ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
   refine h8.integral_prod_left.integrableOn.congr_fun (λ t ht=>?_) mIcc;dsimp only;rw[← iInd mIoo];congr 1;ext s;simp only[indicator,h4,mem_setOf_eq,ht,true_and]
  change _=Complex.reCLM (∫ t in Icc a b,_);rw[← Complex.reCLM.integral_comp_comm h0];rfl
 rw[h2];exact (Complex.re_le_norm _).trans (hbil a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2)
end EndpointStrichartz
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open Metric OMA.CA
section WeakDuhamel
open MeasureTheory Filter Set Real Complex EuclideanGeometry FourierTransform Laplacian
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)
open scoped RealInnerProductSpace InnerProductSpace
def q3 (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ • (q2 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def q4 (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((2*π*ξ j:ℝ):ℂ)*cI*q2 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def qv (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def ql (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q2 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
lemma zB (ψ:SW R3 ℂ) (τ:ℝ):
  ContDiff ℝ 2 (q3 ψ τ):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:=VectorFourier.contDiff_fourierIntegral (V:=R3) (W:=R3) (E:=ℂ) (N:=2) (μ:=vl) (-innerSL ℝ) (f:=λ ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) (λ n _=>by
   have h0:Integrable (λ ξ:R3=>‖ξ‖^n*‖(Fψ:R3→ℂ) ξ‖) vl:=
    Fψ.integrable_pow_mul vl n
   refine h0.congr (oF λ ξ=>?_);dsimp only;rw[nM,qe,one_mul])
 have heq:VectorFourier.fourierIntegral fC vl (-innerSL ℝ).toLinearMap₁₂ (λ ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ)=q3 ψ τ:=by
  ext x;unfold VectorFourier.fourierIntegral q3;refine iCA (oF λ ξ=>?_);simp[Fψ]
 rwa [heq] at h1
lemma qO (ψ:SW R3 ℂ) (τ:ℝ):
  (q0 τ (ψ.toLp 2 vl):R3→ℂ) =ᵐ[vl] q3 ψ τ:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:q0 τ (ψ.toLp 2 vl) = (FT).symm (qa τ (Fψ.toLp 2 vl)):=by
  show (FT).symm (qa τ (FT (ψ.toLp 2 vl)))=_;congr 2;exact SchwartzMap.toLp_fourier_eq ψ
 have hg1:Integrable (λ ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) vl:=by
  refine Fψ.integrable.norm.mono' ((qx τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul])
 have hg2:MemLp (λ ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ) 2 vl:=by
  refine (Fψ.memLp 2 vl).mono ((qx τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qe,one_mul])
 have h0:qa τ (Fψ.toLp 2 vl) =
   hg2.toLp (λ ξ=>q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
  apply Lp.ext;filter_upwards [qn τ (Fψ.toLp 2 vl),SchwartzMap.coeFn_toLp Fψ 2 vl,hg2.coeFn_toLp] with ξ ha hb hc;rw[ha,hb,hc]
 rw[h1,h0];refine (qt hg1 hg2).trans (oF λ x=>?_);exact fIv _ _
lemma qK (ψ:SW R3 ℂ):
  Continuous (uncurry (q3 ψ)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ;refine continuous_of_dominated (bound:=λ ξ=>‖(Fψ:R3→ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
 ·intro ⟨τ,x⟩
  exact ((cfC.comp (cId.inner cC)).smul ((qd τ).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp[Fψ,Circle.smul_def,qb,qe]
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q2 τ ξ):=by
   unfold q2;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul ((h0.comp cFst).mul cC)
lemma wy (ψ:SW R3 ℂ) (j:Fin 3):
  Continuous (uncurry (q4 ψ j)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
 refine continuous_of_dominated (bound:=λ ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ h1 ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
   (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
  exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
   calc 2*π*|ξ j| * ‖((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ‖
     = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by dsimp only [Fψ];ring
    _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
      mL (mR hle (nN _)) (by positivity)
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q2 τ ξ):=by
   unfold q2;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (h0.comp cFst))).mul cC)
lemma wx (ψ:SW R3 ℂ):
  Continuous (uncurry (ql ψ)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 refine continuous_of_dominated (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ h1 ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)):=
   (cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC
  exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q2 τ ξ):=by
   unfold q2;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (h0.comp cFst))).mul cC)
lemma zd (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):
  HasDerivAt (λ s=>q3 ψ s x) (ql ψ τ x) τ:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h7:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 have h5:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x⟫_ℝ • (q2 s ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x⟫_ℝ • (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q2 s ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul
    ((qd s).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((cfC.comp (cId.inner cC)).smul
    ((qd τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF λ ξ=>by simp[Circle.smul_def,qb,qe]))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)):=
    (cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc])
  h7
  (oF λ ξ s _=>by
   have h8:HasDerivAt (λ r:ℝ=>((-(4*π^2*r*‖ξ‖^2):ℝ):ℂ)*cI) (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI) s:=by
    have h1:HasDerivAt (λ r:ℝ=>-(4*π^2*r*‖ξ‖^2)) (-(4*π^2*‖ξ‖^2)) s:=by
     have h0:HasDerivAt (λ r:ℝ=>-(4*π^2*‖ξ‖^2)*r) (-(4*π^2*‖ξ‖^2)) s:=by simpa using (hDI s).const_mul (-(4*π^2*‖ξ‖^2))
     have heq:(λ r:ℝ=>-(4*π^2*r*‖ξ‖^2))=λ r=>-(4*π^2*‖ξ‖^2)*r:=by ext r;ring
     rwa [heq]
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const cI;exact h2
   have h6:HasDerivAt (λ r:ℝ=>q2 r ξ) (q2 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)) s:=
    h8.cexp
   have h2:=(h6.mul_const ((Fψ:R3→ℂ) ξ)).const_mul (fC ⟪ξ,x⟫_ℝ:ℂ)
   have h4:(λ r:ℝ=>(fC ⟪ξ,x⟫_ℝ:ℂ)*(q2 r ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x⟫_ℝ • (q2 r ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp[Circle.smul_def]
   have h3:(fC ⟪ξ,x⟫_ℝ:ℂ) *(q2 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x⟫_ℝ •
      (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q2 s ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd];ring
   rw[← h4,← h3];exact h2)
 exact h5.2
set_option maxHeartbeats 600000 in
lemma wk (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):
  HasDerivAt (λ s:ℝ=>q3 ψ τ (x+s • single j (1:ℝ)))
   (q4 ψ j τ x) 0:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h8:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
 have h6:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (q2 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul
    ((qd τ).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((cfC.comp (cId.inner cC)).smul
    ((qd τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF λ ξ=>by simp[Circle.smul_def,qb,qe]))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
   calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
     = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
    _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
      mL (mR hle (nN _)) (by positivity))
  h8
  (oF λ ξ s _=>by
   have h5:∀ r:ℝ,⟪ξ,x+r • single j (1:ℝ)⟫_ℝ=⟪ξ,x⟫_ℝ+r*ξ j:=λ r=>by
    rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have h0:∀ r:ℝ,(fC ⟪ξ,x+r • single j (1:ℝ)⟫_ℝ:ℂ) =
     Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)):=λ r=>by
    rw[fCa,h5 r];congr 1;push_cast;ring
   have h9:HasDerivAt (λ r:ℝ=>2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) (((2*π*ξ j:ℝ):ℂ)*cI) s:=by
    have h1:HasDerivAt (λ r:ℝ=>⟪ξ,x⟫_ℝ+r*ξ j) (ξ j) s:=by simpa using ((hDI s).mul_const (ξ j)).const_add ⟪ξ,x⟫_ℝ
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2*π*cI)
    have hvd:(2*↑π*cI)*(Complex.ofRealCLM (ξ j)) = (((2*π*ξ j:ℝ):ℂ)*cI):=by
     rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [hvd] at h2
   have h7:=h9.cexp.mul_const (q2 τ ξ*(Fψ:R3→ℂ) ξ)
   have h4:(λ r:ℝ=>Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *(q2 τ ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x+r • single j 1⟫_ℝ • (q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only[cSmd,h0 r]
   have h3:Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*cI)*(q2 τ ξ*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x+s • single j 1⟫_ℝ •
      (((2*π*ξ j:ℝ):ℂ)*cI*q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd,h0 s];ring
   rw[← h4,← h3];exact h7)
 have h2:=h6.2;simp only[zero_smul,add_zero] at h2;exact h2
lemma wO (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):
  HasDerivAt (λ s:ℝ=>q4 ψ j τ (x+s • single j (1:ℝ)))
   (qv ψ j τ x) 0:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h9:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 have h7:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s=>by
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (by
   have h6:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
    (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   refine h6.mono' ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable (oF λ ξ=>by
     simp only[cSmd,nM,qb,Complex.norm_I,qe,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
     calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
       = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
      _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
        mL (mR hle (nN _)) (by positivity)))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
    cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qb,qe,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
   have hle:(ξ j)^2≤‖ξ‖^2:=by
    have h1:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
    nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
   exact mL (mR hle (nN _)) (by positivity))
  h9
  (oF λ ξ s _=>by
   have h5:∀ r:ℝ,⟪ξ,x+r • single j (1:ℝ)⟫_ℝ=⟪ξ,x⟫_ℝ+r*ξ j:=λ r=>by
    rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have h0:∀ r:ℝ,(fC ⟪ξ,x+r • single j (1:ℝ)⟫_ℝ:ℂ) =
     Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)):=λ r=>by
    rw[fCa,h5 r];congr 1;push_cast;ring
   have ha:HasDerivAt (λ r:ℝ=>2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) (((2*π*ξ j:ℝ):ℂ)*cI) s:=by
    have h1:HasDerivAt (λ r:ℝ=>⟪ξ,x⟫_ℝ+r*ξ j) (ξ j) s:=by simpa using ((hDI s).mul_const (ξ j)).const_add ⟪ξ,x⟫_ℝ
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2*π*cI)
    have hvd:(2*↑π*cI)*(Complex.ofRealCLM (ξ j)) = (((2*π*ξ j:ℝ):ℂ)*cI):=by
     rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [hvd] at h2
   have h8:=ha.cexp.mul_const ((((2*π*ξ j:ℝ):ℂ)*cI)*q2 τ ξ*(Fψ:R3→ℂ) ξ)
   have h4:(λ r:ℝ=>Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *((((2*π*ξ j:ℝ):ℂ)*cI)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x+r • single j 1⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only[cSmd,h0 r]
   have h3:Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*cI) *((((2*π*ξ j:ℝ):ℂ)*cI)*q2 τ ξ*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x+s • single j 1⟫_ℝ •
      (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd,h0 s];have hI2:cI*cI=-1:=Complex.I_mul_I;push_cast
    calc Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (2*↑π*↑(ξ j)*cI)*(2*↑π*↑(ξ j)*cI*q2 τ ξ*Fψ ξ)
      = Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (4*↑π^2*↑(ξ j)^2*(cI*cI)*q2 τ ξ*Fψ ξ):=by ring
     _=Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (-(4*↑π^2*↑(ξ j)^2)*q2 τ ξ*Fψ ξ):=by rw[hI2];ring
   rw[← h4,← h3];exact h8)
 have h2:=h7.2;simp only[zero_smul,add_zero] at h2;exact h2
lemma wQ (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):
  ql ψ τ x=cI*∑ j:Fin 3,qv ψ j τ x:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h3:∀ j:Fin 3,Integrable (λ ξ:R3 =>
   fC ⟪ξ,x⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q2 τ ξ*(Fψ:R3→ℂ) ξ)) vl:=by
  intro j
  have h4:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
  have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
   cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
  refine h4.mono' ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd τ)).mul Fψ.continuous)).aestronglyMeasurable (oF λ ξ=>by
    simp only[cSmd,nM,qb,qe,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
    have hle:(ξ j)^2≤‖ξ‖^2:=by
     have h1:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
     nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
    exact mL (mR hle (nN _)) (by positivity))
 unfold ql qv;rw[← intFS _ λ j _=>h3 j,← iCM];refine iCA (oF λ ξ=>?_)
 have h0:∑ j:Fin 3,(ξ j)^2=‖ξ‖^2:=by
  rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[norm_eq_abs,sq_abs]
 simp only[cSmd,fMS]
 have h2:(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) = (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)):=by
  rw[← Complex.ofReal_sum];congr 1;rw[← h0,Finset.sum_neg_distrib,← fMS]
 calc (fC ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q2 τ ξ*(Fψ:R3→ℂ) ξ)
   = cI*((fC ⟪ξ,x⟫_ℝ:ℂ)*(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) *
     q2 τ ξ*(Fψ:R3→ℂ) ξ):=by rw[h2];ring
  _=∑ j:Fin 3,cI*((fC ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*(ξ j)^2):ℝ):ℂ) *
     q2 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    rw[fMS,Finset.sum_mul,Finset.sum_mul,fMS]
    refine fSC rfl λ j _=>by ring
lemma wm (ψ:SW R3 ℂ) (τ:ℝ):
  Integrable (λ x:R3=>‖q3 ψ τ x‖^2) vl ∧
  ∫ x:R3,‖q3 ψ τ x‖^2=‖ψ.toLp 2 vl‖^2:=by
 have hae:=qO ψ τ;have h0:MemLp (q3 ψ τ) 2 vl:=(lpM _).ae_eq hae;refine ⟨h0.norm.integrable_sq,?_⟩
 have h1:∫⁻ x,eR (‖q3 ψ τ x‖^2) =
   ∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2):=by
  have h2:=zG τ (lpM (ψ.toLp 2 vl));rw[wq τ (lpM _),Lp.toLp_coeFn] at h2;rw[← h2];refine lCA ?_;filter_upwards [hae] with x hx;rw[hx]
 have h2:∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2) = eR (‖ψ.toLp 2 vl‖^2):=by
  have hlp:eLpNorm (ψ.toLp 2 vl:R3→ℂ) 2 vl = (∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),hlp,← eRnc,← eRM'];norm_num
 rw[h2,← eFi h0.norm.integrable_sq
  (oF λ _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h1
lemma zn (ψ:SW R3 ℂ) (j:Fin 3):
  ∃ M:ℝ,0≤M∧∀ τ:ℝ,Integrable (λ x:R3=>‖q4 ψ j τ x‖^2) vl ∧∫ x:R3,‖q4 ψ j τ x‖^2=M:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ;let g0:R3→ℂ:=λ ξ=>(((2*π*ξ j:ℝ):ℂ)*cI)*(Fψ:R3→ℂ) ξ
 have h0:Continuous g0:=
  ((cOR.comp (cC.mul (pCA 2 _ j))).mul cC).mul Fψ.continuous
 have h6:Integrable g0 vl:=by
  have h7:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
  refine h7.mono' h0.aestronglyMeasurable (oF λ ξ=>?_);dsimp only [g0];simp only[nM,Complex.norm_I,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
  calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
    = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
   _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
     mL (mR hle (nN _)) (by positivity)
 have h4:MemLp g0 2 vl:=by
  rw[memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable];obtain ⟨C,hC⟩:=Fψ.decay' 0 0;set B:=max C 0
  have h7:Integrable (λ ξ:R3=>(4*π^2*B)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2*B)
  refine h7.mono' (h0.norm.pow 2).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (sN _)];dsimp only [g0];simp only[nM,Complex.norm_I,mul_one,norm_real,norm_eq_abs,mul_pow];rw[aOP two_pos,aOP pi_pos,sq_abs]
  have hB:‖(Fψ:R3→ℂ) ξ‖≤B:=by
   have hx:=hC ξ;simp only[pow_zero,one_mul,nIF0] at hx;exact hx.trans (lML _ _)
  have hle:(ξ j)^2≤‖ξ‖^2:=by
   have h1:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
   nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
  have hb:(ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2≤B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by
   calc (ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2
     = (ξ j)^2*‖(Fψ:R3→ℂ) ξ‖*‖(Fψ:R3→ℂ) ξ‖:=by ring
    _≤‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖*B:=
      mul_le_mul (mR hle (nN _)) hB (nN _) (by positivity)
    _=B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by ring
  calc 2^2*π^2*(ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2
    = 4*π^2*((ξ j)^2*‖(Fψ:R3→ℂ) ξ‖^2):=by ring
   _≤4*π^2*(B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)):=
     mL hb (by positivity)
   _=4*π^2*B*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖):=by ring
 refine ⟨‖h4.toLp g0‖^2,sN _,λ τ=>?_⟩;let gτ:R3→ℂ:=λ ξ=>q2 τ ξ*g0 ξ
 have hgτ_L1:Integrable gτ vl:=
  h6.norm.mono' ((qx τ).aestronglyMeasurable.mul h0.aestronglyMeasurable)
   (oF λ ξ=>by dsimp only [gτ];rw[nM,qe,one_mul])
 have hgτ_L2:MemLp gτ 2 vl:=
  h4.mono ((qx τ).aestronglyMeasurable.mul h0.aestronglyMeasurable)
   (oF λ ξ=>by dsimp only [gτ];rw[nM,qe,one_mul])
 have hae:(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) =ᵐ[vl]
   q4 ψ j τ:=by
  refine (qt hgτ_L1 hgτ_L2).trans (oF λ x=>?_);rw[fIv];unfold q4;refine iCA (oF λ ξ=>?_);dsimp only [gτ,g0];congr 1;ring
 have ha:MemLp (q4 ψ j τ) 2 vl:=(lpM _).ae_eq hae;refine ⟨ha.norm.integrable_sq,?_⟩
 have h5:‖(FT).symm (hgτ_L2.toLp gτ)‖=‖h4.toLp g0‖:=by
  rw[(FT).symm.norm_map]
  have h9:hgτ_L2.toLp gτ=qa τ (h4.toLp g0):=by
   apply Lp.ext;filter_upwards [hgτ_L2.coeFn_toLp,qn τ (h4.toLp g0),h4.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[h9,(qa τ).norm_map]
 have h1:∫⁻ x,eR (‖q4 ψ j τ x‖^2) = eR (‖h4.toLp g0‖^2):=by
  rw[← h5]
  have h8:∫⁻ x,eR (‖q4 ψ j τ x‖^2) =
    ∫⁻ x,eR (‖(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) x‖^2):=by
   refine lCA ?_;filter_upwards [hae] with x hx;rw[hx]
  rw[h8]
  have hlp:eLpNorm (((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) 2 vl = (∫⁻ x,eR (‖(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),hlp,← eRnc,← eRM'];norm_num
 rw[← eFi ha.norm.integrable_sq
  (oF λ _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h1
lemma wJ {u:R3→ℂ} (hu:ContDiff ℝ 2 u) (x:R3):
  Δ u x=∑ j:Fin 3,deriv (λ s:ℝ=>deriv (λ r:ℝ=>u ((x+s • single j 1) +r • single j 1)) 0) 0:=by
 have h4:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 3) ℝ)) x;rw[h4];refine fSC rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply];set v:R3:=single j 1;rw[iteratedFDeriv_two_apply]
 have h1:∀ y:R3,deriv (λ r:ℝ=>u (y+r • v)) 0=fderiv ℝ u y v:=λ y=>by
  have h0:HasDerivAt (λ r:ℝ=>y+r • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt u (fderiv ℝ u y) (y+(0:ℝ) • v):=by
   rw[zero_smul,add_zero];exact (hu.differentiable (by norm_num) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 h0).deriv
 simp_rw [h1];have h2:ContDiff ℝ 1 (fderiv ℝ u):=hu.fderiv_right (m:=1) (by norm_num);have h0:HasDerivAt (λ s:ℝ=>x+s • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
 have h5:HasFDerivAt (λ y:R3=>fderiv ℝ u y v) ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x+(0:ℝ) • v):=by
  rw[zero_smul,add_zero];exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x (h2.differentiable (by simp) x).hasFDerivAt
 have h3:HasDerivAt (λ s:ℝ=>fderiv ℝ u (x+s • v) v) (fderiv ℝ (fderiv ℝ u) x v v) 0:=by
  simpa [Function.comp_def] using h5.comp_hasDerivAt 0 h0
 exact h3.deriv.symm
lemma qg {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f:R3→F} (hf:HCS f) (v:R3):
  HCS (λ x=>fderiv ℝ f x v):=
 (hf.fderiv ℝ).comp_left (g:=λ L:R3 →L[ℝ] F=>L v) rfl
lemma qf {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f:R3→F} (hf:ContDiff ℝ 2 f) (v:R3):
  ContDiff ℝ 1 (λ x=>fderiv ℝ f x v):=
 (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
lemma vy {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HCS g)
  (hu:ContDiff ℝ 2 u) (j:Fin 3) (x₀:R3):
  ∫ t:ℝ,g (x₀+t • single j (1:ℝ)) *fderiv ℝ (λ y=>fderiv ℝ u y (single j (1:ℝ)))
     (x₀+t • single j (1:ℝ)) (single j (1:ℝ)) =
  ∫ t:ℝ,fderiv ℝ (λ y=>fderiv ℝ g y (single j (1:ℝ)))
     (x₀+t • single j (1:ℝ)) (single j (1:ℝ)) *
    u (x₀+t • single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ);let dg:R3→ℂ:=λ y=>fderiv ℝ g y v;let d2g:R3→ℂ:=λ y=>fderiv ℝ dg y v;let du:R3→ℂ:=λ y=>fderiv ℝ u y v;let d2u:R3→ℂ:=λ y=>fderiv ℝ du y v;have h9:ContDiff ℝ 1 dg:=qf hg v;have h8:ContDiff ℝ 1 du:=qf hu v;have h5:Continuous dg:=h9.continuous;have hd:Continuous d2g:=(h9.continuous_fderiv (by simp)).clm_apply cC
 have h4:Continuous du:=h8.continuous;have hb:Continuous d2u:=(h8.continuous_fderiv (by simp)).clm_apply cC;have h7:HCS dg:=qg hg_supp v;have hc:HCS d2g:=qg h7 v;let a:ℝ→ℂ:=λ t=>g (x₀+t • v);let a':ℝ→ℂ:=λ t=>dg (x₀+t • v);let a'':ℝ→ℂ:=λ t=>d2g (x₀+t • v);let b:ℝ→ℂ:=λ t=>u (x₀+t • v);let b':ℝ→ℂ:=λ t=>du (x₀+t • v)
 let b'':ℝ→ℂ:=λ t=>d2u (x₀+t • v)
 have h3:∀ t:ℝ,HasDerivAt (λ s:ℝ=>x₀+s • v) v t:=λ t=>by
  simpa using (hDI t).smul_const v |>.const_add x₀
 have hj:∀ t,HasDerivAt a (a' t) t:=λ t =>
  (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (h3 t)
 have hh:∀ t,HasDerivAt a' (a'' t) t:=λ t =>
  (h9.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h3 t)
 have hi:∀ t,HasDerivAt b (b' t) t:=λ t =>
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (h3 t)
 have hf:∀ t,HasDerivAt b' (b'' t) t:=λ t =>
  (h8.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h3 t)
 have h2:∀ {φ:R3→ℂ},HCS φ→HCS (λ t:ℝ=>φ (x₀+t • v)):=by
  intro φ hφ;obtain ⟨R,hR⟩:=hφ.isBounded.subset_closedBall (0:R3);refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(max R 0+‖x₀‖)) (b:=max R 0+‖x₀‖)) ?_;intro t ht;have hm:x₀+t • v∈tsupport φ:=subset_tsupport φ ht;have hleR:‖x₀+t • v‖≤R:=by simpa [mem_closedBall,dZR] using hR hm
  have habs:|t|≤‖x₀+t • v‖+‖x₀‖:=by
   have h1:|t|=‖t • v‖:=by rw[norm_smul,norm_eq_abs,PiLp.norm_single,norm_one,mul_one]
   calc |t|=‖t • v‖:=h1
    _=‖(x₀+t • v)-x₀‖:=by congr 1;abel
    _≤‖x₀+t • v‖+‖x₀‖:=nS (x₀+t • v) x₀
  exact abs_le.mp (by linarith [lML R 0])
 have h0:Continuous (λ t:ℝ=>x₀+t • v):=cC.add (cId.smul cC);have ha:HCS a:=h2 hg_supp;have h6:HCS a':=h2 h7;have he:HCS a'':=h2 hc
 have hl:∫ t:ℝ,a t*b'' t=- ∫ t:ℝ,a' t*b' t:=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (λ t _=>hj t) (λ t _=>hf t)
   (((hg.continuous.comp h0).mul (hb.comp h0)).integrable_of_hasCompactSupport ha.mul_right)
   (((h5.comp h0).mul (h4.comp h0)).integrable_of_hasCompactSupport h6.mul_right)
   (((hg.continuous.comp h0).mul (h4.comp h0)).integrable_of_hasCompactSupport ha.mul_right)
 have hk:∫ t:ℝ,a' t*b' t=- ∫ t:ℝ,a'' t*b t:=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (λ t _=>hh t) (λ t _=>hi t)
   (((h5.comp h0).mul (h4.comp h0)).integrable_of_hasCompactSupport h6.mul_right)
   (((hd.comp h0).mul (hu.continuous.comp h0)).integrable_of_hasCompactSupport he.mul_right)
   (((h5.comp h0).mul (hu.continuous.comp h0)).integrable_of_hasCompactSupport h6.mul_right)
 rw[hl,hk,neg_neg]
lemma v2 {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HCS g)
  (hu:ContDiff ℝ 2 u) (j:Fin 3):
  ∫ x:R3,g x *deriv (λ s:ℝ=>deriv (λ r:ℝ=>u ((x+s • single j 1) +r • single j 1)) 0) 0 =
  ∫ x:R3,deriv (λ s:ℝ=>deriv (λ r:ℝ=>g ((x+s • single j 1) +r • single j 1)) 0) 0*u x:=by
 set v:R3:=single j (1:ℝ)
 have hd1:∀ (f:R3→ℂ),ContDiff ℝ 1 f→∀ y:R3,deriv (λ r:ℝ=>f (y+r • v)) 0=fderiv ℝ f y v:=λ f hf y=>by
  have ha:HasDerivAt (λ r:ℝ=>y+r • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt f (fderiv ℝ f y) (y+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 ha).deriv
 have hd2:∀ (f:R3→ℂ),ContDiff ℝ 2 f→∀ y:R3,deriv (λ s:ℝ=>deriv (λ r:ℝ=>f ((y+s • v)+r • v)) 0) 0 =
    fderiv ℝ (λ z=>fderiv ℝ f z v) y v:=λ f hf y=>by
  simp_rw [hd1 f (hf.of_le (by norm_num))];exact hd1 (λ z=>fderiv ℝ f z v) (qf hf v) y
 simp_rw [hd2 u hu,hd2 g hg];have h9:ContDiff ℝ 1 (λ y=>fderiv ℝ g y v):=qf hg v;have h8:ContDiff ℝ 1 (λ y=>fderiv ℝ u y v):=qf hu v
 have h3:Continuous (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ g z v) y v):=
  (h9.continuous_fderiv (by simp)).clm_apply cC
 have h1:Continuous (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ u z v) y v):=
  (h8.continuous_fderiv (by simp)).clm_apply cC
 have h2:HCS (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ g z v) y v):=
  qg (qg hg_supp v) v
 have h6:Integrable (λ x:R3=>g x*fderiv ℝ (λ z=>fderiv ℝ u z v) x v) vl:=
  (hg.continuous.mul h1).integrable_of_hasCompactSupport (hg_supp.mul_right)
 have h5:Integrable (λ x:R3=>fderiv ℝ (λ z=>fderiv ℝ g z v) x v*u x) vl:=
  (h3.mul hu.continuous).integrable_of_hasCompactSupport (h2.mul_right)
 let e_j:R3 ≃ᵐ ℝ × (Fin 2→ℝ):=
  (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
   (MeasurableEquiv.piFinSuccAbove (λ _:Fin 3=>ℝ) j)
 have h7:MeasurePreserving e_j (vl:Measure R3) ((vl:Measure ℝ).prod vl):=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   (volume_preserving_piFinSuccAbove (λ _:Fin 3=>ℝ) j)
 have h0:∀ (F:R3→ℂ),Integrable F vl → ∫ x:R3,F x=∫ y:Fin 2→ℝ,∫ t:ℝ,F (e_j.symm (t,y)):=λ F hF=>by
  rw[← h7.symm.integral_comp e_j.symm.measurableEmbedding F]
  have hF':Integrable (λ p:ℝ × (Fin 2→ℝ)=>F (e_j.symm p)) (vl.prod vl):=
   (h7.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
  rw[integral_prod_symm _ hF']
 rw[h0 _ h6,h0 _ h5];refine iCA (oF λ y=>?_)
 have h4:∀ t:ℝ,e_j.symm (t,y)=e_j.symm (0,y)+t • v:=λ t=>by
  ext i;dsimp only [e_j,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
  by_cases hij:i=j
  ·subst hij;simp[v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[v,Fin.succAbove_ne]
 have hL:∫ t:ℝ,g (e_j.symm (t,y))*fderiv ℝ (λ z=>fderiv ℝ u z v) (e_j.symm (t,y)) v =
   ∫ t:ℝ,g (e_j.symm (0,y)+t • v)*fderiv ℝ (λ z=>fderiv ℝ u z v) (e_j.symm (0,y)+t • v) v:=
  iCA (oF λ t=>by dsimp only;rw[h4 t])
 have hR:∫ t:ℝ,fderiv ℝ (λ z=>fderiv ℝ g z v) (e_j.symm (t,y)) v*u (e_j.symm (t,y)) =
   ∫ t:ℝ,fderiv ℝ (λ z=>fderiv ℝ g z v) (e_j.symm (0,y)+t • v) v*u (e_j.symm (0,y)+t • v):=
  iCA (oF λ t=>by dsimp only;rw[h4 t])
 dsimp only;rw[hL,hR];exact vy hg hg_supp hu j (e_j.symm (0,y))
def qq:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=one_pos
 rIn_lt_rOut:=by norm_num
def q9 (R:ℝ) (x:R3):ℝ:=
 qq (R⁻¹ • x)
lemma qr (R:ℝ):ContDiff ℝ 2 (q9 R):=
 (qq.contDiff (n:=2)).comp (contDiff_id.const_smul R⁻¹)
lemma w0 (R:ℝ) (x:R3):0≤q9 R x:=qq.nonneg
lemma w3 (R:ℝ) (x:R3):q9 R x≤1:=qq.le_one
lemma qP {R:ℝ} (hR:0<R) {x:R3} (hx:‖x‖≤R):
  q9 R x=1:=by
 apply qq.one_of_mem_closedBall;simp only[qq,mem_closedBall,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,inv_mul_le_iff₀ hR,mul_one];exact hx
lemma qy {R:ℝ} (hR:0<R) {x:R3} (hx:2*R≤‖x‖):
  q9 R x=0:=by
 apply qq.zero_of_le_dist;simp only[qq,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,le_inv_mul_iff₀ hR];linarith
lemma wc {R:ℝ} (hR:0<R):HCS (q9 R):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) ?_;intro x hx;simp only[mem_closedBall,dZR]
 by_contra hgt;push Not at hgt
 exact hx (qy hR hgt.le)
lemma w8 {R:ℝ} (hR:0<R) (j:Fin 3) {x:R3}
  (hor:‖x‖<R ∨ 2*R<‖x‖):
  deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧
  deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0:=by
 set v:R3:=single j (1:ℝ)
 have h4:∃ c:ℝ,q9 R =ᶠ[𝓝 x] λ _=>c:=by
  rcases hor with hlt | hgt
  ·refine ⟨1,Filter.eventually_of_mem
    ((Metric.isOpen_ball (x:=(0:R3)) (ε:=R)).mem_nhds
     (by simpa [mem_ball,dZR] using hlt)) λ y hy=>?_⟩
   exact qP hR (by rw[mem_ball,dZR] at hy;exact hy.le)
  ·refine ⟨0,Filter.eventually_of_mem
    ((Metric.isClosed_closedBall (x:=(0:R3)) (ε:=2*R)).isOpen_compl.mem_nhds
     (by simp[mem_closedBall,dZR,not_le.mpr hgt])) λ y hy=>?_⟩
   exact qy hR (by simp[mem_closedBall,dZR] at hy;linarith)
 obtain ⟨c,hc⟩:=h4
 have h0:∀ᶠ y in 𝓝 x,deriv (λ s:ℝ=>q9 R (y+s • v)) 0=0:=by
  filter_upwards [hc.eventually_nhds] with y hy
  have h1:(λ s:ℝ=>q9 R (y+s • v)) =ᶠ[𝓝 (0:ℝ)] λ _=>c:=by
   have h3:Tendsto (λ s:ℝ=>y+s • v) (𝓝 (0:ℝ)) (𝓝 (y+(0:ℝ) • v)):=
    (cC.add (cId.smul cC)).continuousAt
   rw[zero_smul,add_zero] at h3;exact h3.eventually hy
  rw[h1.deriv_eq,deriv_const]
 refine ⟨h0.self_of_nhds,?_⟩
 have h2:(λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • v)+r • v)) 0) =ᶠ[𝓝 (0:ℝ)] λ _=>0:=by
  have h3:Tendsto (λ s:ℝ=>x+s • v) (𝓝 (0:ℝ)) (𝓝 (x+(0:ℝ) • v)):=
   (cC.add (cId.smul cC)).continuousAt
  rw[zero_smul,add_zero] at h3;exact h3.eventually h0
 rw[h2.deriv_eq,deriv_const]
lemma zC:
  ∃ M:ℝ,0<M∧∀ (R:ℝ),0<R→∀ (j:Fin 3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖ → deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0) ∧
   |deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0|≤M/R ∧
   |deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0|≤M/R^2:=by
 have hχ_cd:ContDiff ℝ 2 qq:=qq.contDiff (n:=2)
 have he:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,|fderiv ℝ qq y (single j (1:ℝ))|≤M:=by
  intro j
  have hc:Continuous (λ y:R3=>fderiv ℝ qq y (single j (1:ℝ))):=
   (qf hχ_cd (single j (1:ℝ))).continuous
  have h2:HCS (λ y:R3=>fderiv ℝ qq y (single j (1:ℝ))):=
   qg qq.hasCompactSupport _
  obtain ⟨M,hM⟩:=h2.exists_bound_of_continuous hc;exact ⟨M,λ y=>by simpa [norm_eq_abs] using hM y⟩
 have hd:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,
   |fderiv ℝ (λ z=>fderiv ℝ qq z (single j (1:ℝ))) y
    (single j (1:ℝ))|≤M:=by
  intro j;set v:R3:=single j (1:ℝ);have h0:ContDiff ℝ 1 (λ z=>fderiv ℝ qq z v):=qf hχ_cd v
  have hc:Continuous (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ qq z v) y v):=
   (h0.continuous_fderiv (by simp)).clm_apply cC
  have h2:HCS (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ qq z v) y v):=
   qg (qg qq.hasCompactSupport v) v
  obtain ⟨M,hM⟩:=h2.exists_bound_of_continuous hc;exact ⟨M,λ y=>by simpa [norm_eq_abs] using hM y⟩
 choose M1 hM1 using he
 choose M2 hM2 using hd
 set M:ℝ:=max 1 (Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:Fin 3=>max (M1 j) (M2 j));have h7:0<M:=lt_of_lt_of_le one_pos (lML _ _)
 have h9:∀ j:Fin 3,M1 j≤M:=λ j =>
  (lML _ _).trans ((Finset.le_sup' (λ k:Fin 3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _))
 have h8:∀ j:Fin 3,M2 j≤M:=λ j =>
  (lMR _ _).trans ((Finset.le_sup' (λ k:Fin 3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _))
 refine ⟨M,h7,λ R hR j x=>?_⟩;set v:R3:=single j (1:ℝ)
 have h4:∀ y:R3,deriv (λ s:ℝ=>q9 R (y+s • v)) 0 =
   R⁻¹*fderiv ℝ qq (R⁻¹ • y) v:=λ y=>by
  have h3:HasDerivAt (λ s:ℝ=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (λ s:ℝ=>y+s • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
   exact h1.const_smul R⁻¹
  have hfd:HasFDerivAt qq (fderiv ℝ qq (R⁻¹ • y)) (R⁻¹ • (y+(0:ℝ) • v)):=by rw[zero_smul,add_zero];exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have h5:=hfd.comp_hasDerivAt 0 h3;change deriv (qq ∘ λ s:ℝ=>R⁻¹ • (y+s • v)) 0=_;rw[h5.deriv,map_smul,sEM]
 have h6:deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • v)+r • v)) 0) 0 =
   R⁻¹*R⁻¹*fderiv ℝ (λ z=>fderiv ℝ qq z v) (R⁻¹ • x) v:=by
  simp_rw [h4]
  have h3:HasDerivAt (λ s:ℝ=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (λ s:ℝ=>x+s • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
   exact h1.const_smul R⁻¹
  have h0:ContDiff ℝ 1 (λ z=>fderiv ℝ qq z v):=qf hχ_cd v
  have hb:HasFDerivAt (λ z:R3=>fderiv ℝ qq z v) (fderiv ℝ (λ z=>fderiv ℝ qq z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:ℝ) • v)):=by
   rw[zero_smul,add_zero];exact (h0.differentiable (by simp) _).hasFDerivAt
  have h5:=(hb.comp_hasDerivAt 0 h3).const_mul R⁻¹
  have ha:R⁻¹*(fderiv ℝ (λ z=>fderiv ℝ qq z v) (R⁻¹ • x) (R⁻¹ • v)) =
    R⁻¹*R⁻¹*fderiv ℝ (λ z=>fderiv ℝ qq z v) (R⁻¹ • x) v:=by
   rw[map_smul,sEM];ring
  rw[← ha];exact h5.deriv
 refine ⟨λ hor=>w8 hR j hor,?_,?_⟩
 ·rw[h4 x,abs_mul,abs_inv,aOP hR,inv_mul_eq_div]
  exact dLD ((hM1 j _).trans (h9 j)) hR.le
 ·rw[h6,abs_mul,abs_mul,abs_inv,aOP hR,← sq,inv_pow,inv_mul_eq_div]
  exact dLD ((hM2 j _).trans (h8 j)) (sN R)
lemma wT {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  MemLp (s.u t) 2 vl:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht;rw[hf];exact f.memLp 2 vl
lemma qF {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht;rw[hf];obtain ⟨C,hC⟩:=f.decay' 0 0;set M:=max C 0
 have hM:∀ x,‖(f:R3→ℂ) x‖≤M:=λ x=>by
  have hx:=hC x;simp only[pow_zero,one_mul,nIF0] at hx;exact hx.trans (lML _ _)
 have h0:MemLp (λ x:R3=>(M^4:ℝ) • (f:R3→ℂ) x) 2 vl:=
  (f.memLp 2 vl).const_smul (M^4)
 refine h0.mono ?_ (oF λ x=>?_)
 ·exact (((cOR.comp f.continuous.norm).pow 4).mul f.continuous).aestronglyMeasurable
 ·rw[nM,norm_pow,norm_real,rN (nN _),norm_smul,rN (by positivity)]
  exact mR (pLP (nN _) (hM x) 4) (nN _)
open Classical in
def wZ {l:ℝ} (s:Sln l) (t:ℝ):L2R3:=
 if h:MemLp (s.u t) 2 vl then h.toLp (s.u t) else 0
open Classical in
def qG {l:ℝ} (s:Sln l) (t:ℝ):L2R3:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl then
  h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma vk {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  (wZ s t:R3→ℂ) =ᵐ[vl] s.u t:=by
 have h:=wT s ht;simp only[wZ,dif_pos h];exact h.coeFn_toLp
lemma zN {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  (qG s t:R3→ℂ) =ᵐ[vl] λ x=>‖s.u t x‖^4*s.u t x:=by
 have h:=qF s ht;simp only[qG,dif_pos h];exact h.coeFn_toLp
lemma zZ {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  ‖qG s t‖^2=∫ x:R3,‖s.u t x‖^10:=by
 have h:=qF s ht;have hae:=zN s ht
 have h0:∀ x:R3,‖(‖s.u t x‖^4:ℂ)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>by
  rw[nM,norm_pow,norm_real,rN (nN _)];ring
 have h1:Integrable (λ x:R3=>‖s.u t x‖^10) vl:=
  h.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact h0 x)
 have h2:eLpNorm (qG s t:R3→ℂ) 2 vl = (∫⁻ x:R3,eR (‖s.u t x‖^10))^(1/2:ℝ):=by
  rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two,h0]
 rw[lpN,← toReal_pow,h2,← eRnc,← eRM',
  show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi h1 (oF λ _=>by positivity),
  toR (iN λ _=>by positivity)]
open Classical in
lemma w4 {l:ℝ} (s:Sln l):
  IgO (qG s) (Icc (-l) l) vl:=by
 have h7:ContinuousOn (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.continuousOn
 let fn:ℕ→ℝ→R3→ℂ:=λ n τ x =>
  ((q9 ((n:ℝ)+1) x:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)
 have h3:∀ n:ℕ,∀ τ∈Icc (-l) l,MemLp (fn n τ) 2 vl:=λ n τ hτ=>by
  refine (qF s hτ).mono ?_ (oF λ x=>?_)
  ·have hi:Continuous (s.u τ):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];exact f.continuous
   exact ((cOR.comp (qr ((n:ℝ)+1)).continuous).mul (((cOR.comp hi.norm).pow 4).mul hi)).aestronglyMeasurable
  ·dsimp only [fn]
   rw[nM,norm_real,rN (w0 _ _)];exact mL1L (nN _) (w3 _ _)
 let NLn:ℕ→ℝ → L2R3:=λ n τ =>
  if h:MemLp (fn n τ) 2 vl then h.toLp (fn n τ) else 0
 have h9:∀ n:ℕ,ContinuousOn (NLn n) (Icc (-l) l):=by
  intro n;set R:ℝ:=(n:ℝ)+1;have hR:0<R:=by positivity
  have hh:IsCompact (Icc (-l) l ×ˢ closedBall (0:R3) (2*R)):=
   isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩:=hh.exists_bound_of_continuousOn (h7.mono (prod_mono_right (subset_univ _)));set B0:=max B 0
  have hB0:∀ τ∈Icc (-l) l,∀ x∈closedBall (0:R3) (2*R),‖s.u τ x‖≤B0:=λ τ hτ x hx =>
   (hB (τ,x) ⟨hτ,hx⟩).trans (lML _ _)
  have h8:Integrable (λ x:R3=>if ‖x‖≤2*R then (1:ℝ) else 0) vl:=by
   have hq:(λ x:R3=>if ‖x‖≤2*R then (1:ℝ) else 0) = (closedBall (0:R3) (2*R)).indicator (λ _=>(1:ℝ)):=by
    ext x;simp[indicator,mem_closedBall,dZR]
   rw[hq];exact (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
  intro τ₀ hτ₀;rw[ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have hsq:∀ τ∈Icc (-l) l,‖NLn n τ - NLn n τ₀‖^2=∫ x:R3,‖fn n τ x-fn n τ₀ x‖^2:=λ τ hτ=>by
   have h1:=h3 n τ hτ;have h0:=h3 n τ₀ hτ₀
   have hae:((NLn n τ - NLn n τ₀:L2R3):R3→ℂ) =ᵐ[vl] λ x=>fn n τ x-fn n τ₀ x:=by
    simp only[NLn,dif_pos h1,dif_pos h0];filter_upwards [Lp.coeFn_sub (h1.toLp (fn n τ)) (h0.toLp (fn n τ₀)),h1.coeFn_toLp,h0.coeFn_toLp] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc]
   have hd:=(lpM (NLn n τ - NLn n τ₀)).ae_eq hae
   have h2:eLpNorm ((NLn n τ - NLn n τ₀:L2R3):R3→ℂ) 2 vl = (∫⁻ x:R3,eR (‖fn n τ x-fn n τ₀ x‖^2))^(1/2:ℝ):=by
    rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
   rw[lpN,← toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi hd.norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have h4:Tendsto (λ τ=>∫ x:R3,‖fn n τ x-fn n τ₀ x‖^2) (𝓝[Icc (-l) l] τ₀) (𝓝 0):=by
   have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw[h0]
   refine tendsto_integral_filter_of_dominated_convergence (λ x=>(2*B0^5)^2*if ‖x‖≤2*R then (1:ℝ) else 0) (eventually_nhdsWithin_of_forall λ τ hτ =>
     (((h3 n τ hτ).aestronglyMeasurable.sub (h3 n τ₀ hτ₀).aestronglyMeasurable).norm.pow 2))
    (eventually_nhdsWithin_of_forall λ τ hτ=>oF λ x=>by
     rw[rN (sN _)]
     by_cases hx:‖x‖≤2*R
     ·rw[if_pos hx,mul_one]
      have hxB:x∈closedBall (0:R3) (2*R):=by simpa [mem_closedBall,dZR]
      have hle:‖fn n τ x-fn n τ₀ x‖≤2*B0^5:=by
       have hpt:∀ σ∈Icc (-l) l,‖fn n σ x‖≤B0^5:=λ σ hσ=>by
        dsimp only [fn];rw[nM,nM,norm_pow,norm_real,norm_real,rN (w0 _ _),rN (nN _)]
        calc
         q9 R x*(‖s.u σ x‖^4*‖s.u σ x‖)
          ≤ 1*(B0^4*B0):=mul_le_mul (w3 _ _)
           (mul_le_mul (pLP (nN _) (hB0 σ hσ x hxB) 4) (hB0 σ hσ x hxB)
            (nN _) (by positivity)) (by positivity) zero_le_one
         _=B0^5:=by ring
       exact (nS _ _).trans (by linarith [hpt τ hτ,hpt τ₀ hτ₀])
      exact pLP (nN _) hle 2
     ·rw[if_neg hx,mul_zero]
      have hχ0:q9 ((n:ℝ)+1) x=0:=qy hR (le_of_not_ge hx);simp[fn,hχ0])
    (h8.const_mul _)
    (oF λ x=>by
     have hj:ContinuousOn (λ τ=>s.u τ x) (Icc (-l) l):=
      h7.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,mem_univ x⟩)
     have hk:ContinuousOn (λ τ=>fn n τ x) (Icc (-l) l):=
      continuousOn_const.mul (((cOR.comp_continuousOn hj.norm).pow 4).mul hj)
     have h1:=((hk τ₀ hτ₀).tendsto.sub (tendsto_const_nhds (x:=fn n τ₀ x))).norm.pow 2;simpa using h1)
  have h6:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at h6;refine h6.congr' (eventually_nhdsWithin_of_forall λ τ hτ=>?_);dsimp only [Function.comp_apply];rw[← hsq τ hτ,rSqS (nN _)]
 have h5:∀ τ∈Icc (-l) l,Tendsto (λ n=>NLn n τ) atTop (𝓝 (qG s τ)):=by
  intro τ hτ;rw[tendsto_iff_norm_sub_tendsto_zero]
  have hsq:∀ n:ℕ,‖NLn n τ - qG s τ‖^2 =
    ∫ x:R3,(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=λ n=>by
   have h1:=h3 n τ hτ;have h2:=qF s hτ
   have hae:((NLn n τ - qG s τ:L2R3):R3→ℂ) =ᵐ[vl] λ x=>((q9 ((n:ℝ)+1) x-1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x):=by
    simp only[NLn,dif_pos h1,qG,dif_pos h2];filter_upwards [Lp.coeFn_sub (h1.toLp (fn n τ)) (h2.toLp (λ x=>‖s.u τ x‖^4*s.u τ x)),h1.coeFn_toLp,h2.coeFn_toLp] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc];dsimp only [fn];push_cast;ring
   have hd:=(lpM (NLn n τ - qG s τ)).ae_eq hae
   have hpt:∀ x:R3,‖((q9 ((n:ℝ)+1) x-1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)‖^2 = (1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=λ x=>by
    rw[nM,nM,norm_pow,norm_real,norm_real,norm_eq_abs,rN (nN _),mul_pow,sq_abs];ring
   have hp:Integrable (λ x:R3=>(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10) vl:=
    hd.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact hpt x)
   have he:eLpNorm ((NLn n τ - qG s τ:L2R3):R3→ℂ) 2 vl = (∫⁻ x:R3,eR ((1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10))^(1/2:ℝ):=by
    rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two,hpt]
   rw[lpN,← toReal_pow,he,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi hp (oF λ _=>by positivity),
    toR (iN λ _=>by positivity)]
  have hg:Integrable (λ x:R3=>‖s.u τ x‖^10) vl:=by
   have h:=(qF s hτ).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
  have h4:Tendsto (λ n:ℕ=>∫ x:R3,(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10)
    atTop (𝓝 0):=by
   have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw[h0]
   refine tDOM (λ x=>‖s.u τ x‖^10) (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];exact (((cC.sub (qr _).continuous).pow 2).mul (f.continuous.norm.pow 10)).aestronglyMeasurable)
    hg
    (λ n=>oF λ x=>by
     rw[rN (by positivity)]
     have ho:(1-q9 ((n:ℝ)+1) x)^2≤1:=by
      have h0:=w0 ((n:ℝ)+1) x;have h1:=w3 ((n:ℝ)+1) x;nlinarith
     exact mL1L (by positivity) ho)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have hle:‖x‖≤(n:ℝ)+1:=by
      have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qP (by positivity) hle];ring)
  have h6:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at h6;refine h6.congr λ n=>?_;dsimp only [Function.comp_apply];rw[← hsq n,rSqS (nN _)]
 have hm:ASM (qG s) (vl.restrict (Icc (-l) l)):=
  aestronglyMeasurable_of_tendsto_ae atTop
   (λ n=>(h9 n).aestronglyMeasurable mIcc)
   (aRoM mIcc h5)
 have hg:IgO (λ τ=>1+∫ x:R3,‖s.u τ x‖^10) (Icc (-l) l) vl:=
  (iOC (hs:=measure_Icc_lt_top.ne)).add s.L10_loc
 refine hg.mono' hm (aRoM mIcc λ τ hτ=>?_);have hl:=zZ s hτ;have hle:‖qG s τ‖≤1+‖qG s τ‖^2:=by nlinarith [sN (‖qG s τ‖-1)]
 linarith
lemma qw (ψ:SW R3 ℂ) (τ:ℝ):
  Continuous (q3 ψ τ):=by
 have h:q3 ψ τ=uncurry (q3 ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (qK ψ).comp (Continuous.prodMk_right τ)
lemma wn (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ):
  Continuous (q4 ψ j τ):=by
 have h:q4 ψ j τ=uncurry (q4 ψ j) ∘ Prod.mk τ:=rfl;rw[h];exact (wy ψ j).comp (Continuous.prodMk_right τ)
lemma z6 (ψ:SW R3 ℂ) (τ:ℝ):
  Continuous (ql ψ τ):=by
 have h:ql ψ τ=uncurry (ql ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (wx ψ).comp (Continuous.prodMk_right τ)
def qz (R:ℝ) (j:Fin 3) (x:R3):ℝ:=
 deriv (λ a:ℝ=>q9 R (x+a • single j (1:ℝ))) 0
def we (R:ℝ) (j:Fin 3) (x:R3):ℝ:=
 deriv (λ a:ℝ=>qz R j (x+a • single j (1:ℝ))) 0
lemma zj (R:ℝ) (j:Fin 3) (x:R3):
  qz R j x=fderiv ℝ (q9 R) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ);have h0:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((qr R).differentiable (by norm_num) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 h0).deriv
lemma wv (R:ℝ) (j:Fin 3):ContDiff ℝ 1 (qz R j):=by
 have heq:qz R j=λ x=>fderiv ℝ (q9 R) x (single j (1:ℝ)):=
  funext (zj R j)
 rw[heq];exact qf (qr R) _
lemma za (R:ℝ) (j:Fin 3):Continuous (qz R j):=
 (wv R j).continuous
lemma zi (R:ℝ) (j:Fin 3) (x:R3):
  we R j x=fderiv ℝ (qz R j) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ);have h0:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (qz R j) (fderiv ℝ (qz R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((wv R j).differentiable (by simp) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 h0).deriv
lemma z9 (R:ℝ) (j:Fin 3):Continuous (we R j):=by
 have heq:we R j=λ x=>fderiv ℝ (qz R j) x (single j (1:ℝ)):=
  funext (zi R j)
 rw[heq];exact ((wv R j).continuous_fderiv (by simp)).clm_apply cC
lemma qQ {a b R:ℝ} (_hR:0<R) {H:ℝ→R3→ℂ}
  (hH_cont:ContinuousOn (uncurry H) (Icc a b ×ˢ univ))
  (hH_supp:∀ τ∈Icc a b,∀ x:R3,2*R<‖x‖→H τ x=0):
  ContinuousOn (λ τ=>∫ x:R3,H τ x) (Icc a b):=by
 have h1:IsCompact (Icc a b ×ˢ closedBall (0:R3) (2*R)):=
  isCompact_Icc.prod (isCompact_closedBall _ _)
 obtain ⟨B,hB⟩:=h1.exists_bound_of_continuousOn (hH_cont.mono (prod_mono_right (subset_univ _)));set B0:=max B 0
 have h0:Integrable ((closedBall (0:R3) (2*R)).indicator (λ _=>B0)) vl:=
  (iiIff mCB).mpr
   (iOC (hs:=measure_closedBall_lt_top.ne))
 intro τ₀ hτ₀
 refine tendsto_integral_filter_of_dominated_convergence ((closedBall (0:R3) (2*R)).indicator (λ _=>B0)) (eventually_nhdsWithin_of_forall λ τ hτ=>by
   have hc:Continuous (H τ):=continuousOn_univ.mp (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (λ x _=>⟨hτ,mem_univ x⟩));exact hc.aestronglyMeasurable)
  (eventually_nhdsWithin_of_forall λ τ hτ=>oF λ x=>by
   by_cases hx:x∈closedBall (0:R3) (2*R)
   ·rw[iM hx]
    exact (hB (τ,x) ⟨hτ,hx⟩).trans (lML _ _)
   ·rw[iNM hx]
    have hgt:2*R<‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hx
    rw[hH_supp τ hτ x hgt,nZ])
  h0
  (oF λ x=>by
   have hc:ContinuousOn (λ τ=>H τ x) (Icc a b):=
    hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,mem_univ x⟩)
   exact (hc τ₀ hτ₀).tendsto)
lemma vf (f:SW R3 ℂ):
  ∫ x:R3,‖(f:R3→ℂ) x‖^2/(‖x‖^2+1) ≤
   4*∫ x:R3,∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
 have hq:∀ x:R3,DifferentiableAt ℝ (f:R3→ℂ) x:=λ x =>
  (f.smooth 1).differentiable (by norm_num) x
 have h4:∀ x:R3,‖x‖^2=∑ j:Fin 3,(x j)^2:=λ x=>by
  rw[EuclideanSpace.norm_sq_eq];exact fSC rfl λ j _=>by rw[rNA,sq_abs]
 have h6:∀ j:Fin 3,Integrable (λ x:R3=>‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) vl:=λ j =>
  (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 vl |>.norm.integrable_sq
 have h0:Integrable (λ x:R3=>‖(f:R3→ℂ) x‖^2) vl:=
  (f.memLp 2 vl).norm.integrable_sq
 have he:∀ j:Fin 3,∫ x:R3,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
   - ∫ x:R3,(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ):=λ j=>by
  set v:R3:=single j (1:ℝ);let a:R3→ℝ:=λ x=>x j/(‖x‖^2+1);let a':R3→ℝ:=λ x=>(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2;let b:R3→ℝ:=λ x=>‖(f:R3→ℂ) x‖^2;let b':R3→ℝ:=λ x=>2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x v⟫_ℝ
  have hu:∀ x:R3,|a x|≤1:=λ x=>by
   dsimp only [a];rw[abs_div,aOP (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)]
   have hxj:|x j|≤‖x‖:=by
    have:=pNL x j;simpa [rNA] using this
   nlinarith only [sN (‖x‖-1),hxj,abs_nonneg (x j)]
  have hx:∀ x:R3,|a' x|≤2:=λ x=>by
   dsimp only [a'];rw[abs_div,aOP (by positivity:(0:ℝ)<(‖x‖^2+1)^2),div_le_iff₀ (by positivity)];have hxj:(x j)^2≤‖x‖^2:=by rw[h4];exact Finset.single_le_sum (λ i _=>sN (x i)) (Finset.mem_univ j)
   have h1:‖x‖^2+1-2*(x j)^2≤2*(‖x‖^2+1)^2:=by nlinarith only [sN ‖x‖,sN (x j)]
   have h2:-(2*(‖x‖^2+1)^2)≤‖x‖^2+1-2*(x j)^2:=by nlinarith only [hxj,sN ‖x‖]
   exact abs_le.mpr ⟨h2,h1⟩
  have hg:Continuous a:=(pCA 2 (λ _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (λ x=>by positivity)
  have hl:Continuous a':=
   (((cN.pow 2).add cC).sub
    (cC.mul ((pCA 2 (λ _:Fin 3=>ℝ) j).pow 2))).div
    (((cN.pow 2).add cC).pow 2) (λ x=>by positivity)
  have hf:Continuous b:=f.continuous.norm.pow 2
  have hk:Continuous b':=
   cC.mul (f.continuous.inner
    (SchwartzMap.evalCLM ℝ R3 ℂ v (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous)
  have hr:Integrable (λ x=>a x*b x) vl:=
   h0.mono' (hg.mul hf).aestronglyMeasurable (oF λ x=>by
    rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)];exact mL1L (sN _) (hu x))
  have hc:Integrable (λ x=>a' x*b x) vl:=
   (h0.const_mul 2).mono' (hl.mul hf).aestronglyMeasurable (oF λ x=>by
    rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)];exact mR (hx x) (sN _))
  have hb:Integrable (λ x=>a x*b' x) vl:=by
   refine (h0.add (h6 j)).mono' (hg.mul hk).aestronglyMeasurable (oF λ x=>?_);rw[rNA,abs_mul]
   have p1:|b' x|≤‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x v‖^2:=by
    dsimp only [b'];rw[abs_mul,aOP (by norm_num:(0:ℝ)<2)]
    have hcs:|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x v⟫_ℝ| ≤
      ‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x v‖:=abs_real_inner_le_norm _ _
    nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖-‖fderiv ℝ (f:R3→ℂ) x v‖)]
   exact (mL1L (abs_nonneg _) (hu x)).trans p1
  let e_j:R3 ≃ᵐ ℝ × (Fin 2→ℝ):=
   (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (λ _:Fin 3=>ℝ) j)
  have ha:MeasurePreserving e_j (vl:Measure R3) ((vl:Measure ℝ).prod vl):=
   (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (λ _:Fin 3=>ℝ) j)
  have hn:∀ (F:R3→ℝ),Integrable F vl → ∫ x:R3,F x=∫ y:Fin 2→ℝ,∫ t:ℝ,F (e_j.symm (t,y)):=λ F hF=>by
   rw[← ha.symm.integral_comp e_j.symm.measurableEmbedding F];exact integral_prod_symm _ ((ha.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF)
  rw[hn _ hc,hn _ hb,← integral_neg];refine iCA ?_;have h1:=((ha.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hr).prod_left_ae;have h2:=((ha.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hc).prod_left_ae;have h3:=((ha.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hb).prod_left_ae
  filter_upwards [h1,h2,h3] with y hy1 hy2 hy3
  have h8:∀ t:ℝ,e_j.symm (t,y)=e_j.symm (0,y)+t • v:=λ t=>by
   ext i;dsimp only [e_j,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
   by_cases hij:i=j
   ·subst hij;simp[v]
   ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp[v,Fin.succAbove_ne]
  set x₀:R3:=e_j.symm (0,y)
  have hz:∀ t:ℝ,HasDerivAt (λ s:ℝ=>x₀+s • v) v t:=λ t=>by
   simpa using (hDI t).smul_const v |>.const_add x₀
  have hw:∀ t:ℝ,HasDerivAt (λ s=>a (e_j.symm (s,y))) (a' (e_j.symm (t,y))) t:=λ t=>by
   have hj:∀ s:ℝ,(e_j.symm (s,y)) j=s:=λ s=>by
    rw[h8 s];simp[x₀,v,e_j,MeasurableEquiv.piFinSuccAbove_symm_apply]
   have ho:∀ s:ℝ,‖e_j.symm (s,y)‖^2=s^2+‖x₀‖^2:=λ s=>by
    rw[h8 s,norm_add_sq_real,norm_smul,rNA,PiLp.norm_single,norm_one,mul_one,sq_abs,inner_smul_right,EuclideanSpace.inner_single_right,one_mul];have p2:x₀ j=0:=by dsimp only [x₀,e_j];simp[MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp[p2,add_comm]
   have heq:(λ s:ℝ=>a (e_j.symm (s,y)))=λ s=>s/(s^2+(‖x₀‖^2+1)):=by ext s;dsimp only [a];rw[hj s,ho s];ring
   rw[heq];have hd1:HasDerivAt (λ s:ℝ=>s^2+(‖x₀‖^2+1)) (2*t) t:=by simpa using ((hasDerivAt_pow 2 t).add_const (‖x₀‖^2+1))
   have hd:=(hDI t).div hd1 (by positivity:t^2+(‖x₀‖^2+1)≠0);exact hd.congr_deriv (by dsimp only [a',id];rw[hj t,ho t];ring)
  have hv:∀ t:ℝ,HasDerivAt (λ s=>b (e_j.symm (s,y))) (b' (e_j.symm (t,y))) t:=λ t=>by
   have heq:(λ s:ℝ=>b (e_j.symm (s,y)))=λ s=>‖(f:R3→ℂ) (x₀+s • v)‖^2:=by ext s;dsimp only [b];rw[h8 s]
   rw[heq]
   have hfd:HasDerivAt (λ s=>(f:R3→ℂ) (x₀+s • v)) (fderiv ℝ (f:R3→ℂ) (x₀+t • v) v) t:=
    (hq (x₀+t • v)).hasFDerivAt.comp_hasDerivAt t (hz t)
   have ho:=hfd.norm_sq;dsimp only [b'];rw[h8 t];simpa [real_inner_comm] using ho
  have p4:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>hw t) (λ t _=>hv t) hy3 hy2 hy1;linarith only [p4]
 have hm:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
   ∫ x:R3,∑ j:Fin 3,-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ):=by
  have hL:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 =
    ∑ j:Fin 3,∫ x:R3,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by
   rw[← intFS]
   ·refine iCA (oF λ x=>?_)
    dsimp only;rw[← Finset.sum_mul,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← fMS,← h4 x];congr 1;push_cast;ring
   ·intro j _
    refine (h0.const_mul 2).mono' (((((cN.pow 2).add cC).sub (cC.mul ((pCA 2 (λ _:Fin 3=>ℝ) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:ℝ)<(‖x‖^2+1)^2).ne')).mul (f.continuous.norm.pow 2)).aestronglyMeasurable (oF λ x=>?_);rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:R3→ℂ) x‖)]
    have hxj:(x j)^2≤‖x‖^2:=by rw[h4];exact Finset.single_le_sum (λ i _=>sN (x i)) (Finset.mem_univ j)
    have hbd:|(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2|≤2:=by
     rw[abs_div,aOP (by positivity:(0:ℝ)<(‖x‖^2+1)^2),div_le_iff₀ (by positivity)];exact abs_le.mpr ⟨by nlinarith only [hxj,sN ‖x‖],by nlinarith only [sN ‖x‖,sN (x j)]⟩
    exact mR hbd (sN _)
  rw[hL];simp_rw [he];rw[Finset.sum_neg_distrib,← intFS]
  ·rw[← integral_neg];refine iCA (oF λ x=>?_)
   dsimp only;rw[← Finset.sum_neg_distrib];refine fSC rfl λ j _=>by ring
  ·intro j _
   refine (h0.add (h6 j)).mono' ((((pCA 2 (λ _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous))).aestronglyMeasurable) (oF λ x=>?_);rw[rNA,abs_mul,abs_mul,aOP (by norm_num:(0:ℝ)<2)]
   have hxj:|x j/(‖x‖^2+1)|≤1:=by
    rw[abs_div,aOP (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)];have h:=pNL x j;simp only[rNA] at h;nlinarith only [sN (‖x‖-1),h,abs_nonneg (x j)]
   have hcs:=abs_real_inner_le_norm ((f:R3→ℂ) x) (fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ)))
   have h2:2*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ| ≤
     ‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
    nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖-‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
   exact (mL1L (by positivity) hxj).trans h2
 have hpt:∀ x:R3,∑ j:Fin 3,-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤ (1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +2*∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=λ x=>by
  have hy:∀ j:Fin 3,-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤ (1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=λ j=>by
   have h1:-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ) ≤
     2*(|x j|/(‖x‖^2+1))*‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖:=by
    calc
     _≤|-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ)|:=le_abs_self _
     _=2*(|x j|/(‖x‖^2+1))*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ|:=by
       rw[abs_mul,abs_neg,abs_div,aOP (by positivity:(0:ℝ)<‖x‖^2+1),abs_mul,aOP (by norm_num:(0:ℝ)<2)]
       ring
     _≤2*(|x j|/(‖x‖^2+1))*(‖(f:R3→ℂ) x‖*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖):=
       mL (abs_real_inner_le_norm _ _) (by positivity)
     _=_:=by ring
   have hsq:((|x j|/(‖x‖^2+1))*‖(f:R3→ℂ) x‖)^2=((x j)^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by rw[mul_pow,div_pow,sq_abs]
   have ht:2*((|x j|/(‖x‖^2+1))*‖(f:R3→ℂ) x‖)*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖ ≤ (1/2)*((|x j|/(‖x‖^2+1))*‖(f:R3→ℂ) x‖)^2+2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
    nlinarith only [sN ((|x j|/(‖x‖^2+1))*‖(f:R3→ℂ) x‖-2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
   rw[hsq] at ht;linarith only [h1,ht]
  calc
   _≤∑ j:Fin 3,((1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +
      2*‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2):=fSL λ j _=>hy j
   _=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 +
      2*∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
     rw[fSA,← fMS,← Finset.sum_mul,← fMS,← Finset.sum_div,← h4 x]
 have hi:Integrable (λ x:R3=>‖(f:R3→ℂ) x‖^2/(‖x‖^2+1)) vl:=
  h0.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC)
   (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).aestronglyMeasurable
   (oF λ x=>by
    rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have h9:Integrable (λ x:R3=>((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) vl:=
  (h0.const_mul 3).mono'
   (((((cN.pow 2).add cC).div (((cN.pow 2).add cC).pow 2)
    (λ x=>(by positivity:(0:ℝ)<(‖x‖^2+1)^2).ne')).mul
    (f.continuous.norm.pow 2))).aestronglyMeasurable
   (oF λ x=>by
    rw[rN (by positivity)];have h1:(‖x‖^2+3)/(‖x‖^2+1)^2≤3:=by rw[div_le_iff₀ (by positivity)];nlinarith only [sN ‖x‖]
    exact mR h1 (sN _))
 have h5:Integrable (λ x:R3=>(1/2:ℝ)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) vl:=
  h0.mono'
   (((cC.mul ((cN.pow 2).div (((cN.pow 2).add cC).pow 2)
    (λ x=>(by positivity:(0:ℝ)<(‖x‖^2+1)^2).ne'))).mul
    (f.continuous.norm.pow 2))).aestronglyMeasurable
   (oF λ x=>by
    rw[rN (by positivity)]
    have h1:(1/2:ℝ)*(‖x‖^2/(‖x‖^2+1)^2)≤1:=by
     have:‖x‖^2/(‖x‖^2+1)^2≤1:=by rw[div_le_one (by positivity)];nlinarith only [sN ‖x‖]
     linarith only [this]
    exact mL1L (sN _) h1)
 have h7:Integrable (λ x:R3=>∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) vl:=
  iFS _ λ j _=>h6 j
 have hh:Integrable (λ x:R3 =>
   ∑ j:Fin 3,-(x j/(‖x‖^2+1))*(2*⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ)) vl:=by
  refine iFS _ λ j _=>?_;refine (h0.add (h6 j)).mono' ((((pCA 2 (λ _:Fin 3=>ℝ) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).neg.mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).continuous))).aestronglyMeasurable) (oF λ x=>?_)
  rw[rNA,abs_mul,abs_neg,abs_mul,aOP (by norm_num:(0:ℝ)<2)]
  have hxj:|x j/(‖x‖^2+1)|≤1:=by
   rw[abs_div,aOP (by positivity:(0:ℝ)<‖x‖^2+1),div_le_one (by positivity)];have h:=pNL x j;simp only[rNA] at h;nlinarith only [sN (‖x‖-1),h,abs_nonneg (x j)]
  have hcs:=abs_real_inner_le_norm ((f:R3→ℂ) x) (fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ)))
  have h2:2*|⟪(f:R3→ℂ) x,fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))⟫_ℝ| ≤
    ‖(f:R3→ℂ) x‖^2+‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
   nlinarith only [hcs,sN (‖(f:R3→ℂ) x‖-‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖)]
  exact (mL1L (by positivity) hxj).trans h2
 have hp:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 ≤ (∫ x:R3,(1/2:ℝ)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2) +2*∫ x:R3,∑ j:Fin 3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2:=by
  rw[hm,← iCM,← integral_add h5 (h7.const_mul 2)];exact iMo hh (h5.add (h7.const_mul 2)) hpt
 have hs:∫ x:R3,(1/2:ℝ)*(‖(f:R3→ℂ) x‖^2/(‖x‖^2+1)) ≤
   ∫ x:R3,(((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 -
    (1/2:ℝ)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2):=by
  refine iMo (hi.const_mul _) (h9.sub h5) λ x=>?_;have p3:0<(‖x‖^2+1)^2:=by positivity
  have hn:((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 - (1/2:ℝ)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2 = ((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=by ring
  rw[hn];have p0:(1/2:ℝ)*(1/(‖x‖^2+1))≤(‖x‖^2/2+3)/(‖x‖^2+1)^2:=by rw[← mul_div_mul_comm,one_mul,div_le_div_iff₀ (by positivity) p3];nlinarith only [sN ‖x‖]
  calc
   (1/2:ℝ)*(‖(f:R3→ℂ) x‖^2/(‖x‖^2+1))
    = ((1/2:ℝ)*(1/(‖x‖^2+1)))*‖(f:R3→ℂ) x‖^2:=by ring
   _≤((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:R3→ℂ) x‖^2:=
     mR p0 (sN _)
 rw[iCM,integral_sub h9 h5] at hs;linarith only [hs,hp]
lemma zS {l:ℝ} (s:Sln l):
    ∃ MH:ℝ,0≤MH∧∀ τ∈Icc (-l) l,∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1)≤MH:=by
  obtain ⟨v,hv⟩:=s.C0H1;obtain ⟨Mv,hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.continuous.norm.continuousOn (s:=Icc (-l) l));set M0:ℝ:=max Mv 0;refine ⟨12*M0^2,by positivity,λ τ hτ=>?_⟩;obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];refine (vf f).trans ?_
  have h4:∫ x:R3,‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2=‖v τ‖^2:=by
    have h2:eLpNorm (v τ:R3→(R3 →L[ℝ] ℂ)) 2 vl = (∫⁻ x:R3,eR (‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2))^(1/2:ℝ):=by
      rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1
      refine lC λ x=>by
        rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
    rw[lpN,← toReal_pow,h2,← eRnc,← eRM',
      show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
      ← eFi (lpM (v τ)).norm.integrable_sq (oF λ _=>sN _),
      toR (iN λ _=>sN _)]
  have h3:∀ j:Fin 3,∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2≤M0^2:=λ j=>by
    have h1:∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2 ≤
        ∫ x:R3,‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖^2:=by
      refine integral_mono_ae ((SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 vl |>.norm.integrable_sq) (lpM (v τ)).norm.integrable_sq ?_;filter_upwards [hv τ hτ] with x hx;rw[← hf,hx]
      have hle:‖((v τ:R3→(R3 →L[ℝ] ℂ)) x) (single j (1:ℝ))‖≤‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖:=by
        calc _≤‖(v τ:R3→(R3 →L[ℝ] ℂ)) x‖*‖single j (1:ℝ)‖:=ContinuousLinearMap.le_opNorm _ _
          _=_:=by rw[PiLp.norm_single,norm_one,mul_one]
      exact pLP (nN _) hle 2
    rw[h4] at h1
    have hnv:‖v τ‖≤M0:=by
      have h:=hMv τ hτ;rw[rN (nN _)] at h;exact h.trans (lML _ _)
    exact h1.trans (pLP (nN _) hnv 2)
  have h0:∀ j:Fin 3,Integrable (λ x:R3=>‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2) vl:=λ j =>
    (SchwartzMap.evalCLM ℝ R3 ℂ (single j (1:ℝ)) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 vl |>.norm.integrable_sq
  rw[intFS _ λ j _=>h0 j]
  have h5:∑ j:Fin 3,∫ x:R3,‖fderiv ℝ (f:R3→ℂ) x (single j (1:ℝ))‖^2≤3*M0^2:=by
    calc _≤∑ _j:Fin 3,M0^2:=fSL λ j _=>h3 j
      _=3*M0^2:=by simp
  linarith only [h5]
lemma zb {R:ℝ} (hR:1≤R) {g u:R3→ℂ}
    (hg_m:ASM g vl) (hu_m:ASM u vl)
    (hu_int:Integrable (λ x:R3=>‖u x‖^2/(‖x‖^2+1)) vl):
    ∫⁻ x in {x:R3 | R≤‖x‖∧‖x‖≤2*R},eR (‖g x‖*‖u x‖) ≤
      (∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:ℝ) *
      eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1))) *
      eR R:=by
  let A:Set R3:={x:R3 | R≤‖x‖∧‖x‖≤2*R}
  have h7:MsS A:=
    (mLe mC cN.measurable).inter
      (mLe cN.measurable mC)
  have hcs:∫⁻ x in A,eR (‖g x‖*‖u x‖) ≤ (∫⁻ x in A,eR (‖g x‖^2))^(1/2:ℝ) *(∫⁻ x in A,eR (‖u x‖^2))^(1/2:ℝ):=by
    have h4:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h1:=lintegral_mul_le_Lp_mul_Lq (vl.restrict A) h4 (hg_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self) (hu_m.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self);refine (lM λ x=>by rw[eRm (nN _)];rfl).trans (h1.trans ?_)
    refine mul_le_mul' ?_ ?_
    · refine ENNReal.rpow_le_rpow (lM λ x=>?_) (by norm_num)
      rw[eRp (nN _) (by norm_num),rpow_two]
    · refine ENNReal.rpow_le_rpow (lM λ x=>?_) (by norm_num)
      rw[eRp (nN _) (by norm_num),rpow_two]
  have h2:∫⁻ x in A,eR (‖u x‖^2) ≤ eR (5*R^2*∫ x:R3,‖u x‖^2/(‖x‖^2+1)):=by
    rw[eRm (by positivity),eFi hu_int (oF λ _=>by positivity),← lCM _ _ eNt]
    refine (sLM h7 λ x hx=>?_).trans (setLIntegral_le_lintegral A _);rw[← eRm (by positivity)];refine eRl ?_;have hx2:‖x‖^2+1≤5*R^2:=by nlinarith only [hx.2,hR,nN x]
    have h6:0<‖x‖^2+1:=by positivity
    rw[mul_div_assoc',le_div_iff₀ h6];nlinarith only [hx2,sN ‖u x‖]
  have h0:(∫⁻ x in A,eR (‖u x‖^2))^(1/2:ℝ) ≤ eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1)))*eR R:=by
    refine (ENNReal.rpow_le_rpow h2 (by norm_num:(0:ℝ)≤1/2)).trans_eq ?_;have h5:0≤∫ x:R3,‖u x‖^2/(‖x‖^2+1):=iN λ _=>by positivity
    rw[eRp (by positivity) (by norm_num),← Real.sqrt_eq_rpow,← eRm (rSqN _)];congr 1
    rw[show 5*R^2*∫ x:R3,‖u x‖^2/(‖x‖^2+1) =
        (5*∫ x:R3,‖u x‖^2/(‖x‖^2+1))*R^2 by ring,
      rSqM (by positivity),rSqS (by linarith only [hR])]
  have h3:(∫⁻ x in A,eR (‖g x‖^2))^(1/2:ℝ) ≤ (∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:ℝ):=
    ENNReal.rpow_le_rpow (lintegral_mono_set λ _ hx=>hx.1) (by norm_num)
  calc ∫⁻ x in A,eR (‖g x‖*‖u x‖)
      ≤ _:=hcs
    _≤(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:ℝ) *
        (eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1)))*eR R):=
        mul_le_mul' h3 h0
    _=_:=by ring
def wl {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∫ x:R3,(q9 R x:ℂ)*sR (q3 ψ (σ - t) x)*s.u σ x
def wo {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∑ j:Fin 3,∫ x:R3,((we R j x:ℂ)*sR (q3 ψ (σ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (σ - t) x))*s.u σ x
def wP {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∫ x:R3,(q9 R x:ℂ)*sR (q3 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)
lemma zJ {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (wl s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q3 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine qQ hR (H:=λ σ x=>(q9 R x:ℂ)*sR (q3 ψ (σ - t) x)*s.u σ x) ?_ ?_
 ·exact (((cOR.comp ((qr R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx;rw[qy hR hx.le,cO0,zero_mul,zero_mul]
lemma wU {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (wP s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q3 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 have h0:=s.smooth.continuousOn;refine qQ hR (H:=λ σ x=>(q9 R x:ℂ)*sR (q3 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)) ?_ ?_
 ·exact (((cOR.comp ((qr R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul
   (((cOR.comp_continuousOn h0.norm).pow 4).mul h0)
 ·intro σ _ x hx;rw[qy hR hx.le,cO0,zero_mul,zero_mul]
lemma wN {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (wo s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q3 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine continuousOn_finsetSum _ λ j _=>?_
 have hD1:Continuous (λ p:ℝ × R3=>q4 ψ j (p.1-t) p.2):=
  (wy ψ j).comp ((cFst.sub cC).prodMk cSnd)
 refine qQ hR (H:=λ σ x=>((we R j x:ℂ)*sR (q3 ψ (σ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (σ - t) x))*s.u σ x) ?_ ?_
 ·exact ((((cOR.comp ((z9 R j).comp cSnd)).mul
   (cCC.comp hφ)).add
   ((cC.mul (cOR.comp ((za R j).comp cSnd))).mul
    (cCC.comp hD1))).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx
  have h0:=w8 hR j (Or.inr hx);change qz R j x=0∧we R j x=0 at h0;rw[h0.1,h0.2];simp
lemma zm {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R) {τ:ℝ} (hτ:τ∈Ioo (-l) l):
  HasDerivAt (wl s ψ t R)
   (∫ x:R3,(q9 R x:ℂ) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) τ:=by
 have hτ_icc:τ∈Icc (-l) l:=Ioo_subset_Icc_self hτ;set ε:ℝ:=min (τ - (-l)) (l - τ)/2
 have hε_pos:0<ε:=by
  dsimp only [ε];have h1:0<τ - (-l):=by linarith [hτ.1]
  have h2:0<l - τ:=by linarith [hτ.2]
  linarith [lt_min h1 h2]
 have h6:Icc (τ - ε) (τ+ε) ⊆ Ioo (-l) l:=λ σ hσ=>by
  have h1:ε≤(τ - (-l))/2:=dLD (min_le_left _ _) (by norm_num);have h2:ε≤(l - τ)/2:=dLD (min_le_right _ _) (by norm_num);exact ⟨by linarith [hσ.1,hτ.1],by linarith [hσ.2,hτ.2]⟩
 have h0:Metric.ball τ ε ⊆ Icc (τ - ε) (τ+ε):=λ σ hσ=>by
  rw[mem_ball,Real.dist_eq,abs_lt] at hσ;exact ⟨by linarith,by linarith⟩
 have h5:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set R3)):=isOpen_Ioo.prod isOpen_univ
 have h7:ContDiffOn ℝ 2 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=
  (s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (prod_mono_left Ioo_subset_Icc_self)
 have ha:ContinuousOn (λ p:ℝ × R3=>fderiv ℝ (uncurry s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=by
  have hi:ContDiffOn ℝ 1 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=h7.of_le (by norm_num)
  have h1:ContinuousOn (fderiv ℝ (uncurry s.u)) (Ioo (-l) l ×ˢ univ):=
   (hi.continuousOn_fderivWithin h5.uniqueDiffOn (by simp)).congr λ p hp =>
    (fderivWithin_of_isOpen h5 hp).symm
  exact h1.clm_apply continuousOn_const
 have h8:∀ σ∈Ioo (-l) l,∀ x:R3,HasDerivAt (λ r:ℝ=>s.u r x) (fderiv ℝ (uncurry s.u) (σ,x) (1,0)) σ:=λ σ hσ x=>by
  have hg:DifferentiableAt ℝ (uncurry s.u) (σ,x):=
   (h7.differentiableOn (by norm_num)).differentiableAt
    (h5.mem_nhds ⟨hσ,mem_univ x⟩)
  exact hg.hasFDerivAt.comp_hasDerivAt σ ((hDI σ).prodMk (hasDerivAt_const σ x))
 let K:Set (ℝ × R3):=Icc (τ - ε) (τ+ε) ×ˢ closedBall (0:R3) (2*R);have h9:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _);have hd:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono h6 (subset_univ _);obtain ⟨Bu,hBu⟩:=h9.exists_bound_of_continuousOn (h7.continuousOn.mono hd);obtain ⟨But,hBut⟩:=h9.exists_bound_of_continuousOn (ha.mono hd)
 have hφ_cont:Continuous (λ p:ℝ × R3=>q3 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 have hφt_cont:Continuous (λ p:ℝ × R3=>ql ψ (p.1-t) p.2):=
  (wx ψ).comp ((cFst.sub cC).prodMk cSnd)
 obtain ⟨Bφ,hBφ⟩:=h9.exists_bound_of_continuousOn hφ_cont.continuousOn;obtain ⟨Bφt,hBφt⟩:=h9.exists_bound_of_continuousOn hφt_cont.continuousOn;set M0:ℝ:=max Bφt 0*max Bu 0+max Bφ 0*max But 0
 have hc:Integrable ((closedBall (0:R3) (2*R)).indicator (λ _=>M0)) vl:=
  (iiIff mCB).mpr
   (iOC (hs:=measure_closedBall_lt_top.ne))
 have hb:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=τ) (s:=Metric.ball τ ε) (ball_mem_nhds τ hε_pos) (F:=λ σ x=>(q9 R x:ℂ)*sR (q3 ψ (σ - t) x)*s.u σ x) (F':=λ σ x=>(q9 R x:ℂ) *(sR (ql ψ (σ - t) x)*s.u σ x +sR (q3 ψ (σ - t) x)*fderiv ℝ (uncurry s.u) (σ,x) (1,0))) (bound:=(closedBall (0:R3) (2*R)).indicator (λ _=>M0))
  (Filter.eventually_of_mem (ball_mem_nhds τ hε_pos) λ σ hσ=>by
   have hσ_icc:σ∈Icc (-l) l:=Ioo_subset_Icc_self (h6 (h0 hσ));obtain ⟨f,hf⟩:=s.schwartz σ hσ_icc;rw[hf];have h1:Continuous (q3 ψ (σ - t)):=qw ψ (σ - t);exact (((cOR.comp (qr R).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  (by
   obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];have h1:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);exact (((cOR.comp (qr R).continuous).mul (cCC.comp h1)).mul f.continuous).integrable_of_hasCompactSupport ((((wc hR).comp_left cO0).mul_right).mul_right))
  (by
   have h1:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);have h2:Continuous (ql ψ (τ - t)):=z6 ψ (τ - t)
   have h3:Continuous (λ x=>s.u τ x):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];exact f.continuous
   have h4:Continuous (λ x=>fderiv ℝ (uncurry s.u) (τ,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x =>
     (ha.continuousAt (h5.mem_nhds ⟨hτ,mem_univ x⟩)).comp
      (cC.prodMk cId).continuousAt
   exact ((cOR.comp (qr R).continuous).mul (((cCC.comp h2).mul h3).add ((cCC.comp h1).mul h4))).aestronglyMeasurable)
  (oF λ x σ hσ=>by
   by_cases hx:x∈closedBall (0:R3) (2*R)
   ·rw[iM hx]
    have hpK:(σ,x)∈K:=⟨h0 hσ,hx⟩;rw[nM,norm_real,rN (w0 R x)];refine (mL1L (nN _) (w3 R x)).trans ((nA _ _).trans ?_);rw[nM,nM,nCj,nCj]
    exact add_le_add (mul_le_mul ((hBφt (σ,x) hpK).trans (lML _ _)) ((hBu (σ,x) hpK).trans (lML _ _)) (nN _) (lMR _ _)) (mul_le_mul ((hBφ (σ,x) hpK).trans (lML _ _)) ((hBut (σ,x) hpK).trans (lML _ _)) (nN _) (lMR _ _))
   ·rw[iNM hx]
    have hgt:2*R≤‖x‖:=by
     have:¬ ‖x‖≤2*R:=by simpa [mem_closedBall,dZR] using hx
     linarith
    rw[qy hR hgt,cO0,zero_mul,nZ])
  hc
  (oF λ x σ hσ=>by
   have hσ_ioo:σ∈Ioo (-l) l:=h6 (h0 hσ)
   have hφ_der:HasDerivAt (λ r:ℝ=>sR (q3 ψ (r-t) x)) (sR (ql ψ (σ - t) x)) σ:=by
    have hh:HasDerivAt (λ r:ℝ=>r-t) 1 σ:=(hDI σ).sub_const t;have h1:HasDerivAt (λ r:ℝ=>q3 ψ (r-t) x) (ql ψ (σ - t) x) σ:=by simpa [Function.comp_def] using (zd ψ (σ - t) x).scomp σ hh
    simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt σ h1
   have he:=(hφ_der.mul (h8 σ hσ_ioo x)).const_mul (q9 R x:ℂ);exact he.congr_of_eventuallyEq (oF λ r=>by simp[Pi.mul_apply,mul_assoc]))
 have heq:(∫ x:R3,(q9 R x:ℂ) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*fderiv ℝ (uncurry s.u) (τ,x) (1,0))) =
   ∫ x:R3,(q9 R x:ℂ) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ):=
  iCA (oF λ x=>by dsimp only;rw[(h8 τ hτ x).deriv])
 rw[← heq];exact hb.2
lemma v4 {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R) {τ:ℝ} (hτ:τ∈Icc (-l) l):
  (∫ x:R3,(q9 R x:ℂ) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ)) =
  cI*wo s ψ t R τ - cI*wP s ψ t R τ:=by
 obtain ⟨f,hf⟩:=s.schwartz τ hτ;have h3:ContDiff ℝ 2 (s.u τ):=by rw[hf];exact f.smooth 2
 have h0:Continuous (s.u τ):=h3.continuous;let g:R3→ℂ:=λ x=>(q9 R x:ℂ)*sR (q3 ψ (τ - t) x)
 have h5:ContDiff ℝ 2 g:=
  (Complex.ofRealCLM.contDiff.comp (qr R)).mul
   (Complex.conjCLE.contDiff.comp (zB ψ (τ - t)))
 have h2:HCS g:=
  ((wc hR).comp_left cO0).mul_right
 have hm:∀ x:R3,deriv (s.u · x) τ =
   cI*Δ (s.u τ) x-cI*(‖s.u τ x‖^4*s.u τ x):=λ x=>by
  have hj:=congrArg (λ z:ℂ=>-cI*z) (s.solution τ hτ x);simp only[mul_add,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul] at hj
  linear_combination hj
 have hdt_φ:∀ x:R3,sR (ql ψ (τ - t) x) =
   -cI*∑ j:Fin 3,sR (qv ψ j (τ - t) x):=λ x=>by
  rw[wQ,map_mul,Complex.conj_I,map_sum]
 have h8:∀ x:R3,(q9 R x:ℂ) *(sR (ql ψ (τ - t) x)*s.u τ x +sR (q3 ψ (τ - t) x)*deriv (s.u · x) τ) =
   cI*(∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x)) -
   cI*((q9 R x:ℂ)*sR (q3 ψ (τ - t) x) *(‖s.u τ x‖^4*s.u τ x)):=λ x=>by
  rw[hm x,hdt_φ x,wJ h3 x]
  have hh:(q9 R x:ℂ)*(-cI*∑ j:Fin 3,sR (qv ψ j (τ - t) x))*s.u τ x +(q9 R x:ℂ)*sR (q3 ψ (τ - t) x) *(cI*∑ j:Fin 3,deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0) =
    cI*∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x):=by
   simp only[g,fMS,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub];rw[← fSA,← Finset.sum_sub_distrib];refine fSC rfl λ j _=>by ring
  linear_combination hh
 have hn:∀ j:Fin 3,Continuous (λ x=>qv ψ j (τ - t) x):=λ j=>by
  let Fψ:SW R3 ℂ:=𝓕 ψ
  have ho:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
  refine continuous_of_dominated (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ ho ?_
  ·intro x
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
    cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qd (τ - t))).mul Fψ.continuous)).aestronglyMeasurable
  ·intro x
   exact oF λ ξ=>by
    simp only[cSmd,nM,qb,qe,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
    have hle:(ξ j)^2≤‖ξ‖^2:=by
     have h1:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
     nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
    exact mL (mR hle (nN _)) (by positivity)
  ·exact oF λ ξ =>
    (cfC.comp (cC.inner cId)).smul cC
 have hg:∀ (f0:R3→ℂ),ContDiff ℝ 2 f0→∀ (j:Fin 3) (x:R3),deriv (λ a:ℝ=>deriv (λ b:ℝ=>f0 ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 =
   fderiv ℝ (λ y=>fderiv ℝ f0 y (single j (1:ℝ))) x (single j (1:ℝ)):=
  λ f0 hf0 j x=>by
   set v:R3:=single j (1:ℝ)
   have hd1:∀ y:R3,deriv (λ b:ℝ=>f0 (y+b • v)) 0=fderiv ℝ f0 y v:=λ y=>by
    have h4:HasDerivAt (λ b:ℝ=>y+b • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
    have hfd:HasFDerivAt f0 (fderiv ℝ f0 y) (y+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact (hf0.differentiable (by norm_num) y).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 h4).deriv
   simp_rw [hd1];have h4:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
   have hp:=qf hf0 v;have hfd:HasFDerivAt (λ y=>fderiv ℝ f0 y v) (fderiv ℝ (λ y=>fderiv ℝ f0 y v) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact (hp.differentiable (by simp) x).hasFDerivAt
   exact (hfd.comp_hasDerivAt 0 h4).deriv
 have h9:∀ j:Fin 3,Integrable (λ x:R3 =>
   g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0) vl:=λ j=>by
  simp_rw [hg (s.u τ) h3 j]
  exact (h5.continuous.mul (((qf h3 _).continuous_fderiv (by simp)).clm_apply
   cC)).integrable_of_hasCompactSupport h2.mul_right
 have h6:∀ j:Fin 3,Integrable (λ x:R3 =>
   (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x) vl:=λ j =>
  (((cOR.comp (qr R).continuous).mul
   (cCC.comp (hn j))).mul h0).integrable_of_hasCompactSupport
    ((((wc hR).comp_left cO0).mul_right).mul_right)
 have hi:Integrable (λ x:R3 =>
   (q9 R x:ℂ)*sR (q3 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x)) vl:=
  (h5.continuous.mul (((cOR.comp h0.norm).pow 4).mul h0)).integrable_of_hasCompactSupport
   h2.mul_right
 have hb:Integrable (λ x:R3=>∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x)) vl:=
  iFS _ λ j _=>(h9 j).sub (h6 j)
 rw[iCA (oF h8),integral_sub (hb.const_mul cI) (hi.const_mul cI),iCM,iCM]
 have ha:∫ x:R3,∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x) =
   ∑ j:Fin 3,∫ x:R3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
    (q9 R x:ℂ)*sR (qv ψ j (τ - t) x)*s.u τ x):=
  intFS Finset.univ λ j _=>(h9 j).sub (h6 j)
 rw[ha];congr 2;refine fSC rfl λ j _=>?_;rw[integral_sub (h9 j) (h6 j),v2 h5 h2 h3 j];set v:R3:=single j (1:ℝ)
 have hχ_d1:∀ y:R3,HasDerivAt (λ b:ℝ=>(q9 R (y+b • v):ℂ)) ((qz R j y:ℝ):ℂ) 0:=λ y=>by
  have h4:HasDerivAt (λ b:ℝ=>y+b • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) y) (y+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((qr R).differentiable (by norm_num) y).hasFDerivAt
  have h7:=hfd.comp_hasDerivAt 0 h4;have hd:fderiv ℝ (q9 R) y v=qz R j y:=(zj R j y).symm;rw[hd] at h7;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h7
 have hl:∀ y:R3,deriv (λ b:ℝ=>g (y+b • v)) 0 = (qz R j y:ℂ)*sR (q3 ψ (τ - t) y) +(q9 R y:ℂ)*sR (q4 ψ j (τ - t) y):=λ y=>by
  have hφ_d1:HasDerivAt (λ b:ℝ=>sR (q3 ψ (τ - t) (y+b • v))) (sR (q4 ψ j (τ - t) y)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ - t) y)
  have hd:=((hχ_d1 y).mul hφ_d1).deriv;change deriv (λ b:ℝ=>g (y+b • v)) 0=_ at hd;simpa only [zero_smul,add_zero] using hd
 have hk:∀ x:R3,deriv (λ a:ℝ=>deriv (λ b:ℝ=>g ((x+a • v)+b • v)) 0) 0 = (we R j x:ℂ)*sR (q3 ψ (τ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (τ - t) x) +(q9 R x:ℂ)*sR (qv ψ j (τ - t) x):=λ x=>by
  simp_rw [hl]
  have hχ_d2:HasDerivAt (λ a:ℝ=>(qz R j (x+a • v):ℂ)) (we R j x:ℂ) 0:=by
   have h4:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
   have hfd:HasFDerivAt (qz R j) (fderiv ℝ (qz R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((wv R j).differentiable (by simp) x).hasFDerivAt
   have h7:=hfd.comp_hasDerivAt 0 h4;have hd:fderiv ℝ (qz R j) x v=we R j x:=(zi R j x).symm;rw[hd] at h7;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h7
  have hφ_d1:HasDerivAt (λ a:ℝ=>sR (q3 ψ (τ - t) (x+a • v))) (sR (q4 ψ j (τ - t) x)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ - t) x)
  have hφ_d2:HasDerivAt (λ a:ℝ=>sR (q4 ψ j (τ - t) (x+a • v))) (sR (qv ψ j (τ - t) x)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wO ψ j (τ - t) x)
  have hd:=((hχ_d2.mul hφ_d1).add ((hχ_d1 x).mul hφ_d2)).deriv
  change deriv (λ a:ℝ =>
   (qz R j (x+a • v):ℂ)*sR (q3 ψ (τ - t) (x+a • v)) +
   (q9 R (x+a • v):ℂ)*sR (q4 ψ j (τ - t) (x+a • v))) 0=_ at hd
  rw[hd];simp only[zero_smul,add_zero];ring
 have he:Integrable (λ x:R3 =>
   deriv (λ a:ℝ=>deriv (λ b:ℝ=>g ((x+a • v)+b • v)) 0) 0*s.u τ x) vl:=by
  dsimp only [v];simp_rw [hg g h5 j]
  exact ((((qf h5 _).continuous_fderiv (by simp)).clm_apply cC).mul
   h0).integrable_of_hasCompactSupport
   ((qg (qg h2 _) _).mul_right)
 rw[← integral_sub he (h6 j)];refine iCA (oF λ x=>?_);dsimp only;rw[hk x];ring
lemma vh {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l) {R:ℝ} (hR:0<R):
  wl s ψ t R t-wl s ψ t R 0 =
   cI*(∫ τ in (0:ℝ)..t,wo s ψ t R τ) -
   cI*(∫ τ in (0:ℝ)..t,wP s ψ t R τ):=by
 have h2:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;have h4:=zJ s ψ t hR
 have h0:IntervalIntegrable (wo s ψ t R) vl 0 t:=
  ((wN s ψ t hR).mono (Set.uIcc_subset_Icc h2 ht)).intervalIntegrable
 have h3:IntervalIntegrable (wP s ψ t R) vl 0 t:=
  ((wU s ψ t hR).mono (Set.uIcc_subset_Icc h2 ht)).intervalIntegrable
 have h5:∀ τ∈Ioo (-l) l,HasDerivAt (wl s ψ t R) (cI*wo s ψ t R τ - cI*wP s ψ t R τ) τ:=λ τ hτ=>by
  rw[← v4 s ψ t hR (Ioo_subset_Icc_self hτ)];exact zm s ψ t hR hτ
 have h6:∫ τ in (0:ℝ)..t,(cI*wo s ψ t R τ - cI*wP s ψ t R τ) =
   wl s ψ t R t-wl s ψ t R 0:=by
  rcases le_total 0 t with hle | hle
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (h4.mono (Icc_subset_Icc h2.1 ht.2))
    (λ τ hτ=>h5 τ ⟨by linarith [hτ.1,ht.1,ht.2],by linarith [hτ.2,ht.2]⟩)
    ((h0.const_mul cI).sub (h3.const_mul cI))
  ·rw[intervalIntegral.integral_symm]
   have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (h4.mono (Icc_subset_Icc ht.1 h2.2)) (λ τ hτ=>h5 τ ⟨by linarith [hτ.1,ht.1],by linarith [hτ.2,ht.1,ht.2]⟩) (((h0.const_mul cI).sub (h3.const_mul cI)).symm);rw[h1];ring
 rw[← h6,intervalIntegral.integral_sub (h0.const_mul cI) (h3.const_mul cI),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zr {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {σ:ℝ} (hσ:σ∈Icc (-l) l):
  Tendsto (λ n:ℕ=>wl s ψ t ((n:ℝ)+1) σ)
   atTop (𝓝 (inner ℂ (q0 (σ - t) (ψ.toLp 2 vl)) (wZ s σ))):=by
 unfold wl
 have h0:inner ℂ (q0 (σ - t) (ψ.toLp 2 vl)) (wZ s σ) =
   ∫ x:R3,sR (q3 ψ (σ - t) x)*s.u σ x:=by
  rw[L2.inner_def];refine iCA ?_;filter_upwards [qO ψ (σ - t),vk s hσ] with x h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
 rw[h0]
 have h3:Integrable (λ x:R3=>‖q3 ψ (σ - t) x‖*‖s.u σ x‖) vl:=
  ((lpM (q0 (σ - t) (ψ.toLp 2 vl))).ae_eq (qO ψ (σ - t))).norm.integrable_mul
   (wT s hσ).norm
 refine tDOM (λ x=>‖q3 ψ (σ - t) x‖*‖s.u σ x‖) (λ n=>by
   obtain ⟨f,hf⟩:=s.schwartz σ hσ;rw[hf];have h1:Continuous (q3 ψ (σ - t)):=qw ψ (σ - t);exact (((cOR.comp (qr ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  h3
  (λ n=>oF λ x=>by
   rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact mR (mL1L (nN _) (w3 _ _)) (nN _))
  (oF λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
   have hle:‖x‖≤(n:ℝ)+1:=by
    have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    linarith
   dsimp only;rw[qP (by positivity) hle,Complex.ofReal_one,one_mul])
lemma vi {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ τ in (0:ℝ)..t,wP s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 vl) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))))):=by
 have h0:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have h3:IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl 0 t:=
  ((qh (w4 s)).mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
 have h6:inner ℂ (ψ.toLp 2 vl) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))) =
   ∫ τ in (0:ℝ)..t,inner ℂ (q0 (τ - t) (ψ.toLp 2 vl)) (qG s τ):=by
  have h1:inner ℂ (ψ.toLp 2 vl) (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))) =
    innerSL ℂ (q0 (-t) (ψ.toLp 2 vl)) (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ)):=by
   dsimp only [innerSL_apply_apply];rw[wf,neg_neg]
  rw[h1,← (innerSL ℂ (q0 (-t) (ψ.toLp 2 vl))).intervalIntegral_comp_comm h3];refine intervalIntegral.integral_congr λ τ _=>?_;dsimp only [innerSL_apply_apply];rw[← wf τ,z1,show τ+-t=τ - t by ring]
 rw[h6]
 have h5:IgO (λ τ=>‖ψ.toLp 2 vl‖*‖qG s τ‖) (Icc (-l) l) vl:=
  (w4 s).norm.const_mul ‖ψ.toLp 2 vl‖
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ τ=>‖ψ.toLp 2 vl‖*‖qG s τ‖) (oF λ n =>
   ((wU s ψ t (by positivity:(0:ℝ)<(n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h0 ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF λ n=>oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h0 ht (Set.uIoc_subset_uIcc hτ)
   have hmem_φ:MemLp (q3 ψ (τ - t)) 2 vl:=
    (lpM _).ae_eq (qO ψ (τ - t))
   have h4:MemLp (λ x=>‖s.u τ x‖^4*s.u τ x) 2 vl:=qF s hτ_icc
   have h1:‖wP s ψ t ((n:ℝ)+1) τ‖ ≤
     ∫ x:R3,‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖:=by
    refine (nIL _).trans (iMN (oF λ _=>nN _) (hmem_φ.norm.integrable_mul h4.norm) (oF λ x=>by
      dsimp only;rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact mR (mL1L (nN _) (w3 _ _)) (nN _)))
   have hcs:∫ x:R3,‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖ ≤
     ‖ψ.toLp 2 vl‖*‖qG s τ‖:=by
    have h9:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h9 (oF λ _=>nN _) (oF λ _=>nN _) (by rw[ENNReal.ofReal_ofNat];exact hmem_φ.norm) (by rw[ENNReal.ofReal_ofNat];exact h4.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(wm ψ (τ - t)).2]
    have h7:∫ x:R3,‖(‖s.u τ x‖^4:ℂ)*s.u τ x‖^2=‖qG s τ‖^2:=by
     rw[zZ s hτ_icc];refine iCA (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
    rw[h7,← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_natCast ‖qG s τ‖ 2,← rpow_mul (nN _),← rpow_mul (nN _)];norm_num
   exact h1.trans hcs)
  (h5.mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
  (oF λ τ hτ=>by
   unfold wP;have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h0 ht (Set.uIoc_subset_uIcc hτ)
   have h8:inner ℂ (q0 (τ - t) (ψ.toLp 2 vl)) (qG s τ) =
     ∫ x:R3,sR (q3 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x):=by
    rw[L2.inner_def];refine iCA ?_;filter_upwards [qO ψ (τ - t),zN s hτ_icc] with x h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
   rw[h8]
   have ha:Integrable (λ x:R3=>‖q3 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖) vl:=
    ((lpM (q0 (τ - t) (ψ.toLp 2 vl))).ae_eq (qO ψ (τ - t))).norm.integrable_mul
     (qF s hτ_icc).norm
   refine tDOM _ (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];have h1:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);exact (((cOR.comp (qr ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul (((cOR.comp f.continuous.norm).pow 4).mul f.continuous)).aestronglyMeasurable)
    ha
    (λ n=>oF λ x=>by
     rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact mR (mL1L (nN _) (w3 _ _)) (nN _))
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have hle:‖x‖≤(n:ℝ)+1:=by
      have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qP (by positivity) hle,Complex.ofReal_one,one_mul]))
lemma ze {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {M MH:ℝ} (hM_pos:0<M) (hMH_nn:0≤MH)
  (hMH:∀ τ∈Icc (-l) l,∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1)≤MH)
  (hχ_bd:∀ (R:ℝ),0<R→∀ (j:Fin 3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖→qz R j x=0∧we R j x=0) ∧
   |qz R j x|≤M/R∧|we R j x|≤M/R^2)
  (hD1_int:∀ (j:Fin 3) (σ:ℝ),Integrable (λ x:R3=>‖q4 ψ j σ x‖^2) vl)
  {R:ℝ} (hR:1≤R) {τ:ℝ} (hτ:τ∈Icc (-l) l):
  ‖wo s ψ t R τ‖ ≤
   ∑ j:Fin 3,(M/R*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | R≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=by
 have h3:0<R:=by linarith only [hR]
 refine (norm_sum_le _ _).trans (fSL λ j _=>?_);obtain ⟨f,hf⟩:=s.schwartz τ hτ;have h7:ASM (s.u τ) vl:=by rw[hf];exact f.continuous.aestronglyMeasurable
 have h4:Integrable (λ x:R3=>‖s.u τ x‖^2/(‖x‖^2+1)) vl:=by
  rw[hf];refine (f.memLp 2 vl).norm.integrable_sq.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).aestronglyMeasurable (oF λ x=>by rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have hφ_m:ASM (q3 ψ (τ - t)) vl:=
  (qw ψ (τ - t)).aestronglyMeasurable
 have hd:ASM (q4 ψ j (τ - t)) vl:=
  (wn ψ j (τ - t)).aestronglyMeasurable
 let A:Set R3:={x:R3 | R≤‖x‖∧‖x‖≤2*R}
 have hi:MsS A:=
  (mLe mC cN.measurable).inter
   (mLe cN.measurable mC)
 have h1:eR ‖∫ x:R3,((we R j x:ℂ)*sR (q3 ψ (τ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (τ - t) x))*s.u τ x‖ ≤ eR (M/R^2)*(∫⁻ x in A,eR (‖q3 ψ (τ - t) x‖*‖s.u τ x‖)) +eR (2*M/R)*(∫⁻ x in A,eR (‖q4 ψ j (τ - t) x‖*‖s.u τ x‖)):=by
  have h6:Integrable (λ x:R3 =>
    ((we R j x:ℂ)*sR (q3 ψ (τ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (τ - t) x))*s.u τ x) vl:=by
   have hc:Continuous (λ x:R3 =>
     ((we R j x:ℂ)*sR (q3 ψ (τ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (τ - t) x))*s.u τ x):=by
    have hφ_c:Continuous (q3 ψ (τ - t)):=qw ψ (τ - t);have he:Continuous (q4 ψ j (τ - t)):=wn ψ j (τ - t);have hh:Continuous (s.u τ):=by rw[hf];exact f.continuous
    exact (((cOR.comp (z9 R j)).mul (cCC.comp hφ_c)).add ((cC.mul (cOR.comp (za R j))).mul (cCC.comp he))).mul hh
   refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) λ x hx=>?_)
   by_contra hnot
   have hgt:2*R<‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hnot
   have h0:=(hχ_bd R h3 j x).1 (Or.inr hgt);exact hx (by dsimp only;rw[h0.1,h0.2];simp)
  refine (eRl (nIL _)).trans ?_
  have hm1:AEMeasurable (λ a:R3=>eR (M/R^2) *eR (‖q3 ψ (τ - t) a‖*‖s.u τ a‖)) (vl.restrict A):=
   aemeasurable_const.mul ((hφ_m.norm.mul h7.norm).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
  rw[eFi h6.norm (oF λ _=>nN _),← lCM _ _ eNt,← lCM _ _ eNt,← lintegral_add_left' hm1,← lInd hi];refine lM λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have hbd:=hχ_bd R h3 j x
   have hpt:‖((we R j x:ℂ)*sR (q3 ψ (τ - t) x) +2*(qz R j x:ℂ)*sR (q4 ψ j (τ - t) x))*s.u τ x‖ ≤ (M/R^2)*(‖q3 ψ (τ - t) x‖*‖s.u τ x‖) +(2*M/R)*(‖q4 ψ j (τ - t) x‖*‖s.u τ x‖):=by
    rw[nM];refine (mR (nA _ _) (nN _)).trans ?_;rw[add_mul,nM,nM,nM,norm_real,norm_real,nCj,nCj,norm_eq_abs,norm_eq_abs,Complex.norm_ofNat];refine add_le_add ?_ ?_
    ·rw[mul_assoc];exact mR hbd.2.2 (by positivity)
    ·have h2:2*|qz R j x|≤2*M/R:=by
      have:=mL hbd.2.1 (by norm_num:(0:ℝ)≤2)
      linarith [show 2*(M/R)=2*M/R by ring]
     rw[mul_assoc (2*|qz R j x|)];exact mR h2 (by positivity)
   refine (eRl hpt).trans_eq ?_;rw[eRa (by positivity) (by positivity),eRm (p:=M/R^2) (by positivity),eRm (p:=2*M/R) (by positivity)]
  ·rw[iNM hx]
   have hor:‖x‖<R ∨ 2*R<‖x‖:=by simp only[A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx
   have h0:=(hχ_bd R h3 j x).1 hor;rw[h0.1,h0.2];simp
 have hA_φ:=zb hR hφ_m h7 h4;have hg:=zb hR hd h7 h4
 have h5:eR (√(5*∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1))) ≤ eR (√(5*MH)):=
  eRl (rSqL (mL (hMH τ hτ) (by norm_num)))
 have hφ_le:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q3 ψ (τ - t) x‖^2))^(1/2:ℝ) ≤ eR ‖ψ.toLp 2 vl‖:=by
  have h2:∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q3 ψ (τ - t) x‖^2) ≤ eR (‖ψ.toLp 2 vl‖^2):=by
   rw[← (wm ψ (τ - t)).2,eFi (wm ψ (τ - t)).1
     (oF λ _=>sN _)]
   exact setLIntegral_le_lintegral _ _
  refine (ENNReal.rpow_le_rpow h2 (by norm_num:(0:ℝ)≤1/2)).trans_eq ?_;rw[eRp (sN _) (by norm_num),← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_mul (nN _)];norm_num
 have ha:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q4 ψ j (τ - t) x‖^2))^(1/2:ℝ) = eR ((∫ x in {x:R3 | R≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ)):=by
  rw[← eFi (hD1_int j (τ - t)).integrableOn
   (oF λ _=>sN _),
   eRp (iN λ _=>sN _) (by norm_num)]
 have h9:eR (M/R^2)*(∫⁻ x in A,eR (‖q3 ψ (τ - t) x‖*‖s.u τ x‖)) ≤ eR (M/R*‖ψ.toLp 2 vl‖*√(5*MH)):=by
  refine (mul_le_mul' le_rfl hA_φ).trans ?_;refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hφ_le h5) le_rfl)).trans_eq ?_;rw[← eRm (by positivity),← eRm (by positivity),← eRm (by positivity)];congr 1;field_simp [h3.ne']
 have h8:eR (2*M/R)*(∫⁻ x in A,eR (‖q4 ψ j (τ - t) x‖*‖s.u τ x‖)) ≤ eR (2*M*(∫ x in {x:R3 | R≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=by
  refine (mul_le_mul' le_rfl hg).trans ?_;rw[ha];refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl h5) le_rfl)).trans_eq ?_;rw[← eRm (by positivity),← eRm (by positivity),← eRm (by positivity)];congr 1;field_simp [h3.ne']
 have hb:=h1.trans (add_le_add h9 h8);rw[← eRa (by positivity) (by positivity)] at hb;exact (ofReal_le_ofReal_iff (by positivity)).mp hb
lemma zY {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ τ in (0:ℝ)..t,wo s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 0):=by
 have h4:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;obtain ⟨M,hM_pos,hχ_bd⟩:=zC;obtain ⟨MH,hMH_nn,hMH⟩:=zS s
 choose MD1 hMD1_nn hMD1 using λ j:Fin 3=>zn ψ j
 set h3:ℝ:=Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:Fin 3=>√(MD1 j);set h8:ℝ:=3*(M*‖ψ.toLp 2 vl‖+2*M*h3)*√(5*MH)
 have hpt:∀ (n:ℕ) (τ:ℝ),τ∈Icc (-l) l → ‖wo s ψ t ((n:ℝ)+1) τ‖ ≤
    ∑ j:Fin 3,(M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=λ n τ hτ =>
  ze s ψ t hM_pos hMH_nn hMH hχ_bd (λ j σ=>(hMD1 j σ).1)
   (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hτ
 have h0:(0:ℂ)=∫ _τ in (0:ℝ)..t,(0:ℂ):=by simp
 rw[h0]
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>h8) (oF λ n =>
   ((wN s ψ t (by positivity:(0:ℝ)<(n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h4 ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF λ n=>oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h4 ht (Set.uIoc_subset_uIcc hτ);refine (hpt n τ hτ_icc).trans ?_;have h9:(1:ℝ)≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have h7:∑ j:Fin 3,(M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)) ≤
     ∑ _j:Fin 3,((M*‖ψ.toLp 2 vl‖+2*M*h3)*√(5*MH)):=by
    refine fSL λ j _=>?_;have h1:M/((n:ℝ)+1)≤M:=div_le_self (by positivity) h9
    have h2:(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ)≤h3:=by
     have hle:∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2≤MD1 j:=by
      rw[← (hMD1 j (τ - t)).2];exact setIntegral_le_integral (hMD1 j (τ - t)).1 (oF λ _=>sN _)
     have hr:=rLP (iN λ _=>sN _) hle (by norm_num:(0:ℝ)≤1/2);rw[← Real.sqrt_eq_rpow (MD1 j)] at hr;exact hr.trans (Finset.le_sup' (λ k:Fin 3=>√(MD1 k)) (Finset.mem_univ j))
    have hA:M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖≤M*‖ψ.toLp 2 vl‖:=
     mR h1 (nN _)
    have hB:2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) ≤
      2*M*h3:=mL h2 (by positivity)
    have hC:0≤√(5*MH):=rSqN _;nlinarith
   exact h7.trans_eq (by simp[h8];ring))
  intervalIntegrable_const
  (oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h4 ht (Set.uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>nN _) (λ n=>hpt n τ hτ_icc) ?_;have ha:(0:ℝ)=∑ _j:Fin 3,(0:ℝ):=by simp
   rw[ha];refine tendsto_finsetSum _ λ j _=>?_
   have h1:Tendsto (λ n:ℕ=>M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH)) atTop (𝓝 0):=by
    have h6:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖ψ.toLp 2 vl‖*√(5*MH));rw[mul_zero] at h6;exact h6.congr λ n=>by ring
   have hb:Tendsto (λ n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)
     atTop (𝓝 0):=by
    have h0':(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw[h0']
    have h5:(λ n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2) = λ n:ℕ=>∫ x:R3,({x:R3 | (n:ℝ)+1≤‖x‖}).indicator (λ x=>‖q4 ψ j (τ - t) x‖^2) x:=by
     ext n;rw[iInd (mLe mC cN.measurable)]
    rw[h5]
    refine tDOM (λ x=>‖q4 ψ j (τ - t) x‖^2) (λ n=>(hMD1 j (τ - t)).1.aestronglyMeasurable.indicator (mLe mC cN.measurable)) (hMD1 j (τ - t)).1 (λ n=>oF λ x=>by
      rw[rN (Set.indicator_nonneg (λ _ _=>sN _) _)];exact Set.indicator_le_self' (λ _ _=>sN _) x)
     (oF λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
      have hlt:‖x‖<(n:ℝ)+1:=by
       have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
       linarith
      dsimp only;exact (iNM (by simp[not_le.mpr hlt]) _).symm)
   have h2:Tendsto (λ n:ℕ=>2*M *(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)) atTop (𝓝 0):=by
    have hr:Tendsto (λ n:ℕ =>
      (∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q4 ψ j (τ - t) x‖^2)^(1/2:ℝ))
      atTop (𝓝 0):=by
     have:=(Real.continuous_sqrt.tendsto 0).comp hb
     rw[Real.sqrt_zero] at this;exact this.congr λ n=>by dsimp only [Function.comp_apply];rw[Real.sqrt_eq_rpow]
    have h6:=hr.const_mul (2*M*√(5*MH));rw[mul_zero] at h6;exact h6.congr λ n=>by ring
   simpa using h1.add h2)
lemma vH {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  inner ℂ (ψ.toLp 2 vl) (wZ s t) =
   inner ℂ (ψ.toLp 2 vl)
    (q0 t (wZ s 0)-cI • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))):=by
 have h4:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have h3:Tendsto (λ n:ℕ =>
   wl s ψ t ((n:ℝ)+1) t-wl s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 vl) (wZ s t)-inner ℂ (ψ.toLp 2 vl) (q0 t (wZ s 0)))):=by
  have h1:=zr s ψ t ht;have h2:=zr s ψ t h4;rw[sub_self,vC] at h1;rw[zero_sub,wf,neg_neg] at h2;exact h1.sub h2
 have h0:Tendsto (λ n:ℕ =>
   wl s ψ t ((n:ℝ)+1) t-wl s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (-cI*inner ℂ (ψ.toLp 2 vl)
    (q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))))):=by
  have h1:=((zY s ψ ht).const_mul cI).sub ((vi s ψ ht).const_mul cI);simp only[mul_zero,zero_sub,← neg_mul] at h1;exact h1.congr λ n=>(vh s ψ ht (by positivity)).symm
 have heq:=tendsto_nhds_unique h3 h0;rw[inner_sub_right,inner_smul_right]
 linear_combination heq
lemma v0 {l:ℝ} (s:Sln l)
  {t:ℝ} (ht:t∈Icc (-l) l):
  wZ s t=q0 t (wZ s 0) -
   cI • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ)):=by
 set rhs:L2R3:=q0 t (wZ s 0) -
  cI • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))
 suffices h0:wZ s t-rhs=0 from sub_eq_zero.mp h0
 rw[← inner_self_eq_zero (𝕜:=ℂ)]
 have h2:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (vl:Measure R3)):=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have h1:∀ ψ:SW R3 ℂ,inner ℂ (ψ.toLp 2 vl) (wZ s t-rhs)=0:=λ ψ=>by
  rw[inner_sub_right,vH s ψ ht,sub_self]
 have h3:Continuous (λ v:L2R3=>inner ℂ v (wZ s t-rhs)):=
  cId.inner cC
 exact congrFun (h2.equalizer h3 cC (funext h1)) (wZ s t-rhs)
lemma zX {l:ℝ} (s:Sln l)
  {t₀ t:ℝ} (ht₀:t₀∈Icc (-l) l) (ht:t∈Icc (-l) l):
  wZ s t=q0 (t-t₀) (wZ s t₀) -
   cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by
 have h1:=v0 s ht;have h2:=congr_arg (q0 (t-t₀)) (v0 s ht₀);simp only[map_sub,map_smul,z1,sub_add_cancel] at h2
 have h0:IgO (λ τ=>q0 (-τ) (qG s τ)) (Icc (-l) l) vl:=
  qh (w4 s)
 have h5:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hii':∀ a b:ℝ,a∈Icc (-l) l→b∈Icc (-l) l → IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl a b:=λ a b ha hb=>by
  rcases le_total a b with hab | hba
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h0.mono_set (Icc_subset_Icc ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (h0.mono_set (Icc_subset_Icc hb.1 ha.2))).symm
 have h4:=intervalIntegral.integral_add_adjacent_intervals (hii' 0 t₀ h5 ht₀) (hii' t₀ t ht₀ ht)
 have h3:(∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ)) - (∫ τ in (0:ℝ)..t₀,q0 (-τ) (qG s τ)) =
   ∫ τ in t₀..t,q0 (-τ) (qG s τ):=(eq_sub_of_add_eq' h4).symm
 calc wZ s t
   = q0 (t-t₀) (wZ s t₀)+(wZ s t-q0 (t-t₀) (wZ s t₀)):=by abel
  _=q0 (t-t₀) (wZ s t₀) -
     cI • q0 t ((∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ)) -
      (∫ τ in (0:ℝ)..t₀,q0 (-τ) (qG s τ))):=by
    rw[h1,h2,map_sub,smul_sub];abel
  _=q0 (t-t₀) (wZ s t₀) -
     cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by rw[h3]
lemma v5 {l:ℝ} (s:Sln l)
  {a t:ℝ} (ha:a∈Icc (-l) l) (ht:t∈Icc (-l) l) (hat:a≤t):
  wZ s t=q0 (t-a) (wZ s a) -
   cI • q0 t (∫ τ in Ioc a t,q0 (-τ) (qG s τ)):=by
 rw[zX s ha ht,iIOL hat]
lemma qJ (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    MemLp (λ ξ=>m ξ*(f:R3→ℂ) ξ) 2 vl:=by
  have hC0:0 ≤ max C 0:=lMR _ _;refine ((lpM f).norm.const_mul (max C 0)).mono' (hm_meas.mul (lpM f).aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
def vu (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C):L2R3 →L[ℂ] L2R3:=
  LinearMap.mkContinuous
    { toFun:=λ f=>(qJ m hm_meas hm_bd f).toLp (λ ξ=>m ξ*(f:R3→ℂ) ξ)
      map_add':=λ f g=>by
        apply Lp.ext
        filter_upwards [(qJ m hm_meas hm_bd (f+g)).coeFn_toLp,(qJ m hm_meas hm_bd f).coeFn_toLp,(qJ m hm_meas hm_bd g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qJ m hm_meas hm_bd f).toLp _) ((qJ m hm_meas hm_bd g).toLp _)]
          with ξ h1 h2 h3 h4 h5
        rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply];ring
      map_smul':=λ c f=>by
        apply Lp.ext;filter_upwards [(qJ m hm_meas hm_bd (c • f)).coeFn_toLp,(qJ m hm_meas hm_bd f).coeFn_toLp,Lp.coeFn_smul c f,Lp.coeFn_smul c ((qJ m hm_meas hm_bd f).toLp _)] with ξ h1 h2 h3 h4;simp only[RingHom.id_apply] at h4 ⊢;rw[h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring }
    (max C 0)
    (λ f=>by
      have hC0:0 ≤ max C 0:=lMR _ _;dsimp only [LinearMap.coe_mk,AddHom.coe_mk];rw[lpN,lpN]
      have hle:eLpNorm ((qJ m hm_meas hm_bd f).toLp (λ ξ=>m ξ*(f:R3→ℂ) ξ):R3→ℂ) 2 vl ≤ eR (max C 0)*eLpNorm (f:R3→ℂ) 2 vl:=by
        rw[eCA (qJ m hm_meas hm_bd f).coeFn_toLp]
        calc eLpNorm (λ ξ=>m ξ*(f:R3→ℂ) ξ) 2 vl
            ≤ eLpNorm (λ ξ=>(max C 0:ℝ) • (f:R3→ℂ) ξ) 2 vl:=
              eLpNorm_mono_ae (oF λ ξ=>by
                rw[nM,norm_smul,rN hC0]
                exact mR ((hm_bd ξ).trans (lML _ _)) (nN _))
          _=eR (max C 0)*eLpNorm (f:R3→ℂ) 2 vl:=by
              have hsm:=eLpNorm_const_smul (max C 0) (f:R3→ℂ) 2 vl
              rw[Real.enorm_eq_ofReal hC0] at hsm;exact hsm
      calc (eLpNorm _ 2 vl).toReal
          ≤ (eR (max C 0)*eLpNorm (f:R3→ℂ) 2 vl).toReal:=
            ENNReal.toReal_mono (ENNReal.mul_ne_top eNt (Lp.eLpNorm_ne_top f)) hle
        _=max C 0*(eLpNorm (f:R3→ℂ) 2 vl).toReal:=by rw[ENNReal.toReal_mul,toR hC0])
lemma wB (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    ((vu m hm_meas hm_bd f:L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>m ξ*(f:R3→ℂ) ξ:=
  (qJ m hm_meas hm_bd f).coeFn_toLp
def qR (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C):L2R3 →L[ℂ] L2R3:=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp
    (vu m hm_meas hm_bd)).comp
    (FT).toLinearIsometry.toContinuousLinearMap
lemma qU (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    qR m hm_meas hm_bd f =
      (FT).symm (vu m hm_meas hm_bd (FT f)):=rfl
lemma qp (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (t:ℝ) (f:L2R3):
    qR m hm_meas hm_bd (q0 t f)=q0 t (qR m hm_meas hm_bd f):=by
  rw[qU,qU]
  change (FT).symm
      (vu m hm_meas hm_bd ((FT)
        ((FT).symm (qa t (FT f))))) =
    (FT).symm
      (qa t ((FT)
        ((FT).symm (vu m hm_meas hm_bd (FT f)))))
  simp only[LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wB m hm_meas hm_bd _,wB m hm_meas hm_bd _,qn t _,qn t _] with ξ h1 h2 h3 h4;rw[h1,h4,h3,h2];ring
lemma qH (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:SW R3 ℂ):
    ((qR m hm_meas hm_bd (f.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
      fourierInv (λ ξ=>m ξ*fourier (f:R3→ℂ) ξ):=by
  set Ff:SW R3 ℂ:=fourier f;have hC0:0 ≤ max C 0:=lMR _ _
  have h0:MemLp (λ ξ=>m ξ*(Ff:R3→ℂ) ξ) 2 vl:=by
    refine ((Ff.memLp 2 vl).norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
  have h4:Integrable (λ ξ=>m ξ*(Ff:R3→ℂ) ξ) vl:=by
    refine (Ff.integrable.norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
  have h5:qR m hm_meas hm_bd (f.toLp 2 vl) = (FT).symm (h0.toLp (λ ξ=>m ξ*(Ff:R3→ℂ) ξ)):=by
    rw[qU];congr 1;apply Lp.ext
    have h6:((FT (f.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl] (Ff:R3→ℂ):=by
      have h1:=qD f.integrable (f.memLp 2 vl);exact h1
    filter_upwards [wB m hm_meas hm_bd _,h0.coeFn_toLp,h6] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[h5];exact qt h4 h0
end WeakDuhamel
end
end OMA.EndpointStrichartz

namespace OMA.LPSquare65
open Metric OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
def φBump (ξ:R3):ℝ:=Real.smoothTransition ((4-‖ξ‖^2)/3)
def ψBump (ξ:R3):ℝ:=φBump ξ - φBump ((2:ℝ) • ξ)
lemma φBump_nonneg (ξ:R3):0≤φBump ξ:=Real.smoothTransition.nonneg _
lemma φBump_le_one (ξ:R3):φBump ξ≤1:=Real.smoothTransition.le_one _
lemma φBump_eq_one {ξ:R3} (h:‖ξ‖≤1):φBump ξ=1:=
 Real.smoothTransition.one_of_one_le (by nlinarith [nN ξ])
lemma φBump_eq_zero {ξ:R3} (h:2≤‖ξ‖):φBump ξ=0:=
 Real.smoothTransition.zero_of_nonpos (by nlinarith [nN ξ])
lemma ψBump_nonneg (ξ:R3):0≤ψBump ξ:=by
 dsimp only [ψBump]
 have h:φBump ((2:ℝ) • ξ)≤φBump ξ:=Real.smoothTransition.monotone (by
  rw[norm_smul,Real.norm_ofNat];nlinarith [nN ξ])
 linarith
lemma ψBump_le_one (ξ:R3):ψBump ξ≤1:=by dsimp only [ψBump];linarith [φBump_le_one ξ,φBump_nonneg ((2:ℝ) • ξ)]
lemma ψBump_eq_zero_of_le {ξ:R3} (h:‖ξ‖≤1/2):ψBump ξ=0:=by
 dsimp only [ψBump];rw[φBump_eq_one (by linarith),φBump_eq_one (by rw[norm_smul,Real.norm_ofNat];linarith),sub_self]
lemma ψBump_eq_zero_of_ge {ξ:R3} (h:2≤‖ξ‖):ψBump ξ=0:=by
 dsimp only [ψBump];rw[φBump_eq_zero h,φBump_eq_zero (by rw[norm_smul,Real.norm_ofNat];linarith),sub_self]
lemma vRψBump_sq_le (S:Finset ℤ) (ξ:R3):
  ∑ k∈S,ψBump (((2:ℝ)^k)⁻¹ • ξ)^2≤2:=by
 by_cases hξ:ξ=0
 ·subst hξ
  have h0:ψBump (0:R3)=0:=ψBump_eq_zero_of_le (by simp);simp[h0]
 ·have h5:0<‖ξ‖:=norm_pos_iff.mpr hξ
  set k0:ℤ:=Int.floor (Real.logb 2 ‖ξ‖)
  have hlo:(2:ℝ)^k0≤‖ξ‖:=by
   have:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) (Int.floor_le (Real.logb 2 ‖ξ‖))
   rwa [Real.rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) h5] at this
  have hhi:‖ξ‖<(2:ℝ)^(k0+1):=by
   have:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) (Int.lt_floor_add_one (Real.logb 2 ‖ξ‖))
   rw[Real.rpow_logb (by norm_num) (by norm_num) h5,← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,Real.rpow_intCast] at this
   exact this
  have h4:∀ k:ℤ,k≠k0→k≠k0+1→ψBump (((2:ℝ)^k)⁻¹ • ξ)^2=0:=λ k h1 h2=>by
   have h2k:(0:ℝ)<(2:ℝ)^k:=by positivity
   have hns:‖((2:ℝ)^k)⁻¹ • ξ‖=‖ξ‖/(2:ℝ)^k:=by rw[norm_smul,rN (inv_nonneg.mpr h2k.le),inv_mul_eq_div]
   rcases lt_or_gt_of_ne h1 with hlt | hgt
   ·have hk1:k+1≤k0:=iA1 hlt
    have hge:2≤‖((2:ℝ)^k)⁻¹ • ξ‖:=by
     rw[hns,le_div_iff₀ h2k];have h3:(2:ℝ)^(k+1)≤(2:ℝ)^k0:=zpow_le_zpow_right₀ (by norm_num) hk1;rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0)] at h3;linarith only [h3,hlo]
    rw[ψBump_eq_zero_of_ge hge,zero_pow (by norm_num)]
   ·have hk2:k0+2≤k:=by omega
    have hle:‖((2:ℝ)^k)⁻¹ • ξ‖≤1/2:=by
     rw[hns,div_le_iff₀ h2k];have h3:(2:ℝ)^(k0+2)≤(2:ℝ)^k:=zpow_le_zpow_right₀ (by norm_num) hk2;have h7:(2:ℝ)^(k0+2)=2*(2:ℝ)^(k0+1):=by rw[show k0+2=(k0+1)+1 by ring,zpow_add_one₀ (by norm_num:(2:ℝ)≠0)];ring
     linarith only [h3,h7,hhi]
    rw[ψBump_eq_zero_of_le hle,zero_pow (by norm_num)]
  have h6:∑ k∈S,ψBump (((2:ℝ)^k)⁻¹ • ξ)^2 ≤
    ∑ k∈({k0,k0+1}:Finset ℤ),ψBump (((2:ℝ)^k)⁻¹ • ξ)^2:=by
   calc
    ∑ k∈S,ψBump (((2:ℝ)^k)⁻¹ • ξ)^2
     = ∑ k∈S ∩ ({k0,k0+1}:Finset ℤ),ψBump (((2:ℝ)^k)⁻¹ • ξ)^2:=by
      refine (Finset.sum_subset Finset.inter_subset_left λ k hk hnot=>?_).symm
      simp only[Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,hk,true_and,not_or] at hnot
      exact h4 k hnot.1 hnot.2
    _≤∑ k∈({k0,k0+1}:Finset ℤ),ψBump (((2:ℝ)^k)⁻¹ • ξ)^2:=
      fSLS Finset.inter_subset_right λ _ _ _=>sN _
  refine h6.trans ?_
  calc
   ∑ k∈({k0,k0+1}:Finset ℤ),ψBump (((2:ℝ)^k)⁻¹ • ξ)^2
    ≤ ∑ _k∈({k0,k0+1}:Finset ℤ),(1:ℝ):=fSL λ k _=>by
     have h0:=ψBump_nonneg (((2:ℝ)^k)⁻¹ • ξ)
     have h1:=ψBump_le_one (((2:ℝ)^k)⁻¹ • ξ)
     nlinarith only [h0,h1]
   _≤2:=by
     rw[Finset.sum_const,nsmul_eq_mul,mul_one]
     exact_mod_cast (Finset.card_le_two (a:=k0) (b:=k0+1))
lemma wuφBump:ContDiff ℝ ∞ φBump:=by
 have h0:ContDiff ℝ ∞ (λ ξ:R3=>‖ξ‖^2):=by
  have heq:(λ ξ:R3=>‖ξ‖^2)=λ ξ=>⟪ξ,ξ⟫_ℝ:=by ext ξ;rw[real_inner_self_eq_norm_sq]
  rw[heq];exact contDiff_id.inner ℝ contDiff_id
 exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h0).div_const 3)
lemma wuψBump:ContDiff ℝ ∞ ψBump:=
 wuφBump.sub (wuφBump.comp (contDiff_id.const_smul (2:ℝ)))
lemma v3ψBump_scaled (k:ℤ):
  HCS (λ ξ:R3=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)):=by
 have hM:(0:ℝ)<(2:ℝ)^k:=by positivity
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*(2:ℝ)^k)) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push Not at hgt
 have h2:2≤‖((2:ℝ)^k)⁻¹ • ξ‖:=by
  rw[norm_smul,rN (inv_nonneg.mpr hM.le),inv_mul_eq_div,le_div_iff₀ hM];linarith only [hgt]
 exact hξ (by simp[ψBump_eq_zero_of_ge h2])
def ψScaledS (k:ℤ):SW R3 ℂ:=
 (v3ψBump_scaled k).toSchwartzMap
  (Complex.ofRealCLM.contDiff.comp (wuψBump.comp (contDiff_id.const_smul _)))
def ψSchwartz:SW R3 ℂ:=ψScaledS 0
lemma ψSchwartz_apply (ξ:R3):(ψSchwartz:R3→ℂ) ξ=(ψBump ξ:ℂ):=by dsimp only [ψSchwartz,ψScaledS];simp
def vz:SW R3 ℂ:=FourierTransform.fourierInv ψSchwartz
def qV (k:ℤ) (z:R3):ℂ:=(((2:ℝ)^k)^3:ℝ)*(vz:R3→ℂ) (((2:ℝ)^k) • z)
lemma zs (k:ℤ) (z:R3):
  qV k z=fourierInv (λ ξ:R3=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)) z:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 simp only[fIv,cSmd]
 have h1:(∫ ξ:R3,(fC ⟪ξ,z⟫_ℝ:ℂ)*(ψBump (M⁻¹ • ξ):ℂ)) = (M^3:ℝ) • ∫ η:R3,(fC ⟪η,M • z⟫_ℝ:ℂ)*(ψBump η:ℂ):=by
  have hch:=Measure.integral_comp_smul vl (λ η:R3=>(fC ⟪η,M • z⟫_ℝ:ℂ)*(ψBump η:ℂ)) M⁻¹
  have h3:|(M⁻¹^Module.finrank ℝ R3)⁻¹|=M^3:=by
   have h2:Module.finrank ℝ R3=3:=finrank_euclideanSpace_fin
   rw[h2,inv_pow,inv_inv,aOP (by positivity:0<M^3)]
  rw[h3] at hch;rw[← hch];congr 1;ext ξ;have h0:⟪M⁻¹ • ξ,M • z⟫_ℝ=⟪ξ,z⟫_ℝ:=by rw[inner_smul_left,inner_smul_right];simp[hM.ne']
  rw[h0]
 rw[h1,Complex.real_smul];dsimp only [qV,vz];rw[congrFun (SchwartzMap.fourierInv_coe ψSchwartz) (M • z),fIv];congr 1;refine iCA (oF λ η=>?_);dsimp only;rw[cSmd,ψSchwartz_apply]
lemma vK (k:ℤ) (ξ:R3):𝓕 (qV k) ξ=(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ):=by
 have heq:qV k=(FourierTransform.fourierInv (ψScaledS k):R3→ℂ):=by ext z;rw[zs,congrFun (SchwartzMap.fourierInv_coe (ψScaledS k)) z];rfl
 rw[heq,← congrFun (sFC (FourierTransform.fourierInv (ψScaledS k))) ξ];exact congrFun (congr_arg (λ g:SW R3 ℂ=>(g:R3→ℂ)) ((FourierTransform.fourierCLE ℂ (SW R3 ℂ)).apply_symm_apply (ψScaledS k))) ξ
lemma zh (k:ℤ):Integrable (qV k) vl:=
 (vz.integrable.comp_smul (show ((2:ℝ)^k)≠0 by positivity)).const_mul _
lemma qC (k:ℤ):Continuous (qV k):=
 cC.mul (vz.continuous.comp (continuous_const_smul _))
lemma w9 (k:ℤ):∃ C > (0:ℝ),∀ z:R3,‖qV k z‖≤C:=by
 obtain ⟨C0,hC0⟩:=vz.decay' 0 0;refine ⟨((2:ℝ)^k)^3*(max C0 0+1),by positivity,λ z=>?_⟩;dsimp only [qV];rw[nM,cNR,rN (by positivity)];refine mL ?_ (by positivity)
 have h1:‖(vz:R3→ℂ) (((2:ℝ)^k) • z)‖≤C0:=by
  have h:=hC0 (((2:ℝ)^k) • z);rw[pow_zero,one_mul,nIF0] at h;exact h
 linarith [lML C0 0]
def q8 (k:ℤ) (h:R3→ℂ) (x:R3):ℂ:=
 ∫ y:R3,qV k (x-y)*h y
def qc (S:Finset ℤ) (h:R3→ℂ) (x:R3):ℝ:=
 √(∑ k∈S,‖q8 k h x‖^2)
lemma wY (k:ℤ) (h:SW R3 ℂ) (x:R3):
  q8 k (h:R3→ℂ) x =
   fourierInv (λ ξ=>((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ) *fourier (h:R3→ℂ) ξ) x:=by
 have h2:∀ ξ:R3,((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ) = (ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ):=λ ξ=>by
  dsimp only [ψBump];congr 3;rw[smul_smul,zpow_sub_one₀ (by norm_num:(2:ℝ)≠0),mul_inv,inv_inv];ring_nf
 simp_rw [h2];dsimp only [q8];simp_rw [zs k,fIv];have hψ_int:Integrable (λ ξ:R3=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)) vl:=(ψScaledS k).integrable
 have h0:Integrable (uncurry λ y ξ:R3 =>
   (fC ⟪ξ,x-y⟫_ℝ • (ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ))*(h:R3→ℂ) y)
   (vl.prod vl):=by
  have hc:Continuous (λ p:R3 × R3 =>
    (fC ⟪p.2,x-p.1⟫_ℝ • (ψBump (((2:ℝ)^k)⁻¹ • p.2):ℂ))*(h:R3→ℂ) p.1):=
   ((cfC.comp (cSnd.inner (cC.sub cFst))).smul
    (cOR.comp (wuψBump.continuous.comp ((continuous_const_smul _).comp cSnd)))).mul
    (h.continuous.comp cFst)
  refine (h.integrable.norm.mul_prod hψ_int.norm).mono' hc.aestronglyMeasurable (oF λ ⟨y,ξ⟩=>?_);simp only[uncurry,cSmd,nM];rw[Circle.norm_coe,one_mul,mul_comm]
 have h1:∀ y:R3,(∫ ξ:R3,fC ⟪ξ,x-y⟫_ℝ • (ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ))*(h:R3→ℂ) y =
   ∫ ξ:R3,(fC ⟪ξ,x-y⟫_ℝ • (ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ))*(h:R3→ℂ) y:=
  λ y=>(integral_mul_const _ _).symm
 simp_rw [h1];rw[integral_integral_swap h0];refine iCA (oF λ ξ=>?_);dsimp only;rw[Real.fourier_eq,cSmd,← iCM,← iCM];refine iCA (oF λ y=>?_);dsimp only;simp only[cSmd]
 have h3:(fC ⟪ξ,x-y⟫_ℝ:ℂ) = (fC ⟪ξ,x⟫_ℝ:ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ):=by
  rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y ξ];push_cast;ring
 rw[h3];ring
lemma vL {k:ℤ} {f g:R3→ℂ} (hf:Integrable f vl) (hg:Integrable g vl) (x:R3):
  q8 k (λ y=>f y+g y) x=q8 k f x+q8 k g x:=by
 dsimp only [q8];obtain ⟨C,_,hC⟩:=w9 k
 have h0:∀ h:R3→ℂ,Integrable h vl→Integrable (λ y=>qV k (x-y)*h y) vl:=λ h hh =>
  (hh.norm.const_mul C).mono'
   (((qC k).comp (cC.sub cId)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
   (oF λ y=>by rw[nM];exact mR (hC _) (nN _))
 rw[← integral_add (h0 f hf) (h0 g hg)];refine iCA (oF λ y=>by dsimp only;ring)
lemma zc (S:Finset ℤ) {f g:R3→ℂ} (hf:Integrable f vl) (hg:Integrable g vl) (x:R3):
  qc S (λ y=>f y+g y) x≤qc S f x+qc S g x:=by
 dsimp only [qc]
 have h2:∑ k∈S,‖q8 k (λ y=>f y+g y) x‖^2 ≤ (√(∑ k∈S,‖q8 k f x‖^2)+√(∑ k∈S,‖q8 k g x‖^2))^2:=by
  have h1:∀ k∈S,‖q8 k (λ y=>f y+g y) x‖^2 ≤
    ‖q8 k f x‖^2+2*(‖q8 k f x‖*‖q8 k g x‖)+‖q8 k g x‖^2:=λ k _=>by
   rw[vL hf hg x];have h0:=nA (q8 k f x) (q8 k g x);nlinarith only [h0,nN (q8 k f x+q8 k g x),nN (q8 k f x),nN (q8 k g x)]
  have hcs:∑ k∈S,‖q8 k f x‖*‖q8 k g x‖ ≤
    √(∑ k∈S,‖q8 k f x‖^2)*√(∑ k∈S,‖q8 k g x‖^2):=by
   have hsq:(∑ k∈S,‖q8 k f x‖*‖q8 k g x‖)^2 ≤ (∑ k∈S,‖q8 k f x‖^2)*(∑ k∈S,‖q8 k g x‖^2):=
    Finset.sum_mul_sq_le_sq_mul_sq S (λ k=>‖q8 k f x‖) (λ k=>‖q8 k g x‖)
   have hr:=rSqL hsq;rwa [rSqS (fSN λ _ _=>mN (nN _) (nN _)),rSqM (fSN λ _ _=>sN _)] at hr
  calc
   ∑ k∈S,‖q8 k (λ y=>f y+g y) x‖^2
    ≤ ∑ k∈S,(‖q8 k f x‖^2+2*(‖q8 k f x‖*‖q8 k g x‖)+‖q8 k g x‖^2):=
     fSL h1
   _=(∑ k∈S,‖q8 k f x‖^2)+2*(∑ k∈S,‖q8 k f x‖*‖q8 k g x‖) +
     (∑ k∈S,‖q8 k g x‖^2):=by
     rw[fSA,fSA,fMS]
   _≤(∑ k∈S,‖q8 k f x‖^2) +
     2*(√(∑ k∈S,‖q8 k f x‖^2)*√(∑ k∈S,‖q8 k g x‖^2)) +
     (∑ k∈S,‖q8 k g x‖^2):=by linarith only [hcs]
   _=(√(∑ k∈S,‖q8 k f x‖^2)+√(∑ k∈S,‖q8 k g x‖^2))^2:=by
     rw[add_sq,Real.sq_sqrt (fSN λ _ _=>sN _),
      Real.sq_sqrt (fSN λ _ _=>sN _)];ring
 exact (rSqL h2).trans_eq (rSqS (add_nonneg (rSqN _) (rSqN _)))
lemma zT {ι:Type*} (T:Finset ι) (S:Finset ℤ) {f:ι→R3→ℂ}
  (hf:∀ i∈T,Integrable (f i) vl) (x:R3):
  qc S (λ y=>∑ i∈T,f i y) x≤∑ i∈T,qc S (f i) x:=by
 classical
 induction T using Finset.induction with
 | empty =>
  simp only[Finset.sum_empty,qc,q8,mul_zero,integral_zero,nZ,zero_pow (by norm_num:2≠0),Finset.sum_const_zero,Real.sqrt_zero,le_rfl]
 | @insert a s ha ih =>
  have h1:Integrable (f a) vl:=hf a (Finset.mem_insert_self a s)
  have h0:Integrable (λ y=>∑ i∈s,f i y) vl:=
   iFS s λ i hi=>hf i (Finset.mem_insert_of_mem hi)
  have heq:(λ y=>∑ i∈insert a s,f i y)=λ y=>f a y+∑ i∈s,f i y:=by ext y;exact Finset.sum_insert ha
  rw[heq,Finset.sum_insert ha];exact (zc S h1 h0 x).trans (add_le_add le_rfl (ih λ i hi=>hf i (Finset.mem_insert_of_mem hi)))
lemma ws {k:ℤ} {h:R3→ℂ} (hh:Integrable h vl):
  ASM (q8 k h) vl:=
 (((qC k).comp (cFst.sub cSnd)).aestronglyMeasurable.mul
  hh.aestronglyMeasurable.comp_snd).integral_prod_right'
lemma qT (S:Finset ℤ) {h:R3→ℂ} (hh:Integrable h vl):
  ASM (qc S h) vl:=by
 have h0:ASM (λ x:R3=>∑ k∈S,‖q8 k h x‖^2) vl:=by
  have h1:=Finset.aestronglyMeasurable_sum S (f:=λ k (x:R3)=>‖q8 k h x‖^2) λ k _=>(ws hh).norm.pow 2;exact h1.congr (oF λ x=>by simp)
 exact Real.continuous_sqrt.comp_aestronglyMeasurable h0
lemma vd (S:Finset ℤ) {f:ℤ→R3→ℂ}
  (hf65:∀ k∈S,Integrable (λ x:R3=>‖f k x‖^(6/5:ℝ)) vl)
  (hsq:Integrable (λ x:R3=>(∑ k∈S,‖f k x‖^2)^(3/5:ℝ)) vl):
  ∑ k∈S,(∫ x:R3,‖f k x‖^(6/5:ℝ))^(5/3:ℝ) ≤
   (∫ x:R3,(∑ k∈S,‖f k x‖^2)^(3/5:ℝ))^(5/3:ℝ):=by
 let a:ℤ→ℝ:=λ k=>(∫ x:R3,‖f k x‖^(6/5:ℝ))^(5/6:ℝ);have h1:∀ k,0≤a k:=λ k=>rNN (iN λ _=>rNN (nN _) _) _;set A:ℝ:=∑ k∈S,a k^2
 have h5:A=∑ k∈S,(∫ x:R3,‖f k x‖^(6/5:ℝ))^(5/3:ℝ):=by
  refine fSC rfl λ k _=>?_;dsimp only [a];rw[← rRN _ 2,← rRM (iN λ _=>rNN (nN _) _)];congr 1;norm_num
 rw[← h5];have h0:0≤A:=fSN λ _ _=>sN _;rcases eq_or_lt_of_le h0 with hA0 | hA_pos
 ·rw[← hA0];exact rNN (iN λ _=>rNN (fSN λ _ _=>sN _) _) _
 ·have h2:A=∫ x:R3,∑ k∈S,a k^(4/5:ℝ)*‖f k x‖^(6/5:ℝ):=by
   rw[intFS S λ k hk=>(hf65 k hk).const_mul (a k^(4/5:ℝ))];refine fSC rfl λ k _=>?_;rw[iCM];dsimp only [a];set I:=∫ x:R3,‖f k x‖^(6/5:ℝ);have hI:0 ≤ I:=iN λ _=>rNN (nN _) _
   by_cases hI0:I=0
   ·rw[hI0,rZR (by norm_num),zero_pow (by norm_num),mul_zero]
   ·have h4:0<I:=lt_of_le_of_ne hI (Ne.symm hI0)
    rw[← rRN (I ^ (5/6:ℝ)) 2,← rRM hI,← rRM hI]
    conv_rhs=>rhs;rw[← Real.rpow_one I]
    rw[← Real.rpow_add h4];congr 1;norm_num
  have hpt:∀ x:R3,∑ k∈S,a k^(4/5:ℝ)*‖f k x‖^(6/5:ℝ) ≤
    A^(2/5:ℝ)*(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=λ x=>by
   have h3:Real.HolderConjugate (5/2:ℝ) (5/3:ℝ):=by constructor <;> norm_num
   have h8:=Real.inner_le_Lp_mul_Lq S (λ k=>a k^(4/5:ℝ)) (λ k=>‖f k x‖^(6/5:ℝ)) h3;refine h8.trans_eq ?_;congr 1
   ·rw[show (1:ℝ)/(5/2:ℝ)=2/5 by norm_num];congr 1
    refine fSC rfl λ k _=>?_
    rw[abs_of_nonneg (rNN (h1 k) _),← rRM (h1 k),
     show (4/5:ℝ)*(5/2:ℝ)=(2:ℕ) by norm_num,rRN]
   ·rw[show (1:ℝ)/(5/3:ℝ)=3/5 by norm_num];congr 1
    refine fSC rfl λ k _=>?_
    rw[abs_of_nonneg (rNN (nN _) _),← rRM (nN _),
     show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN]
  have hle:A≤A^(2/5:ℝ)*∫ x:R3,(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=by
   calc
    A=∫ x:R3,∑ k∈S,a k^(4/5:ℝ)*‖f k x‖^(6/5:ℝ):=h2
    _≤∫ x:R3,A^(2/5:ℝ)*(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=
      iMo (iFS S λ k hk=>(hf65 k hk).const_mul _) (hsq.const_mul _) hpt
    _=A^(2/5:ℝ)*∫ x:R3,(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=iCM _ _
  have h35:A^(3/5:ℝ)≤∫ x:R3,(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=by
   have h7:A^(2/5:ℝ)*A^(3/5:ℝ)=A:=by rw[← Real.rpow_add hA_pos];norm_num
   have hle':A^(2/5:ℝ)*A^(3/5:ℝ)≤A^(2/5:ℝ)*∫ x:R3,(∑ k∈S,‖f k x‖^2)^(3/5:ℝ):=
    h7.symm ▸ hle
   exact le_of_mul_le_mul_left hle' (Real.rpow_pos_of_pos hA_pos _)
  have h6:=rLP (rNN h0 _) h35 (by norm_num:(0:ℝ)≤5/3);rwa [← rRM h0,show (3/5:ℝ)*(5/3:ℝ)=1 by norm_num,Real.rpow_one] at h6
lemma zt {k:ℤ} {h:R3→ℂ} (hh1:Integrable h vl):
  Integrable (q8 k h) vl∧MemLp (q8 k h) 2 vl ∧
  ∀ ξ:R3,𝓕 (q8 k h) ξ=(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 h ξ:=by
 have hK1:=zh k;have hsm:=ws (k:=k) hh1
 have h4:∫⁻ x:R3,‖q8 k h x‖ₑ≤(∫⁻ z:R3,‖qV k z‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ):=by
  calc
   ∫⁻ x:R3,‖q8 k h x‖ₑ
    ≤ ∫⁻ x:R3,∫⁻ y:R3,‖qV k (x-y)‖ₑ*‖h y‖ₑ:=
     lM λ x=>(enorm_integral_le_lintegral_enorm _).trans
      (lM λ y=>by rw[enorm_mul])
   _=∫⁻ y:R3,∫⁻ x:R3,‖qV k (x-y)‖ₑ*‖h y‖ₑ:=
     lSwp
      (((qC k).comp (cFst.sub cSnd)).aestronglyMeasurable.enorm.mul
       hh1.aestronglyMeasurable.enorm.comp_snd)
   _=∫⁻ y:R3,(∫⁻ z:R3,‖qV k z‖ₑ)*‖h y‖ₑ:=lC λ y=>by
     have hm:Msb (λ x:R3=>‖qV k (x-y)‖ₑ):=
      ((qC k).comp (cId.sub cC)).measurable.enorm
     rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (λ z=>‖qV k z‖ₑ) y]
   _=(∫⁻ z:R3,‖qV k z‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ):=
     lCM _ _ hK1.hasFiniteIntegral.ne
 have hP1:Integrable (q8 k h) vl:=⟨hsm,h4.trans_lt (ENNReal.mul_lt_top hK1.hasFiniteIntegral hh1.hasFiniteIntegral)⟩;obtain ⟨CK,_,hCK⟩:=w9 k
 have h0:∀ x:R3,‖q8 k h x‖≤CK*∫ y:R3,‖h y‖:=λ x=>by
  calc
   ‖∫ y:R3,qV k (x-y)*h y‖
    ≤ ∫ y:R3,‖qV k (x-y)*h y‖:=nIL _
   _≤∫ y:R3,CK*‖h y‖:=iMN (oF λ _=>nN _)
     (hh1.norm.const_mul CK) (oF λ y=>by dsimp only;rw[nM];exact mR (hCK _) (nN _))
   _=CK*∫ y:R3,‖h y‖:=iCM _ _
 have h6:Integrable (λ x:R3=>‖q8 k h x‖^2) vl:=
  (hP1.norm.const_mul (CK*∫ y:R3,‖h y‖)).mono' (hsm.norm.pow 2) (oF λ x=>by
   rw[rN (sN _),sq];exact mR (h0 x) (nN _))
 have hP2:MemLp (q8 k h) 2 vl:=by
  refine ⟨hsm,?_⟩;rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have heq:(∫⁻ x:R3,‖q8 k h x‖ₑ^(2:ℝ))=∫⁻ x:R3,eR (‖q8 k h x‖^2):=
   lC λ x=>by rw[← eRN,eRp (nN _) (by norm_num),rP2]
  rw[heq,← eFi h6 (oF λ _=>sN _)];exact eNt
 refine ⟨hP1,hP2,λ ξ=>?_⟩;rw[Real.fourier_eq]
 have h3:Integrable (uncurry λ x y:R3 =>
   fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y)) (vl.prod vl):=by
  have h2:ASM (uncurry λ x y:R3 =>
    fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y)) (vl.prod vl):=
   ((cfC.comp (cFst.inner cC).neg).aestronglyMeasurable.smul
    (((qC k).comp (cFst.sub cSnd)).aestronglyMeasurable.mul
     hh1.aestronglyMeasurable.comp_snd))
  refine ⟨h2,?_⟩;rw[hasFiniteIntegral_iff_enorm,lintegral_prod _ h2.enorm]
  have hle:(∫⁻ x:R3,∫⁻ y:R3,‖fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y)‖ₑ) ≤ (∫⁻ z:R3,‖qV k z‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ):=by
   have heq:∀ x y:R3,‖fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y)‖ₑ=‖qV k (x-y)‖ₑ*‖h y‖ₑ:=λ x y=>by
    rw[cSmd,enorm_mul,enorm_mul,← eRN,Circle.norm_coe,eR1,one_mul]
   simp_rw [heq]
   rw[lSwp (((qC k).comp (cFst.sub cSnd)).aestronglyMeasurable.enorm.mul
    hh1.aestronglyMeasurable.enorm.comp_snd)]
   refine le_of_eq ?_
   calc
    ∫⁻ y:R3,∫⁻ x:R3,‖qV k (x-y)‖ₑ*‖h y‖ₑ
     = ∫⁻ y:R3,(∫⁻ z:R3,‖qV k z‖ₑ)*‖h y‖ₑ:=lC λ y=>by
      have hm:Msb (λ x:R3=>‖qV k (x-y)‖ₑ):=
       ((qC k).comp (cId.sub cC)).measurable.enorm
      rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (λ z=>‖qV k z‖ₑ) y]
    _=(∫⁻ z:R3,‖qV k z‖ₑ)*∫⁻ y:R3,‖h y‖ₑ:=lCM _ _ hK1.hasFiniteIntegral.ne
  exact hle.trans_lt (ENNReal.mul_lt_top hK1.hasFiniteIntegral hh1.hasFiniteIntegral)
 have h1:∀ x:R3,fC (-⟪x,ξ⟫_ℝ) • q8 k h x =
   ∫ y:R3,fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y):=λ x=>by
  dsimp only [q8];rw[cSmd,← iCM];refine iCA (oF λ y=>by dsimp only;simp only[cSmd])
 simp_rw [h1];rw[integral_integral_swap h3,← vK k ξ,Real.fourier_eq,Real.fourier_eq,← iCM];refine iCA (oF λ y=>?_);dsimp only;have hsh:=integral_sub_right_eq_self (μ:=(vl:Measure R3)) (λ z:R3=>fC (-⟪z+y,ξ⟫_ℝ) • (qV k z*h y)) y
 have h7:∫ x:R3,fC (-⟪x,ξ⟫_ℝ) • (qV k (x-y)*h y) =
   ∫ z:R3,fC (-⟪z+y,ξ⟫_ℝ) • (qV k z*h y):=by
  rw[← hsh];refine iCA (oF λ x=>by dsimp only;rw[sub_add_cancel])
 rw[h7,← integral_mul_const];refine iCA (oF λ z=>?_);dsimp only;simp only[cSmd]
 have h5:(fC (-⟪z+y,ξ⟫_ℝ):ℂ) = (fC (-⟪z,ξ⟫_ℝ):ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ):=by
  rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_add_left];push_cast;ring
 rw[h5];ring
lemma zL
  (hfourierL2:∀ {f:R3→ℂ},Integrable f vl→(hf2:MemLp f 2 vl) → ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f)
  (S:Finset ℤ) {h:R3→ℂ} (hh1:Integrable h vl) (hh2:MemLp h 2 vl):
  Integrable (λ x:R3=>qc S h x^2) vl ∧
  ∫ x:R3,qc S h x^2≤2*∫ x:R3,‖h x‖^2:=by
 have h5:∀ {f:R3→ℂ} (hf:MemLp f 2 vl),‖hf.toLp f‖^2=∫ x:R3,‖f x‖^2:=λ {f} hf=>by
  have h2:eLpNorm (hf.toLp f:R3→ℂ) 2 vl=(∫⁻ x:R3,eR (‖f x‖^2))^(1/2:ℝ):=by
   rw[eCA hf.coeFn_toLp,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1
   refine lC λ x=>by
    rw[← eRN,eRp (nN _) (by norm_num),rP2]
  rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
   show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
   ← eFi hf.norm.integrable_sq (oF λ _=>sN _),
   toR (iN λ _=>sN _)]
 have hpl:∀ {f:R3→ℂ} (hf1:Integrable f vl) (hf2:MemLp f 2 vl),Integrable (λ ξ:R3=>‖𝓕 f ξ‖^2) vl∧∫ x:R3,‖f x‖^2=∫ ξ:R3,‖𝓕 f ξ‖^2:=λ {f} hf1 hf2=>by
  have hae:=hfourierL2 hf1 hf2;have h6:MemLp (𝓕 f) 2 vl:=(lpM _).ae_eq hae;refine ⟨h6.norm.integrable_sq,?_⟩;rw[← h5 hf2,← (FT).norm_map (hf2.toLp f)];have heq:FT (hf2.toLp f)=h6.toLp (𝓕 f):=by apply Lp.ext;exact hae.trans h6.coeFn_toLp.symm
  rw[heq,h5 h6]
 have h3:(λ x:R3=>qc S h x^2)=λ x=>∑ k∈S,‖q8 k h x‖^2:=by ext x;exact Real.sq_sqrt (fSN λ _ _=>sN _)
 have h4:∀ k∈S,Integrable (λ x:R3=>‖q8 k h x‖^2) vl:=λ k _ =>
  (zt hh1).2.1.norm.integrable_sq
 have h7:Integrable (λ x:R3=>qc S h x^2) vl:=by rw[h3];exact iFS S h4
 refine ⟨h7,?_⟩;rw[h3,intFS S h4];have hFh:=hpl hh1 hh2
 have h8:∀ k∈S,∫ x:R3,‖q8 k h x‖^2=∫ ξ:R3,ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 h ξ‖^2:=λ k _=>by
  obtain ⟨h1,h2,hF⟩:=zt (k:=k) hh1;rw[(hpl h1 h2).2];refine iCA (oF λ ξ=>?_);dsimp only;rw[hF ξ,nM,mul_pow,cNR,rN (ψBump_nonneg _)]
 rw[fSC rfl h8]
 have hψ_int:∀ k∈S,Integrable (λ ξ:R3=>ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 h ξ‖^2) vl:=λ k _ =>
  hFh.1.mono' (((wuψBump.continuous.comp (continuous_const_smul _)).pow 2).aestronglyMeasurable.mul
   hFh.1.aestronglyMeasurable) (oF λ ξ=>by
   rw[rN (by positivity)]
   have h1:ψBump (((2:ℝ)^k)⁻¹ • ξ)^2≤1:=by
    have h0:=ψBump_nonneg (((2:ℝ)^k)⁻¹ • ξ);have hle:=ψBump_le_one (((2:ℝ)^k)⁻¹ • ξ);nlinarith only [h0,hle]
   exact mL1L (sN _) h1)
 rw[← intFS S hψ_int,hFh.2,← iCM];refine iMo (iFS S hψ_int) (hFh.1.const_mul 2) λ ξ=>?_;rw[← Finset.sum_mul];exact mR (vRψBump_sq_le S ξ) (sN _)
lemma vn:
  ∃ C_K > (0:ℝ),∀ z:R3,‖fderiv ℝ (vz:R3→ℂ) z‖≤C_K/(1+‖z‖)^5:=by
 obtain ⟨C0,hC0⟩:=vz.decay' 0 1;obtain ⟨C5,hC5⟩:=vz.decay' 5 1;set C_K:ℝ:=32*(max C0 0+max C5 0+1);refine ⟨C_K,by positivity,λ z=>?_⟩
 have h0:‖fderiv ℝ (vz:R3→ℂ) z‖ ≤ max C0 0:=by
  have h:=hC0 z;rw[pow_zero,one_mul,norm_iteratedFDeriv_one] at h;exact h.trans (lML _ _)
 have h5:‖z‖^5*‖fderiv ℝ (vz:R3→ℂ) z‖ ≤ max C5 0:=by
  have h:=hC5 z;rw[norm_iteratedFDeriv_one] at h;exact h.trans (lML _ _)
 rw[le_div_iff₀ (by positivity)]
 have h3:(1+‖z‖)^5≤32*(1+‖z‖^5):=by
  rcases le_total ‖z‖ 1 with hle | hge
  ·have h1:(1+‖z‖)^5≤2^5:=pLP (by positivity) (by linarith) 5
   have h2:0≤‖z‖^5:=by positivity
   linarith [show (2:ℝ)^5=32 by norm_num]
  ·have h1:(1+‖z‖)^5≤(2*‖z‖)^5:=pLP (by positivity) (by linarith) 5
   rw[mul_pow,show (2:ℝ)^5=32 by norm_num] at h1
   linarith
 calc
  ‖fderiv ℝ (vz:R3→ℂ) z‖*(1+‖z‖)^5
   ≤ ‖fderiv ℝ (vz:R3→ℂ) z‖*(32*(1+‖z‖^5)):=mL h3 (nN _)
  _=32*(‖fderiv ℝ (vz:R3→ℂ) z‖+‖z‖^5*‖fderiv ℝ (vz:R3→ℂ) z‖):=by ring
  _≤32*(max C0 0+max C5 0):=by linarith only [h0,h5]
  _≤C_K:=by dsimp only [C_K];linarith
lemma v6 {C_K:ℝ} (hCK:0<C_K)
  (hdec:∀ z:R3,‖fderiv ℝ (vz:R3→ℂ) z‖≤C_K/(1+‖z‖)^5)
  (S:Finset ℤ) {x y:R3} (hy:0<‖y‖) (hxy:2*‖y‖≤‖x‖):
  √(∑ k∈S,‖qV k (x-y)-qV k x‖^2)≤32*C_K*‖y‖/‖x‖^4:=by
 have h9:0<‖x‖:=by linarith
 set r:ℝ:=‖x‖/2;have h0:0<r:=by positivity
 have hg:∀ k:ℤ,‖qV k (x-y)-qV k x‖ ≤
   C_K*((2:ℝ)^k)^4*‖y‖/(1+(2:ℝ)^k*r)^5:=λ k=>by
  set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
  have h8:‖(vz:R3→ℂ) (M • (x-y))-(vz:R3→ℂ) (M • x)‖ ≤ (C_K/(1+M*r)^5)*‖M • (x-y)-M • x‖:=by
   have hi:Convex ℝ (segment ℝ (M • x) (M • (x-y))):=convex_segment _ _;refine hi.norm_image_sub_le_of_norm_fderiv_le (λ z _=>(vz.smooth 1).differentiable (by norm_num) z) (λ z hz=>?_) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _);obtain ⟨a,b,ha,hb,hab,rfl⟩:=hz
   have hzn:M*r≤‖a • (M • x)+b • (M • (x-y))‖:=by
    have hm:a • (M • x)+b • (M • (x-y))=M • (x-b • y):=by
     calc
      a • (M • x)+b • (M • (x-y))
       = M • (a • x)+M • (b • (x-y)):=by rw[smul_comm a M,smul_comm b M]
      _=M • (a • x+b • (x-y)):=(smul_add _ _ _).symm
      _=M • (x-b • y):=by congr 1;rw[smul_sub,← add_sub_assoc,← add_smul,hab,one_smul]
    rw[hm,norm_smul,rN hM.le];refine mL ?_ hM.le;have h1:‖x‖-‖b • y‖≤‖x-b • y‖:=norm_sub_norm_le x (b • y);have h2:‖b • y‖≤‖y‖:=by rw[norm_smul,rN hb];exact mL1L (nN y) (by linarith)
    dsimp only [r];linarith
   refine (hdec _).trans ?_;exact div_le_div_of_nonneg_left hCK.le (by positivity) (pLP (by positivity) (by linarith) 5)
  dsimp only [qV];rw[← mul_sub,nM,cNR,rN (by positivity)];have hns:‖M • (x-y)-M • x‖=M*‖y‖:=by rw[← smul_sub,show x-y-x=-y by abel,norm_smul,norm_neg,rN hM.le]
  rw[hns] at h8
  calc
   M^3*‖(vz:R3→ℂ) (M • (x-y))-(vz:R3→ℂ) (M • x)‖
    ≤ M^3*((C_K/(1+M*r)^5)*(M*‖y‖)):=mL h8 (by positivity)
   _=C_K*M^4*‖y‖/(1+M*r)^5:=by ring
 set k0:ℤ:=Int.floor (Real.logb 2 (r⁻¹))
 have h5:(2:ℝ)^k0≤r⁻¹:=by
  have:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) (Int.floor_le (Real.logb 2 (r⁻¹)))
  rwa [Real.rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr h0)] at this
 have h6:r⁻¹<(2:ℝ)^(k0+1):=by
  have:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) (Int.lt_floor_add_one (Real.logb 2 (r⁻¹)))
  rw[Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr h0),← show ((k0+1:ℤ):ℝ)=(k0:ℝ)+1 by push_cast;ring,Real.rpow_intCast] at this
  exact this
 have h7:∀ (q:ℝ),0≤q→q<1→∀ (T:Finset ℕ),∑ n∈T,q^n≤(1-q)⁻¹:=λ q hq0 hq1 T=>by
  obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=⟨T.sup id+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
  calc
   ∑ n∈T,q^n≤∑ n∈Finset.range N,q^n:=fSLS hN λ _ _ _=>pNN hq0 _
   _=(1-q^N)/(1-q):=by rw[geom_sum_eq hq1.ne N,← neg_div_neg_eq];ring
   _≤1/(1-q):=dLD (by linarith [pNN hq0 N]) (by linarith)
   _=(1-q)⁻¹:=one_div _
 set S1:Finset ℤ:=S.filter (λ k=>k≤k0);set S2:Finset ℤ:=S.filter (λ k=>k0<k)
 have h4:∀ g:ℤ→ℝ,∑ k∈S,g k=(∑ k∈S1,g k)+(∑ k∈S2,g k):=λ g=>by
  have hh:Disjoint S1 S2:=Finset.disjoint_filter.mpr λ _ _ h1 h2=>not_lt.mpr h1 h2;have hc:S1 ∪ S2=S:=by ext k;simp only[S1,S2,Finset.mem_union,Finset.mem_filter];constructor <;> [rintro (⟨h,_⟩ | ⟨h,_⟩);intro h];exact h;exact h;exact (le_or_gt k k0).imp (λ h'=>⟨h,h'⟩) (λ h'=>⟨h,h'⟩)
  rw[← Finset.sum_union hh,hc]
 have hS1:∑ k∈S1,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2≤2*r^(-8:ℤ):=by
  have hp:∀ k∈S1,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2≤((2:ℝ)^k0)^8*((2:ℝ)^(-8:ℤ))^(k0-k).toNat:=λ k hk=>by
   have hq:k≤k0:=(Finset.mem_filter.mp hk).2;have hf:1≤(1+(2:ℝ)^k*r)^5:=one_le_pow₀ (by linarith [mN (by positivity:(0:ℝ)≤(2:ℝ)^k) h0.le]);have h1:((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5≤((2:ℝ)^k)^4:=div_le_self (by positivity) hf
   have h2:(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2≤((2:ℝ)^k)^8:=by
    calc
     _≤(((2:ℝ)^k)^4)^2:=pLP (by positivity) h1 2
     _=((2:ℝ)^k)^8:=by ring
   refine h2.trans_eq ?_;have hl:k=k0-((k0-k).toNat:ℤ):=by omega
   conv_lhs=>rw[hl]
   rw[zpow_sub₀ (by norm_num:(2:ℝ)≠0),div_pow,← zpow_natCast ((2:ℝ)^(-8:ℤ)),← zpow_mul,div_eq_mul_inv,zpow_natCast,← pow_mul,
    show (k0-k).toNat*8=8*(k0-k).toNat by ring,
    show (-8:ℤ)*((k0-k).toNat:ℤ)=-((8*(k0-k).toNat:ℕ):ℤ) by push_cast;ring,
    zpow_neg,zpow_natCast]
  calc
   ∑ k∈S1,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2
    ≤ ∑ k∈S1,((2:ℝ)^k0)^8*((2:ℝ)^(-8:ℤ))^(k0-k).toNat:=fSL hp
   _=((2:ℝ)^k0)^8*∑ k∈S1,((2:ℝ)^(-8:ℤ))^(k0-k).toNat:=(fMS _ _ _).symm
   _≤((2:ℝ)^k0)^8*(1-(2:ℝ)^(-8:ℤ))⁻¹:=by
     refine mL ?_ (by positivity)
     have he:Set.InjOn (λ k:ℤ=>(k0-k).toNat) (S1:Set ℤ):=λ a ha b hb hab=>by
      have ha':a≤k0:=(Finset.mem_filter.mp ha).2
      have hb':b≤k0:=(Finset.mem_filter.mp hb).2
      dsimp only at hab;omega
     rw[← Finset.sum_image (f:=λ n:ℕ=>((2:ℝ)^(-8:ℤ))^n) he]
     exact h7 ((2:ℝ)^(-8:ℤ)) (by positivity) (by norm_num) _
   _≤r^(-8:ℤ)*2:=by
     have hd:((2:ℝ)^k0)^8≤r^(-8:ℤ):=by rw[zpow_neg,zpow_ofNat,← inv_pow];exact pLP (by positivity) h5 8
     have h3:(1-(2:ℝ)^(-8:ℤ))⁻¹≤2:=by norm_num
     exact mul_le_mul hd h3 (by positivity) (by positivity)
   _=2*r^(-8:ℤ):=by ring
 have hS2:∑ k∈S2,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2≤2*r^(-8:ℤ):=by
  have ho:∀ k∈S2,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2 ≤
    r^(-10:ℤ)*((2:ℝ)^(k0+1))^(-2:ℤ)*((2:ℝ)^(-2:ℤ))^(k-(k0+1)).toNat:=λ k hk=>by
   have hq:k0+1≤k:=iA1 (Finset.mem_filter.mp hk).2;have hf:((2:ℝ)^k*r)^5≤(1+(2:ℝ)^k*r)^5:=pLP (by positivity) (by linarith) 5
   have h1:((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5≤((2:ℝ)^k)^4/((2:ℝ)^k*r)^5:=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hf
   have h2:(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2≤r^(-10:ℤ)*((2:ℝ)^k)^(-2:ℤ):=by
    calc
     _≤(((2:ℝ)^k)^4/((2:ℝ)^k*r)^5)^2:=pLP (by positivity) h1 2
     _=r^(-10:ℤ)*((2:ℝ)^k)^(-2:ℤ):=by
       rw[zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat]
       have h2k:(2:ℝ)^k≠0:=by positivity
       field_simp [h0.ne',h2k]
   refine h2.trans_eq ?_;have hr:k=(k0+1)+((k-(k0+1)).toNat:ℤ):=by omega
   conv_lhs=>rw[hr]
   rw[zpow_add₀ (by norm_num:(2:ℝ)≠0),mul_zpow,mul_assoc];congr 2;rw[← zpow_natCast ((2:ℝ)^(-2:ℤ)),← zpow_mul,← zpow_mul];congr 1;ring
  calc
   ∑ k∈S2,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2
    ≤ ∑ k∈S2,(r^(-10:ℤ)*((2:ℝ)^(k0+1))^(-2:ℤ))*((2:ℝ)^(-2:ℤ))^(k-(k0+1)).toNat:=
     fSL ho
   _=(r^(-10:ℤ)*((2:ℝ)^(k0+1))^(-2:ℤ))*∑ k∈S2,((2:ℝ)^(-2:ℤ))^(k-(k0+1)).toNat:=
     (fMS _ _ _).symm
   _≤(r^(-10:ℤ)*((2:ℝ)^(k0+1))^(-2:ℤ))*(1-(2:ℝ)^(-2:ℤ))⁻¹:=by
     refine mL ?_ (by positivity)
     have he:Set.InjOn (λ k:ℤ=>(k-(k0+1)).toNat) (S2:Set ℤ):=λ a ha b hb hab=>by
      have ha':k0+1≤a:=iA1 (Finset.mem_filter.mp ha).2
      have hb':k0+1≤b:=iA1 (Finset.mem_filter.mp hb).2
      dsimp only at hab;omega
     rw[← Finset.sum_image (f:=λ n:ℕ=>((2:ℝ)^(-2:ℤ))^n) he]
     exact h7 ((2:ℝ)^(-2:ℤ)) (by positivity) (by norm_num) _
   _≤r^(-8:ℤ)*2:=by
     have hd:((2:ℝ)^(k0+1))^(-2:ℤ)≤r^2:=by
      rw[zpow_neg,zpow_ofNat,← inv_pow]
      have h3:((2:ℝ)^(k0+1))⁻¹≤r:=by rw[inv_le_comm₀ (by positivity) h0];exact h6.le
      exact pLP (by positivity) h3 2
     have hr8:r^(-10:ℤ)*((2:ℝ)^(k0+1))^(-2:ℤ)≤r^(-8:ℤ):=by
      calc
       _≤r^(-10:ℤ)*r^2:=mL hd (by positivity)
       _=r^(-8:ℤ):=by rw[← zpow_ofNat r 2,← zpow_add₀ h0.ne'];congr 1
     have h3:(1-(2:ℝ)^(-2:ℤ))⁻¹≤2:=by norm_num
     exact mul_le_mul hr8 h3 (by positivity) (by positivity)
   _=2*r^(-8:ℤ):=by ring
 have hj:∑ k∈S,‖qV k (x-y)-qV k x‖^2≤(32*C_K*‖y‖/‖x‖^4)^2:=by
  calc
   ∑ k∈S,‖qV k (x-y)-qV k x‖^2
    ≤ ∑ k∈S,(C_K*((2:ℝ)^k)^4*‖y‖/(1+(2:ℝ)^k*r)^5)^2:=
     fSL λ k _=>pLP (nN _) (hg k) 2
   _=(C_K*‖y‖)^2*∑ k∈S,(((2:ℝ)^k)^4/(1+(2:ℝ)^k*r)^5)^2:=by rw[fMS];refine fSC rfl λ k _=>by ring
   _≤(C_K*‖y‖)^2*(4*r^(-8:ℤ)):=by
     refine mL ?_ (sN _)
     rw[h4];linarith only [hS1,hS2]
   _=(32*C_K*‖y‖/‖x‖^4)^2:=by dsimp only [r];rw[zpow_neg,zpow_ofNat];field_simp [h9.ne'];ring
 exact (rSqL hj).trans_eq (rSqS (by positivity))
def zM:R3 ≃ᵐ ℝ × (ℝ × ℝ):=
 ((MeasurableEquiv.toLp 2 (Fin 3→ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (λ _:Fin 3=>ℝ) 0)).trans
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
lemma zP:
  MeasurePreserving zM (vl:Measure R3)
   ((vl:Measure ℝ).prod ((vl:Measure ℝ).prod (vl:Measure ℝ))):=
 ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
  (volume_preserving_piFinSuccAbove (λ _:Fin 3=>ℝ) 0)).trans
  ((MeasurePreserving.id vl).prod (volume_preserving_finTwoArrow ℝ))
lemma vw (a b:Fin 3→ℝ) (hab:∀ i,a i≤b i):
  vl {x:R3 | ∀ i:Fin 3,a i≤x i∧x i≤b i} =
   eR ((b 0-a 0)*(b 1-a 1)*(b 2-a 2)):=by
 have h3:{x:R3 | ∀ i:Fin 3,a i≤x i∧x i≤b i} =
   zM ⁻¹' (Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2))):=by
  ext x;simp only[mem_preimage,mem_prod,mem_Icc,Set.mem_ofPred_eq];exact ⟨λ h=>⟨h 0,h 1,h 2⟩,λ ⟨h0,h1,h2⟩ i=>by fin_cases i <;> assumption⟩
 rw[h3,zP.measure_preimage (mIcc.prod (mIcc.prod mIcc)).nullMeasurableSet,Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,← eRm (sub_nonneg.mpr (hab 1)),← eRm (sub_nonneg.mpr (hab 0))];congr 1;ring
lemma zg (a b:Fin 3→ℝ) (hab:∀ i,a i≤b i):
  vl {x:R3 | ∀ i:Fin 3,a i≤x i∧x i<b i} =
   eR ((b 0-a 0)*(b 1-a 1)*(b 2-a 2)):=by
 have h3:{x:R3 | ∀ i:Fin 3,a i≤x i∧x i<b i} =
   zM ⁻¹' (Ico (a 0) (b 0) ×ˢ (Ico (a 1) (b 1) ×ˢ Ico (a 2) (b 2))):=by
  ext x;simp only[mem_preimage,mem_prod,Set.mem_Ico,Set.mem_ofPred_eq];exact ⟨λ h=>⟨h 0,h 1,h 2⟩,λ ⟨h0,h1,h2⟩ i=>by fin_cases i <;> assumption⟩
 rw[h3,zP.measure_preimage (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet,Measure.prod_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,Real.volume_Ico,← eRm (sub_nonneg.mpr (hab 1)),← eRm (sub_nonneg.mpr (hab 0))];congr 1;ring
lemma zW:
  ∃ C_H > (0:ℝ),∀ (S:Finset ℤ) {y:R3},0<‖y‖ → ∫⁻ x in {x:R3 | 2*‖y‖≤‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))≤eR C_H:=by
 obtain ⟨C_K,hCK,hdec⟩:=vn;refine ⟨2^11*C_K,by positivity,λ S y hy=>?_⟩;let A:ℕ→Set R3:=λ m=>{x:R3 | (2:ℝ)^m*(2*‖y‖)≤‖x‖∧‖x‖<(2:ℝ)^(m+1)*(2*‖y‖)}
 have h2:{x:R3 | 2*‖y‖≤‖x‖} ⊆ ⋃ m:ℕ,A m:=λ x hx=>by
  have h7:1≤‖x‖/(2*‖y‖):=by rw[one_le_div (by positivity)];exact hx
  set m:ℕ:=Nat.floor (Real.logb 2 (‖x‖/(2*‖y‖)));have h0:0≤Real.logb 2 (‖x‖/(2*‖y‖)):=Real.logb_nonneg (by norm_num) h7;refine Set.mem_iUnion.mpr ⟨m,?_,?_⟩
  ·have h1:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) (Nat.floor_le h0)
   rw[rRN,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1;exact (le_div_iff₀ (by positivity)).mp h1
  ·have h1:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) (Nat.lt_floor_add_one (Real.logb 2 (‖x‖/(2*‖y‖))))
   rw[Real.rpow_logb (by norm_num) (by norm_num) (by positivity),← show ((m+1:ℕ):ℝ)=(m:ℝ)+1 by push_cast;ring,rRN] at h1
   exact (div_lt_iff₀ (by positivity)).mp h1
 have h3:∀ m:ℕ,∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)) ≤ eR (2^10*C_K*((1/2:ℝ)^m)):=λ m=>by
  have hR:0<(2:ℝ)^(m+1)*(2*‖y‖):=by positivity
  have h5:vl (A m)≤eR ((2*((2:ℝ)^(m+1)*(2*‖y‖)))^3):=by
   set R:ℝ:=(2:ℝ)^(m+1)*(2*‖y‖)
   have h6:A m ⊆ {x:R3 | ∀ i:Fin 3,-R≤x i∧x i≤R}:=λ x hx i=>by
    have hi:|x i|≤‖x‖:=by simpa only [rNA] using pNL x i
    exact abs_le.mp (hi.trans hx.2.le)
   refine (measure_mono h6).trans_eq ?_;rw[vw (λ _=>-R) (λ _=>R) (λ _=>by linarith)]
   congr 1;ring
  have h4:MsS (A m):=
   (mLe mC cN.measurable).inter
    (mLt cN.measurable mC)
  have hpt:∀ x∈A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)) ≤ eR (32*C_K*‖y‖/((2:ℝ)^m*(2*‖y‖))^4):=λ x hx=>by
   have h2y:2*‖y‖≤‖x‖:=le_trans (by
    have h1:(1:ℝ)≤(2:ℝ)^m:=one_le_pow₀ (by norm_num);nlinarith only [h1,hy]) hx.1
   refine eRl ((v6 hCK hdec S hy h2y).trans ?_);exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pLP (by positivity) hx.1 4)
  calc
   ∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))
    ≤ ∫⁻ _x in A m,eR (32*C_K*‖y‖/((2:ℝ)^m*(2*‖y‖))^4):=
     sLM h4 hpt
   _=eR (32*C_K*‖y‖/((2:ℝ)^m*(2*‖y‖))^4)*vl (A m):=setLIntegral_const (A m) _
   _≤eR (32*C_K*‖y‖/((2:ℝ)^m*(2*‖y‖))^4) *
     eR ((2*((2:ℝ)^(m+1)*(2*‖y‖)))^3):=mul_le_mul' le_rfl h5
   _=eR (2^10*C_K*((1/2:ℝ)^m)):=by
     rw[← eRm (by positivity)]
     congr 1
     rw[pow_succ,one_div,inv_pow]
     have h2m:(2:ℝ)^m≠0:=by positivity
     field_simp [hy.ne',h2m];ring
 calc
  ∫⁻ x in {x:R3 | 2*‖y‖≤‖x‖},
    eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))
   ≤ ∫⁻ x in ⋃ m:ℕ,A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)):=
    lintegral_mono_set h2
  _≤∑' m:ℕ,∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)):=
    lintegral_iUnion_le A _
  _≤∑' m:ℕ,eR (2^10*C_K*((1/2:ℝ)^m)):=ENNReal.tsum_le_tsum h3
  _=eR (2^11*C_K):=by
    have hs:Summable (λ m:ℕ=>2^10*C_K*((1/2:ℝ)^m)):=
     (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw[← ENNReal.ofReal_tsum_of_nonneg (λ _=>by positivity) hs,tsum_mul_left,
     tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1;norm_num;ring
def qo (m:ℤ) (z:Fin 3→ℤ):Set R3:=
 {x:R3 | ∀ i:Fin 3,(z i:ℝ)*(2:ℝ)^m≤x i∧x i<((z i+1:ℤ):ℝ)*(2:ℝ)^m}
def w7 (m:ℤ) (z:Fin 3→ℤ):R3:=
 WithLp.toLp 2 (λ i:Fin 3=>((z i:ℝ)+1/2)*(2:ℝ)^m)
def zK (m:ℤ) (z:Fin 3→ℤ):Set R3:=
 {x:R3 | ∀ i:Fin 3,((z i:ℝ)-3/2)*(2:ℝ)^m≤x i∧x i<((z i:ℝ)+5/2)*(2:ℝ)^m}
def vv (z:Fin 3→ℤ):Fin 3→ℤ:=λ i=>z i/2
def wM:ℕ→(Fin 3→ℤ)→(Fin 3→ℤ)
 | 0,z=>z
 | k+1,z=>vv (wM k z)
lemma vO (a b:ℕ) (z:Fin 3→ℤ):wM (a+b) z=wM a (wM b z):=by
 induction a with
 | zero=>simp[wM]
 | succ a ih =>
  rw[Nat.succ_add,wM,wM,ih]
lemma qk (m:ℤ) (z:Fin 3→ℤ):MsS (qo m z):=by
 have h:qo m z=⋂ i:Fin 3,{x:R3 | (z i:ℝ)*(2:ℝ)^m≤x i∧x i<((z i+1:ℤ):ℝ)*(2:ℝ)^m}:=by ext x;simp[qo]
 rw[h];refine MeasurableSet.iInter λ i=>?_;have hc:Continuous (λ x:R3=>x i):=(EuclideanSpace.proj i).continuous;exact (mLe mC hc.measurable).inter (mLt hc.measurable mC)
lemma wG (m:ℤ) (z:Fin 3→ℤ):MsS (zK m z):=by
 have h:zK m z=⋂ i:Fin 3,{x:R3 | ((z i:ℝ)-3/2)*(2:ℝ)^m≤x i∧x i<((z i:ℝ)+5/2)*(2:ℝ)^m}:=by ext x;simp[zK]
 rw[h];refine MeasurableSet.iInter λ i=>?_;have hc:Continuous (λ x:R3=>x i):=(EuclideanSpace.proj i).continuous;exact (mLe mC hc.measurable).inter (mLt hc.measurable mC)
lemma qL (m:ℤ) (z:Fin 3→ℤ):
  vl (qo m z)=eR (((2:ℝ)^m)^3):=by
 have hab:∀ i:Fin 3,(z i:ℝ)*(2:ℝ)^m≤((z i+1:ℤ):ℝ)*(2:ℝ)^m:=λ i=>by
  push_cast;linarith [show (0:ℝ)<(2:ℝ)^m by positivity]
 rw[qo,zg _ _ hab];congr 1;push_cast;ring
lemma vE (m:ℤ) (z:Fin 3→ℤ):
  vl (zK m z)=eR (64*((2:ℝ)^m)^3):=by
 have hab:∀ i:Fin 3,((z i:ℝ)-3/2)*(2:ℝ)^m≤((z i:ℝ)+5/2)*(2:ℝ)^m:=λ i=>by
  linarith [show (0:ℝ)<(2:ℝ)^m by positivity]
 rw[zK,zg _ _ hab];congr 1;ring
lemma z3 (m:ℤ) (z:Fin 3→ℤ):
  qo m z ⊆ qo (m+1) (vv z):=λ x hx i=>by
 obtain ⟨hlo,hhi⟩:=hx i;have h2m:(0:ℝ)<(2:ℝ)^m:=by positivity
 have h0:(2:ℝ)^(m+1)=2*(2:ℝ)^m:=by rw[zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
 have h1:(2*(z i/2):ℤ)≤z i:=by omega
 have h2:z i+1≤2*(z i/2+1):=by omega
 have h1r:((2*(z i/2):ℤ):ℝ)≤(z i:ℝ):=Int.cast_le.mpr h1;have h2r:((z i+1:ℤ):ℝ)≤((2*(z i/2+1):ℤ):ℝ):=Int.cast_le.mpr h2;dsimp only [vv];rw[h0];constructor
 ·have:((z i/2:ℤ):ℝ)*(2*(2:ℝ)^m)≤(z i:ℝ)*(2:ℝ)^m:=by
   push_cast at h1r;nlinarith only [h1r,h2m]
  linarith
 ·have:((z i+1:ℤ):ℝ)*(2:ℝ)^m≤((z i/2+1:ℤ):ℝ)*(2*(2:ℝ)^m):=by
   push_cast at h2r ⊢;nlinarith only [h2r,h2m]
  linarith
lemma zq (m:ℤ) (k:ℕ) (z:Fin 3→ℤ):
  qo m z ⊆ qo (m+k) (wM k z):=by
 induction k with
 | zero=>simp[wM]
 | succ k ih =>
  have h0:=z3 (m+k) (wM k z);rw[show m+(k:ℤ)+1=m+((k+1:ℕ):ℤ) by push_cast;ring] at h0
  exact ih.trans h0
lemma qI {m:ℤ} {z₁ z₂:Fin 3→ℤ} (hne:z₁≠z₂):
  Disjoint (qo m z₁) (qo m z₂):=by
 rw[disjoint_left];intro x hx₁ hx₂;apply hne;funext i;obtain ⟨hlo1,hhi1⟩:=hx₁ i;obtain ⟨hlo2,hhi2⟩:=hx₂ i;have h2m:(0:ℝ)<(2:ℝ)^m:=by positivity
 have h1:(z₁ i:ℝ)<((z₂ i+1:ℤ):ℝ):=by nlinarith only [hlo1,hhi2,h2m]
 have h0:(z₂ i:ℝ)<((z₁ i+1:ℤ):ℝ):=by nlinarith only [hlo2,hhi1,h2m]
 have hz1:z₁ i<z₂ i+1:=Int.cast_lt.mp h1;have hz2:z₂ i<z₁ i+1:=Int.cast_lt.mp h0;omega
lemma wC {m:ℤ} {k₁ k₂:ℕ} (hle:k₁≤k₂) {z₁ z₂:Fin 3→ℤ}
  (hne:wM (k₂ - k₁) z₁≠z₂):
  Disjoint (qo (m+k₁) z₁) (qo (m+k₂) z₂):=by
 have h0:qo (m+k₁) z₁ ⊆ qo (m+k₂) (wM (k₂ - k₁) z₁):=by
  have h:=zq (m+k₁) (k₂ - k₁) z₁;rwa [show m+(k₁:ℤ)+((k₂ - k₁:ℕ):ℤ)=m+(k₂:ℤ) by omega] at h
 exact (qI hne).mono_left h0
lemma qY {m:ℤ} {z:Fin 3→ℤ} {y:R3} (hy:y∈qo m z):
  ‖y-w7 m z‖≤(2:ℝ)^m:=by
 have h2m:(0:ℝ)<(2:ℝ)^m:=by positivity
 have h0:∀ i:Fin 3,|(y-w7 m z) i|≤(1/2)*(2:ℝ)^m:=λ i=>by
  obtain ⟨hlo,hhi⟩:=hy i;change |y i-((z i:ℝ)+1/2)*(2:ℝ)^m|≤_;push_cast at hhi;rw[abs_le];constructor <;> linarith
 have hsq:‖y-w7 m z‖^2≤((2:ℝ)^m)^2:=by
  rw[EuclideanSpace.norm_eq,Real.sq_sqrt (fSN λ _ _=>sN _)]
  calc
   ∑ i:Fin 3,‖(y-w7 m z) i‖^2
    ≤ ∑ _i:Fin 3,((1/2)*(2:ℝ)^m)^2:=fSL λ i _=>by
     rw[rNA];exact pLP (abs_nonneg _) (h0 i) 2
   _=3*((1/2)*(2:ℝ)^m)^2:=by simp
   _≤((2:ℝ)^m)^2:=by nlinarith [sN ((2:ℝ)^m)]
 nlinarith [nN (y-w7 m z),h2m]
lemma zI {m:ℤ} {z:Fin 3→ℤ} {x:R3} (hx:x∉zK m z):
  2*(2:ℝ)^m≤‖x-w7 m z‖:=by
 have h2m:(0:ℝ)<(2:ℝ)^m:=by positivity
 simp only[zK,Set.mem_ofPred_eq,not_forall,not_and_or,not_le,not_lt] at hx;obtain ⟨i,hi⟩:=hx
 have hge:2*(2:ℝ)^m≤|(x-w7 m z) i|:=by
  change 2*(2:ℝ)^m≤|x i-((z i:ℝ)+1/2)*(2:ℝ)^m|
  rcases hi with hlt | hge'
  ·rw[abs_of_neg (by linarith)];linarith
  ·rw[abs_of_nonneg (by linarith)];linarith
 exact hge.trans (by simpa only [rNA] using pNL (x-w7 m z) i)
lemma vM {m:ℤ} {z:Fin 3→ℤ} {x y:R3}
  (hx:x∈qo m z) (hy:y∈qo m z):
  ‖x-y‖≤2*(2:ℝ)^m:=by
 have h1:=qY hx;have h2:=qY hy
 calc
  ‖x-y‖=‖(x-w7 m z)-(y-w7 m z)‖:=by congr 1;abel
  _≤‖x-w7 m z‖+‖y-w7 m z‖:=nS _ _
  _≤2*(2:ℝ)^m:=by linarith
lemma zR (S:Finset ℤ) {Q:Set R3} (hQm:MsS Q)
  {b:R3→ℂ} (hb1:Integrable b vl) (hsupp:∀ y,y∉Q→b y=0)
  (hcancel:∫ y:R3,b y=0) (c x:R3):
  qc S b x≤∫ y in Q,√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=by
 let F:R3→EuclideanSpace ℂ S:=λ y =>
  WithLp.toLp 2 (λ k:S=>(qV k.1 (x-y)-qV k.1 (x-c))*b y)
 have h4:Integrable F vl:=by
  have hsm:ASM F vl:=by
   have h9:F=λ y=>∑ k:S,((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:ℂ):=by
    ext y j;have ha:=map_sum (EuclideanSpace.proj j:EuclideanSpace ℂ S →L[ℂ] ℂ) (λ k:S=>((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:ℂ)) Finset.univ;change (F y) j=(∑ k:S,((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:ℂ)) j;change (F y) j=(EuclideanSpace.proj j) (∑ k:S,_);rw[ha]
    simp only[F,EuclideanSpace.proj,PiLp.proj_apply,PiLp.smul_apply,sEM,PiLp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
   rw[h9];refine (Finset.aestronglyMeasurable_sum (Finset.univ:Finset S) (f:=λ (k:S) (y:R3)=>((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:ℂ)) λ k _=>?_).congr (oF λ y=>by simp)
   exact ((((qC k.1).comp (cC.sub cId)).sub cC).aestronglyMeasurable.mul
    hb1.aestronglyMeasurable).smul aestronglyMeasurable_const
  have hbd:∃ C ≥ (0:ℝ),∀ k:S,∀ z:R3,‖qV k.1 z‖≤C:=by
   classical
   choose CK hCK0 hCK using λ k:S=>w9 k.1
   refine ⟨∑ k:S,CK k,fSN λ k _=>(hCK0 k).le,λ k z =>
    (hCK k z).trans (Finset.single_le_sum (λ j _=>(hCK0 j).le) (Finset.mem_univ k))⟩
  obtain ⟨C,hC0,hC⟩:=hbd;refine (hb1.norm.const_mul (2*C*√S.card)).mono' hsm (oF λ y=>?_);rw[EuclideanSpace.norm_eq]
  calc
   √(∑ k:S,‖(qV k.1 (x-y)-qV k.1 (x-c))*b y‖^2)
    ≤ √(∑ _k:S,(2*C*‖b y‖)^2):=rSqL (fSL λ k _=>by
     rw[nM]
     refine pLP (by positivity) (mR ?_ (nN _)) 2
     calc
      ‖qV k.1 (x-y)-qV k.1 (x-c)‖≤‖qV k.1 (x-y)‖+‖qV k.1 (x-c)‖:=nS _ _
      _≤C+C:=add_le_add (hC k _) (hC k _)
      _=2*C:=by ring)
   _=√((S.card:ℝ)*(2*C*‖b y‖)^2):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
   _=2*C*√S.card*‖b y‖:=by rw[rSqM (Nat.cast_nonneg _),rSqS (by positivity)];ring
 have h5:∀ k:S,(∫ y:R3,F y) k=q8 k.1 b x:=λ k=>by
  have h6:=ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj k:EuclideanSpace ℂ S →L[ℂ] ℂ) h4;change (EuclideanSpace.proj k) (∫ y:R3,F y)=q8 k.1 b x;rw[← h6];dsimp only [F,q8,EuclideanSpace.proj,PiLp.proj_apply]
  have h1:Integrable (λ y:R3=>qV k.1 (x-y)*b y) vl:=by
   obtain ⟨CK,hCK0,hCK⟩:=w9 k.1;exact (hb1.norm.const_mul CK).mono' (((qC k.1).comp (cC.sub cId)).aestronglyMeasurable.mul hb1.aestronglyMeasurable) (oF λ y=>by rw[nM];exact mR (hCK _) (nN _))
  have h2:Integrable (λ y:R3=>qV k.1 (x-c)*b y) vl:=hb1.const_mul _
  calc
   ∫ y:R3,(qV k.1 (x-y)-qV k.1 (x-c))*b y
    = ∫ y:R3,(qV k.1 (x-y)*b y-qV k.1 (x-c)*b y):=
     iCA (oF λ y=>sub_mul _ _ _)
   _=(∫ y:R3,qV k.1 (x-y)*b y) - ∫ y:R3,qV k.1 (x-c)*b y:=integral_sub h1 h2
   _=(∫ y:R3,qV k.1 (x-y)*b y)-qV k.1 (x-c)*∫ y:R3,b y:=by rw[iCM]
   _=∫ y:R3,qV k.1 (x-y)*b y:=by rw[hcancel,mul_zero,sub_zero]
 have h3:qc S b x=‖∫ y:R3,F y‖:=by
  rw[qc,EuclideanSpace.norm_eq];congr 1;rw[← Finset.sum_attach S];exact fSC rfl λ k _=>by rw[h5 k]
 have h0:∀ y:R3,‖F y‖=√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=λ y=>by
  rw[EuclideanSpace.norm_eq]
  have h7:∑ k:S,‖(qV k.1 (x-y)-qV k.1 (x-c))*b y‖^2 = (∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖^2:=by
   rw[Finset.sum_mul,← Finset.sum_attach S];refine fSC rfl λ k _=>by rw[nM,mul_pow]
  rw[h7,rSqM (fSN λ _ _=>sN _),rSqS (nN _)]
 have h8:∫ y:R3,‖F y‖=∫ y in Q,√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=by
  rw[← iInd hQm];refine iCA (oF λ y=>?_);dsimp only;rw[h0 y]
  by_cases hy:y∈Q
  ·rw[iM hy]
  ·rw[iNM hy,hsupp y hy,nZ,mul_zero]
 rw[h3,← h8];exact nIL F
set_option maxHeartbeats 800000 in
lemma vg
  (hfourierL2:∀ {f:R3→ℂ},Integrable f vl→(hf2:MemLp f 2 vl) → ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f)
  {C_H:ℝ} (hCH:0<C_H)
  (hHorm:∀ (S:Finset ℤ) {y:R3},0<‖y‖ → ∫⁻ x in {x:R3 | 2*‖y‖≤‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))≤eR C_H)
  (S:Finset ℤ) (m₀:ℤ) (Z₀:Finset (Fin 3→ℤ)) (c:(Fin 3→ℤ)→ℂ)
  {lam:ℝ} (hlam:0<lam):
  let f:R3→ℂ:=λ x=>∑ z∈Z₀,(qo m₀ z).indicator (λ _=>c z) x
  vl {x:R3 | lam<qc S f x}≤eR ((128+4*C_H)/lam*∫ x:R3,‖f x‖):=by
 classical
 intro f
 have h4:Integrable f vl:=by
  refine iFS Z₀ λ z _=>?_;rw[iiIff (qk m₀ z)];exact iOC (hs:=by rw[qL];exact eNt)
 have p9:∀ z∈Z₀,∀ x∈qo m₀ z,f x=c z:=λ z hz x hx=>by
  dsimp only [f];rw[Finset.sum_eq_single z]
  ·exact iM hx _
  ·intro z' _ hne
   exact iNM (Set.disjoint_right.mp (qI hne) hx) _
  ·intro h;exact absurd hz h
 have pc:∀ x:R3,(∀ z∈Z₀,x∉qo m₀ z)→f x=0:=λ x hx=>by
  dsimp only [f];exact fSZ λ z hz=>iNM (hx z hz) _
 obtain ⟨K,hK⟩:∃ K:ℕ,∫ x:R3,‖f x‖≤lam*((2:ℝ)^(m₀+(K:ℤ)))^3:=by
  have pv:0<lam*((2:ℝ)^m₀)^3:=by positivity
  obtain ⟨K,hK⟩:=exists_nat_gt ((∫ x:R3,‖f x‖)/(lam*((2:ℝ)^m₀)^3));refine ⟨K,?_⟩
  have h2K:(K:ℝ)≤((2:ℝ)^K)^3:=by
   have h1:(K:ℝ)≤(2:ℝ)^K:=by exact_mod_cast Nat.lt_two_pow_self.le
   have h2:(1:ℝ)≤(2:ℝ)^K:=one_le_pow₀ (by norm_num);nlinarith [sN ((2:ℝ)^K)]
  have hle:(∫ x:R3,‖f x‖)/(lam*((2:ℝ)^m₀)^3)≤((2:ℝ)^K)^3:=hK.le.trans h2K;have u0:=(div_le_iff₀ pv).mp hle
  calc
   ∫ x:R3,‖f x‖≤((2:ℝ)^K)^3*(lam*((2:ℝ)^m₀)^3):=u0
   _=lam*((2:ℝ)^m₀*(2:ℝ)^(K:ℤ))^3:=by rw[zpow_natCast];ring
   _=lam*((2:ℝ)^(m₀+(K:ℤ)))^3:=by rw[zpow_add₀ (by norm_num:(2:ℝ)≠0)]
 let h9:ℕ × (Fin 3→ℤ)→Prop:=λ q =>
  lam*((2:ℝ)^(m₀+(q.1:ℤ)))^3<∫ x in qo (m₀+q.1) q.2,‖f x‖
 let hi:Finset (ℕ × (Fin 3→ℤ)):=
  (Finset.range (K+1)).biUnion λ k=>Z₀.image λ z=>(k,wM k z)
 let h0:Finset (ℕ × (Fin 3→ℤ)):=
  hi.filter λ q=>h9 q∧∀ j:ℕ,q.1<j→j≤K→¬ h9 (j,wM (j-q.1) q.2)
 have hr:∀ w:Fin 3→ℤ,¬ h9 (K,w):=λ w hw=>by
  dsimp only [h9] at hw
  have hle:∫ x in qo (m₀+K) w,‖f x‖≤∫ x:R3,‖f x‖:=
   setIntegral_le_integral h4.norm (oF λ _=>nN _)
  linarith only [hw,hle,hK]
 have h8:∀ q∈h0,q.1<K:=λ q hq=>by
  have pq:q∈hi:=(Finset.mem_filter.mp hq).1;have hbad:h9 q:=(Finset.mem_filter.mp hq).2.1;rw[Finset.mem_biUnion] at pq;obtain ⟨k,hk,hkz⟩:=pq;rw[Finset.mem_image] at hkz;obtain ⟨_,_,hqeq⟩:=hkz;have hle:q.1≤K:=by rw[← hqeq];exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_contra hge
  have heq:q.1=K:=by omega
  exact hr q.2 (by rwa [← heq])
 have h3:∀ q₁∈h0,∀ q₂∈h0,q₁≠q₂ → Disjoint (qo (m₀+q₁.1) q₁.2) (qo (m₀+q₂.1) q₂.2):=by
  intro q₁ hq₁ q₂ hq₂ hne;rcases le_total q₁.1 q₂.1 with hle | hle
  ·rcases eq_or_lt_of_le hle with heq | hlt
   ·have hw:q₁.2≠q₂.2:=λ h=>hne (Prod.ext heq h)
    rw[heq];exact qI hw
   ·refine wC hle λ hanc=>?_
    have pw:h9 q₂:=(Finset.mem_filter.mp hq₂).2.1;have hd:=(Finset.mem_filter.mp hq₁).2.2 q₂.1 hlt (h8 q₂ hq₂).le;rw[hanc] at hd;exact hd pw
  ·rcases eq_or_lt_of_le hle with heq | hlt
   ·have hw:q₁.2≠q₂.2:=λ h=>hne (Prod.ext heq.symm h)
    rw[heq];exact qI hw
   ·refine (wC hle λ hanc=>?_).symm
    have px:h9 q₁:=(Finset.mem_filter.mp hq₁).2.1;have hd:=(Finset.mem_filter.mp hq₂).2.2 q₁.1 hlt (h8 q₁ hq₁).le;rw[hanc] at hd;exact hd px
 have hn:∀ q∈h0,lam*((2:ℝ)^(m₀+q.1))^3<∫ x in qo (m₀+q.1) q.2,‖f x‖:=
  λ q hq=>(Finset.mem_filter.mp hq).2.1
 have ho:∀ q∈h0,∫ x in qo (m₀+q.1) q.2,‖f x‖≤8*lam*((2:ℝ)^(m₀+q.1))^3:=by
  intro q hq;have u1:=h8 q hq;have hd:=(Finset.mem_filter.mp hq).2.2 (q.1+1) (Nat.lt_succ_self _) u1;simp only[h9,not_lt,Nat.add_sub_cancel_left] at hd
  have p5:qo (m₀+q.1) q.2 ⊆ qo (m₀+((q.1+1:ℕ):ℤ)) (wM 1 q.2):=by
   have h:=z3 (m₀+q.1) q.2;rwa [show m₀+(q.1:ℤ)+1=m₀+((q.1+1:ℕ):ℤ) by push_cast;ring] at h
  calc
   ∫ x in qo (m₀+q.1) q.2,‖f x‖
    ≤ ∫ x in qo (m₀+((q.1+1:ℕ):ℤ)) (wM 1 q.2),‖f x‖:=
     setIntegral_mono_set h4.norm.integrableOn (oF λ _=>nN _) p5.eventuallyLE
   _≤lam*((2:ℝ)^(m₀+((q.1+1:ℕ):ℤ)))^3:=hd
   _=8*lam*((2:ℝ)^(m₀+q.1))^3:=by
     rw[show m₀+((q.1+1:ℕ):ℤ)=(m₀+q.1)+1 by push_cast;ring,
      zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one];ring
 let avg:ℕ × (Fin 3→ℤ)→ℂ:=λ q =>
  ((((2:ℝ)^(m₀+q.1))^3)⁻¹:ℝ) • ∫ x in qo (m₀+q.1) q.2,f x
 let b:(ℕ × (Fin 3→ℤ))→R3→ℂ:=λ q =>
  (qo (m₀+q.1) q.2).indicator (λ x=>f x-avg q)
 let g:R3→ℂ:=λ x=>f x - ∑ q∈h0,b q x
 have h6:∀ q:ℕ × (Fin 3→ℤ),Integrable (b q) vl:=λ q=>by
  rw[iiIff (qk _ _)];exact h4.integrableOn.sub (iOC (hs:=by rw[qL];exact eNt))
 have p2:∀ q:ℕ × (Fin 3→ℤ),∫ x:R3,b q x=0:=λ q=>by
  rw[iInd (qk _ _),integral_sub h4.integrableOn (iOC (hs:=by rw[qL];exact eNt)),sIC,Measure.real_def,qL,toR (by positivity)]
  dsimp only [avg];rw[smul_smul,mul_inv_cancel₀ (by positivity),one_smul,sub_self]
 have pd:∀ q∈h0,‖avg q‖≤8*lam:=λ q hq=>by
  dsimp only [avg];rw[norm_smul,rN (by positivity)]
  have h1:‖∫ x in qo (m₀+q.1) q.2,f x‖≤∫ x in qo (m₀+q.1) q.2,‖f x‖:=
   nIL _
  have h2:=ho q hq;have hl:0<((2:ℝ)^(m₀+q.1))^3:=by positivity
  calc
   (((2:ℝ)^(m₀+q.1))^3)⁻¹*‖∫ x in qo (m₀+q.1) q.2,f x‖
    ≤ (((2:ℝ)^(m₀+q.1))^3)⁻¹*(8*lam*((2:ℝ)^(m₀+q.1))^3):=
     mL (h1.trans h2) (by positivity)
   _=8*lam:=by field_simp [hl.ne']
 have py:∀ q:ℕ × (Fin 3→ℤ),∫ x:R3,‖b q x‖≤2*∫ x in qo (m₀+q.1) q.2,‖f x‖:=λ q=>by
  have pi:(λ x=>‖b q x‖)=(qo (m₀+q.1) q.2).indicator (λ x=>‖f x-avg q‖):=by ext x;by_cases hx:x∈qo (m₀+q.1) q.2 <;> simp[b,hx]
  rw[pi,iInd (qk _ _)]
  calc
   ∫ x in qo (m₀+q.1) q.2,‖f x-avg q‖
    ≤ ∫ x in qo (m₀+q.1) q.2,(‖f x‖+‖avg q‖):=
     sIM (h4.integrableOn.sub (iOC (hs:=by rw[qL];exact eNt))).norm
      (h4.norm.integrableOn.add (iOC (hs:=by rw[qL];exact eNt)))
      (qk _ _) λ x _=>nS _ _
   _=(∫ x in qo (m₀+q.1) q.2,‖f x‖)+∫ x in qo (m₀+q.1) q.2,‖avg q‖:=
     integral_add h4.norm.integrableOn (iOC (hs:=by rw[qL];exact eNt))
   _≤(∫ x in qo (m₀+q.1) q.2,‖f x‖)+∫ x in qo (m₀+q.1) q.2,‖f x‖:=by
     refine add_le_add le_rfl ?_
     rw[sIC,Measure.real_def,qL,toR (by positivity),sEM]
     dsimp only [avg]
     rw[norm_smul,rN (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
     exact nIL _
   _=2*∫ x in qo (m₀+q.1) q.2,‖f x‖:=by ring
 have hc:∑ q∈h0,∫ x in qo (m₀+q.1) q.2,‖f x‖≤∫ x:R3,‖f x‖:=by
  rw[← integral_biUnion_finset h0 (λ q _=>qk _ _)
   (λ q₁ hq₁ q₂ hq₂ hne=>h3 q₁ hq₁ q₂ hq₂ hne) (λ _ _=>h4.norm.integrableOn)]
  exact setIntegral_le_integral h4.norm (oF λ _=>nN _)
 have ha:Integrable g vl:=h4.sub (iFS h0 λ q _=>h6 q)
 have pe:∀ x:R3,‖g x‖≤8*lam:=λ x=>by
  by_cases hex:∃ q∈h0,x∈qo (m₀+q.1) q.2
  ·obtain ⟨q,hq,hxq⟩:=hex
   have hgx:g x=avg q:=by
    dsimp only [g];rw[Finset.sum_eq_single q]
    ·dsimp only [b];rw[iM hxq];ring
    ·intro q' hq' hne
     exact iNM (disjoint_left.mp (h3 q hq q' hq' hne.symm) hxq) _
    ·intro h;exact absurd hq h
   rw[hgx];exact pd q hq
  ·push_neg at hex
   have hgx:g x=f x:=by
    dsimp only [g];rw[fSZ λ q hq=>iNM (hex q hq) _,sub_zero]
   rw[hgx]
   by_cases hz:∃ z∈Z₀,x∈qo m₀ z
   ·obtain ⟨z,hz,hxz⟩:=hz
    have hh:¬ h9 (0,z):=by
     intro hbad0;let p3:Finset ℕ:=(Finset.range (K+1)).filter λ j=>h9 (j,wM j z);have pf:0∈p3:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K),by simpa [wM] using hbad0⟩;let hg:=p3.max' ⟨0,pf⟩;have he:hg∈p3:=Finset.max'_mem p3 ⟨0,pf⟩;have p7:hg≤K:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp he).1)
     have p0:h9 (hg,wM hg z):=(Finset.mem_filter.mp he).2
     have pp:(hg,wM hg z)∈h0:=by
      refine Finset.mem_filter.mpr ⟨?_,p0,λ j hj1 hj2 hbj=>?_⟩
      ·exact Finset.mem_biUnion.mpr ⟨hg,Finset.mem_range.mpr (Nat.lt_succ_of_le p7),Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩
      ·rw[← vO,Nat.sub_add_cancel hj1.le] at hbj
       have ps:j∈p3:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2),hbj⟩;exact not_le_of_gt hj1 (Finset.le_max' p3 j ps)
     exact hex _ pp (zq m₀ hg z hxz)
    simp only[h9,not_lt,Int.ofNat_zero,add_zero] at hh
    have pj:∫ y in qo m₀ z,‖f y‖=‖c z‖*((2:ℝ)^m₀)^3:=by
     have hp:Set.EqOn (λ y=>‖f y‖) (λ _=>‖c z‖) (qo m₀ z):=
      λ y hy=>by dsimp only;rw[p9 z hz y hy]
     rw[sICF (qk m₀ z) hp,sIC,Measure.real_def,qL,toR (by positivity),sEM,mul_comm]
    rw[p9 z hz x hxz];have hl:0<((2:ℝ)^m₀)^3:=by positivity
    nlinarith only [hh,pj,hl,hlam]
   ·push_neg at hz
    rw[pc x hz,nZ];positivity
 have pt:∫ x:R3,‖g x‖≤∫ x:R3,‖f x‖:=by
  let Ω:Set R3:=⋃ q∈h0,qo (m₀+q.1) q.2;have hΩm:MsS Ω:=Finset.measurableSet_biUnion h0 λ q _=>qk _ _;rw[← integral_add_compl hΩm ha.norm,← integral_add_compl hΩm h4.norm];refine add_le_add ?_ (le_of_eq ?_)
  ·rw[integral_biUnion_finset h0 (λ q _=>qk _ _)
    (λ q₁ hq₁ q₂ hq₂ hne=>h3 q₁ hq₁ q₂ hq₂ hne) (λ _ _=>ha.norm.integrableOn),
    integral_biUnion_finset h0 (λ q _=>qk _ _)
    (λ q₁ hq₁ q₂ hq₂ hne=>h3 q₁ hq₁ q₂ hq₂ hne) (λ _ _=>h4.norm.integrableOn)]
   refine fSL λ q hq=>?_
   have hp:Set.EqOn (λ x=>‖g x‖) (λ _=>‖avg q‖) (qo (m₀+q.1) q.2):=λ x hxq=>by
    have hgx:g x=avg q:=by
     dsimp only [g];rw[Finset.sum_eq_single q]
     ·dsimp only [b];rw[iM hxq];ring
     ·intro q' hq' hne
      exact iNM (disjoint_left.mp (h3 q hq q' hq' hne.symm) hxq) _
     ·intro h;exact absurd hq h
    dsimp only;rw[hgx]
   rw[sICF (qk _ _) hp,sIC,Measure.real_def,qL,toR (by positivity),sEM];dsimp only [avg];rw[norm_smul,rN (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul];exact nIL _
  ·refine sICF hΩm.compl λ x hx=>?_
   have hd:∀ q∈h0,x∉qo (m₀+q.1) q.2:=λ q hq hxq =>
    hx (Set.mem_biUnion hq hxq)
   dsimp only [g];rw[fSZ λ q hq=>iNM (hd q hq) _,sub_zero]
 have hf:Integrable (λ x:R3=>‖g x‖^2) vl:=
  (ha.norm.const_mul (8*lam)).mono' (ha.aestronglyMeasurable.norm.pow 2)
   (oF λ x=>by
    rw[rN (sN _),sq];exact mR (pe x) (nN _))
 have hg2:MemLp g 2 vl:=by
  refine ⟨ha.aestronglyMeasurable,?_⟩;rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have heq:(∫⁻ x:R3,‖g x‖ₑ^(2:ℝ))=∫⁻ x:R3,eR (‖g x‖^2):=
   lC λ x=>by rw[← eRN,eRp (nN _) (by norm_num),rP2]
  rw[heq,← eFi hf (oF λ _=>sN _)];exact eNt
 have p8:∫ x:R3,‖g x‖^2≤8*lam*∫ x:R3,‖f x‖:=by
  calc
   ∫ x:R3,‖g x‖^2≤∫ x:R3,(8*lam)*‖g x‖:=
     iMo hf (ha.norm.const_mul _) λ x=>by
      rw[sq];exact mR (pe x) (nN _)
   _=8*lam*∫ x:R3,‖g x‖:=iCM _ _
   _≤8*lam*∫ x:R3,‖f x‖:=mL pt (by positivity)
 let Ωstar:Set R3:=⋃ q∈h0,zK (m₀+q.1) q.2;have hΩstar_m:MsS Ωstar:=Finset.measurableSet_biUnion h0 λ q _=>wG _ _;have pu:f=λ x=>g x+∑ q∈h0,b q x:=by ext x;dsimp only [g];ring
 have hu:∀ x:R3,qc S f x≤qc S g x+∑ q∈h0,qc S (b q) x:=λ x=>by
  rw[pu];have h1:=zc S ha (iFS h0 λ q _=>h6 q) x;have h2:=zT h0 S (λ q _=>h6 q) x;linarith only [h1,h2]
 have p4:{x:R3 | lam<qc S f x} ⊆
   {x:R3 | lam/2<qc S g x} ∪ Ωstar ∪ {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x}:=by
  intro x hx;change lam<qc S f x at hx
  by_cases hxΩ:x∈Ωstar
  ·exact Or.inl (Or.inr hxΩ)
  ·have hle:=hu x
   by_cases hg':lam/2<qc S g x
   ·exact Or.inl (Or.inl hg')
   ·exact Or.inr ⟨hxΩ,by linarith only [hx,hle,hg']⟩
 have po:vl {x:R3 | lam/2<qc S g x}≤eR (64/lam*∫ x:R3,‖f x‖):=by
  obtain ⟨hsq_int,hsq_L2⟩:=zL hfourierL2 S ha hg2
  have pr:AEMeasurable (λ x:R3=>eR (qc S g x^2)) vl:=
   hsq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have p6:=mul_meas_ge_le_lintegral₀ pr (eR ((lam/2)^2))
  have p5:{x:R3 | lam/2<qc S g x} ⊆ {x:R3 | eR ((lam/2)^2)≤eR (qc S g x^2)}:=
   λ x hx=>eRl (pLP (by positivity) hx.le 2)
  have h1:eR ((lam/2)^2)*vl {x:R3 | lam/2<qc S g x} ≤ eR (∫ x:R3,qc S g x^2):=by
   calc
    _≤eR ((lam/2)^2)*vl {x:R3 | eR ((lam/2)^2)≤eR (qc S g x^2)}:=
      mul_le_mul' le_rfl (measure_mono p5)
    _≤∫⁻ x:R3,eR (qc S g x^2):=p6
    _=eR (∫ x:R3,qc S g x^2):=
      (eFi hsq_int (oF λ _=>sN _)).symm
  have hl:eR ((lam/2)^2)≠0:=(eRpos.mpr (by positivity)).ne';have pz:eR ((lam/2)^2)≠⊤:=eNt
  calc
   vl {x:R3 | lam/2<qc S g x}
    ≤ eR (∫ x:R3,qc S g x^2)/eR ((lam/2)^2):=
     (ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inl pz)).mpr (by rwa [mul_comm])
   _=eR ((∫ x:R3,qc S g x^2)/(lam/2)^2):=
     (ENNReal.ofReal_div_of_pos (by positivity)).symm
   _≤eR (64/lam*∫ x:R3,‖f x‖):=by
     refine eRl ?_
     have ht:0≤∫ x:R3,‖f x‖:=iN λ _=>nN _
     rw[div_le_iff₀ (by positivity)]
     calc
      ∫ x:R3,qc S g x^2≤2*∫ x:R3,‖g x‖^2:=hsq_L2
      _≤2*(8*lam*∫ x:R3,‖f x‖):=by linarith only [p8]
      _=64/lam*(∫ x:R3,‖f x‖)*(lam/2)^2:=by field_simp [hlam.ne'];ring
 have pn:vl Ωstar≤eR (64/lam*∫ x:R3,‖f x‖):=by
  calc
   vl Ωstar≤∑ q∈h0,vl (zK (m₀+q.1) q.2):=measure_biUnion_finset_le h0 _
   _=∑ q∈h0,eR (64*((2:ℝ)^(m₀+q.1))^3):=
     fSC rfl λ q _=>vE _ _
   _=eR (∑ q∈h0,64*((2:ℝ)^(m₀+q.1))^3):=
     (ENNReal.ofReal_sum_of_nonneg λ _ _=>by positivity).symm
   _≤eR (64/lam*∫ x:R3,‖f x‖):=by
     refine eRl ?_
     calc
      ∑ q∈h0,64*((2:ℝ)^(m₀+q.1))^3
       = 64/lam*∑ q∈h0,lam*((2:ℝ)^(m₀+q.1))^3:=by rw[fMS];refine fSC rfl λ q _=>by field_simp [hlam.ne']
      _≤64/lam*∑ q∈h0,∫ x in qo (m₀+q.1) q.2,‖f x‖:=
        mL (fSL λ q hq=>(hn q hq).le) (by positivity)
      _≤64/lam*∫ x:R3,‖f x‖:=mL hc (by positivity)
 have p1:∀ q∈h0,∫⁻ x in Ωstarᶜ,eR (qc S (b q) x) ≤ eR (2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=by
  intro q hq;let Q:=qo (m₀+q.1) q.2;let h7:=zK (m₀+q.1) q.2;let cq:=w7 (m₀+q.1) q.2;have hj:Ωstarᶜ ⊆ h7ᶜ:=Set.compl_subset_compl.mpr λ x hx=>Set.mem_biUnion hq hx;let h5:R3→R3→ℝ:=λ x y=>√(∑ k∈S,‖qV k (x-y)-qV k (x-cq)‖^2)
  have hb:Continuous (uncurry h5):=by
   refine Continuous.sqrt (continuous_finset_sum S λ k _=>?_);exact (((qC k).comp (cFst.sub cSnd)).sub ((qC k).comp (cFst.sub cC))).norm.pow 2
  have hpt:∀ x:R3,eR (qc S (b q) x) ≤
    ∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=λ x=>by
   have h1:=zR S (qk _ _) (h6 q) (λ y hy=>iNM hy _) (p2 q) cq x
   have ht:IgO (λ y=>h5 x y*‖b q y‖) Q vl:=by
    have hbd:∃ C ≥ (0:ℝ),∀ k∈S,∀ z:R3,‖qV k z‖≤C:=by
     choose CK hCK0 hCK using λ k:ℤ=>w9 k
     refine ⟨∑ k∈S,CK k,fSN λ k _=>(hCK0 k).le,λ k hk z =>
      (hCK k z).trans (Finset.single_le_sum (λ j _=>(hCK0 j).le) hk)⟩
    obtain ⟨C,hC0,hC⟩:=hbd;refine ((h6 q).norm.integrableOn.const_mul (2*C*√S.card)).mono' ((hb.comp (cC.prodMk cId)).aestronglyMeasurable.restrict.mul (h6 q).aestronglyMeasurable.norm.restrict) (oF λ y=>?_);rw[rN (mN (rSqN _) (nN _))];refine mR ?_ (nN _)
    calc
     h5 x y≤√(∑ _k∈S,(2*C)^2):=rSqL (fSL λ k hk=>by
       refine pLP (nN _) ?_ 2
       calc
        ‖qV k (x-y)-qV k (x-cq)‖≤‖qV k (x-y)‖+‖qV k (x-cq)‖:=nS _ _
        _≤C+C:=add_le_add (hC k hk _) (hC k hk _)
        _=2*C:=by ring)
     _=2*C*√S.card:=by rw[Finset.sum_const,nsmul_eq_mul,rSqM (Nat.cast_nonneg _),rSqS (by positivity)];ring
   calc
    eR (qc S (b q) x)
     ≤ eR (∫ y in Q,h5 x y*‖b q y‖):=eRl h1
    _=∫⁻ y in Q,eR (h5 x y*‖b q y‖):=
      eFi ht (oF λ _=>by positivity)
    _=∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=lC λ y=>by
      rw[eRm (rSqN _),eRN]
  have pk:∀ y∈Q,∫⁻ x in h7ᶜ,eR (h5 x y)≤eR C_H:=λ y hy=>by
   by_cases hyc:y=cq
   ·have hz:∀ x:R3,h5 x y=0:=λ x=>by simp[h5,hyc]
    simp[hz]
   ·have pl:0<‖y-cq‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
    have pg:(λ z:R3=>z+cq) ⁻¹' h7ᶜ ⊆ {z:R3 | 2*‖y-cq‖≤‖z‖}:=λ z hz=>by
     have hx:z+cq∉zK (m₀+q.1) q.2:=hz;have h1:2*(2:ℝ)^(m₀+q.1)≤‖z+cq-cq‖:=zI hx;have h2:‖y-cq‖≤(2:ℝ)^(m₀+q.1):=qY hy;rw[add_sub_cancel_right] at h1;change 2*‖y-cq‖≤‖z‖;linarith only [h1,h2]
    have ph:∫⁻ x in h7ᶜ,eR (h5 x y) =
      ∫⁻ z in ((λ z:R3=>z+cq) ⁻¹' h7ᶜ),eR (√(∑ k∈S,‖qV k (z-(y-cq))-qV k z‖^2)):=by
     have hm':MsS ((λ z:R3=>z+cq) ⁻¹' h7ᶜ):=
      (mId.add_const cq) (wG _ _).compl
     rw[← lInd (wG _ _).compl,← lintegral_add_right_eq_self _ cq,← lInd hm'];refine lC λ z=>?_
     by_cases hz:z+cq∈h7ᶜ
     ·have hz':z∈(λ z:R3=>z+cq) ⁻¹' h7ᶜ:=hz
      rw[iM hz,iM hz'];refine congrArg eR (congrArg Real.sqrt (fSC rfl λ k _=>?_));rw[show z+cq-y=z-(y-cq) by abel,add_sub_cancel_right]
     ·have hz':z∉(λ z:R3=>z+cq) ⁻¹' h7ᶜ:=hz
      rw[iNM hz,iNM hz']
    rw[ph];exact (lintegral_mono_set pg).trans (hHorm S pl)
  calc
   ∫⁻ x in Ωstarᶜ,eR (qc S (b q) x)
    ≤ ∫⁻ x in h7ᶜ,eR (qc S (b q) x):=lintegral_mono_set hj
   _≤∫⁻ x in h7ᶜ,∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=
     lM hpt
   _=∫⁻ y in Q,∫⁻ x in h7ᶜ,eR (h5 x y)*‖b q y‖ₑ:=by
     refine lSwp ?_
     exact (hb.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mul
      (h6 q).aestronglyMeasurable.enorm.comp_snd).mono_measure
       (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
   _=∫⁻ y in Q,(∫⁻ x in h7ᶜ,eR (h5 x y))*‖b q y‖ₑ:=lC λ y=>by
     have hm:Msb (λ x:R3=>eR (h5 x y)):=
      (hb.comp (cId.prodMk cC)).measurable.ennreal_ofReal
     exact lintegral_mul_const _ hm
   _≤∫⁻ y in Q,eR C_H*‖b q y‖ₑ:=sLM (qk _ _) λ y hy =>
     mul_le_mul' (pk y hy) le_rfl
   _=eR C_H*∫⁻ y in Q,‖b q y‖ₑ:=lCM _ _ eNt
   _≤eR C_H*∫⁻ y:R3,‖b q y‖ₑ:=mul_le_mul' le_rfl (setLIntegral_le_lintegral Q _)
   _=eR C_H*eR (∫ y:R3,‖b q y‖):=by rw[← ofReal_integral_norm_eq_lintegral_enorm (h6 q)]
   _=eR (C_H*∫ y:R3,‖b q y‖):=(eRm hCH.le).symm
   _≤eR (2*C_H*∫ y in Q,‖f y‖):=by
     refine eRl ?_
     have:=py q
     nlinarith only [this,hCH]
 have pm:vl {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x} ≤ eR (4*C_H/lam*∫ x:R3,‖f x‖):=by
  have pb:AEMeasurable (λ x:R3=>eR (∑ q∈h0,qc S (b q) x)) (vl.restrict Ωstarᶜ):=by
   have h1:ASM (λ x:R3=>∑ q∈h0,qc S (b q) x) vl:=
    (Finset.aestronglyMeasurable_sum h0 λ q _=>qT S (h6 q)).congr
     (oF λ x=>by simp)
   exact h1.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self
  have p6:=mul_meas_ge_le_lintegral₀ pb (eR (lam/2))
  have p5:{x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x} ⊆
    {x:R3 | eR (lam/2)≤eR (∑ q∈h0,qc S (b q) x)} ∩ Ωstarᶜ:=
   λ x ⟨hx1,hx2⟩=>⟨eRl hx2.le,hx1⟩
  have pa:vl {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x} ≤ (vl.restrict Ωstarᶜ) {x:R3 | eR (lam/2)≤eR (∑ q∈h0,qc S (b q) x)}:=by
   rw[Measure.restrict_apply' hΩstar_m.compl];exact measure_mono p5
  have hv:∫⁻ x in Ωstarᶜ,eR (∑ q∈h0,qc S (b q) x) ≤ eR (2*C_H*∫ x:R3,‖f x‖):=by
   have pi:(λ x:R3=>eR (∑ q∈h0,qc S (b q) x)) = λ x=>∑ q∈h0,eR (qc S (b q) x):=by
    ext x;exact ENNReal.ofReal_sum_of_nonneg λ _ _=>rSqN _
   rw[pi,lintegral_finsetSum' h0 λ q _ =>
    (qT S (h6 q)).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self]
   calc
    ∑ q∈h0,∫⁻ x in Ωstarᶜ,eR (qc S (b q) x)
     ≤ ∑ q∈h0,eR (2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=
      fSL p1
    _=eR (∑ q∈h0,2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=
      (ENNReal.ofReal_sum_of_nonneg λ _ _=>by
       exact mN (by positivity) (iN λ _=>nN _)).symm
    _≤eR (2*C_H*∫ x:R3,‖f x‖):=by
      refine eRl ?_
      rw[← fMS];exact mL hc (by positivity)
  have h1:eR (lam/2)*vl {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x} ≤ eR (2*C_H*∫ x:R3,‖f x‖):=
   (mul_le_mul' le_rfl pa).trans (p6.trans hv)
  have hl:eR (lam/2)≠0:=(eRpos.mpr (by positivity)).ne'
  calc
   vl {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x}
    ≤ eR (2*C_H*∫ x:R3,‖f x‖)/eR (lam/2):=
     (ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inl eNt)).mpr (by rwa [mul_comm])
   _=eR ((2*C_H*∫ x:R3,‖f x‖)/(lam/2)):=
     (ENNReal.ofReal_div_of_pos (by positivity)).symm
   _=eR (4*C_H/lam*∫ x:R3,‖f x‖):=by congr 1;field_simp [hlam.ne'];ring
 calc
  vl {x:R3 | lam<qc S f x}
   ≤ vl ({x:R3 | lam/2<qc S g x} ∪ Ωstar ∪ {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x}):=
    measure_mono p4
  _≤vl {x:R3 | lam/2<qc S g x}+vl Ωstar +
    vl {x∈Ωstarᶜ | lam/2<∑ q∈h0,qc S (b q) x}:=
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  _≤eR (64/lam*∫ x:R3,‖f x‖)+eR (64/lam*∫ x:R3,‖f x‖) +
    eR (4*C_H/lam*∫ x:R3,‖f x‖):=
    add_le_add (add_le_add po pn) pm
  _=eR ((128+4*C_H)/lam*∫ x:R3,‖f x‖):=by
    have hnn:0≤∫ x:R3,‖f x‖:=iN λ _=>nN _
    rw[← eRa (by positivity) (by positivity),
     ← eRa (by positivity) (by positivity)]
    congr 1;ring
lemma zQ
  (hfourierL2:∀ {f:R3→ℂ},Integrable f vl→(hf2:MemLp f 2 vl) → ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f)
  {C_H:ℝ} (hCH:0<C_H)
  (hHorm:∀ (S:Finset ℤ) {y:R3},0<‖y‖ → ∫⁻ x in {x:R3 | 2*‖y‖≤‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))≤eR C_H)
  (S:Finset ℤ) {h:R3→ℂ} (hcont:Continuous h) (hsupp:HCS h)
  {lam:ℝ} (hlam:0<lam):
  vl {x:R3 | lam<qc S h x}≤eR ((128+4*C_H)/lam*∫ x:R3,‖h x‖):=by
 classical
 set C_W:ℝ:=128+4*C_H;have hCW:0<C_W:=by positivity
 have hh1:Integrable h vl:=hcont.integrable_of_hasCompactSupport hsupp;obtain ⟨R0,hR0⟩:=hsupp.isBounded.subset_closedBall (0:R3);obtain ⟨R,hR⟩:=exists_nat_gt (max R0 1);have p0:(0:ℝ)<R:=by linarith [lMR R0 1]
 let B:Set R3:={x:R3 | ∀ i:Fin 3,-(R:ℝ)≤x i∧x i<R}
 have hBm:MsS B:=by
  have h1:B=⋂ i:Fin 3,{x:R3 | -(R:ℝ)≤x i∧x i<R}:=by ext x;simp[B]
  rw[h1]
  exact MeasurableSet.iInter λ i =>
   (mLe mC (EuclideanSpace.proj i).continuous.measurable).inter
    (mLt (EuclideanSpace.proj i).continuous.measurable mC)
 have h6:vl B=eR ((2*(R:ℝ))^3):=by
  rw[zg (λ _=>-(R:ℝ)) (λ _=>(R:ℝ)) (λ _=>by linarith)]
  congr 1;ring
 have hd:∀ x:R3,x∉B→h x=0:=λ x hx=>by
  by_contra hne
  have hj:x∈closedBall (0:R3) R0:=hR0 (subset_tsupport h (Function.mem_support.mpr hne));rw[mem_closedBall,dZR] at hj;apply hx;intro i;have hi:|x i|≤R0:=le_trans (by simpa only [rNA] using pNL x i) hj;have hlt:R0<R:=(lML R0 1).trans_lt hR;exact ⟨by linarith [(abs_le.mp hi).1],by linarith [(abs_le.mp hi).2]⟩
 have huc:UniformContinuous h:=hsupp.uniformContinuous_of_continuous hcont
 suffices hforall:∀ η > (0:ℝ),vl {x:R3 | lam<qc S h x}≤eR (C_W/lam*(∫ x:R3,‖h x‖)+η) by
  have hw:Filter.Tendsto (λ n:ℕ=>eR (C_W/lam*(∫ x:R3,‖h x‖)+((n:ℝ)+1)⁻¹))
    Filter.atTop (nhds (eR (C_W/lam*∫ x:R3,‖h x‖))):=by
   refine eOR.continuousAt.tendsto.comp ?_
   have h0:Filter.Tendsto (λ n:ℕ=>((n:ℝ)+1)⁻¹) Filter.atTop (nhds 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
   simpa only [add_zero] using tendsto_const_nhds.add h0
  exact ge_of_tendsto hw (Filter.Eventually.of_forall λ n=>hforall _ (by positivity))
 intro η hη;have hr:0≤∫ x:R3,‖h x‖:=iN λ _=>nN _;set A:ℝ:=C_W/lam*∫ x:R3,‖h x‖;set θ:ℝ:=min (1/4) (η/(6*(A+1)));have hθ_pos:0<θ:=lt_min (by norm_num) (by positivity);have hθ_le:θ≤1/4:=min_le_left _ _;have h1θ:(3/4:ℝ)≤1 - θ:=by linarith
 have hθ_err:C_W/((1 - θ)*lam)*(∫ x:R3,‖h x‖)≤A+η/3:=by
  have hy:C_W/((1 - θ)*lam)*(∫ x:R3,‖h x‖)=A/(1 - θ):=by dsimp only [A];field_simp [hlam.ne',show (1 - θ)≠0 by linarith]
  rw[hy,div_le_iff₀ (by linarith)]
  have hθ2:θ*(A+1)≤η/6:=by
   have hle:θ≤η/(6*(A+1)):=min_le_right _ _
   have:=(le_div_iff₀ (by positivity:(0:ℝ)<6*(A+1))).mp hle
   linarith
  have hq:0≤A:=by positivity
  nlinarith only [hθ2,h1θ,hθ_pos,hq,hη]
 set V:ℝ:=(2*(R:ℝ))^3;have hb:0<V:=by positivity
 set ε:ℝ:=min (η/(3*(C_W/((1 - θ)*lam)*V+1))) (√(η*(θ*lam)^2/(6*V)));have hε_pos:0<ε:=lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity));obtain ⟨δ,hδ_pos,hδ⟩:=Metric.uniformContinuous_iff.mp huc ε hε_pos
 obtain ⟨n,hn⟩:∃ n:ℕ,2*(2:ℝ)^(-(n:ℤ))<δ:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (2/δ);refine ⟨n,?_⟩;have h1:(n:ℝ)≤(2:ℝ)^n:=by exact_mod_cast Nat.lt_two_pow_self.le
  have h2:2/δ<(2:ℝ)^n:=hn.trans_le h1;rw[zpow_neg,zpow_natCast,← div_eq_mul_inv,div_lt_iff₀ (by positivity)];exact (div_lt_iff₀ hδ_pos).mp h2 |>.trans_eq (mul_comm _ _)
 let m₀:ℤ:=-(n:ℤ);let N:ℤ:=(R:ℤ)*(2:ℤ)^n;let IZ:Finset ℤ:=Finset.Ico (-N) N;let Z₀:Finset (Fin 3→ℤ):=Fintype.piFinset λ _:Fin 3=>IZ;let c:(Fin 3→ℤ)→ℂ:=λ z=>h (w7 m₀ z);let f:R3→ℂ:=λ x=>∑ z∈Z₀,(qo m₀ z).indicator (λ _=>c z) x
 have h3:Integrable f vl:=by
  refine iFS Z₀ λ z _=>?_;rw[iiIff (qk m₀ z)];exact iOC (hs:=by rw[qL];exact eNt)
 have hc:∀ x∈B,∃ z∈Z₀,x∈qo m₀ z:=λ x hx=>by
  let z:Fin 3→ℤ:=λ i=>Int.floor (x i*(2:ℝ)^n);have h2n:(0:ℝ)<(2:ℝ)^n:=by positivity
  have hh:(2:ℝ)^m₀=((2:ℝ)^n)⁻¹:=by dsimp only [m₀];rw[zpow_neg,zpow_natCast]
  refine ⟨z,Fintype.mem_piFinset.mpr λ i=>Finset.mem_Ico.mpr ⟨?_,?_⟩,λ i=>?_⟩
  ·have hlo:-(R:ℝ)≤x i:=(hx i).1
   have h1:((-N:ℤ):ℝ)≤x i*(2:ℝ)^n:=by dsimp only [N];push_cast;nlinarith only [hlo,h2n]
   exact Int.le_floor.mpr h1
  ·have hhi:x i<(R:ℝ):=(hx i).2
   have h1:x i*(2:ℝ)^n<(N:ℝ):=by dsimp only [N];push_cast;nlinarith only [hhi,h2n]
   exact Int.floor_lt.mpr h1
  ·rw[hh]
   have hfl:=Int.floor_le (x i*(2:ℝ)^n);have hlt:=Int.lt_floor_add_one (x i*(2:ℝ)^n);constructor
   ·rw[← div_eq_mul_inv];exact (div_le_iff₀ h2n).mpr hfl
   ·rw[← div_eq_mul_inv,lt_div_iff₀ h2n];push_cast;exact hlt
 have h7:∀ z∈Z₀,qo m₀ z ⊆ B:=λ z hz x hx i=>by
  have hzi:=Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i);obtain ⟨hlo,hhi⟩:=hx i;have h2n:(0:ℝ)<(2:ℝ)^n:=by positivity
  have hh:(2:ℝ)^m₀=((2:ℝ)^n)⁻¹:=by dsimp only [m₀];rw[zpow_neg,zpow_natCast]
  rw[hh] at hlo hhi;have h1:(-(N:ℝ))≤(z i:ℝ):=by exact_mod_cast hzi.1
  have h2:((z i+1:ℤ):ℝ)≤(N:ℝ):=Int.cast_le.mpr (iA1 hzi.2);have hNr:(N:ℝ)=(R:ℝ)*(2:ℝ)^n:=by dsimp only [N];push_cast;rfl
  constructor
  ·have:-(R:ℝ)=(-(N:ℝ))*((2:ℝ)^n)⁻¹:=by rw[hNr];field_simp [h2n.ne']
   rw[this];exact (mR h1 (by positivity)).trans hlo
  ·have:(R:ℝ)=(N:ℝ)*((2:ℝ)^n)⁻¹:=by rw[hNr];field_simp [h2n.ne']
   rw[this];exact hhi.trans_le (mR h2 (by positivity))
 have h5:∀ x:R3,‖h x-f x‖≤B.indicator (λ _=>ε) x:=λ x=>by
  by_cases hxB:x∈B
  ·rw[iM hxB]
   obtain ⟨z,hz,hxz⟩:=hc x hxB
   have hfx:f x=h (w7 m₀ z):=by
    dsimp only [f,c];rw[Finset.sum_eq_single z]
    ·exact iM hxz _
    ·intro z' _ hne
     exact iNM (Set.disjoint_right.mp (qI hne) hxz) _
    ·intro h';exact absurd hz h'
   rw[hfx]
   have hp:dist x (w7 m₀ z)<δ:=by
    rw[dist_eq_norm];have h1:=qY hxz;have h2:(2:ℝ)^m₀≤2*(2:ℝ)^m₀:=by linarith [show (0:ℝ)<(2:ℝ)^m₀ by positivity]
    exact (h1.trans h2).trans_lt hn
   exact (dist_eq_norm (h x) (h (w7 m₀ z)) ▸ hδ hp).le
  ·rw[iNM hxB,hd x hxB]
   have hfx:f x=0:=fSZ λ z hz =>
    iNM (λ hxz=>hxB (h7 z hz hxz)) _
   rw[hfx,sub_zero,nZ]
 have ha:∫ x:R3,‖h x-f x‖≤ε*V:=by
  calc
   ∫ x:R3,‖h x-f x‖≤∫ x:R3,B.indicator (λ _=>ε) x:=
     iMo (hh1.sub h3).norm
      ((iOC (hs:=by rw[h6];exact eNt)).integrable_indicator hBm)
      h5
   _=ε*V:=by
     rw[iInd hBm,sIC,Measure.real_def,h6,
      toR (by positivity),sEM,mul_comm]
 have h4:Integrable (λ x:R3=>‖h x-f x‖^2) vl:=
  ((hh1.sub h3).norm.const_mul ε).mono' ((hh1.sub h3).aestronglyMeasurable.norm.pow 2)
   (oF λ x=>by
    rw[rN (sN _),sq];have h1:‖h x-f x‖≤ε:=(h5 x).trans (by by_cases hx:x∈B <;> simp[hx,hε_pos.le]);exact mR h1 (nN _))
 have hg:MemLp (λ x=>h x-f x) 2 vl:=by
  refine ⟨(hh1.sub h3).aestronglyMeasurable,?_⟩;rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have heq:(∫⁻ x:R3,‖h x-f x‖ₑ^(2:ℝ))=∫⁻ x:R3,eR (‖h x-f x‖^2):=
   lC λ x=>by rw[← eRN,eRp (nN _) (by norm_num),rP2]
  rw[heq,← eFi h4 (oF λ _=>sN _)];exact eNt
 have h9:∫ x:R3,‖h x-f x‖^2≤ε^2*V:=by
  calc
   ∫ x:R3,‖h x-f x‖^2≤∫ x:R3,B.indicator (λ _=>ε^2) x:=
     iMo h4
      ((iOC (hs:=by rw[h6];exact eNt)).integrable_indicator hBm)
      λ x=>by
       by_cases hx:x∈B
       ·rw[iM hx]
        exact pLP (nN _) (by simpa [hx] using h5 x) 2
       ·rw[iNM hx]
        have h0:‖h x-f x‖≤0:=by simpa [hx] using h5 x
        have:‖h x-f x‖=0:=le_antisymm h0 (nN _)
        rw[this];norm_num
   _=ε^2*V:=by
     rw[iInd hBm,sIC,Measure.real_def,h6,
      toR (by positivity),sEM,mul_comm]
 have ho:∫ x:R3,‖f x‖≤(∫ x:R3,‖h x‖)+ε*V:=by
  calc
   ∫ x:R3,‖f x‖≤∫ x:R3,(‖h x‖+‖h x-f x‖):=
     iMo h3.norm (hh1.norm.add (hh1.sub h3).norm) λ x=>by
      calc
       ‖f x‖=‖h x-(h x-f x)‖:=by congr 1;ring
       _≤‖h x‖+‖h x-f x‖:=nS _ _
   _=(∫ x:R3,‖h x‖)+∫ x:R3,‖h x-f x‖:=integral_add hh1.norm (hh1.sub h3).norm
   _≤(∫ x:R3,‖h x‖)+ε*V:=add_le_add le_rfl ha
 have he:{x:R3 | lam<qc S h x} ⊆
   {x:R3 | (1 - θ)*lam<qc S f x} ∪ {x:R3 | θ*lam<qc S (λ y=>h y-f y) x}:=by
  intro x hx;change lam<qc S h x at hx
  have hf:qc S h x≤qc S f x+qc S (λ y=>h y-f y) x:=by
   have heq:h=λ y=>f y+(h y-f y):=by ext y;ring
   conv_lhs=>rw[heq]
   exact zc S h3 (hh1.sub h3) x
  by_cases h1:(1 - θ)*lam<qc S f x
  ·exact Or.inl h1
  ·refine Or.inr ?_
   change θ*lam<qc S (λ y=>h y-f y) x;have h8:(1 - θ)*lam+θ*lam=lam:=by ring
   linarith only [hx,hf,h1,h8]
 have hv1:vl {x:R3 | (1 - θ)*lam<qc S f x}≤eR (A+2*η/3):=by
  refine (vg hfourierL2 hCH hHorm S m₀ Z₀ c (by positivity:0<(1 - θ)*lam)).trans ?_;refine eRl ?_
  have hε1:C_W/((1 - θ)*lam)*(ε*V)≤η/3:=by
   have hle:ε≤η/(3*(C_W/((1 - θ)*lam)*V+1)):=min_le_left _ _;have hm:=(le_div_iff₀ (by positivity:(0:ℝ)<3*(C_W/((1 - θ)*lam)*V+1))).mp hle;nlinarith only [hm,hε_pos]
  calc
   C_W/((1 - θ)*lam)*∫ x:R3,‖f x‖
    ≤ C_W/((1 - θ)*lam)*((∫ x:R3,‖h x‖)+ε*V):=mL ho (by positivity)
   _=C_W/((1 - θ)*lam)*(∫ x:R3,‖h x‖)+C_W/((1 - θ)*lam)*(ε*V):=by ring
   _≤(A+η/3)+η/3:=add_le_add hθ_err hε1
   _=A+2*η/3:=by ring
 have hv2:vl {x:R3 | θ*lam<qc S (λ y=>h y-f y) x}≤eR (η/3):=by
  obtain ⟨hsq_int,hsq_L2⟩:=zL hfourierL2 S (hh1.sub h3) hg;change ∫ x:R3,qc S (λ y=>h y-f y) x^2≤2*∫ x:R3,‖h x-f x‖^2 at hsq_L2
  have hk:AEMeasurable (λ x:R3=>eR (qc S (λ y=>h y-f y) x^2)) vl:=
   hsq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hl:=mul_meas_ge_le_lintegral₀ hk (eR ((θ*lam)^2))
  have ht:{x:R3 | θ*lam<qc S (λ y=>h y-f y) x} ⊆
    {x:R3 | eR ((θ*lam)^2)≤eR (qc S (λ y=>h y-f y) x^2)}:=
   λ x hx=>eRl (pLP (by positivity) hx.le 2)
  have h1:eR ((θ*lam)^2)*vl {x:R3 | θ*lam<qc S (λ y=>h y-f y) x} ≤ eR (∫ x:R3,qc S (λ y=>h y-f y) x^2):=
   (mul_le_mul' le_rfl (measure_mono ht)).trans
    (hl.trans_eq (eFi hsq_int (oF λ _=>sN _)).symm)
  have hu:eR ((θ*lam)^2)≠0:=(eRpos.mpr (by positivity)).ne'
  calc
   vl {x:R3 | θ*lam<qc S (λ y=>h y-f y) x}
    ≤ eR (∫ x:R3,qc S (λ y=>h y-f y) x^2)/eR ((θ*lam)^2):=
     (ENNReal.le_div_iff_mul_le (Or.inl hu) (Or.inl eNt)).mpr (by rwa [mul_comm])
   _=eR ((∫ x:R3,qc S (λ y=>h y-f y) x^2)/(θ*lam)^2):=
     (ENNReal.ofReal_div_of_pos (by positivity)).symm
   _≤eR (η/3):=by
     refine eRl ?_
     rw[div_le_iff₀ (by positivity)]
     have hε2:ε^2≤η*(θ*lam)^2/(6*V):=by
      have hle:ε≤√(η*(θ*lam)^2/(6*V)):=min_le_right _ _
      exact (pLP hε_pos.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
     have hv:2*(ε^2*V)≤η/3*(θ*lam)^2:=by
      have:=mR hε2 hb.le
      have heq:η*(θ*lam)^2/(6*V)*V=η/6*(θ*lam)^2:=by field_simp [hb.ne']
      linarith only [this,heq]
     linarith only [hsq_L2,h9,hv]
 calc
  vl {x:R3 | lam<qc S h x}
   ≤ vl {x:R3 | (1 - θ)*lam<qc S f x} +
    vl {x:R3 | θ*lam<qc S (λ y=>h y-f y) x}:=
    (measure_mono he).trans (measure_union_le _ _)
  _≤eR (A+2*η/3)+eR (η/3):=add_le_add hv1 hv2
  _=eR (A+η):=by
    rw[← eRa (by positivity) (by positivity)]
    congr 1;ring
lemma zv {f:R3→ℝ} (hf_nn:∀ x,0≤f x) (hf_m:AEMeasurable f vl):
  ∫⁻ x:R3,eR (f x^(6/5:ℝ)) =
   ∫⁻ t in Ioi (0:ℝ),eR ((6/5:ℝ)*t^(1/5:ℝ))*vl {x:R3 | t<f x}:=by
 have h1d:∀ a:ℝ,0≤a → eR (a^(6/5:ℝ)) =
    ∫⁻ t in Ioi (0:ℝ),(Ioo (0:ℝ) a).indicator (λ t=>eR ((6/5:ℝ)*t^(1/5:ℝ))) t:=by
  intro a ha;rcases eq_or_lt_of_le ha with rfl | ha_pos
  ·simp[rZR (by norm_num:(6/5:ℝ)≠0)]
  ·rw[lInd mIoo,Measure.restrict_restrict mIoo,Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
   have h8:IgO (λ t:ℝ=>(6/5:ℝ)*t^(1/5:ℝ)) (Ioo 0 a) vl:=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)<1/5)).1.mono_set
     Set.Ioo_subset_Ioc_self |>.const_mul _
   rw[← eFi h8
    (aRoM mIoo λ t ht=>mN (by norm_num) (rNN ht.1.le _))]
   congr 1;rw[← integral_Ioc_eq_integral_Ioo,← iIOL ha_pos.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:ℝ)<1/5))];rw[show (1/5:ℝ)+1=6/5 by norm_num,rZR (by norm_num:(6/5:ℝ)≠0)]
   ring
 have h0:AEMeasurable (uncurry λ x:R3=>λ t:ℝ =>
   ({p:R3 × ℝ | p.2<f p.1}).indicator (λ p=>eR ((6/5:ℝ)*p.2^(1/5:ℝ))) (x,t))
   (vl.prod (vl.restrict (Ioi (0:ℝ)))):=by
  let g:=hf_m.mk f;have hgm:Msb g:=hf_m.measurable_mk
  have h3:Msb (λ p:R3 × ℝ =>
    ({q:R3 × ℝ | q.2<g q.1}).indicator (λ q=>eR ((6/5:ℝ)*q.2^(1/5:ℝ))) p):=by
   refine Measurable.indicator ?_ (mLt mSnd (hgm.comp mFst));exact (mC.mul (mSnd.pow_const _)).ennreal_ofReal
  refine h3.aemeasurable.congr ?_
  have h6:∀ᵐ p:R3 × ℝ ∂(vl.prod (vl.restrict (Ioi (0:ℝ)))),f p.1=g p.1:=
   Measure.quasiMeasurePreserving_fst.ae hf_m.ae_eq_mk
  filter_upwards [h6] with p hp
  show ({q:R3 × ℝ | q.2<g q.1}).indicator (λ q=>eR ((6/5:ℝ)*q.2^(1/5:ℝ))) p =
   ({q:R3 × ℝ | q.2<f q.1}).indicator (λ q=>eR ((6/5:ℝ)*q.2^(1/5:ℝ))) p
  by_cases hlt:p.2<f p.1
  ·have h1:p∈{q:R3 × ℝ | q.2<g q.1}:=by change p.2<g p.1;rwa [← hp]
   have h2:p∈{q:R3 × ℝ | q.2<f q.1}:=hlt;rw[iM h1,iM h2]
  ·have h1:p∉{q:R3 × ℝ | q.2<g q.1}:=by change ¬(p.2<g p.1);rwa [← hp]
   have h2:p∉{q:R3 × ℝ | q.2<f q.1}:=hlt;rw[iNM h1,iNM h2]
 calc
  ∫⁻ x:R3,eR (f x^(6/5:ℝ))
   = ∫⁻ x:R3,∫⁻ t in Ioi (0:ℝ),
     ({p:R3 × ℝ | p.2<f p.1}).indicator (λ p=>eR ((6/5:ℝ)*p.2^(1/5:ℝ))) (x,t):=
    lC λ x=>by
     rw[h1d (f x) (hf_nn x)]
     refine setLIntegral_congr_fun mIoi λ t ht=>?_
     by_cases hlt:t<f x
     ·have h1:t∈Ioo (0:ℝ) (f x):=⟨ht,hlt⟩
      have h2:(x,t)∈{p:R3 × ℝ | p.2<f p.1}:=hlt
      rw[iM h1,iM h2]
     ·have h1:t∉Ioo (0:ℝ) (f x):=λ h=>hlt h.2
      have h2:(x,t)∉{p:R3 × ℝ | p.2<f p.1}:=hlt
      rw[iNM h1,iNM h2]
  _=∫⁻ t in Ioi (0:ℝ),∫⁻ x:R3,
     ({p:R3 × ℝ | p.2<f p.1}).indicator (λ p=>eR ((6/5:ℝ)*p.2^(1/5:ℝ))) (x,t):=
    lSwp h0
  _=∫⁻ t in Ioi (0:ℝ),eR ((6/5:ℝ)*t^(1/5:ℝ))*vl {x:R3 | t<f x}:=
    lC λ t=>by
     have h7:(λ x:R3=>({p:R3 × ℝ | p.2<f p.1}).indicator
       (λ p=>eR ((6/5:ℝ)*p.2^(1/5:ℝ))) (x,t)) =
       ({x:R3 | t<f x}).indicator (λ _=>eR ((6/5:ℝ)*t^(1/5:ℝ))):=by
      ext x;by_cases h:t<f x <;> simp[h]
     rw[h7]
     let g:=hf_m.mk f
     have hgm:Msb g:=hf_m.measurable_mk
     have h4:({x:R3 | t<f x}:Set R3) =ᵐ[vl] {x:R3 | t<g x}:=by
      filter_upwards [hf_m.ae_eq_mk] with x hx
      change (t<f x)=(t<g x);rw[hx]
     have h5:({x:R3 | t<f x}).indicator (λ _=>eR ((6/5:ℝ)*t^(1/5:ℝ))) =ᵐ[vl]
       ({x:R3 | t<g x}).indicator (λ _=>eR ((6/5:ℝ)*t^(1/5:ℝ))):=by
      filter_upwards [hf_m.ae_eq_mk] with x hx
      by_cases h:t<f x
      ·have h1:x∈{x:R3 | t<f x}:=h
       have h2:x∈{x:R3 | t<g x}:=by change t<g x;dsimp only [g];rwa [← hx]
       rw[iM h1,iM h2]
      ·have h1:x∉{x:R3 | t<f x}:=h
       have h2:x∉{x:R3 | t<g x}:=by change ¬(t<g x);dsimp only [g];rwa [← hx]
       rw[iNM h1,iNM h2]
     rw[lCA h5,
      lInd (mLt mC hgm),setLIntegral_const,
      measure_congr h4]
lemma zl
  (hfourierL2:∀ {f:R3→ℂ},Integrable f vl→(hf2:MemLp f 2 vl) → ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f)
  {C_H:ℝ} (hCH:0<C_H)
  (hHorm:∀ (S:Finset ℤ) {y:R3},0<‖y‖ → ∫⁻ x in {x:R3 | 2*‖y‖≤‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))≤eR C_H)
  (S:Finset ℤ) (h:SW R3 ℂ):
  ∫ x:R3,qc S h x^(6/5:ℝ)≤(12*(128+4*C_H)+20)*∫ x:R3,‖h x‖^(6/5:ℝ):=by
 set C_W:ℝ:=128+4*C_H;have hCW:0<C_W:=by positivity
 have hh1:Integrable (h:R3→ℂ) vl:=h.integrable
 have p3:Integrable (λ x:R3=>‖h x‖^(6/5:ℝ)) vl:=by
  obtain ⟨C,hC⟩:=h.decay' 0 0
  have hbd:∀ x:R3,‖h x‖ ≤ max C 0:=λ x=>by
   have:=hC x;rw[pow_zero,one_mul,nIF0] at this
   exact this.trans (lML _ _)
  refine (hh1.norm.const_mul ((max C 0)^(1/5:ℝ))).mono' (h.continuous.norm.rpow_const (λ _=>Or.inr (by norm_num))).aestronglyMeasurable (oF λ x=>?_);rw[rN (by positivity)]
  have he:‖h x‖^(6/5:ℝ)=‖h x‖^(1/5:ℝ)*‖h x‖:=by
   rcases eq_or_lt_of_le (nN (h x)) with h0 | hq
   ·rw[← h0,rZR (by norm_num),mul_zero]
   ·rw[show (6/5:ℝ)=1/5+1 by norm_num,Real.rpow_add hq,Real.rpow_one]
  rw[he];exact mR (rLP (nN _) (hbd x) (by norm_num)) (nN _)
 let w:ℝ→R3→ℝ:=λ t x=>max (‖h x‖-t) 0/max ‖h x‖ t;let h7:ℝ→R3→ℂ:=λ t x=>(w t x:ℂ)*h x;let h3:ℝ→R3→ℂ:=λ t x=>h x-h7 t x
 have hb:∀ t > (0:ℝ),∀ x:R3,‖h7 t x‖=max (‖h x‖-t) 0:=λ t ht x=>by
  dsimp only [h7,w];rw[nM,cNR,rN (div_nonneg (lMR _ _) (le_trans ht.le (lMR _ _)))];rcases le_or_gt ‖h x‖ t with hle | hgt
  ·rw[max_eq_right (by linarith),zero_div,zero_mul]
  ·rw[max_eq_left (by linarith),max_eq_left hgt.le,div_mul_cancel₀ _ (by linarith)]
 have h9:∀ t > (0:ℝ),∀ x:R3,‖h3 t x‖=min ‖h x‖ t:=λ t ht x=>by
  have p4:h3 t x=(((1-w t x:ℝ):ℂ)*h x):=by dsimp only [h3,h7];push_cast;ring
  have p7:w t x≤1:=by
   dsimp only [w];rw[div_le_one (lt_of_lt_of_le ht (lMR _ _))];rcases le_or_gt ‖h x‖ t with hle | hgt
   ·rw[max_eq_right (by linarith)];exact le_trans ht.le (lMR _ _)
   ·rw[max_eq_left (by linarith),max_eq_left hgt.le];linarith
  rw[p4,nM,cNR,rN (by linarith)];dsimp only [w];rcases le_or_gt ‖h x‖ t with hle | hgt
  ·rw[max_eq_right (by linarith),zero_div,sub_zero,one_mul,min_eq_left hle]
  ·rw[max_eq_left (by linarith),max_eq_left hgt.le,min_eq_right hgt.le]
   have hy:(0:ℝ)<‖h x‖:=lt_trans ht hgt;field_simp [hy.ne'];ring
 have h6:∀ t > (0:ℝ),Continuous (h7 t):=λ t ht=>by
  refine Continuous.mul (cOR.comp ?_) h.continuous;exact ((h.continuous.norm.sub cC).max cC).div (h.continuous.norm.max cC) (λ x=>(lt_of_lt_of_le ht (lMR _ _)).ne')
 have h5:∀ t > (0:ℝ),HCS (h7 t):=λ t ht=>by
  obtain ⟨C,hC⟩:=h.decay' 1 0
  have hn:Function.support (h7 t) ⊆ closedBall (0:R3) (max C 0/t):=λ x hx=>by
   rw[mem_closedBall,dZR]
   have hgt:t<‖h x‖:=by
    by_contra hle;push_neg at hle
    have h0:‖h7 t x‖=0:=by rw[hb t ht x,max_eq_right (by linarith)]
    exact hx (norm_eq_zero.mp h0)
   have h1:=hC x;rw[pow_one,nIF0] at h1;change ‖x‖*‖h x‖≤C at h1;have h2:‖x‖*t ≤ max C 0:=by nlinarith only [h1,hgt,lML C 0,nN x]
   exact (le_div_iff₀ ht).mpr h2
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (max C 0/t)) hn
 have h4:∀ t > (0:ℝ),Integrable (h3 t) vl:=λ t ht =>
  hh1.sub ((h6 t ht).integrable_of_hasCompactSupport (h5 t ht))
 have hg:∀ t > (0:ℝ),MemLp (h3 t) 2 vl:=λ t ht=>by
  have hsq:Integrable (λ x:R3=>‖h3 t x‖^2) vl:=
   ((h4 t ht).norm.const_mul t).mono' ((h4 t ht).aestronglyMeasurable.norm.pow 2)
    (oF λ x=>by
     rw[rN (sN _),sq,h9 t ht x];exact mR (min_le_right _ _) (le_min (nN _) ht.le))
  refine ⟨(h4 t ht).aestronglyMeasurable,?_⟩;rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have heq:(∫⁻ x:R3,‖h3 t x‖ₑ^(2:ℝ))=∫⁻ x:R3,eR (‖h3 t x‖^2):=
   lC λ x=>by rw[← eRN,eRp (nN _) (by norm_num),rP2]
  rw[heq,← eFi hsq (oF λ _=>sN _)];exact eNt
 have hu:∀ t > (0:ℝ),vl {x:R3 | t<qc S h x} ≤ eR (2*C_W/t)*(∫⁻ x:R3,eR (max (‖h x‖-t) 0)) +eR (8/t^2)*(∫⁻ x:R3,eR ((min ‖h x‖ t)^2)):=λ t ht=>by
  have hn:{x:R3 | t<qc S h x} ⊆
    {x:R3 | t/2<qc S (h7 t) x} ∪ {x:R3 | t/2<qc S (h3 t) x}:=λ x hx=>by
   change t<qc S h x at hx;have p6:(h:R3→ℂ)=λ y=>h7 t y+h3 t y:=by ext y;dsimp only [h3];ring
   have he:qc S h x≤qc S (h7 t) x+qc S (h3 t) x:=by
    conv_lhs=>rw[p6]
    exact zc S ((h6 t ht).integrable_of_hasCompactSupport (h5 t ht)) (h4 t ht) x
   by_cases h1:t/2<qc S (h7 t) x
   ·exact Or.inl h1
   ·refine Or.inr ?_
    change t/2<qc S (h3 t) x;linarith only [hx,he,h1]
  have hv1:vl {x:R3 | t/2<qc S (h7 t) x} ≤ eR (2*C_W/t)*∫⁻ x:R3,eR (max (‖h x‖-t) 0):=by
   refine (zQ hfourierL2 hCH hHorm S (h6 t ht) (h5 t ht) (by positivity:0<t/2)).trans_eq ?_
   have hk:Integrable (λ x:R3=>‖h7 t x‖) vl:=
    ((h6 t ht).integrable_of_hasCompactSupport (h5 t ht)).norm
   rw[show C_W/(t/2)=2*C_W/t by field_simp [ht.ne'],eRm (by positivity),eFi hk (oF λ _=>nN _)]
   congr 1;exact lC λ x=>by rw[hb t ht x]
  have hv2:vl {x:R3 | t/2<qc S (h3 t) x} ≤ eR (8/t^2)*∫⁻ x:R3,eR ((min ‖h x‖ t)^2):=by
   obtain ⟨hsq_int,hsq_L2⟩:=zL hfourierL2 S (h4 t ht) (hg t ht)
   have p1:AEMeasurable (λ x:R3=>eR (qc S (h3 t) x^2)) vl:=
    hsq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
   have p2:=mul_meas_ge_le_lintegral₀ p1 (eR ((t/2)^2))
   have hsub':{x:R3 | t/2<qc S (h3 t) x} ⊆
     {x:R3 | eR ((t/2)^2)≤eR (qc S (h3 t) x^2)}:=
    λ x hx=>eRl (pLP (by positivity) hx.le 2)
   have h1:eR ((t/2)^2)*vl {x:R3 | t/2<qc S (h3 t) x} ≤ eR (∫ x:R3,qc S (h3 t) x^2):=
    (mul_le_mul' le_rfl (measure_mono hsub')).trans
     (p2.trans_eq (eFi hsq_int (oF λ _=>sN _)).symm)
   have hq:eR ((t/2)^2)≠0:=(eRpos.mpr (by positivity)).ne';have ho:Integrable (λ x:R3=>‖h3 t x‖^2) vl:=(hg t ht).norm.integrable_sq
   calc
    vl {x:R3 | t/2<qc S (h3 t) x}
     ≤ eR (∫ x:R3,qc S (h3 t) x^2)/eR ((t/2)^2):=
      (ENNReal.le_div_iff_mul_le (Or.inl hq) (Or.inl eNt)).mpr (by rwa [mul_comm])
    _=eR ((∫ x:R3,qc S (h3 t) x^2)/(t/2)^2):=
      (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _≤eR ((2*∫ x:R3,‖h3 t x‖^2)/(t/2)^2):=
      eRl (dLD hsq_L2 (by positivity))
    _=eR (8/t^2*∫ x:R3,‖h3 t x‖^2):=by congr 1;field_simp [ht.ne'];ring
    _=eR (8/t^2)*∫⁻ x:R3,eR ((min ‖h x‖ t)^2):=by
      rw[eRm (by positivity),
       eFi ho (oF λ _=>sN _)]
      congr 1;exact lC λ x=>by rw[h9 t ht x]
  exact ((measure_mono hn).trans (measure_union_le _ _)).trans (add_le_add hv1 hv2)
 have hw:∀ a:ℝ,0≤a → ∫⁻ t in Ioi (0:ℝ),eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (a-t) 0) ≤ eR (12*C_W*a^(6/5:ℝ)):=λ a ha=>by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  ·have hz:∀ t∈Ioi (0:ℝ),eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (0-t) 0)=0:=λ t ht=>by
    rw[max_eq_right (by linarith [mem_Ioi.mp ht]),mul_zero,eRz]
   rw[setLIntegral_congr_fun mIoi hz,lintegral_zero];exact bot_le
  ·have hpt:∀ t∈Ioi (0:ℝ),eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (a-t) 0) ≤
     (Ioo (0:ℝ) a).indicator (λ t=>eR ((12/5:ℝ)*C_W*a*t^(-4/5:ℝ))) t:=λ t ht=>by
    by_cases hlt:t<a
    ·have p5:t∈Ioo (0:ℝ) a:=⟨ht,hlt⟩
     rw[iM p5];refine eRl ?_;have h1:max (a-t) 0≤a:=max_le (by linarith [mem_Ioi.mp ht]) ha_pos.le
     have h2:0≤(12/5:ℝ)*C_W*t^(-4/5:ℝ):=
      mN (by positivity) (rNN (mem_Ioi.mp ht).le _)
     nlinarith only [h1,h2]
    ·push_neg at hlt
     rw[max_eq_right (by linarith),mul_zero,eRz];exact bot_le
   calc
    ∫⁻ t in Ioi (0:ℝ),eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (a-t) 0)
     ≤ ∫⁻ t in Ioi (0:ℝ),(Ioo (0:ℝ) a).indicator (λ t=>eR ((12/5:ℝ)*C_W*a*t^(-4/5:ℝ))) t:=
      sLM mIoi hpt
    _=∫⁻ t in Ioo (0:ℝ) a,eR ((12/5:ℝ)*C_W*a*t^(-4/5:ℝ)):=by
      rw[lInd mIoo,Measure.restrict_restrict mIoo,
       Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    _=eR (∫ t in Ioo (0:ℝ) a,(12/5:ℝ)*C_W*a*t^(-4/5:ℝ)):=by
      have hj:IgO (λ t:ℝ=>(12/5:ℝ)*C_W*a*t^(-4/5:ℝ)) (Ioo 0 a) vl:=
       ((intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ) < -4/5)).1.mono_set
        Set.Ioo_subset_Ioc_self).const_mul _
      exact (eFi hj
       (aRoM mIoo λ t ht =>
        mN (by positivity) (rNN ht.1.le _))).symm
    _=eR (12*C_W*a^(6/5:ℝ)):=by
      congr 1
      rw[← integral_Ioc_eq_integral_Ioo,← iIOL ha_pos.le,
       intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:ℝ) < -4/5)),
       show (-4/5:ℝ)+1=1/5 by norm_num,rZR (by norm_num:(1/5:ℝ)≠0),sub_zero]
      have hp:a*a^(1/5:ℝ)=a^(6/5:ℝ):=by rw[show (6/5:ℝ)=1+1/5 by norm_num,Real.rpow_add ha_pos,Real.rpow_one]
      calc
       (12/5:ℝ)*C_W*a*(a^(1/5:ℝ)/(1/5:ℝ))
        = 12*C_W*(a*a^(1/5:ℝ)):=by ring
       _=12*C_W*a^(6/5:ℝ):=by rw[hp]
 have hv:∀ a:ℝ,0≤a → ∫⁻ t in Ioi (0:ℝ),eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min a t)^2) ≤ eR (20*a^(6/5:ℝ)):=λ a ha=>by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  ·have hz:∀ t∈Ioi (0:ℝ),eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min (0:ℝ) t)^2)=0:=λ t ht=>by
    rw[min_eq_left (mem_Ioi.mp ht).le,zero_pow (by norm_num),mul_zero,eRz]
   rw[setLIntegral_congr_fun mIoi hz,lintegral_zero];exact bot_le
  ·have hl:Ioi (0:ℝ)=Ioo (0:ℝ) a ∪ Ici a:=by
    ext t;simp only[mem_Ioi,mem_union,mem_Ioo,Set.mem_Ici];constructor
    ·intro ht;rcases lt_or_ge t a with h | h;exact Or.inl ⟨ht,h⟩;exact Or.inr h
    ·rintro (⟨ht,_⟩ | h);exact ht;exact lt_of_lt_of_le ha_pos h
   rw[hl,lintegral_union measurableSet_Ici (disjoint_left.mpr λ _ h1 h2=>not_le_of_gt h1.2 h2)]
   have hs:∫⁻ t in Ioo (0:ℝ) a,eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min a t)^2) = eR (8*a^(6/5:ℝ)):=by
    have hf:∀ t∈Ioo (0:ℝ) a,(48/5:ℝ)*t^(-9/5:ℝ)*(min a t)^2 = (48/5:ℝ)*t^(1/5:ℝ):=λ t ht=>by
     rw[min_eq_right ht.2.le,← rP2 t,mul_assoc,← Real.rpow_add ht.1];congr 2;norm_num
    rw[setLIntegral_congr_fun mIoo λ t ht=>by rw[hf t ht]]
    have hj:IgO (λ t:ℝ=>(48/5:ℝ)*t^(1/5:ℝ)) (Ioo 0 a) vl:=
     ((intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)<1/5)).1.mono_set
      Set.Ioo_subset_Ioc_self).const_mul _
    rw[← eFi hj
     (aRoM mIoo λ t ht =>
      mN (by norm_num) (rNN ht.1.le _))]
    congr 1
    rw[← integral_Ioc_eq_integral_Ioo,← iIOL ha_pos.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:ℝ)<1/5)),
     show (1/5:ℝ)+1=6/5 by norm_num,rZR (by norm_num:(6/5:ℝ)≠0),sub_zero]
    ring
   have hr:∫⁻ t in Ici a,eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min a t)^2) = eR (12*a^(6/5:ℝ)):=by
    have hf:∀ t∈Ici a,(48/5:ℝ)*t^(-9/5:ℝ)*(min a t)^2 = (48/5:ℝ)*a^2*t^(-9/5:ℝ):=λ t ht=>by
     rw[min_eq_left ht];ring
    rw[setLIntegral_congr_fun measurableSet_Ici λ t ht=>by rw[hf t ht],Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hj:IgO (λ t:ℝ=>(48/5:ℝ)*a^2*t^(-9/5:ℝ)) (Ioi a) vl:=
     (integrableOn_Ioi_rpow_of_lt (by norm_num:(-9/5:ℝ) < -1) ha_pos).const_mul _
    rw[← eFi hj
     (aRoM mIoi λ t ht =>
      mN (by positivity) (rNN (lt_trans ha_pos ht).le _))]
    congr 1
    rw[iCM,integral_Ioi_rpow_of_lt (by norm_num:(-9/5:ℝ) < -1) ha_pos,
     show (-9/5:ℝ)+1=-4/5 by norm_num]
    have hp:a^2*a^(-4/5:ℝ)=a^(6/5:ℝ):=by rw[← rP2 a,← Real.rpow_add ha_pos];congr 1;norm_num
    calc
     (48/5:ℝ)*a^2*(-a^(-4/5:ℝ)/(-4/5:ℝ))
      = 12*(a^2*a^(-4/5:ℝ)):=by ring
     _=12*a^(6/5:ℝ):=by rw[hp]
   rw[hs,hr,← eRa (by positivity) (by positivity)];refine eRl ?_;linarith
 have hi:ASM (qc S h) vl:=qT S hh1;have hd:∀ x:R3,0≤qc S h x:=λ _=>rSqN _
 have h8:∫⁻ x:R3,eR (qc S h x^(6/5:ℝ)) ≤ eR ((12*C_W+20)*∫ x:R3,‖h x‖^(6/5:ℝ)):=by
  rw[zv hd hi.aemeasurable]
  have p0:∀ t∈Ioi (0:ℝ),eR ((6/5:ℝ)*t^(1/5:ℝ))*vl {x:R3 | t<qc S h x} ≤ (∫⁻ x:R3,eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0)) +(∫⁻ x:R3,eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2)):=λ t ht=>by
   have hc:0<t:=ht;refine (mul_le_mul' le_rfl (hu t hc)).trans_eq ?_;rw[mul_add,← mul_assoc,← mul_assoc,← eRm (by positivity),← eRm (by positivity),← lCM _ _ eNt,← lCM _ _ eNt];congr 1
   ·refine lC λ x=>?_
    rw[← eRm (by positivity)];congr 1;have htr:t^(1/5:ℝ)/t=t^(-4/5:ℝ):=by rw[show (-4/5:ℝ)=1/5-1 by norm_num,Real.rpow_sub hc,Real.rpow_one]
    calc
     (6/5:ℝ)*t^(1/5:ℝ)*(2*C_W/t)*max (‖h x‖-t) 0
      = (12/5:ℝ)*C_W*(t^(1/5:ℝ)/t)*max (‖h x‖-t) 0:=by ring
     _=(12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0:=by rw[htr]
   ·refine lC λ x=>?_
    rw[← eRm (by positivity)];congr 1;have htr:t^(1/5:ℝ)/t^2=t^(-9/5:ℝ):=by rw[← rP2 t,← Real.rpow_sub hc];congr 1;norm_num
    calc
     (6/5:ℝ)*t^(1/5:ℝ)*(8/t^2)*(min ‖h x‖ t)^2
      = (48/5:ℝ)*(t^(1/5:ℝ)/t^2)*(min ‖h x‖ t)^2:=by ring
     _=(48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2:=by rw[htr]
  have hm1:AEMeasurable (uncurry λ t:ℝ=>λ x:R3 =>
    eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0))
    ((vl.restrict (Ioi (0:ℝ))).prod vl):=by
   have hm:Msb (λ p:ℝ × R3=>(12/5:ℝ)*C_W*p.1^(-4/5:ℝ)*max (‖h p.2‖-p.1) 0):=
    (mC.mul (mFst.pow_const _)).mul
     (((h.continuous.norm.measurable.comp mSnd).sub mFst).max mC)
   exact hm.ennreal_ofReal.aemeasurable
  have hm2:AEMeasurable (uncurry λ t:ℝ=>λ x:R3 =>
    eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2))
    ((vl.restrict (Ioi (0:ℝ))).prod vl):=by
   have hm:Msb (λ p:ℝ × R3=>(48/5:ℝ)*p.1^(-9/5:ℝ)*(min ‖h p.2‖ p.1)^2):=
    (mC.mul (mFst.pow_const _)).mul
     (((h.continuous.norm.measurable.comp mSnd).min mFst).pow_const 2)
   exact hm.ennreal_ofReal.aemeasurable
  calc
   ∫⁻ t in Ioi (0:ℝ),eR ((6/5:ℝ)*t^(1/5:ℝ))*vl {x:R3 | t<qc S h x}
    ≤ ∫⁻ t in Ioi (0:ℝ),
      ((∫⁻ x:R3,eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0)) +
      (∫⁻ x:R3,eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2))):=
     sLM mIoi p0
   _=(∫⁻ t in Ioi (0:ℝ),∫⁻ x:R3,eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0)) +
     (∫⁻ t in Ioi (0:ℝ),∫⁻ x:R3,eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2)):=
     lintegral_add_left' (AEMeasurable.lintegral_prod_right' hm1) _
   _=(∫⁻ x:R3,∫⁻ t in Ioi (0:ℝ),eR ((12/5:ℝ)*C_W*t^(-4/5:ℝ)*max (‖h x‖-t) 0)) +
     (∫⁻ x:R3,∫⁻ t in Ioi (0:ℝ),eR ((48/5:ℝ)*t^(-9/5:ℝ)*(min ‖h x‖ t)^2)):=by
     rw[lSwp hm1,lSwp hm2]
   _≤(∫⁻ x:R3,eR (12*C_W*‖h x‖^(6/5:ℝ))) +
     (∫⁻ x:R3,eR (20*‖h x‖^(6/5:ℝ))):=
     add_le_add (lM λ x=>hw ‖h x‖ (nN _))
      (lM λ x=>hv ‖h x‖ (nN _))
   _=eR (∫ x:R3,12*C_W*‖h x‖^(6/5:ℝ)) +
     eR (∫ x:R3,20*‖h x‖^(6/5:ℝ)):=by
     rw[eFi (p3.const_mul _) (oF λ _=>by positivity),
      eFi (p3.const_mul _) (oF λ _=>by positivity)]
   _=eR ((12*C_W+20)*∫ x:R3,‖h x‖^(6/5:ℝ)):=by
     rw[iCM,iCM,← eRa (by positivity) (by positivity)]
     congr 1;ring
 have hh:Integrable (λ x:R3=>qc S h x^(6/5:ℝ)) vl:=by
  refine ⟨(hi.aemeasurable.pow_const _).aestronglyMeasurable,?_⟩;rw[hasFiniteIntegral_iff_enorm]
  have heq:(∫⁻ x:R3,‖qc S h x^(6/5:ℝ)‖ₑ)=∫⁻ x:R3,eR (qc S h x^(6/5:ℝ)):=
   lC λ x=>by
    rw[← eRN,rN (rNN (hd x) _)]
  rw[heq];exact h8.trans_lt ENNReal.ofReal_lt_top
 rw[← eFi hh (oF λ x=>rNN (hd x) _)] at h8
 exact (ENNReal.ofReal_le_ofReal_iff (by
  exact mN (by positivity) (iN λ _=>by positivity))).mp h8
lemma vF
  (hfourierL2:∀ {f:R3→ℂ},Integrable f vl→(hf2:MemLp f 2 vl) → ((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f):
  ∃ C_LP > (0:ℝ),∀ (S:Finset ℤ) (h:SW R3 ℂ),(∑ k∈S,(∫ x:R3,‖q8 k h x‖^(6/5:ℝ))^(5/3:ℝ))^(1/2:ℝ) ≤
    C_LP*(∫ x:R3,‖h x‖^(6/5:ℝ))^(5/6:ℝ):=by
 obtain ⟨C_H,hCH,hHorm⟩:=zW;set M:ℝ:=12*(128+4*C_H)+20;refine ⟨M^(5/6:ℝ),by positivity,λ S h=>?_⟩
 have hc:∀ k∈S,Integrable (λ x:R3=>‖q8 k h x‖^(6/5:ℝ)) vl:=λ k _=>by
  have hP1:=(zt (k:=k) h.integrable).1;obtain ⟨CK,_,hCK⟩:=w9 k
  have hbd:∀ x:R3,‖q8 k h x‖≤CK*∫ y:R3,‖h y‖:=λ x=>by
   calc
    ‖∫ y:R3,qV k (x-y)*h y‖
     ≤ ∫ y:R3,‖qV k (x-y)*h y‖:=nIL _
    _≤∫ y:R3,CK*‖h y‖:=iMN (oF λ _=>nN _)
      (h.integrable.norm.const_mul CK) (oF λ y=>by
       dsimp only;rw[nM];exact mR (hCK _) (nN _))
    _=CK*∫ y:R3,‖h y‖:=iCM _ _
  set B:ℝ:=max (CK*∫ y:R3,‖h y‖) 0;refine (hP1.norm.const_mul (B^(1/5:ℝ))).mono' ((hP1.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable) (oF λ x=>?_);rw[rN (by positivity)]
  have h6:‖q8 k h x‖^(6/5:ℝ)=‖q8 k h x‖^(1/5:ℝ)*‖q8 k h x‖:=by
   rcases eq_or_lt_of_le (nN (q8 k h x)) with h0 | hpos
   ·rw[← h0,rZR (by norm_num),mul_zero]
   ·rw[show (6/5:ℝ)=1/5+1 by norm_num,Real.rpow_add hpos,Real.rpow_one]
  rw[h6];exact mR (rLP (nN _) ((hbd x).trans (lML _ _)) (by norm_num)) (nN _)
 have h2:∀ x:R3,(∑ k∈S,‖q8 k h x‖^2)^(3/5:ℝ)=qc S h x^(6/5:ℝ):=λ x=>by
  dsimp only [qc];rw[Real.sqrt_eq_rpow,← rRM (fSN λ _ _=>sN _)];congr 1;norm_num
 have h3:Integrable (λ x:R3=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:ℝ)) vl:=by
  have h1:Integrable (λ x:R3=>∑ k∈S,‖q8 k h x‖^(6/5:ℝ)) vl:=
   iFS S hc
  have h5:ASM (λ x:R3=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:ℝ)) vl:=by
   have hb:(λ x:R3=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:ℝ))=λ x=>qc S h x^(6/5:ℝ):=
    funext h2
   rw[hb];exact ((qT S h.integrable).aemeasurable.pow_const _).aestronglyMeasurable
  refine h1.mono' h5 (oF λ x=>?_);rw[rN (rNN (fSN λ _ _=>sN _) _)]
  have hd:∀ (T:Finset ℤ) (a:ℤ→ℝ),(∀ k∈T,0≤a k) → (∑ k∈T,a k)^(3/5:ℝ)≤∑ k∈T,a k^(3/5:ℝ):=by
   intro T a ha
   induction T using Finset.cons_induction with
   | empty=>simp[rZR (by norm_num:(3/5:ℝ)≠0)]
   | cons j T hj ih =>
    rw[Finset.sum_cons,Finset.sum_cons];have ha1:0≤a j:=ha j (Finset.mem_cons_self _ _);have ha2:0≤∑ k∈T,a k:=fSN λ k hk=>ha k (Finset.mem_cons_of_mem hk)
    have h7:(a j+∑ k∈T,a k)^(3/5:ℝ)≤a j^(3/5:ℝ)+(∑ k∈T,a k)^(3/5:ℝ):=
     Real.rpow_add_le_add_rpow ha1 ha2 (by norm_num) (by norm_num)
    exact h7.trans (add_le_add le_rfl (ih λ k hk=>ha k (Finset.mem_cons_of_mem hk)))
  refine (hd S (λ k=>‖q8 k h x‖^2) (λ _ _=>sN _)).trans_eq ?_;refine fSC rfl λ k _=>?_;rw[← rP2,← rRM (nN _)];congr 1;norm_num
 have h8:=vd S (f:=λ k x=>q8 k h x) hc h3;have h9:=zl hfourierL2 hCH hHorm S h
 have hf:∑ k∈S,(∫ x:R3,‖q8 k h x‖^(6/5:ℝ))^(5/3:ℝ) ≤ (M*∫ x:R3,‖h x‖^(6/5:ℝ))^(5/3:ℝ):=by
  calc
   _≤(∫ x:R3,(∑ k∈S,‖q8 k h x‖^2)^(3/5:ℝ))^(5/3:ℝ):=h8
   _=(∫ x:R3,qc S h x^(6/5:ℝ))^(5/3:ℝ):=by simp_rw [h2]
   _≤(M*∫ x:R3,‖h x‖^(6/5:ℝ))^(5/3:ℝ):=
     rLP (iN λ _=>rNN (rSqN _) _) h9 (by norm_num)
 have he:=rLP (fSN λ _ _=>rNN (iN λ _=>by positivity) _)
  hf (by norm_num:(0:ℝ)≤1/2)
 have h4:0≤∫ x:R3,‖h x‖^(6/5:ℝ):=iN λ _=>by positivity
 refine he.trans_eq ?_;rw[← rRM (by positivity),show (5/3:ℝ)*(1/2:ℝ)=5/6 by norm_num,Real.mul_rpow (by positivity) h4]
end
end OMA.LPSquare65

namespace OMA.KV_LTS_H1
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open OMA.EndpointStrichartz OMA.LPSquare65
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
private abbrev R3:=EuclideanSpace ℝ (Fin 3)
private abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
private def e3 (j:Fin 3):R3:=EuclideanSpace.single j (1:ℝ)
private lemma ψBump_eq_diff (k:ℤ) (ξ:R3):
  ψBump (((2:ℝ)^k)⁻¹ • ξ) =
   φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):=by
 dsimp only [ψBump];congr 2;rw[smul_smul,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,inv_div,div_eq_mul_inv]
private def vN (j:Fin 3) (ξ:R3):ℂ:=
 ((2*π*ξ j:ℝ):ℂ)*cI*(ψBump ξ:ℂ)
private def mD (k:ℤ) (j:Fin 3) (ξ:R3):ℂ:=
 ((2*π*ξ j:ℝ):ℂ)*cI*(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)
private lemma vo (k:ℤ) (j:Fin 3) (ξ:R3):
  mD k j ξ=((2:ℝ)^k:ℂ)*vN j (((2:ℝ)^k)⁻¹ • ξ):=by
 dsimp only [mD,vN];have h0:(((2:ℝ)^k)⁻¹ • ξ) j=((2:ℝ)^k)⁻¹*ξ j:=rfl;rw[h0];push_cast;have h1:((2:ℂ)^k)≠0:=zpow_ne_zero k (by norm_num:(2:ℂ)≠0);field_simp [h1]
private lemma wd (k:ℤ) (j:Fin 3):Continuous (mD k j):=by
 unfold mD
 refine (Continuous.mul (cOR.comp (cC.mul (EuclideanSpace.proj j).continuous))
  cC).mul (cOR.comp (wuψBump.continuous.comp (continuous_const_smul _)))
private lemma wK (k:ℤ) (j:Fin 3) (ξ:R3):
  ‖mD k j ξ‖≤4*π*(2:ℝ)^k:=by
 have h2k:(0:ℝ)<(2:ℝ)^k:=by positivity
 by_cases hle:‖((2:ℝ)^k)⁻¹ • ξ‖≤2
 ·have hξ:|ξ j|≤2*(2:ℝ)^k:=by
   have h1:|ξ j|≤‖ξ‖:=by simpa only [rNA] using pNL ξ j
   have h2:‖ξ‖≤2*(2:ℝ)^k:=by
    rw[norm_smul,rN (inv_nonneg.mpr h2k.le),inv_mul_eq_div,div_le_iff₀ h2k] at hle;exact hle
   exact h1.trans h2
  dsimp only [mD];rw[nM,nM,Complex.norm_I,mul_one,cNR,cNR,rNA,rN (ψBump_nonneg _),abs_mul,aOP (by positivity:(0:ℝ)<2*π)]
  calc
   (2*π*|ξ j|)*ψBump (((2:ℝ)^k)⁻¹ • ξ)
    ≤ (2*π*(2*(2:ℝ)^k))*1:=
     mul_le_mul (mL hξ (by positivity)) (ψBump_le_one _) (ψBump_nonneg _) (by positivity)
   _=4*π*(2:ℝ)^k:=by ring
 ·push_neg at hle
  have h0:ψBump (((2:ℝ)^k)⁻¹ • ξ)=0:=ψBump_eq_zero_of_ge hle.le;dsimp only [mD];rw[h0,cO0,mul_zero,nZ];positivity
private lemma vI (j:Fin 3):ContDiff ℝ ∞ (vN j):=by
 unfold vN;have h0:ContDiff ℝ ∞ (λ ξ:R3=>ξ j):=(EuclideanSpace.proj j:R3 →L[ℝ] ℝ).contDiff
 have h1:ContDiff ℝ ∞ (λ ξ:R3=>((2*π*ξ j:ℝ):ℂ)*cI):=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h0)).mul contDiff_const
 exact h1.mul (Complex.ofRealCLM.contDiff.comp wuψBump)
private lemma zH (j:Fin 3):HCS (vN j):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) 2) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push_neg at hgt
 exact hξ (by dsimp only [vN];rw[ψBump_eq_zero_of_ge hgt.le,cO0,mul_zero])
private def vQ (j:Fin 3):SW R3 ℂ:=
 (zH j).toSchwartzMap (vI j)
private def wH (j:Fin 3):SW R3 ℂ:=fourierInv (vQ j)
private def wW (k:ℤ) (j:Fin 3) (x:R3):ℂ:=
 (((2:ℝ)^k)^4:ℝ)*(wH j:R3→ℂ) (((2:ℝ)^k) • x)
private lemma wi (k:ℤ) (j:Fin 3):Continuous (wW k j):=
 cC.mul ((wH j).continuous.comp (continuous_const_smul _))
private lemma vt (k:ℤ) (j:Fin 3):Integrable (wW k j) vl:=by
 have h2k:(2:ℝ)^k≠0:=by positivity
 exact ((wH j).integrable.comp_smul h2k).const_mul _
private lemma v8 (k:ℤ) (j:Fin 3) (x:R3):
  wW k j x=𝓕⁻ (mD k j) x:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 have h0:(wH j:R3→ℂ) (M • x)=𝓕⁻ (vN j) (M • x):=by
  dsimp only [wH];rw[congrFun (SchwartzMap.fourierInv_coe (vQ j)) (M • x)];rfl
 rw[wW,h0,fIv,fIv];have h4:=Measure.integral_comp_smul vl (λ η:R3=>fC ⟪η,M • x⟫_ℝ • vN j η) M⁻¹;have h3:|((M⁻¹)^Module.finrank ℝ R3)⁻¹|=M^3:=by rw[finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3)]
 have h2:(∫ η:R3,fC ⟪η,M • x⟫_ℝ • vN j η) = (M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • vN j (M⁻¹ • ξ):=by
  have h1:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ (by positivity)
  calc
   ∫ η:R3,fC ⟪η,M • x⟫_ℝ • vN j η
    = (M^3)⁻¹ • (M^3 • ∫ η:R3,fC ⟪η,M • x⟫_ℝ • vN j η):=by rw[smul_smul,h1,one_smul]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪M⁻¹ • ξ,M • x⟫_ℝ • vN j (M⁻¹ • ξ):=by rw[← h3,← h4]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • vN j (M⁻¹ • ξ):=by
     congr 1;refine iCA (oF λ ξ=>?_)
     have hi:⟪M⁻¹ • ξ,M • x⟫_ℝ=⟪ξ,x⟫_ℝ:=by rw[real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
     dsimp only;rw[hi]
 rw[h2,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul];have hM4:M^4*(M^3)⁻¹=M:=by field_simp [hM.ne']
 rw[hM4,← iCM];refine iCA (oF λ ξ=>?_);dsimp only;rw[vo k j ξ];simp only[cSmd];dsimp only [M];push_cast;ring
private lemma v7 (k:ℤ) (j:Fin 3):
  ∃ C > (0:ℝ),∀ z:R3,‖wW k j z‖≤C:=by
 obtain ⟨C0,hC0⟩:=(wH j).decay' 0 0;refine ⟨((2:ℝ)^k)^4*(max C0 0+1),by positivity,λ z=>?_⟩;dsimp only [wW];rw[nM,cNR,rN (by positivity)];have h1:=hC0 (((2:ℝ)^k) • z);rw[pow_zero,one_mul,nIF0] at h1;exact mL (h1.trans (by linarith [lML C0 0])) (by positivity)
private lemma v9 (k:ℤ) (j:Fin 3):
  Integrable (λ x:R3=>‖wW k j x‖^2) vl:=by
 obtain ⟨C,hC,hbd⟩:=v7 k j
 exact ((vt k j).norm.const_mul C).mono' ((wi k j).norm.pow 2).aestronglyMeasurable (oF λ x=>by
   rw[rN (sN _),sq];exact mR (hbd x) (nN _))
private lemma wg (f:SW R3 ℂ):
  Integrable (λ x:R3=>‖(f:R3→ℂ) x‖^(6/5:ℝ)) vl:=by
 have h0:Integrable (λ x:R3=>‖(f:R3→ℂ) x‖+‖(f:R3→ℂ) x‖^2) vl:=
  f.integrable.norm.add (f.memLp 2 vl).norm.integrable_sq
 refine h0.mono' (f.continuous.norm.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable (oF λ x=>?_);rw[rN (rNN (nN _) _)];set r:ℝ:=‖(f:R3→ℂ) x‖;have hr:0≤r:=nN _;rcases le_total r 1 with hle | hge
 ·have h1:r^(6/5:ℝ)≤r:=by
   rcases eq_or_lt_of_le hr with hr0 | hpos
   ·rw[← hr0,rZR (by norm_num)]
   ·exact (Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num)).trans_eq (Real.rpow_one r)
  linarith only [h1,sN r]
 ·have h1:r^(6/5:ℝ)≤r^2:=
   (Real.rpow_le_rpow_of_exponent_le hge (by norm_num:(6/5:ℝ)≤2)).trans_eq
    (by rw[show (2:ℝ)=(2:ℕ) by norm_num,rRN])
  linarith only [h1,hr]
private lemma zA (k:ℤ) (j:Fin 3):
  Integrable (λ x:R3=>‖wW k j x‖^(6/5:ℝ)) vl ∧
  (∫ x:R3,‖wW k j x‖^(6/5:ℝ))^(5/3:ℝ) =
   ((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ):=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 have h0:(λ x:R3=>‖wW k j x‖^(6/5:ℝ)) = λ x=>(M^4)^(6/5:ℝ)*‖(wH j:R3→ℂ) (M • x)‖^(6/5:ℝ):=by
  ext x;dsimp only [wW];rw[nM,cNR,rN (by positivity),Real.mul_rpow (by positivity) (nN _)]
 have h1:Integrable (λ z:R3=>‖(wH j:R3→ℂ) z‖^(6/5:ℝ)) vl:=
  wg (wH j)
 refine ⟨by rw[h0];exact (h1.comp_smul hM.ne').const_mul _,?_⟩;rw[h0,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(wH j:R3→ℂ) z‖^(6/5:ℝ)) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,← mul_assoc]
 have h2:(M^4)^(6/5:ℝ)*(M^3)⁻¹=M^(9/5:ℝ):=by
  rw[← rRN M 4,← rRM hM.le,← rRN M 3,← Real.rpow_neg hM.le,← Real.rpow_add hM];congr 1;norm_num
 rw[h2,Real.mul_rpow (by positivity) (iN λ _=>by positivity),← rRM hM.le,show (9/5:ℝ)*(5/3:ℝ)=(3:ℕ) by norm_num,rRN]
private def zy (k:ℤ) (j:Fin 3):L2R3 →L[ℂ] L2R3:=
 qR (mD k j) (wd k j).aestronglyMeasurable (wK k j)
private def wV (k:ℤ) (ξ:R3):ℂ:=(φBump (((2:ℝ)^(k+1))⁻¹ • ξ):ℂ)
private lemma wb (k:ℤ):Continuous (wV k):=
 cOR.comp (wuφBump.continuous.comp (continuous_const_smul _))
private lemma va (k:ℤ) (ξ:R3):‖wV k ξ‖≤1:=by dsimp only [wV];rw[cNR,rN (φBump_nonneg _)];exact φBump_le_one _
private lemma vJ (k:ℤ) (j:Fin 3) (ξ:R3):wV k ξ*mD k j ξ=mD k j ξ:=by
 have h2k:(0:ℝ)<(2:ℝ)^k:=by positivity
 by_cases hle:‖((2:ℝ)^k)⁻¹ • ξ‖≤2
 ·have h1:‖((2:ℝ)^(k+1))⁻¹ • ξ‖≤1:=by
   have hsc:((2:ℝ)^(k+1))⁻¹ • ξ=(1/2:ℝ) • (((2:ℝ)^k)⁻¹ • ξ):=by rw[smul_smul,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,mul_inv];congr 1;ring
   rw[hsc,norm_smul,rN (by norm_num:(0:ℝ)≤1/2)];linarith
  dsimp only [wV];rw[φBump_eq_one h1,Complex.ofReal_one,one_mul]
 ·push_neg at hle
  dsimp only [mD];rw[ψBump_eq_zero_of_ge hle.le,cO0,mul_zero,mul_zero]
private def wX (k:ℤ):L2R3 →L[ℂ] L2R3:=
 qR (wV k) (wb k).aestronglyMeasurable (va k)
private lemma qW (k:ℤ) (j:Fin 3) (w:L2R3):
  wX k (zy k j w)=zy k j w:=by
 dsimp only [wX,zy];rw[qU,qU,LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wB (wV k) _ _ _,wB (mD k j) _ _ _] with ξ h1 h2;rw[h1,h2,← mul_assoc,vJ]
private def qu (k:ℤ) (x:R3) (ξ:R3):ℂ:=
 fC (-⟪x,ξ⟫_ℝ) • wV k ξ
private lemma zp (k:ℤ):MemLp (wV k) 2 vl:=by
 have hcs:HCS (wV k):=by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*(2:ℝ)^(k+1))) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
  by_contra hgt;push_neg at hgt
  have h2:(0:ℝ)<(2:ℝ)^(k+1):=by positivity
  have hge:2≤‖((2:ℝ)^(k+1))⁻¹ • ξ‖:=by rw[norm_smul,rN (inv_nonneg.mpr h2.le),inv_mul_eq_div,le_div_iff₀ h2];linarith
  exact hξ (by dsimp only [wV];rw[φBump_eq_zero hge,cO0])
 exact (wb k).memLp_of_hasCompactSupport hcs
private lemma qj (k:ℤ) (x:R3):MemLp (qu k x) 2 vl:=by
 refine (zp k).mono ((cfC.comp (cC.inner cId).neg).aestronglyMeasurable.smul (wb k).aestronglyMeasurable) (oF λ ξ=>?_);dsimp only [qu];rw[cSmd,nM,qb,one_mul]
private def qX (k:ℤ) (x:R3):L2R3:=
 (FT).symm ((qj k x).toLp (qu k x))
private lemma qN (k:ℤ):Continuous (qX k):=by
 rw[continuous_iff_continuousAt];intro x₀;rw[Metric.continuousAt_iff'];intro ε hε
 have h8:Integrable (λ ξ:R3=>4*‖wV k ξ‖^2) vl:=
  (zp k).norm.integrable_sq.const_mul 4
 have h7:Tendsto (λ x:R3=>∫ ξ:R3,‖qu k x ξ - qu k x₀ ξ‖^2) (𝓝 x₀) (𝓝 0):=by
  rw[show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (λ ξ=>4*‖wV k ξ‖^2) (oF λ x=>by
    have hc:Continuous (λ ξ=>qu k x ξ - qu k x₀ ξ):=
     ((cfC.comp (cC.inner cId).neg).smul (wb k)).sub
      ((cfC.comp (cC.inner cId).neg).smul (wb k))
    exact (hc.norm.pow 2).aestronglyMeasurable)
   (oF λ x=>oF λ ξ=>by
    rw[rN (sN _)]
    have h5:‖qu k x ξ - qu k x₀ ξ‖≤2*‖wV k ξ‖:=by
     calc
      ‖qu k x ξ - qu k x₀ ξ‖≤‖qu k x ξ‖+‖qu k x₀ ξ‖:=nS _ _
      _=‖wV k ξ‖+‖wV k ξ‖:=by simp only[qu,cSmd,nM,qb,one_mul]
      _=2*‖wV k ξ‖:=by ring
    calc
     ‖qu k x ξ - qu k x₀ ξ‖^2≤(2*‖wV k ξ‖)^2:=pLP (nN _) h5 2
     _=4*‖wV k ξ‖^2:=by ring)
   h8 (oF λ ξ=>by
    have hc:Continuous (λ x:R3=>‖qu k x ξ - qu k x₀ ξ‖^2):=
     (((cfC.comp (cId.inner cC).neg).smul cC).sub cC).norm.pow 2
    simpa only [sub_self,nZ,zero_pow (by norm_num:2≠0)] using (hc.continuousAt (x:=x₀)).tendsto)
 have hev:=(Metric.tendsto_nhds.mp h7) (ε^2) (by positivity);filter_upwards [hev] with x hx;rw[Real.dist_eq,sub_zero,abs_of_nonneg (iN λ _=>sN _)] at hx
 have h0:dist (qX k x) (qX k x₀)^2=∫ ξ:R3,‖qu k x ξ - qu k x₀ ξ‖^2:=by
  rw[dist_eq_norm];dsimp only [qX];rw[← map_sub,(FT).symm.norm_map]
  have h6:(qj k x).toLp (qu k x)-(qj k x₀).toLp (qu k x₀) =
    q6 (qu k x-qu k x₀):=by
   apply Lp.ext
   filter_upwards [Lp.coeFn_sub ((qj k x).toLp (qu k x)) ((qj k x₀).toLp (qu k x₀)),(qj k x).coeFn_toLp,(qj k x₀).coeFn_toLp,qm ((qj k x).sub (qj k x₀))]
    with ξ h1 h2 h3 h4
   rw[h1,Pi.sub_apply,h2,h3,h4,Pi.sub_apply]
  rw[h6,w6 ((qj k x).sub (qj k x₀))];rfl
 have hlt:dist (qX k x) (qX k x₀)^2<ε^2:=h0.trans_lt hx;nlinarith only [hlt,dist_nonneg (x:=qX k x) (y:=qX k x₀),hε]
private lemma qA (k:ℤ) (f:L2R3):
  ((wX k f:L2R3):R3→ℂ) =ᵐ[vl] λ x=>⟪qX k x,f⟫_ℂ:=by
 set Ff:L2R3:=FT f
 have h2:Integrable (λ ξ:R3=>wV k ξ*(Ff:R3→ℂ) ξ) vl:=by
  have h1:=L2.integrable_inner (𝕜:=ℂ) ((zp k).toLp (wV k)) Ff;refine h1.norm.mono' ((wb k).aestronglyMeasurable.mul (lpM Ff).aestronglyMeasurable) ?_;filter_upwards [(zp k).coeFn_toLp] with ξ hξ;rw[hξ,RCLike.inner_apply',nM,nM,RCLike.norm_conj,mul_comm]
 have h0:MemLp (λ ξ:R3=>wV k ξ*(Ff:R3→ℂ) ξ) 2 vl:=
  qJ (wV k) (wb k).aestronglyMeasurable (va k) Ff
 have h6:wX k f=(FT).symm (h0.toLp (λ ξ=>wV k ξ*(Ff:R3→ℂ) ξ)):=rfl;rw[h6];refine (qt h2 h0).mono λ x hx=>?_;dsimp only;rw[hx,fIv]
 have h5:⟪qX k x,f⟫_ℂ=⟪(qj k x).toLp (qu k x),Ff⟫_ℂ:=by
  dsimp only [qX,Ff];rw[← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
 rw[h5,L2.inner_def];refine iCA ?_;filter_upwards [(qj k x).coeFn_toLp] with ξ hξ;rw[hξ,RCLike.inner_apply',qu];have h3:sR (wV k ξ)=wV k ξ:=cCjR _
 have h4:sR (fC (-⟪x,ξ⟫_ℝ):ℂ)=(fC ⟪ξ,x⟫_ℝ:ℂ):=by
  rw[fCa,fCa,← Complex.exp_conj];congr 1;push_cast;simp only[map_mul,map_neg,cCjR,Complex.conj_I,map_ofNat,real_inner_comm x ξ];ring
 simp only[cSmd,map_mul,h4,h3];ring
private lemma qi (ψ:SW R3 ℂ) (j:Fin 3) (x:R3):
  (LineDeriv.lineDerivOp (e3 j) ψ:R3→ℂ) x=fderiv ℝ (ψ:R3→ℂ) x (e3 j):=
 SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) ψ x
private lemma wa (j:Fin 3) (ψ:SW R3 ℂ) (ξ:R3):
  𝓕 (λ x:R3=>fderiv ℝ (ψ:R3→ℂ) x (e3 j)) ξ =
   ((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (ψ:R3→ℂ) ξ:=by
 let Dψ:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) ψ
 have hDψ_val:(Dψ:R3→ℂ)=λ x=>fderiv ℝ (ψ:R3→ℂ) x (e3 j):=
  funext λ x=>qi ψ j x
 have h:=congr_arg (λ f:SW R3 ℂ=>f ξ) (SchwartzMap.fourier_lineDerivOp_eq ψ (e3 j))
 have h0:Function.HasTemperateGrowth (λ y:R3=>⟪y,e3 j⟫_ℝ):=
  ((innerSL ℝ).flip (e3 j)).hasTemperateGrowth
 have h2:⟪ξ,e3 j⟫_ℝ=ξ j:=by simp[e3,EuclideanSpace.inner_single_right]
 rw[← hDψ_val]
 calc
  𝓕 (Dψ:R3→ℂ) ξ=(𝓕 Dψ:SW R3 ℂ) ξ:=(congrFun (sFC Dψ) ξ).symm
  _=((2*π*cI) • (SchwartzMap.smulLeftCLM ℂ (λ y:R3=>⟪y,e3 j⟫_ℝ) (𝓕 ψ))) ξ:=h
  _=((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (ψ:R3→ℂ) ξ:=by
    simp only[smul_apply,SchwartzMap.smulLeftCLM_apply_apply h0,
     sFC,h2,Complex.real_smul,sEM]
    push_cast;ring
private lemma zw (k:ℤ) (j:Fin 3) (ψ:SW R3 ℂ) (x:R3):
  fderiv ℝ (λ y:R3=>𝓕⁻ (λ ξ=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 (ψ:R3→ℂ) ξ) y) x (e3 j) =
   𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (ψ:R3→ℂ) ξ) x:=by
 let gS:SW R3 ℂ:=SchwartzMap.smulLeftCLM ℂ (ψScaledS k:R3→ℂ) (𝓕 ψ);let hS:SW R3 ℂ:=𝓕⁻ gS
 have h1:∀ ξ:R3,(gS:R3→ℂ) ξ=(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 (ψ:R3→ℂ) ξ:=λ ξ=>by
  dsimp only [gS]
  rw[SchwartzMap.smulLeftCLM_apply_apply (ψScaledS k).hasTemperateGrowth,sEM,
   congrFun (sFC ψ) ξ];rfl
 have h3:(hS:R3→ℂ)=λ y=>𝓕⁻ (λ ξ=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 (ψ:R3→ℂ) ξ) y:=by
  ext y;dsimp only [hS];rw[congrFun (SchwartzMap.fourierInv_coe gS) y];exact congr_arg (λ f:R3→ℂ=>𝓕⁻ f y) (funext h1)
 let DhS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) hS
 have h0:(DhS:R3→ℂ)=λ y=>fderiv ℝ (hS:R3→ℂ) y (e3 j):=
  funext λ y=>qi hS j y
 have h6:∀ ξ:R3,𝓕 (hS:R3→ℂ) ξ=(gS:R3→ℂ) ξ:=λ ξ=>by
  have h4:=congr_arg (λ f:SW R3 ℂ=>f ξ) ((FourierTransform.fourierCLE ℂ (SW R3 ℂ)).apply_symm_apply gS);change (𝓕 hS:SW R3 ℂ) ξ=(gS:R3→ℂ) ξ at h4;rwa [congrFun (sFC hS) ξ] at h4
 have h5:𝓕 (DhS:R3→ℂ)=λ ξ=>mD k j ξ*𝓕 (ψ:R3→ℂ) ξ:=by ext ξ;rw[h0,wa j hS ξ,h6 ξ,h1 ξ,mD];ring
 have h2:=congr_arg (λ f:SW R3 ℂ=>f x) ((FourierTransform.fourierCLE ℂ (SW R3 ℂ)).symm_apply_apply DhS);change (𝓕⁻ (𝓕 DhS):SW R3 ℂ) x=(DhS:R3→ℂ) x at h2;rw[congrFun (SchwartzMap.fourierInv_coe _) x,sFC,h5,h0,h3] at h2;exact h2.symm
private lemma qE (k:ℤ) (j:Fin 3) (ψ:SW R3 ℂ) (x:R3):
  (∫ y:R3,wW k j (x-y)*(ψ:R3→ℂ) y) =
   𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (ψ:R3→ℂ) ξ) x:=by
 have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) vl:=by rw[← sFC ψ];exact (𝓕 ψ).integrable
 have h3:Integrable (uncurry λ y ξ:R3 =>
   fC ⟪ξ,x-y⟫_ℝ • (mD k j ξ*(ψ:R3→ℂ) y)) (vl.prod vl):=by
  have hsm:ASM (uncurry λ y ξ:R3 =>
    fC ⟪ξ,x-y⟫_ℝ • (mD k j ξ*(ψ:R3→ℂ) y)) (vl.prod vl):=
   (cfC.comp (cSnd.inner (cC.sub cFst))).aestronglyMeasurable.smul
    (((wd k j).comp cSnd).aestronglyMeasurable.mul
     (ψ.continuous.comp cFst).aestronglyMeasurable)
  have h0:Integrable (mD k j) vl:=by
   have heq:mD k j=λ ξ=>((2:ℝ)^k:ℂ)*(vQ j:R3→ℂ) (((2:ℝ)^k)⁻¹ • ξ):=
    funext λ ξ=>vo k j ξ
   rw[heq];exact ((vQ j).integrable.comp_smul (by positivity:((2:ℝ)^k)⁻¹≠0)).const_mul _
  refine (ψ.integrable.norm.mul_prod h0.norm).mono' hsm (oF λ p=>?_);show ‖fC ⟪p.2,x-p.1⟫_ℝ • (mD k j p.2*(ψ:R3→ℂ) p.1)‖≤‖(ψ:R3→ℂ) p.1‖*‖mD k j p.2‖;rw[cSmd,nM,qb,one_mul,nM,mul_comm]
 have h1:∀ y:R3,wW k j (x-y)*(ψ:R3→ℂ) y =
   ∫ ξ:R3,fC ⟪ξ,x-y⟫_ℝ • (mD k j ξ*(ψ:R3→ℂ) y):=λ y=>by
  rw[v8 k j (x-y),fIv,← integral_mul_const];refine iCA (oF λ ξ=>?_);dsimp only;simp only[cSmd];ring
 simp_rw [h1];rw[integral_integral_swap h3,fIv];refine iCA (oF λ ξ=>?_);dsimp only;rw[Real.fourier_eq]
 have h2:fC ⟪ξ,x⟫_ℝ • (mD k j ξ*∫ y:R3,fC (-⟪y,ξ⟫_ℝ) • (ψ:R3→ℂ) y) =
   ∫ y:R3,(fC ⟪ξ,x⟫_ℝ:ℂ)*mD k j ξ*(fC (-⟪y,ξ⟫_ℝ) • (ψ:R3→ℂ) y):=by
  rw[iCM];simp only[cSmd,mul_assoc]
 rw[h2];refine iCA (oF λ y=>?_);dsimp only;simp only[cSmd]
 have h4:(fC ⟪ξ,x-y⟫_ℝ:ℂ) = (fC ⟪ξ,x⟫_ℝ:ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ):=by
  rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y ξ];push_cast;ring
 rw[h4];ring
private lemma ww (k:ℤ) (j:Fin 3) (ψ:SW R3 ℂ) (x:R3):
  (∫ y:R3,wW k j (x-y)*(ψ:R3→ℂ) y) =
   q8 k (λ y=>fderiv ℝ (ψ:R3→ℂ) y (e3 j)) x:=by
 let Dψ:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) ψ
 have hDψ_val:(Dψ:R3→ℂ)=λ y=>fderiv ℝ (ψ:R3→ℂ) y (e3 j):=
  funext λ y=>qi ψ j y
 rw[← hDψ_val,wY k Dψ x,qE k j ψ x];refine congr_arg (λ f:R3→ℂ=>𝓕⁻ f x) (funext λ ξ=>?_);rw[hDψ_val,wa j ψ ξ,mD,ψBump_eq_diff k ξ];ring
private lemma zf {p:ℝ} (hp:1<p) {K h:R3→ℂ}
  (hK_cont:Continuous K) (hKp:Integrable (λ z:R3=>‖K z‖^p) vl)
  (hh1:Integrable h vl):
  Integrable (λ x:R3=>‖∫ y:R3,K (x-y)*h y‖^p) vl ∧
  ∫ x:R3,‖∫ y:R3,K (x-y)*h y‖^p≤(∫ z:R3,‖K z‖^p)*(∫ y:R3,‖h y‖)^p:=by
 have hp0:0<p:=by linarith
 have h4:Real.HolderConjugate p (p/(p-1)):=by
  refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩;field_simp [sub_ne_zero.mpr hp.ne'];ring
 set q:ℝ:=p/(p-1);have h5:0<q:=div_pos hp0 (sub_pos.mpr hp)
 have h1:ASM (λ x:R3=>∫ y:R3,K (x-y)*h y) vl:=
  ((hK_cont.comp (cFst.sub cSnd)).aestronglyMeasurable.mul
   hh1.aestronglyMeasurable.comp_snd).integral_prod_right'
 have hpt:∀ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p) ≤ (∫⁻ y:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ)^(p-1):=λ x=>by
  have h7:eR ‖∫ y:R3,K (x-y)*h y‖ ≤
    ∫⁻ y:R3,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))*(‖h y‖ₑ^(1/q)):=by
   rw[eRN];refine (enorm_integral_le_lintegral_enorm _).trans (lM λ y=>?_);rw[enorm_mul,eRN,mul_assoc];refine mul_le_mul' le_rfl (le_of_eq ?_);symm;rw[← ENNReal.rpow_add_of_nonneg (1/p) (1/q) (by positivity) (by positivity),one_div,one_div,h4.inv_add_inv_eq_one,eR1']
  have h3:∫⁻ y:R3,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))*(‖h y‖ₑ^(1/q)) ≤ (∫⁻ y:R3,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))^p)^(1/p) *(∫⁻ y:R3,(‖h y‖ₑ^(1/q))^q)^(1/q):=
   ENNReal.lintegral_mul_le_Lp_mul_Lq vl h4
    (((hK_cont.comp (cC.sub cId)).norm.measurable.ennreal_ofReal.aemeasurable).mul
     (hh1.aestronglyMeasurable.enorm.pow_const (1/p)))
    (hh1.aestronglyMeasurable.enorm.pow_const (1/q))
  have hL1:(∫⁻ y:R3,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))^p) =
    ∫⁻ y:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ:=
   lC λ y=>by
    rw[ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← eRM',one_div_mul_cancel hp0.ne',eR1',eRp (nN _) hp0.le]
  have hL2:(∫⁻ y:R3,(‖h y‖ₑ^(1/q))^q)=∫⁻ y:R3,‖h y‖ₑ:=
   lC λ y=>by rw[← eRM',one_div_mul_cancel h5.ne',eR1']
  rw[hL1,hL2] at h3;have hle:=h7.trans h3;have h9:=ENNReal.rpow_le_rpow hle hp0.le
  rw[eRp (nN _) hp0.le,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← eRM',← eRM',one_div_mul_cancel hp0.ne',eR1',
   show (1/q)*p=p-1 by dsimp only [q];field_simp [hp0.ne',sub_ne_zero.mpr hp.ne']] at h9
  exact h9
 have h0:AEMeasurable (uncurry λ x y:R3=>eR (‖K (x-y)‖^p)*‖h y‖ₑ) (vl.prod vl):=
  (((hK_cont.comp (cFst.sub cSnd)).norm.aestronglyMeasurable.aemeasurable.pow_const p).ennreal_ofReal).mul
   hh1.aestronglyMeasurable.enorm.comp_snd
 have h2:∫⁻ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p) ≤ eR ((∫ z:R3,‖K z‖^p)*(∫ y:R3,‖h y‖)^p):=by
  calc
   ∫⁻ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p)
    ≤ ∫⁻ x:R3,(∫⁻ y:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ)^(p-1):=
     lM hpt
   _=(∫⁻ x:R3,∫⁻ y:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ)^(p-1):=
     lintegral_mul_const'' _ (AEMeasurable.lintegral_prod_right' h0)
   _=(∫⁻ y:R3,∫⁻ x:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ)^(p-1):=by rw[lSwp h0]
   _=((∫⁻ z:R3,eR (‖K z‖^p))*(∫⁻ y:R3,‖h y‖ₑ))*(∫⁻ y:R3,‖h y‖ₑ)^(p-1):=by
     congr 1
     have h8:∀ y:R3,∫⁻ x:R3,eR (‖K (x-y)‖^p)*‖h y‖ₑ =
       (∫⁻ z:R3,eR (‖K z‖^p))*‖h y‖ₑ:=λ y=>by
      have hm:Msb (λ x:R3=>eR (‖K (x-y)‖^p)):=
       (((hK_cont.comp (cId.sub cC)).norm.measurable).pow_const p).ennreal_ofReal
      rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (λ z=>eR (‖K z‖^p)) y]
     simp_rw [h8]
     have hb:(∫⁻ z:R3,eR (‖K z‖^p))≠⊤:=by
      rw[← eFi hKp (oF λ _=>rNN (nN _) _)]
      exact eNt
     exact lCM _ _ hb
   _=eR ((∫ z:R3,‖K z‖^p)*(∫ y:R3,‖h y‖)^p):=by
     have h6:(∫⁻ y:R3,‖h y‖ₑ)*(∫⁻ y:R3,‖h y‖ₑ)^(p-1)=(∫⁻ y:R3,‖h y‖ₑ)^p:=by
      conv_lhs=>lhs;rw[← eR1' (∫⁻ y:R3,‖h y‖ₑ)]
      rw[← ENNReal.rpow_add_of_nonneg 1 (p-1) (by norm_num) (by linarith),show (1:ℝ)+(p-1)=p by ring]
     rw[mul_assoc,h6,
      ← eFi hKp (oF λ _=>rNN (nN _) _),
      ← ofReal_integral_norm_eq_lintegral_enorm hh1,
      eRp (iN λ _=>nN _) hp0.le,
      ← eRm (iN λ _=>rNN (nN _) _)]
 have ha:Integrable (λ x:R3=>‖∫ y:R3,K (x-y)*h y‖^p) vl:=by
  refine ⟨(h1.norm.aemeasurable.pow_const p).aestronglyMeasurable,?_⟩;rw[hasFiniteIntegral_iff_enorm]
  have heq:(∫⁻ x:R3,‖‖∫ y:R3,K (x-y)*h y‖^p‖ₑ) =
    ∫⁻ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p):=
   lC λ x=>by rw[← eRN,rN (rNN (nN _) _)]
  rw[heq];exact h2.trans_lt ENNReal.ofReal_lt_top
 refine ⟨ha,?_⟩;rw[← eFi ha (oF λ _=>rNN (nN _) _)] at h2;exact (ENNReal.ofReal_le_ofReal_iff (mN (iN λ _=>rNN (nN _) _) (rNN (iN λ _=>nN _) _))).mp h2
private lemma zO {p:ℝ} (hp:1<p) {K h:R3→ℂ}
  (hK1:Integrable K vl) (hK_cont:Continuous K)
  (hh_cont:Continuous h) (hhp:Integrable (λ z:R3=>‖h z‖^p) vl):
  Integrable (λ x:R3=>‖∫ y:R3,K (x-y)*h y‖^p) vl ∧
  ∫ x:R3,‖∫ y:R3,K (x-y)*h y‖^p≤(∫ z:R3,‖K z‖)^p*∫ y:R3,‖h y‖^p:=by
 have heq:∀ x:R3,(∫ y:R3,K (x-y)*h y)=∫ u:R3,h (x-u)*K u:=λ x=>by
  have h1:=integral_sub_left_eq_self (λ y:R3=>K (x-y)*h y) vl x;rw[← h1];refine iCA (oF λ u=>by dsimp only;rw[sub_sub_cancel,mul_comm])
 simp_rw [heq];rw[mul_comm];exact zf hp hh_cont hhp hK1
private def qM (f:SW R3 ℂ):SW R3 ℂ:=
 SchwartzMap.smulLeftCLM ℂ (λ x:R3=>((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)) f
private lemma wS (f:SW R3 ℂ) (x:R3):
  (qM f:R3→ℂ) x=((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)*(f:R3→ℂ) x:=by
 have h0:Function.HasTemperateGrowth (λ y:R3=>sR ((f:R3→ℂ) y)):=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp f.hasTemperateGrowth
 have hg2:Function.HasTemperateGrowth (λ y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ)):=by
  have heq:(λ y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ)) = λ y=>(f:R3→ℂ) y*sR ((f:R3→ℂ) y):=by
   ext y;rw[Complex.mul_conj',Complex.ofReal_pow]
  rw[heq];exact f.hasTemperateGrowth.mul h0
 have hg4:Function.HasTemperateGrowth (λ y:R3=>((‖(f:R3→ℂ) y‖^4:ℝ):ℂ)):=by
  have heq:(λ y:R3=>((‖(f:R3→ℂ) y‖^4:ℝ):ℂ)) = (λ y:R3=>((‖(f:R3→ℂ) y‖^2:ℝ):ℂ))^2:=by
   ext y;simp only[Pi.pow_apply];push_cast;ring
  rw[heq];exact hg2.pow 2
 unfold qM;rw[SchwartzMap.smulLeftCLM_apply_apply hg4 f x];simp only[sEM]
private lemma wA {S:Set ℝ} {g:ℝ → L2R3} (hg:ContinuousOn g S):
  ContinuousOn (λ t:ℝ=>q0 t (g t)) S:=by
 intro t₀ ht₀;rw[ContinuousWithinAt,Metric.tendsto_nhds];intro ε hε;have ht:=(Metric.continuousAt_iff'.mp ((qZ (g t₀)).continuousAt (x:=t₀))) (ε/2) (half_pos hε);have hg':=(Metric.tendsto_nhds.mp (hg t₀ ht₀)) (ε/2) (half_pos hε);filter_upwards [nhdsWithin_le_nhds ht,hg'] with t ht1 hg1;rw[dist_eq_norm]
 calc
  ‖q0 t (g t)-q0 t₀ (g t₀)‖
   = ‖q0 t (g t-g t₀)+(q0 t (g t₀)-q0 t₀ (g t₀))‖:=by rw[map_sub];congr 1;abel
  _≤‖q0 t (g t-g t₀)‖+‖q0 t (g t₀)-q0 t₀ (g t₀)‖:=nA _ _
  _=dist (g t) (g t₀)+dist (q0 t (g t₀)) (q0 t₀ (g t₀)):=by rw[(q0 t).norm_map,dist_eq_norm,dist_eq_norm]
  _<ε/2+ε/2:=add_lt_add hg1 ht1
  _=ε:=add_halves ε
private lemma wI {g:ℝ → L2R3} (hg:Continuous g):
  Continuous (λ t:ℝ=>q0 t (g t)):=
 continuousOn_univ.mp (wA hg.continuousOn)
private lemma w5 {g:ℝ → L2R3} (hg:Integrable g vl) (a:ℝ):
  Continuous (λ t:ℝ=>∫ τ in a..t,g τ):=by
 have h0:Continuous (λ t:ℝ=>∫ τ in a..t,‖g τ‖):=
  intervalIntegral.continuous_primitive (λ _ _=>hg.norm.intervalIntegrable) a
 rw[Metric.continuous_iff] at h0 ⊢;intro t₀ ε hε;obtain ⟨δ,hδ,hball⟩:=h0 t₀ ε hε;refine ⟨δ,hδ,λ t ht=>?_⟩;have h1:=hball t ht;rw[dist_eq_norm,sub_eq_add_neg,add_comm,← intervalIntegral.integral_symm a t₀,intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable]
 rw[Real.dist_eq,sub_eq_add_neg,add_comm,← intervalIntegral.integral_symm a t₀,intervalIntegral.integral_add_adjacent_intervals hg.norm.intervalIntegrable hg.norm.intervalIntegrable] at h1;rcases le_total t₀ t with hle | hle
 ·exact (intervalIntegral.norm_integral_le_integral_norm hle).trans_lt ((le_abs_self _).trans_lt h1)
 ·rw[intervalIntegral.integral_symm,norm_neg]
  rw[intervalIntegral.integral_symm,abs_neg] at h1;exact (intervalIntegral.norm_integral_le_integral_norm hle).trans_lt ((le_abs_self _).trans_lt h1)
private lemma vm {l:ℝ} (s:Sln l):
  ContinuousOn (wZ s) (Icc (-l) l):=by
 have h2:IgO (λ τ=>q0 (-τ) (qG s τ)) (Icc (-l) l) vl:=
  qh (w4 s)
 have h4:ContinuousOn (λ t=>∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ)) (Icc (-l) l):=by
  have h1:Integrable (λ τ=>(Icc (-l) l).indicator (λ τ=>q0 (-τ) (qG s τ)) τ) vl:=
   (iiIff mIcc).mpr h2
  have hc:=w5 h1 0;refine hc.continuousOn.congr λ t ht=>?_;have h0:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;refine intervalIntegral.integral_congr λ τ hτ=>?_
  have hτ_icc:τ∈Icc (-l) l:=by
   rcases le_total 0 t with h0t | ht0
   ·rw[uIcc_of_le h0t] at hτ;exact ⟨h0.1.trans hτ.1,hτ.2.trans ht.2⟩
   ·rw[uIcc_of_ge ht0] at hτ;exact ⟨ht.1.trans hτ.1,hτ.2.trans h0.2⟩
  rw[iM hτ_icc]
 have h3:ContinuousOn (λ t=>q0 t (wZ s 0) -
   cI • q0 t (∫ τ in (0:ℝ)..t,q0 (-τ) (qG s τ))) (Icc (-l) l):=
  (qZ (wZ s 0)).continuousOn.sub
   ((continuousOn_const:ContinuousOn (λ _:ℝ=>cI) (Icc (-l) l)).smul (wA h4))
 exact h3.congr λ t ht=>v0 s ht
private lemma qB {α β:Type*} [TopologicalSpace α] [MS α]
  [OpensMeasurableSpace α] [TopologicalSpace β] [MS β] [BorelSpace β] [Zero β]
  {S:Set α} (hS:MsS S) {g:α→β} (hg:ContinuousOn g S):
  Msb (S.indicator g):=by
 refine measurable_of_isOpen λ U hU=>?_
 have h0:IsOpen ((Subtype.val:S→α) ⁻¹' (g ⁻¹' U)):=
  (continuousOn_iff_continuous_restrict.mp hg).isOpen_preimage U hU
 rw[isOpen_induced_iff] at h0;obtain ⟨V,hV_open,hV_eq⟩:=h0
 have h1:S.indicator g ⁻¹' U=(S ∩ V) ∪ (Sᶜ ∩ {x:α | (0:β)∈U}):=by
  ext x
  by_cases hx:x∈S
  ·simp only[mem_preimage,iM hx,mem_union,mem_inter_iff,mem_compl_iff,not_true_eq_false,false_and,or_false,hx,true_and]
   have hx':(⟨x,hx⟩:S)∈(Subtype.val:S→α) ⁻¹' V↔(⟨x,hx⟩:S)∈(Subtype.val:S→α) ⁻¹' (g ⁻¹' U):=by rw[hV_eq]
   exact hx'.symm
  ·simp only[mem_preimage,iNM hx,mem_union,mem_inter_iff,mem_compl_iff,hx,false_and,false_or,not_false_eq_true,true_and,Set.mem_ofPred_eq]
 rw[h1];exact (hS.inter hV_open.measurableSet).union (hS.compl.inter (MeasurableSet.const _))
private lemma ve {v v₁ v₂ v₃:R3→ℂ}
  (hm1:AEMeasurable (λ y=>eR (‖v₁ y‖^6)) vl)
  (hm2:AEMeasurable (λ y=>eR (‖v₂ y‖^6)) vl)
  (hae:v =ᵐ[vl] λ y=>v₁ y-cI*v₂ y-cI*v₃ y):
  (∫⁻ y:R3,eR (‖v y‖^6))^(1/3:ℝ) ≤
   eR 9 *((∫⁻ y:R3,eR (‖v₁ y‖^6))^(1/3:ℝ) +(∫⁻ y:R3,eR (‖v₂ y‖^6))^(1/3:ℝ) +(∫⁻ y:R3,eR (‖v₃ y‖^6))^(1/3:ℝ)):=by
 have hpt:∀ᵐ y ∂vl,eR (‖v y‖^6) ≤ eR 729*(eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)+eR (‖v₃ y‖^6)):=by
  filter_upwards [hae] with y hy;rw[hy,← eRa (by positivity) (by positivity),← eRa (by positivity) (by positivity),← eRm (by norm_num)];refine eRl ?_;set a:ℝ:=‖v₁ y‖;set b:ℝ:=‖v₂ y‖;set c:ℝ:=‖v₃ y‖
  have h0:‖v₁ y-cI*v₂ y-cI*v₃ y‖≤a+b+c:=by
   calc
    ‖v₁ y-cI*v₂ y-cI*v₃ y‖
     ≤ ‖v₁ y-cI*v₂ y‖+‖cI*v₃ y‖:=nS _ _
    _≤(‖v₁ y‖+‖cI*v₂ y‖)+‖cI*v₃ y‖:=add_le_add (nS _ _) le_rfl
    _=a+b+c:=by simp only[nM,Complex.norm_I,one_mul,a,b,c]
  have h3:(a+b+c)^6≤729*(a^6+b^6+c^6):=by
   set m:ℝ:=max a (max b c);have ha:a ≤ m:=lML _ _;have hb:b ≤ m:=(lML _ _).trans (lMR _ _);have hc:c ≤ m:=(lMR _ _).trans (lMR _ _);have h1:(a+b+c)^6≤(3*m)^6:=pLP (by positivity) (by linarith) 6
   have h2:m^6≤a^6+b^6+c^6:=by
    rcases le_total a (max b c) with hbc | ha'
    ·rcases le_total b c with hc' | hb'
     ·have hm:m=c:=by dsimp only [m];rw[max_eq_right hbc,max_eq_right hc']
      rw[hm];linarith [pNN (nN (v₁ y)) 6,pNN (nN (v₂ y)) 6]
     ·have hm:m=b:=by dsimp only [m];rw[max_eq_right hbc,max_eq_left hb']
      rw[hm];linarith [pNN (nN (v₁ y)) 6,pNN (nN (v₃ y)) 6]
    ·have hm:m=a:=max_eq_left ha'
     rw[hm];linarith [pNN (nN (v₂ y)) 6,pNN (nN (v₃ y)) 6]
   rw[mul_pow,show (3:ℝ)^6=729 by norm_num] at h1
   linarith only [h1,h2]
  exact (pLP (nN _) h0 6).trans h3
 have h1:(∫⁻ y:R3,eR (‖v y‖^6)) ≤ eR 729 *((∫⁻ y:R3,eR (‖v₁ y‖^6)) +(∫⁻ y:R3,eR (‖v₂ y‖^6)) +(∫⁻ y:R3,eR (‖v₃ y‖^6))):=by
  calc
   ∫⁻ y:R3,eR (‖v y‖^6)
    ≤ ∫⁻ y:R3,eR 729*(eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)+eR (‖v₃ y‖^6)):=
     lintegral_mono_ae hpt
   _=eR 729*∫⁻ y:R3,(eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)+eR (‖v₃ y‖^6)):=
     lCM _ _ eNt
   _=_:=by
     rw[lintegral_add_left' (f:=λ y=>eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)) (hm1.add hm2),
      lintegral_add_left' hm1]
 have h2:=ENNReal.rpow_le_rpow h1 (by norm_num:(0:ℝ)≤1/3)
 have h4:eR 729^(1/3:ℝ)=eR 9:=by
  rw[eRp (by norm_num) (by norm_num)];congr 1;rw[show (729:ℝ)=9^(3:ℕ) by norm_num,← rRN,← rRM (by norm_num)]
  norm_num
 rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:(0:ℝ)≤1/3),h4] at h2;refine h2.trans (mul_le_mul' le_rfl ?_);exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans (add_le_add (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)) le_rfl)
private lemma zu {l:ℝ} (s:Sln l)
  {a:ℝ} (ha:a∈Icc (-l) l) (S:Finset ℤ):
  ∑ k∈S,∑ j:Fin 3,‖zy k j (wZ s a)‖^2≤4*NLSCritical.energy (s.u a):=by
 obtain ⟨fs,hfs⟩:=s.schwartz a ha
 have hf:wZ s a=fs.toLp 2 vl:=by
  apply Lp.ext;filter_upwards [vk s ha,SchwartzMap.coeFn_toLp fs 2 vl] with x h1 h2;rw[h1,h2,hfs]
 have hk:((FT (wZ s a):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 (fs:R3→ℂ):=by
  rw[hf];have h1:=qD fs.integrable (fs.memLp 2 vl);exact h1
 have hg:∀ (k:ℤ) (j:Fin 3),‖zy k j (wZ s a)‖^2 =
   ∫ ξ:R3,(2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2:=λ k j=>by
  dsimp only [zy];rw[qU,(FT).symm.norm_map]
  have h5:∀ (w:L2R3),‖w‖^2=∫ ξ:R3,‖(w:R3→ℂ) ξ‖^2:=λ w=>by
   have h2:eLpNorm (w:R3→ℂ) 2 vl=(∫⁻ ξ:R3,eR (‖(w:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
    rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1
    refine lC λ ξ=>by
     rw[← eRN,eRp (nN _) (by norm_num),rP2]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi (lpM w).norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  rw[h5];refine iCA ?_;filter_upwards [wB (mD k j) _ _ _,hk] with ξ h1 h2;rw[h1,h2,mD,nM,nM,nM,Complex.norm_I,mul_one,cNR,cNR,rNA,rN (ψBump_nonneg _),mul_pow,mul_pow,sq_abs]
 have h7:∀ j:Fin 3,Integrable (λ ξ:R3=>(2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2) vl:=λ j=>by
  let Dfs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) fs
  have h3:(Dfs:R3→ℂ)=λ x=>fderiv ℝ (fs:R3→ℂ) x (e3 j):=
   funext λ x=>qi fs j x
  have h1:Integrable (λ ξ:R3=>‖(𝓕 Dfs:SW R3 ℂ) ξ‖^2) vl:=
   ((𝓕 Dfs).memLp 2 vl).norm.integrable_sq
  refine h1.congr (oF λ ξ=>?_);dsimp only;rw[congrFun (sFC Dfs) ξ,h3,wa j fs ξ,nM,nM,Complex.norm_I,mul_one,cNR,rNA,mul_pow,sq_abs]
 have h8:∀ j:Fin 3,∫ ξ:R3,(2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2 =
   ∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2:=λ j=>by
  let Dfs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) fs;have h3:(Dfs:R3→ℂ)=λ x=>fderiv ℝ (s.u a) x (e3 j):=by ext x;rw[hfs];exact qi fs j x
  have h5:∀ (w:L2R3),‖w‖^2=∫ x:R3,‖(w:R3→ℂ) x‖^2:=λ w=>by
   have h2:eLpNorm (w:R3→ℂ) 2 vl=(∫⁻ x:R3,eR (‖(w:R3→ℂ) x‖^2))^(1/2:ℝ):=by
    rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1
    refine lC λ x=>by
     rw[← eRN,eRp (nN _) (by norm_num),rP2]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi (lpM w).norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have hF:=qD Dfs.integrable (Dfs.memLp 2 vl);set wD:L2R3:=(Dfs.memLp 2 vl).toLp (Dfs:R3→ℂ);have hh:=(FT).norm_map wD;have hsq:‖FT wD‖^2=‖wD‖^2:=by rw[hh]
  rw[h5,h5] at hsq
  have hL:∫ ξ:R3,‖((FT wD:L2R3):R3→ℂ) ξ‖^2 =
    ∫ ξ:R3,(2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2:=by
   refine iCA (hF.mono λ ξ hξ=>?_);dsimp only [wD] at hξ ⊢;rw[hξ,h3,hfs,wa j fs ξ,nM,nM,Complex.norm_I,mul_one,cNR,rNA,mul_pow,sq_abs]
  have hR:∫ x:R3,‖(wD:R3→ℂ) x‖^2=∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2:=by
   refine iCA ((Dfs.memLp 2 vl).coeFn_toLp.mono λ x hx=>?_);dsimp only [wD] at hx ⊢;rw[hx,h3]
  linarith only [hsq,hL,hR]
 have h4:∀ (k:ℤ) (j:Fin 3),Integrable (λ ξ:R3=>(2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2) vl:=λ k j=>by
  let Ffs:SW R3 ℂ:=𝓕 fs
  have hc:Continuous (λ ξ:R3=>(2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖(Ffs:R3→ℂ) ξ‖^2):=
   (((cC.mul (EuclideanSpace.proj j).continuous).pow 2).mul
    ((wuψBump.continuous.comp (continuous_const_smul _)).pow 2)).mul (Ffs.continuous.norm.pow 2)
  have hsm:ASM (λ ξ:R3=>(2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2) vl:=
   hc.aestronglyMeasurable.congr (oF λ ξ=>by dsimp only [Ffs];rw[congrFun (sFC fs) ξ])
  refine (h7 j).mono' hsm (oF λ ξ=>?_);rw[rN (by positivity)]
  have hψ:ψBump (((2:ℝ)^k)⁻¹ • ξ)^2≤1:=by
   have h0:=ψBump_nonneg (((2:ℝ)^k)⁻¹ • ξ);have h1:=ψBump_le_one (((2:ℝ)^k)⁻¹ • ξ);nlinarith only [h0,h1]
  calc
   (2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2
    = ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*((2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2):=by ring
   _≤1*((2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2):=mR hψ (by positivity)
   _=_:=one_mul _
 have hd:∀ j:Fin 3,∑ k∈S,‖zy k j (wZ s a)‖^2≤2*∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2:=λ j=>by
  simp_rw [hg];rw[← intFS S λ k _=>h4 k j,← h8 j,← iCM];refine iMo (iFS S λ k _=>h4 k j) ((h7 j).const_mul 2) λ ξ=>?_
  have hj:∑ k∈S,(2*π*ξ j)^2*ψBump (((2:ℝ)^k)⁻¹ • ξ)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2 = (∑ k∈S,ψBump (((2:ℝ)^k)⁻¹ • ξ)^2)*((2*π*ξ j)^2*‖𝓕 (fs:R3→ℂ) ξ‖^2):=by
   rw[Finset.sum_mul];exact fSC rfl λ _ _=>by ring
  rw[hj];exact mR (vRψBump_sq_le S ξ) (by positivity)
 have he:∑ j:Fin 3,∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2≤2*NLSCritical.energy (s.u a):=by
  have h9:∀ j:Fin 3,Integrable (λ x:R3=>‖fderiv ℝ (s.u a) x (e3 j)‖^2) vl:=λ j=>by
   let Dfs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) fs;have h3:(Dfs:R3→ℂ)=λ x=>fderiv ℝ (s.u a) x (e3 j):=by ext x;rw[hfs];exact qi fs j x
   have hi:(λ x:R3=>‖fderiv ℝ (s.u a) x (e3 j)‖^2)=λ x=>‖(Dfs:R3→ℂ) x‖^2:=by ext x;rw[h3]
   rw[hi];exact (Dfs.memLp 2 vl).norm.integrable_sq
  have hb:Integrable (λ x:R3=>‖s.u a x‖^6) vl:=by
   have hq:Integrable (qM fs:R3→ℂ) vl:=(qM fs).integrable
   have hbd:∀ x:R3,‖s.u a x‖^6≤‖(qM fs:R3→ℂ) x‖*‖(fs:R3→ℂ) x‖:=λ x=>by
    rw[wS,nM,cNR,rN (by positivity),hfs];ring_nf;exact le_rfl
   obtain ⟨C0,hC0⟩:=fs.decay' 0 0;refine (hq.norm.const_mul (max C0 0)).mono' (by rw[hfs];exact (fs.continuous.norm.pow 6).aestronglyMeasurable) (oF λ x=>?_);rw[rN (by positivity)]
   have hc:‖(fs:R3→ℂ) x‖ ≤ max C0 0:=by
    have h:=hC0 x;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (lML _ _)
   calc
    ‖s.u a x‖^6≤‖(qM fs:R3→ℂ) x‖*‖(fs:R3→ℂ) x‖:=hbd x
    _≤‖(qM fs:R3→ℂ) x‖*max C0 0:=mL hc (nN _)
    _=max C0 0*‖(qM fs:R3→ℂ) x‖:=mul_comm _ _
  rw[← intFS Finset.univ λ j _=>h9 j,NLSCritical.energy,← iCM]
  refine iMo (iFS Finset.univ λ j _=>h9 j) ((((iFS Finset.univ λ j _=>h9 j).const_mul (1/2)).add (hb.const_mul (1/6))).const_mul 2) λ x=>by
    have h6:0≤‖s.u a x‖^6:=by positivity
    change ∑ j:Fin 3,‖fderiv ℝ (s.u a) x (e3 j)‖^2 ≤
     2*((1/2)*(∑ j:Fin 3,‖fderiv ℝ (s.u a) x (e3 j)‖^2)+(1/6)*‖s.u a x‖^6)
    linarith only [h6]
 calc
  ∑ k∈S,∑ j:Fin 3,‖zy k j (wZ s a)‖^2
   = ∑ j:Fin 3,∑ k∈S,‖zy k j (wZ s a)‖^2:=Finset.sum_comm
  _≤∑ j:Fin 3,2*∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2:=fSL λ j _=>hd j
  _=2*∑ j:Fin 3,∫ x:R3,‖fderiv ℝ (s.u a) x (e3 j)‖^2:=(fMS _ _ _).symm
  _≤4*NLSCritical.energy (s.u a):=by linarith only [he]
set_option maxHeartbeats 1200000 in
open Classical in
lemma besov_endpoint_strichartz:
  let R3:=EuclideanSpace ℝ (Fin 3);let e:Fin 3→R3:=λ j=>EuclideanSpace.single j 1;let φ:R3→ℝ:=λ ξ=>Real.smoothTransition ((4-‖ξ‖^2)/3)
  let Pdy:ℤ→(R3→ℂ)→R3→ℂ:=λ k g=>fourierInv (λ ξ =>
   ((φ (((2:ℝ)^k)⁻¹ • ξ) - φ (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*fourier g ξ)
  ∃ C_S > (0:ℝ),∀ l > (0:ℝ),∀ s:Sln l,∀ a b:ℝ,-l≤a→a<b→b≤l → (∀ t∈Icc (-l) l,NLSCritical.energy (s.u t)=NLSCritical.energy (s.u 0)) → (∀ k:ℤ,∀ j:Fin 3,IgO (λ t =>
     (∫ y:R3,‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖^6)^(1/3:ℝ)) (Icc a b)) ∧
    ∀ F:ℝ→R3→ℂ,(∀ t∈Icc a b,∃ Fs:SW R3 ℂ,F t=Fs) → ContinuousOn (λ p:ℝ × R3=>F p.1 p.2) (Icc a b ×ˢ univ) → IgO (λ t=>(∫ x:R3,‖F t x‖)^2) (Icc a b) →
     let G:ℝ→R3→ℂ:=λ t x=>((‖s.u t x‖^4:ℝ):ℂ)*s.u t x-F t x
     (∀ j:Fin 3,IgO (λ t=>(∫ x:R3,‖fderiv ℝ (G t) x (e j)‖^(6/5:ℝ))^(5/3:ℝ)) (Icc a b)) →
     ∀ n:ℤ,∀ S:Finset ℤ,(∀ k∈S,k≤n) → ∑ k∈S,∑ j:Fin 3,∫ t in Icc a b,(∫ y:R3,‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖^6)^(1/3:ℝ) ≤
      C_S*(NLSCritical.energy (s.u 0) +((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
 dsimp only;obtain ⟨C_H,hCH,hHom⟩:=wR;obtain ⟨C_R,hCR,hRet⟩:=z8;obtain ⟨C_LP,hCLP,hLP⟩:=vF (λ hf1 hf2=>qD hf1 hf2);set p5:ℝ:=∑ j:Fin 3,(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ);have u3:0≤p5:=fSN λ _ _=>rNN (iN λ _=>rNN (nN _) _) _;set C_S:ℝ:=9*max (4*C_H) (max (6*C_R*(p5+1)) (C_R*C_LP^2))
 have u5:0<C_S:=by
  have:0<4*C_H:=by positivity
  exact mul_pos (by norm_num) (lt_of_lt_of_le this (lML _ _))
 refine ⟨C_S,u5,?_⟩;intro l hl s a b ha hab hb hE_cons;have hab':a≤b:=hab.le;have h0:Icc a b ⊆ Icc (-l) l:=Icc_subset_Icc ha hb
 have u1:∀ (k:ℤ) (j:Fin 3) (t:ℝ),t∈Icc a b → ∀ y:R3,fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
    ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j) =
    ∫ z:R3,wW k j (y-z)*s.u t z:=λ k j t ht y=>by
  obtain ⟨fs,hfs⟩:=s.schwartz t (h0 ht)
  have pf:(λ x:R3=>𝓕⁻ (λ ξ =>
    ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) =
    λ x=>𝓕⁻ (λ ξ=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 (fs:R3→ℂ) ξ) x:=by
   ext x;refine congr_arg (λ f:R3→ℂ=>𝓕⁻ f x) (funext λ ξ=>?_);rw[← ψBump_eq_diff k ξ,hfs]
  rw[pf,zw k j fs y,← qE k j fs y];exact iCA (oF λ z=>by dsimp only;rw[hfs])
 have p6:∀ (k:ℤ) (j:Fin 3) (t:ℝ),t∈Icc a b → ((zy k j (wZ s t):L2R3):R3→ℂ) =ᵐ[vl] λ y=>fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j):=λ k j t ht=>by
  obtain ⟨fs,hfs⟩:=s.schwartz t (h0 ht)
  have ui:wZ s t=fs.toLp 2 vl:=by
   apply Lp.ext;filter_upwards [vk s (h0 ht),SchwartzMap.coeFn_toLp fs 2 vl] with x h1 h2;rw[h1,h2,hfs]
  rw[ui];refine (qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) fs).mono λ y hy=>?_;dsimp only [zy];rw[hy,← qE k j fs y,u1 k j t ht y];exact iCA (oF λ z=>by dsimp only;rw[hfs])
 have pr:∀ (k:ℤ) (j:Fin 3),IgO (λ t =>
   (∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
    ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ)) (Icc a b) vl:=by
  intro k j;let w:ℝ → L2R3:=λ t=>zy k j (wZ s t)
  have ph:ContinuousOn w (Icc a b):=
   ((zy k j).continuous.comp_continuousOn (vm s)).mono h0
  obtain ⟨M_w,hMw⟩:=isCompact_Icc.exists_bound_of_continuousOn ph;set B_w:ℝ:=max M_w 0;have v3:0≤B_w:=lMR _ _;set C_k:ℝ:=‖qX k (0:R3)‖
  have p0:∀ y:R3,‖qX k y‖=C_k:=λ y=>by
   dsimp only [C_k,qX];rw[(FT).symm.norm_map,(FT).symm.norm_map]
   have hsq:∀ z:R3,‖(qj k z).toLp (qu k z)‖^2=∫ ξ:R3,‖wV k ξ‖^2:=λ z=>by
    have h1:(qj k z).toLp (qu k z)=q6 (qu k z):=by apply Lp.ext;exact (qj k z).coeFn_toLp.trans (qm (qj k z)).symm
    rw[h1,w6 (qj k z)];refine iCA (oF λ ξ=>?_);dsimp only [qu];rw[cSmd,nM,qb,one_mul]
   have h1:=hsq y;have h2:=hsq 0;nlinarith only [h1,h2,nN ((qj k y).toLp (qu k y)),nN ((qj k 0).toLp (qu k 0))]
  let v:ℝ→R3→ℂ:=λ t y=>⟪qX k y,w t⟫_ℂ
  have u6:∀ t∈Icc a b,(λ y=>fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)) =ᵐ[vl] v t:=λ t ht=>by
   have h1:wX k (w t)=w t:=qW k j (wZ s t);have h2:=qA k (w t);rw[h1] at h2;exact (p6 k j t ht).symm.trans h2
  have ut:Msb (uncurry λ t y=>(Icc a b).indicator (λ t=>v t y) t):=by
   have uo:ContinuousOn (uncurry v) (Icc a b ×ˢ univ):=
    ((qN k).comp cSnd).continuousOn.inner (ph.comp continuousOn_fst (λ _ hp=>hp.1))
   have heq:(uncurry λ t y=>(Icc a b).indicator (λ t=>v t y) t) = (Icc a b ×ˢ univ).indicator (uncurry v):=by
    ext ⟨t,y⟩;by_cases ht:t∈Icc a b <;> simp[ht]
   rw[heq];exact qB (mIcc.prod MeasurableSet.univ) uo
  have py:Msb (λ t:ℝ=>(∫⁻ y:R3,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6))^(1/3:ℝ)):=
   (Measurable.lintegral_prod_right' (f:=λ p:ℝ × R3=>eR (‖(Icc a b).indicator (λ t=>v t p.2) p.1‖^6))
    (eOR.measurable.comp ((cN.measurable.comp ut).pow_const 6))).pow_const _
  have pv:∀ t∈Icc a b,(∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ) =
    ((∫⁻ y:R3,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6))^(1/3:ℝ)).toReal:=λ t ht=>by
   have pl:∀ y:R3,‖v t y‖≤C_k*B_w:=λ y=>by
    dsimp only [v]
    calc
     ‖⟪qX k y,w t⟫_ℂ‖≤‖qX k y‖*‖w t‖:=nILN _ _
     _=C_k*‖w t‖:=by rw[p0 y]
     _≤C_k*B_w:=mL ((hMw t ht).trans (lML _ _)) (nN _)
   have pn:Integrable (λ y:R3=>‖v t y‖^2) vl:=by
    have h1:((w t:L2R3):R3→ℂ) =ᵐ[vl] v t:=by
     have hP:=qA k (w t);rwa [qW] at hP
    exact (lpM (w t)).norm.integrable_sq.congr (h1.mono λ y hy=>by dsimp only;rw[hy])
   have uh:Integrable (λ y:R3=>‖v t y‖^6) vl:=
    (pn.const_mul ((C_k*B_w)^4)).mono'
     ((((qN k).inner cC).norm.pow 6).aestronglyMeasurable)
     (oF λ y=>by
      rw[rN (by positivity)];have h4:‖v t y‖^4≤(C_k*B_w)^4:=pLP (nN _) (pl y) 4
      calc
       ‖v t y‖^6=‖v t y‖^4*‖v t y‖^2:=by ring
       _≤(C_k*B_w)^4*‖v t y‖^2:=mR h4 (sN _))
   have hn:∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6 =
     ∫ y:R3,‖v t y‖^6:=
    iCA ((u6 t ht).mono λ y hy=>by dsimp only at hy ⊢;rw[hy])
   rw[hn]
   have uv:(∫⁻ y:R3,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6)) = eR (∫ y:R3,‖v t y‖^6):=by
    simp_rw [iM ht];exact (eFi uh (oF λ _=>by positivity)).symm
   rw[uv,eRp (iN λ _=>by positivity) (by norm_num),toR (rNN (iN λ _=>by positivity) _)]
  have up:∀ t∈Icc a b,(∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ) ≤
     ((C_k*B_w)^4*B_w^2)^(1/3:ℝ):=λ t ht=>by
   have pl:∀ y:R3,‖v t y‖≤C_k*B_w:=λ y=>by
    dsimp only [v]
    calc
     ‖⟪qX k y,w t⟫_ℂ‖≤‖qX k y‖*‖w t‖:=nILN _ _
     _=C_k*‖w t‖:=by rw[p0 y]
     _≤C_k*B_w:=mL ((hMw t ht).trans (lML _ _)) (nN _)
   have pn:Integrable (λ y:R3=>‖v t y‖^2) vl:=by
    have h1:((w t:L2R3):R3→ℂ) =ᵐ[vl] v t:=by
     have hP:=qA k (w t);rwa [qW] at hP
    exact (lpM (w t)).norm.integrable_sq.congr (h1.mono λ y hy=>by dsimp only;rw[hy])
   have pm:∫ y:R3,‖v t y‖^2=‖w t‖^2:=by
    have h1:((w t:L2R3):R3→ℂ) =ᵐ[vl] v t:=by
     have hP:=qA k (w t);rwa [qW] at hP
    have h2:eLpNorm (w t:R3→ℂ) 2 vl=(∫⁻ y:R3,eR (‖(w t:R3→ℂ) y‖^2))^(1/2:ℝ):=by
     rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1
     refine lC λ y=>by
      rw[← eRN,eRp (nN _) (by norm_num),rP2]
    have hsq:‖w t‖^2=∫ y:R3,‖(w t:R3→ℂ) y‖^2:=by
     rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
      show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
      ← eFi (lpM (w t)).norm.integrable_sq (oF λ _=>sN _),
      toR (iN λ _=>sN _)]
    rw[hsq];exact iCA (h1.symm.mono λ y hy=>by dsimp only;rw[hy])
   have hn:∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6 =
     ∫ y:R3,‖v t y‖^6:=
    iCA ((u6 t ht).mono λ y hy=>by dsimp only at hy ⊢;rw[hy])
   rw[hn];refine rLP (iN λ _=>by positivity) ?_ (by norm_num)
   calc
    ∫ y:R3,‖v t y‖^6
     ≤ ∫ y:R3,(C_k*B_w)^4*‖v t y‖^2:=
      iMN (oF λ _=>by positivity) (pn.const_mul _)
       (oF λ y=>by
        dsimp only
        have h4:‖v t y‖^4≤(C_k*B_w)^4:=pLP (nN _) (pl y) 4
        calc
         ‖v t y‖^6=‖v t y‖^4*‖v t y‖^2:=by ring
         _≤(C_k*B_w)^4*‖v t y‖^2:=mR h4 (sN _))
    _=(C_k*B_w)^4*‖w t‖^2:=by rw[iCM,pm]
    _≤(C_k*B_w)^4*B_w^2:=
      mL (pLP (nN _) ((hMw t ht).trans (lML _ _)) 2) (by positivity)
  refine (iOC (hs:=measure_Icc_lt_top.ne) (C:=((C_k*B_w)^4*B_w^2)^(1/3:ℝ))).mono' ?_ ?_
  ·exact (py.ennreal_toReal.aestronglyMeasurable.restrict).congr
    (aRoM mIcc λ t ht=>(pv t ht).symm)
  ·exact aRoM mIcc λ t ht=>by
    rw[rN (rNN (iN λ _=>by positivity) _)]
    exact up t ht
 refine ⟨pr,?_⟩;intro F hFs hFc hFint hGint n S hSn;let G:ℝ→R3→ℂ:=λ t x=>((‖s.u t x‖^4:ℝ):ℂ)*s.u t x-F t x
 have u4:IgO (λ t:ℝ=>∫ x:R3,‖F t x‖) (Icc a b) vl:=by
  have h1:IgO (λ t:ℝ=>1+(∫ x:R3,‖F t x‖)^2) (Icc a b) vl:=
   (iOC (hs:=measure_Icc_lt_top.ne)).add hFint
  have hsm:ASM (λ t:ℝ=>∫ x:R3,‖F t x‖) (vl.restrict (Icc a b)):=
   (Real.continuous_sqrt.comp_aestronglyMeasurable hFint.aestronglyMeasurable).congr
    (oF λ t=>rSqS (iN λ _=>nN _))
  refine h1.mono' hsm (oF λ t=>?_);rw[rN (iN λ _=>nN _)];nlinarith only [sN ((∫ x:R3,‖F t x‖)-1)]
 have h6:∀ t∈Icc a b,∃ Gs:SW R3 ℂ,G t=Gs:=λ t ht=>by
  obtain ⟨fs,hfs⟩:=s.schwartz t (h0 ht);obtain ⟨Fs,hFs'⟩:=hFs t ht;refine ⟨qM fs-Fs,?_⟩;ext x;dsimp only [G];rw[SchwartzMap.sub_apply,wS,hfs,hFs']
 have hGc:ContinuousOn (λ p:ℝ × R3=>G p.1 p.2) (Icc a b ×ˢ univ):=by
  have pi:ContinuousOn (uncurry s.u) (Icc a b ×ˢ univ):=
   s.smooth.continuousOn.mono (Set.prod_mono h0 Subset.rfl)
  exact ((cOR.comp_continuousOn (pi.norm.pow 4)).mul pi).sub hFc
 have ub:∀ (k:ℤ) (j:Fin 3),∫ t in Icc a b,(∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ) ≤
   9*(C_H*‖zy k j (wZ s a)‖^2 +C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) +C_R*∫ τ in Icc a b,(∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro k j;let h8:ℝ→R3→ℂ:=λ τ y=>(Icc a b).indicator (λ τ'=>F τ' y) τ;let h7:ℝ→R3→ℂ:=λ τ y=>(Icc a b).indicator (λ τ'=>G τ' y) τ;let Fkj:ℝ→R3→ℂ:=λ τ x=>∫ y:R3,wW k j (x-y)*h8 τ y;let Gkj:ℝ→R3→ℂ:=λ τ x=>∫ y:R3,wW k j (x-y)*h7 τ y
  have pu:Msb (uncurry h8):=by
   have heq:uncurry h8=(Icc a b ×ˢ univ).indicator (uncurry F):=by ext ⟨τ,y⟩;by_cases hτ:τ∈Icc a b <;> simp[h8,hτ]
   rw[heq];exact qB (mIcc.prod MeasurableSet.univ) hFc
  have p1:Msb (uncurry h7):=by
   have heq:uncurry h7=(Icc a b ×ˢ univ).indicator (uncurry G):=by ext ⟨τ,y⟩;by_cases hτ:τ∈Icc a b <;> simp[h7,hτ]
   rw[heq];exact qB (mIcc.prod MeasurableSet.univ) hGc
  have p3:Msb (uncurry Fkj):=by
   have hsm:SMs (uncurry λ p:ℝ × R3=>λ y:R3=>wW k j (p.2-y)*h8 p.1 y):=
    (((wi k j).comp (cFst.snd.sub cSnd)).stronglyMeasurable).mul
     (pu.stronglyMeasurable.comp_measurable (mFst.fst.prodMk mSnd))
   exact hsm.integral_prod_right'.measurable
  have ho:Msb (uncurry Gkj):=by
   have hsm:SMs (uncurry λ p:ℝ × R3=>λ y:R3=>wW k j (p.2-y)*h7 p.1 y):=
    (((wi k j).comp (cFst.snd.sub cSnd)).stronglyMeasurable).mul
     (p1.stronglyMeasurable.comp_measurable (mFst.fst.prodMk mSnd))
   exact hsm.integral_prod_right'.measurable
  have hh:∀ τ∉Icc a b,Fkj τ=0:=λ τ hτ=>by
   ext x;simp[Fkj,h8,iNM hτ]
  have he:∀ τ∉Icc a b,Gkj τ=0:=λ τ hτ=>by
   ext x;simp[Gkj,h7,iNM hτ]
  have hi:∀ τ:ℝ,MemLp (Fkj τ) 2 vl ∧‖q6 (Fkj τ)‖≤√(∫ z:R3,‖wW k j z‖^2)*(Icc a b).indicator (λ τ'=>∫ x:R3,‖F τ' x‖) τ:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Fs,hFs'⟩:=hFs τ hτ
    have hr:h8 τ=(Fs:R3→ℂ):=by ext y;dsimp only [h8];rw[iM hτ,hFs']
    have hY:=zf (by norm_num:(1:ℝ)<2) (wi k j) (by simpa only [rP2] using v9 k j) Fs.integrable;have hsq:Integrable (λ x:R3=>‖Fkj τ x‖^2) vl:=by simpa only [Fkj,hr,rP2] using hY.1
    have ul:MemLp (Fkj τ) 2 vl:=by
     refine ⟨(p3.comp (mC.prodMk mId)).stronglyMeasurable.aestronglyMeasurable,?_⟩;rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
     have heq:(∫⁻ x:R3,‖Fkj τ x‖ₑ^(2:ℝ))=∫⁻ x:R3,eR (‖Fkj τ x‖^2):=
      lC λ x=>by rw[← eRN,eRp (nN _) (by norm_num),rP2]
     rw[heq,← eFi hsq (oF λ _=>sN _)];exact eNt
    refine ⟨ul,?_⟩;rw[iM hτ]
    have uu:‖q6 (Fkj τ)‖^2≤(∫ z:R3,‖wW k j z‖^2)*(∫ y:R3,‖F τ y‖)^2:=by
     rw[w6 ul];simpa only [Fkj,hr,hFs',rP2] using hY.2
    have px:(√(∫ z:R3,‖wW k j z‖^2)*∫ x:R3,‖F τ x‖)^2 = (∫ z:R3,‖wW k j z‖^2)*(∫ x:R3,‖F τ x‖)^2:=by
     rw[mul_pow,Real.sq_sqrt (iN λ _=>sN _)]
    have hFτ_nn:0≤∫ x:R3,‖F τ x‖:=iN λ _=>nN _;nlinarith only [uu,px,nN (q6 (Fkj τ)),mN (rSqN (∫ z:R3,‖wW k j z‖^2)) hFτ_nn]
   ·rw[hh τ hτ,iNM hτ,mul_zero,wt,nZ]
    exact ⟨MemLp.zero,le_rfl⟩
  have h9:Integrable (λ τ=>‖q6 (Fkj τ)‖) vl:=by
   have pp:Integrable (λ τ=>√(∫ z:R3,‖wW k j z‖^2) *(Icc a b).indicator (λ τ'=>∫ x:R3,‖F τ' x‖) τ) vl:=
    ((iiIff mIcc).mpr u4).const_mul _
   exact pp.mono' (q7 p3 λ τ=>(hi τ).1).norm.aestronglyMeasurable (oF λ τ=>by rw[rN (nN _)];exact (hi τ).2)
  have pa:∀ τ:ℝ,Integrable (λ x:R3=>‖Fkj τ x‖^(6/5:ℝ)) vl ∧(∫ x:R3,‖Fkj τ x‖^(6/5:ℝ))^(5/3:ℝ) ≤ ((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(Icc a b).indicator (λ τ'=>(∫ x:R3,‖F τ' x‖)^2) τ:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Fs,hFs'⟩:=hFs τ hτ
    have hr:h8 τ=(Fs:R3→ℂ):=by ext y;dsimp only [h8];rw[iM hτ,hFs']
    have hY:=zf (by norm_num:(1:ℝ)<6/5) (wi k j) (zA k j).1 Fs.integrable;have pf:(λ x:R3=>‖Fkj τ x‖^(6/5:ℝ))=λ x=>‖∫ y:R3,wW k j (x-y)*(Fs:R3→ℂ) y‖^(6/5:ℝ):=by ext x;dsimp only [Fkj];rw[hr]
    refine ⟨by rw[pf];exact hY.1,?_⟩;rw[pf,iM hτ];have pd:=rLP (iN λ _=>by positivity) hY.2 (by norm_num:(0:ℝ)≤5/3)
    rw[Real.mul_rpow (iN λ _=>by positivity) (by positivity),← rRM (iN λ _=>nN _),
     show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN,
     (zA k j).2] at pd
    simpa only [hFs'] using pd
   ·rw[hh τ hτ,iNM hτ,mul_zero]
    have hz:(λ _:R3=>‖(0:ℂ)‖^(6/5:ℝ))=0:=by ext _;simp[rZR (by norm_num:(6/5:ℝ)≠0)]
    refine ⟨by simpa only [Pi.zero_apply,hz] using (integrable_zero R3 ℝ vl),?_⟩;simp[rZR (by norm_num:(6/5:ℝ)≠0),rZR (by norm_num:(5/3:ℝ)≠0)]
  have p4:Integrable (λ τ=>(∫ x:R3,‖Fkj τ x‖^(6/5:ℝ))^(5/3:ℝ)) vl:=by
   have pp:Integrable (λ τ=>((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(Icc a b).indicator (λ τ'=>(∫ x:R3,‖F τ' x‖)^2) τ) vl:=
    ((iiIff mIcc).mpr hFint).const_mul _
   have hsm:SMs (λ τ=>(∫ x:R3,‖Fkj τ x‖^(6/5:ℝ))^(5/3:ℝ)):=
    (((((cN.measurable.comp p3).pow_const (6/5:ℝ)).stronglyMeasurable).integral_prod_right').measurable.pow_const _).stronglyMeasurable
   exact pp.mono' hsm.aestronglyMeasurable (oF λ τ=>by
    rw[rN (rNN (iN λ _=>by positivity) _)];exact (pa τ).2)
  have hg:∀ τ∈Icc a b,MemLp (Gkj τ) 2 vl∧q6 (Gkj τ)+q6 (Fkj τ)=zy k j (qG s τ):=λ τ hτ=>by
   obtain ⟨fs,hfs⟩:=s.schwartz τ (h0 hτ);obtain ⟨Fs,hFs'⟩:=hFs τ hτ;obtain ⟨Gs,hGs'⟩:=h6 τ hτ;have hr:h8 τ=(Fs:R3→ℂ):=by ext y;dsimp only [h8];rw[iM hτ,hFs']
   have p2:h7 τ=(Gs:R3→ℂ):=by ext y;dsimp only [h7];rw[iM hτ,hGs']
   have pc:Fkj τ=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (Fs:R3→ℂ) ξ):=by ext x;dsimp only [Fkj];rw[hr];exact qE k j Fs x
   have hx:Gkj τ=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (Gs:R3→ℂ) ξ):=by ext x;dsimp only [Gkj];rw[p2];exact qE k j Gs x
   have pt:MemLp (Gkj τ) 2 vl:=by
    have h1:=qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) Gs;rw[← hx] at h1;exact (lpM _).ae_eq h1
   refine ⟨pt,?_⟩
   have pb:q6 (Fkj τ)=zy k j (Fs.toLp 2 vl):=by
    apply Lp.ext;have h1:=qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) Fs;rw[← pc] at h1;exact (qm (hi τ).1).trans h1.symm
   have p9:q6 (Gkj τ)=zy k j (Gs.toLp 2 vl):=by
    apply Lp.ext;have h1:=qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) Gs;rw[← hx] at h1;exact (qm pt).trans h1.symm
   rw[p9,pb,← map_add];congr 1;apply Lp.ext;filter_upwards [Lp.coeFn_add (Gs.toLp 2 vl) (Fs.toLp 2 vl),SchwartzMap.coeFn_toLp Gs 2 vl,SchwartzMap.coeFn_toLp Fs 2 vl,zN s (h0 hτ)] with x h1 h2 h3 h4;rw[h1,Pi.add_apply,h2,h3,h4,← hGs',← hFs'];dsimp only [G];push_cast;ring
  have hu:∀ τ:ℝ,MemLp (Gkj τ) 2 vl:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·exact (hg τ hτ).1
   ·rw[he τ hτ];exact MemLp.zero
  have hj:Integrable (λ τ=>‖q6 (Gkj τ)‖) vl:=by
   have u2:Integrable (λ τ=>(Icc a b).indicator (λ τ'=>‖zy k j (qG s τ')‖) τ) vl:=
    (iiIff mIcc).mpr
     (IntegrableOn.mono_set ((zy k j).integrable_comp (w4 s)) h0).norm
   refine (u2.add h9).mono' (q7 ho hu).norm.aestronglyMeasurable (oF λ τ=>?_);rw[rN (nN _)];dsimp only [Pi.add_apply]
   by_cases hτ:τ∈Icc a b
   ·rw[iM hτ]
    have heq:=(hg τ hτ).2;have ua:q6 (Gkj τ)=zy k j (qG s τ)-q6 (Fkj τ):=eq_sub_of_add_eq heq;rw[ua];exact nS _ _
   ·rw[he τ hτ,wt,nZ,iNM hτ,zero_add];exact nN _
  have hq:∀ τ∈Icc a b,Gkj τ=q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)):=λ τ hτ=>by
   obtain ⟨Gs,hGs'⟩:=h6 τ hτ;ext x;dsimp only [Gkj];have p2:h7 τ=(Gs:R3→ℂ):=by ext y;dsimp only [h7];rw[iM hτ,hGs']
   rw[p2,ww k j Gs x,hGs']
  have pj:∀ τ:ℝ,Integrable (λ x:R3=>‖Gkj τ x‖^(6/5:ℝ)) vl ∧(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ) ≤ (∫ z:R3,‖qV k z‖)^2 *(Icc a b).indicator (λ τ'=>(∫ x:R3,‖fderiv ℝ (G τ') x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) τ:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Gs,hGs'⟩:=h6 τ hτ
    let DGs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) Gs;have hf:(DGs:R3→ℂ)=λ y=>fderiv ℝ (G τ) y (e3 j):=by ext y;rw[hGs'];exact qi Gs j y
    have hY:=zO (by norm_num:(1:ℝ)<6/5) (zh k) (qC k)
     DGs.continuous (wg DGs)
    rw[hq τ hτ,iM hτ]
    have pf:(λ x:R3=>‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ)) = λ x=>‖∫ y:R3,qV k (x-y)*(DGs:R3→ℂ) y‖^(6/5:ℝ):=by
     ext x;dsimp only [q8];rw[hf]
    refine ⟨by rw[pf];exact hY.1,?_⟩;rw[pf];have pd:=rLP (iN λ _=>by positivity) hY.2 (by norm_num:(0:ℝ)≤5/3)
    rw[Real.mul_rpow (by positivity) (iN λ _=>by positivity),← rRM (iN λ _=>nN _),
     show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN] at pd
    simpa only [hf] using pd
   ·rw[he τ hτ,iNM hτ,mul_zero]
    have hz:(λ _:R3=>‖(0:ℂ)‖^(6/5:ℝ))=0:=by ext _;simp[rZR (by norm_num:(6/5:ℝ)≠0)]
    refine ⟨by simpa only [Pi.zero_apply,hz] using (integrable_zero R3 ℝ vl),?_⟩;simp[rZR (by norm_num:(6/5:ℝ)≠0),rZR (by norm_num:(5/3:ℝ)≠0)]
  have pg:Integrable (λ τ=>(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ)) vl:=by
   have pp:Integrable (λ τ=>(∫ z:R3,‖qV k z‖)^2 *(Icc a b).indicator (λ τ'=>(∫ x:R3,‖fderiv ℝ (G τ') x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) τ) vl:=
    ((iiIff mIcc).mpr (hGint j)).const_mul _
   have hsm:SMs (λ τ=>(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ)):=
    (((((cN.measurable.comp ho).pow_const (6/5:ℝ)).stronglyMeasurable).integral_prod_right').measurable.pow_const _).stronglyMeasurable
   exact pp.mono' hsm.aestronglyMeasurable (oF λ τ=>by
    rw[rN (rNN (iN λ _=>by positivity) _)];exact (pj τ).2)
  have ug:Integrable (λ τ=>q6 (Fkj τ)) vl:=
   h9.mono' (q7 p3 λ τ=>(hi τ).1).aestronglyMeasurable
    (oF λ _=>le_rfl)
  have ue:Integrable (λ τ=>q6 (Gkj τ)) vl:=
   hj.mono' (q7 ho hu).aestronglyMeasurable
    (oF λ _=>le_rfl)
  have p8:Integrable (λ τ=>q0 (-τ) (q6 (Fkj τ))) vl:=
   integrableOn_univ.mp (qh (E:=univ) ug.integrableOn)
  have p7:Integrable (λ τ=>q0 (-τ) (q6 (Gkj τ))) vl:=
   integrableOn_univ.mp (qh (E:=univ) ue.integrableOn)
  let w₁:ℝ → L2R3:=λ t=>q0 t (q0 (-a) (zy k j (wZ s a)));let w₂:ℝ → L2R3:=λ t=>q0 t (∫ τ in a..t,q0 (-τ) (q6 (Fkj τ)));let w₃:ℝ → L2R3:=λ t=>q0 t (∫ τ in a..t,q0 (-τ) (q6 (Gkj τ)));let v₁:ℝ→R3→ℂ:=λ t y=>⟪qX k y,w₁ t⟫_ℂ;let v₂:ℝ→R3→ℂ:=λ t y=>⟪qX k y,w₂ t⟫_ℂ;let v₃:ℝ→R3→ℂ:=λ t y=>⟪qX k y,w₃ t⟫_ℂ
  have hv₁_m:Msb (uncurry v₁):=
   (((qN k).comp cSnd).inner
    ((qZ _).comp cFst)).measurable
  have hv₂_m:Msb (uncurry v₂):=
   (((qN k).comp cSnd).inner
    ((wI (w5 p8 a)).comp cFst)).measurable
  have hv₃_m:Msb (uncurry v₃):=
   (((qN k).comp cSnd).inner
    ((wI (w5 p7 a)).comp cFst)).measurable
  have u0:∀ τ:ℝ,wX k (q6 (Fkj τ))=q6 (Fkj τ):=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Fs,hFs'⟩:=hFs τ hτ
    have hr:h8 τ=(Fs:R3→ℂ):=by ext y;dsimp only [h8];rw[iM hτ,hFs']
    have pc:Fkj τ=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (Fs:R3→ℂ) ξ):=by ext x;dsimp only [Fkj];rw[hr];exact qE k j Fs x
    have pb:q6 (Fkj τ)=zy k j (Fs.toLp 2 vl):=by
     apply Lp.ext;have h1:=qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) Fs;rw[← pc] at h1;exact (qm (hi τ).1).trans h1.symm
    rw[pb,qW]
   ·rw[hh τ hτ,wt,map_zero]
  have pz:∀ τ:ℝ,wX k (q6 (Gkj τ))=q6 (Gkj τ):=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Gs,hGs'⟩:=h6 τ hτ
    have p2:h7 τ=(Gs:R3→ℂ):=by ext y;dsimp only [h7];rw[iM hτ,hGs']
    have hx:Gkj τ=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (Gs:R3→ℂ) ξ):=by ext x;dsimp only [Gkj];rw[p2];exact qE k j Gs x
    have p9:q6 (Gkj τ)=zy k j (Gs.toLp 2 vl):=by
     apply Lp.ext;have h1:=qH (mD k j) (wd k j).aestronglyMeasurable (wK k j) Gs;rw[← hx] at h1;exact (qm (hu τ)).trans h1.symm
    rw[p9,qW]
   ·rw[he τ hτ,wt,map_zero]
  have hw₁_ae:∀ t∈Icc a b,((w₁ t:L2R3):R3→ℂ) =ᵐ[vl] v₁ t:=λ t _=>by
   have hP:wX k (w₁ t)=w₁ t:=by
    dsimp only [w₁,wX];rw[qp,qp];exact congr_arg _ (congr_arg _ (qW k j _))
   have h1:=qA k (w₁ t);rwa [hP] at h1
  have hw₂_eq:∀ t∈Icc a b,w₂ t=q0 t (∫ τ in Icc a t,q0 (-τ) (q6 (Fkj τ))):=λ t ht=>by
   dsimp only [w₂];rw[iIOL ht.1,setIntegral_congr_set Ioc_ae_eq_Icc]
  have hw₃_eq:∀ t∈Icc a b,w₃ t=q0 t (∫ τ in Icc a t,q0 (-τ) (q6 (Gkj τ))):=λ t ht=>by
   dsimp only [w₃];rw[iIOL ht.1,setIntegral_congr_set Ioc_ae_eq_Icc]
  have hw₂_ae:∀ t∈Icc a b,((q0 t (∫ τ in Icc a t,q0 (-τ) (q6 (Fkj τ))):L2R3):R3→ℂ) =ᵐ[vl] v₂ t:=λ t ht=>by
   rw[← hw₂_eq t ht]
   have hP:wX k (w₂ t)=w₂ t:=by
    rw[hw₂_eq t ht];dsimp only [wX];rw[qp,← (qR _ _ _).integral_comp_comm p8.integrableOn];congr 1;refine sICF mIcc λ τ _=>?_;rw[qp];exact congr_arg _ (u0 τ)
   have h1:=qA k (w₂ t);rwa [hP] at h1
  have hw₃_ae:∀ t∈Icc a b,((q0 t (∫ τ in Icc a t,q0 (-τ) (q6 (Gkj τ))):L2R3):R3→ℂ) =ᵐ[vl] v₃ t:=λ t ht=>by
   rw[← hw₃_eq t ht]
   have hP:wX k (w₃ t)=w₃ t:=by
    rw[hw₃_eq t ht];dsimp only [wX];rw[qp,← (qR _ _ _).integral_comp_comm p7.integrableOn];congr 1;refine sICF mIcc λ τ _=>?_;rw[qp];exact congr_arg _ (pz τ)
   have h1:=qA k (w₃ t);rwa [hP] at h1
  have uz:∀ t∈Icc a b,zy k j (wZ s t)=w₁ t-cI • w₂ t-cI • w₃ t:=λ t ht=>by
   have hd:=v5 s (h0 ⟨le_rfl,hab'⟩) (h0 ht) ht.1;have hTd:=congr_arg (zy k j) hd
   have pq:IgO (λ τ=>q0 (-τ) (qG s τ)) (Ioc a t) vl:=
    (qh (w4 s)).mono_set
     (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha (ht.2.trans hb)))
   rw[map_sub,map_smul,zy,qp,qp,← (qR _ _ _).integral_comp_comm pq] at hTd;have uy:q0 (t-a) (zy k j (wZ s a))=w₁ t:=by dsimp only [w₁];rw[z1,← sub_eq_add_neg]
   have hn:(∫ τ in Ioc a t,zy k j (q0 (-τ) (qG s τ))) = (∫ τ in Icc a t,q0 (-τ) (q6 (Fkj τ)))+(∫ τ in Icc a t,q0 (-τ) (q6 (Gkj τ))):=by
    rw[setIntegral_congr_set Ioc_ae_eq_Icc,← integral_add p8.integrableOn p7.integrableOn];refine sICF mIcc λ τ hτ=>?_;have hτ_ab:τ∈Icc a b:=⟨hτ.1,hτ.2.trans ht.2⟩;dsimp only [zy];rw[qp,← map_add];congr 1;rw[add_comm];exact (hg τ hτ_ab).2.symm
   change zy k j (wZ s t)=q0 (t-a) (zy k j (wZ s a)) -
    cI • q0 t (∫ τ in Ioc a t,zy k j (q0 (-τ) (qG s τ))) at hTd
   rw[uy,hn,map_add,smul_add,← hw₂_eq t ht,← hw₃_eq t ht] at hTd;rw[hTd];abel
  have uk:∀ t∈Icc a b,eR ((∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ)) ≤
    eR 9 *((∫⁻ y:R3,eR (‖v₁ t y‖^6))^(1/3:ℝ) +(∫⁻ y:R3,eR (‖v₂ t y‖^6))^(1/3:ℝ) +(∫⁻ y:R3,eR (‖v₃ t y‖^6))^(1/3:ℝ)):=λ t ht=>by
   have uq:(λ y=>fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)) =ᵐ[vl]
     λ y=>v₁ t y-cI*v₂ t y-cI*v₃ t y:=by
    have hP:=qA k (zy k j (wZ s t));rw[qW] at hP;refine (p6 k j t ht).symm.trans (hP.trans (oF λ y=>?_));dsimp only [v₁,v₂,v₃];rw[uz t ht,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right]
   have um:Integrable (λ y:R3=>‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6) vl:=by
    obtain ⟨fs,hfs⟩:=s.schwartz t (h0 ht);let gS:SW R3 ℂ:=𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ψScaledS k:R3→ℂ) (𝓕 fs));let DgS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) gS
    have v2:(DgS:R3→ℂ)=λ y=>fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
      ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j):=by
     ext y
     have h1:(DgS:R3→ℂ) y=fderiv ℝ (gS:R3→ℂ) y (e3 j):=
      qi gS j y
     rw[h1]
     have h2:(gS:R3→ℂ)=λ x=>𝓕⁻ (λ ξ =>
       ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x:=by
      ext x;dsimp only [gS];rw[congrFun (SchwartzMap.fourierInv_coe _) x];refine congr_arg (λ f:R3→ℂ=>𝓕⁻ f x) (funext λ ξ=>?_)
      rw[SchwartzMap.smulLeftCLM_apply_apply (ψScaledS k).hasTemperateGrowth,sEM,
       congrFun (sFC fs) ξ,hfs,← ψBump_eq_diff k ξ];rfl
     rw[h2]
    have uj:(λ y:R3=>‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
      ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6) =
      λ y=>‖(DgS:R3→ℂ) y‖^6:=by ext y;rw[v2]
    rw[uj];obtain ⟨C0,hC0⟩:=DgS.decay' 0 0;refine ((DgS.memLp 2 vl).norm.integrable_sq.const_mul ((max C0 0)^4)).mono' (DgS.continuous.norm.pow 6).aestronglyMeasurable (oF λ y=>?_);rw[rN (by positivity)]
    have hc:‖(DgS:R3→ℂ) y‖ ≤ max C0 0:=by
     have h:=hC0 y;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (lML _ _)
    calc
     ‖(DgS:R3→ℂ) y‖^6=‖(DgS:R3→ℂ) y‖^4*‖(DgS:R3→ℂ) y‖^2:=by ring
     _≤(max C0 0)^4*‖(DgS:R3→ℂ) y‖^2:=
       mR (pLP (nN _) hc 4) (sN _)
   rw[← eRp (iN λ _=>by positivity) (by norm_num),eFi um (oF λ _=>by positivity)]
   exact ve (((((qN k).inner cC).norm.pow 6).measurable).ennreal_ofReal.aemeasurable) (((((qN k).inner cC).norm.pow 6).measurable).ennreal_ofReal.aemeasurable)
    uq
  have ps:∀ (w:ℝ→R3→ℂ),Msb (uncurry w) → Msb (λ t:ℝ=>(∫⁻ y:R3,eR (‖w t y‖^6))^(1/3:ℝ)):=λ w hw =>
   (Measurable.lintegral_prod_right' (f:=λ p:ℝ × R3=>eR (‖w p.1 p.2‖^6))
    (eOR.measurable.comp ((cN.measurable.comp hw).pow_const 6))).pow_const _
  have hS1:=hHom a b hab' (q0 (-a) (zy k j (wZ s a))) v₁ hv₁_m hw₁_ae;have hS2:=hRet a b hab' Fkj v₂ p3 hh (λ τ=>(hi τ).1) h9 (λ τ=>(pa τ).1) p4 hv₂_m hw₂_ae;have hS3:=hRet a b hab' Gkj v₃ ho he hu hj (λ τ=>(pj τ).1) pg hv₃_m hw₃_ae
  have ur:∫ τ in Icc a b,(∫ x:R3,‖Fkj τ x‖^(6/5:ℝ))^(5/3:ℝ) ≤ ((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2):=by
   rw[← iCM];refine sIM p4.integrableOn (hFint.const_mul _) mIcc λ τ hτ=>?_;have h:=(pa τ).2;rwa [iM hτ] at h
  have pk:∫ τ in Icc a b,(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ) =
    ∫ τ in Icc a b,(∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ):=
   sICF mIcc λ τ hτ=>by rw[hq τ hτ]
  have pe:∫⁻ t in Icc a b,eR ((∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ)) ≤
    eR (9*(C_H*‖zy k j (wZ s a)‖^2 +C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) +C_R*∫ τ in Icc a b,(∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ))):=by
   calc
    _≤∫⁻ t in Icc a b,eR 9 *
       ((∫⁻ y:R3,eR (‖v₁ t y‖^6))^(1/3:ℝ) +
       (∫⁻ y:R3,eR (‖v₂ t y‖^6))^(1/3:ℝ) +
       (∫⁻ y:R3,eR (‖v₃ t y‖^6))^(1/3:ℝ)):=
      sLM mIcc uk
    _=eR 9 *
       ((∫⁻ t in Icc a b,(∫⁻ y:R3,eR (‖v₁ t y‖^6))^(1/3:ℝ)) +
       (∫⁻ t in Icc a b,(∫⁻ y:R3,eR (‖v₂ t y‖^6))^(1/3:ℝ)) +
       (∫⁻ t in Icc a b,(∫⁻ y:R3,eR (‖v₃ t y‖^6))^(1/3:ℝ))):=by
      rw[lCM _ _ eNt,
       lintegral_add_left (f:=λ t=>(∫⁻ y:R3,eR (‖v₁ t y‖^6))^(1/3:ℝ) +
        (∫⁻ y:R3,eR (‖v₂ t y‖^6))^(1/3:ℝ)) ((ps v₁ hv₁_m).add (ps v₂ hv₂_m)),
       lintegral_add_left (ps v₁ hv₁_m)]
    _≤eR 9 *
       (eR (C_H*‖q0 (-a) (zy k j (wZ s a))‖^2) +
       eR (C_R*∫ τ in Icc a b,(∫ x:R3,‖Fkj τ x‖^(6/5:ℝ))^(5/3:ℝ)) +
       eR (C_R*∫ τ in Icc a b,(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ))):=
      mul_le_mul' le_rfl (add_le_add (add_le_add hS1 hS2) hS3)
    _≤_:=by
      rw[(q0 (-a)).norm_map,pk,
       ← eRa (by positivity) (mN hCR.le (sIN mIcc λ _ _=>by positivity)),
       ← eRa (add_nonneg (by positivity) (mN hCR.le (sIN mIcc λ _ _=>by positivity)))
        (mN hCR.le (sIN mIcc λ _ _=>by positivity)),
       ← eRm (by norm_num)]
      refine eRl ?_
      have us:=mL ur hCR.le
      nlinarith only [us]
  rw[← eFi (pr k j) (oF λ _=>rNN (iN λ _=>by positivity) _)] at pe
  exact (ENNReal.ofReal_le_ofReal_iff (mN (by norm_num) (add_nonneg (add_nonneg (by positivity) (mN (mN (by positivity) (rNN (iN λ _=>by positivity) _)) (sIN mIcc λ _ _=>sN _))) (mN hCR.le (sIN mIcc λ _ _=>by positivity))))).mp pe
 have u9:∑ k∈S,∑ j:Fin 3,C_H*‖zy k j (wZ s a)‖^2≤4*C_H*NLSCritical.energy (s.u 0):=by
  have hE:=zu s (h0 ⟨le_rfl,hab'⟩) S;rw[hE_cons a (h0 ⟨le_rfl,hab'⟩)] at hE
  have uc:∑ k∈S,∑ j:Fin 3,C_H*‖zy k j (wZ s a)‖^2 =
    C_H*∑ k∈S,∑ j:Fin 3,‖zy k j (wZ s a)‖^2:=by
   rw[fMS];refine fSC rfl λ k _=>(fMS _ _ _).symm
  rw[uc];nlinarith only [hE,hCH]
 have u8:∑ k∈S,∑ j:Fin 3,C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) ≤
   6*C_R*(p5+1)*((2:ℝ)^n)^3*(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2):=by
  have un:∑ k∈S,((2:ℝ)^k)^3≤2*((2:ℝ)^n)^3:=by
   have ua:∀ k∈S,((2:ℝ)^k)^3=((2:ℝ)^n)^3*((1/8:ℝ))^(n-k).toNat:=λ k hk=>by
    have hkn:k≤n:=hSn k hk;have uw:k=n-((n-k).toNat:ℤ):=by omega
    conv_lhs=>rw[uw]
    rw[zpow_sub₀ (by norm_num:(2:ℝ)≠0),div_pow,div_eq_mul_inv,zpow_natCast,one_div,inv_pow,show (8:ℝ)=(2:ℝ)^3 by norm_num,← pow_mul,← pow_mul,mul_comm 3]
   rw[fSC rfl ua,← fMS]
   have ux:Set.InjOn (λ k:ℤ=>(n-k).toNat) (S:Set ℤ):=λ a ha b hb hab=>by
    have ha':a≤n:=hSn a ha;have hb':b≤n:=hSn b hb;dsimp only at hab;omega
   rw[← Finset.sum_image (f:=λ m:ℕ=>((1/8:ℝ))^m) ux];set T:Finset ℕ:=S.image λ k=>(n-k).toNat
   obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=
    ⟨T.sup id+1,λ m hm=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm))⟩
   have pw:∑ m∈T,((1/8:ℝ))^m≤2:=by
    calc
     ∑ m∈T,((1/8:ℝ))^m≤∑ m∈Finset.range N,((1/8:ℝ))^m:=
       fSLS hN λ _ _ _=>by positivity
     _=(((1/8:ℝ))^N-1)/((1/8:ℝ)-1):=geom_sum_eq (by norm_num) N
     _=(1-((1/8:ℝ))^N)/(7/8:ℝ):=by ring
     _≤1/(7/8:ℝ):=dLD (by linarith [pNN (by norm_num:(0:ℝ)≤1/8) N]) (by norm_num)
     _≤2:=by norm_num
   nlinarith only [pw,show (0:ℝ)<((2:ℝ)^n)^3 by positivity]
  have uc:∑ k∈S,∑ j:Fin 3,C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) =
    C_R*p5*(∑ k∈S,((2:ℝ)^k)^3)*(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2):=by
   dsimp only [p5];rw[fMS,Finset.sum_mul];refine fSC rfl λ k _=>?_;rw[fMS,Finset.sum_mul,Finset.sum_mul];refine fSC rfl λ j _=>by ring
  rw[uc];have uf:0≤∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2:=sIN mIcc λ _ _=>sN _
  have h1:C_R*p5*(∑ k∈S,((2:ℝ)^k)^3)≤6*C_R*(p5+1)*((2:ℝ)^n)^3:=by
   have h2:=mL un (mN hCR.le u3);have h3:(0:ℝ)<((2:ℝ)^n)^3:=by positivity
   have h4:0≤C_R*((2:ℝ)^n)^3:=by positivity
   have h5:0≤C_R*p5*((2:ℝ)^n)^3:=by positivity
   nlinarith only [h2,h4,h5]
  exact mR h1 uf
 have u7:∑ k∈S,∑ j:Fin 3,C_R*∫ τ in Icc a b,(∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ) ≤
   C_R*C_LP^2*∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
  rw[Finset.sum_comm,fMS];refine fSL λ j _=>?_;rw[← fMS,mul_assoc];refine mL ?_ hCR.le
  have po:∀ k∈S,IgO (λ τ =>
    (∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ)) (Icc a b) vl:=by
   intro k _;let h7:ℝ→R3→ℂ:=λ τ y=>(Icc a b).indicator (λ τ'=>G τ' y) τ;let Gkj:ℝ→R3→ℂ:=λ τ x=>∫ y:R3,wW k j (x-y)*h7 τ y
   have p1:Msb (uncurry h7):=by
    have heq:uncurry h7=(Icc a b ×ˢ univ).indicator (uncurry G):=by ext ⟨τ,y⟩;by_cases hτ:τ∈Icc a b <;> simp[h7,hτ]
    rw[heq];exact qB (mIcc.prod MeasurableSet.univ) hGc
   have ho:Msb (uncurry Gkj):=
    ((((wi k j).comp (cFst.snd.sub cSnd)).stronglyMeasurable).mul
     (p1.stronglyMeasurable.comp_measurable (mFst.fst.prodMk mSnd))).integral_prod_right'.measurable
   have hsm:SMs (λ τ=>(∫ x:R3,‖Gkj τ x‖^(6/5:ℝ))^(5/3:ℝ)):=
    (((((cN.measurable.comp ho).pow_const (6/5:ℝ)).stronglyMeasurable).integral_prod_right').measurable.pow_const _).stronglyMeasurable
   have ud:∀ τ∈Icc a b,Gkj τ=q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)):=λ τ hτ=>by
    obtain ⟨Gs,hGs'⟩:=h6 τ hτ;ext x;dsimp only [Gkj];have p2:h7 τ=(Gs:R3→ℂ):=by ext y;dsimp only [h7];rw[iM hτ,hGs']
    rw[p2,ww k j Gs x,hGs']
   refine ((hGint j).const_mul ((∫ z:R3,‖qV k z‖)^2)).mono' (hsm.aestronglyMeasurable.restrict.congr (aRoM mIcc λ τ hτ=>by dsimp only;rw[ud τ hτ])) (aRoM mIcc λ τ hτ=>?_)
   rw[rN (rNN (iN λ _=>by positivity) _)]
   obtain ⟨Gs,hGs'⟩:=h6 τ hτ;let DGs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) Gs;have hf:(DGs:R3→ℂ)=λ y=>fderiv ℝ (G τ) y (e3 j):=by ext y;rw[hGs'];exact qi Gs j y
   have hY:=zO (by norm_num:(1:ℝ)<6/5) (zh k) (qC k)
    DGs.continuous (wg DGs)
   have pd:=rLP (iN λ _=>by positivity) hY.2 (by norm_num:(0:ℝ)≤5/3)
   rw[Real.mul_rpow (by positivity) (iN λ _=>by positivity),← rRM (iN λ _=>nN _),
    show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN] at pd
   simpa only [q8,hf,G,e3] using pd
  rw[← intFS S po,← iCM];refine sIM (iFS S po) ((hGint j).const_mul _) mIcc λ τ hτ=>?_;obtain ⟨Gs,hGs'⟩:=h6 τ hτ;let DGs:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) Gs;have hf:(DGs:R3→ℂ)=λ y=>fderiv ℝ (G τ) y (e3 j):=by ext y;rw[hGs'];exact qi Gs j y
  have hlp:=hLP S DGs;have hsq:=pLP (rNN (fSN λ _ _=>rNN (iN λ _=>by positivity) _) _) hlp 2
  have hL:((∑ k∈S,(∫ x:R3,‖q8 k (DGs:R3→ℂ) x‖^(6/5:ℝ))^(5/3:ℝ))^(1/2:ℝ))^2 =
    ∑ k∈S,(∫ x:R3,‖q8 k (DGs:R3→ℂ) x‖^(6/5:ℝ))^(5/3:ℝ):=by
   rw[← rRN,← rRM (fSN λ _ _=>rNN (iN λ _=>by positivity) _),
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
  have hR:(C_LP*(∫ x:R3,‖(DGs:R3→ℂ) x‖^(6/5:ℝ))^(5/6:ℝ))^2 =
    C_LP^2*(∫ x:R3,‖(DGs:R3→ℂ) x‖^(6/5:ℝ))^(5/3:ℝ):=by
   rw[mul_pow,← rRN ((∫ x:R3,‖(DGs:R3→ℂ) x‖^(6/5:ℝ))^(5/6:ℝ)) 2,← rRM (iN λ _=>by positivity),
    show (5/6:ℝ)*(2:ℕ)=5/3 by norm_num]
  rw[hL,hR] at hsq;simpa only [hf,G] using hsq
 calc
  ∑ k∈S,∑ j:Fin 3,∫ t in Icc a b,
    (∫ y:R3,‖fderiv ℝ (λ x=>𝓕⁻ (λ ξ =>
     ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:ℝ)
   ≤ ∑ k∈S,∑ j:Fin 3,9*(C_H*‖zy k j (wZ s a)‖^2 +
     C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *
      (∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) +
     C_R*∫ τ in Icc a b,
      (∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ)):=
    fSL λ k _=>fSL λ j _=>ub k j
  _=9*((∑ k∈S,∑ j:Fin 3,C_H*‖zy k j (wZ s a)‖^2) +
     (∑ k∈S,∑ j:Fin 3,C_R*((2:ℝ)^k)^3*(∫ z:R3,‖(wH j:R3→ℂ) z‖^(6/5:ℝ))^(5/3:ℝ) *
      (∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2)) +
     (∑ k∈S,∑ j:Fin 3,C_R*∫ τ in Icc a b,
      (∫ x:R3,‖q8 k (λ y=>fderiv ℝ (G τ) y (e3 j)) x‖^(6/5:ℝ))^(5/3:ℝ))):=by
    rw[mul_add,mul_add,fMS,fMS,fMS,
     ← fSA,← fSA]
    refine fSC rfl λ k _=>?_
    rw[fMS,fMS,fMS,
     ← fSA,← fSA]
    exact fSC rfl λ j _=>by ring
  _≤9*(4*C_H*NLSCritical.energy (s.u 0) +
     6*C_R*(p5+1)*((2:ℝ)^n)^3*(∫ τ in Icc a b,(∫ x:R3,‖F τ x‖)^2) +
     C_R*C_LP^2*∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=
    mL (add_le_add (add_le_add u9 u8) u7) (by norm_num)
  _≤C_S*(NLSCritical.energy (s.u 0) +
     ((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +
     ∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
    have v1:0≤NLSCritical.energy (s.u 0):=by
     rw[NLSCritical.energy]
     exact iN λ x=>add_nonneg (mN (by norm_num) (fSN λ _ _=>sN _)) (by positivity)
    have uf:0≤((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2:=
     mN (by positivity) (sIN mIcc λ _ _=>sN _)
    have v0:0≤∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=
     fSN λ _ _=>sIN mIcc λ _ _=>by positivity
    have h1:9*(4*C_H)≤C_S:=mL (lML _ _) (by norm_num)
    have h2:9*(6*C_R*(p5+1))≤C_S:=
     mL ((lML _ _).trans (lMR _ _)) (by norm_num)
    have h3:9*(C_R*C_LP^2)≤C_S:=
     mL ((lMR _ _).trans (lMR _ _)) (by norm_num)
    nlinarith only [v1,uf,v0,h1,h2,h3]
end
end OMA.KV_LTS_H1

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.KV_LTS_H1.besov_endpoint_strichartz
