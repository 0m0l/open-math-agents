import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2`
(Killip-Visan 2012, Proposition 3.1: maximal Strichartz estimate at `q = 8`).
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
lemma eRoN {n:ℕ} [n.AtLeastTwo]:eR (OfNat.ofNat n)=OfNat.ofNat n:=ENNReal.ofReal_ofNat n
lemma eRcn {p:NNReal}:eR (p:ℝ)=(p:ℝ≥0∞):=ENNReal.ofReal_coe_nnreal
lemma vIoo {a b:ℝ}:vl (Set.Ioo a b)=eR (b-a):=Real.volume_Ioo
lemma eRle {a b:ℝ} (h:0≤b):eR a≤eR b↔a≤b:=ENNReal.ofReal_le_ofReal_iff h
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
def q4 (t:ℝ) (ξ:R3):ℂ:=
 Complex.exp ((-(4*π^2*t*‖ξ‖^2):ℝ)*cI)
lemma qd (t:ℝ) (ξ:R3):‖q4 t ξ‖=1:=by
 unfold q4;exact Complex.norm_exp_ofReal_mul_I _
lemma qx (t:ℝ):Msb (q4 t):=by
 unfold q4;exact cCE.measurable.comp ((cOR.measurable.comp ((mC.mul (cN.measurable.pow_const 2)).neg)).mul mC)
lemma qc (t:ℝ):Continuous (q4 t):=by
 unfold q4;exact cCE.comp ((cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC)
lemma v4 (ξ:R3):q4 0 ξ=1:=by simp[q4]
lemma ve (t s:ℝ) (ξ:R3):
  q4 (t+s) ξ=q4 t ξ*q4 s ξ:=by
 simp only[q4,← Complex.exp_add];congr 1;push_cast;ring
lemma v7 (t:ℝ) (ξ:R3):
  sR (q4 t ξ)=q4 (-t) ξ:=by
 simp only[q4,← Complex.exp_conj];congr 1;simp only[map_mul,cCjR,Complex.conj_I];push_cast;ring
lemma qr (t:ℝ) (g:L2R3):
  MemLp (λ ξ=>q4 t ξ*(g:R3→ℂ) ξ) 2 vl:=by
 refine (lpM g).mono ?_ ?_
 ·exact (qx t).aestronglyMeasurable.mul (lpA g)
 ·exact oF λ ξ=>by rw[nM,qd,one_mul]
def qb (t:ℝ):L2R3 →ₗᵢ[ℂ] L2R3 where
 toFun g:=(qr t g).toLp (λ ξ=>q4 t ξ*(g:R3→ℂ) ξ)
 map_add' g₁ g₂:=by
  apply Lp.ext;filter_upwards [(qr t (g₁+g₂)).coeFn_toLp,(qr t g₁).coeFn_toLp,(qr t g₂).coeFn_toLp,Lp.coeFn_add g₁ g₂,Lp.coeFn_add ((qr t g₁).toLp _) ((qr t g₂).toLp _)] with ξ h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
 map_smul' c g:=by
  apply Lp.ext;filter_upwards [(qr t (c • g)).coeFn_toLp,(qr t g).coeFn_toLp,Lp.coeFn_smul c g,Lp.coeFn_smul c ((qr t g).toLp _)] with ξ h1 h2 h3 h4;rw[h1,RingHom.id_apply,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring
 norm_map' g:=by
  simp only[lpN,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (eCA (qr t g).coeFn_toLp).trans ?_;refine eLpNorm_congr_norm_ae (oF λ ξ=>?_);rw[nM,qd,one_mul]
lemma qj (t:ℝ) (g:L2R3):
  (qb t g:R3→ℂ) =ᵐ[vl] λ ξ=>q4 t ξ*(g:R3→ℂ) ξ:=
 (qr t g).coeFn_toLp
lemma zN (g:L2R3):qb 0 g=g:=by
 apply Lp.ext;filter_upwards [qj 0 g] with ξ hξ;rw[hξ,v4,one_mul]
lemma zO (t s:ℝ) (g:L2R3):
  qb t (qb s g)=qb (t+s) g:=by
 apply Lp.ext;filter_upwards [qj t (qb s g),qj s g,qj (t+s) g] with ξ h1 h2 h3;rw[h1,h2,h3,ve,mul_assoc]
lemma zI (t:ℝ) (g₁ g₂:L2R3):
  inner ℂ (qb t g₁) g₂=inner ℂ g₁ (qb (-t) g₂):=by
 rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [qj t g₁,qj (-t) g₂] with ξ h1 h2;rw[h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,v7];ring
def q1 (t:ℝ):L2R3 →ₗᵢ[ℂ] L2R3:=
 ((FT).symm.toLinearIsometry.comp (qb t)).comp
  (FT).toLinearIsometry
lemma vj (f:L2R3):q1 0 f=f:=by simp[q1,zN]
lemma ww (t s:ℝ) (f:L2R3):
  q1 t (q1 s f)=q1 (t+s) f:=by
 simp[q1,zO]
lemma w4 (t:ℝ) (f g:L2R3):
  inner ℂ (q1 t f) g=inner ℂ f (q1 (-t) g):=by
 have h1:q1 t f=(FT).symm (qb t (FT f)):=rfl;have h2:q1 (-t) g=(FT).symm (qb (-t) (FT g)):=rfl;rw[h1,h2,← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,zI,← (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def wJ (t:ℝ) (f:R3→ℂ):R3→ℂ:=
 if h:MemLp f 2 vl then (q1 t (h.toLp f):R3→ℂ) else 0
lemma w5 (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 vl):
  wJ t f=(q1 t (hf.toLp f):R3→ℂ):=by
 simp[wJ,hf]
lemma zu (t:ℝ) {f:R3→ℂ} (hf:MemLp f 2 vl):
  ∫⁻ x,eR (‖wJ t f x‖^2)=∫⁻ x,eR (‖f x‖^2):=by
 rw[w5 t hf];have h0:‖q1 t (hf.toLp f)‖=‖hf.toLp f‖:=(q1 t).norm_map _
 have hsq:∀ g:L2R3,∫⁻ x,eR (‖(g:R3→ℂ) x‖^2) = eR (‖g‖^2):=λ g=>by
  have he:=lpN g
  have h2:eLpNorm (g:R3→ℂ) 2 vl = (∫⁻ x,eR (‖(g:R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  have h1:eLpNorm (g:R3→ℂ) 2 vl≠⊤:=Lp.eLpNorm_ne_top g;rw[he,eRpw ENNReal.toReal_nonneg,eRt h1,h2,← eRnc,← eRM'];norm_num
 rw[hsq,h0,← hsq];refine lCA ?_;filter_upwards [hf.coeFn_toLp] with x hx;rw[hx]
lemma qa (r:ℝ):‖(fC r:ℂ)‖=1:=
 mem_sphere_zero_iff_norm.mp (fC r).2
lemma qy {f:R3→ℂ} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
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
     simp[Circle.smul_def,qa]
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
   refine hf.mono' hm (oF λ ⟨x,ξ⟩=>?_);simp[uncurry,Circle.smul_def,qa,mul_comm]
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
lemma qk {g:R3→ℂ} (hg1:Integrable g vl) (hg2:MemLp g 2 vl):
  (((FT).symm (hg2.toLp g):L2R3):R3→ℂ) =ᵐ[vl] 𝓕⁻ g:=by
 have h0:Continuous (𝓕⁻ g):=VectorFourier.fourierIntegral_continuous
  cfC (innerSL ℝ).continuous₂.neg hg1
 have ha:∀ x,‖𝓕⁻ g x‖≤∫ ξ,‖g ξ‖:=λ x=>by
  rw[fIv];refine (nIL _).trans_eq ?_;refine iCA (oF λ ξ=>?_);simp[Circle.smul_def,qa]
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
   refine hf.mono' hm (oF λ ⟨ξ,x⟩=>?_);simp[uncurry,Circle.smul_def,qa,mul_comm]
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
lemma zB {t:ℝ} (ht:t≠0) {f:R3→ℂ}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  (q1 t (hf2.toLp f):R3→ℂ) =ᵐ[vl]
   λ x=>((π:ℂ)/(((4*π^2:ℝ):ℂ)*((t:ℂ)*cI)))^((3:ℂ)/2) *∫ y:R3,Complex.exp (cI*((‖x-y‖^2:ℝ):ℂ)/((4*t:ℝ):ℂ))*f y:=by
 have hz:((FT (hf2.toLp f):L2R3):R3→ℂ) =ᵐ[vl] 𝓕 f:=
  qy hf1 hf2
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
     dsimp only;rw[cSmd,nM,qa,one_mul])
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
   rw[heq];refine ((hp n).norm.mul_prod hf1.norm).mono' (hc1.aestronglyMeasurable.mul hf1.aestronglyMeasurable.comp_snd) (oF λ ⟨ξ,y⟩=>by simp[Circle.smul_def,qa])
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
 have hb:Tendsto (λ n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop (𝓝 (q1 t (hf2.toLp f))):=by
  change Tendsto (λ n:ℕ=>(FT).symm ((hg2 n).toLp (g n))) atTop
   (𝓝 ((FT).symm (qb t (FT (hf2.toLp f)))))
  refine ((FT).symm.continuous.tendsto _).comp ?_;rw[tendsto_iff_norm_sub_tendsto_zero]
  have hm:∀ n:ℕ,‖(hg2 n).toLp (g n)-qb t (FT (hf2.toLp f))‖^2 =
    ∫ ξ,‖(m n ξ - q4 t ξ)*𝓕 f ξ‖^2:=λ n=>by
   have hg:(((hg2 n).toLp (g n)-qb t (FT (hf2.toLp f)):L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>(m n ξ - q4 t ξ)*𝓕 f ξ:=by
    filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _,(hg2 n).coeFn_toLp,qj t _,hz] with ξ h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4];dsimp only [g];ring
   have ho:=(lpM ((hg2 n).toLp (g n)-qb t (FT (hf2.toLp f)))).ae_eq hg
   have h2:eLpNorm (((hg2 n).toLp (g n)-qb t (FT (hf2.toLp f)):L2R3):R3→ℂ) 2 vl = (∫⁻ ξ,eR (‖(m n ξ - q4 t ξ)*𝓕 f ξ‖^2))^(1/2:ℝ):=by
    rw[eCA hg,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>by rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi ho.norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have p2:Tendsto (λ n:ℕ=>∫ ξ,‖(m n ξ - q4 t ξ)*𝓕 f ξ‖^2) atTop (𝓝 0):=by
   rw[show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
   refine tDOM (λ ξ=>4*‖𝓕 f ξ‖^2) (λ n=>(((h5 n).sub (qc t)).mul h8).norm.pow 2 |>.aestronglyMeasurable) (p0.norm.integrable_sq.const_mul 4) (λ n=>oF λ ξ=>by
     rw[rN (sN _),nM,mul_pow];have hle:‖m n ξ - q4 t ξ‖≤2:=(nS _ _).trans (by linarith [h6 n ξ,qd t ξ]);exact mR (by nlinarith only [hle,nN (m n ξ - q4 t ξ)]) (sN _))
    (oF λ ξ=>by
     have pa:Tendsto (λ n:ℕ=>m n ξ) atTop (𝓝 (q4 t ξ)):=by
      have h:=(cCE.tendsto _).comp ((he.neg).mul_const ((‖ξ‖:ℂ)^2));have p6:Complex.exp (-b0*((‖ξ‖:ℂ)^2))=q4 t ξ:=by unfold q4;dsimp only [b0];congr 1;push_cast;ring
      rw[p6] at h;exact h
     simpa using ((pa.sub (tendsto_const_nhds (x:=q4 t ξ))).mul_const (𝓕 f ξ)).norm.pow 2)
  have p9:=(Real.continuous_sqrt.tendsto 0).comp p2;rw[Real.sqrt_zero] at p9;exact p9.congr λ n=>by dsimp only [Function.comp_apply];rw[← hm n,rSqS (nN _)]
 have p1:TendstoInMeasure vl (λ n:ℕ=>(((FT).symm ((hg2 n).toLp (g n)):L2R3):R3→ℂ))
   atTop ((q1 t (hf2.toLp f):L2R3):R3→ℂ):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have h2:=(eOR.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hb);rw[eRz] at h2
  exact h2.congr λ n=>by
   dsimp only [Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨φ,hφ_mono,hφ_ae⟩:=p1.exists_seq_tendsto_ae
 have hj:∀ᵐ x,∀ n:ℕ,(((FT).symm ((hg2 (φ n)).toLp (g (φ n))):L2R3):R3→ℂ) x=𝓕⁻ (g (φ n)) x:=
  ae_all_iff.mpr λ n=>qk (hg1 (φ n)) (hg2 (φ n))
 filter_upwards [hφ_ae,hj] with x hx_lim hx_eq
 have hx1:Tendsto (λ n=>𝓕⁻ (g (φ n)) x) atTop (𝓝 (((q1 t (hf2.toLp f):L2R3):R3→ℂ) x)):=
  hx_lim.congr λ n=>hx_eq n
 exact tendsto_nhds_unique hx1 ((hd x).comp hφ_mono.tendsto_atTop)
lemma wl {t:ℝ} (ht:t≠0) {f:R3→ℂ}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  ∀ᵐ x,‖wJ t f x‖≤(4*π*|t|)^(-(3/2:ℝ))*∫ y,‖f y‖:=by
 rw[w5 t hf2];have h2:=zB ht hf1 hf2;set z0:ℂ:=(π:ℂ)/((4*π^2:ℝ)*((t:ℂ)*cI))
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
private lemma qT (f:L2R3):MemLp (λ x=>sR ((f:R3→ℂ) x)) 2 vl:=
 (lpM f).norm.mono' (cCC.comp_aestronglyMeasurable (lpM f).aestronglyMeasurable)
  (oF λ x=>by simp)
def wv:L2R3 →L[ℝ] L2R3:=
 LinearMap.mkContinuous
  {toFun:=λ f=>(qT f).toLp (λ x=>sR ((f:R3→ℂ) x))
   map_add':=λ f g=>by
    apply Lp.ext;filter_upwards [(qT (f+g)).coeFn_toLp,(qT f).coeFn_toLp,(qT g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qT f).toLp _) ((qT g).toLp _)] with x h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,map_add]
   map_smul':=λ r f=>by
    apply Lp.ext;filter_upwards [(qT (r • f)).coeFn_toLp,(qT f).coeFn_toLp,Lp.coeFn_smul r f,Lp.coeFn_smul r ((qT f).toLp _)] with x h1 h2 h3 h4;simp only[RingHom.id_apply] at h4 ⊢;rw[h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,cCjR] }
  1
  (λ f=>by
   dsimp only [LinearMap.coe_mk,AddHom.coe_mk];rw[one_mul,lpN,lpN];refine le_of_eq (congr_arg ENNReal.toReal ?_);rw[eCA (qT f).coeFn_toLp];exact eLpNorm_congr_norm_ae (oF λ x=>nCj _))
lemma wh (f:L2R3):
  ((wv f:L2R3):R3→ℂ) =ᵐ[vl] λ x=>sR ((f:R3→ℂ) x):=
 (qT f).coeFn_toLp
lemma zj (f:L2R3):‖wv f‖=‖f‖:=by
 rw[lpN,lpN];congr 1;rw[eCA (wh f)];exact eLpNorm_congr_norm_ae (oF λ x=>nCj _)
lemma vs (f g:L2R3):⟪wv f,wv g⟫_ℂ=⟪g,f⟫_ℂ:=by
 rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [wh f,wh g] with x hf hg;rw[hf,hg,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,mul_comm]
lemma zt (t:ℝ) (f:L2R3):wv (q1 t f)=q1 (-t) (wv f):=by
 have h6:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (vl:Measure R3)):=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hc1:Continuous (λ w:L2R3=>wv (q1 t w)):=
  wv.continuous.comp (q1 t).continuous
 have hc2:Continuous (λ w:L2R3=>q1 (-t) (wv w)):=
  (q1 (-t)).continuous.comp wv.continuous
 refine congrFun (h6.equalizer hc1 hc2 (funext λ ψ=>?_)) f;dsimp only [Function.comp_apply,SchwartzMap.toLpCLM_apply];let ψc:R3→ℂ:=λ x=>sR ((ψ:R3→ℂ) x)
 have hψc1:Integrable ψc vl:=
  ψ.integrable.norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF λ x=>by simp[ψc])
 have hψc2:MemLp ψc 2 vl:=
  (ψ.memLp 2 vl).norm.mono' (cCC.comp ψ.continuous).aestronglyMeasurable
   (oF λ x=>by simp[ψc])
 have h0:wv (ψ.toLp 2 vl)=hψc2.toLp ψc:=by
  apply Lp.ext;filter_upwards [wh (ψ.toLp 2 vl),ψ.coeFn_toLp 2 vl,hψc2.coeFn_toLp] with x h1 h2 h3;rw[h1,h2,h3]
 have hFψc:∀ ξ:R3,𝓕 ψc ξ=sR (𝓕 (ψ:R3→ℂ) (-ξ)):=λ ξ=>by
  rw[Real.fourier_eq,Real.fourier_eq,← integral_conj];refine iCA (oF λ x=>?_);dsimp only [ψc];rw[Circle.smul_def,cSmd,sEM,map_mul,fCa,fCa,← Complex.exp_conj];congr 2;rw[inner_neg_right,neg_neg,map_mul,cCjR,Complex.conj_I];push_cast;ring
 have hF1:Integrable (λ ξ:R3=>q4 t ξ*𝓕 (ψ:R3→ℂ) ξ) vl:=by
  have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) vl:=by rw[← sFC ψ];exact (𝓕 ψ).integrable
  refine hFψ.norm.mono' ((qx t).aestronglyMeasurable.mul hFψ.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul])
 have h5:MemLp (λ ξ:R3=>q4 t ξ*𝓕 (ψ:R3→ℂ) ξ) 2 vl:=by
  have hFψ2:MemLp (𝓕 (ψ:R3→ℂ)) 2 vl:=by rw[← sFC ψ];exact (𝓕 ψ).memLp 2 vl
  exact hFψ2.norm.mono' ((qx t).aestronglyMeasurable.mul hFψ2.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul])
 have hF2:Integrable (λ ξ:R3=>q4 (-t) ξ*𝓕 ψc ξ) vl:=by
  have h1:Integrable (λ ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) vl:=by
   have hFψ:Integrable (𝓕 (ψ:R3→ℂ)) vl:=by rw[← sFC ψ];exact (𝓕 ψ).integrable
   exact hFψ.norm.comp_neg
  refine h1.mono' ((qx (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul,hFψc,nCj])
 have h4:MemLp (λ ξ:R3=>q4 (-t) ξ*𝓕 ψc ξ) 2 vl:=by
  have hFψ2:MemLp (λ ξ:R3=>‖𝓕 (ψ:R3→ℂ) (-ξ)‖) 2 vl:=by
   have h:MemLp (𝓕 (ψ:R3→ℂ)) 2 vl:=by rw[← sFC ψ];exact (𝓕 ψ).memLp 2 vl
   exact h.norm.comp_measurePreserving (Measure.measurePreserving_neg vl)
  exact hFψ2.mono' ((qx (-t)).aestronglyMeasurable.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL ℝ).continuous₂ hψc1).aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul,hFψc,nCj])
 have hU1:((q1 t (ψ.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
   𝓕⁻ (λ ξ=>q4 t ξ*𝓕 (ψ:R3→ℂ) ξ):=by
  have heq:q1 t (ψ.toLp 2 vl)=(FT).symm (h5.toLp _):=by
   change (FT).symm (qb t _)=_;congr 1;apply Lp.ext
   have hFψ_ae:(((FT).toLinearIsometry.toLinearMap (ψ.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
     𝓕 (ψ:R3→ℂ):=qy ψ.integrable (ψ.memLp 2 vl)
   filter_upwards [qj t _,hFψ_ae,h5.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[heq];exact qk hF1 h5
 have hU2:((q1 (-t) (wv (ψ.toLp 2 vl)):L2R3):R3→ℂ) =ᵐ[vl]
   𝓕⁻ (λ ξ=>q4 (-t) ξ*𝓕 ψc ξ):=by
  rw[h0]
  have heq:q1 (-t) (hψc2.toLp ψc)=(FT).symm (h4.toLp _):=by
   change (FT).symm (qb (-t) _)=_;congr 1;apply Lp.ext
   have hFψc_ae:(((FT).toLinearIsometry.toLinearMap (hψc2.toLp ψc):L2R3):R3→ℂ) =ᵐ[vl]
     𝓕 ψc:=qy hψc1 hψc2
   filter_upwards [qj (-t) _,hFψc_ae,h4.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[heq];exact qk hF2 h4
 apply Lp.ext;filter_upwards [wh (q1 t (ψ.toLp 2 vl)),hU1,hU2] with x h1 h2 h3;rw[h1,h2,h3,fIv,fIv,← integral_conj,← integral_neg_eq_self _ vl];refine iCA (oF λ ξ=>?_);dsimp only;rw[hFψc,Circle.smul_def,cSmd,sEM,map_mul,map_mul,fCa,fCa,← Complex.exp_conj]
 have hsm:sR (q4 t (-ξ))=q4 (-t) ξ:=by
  dsimp only [q4];rw[← Complex.exp_conj,norm_neg,map_mul,cCjR,Complex.conj_I];congr 1;push_cast;ring
 rw[hsm];congr 2;rw[inner_neg_left,map_mul,cCjR,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qF (f:L2R3):Continuous (λ t:ℝ=>q1 t f):=by
 rw[continuous_iff_continuousAt];intro t₀;rw[ContinuousAt,tendsto_iff_norm_sub_tendsto_zero];set g:L2R3:=FT f
 have h5:∀ t:ℝ,‖q1 t f-q1 t₀ f‖^2 =
   ∫ ξ,‖(q4 t ξ - q4 t₀ ξ)*(g:R3→ℂ) ξ‖^2:=λ t=>by
  have h1:‖q1 t f-q1 t₀ f‖=‖qb t g-qb t₀ g‖:=by
   have h8:q1 t f-q1 t₀ f = (FT).symm (qb t g-qb t₀ g):=by
    rw[map_sub];rfl
   rw[h8,(FT).symm.norm_map]
  rw[h1]
  have h4:((qb t g-qb t₀ g:L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>(q4 t ξ - q4 t₀ ξ)*(g:R3→ℂ) ξ:=by
   filter_upwards [Lp.coeFn_sub (qb t g) (qb t₀ g),qj t g,qj t₀ g] with ξ h1 h2 h3;rw[h1,Pi.sub_apply,h2,h3];ring
  have h9:=(lpM (qb t g-qb t₀ g)).ae_eq h4
  have h2:eLpNorm ((qb t g-qb t₀ g:L2R3):R3→ℂ) 2 vl = (∫⁻ ξ,eR (‖(q4 t ξ - q4 t₀ ξ)*(g:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
   rw[eCA h4,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  have hsq:‖qb t g-qb t₀ g‖^2 = (∫⁻ ξ,eR (‖(q4 t ξ - q4 t₀ ξ)*(g:R3→ℂ) ξ‖^2)).toReal:=by
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM'];norm_num
  rw[hsq,← eFi h9.norm.integrable_sq
   (oF λ _=>sN _),
   toR (iN λ _=>sN _)]
 have h6:Tendsto (λ t:ℝ=>∫ ξ,‖(q4 t ξ - q4 t₀ ξ)*(g:R3→ℂ) ξ‖^2) (𝓝 t₀) (𝓝 0):=by
  have ha:Integrable (λ ξ=>4*‖(g:R3→ℂ) ξ‖^2) vl:=
   (lpM g).norm.integrable_sq.const_mul 4
  have h0:(0:ℝ)=∫ _ξ:R3,(0:ℝ):=by simp
  rw[h0]
  refine tendsto_integral_filter_of_dominated_convergence (λ ξ=>4*‖(g:R3→ℂ) ξ‖^2)
   ?_ ?_ ha ?_
  ·exact oF λ t =>
    (((qc t).sub (qc t₀)).aestronglyMeasurable.mul
     (lpA g)).norm.pow 2
  ·exact oF λ t=>oF λ ξ=>by
    rw[rN (sN _),nM,mul_pow]
    have hle:‖q4 t ξ - q4 t₀ ξ‖≤2:=by
     calc
      ‖q4 t ξ - q4 t₀ ξ‖≤‖q4 t ξ‖+‖q4 t₀ ξ‖:=nS _ _
      _=2:=by rw[qd,qd];norm_num
    have hsq:‖q4 t ξ - q4 t₀ ξ‖^2≤4:=by nlinarith [nN (q4 t ξ - q4 t₀ ξ)]
    exact mR hsq (sN _)
  ·refine oF λ ξ=>?_
   have hc:Continuous (λ t:ℝ=>q4 t ξ):=by
    unfold q4;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
   have h1:=(((hc.tendsto t₀).sub (tendsto_const_nhds (x:=q4 t₀ ξ))).mul_const ((g:R3→ℂ) ξ)).norm.pow 2;simpa using h1
 have h7:=(Real.continuous_sqrt.tendsto 0).comp h6;rw[Real.sqrt_zero] at h7;refine h7.congr λ t=>?_;dsimp only [Function.comp_apply];rw[← h5 t,rSqS (nN _)]
lemma wy {X:Type*} [MS X] {μ:Measure X}
  {t:X→ℝ} {F:X → L2R3}
  (ht:ASM t μ) (hF:ASM F μ):
  ASM (λ x=>q1 (t x) (F x)) μ:=by
 let t₀:=ht.mk t;let F₀:=hF.mk F;have ht₀:=ht.stronglyMeasurable_mk;have hF₀:=hF.stronglyMeasurable_mk;refine ⟨λ x=>q1 (t₀ x) (F₀ x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop
   (f:=λ n x=>q1 (ht₀.approx n x) (hF₀.approx n x))
   (λ n=>((ht₀.approx n).pair (hF₀.approx n) |>.map
    (λ p:ℝ × L2R3=>q1 p.1 p.2)).stronglyMeasurable) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro ε hε;have h1:=Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε/2) (by linarith);have h2:=Metric.tendsto_atTop.mp (((qF (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x)) (ε/2) (by linarith);obtain ⟨N₁,hN₁⟩:=h1;obtain ⟨N₂,hN₂⟩:=h2;refine ⟨max N₁ N₂,λ n hn=>?_⟩
  have ha:dist (q1 (ht₀.approx n x) (hF₀.approx n x)) (q1 (ht₀.approx n x) (F₀ x))<ε/2:=by
   rw[dist_eq_norm,← map_sub,(q1 _).norm_map,← dist_eq_norm];exact hN₁ n (le_trans (lML _ _) hn)
  have hb:dist (q1 (ht₀.approx n x) (F₀ x)) (q1 (t₀ x) (F₀ x))<ε/2:=
   hN₂ n (le_trans (lMR _ _) hn)
  exact (dist_triangle _ _ _).trans_lt (by linarith)
 ·filter_upwards [ht.ae_eq_mk,hF.ae_eq_mk] with x h1 h2
  rw[h1,h2]
lemma q3 {F:ℝ → L2R3} {μ:Measure ℝ}
  (hF:ASM F μ):
  ASM (λ s=>q1 (-s) (F s)) μ:=
 wy continuous_neg.aestronglyMeasurable hF
lemma qu {F:ℝ → L2R3} {E:Set ℝ}
  (hF:IgO F E vl):
  IgO (λ s=>q1 (-s) (F s)) E vl:=
 hF.norm.mono' (q3 hF.aestronglyMeasurable)
  (oF λ s=>by rw[(q1 (-s)).norm_map])
def w6 (r:ℝ) (v:L2R3):ℝ≥0∞:=
 ∫⁻ x,eR (‖(v:R3→ℂ) x‖^r)
def wM (r:ℝ) (v:L2R3):ℝ≥0∞:=
 (w6 r v)^(1/r)
lemma zU {r:ℝ} (hr:0<r) {v:ℕ → L2R3} {w:L2R3}
  (hlim:Tendsto v atTop (𝓝 w)):
  w6 r w≤atTop.liminf (λ n=>w6 r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>w6 r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨φ,hφ_lim,hφ_atTop⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>w6 r (v n));have hvφ:Tendsto (v ∘ φ) atTop (𝓝 w):=hlim.comp hφ_atTop
 have h4:TendstoInMeasure vl (λ n=>((v (φ n):L2R3):R3→ℂ)) atTop ((w:R3→ℂ)):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have h1:=tendsto_iff_norm_sub_tendsto_zero.mp hvφ;have h2:=(eOR.tendsto 0).comp h1;rw[eRz] at h2;refine h2.congr λ n=>?_;dsimp only [Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨ψ,hψ_mono,hψ_ae⟩:=h4.exists_seq_tendsto_ae
 have h3:w6 r w≤atTop.liminf (λ n=>w6 r (v (φ (ψ n)))):=by
  unfold w6
  have hpt:(λ x=>eR (‖(w:R3→ℂ) x‖^r)) =ᵐ[vl] λ x=>atTop.liminf (λ n=>eR (‖(v (φ (ψ n)):R3→ℂ) x‖^r)):=by
   filter_upwards [hψ_ae] with x hx
   have hc:Continuous (λ z:ℂ=>eR (‖z‖^r)):=
    eOR.comp (cN.rpow_const λ _=>Or.inr hr.le)
   exact ((hc.tendsto _).comp hx).liminf_eq.symm
  rw[lCA hpt]
  exact lintegral_liminf_le' λ n =>
   (((lpA _).norm.aemeasurable).pow_const r).ennreal_ofReal
 have h0:atTop.liminf (λ n=>w6 r (v (φ (ψ n)))) =
   atTop.liminf (λ n=>w6 r (v n)):=
  (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
 rw[h0] at h3;exact h3
lemma zC {r:ℝ} (hr:0<r) (c:ℝ≥0∞):
  IsClosed {v:L2R3 | w6 r v≤c}:=by
 rw[← isSeqClosed_iff_isClosed];intro v w hv hlim;exact (zU hr hlim).trans (Filter.liminf_le_of_frequently_le' (oF hv).frequently)
lemma w8 {r:ℝ} (hr:0<r) {X:Type*} [MS X]
  {f:X → L2R3} (hf:SMs f):
  Msb (λ x=>wM r (f x)):=by
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩
 have h0:Msb (w6 r):=by
  refine measurable_of_Ioi λ c=>?_
  have h1:IsOpen (w6 r ⁻¹' Ioi c):=by
   have heq:w6 r ⁻¹' Ioi c={v:L2R3 | w6 r v≤c}ᶜ:=by ext v;simp[mem_Ioi,not_le]
   rw[heq];exact (zC hr c).isOpen_compl
  exact h1.measurableSet
 exact (h0.pow_const (1/r)).comp hf.measurable
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q5 (f:R3→ℂ):L2R3:=
 if h:MemLp f 2 vl then h.toLp f else 0
lemma qq {f:R3→ℂ} (hf:MemLp f 2 vl):(q5 f:R3→ℂ) =ᵐ[vl] f:=by simp only[q5,dif_pos hf];exact hf.coeFn_toLp
lemma vw {f g:R3→ℂ} (hf:MemLp f 2 vl) (hg:MemLp g 2 vl):
  q5 (f+g)=q5 f+q5 g:=by
 apply Lp.ext;filter_upwards [qq (hf.add hg),Lp.coeFn_add (q5 f) (q5 g),qq hf,qq hg] with x h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,Pi.add_apply,h3,h4]
lemma z4:q5 (0:R3→ℂ)=0:=by
 apply Lp.ext;filter_upwards [qq (MemLp.zero (p:=2) (μ:=vl)),Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x h1 h2;rw[h1,h2]
lemma zr {ι:Type*} (S:Finset ι) (f:ι→R3→ℂ)
  (hf:∀ i∈S,MemLp (f i) 2 vl):
  q5 (λ x=>∑ i∈S,f i x)=∑ i∈S,q5 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q5 (λ _:R3=>(0:ℂ))=0 from z4)
 | insert a s ha ih =>
  have hfa:MemLp (f a) 2 vl:=hf a (Finset.mem_insert_self a s)
  have hfs:MemLp (λ x=>∑ i∈s,f i x) 2 vl:=
   memLp_finset_sum s λ i hi=>hf i (Finset.mem_insert_of_mem hi)
  have heq:(λ x=>∑ i∈insert a s,f i x)=f a+(λ x=>∑ i∈s,f i x):=by ext x;simp[Finset.sum_insert ha]
  rw[heq,vw hfa hfs,Finset.sum_insert ha,ih (λ i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma wf {f:R3→ℂ} (hf:MemLp f 2 vl):
  ‖q5 f‖^2=∫ x:R3,‖f x‖^2:=by
 have hae:=qq hf
 have h2:eLpNorm ((q5 f:L2R3):R3→ℂ) 2 vl = (∫⁻ x:R3,eR (‖f x‖^2))^(1/2:ℝ):=by
  rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
 rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
  show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi hf.norm.integrable_sq (oF λ _=>sN _),
  toR (iN λ _=>sN _)]
lemma q8 {h:ℝ→R3→ℂ}
  (hm:Msb (uncurry h)) (h2:∀ s,MemLp (h s) 2 vl):
  SMs (λ s=>q5 (h s)):=by
 classical
 haveI:Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
 haveI:Fact ((2:ℝ≥0∞)≠⊤):=⟨by norm_num⟩
 haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=ℂ) (p:=2) (μ:=(vl:Measure R3))
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩
 have h8:∀ v:L2R3,Msb (λ s=>dist (q5 (h s)) v):=by
  intro v;set v₀:R3→ℂ:=(lpA v).mk (v:R3→ℂ);have h5:(v:R3→ℂ) =ᵐ[vl] v₀:=(lpA v).ae_eq_mk;have hv₀_m:Msb v₀:=(lpA v).stronglyMeasurable_mk.measurable
  have h1:Msb (λ s=>‖q5 (h s)‖^2):=by
   have heq:(λ s=>‖q5 (h s)‖^2)=λ s =>
     (∫⁻ x:R3,eR (‖h s x‖^2)).toReal:=by
    ext s
    rw[wf (h2 s),← eFi (h2 s).norm.integrable_sq
     (oF λ _=>sN _),
     toR (iN λ _=>sN _)]
   rw[heq];refine Measurable.ennreal_toReal ?_;exact Measurable.lintegral_prod_right' (eOR.measurable.comp ((cN.measurable.comp hm).pow_const 2))
  have h4:Msb (λ s=>(⟪v,q5 (h s)⟫_ℂ).re):=by
   have heq:(λ s=>(⟪v,q5 (h s)⟫_ℂ).re) = λ s=>∫ x:R3,(sR (v₀ x)*h s x).re:=by
    ext s;rw[L2.inner_def]
    have hc:Integrable (λ x:R3=>⟪(v:R3→ℂ) x,(q5 (h s):R3→ℂ) x⟫_ℂ) vl:=
     L2.integrable_inner v (q5 (h s))
    change Complex.reCLM (∫ x:R3,⟪(v:R3→ℂ) x,(q5 (h s):R3→ℂ) x⟫_ℂ)=_;rw[← Complex.reCLM.integral_comp_comm hc];refine iCA ?_;filter_upwards [h5,qq (h2 s)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
   rw[heq]
   have h0:SMs (λ p:ℝ × R3=>(sR (v₀ p.2)*h p.1 p.2).re):=
    (Complex.continuous_re.measurable.comp
     (((cCC.measurable.comp (hv₀_m.comp mSnd)).mul hm))).stronglyMeasurable
   exact h0.integral_prod_right.measurable
  have h3:(λ s=>dist (q5 (h s)) v) = λ s=>√(‖q5 (h s)‖^2-2*(⟪v,q5 (h s)⟫_ℂ).re+‖v‖^2):=by
   ext s;rw[dist_eq_norm]
   have hsq:‖q5 (h s)-v‖^2=‖q5 (h s)‖^2-2*(⟪v,q5 (h s)⟫_ℂ).re+‖v‖^2:=by
    rw[norm_sub_sq (𝕜:=ℂ),RCLike.re_eq_complex_re];have ha:(⟪q5 (h s),v⟫_ℂ).re=(⟪v,q5 (h s)⟫_ℂ).re:=by rw[← inner_conj_symm,Complex.conj_re]
    rw[ha]
   rw[← hsq,rSqS (nN _)]
  rw[h3];exact Real.continuous_sqrt.measurable.comp ((h1.sub (mC.mul h4)).add mC)
 have h7:Msb (λ s=>q5 (h s)):=by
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
lemma wm {t s:ℝ} (hts:t≠s) {u v:L2R3}
  (hu1:Integrable (u:R3→ℂ) vl) (hv1:Integrable (v:R3→ℂ) vl):
  ‖⟪q1 (-s) u,q1 (-t) v⟫_ℂ‖ ≤
   (4*π*|t-s|)^(-(3/2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by
 have h3:t-s≠0:=sub_ne_zero.mpr hts;have h4:⟪q1 (-s) u,q1 (-t) v⟫_ℂ=⟪q1 (t-s) u,v⟫_ℂ:=by rw[w4,ww,show -(-s)+-t=-(t-s) by ring,← w4]
 rw[h4,L2.inner_def];have h0:=wl h3 hu1 (lpM u)
 have hsf:wJ (t-s) (u:R3→ℂ) =ᵐ[vl] (q1 (t-s) u:R3→ℂ):=by
  have h:=w5 (t-s) (lpM u);rw[Lp.toLp_coeFn u (lpM u)] at h;exact Filter.EventuallyEq.of_eq h
 have hbd:∀ᵐ x:R3 ∂vl,‖⟪(q1 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖ ≤ ((4*π*|t-s|)^(-(3/2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖:=by
  filter_upwards [h0,hsf] with x h1 h2;rw[← h2,RCLike.inner_apply',nM,RCLike.norm_conj];exact mR h1 (nN _)
 calc
  ‖∫ x:R3,⟪(q1 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖
   ≤ ∫ x:R3,‖⟪(q1 (t-s) u:R3→ℂ) x,(v:R3→ℂ) x⟫_ℂ‖:=
    nIL _
  _≤∫ x:R3,((4*π*|t-s|)^(-(3/2:ℝ))*∫ y:R3,‖(u:R3→ℂ) y‖)*‖(v:R3→ℂ) x‖:=
    integral_mono_ae (L2.integrable_inner _ _).norm (hv1.norm.const_mul _) hbd
  _=(4*π*|t-s|)^(-(3/2:ℝ))*(∫ x:R3,‖(u:R3→ℂ) x‖)*(∫ x:R3,‖(v:R3→ℂ) x‖):=by rw[iCM,mul_assoc]
lemma vh (j:ℤ) {p q:ℝ→ℝ} (hp_m:Msb p) (hq_m:Msb q)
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
 ∫ t:ℝ,∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ
lemma vk (j:ℤ) {P Q:ℝ → L2R3}
  (hP_int:Integrable P vl) (hQ_int:Integrable Q vl)
  (hP1:∀ s,Integrable ((P s:L2R3):R3→ℂ) vl)
  (hQ1:∀ t,Integrable ((Q t:L2R3):R3→ℂ) vl)
  (hP1_L2:Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) vl)
  (hQ1_L2:Integrable (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2) vl):
  ‖Tj j P Q‖≤(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(j:ℝ)/2) *√(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2) *√(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2):=by
 let P₀:=hP_int.aestronglyMeasurable.mk P;let Q₀:=hQ_int.aestronglyMeasurable.mk Q;have hP₀_sm:SMs P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk;have hQ₀_sm:SMs Q₀:=hQ_int.aestronglyMeasurable.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk
 have hQ₀_ae:Q =ᵐ[vl] Q₀:=hQ_int.aestronglyMeasurable.ae_eq_mk;let p:ℝ→ℝ:=λ s=>(wM 1 (P₀ s)).toReal;let q:ℝ→ℝ:=λ t=>(wM 1 (Q₀ t)).toReal;have hl:Msb p:=(w8 one_pos hP₀_sm).ennreal_toReal;have ho:Msb q:=(w8 one_pos hQ₀_sm).ennreal_toReal
 have ha:∀ᵐ s,p s=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
  filter_upwards [hP₀_ae] with s hs;dsimp only [p];rw[← hs];unfold wM w6;simp only[div_one,eR1',Real.rpow_one];rw[← eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have h9:∀ᵐ t,q t=∫ x:R3,‖(Q t:R3→ℂ) x‖:=by
  filter_upwards [hQ₀_ae] with t ht;dsimp only [q];rw[← ht];unfold wM w6;simp only[div_one,eR1',Real.rpow_one];rw[← eFi (hQ1 t).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have hp2:Integrable (λ s=>p s^2) vl:=
  hP1_L2.congr (ha.mono λ s hs=>by dsimp only;rw[hs])
 have hq2:Integrable (λ t=>q t^2) vl:=
  hQ1_L2.congr (h9.mono λ t ht=>by dsimp only;rw[ht])
 have hb:(0:ℝ)<(2:ℝ)^j:=by positivity
 have hC:∀ t s:ℝ,s∈Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j) → ‖⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *((∫ x:R3,‖(P s:R3→ℂ) x‖)*(∫ x:R3,‖(Q t:R3→ℂ) x‖)):=by
  intro t s hs;have hc:(2:ℝ)^j≤t-s:=by linarith [hs.2]
  have h7:0<t-s:=lt_of_lt_of_le hb hc;have hm:t≠s:=sub_ne_zero.mp h7.ne';have h1:=wm hm (hP1 s) (hQ1 t);have hu:|t-s|=t-s:=aOP h7;rw[hu] at h1
  have hk:(4*π*(t-s))^(-(3/2:ℝ)) ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2):=by
   rw[mul_rpow (by positivity) h7.le];refine mL ?_ (by positivity)
   calc
    (t-s)^(-(3/2:ℝ))≤((2:ℝ)^j)^(-(3/2:ℝ)):=
      rpow_le_rpow_of_nonpos hb hc (by norm_num)
    _=(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2):=by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
  refine h1.trans ?_;rw[mul_assoc];exact mR hk (mN (iN λ _=>nN _) (iN λ _=>nN _))
 have h6:∀ t:ℝ,IgO (λ s=>⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=λ t=>by
  have hsm:ASM (λ s=>⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ) (vl.restrict (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))):=
   (q3 hP_int.aestronglyMeasurable.restrict).inner
    aestronglyMeasurable_const
  refine ((hP_int.norm.const_mul ‖Q t‖).integrableOn).mono' hsm (oF λ s=>?_)
  calc
   ‖⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖
    ≤ ‖q1 (-s) (P s)‖*‖q1 (-t) (Q t)‖:=nILN _ _
   _=‖Q t‖*‖P s‖:=by rw[(q1 (-s)).norm_map,(q1 (-t)).norm_map,mul_comm]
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
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖) vl:=by
  have he:ASM (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hh:MsS {z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}:=
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   refine (AEStronglyMeasurable.inner ?_ ?_).indicator hh
   ·exact (q3 hP_int.aestronglyMeasurable).comp_snd
   ·exact (q3 hQ_int.aestronglyMeasurable).comp_fst
  have hsm:ASM (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ) vl:=by
   refine he.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos h,if_pos (h0.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
  have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=by
   filter_upwards [h9] with t hqt
   calc
    ‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖
     ≤ ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ‖⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖:=nIL _
    _≤∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
      ((4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2))*(p s*q t):=by
     refine integral_mono_ae (h6 t).norm ((h4 t).const_mul _) ?_
     filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs hps
     rw[hps,hqt];exact hC t s hs
    _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
      ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=iCM _ _
  exact (h5.const_mul _).mono' hsm.norm (h8.mono λ t ht=>by
   rwa [rN (nN _)])
 have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=by
  filter_upwards [h9] with t hqt
  calc
   ‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖
    ≤ ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ‖⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖:=nIL _
   _≤∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ((4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2))*(p s*q t):=by
    refine integral_mono_ae (h6 t).norm ((h4 t).const_mul _) ?_
    filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs hps
    rw[hps,hqt];exact hC t s hs
   _=(4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(3:ℝ)*(j:ℝ)/2) *
     ∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),p s*q t:=iCM _ _
 have hn:=vh j hl ho (λ _=>ENNReal.toReal_nonneg) (λ _=>ENNReal.toReal_nonneg) hp2 hq2
 have hg:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^2:=
  iCA (ha.mono λ s hs=>by dsimp only;rw[hs])
 have hd:∫ t,q t^2=∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^2:=
  iCA (h9.mono λ t ht=>by dsimp only;rw[ht])
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖:=nIL _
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
lemma wQ {a b:ℝ→ℝ}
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
lemma wP {E:Set ℝ} {L s:ℝ} (hL:0<L)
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
lemma ze {E:Set ℝ} (hEm:MsS E) {L:ℝ} (hL:0<L)
  (hEdiam:∀ s∈E,∀ r∈E,|r-s|≤L)
  {P:ℝ → L2R3} (hP_int:IgO P E vl)
  (hP1:∀ s∈E,Integrable (P s:R3→ℂ) vl)
  {p:ℝ→ℝ} (hp_m:Msb p) (hp_nn:∀ s,0≤p s)
  (hp_ae:∀ᵐ s ∂(vl.restrict E),p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ))
  (hp2_int:IgO (λ s=>p s^2) E vl):
  ‖∫ s in E,q1 (-s) (P s)‖ ≤
   2*(4*π)^(-(1/4:ℝ))*L^(1/4:ℝ)*√(∫ s in E,p s^2):=by
 set v:L2R3:=∫ s in E,q1 (-s) (P s)
 have he:IgO (λ s=>q1 (-s) (P s)) E vl:=
  qu hP_int
 have ha:⟪v,v⟫_ℂ=∫ s in E,∫ r in E,⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ:=by
  let Lv:L2R3 →L[ℝ] ℂ:=
   {toLinearMap:=
     {toFun:=λ w=>⟪w,v⟫_ℂ
      map_add':=λ w1 w2=>inner_add_left w1 w2 v
      map_smul':=λ r w=>by
       simp only[RingHom.id_apply];change ⟪(r:ℂ) • w,v⟫_ℂ=(r:ℂ)*⟪w,v⟫_ℂ;rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  have h1:⟪v,v⟫_ℂ=∫ s in E,⟪q1 (-s) (P s),v⟫_ℂ:=(Lv.integral_comp_comm he).symm;rw[h1];refine sICF hEm λ s _=>?_;exact ((innerSL ℂ (q1 (-s) (P s))).integral_comp_comm he).symm
 have h4:‖v‖^2=‖⟪v,v⟫_ℂ‖:=by rw[inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (nN v)]
 have h2:Integrable (λ z:ℝ × ℝ=>‖⟪q1 (-z.1) (P z.1),q1 (-z.2) (P z.2)⟫_ℂ‖) ((vl.restrict E).prod (vl.restrict E)):=by
  have hsm:ASM (λ z:ℝ × ℝ=>⟪q1 (-z.1) (P z.1),q1 (-z.2) (P z.2)⟫_ℂ) ((vl.restrict E).prod (vl.restrict E)):=
   AEStronglyMeasurable.inner
    (q3 hP_int.aestronglyMeasurable).comp_fst
    (q3 hP_int.aestronglyMeasurable).comp_snd
  exact (hP_int.norm.mul_prod hP_int.norm).mono' hsm.norm (oF λ z=>by
   rw[rN (nN _)]
   calc
    ‖⟪q1 (-z.1) (P z.1),q1 (-z.2) (P z.2)⟫_ℂ‖
     ≤ ‖q1 (-z.1) (P z.1)‖*‖q1 (-z.2) (P z.2)‖:=nILN _ _
    _=‖P z.1‖*‖P z.2‖:=by rw[(q1 _).norm_map,(q1 _).norm_map])
 have h6:‖v‖^2≤∫ s in E,∫ r in E,‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖:=by
  rw[h4,ha]
  calc
   ‖∫ s in E,∫ r in E,⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖
    ≤ ∫ s in E,‖∫ r in E,⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖:=nIL _
   _≤∫ s in E,∫ r in E,‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖:=by
     have h1:IgO (λ s=>‖∫ r in E,⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖) E vl:=by
      have hsm:ASM (λ s=>∫ r in E,⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ) (vl.restrict E):=by
       have hp:ASM (λ z:ℝ × ℝ=>⟪q1 (-z.1) (P z.1),q1 (-z.2) (P z.2)⟫_ℂ)
         ((vl.restrict E).prod (vl.restrict E)):=
        AEStronglyMeasurable.inner
         (q3 hP_int.aestronglyMeasurable).comp_fst
         (q3 hP_int.aestronglyMeasurable).comp_snd
       exact hp.integral_prod_right'
      exact h2.integral_prod_left.mono' hsm.norm (oF λ s=>by
       rw[rN (nN _)];exact nIL _)
     exact iMo h1 h2.integral_prod_left λ s=>nIL _
 have h3:eR (‖v‖^2) ≤
   ∫⁻ s in E,∫⁻ r in E,eR ‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖:=by
  refine (eRl h6).trans ?_
  rw[eFi h2.integral_prod_left
   (oF λ s=>iN λ _=>nN _)]
  refine lintegral_mono_ae ?_;filter_upwards [h2.prod_right_ae] with s hs;rw[eFi hs (oF λ _=>nN _)]
 have h9:∀ᵐ s ∂(vl.restrict E),∀ᵐ r ∂(vl.restrict E),eR ‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖ ≤ eR ((4*π)^(-(1/2:ℝ))/2) *(eR (|r-s|^(-(1/2:ℝ))*p s^2) +eR (|r-s|^(-(1/2:ℝ))*p r^2)):=by
  filter_upwards [aRM hEm,hp_ae] with s hs hps
  have hn:∀ᵐ r ∂(vl.restrict E),r≠s:=
   ae_restrict_of_ae (measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s))
  filter_upwards [aRM hEm,hp_ae,hn] with r hr hpr hrs
  have hL2:‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖≤‖P s‖*‖P r‖:=by
   calc
    ‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖
     ≤ ‖q1 (-s) (P s)‖*‖q1 (-r) (P r)‖:=nILN _ _
    _=‖P s‖*‖P r‖:=by rw[(q1 _).norm_map,(q1 _).norm_map]
  have hL1:=wm hrs (hP1 s hs) (hP1 r hr);have hq:=rLP (nN _) hL1 (by norm_num:(0:ℝ)≤1/3);have ho:=rLP (nN _) hL2 (by norm_num:(0:ℝ)≤2/3);have hg:0 < |r-s|:=abs_pos.mpr (sub_ne_zero.mpr hrs);have h7:0≤∫ x:R3,‖(P s:R3→ℂ) x‖:=iN λ _=>nN _;have h8:0≤∫ x:R3,‖(P r:R3→ℂ) x‖:=iN λ _=>nN _
  have hu:‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖ ≤ (4*π)^(-(1/2:ℝ))*|r-s|^(-(1/2:ℝ))*(p s*p r):=by
   have ht:‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖ =
     ‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖^(1/3:ℝ) *
     ‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖^(2/3:ℝ):=by
    by_cases h0:‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖=0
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
  have hw:‖⟪q1 (-s) (P s),q1 (-r) (P r)⟫_ℂ‖ ≤ ((4*π)^(-(1/2:ℝ))/2)*(|r-s|^(-(1/2:ℝ))*p s^2+|r-s|^(-(1/2:ℝ))*p r^2):=by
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
     sLM hEm λ s hs=>mul_le_mul' le_rfl (wP hL (hEdiam s hs))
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
  (eRle (mN (by positivity) (iN λ _=>sN _))).mp hi
 have hj:=rSqL hc;rw[rSqS (nN v)] at hj;refine hj.trans_eq ?_;have hd:0≤∫ s in E,p s^2:=iN λ _=>sN _
 rw[rSqM (by positivity),rSqM (by positivity),rSqM (by norm_num),
  show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
  Real.sqrt_eq_rpow ((4*π)^(-(1/2:ℝ))),← rpow_mul (by positivity),
  show -(1/2:ℝ)*(1/2:ℝ)=-(1/4:ℝ) by norm_num,
  Real.sqrt_eq_rpow (L^(1/2:ℝ)),← rpow_mul hL.le,
  show (1/2:ℝ)*(1/2:ℝ)=1/4 by norm_num]
lemma zs:
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → (∀ s,Integrable (P s:R3→ℂ) vl) → Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) vl → Integrable (λ t=>‖Q t‖^2) vl → ‖Tj j P Q‖≤C*(2:ℝ)^(3*(j:ℝ)/4) *√(∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) *√(∫ t,‖Q t‖^2):=by
 set C43:ℝ:=2*(4*π)^(-(1/4:ℝ));have he:0<C43:=by positivity
 refine ⟨C43,he,λ j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩;let P₀:=hP_int.aestronglyMeasurable.mk P;have hP₀_sm:SMs P₀:=hP_int.aestronglyMeasurable.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aestronglyMeasurable.ae_eq_mk;let p:ℝ→ℝ:=λ s=>(wM 1 (P₀ s)).toReal^(1/3:ℝ)*‖P₀ s‖^(2/3:ℝ)
 have hm:Msb p:=
  ((w8 one_pos hP₀_sm).ennreal_toReal.pow_const _).mul
   (hP₀_sm.norm.measurable.pow_const _)
 have hl:∀ s,0≤p s:=λ s=>mN (rNN ENNReal.toReal_nonneg _) (rNN (nN _) _)
 have h4:∀ᵐ s,p s^2=(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ):=by
  filter_upwards [hP₀_ae] with s hs;dsimp only [p];rw[← hs]
  have hL1:(wM 1 (P s)).toReal=∫ x:R3,‖(P s:R3→ℂ) x‖:=by
   unfold wM w6;simp only[div_one,rpow_one,eR1'];rw[← eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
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
 have h7:∀ t:ℝ,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖ ≤
   C43*(2:ℝ)^((j:ℝ)/4)*(a t*‖Q t‖):=by
  intro t;set E:=Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)
  have hi:IgO (λ s=>q1 (-s) (P s)) E vl:=
   qu hP_int.integrableOn
  have hk:(∫ s in E,⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ) =
    ⟪∫ s in E,q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ:=by
   let L:L2R3 →L[ℝ] ℂ:=
    {toLinearMap:=
      {toFun:=λ v=>⟪v,q1 (-t) (Q t)⟫_ℂ
       map_add':=λ v w=>inner_add_left v w _
       map_smul':=λ r v=>by
        simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q1 (-t) (Q t)⟫_ℂ=(r:ℂ)*⟪v,q1 (-t) (Q t)⟫_ℂ;rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   exact L.integral_comp_comm hi
  rw[hk]
  have hcs:‖⟪∫ s in E,q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖ ≤
    ‖∫ s in E,q1 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖
     ≤ ‖∫ s in E,q1 (-s) (P s)‖*‖q1 (-t) (Q t)‖:=nILN _ _
    _=‖∫ s in E,q1 (-s) (P s)‖*‖Q t‖:=by rw[(q1 (-t)).norm_map]
  have hh:∀ s∈E,∀ r∈E,|r-s|≤(2:ℝ)^j:=λ s hs r hr =>
   abs_le.mpr ⟨by linarith [hs.1,hs.2,hr.1,hr.2,hj],by linarith [hs.1,hs.2,hr.1,hr.2,hj]⟩
  have h6:=ze mIoc hb hh
   hP_int.integrableOn (λ s _=>hP1 s) hm hl (ae_restrict_of_ae h4) h9.integrableOn
  have hp:((2:ℝ)^j)^(1/4:ℝ)=(2:ℝ)^((j:ℝ)/4):=by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;ring
  rw[hp] at h6
  calc
   ‖⟪∫ s in E,q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖
    ≤ ‖∫ s in E,q1 (-s) (P s)‖*‖Q t‖:=hcs
   _≤(C43*(2:ℝ)^((j:ℝ)/4)*a t)*‖Q t‖:=mR h6 (nN _)
   _=C43*(2:ℝ)^((j:ℝ)/4)*(a t*‖Q t‖):=by ring
 have ha:Integrable (λ t=>a t*‖Q t‖) vl:=by
  refine ((h8.add hQ2_L2).const_mul (1/2:ℝ)).mono' (hf.mul hQ_int.aestronglyMeasurable.norm) (oF λ t=>?_);dsimp only [Pi.add_apply];rw[rN (mN (rSqN _) (nN _))];nlinarith [sN (a t-‖Q t‖)]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖) vl:=by
  have hc:ASM (λ z:ℝ × ℝ =>
    ({z:ℝ × ℝ | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}).indicator
     (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=
   (AEStronglyMeasurable.inner
    (q3 hP_int.aestronglyMeasurable).comp_snd
    (q3 hQ_int.aestronglyMeasurable).comp_fst).indicator ho
  have hsm:ASM (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ) vl:=by
   refine hc.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mem_setOf_eq,Set.mem_Ioc];have h0:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos h,if_pos (h0.mp h)]
   ·rw[if_neg h,if_neg (λ h'=>h (h0.mpr h'))]
  exact (ha.const_mul _).mono' hsm.norm (oF λ t=>by
   rw[rN (nN _)];exact h7 t)
 have hn:=wQ hf hQ_int.aestronglyMeasurable.norm (λ _=>rSqN _) (λ _=>nN _) h8 hQ2_L2
 have hd:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ):=
  iCA h4
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),
     ⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ‖:=nIL _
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
lemma v6:
  ∃ C > (0:ℝ),∀ (j:ℤ) (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → Integrable (λ s=>‖P s‖^2) vl → (∀ t,Integrable (Q t:R3→ℂ) vl) → Integrable (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)) vl → ‖Tj j P Q‖≤C*(2:ℝ)^(3*(j:ℝ)/4) *√(∫ s,‖P s‖^2) *√(∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)):=by
 obtain ⟨C,hC,hbd⟩:=zs;refine ⟨C,hC,λ j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩;let P':ℝ → L2R3:=λ s=>wv (Q (-s));let Q':ℝ → L2R3:=λ t=>wv (P (-t));have h1:Integrable P' vl:=wv.integrable_comp hQ_int.comp_neg;have h0:Integrable Q' vl:=wv.integrable_comp hP_int.comp_neg
 have he:∀ s,Integrable (P' s:R3→ℂ) vl:=λ s =>
  ((hQ1 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hQ1 (-s)).aestronglyMeasurable)
   (oF λ x=>by simp)).congr (wh (Q (-s))).symm
 have h2:∀ s,∫ x:R3,‖(P' s:R3→ℂ) x‖=∫ x:R3,‖(Q (-s):R3→ℂ) x‖:=λ s =>
  iCA ((wh (Q (-s))).mono λ x hx=>by dsimp only;rw[hx,nCj])
 have hb:Integrable (λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) vl:=by
  have heq:(λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) = λ s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2/3:ℝ)*‖Q (-s)‖^(4/3:ℝ):=by
   ext s;rw[h2 s,zj]
  rw[heq];exact hQ12_L2.comp_neg
 have hd:Integrable (λ t=>‖Q' t‖^2) vl:=by
  have heq:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zj]
  rw[heq];exact hP2_L2.comp_neg
 have h7:Tj j P Q=Tj j P' Q':=by
  set D:Set (ℝ × ℝ):={z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
  have hc:MsS D:=
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have h3:Integrable (λ z:ℝ × ℝ =>
    D.indicator (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q3 hP_int.aestronglyMeasurable).comp_snd (q3 hQ_int.aestronglyMeasurable).comp_fst).indicator hc;refine (hQ_int.norm.mul_prod hP_int.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _≤‖q1 (-z.2) (P z.2)‖*‖q1 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q1 _).norm_map,(q1 _).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have h9:Tj j P Q=∫ z:ℝ × ℝ,D.indicator (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl):=by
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
    D.indicator (λ z=>⟪q1 (-z.2) (P' z.2),q1 (-z.1) (Q' z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q3 h1.aestronglyMeasurable).comp_snd (q3 h0.aestronglyMeasurable).comp_fst).indicator hc;refine (h0.norm.mul_prod h1.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _≤‖q1 (-z.2) (P' z.2)‖*‖q1 (-z.1) (Q' z.1)‖:=nILN _ _
     _=‖Q' z.1‖*‖P' z.2‖:=by rw[(q1 _).norm_map,(q1 _).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have h8:Tj j P' Q'=∫ z:ℝ × ℝ,D.indicator (λ z=>⟪q1 (-z.2) (P' z.2),q1 (-z.1) (Q' z.1)⟫_ℂ) z ∂(vl.prod vl):=by
   rw[integral_prod _ h5];dsimp only [Tj];refine iCA (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc]
   by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
   ·rw[if_pos ⟨by linarith [h.2],by linarith [h.1]⟩,if_pos h]
   ·rw[if_neg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),if_neg h]
  rw[h8];refine iCA (oF λ z=>?_);dsimp only;have h6:e z=(-z.2,-z.1):=rfl;rw[h6];have h4:((-z.2,-z.1)∈D)↔(z∈D):=by simp only[D,mem_setOf_eq,sub_neg_eq_add,show -z.2+z.1=z.1-z.2 by ring]
  by_cases hz:z∈D
  ·rw[iM (h4.mpr hz),iM hz]
   dsimp only [P',Q'];rw[neg_neg,neg_neg,← zt z.2,← zt z.1,vs]
  ·rw[iNM (λ h=>hz (h4.mp h)),iNM hz]
 rw[h7];have h:=hbd j P' Q' h1 h0 he hb hd
 have hI1:∫ s,(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ) =
   ∫ t,(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ):=by
  have heq:(λ s=>(∫ x:R3,‖(P' s:R3→ℂ) x‖)^(2/3:ℝ)*‖P' s‖^(4/3:ℝ)) = λ s=>(∫ x:R3,‖(Q (-s):R3→ℂ) x‖)^(2/3:ℝ)*‖Q (-s)‖^(4/3:ℝ):=by
   ext s;rw[h2 s,zj]
  rw[heq];exact integral_neg_eq_self (λ t=>(∫ x:R3,‖(Q t:R3→ℂ) x‖)^(2/3:ℝ)*‖Q t‖^(4/3:ℝ)) vl
 have hI2:∫ t,‖Q' t‖^2=∫ s,‖P s‖^2:=by
  have heq:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zj]
  rw[heq];exact integral_neg_eq_self (λ s=>‖P s‖^2) vl
 rw[hI1,hI2] at h;linarith only [h]
lemma v0 (S:Finset ℤ) (k m:ℤ):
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
lemma vi (K₀:ℕ) {A B:ℤ→ℝ} (hA:∀ k,0≤A k) (hB:∀ m,0≤B m):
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
def q7 (F:ℝ→R3→ℂ) (k:ℤ) (s:ℝ) (x:R3):ℂ:=
 let c:=(∫ y:R3,‖F s y‖^(6/5:ℝ))^(5/6:ℝ)
 if 0<c∧(2:ℝ)^k*c≤‖F s x‖∧‖F s x‖<(2:ℝ)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma ws:
  ∃ C_KT > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F G:ℝ→R3→ℂ),Msb (uncurry F)→Msb (uncurry G) → (∀ s∉Icc a b,F s=0)→(∀ t∉Icc a b,G t=0) → (∀ s,MemLp (F s) 2 vl)→(∀ t,MemLp (G t) 2 vl) → Integrable (λ s=>‖q5 (F s)‖) vl→Integrable (λ t=>‖q5 (G t)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → (∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl) →
   Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   Integrable (λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   ‖∫ t in Icc a b,∫ s in Ioo a t,⟪q1 (-s) (q5 (F s)),q1 (-t) (q5 (G t))⟫_ℂ‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
 obtain ⟨C32,hC32_pos,hTj_32_2⟩:=zs;obtain ⟨C23,hC23_pos,hTj_2_32⟩:=v6;set C0:ℝ:=max ((4*π)^(-(3/2:ℝ))) (max C32 C23);have x1:0<C0:=lt_of_lt_of_le (by positivity) (lML _ _);set C_KT:ℝ:=4*C0*7*80;have pz:0<C_KT:=by positivity
 refine ⟨C_KT,pz,λ a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩;let cF:ℝ→ℝ:=λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/6:ℝ);let cG:ℝ→ℝ:=λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/6:ℝ)
 have xe:Msb cF:=by
  have h1:Msb (λ s=>∫ x:R3,‖F s x‖^(6/5:ℝ)):=
   ((cN.measurable.comp hFm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5/6:ℝ)
 have xd:Msb cG:=by
  have h1:Msb (λ t=>∫ x:R3,‖G t x‖^(6/5:ℝ)):=
   ((cN.measurable.comp hGm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable
  exact h1.pow_const (5/6:ℝ)
 have he:∀ (H:ℝ→R3→ℂ),Msb (uncurry H) → (∀ s∉Icc a b,H s=0) → (∀ s,MemLp (H s) 2 vl) → (∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ)) vl →
   let cH:ℝ→ℝ:=λ s=>(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ)
   let α:ℤ→ℝ→ℝ:=λ k s =>
    if 0<cH s then (2:ℝ)^((6:ℝ)*(k:ℝ)/5) *(vl {x:R3 | (2:ℝ)^k*cH s≤‖H s x‖∧‖H s x‖<(2:ℝ)^(k+1)*cH s}).toReal else 0
   ∀ k:ℤ,Msb (uncurry (q7 H k)) ∧(∀ s,MemLp (q7 H k s) 2 vl) ∧Integrable (λ s=>q5 (q7 H k s)) vl ∧Msb (α k) ∧(∀ s,0≤α k s∧α k s≤1) ∧Integrable (λ s=>cH s^2*α k s) vl ∧(∀ s,Integrable (q7 H k s) vl) ∧(∀ s,Integrable (λ x:R3=>‖q7 H k s x‖^(3/2:ℝ)) vl) ∧Integrable (λ s=>(∫ x:R3,‖q7 H k s x‖)^2) vl ∧Integrable (λ s=>(∫ x:R3,‖q7 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl ∧
    Integrable (λ s=>‖q5 (q7 H k s)‖^2) vl ∧
    (∫ s,(∫ x:R3,‖q7 H k s x‖)^2)≤4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,(∫ x:R3,‖q7 H k s x‖^(3/2:ℝ))^(4/3:ℝ))≤4*((2:ℝ)^((k:ℝ)/5))^2*∫ s,cH s^2*α k s ∧
    (∫ s,‖q5 (q7 H k s)‖^2)≤4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
  intro H hHm hHsupp hH2 hH65 hH65_L2 cH α k
  have pi:Msb cH:=
   (((cN.measurable.comp hHm).pow_const (6/5:ℝ)).stronglyMeasurable.integral_prod_right.measurable).pow_const (5/6:ℝ)
  have v4:∀ s,0≤cH s:=λ s=>rNN (iN λ _=>rNN (nN _) _) _
  have v3:∀ s,cH s^2=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/3:ℝ):=λ s=>by
   dsimp only [cH];rw[← rpow_natCast,← rpow_mul (iN λ _=>rNN (nN _) _)];congr 1;norm_num
  have v5:∀ s,cH s^(6/5:ℝ)=∫ x:R3,‖H s x‖^(6/5:ℝ):=λ s=>by
   dsimp only [cH];rw[← rpow_mul (iN λ _=>rNN (nN _) _)];norm_num
  let pf:Set (ℝ × R3):={p | 0<cH p.1∧(2:ℝ)^k*cH p.1≤‖H p.1 p.2‖∧‖H p.1 p.2‖<(2:ℝ)^(k+1)*cH p.1}
  have pk:MsS pf:=
   (mLt mC (pi.comp mFst)).inter
    ((mLe (mC.mul (pi.comp mFst)) (cN.measurable.comp hHm)).inter
     (mLt (cN.measurable.comp hHm) (mC.mul (pi.comp mFst))))
  have hd:Msb (uncurry (q7 H k)):=by
   have heq:uncurry (q7 H k)=pf.indicator (uncurry H):=by ext ⟨s,x⟩;simp[q7,pf,cH,indicator]
   rw[heq];exact hHm.indicator pk
  have uv:∀ s x,‖q7 H k s x‖≤‖H s x‖:=λ s x=>by
   dsimp only [q7];split_ifs
   ·exact le_rfl
   ·rw[nZ];exact nN _
  have pq:∀ s,MemLp (q7 H k s) 2 vl:=λ s =>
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
    rw[← eFi (hH65 s) (oF λ _=>rNN (nN _) _),v5 s]
   rw[uc,mul_rpow (by positivity) hcs.le,eRm (by positivity)] at h7
   have v2:eR (cH s^(6/5:ℝ))≠0:=
    (eRpos.mpr (rpow_pos_of_pos hcs _)).ne'
   have v1:eR (cH s^(6/5:ℝ))≠⊤:=eNt;have u0:(0:ℝ)<((2:ℝ)^k)^(6/5:ℝ):=by positivity
   have vd:eR (((2:ℝ)^k)^(6/5:ℝ))≠0:=(eRpos.mpr u0).ne'
   have hmul:eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)≤1:=by
    have h1:eR (cH s^(6/5:ℝ))*(eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)) ≤ eR (cH s^(6/5:ℝ))*1:=by
     rw[mul_one,← mul_assoc,mul_comm (eR (cH s^(6/5:ℝ)))];exact h7
    exact (ENNReal.mul_le_mul_iff_right v2 v1).mp h1
   calc
    vl (Ek s)
     = (eR (((2:ℝ)^k)^(6/5:ℝ)))⁻¹ *
       (eR (((2:ℝ)^k)^(6/5:ℝ))*vl (Ek s)):=by
      rw[← mul_assoc,ENNReal.inv_mul_cancel vd eNt,one_mul]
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
    hH65_L2.congr (oF λ s=>(v3 s).symm)
   refine ud.mono' ((pi.pow_const 2).mul hα_m').aestronglyMeasurable (oF λ s=>?_);rw[rN (mN (sN _) (hα_bd s).1)];exact mL1 (sN _) (hα_bd s).2
  have h5:∀ (p:ℝ),1≤p→p≤2→∀ s,Integrable (λ x:R3=>‖q7 H k s x‖^p) vl ∧(∫ x:R3,‖q7 H k s x‖^p)^(2/p) ≤
     4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*(cH s^2*α k s):=by
   intro p hp1 hp2 s;have hp0:0<p:=by linarith
   by_cases hcs:0<cH s
   ·have ho:vl (Ek s)≠⊤:=(lt_of_le_of_lt (pg s hcs) ENNReal.ofReal_lt_top).ne
    have p4:Integrable (λ x:R3=>(Ek s).indicator (λ _=>((2:ℝ)^(k+1)*cH s)^p) x) vl:=
     (iiIff (hi s)).mpr (iOC (hs:=ho))
    have u8:Msb (q7 H k s):=hd.comp (mC.prodMk mId)
    have pp:∀ x,‖q7 H k s x‖^p≤(Ek s).indicator (λ _=>((2:ℝ)^(k+1)*cH s)^p) x:=λ x=>by
     by_cases hx:x∈Ek s
     ·rw[iM hx]
      have heq:q7 H k s x=H s x:=by dsimp only [q7];rw[if_pos ⟨hcs,hx.1,hx.2⟩]
      rw[heq];exact rLP (nN _) hx.2.le hp0.le
     ·rw[iNM hx]
      have heq:q7 H k s x=0:=by dsimp only [q7];rw[if_neg (λ h=>hx ⟨h.2.1,h.2.2⟩)]
      rw[heq,nZ,rZR hp0.ne']
    have pr:Integrable (λ x:R3=>‖q7 H k s x‖^p) vl:=
     p4.mono' ((cN.measurable.comp u8).pow_const p).aestronglyMeasurable
      (oF λ x=>by rw[rN (rNN (nN _) _)];exact pp x)
    refine ⟨pr,?_⟩
    have p0:∫ x:R3,‖q7 H k s x‖^p≤((2:ℝ)^(k+1)*cH s)^p*(vl (Ek s)).toReal:=by
     calc
      ∫ x:R3,‖q7 H k s x‖^p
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
     (∫ x:R3,‖q7 H k s x‖^p)^(2/p)
      ≤ ((2:ℝ)^p*(2:ℝ)^((k:ℝ)*(p-6/5))*cH s^p*α k s)^(2/p):=
       rLP (iN λ _=>rNN (nN _) _) p0 (by positivity)
     _=4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*cH s^2*(α k s)^(2/p):=by
       rw[mul_rpow (by positivity) (hα_bd s).1,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),
        ← rpow_mul (by norm_num:(0:ℝ)≤2),← rpow_mul (by norm_num:(0:ℝ)≤2),
        ← rpow_mul (v4 s)]
       have h1:p*(2/p)=2:=by field_simp [hp0.ne']
       have h2:(2:ℝ)^(p*(2/p))=4:=by rw[h1];norm_num
       have h3:(2:ℝ)^((k:ℝ)*(p-6/5)*(2/p))=((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:ℝ)≤2)];congr 1;field_simp [hp0.ne'];ring
       have h4:cH s^(p*(2/p))=cH s^2:=by rw[h1,rpow_two]
       rw[h2,h3,h4]
     _≤4*((2:ℝ)^((k:ℝ)*(1-6/(5*p))))^2*(cH s^2*α k s):=by
       rw[mul_assoc (4*_)]
       refine mL (mL ?_ (sN _)) (by positivity)
       have x4:(1:ℝ)≤2/p:=(one_le_div hp0).mpr hp2
       calc
        (α k s)^(2/p)≤(α k s)^(1:ℝ):=
          rpow_le_rpow_of_exponent_ge' (hα_bd s).1 (hα_bd s).2 zero_le_one x4
        _=α k s:=rpow_one _
   ·have h0:∀ x,q7 H k s x=0:=λ x=>by dsimp only [q7];rw[if_neg (λ h=>hcs h.1)]
    have h0p:∀ x:R3,‖q7 H k s x‖^p=0:=λ x=>by simp[h0 x,rZR hp0.ne']
    simp_rw [h0p];refine ⟨integrable_zero _ _ _,?_⟩;rw[integral_zero,rZR (by positivity:(2/p:ℝ)≠0)];exact mN (by positivity) (mN (sN _) (hα_bd s).1)
  have ve:∀ s,Integrable (q7 H k s) vl:=λ s=>by
   have h:=(h5 1 le_rfl (by norm_num) s).1
   have hm:ASM (q7 H k s) vl:=
    (hd.comp (mC.prodMk mId)).aestronglyMeasurable
   exact (h.congr (oF λ x=>by dsimp only;rw[rpow_one])).mono' hm (oF λ _=>le_rfl)
  have ug:∀ s,Integrable (λ x:R3=>‖q7 H k s x‖^(3/2:ℝ)) vl:=λ s =>
   (h5 (3/2) (by norm_num) (by norm_num) s).1
  have hp:Integrable (λ s=>(∫ x:R3,‖q7 H k s x‖)^2) vl:=by
   have hsm:ASM (λ s=>(∫ x:R3,‖q7 H k s x‖)^2) vl:=
    ((show SMs (λ p:ℝ × R3=>‖q7 H k p.1 p.2‖) from
     (cN.measurable.comp hd).stronglyMeasurable).integral_prod_right.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(-(k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (sN _)];have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have hf:Integrable (λ s=>(∫ x:R3,‖q7 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl:=by
   have hsm:ASM (λ s=>(∫ x:R3,‖q7 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) vl:=
    (((show SMs (λ p:ℝ × R3=>‖q7 H k p.1 p.2‖^(3/2:ℝ)) from
     ((cN.measurable.comp hd).pow_const (3/2:ℝ)).stronglyMeasurable).integral_prod_right.measurable).pow_const (4/3:ℝ)).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^((k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (rNN (iN λ _=>rNN (nN _) _) _)];have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have h6:Integrable (λ s=>‖q5 (q7 H k s)‖^2) vl:=by
   have hsm:ASM (λ s=>‖q5 (q7 H k s)‖^2) vl:=
    ((q8 hd pq).norm.pow 2).aestronglyMeasurable
   refine (hα_int.const_mul (4*((2:ℝ)^(2*(k:ℝ)/5))^2)).mono' hsm (oF λ s=>?_);rw[rN (sN _),wf (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  have pe:Integrable (λ s=>q5 (q7 H k s)) vl:=by
   have hsm:ASM (λ s=>q5 (q7 H k s)) vl:=
    (q8 hd pq).aestronglyMeasurable
   have vh:∀ s∉Icc a b,q5 (q7 H k s)=0:=λ s hs=>by
    have h0:q7 H k s=0:=by ext x;simp[q7,hHsupp s hs]
    rw[h0,z4]
   have p4:Integrable (λ s=>(Icc a b).indicator (λ s=>1+‖q5 (q7 H k s)‖^2) s) vl:=
    (iiIff mIcc).mpr
     ((iOC (hs:=measure_Icc_lt_top.ne)).add h6.integrableOn)
   refine p4.mono' hsm (oF λ s=>?_)
   by_cases hs:s∈Icc a b
   ·rw[iM hs];nlinarith [sN (‖q5 (q7 H k s)‖-1)]
   ·rw[iNM hs,vh s hs,nZ]
  have v8:(∫ s,(∫ x:R3,‖q7 H k s x‖)^2)≤4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo hp (hα_int.const_mul _) λ s=>?_;have h:=(h5 1 le_rfl (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:ℝ)*(1-6/(5*1))=-(k:ℝ)/5 by ring] at h
  have ue:(∫ s,(∫ x:R3,‖q7 H k s x‖^(3/2:ℝ))^(4/3:ℝ)) ≤
    4*((2:ℝ)^((k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo hf (hα_int.const_mul _) λ s=>?_;have h:=(h5 (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:ℝ)/(3/2:ℝ)=4/3 by norm_num,show (k:ℝ)*(1-6/(5*(3/2:ℝ)))=(k:ℝ)/5 by ring] at h
  have v7:(∫ s,‖q5 (q7 H k s)‖^2)≤4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cH s^2*α k s:=by
   rw[← iCM];refine iMo h6 (hα_int.const_mul _) λ s=>?_;rw[wf (pq s)];have h:=(h5 2 (by norm_num) le_rfl s).2;simp only[rpow_two,div_self (by norm_num:(2:ℝ)≠0),rpow_one] at h;rwa [show (k:ℝ)*(1-6/(5*2:ℝ))=2*(k:ℝ)/5 by ring] at h
  exact ⟨hd,pq,pe,hα_m',hα_bd,hα_int,ve,ug,hp,hf,h6,v8,ue,v7⟩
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
   have vu:PairwiseDisjoint (S:Set ℤ) Ek:=by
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
     have x5:∫⁻ x,eR (‖H s x‖^(6/5:ℝ))<⊤:=by
      rw[← eFi (hH65 s) (oF λ _=>rNN (nN _) _)];exact ENNReal.ofReal_lt_top
     intro htop;rw[htop,ENNReal.mul_top (eRpos.mpr (by positivity)).ne'] at h7;exact not_top_lt (lt_of_le_of_lt h7 x5)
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
       (integral_biUnion_finset S (λ k _=>hi k) vu (λ k _=>(hH65 s).integrableOn)).symm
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
 have pu:∀ j k m:ℤ,‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖ ≤
    4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
     ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
    (AF k*BG m):=by
  intro j k m;have hFk:=hFp k;have hGm':=hGp m
  have xi:√(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(k:ℝ)/5)*AF k:=by
   have heq:(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^2) =
     ∫ s,(∫ x:R3,‖q7 F k s x‖)^2:=by
    congr 1;ext s;congr 1;exact iCA ((qq (hFk.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
   rw[heq]
   calc
    √(∫ s,(∫ x:R3,‖q7 F k s x‖)^2)
     ≤ √(4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cF s^2*αF k s):=
      rSqL hFk.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(k:ℝ)/5)*AF k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xg:√(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^2) ≤
    2*(2:ℝ)^(-(m:ℝ)/5)*BG m:=by
   have heq:(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^2) =
     ∫ t,(∫ x:R3,‖q7 G m t x‖)^2:=by
    congr 1;ext t;congr 1;exact iCA ((qq (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
   rw[heq]
   calc
    √(∫ t,(∫ x:R3,‖q7 G m t x‖)^2)
     ≤ √(4*((2:ℝ)^(-(m:ℝ)/5))^2*∫ t,cG t^2*αG m t):=
      rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:ℝ)^(-(m:ℝ)/5)*BG m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xh:√(∫ s,‖q5 (q7 F k s)‖^2)≤2*(2:ℝ)^(2*(k:ℝ)/5)*AF k:=by
   calc
    √(∫ s,‖q5 (q7 F k s)‖^2)
     ≤ √(4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cF s^2*αF k s):=
      rSqL hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(k:ℝ)/5)*AF k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xf:√(∫ t,‖q5 (q7 G m t)‖^2)≤2*(2:ℝ)^(2*(m:ℝ)/5)*BG m:=by
   calc
    √(∫ t,‖q5 (q7 G m t)‖^2)
     ≤ √(4*((2:ℝ)^(2*(m:ℝ)/5))^2*∫ t,cG t^2*αG m t):=
      rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:ℝ)^(2*(m:ℝ)/5)*BG m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:ℝ)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have x8:‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖ ≤
    4*C0*(2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
   have h1:=vk j hFk.2.2.1 hGm'.2.2.1 (λ s=>(hFk.2.2.2.2.2.2.1 s).congr (qq (hFk.2.1 s)).symm) (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qq (hGm'.2.1 t)).symm) (hFk.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
     dsimp only;congr 1;exact iCA ((qq (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
    (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
     dsimp only;congr 1;exact iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   refine h1.trans ?_;have hC01:(4*π)^(-(3/2:ℝ))≤C0:=lML _ _
   calc
    (4*π)^(-(3/2:ℝ))*(2:ℝ)^(-(j:ℝ)/2) *
      √(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^2) *
      √(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^2)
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
   have vr:Integrable (λ s=>(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) vl:=
    p4.mono' (((h1m.aemeasurable.pow_const _).mul (h2m.aemeasurable.pow_const _)).aestronglyMeasurable) (oF λ s=>by
     rw[rN (mN (rNN (iN λ _=>nN _) _) (rNN (nN _) _))];exact ur s)
   refine ⟨vr,?_⟩;have vv:Real.HolderConjugate 3 (3/2:ℝ):=by rw[Real.holderConjugate_iff];constructor <;> norm_num
   have x3:=ENNReal.lintegral_mul_le_Lp_mul_Lq vl vv ((h1m.aemeasurable.pow_const (2/3:ℝ)).ennreal_ofReal) ((h2m.aemeasurable.pow_const (4/3:ℝ)).ennreal_ofReal)
   have x2:∫⁻ s,eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) = eR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)):=
    (eFi vr (oF λ _=>by positivity)).symm
   have vt:(∫⁻ s,(eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)))^(3:ℝ))^(1/3:ℝ) ≤ eR (I1^(1/3:ℝ)):=by
    have heq:∀ s,(eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)))^(3:ℝ) = eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^2):=λ s=>by
     rw[eRp (by positivity) (by norm_num),← rpow_mul (iN λ _=>nN _)];norm_num
    simp_rw [heq];rw[← eFi h1i (oF λ _=>sN _),eRp (iN λ _=>sN _) (by norm_num)];exact eRl (rLP (iN λ _=>sN _) h1b (by norm_num))
   have vs:(∫⁻ s,(eR (‖P s‖^(4/3:ℝ)))^(3/2:ℝ))^(1/(3/2:ℝ)) ≤ eR (I2^(2/3:ℝ)):=by
    have heq:∀ s,(eR (‖P s‖^(4/3:ℝ)))^(3/2:ℝ)=eR (‖P s‖^2):=λ s=>by
     rw[eRp (by positivity) (by norm_num),← rpow_mul (nN _)];norm_num
    simp_rw [heq]
    rw[← eFi h2i (oF λ _=>sN _),
     show (1:ℝ)/(3/2:ℝ)=2/3 by norm_num,
     eRp (iN λ _=>sN _) (by norm_num)]
    exact eRl (rLP (iN λ _=>sN _) h2b (by norm_num))
   have vw:eR (∫ s,(∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) ≤ eR (I1^(1/3:ℝ)*I2^(2/3:ℝ)):=by
    rw[← x2,eRm (rNN hI1 _)]
    have up:∀ s,eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ)*‖P s‖^(4/3:ℝ)) = eR ((∫ x:R3,‖(P s:R3→ℂ) x‖)^(2/3:ℝ))*eR (‖P s‖^(4/3:ℝ)):=λ s =>
     eRm (by positivity)
    simp_rw [up];exact x3.trans (mul_le_mul' vt vs)
   exact (eRle (mN (rNN hI1 _) (rNN hI2 _))).mp vw
  have um:=h8 (λ s=>q5 (q7 F k s)) (4*((2:ℝ)^(-(k:ℝ)/5))^2*∫ s,cF s^2*αF k s) (4*((2:ℝ)^(2*(k:ℝ)/5))^2*∫ s,cF s^2*αF k s) (hFk.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
    dsimp only;congr 1;exact iCA ((qq (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hFk.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ s x=>‖q7 F k s x‖) from cN.measurable.comp hFk.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF λ s=>iCA ((qq (hFk.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hFk.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^2)=∫ s,(∫ x:R3,‖q7 F k s x‖)^2:=by congr 1;ext s;congr 1;exact iCA ((qq (hFk.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
    rw[heq];exact hFk.2.2.2.2.2.2.2.2.2.2.2.1)
   hFk.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN (by positivity) (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
   (mN (by positivity) (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
  have ul:=h8 (λ t=>q5 (q7 G m t)) (4*((2:ℝ)^(-(m:ℝ)/5))^2*∫ t,cG t^2*αG m t) (4*((2:ℝ)^(2*(m:ℝ)/5))^2*∫ t,cG t^2*αG m t) (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
    dsimp only;congr 1;exact iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ t x=>‖q7 G m t x‖) from cN.measurable.comp hGm'.1).stronglyMeasurable.integral_prod_right.aestronglyMeasurable).congr
    (oF λ t=>iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.1.aestronglyMeasurable.norm
   (by
    have heq:(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^2)=∫ t,(∫ x:R3,‖q7 G m t x‖)^2:=by congr 1;ext t;congr 1;exact iCA ((qq (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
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
  have vg:√(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *‖q5 (q7 F k s)‖^(4/3:ℝ))≤2*(2:ℝ)^((k:ℝ)/5)*AF k:=
   (rSqL um.2).trans_eq (p3 k _ (iN λ s=>mN (sN _) (hFk.2.2.2.2.1 s).1))
  have vf:√(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *‖q5 (q7 G m t)‖^(4/3:ℝ))≤2*(2:ℝ)^((m:ℝ)/5)*BG m:=
   (rSqL ul.2).trans_eq (p3 m _ (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have x7:‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+2*(m:ℝ))/5)*(AF k*BG m):=by
   have h2:=hTj_32_2 j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))
    hFk.2.2.1 hGm'.2.2.1
    (λ s=>(hFk.2.2.2.2.2.2.1 s).congr (qq (hFk.2.1 s)).symm)
    um.1 hGm'.2.2.2.2.2.2.2.2.2.2.1
   refine h2.trans ?_;have hC02:C32≤C0:=(lML _ _).trans (lMR _ _)
   calc
    C32*(2:ℝ)^(3*(j:ℝ)/4) *
      √(∫ s,(∫ x:R3,‖((q5 (q7 F k s):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *
       ‖q5 (q7 F k s)‖^(4/3:ℝ)) *
      √(∫ t,‖q5 (q7 G m t)‖^2)
     ≤ C0*(2:ℝ)^(3*(j:ℝ)/4)*(2*(2:ℝ)^((k:ℝ)/5)*AF k) *
      (2*(2:ℝ)^(2*(m:ℝ)/5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ)/4)*(2:ℝ)^((k:ℝ)/5)*(2:ℝ)^(2*(m:ℝ)/5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+2*(m:ℝ))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have x6:‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+(2*(k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
   have h3:=hTj_2_32 j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))
    hFk.2.2.1 hGm'.2.2.1 hFk.2.2.2.2.2.2.2.2.2.2.1
    (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qq (hGm'.2.1 t)).symm)
    ul.1
   refine h3.trans ?_;have hC03:C23≤C0:=(lMR _ _).trans (lMR _ _)
   calc
    C23*(2:ℝ)^(3*(j:ℝ)/4) *
      √(∫ s,‖q5 (q7 F k s)‖^2) *
      √(∫ t,(∫ x:R3,‖((q5 (q7 G m t):L2R3):R3→ℂ) x‖)^(2/3:ℝ) *
       ‖q5 (q7 G m t)‖^(4/3:ℝ))
     ≤ C0*(2:ℝ)^(3*(j:ℝ)/4)*(2*(2:ℝ)^(2*(k:ℝ)/5)*AF k) *
      (2*(2:ℝ)^((m:ℝ)/5)*BG m):=by gcongr
    _=4*C0*((2:ℝ)^(3*(j:ℝ)/4)*(2:ℝ)^(2*(k:ℝ)/5)*(2:ℝ)^((m:ℝ)/5)) *
      (AF k*BG m):=by ring
    _=4*C0*(2:ℝ)^(3*(j:ℝ)/4+(2*(k:ℝ)+(m:ℝ))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:ℝ)<2),← rpow_add (by norm_num:(0:ℝ)<2)]
      congr 2;ring
  have vx:‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖ ≤
    4*C0*(2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)*(AF k*BG m):=by
   rcases le_total (k:ℝ) (m:ℝ) with hkm | hmk
   ·rw[min_eq_left hkm,show (k:ℝ)+(m:ℝ)+(k:ℝ)=2*(k:ℝ)+(m:ℝ) by ring];exact x6
   ·rw[min_eq_right hmk,show (k:ℝ)+(m:ℝ)+(m:ℝ)=(k:ℝ)+2*(m:ℝ) by ring];exact x7
  rw[mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (mN (rSqN _) (rSqN _))];exact le_min x8 vx
 let FK:ℕ→ℝ→R3→ℂ:=λ K₀ s x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 F k s x;let GK:ℕ→ℝ→R3→ℂ:=λ K₀ t x=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q7 G m t x
 have hc:∀ K₀ s,q5 (FK K₀ s)=∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 F k s):=λ K₀ s =>
  zr _ _ (λ k _=>(hFp k).2.1 s)
 have h9:∀ K₀ t,q5 (GK K₀ t)=∑ m∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 G m t):=λ K₀ t =>
  zr _ _ (λ m _=>(hGp m).2.1 t)
 have pc:∀ J₀ K₀:ℕ,‖∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q5 (FK K₀ s)) (λ t=>q5 (GK K₀ t))‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro J₀ K₀;set SJ:=fIcc (-(J₀:ℤ)) J₀;set SK:=fIcc (-(K₀:ℤ)) K₀
  have pd:∀ j:ℤ,Tj j (λ s=>q5 (FK K₀ s)) (λ t=>q5 (GK K₀ t)) =
     ∑ k∈SK,∑ m∈SK,Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t)):=by
   intro j;unfold Tj
   have uw:∀ t:ℝ,(∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (q5 (FK K₀ s)),q1 (-t) (q5 (GK K₀ t))⟫_ℂ) =
     ∑ k∈SK,∑ m∈SK,∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ:=by
    intro t
    have hpt:∀ s,⟪q1 (-s) (q5 (FK K₀ s)),q1 (-t) (q5 (GK K₀ t))⟫_ℂ =
      ∑ k∈SK,∑ m∈SK,⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ:=λ s=>by
     rw[hc,h9,map_sum,map_sum,sum_inner];refine fSC rfl λ k _=>inner_sum _ _ _
    simp_rw [hpt]
    have ph:∀ k∈SK,∀ m∈SK,IgO (λ s=>⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=λ k _ m _=>by
     have hsm:ASM (λ s=>⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ) (vl.restrict (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j))):=
      (q3 (hFp k).2.2.1.aestronglyMeasurable.restrict).inner
       aestronglyMeasurable_const
     have p4:IgO (λ s=>‖q5 (q7 G m t)‖*‖q5 (q7 F k s)‖) (Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j)) vl:=
      ((hFp k).2.2.1.norm.const_mul ‖q5 (q7 G m t)‖).integrableOn
     exact p4.mono' hsm (oF λ s =>
      calc
       ‖⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ‖
        ≤ ‖q1 (-s) (q5 (q7 F k s))‖*‖q1 (-t) (q5 (q7 G m t))‖:=nILN _ _
       _=‖q5 (q7 G m t)‖*‖q5 (q7 F k s)‖:=by rw[(q1 (-s)).norm_map,(q1 (-t)).norm_map,mul_comm])
    rw[intFS SK (λ k hk=>iFS SK (λ m hm=>ph k hk m hm))];refine fSC rfl λ k hk=>intFS SK (λ m hm=>ph k hk m hm)
   simp_rw [uw]
   have hu:∀ k∈SK,∀ m∈SK,Integrable (λ t=>∫ s in Ioc (t-(2:ℝ)^(j+1)) (t-(2:ℝ)^j),⟪q1 (-s) (q5 (q7 F k s)),q1 (-t) (q5 (q7 G m t))⟫_ℂ) vl:=λ k _ m _=>by
    set D:Set (ℝ × ℝ):={z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
    have xb:MsS D:=
     (mLe mC (mFst.sub mSnd)).inter
      (mLt (mFst.sub mSnd) mC)
    have vm:Integrable (λ z:ℝ × ℝ =>
      D.indicator (λ z=>⟪q1 (-z.2) (q5 (q7 F k z.2)),q1 (-z.1) (q5 (q7 G m z.1))⟫_ℂ) z)
      (vl.prod vl):=by
     have hsm:ASM (λ z:ℝ × ℝ =>
       D.indicator (λ z=>⟪q1 (-z.2) (q5 (q7 F k z.2)),q1 (-z.1) (q5 (q7 G m z.1))⟫_ℂ) z)
       (vl.prod vl):=
      (AEStronglyMeasurable.inner (𝕜:=ℂ)
       (q3 (hFp k).2.2.1.aestronglyMeasurable).comp_snd
       (q3 (hGp m).2.2.1.aestronglyMeasurable).comp_fst).indicator xb
     refine ((hGp m).2.2.1.norm.mul_prod (hFp k).2.2.1.norm).mono' hsm (oF λ z=>?_)
     by_cases hz:z∈D
     ·rw[iM hz]
      calc
       _≤‖q1 (-z.2) (q5 (q7 F k z.2))‖*‖q1 (-z.1) (q5 (q7 G m z.1))‖:=nILN _ _
       _=‖q5 (q7 G m z.1)‖*‖q5 (q7 F k z.2)‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
     ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
    refine vm.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mem_setOf_eq,Set.mem_Ioc];have ps:((2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)) ↔(t-(2:ℝ)^(j+1)<s∧s≤t-(2:ℝ)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:ℝ)^j≤t-s∧t-s<(2:ℝ)^(j+1)
    ·rw[if_pos h,if_pos (ps.mp h)]
    ·rw[if_neg h,if_neg (λ h'=>h (ps.mpr h'))]
   rw[intFS SK (λ k hk=>iFS SK (λ m hm=>hu k hk m hm))];refine fSC rfl λ k hk=>intFS SK (λ m hm=>hu k hk m hm)
  calc
   ‖∑ j∈SJ,Tj j (λ s=>q5 (FK K₀ s)) (λ t=>q5 (GK K₀ t))‖
    = ‖∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖:=by
     congr 1
     simp_rw [pd]
     rw[Finset.sum_comm]
     refine fSC rfl λ k _=>Finset.sum_comm
   _≤∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      ‖Tj j (λ s=>q5 (q7 F k s)) (λ t=>q5 (q7 G m t))‖:=by
     refine (norm_sum_le _ _).trans (fSL λ k _=>?_)
     exact (norm_sum_le _ _).trans (fSL λ m _=>norm_sum_le _ _)
   _≤∑ k∈SK,∑ m∈SK,∑ j∈SJ,
      (4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
       ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
       (AF k*BG m)):=
     fSL λ k _=>fSL λ m _=>fSL λ j _=>pu j k m
   _≤∑ k∈SK,∑ m∈SK,(4*C0*7)*((2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m)):=by
     refine fSL λ k _=>fSL λ m _=>?_
     have vj:(∑ j∈SJ,
       4*C0*min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
        ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5)) *
        (AF k*BG m)) =
       (4*C0)*(∑ j∈SJ,
        min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
         ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5))) *
        (AF k*BG m):=by
      rw[← Finset.sum_mul,← fMS]
     rw[vj]
     have vq:=v0 SJ k m
     calc
      (4*C0)*(∑ j∈SJ,
        min ((2:ℝ)^(-(j:ℝ)/2-((k:ℝ)+(m:ℝ))/5))
         ((2:ℝ)^(3*(j:ℝ)/4+((k:ℝ)+(m:ℝ)+min (k:ℝ) (m:ℝ))/5))) *
        (AF k*BG m)
       ≤ (4*C0)*(7*(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25))*(AF k*BG m):=by
        have vc:0≤AF k*BG m:=mN (rSqN _) (rSqN _)
        exact mR (mL vq (by positivity)) vc
      _=(4*C0*7)*((2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m)):=by ring
   _=(4*C0*7)*∑ k∈SK,∑ m∈SK,(2:ℝ)^(-|(k:ℝ)-(m:ℝ)|/25)*(AF k*BG m):=by rw[fMS];refine fSC rfl λ k _=>(fMS _ _ _).symm
   _≤(4*C0*7)*(80*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2)):=
     mL (vi K₀ (λ _=>rSqN _) (λ _=>rSqN _)) (by positivity)
   _≤C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
     have h1:=rSqL (u5 K₀);have h2:=rSqL (u4 K₀);dsimp only [C_KT]
     calc
      (4*C0*7)*(80*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2))
       = (4*C0*7*80)*√(∑ k∈SK,AF k^2)*√(∑ m∈SK,BG m^2):=by ring
      _≤(4*C0*7*80) *
        √(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *
        √(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by gcongr
 have uq:∀ K₀:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q1 (-s) (q5 (FK K₀ s)),q1 (-t) (q5 (GK K₀ t))⟫_ℂ‖ ≤
    C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro K₀;set SK:=fIcc (-(K₀:ℤ)) K₀
  have hn:Integrable (λ s=>q5 (FK K₀ s)) vl:=by
   have heq:(λ s=>q5 (FK K₀ s))=λ s=>∑ k∈SK,q5 (q7 F k s):=funext (hc K₀);rw[heq];exact iFS SK λ k _=>(hFp k).2.2.1
  have hl:Integrable (λ t=>q5 (GK K₀ t)) vl:=by
   have heq:(λ t=>q5 (GK K₀ t))=λ t=>∑ m∈SK,q5 (q7 G m t):=funext (h9 K₀);rw[heq];exact iFS SK λ m _=>(hGp m).2.2.1
  have px:∀ s∉Icc a b,q5 (FK K₀ s)=0:=λ s hs=>by
   have h0:FK K₀ s=0:=by ext x;dsimp only [FK];exact fSZ λ k _=>by simp[q7,hFsupp s hs]
   rw[h0,z4]
  have pw:∀ t∉Icc a b,q5 (GK K₀ t)=0:=λ t ht=>by
   have h0:GK K₀ t=0:=by ext x;dsimp only [GK];exact fSZ λ m _=>by simp[q7,hGsupp t ht]
   rw[h0,z4]
  let Φ:ℝ × ℝ→ℂ:=λ z=>⟪q1 (-z.2) (q5 (FK K₀ z.2)),q1 (-z.1) (q5 (GK K₀ z.1))⟫_ℂ
  have hΦ_int:Integrable Φ (vl.prod vl):=by
   have hsm:ASM Φ (vl.prod vl):=
    AEStronglyMeasurable.inner
     (q3 hn.aestronglyMeasurable).comp_snd
     (q3 hl.aestronglyMeasurable).comp_fst
   refine (hl.norm.mul_prod hn.norm).mono' hsm (oF λ z=>?_)
   calc
    ‖Φ z‖≤‖q1 (-z.2) (q5 (FK K₀ z.2))‖*‖q1 (-z.1) (q5 (GK K₀ z.1))‖:=nILN _ _
    _=‖q5 (GK K₀ z.1)‖*‖q5 (FK K₀ z.2)‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
  let DJ:ℕ→Set (ℝ × ℝ):=λ J₀=>{z | (2:ℝ)^(-(J₀:ℤ))≤z.1-z.2∧z.1-z.2<(2:ℝ)^((J₀:ℤ)+1)};let pb:Set (ℝ × ℝ):={z | 0<z.1-z.2}
  have vz:∀ J₀,MsS (DJ J₀):=λ J₀ =>
   (mLe mC (mFst.sub mSnd)).inter
    (mLt (mFst.sub mSnd) mC)
  have uf:MsS pb:=mLt mC (mFst.sub mSnd)
  have u3:∀ J₀:ℕ,∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q5 (FK K₀ s)) (λ t=>q5 (GK K₀ t)) =
     ∫ z:ℝ × ℝ,(DJ J₀).indicator Φ z ∂(vl.prod vl):=by
   intro J₀;let Dj:ℤ→Set (ℝ × ℝ):=λ j=>{z | (2:ℝ)^j≤z.1-z.2∧z.1-z.2<(2:ℝ)^(j+1)}
   have un:∀ j,MsS (Dj j):=λ j =>
    (mLe mC (mFst.sub mSnd)).inter
     (mLt (mFst.sub mSnd) mC)
   have pt:∀ j:ℤ,Tj j (λ s=>q5 (FK K₀ s)) (λ t=>q5 (GK K₀ t)) =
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
     have vp:(-(J₀:ℤ):ℝ)≤Real.logb 2 (z.1-z.2):=by
      have:=Real.logb_le_logb_of_le (by norm_num:(1:ℝ)<2) (by positivity) hz.1
      rw[hw] at this;push_cast at this ⊢;exact this
     have vo:Real.logb 2 (z.1-z.2)<((J₀:ℤ)+1:ℝ):=by
      have:=Real.logb_lt_logb (by norm_num:(1:ℝ)<2) hy hz.2
      rw[hw] at this;push_cast at this ⊢;exact this
     exact ⟨Int.le_floor.mpr (by exact_mod_cast vp),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast vo))⟩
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
   refine tDOM (λ z=>‖Φ z‖) (λ J₀=>(hΦ_int.indicator (vz J₀)).aestronglyMeasurable)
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
      have vn:(J₀:ℝ)<(2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have ub:(z.1-z.2)⁻¹<(2:ℝ)^J₀:=lt_trans (lt_of_lt_of_le hN2 hJ2) vn;rw[zpow_neg,zpow_natCast];exact le_of_lt ((inv_lt_comm₀ hz' (by positivity:(0:ℝ)<(2:ℝ)^J₀)).mp ub)
     have h2:z.1-z.2<(2:ℝ)^((J₀:ℤ)+1):=by
      have hJ1:(N1:ℝ)≤(J₀:ℝ):=by exact_mod_cast (lML N1 N2).trans hJ₀
      have vn:(J₀:ℝ)<(2:ℝ)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have xc:(2:ℝ)^J₀≤(2:ℝ)^((J₀:ℤ)+1):=by rw[zpow_add_one₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];linarith [pow_pos (by norm_num:(0:ℝ)<2) J₀]
      linarith
     exact ⟨h1,h2⟩
    dsimp only;rw[iM us]
   ·rw[iNM hz]
    refine tendsto_const_nhds.congr λ J₀=>?_;rw[iNM];intro us;exact hz (lt_of_lt_of_le (by positivity) us.1)
  have py:∫ z:ℝ × ℝ,pb.indicator Φ z ∂(vl.prod vl) =
    ∫ t in Icc a b,∫ s in Ioo a t,⟪q1 (-s) (q5 (FK K₀ s)),q1 (-t) (q5 (GK K₀ t))⟫_ℂ:=by
   rw[integral_prod _ (hΦ_int.indicator uf),← iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,← iInd mIoo]
    have uz:(λ s=>pb.indicator Φ (t,s)) =ᵐ[vl] (Ioo a t).indicator (λ s=>⟪q1 (-s) (q5 (FK K₀ s)),q1 (-t) (q5 (GK K₀ t))⟫_ℂ):=by
     have vy:∀ᵐ s:ℝ ∂vl,s≠a:=by rw[ae_iff];simp
     filter_upwards [vy] with s hsa;simp only[indicator,pb,Φ,mem_setOf_eq,mem_Ioo]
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
 let Φfull:ℝ × ℝ→ℂ:=λ z=>⟪q1 (-z.2) (q5 (F z.2)),q1 (-z.1) (q5 (G z.1))⟫_ℂ;let ΦK:ℕ→ℝ × ℝ→ℂ:=λ K₀ z=>⟪q1 (-z.2) (q5 (FK K₀ z.2)),q1 (-z.1) (q5 (GK K₀ z.1))⟫_ℂ
 have p8:Integrable (λ s=>q5 (F s)) vl:=
  hFL1.mono' (q8 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have p5:Integrable (λ t=>q5 (G t)) vl:=
  hGL1.mono' (q8 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have pv:∀ (H:ℝ→R3→ℂ) (K₀:ℕ) (s:ℝ) (x:R3),‖∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x‖≤‖H s x‖:=λ H K₀ s x=>by
  set cH:ℝ:=(∫ y:R3,‖H s y‖^(6/5:ℝ))^(5/6:ℝ)
  by_cases hcs:0<cH
  ·by_cases hfx:H s x=0
   ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x=0:=λ k _=>by
     dsimp only [q7];split_ifs <;> [exact hfx;rfl]
    rw[fSZ h0,hfx]
   ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/cH))
    have uh:∀ k:ℤ,k≠k0→q7 H k s x=0:=λ k hne=>by
     dsimp only [q7];rw[if_neg];rintro ⟨_,h1,h2⟩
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
     dsimp only [q7];split_ifs
     ·exact le_rfl
     ·rw[nZ];exact nN _
    ·rw[fSZ (λ k hk=>uh k (λ heq=>hk0 (heq ▸ hk))),nZ]
     exact nN _
  ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x=0:=λ k _=>by
    dsimp only [q7];rw[if_neg (λ h=>hcs h.1)]
   rw[fSZ h0,nZ];exact nN _
 have hh:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 vl) (hHk2:∀ k s,MemLp (q7 H k s) 2 vl) (K₀:ℕ) (s:ℝ),‖q5 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x)‖≤‖q5 (H s)‖:=λ H hH2 hHk2 K₀ s=>by
  have p2:MemLp (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x) 2 vl:=
   memLp_finset_sum _ λ k _=>hHk2 k s
  have hsq:‖q5 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x)‖^2≤‖q5 (H s)‖^2:=by
   rw[wf p2,wf (hH2 s)]
   exact iMo p2.norm.integrable_sq (hH2 s).norm.integrable_sq λ x =>
    pLP (nN _) (pv H K₀ s x) 2
  nlinarith [nN (q5 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x)),nN (q5 (H s))]
 have hg:∀ (H:ℝ→R3→ℂ) (hH2:∀ s,MemLp (H s) 2 vl) (hH65:∀ s,Integrable (λ x:R3=>‖H s x‖^(6/5:ℝ)) vl) (hHk2:∀ k s,MemLp (q7 H k s) 2 vl) (s:ℝ),Tendsto (λ K₀:ℕ=>q5 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x)) atTop (𝓝 (q5 (H s))):=by
  intro H hH2 hH65 hHk2 s;let HK:ℕ→R3→ℂ:=λ K₀ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x;set cH:ℝ:=(∫ x:R3,‖H s x‖^(6/5:ℝ))^(5/6:ℝ);rw[tendsto_iff_norm_sub_tendsto_zero]
  by_cases hcs:0<cH
  ·have hsq:∀ K₀:ℕ,‖q5 (HK K₀)-q5 (H s)‖^2=∫ x:R3,‖HK K₀ x-H s x‖^2:=λ K₀=>by
    have p2:MemLp (HK K₀) 2 vl:=memLp_finset_sum _ λ k _=>hHk2 k s;have p1:MemLp (λ x=>HK K₀ x-H s x) 2 vl:=p2.sub (hH2 s)
    have heq:q5 (HK K₀)-q5 (H s)=q5 (λ x=>HK K₀ x-H s x):=by
     apply Lp.ext;filter_upwards [Lp.coeFn_sub (q5 (HK K₀)) (q5 (H s)),qq p2,qq (hH2 s),qq p1] with x h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4]
    rw[heq,wf p1]
   have u6:Tendsto (λ K₀:ℕ=>∫ x:R3,‖HK K₀ x-H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw[h0]
    refine tDOM (λ x=>4*‖H s x‖^2) (λ K₀=>((memLp_finset_sum _ λ k _=>hHk2 k s).sub (hH2 s)).norm.integrable_sq.aestronglyMeasurable) ((hH2 s).norm.integrable_sq.const_mul 4) (λ K₀=>oF λ x=>by
      rw[rN (sN _)];have hle:‖HK K₀ x-H s x‖≤2*‖H s x‖:=(nS _ _).trans (by linarith [pv H K₀ s x]);nlinarith [pLP (nN _) hle 2])
     (oF λ x=>?_)
    by_cases hfx:H s x=0
    ·refine tendsto_const_nhds.congr λ K₀=>?_
     have h0':HK K₀ x=0:=fSZ λ k _=>by dsimp only [q7];split_ifs <;> [exact hfx;rfl]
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
     have v9:HK K₀ x=H s x:=by
      dsimp only [HK];rw[Finset.sum_eq_single k0]
      ·dsimp only [q7];rw[if_pos ⟨hcs,uk,uj⟩]
      ·intro k _ hne
       dsimp only [q7];rw[if_neg];rintro ⟨_,h1,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hlt)) hcs.le
        linarith
       ·have hle:=mR (zpow_le_zpow_right₀ (by norm_num:(1:ℝ)≤2) (iA1 hgt)) hcs.le
        linarith
      ·intro h;exact absurd u9 h
     simp[v9]
   have ui:=(Real.continuous_sqrt.tendsto 0).comp u6;rw[Real.sqrt_zero] at ui;exact ui.congr λ K₀=>by dsimp only [Function.comp_apply];rw[← hsq K₀,rSqS (nN _)]
  ·have hc0:∫ x:R3,‖H s x‖^(6/5:ℝ)=0:=by
    have hnn:0≤∫ x:R3,‖H s x‖^(6/5:ℝ):=iN λ _=>rNN (nN _) _
    by_contra hne
    exact hcs (rpow_pos_of_pos (lt_of_le_of_ne hnn (Ne.symm hne)) _)
   have x9:H s =ᵐ[vl] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (λ _=>rNN (nN _) _) (hH65 s)).mp hc0;filter_upwards [h] with x hx;simp only[Pi.zero_apply] at hx ⊢
    by_contra hne
    exact (rpow_pos_of_pos (norm_pos_iff.mpr hne) (6/5:ℝ)).ne' hx
   have hH0:q5 (H s)=0:=by
    apply Lp.ext;filter_upwards [qq (hH2 s),x9,Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x h1 h2 h3;rw[h1,h2,h3]
   have xa:∀ K₀,q5 (HK K₀)=0:=λ K₀=>by
    have h0:HK K₀=0:=by ext x;exact fSZ λ k _=>by dsimp only [q7];rw[if_neg (λ h=>hcs h.1)]
    rw[h0,z4]
   have x0:(λ K₀:ℕ=>‖q5 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 H k s x)-q5 (H s)‖) = λ _=>0:=funext λ K₀=>by change ‖q5 (HK K₀)-q5 (H s)‖=0;rw[xa K₀,hH0,sub_self,nZ]
   rw[x0];exact tendsto_const_nhds
 have pa:∀ K₀ s,‖q5 (FK K₀ s)‖≤‖q5 (F s)‖:=hh F hF2 (λ k s=>(hFp k).2.1 s);have p7:∀ K₀ t,‖q5 (GK K₀ t)‖≤‖q5 (G t)‖:=hh G hG2 (λ m t=>(hGp m).2.1 t)
 have p9:∀ s:ℝ,Tendsto (λ K₀=>q5 (FK K₀ s)) atTop (𝓝 (q5 (F s))):=
  hg F hF2 hF65 (λ k s=>(hFp k).2.1 s)
 have p6:∀ t:ℝ,Tendsto (λ K₀=>q5 (GK K₀ t)) atTop (𝓝 (q5 (G t))):=
  hg G hG2 hG65 (λ m t=>(hGp m).2.1 t)
 let hq:Set (ℝ × ℝ):={z | z.1∈Icc a b∧z.2∈Ioo a z.1}
 have pj:MsS hq:=
  (mIcc.preimage mFst).inter
   ((mLt mC mSnd).inter (mLt mSnd mFst))
 have ut:Tendsto (λ K₀:ℕ=>∫ z:ℝ × ℝ,hq.indicator (ΦK K₀) z ∂(vl.prod vl))
   atTop (𝓝 (∫ z:ℝ × ℝ,hq.indicator Φfull z ∂(vl.prod vl))):=by
  refine tDOM (λ z=>‖q5 (G z.1)‖*‖q5 (F z.2)‖) (λ K₀=>?_) (hGL1.mul_prod hFL1) (λ K₀=>oF λ z=>?_) (oF λ z=>?_)
  ·have vb:ASM (λ s=>q5 (FK K₀ s)) vl:=by
    have heq:(λ s=>q5 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 F k s):=funext (hc K₀);rw[heq];exact (iFS _ λ k _=>(hFp k).2.2.1).aestronglyMeasurable
   have va:ASM (λ t=>q5 (GK K₀ t)) vl:=by
    have heq:(λ t=>q5 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 G m t):=funext (h9 K₀);rw[heq];exact (iFS _ λ m _=>(hGp m).2.2.1).aestronglyMeasurable
   exact (AEStronglyMeasurable.inner (q3 vb).comp_snd (q3 va).comp_fst).indicator pj
  ·by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     ‖ΦK K₀ z‖
      ≤ ‖q1 (-z.2) (q5 (FK K₀ z.2))‖*‖q1 (-z.1) (q5 (GK K₀ z.1))‖:=nILN _ _
     _=‖q5 (GK K₀ z.1)‖*‖q5 (FK K₀ z.2)‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
     _≤‖q5 (G z.1)‖*‖q5 (F z.2)‖:=
       mul_le_mul (p7 K₀ z.1) (pa K₀ z.2) (nN _) (nN _)
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  ·by_cases hz:z∈hq
   ·simp only[iM hz,ΦK,Φfull]
    have h1:Tendsto (λ K₀=>q1 (-z.2) (q5 (FK K₀ z.2))) atTop (𝓝 (q1 (-z.2) (q5 (F z.2)))):=
     ((q1 (-z.2)).continuous.tendsto _).comp (p9 z.2)
    have h2:Tendsto (λ K₀=>q1 (-z.1) (q5 (GK K₀ z.1))) atTop (𝓝 (q1 (-z.1) (q5 (G z.1)))):=
     ((q1 (-z.1)).continuous.tendsto _).comp (p6 z.1)
    exact h1.inner h2
   ·simp[iNM hz]
 have hr:∀ (P Q:ℝ → L2R3),Integrable P vl→Integrable Q vl → ∫ z:ℝ × ℝ,hq.indicator (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl) =
   ∫ t in Icc a b,∫ s in Ioo a t,⟪q1 (-s) (P s),q1 (-t) (Q t)⟫_ℂ:=by
  intro P Q hP hQ
  have pl:Integrable (λ z:ℝ × ℝ =>
    hq.indicator (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have hsm:=(AEStronglyMeasurable.inner (𝕜:=ℂ) (q3 hP.aestronglyMeasurable).comp_snd (q3 hQ.aestronglyMeasurable).comp_fst).indicator pj;refine (hQ.norm.mul_prod hP.norm).mono' hsm (oF λ z=>?_)
   by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     _≤‖q1 (-z.2) (P z.2)‖*‖q1 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  rw[integral_prod _ pl,← iInd mIcc];congr 1;ext t
  by_cases ht:t∈Icc a b
  ·rw[iM ht,← iInd mIoo]
   congr 1;ext s;simp only[indicator,hq,mem_setOf_eq,ht,true_and]
  ·rw[iNM ht]
   have h0:∀ s,hq.indicator (λ z=>⟪q1 (-z.2) (P z.2),q1 (-z.1) (Q z.1)⟫_ℂ) (t,s)=0:=λ s=>by
    rw[iNM];intro h;exact ht h.1
   simp[h0]
 rw[← hr (λ s=>q5 (F s)) (λ t=>q5 (G t)) p8 p5];refine le_of_tendsto ut.norm (oF λ K₀=>?_)
 have hn:Integrable (λ s=>q5 (FK K₀ s)) vl:=by
  have heq:(λ s=>q5 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 F k s):=funext (hc K₀);rw[heq];exact iFS _ λ k _=>(hFp k).2.2.1
 have hl:Integrable (λ t=>q5 (GK K₀ t)) vl:=by
  have heq:(λ t=>q5 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q5 (q7 G m t):=funext (h9 K₀);rw[heq];exact iFS _ λ m _=>(hGp m).2.2.1
 rw[hr _ _ hn hl];exact uq K₀
lemma zn:
  ∃ C_D > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F:ℝ→R3→ℂ),Msb (uncurry F) → (∀ s∉Icc a b,F s=0) → (∀ s,MemLp (F s) 2 vl) → Integrable (λ s=>‖q5 (F s)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl → ‖∫ s in Icc a b,q1 (-s) (q5 (F s))‖^2 ≤
    C_D*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=ws;refine ⟨2*C_KT,by positivity,λ a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩
 have h5:Integrable (λ s=>q5 (F s)) vl:=
  hFL1.mono' (q8 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h6:IgO (λ s=>q1 (-s) (q5 (F s))) (Icc a b) vl:=
  qu h5.integrableOn
 set V:L2R3:=∫ s in Icc a b,q1 (-s) (q5 (F s))
 have hi:(‖V‖^2:ℝ) = (∫ t in Icc a b,∫ s in Icc a b,⟪q1 (-s) (q5 (F s)),q1 (-t) (q5 (F t))⟫_ℂ).re:=by
  have h1:(‖V‖^2:ℝ)=(⟪V,V⟫_ℂ).re:=by rw[inner_self_eq_norm_sq_to_K];norm_cast
  rw[h1];congr 1
  have h2:⟪V,V⟫_ℂ=∫ t in Icc a b,⟪V,q1 (-t) (q5 (F t))⟫_ℂ:=
   ((innerSL ℂ V).integral_comp_comm h6).symm
  rw[h2];refine sICF mIcc λ t _=>?_
  let L:L2R3 →L[ℝ] ℂ:=
   {toLinearMap:=
     {toFun:=λ v=>⟪v,q1 (-t) (q5 (F t))⟫_ℂ
      map_add':=λ v w=>inner_add_left v w _
      map_smul':=λ r v=>by
       simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q1 (-t) (q5 (F t))⟫_ℂ=(r:ℂ)*⟪v,q1 (-t) (q5 (F t))⟫_ℂ;rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  exact (L.integral_comp_comm h6).symm
 let Φ:ℝ × ℝ→ℂ:=λ z=>⟪q1 (-z.2) (q5 (F z.2)),q1 (-z.1) (q5 (F z.1))⟫_ℂ
 have hΦ_int:IgO Φ (Icc a b ×ˢ Icc a b) (vl.prod vl):=by
  have hsm:ASM Φ ((vl.prod vl).restrict (Icc a b ×ˢ Icc a b)):=
   (AEStronglyMeasurable.inner
    (q3 h5.aestronglyMeasurable).comp_snd
    (q3 h5.aestronglyMeasurable).comp_fst).restrict
  refine (hFL1.mul_prod hFL1).integrableOn.mono' hsm (oF λ z=>?_)
  calc
   ‖Φ z‖≤‖q1 (-z.2) (q5 (F z.2))‖*‖q1 (-z.1) (q5 (F z.1))‖:=nILN _ _
   _=‖q5 (F z.1)‖*‖q5 (F z.2)‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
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
lemma wu {a b M_bd:ℝ} (hab:a≤b) (hM:0≤M_bd)
  {v:ℝ→R3→ℂ} (hv_m:Msb (uncurry v))
  (hdual:∀ (G:ℝ→R3→ℂ),Msb (uncurry G) → (∀ t∉Icc a b,G t=0) → (∀ t,MemLp (G t) 2 vl) → Integrable (λ t=>‖q5 (G t)‖) vl → (∀ t,Integrable (λ x:R3=>‖G t x‖^(6/5:ℝ)) vl) → Integrable (λ t=>(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)) vl → (∀ t∈Icc a b,Integrable (λ x:R3=>sR (v t x)*G t x) vl) → (∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) ≤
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
  have pc:Integrable (λ t=>‖q5 (G t)‖) vl:=by
   have hsm:ASM (λ t=>‖q5 (G t)‖) vl:=(q8 ho h8).norm.aestronglyMeasurable;set C_g:=√((ε^(-2:ℝ)*Nn^5)^2*(vl (closedBall (0:R3) Rn)).toReal)
   have h5:Integrable (λ t=>(Icc a b).indicator (λ _=>C_g) t) vl:=
    (iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne))
   refine h5.mono' hsm (oF λ t=>?_);rw[rN (nN _)]
   by_cases ht:t∈Icc a b
   ·rw[iM ht]
    have hsq:‖q5 (G t)‖^2≤(ε^(-2:ℝ)*Nn^5)^2*(vl (closedBall (0:R3) Rn)).toReal:=by
     rw[wf (h8 t)]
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
     ‖q5 (G t)‖=√(‖q5 (G t)‖^2):=(rSqS (nN _)).symm
     _≤C_g:=rSqL hsq
   ·rw[iNM ht,he t ht,z4,nZ]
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
lemma wG:
  ∃ C_H > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (f:L2R3) (v:ℝ→R3→ℂ),Msb (uncurry v) → (∀ t∈Icc a b,(q1 t f:R3→ℂ) =ᵐ[vl] v t) → ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ) ≤
    eR (C_H*‖f‖^2):=by
 obtain ⟨C_D,hCD_pos,hdual⟩:=zn;refine ⟨C_D,hCD_pos,λ a b hab f v hvm hvae=>?_⟩;set h4:ℝ:=√C_D*‖f‖;have h8:0≤h4:=mN (rSqN _) (nN _);have h7:h4^2=C_D*‖f‖^2:=by dsimp only [h4];rw[mul_pow,Real.sq_sqrt hCD_pos.le]
 rw[← h7];refine wu hab h8 hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have h5:Integrable (λ t=>q5 (G t)) vl:=
  hGL1.mono' (q8 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h0:IgO (λ t=>q1 (-t) (q5 (G t))) (Icc a b) vl:=
  qu h5.integrableOn
 have h2:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,∫ t in Icc a b,q1 (-t) (q5 (G t))⟫_ℂ).re:=by
  have hpt:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,q1 (-t) (q5 (G t))⟫_ℂ).re:=λ t ht=>by
   have h1:⟪f,q1 (-t) (q5 (G t))⟫_ℂ=⟪q1 t f,q5 (G t)⟫_ℂ:=by rw[w4]
   rw[h1,L2.inner_def];change _=Complex.reCLM (∫ x:R3,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qq (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
  rw[sICF mIcc hpt]
  have h6:(⟪f,∫ t in Icc a b,q1 (-t) (q5 (G t))⟫_ℂ) =
    ∫ t in Icc a b,⟪f,q1 (-t) (q5 (G t))⟫_ℂ:=
   (innerSL ℂ f).integral_comp_comm h0 |>.symm
  rw[h6];change _=Complex.reCLM (∫ t in Icc a b,(innerSL ℂ f) (q1 (-t) (q5 (G t))));rw[← Complex.reCLM.integral_comp_comm ((innerSL ℂ f).integrable_comp h0)];rfl
 rw[h2];have hdu:=hdual a b hab G hGm hGsupp hG2 hGL1 hG65 hG65_L2
 have h3:‖∫ t in Icc a b,q1 (-t) (q5 (G t))‖ ≤
   √C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by
  calc
   ‖∫ t in Icc a b,q1 (-t) (q5 (G t))‖
    = √(‖∫ t in Icc a b,q1 (-t) (q5 (G t))‖^2):=(rSqS (nN _)).symm
   _≤√(C_D*∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=rSqL hdu
   _=√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=
     rSqM hCD_pos.le _
 calc
  (⟪f,∫ t in Icc a b,q1 (-t) (q5 (G t))⟫_ℂ).re
   ≤ ‖⟪f,∫ t in Icc a b,q1 (-t) (q5 (G t))⟫_ℂ‖:=Complex.re_le_norm _
  _≤‖f‖*‖∫ t in Icc a b,q1 (-t) (q5 (G t))‖:=nILN _ _
  _≤‖f‖*(√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ))):=
    mL h3 (nN _)
  _=h4*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:ℝ))^(5/3:ℝ)):=by dsimp only [h4];ring
lemma wT:
  ∃ C_R > (0:ℝ),∀ (a b:ℝ),a≤b→∀ (F:ℝ→R3→ℂ) (v:ℝ→R3→ℂ),Msb (uncurry F) → (∀ s∉Icc a b,F s=0) → (∀ s,MemLp (F s) 2 vl) → Integrable (λ s=>‖q5 (F s)‖) vl → (∀ s,Integrable (λ x:R3=>‖F s x‖^(6/5:ℝ)) vl) → Integrable (λ s=>(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)) vl → Msb (uncurry v) → (∀ t∈Icc a b,((q1 t (∫ s in Icc a t,q1 (-s) (q5 (F s))):L2R3):R3→ℂ) =ᵐ[vl] v t) →
   ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^(1/3:ℝ) ≤
    eR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ)):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=ws;refine ⟨C_KT^2,by positivity,λ a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩
 have h3:Integrable (λ s=>q5 (F s)) vl:=
  hFL1.mono' (q8 hFm hF2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have hc:0≤∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=
  sIN mIcc λ _ _=>rNN (iN λ _=>rNN (nN _) _) _
 set h7:ℝ:=C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ));have hb:0≤h7:=mN hCKT_pos.le (rSqN _);have ha:h7^2=C_KT^2*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:ℝ))^(5/3:ℝ):=by dsimp only [h7];rw[mul_pow,Real.sq_sqrt hc]
 rw[← ha];refine wu hab hb hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_
 have h6:Integrable (λ t=>q5 (G t)) vl:=
  hGL1.mono' (q8 hGm hG2).aestronglyMeasurable
   (oF λ _=>le_rfl)
 have h2:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (∫ t in Icc a b,∫ s in Ioo a t,⟪q1 (-s) (q5 (F s)),q1 (-t) (q5 (G t))⟫_ℂ).re:=by
  have hpt:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (∫ s in Ioo a t,⟪q1 (-s) (q5 (F s)),q1 (-t) (q5 (G t))⟫_ℂ).re:=λ t ht=>by
   have h9:IgO (λ s=>q1 (-s) (q5 (F s))) (Icc a t) vl:=
    qu h3.integrableOn
   have h1:(∫ x:R3,(sR (v t x)*G t x).re) = (⟪q1 t (∫ s in Icc a t,q1 (-s) (q5 (F s))),q5 (G t)⟫_ℂ).re:=by
    rw[L2.inner_def];change _=Complex.reCLM (∫ x:R3,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qq (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mul_comm]
   rw[h1];congr 1;rw[w4]
   let L:L2R3 →L[ℝ] ℂ:=
    {toLinearMap:=
      {toFun:=λ w=>⟪w,q1 (-t) (q5 (G t))⟫_ℂ
       map_add':=λ w1 w2=>inner_add_left w1 w2 _
       map_smul':=λ r w=>by
        simp only[RingHom.id_apply];change ⟪(r:ℂ) • w,q1 (-t) (q5 (G t))⟫_ℂ=(r:ℂ)*⟪w,q1 (-t) (q5 (G t))⟫_ℂ;rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   change L (∫ s in _,_)=_;rw[← L.integral_comp_comm h9];exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
  rw[sICF mIcc hpt]
  have h0:IgO (λ t=>∫ s in Ioo a t,⟪q1 (-s) (q5 (F s)),q1 (-t) (q5 (G t))⟫_ℂ) (Icc a b) vl:=by
   let h4:Set (ℝ × ℝ):={z | z.1∈Icc a b∧z.2∈Ioo a z.1}
   have h5:MsS h4:=
    (mIcc.preimage mFst).inter
     ((mLt mC mSnd).inter (mLt mSnd mFst))
   have h8:Integrable (λ z:ℝ × ℝ =>
     h4.indicator (λ z=>⟪q1 (-z.2) (q5 (F z.2)),q1 (-z.1) (q5 (G z.1))⟫_ℂ) z) (vl.prod vl):=by
    have hsm:ASM (λ z:ℝ × ℝ =>
      h4.indicator (λ z=>⟪q1 (-z.2) (q5 (F z.2)),q1 (-z.1) (q5 (G z.1))⟫_ℂ) z) (vl.prod vl):=
     (AEStronglyMeasurable.inner (𝕜:=ℂ)
      (q3 h3.aestronglyMeasurable).comp_snd
      (q3 h6.aestronglyMeasurable).comp_fst).indicator h5
    refine (hGL1.mul_prod hFL1).mono' hsm (oF λ z=>?_)
    by_cases hz:z∈h4
    ·rw[iM hz]
     calc
      _≤‖q1 (-z.2) (q5 (F z.2))‖*‖q1 (-z.1) (q5 (G z.1))‖:=nILN _ _
      _=‖q5 (G z.1)‖*‖q5 (F z.2)‖:=by rw[(q1 (-z.2)).norm_map,(q1 (-z.1)).norm_map,mul_comm]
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
def q2 (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ • (q4 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def q6 (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((2*π*ξ j:ℝ):ℂ)*cI*q4 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def qt (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q4 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
def qi (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):ℂ:=
 ∫ ξ,fC ⟪ξ,x⟫_ℝ •
  (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q4 τ ξ*((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ)
lemma zo (ψ:SW R3 ℂ) (τ:ℝ):
  ContDiff ℝ 2 (q2 ψ τ):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:=VectorFourier.contDiff_fourierIntegral (V:=R3) (W:=R3) (E:=ℂ) (N:=2) (μ:=vl) (-innerSL ℝ) (f:=λ ξ=>q4 τ ξ*(Fψ:R3→ℂ) ξ) (λ n _=>by
   have h0:Integrable (λ ξ:R3=>‖ξ‖^n*‖(Fψ:R3→ℂ) ξ‖) vl:=
    Fψ.integrable_pow_mul vl n
   refine h0.congr (oF λ ξ=>?_);dsimp only;rw[nM,qd,one_mul])
 have heq:VectorFourier.fourierIntegral fC vl (-innerSL ℝ).toLinearMap₁₂ (λ ξ=>q4 τ ξ*(Fψ:R3→ℂ) ξ)=q2 ψ τ:=by
  ext x;unfold VectorFourier.fourierIntegral q2;refine iCA (oF λ ξ=>?_);simp[Fψ]
 rwa [heq] at h1
lemma qE (ψ:SW R3 ℂ) (τ:ℝ):
  (q1 τ (ψ.toLp 2 vl):R3→ℂ) =ᵐ[vl] q2 ψ τ:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:q1 τ (ψ.toLp 2 vl) = (FT).symm (qb τ (Fψ.toLp 2 vl)):=by
  show (FT).symm (qb τ (FT (ψ.toLp 2 vl)))=_;congr 2;exact SchwartzMap.toLp_fourier_eq ψ
 have hg1:Integrable (λ ξ=>q4 τ ξ*(Fψ:R3→ℂ) ξ) vl:=by
  refine Fψ.integrable.norm.mono' ((qx τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul])
 have hg2:MemLp (λ ξ=>q4 τ ξ*(Fψ:R3→ℂ) ξ) 2 vl:=by
  refine (Fψ.memLp 2 vl).mono ((qx τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable) (oF λ ξ=>by rw[nM,qd,one_mul])
 have h0:qb τ (Fψ.toLp 2 vl) =
   hg2.toLp (λ ξ=>q4 τ ξ*(Fψ:R3→ℂ) ξ):=by
  apply Lp.ext;filter_upwards [qj τ (Fψ.toLp 2 vl),SchwartzMap.coeFn_toLp Fψ 2 vl,hg2.coeFn_toLp] with ξ ha hb hc;rw[ha,hb,hc]
 rw[h1,h0];refine (qk hg1 hg2).trans (oF λ x=>?_);exact fIv _ _
lemma qK (ψ:SW R3 ℂ):
  Continuous (uncurry (q2 ψ)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ;refine continuous_of_dominated (bound:=λ ξ=>‖(Fψ:R3→ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
 ·intro ⟨τ,x⟩
  exact ((cfC.comp (cId.inner cC)).smul ((qc τ).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp[Fψ,Circle.smul_def,qa,qd]
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q4 τ ξ):=by
   unfold q4;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul ((h0.comp cFst).mul cC)
lemma wq (ψ:SW R3 ℂ) (j:Fin 3):
  Continuous (uncurry (q6 ψ j)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
 refine continuous_of_dominated (bound:=λ ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ h1 ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
   (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
  exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp only[cSmd,nM,qa,Complex.norm_I,qd,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
   calc 2*π*|ξ j| * ‖((𝓕 ψ:SW R3 ℂ):R3→ℂ) ξ‖
     = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by dsimp only [Fψ];ring
    _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
      mL (mR hle (nN _)) (by positivity)
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q4 τ ξ):=by
   unfold q4;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (h0.comp cFst))).mul cC)
lemma wp (ψ:SW R3 ℂ):
  Continuous (uncurry (qi ψ)):=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h1:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 refine continuous_of_dominated (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ h1 ?_
 ·intro ⟨τ,x⟩
  have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)):=
   (cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC
  exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ,x⟩
  exact oF λ ξ=>by
   simp only[cSmd,nM,qa,Complex.norm_I,qd,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
 ·refine oF λ ξ=>?_
  have h0:Continuous (λ τ:ℝ=>q4 τ ξ):=by
   unfold q4;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (h0.comp cFst))).mul cC)
lemma wY (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):
  HasDerivAt (λ s=>q2 ψ s x) (qi ψ τ x) τ:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h7:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 have h5:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x⟫_ℝ • (q4 s ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x⟫_ℝ • (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q4 s ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul
    ((qc s).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((cfC.comp (cId.inner cC)).smul
    ((qc τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF λ ξ=>by simp[Circle.smul_def,qa,qd]))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)):=
    (cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qa,Complex.norm_I,qd,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc])
  h7
  (oF λ ξ s _=>by
   have h8:HasDerivAt (λ r:ℝ=>((-(4*π^2*r*‖ξ‖^2):ℝ):ℂ)*cI) (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI) s:=by
    have h1:HasDerivAt (λ r:ℝ=>-(4*π^2*r*‖ξ‖^2)) (-(4*π^2*‖ξ‖^2)) s:=by
     have h0:HasDerivAt (λ r:ℝ=>-(4*π^2*‖ξ‖^2)*r) (-(4*π^2*‖ξ‖^2)) s:=by simpa using (hDI s).const_mul (-(4*π^2*‖ξ‖^2))
     have heq:(λ r:ℝ=>-(4*π^2*r*‖ξ‖^2))=λ r=>-(4*π^2*‖ξ‖^2)*r:=by ext r;ring
     rwa [heq]
    have h2:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const cI;exact h2
   have h6:HasDerivAt (λ r:ℝ=>q4 r ξ) (q4 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)) s:=
    h8.cexp
   have h2:=(h6.mul_const ((Fψ:R3→ℂ) ξ)).const_mul (fC ⟪ξ,x⟫_ℝ:ℂ)
   have h4:(λ r:ℝ=>(fC ⟪ξ,x⟫_ℝ:ℂ)*(q4 r ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x⟫_ℝ • (q4 r ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp[Circle.smul_def]
   have h3:(fC ⟪ξ,x⟫_ℝ:ℂ) *(q4 s ξ*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI)*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x⟫_ℝ •
      (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q4 s ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd];ring
   rw[← h4,← h3];exact h2)
 exact h5.2
set_option maxHeartbeats 600000 in
lemma w9 (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):
  HasDerivAt (λ s:ℝ=>q2 ψ τ (x+s • single j (1:ℝ)))
   (q6 ψ j τ x) 0:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h8:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
 have h6:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (q4 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q4 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul
    ((qc τ).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((cfC.comp (cId.inner cC)).smul
    ((qc τ).mul Fψ.continuous)).aestronglyMeasurable
   (oF λ ξ=>by simp[Circle.smul_def,qa,qd]))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qa,Complex.norm_I,qd,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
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
   have h7:=h9.cexp.mul_const (q4 τ ξ*(Fψ:R3→ℂ) ξ)
   have h4:(λ r:ℝ=>Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *(q4 τ ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x+r • single j 1⟫_ℝ • (q4 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only[cSmd,h0 r]
   have h3:Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*cI)*(q4 τ ξ*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x+s • single j 1⟫_ℝ •
      (((2*π*ξ j:ℝ):ℂ)*cI*q4 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd,h0 s];ring
   rw[← h4,← h3];exact h7)
 have h2:=h6.2;simp only[zero_smul,add_zero] at h2;exact h2
lemma wC (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ) (x:R3):
  HasDerivAt (λ s:ℝ=>q6 ψ j τ (x+s • single j (1:ℝ)))
   (qt ψ j τ x) 0:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h9:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
  (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
 have h7:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:ℝ)) (s:=Set.univ) Filter.univ_mem (F:=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q4 τ ξ*(Fψ:R3→ℂ) ξ)) (F':=λ s ξ=>fC ⟪ξ,x+s • single j (1:ℝ)⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q4 τ ξ*(Fψ:R3→ℂ) ξ)) (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) (oF λ s=>by
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (by
   have h6:Integrable (λ ξ:R3=>(2*π)*(‖ξ‖^1*‖(Fψ:R3→ℂ) ξ‖)) vl:=
    (Fψ.integrable_pow_mul vl 1).const_mul (2*π)
   have hcξ:Continuous (λ ξ:R3=>(((2*π*ξ j:ℝ):ℂ)*cI)):=
    (cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   refine h6.mono' ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable (oF λ ξ=>by
     simp only[cSmd,nM,qa,Complex.norm_I,qd,one_mul,mul_one,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have hle:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
     calc 2*π*|ξ j| * ‖(Fψ:R3→ℂ) ξ‖
       = (2*π)*(|ξ j| * ‖(Fψ:R3→ℂ) ξ‖):=by ring
      _≤(2*π)*(‖ξ‖*‖(Fψ:R3→ℂ) ξ‖):=
        mL (mR hle (nN _)) (by positivity)))
  (by
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
    cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (oF λ ξ s _=>by
   simp only[cSmd,nM,qa,qd,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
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
   have h8:=ha.cexp.mul_const ((((2*π*ξ j:ℝ):ℂ)*cI)*q4 τ ξ*(Fψ:R3→ℂ) ξ)
   have h4:(λ r:ℝ=>Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+r*ξ j:ℝ):ℂ)) *((((2*π*ξ j:ℝ):ℂ)*cI)*q4 τ ξ*(Fψ:R3→ℂ) ξ)) = (λ r:ℝ=>fC ⟪ξ,x+r • single j 1⟫_ℝ • (((2*π*ξ j:ℝ):ℂ)*cI*q4 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    ext r;simp only[cSmd,h0 r]
   have h3:Complex.exp (2*π*cI*((⟪ξ,x⟫_ℝ+s*ξ j:ℝ):ℂ)) *(((2*π*ξ j:ℝ):ℂ)*cI) *((((2*π*ξ j:ℝ):ℂ)*cI)*q4 τ ξ*(Fψ:R3→ℂ) ξ) =
     fC ⟪ξ,x+s • single j 1⟫_ℝ •
      (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q4 τ ξ*(Fψ:R3→ℂ) ξ):=by
    simp only[cSmd,h0 s];have hI2:cI*cI=-1:=Complex.I_mul_I;push_cast
    calc Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (2*↑π*↑(ξ j)*cI)*(2*↑π*↑(ξ j)*cI*q4 τ ξ*Fψ ξ)
      = Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (4*↑π^2*↑(ξ j)^2*(cI*cI)*q4 τ ξ*Fψ ξ):=by ring
     _=Complex.exp (2*π*cI*(↑⟪ξ,x⟫_ℝ+↑s*↑(ξ j))) *
        (-(4*↑π^2*↑(ξ j)^2)*q4 τ ξ*Fψ ξ):=by rw[hI2];ring
   rw[← h4,← h3];exact h8)
 have h2:=h7.2;simp only[zero_smul,add_zero] at h2;exact h2
lemma wF (ψ:SW R3 ℂ) (τ:ℝ) (x:R3):
  qi ψ τ x=cI*∑ j:Fin 3,qt ψ j τ x:=by
 let Fψ:SW R3 ℂ:=𝓕 ψ
 have h3:∀ j:Fin 3,Integrable (λ ξ:R3 =>
   fC ⟪ξ,x⟫_ℝ • (((-(4*π^2*(ξ j)^2):ℝ):ℂ)*q4 τ ξ*(Fψ:R3→ℂ) ξ)) vl:=by
  intro j
  have h4:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
  have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
   cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
  refine h4.mono' ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc τ)).mul Fψ.continuous)).aestronglyMeasurable (oF λ ξ=>by
    simp only[cSmd,nM,qa,qd,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
    have hle:(ξ j)^2≤‖ξ‖^2:=by
     have h1:|ξ j|≤‖ξ‖:=by simpa [norm_eq_abs] using pNL (p:=2) ξ j
     nlinarith [sq_abs (ξ j),abs_nonneg (ξ j),nN ξ]
    exact mL (mR hle (nN _)) (by positivity))
 unfold qi qt;rw[← intFS _ λ j _=>h3 j,← iCM];refine iCA (oF λ ξ=>?_)
 have h0:∑ j:Fin 3,(ξ j)^2=‖ξ‖^2:=by
  rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[norm_eq_abs,sq_abs]
 simp only[cSmd,fMS]
 have h2:(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) = (((-(4*π^2*‖ξ‖^2):ℝ):ℂ)):=by
  rw[← Complex.ofReal_sum];congr 1;rw[← h0,Finset.sum_neg_distrib,← fMS]
 calc (fC ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*‖ξ‖^2):ℝ):ℂ)*cI*q4 τ ξ*(Fψ:R3→ℂ) ξ)
   = cI*((fC ⟪ξ,x⟫_ℝ:ℂ)*(∑ j:Fin 3,(((-(4*π^2*(ξ j)^2):ℝ):ℂ))) *
     q4 τ ξ*(Fψ:R3→ℂ) ξ):=by rw[h2];ring
  _=∑ j:Fin 3,cI*((fC ⟪ξ,x⟫_ℝ:ℂ)*(((-(4*π^2*(ξ j)^2):ℝ):ℂ) *
     q4 τ ξ*(Fψ:R3→ℂ) ξ)):=by
    rw[fMS,Finset.sum_mul,Finset.sum_mul,fMS]
    refine fSC rfl λ j _=>by ring
lemma qQ (ψ:SW R3 ℂ) (τ:ℝ):
  Integrable (λ x:R3=>‖q2 ψ τ x‖^2) vl ∧
  ∫ x:R3,‖q2 ψ τ x‖^2=‖ψ.toLp 2 vl‖^2:=by
 have hae:=qE ψ τ;have h0:MemLp (q2 ψ τ) 2 vl:=(lpM _).ae_eq hae;refine ⟨h0.norm.integrable_sq,?_⟩
 have h1:∫⁻ x,eR (‖q2 ψ τ x‖^2) =
   ∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2):=by
  have h2:=zu τ (lpM (ψ.toLp 2 vl));rw[w5 τ (lpM _),Lp.toLp_coeFn] at h2;rw[← h2];refine lCA ?_;filter_upwards [hae] with x hx;rw[hx]
 have h2:∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2) = eR (‖ψ.toLp 2 vl‖^2):=by
  have hlp:eLpNorm (ψ.toLp 2 vl:R3→ℂ) 2 vl = (∫⁻ x,eR (‖(ψ.toLp 2 vl:R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),hlp,← eRnc,← eRM'];norm_num
 rw[h2,← eFi h0.norm.integrable_sq
  (oF λ _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h1
lemma zh (ψ:SW R3 ℂ) (j:Fin 3):
  ∃ M:ℝ,0≤M∧∀ τ:ℝ,Integrable (λ x:R3=>‖q6 ψ j τ x‖^2) vl ∧∫ x:R3,‖q6 ψ j τ x‖^2=M:=by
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
 refine ⟨‖h4.toLp g0‖^2,sN _,λ τ=>?_⟩;let gτ:R3→ℂ:=λ ξ=>q4 τ ξ*g0 ξ
 have hgτ_L1:Integrable gτ vl:=
  h6.norm.mono' ((qx τ).aestronglyMeasurable.mul h0.aestronglyMeasurable)
   (oF λ ξ=>by dsimp only [gτ];rw[nM,qd,one_mul])
 have hgτ_L2:MemLp gτ 2 vl:=
  h4.mono ((qx τ).aestronglyMeasurable.mul h0.aestronglyMeasurable)
   (oF λ ξ=>by dsimp only [gτ];rw[nM,qd,one_mul])
 have hae:(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) =ᵐ[vl]
   q6 ψ j τ:=by
  refine (qk hgτ_L1 hgτ_L2).trans (oF λ x=>?_);rw[fIv];unfold q6;refine iCA (oF λ ξ=>?_);dsimp only [gτ,g0];congr 1;ring
 have ha:MemLp (q6 ψ j τ) 2 vl:=(lpM _).ae_eq hae;refine ⟨ha.norm.integrable_sq,?_⟩
 have h5:‖(FT).symm (hgτ_L2.toLp gτ)‖=‖h4.toLp g0‖:=by
  rw[(FT).symm.norm_map]
  have h9:hgτ_L2.toLp gτ=qb τ (h4.toLp g0):=by
   apply Lp.ext;filter_upwards [hgτ_L2.coeFn_toLp,qj τ (h4.toLp g0),h4.coeFn_toLp] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[h9,(qb τ).norm_map]
 have h1:∫⁻ x,eR (‖q6 ψ j τ x‖^2) = eR (‖h4.toLp g0‖^2):=by
  rw[← h5]
  have h8:∫⁻ x,eR (‖q6 ψ j τ x‖^2) =
    ∫⁻ x,eR (‖(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) x‖^2):=by
   refine lCA ?_;filter_upwards [hae] with x hx;rw[hx]
  rw[h8]
  have hlp:eLpNorm (((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) 2 vl = (∫⁻ x,eR (‖(((FT).symm (hgτ_L2.toLp gτ):L2R3):R3→ℂ) x‖^2))^(1/2:ℝ):=by
   rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),hlp,← eRnc,← eRM'];norm_num
 rw[← eFi ha.norm.integrable_sq
  (oF λ _=>sN _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h1
lemma wx {u:R3→ℂ} (hu:ContDiff ℝ 2 u) (x:R3):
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
lemma vf {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HCS g)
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
lemma zJ {g u:R3→ℂ} (hg:ContDiff ℝ 2 g) (hg_supp:HCS g)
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
 dsimp only;rw[hL,hR];exact vf hg hg_supp hu j (e_j.symm (0,y))
def ql:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=one_pos
 rIn_lt_rOut:=by norm_num
def q9 (R:ℝ) (x:R3):ℝ:=
 ql (R⁻¹ • x)
lemma qm (R:ℝ):ContDiff ℝ 2 (q9 R):=
 (ql.contDiff (n:=2)).comp (contDiff_id.const_smul R⁻¹)
lemma qW (R:ℝ) (x:R3):0≤q9 R x:=ql.nonneg
lemma qX (R:ℝ) (x:R3):q9 R x≤1:=ql.le_one
lemma qR {R:ℝ} (hR:0<R) {x:R3} (hx:‖x‖≤R):
  q9 R x=1:=by
 apply ql.one_of_mem_closedBall;simp only[ql,mem_closedBall,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,inv_mul_le_iff₀ hR,mul_one];exact hx
lemma qz {R:ℝ} (hR:0<R) {x:R3} (hx:2*R≤‖x‖):
  q9 R x=0:=by
 apply ql.zero_of_le_dist;simp only[ql,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,le_inv_mul_iff₀ hR];linarith
lemma qZ {R:ℝ} (hR:0<R):HCS (q9 R):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) ?_;intro x hx;simp only[mem_closedBall,dZR]
 by_contra hgt;push Not at hgt
 exact hx (qz hR hgt.le)
lemma qY {R:ℝ} (hR:0<R) (j:Fin 3) {x:R3}
  (hor:‖x‖<R ∨ 2*R<‖x‖):
  deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧
  deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0:=by
 set v:R3:=single j (1:ℝ)
 have h4:∃ c:ℝ,q9 R =ᶠ[𝓝 x] λ _=>c:=by
  rcases hor with hlt | hgt
  ·refine ⟨1,Filter.eventually_of_mem
    ((Metric.isOpen_ball (x:=(0:R3)) (ε:=R)).mem_nhds
     (by simpa [mem_ball,dZR] using hlt)) λ y hy=>?_⟩
   exact qR hR (by rw[mem_ball,dZR] at hy;exact hy.le)
  ·refine ⟨0,Filter.eventually_of_mem
    ((Metric.isClosed_closedBall (x:=(0:R3)) (ε:=2*R)).isOpen_compl.mem_nhds
     (by simp[mem_closedBall,dZR,not_le.mpr hgt])) λ y hy=>?_⟩
   exact qz hR (by simp[mem_closedBall,dZR] at hy;linarith)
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
lemma zp:
  ∃ M:ℝ,0<M∧∀ (R:ℝ),0<R→∀ (j:Fin 3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖ → deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0=0 ∧deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0=0) ∧
   |deriv (λ s:ℝ=>q9 R (x+s • single j (1:ℝ))) 0|≤M/R ∧
   |deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • single j (1:ℝ)) +r • single j (1:ℝ))) 0) 0|≤M/R^2:=by
 have hχ_cd:ContDiff ℝ 2 ql:=ql.contDiff (n:=2)
 have he:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,|fderiv ℝ ql y (single j (1:ℝ))|≤M:=by
  intro j
  have hc:Continuous (λ y:R3=>fderiv ℝ ql y (single j (1:ℝ))):=
   (qf hχ_cd (single j (1:ℝ))).continuous
  have h2:HCS (λ y:R3=>fderiv ℝ ql y (single j (1:ℝ))):=
   qg ql.hasCompactSupport _
  obtain ⟨M,hM⟩:=h2.exists_bound_of_continuous hc;exact ⟨M,λ y=>by simpa [norm_eq_abs] using hM y⟩
 have hd:∀ j:Fin 3,∃ M:ℝ,∀ y:R3,
   |fderiv ℝ (λ z=>fderiv ℝ ql z (single j (1:ℝ))) y
    (single j (1:ℝ))|≤M:=by
  intro j;set v:R3:=single j (1:ℝ);have h0:ContDiff ℝ 1 (λ z=>fderiv ℝ ql z v):=qf hχ_cd v
  have hc:Continuous (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ ql z v) y v):=
   (h0.continuous_fderiv (by simp)).clm_apply cC
  have h2:HCS (λ y:R3=>fderiv ℝ (λ z=>fderiv ℝ ql z v) y v):=
   qg (qg ql.hasCompactSupport v) v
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
   R⁻¹*fderiv ℝ ql (R⁻¹ • y) v:=λ y=>by
  have h3:HasDerivAt (λ s:ℝ=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (λ s:ℝ=>y+s • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
   exact h1.const_smul R⁻¹
  have hfd:HasFDerivAt ql (fderiv ℝ ql (R⁻¹ • y)) (R⁻¹ • (y+(0:ℝ) • v)):=by rw[zero_smul,add_zero];exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have h5:=hfd.comp_hasDerivAt 0 h3;change deriv (ql ∘ λ s:ℝ=>R⁻¹ • (y+s • v)) 0=_;rw[h5.deriv,map_smul,sEM]
 have h6:deriv (λ s:ℝ=>deriv (λ r:ℝ=>q9 R ((x+s • v)+r • v)) 0) 0 =
   R⁻¹*R⁻¹*fderiv ℝ (λ z=>fderiv ℝ ql z v) (R⁻¹ • x) v:=by
  simp_rw [h4]
  have h3:HasDerivAt (λ s:ℝ=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=by
   have h1:HasDerivAt (λ s:ℝ=>x+s • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
   exact h1.const_smul R⁻¹
  have h0:ContDiff ℝ 1 (λ z=>fderiv ℝ ql z v):=qf hχ_cd v
  have hb:HasFDerivAt (λ z:R3=>fderiv ℝ ql z v) (fderiv ℝ (λ z=>fderiv ℝ ql z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:ℝ) • v)):=by
   rw[zero_smul,add_zero];exact (h0.differentiable (by simp) _).hasFDerivAt
  have h5:=(hb.comp_hasDerivAt 0 h3).const_mul R⁻¹
  have ha:R⁻¹*(fderiv ℝ (λ z=>fderiv ℝ ql z v) (R⁻¹ • x) (R⁻¹ • v)) =
    R⁻¹*R⁻¹*fderiv ℝ (λ z=>fderiv ℝ ql z v) (R⁻¹ • x) v:=by
   rw[map_smul,sEM];ring
  rw[← ha];exact h5.deriv
 refine ⟨λ hor=>qY hR j hor,?_,?_⟩
 ·rw[h4 x,abs_mul,abs_inv,aOP hR,inv_mul_eq_div]
  exact dLD ((hM1 j _).trans (h9 j)) hR.le
 ·rw[h6,abs_mul,abs_mul,abs_inv,aOP hR,← sq,inv_pow,inv_mul_eq_div]
  exact dLD ((hM2 j _).trans (h8 j)) (sN R)
lemma wH {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  MemLp (s.u t) 2 vl:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht;rw[hf];exact f.memLp 2 vl
lemma qG {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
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
def wz {l:ℝ} (s:Sln l) (t:ℝ):L2R3:=
 if h:MemLp (s.u t) 2 vl then h.toLp (s.u t) else 0
open Classical in
def qD {l:ℝ} (s:Sln l) (t:ℝ):L2R3:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl then
  h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma zW {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  (wz s t:R3→ℂ) =ᵐ[vl] s.u t:=by
 have h:=wH s ht;simp only[wz,dif_pos h];exact h.coeFn_toLp
lemma zy {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  (qD s t:R3→ℂ) =ᵐ[vl] λ x=>‖s.u t x‖^4*s.u t x:=by
 have h:=qG s ht;simp only[qD,dif_pos h];exact h.coeFn_toLp
lemma zG {l:ℝ} (s:Sln l) {t:ℝ} (ht:t∈Icc (-l) l):
  ‖qD s t‖^2=∫ x:R3,‖s.u t x‖^10:=by
 have h:=qG s ht;have hae:=zy s ht
 have h0:∀ x:R3,‖(‖s.u t x‖^4:ℂ)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>by
  rw[nM,norm_pow,norm_real,rN (nN _)];ring
 have h1:Integrable (λ x:R3=>‖s.u t x‖^10) vl:=
  h.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact h0 x)
 have h2:eLpNorm (qD s t:R3→ℂ) 2 vl = (∫⁻ x:R3,eR (‖s.u t x‖^10))^(1/2:ℝ):=by
  rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two,h0]
 rw[lpN,← toReal_pow,h2,← eRnc,← eRM',
  show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi h1 (oF λ _=>by positivity),
  toR (iN λ _=>by positivity)]
open Classical in
lemma wi {l:ℝ} (s:Sln l):
  IgO (qD s) (Icc (-l) l) vl:=by
 have h7:ContinuousOn (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.continuousOn
 let fn:ℕ→ℝ→R3→ℂ:=λ n τ x =>
  ((q9 ((n:ℝ)+1) x:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)
 have h3:∀ n:ℕ,∀ τ∈Icc (-l) l,MemLp (fn n τ) 2 vl:=λ n τ hτ=>by
  refine (qG s hτ).mono ?_ (oF λ x=>?_)
  ·have hi:Continuous (s.u τ):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];exact f.continuous
   exact ((cOR.comp (qm ((n:ℝ)+1)).continuous).mul (((cOR.comp hi.norm).pow 4).mul hi)).aestronglyMeasurable
  ·dsimp only [fn]
   rw[nM,norm_real,rN (qW _ _)];exact mL1L (nN _) (qX _ _)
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
        dsimp only [fn];rw[nM,nM,norm_pow,norm_real,norm_real,rN (qW _ _),rN (nN _)]
        calc
         q9 R x*(‖s.u σ x‖^4*‖s.u σ x‖)
          ≤ 1*(B0^4*B0):=mul_le_mul (qX _ _)
           (mul_le_mul (pLP (nN _) (hB0 σ hσ x hxB) 4) (hB0 σ hσ x hxB)
            (nN _) (by positivity)) (by positivity) zero_le_one
         _=B0^5:=by ring
       exact (nS _ _).trans (by linarith [hpt τ hτ,hpt τ₀ hτ₀])
      exact pLP (nN _) hle 2
     ·rw[if_neg hx,mul_zero]
      have hχ0:q9 ((n:ℝ)+1) x=0:=qz hR (le_of_not_ge hx);simp[fn,hχ0])
    (h8.const_mul _)
    (oF λ x=>by
     have hj:ContinuousOn (λ τ=>s.u τ x) (Icc (-l) l):=
      h7.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,mem_univ x⟩)
     have hk:ContinuousOn (λ τ=>fn n τ x) (Icc (-l) l):=
      continuousOn_const.mul (((cOR.comp_continuousOn hj.norm).pow 4).mul hj)
     have h1:=((hk τ₀ hτ₀).tendsto.sub (tendsto_const_nhds (x:=fn n τ₀ x))).norm.pow 2;simpa using h1)
  have h6:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at h6;refine h6.congr' (eventually_nhdsWithin_of_forall λ τ hτ=>?_);dsimp only [Function.comp_apply];rw[← hsq τ hτ,rSqS (nN _)]
 have h5:∀ τ∈Icc (-l) l,Tendsto (λ n=>NLn n τ) atTop (𝓝 (qD s τ)):=by
  intro τ hτ;rw[tendsto_iff_norm_sub_tendsto_zero]
  have hsq:∀ n:ℕ,‖NLn n τ - qD s τ‖^2 =
    ∫ x:R3,(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=λ n=>by
   have h1:=h3 n τ hτ;have h2:=qG s hτ
   have hae:((NLn n τ - qD s τ:L2R3):R3→ℂ) =ᵐ[vl] λ x=>((q9 ((n:ℝ)+1) x-1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x):=by
    simp only[NLn,dif_pos h1,qD,dif_pos h2];filter_upwards [Lp.coeFn_sub (h1.toLp (fn n τ)) (h2.toLp (λ x=>‖s.u τ x‖^4*s.u τ x)),h1.coeFn_toLp,h2.coeFn_toLp] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc];dsimp only [fn];push_cast;ring
   have hd:=(lpM (NLn n τ - qD s τ)).ae_eq hae
   have hpt:∀ x:R3,‖((q9 ((n:ℝ)+1) x-1:ℝ):ℂ)*(‖s.u τ x‖^4*s.u τ x)‖^2 = (1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10:=λ x=>by
    rw[nM,nM,norm_pow,norm_real,norm_real,norm_eq_abs,rN (nN _),mul_pow,sq_abs];ring
   have hp:Integrable (λ x:R3=>(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10) vl:=
    hd.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact hpt x)
   have he:eLpNorm ((NLn n τ - qD s τ:L2R3):R3→ℂ) 2 vl = (∫⁻ x:R3,eR ((1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10))^(1/2:ℝ):=by
    rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rpow_two,hpt]
   rw[lpN,← toReal_pow,he,← eRnc,← eRM',
    show (1/2:ℝ)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi hp (oF λ _=>by positivity),
    toR (iN λ _=>by positivity)]
  have hg:Integrable (λ x:R3=>‖s.u τ x‖^10) vl:=by
   have h:=(qG s hτ).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
  have h4:Tendsto (λ n:ℕ=>∫ x:R3,(1-q9 ((n:ℝ)+1) x)^2*‖s.u τ x‖^10)
    atTop (𝓝 0):=by
   have h0:(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
   rw[h0]
   refine tDOM (λ x=>‖s.u τ x‖^10) (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];exact (((cC.sub (qm _).continuous).pow 2).mul (f.continuous.norm.pow 10)).aestronglyMeasurable)
    hg
    (λ n=>oF λ x=>by
     rw[rN (by positivity)]
     have ho:(1-q9 ((n:ℝ)+1) x)^2≤1:=by
      have h0:=qW ((n:ℝ)+1) x;have h1:=qX ((n:ℝ)+1) x;nlinarith
     exact mL1L (by positivity) ho)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have hle:‖x‖≤(n:ℝ)+1:=by
      have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qR (by positivity) hle];ring)
  have h6:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at h6;refine h6.congr λ n=>?_;dsimp only [Function.comp_apply];rw[← hsq n,rSqS (nN _)]
 have hm:ASM (qD s) (vl.restrict (Icc (-l) l)):=
  aestronglyMeasurable_of_tendsto_ae atTop
   (λ n=>(h9 n).aestronglyMeasurable mIcc)
   (aRoM mIcc h5)
 have hg:IgO (λ τ=>1+∫ x:R3,‖s.u τ x‖^10) (Icc (-l) l) vl:=
  (iOC (hs:=measure_Icc_lt_top.ne)).add s.L10_loc
 refine hg.mono' hm (aRoM mIcc λ τ hτ=>?_);have hl:=zG s hτ;have hle:‖qD s τ‖≤1+‖qD s τ‖^2:=by nlinarith [sN (‖qD s τ‖-1)]
 linarith
lemma qo (ψ:SW R3 ℂ) (τ:ℝ):
  Continuous (q2 ψ τ):=by
 have h:q2 ψ τ=uncurry (q2 ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (qK ψ).comp (Continuous.prodMk_right τ)
lemma wd (ψ:SW R3 ℂ) (j:Fin 3) (τ:ℝ):
  Continuous (q6 ψ j τ):=by
 have h:q6 ψ j τ=uncurry (q6 ψ j) ∘ Prod.mk τ:=rfl;rw[h];exact (wq ψ j).comp (Continuous.prodMk_right τ)
lemma wR (ψ:SW R3 ℂ) (τ:ℝ):
  Continuous (qi ψ τ):=by
 have h:qi ψ τ=uncurry (qi ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (wp ψ).comp (Continuous.prodMk_right τ)
def qA (R:ℝ) (j:Fin 3) (x:R3):ℝ:=
 deriv (λ a:ℝ=>q9 R (x+a • single j (1:ℝ))) 0
def w0 (R:ℝ) (j:Fin 3) (x:R3):ℝ:=
 deriv (λ a:ℝ=>qA R j (x+a • single j (1:ℝ))) 0
lemma zb (R:ℝ) (j:Fin 3) (x:R3):
  qA R j x=fderiv ℝ (q9 R) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ);have h0:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((qm R).differentiable (by norm_num) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 h0).deriv
lemma wn (R:ℝ) (j:Fin 3):ContDiff ℝ 1 (qA R j):=by
 have heq:qA R j=λ x=>fderiv ℝ (q9 R) x (single j (1:ℝ)):=
  funext (zb R j)
 rw[heq];exact qf (qm R) _
lemma wV (R:ℝ) (j:Fin 3):Continuous (qA R j):=
 (wn R j).continuous
lemma za (R:ℝ) (j:Fin 3) (x:R3):
  w0 R j x=fderiv ℝ (qA R j) x (single j (1:ℝ)):=by
 set v:R3:=single j (1:ℝ);have h0:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
 have hfd:HasFDerivAt (qA R j) (fderiv ℝ (qA R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((wn R j).differentiable (by simp) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 h0).deriv
lemma wU (R:ℝ) (j:Fin 3):Continuous (w0 R j):=by
 have heq:w0 R j=λ x=>fderiv ℝ (qA R j) x (single j (1:ℝ)):=
  funext (za R j)
 rw[heq];exact ((wn R j).continuous_fderiv (by simp)).clm_apply cC
lemma qS {a b R:ℝ} (_hR:0<R) {H:ℝ→R3→ℂ}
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
lemma zP (f:SW R3 ℂ):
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
lemma zA {l:ℝ} (s:Sln l):
    ∃ MH:ℝ,0≤MH∧∀ τ∈Icc (-l) l,∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1)≤MH:=by
  obtain ⟨v,hv⟩:=s.C0H1;obtain ⟨Mv,hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.continuous.norm.continuousOn (s:=Icc (-l) l));set M0:ℝ:=max Mv 0;refine ⟨12*M0^2,by positivity,λ τ hτ=>?_⟩;obtain ⟨f,hf⟩:=s.schwartz τ hτ;rw[hf];refine (zP f).trans ?_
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
lemma wW {R:ℝ} (hR:1≤R) {g u:R3→ℂ}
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
def wb {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∫ x:R3,(q9 R x:ℂ)*sR (q2 ψ (σ - t) x)*s.u σ x
def we {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∑ j:Fin 3,∫ x:R3,((w0 R j x:ℂ)*sR (q2 ψ (σ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (σ - t) x))*s.u σ x
def wD {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t R σ:ℝ):ℂ:=
 ∫ x:R3,(q9 R x:ℂ)*sR (q2 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)
lemma zw {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (wb s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q2 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine qS hR (H:=λ σ x=>(q9 R x:ℂ)*sR (q2 ψ (σ - t) x)*s.u σ x) ?_ ?_
 ·exact (((cOR.comp ((qm R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx;rw[qz hR hx.le,cO0,zero_mul,zero_mul]
lemma wI {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (wD s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q2 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 have h0:=s.smooth.continuousOn;refine qS hR (H:=λ σ x=>(q9 R x:ℂ)*sR (q2 ψ (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)) ?_ ?_
 ·exact (((cOR.comp ((qm R).continuous.comp cSnd)).mul
   (cCC.comp hφ)).continuousOn).mul
   (((cOR.comp_continuousOn h0.norm).pow 4).mul h0)
 ·intro σ _ x hx;rw[qz hR hx.le,cO0,zero_mul,zero_mul]
lemma wB {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R):
  ContinuousOn (we s ψ t R) (Icc (-l) l):=by
 have hφ:Continuous (λ p:ℝ × R3=>q2 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 refine continuousOn_finsetSum _ λ j _=>?_
 have hD1:Continuous (λ p:ℝ × R3=>q6 ψ j (p.1-t) p.2):=
  (wq ψ j).comp ((cFst.sub cC).prodMk cSnd)
 refine qS hR (H:=λ σ x=>((w0 R j x:ℂ)*sR (q2 ψ (σ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (σ - t) x))*s.u σ x) ?_ ?_
 ·exact ((((cOR.comp ((wU R j).comp cSnd)).mul
   (cCC.comp hφ)).add
   ((cC.mul (cOR.comp ((wV R j).comp cSnd))).mul
    (cCC.comp hD1))).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx
  have h0:=qY hR j (Or.inr hx);change qA R j x=0∧w0 R j x=0 at h0;rw[h0.1,h0.2];simp
lemma zg {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R) {τ:ℝ} (hτ:τ∈Ioo (-l) l):
  HasDerivAt (wb s ψ t R)
   (∫ x:R3,(q9 R x:ℂ) *(sR (qi ψ (τ - t) x)*s.u τ x +sR (q2 ψ (τ - t) x)*deriv (s.u · x) τ)) τ:=by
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
 have hφ_cont:Continuous (λ p:ℝ × R3=>q2 ψ (p.1-t) p.2):=
  (qK ψ).comp ((cFst.sub cC).prodMk cSnd)
 have hφt_cont:Continuous (λ p:ℝ × R3=>qi ψ (p.1-t) p.2):=
  (wp ψ).comp ((cFst.sub cC).prodMk cSnd)
 obtain ⟨Bφ,hBφ⟩:=h9.exists_bound_of_continuousOn hφ_cont.continuousOn;obtain ⟨Bφt,hBφt⟩:=h9.exists_bound_of_continuousOn hφt_cont.continuousOn;set M0:ℝ:=max Bφt 0*max Bu 0+max Bφ 0*max But 0
 have hc:Integrable ((closedBall (0:R3) (2*R)).indicator (λ _=>M0)) vl:=
  (iiIff mCB).mpr
   (iOC (hs:=measure_closedBall_lt_top.ne))
 have hb:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=τ) (s:=Metric.ball τ ε) (ball_mem_nhds τ hε_pos) (F:=λ σ x=>(q9 R x:ℂ)*sR (q2 ψ (σ - t) x)*s.u σ x) (F':=λ σ x=>(q9 R x:ℂ) *(sR (qi ψ (σ - t) x)*s.u σ x +sR (q2 ψ (σ - t) x)*fderiv ℝ (uncurry s.u) (σ,x) (1,0))) (bound:=(closedBall (0:R3) (2*R)).indicator (λ _=>M0))
  (Filter.eventually_of_mem (ball_mem_nhds τ hε_pos) λ σ hσ=>by
   have hσ_icc:σ∈Icc (-l) l:=Ioo_subset_Icc_self (h6 (h0 hσ));obtain ⟨f,hf⟩:=s.schwartz σ hσ_icc;rw[hf];have h1:Continuous (q2 ψ (σ - t)):=qo ψ (σ - t);exact (((cOR.comp (qm R).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  (by
   obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];have h1:Continuous (q2 ψ (τ - t)):=qo ψ (τ - t);exact (((cOR.comp (qm R).continuous).mul (cCC.comp h1)).mul f.continuous).integrable_of_hasCompactSupport ((((qZ hR).comp_left cO0).mul_right).mul_right))
  (by
   have h1:Continuous (q2 ψ (τ - t)):=qo ψ (τ - t);have h2:Continuous (qi ψ (τ - t)):=wR ψ (τ - t)
   have h3:Continuous (λ x=>s.u τ x):=by
    obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];exact f.continuous
   have h4:Continuous (λ x=>fderiv ℝ (uncurry s.u) (τ,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x =>
     (ha.continuousAt (h5.mem_nhds ⟨hτ,mem_univ x⟩)).comp
      (cC.prodMk cId).continuousAt
   exact ((cOR.comp (qm R).continuous).mul (((cCC.comp h2).mul h3).add ((cCC.comp h1).mul h4))).aestronglyMeasurable)
  (oF λ x σ hσ=>by
   by_cases hx:x∈closedBall (0:R3) (2*R)
   ·rw[iM hx]
    have hpK:(σ,x)∈K:=⟨h0 hσ,hx⟩;rw[nM,norm_real,rN (qW R x)];refine (mL1L (nN _) (qX R x)).trans ((nA _ _).trans ?_);rw[nM,nM,nCj,nCj]
    exact add_le_add (mul_le_mul ((hBφt (σ,x) hpK).trans (lML _ _)) ((hBu (σ,x) hpK).trans (lML _ _)) (nN _) (lMR _ _)) (mul_le_mul ((hBφ (σ,x) hpK).trans (lML _ _)) ((hBut (σ,x) hpK).trans (lML _ _)) (nN _) (lMR _ _))
   ·rw[iNM hx]
    have hgt:2*R≤‖x‖:=by
     have:¬ ‖x‖≤2*R:=by simpa [mem_closedBall,dZR] using hx
     linarith
    rw[qz hR hgt,cO0,zero_mul,nZ])
  hc
  (oF λ x σ hσ=>by
   have hσ_ioo:σ∈Ioo (-l) l:=h6 (h0 hσ)
   have hφ_der:HasDerivAt (λ r:ℝ=>sR (q2 ψ (r-t) x)) (sR (qi ψ (σ - t) x)) σ:=by
    have hh:HasDerivAt (λ r:ℝ=>r-t) 1 σ:=(hDI σ).sub_const t;have h1:HasDerivAt (λ r:ℝ=>q2 ψ (r-t) x) (qi ψ (σ - t) x) σ:=by simpa [Function.comp_def] using (wY ψ (σ - t) x).scomp σ hh
    simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt σ h1
   have he:=(hφ_der.mul (h8 σ hσ_ioo x)).const_mul (q9 R x:ℂ);exact he.congr_of_eventuallyEq (oF λ r=>by simp[Pi.mul_apply,mul_assoc]))
 have heq:(∫ x:R3,(q9 R x:ℂ) *(sR (qi ψ (τ - t) x)*s.u τ x +sR (q2 ψ (τ - t) x)*fderiv ℝ (uncurry s.u) (τ,x) (1,0))) =
   ∫ x:R3,(q9 R x:ℂ) *(sR (qi ψ (τ - t) x)*s.u τ x +sR (q2 ψ (τ - t) x)*deriv (s.u · x) τ):=
  iCA (oF λ x=>by dsimp only;rw[(h8 τ hτ x).deriv])
 rw[← heq];exact hb.2
lemma zK {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {R:ℝ} (hR:0<R) {τ:ℝ} (hτ:τ∈Icc (-l) l):
  (∫ x:R3,(q9 R x:ℂ) *(sR (qi ψ (τ - t) x)*s.u τ x +sR (q2 ψ (τ - t) x)*deriv (s.u · x) τ)) =
  cI*we s ψ t R τ - cI*wD s ψ t R τ:=by
 obtain ⟨f,hf⟩:=s.schwartz τ hτ;have h3:ContDiff ℝ 2 (s.u τ):=by rw[hf];exact f.smooth 2
 have h0:Continuous (s.u τ):=h3.continuous;let g:R3→ℂ:=λ x=>(q9 R x:ℂ)*sR (q2 ψ (τ - t) x)
 have h5:ContDiff ℝ 2 g:=
  (Complex.ofRealCLM.contDiff.comp (qm R)).mul
   (Complex.conjCLE.contDiff.comp (zo ψ (τ - t)))
 have h2:HCS g:=
  ((qZ hR).comp_left cO0).mul_right
 have hm:∀ x:R3,deriv (s.u · x) τ =
   cI*Δ (s.u τ) x-cI*(‖s.u τ x‖^4*s.u τ x):=λ x=>by
  have hj:=congrArg (λ z:ℂ=>-cI*z) (s.solution τ hτ x);simp only[mul_add,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul] at hj
  linear_combination hj
 have hdt_φ:∀ x:R3,sR (qi ψ (τ - t) x) =
   -cI*∑ j:Fin 3,sR (qt ψ j (τ - t) x):=λ x=>by
  rw[wF,map_mul,Complex.conj_I,map_sum]
 have h8:∀ x:R3,(q9 R x:ℂ) *(sR (qi ψ (τ - t) x)*s.u τ x +sR (q2 ψ (τ - t) x)*deriv (s.u · x) τ) =
   cI*(∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x)) -
   cI*((q9 R x:ℂ)*sR (q2 ψ (τ - t) x) *(‖s.u τ x‖^4*s.u τ x)):=λ x=>by
  rw[hm x,hdt_φ x,wx h3 x]
  have hh:(q9 R x:ℂ)*(-cI*∑ j:Fin 3,sR (qt ψ j (τ - t) x))*s.u τ x +(q9 R x:ℂ)*sR (q2 ψ (τ - t) x) *(cI*∑ j:Fin 3,deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0) =
    cI*∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
     (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x):=by
   simp only[g,fMS,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub];rw[← fSA,← Finset.sum_sub_distrib];refine fSC rfl λ j _=>by ring
  linear_combination hh
 have hn:∀ j:Fin 3,Continuous (λ x=>qt ψ j (τ - t) x):=λ j=>by
  let Fψ:SW R3 ℂ:=𝓕 ψ
  have ho:Integrable (λ ξ:R3=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) vl:=
   (Fψ.integrable_pow_mul vl 2).const_mul (4*π^2)
  refine continuous_of_dominated (bound:=λ ξ=>(4*π^2)*(‖ξ‖^2*‖(Fψ:R3→ℂ) ξ‖)) ?_ ?_ ho ?_
  ·intro x
   have hcξ:Continuous (λ ξ:R3=>(((-(4*π^2*(ξ j)^2):ℝ):ℂ))):=
    cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
   exact ((cfC.comp (cId.inner cC)).smul ((hcξ.mul (qc (τ - t))).mul Fψ.continuous)).aestronglyMeasurable
  ·intro x
   exact oF λ ξ=>by
    simp only[cSmd,nM,qa,qd,one_mul,mul_one,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mul_assoc]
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
   (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x) vl:=λ j =>
  (((cOR.comp (qm R).continuous).mul
   (cCC.comp (hn j))).mul h0).integrable_of_hasCompactSupport
    ((((qZ hR).comp_left cO0).mul_right).mul_right)
 have hi:Integrable (λ x:R3 =>
   (q9 R x:ℂ)*sR (q2 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x)) vl:=
  (h5.continuous.mul (((cOR.comp h0.norm).pow 4).mul h0)).integrable_of_hasCompactSupport
   h2.mul_right
 have hb:Integrable (λ x:R3=>∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x)) vl:=
  iFS _ λ j _=>(h9 j).sub (h6 j)
 rw[iCA (oF h8),integral_sub (hb.const_mul cI) (hi.const_mul cI),iCM,iCM]
 have ha:∫ x:R3,∑ j:Fin 3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 - (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x) =
   ∑ j:Fin 3,∫ x:R3,(g x*deriv (λ a:ℝ=>deriv (λ b:ℝ=>s.u τ ((x+a • single j (1:ℝ)) +b • single j (1:ℝ))) 0) 0 -
    (q9 R x:ℂ)*sR (qt ψ j (τ - t) x)*s.u τ x):=
  intFS Finset.univ λ j _=>(h9 j).sub (h6 j)
 rw[ha];congr 2;refine fSC rfl λ j _=>?_;rw[integral_sub (h9 j) (h6 j),zJ h5 h2 h3 j];set v:R3:=single j (1:ℝ)
 have hχ_d1:∀ y:R3,HasDerivAt (λ b:ℝ=>(q9 R (y+b • v):ℂ)) ((qA R j y:ℝ):ℂ) 0:=λ y=>by
  have h4:HasDerivAt (λ b:ℝ=>y+b • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add y
  have hfd:HasFDerivAt (q9 R) (fderiv ℝ (q9 R) y) (y+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((qm R).differentiable (by norm_num) y).hasFDerivAt
  have h7:=hfd.comp_hasDerivAt 0 h4;have hd:fderiv ℝ (q9 R) y v=qA R j y:=(zb R j y).symm;rw[hd] at h7;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h7
 have hl:∀ y:R3,deriv (λ b:ℝ=>g (y+b • v)) 0 = (qA R j y:ℂ)*sR (q2 ψ (τ - t) y) +(q9 R y:ℂ)*sR (q6 ψ j (τ - t) y):=λ y=>by
  have hφ_d1:HasDerivAt (λ b:ℝ=>sR (q2 ψ (τ - t) (y+b • v))) (sR (q6 ψ j (τ - t) y)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (w9 ψ j (τ - t) y)
  have hd:=((hχ_d1 y).mul hφ_d1).deriv;change deriv (λ b:ℝ=>g (y+b • v)) 0=_ at hd;simpa only [zero_smul,add_zero] using hd
 have hk:∀ x:R3,deriv (λ a:ℝ=>deriv (λ b:ℝ=>g ((x+a • v)+b • v)) 0) 0 = (w0 R j x:ℂ)*sR (q2 ψ (τ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (τ - t) x) +(q9 R x:ℂ)*sR (qt ψ j (τ - t) x):=λ x=>by
  simp_rw [hl]
  have hχ_d2:HasDerivAt (λ a:ℝ=>(qA R j (x+a • v):ℂ)) (w0 R j x:ℂ) 0:=by
   have h4:HasDerivAt (λ a:ℝ=>x+a • v) v 0:=by simpa using (hDI (0:ℝ)).smul_const v |>.const_add x
   have hfd:HasFDerivAt (qA R j) (fderiv ℝ (qA R j) x) (x+(0:ℝ) • v):=by rw[zero_smul,add_zero];exact ((wn R j).differentiable (by simp) x).hasFDerivAt
   have h7:=hfd.comp_hasDerivAt 0 h4;have hd:fderiv ℝ (qA R j) x v=w0 R j x:=(za R j x).symm;rw[hd] at h7;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h7
  have hφ_d1:HasDerivAt (λ a:ℝ=>sR (q2 ψ (τ - t) (x+a • v))) (sR (q6 ψ j (τ - t) x)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (w9 ψ j (τ - t) x)
  have hφ_d2:HasDerivAt (λ a:ℝ=>sR (q6 ψ j (τ - t) (x+a • v))) (sR (qt ψ j (τ - t) x)) 0:=
   Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wC ψ j (τ - t) x)
  have hd:=((hχ_d2.mul hφ_d1).add ((hχ_d1 x).mul hφ_d2)).deriv
  change deriv (λ a:ℝ =>
   (qA R j (x+a • v):ℂ)*sR (q2 ψ (τ - t) (x+a • v)) +
   (q9 R (x+a • v):ℂ)*sR (q6 ψ j (τ - t) (x+a • v))) 0=_ at hd
  rw[hd];simp only[zero_smul,add_zero];ring
 have he:Integrable (λ x:R3 =>
   deriv (λ a:ℝ=>deriv (λ b:ℝ=>g ((x+a • v)+b • v)) 0) 0*s.u τ x) vl:=by
  dsimp only [v];simp_rw [hg g h5 j]
  exact ((((qf h5 _).continuous_fderiv (by simp)).clm_apply cC).mul
   h0).integrable_of_hasCompactSupport
   ((qg (qg h2 _) _).mul_right)
 rw[← integral_sub he (h6 j)];refine iCA (oF λ x=>?_);dsimp only;rw[hk x];ring
lemma zQ {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l) {R:ℝ} (hR:0<R):
  wb s ψ t R t-wb s ψ t R 0 =
   cI*(∫ τ in (0:ℝ)..t,we s ψ t R τ) -
   cI*(∫ τ in (0:ℝ)..t,wD s ψ t R τ):=by
 have h2:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;have h4:=zw s ψ t hR
 have h0:IntervalIntegrable (we s ψ t R) vl 0 t:=
  ((wB s ψ t hR).mono (Set.uIcc_subset_Icc h2 ht)).intervalIntegrable
 have h3:IntervalIntegrable (wD s ψ t R) vl 0 t:=
  ((wI s ψ t hR).mono (Set.uIcc_subset_Icc h2 ht)).intervalIntegrable
 have h5:∀ τ∈Ioo (-l) l,HasDerivAt (wb s ψ t R) (cI*we s ψ t R τ - cI*wD s ψ t R τ) τ:=λ τ hτ=>by
  rw[← zK s ψ t hR (Ioo_subset_Icc_self hτ)];exact zg s ψ t hR hτ
 have h6:∫ τ in (0:ℝ)..t,(cI*we s ψ t R τ - cI*wD s ψ t R τ) =
   wb s ψ t R t-wb s ψ t R 0:=by
  rcases le_total 0 t with hle | hle
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (h4.mono (Icc_subset_Icc h2.1 ht.2))
    (λ τ hτ=>h5 τ ⟨by linarith [hτ.1,ht.1,ht.2],by linarith [hτ.2,ht.2]⟩)
    ((h0.const_mul cI).sub (h3.const_mul cI))
  ·rw[intervalIntegral.integral_symm]
   have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (h4.mono (Icc_subset_Icc ht.1 h2.2)) (λ τ hτ=>h5 τ ⟨by linarith [hτ.1,ht.1],by linarith [hτ.2,ht.1,ht.2]⟩) (((h0.const_mul cI).sub (h3.const_mul cI)).symm);rw[h1];ring
 rw[← h6,intervalIntegral.integral_sub (h0.const_mul cI) (h3.const_mul cI),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zk {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {σ:ℝ} (hσ:σ∈Icc (-l) l):
  Tendsto (λ n:ℕ=>wb s ψ t ((n:ℝ)+1) σ)
   atTop (𝓝 (inner ℂ (q1 (σ - t) (ψ.toLp 2 vl)) (wz s σ))):=by
 unfold wb
 have h0:inner ℂ (q1 (σ - t) (ψ.toLp 2 vl)) (wz s σ) =
   ∫ x:R3,sR (q2 ψ (σ - t) x)*s.u σ x:=by
  rw[L2.inner_def];refine iCA ?_;filter_upwards [qE ψ (σ - t),zW s hσ] with x h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
 rw[h0]
 have h3:Integrable (λ x:R3=>‖q2 ψ (σ - t) x‖*‖s.u σ x‖) vl:=
  ((lpM (q1 (σ - t) (ψ.toLp 2 vl))).ae_eq (qE ψ (σ - t))).norm.integrable_mul
   (wH s hσ).norm
 refine tDOM (λ x=>‖q2 ψ (σ - t) x‖*‖s.u σ x‖) (λ n=>by
   obtain ⟨f,hf⟩:=s.schwartz σ hσ;rw[hf];have h1:Continuous (q2 ψ (σ - t)):=qo ψ (σ - t);exact (((cOR.comp (qm ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul f.continuous).aestronglyMeasurable)
  h3
  (λ n=>oF λ x=>by
   rw[nM,nM,norm_real,rN (qW _ _),nCj];exact mR (mL1L (nN _) (qX _ _)) (nN _))
  (oF λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
   have hle:‖x‖≤(n:ℝ)+1:=by
    have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    linarith
   dsimp only;rw[qR (by positivity) hle,Complex.ofReal_one,one_mul])
lemma zR {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ τ in (0:ℝ)..t,wD s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 vl) (q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))))):=by
 have h0:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have h3:IntervalIntegrable (λ τ=>q1 (-τ) (qD s τ)) vl 0 t:=
  ((qu (wi s)).mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
 have h6:inner ℂ (ψ.toLp 2 vl) (q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))) =
   ∫ τ in (0:ℝ)..t,inner ℂ (q1 (τ - t) (ψ.toLp 2 vl)) (qD s τ):=by
  have h1:inner ℂ (ψ.toLp 2 vl) (q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))) =
    innerSL ℂ (q1 (-t) (ψ.toLp 2 vl)) (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ)):=by
   dsimp only [innerSL_apply_apply];rw[w4,neg_neg]
  rw[h1,← (innerSL ℂ (q1 (-t) (ψ.toLp 2 vl))).intervalIntegral_comp_comm h3];refine intervalIntegral.integral_congr λ τ _=>?_;dsimp only [innerSL_apply_apply];rw[← w4 τ,ww,show τ+-t=τ - t by ring]
 rw[h6]
 have h5:IgO (λ τ=>‖ψ.toLp 2 vl‖*‖qD s τ‖) (Icc (-l) l) vl:=
  (wi s).norm.const_mul ‖ψ.toLp 2 vl‖
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ τ=>‖ψ.toLp 2 vl‖*‖qD s τ‖) (oF λ n =>
   ((wI s ψ t (by positivity:(0:ℝ)<(n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h0 ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF λ n=>oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h0 ht (Set.uIoc_subset_uIcc hτ)
   have hmem_φ:MemLp (q2 ψ (τ - t)) 2 vl:=
    (lpM _).ae_eq (qE ψ (τ - t))
   have h4:MemLp (λ x=>‖s.u τ x‖^4*s.u τ x) 2 vl:=qG s hτ_icc
   have h1:‖wD s ψ t ((n:ℝ)+1) τ‖ ≤
     ∫ x:R3,‖q2 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖:=by
    refine (nIL _).trans (iMN (oF λ _=>nN _) (hmem_φ.norm.integrable_mul h4.norm) (oF λ x=>by
      dsimp only;rw[nM,nM,norm_real,rN (qW _ _),nCj];exact mR (mL1L (nN _) (qX _ _)) (nN _)))
   have hcs:∫ x:R3,‖q2 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖ ≤
     ‖ψ.toLp 2 vl‖*‖qD s τ‖:=by
    have h9:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h9 (oF λ _=>nN _) (oF λ _=>nN _) (by rw[ENNReal.ofReal_ofNat];exact hmem_φ.norm) (by rw[ENNReal.ofReal_ofNat];exact h4.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(qQ ψ (τ - t)).2]
    have h7:∫ x:R3,‖(‖s.u τ x‖^4:ℂ)*s.u τ x‖^2=‖qD s τ‖^2:=by
     rw[zG s hτ_icc];refine iCA (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
    rw[h7,← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_natCast ‖qD s τ‖ 2,← rpow_mul (nN _),← rpow_mul (nN _)];norm_num
   exact h1.trans hcs)
  (h5.mono_set (Set.uIcc_subset_Icc h0 ht)).intervalIntegrable
  (oF λ τ hτ=>by
   unfold wD;have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h0 ht (Set.uIoc_subset_uIcc hτ)
   have h8:inner ℂ (q1 (τ - t) (ψ.toLp 2 vl)) (qD s τ) =
     ∫ x:R3,sR (q2 ψ (τ - t) x)*(‖s.u τ x‖^4*s.u τ x):=by
    rw[L2.inner_def];refine iCA ?_;filter_upwards [qE ψ (τ - t),zy s hτ_icc] with x h1 h2;rw[h1,h2,RCLike.inner_apply,mul_comm]
   rw[h8]
   have ha:Integrable (λ x:R3=>‖q2 ψ (τ - t) x‖*‖‖s.u τ x‖^4*s.u τ x‖) vl:=
    ((lpM (q1 (τ - t) (ψ.toLp 2 vl))).ae_eq (qE ψ (τ - t))).norm.integrable_mul
     (qG s hτ_icc).norm
   refine tDOM _ (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz τ hτ_icc;rw[hf];have h1:Continuous (q2 ψ (τ - t)):=qo ψ (τ - t);exact (((cOR.comp (qm ((n:ℝ)+1)).continuous).mul (cCC.comp h1)).mul (((cOR.comp f.continuous.norm).pow 4).mul f.continuous)).aestronglyMeasurable)
    ha
    (λ n=>oF λ x=>by
     rw[nM,nM,norm_real,rN (qW _ _),nCj];exact mR (mL1L (nN _) (qX _ _)) (nN _))
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have hle:‖x‖≤(n:ℝ)+1:=by
      have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
      linarith
     dsimp only;rw[qR (by positivity) hle,Complex.ofReal_one,one_mul]))
lemma wZ {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) (t:ℝ) {M MH:ℝ} (hM_pos:0<M) (hMH_nn:0≤MH)
  (hMH:∀ τ∈Icc (-l) l,∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1)≤MH)
  (hχ_bd:∀ (R:ℝ),0<R→∀ (j:Fin 3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖→qA R j x=0∧w0 R j x=0) ∧
   |qA R j x|≤M/R∧|w0 R j x|≤M/R^2)
  (hD1_int:∀ (j:Fin 3) (σ:ℝ),Integrable (λ x:R3=>‖q6 ψ j σ x‖^2) vl)
  {R:ℝ} (hR:1≤R) {τ:ℝ} (hτ:τ∈Icc (-l) l):
  ‖we s ψ t R τ‖ ≤
   ∑ j:Fin 3,(M/R*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | R≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=by
 have h3:0<R:=by linarith only [hR]
 refine (norm_sum_le _ _).trans (fSL λ j _=>?_);obtain ⟨f,hf⟩:=s.schwartz τ hτ;have h7:ASM (s.u τ) vl:=by rw[hf];exact f.continuous.aestronglyMeasurable
 have h4:Integrable (λ x:R3=>‖s.u τ x‖^2/(‖x‖^2+1)) vl:=by
  rw[hf];refine (f.memLp 2 vl).norm.integrable_sq.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:ℝ)<‖x‖^2+1).ne')).aestronglyMeasurable (oF λ x=>by rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have hφ_m:ASM (q2 ψ (τ - t)) vl:=
  (qo ψ (τ - t)).aestronglyMeasurable
 have hd:ASM (q6 ψ j (τ - t)) vl:=
  (wd ψ j (τ - t)).aestronglyMeasurable
 let A:Set R3:={x:R3 | R≤‖x‖∧‖x‖≤2*R}
 have hi:MsS A:=
  (mLe mC cN.measurable).inter
   (mLe cN.measurable mC)
 have h1:eR ‖∫ x:R3,((w0 R j x:ℂ)*sR (q2 ψ (τ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (τ - t) x))*s.u τ x‖ ≤ eR (M/R^2)*(∫⁻ x in A,eR (‖q2 ψ (τ - t) x‖*‖s.u τ x‖)) +eR (2*M/R)*(∫⁻ x in A,eR (‖q6 ψ j (τ - t) x‖*‖s.u τ x‖)):=by
  have h6:Integrable (λ x:R3 =>
    ((w0 R j x:ℂ)*sR (q2 ψ (τ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (τ - t) x))*s.u τ x) vl:=by
   have hc:Continuous (λ x:R3 =>
     ((w0 R j x:ℂ)*sR (q2 ψ (τ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (τ - t) x))*s.u τ x):=by
    have hφ_c:Continuous (q2 ψ (τ - t)):=qo ψ (τ - t);have he:Continuous (q6 ψ j (τ - t)):=wd ψ j (τ - t);have hh:Continuous (s.u τ):=by rw[hf];exact f.continuous
    exact (((cOR.comp (wU R j)).mul (cCC.comp hφ_c)).add ((cC.mul (cOR.comp (wV R j))).mul (cCC.comp he))).mul hh
   refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) λ x hx=>?_)
   by_contra hnot
   have hgt:2*R<‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hnot
   have h0:=(hχ_bd R h3 j x).1 (Or.inr hgt);exact hx (by dsimp only;rw[h0.1,h0.2];simp)
  refine (eRl (nIL _)).trans ?_
  have hm1:AEMeasurable (λ a:R3=>eR (M/R^2) *eR (‖q2 ψ (τ - t) a‖*‖s.u τ a‖)) (vl.restrict A):=
   aemeasurable_const.mul ((hφ_m.norm.mul h7.norm).aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
  rw[eFi h6.norm (oF λ _=>nN _),← lCM _ _ eNt,← lCM _ _ eNt,← lintegral_add_left' hm1,← lInd hi];refine lM λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have hbd:=hχ_bd R h3 j x
   have hpt:‖((w0 R j x:ℂ)*sR (q2 ψ (τ - t) x) +2*(qA R j x:ℂ)*sR (q6 ψ j (τ - t) x))*s.u τ x‖ ≤ (M/R^2)*(‖q2 ψ (τ - t) x‖*‖s.u τ x‖) +(2*M/R)*(‖q6 ψ j (τ - t) x‖*‖s.u τ x‖):=by
    rw[nM];refine (mR (nA _ _) (nN _)).trans ?_;rw[add_mul,nM,nM,nM,norm_real,norm_real,nCj,nCj,norm_eq_abs,norm_eq_abs,Complex.norm_ofNat];refine add_le_add ?_ ?_
    ·rw[mul_assoc];exact mR hbd.2.2 (by positivity)
    ·have h2:2*|qA R j x|≤2*M/R:=by
      have:=mL hbd.2.1 (by norm_num:(0:ℝ)≤2)
      linarith [show 2*(M/R)=2*M/R by ring]
     rw[mul_assoc (2*|qA R j x|)];exact mR h2 (by positivity)
   refine (eRl hpt).trans_eq ?_;rw[eRa (by positivity) (by positivity),eRm (p:=M/R^2) (by positivity),eRm (p:=2*M/R) (by positivity)]
  ·rw[iNM hx]
   have hor:‖x‖<R ∨ 2*R<‖x‖:=by simp only[A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx
   have h0:=(hχ_bd R h3 j x).1 hor;rw[h0.1,h0.2];simp
 have hA_φ:=wW hR hφ_m h7 h4;have hg:=wW hR hd h7 h4
 have h5:eR (√(5*∫ x:R3,‖s.u τ x‖^2/(‖x‖^2+1))) ≤ eR (√(5*MH)):=
  eRl (rSqL (mL (hMH τ hτ) (by norm_num)))
 have hφ_le:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q2 ψ (τ - t) x‖^2))^(1/2:ℝ) ≤ eR ‖ψ.toLp 2 vl‖:=by
  have h2:∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q2 ψ (τ - t) x‖^2) ≤ eR (‖ψ.toLp 2 vl‖^2):=by
   rw[← (qQ ψ (τ - t)).2,eFi (qQ ψ (τ - t)).1
     (oF λ _=>sN _)]
   exact setLIntegral_le_lintegral _ _
  refine (ENNReal.rpow_le_rpow h2 (by norm_num:(0:ℝ)≤1/2)).trans_eq ?_;rw[eRp (sN _) (by norm_num),← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_mul (nN _)];norm_num
 have ha:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q6 ψ j (τ - t) x‖^2))^(1/2:ℝ) = eR ((∫ x in {x:R3 | R≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ)):=by
  rw[← eFi (hD1_int j (τ - t)).integrableOn
   (oF λ _=>sN _),
   eRp (iN λ _=>sN _) (by norm_num)]
 have h9:eR (M/R^2)*(∫⁻ x in A,eR (‖q2 ψ (τ - t) x‖*‖s.u τ x‖)) ≤ eR (M/R*‖ψ.toLp 2 vl‖*√(5*MH)):=by
  refine (mul_le_mul' le_rfl hA_φ).trans ?_;refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hφ_le h5) le_rfl)).trans_eq ?_;rw[← eRm (by positivity),← eRm (by positivity),← eRm (by positivity)];congr 1;field_simp [h3.ne']
 have h8:eR (2*M/R)*(∫⁻ x in A,eR (‖q6 ψ j (τ - t) x‖*‖s.u τ x‖)) ≤ eR (2*M*(∫ x in {x:R3 | R≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=by
  refine (mul_le_mul' le_rfl hg).trans ?_;rw[ha];refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl h5) le_rfl)).trans_eq ?_;rw[← eRm (by positivity),← eRm (by positivity),← eRm (by positivity)];congr 1;field_simp [h3.ne']
 have hb:=h1.trans (add_le_add h9 h8);rw[← eRa (by positivity) (by positivity)] at hb;exact (ofReal_le_ofReal_iff (by positivity)).mp hb
lemma zF {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ τ in (0:ℝ)..t,we s ψ t ((n:ℝ)+1) τ)
   atTop (𝓝 0):=by
 have h4:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;obtain ⟨M,hM_pos,hχ_bd⟩:=zp;obtain ⟨MH,hMH_nn,hMH⟩:=zA s
 choose MD1 hMD1_nn hMD1 using λ j:Fin 3=>zh ψ j
 set h3:ℝ:=Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:Fin 3=>√(MD1 j);set h8:ℝ:=3*(M*‖ψ.toLp 2 vl‖+2*M*h3)*√(5*MH)
 have hpt:∀ (n:ℕ) (τ:ℝ),τ∈Icc (-l) l → ‖we s ψ t ((n:ℝ)+1) τ‖ ≤
    ∑ j:Fin 3,(M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)):=λ n τ hτ =>
  wZ s ψ t hM_pos hMH_nn hMH hχ_bd (λ j σ=>(hMD1 j σ).1)
   (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hτ
 have h0:(0:ℂ)=∫ _τ in (0:ℝ)..t,(0:ℂ):=by simp
 rw[h0]
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>h8) (oF λ n =>
   ((wB s ψ t (by positivity:(0:ℝ)<(n:ℝ)+1)).mono
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc h4 ht))).aestronglyMeasurable measurableSet_uIoc)
  (oF λ n=>oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h4 ht (Set.uIoc_subset_uIcc hτ);refine (hpt n τ hτ_icc).trans ?_;have h9:(1:ℝ)≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
   have h7:∑ j:Fin 3,(M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)) ≤
     ∑ _j:Fin 3,((M*‖ψ.toLp 2 vl‖+2*M*h3)*√(5*MH)):=by
    refine fSL λ j _=>?_;have h1:M/((n:ℝ)+1)≤M:=div_le_self (by positivity) h9
    have h2:(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ)≤h3:=by
     have hle:∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2≤MD1 j:=by
      rw[← (hMD1 j (τ - t)).2];exact setIntegral_le_integral (hMD1 j (τ - t)).1 (oF λ _=>sN _)
     have hr:=rLP (iN λ _=>sN _) hle (by norm_num:(0:ℝ)≤1/2);rw[← Real.sqrt_eq_rpow (MD1 j)] at hr;exact hr.trans (Finset.le_sup' (λ k:Fin 3=>√(MD1 k)) (Finset.mem_univ j))
    have hA:M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖≤M*‖ψ.toLp 2 vl‖:=
     mR h1 (nN _)
    have hB:2*M*(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) ≤
      2*M*h3:=mL h2 (by positivity)
    have hC:0≤√(5*MH):=rSqN _;nlinarith
   exact h7.trans_eq (by simp[h8];ring))
  intervalIntegrable_const
  (oF λ τ hτ=>by
   have hτ_icc:τ∈Icc (-l) l:=Set.uIcc_subset_Icc h4 ht (Set.uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>nN _) (λ n=>hpt n τ hτ_icc) ?_;have ha:(0:ℝ)=∑ _j:Fin 3,(0:ℝ):=by simp
   rw[ha];refine tendsto_finsetSum _ λ j _=>?_
   have h1:Tendsto (λ n:ℕ=>M/((n:ℝ)+1)*‖ψ.toLp 2 vl‖*√(5*MH)) atTop (𝓝 0):=by
    have h6:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖ψ.toLp 2 vl‖*√(5*MH));rw[mul_zero] at h6;exact h6.congr λ n=>by ring
   have hb:Tendsto (λ n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)
     atTop (𝓝 0):=by
    have h0':(0:ℝ)=∫ _x:R3,(0:ℝ):=by simp
    rw[h0']
    have h5:(λ n:ℕ=>∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2) = λ n:ℕ=>∫ x:R3,({x:R3 | (n:ℝ)+1≤‖x‖}).indicator (λ x=>‖q6 ψ j (τ - t) x‖^2) x:=by
     ext n;rw[iInd (mLe mC cN.measurable)]
    rw[h5]
    refine tDOM (λ x=>‖q6 ψ j (τ - t) x‖^2) (λ n=>(hMD1 j (τ - t)).1.aestronglyMeasurable.indicator (mLe mC cN.measurable)) (hMD1 j (τ - t)).1 (λ n=>oF λ x=>by
      rw[rN (Set.indicator_nonneg (λ _ _=>sN _) _)];exact Set.indicator_le_self' (λ _ _=>sN _) x)
     (oF λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
      have hlt:‖x‖<(n:ℝ)+1:=by
       have:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
       linarith
      dsimp only;exact (iNM (by simp[not_le.mpr hlt]) _).symm)
   have h2:Tendsto (λ n:ℕ=>2*M *(∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ) *√(5*MH)) atTop (𝓝 0):=by
    have hr:Tendsto (λ n:ℕ =>
      (∫ x in {x:R3 | (n:ℝ)+1≤‖x‖},‖q6 ψ j (τ - t) x‖^2)^(1/2:ℝ))
      atTop (𝓝 0):=by
     have:=(Real.continuous_sqrt.tendsto 0).comp hb
     rw[Real.sqrt_zero] at this;exact this.congr λ n=>by dsimp only [Function.comp_apply];rw[Real.sqrt_eq_rpow]
    have h6:=hr.const_mul (2*M*√(5*MH));rw[mul_zero] at h6;exact h6.congr λ n=>by ring
   simpa using h1.add h2)
lemma vu {l:ℝ} (s:Sln l)
  (ψ:SW R3 ℂ) {t:ℝ} (ht:t∈Icc (-l) l):
  inner ℂ (ψ.toLp 2 vl) (wz s t) =
   inner ℂ (ψ.toLp 2 vl)
    (q1 t (wz s 0)-cI • q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))):=by
 have h4:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have h3:Tendsto (λ n:ℕ =>
   wb s ψ t ((n:ℝ)+1) t-wb s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (inner ℂ (ψ.toLp 2 vl) (wz s t)-inner ℂ (ψ.toLp 2 vl) (q1 t (wz s 0)))):=by
  have h1:=zk s ψ t ht;have h2:=zk s ψ t h4;rw[sub_self,vj] at h1;rw[zero_sub,w4,neg_neg] at h2;exact h1.sub h2
 have h0:Tendsto (λ n:ℕ =>
   wb s ψ t ((n:ℝ)+1) t-wb s ψ t ((n:ℝ)+1) 0)
   atTop (𝓝 (-cI*inner ℂ (ψ.toLp 2 vl)
    (q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))))):=by
  have h1:=((zF s ψ ht).const_mul cI).sub ((zR s ψ ht).const_mul cI);simp only[mul_zero,zero_sub,← neg_mul] at h1;exact h1.congr λ n=>(zQ s ψ ht (by positivity)).symm
 have heq:=tendsto_nhds_unique h3 h0;rw[inner_sub_right,inner_smul_right]
 linear_combination heq
lemma va {l:ℝ} (s:Sln l)
  {t:ℝ} (ht:t∈Icc (-l) l):
  wz s t=q1 t (wz s 0) -
   cI • q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ)):=by
 set rhs:L2R3:=q1 t (wz s 0) -
  cI • q1 t (∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ))
 suffices h0:wz s t-rhs=0 from sub_eq_zero.mp h0
 rw[← inner_self_eq_zero (𝕜:=ℂ)]
 have h2:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (vl:Measure R3)):=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have h1:∀ ψ:SW R3 ℂ,inner ℂ (ψ.toLp 2 vl) (wz s t-rhs)=0:=λ ψ=>by
  rw[inner_sub_right,vu s ψ ht,sub_self]
 have h3:Continuous (λ v:L2R3=>inner ℂ v (wz s t-rhs)):=
  cId.inner cC
 exact congrFun (h2.equalizer h3 cC (funext h1)) (wz s t-rhs)
lemma zE {l:ℝ} (s:Sln l)
  {t₀ t:ℝ} (ht₀:t₀∈Icc (-l) l) (ht:t∈Icc (-l) l):
  wz s t=q1 (t-t₀) (wz s t₀) -
   cI • q1 t (∫ τ in t₀..t,q1 (-τ) (qD s τ)):=by
 have h1:=va s ht;have h2:=congr_arg (q1 (t-t₀)) (va s ht₀);simp only[map_sub,map_smul,ww,sub_add_cancel] at h2
 have h0:IgO (λ τ=>q1 (-τ) (qD s τ)) (Icc (-l) l) vl:=
  qu (wi s)
 have h5:(0:ℝ)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hii':∀ a b:ℝ,a∈Icc (-l) l→b∈Icc (-l) l → IntervalIntegrable (λ τ=>q1 (-τ) (qD s τ)) vl a b:=λ a b ha hb=>by
  rcases le_total a b with hab | hba
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h0.mono_set (Icc_subset_Icc ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (h0.mono_set (Icc_subset_Icc hb.1 ha.2))).symm
 have h4:=intervalIntegral.integral_add_adjacent_intervals (hii' 0 t₀ h5 ht₀) (hii' t₀ t ht₀ ht)
 have h3:(∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ)) - (∫ τ in (0:ℝ)..t₀,q1 (-τ) (qD s τ)) =
   ∫ τ in t₀..t,q1 (-τ) (qD s τ):=(eq_sub_of_add_eq' h4).symm
 calc wz s t
   = q1 (t-t₀) (wz s t₀)+(wz s t-q1 (t-t₀) (wz s t₀)):=by abel
  _=q1 (t-t₀) (wz s t₀) -
     cI • q1 t ((∫ τ in (0:ℝ)..t,q1 (-τ) (qD s τ)) -
      (∫ τ in (0:ℝ)..t₀,q1 (-τ) (qD s τ))):=by
    rw[h1,h2,map_sub,smul_sub];abel
  _=q1 (t-t₀) (wz s t₀) -
     cI • q1 t (∫ τ in t₀..t,q1 (-τ) (qD s τ)):=by rw[h3]
lemma z9 {l:ℝ} (s:Sln l)
  {a t:ℝ} (ha:a∈Icc (-l) l) (ht:t∈Icc (-l) l) (hat:a≤t):
  wz s t=q1 (t-a) (wz s a) -
   cI • q1 t (∫ τ in Ioc a t,q1 (-τ) (qD s τ)):=by
 rw[zE s ha ht,iIOL hat]
lemma qJ (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    MemLp (λ ξ=>m ξ*(f:R3→ℂ) ξ) 2 vl:=by
  have hC0:0 ≤ max C 0:=lMR _ _;refine ((lpM f).norm.const_mul (max C 0)).mono' (hm_meas.mul (lpM f).aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
def v9 (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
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
lemma wg (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    ((v9 m hm_meas hm_bd f:L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>m ξ*(f:R3→ℂ) ξ:=
  (qJ m hm_meas hm_bd f).coeFn_toLp
def w7 (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C):L2R3 →L[ℂ] L2R3:=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp
    (v9 m hm_meas hm_bd)).comp
    (FT).toLinearIsometry.toContinuousLinearMap
lemma qL (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:L2R3):
    w7 m hm_meas hm_bd f =
      (FT).symm (v9 m hm_meas hm_bd (FT f)):=rfl
lemma wo (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (t:ℝ) (f:L2R3):
    w7 m hm_meas hm_bd (q1 t f)=q1 t (w7 m hm_meas hm_bd f):=by
  rw[qL,qL]
  change (FT).symm
      (v9 m hm_meas hm_bd ((FT)
        ((FT).symm (qb t (FT f))))) =
    (FT).symm
      (qb t ((FT)
        ((FT).symm (v9 m hm_meas hm_bd (FT f)))))
  simp only[LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wg m hm_meas hm_bd _,wg m hm_meas hm_bd _,qj t _,qj t _] with ξ h1 h2 h3 h4;rw[h1,h4,h3,h2];ring
lemma zm (m:R3→ℂ) {C:ℝ} (hm_meas:ASM m vl)
    (hm_bd:∀ ξ:R3,‖m ξ‖≤C) (f:SW R3 ℂ):
    ((w7 m hm_meas hm_bd (f.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl]
      fourierInv (λ ξ=>m ξ*fourier (f:R3→ℂ) ξ):=by
  set Ff:SW R3 ℂ:=fourier f;have hC0:0 ≤ max C 0:=lMR _ _
  have h0:MemLp (λ ξ=>m ξ*(Ff:R3→ℂ) ξ) 2 vl:=by
    refine ((Ff.memLp 2 vl).norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
  have h4:Integrable (λ ξ=>m ξ*(Ff:R3→ℂ) ξ) vl:=by
    refine (Ff.integrable.norm.const_mul (max C 0)).mono' (hm_meas.mul Ff.continuous.aestronglyMeasurable) (oF λ ξ=>?_);rw[nM];exact mR ((hm_bd ξ).trans (lML _ _)) (nN _)
  have h5:w7 m hm_meas hm_bd (f.toLp 2 vl) = (FT).symm (h0.toLp (λ ξ=>m ξ*(Ff:R3→ℂ) ξ)):=by
    rw[qL];congr 1;apply Lp.ext
    have h6:((FT (f.toLp 2 vl):L2R3):R3→ℂ) =ᵐ[vl] (Ff:R3→ℂ):=by
      have h1:=qy f.integrable (f.memLp 2 vl);exact h1
    filter_upwards [wg m hm_meas hm_bd _,h0.coeFn_toLp,h6] with ξ h1 h2 h3;rw[h1,h2,h3]
  rw[h5];exact qk h4 h0
end WeakDuhamel
end
end OMA.EndpointStrichartz

namespace OMA.HLMaximal1D
open Metric OMA.CA
noncomputable section
open MeasureTheory Set Filter Real Function
open scoped ENNReal NNReal BigOperators Topology
def qh (f:ℝ→ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
 ⨆ m:ℤ,eR ((2*(2:ℝ)^m)⁻¹) *∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s
lemma wX (f:ℝ→ℝ≥0∞) (hf:Msb f) (r:ℝ):
  Msb (λ t:ℝ=>∫⁻ s in Ioo (t-r) (t+r),f s):=by
 have heq:(λ t:ℝ=>∫⁻ s in Ioo (t-r) (t+r),f s) = λ t:ℝ=>∫⁻ s:ℝ,{p:ℝ × ℝ | p.1-r<p.2∧p.2<p.1+r}.indicator (λ p:ℝ × ℝ=>f p.2) (t,s):=by
  ext t;rw[← lInd mIoo];refine lC λ s=>?_
  by_cases h:t-r<s∧s<t+r
  ·simp only[indicator,mem_Ioo,mem_setOf_eq,if_pos h]
  ·simp only[indicator,mem_Ioo,mem_setOf_eq,if_neg h]
 rw[heq]
 have hS:MsS {p:ℝ × ℝ | p.1-r<p.2∧p.2<p.1+r}:=
  (mLt (mFst.sub mC) mSnd).inter
   (mLt mSnd (mFst.add mC))
 exact ((hf.comp mSnd).indicator hS).lintegral_prod_right'
lemma wE (f:ℝ→ℝ≥0∞) (hf:Msb f):Msb (qh f):=
 Measurable.iSup λ m=>mC.mul (wX f hf ((2:ℝ)^m))
lemma vn {f g:ℝ→ℝ≥0∞} (hf:Msb f) (t:ℝ):
  qh (λ s=>f s+g s) t≤qh f t+qh g t:=by
 refine iSup_le λ m=>?_;rw[lintegral_add_left hf,mul_add];exact add_le_add (le_iSup (λ m:ℤ=>eR ((2*(2:ℝ)^m)⁻¹) *∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s) m) (le_iSup (λ m:ℤ=>eR ((2*(2:ℝ)^m)⁻¹) *∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),g s) m)
lemma zv {f:ℝ→ℝ≥0∞} {c:ℝ≥0∞} (hfc:∀ s,f s≤c) (t:ℝ):
  qh f t≤c:=by
 refine iSup_le λ m=>?_;have hr:0<(2:ℝ)^m:=by positivity
 calc
  eR ((2*(2:ℝ)^m)⁻¹) *
    ∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s
   ≤ eR ((2*(2:ℝ)^m)⁻¹) *
    ∫⁻ _ in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),c:=
    mul_le_mul' le_rfl (lM hfc)
  _=eR ((2*(2:ℝ)^m)⁻¹) *
    (c*vl (Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m))):=by
    rw[setLIntegral_const]
  _=eR ((2*(2:ℝ)^m)⁻¹) *
    (c*eR (2*(2:ℝ)^m)):=by
    rw[vIoo]
    congr 2
    ring
  _=(eR ((2*(2:ℝ)^m)⁻¹)*eR (2*(2:ℝ)^m))*c:=by ring
  _=1*c:=by rw[← eRm (by positivity),inv_mul_cancel₀ (by positivity),eR1]
  _=c:=one_mul c
lemma zZ {ι:Type*} [DecidableEq ι]
  (c r:ι→ℝ) (hr:∀ i,0<r i):
  ∀ F:Finset ι,∃ G:Finset ι,G ⊆ F ∧(∀ i∈G,∀ j∈G,i≠j→Disjoint (Ioo (c i-r i) (c i+r i)) (Ioo (c j-r j) (c j+r j))) ∧(⋃ i∈F,Ioo (c i-r i) (c i+r i)) ⊆ ⋃ j∈G,Ioo (c j-3*r j) (c j+3*r j):=by
 intro F
 induction hcard:F.card using Nat.strong_induction_on generalizing F with
 | h n ih =>
  by_cases hF:F.Nonempty
  ·obtain ⟨i0,hi0,hmax⟩:=F.exists_max_image r hF
   classical
   set F':Finset ι:=F.filter λ i =>
    Disjoint (Ioo (c i-r i) (c i+r i)) (Ioo (c i0-r i0) (c i0+r i0))
   have h3:i0∉F':=by
    intro hmem;have h0:=(Finset.mem_filter.mp hmem).2
    have h4:c i0∈Ioo (c i0-r i0) (c i0+r i0):=
     ⟨by linarith [hr i0],by linarith [hr i0]⟩
    exact disjoint_left.mp h0 h4 h4
   have h1:F' ⊆ F:=Finset.filter_subset _ _
   have h2:F'.card<n:=by
    rw[← hcard]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
     ⟨h1,λ heq=>h3 (heq ▸ hi0)⟩)
   obtain ⟨G',hG'_sub,hG'_disj,hG'_cov⟩:=ih F'.card h2 F' rfl;refine ⟨insert i0 G',Finset.insert_subset hi0 (hG'_sub.trans h1),?_,?_⟩
   ·intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi'
    ·rcases Finset.mem_insert.mp hj with rfl | hj'
     ·exact absurd rfl hij
     ·exact (Finset.mem_filter.mp (hG'_sub hj')).2.symm
    ·rcases Finset.mem_insert.mp hj with rfl | hj'
     ·exact (Finset.mem_filter.mp (hG'_sub hi')).2
     ·exact hG'_disj i hi' j hj' hij
   ·intro x hx
    simp only[mem_iUnion] at hx ⊢;obtain ⟨i,hi,hxi⟩:=hx
    by_cases h0:Disjoint (Ioo (c i-r i) (c i+r i)) (Ioo (c i0-r i0) (c i0+r i0))
    ·have hi':i∈F':=Finset.mem_filter.mpr ⟨hi,h0⟩
     have hx':x∈⋃ k∈F',Ioo (c k-r k) (c k+r k):=
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi',hxi⟩⟩
     obtain ⟨j,hj⟩:=mem_iUnion.mp (hG'_cov hx');obtain ⟨hjG,hxj'⟩:=mem_iUnion.mp hj;exact ⟨j,Finset.mem_insert_of_mem hjG,hxj'⟩
    ·rw[Set.not_disjoint_iff] at h0
     obtain ⟨z,hzi,hzi0⟩:=h0;have hri:r i≤r i0:=hmax i hi;refine ⟨i0,Finset.mem_insert_self i0 G',?_,?_⟩
     ·linarith [hxi.1,hzi.2,hzi0.1]
     ·linarith [hxi.2,hzi.1,hzi0.2]
  ·rw[Finset.not_nonempty_iff_eq_empty] at hF
   subst hF
   exact ⟨∅,Finset.Subset.refl _,λ _ h=>(Finset.notMem_empty _ h).elim,by simp⟩
lemma vg (f:ℝ→ℝ≥0∞) (hf:Msb f) {t:ℝ≥0∞} (ht0:0<t) (ht_top:t≠⊤):
  vl {x:ℝ | t<qh f x}≤(3/t)*∫⁻ s:ℝ,f s:=by
 have h3:MsS {x:ℝ | t<qh f x}:=
  mLt mC (wE f hf)
 have hc:∀ K:Set ℝ,IsCompact K→K ⊆ {x:ℝ | t<qh f x} → vl K≤(3/t)*∫⁻ s:ℝ,f s:=by
  intro K hK hK_sub
  have h0:∀ x∈K,∃ m:ℤ,t<eR ((2*(2:ℝ)^m)⁻¹) *∫⁻ s in Ioo (x-(2:ℝ)^m) (x+(2:ℝ)^m),f s:=by
   intro x hx;have hlt:t<qh f x:=hK_sub hx;exact lt_iSup_iff.mp hlt
  choose m hm using λ x:K=>h0 x.1 x.2
  have h8:K ⊆ ⋃ x:K,Ioo (x.1-(2:ℝ)^(m x)) (x.1+(2:ℝ)^(m x)):=by
   intro x hx;refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_,?_⟩
   ·have:(0:ℝ)<(2:ℝ)^(m ⟨x,hx⟩):=by positivity
    linarith
   ·have:(0:ℝ)<(2:ℝ)^(m ⟨x,hx⟩):=by positivity
    linarith
  obtain ⟨F,hKF⟩:=hK.elim_finite_subcover (λ x:K=>Ioo (x.1-(2:ℝ)^(m x)) (x.1+(2:ℝ)^(m x))) (λ _=>isOpen_Ioo) h8;obtain ⟨G,hGF,hG_disj,hG_cov⟩:=zZ (λ x:K=>x.1) (λ x:K=>(2:ℝ)^(m x)) (λ _=>by positivity) F
  have h4:vl K≤∑ j∈G,eR (6*(2:ℝ)^(m j)):=by
   calc
    vl K
     ≤ vl (⋃ j∈G,Ioo (j.1-3*(2:ℝ)^(m j)) (j.1+3*(2:ℝ)^(m j))):=
      measure_mono (hKF.trans hG_cov)
    _≤∑ j∈G,vl (Ioo (j.1-3*(2:ℝ)^(m j)) (j.1+3*(2:ℝ)^(m j))):=
      measure_biUnion_finset_le G _
    _=∑ j∈G,eR (6*(2:ℝ)^(m j)):=by
      refine fSC rfl λ j _=>?_
      rw[vIoo]
      congr 1;ring
  have h9:∀ j∈G,eR (6*(2:ℝ)^(m j)) ≤ (3/t)*∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by
   intro j _;have hj:=(hm j).le;have hd:(0:ℝ)<2*(2:ℝ)^(m j):=by positivity
   have h1:t*eR (2*(2:ℝ)^(m j)) ≤
     ∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by
    calc
     t*eR (2*(2:ℝ)^(m j))
      ≤ (eR ((2*(2:ℝ)^(m j))⁻¹) *
        ∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s) *
        eR (2*(2:ℝ)^(m j)):=
       mul_le_mul' hj le_rfl
     _=(eR ((2*(2:ℝ)^(m j))⁻¹)*eR (2*(2:ℝ)^(m j))) *
        ∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by ring
     _=∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by
       rw[← eRm (by positivity),inv_mul_cancel₀ hd.ne',
        eR1,one_mul]
   have h6:eR (6*(2:ℝ)^(m j)) =
     3*eR (2*(2:ℝ)^(m j)):=by
    rw[show (6:ℝ)*(2:ℝ)^(m j)=3*(2*(2:ℝ)^(m j)) by ring,eRm (by norm_num),eRoN]
   rw[h6]
   calc
    (3:ℝ≥0∞)*eR (2*(2:ℝ)^(m j))
     = (3/t)*(t*eR (2*(2:ℝ)^(m j))):=by rw[div_eq_mul_inv,mul_assoc,← mul_assoc t⁻¹,ENNReal.inv_mul_cancel ht0.ne' ht_top,one_mul]
    _≤(3/t)*∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=
      mul_le_mul' le_rfl h1
  calc
   vl K
    ≤ ∑ j∈G,eR (6*(2:ℝ)^(m j)):=h4
   _≤∑ j∈G,(3/t)*∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=
     fSL h9
   _=(3/t)*∑ j∈G,∫⁻ s in Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by rw[fMS]
   _=(3/t)*∫⁻ s in ⋃ j∈G,Ioo (j.1-(2:ℝ)^(m j)) (j.1+(2:ℝ)^(m j)),f s:=by
     rw[lintegral_biUnion_finset (λ i hi j hj hij=>hG_disj i hi j hj hij)
      (λ _ _=>mIoo)]
   _≤(3/t)*∫⁻ s:ℝ,f s:=
     mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
 have h7:∀ R:ℕ,vl ({x:ℝ | t<qh f x} ∩ Icc (-(R:ℝ)) R) ≤ (3/t)*∫⁻ s:ℝ,f s:=by
  intro R
  have hb:MsS ({x:ℝ | t<qh f x} ∩ Icc (-(R:ℝ)) R):=
   h3.inter mIcc
  have he:vl ({x:ℝ | t<qh f x} ∩ Icc (-(R:ℝ)) R)≠⊤:=by
   refine ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) ?_);rw[Real.volume_Icc];exact ENNReal.ofReal_lt_top
  rw[hb.measure_eq_iSup_isCompact_of_ne_top he];refine iSup_le λ K=>iSup_le λ hK_sub=>iSup_le λ hK=>?_;exact hc K hK (hK_sub.trans inter_subset_left)
 have h5:{x:ℝ | t<qh f x}=⋃ R:ℕ,({x:ℝ | t<qh f x} ∩ Icc (-(R:ℝ)) R):=by
  ext x;simp only[mem_iUnion,mem_inter_iff,mem_Icc];refine ⟨λ hx=>?_,λ ⟨_,hx,_⟩=>hx⟩
  obtain ⟨R,hR⟩:=exists_nat_ge |x|
  exact ⟨R,hx,neg_le_of_abs_le hR,le_of_abs_le hR⟩
 have ha:Monotone (λ R:ℕ=>{x:ℝ | t<qh f x} ∩ Icc (-(R:ℝ)) R):=by
  intro m n hmn x ⟨hx,h1,h2⟩;have hmnR:(m:ℝ)≤n:=Nat.cast_le.mpr hmn;exact ⟨hx,by linarith,by linarith⟩
 rw[h5,ha.measure_iUnion];exact iSup_le h7
lemma vt (f:ℝ→ℝ≥0∞) (hf:Msb f):
  ∫⁻ t:ℝ,(qh f t)^(2:ℝ)≤eR 24*∫⁻ s:ℝ,(f s)^(2:ℝ):=by
 have h9:Msb (qh f):=wE f hf
 have hh:∀ g:ℝ→ℝ≥0∞,Msb g → ∫⁻ x:ℝ,(g x)^(2:ℝ) =
    ∫⁻ u in Ioi (0:ℝ),eR (2*u)*vl {x:ℝ | eR u<g x}:=by
  intro g hg
  have h1d:∀ a:ℝ≥0∞,a^(2:ℝ) =
    ∫⁻ u in Ioi (0:ℝ),{u:ℝ | eR u<a}.indicator
     (λ u=>eR (2*u)) u:=by
   intro a
   by_cases ha_top:a=⊤
   ·subst ha_top
    rw[ENNReal.top_rpow_of_pos (by norm_num)];symm
    have h4:∀ u:ℝ,{u:ℝ | eR u<⊤}.indicator (λ u=>eR (2*u)) u=eR (2*u):=λ u=>by
     simp only[indicator,mem_setOf_eq,ENNReal.ofReal_lt_top,↓reduceIte]
    simp_rw [h4];refine eq_top_iff.mpr (le_of_forall_lt λ b hb=>?_);obtain ⟨N,hN⟩:=exists_nat_gt b.toReal;have hl:(0:ℝ)<(N:ℝ)+1:=by positivity
    have h6:Icc (1:ℝ) ((N:ℝ)+2) ⊆ Ioi (0:ℝ):=λ u hu=>by
     simp only[mem_Icc] at hu;simp only[mem_Ioi];linarith [hu.1]
    calc
     b=eR b.toReal:=(eRt hb.ne).symm
     _<eR ((N:ℝ)+1):=ENNReal.ofReal_lt_ofReal_iff hl |>.mpr (by linarith)
     _≤eR (2*((N:ℝ)+1)):=eRl (by linarith)
     _=∫⁻ _ in Icc (1:ℝ) ((N:ℝ)+2),eR 2:=by
       rw[setLIntegral_const,Real.volume_Icc,← eRm (by norm_num)]
       congr 1;ring
     _≤∫⁻ u in Icc (1:ℝ) ((N:ℝ)+2),eR (2*u):=
       sLM mIcc λ u hu=>eRl (by
        simp only[mem_Icc] at hu;linarith [hu.1])
     _≤∫⁻ u in Ioi (0:ℝ),eR (2*u):=
       lintegral_mono_set h6
   ·set r:ℝ:=a.toReal
    have hr0:0≤r:=ENNReal.toReal_nonneg;have har:a=eR r:=(eRt ha_top).symm;rw[har,eRp hr0 (by norm_num),rP2]
    have h3:∀ u∈Ioi (0:ℝ),
      {u:ℝ | eR u<eR r}.indicator
       (λ u=>eR (2*u)) u =
      (Ioo (0:ℝ) r).indicator (λ u=>eR (2*u)) u:=by
     intro u hu;have hu0:0<u:=hu
     by_cases hur:u<r
     ·have h1:eR u<eR r:=
       (ENNReal.ofReal_lt_ofReal_iff (lt_trans hu0 hur)).mpr hur
      have h2:0<u∧u<r:=⟨hu0,hur⟩;simp only[indicator,mem_setOf_eq,mem_Ioo,if_pos h1,if_pos h2]
     ·have h1:¬ eR u<eR r:=by
       rw[not_lt];exact eRl (not_lt.mp hur)
      have h2:¬ (0<u∧u<r):=λ h=>hur h.2;simp only[indicator,mem_setOf_eq,mem_Ioo,if_neg h1,if_neg h2]
    rw[setLIntegral_congr_fun mIoi h3,lInd mIoo,Measure.restrict_restrict mIoo,inter_eq_left.mpr Ioo_subset_Ioi_self];have h5:Continuous (λ u:ℝ=>2*u):=cC.mul cId
    rw[← eFi
     (h5.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
     (aRoM mIoo λ u hu=>by
      show (0:ℝ)≤2*u;simp only[mem_Ioo] at hu;linarith [hu.1])]
    rw[Measure.restrict_congr_set Ioo_ae_eq_Ioc,← iIOL hr0];congr 1
    have hk:∀ u∈uIcc (0:ℝ) r,HasDerivAt (λ x:ℝ=>x^2) (2*u) u:=by
     intro u _;simpa using hasDerivAt_pow 2 u
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hk (h5.intervalIntegrable 0 r)];ring
  simp_rw [h1d]
  have h0:Msb (λ p:ℝ × ℝ =>
    {p:ℝ × ℝ | eR p.2<g p.1}.indicator (λ p=>eR (2*p.2)) p):=by
   have hS:MsS {p:ℝ × ℝ | eR p.2<g p.1}:=
    mLt (eOR.measurable.comp mSnd)
     (hg.comp mFst)
   exact ((eOR.measurable.comp (mC.mul mSnd)).indicator hS)
  have hp:∀ x:ℝ,(∫⁻ u in Ioi (0:ℝ),{u:ℝ | eR u<g x}.indicator (λ u=>eR (2*u)) u) =
    ∫⁻ u in Ioi (0:ℝ),{p:ℝ × ℝ | eR p.2<g p.1}.indicator
     (λ p=>eR (2*p.2)) (x,u):=by
   intro x;refine lC λ u=>?_
   by_cases h:eR u<g x
   ·simp only[indicator,mem_setOf_eq,if_pos h]
   ·simp only[indicator,mem_setOf_eq,if_neg h]
  simp_rw [hp];rw[lSwp h0.aemeasurable];refine setLIntegral_congr_fun mIoi λ u _=>?_
  have hS:MsS {x:ℝ | eR u<g x}:=
   mLt mC hg
  have h4:(λ x:ℝ=>{p:ℝ × ℝ | eR p.2<g p.1}.indicator (λ p=>eR (2*p.2)) (x,u)) =
    {x:ℝ | eR u<g x}.indicator (λ _=>eR (2*u)):=by
   ext x
   by_cases h:eR u<g x
   ·simp only[indicator,mem_setOf_eq,if_pos h]
   ·simp only[indicator,mem_setOf_eq,if_neg h]
  rw[h4,lInd hS,setLIntegral_const]
 rw[hh (qh f) h9]
 have hd:∀ u∈Ioi (0:ℝ),vl {x:ℝ | eR u<qh f x} ≤ (6/eR u)*∫⁻ s in {s:ℝ | eR (u/2)<f s},f s:=by
  intro u hu;have hu0:0<u:=hu;have h8:0<eR (u/2):=eRpos.mpr (by linarith);have h7:eR (u/2)≠⊤:=eNt;set S1:Set ℝ:={s:ℝ | eR (u/2)<f s};have hS1:MsS S1:=mLt mC hf;set f1:ℝ→ℝ≥0∞:=S1.indicator f;set f2:ℝ→ℝ≥0∞:=S1ᶜ.indicator f;have ha:Msb f1:=hf.indicator hS1
  have hm:∀ s,f s=f1 s+f2 s:=λ s=>by
   by_cases hs:s∈S1
   ·simp[f1,f2,hs]
   ·simp[f1,f2,hs]
  have hj:∀ s,f2 s≤eR (u/2):=λ s=>by
   by_cases hs:s∈S1
   ·simp[f2,hs]
   ·rw[show f2 s=f s from iM (show s∈S1ᶜ from hs) f]
    exact not_lt.mp hs
  have ho:{x:ℝ | eR u<qh f x} ⊆
    {x:ℝ | eR (u/2)<qh f1 x}:=by
   intro x hx
   have hn:qh f x≤qh f1 x+eR (u/2):=by
    calc
     qh f x=qh (λ s=>f1 s+f2 s) x:=by congr 1;ext s;exact hm s
     _≤qh f1 x+qh f2 x:=vn ha x
     _≤qh f1 x+eR (u/2):=
       add_le_add le_rfl (zv hj x)
   have hc:eR u=eR (u/2)+eR (u/2):=by
    rw[← eRa (by linarith) (by linarith)];congr 1;ring
   by_contra hle
   simp only[mem_setOf_eq,not_lt] at hle
   have:qh f x≤eR u:=by rw[hc];exact hn.trans (add_le_add hle le_rfl)
   exact not_lt_of_ge this hx
  calc
   vl {x:ℝ | eR u<qh f x}
    ≤ vl {x:ℝ | eR (u/2)<qh f1 x}:=measure_mono ho
   _≤(3/eR (u/2))*∫⁻ s:ℝ,f1 s:=
     vg f1 ha h8 h7
   _=(6/eR u)*∫⁻ s in S1,f s:=by
     rw[lInd hS1]
     congr 1
     have h2:eR u=2*eR (u/2):=by
      conv_lhs=>rw[show u=2*(u/2) by ring]
      rw[eRm (by norm_num),eRoN]
     rw[h2,ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      show (6:ℝ≥0∞)=2*3 by norm_num,mul_comm (2⁻¹:ℝ≥0∞),mul_assoc,
      ← mul_assoc (2⁻¹:ℝ≥0∞),ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top,one_mul]
 calc
  ∫⁻ u in Ioi (0:ℝ),eR (2*u)*vl {x:ℝ | eR u<qh f x}
   ≤ ∫⁻ u in Ioi (0:ℝ),eR (2*u) *
     ((6/eR u)*∫⁻ s in {s:ℝ | eR (u/2)<f s},f s):=
    sLM mIoi λ u hu=>mul_le_mul' le_rfl (hd u hu)
  _=∫⁻ u in Ioi (0:ℝ),eR 12 *
     ∫⁻ s in {s:ℝ | eR (u/2)<f s},f s:=by
    refine setLIntegral_congr_fun mIoi λ u hu=>?_
    have hu0:0<u:=hu
    rw[← mul_assoc]
    congr 1
    rw[eRm (by norm_num),eRoN,div_eq_mul_inv,
     show (2:ℝ≥0∞)*eR u*(6*(eR u)⁻¹) =
      (2*6)*(eR u*(eR u)⁻¹) by ring,
     ENNReal.mul_inv_cancel (eRpos.mpr hu0).ne' eNt,
     mul_one,show (2:ℝ≥0∞)*6=12 by norm_num,eRoN]
  _=eR 12*∫⁻ u in Ioi (0:ℝ),
     ∫⁻ s:ℝ,{p:ℝ × ℝ | eR (p.1/2)<f p.2}.indicator
      (λ p=>f p.2) (u,s):=by
    rw[lCM _ _ eNt]
    congr 1
    refine setLIntegral_congr_fun mIoi λ u _=>?_
    rw[← lInd (mLt mC hf)]
    refine lC λ s=>?_
    by_cases h:eR (u/2)<f s
    ·simp only[indicator,mem_setOf_eq,if_pos h]
    ·simp only[indicator,mem_setOf_eq,if_neg h]
  _=eR 12*∫⁻ s:ℝ,
     ∫⁻ u in Ioi (0:ℝ),{p:ℝ × ℝ | eR (p.1/2)<f p.2}.indicator
      (λ p=>f p.2) (u,s):=by
    congr 1
    have hS:MsS {p:ℝ × ℝ | eR (p.1/2)<f p.2}:=
     mLt (eOR.measurable.comp
      (mFst.div_const 2)) (hf.comp mSnd)
    exact lSwp ((hf.comp mSnd).indicator hS).aemeasurable
  _=eR 24*∫⁻ s:ℝ,(f s)^(2:ℝ):=by
    have hi:∀ s:ℝ,
      ∫⁻ u in Ioi (0:ℝ),{p:ℝ × ℝ | eR (p.1/2)<f p.2}.indicator
       (λ p=>f p.2) (u,s)=2*(f s)^(2:ℝ):=by
     intro s
     have hSm:MsS {u:ℝ | eR (u/2)<f s}:=
      mLt (eOR.measurable.comp (mId.div_const 2))
       mC
     have h4:(λ u:ℝ=>{p:ℝ × ℝ | eR (p.1/2)<f p.2}.indicator
       (λ p=>f p.2) (u,s)) =
       {u:ℝ | eR (u/2)<f s}.indicator (λ _=>f s):=by
      ext u
      by_cases h:eR (u/2)<f s
      ·simp only[indicator,mem_setOf_eq,if_pos h]
      ·simp only[indicator,mem_setOf_eq,if_neg h]
     rw[h4,lInd hSm,Measure.restrict_restrict hSm,setLIntegral_const]
     by_cases hfs:f s=⊤
     ·rw[hfs,ENNReal.top_rpow_of_pos (by norm_num)]
      have h3:{u:ℝ | eR (u/2)<⊤} ∩ Ioi (0:ℝ)=Ioi (0:ℝ):=by ext u;simp[ENNReal.ofReal_lt_top]
      rw[h3,Real.volume_Ioi,ENNReal.top_mul_top,ENNReal.mul_top (by norm_num)]
     ·set r:ℝ:=(f s).toReal
      have hr0:0≤r:=ENNReal.toReal_nonneg
      have hfr:f s=eR r:=(eRt hfs).symm
      rw[hfr,eRp hr0 (by norm_num),rP2]
      have h3:{u:ℝ | eR (u/2)<eR r} ∩ Ioi (0:ℝ) =
        Ioo (0:ℝ) (2*r):=by
       ext u
       simp only[mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
       constructor
       ·rintro ⟨hlt,hu0⟩
        refine ⟨hu0,?_⟩
        have he:0<r:=by
         by_contra hle;rw[not_lt] at hle
         have:r=0:=le_antisymm hle hr0
         rw[this,eRz] at hlt
         exact not_lt_zero' hlt
        have:=(ENNReal.ofReal_lt_ofReal_iff he).mp hlt
        linarith
       ·rintro ⟨hu0,hu2r⟩
        refine ⟨(ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith),hu0⟩
      rw[h3,vIoo,sub_zero,eRm (by norm_num),
       eRoN,← mul_assoc,mul_comm (eR r) 2,mul_assoc,
       ← eRm hr0,sq]
    simp_rw [hi]
    rw[lCM 2 _ ENNReal.ofNat_ne_top,← mul_assoc,
     show eR 12*2=eR 24 by
      rw[eRoN,eRoN];norm_num]
def qM (k:ℤ) (τ:ℝ):ℝ:=
 if |τ|≤(2:ℝ)^(-2*k) then (2:ℝ)^(2*k)
 else (2:ℝ)^(2*k)*((2:ℝ)^(2*k)*|τ|)^(-(9/8:ℝ))
lemma wK (k:ℤ) (τ:ℝ):0≤qM k τ:=by
 unfold qM;split_ifs
 ·positivity
 ·exact mN (by positivity) (rNN (by positivity) _)
lemma zf (k:ℤ) {f:ℝ→ℝ≥0∞} (hf:Msb f) (t:ℝ):
  ∫⁻ s:ℝ,eR (qM k (t-s))*f s≤eR 60*qh f t:=by
 have hpt:∀ s:ℝ,eR (qM k (t-s))*f s ≤ eR ((2:ℝ)^(2*k)) *(Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s +∑' j:ℕ,eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *(Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k)) (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s:=by
  intro s
  by_cases hsmall:|t-s|≤(2:ℝ)^(-2*k)
  ·have hb:s∈Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k)):=by
    have h1:(2:ℝ)^(-2*k)<(2:ℝ)^(1-2*k):=
     zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hl:-(2:ℝ)^(-2*k)≤t-s∧t-s≤(2:ℝ)^(-2*k):=abs_le.mp hsmall;exact ⟨by linarith,by linarith⟩
   calc
    eR (qM k (t-s))*f s
     = eR ((2:ℝ)^(2*k))*f s:=by rw[qM,if_pos hsmall]
    _=eR ((2:ℝ)^(2*k)) *
       (Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s:=by
      rw[iM hb]
    _≤_:=le_self_add
  ·push_neg at hsmall
   have h3:1<(2:ℝ)^(2*k)*|t-s|:=by
    have h1:(2:ℝ)^(2*k)*(2:ℝ)^(-2*k)=1:=by rw[← zpow_add₀ (by norm_num)];simp
    nlinarith [zpow_pos (by norm_num:(0:ℝ)<2) (2*k)]
   set R:ℝ:=(2:ℝ)^(2*k)*|t-s|
   set j:ℕ:=Nat.floor (Real.logb 2 R);have h0:0≤Real.logb 2 R:=Real.logb_nonneg (by norm_num) h3.le;have hi:(j:ℝ)≤Real.logb 2 R:=Nat.floor_le h0;have he:Real.logb 2 R<(j:ℝ)+1:=Nat.lt_floor_add_one _
   have hg:(2:ℝ)^j≤R:=by
    calc
     (2:ℝ)^j=(2:ℝ)^(j:ℝ):=(rRN 2 j).symm
     _≤(2:ℝ)^(Real.logb 2 R):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hi
     _=R:=Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
   have hm:R<(2:ℝ)^(j+1):=by
    calc
     R=(2:ℝ)^(Real.logb 2 R):=(Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
     _<(2:ℝ)^((j:ℝ)+1):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) he
     _=(2:ℝ)^(j+1):=by rw[← Nat.cast_add_one,rRN]
   have hb:s∈Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k)) (t+(2:ℝ)^((j:ℤ)+1-2*k)):=by
    have h8:|t-s| < (2:ℝ)^((j:ℤ)+1-2*k):=by
     have h1:(2:ℝ)^(2*k)*(2:ℝ)^((j:ℤ)+1-2*k)=(2:ℝ)^(j+1):=by
      rw[← zpow_add₀ (by norm_num)]
      have:(2*k)+((j:ℤ)+1-2*k)=((j+1:ℕ):ℤ):=by push_cast;ring
      rw[this,zpow_natCast]
     have hh:(0:ℝ)<(2:ℝ)^(2*k):=by positivity
     nlinarith
    have hl:=abs_lt.mp h8;exact ⟨by linarith,by linarith⟩
   have h6:R^(-(9/8:ℝ))≤((2:ℝ)^(-(9/8:ℝ)))^j:=by
    calc
     R^(-(9/8:ℝ))
      ≤ ((2:ℝ)^j)^(-(9/8:ℝ)):=
       Real.rpow_le_rpow_of_nonpos (by positivity) hg (by norm_num)
     _=((2:ℝ)^(j:ℝ))^(-(9/8:ℝ)):=by rw[rRN]
     _=(2:ℝ)^((j:ℝ)*(-(9/8:ℝ))):=(rRM (by norm_num) _ _).symm
     _=(2:ℝ)^((-(9/8:ℝ))*(j:ℝ)):=by ring_nf
     _=((2:ℝ)^(-(9/8:ℝ)))^(j:ℝ):=rRM (by norm_num) _ _
     _=((2:ℝ)^(-(9/8:ℝ)))^j:=rRN _ j
   calc
    eR (qM k (t-s))*f s
     = eR ((2:ℝ)^(2*k)*R^(-(9/8:ℝ)))*f s:=by rw[qM,if_neg (not_le.mpr hsmall)]
    _≤eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j)*f s:=
      mul_le_mul' (eRl
       (mL h6 (by positivity))) le_rfl
    _=eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
       (Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k))
        (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s:=by
      rw[iM hb]
    _≤∑' j':ℕ,eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j') *
       (Ioo (t-(2:ℝ)^((j':ℤ)+1-2*k))
        (t+(2:ℝ)^((j':ℤ)+1-2*k))).indicator f s:=
      ENNReal.le_tsum j
    _≤_:=le_add_self
 have h4:∀ m:ℤ,∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s ≤ eR (2*(2:ℝ)^m)*qh f t:=by
  intro m;have hh:(0:ℝ)<2*(2:ℝ)^m:=by positivity
  have hj:eR ((2*(2:ℝ)^m)⁻¹) *∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s≤qh f t:=
   le_iSup (λ m':ℤ=>eR ((2*(2:ℝ)^m')⁻¹) *∫⁻ s in Ioo (t-(2:ℝ)^m') (t+(2:ℝ)^m'),f s) m
  calc
   ∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s
    = (eR (2*(2:ℝ)^m)*eR ((2*(2:ℝ)^m)⁻¹)) *
      ∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s:=by
     rw[← eRm (by positivity),mul_inv_cancel₀ hh.ne',
      eR1,one_mul]
   _=eR (2*(2:ℝ)^m) *
      (eR ((2*(2:ℝ)^m)⁻¹) *
       ∫⁻ s in Ioo (t-(2:ℝ)^m) (t+(2:ℝ)^m),f s):=by ring
   _≤eR (2*(2:ℝ)^m)*qh f t:=mul_le_mul' le_rfl hj
 have hd:Msb (λ s:ℝ=>eR ((2:ℝ)^(2*k)) *(Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s):=
  mC.mul (hf.indicator mIoo)
 have hc:∀ j:ℕ,Msb (λ s:ℝ =>
   eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *(Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k))
     (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s):=λ j =>
  mC.mul (hf.indicator mIoo)
 have ha:∫⁻ s:ℝ,eR ((2:ℝ)^(2*k)) *(Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s ≤ eR 4*qh f t:=by
  rw[lCM _ _ eNt,lInd mIoo]
  calc
   eR ((2:ℝ)^(2*k)) *
     ∫⁻ s in Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k)),f s
    ≤ eR ((2:ℝ)^(2*k)) *
     (eR (2*(2:ℝ)^(1-2*k))*qh f t):=
     mul_le_mul' le_rfl (h4 (1-2*k))
   _=(eR ((2:ℝ)^(2*k))*eR (2*(2:ℝ)^(1-2*k))) *
      qh f t:=by ring
   _=eR 4*qh f t:=by
     rw[← eRm (by positivity)]
     congr 2
     have h1:(2:ℝ)^(2*k)*(2:ℝ)^(1-2*k)=2:=by
      rw[← zpow_add₀ (by norm_num)]
      have:(2*k)+(1-2*k)=1:=by ring
      rw[this,zpow_one]
     linarith
 have h9:∀ j:ℕ,∫⁻ s:ℝ,eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *(Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k)) (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s ≤ eR (4*((2:ℝ)^(-(1/8:ℝ)))^j)*qh f t:=by
  intro j;rw[lCM _ _ eNt,lInd mIoo]
  calc
   eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
     ∫⁻ s in Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k))
      (t+(2:ℝ)^((j:ℤ)+1-2*k)),f s
    ≤ eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
     (eR (2*(2:ℝ)^((j:ℤ)+1-2*k))*qh f t):=
     mul_le_mul' le_rfl (h4 ((j:ℤ)+1-2*k))
   _=(eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
      eR (2*(2:ℝ)^((j:ℤ)+1-2*k)))*qh f t:=by ring
   _=eR (4*((2:ℝ)^(-(1/8:ℝ)))^j)*qh f t:=by
     rw[← eRm (by positivity)]
     congr 2
     have h1:(2:ℝ)^(2*k)*(2:ℝ)^((j:ℤ)+1-2*k)=2*(2:ℝ)^j:=by
      rw[← zpow_add₀ (by norm_num)]
      have:(2*k)+((j:ℤ)+1-2*k)=((j+1:ℕ):ℤ):=by push_cast;ring
      rw[this,zpow_natCast,pow_succ']
     have h2:((2:ℝ)^(-(9/8:ℝ)))^j*(2:ℝ)^j =
       ((2:ℝ)^(-(1/8:ℝ)))^j:=by
      rw[← mul_pow]
      congr 1
      have h21:(2:ℝ)^(-(9/8:ℝ))*(2:ℝ)^(1:ℝ)=(2:ℝ)^(-(1/8:ℝ)):=by rw[← Real.rpow_add (by norm_num)];congr 1;norm_num
      simpa [Real.rpow_one] using h21
     calc
      (2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j *
        (2*(2:ℝ)^((j:ℤ)+1-2*k))
       = 2*((2:ℝ)^(2*k)*(2:ℝ)^((j:ℤ)+1-2*k)) *
        ((2:ℝ)^(-(9/8:ℝ)))^j:=by ring
      _=2*(2*(2:ℝ)^j)*((2:ℝ)^(-(9/8:ℝ)))^j:=by rw[h1]
      _=4*(((2:ℝ)^(-(9/8:ℝ)))^j*(2:ℝ)^j):=by ring
      _=4*((2:ℝ)^(-(1/8:ℝ)))^j:=by rw[h2]
 have h7:(2:ℝ)^(-(1/8:ℝ))≤12/13:=by
  have hk:((2:ℝ)^(-(1/8:ℝ)))^(8:ℕ)≤(12/13:ℝ)^(8:ℕ):=by
   rw[← rRN,← rRM (by norm_num)];norm_num
  have h1:(((2:ℝ)^(-(1/8:ℝ)))^(8:ℕ))^((8:ℝ)⁻¹) ≤ ((12/13:ℝ)^(8:ℕ))^((8:ℝ)⁻¹):=
   rLP (by positivity) hk (by positivity)
  rw[← rRN,← rRM (by positivity),← rRN,← rRM (by positivity)] at h1;norm_num at h1;exact h1
 have h5:∑' j:ℕ,eR (4*((2:ℝ)^(-(1/8:ℝ)))^j) ≤ eR 52:=by
  have hle:∀ j:ℕ,eR (4*((2:ℝ)^(-(1/8:ℝ)))^j) ≤ eR 4*(eR (12/13))^j:=λ j=>by
   rw[← eRpw (by positivity),← eRm (by norm_num)];exact eRl (mL (pLP (by positivity) h7 j) (by norm_num))
  calc
   ∑' j:ℕ,eR (4*((2:ℝ)^(-(1/8:ℝ)))^j)
    ≤ ∑' j:ℕ,eR 4*(eR (12/13))^j:=ENNReal.tsum_le_tsum hle
   _=eR 4*∑' j:ℕ,(eR (12/13))^j:=ENNReal.tsum_mul_left
   _=eR 4*(1-eR (12/13))⁻¹:=by rw[ENNReal.tsum_geometric]
   _=eR 52:=by
     rw[← eR1,← ENNReal.ofReal_sub 1 (by positivity),
      show (1:ℝ)-12/13=(13:ℝ)⁻¹ by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by positivity),inv_inv,
      ← eRm (by norm_num)]
     norm_num
 calc
  ∫⁻ s:ℝ,eR (qM k (t-s))*f s
   ≤ ∫⁻ s:ℝ,(eR ((2:ℝ)^(2*k)) *
     (Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s +
     ∑' j:ℕ,eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
      (Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k))
       (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s):=lM hpt
  _=(∫⁻ s:ℝ,eR ((2:ℝ)^(2*k)) *
     (Ioo (t-(2:ℝ)^(1-2*k)) (t+(2:ℝ)^(1-2*k))).indicator f s) +
    ∑' j:ℕ,∫⁻ s:ℝ,eR ((2:ℝ)^(2*k)*((2:ℝ)^(-(9/8:ℝ)))^j) *
     (Ioo (t-(2:ℝ)^((j:ℤ)+1-2*k))
      (t+(2:ℝ)^((j:ℤ)+1-2*k))).indicator f s:=by
    rw[lintegral_add_left hd,lintegral_tsum (λ j=>(hc j).aemeasurable)]
  _≤eR 4*qh f t +
    ∑' j:ℕ,eR (4*((2:ℝ)^(-(1/8:ℝ)))^j)*qh f t:=
    add_le_add ha (ENNReal.tsum_le_tsum h9)
  _=(eR 4+∑' j:ℕ,eR (4*((2:ℝ)^(-(1/8:ℝ)))^j)) *
     qh f t:=by rw[ENNReal.tsum_mul_right,add_mul]
  _≤(eR 4+eR 52)*qh f t:=
    mul_le_mul' (add_le_add le_rfl h5) le_rfl
  _≤eR 60*qh f t:=by
    rw[← eRa (by norm_num) (by norm_num)]
    exact mul_le_mul' (eRl (by norm_num)) le_rfl
end
end OMA.HLMaximal1D

namespace OMA.KV_LTS_H2
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open OMA.EndpointStrichartz OMA.HLMaximal1D
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
private abbrev R3:=EuclideanSpace ℝ (Fin 3)
private abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
private def e3 (j:Fin 3):R3:=EuclideanSpace.single j (1:ℝ)
private def φBump (ξ:R3):ℝ:=Real.smoothTransition ((4-‖ξ‖^2)/3)
private def ψBump (ξ:R3):ℝ:=φBump ξ - φBump ((2:ℝ) • ξ)
private lemma φBump_nonneg (ξ:R3):0≤φBump ξ:=Real.smoothTransition.nonneg _
private lemma φBump_le_one (ξ:R3):φBump ξ≤1:=Real.smoothTransition.le_one _
private lemma φBump_eq_one {ξ:R3} (h:‖ξ‖≤1):φBump ξ=1:=by
 apply Real.smoothTransition.one_of_one_le
 have:‖ξ‖^2≤1:=by nlinarith [nN ξ]
 linarith
private lemma φBump_eq_zero {ξ:R3} (h:2≤‖ξ‖):φBump ξ=0:=by
 apply Real.smoothTransition.zero_of_nonpos
 have:4≤‖ξ‖^2:=by nlinarith [nN ξ]
 linarith
private lemma φBump_anti {ξ η:R3} (h:‖ξ‖≤‖η‖):φBump η≤φBump ξ:=by
 apply Real.smoothTransition.monotone
 have:‖ξ‖^2≤‖η‖^2:=by nlinarith [nN ξ,nN η]
 linarith
private lemma ψBump_nonneg (ξ:R3):0≤ψBump ξ:=by
 dsimp only [ψBump]
 have hle:‖ξ‖≤‖(2:ℝ) • ξ‖:=by
  rw[norm_smul,rN (by norm_num:(0:ℝ)≤2)];linarith [nN ξ]
 linarith [φBump_anti hle]
private lemma ψBump_le_one (ξ:R3):ψBump ξ≤1:=by dsimp only [ψBump];linarith [φBump_le_one ξ,φBump_nonneg ((2:ℝ) • ξ)]
private lemma ψBump_eq_zero_of_le {ξ:R3} (h:‖ξ‖≤1/2):ψBump ξ=0:=by
 dsimp only [ψBump];have h1:‖ξ‖≤1:=by linarith
 have h2:‖(2:ℝ) • ξ‖≤1:=by rw[norm_smul,rN (by norm_num:(0:ℝ)≤2)];linarith
 rw[φBump_eq_one h1,φBump_eq_one h2,sub_self]
private lemma ψBump_eq_zero_of_ge {ξ:R3} (h:2≤‖ξ‖):ψBump ξ=0:=by
 dsimp only [ψBump];have h2:2≤‖(2:ℝ) • ξ‖:=by rw[norm_smul,rN (by norm_num:(0:ℝ)≤2)];linarith
 rw[φBump_eq_zero h,φBump_eq_zero h2,sub_self]
private lemma ψBump_eq_diff (k:ℤ) (ξ:R3):
  ψBump (((2:ℝ)^k)⁻¹ • ξ) =
   φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):=by
 dsimp only [ψBump];congr 2;rw[smul_smul,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,inv_div,div_eq_mul_inv]
private lemma wtφBump:ContDiff ℝ ∞ φBump:=by
 unfold φBump
 have hsq:ContDiff ℝ ∞ (λ ξ:R3=>‖ξ‖^2):=by
  have:(λ ξ:R3=>‖ξ‖^2)=λ ξ=>⟪ξ,ξ⟫_ℝ:=by ext ξ;exact (real_inner_self_eq_norm_sq ξ).symm
  rw[this];exact contDiff_id.inner ℝ contDiff_id
 exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const 3)
private lemma wtψBump:ContDiff ℝ ∞ ψBump:=
 wtφBump.sub (wtφBump.comp ((contDiff_const (c:=(2:ℝ))).smul contDiff_id))
private lemma vzψBump_sq_le (S:Finset ℤ) (ξ:R3):
  ∑ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2≤2:=by
 by_cases hξ0:ξ=0
 ·subst hξ0
  have h0:∀ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • (0:R3)))^2=0:=λ k _=>by
   rw[smul_zero,ψBump_eq_zero_of_le (by simp),zero_pow (by norm_num)]
  rw[fSZ h0];norm_num
 ·have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ0
  set m:ℤ:=Int.floor (Real.logb 2 ‖ξ‖)
  have hm1:(2:ℝ)^m≤‖ξ‖:=by
   have h4:(m:ℝ)≤Real.logb 2 ‖ξ‖:=Int.floor_le _
   calc
    (2:ℝ)^m=(2:ℝ)^(m:ℝ):=(Real.rpow_intCast 2 m).symm
    _≤(2:ℝ)^(Real.logb 2 ‖ξ‖):=Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
    _=‖ξ‖:=Real.rpow_logb (by norm_num) (by norm_num) hξpos
  have hm2:‖ξ‖<(2:ℝ)^(m+1):=by
   have h4:Real.logb 2 ‖ξ‖<(m:ℝ)+1:=Int.lt_floor_add_one _
   calc
    ‖ξ‖=(2:ℝ)^(Real.logb 2 ‖ξ‖):=(Real.rpow_logb (by norm_num) (by norm_num) hξpos).symm
    _<(2:ℝ)^((m:ℝ)+1):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h4
    _=(2:ℝ)^(m+1):=by rw[show ((m:ℝ)+1)=((m+1:ℤ):ℝ) by push_cast;rfl,Real.rpow_intCast]
  have h2:∀ k:ℤ,k≠m→k≠m+1→ψBump (((2:ℝ)^k)⁻¹ • ξ)=0:=by
   intro k hk1 hk2;have h2k:(0:ℝ)<(2:ℝ)^k:=by positivity
   rcases lt_or_gt_of_ne hk1 with hlt | hgt
   ·have hle:k+1 ≤ m:=by omega
    have h8:2≤‖((2:ℝ)^k)⁻¹ • ξ‖:=by
     rw[norm_smul,rN (inv_nonneg.mpr h2k.le),inv_mul_eq_div,le_div_iff₀ h2k];have h3:(2:ℝ)^(k+1)≤(2:ℝ)^m:=zpow_le_zpow_right₀ (by norm_num) hle;rw[zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one] at h3;linarith
    exact ψBump_eq_zero_of_ge h8
   ·have hge:m+2≤k:=by omega
    have h7:‖((2:ℝ)^k)⁻¹ • ξ‖≤1/2:=by
     rw[norm_smul,rN (inv_nonneg.mpr h2k.le),inv_mul_eq_div,div_le_iff₀ h2k];have h3:(2:ℝ)^(m+2)≤(2:ℝ)^k:=zpow_le_zpow_right₀ (by norm_num) hge;rw[show (m+2:ℤ)=(m+1)+1 by ring,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one] at h3
     linarith
    exact ψBump_eq_zero_of_le h7
  have h5:∑ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2 ≤
    ∑ k∈({m,m+1}:Finset ℤ),(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2:=by
   have h1:∑ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2 =
     ∑ k∈S ∩ ({m,m+1}:Finset ℤ),(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2:=by
    symm;refine Finset.sum_subset Finset.inter_subset_left λ k hk hnot=>?_;have hnm:k∉({m,m+1}:Finset ℤ):=λ hm'=>hnot (Finset.mem_inter.mpr ⟨hk,hm'⟩);simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hnm;rw[h2 k hnm.1 hnm.2,zero_pow (by norm_num)]
   rw[h1];exact fSLS Finset.inter_subset_right λ _ _ _=>sN _
  have h6:∀ k:ℤ,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2≤1:=λ k=>by
   have h0:=ψBump_nonneg (((2:ℝ)^k)⁻¹ • ξ);have h1:=ψBump_le_one (((2:ℝ)^k)⁻¹ • ξ);nlinarith
  calc
   ∑ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2
    ≤ ∑ k∈({m,m+1}:Finset ℤ),(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2:=h5
   _≤∑ _k∈({m,m+1}:Finset ℤ),(1:ℝ):=fSL λ k _=>h6 k
   _≤2:=by
     rw[Finset.sum_const,nsmul_eq_mul,mul_one]
     have:({m,m+1}:Finset ℤ).card≤2:=Finset.card_le_two
     exact_mod_cast this
private def wc (k:ℤ) (ξ:R3):ℂ:=(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)
private lemma qO (k:ℤ):Continuous (wc k):=
 cOR.comp (wtψBump.continuous.comp (continuous_const_smul _))
private lemma zM (k:ℤ):ContDiff ℝ ∞ (wc k):=
 Complex.ofRealCLM.contDiff.comp (wtψBump.comp ((contDiff_const (c:=((2:ℝ)^k)⁻¹)).smul contDiff_id))
private lemma zi (k:ℤ) (ξ:R3):‖wc k ξ‖≤1:=by
 dsimp only [wc];rw[cNR,rN (ψBump_nonneg _)];exact ψBump_le_one _
private lemma qN (k:ℤ):HCS (wc k):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*(2:ℝ)^k)) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push_neg at hgt
 have h2:(0:ℝ)<(2:ℝ)^k:=by positivity
 have hge:2≤‖((2:ℝ)^k)⁻¹ • ξ‖:=by
  rw[norm_smul,rN (inv_nonneg.mpr h2.le),inv_mul_eq_div,le_div_iff₀ h2];linarith
 exact hξ (by dsimp only [wc];rw[ψBump_eq_zero_of_ge hge,cO0])
private def vy:SW R3 ℂ:=
 (qN 0).toSchwartzMap (zM 0)
private def vq:SW R3 ℂ:=fourierInv vy
private def vx (k:ℤ) (x:R3):ℂ:=
 (((2:ℝ)^k)^3:ℝ)*(vq:R3→ℂ) (((2:ℝ)^k) • x)
private lemma zV (k:ℤ) (x:R3):vx k x=𝓕⁻ (wc k) x:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 have h0:(vq:R3→ℂ) (M • x)=𝓕⁻ (wc 0) (M • x):=by
  dsimp only [vq];rw[congrFun (SchwartzMap.fourierInv_coe vy) (M • x)];rfl
 rw[vx,h0,fIv,fIv];have h4:=Measure.integral_comp_smul vl (λ η:R3=>fC ⟪η,M • x⟫_ℝ • wc 0 η) M⁻¹;have h3:|((M⁻¹)^Module.finrank ℝ R3)⁻¹|=M^3:=by rw[finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3)]
 have h2:(∫ η:R3,fC ⟪η,M • x⟫_ℝ • wc 0 η) = (M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • wc k ξ:=by
  have h1:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ (by positivity)
  calc
   ∫ η:R3,fC ⟪η,M • x⟫_ℝ • wc 0 η
    = (M^3)⁻¹ • (M^3 • ∫ η:R3,fC ⟪η,M • x⟫_ℝ • wc 0 η):=by rw[smul_smul,h1,one_smul]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪M⁻¹ • ξ,M • x⟫_ℝ • wc 0 (M⁻¹ • ξ):=by rw[← h3,← h4]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • wc k ξ:=by
     congr 1;refine iCA (oF λ ξ=>?_)
     have hi:⟪M⁻¹ • ξ,M • x⟫_ℝ=⟪ξ,x⟫_ℝ:=by rw[real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
     dsimp only [wc];rw[hi,zpow_zero,inv_one,one_smul]
 rw[h2,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_mul]
private lemma zY (k:ℤ):
  Integrable (vx k) vl∧∫ x:R3,‖vx k x‖=∫ z:R3,‖(vq:R3→ℂ) z‖:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 refine ⟨((vq.integrable.comp_smul hM.ne').const_mul _),?_⟩
 have h0:(λ x:R3=>‖vx k x‖)=λ x=>M^3*‖(vq:R3→ℂ) (M • x)‖:=by
  ext x;dsimp only [vx];rw[nM,cNR,rN (by positivity)]
 rw[h0,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(vq:R3→ℂ) z‖) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
private def qe (k:ℤ):L2R3 →L[ℂ] L2R3:=
 w7 (wc k) (qO k).aestronglyMeasurable (zi k)
private lemma qU (k:ℤ) (t:ℝ) (f:L2R3):
  qe k (q1 t f)=q1 t (qe k f):=
 wo _ _ _ t f
private def wa (k:ℤ) (ξ:R3):ℂ:=(φBump (((2:ℝ)^(k+1))⁻¹ • ξ):ℂ)
private lemma qV (k:ℤ):Continuous (wa k):=
 cOR.comp (wtφBump.continuous.comp (continuous_const_smul _))
private lemma vo (k:ℤ):ContDiff ℝ ∞ (wa k):=
 Complex.ofRealCLM.contDiff.comp (wtφBump.comp ((contDiff_const (c:=((2:ℝ)^(k+1))⁻¹)).smul contDiff_id))
private lemma zL (k:ℤ) (ξ:R3):‖wa k ξ‖≤1:=by dsimp only [wa];rw[cNR,rN (φBump_nonneg _)];exact φBump_le_one _
private lemma wj (k:ℤ):HCS (wa k):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*(2:ℝ)^(k+1))) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push_neg at hgt
 have h2:(0:ℝ)<(2:ℝ)^(k+1):=by positivity
 have hge:2≤‖((2:ℝ)^(k+1))⁻¹ • ξ‖:=by rw[norm_smul,rN (inv_nonneg.mpr h2.le),inv_mul_eq_div,le_div_iff₀ h2];linarith
 exact hξ (by dsimp only [wa];rw[φBump_eq_zero hge,cO0])
private lemma vr (k:ℤ) (ξ:R3):wa k ξ*wc k ξ=wc k ξ:=by
 by_cases hle:‖((2:ℝ)^k)⁻¹ • ξ‖≤2
 ·have h1:‖((2:ℝ)^(k+1))⁻¹ • ξ‖≤1:=by
   have hsc:((2:ℝ)^(k+1))⁻¹ • ξ=(1/2:ℝ) • (((2:ℝ)^k)⁻¹ • ξ):=by rw[smul_smul,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,mul_inv];congr 1;ring
   rw[hsc,norm_smul,rN (by norm_num:(0:ℝ)≤1/2)];linarith
  dsimp only [wa];rw[φBump_eq_one h1,Complex.ofReal_one,one_mul]
 ·push_neg at hle
  dsimp only [wc];rw[ψBump_eq_zero_of_ge hle.le,cO0,mul_zero]
private def wS (k:ℤ):L2R3 →L[ℂ] L2R3:=
 w7 (wa k) (qV k).aestronglyMeasurable (zL k)
private lemma qP (k:ℤ) (t:ℝ) (f:L2R3):
  wS k (q1 t f)=q1 t (wS k f):=
 wo _ _ _ t f
private lemma qH (k:ℤ) (w:L2R3):
  wS k (qe k w)=qe k w:=by
 dsimp only [wS,qe];rw[qL,qL,LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wg (wa k) _ _ _,wg (wc k) _ _ _] with ξ h1 h2;rw[h1,h2,← mul_assoc,vr]
private def vv:SW R3 ℂ:=
 (wj (-1)).toSchwartzMap (vo (-1))
private def z6:SW R3 ℂ:=fourierInv vv
private def qI (k:ℤ) (z:R3):ℂ:=
 (((2:ℝ)^(k+1))^3:ℝ)*(z6:R3→ℂ) (((2:ℝ)^(k+1)) • z)
private lemma zq (k:ℤ) (z:R3):
  qI k z=𝓕⁻ (wa k) z:=by
 set M:ℝ:=(2:ℝ)^(k+1);have hM:0<M:=by positivity
 have h0:(z6:R3→ℂ) (M • z)=𝓕⁻ (wa (-1)) (M • z):=by
  dsimp only [z6];rw[congrFun (SchwartzMap.fourierInv_coe vv) (M • z)];rfl
 rw[qI,h0,fIv,fIv];have h4:=Measure.integral_comp_smul vl (λ η:R3=>fC ⟪η,M • z⟫_ℝ • wa (-1) η) M⁻¹;have h3:|((M⁻¹)^Module.finrank ℝ R3)⁻¹|=M^3:=by rw[finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3)]
 have h2:(∫ η:R3,fC ⟪η,M • z⟫_ℝ • wa (-1) η) = (M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,z⟫_ℝ • wa k ξ:=by
  have h1:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ (by positivity)
  calc
   ∫ η:R3,fC ⟪η,M • z⟫_ℝ • wa (-1) η
    = (M^3)⁻¹ • (M^3 • ∫ η:R3,fC ⟪η,M • z⟫_ℝ • wa (-1) η):=by rw[smul_smul,h1,one_smul]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪M⁻¹ • ξ,M • z⟫_ℝ • wa (-1) (M⁻¹ • ξ):=by rw[← h3,← h4]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,z⟫_ℝ • wa k ξ:=by
     congr 1;refine iCA (oF λ ξ=>?_)
     have hi:⟪M⁻¹ • ξ,M • z⟫_ℝ=⟪ξ,z⟫_ℝ:=by rw[real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
     dsimp only [wa];rw[hi]
     have h00:(-1:ℤ)+1=0:=by omega
     rw[h00,zpow_zero,inv_one,one_smul]
 rw[h2,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_mul]
private def qn (k:ℤ) (x:R3) (ξ:R3):ℂ:=
 fC (-⟪x,ξ⟫_ℝ) • wa k ξ
private lemma wN (k:ℤ):MemLp (wa k) 2 vl:=
 (qV k).memLp_of_hasCompactSupport (wj k)
private lemma qp (k:ℤ) (x:R3):MemLp (qn k x) 2 vl:=by
 refine (wN k).mono ((cfC.comp (cC.inner cId).neg).aestronglyMeasurable.smul (qV k).aestronglyMeasurable) (oF λ ξ=>?_);dsimp only [qn];rw[cSmd,nM,qa,one_mul]
private def qs (k:ℤ) (x:R3):L2R3:=
 (FT).symm ((qp k x).toLp (qn k x))
private lemma qw (k:ℤ):Continuous (qs k):=by
 rw[continuous_iff_continuousAt];intro x₀;rw[Metric.continuousAt_iff'];intro ε hε
 have h9:Integrable (λ ξ:R3=>4*‖wa k ξ‖^2) vl:=
  (wN k).norm.integrable_sq.const_mul 4
 have h8:Tendsto (λ x:R3=>∫ ξ:R3,‖qn k x ξ - qn k x₀ ξ‖^2) (𝓝 x₀) (𝓝 0):=by
  rw[show (0:ℝ)=∫ _ξ:R3,(0:ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (λ ξ=>4*‖wa k ξ‖^2) (oF λ x=>by
    have hc:Continuous (λ ξ=>qn k x ξ - qn k x₀ ξ):=
     ((cfC.comp (cC.inner cId).neg).smul (qV k)).sub
      ((cfC.comp (cC.inner cId).neg).smul (qV k))
    exact (hc.norm.pow 2).aestronglyMeasurable)
   (oF λ x=>oF λ ξ=>by
    rw[rN (sN _)]
    have h7:‖qn k x ξ - qn k x₀ ξ‖≤2*‖wa k ξ‖:=by
     calc
      ‖qn k x ξ - qn k x₀ ξ‖
       ≤ ‖qn k x ξ‖+‖qn k x₀ ξ‖:=nS _ _
      _=‖wa k ξ‖+‖wa k ξ‖:=by simp only[qn,cSmd,nM,qa,one_mul]
      _=2*‖wa k ξ‖:=by ring
    calc
     ‖qn k x ξ - qn k x₀ ξ‖^2≤(2*‖wa k ξ‖)^2:=
       pLP (nN _) h7 2
     _=4*‖wa k ξ‖^2:=by ring)
   h9
   (oF λ ξ=>by
    have h6:Continuous (λ x:R3=>‖qn k x ξ - qn k x₀ ξ‖^2):=
     (((cfC.comp (cId.inner cC).neg).smul cC).sub
      cC).norm.pow 2
    have h0:‖qn k x₀ ξ - qn k x₀ ξ‖^2=0:=by simp
    rw[← h0];exact h6.continuousAt.tendsto)
 have hlt:=(tendsto_order.mp h8).2 (ε^2) (sq_pos_of_pos hε);refine hlt.mono λ x hx=>?_;rw[dist_eq_norm]
 have h4:‖qs k x-qs k x₀‖^2=∫ ξ:R3,‖qn k x ξ - qn k x₀ ξ‖^2:=by
  have h5:qs k x-qs k x₀ = (FT).symm ((qp k x).toLp (qn k x)-(qp k x₀).toLp (qn k x₀)):=by
   rw[map_sub];rfl
  rw[h5,LinearIsometryEquiv.norm_map]
  have hae:(((qp k x).toLp (qn k x)-(qp k x₀).toLp (qn k x₀):L2R3):R3→ℂ) =ᵐ[vl] λ ξ=>qn k x ξ - qn k x₀ ξ:=by
   filter_upwards [Lp.coeFn_sub ((qp k x).toLp _) ((qp k x₀).toLp _),(qp k x).coeFn_toLp,(qp k x₀).coeFn_toLp] with ξ h1 h2 h3;rw[h1,Pi.sub_apply,h2,h3]
  have hL2:∀ g:L2R3,‖g‖^2=∫ ξ:R3,‖(g:R3→ℂ) ξ‖^2:=λ g=>by
   have h2:eLpNorm (g:R3→ℂ) 2 vl=(∫⁻ ξ:R3,eR (‖(g:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
    rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
   rw[← eFi (lpM g).norm.integrable_sq
    (oF λ _=>sN _),toR (iN λ _=>sN _)]
  rw[hL2];exact iCA (hae.mono λ ξ hξ=>by dsimp only;rw[hξ])
 nlinarith [nN (qs k x-qs k x₀)]
private lemma zH (k:ℤ) (x:R3):
  ((qs k x:L2R3):R3→ℂ) =ᵐ[vl] λ y:R3=>qI k (y-x):=by
 have h1:Integrable (qn k x) vl:=by
  have hcs:HCS (qn k x):=
   (wj k).mono λ ξ hξ h0=>hξ (by dsimp only [qn];rw[h0,smul_zero])
  exact ((cfC.comp (cC.inner cId).neg).smul (qV k)).integrable_of_hasCompactSupport hcs
 have hF:=qk h1 (qp k x);filter_upwards [hF] with y hy;rw[qs,hy,fIv,zq,fIv];refine iCA (oF λ ξ=>?_);dsimp only [qn];rw[Circle.smul_def,Circle.smul_def,cSmd,sEM,sEM,← mul_assoc];congr 1;rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm x ξ];push_cast;ring
private lemma qB (k:ℤ) (f:L2R3):
  ((wS k f:L2R3):R3→ℂ) =ᵐ[vl] λ x=>⟪qs k x,f⟫_ℂ:=by
 set Ff:L2R3:=FT f
 have h2:Integrable (λ ξ:R3=>wa k ξ*(Ff:R3→ℂ) ξ) vl:=by
  have h1:=L2.integrable_inner (𝕜:=ℂ) ((wN k).toLp (wa k)) Ff;refine h1.norm.mono' ((qV k).aestronglyMeasurable.mul (lpM Ff).aestronglyMeasurable) ?_;filter_upwards [(wN k).coeFn_toLp] with ξ hξ;rw[hξ,RCLike.inner_apply',nM,nM,RCLike.norm_conj,mul_comm]
 have h0:MemLp (λ ξ:R3=>wa k ξ*(Ff:R3→ℂ) ξ) 2 vl:=
  qJ (wa k) (qV k).aestronglyMeasurable (zL k) Ff
 have h6:wS k f=(FT).symm (h0.toLp (λ ξ=>wa k ξ*(Ff:R3→ℂ) ξ)):=rfl;rw[h6];refine (qk h2 h0).mono λ x hx=>?_;dsimp only;rw[hx,fIv]
 have h5:⟪qs k x,f⟫_ℂ=⟪(qp k x).toLp (qn k x),Ff⟫_ℂ:=by
  dsimp only [qs,Ff];rw[← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
 rw[h5,L2.inner_def];refine iCA ?_;filter_upwards [(qp k x).coeFn_toLp] with ξ hξ;rw[hξ,RCLike.inner_apply',qn];have h3:sR (wa k ξ)=wa k ξ:=cCjR _
 have h4:sR (fC (-⟪x,ξ⟫_ℝ):ℂ)=(fC ⟪ξ,x⟫_ℝ:ℂ):=by
  rw[fCa,fCa,← Complex.exp_conj];congr 1;push_cast;simp only[map_mul,map_neg,cCjR,Complex.conj_I,map_ofNat,real_inner_comm x ξ];ring
 simp only[cSmd,map_mul,h4,h3];ring
private lemma wr (f:SW R3 ℂ):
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
private lemma zz (k:ℤ):
  (∫⁻ z:R3,eR (‖qI k z‖^(6/5:ℝ)))^(5/6:ℝ) =
   eR (((2:ℝ)^(k+1))^(1/2:ℝ) *(∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ)):=by
 set M:ℝ:=(2:ℝ)^(k+1);have hM:0<M:=by positivity
 have h1:Integrable (λ z:R3=>‖(z6:R3→ℂ) z‖^(6/5:ℝ)) vl:=
  wr z6
 have h0:(λ z:R3=>‖qI k z‖^(6/5:ℝ)) = λ z=>(M^3)^(6/5:ℝ)*‖(z6:R3→ℂ) (M • z)‖^(6/5:ℝ):=by
  ext z;dsimp only [qI];rw[nM,cNR,rN (by positivity),Real.mul_rpow (by positivity) (nN _)]
 have h3:Integrable (λ z:R3=>‖qI k z‖^(6/5:ℝ)) vl:=by rw[h0];exact (h1.comp_smul hM.ne').const_mul _
 rw[← eFi h3
  (oF λ _=>rNN (nN _) _),
  eRp (iN λ _=>rNN (nN _) _) (by norm_num)]
 congr 1;rw[h0,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(z6:R3→ℂ) z‖^(6/5:ℝ)) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,← mul_assoc]
 have h2:(M^3)^(6/5:ℝ)*(M^3)⁻¹=M^(3/5:ℝ):=by
  rw[← rRN M 3,← rRM hM.le,← Real.rpow_neg hM.le,← Real.rpow_add hM];congr 1;norm_num
 rw[h2,Real.mul_rpow (by positivity) (iN λ _=>rNN (nN _) _),← rRM hM.le];congr 2;norm_num
private lemma zd (k:ℤ) (w:L2R3) (hw:wS k w=w):
  let v:R3→ℂ:=λ x=>⟪qs k x,w⟫_ℂ
  (∫⁻ x:R3,eR (‖v x‖^8))^(1/4:ℝ) ≤
   eR (2*((∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ)+1)^(1/2:ℝ) *((2:ℝ)^k)^(1/4:ℝ)) *
   (∫⁻ x:R3,eR (‖v x‖^6))^(1/3:ℝ):=by
 intro v;set C0:ℝ:=(∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ)+1
 have h5:0<C0:=by
  have:0≤(∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ):=
   rNN (iN λ _=>rNN (nN _) _) _
  linarith
 have h7:((w:L2R3):R3→ℂ) =ᵐ[vl] v:=by rw[← hw];exact qB k w
 have h0:Continuous v:=(qw k).inner cC
 have hd:∀ x:R3,eR ‖v x‖ ≤ eR (((2:ℝ)^(k+1))^(1/2:ℝ)*C0) *(∫⁻ y:R3,eR (‖v y‖^6))^(1/6:ℝ):=by
  intro x
  have ha:v x=∫ y:R3,sR (qI k (y-x))*v y:=by
   dsimp only [v];rw[L2.inner_def];refine iCA ?_;filter_upwards [zH k x,h7] with y h1 h2;rw[RCLike.inner_apply',h1,h2]
  have hc:‖v x‖≤∫ y:R3,‖qI k (y-x)‖*‖v y‖:=by
   rw[ha]
   calc
    ‖∫ y:R3,sR (qI k (y-x))*v y‖
     ≤ ∫ y:R3,‖sR (qI k (y-x))*v y‖:=
      nIL _
    _=∫ y:R3,‖qI k (y-x)‖*‖v y‖:=by
      refine iCA (oF λ y=>?_)
      dsimp only;rw[nM,nCj]
  have h3:Integrable (λ y:R3=>‖qI k (y-x)‖*‖v y‖) vl:=by
   have hK2:Integrable (λ y:R3=>‖qI k (y-x)‖^2) vl:=by
    have h1:=(lpM (qs k x)).norm.integrable_sq;exact h1.congr ((zH k x).mono λ y hy=>by dsimp only;rw[hy])
   have hv2:Integrable (λ y:R3=>‖v y‖^2) vl:=
    (lpM w).norm.integrable_sq.congr (h7.mono λ y hy=>by dsimp only;rw[hy])
   exact (hK2.add hv2).mono' (((cC.mul (z6.continuous.comp (continuous_const_smul _))).comp (cId.sub cC)).norm.aestronglyMeasurable.mul h0.norm.aestronglyMeasurable) (oF λ y=>by
     rw[Pi.add_apply,rN (mN (nN _) (nN _))];nlinarith [sN (‖qI k (y-x)‖-‖v y‖),sN ‖qI k (y-x)‖,sN ‖v y‖])
  have hb:AEMeasurable (λ y:R3=>eR ‖qI k (y-x)‖) vl:=
   (eOR.comp (((cC.mul
    (z6.continuous.comp (continuous_const_smul _))).comp
    (cId.sub cC)).norm)).measurable.aemeasurable
  have h9:AEMeasurable (λ y:R3=>eR ‖v y‖) vl:=
   (eOR.comp h0.norm).measurable.aemeasurable
  have he:(6/5:ℝ).HolderConjugate 6:=by constructor <;> norm_num
  calc
   eR ‖v x‖
    ≤ eR (∫ y:R3,‖qI k (y-x)‖*‖v y‖):=
     eRl hc
   _=∫⁻ y:R3,eR (‖qI k (y-x)‖*‖v y‖):=
     eFi h3
      (oF λ y=>mN (nN _) (nN _))
   _=∫⁻ y:R3,eR ‖qI k (y-x)‖*eR ‖v y‖:=
     lC λ y=>eRm (nN _)
   _≤(∫⁻ y:R3,eR ‖qI k (y-x)‖^(6/5:ℝ))^(1/(6/5:ℝ)) *
     (∫⁻ y:R3,eR ‖v y‖^(6:ℝ))^(1/(6:ℝ)):=
     ENNReal.lintegral_mul_le_Lp_mul_Lq vl he hb h9
   _=(∫⁻ z:R3,eR (‖qI k z‖^(6/5:ℝ)))^(5/6:ℝ) *
     (∫⁻ y:R3,eR (‖v y‖^6))^(1/6:ℝ):=by
     congr 1
     ·rw[show (1:ℝ)/(6/5:ℝ)=5/6 by norm_num]
      congr 1
      have h1:=lintegral_sub_right_eq_self (μ:=(vl:Measure R3))
       (λ z:R3=>eR (‖qI k z‖^(6/5:ℝ))) x
      rw[← h1]
      exact lC λ y=>eRp (nN _) (by norm_num)
     ·congr 1
      refine lC λ y=>?_
      rw[eRp (nN _) (by norm_num),
       show (6:ℝ)=(6:ℕ) by norm_num,rRN]
   _≤eR (((2:ℝ)^(k+1))^(1/2:ℝ)*C0) *
     (∫⁻ y:R3,eR (‖v y‖^6))^(1/6:ℝ):=by
     rw[zz]
     refine mul_le_mul' (eRl ?_) le_rfl
     exact mL (by linarith) (by positivity)
 set I6:ℝ≥0∞:=∫⁻ y:R3,eR (‖v y‖^6)
 by_cases hI6:I6=⊤
 ·rw[hI6,ENNReal.top_rpow_of_pos (by norm_num),ENNReal.mul_top (eRpos.mpr (by positivity)).ne']
  exact le_top
 set B:ℝ:=((2:ℝ)^(k+1))^(1/2:ℝ)*C0;have h8:0≤B:=by positivity
 have hL8:∫⁻ x:R3,eR (‖v x‖^8) ≤ eR (B^2)*I6^(4/3:ℝ):=by
  calc
   ∫⁻ x:R3,eR (‖v x‖^8)
    = ∫⁻ x:R3,eR (‖v x‖^2)*eR (‖v x‖^6):=by
     refine lC λ x=>?_
     rw[← eRm (sN _),← pow_add]
   _≤∫⁻ x:R3,(eR (B^2)*I6^(1/3:ℝ))*eR (‖v x‖^6):=by
     refine lM λ x=>mul_le_mul' ?_ le_rfl
     have hsq:eR (‖v x‖^2)≤(eR B*I6^(1/6:ℝ))^(2:ℝ):=by
      rw[eRpw (nN _),← eRnc,
       show ((2:ℕ):ℝ)=(2:ℝ) by norm_num]
      exact ENNReal.rpow_le_rpow (hd x) (by norm_num)
     refine hsq.trans_eq ?_
     rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      eRp h8 (by norm_num),rP2,
      ← eRM']
     congr 2;norm_num
   _=(eR (B^2)*I6^(1/3:ℝ))*I6:=
     lCM _ _ (ENNReal.mul_ne_top eNt
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI6))
   _=eR (B^2)*I6^(4/3:ℝ):=by
     rw[mul_assoc]
     congr 1
     conv_lhs=>rhs;rw[show I6=I6^(1:ℝ) from (eR1' I6).symm]
     rw[← ENNReal.rpow_add_of_nonneg (1/3:ℝ) (1:ℝ) (by norm_num) (by norm_num)]
     congr 1;norm_num
 have h6:B^(1/2:ℝ)≤2*C0^(1/2:ℝ)*((2:ℝ)^k)^(1/4:ℝ):=by
  have hg:((2:ℝ)^(k+1))^(1/2:ℝ)=√2*((2:ℝ)^k)^(1/2:ℝ):=by
   rw[zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,Real.mul_rpow (by positivity) (by norm_num),mul_comm,Real.sqrt_eq_rpow]
  dsimp only [B];rw[hg,Real.mul_rpow (by positivity) h5.le,Real.mul_rpow (by positivity) (by positivity),← rRM (by positivity)];have h4:(1/2:ℝ)*(1/2:ℝ)=1/4:=by norm_num
  rw[h4]
  have hf:(√2)^(1/2:ℝ)≤2:=by
   have h1:√2≤2:=by rw[Real.sqrt_le_left (by norm_num)];norm_num
   calc
    (√2)^(1/2:ℝ)≤(2:ℝ)^(1/2:ℝ):=
      rLP (rSqN _) h1 (by norm_num)
    _≤(2:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _=2:=Real.rpow_one 2
  calc
   (√2)^(1/2:ℝ)*((2:ℝ)^k)^(1/4:ℝ)*C0^(1/2:ℝ)
    ≤ 2*((2:ℝ)^k)^(1/4:ℝ)*C0^(1/2:ℝ):=mR (mR hf (by positivity)) (by positivity)
   _=2*C0^(1/2:ℝ)*((2:ℝ)^k)^(1/4:ℝ):=by ring
 calc
  (∫⁻ x:R3,eR (‖v x‖^8))^(1/4:ℝ)
   ≤ (eR (B^2)*I6^(4/3:ℝ))^(1/4:ℝ):=
    ENNReal.rpow_le_rpow hL8 (by norm_num)
  _=eR (B^(1/2:ℝ))*I6^(1/3:ℝ):=by
    rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
     eRp (sN _) (by norm_num),
     ← rRN B 2,← rRM h8,
     ← eRM']
    congr 2 <;> norm_num
  _≤eR (2*C0^(1/2:ℝ)*((2:ℝ)^k)^(1/4:ℝ))*I6^(1/3:ℝ):=
    mul_le_mul' (eRl h6) le_rfl
private def q0 (j:Fin 3) (ξ:R3):ℂ:=
 if ‖ξ‖=0 then 0
 else (((-(ξ j)/(2*π*‖ξ‖^2))*ψBump ξ:ℝ):ℂ)*cI
private lemma wO (j:Fin 3):HCS (q0 j):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) 2) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push_neg at hgt
 refine hξ ?_;dsimp only [q0];split_ifs
 ·rfl
 ·rw[ψBump_eq_zero_of_ge hgt.le,mul_zero,cO0,zero_mul]
private lemma zx (j:Fin 3):ContDiff ℝ ∞ (q0 j):=by
 rw[contDiff_iff_contDiffAt];intro ξ₀
 by_cases hsmall:‖ξ₀‖<1/2
 ·have hev:q0 j =ᶠ[𝓝 ξ₀] λ _=>(0:ℂ):=by
   have h0:IsOpen {ξ:R3 | ‖ξ‖<1/2}:=isOpen_lt cN cC;refine Filter.eventually_of_mem (h0.mem_nhds hsmall) λ ξ hξ=>?_;dsimp only [q0];split_ifs
   ·rfl
   ·rw[ψBump_eq_zero_of_le (le_of_lt hξ),mul_zero,cO0,zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq hev
 ·push_neg at hsmall
  set g:R3→ℂ:=λ ξ=>(((-(ξ j)/(2*π*‖ξ‖^2))*ψBump ξ:ℝ):ℂ)*cI
  have hev:q0 j =ᶠ[𝓝 ξ₀] g:=by
   have h0:IsOpen {ξ:R3 | (0:ℝ)<‖ξ‖}:=isOpen_lt cC cN;refine Filter.eventually_of_mem (h0.mem_nhds (lt_of_lt_of_le (by norm_num) hsmall)) λ ξ hξ=>?_;dsimp only [q0,g];rw[if_neg (ne_of_gt hξ)]
  have h3:ContDiffAt ℝ ∞ g ξ₀:=by
   have h4:ContDiffAt ℝ ∞ (λ ξ:R3=>-(ξ j)) ξ₀:=
    ((EuclideanSpace.proj j:R3 →L[ℝ] ℝ).contDiff.neg).contDiffAt
   have hsq:ContDiff ℝ ∞ (λ ξ:R3=>‖ξ‖^2):=by
    have:(λ ξ:R3=>‖ξ‖^2)=λ ξ=>⟪ξ,ξ⟫_ℝ:=by ext ξ;exact (real_inner_self_eq_norm_sq ξ).symm
    rw[this];exact contDiff_id.inner ℝ contDiff_id
   have h5:ContDiffAt ℝ ∞ (λ ξ:R3=>2*π*‖ξ‖^2) ξ₀:=
    (contDiff_const.mul hsq).contDiffAt
   have h1:2*π*‖ξ₀‖^2≠0:=by positivity
   have h2:ContDiffAt ℝ ∞ (λ ξ:R3=>(-(ξ j)/(2*π*‖ξ‖^2))*ψBump ξ) ξ₀:=
    (h4.div h5 h1).mul wtψBump.contDiffAt
   exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ₀ h2).mul contDiffAt_const
  exact h3.congr_of_eventuallyEq hev
private def vA (j:Fin 3):SW R3 ℂ:=
 (wO j).toSchwartzMap (zx j)
private def z5 (j:Fin 3):SW R3 ℂ:=fourierInv (vA j)
private def vp (k:ℤ) (j:Fin 3) (x:R3):ℂ:=
 (((2:ℝ)^k)^3:ℝ)*(z5 j:R3→ℂ) (((2:ℝ)^k) • x)
private lemma zT (k:ℤ) (j:Fin 3) (x:R3):
  vp k j x=𝓕⁻ (λ ξ=>q0 j (((2:ℝ)^k)⁻¹ • ξ)) x:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 have h0:(z5 j:R3→ℂ) (M • x)=𝓕⁻ (q0 j) (M • x):=by dsimp only [z5];rw[congrFun (SchwartzMap.fourierInv_coe (vA j)) (M • x)];rfl
 rw[vp,h0,fIv,fIv];have h4:=Measure.integral_comp_smul vl (λ η:R3=>fC ⟪η,M • x⟫_ℝ • q0 j η) M⁻¹;have h3:|((M⁻¹)^Module.finrank ℝ R3)⁻¹|=M^3:=by rw[finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3)]
 have h2:(∫ η:R3,fC ⟪η,M • x⟫_ℝ • q0 j η) = (M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • q0 j (M⁻¹ • ξ):=by
  have h1:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ (by positivity)
  calc
   ∫ η:R3,fC ⟪η,M • x⟫_ℝ • q0 j η
    = (M^3)⁻¹ • (M^3 • ∫ η:R3,fC ⟪η,M • x⟫_ℝ • q0 j η):=by rw[smul_smul,h1,one_smul]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪M⁻¹ • ξ,M • x⟫_ℝ • q0 j (M⁻¹ • ξ):=by rw[← h3,← h4]
   _=(M^3)⁻¹ • ∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • q0 j (M⁻¹ • ξ):=by
     congr 1;refine iCA (oF λ ξ=>?_)
     have hi:⟪M⁻¹ • ξ,M • x⟫_ℝ=⟪ξ,x⟫_ℝ:=by rw[real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ hM.ne',one_mul]
     dsimp only;rw[hi]
 rw[h2,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_mul]
private lemma zX (k:ℤ) (j:Fin 3):
  Integrable (vp k j) vl∧∫ x:R3,‖vp k j x‖=∫ z:R3,‖(z5 j:R3→ℂ) z‖:=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 refine ⟨(((z5 j).integrable.comp_smul hM.ne').const_mul _),?_⟩
 have h0:(λ x:R3=>‖vp k j x‖)=λ x=>M^3*‖(z5 j:R3→ℂ) (M • x)‖:=by
  ext x;dsimp only [vp];rw[nM,cNR,rN (by positivity)]
 rw[h0,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(z5 j:R3→ℂ) z‖) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
private lemma wA (ψ:SW R3 ℂ) (j:Fin 3) (ξ:R3):
  𝓕 (λ y:R3=>fderiv ℝ (ψ:R3→ℂ) y (e3 j)) ξ =
   ((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (ψ:R3→ℂ) ξ:=by
 let Dψ:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) ψ
 have hDψ_val:(Dψ:R3→ℂ)=λ x=>fderiv ℝ (ψ:R3→ℂ) x (e3 j):=
  funext λ x=>SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) ψ x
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
private lemma vm (k:ℤ) (ξ:R3):
  wc k ξ=(((2:ℝ)^k)⁻¹:ℂ) *∑ j:Fin 3,q0 j (((2:ℝ)^k)⁻¹ • ξ)*(((2*π*ξ j:ℝ):ℂ)*cI):=by
 set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 set η:R3:=M⁻¹ • ξ
 by_cases hη:‖η‖=0
 ·have hη0:η=0:=norm_eq_zero.mp hη
  have h6:wc k ξ=0:=by dsimp only [wc];rw[show M⁻¹ • ξ=0 from hη0,ψBump_eq_zero_of_le (by simp),cO0]
  rw[h6]
  have h3:∀ j:Fin 3,q0 j η*(((2*π*ξ j:ℝ):ℂ)*cI)=0:=λ j=>by
   dsimp only [q0];rw[if_pos hη,zero_mul]
  rw[fSZ λ j _=>h3 j,mul_zero]
 ·have hη_sq:(∑ j:Fin 3,(η j:ℂ)^2)=((‖η‖^2:ℝ):ℂ):=by
   have h1:‖η‖^2=∑ j:Fin 3,(η j)^2:=by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[rNA,sq_abs]
   rw[h1];push_cast;rfl
  have hξj:∀ j:Fin 3,(ξ j:ℂ)=(M:ℂ)*(η j:ℂ):=λ j=>by
   have:η j=M⁻¹*ξ j:=rfl
   have h4:(M:ℂ)≠0:=cNZ.mpr hM.ne'
   have:(η j:ℂ)=(M:ℂ)⁻¹*(ξ j:ℂ):=by rw[this];push_cast;rfl
   rw[this,← mul_assoc,mul_inv_cancel₀ h4,one_mul]
  have h0:((2*π*‖η‖^2:ℝ):ℂ)≠0:=by
   rw[cNZ]
   have:0<‖η‖:=lt_of_le_of_ne (nN _) (Ne.symm hη)
   positivity
  have h2:∀ j:Fin 3,q0 j η*(((2*π*ξ j:ℝ):ℂ)*cI) = (M:ℂ)*((2*π:ℂ)*(η j:ℂ)^2/((2*π*‖η‖^2:ℝ):ℂ))*(ψBump η:ℂ):=λ j=>by
   dsimp only [q0];rw[if_neg hη];have hπc:(π:ℂ)≠0:=cNZ.mpr Real.pi_ne_zero;have hηc:(‖η‖:ℂ)≠0:=cNZ.mpr hη;push_cast;rw[hξj j];field_simp [hπc,hηc];rw[show cI^2=-1 from Complex.I_sq];ring
  simp_rw [h2];rw[← Finset.sum_mul,← fMS,← Finset.sum_div,← fMS,hη_sq]
  have h7:(2*(π:ℂ))*((‖η‖^2:ℝ):ℂ)/((2*π*‖η‖^2:ℝ):ℂ)=1:=by
   have:((2*π*‖η‖^2:ℝ):ℂ)=(2*(π:ℂ))*((‖η‖^2:ℝ):ℂ):=by push_cast;ring
   rw[← this,div_self h0]
  rw[h7,mul_one,← mul_assoc]
  have h5:(((2:ℝ)^k)⁻¹:ℂ)*(M:ℂ)=1:=by
   dsimp only [M];push_cast;exact inv_mul_cancel₀ (zpow_ne_zero k (by norm_num:(2:ℂ)≠0))
  rw[h5,one_mul];rfl
private lemma zc (K:R3→ℂ) (m:R3→ℂ) (g:SW R3 ℂ)
  (hK_int:Integrable K vl) (hm_int:Integrable m vl)
  (hKm:∀ z:R3,K z=𝓕⁻ m z) (x:R3):
  ∫ y:R3,K (x-y)*(g:R3→ℂ) y=𝓕⁻ (λ ξ=>m ξ*𝓕 (g:R3→ℂ) ξ) x:=by
 rw[fIv]
 have h0:Integrable (λ p:R3 × R3 =>
   fC (⟪p.2,x-p.1⟫_ℝ) • (m p.2*(g:R3→ℂ) p.1)) (vl.prod vl):=by
  have h1:Integrable (λ p:R3 × R3=>‖(g:R3→ℂ) p.1‖*‖m p.2‖) (vl.prod vl):=
   g.integrable.norm.mul_prod hm_int.norm
  refine h1.mono' ?_ (oF λ p=>?_)
  ·exact ((cfC.comp
    ((cSnd.inner (cC.sub cFst)))).aestronglyMeasurable.smul
    ((hm_int.aestronglyMeasurable.comp_snd).mul (g.continuous.aestronglyMeasurable.comp_fst)))
  ·rw[cSmd,nM,qa,one_mul,nM,mul_comm]
 have h1:(∫ y:R3,K (x-y)*(g:R3→ℂ) y) =
   ∫ y:R3,∫ ξ:R3,fC (⟪ξ,x-y⟫_ℝ) • (m ξ*(g:R3→ℂ) y):=by
  refine iCA (oF λ y=>?_);dsimp only;rw[hKm (x-y),fIv,← integral_mul_const];refine iCA (oF λ ξ=>?_);dsimp only;simp only[cSmd];ring
 rw[h1,integral_integral_swap h0];refine iCA (oF λ ξ=>?_);dsimp only
 have h2:(fC ⟪ξ,x⟫_ℝ • (m ξ*𝓕 (g:R3→ℂ) ξ)) = (fC ⟪ξ,x⟫_ℝ:ℂ)*m ξ*∫ y:R3,fC (-⟪y,ξ⟫_ℝ) • (g:R3→ℂ) y:=by
  rw[Real.fourier_eq];simp only[cSmd];ring
 rw[h2,← iCM];refine iCA (oF λ y=>?_);dsimp only;simp only[cSmd]
 have he:(fC ⟪ξ,x-y⟫_ℝ:ℂ) = (fC ⟪ξ,x⟫_ℝ:ℂ)*(fC (-⟪y,ξ⟫_ℝ):ℂ):=by
  rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y ξ];push_cast;ring
 rw[he];ring
private lemma vb {p:ℝ} (hp:1<p) {K h:R3→ℂ}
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
 refine ⟨ha,?_⟩;rw[← eFi ha (oF λ _=>rNN (nN _) _)] at h2;exact (eRle (mN (iN λ _=>rNN (nN _) _) (rNN (iN λ _=>nN _) _))).mp h2
private lemma vc {p:ℝ} (hp:1<p) {K h:R3→ℂ}
  (hK1:Integrable K vl) (hK_cont:Continuous K)
  (hh_cont:Continuous h) (hhp:Integrable (λ z:R3=>‖h z‖^p) vl):
  Integrable (λ x:R3=>‖∫ y:R3,K (x-y)*h y‖^p) vl ∧
  ∫ x:R3,‖∫ y:R3,K (x-y)*h y‖^p≤(∫ z:R3,‖K z‖)^p*∫ y:R3,‖h y‖^p:=by
 have heq:∀ x:R3,(∫ y:R3,K (x-y)*h y)=∫ u:R3,h (x-u)*K u:=λ x=>by
  have h1:=integral_sub_left_eq_self (λ y:R3=>K (x-y)*h y) vl x;rw[← h1];refine iCA (oF λ u=>by dsimp only;rw[sub_sub_cancel,mul_comm])
 simp_rw [heq];rw[mul_comm];exact vb hp hh_cont hhp hK1
private lemma vd {K h:R3→ℂ}
  (hK1:Integrable K vl) (hK_cont:Continuous K) (hh1:Integrable h vl):
  ∫ x:R3,‖∫ y:R3,K (x-y)*h y‖≤(∫ z:R3,‖K z‖)*∫ y:R3,‖h y‖:=by
 have h1:AEMeasurable (uncurry λ x y:R3=>eR ‖K (x-y)‖*‖h y‖ₑ) (vl.prod vl):=
  ((hK_cont.comp (cFst.sub cSnd)).norm.measurable.ennreal_ofReal.aemeasurable).mul
   hh1.aestronglyMeasurable.enorm.comp_snd
 have h2:∫⁻ x:R3,eR ‖∫ y:R3,K (x-y)*h y‖ ≤ eR ((∫ z:R3,‖K z‖)*∫ y:R3,‖h y‖):=by
  calc
   ∫⁻ x:R3,eR ‖∫ y:R3,K (x-y)*h y‖
    ≤ ∫⁻ x:R3,∫⁻ y:R3,eR ‖K (x-y)‖*‖h y‖ₑ:=by
     refine lM λ x=>?_
     rw[eRN]
     refine (enorm_integral_le_lintegral_enorm _).trans (lM λ y=>?_)
     rw[enorm_mul,eRN]
   _=∫⁻ y:R3,∫⁻ x:R3,eR ‖K (x-y)‖*‖h y‖ₑ:=lSwp h1
   _=(∫⁻ z:R3,eR ‖K z‖)*∫⁻ y:R3,‖h y‖ₑ:=by
     have h3:∀ y:R3,∫⁻ x:R3,eR ‖K (x-y)‖*‖h y‖ₑ =
       (∫⁻ z:R3,eR ‖K z‖)*‖h y‖ₑ:=λ y=>by
      have hm:Msb (λ x:R3=>eR ‖K (x-y)‖):=
       (hK_cont.comp (cId.sub cC)).norm.measurable.ennreal_ofReal
      rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (λ z=>eR ‖K z‖) y]
     simp_rw [h3]
     have h5:(∫⁻ z:R3,eR ‖K z‖)≠⊤:=by
      rw[← eFi hK1.norm (oF λ _=>nN _)]
      exact eNt
     exact lCM _ _ h5
   _=eR ((∫ z:R3,‖K z‖)*∫ y:R3,‖h y‖):=by
     rw[← eFi hK1.norm (oF λ _=>nN _),
      ← ofReal_integral_norm_eq_lintegral_enorm hh1,
      ← eRm (iN λ _=>nN _)]
 have h0:ASM (λ x:R3=>∫ y:R3,K (x-y)*h y) vl:=
  ((hK_cont.comp (cFst.sub cSnd)).aestronglyMeasurable.mul
   hh1.aestronglyMeasurable.comp_snd).integral_prod_right'
 have h4:Integrable (λ x:R3=>‖∫ y:R3,K (x-y)*h y‖) vl:=by
  refine ⟨h0.norm,?_⟩;rw[hasFiniteIntegral_iff_enorm]
  have heq:(∫⁻ x:R3,‖‖∫ y:R3,K (x-y)*h y‖‖ₑ)=∫⁻ x:R3,eR ‖∫ y:R3,K (x-y)*h y‖:=
   lC λ x=>by rw[← eRN,rN (nN _)]
  rw[heq];exact h2.trans_lt ENNReal.ofReal_lt_top
 rw[← eFi h4 (oF λ _=>nN _)] at h2;exact (eRle (mN (iN λ _=>nN _) (iN λ _=>nN _))).mp h2
private def qv (k:ℤ) (f:SW R3 ℂ):SW R3 ℂ:=
 fourierInv (((qN k).mul_right).toSchwartzMap
  ((zM k).mul (𝓕 f).smooth'))
private lemma z7 (k:ℤ) (f:SW R3 ℂ) (x:R3):
  (qv k f:R3→ℂ) x=𝓕⁻ (λ ξ=>wc k ξ*𝓕 (f:R3→ℂ) ξ) x:=by
 dsimp only [qv];rw[congrFun (SchwartzMap.fourierInv_coe _) x]
 exact congrFun (congrArg fourierInv (funext λ ξ=>by
  change wc k ξ*((𝓕 f:SW R3 ℂ):R3→ℂ) ξ=wc k ξ*𝓕 (f:R3→ℂ) ξ;rw[sFC])) x
set_option maxHeartbeats 800000 in
private lemma v8 (k:ℤ) (g:SW R3 ℂ):
  let Pdy_g:R3→ℂ:=𝓕⁻ (λ ξ=>wc k ξ*𝓕 (g:R3→ℂ) ξ)
  Integrable (λ x:R3=>‖Pdy_g x‖^(6/5:ℝ)) vl ∧
  (∫ x:R3,‖Pdy_g x‖^(6/5:ℝ))^(5/3:ℝ) ≤
   100*((2:ℝ)^k)^(-2:ℤ)*(∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2) *∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (g:R3→ℂ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
 intro Pdy_g;set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 have hs:∀ x:R3,Pdy_g x = (M⁻¹:ℂ)*∑ j:Fin 3,∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j):=by
  intro x
  have hk:∀ j:Fin 3,∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j) =
     𝓕⁻ (λ ξ=>q0 j (M⁻¹ • ξ)*(((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (g:R3→ℂ) ξ)) x:=by
   intro j;set djS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) g;have h3:(djS:R3→ℂ)=λ y=>fderiv ℝ (g:R3→ℂ) y (e3 j):=by ext y;exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) g y
   have he:Integrable (λ ξ:R3=>q0 j (M⁻¹ • ξ)) vl:=
    ((zx j).continuous.integrable_of_hasCompactSupport (wO j)).comp_smul (inv_ne_zero hM.ne')
   have hc:=zc (vp k j) (λ ξ=>q0 j (M⁻¹ • ξ)) djS (zX k j).1 he (zT k j) x;rw[h3] at hc;rw[hc];exact congrFun (congrArg fourierInv (funext λ ξ=>by rw[wA g j ξ])) x
  simp_rw [hk]
  have h8:∀ j:Fin 3,Integrable (λ ξ:R3 =>
    fC ⟪ξ,x⟫_ℝ • (q0 j (M⁻¹ • ξ)*(((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (g:R3→ℂ) ξ))) vl:=by
   intro j
   have hu:HCS (λ ξ:R3=>q0 j (M⁻¹ • ξ)):=by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*M)) λ ξ hξ=>?_;rw[mem_closedBall,dZR]
    by_contra hgt;push_neg at hgt
    have hge:2≤‖M⁻¹ • ξ‖:=by rw[norm_smul,rN (inv_nonneg.mpr hM.le),inv_mul_eq_div,le_div_iff₀ hM];linarith
    refine hξ ?_;dsimp only [q0];split_ifs
    ·rfl
    ·rw[ψBump_eq_zero_of_ge hge,mul_zero,cO0,zero_mul]
   have ht:HCS (λ ξ:R3 =>
     fC ⟪ξ,x⟫_ℝ • (q0 j (M⁻¹ • ξ)*(((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (g:R3→ℂ) ξ))):=
    (hu.mul_right).smul_left
   have hn:Continuous (λ ξ:R3 =>
     fC ⟪ξ,x⟫_ℝ • (q0 j (M⁻¹ • ξ)*(((2*π*ξ j:ℝ):ℂ)*cI*𝓕 (g:R3→ℂ) ξ))):=by
    have hj:Continuous (𝓕 (g:R3→ℂ)):=by rw[← sFC g];exact (𝓕 g).continuous
    exact (cfC.comp (cId.inner cC)).smul (((zx j).continuous.comp (continuous_const_smul _)).mul (((cOR.comp (cC.mul (EuclideanSpace.proj j).continuous)).mul
       cC).mul hj))
   exact hn.integrable_of_hasCompactSupport ht
  dsimp only [Pdy_g];simp_rw [fIv];rw[← intFS Finset.univ (λ j _=>h8 j),← iCM];refine iCA (oF λ ξ=>?_);dsimp only;rw[vm k ξ];simp only[cSmd,fMS,Finset.sum_mul];refine fSC rfl λ j _=>?_;dsimp only [M];push_cast;ring
 have hY:∀ j:Fin 3,Integrable (λ x:R3=>‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ)) vl ∧∫ x:R3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ) ≤ (∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=by
  intro j;set djS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) g;have h3:(djS:R3→ℂ)=λ y=>fderiv ℝ (g:R3→ℂ) y (e3 j):=by ext y;exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) g y
  have hg:Integrable (λ y:R3=>‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ)) vl:=by
   have hr:(λ y:R3=>‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))=λ y=>‖(djS:R3→ℂ) y‖^(6/5:ℝ):=by ext y;rw[h3]
   rw[hr];exact wr djS
  have hb:Continuous (λ y:R3=>fderiv ℝ (g:R3→ℂ) y (e3 j)):=by rw[← h3];exact djS.continuous
  have hh:Continuous (vp k j):=
   cC.mul ((z5 j).continuous.comp (continuous_const_smul _))
  have hy:=vc (by norm_num:(1:ℝ)<6/5) (zX k j).1 hh hb hg;rw[(zX k j).2] at hy;exact hy
 have h4:∀ (a:Fin 3→ℝ),(∀ j,0≤a j)→∀ p:ℝ,0≤p → (∑ j:Fin 3,a j)^p≤(3:ℝ)^p*∑ j:Fin 3,(a j)^p:=by
  intro a ha p hp;set m:ℝ:=max (a 0) (max (a 1) (a 2))
  have h7:∀ j:Fin 3,a j ≤ m:=λ j=>by
   fin_cases j
   ·exact lML _ _
   ·exact (lML _ _).trans (lMR _ _)
   ·exact (lMR _ _).trans (lMR _ _)
  have hm:0 ≤ m:=(ha 0).trans (h7 0);have hd:∑ j:Fin 3,a j≤3*m:=by rw[Fin.sum_univ_three];linarith [h7 0,h7 1,h7 2]
  have hi:m^p≤∑ j:Fin 3,(a j)^p:=by
   rw[Fin.sum_univ_three];have h0:0≤a 0^p:=rNN (ha 0) p;have h1:0≤a 1^p:=rNN (ha 1) p;have h2:0≤a 2^p:=rNN (ha 2) p;rcases le_total (a 1) (a 2) with h12 | h21
   ·rcases le_total (a 0) (a 2) with h02 | h20
    ·dsimp only [m];rw[max_eq_right h12,max_eq_right h02];linarith
    ·dsimp only [m];rw[max_eq_right h12,max_eq_left h20];linarith
   ·rcases le_total (a 0) (a 1) with h01 | h10
    ·dsimp only [m];rw[max_eq_left h21,max_eq_right h01];linarith
    ·dsimp only [m];rw[max_eq_left h21,max_eq_left h10];linarith
  calc
   (∑ j:Fin 3,a j)^p
    ≤ (3*m)^p:=rLP (fSN λ j _=>ha j) hd hp
   _=(3:ℝ)^p*m^p:=Real.mul_rpow (by norm_num) hm
   _≤(3:ℝ)^p*∑ j:Fin 3,(a j)^p:=mL hi (by positivity)
 have hpt:∀ x:R3,‖Pdy_g x‖^(6/5:ℝ) ≤ (M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *∑ j:Fin 3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=by
  intro x;rw[hs x,nM,norm_inv,cNR,rN hM.le,Real.mul_rpow (inv_nonneg.mpr hM.le) (nN _),mul_assoc];refine mL ?_ (by positivity)
  calc
   ‖∑ j:Fin 3,∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ)
    ≤ (∑ j:Fin 3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖)^(6/5:ℝ):=
     rLP (nN _) (norm_sum_le _ _) (by norm_num)
   _≤(3:ℝ)^(6/5:ℝ) *
      ∑ j:Fin 3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=
     h4 _ (λ _=>nN _) (6/5) (by norm_num)
 have h9:Continuous Pdy_g:=by
  have heq:Pdy_g=(qv k g:R3→ℂ):=funext λ x=>(z7 k g x).symm;rw[heq];exact (qv k g).continuous
 have h5:Integrable (λ x:R3=>(M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *∑ j:Fin 3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ)) vl:=
  (iFS Finset.univ λ j _=>(hY j).1).const_mul _
 have h6:Integrable (λ x:R3=>‖Pdy_g x‖^(6/5:ℝ)) vl:=
  h5.mono' (h9.norm.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
   (oF λ x=>by
    rw[rN (rNN (nN _) _)];exact hpt x)
 refine ⟨h6,?_⟩
 have hf:∫ x:R3,‖Pdy_g x‖^(6/5:ℝ) ≤ (M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=by
  calc
   ∫ x:R3,‖Pdy_g x‖^(6/5:ℝ)
    ≤ ∫ x:R3,(M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *
      ∑ j:Fin 3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=
     iMo h6 h5 hpt
   _=(M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *
      ∑ j:Fin 3,∫ x:R3,‖∫ y:R3,vp k j (x-y)*fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ):=by
     rw[iCM,intFS Finset.univ λ j _=>(hY j).1]
   _≤_:=mL (fSL λ j _=>(hY j).2) (by positivity)
 have hq:((3:ℝ)^(6/5:ℝ))^(5/3:ℝ)*(3:ℝ)^(5/3:ℝ)≤100:=by
  rw[← rRM (by norm_num),show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN]
  have h35:(3:ℝ)^(5/3:ℝ)≤9:=by
   calc
    (3:ℝ)^(5/3:ℝ)≤(3:ℝ)^(2:ℝ):=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _=9:=by rw[rP2];norm_num
  nlinarith
 have ho:((M⁻¹)^(6/5:ℝ))^(5/3:ℝ)=((2:ℝ)^k)^(-2:ℤ):=by
  rw[← rRM (by positivity),show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN,inv_pow,zpow_neg,zpow_ofNat]
 calc
  (∫ x:R3,‖Pdy_g x‖^(6/5:ℝ))^(5/3:ℝ)
   ≤ ((M⁻¹)^(6/5:ℝ)*(3:ℝ)^(6/5:ℝ) *
     ∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *
      ∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=
    rLP (iN λ _=>rNN (nN _) _) hf (by norm_num)
  _=((M⁻¹)^(6/5:ℝ))^(5/3:ℝ)*((3:ℝ)^(6/5:ℝ))^(5/3:ℝ) *
     (∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *
      ∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
    rw[Real.mul_rpow (by positivity) (fSN λ _ _ =>
     mN (rNN (iN λ _=>nN _) _)
      (iN λ _=>rNN (nN _) _)),
     Real.mul_rpow (by positivity) (by positivity)]
  _≤((2:ℝ)^k)^(-2:ℤ)*((3:ℝ)^(6/5:ℝ))^(5/3:ℝ) *
     ((3:ℝ)^(5/3:ℝ)*∑ j:Fin 3,
      ((∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *
       ∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
    rw[ho]
    refine mL (h4 _ (λ _ =>
     mN (rNN (iN λ _=>nN _) _)
      (iN λ _=>rNN (nN _) _)) (5/3) (by norm_num)) (by positivity)
  _=(((3:ℝ)^(6/5:ℝ))^(5/3:ℝ)*(3:ℝ)^(5/3:ℝ))*((2:ℝ)^k)^(-2:ℤ) *
     ∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2 *
      (∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
    have hl:∀ j:Fin 3,
      ((∫ z:R3,‖(z5 j:R3→ℂ) z‖)^(6/5:ℝ) *
       ∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ) =
      (∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2 *
       (∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=λ j=>by
     rw[Real.mul_rpow (rNN (iN λ _=>nN _) _)
      (iN λ _=>rNN (nN _) _),
      ← rRM (iN λ _=>nN _),
      show (6/5:ℝ)*(5/3:ℝ)=(2:ℕ) by norm_num,rRN]
    simp_rw [hl];ring
  _≤100*((2:ℝ)^k)^(-2:ℤ) *
     ∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2 *
      (∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
    refine mR (mR hq (by positivity))
     (fSN λ _ _=>mN (sN _)
      (rNN (iN λ _=>rNN (nN _) _) _))
  _≤100*((2:ℝ)^k)^(-2:ℤ)*(∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2) *
     ∑ j:Fin 3,(∫ y:R3,‖fderiv ℝ (g:R3→ℂ) y (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
    rw[mul_assoc (100*((2:ℝ)^k)^(-2:ℤ))]
    refine mL ?_ (by positivity)
    rw[fMS]
    refine fSL λ j _=>?_
    have hle:(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2 ≤
      ∑ i:Fin 3,(∫ z:R3,‖(z5 i:R3→ℂ) z‖)^2:=
     Finset.single_le_sum (f:=λ i=>(∫ z:R3,‖(z5 i:R3→ℂ) z‖)^2)
      (λ _ _=>sN _) (Finset.mem_univ j)
    exact mR hle
     (rNN (iN λ _=>rNN (nN _) _) _)
private lemma wL (k:ℤ) (f:SW R3 ℂ):
  ((qe k (q5 (f:R3→ℂ)):L2R3):R3→ℂ) =ᵐ[vl] (qv k f:R3→ℂ):=by
 have hf2:MemLp (f:R3→ℂ) 2 vl:=f.memLp 2 vl
 have h0:q5 (f:R3→ℂ)=f.toLp 2 vl:=by
  dsimp only [q5];rw[dif_pos hf2];apply Lp.ext;filter_upwards [hf2.coeFn_toLp,SchwartzMap.coeFn_toLp f 2 vl] with x h1 h2;rw[h1,h2]
 rw[h0];have h1:=zm (wc k) (qO k).aestronglyMeasurable (zi k) f;filter_upwards [h1] with x hx;rw[z7];exact hx
private lemma zS:
  ∃ C_disp > (0:ℝ),∀ (k:ℤ) (τ:ℝ) (f:SW R3 ℂ),∫⁻ x:R3,eR (‖q2 (qv k f) τ x‖^8) ≤
    (eR (C_disp*((2:ℝ)^k)^(5/8:ℝ)*qM k τ *∫ y:R3,‖(f:R3→ℂ) y‖))^(8:ℝ):=by
 set Iψ1:ℝ:=∫ ξ:R3,‖wc 0 ξ‖;set Iψ2:ℝ:=∫ ξ:R3,‖wc 0 ξ‖^2;set IK1:ℝ:=∫ z:R3,‖(vq:R3→ℂ) z‖;have hIψ1_nn:0 ≤ Iψ1:=iN λ _=>nN _;have hIψ2_nn:0 ≤ Iψ2:=iN λ _=>sN _;have p4:0 ≤ IK1:=iN λ _=>nN _;set h3:ℝ:=max (Iψ1+1) ((4*π)^(-(3/2:ℝ))*(IK1+1));have hf:0<h3:=lt_of_lt_of_le (by linarith) (lML _ _);set C_disp:ℝ:=(Iψ2+1)^(1/8:ℝ)*h3^(3/4:ℝ)
 have h7:0<C_disp:=by positivity
 refine ⟨C_disp,h7,λ k τ f=>?_⟩;set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
 set A:ℝ:=∫ y:R3,‖(f:R3→ℂ) y‖;have hn:0≤A:=iN λ _=>nN _
 have he:∀ ξ:R3,‖𝓕 (f:R3→ℂ) ξ‖≤A:=λ ξ=>by
  rw[Real.fourier_eq]
  calc
   ‖∫ y:R3,fC (-⟪y,ξ⟫_ℝ) • (f:R3→ℂ) y‖
    ≤ ∫ y:R3,‖fC (-⟪y,ξ⟫_ℝ) • (f:R3→ℂ) y‖:=
     nIL _
   _=A:=iCA (oF λ y=>by
     dsimp only;rw[cSmd,nM,qa,one_mul])
 have hj:∀ ξ:R3,𝓕 (qv k f:R3→ℂ) ξ=wc k ξ*𝓕 (f:R3→ℂ) ξ:=λ ξ=>by
  rw[← sFC,qv,FourierTransform.fourier_fourierInv_eq];change wc k ξ*((𝓕 f:SW R3 ℂ):R3→ℂ) ξ=wc k ξ*𝓕 (f:R3→ℂ) ξ;rw[sFC]
 have hL2:∫ x:R3,‖q2 (qv k f) τ x‖^2≤M^3*(Iψ2+1)*A^2:=by
  rw[(qQ (qv k f) τ).2]
  have hpl:‖(qv k f).toLp 2 vl‖^2=∫ ξ:R3,‖𝓕 (qv k f:R3→ℂ) ξ‖^2:=by
   have hp2:MemLp (qv k f:R3→ℂ) 2 vl:=(qv k f).memLp 2 vl;have hv:MemLp (𝓕 (qv k f:R3→ℂ)) 2 vl:=by rw[← sFC];exact (𝓕 (qv k f)).memLp 2 vl
   have hto:(qv k f).toLp 2 vl=hp2.toLp (qv k f:R3→ℂ):=by apply Lp.ext;filter_upwards [SchwartzMap.coeFn_toLp (qv k f) 2 vl,hp2.coeFn_toLp] with x h1 h2;rw[h1,h2]
   have hz:‖(FT) (hp2.toLp (qv k f:R3→ℂ))‖^2 =
     ‖hp2.toLp (qv k f:R3→ℂ)‖^2:=by rw[LinearIsometryEquiv.norm_map]
   have p3:∀ {g:R3→ℂ} (hg:MemLp g 2 vl),‖hg.toLp g‖^2=∫ x:R3,‖g x‖^2:=
    λ {g} hg=>by
     have h2:eLpNorm (hg.toLp g:R3→ℂ) 2 vl=(∫⁻ x:R3,eR (‖g x‖^2))^(1/2:ℝ):=by
      rw[eCA hg.coeFn_toLp,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
     rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
      show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
     rw[← eFi hg.norm.integrable_sq
      (oF λ _=>sN _),toR (iN λ _=>sN _)]
   have hft:=qy (qv k f).integrable hp2;have p8:(FT) (hp2.toLp (qv k f:R3→ℂ))=hv.toLp (𝓕 (qv k f:R3→ℂ)):=by apply Lp.ext;filter_upwards [hft,hv.coeFn_toLp] with ξ h1 h2;rw[h1,h2]
   rw[hto,← hz,p8,p3 hv]
  rw[hpl];simp_rw [hj]
  have hh:Integrable (λ ξ:R3=>‖wc k ξ‖^2) vl:=
   ((qO k).memLp_of_hasCompactSupport (qN k)).norm.integrable_sq
  have hs:∫ ξ:R3,‖wc k ξ‖^2=M^3*Iψ2:=by
   have hr:(λ ξ:R3=>‖wc k ξ‖^2)=λ ξ=>‖wc 0 (M⁻¹ • ξ)‖^2:=by ext ξ;dsimp only [wc];rw[zpow_zero,inv_one,one_smul]
   rw[hr,Measure.integral_comp_smul vl (λ η:R3=>‖wc 0 η‖^2) M⁻¹,finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3),sEM]
  have hm:Integrable (λ ξ:R3=>‖wc k ξ*𝓕 (f:R3→ℂ) ξ‖^2) vl:=by
   refine (hh.mul_const (A^2)).mono' ((((qO k).mul (by rw[← sFC];exact (𝓕 f).continuous)).norm).pow 2).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (sN _),nM,mul_pow];exact mL (pLP (nN _) (he ξ) 2) (sN _)
  calc
   ∫ ξ:R3,‖wc k ξ*𝓕 (f:R3→ℂ) ξ‖^2
    ≤ ∫ ξ:R3,‖wc k ξ‖^2*A^2:=
     iMo hm (hh.mul_const _) λ ξ=>by
      rw[nM,mul_pow]
      exact mL (pLP (nN _) (he ξ) 2) (sN _)
   _=(∫ ξ:R3,‖wc k ξ‖^2)*A^2:=integral_mul_const _ _
   _=M^3*Iψ2*A^2:=by rw[hs]
   _≤M^3*(Iψ2+1)*A^2:=by
     have:M^3*Iψ2≤M^3*(Iψ2+1):=mL (by linarith) (by positivity)
     exact mR this (sN _)
 have h8:∀ x:R3,‖q2 (qv k f) τ x‖≤h3*M^3*A:=λ x=>by
  dsimp only [q2]
  have hi:Integrable (λ ξ:R3=>‖wc k ξ‖) vl:=
   ((qO k).integrable_of_hasCompactSupport (qN k)).norm
  have ht:∫ ξ:R3,‖wc k ξ‖=M^3*Iψ1:=by
   have hr:(λ ξ:R3=>‖wc k ξ‖)=λ ξ=>‖wc 0 (M⁻¹ • ξ)‖:=by ext ξ;dsimp only [wc];rw[zpow_zero,inv_one,one_smul]
   rw[hr,Measure.integral_comp_smul vl (λ η:R3=>‖wc 0 η‖) M⁻¹,finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3),sEM]
  have hbd:∀ ξ:R3,‖fC ⟪ξ,x⟫_ℝ • (q4 τ ξ*((𝓕 (qv k f):SW R3 ℂ):R3→ℂ) ξ)‖ ≤
    ‖wc k ξ‖*A:=λ ξ=>by
   rw[cSmd,nM,qa,one_mul,nM,qd,one_mul,sFC,hj ξ,nM];exact mL (he ξ) (nN _)
  have hu:Integrable (λ ξ:R3=>‖fC ⟪ξ,x⟫_ℝ • (q4 τ ξ*((𝓕 (qv k f):SW R3 ℂ):R3→ℂ) ξ)‖) vl:=by
   refine (hi.mul_const A).mono' ?_ (oF λ ξ=>by
    rw[rN (nN _)];exact hbd ξ)
   exact ((cfC.comp (cId.inner cC)).smul ((qc τ).mul (𝓕 (qv k f)).continuous)).norm.aestronglyMeasurable
  calc
   ‖∫ ξ:R3,fC ⟪ξ,x⟫_ℝ • (q4 τ ξ*((𝓕 (qv k f):SW R3 ℂ):R3→ℂ) ξ)‖
    ≤ ∫ ξ:R3,‖fC ⟪ξ,x⟫_ℝ • (q4 τ ξ*((𝓕 (qv k f):SW R3 ℂ):R3→ℂ) ξ)‖:=
     nIL _
   _≤∫ ξ:R3,‖wc k ξ‖*A:=iMo hu (hi.mul_const A) hbd
   _=(∫ ξ:R3,‖wc k ξ‖)*A:=integral_mul_const _ _
   _=M^3*Iψ1*A:=by rw[ht]
   _≤h3*M^3*A:=by
     have hI1:Iψ1≤h3:=(by linarith:Iψ1 ≤ Iψ1+1).trans (lML _ _)
     have:M^3*Iψ1≤h3*M^3:=by nlinarith [pow_pos hM 3]
     exact mR this hn
 have hc:τ≠0→∀ᵐ x:R3,‖q2 (qv k f) τ x‖ ≤
   h3*|τ|^(-(3/2:ℝ))*A:=by
  intro hτ;have p0:=wl hτ (qv k f).integrable ((qv k f).memLp 2 vl)
  have p1:q2 (qv k f) τ =ᵐ[vl] wJ τ (qv k f:R3→ℂ):=by
   rw[w5 τ ((qv k f).memLp 2 vl)];have h1:=(qE (qv k f) τ).symm
   have h2:(qv k f).toLp 2 vl=((qv k f).memLp 2 vl).toLp (qv k f:R3→ℂ):=by
    apply Lp.ext;filter_upwards [SchwartzMap.coeFn_toLp (qv k f) 2 vl,((qv k f).memLp 2 vl).coeFn_toLp] with y ha hb;rw[ha,hb]
   rw[← h2];exact h1
  have ho:∫ y:R3,‖(qv k f:R3→ℂ) y‖ ≤ IK1*A:=by
   have p5:∀ y:R3,(qv k f:R3→ℂ) y=∫ z:R3,vx k (y-z)*(f:R3→ℂ) z:=λ y=>by
    rw[z7];exact (zc (vx k) (wc k) f (zY k).1 ((qO k).integrable_of_hasCompactSupport (qN k)) (zV k) y).symm
   have hq:Continuous (vx k):=cC.mul (vq.continuous.comp (continuous_const_smul _));have hy:=vd (zY k).1 hq f.integrable;rw[(zY k).2] at hy;simpa only [p5] using hy
  have p9:(4*π*|τ|)^(-(3/2:ℝ))=(4*π)^(-(3/2:ℝ))*|τ|^(-(3/2:ℝ)):=
   Real.mul_rpow (by positivity) (abs_nonneg τ)
  have hC2:(4*π)^(-(3/2:ℝ))*IK1≤h3:=by
   have h1:(4*π)^(-(3/2:ℝ))*IK1≤(4*π)^(-(3/2:ℝ))*(IK1+1):=
    mL (by linarith) (by positivity)
   exact h1.trans (lMR _ _)
  filter_upwards [p0,p1] with x hx heq;rw[heq]
  calc
   ‖wJ τ (qv k f:R3→ℂ) x‖
    ≤ (4*π*|τ|)^(-(3/2:ℝ))*∫ y:R3,‖(qv k f:R3→ℂ) y‖:=hx
   _≤(4*π*|τ|)^(-(3/2:ℝ))*(IK1*A):=
     mL ho (by positivity)
   _=((4*π)^(-(3/2:ℝ))*IK1)*|τ|^(-(3/2:ℝ))*A:=by rw[p9];ring
   _≤h3*|τ|^(-(3/2:ℝ))*A:=
     mR (mR hC2 (by positivity)) hn
 set h4:ℝ:=h3*(if |τ|≤(2:ℝ)^(-2*k) then M^3 else |τ|^(-(3/2:ℝ)))*A;have h5:0≤h4:=by dsimp only [h4];split_ifs <;> positivity
 have p2:∀ᵐ x:R3,‖q2 (qv k f) τ x‖≤h4:=by
  dsimp only [h4];split_ifs with hsm
  ·exact oF h8
  ·have hτ:τ≠0:=by
    intro h0;subst h0;simp only[abs_zero] at hsm;exact hsm (by positivity)
   exact hc hτ
 have hk:h4^6*(M^3*(Iψ2+1)*A^2) = (C_disp*M^(5/8:ℝ)*qM k τ*A)^8:=by
  have hC8:C_disp^8=(Iψ2+1)*h3^6:=by
   dsimp only [C_disp];rw[mul_pow,← rRN _ 8,← rRM (by linarith),← rRN _ 8,← rRM hf.le];norm_num
  have hM5:(M^(5/8:ℝ))^8=M^5:=by
   rw[← rRN _ 8,← rRM hM.le,
    show (5/8:ℝ)*((8:ℕ):ℝ)=((5:ℕ):ℝ) by norm_num,rRN]
  dsimp only [h4,qM];split_ifs with hsm
  ·have p7:((2:ℝ)^(2*k))^8=M^16:=by
    dsimp only [M];rw[show (2*k:ℤ)=k+k by ring,zpow_add₀ (by norm_num),mul_pow];ring
   rw[mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,hC8,hM5,p7];ring
  ·have hτ_pos:0 < |τ|:=by
    push_neg at hsm;exact lt_of_le_of_lt (by positivity) hsm
   have hl:(|τ|^(-(3/2:ℝ)))^6=|τ|^(-9:ℝ):=by rw[← rRN _ 6,← rRM hτ_pos.le];congr 1;norm_num
   have hw:((2:ℝ)^(2*k)*((2:ℝ)^(2*k)*|τ|)^(-(9/8:ℝ)))^8 =
     M^(-2:ℤ)*|τ|^(-9:ℝ):=by
    have pa:(2:ℝ)^(2*k)=M^2:=by dsimp only [M];rw[show (2*k:ℤ)=k+k by ring,zpow_add₀ (by norm_num),sq]
    rw[pa,mul_pow,Real.mul_rpow (sN M) hτ_pos.le,mul_pow,← rRN ((M^2)^(-(9/8:ℝ))) 8,← rRM (sN M),← rRN (|τ|^(-(9/8:ℝ))) 8,← rRM hτ_pos.le];have h9:-(9/8:ℝ)*((8:ℕ):ℝ)=-9:=by norm_num
    rw[h9]
    have hM2:(M^2)^8*(M^2)^(-9:ℝ)=M^(-2:ℤ):=by
     have h1:(M^2)^8=M^(16:ℝ):=by rw[← pow_mul,← rRN M 16];norm_num
     have h2:(M^2)^(-9:ℝ)=M^(-18:ℝ):=by rw[← rRN M 2,← rRM hM.le];norm_num
     rw[h1,h2,← Real.rpow_add hM,← Real.rpow_intCast M (-2)];congr 1;norm_num
    rw[← mul_assoc,hM2]
   rw[mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,hC8,hM5,hl,hw];have p6:M^5*M^(-2:ℤ)=M^3:=by rw[zpow_neg,zpow_ofNat];field_simp [hM.ne']
   calc
    h3^6*|τ|^(-9:ℝ)*A^6*(M^3*(Iψ2+1)*A^2)
     = (Iψ2+1)*h3^6*(M^3)*|τ|^(-9:ℝ)*A^8:=by ring
    _=(Iψ2+1)*h3^6*(M^5*M^(-2:ℤ))*|τ|^(-9:ℝ)*A^8:=by rw[p6]
    _=(Iψ2+1)*h3^6*M^5*(M^(-2:ℤ)*|τ|^(-9:ℝ))*A^8:=by ring
 have hd:∫⁻ x:R3,eR (‖q2 (qv k f) τ x‖^8) ≤ eR (h4^6*(M^3*(Iψ2+1)*A^2)):=by
  have hp:Integrable (λ x:R3=>‖q2 (qv k f) τ x‖^2) vl:=
   (qQ (qv k f) τ).1
  calc
   ∫⁻ x:R3,eR (‖q2 (qv k f) τ x‖^8)
    ≤ ∫⁻ x:R3,eR (h4^6)*eR (‖q2 (qv k f) τ x‖^2):=by
     refine lintegral_mono_ae (p2.mono λ x hx=>?_)
     rw[← eRm (pNN h5 6)]
     refine eRl ?_
     have h6:‖q2 (qv k f) τ x‖^6≤h4^6:=
      pLP (nN _) hx 6
     calc
      ‖q2 (qv k f) τ x‖^8
       = ‖q2 (qv k f) τ x‖^6*‖q2 (qv k f) τ x‖^2:=by ring
      _≤h4^6*‖q2 (qv k f) τ x‖^2:=mR h6 (sN _)
   _=eR (h4^6)*∫⁻ x:R3,eR (‖q2 (qv k f) τ x‖^2):=
     lCM _ _ eNt
   _=eR (h4^6*∫ x:R3,‖q2 (qv k f) τ x‖^2):=by
     rw[← eFi hp (oF λ _=>sN _),← eRm (pNN h5 6)]
   _≤eR (h4^6*(M^3*(Iψ2+1)*A^2)):=
     eRl (mL hL2 (pNN h5 6))
 rw[hk] at hd;refine hd.trans_eq ?_
 rw[eRp (by
  exact mN (mN (mN h7.le (by positivity)) (wK k τ)) hn) (by norm_num),
  show (8:ℝ)=(8:ℕ) by norm_num,rRN]
private lemma zD {a b:ℝ} (hab:a≤b)
  {w:ℝ→R3→ℂ} (hw_m:Msb (uncurry w))
  {α:ℝ→ℝ} (hα_m:Msb α) (hα_nn:∀ s,0≤α s)
  (hbd:∀ s∈Icc a b,∫⁻ x:R3,eR (‖w s x‖^8)≤(eR (α s))^(8:ℝ)):
  ∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ) ≤
   (∫⁻ s in Icc a b,eR (α s))^(8:ℝ):=by
 have h6:∀ ε > (0:ℝ),∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ) ≤ (∫⁻ s in Icc a b,eR (α s+ε))^(8:ℝ):=by
  intro ε hε;set β:ℝ→ℝ:=λ s=>α s+ε;have hβ_pos:∀ s,0<β s:=λ s=>by dsimp only [β];linarith [hα_nn s]
  have hβ_m:Msb β:=hα_m.add mC;have h5:(8:ℝ).HolderConjugate (8/7:ℝ):=by constructor <;> norm_num
  have hpt:∀ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ) ≤ (∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8):=by
   intro x
   have hf1:AEMeasurable (λ s:ℝ=>eR (β s^(-(7/8:ℝ)))*eR ‖w s x‖) (vl.restrict (Icc a b)):=
    ((eOR.measurable.comp (hβ_m.pow_const _)).mul
     (eOR.measurable.comp (cN.measurable.comp
      (hw_m.comp (mId.prodMk mC))))).aemeasurable
   have hf2:AEMeasurable (λ s:ℝ=>eR (β s^(7/8:ℝ))) (vl.restrict (Icc a b)):=
    (eOR.measurable.comp (hβ_m.pow_const _)).aemeasurable
   have h0:∀ s:ℝ,eR ‖w s x‖ = (eR (β s^(-(7/8:ℝ)))*eR ‖w s x‖) *eR (β s^(7/8:ℝ)):=λ s=>by
    rw[mul_right_comm,← eRm (rNN (hβ_pos s).le _),← Real.rpow_add (hβ_pos s),neg_add_cancel,Real.rpow_zero,eR1,one_mul]
   have hH:∫⁻ s in Icc a b,eR ‖w s x‖ ≤ (∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8))^(1/8:ℝ) *(∫⁻ s in Icc a b,eR (β s))^(7/8:ℝ):=by
    calc
     ∫⁻ s in Icc a b,eR ‖w s x‖
      = ∫⁻ s in Icc a b,(eR (β s^(-(7/8:ℝ)))*eR ‖w s x‖) *
        eR (β s^(7/8:ℝ)):=lC h0
     _≤(∫⁻ s in Icc a b,(eR (β s^(-(7/8:ℝ)))*eR ‖w s x‖)^(8:ℝ))^(1/(8:ℝ)) *
       (∫⁻ s in Icc a b,(eR (β s^(7/8:ℝ)))^(8/7:ℝ))^(1/(8/7:ℝ)):=
       ENNReal.lintegral_mul_le_Lp_mul_Lq (vl.restrict (Icc a b)) h5 hf1 hf2
     _=(∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8))^(1/8:ℝ) *
       (∫⁻ s in Icc a b,eR (β s))^(7/8:ℝ):=by
       congr 1
       ·congr 1;refine lC λ s=>?_
        rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
         eRp (rNN (hβ_pos s).le _) (by norm_num),
         ← rRM (hβ_pos s).le,show -(7/8:ℝ)*8=-7 by norm_num,
         eRp (nN _) (by norm_num),
         show (8:ℝ)=(8:ℕ) by norm_num,rRN]
       ·rw[show (1:ℝ)/(8/7:ℝ)=7/8 by norm_num]
        congr 1;refine lC λ s=>?_
        rw[eRp (rNN (hβ_pos s).le _) (by norm_num),
         ← rRM (hβ_pos s).le,show (7/8:ℝ)*(8/7:ℝ)=1 by norm_num,Real.rpow_one]
   calc
    (∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ)
     ≤ ((∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8))^(1/8:ℝ) *
       (∫⁻ s in Icc a b,eR (β s))^(7/8:ℝ))^(8:ℝ):=
      ENNReal.rpow_le_rpow hH (by norm_num)
    _=(∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *
       ∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8):=by
      rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← eRM',← eRM',mul_comm]
      congr 1
      ·congr 1;norm_num
      ·rw[show (1/8:ℝ)*8=1 by norm_num,eR1']
  by_cases hIβ:∫⁻ s in Icc a b,eR (β s)=⊤
  ·rw[hIβ,ENNReal.top_rpow_of_pos (by norm_num)];exact le_top
  have h4:Msb (λ p:R3 × ℝ =>
    eR (β p.2^(-7:ℝ))*eR (‖w p.2 p.1‖^8)):=
   (eOR.measurable.comp ((hβ_m.comp mSnd).pow_const _)).mul
    (eOR.measurable.comp ((cN.measurable.comp
     (hw_m.comp (mSnd.prodMk mFst))).pow_const 8))
  calc
   ∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ)
    ≤ ∫⁻ x:R3,(∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *
      ∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8):=
     lM hpt
   _=(∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *
      ∫⁻ x:R3,∫⁻ s in Icc a b,eR (β s^(-7:ℝ))*eR (‖w s x‖^8):=
     lCM _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIβ)
   _=(∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *
      ∫⁻ s in Icc a b,∫⁻ x:R3,eR (β s^(-7:ℝ))*eR (‖w s x‖^8):=by
     congr 1;exact lSwp h4.aemeasurable
   _≤(∫⁻ s in Icc a b,eR (β s))^(7:ℝ) *
      ∫⁻ s in Icc a b,eR (β s):=by
     refine mul_le_mul' le_rfl (sLM mIcc λ s hs=>?_)
     rw[lCM _ _ eNt]
     have hαβ:eR (α s)≤eR (β s):=eRl (by dsimp only [β];linarith)
     calc
      eR (β s^(-7:ℝ))*∫⁻ x:R3,eR (‖w s x‖^8)
       ≤ eR (β s^(-7:ℝ))*(eR (α s))^(8:ℝ):=
        mul_le_mul' le_rfl (hbd s hs)
      _≤eR (β s^(-7:ℝ))*(eR (β s))^(8:ℝ):=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hαβ (by norm_num))
      _=eR (β s):=by
        rw[eRp (hβ_pos s).le (by norm_num),
         ← eRm (rNN (hβ_pos s).le _),
         ← Real.rpow_add (hβ_pos s),show (-7:ℝ)+8=1 by norm_num,Real.rpow_one]
   _=(∫⁻ s in Icc a b,eR (β s))^(8:ℝ):=by
     conv_lhs=>rhs;rw[show (∫⁻ s in Icc a b,eR (β s)) =
      (∫⁻ s in Icc a b,eR (β s))^(1:ℝ) from (eR1' _).symm]
     rw[← ENNReal.rpow_add_of_nonneg (7:ℝ) (1:ℝ) (by norm_num) (by norm_num)];congr 1;norm_num
 set I0:ℝ≥0∞:=∫⁻ s in Icc a b,eR (α s)
 by_cases hI0:I0=⊤
 ·rw[hI0,ENNReal.top_rpow_of_pos (by norm_num)];exact le_top
 have h2:∀ ε > (0:ℝ),(∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ))^(1/8:ℝ) ≤
    I0+eR (ε*(b-a)):=by
  intro ε hε;have h1:=ENNReal.rpow_le_rpow (h6 ε hε) (by norm_num:(0:ℝ)≤1/8);rw[← eRM',show (8:ℝ)*(1/8:ℝ)=1 by norm_num,eR1'] at h1
  refine h1.trans ?_
  have h0:∫⁻ s in Icc a b,eR (α s+ε) =
    I0+eR (ε*(b-a)):=by
   have h7:∀ s:ℝ,eR (α s+ε)=eR (α s)+eR ε:=
    λ s=>eRa (hα_nn s) hε.le
   simp_rw [h7];have hmα:Msb (λ s:ℝ=>eR (α s)):=eOR.measurable.comp hα_m;rw[lintegral_add_left hmα,setLIntegral_const,Real.volume_Icc,← eRm hε.le]
  rw[h0]
 have h18:(∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ))^(1/8:ℝ) ≤ I0:=by
  by_cases hba:b-a=0
  ·have h:=h2 1 one_pos
   simpa [hba] using h
  ·have h3:0<b-a:=lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
   refine ENNReal.le_of_forall_pos_le_add λ δ hδ _=>?_;set ε:ℝ:=(δ:ℝ)/(b-a);have hε:0<ε:=div_pos (NNReal.coe_pos.mpr hδ) h3;have h:=h2 ε hε;have heq:eR (ε*(b-a))=(δ:ℝ≥0∞):=by dsimp only [ε];rw[div_mul_cancel₀ _ h3.ne',eRcn]
   rwa [heq] at h
 calc
  ∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ)
   = ((∫⁻ x:R3,(∫⁻ s in Icc a b,eR ‖w s x‖)^(8:ℝ))^(1/8:ℝ))^(8:ℝ):=by rw[← eRM',show (1/8:ℝ)*8=1 by norm_num,eR1']
  _ ≤ I0^(8:ℝ):=ENNReal.rpow_le_rpow h18 (by norm_num)
private def z8 (f:SW R3 ℂ):SW R3 ℂ:=
 SchwartzMap.smulLeftCLM ℂ (λ x:R3=>((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)) f
private lemma v5 (f:SW R3 ℂ):
  ∃ g:SW R3 ℂ,(g:R3→ℂ)=λ x=>((‖(f:R3→ℂ) x‖^4:ℝ):ℂ)*(f:R3→ℂ) x:=by
 refine ⟨z8 f,funext λ x=>?_⟩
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
 unfold z8;rw[SchwartzMap.smulLeftCLM_apply_apply hg4 f x];simp only[sEM]
private lemma qC {α β:Type*} [TopologicalSpace α] [MS α]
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
private lemma zl {l:ℝ} (s:Sln l)
  {a:ℝ} (ha:a∈Icc (-l) l) {n:ℤ} {S:Finset ℤ} (hSn:∀ k∈S,n≤k):
  ∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2 ≤
   16*NLSCritical.energy (s.u a):=by
 obtain ⟨us,hus⟩:=s.schwartz a ha;have hu2:MemLp (us:R3→ℂ) 2 vl:=us.memLp 2 vl;have ho:MemLp (𝓕 (us:R3→ℂ)) 2 vl:=by rw[← sFC us];exact (𝓕 us).memLp 2 vl
 have hj:wz s a=hu2.toLp (us:R3→ℂ):=by apply Lp.ext;filter_upwards [zW s ha,hu2.coeFn_toLp] with x h1 h2;rw[h1,hus,h2]
 have hc:∀ k:ℤ,‖qe k (wz s a)‖^2 =
   ∫ ξ:R3,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=by
  intro k;rw[hj,qe,qL,LinearIsometryEquiv.norm_map]
  have h8:∀ g:L2R3,‖g‖^2=∫ ξ:R3,‖(g:R3→ℂ) ξ‖^2:=λ g=>by
   have h2:eLpNorm (g:R3→ℂ) 2 vl=(∫⁻ ξ:R3,eR (‖(g:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
    rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
   rw[← eFi (lpM g).norm.integrable_sq
    (oF λ _=>sN _),toR (iN λ _=>sN _)]
  rw[h8];refine iCA ?_
  filter_upwards [wg (wc k) (qO k).aestronglyMeasurable (zi k)
   ((FT) (hu2.toLp (us:R3→ℂ))),qy us.integrable hu2] with ξ h1 h2
  rw[h1,h2,nM,mul_pow];dsimp only [wc];rw[cNR,rN (ψBump_nonneg _)]
 have h0:Integrable (λ ξ:R3=>‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2) vl:=by
  set Fus:SW R3 ℂ:=𝓕 us;have hFg:𝓕 (us:R3→ℂ)=(Fus:R3→ℂ):=(sFC us).symm;rw[hFg];obtain ⟨C,hC⟩:=Fus.decay' 2 0;refine (Fus.integrable.norm.const_mul (max C 0)).mono' ((cN.pow 2).mul (Fus.continuous.norm.pow 2)).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (by positivity)];have h1:=hC ξ;rw[nIF0] at h1
  have h2:‖ξ‖^2*‖(Fus:R3→ℂ) ξ‖ ≤ max C 0:=h1.trans (lML _ _)
  calc
   ‖ξ‖^2*‖(Fus:R3→ℂ) ξ‖^2=(‖ξ‖^2*‖(Fus:R3→ℂ) ξ‖)*‖(Fus:R3→ℂ) ξ‖:=by ring
   _ ≤ max C 0*‖(Fus:R3→ℂ) ξ‖:=mR h2 (nN _)
 have hpt:∀ k∈S,∀ ξ:R3,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2) ≤
    4*(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by
  intro k hk ξ;have h2k:(0:ℝ)<(2:ℝ)^k:=by positivity
  by_cases hle:‖((2:ℝ)^k)⁻¹ • ξ‖≤1/2
  ·rw[ψBump_eq_zero_of_le hle,zero_pow (by norm_num)];simp
  ·push_neg at hle
   have hξ_ge:(2:ℝ)^k/2≤‖ξ‖:=by
    rw[norm_smul,rN (inv_nonneg.mpr h2k.le),inv_mul_eq_div,lt_div_iff₀ h2k] at hle;linarith
   have hsq:((2:ℝ)^k)^2≤4*‖ξ‖^2:=by nlinarith
   have hq:(2:ℝ)^n≤(2:ℝ)^k:=zpow_le_zpow_right₀ (by norm_num) (hSn k hk)
   have hm:((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹≤((2:ℝ)^k)^2:=by
    have h1:((2:ℝ)^n)^3≤((2:ℝ)^k)^3:=pLP (by positivity) hq 3
    calc
     ((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹
      ≤ ((2:ℝ)^k)^3*((2:ℝ)^k)⁻¹:=mR h1 (by positivity)
     _=((2:ℝ)^k)^2:=by field_simp [h2k.ne']
   have hn:((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹≤4*‖ξ‖^2:=hm.trans hsq
   calc
    ((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2)
     ≤ (4*‖ξ‖^2)*((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=
      mR hn (by positivity)
    _=4*(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by ring
 have h9:∀ k:ℤ,Integrable (λ ξ:R3 =>
   ((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2)) vl:=by
  intro k;have hFc:Continuous (𝓕 (us:R3→ℂ)):=by rw[← sFC us];exact (𝓕 us).continuous
  refine (ho.norm.integrable_sq.const_mul (((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹)).mono' (cC.mul (((wtψBump.continuous.comp (continuous_const_smul _)).pow 2).mul (hFc.norm.pow 2))).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (by positivity)]
  have hψ:(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2≤1:=by
   have:=ψBump_nonneg (((2:ℝ)^k)⁻¹ • ξ);have:=ψBump_le_one (((2:ℝ)^k)⁻¹ • ξ);nlinarith
  exact mL (mL1L (sN _) hψ) (by positivity)
 have h5:∫ ξ:R3,‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2≤2*NLSCritical.energy (s.u a):=by
  have hf:∀ j:Fin 3,∫ y:R3,‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2 =
    ∫ ξ:R3,(2*π)^2*(ξ j)^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=by
   intro j;set djS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) us
   have h7:∀ y:R3,(djS:R3→ℂ) y=fderiv ℝ (us:R3→ℂ) y (e3 j):=λ y =>
    SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) us y
   have h2:MemLp (djS:R3→ℂ) 2 vl:=djS.memLp 2 vl;have hF2:MemLp (𝓕 (djS:R3→ℂ)) 2 vl:=by rw[← sFC djS];exact (𝓕 djS).memLp 2 vl
   have h8:∀ {g:R3→ℂ} (hg:MemLp g 2 vl),‖hg.toLp g‖^2=∫ x:R3,‖g x‖^2:=
    λ {g} hg=>by
     have h2':eLpNorm (hg.toLp g:R3→ℂ) 2 vl=(∫⁻ x:R3,eR (‖g x‖^2))^(1/2:ℝ):=by
      rw[eCA hg.coeFn_toLp,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
     rw[lpN,← ENNReal.toReal_pow,h2',← eRnc,← eRM',
      show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
     rw[← eFi hg.norm.integrable_sq
      (oF λ _=>sN _),toR (iN λ _=>sN _)]
   have hd:‖(FT) (h2.toLp (djS:R3→ℂ))‖^2=‖h2.toLp (djS:R3→ℂ)‖^2:=by rw[LinearIsometryEquiv.norm_map]
   have hp:(FT) (h2.toLp (djS:R3→ℂ))=hF2.toLp (𝓕 (djS:R3→ℂ)):=by apply Lp.ext;filter_upwards [qy djS.integrable h2,hF2.coeFn_toLp] with ξ h1 h2';rw[h1,h2']
   rw[hp,h8 hF2,h8 h2] at hd
   have he:(∫ y:R3,‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2)=∫ y:R3,‖(djS:R3→ℂ) y‖^2:=
    iCA (oF λ y=>by dsimp only;rw[h7 y])
   rw[he,← hd];refine iCA (oF λ ξ=>?_);dsimp only;have h6:(djS:R3→ℂ)=λ y=>fderiv ℝ (us:R3→ℂ) y (e3 j):=funext h7;rw[h6,wA us j ξ,nM,nM,Complex.norm_I,mul_one,cNR,rNA,mul_pow,sq_abs];ring
  have h3:∀ j:Fin 3,Integrable (λ y:R3=>‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2) vl:=λ j=>by
   set djS:SW R3 ℂ:=LineDeriv.lineDerivOp (e3 j) us;have h6:(λ y:R3=>‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2)=λ y=>‖(djS:R3→ℂ) y‖^2:=by ext y;rw[SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) us y]
   rw[h6];exact (djS.memLp 2 vl).norm.integrable_sq
  have hr:∑ j:Fin 3,∫ y:R3,‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2 ≤
    2*NLSCritical.energy (s.u a):=by
   rw[hus,← intFS Finset.univ λ j _=>h3 j,NLSCritical.energy,← iCM]
   have hi:Integrable (λ y:R3=>‖(us:R3→ℂ) y‖^6) vl:=by
    obtain ⟨C,hC⟩:=us.decay' 0 0;refine ((us.memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^4)).mono' (us.continuous.norm.pow 6).aestronglyMeasurable (oF λ y=>?_);rw[rN (pNN (nN _) 6)];have h1:=hC y;rw[pow_zero,one_mul,nIF0] at h1
    have h4:‖(us:R3→ℂ) y‖^4≤(max C 0)^4:=
     pLP (nN _) (h1.trans (lML _ _)) 4
    calc
     ‖(us:R3→ℂ) y‖^6=‖(us:R3→ℂ) y‖^4*‖(us:R3→ℂ) y‖^2:=by ring
     _≤(max C 0)^4*‖(us:R3→ℂ) y‖^2:=mR h4 (sN _)
   have hh:Integrable (λ y:R3 =>
     2*((1/2:ℝ)*(∑ j:Fin 3,‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2) +(1/6:ℝ)*‖(us:R3→ℂ) y‖^6)) vl:=
    (((iFS Finset.univ λ j _=>h3 j).const_mul _).add (hi.const_mul _)).const_mul 2
   refine iMo (iFS Finset.univ λ j _=>h3 j) hh λ y=>?_;have h6nn:0≤‖(us:R3→ℂ) y‖^6:=pNN (nN _) 6;have he3:∀ j:Fin 3,e3 j=EuclideanSpace.single j (1:ℝ):=λ _=>rfl;simp_rw [he3];linarith
  have hl:∑ j:Fin 3,∫ y:R3,‖fderiv ℝ (us:R3→ℂ) y (e3 j)‖^2 = (2*π)^2*∫ ξ:R3,‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=by
   simp_rw [hf]
   have hb:∀ j:Fin 3,Integrable (λ ξ:R3=>(2*π)^2*(ξ j)^2*‖𝓕 (us:R3→ℂ) ξ‖^2) vl:=by
    intro j;have hFc:Continuous (𝓕 (us:R3→ℂ)):=by rw[← sFC us];exact (𝓕 us).continuous
    refine (h0.const_mul ((2*π)^2)).mono' ((cC.mul ((EuclideanSpace.proj j).continuous.pow 2)).mul (hFc.norm.pow 2)).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (by positivity)]
    have hle:(ξ j)^2≤‖ξ‖^2:=by
     have:=pNL ξ j;rw[rNA] at this
     have:=pLP (abs_nonneg _) this 2;rwa [sq_abs] at this
    calc
     (2*π)^2*(ξ j)^2*‖𝓕 (us:R3→ℂ) ξ‖^2
      ≤ (2*π)^2*‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=
       mR (mL hle (by positivity)) (sN _)
     _=(2*π)^2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by ring
   rw[← intFS Finset.univ λ j _=>hb j,← iCM];refine iCA (oF λ ξ=>?_);have hsq:∑ j:Fin 3,(ξ j)^2=‖ξ‖^2:=by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[rNA,sq_abs]
   calc
    ∑ j:Fin 3,(2*π)^2*(ξ j)^2*‖𝓕 (us:R3→ℂ) ξ‖^2
     = (2*π)^2*(∑ j:Fin 3,(ξ j)^2)*‖𝓕 (us:R3→ℂ) ξ‖^2:=by rw[fMS,Finset.sum_mul]
    _=(2*π)^2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by rw[hsq];ring
  have h2pi:(1:ℝ)≤(2*π)^2:=by have:=Real.pi_gt_three;nlinarith
  have hFnn:0≤∫ ξ:R3,‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=iN λ _=>by positivity
  nlinarith
 calc
  ∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2
   = ∑ k∈S,∫ ξ:R3,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹ *
     ((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by
    refine fSC rfl λ k _=>?_
    rw[hc k,iCM]
  _=∫ ξ:R3,∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹ *
     ((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=
    (intFS S λ k _=>h9 k).symm
  _≤∫ ξ:R3,8*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by
    refine iMo (iFS S λ k _=>h9 k) (h0.const_mul 8) λ ξ=>?_
    calc
     ∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹ *
       ((ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*‖𝓕 (us:R3→ℂ) ξ‖^2)
      ≤ ∑ k∈S,4*(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=
       fSL λ k hk=>hpt k hk ξ
     _=4*(∑ k∈S,(ψBump (((2:ℝ)^k)⁻¹ • ξ))^2)*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by rw[fMS,Finset.sum_mul]
     _≤4*2*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=
       mR (mL (vzψBump_sq_le S ξ) (by norm_num)) (by positivity)
     _=8*(‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2):=by ring
  _=8*∫ ξ:R3,‖ξ‖^2*‖𝓕 (us:R3→ℂ) ξ‖^2:=iCM _ _
  _≤8*(2*NLSCritical.energy (s.u a)):=mL h5 (by norm_num)
  _=16*NLSCritical.energy (s.u a):=by ring
set_option maxHeartbeats 4000000 in
theorem maximal_strichartz:
  let R3:=EuclideanSpace ℝ (Fin 3);let e:Fin 3→R3:=λ j=>EuclideanSpace.single j 1;let φ:R3→ℝ:=λ ξ=>Real.smoothTransition ((4-‖ξ‖^2)/3)
  let Pdy:ℤ→(R3→ℂ)→R3→ℂ:=λ k g=>fourierInv (λ ξ =>
   ((φ (((2:ℝ)^k)⁻¹ • ξ) - φ (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*fourier g ξ)
  ∃ C_M > (0:ℝ),∀ l > (0:ℝ),∀ s:Sln l,∀ a b:ℝ,-l≤a→a<b→b≤l → (∀ t∈Icc (-l) l,NLSCritical.energy (s.u t)=NLSCritical.energy (s.u 0)) → (∀ S:Finset ℤ,∀ hS:S.Nonempty,IgO (λ t =>
     S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))) (Icc a b)) ∧
    ∀ F:ℝ→R3→ℂ,(∀ t∈Icc a b,∃ Fs:SW R3 ℂ,F t=Fs) → ContinuousOn (λ p:ℝ × R3=>F p.1 p.2) (Icc a b ×ˢ univ) → IgO (λ t=>(∫ x:R3,‖F t x‖)^2) (Icc a b) →
     let G:ℝ→R3→ℂ:=λ t x=>((‖s.u t x‖^4:ℝ):ℂ)*s.u t x-F t x
     (∀ j:Fin 3,IgO (λ t=>(∫ x:R3,‖fderiv ℝ (G t) x (e j)‖^(6/5:ℝ))^(5/3:ℝ)) (Icc a b)) →
     ∀ n:ℤ,∀ S:Finset ℤ,∀ hS:S.Nonempty,(∀ k∈S,n≤k) → ((2:ℝ)^n)^3*∫ t in Icc a b,S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) ≤
      C_M*(NLSCritical.energy (s.u 0) +((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
 dsimp only
 set Pdy:ℤ→(R3→ℂ)→R3→ℂ:=λ k g=>fourierInv (λ ξ =>
  ((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*fourier g ξ)
 have hj:∀ (k:ℤ) (g:SW R3 ℂ) (x:R3),Pdy k (g:R3→ℂ) x=(qv k g:R3→ℂ) x:=by
  intro k g x;rw[z7];dsimp only [Pdy,wc]
  have xh:(λ ξ:R3=>((φBump (((2:ℝ)^k)⁻¹ • ξ) - φBump (((2:ℝ)^(k-1))⁻¹ • ξ):ℝ):ℂ)*𝓕 (g:R3→ℂ) ξ) = λ ξ:R3=>(ψBump (((2:ℝ)^k)⁻¹ • ξ):ℂ)*𝓕 (g:R3→ℂ) ξ:=by
   ext ξ;rw[ψBump_eq_diff]
  rw[xh]
 obtain ⟨C_H,hCH,hHom⟩:=wG;obtain ⟨C_R,hCR,hRet⟩:=wT;obtain ⟨C_disp,hCdisp,hDisp⟩:=zS;set h7:ℝ:=2*((∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ)+1)^(1/2:ℝ)
 have vp:0<h7:=by
  have:0≤(∫ z:R3,‖(z6:R3→ℂ) z‖^(6/5:ℝ))^(5/6:ℝ):=
   rNN (iN λ _=>rNN (nN _) _) _
  positivity
 set C_Q:ℝ:=∑ j:Fin 3,(∫ z:R3,‖(z5 j:R3→ℂ) z‖)^2;have xl:0≤C_Q:=fSN λ _ _=>sN _;set C1:ℝ:=27*h7*C_H*16;set C2:ℝ:=27*h7*C_R*200*(C_Q+1);set C3:ℝ:=27*(60*C_disp)^2*24;set C_M:ℝ:=max C1 (max C2 C3);have pv:0<C_M:=lt_of_lt_of_le (by positivity:0<C1) (lML _ _);refine ⟨C_M,pv,λ l hl s a b ha hab hb hE_cons=>?_⟩
 have h9:Icc a b ⊆ Icc (-l) l:=λ t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
 have p2:IgO (λ τ:ℝ=>q1 (-τ) (qD s τ)) (Icc a b) vl:=
  qu ((wi s).mono_set h9)
 have hq:∀ k:ℤ,ContinuousOn (λ t:ℝ=>qe k (wz s t)) (Icc a b):=by
  intro k;set J:ℝ → L2R3:=λ t=>∫ τ in Icc a t,q1 (-τ) (qD s τ)
  have uo:ContinuousOn J (Icc a b):=by
   have h1:∀ t∈Icc a b,J t=∫ τ in a..t,q1 (-τ) (qD s τ):=λ t ht=>by
    dsimp only [J];rw[iIOL ht.1,Measure.restrict_congr_set Ioc_ae_eq_Icc]
   have vj:IgO (λ τ:ℝ=>q1 (-τ) (qD s τ)) (Set.uIcc a b) vl:=by rw[uIcc_of_le hab.le];exact p2
   have hu:ContinuousOn (λ t:ℝ=>∫ τ in a..t,q1 (-τ) (qD s τ)) (Icc a b):=by
    have h2:=intervalIntegral.continuousOn_primitive_interval vj;rwa [uIcc_of_le hab.le] at h2
   exact hu.congr h1
  have heq:EqOn (λ t:ℝ=>qe k (wz s t)) (λ t:ℝ=>q1 (t-a) (qe k (wz s a))+(-cI) • q1 t (qe k (J t))) (Icc a b):=by
   intro t ht;dsimp only;have u5:=z9 s (h9 ⟨le_refl a,hab.le⟩) (h9 ht) ht.1;rw[Measure.restrict_congr_set Ioc_ae_eq_Icc] at u5;rw[u5,sub_eq_add_neg,← neg_smul,map_add,map_smul,qU,qU]
  refine ContinuousOn.congr ?_ heq
  have hc1:ContinuousOn (λ t:ℝ=>q1 (t-a) (qe k (wz s a))) (Icc a b):=
   ((qF (qe k (wz s a))).comp (cId.sub cC)).continuousOn
  have hc2:ContinuousOn (λ t:ℝ=>q1 t (qe k (J t))) (Icc a b):=by
   rw[Metric.continuousOn_iff];intro t₀ ht₀ ε hε;obtain ⟨δ₁,hδ₁,hJ_d⟩:=Metric.continuousOn_iff.mp ((qe k).continuous.comp_continuousOn uo) t₀ ht₀ (ε/2) (by linarith);obtain ⟨δ₂,hδ₂,hS_d⟩:=Metric.continuous_iff.mp (qF (qe k (J t₀))) t₀ (ε/2) (by linarith);refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,λ t ht hdt=>?_⟩;rw[dist_eq_norm]
   have h1:q1 t (qe k (J t))-q1 t₀ (qe k (J t₀)) =
     q1 t (qe k (J t)-qe k (J t₀))+(q1 t (qe k (J t₀))-q1 t₀ (qe k (J t₀))):=by
    rw[map_sub];abel
   rw[h1];have hd1:‖q1 t (qe k (J t)-qe k (J t₀))‖<ε/2:=by rw[(q1 t).norm_map];simpa [dist_eq_norm] using hJ_d t ht (lt_of_lt_of_le hdt (min_le_left _ _))
   have hd2:‖q1 t (qe k (J t₀))-q1 t₀ (qe k (J t₀))‖<ε/2:=by simpa [dist_eq_norm] using hS_d t (lt_of_lt_of_le hdt (min_le_right _ _))
   exact (nA _ _).trans_lt (by linarith)
  exact hc1.add (hc2.const_smul (-cI))
 have hf:∀ (k:ℤ) (t:ℝ),t∈Icc a b→∀ x:R3,Pdy k (s.u t) x=⟪qs k x,qe k (wz s t)⟫_ℂ:=by
  intro k t ht x;obtain ⟨us,hus⟩:=s.schwartz t (h9 ht)
  have vc:Continuous (Pdy k (s.u t)):=by
   have:Pdy k (s.u t)=(qv k us:R3→ℂ):=by ext y;rw[hus,hj k us y]
   rw[this];exact (qv k us).continuous
  have vb:Continuous (λ y:R3=>⟪qs k y,qe k (wz s t)⟫_ℂ):=
   (qw k).inner cC
  have hae:Pdy k (s.u t) =ᵐ[vl] λ y:R3=>⟪qs k y,qe k (wz s t)⟫_ℂ:=by
   have hu2:MemLp (us:R3→ℂ) 2 vl:=us.memLp 2 vl
   have vq:wz s t=q5 (us:R3→ℂ):=by
    dsimp only [q5];rw[dif_pos hu2];apply Lp.ext;filter_upwards [zW s (h9 ht),hu2.coeFn_toLp] with y h1 h2;rw[h1,hus,h2]
   have h1:=wL k us;have h2:=qB k (qe k (wz s t));rw[qH] at h2;filter_upwards [h1,h2] with y hy1 hy2;rw[hus,hj k us y,← hy1,← vq,hy2]
  exact congrFun (vc.ae_eq_iff_eq vl vb |>.mp hae) x
 have p0:∀ k:ℤ,IgO (λ t:ℝ =>
   ((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) (Icc a b) vl:=by
  intro k;obtain ⟨Mu,hMu⟩:=isCompact_Icc.exists_bound_of_continuousOn (hq k);set M0:ℝ:=max Mu 0;have xj:0≤M0:=lMR _ _;set CK:ℝ:=(∫ ξ:R3,‖wa k ξ‖^2)^(1/2:ℝ)
  have un:∀ x:R3,‖qs k x‖≤CK:=λ x=>by
   dsimp only [qs,CK];rw[LinearIsometryEquiv.norm_map]
   have hL2:‖(qp k x).toLp (qn k x)‖^2=∫ ξ:R3,‖wa k ξ‖^2:=by
    have h2:eLpNorm ((qp k x).toLp (qn k x):R3→ℂ) 2 vl = (∫⁻ ξ:R3,eR (‖wa k ξ‖^2))^(1/2:ℝ):=by
     rw[eCA (qp k x).coeFn_toLp,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2];dsimp only [qn];rw[cSmd,nM,qa,one_mul]
    rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
     show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
    rw[← eFi (wN k).norm.integrable_sq
     (oF λ _=>sN _),toR (iN λ _=>sN _)]
   have hsq:‖(qp k x).toLp (qn k x)‖=(∫ ξ:R3,‖wa k ξ‖^2)^(1/2:ℝ):=by rw[← hL2,← rRN _ 2,← rRM (nN _)];norm_num
   exact hsq.le
  have uh:ASM (λ t:ℝ =>
    ((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))
    (vl.restrict (Icc a b)):=by
   have pj:ContinuousOn (λ p:ℝ × R3=>⟪qs k p.2,qe k (wz s p.1)⟫_ℂ) (Icc a b ×ˢ univ):=
    ((qw k).comp cSnd).continuousOn.inner
     ((hq k).comp cFst.continuousOn (λ p hp=>hp.1))
   have pc:Msb (λ p:ℝ × R3 =>
     (Icc a b ×ˢ (univ:Set R3)).indicator (λ q:ℝ × R3=>eR (‖⟪qs k q.2,qe k (wz s q.1)⟫_ℂ‖^8)) p):=
    qC (mIcc.prod MeasurableSet.univ)
     (eOR.comp_continuousOn (pj.norm.pow 8))
   have x5:Msb (λ t:ℝ=>(∫⁻ y:R3,(Icc a b ×ˢ (univ:Set R3)).indicator (λ q:ℝ × R3=>eR (‖⟪qs k q.2,qe k (wz s q.1)⟫_ℂ‖^8)) (t,y)).toReal):=
    ENNReal.measurable_toReal.comp pc.lintegral_prod_right'
   have vd:(λ t:ℝ=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) =ᵐ[vl.restrict (Icc a b)] λ t:ℝ=>((2:ℝ)^k)^(-5/4:ℝ) *((∫⁻ y:R3,(Icc a b ×ˢ (univ:Set R3)).indicator (λ q:ℝ × R3=>eR (‖⟪qs k q.2,qe k (wz s q.1)⟫_ℂ‖^8)) (t,y)).toReal)^(1/4:ℝ):=by
    filter_upwards [aRM mIcc] with t ht;congr 2;obtain ⟨us,hus⟩:=s.schwartz t (h9 ht)
    have vz:Integrable (λ y:R3=>‖Pdy k (s.u t) y‖^8) vl:=by
     have heq:(λ y:R3=>‖Pdy k (s.u t) y‖^8)=λ y=>‖(qv k us:R3→ℂ) y‖^8:=by ext y;rw[hus,hj k us y]
     rw[heq];obtain ⟨C,hC⟩:=(qv k us).decay' 0 0;refine (((qv k us).memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^6)).mono' ((qv k us).continuous.norm.pow 8).aestronglyMeasurable (oF λ y=>?_);rw[rN (pNN (nN _) 8)];have h1:=hC y;rw[pow_zero,one_mul,nIF0] at h1
     have h6:‖(qv k us:R3→ℂ) y‖^6≤(max C 0)^6:=
      pLP (nN _) (h1.trans (lML _ _)) 6
     calc
      ‖(qv k us:R3→ℂ) y‖^8=‖(qv k us:R3→ℂ) y‖^6*‖(qv k us:R3→ℂ) y‖^2:=by ring
      _≤(max C 0)^6*‖(qv k us:R3→ℂ) y‖^2:=mR h6 (sN _)
    have pi:(∫⁻ y:R3,(Icc a b ×ˢ (univ:Set R3)).indicator (λ q:ℝ × R3=>eR (‖⟪qs k q.2,qe k (wz s q.1)⟫_ℂ‖^8)) (t,y)) = eR (∫ y:R3,‖Pdy k (s.u t) y‖^8):=by
     rw[eFi vz (oF λ _=>pNN (nN _) 8)];refine lC λ y=>?_;rw[iM (show (t,y)∈Icc a b ×ˢ univ from ⟨ht,mem_univ y⟩),hf k t ht y]
    rw[pi,toR (iN λ _=>pNN (nN _) 8)]
   exact (mC.mul (x5.pow_const _)).aestronglyMeasurable.congr vd.symm
  have pz:IgO (λ _:ℝ=>((2:ℝ)^k)^(-5/4:ℝ)*((CK*M0)^6*M0^2)^(1/4:ℝ)) (Icc a b) vl:=
   iOC (by rw[Real.volume_Icc];exact eNt)
  refine pz.mono' uh ?_;filter_upwards [aRM mIcc] with t ht;rw[rN (mN (by positivity) (rNN (iN λ _=>pNN (nN _) 8) _))];refine mL (rLP (iN λ _=>pNN (nN _) 8) ?_ (by norm_num)) (by positivity);have hwt:‖qe k (wz s t)‖≤M0:=(hMu t ht).trans (lML _ _)
  have vi:∫ y:R3,‖Pdy k (s.u t) y‖^2=‖qe k (wz s t)‖^2:=by
   have hae:((qe k (wz s t):L2R3):R3→ℂ) =ᵐ[vl] Pdy k (s.u t):=by
    have h1:=qB k (qe k (wz s t));rw[qH] at h1;exact h1.mono λ y hy=>by rw[hy,hf k t ht y]
   have h2:eLpNorm (qe k (wz s t):R3→ℂ) 2 vl=(∫⁻ y:R3,eR (‖Pdy k (s.u t) y‖^2))^(1/2:ℝ):=by
    rw[eCA hae,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ y=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
   have hr:Integrable (λ y:R3=>‖Pdy k (s.u t) y‖^2) vl:=
    (lpM (qe k (wz s t))).norm.integrable_sq.congr (hae.mono λ y hy=>by dsimp only;rw[hy])
   rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
    show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
   rw[← eFi hr (oF λ _=>sN _),toR (iN λ _=>sN _)]
  have pq:∀ y:R3,‖Pdy k (s.u t) y‖≤CK*M0:=λ y=>by
   rw[hf k t ht y];exact (nILN _ _).trans (mul_le_mul (un y) hwt (nN _) (by positivity))
  have hr:Integrable (λ y:R3=>‖Pdy k (s.u t) y‖^2) vl:=by
   obtain ⟨us,hus⟩:=s.schwartz t (h9 ht)
   have:(λ y:R3=>‖Pdy k (s.u t) y‖^2)=λ y=>‖(qv k us:R3→ℂ) y‖^2:=by ext y;rw[hus,hj k us y]
   rw[this];exact ((qv k us).memLp 2 vl).norm.integrable_sq
  have pm:Integrable (λ y:R3=>‖Pdy k (s.u t) y‖^8) vl:=by
   refine (hr.const_mul ((CK*M0)^6)).mono' ?_ (oF λ y=>?_)
   ·obtain ⟨us,hus⟩:=s.schwartz t (h9 ht)
    have:(λ y:R3=>‖Pdy k (s.u t) y‖^8)=λ y=>‖(qv k us:R3→ℂ) y‖^8:=by ext y;rw[hus,hj k us y]
    rw[this];exact ((qv k us).continuous.norm.pow 8).aestronglyMeasurable
   ·rw[rN (pNN (nN _) 8)]
    calc
     ‖Pdy k (s.u t) y‖^8=‖Pdy k (s.u t) y‖^6*‖Pdy k (s.u t) y‖^2:=by ring
     _≤(CK*M0)^6*‖Pdy k (s.u t) y‖^2:=
       mR (pLP (nN _) (pq y) 6) (sN _)
  calc
   ∫ y:R3,‖Pdy k (s.u t) y‖^8
    ≤ ∫ y:R3,(CK*M0)^6*‖Pdy k (s.u t) y‖^2:=
     iMo pm (hr.const_mul _) λ y=>by
      calc
       ‖Pdy k (s.u t) y‖^8=‖Pdy k (s.u t) y‖^6*‖Pdy k (s.u t) y‖^2:=by ring
       _≤(CK*M0)^6*‖Pdy k (s.u t) y‖^2:=
         mR (pLP (nN _) (pq y) 6) (sN _)
   _=(CK*M0)^6*∫ y:R3,‖Pdy k (s.u t) y‖^2:=iCM _ _
   _=(CK*M0)^6*‖qe k (wz s t)‖^2:=by rw[vi]
   _≤(CK*M0)^6*M0^2:=
     mL (pLP (nN _) hwt 2) (by positivity)
 have pa:∀ (S:Finset ℤ) (hS:S.Nonempty),IgO (λ t:ℝ =>
   S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))) (Icc a b) vl:=by
  intro S hS
  induction hS using Finset.Nonempty.cons_induction with
  | singleton k=>simpa using p0 k
  | cons k T hk hT ih =>
    have ph:(λ t:ℝ=>(Finset.cons k T hk).sup' (Finset.cons_nonempty hk) (λ j=>((2:ℝ)^j)^(-5/4:ℝ)*(∫ y:R3,‖Pdy j (s.u t) y‖^8)^(1/4:ℝ))) = λ t=>max (((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) (T.sup' hT (λ j=>((2:ℝ)^j)^(-5/4:ℝ)*(∫ y:R3,‖Pdy j (s.u t) y‖^8)^(1/4:ℝ))):=by
     ext t;exact Finset.sup'_cons hT _
    rw[ph];exact (p0 k).sup ih
 refine ⟨pa,?_⟩;intro F hF_sw hF_cont hF_L2 hG_int n S hS hSn;set G:ℝ→R3→ℂ:=λ t x=>((‖s.u t x‖^4:ℝ):ℂ)*s.u t x-F t x
 have hG_int':∀ j:Fin 3,IgO (λ τ:ℝ =>
   (∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) (Icc a b) vl:=hG_int
 have pu:Msb (uncurry (λ t x=>if t∈Icc a b then F t x else 0)):=by
  have heq:uncurry (λ t x=>if t∈Icc a b then F t x else 0) = (Icc a b ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>F p.1 p.2):=by
   ext ⟨t,x⟩;dsimp only [uncurry];by_cases ht:t∈Icc a b <;> simp[ht]
  rw[heq];exact qC (mIcc.prod MeasurableSet.univ) hF_cont
 set h8:ℝ→R3→ℂ:=λ t x=>if t∈Icc a b then F t x else 0
 have p4:∀ t:ℝ,MemLp (h8 t) 2 vl:=λ t=>by
  by_cases ht:t∈Icc a b
  ·obtain ⟨Fs,hFs⟩:=hF_sw t ht
   have:h8 t=(Fs:R3→ℂ):=by ext x;dsimp only [h8];rw[if_pos ht,hFs]
   rw[this];exact Fs.memLp 2 vl
  ·have:h8 t=0:=by ext x;dsimp only [h8];rw[if_neg ht];rfl
   rw[this];exact MemLp.zero
 have ub:∀ t:ℝ,Integrable (h8 t) vl:=λ t=>by
  by_cases ht:t∈Icc a b
  ·obtain ⟨Fs,hFs⟩:=hF_sw t ht
   have:h8 t=(Fs:R3→ℂ):=by ext x;dsimp only [h8];rw[if_pos ht,hFs]
   rw[this];exact Fs.integrable
  ·have:h8 t=0:=by ext x;dsimp only [h8];rw[if_neg ht];rfl
   rw[this];exact integrable_zero _ _ _
 set h5:ℝ→ℝ:=λ t=>∫ x:R3,‖h8 t x‖
 have ho:Msb h5:=by
  have pi:Msb (λ t:ℝ=>(∫⁻ x:R3,eR ‖h8 t x‖).toReal):=
   ENNReal.measurable_toReal.comp
    ((eOR.measurable.comp (cN.measurable.comp pu)).lintegral_prod_right')
  have heq:h5=λ t:ℝ=>(∫⁻ x:R3,eR ‖h8 t x‖).toReal:=by
   ext t;dsimp only [h5];rw[← eFi (ub t).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
  rw[heq];exact pi
 have ps:∀ t:ℝ,0≤h5 t:=λ _=>iN λ _=>nN _
 have v9:IgO h5 (Icc a b) vl:=by
  have va:IgO (λ t:ℝ=>1+(∫ x:R3,‖F t x‖)^2) (Icc a b) vl:=
   (iOC (by rw[Real.volume_Icc];exact eNt)).add hF_L2
  refine va.mono' ho.aestronglyMeasurable ?_;filter_upwards [aRM mIcc] with t ht;rw[rN (ps t)];have heq:h5 t=∫ x:R3,‖F t x‖:=by dsimp only [h5,h8];simp only[if_pos ht]
  rw[heq];nlinarith [sN ((∫ x:R3,‖F t x‖)-1)]
 have pe:SMs (λ t:ℝ=>q5 (h8 t)):=
  q8 pu p4
 have hh:∀ k:ℤ,IgO (λ τ:ℝ=>q1 (-τ) (qe k (q5 (h8 τ)))) (Icc a b) vl:=by
  intro k;set Ck:ℝ:=((2:ℝ)^k)^(3/2:ℝ)*(∫ ξ:R3,‖wc 0 ξ‖^2)^(1/2:ℝ)+1
  have ur:0<Ck:=by
   have:0≤(∫ ξ:R3,‖wc 0 ξ‖^2)^(1/2:ℝ):=rNN (iN λ _=>sN _) _
   positivity
  have hsm:ASM (λ τ:ℝ=>q1 (-τ) (qe k (q5 (h8 τ)))) (vl.restrict (Icc a b)):=
   q3 (((qe k).continuous.comp_stronglyMeasurable pe).aestronglyMeasurable)
  refine (v9.const_mul Ck).mono' hsm ?_;filter_upwards [aRM mIcc] with τ hτ;rw[(q1 (-τ)).norm_map];obtain ⟨Fs,hFs⟩:=hF_sw τ hτ;have uq:h8 τ=(Fs:R3→ℂ):=by ext x;dsimp only [h8];rw[if_pos hτ,hFs]
  have u0:‖qe k (q5 (h8 τ))‖^2≤(((2:ℝ)^k)^3*∫ ξ:R3,‖wc 0 ξ‖^2)*(h5 τ)^2:=by
   have h1:‖qe k (q5 (h8 τ))‖^2=∫ ξ:R3,‖wc k ξ*𝓕 (Fs:R3→ℂ) ξ‖^2:=by
    rw[uq];have hf2:MemLp (Fs:R3→ℂ) 2 vl:=Fs.memLp 2 vl;have ht2:q5 (Fs:R3→ℂ)=hf2.toLp (Fs:R3→ℂ):=by dsimp only [q5];rw[dif_pos hf2]
    rw[ht2,qe,qL,LinearIsometryEquiv.norm_map]
    have hL2:∀ g:L2R3,‖g‖^2=∫ ξ:R3,‖(g:R3→ℂ) ξ‖^2:=λ g=>by
     have h2:eLpNorm (g:R3→ℂ) 2 vl=(∫⁻ ξ:R3,eR (‖(g:R3→ℂ) ξ‖^2))^(1/2:ℝ):=by
      rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ ξ=>?_;rw[← eRN,eRp (nN _) (by norm_num),rP2]
     rw[lpN,← ENNReal.toReal_pow,h2,← eRnc,← eRM',
      show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,eR1']
     rw[← eFi (lpM g).norm.integrable_sq
      (oF λ _=>sN _),toR (iN λ _=>sN _)]
    rw[hL2];refine iCA ?_
    filter_upwards [wg (wc k) (qO k).aestronglyMeasurable (zi k)
     ((FT) (hf2.toLp (Fs:R3→ℂ))),qy Fs.integrable hf2] with ξ ha hb
    rw[ha,hb]
   rw[h1]
   have hFf:∀ ξ:R3,‖𝓕 (Fs:R3→ℂ) ξ‖≤h5 τ:=λ ξ=>by
    rw[Real.fourier_eq]
    calc
     ‖∫ y:R3,fC (-⟪y,ξ⟫_ℝ) • (Fs:R3→ℂ) y‖
      ≤ ∫ y:R3,‖fC (-⟪y,ξ⟫_ℝ) • (Fs:R3→ℂ) y‖:=nIL _
     _=h5 τ:=by
       dsimp only [h5];rw[uq]
       exact iCA (oF λ y=>by
        dsimp only;rw[cSmd,nM,qa,one_mul])
   have pr:Integrable (λ ξ:R3=>‖wc k ξ‖^2) vl:=
    ((qO k).memLp_of_hasCompactSupport (qN k)).norm.integrable_sq
   have v6:∫ ξ:R3,‖wc k ξ‖^2=((2:ℝ)^k)^3*∫ ξ:R3,‖wc 0 ξ‖^2:=by
    set M:ℝ:=(2:ℝ)^k;have hM:0<M:=by positivity
    have ph:(λ ξ:R3=>‖wc k ξ‖^2)=λ ξ=>‖wc 0 (M⁻¹ • ξ)‖^2:=by ext ξ;dsimp only [wc];rw[zpow_zero,inv_one,one_smul]
    rw[ph,Measure.integral_comp_smul vl (λ η:R3=>‖wc 0 η‖^2) M⁻¹,finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3),sEM]
   have xf:Integrable (λ ξ:R3=>‖wc k ξ*𝓕 (Fs:R3→ℂ) ξ‖^2) vl:=by
    refine (pr.mul_const ((h5 τ)^2)).mono' (((qO k).mul (by rw[← sFC];exact (𝓕 Fs).continuous)).norm.pow 2).aestronglyMeasurable (oF λ ξ=>?_);rw[rN (sN _),nM,mul_pow];exact mL (pLP (nN _) (hFf ξ) 2) (sN _)
   calc
    ∫ ξ:R3,‖wc k ξ*𝓕 (Fs:R3→ℂ) ξ‖^2
     ≤ ∫ ξ:R3,‖wc k ξ‖^2*(h5 τ)^2:=
      iMo xf (pr.mul_const _) λ ξ=>by
       rw[nM,mul_pow]
       exact mL (pLP (nN _) (hFf ξ) 2) (sN _)
    _=(∫ ξ:R3,‖wc k ξ‖^2)*(h5 τ)^2:=integral_mul_const _ _
    _=(((2:ℝ)^k)^3*∫ ξ:R3,‖wc 0 ξ‖^2)*(h5 τ)^2:=by rw[v6]
  have vo:(((2:ℝ)^k)^3*∫ ξ:R3,‖wc 0 ξ‖^2)≤Ck^2:=by
   have hI:0≤∫ ξ:R3,‖wc 0 ξ‖^2:=iN λ _=>sN _
   have heq:(((2:ℝ)^k)^(3/2:ℝ)*(∫ ξ:R3,‖wc 0 ξ‖^2)^(1/2:ℝ))^2 = ((2:ℝ)^k)^3*∫ ξ:R3,‖wc 0 ξ‖^2:=by
    rw[mul_pow,← rRN _ 2,← rRM (by positivity),← rRN _ 2,← rRM hI];norm_num
   rw[← heq];have h1:((2:ℝ)^k)^(3/2:ℝ)*(∫ ξ:R3,‖wc 0 ξ‖^2)^(1/2:ℝ)≤Ck:=by dsimp only [Ck];linarith
   exact pLP (by positivity) h1 2
  have hsq2:‖qe k (q5 (h8 τ))‖^2≤(Ck*h5 τ)^2:=by rw[mul_pow];exact u0.trans (mR vo (sN _))
  nlinarith [nN (qe k (q5 (h8 τ))),mN ur.le (ps τ)]
 set he:ℤ→ℝ → L2R3:=λ k τ=>qe k (qD s τ)-qe k (q5 (h8 τ))
 have hn:∀ k:ℤ,IgO (λ τ:ℝ=>q1 (-τ) (he k τ)) (Icc a b) vl:=by
  intro k
  have h1:IgO (λ τ:ℝ=>q1 (-τ) (qe k (qD s τ))) (Icc a b) vl:=by
   have heq:(λ τ:ℝ=>q1 (-τ) (qe k (qD s τ))) = λ τ=>qe k (q1 (-τ) (qD s τ)):=
    funext λ τ=>(qU k (-τ) (qD s τ)).symm
   rw[heq];exact (qe k).integrable_comp p2
  have ph:(λ τ:ℝ=>q1 (-τ) (he k τ)) = λ τ=>q1 (-τ) (qe k (qD s τ))-q1 (-τ) (qe k (q5 (h8 τ))):=
   funext λ τ=>by dsimp only [he];rw[map_sub]
  rw[ph];exact h1.sub (hh k)
 set w1:ℤ→ℝ → L2R3:=λ k t=>q1 (t-a) (qe k (wz s a));set w2:ℤ→ℝ → L2R3:=λ k t=>(-cI) • q1 t (∫ τ in Icc a t,q1 (-τ) (he k τ));set w3:ℤ→ℝ → L2R3:=λ k t=>(-cI) • q1 t (∫ τ in Icc a t,q1 (-τ) (qe k (q5 (h8 τ))))
 have u1:∀ (k:ℤ) (t:ℝ),t∈Icc a b→qe k (wz s t)=w1 k t+w2 k t+w3 k t:=by
  intro k t ht;have u5:=z9 s (h9 ⟨le_refl a,hab.le⟩) (h9 ht) ht.1;rw[Measure.restrict_congr_set Ioc_ae_eq_Icc] at u5;rw[u5,sub_eq_add_neg,← neg_smul,map_add,map_smul,qU,qU];dsimp only [w1,w2,w3];rw[add_assoc,← smul_add,← map_add];congr 2;have h1:=(hn k).mono_set (Icc_subset_Icc_right ht.2)
  have h2:=(hh k).mono_set (Icc_subset_Icc_right ht.2);rw[← integral_add h1 h2]
  have vg:IgO (λ τ:ℝ=>q1 (-τ) (qD s τ)) (Icc a t) vl:=
   p2.mono_set (Icc_subset_Icc_right ht.2)
  rw[← (qe k).integral_comp_comm vg];congr 1;refine sICF mIcc λ τ _=>?_;dsimp only [he];rw[← map_add,sub_add_cancel,qU]
 have pp:∀ k t,wS k (w1 k t)=w1 k t:=λ k t=>by
  dsimp only [w1];rw[qP,qH]
 have po:∀ k t,t∈Icc a b→wS k (w2 k t)=w2 k t:=λ k t ht=>by
  dsimp only [w2];rw[map_smul,qP,← (wS k).integral_comp_comm ((hn k).mono_set (Icc_subset_Icc_right ht.2))];congr 2;refine sICF mIcc λ τ _=>?_;rw[qP];dsimp only [he];rw[map_sub,qH,qH]
 have x9:∀ k t,t∈Icc a b→wS k (w3 k t)=w3 k t:=λ k t ht=>by
  dsimp only [w3];rw[map_smul,qP,← (wS k).integral_comp_comm ((hh k).mono_set (Icc_subset_Icc_right ht.2))];congr 2;refine sICF mIcc λ τ _=>?_;rw[qP,qH]
 set v1:ℤ→ℝ→R3→ℂ:=λ k t x=>⟪qs k x,w1 k t⟫_ℂ;set v2:ℤ→ℝ→R3→ℂ:=λ k t x=>⟪qs k x,w2 k t⟫_ℂ;set v3:ℤ→ℝ→R3→ℂ:=λ k t x=>⟪qs k x,w3 k t⟫_ℂ
 have p9:∀ k:ℤ,Msb (uncurry (v1 k)):=λ k=>by
  have hc:Continuous (uncurry (v1 k)):=
   ((qw k).comp cSnd).inner
    ((qF _).comp (cFst.sub cC))
  exact hc.measurable
 have u2:∀ k:ℤ,ContinuousOn (w2 k) (Icc a b):=λ k=>by
  set J2:ℝ → L2R3:=λ t=>∫ τ in Icc a t,q1 (-τ) (he k τ)
  have hJ2:ContinuousOn J2 (Icc a b):=by
   have h1:∀ t∈Icc a b,J2 t=∫ τ in a..t,q1 (-τ) (he k τ):=λ t ht=>by
    dsimp only [J2];rw[iIOL ht.1,Measure.restrict_congr_set Ioc_ae_eq_Icc]
   have hi:IgO (λ τ=>q1 (-τ) (he k τ)) (Set.uIcc a b) vl:=by rw[uIcc_of_le hab.le];exact hn k
   have hu:ContinuousOn (λ t:ℝ=>∫ τ in a..t,q1 (-τ) (he k τ)) (Icc a b):=by
    have h2:=intervalIntegral.continuousOn_primitive_interval hi;rwa [uIcc_of_le hab.le] at h2
   exact hu.congr h1
  have hS:ContinuousOn (λ t:ℝ=>q1 t (J2 t)) (Icc a b):=by
   rw[Metric.continuousOn_iff];intro t₀ ht₀ ε hε;obtain ⟨δ₁,hδ₁,hJ_d⟩:=Metric.continuousOn_iff.mp hJ2 t₀ ht₀ (ε/2) (by linarith);obtain ⟨δ₂,hδ₂,hS_d⟩:=Metric.continuous_iff.mp (qF (J2 t₀)) t₀ (ε/2) (by linarith);refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,λ t ht hdt=>?_⟩
   rw[dist_eq_norm,show q1 t (J2 t)-q1 t₀ (J2 t₀) =
    q1 t (J2 t-J2 t₀)+(q1 t (J2 t₀)-q1 t₀ (J2 t₀)) by rw[map_sub];abel]
   have hd1:‖q1 t (J2 t-J2 t₀)‖<ε/2:=by rw[(q1 t).norm_map];simpa [dist_eq_norm] using hJ_d t ht (lt_of_lt_of_le hdt (min_le_left _ _))
   have hd2:‖q1 t (J2 t₀)-q1 t₀ (J2 t₀)‖<ε/2:=by simpa [dist_eq_norm] using hS_d t (lt_of_lt_of_le hdt (min_le_right _ _))
   exact (nA _ _).trans_lt (by linarith)
  exact hS.const_smul (-cI)
 have p8:∀ k:ℤ,Msb (uncurry (λ t x=>if t∈Icc a b then v2 k t x else 0)):=λ k=>by
  have pj:ContinuousOn (λ p:ℝ × R3=>v2 k p.1 p.2) (Icc a b ×ˢ univ):=
   ((qw k).comp cSnd).continuousOn.inner
    ((u2 k).comp cFst.continuousOn (λ p hp=>hp.1))
  have heq:uncurry (λ t x=>if t∈Icc a b then v2 k t x else 0) = (Icc a b ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>v2 k p.1 p.2):=by
   ext ⟨t,x⟩;dsimp only [uncurry];by_cases ht:t∈Icc a b <;> simp[ht]
  rw[heq];exact qC (mIcc.prod MeasurableSet.univ) pj
 have hP1:∀ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ) ≤ eR (h7*C_H*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2):=by
  intro k _
  have hz:((2:ℝ)^k)^(-5/4:ℝ)*(h7*((2:ℝ)^k)^(1/4:ℝ)) =
    h7*((2:ℝ)^k)⁻¹:=by
   have py:(0:ℝ)<(2:ℝ)^k:=by positivity
   calc
    ((2:ℝ)^k)^(-5/4:ℝ)*(h7*((2:ℝ)^k)^(1/4:ℝ))
     = h7*(((2:ℝ)^k)^(-5/4:ℝ)*((2:ℝ)^k)^(1/4:ℝ)):=by ring
    _=h7*((2:ℝ)^k)^((-5/4:ℝ)+(1/4:ℝ)):=by rw[← Real.rpow_add py]
    _=h7*((2:ℝ)^k)⁻¹:=by rw[show (-5/4:ℝ)+(1/4:ℝ)=-1 by norm_num,Real.rpow_neg_one]
  have vm:∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v1 k t x‖^6))^(1/3:ℝ) ≤ eR (C_H*‖qe k (wz s a)‖^2):=by
   have h1:=hHom a b hab.le (q1 (-a) (qe k (wz s a))) (v1 k) (p9 k) (λ t _=>by
    have x2:q1 t (q1 (-a) (qe k (wz s a)))=w1 k t:=by dsimp only [w1];rw[ww,← sub_eq_add_neg]
    rw[x2,← pp k t];exact qB k (w1 k t))
   rwa [(q1 (-a)).norm_map] at h1
  calc
   ∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
     (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)
    ≤ ∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (eR (h7*((2:ℝ)^k)^(1/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v1 k t x‖^6))^(1/3:ℝ)):=
     sLM mIcc λ t _ =>
      mul_le_mul' le_rfl (zd k (w1 k t) (pp k t))
   _=∫⁻ t in Icc a b,eR (h7*((2:ℝ)^k)⁻¹) *
      (∫⁻ x:R3,eR (‖v1 k t x‖^6))^(1/3:ℝ):=by
     refine setLIntegral_congr_fun mIcc λ t _=>?_
     rw[← mul_assoc,← eRm (by positivity),hz]
   _=eR (h7*((2:ℝ)^k)⁻¹) *
      ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v1 k t x‖^6))^(1/3:ℝ):=
     lCM _ _ eNt
   _≤eR (h7*((2:ℝ)^k)⁻¹)*eR (C_H*‖qe k (wz s a)‖^2):=
     mul_le_mul' le_rfl vm
   _=eR (h7*C_H*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2):=by rw[← eRm (by positivity)];congr 1;ring
 have u8:∀ τ∈Icc a b,∃ Gs:SW R3 ℂ,G τ=(Gs:R3→ℂ):=λ τ hτ=>by
  obtain ⟨us,hus⟩:=s.schwartz τ (h9 hτ);obtain ⟨nl,hnl⟩:=v5 us;obtain ⟨Fs,hFs⟩:=hF_sw τ hτ;refine ⟨nl-Fs,?_⟩;ext x;dsimp only [G];change ((‖s.u τ x‖^4:ℝ):ℂ)*s.u τ x-F τ x=(nl:R3→ℂ) x-(Fs:R3→ℂ) x;rw[hus,hnl,hFs]
 set hg:ℝ→R3→ℂ:=λ τ x=>if τ∈Icc a b then G τ x else 0
 have pk:Msb (uncurry hg):=by
  have pt:ContinuousOn (uncurry s.u) (Icc a b ×ˢ univ):=
   s.smooth.continuousOn.mono (prod_mono_left h9)
  have ul:ContinuousOn (λ p:ℝ × R3=>G p.1 p.2) (Icc a b ×ˢ univ):=by
   have hnl:ContinuousOn (λ p:ℝ × R3=>((‖s.u p.1 p.2‖^4:ℝ):ℂ)*s.u p.1 p.2) (Icc a b ×ˢ univ):=
    (cOR.comp_continuousOn (pt.norm.pow 4)).mul pt
   exact hnl.sub hF_cont
  have heq:uncurry hg=(Icc a b ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>G p.1 p.2):=by ext ⟨τ,x⟩;dsimp only [uncurry,hg];by_cases hτ:τ∈Icc a b <;> simp[hτ]
  rw[heq];exact qC (mIcc.prod MeasurableSet.univ) ul
 have p3:∀ τ:ℝ,MemLp (hg τ) 2 vl:=λ τ=>by
  by_cases hτ:τ∈Icc a b
  ·obtain ⟨Gs,hGs⟩:=u8 τ hτ
   have:hg τ=(Gs:R3→ℂ):=by ext x;dsimp only [hg];rw[if_pos hτ,hGs]
   rw[this];exact Gs.memLp 2 vl
  ·have:hg τ=0:=by ext x;dsimp only [hg];rw[if_neg hτ];rfl
   rw[this];exact MemLp.zero
 have u9:SMs (λ τ:ℝ=>q5 (hg τ)):=
  q8 pk p3
 have u6:∀ k:ℤ,∀ τ∈Icc a b,he k τ=qe k (q5 (hg τ)):=λ k τ hτ=>by
  dsimp only [he];rw[← map_sub];congr 1;apply Lp.ext;have x7:((q5 (h8 τ):L2R3):R3→ℂ) =ᵐ[vl] h8 τ:=by dsimp only [q5];rw[dif_pos (p4 τ)];exact (p4 τ).coeFn_toLp
  have x6:((q5 (hg τ):L2R3):R3→ℂ) =ᵐ[vl] hg τ:=by dsimp only [q5];rw[dif_pos (p3 τ)];exact (p3 τ).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (qD s τ) (q5 (h8 τ)),zy s (h9 hτ),x7,x6]
   with x h1 h2 h3 h4
  rw[h1,Pi.sub_apply,h2,h3,h4];dsimp only [h8,hg,G];rw[if_pos hτ,if_pos hτ,Complex.ofReal_pow]
 have hP2:∀ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ) ≤ eR (h7*C_R*100*(C_Q+1)*((2:ℝ)^k)^(-3:ℤ) *∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
  intro k _
  haveI:Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
  haveI:Fact ((2:ℝ≥0∞)≠⊤):=⟨by norm_num⟩
  haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=ℂ) (p:=2) (μ:=(vl:Measure R3))
  letI:MS L2R3:=borel L2R3
  haveI:BorelSpace L2R3:=⟨rfl⟩
  set F2:ℝ→R3→ℂ:=λ τ x=>if τ∈Icc a b then ⟪qs k x,(-cI) • qe k (q5 (hg τ))⟫_ℂ else 0
  have pg:Msb (uncurry F2):=by
   have xk:Msb (λ τ:ℝ=>(-cI) • qe k (q5 (hg τ))):=
    (((qe k).continuous.const_smul (-cI)).comp_stronglyMeasurable u9).measurable
   have hs:Msb (λ p:ℝ × R3=>⟪qs k p.2,(-cI) • qe k (q5 (hg p.1))⟫_ℂ):=
    continuous_inner.measurable.comp
     (((qw k).measurable.comp mSnd).prodMk (xk.comp mFst))
   have heq:uncurry F2 = (Icc a b ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>⟪qs k p.2,(-cI) • qe k (q5 (hg p.1))⟫_ℂ):=by
    ext ⟨τ,x⟩;dsimp only [uncurry,F2];by_cases hτ:τ∈Icc a b <;> simp[hτ]
   rw[heq];exact hs.indicator (mIcc.prod MeasurableSet.univ)
  have hv:∀ τ∈Icc a b,∀ Gs:SW R3 ℂ,G τ=(Gs:R3→ℂ) → F2 τ=λ x=>(-cI)*(qv k Gs:R3→ℂ) x:=λ τ hτ Gs hGs=>by
   have u7:hg τ=(Gs:R3→ℂ):=by ext x;dsimp only [hg];rw[if_pos hτ,hGs]
   have h1:Continuous (F2 τ):=by
    have:F2 τ=λ x=>⟪qs k x,(-cI) • qe k (q5 (hg τ))⟫_ℂ:=by ext x;dsimp only [F2];rw[if_pos hτ]
    rw[this];exact (qw k).inner cC
   have h2:Continuous (λ x:R3=>(-cI)*(qv k Gs:R3→ℂ) x):=
    cC.mul (qv k Gs).continuous
   have hae:F2 τ =ᵐ[vl] λ x=>(-cI)*(qv k Gs:R3→ℂ) x:=by
    have pd:=qB k ((-cI) • qe k (q5 (hg τ)));rw[map_smul,qH] at pd;have vv:=wL k Gs;rw[← u7] at vv;filter_upwards [pd,Lp.coeFn_smul (-cI) (qe k (q5 (hg τ))),vv] with x ha hb hc;dsimp only [F2];rw[if_pos hτ,← ha,hb,Pi.smul_apply,sEM,hc]
   exact h1.ae_eq_iff_eq vl h2 |>.mp hae
  have p1:∀ τ:ℝ,MemLp (F2 τ) 2 vl:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·obtain ⟨Gs,hGs⟩:=u8 τ hτ
    rw[hv τ hτ Gs hGs];exact ((qv k Gs).memLp 2 vl).const_mul _
   ·have:F2 τ=0:=by ext x;dsimp only [F2];rw[if_neg hτ];rfl
    rw[this];exact MemLp.zero
  have pf:∀ τ∈Icc a b,q5 (F2 τ)=(-cI) • he k τ:=λ τ hτ=>by
   rw[u6 k τ hτ];have hto:q5 (F2 τ)=(p1 τ).toLp (F2 τ):=by dsimp only [q5];rw[dif_pos (p1 τ)]
   rw[hto];apply Lp.ext;have pd:=qB k ((-cI) • qe k (q5 (hg τ)));rw[map_smul,qH] at pd;filter_upwards [(p1 τ).coeFn_toLp,pd] with x ha hb;rw[ha,hb];dsimp only [F2];rw[if_pos hτ]
  have p5:Integrable (λ τ:ℝ=>‖q5 (F2 τ)‖) vl:=by
   have heq:(λ τ:ℝ=>‖q5 (F2 τ)‖)=(Icc a b).indicator (λ τ=>‖q1 (-τ) (he k τ)‖):=by
    ext τ
    by_cases hτ:τ∈Icc a b
    ·rw[iM hτ,pf τ hτ,(q1 (-τ)).norm_map,norm_smul,norm_neg,Complex.norm_I,one_mul]
    ·rw[iNM hτ]
     have h0:F2 τ=0:=by ext x;dsimp only [F2];rw[if_neg hτ];rfl
     have ht0:q5 (F2 τ)=0:=by
      dsimp only [q5];rw[dif_pos (p1 τ)];apply Lp.ext;filter_upwards [(p1 τ).coeFn_toLp,Lp.coeFn_zero ℂ 2 (vl:Measure R3)] with x ha hb;rw[ha,hb,h0]
     rw[ht0,nZ]
   rw[heq,iiIff mIcc];exact (hn k).norm
  have p6:∀ τ:ℝ,Integrable (λ x:R3=>‖F2 τ x‖^(6/5:ℝ)) vl ∧(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ) ≤
     if τ∈Icc a b then 100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ) else 0:=λ τ=>by
   by_cases hτ:τ∈Icc a b
   ·rw[if_pos hτ]
    obtain ⟨Gs,hGs⟩:=u8 τ hτ
    have vw:∀ x:R3,‖F2 τ x‖=‖(qv k Gs:R3→ℂ) x‖:=λ x=>by
     rw[hv τ hτ Gs hGs,nM,norm_neg,Complex.norm_I,one_mul]
    have hP:=v8 k Gs
    have x1:(λ x:R3=>‖F2 τ x‖^(6/5:ℝ)) = λ x=>‖𝓕⁻ (λ ξ=>wc k ξ*𝓕 (Gs:R3→ℂ) ξ) x‖^(6/5:ℝ):=by
     ext x;rw[vw x,z7]
    rw[x1];refine ⟨hP.1,?_⟩
    calc
     (∫ x:R3,‖𝓕⁻ (λ ξ=>wc k ξ*𝓕 (Gs:R3→ℂ) ξ) x‖^(6/5:ℝ))^(5/3:ℝ)
      ≤ 100*((2:ℝ)^k)^(-2:ℤ)*C_Q *
        ∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (Gs:R3→ℂ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=hP.2
     _≤100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *
        ∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
       rw[hGs]
       exact mR (mL (by linarith) (by positivity))
        (fSN λ _ _=>rNN (iN λ _=>rNN (nN _) _) _)
   ·rw[if_neg hτ]
    have h0:(λ x:R3=>‖F2 τ x‖^(6/5:ℝ))=λ _=>0:=by ext x;dsimp only [F2];rw[if_neg hτ,nZ,rZR (by norm_num)]
    rw[h0,integral_zero,rZR (by norm_num)];exact ⟨integrable_zero _ _ _,le_rfl⟩
  have hw:Integrable (λ τ:ℝ=>(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ)) vl:=by
   have va:Integrable (λ τ:ℝ=>(Icc a b).indicator (λ τ' =>
     100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (G τ') x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) τ) vl:=by
    rw[iiIff mIcc];exact (iFS Finset.univ λ j _=>hG_int' j).const_mul _
   have hsm:Msb (λ τ:ℝ=>(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ)):=by
    have pi:Msb (λ τ:ℝ=>(∫⁻ x:R3,eR (‖F2 τ x‖^(6/5:ℝ))).toReal):=
     ENNReal.measurable_toReal.comp
      ((eOR.measurable.comp ((cN.measurable.comp pg).pow_const _)).lintegral_prod_right')
    have heq:(λ τ:ℝ=>(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ)) = λ τ=>((∫⁻ x:R3,eR (‖F2 τ x‖^(6/5:ℝ))).toReal)^(5/3:ℝ):=by
     ext τ;rw[← eFi (p6 τ).1 (oF λ _=>rNN (nN _) _),toR (iN λ _=>rNN (nN _) _)]
    rw[heq];exact pi.pow_const _
   refine va.mono' hsm.aestronglyMeasurable (oF λ τ=>?_);rw[rN (rNN (iN λ _=>rNN (nN _) _) _)];have hbd:=(p6 τ).2
   by_cases hτ:τ∈Icc a b
   ·rw[iM hτ];rw[if_pos hτ] at hbd;exact hbd
   ·rw[iNM hτ];rw[if_neg hτ] at hbd;exact hbd
  set pn:ℝ→R3→ℂ:=λ t x=>if t∈Icc a b then v2 k t x else 0
  have ve:=hRet a b hab.le F2 pn pg (λ τ hτ=>by ext x;dsimp only [F2];rw[if_neg hτ];rfl)
   p1 p5 (λ τ=>(p6 τ).1) hw (p8 k) (λ t ht=>by
    have ui:q1 t (∫ τ in Icc a t,q1 (-τ) (q5 (F2 τ)))=w2 k t:=by
     dsimp only [w2]
     have h1:(∫ τ in Icc a t,q1 (-τ) (q5 (F2 τ))) = (-cI) • ∫ τ in Icc a t,q1 (-τ) (he k τ):=by
      rw[← integral_smul];refine sICF mIcc λ τ hτ=>?_;have hτab:τ∈Icc a b:=⟨hτ.1,hτ.2.trans ht.2⟩;rw[pf τ hτab,map_smul]
     rw[h1,map_smul]
    rw[ui,← po k t ht];filter_upwards [qB k (w2 k t)] with x hx;rw[hx];dsimp only [pn,v2];rw[if_pos ht])
  have hz:((2:ℝ)^k)^(-5/4:ℝ)*(h7*((2:ℝ)^k)^(1/4:ℝ)) =
    h7*((2:ℝ)^k)⁻¹:=by
   have py:(0:ℝ)<(2:ℝ)^k:=by positivity
   calc
    ((2:ℝ)^k)^(-5/4:ℝ)*(h7*((2:ℝ)^k)^(1/4:ℝ))
     = h7*(((2:ℝ)^k)^(-5/4:ℝ)*((2:ℝ)^k)^(1/4:ℝ)):=by ring
    _=h7*((2:ℝ)^k)^((-5/4:ℝ)+(1/4:ℝ)):=by rw[← Real.rpow_add py]
    _=h7*((2:ℝ)^k)⁻¹:=by rw[show (-5/4:ℝ)+(1/4:ℝ)=-1 by norm_num,Real.rpow_neg_one]
  have vn:∫ τ in Icc a b,(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ) ≤
    100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
   have v0:IgO (λ τ:ℝ=>100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) (Icc a b) vl:=
    (iFS Finset.univ λ j _=>hG_int' j).const_mul _
   calc
    ∫ τ in Icc a b,(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ)
     ≤ ∫ τ in Icc a b,100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *
       ∑ j:Fin 3,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=
      sIM hw.integrableOn v0 mIcc λ τ hτ=>by
       have h:=(p6 τ).2;rw[if_pos hτ] at h;exact h
    _=100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *
       ∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by
      rw[iCM,intFS Finset.univ λ j _=>hG_int' j]
  have xm:((2:ℝ)^k)⁻¹*((2:ℝ)^k)^(-2:ℤ)=((2:ℝ)^k)^(-3:ℤ):=by
   rw[← zpow_neg_one ((2:ℝ)^k),← zpow_add₀ (by positivity)];congr 1
  calc
   ∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
     (∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)
    ≤ ∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (eR (h7*((2:ℝ)^k)^(1/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v2 k t x‖^6))^(1/3:ℝ)):=
     sLM mIcc λ t ht =>
      mul_le_mul' le_rfl (zd k (w2 k t) (po k t ht))
   _=eR (h7*((2:ℝ)^k)⁻¹) *
      ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖pn t x‖^6))^(1/3:ℝ):=by
     rw[← lCM _ _ eNt]
     refine setLIntegral_congr_fun mIcc λ t ht=>?_
     rw[← mul_assoc,← eRm (by positivity),hz]
     congr 2;refine lC λ x=>?_
     dsimp only [pn];rw[if_pos ht]
   _≤eR (h7*((2:ℝ)^k)⁻¹) *
      eR (C_R*∫ τ in Icc a b,(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ)):=
     mul_le_mul' le_rfl ve
   _≤eR (h7*C_R*100*(C_Q+1)*((2:ℝ)^k)^(-3:ℤ) *
      ∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
     rw[← eRm (by positivity)]
     refine eRl ?_
     calc
      h7*((2:ℝ)^k)⁻¹*(C_R*∫ τ in Icc a b,(∫ x:R3,‖F2 τ x‖^(6/5:ℝ))^(5/3:ℝ))
       ≤ h7*((2:ℝ)^k)⁻¹*(C_R*(100*((2:ℝ)^k)^(-2:ℤ)*(C_Q+1) *
         ∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ))):=
        mL (mL vn hCR.le) (by positivity)
      _=h7*C_R*100*(C_Q+1)*(((2:ℝ)^k)⁻¹*((2:ℝ)^k)^(-2:ℤ)) *
         ∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=by ring
      _=_:=by rw[xm]
 have vf:∀ (k:ℤ) (t:ℝ),t∈Icc a b → eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v3 k t x‖^8))^(1/4:ℝ) ≤ eR ((60*C_disp)^2)*(qh (λ s=>eR (h5 s)) t)^(2:ℝ):=by
  intro k t ht
  haveI:Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
  haveI:Fact ((2:ℝ≥0∞)≠⊤):=⟨by norm_num⟩
  haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=ℂ) (p:=2) (μ:=(vl:Measure R3))
  letI:MS L2R3:=borel L2R3
  haveI:BorelSpace L2R3:=⟨rfl⟩
  set wk:ℝ→R3→ℂ:=λ τ x =>
   if τ∈Icc a t then ⟪qs k x,q1 (t - τ) (qe k (q5 (h8 τ)))⟫_ℂ else 0
  have p7:Msb (uncurry wk):=by
   have x4:SMs (λ τ:ℝ=>q1 (t - τ) (qe k (q5 (h8 τ)))):=by
    have uc:SMs (λ τ:ℝ=>qe k (q5 (h8 τ))):=
     (qe k).continuous.comp_stronglyMeasurable pe
    set fn:ℕ→SimpleFunc ℝ L2R3:=uc.approx
    have uk:∀ τ:ℝ,Tendsto (λ n=>fn n τ) atTop (𝓝 (qe k (q5 (h8 τ)))):=
     uc.tendsto_approx
    refine stronglyMeasurable_of_tendsto atTop (f:=λ n τ=>q1 (t - τ) (fn n τ)) (λ n=>?_) ?_
    ·
     have heq:(λ τ:ℝ=>q1 (t - τ) (fn n τ)) = λ τ=>∑ v∈(fn n).range,(fn n ⁻¹' {v}).indicator (λ τ'=>q1 (t - τ') v) τ:=by
      funext τ
      rw[Finset.sum_eq_single (fn n τ)]
      ·rw[iM (show τ∈fn n ⁻¹' {fn n τ} from Set.mem_singleton _)]
      ·intro v _ hne;rw[iNM (by simp[Ne.symm hne])]
      ·intro hnot;exact absurd (SimpleFunc.mem_range_self (fn n) τ) hnot
     rw[heq];refine Finset.stronglyMeasurable_fun_sum _ λ v _=>?_;exact ((qF v).comp (cC.sub cId)).stronglyMeasurable.indicator ((fn n).measurableSet_fiber v)
    ·exact tendsto_pi_nhds.mpr λ τ=>by
      rw[tendsto_iff_norm_sub_tendsto_zero]
      have h1:∀ n,‖q1 (t - τ) (fn n τ)-q1 (t - τ) (qe k (q5 (h8 τ)))‖ =
        ‖fn n τ - qe k (q5 (h8 τ))‖:=λ n=>by
       rw[← map_sub,(q1 (t - τ)).norm_map]
      simp_rw [h1];exact tendsto_iff_norm_sub_tendsto_zero.mp (uk τ)
   have hs:Msb (λ p:ℝ × R3=>⟪qs k p.2,q1 (t-p.1) (qe k (q5 (h8 p.1)))⟫_ℂ):=
    continuous_inner.measurable.comp
     (((qw k).measurable.comp mSnd).prodMk (x4.measurable.comp mFst))
   have heq:uncurry wk = (Icc a t ×ˢ (univ:Set R3)).indicator (λ p:ℝ × R3=>⟪qs k p.2,q1 (t-p.1) (qe k (q5 (h8 p.1)))⟫_ℂ):=by
    ext ⟨τ,x⟩;dsimp only [uncurry,wk];by_cases hτ:τ∈Icc a t <;> simp[hτ]
   rw[heq];exact hs.indicator (mIcc.prod MeasurableSet.univ)
  have uv:∀ τ∈Icc a t,∀ Fs:SW R3 ℂ,F τ=(Fs:R3→ℂ) → ∀ x:R3,wk τ x=q2 (qv k Fs) (t - τ) x:=by
   intro τ hτ Fs hFs x;have hτab:τ∈Icc a b:=⟨hτ.1,hτ.2.trans ht.2⟩;have ua:h8 τ=(Fs:R3→ℂ):=by ext y;dsimp only [h8];rw[if_pos hτab,hFs]
   have hc1:Continuous (λ y:R3=>⟪qs k y,q1 (t - τ) (qe k (q5 (h8 τ)))⟫_ℂ):=
    (qw k).inner cC
   have hc2:Continuous (q2 (qv k Fs) (t - τ)):=
    qo (qv k Fs) (t - τ)
   have hae:(λ y:R3=>⟪qs k y,q1 (t - τ) (qe k (q5 (h8 τ)))⟫_ℂ) =ᵐ[vl]
     q2 (qv k Fs) (t - τ):=by
    have ug:qe k (q5 (h8 τ))=(qv k Fs).toLp 2 vl:=by
     rw[ua];apply Lp.ext;filter_upwards [wL k Fs,SchwartzMap.coeFn_toLp (qv k Fs) 2 vl] with y h1 h2;rw[h1,h2]
    have pd:=qB k (q1 (t - τ) (qe k (q5 (h8 τ))));rw[qP,qH] at pd;filter_upwards [pd,qE (qv k Fs) (t - τ)] with y ha hb;rw[← ha,ug,hb]
   dsimp only [wk];rw[if_pos hτ];exact congrFun (hc1.ae_eq_iff_eq vl hc2 |>.mp hae) x
  have ux:∀ x:R3,eR ‖v3 k t x‖≤∫⁻ τ in Icc a b,eR ‖wk τ x‖:=by
   intro x;set Lx:L2R3 →L[ℂ] ℂ:=(innerSL ℂ (qs k x)).comp (q1 t).toContinuousLinearMap
   have x3:v3 k t x=(-cI)*∫ τ in Icc a t,wk τ x:=by
    dsimp only [v3,w3];rw[inner_smul_right];congr 1
    have uj:IgO (λ τ:ℝ=>q1 (-τ) (qe k (q5 (h8 τ)))) (Icc a t) vl:=
     (hh k).mono_set (Icc_subset_Icc_right ht.2)
    have hc:=Lx.integral_comp_comm uj;change Lx (∫ τ in Icc a t,q1 (-τ) (qe k (q5 (h8 τ))))=_;rw[← hc];refine sICF mIcc λ τ hτ=>?_;dsimp only [Lx,wk];rw[if_pos hτ];change ⟪qs k x,q1 t (q1 (-τ) (qe k (q5 (h8 τ))))⟫_ℂ=_;rw[ww,sub_eq_add_neg]
   have u3:‖v3 k t x‖≤∫ τ in Icc a t,‖wk τ x‖:=by
    rw[x3,nM,norm_neg,Complex.norm_I,one_mul];exact nIL _
   have pw:IgO (λ τ:ℝ=>‖wk τ x‖) (Icc a t) vl:=by
    have h1:IgO (λ τ:ℝ=>‖qs k x‖*‖q1 (-τ) (qe k (q5 (h8 τ)))‖) (Icc a t) vl:=
     ((hh k).mono_set (Icc_subset_Icc_right ht.2)).norm.const_mul _
    refine h1.mono' (cN.measurable.comp (p7.comp (mId.prodMk mC))).aestronglyMeasurable ?_;filter_upwards [aRM mIcc] with τ hτ;rw[rN (nN _)];dsimp only [wk];rw[if_pos hτ]
    calc
     ‖⟪qs k x,q1 (t - τ) (qe k (q5 (h8 τ)))⟫_ℂ‖
      ≤ ‖qs k x‖*‖q1 (t - τ) (qe k (q5 (h8 τ)))‖:=nILN _ _
     _=‖qs k x‖*‖q1 (-τ) (qe k (q5 (h8 τ)))‖:=by rw[(q1 (t - τ)).norm_map,(q1 (-τ)).norm_map]
   calc
    eR ‖v3 k t x‖
     ≤ eR (∫ τ in Icc a t,‖wk τ x‖):=eRl u3
    _=∫⁻ τ in Icc a t,eR ‖wk τ x‖:=
      eFi pw (oF λ _=>nN _)
    _≤∫⁻ τ in Icc a b,eR ‖wk τ x‖:=lintegral_mono_set (Icc_subset_Icc_right ht.2)
  set α:ℝ→ℝ:=λ τ=>C_disp*((2:ℝ)^k)^(5/8:ℝ)*qM k (t - τ)*h5 τ
  have v4:Msb (λ τ:ℝ=>qM k (t - τ)):=by
   unfold qM
   refine Measurable.ite (mLe (continuous_abs.measurable.comp (mC.sub mId)) mC)
    mC (mC.mul ((mC.mul
     (continuous_abs.measurable.comp (mC.sub mId))).pow_const _))
  have hα_m:Msb α:=(mC.mul v4).mul ho
  have hα_nn:∀ τ:ℝ,0≤α τ:=λ τ =>
   mN (mN (mN hCdisp.le (by positivity)) (wK k (t - τ))) (ps τ)
  have uw:∀ τ∈Icc a b,∫⁻ x:R3,eR (‖wk τ x‖^8)≤(eR (α τ))^(8:ℝ):=by
   intro τ hτ
   by_cases hτt:τ∈Icc a t
   ·obtain ⟨Fs,hFs⟩:=hF_sw τ hτ
    have x0:(λ x:R3=>eR (‖wk τ x‖^8)) = λ x=>eR (‖q2 (qv k Fs) (t - τ) x‖^8):=by
     ext x;rw[uv τ hτt Fs hFs x]
    rw[x0];have pl:∫ y:R3,‖(Fs:R3→ℂ) y‖=h5 τ:=by dsimp only [h5,h8];simp only[if_pos hτ,hFs]
    have hd:=hDisp k (t - τ) Fs;rwa [pl] at hd
   ·have h0:(λ x:R3=>eR (‖wk τ x‖^8))=λ _=>0:=by
     ext x;dsimp only [wk];rw[if_neg hτt,nZ,zero_pow (by norm_num),eRz]
    rw[h0,lintegral_zero];exact zero_le'
  have hHM:=zD hab.le p7 hα_m hα_nn uw
  have vh:(∫⁻ x:R3,eR (‖v3 k t x‖^8))^(1/4:ℝ) ≤ (∫⁻ τ in Icc a b,eR (α τ))^(2:ℝ):=by
   have h1:∫⁻ x:R3,eR (‖v3 k t x‖^8) ≤
     ∫⁻ x:R3,(∫⁻ τ in Icc a b,eR ‖wk τ x‖)^(8:ℝ):=by
    refine lM λ x=>?_
    rw[show eR (‖v3 k t x‖^8)=(eR ‖v3 k t x‖)^(8:ℝ) by
     rw[eRp (nN _) (by norm_num),
      show (8:ℝ)=(8:ℕ) by norm_num,rRN]]
    exact ENNReal.rpow_le_rpow (ux x) (by norm_num)
   calc
    (∫⁻ x:R3,eR (‖v3 k t x‖^8))^(1/4:ℝ)
     ≤ ((∫⁻ τ in Icc a b,eR (α τ))^(8:ℝ))^(1/4:ℝ):=
      ENNReal.rpow_le_rpow (h1.trans hHM) (by norm_num)
    _=(∫⁻ τ in Icc a b,eR (α τ))^(2:ℝ):=by rw[← eRM'];congr 1;norm_num
  have hα_hl:∫⁻ τ in Icc a b,eR (α τ) ≤ eR (60*C_disp*((2:ℝ)^k)^(5/8:ℝ)) *qh (λ s=>eR (h5 s)) t:=by
   have ph:∀ τ:ℝ,eR (α τ) = eR (C_disp*((2:ℝ)^k)^(5/8:ℝ)) *(eR (qM k (t - τ))*eR (h5 τ)):=λ τ=>by
    dsimp only [α];rw[mul_assoc (C_disp*((2:ℝ)^k)^(5/8:ℝ)),eRm (by positivity),eRm (wK k (t - τ))]
   simp_rw [ph];rw[lCM _ _ eNt]
   calc
    eR (C_disp*((2:ℝ)^k)^(5/8:ℝ)) *
      ∫⁻ τ in Icc a b,eR (qM k (t - τ))*eR (h5 τ)
     ≤ eR (C_disp*((2:ℝ)^k)^(5/8:ℝ)) *
      ∫⁻ τ:ℝ,eR (qM k (t - τ))*eR (h5 τ):=
      mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _≤eR (C_disp*((2:ℝ)^k)^(5/8:ℝ)) *
      (eR 60*qh (λ s=>eR (h5 s)) t):=
      mul_le_mul' le_rfl (zf k (eOR.measurable.comp ho) t)
    _=eR (60*C_disp*((2:ℝ)^k)^(5/8:ℝ)) *
      qh (λ s=>eR (h5 s)) t:=by
      rw[← mul_assoc,← eRm (by positivity)];congr 2;ring
  have pb:((2:ℝ)^k)^(-5/4:ℝ)*(60*C_disp*((2:ℝ)^k)^(5/8:ℝ))^2 = (60*C_disp)^2:=by
   have py:(0:ℝ)<(2:ℝ)^k:=by positivity
   rw[mul_pow,← rRN (((2:ℝ)^k)^(5/8:ℝ)) 2,← rRM py.le,mul_left_comm,← Real.rpow_add py];norm_num
  calc
   eR (((2:ℝ)^k)^(-5/4:ℝ)) *
     (∫⁻ x:R3,eR (‖v3 k t x‖^8))^(1/4:ℝ)
    ≤ eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (eR (60*C_disp*((2:ℝ)^k)^(5/8:ℝ)) *
       qh (λ s=>eR (h5 s)) t)^(2:ℝ):=
     mul_le_mul' le_rfl (vh.trans (ENNReal.rpow_le_rpow hα_hl (by norm_num)))
   _=(eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      eR ((60*C_disp*((2:ℝ)^k)^(5/8:ℝ))^2)) *
      (qh (λ s=>eR (h5 s)) t)^(2:ℝ):=by
     rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      eRp (by positivity) (by norm_num),rP2,← mul_assoc]
   _=eR ((60*C_disp)^2) *
      (qh (λ s=>eR (h5 s)) t)^(2:ℝ):=by
     rw[← eRm (by positivity),pb]
 have uy:∀ (z1 z2 z3:ℂ),‖z1+z2+z3‖^8≤3^8*(‖z1‖^8+‖z2‖^8+‖z3‖^8):=λ z1 z2 z3=>by
  set m:ℝ:=max ‖z1‖ (max ‖z2‖ ‖z3‖);have hm1:‖z1‖ ≤ m:=lML _ _;have hm2:‖z2‖ ≤ m:=(lML _ _).trans (lMR _ _);have hm3:‖z3‖ ≤ m:=(lMR _ _).trans (lMR _ _)
  have uz:‖z1+z2+z3‖≤3*m:=by
   have h1:=nA (z1+z2) z3;have h2:=nA z1 z2;linarith
  have hm8:m^8≤‖z1‖^8+‖z2‖^8+‖z3‖^8:=by
   have h01:0≤‖z1‖^8:=pNN (nN _) 8;have h02:0≤‖z2‖^8:=pNN (nN _) 8;have h03:0≤‖z3‖^8:=pNN (nN _) 8;rcases le_total ‖z2‖ ‖z3‖ with h23 | h32
   ·rcases le_total ‖z1‖ ‖z3‖ with h13 | h31
    ·dsimp only [m];rw[max_eq_right h23,max_eq_right h13];linarith
    ·dsimp only [m];rw[max_eq_right h23,max_eq_left h31];linarith
   ·rcases le_total ‖z1‖ ‖z2‖ with h12 | h21
    ·dsimp only [m];rw[max_eq_left h32,max_eq_right h12];linarith
    ·dsimp only [m];rw[max_eq_left h32,max_eq_left h21];linarith
  calc
   ‖z1+z2+z3‖^8≤(3*m)^8:=pLP (nN _) uz 8
   _=3^8*m^8:=mul_pow 3 m 8
   _≤3^8*(‖z1‖^8+‖z2‖^8+‖z3‖^8):=mL hm8 (by positivity)
 have ue:∀ (a1 a2 a3:ℝ≥0∞),(a1+a2+a3)^(1/4:ℝ)≤3*(a1^(1/4:ℝ)+a2^(1/4:ℝ)+a3^(1/4:ℝ)):=by
  intro a1 a2 a3;set m:ℝ≥0∞:=max a1 (max a2 a3)
  have uz:a1+a2+a3≤3*m:=by
   have h1:a1 ≤ m:=lML _ _;have h2:a2 ≤ m:=(lML _ _).trans (lMR _ _);have h3:a3 ≤ m:=(lMR _ _).trans (lMR _ _)
   calc
    a1+a2+a3 ≤ m+m+m:=add_le_add (add_le_add h1 h2) h3
    _=3*m:=by ring
  have xd:m^(1/4:ℝ)≤a1^(1/4:ℝ)+a2^(1/4:ℝ)+a3^(1/4:ℝ):=by
   rcases le_total a2 a3 with h23 | h32
   ·rcases le_total a1 a3 with h13 | h31
    ·dsimp only [m];rw[max_eq_right h23,max_eq_right h13];exact le_add_self
    ·dsimp only [m];rw[max_eq_right h23,max_eq_left h31];exact le_self_add.trans le_self_add
   ·rcases le_total a1 a2 with h12 | h21
    ·dsimp only [m];rw[max_eq_left h32,max_eq_right h12];exact le_add_self.trans le_self_add
    ·dsimp only [m];rw[max_eq_left h32,max_eq_left h21];exact le_self_add.trans le_self_add
  have x8:(3:ℝ≥0∞)^(1/4:ℝ)≤3:=by
   calc
    (3:ℝ≥0∞)^(1/4:ℝ)≤(3:ℝ≥0∞)^(1:ℝ):=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _=3:=eR1' 3
  calc
   (a1+a2+a3)^(1/4:ℝ)≤(3*m)^(1/4:ℝ):=ENNReal.rpow_le_rpow uz (by norm_num)
   _=(3:ℝ≥0∞)^(1/4:ℝ)*m^(1/4:ℝ):=ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
   _≤3*(a1^(1/4:ℝ)+a2^(1/4:ℝ)+a3^(1/4:ℝ)):=mul_le_mul' x8 xd
 have ud:∀ t∈Icc a b,eR (S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ))) ≤ eR 27*((∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +(∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) +eR ((60*C_disp)^2)*(qh (λ s=>eR (h5 s)) t)^(2:ℝ)):=by
  intro t ht;obtain ⟨k0,hk0S,hk0_eq⟩:=Finset.exists_mem_eq_sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ)*(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ));rw[hk0_eq]
  have pm:Integrable (λ y:R3=>‖Pdy k0 (s.u t) y‖^8) vl:=by
   obtain ⟨us,hus⟩:=s.schwartz t (h9 ht)
   have:(λ y:R3=>‖Pdy k0 (s.u t) y‖^8)=λ y=>‖(qv k0 us:R3→ℂ) y‖^8:=by ext y;rw[hus,hj k0 us y]
   rw[this];obtain ⟨C,hC⟩:=(qv k0 us).decay' 0 0;refine (((qv k0 us).memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^6)).mono' ((qv k0 us).continuous.norm.pow 8).aestronglyMeasurable (oF λ y=>?_);rw[rN (pNN (nN _) 8)];have h1:=hC y;rw[pow_zero,one_mul,nIF0] at h1
   calc
    ‖(qv k0 us:R3→ℂ) y‖^8=‖(qv k0 us:R3→ℂ) y‖^6*‖(qv k0 us:R3→ℂ) y‖^2:=by ring
    _≤(max C 0)^6*‖(qv k0 us:R3→ℂ) y‖^2:=
      mR (pLP (nN _) (h1.trans (lML _ _)) 6) (sN _)
  have px:(∫⁻ y:R3,eR (‖Pdy k0 (s.u t) y‖^8))^(1/4:ℝ) ≤ eR 27*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8))^(1/4:ℝ) +(∫⁻ x:R3,eR (‖v2 k0 t x‖^8))^(1/4:ℝ) +(∫⁻ x:R3,eR (‖v3 k0 t x‖^8))^(1/4:ℝ)):=by
   have hm1:Msb (λ x:R3=>eR (‖v1 k0 t x‖^8)):=
    eOR.measurable.comp ((((qw k0).inner cC).norm.pow 8).measurable)
   have hm2:Msb (λ x:R3=>eR (‖v2 k0 t x‖^8)):=
    eOR.measurable.comp ((((qw k0).inner cC).norm.pow 8).measurable)
   have pi:∫⁻ y:R3,eR (‖Pdy k0 (s.u t) y‖^8) ≤ eR (3^8)*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8)) +(∫⁻ x:R3,eR (‖v2 k0 t x‖^8)) +(∫⁻ x:R3,eR (‖v3 k0 t x‖^8))):=by
    calc
     ∫⁻ y:R3,eR (‖Pdy k0 (s.u t) y‖^8)
      ≤ ∫⁻ y:R3,eR (3^8)*(eR (‖v1 k0 t y‖^8) +
        eR (‖v2 k0 t y‖^8)+eR (‖v3 k0 t y‖^8)):=by
       refine lM λ y=>?_
       rw[hf k0 t ht y,u1 k0 t ht,inner_add_right,inner_add_right]
       rw[← eRa (pNN (nN _) 8) (pNN (nN _) 8),
        ← eRa (add_nonneg (pNN (nN _) 8) (pNN (nN _) 8))
         (pNN (nN _) 8),
        ← eRm (by positivity)]
       exact eRl (uy (v1 k0 t y) (v2 k0 t y) (v3 k0 t y))
     _=eR (3^8)*∫⁻ y:R3,(eR (‖v1 k0 t y‖^8) +
        eR (‖v2 k0 t y‖^8)+eR (‖v3 k0 t y‖^8)):=
       lCM _ _ eNt
     _=eR (3^8)*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8)) +
        (∫⁻ x:R3,eR (‖v2 k0 t x‖^8)) +
        (∫⁻ x:R3,eR (‖v3 k0 t x‖^8))):=by
       have xe:Msb (λ y:R3=>eR (‖v1 k0 t y‖^8)+eR (‖v2 k0 t y‖^8)):=
        hm1.add hm2
       rw[lintegral_add_left xe,lintegral_add_left hm1]
   have h38:(eR ((3:ℝ)^8))^(1/4:ℝ)*3=eR 27:=by
    rw[eRp (by positivity) (by norm_num),← rRN 3 8,← rRM (by norm_num),
     show ((8:ℕ):ℝ)*(1/4:ℝ)=(2:ℕ) by norm_num,
     rRN,show (3:ℝ≥0∞)=eR 3 by norm_num,
     ← eRm (by positivity)]
    norm_num
   calc
    (∫⁻ y:R3,eR (‖Pdy k0 (s.u t) y‖^8))^(1/4:ℝ)
     ≤ (eR (3^8)*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8)) +
       (∫⁻ x:R3,eR (‖v2 k0 t x‖^8)) +
       (∫⁻ x:R3,eR (‖v3 k0 t x‖^8))))^(1/4:ℝ):=
      ENNReal.rpow_le_rpow pi (by norm_num)
    _=(eR ((3:ℝ)^8))^(1/4:ℝ) *
       ((∫⁻ x:R3,eR (‖v1 k0 t x‖^8)) +
        (∫⁻ x:R3,eR (‖v2 k0 t x‖^8)) +
        (∫⁻ x:R3,eR (‖v3 k0 t x‖^8)))^(1/4:ℝ):=
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _≤(eR ((3:ℝ)^8))^(1/4:ℝ) *
       (3*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8))^(1/4:ℝ) +
        (∫⁻ x:R3,eR (‖v2 k0 t x‖^8))^(1/4:ℝ) +
        (∫⁻ x:R3,eR (‖v3 k0 t x‖^8))^(1/4:ℝ))):=
      mul_le_mul' le_rfl (ue _ _ _)
    _=eR 27*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8))^(1/4:ℝ) +
       (∫⁻ x:R3,eR (‖v2 k0 t x‖^8))^(1/4:ℝ) +
       (∫⁻ x:R3,eR (‖v3 k0 t x‖^8))^(1/4:ℝ)):=by
      rw[← mul_assoc,h38]
  rw[eRm (by positivity),← eRp (iN λ _=>pNN (nN _) 8) (by norm_num),eFi pm (oF λ _=>pNN (nN _) 8)]
  calc
   eR (((2:ℝ)^k0)^(-5/4:ℝ))*(∫⁻ y:R3,eR (‖Pdy k0 (s.u t) y‖^8))^(1/4:ℝ)
    ≤ eR (((2:ℝ)^k0)^(-5/4:ℝ)) *
      (eR 27*((∫⁻ x:R3,eR (‖v1 k0 t x‖^8))^(1/4:ℝ) +
       (∫⁻ x:R3,eR (‖v2 k0 t x‖^8))^(1/4:ℝ) +
       (∫⁻ x:R3,eR (‖v3 k0 t x‖^8))^(1/4:ℝ))):=
     mul_le_mul' le_rfl px
   _=eR 27*(
      eR (((2:ℝ)^k0)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v1 k0 t x‖^8))^(1/4:ℝ) +
      eR (((2:ℝ)^k0)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v2 k0 t x‖^8))^(1/4:ℝ) +
      eR (((2:ℝ)^k0)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v3 k0 t x‖^8))^(1/4:ℝ)):=by
     ring
   _≤eR 27*(
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) +
      eR ((60*C_disp)^2)*(qh (λ s=>eR (h5 s)) t)^(2:ℝ)):=by
     refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ ?_) (vf k0 t ht))
     ·exact Finset.single_le_sum (f:=λ k=>eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) (λ _ _=>zero_le') hk0S
     ·exact Finset.single_le_sum (f:=λ k=>eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) (λ _ _=>zero_le') hk0S
 have u4:∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ)≤2:=by
  have xi:∀ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ)=((8:ℝ)⁻¹)^(k-n).toNat:=λ k hk=>by
   have hkn:0≤k-n:=sub_nonneg.mpr (hSn k hk)
   have h1:((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ)=((2:ℝ)^(3:ℤ))^(-(k-n)):=by
    rw[← zpow_natCast ((2:ℝ)^n) 3,← zpow_mul,← zpow_mul,← zpow_add₀ (by norm_num),← zpow_mul];congr 1;ring
   have v7:k-n=((k-n).toNat:ℤ):=(iTN hkn).symm;rw[h1,zpow_neg]
   conv_lhs=>rw[v7]
   rw[zpow_natCast,← inv_pow,show ((2:ℝ)^(3:ℤ))=8 by norm_num]
  rw[fSC rfl xi];set T:Finset ℕ:=S.image (λ k=>(k-n).toNat)
  have xg:Set.InjOn (λ k:ℤ=>(k-n).toNat) (S:Set ℤ):=by
   intro k1 hk1 k2 hk2 heq;have h1:0≤k1-n:=sub_nonneg.mpr (hSn k1 hk1);have h2:0≤k2-n:=sub_nonneg.mpr (hSn k2 hk2)
   have:((k1-n).toNat:ℤ)=((k2-n).toNat:ℤ):=congrArg Nat.cast heq
   rw[iTN h1,iTN h2] at this;omega
  rw[← Finset.sum_image (f:=λ m:ℕ=>((8:ℝ)⁻¹)^m) xg];set N:ℕ:=T.sup id+1
  have xb:T ⊆ Finset.range N:=λ m hm =>
   Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm))
  calc
   ∑ m∈T,((8:ℝ)⁻¹)^m
    ≤ ∑ m∈Finset.range N,((8:ℝ)⁻¹)^m:=
     fSLS xb (λ _ _ _=>by positivity)
   _=(1-((8:ℝ)⁻¹)^N)/(1-(8:ℝ)⁻¹):=by
     rw[geom_sum_eq (by norm_num)]
     have hne:(8:ℝ)⁻¹ - 1≠0:=by norm_num
     have hne':(1:ℝ)-(8:ℝ)⁻¹≠0:=by norm_num
     field_simp [hne,hne'];ring
   _≤1/(1-(8:ℝ)⁻¹):=dLD (by linarith [pNN (by positivity:(0:ℝ)≤(8:ℝ)⁻¹) N]) (by norm_num)
   _≤2:=by norm_num
 have xa:0≤∫ t in Icc a b,S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)):=by
  refine sIN mIcc λ t _=>?_;obtain ⟨k0,hk0⟩:=hS;exact le_trans (by positivity) (Finset.le_sup' (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) hk0)
 have um:0≤C_M*(NLSCritical.energy (s.u 0) +((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
  have hE0:0≤NLSCritical.energy (s.u 0):=by
   dsimp only [NLSCritical.energy];exact iN λ y=>add_nonneg (mN (by norm_num) (fSN λ _ _=>sN _)) (mN (by norm_num) (pNN (nN _) 6))
  have hF0:0≤∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2:=sIN mIcc λ _ _=>sN _
  have hG0:0≤∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=
   fSN λ _ _=>sIN mIcc λ _ _ =>
    rNN (iN λ _=>rNN (nN _) _) _
  exact mN pv.le (add_nonneg (add_nonneg hE0 (mN (by positivity) hF0)) hG0)
 change ((2:ℝ)^n)^3*∫ t in Icc a b,S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) ≤
  C_M*(NLSCritical.energy (s.u 0) +((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ))
 rw[← eRle um,eRm (by positivity),eFi (pa S hS) (aRoM mIcc λ t _=>by
   obtain ⟨k0,hk0⟩:=hS;exact le_trans (by positivity) (Finset.le_sup' (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *(∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)) hk0))]
 have uu:∀ k:ℤ,Msb (λ t:ℝ=>eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)):=λ k =>
  mC.mul (((eOR.measurable.comp
   ((cN.measurable.comp (p9 k)).pow_const 8)).lintegral_prod_right').pow_const _)
 have ut:∀ k:ℤ,Msb (λ t:ℝ=>eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖if t∈Icc a b then v2 k t x else 0‖^8))^(1/4:ℝ)):=λ k =>
  mC.mul (((eOR.measurable.comp
   ((cN.measurable.comp (p8 k)).pow_const 8)).lintegral_prod_right').pow_const _)
 have xn:Msb (λ t:ℝ=>eR ((60*C_disp)^2) *(qh (λ s=>eR (h5 s)) t)^(2:ℝ)):=
  mC.mul ((wE _ (eOR.measurable.comp ho)).pow_const _)
 have up:∫⁻ t in Icc a b,eR ((60*C_disp)^2) *(qh (λ s=>eR (h5 s)) t)^(2:ℝ) ≤ eR ((60*C_disp)^2*24*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2):=by
  rw[lCM _ _ eNt]
  calc
   eR ((60*C_disp)^2)*∫⁻ t in Icc a b,(qh (λ s=>eR (h5 s)) t)^(2:ℝ)
    ≤ eR ((60*C_disp)^2)*∫⁻ t:ℝ,(qh (λ s=>eR (h5 s)) t)^(2:ℝ):=
     mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
   _≤eR ((60*C_disp)^2) *
      (eR 24*∫⁻ t:ℝ,(eR (h5 t))^(2:ℝ)):=
     mul_le_mul' le_rfl (vt _ (eOR.measurable.comp ho))
   _=eR ((60*C_disp)^2*24*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2):=by
     rw[← mul_assoc,← eRm (by positivity)]
     have uq:∫⁻ t:ℝ,(eR (h5 t))^(2:ℝ) =
       eR (∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2):=by
      rw[eFi hF_L2 (oF λ _=>sN _),
       ← lInd mIcc]
      refine lC λ t=>?_
      rw[eRp (ps t) (by norm_num),rP2]
      by_cases ht:t∈Icc a b
      ·rw[iM ht];dsimp only [h5,h8];simp only[if_pos ht]
      ·rw[iNM ht];dsimp only [h5,h8];simp only[if_neg ht,nZ,integral_zero];norm_num
     rw[uq,← eRm (by positivity)]
 have vu:eR (((2:ℝ)^n)^3)*(eR 27 *∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) ≤ eR (C1*NLSCritical.energy (s.u 0)):=by
  calc
   eR (((2:ℝ)^n)^3)*(eR 27 *
     ∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ))
    ≤ eR (((2:ℝ)^n)^3)*(eR 27 *
      ∑ k∈S,eR (h7*C_H*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2)):=
     mul_le_mul' le_rfl (mul_le_mul' le_rfl (fSL hP1))
   _=eR (27*h7*C_H*∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2):=by
     rw[← ENNReal.ofReal_sum_of_nonneg (λ _ _=>by positivity),
      ← eRm (by norm_num),← eRm (by positivity)]
     congr 1;rw[fMS,fMS,fMS]
     refine fSC rfl λ k _=>by ring
   _≤eR (C1*NLSCritical.energy (s.u 0)):=by
     refine eRl ?_
     have hEa:NLSCritical.energy (s.u a)=NLSCritical.energy (s.u 0):=hE_cons a (h9 ⟨le_refl a,hab.le⟩)
     have hE:=zl s (h9 ⟨le_refl a,hab.le⟩) hSn
     rw[hEa] at hE
     dsimp only [C1]
     calc
      27*h7*C_H*∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)⁻¹*‖qe k (wz s a)‖^2
       ≤ 27*h7*C_H*(16*NLSCritical.energy (s.u 0)):=mL hE (by positivity)
      _=27*h7*C_H*16*NLSCritical.energy (s.u 0):=by ring
 have vs:eR (((2:ℝ)^n)^3)*(eR 27 *∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *(∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) ≤ eR (C2*∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=by
  set IG:ℝ:=∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)
  have vk:0 ≤ IG:=fSN λ _ _=>sIN mIcc λ _ _ =>
   rNN (iN λ _=>rNN (nN _) _) _
  calc
   eR (((2:ℝ)^n)^3)*(eR 27 *
     ∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ))
    ≤ eR (((2:ℝ)^n)^3)*(eR 27 *
      ∑ k∈S,eR (h7*C_R*100*(C_Q+1)*((2:ℝ)^k)^(-3:ℤ)*IG)):=
     mul_le_mul' le_rfl (mul_le_mul' le_rfl (fSL hP2))
   _=eR (27*h7*C_R*100*(C_Q+1) *
      (∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ))*IG):=by
     rw[← ENNReal.ofReal_sum_of_nonneg (λ _ _=>by positivity),
      ← eRm (by norm_num),← eRm (by positivity)]
     congr 1
     have uf:27*h7*C_R*100*(C_Q+1) *
       (∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ))*IG =
       ∑ k∈S,27*h7*C_R*100*(C_Q+1)*(((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ))*IG:=by
      calc
       27*h7*C_R*100*(C_Q+1) *
         (∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ))*IG
        = (∑ k∈S,27*h7*C_R*100*(C_Q+1)*(((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ)))*IG:=by congr 1;exact fMS S _ _
       _=_:=Finset.sum_mul S _ _
     rw[uf]
     conv_lhs=>rw[fMS,fMS]
     refine fSC rfl λ k _=>by ring
   _≤eR (C2*IG):=by
     refine eRl ?_;dsimp only [C2]
     calc
      27*h7*C_R*100*(C_Q+1)*(∑ k∈S,((2:ℝ)^n)^3*((2:ℝ)^k)^(-3:ℤ))*IG
       ≤ 27*h7*C_R*100*(C_Q+1)*2*IG:=
        mR (mL u4 (by positivity)) vk
      _=27*h7*C_R*200*(C_Q+1)*IG:=by ring
 have vr:eR (((2:ℝ)^n)^3)*(eR 27 *∫⁻ t in Icc a b,eR ((60*C_disp)^2) *(qh (λ s=>eR (h5 s)) t)^(2:ℝ)) ≤ eR (C3*(((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2)):=by
  calc
   eR (((2:ℝ)^n)^3)*(eR 27 *
     ∫⁻ t in Icc a b,eR ((60*C_disp)^2) *
      (qh (λ s=>eR (h5 s)) t)^(2:ℝ))
    ≤ eR (((2:ℝ)^n)^3)*(eR 27 *
      eR ((60*C_disp)^2*24*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2)):=
     mul_le_mul' le_rfl (mul_le_mul' le_rfl up)
   _=eR (C3*(((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2)):=by
     rw[← eRm (by norm_num),← eRm (by positivity)]
     congr 1;dsimp only [C3];ring
 calc
  eR (((2:ℝ)^n)^3) *
    ∫⁻ t in Icc a b,eR (S.sup' hS (λ k=>((2:ℝ)^k)^(-5/4:ℝ) *
     (∫ y:R3,‖Pdy k (s.u t) y‖^8)^(1/4:ℝ)))
   ≤ eR (((2:ℝ)^n)^3) *
     ∫⁻ t in Icc a b,eR 27*(
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ))*(∫⁻ x:R3,eR (‖if t∈Icc a b then v2 k t x else 0‖^8))^(1/4:ℝ)) +
      eR ((60*C_disp)^2)*(qh (λ s=>eR (h5 s)) t)^(2:ℝ)):=by
    refine mul_le_mul' le_rfl (sLM mIcc λ t ht=>?_)
    refine (ud t ht).trans_eq ?_
    congr 2;congr 1;refine fSC rfl λ k _=>?_
    congr 2;refine lC λ x=>?_;rw[if_pos ht]
  _=eR (((2:ℝ)^n)^3)*(eR 27 *
     ((∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +
      (∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) +
      ∫⁻ t in Icc a b,eR ((60*C_disp)^2) *
       (qh (λ s=>eR (h5 s)) t)^(2:ℝ))):=by
    have vy:Msb (λ t:ℝ=>∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)):=
     Finset.measurable_sum S λ k _=>uu k
    have xc:Msb (λ t:ℝ=>∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖if t∈Icc a b then v2 k t x else 0‖^8))^(1/4:ℝ)):=
     Finset.measurable_sum S λ k _=>ut k
    have vx:Msb (λ t:ℝ =>
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +
      (∑ k∈S,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
       (∫⁻ x:R3,eR (‖if t∈Icc a b then v2 k t x else 0‖^8))^(1/4:ℝ))):=
     vy.add xc
    rw[lCM _ _ eNt,
     lintegral_add_left vx,lintegral_add_left vy,
     lintegral_finset_sum S (λ k _=>uu k),
     lintegral_finset_sum S (λ k _=>ut k)]
    congr 4;refine fSC rfl λ k _=>?_
    refine setLIntegral_congr_fun mIcc λ t ht=>?_
    congr 2;refine lC λ x=>?_;rw[if_pos ht]
  _=eR (((2:ℝ)^n)^3)*(eR 27 *
     ∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖v1 k t x‖^8))^(1/4:ℝ)) +
    eR (((2:ℝ)^n)^3)*(eR 27 *
     ∑ k∈S,∫⁻ t in Icc a b,eR (((2:ℝ)^k)^(-5/4:ℝ)) *
      (∫⁻ x:R3,eR (‖v2 k t x‖^8))^(1/4:ℝ)) +
    eR (((2:ℝ)^n)^3)*(eR 27 *
     ∫⁻ t in Icc a b,eR ((60*C_disp)^2) *
      (qh (λ s=>eR (h5 s)) t)^(2:ℝ)):=by ring
  _≤eR (C1*NLSCritical.energy (s.u 0)) +
    eR (C2*∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) +
    eR (C3*(((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2)):=
    add_le_add (add_le_add vu vs) vr
  _≤eR (C_M*(NLSCritical.energy (s.u 0) +
     ((2:ℝ)^n)^3*(∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) +
     ∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ))):=by
    have hE0:0≤NLSCritical.energy (s.u 0):=by
     dsimp only [NLSCritical.energy]
     exact iN λ y=>add_nonneg (mN (by norm_num) (fSN λ _ _=>sN _))
      (mN (by norm_num) (pNN (nN _) 6))
    have hF0:0≤∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2:=sIN mIcc λ _ _=>sN _
    have hG0:0≤∑ j:Fin 3,∫ t in Icc a b,(∫ x:R3,‖fderiv ℝ (G t) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ):=
     fSN λ _ _=>sIN mIcc λ _ _ =>
      rNN (iN λ _=>rNN (nN _) _) _
    rw[← eRa (by positivity) (by positivity),
     ← eRa (by positivity) (by positivity)]
    refine eRl ?_
    have h1:C1≤C_M:=lML _ _
    have h2:C2≤C_M:=(lML _ _).trans (lMR _ _)
    have h3:C3≤C_M:=(lMR _ _).trans (lMR _ _)
    have hA:C1*NLSCritical.energy (s.u 0)≤C_M*NLSCritical.energy (s.u 0):=
     mR h1 hE0
    have hB:C2*(∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)) ≤
      C_M*(∑ j:Fin 3,∫ τ in Icc a b,(∫ x:R3,‖fderiv ℝ (G τ) x (e3 j)‖^(6/5:ℝ))^(5/3:ℝ)):=
     mR h2 hG0
    have hC:C3*(((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2) ≤
      C_M*(((2:ℝ)^n)^3*∫ t in Icc a b,(∫ x:R3,‖F t x‖)^2):=
     mR h3 (mN (by positivity) hF0)
    linarith
end
end OMA.KV_LTS_H2

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.KV_LTS_H2.maximal_strichartz
