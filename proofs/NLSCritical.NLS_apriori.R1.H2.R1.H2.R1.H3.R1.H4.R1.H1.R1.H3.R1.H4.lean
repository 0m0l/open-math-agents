import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3.R1.H1`
(Killip-Visan 2012, Lemma 4.1: Finite mass and Fourier H^1 transfer for rapid frequency cascades).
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
abbrev IgO {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f:α->E) (s:Set α) (μ:Measure α:=by volume_tac):=IntegrableOn f s μ
abbrev ASM {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α->β) (μ:Measure α:=by volume_tac):=AEStronglyMeasurable f μ
abbrev SMs {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α->β):=StronglyMeasurable f
abbrev Msb {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α->β):=Measurable f
abbrev MsS {α:Type*} [MeasurableSpace α] (s:Set α):=MeasurableSet s
abbrev SW:=SchwartzMap
abbrev fC:=Real.fourierChar
abbrev sR:=starRingEnd ℂ
abbrev cI:=Complex.I
abbrev HCS {α β:Type*} [TopologicalSpace α] [Zero β] (f:α->β):=HasCompactSupport f
abbrev MS:=MeasurableSpace
abbrev fIcc {α:Type*} [Preorder α] [LocallyFiniteOrder α] (a b:α):=Finset.Icc a b
lemma cNR (x:ℝ):‖(x:ℂ)‖=‖x‖:=Complex.norm_real x
lemma cOR:Continuous ((↑):ℝ->ℂ):=Complex.continuous_ofReal
lemma eOR:Continuous eR:=ENNReal.continuous_ofReal
lemma cCE:Continuous Complex.exp:=Complex.continuous_exp
lemma cCC:Continuous (starRingEnd ℂ):=Complex.continuous_conj
lemma cfC:Continuous Real.fourierChar:=Real.continuous_fourierChar
lemma cNZ {x:ℝ}:(x:ℂ)≠0↔x≠0:=Complex.ofReal_ne_zero
lemma nCj (z:ℂ):‖starRingEnd ℂ z‖=‖z‖:=Complex.norm_conj z
lemma fCa (t:ℝ):(Real.fourierChar t:ℂ)=Complex.exp (↑(2*π*t)*Complex.I):=Real.fourierChar_apply t
lemma rN {r:ℝ} (h:0<=r):‖r‖=r:=Real.norm_of_nonneg h
lemma eRm {p q:ℝ} (hp:0<=p):eR (p*q)=eR p*eR q:=ENNReal.ofReal_mul hp
lemma eRa {p q:ℝ} (hp:0<=p) (hq:0<=q):eR (p+q)=eR p+eR q:=ENNReal.ofReal_add hp hq
lemma eRp {p x:ℝ} (hp:0<=p) (hx:0<=x):eR p^x=eR (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
lemma eRl {p q:ℝ} (h:p<=q):eR p<=eR q:=ENNReal.ofReal_le_ofReal h
lemma eRt {a:ℝ≥0∞} (h:a≠⊤):eR a.toReal=a:=ENNReal.ofReal_toReal h
lemma toR {p:ℝ} (hp:0<=p):(eR p).toReal=p:=ENNReal.toReal_ofReal hp
lemma eRz:eR 0=0:=ENNReal.ofReal_zero
lemma eR1:eR 1=1:=ENNReal.ofReal_one
lemma eRpw {p:ℝ} (hp:0<=p) (n:ℕ):eR (p^n)=eR p^n:=ENNReal.ofReal_pow hp n
lemma eRpos {p:ℝ}:0<eR p↔0<p:=ENNReal.ofReal_pos
lemma eNt {p:ℝ}:eR p≠⊤:=ENNReal.ofReal_ne_top
lemma eRN {E:Type*} [SeminormedAddCommGroup E] (x:E):eR ‖x‖=‖x‖ₑ:=ofReal_norm x
lemma rNN {x:ℝ} (hx:0<=x) (y:ℝ):0<=x^y:=Real.rpow_nonneg hx y
lemma rLP {x y z:ℝ} (hx:0<=x) (hxy:x<=y) (hz:0<=z):x^z<=y^z:=Real.rpow_le_rpow hx hxy hz
lemma rP2 (x:ℝ):x^(2:ℝ)=x^2:=Real.rpow_two x
lemma mIcc {a b:ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
lemma mIoo {a b:ℝ}:MeasurableSet (Ioo a b):=measurableSet_Ioo
lemma mIoc {a b:ℝ}:MeasurableSet (Ioc a b):=measurableSet_Ioc
lemma mIoi {a:ℝ}:MeasurableSet (Ioi a):=measurableSet_Ioi
lemma mCB {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α] {x:α} {ε:ℝ}:MeasurableSet (closedBall x ε):=measurableSet_closedBall
lemma mLe {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α->β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a<=g a}:=measurableSet_le hf hg
lemma mLt {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α->β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a<g a}:=measurableSet_lt hf hg
lemma sEM {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
lemma cSmd (z:Circle) (w:ℂ):z•w=(z:ℂ)*w:=by rw[Circle.smul_def,smul_eq_mul]
lemma mFst {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.fst α β):=measurable_fst
lemma mSnd {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (@Prod.snd α β):=measurable_snd
lemma mId {α:Type*} [MeasurableSpace α]:Measurable (@id α):=measurable_id
lemma cFst {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.fst α β):=continuous_fst
lemma cSnd {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.snd α β):=continuous_snd
lemma cId {α:Type*} [TopologicalSpace α]:Continuous (@id α):=continuous_id
lemma cN {E:Type*} [SeminormedAddCommGroup E]:Continuous (λ x:E=>‖x‖):=continuous_norm
lemma iM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∈s) (f:α->β):s.indicator f a=f a:=Set.indicator_of_mem h f
lemma iNM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∉s) (f:α->β):s.indicator f a=0:=Set.indicator_of_notMem h f
lemma oF {α:Type*} {p:α->Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma nN {E:Type*} [SeminormedAddCommGroup E] (x:E):0<=‖x‖:=norm_nonneg x
lemma nM {α:Type*} [SeminormedRing α] [NormMulClass α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma nA {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a+b‖<=‖a‖+‖b‖:=norm_add_le a b
lemma nS {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a-b‖<=‖a‖+‖b‖:=norm_sub_le a b
lemma sN (x:ℝ):0<=x^2:=sq_nonneg x
lemma mR {a b c:ℝ} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma mL {a b c:ℝ} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
lemma pLP {a b:ℝ} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma dZR {E:Type*} [SeminormedAddCommGroup E] (a:E):dist a 0=‖a‖:=dist_zero_right a
lemma iCA {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:α->E} (h:f=ᵐ[μ] g):∫ x,f x ∂μ=∫ x,g x ∂μ:=integral_congr_ae h
lemma iInd {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f:α->E}:∫ a,s.indicator f a ∂μ=∫ a in s,f a ∂μ:=integral_indicator hs
lemma iiIff {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {f:α->E} (hs:MeasurableSet s):Integrable (s.indicator f) μ↔IntegrableOn f s μ:=integrable_indicator_iff hs
lemma iMN {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α->ℝ} (hf:0≤ᵐ[μ] f) (hg:Integrable g μ) (h:f≤ᵐ[μ] g):∫ x,f x ∂μ<=∫ x,g x ∂μ:=integral_mono_of_nonneg hf hg h
lemma eFi {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α->ℝ} (h1:Integrable f μ) (h2:0≤ᵐ[μ] f):eR (∫ x,f x ∂μ)=∫⁻ x,eR (f x) ∂μ:=ofReal_integral_eq_lintegral_ofReal h1 h2
lemma nIL {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:α->E):‖∫ x,f x ∂μ‖<=∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm f
lemma lC {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α->ℝ≥0∞} (h:∀ x,f x=g x):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr h
lemma lM {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α->ℝ≥0∞} (h:∀ x,f x<=g x):∫⁻ x,f x ∂μ<=∫⁻ x,g x ∂μ:=lintegral_mono h
lemma lCA {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α->ℝ≥0∞} (h:f=ᵐ[μ] g):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr_ae h
lemma lInd {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s) (f:α->ℝ≥0∞):∫⁻ a,s.indicator f a ∂μ=∫⁻ a in s,f a ∂μ:=lintegral_indicator hs f
lemma lSwp {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β} [SFinite μ] [SFinite ν] {f:α->β->ℝ≥0∞} (hf:AEMeasurable (uncurry f) (μ.prod ν)):∫⁻ x,∫⁻ y,f x y ∂ν ∂μ=∫⁻ y,∫⁻ x,f x y ∂μ ∂ν:=lintegral_lintegral_swap hf
lemma cC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {b:β}:Continuous (λ _:α=>b):=continuous_const
lemma mC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {b:β}:Measurable (λ _:α=>b):=measurable_const
lemma iCM {α:Type*} [MeasurableSpace α] {μ:Measure α} {𝕜:Type*} [RCLike 𝕜] (c:𝕜) (f:α->𝕜):∫ x,c*f x ∂μ=c*∫ x,f x ∂μ:=integral_const_mul c f
lemma lCM {α:Type*} [MeasurableSpace α] {μ:Measure α} (c:ℝ≥0∞) (f:α->ℝ≥0∞) (hc:c≠⊤):∫⁻ x,c*f x ∂μ=c*∫⁻ x,f x ∂μ:=lintegral_const_mul' c f hc
lemma sLM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α->ℝ≥0∞} (hs:MeasurableSet s) (h:∀ x∈s,f x<=g x):∫⁻ x in s,f x ∂μ<=∫⁻ x in s,g x ∂μ:=setLIntegral_mono' hs h
lemma sIN {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f:α->ℝ} (hs:MeasurableSet s) (h:∀ x∈s,0<=f x):0<=∫ x in s,f x ∂μ:=setIntegral_nonneg hs h
lemma sIM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α->ℝ} (hf:IntegrableOn f s μ) (hg:IntegrableOn g s μ) (hs:MeasurableSet s) (h:∀ x∈s,f x<=g x):∫ x in s,f x ∂μ<=∫ x in s,g x ∂μ:=setIntegral_mono_on hf hg hs h
lemma aRM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s):∀ᵐ x ∂μ.restrict s,x∈s:=ae_restrict_mem hs
lemma iOC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {C:E} (hs:μ s≠⊤):IntegrableOn (λ _:α=>C) s μ:=integrableOn_const hs
lemma eLpR {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {f:α->E} {p:ℝ≥0∞} {μ:Measure α} (hp0:p≠0) (hp:p≠⊤):eLpNorm f p μ=(∫⁻ a,‖f a‖ₑ^p.toReal ∂μ)^(1/p.toReal):=eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
lemma mN {a b:ℝ} (ha:0<=a) (hb:0<=b):0<=a*b:=mul_nonneg ha hb
lemma nZ {E:Type*} [SeminormedAddCommGroup E]:‖(0:E)‖=0:=norm_zero
lemma rSqN (x:ℝ):0<=√x:=Real.sqrt_nonneg x
lemma rSqS {x:ℝ} (hx:0<=x):√(x^2)=x:=Real.sqrt_sq hx
lemma rSqL {x y:ℝ} (h:x<=y):√x<=√y:=Real.sqrt_le_sqrt h
lemma rSqM {x:ℝ} (hx:0<=x) (y:ℝ):√(x*y)=√x*√y:=Real.sqrt_mul hx y
lemma rZR {y:ℝ} (hy:y≠0):(0:ℝ)^y=0:=Real.zero_rpow hy
lemma rNA (x:ℝ):‖x‖=|x|:=Real.norm_eq_abs x
lemma lML {α:Type*} [LinearOrder α] (a b:α):a <= max a b:=le_max_left a b
lemma lMR {α:Type*} [LinearOrder α] (a b:α):b <= max a b:=le_max_right a b
lemma fSC {ι M:Type*} [AddCommMonoid M] {s₁ s₂:Finset ι} {f g:ι->M} (h:s₁=s₂) (hfg:∀ x∈s₂,f x=g x):∑ x∈s₁,f x=∑ x∈s₂,g x:=Finset.sum_congr h hfg
lemma fSL {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f g:ι->N} {s:Finset ι} (h:∀ i∈s,f i<=g i):∑ i∈s,f i<=∑ i∈s,g i:=Finset.sum_le_sum h
lemma fMS {ι R:Type*} [NonUnitalNonAssocSemiring R] (s:Finset ι) (f:ι->R) (a:R):a*∑ i∈s,f i=∑ i∈s,a*f i:=Finset.mul_sum s f a
lemma fSN {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f:ι->N} {s:Finset ι} (h:∀ i∈s,0<=f i):0<=∑ i∈s,f i:=Finset.sum_nonneg h
lemma fSZ {ι M:Type*} [AddCommMonoid M] {f:ι->M} {s:Finset ι} (h:∀ x∈s,f x=0):∑ x∈s,f x=0:=Finset.sum_eq_zero h
lemma fSA {ι M:Type*} [AddCommMonoid M] {f g:ι->M} {s:Finset ι}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=Finset.sum_add_distrib
lemma iFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} (s:Finset ι) {f:ι->α->E} (hf:∀ i∈s,Integrable (f i) μ):Integrable (λ a=>∑ i∈s,f i a) μ:=integrable_finsetSum s hf
lemma intFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} (s:Finset ι) {f:ι->α->E} (hf:∀ i∈s,Integrable (f i) μ):∫ a,∑ i∈s,f i a ∂μ=∑ i∈s,∫ a,f i a ∂μ:=integral_finsetSum s hf
lemma sICF {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f g:α->E} (h:EqOn f g s):∫ x in s,f x ∂μ=∫ x in s,g x ∂μ:=setIntegral_congr_fun hs h
lemma iMo {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α->ℝ} (hf:Integrable f μ) (hg:Integrable g μ) (h:f<=g):∫ a,f a ∂μ<=∫ a,g a ∂μ:=integral_mono hf hg h
lemma aRoM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {p:α->Prop} (hs:MeasurableSet s) (h:∀ x∈s,p x):∀ᵐ x ∂μ.restrict s,p x:=ae_restrict_of_forall_mem hs h
lemma nILN {𝕜 E:Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y:E):‖@inner 𝕜 E _ x y‖<=‖x‖*‖y‖:=norm_inner_le_norm x y
lemma cCjR (r:ℝ):starRingEnd ℂ (r:ℂ)=(r:ℂ):=Complex.conj_ofReal r
lemma cO0:((0:ℝ):ℂ)=0:=Complex.ofReal_zero
lemma mL1 {a b:ℝ} (ha:0<=a) (hb:b<=1):a*b<=a:=mul_le_of_le_one_right ha hb
lemma mL1L {a b:ℝ} (ha:0<=a) (hb:b<=1):b*a<=a:=mul_le_of_le_one_left ha hb
lemma pNN {a:ℝ} (ha:0<=a) (n:ℕ):0<=a^n:=pow_nonneg ha n
lemma sIC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s:Set α} (c:E):∫ _ in s,c ∂μ=μ.real s•c:=setIntegral_const c
lemma eRnc (x:ℝ≥0∞) (n:ℕ):x^(n:ℝ)=x^n:=ENNReal.rpow_natCast x n
lemma eR1' (x:ℝ≥0∞):x^(1:ℝ)=x:=ENNReal.rpow_one x
lemma eRM' (x:ℝ≥0∞) (y z:ℝ):x^(y*z)=(x^y)^z:=ENNReal.rpow_mul x y z
lemma rRN (x:ℝ) (n:ℕ):x^(n:ℝ)=x^n:=Real.rpow_natCast x n
lemma rRM {x:ℝ} (hx:0<=x) (y z:ℝ):x^(y*z)=(x^y)^z:=Real.rpow_mul hx y z
lemma lpA {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):AEStronglyMeasurable f μ:=Lp.aestronglyMeasurable f
lemma lpM {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):MemLp f p μ:=Lp.memLp f
lemma lpN {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p:ℝ≥0∞} {μ:Measure α} (f:Lp E p μ):‖f‖=(eLpNorm f p μ).toReal:=Lp.norm_def f
lemma dLD {a b c:ℝ} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma iA1 {a b:ℤ} (h:a<b):a+1<=b:=Int.add_one_le_of_lt h
lemma iTN {n:ℤ} (hn:0<=n):(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn
lemma sFC (f:SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ):⇑(fourier f)=fourier (⇑f):=SchwartzMap.fourier_coe f
lemma fIv {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f:V->E) (w:V):𝓕⁻ f w=∫ v,Real.fourierChar (⟪v,w⟫)•f v:=Real.fourierInv_eq f w
lemma aOP {a:ℝ} (ha:0<a):|a|=a:=abs_of_pos ha
lemma eCA {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {f g:α->E} {p:ℝ≥0∞} {μ:Measure α} (h:f=ᵐ[μ] g):eLpNorm f p μ=eLpNorm g p μ:=eLpNorm_congr_ae h
lemma pCA {ι:Type*} [Fintype ι] (p:ℝ≥0∞) (β:ι->Type*) [∀ i,TopologicalSpace (β i)] (i:ι):Continuous (λ f:PiLp p β=>f i):=PiLp.continuous_apply p β i
lemma pNL {ι:Type*} [Fintype ι] {p:ℝ≥0∞} [Fact (1<=p)] {β:ι->Type*} [∀ i,SeminormedAddCommGroup (β i)] (x:PiLp p β) (i:ι):‖x i‖<=‖x‖:=PiLp.norm_apply_le x i
lemma hDI {𝕜:Type*} [NontriviallyNormedField 𝕜] (x:𝕜):HasDerivAt id 1 x:=hasDerivAt_id x
lemma nIF0 {𝕜 E F:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f:E->F} {x:E}:‖iteratedFDeriv 𝕜 0 f x‖=‖f x‖:=norm_iteratedFDeriv_zero
lemma iIOL {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:ℝ->E} {μ:Measure ℝ} {a b:ℝ} (h:a<=b):∫ x in a..b,f x ∂μ=∫ x in Ioc a b,f x ∂μ:=intervalIntegral.integral_of_le h
lemma fSLS {ι M:Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {s₁ s₂:Finset ι} {f:ι->M} (h:s₁⊆s₂) (hf:∀ i∈s₂,i∉s₁->0<=f i):∑ i∈s₁,f i<=∑ i∈s₂,f i:=Finset.sum_le_sum_of_subset_of_nonneg h hf
lemma tDOM {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:ℕ->α->E} {f:α->E} (bound:α->ℝ) (hF:∀ n,AEStronglyMeasurable (F n) μ) (hb:Integrable bound μ) (hbd:∀ n,∀ᵐ a ∂μ,‖F n a‖<=bound a) (hlim:∀ᵐ a ∂μ,Tendsto (λ n=>F n a) atTop (𝓝 (f a))):Tendsto (λ n=>∫ a,F n a ∂μ) atTop (𝓝 (∫ a,f a ∂μ)):=tendsto_integral_of_dominated_convergence bound hF hb hbd hlim
abbrev O:=ℝ
abbrev J:=EuclideanSpace ℝ (Fin 3)
abbrev V:=ℂ
abbrev W:=Fin 3
abbrev B:=@Filter.Eventually.of_forall
abbrev P:=@norm_nonneg
abbrev H:=@continuous_const
abbrev Q:=@sq_nonneg
abbrev _root_.SchwartzMap.cn:=@SchwartzMap.continuous
abbrev _root_.ContinuousLinearMap.cn:=@ContinuousLinearMap.continuous
abbrev _root_.ContinuousLinearEquiv.cn:=@ContinuousLinearEquiv.continuous
abbrev _root_.LinearIsometryEquiv.cn:=@LinearIsometryEquiv.continuous
abbrev _root_.LinearIsometry.cn:=@LinearIsometry.continuous
abbrev _root_.ContDiff.cn:=@ContDiff.continuous
abbrev _root_.Differentiable.cn:=@Differentiable.continuous
abbrev _root_.ContinuousMap.cn:=@ContinuousMap.continuous
abbrev _root_.Continuous.cO:=@Continuous.continuousOn
abbrev _root_.ContDiffOn.cO:=@ContDiffOn.continuousOn
abbrev _root_.MeasureTheory.Integrable.iO:=@MeasureTheory.Integrable.integrableOn
abbrev _root_.MeasureTheory.StronglyMeasurable.aM:=@MeasureTheory.StronglyMeasurable.aestronglyMeasurable
abbrev _root_.Continuous.aM:=@Continuous.aestronglyMeasurable
abbrev _root_.ContinuousOn.aM:=@ContinuousOn.aestronglyMeasurable
abbrev _root_.Measurable.aM:=@Measurable.aestronglyMeasurable
abbrev _root_.AEMeasurable.aM:=@AEMeasurable.aestronglyMeasurable
abbrev _root_.MeasureTheory.Integrable.aM:=@MeasureTheory.Integrable.aestronglyMeasurable
abbrev _root_.MeasureTheory.MemLp.aM:=@MeasureTheory.MemLp.aestronglyMeasurable
abbrev _root_.Continuous.aE:=@Continuous.aemeasurable
abbrev _root_.Measurable.aE:=@Measurable.aemeasurable
abbrev _root_.MeasureTheory.AEStronglyMeasurable.aE:=@MeasureTheory.AEStronglyMeasurable.aemeasurable
abbrev _root_.Continuous.sM:=@Continuous.stronglyMeasurable
abbrev _root_.Measurable.sM:=@Measurable.stronglyMeasurable
abbrev _root_.MeasureTheory.SimpleFunc.sM:=@MeasureTheory.SimpleFunc.stronglyMeasurable
abbrev _root_.Continuous.mB:=@Continuous.measurable
abbrev _root_.MeasureTheory.StronglyMeasurable.mB:=@MeasureTheory.StronglyMeasurable.measurable
abbrev _root_.MeasureTheory.Integrable.cM:=@MeasureTheory.Integrable.const_mul
abbrev _root_.MeasureTheory.MemLp.cM:=@MeasureTheory.MemLp.const_mul
abbrev _root_.IntervalIntegrable.cM:=@IntervalIntegrable.const_mul
abbrev _root_.Filter.Tendsto.cM:=@Filter.Tendsto.const_mul
abbrev _root_.Continuous.cM:=@Continuous.const_mul
abbrev _root_.ContinuousOn.cM:=@ContinuousOn.const_mul
abbrev _root_.Measurable.cM:=@Measurable.const_mul
abbrev _root_.AEMeasurable.cM:=@AEMeasurable.const_mul
abbrev _root_.MeasureTheory.AEStronglyMeasurable.cM:=@MeasureTheory.AEStronglyMeasurable.const_mul
abbrev _root_.HasFDerivAt.cM:=@HasFDerivAt.const_mul
abbrev _root_.HasDerivAt.cM:=@HasDerivAt.const_mul
abbrev _root_.Continuous.iH:=@Continuous.integrable_of_hasCompactSupport
abbrev _root_.MeasureTheory.MemLp.cL:=@MeasureTheory.MemLp.coeFn_toLp
abbrev _root_.SchwartzMap.cL:=@SchwartzMap.coeFn_toLp
lemma P0 {p:Prop} (h:p:=by positivity):p:=h
lemma X {p:Prop} (h:p:=by positivity):p:=h
lemma U {p:Prop} (h:p:=by norm_num):p:=h
lemma L0 {p:Prop} (h:p:=by linarith):p:=h
lemma K {p:Prop} (h:p:=by linarith):p:=h
lemma Rg {p:Prop} (h:p:=by ring):p:=h
lemma A {p:Prop} (h:p:=by ring):p:=h
lemma eL {x y:ℝ≥0∞} {z:ℝ} (h:x<=y) (hz:0<=z:=by norm_num):x^z<=y^z:=ENNReal.rpow_le_rpow h hz
lemma eM (x y:ℝ≥0∞) {z:ℝ} (hz:0<=z:=by norm_num):(x*y)^z=x^z*y^z:=ENNReal.mul_rpow_of_nonneg x y hz
lemma rM {x y:ℝ} (hx:0<=x:=by positivity) (hy:0<=y:=by positivity) (z:ℝ):(x*y)^z=x^z*y^z:=Real.mul_rpow hx hy
lemma mM' {a b c d:ℝ≥0∞} (h1:a<=b) (h2:c<=d):a*c<=b*d:=mul_le_mul' h1 h2
alias lAL:=lintegral_add_left'
alias iAd:=integral_add
alias iMd:=integral_mono_ae
alias sMS:=setIntegral_mono_set
alias mMM:=mul_le_mul
alias aLL:=add_le_add
alias aNN:=add_nonneg
alias dNN:=div_nonneg
alias dLI:=div_le_iff₀
alias lDI:=le_div_iff₀
alias mPw:=mul_pow
alias zP0:=zpow_le_zpow_right₀
alias iP:=if_pos
alias D:=if_pos
alias iF:=if_neg
alias E:=if_neg
alias mK:=mul_comm
alias mZ:=mul_zero
alias C:=mul_zero
alias nU:=norm_smul
alias e:=one_mul
alias lR:=le_rfl
alias L:=le_rfl
lemma G {x:ℝ} (hx:0<=x) (y:ℝ):0<=x^y:=Real.rpow_nonneg hx y
lemma Y {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α->ℝ} (h:∀ x,0<=f x):0<=∫ x,f x ∂μ:=integral_nonneg h
lemma Z {a b c:ℝ} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
lemma F {a b c:ℝ} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma fFm {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s/\p a:=Finset.mem_filter.mp h
alias hCS:=HasCompactSupport.of_support_subset_isCompact
alias eTN:=ENNReal.toReal_ofNat
alias mAs:=mul_assoc
alias rIA:=RCLike.inner_apply
alias cRS:=Complex.real_smul
alias iMD:=inv_mul_eq_div
alias lLN:=lt_of_le_of_ne
alias fSm:=Finset.sum_mul
alias oP:=one_pos
alias iIS:=intervalIntegral.integral_symm
alias cSD:=Circle.smul_def
alias mCS:=Measure.integral_comp_smul
alias vFC:=VectorFourier.fourierIntegral_continuous
alias rP1:=Real.rpow_one
alias sFI:=SchwartzMap.fourierInv_coe
alias rFe:=Real.fourier_eq
alias sUI:=Set.uIcc_subset_Icc
alias aON:=abs_of_nonneg
alias rPA:=Real.rpow_add
alias mCb:=Metric.mem_closedBall
alias mSo:=Set.mem_setOf_eq
alias aIn:=MeasureTheory.AEStronglyMeasurable.inner
lemma cNm {α E:Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {f:α->E} (hf:Measurable f):Measurable (λ x=>‖f x‖):=continuous_norm.measurable.comp hf
lemma mBt {x:EuclideanSpace ℝ (Fin 3)} {r:ℝ}:(volume (Metric.closedBall x r))≠⊤:=measure_closedBall_lt_top.ne
alias fEf:=finrank_euclideanSpace_fin
alias iCb:=isCompact_closedBall
lemma rSp {x:ℝ} (h:0<x):0<√x:=Real.sqrt_pos.mpr h
alias sIs:=Set.Icc_subset_Icc
alias mIC:=MeasureTheory.integral_Icc_eq_integral_Ioc
alias sCS:=MeasureTheory.setIntegral_congr_set
alias iAe:=MeasureTheory.Ioc_ae_eq_Icc
lemma eFn {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {f:α->E} (hf:Integrable f μ):eR (∫ x,‖f x‖ ∂μ)=∫⁻ x,‖f x‖ₑ ∂μ:=ofReal_integral_norm_eq_lintegral_enorm hf
lemma eRli {p q:ℝ} (hq:0<=q):eR p<=eR q↔p<=q:=ENNReal.ofReal_le_ofReal_iff hq
lemma rEo {r:ℝ} (hr:0<=r):‖r‖ₑ=eR r:=Real.enorm_eq_ofReal hr
end
end OMA.CA
namespace ES
noncomputable section
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
def q2 (t:O) (ξ:J):V:=
 Complex.exp ((-(4*π^2*t*‖ξ‖^2):O)*cI)
lemma qe (t:O) (ξ:J):‖q2 t ξ‖=1:=by unfold q2;exact Complex.norm_exp_ofReal_mul_I _
lemma qx (t:O):Msb (q2 t):=by unfold q2;exact cCE.mB.comp ((cOR.mB.comp ((mC.mul (cN.mB.pow_const 2)).neg)).mul mC)
lemma qd (t:O):Continuous (q2 t):=by unfold q2;exact cCE.comp ((cOR.comp ((H.mul (cN.pow 2)).neg)).mul H)
lemma vq (ξ:J):q2 0 ξ=1:=by simp[q2]
lemma vx (t s:O) (ξ:J):q2 (t+s) ξ=q2 t ξ*q2 s ξ:=by simp only[q2,← Complex.exp_add];congr 1;push_cast;ring
lemma vs (t:O) (ξ:J):sR (q2 t ξ)=q2 (-t) ξ:=by simp only[q2,← Complex.exp_conj];congr 1;simp only[map_mul,cCjR,Complex.conj_I];push_cast;ring
lemma qs (t:O) (g:L2R3):MemLp (λ ξ=>q2 t ξ*(g:J->V) ξ) 2 vl:=by
 refine (lpM g).mono ?_ ?_
 ·exact (qx t).aM.mul (lpA g)
 ·exact B λ ξ=>by rw[nM,qe,e]
def qa (t:O):L2R3 →ₗᵢ[V] L2R3 where
 toFun g:=(qs t g).toLp (λ ξ=>q2 t ξ*(g:J->V) ξ)
 map_add' g₁ g₂:=(by apply Lp.ext;filter_upwards [(qs t (g₁+g₂)).cL,(qs t g₁).cL,(qs t g₂).cL,Lp.coeFn_add g₁ g₂,Lp.coeFn_add ((qs t g₁).toLp _) ((qs t g₂).toLp _)] with ξ f d b a h;rw[f,h,Pi.add_apply,d,b,a,Pi.add_apply,mul_add])
 map_smul' c g:=(by apply Lp.ext;filter_upwards [(qs t (c • g)).cL,(qs t g).cL,Lp.coeFn_smul c g,Lp.coeFn_smul c ((qs t g).toLp _)] with ξ f d b a;rw[f,RingHom.id_apply,a,Pi.smul_apply,d,b,Pi.smul_apply,sEM,sEM];ring)
 norm_map' g:=(by simp only[lpN,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (eCA (qs t g).cL).trans ?_;refine eLpNorm_congr_norm_ae (B λ ξ=>?_);rw[nM,qe,e])
lemma qn (t:O) (g:L2R3):(qa t g:J->V)=ᵐ[vl] λ ξ=>q2 t ξ*(g:J->V) ξ:=
 (qs t g).cL
lemma vb (g:L2R3):qa 0 g=g:=by apply Lp.ext;filter_upwards [qn 0 g] with ξ a;rw[a,vq,e]
lemma vc (t s:O) (g:L2R3):qa t (qa s g)=qa (t+s) g:=by apply Lp.ext;filter_upwards [qn t (qa s g),qn s g,qn (t+s) g] with ξ c b a;rw[c,b,a,vx,mAs]
lemma v1 (t:O) (g₁ g₂:L2R3):inner V (qa t g₁) g₂=inner V g₁ (qa (-t) g₂):=by rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [qn t g₁,qn (-t) g₂] with ξ b a;rw[b,a,rIA,rIA,map_mul,vs];ring
def q0 (t:O):L2R3 →ₗᵢ[V] L2R3:=
 ((FT).symm.toLinearIsometry.comp (qa t)).comp (FT).toLinearIsometry
lemma vC (f:L2R3):q0 0 f=f:=by simp[q0,vb]
lemma z1 (t s:O) (f:L2R3):q0 t (q0 s f)=q0 (t+s) f:=by simp[q0,vc]
lemma wf (t:O) (f g:L2R3):inner V (q0 t f) g=inner V f (q0 (-t) g):=by have b:q0 t f=(FT).symm (qa t (FT f)):=rfl;have a:q0 (-t) g=(FT).symm (qa (-t) (FT g)):=rfl;rw[b,a,← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,v1,← (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def zz (t:O) (f:J->V):J->V:=
 if h:MemLp f 2 vl then (q0 t (h.toLp f):J->V) else 0
lemma wq (t:O) {f:J->V} (hf:MemLp f 2 vl):zz t f=(q0 t (hf.toLp f):J->V):=by simp[zz,hf]
lemma zG (t:O) {f:J->V} (hf:MemLp f 2 vl):∫⁻ x,eR (‖zz t f x‖^2)=∫⁻ x,eR (‖f x‖^2):=by rw[wq t hf];have k:‖q0 t (hf.toLp f)‖=‖hf.toLp f‖:=(q0 t).norm_map _;have a:∀g:L2R3,∫⁻ x,eR (‖(g:J->V) x‖^2)=eR (‖g‖^2):=λ g=>(by have c:=lpN g;have d:eLpNorm (g:J->V) 2 vl=(∫⁻ x,eR (‖(g:J->V) x‖^2))^(1/2:O):=(by rw[eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two]);have h:eLpNorm (g:J->V) 2 vl≠⊤:=Lp.eLpNorm_ne_top g;rw[c,eRpw ENNReal.toReal_nonneg,eRt h,d,← eRnc,← eRM'];norm_num);rw[a,k,← a];refine lCA ?_;filter_upwards [hf.cL] with x b;rw[b]
lemma qb (r:O):‖(fC r:V)‖=1:=
 mem_sphere_zero_iff_norm.mp (fC r).2
lemma qD {f:J->V} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):((FT (hf2.toLp f):L2R3):J->V)=ᵐ[vl] 𝓕 f:=by
 have n:Continuous (𝓕 f):=vFC cfC (innerSL O).continuous₂ hf1;have y:∀a,‖𝓕 f a‖<=∫ x,‖f x‖:=λ a=>by
  rw[rFe]
  calc
   ‖∫ x,fC (-⟪x,a⟫_O) • f x‖
    <=∫ x,‖fC (-⟪x,a⟫_O) • f x‖:=nIL _
   _=∫ x,‖f x‖:=by
     refine iCA (B λ x=>?_)
     simp[cSD,qb]
 have N:LocallyIntegrable (λ a=>((FT (hf2.toLp f):L2R3):J->V) a-𝓕 f a) vl:=((lpM _).locallyIntegrable U).sub n.locallyIntegrable
 suffices hzero:(λ a=>((FT (hf2.toLp f):L2R3):J->V) a-𝓕 f a)=ᵐ[vl] 0 by
  filter_upwards [hzero] with a h;exact sub_eq_zero.mp h
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero N λ g hg_smth hg_supp=>?_;let d:SW J V:=(hg_supp.comp_left cO0).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth);have b:∀a,(d:J->V) a=(g a:V):=λ _=>rfl;have c:∀a,sR ((d:J->V) a)=(g a:V):=λ a=>(by rw[b,cCjR]);have S:inner V (d.toLp 2 vl) (FT (hf2.toLp f))=∫ a,g a • 𝓕 f a:=(by have r:inner V (d.toLp 2 vl) (FT (hf2.toLp f))=inner V ((𝓕⁻ d).toLp 2 vl) (hf2.toLp f):=(by have k:=(FT).symm.inner_map_map (d.toLp 2 vl) (FT (hf2.toLp f));rw[LinearIsometryEquiv.symm_apply_apply] at k;rw[← k];congr 1;exact SchwartzMap.toLp_fourierInv_eq d);rw[r,L2.inner_def];have z:∫ x,inner V (((𝓕⁻ d).toLp 2 vl:J->V) x) ((hf2.toLp f:J->V) x)=∫ x,sR (((𝓕⁻ d:SW J V):J->V) x)*f x:=(by refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ d) 2 vl,hf2.cL] with x k h2;rw[k,h2,rIA,mK]);rw[z];have h4:∀x,sR (((𝓕⁻ d:SW J V):J->V) x)=∫ a,fC (-⟪x,a⟫_O) • (g a:V):=λ x=>(by rw[sFI,fIv];rw[← integral_conj];refine iCA (B λ a=>?_);simp only[cSmd,map_mul,c];congr 1;rw[fCa,fCa,← Complex.exp_conj];congr 1;simp[real_inner_comm x a,mK,map_ofNat]);simp_rw[h4];have T:Integrable (uncurry λ x a:J=>(fC (-⟪x,a⟫_O) • (g a:V))*f x) (vl.prod vl):=(by have q:ASM (uncurry λ x a:J=>(fC (-⟪x,a⟫_O) • (g a:V))*f x) (vl.prod vl):=(by have m:Continuous (λ p:J × J=>fC (-⟪p.1,p.2⟫_O) • (g p.2:V)):=(cfC.comp (continuous_inner.neg)).smul (cOR.comp (hg_smth.cn.comp cSnd));exact m.aM.mul (hf1.aM.comp_fst));have s:Integrable (uncurry λ x a:J=>‖f x‖*‖(g a:V)‖) (vl.prod vl):=hf1.norm.mul_prod (d.integrable.norm);refine s.mono' q (B λ ⟨x,a⟩=>?_);simp[uncurry,cSD,qb,mK]);have t:∫ x,(∫ a,fC (-⟪x,a⟫_O) • (g a:V))*f x=∫ a,(g a:V)*𝓕 f a:=(by have w:∀x,(∫ a,fC (-⟪x,a⟫_O) • (g a:V))*f x=∫ a,(fC (-⟪x,a⟫_O) • (g a:V))*f x:=λ x=>(integral_mul_const _ _).symm;simp_rw[w];rw[integral_integral_swap T];refine iCA (B λ a=>?_);dsimp only;rw[rFe,← iCM];refine iCA (B λ x=>?_);simp only[cSmd];ring);rw[t];refine iCA (B λ a=>?_);dsimp only;rw[cRS]);have h3:inner V (d.toLp 2 vl) (FT (hf2.toLp f))=∫ a,g a • ((FT (hf2.toLp f):L2R3):J->V) a:=(by rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp d 2 vl] with a h;rw[h,rIA,c,cRS,mK]);have u:Integrable (λ a=>g a • ((FT (hf2.toLp f):L2R3):J->V) a) vl:=(by have k:Integrable (λ a=>(d:J->V) a*((FT (hf2.toLp f):L2R3):J->V) a) vl:=(d.memLp 2 vl).integrable_mul (lpM _);refine k.congr (B λ a=>?_);dsimp only;rw[b,cRS]);have v:Integrable (λ a=>g a • 𝓕 f a) vl:=by
  refine (d.integrable.norm.cM (∫ x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.cn.smul n).aM
  ·exact B λ a=>(by rw[nU,rNA,b,cNR,rNA,mK];exact F (y a) (abs_nonneg _))
 have M:∫ a,g a • (((FT (hf2.toLp f):L2R3):J->V) a-𝓕 f a)=(∫ a,g a • ((FT (hf2.toLp f):L2R3):J->V) a) - ∫ a,g a • 𝓕 f a:=(by simp_rw[smul_sub];exact integral_sub u v);rw[M,← h3,S,sub_self]
lemma qt {g:J->V} (hg1:Integrable g vl) (hg2:MemLp g 2 vl):(((FT).symm (hg2.toLp g):L2R3):J->V)=ᵐ[vl] 𝓕⁻ g:=by
 have n:Continuous (𝓕⁻ g):=vFC cfC (innerSL O).continuous₂.neg hg1;have y:∀x,‖𝓕⁻ g x‖<=∫ a,‖g a‖:=λ x=>(by rw[fIv];refine (nIL _).trans_eq ?_;refine iCA (B λ a=>?_);simp[cSD,qb]);have S:LocallyIntegrable (λ x=>(((FT).symm (hg2.toLp g):L2R3):J->V) x-𝓕⁻ g x) vl:=((lpM _).locallyIntegrable U).sub n.locallyIntegrable
 suffices hzero:(λ x=>(((FT).symm (hg2.toLp g):L2R3):J->V) x-𝓕⁻ g x)=ᵐ[vl] 0 by
  filter_upwards [hzero] with x k;exact sub_eq_zero.mp k
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero S λ h hh_smth hh_supp=>?_;let d:SW J V:=(hh_supp.comp_left cO0).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth);have b:∀x,(d:J->V) x=(h x:V):=λ _=>rfl;have c:∀x,sR ((d:J->V) x)=(h x:V):=λ x=>cCjR _;have T:inner V (d.toLp 2 vl) ((FT).symm (hg2.toLp g))=∫ x,h x • 𝓕⁻ g x:=(by have r:inner V (d.toLp 2 vl) ((FT).symm (hg2.toLp g))=inner V ((𝓕 d).toLp 2 vl) (hg2.toLp g):=(by have f:=(FT).inner_map_map (d.toLp 2 vl) ((FT).symm (hg2.toLp g));rw[LinearIsometryEquiv.apply_symm_apply] at f;rw[← f];congr 1;exact SchwartzMap.toLp_fourier_eq d);rw[r,L2.inner_def];have z:∫ a,inner V (((𝓕 d).toLp 2 vl:J->V) a) ((hg2.toLp g:J->V) a)=∫ a,sR (((𝓕 d:SW J V):J->V) a)*g a:=(by refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕 d) 2 vl,hg2.cL] with a f h2;rw[f,h2,rIA,mK]);rw[z];have M:∀a,sR (((𝓕 d:SW J V):J->V) a)=∫ x,fC ⟪x,a⟫_O • (h x:V):=λ a=>(by rw[sFC,rFe,← integral_conj];refine iCA (B λ x=>?_);simp only[cSmd,map_mul,c];congr 1;rw[fCa,fCa,← Complex.exp_conj];congr 1;simp[mK,map_ofNat]);simp_rw[M];have h4:Integrable (uncurry λ a x:J=>(fC ⟪x,a⟫_O • (h x:V))*g a) (vl.prod vl):=(by have q:ASM (uncurry λ a x:J=>(fC ⟪x,a⟫_O • (h x:V))*g a) (vl.prod vl):=(by have m:Continuous (λ p:J × J=>fC ⟪p.2,p.1⟫_O • (h p.2:V)):=(cfC.comp (continuous_inner.comp (cSnd.prodMk cFst))).smul (cOR.comp (hh_smth.cn.comp cSnd));exact m.aM.mul (hg1.aM.comp_fst));have s:Integrable (uncurry λ a x:J=>‖g a‖*‖(h x:V)‖) (vl.prod vl):=hg1.norm.mul_prod (d.integrable.norm);refine s.mono' q (B λ ⟨a,x⟩=>?_);simp[uncurry,cSD,qb,mK]);have t:∫ a,(∫ x,fC ⟪x,a⟫_O • (h x:V))*g a=∫ x,(h x:V)*𝓕⁻ g x:=(by have w:∀a,(∫ x,fC ⟪x,a⟫_O • (h x:V))*g a=∫ x,(fC ⟪x,a⟫_O • (h x:V))*g a:=λ a=>(integral_mul_const _ _).symm;simp_rw[w];rw[integral_integral_swap h4];refine iCA (B λ x=>?_);dsimp only;rw[fIv,← iCM];refine iCA (B λ a=>?_);simp only[cSmd,real_inner_comm a x];ring);rw[t];refine iCA (B λ x=>?_);dsimp only;rw[cRS]);have h3:inner V (d.toLp 2 vl) ((FT).symm (hg2.toLp g))=∫ x,h x • (((FT).symm (hg2.toLp g):L2R3):J->V) x:=(by rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp d 2 vl] with x k;rw[k,rIA,c,cRS,mK]);have u:Integrable (λ x=>h x • (((FT).symm (hg2.toLp g):L2R3):J->V) x) vl:=(by have f:Integrable (λ x=>(d:J->V) x*(((FT).symm (hg2.toLp g):L2R3):J->V) x) vl:=(d.memLp 2 vl).integrable_mul (lpM _);refine f.congr (B λ x=>?_);dsimp only;rw[b,cRS]);have v:Integrable (λ x=>h x • 𝓕⁻ g x) vl:=by
  refine (d.integrable.norm.cM (∫ a,‖g a‖)).mono' ?_ ?_
  ·exact (hh_smth.cn.smul n).aM
  ·exact B λ x=>(by rw[nU,rNA,b,cNR,rNA,mK];exact F (y x) (abs_nonneg _))
 have N:∫ x,h x • ((((FT).symm (hg2.toLp g):L2R3):J->V) x-𝓕⁻ g x)=(∫ x,h x • (((FT).symm (hg2.toLp g):L2R3):J->V) x) - ∫ x,h x • 𝓕⁻ g x:=(by simp_rw[smul_sub];exact integral_sub u v);rw[N,← h3,T,sub_self]
lemma zU {t:O} (ht:t≠0) {f:J->ℂ} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):(q0 t (hf2.toLp f):J->ℂ)=ᵐ[vl] λ x=>((π:ℂ)/(((4*π^2:O):ℂ)*((t:ℂ)*cI)))^((3:ℂ)/2)*∫ y:J,Complex.exp (cI*((‖x-y‖^2:O):ℂ)/((4*t:O):ℂ))*f y:=by
 have hz:((FT (hf2.toLp f):L2R3):J->ℂ)=ᵐ[vl] 𝓕 f:=qD hf1 hf2;have p0:MemLp (𝓕 f) 2 vl:=(lpM _).ae_eq hz;have h8:Continuous (𝓕 f):=vFC cfC (innerSL O).continuous₂ hf1;let b:ℕ->ℂ:=λ n=>((4*π^2:O):ℂ)*(((1/((n:O)+1):O):ℂ)+(t:ℂ)*cI);have N:∀n,0<(b n).re:=λ n=>(by dsimp only[b];rw[Complex.re_ofReal_mul];simp only[Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,C,Complex.ofReal_im,Complex.I_im,mul_one,sub_self,add_zero];positivity);have h7:∀n,4*π^2*|t|<=‖b n‖:=λ n=>by
  dsimp only[b];rw[nM,cNR,rN (by positivity:(0:O)<=4*π^2)];refine Z ?_ X
  calc
   |t|=|(((1/((n:O)+1):O):ℂ)+(t:ℂ)*cI).im|:=by simp
   _<=‖(((1/((n:O)+1):O):ℂ)+(t:ℂ)*cI)‖:=Complex.abs_im_le_norm _
 let m:ℕ->J->ℂ:=λ n a=>Complex.exp (-(b n)*((‖a‖:ℂ)^2));have h5:∀n,Continuous (m n):=λ n=>cCE.comp (H.mul ((cOR.comp cN).pow 2));have h6:∀n a,‖m n a‖<=1:=λ n a=>by
  dsimp only[m];rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have v:(-(b n)*((‖a‖:ℂ)^2)).re=-((b n).re*‖a‖^2):=by rw[← Complex.ofReal_pow,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,C,sub_zero]
  rw[v];nlinarith only[N n,Q ‖a‖]
 have hp:∀n,Integrable (m n) vl:=λ n=>(by have pc:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=J) (N n) (0:ℂ) (0:J);exact pc.congr (B λ a=>by simp[m]));let g:ℕ->J->ℂ:=λ n a=>m n a*𝓕 f a;have p8:∀a,‖𝓕 f a‖<=∫ y,‖f y‖:=λ a=>by
  rw[rFe]
  calc
   ‖∫ y,fC (-⟪y,a⟫_O) • f y‖
    <=∫ y,‖fC (-⟪y,a⟫_O) • f y‖:=nIL _
   _=∫ y,‖f y‖:=iCA (B λ y=>by
     dsimp only;rw[cSmd,nM,qb,e])
 have ph:∀n,Integrable (g n) vl:=λ n=>((hp n).norm.mul_const (∫ y,‖f y‖)).mono' ((h5 n).mul h8).aM (B λ a=>by
  dsimp only[g];rw[nM];exact Z (p8 a) (P _))
 have c:∀n,MemLp (g n) 2 vl:=λ n=>p0.mono ((h5 n).mul h8).aM (B λ a=>by
  dsimp only[g];rw[nM];exact mL1L (P _) (h6 n a))
 have ha:∀n (w:J),𝓕 (m n) w=((π:ℂ)/b n)^((3:ℂ)/2)*Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n):=λ n w=>(by have T:=fourier_gaussian_innerProductSpace (V:=J) (N n) w;have pe:Module.finrank O J=3:=fEf;rw[pe] at T;exact T);have hs:∀n (x:J),𝓕⁻ (g n) x=∫ y,𝓕 (m n) (y-x)*f y:=λ n x=>by
  have hi:Integrable (uncurry λ a y:J=>fC ⟪x,a⟫_O • (m n a*(fC (-⟪y,a⟫_O) • f y))) (vl.prod vl):=(by have pj:Continuous (λ p:J × J=>fC ⟪x,p.1⟫_O • (m n p.1*(fC (-⟪p.2,p.1⟫_O):ℂ))):=(cfC.comp (H.inner cFst)).smul (((h5 n).comp cFst).mul (continuous_subtype_val.comp (cfC.comp ((cSnd.inner cFst).neg))));have z:(uncurry λ a y:J=>fC ⟪x,a⟫_O • (m n a*(fC (-⟪y,a⟫_O) • f y)))=λ p:J × J=>(fC ⟪x,p.1⟫_O • (m n p.1*(fC (-⟪p.2,p.1⟫_O):ℂ)))*f p.2:=(by ext ⟨a,y⟩;simp[uncurry,cSD,mAs]);rw[z];refine ((hp n).norm.mul_prod hf1.norm).mono' (pj.aM.mul hf1.aM.comp_snd) (B λ ⟨a,y⟩=>by simp[cSD,qb]));rw[fIv];have pb:∀a,fC ⟪a,x⟫_O • g n a=∫ y,fC ⟪x,a⟫_O • (m n a*(fC (-⟪y,a⟫_O) • f y)):=λ a=>(by dsimp only[g];rw[real_inner_comm a x,rFe,cSmd,← iCM,← iCM];refine iCA (B λ y=>by simp only[cSmd]));simp_rw[pb];rw[integral_integral_swap hi];refine iCA (B λ y=>?_);dsimp only;rw[rFe,← integral_mul_const];refine iCA (B λ a=>?_);dsimp only;simp only[cSmd];have pd:(fC ⟪x,a⟫_O:ℂ)*(fC (-⟪y,a⟫_O):ℂ)=(fC (-⟪a,y-x⟫_O):ℂ):=(by rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm a y,real_inner_comm a x];push_cast;ring)
  calc
   (fC ⟪x,a⟫_O:ℂ)*(m n a*((fC (-⟪y,a⟫_O):ℂ)*f y))
    =((fC ⟪x,a⟫_O:ℂ)*(fC (-⟪y,a⟫_O):ℂ))*m n a*f y:=A
   _=(fC (-⟪a,y-x⟫_O):ℂ)*m n a*f y:=by rw[pd]
 set k:ℂ:=((4*π^2:O):ℂ)*((t:ℂ)*cI);have hf:k≠0:=mul_ne_zero (cNZ.mpr X) (mul_ne_zero (cNZ.mpr ht) Complex.I_ne_zero);have he:Tendsto b atTop (𝓝 k):=(by have pk:Tendsto (λ n:ℕ=>((1/((n:O)+1):O):ℂ)) atTop (𝓝 0):=(cOR.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat;have h:=(tendsto_const_nhds (x:=((4*π^2:O):ℂ))).mul (pk.add (tendsto_const_nhds (x:=(t:ℂ)*cI)));simpa[b,k] using h);have hk:(π:ℂ)/k∈Complex.slitPlane:=(by rw[Complex.mem_slitPlane_iff];right;have z:(π:ℂ)/k=((1/(4*π*t):O):ℂ)*(-cI):=(by dsimp only[k];push_cast;field_simp[cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring);rw[z];simp[pi_ne_zero,ht]);have hr:∀n (w:J),‖𝓕 (m n) w‖<=(4*π*|t|)^(-(3/2:O)):=λ n w=>by
  rw[ha n w,nM];have p5:‖Complex.exp (-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n)‖<=1:=(by rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have v:(-(π:ℂ)^2*((‖w‖:ℂ)^2)/b n).re=-(π^2*‖w‖^2*(b n).re/Complex.normSq (b n)):=(by have p4:-(π:ℂ)^2*((‖w‖:ℂ)^2)=((-(π^2*‖w‖^2):O):ℂ):=(by push_cast;ring);rw[div_eq_mul_inv,p4,Complex.re_ofReal_mul,Complex.inv_re];ring);rw[v];linarith[dNN (mN (by positivity:(0:O)<=π^2*‖w‖^2) (N n).le) (Complex.normSq_nonneg (b n))]);have p3:‖((π:ℂ)/b n)^((3:ℂ)/2)‖<=(4*π*|t|)^(-(3/2:O)):=by
   have hh:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=N n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);rw[Complex.cpow_def_of_ne_zero hh,Complex.norm_exp,
    show ((3:ℂ)/2)=((3/2:O):ℂ) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,C,sub_zero,Complex.log_re,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hh),norm_div,cNR,rN pi_pos.le,
    rpow_neg X,← inv_rpow X]
   refine rLP X ?_ U;have p7:0<‖b n‖:=lt_of_lt_of_le X (h7 n);rw[dLI p7,iMD,lDI (by positivity:(0:O)<4*π*|t|)];nlinarith only[h7 n,pi_pos,abs_pos.mpr ht]
  exact (mL1 (P _) p5).trans p3
 have hd:∀x:J,Tendsto (λ n:ℕ=>𝓕⁻ (g n) x) atTop (𝓝 (((π:ℂ)/k)^((3:ℂ)/2)*∫ y:J,Complex.exp (cI*((‖x-y‖^2:O):ℂ)/((4*t:O):ℂ))*f y)):=λ x=>by
  simp_rw[hs];rw[← iCM];refine tDOM (λ y=>(4*π*|t|)^(-(3/2:O))*‖f y‖) (λ n=>by
   have hc:Continuous (λ y:J=>𝓕 (m n) (y-x)):=(by simp_rw[ha];exact H.mul (cCE.comp ((H.mul ((cOR.comp (cId.sub H).norm).pow 2)).div_const _)));exact hc.aM.mul hf1.aM)
   (hf1.norm.cM _)
   (λ n=>B λ y=>by rw[nM];exact F (hr n (y-x)) (P _))
   (B λ y=>?_)
  have hl:Tendsto (λ n:ℕ=>((π:ℂ)/b n)^((3:ℂ)/2)) atTop (𝓝 (((π:ℂ)/k)^((3:ℂ)/2))):=(by have hx:Tendsto (λ n:ℕ=>(π:ℂ)/b n) atTop (𝓝 ((π:ℂ)/k)):=tendsto_const_nhds.div he hf;have hq:Tendsto (λ n:ℕ=>Complex.log ((π:ℂ)/b n)) atTop (𝓝 (Complex.log ((π:ℂ)/k))):=(continuousAt_clog hk).tendsto.comp hx;have d:=(cCE.tendsto _).comp (hq.mul_const ((3:ℂ)/2));have hy:(π:ℂ)/k≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) hf;rw[← Complex.cpow_def_of_ne_zero hy] at d;refine d.congr λ n=>?_;have hw:(π:ℂ)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=N n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);exact (Complex.cpow_def_of_ne_zero hw _).symm);have hv:-(π:ℂ)^2*((‖y-x‖:ℂ)^2)/k=cI*((‖x-y‖^2:O):ℂ)/((4*t:O):ℂ):=(by rw[norm_sub_rev y x];dsimp only[k];push_cast;field_simp[cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring);have hu:Tendsto (λ n:ℕ=>Complex.exp (-(π:ℂ)^2*((‖y-x‖:ℂ)^2)/b n)) atTop (𝓝 (Complex.exp (cI*((‖x-y‖^2:O):ℂ)/((4*t:O):ℂ)))):=(by rw[← hv];exact (cCE.tendsto _).comp (tendsto_const_nhds.div he hf));have hn:=hl.mul (hu.mul_const (f y));refine hn.congr λ n=>?_;rw[ha n (y-x)];ring
 have hb:Tendsto (λ n:ℕ=>(FT).symm ((c n).toLp (g n))) atTop (𝓝 (q0 t (hf2.toLp f))):=by
  change Tendsto (λ n:ℕ=>(FT).symm ((c n).toLp (g n))) atTop (𝓝 ((FT).symm (qa t (FT (hf2.toLp f)))));refine ((FT).symm.cn.tendsto _).comp ?_;rw[tendsto_iff_norm_sub_tendsto_zero];have hm:∀n:ℕ,‖(c n).toLp (g n)-qa t (FT (hf2.toLp f))‖^2=∫ a,‖(m n a-q2 t a)*𝓕 f a‖^2:=λ n=>by
   have hg:(((c n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):J->ℂ)=ᵐ[vl] λ a=>(m n a-q2 t a)*𝓕 f a:=(by filter_upwards [Lp.coeFn_sub ((c n).toLp (g n)) _,(c n).cL,qn t _,hz] with a h1 S h3 h4;rw[h1,Pi.sub_apply,S,h3,h4];dsimp only[g];ring);have ho:=(lpM ((c n).toLp (g n)-qa t (FT (hf2.toLp f)))).ae_eq hg;have S:eLpNorm (((c n).toLp (g n)-qa t (FT (hf2.toLp f)):L2R3):J->ℂ) 2 vl=(∫⁻ a,eR (‖(m n a-q2 t a)*𝓕 f a‖^2))^(1/2:O):=(by rw[eCA hg,eLpR U U];simp only[eTN];congr 1;refine lC λ a=>by rw[← eRN,eRp (P _) U,rpow_two])
   rw[lpN,← ENNReal.toReal_pow,S,← eRnc,← eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi ho.norm.integrable_sq (B λ _=>Q _),
    toR (Y λ _=>Q _)]
  have p2:Tendsto (λ n:ℕ=>∫ a,‖(m n a-q2 t a)*𝓕 f a‖^2) atTop (𝓝 0):=by
   rw[show (0:O)=∫ pl:J,(0:O) by simp]
   refine tDOM (λ a=>4*‖𝓕 f a‖^2) (λ n=>(((h5 n).sub (qd t)).mul h8).norm.pow 2 |>.aM) (p0.norm.integrable_sq.cM 4) (λ n=>B λ a=>by
    rw[rN (Q _),nM,mPw];have pg:‖m n a-q2 t a‖<=2:=(nS _ _).trans (by linarith[h6 n a,qe t a]);exact F (by nlinarith only[pg,P (m n a-q2 t a)]) (Q _))
    (B λ a=>by
     have pa:Tendsto (λ n:ℕ=>m n a) atTop (𝓝 (q2 t a)):=(by have h:=(cCE.tendsto _).comp ((he.neg).mul_const ((‖a‖:ℂ)^2));have p6:Complex.exp (-k*((‖a‖:ℂ)^2))=q2 t a:=(by unfold q2;dsimp only[k];congr 1;push_cast;ring);rw[p6] at h;exact h);simpa using ((pa.sub (tendsto_const_nhds (x:=q2 t a))).mul_const (𝓕 f a)).norm.pow 2)
  have p9:=(Real.continuous_sqrt.tendsto 0).comp p2;rw[Real.sqrt_zero] at p9;exact p9.congr λ n=>by dsimp only[Function.comp_apply];rw[← hm n,rSqS (P _)]
 have p1:TendstoInMeasure vl (λ n:ℕ=>(((FT).symm ((c n).toLp (g n)):L2R3):J->ℂ)) atTop ((q0 t (hf2.toLp f):L2R3):J->ℂ):=(by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) U U (λ n=>lpA _) (lpA _) ?_;have S:=(eOR.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hb);rw[eRz] at S;exact S.congr λ n=>(by dsimp only[Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)));obtain ⟨M,q,r⟩:=p1.exists_seq_tendsto_ae;have hj:∀ᵐ x,∀n:ℕ,(((FT).symm ((c (M n)).toLp (g (M n))):L2R3):J->ℂ) x=𝓕⁻ (g (M n)) x:=ae_all_iff.mpr λ n=>qt (ph (M n)) (c (M n));filter_upwards [r,hj] with x s u;have pf:Tendsto (λ n=>𝓕⁻ (g (M n)) x) atTop (𝓝 (((q0 t (hf2.toLp f):L2R3):J->ℂ) x)):=s.congr λ n=>u n;exact tendsto_nhds_unique pf ((hd x).comp q.tendsto_atTop)
lemma z7 {t:O} (ht:t≠0) {f:J->V} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):∀ᵐ x,‖zz t f x‖<=(4*π*|t|)^(-(3/2:O))*∫ y,‖f y‖:=by
 rw[wq t hf2];have k:=zU ht hf1 hf2;set a:V:=(π:V)/((4*π^2:O)*((t:V)*cI));have g:‖a‖=(4*π*|t|)⁻¹:=(by dsimp only[a];rw[norm_div,nM,nM,Complex.norm_I,mul_one,cNR,cNR,cNR,rN pi_pos.le,rN X,rNA];have d:π≠0:=pi_pos.ne';have b:|t|≠0:=abs_pos.mpr ht |>.ne';field_simp[d,b]);have m:a≠0:=by rw[← norm_ne_zero_iff,g];positivity
 have h:‖a^((3:V)/2)‖=(4*π*|t|)^(-(3/2:O)):=by
  rw[Complex.cpow_def_of_ne_zero m,Complex.norm_exp];have c:(Complex.log a*((3:V)/2)).re=Real.log ‖a‖*(3/2:O):=by
   rw[Complex.mul_re,Complex.log_re,show ((3:V)/2).re=3/2 by norm_num,
    show ((3:V)/2).im=0 by norm_num,C,sub_zero]
  rw[c,g,Real.log_inv,neg_mul,← mul_neg,← Real.rpow_def_of_pos (by positivity:(0:O)<4*π*|t|)]
 refine k.mono λ x hx=>?_;dsimp only at hx ⊢;rw[hx,nM,h];refine Z ?_ X
 calc
  ‖∫ y:J,Complex.exp (cI*((‖x-y‖^2:O):V)/((4*t:O):V))*f y‖
   <=∫ y:J,‖Complex.exp (cI*((‖x-y‖^2:O):V)/((4*t:O):V))*f y‖:=nIL _
  _=∫ y:J,‖f y‖:=by
    refine iCA (B λ y=>?_)
    dsimp only
    rw[nM,show cI*((‖x-y‖^2:O):V)/((4*t:O):V)=((‖x-y‖^2/(4*t):O):V)*cI by push_cast;ring,Complex.norm_exp_ofReal_mul_I,e]
private lemma qS (f:L2R3):MemLp (λ x=>sR ((f:J->V) x)) 2 vl:=
 (lpM f).norm.mono' (cCC.comp_aestronglyMeasurable (lpA f)) (B λ x=>by simp)
def wF:L2R3 →L[O] L2R3:=
 LinearMap.mkContinuous
  {toFun:=λ f=>(qS f).toLp (λ x=>sR ((f:J->V) x))
   map_add':=λ f g=>(by apply Lp.ext;filter_upwards [(qS (f+g)).cL,(qS f).cL,(qS g).cL,Lp.coeFn_add f g,Lp.coeFn_add ((qS f).toLp _) ((qS g).toLp _)] with x d c b a h;rw[d,h,Pi.add_apply,c,b,a,Pi.add_apply,map_add])
   map_smul':=λ r f=>by
    apply Lp.ext;filter_upwards [(qS (r • f)).cL,(qS f).cL,Lp.coeFn_smul r f,Lp.coeFn_smul r ((qS f).toLp _)] with x d c b a;simp only[RingHom.id_apply] at a ⊢;rw[d,a,Pi.smul_apply,c,b,Pi.smul_apply,cRS,cRS,map_mul,cCjR] }
  1
  (λ f=>by
   dsimp only[LinearMap.coe_mk,AddHom.coe_mk];rw[e,lpN,lpN];refine le_of_eq (congr_arg ENNReal.toReal ?_);rw[eCA (qS f).cL];exact eLpNorm_congr_norm_ae (B λ x=>nCj _))
lemma wp (f:L2R3):((wF f:L2R3):J->V)=ᵐ[vl] λ x=>sR ((f:J->V) x):=
 (qS f).cL
lemma zo (f:L2R3):‖wF f‖=‖f‖:=by rw[lpN,lpN];congr 1;rw[eCA (wp f)];exact eLpNorm_congr_norm_ae (B λ x=>nCj _)
lemma vG (f g:L2R3):⟪wF f,wF g⟫_V=⟪g,f⟫_V:=by rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [wp f,wp g] with x b a;rw[b,a,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,mK]
lemma zF (t:O) (f:L2R3):wF (q0 t f)=q0 (-t) (wF f):=by have h6:DenseRange (SchwartzMap.toLpCLM O V 2 (vl:Measure J)):=SchwartzMap.denseRange_toLpCLM U;have M:Continuous (λ w:L2R3=>wF (q0 t w)):=wF.cn.comp (q0 t).cn;have z:Continuous (λ w:L2R3=>q0 (-t) (wF w)):=(q0 (-t)).cn.comp wF.cn;refine congrFun (h6.equalizer M z (funext λ a=>?_)) f;dsimp only[Function.comp_apply,SchwartzMap.toLpCLM_apply];let c:J->V:=λ x=>sR ((a:J->V) x);have k:Integrable c vl:=a.integrable.norm.mono' (cCC.comp a.cn).aM (B λ x=>by simp[c]);have d:MemLp c 2 vl:=(a.memLp 2 vl).norm.mono' (cCC.comp a.cn).aM (B λ x=>by simp[c]);have h0:wF (a.toLp 2 vl)=d.toLp c:=(by apply Lp.ext;filter_upwards [wp (a.toLp 2 vl),a.cL 2 vl,d.cL] with x r v u;rw[r,v,u]);have m:∀b:J,𝓕 c b=sR (𝓕 (a:J->V) (-b)):=λ b=>(by rw[rFe,rFe,← integral_conj];refine iCA (B λ x=>?_);dsimp only[c];rw[cSD,cSmd,sEM,map_mul,fCa,fCa,← Complex.exp_conj];congr 2;rw[inner_neg_right,neg_neg,map_mul,cCjR,Complex.conj_I];push_cast;ring);have h7:Integrable (λ b:J=>q2 t b*𝓕 (a:J->V) b) vl:=(by have n:Integrable (𝓕 (a:J->V)) vl:=(by rw[← sFC a];exact (𝓕 a).integrable);refine n.norm.mono' ((qx t).aM.mul n.aM) (B λ b=>by rw[nM,qe,e]));have h5:MemLp (λ b:J=>q2 t b*𝓕 (a:J->V) b) 2 vl:=(by have g:MemLp (𝓕 (a:J->V)) 2 vl:=(by rw[← sFC a];exact (𝓕 a).memLp 2 vl);exact g.norm.mono' ((qx t).aM.mul g.aM) (B λ b=>by rw[nM,qe,e]));have T:Integrable (λ b:J=>q2 (-t) b*𝓕 c b) vl:=(by have r:Integrable (λ b:J=>‖𝓕 (a:J->V) (-b)‖) vl:=(by have n:Integrable (𝓕 (a:J->V)) vl:=(by rw[← sFC a];exact (𝓕 a).integrable);exact n.norm.comp_neg);refine r.mono' ((qx (-t)).aM.mul (vFC cfC (innerSL O).continuous₂ k).aM) (B λ b=>by rw[nM,qe,e,m,nCj]));have h4:MemLp (λ b:J=>q2 (-t) b*𝓕 c b) 2 vl:=(by have g:MemLp (λ b:J=>‖𝓕 (a:J->V) (-b)‖) 2 vl:=(by have h:MemLp (𝓕 (a:J->V)) 2 vl:=(by rw[← sFC a];exact (𝓕 a).memLp 2 vl);exact h.norm.comp_measurePreserving (Measure.measurePreserving_neg vl));exact g.mono' ((qx (-t)).aM.mul (vFC cfC (innerSL O).continuous₂ k).aM) (B λ b=>by rw[nM,qe,e,m,nCj]));have S:((q0 t (a.toLp 2 vl):L2R3):J->V)=ᵐ[vl] 𝓕⁻ (λ b=>q2 t b*𝓕 (a:J->V) b):=(by have s:q0 t (a.toLp 2 vl)=(FT).symm (h5.toLp _):=(by change (FT).symm (qa t _)=_;congr 1;apply Lp.ext;have q:(((FT).toLinearIsometry.toLinearMap (a.toLp 2 vl):L2R3):J->V)=ᵐ[vl] 𝓕 (a:J->V):=qD a.integrable (a.memLp 2 vl);filter_upwards [qn t _,q,h5.cL] with b r v u;rw[r,v,u]);rw[s];exact qt h7 h5);have N:((q0 (-t) (wF (a.toLp 2 vl)):L2R3):J->V)=ᵐ[vl] 𝓕⁻ (λ b=>q2 (-t) b*𝓕 c b):=(by rw[h0];have s:q0 (-t) (d.toLp c)=(FT).symm (h4.toLp _):=(by change (FT).symm (qa (-t) _)=_;congr 1;apply Lp.ext;have p:(((FT).toLinearIsometry.toLinearMap (d.toLp c):L2R3):J->V)=ᵐ[vl] 𝓕 c:=qD k d;filter_upwards [qn (-t) _,p,h4.cL] with b r v u;rw[r,v,u]);rw[s];exact qt T h4);apply Lp.ext;filter_upwards [wp (q0 t (a.toLp 2 vl)),S,N] with x r v u;rw[r,v,u,fIv,fIv,← integral_conj,← integral_neg_eq_self _ vl];refine iCA (B λ b=>?_);dsimp only;rw[m,cSD,cSmd,sEM,map_mul,map_mul,fCa,fCa,← Complex.exp_conj];have y:sR (q2 t (-b))=q2 (-t) b:=(by dsimp only[q2];rw[← Complex.exp_conj,norm_neg,map_mul,cCjR,Complex.conj_I];congr 1;push_cast;ring);rw[y];congr 2;rw[inner_neg_left,map_mul,cCjR,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma qZ (f:L2R3):Continuous (λ t:O=>q0 t f):=by
 rw[continuous_iff_continuousAt];intro a;rw[ContinuousAt,tendsto_iff_norm_sub_tendsto_zero];set g:L2R3:=FT f;have v:∀t:O,‖q0 t f-q0 a f‖^2=∫ b,‖(q2 t b-q2 a b)*(g:J->V) b‖^2:=λ t=>(by have d:‖q0 t f-q0 a f‖=‖qa t g-qa a g‖:=(by have s:q0 t f-q0 a f=(FT).symm (qa t g-qa a g):=(by rw[map_sub];rfl);rw[s,(FT).symm.norm_map]);rw[d];have m:((qa t g-qa a g:L2R3):J->V)=ᵐ[vl] λ b=>(q2 t b-q2 a b)*(g:J->V) b:=(by filter_upwards [Lp.coeFn_sub (qa t g) (qa a g),qn t g,qn a g] with b d h w;rw[d,Pi.sub_apply,h,w];ring);have r:=(lpM (qa t g-qa a g)).ae_eq m;have h:eLpNorm ((qa t g-qa a g:L2R3):J->V) 2 vl=(∫⁻ b,eR (‖(q2 t b-q2 a b)*(g:J->V) b‖^2))^(1/2:O):=(by rw[eCA m,eLpR U U];simp only[eTN];congr 1;refine lC λ b=>?_;rw[← eRN,eRp (P _) U,rpow_two]);have c:‖qa t g-qa a g‖^2=(∫⁻ b,eR (‖(q2 t b-q2 a b)*(g:J->V) b‖^2)).toReal:=(by rw[lpN,← ENNReal.toReal_pow,h,← eRnc,← eRM'];norm_num);rw[c,← eFi r.norm.integrable_sq (B λ _=>Q _),toR (Y λ _=>Q _)]);have u:Tendsto (λ t:O=>∫ b,‖(q2 t b-q2 a b)*(g:J->V) b‖^2) (𝓝 a) (𝓝 0):=by
  have q:Integrable (λ b=>4*‖(g:J->V) b‖^2) vl:=(lpM g).norm.integrable_sq.cM 4;have y:(0:O)=∫ z:J,(0:O):=(by simp);rw[y];refine tendsto_integral_filter_of_dominated_convergence (λ b=>4*‖(g:J->V) b‖^2) ?_ ?_ q ?_
  ·exact B λ t=>(((qd t).sub (qd a)).aM.mul (lpA g)).norm.pow 2
  ·exact B λ t=>B λ b=>by
    rw[rN (Q _),nM,mPw];have n:‖q2 t b-q2 a b‖<=2:=by
     calc
      ‖q2 t b-q2 a b‖<=‖q2 t b‖+‖q2 a b‖:=nS _ _
      _=2:=by rw[qe,qe];norm_num
    have c:‖q2 t b-q2 a b‖^2<=4:=(by nlinarith[P (q2 t b-q2 a b)]);exact F c (Q _)
  ·refine B λ b=>?_
   have p:Continuous (λ t:O=>q2 t b):=(by unfold q2;exact cCE.comp ((cOR.comp (((H.mul cId).mul H).neg)).mul H));have d:=(((p.tendsto a).sub (tendsto_const_nhds (x:=q2 a b))).mul_const ((g:J->V) b)).norm.pow 2;simpa using d
 have k:=(Real.continuous_sqrt.tendsto 0).comp u;rw[Real.sqrt_zero] at k;refine k.congr λ t=>?_;dsimp only[Function.comp_apply];rw[← v t,rSqS (P _)]
lemma wL {X:Type*} [MS X] {μ:Measure X} {t:X->O} {F:X->L2R3} (ht:ASM t μ) (hF:ASM F μ):ASM (λ x=>q0 (t x) (F x)) μ:=by
 let d:=ht.mk t;let c:=hF.mk F;have a:=ht.stronglyMeasurable_mk;have b:=hF.stronglyMeasurable_mk;refine ⟨λ x=>q0 (d x) (c x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop (f:=λ n x=>q0 (a.approx n x) (b.approx n x)) (λ n=>((a.approx n).pair (b.approx n) |>.map (λ p:O × L2R3=>q0 p.1 p.2)).sM) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro q u;have s:=Metric.tendsto_atTop.mp (b.tendsto_approx x) (q/2) K;have r:=Metric.tendsto_atTop.mp (((qZ (c x)).tendsto (d x)).comp (a.tendsto_approx x)) (q/2) K;obtain ⟨m,h⟩:=s;obtain ⟨k,g⟩:=r;refine ⟨max m k,λ n hn=>?_⟩;have ha:dist (q0 (a.approx n x) (b.approx n x)) (q0 (a.approx n x) (c x))<q/2:=(by rw[dist_eq_norm,← map_sub,(q0 _).norm_map,← dist_eq_norm];exact h n (le_trans (lML _ _) hn));have hb:dist (q0 (a.approx n x) (c x)) (q0 (d x) (c x))<q/2:=g n (le_trans (lMR _ _) hn);exact (dist_triangle _ _ _).trans_lt K
 ·filter_upwards [ht.ae_eq_mk,hF.ae_eq_mk] with x s r
  rw[s,r]
lemma q1 {F:O->L2R3} {μ:Measure O} (hF:ASM F μ):ASM (λ s=>q0 (-s) (F s)) μ:=
 wL continuous_neg.aM hF
lemma qh {F:O->L2R3} {E:Set O} (hF:IgO F E vl):IgO (λ s=>q0 (-s) (F s)) E vl:=
 hF.norm.mono' (q1 hF.aM) (B λ s=>by rw[(q0 (-s)).norm_map])
def wh (r:O) (v:L2R3):ℝ≥0∞:=
 ∫⁻ x,eR (‖(v:J->V) x‖^r)
def z2 (r:O) (v:L2R3):ℝ≥0∞:=
 (wh r v)^(1/r)
lemma vj {r:O} (hr:0<r) {v:ℕ->L2R3} {w:L2R3} (hlim:Tendsto v atTop (𝓝 w)):wh r w<=atTop.liminf (λ n=>wh r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>wh r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨g,c,a⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>wh r (v n));have h:Tendsto (v ∘ g) atTop (𝓝 w):=hlim.comp a;have M:TendstoInMeasure vl (λ n=>((v (g n):L2R3):J->V)) atTop ((w:J->V)):=(by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) U U (λ n=>lpA _) (lpA _) ?_;have N:=tendsto_iff_norm_sub_tendsto_zero.mp h;have s:=(eOR.tendsto 0).comp N;rw[eRz] at s;refine s.congr λ n=>?_;dsimp only[Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _));obtain ⟨k,b,d⟩:=M.exists_seq_tendsto_ae;have q:wh r w<=atTop.liminf (λ n=>wh r (v (g (k n)))):=(by unfold wh;have m:(λ x=>eR (‖(w:J->V) x‖^r))=ᵐ[vl] λ x=>atTop.liminf (λ n=>eR (‖(v (g (k n)):J->V) x‖^r)):=(by filter_upwards [d] with x t;have y:Continuous (λ z:V=>eR (‖z‖^r)):=eOR.comp (cN.rpow_const λ _=>Or.inr hr.le);exact ((y.tendsto _).comp t).liminf_eq.symm);rw[lCA m];exact lintegral_liminf_le' λ n=>(((lpA _).norm.aE).pow_const r).ennreal_ofReal);have S:atTop.liminf (λ n=>wh r (v (g (k n))))=atTop.liminf (λ n=>wh r (v n)):=(c.comp b.tendsto_atTop).liminf_eq;rw[S] at q;exact q
lemma zV {r:O} (hr:0<r) (c:ℝ≥0∞):IsClosed {v:L2R3 | wh r v<=c}:=by rw[← isSeqClosed_iff_isClosed];intro v w b a;exact (vj hr a).trans (Filter.liminf_le_of_frequently_le' (B b).frequently)
lemma wj {r:O} (hr:0<r) {X:Type*} [MS X] {f:X->L2R3} (hf:SMs f):Msb (λ x=>z2 r (f x)):=by let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩;have d:Msb (wh r):=(by refine measurable_of_Ioi λ c=>?_;have b:IsOpen (wh r ⁻¹' Ioi c):=(by have a:wh r ⁻¹' Ioi c={v:L2R3 | wh r v<=c}ᶜ:=(by ext v;simp[mem_Ioi,not_le]);rw[a];exact (zV hr c).isOpen_compl);exact b.measurableSet);exact (d.pow_const (1/r)).comp hf.mB
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q6 (f:J->V):L2R3:=
 if h:MemLp f 2 vl then h.toLp f else 0
lemma qm {f:J->V} (hf:MemLp f 2 vl):(q6 f:J->V)=ᵐ[vl] f:=by simp only[q6,dif_pos hf];exact hf.cL
lemma vP {f g:J->V} (hf:MemLp f 2 vl) (hg:MemLp g 2 vl):q6 (f+g)=q6 f+q6 g:=by apply Lp.ext;filter_upwards [qm (hf.add hg),Lp.coeFn_add (q6 f) (q6 g),qm hf,qm hg] with x d c b a;rw[d,c,Pi.add_apply,Pi.add_apply,b,a]
lemma wt:q6 (0:J->V)=0:=by apply Lp.ext;filter_upwards [qm (MemLp.zero (p:=2) (μ:=vl)),Lp.coeFn_zero V 2 (vl:Measure J)] with x b a;rw[b,a]
lemma zD {ι:Type*} (S:Finset ι) (f:ι->J->V) (hf:∀i∈S,MemLp (f i) 2 vl):q6 (λ x=>∑ i∈S,f i x)=∑ i∈S,q6 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q6 (λ _:J=>(0:V))=0 from wt)
 | insert a s ha ih=>
  have c:MemLp (f a) 2 vl:=hf a (Finset.mem_insert_self a s);have b:MemLp (λ x=>∑ i∈s,f i x) 2 vl:=memLp_finset_sum s λ i hi=>hf i (Finset.mem_insert_of_mem hi);have d:(λ x=>∑ i∈insert a s,f i x)=f a+(λ x=>∑ i∈s,f i x):=(by ext x;simp[Finset.sum_insert ha]);rw[d,vP c b,Finset.sum_insert ha,ih (λ i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma w6 {f:J->V} (hf:MemLp f 2 vl):‖q6 f‖^2=∫ x:J,‖f x‖^2:=by
 have a:=qm hf;have b:eLpNorm ((q6 f:L2R3):J->V) 2 vl=(∫⁻ x:J,eR (‖f x‖^2))^(1/2:O):=(by rw[eCA a,eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two]);rw[lpN,← ENNReal.toReal_pow,b,← eRnc,← eRM',
  show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi hf.norm.integrable_sq (B λ _=>Q _),
  toR (Y λ _=>Q _)]
lemma q7 {h:O->J->V} (hm:Msb (uncurry h)) (h2:∀s,MemLp (h s) 2 vl):SMs (λ s=>q6 (h s)):=by
 classical
 haveI:Fact ((1:ℝ≥0∞)<=2):=⟨by norm_num⟩
 haveI:Fact ((2:ℝ≥0∞)≠⊤):=⟨by norm_num⟩
 haveI:SecondCountableTopology L2R3:=MeasureTheory.Lp.SecondCountableTopology (E:=V) (p:=2) (μ:=(vl:Measure J))
 let _:MS L2R3:=borel L2R3;have _:BorelSpace L2R3:=⟨rfl⟩;have h8:∀v:L2R3,Msb (λ s=>dist (q6 (h s)) v):=by
  intro v;set a:J->V:=(lpA v).mk (v:J->V);have h5:(v:J->V)=ᵐ[vl] a:=(lpA v).ae_eq_mk;have b:Msb a:=(lpA v).stronglyMeasurable_mk.mB;have h1:Msb (λ s=>‖q6 (h s)‖^2):=(by have c:(λ s=>‖q6 (h s)‖^2)=λ s=>(∫⁻ x:J,eR (‖h s x‖^2)).toReal:=(by ext s;rw[w6 (h2 s),← eFi (h2 s).norm.integrable_sq (B λ _=>Q _),toR (Y λ _=>Q _)]);rw[c];refine Measurable.ennreal_toReal ?_;exact Measurable.lintegral_prod_right' (eOR.mB.comp ((cNm hm).pow_const 2)));have h4:Msb (λ s=>(⟪v,q6 (h s)⟫_V).re):=(by have c:(λ s=>(⟪v,q6 (h s)⟫_V).re)=λ s=>∫ x:J,(sR (a x)*h s x).re:=(by ext s;rw[L2.inner_def];have S:Integrable (λ x:J=>⟪(v:J->V) x,(q6 (h s):J->V) x⟫_V) vl:=L2.integrable_inner v (q6 (h s));change Complex.reCLM (∫ x:J,⟪(v:J->V) x,(q6 (h s):J->V) x⟫_V)=_;rw[← Complex.reCLM.integral_comp_comm S];refine iCA ?_;filter_upwards [h5,qm (h2 s)] with x q k;rw[q,k];simp[RCLike.inner_apply',mK]);rw[c];have h0:SMs (λ p:O × J=>(sR (a p.2)*h p.1 p.2).re):=(Complex.continuous_re.mB.comp (((cCC.mB.comp (b.comp mSnd)).mul hm))).sM;exact h0.integral_prod_right.mB);have h3:(λ s=>dist (q6 (h s)) v)=λ s=>√(‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_V).re+‖v‖^2):=by
   ext s;rw[dist_eq_norm];have t:‖q6 (h s)-v‖^2=‖q6 (h s)‖^2-2*(⟪v,q6 (h s)⟫_V).re+‖v‖^2:=by
    rw[norm_sub_sq (𝕜:=V),RCLike.re_eq_complex_re];have ha:(⟪q6 (h s),v⟫_V).re=(⟪v,q6 (h s)⟫_V).re:=by rw[← inner_conj_symm,Complex.conj_re]
    rw[ha]
   rw[← t,rSqS (P _)]
  rw[h3];exact Real.continuous_sqrt.mB.comp ((h1.sub (mC.mul h4)).add mC)
 have h7:Msb (λ s=>q6 (h s)):=by
  refine measurable_of_isOpen λ U hU=>?_;let d:ℕ->L2R3:=TopologicalSpace.denseSeq L2R3;have N:DenseRange d:=TopologicalSpace.denseRange_denseSeq L2R3;let I:Set (ℕ × ℕ):={p | Metric.ball (d p.1) ((p.2:O)+1)⁻¹ ⊆ U};have h9:U=⋃ p:ℕ × ℕ,if p∈I then Metric.ball (d p.1) ((p.2:O)+1)⁻¹ else ∅:=by
   ext x;simp only[Set.mem_iUnion];constructor
   ·intro z
    obtain ⟨r,M,f⟩:=Metric.isOpen_iff.mp hU x z;obtain ⟨m,hm⟩:=exists_nat_gt (2/r);have u:(2:O)/((m:O)+1)<r:=(by rw[div_lt_iff₀ X];have:2<(m:O)*r:=(div_lt_iff₀ M).mp hm;nlinarith);have T:(0:O)<((m:O)+1)⁻¹:=X;obtain ⟨_,⟨n,rfl⟩,hn⟩:=Metric.mem_closure_iff.mp (N x) ((m:O)+1)⁻¹ T;refine ⟨(n,m),?_⟩;have h6:(n,m)∈I:=by
     intro y w;apply f;rw[mem_ball] at w ⊢
     calc
      dist y x<=dist y (d n)+dist (d n) x:=dist_triangle _ _ _
      _=dist y (d n)+dist x (d n):=by rw[dist_comm (d n) x]
      _<((m:O)+1)⁻¹+((m:O)+1)⁻¹:=add_lt_add w hn
      _=2/((m:O)+1):=A
      _<r:=u
    rw[D h6,mem_ball];exact hn
   ·rintro ⟨p,g⟩
    by_cases hmem:p∈I
    ·rw[D hmem] at g;exact hmem g
    ·rw[iF hmem] at g;exact False.elim g
  rw[h9,Set.preimage_iUnion];refine MeasurableSet.iUnion λ p=>?_
  by_cases hmem:p∈I
  ·rw[D hmem]
   exact mLt (h8 (d p.1)) mC
  ·rw[iF hmem];simp
 exact h7.sM
lemma wr {t s:O} (hts:t≠s) {u v:L2R3} (hu1:Integrable (u:J->V) vl) (hv1:Integrable (v:J->V) vl):‖⟪q0 (-s) u,q0 (-t) v⟫_V‖<=(4*π*|t-s|)^(-(3/2:O))*(∫ x:J,‖(u:J->V) x‖)*(∫ x:J,‖(v:J->V) x‖):=by
 have d:t-s≠0:=sub_ne_zero.mpr hts;have c:⟪q0 (-s) u,q0 (-t) v⟫_V=⟪q0 (t-s) u,v⟫_V:=(by rw[wf,z1,show -(-s)+-t=-(t-s) by ring,← wf]);rw[c,L2.inner_def];have k:=z7 d hu1 (lpM u);have a:zz (t-s) (u:J->V)=ᵐ[vl] (q0 (t-s) u:J->V):=(by have h:=wq (t-s) (lpM u);rw[Lp.toLp_coeFn u (lpM u)] at h;exact Filter.EventuallyEq.of_eq h);have b:∀ᵐ x:J ∂vl,‖⟪(q0 (t-s) u:J->V) x,(v:J->V) x⟫_V‖<=((4*π*|t-s|)^(-(3/2:O))*∫ y:J,‖(u:J->V) y‖)*‖(v:J->V) x‖:=(by filter_upwards [k,a] with x g f;rw[← f,RCLike.inner_apply',nM,RCLike.norm_conj];exact F g (P _))
 calc
  ‖∫ x:J,⟪(q0 (t-s) u:J->V) x,(v:J->V) x⟫_V‖
   <=∫ x:J,‖⟪(q0 (t-s) u:J->V) x,(v:J->V) x⟫_V‖:=nIL _
  _<=∫ x:J,((4*π*|t-s|)^(-(3/2:O))*∫ y:J,‖(u:J->V) y‖)*‖(v:J->V) x‖:=iMd (L2.integrable_inner _ _).norm (hv1.norm.cM _) b
  _=(4*π*|t-s|)^(-(3/2:O))*(∫ x:J,‖(u:J->V) x‖)*(∫ x:J,‖(v:J->V) x‖):=by rw[iCM,mAs]
lemma vA (j:ℤ) {p q:O->O} (hp_m:Msb p) (hq_m:Msb q) (hp_nn:∀s,0<=p s) (hq_nn:∀t,0<=q t) (hp2:Integrable (λ s=>p s^2) vl) (hq2:Integrable (λ t=>q t^2) vl):∫ t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t)<=(2:O)^j*√(∫ s,p s^2)*√(∫ t,q t^2):=by
 set D:Set (O × O):={z | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have y:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have hn:(0:O)<(2:O)^j:=X;have S:(2:O)^(j+1)-(2:O)^j=(2:O)^j:=(by rw[zpow_add_one₀ (by norm_num:(2:O)≠0)];ring);have T:∀t:O,(vl (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))).toReal=(2:O)^j:=λ t=>(by rw[Real.volume_Ioc,toR K];linarith[S]);have k:∀s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>(by rw[Real.volume_Ico,toR K];linarith[S]);have v:Integrable (λ z:O × O=>D.indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   exact ((hp_m.comp mSnd).pow_const 2).indicator y |>.aM)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have b:(λ t:O=>D.indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mSo,Set.mem_Ico];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (c.mp h)]
    ·rw[E h,E (λ h'=>h (c.mpr h'))]
   rw[b];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have b:(λ s:O=>∫ t:O,‖D.indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:O)^j*p s^2:=by
    ext s;have d:(λ t:O=>‖D.indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,D,mSo,Set.mem_Ico];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (c.mp h),rN (Q _)]
     ·rw[E h,E (λ h'=>h (c.mpr h')),nZ]
    rw[d,iInd measurableSet_Ico,sIC,sEM,Measure.real,k s]
   rw[b];exact hp2.cM _
 have w:Integrable (λ z:O × O=>D.indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff (by
   exact ((hq_m.comp mFst).pow_const 2).indicator y |>.aM)]
  refine ⟨oF λ t=>?_,?_⟩
  ·have b:(λ s:O=>D.indicator (λ z=>q z.1^2) (t,s))=(Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mSo,Set.mem_Ioc];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (c.mp h)]
    ·rw[E h,E (λ h'=>h (c.mpr h'))]
   rw[b];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
  ·have b:(λ t:O=>∫ s:O,‖D.indicator (λ z=>q z.1^2) (t,s)‖)=λ t=>(2:O)^j*q t^2:=by
    ext t;have d:(λ s:O=>‖D.indicator (λ z=>q z.1^2) (t,s)‖)=(Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,D,mSo,Set.mem_Ioc];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (c.mp h),rN (Q _)]
     ·rw[E h,E (λ h'=>h (c.mpr h')),nZ]
    rw[d,iInd mIoc,sIC,sEM,Measure.real,T t]
   rw[b];exact hq2.cM _
 have h7:Integrable (λ z:O × O=>D.indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
  refine ((v.add w).cM (1/2:O)).mono' (((hp_m.comp mSnd).mul (hq_m.comp mFst)).indicator y).aM (oF λ z=>?_);dsimp only[Pi.add_apply]
  by_cases hz:z∈D
  ·rw[iM hz,iM hz,iM hz,rN (mN (hp_nn _) (hq_nn _))]
   nlinarith[Q (p z.2-q z.1)]
  ·simp[iNM hz]
 have hc:∫ z:O × O,D.indicator (λ z=>p z.2^2) z ∂(vl.prod vl)=(2:O)^j*∫ s,p s^2:=by
  rw[integral_prod_symm _ v];have b:(λ s:O=>∫ t:O,D.indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:O)^j*p s^2:=by
   ext s;have d:(λ t:O=>D.indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mSo,Set.mem_Ico];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (c.mp h)]
    ·rw[E h,E (λ h'=>h (c.mpr h'))]
   rw[d,iInd measurableSet_Ico,sIC,sEM,Measure.real,k s]
  rw[b,iCM]
 have hb:∫ z:O × O,D.indicator (λ z=>q z.1^2) z ∂(vl.prod vl)=(2:O)^j*∫ t,q t^2:=by
  rw[integral_prod _ w];have b:(λ t:O=>∫ s:O,D.indicator (λ z=>q z.1^2) (t,s))=λ t=>(2:O)^j*q t^2:=by
   ext t;have d:(λ s:O=>D.indicator (λ z=>q z.1^2) (t,s))=(Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mSo,Set.mem_Ioc];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (c.mp h)]
    ·rw[E h,E (λ h'=>h (c.mpr h'))]
   rw[d,iInd mIoc,sIC,sEM,Measure.real,T t]
  rw[b,iCM]
 have hd:∫ t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t)=∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl):=by
  rw[integral_prod _ h7];congr 1;ext t;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mSo,Set.mem_Ioc];have c:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨g,r⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
  ·rw[iP (c.mp h),iP h]
  ·rw[E (λ h'=>h (c.mpr h')),E h]
 rw[hd];have M:∀a > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=(a/2)*((2:O)^j*∫ s,p s^2)+(1/(2*a))*((2:O)^j*∫ t,q t^2):=by
  intro a n
  calc
   ∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)
    <=∫ z:O × O,((a/2)*D.indicator (λ z=>p z.2^2) z+(1/(2*a))*D.indicator (λ z=>q z.1^2) z) ∂(vl.prod vl):=by
     refine iMo h7 ((v.cM _).add (w.cM _)) λ z=>?_
     by_cases hz:z∈D
     ·rw[iM hz,iM hz,iM hz]
      have x:0<=(a*p z.2-q z.1)^2:=Q _
      have hm:0<=(a*p z.2-q z.1)^2/(2*a):=dNN x X
      have hl:(a/2)*p z.2^2+(1/(2*a))*q z.1^2-p z.2*q z.1=(a*p z.2-q z.1)^2/(2*a):=(by field_simp[n.ne'];ring);linarith
     ·simp[iNM hz]
   _=(a/2)*((2:O)^j*∫ s,p s^2)+(1/(2*a))*((2:O)^j*∫ t,q t^2):=(by rw[iAd (v.cM _) (w.cM _),iCM,iCM,hc,hb])
 set A:=∫ s,p s^2;set B:=∫ t,q t^2;have hA:0<=A:=Y λ _=>Q _;have hB:0<=B:=Y λ _=>Q _
 by_cases hA0:A=0
 ·have m:∀f > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=f:=by
   intro f u;set a:=(2:O)^j*B/f+1;have n:0<a:=X;have g:=M a n;rw[hA0,C,C,zero_add] at g;refine g.trans ?_;rw[one_div_mul_eq_div,dLI (by positivity:0<2*a)];have:(2:O)^j*B<f*a:=by
    dsimp only[a];have:f*((2:O)^j*B/f+1)=(2:O)^j*B+f:=by field_simp[u.ne']
    linarith
   nlinarith
  have N:∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=0:=by
   by_contra hgt;push_neg at hgt
   linarith[m _ (half_pos hgt)]
  rw[hA0,Real.sqrt_zero,C,zero_mul];exact N
 ·by_cases hB0:B=0
  ·have m:∀f > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=f:=by
    intro f u;set a:=f/((2:O)^j*A+1);have n:0<a:=X;have g:=M a n;rw[hB0,C,C,add_zero] at g;refine g.trans ?_;have:a*((2:O)^j*A)<=f:=(by dsimp only[a];rw[div_mul_eq_mul_div,dLI X];nlinarith);linarith
   have N:∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)<=0:=by
    by_contra hgt;push_neg at hgt
    linarith[m _ (half_pos hgt)]
   rw[hB0,Real.sqrt_zero,C];exact N
  ·have h9:0<A:=lLN hA (Ne.symm hA0)
   have h8:0<B:=lLN hB (Ne.symm hB0);set a:=√B/√A;have n:0<a:=div_pos (rSp h8) (rSp h9);refine (M a n).trans_eq ?_;have hk:√A*√A=A:=Real.mul_self_sqrt hA;have hj:√B*√B=B:=Real.mul_self_sqrt hB;have hg:√A≠0:=(rSp h9).ne';have hf:√B≠0:=(rSp h8).ne';dsimp only[a];field_simp[hg,hf];nlinarith[hk,hj]
def Tj (j:ℤ) (P Q:O->L2R3):V:=
 ∫ t:O,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V
lemma vD (j:ℤ) {P Q:O->L2R3} (hP_int:Integrable P vl) (hQ_int:Integrable Q vl) (hP1:∀s,Integrable ((P s:L2R3):J->V) vl) (hQ1:∀t,Integrable ((Q t:L2R3):J->V) vl) (hP1_L2:Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^2) vl) (hQ1_L2:Integrable (λ t=>(∫ x:J,‖(Q t:J->V) x‖)^2) vl):‖Tj j P Q‖<=(4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^2)*√(∫ t,(∫ x:J,‖(Q t:J->V) x‖)^2):=by
 let n:=hP_int.aM.mk P;let m:=hQ_int.aM.mk Q;have g:SMs n:=hP_int.aM.stronglyMeasurable_mk;have d:SMs m:=hQ_int.aM.stronglyMeasurable_mk;have k:P=ᵐ[vl] n:=hP_int.aM.ae_eq_mk;have f:Q=ᵐ[vl] m:=hQ_int.aM.ae_eq_mk;let p:O->O:=λ s=>(z2 1 (n s)).toReal;let q:O->O:=λ t=>(z2 1 (m t)).toReal;have hl:Msb p:=(wj oP g).ennreal_toReal;have ho:Msb q:=(wj oP d).ennreal_toReal;have ha:∀ᵐ s,p s=∫ x:J,‖(P s:J->V) x‖:=(by filter_upwards [k] with s hs;dsimp only[p];rw[← hs];unfold z2 wh;simp only[div_one,eR1',rP1];rw[← eFi (hP1 s).norm (B λ _=>nN _),toR (Y λ _=>nN _)]);have h9:∀ᵐ t,q t=∫ x:J,‖(Q t:J->V) x‖:=(by filter_upwards [f] with t N;dsimp only[q];rw[← N];unfold z2 wh;simp only[div_one,eR1',rP1];rw[← eFi (hQ1 t).norm (B λ _=>nN _),toR (Y λ _=>nN _)]);have y:Integrable (λ s=>p s^2) vl:=hP1_L2.congr (ha.mono λ s hs=>by dsimp only;rw[hs]);have S:Integrable (λ t=>q t^2) vl:=hQ1_L2.congr (h9.mono λ t N=>by dsimp only;rw[N]);have hb:(0:O)<(2:O)^j:=X;have hC:∀t s:O,s∈Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)->‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖<=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*((∫ x:J,‖(P s:J->V) x‖)*(∫ x:J,‖(Q t:J->V) x‖)):=by
  intro t s hs;have hc:(2:O)^j<=t-s:=by linarith[hs.2]
  have h7:0<t-s:=lt_of_lt_of_le hb hc;have hm:t≠s:=sub_ne_zero.mp h7.ne';have r:=wr hm (hP1 s) (hQ1 t);have hu:|t-s|=t-s:=aOP h7;rw[hu] at r;have hk:(4*π*(t-s))^(-(3/2:O))<=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2):=by
   rw[mul_rpow X h7.le];refine Z ?_ X
   calc
    (t-s)^(-(3/2:O))<=((2:O)^j)^(-(3/2:O)):=rpow_le_rpow_of_nonpos hb hc U
    _=(2:O)^(-(3:O)*(j:O)/2):=by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring
  refine r.trans ?_;rw[mAs];exact F hk (mN (Y λ _=>nN _) (Y λ _=>nN _))
 have h6:∀t:O,IgO (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ t=>by
  have b:ASM (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V) (vl.restrict (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))):=(q1 hP_int.aM.restrict).inner aestronglyMeasurable_const;refine ((hP_int.norm.cM ‖Q t‖).iO).mono' b (B λ s=>?_)
  calc
   ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖
    <=‖q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
   _=‖Q t‖*‖P s‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mK]
 have h4:∀t:O,IgO (λ s=>p s*q t) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ t=>by
  have hp:IgO p (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=by
   have r:IgO (λ s=>(1:O)+p s^2) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=(iOC (hs:=measure_Ioc_lt_top.ne)).add y.iO;exact r.mono' hl.aM (B λ s=>by
    rw[rN ENNReal.toReal_nonneg];nlinarith[sN (p s-1)])
  exact hp.mul_const (q t)
 have h5:Integrable (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t) vl:=by
  have T:MsS {z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have hq:∀t:O,(vl (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))).toReal=(2:O)^j:=λ t=>(by rw[Real.volume_Ioc,toR (by rw[zpow_add_one₀ U];linarith)];rw[zpow_add_one₀ U];ring);have M:∀s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>(by rw[Real.volume_Ico,toR (by rw[zpow_add_one₀ U];linarith)];rw[zpow_add_one₀ U];ring);have hj:Integrable (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff' (by
   have b:Msb (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z):=((hl.comp mSnd).pow_const 2).indicator T;exact b.aM)];refine ⟨B λ s=>?_,?_⟩
   ·have c:(λ t:O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mSo,Set.mem_Ico];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
     ·rw[D h,D (a.mp h)]
     ·rw[E h,E (λ h'=>h (a.mpr h'))]
    rw[c];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
   ·have c:(λ s:O=>∫ t:O,‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:O)^j*p s^2:=by
     ext s;have v:(λ t:O=>‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
      ext t;simp only[indicator,mSo,Set.mem_Ico];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
      ·rw[D h,D (a.mp h),rN (sN _)]
      ·rw[E h,E (λ h'=>h (a.mpr h')),nZ]
     rw[v,iInd measurableSet_Ico,sIC,sEM,Measure.real,M s]
    rw[c];exact y.cM _
  have hi:Integrable (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff (by
   have b:Msb (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) z):=((ho.comp mFst).pow_const 2).indicator T;exact b.aM)];refine ⟨B λ t=>?_,?_⟩
   ·have c:(λ s:O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s))=(Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,mSo,Set.mem_Ioc];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
     ·rw[D h,D (a.mp h)]
     ·rw[E h,E (λ h'=>h (a.mpr h'))]
    rw[c];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
   ·have c:(λ t:O=>∫ s:O,‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖)=λ t=>(2:O)^j*q t^2:=by
     ext t;have v:(λ s:O=>‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖)=(Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
      ext s;simp only[indicator,mSo,Set.mem_Ioc];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
      ·rw[D h,D (a.mp h),rN (sN _)]
      ·rw[E h,E (λ h'=>h (a.mpr h')),nZ]
     rw[v,iInd mIoc,sIC,sEM,Measure.real,hq t]
    rw[c];exact S.cM _
  have hf:Integrable (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
   refine ((hj.add hi).cM (1/2:O)).mono' (((hl.comp mSnd).mul (ho.comp mFst)).indicator T).aM (B λ z=>?_);dsimp only[Pi.add_apply]
   by_cases hz:z∈({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:Set (O × O))
   ·rw[iM hz,iM hz,iM hz,rN (mN ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    nlinarith[sN (p z.2-q z.1)]
   ·simp[iNM hz]
  refine hf.integral_prod_left.congr (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mSo,Set.mem_Ioc];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
  ·rw[D h,D (a.mp h)]
  ·rw[E h,E (λ h'=>h (a.mpr h'))]
 have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖) vl:=by
  have he:ASM (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z) (vl.prod vl):=by
   have T:MsS {z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);refine (aIn ?_ ?_).indicator T
   ·exact (q1 hP_int.aM).comp_snd
   ·exact (q1 hQ_int.aM).comp_fst
  have b:ASM (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V) vl:=by
   refine he.integral_prod_right'.congr (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mSo,Set.mem_Ioc];have a:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨r,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
   ·rw[D h,D (a.mp h)]
   ·rw[E h,E (λ h'=>h (a.mpr h'))]
  have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖<=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=by
   filter_upwards [h9] with t u
   calc
    ‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖
     <=∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖:=nIL _
    _<=∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),((4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2))*(p s*q t):=by
     refine iMd (h6 t).norm ((h4 t).cM _) ?_
     filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs w
     rw[w,u];exact hC t s hs
    _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iCM _ _
  exact (h5.cM _).mono' b.norm (h8.mono λ t N=>by
   rwa[rN (nN _)])
 have h8:∀ᵐ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖<=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=by
  filter_upwards [h9] with t u
  calc
   ‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖
    <=∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖:=nIL _
   _<=∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),((4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2))*(p s*q t):=by
    refine iMd (h6 t).norm ((h4 t).cM _) ?_
    filter_upwards [aRM mIoc,ae_restrict_of_ae ha] with s hs w
    rw[w,u];exact hC t s hs
   _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iCM _ _
 have hn:=vA j hl ho (λ _=>ENNReal.toReal_nonneg) (λ _=>ENNReal.toReal_nonneg) y S;have hg:∫ s,p s^2=∫ s,(∫ x:J,‖(P s:J->V) x‖)^2:=iCA (ha.mono λ s hs=>by dsimp only;rw[hs]);have hd:∫ t,q t^2=∫ t,(∫ x:J,‖(Q t:J->V) x‖)^2:=iCA (h9.mono λ t N=>by dsimp only;rw[N])
 calc
  ‖Tj j P Q‖
   <=∫ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖:=nIL _
  _<=∫ t,(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iMd h3 (h5.cM _) h8
  _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*∫ t,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iCM _ _
  _<=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*((2:O)^j*√(∫ s,p s^2)*√(∫ t,q t^2)):=Z hn X
  _=(4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^2)*√(∫ t,(∫ x:J,‖(Q t:J->V) x‖)^2):=by
    rw[hg,hd]
    have hr:(2:O)^(-(3:O)*(j:O)/2)*(2:O)^j=(2:O)^(-(j:O)/2):=by
     rw[← rpow_intCast (2:O) j,← rpow_add (by norm_num:(0:O)<2)]
     congr 1;ring
    calc
     (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2)*((2:O)^j*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^2)*√(∫ t,(∫ x:J,‖(Q t:J->V) x‖)^2))
      =(4*π)^(-(3/2:O))*((2:O)^(-(3:O)*(j:O)/2)*(2:O)^j)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^2)*√(∫ t,(∫ x:J,‖(Q t:J->V) x‖)^2):=A
     _=_:=by rw[hr]
lemma z5 {a b:O->O} (ha_m:ASM a vl) (hb_m:ASM b vl) (ha_nn:∀t,0<=a t) (hb_nn:∀t,0<=b t) (ha2:Integrable (λ t=>a t^2) vl) (hb2:Integrable (λ t=>b t^2) vl):∫ t,a t*b t<=√(∫ t,a t^2)*√(∫ t,b t^2):=by
 have h:Integrable (λ t=>a t*b t) vl:=(by refine ((ha2.add hb2).cM (1/2:O)).mono' (ha_m.mul hb_m) (oF λ t=>?_);dsimp only[Pi.add_apply];rw[rN (mN (ha_nn t) (hb_nn t))];nlinarith[Q (a t-b t)]);set A:=∫ t,a t^2;set B:=∫ t,b t^2;have q:0<=A:=Y λ _=>Q _;have p:0<=B:=Y λ _=>Q _;have k:∀c > (0:O),∫ t,a t*b t<=(c/2)*A+(1/(2*c))*B:=λ c hlam_pos=>by
  calc
   ∫ t,a t*b t
    <=∫ t,((c/2)*a t^2+(1/(2*c))*b t^2):=by
     refine iMo h ((ha2.cM _).add (hb2.cM _)) λ t=>?_
     have u:0<=(c*a t-b t)^2/(2*c):=dNN (Q _) X
     have n:(c/2)*a t^2+(1/(2*c))*b t^2-a t*b t=(c*a t-b t)^2/(2*c):=(by field_simp[hlam_pos.ne'];ring);linarith
   _=(c/2)*A+(1/(2*c))*B:=by rw[iAd (ha2.cM _) (hb2.cM _),iCM,iCM]
 by_cases hA0:A=0
 ·have f:∀d > (0:O),∫ t,a t*b t<=d:=λ d hε=>by
   set c:=B/d+1;have g:=k c X;rw[hA0,C,zero_add] at g;refine g.trans ?_;rw[one_div_mul_eq_div,dLI (by positivity:0<2*c)];have:B<d*c:=by
    dsimp only[c];have:d*(B/d+1)=B+d:=by field_simp[hε.ne']
    linarith
   nlinarith
  have m:∫ t,a t*b t<=0:=(by by_contra hgt;push_neg at hgt;linarith[f _ (half_pos hgt)]);rw[hA0,Real.sqrt_zero,zero_mul];exact m
 ·by_cases hB0:B=0
  ·have f:∀d > (0:O),∫ t,a t*b t<=d:=λ d hε=>by
    set c:=d/(A+1);have g:=k c X;rw[hB0,C,add_zero] at g;refine g.trans ?_;have:c*A<=d:=(by dsimp only[c];rw[div_mul_eq_mul_div,dLI X];nlinarith);linarith
   have m:∫ t,a t*b t<=0:=(by by_contra hgt;push_neg at hgt;linarith[f _ (half_pos hgt)]);rw[hB0,Real.sqrt_zero,C];exact m
  ·have r:0<A:=lLN q (Ne.symm hA0)
   have s:0<B:=lLN p (Ne.symm hB0);set c:=√B/√A;refine (k c (div_pos (rSp s) (rSp r))).trans_eq ?_;have v:=Real.mul_self_sqrt q;have w:=Real.mul_self_sqrt p;have x:√A≠0:=(rSp r).ne';have y:√B≠0:=(rSp s).ne';dsimp only[c];field_simp[x,y];nlinarith[v,w]
lemma z4 {E:Set O} {L s:O} (hL:0<L) (hEsub:∀r∈E,|r-s|<=L):∫⁻ r in E,eR (|r-s|^(-(1/2:O)))<=eR (4*L^(1/2:O)):=by
 have t:E ⊆ Icc (s-L) (s+L):=λ r hr=>(by have h:=abs_le.mp (hEsub r hr);exact ⟨by linarith,by linarith⟩);have v:=lintegral_mono_set (μ:=vl) (f:=λ r:O=>eR (|r-s|^(-(1/2:O)))) t;refine v.trans ?_;have h0:IntervalIntegrable (λ u:O=>u^(-(1/2:O))) vl 0 L:=intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:O) < -(1/2:O));have M:IgO (λ u:O=>u^(-(1/2:O))) (Ioc 0 L) vl:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp h0;have T:∫ u in Ioc 0 L,u^(-(1/2:O))=2*L^(1/2:O):=(by rw[← iIOL hL.le,integral_rpow (Or.inl (by norm_num:-(1:O) < -(1/2:O)))];norm_num [rZR (by norm_num:(1/2:O)≠0)];ring);let a:O->O:=(Ioc 0 L).indicator (λ u:O=>u^(-(1/2:O)));have b:Integrable a vl:=(iiIff mIoc).mpr M;have g:Integrable (λ u:O=>a (-u)) vl:=b.comp_neg;have N:Integrable (λ u:O=>a u+a (-u)) vl:=b.add g;have S:∫ u:O,(a u+a (-u))=4*L^(1/2:O):=(by rw[iAd b g,integral_neg_eq_self a vl,iInd mIoc,T];ring);have x:Integrable (λ r:O=>a (r-s)+a (-(r-s))) vl:=N.comp_sub_right s;have y:∫ r:O,(a (r-s)+a (-(r-s)))=4*L^(1/2:O):=(by rw[integral_sub_right_eq_self (λ u=>a u+a (-u)) s,S]);have q:(λ r:O=>(Icc (s-L) (s+L)).indicator (λ r=>|r-s|^(-(1/2:O))) r)=ᵐ[vl] λ r:O=>a (r-s)+a (-(r-s)):=by
  have p:∀ᵐ r:O ∂vl,r≠s:=measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s);filter_upwards [p] with r n
  by_cases hmem:r∈Icc (s-L) (s+L)
  ·rw[iM hmem]
   rcases lt_or_gt_of_ne n with c | d
   ·have m:r-s∉Ioc 0 L:=λ h=>not_lt.mpr h.1.le (sub_neg.mpr c)
    have k:-(r-s)∈Ioc 0 L:=⟨by linarith,by linarith[hmem.1]⟩;simp only[a,iNM m,iM k,zero_add];rw[abs_of_neg (sub_neg.mpr c)]
   ·have m:r-s∈Ioc 0 L:=⟨sub_pos.mpr d,by linarith[hmem.2]⟩
    have k:-(r-s)∉Ioc 0 L:=λ h=>by linarith[h.1]
    simp only[a,iM m,iNM k,add_zero];rw[aOP (sub_pos.mpr d)]
  ·rw[iNM hmem]
   have m:r-s∉Ioc 0 L:=λ h=>hmem ⟨by linarith[h.1,hL],by linarith[h.2]⟩;have k:-(r-s)∉Ioc 0 L:=λ h=>hmem ⟨by linarith[h.2],by linarith[h.1,hL]⟩;simp only[a,iNM m,iNM k,add_zero]
 have w:IgO (λ r:O=>|r-s|^(-(1/2:O))) (Icc (s-L) (s+L)) vl:=(iiIff mIcc).mp (x.congr q.symm);have z:∫ r in Icc (s-L) (s+L),|r-s|^(-(1/2:O))=4*L^(1/2:O):=(by rw[← iInd mIcc,iCA q,y]);rw[← z,eFi w (B λ _=>G (abs_nonneg _) _)]
lemma zk {E:Set O} (hEm:MsS E) {L:O} (hL:0<L) (hEdiam:∀s∈E,∀r∈E,|r-s|<=L) {P:O->L2R3} (hP_int:IgO P E vl) (hP1:∀s∈E,Integrable (P s:J->V) vl) {p:O->O} (hp_m:Msb p) (hp_nn:∀s,0<=p s) (hp_ae:∀ᵐ s ∂(vl.restrict E),p s^2=(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)) (hp2_int:IgO (λ s=>p s^2) E vl):‖∫ s in E,q0 (-s) (P s)‖<=2*(4*π)^(-(1/4:O))*L^(1/4:O)*√(∫ s in E,p s^2):=by
 set v:L2R3:=∫ s in E,q0 (-s) (P s);have S:IgO (λ s=>q0 (-s) (P s)) E vl:=qh hP_int;have ha:⟪v,v⟫_V=∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V:=by
  let Lv:L2R3 →L[O] V:=
   {toLinearMap:=
     {toFun:=λ w=>⟪w,v⟫_V
      map_add':=λ w1 w2=>inner_add_left w1 w2 v
      map_smul':=λ r w=>by
       simp only[RingHom.id_apply];change ⟪(r:V) • w,v⟫_V=(r:V)*⟪w,v⟫_V;rw[inner_smul_left,cCjR] }
    cont:=cId.inner H }
  have g:⟪v,v⟫_V=∫ s in E,⟪q0 (-s) (P s),v⟫_V:=(Lv.integral_comp_comm S).symm;rw[g];refine sICF hEm λ s _=>?_;exact ((innerSL V (q0 (-s) (P s))).integral_comp_comm S).symm
 have h4:‖v‖^2=‖⟪v,v⟫_V‖:=(by rw[inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,aON (nN v)]);have h:Integrable (λ z:O × O=>‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_V‖) ((vl.restrict E).prod (vl.restrict E)):=by
  have b:ASM (λ z:O × O=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_V) ((vl.restrict E).prod (vl.restrict E)):=aIn (q1 hP_int.aM).comp_fst (q1 hP_int.aM).comp_snd;exact (hP_int.norm.mul_prod hP_int.norm).mono' b.norm (B λ z=>by
   rw[rN (nN _)]
   calc
    ‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_V‖
     <=‖q0 (-z.1) (P z.1)‖*‖q0 (-z.2) (P z.2)‖:=nILN _ _
    _=‖P z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map])
 have h6:‖v‖^2<=∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖:=by
  rw[h4,ha]
  calc
   ‖∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖
    <=∫ s in E,‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖:=nIL _
   _<=∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖:=by
     have g:IgO (λ s=>‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖) E vl:=by
      have b:ASM (λ s=>∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V) (vl.restrict E):=by
       have hp:ASM (λ z:O × O=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_V) ((vl.restrict E).prod (vl.restrict E)):=aIn (q1 hP_int.aM).comp_fst (q1 hP_int.aM).comp_snd
       exact hp.integral_prod_right'
      exact h.integral_prod_left.mono' b.norm (B λ s=>by
       rw[rN (nN _)];exact nIL _)
     exact iMo g h.integral_prod_left λ s=>nIL _
 have h3:eR (‖v‖^2)<=∫⁻ s in E,∫⁻ r in E,eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖:=(by refine (eRl h6).trans ?_;rw[eFi h.integral_prod_left (B λ s=>Y λ _=>nN _)];refine lintegral_mono_ae ?_;filter_upwards [h.prod_right_ae] with s c;rw[eFi c (B λ _=>nN _)]);have h9:∀ᵐ s ∂(vl.restrict E),∀ᵐ r ∂(vl.restrict E),eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖<=eR ((4*π)^(-(1/2:O))/2)*(eR (|r-s|^(-(1/2:O))*p s^2)+eR (|r-s|^(-(1/2:O))*p r^2)):=by
  filter_upwards [aRM hEm,hp_ae] with s c m;have hn:∀ᵐ r ∂(vl.restrict E),r≠s:=ae_restrict_of_ae (measure_mono_null (λ r k=>by simpa using k) (measure_singleton s));filter_upwards [aRM hEm,hp_ae,hn] with r k n d;have t:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖<=‖P s‖*‖P r‖:=by
   calc
    ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖
     <=‖q0 (-s) (P s)‖*‖q0 (-r) (P r)‖:=nILN _ _
    _=‖P s‖*‖P r‖:=by rw[(q0 _).norm_map,(q0 _).norm_map]
  have u:=wr d (hP1 s c) (hP1 r k);have hq:=rLP (nN _) u (by norm_num:(0:O)<=1/3);have ho:=rLP (nN _) t (by norm_num:(0:O)<=2/3);have hg:0 < |r-s|:=abs_pos.mpr (sub_ne_zero.mpr d);have M:0<=∫ x:J,‖(P s:J->V) x‖:=Y λ _=>nN _;have y:0<=∫ x:J,‖(P r:J->V) x‖:=Y λ _=>nN _;have hu:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖<=(4*π)^(-(1/2:O))*|r-s|^(-(1/2:O))*(p s*p r):=by
   have ht:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖=‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖^(1/3:O)*‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖^(2/3:O):=by
    by_cases h0:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖=0
    ·rw[h0,rZR U,zero_mul]
    ·rw[← rpow_add (lLN (nN _) (Ne.symm h0))];norm_num
   rw[ht];have hx:=mMM hq ho (G (nN _) _) X;refine hx.trans_eq ?_;have hl:(∫ x:J,‖(P s:J->V) x‖)^(1/3:O)*‖P s‖^(2/3:O)=p s:=(by have a:((∫ x:J,‖(P s:J->V) x‖)^(1/3:O)*‖P s‖^(2/3:O))^2=p s^2:=(by rw[m,mPw,← rpow_natCast _ 2,← rpow_mul M,← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num);nlinarith only[a,hp_nn s,mN (G M (1/3:O)) (G (nN (P s)) (2/3:O))]);have hm:(∫ x:J,‖(P r:J->V) x‖)^(1/3:O)*‖P r‖^(2/3:O)=p r:=(by have a:((∫ x:J,‖(P r:J->V) x‖)^(1/3:O)*‖P r‖^(2/3:O))^2=p r^2:=(by rw[n,mPw,← rpow_natCast _ 2,← rpow_mul y,← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num);nlinarith only[a,hp_nn r,mN (G y (1/3:O)) (G (nN (P r)) (2/3:O))]);have T:((4*π*|r-s|)^(-(3/2:O)))^(1/3:O)=(4*π)^(-(1/2:O))*|r-s|^(-(1/2:O)):=(by rw[← rpow_mul X,show -(3/2:O)*(1/3:O)=-(1/2:O) by norm_num,mul_rpow X hg.le])
   rw[mul_rpow X y,mul_rpow X M,T,mul_rpow (nN _) (nN _)];rw[← hl,← hm];ring
  have hv:p s*p r<=(p s^2+p r^2)/2:=(by nlinarith only[Q (p s-p r)]);have hw:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_V‖<=((4*π)^(-(1/2:O))/2)*(|r-s|^(-(1/2:O))*p s^2+|r-s|^(-(1/2:O))*p r^2):=by
   calc
    _<=(4*π)^(-(1/2:O))*|r-s|^(-(1/2:O))*((p s^2+p r^2)/2):=hu.trans (Z hv X)
    _=_:=A
  refine (eRl hw).trans_eq ?_;rw[eRm X,eRa X X]
 have hh:∀(f:O × O->O),Msb f->AEMeasurable (λ z:O × O=>eR (|z.2-z.1|^(-(1/2:O))*f z^2)) ((vl.restrict E).prod (vl.restrict E)):=λ f hf=>eOR.mB.comp_aemeasurable ((((continuous_abs.mB.comp (mSnd.sub mFst)).pow_const _).mul (hf.pow_const 2)).aE);have hb:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)<=eR (4*L^(1/2:O))*eR (∫ s in E,p s^2):=by
  have hk:∀s:O,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)=eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:O))):=λ s=>(by rw[← lCM _ _ eNt];refine lC λ r=>by rw[mK,eRm X]);simp_rw[hk]
  calc
   ∫⁻ s in E,eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:O)))
    <=∫⁻ s in E,eR (p s^2)*eR (4*L^(1/2:O)):=sLM hEm λ s c=>mM' lR (z4 hL (hEdiam s c))
   _=eR (4*L^(1/2:O))*∫⁻ s in E,eR (p s^2):=by
     rw[← lCM _ _ eNt]
     refine lC λ s=>mK _ _
   _=eR (4*L^(1/2:O))*eR (∫ s in E,p s^2):=by rw[eFi hp2_int (B λ _=>Q _)]
 have h5:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2)=∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2):=(by rw[lSwp (hh (λ z=>p z.2) (hp_m.comp mSnd))];refine lC λ s=>lC λ r=>?_;rw[abs_sub_comm]);have hi:eR (‖v‖^2)<=eR (4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2):=by
  calc
   eR (‖v‖^2)
    <=∫⁻ s in E,∫⁻ r in E,eR ((4*π)^(-(1/2:O))/2)*(eR (|r-s|^(-(1/2:O))*p s^2)+eR (|r-s|^(-(1/2:O))*p r^2)):=h3.trans (lintegral_mono_ae (h9.mono λ s c=>lintegral_mono_ae c))
   _=eR ((4*π)^(-(1/2:O))/2)*((∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2))+(∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2))):=by
     have g:∀s,∫⁻ r in E,eR ((4*π)^(-(1/2:O))/2)*(eR (|r-s|^(-(1/2:O))*p s^2)+eR (|r-s|^(-(1/2:O))*p r^2))=eR ((4*π)^(-(1/2:O))/2)*((∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2))+(∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2))):=λ s=>by
      have q:Msb (λ r:O=>eR (|r-s|^(-(1/2:O))*p s^2)):=eOR.mB.comp (((continuous_abs.mB.comp (mId.sub mC)).pow_const _).mul mC)
      rw[lCM _ _ eNt,lAL q.aE]
     simp_rw[g]
     rw[lCM _ _ eNt,lAL (Measurable.lintegral_prod_right' (f:=λ z:O × O=>eR (|z.2-z.1|^(-(1/2:O))*p z.1^2)) (eOR.mB.comp (((continuous_abs.mB.comp (mSnd.sub mFst)).pow_const _).mul ((hp_m.comp mFst).pow_const 2)))).aE]
   _=eR ((4*π)^(-(1/2:O))/2)*(2*∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)):=(by rw[h5,two_mul])
   _<=eR ((4*π)^(-(1/2:O))/2)*(2*(eR (4*L^(1/2:O))*eR (∫ s in E,p s^2))):=mM' lR (mM' lR hb)
   _=eR (4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2):=by
     have hd:0<=∫ s in E,p s^2:=Y λ _=>Q _
     rw[show (2:ℝ≥0∞)=eR 2 by norm_num,← eRm X,← eRm U,← eRm X]
     congr 1;ring
 have hc:‖v‖^2<=4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2:=(ENNReal.ofReal_le_ofReal_iff (mN X (Y λ _=>Q _))).mp hi;have N:=rSqL hc;rw[rSqS (nN v)] at N;refine N.trans_eq ?_;have hd:0<=∫ s in E,p s^2:=Y λ _=>Q _;rw[rSqM X,rSqM X,rSqM U,
  show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS U],
  Real.sqrt_eq_rpow ((4*π)^(-(1/2:O))),← rpow_mul X,
  show -(1/2:O)*(1/2:O)=-(1/4:O) by norm_num,
  Real.sqrt_eq_rpow (L^(1/2:O)),← rpow_mul hL.le,
  show (1/2:O)*(1/2:O)=1/4 by norm_num]
lemma zE:∃C > (0:O),∀(j:ℤ) (P Q:O->L2R3),Integrable P vl->Integrable Q vl->(∀s,Integrable (P s:J->V) vl)->Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl->Integrable (λ t=>‖Q t‖^2) vl->‖Tj j P Q‖<=C*(2:O)^(3*(j:O)/4)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))*√(∫ t,‖Q t‖^2):=by
 set b:O:=2*(4*π)^(-(1/4:O));have he:0<b:=X;refine ⟨b,he,λ j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩;let g:=hP_int.aM.mk P;have c:SMs g:=hP_int.aM.stronglyMeasurable_mk;have k:P=ᵐ[vl] g:=hP_int.aM.ae_eq_mk;let p:O->O:=λ s=>(z2 1 (g s)).toReal^(1/3:O)*‖g s‖^(2/3:O);have hm:Msb p:=((wj oP c).ennreal_toReal.pow_const _).mul (c.norm.mB.pow_const _);have hl:∀s,0<=p s:=λ s=>mN (G ENNReal.toReal_nonneg _) (G (nN _) _);have h4:∀ᵐ s,p s^2=(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O):=(by filter_upwards [k] with s hs;dsimp only[p];rw[← hs];have S:(z2 1 (P s)).toReal=∫ x:J,‖(P s:J->V) x‖:=(by unfold z2 wh;simp only[div_one,rpow_one,eR1'];rw[← eFi (hP1 s).norm (B λ _=>nN _),toR (Y λ _=>nN _)]);rw[S,mPw,← rpow_natCast _ 2,← rpow_mul (Y λ _=>nN _),← rpow_natCast _ 2,← rpow_mul (nN _)];norm_num);have h9:Integrable (λ s=>p s^2) vl:=hP12_L2.congr (h4.mono λ s hs=>hs.symm);have hb:(0:O)<(2:O)^j:=X;have M:(2:O)^(j+1)-(2:O)^j=(2:O)^j:=(by rw[zpow_add_one₀ (by norm_num:(2:O)≠0)];ring);let a:O->O:=λ t=>√(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s^2);have ho:MsS {z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have m:∀s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>(by rw[Real.volume_Ico,toR K];linarith[M]);have h5:Integrable (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   have n:Msb (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z):=((hm.comp mSnd).pow_const 2).indicator ho;exact n.aM)]
  refine ⟨B λ s=>?_,?_⟩
  ·have f:(λ t:O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mSo,Set.mem_Ico];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[D h,D (d.mp h)]
    ·rw[iF h,iF (λ h'=>h (d.mpr h'))]
   rw[f];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have f:(λ s:O=>∫ t:O,‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:O)^j*p s^2:=by
    ext s;have q:(λ t:O=>‖({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mSo,Set.mem_Ico];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
     ·rw[D h,D (d.mp h),rN (sN _)]
     ·rw[iF h,iF (λ h'=>h (d.mpr h')),nZ]
    rw[q,iInd measurableSet_Ico,sIC,sEM,Measure.real,m s]
   rw[f];exact h9.cM _
 have T:Integrable (λ t=>a t^2) vl:=by
  refine h5.integral_prod_left.congr (B λ t=>?_);dsimp only[a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),← iInd mIoc];congr 1;ext s;simp only[indicator,mSo,Set.mem_Ioc];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
  ·rw[D h,D (d.mp h)]
  ·rw[iF h,iF (λ h'=>h (d.mpr h'))]
 have hf:ASM a vl:=(by have f:a=λ t=>√(a t^2):=(by ext t;exact (rSqS (rSqN _)).symm);rw[f];exact Real.continuous_sqrt.comp_aestronglyMeasurable T.aM);have hg:∫ t,a t^2=(2:O)^j*∫ s,p s^2:=by
  have u:∫ t,a t^2=∫ z:O × O,({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z ∂(vl.prod vl):=by
   rw[integral_prod _ h5];congr 1;ext t;dsimp only[a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),← iInd mIoc];congr 1;ext s;simp only[indicator,mSo,Set.mem_Ioc];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
   ·rw[D (d.mp h),D h]
   ·rw[iF (λ h'=>h (d.mpr h')),iF h]
  rw[u,integral_prod_symm _ h5];have f:(λ s:O=>∫ t:O,({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:O)^j*p s^2:=by
   ext s;have q:(λ t:O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=(Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mSo,Set.mem_Ico];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j<=t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[D h,D (d.mp h)]
    ·rw[iF h,iF (λ h'=>h (d.mpr h'))]
   rw[q,iInd measurableSet_Ico,sIC,sEM,Measure.real,m s]
  rw[f,iCM]
 have h7:∀t:O,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖<=b*(2:O)^((j:O)/4)*(a t*‖Q t‖):=by
  intro t;set E:=Ioc (t-(2:O)^(j+1)) (t-(2:O)^j);have hi:IgO (λ s=>q0 (-s) (P s)) E vl:=qh hP_int.iO;have hk:(∫ s in E,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V)=⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_V:=by
   let L:L2R3 →L[O] V:=
    {toLinearMap:=
      {toFun:=λ v=>⟪v,q0 (-t) (Q t)⟫_V
       map_add':=λ v w=>inner_add_left v w _
       map_smul':=λ r v=>by
        simp only[RingHom.id_apply];change ⟪(r:V) • v,q0 (-t) (Q t)⟫_V=(r:V)*⟪v,q0 (-t) (Q t)⟫_V;rw[inner_smul_left,cCjR] }
     cont:=cId.inner H }
   exact L.integral_comp_comm hi
  rw[hk];have N:‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖<=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖
     <=‖∫ s in E,q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
    _=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by rw[(q0 (-t)).norm_map]
  have hh:∀s∈E,∀r∈E,|r-s|<=(2:O)^j:=λ s hs r hr=>abs_le.mpr ⟨by linarith[hs.1,hs.2,hr.1,hr.2,M],by linarith[hs.1,hs.2,hr.1,hr.2,M]⟩;have h6:=zk mIoc hb hh hP_int.iO (λ s _=>hP1 s) hm hl (ae_restrict_of_ae h4) h9.iO;have hp:((2:O)^j)^(1/4:O)=(2:O)^((j:O)/4):=(by rw[← rpow_intCast,← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring);rw[hp] at h6
  calc
   ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖
    <=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=N
   _<=(b*(2:O)^((j:O)/4)*a t)*‖Q t‖:=F h6 (nN _)
   _=b*(2:O)^((j:O)/4)*(a t*‖Q t‖):=A
 have ha:Integrable (λ t=>a t*‖Q t‖) vl:=(by refine ((T.add hQ2_L2).cM (1/2:O)).mono' (hf.mul hQ_int.aM.norm) (B λ t=>?_);dsimp only[Pi.add_apply];rw[rN (mN (rSqN _) (nN _))];nlinarith[sN (a t-‖Q t‖)]);have h3:Integrable (λ t=>‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖) vl:=by
  have hc:ASM (λ z:O × O=>({z:O × O | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z) (vl.prod vl):=(aIn (q1 hP_int.aM).comp_snd (q1 hQ_int.aM).comp_fst).indicator ho;have n:ASM (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V) vl:=by
   refine hc.integral_prod_right'.congr (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,mSo,Set.mem_Ioc];have d:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨u,y⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
   ·rw[D h,D (d.mp h)]
   ·rw[iF h,iF (λ h'=>h (d.mpr h'))]
  exact (ha.cM _).mono' n.norm (B λ t=>by
   rw[rN (nN _)];exact h7 t)
 have hn:=z5 hf hQ_int.aM.norm (λ _=>rSqN _) (λ _=>nN _) T hQ2_L2;have hd:∫ s,p s^2=∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O):=iCA h4
 calc
  ‖Tj j P Q‖
   <=∫ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V‖:=nIL _
  _<=∫ t,b*(2:O)^((j:O)/4)*(a t*‖Q t‖):=iMo h3 (ha.cM _) h7
  _=b*(2:O)^((j:O)/4)*∫ t,a t*‖Q t‖:=iCM _ _
  _<=b*(2:O)^((j:O)/4)*(√(∫ t,a t^2)*√(∫ t,‖Q t‖^2)):=Z hn X
  _=b*(2:O)^(3*(j:O)/4)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))*√(∫ t,‖Q t‖^2):=by
    rw[hg,rSqM hb.le,hd]
    have hq:√((2:O)^j)=(2:O)^((j:O)/2):=(by rw[Real.sqrt_eq_rpow,← rpow_intCast,← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring);rw[hq]
    have ht:(2:O)^((j:O)/4)*(2:O)^((j:O)/2)=(2:O)^(3*(j:O)/4):=by rw[← rpow_add (by norm_num:(0:O)<2)];congr 1;ring
    calc
     b*(2:O)^((j:O)/4)*((2:O)^((j:O)/2)*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))*√(∫ t,‖Q t‖^2))
      =b*((2:O)^((j:O)/4)*(2:O)^((j:O)/2))*√(∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))*√(∫ t,‖Q t‖^2):=A
     _=_:=by rw[ht]
lemma vr:∃C > (0:O),∀(j:ℤ) (P Q:O->L2R3),Integrable P vl->Integrable Q vl->Integrable (λ s=>‖P s‖^2) vl->(∀t,Integrable (Q t:J->V) vl)->Integrable (λ t=>(∫ x:J,‖(Q t:J->V) x‖)^(2/3:O)*‖Q t‖^(4/3:O)) vl->‖Tj j P Q‖<=C*(2:O)^(3*(j:O)/4)*√(∫ s,‖P s‖^2)*√(∫ t,(∫ x:J,‖(Q t:J->V) x‖)^(2/3:O)*‖Q t‖^(4/3:O)):=by
 obtain ⟨C,M,f⟩:=zE;refine ⟨C,M,λ j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩;let a:O->L2R3:=λ s=>wF (Q (-s));let c:O->L2R3:=λ t=>wF (P (-t));have m:Integrable a vl:=wF.integrable_comp hQ_int.comp_neg;have n:Integrable c vl:=wF.integrable_comp hP_int.comp_neg;have u:∀s,Integrable (a s:J->V) vl:=λ s=>((hQ1 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hQ1 (-s)).aM) (B λ x=>by simp)).congr (wp (Q (-s))).symm;have r:∀s,∫ x:J,‖(a s:J->V) x‖=∫ x:J,‖(Q (-s):J->V) x‖:=λ s=>iCA ((wp (Q (-s))).mono λ x hx=>by dsimp only;rw[hx,nCj])
 have w:Integrable (λ s=>(∫ x:J,‖(a s:J->V) x‖)^(2/3:O)*‖a s‖^(4/3:O)) vl:=(by have b:(λ s=>(∫ x:J,‖(a s:J->V) x‖)^(2/3:O)*‖a s‖^(4/3:O))=λ s=>(∫ x:J,‖(Q (-s):J->V) x‖)^(2/3:O)*‖Q (-s)‖^(4/3:O):=(by ext s;rw[r s,zo]);rw[b];exact hQ12_L2.comp_neg);have v:Integrable (λ t=>‖c t‖^2) vl:=(by have b:(λ t=>‖c t‖^2)=λ t=>‖P (-t)‖^2:=(by ext t;rw[zo]);rw[b];exact hP2_L2.comp_neg);have T:Tj j P Q=Tj j a c:=by
  set D:Set (O × O):={z | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have p:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have h3:Integrable (λ z:O × O=>D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z) (vl.prod vl):=by
   have d:=(aIn (𝕜:=V) (q1 hP_int.aM).comp_snd (q1 hQ_int.aM).comp_fst).indicator p;refine (hQ_int.norm.mul_prod hP_int.norm).mono' d (B λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mK]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have N:Tj j P Q=∫ z:O × O,D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z ∂(vl.prod vl):=by
   rw[integral_prod _ h3];dsimp only[Tj];refine iCA (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mSo,Set.mem_Ioc]
   by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
   ·rw[iP ⟨by linarith[h.2],by linarith[h.1]⟩,iP h]
   ·rw[E (λ h'=>h ⟨by linarith[h'.2],by linarith[h'.1]⟩),E h]
  let e:O × O ≃ᵐ O × O:=(MeasurableEquiv.prodComm).trans ((MeasurableEquiv.neg O).prodCongr (MeasurableEquiv.neg O));have y:MeasurePreserving e (vl.prod vl) (vl.prod vl):=Measure.measurePreserving_swap.trans ((Measure.measurePreserving_neg vl).prod (Measure.measurePreserving_neg vl));rw[N,← y.integral_comp e.measurableEmbedding];have h5:Integrable (λ z:O × O=>D.indicator (λ z=>⟪q0 (-z.2) (a z.2),q0 (-z.1) (c z.1)⟫_V) z) (vl.prod vl):=by
   have d:=(aIn (𝕜:=V) (q1 m.aM).comp_snd (q1 n.aM).comp_fst).indicator p;refine (n.norm.mul_prod m.norm).mono' d (B λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (a z.2)‖*‖q0 (-z.1) (c z.1)‖:=nILN _ _
     _=‖c z.1‖*‖a z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mK]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have S:Tj j a c=∫ z:O × O,D.indicator (λ z=>⟪q0 (-z.2) (a z.2),q0 (-z.1) (c z.1)⟫_V) z ∂(vl.prod vl):=by
   rw[integral_prod _ h5];dsimp only[Tj];refine iCA (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mSo,Set.mem_Ioc]
   by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
   ·rw[iP ⟨by linarith[h.2],by linarith[h.1]⟩,iP h]
   ·rw[E (λ h'=>h ⟨by linarith[h'.2],by linarith[h'.1]⟩),E h]
  rw[S];refine iCA (B λ z=>?_);dsimp only;have h6:e z=(-z.2,-z.1):=rfl;rw[h6];have q:((-z.2,-z.1)∈D)↔(z∈D):=by simp only[D,mSo,sub_neg_eq_add,show -z.2+z.1=z.1-z.2 by ring]
  by_cases hz:z∈D
  ·rw[iM (q.mpr hz),iM hz]
   dsimp only[a,c];rw[neg_neg,neg_neg,← zF z.2,← zF z.1,vG]
  ·rw[iNM (λ h=>hz (q.mp h)),iNM hz]
 rw[T];have h:=f j a c m n u w v;have k:∫ s,(∫ x:J,‖(a s:J->V) x‖)^(2/3:O)*‖a s‖^(4/3:O)=∫ t,(∫ x:J,‖(Q t:J->V) x‖)^(2/3:O)*‖Q t‖^(4/3:O):=(by have b:(λ s=>(∫ x:J,‖(a s:J->V) x‖)^(2/3:O)*‖a s‖^(4/3:O))=λ s=>(∫ x:J,‖(Q (-s):J->V) x‖)^(2/3:O)*‖Q (-s)‖^(4/3:O):=(by ext s;rw[r s,zo]);rw[b];exact integral_neg_eq_self (λ t=>(∫ x:J,‖(Q t:J->V) x‖)^(2/3:O)*‖Q t‖^(4/3:O)) vl);have g:∫ t,‖c t‖^2=∫ s,‖P s‖^2:=(by have b:(λ t=>‖c t‖^2)=λ t=>‖P (-t)‖^2:=(by ext t;rw[zo]);rw[b];exact integral_neg_eq_self (λ s=>‖P s‖^2) vl);rw[k,g] at h;linarith only[h]
lemma vp (S:Finset ℤ) (k m:ℤ):∑ j∈S,min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))<=7*(2:O)^(-|(k:O)-(m:O)|/25):=by
 set X:O:=((k:O)+(m:O))/5;set Y:O:=min (k:O) (m:O)/5;have hr:X-2*Y=|(k:O)-(m:O)|/5:=by
  dsimp only[X,Y];rcases le_total (k:O) (m:O) with hv | ht
  ·rw[min_eq_left hv,abs_of_nonpos K];ring
  ·rw[min_eq_right ht,aON K];ring
 set p:O:=-(8/5:O)*X-(4/5:O)*Y;set a:ℤ:=Int.floor p;have hk:(a:O)<=p:=Int.floor_le p;have hl:p<(a:O)+1:=Int.lt_floor_add_one p;have hf:-p/2-X=-|(k:O)-(m:O)|/25:=(by dsimp only[p];linarith[hr]);have he:3*p/4+(X+Y)=-|(k:O)-(m:O)|/25:=(by dsimp only[p];linarith[hr]);have h8:∀(r:O),0<=r->r<1->∀(T:Finset ℕ),∑ n∈T,r^n<=(1-r)⁻¹:=by
  intro r M hs T;obtain ⟨N,hN⟩:∃N:ℕ,T ⊆ Finset.range N:=(by refine ⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr ?_⟩;exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))
  calc
   ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=fSLS hN (λ _ _ _=>pNN M _)
   _=(1-r^N)/(1-r):=by rw[geom_sum_eq hs.ne,← neg_div_neg_eq];ring
   _<=1/(1-r):=dLD (by linarith[pNN M N]) K
   _=(1-r)⁻¹:=one_div _
 set d:=S.filter (λ j=>a<j);set g:=S.filter (λ j=>j<=a);have ha:∑ j∈S,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))=(∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y))))+(∑ j∈g,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))):=by
  have hi:Disjoint d g:=Finset.disjoint_filter.mpr λ j _ z y=>not_lt_of_ge y z;have h9:d ∪ g=S:=by
   ext j;simp only[d,g,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   ·intro h;rcases lt_or_ge a j with hu | hw
    ·exact Or.inl ⟨h,hu⟩
    ·exact Or.inr ⟨h,hw⟩
  rw[← Finset.sum_union hi,h9]
 have hc:(2:O)^(-(1/2:O))<1:=Real.rpow_lt_one_of_one_lt_of_neg U U;have hb:(2:O)^(-(3/4:O))<1:=Real.rpow_lt_one_of_one_lt_of_neg U U;have hh:(1-(2:O)^(-(1/2:O)))⁻¹<=4:=by
  rw[inv_le_iff_one_le_mul₀ K];have p0:((2:O)^(-(1/2:O)))^2=1/2:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2)];norm_num
  have hm:(2:O)^(-(1/2:O))<=3/4:=(by nlinarith[Q ((2:O)^(-(1/2:O))-3/4),G (by norm_num:(0:O)<=2) (-(1/2:O))]);linarith
 have hg:(1-(2:O)^(-(3/4:O)))⁻¹<=3:=by
  rw[inv_le_iff_one_le_mul₀ K];have h4:((2:O)^(-(3/4:O)))^4=1/8:=by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2)];norm_num
  have ho:(2:O)^(-(3/4:O))<=2/3:=by
   have hz:0<=(2:O)^(-(3/4:O)):=P0
   by_contra hgt;push_neg at hgt
   have h7:(2/3:O)^4<((2:O)^(-(3/4:O)))^4:=pow_lt_pow_left₀ hgt U U;rw[h4] at h7;norm_num at h7
  linarith
 have p2:∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))<=4*(2:O)^(-|(k:O)-(m:O)|/25):=by
  let s:ℤ->ℕ:=λ j=>(j-(a+1)).toNat;have hd:Set.InjOn s (d:Set ℤ):=(by intro u w t v x;have z:a+1<=u:=iA1 (fFm w).2;have y:a+1<=t:=iA1 (fFm v).2;dsimp only[s] at x;have hy:((u-(a+1)).toNat:ℤ)=u-(a+1):=iTN (by omega);have hx:((t-(a+1)).toNat:ℤ)=t-(a+1):=iTN (by omega);omega)
  calc
   ∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))
    <=∑ j∈d,(2:O)^(-|(k:O)-(m:O)|/25)*((2:O)^(-(1/2:O)))^(s j):=by
     refine fSL λ j hj=>(min_le_left _ _).trans ?_
     have hq:a+1<=j:=iA1 (fFm hj).2
     have c:(s j:O)=(j:O)-((a:O)+1):=by
      dsimp only[s]
      have z:((j-(a+1)).toNat:ℤ)=j-(a+1):=iTN (by omega)
      have y:((j-(a+1)).toNat:O)=((j-(a+1):ℤ):O):=(by exact_mod_cast z);rw[y];push_cast;ring
     rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2),← rpow_add (by norm_num:(0:O)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) ?_
     rw[c,← hf];linarith
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ j∈d,((2:O)^(-(1/2:O)))^(s j):=by rw[fMS]
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ n∈d.image s,((2:O)^(-(1/2:O)))^n:=by rw[Finset.sum_image hd]
   _<=(2:O)^(-|(k:O)-(m:O)|/25)*(1-(2:O)^(-(1/2:O)))⁻¹:=Z (h8 _ P0 hc _) P0
   _<=4*(2:O)^(-|(k:O)-(m:O)|/25):=by rw[mK 4];exact Z hh P0
 have p1:∑ j∈g,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))<=3*(2:O)^(-|(k:O)-(m:O)|/25):=by
  let q:ℤ->ℕ:=λ j=>(a-j).toNat;have hd:Set.InjOn q (g:Set ℤ):=(by intro u w t v x;have z:u<=a:=(fFm w).2;have y:t<=a:=(fFm v).2;dsimp only[q] at x;have hy:((a-u).toNat:ℤ)=a-u:=iTN (by omega);have hx:((a-t).toNat:ℤ)=a-t:=iTN (by omega);omega)
  calc
   ∑ j∈g,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))
    <=∑ j∈g,(2:O)^(-|(k:O)-(m:O)|/25)*((2:O)^(-(3/4:O)))^(q j):=by
     refine fSL λ j hj=>(min_le_right _ _).trans ?_
     have hp:j<=a:=(fFm hj).2
     have b:(q j:O)=(a:O)-(j:O):=by
      dsimp only[q]
      have z:((a-j).toNat:ℤ)=a-j:=iTN (by omega)
      have y:((a-j).toNat:O)=((a-j:ℤ):O):=(by exact_mod_cast z);rw[y];push_cast;ring
     rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2),← rpow_add (by norm_num:(0:O)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) ?_
     rw[b,← he];linarith
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ j∈g,((2:O)^(-(3/4:O)))^(q j):=by rw[fMS]
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ n∈g.image q,((2:O)^(-(3/4:O)))^n:=by rw[Finset.sum_image hd]
   _<=(2:O)^(-|(k:O)-(m:O)|/25)*(1-(2:O)^(-(3/4:O)))⁻¹:=Z (h8 _ P0 hb _) P0
   _<=3*(2:O)^(-|(k:O)-(m:O)|/25):=by rw[mK 3];exact Z hg P0
 have h6:((k:O)+(m:O)+min (k:O) (m:O))/5=X+Y:=(by dsimp only[X,Y];ring);rw[h6];change ∑ j∈S,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))<=_;rw[ha];linarith
lemma vB (K₀:ℕ) {A B:ℤ->O} (hA:∀k,0<=A k) (hB:∀m,0<=B m):∑ k∈fIcc (-(K₀:ℤ)) K₀,∑ m∈fIcc (-(K₀:ℤ)) K₀,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)<=80*√(∑ k∈fIcc (-(K₀:ℤ)) K₀,A k^2)*√(∑ m∈fIcc (-(K₀:ℤ)) K₀,B m^2):=by
 set S:=fIcc (-(K₀:ℤ)) K₀;set r:O:=(2:O)^(-(1/25:O));have x:0<=r:=X;have hc:r<1:=Real.rpow_lt_one_of_one_lt_of_neg U U;have hi:(1-r)⁻¹<=39:=by
  rw[inv_le_iff_one_le_mul₀ K];have hj:r<=38/39:=by
   by_contra hgt;push_neg at hgt
   have M:(38/39:O)^25<r^25:=pow_lt_pow_left₀ hgt U U;have hg:r^25=1/2:=(by dsimp only[r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2)];norm_num);rw[hg] at M;norm_num at M
  linarith
 have hb:∀k:ℤ,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)<=80:=by
  intro k;have h4:∀(T:Finset ℕ),∑ n∈T,r^n<=(1-r)⁻¹:=by
   intro T;obtain ⟨N,hN⟩:∃N:ℕ,T ⊆ Finset.range N:=⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
   calc
    ∑ n∈T,r^n<=∑ n∈Finset.range N,r^n:=fSLS hN (λ _ _ _=>pNN x _)
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq hc.ne,← neg_div_neg_eq];ring
    _<=1/(1-r):=dLD (by linarith[pNN x N]) K
    _=(1-r)⁻¹:=one_div _
  set g:=S.filter (λ m=>k<=m);set d:=S.filter (λ m=>m<k);have h6:∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)=(∑ m∈g,(2:O)^(-|(k:O)-(m:O)|/25))+(∑ m∈d,(2:O)^(-|(k:O)-(m:O)|/25)):=by
   have hd:Disjoint g d:=Finset.disjoint_filter.mpr λ m _ h1 h2=>not_lt_of_ge h1 h2;have h5:g ∪ d=S:=by
    ext m;simp only[g,d,Finset.mem_union,Finset.mem_filter];constructor
    ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    ·intro h;rcases le_or_gt k m with hq | hp
     ·exact Or.inl ⟨h,hq⟩
     ·exact Or.inr ⟨h,hp⟩
   rw[← Finset.sum_union hd,h5]
  have h1:∑ m∈g,(2:O)^(-|(k:O)-(m:O)|/25)<=(1-r)⁻¹:=by
   let u:ℤ->ℕ:=λ m=>(m-k).toNat;have h7:Set.InjOn u (g:Set ℤ):=(by intro w q v p b;have ht:=(fFm q).2;have s:=(fFm p).2;dsimp only[u] at b;have a1:((w-k).toNat:ℤ)=w-k:=iTN (by omega);have a2:((v-k).toNat:ℤ)=v-k:=iTN (by omega);omega);have b:∑ m∈g,(2:O)^(-|(k:O)-(m:O)|/25)=∑ m∈g,r^(u m):=by
    refine fSC rfl λ m hm=>?_;have hx:k<=m:=(fFm hm).2;have ho:(u m:O)=(m:O)-(k:O):=by
     dsimp only[u];have a1:((m-k).toNat:ℤ)=m-k:=iTN (by omega);have a2:((m-k).toNat:O)=((m-k:ℤ):O):=by exact_mod_cast a1
     rw[a2];push_cast;ring
    have h8:|(k:O)-(m:O)|=(m:O)-(k:O):=(by rw[abs_of_nonpos (by exact_mod_cast (show k-m<=0 by omega))];ring);dsimp only[r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2),ho,h8];congr 1;ring
   rw[b,← Finset.sum_image h7];exact h4 _
  have h2:∑ m∈d,(2:O)^(-|(k:O)-(m:O)|/25)<=(1-r)⁻¹:=by
   let t:ℤ->ℕ:=λ m=>(k-m).toNat;have h7:Set.InjOn t (d:Set ℤ):=(by intro w q v p b;have ht:=(fFm q).2;have s:=(fFm p).2;dsimp only[t] at b;have a1:((k-w).toNat:ℤ)=k-w:=iTN (by omega);have a2:((k-v).toNat:ℤ)=k-v:=iTN (by omega);omega);have b:∑ m∈d,(2:O)^(-|(k:O)-(m:O)|/25)=∑ m∈d,r^(t m):=by
    refine fSC rfl λ m hm=>?_;have hw:m<k:=(fFm hm).2;have hl:(t m:O)=(k:O)-(m:O):=by
     dsimp only[t];have a1:((k-m).toNat:ℤ)=k-m:=iTN (by omega);have a2:((k-m).toNat:O)=((k-m:ℤ):O):=by exact_mod_cast a1
     rw[a2];push_cast;ring
    have h8:|(k:O)-(m:O)|=(k:O)-(m:O):=aON (by exact_mod_cast (show 0<=k-m by omega));dsimp only[r];rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2),hl,h8];congr 1;ring
   rw[b,← Finset.sum_image h7];exact h4 _
  rw[h6];linarith
 have hh:∀a > (0:O),∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)<=80*((a/2)*(∑ k∈S,A k^2)+(1/(2*a))*(∑ m∈S,B m^2)):=by
  intro a c
  calc
   ∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)
    <=∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*((a/2)*A k^2+(1/(2*a))*B m^2):=by
     refine fSL λ k _=>fSL λ m _=>Z ?_ X
     have hv:0<=(a*A k-B m)^2/(2*a):=dNN (Q _) X
     have hu:(a/2)*A k^2+(1/(2*a))*B m^2-A k*B m=(a*A k-B m)^2/(2*a):=(by field_simp[c.ne'];ring);linarith
   _=(a/2)*(∑ k∈S,A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25))+(1/(2*a))*(∑ m∈S,B m^2*∑ k∈S,(2:O)^(-|(m:O)-(k:O)|/25)):=by
     have h1:∀k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*((a/2)*A k^2+(1/(2*a))*B m^2)=(a/2)*(A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25))+(1/(2*a))*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*B m^2:=λ k _=>by
      simp_rw[mul_add,fSA]
      have:∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(a/2*A k^2)=a/2*(A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)):=(by rw[← fSm];ring)
      have s:∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(1/(2*a)*B m^2)=1/(2*a)*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*B m^2:=(by rw[fMS];refine fSC rfl λ m _=>Rg)
      rw[this,s]
     rw[fSC rfl h1,fSA,← fMS,← fMS]
     congr 2
     rw[Finset.sum_comm]
     refine fSC rfl λ m _=>?_
     rw[fMS]
     refine fSC rfl λ k _=>?_
     rw[abs_sub_comm];ring
   _<=(a/2)*(∑ k∈S,A k^2*80)+(1/(2*a))*(∑ m∈S,B m^2*80):=(by refine aLL (Z (fSL λ k _=>Z (hb k) (Q _)) X) (Z (fSL λ m _=>Z (hb m) (Q _)) X))
   _=80*((a/2)*(∑ k∈S,A k^2)+(1/(2*a))*(∑ m∈S,B m^2)):=by rw[← fSm,← fSm];ring
 set SA:=∑ k∈S,A k^2;set SB:=∑ m∈S,B m^2;have z:0<=SA:=fSN λ _ _=>Q _;have y:0<=SB:=fSN λ _ _=>Q _
 by_cases hSA0:SA=0
 ·have hs:∀k∈S,A k=0:=λ k hk=>sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>Q _)).mp hSA0 k hk)
  rw[hSA0,Real.sqrt_zero,C,zero_mul];have:∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)=0:=fSZ λ k hk=>fSZ λ m _=>by rw[hs k hk,zero_mul,C]
  linarith
 ·by_cases hSB0:SB=0
  ·have hr:∀m∈S,B m=0:=λ m hm=>sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>Q _)).mp hSB0 m hm)
   rw[hSB0,Real.sqrt_zero,C];have:∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)=0:=fSZ λ k _=>fSZ λ m hm=>by rw[hr m hm,C,C]
   linarith
  ·have h3:0<SA:=lLN z (Ne.symm hSA0)
   have h0:0<SB:=lLN y (Ne.symm hSB0);set a:=√SB/√SA;refine (hh a (div_pos (rSp h0) (rSp h3))).trans_eq ?_;have hf:=Real.mul_self_sqrt z;have he:=Real.mul_self_sqrt y;have ha:√SA≠0:=(rSp h3).ne';have h9:√SB≠0:=(rSp h0).ne';dsimp only[a];field_simp[ha,h9];nlinarith[hf,he]
def q5 (F:O->J->V) (k:ℤ) (s:O) (x:J):V:=
 let c:=(∫ y:J,‖F s y‖^(6/5:O))^(5/6:O)
 if 0<c/\(2:O)^k*c<=‖F s x‖/\‖F s x‖<(2:O)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma wz:∃C_KT > (0:O),∀(a b:O),a<=b->∀(F G:O->J->V),Msb (uncurry F)->Msb (uncurry G)->(∀s∉Icc a b,F s=0)->(∀t∉Icc a b,G t=0)->(∀s,MemLp (F s) 2 vl)->(∀t,MemLp (G t) 2 vl)->Integrable (λ s=>‖q6 (F s)‖) vl->Integrable (λ t=>‖q6 (G t)‖) vl->(∀s,Integrable (λ x:J=>‖F s x‖^(6/5:O)) vl)->(∀t,Integrable (λ x:J=>‖G t x‖^(6/5:O)) vl)->Integrable (λ s=>(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O)) vl->Integrable (λ t=>(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)) vl->‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_V‖<=C_KT*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by
 obtain ⟨y7,y9,xy⟩:=zE;obtain ⟨y8,ya,xz⟩:=vr;set C0:O:=max ((4*π)^(-(3/2:O))) (max y7 y8);have vz:0<C0:=lt_of_lt_of_le X (lML _ _);set C_KT:O:=4*C0*7*80;have pz:0<C_KT:=X;refine ⟨C_KT,pz,λ a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩;let cF:O->O:=λ s=>(∫ x:J,‖F s x‖^(6/5:O))^(5/6:O);let cG:O->O:=λ t=>(∫ x:J,‖G t x‖^(6/5:O))^(5/6:O);have xc:Msb cF:=(by have h1:Msb (λ s=>∫ x:J,‖F s x‖^(6/5:O)):=((cNm hFm).pow_const (6/5:O)).sM.integral_prod_right.mB;exact h1.pow_const (5/6:O));have xb:Msb cG:=(by have h1:Msb (λ t=>∫ x:J,‖G t x‖^(6/5:O)):=((cNm hGm).pow_const (6/5:O)).sM.integral_prod_right.mB;exact h1.pow_const (5/6:O));have he:∀(H:O->J->V),Msb (uncurry H)->(∀s∉Icc a b,H s=0)->(∀s,MemLp (H s) 2 vl)->(∀s,Integrable (λ x:J=>‖H s x‖^(6/5:O)) vl)->Integrable (λ s=>(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O)) vl->
   let f:O->O:=λ s=>(∫ x:J,‖H s x‖^(6/5:O))^(5/6:O);let w:ℤ->O->O:=λ k s=>if 0<f s then (2:O)^((6:O)*(k:O)/5)*(vl {x:J | (2:O)^k*f s<=‖H s x‖/\‖H s x‖<(2:O)^(k+1)*f s}).toReal else 0
   ∀k:ℤ,Msb (uncurry (q5 H k))/\(∀s,MemLp (q5 H k s) 2 vl)/\Integrable (λ s=>q6 (q5 H k s)) vl/\Msb (w k)/\(∀s,0<=w k s/\w k s<=1)/\Integrable (λ s=>f s^2*w k s) vl/\(∀s,Integrable (q5 H k s) vl)/\(∀s,Integrable (λ x:J=>‖q5 H k s x‖^(3/2:O)) vl)/\Integrable (λ s=>(∫ x:J,‖q5 H k s x‖)^2) vl/\Integrable (λ s=>(∫ x:J,‖q5 H k s x‖^(3/2:O))^(4/3:O)) vl/\Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl/\(∫ s,(∫ x:J,‖q5 H k s x‖)^2)<=4*((2:O)^(-(k:O)/5))^2*∫ s,f s^2*w k s/\(∫ s,(∫ x:J,‖q5 H k s x‖^(3/2:O))^(4/3:O))<=4*((2:O)^((k:O)/5))^2*∫ s,f s^2*w k s/\(∫ s,‖q6 (q5 H k s)‖^2)<=4*((2:O)^(2*(k:O)/5))^2*∫ s,f s^2*w k s:=by
  intro H xn xp xo N xk f w k;have pi:Msb f:=(((cNm xn).pow_const (6/5:O)).sM.integral_prod_right.mB).pow_const (5/6:O);have v3:∀s,0<=f s:=λ s=>rNN (Y λ _=>rNN (nN _) _) _;have v2:∀s,f s^2=(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O):=λ s=>(by dsimp only[f];rw[← rpow_natCast,← rpow_mul (Y λ _=>rNN (nN _) _)];congr 1;norm_num);have v4:∀s,f s^(6/5:O)=∫ x:J,‖H s x‖^(6/5:O):=λ s=>(by dsimp only[f];rw[← rpow_mul (Y λ _=>rNN (nN _) _)];norm_num);let pf:Set (O × J):={p | 0<f p.1/\(2:O)^k*f p.1<=‖H p.1 p.2‖/\‖H p.1 p.2‖<(2:O)^(k+1)*f p.1};have pk:MsS pf:=(mLt mC (pi.comp mFst)).inter ((mLe (mC.mul (pi.comp mFst)) (cNm xn)).inter (mLt (cNm xn) (mC.mul (pi.comp mFst))));have hd:Msb (uncurry (q5 H k)):=(by have q:uncurry (q5 H k)=pf.indicator (uncurry H):=(by ext ⟨s,x⟩;simp[q5,pf,f,indicator]);rw[q];exact xn.indicator pk);have uv:∀s x,‖q5 H k s x‖<=‖H s x‖:=λ s x=>by
   dsimp only[q5];split_ifs
   ·exact L
   ·rw[nZ];exact nN _
  have pq:∀s,MemLp (q5 H k s) 2 vl:=λ s=>(xo s).mono (hd.comp (mC.prodMk mId)).aM (B λ x=>uv s x);let Ek:O->Set J:=λ s=>{x:J | (2:O)^k*f s<=‖H s x‖/\‖H s x‖<(2:O)^(k+1)*f s};have hi:∀s,MsS (Ek s):=λ s=>(mLe mC (cNm (xn.comp (mC.prodMk mId)))).inter (mLt (cNm (xn.comp (mC.prodMk mId))) mC);have pg:∀s,0<f s->vl (Ek s)<=eR ((2:O)^(-(6:O)*(k:O)/5)):=λ s hcs=>by
   have h7:eR (((2:O)^k*f s)^(6/5:O))*vl (Ek s)<=∫⁻ x,eR (‖H s x‖^(6/5:O)):=by
    calc
     eR (((2:O)^k*f s)^(6/5:O))*vl (Ek s)
      =∫⁻ x in Ek s,eR (((2:O)^k*f s)^(6/5:O)):=by rw[setLIntegral_const]
     _<=∫⁻ x in Ek s,eR (‖H s x‖^(6/5:O)):=by
       refine sLM (hi s) λ x hx=>eRl ?_
       exact rLP X hx.1 U
     _<=∫⁻ x,eR (‖H s x‖^(6/5:O)):=setLIntegral_le_lintegral _ _
   have uc:∫⁻ x,eR (‖H s x‖^(6/5:O))=eR (f s^(6/5:O)):=(by rw[← eFi (N s) (B λ _=>rNN (nN _) _),v4 s]);rw[uc,mul_rpow X hcs.le,eRm X] at h7;have v1:eR (f s^(6/5:O))≠0:=(eRpos.mpr (rpow_pos_of_pos hcs _)).ne';have v0:eR (f s^(6/5:O))≠⊤:=eNt;have u0:(0:O)<((2:O)^k)^(6/5:O):=X;have vb:eR (((2:O)^k)^(6/5:O))≠0:=(eRpos.mpr u0).ne';have m0:eR (((2:O)^k)^(6/5:O))*vl (Ek s)<=1:=(by have h1:eR (f s^(6/5:O))*(eR (((2:O)^k)^(6/5:O))*vl (Ek s))<=eR (f s^(6/5:O))*1:=(by rw[mul_one,← mAs,mK (eR (f s^(6/5:O)))];exact h7);exact (ENNReal.mul_le_mul_iff_right v1 v0).mp h1)
   calc
    vl (Ek s)
     =(eR (((2:O)^k)^(6/5:O)))⁻¹*(eR (((2:O)^k)^(6/5:O))*vl (Ek s)):=(by rw[← mAs,ENNReal.inv_mul_cancel vb eNt,e])
    _<=(eR (((2:O)^k)^(6/5:O)))⁻¹*1:=by gcongr
    _=eR ((2:O)^(-(6:O)*(k:O)/5)):=by
      rw[mul_one,← ENNReal.ofReal_inv_of_pos u0]
      congr 1
      rw[← rpow_intCast,← rpow_mul (by norm_num:(0:O)<=2),← rpow_neg (by norm_num:(0:O)<=2)]
      congr 1;ring
  have xw:Msb (w k):=by
   have q:w k=λ s=>(2:O)^((6:O)*(k:O)/5)*(∫⁻ x:J,pf.indicator (λ _=>(1:ℝ≥0∞)) (s,x)).toReal:=by
    ext s;dsimp only[w]
    by_cases hcs:0<f s
    ·rw[iP hcs];congr 2
     rw[← lintegral_indicator_one (hi s)];refine lC λ x=>?_;simp[indicator,Ek,pf,hcs]
    ·rw[E hcs]
     have h0:∀x,pf.indicator (λ _=>(1:ℝ≥0∞)) (s,x)=0:=λ x=>(by simp[indicator,pf,hcs]);simp[h0]
   rw[q];exact mC.mul (Measurable.lintegral_prod_right' (mC.indicator pk)).ennreal_toReal
  have M:∀s,0<=w k s/\w k s<=1:=λ s=>by
   dsimp only[w]
   by_cases hcs:0<f s
   ·rw[iP hcs]
    refine ⟨by positivity,?_⟩;have hv:=ENNReal.toReal_mono eNt (pg s hcs);rw[toR X] at hv
    calc
     (2:O)^((6:O)*(k:O)/5)*(vl (Ek s)).toReal
      <=(2:O)^((6:O)*(k:O)/5)*(2:O)^(-(6:O)*(k:O)/5):=Z hv X
     _=1:=by rw[← rpow_add (by norm_num:(0:O)<2),show (6:O)*(k:O)/5+-(6:O)*(k:O)/5=0 by ring,rpow_zero]
   ·rw[E hcs];exact ⟨L,zero_le_one⟩
  have u:Integrable (λ s=>f s^2*w k s) vl:=(by have ud:Integrable (λ s=>f s^2) vl:=xk.congr (B λ s=>(v2 s).symm);refine ud.mono' ((pi.pow_const 2).mul xw).aM (B λ s=>?_);rw[rN (mN (sN _) (M s).1)];exact mL1 (sN _) (M s).2);have h5:∀(p:O),1<=p->p<=2->∀s,Integrable (λ x:J=>‖q5 H k s x‖^p) vl/\(∫ x:J,‖q5 H k s x‖^p)^(2/p)<=4*((2:O)^((k:O)*(1-6/(5*p))))^2*(f s^2*w k s):=by
   intro p m4 yl s;have xx:0<p:=K
   by_cases hcs:0<f s
   ·have ho:vl (Ek s)≠⊤:=(lt_of_le_of_lt (pg s hcs) ENNReal.ofReal_lt_top).ne
    have p4:Integrable (λ x:J=>(Ek s).indicator (λ _=>((2:O)^(k+1)*f s)^p) x) vl:=(iiIff (hi s)).mpr (iOC (hs:=ho));have u8:Msb (q5 H k s):=hd.comp (mC.prodMk mId);have pp:∀x,‖q5 H k s x‖^p<=(Ek s).indicator (λ _=>((2:O)^(k+1)*f s)^p) x:=λ x=>by
     by_cases hx:x∈Ek s
     ·rw[iM hx]
      have q:q5 H k s x=H s x:=(by dsimp only[q5];rw[iP ⟨hcs,hx.1,hx.2⟩]);rw[q];exact rLP (nN _) hx.2.le xx.le
     ·rw[iNM hx]
      have q:q5 H k s x=0:=(by dsimp only[q5];rw[E (λ h=>hx ⟨h.2.1,h.2.2⟩)]);rw[q,nZ,rZR xx.ne']
    have pr:Integrable (λ x:J=>‖q5 H k s x‖^p) vl:=p4.mono' ((cNm u8).pow_const p).aM (B λ x=>by rw[rN (rNN (nN _) _)];exact pp x)
    refine ⟨pr,?_⟩;have p0:∫ x:J,‖q5 H k s x‖^p<=((2:O)^(k+1)*f s)^p*(vl (Ek s)).toReal:=by
     calc
      ∫ x:J,‖q5 H k s x‖^p
       <=∫ x:J,(Ek s).indicator (λ _=>((2:O)^(k+1)*f s)^p) x:=iMo pr p4 pp
      _=((2:O)^(k+1)*f s)^p*(vl (Ek s)).toReal:=by rw[iInd (hi s),sIC,sEM,Measure.real,mK]
    have u1:(vl (Ek s)).toReal=(2:O)^(-(6:O)*(k:O)/5)*w k s:=by
     dsimp only[w];rw[iP hcs,← mAs,← rpow_add (by norm_num:(0:O)<2),
      show -(6:O)*(k:O)/5+(6:O)*(k:O)/5=0 by ring,rpow_zero,e]
    rw[u1] at p0;have up:((2:O)^(k+1)*f s)^p*((2:O)^(-(6:O)*(k:O)/5)*w k s)=(2:O)^p*(2:O)^((k:O)*(p-6/5))*f s^p*w k s:=by
     rw[zpow_add_one₀ (by norm_num:(2:O)≠0),mK ((2:O)^k) 2,mAs,mul_rpow U X,mul_rpow X hcs.le,← rpow_intCast (2:O) k,← rpow_mul (by norm_num:(0:O)<=2)];have:(2:O)^((k:O)*p)*(2:O)^(-(6:O)*(k:O)/5)=(2:O)^((k:O)*(p-6/5)):=by rw[← rpow_add (by norm_num:(0:O)<2)];congr 1;ring
     calc
      (2:O)^p*((2:O)^((k:O)*p)*f s^p)*((2:O)^(-(6:O)*(k:O)/5)*w k s)
       =(2:O)^p*((2:O)^((k:O)*p)*(2:O)^(-(6:O)*(k:O)/5))*f s^p*w k s:=A
      _=_:=by rw[this]
    rw[up] at p0
    calc
     (∫ x:J,‖q5 H k s x‖^p)^(2/p)
      <=((2:O)^p*(2:O)^((k:O)*(p-6/5))*f s^p*w k s)^(2/p):=rLP (Y λ _=>rNN (nN _) _) p0 X
     _=4*((2:O)^((k:O)*(1-6/(5*p))))^2*f s^2*(w k s)^(2/p):=by
       rw[mul_rpow X (M s).1,mul_rpow X X,mul_rpow X X,← rpow_mul (by norm_num:(0:O)<=2),← rpow_mul (by norm_num:(0:O)<=2),← rpow_mul (v3 s)]
       have h1:p*(2/p)=2:=(by field_simp[xx.ne']);have h2:(2:O)^(p*(2/p))=4:=(by rw[h1];norm_num);have h3:(2:O)^((k:O)*(p-6/5)*(2/p))=((2:O)^((k:O)*(1-6/(5*p))))^2:=(by rw[← rpow_natCast,← rpow_mul (by norm_num:(0:O)<=2)];congr 1;field_simp[xx.ne'];ring);have h4:f s^(p*(2/p))=f s^2:=(by rw[h1,rpow_two]);rw[h2,h3,h4]
     _<=4*((2:O)^((k:O)*(1-6/(5*p))))^2*(f s^2*w k s):=by
       rw[mAs (4*_)]
       refine Z (Z ?_ (sN _)) X
       have x2:(1:O)<=2/p:=(one_le_div xx).mpr yl
       calc
        (w k s)^(2/p)<=(w k s)^(1:O):=rpow_le_rpow_of_exponent_ge' (M s).1 (M s).2 zero_le_one x2
        _=w k s:=rpow_one _
   ·have h0:∀x,q5 H k s x=0:=λ x=>by dsimp only[q5];rw[E (λ h=>hcs h.1)]
    have yy:∀x:J,‖q5 H k s x‖^p=0:=λ x=>by simp[h0 x,rZR xx.ne']
    simp_rw[yy];refine ⟨integrable_zero _ _ _,?_⟩;rw[integral_zero,rZR (by positivity:(2/p:O)≠0)];exact mN X (mN (sN _) (M s).1)
  have vc:∀s,Integrable (q5 H k s) vl:=λ s=>(by have h:=(h5 1 L U s).1;have hm:ASM (q5 H k s) vl:=(hd.comp (mC.prodMk mId)).aM;exact (h.congr (B λ x=>by dsimp only;rw[rpow_one])).mono' hm (B λ _=>L));have ug:∀s,Integrable (λ x:J=>‖q5 H k s x‖^(3/2:O)) vl:=λ s=>(h5 (3/2) U U s).1;have hp:Integrable (λ s=>(∫ x:J,‖q5 H k s x‖)^2) vl:=(by have xi:ASM (λ s=>(∫ x:J,‖q5 H k s x‖)^2) vl:=((show SMs (λ p:O × J=>‖q5 H k p.1 p.2‖) from (cNm hd).sM).integral_prod_right.pow 2).aM;refine (u.cM (4*((2:O)^(-(k:O)/5))^2)).mono' xi (B λ s=>?_);rw[rN (sN _)];have h:=(h5 1 L U s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa[show (k:O)*(1-6/(5*1))=-(k:O)/5 by ring] at h)
  have hf:Integrable (λ s=>(∫ x:J,‖q5 H k s x‖^(3/2:O))^(4/3:O)) vl:=(by have xi:ASM (λ s=>(∫ x:J,‖q5 H k s x‖^(3/2:O))^(4/3:O)) vl:=(((show SMs (λ p:O × J=>‖q5 H k p.1 p.2‖^(3/2:O)) from ((cNm hd).pow_const (3/2:O)).sM).integral_prod_right.mB).pow_const (4/3:O)).aM;refine (u.cM (4*((2:O)^((k:O)/5))^2)).mono' xi (B λ s=>?_);rw[rN (rNN (Y λ _=>rNN (nN _) _) _)];have h:=(h5 (3/2) U U s).2;rwa[show (2:O)/(3/2:O)=4/3 by norm_num,show (k:O)*(1-6/(5*(3/2:O)))=(k:O)/5 by ring] at h)
  have h6:Integrable (λ s=>‖q6 (q5 H k s)‖^2) vl:=(by have xi:ASM (λ s=>‖q6 (q5 H k s)‖^2) vl:=((q7 hd pq).norm.pow 2).aM;refine (u.cM (4*((2:O)^(2*(k:O)/5))^2)).mono' xi (B λ s=>?_);rw[rN (sN _),w6 (pq s)];have h:=(h5 2 U L s).2;simp only[rpow_two,div_self (by norm_num:(2:O)≠0),rpow_one] at h;rwa[show (k:O)*(1-6/(5*2:O))=2*(k:O)/5 by ring] at h)
  have pe:Integrable (λ s=>q6 (q5 H k s)) vl:=by
   have xi:ASM (λ s=>q6 (q5 H k s)) vl:=(q7 hd pq).aM;have vf:∀s∉Icc a b,q6 (q5 H k s)=0:=λ s hs=>(by have h0:q5 H k s=0:=(by ext x;simp[q5,xp s hs]);rw[h0,wt]);have p4:Integrable (λ s=>(Icc a b).indicator (λ s=>1+‖q6 (q5 H k s)‖^2) s) vl:=(iiIff mIcc).mpr ((iOC (hs:=measure_Icc_lt_top.ne)).add h6.iO);refine p4.mono' xi (B λ s=>?_)
   by_cases hs:s∈Icc a b
   ·rw[iM hs];nlinarith[sN (‖q6 (q5 H k s)‖-1)]
   ·rw[iNM hs,vf s hs,nZ]
  have v6:(∫ s,(∫ x:J,‖q5 H k s x‖)^2)<=4*((2:O)^(-(k:O)/5))^2*∫ s,f s^2*w k s:=(by rw[← iCM];refine iMo hp (u.cM _) λ s=>?_;have h:=(h5 1 L U s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa[show (k:O)*(1-6/(5*1))=-(k:O)/5 by ring] at h)
  have ue:(∫ s,(∫ x:J,‖q5 H k s x‖^(3/2:O))^(4/3:O))<=4*((2:O)^((k:O)/5))^2*∫ s,f s^2*w k s:=(by rw[← iCM];refine iMo hf (u.cM _) λ s=>?_;have h:=(h5 (3/2) U U s).2;rwa[show (2:O)/(3/2:O)=4/3 by norm_num,show (k:O)*(1-6/(5*(3/2:O)))=(k:O)/5 by ring] at h)
  have v5:(∫ s,‖q6 (q5 H k s)‖^2)<=4*((2:O)^(2*(k:O)/5))^2*∫ s,f s^2*w k s:=(by rw[← iCM];refine iMo h6 (u.cM _) λ s=>?_;rw[w6 (pq s)];have h:=(h5 2 U L s).2;simp only[rpow_two,div_self (by norm_num:(2:O)≠0),rpow_one] at h;rwa[show (k:O)*(1-6/(5*2:O))=2*(k:O)/5 by ring] at h)
  exact ⟨hd,pq,pe,xw,M,u,vc,ug,hp,hf,h6,v6,ue,v5⟩
 have xm:=he F hFm hFsupp hF2 hF65 hF65_L2;have xq:=he G hGm hGsupp hG2 hG65 hG65_L2;let y1:ℤ->O->O:=λ k s=>if 0<cF s then (2:O)^((6:O)*(k:O)/5)*(vl {x:J | (2:O)^k*cF s<=‖F s x‖/\‖F s x‖<(2:O)^(k+1)*cF s}).toReal else 0;let y0:ℤ->O->O:=λ m t=>if 0<cG t then (2:O)^((6:O)*(m:O)/5)*(vl {x:J | (2:O)^m*cG t<=‖G t x‖/\‖G t x‖<(2:O)^(m+1)*cG t}).toReal else 0;have xs:∀(H:O->J->V),Msb (uncurry H)->(∀s,Integrable (λ x:J=>‖H s x‖^(6/5:O)) vl)->∀(S:Finset ℤ) (s:O),
   let f:=(∫ x:J,‖H s x‖^(6/5:O))^(5/6:O)
   ∑ k∈S,(if 0<f then (2:O)^((6:O)*(k:O)/5)*(vl {x:J | (2:O)^k*f<=‖H s x‖/\‖H s x‖<(2:O)^(k+1)*f}).toReal else 0)<=1:=by
  intro H xn N S s f
  by_cases hcs:0<f
  ·simp only[iP hcs]
   let Ek:ℤ->Set J:=λ k=>{x:J | (2:O)^k*f<=‖H s x‖/\‖H s x‖<(2:O)^(k+1)*f};have hi:∀k,MsS (Ek k):=λ k=>(mLe mC (cNm (xn.comp (mC.prodMk mId)))).inter (mLt (cNm (xn.comp (mC.prodMk mId))) mC);have vs:PairwiseDisjoint (S:Set ℤ) Ek:=by
    intro k1 _ k2 _ xl;dsimp only[Function.onFun];rw[disjoint_left];intro x h1 h2;rcases lt_or_gt_of_ne xl with xt | xu
    ·have xj:k1+1<=k2:=iA1 xt
     have:(2:O)^(k1+1)*f<=(2:O)^k2*f:=mR (zP0 (by norm_num:(1:O)<=2) xj) hcs.le;linarith[h1.2,h2.1]
    ·have xj:k2+1<=k1:=iA1 xu
     have:(2:O)^(k2+1)*f<=(2:O)^k1*f:=mR (zP0 (by norm_num:(1:O)<=2) xj) hcs.le;linarith[h2.2,h1.1]
   have u7:∀k∈S,(2:O)^((6:O)*(k:O)/5)*f^(6/5:O)*(vl (Ek k)).toReal<=∫ x in Ek k,‖H s x‖^(6/5:O):=by
    intro k _;have ho:vl (Ek k)≠⊤:=by
     have h7:eR (((2:O)^k*f)^(6/5:O))*vl (Ek k)<=∫⁻ x,eR (‖H s x‖^(6/5:O)):=by
      calc
       _=∫⁻ x in Ek k,eR (((2:O)^k*f)^(6/5:O)):=by rw[setLIntegral_const]
       _<=∫⁻ x in Ek k,eR (‖H s x‖^(6/5:O)):=sLM (hi k) λ x hx=>eRl (rLP X hx.1 U)
       _<=_:=setLIntegral_le_lintegral _ _
     have x3:∫⁻ x,eR (‖H s x‖^(6/5:O))<⊤:=(by rw[← eFi (N s) (B λ _=>rNN (nN _) _)];exact ENNReal.ofReal_lt_top);intro yb;rw[yb,ENNReal.mul_top (eRpos.mpr X).ne'] at h7;exact not_top_lt (lt_of_le_of_lt h7 x3)
    have uy:(2:O)^((6:O)*(k:O)/5)*f^(6/5:O)=((2:O)^k*f)^(6/5:O):=(by rw[mul_rpow X hcs.le,← rpow_intCast (2:O) k,← rpow_mul (by norm_num:(0:O)<=2)];congr 2;ring);rw[uy]
    calc
     ((2:O)^k*f)^(6/5:O)*(vl (Ek k)).toReal
      =∫ _x in Ek k,((2:O)^k*f)^(6/5:O):=by rw[sIC,sEM,Measure.real,mK]
     _<=∫ x in Ek k,‖H s x‖^(6/5:O):=by
       refine sIM (iOC (hs:=ho)) (N s).iO (hi k) λ x hx=>?_
       exact rLP X hx.1 U
   have u2:f^(6/5:O)*∑ k∈S,(2:O)^((6:O)*(k:O)/5)*(vl (Ek k)).toReal<=f^(6/5:O):=by
    calc
     f^(6/5:O)*∑ k∈S,(2:O)^((6:O)*(k:O)/5)*(vl (Ek k)).toReal
      =∑ k∈S,(2:O)^((6:O)*(k:O)/5)*f^(6/5:O)*(vl (Ek k)).toReal:=by rw[fMS];refine fSC rfl λ k _=>A
     _<=∑ k∈S,∫ x in Ek k,‖H s x‖^(6/5:O):=fSL u7
     _=∫ x in ⋃ k∈S,Ek k,‖H s x‖^(6/5:O):=(integral_biUnion_finset S (λ k _=>hi k) vs (λ k _=>(N s).iO)).symm
     _<=∫ x,‖H s x‖^(6/5:O):=setIntegral_le_integral (N s) (B λ _=>rNN (nN _) _)
     _=f^(6/5:O):=by dsimp only[f];rw[← rpow_mul (Y λ _=>rNN (nN _) _)];norm_num
   exact le_of_mul_le_mul_left (by simpa[mul_one] using u2) (rpow_pos_of_pos hcs (6/5:O))
  ·simp only[E hcs,Finset.sum_const_zero];exact zero_le_one
 let AF:ℤ->O:=λ k=>√(∫ s,cF s^2*y1 k s);let BG:ℤ->O:=λ m=>√(∫ t,cG t^2*y0 m t);have po:∀(H:O->J->V) (xn:Msb (uncurry H)) (xp:∀s∉Icc a b,H s=0) (N:∀s,Integrable (λ x:J=>‖H s x‖^(6/5:O)) vl) (xk:Integrable (λ s=>(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O)) vl),
   let f:O->O:=λ s=>(∫ x:J,‖H s x‖^(6/5:O))^(5/6:O);let w:ℤ->O->O:=λ k s=>if 0<f s then (2:O)^((6:O)*(k:O)/5)*(vl {x:J | (2:O)^k*f s<=‖H s x‖/\‖H s x‖<(2:O)^(k+1)*f s}).toReal else 0
   (∀k s,0<=w k s)->(∀k,Integrable (λ s=>f s^2*w k s) vl)->
   ∀c:ℕ,∑ k∈fIcc (-(c:ℤ)) c,(√(∫ s,f s^2*w k s))^2<=∫ s in Icc a b,(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O):=by
  intro H xn xp N xk f w y3 u c;set S:=fIcc (-(c:ℤ)) c;have ux:∀k∈S,(√(∫ s,f s^2*w k s))^2=∫ s,f s^2*w k s:=λ k _=>Real.sq_sqrt (Y λ s=>mN (sN _) (y3 k s));rw[fSC rfl ux,← intFS S (λ k _=>u k)];have xj:∫ s,∑ k∈S,f s^2*w k s<=∫ s,(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O):=(by refine iMo (iFS S λ k _=>u k) xk λ s=>?_;rw[← fMS];have h1:=xs H xn N S s;have yp:f s^2=(∫ x:J,‖H s x‖^(6/5:O))^(5/3:O):=(by dsimp only[f];rw[← rpow_natCast,← rpow_mul (Y λ _=>rNN (nN _) _)];congr 1;norm_num);rw[← yp];exact mL1 (sN _) h1);refine xj.trans_eq ?_;rw[← iInd mIcc];congr 1;ext s
  by_cases hs:s∈Icc a b
  ·rw[iM hs]
  ·rw[iNM hs,xp s hs]
   simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/3:O)≠0)]
 have u5:∀c:ℕ,∑ k∈fIcc (-(c:ℤ)) c,AF k^2<=∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=po F hFm hFsupp hF65 hF65_L2 (λ k s=>((xm k).2.2.2.2.1 s).1) (λ k=>(xm k).2.2.2.2.2.1);have u4:∀c:ℕ,∑ m∈fIcc (-(c:ℤ)) c,BG m^2<=∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O):=po G hGm hGsupp hG65 hG65_L2 (λ m t=>((xq m).2.2.2.2.1 t).1) (λ m=>(xq m).2.2.2.2.2.1);have pu:∀j k m:ℤ,‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖<=4*C0*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))*(AF k*BG m):=by
  intro j k m;have v:=xm k;have g:=xq m;have xg:√(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^2)<=2*(2:O)^(-(k:O)/5)*AF k:=by
   have q:(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^2)=∫ s,(∫ x:J,‖q5 F k s x‖)^2:=(by congr 1;ext s;congr 1;exact iCA ((qm (v.2.1 s)).mono λ x hx=>by dsimp only;rw[hx]))
   rw[q]
   calc
    √(∫ s,(∫ x:J,‖q5 F k s x‖)^2)
     <=√(4*((2:O)^(-(k:O)/5))^2*∫ s,cF s^2*y1 k s):=rSqL v.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:O)^(-(k:O)/5)*AF k:=by
      rw[rSqM X,rSqM U,
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS U],
       rSqS X]
  have xe:√(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^2)<=2*(2:O)^(-(m:O)/5)*BG m:=by
   have q:(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^2)=∫ t,(∫ x:J,‖q5 G m t x‖)^2:=(by congr 1;ext t;congr 1;exact iCA ((qm (g.2.1 t)).mono λ x hx=>by dsimp only;rw[hx]))
   rw[q]
   calc
    √(∫ t,(∫ x:J,‖q5 G m t x‖)^2)
     <=√(4*((2:O)^(-(m:O)/5))^2*∫ t,cG t^2*y0 m t):=rSqL g.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:O)^(-(m:O)/5)*BG m:=by
      rw[rSqM X,rSqM U,
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS U],
       rSqS X]
  have xf:√(∫ s,‖q6 (q5 F k s)‖^2)<=2*(2:O)^(2*(k:O)/5)*AF k:=by
   calc
    √(∫ s,‖q6 (q5 F k s)‖^2)
     <=√(4*((2:O)^(2*(k:O)/5))^2*∫ s,cF s^2*y1 k s):=rSqL v.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:O)^(2*(k:O)/5)*AF k:=by
      rw[rSqM X,rSqM U,
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS U],
       rSqS X]
  have xd:√(∫ t,‖q6 (q5 G m t)‖^2)<=2*(2:O)^(2*(m:O)/5)*BG m:=by
   calc
    √(∫ t,‖q6 (q5 G m t)‖^2)
     <=√(4*((2:O)^(2*(m:O)/5))^2*∫ t,cG t^2*y0 m t):=rSqL g.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:O)^(2*(m:O)/5)*BG m:=by
      rw[rSqM X,rSqM U,
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS U],
       rSqS X]
  have x6:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖<=4*C0*(2:O)^(-(j:O)/2-((k:O)+(m:O))/5)*(AF k*BG m):=by
   have h1:=vD j v.2.2.1 g.2.2.1 (λ s=>(v.2.2.2.2.2.2.1 s).congr (qm (v.2.1 s)).symm) (λ t=>(g.2.2.2.2.2.2.1 t).congr (qm (g.2.1 t)).symm) (v.2.2.2.2.2.2.2.2.1.congr (B λ s=>by
     dsimp only;congr 1;exact iCA ((qm (v.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
    (g.2.2.2.2.2.2.2.2.1.congr (B λ t=>by
     dsimp only;congr 1;exact iCA ((qm (g.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   refine h1.trans ?_;have m3:(4*π)^(-(3/2:O))<=C0:=lML _ _
   calc
    (4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2)*√(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^2)*√(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^2)
     <=C0*(2:O)^(-(j:O)/2)*(2*(2:O)^(-(k:O)/5)*AF k)*(2*(2:O)^(-(m:O)/5)*BG m):=(by gcongr)
    _=4*C0*((2:O)^(-(j:O)/2)*(2:O)^(-(k:O)/5)*(2:O)^(-(m:O)/5))*(AF k*BG m):=A
    _=4*C0*(2:O)^(-(j:O)/2-((k:O)+(m:O))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:O)<2),← rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have h8:∀(P:O->L2R3) (I1 I2:O),Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^2) vl->Integrable (λ s=>‖P s‖^2) vl->ASM (λ s=>∫ x:J,‖(P s:J->V) x‖) vl->ASM (λ s=>‖P s‖) vl->(∫ s,(∫ x:J,‖(P s:J->V) x‖)^2)<=I1->(∫ s,‖P s‖^2)<=I2->0<=I1->0<=I2->Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl/\(∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))<=I1^(1/3:O)*I2^(2/3:O):=by
   intro P I1 I2 yh yf yg ye yx y6 y4 yt;have p4:Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^2+‖P s‖^2) vl:=yh.add yf;have ur:∀s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)<=(∫ x:J,‖(P s:J->V) x‖)^2+‖P s‖^2:=λ s=>by
    set a:=∫ x:J,‖(P s:J->V) x‖;set b:=‖P s‖;have ha:0<=a:=Y λ _=>nN _;have hb:0<=b:=nN _;rcases le_total a b with h | h
    ·calc
      a^(2/3:O)*b^(4/3:O)<=b^(2/3:O)*b^(4/3:O):=mR (rLP ha h U) (rNN hb _)
      _=b^2:=by
       by_cases hb0:b=0
       ·rw[hb0,rZR U,zero_mul,zero_pow U]
       ·rw[← rpow_add (lLN hb (Ne.symm hb0))];norm_num
      _<=a^2+b^2:=le_add_of_nonneg_left (sN _)
    ·calc
      a^(2/3:O)*b^(4/3:O)<=a^(2/3:O)*a^(4/3:O):=Z (rLP hb h U) (rNN ha _)
      _=a^2:=by
       by_cases ha0:a=0
       ·rw[ha0,rZR U,zero_mul,zero_pow U]
       ·rw[← rpow_add (lLN ha (Ne.symm ha0))];norm_num
      _<=a^2+b^2:=le_add_of_nonneg_right (sN _)
   have vn:Integrable (λ s=>(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl:=p4.mono' (((yg.aE.pow_const _).mul (ye.aE.pow_const _)).aM) (B λ s=>by
     rw[rN (mN (rNN (Y λ _=>nN _) _) (rNN (nN _) _))];exact ur s)
   refine ⟨vn,?_⟩;have vt:Real.HolderConjugate 3 (3/2:O):=by rw[Real.holderConjugate_iff];constructor <;> norm_num
   have x1:=ENNReal.lintegral_mul_le_Lp_mul_Lq vl vt ((yg.aE.pow_const (2/3:O)).ennreal_ofReal) ((ye.aE.pow_const (4/3:O)).ennreal_ofReal);have x0:∫⁻ s,eR ((∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))=eR (∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O)):=(eFi vn (B λ _=>X)).symm;have vq:(∫⁻ s,(eR ((∫ x:J,‖(P s:J->V) x‖)^(2/3:O)))^(3:O))^(1/3:O)<=eR (I1^(1/3:O)):=(by have q:∀s,(eR ((∫ x:J,‖(P s:J->V) x‖)^(2/3:O)))^(3:O)=eR ((∫ x:J,‖(P s:J->V) x‖)^2):=λ s=>(by rw[eRp X U,← rpow_mul (Y λ _=>nN _)];norm_num);simp_rw[q];rw[← eFi yh (B λ _=>sN _),eRp (Y λ _=>sN _) U];exact eRl (rLP (Y λ _=>sN _) yx U));have vo:(∫⁻ s,(eR (‖P s‖^(4/3:O)))^(3/2:O))^(1/(3/2:O))<=eR (I2^(2/3:O)):=by
    have q:∀s,(eR (‖P s‖^(4/3:O)))^(3/2:O)=eR (‖P s‖^2):=λ s=>(by rw[eRp X U,← rpow_mul (nN _)];norm_num);simp_rw[q];rw[← eFi yf (B λ _=>sN _),
     show (1:O)/(3/2:O)=2/3 by norm_num,
     eRp (Y λ _=>sN _) U]
    exact eRl (rLP (Y λ _=>sN _) y6 U)
   have vu:eR (∫ s,(∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))<=eR (I1^(1/3:O)*I2^(2/3:O)):=(by rw[← x0,eRm (rNN y4 _)];have up:∀s,eR ((∫ x:J,‖(P s:J->V) x‖)^(2/3:O)*‖P s‖^(4/3:O))=eR ((∫ x:J,‖(P s:J->V) x‖)^(2/3:O))*eR (‖P s‖^(4/3:O)):=λ s=>eRm X;simp_rw[up];exact x1.trans (mM' vq vo));exact (ENNReal.ofReal_le_ofReal_iff (mN (rNN y4 _) (rNN yt _))).mp vu
  have um:=h8 (λ s=>q6 (q5 F k s)) (4*((2:O)^(-(k:O)/5))^2*∫ s,cF s^2*y1 k s) (4*((2:O)^(2*(k:O)/5))^2*∫ s,cF s^2*y1 k s) (v.2.2.2.2.2.2.2.2.1.congr (B λ s=>by
    dsimp only;congr 1;exact iCA ((qm (v.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   v.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ s x=>‖q5 F k s x‖) from cNm v.1).sM.integral_prod_right.aM).congr (B λ s=>iCA ((qm (v.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   v.2.2.1.aM.norm
   (by
    have q:(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^2)=∫ s,(∫ x:J,‖q5 F k s x‖)^2:=(by congr 1;ext s;congr 1;exact iCA ((qm (v.2.1 s)).mono λ x hx=>by dsimp only;rw[hx]));rw[q];exact v.2.2.2.2.2.2.2.2.2.2.2.1)
   v.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN X (Y λ s=>mN (sN _) (v.2.2.2.2.1 s).1))
   (mN X (Y λ s=>mN (sN _) (v.2.2.2.2.1 s).1))
  have ul:=h8 (λ t=>q6 (q5 G m t)) (4*((2:O)^(-(m:O)/5))^2*∫ t,cG t^2*y0 m t) (4*((2:O)^(2*(m:O)/5))^2*∫ t,cG t^2*y0 m t) (g.2.2.2.2.2.2.2.2.1.congr (B λ t=>by
    dsimp only;congr 1;exact iCA ((qm (g.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   g.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ t x=>‖q5 G m t x‖) from cNm g.1).sM.integral_prod_right.aM).congr (B λ t=>iCA ((qm (g.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   g.2.2.1.aM.norm
   (by
    have q:(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^2)=∫ t,(∫ x:J,‖q5 G m t x‖)^2:=(by congr 1;ext t;congr 1;exact iCA ((qm (g.2.1 t)).mono λ x hx=>by dsimp only;rw[hx]));rw[q];exact g.2.2.2.2.2.2.2.2.2.2.2.1)
   g.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN X (Y λ t=>mN (sN _) (g.2.2.2.2.1 t).1))
   (mN X (Y λ t=>mN (sN _) (g.2.2.2.2.1 t).1))
  have p3:∀(r:ℤ) (I:O),0<=I->√((4*((2:O)^(-(r:O)/5))^2*I)^(1/3:O)*(4*((2:O)^(2*(r:O)/5))^2*I)^(2/3:O))=2*(2:O)^((r:O)/5)*√I:=λ r I hI=>by
   have h1:(4*((2:O)^(-(r:O)/5))^2*I)^(1/3:O)*(4*((2:O)^(2*(r:O)/5))^2*I)^(2/3:O)=(2*(2:O)^((r:O)/5))^2*I:=by
    rw[mul_rpow X hI,mul_rpow U X,mul_rpow X hI,mul_rpow U X];have y4:I ^(1/3:O)*I ^(2/3:O)=I:=by
     by_cases h0:I=0
     ·rw[h0,rZR U,zero_mul]
     ·rw[← rpow_add (lLN hI (Ne.symm h0))];norm_num
    have h4:(4:O)^(1/3:O)*(4:O)^(2/3:O)=4:=(by rw[← rpow_add (by norm_num:(0:O)<4)];norm_num);have yw:(((2:O)^(-(r:O)/5))^2)^(1/3:O)=(2:O)^(-2*(r:O)/15):=(by rw[← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:O)<=2),← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring);have y6:(((2:O)^(2*(r:O)/5))^2)^(2/3:O)=(2:O)^(8*(r:O)/15):=(by rw[← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:O)<=2),← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring);have yv:(2:O)^(-2*(r:O)/15)*(2:O)^(8*(r:O)/15)=((2:O)^((r:O)/5))^2:=(by rw[← rpow_add (by norm_num:(0:O)<2),← rpow_natCast _ 2,← rpow_mul (by norm_num:(0:O)<=2)];congr 1;ring);rw[yw,y6]
    calc
     (4:O)^(1/3:O)*(2:O)^(-2*(r:O)/15)*I ^(1/3:O)*((4:O)^(2/3:O)*(2:O)^(8*(r:O)/15)*I ^(2/3:O))
      =((4:O)^(1/3:O)*(4:O)^(2/3:O))*((2:O)^(-2*(r:O)/15)*(2:O)^(8*(r:O)/15))*(I ^(1/3:O)*I ^(2/3:O)):=A
     _=4*((2:O)^((r:O)/5))^2*I:=by rw[h4,yv,y4]
     _=(2*(2:O)^((r:O)/5))^2*I:=A
   rw[h1,rSqM (sN _),rSqS X]
  have ve:√(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^(2/3:O)*‖q6 (q5 F k s)‖^(4/3:O))<=2*(2:O)^((k:O)/5)*AF k:=(rSqL um.2).trans_eq (p3 k _ (Y λ s=>mN (sN _) (v.2.2.2.2.1 s).1));have vd:√(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^(2/3:O)*‖q6 (q5 G m t)‖^(4/3:O))<=2*(2:O)^((m:O)/5)*BG m:=(rSqL ul.2).trans_eq (p3 m _ (Y λ t=>mN (sN _) (g.2.2.2.2.1 t).1));have x5:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖<=4*C0*(2:O)^(3*(j:O)/4+((k:O)+2*(m:O))/5)*(AF k*BG m):=by
   have h2:=xy j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)) v.2.2.1 g.2.2.1 (λ s=>(v.2.2.2.2.2.2.1 s).congr (qm (v.2.1 s)).symm) um.1 g.2.2.2.2.2.2.2.2.2.2.1;refine h2.trans ?_;have m2:y7<=C0:=(lML _ _).trans (lMR _ _)
   calc
    y7*(2:O)^(3*(j:O)/4)*√(∫ s,(∫ x:J,‖((q6 (q5 F k s):L2R3):J->V) x‖)^(2/3:O)*‖q6 (q5 F k s)‖^(4/3:O))*√(∫ t,‖q6 (q5 G m t)‖^2)
     <=C0*(2:O)^(3*(j:O)/4)*(2*(2:O)^((k:O)/5)*AF k)*(2*(2:O)^(2*(m:O)/5)*BG m):=by gcongr
    _=4*C0*((2:O)^(3*(j:O)/4)*(2:O)^((k:O)/5)*(2:O)^(2*(m:O)/5))*(AF k*BG m):=A
    _=4*C0*(2:O)^(3*(j:O)/4+((k:O)+2*(m:O))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:O)<2),← rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have x4:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖<=4*C0*(2:O)^(3*(j:O)/4+(2*(k:O)+(m:O))/5)*(AF k*BG m):=by
   have h3:=xz j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)) v.2.2.1 g.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1 (λ t=>(g.2.2.2.2.2.2.1 t).congr (qm (g.2.1 t)).symm) ul.1;refine h3.trans ?_;have m1:y8<=C0:=(lMR _ _).trans (lMR _ _)
   calc
    y8*(2:O)^(3*(j:O)/4)*√(∫ s,‖q6 (q5 F k s)‖^2)*√(∫ t,(∫ x:J,‖((q6 (q5 G m t):L2R3):J->V) x‖)^(2/3:O)*‖q6 (q5 G m t)‖^(4/3:O))
     <=C0*(2:O)^(3*(j:O)/4)*(2*(2:O)^(2*(k:O)/5)*AF k)*(2*(2:O)^((m:O)/5)*BG m):=by gcongr
    _=4*C0*((2:O)^(3*(j:O)/4)*(2:O)^(2*(k:O)/5)*(2:O)^((m:O)/5))*(AF k*BG m):=A
    _=4*C0*(2:O)^(3*(j:O)/4+(2*(k:O)+(m:O))/5)*(AF k*BG m):=by
      rw[← rpow_add (by norm_num:(0:O)<2),← rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have vv:‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖<=4*C0*(2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)*(AF k*BG m):=by
   rcases le_total (k:O) (m:O) with yo | yn
   ·rw[min_eq_left yo,show (k:O)+(m:O)+(k:O)=2*(k:O)+(m:O) by ring];exact x4
   ·rw[min_eq_right yn,show (k:O)+(m:O)+(m:O)=(k:O)+2*(m:O) by ring];exact x5
  rw[mul_min_of_nonneg _ _ X,min_mul_of_nonneg _ _ (mN (rSqN _) (rSqN _))];exact le_min x6 vv
 let FK:ℕ->O->J->V:=λ c s x=>∑ k∈fIcc (-(c:ℤ)) c,q5 F k s x;let GK:ℕ->O->J->V:=λ c t x=>∑ m∈fIcc (-(c:ℤ)) c,q5 G m t x;have hc:∀c s,q6 (FK c s)=∑ k∈fIcc (-(c:ℤ)) c,q6 (q5 F k s):=λ c s=>zD _ _ (λ k _=>(xm k).2.1 s);have h9:∀c t,q6 (GK c t)=∑ m∈fIcc (-(c:ℤ)) c,q6 (q5 G m t):=λ c t=>zD _ _ (λ m _=>(xq m).2.1 t);have pc:∀d c:ℕ,‖∑ j∈fIcc (-(d:ℤ)) d,Tj j (λ s=>q6 (FK c s)) (λ t=>q6 (GK c t))‖<=C_KT*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by
  intro d c;set SJ:=fIcc (-(d:ℤ)) d;set T:=fIcc (-(c:ℤ)) c;have pd:∀j:ℤ,Tj j (λ s=>q6 (FK c s)) (λ t=>q6 (GK c t))=∑ k∈T,∑ m∈T,Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t)):=by
   intro j;unfold Tj;have uw:∀t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q6 (FK c s)),q0 (-t) (q6 (GK c t))⟫_V)=∑ k∈T,∑ m∈T,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V:=by
    intro t;have yk:∀s,⟪q0 (-s) (q6 (FK c s)),q0 (-t) (q6 (GK c t))⟫_V=∑ k∈T,∑ m∈T,⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V:=λ s=>(by rw[hc,h9,map_sum,map_sum,sum_inner];refine fSC rfl λ k _=>inner_sum _ _ _);simp_rw[yk];have ph:∀k∈T,∀m∈T,IgO (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ k _ m _=>by
     have xi:ASM (λ s=>⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V) (vl.restrict (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))):=(q1 (xm k).2.2.1.aM.restrict).inner aestronglyMeasurable_const;have p4:IgO (λ s=>‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=((xm k).2.2.1.norm.cM ‖q6 (q5 G m t)‖).iO;exact p4.mono' xi (B λ s=>
      calc
       ‖⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V‖
        <=‖q0 (-s) (q6 (q5 F k s))‖*‖q0 (-t) (q6 (q5 G m t))‖:=nILN _ _
       _=‖q6 (q5 G m t)‖*‖q6 (q5 F k s)‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mK])
    rw[intFS T (λ k hk=>iFS T (λ m hm=>ph k hk m hm))];refine fSC rfl λ k hk=>intFS T (λ m hm=>ph k hk m hm)
   simp_rw[uw];have hu:∀k∈T,∀m∈T,Integrable (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q6 (q5 F k s)),q0 (-t) (q6 (q5 G m t))⟫_V) vl:=λ k _ m _=>by
    set D:Set (O × O):={z | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have x9:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have vh:Integrable (λ z:O × O=>D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_V) z) (vl.prod vl):=by
     have xi:ASM (λ z:O × O=>D.indicator (λ z=>⟪q0 (-z.2) (q6 (q5 F k z.2)),q0 (-z.1) (q6 (q5 G m z.1))⟫_V) z) (vl.prod vl):=(aIn (𝕜:=V) (q1 (xm k).2.2.1.aM).comp_snd (q1 (xq m).2.2.1.aM).comp_fst).indicator x9;refine ((xq m).2.2.1.norm.mul_prod (xm k).2.2.1.norm).mono' xi (B λ z=>?_)
     by_cases hz:z∈D
     ·rw[iM hz]
      calc
       _<=‖q0 (-z.2) (q6 (q5 F k z.2))‖*‖q0 (-z.1) (q6 (q5 G m z.1))‖:=nILN _ _
       _=‖q6 (q5 G m z.1)‖*‖q6 (q5 F k z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
     ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
    refine vh.integral_prod_left.congr (B λ t=>?_);dsimp only;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,D,mSo,Set.mem_Ioc];have ps:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (ps.mp h)]
    ·rw[E h,E (λ h'=>h (ps.mpr h'))]
   rw[intFS T (λ k hk=>iFS T (λ m hm=>hu k hk m hm))];refine fSC rfl λ k hk=>intFS T (λ m hm=>hu k hk m hm)
  calc
   ‖∑ j∈SJ,Tj j (λ s=>q6 (FK c s)) (λ t=>q6 (GK c t))‖
    =‖∑ k∈T,∑ m∈T,∑ j∈SJ,Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     congr 1
     simp_rw[pd]
     rw[Finset.sum_comm]
     refine fSC rfl λ k _=>Finset.sum_comm
   _<=∑ k∈T,∑ m∈T,∑ j∈SJ,‖Tj j (λ s=>q6 (q5 F k s)) (λ t=>q6 (q5 G m t))‖:=by
     refine (norm_sum_le _ _).trans (fSL λ k _=>?_)
     exact (norm_sum_le _ _).trans (fSL λ m _=>norm_sum_le _ _)
   _<=∑ k∈T,∑ m∈T,∑ j∈SJ,(4*C0*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))*(AF k*BG m)):=fSL λ k _=>fSL λ m _=>fSL λ j _=>pu j k m
   _<=∑ k∈T,∑ m∈T,(4*C0*7)*((2:O)^(-|(k:O)-(m:O)|/25)*(AF k*BG m)):=by
     refine fSL λ k _=>fSL λ m _=>?_
     have vg:(∑ j∈SJ,4*C0*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))*(AF k*BG m))=(4*C0)*(∑ j∈SJ,min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)))*(AF k*BG m):=(by rw[← fSm,← fMS])
     rw[vg]
     have vm:=vp SJ k m
     calc
      (4*C0)*(∑ j∈SJ,min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)))*(AF k*BG m)
       <=(4*C0)*(7*(2:O)^(-|(k:O)-(m:O)|/25))*(AF k*BG m):=by
        have va:0<=AF k*BG m:=mN (rSqN _) (rSqN _)
        exact mR (Z vm X) va
      _=(4*C0*7)*((2:O)^(-|(k:O)-(m:O)|/25)*(AF k*BG m)):=A
   _=(4*C0*7)*∑ k∈T,∑ m∈T,(2:O)^(-|(k:O)-(m:O)|/25)*(AF k*BG m):=by rw[fMS];refine fSC rfl λ k _=>(fMS _ _ _).symm
   _<=(4*C0*7)*(80*√(∑ k∈T,AF k^2)*√(∑ m∈T,BG m^2)):=Z (vB c (λ _=>rSqN _) (λ _=>rSqN _)) X
   _<=C_KT*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by
     have h1:=rSqL (u5 c);have h2:=rSqL (u4 c);dsimp only[C_KT]
     calc
      (4*C0*7)*(80*√(∑ k∈T,AF k^2)*√(∑ m∈T,BG m^2))
       =(4*C0*7*80)*√(∑ k∈T,AF k^2)*√(∑ m∈T,BG m^2):=A
      _<=(4*C0*7*80)*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by gcongr
 have uq:∀c:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (FK c s)),q0 (-t) (q6 (GK c t))⟫_V‖<=C_KT*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by
  intro c;set T:=fIcc (-(c:ℤ)) c;have hn:Integrable (λ s=>q6 (FK c s)) vl:=(by have q:(λ s=>q6 (FK c s))=λ s=>∑ k∈T,q6 (q5 F k s):=funext (hc c);rw[q];exact iFS T λ k _=>(xm k).2.2.1);have hl:Integrable (λ t=>q6 (GK c t)) vl:=(by have q:(λ t=>q6 (GK c t))=λ t=>∑ m∈T,q6 (q5 G m t):=funext (h9 c);rw[q];exact iFS T λ m _=>(xq m).2.2.1);have px:∀s∉Icc a b,q6 (FK c s)=0:=λ s hs=>(by have h0:FK c s=0:=(by ext x;dsimp only[FK];exact fSZ λ k _=>by simp[q5,hFsupp s hs]);rw[h0,wt]);have pw:∀t∉Icc a b,q6 (GK c t)=0:=λ t ht=>(by have h0:GK c t=0:=(by ext x;dsimp only[GK];exact fSZ λ m _=>by simp[q5,hGsupp t ht]);rw[h0,wt]);let Φ:O × O->V:=λ z=>⟪q0 (-z.2) (q6 (FK c z.2)),q0 (-z.1) (q6 (GK c z.1))⟫_V;have xh:Integrable Φ (vl.prod vl):=by
   have xi:ASM Φ (vl.prod vl):=aIn (q1 hn.aM).comp_snd (q1 hl.aM).comp_fst;refine (hl.norm.mul_prod hn.norm).mono' xi (B λ z=>?_)
   calc
    ‖Φ z‖<=‖q0 (-z.2) (q6 (FK c z.2))‖*‖q0 (-z.1) (q6 (GK c z.1))‖:=nILN _ _
    _=‖q6 (GK c z.1)‖*‖q6 (FK c z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
  let DJ:ℕ->Set (O × O):=λ d=>{z | (2:O)^(-(d:ℤ))<=z.1-z.2/\z.1-z.2<(2:O)^((d:ℤ)+1)};let pb:Set (O × O):={z | 0<z.1-z.2};have vx:∀d,MsS (DJ d):=λ d=>(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have uf:MsS pb:=mLt mC (mFst.sub mSnd);have u3:∀d:ℕ,∑ j∈fIcc (-(d:ℤ)) d,Tj j (λ s=>q6 (FK c s)) (λ t=>q6 (GK c t))=∫ z:O × O,(DJ d).indicator Φ z ∂(vl.prod vl):=by
   intro d;let Dj:ℤ->Set (O × O):=λ j=>{z | (2:O)^j<=z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have un:∀j,MsS (Dj j):=λ j=>(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have pt:∀j:ℤ,Tj j (λ s=>q6 (FK c s)) (λ t=>q6 (GK c t))=∫ z:O × O,(Dj j).indicator Φ z ∂(vl.prod vl):=λ j=>by
    rw[integral_prod _ (xh.indicator (un j))];unfold Tj;congr 1;ext t;rw[← iInd mIoc];congr 1;ext s;simp only[indicator,Dj,Φ,mSo,Set.mem_Ioc];have ps:((2:O)^j<=t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s<=t-(2:O)^j):=by constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j<=t-s/\t-s<(2:O)^(j+1)
    ·rw[iP (ps.mp h),iP h]
    ·rw[E (λ h'=>h (ps.mpr h')),E h]
   simp_rw[pt];rw[← intFS _ (λ j _=>xh.indicator (un j))];congr 1;ext z
   by_cases hz:z∈DJ d
   ·rw[iM hz]
    have hy:0<z.1-z.2:=lt_of_lt_of_le X hz.1;set j0:ℤ:=Int.floor (Real.logb 2 (z.1-z.2));have ua:j0∈fIcc (-(d:ℤ)) d:=(by rw[Finset.mem_Icc];have hw:∀n:ℤ,Real.logb 2 ((2:O)^n)=(n:O):=λ n=>(by rw[← rpow_intCast,Real.logb_rpow U U]);have vk:(-(d:ℤ):O)<=Real.logb 2 (z.1-z.2):=(by have:=Real.logb_le_logb_of_le (by norm_num:(1:O)<2) X hz.1;rw[hw] at this;push_cast at this ⊢;exact this);have vj:Real.logb 2 (z.1-z.2)<((d:ℤ)+1:O):=(by have:=Real.logb_lt_logb (by norm_num:(1:O)<2) hy hz.2;rw[hw] at this;push_cast at this ⊢;exact this);exact ⟨Int.le_floor.mpr (by exact_mod_cast vk),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast vj))⟩);have pn:z∈Dj j0:=by
     refine ⟨?_,?_⟩
     ·have h1:(j0:O)<=Real.logb 2 (z.1-z.2):=Int.floor_le _
      have h2:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) h1;rwa[rpow_intCast,Real.rpow_logb U U hy] at h2
     ·have h1:Real.logb 2 (z.1-z.2)<(j0:O)+1:=Int.lt_floor_add_one _
      have h2:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) h1;rwa[Real.rpow_logb U U hy,← show ((j0+1:ℤ):O)=(j0:O)+1 by push_cast;ring,rpow_intCast] at h2
    rw[Finset.sum_eq_single j0]
    ·rw[iM pn]
    ·intro j _ xl
     rw[iNM];intro y2;rcases lt_or_gt_of_ne xl with xt | xu
     ·have xj:j+1<=j0:=iA1 xt
      have:(2:O)^(j+1)<=(2:O)^j0:=zP0 (by norm_num:(1:O)<=2) xj;linarith[y2.2,pn.1]
     ·have xj:j0+1<=j:=iA1 xu
      have:(2:O)^(j0+1)<=(2:O)^j:=zP0 (by norm_num:(1:O)<=2) xj;linarith[pn.2,y2.1]
    ·intro yd;exact absurd ua yd
   ·rw[iNM hz]
    refine fSZ λ j hj=>?_;rw[iNM];intro y2;apply hz;rw[Finset.mem_Icc] at hj;exact ⟨(zP0 (by norm_num:(1:O)<=2) hj.1).trans y2.1,lt_of_lt_of_le y2.2 (zP0 (by norm_num:(1:O)<=2) (by omega))⟩
  have uu:Tendsto (λ d:ℕ=>∫ z:O × O,(DJ d).indicator Φ z ∂(vl.prod vl)) atTop (𝓝 (∫ z:O × O,pb.indicator Φ z ∂(vl.prod vl))):=by
   refine tDOM (λ z=>‖Φ z‖) (λ d=>(xh.indicator (vx d)).aM) xh.norm (λ d=>B λ z=>by
     by_cases hz:z∈DJ d <;> simp[indicator,hz])
    (B λ z=>?_)
   by_cases hz:z∈pb
   ·rw[iM hz]
    change Tendsto _ _ _;have yi:0<z.1-z.2:=hz;obtain ⟨N1,m5⟩:=exists_nat_gt (z.1-z.2);obtain ⟨N2,yr⟩:=exists_nat_gt ((z.1-z.2)⁻¹);refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N1 N2,λ d hJ₀=>?_⟩);have us:z∈DJ d:=(by have h1:(2:O)^(-(d:ℤ))<=z.1-z.2:=(by have ys:(N2:O)<=(d:O):=(by exact_mod_cast (lMR N1 N2).trans hJ₀);have vi:(d:O)<(2:O)^d:=(by have:=Nat.lt_two_pow_self (n:=d);exact_mod_cast this);have ub:(z.1-z.2)⁻¹<(2:O)^d:=lt_trans (lt_of_lt_of_le yr ys) vi;rw[zpow_neg,zpow_natCast];exact le_of_lt ((inv_lt_comm₀ yi (by positivity:(0:O)<(2:O)^d)).mp ub));have h2:z.1-z.2<(2:O)^((d:ℤ)+1):=(by have m6:(N1:O)<=(d:O):=(by exact_mod_cast (lML N1 N2).trans hJ₀);have vi:(d:O)<(2:O)^d:=(by have:=Nat.lt_two_pow_self (n:=d);exact_mod_cast this);have xa:(2:O)^d<=(2:O)^((d:ℤ)+1):=(by rw[zpow_add_one₀ (by norm_num:(2:O)≠0),zpow_natCast];linarith[pow_pos (by norm_num:(0:O)<2) d]);linarith);exact ⟨h1,h2⟩);dsimp only;rw[iM us]
   ·rw[iNM hz]
    refine tendsto_const_nhds.congr λ d=>?_;rw[iNM];intro us;exact hz (lt_of_lt_of_le X us.1)
  have py:∫ z:O × O,pb.indicator Φ z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (FK c s)),q0 (-t) (q6 (GK c t))⟫_V:=by
   rw[integral_prod _ (xh.indicator uf),← iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,← iInd mIoo]
    have uz:(λ s=>pb.indicator Φ (t,s))=ᵐ[vl] (Ioo a t).indicator (λ s=>⟪q0 (-s) (q6 (FK c s)),q0 (-t) (q6 (GK c t))⟫_V):=by
     have vw:∀ᵐ s:O ∂vl,s≠a:=(by rw[ae_iff];simp);filter_upwards [vw] with s yj;simp only[indicator,pb,Φ,mSo,mem_Ioo]
     by_cases hst:s<t
     ·rw[iP (sub_pos.mpr hst)]
      by_cases hsa':a<s
      ·rw[iP ⟨hsa',hst⟩]
      ·rw[E (λ h=>hsa' h.1)]
       have uo:s∉Icc a b:=λ hs=>yj (le_antisymm (not_lt.mp hsa') hs.1);rw[px s uo,map_zero,inner_zero_left]
     ·rw[E (λ h=>hst (sub_pos.mp h)),E (λ h=>hst h.2)]
    exact iCA uz
   ·rw[iNM ht]
    have h0:∀s,pb.indicator Φ (t,s)=0:=λ s=>by
     by_cases h:(t,s)∈pb
     ·rw[iM h];dsimp only[Φ];rw[pw t ht,map_zero,inner_zero_right]
     ·rw[iNM h]
    simp[h0]
  rw[← py];have pm:=uu.norm;refine le_of_tendsto pm (B λ d=>?_);rw[← u3 d];exact pc d c
 let xv:O × O->V:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_V;let y5:ℕ->O × O->V:=λ c z=>⟪q0 (-z.2) (q6 (FK c z.2)),q0 (-z.1) (q6 (GK c z.1))⟫_V;have p8:Integrable (λ s=>q6 (F s)) vl:=hFL1.mono' (q7 hFm hF2).aM (B λ _=>L);have p5:Integrable (λ t=>q6 (G t)) vl:=hGL1.mono' (q7 hGm hG2).aM (B λ _=>L);have pv:∀(H:O->J->V) (c:ℕ) (s:O) (x:J),‖∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x‖<=‖H s x‖:=λ H c s x=>by
  set f:O:=(∫ y:J,‖H s y‖^(6/5:O))^(5/6:O)
  by_cases hcs:0<f
  ·by_cases hfx:H s x=0
   ·have h0:∀k∈fIcc (-(c:ℤ)) c,q5 H k s x=0:=λ k _=>by
     dsimp only[q5];split_ifs <;> [exact hfx;rfl]
    rw[fSZ h0,hfx]
   ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/f));have uh:∀k:ℤ,k≠k0->q5 H k s x=0:=λ k xl=>by
     dsimp only[q5];rw[E];rintro ⟨_,h1,h2⟩;have uk:(2:O)^k0*f<=‖H s x‖:=(by have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) (Int.floor_le (Real.logb 2 (‖H s x‖/f)));rw[rpow_intCast,Real.rpow_logb U U (div_pos hy hcs)] at this;exact (lDI hcs).mp this);have uj:‖H s x‖<(2:O)^(k0+1)*f:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/f)));rw[Real.rpow_logb U U (div_pos hy hcs),← show ((k0+1:ℤ):O)=(k0:O)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     rcases lt_or_gt_of_ne xl with xt | xu
     ·have xj:=mR (zP0 (by norm_num:(1:O)<=2) (iA1 xt)) hcs.le
      linarith
     ·have xj:=mR (zP0 (by norm_num:(1:O)<=2) (iA1 xu)) hcs.le
      linarith
    by_cases hk0:k0∈fIcc (-(c:ℤ)) c
    ·rw[Finset.sum_eq_single k0 (λ k _ xl=>uh k xl) (λ h=>absurd hk0 h)]
     dsimp only[q5];split_ifs
     ·exact L
     ·rw[nZ];exact nN _
    ·rw[fSZ (λ k hk=>uh k (λ q=>hk0 (q ▸ hk))),nZ]
     exact nN _
  ·have h0:∀k∈fIcc (-(c:ℤ)) c,q5 H k s x=0:=λ k _=>by
    dsimp only[q5];rw[E (λ h=>hcs h.1)]
   rw[fSZ h0,nZ];exact nN _
 have hh:∀(H:O->J->V) (xo:∀s,MemLp (H s) 2 vl) (xr:∀k s,MemLp (q5 H k s) 2 vl) (c:ℕ) (s:O),‖q6 (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x)‖<=‖q6 (H s)‖:=λ H xo xr c s=>(by have p2:MemLp (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x) 2 vl:=memLp_finset_sum _ λ k _=>xr k s;have yc:‖q6 (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x)‖^2<=‖q6 (H s)‖^2:=(by rw[w6 p2,w6 (xo s)];exact iMo p2.norm.integrable_sq (xo s).norm.integrable_sq λ x=>pLP (nN _) (pv H c s x) 2);nlinarith[nN (q6 (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x)),nN (q6 (H s))]);have hg:∀(H:O->J->V) (xo:∀s,MemLp (H s) 2 vl) (N:∀s,Integrable (λ x:J=>‖H s x‖^(6/5:O)) vl) (xr:∀k s,MemLp (q5 H k s) 2 vl) (s:O),Tendsto (λ c:ℕ=>q6 (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x)) atTop (𝓝 (q6 (H s))):=by
  intro H xo N xr s;let HK:ℕ->J->V:=λ c x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x;set f:O:=(∫ x:J,‖H s x‖^(6/5:O))^(5/6:O);rw[tendsto_iff_norm_sub_tendsto_zero]
  by_cases hcs:0<f
  ·have yc:∀c:ℕ,‖q6 (HK c)-q6 (H s)‖^2=∫ x:J,‖HK c x-H s x‖^2:=λ c=>by
    have p2:MemLp (HK c) 2 vl:=memLp_finset_sum _ λ k _=>xr k s;have p1:MemLp (λ x=>HK c x-H s x) 2 vl:=p2.sub (xo s);have q:q6 (HK c)-q6 (H s)=q6 (λ x=>HK c x-H s x):=(by apply Lp.ext;filter_upwards [Lp.coeFn_sub (q6 (HK c)) (q6 (H s)),qm p2,qm (xo s),qm p1] with x h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4]);rw[q,w6 p1]
   have u6:Tendsto (λ c:ℕ=>∫ x:J,‖HK c x-H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:O)=∫ _x:J,(0:O):=(by simp);rw[h0];refine tDOM (λ x=>4*‖H s x‖^2) (λ c=>((memLp_finset_sum _ λ k _=>xr k s).sub (xo s)).norm.integrable_sq.aM) ((xo s).norm.integrable_sq.cM 4) (λ c=>B λ x=>by
      rw[rN (sN _)];have xj:‖HK c x-H s x‖<=2*‖H s x‖:=(nS _ _).trans (by linarith[pv H c s x]);nlinarith[pLP (nN _) xj 2])
     (B λ x=>?_)
    by_cases hfx:H s x=0
    ·refine tendsto_const_nhds.congr λ c=>?_
     have yz:HK c x=0:=fSZ λ k _=>by dsimp only[q5];split_ifs <;> [exact hfx;rfl]
     simp[yz,hfx]
    ·have hy:0<‖H s x‖:=norm_pos_iff.mpr hfx
     set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/f));refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k0.natAbs,λ c hK₀=>?_⟩);have u9:k0∈fIcc (-(c:ℤ)) c:=(by rw[Finset.mem_Icc];omega);have uk:(2:O)^k0*f<=‖H s x‖:=(by have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) (Int.floor_le (Real.logb 2 (‖H s x‖/f)));rw[rpow_intCast,Real.rpow_logb U U (div_pos hy hcs)] at this;exact (lDI hcs).mp this);have uj:‖H s x‖<(2:O)^(k0+1)*f:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/f)));rw[Real.rpow_logb U U (div_pos hy hcs),← show ((k0+1:ℤ):O)=(k0:O)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     have v7:HK c x=H s x:=by
      dsimp only[HK];rw[Finset.sum_eq_single k0]
      ·dsimp only[q5];rw[iP ⟨hcs,uk,uj⟩]
      ·intro k _ xl
       dsimp only[q5];rw[E];rintro ⟨_,h1,h2⟩;rcases lt_or_gt_of_ne xl with xt | xu
       ·have xj:=mR (zP0 (by norm_num:(1:O)<=2) (iA1 xt)) hcs.le
        linarith
       ·have xj:=mR (zP0 (by norm_num:(1:O)<=2) (iA1 xu)) hcs.le
        linarith
      ·intro h;exact absurd u9 h
     simp[v7]
   have ui:=(Real.continuous_sqrt.tendsto 0).comp u6;rw[Real.sqrt_zero] at ui;exact ui.congr λ c=>by dsimp only[Function.comp_apply];rw[← yc c,rSqS (nN _)]
  ·have yq:∫ x:J,‖H s x‖^(6/5:O)=0:=by
    have ym:0<=∫ x:J,‖H s x‖^(6/5:O):=Y λ _=>rNN (nN _) _
    by_contra xl
    exact hcs (rpow_pos_of_pos (lLN ym (Ne.symm xl)) _)
   have x7:H s=ᵐ[vl] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (λ _=>rNN (nN _) _) (N s)).mp yq;filter_upwards [h] with x hx;simp only[Pi.zero_apply] at hx ⊢
    by_contra xl
    exact (rpow_pos_of_pos (norm_pos_iff.mpr xl) (6/5:O)).ne' hx
   have yu:q6 (H s)=0:=(by apply Lp.ext;filter_upwards [qm (xo s),x7,Lp.coeFn_zero V 2 (vl:Measure J)] with x h1 h2 h3;rw[h1,h2,h3]);have x8:∀c,q6 (HK c)=0:=λ c=>(by have h0:HK c=0:=(by ext x;exact fSZ λ k _=>by dsimp only[q5];rw[E (λ h=>hcs h.1)]);rw[h0,wt])
   have vy:(λ c:ℕ=>‖q6 (λ x=>∑ k∈fIcc (-(c:ℤ)) c,q5 H k s x)-q6 (H s)‖)=λ _=>0:=funext λ c=>by change ‖q6 (HK c)-q6 (H s)‖=0;rw[x8 c,yu,sub_self,nZ]
   rw[vy];exact tendsto_const_nhds
 have pa:∀c s,‖q6 (FK c s)‖<=‖q6 (F s)‖:=hh F hF2 (λ k s=>(xm k).2.1 s);have p7:∀c t,‖q6 (GK c t)‖<=‖q6 (G t)‖:=hh G hG2 (λ m t=>(xq m).2.1 t);have p9:∀s:O,Tendsto (λ c=>q6 (FK c s)) atTop (𝓝 (q6 (F s))):=hg F hF2 hF65 (λ k s=>(xm k).2.1 s);have p6:∀t:O,Tendsto (λ c=>q6 (GK c t)) atTop (𝓝 (q6 (G t))):=hg G hG2 hG65 (λ m t=>(xq m).2.1 t);let hq:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};have pj:MsS hq:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst));have ut:Tendsto (λ c:ℕ=>∫ z:O × O,hq.indicator (y5 c) z ∂(vl.prod vl)) atTop (𝓝 (∫ z:O × O,hq.indicator xv z ∂(vl.prod vl))):=by
  refine tDOM (λ z=>‖q6 (G z.1)‖*‖q6 (F z.2)‖) (λ c=>?_) (hGL1.mul_prod hFL1) (λ c=>B λ z=>?_) (B λ z=>?_)
  ·have v9:ASM (λ s=>q6 (FK c s)) vl:=by
    have q:(λ s=>q6 (FK c s))=λ s=>∑ k∈fIcc (-(c:ℤ)) c,q6 (q5 F k s):=funext (hc c);rw[q];exact (iFS _ λ k _=>(xm k).2.2.1).aM
   have v8:ASM (λ t=>q6 (GK c t)) vl:=(by have q:(λ t=>q6 (GK c t))=λ t=>∑ m∈fIcc (-(c:ℤ)) c,q6 (q5 G m t):=funext (h9 c);rw[q];exact (iFS _ λ m _=>(xq m).2.2.1).aM);exact (aIn (q1 v9).comp_snd (q1 v8).comp_fst).indicator pj
  ·by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     ‖y5 c z‖
      <=‖q0 (-z.2) (q6 (FK c z.2))‖*‖q0 (-z.1) (q6 (GK c z.1))‖:=nILN _ _
     _=‖q6 (GK c z.1)‖*‖q6 (FK c z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
     _<=‖q6 (G z.1)‖*‖q6 (F z.2)‖:=mMM (p7 c z.1) (pa c z.2) (nN _) (nN _)
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  ·by_cases hz:z∈hq
   ·simp only[iM hz,y5,xv]
    have h1:Tendsto (λ c=>q0 (-z.2) (q6 (FK c z.2))) atTop (𝓝 (q0 (-z.2) (q6 (F z.2)))):=((q0 (-z.2)).cn.tendsto _).comp (p9 z.2);have h2:Tendsto (λ c=>q0 (-z.1) (q6 (GK c z.1))) atTop (𝓝 (q0 (-z.1) (q6 (G z.1)))):=((q0 (-z.1)).cn.tendsto _).comp (p6 z.1);exact h1.inner h2
   ·simp[iNM hz]
 have hr:∀(P Q:O->L2R3),Integrable P vl->Integrable Q vl->∫ z:O × O,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_V:=by
  intro P Q hP hQ;have pl:Integrable (λ z:O × O=>hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) z) (vl.prod vl):=by
   have xi:=(aIn (𝕜:=V) (q1 hP.aM).comp_snd (q1 hQ.aM).comp_fst).indicator pj;refine (hQ.norm.mul_prod hP.norm).mono' xi (B λ z=>?_)
   by_cases hz:z∈hq
   ·rw[iM hz]
    calc
     _<=‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  rw[integral_prod _ pl,← iInd mIcc];congr 1;ext t
  by_cases ht:t∈Icc a b
  ·rw[iM ht,← iInd mIoo]
   congr 1;ext s;simp only[indicator,hq,mSo,ht,true_and]
  ·rw[iNM ht]
   have h0:∀s,hq.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_V) (t,s)=0:=λ s=>(by rw[iNM];intro h;exact ht h.1);simp[h0]
 rw[← hr (λ s=>q6 (F s)) (λ t=>q6 (G t)) p8 p5];refine le_of_tendsto ut.norm (B λ c=>?_);have hn:Integrable (λ s=>q6 (FK c s)) vl:=(by have q:(λ s=>q6 (FK c s))=λ s=>∑ k∈fIcc (-(c:ℤ)) c,q6 (q5 F k s):=funext (hc c);rw[q];exact iFS _ λ k _=>(xm k).2.2.1);have hl:Integrable (λ t=>q6 (GK c t)) vl:=(by have q:(λ t=>q6 (GK c t))=λ t=>∑ m∈fIcc (-(c:ℤ)) c,q6 (q5 G m t):=funext (h9 c);rw[q];exact iFS _ λ m _=>(xq m).2.2.1);rw[hr _ _ hn hl];exact uq c
lemma zx:∃C_D > (0:O),∀(a b:O),a<=b->∀(F:O->J->ℂ),Msb (uncurry F)->(∀s∉Icc a b,F s=0)->(∀s,MemLp (F s) 2 vl)->Integrable (λ s=>‖q6 (F s)‖) vl->(∀s,Integrable (λ x:J=>‖F s x‖^(6/5:O)) vl)->Integrable (λ s=>(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O)) vl->‖∫ s in Icc a b,q0 (-s) (q6 (F s))‖^2<=C_D*∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=by
 obtain ⟨k,q,y⟩:=wz;refine ⟨2*k,by positivity,λ a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩;have h5:Integrable (λ s=>q6 (F s)) vl:=hFL1.mono' (q7 hFm hF2).aM (B λ _=>lR);have h6:IgO (λ s=>q0 (-s) (q6 (F s))) (Icc a b) vl:=qh h5.iO;set V:L2R3:=∫ s in Icc a b,q0 (-s) (q6 (F s));have hi:(‖V‖^2:O)=(∫ t in Icc a b,∫ s in Icc a b,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (F t))⟫_ℂ).re:=by
  have h1:(‖V‖^2:O)=(⟪V,V⟫_ℂ).re:=(by rw[inner_self_eq_norm_sq_to_K];norm_cast);rw[h1];congr 1;have h2:⟪V,V⟫_ℂ=∫ t in Icc a b,⟪V,q0 (-t) (q6 (F t))⟫_ℂ:=((innerSL ℂ V).integral_comp_comm h6).symm;rw[h2];refine sICF mIcc λ t _=>?_;let L:L2R3 →L[O] ℂ:=
   {toLinearMap:=
     {toFun:=λ v=>⟪v,q0 (-t) (q6 (F t))⟫_ℂ
      map_add':=λ v w=>inner_add_left v w _
      map_smul':=λ r v=>by
       simp only[RingHom.id_apply];change ⟪(r:ℂ) • v,q0 (-t) (q6 (F t))⟫_ℂ=(r:ℂ)*⟪v,q0 (-t) (q6 (F t))⟫_ℂ;rw[inner_smul_left,cCjR] }
    cont:=cId.inner H }
  exact (L.integral_comp_comm h6).symm
 let d:O × O->ℂ:=λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (F z.1))⟫_ℂ;have c:IgO d (Icc a b ×ˢ Icc a b) (vl.prod vl):=by
  have S:ASM d ((vl.prod vl).restrict (Icc a b ×ˢ Icc a b)):=(aIn (q1 h5.aM).comp_snd (q1 h5.aM).comp_fst).restrict;refine (hFL1.mul_prod hFL1).iO.mono' S (B λ z=>?_)
  calc
   ‖d z‖<=‖q0 (-z.2) (q6 (F z.2))‖*‖q0 (-z.1) (q6 (F z.1))‖:=nILN _ _
   _=‖q6 (F z.1)‖*‖q6 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
 have hd:(∫ t in Icc a b,∫ s in Icc a b,d (t,s))=(∫ t in Icc a b,∫ s in Ioo a t,d (t,s))+sR (∫ t in Icc a b,∫ s in Ioo a t,d (t,s)):=by
  have h9:(∫ t in Icc a b,∫ s in Icc a b,d (t,s))=∫ z in Icc a b ×ˢ Icc a b,d z ∂(vl.prod vl):=(setIntegral_prod d c).symm;let g:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};let n:Set (O × O):={z | z.2∈Icc a b/\z.1∈Ioo a z.2};have N:MsS g:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst));have ha:MsS n:=(mIcc.preimage mSnd).inter ((mLt mC mFst).inter (mLt mFst mSnd));have hf:Disjoint g n:=disjoint_left.mpr λ z h1 h2=>by linarith[h1.2.2,h2.2.2]
  have M:g ⊆ Icc a b ×ˢ Icc a b:=λ z f=>⟨f.1,f.2.1.le,f.2.2.le.trans f.1.2⟩;have h4:n ⊆ Icc a b ×ˢ Icc a b:=λ z f=>⟨⟨f.2.1.le,f.2.2.le.trans f.1.2⟩,f.1⟩;have h8:(vl.prod vl) ((Icc a b ×ˢ Icc a b) \ (g ∪ n))=0:=by
   have hj:(Icc a b ×ˢ Icc a b) \ (g ∪ n) ⊆ ({z:O × O | z.1=z.2} ∪ {z:O × O | z.1=a} ∪ {z:O × O | z.2=a}):=by
    intro z ⟨f,p⟩;simp only[mem_union,mSo]
    by_contra hall;push_neg at hall
    rcases hall with ⟨⟨hl,hq⟩,hp⟩;rcases lt_or_gt_of_ne hl with hn | ho
    ·exact p (Or.inr ⟨f.2,lLN f.1.1 (Ne.symm hq),hn⟩)
    ·exact p (Or.inl ⟨f.1,lLN f.2.1 (Ne.symm hp),ho⟩)
   refine measure_mono_null hj (measure_union_null (measure_union_null ?_ ?_) ?_)
   ·have u:MsS {z:O × O | z.1=z.2}:=isClosed_eq cFst cSnd |>.measurableSet
    rw[Measure.prod_apply u];have m:∀t:O,vl (Prod.mk t ⁻¹' {z:O × O | z.1=z.2})=0:=λ t=>(by have:Prod.mk t ⁻¹' {z:O × O | z.1=z.2}={t}:=(by ext s;simp[eq_comm]);rw[this];simp);simp[m]
   ·have u:MsS {z:O × O | z.1=a}:=isClosed_eq cFst H |>.measurableSet
    rw[Measure.prod_apply_symm u];have m:∀s:O,vl ((λ t=>(t,s)) ⁻¹' {z:O × O | z.1=a})=0:=λ s=>(by have:(λ t=>(t,s)) ⁻¹' {z:O × O | z.1=a}={a}:=(by ext t;simp);rw[this];simp);simp[m]
   ·have u:MsS {z:O × O | z.2=a}:=isClosed_eq cSnd H |>.measurableSet
    rw[Measure.prod_apply u];have m:∀t:O,vl (Prod.mk t ⁻¹' {z:O × O | z.2=a})=0:=λ t=>(by have:Prod.mk t ⁻¹' {z:O × O | z.2=a}={a}:=(by ext s;simp);rw[this];simp);simp[m]
  have hc:(Icc a b ×ˢ Icc a b:Set (O × O))=ᵐ[vl.prod vl] ((g ∪ n:Set (O × O))):=(by refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_,h8⟩);have m:(g ∪ n) \ (Icc a b ×ˢ Icc a b)=∅:=Set.diff_eq_empty.mpr (Set.union_subset M h4);rw[m,measure_empty]);have hb:∫ z in g,d z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,d (t,s):=by
   rw[← iInd N,integral_prod _ (c.mono_set M |> λ h=>(iiIff N).mpr h),← iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,← iInd mIoo]
    congr 1;ext s;simp only[indicator,g,mSo,ht,true_and]
   ·rw[iNM ht]
    have m:∀s,g.indicator d (t,s)=0:=λ s=>(by rw[iNM];intro h;exact ht h.1);simp[m]
  have he:∫ z in n,d z ∂(vl.prod vl)=sR (∫ t in Icc a b,∫ s in Ioo a t,d (t,s)):=by
   have hg:sR (∫ z in g,d z ∂(vl.prod vl))=∫ z in g,sR (d z) ∂(vl.prod vl):=(Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (c.mono_set M)).symm;rw[← hb,hg,← iInd ha,← iInd N];rw[integral_prod_symm _ ((iiIff ha).mpr (c.mono_set h4)),integral_prod _ ((iiIff N).mpr (show IgO (λ z=>sR (d z)) g (vl.prod vl) from Complex.conjCLE.toContinuousLinearMap.integrable_comp (c.mono_set M)))];congr 1;ext s;congr 1;ext t;simp only[indicator,g,n,mSo]
   by_cases h:s∈Icc a b/\t∈Ioo a s
   ·rw[D h,D h];dsimp only[d];rw[inner_conj_symm]
   ·rw[E h,E h]
  rw[h9,sCS hc,setIntegral_union hf ha (c.mono_set M) (c.mono_set h4),hb,he]
 rw[hi,hd];set Z:ℂ:=∫ t in Icc a b,∫ s in Ioo a t,d (t,s);have T:(Z+sR Z).re=2*Z.re:=by simp;ring
 rw[T];have hh:=y a b hab F F hFm hFm hFsupp hFsupp hF2 hF2 hFL1 hFL1 hF65 hF65 hF65_L2 hF65_L2;have hk:0<=∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>G (Y λ _=>G (P _) _) _
 calc
  2*Z.re<=2*‖Z‖:=mL (Complex.re_le_norm Z) U
  _<=2*(k*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O))):=mL hh U
  _=(2*k)*∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=by rw[mAs k,Real.mul_self_sqrt hk];ring
lemma wE {a b M_bd:O} (hab:a<=b) (hM:0<=M_bd) {v:O->J->V} (hv_m:Msb (uncurry v)) (hdual:∀(G:O->J->V),Msb (uncurry G)->(∀t∉Icc a b,G t=0)->(∀t,MemLp (G t) 2 vl)->Integrable (λ t=>‖q6 (G t)‖) vl->(∀t,Integrable (λ x:J=>‖G t x‖^(6/5:O)) vl)->Integrable (λ t=>(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)) vl->(∀t∈Icc a b,Integrable (λ x:J=>sR (v t x)*G t x) vl)->(∫ t in Icc a b,∫ x:J,(sR (v t x)*G t x).re)<=M_bd*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O))):∫⁻ t in Icc a b,(∫⁻ x:J,eR (‖v t x‖^6))^(1/3:O)<=eR (M_bd^2):=by
 have p0:∀(R N:ℕ) (k:ℕ),
   let m:O:=(R:O)+1;let s:O:=(N:O)+1;let u:O:=((k:O)+1)⁻¹;let c:O->J->V:=λ t x=>if ‖x‖<=m/\‖v t x‖<=s then v t x else 0;let A:O->O:=λ t=>(∫ x:J,‖c t x‖^6)^(1/3:O)
   ∫ t in Icc a b,(if u<=A t then A t else 0)<=M_bd^2:=by
  intro R N k m s u c A;have px:0< m:=X;have pr:0<s:=X;have pl:0<u:=X;let ha:Set (O × J):={p | ‖p.2‖<=m/\‖v p.1 p.2‖<=s};have h9:MsS ha:=(mLe (cNm mSnd) mC).inter (mLe (cNm hv_m) mC);have h6:Msb (uncurry c):=(by have y:uncurry c=ha.indicator (uncurry v):=(by ext ⟨t,x⟩;simp[c,ha,indicator]);rw[y];exact hv_m.indicator h9);have hd:Msb A:=(((cNm h6).pow_const 6).sM.integral_prod_right.mB).pow_const (1/3:O);have h3:∀t,0<=A t:=λ t=>rNN (Y λ _=>pNN (P _) 6) _;have pf:∀t,A t<=(s^6*(vl (closedBall (0:J) m)).toReal)^(1/3:O):=λ t=>by
   refine rLP (Y λ _=>pNN (P _) 6) ?_ U;have S:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>s^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));have p3:Integrable (λ x:J=>‖c t x‖^6) vl:=S.mono' ((cNm (h6.comp (mC.prodMk mId))).pow_const 6).aM (B λ x=>by
      rw[rN (pNN (P _) 6)]
      by_cases hx:‖x‖<=m
      ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
       rw[iM d];dsimp only[c];split_ifs with h
       ·exact pLP (P _) h.2 6
       ·rw[nZ,zero_pow U];positivity
      ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
       rw[iNM d];dsimp only[c];rw[E (λ h=>hx h.1),nZ,zero_pow U])
   calc
    ∫ x:J,‖c t x‖^6
     <=∫ x:J,(closedBall (0:J) m).indicator (λ _=>s^6) x:=iMo p3 S λ x=>by
       by_cases hx:‖x‖<=m
       ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
        rw[iM d];dsimp only[c]
        split_ifs with h
        ·exact pLP (P _) h.2 6
        ·rw[nZ,zero_pow U];positivity
       ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
        rw[iNM d];dsimp only[c]
        rw[E (λ h=>hx h.1),nZ,zero_pow U]
    _=s^6*(vl (closedBall (0:J) m)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mK]
  let w:Set O:={t | t∈Icc a b/\u<=A t};have T:MsS w:=mIcc.inter (mLe mC hd);let G:O->J->V:=λ t x=>if t∈w then ((A t^(-2:O)*‖c t x‖^4:O):V)*c t x else 0;have ho:Msb (uncurry G):=(by have y:uncurry G=(w ×ˢ (univ:Set J)).indicator (λ p:O × J=>((A p.1^(-2:O)*‖c p.1 p.2‖^4:O):V)*c p.1 p.2):=(by ext ⟨t,x⟩;simp[G,indicator]);rw[y];refine Measurable.indicator ?_ (T.prod MeasurableSet.univ);exact (cOR.mB.comp (((hd.comp mFst).pow_const (-2:O)).mul ((cNm h6).pow_const 4))).mul h6);have he:∀t∉Icc a b,G t=0:=λ t ht=>(by ext x;dsimp only[G];rw[E (λ h=>ht h.1)];rfl);have hf:∀t x,‖G t x‖<=if t∈Icc a b/\‖x‖<=m then u^(-2:O)*s^5 else 0:=λ t x=>by
   dsimp only[G]
   by_cases q:t∈w
   ·rw[D q]
    by_cases hx:‖x‖<=m
    ·rw[D ⟨q.1,hx⟩]
     have p6:A t^(-2:O)<=u^(-2:O):=rpow_le_rpow_of_nonpos pl q.2 U;have p7:‖c t x‖<=s:=by
      dsimp only[c];split_ifs with h
      ·exact h.2
      ·rw[nZ];exact pr.le
     rw[nM,cNR,rN (mN (rNN (h3 t) _) (pNN (P _) 4))]
     calc
      A t^(-2:O)*‖c t x‖^4*‖c t x‖
       =A t^(-2:O)*‖c t x‖^5:=Rg
      _<=u^(-2:O)*s^5:=mMM p6 (pLP (P _) p7 5) X X
    ·rw[E (λ h=>hx h.2)]
     have h0:c t x=0:=(by dsimp only[c];rw[E (λ h=>hx h.1)]);simp[h0]
   ·rw[E q,nZ];split_ifs
    ·positivity
    ·exact L
  have h8:∀t,MemLp (G t) 2 vl:=λ t=>by
   have hm:ASM (G t) vl:=(ho.comp (mC.prodMk mId)).aM;have S:MemLp (λ x:J=>(closedBall (0:J) m).indicator (λ _=>(u^(-2:O)*s^5:O)) x) 2 vl:=by
    rw[memLp_indicator_iff_restrict mCB]
    haveI:IsFiniteMeasure (vl.restrict (closedBall (0:J) m)):=⟨by rw[Measure.restrict_apply_univ];exact measure_closedBall_lt_top⟩
    exact memLp_const _
   refine S.mono hm (B λ x=>?_);have r:=hf t x
   by_cases hx:‖x‖<=m
   ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iM d,rN X];refine r.trans ?_;split_ifs
    ·exact L
    ·positivity
   ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iNM d,nZ];refine r.trans ?_;rw[E (λ h=>hx h.2)]
  have pc:Integrable (λ t=>‖q6 (G t)‖) vl:=by
   have pu:ASM (λ t=>‖q6 (G t)‖) vl:=(q7 ho h8).norm.aM;set ps:=√((u^(-2:O)*s^5)^2*(vl (closedBall (0:J) m)).toReal);have S:Integrable (λ t=>(Icc a b).indicator (λ _=>ps) t) vl:=(iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne));refine S.mono' pu (B λ t=>?_);rw[rN (P _)]
   by_cases ht:t∈Icc a b
   ·rw[iM ht]
    have pm:‖q6 (G t)‖^2<=(u^(-2:O)*s^5)^2*(vl (closedBall (0:J) m)).toReal:=by
     rw[w6 (h8 t)];have p9:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>(u^(-2:O)*s^5)^2) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt))
     calc
      ∫ x:J,‖G t x‖^2
       <=∫ x:J,(closedBall (0:J) m).indicator (λ _=>(u^(-2:O)*s^5)^2) x:=iMo (h8 t).norm.integrable_sq p9 λ x=>by
         have r:=hf t x
         by_cases hx:‖x‖<=m
         ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
          rw[iM d];rw[D ⟨ht,hx⟩] at r
          exact pLP (P _) r 2
         ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
          rw[iNM d];rw[E (λ h=>hx h.2)] at r
          have:‖G t x‖=0:=le_antisymm r (P _)
          rw[this];norm_num
      _=(u^(-2:O)*s^5)^2*(vl (closedBall (0:J) m)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mK]
    calc
     ‖q6 (G t)‖=√(‖q6 (G t)‖^2):=(rSqS (P _)).symm
     _<=ps:=rSqL pm
   ·rw[iNM ht,he t ht,wt,nZ]
  have pd:∀t,Integrable (λ x:J=>‖G t x‖^(6/5:O)) vl:=λ t=>by
   have hm:ASM (λ x:J=>‖G t x‖^(6/5:O)) vl:=((cNm (ho.comp (mC.prodMk mId))).pow_const (6/5:O)).aM;have S:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>(u^(-2:O)*s^5)^(6/5:O)) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));refine S.mono' hm (B λ x=>?_);rw[rN (rNN (P _) _)];have r:=hf t x
   by_cases hx:‖x‖<=m
   ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iM d];have pw:‖G t x‖<=u^(-2:O)*s^5:=r.trans (by split_ifs <;> [exact L;positivity]);exact rLP (P _) pw U
   ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iNM d];rw[E (λ h=>hx h.2)] at r;have:‖G t x‖=0:=le_antisymm r (P _);rw[this,rZR U]
  have h7:∀t,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)=if t∈w then A t else 0:=λ t=>by
   by_cases q:t∈w
   ·rw[D q]
    have h4:0<A t:=lt_of_lt_of_le pl q.2;have pn:∀x,‖G t x‖^(6/5:O)=A t^(-(12/5:O))*‖c t x‖^6:=λ x=>by
     dsimp only[G];rw[D q,nM,cNR,rN (mN (rNN (h3 t) _) (pNN (P _) 4)),mAs,show ‖c t x‖^4*‖c t x‖=‖c t x‖^5 by ring,mul_rpow (rNN (h3 t) _) (pNN (P _) 5),← rpow_mul (h3 t),← rpow_natCast ‖c t x‖ 5,← rpow_mul (P _)]
     norm_num [rpow_natCast]
    simp_rw[pn];rw[iCM];have pp:∫ x:J,‖c t x‖^6=A t^(3:O):=by dsimp only[A];rw[← rpow_mul (Y λ _=>pNN (P _) 6)];norm_num
    rw[pp,← rpow_add h4,← rpow_mul h4.le];norm_num
   ·rw[E q]
    have h0:∀x,‖G t x‖^(6/5:O)=0:=λ x=>(by dsimp only[G];rw[E q,nZ,rZR U]);simp[h0,rZR (by norm_num:(5/3:O)≠0)]
  have hp:Integrable (λ t=>(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)) vl:=by
   simp_rw[h7];have S:Integrable (λ t=>(Icc a b).indicator (λ _=>(s^6*(vl (closedBall (0:J) m)).toReal)^(1/3:O)) t) vl:=(iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne));refine S.mono' ((hd.ite T mC).aM) (B λ t=>?_)
   by_cases q:t∈w
   ·rw[D q,iM q.1,rN (h3 t)]
    exact pf t
   ·rw[E q,nZ];by_cases ht:t∈Icc a b
    ·rw[iM ht];positivity
    ·rw[iNM ht]
  have hg:∀t∈Icc a b,Integrable (λ x:J=>sR (v t x)*G t x) vl:=λ t ht=>by
   have hm:ASM (λ x:J=>sR (v t x)*G t x) vl:=((cCC.mB.comp (hv_m.comp (mC.prodMk mId))).mul (ho.comp (mC.prodMk mId))).aM;have S:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>s*(u^(-2:O)*s^5)) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));refine S.mono' hm (B λ x=>?_);rw[nM,RCLike.norm_conj]
   by_cases q:t∈w
   ·by_cases hxv:‖x‖<=m/\‖v t x‖<=s
    ·have d:x∈closedBall (0:J) m:=mCb.mpr (by rw[dZR];exact hxv.1)
     rw[iM d];have r:=hf t x;rw[D ⟨ht,hxv.1⟩] at r;exact mMM hxv.2 r (P _) pr.le
    ·have h0:G t x=0:=by dsimp only[G,c];rw[D q,E hxv,mZ]
     rw[h0,nZ,mZ];by_cases hx:x∈closedBall (0:J) m
     ·rw[iM hx];positivity
     ·rw[iNM hx]
   ·have h0:G t x=0:=by dsimp only[G];rw[E q]
    rw[h0,nZ,mZ];by_cases hx:x∈closedBall (0:J) m
    ·rw[iM hx];positivity
    ·rw[iNM hx]
  have hj:∀t∈Icc a b,(∫ x:J,(sR (v t x)*G t x).re)=if u<=A t then A t else 0:=λ t ht=>by
   by_cases hεA:u<=A t
   ·have q:t∈w:=⟨ht,hεA⟩
    rw[D hεA];have h4:0<A t:=lt_of_lt_of_le pl hεA;have pn:∀x,(sR (v t x)*G t x).re=A t^(-2:O)*‖c t x‖^6:=λ x=>by
     dsimp only[G];rw[D q]
     by_cases hxv:‖x‖<=m/\‖v t x‖<=s
     ·have hh:c t x=v t x:=by dsimp only[c];rw[D hxv]
      rw[hh];have pg:sR (v t x)*(((A t^(-2:O)*‖v t x‖^4:O):V)*v t x)=((A t^(-2:O)*‖v t x‖^4:O):V)*(sR (v t x)*v t x):=Rg;rw[pg,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re];ring
     ·have hh:c t x=0:=by dsimp only[c];rw[E hxv]
      simp[hh]
    simp_rw[pn];rw[iCM];have pp:∫ x:J,‖c t x‖^6=A t^(3:O):=by dsimp only[A];rw[← rpow_mul (Y λ _=>pNN (P _) 6)];norm_num
    rw[pp,← rpow_add h4];norm_num
   ·have q:t∉w:=λ h=>hεA h.2
    rw[E hεA];have h0:∀x,(sR (v t x)*G t x).re=0:=λ x=>by dsimp only[G];rw[E q,mZ,Complex.zero_re]
    simp[h0]
  have pv:=hdual G ho he h8 pc pd hp hg;have hv:(∫ t in Icc a b,∫ x:J,(sR (v t x)*G t x).re)=∫ t in Icc a b,(if u<=A t then A t else 0):=sICF mIcc hj;have hr:(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O))=∫ t in Icc a b,(if u<=A t then A t else 0):=by
   refine sICF mIcc λ t ht=>?_;rw[h7 t]
   by_cases hεA:u<=A t
   ·rw[D ⟨ht,hεA⟩,D hεA]
   ·rw[E (λ h=>hεA h.2),E hεA]
  rw[hv,hr] at pv;set hb:=∫ t in Icc a b,(if u<=A t then A t else 0);have hl:0<=hb:=sIN mIcc λ t _=>by split_ifs <;> [exact h3 t;exact L]
  by_cases hI0:hb=0
  ·rw[hI0];exact Q M_bd
  ·have p5:0<hb:=lLN hl (Ne.symm hI0)
   have pm:√hb<=M_bd:=(by have r:√hb*√hb<=M_bd*√hb:=(by rwa[Real.mul_self_sqrt hl]);exact le_of_mul_le_mul_right r (rSp p5))
   calc
    hb=(√hb)^2:=(Real.sq_sqrt hl).symm
    _<=M_bd^2:=pLP (rSqN _) pm 2
 have hi:∀R N:ℕ,
   let m:O:=(R:O)+1;let s:O:=(N:O)+1;let c:O->J->V:=λ t x=>if ‖x‖<=m/\‖v t x‖<=s then v t x else 0
   ∫⁻ t in Icc a b,(∫⁻ x:J,eR (‖c t x‖^6))^(1/3:O)<=eR (M_bd^2):=by
  intro R N m s c;let A:O->O:=λ t=>(∫ x:J,‖c t x‖^6)^(1/3:O);let ha:Set (O × J):={p | ‖p.2‖<=m/\‖v p.1 p.2‖<=s};have h9:MsS ha:=(mLe (cNm mSnd) mC).inter (mLe (cNm hv_m) mC);have h6:Msb (uncurry c):=(by have y:uncurry c=ha.indicator (uncurry v):=(by ext ⟨t,x⟩;simp[c,ha,indicator]);rw[y];exact hv_m.indicator h9);have hd:Msb A:=(((cNm h6).pow_const 6).sM.integral_prod_right.mB).pow_const (1/3:O);have h3:∀t,0<=A t:=λ t=>rNN (Y λ _=>pNN (P _) 6) _;have hc:∀t,Integrable (λ x:J=>‖c t x‖^6) vl:=λ t=>by
   have S:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>s^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));refine S.mono' ((cNm (h6.comp (mC.prodMk mId))).pow_const 6).aM (B λ x=>?_);rw[rN (pNN (P _) 6)]
   by_cases hx:‖x‖<=m
   ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iM d];dsimp only[c];split_ifs with h
    ·exact pLP (P _) h.2 6
    ·rw[nZ,zero_pow U];positivity
   ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
    rw[iNM d];dsimp only[c];rw[E (λ h=>hx h.1),nZ,zero_pow U]
  have pe:∀t,(∫⁻ x:J,eR (‖c t x‖^6))^(1/3:O)=eR (A t):=λ t=>(by rw[← eFi (hc t) (B λ _=>pNN (P _) 6),eRp (Y λ _=>pNN (P _) 6) U]);simp_rw[pe];let f:ℕ->O->ℝ≥0∞:=λ k t=>eR (if ((k:O)+1)⁻¹<=A t then A t else 0);have pk:∀k,Msb (f k):=λ k=>eOR.mB.comp (hd.ite (mLe mC hd) mC);have hz:Monotone f:=λ k1 k2 hle t=>by
   dsimp only[f];refine eRl ?_;have ph:((k2:O)+1)⁻¹<=((k1:O)+1)⁻¹:=inv_anti₀ X (by exact_mod_cast Nat.add_le_add_right hle 1)
   by_cases r:((k1:O)+1)⁻¹<=A t
   ·rw[D r,D (ph.trans r)]
   ·rw[E r];split_ifs <;> [exact h3 t;exact L]
  have hq:(λ t=>eR (A t))=λ t=>⨆ k:ℕ,f k t:=by
   ext t
   by_cases hAt0:A t=0
   ·rw[hAt0,eRz]
    symm;refine le_antisymm (iSup_le λ k=>?_) bot_le;dsimp only[f];rw[hAt0,E (not_le_of_gt (by positivity:(0:O)<((k:O)+1)⁻¹)),eRz]
   ·have h4:0<A t:=lLN (h3 t) (Ne.symm hAt0)
    refine le_antisymm ?_ (iSup_le λ k=>eRl (by split_ifs <;> [exact L;exact h3 t]));obtain ⟨k,hk⟩:=exists_nat_gt (A t)⁻¹;have p8:((k:O)+1)⁻¹<=A t:=(by have r:(A t)⁻¹<(k:O)+1:=K;exact le_of_lt ((inv_lt_comm₀ h4 (by positivity:(0:O)<(k:O)+1)).mp r));refine le_trans ?_ (le_iSup (λ k=>f k t) k);dsimp only[f];rw[D p8]
  rw[hq,lintegral_iSup pk hz];refine iSup_le λ k=>?_;have p4:IgO (λ t=>if ((k:O)+1)⁻¹<=A t then A t else 0) (Icc a b) vl:=by
   have pb:∀t,A t<=(s^6*(vl (closedBall (0:J) m)).toReal)^(1/3:O):=λ t=>by
    refine rLP (Y λ _=>pNN (P _) 6) ?_ U;have S:Integrable (λ x:J=>(closedBall (0:J) m).indicator (λ _=>s^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=mBt))
    calc
     ∫ x:J,‖c t x‖^6
      <=∫ x:J,(closedBall (0:J) m).indicator (λ _=>s^6) x:=iMo (hc t) S λ x=>by
        by_cases hx:‖x‖<=m
        ·have d:x∈closedBall (0:J) m:=by rwa[mCb,dZR]
         rw[iM d];dsimp only[c]
         split_ifs with h <;> [exact pLP (P _) h.2 6;(rw[nZ,zero_pow U];positivity)]
        ·have d:x∉closedBall (0:J) m:=by rwa[mCb,dZR]
         rw[iNM d];dsimp only[c];rw[E (λ h=>hx h.1),nZ,zero_pow U]
     _=s^6*(vl (closedBall (0:J) m)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mK]
   refine (iOC (C:=(s^6*(vl (closedBall (0:J) m)).toReal)^(1/3:O)) (hs:=measure_Icc_lt_top.ne)).mono' (hd.ite (mLe mC hd) mC).aM (B λ t=>?_);split_ifs
   ·rw[rN (h3 t)];exact pb t
   ·rw[nZ];positivity
  rw[← eFi p4 (B λ t=>by
    change (0:O)<=if ((k:O)+1)⁻¹<=A t then A t else 0;split_ifs
    ·exact h3 t
    ·exact L)]
  exact eRl (p0 R N k)
 let g:ℕ->O->ℝ≥0∞:=λ n t=>(∫⁻ x:J,eR (‖if ‖x‖<=(n:O)+1/\‖v t x‖<=(n:O)+1 then v t x else 0‖^6))^(1/3:O);have pj:∀n,Msb (g n):=λ n=>by
  let Sn:Set (O × J):={p | ‖p.2‖<=(n:O)+1/\‖v p.1 p.2‖<=(n:O)+1};have po:MsS Sn:=(mLe (cNm mSnd) mC).inter (mLe (cNm hv_m) mC);have pt:Msb (λ p:O × J=>eR (‖Sn.indicator (uncurry v) p‖^6)):=eOR.mB.comp ((cNm (hv_m.indicator po)).pow_const 6);have y:g n=λ t=>(∫⁻ x:J,eR (‖Sn.indicator (uncurry v) (t,x)‖^6))^(1/3:O):=by
   ext t;dsimp only[g];congr 1;refine lC λ x=>?_
   by_cases r:‖x‖<=(n:O)+1/\‖v t x‖<=(n:O)+1
   ·simp only[Sn,indicator,mSo,uncurry,r,↓reduceIte]
   ·simp only[Sn,indicator,mSo,uncurry,r,↓reduceIte]
  rw[y];exact (Measurable.lintegral_prod_right' pt).pow_const (1/3:O)
 have hy:Monotone g:=λ n1 n2 hle t=>by
  dsimp only[g];refine eL (lM λ x=>eRl ?_) U;have M:(n1:O)+1<=(n2:O)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
  by_cases r:‖x‖<=(n1:O)+1/\‖v t x‖<=(n1:O)+1
  ·rw[D r,D ⟨r.1.trans M,r.2.trans M⟩]
  ·rw[E r,nZ,zero_pow U];exact pNN (P _) 6
 have p2:(λ t=>(∫⁻ x:J,eR (‖v t x‖^6))^(1/3:O))=λ t=>⨆ n:ℕ,g n t:=by
  ext t;let h:ℕ->J->ℝ≥0∞:=λ n x=>eR (‖if ‖x‖<=(n:O)+1/\‖v t x‖<=(n:O)+1 then v t x else 0‖^6);have pi:∀n,Msb (h n):=λ n=>by
   let Sn:Set J:={x | ‖x‖<=(n:O)+1/\‖v t x‖<=(n:O)+1};have pq:Msb (v t):=hv_m.comp (mC.prodMk mId);have po:MsS Sn:=(mLe cN.mB mC).inter (mLe (cNm pq) mC);have y:h n=λ x=>eR (‖Sn.indicator (v t) x‖^6):=by
    ext x
    by_cases r:‖x‖<=(n:O)+1/\‖v t x‖<=(n:O)+1
    ·simp only[h,Sn,indicator,mSo,r,↓reduceIte]
    ·simp only[h,Sn,indicator,mSo,r,↓reduceIte]
   rw[y];exact eOR.mB.comp ((cNm (pq.indicator po)).pow_const 6)
  have hw:Monotone h:=λ n1 n2 hle x=>by
   dsimp only[h];refine eRl ?_;have M:(n1:O)+1<=(n2:O)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
   by_cases r:‖x‖<=(n1:O)+1/\‖v t x‖<=(n1:O)+1
   ·rw[D r,D ⟨r.1.trans M,r.2.trans M⟩]
   ·rw[E r,nZ,zero_pow U];exact pNN (P _) 6
  have p1:(λ x=>eR (‖v t x‖^6))=λ x=>⨆ n:ℕ,h n x:=by
   ext x;refine le_antisymm ?_ (iSup_le λ n=>eRl (by
    split_ifs <;> [exact L;(rw[nZ,zero_pow U];exact pNN (P _) 6)]))
   obtain ⟨n,hn⟩:=exists_nat_ge (max ‖x‖ ‖v t x‖);refine le_trans ?_ (le_iSup (λ n=>h n x) n);dsimp only[h];have r:‖x‖<=(n:O)+1:=(lML _ _).trans (hn.trans K);have h2:‖v t x‖<=(n:O)+1:=(lMR _ _).trans (hn.trans K);rw[D ⟨r,h2⟩]
  rw[p1,lintegral_iSup pi hw];have pa:Continuous (λ z:ℝ≥0∞=>z^(1/3:O)):=ENNReal.continuous_rpow_const;have hu:Monotone (λ z:ℝ≥0∞=>z^(1/3:O)):=λ a b hab=>eL hab U;exact hu.map_iSup_of_continuousAt pa.continuousAt (by simp[g,h])
 rw[p2,lintegral_iSup pj hy];exact iSup_le λ n=>hi n n
lemma wR:∃C_H > (0:O),∀(a b:O),a<=b->∀(f:L2R3) (v:O->J->V),Msb (uncurry v)->(∀t∈Icc a b,(q0 t f:J->V)=ᵐ[vl] v t)->∫⁻ t in Icc a b,(∫⁻ x:J,eR (‖v t x‖^6))^(1/3:O)<=eR (C_H*‖f‖^2):=by
 obtain ⟨d,c,g⟩:=zx;refine ⟨d,c,λ a b hab f v hvm hvae=>?_⟩;set h:O:=√d*‖f‖;have r:0<=h:=mN (rSqN _) (P _);have s:h^2=d*‖f‖^2:=by dsimp only[h];rw[mPw,Real.sq_sqrt c.le]
 rw[← s];refine wE hab r hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_;have w:Integrable (λ t=>q6 (G t)) vl:=hGL1.mono' (q7 hGm hG2).aM (B λ _=>L);have q:IgO (λ t=>q0 (-t) (q6 (G t))) (Icc a b) vl:=qh w.iO;have z:(∫ t in Icc a b,∫ x:J,(sR (v t x)*G t x).re)=(⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_V).re:=(by have n:∀t∈Icc a b,(∫ x:J,(sR (v t x)*G t x).re)=(⟪f,q0 (-t) (q6 (G t))⟫_V).re:=λ t ht=>(by have M:⟪f,q0 (-t) (q6 (G t))⟫_V=⟪q0 t f,q6 (G t)⟫_V:=(by rw[wf]);rw[M,L2.inner_def];change _=Complex.reCLM (∫ x:J,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qm (hG2 t)] with x m k;rw[m,k];simp[RCLike.inner_apply',mK]);rw[sICF mIcc n];have u:(⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_V)=∫ t in Icc a b,⟪f,q0 (-t) (q6 (G t))⟫_V:=(innerSL V f).integral_comp_comm q |>.symm;rw[u];change _=Complex.reCLM (∫ t in Icc a b,(innerSL V f) (q0 (-t) (q6 (G t))));rw[← Complex.reCLM.integral_comp_comm ((innerSL V f).integrable_comp q)];rfl);rw[z];have p:=g a b hab G hGm hGsupp hG2 hGL1 hG65 hG65_L2;have y:‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖<=√d*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by
  calc
   ‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖
    =√(‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖^2):=(rSqS (P _)).symm
   _<=√(d*∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=rSqL p
   _=√d*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=rSqM c.le _
 calc
  (⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_V).re
   <=‖⟪f,∫ t in Icc a b,q0 (-t) (q6 (G t))⟫_V‖:=Complex.re_le_norm _
  _<=‖f‖*‖∫ t in Icc a b,q0 (-t) (q6 (G t))‖:=nILN _ _
  _<=‖f‖*(√d*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O))):=Z y (P _)
  _=h*√(∫ t in Icc a b,(∫ x:J,‖G t x‖^(6/5:O))^(5/3:O)):=by dsimp only[h];ring
lemma z8:∃C_R > (0:O),∀(a b:O),a<=b->∀(F:O->J->V) (v:O->J->V),Msb (uncurry F)->(∀s∉Icc a b,F s=0)->(∀s,MemLp (F s) 2 vl)->Integrable (λ s=>‖q6 (F s)‖) vl->(∀s,Integrable (λ x:J=>‖F s x‖^(6/5:O)) vl)->Integrable (λ s=>(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O)) vl->Msb (uncurry v)->(∀t∈Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q6 (F s))):L2R3):J->V)=ᵐ[vl] v t)->∫⁻ t in Icc a b,(∫⁻ x:J,eR (‖v t x‖^6))^(1/3:O)<=eR (C_R*∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O)):=by
 obtain ⟨d,c,f⟩:=wz;refine ⟨d^2,by positivity,λ a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩;have q:Integrable (λ s=>q6 (F s)) vl:=hFL1.mono' (q7 hFm hF2).aM (B λ _=>lR);have u:0<=∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>rNN (Y λ _=>rNN (P _) _) _;set p:O:=d*√(∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O));have y:0<=p:=mN c.le (rSqN _);have M:p^2=d^2*∫ s in Icc a b,(∫ x:J,‖F s x‖^(6/5:O))^(5/3:O):=by dsimp only[p];rw[mPw,Real.sq_sqrt u]
 rw[← M];refine wE hab y hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_;have T:Integrable (λ t=>q6 (G t)) vl:=hGL1.mono' (q7 hGm hG2).aM (B λ _=>lR);have h2:(∫ t in Icc a b,∫ x:J,(sR (v t x)*G t x).re)=(∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_V).re:=by
  have n:∀t∈Icc a b,(∫ x:J,(sR (v t x)*G t x).re)=(∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_V).re:=λ t ht=>by
   have N:IgO (λ s=>q0 (-s) (q6 (F s))) (Icc a t) vl:=qh q.iO;have h1:(∫ x:J,(sR (v t x)*G t x).re)=(⟪q0 t (∫ s in Icc a t,q0 (-s) (q6 (F s))),q6 (G t)⟫_V).re:=(by rw[L2.inner_def];change _=Complex.reCLM (∫ x:J,_);rw[← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qm (hG2 t)] with x k h;rw[k,h];simp[RCLike.inner_apply',mK]);rw[h1];congr 1;rw[wf];let L:L2R3 →L[O] V:=
    {toLinearMap:=
      {toFun:=λ w=>⟪w,q0 (-t) (q6 (G t))⟫_V
       map_add':=λ w1 w2=>inner_add_left w1 w2 _
       map_smul':=λ r w=>by
        simp only[RingHom.id_apply];change ⟪(r:V) • w,q0 (-t) (q6 (G t))⟫_V=(r:V)*⟪w,q0 (-t) (q6 (G t))⟫_V;rw[inner_smul_left,cCjR] }
     cont:=cId.inner H }
   change L (∫ s in _,_)=_;rw[← L.integral_comp_comm N];exact sCS Ioo_ae_eq_Icc.symm
  rw[sICF mIcc n];have h0:IgO (λ t=>∫ s in Ioo a t,⟪q0 (-s) (q6 (F s)),q0 (-t) (q6 (G t))⟫_V) (Icc a b) vl:=by
   let g:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};have h5:MsS g:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst));have S:Integrable (λ z:O × O=>g.indicator (λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_V) z) (vl.prod vl):=by
    have m:ASM (λ z:O × O=>g.indicator (λ z=>⟪q0 (-z.2) (q6 (F z.2)),q0 (-z.1) (q6 (G z.1))⟫_V) z) (vl.prod vl):=(aIn (𝕜:=V) (q1 q.aM).comp_snd (q1 T.aM).comp_fst).indicator h5;refine (hGL1.mul_prod hFL1).mono' m (B λ z=>?_)
    by_cases hz:z∈g
    ·rw[iM hz]
     calc
      _<=‖q0 (-z.2) (q6 (F z.2))‖*‖q0 (-z.1) (q6 (G z.1))‖:=nILN _ _
      _=‖q6 (G z.1)‖*‖q6 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mK]
    ·rw[iNM hz,nZ];exact mN (P _) (P _)
   refine S.integral_prod_left.iO.congr_fun (λ t ht=>?_) mIcc;dsimp only;rw[← iInd mIoo];congr 1;ext s;simp only[indicator,g,mSo,ht,true_and]
  change _=Complex.reCLM (∫ t in Icc a b,_);rw[← Complex.reCLM.integral_comp_comm h0];rfl
 rw[h2];exact (Complex.re_le_norm _).trans (f a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2)
end EndpointStrichartz
end
end ES
namespace ES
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
def q3 (ψ:SW J V) (τ:O) (x:J):V:=
 ∫ ξ,fC ⟪ξ,x⟫_O • (q2 τ ξ*((𝓕 ψ:SW J V):J->V) ξ)
def q4 (ψ:SW J V) (j:W) (τ:O) (x:J):V:=
 ∫ ξ,fC ⟪ξ,x⟫_O • (((2*π*ξ j:O):V)*cI*q2 τ ξ*((𝓕 ψ:SW J V):J->V) ξ)
def qv (ψ:SW J V) (j:W) (τ:O) (x:J):V:=
 ∫ ξ,fC ⟪ξ,x⟫_O • (((-(4*π^2*(ξ j)^2):O):V)*q2 τ ξ*((𝓕 ψ:SW J V):J->V) ξ)
def ql (ψ:SW J V) (τ:O) (x:J):V:=
 ∫ ξ,fC ⟪ξ,x⟫_O • (((-(4*π^2*‖ξ‖^2):O):V)*cI*q2 τ ξ*((𝓕 ψ:SW J V):J->V) ξ)
lemma zB (ψ:SW J ℂ) (τ:O):ContDiff O 2 (q3 ψ τ):=by
 let a:SW J ℂ:=𝓕 ψ;have d:=VectorFourier.contDiff_fourierIntegral (V:=J) (W:=J) (E:=ℂ) (N:=2) (μ:=vl) (-innerSL O) (f:=λ b=>q2 τ b*(a:J->ℂ) b) (λ n _=>by
  have g:Integrable (λ b:J=>‖b‖^n*‖(a:J->ℂ) b‖) vl:=a.integrable_pow_mul vl n;refine g.congr (B λ b=>?_);dsimp only;rw[nM,qe,e])
 have c:VectorFourier.fourierIntegral fC vl (-innerSL O).toLinearMap₁₂ (λ b=>q2 τ b*(a:J->ℂ) b)=q3 ψ τ:=(by ext x;unfold VectorFourier.fourierIntegral q3;refine iCA (B λ b=>?_);simp[a]);rwa[c] at d
lemma qO (ψ:SW J V) (τ:O):(q0 τ (ψ.toLp 2 vl):J->V)=ᵐ[vl] q3 ψ τ:=by let a:SW J V:=𝓕 ψ;have k:q0 τ (ψ.toLp 2 vl)=(FT).symm (qa τ (a.toLp 2 vl)):=(by show (FT).symm (qa τ (FT (ψ.toLp 2 vl)))=_;congr 2;exact SchwartzMap.toLp_fourier_eq ψ);have d:Integrable (λ b=>q2 τ b*(a:J->V) b) vl:=(by refine a.integrable.norm.mono' ((qx τ).aM.mul a.cn.aM) (B λ b=>by rw[nM,qe,e]));have c:MemLp (λ b=>q2 τ b*(a:J->V) b) 2 vl:=(by refine (a.memLp 2 vl).mono ((qx τ).aM.mul a.cn.aM) (B λ b=>by rw[nM,qe,e]));have m:qa τ (a.toLp 2 vl)=c.toLp (λ b=>q2 τ b*(a:J->V) b):=(by apply Lp.ext;filter_upwards [qn τ (a.toLp 2 vl),SchwartzMap.coeFn_toLp a 2 vl,c.cL] with b h g f;rw[h,g,f]);rw[k,m];refine (qt d c).trans (B λ x=>?_);exact fIv _ _
lemma qK (ψ:SW J V):Continuous (uncurry (q3 ψ)):=by
 let a:SW J V:=𝓕 ψ;refine continuous_of_dominated (bound:=λ c=>‖(a:J->V) c‖) ?_ ?_ a.integrable.norm ?_
 ·intro ⟨b,x⟩
  exact ((cfC.comp (cId.inner H)).smul ((qd b).mul a.cn)).aM
 ·intro ⟨b,x⟩
  exact B λ c=>(by simp[a,cSD,qb,qe])
 ·refine B λ c=>?_
  have d:Continuous (λ b:O=>q2 b c):=(by unfold q2;exact cCE.comp ((cOR.comp (((H.mul cId).mul H).neg)).mul H));exact (cfC.comp (H.inner cSnd)).smul ((d.comp cFst).mul H)
lemma wy (ψ:SW J V) (j:W):Continuous (uncurry (q4 ψ j)):=by
 let b:SW J V:=𝓕 ψ;have g:Integrable (λ a:J=>(2*π)*(‖a‖^1*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 1).cM (2*π);refine continuous_of_dominated (bound:=λ a=>(2*π)*(‖a‖^1*‖(b:J->V) a‖)) ?_ ?_ g ?_
 ·intro ⟨d,x⟩
  have c:Continuous (λ a:J=>(((2*π*a j:O):V)*cI)):=(cOR.comp (H.mul (pCA 2 _ j))).mul H;exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd d)).mul b.cn)).aM
 ·intro ⟨d,x⟩
  exact B λ a=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,e,mul_one,norm_real,rNA,pow_one];rw[aOP two_pos,aOP pi_pos];have f:|a j|<=‖a‖:=by simpa[rNA] using pNL (p:=2) a j
   calc 2*π*|a j| *‖((𝓕 ψ:SW J V):J->V) a‖
     =(2*π)*(|a j| *‖(b:J->V) a‖):=by dsimp only[b];ring
    _<=(2*π)*(‖a‖*‖(b:J->V) a‖):=Z (F f (P _)) X
 ·refine B λ a=>?_
  have h:Continuous (λ d:O=>q2 d a):=(by unfold q2;exact cCE.comp ((cOR.comp (((H.mul cId).mul H).neg)).mul H));exact (cfC.comp (H.inner cSnd)).smul (((H.mul (h.comp cFst))).mul H)
lemma wx (ψ:SW J V):Continuous (uncurry (ql ψ)):=by
 let b:SW J V:=𝓕 ψ;have f:Integrable (λ a:J=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 2).cM (4*π^2);refine continuous_of_dominated (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) ?_ ?_ f ?_
 ·intro ⟨d,x⟩
  have c:Continuous (λ a:J=>(((-(4*π^2*‖a‖^2):O):V)*cI)):=(cOR.comp ((H.mul (cN.pow 2)).neg)).mul H;exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd d)).mul b.cn)).aM
 ·intro ⟨d,x⟩
  exact B λ a=>(by simp only[cSmd,nM,qb,Complex.norm_I,qe,e,mul_one,norm_real,rNA,abs_neg];rw[aON X,mAs])
 ·refine B λ a=>?_
  have g:Continuous (λ d:O=>q2 d a):=(by unfold q2;exact cCE.comp ((cOR.comp (((H.mul cId).mul H).neg)).mul H));exact (cfC.comp (H.inner cSnd)).smul (((H.mul (g.comp cFst))).mul H)
lemma zd (ψ:SW J V) (τ:O) (x:J):HasDerivAt (λ s=>q3 ψ s x) (ql ψ τ x) τ:=by
 let b:SW J V:=𝓕 ψ;have h:Integrable (λ a:J=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 2).cM (4*π^2);have m:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x⟫_O • (q2 s a*(b:J->V) a)) (F':=λ s a=>fC ⟪a,x⟫_O • (((-(4*π^2*‖a‖^2):O):V)*cI*q2 s a*(b:J->V) a)) (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) (B λ s=>((cfC.comp (cId.inner H)).smul ((qd s).mul b.cn)).aM) (b.integrable.norm.mono' ((cfC.comp (cId.inner H)).smul ((qd τ).mul b.cn)).aM (B λ a=>by simp[cSD,qb,qe])) (by
  have c:Continuous (λ a:J=>(((-(4*π^2*‖a‖^2):O):V)*cI)):=(cOR.comp ((H.mul (cN.pow 2)).neg)).mul H;exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM)
  (B λ a s _=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,e,mul_one,norm_real,rNA,abs_neg];rw[aON X,mAs])
  h
  (B λ a s _=>by
   have g:HasDerivAt (λ r:O=>((-(4*π^2*r*‖a‖^2):O):V)*cI) (((-(4*π^2*‖a‖^2):O):V)*cI) s:=(by have q:HasDerivAt (λ r:O=>-(4*π^2*r*‖a‖^2)) (-(4*π^2*‖a‖^2)) s:=(by have h0:HasDerivAt (λ r:O=>-(4*π^2*‖a‖^2)*r) (-(4*π^2*‖a‖^2)) s:=(by simpa using (hDI s).cM (-(4*π^2*‖a‖^2)));have d:(λ r:O=>-(4*π^2*r*‖a‖^2))=λ r=>-(4*π^2*‖a‖^2)*r:=(by ext r;ring);rwa[d]);have f:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s q).mul_const cI;exact f);have k:HasDerivAt (λ r:O=>q2 r a) (q2 s a*(((-(4*π^2*‖a‖^2):O):V)*cI)) s:=g.cexp;have f:=(k.mul_const ((b:J->V) a)).cM (fC ⟪a,x⟫_O:V);have n:(λ r:O=>(fC ⟪a,x⟫_O:V)*(q2 r a*(b:J->V) a))=(λ r:O=>fC ⟪a,x⟫_O • (q2 r a*(b:J->V) a)):=(by ext r;simp[cSD]);have p:(fC ⟪a,x⟫_O:V)*(q2 s a*(((-(4*π^2*‖a‖^2):O):V)*cI)*(b:J->V) a)=fC ⟪a,x⟫_O • (((-(4*π^2*‖a‖^2):O):V)*cI*q2 s a*(b:J->V) a):=(by simp only[cSmd];ring);rw[← n,← p];exact f)
 exact m.2
set_option maxHeartbeats 600000 in
lemma wk (ψ:SW J V) (j:W) (τ:O) (x:J):HasDerivAt (λ s:O=>q3 ψ τ (x+s • single j (1:O))) (q4 ψ j τ x) 0:=by
 let b:SW J V:=𝓕 ψ;have m:Integrable (λ a:J=>(2*π)*(‖a‖^1*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 1).cM (2*π);have q:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x+s • single j (1:O)⟫_O • (q2 τ a*(b:J->V) a)) (F':=λ s a=>fC ⟪a,x+s • single j (1:O)⟫_O • (((2*π*a j:O):V)*cI*q2 τ a*(b:J->V) a)) (bound:=λ a=>(2*π)*(‖a‖^1*‖(b:J->V) a‖)) (B λ s=>((cfC.comp (cId.inner H)).smul ((qd τ).mul b.cn)).aM) (b.integrable.norm.mono' ((cfC.comp (cId.inner H)).smul ((qd τ).mul b.cn)).aM (B λ a=>by simp[cSD,qb,qe])) (by
  have c:Continuous (λ a:J=>(((2*π*a j:O):V)*cI)):=(cOR.comp (H.mul (pCA 2 _ j))).mul H;exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM)
  (B λ a s _=>by
   simp only[cSmd,nM,qb,Complex.norm_I,qe,e,mul_one,norm_real,rNA,pow_one];rw[aOP two_pos,aOP pi_pos];have g:|a j|<=‖a‖:=by simpa[rNA] using pNL (p:=2) a j
   calc 2*π*|a j| *‖(b:J->V) a‖
     =(2*π)*(|a j| *‖(b:J->V) a‖):=A
    _<=(2*π)*(‖a‖*‖(b:J->V) a‖):=Z (mR g (P _)) X)
  m
  (B λ a s _=>by
   have t:∀r:O,⟪a,x+r • single j (1:O)⟫_O=⟪a,x⟫_O+r*a j:=λ r=>(by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp);have h:∀r:O,(fC ⟪a,x+r • single j (1:O)⟫_O:V)=Complex.exp (2*π*cI*((⟪a,x⟫_O+r*a j:O):V)):=λ r=>(by rw[fCa,t r];congr 1;push_cast;ring);have k:HasDerivAt (λ r:O=>2*π*cI*((⟪a,x⟫_O+r*a j:O):V)) (((2*π*a j:O):V)*cI) s:=(by have w:HasDerivAt (λ r:O=>⟪a,x⟫_O+r*a j) (a j) s:=(by simpa using ((hDI s).mul_const (a j)).const_add ⟪a,x⟫_O);have d:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s w).cM (2*π*cI);have f:(2*↑π*cI)*(Complex.ofRealCLM (a j))=(((2*π*a j:O):V)*cI):=(by rw[Complex.ofRealCLM_apply];push_cast;ring);rwa[f] at d);have n:=k.cexp.mul_const (q2 τ a*(b:J->V) a);have u:(λ r:O=>Complex.exp (2*π*cI*((⟪a,x⟫_O+r*a j:O):V))*(q2 τ a*(b:J->V) a))=(λ r:O=>fC ⟪a,x+r • single j 1⟫_O • (q2 τ a*(b:J->V) a)):=(by ext r;simp only[cSmd,h r]);have v:Complex.exp (2*π*cI*((⟪a,x⟫_O+s*a j:O):V))*(((2*π*a j:O):V)*cI)*(q2 τ a*(b:J->V) a)=fC ⟪a,x+s • single j 1⟫_O • (((2*π*a j:O):V)*cI*q2 τ a*(b:J->V) a):=(by simp only[cSmd,h s];ring);rw[← u,← v];exact n)
 have d:=q.2;simp only[zero_smul,add_zero] at d;exact d
lemma wO (ψ:SW J V) (j:W) (τ:O) (x:J):HasDerivAt (λ s:O=>q4 ψ j τ (x+s • single j (1:O))) (qv ψ j τ x) 0:=by
 let b:SW J V:=𝓕 ψ;have q:Integrable (λ a:J=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 2).cM (4*π^2);have u:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s a=>fC ⟪a,x+s • single j (1:O)⟫_O • (((2*π*a j:O):V)*cI*q2 τ a*(b:J->V) a)) (F':=λ s a=>fC ⟪a,x+s • single j (1:O)⟫_O • (((-(4*π^2*(a j)^2):O):V)*q2 τ a*(b:J->V) a)) (bound:=λ a=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) (B λ s=>by
  have c:Continuous (λ a:J=>(((2*π*a j:O):V)*cI)):=(cOR.comp (H.mul (pCA 2 _ j))).mul H;exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM)
  (by
   have v:Integrable (λ a:J=>(2*π)*(‖a‖^1*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 1).cM (2*π);have c:Continuous (λ a:J=>(((2*π*a j:O):V)*cI)):=(cOR.comp (H.mul (pCA 2 _ j))).mul H;refine v.mono' ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM (B λ a=>by
    simp only[cSmd,nM,qb,Complex.norm_I,qe,e,mul_one,norm_real,rNA,pow_one];rw[aOP two_pos,aOP pi_pos];have d:|a j|<=‖a‖:=by simpa[rNA] using pNL (p:=2) a j
    calc 2*π*|a j| *‖(b:J->V) a‖
      =(2*π)*(|a j| *‖(b:J->V) a‖):=A
     _<=(2*π)*(‖a‖*‖(b:J->V) a‖):=Z (mR d (P _)) X))
  (by
   have c:Continuous (λ a:J=>(((-(4*π^2*(a j)^2):O):V))):=cOR.comp ((H.mul ((pCA 2 _ j).pow 2)).neg);exact ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM)
  (B λ a s _=>by
   simp only[cSmd,nM,qb,qe,e,mul_one,norm_real,rNA,abs_neg];rw[aON X,mAs];have d:(a j)^2<=‖a‖^2:=(by have k:|a j|<=‖a‖:=(by simpa[rNA] using pNL (p:=2) a j);nlinarith[sq_abs (a j),abs_nonneg (a j),P a]);exact Z (mR d (P _)) X)
  q
  (B λ a s _=>by
   have w:∀r:O,⟪a,x+r • single j (1:O)⟫_O=⟪a,x⟫_O+r*a j:=λ r=>(by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp);have m:∀r:O,(fC ⟪a,x+r • single j (1:O)⟫_O:V)=Complex.exp (2*π*cI*((⟪a,x⟫_O+r*a j:O):V)):=λ r=>(by rw[fCa,w r];congr 1;push_cast;ring);have n:HasDerivAt (λ r:O=>2*π*cI*((⟪a,x⟫_O+r*a j:O):V)) (((2*π*a j:O):V)*cI) s:=(by have k:HasDerivAt (λ r:O=>⟪a,x⟫_O+r*a j) (a j) s:=(by simpa using ((hDI s).mul_const (a j)).const_add ⟪a,x⟫_O);have f:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s k).cM (2*π*cI);have g:(2*↑π*cI)*(Complex.ofRealCLM (a j))=(((2*π*a j:O):V)*cI):=(by rw[Complex.ofRealCLM_apply];push_cast;ring);rwa[g] at f);have t:=n.cexp.mul_const ((((2*π*a j:O):V)*cI)*q2 τ a*(b:J->V) a);have y:(λ r:O=>Complex.exp (2*π*cI*((⟪a,x⟫_O+r*a j:O):V))*((((2*π*a j:O):V)*cI)*q2 τ a*(b:J->V) a))=(λ r:O=>fC ⟪a,x+r • single j 1⟫_O • (((2*π*a j:O):V)*cI*q2 τ a*(b:J->V) a)):=(by ext r;simp only[cSmd,m r]);have z:Complex.exp (2*π*cI*((⟪a,x⟫_O+s*a j:O):V))*(((2*π*a j:O):V)*cI)*((((2*π*a j:O):V)*cI)*q2 τ a*(b:J->V) a)=fC ⟪a,x+s • single j 1⟫_O • (((-(4*π^2*(a j)^2):O):V)*q2 τ a*(b:J->V) a):=by
    simp only[cSmd,m s];have h:cI*cI=-1:=Complex.I_mul_I;push_cast
    calc Complex.exp (2*π*cI*(↑⟪a,x⟫_O+↑s*↑(a j)))*
        (2*↑π*↑(a j)*cI)*(2*↑π*↑(a j)*cI*q2 τ a*b a)
      =Complex.exp (2*π*cI*(↑⟪a,x⟫_O+↑s*↑(a j)))*(4*↑π^2*↑(a j)^2*(cI*cI)*q2 τ a*b a):=A
     _=Complex.exp (2*π*cI*(↑⟪a,x⟫_O+↑s*↑(a j)))*(-(4*↑π^2*↑(a j)^2)*q2 τ a*b a):=by rw[h];ring
   rw[← y,← z];exact t)
 have f:=u.2;simp only[zero_smul,add_zero] at f;exact f
lemma wQ (ψ:SW J V) (τ:O) (x:J):ql ψ τ x=cI*∑ j:W,qv ψ j τ x:=by
 let b:SW J V:=𝓕 ψ;have g:∀j:W,Integrable (λ a:J=>fC ⟪a,x⟫_O • (((-(4*π^2*(a j)^2):O):V)*q2 τ a*(b:J->V) a)) vl:=by
  intro j;have f:Integrable (λ a:J=>(4*π^2)*(‖a‖^2*‖(b:J->V) a‖)) vl:=(b.integrable_pow_mul vl 2).cM (4*π^2);have c:Continuous (λ a:J=>(((-(4*π^2*(a j)^2):O):V))):=cOR.comp ((H.mul ((pCA 2 _ j).pow 2)).neg);refine f.mono' ((cfC.comp (cId.inner H)).smul ((c.mul (qd τ)).mul b.cn)).aM (B λ a=>by
   simp only[cSmd,nM,qb,qe,e,mul_one,norm_real,rNA,abs_neg];rw[aON X,mAs];have d:(a j)^2<=‖a‖^2:=(by have h1:|a j|<=‖a‖:=(by simpa[rNA] using pNL (p:=2) a j);nlinarith[sq_abs (a j),abs_nonneg (a j),P a]);exact Z (F d (P _)) X)
 unfold ql qv;rw[← intFS _ λ j _=>g j,← iCM];refine iCA (B λ a=>?_);have k:∑ j:W,(a j)^2=‖a‖^2:=(by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[rNA,sq_abs]);simp only[cSmd,fMS];have h:(∑ j:W,(((-(4*π^2*(a j)^2):O):V)))=(((-(4*π^2*‖a‖^2):O):V)):=(by rw[← Complex.ofReal_sum];congr 1;rw[← k,Finset.sum_neg_distrib,← fMS])
 calc (fC ⟪a,x⟫_O:V)*(((-(4*π^2*‖a‖^2):O):V)*cI*q2 τ a*(b:J->V) a)
   =cI*((fC ⟪a,x⟫_O:V)*(∑ j:W,(((-(4*π^2*(a j)^2):O):V)))*q2 τ a*(b:J->V) a):=by rw[h];ring
  _=∑ j:W,cI*((fC ⟪a,x⟫_O:V)*(((-(4*π^2*(a j)^2):O):V)*q2 τ a*(b:J->V) a)):=by
    rw[fMS,fSm,fSm,fMS]
    refine fSC rfl λ j _=>A
lemma wm (ψ:SW J V) (τ:O):Integrable (λ x:J=>‖q3 ψ τ x‖^2) vl/\∫ x:J,‖q3 ψ τ x‖^2=‖ψ.toLp 2 vl‖^2:=by have a:=qO ψ τ;have f:MemLp (q3 ψ τ) 2 vl:=(lpM _).ae_eq a;refine ⟨f.norm.integrable_sq,?_⟩;have d:∫⁻ x,eR (‖q3 ψ τ x‖^2)=∫⁻ x,eR (‖(ψ.toLp 2 vl:J->V) x‖^2):=(by have b:=zG τ (lpM (ψ.toLp 2 vl));rw[wq τ (lpM _),Lp.toLp_coeFn] at b;rw[← b];refine lCA ?_;filter_upwards [a] with x g;rw[g]);have b:∫⁻ x,eR (‖(ψ.toLp 2 vl:J->V) x‖^2)=eR (‖ψ.toLp 2 vl‖^2):=(by have c:eLpNorm (ψ.toLp 2 vl:J->V) 2 vl=(∫⁻ x,eR (‖(ψ.toLp 2 vl:J->V) x‖^2))^(1/2:O):=(by rw[eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two]);rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),c,← eRnc,← eRM'];norm_num);rw[b,← eFi f.norm.integrable_sq (B λ _=>Q _)] at d;exact (ENNReal.ofReal_eq_ofReal_iff (Y λ _=>Q _) (Q _)).mp d
lemma zn (ψ:SW J V) (j:W):∃M:O,0<=M/\∀τ:O,Integrable (λ x:J=>‖q4 ψ j τ x‖^2) vl/\∫ x:J,‖q4 ψ j τ x‖^2=M:=by
 let c:SW J V:=𝓕 ψ;let f:J->V:=λ a=>(((2*π*a j:O):V)*cI)*(c:J->V) a;have q:Continuous f:=((cOR.comp (H.mul (pCA 2 _ j))).mul H).mul c.cn;have S:Integrable f vl:=by
  have t:Integrable (λ a:J=>(2*π)*(‖a‖^1*‖(c:J->V) a‖)) vl:=(c.integrable_pow_mul vl 1).cM (2*π);refine t.mono' q.aM (oF λ a=>?_);dsimp only[f];simp only[nM,Complex.norm_I,mul_one,norm_real,rNA,pow_one];rw[aOP two_pos,aOP pi_pos];have h:|a j|<=‖a‖:=by simpa[rNA] using pNL (p:=2) a j
  calc 2*π*|a j| *‖(c:J->V) a‖
    =(2*π)*(|a j| *‖(c:J->V) a‖):=A
   _<=(2*π)*(‖a‖*‖(c:J->V) a‖):=Z (F h (P _)) X
 have k:MemLp f 2 vl:=by
  rw[memLp_two_iff_integrable_sq_norm q.aM];obtain ⟨C,w⟩:=c.decay' 0 0;set B:=max C 0;have t:Integrable (λ a:J=>(4*π^2*B)*(‖a‖^2*‖(c:J->V) a‖)) vl:=(c.integrable_pow_mul vl 2).cM (4*π^2*B);refine t.mono' (q.norm.pow 2).aM (oF λ a=>?_);rw[rN (Q _)];dsimp only[f];simp only[nM,Complex.norm_I,mul_one,norm_real,rNA,mPw];rw[aOP two_pos,aOP pi_pos,sq_abs];have y:‖(c:J->V) a‖<=B:=(by have r:=w a;simp only[pow_zero,e,nIF0] at r;exact r.trans (lML _ _));have h:(a j)^2<=‖a‖^2:=(by have n:|a j|<=‖a‖:=(by simpa[rNA] using pNL (p:=2) a j);nlinarith[sq_abs (a j),abs_nonneg (a j),P a]);have v:(a j)^2*‖(c:J->V) a‖^2<=B*(‖a‖^2*‖(c:J->V) a‖):=by
   calc (a j)^2*‖(c:J->V) a‖^2
     =(a j)^2*‖(c:J->V) a‖*‖(c:J->V) a‖:=A
    _<=‖a‖^2*‖(c:J->V) a‖*B:=mMM (F h (P _)) y (P _) X
    _=B*(‖a‖^2*‖(c:J->V) a‖):=A
  calc 2^2*π^2*(a j)^2*‖(c:J->V) a‖^2
    =4*π^2*((a j)^2*‖(c:J->V) a‖^2):=A
   _<=4*π^2*(B*(‖a‖^2*‖(c:J->V) a‖)):=Z v X
   _=4*π^2*B*(‖a‖^2*‖(c:J->V) a‖):=A
 refine ⟨‖k.toLp f‖^2,Q _,λ τ=>?_⟩;let d:J->V:=λ a=>q2 τ a*f a;have g:Integrable d vl:=S.norm.mono' ((qx τ).aM.mul q.aM) (oF λ a=>by dsimp only[d];rw[nM,qe,e]);have b:MemLp d 2 vl:=k.mono ((qx τ).aM.mul q.aM) (oF λ a=>by dsimp only[d];rw[nM,qe,e]);have m:(((FT).symm (b.toLp d):L2R3):J->V)=ᵐ[vl] q4 ψ j τ:=(by refine (qt g b).trans (oF λ x=>?_);rw[fIv];unfold q4;refine iCA (oF λ a=>?_);dsimp only[d,f];congr 1;ring);have u:MemLp (q4 ψ j τ) 2 vl:=(lpM _).ae_eq m;refine ⟨u.norm.integrable_sq,?_⟩;have T:‖(FT).symm (b.toLp d)‖=‖k.toLp f‖:=(by rw[(FT).symm.norm_map];have z:b.toLp d=qa τ (k.toLp f):=(by apply Lp.ext;filter_upwards [b.cL,qn τ (k.toLp f),k.cL] with a n h2 h3;rw[n,h2,h3]);rw[z,(qa τ).norm_map]);have n:∫⁻ x,eR (‖q4 ψ j τ x‖^2)=eR (‖k.toLp f‖^2):=(by rw[← T];have N:∫⁻ x,eR (‖q4 ψ j τ x‖^2)=∫⁻ x,eR (‖(((FT).symm (b.toLp d):L2R3):J->V) x‖^2):=(by refine lCA ?_;filter_upwards [m] with x r;rw[r]);rw[N];have s:eLpNorm (((FT).symm (b.toLp d):L2R3):J->V) 2 vl=(∫⁻ x,eR (‖(((FT).symm (b.toLp d):L2R3):J->V) x‖^2))^(1/2:O):=(by rw[eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two]);rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),s,← eRnc,← eRM'];norm_num);rw[← eFi u.norm.integrable_sq (oF λ _=>Q _)] at n;exact (ENNReal.ofReal_eq_ofReal_iff (Y λ _=>Q _) (Q _)).mp n
lemma wJ {u:J->V} (hu:ContDiff O 2 u) (x:J):Δ u x=∑ j:W,deriv (λ s:O=>deriv (λ r:O=>u ((x+s • single j 1)+r • single j 1)) 0) 0:=by have d:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (W) O)) x;rw[d];refine fSC rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply];set v:J:=single j 1;rw[iteratedFDeriv_two_apply];have h:∀y:J,deriv (λ r:O=>u (y+r • v)) 0=fderiv O u y v:=λ y=>(by have b:HasDerivAt (λ r:O=>y+r • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add y);have a:HasFDerivAt u (fderiv O u y) (y+(0:O) • v):=(by rw[zero_smul,add_zero];exact (hu.differentiable U y).hasFDerivAt);exact (a.comp_hasDerivAt 0 b).deriv);simp_rw[h];have g:ContDiff O 1 (fderiv O u):=hu.fderiv_right (m:=1) U;have b:HasDerivAt (λ s:O=>x+s • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);have c:HasFDerivAt (λ y:J=>fderiv O u y v) ((ContinuousLinearMap.apply O V v).comp (fderiv O (fderiv O u) x)) (x+(0:O) • v):=(by rw[zero_smul,add_zero];exact (ContinuousLinearMap.apply O V v).hasFDerivAt.comp x (g.differentiable (by simp) x).hasFDerivAt);have f:HasDerivAt (λ s:O=>fderiv O u (x+s • v) v) (fderiv O (fderiv O u) x v v) 0:=(by simpa[Function.comp_def] using c.comp_hasDerivAt 0 b);exact f.deriv.symm
lemma qg {F:Type*} [NormedAddCommGroup F] [NormedSpace O F] {f:J->F} (hf:HCS f) (v:J):HCS (λ x=>fderiv O f x v):=
 (hf.fderiv O).comp_left (g:=λ L:J →L[O] F=>L v) rfl
lemma qf {F:Type*} [NormedAddCommGroup F] [NormedSpace O F] {f:J->F} (hf:ContDiff O 2 f) (v:J):ContDiff O 1 (λ x=>fderiv O f x v):=
 (hf.fderiv_right (m:=1) U).clm_apply contDiff_const
lemma vy {g u:J->V} (hg:ContDiff O 2 g) (hg_supp:HCS g) (hu:ContDiff O 2 u) (j:W) (x₀:J):∫ t:O,g (x₀+t • single j (1:O))*fderiv O (λ y=>fderiv O u y (single j (1:O))) (x₀+t • single j (1:O)) (single j (1:O))=∫ t:O,fderiv O (λ y=>fderiv O g y (single j (1:O))) (x₀+t • single j (1:O)) (single j (1:O))*u (x₀+t • single j (1:O)):=by
 set v:J:=single j (1:O);let k:J->V:=λ y=>fderiv O g y v;let d:J->V:=λ y=>fderiv O k y v;let r:J->V:=λ y=>fderiv O u y v;let m:J->V:=λ y=>fderiv O r y v;have z:ContDiff O 1 k:=qf hg v;have M:ContDiff O 1 r:=qf hu v;have S:Continuous k:=z.cn;have hd:Continuous d:=(z.continuous_fderiv (by simp)).clm_apply H;have T:Continuous r:=M.cn;have hb:Continuous m:=(M.continuous_fderiv (by simp)).clm_apply H;have h7:HCS k:=qg hg_supp v;have hc:HCS d:=qg h7 v;let a:O->V:=λ t=>g (x₀+t • v);let p:O->V:=λ t=>k (x₀+t • v);let f:O->V:=λ t=>d (x₀+t • v);let b:O->V:=λ t=>u (x₀+t • v);let w:O->V:=λ t=>r (x₀+t • v);let n:O->V:=λ t=>m (x₀+t • v);have q:∀t:O,HasDerivAt (λ s:O=>x₀+s • v) v t:=λ t=>(by simpa using (hDI t).smul_const v |>.const_add x₀);have hj:∀t,HasDerivAt a (p t) t:=λ t=>(hg.differentiable U _).hasFDerivAt.comp_hasDerivAt t (q t);have hh:∀t,HasDerivAt p (f t) t:=λ t=>(z.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (q t);have hi:∀t,HasDerivAt b (w t) t:=λ t=>(hu.differentiable U _).hasFDerivAt.comp_hasDerivAt t (q t);have hf:∀t,HasDerivAt w (n t) t:=λ t=>(M.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (q t);have h2:∀{h:J->V},HCS h->HCS (λ t:O=>h (x₀+t • v)):=by
  intro h x;obtain ⟨R,hR⟩:=x.isBounded.subset_closedBall (0:J);refine hCS (isCompact_Icc (a:=-(max R 0+‖x₀‖)) (b:=max R 0+‖x₀‖)) ?_;intro t ht;have hm:x₀+t • v∈tsupport h:=subset_tsupport h ht;have hn:‖x₀+t • v‖<=R:=by simpa[mCb,dZR] using hR hm
  have ho:|t|<=‖x₀+t • v‖+‖x₀‖:=by
   have h1:|t|=‖t • v‖:=by rw[nU,rNA,PiLp.norm_single,norm_one,mul_one]
   calc |t|=‖t • v‖:=h1
    _=‖(x₀+t • v)-x₀‖:=by congr 1;abel
    _<=‖x₀+t • v‖+‖x₀‖:=nS (x₀+t • v) x₀
  exact abs_le.mp (by linarith[lML R 0])
 have c:Continuous (λ t:O=>x₀+t • v):=H.add (cId.smul H);have ha:HCS a:=h2 hg_supp;have N:HCS p:=h2 h7;have he:HCS f:=h2 hc;have hl:∫ t:O,a t*n t=- ∫ t:O,p t*w t:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>hj t) (λ t _=>hf t) (((hg.cn.comp c).mul (hb.comp c)).iH ha.mul_right) (((S.comp c).mul (T.comp c)).iH N.mul_right) (((hg.cn.comp c).mul (T.comp c)).iH ha.mul_right);have hk:∫ t:O,p t*w t=- ∫ t:O,f t*b t:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>hh t) (λ t _=>hi t) (((S.comp c).mul (T.comp c)).iH N.mul_right) (((hd.comp c).mul (hu.cn.comp c)).iH he.mul_right) (((S.comp c).mul (hu.cn.comp c)).iH N.mul_right);rw[hl,hk,neg_neg]
lemma v2 {g u:J->V} (hg:ContDiff O 2 g) (hg_supp:HCS g) (hu:ContDiff O 2 u) (j:W):∫ x:J,g x*deriv (λ s:O=>deriv (λ r:O=>u ((x+s • single j 1)+r • single j 1)) 0) 0=∫ x:J,deriv (λ s:O=>deriv (λ r:O=>g ((x+s • single j 1)+r • single j 1)) 0) 0*u x:=by
 set v:J:=single j (1:O);have c:∀(f:J->V),ContDiff O 1 f->∀y:J,deriv (λ r:O=>f (y+r • v)) 0=fderiv O f y v:=λ f hf y=>(by have w:HasDerivAt (λ r:O=>y+r • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add y);have d:HasFDerivAt f (fderiv O f y) (y+(0:O) • v):=(by rw[zero_smul,add_zero];exact (hf.differentiable (by simp) y).hasFDerivAt);exact (d.comp_hasDerivAt 0 w).deriv);have b:∀(f:J->V),ContDiff O 2 f->∀y:J,deriv (λ s:O=>deriv (λ r:O=>f ((y+s • v)+r • v)) 0) 0=fderiv O (λ z=>fderiv O f z v) y v:=λ f hf y=>(by simp_rw[c f (hf.of_le U)];exact c (λ z=>fderiv O f z v) (qf hf v) y);simp_rw[b u hu,b g hg];have S:ContDiff O 1 (λ y=>fderiv O g y v):=qf hg v;have T:ContDiff O 1 (λ y=>fderiv O u y v):=qf hu v;have h3:Continuous (λ y:J=>fderiv O (λ z=>fderiv O g z v) y v):=(S.continuous_fderiv (by simp)).clm_apply H;have h1:Continuous (λ y:J=>fderiv O (λ z=>fderiv O u z v) y v):=(T.continuous_fderiv (by simp)).clm_apply H;have h2:HCS (λ y:J=>fderiv O (λ z=>fderiv O g z v) y v):=qg (qg hg_supp v) v;have h6:Integrable (λ x:J=>g x*fderiv O (λ z=>fderiv O u z v) x v) vl:=(hg.cn.mul h1).iH (hg_supp.mul_right);have h5:Integrable (λ x:J=>fderiv O (λ z=>fderiv O g z v) x v*u x) vl:=(h3.mul hu.cn).iH (h2.mul_right);let a:J ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (W->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:W=>O) j);have m:MeasurePreserving a (vl:Measure J) ((vl:Measure O).prod vl):=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (W)).trans (volume_preserving_piFinSuccAbove (λ _:W=>O) j);have q:∀(F:J->V),Integrable F vl->∫ x:J,F x=∫ y:Fin 2->O,∫ t:O,F (a.symm (t,y)):=λ F hF=>(by rw[← m.symm.integral_comp a.symm.measurableEmbedding F];have h:Integrable (λ p:O × (Fin 2->O)=>F (a.symm p)) (vl.prod vl):=(m.symm.integrable_comp_emb a.symm.measurableEmbedding).mpr hF;rw[integral_prod_symm _ h]);rw[q _ h6,q _ h5];refine iCA (B λ y=>?_);have n:∀t:O,a.symm (t,y)=a.symm (0,y)+t • v:=λ t=>by
  ext i;dsimp only[a,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
  by_cases hij:i=j
  ·subst hij;simp[v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[v,Fin.succAbove_ne]
 have N:∫ t:O,g (a.symm (t,y))*fderiv O (λ z=>fderiv O u z v) (a.symm (t,y)) v=∫ t:O,g (a.symm (0,y)+t • v)*fderiv O (λ z=>fderiv O u z v) (a.symm (0,y)+t • v) v:=iCA (B λ t=>by dsimp only;rw[n t]);have M:∫ t:O,fderiv O (λ z=>fderiv O g z v) (a.symm (t,y)) v*u (a.symm (t,y))=∫ t:O,fderiv O (λ z=>fderiv O g z v) (a.symm (0,y)+t • v) v*u (a.symm (0,y)+t • v):=iCA (B λ t=>by dsimp only;rw[n t]);dsimp only;rw[N,M];exact vy hg hg_supp hu j (a.symm (0,y))
def qq:ContDiffBump (0:J) where
 rIn:=1
 rOut:=2
 rIn_pos:=oP
 rIn_lt_rOut:=U
def q9 (R:O) (x:J):O:=
 qq (R⁻¹ • x)
lemma qr (R:O):ContDiff O 2 (q9 R):=
 (qq.contDiff (n:=2)).comp (contDiff_id.const_smul R⁻¹)
lemma w0 (R:O) (x:J):0<=q9 R x:=qq.nonneg
lemma w3 (R:O) (x:J):q9 R x<=1:=qq.le_one
lemma qP {R:O} (hR:0<R) {x:J} (hx:‖x‖<=R):q9 R x=1:=by apply qq.one_of_mem_closedBall;simp only[qq,mCb,dZR,nU,rNA,abs_inv,aOP hR,inv_mul_le_iff₀ hR,mul_one];exact hx
lemma qy {R:O} (hR:0<R) {x:J} (hx:2*R<=‖x‖):q9 R x=0:=by apply qq.zero_of_le_dist;simp only[qq,dZR,nU,rNA,abs_inv,aOP hR,le_inv_mul_iff₀ hR];linarith
lemma wc {R:O} (hR:0<R):HCS (q9 R):=by
 refine hCS (iCb (0:J) (2*R)) ?_;intro x a;simp only[mCb,dZR]
 by_contra hgt;push Not at hgt
 exact a (qy hR hgt.le)
lemma w8 {R:O} (hR:0<R) (j:W) {x:J} (hor:‖x‖<R\/2*R<‖x‖):deriv (λ s:O=>q9 R (x+s • single j (1:O))) 0=0/\deriv (λ s:O=>deriv (λ r:O=>q9 R ((x+s • single j (1:O))+r • single j (1:O))) 0) 0=0:=by
 set v:J:=single j (1:O);have k:∃c:O,q9 R=ᶠ[𝓝 x] λ _=>c:=by
  rcases hor with d | f
  ·refine ⟨1,Filter.eventually_of_mem ((Metric.isOpen_ball (x:=(0:J)) (ε:=R)).mem_nhds (by simpa[mem_ball,dZR] using d)) λ y a=>?_⟩
   exact qP hR (by rw[mem_ball,dZR] at a;exact a.le)
  ·refine ⟨0,Filter.eventually_of_mem ((Metric.isClosed_closedBall (x:=(0:J)) (ε:=2*R)).isOpen_compl.mem_nhds (by simp[mCb,dZR,not_le.mpr f])) λ y a=>?_⟩
   exact qy hR (by simp[mCb,dZR] at a;linarith)
 obtain ⟨c,h⟩:=k;have g:∀ᶠ y in 𝓝 x,deriv (λ s:O=>q9 R (y+s • v)) 0=0:=(by filter_upwards [h.eventually_nhds] with y a;have n:(λ s:O=>q9 R (y+s • v))=ᶠ[𝓝 (0:O)] λ _=>c:=(by have b:Tendsto (λ s:O=>y+s • v) (𝓝 (0:O)) (𝓝 (y+(0:O) • v)):=(H.add (cId.smul H)).continuousAt;rw[zero_smul,add_zero] at b;exact b.eventually a);rw[n.deriv_eq,deriv_const]);refine ⟨g.self_of_nhds,?_⟩;have m:(λ s:O=>deriv (λ r:O=>q9 R ((x+s • v)+r • v)) 0)=ᶠ[𝓝 (0:O)] λ _=>0:=(by have b:Tendsto (λ s:O=>x+s • v) (𝓝 (0:O)) (𝓝 (x+(0:O) • v)):=(H.add (cId.smul H)).continuousAt;rw[zero_smul,add_zero] at b;exact b.eventually g);rw[m.deriv_eq,deriv_const]
lemma zC:∃M:O,0<M/\∀(R:O),0<R->∀(j:W) (x:J),(‖x‖<R\/2*R<‖x‖->deriv (λ s:O=>q9 R (x+s • single j (1:O))) 0=0/\deriv (λ s:O=>deriv (λ r:O=>q9 R ((x+s • single j (1:O))+r • single j (1:O))) 0) 0=0)/\|deriv (λ s:O=>q9 R (x+s • single j (1:O))) 0|<=M/R/\|deriv (λ s:O=>deriv (λ r:O=>q9 R ((x+s • single j (1:O))+r • single j (1:O))) 0) 0|<=M/R^2:=by
 have a:ContDiff O 2 qq:=qq.contDiff (n:=2);have t:∀j:W,∃M:O,∀y:J,|fderiv O qq y (single j (1:O))|<=M:=(by intro j;have c:Continuous (λ y:J=>fderiv O qq y (single j (1:O))):=(qf a (single j (1:O))).cn;have h:HCS (λ y:J=>fderiv O qq y (single j (1:O))):=qg qq.hasCompactSupport _;obtain ⟨M,d⟩:=h.exists_bound_of_continuous c;exact ⟨M,λ y=>by simpa[rNA] using d y⟩)
 have u:∀j:W,∃M:O,∀y:J,
   |fderiv O (λ z=>fderiv O qq z (single j (1:O))) y (single j (1:O))|<=M:=by
  intro j;set v:J:=single j (1:O);have p:ContDiff O 1 (λ z=>fderiv O qq z v):=qf a v;have c:Continuous (λ y:J=>fderiv O (λ z=>fderiv O qq z v) y v):=(p.continuous_fderiv (by simp)).clm_apply H;have h:HCS (λ y:J=>fderiv O (λ z=>fderiv O qq z v) y v):=qg (qg qq.hasCompactSupport v) v;obtain ⟨M,d⟩:=h.exists_bound_of_continuous c;exact ⟨M,λ y=>by simpa[rNA] using d y⟩
 choose M1 hM1 using t;choose M2 hM2 using u;set M:O:=max 1 (Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:W=>max (M1 j) (M2 j));have h7:0<M:=lt_of_lt_of_le oP (lML _ _);have S:∀j:W,M1 j<=M:=λ j=>(lML _ _).trans ((Finset.le_sup' (λ k:W=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _));have T:∀j:W,M2 j<=M:=λ j=>(lMR _ _).trans ((Finset.le_sup' (λ k:W=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _));refine ⟨M,h7,λ R hR j x=>?_⟩;set v:J:=single j (1:O);have q:∀y:J,deriv (λ s:O=>q9 R (y+s • v)) 0=R⁻¹*fderiv O qq (R⁻¹ • y) v:=λ y=>(by have g:HasDerivAt (λ s:O=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=(by have m:HasDerivAt (λ s:O=>y+s • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add y);exact m.const_smul R⁻¹);have b:HasFDerivAt qq (fderiv O qq (R⁻¹ • y)) (R⁻¹ • (y+(0:O) • v)):=(by rw[zero_smul,add_zero];exact (a.differentiable U _).hasFDerivAt);have f:=b.comp_hasDerivAt 0 g;change deriv (qq ∘ λ s:O=>R⁻¹ • (y+s • v)) 0=_;rw[f.deriv,map_smul,sEM]);have h6:deriv (λ s:O=>deriv (λ r:O=>q9 R ((x+s • v)+r • v)) 0) 0=R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qq z v) (R⁻¹ • x) v:=(by simp_rw[q];have g:HasDerivAt (λ s:O=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=(by have m:HasDerivAt (λ s:O=>x+s • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);exact m.const_smul R⁻¹);have p:ContDiff O 1 (λ z=>fderiv O qq z v):=qf a v;have w:HasFDerivAt (λ z:J=>fderiv O qq z v) (fderiv O (λ z=>fderiv O qq z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:O) • v)):=(by rw[zero_smul,add_zero];exact (p.differentiable (by simp) _).hasFDerivAt);have f:=(w.comp_hasDerivAt 0 g).cM R⁻¹;have N:R⁻¹*(fderiv O (λ z=>fderiv O qq z v) (R⁻¹ • x) (R⁻¹ • v))=R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qq z v) (R⁻¹ • x) v:=(by rw[map_smul,sEM];ring);rw[← N];exact f.deriv);refine ⟨λ hor=>w8 hR j hor,?_,?_⟩
 ·rw[q x,abs_mul,abs_inv,aOP hR,iMD]
  exact dLD ((hM1 j _).trans (S j)) hR.le
 ·rw[h6,abs_mul,abs_mul,abs_inv,aOP hR,← sq,inv_pow,iMD]
  exact dLD ((hM2 j _).trans (T j)) (Q R)
lemma wT {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):MemLp (s.u t) 2 vl:=by obtain ⟨f,a⟩:=s.schwartz t ht;rw[a];exact f.memLp 2 vl
lemma qF {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl:=by
 obtain ⟨f,b⟩:=s.schwartz t ht;rw[b];obtain ⟨C,d⟩:=f.decay' 0 0;set M:=max C 0;have c:∀x,‖(f:J->V) x‖<=M:=λ x=>(by have a:=d x;simp only[pow_zero,e,nIF0] at a;exact a.trans (lML _ _));have g:MemLp (λ x:J=>(M^4:O) • (f:J->V) x) 2 vl:=(f.memLp 2 vl).const_smul (M^4);refine g.mono ?_ (B λ x=>?_)
 ·exact (((cOR.comp f.cn.norm).pow 4).mul f.cn).aM
 ·rw[nM,norm_pow,norm_real,rN (P _),nU,rN X]
  exact F (pLP (P _) (c x) 4) (P _)
open Classical in
def wZ {l:O} (s:Sln l) (t:O):L2R3:=
 if h:MemLp (s.u t) 2 vl then h.toLp (s.u t) else 0
open Classical in
def qG {l:O} (s:Sln l) (t:O):L2R3:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl then h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma vk {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):(wZ s t:J->V)=ᵐ[vl] s.u t:=by have h:=wT s ht;simp only[wZ,dif_pos h];exact h.cL
lemma zN {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):(qG s t:J->V)=ᵐ[vl] λ x=>‖s.u t x‖^4*s.u t x:=by have h:=qF s ht;simp only[qG,dif_pos h];exact h.cL
lemma zZ {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):‖qG s t‖^2=∫ x:J,‖s.u t x‖^10:=by
 have h:=qF s ht;have a:=zN s ht;have b:∀x:J,‖(‖s.u t x‖^4:V)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>(by rw[nM,norm_pow,norm_real,rN (P _)];ring);have d:Integrable (λ x:J=>‖s.u t x‖^10) vl:=h.norm.integrable_sq.congr (B λ x=>by dsimp only;exact b x);have c:eLpNorm (qG s t:J->V) 2 vl=(∫⁻ x:J,eR (‖s.u t x‖^10))^(1/2:O):=(by rw[eCA a,eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two,b]);rw[lpN,← toReal_pow,c,← eRnc,← eRM',
  show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
  ← eFi d (B λ _=>X),
  toR (Y λ _=>X)]
open Classical in
lemma w4 {l:O} (s:Sln l):IgO (qG s) (Icc (-l) l) vl:=by
 have h7:ContinuousOn (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.cO;let k:ℕ->O->J->V:=λ n a x=>((q9 ((n:O)+1) x:O):V)*(‖s.u a x‖^4*s.u a x);have h3:∀n:ℕ,∀a∈Icc (-l) l,MemLp (k n a) 2 vl:=λ n a c=>by
  refine (qF s c).mono ?_ (oF λ x=>?_)
  ·have hi:Continuous (s.u a):=by
    obtain ⟨f,hf⟩:=s.schwartz a c;rw[hf];exact f.cn
   exact ((cOR.comp (qr ((n:O)+1)).cn).mul (((cOR.comp hi.norm).pow 4).mul hi)).aM
  ·dsimp only[k]
   rw[nM,norm_real,rN (w0 _ _)];exact mL1L (P _) (w3 _ _)
 let d:ℕ->O->L2R3:=λ n a=>if h:MemLp (k n a) 2 vl then h.toLp (k n a) else 0;have h9:∀n:ℕ,ContinuousOn (d n) (Icc (-l) l):=by
  intro n;set R:O:=(n:O)+1;have hR:0<R:=X;have hh:IsCompact (Icc (-l) l ×ˢ closedBall (0:J) (2*R)):=isCompact_Icc.prod (iCb _ _);obtain ⟨B,hB⟩:=hh.exists_bound_of_continuousOn (h7.mono (prod_mono_right (subset_univ _)));set w:=max B 0;have S:∀a∈Icc (-l) l,∀x∈closedBall (0:J) (2*R),‖s.u a x‖<=w:=λ a c x hx=>(hB (a,x) ⟨c,hx⟩).trans (lML _ _);have h8:Integrable (λ x:J=>if ‖x‖<=2*R then (1:O) else 0) vl:=(by have hq:(λ x:J=>if ‖x‖<=2*R then (1:O) else 0)=(closedBall (0:J) (2*R)).indicator (λ _=>(1:O)):=(by ext x;simp[indicator,mCb,dZR]);rw[hq];exact (iiIff mCB).mpr (iOC (hs:=mBt)))
  intro b g;rw[ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero];have v:∀a∈Icc (-l) l,‖d n a-d n b‖^2=∫ x:J,‖k n a x-k n b x‖^2:=λ a c=>by
   have q:=h3 n a c;have t:=h3 n b g;have p:((d n a-d n b:L2R3):J->V)=ᵐ[vl] λ x=>k n a x-k n b x:=(by simp only[d,dif_pos q,dif_pos t];filter_upwards [Lp.coeFn_sub (q.toLp (k n a)) (t.toLp (k n b)),q.cL,t.cL] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc]);have hd:=(lpM (d n a-d n b)).ae_eq p;have h2:eLpNorm ((d n a-d n b:L2R3):J->V) 2 vl=(∫⁻ x:J,eR (‖k n a x-k n b x‖^2))^(1/2:O):=(by rw[eCA p,eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two]);rw[lpN,← toReal_pow,h2,← eRnc,← eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi hd.norm.integrable_sq (oF λ _=>Q _),
    toR (Y λ _=>Q _)]
  have h4:Tendsto (λ a=>∫ x:J,‖k n a x-k n b x‖^2) (𝓝[Icc (-l) l] b) (𝓝 0):=by
   have t:(0:O)=∫ _x:J,(0:O):=(by simp);rw[t];refine tendsto_integral_filter_of_dominated_convergence (λ x=>(2*w^5)^2*if ‖x‖<=2*R then (1:O) else 0) (eventually_nhdsWithin_of_forall λ a c=>(((h3 n a c).aM.sub (h3 n b g).aM).norm.pow 2)) (eventually_nhdsWithin_of_forall λ a c=>oF λ x=>by
     rw[rN (Q _)]
     by_cases hx:‖x‖<=2*R
     ·rw[D hx,mul_one]
      have M:x∈closedBall (0:J) (2*R):=(by simpa[mCb,dZR]);have r:‖k n a x-k n b x‖<=2*w^5:=by
       have m:∀y∈Icc (-l) l,‖k n y x‖<=w^5:=λ y hσ=>by
        dsimp only[k];rw[nM,nM,norm_pow,norm_real,norm_real,rN (w0 _ _),rN (P _)]
        calc
         q9 R x*(‖s.u y x‖^4*‖s.u y x‖)
          <=1*(w^4*w):=mMM (w3 _ _) (mMM (pLP (P _) (S y hσ x M) 4) (S y hσ x M) (P _) X) X zero_le_one
         _=w^5:=A
       exact (nS _ _).trans (by linarith[m a c,m b g])
      exact pLP (P _) r 2
     ·rw[E hx,C]
      have z:q9 ((n:O)+1) x=0:=qy hR (le_of_not_ge hx);simp[k,z])
    (h8.cM _)
    (oF λ x=>by
     have hj:ContinuousOn (λ a=>s.u a x) (Icc (-l) l):=h7.comp (continuousOn_id.prodMk continuousOn_const) (λ a c=>⟨c,mem_univ x⟩);have hk:ContinuousOn (λ a=>k n a x) (Icc (-l) l):=
      continuousOn_const.mul (((cOR.comp_continuousOn hj.norm).pow 4).mul hj)
     have q:=((hk b g).tendsto.sub (tendsto_const_nhds (x:=k n b x))).norm.pow 2;simpa using q)
  have T:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at T;refine T.congr' (eventually_nhdsWithin_of_forall λ a c=>?_);dsimp only[Function.comp_apply];rw[← v a c,rSqS (P _)]
 have h5:∀a∈Icc (-l) l,Tendsto (λ n=>d n a) atTop (𝓝 (qG s a)):=by
  intro a c;rw[tendsto_iff_norm_sub_tendsto_zero];have v:∀n:ℕ,‖d n a-qG s a‖^2=∫ x:J,(1-q9 ((n:O)+1) x)^2*‖s.u a x‖^10:=λ n=>by
   have q:=h3 n a c;have h2:=qF s c;have p:((d n a-qG s a:L2R3):J->V)=ᵐ[vl] λ x=>((q9 ((n:O)+1) x-1:O):V)*(‖s.u a x‖^4*s.u a x):=(by simp only[d,dif_pos q,qG,dif_pos h2];filter_upwards [Lp.coeFn_sub (q.toLp (k n a)) (h2.toLp (λ x=>‖s.u a x‖^4*s.u a x)),q.cL,h2.cL] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc];dsimp only[k];push_cast;ring);have hd:=(lpM (d n a-qG s a)).ae_eq p;have m:∀x:J,‖((q9 ((n:O)+1) x-1:O):V)*(‖s.u a x‖^4*s.u a x)‖^2=(1-q9 ((n:O)+1) x)^2*‖s.u a x‖^10:=λ x=>(by rw[nM,nM,norm_pow,norm_real,norm_real,rNA,rN (P _),mPw,sq_abs];ring);have hp:Integrable (λ x:J=>(1-q9 ((n:O)+1) x)^2*‖s.u a x‖^10) vl:=hd.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact m x);have he:eLpNorm ((d n a-qG s a:L2R3):J->V) 2 vl=(∫⁻ x:J,eR ((1-q9 ((n:O)+1) x)^2*‖s.u a x‖^10))^(1/2:O):=(by rw[eCA p,eLpR U U];simp only[eTN];congr 1;refine lC λ x=>?_;rw[← eRN,eRp (P _) U,rpow_two,m]);rw[lpN,← toReal_pow,he,← eRnc,← eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    ← eFi hp (oF λ _=>X),
    toR (Y λ _=>X)]
  have hg:Integrable (λ x:J=>‖s.u a x‖^10) vl:=(by have h:=(qF s c).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (P _)];ring);have h4:Tendsto (λ n:ℕ=>∫ x:J,(1-q9 ((n:O)+1) x)^2*‖s.u a x‖^10) atTop (𝓝 0):=by
   have t:(0:O)=∫ _x:J,(0:O):=(by simp);rw[t];refine tDOM (λ x=>‖s.u a x‖^10) (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz a c;rw[hf];exact (((H.sub (qr _).cn).pow 2).mul (f.cn.norm.pow 10)).aM)
    hg
    (λ n=>oF λ x=>by
     rw[rN X];have ho:(1-q9 ((n:O)+1) x)^2<=1:=(by have t:=w0 ((n:O)+1) x;have q:=w3 ((n:O)+1) x;nlinarith);exact mL1L X ho)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have r:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qP X r];ring)
  have T:=(Real.continuous_sqrt.tendsto 0).comp h4;rw[Real.sqrt_zero] at T;refine T.congr λ n=>?_;dsimp only[Function.comp_apply];rw[← v n,rSqS (P _)]
 have hm:ASM (qG s) (vl.restrict (Icc (-l) l)):=aestronglyMeasurable_of_tendsto_ae atTop (λ n=>(h9 n).aM mIcc) (aRoM mIcc h5);have hg:IgO (λ a=>1+∫ x:J,‖s.u a x‖^10) (Icc (-l) l) vl:=(iOC (hs:=measure_Icc_lt_top.ne)).add s.L10_loc;refine hg.mono' hm (aRoM mIcc λ a c=>?_);have hl:=zZ s c;have r:‖qG s a‖<=1+‖qG s a‖^2:=(by nlinarith[Q (‖qG s a‖-1)]);linarith
lemma qw (ψ:SW J V) (τ:O):Continuous (q3 ψ τ):=by have h:q3 ψ τ=uncurry (q3 ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (qK ψ).comp (Continuous.prodMk_right τ)
lemma wn (ψ:SW J V) (j:W) (τ:O):Continuous (q4 ψ j τ):=by have h:q4 ψ j τ=uncurry (q4 ψ j) ∘ Prod.mk τ:=rfl;rw[h];exact (wy ψ j).comp (Continuous.prodMk_right τ)
lemma z6 (ψ:SW J V) (τ:O):Continuous (ql ψ τ):=by have h:ql ψ τ=uncurry (ql ψ) ∘ Prod.mk τ:=rfl;rw[h];exact (wx ψ).comp (Continuous.prodMk_right τ)
def qz (R:O) (j:W) (x:J):O:=
 deriv (λ a:O=>q9 R (x+a • single j (1:O))) 0
def we (R:O) (j:W) (x:J):O:=
 deriv (λ a:O=>qz R j (x+a • single j (1:O))) 0
lemma zj (R:O) (j:W) (x:J):qz R j x=fderiv O (q9 R) x (single j (1:O)):=by set v:J:=single j (1:O);have c:HasDerivAt (λ a:O=>x+a • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);have b:HasFDerivAt (q9 R) (fderiv O (q9 R) x) (x+(0:O) • v):=(by rw[zero_smul,add_zero];exact ((qr R).differentiable U x).hasFDerivAt);exact (b.comp_hasDerivAt 0 c).deriv
lemma wv (R:O) (j:W):ContDiff O 1 (qz R j):=by have a:qz R j=λ x=>fderiv O (q9 R) x (single j (1:O)):=funext (zj R j);rw[a];exact qf (qr R) _
lemma za (R:O) (j:W):Continuous (qz R j):=
 (wv R j).cn
lemma zi (R:O) (j:W) (x:J):we R j x=fderiv O (qz R j) x (single j (1:O)):=by set v:J:=single j (1:O);have c:HasDerivAt (λ a:O=>x+a • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);have b:HasFDerivAt (qz R j) (fderiv O (qz R j) x) (x+(0:O) • v):=(by rw[zero_smul,add_zero];exact ((wv R j).differentiable (by simp) x).hasFDerivAt);exact (b.comp_hasDerivAt 0 c).deriv
lemma z9 (R:O) (j:W):Continuous (we R j):=by have a:we R j=λ x=>fderiv O (qz R j) x (single j (1:O)):=funext (zi R j);rw[a];exact ((wv R j).continuous_fderiv (by simp)).clm_apply H
lemma qQ {a b R:O} (_hR:0<R) {H:O->J->V} (hH_cont:ContinuousOn (uncurry H) (Icc a b ×ˢ univ)) (hH_supp:∀τ∈Icc a b,∀x:J,2*R<‖x‖->H τ x=0):ContinuousOn (λ τ=>∫ x:J,H τ x) (Icc a b):=by
 have m:IsCompact (Icc a b ×ˢ closedBall (0:J) (2*R)):=isCompact_Icc.prod (iCb _ _);obtain ⟨B,k⟩:=m.exists_bound_of_continuousOn (hH_cont.mono (prod_mono_right (subset_univ _)));set h:=max B 0;have n:Integrable ((closedBall (0:J) (2*R)).indicator (λ _=>h)) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));intro d c;refine tendsto_integral_filter_of_dominated_convergence ((closedBall (0:J) (2*R)).indicator (λ _=>h)) (eventually_nhdsWithin_of_forall λ τ hτ=>by
   have g:Continuous (H τ):=continuousOn_univ.mp (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (λ x _=>⟨hτ,mem_univ x⟩));exact g.aM)
  (eventually_nhdsWithin_of_forall λ τ hτ=>oF λ x=>by
   by_cases hx:x∈closedBall (0:J) (2*R)
   ·rw[iM hx]
    exact (k (τ,x) ⟨hτ,hx⟩).trans (lML _ _)
   ·rw[iNM hx]
    have f:2*R<‖x‖:=(by simpa[mCb,dZR,not_le] using hx);rw[hH_supp τ hτ x f,nZ])
  n
  (oF λ x=>by
   have g:ContinuousOn (λ τ=>H τ x) (Icc a b):=hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (λ τ hτ=>⟨hτ,mem_univ x⟩);exact (g d c).tendsto)
lemma vf (f:SW J V):∫ x:J,‖(f:J->V) x‖^2/(‖x‖^2+1)<=4*∫ x:J,∑ j:W,‖fderiv O (f:J->V) x (single j (1:O))‖^2:=by
 have hq:∀x:J,DifferentiableAt O (f:J->V) x:=λ x=>(f.smooth 1).differentiable U x;have h4:∀x:J,‖x‖^2=∑ j:W,(x j)^2:=λ x=>(by rw[EuclideanSpace.norm_sq_eq];exact fSC rfl λ j _=>by rw[rNA,sq_abs]);have T:∀j:W,Integrable (λ x:J=>‖fderiv O (f:J->V) x (single j (1:O))‖^2) vl:=λ j=>(SchwartzMap.evalCLM O J V (single j (1:O)) (SchwartzMap.fderivCLM O J V f)).memLp 2 vl |>.norm.integrable_sq;have p:Integrable (λ x:J=>‖(f:J->V) x‖^2) vl:=(f.memLp 2 vl).norm.integrable_sq;have he:∀j:W,∫ x:J,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2=- ∫ x:J,(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O):=λ j=>by
  set v:J:=single j (1:O);let a:J->O:=λ x=>x j/(‖x‖^2+1);let w:J->O:=λ x=>(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2;let b:J->O:=λ x=>‖(f:J->V) x‖^2;let u:J->O:=λ x=>2*⟪(f:J->V) x,fderiv O (f:J->V) x v⟫_O;have hu:∀x:J,|a x|<=1:=λ x=>(by dsimp only[a];rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one X];have g:|x j|<=‖x‖:=(by have:=pNL x j;simpa[rNA] using this);nlinarith only[Q (‖x‖-1),g,abs_nonneg (x j)]);have hx:∀x:J,|w x|<=2:=λ x=>by
   dsimp only[w];rw[abs_div,aOP (by positivity:(0:O)<(‖x‖^2+1)^2),dLI X];have g:(x j)^2<=‖x‖^2:=by rw[h4];exact Finset.single_le_sum (λ i _=>Q (x i)) (Finset.mem_univ j)
   have n:‖x‖^2+1-2*(x j)^2<=2*(‖x‖^2+1)^2:=(by nlinarith only[Q ‖x‖,Q (x j)]);have r:-(2*(‖x‖^2+1)^2)<=‖x‖^2+1-2*(x j)^2:=(by nlinarith only[g,Q ‖x‖]);exact abs_le.mpr ⟨r,n⟩
  have hg:Continuous a:=(pCA 2 (λ _:W=>O) j).div ((cN.pow 2).add H) (λ x=>X);have hl:Continuous w:=(((cN.pow 2).add H).sub (H.mul ((pCA 2 (λ _:W=>O) j).pow 2))).div (((cN.pow 2).add H).pow 2) (λ x=>X);have hf:Continuous b:=f.cn.norm.pow 2;have hk:Continuous u:=H.mul (f.cn.inner (SchwartzMap.evalCLM O J V v (SchwartzMap.fderivCLM O J V f)).cn);have hr:Integrable (λ x=>a x*b x) vl:=p.mono' (hg.mul hf).aM (B λ x=>by
    rw[rNA,abs_mul,aON (Q ‖(f:J->V) x‖)];exact mL1L (Q _) (hu x))
  have hc:Integrable (λ x=>w x*b x) vl:=(p.cM 2).mono' (hl.mul hf).aM (B λ x=>by
    rw[rNA,abs_mul,aON (Q ‖(f:J->V) x‖)];exact mR (hx x) (Q _))
  have hb:Integrable (λ x=>a x*u x) vl:=(by refine (p.add (T j)).mono' (hg.mul hk).aM (B λ x=>?_);rw[rNA,abs_mul];have p1:|u x|<=‖(f:J->V) x‖^2+‖fderiv O (f:J->V) x v‖^2:=(by dsimp only[u];rw[abs_mul,aOP (by norm_num:(0:O)<2)];have m:|⟪(f:J->V) x,fderiv O (f:J->V) x v⟫_O|<=‖(f:J->V) x‖*‖fderiv O (f:J->V) x v‖:=abs_real_inner_le_norm _ _;nlinarith only[m,Q (‖(f:J->V) x‖-‖fderiv O (f:J->V) x v‖)]);exact (mL1L (abs_nonneg _) (hu x)).trans p1);let d:J ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (W->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:W=>O) j);have z:MeasurePreserving d (vl:Measure J) ((vl:Measure O).prod vl):=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (W)).trans (volume_preserving_piFinSuccAbove (λ _:W=>O) j);have N:∀(F:J->O),Integrable F vl->∫ x:J,F x=∫ y:Fin 2->O,∫ t:O,F (d.symm (t,y)):=λ F hF=>(by rw[← z.symm.integral_comp d.symm.measurableEmbedding F];exact integral_prod_symm _ ((z.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hF));rw[N _ hc,N _ hb,← integral_neg];refine iCA ?_;have n:=((z.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hr).prod_left_ae;have r:=((z.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hc).prod_left_ae;have h3:=((z.symm.integrable_comp_emb d.symm.measurableEmbedding).mpr hb).prod_left_ae;filter_upwards [n,r,h3] with y p7 p6 p5;have S:∀t:O,d.symm (t,y)=d.symm (0,y)+t • v:=λ t=>by
   ext i;dsimp only[d,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
   by_cases hij:i=j
   ·subst hij;simp[v]
   ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp[v,Fin.succAbove_ne]
  set c:J:=d.symm (0,y);have hz:∀t:O,HasDerivAt (λ s:O=>c+s • v) v t:=λ t=>(by simpa using (hDI t).smul_const v |>.const_add c);have hw:∀t:O,HasDerivAt (λ s=>a (d.symm (s,y))) (w (d.symm (t,y))) t:=λ t=>by
   have hj:∀s:O,(d.symm (s,y)) j=s:=λ s=>(by rw[S s];simp[c,v,d,MeasurableEquiv.piFinSuccAbove_symm_apply]);have M:∀s:O,‖d.symm (s,y)‖^2=s^2+‖c‖^2:=λ s=>by
    rw[S s,norm_add_sq_real,nU,rNA,PiLp.norm_single,norm_one,mul_one,sq_abs,inner_smul_right,EuclideanSpace.inner_single_right,e];have p2:c j=0:=by dsimp only[c,d];simp[MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp[p2,add_comm]
   have q:(λ s:O=>a (d.symm (s,y)))=λ s=>s/(s^2+(‖c‖^2+1)):=(by ext s;dsimp only[a];rw[hj s,M s];ring);rw[q];have pb:HasDerivAt (λ s:O=>s^2+(‖c‖^2+1)) (2*t) t:=(by simpa using ((hasDerivAt_pow 2 t).add_const (‖c‖^2+1)));have hd:=(hDI t).div pb (by positivity:t^2+(‖c‖^2+1)≠0);exact hd.congr_deriv (by dsimp only[w,id];rw[hj t,M t];ring)
  have hv:∀t:O,HasDerivAt (λ s=>b (d.symm (s,y))) (u (d.symm (t,y))) t:=λ t=>(by have q:(λ s:O=>b (d.symm (s,y)))=λ s=>‖(f:J->V) (c+s • v)‖^2:=(by ext s;dsimp only[b];rw[S s]);rw[q];have pa:HasDerivAt (λ s=>(f:J->V) (c+s • v)) (fderiv O (f:J->V) (c+t • v) v) t:=(hq (c+t • v)).hasFDerivAt.comp_hasDerivAt t (hz t);have M:=pa.norm_sq;dsimp only[u];rw[S t];simpa[real_inner_comm] using M);have p4:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>hw t) (λ t _=>hv t) p5 p6 p7;linarith only[p4]
 have hm:∫ x:J,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2=∫ x:J,∑ j:W,-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O):=by
  have hL:∫ x:J,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2=∑ j:W,∫ x:J,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2:=by
   rw[← intFS]
   ·refine iCA (B λ x=>?_)
    dsimp only;rw[← fSm,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← fMS,← h4 x];congr 1;push_cast;ring
   ·intro j _
    refine (p.cM 2).mono' (((((cN.pow 2).add H).sub (H.mul ((pCA 2 (λ _:W=>O) j).pow 2))).div (((cN.pow 2).add H).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne')).mul (f.cn.norm.pow 2)).aM (B λ x=>?_);rw[rNA,abs_mul,aON (Q ‖(f:J->V) x‖)];have g:(x j)^2<=‖x‖^2:=by rw[h4];exact Finset.single_le_sum (λ i _=>Q (x i)) (Finset.mem_univ j)
    have pc:|(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2|<=2:=(by rw[abs_div,aOP (by positivity:(0:O)<(‖x‖^2+1)^2),dLI X];exact abs_le.mpr ⟨by nlinarith only[g,Q ‖x‖],by nlinarith only[Q ‖x‖,Q (x j)]⟩);exact mR pc (Q _)
  rw[hL];simp_rw[he];rw[Finset.sum_neg_distrib,← intFS]
  ·rw[← integral_neg];refine iCA (B λ x=>?_)
   dsimp only;rw[← Finset.sum_neg_distrib];refine fSC rfl λ j _=>A
  ·intro j _
   refine (p.add (T j)).mono' ((((pCA 2 (λ _:W=>O) j).div ((cN.pow 2).add H) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).mul (H.mul (f.cn.inner (SchwartzMap.evalCLM O J V (single j (1:O)) (SchwartzMap.fderivCLM O J V f)).cn))).aM) (B λ x=>?_);rw[rNA,abs_mul,abs_mul,aOP (by norm_num:(0:O)<2)];have g:|x j/(‖x‖^2+1)|<=1:=(by rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one X];have h:=pNL x j;simp only[rNA] at h;nlinarith only[Q (‖x‖-1),h,abs_nonneg (x j)]);have m:=abs_real_inner_le_norm ((f:J->V) x) (fderiv O (f:J->V) x (single j (1:O)));have r:2*|⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O|<=‖(f:J->V) x‖^2+‖fderiv O (f:J->V) x (single j (1:O))‖^2:=(by nlinarith only[m,Q (‖(f:J->V) x‖-‖fderiv O (f:J->V) x (single j (1:O))‖)]);exact (mL1L X g).trans r
 have p9:∀x:J,∑ j:W,-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O)<=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2+2*∑ j:W,‖fderiv O (f:J->V) x (single j (1:O))‖^2:=λ x=>by
  have hy:∀j:W,-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O)<=(1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2+2*‖fderiv O (f:J->V) x (single j (1:O))‖^2:=λ j=>by
   have n:-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O)<=2*(|x j|/(‖x‖^2+1))*‖(f:J->V) x‖*‖fderiv O (f:J->V) x (single j (1:O))‖:=by
    calc
     _<=|-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O)|:=le_abs_self _
     _=2*(|x j|/(‖x‖^2+1))*|⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O|:=by
       rw[abs_mul,abs_neg,abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),abs_mul,aOP (by norm_num:(0:O)<2)]
       ring
     _<=2*(|x j|/(‖x‖^2+1))*(‖(f:J->V) x‖*‖fderiv O (f:J->V) x (single j (1:O))‖):=Z (abs_real_inner_le_norm _ _) X
     _=_:=A
   have p8:((|x j|/(‖x‖^2+1))*‖(f:J->V) x‖)^2=((x j)^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2:=(by rw[mPw,div_pow,sq_abs]);have ht:2*((|x j|/(‖x‖^2+1))*‖(f:J->V) x‖)*‖fderiv O (f:J->V) x (single j (1:O))‖<=(1/2)*((|x j|/(‖x‖^2+1))*‖(f:J->V) x‖)^2+2*‖fderiv O (f:J->V) x (single j (1:O))‖^2:=(by nlinarith only[Q ((|x j|/(‖x‖^2+1))*‖(f:J->V) x‖-2*‖fderiv O (f:J->V) x (single j (1:O))‖)]);rw[p8] at ht;linarith only[n,ht]
  calc
   _<=∑ j:W,((1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2+2*‖fderiv O (f:J->V) x (single j (1:O))‖^2):=fSL λ j _=>hy j
   _=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2+2*∑ j:W,‖fderiv O (f:J->V) x (single j (1:O))‖^2:=(by rw[fSA,← fMS,← fSm,← fMS,← Finset.sum_div,← h4 x])
 have hi:Integrable (λ x:J=>‖(f:J->V) x‖^2/(‖x‖^2+1)) vl:=p.mono' ((f.cn.norm.pow 2).div ((cN.pow 2).add H) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).aM (B λ x=>by
    rw[rN X];exact div_le_self (Q _) (by linarith[Q ‖x‖]))
 have h9:Integrable (λ x:J=>((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2) vl:=(p.cM 3).mono' (((((cN.pow 2).add H).div (((cN.pow 2).add H).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne')).mul (f.cn.norm.pow 2))).aM (B λ x=>by
    rw[rN X];have n:(‖x‖^2+3)/(‖x‖^2+1)^2<=3:=by rw[dLI X];nlinarith only[Q ‖x‖]
    exact mR n (Q _))
 have h5:Integrable (λ x:J=>(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2) vl:=p.mono' (((H.mul ((cN.pow 2).div (((cN.pow 2).add H).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne'))).mul (f.cn.norm.pow 2))).aM (B λ x=>by
    rw[rN X];have n:(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)<=1:=(by have:‖x‖^2/(‖x‖^2+1)^2<=1:=(by rw[div_le_one X];nlinarith only[Q ‖x‖]);linarith only[this]);exact mL1L (Q _) n)
 have h7:Integrable (λ x:J=>∑ j:W,‖fderiv O (f:J->V) x (single j (1:O))‖^2) vl:=iFS _ λ j _=>T j;have hh:Integrable (λ x:J=>∑ j:W,-(x j/(‖x‖^2+1))*(2*⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O)) vl:=(by refine iFS _ λ j _=>?_;refine (p.add (T j)).mono' ((((pCA 2 (λ _:W=>O) j).div ((cN.pow 2).add H) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).neg.mul (H.mul (f.cn.inner (SchwartzMap.evalCLM O J V (single j (1:O)) (SchwartzMap.fderivCLM O J V f)).cn))).aM) (B λ x=>?_);rw[rNA,abs_mul,abs_neg,abs_mul,aOP (by norm_num:(0:O)<2)];have g:|x j/(‖x‖^2+1)|<=1:=(by rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one X];have h:=pNL x j;simp only[rNA] at h;nlinarith only[Q (‖x‖-1),h,abs_nonneg (x j)]);have m:=abs_real_inner_le_norm ((f:J->V) x) (fderiv O (f:J->V) x (single j (1:O)));have r:2*|⟪(f:J->V) x,fderiv O (f:J->V) x (single j (1:O))⟫_O|<=‖(f:J->V) x‖^2+‖fderiv O (f:J->V) x (single j (1:O))‖^2:=(by nlinarith only[m,Q (‖(f:J->V) x‖-‖fderiv O (f:J->V) x (single j (1:O))‖)]);exact (mL1L X g).trans r);have hp:∫ x:J,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2<=(∫ x:J,(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2)+2*∫ x:J,∑ j:W,‖fderiv O (f:J->V) x (single j (1:O))‖^2:=(by rw[hm,← iCM,← iAd h5 (h7.cM 2)];exact iMo hh (h5.add (h7.cM 2)) p9);have hs:∫ x:J,(1/2:O)*(‖(f:J->V) x‖^2/(‖x‖^2+1))<=∫ x:J,(((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2 - (1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2):=by
  refine iMo (hi.cM _) (h9.sub h5) λ x=>?_;have p3:0<(‖x‖^2+1)^2:=X;have N:((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2 - (1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2=((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2:=A;rw[N];have p0:(1/2:O)*(1/(‖x‖^2+1))<=(‖x‖^2/2+3)/(‖x‖^2+1)^2:=by rw[← mul_div_mul_comm,e,div_le_div_iff₀ X p3];nlinarith only[Q ‖x‖]
  calc
   (1/2:O)*(‖(f:J->V) x‖^2/(‖x‖^2+1))
    =((1/2:O)*(1/(‖x‖^2+1)))*‖(f:J->V) x‖^2:=A
   _<=((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:J->V) x‖^2:=mR p0 (Q _)
 rw[iCM,integral_sub h9 h5] at hs;linarith only[hs,hp]
lemma zS {l:O} (s:Sln l):∃MH:O,0<=MH/\∀τ∈Icc (-l) l,∫ x:J,‖s.u τ x‖^2/(‖x‖^2+1)<=MH:=by
 obtain ⟨v,n⟩:=s.C0H1;obtain ⟨y,d⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.cn.norm.cO (s:=Icc (-l) l));set a:O:=max y 0;refine ⟨12*a^2,by positivity,λ τ hτ=>?_⟩;obtain ⟨f,g⟩:=s.schwartz τ hτ;rw[g];refine (vf f).trans ?_;have q:∫ x:J,‖(v τ:J->(J →L[O] V)) x‖^2=‖v τ‖^2:=by
  have t:eLpNorm (v τ:J->(J →L[O] V)) 2 vl=(∫⁻ x:J,eR (‖(v τ:J->(J →L[O] V)) x‖^2))^(1/2:O):=(by rw[eLpR U U];simp only[eTN];congr 1;refine lC λ x=>(by rw[← eRN,eRp (P _) U,rpow_two]));rw[lpN,← toReal_pow,t,← eRnc,← eRM',
   show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
   ← eFi (lpM (v τ)).norm.integrable_sq (B λ _=>Q _),
   toR (Y λ _=>Q _)]
 have r:∀j:W,∫ x:J,‖fderiv O (f:J->V) x (single j (1:O))‖^2<=a^2:=λ j=>by
  have k:∫ x:J,‖fderiv O (f:J->V) x (single j (1:O))‖^2<=∫ x:J,‖(v τ:J->(J →L[O] V)) x‖^2:=by
   refine iMd ((SchwartzMap.evalCLM O J V (single j (1:O)) (SchwartzMap.fderivCLM O J V f)).memLp 2 vl |>.norm.integrable_sq) (lpM (v τ)).norm.integrable_sq ?_;filter_upwards [n τ hτ] with x m;rw[← g,m];have c:‖((v τ:J->(J →L[O] V)) x) (single j (1:O))‖<=‖(v τ:J->(J →L[O] V)) x‖:=by
    calc _<=‖(v τ:J->(J →L[O] V)) x‖*‖single j (1:O)‖:=ContinuousLinearMap.le_opNorm _ _
      _=_:=by rw[PiLp.norm_single,norm_one,mul_one]
   exact pLP (P _) c 2
  rw[q] at k;have b:‖v τ‖<=a:=(by have h:=d τ hτ;rw[rN (P _)] at h;exact h.trans (lML _ _));exact k.trans (pLP (P _) b 2)
 have w:∀j:W,Integrable (λ x:J=>‖fderiv O (f:J->V) x (single j (1:O))‖^2) vl:=λ j=>(SchwartzMap.evalCLM O J V (single j (1:O)) (SchwartzMap.fderivCLM O J V f)).memLp 2 vl |>.norm.integrable_sq;rw[intFS _ λ j _=>w j];have p:∑ j:W,∫ x:J,‖fderiv O (f:J->V) x (single j (1:O))‖^2<=3*a^2:=by
  calc _<=∑ _j:W,a^2:=fSL λ j _=>r j
    _=3*a^2:=by simp
 linarith only[p]
lemma zb {R:O} (hR:1<=R) {g u:J->V} (hg_m:ASM g vl) (hu_m:ASM u vl) (hu_int:Integrable (λ x:J=>‖u x‖^2/(‖x‖^2+1)) vl):∫⁻ x in {x:J | R<=‖x‖/\‖x‖<=2*R},eR (‖g x‖*‖u x‖)<=(∫⁻ x in {x:J | R<=‖x‖},eR (‖g x‖^2))^(1/2:O)*eR (√(5*∫ x:J,‖u x‖^2/(‖x‖^2+1)))*eR R:=by
  let A:Set J:={x:J | R<=‖x‖/\‖x‖<=2*R};have c:MsS A:=(mLe mC cN.mB).inter (mLe cN.mB mC);have b:∫⁻ x in A,eR (‖g x‖*‖u x‖)<=(∫⁻ x in A,eR (‖g x‖^2))^(1/2:O)*(∫⁻ x in A,eR (‖u x‖^2))^(1/2:O):=by
    have f:Real.HolderConjugate 2 2:=(by constructor <;> norm_num);have m:=lintegral_mul_le_Lp_mul_Lq (vl.restrict A) f (hg_m.norm.aE.ennreal_ofReal.mono_measure Measure.restrict_le_self) (hu_m.norm.aE.ennreal_ofReal.mono_measure Measure.restrict_le_self);refine (lM λ x=>by rw[eRm (P _)];rfl).trans (m.trans ?_)
    refine mM' ?_ ?_
    · refine eL (lM λ x=>?_) U
      rw[eRp (P _) U,rpow_two]
    · refine eL (lM λ x=>?_) U
      rw[eRp (P _) U,rpow_two]
  have k:∫⁻ x in A,eR (‖u x‖^2)<=eR (5*R^2*∫ x:J,‖u x‖^2/(‖x‖^2+1)):=by
    rw[eRm X,eFi hu_int (B λ _=>X),← lCM _ _ eNt];refine (sLM c λ x hx=>?_).trans (setLIntegral_le_lintegral A _);rw[← eRm X];refine eRl ?_;have a:‖x‖^2+1<=5*R^2:=by nlinarith only[hx.2,hR,P x]
    have d:0<‖x‖^2+1:=X;rw[mul_div_assoc',lDI d];nlinarith only[a,Q ‖u x‖]
  have n:(∫⁻ x in A,eR (‖u x‖^2))^(1/2:O)<=eR (√(5*∫ x:J,‖u x‖^2/(‖x‖^2+1)))*eR R:=(by refine (eL k (by norm_num:(0:O)<=1/2)).trans_eq ?_;have h5:0<=∫ x:J,‖u x‖^2/(‖x‖^2+1):=Y λ _=>X;rw[eRp X U,← Real.sqrt_eq_rpow,← eRm (rSqN _)];congr 1;rw[show 5*R^2*∫ x:J,‖u x‖^2/(‖x‖^2+1)=(5*∫ x:J,‖u x‖^2/(‖x‖^2+1))*R^2 by ring,rSqM X,rSqS (by linarith only[hR])])
  have h:(∫⁻ x in A,eR (‖g x‖^2))^(1/2:O)<=(∫⁻ x in {x:J | R<=‖x‖},eR (‖g x‖^2))^(1/2:O):=eL (lintegral_mono_set λ _ hx=>hx.1) U
  calc ∫⁻ x in A,eR (‖g x‖*‖u x‖)
      <=_:=b
    _<=(∫⁻ x in {x:J | R<=‖x‖},eR (‖g x‖^2))^(1/2:O)*(eR (√(5*∫ x:J,‖u x‖^2/(‖x‖^2+1)))*eR R):=mM' h n
    _=_:=Rg
def wl {l:O} (s:Sln l) (ψ:SW J V) (t R σ:O):V:=
 ∫ x:J,(q9 R x:V)*sR (q3 ψ (σ-t) x)*s.u σ x
def wo {l:O} (s:Sln l) (ψ:SW J V) (t R σ:O):V:=
 ∑ j:W,∫ x:J,((we R j x:V)*sR (q3 ψ (σ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (σ-t) x))*s.u σ x
def wP {l:O} (s:Sln l) (ψ:SW J V) (t R σ:O):V:=
 ∫ x:J,(q9 R x:V)*sR (q3 ψ (σ-t) x)*(‖s.u σ x‖^4*s.u σ x)
lemma zJ {l:O} (s:Sln l) (ψ:SW J V) (t:O) {R:O} (hR:0<R):ContinuousOn (wl s ψ t R) (Icc (-l) l):=by
 have b:Continuous (λ p:O × J=>q3 ψ (p.1-t) p.2):=(qK ψ).comp ((cFst.sub cC).prodMk cSnd);refine qQ hR (H:=λ a x=>(q9 R x:V)*sR (q3 ψ (a-t) x)*s.u a x) ?_ ?_
 ·exact (((cOR.comp ((qr R).cn.comp cSnd)).mul (cCC.comp b)).cO).mul s.smooth.cO
 ·intro a _ x c;rw[qy hR c.le,cO0,zero_mul,zero_mul]
lemma wU {l:O} (s:Sln l) (ψ:SW J V) (t:O) {R:O} (hR:0<R):ContinuousOn (wP s ψ t R) (Icc (-l) l):=by
 have b:Continuous (λ p:O × J=>q3 ψ (p.1-t) p.2):=(qK ψ).comp ((cFst.sub cC).prodMk cSnd);have c:=s.smooth.cO;refine qQ hR (H:=λ a x=>(q9 R x:V)*sR (q3 ψ (a-t) x)*(‖s.u a x‖^4*s.u a x)) ?_ ?_
 ·exact (((cOR.comp ((qr R).cn.comp cSnd)).mul (cCC.comp b)).cO).mul (((cOR.comp_continuousOn c.norm).pow 4).mul c)
 ·intro a _ x d;rw[qy hR d.le,cO0,zero_mul,zero_mul]
lemma wN {l:O} (s:Sln l) (ψ:SW J V) (t:O) {R:O} (hR:0<R):ContinuousOn (wo s ψ t R) (Icc (-l) l):=by
 have b:Continuous (λ p:O × J=>q3 ψ (p.1-t) p.2):=(qK ψ).comp ((cFst.sub cC).prodMk cSnd);refine continuousOn_finsetSum _ λ j _=>?_;have c:Continuous (λ p:O × J=>q4 ψ j (p.1-t) p.2):=(wy ψ j).comp ((cFst.sub cC).prodMk cSnd);refine qQ hR (H:=λ a x=>((we R j x:V)*sR (q3 ψ (a-t) x)+2*(qz R j x:V)*sR (q4 ψ j (a-t) x))*s.u a x) ?_ ?_
 ·exact ((((cOR.comp ((z9 R j).comp cSnd)).mul (cCC.comp b)).add ((cC.mul (cOR.comp ((za R j).comp cSnd))).mul (cCC.comp c))).cO).mul s.smooth.cO
 ·intro a _ x f
  have d:=w8 hR j (Or.inr f);change qz R j x=0/\we R j x=0 at d;rw[d.1,d.2];simp
lemma zm {l:O} (s:Sln l) (ψ:SW J V) (t:O) {R:O} (hR:0<R) {τ:O} (hτ:τ∈Ioo (-l) l):HasDerivAt (wl s ψ t R) (∫ x:J,(q9 R x:V)*(sR (ql ψ (τ-t) x)*s.u τ x+sR (q3 ψ (τ-t) x)*deriv (s.u · x) τ)) τ:=by
 have b:τ∈Icc (-l) l:=Ioo_subset_Icc_self hτ;set h:O:=min (τ - (-l)) (l-τ)/2;have c:0<h:=by
  dsimp only[h];have k:0<τ - (-l):=by linarith[hτ.1]
  have h2:0<l-τ:=(by linarith[hτ.2]);linarith[lt_min k h2]
 have h6:Icc (τ-h) (τ+h) ⊆ Ioo (-l) l:=λ a hσ=>(by have k:h<=(τ - (-l))/2:=dLD (min_le_left _ _) U;have h2:h<=(l-τ)/2:=dLD (min_le_right _ _) U;exact ⟨by linarith[hσ.1,hτ.1],by linarith[hσ.2,hτ.2]⟩);have h0:Metric.ball τ h ⊆ Icc (τ-h) (τ+h):=λ a hσ=>(by rw[mem_ball,Real.dist_eq,abs_lt] at hσ;exact ⟨by linarith,by linarith⟩);have T:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set J)):=isOpen_Ioo.prod isOpen_univ;have h7:ContDiffOn O 2 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=(s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (prod_mono_left Ioo_subset_Icc_self);have ha:ContinuousOn (λ p:O × J=>fderiv O (uncurry s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=(by have hi:ContDiffOn O 1 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=h7.of_le U;have k:ContinuousOn (fderiv O (uncurry s.u)) (Ioo (-l) l ×ˢ univ):=(hi.continuousOn_fderivWithin T.uniqueDiffOn (by simp)).congr λ p hp=>(fderivWithin_of_isOpen T hp).symm;exact k.clm_apply continuousOn_const);have h8:∀a∈Ioo (-l) l,∀x:J,HasDerivAt (λ r:O=>s.u r x) (fderiv O (uncurry s.u) (a,x) (1,0)) a:=λ a hσ x=>(by have hg:DifferentiableAt O (uncurry s.u) (a,x):=(h7.differentiableOn U).differentiableAt (T.mem_nhds ⟨hσ,mem_univ x⟩);exact hg.hasFDerivAt.comp_hasDerivAt a ((hDI a).prodMk (hasDerivAt_const a x)));let K:Set (O × J):=Icc (τ-h) (τ+h) ×ˢ closedBall (0:J) (2*R);have S:IsCompact K:=isCompact_Icc.prod (iCb _ _);have hd:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono h6 (subset_univ _);obtain ⟨Bu,hl⟩:=S.exists_bound_of_continuousOn (h7.cO.mono hd);obtain ⟨hn,M⟩:=S.exists_bound_of_continuousOn (ha.mono hd);have g:Continuous (λ p:O × J=>q3 ψ (p.1-t) p.2):=(qK ψ).comp ((cFst.sub H).prodMk cSnd);have d:Continuous (λ p:O × J=>ql ψ (p.1-t) p.2):=(wx ψ).comp ((cFst.sub H).prodMk cSnd);obtain ⟨hm,z⟩:=S.exists_bound_of_continuousOn g.cO;obtain ⟨N,w⟩:=S.exists_bound_of_continuousOn d.cO;set M0:O:=max N 0*max Bu 0+max hm 0*max hn 0;have hc:Integrable ((closedBall (0:J) (2*R)).indicator (λ _=>M0)) vl:=(iiIff mCB).mpr (iOC (hs:=mBt));have hb:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=τ) (s:=Metric.ball τ h) (ball_mem_nhds τ c) (F:=λ a x=>(q9 R x:V)*sR (q3 ψ (a-t) x)*s.u a x) (F':=λ a x=>(q9 R x:V)*(sR (ql ψ (a-t) x)*s.u a x+sR (q3 ψ (a-t) x)*fderiv O (uncurry s.u) (a,x) (1,0))) (bound:=(closedBall (0:J) (2*R)).indicator (λ _=>M0)) (Filter.eventually_of_mem (ball_mem_nhds τ c) λ a hσ=>by
   have q:a∈Icc (-l) l:=Ioo_subset_Icc_self (h6 (h0 hσ));obtain ⟨f,y⟩:=s.schwartz a q;rw[y];have k:Continuous (q3 ψ (a-t)):=qw ψ (a-t);exact (((cOR.comp (qr R).cn).mul (cCC.comp k)).mul f.cn).aM)
  (by
   obtain ⟨f,y⟩:=s.schwartz τ b;rw[y];have k:Continuous (q3 ψ (τ-t)):=qw ψ (τ-t);exact (((cOR.comp (qr R).cn).mul (cCC.comp k)).mul f.cn).iH ((((wc hR).comp_left cO0).mul_right).mul_right))
  (by
   have k:Continuous (q3 ψ (τ-t)):=qw ψ (τ-t);have h2:Continuous (ql ψ (τ-t)):=z6 ψ (τ-t);have h3:Continuous (λ x=>s.u τ x):=(by obtain ⟨f,y⟩:=s.schwartz τ b;rw[y];exact f.cn);have h4:Continuous (λ x=>fderiv O (uncurry s.u) (τ,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x=>(ha.continuousAt (T.mem_nhds ⟨hτ,mem_univ x⟩)).comp (H.prodMk cId).continuousAt
   exact ((cOR.comp (qr R).cn).mul (((cCC.comp h2).mul h3).add ((cCC.comp k).mul h4))).aM)
  (B λ x a hσ=>by
   by_cases hx:x∈closedBall (0:J) (2*R)
   ·rw[iM hx]
    have v:(a,x)∈K:=⟨h0 hσ,hx⟩;rw[nM,norm_real,rN (w0 R x)];refine (mL1L (P _) (w3 R x)).trans ((nA _ _).trans ?_);rw[nM,nM,nCj,nCj];exact aLL (mMM ((w (a,x) v).trans (lML _ _)) ((hl (a,x) v).trans (lML _ _)) (P _) (lMR _ _)) (mMM ((z (a,x) v).trans (lML _ _)) ((M (a,x) v).trans (lML _ _)) (P _) (lMR _ _))
   ·rw[iNM hx]
    have hj:2*R<=‖x‖:=(by have:¬ ‖x‖<=2*R:=(by simpa[mCb,dZR] using hx);linarith);rw[qy hR hj,cO0,zero_mul,nZ])
  hc
  (B λ x a hσ=>by
   have n:a∈Ioo (-l) l:=h6 (h0 hσ);have m:HasDerivAt (λ r:O=>sR (q3 ψ (r-t) x)) (sR (ql ψ (a-t) x)) a:=(by have hh:HasDerivAt (λ r:O=>r-t) 1 a:=(hDI a).sub_const t;have k:HasDerivAt (λ r:O=>q3 ψ (r-t) x) (ql ψ (a-t) x) a:=(by simpa[Function.comp_def] using (zd ψ (a-t) x).scomp a hh);simpa[Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt a k);have he:=(m.mul (h8 a n x)).cM (q9 R x:V);exact he.congr_of_eventuallyEq (B λ r=>by simp[Pi.mul_apply,mAs]))
 have hk:(∫ x:J,(q9 R x:V)*(sR (ql ψ (τ-t) x)*s.u τ x+sR (q3 ψ (τ-t) x)*fderiv O (uncurry s.u) (τ,x) (1,0)))=∫ x:J,(q9 R x:V)*(sR (ql ψ (τ-t) x)*s.u τ x+sR (q3 ψ (τ-t) x)*deriv (s.u · x) τ):=iCA (B λ x=>by dsimp only;rw[(h8 τ hτ x).deriv])
 rw[← hk];exact hb.2
lemma v4 {l:O} (s:Sln l) (ψ:SW J V) (t:O) {R:O} (hR:0<R) {τ:O} (hτ:τ∈Icc (-l) l):(∫ x:J,(q9 R x:V)*(sR (ql ψ (τ-t) x)*s.u τ x+sR (q3 ψ (τ-t) x)*deriv (s.u · x) τ))=cI*wo s ψ t R τ-cI*wP s ψ t R τ:=by
 obtain ⟨f,hf⟩:=s.schwartz τ hτ;have h3:ContDiff O 2 (s.u τ):=by rw[hf];exact f.smooth 2
 have h0:Continuous (s.u τ):=h3.cn;let g:J->V:=λ x=>(q9 R x:V)*sR (q3 ψ (τ-t) x);have T:ContDiff O 2 g:=(Complex.ofRealCLM.contDiff.comp (qr R)).mul (Complex.conjCLE.contDiff.comp (zB ψ (τ-t)));have h2:HCS g:=((wc hR).comp_left cO0).mul_right;have hm:∀x:J,deriv (s.u · x) τ=cI*Δ (s.u τ) x-cI*(‖s.u τ x‖^4*s.u τ x):=λ x=>by
  have hj:=congrArg (λ z:V=>-cI*z) (s.solution τ hτ x);simp only[mul_add,← mAs,neg_mul,Complex.I_mul_I,neg_neg,e] at hj
  linear_combination hj
 have q:∀x:J,sR (ql ψ (τ-t) x)=-cI*∑ j:W,sR (qv ψ j (τ-t) x):=λ x=>(by rw[wQ,map_mul,Complex.conj_I,map_sum]);have h8:∀x:J,(q9 R x:V)*(sR (ql ψ (τ-t) x)*s.u τ x+sR (q3 ψ (τ-t) x)*deriv (s.u · x) τ)=cI*(∑ j:W,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0 - (q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x))-cI*((q9 R x:V)*sR (q3 ψ (τ-t) x)*(‖s.u τ x‖^4*s.u τ x)):=λ x=>by
  rw[hm x,q x,wJ h3 x];have hh:(q9 R x:V)*(-cI*∑ j:W,sR (qv ψ j (τ-t) x))*s.u τ x+(q9 R x:V)*sR (q3 ψ (τ-t) x)*(cI*∑ j:W,deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0)=cI*∑ j:W,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0 - (q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x):=(by simp only[g,fMS,fSm,Finset.sum_sub_distrib,mul_sub];rw[← fSA,← Finset.sum_sub_distrib];refine fSC rfl λ j _=>A)
  linear_combination hh
 have hn:∀j:W,Continuous (λ x=>qv ψ j (τ-t) x):=λ j=>by
  let w:SW J V:=𝓕 ψ;have ho:Integrable (λ d:J=>(4*π^2)*(‖d‖^2*‖(w:J->V) d‖)) vl:=(w.integrable_pow_mul vl 2).cM (4*π^2);refine continuous_of_dominated (bound:=λ d=>(4*π^2)*(‖d‖^2*‖(w:J->V) d‖)) ?_ ?_ ho ?_
  ·intro x
   have N:Continuous (λ d:J=>(((-(4*π^2*(d j)^2):O):V))):=cOR.comp ((H.mul ((pCA 2 _ j).pow 2)).neg);exact ((cfC.comp (cId.inner H)).smul ((N.mul (qd (τ-t))).mul w.cn)).aM
  ·intro x
   exact B λ d=>(by simp only[cSmd,nM,qb,qe,e,mul_one,norm_real,rNA,abs_neg];rw[aON X,mAs];have hc:(d j)^2<=‖d‖^2:=(by have h1:|d j|<=‖d‖:=(by simpa[rNA] using pNL (p:=2) d j);nlinarith[sq_abs (d j),abs_nonneg (d j),P d]);exact Z (F hc (P _)) X)
  ·exact B λ d=>(cfC.comp (H.inner cId)).smul H
 have hg:∀(f0:J->V),ContDiff O 2 f0->∀(j:W) (x:J),deriv (λ a:O=>deriv (λ b:O=>f0 ((x+a • single j (1:O))+b • single j (1:O))) 0) 0=fderiv O (λ y=>fderiv O f0 y (single j (1:O))) x (single j (1:O)):=λ f0 hf0 j x=>(by set v:J:=single j (1:O);have hq:∀y:J,deriv (λ b:O=>f0 (y+b • v)) 0=fderiv O f0 y v:=λ y=>(by have M:HasDerivAt (λ b:O=>y+b • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add y);have h:HasFDerivAt f0 (fderiv O f0 y) (y+(0:O) • v):=(by rw[zero_smul,add_zero];exact (hf0.differentiable U y).hasFDerivAt);exact (h.comp_hasDerivAt 0 M).deriv);simp_rw[hq];have M:HasDerivAt (λ a:O=>x+a • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);have hp:=qf hf0 v;have h:HasFDerivAt (λ y=>fderiv O f0 y v) (fderiv O (λ y=>fderiv O f0 y v) x) (x+(0:O) • v):=(by rw[zero_smul,add_zero];exact (hp.differentiable (by simp) x).hasFDerivAt);exact (h.comp_hasDerivAt 0 M).deriv);have h9:∀j:W,Integrable (λ x:J=>g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0) vl:=λ j=>(by simp_rw[hg (s.u τ) h3 j];exact (T.cn.mul (((qf h3 _).continuous_fderiv (by simp)).clm_apply H)).iH h2.mul_right);have h6:∀j:W,Integrable (λ x:J=>(q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x) vl:=λ j=>(((cOR.comp (qr R).cn).mul (cCC.comp (hn j))).mul h0).iH ((((wc hR).comp_left cO0).mul_right).mul_right);have hi:Integrable (λ x:J=>(q9 R x:V)*sR (q3 ψ (τ-t) x)*(‖s.u τ x‖^4*s.u τ x)) vl:=(T.cn.mul (((cOR.comp h0.norm).pow 4).mul h0)).iH h2.mul_right;have hb:Integrable (λ x:J=>∑ j:W,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0 - (q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x)) vl:=iFS _ λ j _=>(h9 j).sub (h6 j);rw[iCA (B h8),integral_sub (hb.cM cI) (hi.cM cI),iCM,iCM];have ha:∫ x:J,∑ j:W,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0 - (q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x)=∑ j:W,∫ x:J,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u τ ((x+a • single j (1:O))+b • single j (1:O))) 0) 0 - (q9 R x:V)*sR (qv ψ j (τ-t) x)*s.u τ x):=intFS Finset.univ λ j _=>(h9 j).sub (h6 j);rw[ha];congr 2;refine fSC rfl λ j _=>?_;rw[integral_sub (h9 j) (h6 j),v2 T h2 h3 j];set v:J:=single j (1:O);have k:∀y:J,HasDerivAt (λ b:O=>(q9 R (y+b • v):V)) ((qz R j y:O):V) 0:=λ y=>(by have M:HasDerivAt (λ b:O=>y+b • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add y);have h:HasFDerivAt (q9 R) (fderiv O (q9 R) y) (y+(0:O) • v):=(by rw[zero_smul,add_zero];exact ((qr R).differentiable U y).hasFDerivAt);have S:=h.comp_hasDerivAt 0 M;have r:fderiv O (q9 R) y v=qz R j y:=(zj R j y).symm;rw[r] at S;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 S);have hl:∀y:J,deriv (λ b:O=>g (y+b • v)) 0=(qz R j y:V)*sR (q3 ψ (τ-t) y)+(q9 R y:V)*sR (q4 ψ j (τ-t) y):=λ y=>(by have c:HasDerivAt (λ b:O=>sR (q3 ψ (τ-t) (y+b • v))) (sR (q4 ψ j (τ-t) y)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ-t) y);have r:=((k y).mul c).deriv;change deriv (λ b:O=>g (y+b • v)) 0=_ at r;simpa only[zero_smul,add_zero] using r);have hk:∀x:J,deriv (λ a:O=>deriv (λ b:O=>g ((x+a • v)+b • v)) 0) 0=(we R j x:V)*sR (q3 ψ (τ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (τ-t) x)+(q9 R x:V)*sR (qv ψ j (τ-t) x):=λ x=>(by simp_rw[hl];have m:HasDerivAt (λ a:O=>(qz R j (x+a • v):V)) (we R j x:V) 0:=(by have M:HasDerivAt (λ a:O=>x+a • v) v 0:=(by simpa using (hDI (0:O)).smul_const v |>.const_add x);have h:HasFDerivAt (qz R j) (fderiv O (qz R j) x) (x+(0:O) • v):=(by rw[zero_smul,add_zero];exact ((wv R j).differentiable (by simp) x).hasFDerivAt);have S:=h.comp_hasDerivAt 0 M;have r:fderiv O (qz R j) x v=we R j x:=(zi R j x).symm;rw[r] at S;exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 S);have c:HasDerivAt (λ a:O=>sR (q3 ψ (τ-t) (x+a • v))) (sR (q4 ψ j (τ-t) x)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wk ψ j (τ-t) x);have n:HasDerivAt (λ a:O=>sR (q4 ψ j (τ-t) (x+a • v))) (sR (qv ψ j (τ-t) x)) 0:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (wO ψ j (τ-t) x);have r:=((m.mul c).add ((k x).mul n)).deriv;change deriv (λ a:O=>(qz R j (x+a • v):V)*sR (q3 ψ (τ-t) (x+a • v))+(q9 R (x+a • v):V)*sR (q4 ψ j (τ-t) (x+a • v))) 0=_ at r;rw[r];simp only[zero_smul,add_zero];ring);have he:Integrable (λ x:J=>deriv (λ a:O=>deriv (λ b:O=>g ((x+a • v)+b • v)) 0) 0*s.u τ x) vl:=(by dsimp only[v];simp_rw[hg g T j];exact ((((qf T _).continuous_fderiv (by simp)).clm_apply H).mul h0).iH ((qg (qg h2 _) _).mul_right));rw[← integral_sub he (h6 j)];refine iCA (B λ x=>?_);dsimp only;rw[hk x];ring
lemma vh {l:O} (s:Sln l) (ψ:SW J V) {t:O} (ht:t∈Icc (-l) l) {R:O} (hR:0<R):wl s ψ t R t-wl s ψ t R 0=cI*(∫ τ in (0:O)..t,wo s ψ t R τ)-cI*(∫ τ in (0:O)..t,wP s ψ t R τ):=by
 have b:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;have g:=zJ s ψ t hR;have d:IntervalIntegrable (wo s ψ t R) vl 0 t:=((wN s ψ t hR).mono (sUI b ht)).intervalIntegrable;have c:IntervalIntegrable (wP s ψ t R) vl 0 t:=((wU s ψ t hR).mono (sUI b ht)).intervalIntegrable;have f:∀τ∈Ioo (-l) l,HasDerivAt (wl s ψ t R) (cI*wo s ψ t R τ-cI*wP s ψ t R τ) τ:=λ τ hτ=>(by rw[← v4 s ψ t hR (Ioo_subset_Icc_self hτ)];exact zm s ψ t hR hτ);have h:∫ τ in (0:O)..t,(cI*wo s ψ t R τ-cI*wP s ψ t R τ)=wl s ψ t R t-wl s ψ t R 0:=by
  rcases le_total 0 t with a | a
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a (g.mono (sIs b.1 ht.2)) (λ τ hτ=>f τ ⟨by linarith[hτ.1,ht.1,ht.2],by linarith[hτ.2,ht.2]⟩) ((d.cM cI).sub (c.cM cI))
  ·rw[iIS]
   have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a (g.mono (sIs ht.1 b.2)) (λ τ hτ=>f τ ⟨by linarith[hτ.1,ht.1],by linarith[hτ.2,ht.1,ht.2]⟩) (((d.cM cI).sub (c.cM cI)).symm);rw[k];ring
 rw[← h,intervalIntegral.integral_sub (d.cM cI) (c.cM cI),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zr {l:O} (s:Sln l) (ψ:SW J V) (t:O) {σ:O} (hσ:σ∈Icc (-l) l):Tendsto (λ n:ℕ=>wl s ψ t ((n:O)+1) σ) atTop (𝓝 (inner V (q0 (σ-t) (ψ.toLp 2 vl)) (wZ s σ))):=by
 unfold wl;have h:inner V (q0 (σ-t) (ψ.toLp 2 vl)) (wZ s σ)=∫ x:J,sR (q3 ψ (σ-t) x)*s.u σ x:=(by rw[L2.inner_def];refine iCA ?_;filter_upwards [qO ψ (σ-t),vk s hσ] with x b g;rw[b,g,rIA,mK]);rw[h];have d:Integrable (λ x:J=>‖q3 ψ (σ-t) x‖*‖s.u σ x‖) vl:=((lpM (q0 (σ-t) (ψ.toLp 2 vl))).ae_eq (qO ψ (σ-t))).norm.integrable_mul (wT s hσ).norm;refine tDOM (λ x=>‖q3 ψ (σ-t) x‖*‖s.u σ x‖) (λ n=>by
  obtain ⟨f,c⟩:=s.schwartz σ hσ;rw[c];have b:Continuous (q3 ψ (σ-t)):=qw ψ (σ-t);exact (((cOR.comp (qr ((n:O)+1)).cn).mul (cCC.comp b)).mul f.cn).aM)
  d
  (λ n=>B λ x=>by
   rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact F (mL1L (P _) (w3 _ _)) (P _))
  (B λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have a:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qP X a,Complex.ofReal_one,e])
lemma vi {l:O} (s:Sln l) (ψ:SW J V) {t:O} (ht:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:O)..t,wP s ψ t ((n:O)+1) τ) atTop (𝓝 (inner V (ψ.toLp 2 vl) (q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ))))):=by
 have d:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;have M:IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl 0 t:=((qh (w4 s)).mono_set (sUI d ht)).intervalIntegrable;have y:inner V (ψ.toLp 2 vl) (q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ)))=∫ τ in (0:O)..t,inner V (q0 (τ-t) (ψ.toLp 2 vl)) (qG s τ):=(by have c:inner V (ψ.toLp 2 vl) (q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ)))=innerSL V (q0 (-t) (ψ.toLp 2 vl)) (∫ τ in (0:O)..t,q0 (-τ) (qG s τ)):=(by dsimp only[innerSL_apply_apply];rw[wf,neg_neg]);rw[c,← (innerSL V (q0 (-t) (ψ.toLp 2 vl))).intervalIntegral_comp_comm M];refine intervalIntegral.integral_congr λ τ _=>?_;dsimp only[innerSL_apply_apply];rw[← wf τ,z1,show τ+-t=τ-t by ring])
 rw[y];have z:IgO (λ τ=>‖ψ.toLp 2 vl‖*‖qG s τ‖) (Icc (-l) l) vl:=(w4 s).norm.cM ‖ψ.toLp 2 vl‖;refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ τ=>‖ψ.toLp 2 vl‖*‖qG s τ‖) (B λ n=>((wU s ψ t (by positivity:(0:O)<(n:O)+1)).mono (Set.uIoc_subset_uIcc.trans (sUI d ht))).aM measurableSet_uIoc) (B λ n=>B λ τ hτ=>by
  have a:τ∈Icc (-l) l:=sUI d ht (Set.uIoc_subset_uIcc hτ);have b:MemLp (q3 ψ (τ-t)) 2 vl:=(lpM _).ae_eq (qO ψ (τ-t));have m:MemLp (λ x=>‖s.u τ x‖^4*s.u τ x) 2 vl:=qF s a;have c:‖wP s ψ t ((n:O)+1) τ‖<=∫ x:J,‖q3 ψ (τ-t) x‖*‖‖s.u τ x‖^4*s.u τ x‖:=by
   refine (nIL _).trans (iMN (B λ _=>P _) (b.norm.integrable_mul m.norm) (B λ x=>by
    dsimp only;rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact F (mL1L (P _) (w3 _ _)) (P _)))
  have k:∫ x:J,‖q3 ψ (τ-t) x‖*‖‖s.u τ x‖^4*s.u τ x‖<=‖ψ.toLp 2 vl‖*‖qG s τ‖:=(by have r:Real.HolderConjugate 2 2:=(by constructor <;> norm_num);have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg r (B λ _=>P _) (B λ _=>P _) (by rw[ENNReal.ofReal_ofNat];exact b.norm) (by rw[ENNReal.ofReal_ofNat];exact m.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(wm ψ (τ-t)).2];have w:∫ x:J,‖(‖s.u τ x‖^4:V)*s.u τ x‖^2=‖qG s τ‖^2:=(by rw[zZ s a];refine iCA (B λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (P _)];ring);rw[w,← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_natCast ‖qG s τ‖ 2,← rpow_mul (P _),← rpow_mul (P _)];norm_num);exact c.trans k)
  (z.mono_set (sUI d ht)).intervalIntegrable
  (B λ τ hτ=>by
   unfold wP;have a:τ∈Icc (-l) l:=sUI d ht (Set.uIoc_subset_uIcc hτ);have v:inner V (q0 (τ-t) (ψ.toLp 2 vl)) (qG s τ)=∫ x:J,sR (q3 ψ (τ-t) x)*(‖s.u τ x‖^4*s.u τ x):=(by rw[L2.inner_def];refine iCA ?_;filter_upwards [qO ψ (τ-t),zN s a] with x c S;rw[c,S,rIA,mK]);rw[v];have q:Integrable (λ x:J=>‖q3 ψ (τ-t) x‖*‖‖s.u τ x‖^4*s.u τ x‖) vl:=((lpM (q0 (τ-t) (ψ.toLp 2 vl))).ae_eq (qO ψ (τ-t))).norm.integrable_mul (qF s a).norm;refine tDOM _ (λ n=>by
    obtain ⟨f,p⟩:=s.schwartz τ a;rw[p];have c:Continuous (q3 ψ (τ-t)):=qw ψ (τ-t);exact (((cOR.comp (qr ((n:O)+1)).cn).mul (cCC.comp c)).mul (((cOR.comp f.cn.norm).pow 4).mul f.cn)).aM)
    q
    (λ n=>B λ x=>by
     rw[nM,nM,norm_real,rN (w0 _ _),nCj];exact F (mL1L (P _) (w3 _ _)) (P _))
    (B λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have g:‖x‖<=(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;rw[qP X g,Complex.ofReal_one,e]))
lemma ze {l:O} (s:Sln l) (ψ:SW J V) (t:O) {M MH:O} (hM_pos:0<M) (hMH_nn:0<=MH) (hMH:∀τ∈Icc (-l) l,∫ x:J,‖s.u τ x‖^2/(‖x‖^2+1)<=MH) (hχ_bd:∀(R:O),0<R->∀(j:W) (x:J),(‖x‖<R\/2*R<‖x‖->qz R j x=0/\we R j x=0)/\|qz R j x|<=M/R/\|we R j x|<=M/R^2) (hD1_int:∀(j:W) (σ:O),Integrable (λ x:J=>‖q4 ψ j σ x‖^2) vl) {R:O} (hR:1<=R) {τ:O} (hτ:τ∈Icc (-l) l):‖wo s ψ t R τ‖<=∑ j:W,(M/R*‖ψ.toLp 2 vl‖*√(5*MH)+2*M*(∫ x in {x:J | R<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)*√(5*MH)):=by
 have k:0<R:=(by linarith only[hR]);refine (norm_sum_le _ _).trans (fSL λ j _=>?_);obtain ⟨f,w⟩:=s.schwartz τ hτ;have y:ASM (s.u τ) vl:=(by rw[w];exact f.cn.aM);have T:Integrable (λ x:J=>‖s.u τ x‖^2/(‖x‖^2+1)) vl:=(by rw[w];refine (f.memLp 2 vl).norm.integrable_sq.mono' ((f.cn.norm.pow 2).div ((cN.pow 2).add H) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).aM (B λ x=>by rw[rN X];exact div_le_self (Q _) (by linarith[Q ‖x‖])))
 have b:ASM (q3 ψ (τ-t)) vl:=(qw ψ (τ-t)).aM;have hd:ASM (q4 ψ j (τ-t)) vl:=(wn ψ j (τ-t)).aM;let A:Set J:={x:J | R<=‖x‖/\‖x‖<=2*R};have hi:MsS A:=(mLe mC cN.mB).inter (mLe cN.mB mC);have h1:eR ‖∫ x:J,((we R j x:V)*sR (q3 ψ (τ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (τ-t) x))*s.u τ x‖<=eR (M/R^2)*(∫⁻ x in A,eR (‖q3 ψ (τ-t) x‖*‖s.u τ x‖))+eR (2*M/R)*(∫⁻ x in A,eR (‖q4 ψ j (τ-t) x‖*‖s.u τ x‖)):=by
  have h6:Integrable (λ x:J=>((we R j x:V)*sR (q3 ψ (τ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (τ-t) x))*s.u τ x) vl:=by
   have hc:Continuous (λ x:J=>((we R j x:V)*sR (q3 ψ (τ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (τ-t) x))*s.u τ x):=(by have d:Continuous (q3 ψ (τ-t)):=qw ψ (τ-t);have he:Continuous (q4 ψ j (τ-t)):=wn ψ j (τ-t);have hh:Continuous (s.u τ):=(by rw[w];exact f.cn);exact (((cOR.comp (z9 R j)).mul (cCC.comp d)).add ((H.mul (cOR.comp (za R j))).mul (cCC.comp he))).mul hh);refine hc.iH (hCS (iCb (0:J) (2*R)) λ x hx=>?_)
   by_contra hnot
   have v:2*R<‖x‖:=(by simpa[mCb,dZR,not_le] using hnot);have m:=(hχ_bd R k j x).1 (Or.inr v);exact hx (by dsimp only;rw[m.1,m.2];simp)
  refine (eRl (nIL _)).trans ?_;have r:AEMeasurable (λ a:J=>eR (M/R^2)*eR (‖q3 ψ (τ-t) a‖*‖s.u τ a‖)) (vl.restrict A):=aemeasurable_const.mul ((b.norm.mul y.norm).aE.ennreal_ofReal.mono_measure Measure.restrict_le_self);rw[eFi h6.norm (B λ _=>P _),← lCM _ _ eNt,← lCM _ _ eNt,← lAL r,← lInd hi];refine lM λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have h:=hχ_bd R k j x;have n:‖((we R j x:V)*sR (q3 ψ (τ-t) x)+2*(qz R j x:V)*sR (q4 ψ j (τ-t) x))*s.u τ x‖<=(M/R^2)*(‖q3 ψ (τ-t) x‖*‖s.u τ x‖)+(2*M/R)*(‖q4 ψ j (τ-t) x‖*‖s.u τ x‖):=by
    rw[nM];refine (F (nA _ _) (P _)).trans ?_;rw[add_mul,nM,nM,nM,norm_real,norm_real,nCj,nCj,rNA,rNA,Complex.norm_ofNat];refine aLL ?_ ?_
    ·rw[mAs];exact F h.2.2 X
    ·have z:2*|qz R j x|<=2*M/R:=by
      have:=Z h.2.1 (by norm_num:(0:O)<=2);linarith[show 2*(M/R)=2*M/R by ring]
     rw[mAs (2*|qz R j x|)];exact F z X
   refine (eRl n).trans_eq ?_;rw[eRa X X,eRm (p:=M/R^2) X,eRm (p:=2*M/R) X]
  ·rw[iNM hx]
   have q:‖x‖<R\/2*R<‖x‖:=(by simp only[A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx);have m:=(hχ_bd R k j x).1 q;rw[m.1,m.2];simp
 have g:=zb hR b y T;have hg:=zb hR hd y T;have S:eR (√(5*∫ x:J,‖s.u τ x‖^2/(‖x‖^2+1)))<=eR (√(5*MH)):=eRl (rSqL (Z (hMH τ hτ) U));have c:(∫⁻ x in {x:J | R<=‖x‖},eR (‖q3 ψ (τ-t) x‖^2))^(1/2:O)<=eR ‖ψ.toLp 2 vl‖:=(by have z:∫⁻ x in {x:J | R<=‖x‖},eR (‖q3 ψ (τ-t) x‖^2)<=eR (‖ψ.toLp 2 vl‖^2):=(by rw[← (wm ψ (τ-t)).2,eFi (wm ψ (τ-t)).1 (B λ _=>Q _)];exact setLIntegral_le_lintegral _ _);refine (eL z (by norm_num:(0:O)<=1/2)).trans_eq ?_;rw[eRp (Q _) U,← rpow_natCast ‖ψ.toLp 2 vl‖ 2,← rpow_mul (P _)];norm_num);have ha:(∫⁻ x in {x:J | R<=‖x‖},eR (‖q4 ψ j (τ-t) x‖^2))^(1/2:O)=eR ((∫ x in {x:J | R<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)):=(by rw[← eFi (hD1_int j (τ-t)).iO (B λ _=>Q _),eRp (Y λ _=>Q _) U]);have h9:eR (M/R^2)*(∫⁻ x in A,eR (‖q3 ψ (τ-t) x‖*‖s.u τ x‖))<=eR (M/R*‖ψ.toLp 2 vl‖*√(5*MH)):=(by refine (mM' L g).trans ?_;refine (mM' L (mM' (mM' c S) L)).trans_eq ?_;rw[← eRm X,← eRm X,← eRm X];congr 1;field_simp[k.ne']);have h8:eR (2*M/R)*(∫⁻ x in A,eR (‖q4 ψ j (τ-t) x‖*‖s.u τ x‖))<=eR (2*M*(∫ x in {x:J | R<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)*√(5*MH)):=(by refine (mM' L hg).trans ?_;rw[ha];refine (mM' L (mM' (mM' L S) L)).trans_eq ?_;rw[← eRm X,← eRm X,← eRm X];congr 1;field_simp[k.ne']);have N:=h1.trans (aLL h9 h8);rw[← eRa X X] at N;exact (ofReal_le_ofReal_iff X).mp N
lemma zY {l:O} (s:Sln l) (ψ:SW J V) {t:O} (ht:t∈Icc (-l) l):Tendsto (λ n:ℕ=>∫ τ in (0:O)..t,wo s ψ t ((n:O)+1) τ) atTop (𝓝 0):=by
 have v:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;obtain ⟨M,d,c⟩:=zC;obtain ⟨b,f,u⟩:=zS s;choose MD1 hMD1_nn hMD1 using λ j:W=>zn ψ j;set p:O:=Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:W=>√(MD1 j);set S:O:=3*(M*‖ψ.toLp 2 vl‖+2*M*p)*√(5*b);have g:∀(n:ℕ) (τ:O),τ∈Icc (-l) l->‖wo s ψ t ((n:O)+1) τ‖<=∑ j:W,(M/((n:O)+1)*‖ψ.toLp 2 vl‖*√(5*b)+2*M*(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)*√(5*b)):=λ n τ hτ=>ze s ψ t d f u c (λ j σ=>(hMD1 j σ).1) (by linarith[Nat.cast_nonneg (α:=O) n]) hτ;have h0:(0:V)=∫ hc in (0:O)..t,(0:V):=(by simp);rw[h0];refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>S) (B λ n=>((wN s ψ t (by positivity:(0:O)<(n:O)+1)).mono (Set.uIoc_subset_uIcc.trans (sUI v ht))).aM measurableSet_uIoc) (B λ n=>B λ τ hτ=>by
  have a:τ∈Icc (-l) l:=sUI v ht (Set.uIoc_subset_uIcc hτ);refine (g n τ a).trans ?_;have h9:(1:O)<=(n:O)+1:=(by linarith[Nat.cast_nonneg (α:=O) n]);have h7:∑ j:W,(M/((n:O)+1)*‖ψ.toLp 2 vl‖*√(5*b)+2*M*(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)*√(5*b))<=∑ _j:W,((M*‖ψ.toLp 2 vl‖+2*M*p)*√(5*b)):=(by refine fSL λ j _=>?_;have y:M/((n:O)+1)<=M:=div_le_self X h9;have w:(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)<=p:=(by have r:∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2<=MD1 j:=(by rw[← (hMD1 j (τ-t)).2];exact setIntegral_le_integral (hMD1 j (τ-t)).1 (B λ _=>Q _));have m:=rLP (Y λ _=>Q _) r (by norm_num:(0:O)<=1/2);rw[← Real.sqrt_eq_rpow (MD1 j)] at m;exact m.trans (Finset.le_sup' (λ k:W=>√(MD1 k)) (Finset.mem_univ j)));have hA:M/((n:O)+1)*‖ψ.toLp 2 vl‖<=M*‖ψ.toLp 2 vl‖:=F y (P _);have hB:2*M*(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)<=2*M*p:=Z w X;have hC:0<=√(5*b):=rSqN _;nlinarith);exact h7.trans_eq (by simp[S];ring))
  intervalIntegrable_const
  (B λ τ hτ=>by
   have a:τ∈Icc (-l) l:=sUI v ht (Set.uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>P _) (λ n=>g n τ a) ?_;have ha:(0:O)=∑ _j:W,(0:O):=(by simp);rw[ha];refine tendsto_finsetSum _ λ j _=>?_;have y:Tendsto (λ n:ℕ=>M/((n:O)+1)*‖ψ.toLp 2 vl‖*√(5*b)) atTop (𝓝 0):=(by have h:=tendsto_one_div_add_atTop_nhds_zero_nat.cM (M*‖ψ.toLp 2 vl‖*√(5*b));rw[C] at h;exact h.congr λ n=>A);have T:Tendsto (λ n:ℕ=>∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2) atTop (𝓝 0):=by
    have z:(0:O)=∫ _x:J,(0:O):=(by simp);rw[z];have h5:(λ n:ℕ=>∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)=λ n:ℕ=>∫ x:J,({x:J | (n:O)+1<=‖x‖}).indicator (λ x=>‖q4 ψ j (τ-t) x‖^2) x:=(by ext n;rw[iInd (mLe mC cN.mB)]);rw[h5];refine tDOM (λ x=>‖q4 ψ j (τ-t) x‖^2) (λ n=>(hMD1 j (τ-t)).1.aM.indicator (mLe mC cN.mB)) (hMD1 j (τ-t)).1 (λ n=>B λ x=>by
     rw[rN (Set.indicator_nonneg (λ _ _=>Q _) _)];exact Set.indicator_le_self' (λ _ _=>Q _) x)
     (B λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have q:‖x‖<(n:O)+1:=(by have:(N:O)<=(n:O):=(by exact_mod_cast hn);linarith);dsimp only;exact (iNM (by simp[not_le.mpr q]) _).symm)
   have w:Tendsto (λ n:ℕ=>2*M*(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)*√(5*b)) atTop (𝓝 0):=by
    have m:Tendsto (λ n:ℕ=>(∫ x in {x:J | (n:O)+1<=‖x‖},‖q4 ψ j (τ-t) x‖^2)^(1/2:O)) atTop (𝓝 0):=(by have:=(Real.continuous_sqrt.tendsto 0).comp T;rw[Real.sqrt_zero] at this;exact this.congr λ n=>by dsimp only[Function.comp_apply];rw[Real.sqrt_eq_rpow])
    have h:=m.cM (2*M*√(5*b));rw[C] at h;exact h.congr λ n=>A
   simpa using y.add w)
lemma vH {l:O} (s:Sln l) (ψ:SW J V) {t:O} (ht:t∈Icc (-l) l):inner V (ψ.toLp 2 vl) (wZ s t)=inner V (ψ.toLp 2 vl) (q0 t (wZ s 0)-cI • q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ))):=by
 have d:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;have f:Tendsto (λ n:ℕ=>wl s ψ t ((n:O)+1) t-wl s ψ t ((n:O)+1) 0) atTop (𝓝 (inner V (ψ.toLp 2 vl) (wZ s t)-inner V (ψ.toLp 2 vl) (q0 t (wZ s 0)))):=(by have a:=zr s ψ t ht;have c:=zr s ψ t d;rw[sub_self,vC] at a;rw[zero_sub,wf,neg_neg] at c;exact a.sub c);have g:Tendsto (λ n:ℕ=>wl s ψ t ((n:O)+1) t-wl s ψ t ((n:O)+1) 0) atTop (𝓝 (-cI*inner V (ψ.toLp 2 vl) (q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ))))):=(by have a:=((zY s ψ ht).cM cI).sub ((vi s ψ ht).cM cI);simp only[C,zero_sub,← neg_mul] at a;exact a.congr λ n=>(vh s ψ ht X).symm);have b:=tendsto_nhds_unique f g;rw[inner_sub_right,inner_smul_right]
 linear_combination b
lemma v0 {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):wZ s t=q0 t (wZ s 0)-cI • q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ)):=by
 set a:L2R3:=q0 t (wZ s 0)-cI • q0 t (∫ τ in (0:O)..t,q0 (-τ) (qG s τ))
 suffices h0:wZ s t-a=0 from sub_eq_zero.mp h0
 rw[← inner_self_eq_zero (𝕜:=V)];have d:DenseRange (SchwartzMap.toLpCLM O V 2 (vl:Measure J)):=SchwartzMap.denseRange_toLpCLM U;have f:∀b:SW J V,inner V (b.toLp 2 vl) (wZ s t-a)=0:=λ b=>(by rw[inner_sub_right,vH s b ht,sub_self]);have c:Continuous (λ v:L2R3=>inner V v (wZ s t-a)):=cId.inner H;exact congrFun (d.equalizer c H (funext f)) (wZ s t-a)
lemma zX {l:O} (s:Sln l) {t₀ t:O} (ht₀:t₀∈Icc (-l) l) (ht:t∈Icc (-l) l):wZ s t=q0 (t-t₀) (wZ s t₀)-cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by
 have p:=v0 s ht;have g:=congr_arg (q0 (t-t₀)) (v0 s ht₀);simp only[map_sub,map_smul,z1,sub_add_cancel] at g;have h:IgO (λ τ=>q0 (-τ) (qG s τ)) (Icc (-l) l) vl:=qh (w4 s);have k:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;have c:∀a b:O,a∈Icc (-l) l->b∈Icc (-l) l->IntervalIntegrable (λ τ=>q0 (-τ) (qG s τ)) vl a b:=λ a b ha hb=>by
  rcases le_total a b with f | d
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le f).mpr (h.mono_set (sIs ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le d).mpr (h.mono_set (sIs hb.1 ha.2))).symm
 have m:=intervalIntegral.integral_add_adjacent_intervals (c 0 t₀ k ht₀) (c t₀ t ht₀ ht);have n:(∫ τ in (0:O)..t,q0 (-τ) (qG s τ))-(∫ τ in (0:O)..t₀,q0 (-τ) (qG s τ))=∫ τ in t₀..t,q0 (-τ) (qG s τ):=(eq_sub_of_add_eq' m).symm
 calc wZ s t
   =q0 (t-t₀) (wZ s t₀)+(wZ s t-q0 (t-t₀) (wZ s t₀)):=by abel
  _=q0 (t-t₀) (wZ s t₀)-cI • q0 t ((∫ τ in (0:O)..t,q0 (-τ) (qG s τ))-(∫ τ in (0:O)..t₀,q0 (-τ) (qG s τ))):=(by rw[p,g,map_sub,smul_sub];abel)
  _=q0 (t-t₀) (wZ s t₀)-cI • q0 t (∫ τ in t₀..t,q0 (-τ) (qG s τ)):=by rw[n]
lemma v5 {l:O} (s:Sln l) {a t:O} (ha:a∈Icc (-l) l) (ht:t∈Icc (-l) l) (hat:a<=t):wZ s t=q0 (t-a) (wZ s a)-cI • q0 t (∫ τ in Ioc a t,q0 (-τ) (qG s τ)):=by rw[zX s ha ht,iIOL hat]
lemma qJ (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C) (f:L2R3):MemLp (λ ξ=>m ξ*(f:J->V) ξ) 2 vl:=by have a:0<=max C 0:=lMR _ _;refine ((lpM f).norm.cM (max C 0)).mono' (hm_meas.mul (lpA f)) (B λ ξ=>?_);rw[nM];exact F ((hm_bd ξ).trans (lML _ _)) (P _)
def vu (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C):L2R3 →L[V] L2R3:=
  LinearMap.mkContinuous
    { toFun:=λ f=>(qJ m hm_meas hm_bd f).toLp (λ ξ=>m ξ*(f:J->V) ξ)
      map_add':=λ f g=>by
        apply Lp.ext
        filter_upwards [(qJ m hm_meas hm_bd (f+g)).cL,(qJ m hm_meas hm_bd f).cL,(qJ m hm_meas hm_bd g).cL,Lp.coeFn_add f g,Lp.coeFn_add ((qJ m hm_meas hm_bd f).toLp _) ((qJ m hm_meas hm_bd g).toLp _)]
          with ξ p n k d h5
        rw[p,h5,Pi.add_apply,n,k,d,Pi.add_apply];ring
      map_smul':=λ c f=>by
        apply Lp.ext;filter_upwards [(qJ m hm_meas hm_bd (c • f)).cL,(qJ m hm_meas hm_bd f).cL,Lp.coeFn_smul c f,Lp.coeFn_smul c ((qJ m hm_meas hm_bd f).toLp _)] with ξ p n k d;simp only[RingHom.id_apply] at d ⊢;rw[p,d,Pi.smul_apply,n,k,Pi.smul_apply,sEM,sEM];ring }
    (max C 0)
    (λ f=>by
      have a:0<=max C 0:=lMR _ _;dsimp only[LinearMap.coe_mk,AddHom.coe_mk];rw[lpN,lpN];have h:eLpNorm ((qJ m hm_meas hm_bd f).toLp (λ ξ=>m ξ*(f:J->V) ξ):J->V) 2 vl<=eR (max C 0)*eLpNorm (f:J->V) 2 vl:=by
        rw[eCA (qJ m hm_meas hm_bd f).cL]
        calc eLpNorm (λ ξ=>m ξ*(f:J->V) ξ) 2 vl
            <=eLpNorm (λ ξ=>(max C 0:O) • (f:J->V) ξ) 2 vl:=eLpNorm_mono_ae (B λ ξ=>by
                rw[nM,nU,rN a]
                exact F ((hm_bd ξ).trans (lML _ _)) (P _))
          _=eR (max C 0)*eLpNorm (f:J->V) 2 vl:=by
              have b:=eLpNorm_const_smul (max C 0) (f:J->V) 2 vl
              rw[Real.enorm_eq_ofReal a] at b;exact b
      calc (eLpNorm _ 2 vl).toReal
          <=(eR (max C 0)*eLpNorm (f:J->V) 2 vl).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top eNt (Lp.eLpNorm_ne_top f)) h
        _=max C 0*(eLpNorm (f:J->V) 2 vl).toReal:=by rw[ENNReal.toReal_mul,toR a])
lemma wB (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C) (f:L2R3):((vu m hm_meas hm_bd f:L2R3):J->V)=ᵐ[vl] λ ξ=>m ξ*(f:J->V) ξ:=
  (qJ m hm_meas hm_bd f).cL
def qR (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C):L2R3 →L[V] L2R3:=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp (vu m hm_meas hm_bd)).comp (FT).toLinearIsometry.toContinuousLinearMap
lemma qU (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C) (f:L2R3):qR m hm_meas hm_bd f=(FT).symm (vu m hm_meas hm_bd (FT f)):=rfl
lemma qp (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C) (t:O) (f:L2R3):qR m hm_meas hm_bd (q0 t f)=q0 t (qR m hm_meas hm_bd f):=by rw[qU,qU];change (FT).symm (vu m hm_meas hm_bd ((FT) ((FT).symm (qa t (FT f)))))=(FT).symm (qa t ((FT) ((FT).symm (vu m hm_meas hm_bd (FT f)))));simp only[LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wB m hm_meas hm_bd _,wB m hm_meas hm_bd _,qn t _,qn t _] with ξ d c b a;rw[d,a,b,c];ring
lemma qH (m:J->V) {C:O} (hm_meas:ASM m vl) (hm_bd:∀ξ:J,‖m ξ‖<=C) (f:SW J V):((qR m hm_meas hm_bd (f.toLp 2 vl):L2R3):J->V)=ᵐ[vl] 𝓕⁻ (λ ξ=>m ξ*𝓕 (f:J->V) ξ):=by set a:SW J V:=𝓕 f;have d:0<=max C 0:=lMR _ _;have c:MemLp (λ ξ=>m ξ*(a:J->V) ξ) 2 vl:=(by refine ((a.memLp 2 vl).norm.cM (max C 0)).mono' (hm_meas.mul a.cn.aM) (B λ ξ=>?_);rw[nM];exact F ((hm_bd ξ).trans (lML _ _)) (P _));have k:Integrable (λ ξ=>m ξ*(a:J->V) ξ) vl:=(by refine (a.integrable.norm.cM (max C 0)).mono' (hm_meas.mul a.cn.aM) (B λ ξ=>?_);rw[nM];exact F ((hm_bd ξ).trans (lML _ _)) (P _));have h:qR m hm_meas hm_bd (f.toLp 2 vl)=(FT).symm (c.toLp (λ ξ=>m ξ*(a:J->V) ξ)):=(by rw[qU];congr 1;apply Lp.ext;have g:((FT (f.toLp 2 vl):L2R3):J->V)=ᵐ[vl] (a:J->V):=(by have b:=qD f.integrable (f.memLp 2 vl);exact b);filter_upwards [wB m hm_meas hm_bd _,c.cL,g] with ξ b p n;rw[b,p,n]);rw[h];exact qt k c
end WeakDuhamel
end
end ES
namespace LP
open Metric OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
def φBump (ξ:J):O:=Real.smoothTransition ((4-‖ξ‖^2)/3)
def ψBump (ξ:J):O:=φBump ξ-φBump ((2:O) • ξ)
lemma φBump_nonneg (ξ:J):0<=φBump ξ:=Real.smoothTransition.nonneg _
lemma φBump_le_one (ξ:J):φBump ξ<=1:=Real.smoothTransition.le_one _
lemma φBump_eq_one {ξ:J} (h:‖ξ‖<=1):φBump ξ=1:=
 Real.smoothTransition.one_of_one_le (by nlinarith[P ξ])
lemma φBump_eq_zero {ξ:J} (h:2<=‖ξ‖):φBump ξ=0:=
 Real.smoothTransition.zero_of_nonpos (by nlinarith[P ξ])
lemma ψBump_nonneg (ξ:J):0<=ψBump ξ:=by
 dsimp only[ψBump];have h:φBump ((2:O) • ξ)<=φBump ξ:=Real.smoothTransition.monotone (by
  rw[nU,Real.norm_ofNat];nlinarith[P ξ])
 linarith
lemma ψBump_le_one (ξ:J):ψBump ξ<=1:=by dsimp only[ψBump];linarith[φBump_le_one ξ,φBump_nonneg ((2:O) • ξ)]
lemma ψBump_eq_zero_of_le {ξ:J} (h:‖ξ‖<=1/2):ψBump ξ=0:=by dsimp only[ψBump];rw[φBump_eq_one K,φBump_eq_one (by rw[nU,Real.norm_ofNat];linarith),sub_self]
lemma ψBump_eq_zero_of_ge {ξ:J} (h:2<=‖ξ‖):ψBump ξ=0:=by dsimp only[ψBump];rw[φBump_eq_zero h,φBump_eq_zero (by rw[nU,Real.norm_ofNat];linarith),sub_self]
lemma vRψBump_sq_le (S:Finset ℤ) (ξ:J):∑ k∈S,ψBump (((2:O)^k)⁻¹ • ξ)^2<=2:=by
 by_cases hξ:ξ=0
 ·subst hξ
  have u:ψBump (0:J)=0:=ψBump_eq_zero_of_le (by simp);simp[u]
 ·have v:0<‖ξ‖:=norm_pos_iff.mpr hξ
  set c:ℤ:=Int.floor (Real.logb 2 ‖ξ‖);have m:(2:O)^c<=‖ξ‖:=(by have:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) (Int.floor_le (Real.logb 2 ‖ξ‖));rwa[Real.rpow_intCast,Real.rpow_logb U U v] at this);have r:‖ξ‖<(2:O)^(c+1):=by
   have:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 ‖ξ‖));rw[Real.rpow_logb U U v,← show ((c+1:ℤ):O)=(c:O)+1 by push_cast;ring,Real.rpow_intCast] at this
   exact this
  have z:∀k:ℤ,k≠c->k≠c+1->ψBump (((2:O)^k)⁻¹ • ξ)^2=0:=λ k t h2=>by
   have d:(0:O)<(2:O)^k:=X;have f:‖((2:O)^k)⁻¹ • ξ‖=‖ξ‖/(2:O)^k:=(by rw[nU,rN (inv_nonneg.mpr d.le),iMD]);rcases lt_or_gt_of_ne t with h | w
   ·have q:k+1<=c:=iA1 h
    have s:2<=‖((2:O)^k)⁻¹ • ξ‖:=(by rw[f,lDI d];have g:(2:O)^(k+1)<=(2:O)^c:=zP0 U q;rw[zpow_add_one₀ (by norm_num:(2:O)≠0)] at g;linarith only[g,m]);rw[ψBump_eq_zero_of_ge s,zero_pow U]
   ·have p:c+2<=k:=by omega
    have n:‖((2:O)^k)⁻¹ • ξ‖<=1/2:=by
     rw[f,dLI d];have g:(2:O)^(c+2)<=(2:O)^k:=zP0 U p;have x:(2:O)^(c+2)=2*(2:O)^(c+1):=by rw[show c+2=(c+1)+1 by ring,zpow_add_one₀ (by norm_num:(2:O)≠0)];ring
     linarith only[g,x,r]
    rw[ψBump_eq_zero_of_le n,zero_pow U]
  have y:∑ k∈S,ψBump (((2:O)^k)⁻¹ • ξ)^2<=∑ k∈({c,c+1}:Finset ℤ),ψBump (((2:O)^k)⁻¹ • ξ)^2:=by
   calc
    ∑ k∈S,ψBump (((2:O)^k)⁻¹ • ξ)^2
     =∑ k∈S ∩ ({c,c+1}:Finset ℤ),ψBump (((2:O)^k)⁻¹ • ξ)^2:=by
      refine (Finset.sum_subset Finset.inter_subset_left λ k hk hnot=>?_).symm
      simp only[Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,hk,true_and,not_or] at hnot
      exact z k hnot.1 hnot.2
    _<=∑ k∈({c,c+1}:Finset ℤ),ψBump (((2:O)^k)⁻¹ • ξ)^2:=fSLS Finset.inter_subset_right λ _ _ _=>Q _
  refine y.trans ?_
  calc
   ∑ k∈({c,c+1}:Finset ℤ),ψBump (((2:O)^k)⁻¹ • ξ)^2
    <=∑ _k∈({c,c+1}:Finset ℤ),(1:O):=fSL λ k _=>by
     have u:=ψBump_nonneg (((2:O)^k)⁻¹ • ξ)
     have t:=ψBump_le_one (((2:O)^k)⁻¹ • ξ)
     nlinarith only[u,t]
   _<=2:=by
     rw[Finset.sum_const,nsmul_eq_mul,mul_one]
     exact_mod_cast (Finset.card_le_two (a:=c) (b:=c+1))
lemma wuφBump:ContDiff O ∞ φBump:=by have c:ContDiff O ∞ (λ a:J=>‖a‖^2):=(by have b:(λ a:J=>‖a‖^2)=λ a=>⟪a,a⟫_O:=(by ext a;rw[real_inner_self_eq_norm_sq]);rw[b];exact contDiff_id.inner O contDiff_id);exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub c).div_const 3)
lemma wuψBump:ContDiff O ∞ ψBump:=
 wuφBump.sub (wuφBump.comp (contDiff_id.const_smul (2:O)))
lemma v3ψBump_scaled (k:ℤ):HCS (λ ξ:J=>(ψBump (((2:O)^k)⁻¹ • ξ):V)):=by
 have a:(0:O)<(2:O)^k:=X;refine hCS (iCb (0:J) (2*(2:O)^k)) λ ξ hξ=>?_;rw[mCb,dZR]
 by_contra hgt;push Not at hgt
 have b:2<=‖((2:O)^k)⁻¹ • ξ‖:=(by rw[nU,rN (inv_nonneg.mpr a.le),iMD,lDI a];linarith only[hgt]);exact hξ (by simp[ψBump_eq_zero_of_ge b])
def ψScaledS (k:ℤ):SW J V:=
 (v3ψBump_scaled k).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (wuψBump.comp (contDiff_id.const_smul _)))
def ψSchwartz:SW J V:=ψScaledS 0
lemma ψSchwartz_apply (ξ:J):(ψSchwartz:J->V) ξ=(ψBump ξ:V):=by dsimp only[ψSchwartz,ψScaledS];simp
def vz:SW J V:=FourierTransform.fourierInv ψSchwartz
def qV (k:ℤ) (z:J):V:=(((2:O)^k)^3:O)*(vz:J->V) (((2:O)^k) • z)
lemma zs (k:ℤ) (z:J):qV k z=𝓕⁻ (λ ξ:J=>(ψBump (((2:O)^k)⁻¹ • ξ):V)) z:=by set M:O:=(2:O)^k;have c:0<M:=X;simp only[fIv,cSmd];have g:(∫ ξ:J,(fC ⟪ξ,z⟫_O:V)*(ψBump (M⁻¹ • ξ):V))=(M^3:O) • ∫ a:J,(fC ⟪a,M • z⟫_O:V)*(ψBump a:V):=(by have b:=mCS vl (λ a:J=>(fC ⟪a,M • z⟫_O:V)*(ψBump a:V)) M⁻¹;have d:|(M⁻¹^Module.finrank O J)⁻¹|=M^3:=(by have f:Module.finrank O J=3:=fEf;rw[f,inv_pow,inv_inv,aOP (by positivity:0<M^3)]);rw[d] at b;rw[← b];congr 1;ext ξ;have h:⟪M⁻¹ • ξ,M • z⟫_O=⟪ξ,z⟫_O:=(by rw[inner_smul_left,inner_smul_right];simp[c.ne']);rw[h]);rw[g,cRS];dsimp only[qV,vz];rw[congrFun (sFI ψSchwartz) (M • z),fIv];congr 1;refine iCA (B λ a=>?_);dsimp only;rw[cSmd,ψSchwartz_apply]
lemma vK (k:ℤ) (ξ:J):𝓕 (qV k) ξ=(ψBump (((2:O)^k)⁻¹ • ξ):V):=by have a:qV k=(FourierTransform.fourierInv (ψScaledS k):J->V):=(by ext z;rw[zs,congrFun (sFI (ψScaledS k)) z];rfl);rw[a,← congrFun (sFC (FourierTransform.fourierInv (ψScaledS k))) ξ];exact congrFun (congr_arg (λ g:SW J V=>(g:J->V)) ((FourierTransform.fourierCLE V (SW J V)).apply_symm_apply (ψScaledS k))) ξ
lemma zh (k:ℤ):Integrable (qV k) vl:=
 (vz.integrable.comp_smul (show ((2:O)^k)≠0 by positivity)).cM _
lemma qC (k:ℤ):Continuous (qV k):=
 H.mul (vz.cn.comp (continuous_const_smul _))
lemma w9 (k:ℤ):∃C > (0:O),∀z:J,‖qV k z‖<=C:=by obtain ⟨b,a⟩:=vz.decay' 0 0;refine ⟨((2:O)^k)^3*(max b 0+1),by positivity,λ z=>?_⟩;dsimp only[qV];rw[nM,cNR,rN X];refine Z ?_ X;have h1:‖(vz:J->V) (((2:O)^k) • z)‖<=b:=(by have h:=a (((2:O)^k) • z);rw[pow_zero,e,nIF0] at h;exact h);linarith[lML b 0]
def q8 (k:ℤ) (h:J->V) (x:J):V:=
 ∫ y:J,qV k (x-y)*h y
def qc (S:Finset ℤ) (h:J->V) (x:J):O:=
 √(∑ k∈S,‖q8 k h x‖^2)
lemma wY (k:ℤ) (h:SW J V) (x:J):q8 k (h:J->V) x=𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (h:J->V) ξ) x:=by have d:∀ξ:J,((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)=(ψBump (((2:O)^k)⁻¹ • ξ):V):=λ ξ=>(by dsimp only[ψBump];congr 3;rw[smul_smul,zpow_sub_one₀ (by norm_num:(2:O)≠0),mul_inv,inv_inv];ring_nf);simp_rw[d];dsimp only[q8];simp_rw[zs k,fIv];have a:Integrable (λ ξ:J=>(ψBump (((2:O)^k)⁻¹ • ξ):V)) vl:=(ψScaledS k).integrable;have g:Integrable (uncurry λ y ξ:J=>(fC ⟪ξ,x-y⟫_O • (ψBump (((2:O)^k)⁻¹ • ξ):V))*(h:J->V) y) (vl.prod vl):=(by have b:Continuous (λ p:J × J=>(fC ⟪p.2,x-p.1⟫_O • (ψBump (((2:O)^k)⁻¹ • p.2):V))*(h:J->V) p.1):=((cfC.comp (cSnd.inner (H.sub cFst))).smul (cOR.comp (wuψBump.cn.comp ((continuous_const_smul _).comp cSnd)))).mul (h.cn.comp cFst);refine (h.integrable.norm.mul_prod a.norm).mono' b.aM (B λ ⟨y,ξ⟩=>?_);simp only[uncurry,cSmd,nM];rw[Circle.norm_coe,e,mK]);have f:∀y:J,(∫ ξ:J,fC ⟪ξ,x-y⟫_O • (ψBump (((2:O)^k)⁻¹ • ξ):V))*(h:J->V) y=∫ ξ:J,(fC ⟪ξ,x-y⟫_O • (ψBump (((2:O)^k)⁻¹ • ξ):V))*(h:J->V) y:=λ y=>(integral_mul_const _ _).symm;simp_rw[f];rw[integral_integral_swap g];refine iCA (B λ ξ=>?_);dsimp only;rw[rFe,cSmd,← iCM,← iCM];refine iCA (B λ y=>?_);dsimp only;simp only[cSmd];have c:(fC ⟪ξ,x-y⟫_O:V)=(fC ⟪ξ,x⟫_O:V)*(fC (-⟪y,ξ⟫_O):V):=(by rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y ξ];push_cast;ring);rw[c];ring
lemma vL {k:ℤ} {f g:J->V} (hf:Integrable f vl) (hg:Integrable g vl) (x:J):q8 k (λ y=>f y+g y) x=q8 k f x+q8 k g x:=by
 dsimp only[q8];obtain ⟨C,_,b⟩:=w9 k;have a:∀h:J->V,Integrable h vl->Integrable (λ y=>qV k (x-y)*h y) vl:=λ h hh=>(hh.norm.cM C).mono' (((qC k).comp (H.sub cId)).aM.mul hh.aM) (B λ y=>by rw[nM];exact F (b _) (P _))
 rw[← iAd (a f hf) (a g hg)];refine iCA (B λ y=>by dsimp only;ring)
lemma zc (S:Finset ℤ) {f g:J->V} (hf:Integrable f vl) (hg:Integrable g vl) (x:J):qc S (λ y=>f y+g y) x<=qc S f x+qc S g x:=by
 dsimp only[qc];have d:∑ k∈S,‖q8 k (λ y=>f y+g y) x‖^2<=(√(∑ k∈S,‖q8 k f x‖^2)+√(∑ k∈S,‖q8 k g x‖^2))^2:=by
  have h:∀k∈S,‖q8 k (λ y=>f y+g y) x‖^2<=‖q8 k f x‖^2+2*(‖q8 k f x‖*‖q8 k g x‖)+‖q8 k g x‖^2:=λ k _=>(by rw[vL hf hg x];have m:=nA (q8 k f x) (q8 k g x);nlinarith only[m,P (q8 k f x+q8 k g x),P (q8 k f x),P (q8 k g x)]);have b:∑ k∈S,‖q8 k f x‖*‖q8 k g x‖<=√(∑ k∈S,‖q8 k f x‖^2)*√(∑ k∈S,‖q8 k g x‖^2):=(by have a:(∑ k∈S,‖q8 k f x‖*‖q8 k g x‖)^2<=(∑ k∈S,‖q8 k f x‖^2)*(∑ k∈S,‖q8 k g x‖^2):=Finset.sum_mul_sq_le_sq_mul_sq S (λ k=>‖q8 k f x‖) (λ k=>‖q8 k g x‖);have c:=rSqL a;rwa[rSqS (fSN λ _ _=>mN (P _) (P _)),rSqM (fSN λ _ _=>Q _)] at c)
  calc
   ∑ k∈S,‖q8 k (λ y=>f y+g y) x‖^2
    <=∑ k∈S,(‖q8 k f x‖^2+2*(‖q8 k f x‖*‖q8 k g x‖)+‖q8 k g x‖^2):=fSL h
   _=(∑ k∈S,‖q8 k f x‖^2)+2*(∑ k∈S,‖q8 k f x‖*‖q8 k g x‖)+(∑ k∈S,‖q8 k g x‖^2):=(by rw[fSA,fSA,fMS])
   _<=(∑ k∈S,‖q8 k f x‖^2)+2*(√(∑ k∈S,‖q8 k f x‖^2)*√(∑ k∈S,‖q8 k g x‖^2))+(∑ k∈S,‖q8 k g x‖^2):=by linarith only[b]
   _=(√(∑ k∈S,‖q8 k f x‖^2)+√(∑ k∈S,‖q8 k g x‖^2))^2:=(by rw[add_sq,Real.sq_sqrt (fSN λ _ _=>Q _),Real.sq_sqrt (fSN λ _ _=>Q _)];ring)
 exact (rSqL d).trans_eq (rSqS (aNN (rSqN _) (rSqN _)))
lemma zT {ι:Type*} (T:Finset ι) (S:Finset ℤ) {f:ι->J->V} (hf:∀i∈T,Integrable (f i) vl) (x:J):qc S (λ y=>∑ i∈T,f i y) x<=∑ i∈T,qc S (f i) x:=by
 classical
 induction T using Finset.induction with
 | empty=>
  simp only[Finset.sum_empty,qc,q8,C,integral_zero,nZ,zero_pow (by norm_num:2≠0),Finset.sum_const_zero,Real.sqrt_zero,L]
 | @insert a s ha ih=>
  have c:Integrable (f a) vl:=hf a (Finset.mem_insert_self a s);have d:Integrable (λ y=>∑ i∈s,f i y) vl:=iFS s λ i hi=>hf i (Finset.mem_insert_of_mem hi);have b:(λ y=>∑ i∈insert a s,f i y)=λ y=>f a y+∑ i∈s,f i y:=(by ext y;exact Finset.sum_insert ha);rw[b,Finset.sum_insert ha];exact (zc S c d x).trans (aLL L (ih λ i hi=>hf i (Finset.mem_insert_of_mem hi)))
lemma ws {k:ℤ} {h:J->V} (hh:Integrable h vl):ASM (q8 k h) vl:=
 (((qC k).comp (cFst.sub cSnd)).aM.mul hh.aM.comp_snd).integral_prod_right'
lemma qT (S:Finset ℤ) {h:J->V} (hh:Integrable h vl):ASM (qc S h) vl:=by have b:ASM (λ x:J=>∑ k∈S,‖q8 k h x‖^2) vl:=(by have a:=Finset.aestronglyMeasurable_sum S (f:=λ k (x:J)=>‖q8 k h x‖^2) λ k _=>(ws hh).norm.pow 2;exact a.congr (B λ x=>by simp));exact Real.continuous_sqrt.comp_aestronglyMeasurable b
lemma vd (S:Finset ℤ) {f:ℤ->J->V} (hf65:∀k∈S,Integrable (λ x:J=>‖f k x‖^(6/5:O)) vl) (hsq:Integrable (λ x:J=>(∑ k∈S,‖f k x‖^2)^(3/5:O)) vl):∑ k∈S,(∫ x:J,‖f k x‖^(6/5:O))^(5/3:O)<=(∫ x:J,(∑ k∈S,‖f k x‖^2)^(3/5:O))^(5/3:O):=by
 let a:ℤ->O:=λ k=>(∫ x:J,‖f k x‖^(6/5:O))^(5/6:O);have q:∀k,0<=a k:=λ k=>G (Y λ _=>G (P _) _) _;set A:O:=∑ k∈S,a k^2;have u:A=∑ k∈S,(∫ x:J,‖f k x‖^(6/5:O))^(5/3:O):=(by refine fSC rfl λ k _=>?_;dsimp only[a];rw[← rRN _ 2,← rRM (Y λ _=>G (P _) _)];congr 1;norm_num);rw[← u];have p:0<=A:=fSN λ _ _=>Q _;rcases eq_or_lt_of_le p with m | b
 ·rw[← m];exact G (Y λ _=>G (fSN λ _ _=>Q _) _) _
 ·have y:A=∫ x:J,∑ k∈S,a k^(4/5:O)*‖f k x‖^(6/5:O):=by
   rw[intFS S λ k hk=>(hf65 k hk).cM (a k^(4/5:O))];refine fSC rfl λ k _=>?_;rw[iCM];dsimp only[a];set I:=∫ x:J,‖f k x‖^(6/5:O);have h:0<=I:=Y λ _=>G (P _) _
   by_cases hI0:I=0
   ·rw[hI0,rZR U,zero_pow U,C]
   ·have v:0<I:=lLN h (Ne.symm hI0)
    rw[← rRN (I ^(5/6:O)) 2,← rRM h,← rRM h]
    conv_rhs=>rhs;rw[← rP1 I]
    rw[← rPA v];congr 1;norm_num
  have d:∀x:J,∑ k∈S,a k^(4/5:O)*‖f k x‖^(6/5:O)<=A^(2/5:O)*(∑ k∈S,‖f k x‖^2)^(3/5:O):=λ x=>by
   have w:Real.HolderConjugate (5/2:O) (5/3:O):=(by constructor <;> norm_num);have r:=Real.inner_le_Lp_mul_Lq S (λ k=>a k^(4/5:O)) (λ k=>‖f k x‖^(6/5:O)) w;refine r.trans_eq ?_;congr 1
   ·rw[show (1:O)/(5/2:O)=2/5 by norm_num];congr 1
    refine fSC rfl λ k _=>?_;rw[aON (G (q k) _),← rRM (q k),
     show (4/5:O)*(5/2:O)=(2:ℕ) by norm_num,rRN]
   ·rw[show (1:O)/(5/3:O)=3/5 by norm_num];congr 1
    refine fSC rfl λ k _=>?_;rw[aON (G (P _) _),← rRM (P _),
     show (6/5:O)*(5/3:O)=(2:ℕ) by norm_num,rRN]
  have g:A<=A^(2/5:O)*∫ x:J,(∑ k∈S,‖f k x‖^2)^(3/5:O):=by
   calc
    A=∫ x:J,∑ k∈S,a k^(4/5:O)*‖f k x‖^(6/5:O):=y
    _<=∫ x:J,A^(2/5:O)*(∑ k∈S,‖f k x‖^2)^(3/5:O):=iMo (iFS S λ k hk=>(hf65 k hk).cM _) (hsq.cM _) d
    _=A^(2/5:O)*∫ x:J,(∑ k∈S,‖f k x‖^2)^(3/5:O):=iCM _ _
  have n:A^(3/5:O)<=∫ x:J,(∑ k∈S,‖f k x‖^2)^(3/5:O):=(by have s:A^(2/5:O)*A^(3/5:O)=A:=(by rw[← rPA b];norm_num);have c:A^(2/5:O)*A^(3/5:O)<=A^(2/5:O)*∫ x:J,(∑ k∈S,‖f k x‖^2)^(3/5:O):=s.symm ▸ g;exact le_of_mul_le_mul_left c (Real.rpow_pos_of_pos b _));have t:=rLP (G p _) n (by norm_num:(0:O)<=5/3);rwa[← rRM p,show (3/5:O)*(5/3:O)=1 by norm_num,rP1] at t
lemma zt {k:ℤ} {h:J->V} (hh1:Integrable h vl):Integrable (q8 k h) vl/\MemLp (q8 k h) 2 vl/\∀ξ:J,𝓕 (q8 k h) ξ=(ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 h ξ:=by
 have a:=zh k;have b:=ws (k:=k) hh1;have v:∫⁻ x:J,‖q8 k h x‖ₑ<=(∫⁻ z:J,‖qV k z‖ₑ)*(∫⁻ y:J,‖h y‖ₑ):=by
  calc
   ∫⁻ x:J,‖q8 k h x‖ₑ
    <=∫⁻ x:J,∫⁻ y:J,‖qV k (x-y)‖ₑ*‖h y‖ₑ:=lM λ x=>(enorm_integral_le_lintegral_enorm _).trans (lM λ y=>by rw[enorm_mul])
   _=∫⁻ y:J,∫⁻ x:J,‖qV k (x-y)‖ₑ*‖h y‖ₑ:=lSwp (((qC k).comp (cFst.sub cSnd)).aM.enorm.mul hh1.aM.enorm.comp_snd)
   _=∫⁻ y:J,(∫⁻ z:J,‖qV k z‖ₑ)*‖h y‖ₑ:=lC λ y=>by
     have m:Msb (λ x:J=>‖qV k (x-y)‖ₑ):=((qC k).comp (cId.sub H)).mB.enorm
     rw[lintegral_mul_const _ m,lintegral_sub_right_eq_self (λ z=>‖qV k z‖ₑ) y]
   _=(∫⁻ z:J,‖qV k z‖ₑ)*(∫⁻ y:J,‖h y‖ₑ):=lCM _ _ a.hasFiniteIntegral.ne
 have d:Integrable (q8 k h) vl:=⟨b,v.trans_lt (ENNReal.mul_lt_top a.hasFiniteIntegral hh1.hasFiniteIntegral)⟩;obtain ⟨f,_,q⟩:=w9 k;have N:∀x:J,‖q8 k h x‖<=f*∫ y:J,‖h y‖:=λ x=>by
  calc
   ‖∫ y:J,qV k (x-y)*h y‖
    <=∫ y:J,‖qV k (x-y)*h y‖:=nIL _
   _<=∫ y:J,f*‖h y‖:=iMN (B λ _=>P _) (hh1.norm.cM f) (B λ y=>by dsimp only;rw[nM];exact F (q _) (P _))
   _=f*∫ y:J,‖h y‖:=iCM _ _
 have t:Integrable (λ x:J=>‖q8 k h x‖^2) vl:=(d.norm.cM (f*∫ y:J,‖h y‖)).mono' (b.norm.pow 2) (B λ x=>by
  rw[rN (Q _),sq];exact F (N x) (P _))
 have p:MemLp (q8 k h) 2 vl:=by
  refine ⟨b,?_⟩;rw[eLpR U U];simp only[eTN];refine ENNReal.rpow_lt_top_of_nonneg U ?_;have c:(∫⁻ x:J,‖q8 k h x‖ₑ^(2:O))=∫⁻ x:J,eR (‖q8 k h x‖^2):=lC λ x=>by rw[← eRN,eRp (P _) U,rP2]
  rw[c,← eFi t (B λ _=>Q _)];exact eNt
 refine ⟨d,p,λ ξ=>?_⟩;rw[rFe];have w:Integrable (uncurry λ x y:J=>fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y)) (vl.prod vl):=by
  have r:ASM (uncurry λ x y:J=>fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y)) (vl.prod vl):=((cfC.comp (cFst.inner H).neg).aM.smul (((qC k).comp (cFst.sub cSnd)).aM.mul hh1.aM.comp_snd));refine ⟨r,?_⟩;rw[hasFiniteIntegral_iff_enorm,lintegral_prod _ r.enorm];have n:(∫⁻ x:J,∫⁻ y:J,‖fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y)‖ₑ)<=(∫⁻ z:J,‖qV k z‖ₑ)*(∫⁻ y:J,‖h y‖ₑ):=by
   have c:∀x y:J,‖fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y)‖ₑ=‖qV k (x-y)‖ₑ*‖h y‖ₑ:=λ x y=>(by rw[cSmd,enorm_mul,enorm_mul,← eRN,Circle.norm_coe,eR1,e]);simp_rw[c];rw[lSwp (((qC k).comp (cFst.sub cSnd)).aM.enorm.mul hh1.aM.enorm.comp_snd)];refine le_of_eq ?_
   calc
    ∫⁻ y:J,∫⁻ x:J,‖qV k (x-y)‖ₑ*‖h y‖ₑ
     =∫⁻ y:J,(∫⁻ z:J,‖qV k z‖ₑ)*‖h y‖ₑ:=lC λ y=>by
      have m:Msb (λ x:J=>‖qV k (x-y)‖ₑ):=((qC k).comp (cId.sub H)).mB.enorm
      rw[lintegral_mul_const _ m,lintegral_sub_right_eq_self (λ z=>‖qV k z‖ₑ) y]
    _=(∫⁻ z:J,‖qV k z‖ₑ)*∫⁻ y:J,‖h y‖ₑ:=lCM _ _ a.hasFiniteIntegral.ne
  exact n.trans_lt (ENNReal.mul_lt_top a.hasFiniteIntegral hh1.hasFiniteIntegral)
 have M:∀x:J,fC (-⟪x,ξ⟫_O) • q8 k h x=∫ y:J,fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y):=λ x=>(by dsimp only[q8];rw[cSmd,← iCM];refine iCA (B λ y=>by dsimp only;simp only[cSmd]));simp_rw[M];rw[integral_integral_swap w,← vK k ξ,rFe,rFe,← iCM];refine iCA (B λ y=>?_);dsimp only;have g:=integral_sub_right_eq_self (μ:=(vl:Measure J)) (λ z:J=>fC (-⟪z+y,ξ⟫_O) • (qV k z*h y)) y;have s:∫ x:J,fC (-⟪x,ξ⟫_O) • (qV k (x-y)*h y)=∫ z:J,fC (-⟪z+y,ξ⟫_O) • (qV k z*h y):=(by rw[← g];refine iCA (B λ x=>by dsimp only;rw[sub_add_cancel]));rw[s,← integral_mul_const];refine iCA (B λ z=>?_);dsimp only;simp only[cSmd];have u:(fC (-⟪z+y,ξ⟫_O):V)=(fC (-⟪z,ξ⟫_O):V)*(fC (-⟪y,ξ⟫_O):V):=(by rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_add_left];push_cast;ring);rw[u];ring
lemma zL (hfourierL2:∀{f:J->V},Integrable f vl->(hf2:MemLp f 2 vl)->((FT (hf2.toLp f):L2R3):J->V)=ᵐ[vl] 𝓕 f) (S:Finset ℤ) {h:J->V} (hh1:Integrable h vl) (hh2:MemLp h 2 vl):Integrable (λ x:J=>qc S h x^2) vl/\∫ x:J,qc S h x^2<=2*∫ x:J,‖h x‖^2:=by
 have s:∀{f:J->V} (hf:MemLp f 2 vl),‖hf.toLp f‖^2=∫ x:J,‖f x‖^2:=λ {f} hf=>by
  have q:eLpNorm (hf.toLp f:J->V) 2 vl=(∫⁻ x:J,eR (‖f x‖^2))^(1/2:O):=(by rw[eCA hf.cL,eLpR U U];simp only[eTN];congr 1;refine lC λ x=>(by rw[← eRN,eRp (P _) U,rP2]));rw[lpN,← ENNReal.toReal_pow,q,← eRnc,← eRM',
   show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
   ← eFi hf.norm.integrable_sq (B λ _=>Q _),
   toR (Y λ _=>Q _)]
 have d:∀{f:J->V} (hf1:Integrable f vl) (hf2:MemLp f 2 vl),Integrable (λ a:J=>‖𝓕 f a‖^2) vl/\∫ x:J,‖f x‖^2=∫ a:J,‖𝓕 f a‖^2:=λ {f} hf1 hf2=>(by have g:=hfourierL2 hf1 hf2;have m:MemLp (𝓕 f) 2 vl:=(lpM _).ae_eq g;refine ⟨m.norm.integrable_sq,?_⟩;rw[← s hf2,← (FT).norm_map (hf2.toLp f)];have p:FT (hf2.toLp f)=m.toLp (𝓕 f):=(by apply Lp.ext;exact g.trans m.cL.symm);rw[p,s m]);have u:(λ x:J=>qc S h x^2)=λ x=>∑ k∈S,‖q8 k h x‖^2:=(by ext x;exact Real.sq_sqrt (fSN λ _ _=>Q _));have t:∀k∈S,Integrable (λ x:J=>‖q8 k h x‖^2) vl:=λ k _=>(zt hh1).2.1.norm.integrable_sq;have y:Integrable (λ x:J=>qc S h x^2) vl:=(by rw[u];exact iFS S t);refine ⟨y,?_⟩;rw[u,intFS S t];have c:=d hh1 hh2;have w:∀k∈S,∫ x:J,‖q8 k h x‖^2=∫ a:J,ψBump (((2:O)^k)⁻¹ • a)^2*‖𝓕 h a‖^2:=λ k _=>(by obtain ⟨r,q,v⟩:=zt (k:=k) hh1;rw[(d r q).2];refine iCA (B λ a=>?_);dsimp only;rw[v a,nM,mPw,cNR,rN (ψBump_nonneg _)]);rw[fSC rfl w];have b:∀k∈S,Integrable (λ a:J=>ψBump (((2:O)^k)⁻¹ • a)^2*‖𝓕 h a‖^2) vl:=λ k _=>c.1.mono' (((wuψBump.cn.comp (continuous_const_smul _)).pow 2).aM.mul c.1.aM) (B λ a=>by
  rw[rN X];have r:ψBump (((2:O)^k)⁻¹ • a)^2<=1:=(by have z:=ψBump_nonneg (((2:O)^k)⁻¹ • a);have n:=ψBump_le_one (((2:O)^k)⁻¹ • a);nlinarith only[z,n]);exact mL1L (Q _) r)
 rw[← intFS S b,c.2,← iCM];refine iMo (iFS S b) (c.1.cM 2) λ a=>?_;rw[← fSm];exact F (vRψBump_sq_le S a) (Q _)
lemma vn:∃C_K > (0:O),∀z:J,‖fderiv O (vz:J->V) z‖<=C_K/(1+‖z‖)^5:=by
 obtain ⟨d,b⟩:=vz.decay' 0 1;obtain ⟨c,a⟩:=vz.decay' 5 1;set C_K:O:=32*(max d 0+max c 0+1);refine ⟨C_K,by positivity,λ z=>?_⟩;have p:‖fderiv O (vz:J->V) z‖<=max d 0:=(by have h:=b z;rw[pow_zero,e,norm_iteratedFDeriv_one] at h;exact h.trans (lML _ _));have m:‖z‖^5*‖fderiv O (vz:J->V) z‖<=max c 0:=(by have h:=a z;rw[norm_iteratedFDeriv_one] at h;exact h.trans (lML _ _));rw[lDI X];have n:(1+‖z‖)^5<=32*(1+‖z‖^5):=by
  rcases le_total ‖z‖ 1 with g | k
  ·have f:(1+‖z‖)^5<=2^5:=pLP X K 5
   have h2:0<=‖z‖^5:=X;linarith[show (2:O)^5=32 by norm_num]
  ·have f:(1+‖z‖)^5<=(2*‖z‖)^5:=pLP X K 5
   rw[mPw,show (2:O)^5=32 by norm_num] at f
   linarith
 calc
  ‖fderiv O (vz:J->V) z‖*(1+‖z‖)^5
   <=‖fderiv O (vz:J->V) z‖*(32*(1+‖z‖^5)):=Z n (P _)
  _=32*(‖fderiv O (vz:J->V) z‖+‖z‖^5*‖fderiv O (vz:J->V) z‖):=A
  _<=32*(max d 0+max c 0):=by linarith only[p,m]
  _<=C_K:=by dsimp only[C_K];linarith
lemma v6 {C_K:O} (hCK:0<C_K) (hdec:∀z:J,‖fderiv O (vz:J->V) z‖<=C_K/(1+‖z‖)^5) (S:Finset ℤ) {x y:J} (hy:0<‖y‖) (hxy:2*‖y‖<=‖x‖):√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)<=32*C_K*‖y‖/‖x‖^4:=by
 have h9:0<‖x‖:=K;set r:O:=‖x‖/2;have u:0<r:=X;have hg:∀k:ℤ,‖qV k (x-y)-qV k x‖<=C_K*((2:O)^k)^4*‖y‖/(1+(2:O)^k*r)^5:=λ k=>by
  set M:O:=(2:O)^k;have hM:0<M:=X;have h8:‖(vz:J->V) (M • (x-y))-(vz:J->V) (M • x)‖<=(C_K/(1+M*r)^5)*‖M • (x-y)-M • x‖:=by
   have hi:Convex O (segment O (M • x) (M • (x-y))):=convex_segment _ _;refine hi.norm_image_sub_le_of_norm_fderiv_le (λ z _=>(vz.smooth 1).differentiable U z) (λ z hz=>?_) (left_mem_segment O _ _) (right_mem_segment O _ _);obtain ⟨a,b,ha,v,d,rfl⟩:=hz;have p1:M*r<=‖a • (M • x)+b • (M • (x-y))‖:=by
    have hm:a • (M • x)+b • (M • (x-y))=M • (x-b • y):=by
     calc
      a • (M • x)+b • (M • (x-y))
       =M • (a • x)+M • (b • (x-y)):=by rw[smul_comm a M,smul_comm b M]
      _=M • (a • x+b • (x-y)):=(smul_add _ _ _).symm
      _=M • (x-b • y):=by congr 1;rw[smul_sub,← add_sub_assoc,← add_smul,d,one_smul]
    rw[hm,nU,rN hM.le];refine Z ?_ hM.le;have t:‖x‖-‖b • y‖<=‖x-b • y‖:=norm_sub_norm_le x (b • y);have s:‖b • y‖<=‖y‖:=by rw[nU,rN v];exact mL1L (P y) K
    dsimp only[r];linarith
   refine (hdec _).trans ?_;exact div_le_div_of_nonneg_left hCK.le X (pLP X K 5)
  dsimp only[qV];rw[← mul_sub,nM,cNR,rN X];have ht:‖M • (x-y)-M • x‖=M*‖y‖:=by rw[← smul_sub,show x-y-x=-y by abel,nU,norm_neg,rN hM.le]
  rw[ht] at h8
  calc
   M^3*‖(vz:J->V) (M • (x-y))-(vz:J->V) (M • x)‖
    <=M^3*((C_K/(1+M*r)^5)*(M*‖y‖)):=Z h8 X
   _=C_K*M^4*‖y‖/(1+M*r)^5:=A
 set c:ℤ:=Int.floor (Real.logb 2 (r⁻¹));have h5:(2:O)^c<=r⁻¹:=(by have:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) (Int.floor_le (Real.logb 2 (r⁻¹)));rwa[Real.rpow_intCast,Real.rpow_logb U U (inv_pos.mpr u)] at this);have h6:r⁻¹<(2:O)^(c+1):=by
  have:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 (r⁻¹)));rw[Real.rpow_logb U U (inv_pos.mpr u),← show ((c+1:ℤ):O)=(c:O)+1 by push_cast;ring,Real.rpow_intCast] at this
  exact this
 have h7:∀(q:O),0<=q->q<1->∀(T:Finset ℕ),∑ n∈T,q^n<=(1-q)⁻¹:=λ q hq0 hq1 T=>by
  obtain ⟨N,hN⟩:∃N:ℕ,T ⊆ Finset.range N:=⟨T.sup id+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
  calc
   ∑ n∈T,q^n<=∑ n∈Finset.range N,q^n:=fSLS hN λ _ _ _=>pNN hq0 _
   _=(1-q^N)/(1-q):=by rw[geom_sum_eq hq1.ne N,← neg_div_neg_eq];ring
   _<=1/(1-q):=dLD (by linarith[pNN hq0 N]) K
   _=(1-q)⁻¹:=one_div _
 set p:Finset ℤ:=S.filter (λ k=>k<=c);set m:Finset ℤ:=S.filter (λ k=>c<k);have h4:∀g:ℤ->O,∑ k∈S,g k=(∑ k∈p,g k)+(∑ k∈m,g k):=λ g=>(by have hh:Disjoint p m:=Finset.disjoint_filter.mpr λ _ _ t s=>not_lt.mpr t s;have hc:p ∪ m=S:=(by ext k;simp only[p,m,Finset.mem_union,Finset.mem_filter];constructor <;> [rintro (⟨h,_⟩ | ⟨h,_⟩);intro h];exact h;exact h;exact (le_or_gt k c).imp (λ h'=>⟨h,h'⟩) (λ h'=>⟨h,h'⟩));rw[← Finset.sum_union hh,hc]);have hx:∑ k∈p,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=2*r^(-8:ℤ):=by
  have hp:∀k∈p,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=((2:O)^c)^8*((2:O)^(-8:ℤ))^(c-k).toNat:=λ k hk=>by
   have hq:k<=c:=(fFm hk).2;have hf:1<=(1+(2:O)^k*r)^5:=one_le_pow₀ (by linarith[mN (by positivity:(0:O)<=(2:O)^k) u.le]);have t:((2:O)^k)^4/(1+(2:O)^k*r)^5<=((2:O)^k)^4:=div_le_self X hf;have s:(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=((2:O)^k)^8:=by
    calc
     _<=(((2:O)^k)^4)^2:=pLP X t 2
     _=((2:O)^k)^8:=A
   refine s.trans_eq ?_;have hl:k=c-((c-k).toNat:ℤ):=by omega
   conv_lhs=>rw[hl]
   rw[zpow_sub₀ (by norm_num:(2:O)≠0),div_pow,← zpow_natCast ((2:O)^(-8:ℤ)),← zpow_mul,div_eq_mul_inv,zpow_natCast,← pow_mul,
    show (c-k).toNat*8=8*(c-k).toNat by ring,
    show (-8:ℤ)*((c-k).toNat:ℤ)=-((8*(c-k).toNat:ℕ):ℤ) by push_cast;ring,
    zpow_neg,zpow_natCast]
  calc
   ∑ k∈p,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2
    <=∑ k∈p,((2:O)^c)^8*((2:O)^(-8:ℤ))^(c-k).toNat:=fSL hp
   _=((2:O)^c)^8*∑ k∈p,((2:O)^(-8:ℤ))^(c-k).toNat:=(fMS _ _ _).symm
   _<=((2:O)^c)^8*(1-(2:O)^(-8:ℤ))⁻¹:=by
     refine Z ?_ X
     have he:Set.InjOn (λ k:ℤ=>(c-k).toNat) (p:Set ℤ):=λ a ha b v d=>by
      have hv:a<=c:=(fFm ha).2
      have hu:b<=c:=(fFm v).2
      dsimp only at d;omega
     rw[← Finset.sum_image (f:=λ n:ℕ=>((2:O)^(-8:ℤ))^n) he]
     exact h7 ((2:O)^(-8:ℤ)) X U _
   _<=r^(-8:ℤ)*2:=by
     have hd:((2:O)^c)^8<=r^(-8:ℤ):=(by rw[zpow_neg,zpow_ofNat,← inv_pow];exact pLP X h5 8);have w:(1-(2:O)^(-8:ℤ))⁻¹<=2:=U
     exact mMM hd w X X
   _=2*r^(-8:ℤ):=A
 have hw:∑ k∈m,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=2*r^(-8:ℤ):=by
  have ho:∀k∈m,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=r^(-10:ℤ)*((2:O)^(c+1))^(-2:ℤ)*((2:O)^(-2:ℤ))^(k-(c+1)).toNat:=λ k hk=>by
   have hq:c+1<=k:=iA1 (fFm hk).2;have hf:((2:O)^k*r)^5<=(1+(2:O)^k*r)^5:=pLP X K 5;have t:((2:O)^k)^4/(1+(2:O)^k*r)^5<=((2:O)^k)^4/((2:O)^k*r)^5:=div_le_div_of_nonneg_left X X hf;have s:(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2<=r^(-10:ℤ)*((2:O)^k)^(-2:ℤ):=by
    calc
     _<=(((2:O)^k)^4/((2:O)^k*r)^5)^2:=pLP X t 2
     _=r^(-10:ℤ)*((2:O)^k)^(-2:ℤ):=by
       rw[zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat]
       have p0:(2:O)^k≠0:=X
       field_simp[u.ne',p0]
   refine s.trans_eq ?_;have hr:k=(c+1)+((k-(c+1)).toNat:ℤ):=by omega
   conv_lhs=>rw[hr]
   rw[zpow_add₀ (by norm_num:(2:O)≠0),mul_zpow,mAs];congr 2;rw[← zpow_natCast ((2:O)^(-2:ℤ)),← zpow_mul,← zpow_mul];congr 1;ring
  calc
   ∑ k∈m,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2
    <=∑ k∈m,(r^(-10:ℤ)*((2:O)^(c+1))^(-2:ℤ))*((2:O)^(-2:ℤ))^(k-(c+1)).toNat:=fSL ho
   _=(r^(-10:ℤ)*((2:O)^(c+1))^(-2:ℤ))*∑ k∈m,((2:O)^(-2:ℤ))^(k-(c+1)).toNat:=(fMS _ _ _).symm
   _<=(r^(-10:ℤ)*((2:O)^(c+1))^(-2:ℤ))*(1-(2:O)^(-2:ℤ))⁻¹:=by
     refine Z ?_ X
     have he:Set.InjOn (λ k:ℤ=>(k-(c+1)).toNat) (m:Set ℤ):=λ a ha b v d=>by
      have hv:c+1<=a:=iA1 (fFm ha).2
      have hu:c+1<=b:=iA1 (fFm v).2
      dsimp only at d;omega
     rw[← Finset.sum_image (f:=λ n:ℕ=>((2:O)^(-2:ℤ))^n) he]
     exact h7 ((2:O)^(-2:ℤ)) X U _
   _<=r^(-8:ℤ)*2:=by
     have hd:((2:O)^(c+1))^(-2:ℤ)<=r^2:=by
      rw[zpow_neg,zpow_ofNat,← inv_pow]
      have w:((2:O)^(c+1))⁻¹<=r:=(by rw[inv_le_comm₀ X u];exact h6.le);exact pLP X w 2
     have hs:r^(-10:ℤ)*((2:O)^(c+1))^(-2:ℤ)<=r^(-8:ℤ):=by
      calc
       _<=r^(-10:ℤ)*r^2:=Z hd X
       _=r^(-8:ℤ):=by rw[← zpow_ofNat r 2,← zpow_add₀ u.ne'];congr 1
     have w:(1-(2:O)^(-2:ℤ))⁻¹<=2:=U;exact mMM hs w X X
   _=2*r^(-8:ℤ):=A
 have hj:∑ k∈S,‖qV k (x-y)-qV k x‖^2<=(32*C_K*‖y‖/‖x‖^4)^2:=by
  calc
   ∑ k∈S,‖qV k (x-y)-qV k x‖^2
    <=∑ k∈S,(C_K*((2:O)^k)^4*‖y‖/(1+(2:O)^k*r)^5)^2:=fSL λ k _=>pLP (P _) (hg k) 2
   _=(C_K*‖y‖)^2*∑ k∈S,(((2:O)^k)^4/(1+(2:O)^k*r)^5)^2:=by rw[fMS];refine fSC rfl λ k _=>A
   _<=(C_K*‖y‖)^2*(4*r^(-8:ℤ)):=by
     refine Z ?_ (Q _)
     rw[h4];linarith only[hx,hw]
   _=(32*C_K*‖y‖/‖x‖^4)^2:=by dsimp only[r];rw[zpow_neg,zpow_ofNat];field_simp[h9.ne'];ring
 exact (rSqL hj).trans_eq (rSqS X)
def zM:J ≃ᵐ O × (O × O):=
 ((MeasurableEquiv.toLp 2 (W->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:W=>O) 0)).trans ((MeasurableEquiv.refl O).prodCongr (MeasurableEquiv.finTwoArrow))
lemma zP:MeasurePreserving zM (vl:Measure J) ((vl:Measure O).prod ((vl:Measure O).prod (vl:Measure O))):=
 ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (W)).trans (volume_preserving_piFinSuccAbove (λ _:W=>O) 0)).trans ((MeasurePreserving.id vl).prod (volume_preserving_finTwoArrow O))
lemma vw (a b:W->O) (hab:∀i,a i<=b i):vl {x:J | ∀i:W,a i<=x i/\x i<=b i}=eR ((b 0-a 0)*(b 1-a 1)*(b 2-a 2)):=by have c:{x:J | ∀i:W,a i<=x i/\x i<=b i}=zM ⁻¹' (Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2))):=(by ext x;simp only[mem_preimage,mem_prod,mem_Icc,Set.mem_ofPred_eq];exact ⟨λ h=>⟨h 0,h 1,h 2⟩,λ ⟨h0,h1,h2⟩ i=>by fin_cases i <;> assumption⟩);rw[c,zP.measure_preimage (mIcc.prod (mIcc.prod mIcc)).nullMeasurableSet,Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,← eRm (sub_nonneg.mpr (hab 1)),← eRm (sub_nonneg.mpr (hab 0))];congr 1;ring
lemma zg (a b:W->O) (hab:∀i,a i<=b i):vl {x:J | ∀i:W,a i<=x i/\x i<b i}=eR ((b 0-a 0)*(b 1-a 1)*(b 2-a 2)):=by have c:{x:J | ∀i:W,a i<=x i/\x i<b i}=zM ⁻¹' (Ico (a 0) (b 0) ×ˢ (Ico (a 1) (b 1) ×ˢ Ico (a 2) (b 2))):=(by ext x;simp only[mem_preimage,mem_prod,Set.mem_Ico,Set.mem_ofPred_eq];exact ⟨λ h=>⟨h 0,h 1,h 2⟩,λ ⟨h0,h1,h2⟩ i=>by fin_cases i <;> assumption⟩);rw[c,zP.measure_preimage (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet,Measure.prod_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,Real.volume_Ico,← eRm (sub_nonneg.mpr (hab 1)),← eRm (sub_nonneg.mpr (hab 0))];congr 1;ring
lemma zW:∃C_H > (0:O),∀(S:Finset ℤ) {y:J},0<‖y‖->∫⁻ x in {x:J | 2*‖y‖<=‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR C_H:=by
 obtain ⟨a,f,c⟩:=vn;refine ⟨2^11*a,by positivity,λ S y hy=>?_⟩;let A:ℕ->Set J:=λ m=>{x:J | (2:O)^m*(2*‖y‖)<=‖x‖/\‖x‖<(2:O)^(m+1)*(2*‖y‖)};have v:{x:J | 2*‖y‖<=‖x‖} ⊆ ⋃ m:ℕ,A m:=λ x hx=>by
  have q:1<=‖x‖/(2*‖y‖):=(by rw[one_le_div X];exact hx);set m:ℕ:=Nat.floor (Real.logb 2 (‖x‖/(2*‖y‖)));have w:0<=Real.logb 2 (‖x‖/(2*‖y‖)):=Real.logb_nonneg U q;refine Set.mem_iUnion.mpr ⟨m,?_,?_⟩
  ·have b:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:O)<=2) (Nat.floor_le w)
   rw[rRN,Real.rpow_logb U U X] at b;exact (lDI X).mp b
  ·have b:=Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Nat.lt_floor_add_one (Real.logb 2 (‖x‖/(2*‖y‖))))
   rw[Real.rpow_logb U U X,← show ((m+1:ℕ):O)=(m:O)+1 by push_cast;ring,rRN] at b
   exact (div_lt_iff₀ X).mp b
 have u:∀m:ℕ,∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR (2^10*a*((1/2:O)^m)):=λ m=>by
  have hR:0<(2:O)^(m+1)*(2*‖y‖):=X;have s:vl (A m)<=eR ((2*((2:O)^(m+1)*(2*‖y‖)))^3):=(by set R:O:=(2:O)^(m+1)*(2*‖y‖);have r:A m ⊆ {x:J | ∀i:W,-R<=x i/\x i<=R}:=λ x hx i=>(by have p:|x i|<=‖x‖:=(by simpa only[rNA] using pNL x i);exact abs_le.mp (p.trans hx.2.le));refine (measure_mono r).trans_eq ?_;rw[vw (λ _=>-R) (λ _=>R) (λ _=>K)];congr 1;ring);have t:MsS (A m):=(mLe mC cN.mB).inter (mLt cN.mB mC);have d:∀x∈A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR (32*a*‖y‖/((2:O)^m*(2*‖y‖))^4):=λ x hx=>by
   have g:2*‖y‖<=‖x‖:=le_trans (by
    have b:(1:O)<=(2:O)^m:=one_le_pow₀ U;nlinarith only[b,hy]) hx.1
   refine eRl ((v6 f c S hy g).trans ?_);exact div_le_div_of_nonneg_left X X (pLP X hx.1 4)
  calc
   ∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))
    <=∫⁻ _x in A m,eR (32*a*‖y‖/((2:O)^m*(2*‖y‖))^4):=sLM t d
   _=eR (32*a*‖y‖/((2:O)^m*(2*‖y‖))^4)*vl (A m):=setLIntegral_const (A m) _
   _<=eR (32*a*‖y‖/((2:O)^m*(2*‖y‖))^4)*eR ((2*((2:O)^(m+1)*(2*‖y‖)))^3):=mM' L s
   _=eR (2^10*a*((1/2:O)^m)):=by
     rw[← eRm X]
     congr 1
     rw[pow_succ,one_div,inv_pow]
     have h:(2:O)^m≠0:=X
     field_simp[hy.ne',h];ring
 calc
  ∫⁻ x in {x:J | 2*‖y‖<=‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))
   <=∫⁻ x in ⋃ m:ℕ,A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)):=lintegral_mono_set v
  _<=∑' m:ℕ,∫⁻ x in A m,eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2)):=lintegral_iUnion_le A _
  _<=∑' m:ℕ,eR (2^10*a*((1/2:O)^m)):=ENNReal.tsum_le_tsum u
  _=eR (2^11*a):=by
    have n:Summable (λ m:ℕ=>2^10*a*((1/2:O)^m)):=(summable_geometric_of_lt_one U U).mul_left _
    rw[← ENNReal.ofReal_tsum_of_nonneg (λ _=>X) n,tsum_mul_left,tsum_geometric_of_lt_one U U]
    congr 1;norm_num;ring
def qo (m:ℤ) (z:W->ℤ):Set J:=
 {x:J | ∀i:W,(z i:O)*(2:O)^m<=x i/\x i<((z i+1:ℤ):O)*(2:O)^m}
def w7 (m:ℤ) (z:W->ℤ):J:=
 WithLp.toLp 2 (λ i:W=>((z i:O)+1/2)*(2:O)^m)
def zK (m:ℤ) (z:W->ℤ):Set J:=
 {x:J | ∀i:W,((z i:O)-3/2)*(2:O)^m<=x i/\x i<((z i:O)+5/2)*(2:O)^m}
def vv (z:W->ℤ):W->ℤ:=λ i=>z i/2
def wM:ℕ->(W->ℤ)->(W->ℤ) | 0,z=>z | k+1,z=>vv (wM k z)
lemma vO (a b:ℕ) (z:W->ℤ):wM (a+b) z=wM a (wM b z):=by
 induction a with
 | zero=>simp[wM]
 | succ a ih=>
  rw[Nat.succ_add,wM,wM,ih]
lemma qk (m:ℤ) (z:W->ℤ):MsS (qo m z):=by have h:qo m z=⋂ i:W,{x:J | (z i:O)*(2:O)^m<=x i/\x i<((z i+1:ℤ):O)*(2:O)^m}:=(by ext x;simp[qo]);rw[h];refine MeasurableSet.iInter λ i=>?_;have a:Continuous (λ x:J=>x i):=(EuclideanSpace.proj i).cn;exact (mLe mC a.mB).inter (mLt a.mB mC)
lemma wG (m:ℤ) (z:W->ℤ):MsS (zK m z):=by have h:zK m z=⋂ i:W,{x:J | ((z i:O)-3/2)*(2:O)^m<=x i/\x i<((z i:O)+5/2)*(2:O)^m}:=(by ext x;simp[zK]);rw[h];refine MeasurableSet.iInter λ i=>?_;have a:Continuous (λ x:J=>x i):=(EuclideanSpace.proj i).cn;exact (mLe mC a.mB).inter (mLt a.mB mC)
lemma qL (m:ℤ) (z:W->ℤ):vl (qo m z)=eR (((2:O)^m)^3):=by
 have a:∀i:W,(z i:O)*(2:O)^m<=((z i+1:ℤ):O)*(2:O)^m:=λ i=>(by push_cast;linarith[show (0:O)<(2:O)^m by positivity])
 rw[qo,zg _ _ a];congr 1;push_cast;ring
lemma vE (m:ℤ) (z:W->ℤ):vl (zK m z)=eR (64*((2:O)^m)^3):=by
 have a:∀i:W,((z i:O)-3/2)*(2:O)^m<=((z i:O)+5/2)*(2:O)^m:=λ i=>(by linarith[show (0:O)<(2:O)^m by positivity])
 rw[zK,zg _ _ a];congr 1;ring
lemma z3 (m:ℤ) (z:W->ℤ):qo m z ⊆ qo (m+1) (vv z):=λ x hx i=>by
 obtain ⟨d,f⟩:=hx i;have b:(0:O)<(2:O)^m:=X;have k:(2:O)^(m+1)=2*(2:O)^m:=by rw[zpow_add₀ (by norm_num:(2:O)≠0),zpow_one];ring
 have h:(2*(z i/2):ℤ)<=z i:=(by omega);have g:z i+1<=2*(z i/2+1):=(by omega);have c:((2*(z i/2):ℤ):O)<=(z i:O):=Int.cast_le.mpr h;have a:((z i+1:ℤ):O)<=((2*(z i/2+1):ℤ):O):=Int.cast_le.mpr g;dsimp only[vv];rw[k];constructor
 ·have:((z i/2:ℤ):O)*(2*(2:O)^m)<=(z i:O)*(2:O)^m:=by
   push_cast at c;nlinarith only[c,b]
  linarith
 ·have:((z i+1:ℤ):O)*(2:O)^m<=((z i/2+1:ℤ):O)*(2*(2:O)^m):=by
   push_cast at a ⊢;nlinarith only[a,b]
  linarith
lemma zq (m:ℤ) (k:ℕ) (z:W->ℤ):qo m z ⊆ qo (m+k) (wM k z):=by
 induction k with
 | zero=>simp[wM]
 | succ k ih=>
  have a:=z3 (m+k) (wM k z);rw[show m+(k:ℤ)+1=m+((k+1:ℕ):ℤ) by push_cast;ring] at a
  exact ih.trans a
lemma qI {m:ℤ} {z₁ z₂:W->ℤ} (hne:z₁≠z₂):Disjoint (qo m z₁) (qo m z₂):=by
 rw[disjoint_left];intro x b a;apply hne;funext i;obtain ⟨d,g⟩:=b i;obtain ⟨c,f⟩:=a i;have h:(0:O)<(2:O)^m:=X;have p:(z₁ i:O)<((z₂ i+1:ℤ):O):=by nlinarith only[d,f,h]
 have q:(z₂ i:O)<((z₁ i+1:ℤ):O):=(by nlinarith only[c,g,h]);have n:z₁ i<z₂ i+1:=Int.cast_lt.mp p;have k:z₂ i<z₁ i+1:=Int.cast_lt.mp q;omega
lemma wC {m:ℤ} {k₁ k₂:ℕ} (hle:k₁<=k₂) {z₁ z₂:W->ℤ} (hne:wM (k₂-k₁) z₁≠z₂):Disjoint (qo (m+k₁) z₁) (qo (m+k₂) z₂):=by
 have a:qo (m+k₁) z₁ ⊆ qo (m+k₂) (wM (k₂-k₁) z₁):=(by have h:=zq (m+k₁) (k₂-k₁) z₁;rwa[show m+(k₁:ℤ)+((k₂-k₁:ℕ):ℤ)=m+(k₂:ℤ) by omega] at h)
 exact (qI hne).mono_left a
lemma qY {m:ℤ} {z:W->ℤ} {y:J} (hy:y∈qo m z):‖y-w7 m z‖<=(2:O)^m:=by
 have b:(0:O)<(2:O)^m:=X;have f:∀i:W,|(y-w7 m z) i|<=(1/2)*(2:O)^m:=λ i=>(by obtain ⟨d,a⟩:=hy i;change |y i-((z i:O)+1/2)*(2:O)^m|<=_;push_cast at a;rw[abs_le];constructor <;> linarith);have c:‖y-w7 m z‖^2<=((2:O)^m)^2:=by
  rw[EuclideanSpace.norm_eq,Real.sq_sqrt (fSN λ _ _=>Q _)]
  calc
   ∑ i:W,‖(y-w7 m z) i‖^2
    <=∑ _i:W,((1/2)*(2:O)^m)^2:=fSL λ i _=>(by rw[rNA];exact pLP (abs_nonneg _) (f i) 2)
   _=3*((1/2)*(2:O)^m)^2:=by simp
   _<=((2:O)^m)^2:=by nlinarith[Q ((2:O)^m)]
 nlinarith[P (y-w7 m z),b]
lemma zI {m:ℤ} {z:W->ℤ} {x:J} (hx:x∉zK m z):2*(2:O)^m<=‖x-w7 m z‖:=by
 have f:(0:O)<(2:O)^m:=X;simp only[zK,Set.mem_ofPred_eq,not_forall,not_and_or,not_le,not_lt] at hx;obtain ⟨i,d⟩:=hx;have a:2*(2:O)^m<=|(x-w7 m z) i|:=by
  change 2*(2:O)^m<=|x i-((z i:O)+1/2)*(2:O)^m|
  rcases d with c | b
  ·rw[abs_of_neg K];linarith
  ·rw[aON K];linarith
 exact a.trans (by simpa only[rNA] using pNL (x-w7 m z) i)
lemma zR (S:Finset ℤ) {Q:Set J} (hQm:MsS Q) {b:J->V} (hb1:Integrable b vl) (hsupp:∀y,y∉Q->b y=0) (hcancel:∫ y:J,b y=0) (c x:J):qc S b x<=∫ y in Q,√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=by
 let F:J->EuclideanSpace V S:=λ y=>WithLp.toLp 2 (λ k:S=>(qV k.1 (x-y)-qV k.1 (x-c))*b y);have w:Integrable F vl:=by
  have g:ASM F vl:=(by have r:F=λ y=>∑ k:S,((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:V):=(by ext y j;have p:=map_sum (EuclideanSpace.proj j:EuclideanSpace V S →L[V] V) (λ k:S=>((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:V)) Finset.univ;change (F y) j=(∑ k:S,((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:V)) j;change (F y) j=(EuclideanSpace.proj j) (∑ k:S,_);rw[p];simp only[F,EuclideanSpace.proj,PiLp.proj_apply,PiLp.smul_apply,sEM,PiLp.single_apply,mul_ite,mul_one,mZ,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]);rw[r];refine (Finset.aestronglyMeasurable_sum (Finset.univ:Finset S) (f:=λ (k:S) (y:J)=>((qV k.1 (x-y)-qV k.1 (x-c))*b y) • PiLp.single (2:ℝ≥0∞) k (1:V)) λ k _=>?_).congr (B λ y=>by simp);exact ((((qC k.1).comp (H.sub cId)).sub H).aM.mul hb1.aM).smul aestronglyMeasurable_const);have h:∃C ≥ (0:O),∀k:S,∀z:J,‖qV k.1 z‖<=C:=by
   classical
   choose m a d using λ k:S=>w9 k.1;refine ⟨∑ k:S,m k,fSN λ k _=>(a k).le,λ k z=>(d k z).trans (Finset.single_le_sum (λ j _=>(a j).le) (Finset.mem_univ k))⟩
  obtain ⟨C,q,n⟩:=h;refine (hb1.norm.cM (2*C*√S.card)).mono' g (B λ y=>?_);rw[EuclideanSpace.norm_eq]
  calc
   √(∑ k:S,‖(qV k.1 (x-y)-qV k.1 (x-c))*b y‖^2)
    <=√(∑ _k:S,(2*C*‖b y‖)^2):=rSqL (fSL λ k _=>by
     rw[nM]
     refine pLP X (mR ?_ (P _)) 2
     calc
      ‖qV k.1 (x-y)-qV k.1 (x-c)‖<=‖qV k.1 (x-y)‖+‖qV k.1 (x-c)‖:=nS _ _
      _<=C+C:=aLL (n k _) (n k _)
      _=2*C:=by ring)
   _=√((S.card:O)*(2*C*‖b y‖)^2):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
   _=2*C*√S.card*‖b y‖:=by rw[rSqM (Nat.cast_nonneg _),rSqS X];ring
 have v:∀k:S,(∫ y:J,F y) k=q8 k.1 b x:=λ k=>by
  have u:=ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj k:EuclideanSpace V S →L[V] V) w;change (EuclideanSpace.proj k) (∫ y:J,F y)=q8 k.1 b x;rw[← u];dsimp only[F,q8,EuclideanSpace.proj,PiLp.proj_apply];have T:Integrable (λ y:J=>qV k.1 (x-y)*b y) vl:=(by obtain ⟨m,a,d⟩:=w9 k.1;exact (hb1.norm.cM m).mono' (((qC k.1).comp (H.sub cId)).aM.mul hb1.aM) (B λ y=>by rw[nM];exact mR (d _) (P _)))
  have N:Integrable (λ y:J=>qV k.1 (x-c)*b y) vl:=hb1.cM _
  calc
   ∫ y:J,(qV k.1 (x-y)-qV k.1 (x-c))*b y
    =∫ y:J,(qV k.1 (x-y)*b y-qV k.1 (x-c)*b y):=iCA (B λ y=>sub_mul _ _ _)
   _=(∫ y:J,qV k.1 (x-y)*b y) - ∫ y:J,qV k.1 (x-c)*b y:=integral_sub T N
   _=(∫ y:J,qV k.1 (x-y)*b y)-qV k.1 (x-c)*∫ y:J,b y:=by rw[iCM]
   _=∫ y:J,qV k.1 (x-y)*b y:=by rw[hcancel,mZ,sub_zero]
 have M:qc S b x=‖∫ y:J,F y‖:=(by rw[qc,EuclideanSpace.norm_eq];congr 1;rw[← Finset.sum_attach S];exact fSC rfl λ k _=>by rw[v k]);have h0:∀y:J,‖F y‖=√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=λ y=>(by rw[EuclideanSpace.norm_eq];have t:∑ k:S,‖(qV k.1 (x-y)-qV k.1 (x-c))*b y‖^2=(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖^2:=(by rw[fSm,← Finset.sum_attach S];refine fSC rfl λ k _=>by rw[nM,mPw]);rw[t,rSqM (fSN λ _ _=>sN _),rSqS (P _)]);have s:∫ y:J,‖F y‖=∫ y in Q,√(∑ k∈S,‖qV k (x-y)-qV k (x-c)‖^2)*‖b y‖:=by
  rw[← iInd hQm];refine iCA (B λ y=>?_);dsimp only;rw[h0 y]
  by_cases hy:y∈Q
  ·rw[iM hy]
  ·rw[iNM hy,hsupp y hy,nZ,mZ]
 rw[M,← s];exact nIL F
set_option maxHeartbeats 800000 in
lemma vg (hfourierL2:∀{f:J->V},Integrable f vl->(hf2:MemLp f 2 vl)->((FT (hf2.toLp f):L2R3):J->V)=ᵐ[vl] 𝓕 f) {C_H:O} (hCH:0<C_H) (hHorm:∀(S:Finset ℤ) {y:J},0<‖y‖->∫⁻ x in {x:J | 2*‖y‖<=‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR C_H) (S:Finset ℤ) (m₀:ℤ) (Z₀:Finset (W->ℤ)) (c:(W->ℤ)->V) {lam:O} (hlam:0<lam):
  let f:J->V:=λ x=>∑ z∈Z₀,(qo m₀ z).indicator (λ _=>c z) x
  vl {x:J | lam<qc S f x}<=eR ((128+4*C_H)/lam*∫ x:J,‖f x‖):=by
 classical
 intro f;have h4:Integrable f vl:=(by refine iFS Z₀ λ z _=>?_;rw[iiIff (qk m₀ z)];exact iOC (hs:=by rw[qL];exact eNt));have p9:∀z∈Z₀,∀x∈qo m₀ z,f x=c z:=λ z N x hx=>by
  dsimp only[f];rw[Finset.sum_eq_single z]
  ·exact iM hx _
  ·intro z' _ s
   exact iNM (Set.disjoint_right.mp (qI s) hx) _
  ·intro h;exact absurd N h
 have pc:∀x:J,(∀z∈Z₀,x∉qo m₀ z)->f x=0:=λ x hx=>(by dsimp only[f];exact fSZ λ z N=>iNM (hx z N) _);obtain ⟨K,hK⟩:∃K:ℕ,∫ x:J,‖f x‖<=lam*((2:O)^(m₀+(K:ℤ)))^3:=by
  have pv:0<lam*((2:O)^m₀)^3:=X;obtain ⟨K,hK⟩:=exists_nat_gt ((∫ x:J,‖f x‖)/(lam*((2:O)^m₀)^3));refine ⟨K,?_⟩;have uj:(K:O)<=((2:O)^K)^3:=(by have h1:(K:O)<=(2:O)^K:=(by exact_mod_cast Nat.lt_two_pow_self.le);have h2:(1:O)<=(2:O)^K:=one_le_pow₀ U;nlinarith[sN ((2:O)^K)]);have v:(∫ x:J,‖f x‖)/(lam*((2:O)^m₀)^3)<=((2:O)^K)^3:=hK.le.trans uj;have u0:=(dLI pv).mp v
  calc
   ∫ x:J,‖f x‖<=((2:O)^K)^3*(lam*((2:O)^m₀)^3):=u0
   _=lam*((2:O)^m₀*(2:O)^(K:ℤ))^3:=by rw[zpow_natCast];ring
   _=lam*((2:O)^(m₀+(K:ℤ)))^3:=by rw[zpow_add₀ (by norm_num:(2:O)≠0)]
 let h9:ℕ × (W->ℤ)->Prop:=λ q=>lam*((2:O)^(m₀+(q.1:ℤ)))^3<∫ x in qo (m₀+q.1) q.2,‖f x‖;let hi:Finset (ℕ × (W->ℤ)):=(Finset.range (K+1)).biUnion λ k=>Z₀.image λ z=>(k,wM k z);let a:Finset (ℕ × (W->ℤ)):=hi.filter λ q=>h9 q/\∀j:ℕ,q.1<j->j<=K->¬ h9 (j,wM (j-q.1) q.2);have hr:∀w:W->ℤ,¬ h9 (K,w):=λ w hw=>(by dsimp only[h9] at hw;have v:∫ x in qo (m₀+K) w,‖f x‖<=∫ x:J,‖f x‖:=setIntegral_le_integral h4.norm (B λ _=>P _);linarith only[hw,v,hK]);have h8:∀q∈a,q.1<K:=λ q u=>by
  have pq:q∈hi:=(fFm u).1;have uk:h9 q:=(fFm u).2.1;rw[Finset.mem_biUnion] at pq;obtain ⟨k,hk,ue⟩:=pq;rw[Finset.mem_image] at ue;obtain ⟨_,_,ud⟩:=ue;have v:q.1<=K:=by rw[← ud];exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_contra hge
  have T:q.1=K:=(by omega);exact hr q.2 (by rwa[← T])
 have h3:∀m∈a,∀d∈a,m≠d->Disjoint (qo (m₀+m.1) m.2) (qo (m₀+d.1) d.2):=by
  intro m r d p s;rcases le_total m.1 d.1 with v | v
  ·rcases eq_or_lt_of_le v with T | ua
   ·have hw:m.2≠d.2:=λ h=>s (Prod.ext T h)
    rw[T];exact qI hw
   ·refine wC v λ hanc=>?_
    have pw:h9 d:=(fFm p).2.1;have hd:=(fFm r).2.2 d.1 ua (h8 d p).le;rw[hanc] at hd;exact hd pw
  ·rcases eq_or_lt_of_le v with T | ua
   ·have hw:m.2≠d.2:=λ h=>s (Prod.ext T.symm h)
    rw[T];exact qI hw
   ·refine (wC v λ hanc=>?_).symm
    have px:h9 m:=(fFm r).2.1;have hd:=(fFm p).2.2 m.1 ua (h8 m r).le;rw[hanc] at hd;exact hd px
 have hn:∀q∈a,lam*((2:O)^(m₀+q.1))^3<∫ x in qo (m₀+q.1) q.2,‖f x‖:=λ q u=>(fFm u).2.1;have ho:∀q∈a,∫ x in qo (m₀+q.1) q.2,‖f x‖<=8*lam*((2:O)^(m₀+q.1))^3:=by
  intro q u;have u1:=h8 q u;have hd:=(fFm u).2.2 (q.1+1) (Nat.lt_succ_self _) u1;simp only[h9,not_lt,Nat.add_sub_cancel_left] at hd;have p5:qo (m₀+q.1) q.2 ⊆ qo (m₀+((q.1+1:ℕ):ℤ)) (wM 1 q.2):=(by have h:=z3 (m₀+q.1) q.2;rwa[show m₀+(q.1:ℤ)+1=m₀+((q.1+1:ℕ):ℤ) by push_cast;ring] at h)
  calc
   ∫ x in qo (m₀+q.1) q.2,‖f x‖
    <=∫ x in qo (m₀+((q.1+1:ℕ):ℤ)) (wM 1 q.2),‖f x‖:=sMS h4.norm.iO (B λ _=>P _) p5.eventuallyLE
   _<=lam*((2:O)^(m₀+((q.1+1:ℕ):ℤ)))^3:=hd
   _=8*lam*((2:O)^(m₀+q.1))^3:=(by rw[show m₀+((q.1+1:ℕ):ℤ)=(m₀+q.1)+1 by push_cast;ring,zpow_add₀ (by norm_num:(2:O)≠0),zpow_one];ring)
 let t:ℕ × (W->ℤ)->V:=λ q=>((((2:O)^(m₀+q.1))^3)⁻¹:O) • ∫ x in qo (m₀+q.1) q.2,f x;let b:(ℕ × (W->ℤ))->J->V:=λ q=>(qo (m₀+q.1) q.2).indicator (λ x=>f x-t q);let g:J->V:=λ x=>f x - ∑ q∈a,b q x;have h6:∀q:ℕ × (W->ℤ),Integrable (b q) vl:=λ q=>(by rw[iiIff (qk _ _)];exact h4.iO.sub (iOC (hs:=by rw[qL];exact eNt)));have p2:∀q:ℕ × (W->ℤ),∫ x:J,b q x=0:=λ q=>(by rw[iInd (qk _ _),integral_sub h4.iO (iOC (hs:=by rw[qL];exact eNt)),sIC,Measure.real_def,qL,toR X];dsimp only[t];rw[smul_smul,mul_inv_cancel₀ X,one_smul,sub_self]);have pd:∀q∈a,‖t q‖<=8*lam:=λ q u=>by
  dsimp only[t];rw[nU,rN X];have h1:‖∫ x in qo (m₀+q.1) q.2,f x‖<=∫ x in qo (m₀+q.1) q.2,‖f x‖:=nIL _;have h2:=ho q u;have hl:0<((2:O)^(m₀+q.1))^3:=X
  calc
   (((2:O)^(m₀+q.1))^3)⁻¹*‖∫ x in qo (m₀+q.1) q.2,f x‖
    <=(((2:O)^(m₀+q.1))^3)⁻¹*(8*lam*((2:O)^(m₀+q.1))^3):=Z (h1.trans h2) X
   _=8*lam:=by field_simp[hl.ne']
 have py:∀q:ℕ × (W->ℤ),∫ x:J,‖b q x‖<=2*∫ x in qo (m₀+q.1) q.2,‖f x‖:=λ q=>by
  have pi:(λ x=>‖b q x‖)=(qo (m₀+q.1) q.2).indicator (λ x=>‖f x-t q‖):=(by ext x;by_cases hx:x∈qo (m₀+q.1) q.2 <;> simp[b,hx]);rw[pi,iInd (qk _ _)]
  calc
   ∫ x in qo (m₀+q.1) q.2,‖f x-t q‖
    <=∫ x in qo (m₀+q.1) q.2,(‖f x‖+‖t q‖):=sIM (h4.iO.sub (iOC (hs:=by rw[qL];exact eNt))).norm (h4.norm.iO.add (iOC (hs:=by rw[qL];exact eNt))) (qk _ _) λ x _=>nS _ _
   _=(∫ x in qo (m₀+q.1) q.2,‖f x‖)+∫ x in qo (m₀+q.1) q.2,‖t q‖:=iAd h4.norm.iO (iOC (hs:=by rw[qL];exact eNt))
   _<=(∫ x in qo (m₀+q.1) q.2,‖f x‖)+∫ x in qo (m₀+q.1) q.2,‖f x‖:=by
     refine aLL L ?_
     rw[sIC,Measure.real_def,qL,toR X,sEM]
     dsimp only[t]
     rw[nU,rN X,← mAs,mul_inv_cancel₀ X,e]
     exact nIL _
   _=2*∫ x in qo (m₀+q.1) q.2,‖f x‖:=A
 have hc:∑ q∈a,∫ x in qo (m₀+q.1) q.2,‖f x‖<=∫ x:J,‖f x‖:=(by rw[← integral_biUnion_finset a (λ q _=>qk _ _) (λ m r d p s=>h3 m r d p s) (λ _ _=>h4.norm.iO)];exact setIntegral_le_integral h4.norm (B λ _=>P _));have ha:Integrable g vl:=h4.sub (iFS a λ q _=>h6 q);have pe:∀x:J,‖g x‖<=8*lam:=λ x=>by
  by_cases hex:∃q∈a,x∈qo (m₀+q.1) q.2
  ·obtain ⟨q,u,u4⟩:=hex
   have u6:g x=t q:=by
    dsimp only[g];rw[Finset.sum_eq_single q]
    ·dsimp only[b];rw[iM u4];ring
    ·intro q' u9 s
     exact iNM (disjoint_left.mp (h3 q u q' u9 s.symm) u4) _
    ·intro h;exact absurd u h
   rw[u6];exact pd q u
  ·push_neg at hex
   have u6:g x=f x:=(by dsimp only[g];rw[fSZ λ q u=>iNM (hex q u) _,sub_zero]);rw[u6]
   by_cases N:∃z∈Z₀,x∈qo m₀ z
   ·obtain ⟨z,N,uc⟩:=N
    have hh:¬ h9 (0,z):=by
     intro ub;let p3:Finset ℕ:=(Finset.range (K+1)).filter λ j=>h9 (j,wM j z);have pf:0∈p3:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K),by simpa[wM] using ub⟩;let hg:=p3.max' ⟨0,pf⟩;have he:hg∈p3:=Finset.max'_mem p3 ⟨0,pf⟩;have p7:hg<=K:=Nat.lt_succ_iff.mp (Finset.mem_range.mp (fFm he).1);have p0:h9 (hg,wM hg z):=(fFm he).2;have pp:(hg,wM hg z)∈a:=by
      refine Finset.mem_filter.mpr ⟨?_,p0,λ j hj1 hj2 hbj=>?_⟩
      ·exact Finset.mem_biUnion.mpr ⟨hg,Finset.mem_range.mpr (Nat.lt_succ_of_le p7),Finset.mem_image.mpr ⟨z,N,rfl⟩⟩
      ·rw[← vO,Nat.sub_add_cancel hj1.le] at hbj
       have ps:j∈p3:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2),hbj⟩;exact not_le_of_gt hj1 (Finset.le_max' p3 j ps)
     exact hex _ pp (zq m₀ hg z uc)
    simp only[h9,not_lt,Int.ofNat_zero,add_zero] at hh;have pj:∫ y in qo m₀ z,‖f y‖=‖c z‖*((2:O)^m₀)^3:=by
     have hp:Set.EqOn (λ y=>‖f y‖) (λ _=>‖c z‖) (qo m₀ z):=λ y hy=>by dsimp only;rw[p9 z N y hy]
     rw[sICF (qk m₀ z) hp,sIC,Measure.real_def,qL,toR X,sEM,mK]
    rw[p9 z N x uc];have hl:0<((2:O)^m₀)^3:=X;nlinarith only[hh,pj,hl,hlam]
   ·push_neg at N
    rw[pc x N,nZ];positivity
 have pt:∫ x:J,‖g x‖<=∫ x:J,‖f x‖:=by
  let Ω:Set J:=⋃ q∈a,qo (m₀+q.1) q.2;have u5:MsS Ω:=Finset.measurableSet_biUnion a λ q _=>qk _ _;rw[← integral_add_compl u5 ha.norm,← integral_add_compl u5 h4.norm];refine aLL ?_ (le_of_eq ?_)
  ·rw[integral_biUnion_finset a (λ q _=>qk _ _) (λ m r d p s=>h3 m r d p s) (λ _ _=>ha.norm.iO),integral_biUnion_finset a (λ q _=>qk _ _) (λ m r d p s=>h3 m r d p s) (λ _ _=>h4.norm.iO)]
   refine fSL λ q u=>?_;have hp:Set.EqOn (λ x=>‖g x‖) (λ _=>‖t q‖) (qo (m₀+q.1) q.2):=λ x u4=>by
    have u6:g x=t q:=by
     dsimp only[g];rw[Finset.sum_eq_single q]
     ·dsimp only[b];rw[iM u4];ring
     ·intro q' u9 s
      exact iNM (disjoint_left.mp (h3 q u q' u9 s.symm) u4) _
     ·intro h;exact absurd u h
    dsimp only;rw[u6]
   rw[sICF (qk _ _) hp,sIC,Measure.real_def,qL,toR X,sEM];dsimp only[t];rw[nU,rN X,← mAs,mul_inv_cancel₀ X,e];exact nIL _
  ·refine sICF u5.compl λ x hx=>?_
   have hd:∀q∈a,x∉qo (m₀+q.1) q.2:=λ q u u4=>hx (Set.mem_biUnion u u4);dsimp only[g];rw[fSZ λ q u=>iNM (hd q u) _,sub_zero]
 have hf:Integrable (λ x:J=>‖g x‖^2) vl:=(ha.norm.cM (8*lam)).mono' (ha.aM.norm.pow 2) (B λ x=>by
    rw[rN (sN _),sq];exact F (pe x) (P _))
 have uh:MemLp g 2 vl:=by
  refine ⟨ha.aM,?_⟩;rw[eLpR U U];simp only[eTN];refine ENNReal.rpow_lt_top_of_nonneg U ?_;have T:(∫⁻ x:J,‖g x‖ₑ^(2:O))=∫⁻ x:J,eR (‖g x‖^2):=lC λ x=>by rw[← eRN,eRp (P _) U,rP2]
  rw[T,← eFi hf (B λ _=>sN _)];exact eNt
 have p8:∫ x:J,‖g x‖^2<=8*lam*∫ x:J,‖f x‖:=by
  calc
   ∫ x:J,‖g x‖^2<=∫ x:J,(8*lam)*‖g x‖:=iMo hf (ha.norm.cM _) λ x=>(by rw[sq];exact F (pe x) (P _))
   _=8*lam*∫ x:J,‖g x‖:=iCM _ _
   _<=8*lam*∫ x:J,‖f x‖:=Z pt X
 let n:Set J:=⋃ q∈a,zK (m₀+q.1) q.2;have u3:MsS n:=Finset.measurableSet_biUnion a λ q _=>wG _ _;have pu:f=λ x=>g x+∑ q∈a,b q x:=(by ext x;dsimp only[g];ring);have hu:∀x:J,qc S f x<=qc S g x+∑ q∈a,qc S (b q) x:=λ x=>(by rw[pu];have h1:=zc S ha (iFS a λ q _=>h6 q) x;have h2:=zT a S (λ q _=>h6 q) x;linarith only[h1,h2]);have p4:{x:J | lam<qc S f x} ⊆
   {x:J | lam/2<qc S g x} ∪ n ∪ {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}:=by
  intro x hx;change lam<qc S f x at hx
  by_cases hxΩ:x∈n
  ·exact Or.inl (Or.inr hxΩ)
  ·have v:=hu x
   by_cases hg':lam/2<qc S g x
   ·exact Or.inl (Or.inl hg')
   ·exact Or.inr ⟨hxΩ,by linarith only[hx,v,hg']⟩
 have po:vl {x:J | lam/2<qc S g x}<=eR (64/lam*∫ x:J,‖f x‖):=by
  obtain ⟨u2,u7⟩:=zL hfourierL2 S ha uh;have pr:AEMeasurable (λ x:J=>eR (qc S g x^2)) vl:=u2.aM.aE.ennreal_ofReal;have p6:=mul_meas_ge_le_lintegral₀ pr (eR ((lam/2)^2));have p5:{x:J | lam/2<qc S g x} ⊆ {x:J | eR ((lam/2)^2)<=eR (qc S g x^2)}:=λ x hx=>eRl (pLP X hx.le 2);have h1:eR ((lam/2)^2)*vl {x:J | lam/2<qc S g x}<=eR (∫ x:J,qc S g x^2):=by
   calc
    _<=eR ((lam/2)^2)*vl {x:J | eR ((lam/2)^2)<=eR (qc S g x^2)}:=mM' L (measure_mono p5)
    _<=∫⁻ x:J,eR (qc S g x^2):=p6
    _=eR (∫ x:J,qc S g x^2):=(eFi u2 (B λ _=>sN _)).symm
  have hl:eR ((lam/2)^2)≠0:=(eRpos.mpr X).ne';have pz:eR ((lam/2)^2)≠⊤:=eNt
  calc
   vl {x:J | lam/2<qc S g x}
    <=eR (∫ x:J,qc S g x^2)/eR ((lam/2)^2):=(ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inl pz)).mpr (by rwa[mK])
   _=eR ((∫ x:J,qc S g x^2)/(lam/2)^2):=(ENNReal.ofReal_div_of_pos X).symm
   _<=eR (64/lam*∫ x:J,‖f x‖):=by
     refine eRl ?_
     have ht:0<=∫ x:J,‖f x‖:=Y λ _=>P _
     rw[dLI X]
     calc
      ∫ x:J,qc S g x^2<=2*∫ x:J,‖g x‖^2:=u7
      _<=2*(8*lam*∫ x:J,‖f x‖):=by linarith only[p8]
      _=64/lam*(∫ x:J,‖f x‖)*(lam/2)^2:=by field_simp[hlam.ne'];ring
 have pn:vl n<=eR (64/lam*∫ x:J,‖f x‖):=by
  calc
   vl n<=∑ q∈a,vl (zK (m₀+q.1) q.2):=measure_biUnion_finset_le a _
   _=∑ q∈a,eR (64*((2:O)^(m₀+q.1))^3):=fSC rfl λ q _=>vE _ _
   _=eR (∑ q∈a,64*((2:O)^(m₀+q.1))^3):=(ENNReal.ofReal_sum_of_nonneg λ _ _=>X).symm
   _<=eR (64/lam*∫ x:J,‖f x‖):=by
     refine eRl ?_
     calc
      ∑ q∈a,64*((2:O)^(m₀+q.1))^3
       =64/lam*∑ q∈a,lam*((2:O)^(m₀+q.1))^3:=by rw[fMS];refine fSC rfl λ q _=>by field_simp[hlam.ne']
      _<=64/lam*∑ q∈a,∫ x in qo (m₀+q.1) q.2,‖f x‖:=Z (fSL λ q u=>(hn q u).le) X
      _<=64/lam*∫ x:J,‖f x‖:=Z hc X
 have p1:∀q∈a,∫⁻ x in nᶜ,eR (qc S (b q) x)<=eR (2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=by
  intro q u;let Q:=qo (m₀+q.1) q.2;let h7:=zK (m₀+q.1) q.2;let M:=w7 (m₀+q.1) q.2;have hj:nᶜ ⊆ h7ᶜ:=Set.compl_subset_compl.mpr λ x hx=>Set.mem_biUnion u hx;let h5:J->J->O:=λ x y=>√(∑ k∈S,‖qV k (x-y)-qV k (x-M)‖^2);have hb:Continuous (uncurry h5):=(by refine Continuous.sqrt (continuous_finset_sum S λ k _=>?_);exact (((qC k).comp (cFst.sub cSnd)).sub ((qC k).comp (cFst.sub H))).norm.pow 2);have uf:∀x:J,eR (qc S (b q) x)<=∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=λ x=>by
   have h1:=zR S (qk _ _) (h6 q) (λ y hy=>iNM hy _) (p2 q) M x;have ht:IgO (λ y=>h5 x y*‖b q y‖) Q vl:=by
    have ui:∃C ≥ (0:O),∀k∈S,∀z:J,‖qV k z‖<=C:=(by choose CK hCK0 hCK using λ k:ℤ=>w9 k;refine ⟨∑ k∈S,CK k,fSN λ k _=>(hCK0 k).le,λ k hk z=>(hCK k z).trans (Finset.single_le_sum (λ j _=>(hCK0 j).le) hk)⟩);obtain ⟨C,um,hC⟩:=ui;refine ((h6 q).norm.iO.cM (2*C*√S.card)).mono' ((hb.comp (H.prodMk cId)).aM.restrict.mul (h6 q).aM.norm.restrict) (B λ y=>?_);rw[rN (mN (rSqN _) (P _))];refine F ?_ (P _)
    calc
     h5 x y<=√(∑ _k∈S,(2*C)^2):=rSqL (fSL λ k hk=>by
       refine pLP (P _) ?_ 2
       calc
        ‖qV k (x-y)-qV k (x-M)‖<=‖qV k (x-y)‖+‖qV k (x-M)‖:=nS _ _
        _<=C+C:=aLL (hC k hk _) (hC k hk _)
        _=2*C:=by ring)
     _=2*C*√S.card:=by rw[Finset.sum_const,nsmul_eq_mul,rSqM (Nat.cast_nonneg _),rSqS X];ring
   calc
    eR (qc S (b q) x)
     <=eR (∫ y in Q,h5 x y*‖b q y‖):=eRl h1
    _=∫⁻ y in Q,eR (h5 x y*‖b q y‖):=eFi ht (B λ _=>X)
    _=∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=lC λ y=>(by rw[eRm (rSqN _),eRN])
  have pk:∀y∈Q,∫⁻ x in h7ᶜ,eR (h5 x y)<=eR C_H:=λ y hy=>by
   by_cases hyc:y=M
   ·have N:∀x:J,h5 x y=0:=λ x=>by simp[h5,hyc]
    simp[N]
   ·have pl:0<‖y-M‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hyc)
    have pg:(λ z:J=>z+M) ⁻¹' h7ᶜ ⊆ {z:J | 2*‖y-M‖<=‖z‖}:=λ z N=>(by have hx:z+M∉zK (m₀+q.1) q.2:=N;have h1:2*(2:O)^(m₀+q.1)<=‖z+M-M‖:=zI hx;have h2:‖y-M‖<=(2:O)^(m₀+q.1):=qY hy;rw[add_sub_cancel_right] at h1;change 2*‖y-M‖<=‖z‖;linarith only[h1,h2]);have ph:∫⁻ x in h7ᶜ,eR (h5 x y)=∫⁻ z in ((λ z:J=>z+M) ⁻¹' h7ᶜ),eR (√(∑ k∈S,‖qV k (z-(y-M))-qV k z‖^2)):=by
     have ug:MsS ((λ z:J=>z+M) ⁻¹' h7ᶜ):=(mId.add_const M) (wG _ _).compl;rw[← lInd (wG _ _).compl,← lintegral_add_right_eq_self _ M,← lInd ug];refine lC λ z=>?_
     by_cases N:z+M∈h7ᶜ
     ·have u8:z∈(λ z:J=>z+M) ⁻¹' h7ᶜ:=N
      rw[iM N,iM u8];refine congrArg eR (congrArg Real.sqrt (fSC rfl λ k _=>?_));rw[show z+M-y=z-(y-M) by abel,add_sub_cancel_right]
     ·have u8:z∉(λ z:J=>z+M) ⁻¹' h7ᶜ:=N
      rw[iNM N,iNM u8]
    rw[ph];exact (lintegral_mono_set pg).trans (hHorm S pl)
  calc
   ∫⁻ x in nᶜ,eR (qc S (b q) x)
    <=∫⁻ x in h7ᶜ,eR (qc S (b q) x):=lintegral_mono_set hj
   _<=∫⁻ x in h7ᶜ,∫⁻ y in Q,eR (h5 x y)*‖b q y‖ₑ:=lM uf
   _=∫⁻ y in Q,∫⁻ x in h7ᶜ,eR (h5 x y)*‖b q y‖ₑ:=by
     refine lSwp ?_
     exact (hb.aM.aE.ennreal_ofReal.mul (h6 q).aM.enorm.comp_snd).mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
   _=∫⁻ y in Q,(∫⁻ x in h7ᶜ,eR (h5 x y))*‖b q y‖ₑ:=lC λ y=>by
     have hm:Msb (λ x:J=>eR (h5 x y)):=(hb.comp (cId.prodMk H)).mB.ennreal_ofReal
     exact lintegral_mul_const _ hm
   _<=∫⁻ y in Q,eR C_H*‖b q y‖ₑ:=sLM (qk _ _) λ y hy=>mM' (pk y hy) L
   _=eR C_H*∫⁻ y in Q,‖b q y‖ₑ:=lCM _ _ eNt
   _<=eR C_H*∫⁻ y:J,‖b q y‖ₑ:=mM' L (setLIntegral_le_lintegral Q _)
   _=eR C_H*eR (∫ y:J,‖b q y‖):=by rw[← ofReal_integral_norm_eq_lintegral_enorm (h6 q)]
   _=eR (C_H*∫ y:J,‖b q y‖):=(eRm hCH.le).symm
   _<=eR (2*C_H*∫ y in Q,‖f y‖):=by
     refine eRl ?_
     have:=py q
     nlinarith only[this,hCH]
 have pm:vl {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}<=eR (4*C_H/lam*∫ x:J,‖f x‖):=by
  have pb:AEMeasurable (λ x:J=>eR (∑ q∈a,qc S (b q) x)) (vl.restrict nᶜ):=(by have h1:ASM (λ x:J=>∑ q∈a,qc S (b q) x) vl:=(Finset.aestronglyMeasurable_sum a λ q _=>qT S (h6 q)).congr (B λ x=>by simp);exact h1.aE.ennreal_ofReal.mono_measure Measure.restrict_le_self);have p6:=mul_meas_ge_le_lintegral₀ pb (eR (lam/2));have p5:{x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x} ⊆
    {x:J | eR (lam/2)<=eR (∑ q∈a,qc S (b q) x)} ∩ nᶜ:=
   λ x ⟨hx1,hx2⟩=>⟨eRl hx2.le,hx1⟩
  have pa:vl {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}<=(vl.restrict nᶜ) {x:J | eR (lam/2)<=eR (∑ q∈a,qc S (b q) x)}:=(by rw[Measure.restrict_apply' u3.compl];exact measure_mono p5);have hv:∫⁻ x in nᶜ,eR (∑ q∈a,qc S (b q) x)<=eR (2*C_H*∫ x:J,‖f x‖):=by
   have pi:(λ x:J=>eR (∑ q∈a,qc S (b q) x))=λ x=>∑ q∈a,eR (qc S (b q) x):=(by ext x;exact ENNReal.ofReal_sum_of_nonneg λ _ _=>rSqN _);rw[pi,lintegral_finsetSum' a λ q _=>(qT S (h6 q)).aE.ennreal_ofReal.mono_measure Measure.restrict_le_self]
   calc
    ∑ q∈a,∫⁻ x in nᶜ,eR (qc S (b q) x)
     <=∑ q∈a,eR (2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=fSL p1
    _=eR (∑ q∈a,2*C_H*∫ x in qo (m₀+q.1) q.2,‖f x‖):=(ENNReal.ofReal_sum_of_nonneg λ _ _=>mN X (Y λ _=>P _)).symm
    _<=eR (2*C_H*∫ x:J,‖f x‖):=by
      refine eRl ?_
      rw[← fMS];exact Z hc X
  have h1:eR (lam/2)*vl {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}<=eR (2*C_H*∫ x:J,‖f x‖):=(mM' L pa).trans (p6.trans hv);have hl:eR (lam/2)≠0:=(eRpos.mpr X).ne'
  calc
   vl {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}
    <=eR (2*C_H*∫ x:J,‖f x‖)/eR (lam/2):=(ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inl eNt)).mpr (by rwa[mK])
   _=eR ((2*C_H*∫ x:J,‖f x‖)/(lam/2)):=(ENNReal.ofReal_div_of_pos X).symm
   _=eR (4*C_H/lam*∫ x:J,‖f x‖):=by congr 1;field_simp[hlam.ne'];ring
 calc
  vl {x:J | lam<qc S f x}
   <=vl ({x:J | lam/2<qc S g x} ∪ n ∪ {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}):=measure_mono p4
  _<=vl {x:J | lam/2<qc S g x}+vl n+vl {x∈nᶜ | lam/2<∑ q∈a,qc S (b q) x}:=(measure_union_le _ _).trans (aLL (measure_union_le _ _) L)
  _<=eR (64/lam*∫ x:J,‖f x‖)+eR (64/lam*∫ x:J,‖f x‖)+eR (4*C_H/lam*∫ x:J,‖f x‖):=aLL (aLL po pn) pm
  _=eR ((128+4*C_H)/lam*∫ x:J,‖f x‖):=by
    have ul:0<=∫ x:J,‖f x‖:=Y λ _=>P _
    rw[← eRa X X,← eRa X X]
    congr 1;ring
lemma zQ (hfourierL2:∀{f:J->ℂ},Integrable f vl->(hf2:MemLp f 2 vl)->((FT (hf2.toLp f):L2R3):J->ℂ)=ᵐ[vl] 𝓕 f) {C_H:O} (hCH:0<C_H) (hHorm:∀(S:Finset ℤ) {y:J},0<‖y‖->∫⁻ x in {x:J | 2*‖y‖<=‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR C_H) (S:Finset ℤ) {h:J->ℂ} (hcont:Continuous h) (hsupp:HCS h) {lam:O} (hlam:0<lam):vl {x:J | lam<qc S h x}<=eR ((128+4*C_H)/lam*∫ x:J,‖h x‖):=by
 classical
 set d:O:=128+4*C_H;have pq:0<d:=X;have p:Integrable h vl:=hcont.iH hsupp;obtain ⟨R0,pp⟩:=hsupp.isBounded.subset_closedBall (0:J);obtain ⟨R,hR⟩:=exists_nat_gt (max R0 1);have p0:(0:O)<R:=(by linarith[lMR R0 1]);let B:Set J:={x:J | ∀i:W,-(R:O)<=x i/\x i<R};have p7:MsS B:=(by have t:B=⋂ i:W,{x:J | -(R:O)<=x i/\x i<R}:=(by ext x;simp[B]);rw[t];exact MeasurableSet.iInter λ i=>(mLe mC (EuclideanSpace.proj i).cn.mB).inter (mLt (EuclideanSpace.proj i).cn.mB mC));have h6:vl B=eR ((2*(R:O))^3):=(by rw[zg (λ _=>-(R:O)) (λ _=>(R:O)) (λ _=>K)];congr 1;ring);have hd:∀x:J,x∉B->h x=0:=λ x r=>by
  by_contra p8
  have hj:x∈closedBall (0:J) R0:=pp (subset_tsupport h (Function.mem_support.mpr p8));rw[mCb,dZR] at hj;apply r;intro i;have hi:|x i|<=R0:=le_trans (by simpa only[rNA] using pNL x i) hj;have pe:R0<R:=(lML R0 1).trans_lt hR;exact ⟨by linarith[(abs_le.mp hi).1],by linarith[(abs_le.mp hi).2]⟩
 have pn:UniformContinuous h:=hsupp.uniformContinuous_of_continuous hcont
 suffices hforall:∀m > (0:O),vl {x:J | lam<qc S h x}<=eR (d/lam*(∫ x:J,‖h x‖)+m) by
  have hw:Filter.Tendsto (λ n:ℕ=>eR (d/lam*(∫ x:J,‖h x‖)+((n:O)+1)⁻¹)) Filter.atTop (nhds (eR (d/lam*∫ x:J,‖h x‖))):=(by refine eOR.continuousAt.tendsto.comp ?_;have h0:Filter.Tendsto (λ n:ℕ=>((n:O)+1)⁻¹) Filter.atTop (nhds 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);simpa only[add_zero] using tendsto_const_nhds.add h0);exact ge_of_tendsto hw (Filter.Eventually.of_forall λ n=>hforall _ X)
 intro m pj;have hr:0<=∫ x:J,‖h x‖:=Y λ _=>P _;set A:O:=d/lam*∫ x:J,‖h x‖;set b:O:=min (1/4) (m/(6*(A+1)));have M:0<b:=lt_min U X;have ph:b<=1/4:=min_le_left _ _;have pg:(3/4:O)<=1-b:=K;have T:d/((1-b)*lam)*(∫ x:J,‖h x‖)<=A+m/3:=(by have hy:d/((1-b)*lam)*(∫ x:J,‖h x‖)=A/(1-b):=(by dsimp only[A];field_simp[hlam.ne',show (1-b)≠0 by linarith]);rw[hy,dLI K];have pa:b*(A+1)<=m/6:=(by have p3:b<=m/(6*(A+1)):=min_le_right _ _;have:=(lDI (by positivity:(0:O)<6*(A+1))).mp p3;linarith);have hq:0<=A:=X;nlinarith only[pa,pg,M,hq,pj])
 set V:O:=(2*(R:O))^3;have hb:0<V:=X;set q:O:=min (m/(3*(d/((1-b)*lam)*V+1))) (√(m*(b*lam)^2/(6*V)));have g:0<q:=lt_min X (rSp X);obtain ⟨δ,p1,pk⟩:=Metric.uniformContinuous_iff.mp pn q g;obtain ⟨n,hn⟩:∃n:ℕ,2*(2:O)^(-(n:ℤ))<δ:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (2/δ);refine ⟨n,?_⟩;have t:(n:O)<=(2:O)^n:=by exact_mod_cast Nat.lt_two_pow_self.le
  have h2:2/δ<(2:O)^n:=hn.trans_le t;rw[zpow_neg,zpow_natCast,← div_eq_mul_inv,div_lt_iff₀ X];exact (div_lt_iff₀ p1).mp h2 |>.trans_eq (mK _ _)
 let a:ℤ:=-(n:ℤ);let N:ℤ:=(R:ℤ)*(2:ℤ)^n;let IZ:Finset ℤ:=Finset.Ico (-N) N;let u:Finset (W->ℤ):=Fintype.piFinset λ _:W=>IZ;let c:(W->ℤ)->ℂ:=λ z=>h (w7 a z);let f:J->ℂ:=λ x=>∑ z∈u,(qo a z).indicator (λ _=>c z) x;have h3:Integrable f vl:=(by refine iFS u λ z _=>?_;rw[iiIff (qk a z)];exact iOC (hs:=by rw[qL];exact eNt));have hc:∀x∈B,∃z∈u,x∈qo a z:=λ x r=>by
  let z:W->ℤ:=λ i=>Int.floor (x i*(2:O)^n);have v:(0:O)<(2:O)^n:=X;have hh:(2:O)^a=((2:O)^n)⁻¹:=(by dsimp only[a];rw[zpow_neg,zpow_natCast]);refine ⟨z,Fintype.mem_piFinset.mpr λ i=>Finset.mem_Ico.mpr ⟨?_,?_⟩,λ i=>?_⟩
  ·have p5:-(R:O)<=x i:=(r i).1
   have t:((-N:ℤ):O)<=x i*(2:O)^n:=(by dsimp only[N];push_cast;nlinarith only[p5,v]);exact Int.le_floor.mpr t
  ·have p6:x i<(R:O):=(r i).2
   have t:x i*(2:O)^n<(N:O):=(by dsimp only[N];push_cast;nlinarith only[p6,v]);exact Int.floor_lt.mpr t
  ·rw[hh]
   have po:=Int.floor_le (x i*(2:O)^n);have pe:=Int.lt_floor_add_one (x i*(2:O)^n);constructor
   ·rw[← div_eq_mul_inv];exact (dLI v).mpr po
   ·rw[← div_eq_mul_inv,lt_div_iff₀ v];push_cast;exact pe
 have h7:∀z∈u,qo a z ⊆ B:=λ z hz x r i=>by
  have pd:=Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i);obtain ⟨p5,p6⟩:=r i;have v:(0:O)<(2:O)^n:=X;have hh:(2:O)^a=((2:O)^n)⁻¹:=(by dsimp only[a];rw[zpow_neg,zpow_natCast]);rw[hh] at p5 p6;have t:(-(N:O))<=(z i:O):=(by exact_mod_cast pd.1);have h2:((z i+1:ℤ):O)<=(N:O):=Int.cast_le.mpr (iA1 pd.2);have pf:(N:O)=(R:O)*(2:O)^n:=(by dsimp only[N];push_cast;rfl);constructor
  ·have:-(R:O)=(-(N:O))*((2:O)^n)⁻¹:=by rw[pf];field_simp[v.ne']
   rw[this];exact (F t X).trans p5
  ·have:(R:O)=(N:O)*((2:O)^n)⁻¹:=by rw[pf];field_simp[v.ne']
   rw[this];exact p6.trans_le (F h2 X)
 have h5:∀x:J,‖h x-f x‖<=B.indicator (λ _=>q) x:=λ x=>by
  by_cases hxB:x∈B
  ·rw[iM hxB]
   obtain ⟨z,hz,p2⟩:=hc x hxB;have p9:f x=h (w7 a z):=by
    dsimp only[f,c];rw[Finset.sum_eq_single z]
    ·exact iM p2 _
    ·intro z' _ p8
     exact iNM (Set.disjoint_right.mp (qI p8) p2) _
    ·intro h';exact absurd hz h'
   rw[p9];have hp:dist x (w7 a z)<δ:=by
    rw[dist_eq_norm];have t:=qY p2;have h2:(2:O)^a<=2*(2:O)^a:=by linarith[show (0:O)<(2:O)^a by positivity]
    exact (t.trans h2).trans_lt hn
   exact (dist_eq_norm (h x) (h (w7 a z)) ▸ pk hp).le
  ·rw[iNM hxB,hd x hxB]
   have p9:f x=0:=fSZ λ z hz=>iNM (λ p2=>hxB (h7 z hz p2)) _;rw[p9,sub_zero,nZ]
 have ha:∫ x:J,‖h x-f x‖<=q*V:=by
  calc
   ∫ x:J,‖h x-f x‖<=∫ x:J,B.indicator (λ _=>q) x:=iMo (p.sub h3).norm ((iOC (hs:=by rw[h6];exact eNt)).integrable_indicator p7) h5
   _=q*V:=(by rw[iInd p7,sIC,Measure.real_def,h6,toR X,sEM,mK])
 have h4:Integrable (λ x:J=>‖h x-f x‖^2) vl:=((p.sub h3).norm.cM q).mono' ((p.sub h3).aM.norm.pow 2) (oF λ x=>by
    rw[rN (Q _),sq];have t:‖h x-f x‖<=q:=(h5 x).trans (by by_cases r:x∈B <;> simp[r,g.le]);exact F t (P _))
 have hg:MemLp (λ x=>h x-f x) 2 vl:=by
  refine ⟨(p.sub h3).aM,?_⟩;rw[eLpR U U];simp only[eTN];refine ENNReal.rpow_lt_top_of_nonneg U ?_;have p4:(∫⁻ x:J,‖h x-f x‖ₑ^(2:O))=∫⁻ x:J,eR (‖h x-f x‖^2):=lC λ x=>by rw[← eRN,eRp (P _) U,rP2]
  rw[p4,← eFi h4 (oF λ _=>Q _)];exact eNt
 have h9:∫ x:J,‖h x-f x‖^2<=q^2*V:=by
  calc
   ∫ x:J,‖h x-f x‖^2<=∫ x:J,B.indicator (λ _=>q^2) x:=iMo h4 ((iOC (hs:=by rw[h6];exact eNt)).integrable_indicator p7) λ x=>by
       by_cases r:x∈B
       ·rw[iM r]
        exact pLP (P _) (by simpa[r] using h5 x) 2
       ·rw[iNM r]
        have h0:‖h x-f x‖<=0:=(by simpa[r] using h5 x);have:‖h x-f x‖=0:=le_antisymm h0 (P _)
        rw[this];norm_num
   _=q^2*V:=(by rw[iInd p7,sIC,Measure.real_def,h6,toR X,sEM,mK])
 have ho:∫ x:J,‖f x‖<=(∫ x:J,‖h x‖)+q*V:=by
  calc
   ∫ x:J,‖f x‖<=∫ x:J,(‖h x‖+‖h x-f x‖):=iMo h3.norm (p.norm.add (p.sub h3).norm) λ x=>by
      calc
       ‖f x‖=‖h x-(h x-f x)‖:=by congr 1;ring
       _<=‖h x‖+‖h x-f x‖:=nS _ _
   _=(∫ x:J,‖h x‖)+∫ x:J,‖h x-f x‖:=iAd p.norm (p.sub h3).norm
   _<=(∫ x:J,‖h x‖)+q*V:=aLL L ha
 have he:{x:J | lam<qc S h x} ⊆
   {x:J | (1-b)*lam<qc S f x} ∪ {x:J | b*lam<qc S (λ y=>h y-f y) x}:=by
  intro x r;change lam<qc S h x at r;have hf:qc S h x<=qc S f x+qc S (λ y=>h y-f y) x:=by
   have p4:h=λ y=>f y+(h y-f y):=by ext y;ring
   conv_lhs=>rw[p4]
   exact zc S h3 (p.sub h3) x
  by_cases t:(1-b)*lam<qc S f x
  ·exact Or.inl t
  ·refine Or.inr ?_
   change b*lam<qc S (λ y=>h y-f y) x;have h8:(1-b)*lam+b*lam=lam:=Rg;linarith only[r,hf,t,h8]
 have pm:vl {x:J | (1-b)*lam<qc S f x}<=eR (A+2*m/3):=by
  refine (vg hfourierL2 hCH hHorm S a u c (by positivity:0<(1-b)*lam)).trans ?_;refine eRl ?_;have pc:d/((1-b)*lam)*(q*V)<=m/3:=(by have p3:q<=m/(3*(d/((1-b)*lam)*V+1)):=min_le_left _ _;have hm:=(lDI (by positivity:(0:O)<3*(d/((1-b)*lam)*V+1))).mp p3;nlinarith only[hm,g])
  calc
   d/((1-b)*lam)*∫ x:J,‖f x‖
    <=d/((1-b)*lam)*((∫ x:J,‖h x‖)+q*V):=Z ho X
   _=d/((1-b)*lam)*(∫ x:J,‖h x‖)+d/((1-b)*lam)*(q*V):=Rg
   _<=(A+m/3)+m/3:=aLL T pc
   _=A+2*m/3:=Rg
 have pl:vl {x:J | b*lam<qc S (λ y=>h y-f y) x}<=eR (m/3):=by
  obtain ⟨s,w⟩:=zL hfourierL2 S (p.sub h3) hg;change ∫ x:J,qc S (λ y=>h y-f y) x^2<=2*∫ x:J,‖h x-f x‖^2 at w;have hk:AEMeasurable (λ x:J=>eR (qc S (λ y=>h y-f y) x^2)) vl:=s.aM.aE.ennreal_ofReal;have hl:=mul_meas_ge_le_lintegral₀ hk (eR ((b*lam)^2));have ht:{x:J | b*lam<qc S (λ y=>h y-f y) x} ⊆
    {x:J | eR ((b*lam)^2)<=eR (qc S (λ y=>h y-f y) x^2)}:=
   λ x r=>eRl (pLP X r.le 2)
  have t:eR ((b*lam)^2)*vl {x:J | b*lam<qc S (λ y=>h y-f y) x}<=eR (∫ x:J,qc S (λ y=>h y-f y) x^2):=(mM' L (measure_mono ht)).trans (hl.trans_eq (eFi s (oF λ _=>Q _)).symm);have hu:eR ((b*lam)^2)≠0:=(eRpos.mpr X).ne'
  calc
   vl {x:J | b*lam<qc S (λ y=>h y-f y) x}
    <=eR (∫ x:J,qc S (λ y=>h y-f y) x^2)/eR ((b*lam)^2):=(ENNReal.le_div_iff_mul_le (Or.inl hu) (Or.inl eNt)).mpr (by rwa[mK])
   _=eR ((∫ x:J,qc S (λ y=>h y-f y) x^2)/(b*lam)^2):=(ENNReal.ofReal_div_of_pos X).symm
   _<=eR (m/3):=by
     refine eRl ?_
     rw[dLI X]
     have pb:q^2<=m*(b*lam)^2/(6*V):=by
      have p3:q<=√(m*(b*lam)^2/(6*V)):=min_le_right _ _
      exact (pLP g.le p3 2).trans_eq (Real.sq_sqrt X)
     have hv:2*(q^2*V)<=m/3*(b*lam)^2:=by
      have:=F pb hb.le
      have p4:m*(b*lam)^2/(6*V)*V=m/6*(b*lam)^2:=(by field_simp[hb.ne']);linarith only[this,p4]
     linarith only[w,h9,hv]
 calc
  vl {x:J | lam<qc S h x}
   <=vl {x:J | (1-b)*lam<qc S f x}+vl {x:J | b*lam<qc S (λ y=>h y-f y) x}:=(measure_mono he).trans (measure_union_le _ _)
  _<=eR (A+2*m/3)+eR (m/3):=aLL pm pl
  _=eR (A+m):=by
    rw[← eRa X X]
    congr 1;ring
lemma zv {f:J->O} (hf_nn:∀x,0<=f x) (hf_m:AEMeasurable f vl):∫⁻ x:J,eR (f x^(6/5:O))=∫⁻ t in Ioi (0:O),eR ((6/5:O)*t^(1/5:O))*vl {x:J | t<f x}:=by
 have n:∀a:O,0<=a->eR (a^(6/5:O))=∫⁻ t in Ioi (0:O),(Ioo (0:O) a).indicator (λ t=>eR ((6/5:O)*t^(1/5:O))) t:=by
  intro a s;rcases eq_or_lt_of_le s with rfl | d
  ·simp[rZR (by norm_num:(6/5:O)≠0)]
  ·rw[lInd mIoo,Measure.restrict_restrict mIoo,Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
   have u:IgO (λ t:O=>(6/5:O)*t^(1/5:O)) (Ioo 0 a) vl:=(intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:O)<1/5)).1.mono_set Set.Ioo_subset_Ioc_self |>.cM _;rw[← eFi u (aRoM mIoo λ t ht=>mN U (G ht.1.le _))];congr 1;rw[← integral_Ioc_eq_integral_Ioo,← iIOL d.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:O)<1/5))];rw[show (1/5:O)+1=6/5 by norm_num,rZR (by norm_num:(6/5:O)≠0)]
   ring
 have N:AEMeasurable (uncurry λ x:J=>λ t:O=>({p:J × O | p.2<f p.1}).indicator (λ p=>eR ((6/5:O)*p.2^(1/5:O))) (x,t)) (vl.prod (vl.restrict (Ioi (0:O)))):=by
  let g:=hf_m.mk f;have k:Msb g:=hf_m.measurable_mk;have M:Msb (λ p:J × O=>({q:J × O | q.2<g q.1}).indicator (λ q=>eR ((6/5:O)*q.2^(1/5:O))) p):=(by refine Measurable.indicator ?_ (mLt mSnd (k.comp mFst));exact (mC.mul (mSnd.pow_const _)).ennreal_ofReal);refine M.aE.congr ?_;have w:∀ᵐ p:J × O ∂(vl.prod (vl.restrict (Ioi (0:O)))),f p.1=g p.1:=Measure.quasiMeasurePreserving_fst.ae hf_m.ae_eq_mk;filter_upwards [w] with p r;show ({q:J × O | q.2<g q.1}).indicator (λ q=>eR ((6/5:O)*q.2^(1/5:O))) p=({q:J × O | q.2<f q.1}).indicator (λ q=>eR ((6/5:O)*q.2^(1/5:O))) p
  by_cases hlt:p.2<f p.1
  ·have c:p∈{q:J × O | q.2<g q.1}:=by change p.2<g p.1;rwa[← r]
   have b:p∈{q:J × O | q.2<f q.1}:=hlt;rw[iM c,iM b]
  ·have c:p∉{q:J × O | q.2<g q.1}:=by change ¬(p.2<g p.1);rwa[← r]
   have b:p∉{q:J × O | q.2<f q.1}:=hlt;rw[iNM c,iNM b]
 calc
  ∫⁻ x:J,eR (f x^(6/5:O))
   =∫⁻ x:J,∫⁻ t in Ioi (0:O),({p:J × O | p.2<f p.1}).indicator (λ p=>eR ((6/5:O)*p.2^(1/5:O))) (x,t):=lC λ x=>by
     rw[n (f x) (hf_nn x)]
     refine setLIntegral_congr_fun mIoi λ t ht=>?_
     by_cases hlt:t<f x
     ·have c:t∈Ioo (0:O) (f x):=⟨ht,hlt⟩
      have b:(x,t)∈{p:J × O | p.2<f p.1}:=hlt
      rw[iM c,iM b]
     ·have c:t∉Ioo (0:O) (f x):=λ h=>hlt h.2
      have b:(x,t)∉{p:J × O | p.2<f p.1}:=hlt
      rw[iNM c,iNM b]
  _=∫⁻ t in Ioi (0:O),∫⁻ x:J,({p:J × O | p.2<f p.1}).indicator (λ p=>eR ((6/5:O)*p.2^(1/5:O))) (x,t):=lSwp N
  _=∫⁻ t in Ioi (0:O),eR ((6/5:O)*t^(1/5:O))*vl {x:J | t<f x}:=lC λ t=>by
     have v:(λ x:J=>({p:J × O | p.2<f p.1}).indicator (λ p=>eR ((6/5:O)*p.2^(1/5:O))) (x,t))=({x:J | t<f x}).indicator (λ _=>eR ((6/5:O)*t^(1/5:O))):=(by ext x;by_cases h:t<f x <;> simp[h])
     rw[v]
     let g:=hf_m.mk f
     have k:Msb g:=hf_m.measurable_mk
     have z:({x:J | t<f x}:Set J)=ᵐ[vl] {x:J | t<g x}:=by
      filter_upwards [hf_m.ae_eq_mk] with x m
      change (t<f x)=(t<g x);rw[m]
     have y:({x:J | t<f x}).indicator (λ _=>eR ((6/5:O)*t^(1/5:O)))=ᵐ[vl] ({x:J | t<g x}).indicator (λ _=>eR ((6/5:O)*t^(1/5:O))):=by
      filter_upwards [hf_m.ae_eq_mk] with x m
      by_cases h:t<f x
      ·have c:x∈{x:J | t<f x}:=h
       have b:x∈{x:J | t<g x}:=(by change t<g x;dsimp only[g];rwa[← m]);rw[iM c,iM b]
      ·have c:x∉{x:J | t<f x}:=h
       have b:x∉{x:J | t<g x}:=(by change ¬(t<g x);dsimp only[g];rwa[← m]);rw[iNM c,iNM b]
     rw[lCA y,lInd (mLt mC k),setLIntegral_const,measure_congr z]
lemma zl (hfourierL2:∀{f:J->V},Integrable f vl->(hf2:MemLp f 2 vl)->((FT (hf2.toLp f):L2R3):J->V)=ᵐ[vl] 𝓕 f) {C_H:O} (hCH:0<C_H) (hHorm:∀(S:Finset ℤ) {y:J},0<‖y‖->∫⁻ x in {x:J | 2*‖y‖<=‖x‖},eR (√(∑ k∈S,‖qV k (x-y)-qV k x‖^2))<=eR C_H) (S:Finset ℤ) (h:SW J V):∫ x:J,qc S h x^(6/5:O)<=(12*(128+4*C_H)+20)*∫ x:J,‖h x‖^(6/5:O):=by
 set b:O:=128+4*C_H;have pe:0<b:=X;have M:Integrable (h:J->V) vl:=h.integrable;have p3:Integrable (λ x:J=>‖h x‖^(6/5:O)) vl:=by
  obtain ⟨C,hC⟩:=h.decay' 0 0;have pd:∀x:J,‖h x‖<=max C 0:=λ x=>(by have:=hC x;rw[pow_zero,e,nIF0] at this;exact this.trans (lML _ _));refine (M.norm.cM ((max C 0)^(1/5:O))).mono' (h.cn.norm.rpow_const (λ _=>Or.inr U)).aM (B λ x=>?_);rw[rN X];have he:‖h x‖^(6/5:O)=‖h x‖^(1/5:O)*‖h x‖:=by
   rcases eq_or_lt_of_le (P (h x)) with h0 | hq
   ·rw[← h0,rZR U,mZ]
   ·rw[show (6/5:O)=1/5+1 by norm_num,rPA hq,rP1]
  rw[he];exact F (rLP (P _) (pd x) U) (P _)
 let w:O->J->O:=λ t x=>max (‖h x‖-t) 0/max ‖h x‖ t;let q:O->J->V:=λ t x=>(w t x:V)*h x;let g:O->J->V:=λ t x=>h x-q t x;have hb:∀t > (0:O),∀x:J,‖q t x‖=max (‖h x‖-t) 0:=λ t c x=>by
  dsimp only[q,w];rw[nM,cNR,rN (dNN (lMR _ _) (le_trans c.le (lMR _ _)))];rcases le_or_gt ‖h x‖ t with r | m
  ·rw[max_eq_right K,zero_div,zero_mul]
  ·rw[max_eq_left K,max_eq_left m.le,div_mul_cancel₀ _ K]
 have h9:∀t > (0:O),∀x:J,‖g t x‖=min ‖h x‖ t:=λ t c x=>by
  have p4:g t x=(((1-w t x:O):V)*h x):=(by dsimp only[g,q];push_cast;ring);have p7:w t x<=1:=by
   dsimp only[w];rw[div_le_one (lt_of_lt_of_le c (lMR _ _))];rcases le_or_gt ‖h x‖ t with r | m
   ·rw[max_eq_right K];exact le_trans c.le (lMR _ _)
   ·rw[max_eq_left K,max_eq_left m.le];linarith
  rw[p4,nM,cNR,rN K];dsimp only[w];rcases le_or_gt ‖h x‖ t with r | m
  ·rw[max_eq_right K,zero_div,sub_zero,e,min_eq_left r]
  ·rw[max_eq_left K,max_eq_left m.le,min_eq_right m.le]
   have hy:(0:O)<‖h x‖:=lt_trans c m;field_simp[hy.ne'];ring
 have h6:∀t > (0:O),Continuous (q t):=λ t c=>(by refine Continuous.mul (cOR.comp ?_) h.cn;exact ((h.cn.norm.sub H).max H).div (h.cn.norm.max H) (λ x=>(lt_of_lt_of_le c (lMR _ _)).ne'));have h5:∀t > (0:O),HCS (q t):=λ t c=>by
  obtain ⟨C,hC⟩:=h.decay' 1 0;have hn:Function.support (q t) ⊆ closedBall (0:J) (max C 0/t):=λ x hx=>by
   rw[mCb,dZR];have m:t<‖h x‖:=by
    by_contra r;push_neg at r
    have h0:‖q t x‖=0:=(by rw[hb t c x,max_eq_right K]);exact hx (norm_eq_zero.mp h0)
   have s:=hC x;rw[pow_one,nIF0] at s;change ‖x‖*‖h x‖<=C at s;have h2:‖x‖*t<=max C 0:=(by nlinarith only[s,m,lML C 0,P x]);exact (lDI c).mpr h2
  exact hCS (iCb (0:J) (max C 0/t)) hn
 have h4:∀t > (0:O),Integrable (g t) vl:=λ t c=>M.sub ((h6 t c).iH (h5 t c));have hg:∀t > (0:O),MemLp (g t) 2 vl:=λ t c=>by
  have pa:Integrable (λ x:J=>‖g t x‖^2) vl:=((h4 t c).norm.cM t).mono' ((h4 t c).aM.norm.pow 2) (B λ x=>by
     rw[rN (Q _),sq,h9 t c x];exact F (min_le_right _ _) (le_min (P _) c.le))
  refine ⟨(h4 t c).aM,?_⟩;rw[eLpR U U];simp only[eTN];refine ENNReal.rpow_lt_top_of_nonneg U ?_;have N:(∫⁻ x:J,‖g t x‖ₑ^(2:O))=∫⁻ x:J,eR (‖g t x‖^2):=lC λ x=>by rw[← eRN,eRp (P _) U,rP2]
  rw[N,← eFi pa (B λ _=>Q _)];exact eNt
 have hu:∀t > (0:O),vl {x:J | t<qc S h x}<=eR (2*b/t)*(∫⁻ x:J,eR (max (‖h x‖-t) 0))+eR (8/t^2)*(∫⁻ x:J,eR ((min ‖h x‖ t)^2)):=λ t c=>by
  have hn:{x:J | t<qc S h x} ⊆
    {x:J | t/2<qc S (q t) x} ∪ {x:J | t/2<qc S (g t) x}:=λ x hx=>by
   change t<qc S h x at hx;have p6:(h:J->V)=λ y=>q t y+g t y:=by ext y;dsimp only[g];ring
   have he:qc S h x<=qc S (q t) x+qc S (g t) x:=by
    conv_lhs=>rw[p6]
    exact zc S ((h6 t c).iH (h5 t c)) (h4 t c) x
   by_cases s:t/2<qc S (q t) x
   ·exact Or.inl s
   ·refine Or.inr ?_
    change t/2<qc S (g t) x;linarith only[hx,he,s]
  have p9:vl {x:J | t/2<qc S (q t) x}<=eR (2*b/t)*∫⁻ x:J,eR (max (‖h x‖-t) 0):=by
   refine (zQ hfourierL2 hCH hHorm S (h6 t c) (h5 t c) (by positivity:0<t/2)).trans_eq ?_;have hk:Integrable (λ x:J=>‖q t x‖) vl:=((h6 t c).iH (h5 t c)).norm;rw[show b/(t/2)=2*b/t by field_simp[c.ne'],eRm X,eFi hk (B λ _=>P _)]
   congr 1;exact lC λ x=>by rw[hb t c x]
  have p8:vl {x:J | t/2<qc S (g t) x}<=eR (8/t^2)*∫⁻ x:J,eR ((min ‖h x‖ t)^2):=by
   obtain ⟨n,u⟩:=zL hfourierL2 S (h4 t c) (hg t c);have p1:AEMeasurable (λ x:J=>eR (qc S (g t) x^2)) vl:=n.aM.aE.ennreal_ofReal;have p2:=mul_meas_ge_le_lintegral₀ p1 (eR ((t/2)^2));have z:{x:J | t/2<qc S (g t) x} ⊆
     {x:J | eR ((t/2)^2)<=eR (qc S (g t) x^2)}:=
    λ x hx=>eRl (pLP X hx.le 2)
   have s:eR ((t/2)^2)*vl {x:J | t/2<qc S (g t) x}<=eR (∫ x:J,qc S (g t) x^2):=(mM' L (measure_mono z)).trans (p2.trans_eq (eFi n (B λ _=>Q _)).symm);have hq:eR ((t/2)^2)≠0:=(eRpos.mpr X).ne';have ho:Integrable (λ x:J=>‖g t x‖^2) vl:=(hg t c).norm.integrable_sq
   calc
    vl {x:J | t/2<qc S (g t) x}
     <=eR (∫ x:J,qc S (g t) x^2)/eR ((t/2)^2):=(ENNReal.le_div_iff_mul_le (Or.inl hq) (Or.inl eNt)).mpr (by rwa[mK])
    _=eR ((∫ x:J,qc S (g t) x^2)/(t/2)^2):=(ENNReal.ofReal_div_of_pos X).symm
    _<=eR ((2*∫ x:J,‖g t x‖^2)/(t/2)^2):=eRl (dLD u X)
    _=eR (8/t^2*∫ x:J,‖g t x‖^2):=by congr 1;field_simp[c.ne'];ring
    _=eR (8/t^2)*∫⁻ x:J,eR ((min ‖h x‖ t)^2):=by
      rw[eRm X,eFi ho (B λ _=>Q _)]
      congr 1;exact lC λ x=>by rw[h9 t c x]
  exact ((measure_mono hn).trans (measure_union_le _ _)).trans (aLL p9 p8)
 have hw:∀a:O,0<=a->∫⁻ t in Ioi (0:O),eR ((12/5:O)*b*t^(-4/5:O)*max (a-t) 0)<=eR (12*b*a^(6/5:O)):=λ a ha=>by
  rcases eq_or_lt_of_le ha with rfl | d
  ·have hz:∀t∈Ioi (0:O),eR ((12/5:O)*b*t^(-4/5:O)*max (0-t) 0)=0:=λ t c=>by
    rw[max_eq_right (by linarith[mem_Ioi.mp c]),mZ,eRz]
   rw[setLIntegral_congr_fun mIoi hz,lintegral_zero];exact bot_le
  ·have pb:∀t∈Ioi (0:O),eR ((12/5:O)*b*t^(-4/5:O)*max (a-t) 0)<=(Ioo (0:O) a).indicator (λ t=>eR ((12/5:O)*b*a*t^(-4/5:O))) t:=λ t c=>by
    by_cases hlt:t<a
    ·have p5:t∈Ioo (0:O) a:=⟨c,hlt⟩
     rw[iM p5];refine eRl ?_;have s:max (a-t) 0<=a:=max_le (by linarith[mem_Ioi.mp c]) d.le;have h2:0<=(12/5:O)*b*t^(-4/5:O):=mN X (G (mem_Ioi.mp c).le _);nlinarith only[s,h2]
    ·push_neg at hlt
     rw[max_eq_right K,mZ,eRz];exact bot_le
   calc
    ∫⁻ t in Ioi (0:O),eR ((12/5:O)*b*t^(-4/5:O)*max (a-t) 0)
     <=∫⁻ t in Ioi (0:O),(Ioo (0:O) a).indicator (λ t=>eR ((12/5:O)*b*a*t^(-4/5:O))) t:=sLM mIoi pb
    _=∫⁻ t in Ioo (0:O) a,eR ((12/5:O)*b*a*t^(-4/5:O)):=(by rw[lInd mIoo,Measure.restrict_restrict mIoo,Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self])
    _=eR (∫ t in Ioo (0:O) a,(12/5:O)*b*a*t^(-4/5:O)):=by
      have hj:IgO (λ t:O=>(12/5:O)*b*a*t^(-4/5:O)) (Ioo 0 a) vl:=((intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:O) < -4/5)).1.mono_set Set.Ioo_subset_Ioc_self).cM _
      exact (eFi hj (aRoM mIoo λ t c=>mN X (G c.1.le _))).symm
    _=eR (12*b*a^(6/5:O)):=by
      congr 1
      rw[← integral_Ioc_eq_integral_Ioo,← iIOL d.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:O) < -4/5)),
       show (-4/5:O)+1=1/5 by norm_num,rZR (by norm_num:(1/5:O)≠0),sub_zero]
      have hp:a*a^(1/5:O)=a^(6/5:O):=by rw[show (6/5:O)=1+1/5 by norm_num,rPA d,rP1]
      calc
       (12/5:O)*b*a*(a^(1/5:O)/(1/5:O))
        =12*b*(a*a^(1/5:O)):=A
       _=12*b*a^(6/5:O):=by rw[hp]
 have hv:∀a:O,0<=a->∫⁻ t in Ioi (0:O),eR ((48/5:O)*t^(-9/5:O)*(min a t)^2)<=eR (20*a^(6/5:O)):=λ a ha=>by
  rcases eq_or_lt_of_le ha with rfl | d
  ·have hz:∀t∈Ioi (0:O),eR ((48/5:O)*t^(-9/5:O)*(min (0:O) t)^2)=0:=λ t c=>by
    rw[min_eq_left (mem_Ioi.mp c).le,zero_pow U,mZ,eRz]
   rw[setLIntegral_congr_fun mIoi hz,lintegral_zero];exact bot_le
  ·have hl:Ioi (0:O)=Ioo (0:O) a ∪ Ici a:=by
    ext t;simp only[mem_Ioi,mem_union,mem_Ioo,Set.mem_Ici];constructor
    ·intro c;rcases lt_or_ge t a with h | h;exact Or.inl ⟨c,h⟩;exact Or.inr h
    ·rintro (⟨c,_⟩ | h);exact c;exact lt_of_lt_of_le d h
   rw[hl,lintegral_union measurableSet_Ici (disjoint_left.mpr λ _ s h2=>not_le_of_gt s.2 h2)];have hs:∫⁻ t in Ioo (0:O) a,eR ((48/5:O)*t^(-9/5:O)*(min a t)^2)=eR (8*a^(6/5:O)):=by
    have hf:∀t∈Ioo (0:O) a,(48/5:O)*t^(-9/5:O)*(min a t)^2=(48/5:O)*t^(1/5:O):=λ t c=>(by rw[min_eq_right c.2.le,← rP2 t,mAs,← rPA c.1];congr 2;norm_num);rw[setLIntegral_congr_fun mIoo λ t c=>by rw[hf t c]]
    have hj:IgO (λ t:O=>(48/5:O)*t^(1/5:O)) (Ioo 0 a) vl:=((intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:O)<1/5)).1.mono_set Set.Ioo_subset_Ioc_self).cM _;rw[← eFi hj (aRoM mIoo λ t c=>mN U (G c.1.le _))];congr 1;rw[← integral_Ioc_eq_integral_Ioo,← iIOL d.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num:(-1:O)<1/5)),
     show (1/5:O)+1=6/5 by norm_num,rZR (by norm_num:(6/5:O)≠0),sub_zero]
    ring
   have hr:∫⁻ t in Ici a,eR ((48/5:O)*t^(-9/5:O)*(min a t)^2)=eR (12*a^(6/5:O)):=by
    have hf:∀t∈Ici a,(48/5:O)*t^(-9/5:O)*(min a t)^2=(48/5:O)*a^2*t^(-9/5:O):=λ t c=>(by rw[min_eq_left c];ring);rw[setLIntegral_congr_fun measurableSet_Ici λ t c=>by rw[hf t c],Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hj:IgO (λ t:O=>(48/5:O)*a^2*t^(-9/5:O)) (Ioi a) vl:=(integrableOn_Ioi_rpow_of_lt (by norm_num:(-9/5:O) < -1) d).cM _;rw[← eFi hj (aRoM mIoi λ t c=>mN X (G (lt_trans d c).le _))];congr 1;rw[iCM,integral_Ioi_rpow_of_lt (by norm_num:(-9/5:O) < -1) d,
     show (-9/5:O)+1=-4/5 by norm_num]
    have hp:a^2*a^(-4/5:O)=a^(6/5:O):=by rw[← rP2 a,← rPA d];congr 1;norm_num
    calc
     (48/5:O)*a^2*(-a^(-4/5:O)/(-4/5:O))
      =12*(a^2*a^(-4/5:O)):=A
     _=12*a^(6/5:O):=by rw[hp]
   rw[hs,hr,← eRa X X];refine eRl ?_;linarith
 have hi:ASM (qc S h) vl:=qT S M;have hd:∀x:J,0<=qc S h x:=λ _=>rSqN _;have h8:∫⁻ x:J,eR (qc S h x^(6/5:O))<=eR ((12*b+20)*∫ x:J,‖h x‖^(6/5:O)):=by
  rw[zv hd hi.aE];have p0:∀t∈Ioi (0:O),eR ((6/5:O)*t^(1/5:O))*vl {x:J | t<qc S h x}<=(∫⁻ x:J,eR ((12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0))+(∫⁻ x:J,eR ((48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2)):=λ t c=>by
   have hc:0<t:=c;refine (mM' L (hu t hc)).trans_eq ?_;rw[mul_add,← mAs,← mAs,← eRm X,← eRm X,← lCM _ _ eNt,← lCM _ _ eNt];congr 1
   ·refine lC λ x=>?_
    rw[← eRm X];congr 1;have v:t^(1/5:O)/t=t^(-4/5:O):=by rw[show (-4/5:O)=1/5-1 by norm_num,Real.rpow_sub hc,rP1]
    calc
     (6/5:O)*t^(1/5:O)*(2*b/t)*max (‖h x‖-t) 0
      =(12/5:O)*b*(t^(1/5:O)/t)*max (‖h x‖-t) 0:=A
     _=(12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0:=by rw[v]
   ·refine lC λ x=>?_
    rw[← eRm X];congr 1;have v:t^(1/5:O)/t^2=t^(-9/5:O):=by rw[← rP2 t,← Real.rpow_sub hc];congr 1;norm_num
    calc
     (6/5:O)*t^(1/5:O)*(8/t^2)*(min ‖h x‖ t)^2
      =(48/5:O)*(t^(1/5:O)/t^2)*(min ‖h x‖ t)^2:=A
     _=(48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2:=by rw[v]
  have T:AEMeasurable (uncurry λ t:O=>λ x:J=>eR ((12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0)) ((vl.restrict (Ioi (0:O))).prod vl):=(by have hm:Msb (λ p:O × J=>(12/5:O)*b*p.1^(-4/5:O)*max (‖h p.2‖-p.1) 0):=(mC.mul (mFst.pow_const _)).mul (((h.cn.norm.mB.comp mSnd).sub mFst).max mC);exact hm.ennreal_ofReal.aemeasurable);have pc:AEMeasurable (uncurry λ t:O=>λ x:J=>eR ((48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2)) ((vl.restrict (Ioi (0:O))).prod vl):=(by have hm:Msb (λ p:O × J=>(48/5:O)*p.1^(-9/5:O)*(min ‖h p.2‖ p.1)^2):=(mC.mul (mFst.pow_const _)).mul (((h.cn.norm.mB.comp mSnd).min mFst).pow_const 2);exact hm.ennreal_ofReal.aemeasurable)
  calc
   ∫⁻ t in Ioi (0:O),eR ((6/5:O)*t^(1/5:O))*vl {x:J | t<qc S h x}
    <=∫⁻ t in Ioi (0:O),((∫⁻ x:J,eR ((12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0))+(∫⁻ x:J,eR ((48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2))):=sLM mIoi p0
   _=(∫⁻ t in Ioi (0:O),∫⁻ x:J,eR ((12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0))+(∫⁻ t in Ioi (0:O),∫⁻ x:J,eR ((48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2)):=lAL (AEMeasurable.lintegral_prod_right' T) _
   _=(∫⁻ x:J,∫⁻ t in Ioi (0:O),eR ((12/5:O)*b*t^(-4/5:O)*max (‖h x‖-t) 0))+(∫⁻ x:J,∫⁻ t in Ioi (0:O),eR ((48/5:O)*t^(-9/5:O)*(min ‖h x‖ t)^2)):=(by rw[lSwp T,lSwp pc])
   _<=(∫⁻ x:J,eR (12*b*‖h x‖^(6/5:O)))+(∫⁻ x:J,eR (20*‖h x‖^(6/5:O))):=aLL (lM λ x=>hw ‖h x‖ (P _)) (lM λ x=>hv ‖h x‖ (P _))
   _=eR (∫ x:J,12*b*‖h x‖^(6/5:O))+eR (∫ x:J,20*‖h x‖^(6/5:O)):=(by rw[eFi (p3.cM _) (B λ _=>X),eFi (p3.cM _) (B λ _=>X)])
   _=eR ((12*b+20)*∫ x:J,‖h x‖^(6/5:O)):=by
     rw[iCM,iCM,← eRa X X]
     congr 1;ring
 have hh:Integrable (λ x:J=>qc S h x^(6/5:O)) vl:=(by refine ⟨(hi.aE.pow_const _).aM,?_⟩;rw[hasFiniteIntegral_iff_enorm];have N:(∫⁻ x:J,‖qc S h x^(6/5:O)‖ₑ)=∫⁻ x:J,eR (qc S h x^(6/5:O)):=lC λ x=>(by rw[← eRN,rN (G (hd x) _)]);rw[N];exact h8.trans_lt ENNReal.ofReal_lt_top);rw[← eFi hh (B λ x=>G (hd x) _)] at h8;exact (ENNReal.ofReal_le_ofReal_iff (by
  exact mN X (Y λ _=>X))).mp h8
lemma vF (hfourierL2:∀{f:J->V},Integrable f vl->(hf2:MemLp f 2 vl)->((FT (hf2.toLp f):L2R3):J->V)=ᵐ[vl] 𝓕 f):∃C_LP > (0:O),∀(S:Finset ℤ) (h:SW J V),(∑ k∈S,(∫ x:J,‖q8 k h x‖^(6/5:O))^(5/3:O))^(1/2:O)<=C_LP*(∫ x:J,‖h x‖^(6/5:O))^(5/6:O):=by
 obtain ⟨t,s,b⟩:=zW;set M:O:=12*(128+4*t)+20;refine ⟨M^(5/6:O),by positivity,λ S h=>?_⟩;have u:∀k∈S,Integrable (λ x:J=>‖q8 k h x‖^(6/5:O)) vl:=λ k _=>by
  have d:=(zt (k:=k) h.integrable).1;obtain ⟨g,_,r⟩:=w9 k;have m:∀x:J,‖q8 k h x‖<=g*∫ y:J,‖h y‖:=λ x=>by
   calc
    ‖∫ y:J,qV k (x-y)*h y‖
     <=∫ y:J,‖qV k (x-y)*h y‖:=nIL _
    _<=∫ y:J,g*‖h y‖:=iMN (oF λ _=>P _) (h.integrable.norm.cM g) (oF λ y=>by
       dsimp only;rw[nM];exact F (r _) (P _))
    _=g*∫ y:J,‖h y‖:=iCM _ _
  set B:O:=max (g*∫ y:J,‖h y‖) 0;refine (d.norm.cM (B^(1/5:O))).mono' ((d.aM.norm.aE.pow_const _).aM) (oF λ x=>?_);rw[rN X];have h6:‖q8 k h x‖^(6/5:O)=‖q8 k h x‖^(1/5:O)*‖q8 k h x‖:=by
   rcases eq_or_lt_of_le (P (q8 k h x)) with h0 | c
   ·rw[← h0,rZR U,C]
   ·rw[show (6/5:O)=1/5+1 by norm_num,rPA c,rP1]
  rw[h6];exact F (rLP (P _) ((m x).trans (lML _ _)) U) (P _)
 have v:∀x:J,(∑ k∈S,‖q8 k h x‖^2)^(3/5:O)=qc S h x^(6/5:O):=λ x=>(by dsimp only[qc];rw[Real.sqrt_eq_rpow,← rRM (fSN λ _ _=>Q _)];congr 1;norm_num);have h3:Integrable (λ x:J=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:O)) vl:=by
  have h1:Integrable (λ x:J=>∑ k∈S,‖q8 k h x‖^(6/5:O)) vl:=iFS S u;have h5:ASM (λ x:J=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:O)) vl:=(by have hb:(λ x:J=>(∑ k∈S,‖q8 k h x‖^2)^(3/5:O))=λ x=>qc S h x^(6/5:O):=funext v;rw[hb];exact ((qT S h.integrable).aE.pow_const _).aM);refine h1.mono' h5 (oF λ x=>?_);rw[rN (G (fSN λ _ _=>Q _) _)];have N:∀(T:Finset ℤ) (a:ℤ->O),(∀k∈T,0<=a k)->(∑ k∈T,a k)^(3/5:O)<=∑ k∈T,a k^(3/5:O):=by
   intro T a q
   induction T using Finset.cons_induction with
   | empty=>simp[rZR (by norm_num:(3/5:O)≠0)]
   | cons j T hj ih=>
    rw[Finset.sum_cons,Finset.sum_cons];have p:0<=a j:=q j (Finset.mem_cons_self _ _);have n:0<=∑ k∈T,a k:=fSN λ k hk=>q k (Finset.mem_cons_of_mem hk);have h7:(a j+∑ k∈T,a k)^(3/5:O)<=a j^(3/5:O)+(∑ k∈T,a k)^(3/5:O):=Real.rpow_add_le_add_rpow p n U U;exact h7.trans (aLL L (ih λ k hk=>q k (Finset.mem_cons_of_mem hk)))
  refine (N S (λ k=>‖q8 k h x‖^2) (λ _ _=>Q _)).trans_eq ?_;refine fSC rfl λ k _=>?_;rw[← rP2,← rRM (P _)];congr 1;norm_num
 have h8:=vd S (f:=λ k x=>q8 k h x) u h3;have h9:=zl hfourierL2 s b S h;have w:∑ k∈S,(∫ x:J,‖q8 k h x‖^(6/5:O))^(5/3:O)<=(M*∫ x:J,‖h x‖^(6/5:O))^(5/3:O):=by
  calc
   _<=(∫ x:J,(∑ k∈S,‖q8 k h x‖^2)^(3/5:O))^(5/3:O):=h8
   _=(∫ x:J,qc S h x^(6/5:O))^(5/3:O):=by simp_rw[v]
   _<=(M*∫ x:J,‖h x‖^(6/5:O))^(5/3:O):=rLP (Y λ _=>G (rSqN _) _) h9 U
 have z:=rLP (fSN λ _ _=>G (Y λ _=>X) _) w (by norm_num:(0:O)<=1/2);have h4:0<=∫ x:J,‖h x‖^(6/5:O):=Y λ _=>X;refine z.trans_eq ?_;rw[← rRM X,show (5/3:O)*(1/2:O)=5/6 by norm_num,rM X h4]
end
end LP
namespace KH
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open ES LP
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
abbrev R3:=EuclideanSpace ℝ (Fin 3)
abbrev L2R3:=Lp (α:=R3) ℂ 2 (vl:Measure R3)
def e3 (j:W):J:=EuclideanSpace.single j (1:O)
lemma ψBump_eq_diff (k:ℤ) (ξ:J):ψBump (((2:O)^k)⁻¹ • ξ)=φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):=by dsimp only[ψBump];congr 2;rw[smul_smul,zpow_sub₀ (by norm_num:(2:O)≠0),zpow_one,inv_div,div_eq_mul_inv]
def vN (j:W) (ξ:J):V:=
 ((2*π*ξ j:O):V)*cI*(ψBump ξ:V)
def mD (k:ℤ) (j:W) (ξ:J):V:=
 ((2*π*ξ j:O):V)*cI*(ψBump (((2:O)^k)⁻¹ • ξ):V)
lemma vo (k:ℤ) (j:W) (ξ:J):mD k j ξ=((2:O)^k:V)*vN j (((2:O)^k)⁻¹ • ξ):=by dsimp only[mD,vN];have b:(((2:O)^k)⁻¹ • ξ) j=((2:O)^k)⁻¹*ξ j:=rfl;rw[b];push_cast;have a:((2:V)^k)≠0:=zpow_ne_zero k (by norm_num:(2:V)≠0);field_simp[a]
lemma wd (k:ℤ) (j:W):Continuous (mD k j):=by unfold mD;refine (Continuous.mul (cOR.comp (H.mul (EuclideanSpace.proj j).cn)) H).mul (cOR.comp (wuψBump.cn.comp (continuous_const_smul _)))
lemma wK (k:ℤ) (j:W) (ξ:J):‖mD k j ξ‖<=4*π*(2:O)^k:=by
 have a:(0:O)<(2:O)^k:=X
 by_cases hle:‖((2:O)^k)⁻¹ • ξ‖<=2
 ·have b:|ξ j|<=2*(2:O)^k:=by
   have d:|ξ j|<=‖ξ‖:=(by simpa only[rNA] using pNL ξ j);have c:‖ξ‖<=2*(2:O)^k:=(by rw[nU,rN (inv_nonneg.mpr a.le),iMD,dLI a] at hle;exact hle);exact d.trans c
  dsimp only[mD];rw[nM,nM,Complex.norm_I,mul_one,cNR,cNR,rNA,rN (ψBump_nonneg _),abs_mul,aOP (by positivity:(0:O)<2*π)]
  calc
   (2*π*|ξ j|)*ψBump (((2:O)^k)⁻¹ • ξ)
    <=(2*π*(2*(2:O)^k))*1:=mMM (Z b X) (ψBump_le_one _) (ψBump_nonneg _) X
   _=4*π*(2:O)^k:=A
 ·push_neg at hle
  have f:ψBump (((2:O)^k)⁻¹ • ξ)=0:=ψBump_eq_zero_of_ge hle.le;dsimp only[mD];rw[f,cO0,C,nZ];positivity
lemma vI (j:W):ContDiff O ∞ (vN j):=by unfold vN;have c:ContDiff O ∞ (λ a:J=>a j):=(EuclideanSpace.proj j:J →L[O] O).contDiff;have b:ContDiff O ∞ (λ a:J=>((2*π*a j:O):V)*cI):=(Complex.ofRealCLM.contDiff.comp (contDiff_const.mul c)).mul contDiff_const;exact b.mul (Complex.ofRealCLM.contDiff.comp wuψBump)
lemma zH (j:W):HCS (vN j):=by
 refine hCS (iCb (0:J) 2) λ ξ hξ=>?_;rw[mCb,dZR]
 by_contra hgt;push_neg at hgt
 exact hξ (by dsimp only[vN];rw[ψBump_eq_zero_of_ge hgt.le,cO0,C])
def vQ (j:W):SW J V:=
 (zH j).toSchwartzMap (vI j)
def wH (j:W):SW J V:=𝓕⁻ (vQ j)
def wW (k:ℤ) (j:W) (x:J):V:=
 (((2:O)^k)^4:O)*(wH j:J->V) (((2:O)^k) • x)
lemma wi (k:ℤ) (j:W):Continuous (wW k j):=
 H.mul ((wH j).cn.comp (continuous_const_smul _))
lemma vt (k:ℤ) (j:W):Integrable (wW k j) vl:=by have a:(2:O)^k≠0:=X;exact ((wH j).integrable.comp_smul a).cM _
lemma v8 (k:ℤ) (j:W) (x:J):wW k j x=𝓕⁻ (mD k j) x:=by
 set M:O:=(2:O)^k;have d:0<M:=X;have p:(wH j:J->V) (M • x)=𝓕⁻ (vN j) (M • x):=(by dsimp only[wH];rw[congrFun (sFI (vQ j)) (M • x)];rfl);rw[wW,p,fIv,fIv];have g:=mCS vl (λ b:J=>fC ⟪b,M • x⟫_O • vN j b) M⁻¹;have h:|((M⁻¹)^Module.finrank O J)⁻¹|=M^3:=(by rw[fEf,inv_pow,inv_inv,aOP (pow_pos d 3)]);have m:(∫ b:J,fC ⟪b,M • x⟫_O • vN j b)=(M^3)⁻¹ • ∫ a:J,fC ⟪a,x⟫_O • vN j (M⁻¹ • a):=by
  have n:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ X
  calc
   ∫ b:J,fC ⟪b,M • x⟫_O • vN j b
    =(M^3)⁻¹ • (M^3 • ∫ b:J,fC ⟪b,M • x⟫_O • vN j b):=by rw[smul_smul,n,one_smul]
   _=(M^3)⁻¹ • ∫ a:J,fC ⟪M⁻¹ • a,M • x⟫_O • vN j (M⁻¹ • a):=by rw[← h,← g]
   _=(M^3)⁻¹ • ∫ a:J,fC ⟪a,x⟫_O • vN j (M⁻¹ • a):=by
     congr 1;refine iCA (B λ a=>?_)
     have f:⟪M⁻¹ • a,M • x⟫_O=⟪a,x⟫_O:=(by rw[real_inner_smul_left,real_inner_smul_right,← mAs,inv_mul_cancel₀ d.ne',e]);dsimp only;rw[f]
 rw[m,cRS,← mAs,← Complex.ofReal_mul];have c:M^4*(M^3)⁻¹=M:=by field_simp[d.ne']
 rw[c,← iCM];refine iCA (B λ a=>?_);dsimp only;rw[vo k j a];simp only[cSmd];dsimp only[M];push_cast;ring
lemma v7 (k:ℤ) (j:W):∃C > (0:O),∀z:J,‖wW k j z‖<=C:=by obtain ⟨c,a⟩:=(wH j).decay' 0 0;refine ⟨((2:O)^k)^4*(max c 0+1),by positivity,λ z=>?_⟩;dsimp only[wW];rw[nM,cNR,rN X];have b:=a (((2:O)^k) • z);rw[pow_zero,e,nIF0] at b;exact Z (b.trans (by linarith[lML c 0])) X
lemma v9 (k:ℤ) (j:W):Integrable (λ x:J=>‖wW k j x‖^2) vl:=by
 obtain ⟨C,hC,a⟩:=v7 k j;exact ((vt k j).norm.cM C).mono' ((wi k j).norm.pow 2).aM (B λ x=>by
  rw[rN (Q _),sq];exact F (a x) (P _))
lemma wg (f:SW J V):Integrable (λ x:J=>‖(f:J->V) x‖^(6/5:O)) vl:=by
 have k:Integrable (λ x:J=>‖(f:J->V) x‖+‖(f:J->V) x‖^2) vl:=f.integrable.norm.add (f.memLp 2 vl).norm.integrable_sq;refine k.mono' (f.cn.norm.aM.aE.pow_const _).aM (B λ x=>?_);rw[rN (G (P _) _)];set r:O:=‖(f:J->V) x‖;have h:0<=r:=P _;rcases le_total r 1 with c | d
 ·have g:r^(6/5:O)<=r:=by
   rcases eq_or_lt_of_le h with b | a
   ·rw[← b,rZR U]
   ·exact (Real.rpow_le_rpow_of_exponent_ge a c U).trans_eq (rP1 r)
  linarith only[g,Q r]
 ·have g:r^(6/5:O)<=r^2:=(Real.rpow_le_rpow_of_exponent_le d (by norm_num:(6/5:O)<=2)).trans_eq (by rw[show (2:O)=(2:ℕ) by norm_num,rRN])
  linarith only[g,h]
lemma zA (k:ℤ) (j:W):Integrable (λ x:J=>‖wW k j x‖^(6/5:O)) vl/\(∫ x:J,‖wW k j x‖^(6/5:O))^(5/3:O)=((2:O)^k)^3*(∫ z:J,‖(wH j:J->V) z‖^(6/5:O))^(5/3:O):=by set M:O:=(2:O)^k;have a:0<M:=X;have b:(λ x:J=>‖wW k j x‖^(6/5:O))=λ x=>(M^4)^(6/5:O)*‖(wH j:J->V) (M • x)‖^(6/5:O):=(by ext x;dsimp only[wW];rw[nM,cNR,rN X,rM X (P _)]);have d:Integrable (λ z:J=>‖(wH j:J->V) z‖^(6/5:O)) vl:=wg (wH j);refine ⟨by rw[b];exact (d.comp_smul a.ne').cM _,?_⟩;rw[b,iCM,mCS vl (λ z:J=>‖(wH j:J->V) z‖^(6/5:O)) M,fEf,aOP (inv_pos.mpr (pow_pos a 3)),sEM,← mAs];have c:(M^4)^(6/5:O)*(M^3)⁻¹=M^(9/5:O):=(by rw[← rRN M 4,← rRM a.le,← rRN M 3,← Real.rpow_neg a.le,← rPA a];congr 1;norm_num);rw[c,rM X (Y λ _=>X),← rRM a.le,show (9/5:O)*(5/3:O)=(3:ℕ) by norm_num,rRN]
def zy (k:ℤ) (j:W):L2R3 →L[V] L2R3:=
 qR (mD k j) (wd k j).aM (wK k j)
def wV (k:ℤ) (ξ:J):V:=(φBump (((2:O)^(k+1))⁻¹ • ξ):V)
lemma wb (k:ℤ):Continuous (wV k):=
 cOR.comp (wuφBump.cn.comp (continuous_const_smul _))
lemma va (k:ℤ) (ξ:J):‖wV k ξ‖<=1:=by dsimp only[wV];rw[cNR,rN (φBump_nonneg _)];exact φBump_le_one _
lemma vJ (k:ℤ) (j:W) (ξ:J):wV k ξ*mD k j ξ=mD k j ξ:=by
 have b:(0:O)<(2:O)^k:=X
 by_cases hle:‖((2:O)^k)⁻¹ • ξ‖<=2
 ·have c:‖((2:O)^(k+1))⁻¹ • ξ‖<=1:=by
   have a:((2:O)^(k+1))⁻¹ • ξ=(1/2:O) • (((2:O)^k)⁻¹ • ξ):=(by rw[smul_smul,zpow_add₀ (by norm_num:(2:O)≠0),zpow_one,mul_inv];congr 1;ring);rw[a,nU,rN (by norm_num:(0:O)<=1/2)];linarith
  dsimp only[wV];rw[φBump_eq_one c,Complex.ofReal_one,e]
 ·push_neg at hle
  dsimp only[mD];rw[ψBump_eq_zero_of_ge hle.le,cO0,C,C]
def wX (k:ℤ):L2R3 →L[V] L2R3:=
 qR (wV k) (wb k).aM (va k)
lemma qW (k:ℤ) (j:W) (w:L2R3):wX k (zy k j w)=zy k j w:=by dsimp only[wX,zy];rw[qU,qU,LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [wB (wV k) _ _ _,wB (mD k j) _ _ _] with ξ b a;rw[b,a,← mAs,vJ]
def qu (k:ℤ) (x:J) (ξ:J):V:=
 fC (-⟪x,ξ⟫_O) • wV k ξ
lemma zp (k:ℤ):MemLp (wV k) 2 vl:=by
 have b:HCS (wV k):=by
  refine hCS (iCb (0:J) (2*(2:O)^(k+1))) λ d hξ=>?_;rw[mCb,dZR]
  by_contra hgt;push_neg at hgt
  have c:(0:O)<(2:O)^(k+1):=X;have a:2<=‖((2:O)^(k+1))⁻¹ • d‖:=(by rw[nU,rN (inv_nonneg.mpr c.le),iMD,lDI c];linarith);exact hξ (by dsimp only[wV];rw[φBump_eq_zero a,cO0])
 exact (wb k).memLp_of_hasCompactSupport b
lemma qj (k:ℤ) (x:J):MemLp (qu k x) 2 vl:=by refine (zp k).mono ((cfC.comp (H.inner cId).neg).aM.smul (wb k).aM) (B λ ξ=>?_);dsimp only[qu];rw[cSmd,nM,qb,e]
def qX (k:ℤ) (x:J):L2R3:=
 (FT).symm ((qj k x).toLp (qu k x))
lemma qN (k:ℤ):Continuous (qX k):=by
 rw[continuous_iff_continuousAt];intro a;rw[Metric.continuousAt_iff'];intro h c;have n:Integrable (λ b:J=>4*‖wV k b‖^2) vl:=(zp k).norm.integrable_sq.cM 4;have p:Tendsto (λ x:J=>∫ b:J,‖qu k x b-qu k a b‖^2) (𝓝 a) (𝓝 0):=by
  rw[show (0:O)=∫ t:J,(0:O) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (λ b=>4*‖wV k b‖^2) (B λ x=>by
   have g:Continuous (λ b=>qu k x b-qu k a b):=((cfC.comp (H.inner cId).neg).smul (wb k)).sub ((cfC.comp (H.inner cId).neg).smul (wb k));exact (g.norm.pow 2).aM)
   (B λ x=>B λ b=>by
    rw[rN (Q _)];have r:‖qu k x b-qu k a b‖<=2*‖wV k b‖:=by
     calc
      ‖qu k x b-qu k a b‖<=‖qu k x b‖+‖qu k a b‖:=nS _ _
      _=‖wV k b‖+‖wV k b‖:=by simp only[qu,cSmd,nM,qb,e]
      _=2*‖wV k b‖:=A
    calc
     ‖qu k x b-qu k a b‖^2<=(2*‖wV k b‖)^2:=pLP (P _) r 2
     _=4*‖wV k b‖^2:=by ring)
   n (B λ b=>by
    have g:Continuous (λ x:J=>‖qu k x b-qu k a b‖^2):=(((cfC.comp (cId.inner H).neg).smul H).sub H).norm.pow 2;simpa only[sub_self,nZ,zero_pow (by norm_num:2≠0)] using (g.continuousAt (x:=a)).tendsto)
 have f:=(Metric.tendsto_nhds.mp p) (h^2) X;filter_upwards [f] with x m;rw[Real.dist_eq,sub_zero,aON (Y λ _=>Q _)] at m;have s:dist (qX k x) (qX k a)^2=∫ b:J,‖qu k x b-qu k a b‖^2:=by
  rw[dist_eq_norm];dsimp only[qX];rw[← map_sub,(FT).symm.norm_map];have q:(qj k x).toLp (qu k x)-(qj k a).toLp (qu k a)=q6 (qu k x-qu k a):=by
   apply Lp.ext
   filter_upwards [Lp.coeFn_sub ((qj k x).toLp (qu k x)) ((qj k a).toLp (qu k a)),(qj k x).cL,(qj k a).cL,qm ((qj k x).sub (qj k a))]
    with b h1 h2 h3 h4
   rw[h1,Pi.sub_apply,h2,h3,h4,Pi.sub_apply]
  rw[q,w6 ((qj k x).sub (qj k a))];rfl
 have d:dist (qX k x) (qX k a)^2<h^2:=s.trans_lt m;nlinarith only[d,dist_nonneg (x:=qX k x) (y:=qX k a),c]
lemma qA (k:ℤ) (f:L2R3):((wX k f:L2R3):J->V)=ᵐ[vl] λ x=>⟪qX k x,f⟫_V:=by set b:L2R3:=FT f;have p:Integrable (λ a:J=>wV k a*(b:J->V) a) vl:=(by have q:=L2.integrable_inner (𝕜:=V) ((zp k).toLp (wV k)) b;refine q.norm.mono' ((wb k).aM.mul (lpA b)) ?_;filter_upwards [(zp k).cL] with a c;rw[c,RCLike.inner_apply',nM,nM,RCLike.norm_conj,mK]);have d:MemLp (λ a:J=>wV k a*(b:J->V) a) 2 vl:=qJ (wV k) (wb k).aM (va k) b;have g:wX k f=(FT).symm (d.toLp (λ a=>wV k a*(b:J->V) a)):=rfl;rw[g];refine (qt p d).mono λ x hx=>?_;dsimp only;rw[hx,fIv];have h:⟪qX k x,f⟫_V=⟪(qj k x).toLp (qu k x),b⟫_V:=(by dsimp only[qX,b];rw[← (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply]);rw[h,L2.inner_def];refine iCA ?_;filter_upwards [(qj k x).cL] with a c;rw[c,RCLike.inner_apply',qu];have n:sR (wV k a)=wV k a:=cCjR _;have m:sR (fC (-⟪x,a⟫_O):V)=(fC ⟪a,x⟫_O:V):=(by rw[fCa,fCa,← Complex.exp_conj];congr 1;push_cast;simp only[map_mul,map_neg,cCjR,Complex.conj_I,map_ofNat,real_inner_comm x a];ring);simp only[cSmd,map_mul,m,n];ring
lemma qi (ψ:SW J V) (j:W) (x:J):(LineDeriv.lineDerivOp (e3 j) ψ:J->V) x=fderiv O (ψ:J->V) x (e3 j):=
 SchwartzMap.lineDerivOp_apply_eq_fderiv (e3 j) ψ x
lemma wa (j:W) (ψ:SW J V) (ξ:J):𝓕 (λ x:J=>fderiv O (ψ:J->V) x (e3 j)) ξ=((2*π*ξ j:O):V)*cI*𝓕 (ψ:J->V) ξ:=by
 let b:SW J V:=LineDeriv.lineDerivOp (e3 j) ψ;have a:(b:J->V)=λ x=>fderiv O (ψ:J->V) x (e3 j):=funext λ x=>qi ψ j x;have h:=congr_arg (λ f:SW J V=>f ξ) (SchwartzMap.fourier_lineDerivOp_eq ψ (e3 j));have d:Function.HasTemperateGrowth (λ y:J=>⟪y,e3 j⟫_O):=((innerSL O).flip (e3 j)).hasTemperateGrowth;have c:⟪ξ,e3 j⟫_O=ξ j:=(by simp[e3,EuclideanSpace.inner_single_right]);rw[← a]
 calc
  𝓕 (b:J->V) ξ=(𝓕 b:SW J V) ξ:=(congrFun (sFC b) ξ).symm
  _=((2*π*cI) • (SchwartzMap.smulLeftCLM V (λ y:J=>⟪y,e3 j⟫_O) (𝓕 ψ))) ξ:=h
  _=((2*π*ξ j:O):V)*cI*𝓕 (ψ:J->V) ξ:=by
    simp only[smul_apply,SchwartzMap.smulLeftCLM_apply_apply d,sFC,c,cRS,sEM]
    push_cast;ring
lemma zw (k:ℤ) (j:W) (ψ:SW J V) (x:J):fderiv O (λ y:J=>𝓕⁻ (λ ξ=>(ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 (ψ:J->V) ξ) y) x (e3 j)=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (ψ:J->V) ξ) x:=by
 let c:SW J V:=SchwartzMap.smulLeftCLM V (ψScaledS k:J->V) (𝓕 ψ);let b:SW J V:=𝓕⁻ c;have h:∀ξ:J,(c:J->V) ξ=(ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 (ψ:J->V) ξ:=λ ξ=>by
  dsimp only[c];rw[SchwartzMap.smulLeftCLM_apply_apply (ψScaledS k).hasTemperateGrowth,sEM,
   congrFun (sFC ψ) ξ];rfl
 have q:(b:J->V)=λ y=>𝓕⁻ (λ ξ=>(ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 (ψ:J->V) ξ) y:=(by ext y;dsimp only[b];rw[congrFun (sFI c) y];exact congr_arg (λ f:J->V=>𝓕⁻ f y) (funext h));let a:SW J V:=LineDeriv.lineDerivOp (e3 j) b;have m:(a:J->V)=λ y=>fderiv O (b:J->V) y (e3 j):=funext λ y=>qi b j y;have n:∀ξ:J,𝓕 (b:J->V) ξ=(c:J->V) ξ:=λ ξ=>(by have g:=congr_arg (λ f:SW J V=>f ξ) ((FourierTransform.fourierCLE V (SW J V)).apply_symm_apply c);change (𝓕 b:SW J V) ξ=(c:J->V) ξ at g;rwa[congrFun (sFC b) ξ] at g);have p:𝓕 (a:J->V)=λ ξ=>mD k j ξ*𝓕 (ψ:J->V) ξ:=(by ext ξ;rw[m,wa j b ξ,n ξ,h ξ,mD];ring);have d:=congr_arg (λ f:SW J V=>f x) ((FourierTransform.fourierCLE V (SW J V)).symm_apply_apply a);change (𝓕⁻ (𝓕 a):SW J V) x=(a:J->V) x at d;rw[congrFun (sFI _) x,sFC,p,m,q] at d;exact d.symm
lemma qE (k:ℤ) (j:W) (ψ:SW J V) (x:J):(∫ y:J,wW k j (x-y)*(ψ:J->V) y)=𝓕⁻ (λ ξ=>mD k j ξ*𝓕 (ψ:J->V) ξ) x:=by have c:Integrable (𝓕 (ψ:J->V)) vl:=(by rw[← sFC ψ];exact (𝓕 ψ).integrable);have f:Integrable (uncurry λ y ξ:J=>fC ⟪ξ,x-y⟫_O • (mD k j ξ*(ψ:J->V) y)) (vl.prod vl):=(by have a:ASM (uncurry λ y ξ:J=>fC ⟪ξ,x-y⟫_O • (mD k j ξ*(ψ:J->V) y)) (vl.prod vl):=(cfC.comp (cSnd.inner (H.sub cFst))).aM.smul (((wd k j).comp cSnd).aM.mul (ψ.cn.comp cFst).aM);have m:Integrable (mD k j) vl:=(by have b:mD k j=λ ξ=>((2:O)^k:V)*(vQ j:J->V) (((2:O)^k)⁻¹ • ξ):=funext λ ξ=>vo k j ξ;rw[b];exact ((vQ j).integrable.comp_smul (by positivity:((2:O)^k)⁻¹≠0)).cM _);refine (ψ.integrable.norm.mul_prod m.norm).mono' a (B λ p=>?_);show ‖fC ⟪p.2,x-p.1⟫_O • (mD k j p.2*(ψ:J->V) p.1)‖<=‖(ψ:J->V) p.1‖*‖mD k j p.2‖;rw[cSmd,nM,qb,e,nM,mK]);have h:∀y:J,wW k j (x-y)*(ψ:J->V) y=∫ ξ:J,fC ⟪ξ,x-y⟫_O • (mD k j ξ*(ψ:J->V) y):=λ y=>(by rw[v8 k j (x-y),fIv,← integral_mul_const];refine iCA (B λ ξ=>?_);dsimp only;simp only[cSmd];ring);simp_rw[h];rw[integral_integral_swap f,fIv];refine iCA (B λ ξ=>?_);dsimp only;rw[rFe];have g:fC ⟪ξ,x⟫_O • (mD k j ξ*∫ y:J,fC (-⟪y,ξ⟫_O) • (ψ:J->V) y)=∫ y:J,(fC ⟪ξ,x⟫_O:V)*mD k j ξ*(fC (-⟪y,ξ⟫_O) • (ψ:J->V) y):=(by rw[iCM];simp only[cSmd,mAs]);rw[g];refine iCA (B λ y=>?_);dsimp only;simp only[cSmd];have d:(fC ⟪ξ,x-y⟫_O:V)=(fC ⟪ξ,x⟫_O:V)*(fC (-⟪y,ξ⟫_O):V):=(by rw[fCa,fCa,fCa,← Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y ξ];push_cast;ring);rw[d];ring
lemma ww (k:ℤ) (j:W) (ψ:SW J V) (x:J):(∫ y:J,wW k j (x-y)*(ψ:J->V) y)=q8 k (λ y=>fderiv O (ψ:J->V) y (e3 j)) x:=by let b:SW J V:=LineDeriv.lineDerivOp (e3 j) ψ;have a:(b:J->V)=λ y=>fderiv O (ψ:J->V) y (e3 j):=funext λ y=>qi ψ j y;rw[← a,wY k b x,qE k j ψ x];refine congr_arg (λ f:J->V=>𝓕⁻ f x) (funext λ c=>?_);rw[a,wa j ψ c,mD,ψBump_eq_diff k c];ring
lemma zf {p:O} (hp:1<p) {K h:J->V} (hK_cont:Continuous K) (hKp:Integrable (λ z:J=>‖K z‖^p) vl) (hh1:Integrable h vl):Integrable (λ x:J=>‖∫ y:J,K (x-y)*h y‖^p) vl/\∫ x:J,‖∫ y:J,K (x-y)*h y‖^p<=(∫ z:J,‖K z‖^p)*(∫ y:J,‖h y‖)^p:=by
 have a:0<p:=L0;have r:Real.HolderConjugate p (p/(p-1)):=(by refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩;field_simp[sub_ne_zero.mpr hp.ne'];ring);set q:O:=p/(p-1);have S:0<q:=div_pos a (sub_pos.mpr hp);have T:ASM (λ x:J=>∫ y:J,K (x-y)*h y) vl:=((hK_cont.comp (cFst.sub cSnd)).aM.mul hh1.aM.comp_snd).integral_prod_right';have b:∀x:J,eR (‖∫ y:J,K (x-y)*h y‖^p)<=(∫⁻ y:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:J,‖h y‖ₑ)^(p-1):=λ x=>by
  have M:eR ‖∫ y:J,K (x-y)*h y‖<=∫⁻ y:J,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))*(‖h y‖ₑ^(1/q)):=(by rw[eRN];refine (enorm_integral_le_lintegral_enorm _).trans (lM λ y=>?_);rw[enorm_mul,eRN,mAs];refine mM' L (le_of_eq ?_);symm;rw[← ENNReal.rpow_add_of_nonneg (1/p) (1/q) X X,one_div,one_div,r.inv_add_inv_eq_one,eR1']);have s:∫⁻ y:J,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))*(‖h y‖ₑ^(1/q))<=(∫⁻ y:J,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))^p)^(1/p)*(∫⁻ y:J,(‖h y‖ₑ^(1/q))^q)^(1/q):=ENNReal.lintegral_mul_le_Lp_mul_Lq vl r (((hK_cont.comp (H.sub cId)).norm.mB.ennreal_ofReal.aemeasurable).mul (hh1.aM.enorm.pow_const (1/p))) (hh1.aM.enorm.pow_const (1/q));have g:(∫⁻ y:J,(eR ‖K (x-y)‖*‖h y‖ₑ^(1/p))^p)=∫⁻ y:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ:=lC λ y=>(by rw[eM _ _ a.le,← eRM',one_div_mul_cancel a.ne',eR1',eRp (P _) a.le]);have f:(∫⁻ y:J,(‖h y‖ₑ^(1/q))^q)=∫⁻ y:J,‖h y‖ₑ:=lC λ y=>by rw[← eRM',one_div_mul_cancel S.ne',eR1']
  rw[g,f] at s;have c:=M.trans s;have n:=eL c a.le;rw[eRp (P _) a.le,eM _ _ a.le,← eRM',← eRM',one_div_mul_cancel a.ne',eR1',
   show (1/q)*p=p-1 by dsimp only[q];field_simp[a.ne',sub_ne_zero.mpr hp.ne']] at n
  exact n
 have t:AEMeasurable (uncurry λ x y:J=>eR (‖K (x-y)‖^p)*‖h y‖ₑ) (vl.prod vl):=(((hK_cont.comp (cFst.sub cSnd)).norm.aM.aE.pow_const p).ennreal_ofReal).mul hh1.aM.enorm.comp_snd;have k:∫⁻ x:J,eR (‖∫ y:J,K (x-y)*h y‖^p)<=eR ((∫ z:J,‖K z‖^p)*(∫ y:J,‖h y‖)^p):=by
  calc
   ∫⁻ x:J,eR (‖∫ y:J,K (x-y)*h y‖^p)
    <=∫⁻ x:J,(∫⁻ y:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:J,‖h y‖ₑ)^(p-1):=lM b
   _=(∫⁻ x:J,∫⁻ y:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:J,‖h y‖ₑ)^(p-1):=lintegral_mul_const'' _ (AEMeasurable.lintegral_prod_right' t)
   _=(∫⁻ y:J,∫⁻ x:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ)*(∫⁻ y:J,‖h y‖ₑ)^(p-1):=by rw[lSwp t]
   _=((∫⁻ z:J,eR (‖K z‖^p))*(∫⁻ y:J,‖h y‖ₑ))*(∫⁻ y:J,‖h y‖ₑ)^(p-1):=by
     congr 1
     have w:∀y:J,∫⁻ x:J,eR (‖K (x-y)‖^p)*‖h y‖ₑ=(∫⁻ z:J,eR (‖K z‖^p))*‖h y‖ₑ:=λ y=>by
      have u:Msb (λ x:J=>eR (‖K (x-y)‖^p)):=(((hK_cont.comp (cId.sub H)).norm.mB).pow_const p).ennreal_ofReal
      rw[lintegral_mul_const _ u,lintegral_sub_right_eq_self (λ z=>eR (‖K z‖^p)) y]
     simp_rw[w]
     have v:(∫⁻ z:J,eR (‖K z‖^p))≠⊤:=by
      rw[← eFi hKp (B λ _=>G (P _) _)]
      exact eNt
     exact lCM _ _ v
   _=eR ((∫ z:J,‖K z‖^p)*(∫ y:J,‖h y‖)^p):=by
     have N:(∫⁻ y:J,‖h y‖ₑ)*(∫⁻ y:J,‖h y‖ₑ)^(p-1)=(∫⁻ y:J,‖h y‖ₑ)^p:=by
      conv_lhs=>lhs;rw[← eR1' (∫⁻ y:J,‖h y‖ₑ)]
      rw[← ENNReal.rpow_add_of_nonneg 1 (p-1) U L0,show (1:O)+(p-1)=p by ring]
     rw[mAs,N,← eFi hKp (B λ _=>G (P _) _),← ofReal_integral_norm_eq_lintegral_enorm hh1,eRp (Y λ _=>P _) a.le,← eRm (Y λ _=>G (P _) _)]
 have m:Integrable (λ x:J=>‖∫ y:J,K (x-y)*h y‖^p) vl:=by
  refine ⟨(T.norm.aE.pow_const p).aM,?_⟩;rw[hasFiniteIntegral_iff_enorm];have d:(∫⁻ x:J,‖‖∫ y:J,K (x-y)*h y‖^p‖ₑ)=∫⁻ x:J,eR (‖∫ y:J,K (x-y)*h y‖^p):=lC λ x=>by rw[← eRN,rN (G (P _) _)]
  rw[d];exact k.trans_lt ENNReal.ofReal_lt_top
 refine ⟨m,?_⟩;rw[← eFi m (B λ _=>G (P _) _)] at k;exact (ENNReal.ofReal_le_ofReal_iff (mN (Y λ _=>G (P _) _) (G (Y λ _=>P _) _))).mp k
lemma zO {p:O} (hp:1<p) {K h:J->V} (hK1:Integrable K vl) (hK_cont:Continuous K) (hh_cont:Continuous h) (hhp:Integrable (λ z:J=>‖h z‖^p) vl):Integrable (λ x:J=>‖∫ y:J,K (x-y)*h y‖^p) vl/\∫ x:J,‖∫ y:J,K (x-y)*h y‖^p<=(∫ z:J,‖K z‖)^p*∫ y:J,‖h y‖^p:=by have a:∀x:J,(∫ y:J,K (x-y)*h y)=∫ u:J,h (x-u)*K u:=λ x=>(by have b:=integral_sub_left_eq_self (λ y:J=>K (x-y)*h y) vl x;rw[← b];refine iCA (B λ u=>by dsimp only;rw[sub_sub_cancel,mK]));simp_rw[a];rw[mK];exact zf hp hh_cont hhp hK1
def qM (f:SW J V):SW J V:=
 SchwartzMap.smulLeftCLM V (λ x:J=>((‖(f:J->V) x‖^4:O):V)) f
lemma wS (f:SW J V) (x:J):(qM f:J->V) x=((‖(f:J->V) x‖^4:O):V)*(f:J->V) x:=by have d:Function.HasTemperateGrowth (λ y:J=>sR ((f:J->V) y)):=Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp f.hasTemperateGrowth;have c:Function.HasTemperateGrowth (λ y:J=>((‖(f:J->V) y‖^2:O):V)):=(by have a:(λ y:J=>((‖(f:J->V) y‖^2:O):V))=λ y=>(f:J->V) y*sR ((f:J->V) y):=(by ext y;rw[Complex.mul_conj',Complex.ofReal_pow]);rw[a];exact f.hasTemperateGrowth.mul d);have b:Function.HasTemperateGrowth (λ y:J=>((‖(f:J->V) y‖^4:O):V)):=(by have a:(λ y:J=>((‖(f:J->V) y‖^4:O):V))=(λ y:J=>((‖(f:J->V) y‖^2:O):V))^2:=(by ext y;simp only[Pi.pow_apply];push_cast;ring);rw[a];exact c.pow 2);unfold qM;rw[SchwartzMap.smulLeftCLM_apply_apply b f x];simp only[sEM]
lemma wA {S:Set O} {g:O->L2R3} (hg:ContinuousOn g S):ContinuousOn (λ t:O=>q0 t (g t)) S:=by
 intro a b;rw[ContinuousWithinAt,Metric.tendsto_nhds];intro c d;have m:=(Metric.continuousAt_iff'.mp ((qZ (g a)).continuousAt (x:=a))) (c/2) (half_pos d);have k:=(Metric.tendsto_nhds.mp (hg a b)) (c/2) (half_pos d);filter_upwards [nhdsWithin_le_nhds m,k] with t f h;rw[dist_eq_norm]
 calc
  ‖q0 t (g t)-q0 a (g a)‖
   =‖q0 t (g t-g a)+(q0 t (g a)-q0 a (g a))‖:=by rw[map_sub];congr 1;abel
  _<=‖q0 t (g t-g a)‖+‖q0 t (g a)-q0 a (g a)‖:=nA _ _
  _=dist (g t) (g a)+dist (q0 t (g a)) (q0 a (g a)):=by rw[(q0 t).norm_map,dist_eq_norm,dist_eq_norm]
  _<c/2+c/2:=add_lt_add h f
  _=c:=add_halves c
lemma wI {g:O->L2R3} (hg:Continuous g):Continuous (λ t:O=>q0 t (g t)):=
 continuousOn_univ.mp (wA hg.cO)
lemma w5 {g:O->L2R3} (hg:Integrable g vl) (a:O):Continuous (λ t:O=>∫ τ in a..t,g τ):=by
 have m:Continuous (λ t:O=>∫ τ in a..t,‖g τ‖):=intervalIntegral.continuous_primitive (λ _ _=>hg.norm.intervalIntegrable) a;rw[Metric.continuous_iff] at m ⊢;intro b n h;obtain ⟨p,k,d⟩:=m b n h;refine ⟨p,k,λ t ht=>?_⟩;have f:=d t ht;rw[dist_eq_norm,sub_eq_add_neg,add_comm,← iIS a b,intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable];rw[Real.dist_eq,sub_eq_add_neg,add_comm,← iIS a b,intervalIntegral.integral_add_adjacent_intervals hg.norm.intervalIntegrable hg.norm.intervalIntegrable] at f;rcases le_total b t with c | c
 ·exact (intervalIntegral.norm_integral_le_integral_norm c).trans_lt ((le_abs_self _).trans_lt f)
 ·rw[iIS,norm_neg]
  rw[iIS,abs_neg] at f;exact (intervalIntegral.norm_integral_le_integral_norm c).trans_lt ((le_abs_self _).trans_lt f)
lemma vm {l:O} (s:Sln l):ContinuousOn (wZ s) (Icc (-l) l):=by
 have m:IgO (λ a=>q0 (-a) (qG s a)) (Icc (-l) l) vl:=qh (w4 s);have h:ContinuousOn (λ t=>∫ a in (0:O)..t,q0 (-a) (qG s a)) (Icc (-l) l):=by
  have n:Integrable (λ a=>(Icc (-l) l).indicator (λ a=>q0 (-a) (qG s a)) a) vl:=(iiIff mIcc).mpr m;have g:=w5 n 0;refine g.cO.congr λ t ht=>?_;have f:(0:O)∈Icc (-l) l:=⟨by linarith[ht.1,ht.2],by linarith[ht.1,ht.2]⟩;refine intervalIntegral.integral_congr λ a hτ=>?_;have b:a∈Icc (-l) l:=by
   rcases le_total 0 t with d | c
   ·rw[uIcc_of_le d] at hτ;exact ⟨f.1.trans hτ.1,hτ.2.trans ht.2⟩
   ·rw[uIcc_of_ge c] at hτ;exact ⟨ht.1.trans hτ.1,hτ.2.trans f.2⟩
  rw[iM b]
 have k:ContinuousOn (λ t=>q0 t (wZ s 0)-cI • q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))) (Icc (-l) l):=(qZ (wZ s 0)).cO.sub ((continuousOn_const:ContinuousOn (λ _:O=>cI) (Icc (-l) l)).smul (wA h));exact k.congr λ t ht=>v0 s ht
lemma qB {α β:Type*} [TopologicalSpace α] [MS α] [OpensMeasurableSpace α] [TopologicalSpace β] [MS β] [BorelSpace β] [Zero β] {S:Set α} (hS:MsS S) {g:α->β} (hg:ContinuousOn g S):Msb (S.indicator g):=by
 refine measurable_of_isOpen λ U hU=>?_;have d:IsOpen ((Subtype.val:S->α) ⁻¹' (g ⁻¹' U)):=(continuousOn_iff_continuous_restrict.mp hg).isOpen_preimage U hU;rw[isOpen_induced_iff] at d;obtain ⟨V,a,b⟩:=d;have f:S.indicator g ⁻¹' U=(S ∩ V) ∪ (Sᶜ ∩ {x:α | (0:β)∈U}):=by
  ext x
  by_cases hx:x∈S
  ·simp only[mem_preimage,iM hx,mem_union,mem_inter_iff,mem_compl_iff,not_true_eq_false,false_and,or_false,hx,true_and]
   have c:(⟨x,hx⟩:S)∈(Subtype.val:S->α) ⁻¹' V↔(⟨x,hx⟩:S)∈(Subtype.val:S->α) ⁻¹' (g ⁻¹' U):=(by rw[b]);exact c.symm
  ·simp only[mem_preimage,iNM hx,mem_union,mem_inter_iff,mem_compl_iff,hx,false_and,false_or,not_false_eq_true,true_and,Set.mem_ofPred_eq]
 rw[f];exact (hS.inter a.measurableSet).union (hS.compl.inter (MeasurableSet.const _))
end
lemma grad_Pdy_L6_integrableOn {l a b:O} (ha:-l<=a) (hb:b<=l) (s:Sln l) (k:ℤ) (j:W):IgO (λ t=>(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)) (Icc a b) vl:=by
 have N:Icc a b⊆Icc (-l) l:=sIs ha hb;have u1:∀(k:ℤ) (j:W) (t:O),t∈Icc a b->∀y:J,fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)=∫ z:J,wW k j (y-z)*s.u t z:=λ k j t ht y=>(by obtain ⟨q,h⟩:=s.schwartz t (N ht);have pf:(λ x:J=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x)=λ x=>𝓕⁻ (λ ξ=>(ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 (q:J->V) ξ) x:=(by ext x;refine congr_arg (λ f:J->V=>𝓕⁻ f x) (funext λ ξ=>?_);rw[← ψBump_eq_diff k ξ,h]);rw[pf,zw k j q y,← qE k j q y];exact iCA (B λ z=>by dsimp only;rw[h]));have p6:∀(k:ℤ) (j:W) (t:O),t∈Icc a b->((zy k j (wZ s t):L2R3):J->V)=ᵐ[vl] λ y=>fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j):=λ k j t ht=>(by obtain ⟨q,h⟩:=s.schwartz t (N ht);have ui:wZ s t=q.toLp 2 vl:=(by apply Lp.ext;filter_upwards [vk s (N ht),SchwartzMap.coeFn_toLp q 2 vl] with x g n;rw[g,n,h]);rw[ui];refine (qH (mD k j) (wd k j).aM (wK k j) q).mono λ y hy=>?_;dsimp only[zy];rw[hy,← qE k j q y,u1 k j t ht y];exact iCA (B λ z=>by dsimp only;rw[h]));have pr:∀(k:ℤ) (j:W),IgO (λ t=>(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)) (Icc a b) vl:=by
  intro k j;let w:O->L2R3:=λ t=>zy k j (wZ s t);have ph:ContinuousOn w (Icc a b):=((zy k j).cn.comp_continuousOn (vm s)).mono N;obtain ⟨h5,r⟩:=isCompact_Icc.exists_bound_of_continuousOn ph;set d:O:=max h5 0;have v3:0<=d:=lMR _ _;set c:O:=‖qX k (0:J)‖;have p0:∀y:J,‖qX k y‖=c:=λ y=>(by dsimp only[c,qX];rw[(FT).symm.norm_map,(FT).symm.norm_map];have m:∀z:J,‖(qj k z).toLp (qu k z)‖^2=∫ ξ:J,‖wV k ξ‖^2:=λ z=>(by have g:(qj k z).toLp (qu k z)=q6 (qu k z):=(by apply Lp.ext;exact (qj k z).cL.trans (qm (qj k z)).symm);rw[g,w6 (qj k z)];refine iCA (B λ ξ=>?_);dsimp only[qu];rw[cSmd,nM,qb,e]);have g:=m y;have n:=m 0;nlinarith only[g,n,P ((qj k y).toLp (qu k y)),P ((qj k 0).toLp (qu k 0))]);let v:O->J->V:=λ t y=>⟪qX k y,w t⟫_V;have u6:∀t∈Icc a b,(λ y=>fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j))=ᵐ[vl] v t:=λ t ht=>(by have g:wX k (w t)=w t:=qW k j (wZ s t);have n:=qA k (w t);rw[g] at n;exact (p6 k j t ht).symm.trans n);have ut:Msb (uncurry λ t y=>(Icc a b).indicator (λ t=>v t y) t):=(by have uo:ContinuousOn (uncurry v) (Icc a b ×ˢ univ):=((qN k).comp cSnd).cO.inner (ph.comp continuousOn_fst (λ _ hp=>hp.1));have h3:(uncurry λ t y=>(Icc a b).indicator (λ t=>v t y) t)=(Icc a b ×ˢ univ).indicator (uncurry v):=(by ext ⟨t,y⟩;by_cases ht:t∈Icc a b <;> simp[ht]);rw[h3];exact qB (mIcc.prod MeasurableSet.univ) uo);have py:Msb (λ t:O=>(∫⁻ y:J,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6))^(1/3:O)):=(Measurable.lintegral_prod_right' (f:=λ p:O × J=>eR (‖(Icc a b).indicator (λ t=>v t p.2) p.1‖^6)) (eOR.mB.comp ((cNm ut).pow_const 6))).pow_const _;have pv:∀t∈Icc a b,(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)=((∫⁻ y:J,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6))^(1/3:O)).toReal:=λ t ht=>by
   have T:∀y:J,‖v t y‖<=c*d:=λ y=>by
    dsimp only[v]
    calc
     ‖⟪qX k y,w t⟫_V‖<=‖qX k y‖*‖w t‖:=nILN _ _
     _=c*‖w t‖:=by rw[p0 y]
     _<=c*d:=Z ((r t ht).trans (lML _ _)) (P _)
   have S:Integrable (λ y:J=>‖v t y‖^2) vl:=(by have g:((w t:L2R3):J->V)=ᵐ[vl] v t:=(by have M:=qA k (w t);rwa[qW] at M);exact (lpM (w t)).norm.integrable_sq.congr (g.mono λ y hy=>by dsimp only;rw[hy]));have uh:Integrable (λ y:J=>‖v t y‖^6) vl:=(S.cM ((c*d)^4)).mono' ((((qN k).inner H).norm.pow 6).aM) (B λ y=>by
      rw[rN X];have h4:‖v t y‖^4<=(c*d)^4:=pLP (P _) (T y) 4
      calc
       ‖v t y‖^6=‖v t y‖^4*‖v t y‖^2:=A
       _<=(c*d)^4*‖v t y‖^2:=F h4 (Q _))
   have hn:∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6=∫ y:J,‖v t y‖^6:=iCA ((u6 t ht).mono λ y hy=>by dsimp only at hy ⊢;rw[hy])
   rw[hn];have uv:(∫⁻ y:J,eR (‖(Icc a b).indicator (λ t=>v t y) t‖^6))=eR (∫ y:J,‖v t y‖^6):=(by simp_rw[iM ht];exact (eFi uh (B λ _=>X)).symm);rw[uv,eRp (Y λ _=>X) U,toR (G (Y λ _=>X) _)]
  have up:∀t∈Icc a b,(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)<=((c*d)^4*d^2)^(1/3:O):=λ t ht=>by
   have T:∀y:J,‖v t y‖<=c*d:=λ y=>by
    dsimp only[v]
    calc
     ‖⟪qX k y,w t⟫_V‖<=‖qX k y‖*‖w t‖:=nILN _ _
     _=c*‖w t‖:=by rw[p0 y]
     _<=c*d:=Z ((r t ht).trans (lML _ _)) (P _)
   have S:Integrable (λ y:J=>‖v t y‖^2) vl:=(by have g:((w t:L2R3):J->V)=ᵐ[vl] v t:=(by have M:=qA k (w t);rwa[qW] at M);exact (lpM (w t)).norm.integrable_sq.congr (g.mono λ y hy=>by dsimp only;rw[hy]));have pm:∫ y:J,‖v t y‖^2=‖w t‖^2:=by
    have g:((w t:L2R3):J->V)=ᵐ[vl] v t:=(by have M:=qA k (w t);rwa[qW] at M);have n:eLpNorm (w t:J->V) 2 vl=(∫⁻ y:J,eR (‖(w t:J->V) y‖^2))^(1/2:O):=(by rw[eLpR U U];simp only[eTN];congr 1;refine lC λ y=>(by rw[← eRN,eRp (P _) U,rP2]));have m:‖w t‖^2=∫ y:J,‖(w t:J->V) y‖^2:=by
     rw[lpN,← ENNReal.toReal_pow,n,← eRnc,← eRM',
      show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
      ← eFi (lpM (w t)).norm.integrable_sq (B λ _=>Q _),
      toR (Y λ _=>Q _)]
    rw[m];exact iCA (g.symm.mono λ y hy=>by dsimp only;rw[hy])
   have hn:∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6=∫ y:J,‖v t y‖^6:=iCA ((u6 t ht).mono λ y hy=>by dsimp only at hy ⊢;rw[hy])
   rw[hn];refine rLP (Y λ _=>X) ?_ U
   calc
    ∫ y:J,‖v t y‖^6
     <=∫ y:J,(c*d)^4*‖v t y‖^2:=iMN (B λ _=>X) (S.cM _) (B λ y=>by
        dsimp only
        have h4:‖v t y‖^4<=(c*d)^4:=pLP (P _) (T y) 4
        calc
         ‖v t y‖^6=‖v t y‖^4*‖v t y‖^2:=A
         _<=(c*d)^4*‖v t y‖^2:=F h4 (Q _))
    _=(c*d)^4*‖w t‖^2:=by rw[iCM,pm]
    _<=(c*d)^4*d^2:=Z (pLP (P _) ((r t ht).trans (lML _ _)) 2) X
  refine (iOC (hs:=measure_Icc_lt_top.ne) (C:=((c*d)^4*d^2)^(1/3:O))).mono' ?_ ?_
  ·exact (py.ennreal_toReal.aestronglyMeasurable.restrict).congr (aRoM mIcc λ t ht=>(pv t ht).symm)
  ·exact aRoM mIcc λ t ht=>(by rw[rN (G (Y λ _=>X) _)];exact up t ht)
 exact pr k j
end KH
namespace OMA.Energy3D
open OMA.CA Real Function
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)
noncomputable def av (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 SchwartzMap.evalCLM O J ℂ (e3 j) (SchwartzMap.fderivCLM O J ℂ f)
lemma schwartz_integrable_pow (f:SW J V) (k:ℕ) (hk:1<=k):Integrable (λ x:J=>‖f x‖^k) vl:=by
 obtain ⟨C,d⟩:=f.decay' 0 0;have c:Integrable (λ x:J=>‖f x‖) vl:=f.integrable.norm;refine (c.cM (C^(k-1))).mono' (c.aM.pow k) (Eventually.of_forall λ x=>?_);have b:‖f x‖<=C:=by change ‖f.toFun x‖<=C;simpa using d x
 rw[rN (pNN (P _) k)];have a:‖f x‖^k=‖f x‖^(k-1)*‖f x‖:=by
  cases k with
  | zero=>omega
  | succ m=>simp[pow_succ]
 rw[a];exact F (pLP (P _) b (k-1)) (P _)
end OMA.Energy3D
namespace LT
open OMA.CA Real Function
open MeasureTheory Set Filter Topology FourierTransform NLSCritical
open scoped ENNReal NNReal ContDiff
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev e3 (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)
noncomputable def φBump (ξ : R3) : ℝ := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
noncomputable def ψBump (ξ : R3) : ℝ := φBump ξ - φBump ((2 : ℝ) • ξ)
noncomputable def ψFatBump (ξ : R3) : ℝ := φBump ((2 : ℝ)⁻¹ • ξ) - φBump ((4 : ℝ) • ξ)
lemma φBump_nonneg (ξ:J):0<=φBump ξ:=Real.smoothTransition.nonneg _
lemma φBump_le_one (ξ:J):φBump ξ<=1:=Real.smoothTransition.le_one _
lemma φBump_eq_one {ξ:J} (h:‖ξ‖<=1):φBump ξ=1:=by
 apply Real.smoothTransition.one_of_one_le;have a:‖ξ‖^2<=1:=by nlinarith[P ξ]
 linarith
lemma φBump_eq_zero {ξ:J} (h:2<=‖ξ‖):φBump ξ=0:=by
 apply Real.smoothTransition.zero_of_nonpos;have a:4<=‖ξ‖^2:=by nlinarith[P ξ]
 linarith
lemma ψBump_eq_zero_of_le {ξ:J} (h:‖ξ‖<=1/2):ψBump ξ=0:=by unfold ψBump;have h1:φBump ξ=1:=φBump_eq_one K;have h2:φBump ((2:O) • ξ)=1:=(by apply φBump_eq_one;rw[nU,Real.norm_ofNat];linarith);linarith
lemma ψBump_eq_zero_of_ge {ξ:J} (h:2<=‖ξ‖):ψBump ξ=0:=by unfold ψBump;have h1:φBump ξ=0:=φBump_eq_zero h;have h2:φBump ((2:O) • ξ)=0:=(by apply φBump_eq_zero;rw[nU,Real.norm_ofNat];linarith);linarith
lemma ψFatBump_eq_one {ξ:J} (hlo:1/2<=‖ξ‖) (hhi:‖ξ‖<=2):ψFatBump ξ=1:=by unfold ψFatBump;have h1:φBump ((2:O)⁻¹ • ξ)=1:=(by apply φBump_eq_one;rw[nU,rN X];linarith);have h2:φBump ((4:O) • ξ)=0:=(by apply φBump_eq_zero;rw[nU,Real.norm_ofNat];linarith);linarith
lemma ψFatBump_eq_zero_of_le {ξ:J} (h:‖ξ‖<=1/4):ψFatBump ξ=0:=by unfold ψFatBump;have h1:φBump ((2:O)⁻¹ • ξ)=1:=(by apply φBump_eq_one;rw[nU,rN X];linarith);have h2:φBump ((4:O) • ξ)=1:=(by apply φBump_eq_one;rw[nU,Real.norm_ofNat];linarith);linarith
lemma ψFatBump_eq_zero_of_ge {ξ:J} (h:4<=‖ξ‖):ψFatBump ξ=0:=by unfold ψFatBump;have h1:φBump ((2:O)⁻¹ • ξ)=0:=(by apply φBump_eq_zero;rw[nU,rN X];linarith);have h2:φBump ((4:O) • ξ)=0:=(by apply φBump_eq_zero;rw[nU,Real.norm_ofNat];linarith);linarith
lemma ψFatBump_mul_ψBump (ξ:J):ψFatBump ξ*ψBump ξ=ψBump ξ:=by
 by_cases hlo:‖ξ‖<=1/2
 ·rw[ψBump_eq_zero_of_le hlo,C]
 ·by_cases hhi:2<=‖ξ‖
  ·rw[ψBump_eq_zero_of_ge hhi,C]
  ·rw[ψFatBump_eq_one K K,e]
lemma aQ:ContDiff O ∞ (λ ξ:J=>‖ξ‖^2):=by have h:(λ ξ:J=>‖ξ‖^2)=λ ξ=>inner O ξ ξ:=(by ext ξ;exact (real_inner_self_eq_norm_sq ξ).symm);rw[h];exact contDiff_id.inner O contDiff_id
lemma aOφBump:ContDiff O ∞ φBump:=by unfold φBump;exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub aQ).div_const 3)
lemma aXφBump:HasCompactSupport φBump:=by
 refine hCS (iCb (0:J) 2) ?_;intro ξ a;rw[Function.mem_support] at a;rw[mCb,dist_zero_right]
 by_contra hlt
 push_neg at hlt;exact a (φBump_eq_zero hlt.le)
lemma aOφBump_scaled (c:O):ContDiff O ∞ (λ ξ:J=>φBump (c • ξ)):=
 aOφBump.comp (contDiff_const_smul c)
lemma aXφBump_scaled {c:O} (hc:c≠0):HasCompactSupport (λ ξ:J=>φBump (c • ξ)):=by
 refine hCS (iCb (0:J) (2 / |c|)) ?_;intro ξ b;rw[Function.mem_support] at b;rw[mCb,dist_zero_right]
 by_contra hlt
 push_neg at hlt;have d:2<=‖c • ξ‖:=(by rw[nU,rNA];have a:0 < |c|:=abs_pos.mpr hc;have:=(div_lt_iff₀ a).mp hlt;linarith);exact b (φBump_eq_zero d)
noncomputable def al {f : R3 → ℂ} (hcs : HasCompactSupport f) (hcd:ContDiff O ∞ f):SW J ℂ:=
 hcs.toSchwartzMap hcd
noncomputable def φSchwartz : SchwartzMap R3 ℂ :=
 al (aXφBump.comp_left cO0) (Complex.ofRealCLM.contDiff.comp aOφBump)
lemma φSchwartz_apply (ξ:J):(φSchwartz:J->V) ξ=(φBump ξ:V):=rfl
noncomputable def φScaledS (M : ℝ) (hM : 0 < M) : SchwartzMap R3 ℂ :=
 al ((aXφBump_scaled (inv_ne_zero hM.ne')).comp_left cO0) (Complex.ofRealCLM.contDiff.comp (aOφBump_scaled M⁻¹))
lemma φScaledS_apply (M:O) (hM:0 < M) (ξ:J):(φScaledS M hM:J->V) ξ=(φBump (M⁻¹ • ξ):V):=rfl
noncomputable def ψSchwartz : SchwartzMap R3 ℂ :=
 φSchwartz-φScaledS (1/2) P0
lemma ψSchwartz_apply (ξ:J):(ψSchwartz:J->V) ξ=(ψBump ξ:V):=by simp only[ψSchwartz,SchwartzMap.sub_apply,φSchwartz_apply,φScaledS_apply,one_div,inv_inv,ψBump,Complex.ofReal_sub]
noncomputable def ψScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
 φScaledS ((2:O)^k) P0-φScaledS ((2:O)^(k-1)) P0
lemma ψScaledS_apply (k:ℤ) (ξ:J):(ψScaledS k:J->V) ξ=((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V):=by simp only[ψScaledS,SchwartzMap.sub_apply,φScaledS_apply,Complex.ofReal_sub]
lemma ψScaledS_eq_comp (k:ℤ) (ξ:J):(ψScaledS k:J->V) ξ=(ψSchwartz:J->V) (((2:O)^k)⁻¹ • ξ):=by rw[ψScaledS_apply,ψSchwartz_apply,ψBump];congr 2;rw[smul_smul];congr 1;have a:(2:O)^(k-1)=(2:O)^k/2:=(by rw[zpow_sub₀ (by norm_num:(2:O)≠0),zpow_one]);rw[a];field_simp
noncomputable def ψFatSchwartz : SchwartzMap R3 ℂ :=
 φScaledS 2 P0-φScaledS (1/4) P0
lemma ψFatSchwartz_apply (ξ:J):(ψFatSchwartz:J->V) ξ=(ψFatBump ξ:V):=by simp only[ψFatSchwartz,SchwartzMap.sub_apply,φScaledS_apply,one_div,inv_inv,ψFatBump,Complex.ofReal_sub]
noncomputable def ψFatScaledS (k : ℤ) : SchwartzMap R3 ℂ :=
 φScaledS ((2:O)^(k+1)) P0-φScaledS ((2:O)^(k-2)) P0
lemma ψFatScaledS_eq_comp (k:ℤ) (ξ:J):(ψFatScaledS k:J->V) ξ=(ψFatSchwartz:J->V) (((2:O)^k)⁻¹ • ξ):=by
 simp only[ψFatScaledS,SchwartzMap.sub_apply,φScaledS_apply,ψFatSchwartz_apply,ψFatBump,Complex.ofReal_sub];congr 2
 ·rw[smul_smul];congr 1
  rw[zpow_add₀ (by norm_num:(2:O)≠0),zpow_one];field_simp
 ·rw[smul_smul];congr 1
  rw[zpow_sub₀ (by norm_num:(2:O)≠0),show ((2:O)^(2:ℤ))=4 by norm_num];field_simp
lemma ψFatScaledS_mul_ψScaledS (k:ℤ) (ξ:J):(ψFatScaledS k:J->V) ξ*(ψScaledS k:J->V) ξ=(ψScaledS k:J->V) ξ:=by rw[ψFatScaledS_eq_comp,ψScaledS_eq_comp,ψFatSchwartz_apply,ψSchwartz_apply,← Complex.ofReal_mul,ψFatBump_mul_ψBump]
noncomputable def aa (j : Fin 3) (ξ : R3) : ℂ :=
 if ‖ξ‖<=1/8 then 0
 else (-cI*(ξ j:ℂ)/(2*π*((‖ξ‖^2:O):ℂ)))*(ψFatBump ξ:ℂ)
lemma ac (j:W) {ξ:J} (h:‖ξ‖<=1/4):aa j ξ=0:=by
 unfold aa;split_ifs with h8
 ·rfl
 ·rw[ψFatBump_eq_zero_of_le h,cO0,C]
lemma ab (j:W) {ξ:J} (h:4<=‖ξ‖):aa j ξ=0:=by
 unfold aa;split_ifs with h8
 ·rfl
 ·rw[ψFatBump_eq_zero_of_ge h,cO0,C]
lemma aP (j:W):ContDiff O ∞ (aa j):=by
 rw[contDiff_iff_contDiffAt];intro g
 by_cases h:‖g‖ < 1/4
 ·have b:IsOpen {a:J | ‖a‖ < 1/4}:=isOpen_lt cN H
  have n:aa j=ᶠ[𝓝 g] (λ _=>(0:V)):=(by filter_upwards [b.mem_nhds h] with a k;exact ac j k.le);exact (contDiffAt_const (c:=(0:V))).congr_of_eventuallyEq n
 ·push_neg at h
  have b:IsOpen {a:J | 1/8 < ‖a‖}:=isOpen_lt H cN;have p:(1/8:O) < ‖g‖:=K;have n:aa j=ᶠ[𝓝 g] (λ a:J=>(-cI:V)*(((a j/(2*π*‖a‖^2)*ψFatBump a:O):V))):=(by filter_upwards [b.mem_nhds p] with a k;unfold aa;rw[E (not_le.mpr k)];push_cast;ring);have d:(2*π*‖g‖^2:O)≠0:=X;have f:ContDiff O ∞ (λ a:J=>a j):=(EuclideanSpace.proj j:J →L[O] O).contDiff;have r:ContDiff O ∞ (λ a:J=>2*π*‖a‖^2):=
   contDiff_const.mul aQ
  have q:ContDiff O ∞ ψFatBump:=(aOφBump_scaled (2:O)⁻¹).sub (aOφBump_scaled 4);have m:ContDiffAt O ∞ (λ a:J=>a j/(2*π*‖a‖^2)*ψFatBump a) g:=(f.contDiffAt.div r.contDiffAt d).mul q.contDiffAt;have s:ContDiffAt O ∞ (λ a:J=>(-cI:V)*(((a j/(2*π*‖a‖^2)*ψFatBump a:O):V))) g:=
   contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp g m)
  exact s.congr_of_eventuallyEq n
lemma aY (j:W):HasCompactSupport (aa j):=by
 refine hCS (iCb (0:J) 4) ?_;intro ξ a;rw[Function.mem_support] at a;rw[mCb,dist_zero_right]
 by_contra hlt;push_neg at hlt
 exact a (ab j hlt.le)
noncomputable def ad (j : Fin 3) : SchwartzMap R3 ℂ :=
 al (aY j) (aP j)
lemma b1 (ξ:J):∑ j:W,(ad j:J->V) ξ*(2*π*cI*(ξ j:V))=(ψFatBump ξ:V):=by
 by_cases h:‖ξ‖<=1/4
 ·rw[ψFatBump_eq_zero_of_le h,cO0]
  exact fSZ λ j _=>(by change aa j ξ*_=0;rw[ac j h,zero_mul])
 ·push_neg at h
  have m:¬ ‖ξ‖<=1/8:=K;have a:((‖ξ‖^2:O):V)≠0:=(by have:(0:O) < ‖ξ‖^2:=X;exact_mod_cast this.ne');have c:(2*(π:V))≠0:=(by have:(0:O) < 2*π:=X;exact_mod_cast this.ne');have d:∀j:W,(ad j:J->V) ξ*(2*π*cI*(ξ j:V))=(((ξ j)^2:O):V)/((‖ξ‖^2:O):V)*(ψFatBump ξ:V):=λ j=>by
   change aa j ξ*_=_;unfold aa;rw[E m];have k:cI*cI=-1:=Complex.I_mul_I;have g:((‖ξ‖^2:O):V)=(‖ξ‖:V)^2:=by push_cast;rfl
   have f:(((ξ j)^2:O):V)=(ξ j:V)^2:=(by push_cast;rfl);rw[f];field_simp[a,c]
   linear_combination -(ξ j:V)^2*(ψFatBump ξ:V)*k
  simp_rw[d,← fSm,← Finset.sum_div];have b:∑ j:W,(((ξ j)^2:O):V)=((‖ξ‖^2:O):V):=(by rw[← Complex.ofReal_sum,EuclideanSpace.norm_sq_eq];congr 1;refine fSC rfl λ j _=>by rw[rNA,sq_abs]);rw[b,div_self a,e]
noncomputable def av (j : Fin 3) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 SchwartzMap.evalCLM O J ℂ (e3 j) (SchwartzMap.fderivCLM O J ℂ f)
lemma aw (j:W) (f:SW J V) (x:J):(av j f:J->V) x=fderiv O (f:J->V) x (e3 j):=rfl
lemma aV (j:W) (f:SW J V) (ξ:J):𝓕 ((av j f:SW J V):J->V) ξ=(2*π*cI*(ξ j:V))*𝓕 (f:J->V) ξ:=by
 have b:LineDeriv.lineDerivOp (e3 j) f=av j f:=rfl;have h:=congr_arg (λ g:SW J V=>g ξ) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j));rw[b] at h;have d:(𝓕 (av j f):SW J V) ξ=𝓕 ((av j f:SW J V):J->V) ξ:=
  congrFun (sFC (av j f)) ξ
 have c:(inner O ξ (e3 j):O)=ξ j:=(by rw[EuclideanSpace.inner_single_right];simp);have a:Function.HasTemperateGrowth (λ y:J=>inner O y (e3 j)):=((innerSL O).flip (e3 j)).hasTemperateGrowth;rw[← d,h];simp only[SchwartzMap.smul_apply,sEM];rw[SchwartzMap.smulLeftCLM_apply_apply a,c,congrFun (sFC f) ξ,cRS];ring
noncomputable def ao (m f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (m:J->ℂ) (𝓕 f))
lemma ap (m f:SW J V) (x:J):(ao m f:J->V) x=𝓕⁻ (λ ξ:J=>m ξ*𝓕 (f:J->V) ξ) x:=by
 unfold ao;rw[congrFun (sFI _) x];refine congr_arg (λ h:J->V=>𝓕⁻ h x) (funext λ ξ=>?_);rw[SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,sEM,
  congrFun (sFC f) ξ]
lemma aU (m f:SW J V) (ξ:J):𝓕 (ao m f:J->V) ξ=m ξ*𝓕 (f:J->V) ξ:=by
 unfold ao;set g:SW J V:=SchwartzMap.smulLeftCLM V (m:J->V) (𝓕 f);have a:𝓕 ((𝓕⁻ g:SW J V):J->V) ξ=g ξ:=(by rw[← congrFun (sFC (𝓕⁻ g)) ξ];exact congr_arg (λ h:SW J V=>h ξ) (FourierTransform.fourier_fourierInv_eq g));rw[a];change (SchwartzMap.smulLeftCLM V (m:J->V) (𝓕 f)) ξ=_;rw[SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,sEM,
  congrFun (sFC f) ξ]
lemma aq (m f:SW J V) (x:J):(ao m f:J->V) x=∫ y:J,𝓕⁻ (m:J->V) (x-y)*(f:J->V) y:=by
 rw[ap];simp only[fIv,rFe,cSD,sEM];have k:∀a:J,(fC (inner O a x):V)*(m a*∫ y:J,(fC (-inner O y a):V)*f y)=∫ y:J,((fC (inner O a (x-y)):V)*m a)*f y:=λ a=>by
  rw[← iCM,← iCM];congr 1;ext y;have d:(fC (inner O a x):V)*(fC (-inner O y a):V)=(fC (inner O a (x-y)):V):=(by have h:inner O a x+-inner O y a=inner O a (x-y):=(by rw[inner_sub_right,real_inner_comm y a];ring);rw[← h,AddChar.map_add_eq_mul,Circle.coe_mul])
  calc
   (fC (inner O a x):V)*(m a*((fC (-inner O y a):V)*f y))
    =((fC (inner O a x):V)*(fC (-inner O y a):V))*m a*f y:=by ring
   _=(fC (inner O a (x-y)):V)*m a*f y:=by rw[d]
 simp_rw[k];have b:Integrable (uncurry λ a y:J=>((fC (inner O a (x-y)):V)*m a)*f y) (vl.prod vl):=by
  have g:Integrable (uncurry λ a y:J=>‖m a‖*‖f y‖) (vl.prod vl):=m.integrable.norm.mul_prod f.integrable.norm;refine g.mono' ?_ (B λ ⟨a,y⟩=>?_)
  ·have c:Continuous (λ p:J × J=>((fC (inner O p.1 (x-p.2)):V)*m p.1)*f p.2):=by
    fun_prop
   exact c.aM
  ·change ‖((fC (inner O a (x-y)):V)*m a)*f y‖<=‖m a‖*‖f y‖
   rw[nM,nM,Circle.norm_coe,e]
 rw[integral_integral_swap b];congr 1;ext y;rw[integral_mul_const]
lemma aS (m:SW J V) {M:O} (hM:0 < M) (z:J):𝓕⁻ (λ ξ:J=>(m:J->V) (M⁻¹ • ξ)) z=((M^3:O):V)*𝓕⁻ (m:J->V) (M • z):=by simp only[fIv,cSD,sEM];have c:(∫ ξ:J,(fC (inner O ξ z):V)*m (M⁻¹ • ξ))=(M^3:O) • ∫ b:J,(fC (inner O b (M • z)):V)*m b:=(by have f:=mCS vl (λ b:J=>(fC (inner O b (M • z)):V)*m b) M⁻¹;have g:|(M⁻¹^Module.finrank O J)⁻¹|=M^3:=(by have d:Module.finrank O J=3:=fEf;rw[d,inv_pow,inv_inv,aOP (by positivity:0 < M^3)]);rw[g] at f;rw[← f];congr 1;ext ξ;have a:inner O (M⁻¹ • ξ) (M • z)=inner O ξ z:=(by rw[inner_smul_left,inner_smul_right];simp[hM.ne']);rw[a]);rw[c,cRS]
lemma aZ {K:J->V} {M p:O} (hM:0 < M):∫ z:J,‖((M^3:O):V)*K (M • z)‖^p=M^(3*p-3)*∫ w:J,‖K w‖^p:=by have c:∫ z:J,‖K (M • z)‖^p=(M^3)⁻¹*∫ w:J,‖K w‖^p:=(by have h:=mCS vl (λ w:J=>‖K w‖^p) M;simp only[fEf,sEM] at h;have b:|(M^3)⁻¹|=(M^3)⁻¹:=aOP X;simpa only[b] using h);have a:(λ z:J=>‖((M^3:O):V)*K (M • z)‖^p)=λ z:J=>(M^3)^p*‖K (M • z)‖^p:=(by ext z;rw[nM,cNR,rN X,rM X (P _)]);rw[a,iCM,c,← mAs];congr 1;have f:(M^3)^p=M^(3*p):=(by rw[← rRN M 3,← rRM hM.le];simp);have d:(M^3)⁻¹=M^(-3:O):=(by rw[← rRN M 3,← Real.rpow_neg hM.le];simp);rw[f,d,← rPA hM];rfl
lemma b4 {K g:J->ℝ≥0∞} {p:O} (hp:1<=p) (hK:Msb K) (hg:Msb g):∫⁻ x:J,(∫⁻ y:J,K (x-y)*g y)^p<=(∫⁻ z:J,K z)^p*∫⁻ y:J,(g y)^p:=by
 have c:0 < p:=L0;have f:∀x:J,∫⁻ y:J,K (x-y)=∫⁻ z:J,K z:=λ x=>lintegral_sub_left_eq_self K x;have u:∀x:J,(∫⁻ y:J,K (x-y)*g y)^p<=(∫⁻ z:J,K z)^(p-1)*∫⁻ y:J,K (x-y)*(g y)^p:=λ x=>by
  by_cases hp1:p=1
  ·subst hp1;simp
  ·have k:1 < p:=lLN hp (Ne.symm hp1)
   set q:O:=p/(p-1);have b:p.HolderConjugate q:=by
    rw[Real.holderConjugate_iff];refine ⟨k,?_⟩;dsimp only[q];field_simp[c.ne',show p-1≠0 by linarith]
    ring
   have n:AEMeasurable (λ y:J=>K (x-y)) vl:=(hK.comp (mC.sub measurable_id)).aE;have v:(∫⁻ y:J,K (x-y)*g y)=∫⁻ y:J,(K (x-y)^(1/p)*g y)*(K (x-y)^(1/q)):=by
    refine lC λ y=>?_;have t:0<=1/q:=by have:=b.symm.pos;positivity
    rw[mul_right_comm,← ENNReal.rpow_add_of_nonneg (x:=K (x-y)) (1/p) (1/q) X t];simp only[one_div,b.inv_add_inv_eq_one,eR1']
   rw[v];have d:=ENNReal.lintegral_mul_le_Lp_mul_Lq vl b ((n.pow_const (1/p)).mul hg.aE) (n.pow_const (1/q));simp only[Pi.mul_apply] at d;have N:(∫⁻ y:J,(K (x-y)^(1/p)*g y)^p)=∫⁻ y:J,K (x-y)*(g y)^p:=(by refine lC λ y=>?_;rw[eM _ _ c.le,← eRM',one_div_mul_cancel c.ne',eR1']);have M:(∫⁻ y:J,(K (x-y)^(1/q))^q)=∫⁻ z:J,K z:=(by rw[← f x];refine lC λ y=>?_;rw[← eRM',one_div_mul_cancel b.symm.pos.ne',eR1']);rw[N,M] at d;have h:=eL d c.le;rw[eM _ _ c.le,← eRM',← eRM'] at h;have m:1/p*p=1:=by field_simp[c.ne']
   have s:1/q*p=p-1:=(by dsimp only[q];field_simp[c.ne',show p-1≠0 by linarith]);rw[m,eR1',s,mK] at h;exact h
 have a:Msb (λ r:J × J=>K (r.1-r.2)*(g r.2)^p):=(hK.comp (mFst.sub mSnd)).mul ((hg.comp mSnd).pow_const p)
 calc
  ∫⁻ x:J,(∫⁻ y:J,K (x-y)*g y)^p
   <=∫⁻ x:J,(∫⁻ z:J,K z)^(p-1)*∫⁻ y:J,K (x-y)*(g y)^p:=lM u
  _=(∫⁻ z:J,K z)^(p-1)*∫⁻ x:J,∫⁻ y:J,K (x-y)*(g y)^p:=lintegral_const_mul _ (a.lintegral_prod_right')
  _=(∫⁻ z:J,K z)^(p-1)*∫⁻ y:J,∫⁻ x:J,K (x-y)*(g y)^p:=(by congr 1;exact lintegral_lintegral_swap a.aE)
  _=(∫⁻ z:J,K z)^(p-1)*∫⁻ y:J,(∫⁻ z:J,K z)*(g y)^p:=by
    congr 1;refine lC λ y=>?_
    have w:Msb (λ x:J=>K (x-y)):=hK.comp (measurable_id.sub_const y)
    rw[lintegral_mul_const (g y^p) w,lintegral_sub_right_eq_self K y]
  _=(∫⁻ z:J,K z)^(p-1)*((∫⁻ z:J,K z)*∫⁻ y:J,(g y)^p):=(by congr 1;exact lintegral_const_mul _ (hg.pow_const p))
  _=(∫⁻ z:J,K z)^p*∫⁻ y:J,(g y)^p:=by
    rw[← mAs]
    congr 1
    have v:(∫⁻ z:J,K z)^(p-1)*(∫⁻ z:J,K z)=(∫⁻ z:J,K z)^(p-1)*(∫⁻ z:J,K z)^(1:O):=(by rw[eR1']);rw[v,← ENNReal.rpow_add_of_nonneg (x:=∫⁻ z:J,K z) (p-1) 1 L0 zero_le_one]
    congr 1;ring
lemma b3 {K g:J->V} {p:O} (hp:1<=p) (hK:Integrable K vl) (hKm:Msb K) (hg:Integrable (λ y=>‖g y‖^p) vl) (hgm:Msb g) (hconv_m:ASM (λ x:J=>∫ y:J,K (x-y)*g y) vl):Integrable (λ x:J=>‖∫ y:J,K (x-y)*g y‖^p) vl/\∫ x:J,‖∫ y:J,K (x-y)*g y‖^p<=(∫ z:J,‖K z‖)^p*∫ y:J,‖g y‖^p:=by
 have b:0 < p:=L0;have k:=b4 hp hKm.enorm hgm.enorm;have f:∫⁻ z:J,‖K z‖ₑ=eR (∫ z:J,‖K z‖):=(by rw[eFn hK]);have d:∫⁻ y:J,‖g y‖ₑ^p=eR (∫ y:J,‖g y‖^p):=(by rw[eFi hg (B λ _=>by positivity)];refine lC λ y=>?_;rw[← eRN,← eRp (P _) b.le]);have a:∫⁻ x:J,‖∫ y:J,K (x-y)*g y‖ₑ^p<=eR ((∫ z:J,‖K z‖)^p*∫ y:J,‖g y‖^p):=by
  calc
   ∫⁻ x:J,‖∫ y:J,K (x-y)*g y‖ₑ^p
    <=∫⁻ x:J,(∫⁻ y:J,‖K (x-y)‖ₑ*‖g y‖ₑ)^p:=by
     refine lM λ x=>eL ?_ b.le
     refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
     refine lC λ y=>enorm_mul _ _
   _<=(∫⁻ z:J,‖K z‖ₑ)^p*∫⁻ y:J,‖g y‖ₑ^p:=k
   _=eR ((∫ z:J,‖K z‖)^p*∫ y:J,‖g y‖^p):=(by rw[f,d,eRm X,eRp (Y λ _=>P _) b.le])
 have c:Integrable (λ x:J=>‖∫ y:J,K (x-y)*g y‖^p) vl:=(by refine ⟨(hconv_m.norm.aE.pow_const p).aM,?_⟩;rw[HasFiniteIntegral];have h:(λ x:J=>‖‖∫ y:J,K (x-y)*g y‖^p‖ₑ)=λ x:J=>‖∫ y:J,K (x-y)*g y‖ₑ^p:=(by ext x;rw[rEo X,← eRN,← eRp (P _) b.le]);rw[h];exact lt_of_le_of_lt a ENNReal.ofReal_lt_top);refine ⟨c,?_⟩;rw[← eRli X];rw[eFi c (B λ _=>by positivity)];have h:(λ x:J=>eR (‖∫ y:J,K (x-y)*g y‖^p))=λ x:J=>‖∫ y:J,K (x-y)*g y‖ₑ^p:=(by ext x;rw[← eRN,← eRp (P _) b.le]);rw[h];exact a
noncomputable def aB (M : ℝ) (hM : 0 < M) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 ao (φScaledS M hM) f
noncomputable def aA (k : ℤ) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 ao (ψScaledS k) f
lemma aW (f:SW J V):Integrable (λ ξ:J=>‖ξ‖^2*‖𝓕 (f:J->V) ξ‖^2) vl:=by
 set g:SW J V:=𝓕 f;have a:∀ξ:J,𝓕 (f:J->V) ξ=g ξ:=λ ξ=>(congrFun (sFC f) ξ).symm;simp_rw[a];obtain ⟨C,b⟩:=g.decay' 2 0;refine (g.integrable.norm.cM (max C 0)).mono' (by fun_prop) (B λ ξ=>?_);rw[rN X];have c:‖ξ‖^2*‖g ξ‖<=max C 0:=(by have d:‖ξ‖^2*‖g ξ‖<=C:=(by change ‖ξ‖^2*‖g.toFun ξ‖<=C;simpa[nIF0] using b ξ);exact d.trans (lML _ _))
 calc
  ‖ξ‖^2*‖g ξ‖^2=(‖ξ‖^2*‖g ξ‖)*‖g ξ‖:=by ring
  _<=max C 0*‖g ξ‖:=F c (P _)
lemma ay (f:SW J V) {p:O} (hp:1<=p):Integrable (λ x:J=>‖(f:J->V) x‖^p) vl:=by have a:0 < p:=K;have b:MemLp (f:J->V) (eR p) vl:=f.memLp (eR p) vl;have c:=b.integrable_norm_rpow X (by simp);simpa only[toR a.le] using c
noncomputable def C_Kφ : ℝ := ∫ z : R3, ‖fourierInv (φSchwartz : R3 → ℂ) z‖
noncomputable def a0 : ℝ := ∑ j : Fin 3, ∫ z : R3, ‖fourierInv (ad j : R3 → ℂ) z‖
lemma C_Kφ_nonneg:0<=C_Kφ:=Y λ _=>P _
lemma a3:0<=a0:=fSN λ _ _=>Y λ _=>P _
lemma aK {M p:O} (hM:0 < M) (hp:1<=p) (f:SW J V):∫ x:J,‖(aB M hM f:J->V) x‖^p<=C_Kφ^p*∫ x:J,‖(f:J->V) x‖^p:=by have a:∀x:J,(aB M hM f:J->V) x=∫ y:J,𝓕⁻ (φScaledS M hM:J->V) (x-y)*(f:J->V) y:=aq (φScaledS M hM) f;simp_rw[a];have h:Integrable (𝓕⁻ (φScaledS M hM:J->V)) vl:=(by rw[← sFI];exact (𝓕⁻ (φScaledS M hM)).integrable);have g:Msb (𝓕⁻ (φScaledS M hM:J->V)):=(by rw[← sFI];exact (𝓕⁻ (φScaledS M hM)).cn.mB);have d:ASM (λ x:J=>∫ y:J,𝓕⁻ (φScaledS M hM:J->V) (x-y)*(f:J->V) y) vl:=(by simp_rw[← a];exact (aB M hM f).cn.aM);have k:=(b3 hp h g (ay f hp) f.cn.mB d).2;have c:∫ z:J,‖𝓕⁻ (φScaledS M hM:J->V) z‖=C_Kφ:=(by have b:∀z:J,𝓕⁻ (φScaledS M hM:J->V) z=((M^3:O):V)*𝓕⁻ (φSchwartz:J->V) (M • z):=λ z=>aS φSchwartz hM z;simp_rw[b];have m:=aZ (K:=𝓕⁻ (φSchwartz:J->V)) (p:=1) hM;simpa[C_Kφ] using m);rwa[c] at k
lemma aL {p:O} (hp:1<=p) (k:ℤ) (f:SW J V):(∫ x:J,‖(aA k f:J->V) x‖^p)^(1/p)<=a0*((2:O)^k)⁻¹*∑ j:W,(∫ x:J,‖fderiv O (aA k f:J->V) x (e3 j)‖^p)^(1/p):=by
 have w:0 < p:=L0;set M:O:=(2:O)^k;have N:0 < M:=X;let a (j:W):SW J V:=al ((aY j).comp_homeomorph (Homeomorph.smulOfNeZero M⁻¹ (inv_ne_zero N.ne'))) ((aP j).comp (contDiff_const_smul M⁻¹));have h:∀x:J,(aA k f:J->V) x=((M⁻¹:O):V)*∑ j:W,(ao (a j) (av j (aA k f)):J->V) x:=λ x=>(by have v:∀b:J,𝓕 (aA k f:J->V) b=((M⁻¹:O):V)*∑ j:W,(a j:J->V) b*𝓕 (av j (aA k f):J->V) b:=λ b=>(by have h1:𝓕 (aA k f:J->V) b=(ψFatScaledS k:J->V) b*𝓕 (aA k f:J->V) b:=(by rw[aA,aU,← mAs,ψFatScaledS_mul_ψScaledS]);rw[h1,ψFatScaledS_eq_comp,ψFatSchwartz_apply,← b1 (M⁻¹ • b),fSm,fMS];refine fSC rfl λ j _=>?_;rw[aV];have n:(M⁻¹ • b) j=M⁻¹*b j:=rfl;change (aa j (M⁻¹ • b)*(2*π*cI*((M⁻¹ • b) j:V)))*𝓕 (aA k f:J->V) b=((M⁻¹:O):V)*(aa j (M⁻¹ • b)*((2*π*cI*(b j:V))*𝓕 (aA k f:J->V) b));rw[n];push_cast;ring);have hS:aA k f=((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)):=(by refine SchwartzMap.ext λ y=>?_;have hF:∀b:J,𝓕 (aA k f:J->V) b=𝓕 ((((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)):SW J V):J->V) b:=λ b=>(by rw[v b];have S:(𝓕 (((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f))):SW J V) b=((M⁻¹:O):V)*∑ j:W,(𝓕 (ao (a j) (av j (aA k f))):SW J V) b:=(by change (SchwartzMap.fourierTransformCLM V (((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)))) b=_;rw[map_smul,map_sum,SchwartzMap.smul_apply,SchwartzMap.sum_apply,sEM];rfl);rw[← congrFun (sFC _) b,S];congr 1;refine fSC rfl λ j _=>?_;rw[congrFun (sFC _) b,aU]);have h5:Integrable (𝓕 (aA k f:J->V)) vl:=(by rw[← sFC];exact (𝓕 (aA k f)).integrable);have T:Integrable (𝓕 ((((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)):SW J V):J->V)) vl:=(by rw[← sFC];exact (FourierTransform.fourier (((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)))).integrable);have hL:=congrFun ((aA k f).cn.fourierInv_fourier_eq (aA k f).integrable h5) y;have hR:=congrFun ((((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f))).cn.fourierInv_fourier_eq (((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f))).integrable T) y;change (aA k f:J->V) y=((((M⁻¹:O):V) • ∑ j:W,ao (a j) (av j (aA k f)):SW J V):J->V) y;rw[← hL,← hR];exact congr_arg (λ g:J->V=>𝓕⁻ g y) (funext hF));have hx:=congr_arg (λ g:SW J V=>g x) hS;simpa only[SchwartzMap.smul_apply,SchwartzMap.sum_apply,sEM] using hx);have u:∀j:W,(∫ x:J,‖(ao (a j) (av j (aA k f)):J->V) x‖^p)^(1/p)<=(∫ z:J,‖𝓕⁻ (ad j:J->V) z‖)*(∫ x:J,‖fderiv O (aA k f:J->V) x (e3 j)‖^p)^(1/p):=λ j=>(by have m:∀x:J,(ao (a j) (av j (aA k f)):J->V) x=∫ y:J,𝓕⁻ (a j:J->V) (x-y)*(av j (aA k f):J->V) y:=aq (a j) (av j (aA k f));have hf:Integrable (𝓕⁻ (a j:J->V)) vl:=(by rw[← sFI];exact (𝓕⁻ (a j)).integrable);have he:Msb (𝓕⁻ (a j:J->V)):=(by rw[← sFI];exact (𝓕⁻ (a j)).cn.mB);have hb:ASM (λ x:J=>∫ y:J,𝓕⁻ (a j:J->V) (x-y)*(av j (aA k f):J->V) y) vl:=(by simp_rw[← m];exact (ao (a j) (av j (aA k f))).cn.aM);have hy:=(b3 hp hf he (ay (av j (aA k f)) hp) (av j (aA k f)).cn.mB hb).2;have q:∫ z:J,‖𝓕⁻ (a j:J->V) z‖=∫ z:J,‖𝓕⁻ (ad j:J->V) z‖:=(by have h9:∀z:J,𝓕⁻ (a j:J->V) z=((M^3:O):V)*𝓕⁻ (ad j:J->V) (M • z):=λ z=>aS (ad j) N z;simp_rw[h9];simpa using aZ (K:=𝓕⁻ (ad j:J->V)) (p:=1) N);rw[q] at hy;simp_rw[← m] at hy;have t:=rLP (Y λ _=>by positivity) hy (by positivity:0<=1/p);rw[rM X (Y λ _=>by positivity),← rRM (Y λ _=>P _),mul_one_div_cancel w.ne',rP1] at t;simpa only[aw] using t)
 haveI:Fact (1<=eR p):=⟨by rw[← eR1];exact eRl hp⟩
 have c:∀g:SW J V,‖g.toLp (eR p) vl‖=(∫ x:J,‖(g:J->V) x‖^p)^(1/p):=λ g=>(by rw[lpN,eLpNorm_congr_ae (g.cL (eR p) vl),eLpNorm_eq_lintegral_rpow_enorm X (by simp)];simp only[toR w.le];rw[← ENNReal.toReal_rpow,← toR (Y λ _=>by positivity)];congr 2;rw[eFi (ay g hp) (B λ _=>by positivity)];refine lC λ x=>?_;rw[← eRN,← eRp (P _) w.le]);have d:(∫ x:J,‖(aA k f:J->V) x‖^p)^(1/p)<=M⁻¹*∑ j:W,(∫ x:J,‖(ao (a j) (av j (aA k f)):J->V) x‖^p)^(1/p):=(by rw[← c (aA k f)];have ha:(aA k f).toLp (eR p) vl=((M⁻¹:O):V) • ∑ j:W,(ao (a j) (av j (aA k f))).toLp (eR p) vl:=(by apply Lp.ext;have h1:=(aA k f).cL (eR p) vl;have h2:=Lp.coeFn_smul ((M⁻¹:O):V) (∑ j:W,(ao (a j) (av j (aA k f))).toLp (eR p) vl);have h3:(↑(∑ j:W,(ao (a j) (av j (aA k f))).toLp (eR p) vl):J->V)=ᵐ[vl] λ x=>∑ j:W,(ao (a j) (av j (aA k f)):J->V) x:=(by simp only[Fin.sum_univ_three];have hd:=Lp.coeFn_add ((ao (a 0) (av 0 (aA k f))).toLp (eR p) vl+(ao (a 1) (av 1 (aA k f))).toLp (eR p) vl) ((ao (a 2) (av 2 (aA k f))).toLp (eR p) vl);have hc:=Lp.coeFn_add ((ao (a 0) (av 0 (aA k f))).toLp (eR p) vl) ((ao (a 1) (av 1 (aA k f))).toLp (eR p) vl);have h4:∀j:W,((ao (a j) (av j (aA k f))).toLp (eR p) vl:J->V)=ᵐ[vl] (ao (a j) (av j (aA k f)):J->V):=λ j=>(ao (a j) (av j (aA k f))).cL (eR p) vl;filter_upwards [hd,hc,h4 0,h4 1,h4 2] with x s r h0 hh hg;simp only[Pi.add_apply] at s r;rw[s,r,h0,hh,hg]);filter_upwards [h1,h2,h3] with x h8 h7 h6;rw[h8,h7,Pi.smul_apply,h6,h x,sEM]);rw[ha,nU,cNR,rN (inv_nonneg.mpr N.le)];refine Z ?_ (inv_nonneg.mpr N.le);refine (norm_sum_le _ _).trans_eq ?_;refine fSC rfl λ j _=>c _);refine d.trans ?_
 calc
  M⁻¹*∑ j:W,(∫ x:J,‖(ao (a j) (av j (aA k f)):J->V) x‖^p)^(1/p)
   <=M⁻¹*∑ j:W,(∫ z:J,‖𝓕⁻ (ad j:J->V) z‖)*(∫ x:J,‖fderiv O (aA k f:J->V) x (e3 j)‖^p)^(1/p):=Z (fSL λ j _=>u j) (inv_nonneg.mpr N.le)
  _<=M⁻¹*∑ j:W,a0*(∫ x:J,‖fderiv O (aA k f:J->V) x (e3 j)‖^p)^(1/p):=by
    refine Z (fSL λ j _=>?_) (inv_nonneg.mpr N.le)
    refine F ?_ (G (Y λ _=>by positivity) _)
    exact Finset.single_le_sum (f:=λ i:W=>∫ z:J,‖𝓕⁻ (ad i:J->V) z‖) (λ i _=>Y λ _=>P _) (Finset.mem_univ j)
  _=a0*M⁻¹*∑ j:W,(∫ x:J,‖fderiv O (aA k f:J->V) x (e3 j)‖^p)^(1/p):=(by rw[← fMS];ring)
end LT
namespace CH
open OMA.CA Real Function
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open LT
open ES (zx wR z8 zX qR qp qH wZ qG q0 q6 q7 L2R3 qh w4 vk zN qm wt qD v5 z1)
open scoped ENNReal NNReal BigOperators ContDiff
private noncomputable def as (u:SW J V):SW J V:=KH.qM u
private lemma au (u:SW J V) (x:J):(as u:J->V) x=((‖(u:J->V) x‖^4:O):V)*(u:J->V) x:=
 KH.wS u x
lemma az {α β:Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β] {S:Set α} (hS:MsS S) {g:α->β} (hg:ContinuousOn g S):SMs (S.indicator g):=by
 classical
 refine Measurable.stronglyMeasurable (measurable_of_isOpen λ U hU=>?_);obtain ⟨V,c,b⟩:=continuousOn_iff'.mp hg U hU;have a:(S.indicator g) ⁻¹' U=(S ∩ V) ∪ (Sᶜ ∩ if (0:β) ∈ U then univ else ∅):=by
  ext x;by_cases hx:x ∈ S
  ·simp only[Set.mem_preimage,iM hx,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hx,not_true_eq_false,false_and,or_false,true_and]
   have d:x ∈ g ⁻¹' U ∩ S ↔ x ∈ V ∩ S:=(by rw[b]);simpa only[Set.mem_inter_iff,Set.mem_preimage,hx,and_true] using d
  ·simp only[Set.mem_preimage,iNM hx,Set.mem_union,Set.mem_inter_iff,hx,false_and,false_or,Set.mem_compl_iff,not_false_eq_true,true_and]
   split_ifs with h0 <;> simp[h0]
 rw[a];refine (hS.inter c.measurableSet).union (hS.compl.inter ?_);split_ifs <;> simp
private lemma am {a b:ℝ≥0∞} (h:a<=b) (c:ℝ≥0∞):c*a<=c*b:=mM' L h
private lemma an {a b:ℝ≥0∞} (h:a<=b) (c:ℝ≥0∞):a*c<=b*c:=mM' h L
private lemma ax (f:SW J V) (x:J):𝓕⁻ (𝓕 (f:J->V)) x=(f:J->V) x:=by have a:Integrable (𝓕 (f:J->V)) vl:=(by rw[← sFC f];exact (𝓕 f).integrable);exact congrFun (f.cn.fourierInv_fourier_eq f.integrable a) x
private lemma aC {M:O} (hM:0 < M) (f g:SW J V):aB M hM (f+g)=aB M hM f+aB M hM g:=by
 ext x;change (aB M hM (f+g):J->V) x=(aB M hM f:J->V) x+(aB M hM g:J->V) x;dsimp only[aB];rw[aq,aq,aq];have b:∀h:SW J V,Integrable (λ y:J=>𝓕⁻ (φScaledS M hM:J->V) (x-y)*(h:J->V) y) vl:=λ h=>by
  obtain ⟨C,k⟩:=(𝓕⁻ (φScaledS M hM)).decay' 0 0;refine (h.integrable.norm.cM (max C 0)).mono' ?_ (B λ y=>?_)
  ·have d:Continuous (𝓕⁻ (φScaledS M hM:J->V)):=by rw[← sFI];exact (𝓕⁻ (φScaledS M hM)).cn
   exact ((d.comp (H.sub continuous_id)).mul h.cn).aM
  ·rw[nM];have c:=k (x-y);simp only[pow_zero,e,nIF0] at c
   have a:‖𝓕⁻ (φScaledS M hM:J->V) (x-y)‖<=C:=(by rw[← sFI];exact c);exact F (a.trans (lML _ _)) (P _)
 rw[← iAd (b f) (b g)];congr 1;ext y;change _*((f:J->V) y+(g:J->V) y)=_;ring
private lemma aD {M:O} (hM:0 < M) (f g:SW J V):aB M hM (f-g)=aB M hM f-aB M hM g:=by have a:=aC hM (f-g) g;rw[sub_add_cancel] at a;exact eq_sub_of_add_eq a.symm
noncomputable def af (ε₀ r : ℝ) (ξ : R3) : ℝ :=
 φBump (r⁻¹ • ξ)-φBump ((ε₀/2)⁻¹ • ξ)
lemma ag {ε₀ r:O} (hε₀:0 < ε₀) (hεr:ε₀ < r) (ξ:J):|af ε₀ r ξ|<=1:=by
 dsimp only[af];exact abs_le.mpr ⟨by linarith[φBump_nonneg (r⁻¹ • ξ),φBump_le_one ((ε₀/2)⁻¹ • ξ)],
  by linarith[φBump_le_one (r⁻¹ • ξ),φBump_nonneg ((ε₀/2)⁻¹ • ξ)]⟩
lemma ak {ε₀ r:O} (hε₀:0 < ε₀) (hεr:ε₀ < r) {ξ:J} (hξ:‖ξ‖<=ε₀/2):af ε₀ r ξ=0:=by dsimp only[af];have b:‖r⁻¹ • ξ‖<=1:=(by rw[nU,rN (inv_nonneg.mpr K),iMD,div_le_one K];linarith);have a:‖(ε₀/2)⁻¹ • ξ‖<=1:=(by rw[nU,rN (inv_nonneg.mpr X),iMD,div_le_one X];exact hξ);rw[φBump_eq_one b,φBump_eq_one a,sub_self]
lemma aj {ε₀ r:O} (hε₀:0 < ε₀) (hεr:ε₀ < r) {ξ:J} (hξ:2*r<=‖ξ‖):af ε₀ r ξ=0:=by dsimp only[af];have a:0 < r:=lt_trans hε₀ hεr;have c:2<=‖r⁻¹ • ξ‖:=(by rw[nU,rN (inv_nonneg.mpr a.le),iMD,lDI a];linarith);have b:2<=‖(ε₀/2)⁻¹ • ξ‖:=(by rw[nU,rN (inv_nonneg.mpr X),iMD,lDI X];linarith);rw[φBump_eq_zero c,φBump_eq_zero b,sub_self]
lemma ai {ε₀ r:O} (hε₀:0 < ε₀) (hεr:ε₀ < r) {ξ:J} (hlo:ε₀<=‖ξ‖) (hhi:‖ξ‖<=r):af ε₀ r ξ=1:=by dsimp only[af];have a:0 < r:=lt_trans hε₀ hεr;have c:‖r⁻¹ • ξ‖<=1:=(by rw[nU,rN (inv_nonneg.mpr a.le),iMD,div_le_one a];exact hhi);have b:2<=‖(ε₀/2)⁻¹ • ξ‖:=(by rw[nU,rN (inv_nonneg.mpr X),iMD,lDI X];linarith);rw[φBump_eq_one c,φBump_eq_zero b,sub_zero]
lemma ah (ε₀ r:O):Continuous (af ε₀ r):=
 (aOφBump_scaled r⁻¹).cn.sub (aOφBump_scaled (ε₀/2)⁻¹).cn
noncomputable def a6 (ε₀ r : ℝ) (hε₀ : 0 < ε₀) (hr : 0 < r) (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
 aB r hr f-aB (ε₀/2) P0 f
lemma aT {ε₀ r:O} (hε₀:0 < ε₀) (hr:0 < r) (f:SW J V) (ξ:J):𝓕 (a6 ε₀ r hε₀ hr f:J->V) ξ=((af ε₀ r ξ:O):V)*𝓕 (f:J->V) ξ:=by have a:𝓕 (a6 ε₀ r hε₀ hr f:J->V) ξ=𝓕 (aB r hr f:J->V) ξ-𝓕 (aB (ε₀/2) X f:J->V) ξ:=(by rw[a6,← sFC,← sFC,← sFC];change (SchwartzMap.fourierTransformCLM V (aB r hr f-aB (ε₀/2) X f)) ξ=_;rw[map_sub];rfl);rw[a,aB,aB,aU,aU];change ((φBump (r⁻¹ • ξ):O):V)*_ - ((φBump ((ε₀/2)⁻¹ • ξ):O):V)*_=_;dsimp only[af];push_cast;ring
lemma a8 {ε₀ r:O} (hε₀:0 < ε₀) (hr:0 < r) (f g:SW J V):a6 ε₀ r hε₀ hr (f+g)=a6 ε₀ r hε₀ hr f+a6 ε₀ r hε₀ hr g:=by dsimp only[a6];rw[aC,aC];abel
noncomputable def C_Kφ_65 : ℝ :=
 (∫ z:J,‖𝓕⁻ (φSchwartz:J->ℂ) z‖^(6/5:O))^(5/6:O)
lemma C_Kφ_65_nonneg:0<=C_Kφ_65:=
 G (Y λ _=>by positivity) _
lemma aJ {M:O} (hM:0 < M) (f:SW J V):(∫ x:J,‖(aB M hM f:J->V) x‖^(6/5:O))^(5/6:O)<=C_Kφ_65*M^(1/2:O)*∫ x:J,‖(f:J->V) x‖:=by
 have n:∀x:J,(aB M hM f:J->V) x=∫ y:J,((M^3:O):V)*𝓕⁻ (φSchwartz:J->V) (M • (x-y))*(f:J->V) y:=λ x=>(by rw[aB,aq];refine iCA (B λ y=>?_);have q:𝓕⁻ (φScaledS M hM:J->V) (x-y)=((M^3:O):V)*𝓕⁻ (φSchwartz:J->V) (M • (x-y)):=(by have w:𝓕⁻ (φScaledS M hM:J->V) (x-y)=∫ h:J,fC (inner O h (x-y)) • ((φBump (M⁻¹ • h):O):V):=(by rw[fIv];rfl);have v:𝓕⁻ (φSchwartz:J->V) (M • (x-y))=∫ a:J,fC (inner O a (M • (x-y))) • ((φBump a:O):V):=(by rw[fIv];rfl);rw[w,v];have b:=mCS vl (λ h:J=>fC (inner O h (x-y)) • ((φBump (M⁻¹ • h):O):V)) M;have r:|(M^Module.finrank O J)⁻¹|=(M^3)⁻¹:=(by rw[fEf,aOP X]);rw[r] at b;have k:(λ a:J=>fC (inner O (M • a) (x-y)) • ((φBump (M⁻¹ • (M • a)):O):V))=λ a:J=>fC (inner O a (M • (x-y))) • ((φBump a:O):V):=(by ext a;rw[smul_smul,inv_mul_cancel₀ hM.ne',one_smul,real_inner_smul_left,real_inner_smul_right]);rw[k] at b;have s:(M^3:O) • ∫ a:J,fC (inner O a (M • (x-y))) • ((φBump a:O):V)=∫ h:J,fC (inner O h (x-y)) • ((φBump (M⁻¹ • h):O):V):=(by rw[b,smul_smul,mul_inv_cancel₀ X,one_smul]);rw[← s,cRS]);dsimp only;rw[q]);let K:J->V:=λ z=>((M^3:O):V)*𝓕⁻ (φSchwartz:J->V) (M • z);have t:Continuous K:=H.mul ((show Continuous (𝓕⁻ (φSchwartz:J->V)) by rw[← sFI];exact (fourierInv φSchwartz).cn).comp (continuous_const_smul M))
 have g:Integrable (λ z:J=>‖K z‖^(6/5:O)) vl:=(by have N:Integrable (λ z:J=>‖(fourierInv φSchwartz:J->V) z‖^(6/5:O)) vl:=ay (fourierInv φSchwartz) U;have m:(λ z:J=>‖K z‖^(6/5:O))=λ z=>(M^3)^(6/5:O)*‖(fourierInv φSchwartz:J->V) (M • z)‖^(6/5:O):=(by ext z;dsimp only[K];rw[nM,cNR,rN X,rM X (P _),sFI]);rw[m];exact (N.comp_smul hM.ne').cM _);have u:=KH.zf (p:=6/5) U t g f.integrable;have c:=rLP (Y λ _=>by positivity) u.2 (by norm_num:(0:O)<=5/6);rw[rM (Y λ _=>by positivity) X,← rRM (Y λ _=>P _),
  show (6/5:O)*(5/6)=1 by norm_num,rP1] at c
 have d:(∫ z:J,‖K z‖^(6/5:O))^(5/6:O)=C_Kφ_65*M^(1/2:O):=by
  have m:(λ z:J=>‖K z‖^(6/5:O))=λ z=>(M^3)^(6/5:O)*‖𝓕⁻ (φSchwartz:J->V) (M • z)‖^(6/5:O):=(by ext z;dsimp only[K];rw[nM,cNR,rN X,rM X (P _)]);rw[m,iCM,mCS vl (λ z=>‖𝓕⁻ (φSchwartz:J->V) z‖^(6/5:O)) M,fEf,aOP X,sEM,← mAs,rM X (Y λ _=>by positivity),rM X X,← rRM X,
   show (6/5:O)*(5/6)=1 by norm_num,rP1,← rRN M 3,
   Real.inv_rpow X,← rRM hM.le,← Real.rpow_neg hM.le,← rPA hM,
   show ((3:ℕ):O)+-(((3:ℕ):O)*(5/6))=1/2 by norm_num]
  dsimp only[C_Kφ_65];ring
 rw[d] at c;dsimp only[K] at c;simpa only[← n] using c
lemma a4 (f g:SW J V):(∫ x:J,‖((f+g:SW J V):J->V) x‖^(6/5:O))^(5/6:O)<=(∫ x:J,‖(f:J->V) x‖^(6/5:O))^(5/6:O)+(∫ x:J,‖(g:J->V) x‖^(6/5:O))^(5/6:O):=by
 have b:∀h:SW J V,Integrable (λ x:J=>‖(h:J->V) x‖^(6/5:O)) vl:=λ h=>ay h U;have a:∀h:SW J V,eR ((∫ x:J,‖(h:J->V) x‖^(6/5:O))^(5/6:O))=(∫⁻ x:J,‖(h:J->V) x‖ₑ^(6/5:O))^(1/(6/5:O)):=λ h=>by
  rw[show (1:O)/(6/5)=5/6 by norm_num,← eRp (Y λ _=>by positivity) U,eFi (b h) (B λ _=>by positivity)]
  congr 2;ext x;rw[← eRN,← eRp (P _) U]
 rw[← eRli (aNN (G (Y λ _=>by positivity) _) (G (Y λ _=>by positivity) _)),eRa (G (Y λ _=>by positivity) _) (G (Y λ _=>by positivity) _),a (f+g),a f,a g];have c:(∫⁻ x:J,‖((f+g:SW J V):J->V) x‖ₑ^(6/5:O))^(1/(6/5:O))<=(∫⁻ x:J,(‖(f:J->V) x‖ₑ+‖(g:J->V) x‖ₑ)^(6/5:O))^(1/(6/5:O)):=eL (lM λ x=>eL (by
  change ‖(f:J->V) x+(g:J->V) x‖ₑ<=_;exact enorm_add_le _ _) U) U
 exact c.trans (ENNReal.lintegral_Lp_add_le f.cn.enorm.aE g.cn.enorm.aE U)
lemma a5 (f g:SW J V):(∫ x:J,‖((f-g:SW J V):J->V) x‖^(6/5:O))^(5/6:O)<=(∫ x:J,‖(f:J->V) x‖^(6/5:O))^(5/6:O)+(∫ x:J,‖(g:J->V) x‖^(6/5:O))^(5/6:O):=by have h:=a4 f (-g);have a:∀x:J,‖((-g:SW J V):J->V) x‖=‖(g:J->V) x‖:=λ x=>norm_neg _;simpa only[sub_eq_add_neg,a] using h
lemma aH {ε₀ r:O} (hε₀:0 < ε₀) (hr:0 < r) (hεr:ε₀ < r) (f:SW J V):(∫ x:J,‖(a6 ε₀ r hε₀ hr f:J->V) x‖^(6/5:O))^(5/6:O)<=2*C_Kφ_65*r^(1/2:O)*∫ x:J,‖(f:J->V) x‖:=by have h1:=a5 (aB r hr f) (aB (ε₀/2) X f);have h2:=aJ hr f;have h3:=aJ (show 0 < ε₀/2 by positivity) f;have a:(ε₀/2)^(1/2:O)<=r^(1/2:O):=rLP X K U;have b:C_Kφ_65*(ε₀/2)^(1/2:O)*∫ x:J,‖(f:J->V) x‖<=C_Kφ_65*r^(1/2:O)*∫ x:J,‖(f:J->V) x‖:=F (Z a C_Kφ_65_nonneg) (Y λ _=>P _);dsimp only[a6];linarith
lemma aI {ε₀ r:O} (hε₀:0 < ε₀) (hr:0 < r) (f:SW J V):(∫ x:J,‖(a6 ε₀ r hε₀ hr f:J->V) x‖^(6/5:O))^(5/6:O)<=2*C_Kφ*(∫ x:J,‖(f:J->V) x‖^(6/5:O))^(5/6:O):=by
 have h1:=a5 (aB r hr f) (aB (ε₀/2) X f);have b:=rLP (Y λ _=>by positivity) (aK (M:=r) (p:=6/5) hr U f) (by norm_num:(0:O)<=5/6);have a:=rLP (Y λ _=>by positivity) (aK (M:=ε₀/2) (p:=6/5) X U f) (by norm_num:(0:O)<=5/6);rw[rM (by have:=C_Kφ_nonneg;positivity) (Y λ _=>by positivity),← rRM C_Kφ_nonneg,show (6/5:O)*(5/6)=1 by norm_num,rP1] at b a
 dsimp only[a6];linarith
lemma ar {a b:O} (m:SW J V) (g:O->SW J V) (hg_cont:ContinuousOn (λ p:O × J=>(g p.1:J->V) p.2) (Icc a b ×ˢ univ)):Msb (λ p:O × J=>if p.1 ∈ Icc a b then (ao m (g p.1):J->V) p.2 else 0):=by
 have r:(λ p:O × J=>if p.1 ∈ Icc a b then (ao m (g p.1):J->V) p.2 else 0)=λ p=>∫ y:J,𝓕⁻ (m:J->V) (p.2-y)*(if p.1 ∈ Icc a b then (g p.1:J->V) y else 0):=by
  ext ⟨t,x⟩;by_cases ht:t ∈ Icc a b
  ·rw[D ht,aq];refine iCA (B λ y=>by dsimp only;rw[D ht])
  ·rw[E ht];simp only[E ht,C,integral_zero]
 rw[r];have k:Msb (λ q:(O × J) × J=>𝓕⁻ (m:J->V) (q.1.2-q.2)):=(by have n:Continuous (𝓕⁻ (m:J->V)):=(by rw[← sFI];exact (𝓕⁻ m).cn);exact (n.comp ((cSnd.comp cFst).sub cSnd)).mB);have f:Msb (λ q:(O × J) × J=>if q.1.1 ∈ Icc a b then (g q.1.1:J->V) q.2 else 0):=(by have c:=az ((mIcc (a:=a) (b:=b)).prod MeasurableSet.univ) hg_cont;have d:Msb (λ p:O × J=>if p.1 ∈ Icc a b then (g p.1:J->V) p.2 else 0):=(by have h:(λ p:O × J=>if p.1 ∈ Icc a b then (g p.1:J->V) p.2 else 0)=(Icc a b ×ˢ (univ:Set J)).indicator (λ p=>(g p.1:J->V) p.2):=(by ext ⟨t,y⟩;by_cases ht:t ∈ Icc a b <;> simp[ht]);rw[h];exact c.mB);exact d.comp ((mFst.comp mFst).prodMk mSnd));exact (k.sM.mul f.sM).integral_prod_right'.mB
private lemma a9 {l a b ε₀ r:O} (ha:-l<=a) (hab:a<=b) (hb:b<=l) (hε₀:0 < ε₀) (hr:0 < r) (s:Sln l) (uS:O->SW J V) (huS:∀t ∈ Icc a b,s.u t=(uS t:J->V)):Msb (λ p:O × J=>if p.1 ∈ Icc a b then (a6 ε₀ r hε₀ hr (as (uS p.1)):J->V) p.2 else 0)/\ASM (λ t:O=>(∫ x:J,‖(a6 ε₀ r hε₀ hr (as (uS t)):J->V) x‖^(6/5:O))^(5/3:O)) (vl.restrict (Icc a b)):=by
 have h:Icc a b ⊆ Icc (-l) l:=sIs ha hb;have c:ContinuousOn (λ p:O × J=>(uS p.1:J->V) p.2) (Icc a b ×ˢ univ):=(s.smooth.cO.mono (Set.prod_mono h Subset.rfl)).congr λ p hp=>(congrFun (huS p.1 hp.1) p.2).symm;have d:ContinuousOn (λ p:O × J=>(as (uS p.1):J->V) p.2) (Icc a b ×ˢ univ):=((cOR.comp_continuousOn (c.norm.pow 4)).mul c).congr λ p _=>au (uS p.1) p.2;have n:=ar (φScaledS r hr) (λ t=>as (uS t)) d;have m:=ar (φScaledS (ε₀/2) X) (λ t=>as (uS t)) d;have f:Msb (λ p:O × J=>if p.1 ∈ Icc a b then (a6 ε₀ r hε₀ hr (as (uS p.1)):J->V) p.2 else 0):=by
  have q:(λ p:O × J=>if p.1 ∈ Icc a b then (a6 ε₀ r hε₀ hr (as (uS p.1)):J->V) p.2 else 0)=λ p=>(if p.1 ∈ Icc a b then (aB r hr (as (uS p.1)):J->V) p.2 else 0)-(if p.1 ∈ Icc a b then (aB (ε₀/2) X (as (uS p.1)):J->V) p.2 else 0):=by
   ext ⟨t,x⟩;by_cases g:t ∈ Icc a b
   ·rw[D g,D g,D g];rfl
   ·rw[E g,E g,E g,sub_zero]
  rw[q];exact n.sub m
 refine ⟨f,?_⟩;have k:SMs (λ t:O=>∫ x:J,‖if t ∈ Icc a b then (a6 ε₀ r hε₀ hr (as (uS t)):J->V) x else 0‖^(6/5:O)):=((f.norm.pow_const (6/5:O)).sM).integral_prod_right';refine (k.mB.pow_const (5/3:O)).sM.aestronglyMeasurable.congr ?_;filter_upwards [aRM mIcc] with t g;congr 1;exact iCA (B λ x=>by dsimp only;rw[D g])
lemma aG:∃C_D > (0:O),∀{l a b ε₀ r:O},-l<=a->a<=b->b<=l->∀(hε₀:0 < ε₀) (hεr:ε₀ < r),∀(s:Sln l) (uS:O->SW J V),(∀t ∈ Icc a b,s.u t=(uS t:J->V))->IgO (λ t:O=>(∫ x:J,‖(a6 ε₀ r hε₀ (lt_trans hε₀ hεr) (as (uS t)):J->V) x‖^(6/5:O))^(5/3:O)) (Icc a b) vl->(∫ ξ:J,(af ε₀ r ξ)^2*‖𝓕 (s.u a) ξ‖^2)^(1/2:O)<=(∫ ξ:J,(af ε₀ r ξ)^2*‖𝓕 (s.u b) ξ‖^2)^(1/2:O)+C_D^(1/2:O)*(∫ t in Icc a b,(∫ x:J,‖(a6 ε₀ r hε₀ (lt_trans hε₀ hεr) (as (uS t)):J->V) x‖^(6/5:O))^(5/3:O))^(1/2:O):=by
 obtain ⟨C_D,hi,hj⟩:=zx;refine ⟨C_D,hi,λ {l a b ε₀ r} ha hab hb hε₀ hεr s uS huS hPann_int=>?_⟩;have h:0 < r:=lt_trans hε₀ hεr;have g:ASM (λ ξ:J=>((af ε₀ r ξ:O):V)) vl:=(cOR.comp (ah ε₀ r)).aM;have k:∀ξ:J,‖((af ε₀ r ξ:O):V)‖<=1:=λ ξ=>(by rw[cNR,rNA];exact ag hε₀ hεr ξ);let d:L2R3 →L[V] L2R3:=qR (λ ξ=>((af ε₀ r ξ:O):V)) g k;have M:=congr_arg d (zX s ⟨ha.trans hab,hb⟩ ⟨ha,hab.trans hb⟩);have hm:∀(t:O) (f:L2R3),d (q0 t f)=q0 t (d f):=λ t f=>qp _ g k t f;simp only[map_sub,map_smul,hm] at M;have h0:IgO (λ c=>q0 (-c) (qG s c)) (Icc a b) vl:=(qh (w4 s)).mono_set (sIs ha hb);have h8:d (∫ c in b..a,q0 (-c) (qG s c))=-(∫ c in Icc a b,q0 (-c) (d (qG s c))):=(by rw[iIS a b,map_neg,iIOL hab,← mIC,← d.integral_comp_comm h0];congr 1;exact sICF mIcc λ c _=>qp _ g k (-c) (qG s c));rw[h8,map_neg,smul_neg,sub_neg_eq_add] at M;have v:‖d (wZ s a)‖<=‖d (wZ s b)‖+‖∫ c in Icc a b,q0 (-c) (d (qG s c))‖:=(by rw[M];refine (nA _ _).trans (aLL (le_of_eq ((q0 (a-b)).norm_map _)) (le_of_eq ?_));rw[nU,Complex.norm_I,e];exact (q0 a).norm_map _);have N:∀t ∈ Icc a b,‖d (wZ s t)‖=(∫ ξ:J,(af ε₀ r ξ)^2*‖𝓕 (s.u t) ξ‖^2)^(1/2:O):=λ t ht=>by
  have hk:wZ s t=(uS t).toLp 2 vl:=(by apply Lp.ext;filter_upwards [vk s ⟨ha.trans ht.1,ht.2.trans hb⟩,(uS t).cL 2 vl] with x h1 h2;rw[h1,h2,huS t ht]);have h9:((d (wZ s t):L2R3):J->V)=ᵐ[vl] (a6 ε₀ r hε₀ h (uS t):J->V):=(by rw[hk];filter_upwards [qH _ g k (uS t)] with x hx;rw[hx];have h1:(a6 ε₀ r hε₀ h (uS t):J->V) x=𝓕⁻ (𝓕 (a6 ε₀ r hε₀ h (uS t):J->V)) x:=(ax _ x).symm;rw[h1];exact (congrFun (congrArg 𝓕⁻ (funext λ ξ=>aT hε₀ h (uS t) ξ)) x).symm);have m:‖d (wZ s t)‖^2=∫ x:J,‖(a6 ε₀ r hε₀ h (uS t):J->V) x‖^2:=by
   rw[lpN,eLpNorm_congr_ae h9,eLpNorm_eq_lintegral_rpow_enorm U U];simp only[eTN];have hv:=OMA.Energy3D.schwartz_integrable_pow (a6 ε₀ r hε₀ h (uS t)) 2 U;have hl:∫⁻ x:J,‖(a6 ε₀ r hε₀ h (uS t):J->V) x‖ₑ^(2:O)=eR (∫ x:J,‖(a6 ε₀ r hε₀ h (uS t):J->V) x‖^2):=(by rw[eFi hv (B λ _=>Q _)];exact lC λ x=>by rw[← eRN,eRp (P _) U,rP2])
   rw[hl,eRp (Y λ _=>Q _) U,toR X,← rRN _ 2,← rRM (Y λ _=>Q _)];norm_num
  have ho:∫ x:J,‖(a6 ε₀ r hε₀ h (uS t):J->V) x‖^2=∫ ξ:J,(af ε₀ r ξ)^2*‖𝓕 (s.u t) ξ‖^2:=by
   have hh:∀f:SW J V,∫ x:J,‖(f:J->V) x‖^2=∫ ξ:J,‖𝓕 (f:J->V) ξ‖^2:=λ f=>by
    have he:∀(w:L2R3),‖w‖^2=∫ x:J,‖(w:J->V) x‖^2:=λ w=>by
     rw[lpN,eLpNorm_eq_lintegral_rpow_enorm U U];simp only[eTN];have hl:∫⁻ x:J,‖(w:J->V) x‖ₑ^(2:O)=eR (∫ x:J,‖(w:J->V) x‖^2):=(by rw[eFi (lpM w).norm.integrable_sq (B λ _=>Q _)];exact lC λ x=>by rw[← eRN,eRp (P _) U,rP2])
     rw[hl,eRp (Y λ _=>Q _) U,toR X,← rRN _ 2,← rRM (Y λ _=>Q _)];norm_num
    have h1:=congr_arg (λ y:O=>y^2) ((Lp.fourierTransformₗᵢ J V).norm_map (f.toLp 2 vl));rw[he,he] at h1;have hu:∫ x:J,‖((f.toLp 2 vl:L2R3):J->V) x‖^2=∫ x:J,‖(f:J->V) x‖^2:=iCA ((f.cL 2 vl).mono λ x hx=>by dsimp only;rw[hx])
    have hq:((Lp.fourierTransformₗᵢ J V (f.toLp 2 vl):L2R3):J->V)=ᵐ[vl] 𝓕 (f:J->V):=qD f.integrable (f.memLp 2 vl);have hs:∫ ξ:J,‖((Lp.fourierTransformₗᵢ J V (f.toLp 2 vl):L2R3):J->V) ξ‖^2=∫ ξ:J,‖𝓕 (f:J->V) ξ‖^2:=iCA (hq.mono λ ξ hξ=>by dsimp only;rw[hξ]);rw[hu,hs] at h1;exact h1.symm
   rw[hh (a6 ε₀ r hε₀ h (uS t)),huS t ht];congr 1;ext ξ;rw[aT hε₀ h (uS t) ξ,nM,cNR,rNA,mPw,sq_abs]
  rw[ho] at m;have hf:=congr_arg (λ y:O=>y^(1/2:O)) m;rwa[← rRN ‖d (wZ s t)‖ 2,← rRM (P _),
   show ((2:ℕ):O)*(1/2)=1 by norm_num,rP1] at hf
 let F:O->J->V:=λ c=>if c ∈ Icc a b then (a6 ε₀ r hε₀ h (as (uS c)):J->V) else 0;have hp:=a9 ha hab hb hε₀ h s uS huS;have n:∀c ∈ Icc a b,q6 (F c)=d (qG s c):=λ c hτ=>(by have h7:F c=(a6 ε₀ r hε₀ h (as (uS c)):J->V):=D hτ;have hg:qG s c=(as (uS c)).toLp 2 vl:=(by apply Lp.ext;filter_upwards [zN s ⟨ha.trans hτ.1,hτ.2.trans hb⟩,(as (uS c)).cL 2 vl] with x h1 h2;rw[h1,h2,au,huS c hτ];push_cast;rfl);have hn:((d (qG s c):L2R3):J->V)=ᵐ[vl] λ x=>𝓕⁻ (λ ξ=>((af ε₀ r ξ:O):V)*𝓕 (as (uS c):J->V) ξ) x:=(by rw[hg];exact qH _ g k (as (uS c)));apply Lp.ext;filter_upwards [qm (f:=F c) (by rw[h7];exact (a6 ε₀ r hε₀ h (as (uS c))).memLp 2 vl),hn] with x h1 h2;rw[h1,h7,h2];have hw:(a6 ε₀ r hε₀ h (as (uS c)):J->V) x=𝓕⁻ (𝓕 (a6 ε₀ r hε₀ h (as (uS c)):J->V)) x:=(ax _ x).symm;rw[hw];exact congrFun (congrArg 𝓕⁻ (funext λ ξ=>aT hε₀ h (as (uS c)) ξ)) x);have h5:Msb (uncurry F):=(by have h4:uncurry F=λ p:O × J=>if p.1 ∈ Icc a b then (a6 ε₀ r hε₀ h (as (uS p.1)):J->V) p.2 else 0:=(by ext ⟨c,x⟩;dsimp only[uncurry,F];split_ifs <;> rfl);rw[h4];exact hp.1);have hc:∀c,MemLp (F c) 2 vl:=λ c=>by
  by_cases hτ:c ∈ Icc a b
  ·simp only[F,D hτ];exact (a6 ε₀ r hε₀ h (as (uS c))).memLp 2 vl
  ·simp only[F,E hτ];exact MemLp.zero
 have z:Integrable (λ c=>‖q6 (F c)‖) vl:=by
  have h4:(λ c=>‖q6 (F c)‖)=(Icc a b).indicator (λ c=>‖d (qG s c)‖):=by
   ext c;by_cases hτ:c ∈ Icc a b
   ·rw[iM hτ,n c hτ]
   ·rw[iNM hτ,show F c=0 from E hτ,wt,nZ]
  rw[h4,iiIff mIcc];refine (((w4 s).mono_set (sIs ha hb)).norm.cM ‖d‖).mono' (d.cn.comp_aestronglyMeasurable ((w4 s).mono_set (sIs ha hb)).aM).norm (B λ c=>by rw[rN (P _)];exact d.le_opNorm _)
 have hd:∀c,Integrable (λ x:J=>‖F c x‖^(6/5:O)) vl:=λ c=>by
  by_cases hτ:c ∈ Icc a b
  ·simp only[F,D hτ];exact ay (a6 ε₀ r hε₀ h (as (uS c))) U
  ·simp only[F,E hτ,Pi.zero_apply,nZ,rZR (by norm_num:(6/5:O)≠0)];exact integrable_zero _ _ _
 have S:Integrable (λ c=>(∫ x:J,‖F c x‖^(6/5:O))^(5/3:O)) vl:=by
  have h4:(λ c=>(∫ x:J,‖F c x‖^(6/5:O))^(5/3:O))=(Icc a b).indicator (λ c=>(∫ x:J,‖(a6 ε₀ r hε₀ h (as (uS c)):J->V) x‖^(6/5:O))^(5/3:O)):=by
   ext c;by_cases hτ:c ∈ Icc a b
   ·rw[iM hτ];simp only[F,D hτ]
   ·rw[iNM hτ];simp only[F,E hτ,Pi.zero_apply,nZ,rZR (by norm_num:(6/5:O)≠0),integral_zero,rZR (by norm_num:(5/3:O)≠0)]
  rw[h4,iiIff mIcc];exact hPann_int
 have h6:=hj a b hab F h5 (λ c hτ=>E hτ) hc z hd S;have h3:∫ c in Icc a b,q0 (-c) (d (qG s c))=∫ c in Icc a b,q0 (-c) (q6 (F c)):=sICF mIcc λ c hτ=>by rw[n c hτ]
 have T:∫ c in Icc a b,(∫ x:J,‖F c x‖^(6/5:O))^(5/3:O)=∫ c in Icc a b,(∫ x:J,‖(a6 ε₀ r hε₀ h (as (uS c)):J->V) x‖^(6/5:O))^(5/3:O):=sICF mIcc λ c hτ=>by simp only[F,D hτ]
 rw[← h3,T] at h6;have q:=rLP (Q _) h6 (by norm_num:(0:O)<=1/2);rw[← rRN _ 2,← rRM (P _),show ((2:ℕ):O)*(1/2)=1 by norm_num,rP1,rM hi.le (Y λ _=>by positivity)] at q
 rw[N a (left_mem_Icc.mpr hab),N b (right_mem_Icc.mpr hab)] at v;exact v.trans (aLL lR q)
lemma a7:∃C_aG > (0:O),∀(n:ℤ),n<=-1->∀(G:SW J V),(∫ x:J,‖(a6 ((2:O)^n) 1 X oP G:J->V) x‖^(6/5:O))^(5/3:O)<=C_aG*((2:O)^n)⁻¹^2*∑ j:W,(∫ x:J,‖fderiv O (G:J->V) x (e3 j)‖^(6/5:O))^(5/3:O):=by
 obtain ⟨t,hu,hr⟩:=LP.vF (λ hf1 hf2=>qD hf1 hf2);set C_aG:O:=18*(2*C_Kφ)^2*a0^2*t^2+1;refine ⟨C_aG,by have:=C_Kφ_nonneg;have:=a3;positivity,λ n hn G=>?_⟩;set N:O:=(2:O)^n;have u:0 < N:=by positivity
 have hj:N < 1:=(by have h1:(2:O)^n<=(2:O)^(-1:ℤ):=zP0 U hn;norm_num at h1;linarith);let S:Finset ℤ:=Finset.Icc (n-1) 1;have h:a6 N 1 u oP G=a6 N 1 u oP (∑ k ∈ S,aA k G):=by
  have h0:∀(c:J),∑ k ∈ S,(φBump (((2:O)^k)⁻¹ • c)-φBump (((2:O)^(k-1))⁻¹ • c))=φBump (((2:O)^(1:ℤ))⁻¹ • c)-φBump (((2:O)^(n-2))⁻¹ • c):=λ c=>by
   have h4:∀(m:ℕ),∑ k ∈ Finset.Icc (n-1) ((n-1)+(m:ℤ)),(φBump (((2:O)^k)⁻¹ • c)-φBump (((2:O)^(k-1))⁻¹ • c))=φBump (((2:O)^((n-1)+(m:ℤ)))⁻¹ • c)-φBump (((2:O)^(n-2))⁻¹ • c):=λ m=>by
    induction m with
    | zero=>simp[show n-1-1=n-2 by ring]
    | succ m ih=>
     have hI:Finset.Icc (n-1) (n-1+((m+1:ℕ):ℤ))=insert (n-1+((m+1:ℕ):ℤ)) (Finset.Icc (n-1) (n-1+(m:ℤ))):=(by ext k;simp only[Finset.mem_Icc,Finset.mem_insert];omega);rw[hI,Finset.sum_insert (by simp only[Finset.mem_Icc];omega),ih,
      show n-1+((m+1:ℕ):ℤ)-1=n-1+(m:ℤ) by push_cast;ring];ring
   have h1:(1:ℤ)=(n-1)+((2-n).toNat:ℤ):=(by omega);have h2:=h4 (2-n).toNat;simpa only[← h1] using h2
  have h7:∀c:J,𝓕 (a6 N 1 u oP G:J->V) c=𝓕 (a6 N 1 u oP (∑ k ∈ S,aA k G):J->V) c:=λ c=>by
   rw[aT,aT];have h6:𝓕 ((∑ k ∈ S,aA k G:SW J V):J->V) c=((∑ k ∈ S,(φBump (((2:O)^k)⁻¹ • c)-φBump (((2:O)^(k-1))⁻¹ • c)):O):V)*𝓕 (G:J->V) c:=(by rw[← sFC];change (SchwartzMap.fourierTransformCLM V (∑ k ∈ S,aA k G)) c=_;rw[map_sum];simp only[SchwartzMap.sum_apply,sFC];have hq:∀k:ℤ,(SchwartzMap.fourierTransformCLM V (aA k G)) c=((φBump (((2:O)^k)⁻¹ • c)-φBump (((2:O)^(k-1))⁻¹ • c):O):V)*𝓕 (G:J->V) c:=λ k=>(by change 𝓕 (aA k G:J->V) c=_;rw[aA,aU,ψScaledS_apply]);rw[fSC rfl λ k _=>hq k,← fSm];push_cast;rfl);rw[h6,h0]
   by_cases hlo:‖c‖<=N/2
   ·rw[ak u hj hlo];simp
   ·by_cases hhi:2<=‖c‖
    ·rw[aj u hj (by linarith:2*1<=‖c‖)];simp
    ·push Not at hlo hhi
     have h8:φBump (((2:O)^(1:ℤ))⁻¹ • c)=1:=φBump_eq_one (by
      rw[zpow_one,nU,rN X,iMD,div_le_one U];linarith)
     have h9:φBump (((2:O)^(n-2))⁻¹ • c)=0:=φBump_eq_zero (by
      have ht:(2:O)^(n-2)=N/4:=(by dsimp only[N];rw[zpow_sub₀ (by norm_num:(2:O)≠0)];norm_num);rw[ht,nU,rN X,iMD,lDI X];linarith)
     rw[h8,h9,sub_zero,Complex.ofReal_one,e]
  ext x;change (a6 N 1 u oP G:J->V) x=(a6 N 1 u oP (∑ k ∈ S,aA k G):J->V) x;rw[← ax,← ax];exact congrFun (congrArg 𝓕⁻ (funext h7)) x
 rw[h];have hi:=aI u oP (∑ k ∈ S,aA k G);have g:(∫ x:J,‖((∑ k ∈ S,aA k G:SW J V):J->V) x‖^(6/5:O))^(5/6:O)<=∑ k ∈ S,(∫ x:J,‖(aA k G:J->V) x‖^(6/5:O))^(5/6:O):=by
  have hh:∀(T:Finset ℤ),(∫ x:J,‖((∑ k ∈ T,aA k G:SW J V):J->V) x‖^(6/5:O))^(5/6:O)<=∑ k ∈ T,(∫ x:J,‖(aA k G:J->V) x‖^(6/5:O))^(5/6:O):=λ T=>by
   classical
   induction T using Finset.induction_on with
   | empty=>simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/6:O)≠0)]
   | insert a s ha ih=>
    rw[Finset.sum_insert ha,Finset.sum_insert ha];exact (a4 (aA a G) (∑ k ∈ s,aA k G)).trans (aLL L ih)
  exact hh S
 have r:∀k ∈ S,(∫ x:J,‖(aA k G:J->V) x‖^(6/5:O))^(5/6:O)<=a0*((2:O)^k)⁻¹*∑ j:W,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O):=λ k _=>by
  have hb:=aL (p:=6/5) U k G;rw[show (1:O)/(6/5)=5/6 by norm_num] at hb
  refine hb.trans_eq ?_;congr 1;refine fSC rfl λ j _=>?_;congr 1;refine iCA (B λ x=>?_);congr 2;have h1:(aA k G:J->V)=λ y=>𝓕⁻ (λ c=>((LP.ψBump (((2:O)^k)⁻¹ • c):O):V)*𝓕 (G:J->V) c) y:=funext λ y=>by
    rw[← ax (aA k G) y];exact congrFun (congrArg 𝓕⁻ (funext λ c=>by
     rw[aA,aU,ψScaledS_apply];have hd:φBump (((2:O)^k)⁻¹ • c)-φBump (((2:O)^(k-1))⁻¹ • c)=LP.ψBump (((2:O)^k)⁻¹ • c):=(KH.ψBump_eq_diff k c).symm;rw[hd])) y
  dsimp only;rw[h1,show e3 j=KH.e3 j from rfl,KH.zw k j G x,← KH.qE k j G x,KH.ww k j G x]
 have h5:∑ k ∈ S,(((2:O)^k)⁻¹)^2<=6*N⁻¹^2:=by
  have M:∀k ∈ S,(((2:O)^k)⁻¹)^2=(4*N⁻¹^2)*(1/4:O)^(k - (n-1)).toNat:=λ k hk=>by
   have hw:n-1<=k:=(Finset.mem_Icc.mp hk).1;have hf:k=(n-1)+((k - (n-1)).toNat:ℤ):=by omega
   conv_lhs=>rw[hf]
   rw[zpow_add₀ (by norm_num:(2:O)≠0),zpow_sub₀ (by norm_num:(2:O)≠0),zpow_one,zpow_natCast,mul_inv,inv_div,mPw,div_pow,inv_pow,one_div,inv_pow,← pow_mul,mK _ 2,pow_mul,
    show (2:O)^2=4 by norm_num];dsimp only[N];rw[inv_pow];ring
  rw[fSC rfl M,← fMS];have hg:Set.InjOn (λ k:ℤ=>(k - (n-1)).toNat) (S:Set ℤ):=λ a ha b hb hab=>(by have hy:=(Finset.mem_Icc.mp ha).1;have hi:=(Finset.mem_Icc.mp hb).1;dsimp only at hab;omega);rw[← Finset.sum_image (f:=λ m:ℕ=>(1/4:O)^m) hg];set T:=S.image (λ k:ℤ=>(k - (n-1)).toNat);have he:T ⊆ Finset.range (T.sup id+1):=λ m hm=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm));have hx:∑ m ∈ T,(1/4:O)^m<=4/3:=by
   calc
    _<=∑ m ∈ Finset.range (T.sup id+1),(1/4:O)^m:=Finset.sum_le_sum_of_subset_of_nonneg he λ _ _ _=>by positivity
    _=((1/4:O)^(T.sup id+1)-1)/(1/4-1):=geom_sum_eq U _
    _=(1 - (1/4:O)^(T.sup id+1))/(3/4:O):=by ring
    _<=1/(3/4:O):=div_le_div_of_nonneg_right (by linarith[pNN (by norm_num:(0:O)<=1/4) (T.sup id+1)]) U
    _=4/3:=by norm_num
  nlinarith[show (0:O) < N⁻¹^2 by positivity]
 have v:∀j:W,(∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O))^2<=(6*N⁻¹^2)*(t^2*(∫ x:J,‖fderiv O (G:J->V) x (e3 j)‖^(6/5:O))^(5/3:O)):=λ j=>by
  have w:=Finset.sum_mul_sq_le_sq_mul_sq S (λ k=>((2:O)^k)⁻¹) (λ k=>(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O));have h3:∀k:ℤ,((∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O))^2=(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/3:O):=λ k=>(by rw[← rRN _ 2,← rRM (Y λ _=>by positivity),show (5/6:O)*((2:ℕ):O)=5/3 by norm_num])
  simp_rw[h3] at w;let ho:SW J V:=av j G;have hs:(ho:J->V)=λ y=>fderiv O (G:J->V) y (e3 j):=funext λ y=>aw j G y;have hp:=hr S ho;have z:=pLP (rNN (fSN λ _ _=>rNN (Y λ _=>by positivity) _) _) hp 2;rw[← rRN (_^(1/2:O)) 2,← rRM (fSN λ _ _=>rNN (Y λ _=>by positivity) _),
   show (1/2:O)*((2:ℕ):O)=1 by norm_num,rP1,mPw,
   ← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),
   show (5/6:O)*((2:ℕ):O)=5/3 by norm_num,hs] at z
  exact w.trans (mMM h5 z (fSN λ _ _=>rNN (Y λ _=>by positivity) _) X)
 have hc:(∫ x:J,‖(a6 N 1 u oP (∑ k ∈ S,aA k G):J->V) x‖^(6/5:O))^(5/6:O)<=(2*C_Kφ)*a0*∑ j:W,∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O):=(by have h1:=hi.trans (Z (g.trans (fSL r)) (by have:=C_Kφ_nonneg;positivity));refine h1.trans_eq ?_;simp_rw[fMS];rw[Finset.sum_comm];refine fSC rfl λ j _=>fSC rfl λ k _=>by ring)
 have d:=pLP (rNN (Y λ _=>by positivity) _) hc 2;rw[← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),
  show (5/6:O)*((2:ℕ):O)=5/3 by norm_num,mPw,mPw] at d
 have hl:(∑ j:W,∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O))^2<=3*∑ j:W,(∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O))^2:=(by have w:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (W)) (λ _=>(1:O)) (λ j=>∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O));simpa only[e,one_pow,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] using w);have q:∑ j:W,(∑ k ∈ S,((2:O)^k)⁻¹*(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G:J->V) y (e3 j)) x‖^(6/5:O))^(5/6:O))^2<=(6*N⁻¹^2*t^2)*∑ j:W,(∫ x:J,‖fderiv O (G:J->V) x (e3 j)‖^(6/5:O))^(5/3:O):=(by rw[fMS];exact fSL λ j _=>(v j).trans_eq A);refine d.trans ((Z (hl.trans (Z q U)) X).trans ?_);have hv:0<=N⁻¹^2*∑ j:W,(∫ x:J,‖fderiv O (G:J->V) x (e3 j)‖^(6/5:O))^(5/3:O):=mN (Q _) (fSN λ _ _=>rNN (Y λ _=>by positivity) _);dsimp only[C_aG];nlinarith
lemma b2 (k:ℤ) (j:W):∫ z:J,‖KH.wW k j z‖=(2:O)^k*∫ z:J,‖(KH.wH j:J->V) z‖:=by set M:O:=(2:O)^k;have b:0 < M:=X;have a:(λ z:J=>‖KH.wW k j z‖)=λ z=>M^4*‖(KH.wH j:J->V) (M • z)‖:=(by ext z;dsimp only[KH.wW];rw[nM,cNR,rN X]);rw[a,iCM,mCS vl (λ z:J=>‖(KH.wH j:J->V) z‖) M,fEf,aOP X,sEM,← mAs];congr 1;field_simp[b.ne']
lemma aN {l b:O} (s:Sln l) (hb:b ∈ Icc (-l) l) (n:ℤ) (S:Finset ℤ) (hSn:∀k ∈ S,k<=n):∑ k ∈ S,∑ j:W,‖KH.zy k j (wZ s b)‖^2<=8*π^2*∫ ξ in {ξ:J | ‖ξ‖<=2*(2:O)^n},‖ξ‖^2*‖𝓕 (s.u b) ξ‖^2:=by
 obtain ⟨a,N⟩:=s.schwartz b hb;have hf:wZ s b=a.toLp 2 vl:=(by apply Lp.ext;filter_upwards [vk s hb,a.cL 2 vl] with x m y;rw[m,y,N]);have v:((Lp.fourierTransformₗᵢ J V (wZ s b):L2R3):J->V)=ᵐ[vl] 𝓕 (a:J->V):=(by rw[hf];exact qD a.integrable (a.memLp 2 vl));have q:∀(k:ℤ) (j:W),‖KH.zy k j (wZ s b)‖^2=∫ ξ:J,(2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2:=λ k j=>by
  dsimp only[KH.zy];rw[ES.qU,(Lp.fourierTransformₗᵢ J V).symm.norm_map];have r:∀(w:L2R3),‖w‖^2=∫ ξ:J,‖(w:J->V) ξ‖^2:=λ w=>by
   rw[lpN,eLpNorm_eq_lintegral_rpow_enorm U U];simp only[eTN];have hl:∫⁻ ξ:J,‖(w:J->V) ξ‖ₑ^(2:O)=eR (∫ ξ:J,‖(w:J->V) ξ‖^2):=(by rw[eFi (lpM w).norm.integrable_sq (B λ _=>Q _)];exact lC λ ξ=>by rw[← eRN,eRp (P _) U,rP2])
   rw[hl,eRp (Y λ _=>Q _) U,toR X,← rRN _ 2,← rRM (Y λ _=>Q _)];norm_num
  rw[r];refine iCA ?_;filter_upwards [ES.wB (KH.mD k j) (KH.wd k j).aM (KH.wK k j) (Lp.fourierTransformₗᵢ J V (wZ s b)),v] with ξ m y;rw[m,y,KH.mD,nM,nM,nM,Complex.norm_I,mul_one,cNR,cNR,rNA,rN (LP.ψBump_nonneg _),mPw,mPw,sq_abs]
 have h:=aW a;have t:∀(k:ℤ) (j:W),Integrable (λ ξ:J=>(2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2) vl:=λ k j=>by
  refine (h.cM (4*π^2)).mono' ?_ (B λ ξ=>?_)
  ·rw[← sFC a]
   exact ((((H.mul (pCA 2 _ j)).pow 2).mul ((LP.wuψBump.cn.comp (continuous_const_smul _)).pow 2)).mul ((𝓕 a).cn.norm.pow 2)).aM
  ·rw[rN X]
   have z:LP.ψBump (((2:O)^k)⁻¹ • ξ)^2<=1:=(by have h0:=LP.ψBump_nonneg (((2:O)^k)⁻¹ • ξ);have m:=LP.ψBump_le_one (((2:O)^k)⁻¹ • ξ);nlinarith);have M:(ξ j)^2<=‖ξ‖^2:=(by have:=pNL ξ j;rw[rNA] at this;nlinarith[sq_abs (ξ j),abs_nonneg (ξ j),P ξ]);have m:(2*π*ξ j)^2<=4*π^2*‖ξ‖^2:=by
    rw[show (2*π*ξ j)^2=4*π^2*(ξ j)^2 by ring]
    exact Z M X
   calc
    (2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2
     <=(4*π^2*‖ξ‖^2)*1*‖𝓕 (a:J->V) ξ‖^2:=F (mMM m z (Q _) X) (Q _)
    _=4*π^2*(‖ξ‖^2*‖𝓕 (a:J->V) ξ‖^2):=by ring
 have c:MsS {ξ:J | ‖ξ‖<=2*(2:O)^n}:=mLe cN.mB mC;simp_rw[q];have d:∀k ∈ S,(∑ j:W,∫ ξ:J,(2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2)=∫ ξ:J,∑ j:W,(2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2:=λ k _=>(intFS Finset.univ λ j _=>t k j).symm;rw[fSC rfl d,← intFS S λ k _=>iFS Finset.univ λ j _=>t k j];rw[N,← iInd c,← iCM];refine iMo (iFS S λ k _=>iFS Finset.univ λ j _=>t k j) (((h.indicator c).cM (8*π^2))) λ ξ=>?_;have f:∑ k ∈ S,∑ j:W,(2*π*ξ j)^2*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*‖𝓕 (a:J->V) ξ‖^2=(4*π^2)*(∑ k ∈ S,LP.ψBump (((2:O)^k)⁻¹ • ξ)^2)*(‖ξ‖^2*‖𝓕 (a:J->V) ξ‖^2):=by
  have g:∑ j:W,(ξ j)^2=‖ξ‖^2:=(by rw[EuclideanSpace.norm_sq_eq];exact fSC rfl λ j _=>by rw[rNA,sq_abs])
  calc
   _=∑ k ∈ S,(4*π^2)*LP.ψBump (((2:O)^k)⁻¹ • ξ)^2*(∑ j:W,(ξ j)^2)*‖𝓕 (a:J->V) ξ‖^2:=by
     refine fSC rfl λ k _=>?_;rw[fMS,fSm]
     refine fSC rfl λ j _=>by ring
   _=_:=by rw[g,fMS,fSm];refine fSC rfl λ k _=>by ring
 rw[f]
 by_cases hξ:‖ξ‖<=2*(2:O)^n
 ·rw[iM (show ξ ∈ {ξ:J | ‖ξ‖<=2*(2:O)^n} from hξ)]
  have y:=LP.vRψBump_sq_le S ξ;have h3:0<=4*π^2*(‖ξ‖^2*‖𝓕 (a:J->V) ξ‖^2):=X;nlinarith
 ·rw[iNM (show ξ ∉ {ξ:J | ‖ξ‖<=2*(2:O)^n} from hξ),C]
  push Not at hξ;have p:∀k ∈ S,LP.ψBump (((2:O)^k)⁻¹ • ξ)=0:=λ k v=>by
   rw[KH.ψBump_eq_diff];have h5:(2:O)^k<=(2:O)^n:=zP0 U (hSn k v);have h4:(2:O)^(k-1)<=(2:O)^n:=zP0 U (by linarith[hSn k v]);have m:2<=‖((2:O)^k)⁻¹ • ξ‖:=(by rw[nU,rN X,iMD,lDI X];linarith);have y:2<=‖((2:O)^(k-1))⁻¹ • ξ‖:=(by rw[nU,rN X,iMD,lDI X];linarith);rw[show LP.φBump (((2:O)^k)⁻¹ • ξ)=0 from φBump_eq_zero m,
    show LP.φBump (((2:O)^(k-1))⁻¹ • ξ)=0 from φBump_eq_zero y,sub_self]
  have T:∑ k ∈ S,LP.ψBump (((2:O)^k)⁻¹ • ξ)^2=0:=fSZ λ k v=>by rw[p k v,zero_pow U]
  rw[T];simp
private lemma aR {v v₁ v₂ v₃ v₄:J->V} (h1:AEMeasurable (λ y=>eR (‖v₁ y‖^6)) vl) (h2:AEMeasurable (λ y=>eR (‖v₂ y‖^6)) vl) (h3:AEMeasurable (λ y=>eR (‖v₃ y‖^6)) vl) (h4:AEMeasurable (λ y=>eR (‖v₄ y‖^6)) vl) (hae:v=ᵐ[vl] λ y=>v₁ y-cI*v₂ y-cI*v₃ y-cI*v₄ y):(∫⁻ y:J,eR (‖v y‖^6))^(1/3:O)<=eR 16*((∫⁻ y:J,eR (‖v₁ y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖v₂ y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖v₃ y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖v₄ y‖^6))^(1/3:O)):=by
 have k:∀ᵐ y:J,eR (‖v y‖^6)<=eR 4096*(eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)+eR (‖v₃ y‖^6)+eR (‖v₄ y‖^6)):=by
  filter_upwards [hae] with y r;rw[← eRa X X,← eRa X X,← eRa X X,← eRm U];refine eRl ?_;have c:‖v y‖<=‖v₁ y‖+‖v₂ y‖+‖v₃ y‖+‖v₄ y‖:=(by rw[r];have q:=nS (v₁ y-cI*v₂ y-cI*v₃ y) (cI*v₄ y);have p:=nS (v₁ y-cI*v₂ y) (cI*v₃ y);have n:=nS (v₁ y) (cI*v₂ y);simp only[nM,Complex.norm_I,e] at q p n;linarith);set M:=max (max ‖v₁ y‖ ‖v₂ y‖) (max ‖v₃ y‖ ‖v₄ y‖);have u:‖v₁ y‖+‖v₂ y‖+‖v₃ y‖+‖v₄ y‖<=4*M:=(by have:‖v₁ y‖<=M:=(lML ‖v₁ y‖ ‖v₂ y‖).trans (lML _ _);have:‖v₂ y‖<=M:=(lMR ‖v₁ y‖ ‖v₂ y‖).trans (lML _ _);have:‖v₃ y‖<=M:=(lML ‖v₃ y‖ ‖v₄ y‖).trans (lMR _ _);have:‖v₄ y‖<=M:=(lMR ‖v₃ y‖ ‖v₄ y‖).trans (lMR _ _);linarith);have t:M^6<=‖v₁ y‖^6+‖v₂ y‖^6+‖v₃ y‖^6+‖v₄ y‖^6:=by
   rcases le_total (max ‖v₁ y‖ ‖v₂ y‖) (max ‖v₃ y‖ ‖v₄ y‖) with h | h
   ·have a:M=max ‖v₃ y‖ ‖v₄ y‖:=max_eq_right h
    rw[a];rcases le_total ‖v₃ y‖ ‖v₄ y‖ with b | b
    ·rw[max_eq_right b];linarith[pNN (P (v₁ y)) 6,pNN (P (v₂ y)) 6,pNN (P (v₃ y)) 6]
    ·rw[max_eq_left b];linarith[pNN (P (v₁ y)) 6,pNN (P (v₂ y)) 6,pNN (P (v₄ y)) 6]
   ·have a:M=max ‖v₁ y‖ ‖v₂ y‖:=max_eq_left h
    rw[a];rcases le_total ‖v₁ y‖ ‖v₂ y‖ with b | b
    ·rw[max_eq_right b];linarith[pNN (P (v₁ y)) 6,pNN (P (v₃ y)) 6,pNN (P (v₄ y)) 6]
    ·rw[max_eq_left b];linarith[pNN (P (v₂ y)) 6,pNN (P (v₃ y)) 6,pNN (P (v₄ y)) 6]
  have s:=pLP (P _) (c.trans u) 6;rw[mPw,show (4:O)^6=4096 by norm_num] at s;nlinarith
 have m:∫⁻ y:J,eR (‖v y‖^6)<=eR 4096*((∫⁻ y:J,eR (‖v₁ y‖^6))+(∫⁻ y:J,eR (‖v₂ y‖^6))+(∫⁻ y:J,eR (‖v₃ y‖^6))+(∫⁻ y:J,eR (‖v₄ y‖^6))):=(by refine (lintegral_mono_ae k).trans_eq ?_;have g:AEMeasurable (λ y=>eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)) vl:=h1.add h2;have f:AEMeasurable (λ y=>eR (‖v₁ y‖^6)+eR (‖v₂ y‖^6)+eR (‖v₃ y‖^6)) vl:=g.add h3;rw[lCM _ _ eNt,lAL f,lAL g,lAL h1]);have d:=eL m (by norm_num:(0:O)<=1/3);rw[eM _ _ U,eRp U U,
  show (4096:O)^(1/3:O)=16 by
   rw[show (4096:O)=16^(3:ℕ) by norm_num,← rRN,← rRM U];norm_num] at d
 refine d.trans (am ?_ _);exact (ENNReal.rpow_add_le_add_rpow _ _ U U).trans (aLL ((ENNReal.rpow_add_le_add_rpow _ _ U U).trans (aLL (ENNReal.rpow_add_le_add_rpow _ _ U U) L)) L)
set_option maxHeartbeats 2400000 in
open Classical in
lemma aF:∃C_B > (0:O),∀{l a b:O},-l<=a->a < b->b<=l->∀(s:Sln l),∀(FA FB:O->J->V),(∀t ∈ Icc a b,∃FAs:SW J V,FA t=(FAs:J->V))->(∀t ∈ Icc a b,∃FBs:SW J V,FB t=(FBs:J->V))->ContinuousOn (λ p:O × J=>FA p.1 p.2) (Icc a b ×ˢ univ)->ContinuousOn (λ p:O × J=>FB p.1 p.2) (Icc a b ×ˢ univ)->IgO (λ t=>(∫ x:J,‖FA t x‖)^2) (Icc a b) vl->IgO (λ t=>(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O)) (Icc a b) vl->(∀t ∈ Icc a b,∀x:J,‖FB t x‖<=2*‖s.u t x‖^5)->
    let G:O->J->V:=λ t x=>((‖s.u t x‖^4:O):V)*s.u t x-FA t x-FB t x
    (∀j:W,IgO (λ t=>(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O)) (Icc a b) vl)->
    ∀(n:ℤ) (S:Finset ℤ),(∀k ∈ S,k<=n)->∑ k ∈ S,∑ j:W,∫ t in Icc a b,(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)<=C_B*(∑ k ∈ S,∑ j:W,‖KH.zy k j (wZ s b)‖^2+((2:O)^n)^3*(∫ t in Icc a b,(∫ x:J,‖FA t x‖)^2)+((2:O)^n)^2*(∫ t in Icc a b,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O))+∑ j:W,∫ t in Icc a b,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O)):=by
 obtain ⟨xv,y0,u4⟩:=zx;obtain ⟨pr,xs,vr⟩:=wR;obtain ⟨xu,u7,uf⟩:=z8;obtain ⟨ui,xx,xn⟩:=LP.vF (λ hf1 hf2=>qD hf1 hf2);set pA:O:=∑ j:W,(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O);set pB:O:=∑ j:W,(∫ z:J,‖(KH.wH j:J->V) z‖)^2;have x5:0<=pA:=fSN λ _ _=>rNN (Y λ _=>by positivity) _;have x4:0<=pB:=fSN λ _ _=>Q _;set v:O:=4*pr*xv+xu;have pp:0 < v:=by positivity
 set C_B:O:=16*max (4*pr) (max (2*v*(pA+1)) (max (2*v*(pB+1)) (v*ui^2)));refine ⟨C_B,by positivity,λ {l a b} ha hab hb s FA FB hFA_s hFB_s hFA_c hFB_c hFA_int hFB_int hFB_dom hG_int n S hSn=>?_⟩;let G:O->J->V:=λ t x=>((‖s.u t x‖^4:O):V)*s.u t x-FA t x-FB t x;have p6:a<=b:=hab.le;have h0:Icc a b ⊆ Icc (-l) l:=sIs ha hb;have u5:ContinuousOn (λ p:O × J=>s.u p.1 p.2) (Icc a b ×ˢ univ):=s.smooth.cO.mono (Set.prod_mono h0 Subset.rfl);have uv:ContinuousOn (λ p:O × J=>G p.1 p.2) (Icc a b ×ˢ univ):=(((cOR.comp_continuousOn (u5.norm.pow 4)).mul u5).sub hFA_c).sub hFB_c;have p9:∀t ∈ Icc a b,∃Gs:SW J V,G t=(Gs:J->V):=λ t ht=>(by obtain ⟨fs,pw⟩:=s.schwartz t (h0 ht);obtain ⟨FAs,hn⟩:=hFA_s t ht;obtain ⟨FBs,hj⟩:=hFB_s t ht;refine ⟨as fs-FAs-FBs,funext λ x=>?_⟩;change _=(as fs:J->V) x - (FAs:J->V) x - (FBs:J->V) x;rw[au,← pw,← hn,← hj]);have u2:IgO (λ t=>∫ x:J,‖FA t x‖) (Icc a b) vl:=(by have uy:SMs (λ t=>∫ x:J,‖if t ∈ Icc a b then FA t x else 0‖):=(by have hm:=az (mIcc.prod MeasurableSet.univ) hFA_c;have hc:(λ p:O × J=>if p.1 ∈ Icc a b then FA p.1 p.2 else 0)=(Icc a b ×ˢ (univ:Set J)).indicator (λ p=>FA p.1 p.2):=(by ext ⟨t,x⟩;by_cases ht:t ∈ Icc a b <;> simp[ht]);exact (hc ▸ hm).norm.integral_prod_right');have v5:ASM (λ t=>∫ x:J,‖FA t x‖) (vl.restrict (Icc a b)):=uy.aM.restrict.congr (by filter_upwards [aRM mIcc] with t ht;exact iCA (B λ x=>by dsimp only;rw[D ht]));refine ((continuousOn_const (c:=(1:O))).integrableOn_Icc.add hFA_int).mono' v5 ?_;filter_upwards [aRM mIcc] with t _;rw[rN (Y λ _=>P _),Pi.add_apply];nlinarith[Q ((∫ x:J,‖FA t x‖)-1)]);have uo:∀(k:ℤ) (j:W),∫ t in Icc a b,(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)<=16*(4*pr*‖KH.zy k j (wZ s b)‖^2+v*((2:O)^k)^3*(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2)+v*((2:O)^k)^2*(∫ z:J,‖(KH.wH j:J->V) z‖)^2*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O))+v*∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O)):=λ k j=>by
  have x0:∀t ∈ Icc a b,∀y:J,fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)=∫ z:J,KH.wW k j (y-z)*s.u t z:=λ t ht y=>(by obtain ⟨fs,pw⟩:=s.schwartz t (h0 ht);have pf:(λ x:J=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x)=λ x=>𝓕⁻ (λ ξ=>(LP.ψBump (((2:O)^k)⁻¹ • ξ):V)*𝓕 (fs:J->V) ξ) x:=(by ext x;refine congr_arg (λ f:J->V=>𝓕⁻ f x) (funext λ ξ=>?_);have hd:φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ)=LP.ψBump (((2:O)^k)⁻¹ • ξ):=(KH.ψBump_eq_diff k ξ).symm;rw[hd,pw]);rw[pf,show e3 j=KH.e3 j from rfl,KH.zw k j fs y,← KH.qE k j fs y];exact iCA (B λ z=>by dsimp only;rw[pw]));have x6:∀t ∈ Icc a b,((KH.zy k j (wZ s t):L2R3):J->V)=ᵐ[vl] λ y=>fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j):=λ t ht=>(by obtain ⟨fs,pw⟩:=s.schwartz t (h0 ht);have vx:wZ s t=fs.toLp 2 vl:=(by apply Lp.ext;filter_upwards [vk s (h0 ht),fs.cL 2 vl] with x h1 h2;rw[h1,h2,pw]);rw[vx];refine (qH (KH.mD k j) (KH.wd k j).aM (KH.wK k j) fs).mono λ y hy=>?_;dsimp only[KH.zy];rw[hy,← KH.qE k j fs y,x0 t ht y];exact iCA (B λ z=>by rw[pw]));have x3:=KH.grad_Pdy_L6_integrableOn ha hb s k j;let he:(O->J->V)->O->J->V:=λ H g x=>∫ y:J,KH.wW k j (x-y)*(Icc a b).indicator (λ h9=>H h9 y) g;have pv:∀{H:O->J->V},ContinuousOn (λ p:O × J=>H p.1 p.2) (Icc a b ×ˢ univ)->Msb (uncurry (he H)):=λ {H} hHc=>(by have v2:Msb (uncurry λ g y=>(Icc a b).indicator (λ h9=>H h9 y) g):=(by have hc:(uncurry λ g y=>(Icc a b).indicator (λ h9=>H h9 y) g)=(Icc a b ×ˢ (univ:Set J)).indicator (λ p=>H p.1 p.2):=(by ext ⟨g,y⟩;by_cases q:g ∈ Icc a b <;> simp[q]);rw[hc];exact (az (mIcc.prod MeasurableSet.univ) hHc).mB);exact (((KH.wi k j).comp (cFst.snd.sub cSnd)).sM.mul (v2.sM.comp_measurable (mFst.fst.prodMk mSnd))).integral_prod_right'.mB);have r:∀(H:O->J->V) (g:O),g ∉ Icc a b->he H g=0:=λ H g q=>(by ext x;simp[he,iNM q]);have N:∀(H:O->J->V) (g:O) (Hs:SW J V),g ∈ Icc a b->H g=(Hs:J->V)->MemLp (he H g) 2 vl/\q6 (he H g)=KH.zy k j (Hs.toLp 2 vl):=λ H g Hs q hHs=>(by have xc:he H g=λ x=>𝓕⁻ (λ ξ=>KH.mD k j ξ*𝓕 (Hs:J->V) ξ) x:=(by ext x;dsimp only[he];simp_rw[iM q,hHs];exact KH.qE k j Hs x);have h1:=qH (KH.mD k j) (KH.wd k j).aM (KH.wK k j) Hs;have vn:𝓕⁻ (λ ξ=>KH.mD k j ξ*𝓕 (Hs:J->V) ξ)=he H g:=xc.symm;rw[vn] at h1;have ut:MemLp (he H g) 2 vl:=(lpM _).ae_eq h1;refine ⟨ut,Lp.ext ((qm ut).trans h1.symm)⟩);let M:=he FA;let h7:=he FB;let h8:=he G;have hs:=pv hFA_c;have hr:=pv hFB_c;have p7:=pv uv;have hu:∀g,MemLp (M g) 2 vl:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨FAs,hn⟩:=hFA_s g q;exact (N FA g FAs q hn).1
   ·dsimp only[M];rw[r FA g q];exact MemLp.zero
  have pa:∀g,MemLp (h7 g) 2 vl:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨FBs,hj⟩:=hFB_s g q;exact (N FB g FBs q hj).1
   ·dsimp only[h7];rw[r FB g q];exact MemLp.zero
  have pj:∀g,MemLp (h8 g) 2 vl:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨Gs,p3⟩:=p9 g q;exact (N G g Gs q p3).1
   ·dsimp only[h8];rw[r G g q];exact MemLp.zero
  have p1:Integrable (λ g=>‖q6 (M g)‖) vl:=by
   have xh:∀g,‖q6 (M g)‖<=Real.sqrt (∫ z:J,‖KH.wW k j z‖^2)*(Icc a b).indicator (λ h9=>∫ x:J,‖FA h9 x‖) g:=λ g=>by
    by_cases q:g ∈ Icc a b
    ·obtain ⟨FAs,hn⟩:=hFA_s g q
     have hY:=KH.zf (p:=2) U (KH.wi k j) (by simpa only[rP2] using KH.v9 k j) FAs.integrable;have x1:‖q6 (M g)‖^2<=(∫ z:J,‖KH.wW k j z‖^2)*(∫ x:J,‖FA g x‖)^2:=(by rw[ES.w6 (hu g)];have hc:(λ x=>‖M g x‖^2)=λ x=>‖∫ y:J,KH.wW k j (x-y)*(FAs:J->V) y‖^(2:O):=(by ext x;dsimp only[M,he];simp_rw[iM q,hn];exact (rP2 _).symm);rw[hc];simpa only[rP2,hn] using hY.2);rw[iM q];have vd:(Real.sqrt (∫ z:J,‖KH.wW k j z‖^2)*∫ x:J,‖FA g x‖)^2=(∫ z:J,‖KH.wW k j z‖^2)*(∫ x:J,‖FA g x‖)^2:=(by rw[mPw,Real.sq_sqrt (Y λ _=>Q _)]);nlinarith[x1,vd,P (q6 (M g)),mN (Real.sqrt_nonneg (∫ z:J,‖KH.wW k j z‖^2)) (Y (μ:=vl) λ x:J=>P (FA g x))]
    ·dsimp only[M];rw[r FA g q,iNM q,C,wt,nZ]
   exact (((iiIff mIcc).mpr u2).cM _).mono' (q7 hs hu).norm.aM (B λ g=>by rw[rN (P _)];exact xh g)
  have hv:Integrable (λ g=>‖q6 (h7 g)‖) vl:=by
   have vm:Integrable (λ g=>(2*‖KH.zy k j‖)*(Icc a b).indicator (λ h9=>‖qG s h9‖) g) vl:=((iiIff mIcc).mpr ((w4 s).mono_set h0).norm).cM _;refine vm.mono' (q7 hr pa).norm.aM (B λ g=>?_);rw[rN (P _)]
   by_cases q:g ∈ Icc a b
   ·obtain ⟨FBs,hj⟩:=hFB_s g q
    rw[iM q,(N FB g FBs q hj).2];have vb:‖FBs.toLp 2 vl‖<=2*‖qG s g‖:=by
     have h1:‖FBs.toLp 2 vl‖^2<=(2*‖qG s g‖)^2:=by
      have hL:‖FBs.toLp 2 vl‖^2=∫ x:J,‖(FBs:J->V) x‖^2:=(by have hq:FBs.toLp 2 vl=q6 (FBs:J->V):=Lp.ext ((FBs.cL 2 vl).trans (qm (FBs.memLp 2 vl)).symm);rw[hq,ES.w6 (FBs.memLp 2 vl)]);have hR:‖qG s g‖^2=∫ x:J,‖((qG s g:L2R3):J->V) x‖^2:=by
       rw[lpN,eLpNorm_eq_lintegral_rpow_enorm U U];simp only[eTN];have hl:∫⁻ x:J,‖((qG s g:L2R3):J->V) x‖ₑ^(2:O)=eR (∫ x:J,‖((qG s g:L2R3):J->V) x‖^2):=(by rw[eFi (lpM _).norm.integrable_sq (B λ _=>Q _)];exact lC λ x=>by rw[← eRN,eRp (P _) U,rP2])
       rw[hl,eRp (Y λ _=>Q _) U,toR X,← rRN _ 2,← rRM (Y λ _=>Q _)];norm_num
      rw[hL,mPw,hR,← iCM];refine iMd (FBs.memLp 2 vl).norm.integrable_sq ((lpM _).norm.integrable_sq.cM _) ?_;filter_upwards [zN s (h0 q)] with x hx;rw[hx,nM,norm_pow,cNR,rN (P _),show ‖s.u g x‖^4*‖s.u g x‖=‖s.u g x‖^5 by ring,← hj]
      have v3:=pLP (P _) (hFB_dom g q x) 2;rw[mPw] at v3;norm_num at v3 ⊢;exact v3
     nlinarith[P (FBs.toLp 2 vl),P (qG s g)]
    exact ((KH.zy k j).le_opNorm _).trans (by nlinarith[P (KH.zy k j)])
   ·dsimp only[h7];rw[r FB g q,iNM q,C,wt,nZ]
  have pz:∀g ∈ Icc a b,q6 (M g)+q6 (h7 g)+q6 (h8 g)=KH.zy k j (qG s g):=λ g q=>(by obtain ⟨FAs,hn⟩:=hFA_s g q;obtain ⟨FBs,hj⟩:=hFB_s g q;obtain ⟨Gs,p3⟩:=p9 g q;rw[(N FA g FAs q hn).2,(N FB g FBs q hj).2,(N G g Gs q p3).2,← map_add,← map_add];congr 1;apply Lp.ext;filter_upwards [Lp.coeFn_add (FAs.toLp 2 vl+FBs.toLp 2 vl) (Gs.toLp 2 vl),Lp.coeFn_add (FAs.toLp 2 vl) (FBs.toLp 2 vl),FAs.cL 2 vl,FBs.cL 2 vl,Gs.cL 2 vl,zN s (h0 q)] with x h1 h2 h3 h4 h5 h6;rw[h1,Pi.add_apply,h2,Pi.add_apply,h3,h4,h5,h6,← hn,← hj,← p3];dsimp only[G];push_cast;ring);have pn:Integrable (λ g=>‖q6 (h8 g)‖) vl:=by
   have vz:Integrable (λ g=>(Icc a b).indicator (λ h9=>‖KH.zy k j (qG s h9)‖) g) vl:=(iiIff mIcc).mpr (IntegrableOn.mono_set ((KH.zy k j).integrable_comp (w4 s)) h0).norm;refine ((vz.add p1).add hv).mono' (q7 p7 pj).norm.aM (B λ g=>?_);rw[rN (P _)];dsimp only[Pi.add_apply]
   by_cases q:g ∈ Icc a b
   ·rw[iM q]
    have hc:q6 (h8 g)=KH.zy k j (qG s g)-q6 (M g)-q6 (h7 g):=(by have:=pz g q;rw[← this];abel);rw[hc];exact (nS _ _).trans (aLL (nS _ _) L)
   ·dsimp only[h8];rw[r G g q,wt,nZ,iNM q,zero_add];exact aNN (P _) (P _)
  have p2:∀g,Integrable (λ x:J=>‖M g x‖^(6/5:O)) vl/\(∫ x:J,‖M g x‖^(6/5:O))^(5/3:O)<=((2:O)^k)^3*(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O)*(Icc a b).indicator (λ h9=>(∫ x:J,‖FA h9 x‖)^2) g:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨FAs,hn⟩:=hFA_s g q
    have hY:=KH.zf (p:=6/5) U (KH.wi k j) (KH.zA k j).1 FAs.integrable;have u1:(λ x:J=>‖M g x‖^(6/5:O))=λ x=>‖∫ y:J,KH.wW k j (x-y)*(FAs:J->V) y‖^(6/5:O):=(by ext x;dsimp only[M,he];simp_rw[iM q,hn]);refine ⟨by rw[u1];exact hY.1,?_⟩;rw[u1,iM q];have pd:=rLP (Y λ _=>by positivity) hY.2 (by norm_num:(0:O)<=5/3);rw[rM (Y λ _=>by positivity) X,← rRM (Y λ _=>P _),
     show (6/5:O)*(5/3)=((2:ℕ):O) by norm_num,rRN,(KH.zA k j).2] at pd
    simpa only[hn] using pd
   ·dsimp only[M];rw[r FA g q,iNM q,C]
    have hz:(λ _:J=>‖(0:V)‖^(6/5:O))=0:=(by ext _;simp[rZR (by norm_num:(6/5:O)≠0)]);refine ⟨by simpa only[Pi.zero_apply,hz] using (integrable_zero J O vl),?_⟩;simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/3:O)≠0)]
  have p0:∀g,Integrable (λ x:J=>‖h7 g x‖^(6/5:O)) vl/\(∫ x:J,‖h7 g x‖^(6/5:O))^(5/3:O)<=((2:O)^k)^2*(∫ z:J,‖(KH.wH j:J->V) z‖)^2*(Icc a b).indicator (λ h9=>(∫ x:J,‖FB h9 x‖^(6/5:O))^(5/3:O)) g:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨FBs,hj⟩:=hFB_s g q
    have hY:=KH.zO (p:=6/5) U (KH.vt k j) (KH.wi k j) FBs.cn (KH.wg FBs);have u1:(λ x:J=>‖h7 g x‖^(6/5:O))=λ x=>‖∫ y:J,KH.wW k j (x-y)*(FBs:J->V) y‖^(6/5:O):=(by ext x;dsimp only[h7,he];simp_rw[iM q,hj]);refine ⟨by rw[u1];exact hY.1,?_⟩;rw[u1,iM q];have pd:=rLP (Y λ _=>by positivity) hY.2 (by norm_num:(0:O)<=5/3);rw[rM X (Y λ _=>by positivity),← rRM (Y λ _=>P _),
     show (6/5:O)*(5/3)=((2:ℕ):O) by norm_num,rRN,b2 k j,mPw] at pd
    simpa only[hj] using pd
   ·dsimp only[h7];rw[r FB g q,iNM q,C]
    have hz:(λ _:J=>‖(0:V)‖^(6/5:O))=0:=(by ext _;simp[rZR (by norm_num:(6/5:O)≠0)]);refine ⟨by simpa only[Pi.zero_apply,hz] using (integrable_zero J O vl),?_⟩;simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/3:O)≠0)]
  have ph:∀g ∈ Icc a b,h8 g=LP.q8 k (λ y=>fderiv O (G g) y (e3 j)):=λ g q=>(by obtain ⟨Gs,p3⟩:=p9 g q;ext x;dsimp only[h8,he];simp_rw[iM q,p3];rw[KH.ww k j Gs x,← p3];rfl);have po:∀g,Integrable (λ x:J=>‖h8 g x‖^(6/5:O)) vl/\(∫ x:J,‖h8 g x‖^(6/5:O))^(5/3:O)<=(∫ z:J,‖LP.qV k z‖)^2*(Icc a b).indicator (λ h9=>(∫ x:J,‖fderiv O (G h9) x (e3 j)‖^(6/5:O))^(5/3:O)) g:=λ g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨Gs,p3⟩:=p9 g q
    let pq:SW J V:=av j Gs;have hf:(pq:J->V)=λ y=>fderiv O (G g) y (e3 j):=funext λ y=>by rw[p3];exact aw j Gs y
    have hY:=KH.zO (p:=6/5) U (LP.zh k) (LP.qC k) pq.cn (KH.wg pq);rw[ph g q,iM q];have u1:(λ x:J=>‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))=λ x=>‖∫ y:J,LP.qV k (x-y)*(pq:J->V) y‖^(6/5:O):=(by ext x;dsimp only[LP.q8];rw[hf]);refine ⟨by rw[u1];exact hY.1,?_⟩;rw[u1];have pd:=rLP (Y λ _=>by positivity) hY.2 (by norm_num:(0:O)<=5/3);rw[rM X (Y λ _=>by positivity),← rRM (Y λ _=>P _),
     show (6/5:O)*(5/3)=((2:ℕ):O) by norm_num,rRN] at pd
    simpa only[hf] using pd
   ·dsimp only[h8];rw[r G g q,iNM q,C]
    have hz:(λ _:J=>‖(0:V)‖^(6/5:O))=0:=(by ext _;simp[rZR (by norm_num:(6/5:O)≠0)]);refine ⟨by simpa only[Pi.zero_apply,hz] using (integrable_zero J O vl),?_⟩;simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/3:O)≠0)]
  have hh:Integrable (λ g=>(∫ x:J,‖M g x‖^(6/5:O))^(5/3:O)) vl:=(((iiIff mIcc).mpr hFA_int).cM _).mono' (((((cNm hs).pow_const (6/5:O)).sM).integral_prod_right').mB.pow_const _).sM.aestronglyMeasurable (B λ g=>by rw[rN (rNN (Y λ _=>by positivity) _)];exact (p2 g).2)
  have hg:Integrable (λ g=>(∫ x:J,‖h7 g x‖^(6/5:O))^(5/3:O)) vl:=(((iiIff mIcc).mpr hFB_int).cM _).mono' (((((cNm hr).pow_const (6/5:O)).sM).integral_prod_right').mB.pow_const _).sM.aestronglyMeasurable (B λ g=>by rw[rN (rNN (Y λ _=>by positivity) _)];exact (p0 g).2)
  have p8:Integrable (λ g=>(∫ x:J,‖h8 g x‖^(6/5:O))^(5/3:O)) vl:=(((iiIff mIcc).mpr (hG_int j)).cM _).mono' (((((cNm p7).pow_const (6/5:O)).sM).integral_prod_right').mB.pow_const _).sM.aestronglyMeasurable (B λ g=>by rw[rN (rNN (Y λ _=>by positivity) _)];exact (po g).2)
  have pu:Integrable (λ g=>q0 (-g) (q6 (M g))) vl:=integrableOn_univ.mp (qh (E:=univ) (p1.mono' (q7 hs hu).aM (B λ _=>L)).iO);have pt:Integrable (λ g=>q0 (-g) (q6 (h7 g))) vl:=integrableOn_univ.mp (qh (E:=univ) (hv.mono' (q7 hr pa).aM (B λ _=>L)).iO);have ub:Integrable (λ g=>q0 (-g) (q6 (h8 g))) vl:=integrableOn_univ.mp (qh (E:=univ) (pn.mono' (q7 p7 pj).aM (B λ _=>L)).iO);let IA:L2R3:=∫ g in Icc a b,q0 (-g) (q6 (M g));let IB:L2R3:=∫ g in Icc a b,q0 (-g) (q6 (h7 g));let IG:L2R3:=∫ g in Icc a b,q0 (-g) (q6 (h8 g));let f0:L2R3:=q0 (-b) (KH.zy k j (wZ s b))+cI • IA+cI • IB+cI • IG;let pg:O->L2R3:=λ t=>q0 t f0;let pe:O->L2R3:=λ t=>q0 t (∫ g in a..t,q0 (-g) (q6 (M g)));let pc:O->L2R3:=λ t=>q0 t (∫ g in a..t,q0 (-g) (q6 (h7 g)));let pb:O->L2R3:=λ t=>q0 t (∫ g in a..t,q0 (-g) (q6 (h8 g)));let ho:O->J->V:=λ t y=>inner V (KH.qX k y) (pg t);let p4:O->J->V:=λ t y=>inner V (KH.qX k y) (pe t);let p5:O->J->V:=λ t y=>inner V (KH.qX k y) (pc t);let pk:O->J->V:=λ t y=>inner V (KH.qX k y) (pb t);have pl:Msb (uncurry ho):=(((KH.qN k).comp cSnd).inner ((ES.qZ _).comp cFst)).mB;have py:Msb (uncurry p4):=(((KH.qN k).comp cSnd).inner ((KH.wI (KH.w5 pu a)).comp cFst)).mB;have px:Msb (uncurry p5):=(((KH.qN k).comp cSnd).inner ((KH.wI (KH.w5 pt a)).comp cFst)).mB;have u9:Msb (uncurry pk):=(((KH.qN k).comp cSnd).inner ((KH.wI (KH.w5 ub a)).comp cFst)).mB;have u8:∀{H:O->J->V} (hHs:∀g ∈ Icc a b,∃Hs:SW J V,H g=(Hs:J->V)) (g:O),KH.wX k (q6 (he H g))=q6 (he H g):=λ {H} hHs g=>by
   by_cases q:g ∈ Icc a b
   ·obtain ⟨Hs,vq⟩:=hHs g q;rw[(N H g Hs q vq).2,KH.qW]
   ·rw[r H g q,wt,map_zero]
  have hi:∀{H:O->J->V} (hHs:∀g ∈ Icc a b,∃Hs:SW J V,H g=(Hs:J->V)) (hpH:Integrable (λ g=>q0 (-g) (q6 (he H g))) vl) (t:O),KH.wX k (∫ g in Icc a t,q0 (-g) (q6 (he H g)))=∫ g in Icc a t,q0 (-g) (q6 (he H g)):=λ hHs hpH t=>(by dsimp only[KH.wX];rw[← (qR _ _ _).integral_comp_comm hpH.iO];exact sICF mIcc λ g _=>by rw[qp];exact congr_arg _ (u8 hHs g))
  have u6:∀t ∈ Icc a b,((pg t:L2R3):J->V)=ᵐ[vl] ho t:=λ t _=>(by have hP:KH.wX k (pg t)=pg t:=(by dsimp only[pg,f0,IA,IB,IG,KH.wX];rw[qp];congr 1;rw[map_add,map_add,map_add,map_smul,map_smul,map_smul,qp];change q0 (-b) (KH.wX k (KH.zy k j (wZ s b)))+cI • KH.wX k (∫ g in Icc a b,q0 (-g) (q6 (M g)))+cI • KH.wX k (∫ g in Icc a b,q0 (-g) (q6 (h7 g)))+cI • KH.wX k (∫ g in Icc a b,q0 (-g) (q6 (h8 g)))=_;rw[KH.qW,hi hFA_s pu b,hi hFB_s pt b,hi p9 ub b]);have h1:=KH.qA k (pg t);rwa[hP] at h1);have ul:∀t ∈ Icc a b,((q0 t (∫ g in Icc a t,q0 (-g) (q6 (M g))):L2R3):J->V)=ᵐ[vl] p4 t:=λ t ht=>(by have hc:pe t=q0 t (∫ g in Icc a t,q0 (-g) (q6 (M g))):=(by dsimp only[pe];rw[iIOL ht.1,sCS iAe]);rw[← hc];have hP:KH.wX k (pe t)=pe t:=(by rw[hc];dsimp only[KH.wX];rw[qp];exact congr_arg _ (hi hFA_s pu t));have h1:=KH.qA k (pe t);rwa[hP] at h1);have uk:∀t ∈ Icc a b,((q0 t (∫ g in Icc a t,q0 (-g) (q6 (h7 g))):L2R3):J->V)=ᵐ[vl] p5 t:=λ t ht=>(by have hc:pc t=q0 t (∫ g in Icc a t,q0 (-g) (q6 (h7 g))):=(by dsimp only[pc];rw[iIOL ht.1,sCS iAe]);rw[← hc];have hP:KH.wX k (pc t)=pc t:=(by rw[hc];dsimp only[KH.wX];rw[qp];exact congr_arg _ (hi hFB_s pt t));have h1:=KH.qA k (pc t);rwa[hP] at h1);have uj:∀t ∈ Icc a b,((q0 t (∫ g in Icc a t,q0 (-g) (q6 (h8 g))):L2R3):J->V)=ᵐ[vl] pk t:=λ t ht=>(by have hc:pb t=q0 t (∫ g in Icc a t,q0 (-g) (q6 (h8 g))):=(by dsimp only[pb];rw[iIOL ht.1,sCS iAe]);rw[← hc];have hP:KH.wX k (pb t)=pb t:=(by rw[hc];dsimp only[KH.wX];rw[qp];exact congr_arg _ (hi p9 ub t));have h1:=KH.qA k (pb t);rwa[hP] at h1);have vv:∀t ∈ Icc a b,KH.zy k j (wZ s t)=pg t-cI • pe t-cI • pc t-cI • pb t:=λ t ht=>by
   have hd:=congr_arg (KH.zy k j) (zX s (h0 ⟨p6,L⟩) (h0 ht));have ue:IgO (λ g=>q0 (-g) (qG s g)) (Icc a b) vl:=(qh (w4 s)).mono_set h0;rw[map_sub,map_smul,KH.zy,qp,qp] at hd;have v4:KH.zy k j (∫ g in b..t,q0 (-g) (qG s g))=-(∫ g in t..b,q0 (-g) (KH.zy k j (qG s g))):=(by rw[iIS t b,map_neg,iIOL ht.2,iIOL ht.2,← mIC,← mIC,← (KH.zy k j).integral_comp_comm (ue.mono_set (sIs ht.1 L))];congr 1;exact sICF mIcc λ g _=>qp _ _ _ (-g) (qG s g));have u0:∫ g in t..b,q0 (-g) (KH.zy k j (qG s g))=(IA - ∫ g in a..t,q0 (-g) (q6 (M g)))+(IB - ∫ g in a..t,q0 (-g) (q6 (h7 g)))+(IG - ∫ g in a..t,q0 (-g) (q6 (h8 g))):=by
    have ua:∀c d:O,a<=c->c<=d->d<=b->∫ g in c..d,q0 (-g) (KH.zy k j (qG s g))=(∫ g in c..d,q0 (-g) (q6 (M g)))+(∫ g in c..d,q0 (-g) (q6 (h7 g)))+(∫ g in c..d,q0 (-g) (q6 (h8 g))):=λ c d hac hcd hdb=>(by have vg:IgO (λ g=>q0 (-g) (q6 (M g))+q0 (-g) (q6 (h7 g))) (Icc c d) vl:=pu.iO.add pt.iO;rw[iIOL hcd,iIOL hcd,iIOL hcd,iIOL hcd,sCS iAe,sCS iAe,sCS iAe,sCS iAe,← iAd pu.iO pt.iO,← iAd vg ub.iO];exact sICF mIcc λ g q=>by rw[← pz g ⟨hac.trans q.1,q.2.trans hdb⟩,map_add,map_add])
    rw[ua t b ht.1 ht.2 L];have u3:∀{f:O->L2R3},Integrable f vl->∫ g in t..b,f g=(∫ g in Icc a b,f g)-(∫ g in a..t,f g):=λ {f} hf=>(by have h1:=intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (a:=a) (b:=t)) (hf.intervalIntegrable (a:=t) (b:=b));rw[iIOL p6,sCS iAe] at h1;exact eq_sub_of_add_eq' h1);rw[u3 pu,u3 pt,u3 ub]
   change KH.zy k j (wZ s t)=q0 (t-b) (KH.zy k j (wZ s b))-cI • q0 t (KH.zy k j (∫ g in b..t,q0 (-g) (qG s g))) at hd;rw[hd,v4,map_neg,smul_neg,sub_neg_eq_add,u0];dsimp only[pg,pe,pc,pb,f0];simp only[map_add,map_sub,map_smul,smul_add,smul_sub,z1];rw[show t+-b=t-b from (sub_eq_add_neg t b).symm];abel
  have xm:=vr a b p6 f0 ho pl u6;have xl:=uf a b p6 M p4 hs (r FA) hu p1 (λ g=>(p2 g).1) hh py ul;have xk:=uf a b p6 h7 p5 hr (r FB) pa hv (λ g=>(p0 g).1) hg px uk;have xj:=uf a b p6 h8 pk p7 (r G) pj pn (λ g=>(po g).1) p8 u9 uj;have xr:=u4 a b p6 M hs (r FA) hu p1 (λ g=>(p2 g).1) hh;have xq:=u4 a b p6 h7 hr (r FB) pa hv (λ g=>(p0 g).1) hg;have xp:=u4 a b p6 h8 p7 (r G) pj pn (λ g=>(po g).1) p8;have up:‖f0‖^2<=4*(‖KH.zy k j (wZ s b)‖^2+‖IA‖^2+‖IB‖^2+‖IG‖^2):=(by have vc:‖f0‖<=‖KH.zy k j (wZ s b)‖+‖IA‖+‖IB‖+‖IG‖:=(by dsimp only[f0];have t1:=nA (q0 (-b) (KH.zy k j (wZ s b))+cI • IA+cI • IB) (cI • IG);have t2:=nA (q0 (-b) (KH.zy k j (wZ s b))+cI • IA) (cI • IB);have t3:=nA (q0 (-b) (KH.zy k j (wZ s b))) (cI • IA);simp only[nU,Complex.norm_I,e,(q0 (-b)).norm_map] at t1 t2 t3;linarith);have hp:=pLP (P _) vc 2;nlinarith[Q (‖KH.zy k j (wZ s b)‖ - ‖IA‖),Q (‖KH.zy k j (wZ s b)‖ - ‖IB‖),Q (‖KH.zy k j (wZ s b)‖ - ‖IG‖),Q (‖IA‖ - ‖IB‖),Q (‖IA‖ - ‖IG‖),Q (‖IB‖ - ‖IG‖)]);have v0:∀t ∈ Icc a b,eR ((∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O))<=eR 16*((∫⁻ y:J,eR (‖ho t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p4 t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p5 t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖pk t y‖^6))^(1/3:O)):=λ t ht=>(by have xi:(λ y=>fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j))=ᵐ[vl] λ y=>ho t y-cI*p4 t y-cI*p5 t y-cI*pk t y:=(by have hP:=KH.qA k (KH.zy k j (wZ s t));rw[KH.qW] at hP;refine (x6 t ht).symm.trans (hP.trans (B λ y=>?_));dsimp only[ho,p4,p5,pk];rw[vv t ht,inner_sub_right,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,inner_smul_right]);have vw:Integrable (λ y:J=>‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6) vl:=(by obtain ⟨fs,pw⟩:=s.schwartz t (h0 ht);have hc:(λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x)=(aA k fs:J->V):=(by ext x;rw[← ax (aA k fs) x,pw];exact congr_arg (λ f:J->V=>𝓕⁻ f x) (funext λ ξ=>by rw[aA,aU,ψScaledS_apply]));rw[hc];simpa[aw] using OMA.Energy3D.schwartz_integrable_pow (av j (aA k fs)) 6 U);rw[← eRp (Y λ _=>by positivity) U,eFi vw (B λ _=>by positivity)];exact aR ((((KH.qN k).inner cC).norm.pow 6).mB.ennreal_ofReal.aemeasurable) ((((KH.qN k).inner cC).norm.pow 6).mB.ennreal_ofReal.aemeasurable) ((((KH.qN k).inner cC).norm.pow 6).mB.ennreal_ofReal.aemeasurable) ((((KH.qN k).inner cC).norm.pow 6).mB.ennreal_ofReal.aemeasurable) xi);have un:∀(w:O->J->V),Msb (uncurry w)->Msb (λ t:O=>(∫⁻ y:J,eR (‖w t y‖^6))^(1/3:O)):=λ w hw=>(Measurable.lintegral_prod_right' (f:=λ p:O × J=>eR (‖w p.1 p.2‖^6)) (eOR.mB.comp ((cNm hw).pow_const 6))).pow_const _;have uh:∫ g in Icc a b,(∫ x:J,‖M g x‖^(6/5:O))^(5/3:O)<=((2:O)^k)^3*(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2):=(by rw[← iCM];refine sIM hh.iO (hFA_int.cM _) mIcc λ g q=>?_;have h:=(p2 g).2;rwa[iM q] at h);have ug:∫ g in Icc a b,(∫ x:J,‖h7 g x‖^(6/5:O))^(5/3:O)<=((2:O)^k)^2*(∫ z:J,‖(KH.wH j:J->V) z‖)^2*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O)):=(by rw[← iCM];refine sIM hg.iO (hFB_int.cM _) mIcc λ g q=>?_;have h:=(p0 g).2;rwa[iM q] at h);have uq:∫ g in Icc a b,(∫ x:J,‖h8 g x‖^(6/5:O))^(5/3:O)=∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O):=sICF mIcc λ g q=>by rw[ph g q]
  have ud:∫⁻ t in Icc a b,eR ((∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O))<=eR (16*(4*pr*‖KH.zy k j (wZ s b)‖^2+v*((2:O)^k)^3*(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2)+v*((2:O)^k)^2*(∫ z:J,‖(KH.wH j:J->V) z‖)^2*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O))+v*∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O))):=by
   have h1:∫⁻ t in Icc a b,eR ((∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O))<=∫⁻ t in Icc a b,eR 16*((∫⁻ y:J,eR (‖ho t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p4 t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p5 t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖pk t y‖^6))^(1/3:O)):=lintegral_mono_ae (aRoM (μ:=vl) mIcc v0);have uu:Msb (λ t:O=>(∫⁻ y:J,eR (‖ho t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p4 t y‖^6))^(1/3:O)):=(un ho pl).add (un p4 py);have v1:Msb (λ t:O=>(∫⁻ y:J,eR (‖ho t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p4 t y‖^6))^(1/3:O)+(∫⁻ y:J,eR (‖p5 t y‖^6))^(1/3:O)):=uu.add (un p5 px);rw[lCM _ _ eNt,lintegral_add_left v1,lintegral_add_left uu,lintegral_add_left (un ho pl)] at h1;refine h1.trans ((am (aLL (aLL (aLL xm xl) xk) xj) _).trans ?_);have uc:0<=∫ g in Icc a b,(∫ x:J,‖M g x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>by positivity
   have us:0<=∫ g in Icc a b,(∫ x:J,‖h7 g x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>by positivity
   have vh:0<=∫ g in Icc a b,(∫ x:J,‖h8 g x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>by positivity
   rw[← eRa X (mN u7.le uc),← eRa (aNN X (mN u7.le uc)) (mN u7.le us),← eRa (aNN (aNN X (mN u7.le uc)) (mN u7.le us)) (mN u7.le vh),← eRm U];refine eRl (Z ?_ U);have ur:=Z up xs.le;have vu:=Z xr (by positivity:0<=4*pr);have vs:=Z xq (by positivity:0<=4*pr);have uw:=Z xp (by positivity:0<=4*pr);have vp:=Z uh pp.le;have vo:=Z ug pp.le;rw[uq] at uw ⊢;dsimp only[v,IA,IB,IG] at ur vu vs uw vp vo ⊢;linarith
  have ve:IgO (λ t=>(∫ y:J,‖fderiv O (λ x=>𝓕⁻ (λ ξ=>((φBump (((2:O)^k)⁻¹ • ξ)-φBump (((2:O)^(k-1))⁻¹ • ξ):O):V)*𝓕 (s.u t) ξ) x) y (e3 j)‖^6)^(1/3:O)) (Icc a b) vl:=x3;rw[← eFi ve (B λ _=>rNN (Y λ _=>by positivity) _)] at ud;exact (eRli (by
   have h1:0<=∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2:=sIN mIcc λ _ _=>Q _;have h2:0<=∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>by positivity
   have h3:0<=∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>by positivity
   have h4:0<=(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O):=rNN (Y λ z:J=>by positivity) (5/3:O);positivity)).mp ud
 have pm:∀(d:ℕ),1<=d->∑ k ∈ S,((2:O)^k)^d<=2*((2:O)^n)^d:=λ d hd=>by
  have ux:∀k ∈ S,((2:O)^k)^d=((2:O)^n)^d*(((2:O)^d)⁻¹)^(n-k).toNat:=λ k hk=>by
   have xy:=hSn k hk;have hc:k=n - ((n-k).toNat:ℤ):=by omega
   conv_lhs=>rw[hc]
   rw[zpow_sub₀ (by norm_num:(2:O)≠0),div_pow,div_eq_mul_inv,zpow_natCast,inv_pow,← pow_mul,← pow_mul,mK d]
  rw[fSC rfl ux,← fMS];have vj:Set.InjOn (λ k:ℤ=>(n-k).toNat) (S:Set ℤ):=λ a ha b hb hab=>(by have:=hSn a ha;have:=hSn b hb;dsimp only at hab;omega);rw[← Finset.sum_image (f:=λ m:ℕ=>(((2:O)^d)⁻¹)^m) vj];set T:=S.image (λ k:ℤ=>(n-k).toNat);have uz:((2:O)^d)⁻¹<=1/2:=by
   have xt:(2:O)<=(2:O)^d:=by
    calc
     (2:O)=2^1:=(pow_one 2).symm
     _<=2^d:=pow_le_pow_right₀ U hd
   exact inv_le_of_inv_le₀ U (by norm_num;exact xt)
  have xb:∑ m ∈ T,(((2:O)^d)⁻¹)^m<=2:=by
   have h1:∑ m ∈ T,(((2:O)^d)⁻¹)^m<=∑ m ∈ Finset.range (T.sup id+1),(1/2:O)^m:=(by refine (fSL λ m _=>pLP X uz m).trans (Finset.sum_le_sum_of_subset_of_nonneg (λ m hm=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm))) λ _ _ _=>by positivity))
   refine h1.trans ?_;rw[geom_sum_eq (by norm_num:(1/2:O)≠1)];have xz:(1/2:O)^(T.sup id+1) ≥ 0:=by positivity
   have xw:((1/2:O)^(T.sup id+1)-1)/(1/2-1)=2-2*(1/2:O)^(T.sup id+1):=A;linarith
  exact (Z xb (show 0<=((2:O)^n)^d by positivity)).trans_eq A
 have um:∑ k ∈ S,∑ j:W,v*∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O)<=v*ui^2*∑ j:W,∫ g in Icc a b,(∫ x:J,‖fderiv O (G g) x (e3 j)‖^(6/5:O))^(5/3:O):=by
  rw[Finset.sum_comm,fMS];refine fSL λ j _=>?_;rw[← fMS,mAs];refine Z ?_ pp.le;have vf:∀k ∈ S,IgO (λ g=>(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O)) (Icc a b) vl:=λ k _=>by
   let h8:O->J->V:=λ g x=>∫ y:J,KH.wW k j (x-y)*(Icc a b).indicator (λ h9=>G h9 y) g;have v2:Msb (uncurry λ g y=>(Icc a b).indicator (λ h9=>G h9 y) g):=(by have hc:(uncurry λ g y=>(Icc a b).indicator (λ h9=>G h9 y) g)=(Icc a b ×ˢ (univ:Set J)).indicator (λ p=>G p.1 p.2):=(by ext ⟨g,y⟩;by_cases q:g ∈ Icc a b <;> simp[q]);rw[hc];exact (az (mIcc.prod MeasurableSet.univ) uv).mB);have xo:Msb (uncurry h8):=(((KH.wi k j).comp (cFst.snd.sub cSnd)).sM.mul (v2.sM.comp_measurable (mFst.fst.prodMk mSnd))).integral_prod_right'.mB;have uy:SMs (λ g=>(∫ x:J,‖h8 g x‖^(6/5:O))^(5/3:O)):=(((((cNm xo).pow_const (6/5:O)).sM).integral_prod_right').mB.pow_const _).sM;have vy:∀g ∈ Icc a b,h8 g=LP.q8 k (λ y=>fderiv O (G g) y (e3 j)):=λ g q=>(by obtain ⟨Gs,p3⟩:=p9 g q;ext x;dsimp only[h8];simp_rw[iM q,p3];rw[KH.ww k j Gs x,← p3];rfl);refine ((hG_int j).cM ((∫ z:J,‖LP.qV k z‖)^2)).mono' (uy.aM.restrict.congr (by filter_upwards [aRM mIcc] with g q;rw[vy g q])) ?_;filter_upwards [aRM mIcc] with g q;rw[rN (rNN (Y λ _=>by positivity) _)];obtain ⟨Gs,p3⟩:=p9 g q;let pq:SW J V:=av j Gs;have hf:(pq:J->V)=λ y=>fderiv O (G g) y (e3 j):=funext λ y=>by rw[p3];exact aw j Gs y
   have hY:=KH.zO (p:=6/5) U (LP.zh k) (LP.qC k) pq.cn (KH.wg pq);have pd:=rLP (Y λ _=>by positivity) hY.2 (by norm_num:(0:O)<=5/3);rw[rM X (Y λ _=>by positivity),← rRM (Y λ _=>P _),
    show (6/5:O)*(5/3)=((2:ℕ):O) by norm_num,rRN] at pd
   simpa only[LP.q8,hf] using pd
  rw[← intFS S vf,← iCM];refine sIM (iFS S vf) ((hG_int j).cM _) mIcc λ g q=>?_;obtain ⟨Gs,p3⟩:=p9 g q;let pq:SW J V:=av j Gs;have hf:(pq:J->V)=λ y=>fderiv O (G g) y (e3 j):=funext λ y=>by rw[p3];exact aw j Gs y
  have vi:=pLP (rNN (fSN λ _ _=>rNN (Y λ _=>by positivity) _) _) (xn S pq) 2;rw[← rRN (_^(1/2:O)) 2,← rRM (fSN λ _ _=>rNN (Y λ _=>by positivity) _),
   show (1/2:O)*((2:ℕ):O)=1 by norm_num,rP1,mPw,
   ← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),
   show (5/6:O)*((2:ℕ):O)=5/3 by norm_num,hf] at vi
  exact vi
 have ps:=fSL λ k (_:k ∈ S)=>fSL λ j (_:j ∈ Finset.univ)=>uo k j;have x2:∑ k ∈ S,∑ j:W,16*(4*pr*‖KH.zy k j (wZ s b)‖^2+v*((2:O)^k)^3*(∫ z:J,‖(KH.wH j:J->V) z‖^(6/5:O))^(5/3:O)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2)+v*((2:O)^k)^2*(∫ z:J,‖(KH.wH j:J->V) z‖)^2*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O))+v*∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O))=16*((4*pr*∑ k ∈ S,∑ j:W,‖KH.zy k j (wZ s b)‖^2)+(v*pA*(∑ k ∈ S,((2:O)^k)^3)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2))+(v*pB*(∑ k ∈ S,((2:O)^k)^2)*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O)))+(∑ k ∈ S,∑ j:W,v*∫ g in Icc a b,(∫ x:J,‖LP.q8 k (λ y=>fderiv O (G g) y (e3 j)) x‖^(6/5:O))^(5/3:O))):=(by simp only[fSA,← fMS,← fSm,pA,pB];congr 1;ring_nf);rw[x2] at ps;refine ps.trans ?_;have h1:v*pA*(∑ k ∈ S,((2:O)^k)^3)*(∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2)<=(2*v*pA)*(((2:O)^n)^3*∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2):=(F (Z (pm 3 U) (mN pp.le x5)) (sIN mIcc λ _ _=>Q _)).trans_eq A;have h2:v*pB*(∑ k ∈ S,((2:O)^k)^2)*(∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O))<=(2*v*pB)*(((2:O)^n)^2*∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O)):=(F (Z (pm 2 U) (mN pp.le x4)) (sIN mIcc λ _ _=>by positivity)).trans_eq A;have va:0<=∑ k ∈ S,∑ j:W,‖KH.zy k j (wZ s b)‖^2:=fSN λ _ _=>fSN λ _ _=>Q _;have v8:0<=((2:O)^n)^3*∫ g in Icc a b,(∫ x:J,‖FA g x‖)^2:=mN X (sIN mIcc λ _ _=>Q _);have v7:0<=((2:O)^n)^2*∫ g in Icc a b,(∫ x:J,‖FB g x‖^(6/5:O))^(5/3:O):=mN X (sIN mIcc λ _ _=>by positivity);have v6:0<=∑ j:W,∫ g in Icc a b,(∫ x:J,‖fderiv O (G g) x (e3 j)‖^(6/5:O))^(5/3:O):=fSN λ _ _=>sIN mIcc λ _ _=>by positivity
 have xg:16*(4*pr)<=C_B:=Z (lML _ _) U;have xf:16*(2*v*pA)<=C_B:=(by have:2*v*pA<=2*v*(pA+1):=(by nlinarith);exact Z (this.trans ((lML _ _).trans (lMR _ _))) U);have xe:16*(2*v*pB)<=C_B:=(by have:2*v*pB<=2*v*(pB+1):=(by nlinarith);exact Z (this.trans (((lML _ _).trans (lMR _ _)).trans (lMR _ _))) U);have xd:16*(v*ui^2)<=C_B:=Z (((lMR _ _).trans (lMR _ _)).trans (lMR _ _)) U;have xa:=F xg va;have x9:=F xf v8;have x8:=F xe v7;have x7:=F xd v6;linarith only[xa,x9,x8,x7,h1,h2,um]
set_option maxHeartbeats 1200000 in
open Classical in
theorem h4_strichartz_main:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4:=by
 obtain ⟨pj,pc,hs⟩:=aG;obtain ⟨h3,pn,hh⟩:=a7;obtain ⟨N,hg,h8⟩:=aF;set v:O:=pj^(1/2:O)*(max (3*(2*C_Kφ_65)^2) (max (3*(2*C_Kφ)^2) (3*h3)))^(1/2:O);set r:O:=N*max (8*π^2) 1;set C:O:=max v r+1;have hx:0<=v:=by have:=C_Kφ_65_nonneg;have:=C_Kφ_nonneg;positivity
 have hw:0<=r:=X;have h6:0 < C:=(by dsimp only[C];linarith[lML v r]);refine ⟨C,h6,λ {l a b} ha hab hb s FA FB hFA_s hFB_s hFA_c hFB_c hFA_i hFB_i hFB_dom hG_i n hn=>?_⟩;set I:Set O:=Icc a b;have w:I ⊆ Icc (-l) l:=sIs ha hb;set c:O:=(2:O)^n;have d:0 < c:=X;have hc:c < 1:=(by have:=zP0 (a:=(2:O)) U hn;norm_num at this;linarith);let G:O->J->V:=λ t x=>((‖s.u t x‖^4:O):V)*s.u t x-FA t x-FB t x;let T:O->SW J V:=λ t=>if ht:t ∈ Icc (-l) l then (s.schwartz t ht).choose else 0;have hf:∀t ∈ I,s.u t=(T t:J->V):=λ t ht=>(by dsimp only[T];rw[dif_pos (w ht)];exact (s.schwartz t (w ht)).choose_spec);constructor
 ·intro hj g
  have p0:=a9 ha hab.le hb d oP s T hf;set M:O:=max (3*(2*C_Kφ_65)^2) (max (3*(2*C_Kφ)^2) (3*h3));have h5:0<=M:=(by have:=C_Kφ_65_nonneg;positivity);have q:∀t ∈ I,(∫ x:J,‖(a6 c 1 d oP (as (T t)):J->V) x‖^(6/5:O))^(5/3:O)<=M*((∫ x:J,‖FA t x‖)^2+(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O)+c⁻¹^2*∑ j:W,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O)):=λ t ht=>by
   obtain ⟨m,he⟩:=hFA_s t ht;obtain ⟨k,hd⟩:=hFB_s t ht;set Gs:SW J V:=as (T t)-m-k;have pa:G t=(Gs:J->V):=funext λ x=>(by dsimp only[G,Gs];change _=(as (T t):J->V) x - (m:J->V) x - (k:J->V) x;rw[au,← hf t ht,← he,← hd]);have hz:a6 c 1 d oP (as (T t))=a6 c 1 d oP m+a6 c 1 d oP k+a6 c 1 d oP Gs:=(by rw[← a8,← a8];congr 1;dsimp only[Gs];abel);rw[hz];have hk:=(a4 (a6 c 1 d oP m+a6 c 1 d oP k) (a6 c 1 d oP Gs)).trans (aLL (a4 (a6 c 1 d oP m) (a6 c 1 d oP k)) L);have hy:=pLP (rNN (Y λ _=>by positivity) _) hk 2;rw[← rRN _ 2,← rRM (Y λ _=>by positivity),
    show (5/6:O)*((2:ℕ):O)=5/3 by norm_num] at hy
   have pe:∀x y z:O,(x+y+z)^2<=3*x^2+3*y^2+3*z^2:=λ x y z=>(by nlinarith[Q (x-y),Q (x-z),Q (y-z)]);have hv:=pLP (rNN (Y λ _=>by positivity) _) (aH d oP hc m) 2;rw[mPw,mPw,Real.one_rpow,one_pow,mul_one,← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),show (5/6:O)*((2:ℕ):O)=5/3 by norm_num,← he] at hv
   have hu:=pLP (rNN (Y λ _=>by positivity) _) (aI d oP k) 2;rw[mPw,← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),← rRN (_^(5/6:O)) 2,← rRM (Y λ _=>by positivity),
    show (5/6:O)*((2:ℕ):O)=5/3 by norm_num,← hd] at hu
   have hr:=hh n hn Gs;rw[← pa] at hr;have pm:((∫ x:J,‖(a6 c 1 d oP m:J->V) x‖^(6/5:O))^(5/6:O))^2=(∫ x:J,‖(a6 c 1 d oP m:J->V) x‖^(6/5:O))^(5/3:O):=(by rw[← rRN _ 2,← rRM (Y λ _=>by positivity),show (5/6:O)*((2:ℕ):O)=5/3 by norm_num])
   have pl:((∫ x:J,‖(a6 c 1 d oP k:J->V) x‖^(6/5:O))^(5/6:O))^2=(∫ x:J,‖(a6 c 1 d oP k:J->V) x‖^(6/5:O))^(5/3:O):=(by rw[← rRN _ 2,← rRM (Y λ _=>by positivity),show (5/6:O)*((2:ℕ):O)=5/3 by norm_num])
   have pk:((∫ x:J,‖(a6 c 1 d oP Gs:J->V) x‖^(6/5:O))^(5/6:O))^2=(∫ x:J,‖(a6 c 1 d oP Gs:J->V) x‖^(6/5:O))^(5/3:O):=(by rw[← rRN _ 2,← rRM (Y λ _=>by positivity),show (5/6:O)*((2:ℕ):O)=5/3 by norm_num])
   have p3:3*(2*C_Kφ_65)^2<=M:=lML _ _;have p2:3*(2*C_Kφ)^2<=M:=(lML _ _).trans (lMR _ _);have p1:3*h3<=M:=(lMR _ _).trans (lMR _ _);have p9:=F p3 (Q (∫ x:J,‖FA t x‖));have p8:=F p2 (rNN (Y λ x:J=>by positivity:0<=∫ x:J,‖FB t x‖^(6/5:O)) (5/3:O))
   have p7:=F p1 (mN (Q c⁻¹) (fSN (s:=Finset.univ) λ (j:W) _=>rNN (Y (μ:=vl) λ x:J=>by positivity:0<=∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O)) (5/3:O)))
   have pr:=pe ((∫ x:J,‖(a6 c 1 d oP m:J->V) x‖^(6/5:O))^(5/6:O)) ((∫ x:J,‖(a6 c 1 d oP k:J->V) x‖^(6/5:O))^(5/6:O)) ((∫ x:J,‖(a6 c 1 d oP Gs:J->V) x‖^(6/5:O))^(5/6:O));linarith
  have h:IgO (λ t=>M*((∫ x:J,‖FA t x‖)^2+(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O)+c⁻¹^2*∑ j:W,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O))) I vl:=((hFA_i.add hFB_i).add ((iFS Finset.univ λ j _=>hG_i j).cM _)).cM _;have f:IgO (λ t=>(∫ x:J,‖(a6 c 1 d oP (as (T t)):J->V) x‖^(6/5:O))^(5/3:O)) I vl:=h.mono' p0.2 (aRoM mIcc λ t ht=>by
    rw[rN (rNN (Y λ _=>by positivity) _)];exact q t ht)
  have h9:=hs (ha.trans g.1) g.2 hb d hc s T (λ t ht=>hf t ⟨g.1.trans ht.1,ht.2⟩) (f.mono_set (sIs g.1 L));have h1:∫ t in Icc hj b,(∫ x:J,‖(a6 c 1 d oP (as (T t)):J->V) x‖^(6/5:O))^(5/3:O)<=∫ t in I,(∫ x:J,‖(a6 c 1 d oP (as (T t)):J->V) x‖^(6/5:O))^(5/3:O):=sMS f (B λ _=>rNN (Y λ _=>by positivity) _) (sIs g.1 L).eventuallyLE;have h2:∫ t in I,(∫ x:J,‖(a6 c 1 d oP (as (T t)):J->V) x‖^(6/5:O))^(5/3:O)<=M*((∫ t in I,(∫ x:J,‖FA t x‖)^2)+(∫ t in I,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O))+c⁻¹^2*∑ j:W,∫ t in I,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O)):=(by have hm:=sIM f h mIcc q;have pd:IgO (λ t=>(∫ x:J,‖FA t x‖)^2+(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O)) I vl:=hFA_i.add hFB_i;have pb:IgO (λ t=>c⁻¹^2*∑ j:W,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O)) I vl:=(iFS Finset.univ λ j _=>hG_i j).cM _;rw[iCM,iAd pd pb,iAd hFA_i hFB_i,iCM,intFS Finset.univ λ j _=>hG_i j] at hm;exact hm);have hl:=rLP (sIN mIcc λ _ _=>rNN (Y λ _=>by positivity) _) (h1.trans h2) (by norm_num:(0:O)<=1/2);have p:0<=(∫ t in I,(∫ x:J,‖FA t x‖)^2)+(∫ t in I,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O))+c⁻¹^2*∑ j:W,∫ t in I,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O):=(by have p9:0<=∫ t in I,(∫ x:J,‖FA t x‖)^2:=sIN mIcc λ _ _=>Q _;have p8:0<=∫ t in I,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O):=sIN mIcc λ _ _=>rNN (Y λ _=>by positivity) _;have p7:0<=∑ j:W,∫ t in I,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O):=fSN λ _ _=>sIN mIcc λ _ _=>rNN (Y λ _=>by positivity) _;positivity);rw[rM h5 p] at hl;have ho:=Z hl (rNN pc.le (1/2:O));have h7:v<=C:=(by dsimp only[C];linarith[lML v r]);have h0:=F h7 (rNN p (1/2:O));have h4:∀ξ:J,af c 1 ξ=φBump ξ-φBump ((c/2)⁻¹ • ξ):=λ ξ=>by dsimp only[af];rw[inv_one,one_smul]
  simp_rw[h4] at h9;dsimp only[v] at h0;exact h9.trans (aLL L ((ho.trans_eq A).trans h0))
 ·intro S hq
  have hp:=h8 ha hab hb s FA FB hFA_s hFB_s hFA_c hFB_c hFA_i hFB_i hFB_dom hG_i n S hq;have p6:=aN s (w (right_mem_Icc.mpr hab.le)) n S hq;have p5:N*(8*π^2)<=C:=(by have:N*(8*π^2)<=r:=Z (lML _ _) hg.le;dsimp only[C];linarith[lMR v r]);have p4:N<=C:=(by have:N*1<=r:=Z (lMR _ _) hg.le;dsimp only[C];linarith[lMR v r]);have hi:0<=∫ ξ in {ξ:J | ‖ξ‖<=2*c},‖ξ‖^2*‖𝓕 (s.u b) ξ‖^2:=sIN (mLe cN.mB mC) λ _ _=>by positivity
  have ph:0<=c^3*∫ t in I,(∫ x:J,‖FA t x‖)^2:=mN X (sIN mIcc λ _ _=>Q _);have pg:0<=c^2*∫ t in I,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O):=mN X (sIN mIcc λ _ _=>rNN (Y λ _=>by positivity) _);have pf:0<=∑ j:W,∫ t in I,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O):=fSN λ _ _=>sIN mIcc λ _ _=>rNN (Y λ _=>by positivity) _;have pp:=F p5 hi;have po:=F p4 (show 0<=c^3*(∫ t in I,(∫ x:J,‖FA t x‖)^2)+c^2*(∫ t in I,(∫ x:J,‖FB t x‖^(6/5:O))^(5/3:O))+∑ j:W,∫ t in I,(∫ x:J,‖fderiv O (G t) x (e3 j)‖^(6/5:O))^(5/3:O) by linarith)
  have pq:=Z p6 hg.le;refine hp.trans ?_;change N*_<=C*_;linarith
end CH
theorem OMA.solution:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4:=
 CH.h4_strichartz_main
