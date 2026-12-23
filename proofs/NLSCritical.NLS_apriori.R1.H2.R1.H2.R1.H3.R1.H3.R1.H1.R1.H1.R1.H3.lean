import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H3`
(Killip-Visan 2012, Lemmas 1.4 & 1.6, eq. (4.7): characteristic interval bounds).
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
abbrev fC:=Real.fourierChar
abbrev sR:=starRingEnd ℂ
abbrev cI:=Complex.I
abbrev HCS {α β:Type*} [TopologicalSpace α] [Zero β] (f:α→β):=HasCompactSupport f
abbrev MS:=MeasurableSpace
abbrev NG:=NormedAddCommGroup
abbrev TS:=TopologicalSpace
abbrev NS:=NormedSpace
abbrev O:=ℝ
abbrev Cc:=ℂ
abbrev ER:=ℝ≥0∞
abbrev fIcc {α:Type*} [Preorder α] [LocallyFiniteOrder α] (a b:α):=Finset.Icc a b
lemma cNR (x:O):‖(x:Cc)‖=‖x‖:=Complex.norm_real x
lemma cOR:Continuous ((↑):O->Cc):=Complex.continuous_ofReal
lemma eOR:Continuous eR:=ENNReal.continuous_ofReal
lemma cCE:Continuous Complex.exp:=Complex.continuous_exp
lemma cCC:Continuous (starRingEnd Cc):=Complex.continuous_conj
lemma cfC:Continuous Real.fourierChar:=Real.continuous_fourierChar
lemma cNZ {x:O}:(x:Cc)≠0↔x≠0:=Complex.ofReal_ne_zero
lemma nCj (z:Cc):‖starRingEnd Cc z‖=‖z‖:=Complex.norm_conj z
lemma fCa (t:O):(Real.fourierChar t:Cc)=Complex.exp (↑(2*π*t)*Complex.I):=Real.fourierChar_apply t
lemma rN {r:O} (h:0≤r):‖r‖=r:=Real.norm_of_nonneg h
lemma eRm {p q:O} (hp:0≤p:=by positivity):eR (p*q)=eR p*eR q:=ENNReal.ofReal_mul hp
lemma eRa {p q:O} (hp:0≤p:=by positivity) (hq:0≤q:=by positivity):eR (p+q)=eR p+eR q:=ENNReal.ofReal_add hp hq
lemma eRp {p x:O} (hp:0≤p:=by positivity) (hx:0≤x:=by norm_num):eR p^x=eR (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
lemma eRl {p q:O} (h:p≤q):eR p≤eR q:=ENNReal.ofReal_le_ofReal h
lemma eRt {a:ER} (h:a≠⊤):eR a.toReal=a:=ENNReal.ofReal_toReal h
lemma toR {p:O} (hp:0≤p):(eR p).toReal=p:=ENNReal.toReal_ofReal hp
lemma eRz:eR 0=0:=ENNReal.ofReal_zero
lemma eRpw {p:O} (hp:0≤p) (n:ℕ):eR (p^n)=eR p^n:=ENNReal.ofReal_pow hp n
lemma eRpos {p:O}:0<eR p↔0<p:=ENNReal.ofReal_pos
lemma eNt {p:O}:eR p≠⊤:=ENNReal.ofReal_ne_top
lemma eRN {E:Type*} [SeminormedAddCommGroup E] (x:E):eR ‖x‖=‖x‖ₑ:=ofReal_norm x
lemma rNN {x:O} (hx:0≤x) (y:O):0≤x^y:=Real.rpow_nonneg hx y
lemma rLP {x y z:O} (hx:0≤x) (hxy:x≤y) (hz:0≤z):x^z≤y^z:=Real.rpow_le_rpow hx hxy hz
lemma rP2 (x:O):x^(2:O)=x^2:=Real.rpow_two x
lemma mIcc {a b:O}:MeasurableSet (Icc a b):=measurableSet_Icc
lemma mIoo {a b:O}:MeasurableSet (Ioo a b):=measurableSet_Ioo
lemma mIoc {a b:O}:MeasurableSet (Ioc a b):=measurableSet_Ioc
lemma mCB {α:Type*} [PseudoMetricSpace α] [MS α] [BorelSpace α] {x:α} {ε:O}:MeasurableSet (closedBall x ε):=measurableSet_closedBall
lemma mLe {α β:Type*} [MS α] [LinearOrder β] [TS β] [OrderClosedTopology β] [MS β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α->β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a≤g a}:=measurableSet_le hf hg
lemma mLt {α β:Type*} [MS α] [LinearOrder β] [TS β] [OrderClosedTopology β] [MS β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α->β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a<g a}:=measurableSet_lt hf hg
lemma sEM {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
lemma cSmd (z:Circle) (w:Cc):z•w=(z:Cc)*w:=by rw[Circle.smul_def,smul_eq_mul]
lemma mFst {α β:Type*} [MS α] [MS β]:Measurable (@Prod.fst α β):=measurable_fst
lemma mSnd {α β:Type*} [MS α] [MS β]:Measurable (@Prod.snd α β):=measurable_snd
lemma mId {α:Type*} [MS α]:Measurable (@id α):=measurable_id
lemma cFst {α β:Type*} [TS α] [TS β]:Continuous (@Prod.fst α β):=continuous_fst
lemma cSnd {α β:Type*} [TS α] [TS β]:Continuous (@Prod.snd α β):=continuous_snd
lemma cId {α:Type*} [TS α]:Continuous (@id α):=continuous_id
lemma cN {E:Type*} [SeminormedAddCommGroup E]:Continuous (λ x:E=>‖x‖):=continuous_norm
lemma iM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∈s) (f:α->β):s.indicator f a=f a:=Set.indicator_of_mem h f
lemma iNM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a∉s) (f:α->β):s.indicator f a=0:=Set.indicator_of_notMem h f
lemma oF {α:Type*} {p:α->Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma nN {E:Type*} [SeminormedAddCommGroup E] (x:E):0≤‖x‖:=norm_nonneg x
lemma nM {α:Type*} [SeminormedRing α] [NormMulClass α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma nA {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a+b‖≤‖a‖+‖b‖:=norm_add_le a b
lemma nS {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a-b‖≤‖a‖+‖b‖:=norm_sub_le a b
lemma sN (x:O):0≤x^2:=sq_nonneg x
lemma mR {a b c:O} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
lemma mL {a b c:O} (h:b≤c) (ha:0≤a):a*b≤a*c:=mul_le_mul_of_nonneg_left h ha
lemma pLP {a b:O} (ha:0≤a) (h:a≤b) (n:ℕ):a^n≤b^n:=pow_le_pow_left₀ ha h n
lemma dZR {E:Type*} [SeminormedAddCommGroup E] (a:E):dist a 0=‖a‖:=dist_zero_right a
lemma iN {α:Type*} [MS α] {μ:Measure α} {f:α->O} (h:∀ x,0≤f x):0≤∫ x,f x ∂μ:=integral_nonneg h
lemma iCA {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] {f g:α->E} (h:f=ᵐ[μ] g):∫ x,f x ∂μ=∫ x,g x ∂μ:=integral_congr_ae h
lemma iInd {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] {s:Set α} (hs:MeasurableSet s) {f:α->E}:∫ a,s.indicator f a ∂μ=∫ a in s,f a ∂μ:=integral_indicator hs
lemma iiIff {α E:Type*} [MS α] {μ:Measure α} [NG E] {s:Set α} {f:α->E} (hs:MeasurableSet s):Integrable (s.indicator f) μ↔IntegrableOn f s μ:=integrable_indicator_iff hs
lemma iMN {α:Type*} [MS α] {μ:Measure α} {f g:α->O} (hf:0≤ᵐ[μ] f) (hg:Integrable g μ) (h:f≤ᵐ[μ] g):∫ x,f x ∂μ≤∫ x,g x ∂μ:=integral_mono_of_nonneg hf hg h
lemma eFi {α:Type*} [MS α] {μ:Measure α} {f:α->O} (h1:Integrable f μ) (h2:0≤ᵐ[μ] f):eR (∫ x,f x ∂μ)=∫⁻ x,eR (f x) ∂μ:=ofReal_integral_eq_lintegral_ofReal h1 h2
lemma nIL {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] (f:α->E):‖∫ x,f x ∂μ‖≤∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm f
lemma lC {α:Type*} [MS α] {μ:Measure α} {f g:α->ER} (h:∀ x,f x=g x):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr h
lemma lM {α:Type*} [MS α] {μ:Measure α} {f g:α->ER} (h:∀ x,f x≤g x):∫⁻ x,f x ∂μ≤∫⁻ x,g x ∂μ:=lintegral_mono h
lemma lCA {α:Type*} [MS α] {μ:Measure α} {f g:α->ER} (h:f=ᵐ[μ] g):∫⁻ x,f x ∂μ=∫⁻ x,g x ∂μ:=lintegral_congr_ae h
lemma lInd {α:Type*} [MS α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s) (f:α->ER):∫⁻ a,s.indicator f a ∂μ=∫⁻ a in s,f a ∂μ:=lintegral_indicator hs f
lemma lSwp {α β:Type*} [MS α] [MS β] {μ:Measure α} {ν:Measure β} [SFinite μ] [SFinite ν] {f:α->β->ER} (hf:AEMeasurable (uncurry f) (μ.prod ν)):∫⁻ x,∫⁻ y,f x y ∂ν ∂μ=∫⁻ y,∫⁻ x,f x y ∂μ ∂ν:=lintegral_lintegral_swap hf
lemma cC {α β:Type*} [TS α] [TS β] {b:β}:Continuous (λ _:α=>b):=continuous_const
lemma mC {α β:Type*} [MS α] [MS β] {b:β}:Measurable (λ _:α=>b):=measurable_const
lemma iCM {α:Type*} [MS α] {μ:Measure α} {𝕜:Type*} [RCLike 𝕜] (c:𝕜) (f:α->𝕜):∫ x,c*f x ∂μ=c*∫ x,f x ∂μ:=integral_const_mul c f
lemma lCM {α:Type*} [MS α] {μ:Measure α} (c:ER) (f:α->ER) (hc:c≠⊤):∫⁻ x,c*f x ∂μ=c*∫⁻ x,f x ∂μ:=lintegral_const_mul' c f hc
lemma sLM {α:Type*} [MS α] {μ:Measure α} {s:Set α} {f g:α->ER} (hs:MeasurableSet s) (h:∀ x∈s,f x≤g x):∫⁻ x in s,f x ∂μ≤∫⁻ x in s,g x ∂μ:=setLIntegral_mono' hs h
lemma sIN {α:Type*} [MS α] {μ:Measure α} {s:Set α} {f:α->O} (hs:MeasurableSet s) (h:∀ x∈s,0≤f x):0≤∫ x in s,f x ∂μ:=setIntegral_nonneg hs h
lemma sIM {α:Type*} [MS α] {μ:Measure α} {s:Set α} {f g:α->O} (hf:IntegrableOn f s μ) (hg:IntegrableOn g s μ) (hs:MeasurableSet s) (h:∀ x∈s,f x≤g x):∫ x in s,f x ∂μ≤∫ x in s,g x ∂μ:=setIntegral_mono_on hf hg hs h
lemma aRM {α:Type*} [MS α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s):∀ᵐ x ∂μ.restrict s,x∈s:=ae_restrict_mem hs
lemma iOC {α E:Type*} [MS α] {μ:Measure α} [NG E] {s:Set α} {C:E} (hs:μ s≠⊤):IntegrableOn (λ _:α=>C) s μ:=integrableOn_const hs
lemma eLpR {α E:Type*} [MS α] [NG E] {f:α->E} {p:ER} {μ:Measure α} (hp0:p≠0) (hp:p≠⊤):eLpNorm f p μ=(∫⁻ a,‖f a‖ₑ^p.toReal ∂μ)^(1/p.toReal):=eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
lemma mN {a b:O} (ha:0≤a) (hb:0≤b):0≤a*b:=mul_nonneg ha hb
lemma nZ {E:Type*} [SeminormedAddCommGroup E]:‖(0:E)‖=0:=norm_zero
lemma rSqN (x:O):0≤√x:=Real.sqrt_nonneg x
lemma rSqS {x:O} (hx:0≤x):√(x^2)=x:=Real.sqrt_sq hx
lemma rSqL {x y:O} (h:x≤y):√x≤√y:=Real.sqrt_le_sqrt h
lemma rSqM {x:O} (hx:0≤x) (y:O):√(x*y)=√x*√y:=Real.sqrt_mul hx y
lemma rZR {y:O} (hy:y≠0):(0:O)^y=0:=Real.zero_rpow hy
lemma rNA (x:O):‖x‖=|x|:=Real.norm_eq_abs x
lemma lML {α:Type*} [LinearOrder α] (a b:α):a ≤ max a b:=le_max_left a b
lemma lMR {α:Type*} [LinearOrder α] (a b:α):b ≤ max a b:=le_max_right a b
lemma fSC {ι M:Type*} [AddCommMonoid M] {s₁ s₂:Finset ι} {f g:ι->M} (h:s₁=s₂) (hfg:∀ x∈s₂,f x=g x):∑ x∈s₁,f x=∑ x∈s₂,g x:=Finset.sum_congr h hfg
lemma fSL {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f g:ι->N} {s:Finset ι} (h:∀ i∈s,f i≤g i):∑ i∈s,f i≤∑ i∈s,g i:=Finset.sum_le_sum h
lemma fMS {ι R:Type*} [NonUnitalNonAssocSemiring R] (s:Finset ι) (f:ι->R) (a:R):a*∑ i∈s,f i=∑ i∈s,a*f i:=Finset.mul_sum s f a
lemma fSN {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f:ι->N} {s:Finset ι} (h:∀ i∈s,0≤f i):0≤∑ i∈s,f i:=Finset.sum_nonneg h
lemma fSZ {ι M:Type*} [AddCommMonoid M] {f:ι->M} {s:Finset ι} (h:∀ x∈s,f x=0):∑ x∈s,f x=0:=Finset.sum_eq_zero h
lemma fSA {ι M:Type*} [AddCommMonoid M] {f g:ι->M} {s:Finset ι}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=Finset.sum_add_distrib
lemma iFS {α E ι:Type*} [MS α] [NG E] {μ:Measure α} (s:Finset ι) {f:ι->α->E} (hf:∀ i∈s,Integrable (f i) μ):Integrable (λ a=>∑ i∈s,f i a) μ:=integrable_finsetSum s hf
lemma intFS {α E ι:Type*} [MS α] [NG E] [NS O E] {μ:Measure α} (s:Finset ι) {f:ι->α->E} (hf:∀ i∈s,Integrable (f i) μ):∫ a,∑ i∈s,f i a ∂μ=∑ i∈s,∫ a,f i a ∂μ:=integral_finsetSum s hf
lemma sICF {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] {s:Set α} (hs:MeasurableSet s) {f g:α->E} (h:EqOn f g s):∫ x in s,f x ∂μ=∫ x in s,g x ∂μ:=setIntegral_congr_fun hs h
lemma iMo {α:Type*} [MS α] {μ:Measure α} {f g:α->O} (hf:Integrable f μ) (hg:Integrable g μ) (h:f≤g):∫ a,f a ∂μ≤∫ a,g a ∂μ:=integral_mono hf hg h
lemma aRoM {α:Type*} [MS α] {μ:Measure α} {s:Set α} {p:α->Prop} (hs:MeasurableSet s) (h:∀ x∈s,p x):∀ᵐ x ∂μ.restrict s,p x:=ae_restrict_of_forall_mem hs h
lemma nILN {𝕜 E:Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y:E):‖@inner 𝕜 E _ x y‖≤‖x‖*‖y‖:=norm_inner_le_norm x y
lemma cCjR (r:O):starRingEnd Cc (r:Cc)=(r:Cc):=Complex.conj_ofReal r
lemma cO0:((0:O):Cc)=0:=Complex.ofReal_zero
lemma mL1 {a b:O} (ha:0≤a) (hb:b≤1):a*b≤a:=mul_le_of_le_one_right ha hb
lemma mL1L {a b:O} (ha:0≤a) (hb:b≤1):b*a≤a:=mul_le_of_le_one_left ha hb
lemma pNN {a:O} (ha:0≤a) (n:ℕ):0≤a^n:=pow_nonneg ha n
lemma sIC {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] [CompleteSpace E] {s:Set α} (c:E):∫ _ in s,c ∂μ=μ.real s•c:=setIntegral_const c
lemma eRnc (x:ER) (n:ℕ):x^(n:O)=x^n:=ENNReal.rpow_natCast x n
lemma eR1' (x:ER):x^(1:O)=x:=ENNReal.rpow_one x
lemma eRM' (x:ER) (y z:O):x^(y*z)=(x^y)^z:=ENNReal.rpow_mul x y z
lemma rRN (x:O) (n:ℕ):x^(n:O)=x^n:=Real.rpow_natCast x n
lemma rRM {x:O} (hx:0≤x) (y z:O):x^(y*z)=(x^y)^z:=Real.rpow_mul hx y z
lemma lpA {α E:Type*} [MS α] [NG E] {p:ER} {μ:Measure α} (f:Lp E p μ):AEStronglyMeasurable f μ:=Lp.aestronglyMeasurable f
lemma lpM {α E:Type*} [MS α] [NG E] {p:ER} {μ:Measure α} (f:Lp E p μ):MemLp f p μ:=Lp.memLp f
lemma lpN {α E:Type*} [MS α] [NG E] {p:ER} {μ:Measure α} (f:Lp E p μ):‖f‖=(eLpNorm f p μ).toReal:=Lp.norm_def f
lemma dLD {a b c:O} (h:a≤b) (hc:0≤c):a/c≤b/c:=div_le_div_of_nonneg_right h hc
lemma iA1 {a b:ℤ} (h:a<b):a+1≤b:=Int.add_one_le_of_lt h
lemma iTN {n:ℤ} (hn:0≤n):(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn
lemma sFC (f:SchwartzMap (EuclideanSpace O (Fin 3)) Cc):⇑(fourier f)=fourier (⇑f):=SchwartzMap.fourier_coe f
lemma fIv {E V:Type*} [NG E] [NS Cc E] [NG V] [InnerProductSpace O V] [MS V] [BorelSpace V] [FiniteDimensional O V] (f:V->E) (w:V):𝓕⁻ f w=∫ v,Real.fourierChar (⟪v,w⟫)•f v:=Real.fourierInv_eq f w
lemma aOP {a:O} (ha:0<a):|a|=a:=abs_of_pos ha
lemma eCA {α E:Type*} [MS α] [NG E] {f g:α->E} {p:ER} {μ:Measure α} (h:f=ᵐ[μ] g):eLpNorm f p μ=eLpNorm g p μ:=eLpNorm_congr_ae h
lemma pCA {ι:Type*} [Fintype ι] (p:ER) (β:ι->Type*) [∀ i,TopologicalSpace (β i)] (i:ι):Continuous (λ f:PiLp p β=>f i):=PiLp.continuous_apply p β i
lemma pNL {ι:Type*} [Fintype ι] {p:ER} [Fact (1≤p)] {β:ι->Type*} [∀ i,SeminormedAddCommGroup (β i)] (x:PiLp p β) (i:ι):‖x i‖≤‖x‖:=PiLp.norm_apply_le x i
lemma hDI {𝕜:Type*} [NontriviallyNormedField 𝕜] (x:𝕜):HasDerivAt id 1 x:=hasDerivAt_id x
lemma nIF0 {𝕜 E F:Type*} [NontriviallyNormedField 𝕜] [NG E] [NS 𝕜 E] [NG F] [NS 𝕜 F] {f:E->F} {x:E}:‖iteratedFDeriv 𝕜 0 f x‖=‖f x‖:=norm_iteratedFDeriv_zero
lemma iIOL {E:Type*} [NG E] [NS O E] {f:O->E} {μ:Measure O} {a b:O} (h:a≤b):∫ x in a..b,f x ∂μ=∫ x in Ioc a b,f x ∂μ:=intervalIntegral.integral_of_le h
lemma fSLS {ι M:Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {s₁ s₂:Finset ι} {f:ι->M} (h:s₁⊆s₂) (hf:∀ i∈s₂,i∉s₁->0≤f i):∑ i∈s₁,f i≤∑ i∈s₂,f i:=Finset.sum_le_sum_of_subset_of_nonneg h hf
lemma tDOM {α E:Type*} [MS α] {μ:Measure α} [NG E] [NS O E] {F:ℕ->α->E} {f:α->E} (bound:α->O) (hF:∀ n,AEStronglyMeasurable (F n) μ) (hb:Integrable bound μ) (hbd:∀ n,∀ᵐ a ∂μ,‖F n a‖≤bound a) (hlim:∀ᵐ a ∂μ,Tendsto (λ n=>F n a) atTop (𝓝 (f a))):Tendsto (λ n=>∫ a,F n a ∂μ) atTop (𝓝 (∫ a,f a ∂μ)):=tendsto_integral_of_dominated_convergence bound hF hb hbd hlim
lemma eRle {a b:O} (h:0≤b):eR a≤eR b↔a≤b:=ENNReal.ofReal_le_ofReal_iff h
lemma eRLP {x y:ER} {z:O} (h:x≤y) (hz:0≤z:=by norm_num):x^z≤y^z:=ENNReal.rpow_le_rpow h hz
lemma eRMp (x y:ER) {z:O} (hz:0≤z:=by norm_num):(x*y)^z=x^z*y^z:=ENNReal.mul_rpow_of_nonneg x y hz
lemma rMp {x y:O} (hx:0≤x:=by positivity) (hy:0≤y:=by positivity) {z:O}:(x*y)^z=x^z*y^z:=Real.mul_rpow hx hy
lemma rP1 (x:O):x^(1:O)=x:=Real.rpow_one x
lemma cNI:‖Complex.I‖=1:=Complex.norm_I
lemma eHld {α:Type*} [MS α] (μ:Measure α) {p q:O} (hpq:p.HolderConjugate q) {f g:α->ER} (hf:AEMeasurable f μ) (hg:AEMeasurable g μ):∫⁻ a,(f a)*(g a) ∂μ≤(∫⁻ a,f a^p ∂μ)^(1/p)*(∫⁻ a,g a^q ∂μ)^(1/q):=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
lemma lDaf (v:EuclideanSpace O (Fin 3)) (f:SchwartzMap (EuclideanSpace O (Fin 3)) Cc) (x:EuclideanSpace O (Fin 3)):(LineDeriv.lineDerivOp v f:EuclideanSpace O (Fin 3)->Cc) x=fderiv O (f:EuclideanSpace O (Fin 3)->Cc) x v:=SchwartzMap.lineDerivOp_apply_eq_fderiv v f x
lemma sLMn {α:Type*} [MS α] {μ:Measure α} {s:Set α} {f g:α->ER} (hs:MeasurableSet s) (h:∀ x∈s,f x=g x):∫⁻ x in s,f x ∂μ=∫⁻ x in s,g x ∂μ:=setLIntegral_congr_fun hs h
lemma mM' {a b c d:ER} (h1:a≤b) (h2:c≤d):a*c≤b*d:=mul_le_mul' h1 h2
lemma mU {α:Type*} (x:α):x∈(Set.univ:Set α):=Set.mem_univ x
lemma mSO {α:Type*} {p:α->Prop} {x:α}:(x∈{y | p y})=p x:=Set.mem_setOf_eq
lemma oM {α:Type*} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma mO {α:Type*} [MulOneClass α] (a:α):a*1=a:=mul_one a
lemma mZ {α:Type*} [MulZeroClass α] (a:α):a*0=0:=mul_zero a
lemma lR {α:Type*} [Preorder α] {a:α}:a≤a:=le_rfl
lemma mP {α:Type*} [CommMonoid α] (a b:α) (n:ℕ):(a*b)^n=a^n*b^n:=mul_pow a b n
lemma iP {c:Prop} [Decidable c] {α:Type*} (h:c) (a b:α):ite c a b=a:=if_pos h
lemma iNg {c:Prop} [Decidable c] {α:Type*} (h:¬c) (a b:α):ite c a b=b:=if_neg h
lemma mCm {α:Type*} [CommMagma α] (a b:α):a*b=b*a:=mul_comm a b
lemma mAs {α:Type*} [Semigroup α] (a b c:α):a*b*c=a*(b*c):=mul_assoc a b c
abbrev eSg (j:Fin 3) (a:O):EuclideanSpace O (Fin 3):=EuclideanSpace.single j a
abbrev mUn {α:Type*} [MS α]:MeasurableSet (Set.univ:Set α):=MeasurableSet.univ
abbrev lDo:=@LineDeriv.lineDerivOp
abbrev CO {α β:Type*} [TS α] [TS β] (f:α->β) (s:Set α):=ContinuousOn f s
abbrev cB {α:Type*} [PseudoMetricSpace α] (x:α) (r:O):=Metric.closedBall x r
abbrev F3:=EuclideanSpace O (Fin 3)->Cc
abbrev S3:=SchwartzMap (EuclideanSpace O (Fin 3)) Cc
abbrev J3:=Fin 3
abbrev HD:=@HasDerivAt
abbrev wI:WithTop ℕ∞:=(⊤:ℕ∞)
lemma eRSum {ι:Type*} {s:Finset ι} {f:ι->O} (h:∀ i∈s,0≤f i):eR (∑ i∈s,f i)=∑ i∈s,eR (f i):=ENNReal.ofReal_sum_of_nonneg h
abbrev cORL:=Complex.ofRealCLM
abbrev cCLE:=Complex.conjCLE
abbrev cReL:=Complex.reCLM
lemma eTnn {a:ER}:0≤a.toReal:=ENNReal.toReal_nonneg
lemma rSZ:Real.sqrt 0=0:=Real.sqrt_zero

lemma eM {α:Type*} [MS α] {f:α->O} (h:Measurable f):Measurable (λ x=>eR (f x)):=ENNReal.continuous_ofReal.measurable.comp h
lemma cM {α E:Type*} [MS α] [SeminormedAddCommGroup E] [MS E] [BorelSpace E] {f:α->E} (h:Measurable f):Measurable (λ x=>‖f x‖):=continuous_norm.measurable.comp h
abbrev r65:O:=6/5
abbrev r53:O:=5/3
abbrev r3:O:=1/3
abbrev rT:O:=1/10
abbrev r6:O:=1/6
abbrev r30:O:=30/13
abbrev r13:O:=13/3

end
end OMA.CA


section
open MeasureTheory TopologicalSpace OMA.CA
lemma Continuous.aM {α β:Type*} [TS α] [MS α] [OpensMeasurableSpace α] [TS β] [PseudoMetrizableSpace β] [SecondCountableTopologyEither α β] {μ:Measure α} {f:α->β} (h:Continuous f):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma ContinuousOn.aM {α β:Type*} [TS α] [MS α] [OpensMeasurableSpace α] [TS β] [PseudoMetrizableSpace β] [SecondCountableTopologyEither α β] {μ:Measure α} {s:Set α} {f:α->β} (h:ContinuousOn f s) (hs:MeasurableSet s):AEStronglyMeasurable f (μ.restrict s):=h.aestronglyMeasurable hs
lemma Measurable.aM {α β:Type*} [MS α] [TS β] [PseudoMetrizableSpace β] [MS β] [BorelSpace β] [SecondCountableTopology β] {μ:Measure α} {f:α->β} (h:Measurable f):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma MeasureTheory.AEMeasurable.aM {α β:Type*} [MS α] [TS β] [PseudoMetrizableSpace β] [MS β] [BorelSpace β] [SecondCountableTopology β] {μ:Measure α} {f:α->β} (h:AEMeasurable f μ):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma MeasureTheory.StronglyMeasurable.aM {α β:Type*} [MS α] [TS β] {μ:Measure α} {f:α->β} (h:StronglyMeasurable f):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma MeasureTheory.Integrable.aM {α β:Type*} [MS α] [NG β] {μ:Measure α} {f:α->β} (h:Integrable f μ):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma MeasureTheory.MemLp.aM {α β:Type*} [MS α] [NG β] {p:ER} {μ:Measure α} {f:α->β} (h:MemLp f p μ):AEStronglyMeasurable f μ:=h.aestronglyMeasurable
lemma Continuous.ms {α β:Type*} [TS α] [MS α] [OpensMeasurableSpace α] [TS β] [MS β] [BorelSpace β] {f:α->β} (h:Continuous f):Measurable f:=h.measurable
lemma MeasurableEquiv.ms {α β:Type*} [MS α] [MS β] (e:α ≃ᵐ β):Measurable e:=e.measurable
lemma MeasureTheory.StronglyMeasurable.ms {α β:Type*} [MS α] [TS β] [PseudoMetrizableSpace β] [MS β] [BorelSpace β] {f:α->β} (h:StronglyMeasurable f):Measurable f:=h.measurable
lemma Measurable.mA {α β:Type*} [MS α] [MS β] {μ:Measure α} {f:α->β} (h:Measurable f):AEMeasurable f μ:=h.aemeasurable
lemma MeasureTheory.AEStronglyMeasurable.mA {α β:Type*} [MS α] [TS β] [PseudoMetrizableSpace β] [MS β] [BorelSpace β] {μ:Measure α} {f:α->β} (h:AEStronglyMeasurable f μ):AEMeasurable f μ:=h.aemeasurable
lemma Continuous.iHCS {α E:Type*} [TS α] [MS α] [BorelSpace α] [NG E] {μ:Measure α} [IsFiniteMeasureOnCompacts μ] {f:α->E} (hc:Continuous f) (hs:HasCompactSupport f):Integrable f μ:=hc.integrable_of_hasCompactSupport hs
end

namespace OMA.EndpointStrichartz
noncomputable section
open Metric OMA.CA
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology
section SchrodingerPropagator
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
abbrev R3:=EuclideanSpace O (J3)
abbrev L2:=Lp (α:=R3) Cc 2 (vl:Measure R3)
def q3 (t:O) (a:R3):Cc:=Complex.exp ((-(4*π^2*t*‖a‖^2):O)*cI)
lemma qa (t:O) (a:R3):‖q3 t a‖=1:=by unfold q3;exact Complex.norm_exp_ofReal_mul_I _
lemma qt (t:O):Msb (q3 t):=by unfold q3;exact cCE.ms.comp ((cOR.ms.comp ((mC.mul (cN.ms.pow_const 2)).neg)).mul mC)
lemma q9 (t:O):Continuous (q3 t):=by unfold q3;exact cCE.comp ((cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC)
lemma vi (a:R3):q3 0 a=1:=by simp[q3]
lemma vr (t s:O) (a:R3):
  q3 (t+s) a=q3 t a*q3 s a:=by
 simp only[q3,<- Complex.exp_add];congr 1;push_cast;ring
lemma vk (t:O) (a:R3):
  sR (q3 t a)=q3 (-t) a:=by
 simp only[q3,<- Complex.exp_conj];congr 1;simp only[map_mul,cCjR,Complex.conj_I];push_cast;ring
lemma qr (t:O) (g:L2):
  MemLp (λ a=>q3 t a*(g:F3) a) 2 vl:=by
 refine (lpM g).mono ?_ ?_
 ·exact (qt t).aM.mul (lpA g)
 ·exact oF λ a=>by rw[nM,qa,oM]
def qc (t:O):L2 →ₗᵢ[Cc] L2 where
 toFun g:=(qr t g).toLp (λ a=>q3 t a*(g:F3) a)
 map_add' g₁ g₂:=by apply Lp.ext;filter_upwards [(qr t (g₁+g₂)).coeFn_toLp,(qr t g₁).coeFn_toLp,(qr t g₂).coeFn_toLp,Lp.coeFn_add g₁ g₂,Lp.coeFn_add ((qr t g₁).toLp _) ((qr t g₂).toLp _)] with a h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,mul_add]
 map_smul' c g:=by apply Lp.ext;filter_upwards [(qr t (c • g)).coeFn_toLp,(qr t g).coeFn_toLp,Lp.coeFn_smul c g,Lp.coeFn_smul c ((qr t g).toLp _)] with a h1 h2 h3 h4;rw[h1,RingHom.id_apply,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring
 norm_map' g:=by simp only[lpN,LinearMap.coe_mk,AddHom.coe_mk];congr 1;refine (eCA (qr t g).coeFn_toLp).trans ?_;refine eLpNorm_congr_norm_ae (oF λ a=>?_);rw[nM,qa,oM]
lemma qh (t:O) (g:L2):
  (qc t g:F3) =ᵐ[vl] λ a=>q3 t a*(g:F3) a:=
 (qr t g).coeFn_toLp
lemma v7 (g:L2):qc 0 g=g:=by apply Lp.ext;filter_upwards [qh 0 g] with ξ hξ;rw[hξ,vi,oM]
lemma v8 (t s:O) (g:L2):
  qc t (qc s g)=qc (t+s) g:=by
 apply Lp.ext;filter_upwards [qh t (qc s g),qh s g,qh (t+s) g] with ξ h1 h2 h3;rw[h1,h2,h3,vr,mAs]
lemma v2 (t:O) (g₁ g₂:L2):
  inner Cc (qc t g₁) g₂=inner Cc g₁ (qc (-t) g₂):=by
 rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [qh t g₁,qh (-t) g₂] with ξ h1 h2;rw[h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,vk];ring
def q0 (t:O):L2 →ₗᵢ[Cc] L2:=((FT).symm.toLinearIsometry.comp (qc t)).comp (FT).toLinearIsometry
lemma vx (f:L2):q0 0 f=f:=by simp[q0,v7]
lemma wl (t s:O) (f:L2):
  q0 t (q0 s f)=q0 (t+s) f:=by
 simp[q0,v8]
lemma qQ (t:O) (f g:L2):
  inner Cc (q0 t f) g=inner Cc f (q0 (-t) g):=by
 have b:q0 t f=(FT).symm (qc t (FT f)):=rfl;have a:q0 (-t) g=(FT).symm (qc (-t) (FT g)):=rfl;rw[b,a,<- (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,v2,<- (FT).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
open Classical in
def zC (t:O) (f:F3):F3:=
 if h:MemLp f 2 vl then (q0 t (h.toLp f):F3) else 0
lemma wj (t:O) {f:F3} (hf:MemLp f 2 vl):
  zC t f=(q0 t (hf.toLp f):F3):=by
 simp[zC,hf]
lemma zO (t:O) {f:F3} (hf:MemLp f 2 vl):
  ∫⁻ x,eR (‖zC t f x‖^2)=∫⁻ x,eR (‖f x‖^2):=by
 rw[wj t hf];have a:‖q0 t (hf.toLp f)‖=‖hf.toLp f‖:=(q0 t).norm_map _
 have b:∀ g:L2,∫⁻ x,eR (‖(g:F3) x‖^2) = eR (‖g‖^2):=λ g=>by
  have d:=lpN g;have e:eLpNorm (g:F3) 2 vl = (∫⁻ x,eR (‖(g:F3) x‖^2))^(1/2:O):=by rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two]
  have c:eLpNorm (g:F3) 2 vl≠⊤:=Lp.eLpNorm_ne_top g;rw[d,eRpw eTnn,eRt c,e,<- eRnc,<- eRM'];norm_num
 rw[b,a,<- b];refine lCA ?_;filter_upwards [hf.coeFn_toLp] with x hx;rw[hx]
lemma q8 (r:O):‖(fC r:Cc)‖=1:=mem_sphere_zero_iff_norm.mp (fC r).2
lemma qv {f:F3} (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  ((FT (hf2.toLp f):L2):F3) =ᵐ[vl] 𝓕 f:=by
 have e:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous cfC (innerSL O).continuous₂ hf1
 have o:∀ a,‖𝓕 f a‖≤∫ x,‖f x‖:=λ a=>by
  rw[Real.fourier_eq]
  calc
   ‖∫ x,fC (-⟪x,a⟫_ℝ) • f x‖
    ≤ ∫ x,‖fC (-⟪x,a⟫_ℝ) • f x‖:=nIL _
   _=∫ x,‖f x‖:=by
     refine iCA (oF λ x=>?_)
     simp[Circle.smul_def,q8]
 have l:LocallyIntegrable (λ a=>((FT (hf2.toLp f):L2):F3) a - 𝓕 f a) vl:=((lpM _).locallyIntegrable (by norm_num)).sub e.locallyIntegrable
 suffices hzero:(λ a=>((FT (hf2.toLp f):L2):F3) a - 𝓕 f a) =ᵐ[vl] 0 by
  filter_upwards [hzero] with a hξ;exact sub_eq_zero.mp hξ
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero l λ g hg_smth hg_supp=>?_;let b:S3:=(hg_supp.comp_left cO0).toSchwartzMap (cORL.contDiff.comp hg_smth);have c:∀ a,(b:F3) a=(g a:Cc):=λ _=>rfl;have d:∀ a,sR ((b:F3) a)=(g a:Cc):=λ a=>by rw[c,cCjR]
 have k:inner Cc (b.toLp 2 vl) (FT (hf2.toLp f)) = ∫ a,g a • 𝓕 f a:=by
  have w:inner Cc (b.toLp 2 vl) (FT (hf2.toLp f)) = inner Cc ((𝓕⁻ b).toLp 2 vl) (hf2.toLp f):=by
   have t:=(FT).symm.inner_map_map (b.toLp 2 vl) (FT (hf2.toLp f));rw[LinearIsometryEquiv.symm_apply_apply] at t;rw[<- t];congr 1;exact SchwartzMap.toLp_fourierInv_eq b
  rw[w,L2.inner_def];have n:∫ x,inner Cc (((𝓕⁻ b).toLp 2 vl:F3) x) ((hf2.toLp f:F3) x) = ∫ x,sR (((𝓕⁻ b:S3):F3) x)*f x:=by refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ b) 2 vl,hf2.coeFn_toLp] with x t h2;rw[t,h2,RCLike.inner_apply,mCm]
  rw[n];have i:∀ x,sR (((𝓕⁻ b:S3):F3) x) = ∫ a,fC (-⟪x,a⟫_ℝ) • (g a:Cc):=λ x=>by rw[SchwartzMap.fourierInv_coe,fIv];rw[<- integral_conj];refine iCA (oF λ a=>?_);simp only[cSmd,map_mul,d];congr 1;rw[fCa,fCa,<- Complex.exp_conj];congr 1;simp[real_inner_comm x a,mCm,map_ofNat]
  simp_rw [i]
  have j:Integrable (uncurry λ x a:R3 =>
    (fC (-⟪x,a⟫_ℝ) • (g a:Cc))*f x) (vl.prod vl):=by
   have z:ASM (uncurry λ x a:R3 =>
     (fC (-⟪x,a⟫_ℝ) • (g a:Cc))*f x) (vl.prod vl):=by
    have y:Continuous (λ p:R3 × R3=>fC (-⟪p.1,p.2⟫_ℝ) • (g p.2:Cc)):=(cfC.comp (continuous_inner.neg)).smul (cOR.comp (hg_smth.continuous.comp cSnd));exact y.aM.mul (hf1.aM.comp_fst)
   have v:Integrable (uncurry λ x a:R3=>‖f x‖*‖(g a:Cc)‖) (vl.prod vl):=hf1.norm.mul_prod (b.integrable.norm);refine v.mono' z (oF λ ⟨x,a⟩=>?_);simp[uncurry,Circle.smul_def,q8,mCm]
  have u:∫ x,(∫ a,fC (-⟪x,a⟫_ℝ) • (g a:Cc))*f x = ∫ a,(g a:Cc)*𝓕 f a:=by
   have q:∀ x,(∫ a,fC (-⟪x,a⟫_ℝ) • (g a:Cc))*f x = ∫ a,(fC (-⟪x,a⟫_ℝ) • (g a:Cc))*f x:=λ x=>(integral_mul_const _ _).symm;simp_rw [q];rw[integral_integral_swap j];refine iCA (oF λ a=>?_);dsimp only;rw[Real.fourier_eq,<- iCM];refine iCA (oF λ x=>?_);simp only[cSmd];ring
  rw[u];refine iCA (oF λ a=>?_);dsimp only;rw[Complex.real_smul]
 have h:inner Cc (b.toLp 2 vl) (FT (hf2.toLp f)) = ∫ a,g a • ((FT (hf2.toLp f):L2):F3) a:=by rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp b 2 vl] with a hξ;rw[hξ,RCLike.inner_apply,d,Complex.real_smul,mCm]
 have s:Integrable (λ a=>g a • ((FT (hf2.toLp f):L2):F3) a) vl:=by
  have t:Integrable (λ a=>(b:F3) a*((FT (hf2.toLp f):L2):F3) a) vl:=(b.memLp 2 vl).integrable_mul (lpM _);refine t.congr (oF λ a=>?_);dsimp only;rw[c,Complex.real_smul]
 have r:Integrable (λ a=>g a • 𝓕 f a) vl:=by
  refine (b.integrable.norm.const_mul (∫ x,‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul e).aM
  ·exact oF λ a=>by rw[norm_smul,rNA,c,cNR,rNA,mCm];exact mR (o a) (abs_nonneg _)
 have m:∫ a,g a • (((FT (hf2.toLp f):L2):F3) a - 𝓕 f a) = (∫ a,g a • ((FT (hf2.toLp f):L2):F3) a) - ∫ a,g a • 𝓕 f a:=by simp_rw [smul_sub];exact integral_sub s r
 rw[m,<- h,k,sub_self]
lemma ql {g:F3} (hg1:Integrable g vl) (hg2:MemLp g 2 vl):
  (((FT).symm (hg2.toLp g):L2):F3) =ᵐ[vl] 𝓕⁻ g:=by
 have e:Continuous (𝓕⁻ g):=VectorFourier.fourierIntegral_continuous cfC (innerSL O).continuous₂.neg hg1;have q:∀ x,‖𝓕⁻ g x‖≤∫ a,‖g a‖:=λ x=>by rw[fIv];refine (nIL _).trans_eq ?_;refine iCA (oF λ a=>?_);simp[Circle.smul_def,q8]
 have l:LocallyIntegrable (λ x=>(((FT).symm (hg2.toLp g):L2):F3) x - 𝓕⁻ g x) vl:=((lpM _).locallyIntegrable (by norm_num)).sub e.locallyIntegrable
 suffices hzero:(λ x=>(((FT).symm (hg2.toLp g):L2):F3) x - 𝓕⁻ g x) =ᵐ[vl] 0 by
  filter_upwards [hzero] with x hx;exact sub_eq_zero.mp hx
 refine ae_eq_zero_of_integral_contDiff_smul_eq_zero l λ h hh_smth hh_supp=>?_;let b:S3:=(hh_supp.comp_left cO0).toSchwartzMap (cORL.contDiff.comp hh_smth);have c:∀ x,(b:F3) x=(h x:Cc):=λ _=>rfl;have d:∀ x,sR ((b:F3) x)=(h x:Cc):=λ x=>cCjR _
 have k:inner Cc (b.toLp 2 vl) ((FT).symm (hg2.toLp g)) = ∫ x,h x • 𝓕⁻ g x:=by
  have y:inner Cc (b.toLp 2 vl) ((FT).symm (hg2.toLp g)) = inner Cc ((𝓕 b).toLp 2 vl) (hg2.toLp g):=by
   have u:=(FT).inner_map_map (b.toLp 2 vl) ((FT).symm (hg2.toLp g));rw[LinearIsometryEquiv.apply_symm_apply] at u;rw[<- u];congr 1;exact SchwartzMap.toLp_fourier_eq b
  rw[y,L2.inner_def];have o:∫ a,inner Cc (((𝓕 b).toLp 2 vl:F3) a) ((hg2.toLp g:F3) a) = ∫ a,sR (((𝓕 b:S3):F3) a)*g a:=by refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp (𝓕 b) 2 vl,hg2.coeFn_toLp] with a u h2;rw[u,h2,RCLike.inner_apply,mCm]
  rw[o];have n:∀ a,sR (((𝓕 b:S3):F3) a) = ∫ x,fC ⟪x,a⟫_ℝ • (h x:Cc):=λ a=>by rw[sFC,Real.fourier_eq,<- integral_conj];refine iCA (oF λ x=>?_);simp only[cSmd,map_mul,d];congr 1;rw[fCa,fCa,<- Complex.exp_conj];congr 1;simp[mCm,map_ofNat]
  simp_rw [n]
  have j:Integrable (uncurry λ a x:R3 =>
    (fC ⟪x,a⟫_ℝ • (h x:Cc))*g a) (vl.prod vl):=by
   have A:ASM (uncurry λ a x:R3 =>
     (fC ⟪x,a⟫_ℝ • (h x:Cc))*g a) (vl.prod vl):=by
    have z:Continuous (λ p:R3 × R3=>fC ⟪p.2,p.1⟫_ℝ • (h p.2:Cc)):=(cfC.comp (continuous_inner.comp (cSnd.prodMk cFst))).smul (cOR.comp (hh_smth.continuous.comp cSnd));exact z.aM.mul (hg1.aM.comp_fst)
   have w:Integrable (uncurry λ a x:R3=>‖g a‖*‖(h x:Cc)‖) (vl.prod vl):=hg1.norm.mul_prod (b.integrable.norm);refine w.mono' A (oF λ ⟨a,x⟩=>?_);simp[uncurry,Circle.smul_def,q8,mCm]
  have v:∫ a,(∫ x,fC ⟪x,a⟫_ℝ • (h x:Cc))*g a = ∫ x,(h x:Cc)*𝓕⁻ g x:=by
   have r:∀ a,(∫ x,fC ⟪x,a⟫_ℝ • (h x:Cc))*g a = ∫ x,(fC ⟪x,a⟫_ℝ • (h x:Cc))*g a:=λ a=>(integral_mul_const _ _).symm;simp_rw [r];rw[integral_integral_swap j];refine iCA (oF λ x=>?_);dsimp only;rw[fIv,<- iCM];refine iCA (oF λ a=>?_);simp only[cSmd,real_inner_comm a x];ring
  rw[v];refine iCA (oF λ x=>?_);dsimp only;rw[Complex.real_smul]
 have i:inner Cc (b.toLp 2 vl) ((FT).symm (hg2.toLp g)) = ∫ x,h x • (((FT).symm (hg2.toLp g):L2):F3) x:=by rw[L2.inner_def];refine iCA ?_;filter_upwards [SchwartzMap.coeFn_toLp b 2 vl] with x hx;rw[hx,RCLike.inner_apply,d,Complex.real_smul,mCm]
 have t:Integrable (λ x=>h x • (((FT).symm (hg2.toLp g):L2):F3) x) vl:=by
  have u:Integrable (λ x=>(b:F3) x*(((FT).symm (hg2.toLp g):L2):F3) x) vl:=(b.memLp 2 vl).integrable_mul (lpM _);refine u.congr (oF λ x=>?_);dsimp only;rw[c,Complex.real_smul]
 have s:Integrable (λ x=>h x • 𝓕⁻ g x) vl:=by
  refine (b.integrable.norm.const_mul (∫ a,‖g a‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul e).aM
  ·exact oF λ x=>by rw[norm_smul,rNA,c,cNR,rNA,mCm];exact mR (q x) (abs_nonneg _)
 have m:∫ x,h x • ((((FT).symm (hg2.toLp g):L2):F3) x - 𝓕⁻ g x) = (∫ x,h x • (((FT).symm (hg2.toLp g):L2):F3) x) - ∫ x,h x • 𝓕⁻ g x:=by simp_rw [smul_sub];exact integral_sub t s
 rw[m,<- i,k,sub_self]
lemma zW {t:O} (ht:t≠0) {f:F3}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  (q0 t (hf2.toLp f):F3) =ᵐ[vl] λ x=>((π:Cc)/(((4*π^2:O):Cc)*((t:Cc)*cI)))^((3:Cc)/2) *∫ y:R3,Complex.exp (cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc))*f y:=by
 have F:((FT (hf2.toLp f):L2):F3) =ᵐ[vl] 𝓕 f:=qv hf1 hf2;have G:MemLp (𝓕 f) 2 vl:=(lpM _).ae_eq F;have i:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous cfC (innerSL O).continuous₂ hf1;let b:ℕ->Cc:=λ n=>((4*π^2:O):Cc)*(((1/((n:O)+1):O):Cc)+(t:Cc)*cI);have e:∀ n,0<(b n).re:=λ n=>by dsimp only[b];rw[Complex.re_ofReal_mul];simp only[Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,mZ,Complex.ofReal_im,Complex.I_im,mO,sub_self,add_zero];positivity
 have k:∀ n,4*π^2*|t|≤‖b n‖:=λ n=>by
  dsimp only[b];rw[nM,cNR,rN (by positivity:(0:O)≤4*π^2)];refine mL ?_ (by positivity)
  calc
   |t|=|(((1/((n:O)+1):O):Cc)+(t:Cc)*cI).im|:=by simp
   _ ≤ ‖(((1/((n:O)+1):O):Cc)+(t:Cc)*cI)‖:=Complex.abs_im_le_norm _
 let m:ℕ->F3:=λ n a=>Complex.exp (-(b n)*((‖a‖:Cc)^2))
 have d:∀ n,Continuous (m n):=λ n =>
  cCE.comp (cC.mul ((cOR.comp cN).pow 2))
 have j:∀ n a,‖m n a‖≤1:=λ n a=>by
  dsimp only[m];rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr;have he:(-(b n)*((‖a‖:Cc)^2)).re=-((b n).re*‖a‖^2):=by rw[<- Complex.ofReal_pow,neg_mul,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mZ,sub_zero]
  rw[he];nlinarith only [e n,sN ‖a‖]
 have E:∀ n,Integrable (m n) vl:=λ n=>by
  have hd:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=R3) (e n) (0:Cc) (0:R3);exact hd.congr (oF λ a=>by simp[m])
 let g:ℕ->F3:=λ n a=>m n a*𝓕 f a
 have h9:∀ a,‖𝓕 f a‖≤∫ y,‖f y‖:=λ a=>by
  rw[Real.fourier_eq]
  calc
   ‖∫ y,fC (-⟪y,a⟫_ℝ) • f y‖
    ≤ ∫ y,‖fC (-⟪y,a⟫_ℝ) • f y‖:=nIL _
   _=∫ y,‖f y‖:=iCA (oF λ y=>by
     dsimp only;rw[cSmd,nM,q8,oM])
 have hm:∀ n,Integrable (g n) vl:=λ n =>
  ((E n).norm.mul_const (∫ y,‖f y‖)).mono' ((d n).mul i).aM (oF λ a=>by
    dsimp only[g];rw[nM];exact mL (h9 a) (nN _))
 have o:∀ n,MemLp (g n) 2 vl:=λ n =>
  G.mono ((d n).mul i).aM (oF λ a=>by
   dsimp only[g];rw[nM];exact mL1L (nN _) (j n a))
 have l:∀ n (w:R3),𝓕 (m n) w = ((π:Cc)/b n)^((3:Cc)/2)*Complex.exp (-(π:Cc)^2*((‖w‖:Cc)^2)/b n):=λ n w=>by
  have hi:=fourier_gaussian_innerProductSpace (V:=R3) (e n) w
  have hj:Module.finrank O R3=3:=finrank_euclideanSpace_fin
  rw[hj] at hi;exact hi
 have P:∀ n (x:R3),𝓕⁻ (g n) x=∫ y,𝓕 (m n) (y-x)*f y:=λ n x=>by
  have A:Integrable (uncurry λ a y:R3 =>
    fC ⟪x,a⟫_ℝ • (m n a*(fC (-⟪y,a⟫_ℝ) • f y))) (vl.prod vl):=by
   have hn:Continuous (λ p:R3 × R3 =>
     fC ⟪x,p.1⟫_ℝ • (m n p.1*(fC (-⟪p.2,p.1⟫_ℝ):Cc))):=
    (cfC.comp (cC.inner cFst)).smul (((d n).comp cFst).mul (continuous_subtype_val.comp (cfC.comp ((cSnd.inner cFst).neg))))
   have hf:(uncurry λ a y:R3 =>
     fC ⟪x,a⟫_ℝ • (m n a*(fC (-⟪y,a⟫_ℝ) • f y))) =
     λ p:R3 × R3=>(fC ⟪x,p.1⟫_ℝ • (m n p.1*(fC (-⟪p.2,p.1⟫_ℝ):Cc)))*f p.2:=by
    ext ⟨a,y⟩;simp[uncurry,Circle.smul_def,mAs]
   rw[hf];refine ((E n).norm.mul_prod hf1.norm).mono' (hn.aM.mul hf1.aM.comp_snd) (oF λ ⟨a,y⟩=>by simp[Circle.smul_def,q8])
  rw[fIv];have hb:∀ a,fC ⟪a,x⟫_ℝ • g n a = ∫ y,fC ⟪x,a⟫_ℝ • (m n a*(fC (-⟪y,a⟫_ℝ) • f y)):=λ a=>by dsimp only[g];rw[real_inner_comm a x,Real.fourier_eq,cSmd,<- iCM,<- iCM];refine iCA (oF λ y=>by simp only[cSmd])
  simp_rw [hb];rw[integral_integral_swap A];refine iCA (oF λ y=>?_);dsimp only;rw[Real.fourier_eq,<- integral_mul_const];refine iCA (oF λ a=>?_);dsimp only;simp only[cSmd];have hg:(fC ⟪x,a⟫_ℝ:Cc)*(fC (-⟪y,a⟫_ℝ):Cc) = (fC (-⟪a,y-x⟫_ℝ):Cc):=by rw[fCa,fCa,fCa,<- Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm a y,real_inner_comm a x];push_cast;ring
  calc
   (fC ⟪x,a⟫_ℝ:Cc)*(m n a*((fC (-⟪y,a⟫_ℝ):Cc)*f y))
    = ((fC ⟪x,a⟫_ℝ:Cc)*(fC (-⟪y,a⟫_ℝ):Cc))*m n a*f y:=by ring
   _=(fC (-⟪a,y-x⟫_ℝ):Cc)*m n a*f y:=by rw[hg]
 set D:Cc:=((4*π^2:O):Cc)*((t:Cc)*cI);have r:D≠0:=mul_ne_zero (cNZ.mpr (by positivity)) (mul_ne_zero (cNZ.mpr ht) Complex.I_ne_zero)
 have q:Tendsto b atTop (𝓝 D):=by
  have ho:Tendsto (λ n:ℕ=>((1/((n:O)+1):O):Cc)) atTop (𝓝 0):=(cOR.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat;have h:=(tendsto_const_nhds (x:=((4*π^2:O):Cc))).mul (ho.add (tendsto_const_nhds (x:=(t:Cc)*cI)));simpa [b,D] using h
 have C:(π:Cc)/D∈Complex.slitPlane:=by
  rw[Complex.mem_slitPlane_iff];right;have hf:(π:Cc)/D=((1/(4*π*t):O):Cc)*(-cI):=by dsimp only[D];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  rw[hf];simp[pi_ne_zero,ht]
 have N:∀ n (w:R3),‖𝓕 (m n) w‖≤(4*π*|t|)^(-(3/2:O)):=λ n w=>by
  rw[l n w,nM]
  have h6:‖Complex.exp (-(π:Cc)^2*((‖w‖:Cc)^2)/b n)‖≤1:=by
   rw[Complex.norm_exp];apply Real.exp_le_one_iff.mpr
   have he:(-(π:Cc)^2*((‖w‖:Cc)^2)/b n).re = -(π^2*‖w‖^2*(b n).re/Complex.normSq (b n)):=by
    have h5:-(π:Cc)^2*((‖w‖:Cc)^2)=((-(π^2*‖w‖^2):O):Cc):=by push_cast;ring
    rw[div_eq_mul_inv,h5,Complex.re_ofReal_mul,Complex.inv_re];ring
   rw[he];linarith [div_nonneg (mN (by positivity:(0:O)≤π^2*‖w‖^2) (e n).le) (Complex.normSq_nonneg (b n))]
  have Z:‖((π:Cc)/b n)^((3:Cc)/2)‖≤(4*π*|t|)^(-(3/2:O)):=by
   have z:(π:Cc)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=e n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this)
   rw[Complex.cpow_def_of_ne_zero z,Complex.norm_exp,
    show ((3:Cc)/2)=((3/2:O):Cc) by push_cast;rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mZ,sub_zero,Complex.log_re,
    <- Real.rpow_def_of_pos (norm_pos_iff.mpr z),norm_div,cNR,rN pi_pos.le,
    rpow_neg (by positivity),<- inv_rpow (by positivity)]
   refine rLP (by positivity) ?_ (by norm_num);have h8:0<‖b n‖:=lt_of_lt_of_le (by positivity) (k n);rw[div_le_iff₀ h8,inv_mul_eq_div,le_div_iff₀ (by positivity:(0:O)<4*π*|t|)];nlinarith only [k n,pi_pos,abs_pos.mpr ht]
  exact (mL1 (nN _) h6).trans Z
 have v:∀ x:R3,Tendsto (λ n:ℕ=>𝓕⁻ (g n) x) atTop (𝓝 (((π:Cc)/D)^((3:Cc)/2) *∫ y:R3,Complex.exp (cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc))*f y)):=λ x=>by
  simp_rw [P];rw[<- iCM]
  refine tDOM (λ y=>(4*π*|t|)^(-(3/2:O))*‖f y‖) (λ n=>by
    have hc:Continuous (λ y:R3=>𝓕 (m n) (y-x)):=by simp_rw [l];exact cC.mul (cCE.comp ((cC.mul ((cOR.comp (cId.sub cC).norm).pow 2)).div_const _))
    exact hc.aM.mul hf1.aM)
   (hf1.norm.const_mul _)
   (λ n=>oF λ y=>by rw[nM];exact mR (N n (y-x)) (nN _))
   (oF λ y=>?_)
  have H:Tendsto (λ n:ℕ=>((π:Cc)/b n)^((3:Cc)/2)) atTop (𝓝 (((π:Cc)/D)^((3:Cc)/2))):=by
   have T:Tendsto (λ n:ℕ=>(π:Cc)/b n) atTop (𝓝 ((π:Cc)/D)):=tendsto_const_nhds.div q r;have M:Tendsto (λ n:ℕ=>Complex.log ((π:Cc)/b n)) atTop (𝓝 (Complex.log ((π:Cc)/D))):=(continuousAt_clog C).tendsto.comp T;have hexp_lim':=(cCE.tendsto _).comp (M.mul_const ((3:Cc)/2));have U:(π:Cc)/D≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) r;rw[<- Complex.cpow_def_of_ne_zero U] at hexp_lim';refine hexp_lim'.congr λ n=>?_;have S:(π:Cc)/b n≠0:=div_ne_zero (cNZ.mpr pi_ne_zero) (λ h0=>by have:=e n;rw[h0,Complex.zero_re] at this;exact lt_irrefl 0 this);exact (Complex.cpow_def_of_ne_zero S _).symm
  have R:-(π:Cc)^2*((‖y-x‖:Cc)^2)/D = cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc):=by rw[norm_sub_rev y x];dsimp only[D];push_cast;field_simp [cNZ.mpr pi_ne_zero,cNZ.mpr ht,Complex.I_ne_zero];rw[Complex.I_sq];ring
  have Q:Tendsto (λ n:ℕ=>Complex.exp (-(π:Cc)^2*((‖y-x‖:Cc)^2)/b n)) atTop (𝓝 (Complex.exp (cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc)))):=by rw[<- R];exact (cCE.tendsto _).comp (tendsto_const_nhds.div q r)
  have K:=H.mul (Q.mul_const (f y));refine K.congr λ n=>?_;rw[l n (y-x)];ring
 have s:Tendsto (λ n:ℕ=>(FT).symm ((o n).toLp (g n))) atTop (𝓝 (q0 t (hf2.toLp f))):=by
  change Tendsto (λ n:ℕ=>(FT).symm ((o n).toLp (g n))) atTop (𝓝 ((FT).symm (qc t (FT (hf2.toLp f)))));refine ((FT).symm.continuous.tendsto _).comp ?_;rw[tendsto_iff_norm_sub_tendsto_zero]
  have J:∀ n:ℕ,‖(o n).toLp (g n)-qc t (FT (hf2.toLp f))‖^2 = ∫ a,‖(m n a-q3 t a)*𝓕 f a‖^2:=λ n=>by
   have u:(((o n).toLp (g n)-qc t (FT (hf2.toLp f)):L2):F3) =ᵐ[vl] λ a=>(m n a-q3 t a)*𝓕 f a:=by filter_upwards [Lp.coeFn_sub ((o n).toLp (g n)) _,(o n).coeFn_toLp,qh t _,F] with a h1 h2 h3 h4;rw[h1,Pi.sub_apply,h2,h3,h4];dsimp only[g];ring
   have L:=(lpM ((o n).toLp (g n)-qc t (FT (hf2.toLp f)))).ae_eq u
   have h2:eLpNorm (((o n).toLp (g n)-qc t (FT (hf2.toLp f)):L2):F3) 2 vl = (∫⁻ a,eR (‖(m n a-q3 t a)*𝓕 f a‖^2))^(1/2:O):=by
    rw[eCA u,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ a=>by rw[<- eRN,eRp (nN _),rpow_two]
   rw[lpN,<- ENNReal.toReal_pow,h2,<- eRnc,<- eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    <- eFi L.norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have Y:Tendsto (λ n:ℕ=>∫ a,‖(m n a-q3 t a)*𝓕 f a‖^2) atTop (𝓝 0):=by
   rw[show (0:O)=∫ _ξ:R3,(0:O) by simp]
   refine tDOM (λ a=>4*‖𝓕 f a‖^2) (λ n=>(((d n).sub (q9 t)).mul i).norm.pow 2 |>.aM) (G.norm.integrable_sq.const_mul 4) (λ n=>oF λ a=>by
     rw[rN (sN _),nM,mP];have hl:‖m n a-q3 t a‖≤2:=(nS _ _).trans (by linarith [j n a,qa t a])
     exact mR (by nlinarith only [hl,nN (m n a-q3 t a)]) (sN _))
    (oF λ a=>by
     have ha:Tendsto (λ n:ℕ=>m n a) atTop (𝓝 (q3 t a)):=by
      have h:=(cCE.tendsto _).comp ((q.neg).mul_const ((‖a‖:Cc)^2));have h7:Complex.exp (-D*((‖a‖:Cc)^2))=q3 t a:=by unfold q3;dsimp only[D];congr 1;push_cast;ring
      rw[h7] at h;exact h
     simpa using ((ha.sub (tendsto_const_nhds (x:=q3 t a))).mul_const (𝓕 f a)).norm.pow 2)
  have X:=(Real.continuous_sqrt.tendsto 0).comp Y;rw[rSZ] at X;exact X.congr λ n=>by dsimp only[Function.comp_apply];rw[<- J n,rSqS (nN _)]
 have W:TendstoInMeasure vl (λ n:ℕ=>(((FT).symm ((o n).toLp (g n)):L2):F3)) atTop ((q0 t (hf2.toLp f):L2):F3):=by
  refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have h2:=(eOR.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp s);rw[eRz] at h2;exact h2.congr λ n=>by dsimp only[Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨c,hφ_mono,hφ_ae⟩:=W.exists_seq_tendsto_ae;have B:∀ᵐ x,∀ n:ℕ,(((FT).symm ((o (c n)).toLp (g (c n))):L2):F3) x=𝓕⁻ (g (c n)) x:=ae_all_iff.mpr λ n=>ql (hm (c n)) (o (c n));filter_upwards [hφ_ae,B] with x hx_lim hx_eq;have hk:Tendsto (λ n=>𝓕⁻ (g (c n)) x) atTop (𝓝 (((q0 t (hf2.toLp f):L2):F3) x)):=hx_lim.congr λ n=>hx_eq n;exact tendsto_nhds_unique hk ((v x).comp hφ_mono.tendsto_atTop)
lemma z9 {t:O} (ht:t≠0) {f:F3}
  (hf1:Integrable f vl) (hf2:MemLp f 2 vl):
  ∀ᵐ x,‖zC t f x‖≤(4*π*|t|)^(-(3/2:O))*∫ y,‖f y‖:=by
 rw[wj t hf2];have c:=zW ht hf1 hf2;set d:Cc:=(π:Cc)/((4*π^2:O)*((t:Cc)*cI));have a:‖d‖=(4*π*|t|)⁻¹:=by dsimp only[d];rw[norm_div,nM,nM,cNI,mO,cNR,cNR,cNR,rN pi_pos.le,rN (by positivity),rNA];have h:π≠0:=pi_pos.ne';have ht':|t|≠0:=abs_pos.mpr ht |>.ne';field_simp [h,ht']
 have b:d≠0:=by rw[<- norm_ne_zero_iff,a];positivity
 have e:‖d^((3:Cc)/2)‖=(4*π*|t|)^(-(3/2:O)):=by
  rw[Complex.cpow_def_of_ne_zero b,Complex.norm_exp]
  have g:(Complex.log d*((3:Cc)/2)).re=Real.log ‖d‖*(3/2:O):=by
   rw[Complex.mul_re,Complex.log_re,show ((3:Cc)/2).re=3/2 by norm_num,
    show ((3:Cc)/2).im=0 by norm_num,mZ,sub_zero]
  rw[g,a,Real.log_inv,neg_mul,<- mul_neg,<- Real.rpow_def_of_pos (by positivity:(0:O)<4*π*|t|)]
 refine c.mono λ x hx=>?_;dsimp only at hx ⊢;rw[hx,nM,e];refine mL ?_ (by positivity)
 calc
  ‖∫ y:R3,Complex.exp (cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc))*f y‖
   ≤ ∫ y:R3,‖Complex.exp (cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc))*f y‖:=nIL _
  _=∫ y:R3,‖f y‖:=by
    refine iCA (oF λ y=>?_)
    dsimp only
    rw[nM,show cI*((‖x-y‖^2:O):Cc)/((4*t:O):Cc) =
      ((‖x-y‖^2/(4*t):O):Cc)*cI by push_cast;ring,
     Complex.norm_exp_ofReal_mul_I,oM]
private lemma qP (f:L2):MemLp (λ x=>sR ((f:F3) x)) 2 vl:=(lpM f).norm.mono' (cCC.comp_aestronglyMeasurable (lpM f).aM) (oF λ x=>by simp)
def wA:L2 →L[O] L2:=
 LinearMap.mkContinuous
  {toFun:=λ f=>(qP f).toLp (λ x=>sR ((f:F3) x))
   map_add':=λ f g=>by apply Lp.ext;filter_upwards [(qP (f+g)).coeFn_toLp,(qP f).coeFn_toLp,(qP g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qP f).toLp _) ((qP g).toLp _)] with x h1 h2 h3 h4 h5;rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply,map_add]
   map_smul':=λ r f=>by
    apply Lp.ext;filter_upwards [(qP (r • f)).coeFn_toLp,(qP f).coeFn_toLp,Lp.coeFn_smul r f,Lp.coeFn_smul r ((qP f).toLp _)] with x h1 h2 h3 h4;simp only[RingHom.id_apply] at h4 ⊢
    rw[h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,Complex.real_smul,Complex.real_smul,map_mul,cCjR] }
  1
  (λ f=>by
   dsimp only[LinearMap.coe_mk,AddHom.coe_mk];rw[oM,lpN,lpN];refine le_of_eq (congr_arg ENNReal.toReal ?_);rw[eCA (qP f).coeFn_toLp]
   exact eLpNorm_congr_norm_ae (oF λ x=>nCj _))
lemma wi (f:L2):
  ((wA f:L2):F3) =ᵐ[vl] λ x=>sR ((f:F3) x):=
 (qP f).coeFn_toLp
lemma zv (f:L2):‖wA f‖=‖f‖:=by rw[lpN,lpN];congr 1;rw[eCA (wi f)];exact eLpNorm_congr_norm_ae (oF λ x=>nCj _)
lemma vB (f g:L2):⟪wA f,wA g⟫_ℂ=⟪g,f⟫_ℂ:=by rw[L2.inner_def,L2.inner_def];refine iCA ?_;filter_upwards [wi f,wi g] with x hf hg;rw[hf,hg,RCLike.inner_apply',RCLike.inner_apply',starRingEnd_self_apply,mCm]
lemma zN (t:O) (f:L2):wA (q0 t f)=q0 (-t) (wA f):=by
 have p:DenseRange (SchwartzMap.toLpCLM O Cc 2 (vl:Measure R3)):=SchwartzMap.denseRange_toLpCLM (by norm_num);have v:Continuous (λ w:L2=>wA (q0 t w)):=wA.continuous.comp (q0 t).continuous;have u:Continuous (λ w:L2=>q0 (-t) (wA w)):=(q0 (-t)).continuous.comp wA.continuous;refine congrFun (p.equalizer v u (funext λ b=>?_)) f;dsimp only[Function.comp_apply,SchwartzMap.toLpCLM_apply];let c:F3:=λ x=>sR ((b:F3) x);have g:Integrable c vl:=b.integrable.norm.mono' (cCC.comp b.continuous).aM (oF λ x=>by simp[c]);have d:MemLp c 2 vl:=(b.memLp 2 vl).norm.mono' (cCC.comp b.continuous).aM (oF λ x=>by simp[c]);have m:wA (b.toLp 2 vl)=d.toLp c:=by apply Lp.ext;filter_upwards [wi (b.toLp 2 vl),b.coeFn_toLp 2 vl,d.coeFn_toLp] with x q h2 h3;rw[q,h2,h3]
 have i:∀ a:R3,𝓕 c a=sR (𝓕 (b:F3) (-a)):=λ a=>by rw[Real.fourier_eq,Real.fourier_eq,<- integral_conj];refine iCA (oF λ x=>?_);dsimp only[c];rw[Circle.smul_def,cSmd,sEM,map_mul,fCa,fCa,<- Complex.exp_conj];congr 2;rw[inner_neg_right,neg_neg,map_mul,cCjR,Complex.conj_I];push_cast;ring
 have B:Integrable (λ a:R3=>q3 t a*𝓕 (b:F3) a) vl:=by
  have l:Integrable (𝓕 (b:F3)) vl:=by rw[<- sFC b];exact (𝓕 b).integrable
  refine l.norm.mono' ((qt t).aM.mul l.aM) (oF λ a=>by rw[nM,qa,oM])
 have k:MemLp (λ a:R3=>q3 t a*𝓕 (b:F3) a) 2 vl:=by
  have e:MemLp (𝓕 (b:F3)) 2 vl:=by rw[<- sFC b];exact (𝓕 b).memLp 2 vl
  exact e.norm.mono' ((qt t).aM.mul e.aM) (oF λ a=>by rw[nM,qa,oM])
 have A:Integrable (λ a:R3=>q3 (-t) a*𝓕 c a) vl:=by
  have q:Integrable (λ a:R3=>‖𝓕 (b:F3) (-a)‖) vl:=by
   have l:Integrable (𝓕 (b:F3)) vl:=by rw[<- sFC b];exact (𝓕 b).integrable
   exact l.norm.comp_neg
  refine q.mono' ((qt (-t)).aM.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL O).continuous₂ g).aM) (oF λ a=>by rw[nM,qa,oM,i,nCj])
 have j:MemLp (λ a:R3=>q3 (-t) a*𝓕 c a) 2 vl:=by
  have e:MemLp (λ a:R3=>‖𝓕 (b:F3) (-a)‖) 2 vl:=by
   have h:MemLp (𝓕 (b:F3)) 2 vl:=by rw[<- sFC b];exact (𝓕 b).memLp 2 vl
   exact h.norm.comp_measurePreserving (Measure.measurePreserving_neg vl)
  exact e.mono' ((qt (-t)).aM.mul (VectorFourier.fourierIntegral_continuous cfC (innerSL O).continuous₂ g).aM) (oF λ a=>by rw[nM,qa,oM,i,nCj])
 have z:((q0 t (b.toLp 2 vl):L2):F3) =ᵐ[vl] 𝓕⁻ (λ a=>q3 t a*𝓕 (b:F3) a):=by
  have r:q0 t (b.toLp 2 vl)=(FT).symm (k.toLp _):=by change (FT).symm (qc t _)=_;congr 1;apply Lp.ext;have o:(((FT).toLinearIsometry.toLinearMap (b.toLp 2 vl):L2):F3) =ᵐ[vl] 𝓕 (b:F3):=qv b.integrable (b.memLp 2 vl);filter_upwards [qh t _,o,k.coeFn_toLp] with a q h2 h3;rw[q,h2,h3]
  rw[r];exact ql B k
 have y:((q0 (-t) (wA (b.toLp 2 vl)):L2):F3) =ᵐ[vl] 𝓕⁻ (λ a=>q3 (-t) a*𝓕 c a):=by
  rw[m];have r:q0 (-t) (d.toLp c)=(FT).symm (j.toLp _):=by change (FT).symm (qc (-t) _)=_;congr 1;apply Lp.ext;have n:(((FT).toLinearIsometry.toLinearMap (d.toLp c):L2):F3) =ᵐ[vl] 𝓕 c:=qv g d;filter_upwards [qh (-t) _,n,j.coeFn_toLp] with a q h2 h3;rw[q,h2,h3]
  rw[r];exact ql A j
 apply Lp.ext;filter_upwards [wi (q0 t (b.toLp 2 vl)),z,y] with x q h2 h3;rw[q,h2,h3,fIv,fIv,<- integral_conj,<- integral_neg_eq_self _ vl];refine iCA (oF λ a=>?_);dsimp only;rw[i,Circle.smul_def,cSmd,sEM,map_mul,map_mul,fCa,fCa,<- Complex.exp_conj];have s:sR (q3 t (-a))=q3 (-t) a:=by dsimp only[q3];rw[<- Complex.exp_conj,norm_neg,map_mul,cCjR,Complex.conj_I];congr 1;push_cast;ring
 rw[s];congr 2;rw[inner_neg_left,map_mul,cCjR,Complex.conj_I];push_cast;ring
end SchrodingerPropagator
section StrichartzEstimates
open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace
lemma wy (f:L2):Continuous (λ t:O=>q0 t f):=by
 rw[continuous_iff_continuousAt];intro t₀;rw[ContinuousAt,tendsto_iff_norm_sub_tendsto_zero];set g:L2:=FT f
 have c:∀ t:O,‖q0 t f-q0 t₀ f‖^2 = ∫ a,‖(q3 t a-q3 t₀ a)*(g:F3) a‖^2:=λ t=>by
  have l:‖q0 t f-q0 t₀ f‖=‖qc t g-qc t₀ g‖:=by
   have i:q0 t f-q0 t₀ f = (FT).symm (qc t g-qc t₀ g):=by rw[map_sub];rfl
   rw[i,(FT).symm.norm_map]
  rw[l];have b:((qc t g-qc t₀ g:L2):F3) =ᵐ[vl] λ a=>(q3 t a-q3 t₀ a)*(g:F3) a:=by filter_upwards [Lp.coeFn_sub (qc t g) (qc t₀ g),qh t g,qh t₀ g] with a l m h3;rw[l,Pi.sub_apply,m,h3];ring
  have j:=(lpM (qc t g-qc t₀ g)).ae_eq b;have m:eLpNorm ((qc t g-qc t₀ g:L2):F3) 2 vl = (∫⁻ a,eR (‖(q3 t a-q3 t₀ a)*(g:F3) a‖^2))^(1/2:O):=by rw[eCA b,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ a=>?_;rw[<- eRN,eRp (nN _),rpow_two]
  have h:‖qc t g-qc t₀ g‖^2 = (∫⁻ a,eR (‖(q3 t a-q3 t₀ a)*(g:F3) a‖^2)).toReal:=by rw[lpN,<- ENNReal.toReal_pow,m,<- eRnc,<- eRM'];norm_num
  rw[h,<- eFi j.norm.integrable_sq (oF λ _=>sN _),toR (iN λ _=>sN _)]
 have e:Tendsto (λ t:O=>∫ a,‖(q3 t a-q3 t₀ a)*(g:F3) a‖^2) (𝓝 t₀) (𝓝 0):=by
  have k:Integrable (λ a=>4*‖(g:F3) a‖^2) vl:=(lpM g).norm.integrable_sq.const_mul 4;have p:(0:O)=∫ _ξ:R3,(0:O):=by simp
  rw[p];refine tendsto_integral_filter_of_dominated_convergence (λ a=>4*‖(g:F3) a‖^2) ?_ ?_ k ?_
  ·exact oF λ t =>
    (((q9 t).sub (q9 t₀)).aM.mul (lpA g)).norm.pow 2
  ·exact oF λ t=>oF λ a=>by
    rw[rN (sN _),nM,mP]
    have n:‖q3 t a-q3 t₀ a‖≤2:=by
     calc
      ‖q3 t a-q3 t₀ a‖≤‖q3 t a‖+‖q3 t₀ a‖:=nS _ _
      _=2:=by rw[qa,qa];norm_num
    have h:‖q3 t a-q3 t₀ a‖^2≤4:=by nlinarith [nN (q3 t a-q3 t₀ a)]
    exact mR h (sN _)
  ·refine oF λ a=>?_
   have o:Continuous (λ t:O=>q3 t a):=by unfold q3;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
   have l:=(((o.tendsto t₀).sub (tendsto_const_nhds (x:=q3 t₀ a))).mul_const ((g:F3) a)).norm.pow 2;simpa using l
 have d:=(Real.continuous_sqrt.tendsto 0).comp e;rw[rSZ] at d;refine d.congr λ t=>?_;dsimp only[Function.comp_apply];rw[<- c t,rSqS (nN _)]
lemma wJ {X:Type*} [MS X] {μ:Measure X}
  {t:X->O} {F:X -> L2}
  (ht:ASM t μ) (hF:ASM F μ):
  ASM (λ x=>q0 (t x) (F x)) μ:=by
 let t₀:=ht.mk t;let F₀:=hF.mk F;have ht₀:=ht.stronglyMeasurable_mk;have hF₀:=hF.stronglyMeasurable_mk;refine ⟨λ x=>q0 (t₀ x) (F₀ x),?_,?_⟩
 ·refine stronglyMeasurable_of_tendsto atTop (f:=λ n x=>q0 (ht₀.approx n x) (hF₀.approx n x)) (λ n=>((ht₀.approx n).pair (hF₀.approx n) |>.map (λ p:O × L2=>q0 p.1 p.2)).stronglyMeasurable) ?_
  rw[tendsto_pi_nhds];intro x;rw[Metric.tendsto_atTop];intro ε hε;have b:=Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε/2) (by linarith);have a:=Metric.tendsto_atTop.mp (((wy (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x)) (ε/2) (by linarith);obtain ⟨N₁,hN₁⟩:=b;obtain ⟨N₂,hN₂⟩:=a;refine ⟨max N₁ N₂,λ n hn=>?_⟩;have ha:dist (q0 (ht₀.approx n x) (hF₀.approx n x)) (q0 (ht₀.approx n x) (F₀ x))<ε/2:=by rw[dist_eq_norm,<- map_sub,(q0 _).norm_map,<- dist_eq_norm];exact hN₁ n (le_trans (lML _ _) hn)
  have hb:dist (q0 (ht₀.approx n x) (F₀ x)) (q0 (t₀ x) (F₀ x))<ε/2:=hN₂ n (le_trans (lMR _ _) hn);exact (dist_triangle _ _ _).trans_lt (by linarith)
 ·filter_upwards [ht.ae_eq_mk,hF.ae_eq_mk] with x b a
  rw[b,a]
lemma q5 {F:O -> L2} {μ:Measure O}
  (hF:ASM F μ):
  ASM (λ s=>q0 (-s) (F s)) μ:=
 wJ continuous_neg.aM hF
lemma qo {F:O -> L2} {E:Set O}
  (hF:IgO F E vl):
  IgO (λ s=>q0 (-s) (F s)) E vl:=
 hF.norm.mono' (q5 hF.aM) (oF λ s=>by rw[(q0 (-s)).norm_map])
def w7 (r:O) (v:L2):ER:=∫⁻ x,eR (‖(v:F3) x‖^r)
def z1 (r:O) (v:L2):ER:=(w7 r v)^(1/r)
lemma vd {r:O} (hr:0<r) {v:ℕ -> L2} {w:L2}
  (hlim:Tendsto v atTop (𝓝 w)):
  w7 r w≤atTop.liminf (λ n=>w7 r (v n)):=by
 by_cases htop:atTop.liminf (λ n=>w7 r (v n))=⊤
 ·rw[htop];exact le_top
 obtain ⟨b,hφ_lim,hφ_atTop⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=λ n=>w7 r (v n));have g:Tendsto (v ∘ b) atTop (𝓝 w):=hlim.comp hφ_atTop;have e:TendstoInMeasure vl (λ n=>((v (b n):L2):F3)) atTop ((w:F3)):=by refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=2) (by norm_num) (by norm_num) (λ n=>lpA _) (lpA _) ?_;have k:=tendsto_iff_norm_sub_tendsto_zero.mp g;have i:=(eOR.tendsto 0).comp k;rw[eRz] at i;refine i.congr λ n=>?_;dsimp only[Function.comp_apply];rw[lpN,eRt (Lp.eLpNorm_ne_top _)];exact eCA (Lp.coeFn_sub _ _)
 obtain ⟨a,hψ_mono,hψ_ae⟩:=e.exists_seq_tendsto_ae
 have c:w7 r w≤atTop.liminf (λ n=>w7 r (v (b (a n)))):=by
  unfold w7;have h:(λ x=>eR (‖(w:F3) x‖^r)) =ᵐ[vl] λ x=>atTop.liminf (λ n=>eR (‖(v (b (a n)):F3) x‖^r)):=by filter_upwards [hψ_ae] with x hx;have j:Continuous (λ z:Cc=>eR (‖z‖^r)):=eOR.comp (cN.rpow_const λ _=>Or.inr hr.le);exact ((j.tendsto _).comp hx).liminf_eq.symm
  rw[lCA h]
  exact lintegral_liminf_le' λ n =>
   (((lpA _).norm.mA).pow_const r).ennreal_ofReal
 have d:atTop.liminf (λ n=>w7 r (v (b (a n)))) = atTop.liminf (λ n=>w7 r (v n)):=(hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq;rw[d] at c;exact c
lemma zY {r:O} (hr:0<r) (c:ER):
  IsClosed {v:L2 | w7 r v≤c}:=by
 rw[<- isSeqClosed_iff_isClosed];intro v w hv hlim;exact (vd hr hlim).trans (Filter.liminf_le_of_frequently_le' (oF hv).frequently)
lemma wb {r:O} (hr:0<r) {X:Type*} [MS X]
  {f:X -> L2} (hf:SMs f):
  Msb (λ x=>z1 r (f x)):=by
 let _:MS L2:=borel L2;have _:BorelSpace L2:=⟨rfl⟩
 have a:Msb (w7 r):=by
  refine measurable_of_Ioi λ c=>?_
  have b:IsOpen (w7 r ⁻¹' Ioi c):=by
   have d:w7 r ⁻¹' Ioi c={v:L2 | w7 r v≤c}ᶜ:=by ext v;simp[mem_Ioi,not_le]
   rw[d];exact (zY hr c).isOpen_compl
  exact b.measurableSet
 exact (a.pow_const (1/r)).comp hf.ms
end StrichartzEstimates
section EndpointStrichartz
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
open Classical in
def q7 (f:F3):L2:=
 if h:MemLp f 2 vl then h.toLp f else 0
lemma qq {f:F3} (hf:MemLp f 2 vl):(q7 f:F3) =ᵐ[vl] f:=by simp only[q7,dif_pos hf];exact hf.coeFn_toLp
lemma vG {f g:F3} (hf:MemLp f 2 vl) (hg:MemLp g 2 vl):
  q7 (f+g)=q7 f+q7 g:=by
 apply Lp.ext;filter_upwards [qq (hf.add hg),Lp.coeFn_add (q7 f) (q7 g),qq hf,qq hg] with x h1 h2 h3 h4;rw[h1,h2,Pi.add_apply,Pi.add_apply,h3,h4]
lemma zm:q7 (0:F3)=0:=by apply Lp.ext;filter_upwards [qq (MemLp.zero (p:=2) (μ:=vl)),Lp.coeFn_zero Cc 2 (vl:Measure R3)] with x h1 h2;rw[h1,h2]
lemma zL {ι:Type*} (S:Finset ι) (f:ι->F3)
  (hf:∀ i∈S,MemLp (f i) 2 vl):
  q7 (λ x=>∑ i∈S,f i x)=∑ i∈S,q7 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using (show q7 (λ _:R3=>(0:Cc))=0 from zm)
 | insert a s ha ih =>
  have c:MemLp (f a) 2 vl:=hf a (Finset.mem_insert_self a s);have b:MemLp (λ x=>∑ i∈s,f i x) 2 vl:=memLp_finset_sum s λ i hi=>hf i (Finset.mem_insert_of_mem hi);have d:(λ x=>∑ i∈insert a s,f i x)=f a+(λ x=>∑ i∈s,f i x):=by ext x;simp[Finset.sum_insert ha]
  rw[d,vG c b,Finset.sum_insert ha,ih (λ i hi=>hf i (Finset.mem_insert_of_mem hi))]
lemma wh {f:F3} (hf:MemLp f 2 vl):
  ‖q7 f‖^2=∫ x:R3,‖f x‖^2:=by
 have a:=qq hf;have b:eLpNorm ((q7 f:L2):F3) 2 vl = (∫⁻ x:R3,eR (‖f x‖^2))^(1/2:O):=by rw[eCA a,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two]
 rw[lpN,<- ENNReal.toReal_pow,b,<- eRnc,<- eRM',
  show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
  <- eFi hf.norm.integrable_sq (oF λ _=>sN _),
  toR (iN λ _=>sN _)]
lemma qd {h:O->F3}
  (hm:Msb (uncurry h)) (h2:∀ s,MemLp (h s) 2 vl):
  SMs (λ s=>q7 (h s)):=by
 classical
 haveI:Fact ((1:ER)≤2):=⟨by norm_num⟩
 haveI:Fact ((2:ER)≠⊤):=⟨by norm_num⟩
 haveI:SecondCountableTopology L2:=MeasureTheory.Lp.SecondCountableTopology (E:=Cc) (p:=2) (μ:=(vl:Measure R3))
 let _:MS L2:=borel L2;have _:BorelSpace L2:=⟨rfl⟩
 have l:∀ v:L2,Msb (λ s=>dist (q7 (h s)) v):=by
  intro v;set v₀:F3:=(lpA v).mk (v:F3);have g:(v:F3) =ᵐ[vl] v₀:=(lpA v).ae_eq_mk;have hv₀_m:Msb v₀:=(lpA v).stronglyMeasurable_mk.ms
  have b:Msb (λ s=>‖q7 (h s)‖^2):=by
   have k:(λ s=>‖q7 (h s)‖^2)=λ s =>
     (∫⁻ x:R3,eR (‖h s x‖^2)).toReal:=by
    ext s;rw[wh (h2 s),<- eFi (h2 s).norm.integrable_sq (oF λ _=>sN _),toR (iN λ _=>sN _)]
   rw[k];refine Measurable.ennreal_toReal ?_;exact Measurable.lintegral_prod_right' (eM ((cM hm).pow_const 2))
  have e:Msb (λ s=>(⟪v,q7 (h s)⟫_ℂ).re):=by
   have k:(λ s=>(⟪v,q7 (h s)⟫_ℂ).re) = λ s=>∫ x:R3,(sR (v₀ x)*h s x).re:=by ext s;rw[L2.inner_def];have u:Integrable (λ x:R3=>⟪(v:F3) x,(q7 (h s):F3) x⟫_ℂ) vl:=L2.integrable_inner v (q7 (h s));change cReL (∫ x:R3,⟪(v:F3) x,(q7 (h s):F3) x⟫_ℂ)=_;rw[<- cReL.integral_comp_comm u];refine iCA ?_;filter_upwards [g,qq (h2 s)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mCm]
   rw[k];have a:SMs (λ p:O × R3=>(sR (v₀ p.2)*h p.1 p.2).re):=(Complex.continuous_re.ms.comp (((cCC.ms.comp (hv₀_m.comp mSnd)).mul hm))).stronglyMeasurable;exact a.integral_prod_right.ms
  have c:(λ s=>dist (q7 (h s)) v) = λ s=>√(‖q7 (h s)‖^2-2*(⟪v,q7 (h s)⟫_ℂ).re+‖v‖^2):=by
   ext s;rw[dist_eq_norm]
   have w:‖q7 (h s)-v‖^2=‖q7 (h s)‖^2-2*(⟪v,q7 (h s)⟫_ℂ).re+‖v‖^2:=by
    rw[norm_sub_sq (𝕜:=Cc),RCLike.re_eq_complex_re];have q:(⟪q7 (h s),v⟫_ℂ).re=(⟪v,q7 (h s)⟫_ℂ).re:=by rw[<- inner_conj_symm,Complex.conj_re]
    rw[q]
   rw[<- w,rSqS (nN _)]
  rw[c];exact Real.continuous_sqrt.ms.comp ((b.sub (mC.mul e)).add mC)
 have j:Msb (λ s=>q7 (h s)):=by
  refine measurable_of_isOpen λ U hU=>?_;let d:ℕ -> L2:=TopologicalSpace.denseSeq L2;have A:DenseRange d:=TopologicalSpace.denseRange_denseSeq L2;let I:Set (ℕ × ℕ):={p | Metric.ball (d p.1) ((p.2:O)+1)⁻¹ ⊆ U}
  have o:U=⋃ p:ℕ × ℕ,if p∈I then Metric.ball (d p.1) ((p.2:O)+1)⁻¹ else ∅:=by
   ext x;simp only[Set.mem_iUnion];constructor
   ·intro hx
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hU x hx;obtain ⟨m,hm⟩:=exists_nat_gt (2/r)
    have z:(2:O)/((m:O)+1)<r:=by
     rw[div_lt_iff₀ (by positivity)]
     have:2<(m:O)*r:=(div_lt_iff₀ hr).mp hm
     nlinarith
    have t:(0:O)<((m:O)+1)⁻¹:=by positivity
    obtain ⟨_,⟨n,rfl⟩,hn⟩:=Metric.mem_closure_iff.mp (A x) ((m:O)+1)⁻¹ t;refine ⟨(n,m),?_⟩
    have i:(n,m)∈I:=by
     intro y hy;apply hball;rw[mem_ball] at hy ⊢
     calc
      dist y x≤dist y (d n)+dist (d n) x:=dist_triangle _ _ _
      _=dist y (d n)+dist x (d n):=by rw[dist_comm (d n) x]
      _<((m:O)+1)⁻¹+((m:O)+1)⁻¹:=add_lt_add hy hn
      _=2/((m:O)+1):=by ring
      _<r:=z
    rw[iP i,mem_ball];exact hn
   ·rintro ⟨p,hp⟩
    by_cases hmem:p∈I
    ·rw[iP hmem] at hp;exact hmem hp
    ·rw[iNg hmem] at hp;exact False.elim hp
  rw[o,Set.preimage_iUnion];refine MeasurableSet.iUnion λ p=>?_
  by_cases hmem:p∈I
  ·rw[iP hmem]
   exact mLt (l (d p.1)) mC
  ·rw[iNg hmem];simp
 exact j.stronglyMeasurable
lemma wk {t s:O} (hts:t≠s) {u v:L2}
  (hu1:Integrable (u:F3) vl) (hv1:Integrable (v:F3) vl):
  ‖⟪q0 (-s) u,q0 (-t) v⟫_ℂ‖ ≤ (4*π*|t-s|)^(-(3/2:O))*(∫ x:R3,‖(u:F3) x‖)*(∫ x:R3,‖(v:F3) x‖):=by
 have b:t-s≠0:=sub_ne_zero.mpr hts
 have c:⟪q0 (-s) u,q0 (-t) v⟫_ℂ=⟪q0 (t-s) u,v⟫_ℂ:=by
  rw[qQ,wl,show -(-s)+-t=-(t-s) by ring,<- qQ]
 rw[c,L2.inner_def];have a:=z9 b hu1 (lpM u)
 have d:zC (t-s) (u:F3) =ᵐ[vl] (q0 (t-s) u:F3):=by
  have h:=wj (t-s) (lpM u);rw[Lp.toLp_coeFn u (lpM u)] at h;exact Filter.EventuallyEq.of_eq h
 have e:∀ᵐ x:R3 ∂vl,‖⟪(q0 (t-s) u:F3) x,(v:F3) x⟫_ℂ‖ ≤ ((4*π*|t-s|)^(-(3/2:O))*∫ y:R3,‖(u:F3) y‖)*‖(v:F3) x‖:=by filter_upwards [a,d] with x h1 h2;rw[<- h2,RCLike.inner_apply',nM,RCLike.norm_conj];exact mR h1 (nN _)
 calc
  ‖∫ x:R3,⟪(q0 (t-s) u:F3) x,(v:F3) x⟫_ℂ‖
   ≤ ∫ x:R3,‖⟪(q0 (t-s) u:F3) x,(v:F3) x⟫_ℂ‖:=nIL _
  _ ≤ ∫ x:R3,((4*π*|t-s|)^(-(3/2:O))*∫ y:R3,‖(u:F3) y‖)*‖(v:F3) x‖:=integral_mono_ae (L2.integrable_inner _ _).norm (hv1.norm.const_mul _) e
  _=(4*π*|t-s|)^(-(3/2:O))*(∫ x:R3,‖(u:F3) x‖)*(∫ x:R3,‖(v:F3) x‖):=by rw[iCM,mAs]
lemma vv (j:ℤ) {p q:O->O} (hp_m:Msb p) (hq_m:Msb q)
  (hp_nn:∀ s,0≤p s) (hq_nn:∀ t,0≤q t)
  (hp2:Integrable (λ s=>p s^2) vl) (hq2:Integrable (λ t=>q t^2) vl):
  ∫ t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t) ≤ (2:O)^j*√(∫ s,p s^2)*√(∫ t,q t^2):=by
 set D:Set (O × O):={z | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have r:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have Q:(0:O)<(2:O)^j:=by positivity
 have E:(2:O)^(j+1)-(2:O)^j=(2:O)^j:=by rw[zpow_add_one₀ (by norm_num:(2:O)≠0)];ring
 have C:∀ t:O,(vl (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))).toReal=(2:O)^j:=λ t=>by rw[Real.volume_Ioc,toR (by linarith)];linarith [E]
 have hlen':∀ s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>by rw[Real.volume_Ico,toR (by linarith)];linarith [E]
 have e:Integrable (λ z:O × O=>D.indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   exact ((hp_m.comp mSnd).pow_const 2).indicator r |>.aM)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have g:(λ t:O=>D.indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mSO,mem_Ico];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (a.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
   rw[g];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have g:(λ s:O=>∫ t:O,‖D.indicator (λ z=>p z.2^2) (t,s)‖) = λ s=>(2:O)^j*p s^2:=by
    ext s
    have k:(λ t:O=>‖D.indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,D,mSO,mem_Ico];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (a.mp h),rN (sN _)]
     ·rw[iNg h,iNg (λ h'=>h (a.mpr h')),nZ]
    rw[k,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
   rw[g];exact hp2.const_mul _
 have d:Integrable (λ z:O × O=>D.indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff (by
   exact ((hq_m.comp mFst).pow_const 2).indicator r |>.aM)]
  refine ⟨oF λ t=>?_,?_⟩
  ·have g:(λ s:O=>D.indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (a.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
   rw[g];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
  ·have g:(λ t:O=>∫ s:O,‖D.indicator (λ z=>q z.1^2) (t,s)‖) = λ t=>(2:O)^j*q t^2:=by
    ext t
    have k:(λ s:O=>‖D.indicator (λ z=>q z.1^2) (t,s)‖) = (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,D,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (a.mp h),rN (sN _)]
     ·rw[iNg h,iNg (λ h'=>h (a.mpr h')),nZ]
    rw[k,iInd mIoc,sIC,sEM,Measure.real,C t]
   rw[g];exact hq2.const_mul _
 have i:Integrable (λ z:O × O=>D.indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
  refine ((e.add d).const_mul (1/2:O)).mono' (((hp_m.comp mSnd).mul (hq_m.comp mFst)).indicator r).aM (oF λ z=>?_);dsimp only[Pi.add_apply]
  by_cases hz:z∈D
  ·rw[iM hz,iM hz,iM hz,rN (mN (hp_nn _) (hq_nn _))]
   nlinarith [sN (p z.2-q z.1)]
  ·simp[iNM hz]
 have v:∫ z:O × O,D.indicator (λ z=>p z.2^2) z ∂(vl.prod vl) = (2:O)^j*∫ s,p s^2:=by
  rw[integral_prod_symm _ e]
  have g:(λ s:O=>∫ t:O,D.indicator (λ z=>p z.2^2) (t,s)) = λ s=>(2:O)^j*p s^2:=by
   ext s
   have k:(λ t:O=>D.indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,D,mSO,mem_Ico];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (a.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
   rw[k,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
  rw[g,iCM]
 have u:∫ z:O × O,D.indicator (λ z=>q z.1^2) z ∂(vl.prod vl) = (2:O)^j*∫ t,q t^2:=by
  rw[integral_prod _ d]
  have g:(λ t:O=>∫ s:O,D.indicator (λ z=>q z.1^2) (t,s)) = λ t=>(2:O)^j*q t^2:=by
   ext t
   have k:(λ s:O=>D.indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
    ext s;simp only[indicator,D,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (a.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
   rw[k,iInd mIoc,sIC,sEM,Measure.real,C t]
  rw[g,iCM]
 have w:∫ t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t) = ∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl):=by
  rw[integral_prod _ i];congr 1;ext t;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,D,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨n,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
  ·rw[iP (a.mp h),iP h]
  ·rw[iNg (λ h'=>h (a.mpr h')),iNg h]
 rw[w]
 have o:∀ b > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl) ≤ (b/2)*((2:O)^j*∫ s,p s^2)+(1/(2*b))*((2:O)^j*∫ t,q t^2):=by
  intro b c
  calc
   ∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)
    ≤ ∫ z:O × O,((b/2)*D.indicator (λ z=>p z.2^2) z +
      (1/(2*b))*D.indicator (λ z=>q z.1^2) z) ∂(vl.prod vl):=by
     refine iMo i ((e.const_mul _).add (d.const_mul _)) λ z=>?_
     by_cases hz:z∈D
     ·rw[iM hz,iM hz,iM hz]
      have J:0≤(b*p z.2-q z.1)^2:=sN _
      have M:0≤(b*p z.2-q z.1)^2/(2*b):=div_nonneg J (by positivity)
      have L:(b/2)*p z.2^2+(1/(2*b))*q z.1^2-p z.2*q z.1 =
        (b*p z.2-q z.1)^2/(2*b):=by field_simp [c.ne'];ring
      linarith
     ·simp[iNM hz]
   _=(b/2)*((2:O)^j*∫ s,p s^2)+(1/(2*b))*((2:O)^j*∫ t,q t^2):=by
     rw[integral_add (e.const_mul _) (d.const_mul _),
      iCM,iCM,v,u]
 set A:=∫ s,p s^2;set B:=∫ t,q t^2;have P:0≤A:=iN λ _=>sN _;have N:0≤B:=iN λ _=>sN _
 by_cases hA0:A=0
 ·have F:∀ ε > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤ε:=by
   intro ε hε;set b:=(2:O)^j*B/ε+1;have c:0<b:=by positivity
   have n:=o b c;rw[hA0,mZ,mZ,zero_add] at n;refine n.trans ?_;rw[one_div_mul_eq_div,div_le_iff₀ (by positivity:0<2*b)]
   have:(2:O)^j*B<ε*b:=by
    dsimp only[b]
    have:ε*((2:O)^j*B/ε+1)=(2:O)^j*B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have K:∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤0:=by
   by_contra hgt;push_neg at hgt
   linarith [F _ (half_pos hgt)]
  rw[hA0,rSZ,mZ,zero_mul];exact K
 ·by_cases hB0:B=0
  ·have F:∀ ε > (0:O),∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤ε:=by
    intro ε hε;set b:=ε/((2:O)^j*A+1);have c:0<b:=by positivity
    have n:=o b c;rw[hB0,mZ,mZ,add_zero] at n;refine n.trans ?_
    have:b*((2:O)^j*A)≤ε:=by dsimp only[b];rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)];nlinarith
    linarith
   have K:∫ z:O × O,D.indicator (λ z=>p z.2*q z.1) z ∂(vl.prod vl)≤0:=by
    by_contra hgt;push_neg at hgt
    linarith [F _ (half_pos hgt)]
   rw[hB0,rSZ,mZ];exact K
  ·have m:0<A:=lt_of_le_of_ne P (Ne.symm hA0)
   have l:0<B:=lt_of_le_of_ne N (Ne.symm hB0);set b:=√B/√A;have c:0<b:=div_pos (Real.sqrt_pos.mpr l) (Real.sqrt_pos.mpr m);refine (o b c).trans_eq ?_;have H:√A*√A=A:=Real.mul_self_sqrt P;have G:√B*√B=B:=Real.mul_self_sqrt N;have y:√A≠0:=(Real.sqrt_pos.mpr m).ne';have x:√B≠0:=(Real.sqrt_pos.mpr l).ne';dsimp only[b];field_simp [y,x];nlinarith [H,G]
def Tj (j:ℤ) (P Q:O -> L2):Cc:=∫ t:O,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ
lemma vy (j:ℤ) {P Q:O -> L2}
  (hP_int:Integrable P vl) (hQ_int:Integrable Q vl)
  (hP1:∀ s,Integrable ((P s:L2):F3) vl)
  (hQ1:∀ t,Integrable ((Q t:L2):F3) vl)
  (hP1_L2:Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^2) vl)
  (hQ1_L2:Integrable (λ t=>(∫ x:R3,‖(Q t:F3) x‖)^2) vl):
  ‖Tj j P Q‖≤(4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2) *√(∫ s,(∫ x:R3,‖(P s:F3) x‖)^2) *√(∫ t,(∫ x:R3,‖(Q t:F3) x‖)^2):=by
 let P₀:=hP_int.aM.mk P;let Q₀:=hQ_int.aM.mk Q;have hP₀_sm:SMs P₀:=hP_int.aM.stronglyMeasurable_mk;have hQ₀_sm:SMs Q₀:=hQ_int.aM.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aM.ae_eq_mk;have hQ₀_ae:Q =ᵐ[vl] Q₀:=hQ_int.aM.ae_eq_mk;let p:O->O:=λ s=>(z1 1 (P₀ s)).toReal;let q:O->O:=λ t=>(z1 1 (Q₀ t)).toReal;have v:Msb p:=(wb one_pos hP₀_sm).ennreal_toReal;have C:Msb q:=(wb one_pos hQ₀_sm).ennreal_toReal;have k:∀ᵐ s,p s=∫ x:R3,‖(P s:F3) x‖:=by filter_upwards [hP₀_ae] with s hs;dsimp only[p];rw[<- hs];unfold z1 w7;simp only[div_one,eR1',rP1];rw[<- eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have i:∀ᵐ t,q t=∫ x:R3,‖(Q t:F3) x‖:=by filter_upwards [hQ₀_ae] with t ht;dsimp only[q];rw[<- ht];unfold z1 w7;simp only[div_one,eR1',rP1];rw[<- eFi (hQ1 t).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
 have M:Integrable (λ s=>p s^2) vl:=hP1_L2.congr (k.mono λ s hs=>by dsimp only;rw[hs]);have N:Integrable (λ t=>q t^2) vl:=hQ1_L2.congr (i.mono λ t ht=>by dsimp only;rw[ht]);have n:(0:O)<(2:O)^j:=by positivity
 have U:∀ t s:O,s∈Ioc (t-(2:O)^(j+1)) (t-(2:O)^j) -> ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *((∫ x:R3,‖(P s:F3) x‖)*(∫ x:R3,‖(Q t:F3) x‖)):=by
  intro t s hs;have u:(2:O)^j≤t-s:=by linarith [hs.2]
  have g:0<t-s:=lt_of_lt_of_le n u;have H:t≠s:=sub_ne_zero.mp g.ne';have G:=wk H (hP1 s) (hQ1 t);have T:|t-s|=t-s:=aOP g;rw[T] at G
  have F:(4*π*(t-s))^(-(3/2:O)) ≤ (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2):=by
   rw[mul_rpow (by positivity) g.le];refine mL ?_ (by positivity)
   calc
    (t-s)^(-(3/2:O))≤((2:O)^j)^(-(3/2:O)):=rpow_le_rpow_of_nonpos n u (by norm_num)
    _=(2:O)^(-(3:O)*(j:O)/2):=by rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
  refine G.trans ?_;rw[mAs];exact mR F (mN (iN λ _=>nN _) (iN λ _=>nN _))
 have e:∀ t:O,IgO (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ t=>by
  have o:ASM (λ s=>⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) (vl.restrict (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))):=(q5 hP_int.aM.restrict).inner aestronglyMeasurable_const;refine ((hP_int.norm.const_mul ‖Q t‖).integrableOn).mono' o (oF λ s=>?_)
  calc
   ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
   _=‖Q t‖*‖P s‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mCm]
 have c:∀ t:O,IgO (λ s=>p s*q t) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ t=>by
  have K:IgO p (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=by
   have G:IgO (λ s=>(1:O)+p s^2) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=(iOC (hs:=measure_Ioc_lt_top.ne)).add M.integrableOn
   exact G.mono' v.aM (oF λ s=>by
    rw[rN eTnn];nlinarith [sN (p s-1)])
  exact K.mul_const (q t)
 have d:Integrable (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t) vl:=by
  have m:MsS {z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have R:∀ t:O,(vl (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))).toReal=(2:O)^j:=λ t=>by rw[Real.volume_Ioc,toR (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have hlen':∀ s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>by rw[Real.volume_Ico,toR (by rw[zpow_add_one₀ (by norm_num)];linarith)];rw[zpow_add_one₀ (by norm_num)];ring
  have E:Integrable (λ z:O × O =>
    ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff' (by
   have o:Msb (λ z:O × O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z):=((v.comp mSnd).pow_const 2).indicator m
   exact o.aM)]
   refine ⟨oF λ s=>?_,?_⟩
   ·have r:(λ t:O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mSO,mem_Ico];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (a.mp h)]
     ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
    rw[r];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
   ·have r:(λ s:O=>∫ t:O,‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:O)^j*p s^2:=by
     ext s
     have L:(λ t:O=>‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
      ext t;simp only[indicator,mSO,mem_Ico];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
      ·rw[iP h,iP (a.mp h),rN (sN _)]
      ·rw[iNg h,iNg (λ h'=>h (a.mpr h')),nZ]
     rw[L,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
    rw[r];exact M.const_mul _
  have D:Integrable (λ z:O × O =>
    ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) z) (vl.prod vl):=by
   rw[integrable_prod_iff (by
   have o:Msb (λ z:O × O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) z):=((C.comp mFst).pow_const 2).indicator m
   exact o.aM)]
   refine ⟨oF λ t=>?_,?_⟩
   ·have r:(λ s:O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)) = (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
     ext s;simp only[indicator,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (a.mp h)]
     ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
    rw[r];exact (iiIff mIoc).mpr (iOC (hs:=measure_Ioc_lt_top.ne))
   ·have r:(λ t:O=>∫ s:O,‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖)=λ t=>(2:O)^j*q t^2:=by
     ext t
     have L:(λ s:O=>‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>q z.1^2) (t,s)‖) = (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)).indicator (λ _=>q t^2):=by
      ext s;simp only[indicator,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
      by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
      ·rw[iP h,iP (a.mp h),rN (sN _)]
      ·rw[iNg h,iNg (λ h'=>h (a.mpr h')),nZ]
     rw[L,iInd mIoc,sIC,sEM,Measure.real,R t]
    rw[r];exact N.const_mul _
  have A:Integrable (λ z:O × O =>
    ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2*q z.1) z) (vl.prod vl):=by
   refine ((E.add D).const_mul (1/2:O)).mono' (((v.comp mSnd).mul (C.comp mFst)).indicator m).aM (oF λ z=>?_);dsimp only[Pi.add_apply]
   by_cases hz:z∈({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:Set (O × O))
   ·rw[iM hz,iM hz,iM hz,rN (mN eTnn eTnn)]
    nlinarith [sN (p z.2-q z.1)]
   ·simp[iNM hz]
  refine A.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
  ·rw[iP h,iP (a.mp h)]
  ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
 have b:Integrable (λ t=>‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) vl:=by
  have y:ASM (λ z:O × O =>
    ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have m:MsS {z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);refine (AEStronglyMeasurable.inner ?_ ?_).indicator m
   ·exact (q5 hP_int.aM).comp_snd
   ·exact (q5 hQ_int.aM).comp_fst
  have o:ASM (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) vl:=by
   refine y.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,mSO,mem_Ioc];have a:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨G,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
   ·rw[iP h,iP (a.mp h)]
   ·rw[iNg h,iNg (λ h'=>h (a.mpr h'))]
  have l:∀ᵐ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=by
   filter_upwards [i] with t hqt
   calc
    ‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
      ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
      ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
    _ ≤ ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
      ((4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2))*(p s*q t):=by
     refine integral_mono_ae (e t).norm ((c t).const_mul _) ?_
     filter_upwards [aRM mIoc,ae_restrict_of_ae k] with s hs hps
     rw[hps,hqt];exact U t s hs
    _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
      ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iCM _ _
  exact (d.const_mul _).mono' o.norm (l.mono λ t ht=>by
   rwa [rN (nN _)])
 have l:∀ᵐ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=by
  filter_upwards [i] with t hqt
  calc
   ‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
     ‖⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
   _ ≤ ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
     ((4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2))*(p s*q t):=by
    refine integral_mono_ae (e t).norm ((c t).const_mul _) ?_
    filter_upwards [aRM mIoc,ae_restrict_of_ae k] with s hs hps
    rw[hps,hqt];exact U t s hs
   _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
     ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=iCM _ _
 have J:=vv j v C (λ _=>eTnn) (λ _=>eTnn) M N;have B:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:F3) x‖)^2:=iCA (k.mono λ s hs=>by dsimp only;rw[hs]);have w:∫ t,q t^2=∫ t,(∫ x:R3,‖(Q t:F3) x‖)^2:=iCA (i.mono λ t ht=>by dsimp only;rw[ht])
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _ ≤ ∫ t,(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
     ∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=
    integral_mono_ae b (d.const_mul _) l
  _=(4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
     ∫ t,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s*q t:=
    iCM _ _
  _ ≤ (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
     ((2:O)^j*√(∫ s,p s^2)*√(∫ t,q t^2)):=
    mL J (by positivity)
  _=(4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2) *
     √(∫ s,(∫ x:R3,‖(P s:F3) x‖)^2) *
     √(∫ t,(∫ x:R3,‖(Q t:F3) x‖)^2):=by
    rw[B,w]
    have S:(2:O)^(-(3:O)*(j:O)/2)*(2:O)^j=(2:O)^(-(j:O)/2):=by
     rw[<- rpow_intCast (2:O) j,<- rpow_add (by norm_num:(0:O)<2)]
     congr 1;ring
    calc
     (4*π)^(-(3/2:O))*(2:O)^(-(3:O)*(j:O)/2) *
       ((2:O)^j*√(∫ s,(∫ x:R3,‖(P s:F3) x‖)^2) *
        √(∫ t,(∫ x:R3,‖(Q t:F3) x‖)^2))
      = (4*π)^(-(3/2:O))*((2:O)^(-(3:O)*(j:O)/2)*(2:O)^j) *
       √(∫ s,(∫ x:R3,‖(P s:F3) x‖)^2) *
       √(∫ t,(∫ x:R3,‖(Q t:F3) x‖)^2):=by ring
     _=_:=by rw[S]
lemma z6 {a b:O->O}
  (ha_m:ASM a vl) (hb_m:ASM b vl)
  (ha_nn:∀ t,0≤a t) (hb_nn:∀ t,0≤b t)
  (ha2:Integrable (λ t=>a t^2) vl) (hb2:Integrable (λ t=>b t^2) vl):
  ∫ t,a t*b t≤√(∫ t,a t^2)*√(∫ t,b t^2):=by
 have n:Integrable (λ t=>a t*b t) vl:=by refine ((ha2.add hb2).const_mul (1/2:O)).mono' (ha_m.mul hb_m) (oF λ t=>?_);dsimp only[Pi.add_apply];rw[rN (mN (ha_nn t) (hb_nn t))];nlinarith [sN (a t-b t)]
 set A:=∫ t,a t^2;set B:=∫ t,b t^2;have r:0≤A:=iN λ _=>sN _;have q:0≤B:=iN λ _=>sN _
 have g:∀ c > (0:O),∫ t,a t*b t≤(c/2)*A+(1/(2*c))*B:=λ c hlam_pos=>by
  calc
   ∫ t,a t*b t
    ≤ ∫ t,((c/2)*a t^2+(1/(2*c))*b t^2):=by
     refine iMo n ((ha2.const_mul _).add (hb2.const_mul _)) λ t=>?_
     have s:0≤(c*a t-b t)^2/(2*c):=div_nonneg (sN _) (by positivity)
     have p:(c/2)*a t^2+(1/(2*c))*b t^2-a t*b t =
       (c*a t-b t)^2/(2*c):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(c/2)*A+(1/(2*c))*B:=by rw[integral_add (ha2.const_mul _) (hb2.const_mul _),iCM,iCM]
 by_cases hA0:A=0
 ·have j:∀ ε > (0:O),∫ t,a t*b t≤ε:=λ ε hε=>by
   set c:=B/ε+1;have m:=g c (by positivity);rw[hA0,mZ,zero_add] at m;refine m.trans ?_;rw[one_div_mul_eq_div,div_le_iff₀ (by positivity:0<2*c)]
   have:B<ε*c:=by
    dsimp only[c];have:ε*(B/ε+1)=B+ε:=by field_simp [hε.ne']
    linarith
   nlinarith
  have o:∫ t,a t*b t≤0:=by by_contra hgt;push_neg at hgt;linarith [j _ (half_pos hgt)]
  rw[hA0,rSZ,zero_mul];exact o
 ·by_cases hB0:B=0
  ·have j:∀ ε > (0:O),∫ t,a t*b t≤ε:=λ ε hε=>by
    set c:=ε/(A+1);have m:=g c (by positivity);rw[hB0,mZ,add_zero] at m;refine m.trans ?_
    have:c*A≤ε:=by dsimp only[c];rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)];nlinarith
    linarith
   have o:∫ t,a t*b t≤0:=by by_contra hgt;push_neg at hgt;linarith [j _ (half_pos hgt)]
   rw[hB0,rSZ,mZ];exact o
  ·have e:0<A:=lt_of_le_of_ne r (Ne.symm hA0)
   have d:0<B:=lt_of_le_of_ne q (Ne.symm hB0);set c:=√B/√A;refine (g c (div_pos (Real.sqrt_pos.mpr d) (Real.sqrt_pos.mpr e))).trans_eq ?_;have l:=Real.mul_self_sqrt r;have k:=Real.mul_self_sqrt q;have i:√A≠0:=(Real.sqrt_pos.mpr e).ne';have h:√B≠0:=(Real.sqrt_pos.mpr d).ne';dsimp only[c];field_simp [i,h];nlinarith [l,k]
lemma z5 {E:Set O} {L s:O} (hL:0<L)
  (hEsub:∀ r∈E,|r-s|≤L):
  ∫⁻ r in E,eR (|r-s|^(-(1/2:O)))≤eR (4*L^(1/2:O)):=by
 have p:E ⊆ Icc (s-L) (s+L):=λ r hr=>by
  have h:=abs_le.mp (hEsub r hr);exact ⟨by linarith,by linarith⟩
 have n:=lintegral_mono_set (μ:=vl) (f:=λ r:O=>eR (|r-s|^(-(1/2:O)))) p;refine n.trans ?_;have a:IntervalIntegrable (λ u:O=>u^(-(1/2:O))) vl 0 L:=intervalIntegral.intervalIntegrable_rpow' (by norm_num:-(1:O) < -(1/2:O));have i:IgO (λ u:O=>u^(-(1/2:O))) (Ioc 0 L) vl:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp a;have d:∫ u in Ioc 0 L,u^(-(1/2:O))=2*L^(1/2:O):=by rw[<- iIOL hL.le,integral_rpow (Or.inl (by norm_num:-(1:O) < -(1/2:O)))];norm_num [rZR (by norm_num:(1/2:O)≠0)];ring
 let b:O->O:=(Ioc 0 L).indicator (λ u:O=>u^(-(1/2:O)));have o:Integrable b vl:=(iiIff mIoc).mpr i;have q:Integrable (λ u:O=>b (-u)) vl:=o.comp_neg;have g:Integrable (λ u:O=>b u+b (-u)) vl:=o.add q;have e:∫ u:O,(b u+b (-u))=4*L^(1/2:O):=by rw[integral_add o q,integral_neg_eq_self b vl,iInd mIoc,d];ring
 have l:Integrable (λ r:O=>b (r-s)+b (-(r-s))) vl:=g.comp_sub_right s;have k:∫ r:O,(b (r-s)+b (-(r-s)))=4*L^(1/2:O):=by rw[integral_sub_right_eq_self (λ u=>b u+b (-u)) s,e]
 have c:(λ r:O=>(Icc (s-L) (s+L)).indicator (λ r=>|r-s|^(-(1/2:O))) r) =ᵐ[vl] λ r:O=>b (r-s)+b (-(r-s)):=by
  have w:∀ᵐ r:O ∂vl,r≠s:=measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s);filter_upwards [w] with r hrs
  by_cases hmem:r∈Icc (s-L) (s+L)
  ·rw[iM hmem]
   rcases lt_or_gt_of_ne hrs with hlt | hgt
   ·have v:r-s∉Ioc 0 L:=λ h=>not_lt.mpr h.1.le (sub_neg.mpr hlt)
    have t:-(r-s)∈Ioc 0 L:=⟨by linarith,by linarith [hmem.1]⟩;simp only[b,iNM v,iM t,zero_add];rw[abs_of_neg (sub_neg.mpr hlt)]
   ·have v:r-s∈Ioc 0 L:=⟨sub_pos.mpr hgt,by linarith [hmem.2]⟩
    have t:-(r-s)∉Ioc 0 L:=λ h=>by linarith [h.1]
    simp only[b,iM v,iNM t,add_zero];rw[aOP (sub_pos.mpr hgt)]
  ·rw[iNM hmem]
   have v:r-s∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.1,hL],by linarith [h.2]⟩;have t:-(r-s)∉Ioc 0 L:=λ h=>hmem ⟨by linarith [h.2],by linarith [h.1,hL]⟩;simp only[b,iNM v,iNM t,add_zero]
 have m:IgO (λ r:O=>|r-s|^(-(1/2:O))) (Icc (s-L) (s+L)) vl:=(iiIff mIcc).mp (l.congr c.symm);have j:∫ r in Icc (s-L) (s+L),|r-s|^(-(1/2:O))=4*L^(1/2:O):=by rw[<- iInd mIcc,iCA c,k]
 rw[<- j,eFi m (oF λ _=>rNN (abs_nonneg _) _)]
lemma zq {E:Set O} (hEm:MsS E) {L:O} (hL:0<L)
  (hEdiam:∀ s∈E,∀ r∈E,|r-s|≤L)
  {P:O -> L2} (hP_int:IgO P E vl)
  (hP1:∀ s∈E,Integrable (P s:F3) vl)
  {p:O->O} (hp_m:Msb p) (hp_nn:∀ s,0≤p s)
  (hp_ae:∀ᵐ s ∂(vl.restrict E),p s^2=(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O))
  (hp2_int:IgO (λ s=>p s^2) E vl):
  ‖∫ s in E,q0 (-s) (P s)‖ ≤ 2*(4*π)^(-(1/4:O))*L^(1/4:O)*√(∫ s in E,p s^2):=by
 set v:L2:=∫ s in E,q0 (-s) (P s);have k:IgO (λ s=>q0 (-s) (P s)) E vl:=qo hP_int
 have j:⟪v,v⟫_ℂ=∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ:=by
  let X:L2 →L[O] Cc:=
   {toLinearMap:=
     {toFun:=λ w=>⟪w,v⟫_ℂ
      map_add':=λ w1 w2=>inner_add_left w1 w2 v
      map_smul':=λ r w=>by
       simp only[RingHom.id_apply];change ⟪(r:Cc) • w,v⟫_ℂ=(r:Cc)*⟪w,v⟫_ℂ
       rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  have S:⟪v,v⟫_ℂ=∫ s in E,⟪q0 (-s) (P s),v⟫_ℂ:=(X.integral_comp_comm k).symm;rw[S];refine sICF hEm λ s _=>?_;exact ((innerSL Cc (q0 (-s) (P s))).integral_comp_comm k).symm
 have e:‖v‖^2=‖⟪v,v⟫_ℂ‖:=by rw[inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (nN v)]
 have a:Integrable (λ z:O × O=>‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖) ((vl.restrict E).prod (vl.restrict E)):=by
  have H:ASM (λ z:O × O=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ) ((vl.restrict E).prod (vl.restrict E)):=AEStronglyMeasurable.inner (q5 hP_int.aM).comp_fst (q5 hP_int.aM).comp_snd
  exact (hP_int.norm.mul_prod hP_int.norm).mono' H.norm (oF λ z=>by
   rw[rN (nN _)]
   calc
    ‖⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ‖
     ≤ ‖q0 (-z.1) (P z.1)‖*‖q0 (-z.2) (P z.2)‖:=nILN _ _
    _=‖P z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map])
 have h:‖v‖^2≤∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
  rw[e,j]
  calc
   ‖∫ s in E,∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
    ≤ ∫ s in E,‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=nIL _
   _ ≤ ∫ s in E,∫ r in E,‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by
     have S:IgO (λ s=>‖∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖) E vl:=by
      have H:ASM (λ s=>∫ r in E,⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ) (vl.restrict E):=by
       have W:ASM (λ z:O × O=>⟪q0 (-z.1) (P z.1),q0 (-z.2) (P z.2)⟫_ℂ)
         ((vl.restrict E).prod (vl.restrict E)):=
        AEStronglyMeasurable.inner
         (q5 hP_int.aM).comp_fst
         (q5 hP_int.aM).comp_snd
       exact W.integral_prod_right'
      exact a.integral_prod_left.mono' H.norm (oF λ s=>by
       rw[rN (nN _)];exact nIL _)
     exact iMo S a.integral_prod_left λ s=>nIL _
 have b:eR (‖v‖^2) ≤ ∫⁻ s in E,∫⁻ r in E,eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖:=by refine (eRl h).trans ?_;rw[eFi a.integral_prod_left (oF λ s=>iN λ _=>nN _)];refine lintegral_mono_ae ?_;filter_upwards [a.prod_right_ae] with s hs;rw[eFi hs (oF λ _=>nN _)]
 have i:∀ᵐ s ∂(vl.restrict E),∀ᵐ r ∂(vl.restrict E),eR ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ eR ((4*π)^(-(1/2:O))/2) *(eR (|r-s|^(-(1/2:O))*p s^2) +eR (|r-s|^(-(1/2:O))*p r^2)):=by
  filter_upwards [aRM hEm,hp_ae] with s hs hps;have C:∀ᵐ r ∂(vl.restrict E),r≠s:=ae_restrict_of_ae (measure_mono_null (λ r hr=>by simpa using hr) (measure_singleton s));filter_upwards [aRM hEm,hp_ae,C] with r hr hpr hrs
  have U:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖≤‖P s‖*‖P r‖:=by
   calc
    ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖
     ≤ ‖q0 (-s) (P s)‖*‖q0 (-r) (P r)‖:=nILN _ _
    _=‖P s‖*‖P r‖:=by rw[(q0 _).norm_map,(q0 _).norm_map]
  have V:=wk hrs (hP1 s hs) (hP1 r hr);have F:=rLP (nN _) V (by norm_num:(0:O)≤1/3);have D:=rLP (nN _) U (by norm_num:(0:O)≤2/3);have q:0 < |r-s|:=abs_pos.mpr (sub_ne_zero.mpr hrs);have c:0≤∫ x:R3,‖(P s:F3) x‖:=iN λ _=>nN _;have d:0≤∫ x:R3,‖(P r:F3) x‖:=iN λ _=>nN _
  have K:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ (4*π)^(-(1/2:O))*|r-s|^(-(1/2:O))*(p s*p r):=by
   have J:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ = ‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^r3 *‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖^(2/3:O):=by
    by_cases h0:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖=0
    ·rw[h0,rZR (by norm_num),zero_mul]
    ·rw[<- rpow_add (lt_of_le_of_ne (nN _) (Ne.symm h0))];norm_num
   rw[J];have Q:=mul_le_mul F D (rNN (nN _) _) (by positivity);refine Q.trans_eq ?_
   have A:(∫ x:R3,‖(P s:F3) x‖)^r3*‖P s‖^(2/3:O)=p s:=by
    have G:((∫ x:R3,‖(P s:F3) x‖)^(1/3:O)*‖P s‖^(2/3:O))^2=p s^2:=by rw[hps,mP,<- rpow_natCast _ 2,<- rpow_mul c,<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
    nlinarith only [G,hp_nn s,mN (rNN c (1/3:O)) (rNN (nN (P s)) (2/3:O))]
   have B:(∫ x:R3,‖(P r:F3) x‖)^r3*‖P r‖^(2/3:O)=p r:=by
    have G:((∫ x:R3,‖(P r:F3) x‖)^(1/3:O)*‖P r‖^(2/3:O))^2=p r^2:=by rw[hpr,mP,<- rpow_natCast _ 2,<- rpow_mul d,<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
    nlinarith only [G,hp_nn r,mN (rNN d (1/3:O)) (rNN (nN (P r)) (2/3:O))]
   have R:((4*π*|r-s|)^(-(3/2:O)))^r3 = (4*π)^(-(1/2:O))*|r-s|^(-(1/2:O)):=by
    rw[<- rpow_mul (by positivity),show -(3/2:O)*(1/3:O)=-(1/2:O) by norm_num,mul_rpow (by positivity) q.le]
   rw[mul_rpow (by positivity) d,mul_rpow (by positivity) c,R,mul_rpow (nN _) (nN _)];rw[<- A,<- B];ring
  have M:p s*p r≤(p s^2+p r^2)/2:=by nlinarith only [sN (p s-p r)]
  have N:‖⟪q0 (-s) (P s),q0 (-r) (P r)⟫_ℂ‖ ≤ ((4*π)^(-(1/2:O))/2)*(|r-s|^(-(1/2:O))*p s^2+|r-s|^(-(1/2:O))*p r^2):=by
   calc
    _ ≤ (4*π)^(-(1/2:O))*|r-s|^(-(1/2:O))*((p s^2+p r^2)/2):=K.trans (mL M (by positivity))
    _=_:=by ring
  refine (eRl N).trans_eq ?_;rw[eRm,eRa]
 have t:∀ (f:O × O->O),Msb f -> AEMeasurable (λ z:O × O=>eR (|z.2-z.1|^(-(1/2:O))*f z^2)) ((vl.restrict E).prod (vl.restrict E)):=λ f hf =>
  eOR.ms.comp_aemeasurable ((((continuous_abs.ms.comp (mSnd.sub mFst)).pow_const _).mul (hf.pow_const 2)).mA)
 have l:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2) ≤ eR (4*L^(1/2:O))*eR (∫ s in E,p s^2):=by
  have y:∀ s:O,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2) = eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:O))):=λ s=>by
   rw[<- lCM _ _ eNt];refine lC λ r=>by rw[mCm,eRm]
  simp_rw [y]
  calc
   ∫⁻ s in E,eR (p s^2)*∫⁻ r in E,eR (|r-s|^(-(1/2:O)))
    ≤ ∫⁻ s in E,eR (p s^2)*eR (4*L^(1/2:O)):=sLM hEm λ s hs=>mM' lR (z5 hL (hEdiam s hs))
   _=eR (4*L^(1/2:O))*∫⁻ s in E,eR (p s^2):=by
     rw[<- lCM _ _ eNt]
     refine lC λ s=>mCm _ _
   _=eR (4*L^(1/2:O))*eR (∫ s in E,p s^2):=by rw[eFi hp2_int (oF λ _=>sN _)]
 have g:∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2) = ∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2):=by rw[lSwp (t (λ z=>p z.2) (hp_m.comp mSnd))];refine lC λ s=>lC λ r=>?_;rw[abs_sub_comm]
 have u:eR (‖v‖^2) ≤ eR (4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2):=by
  calc
   eR (‖v‖^2)
    ≤ ∫⁻ s in E,∫⁻ r in E,eR ((4*π)^(-(1/2:O))/2) *
      (eR (|r-s|^(-(1/2:O))*p s^2) +
      eR (|r-s|^(-(1/2:O))*p r^2)):=
     b.trans (lintegral_mono_ae (i.mono λ s hs=>lintegral_mono_ae hs))
   _=eR ((4*π)^(-(1/2:O))/2) *
      ((∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)) +
      (∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2))):=by
     have S:∀ s,∫⁻ r in E,eR ((4*π)^(-(1/2:O))/2) *
       (eR (|r-s|^(-(1/2:O))*p s^2) +
       eR (|r-s|^(-(1/2:O))*p r^2)) =
       eR ((4*π)^(-(1/2:O))/2) *
       ((∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)) +
       (∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p r^2))):=λ s=>by
      have T:Msb (λ r:O=>eR (|r-s|^(-(1/2:O))*p s^2)):=
       eOR.ms.comp
        (((continuous_abs.ms.comp (mId.sub mC)).pow_const _).mul mC)
      rw[lCM _ _ eNt,lintegral_add_left' T.mA]
     simp_rw [S]
     rw[lCM _ _ eNt,
      lintegral_add_left' (Measurable.lintegral_prod_right' (f:=λ z:O × O =>
       eR (|z.2-z.1|^(-(1/2:O))*p z.1^2))
       (eOR.ms.comp
        (((continuous_abs.ms.comp (mSnd.sub mFst)).pow_const _).mul
         ((hp_m.comp mFst).pow_const 2)))).mA]
   _=eR ((4*π)^(-(1/2:O))/2) *
      (2*∫⁻ s in E,∫⁻ r in E,eR (|r-s|^(-(1/2:O))*p s^2)):=by
     rw[g,two_mul]
   _ ≤ eR ((4*π)^(-(1/2:O))/2) *
      (2*(eR (4*L^(1/2:O))*eR (∫ s in E,p s^2))):=
     mM' lR (mM' lR l)
   _=eR (4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2):=by
     have n:0≤∫ s in E,p s^2:=iN λ _=>sN _
     rw[show (2:ER)=eR 2 by norm_num,
      <- eRm,<- eRm,
      <- eRm]
     congr 1;ring
 have m:‖v‖^2≤4*(4*π)^(-(1/2:O))*L^(1/2:O)*∫ s in E,p s^2:=(eRle (mN (by positivity) (iN λ _=>sN _))).mp u;have o:=rSqL m;rw[rSqS (nN v)] at o;refine o.trans_eq ?_;have n:0≤∫ s in E,p s^2:=iN λ _=>sN _
 rw[rSqM (by positivity),rSqM (by positivity),rSqM (by norm_num),
  show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS (by norm_num)],
  Real.sqrt_eq_rpow ((4*π)^(-(1/2:O))),<- rpow_mul (by positivity),
  show -(1/2:O)*(1/2:O)=-(1/4:O) by norm_num,
  Real.sqrt_eq_rpow (L^(1/2:O)),<- rpow_mul hL.le,
  show (1/2:O)*(1/2:O)=1/4 by norm_num]
lemma zM:
  ∃ C > (0:O),∀ (j:ℤ) (P Q:O -> L2),Integrable P vl->Integrable Q vl -> (∀ s,Integrable (P s:F3) vl) -> Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl -> Integrable (λ t=>‖Q t‖^2) vl -> ‖Tj j P Q‖≤C*(2:O)^(3*(j:O)/4) *√(∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) *√(∫ t,‖Q t‖^2):=by
 set l:O:=2*(4*π)^(-(1/4:O));have A:0<l:=by positivity
 refine ⟨l,A,λ j P Q hP_int hQ_int hP1 hP12_L2 hQ2_L2=>?_⟩;let P₀:=hP_int.aM.mk P;have hP₀_sm:SMs P₀:=hP_int.aM.stronglyMeasurable_mk;have hP₀_ae:P =ᵐ[vl] P₀:=hP_int.aM.ae_eq_mk;let p:O->O:=λ s=>(z1 1 (P₀ s)).toReal^r3*‖P₀ s‖^(2/3:O);have J:Msb p:=((wb one_pos hP₀_sm).ennreal_toReal.pow_const _).mul (hP₀_sm.norm.ms.pow_const _);have S:∀ s,0≤p s:=λ s=>mN (rNN eTnn _) (rNN (nN _) _)
 have c:∀ᵐ s,p s^2=(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O):=by
  filter_upwards [hP₀_ae] with s hs;dsimp only[p];rw[<- hs];have Z:(z1 1 (P s)).toReal=∫ x:R3,‖(P s:F3) x‖:=by unfold z1 w7;simp only[div_one,rpow_one,eR1'];rw[<- eFi (hP1 s).norm (oF λ _=>nN _),toR (iN λ _=>nN _)]
  rw[Z,mP,<- rpow_natCast _ 2,<- rpow_mul (iN λ _=>nN _),<- rpow_natCast _ 2,<- rpow_mul (nN _)];norm_num
 have m:Integrable (λ s=>p s^2) vl:=hP12_L2.congr (c.mono λ s hs=>hs.symm);have o:(0:O)<(2:O)^j:=by positivity
 have D:(2:O)^(j+1)-(2:O)^j=(2:O)^j:=by rw[zpow_add_one₀ (by norm_num:(2:O)≠0)];ring
 let a:O->O:=λ t=>√(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),p s^2);have K:MsS {z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC);have hlen':∀ s:O,(vl (Ico (s+(2:O)^j) (s+(2:O)^(j+1)))).toReal=(2:O)^j:=λ s=>by rw[Real.volume_Ico,toR (by linarith)];linarith [D]
 have d:Integrable (λ z:O × O =>
   ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z) (vl.prod vl):=by
  rw[integrable_prod_iff' (by
   have M:Msb (λ z:O × O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z):=((J.comp mSnd).pow_const 2).indicator K
   exact M.aM)]
  refine ⟨oF λ s=>?_,?_⟩
  ·have q:(λ t:O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mSO,mem_Ico];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (b.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (b.mpr h'))]
   rw[q];exact (iiIff measurableSet_Ico).mpr (iOC (hs:=measure_Ico_lt_top.ne))
  ·have q:(λ s:O=>∫ t:O,‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖)=λ s=>(2:O)^j*p s^2:=by
    ext s
    have R:(λ t:O=>‖({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)‖) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
     ext t;simp only[indicator,mSO,mem_Ico];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
     by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
     ·rw[iP h,iP (b.mp h),rN (sN _)]
     ·rw[iNg h,iNg (λ h'=>h (b.mpr h')),nZ]
    rw[R,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
   rw[q];exact m.const_mul _
 have k:Integrable (λ t=>a t^2) vl:=by
  refine d.integral_prod_left.congr (oF λ t=>?_);dsimp only[a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),<- iInd mIoc];congr 1;ext s;simp only[indicator,mSO,mem_Ioc];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
  by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
  ·rw[iP h,iP (b.mp h)]
  ·rw[iNg h,iNg (λ h'=>h (b.mpr h'))]
 have B:ASM a vl:=by
  have q:a=λ t=>√(a t^2):=by ext t;exact (rSqS (rSqN _)).symm
  rw[q];exact Real.continuous_sqrt.comp_aestronglyMeasurable k.aM
 have F:∫ t,a t^2=(2:O)^j*∫ s,p s^2:=by
  have V:∫ t,a t^2=∫ z:O × O,({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) z ∂(vl.prod vl):=by
   rw[integral_prod _ d];congr 1;ext t;dsimp only[a];rw[Real.sq_sqrt (sIN mIoc λ _ _=>sN _),<- iInd mIoc];congr 1;ext s;simp only[indicator,mSO,mem_Ioc];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
   ·rw[iP (b.mp h),iP h]
   ·rw[iNg (λ h'=>h (b.mpr h')),iNg h]
  rw[V,integral_prod_symm _ d]
  have q:(λ s:O=>∫ t:O,({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s))=λ s=>(2:O)^j*p s^2:=by
   ext s
   have R:(λ t:O=>({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>p z.2^2) (t,s)) = (Ico (s+(2:O)^j) (s+(2:O)^(j+1))).indicator (λ _=>p s^2):=by
    ext t;simp only[indicator,mSO,mem_Ico];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(s+(2:O)^j≤t/\t<s+(2:O)^(j+1)):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (b.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (b.mpr h'))]
   rw[R,iInd measurableSet_Ico,sIC,sEM,Measure.real,hlen' s]
  rw[q,iCM]
 have i:∀ t:O,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ l*(2:O)^((j:O)/4)*(a t*‖Q t‖):=by
  intro t;set E:=Ioc (t-(2:O)^(j+1)) (t-(2:O)^j);have H:IgO (λ s=>q0 (-s) (P s)) E vl:=qo hP_int.integrableOn
  have N:(∫ s in E,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) = ⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
   let L:L2 →L[O] Cc:=
    {toLinearMap:=
      {toFun:=λ v=>⟪v,q0 (-t) (Q t)⟫_ℂ
       map_add':=λ v w=>inner_add_left v w _
       map_smul':=λ r v=>by
        simp only[RingHom.id_apply];change ⟪(r:Cc) • v,q0 (-t) (Q t)⟫_ℂ=(r:Cc)*⟪v,q0 (-t) (Q t)⟫_ℂ
        rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   exact L.integral_comp_comm H
  rw[N]
  have Y:‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖ ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by
   calc
    ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
     ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖q0 (-t) (Q t)‖:=nILN _ _
    _=‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=by rw[(q0 (-t)).norm_map]
  have G:∀ s∈E,∀ r∈E,|r-s|≤(2:O)^j:=λ s hs r hr =>
   abs_le.mpr ⟨by linarith [hs.1,hs.2,hr.1,hr.2,D],by linarith [hs.1,hs.2,hr.1,hr.2,D]⟩
  have g:=zq mIoc o G hP_int.integrableOn (λ s _=>hP1 s) J S (ae_restrict_of_ae c) m.integrableOn;have U:((2:O)^j)^(1/4:O)=(2:O)^((j:O)/4):=by rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
  rw[U] at g
  calc
   ‖⟪∫ s in E,q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖
    ≤ ‖∫ s in E,q0 (-s) (P s)‖*‖Q t‖:=Y
   _ ≤ (l*(2:O)^((j:O)/4)*a t)*‖Q t‖:=mR g (nN _)
   _=l*(2:O)^((j:O)/4)*(a t*‖Q t‖):=by ring
 have n:Integrable (λ t=>a t*‖Q t‖) vl:=by refine ((k.add hQ2_L2).const_mul (1/2:O)).mono' (B.mul hQ_int.aM.norm) (oF λ t=>?_);dsimp only[Pi.add_apply];rw[rN (mN (rSqN _) (nN _))];nlinarith [sN (a t-‖Q t‖)]
 have e:Integrable (λ t=>‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖) vl:=by
  have u:ASM (λ z:O × O =>
    ({z:O × O | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}).indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=
   (AEStronglyMeasurable.inner (q5 hP_int.aM).comp_snd (q5 hQ_int.aM).comp_fst).indicator K
  have M:ASM (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ) vl:=by
   refine u.integral_prod_right'.congr (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,mSO,mem_Ioc];have b:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨V,h2⟩ <;> constructor <;> linarith
   by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
   ·rw[iP h,iP (b.mp h)]
   ·rw[iNg h,iNg (λ h'=>h (b.mpr h'))]
  exact (n.const_mul _).mono' M.norm (oF λ t=>by
   rw[rN (nN _)];exact i t)
 have T:=z6 B hQ_int.aM.norm (λ _=>rSqN _) (λ _=>nN _) k hQ2_L2;have y:∫ s,p s^2=∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O):=iCA c
 calc
  ‖Tj j P Q‖
   ≤ ∫ t,‖∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),
     ⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ‖:=nIL _
  _ ≤ ∫ t,l*(2:O)^((j:O)/4)*(a t*‖Q t‖):=iMo e (n.const_mul _) i
  _=l*(2:O)^((j:O)/4)*∫ t,a t*‖Q t‖:=iCM _ _
  _ ≤ l*(2:O)^((j:O)/4)*(√(∫ t,a t^2)*√(∫ t,‖Q t‖^2)):=mL T (by positivity)
  _=l*(2:O)^(3*(j:O)/4) *
     √(∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) *
     √(∫ t,‖Q t‖^2):=by
    rw[F,rSqM o.le,y]
    have W:√((2:O)^j)=(2:O)^((j:O)/2):=by rw[Real.sqrt_eq_rpow,<- rpow_intCast,<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
    rw[W]
    have X:(2:O)^((j:O)/4)*(2:O)^((j:O)/2)=(2:O)^(3*(j:O)/4):=by rw[<- rpow_add (by norm_num:(0:O)<2)];congr 1;ring
    calc
     l*(2:O)^((j:O)/4) *
       ((2:O)^((j:O)/2) *
        √(∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) *
        √(∫ t,‖Q t‖^2))
      = l*((2:O)^((j:O)/4)*(2:O)^((j:O)/2)) *
        √(∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) *
        √(∫ t,‖Q t‖^2):=by ring
     _=_:=by rw[X]
lemma vj:
  ∃ C > (0:O),∀ (j:ℤ) (P Q:O -> L2),Integrable P vl->Integrable Q vl -> Integrable (λ s=>‖P s‖^2) vl -> (∀ t,Integrable (Q t:F3) vl) -> Integrable (λ t=>(∫ x:R3,‖(Q t:F3) x‖)^(2/3:O)*‖Q t‖^(4/3:O)) vl -> ‖Tj j P Q‖≤C*(2:O)^(3*(j:O)/4) *√(∫ s,‖P s‖^2) *√(∫ t,(∫ x:R3,‖(Q t:F3) x‖)^(2/3:O)*‖Q t‖^(4/3:O)):=by
 obtain ⟨C,hC,hbd⟩:=zM;refine ⟨C,hC,λ j P Q hP_int hQ_int hP2_L2 hQ1 hQ12_L2=>?_⟩;let P':O -> L2:=λ s=>wA (Q (-s));let Q':O -> L2:=λ t=>wA (P (-t));have b:Integrable P' vl:=wA.integrable_comp hQ_int.comp_neg;have a:Integrable Q' vl:=wA.integrable_comp hP_int.comp_neg
 have w:∀ s,Integrable (P' s:F3) vl:=λ s =>
  ((hQ1 (-s)).norm.mono' (cCC.comp_aestronglyMeasurable (hQ1 (-s)).aM) (oF λ x=>by simp)).congr (wi (Q (-s))).symm
 have c:∀ s,∫ x:R3,‖(P' s:F3) x‖=∫ x:R3,‖(Q (-s):F3) x‖:=λ s =>
  iCA ((wi (Q (-s))).mono λ x hx=>by dsimp only;rw[hx,nCj])
 have u:Integrable (λ s=>(∫ x:R3,‖(P' s:F3) x‖)^(2/3:O)*‖P' s‖^(4/3:O)) vl:=by
  have g:(λ s=>(∫ x:R3,‖(P' s:F3) x‖)^(2/3:O)*‖P' s‖^(4/3:O)) = λ s=>(∫ x:R3,‖(Q (-s):F3) x‖)^(2/3:O)*‖Q (-s)‖^(4/3:O):=by ext s;rw[c s,zv]
  rw[g];exact hQ12_L2.comp_neg
 have v:Integrable (λ t=>‖Q' t‖^2) vl:=by
  have g:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zv]
  rw[g];exact hP2_L2.comp_neg
 have m:Tj j P Q=Tj j P' Q':=by
  set D:Set (O × O):={z | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have n:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC)
  have d:Integrable (λ z:O × O =>
    D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have o:=(AEStronglyMeasurable.inner (𝕜:=Cc) (q5 hP_int.aM).comp_snd (q5 hQ_int.aM).comp_fst).indicator n;refine (hQ_int.norm.mul_prod hP_int.norm).mono' o (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mCm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have q:Tj j P Q=∫ z:O × O,D.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl):=by
   rw[integral_prod _ d];dsimp only[Tj];refine iCA (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,D,mSO,mem_Ioc]
   by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
   ·rw[iP ⟨by linarith [h.2],by linarith [h.1]⟩,iP h]
   ·rw[iNg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),iNg h]
  let e:O × O ≃ᵐ O × O:=(MeasurableEquiv.prodComm).trans ((MeasurableEquiv.neg O).prodCongr (MeasurableEquiv.neg O));have r:MeasurePreserving e (vl.prod vl) (vl.prod vl):=Measure.measurePreserving_swap.trans ((Measure.measurePreserving_neg vl).prod (Measure.measurePreserving_neg vl));rw[q,<- r.integral_comp e.measurableEmbedding]
  have k:Integrable (λ z:O × O =>
    D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z) (vl.prod vl):=by
   have o:=(AEStronglyMeasurable.inner (𝕜:=Cc) (q5 b.aM).comp_snd (q5 a.aM).comp_fst).indicator n;refine (a.norm.mul_prod b.norm).mono' o (oF λ z=>?_)
   by_cases hz:z∈D
   ·rw[iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P' z.2)‖*‖q0 (-z.1) (Q' z.1)‖:=nILN _ _
     _=‖Q' z.1‖*‖P' z.2‖:=by rw[(q0 _).norm_map,(q0 _).norm_map,mCm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  have p:Tj j P' Q'=∫ z:O × O,D.indicator (λ z=>⟪q0 (-z.2) (P' z.2),q0 (-z.1) (Q' z.1)⟫_ℂ) z ∂(vl.prod vl):=by
   rw[integral_prod _ k];dsimp only[Tj];refine iCA (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,D,mSO,mem_Ioc]
   by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
   ·rw[iP ⟨by linarith [h.2],by linarith [h.1]⟩,iP h]
   ·rw[iNg (λ h'=>h ⟨by linarith [h'.2],by linarith [h'.1]⟩),iNg h]
  rw[p];refine iCA (oF λ z=>?_);dsimp only;have l:e z=(-z.2,-z.1):=rfl;rw[l]
  have i:((-z.2,-z.1)∈D)↔(z∈D):=by
   simp only[D,mSO,sub_neg_eq_add,show -z.2+z.1=z.1-z.2 by ring]
  by_cases hz:z∈D
  ·rw[iM (i.mpr hz),iM hz]
   dsimp only[P',Q'];rw[neg_neg,neg_neg,<- zN z.2,<- zN z.1,vB]
  ·rw[iNM (λ h=>hz (i.mp h)),iNM hz]
 rw[m];have h:=hbd j P' Q' b a w u v
 have A:∫ s,(∫ x:R3,‖(P' s:F3) x‖)^(2/3:O)*‖P' s‖^(4/3:O) = ∫ t,(∫ x:R3,‖(Q t:F3) x‖)^(2/3:O)*‖Q t‖^(4/3:O):=by
  have g:(λ s=>(∫ x:R3,‖(P' s:F3) x‖)^(2/3:O)*‖P' s‖^(4/3:O)) = λ s=>(∫ x:R3,‖(Q (-s):F3) x‖)^(2/3:O)*‖Q (-s)‖^(4/3:O):=by ext s;rw[c s,zv]
  rw[g];exact integral_neg_eq_self (λ t=>(∫ x:R3,‖(Q t:F3) x‖)^(2/3:O)*‖Q t‖^(4/3:O)) vl
 have y:∫ t,‖Q' t‖^2=∫ s,‖P s‖^2:=by
  have g:(λ t=>‖Q' t‖^2)=λ t=>‖P (-t)‖^2:=by ext t;rw[zv]
  rw[g];exact integral_neg_eq_self (λ s=>‖P s‖^2) vl
 rw[A,y] at h;linarith only [h]
lemma vh (S:Finset ℤ) (k m:ℤ):
  ∑ j∈S,min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)) ≤
  7*(2:O)^(-|(k:O)-(m:O)|/25):=by
 set X:O:=((k:O)+(m:O))/5;set Y:O:=min (k:O) (m:O)/5
 have E:X-2*Y=|(k:O)-(m:O)|/5:=by
  dsimp only[X,Y];rcases le_total (k:O) (m:O) with hkm | hmk
  ·rw[min_eq_left hkm,abs_of_nonpos (by linarith)];ring
  ·rw[min_eq_right hmk,abs_of_nonneg (by linarith)];ring
 set c:O:=-(8/5:O)*X-(4/5:O)*Y;set g:ℤ:=Int.floor c;have F:(g:O)≤c:=Int.floor_le c;have G:c<(g:O)+1:=Int.lt_floor_add_one c;have y:-c/2-X=-|(k:O)-(m:O)|/25:=by dsimp only[c];linarith [E]
 have x:3*c/4+(X+Y)=-|(k:O)-(m:O)|/25:=by dsimp only[c];linarith [E]
 have q:∀ (r:O),0≤r -> r<1->∀ (T:Finset ℕ),∑ n∈T,r^n≤(1-r)⁻¹:=by
  intro r hr0 hr1 T;obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=by refine ⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr ?_⟩;exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)
  calc
   ∑ n∈T,r^n≤∑ n∈Finset.range N,r^n:=fSLS hN (λ _ _ _=>pNN hr0 _)
   _=(1-r^N)/(1-r):=by rw[geom_sum_eq hr1.ne,<- neg_div_neg_eq];ring
   _ ≤ 1/(1-r):=dLD (by linarith [pNN hr0 N]) (by linarith)
   _=(1-r)⁻¹:=one_div _
 set e:=S.filter (λ j=>g<j);set d:=S.filter (λ j=>j≤g)
 have u:∑ j∈S,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y))) = (∑ j∈e,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))) +(∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))):=by
  have B:Disjoint e d:=Finset.disjoint_filter.mpr λ j _ D C=>not_lt_of_ge C D
  have t:e ∪ d=S:=by
   ext j;simp only[e,d,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   ·intro h;rcases lt_or_ge g j with hlt | hge
    ·exact Or.inl ⟨h,hlt⟩
    ·exact Or.inr ⟨h,hge⟩
  rw[<- Finset.sum_union B,t]
 have w:(2:O)^(-(1/2:O))<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num);have v:(2:O)^(-(3/4:O))<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have A:(1-(2:O)^(-(1/2:O)))⁻¹≤4:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have P:((2:O)^(-(1/2:O)))^2=1/2:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2)];norm_num
  have H:(2:O)^(-(1/2:O))≤3/4:=by nlinarith [sN ((2:O)^(-(1/2:O))-3/4),rNN (by norm_num:(0:O)≤2) (-(1/2:O))]
  linarith
 have z:(1-(2:O)^(-(3/4:O)))⁻¹≤3:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)];have U:((2:O)^(-(3/4:O)))^4=1/8:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2)];norm_num
  have J:(2:O)^(-(3/4:O))≤2/3:=by
   have M:0≤(2:O)^(-(3/4:O)):=by positivity
   by_contra hgt;push_neg at hgt
   have o:(2/3:O)^4<((2:O)^(-(3/4:O)))^4:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num);rw[U] at o;norm_num at o
  linarith
 have R:∑ j∈e,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y))) ≤ 4*(2:O)^(-|(k:O)-(m:O)|/25):=by
  let b:ℤ->ℕ:=λ j=>(j-(g+1)).toNat;have p:Set.InjOn b (e:Set ℤ):=by intro j1 hj1 j2 hj2 heq;have D:g+1≤j1:=iA1 (Finset.mem_filter.mp hj1).2;have C:g+1≤j2:=iA1 (Finset.mem_filter.mp hj2).2;dsimp only[b] at heq;have h1':((j1-(g+1)).toNat:ℤ)=j1-(g+1):=iTN (by omega);have h2':((j2-(g+1)).toNat:ℤ)=j2-(g+1):=iTN (by omega);omega
  calc
   ∑ j∈e,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))
    ≤ ∑ j∈e,(2:O)^(-|(k:O)-(m:O)|/25)*((2:O)^(-(1/2:O)))^(b j):=by
     refine fSL λ j hj=>(min_le_left _ _).trans ?_
     have L:g+1≤j:=iA1 (Finset.mem_filter.mp hj).2
     have l:(b j:O)=(j:O)-((g:O)+1):=by
      dsimp only[b]
      have D:((j-(g+1)).toNat:ℤ)=j-(g+1):=iTN (by omega)
      have C:((j-(g+1)).toNat:O)=((j-(g+1):ℤ):O):=by exact_mod_cast D
      rw[C];push_cast;ring
     rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2),<- rpow_add (by norm_num:(0:O)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:O)≤2) ?_
     rw[l,<- y];linarith
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ j∈e,((2:O)^(-(1/2:O)))^(b j):=by rw[fMS]
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ n∈e.image b,((2:O)^(-(1/2:O)))^n:=by rw[Finset.sum_image p]
   _ ≤ (2:O)^(-|(k:O)-(m:O)|/25)*(1-(2:O)^(-(1/2:O)))⁻¹:=mL (q _ (by positivity) w _) (by positivity)
   _ ≤ 4*(2:O)^(-|(k:O)-(m:O)|/25):=by rw[mCm 4];exact mL A (by positivity)
 have Q:∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y))) ≤ 3*(2:O)^(-|(k:O)-(m:O)|/25):=by
  let a:ℤ->ℕ:=λ j=>(g-j).toNat;have p:Set.InjOn a (d:Set ℤ):=by intro j1 hj1 j2 hj2 heq;have D:j1≤g:=(Finset.mem_filter.mp hj1).2;have C:j2≤g:=(Finset.mem_filter.mp hj2).2;dsimp only[a] at heq;have h1':((g-j1).toNat:ℤ)=g-j1:=iTN (by omega);have h2':((g-j2).toNat:ℤ)=g-j2:=iTN (by omega);omega
  calc
   ∑ j∈d,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))
    ≤ ∑ j∈d,(2:O)^(-|(k:O)-(m:O)|/25)*((2:O)^(-(3/4:O)))^(a j):=by
     refine fSL λ j hj=>(min_le_right _ _).trans ?_
     have K:j≤g:=(Finset.mem_filter.mp hj).2
     have i:(a j:O)=(g:O)-(j:O):=by
      dsimp only[a]
      have D:((g-j).toNat:ℤ)=g-j:=iTN (by omega)
      have C:((g-j).toNat:O)=((g-j:ℤ):O):=by exact_mod_cast D
      rw[C];push_cast;ring
     rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2),<- rpow_add (by norm_num:(0:O)<2)]
     refine rpow_le_rpow_of_exponent_le (by norm_num:(1:O)≤2) ?_
     rw[i,<- x];linarith
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ j∈d,((2:O)^(-(3/4:O)))^(a j):=by rw[fMS]
   _=(2:O)^(-|(k:O)-(m:O)|/25)*∑ n∈d.image a,((2:O)^(-(3/4:O)))^n:=by rw[Finset.sum_image p]
   _ ≤ (2:O)^(-|(k:O)-(m:O)|/25)*(1-(2:O)^(-(3/4:O)))⁻¹:=mL (q _ (by positivity) v _) (by positivity)
   _ ≤ 3*(2:O)^(-|(k:O)-(m:O)|/25):=by rw[mCm 3];exact mL z (by positivity)
 have s:((k:O)+(m:O)+min (k:O) (m:O))/5=X+Y:=by dsimp only[X,Y];ring
 rw[s];change ∑ j∈S,min ((2:O)^(-(j:O)/2-X)) ((2:O)^(3*(j:O)/4+(X+Y)))≤_;rw[u];linarith
lemma vw (K₀:ℕ) {A B:ℤ->O} (hA:∀ k,0≤A k) (hB:∀ m,0≤B m):
  ∑ k∈fIcc (-(K₀:ℤ)) K₀,∑ m∈fIcc (-(K₀:ℤ)) K₀,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m) ≤
  80*√(∑ k∈fIcc (-(K₀:ℤ)) K₀,A k^2) *√(∑ m∈fIcc (-(K₀:ℤ)) K₀,B m^2):=by
 set S:=fIcc (-(K₀:ℤ)) K₀;set r:O:=(2:O)^(-(1/25:O));have D:0≤r:=by positivity
 have w:r<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 have Q:(1-r)⁻¹≤39:=by
  rw[inv_le_iff_one_le_mul₀ (by linarith)]
  have W:r≤38/39:=by
   by_contra hgt;push_neg at hgt
   have H:(38/39:O)^25<r^25:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num);have C:r^25=1/2:=by dsimp only[r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2)];norm_num
   rw[C] at H;norm_num at H
  linarith
 have t:∀ k:ℤ,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)≤80:=by
  intro k
  have j:∀ (T:Finset ℕ),∑ n∈T,r^n≤(1-r)⁻¹:=by
   intro T;obtain ⟨N,hN⟩:∃ N:ℕ,T ⊆ Finset.range N:=⟨(T.sup id)+1,λ n hn=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))⟩
   calc
    ∑ n∈T,r^n≤∑ n∈Finset.range N,r^n:=fSLS hN (λ _ _ _=>pNN D _)
    _=(1-r^N)/(1-r):=by rw[geom_sum_eq w.ne,<- neg_div_neg_eq];ring
    _ ≤ 1/(1-r):=dLD (by linarith [pNN D N]) (by linarith)
    _=(1-r)⁻¹:=one_div _
  set v:=S.filter (λ m=>k ≤ m);set u:=S.filter (λ m=>m<k)
  have p:∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25) = (∑ m∈v,(2:O)^(-|(k:O)-(m:O)|/25)) +(∑ m∈u,(2:O)^(-|(k:O)-(m:O)|/25)):=by
   have x:Disjoint v u:=Finset.disjoint_filter.mpr λ m _ R h2=>not_lt_of_ge R h2
   have o:v ∪ u=S:=by
    ext m;simp only[v,u,Finset.mem_union,Finset.mem_filter];constructor
    ·rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
    ·intro h;rcases le_or_gt k m with hle | hlt
     ·exact Or.inl ⟨h,hle⟩
     ·exact Or.inr ⟨h,hlt⟩
   rw[<- Finset.sum_union x,o]
  have R:∑ m∈v,(2:O)^(-|(k:O)-(m:O)|/25)≤(1-r)⁻¹:=by
   let b:ℤ->ℕ:=λ m=>(m-k).toNat;have i:Set.InjOn b (v:Set ℤ):=by intro m1 hm1 m2 hm2 g;have h1':=(Finset.mem_filter.mp hm1).2;have h2':=(Finset.mem_filter.mp hm2).2;dsimp only[b] at g;have L:((m1-k).toNat:ℤ)=m1-k:=iTN (by omega);have J:((m2-k).toNat:ℤ)=m2-k:=iTN (by omega);omega
   have g:∑ m∈v,(2:O)^(-|(k:O)-(m:O)|/25)=∑ m∈v,r^(b m):=by
    refine fSC rfl λ m hm=>?_;have h5:k ≤ m:=(Finset.mem_filter.mp hm).2
    have V:(b m:O)=(m:O)-(k:O):=by
     dsimp only[b];have L:((m-k).toNat:ℤ)=m-k:=iTN (by omega);have J:((m-k).toNat:O)=((m-k:ℤ):O):=by exact_mod_cast L
     rw[J];push_cast;ring
    have l:|(k:O)-(m:O)|=(m:O)-(k:O):=by rw[abs_of_nonpos (by exact_mod_cast (show k-m≤0 by omega))];ring
    dsimp only[r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2),V,l];congr 1;ring
   rw[g,<- Finset.sum_image i];exact j _
  have h2:∑ m∈u,(2:O)^(-|(k:O)-(m:O)|/25)≤(1-r)⁻¹:=by
   let a:ℤ->ℕ:=λ m=>(k-m).toNat;have i:Set.InjOn a (u:Set ℤ):=by intro m1 hm1 m2 hm2 g;have h1':=(Finset.mem_filter.mp hm1).2;have h2':=(Finset.mem_filter.mp hm2).2;dsimp only[a] at g;have L:((k-m1).toNat:ℤ)=k-m1:=iTN (by omega);have J:((k-m2).toNat:ℤ)=k-m2:=iTN (by omega);omega
   have g:∑ m∈u,(2:O)^(-|(k:O)-(m:O)|/25)=∑ m∈u,r^(a m):=by
    refine fSC rfl λ m hm=>?_;have h4:m<k:=(Finset.mem_filter.mp hm).2
    have U:(a m:O)=(k:O)-(m:O):=by
     dsimp only[a];have L:((k-m).toNat:ℤ)=k-m:=iTN (by omega);have J:((k-m).toNat:O)=((k-m:ℤ):O):=by exact_mod_cast L
     rw[J];push_cast;ring
    have l:|(k:O)-(m:O)|=(k:O)-(m:O):=abs_of_nonneg (by exact_mod_cast (show 0≤k-m by omega));dsimp only[r];rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2),U,l];congr 1;ring
   rw[g,<- Finset.sum_image i];exact j _
  rw[p];linarith
 have E:∀ c > (0:O),∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m) ≤ 80*((c/2)*(∑ k∈S,A k^2)+(1/(2*c))*(∑ m∈S,B m^2)):=by
  intro c hlam_pos
  calc
   ∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)
    ≤ ∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25) *
      ((c/2)*A k^2+(1/(2*c))*B m^2):=by
     refine fSL λ k _=>fSL λ m _ =>
      mL ?_ (by positivity)
     have h3:0≤(c*A k-B m)^2/(2*c):=div_nonneg (sN _) (by positivity)
     have Z:(c/2)*A k^2+(1/(2*c))*B m^2-A k*B m =
       (c*A k-B m)^2/(2*c):=by field_simp [hlam_pos.ne'];ring
     linarith
   _=(c/2)*(∑ k∈S,A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)) +
     (1/(2*c))*(∑ m∈S,B m^2*∑ k∈S,(2:O)^(-|(m:O)-(k:O)|/25)):=by
     have R:∀ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25) *
       ((c/2)*A k^2+(1/(2*c))*B m^2) =
       (c/2)*(A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)) +
       (1/(2*c))*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*B m^2:=λ k _=>by
      simp_rw [mul_add,fSA]
      have:∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(c/2*A k^2) =
        c/2*(A k^2*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)):=by
       rw[<- Finset.sum_mul];ring
      have h2':∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(1/(2*c)*B m^2) =
        1/(2*c)*∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*B m^2:=by
       rw[fMS];refine fSC rfl λ m _=>by ring
      rw[this,h2']
     rw[fSC rfl R,fSA,<- fMS,<- fMS]
     congr 2
     rw[Finset.sum_comm]
     refine fSC rfl λ m _=>?_
     rw[fMS]
     refine fSC rfl λ k _=>?_
     rw[abs_sub_comm];ring
   _ ≤ (c/2)*(∑ k∈S,A k^2*80)+(1/(2*c))*(∑ m∈S,B m^2*80):=by
     refine add_le_add
      (mL (fSL λ k _=>mL (t k) (sN _)) (by positivity))
      (mL (fSL λ m _=>mL (t m) (sN _)) (by positivity))
   _=80*((c/2)*(∑ k∈S,A k^2)+(1/(2*c))*(∑ m∈S,B m^2)):=by rw[<- Finset.sum_mul,<- Finset.sum_mul];ring
 set P:=∑ k∈S,A k^2;set M:=∑ m∈S,B m^2;have G:0≤P:=fSN λ _ _=>sN _;have F:0≤M:=fSN λ _ _=>sN _
 by_cases hSA0:P=0
 ·have Y:∀ k∈S,A k=0:=λ k hk =>
   sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSA0 k hk)
  rw[hSA0,rSZ,mZ,zero_mul]
  have:∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)=0:=
   fSZ λ k hk=>fSZ λ m _=>by rw[Y k hk,zero_mul,mZ]
  linarith
 ·by_cases hSB0:M=0
  ·have X:∀ m∈S,B m=0:=λ m hm =>
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (λ _ _=>sN _)).mp hSB0 m hm)
   rw[hSB0,rSZ,mZ]
   have:∑ k∈S,∑ m∈S,(2:O)^(-|(k:O)-(m:O)|/25)*(A k*B m)=0:=
    fSZ λ k _=>fSZ λ m hm=>by rw[X m hm,mZ,mZ]
   linarith
  ·have e:0<P:=lt_of_le_of_ne G (Ne.symm hSA0)
   have d:0<M:=lt_of_le_of_ne F (Ne.symm hSB0);set c:=√M/√P;refine (E c (div_pos (Real.sqrt_pos.mpr d) (Real.sqrt_pos.mpr e))).trans_eq ?_;have z:=Real.mul_self_sqrt G;have y:=Real.mul_self_sqrt F;have s:√P≠0:=(Real.sqrt_pos.mpr e).ne';have q:√M≠0:=(Real.sqrt_pos.mpr d).ne';dsimp only[c];field_simp [s,q];nlinarith [z,y]
def q6 (F:O->F3) (k:ℤ) (s:O) (x:R3):Cc:=
 let c:=(∫ y:R3,‖F s y‖^r65)^(5/6:O)
 if 0<c/\(2:O)^k*c≤‖F s x‖/\‖F s x‖<(2:O)^(k+1)*c then F s x else 0
set_option maxHeartbeats 1200000 in
lemma wt:
  ∃ C_KT > (0:O),∀ (a b:O),a≤b->∀ (F G:O->F3),Msb (uncurry F)->Msb (uncurry G) -> (∀ s∉Icc a b,F s=0)->(∀ t∉Icc a b,G t=0) -> (∀ s,MemLp (F s) 2 vl)->(∀ t,MemLp (G t) 2 vl) -> Integrable (λ s=>‖q7 (F s)‖) vl->Integrable (λ t=>‖q7 (G t)‖) vl -> (∀ s,Integrable (λ x:R3=>‖F s x‖^r65) vl) -> (∀ t,Integrable (λ x:R3=>‖G t x‖^r65) vl) -> Integrable (λ s=>(∫ x:R3,‖F s x‖^r65)^r53) vl -> Integrable (λ t=>(∫ x:R3,‖G t x‖^r65)^r53) vl -> ‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q7 (F s)),q0 (-t) (q7 (G t))⟫_ℂ‖ ≤ C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by
 obtain ⟨C32,hC32_pos,hTj_32_2⟩:=zM;obtain ⟨C23,hC23_pos,hTj_2_32⟩:=vj;set V:O:=max ((4*π)^(-(3/2:O))) (max C32 C23);have xk:0<V:=lt_of_lt_of_le (by positivity) (lML _ _);set C_KT:O:=4*V*7*80;have px:0<C_KT:=by positivity
 refine ⟨C_KT,px,λ a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2=>?_⟩;let cF:O->O:=λ s=>(∫ x:R3,‖F s x‖^r65)^(5/6:O);let cG:O->O:=λ t=>(∫ x:R3,‖G t x‖^r65)^(5/6:O)
 have xr:Msb cF:=by
  have E:Msb (λ s=>∫ x:R3,‖F s x‖^r65):=((cM hFm).pow_const r65).stronglyMeasurable.integral_prod_right.ms;exact E.pow_const (5/6:O)
 have xq:Msb cG:=by
  have E:Msb (λ t=>∫ x:R3,‖G t x‖^r65):=((cM hGm).pow_const r65).stronglyMeasurable.integral_prod_right.ms;exact E.pow_const (5/6:O)
 have X:∀ (H:O->F3),Msb (uncurry H) -> (∀ s∉Icc a b,H s=0) -> (∀ s,MemLp (H s) 2 vl) -> (∀ s,Integrable (λ x:R3=>‖H s x‖^r65) vl) -> Integrable (λ s=>(∫ x:R3,‖H s x‖^r65)^r53) vl ->
   let c:O->O:=λ s=>(∫ x:R3,‖H s x‖^r65)^(5/6:O)
   let α:ℤ->O->O:=λ k s =>
    if 0<c s then (2:O)^((6:O)*(k:O)/5) *(vl {x:R3 | (2:O)^k*c s≤‖H s x‖/\‖H s x‖<(2:O)^(k+1)*c s}).toReal else 0
   ∀ k:ℤ,Msb (uncurry (q6 H k)) /\(∀ s,MemLp (q6 H k s) 2 vl) /\Integrable (λ s=>q7 (q6 H k s)) vl /\Msb (α k) /\(∀ s,0≤α k s/\α k s≤1) /\Integrable (λ s=>c s^2*α k s) vl /\(∀ s,Integrable (q6 H k s) vl) /\(∀ s,Integrable (λ x:R3=>‖q6 H k s x‖^(3/2:O)) vl) /\Integrable (λ s=>(∫ x:R3,‖q6 H k s x‖)^2) vl /\Integrable (λ s=>(∫ x:R3,‖q6 H k s x‖^(3/2:O))^(4/3:O)) vl /\Integrable (λ s=>‖q7 (q6 H k s)‖^2) vl /\(∫ s,(∫ x:R3,‖q6 H k s x‖)^2)≤4*((2:O)^(-(k:O)/5))^2*∫ s,c s^2*α k s /\(∫ s,(∫ x:R3,‖q6 H k s x‖^(3/2:O))^(4/3:O))≤4*((2:O)^((k:O)/5))^2*∫ s,c s^2*α k s /\(∫ s,‖q7 (q6 H k s)‖^2)≤4*((2:O)^(2*(k:O)/5))^2*∫ s,c s^2*α k s:=by
  intro H hHm hHsupp hH2 hH65 hH65_L2 c α k;have p0:Msb c:=(((cM hHm).pow_const (6/5:O)).stronglyMeasurable.integral_prod_right.ms).pow_const (5/6:O);have v4:∀ s,0≤c s:=λ s=>rNN (iN λ _=>rNN (nN _) _) _;have v3:∀ s,c s^2=(∫ x:R3,‖H s x‖^(6/5:O))^(5/3:O):=λ s=>by dsimp only[c];rw[<- rpow_natCast,<- rpow_mul (iN λ _=>rNN (nN _) _)];congr 1;norm_num
  have v5:∀ s,c s^(6/5:O)=∫ x:R3,‖H s x‖^(6/5:O):=λ s=>by dsimp only[c];rw[<- rpow_mul (iN λ _=>rNN (nN _) _)];norm_num
  let hu:Set (O × R3):={p | 0<c p.1/\(2:O)^k*c p.1≤‖H p.1 p.2‖/\‖H p.1 p.2‖<(2:O)^(k+1)*c p.1};have pf:MsS hu:=(mLt mC (p0.comp mFst)).inter ((mLe (mC.mul (p0.comp mFst)) (cM hHm)).inter (mLt (cM hHm) (mC.mul (p0.comp mFst))))
  have v:Msb (uncurry (q6 H k)):=by
   have d:uncurry (q6 H k)=hu.indicator (uncurry H):=by ext ⟨s,x⟩;simp[q6,hu,c,indicator]
   rw[d];exact hHm.indicator pf
  have uw:∀ s x,‖q6 H k s x‖≤‖H s x‖:=λ s x=>by
   dsimp only[q6];split_ifs
   ·exact lR
   ·rw[nZ];exact nN _
  have p9:∀ s,MemLp (q6 H k s) 2 vl:=λ s =>
   (hH2 s).mono (v.comp (mC.prodMk mId)).aM (oF λ x=>uw s x)
  let q:O->Set R3:=λ s=>{x:R3 | (2:O)^k*c s≤‖H s x‖/\‖H s x‖<(2:O)^(k+1)*c s}
  have A:∀ s,MsS (q s):=λ s =>
   (mLe mC (cM (hHm.comp (mC.prodMk mId)))).inter (mLt (cM (hHm.comp (mC.prodMk mId))) mC)
  have p7:∀ s,0<c s->vl (q s)≤eR ((2:O)^(-(6:O)*(k:O)/5)):=λ s hcs=>by
   have u:eR (((2:O)^k*c s)^r65)*vl (q s) ≤ ∫⁻ x,eR (‖H s x‖^r65):=by
    calc
     eR (((2:O)^k*c s)^r65)*vl (q s)
      = ∫⁻ x in q s,eR (((2:O)^k*c s)^r65):=by rw[setLIntegral_const]
     _ ≤ ∫⁻ x in q s,eR (‖H s x‖^r65):=by
       refine sLM (A s) λ x hx=>eRl ?_
       exact rLP (by positivity) hx.1 (by norm_num)
     _ ≤ ∫⁻ x,eR (‖H s x‖^r65):=setLIntegral_le_lintegral _ _
   have ui:∫⁻ x,eR (‖H s x‖^r65)=eR (c s^r65):=by rw[<- eFi (hH65 s) (oF λ _=>rNN (nN _) _),v5 s]
   rw[ui,mul_rpow (by positivity) hcs.le,eRm] at u;have v2:eR (c s^r65)≠0:=(eRpos.mpr (rpow_pos_of_pos hcs _)).ne';have v1:eR (c s^r65)≠⊤:=eNt;have pq:(0:O)<((2:O)^k)^r65:=by positivity
   have vd:eR (((2:O)^k)^r65)≠0:=(eRpos.mpr pq).ne'
   have y6:eR (((2:O)^k)^r65)*vl (q s)≤1:=by
    have E:eR (c s^r65)*(eR (((2:O)^k)^r65)*vl (q s)) ≤ eR (c s^r65)*1:=by rw[mO,<- mAs,mCm (eR (c s^r65))];exact u
    exact (ENNReal.mul_le_mul_iff_right v2 v1).mp E
   calc
    vl (q s)
     = (eR (((2:O)^k)^r65))⁻¹ *
       (eR (((2:O)^k)^r65)*vl (q s)):=by
      rw[<- mAs,ENNReal.inv_mul_cancel vd eNt,oM]
    _ ≤ (eR (((2:O)^k)^r65))⁻¹*1:=by gcongr
    _=eR ((2:O)^(-(6:O)*(k:O)/5)):=by
      rw[mO,<- ENNReal.ofReal_inv_of_pos pq]
      congr 1
      rw[<- rpow_intCast,<- rpow_mul (by norm_num:(0:O)≤2),<- rpow_neg (by norm_num:(0:O)≤2)]
      congr 1;ring
  have hα_m':Msb (α k):=by
   have d:α k=λ s=>(2:O)^((6:O)*(k:O)/5) *(∫⁻ x:R3,hu.indicator (λ _=>(1:ER)) (s,x)).toReal:=by
    ext s;dsimp only[α]
    by_cases hcs:0<c s
    ·rw[iP hcs];congr 2
     rw[<- lintegral_indicator_one (A s)];refine lC λ x=>?_;simp[indicator,q,hu,hcs]
    ·rw[iNg hcs]
     have h0:∀ x,hu.indicator (λ _=>(1:ER)) (s,x)=0:=λ x=>by simp[indicator,hu,hcs]
     simp[h0]
   rw[d];exact mC.mul (Measurable.lintegral_prod_right' (mC.indicator pf)).ennreal_toReal
  have l:∀ s,0≤α k s/\α k s≤1:=λ s=>by
   dsimp only[α]
   by_cases hcs:0<c s
   ·rw[iP hcs]
    refine ⟨by positivity,?_⟩;have hv:=ENNReal.toReal_mono eNt (p7 s hcs);rw[toR (by positivity)] at hv
    calc
     (2:O)^((6:O)*(k:O)/5)*(vl (q s)).toReal
      ≤ (2:O)^((6:O)*(k:O)/5)*(2:O)^(-(6:O)*(k:O)/5):=mL hv (by positivity)
     _=1:=by rw[<- rpow_add (by norm_num:(0:O)<2),show (6:O)*(k:O)/5+-(6:O)*(k:O)/5=0 by ring,rpow_zero]
   ·rw[iNg hcs];exact ⟨lR,zero_le_one⟩
  have e:Integrable (λ s=>c s^2*α k s) vl:=by
   have uj:Integrable (λ s=>c s^2) vl:=hH65_L2.congr (oF λ s=>(v3 s).symm);refine uj.mono' ((p0.pow_const 2).mul hα_m').aM (oF λ s=>?_);rw[rN (mN (sN _) (l s).1)];exact mL1 (sN _) (l s).2
  have i:∀ (p:O),1≤p->p≤2->∀ s,Integrable (λ x:R3=>‖q6 H k s x‖^p) vl /\(∫ x:R3,‖q6 H k s x‖^p)^(2/p) ≤ 4*((2:O)^((k:O)*(1-6/(5*p))))^2*(c s^2*α k s):=by
   intro p hp1 hp2 s;have pr:0<p:=by linarith
   by_cases hcs:0<c s
   ·have hc:vl (q s)≠⊤:=(lt_of_le_of_lt (p7 s hcs) ENNReal.ofReal_lt_top).ne
    have he:Integrable (λ x:R3=>(q s).indicator (λ _=>((2:O)^(k+1)*c s)^p) x) vl:=(iiIff (A s)).mpr (iOC (hs:=hc));have uc:Msb (q6 H k s):=v.comp (mC.prodMk mId)
    have pn:∀ x,‖q6 H k s x‖^p≤(q s).indicator (λ _=>((2:O)^(k+1)*c s)^p) x:=λ x=>by
     by_cases hx:x∈q s
     ·rw[iM hx]
      have d:q6 H k s x=H s x:=by dsimp only[q6];rw[iP ⟨hcs,hx.1,hx.2⟩]
      rw[d];exact rLP (nN _) hx.2.le pr.le
     ·rw[iNM hx]
      have d:q6 H k s x=0:=by dsimp only[q6];rw[iNg (λ h=>hx ⟨h.2.1,h.2.2⟩)]
      rw[d,nZ,rZR pr.ne']
    have po:Integrable (λ x:R3=>‖q6 H k s x‖^p) vl:=he.mono' ((cM uc).pow_const p).aM (oF λ x=>by rw[rN (rNN (nN _) _)];exact pn x);refine ⟨po,?_⟩
    have hp:∫ x:R3,‖q6 H k s x‖^p≤((2:O)^(k+1)*c s)^p*(vl (q s)).toReal:=by
     calc
      ∫ x:R3,‖q6 H k s x‖^p
       ≤ ∫ x:R3,(q s).indicator (λ _=>((2:O)^(k+1)*c s)^p) x:=iMo po he pn
      _=((2:O)^(k+1)*c s)^p*(vl (q s)).toReal:=by rw[iInd (A s),sIC,sEM,Measure.real,mCm]
    have u1:(vl (q s)).toReal=(2:O)^(-(6:O)*(k:O)/5)*α k s:=by
     dsimp only[α];rw[iP hcs,<- mAs,<- rpow_add (by norm_num:(0:O)<2),
      show -(6:O)*(k:O)/5+(6:O)*(k:O)/5=0 by ring,rpow_zero,oM]
    rw[u1] at hp
    have u9:((2:O)^(k+1)*c s)^p*((2:O)^(-(6:O)*(k:O)/5)*α k s) = (2:O)^p*(2:O)^((k:O)*(p-6/5))*c s^p*α k s:=by
     rw[zpow_add_one₀ (by norm_num:(2:O)≠0),mCm ((2:O)^k) 2,mAs,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hcs.le,<- rpow_intCast (2:O) k,<- rpow_mul (by norm_num:(0:O)≤2)]
     have:(2:O)^((k:O)*p)*(2:O)^(-(6:O)*(k:O)/5)=(2:O)^((k:O)*(p-6/5)):=by rw[<- rpow_add (by norm_num:(0:O)<2)];congr 1;ring
     calc
      (2:O)^p*((2:O)^((k:O)*p)*c s^p)*((2:O)^(-(6:O)*(k:O)/5)*α k s)
       = (2:O)^p*((2:O)^((k:O)*p)*(2:O)^(-(6:O)*(k:O)/5))*c s^p*α k s:=by ring
      _=_:=by rw[this]
    rw[u9] at hp
    calc
     (∫ x:R3,‖q6 H k s x‖^p)^(2/p)
      ≤ ((2:O)^p*(2:O)^((k:O)*(p-6/5))*c s^p*α k s)^(2/p):=rLP (iN λ _=>rNN (nN _) _) hp (by positivity)
     _=4*((2:O)^((k:O)*(1-6/(5*p))))^2*c s^2*(α k s)^(2/p):=by
       rw[mul_rpow (by positivity) (l s).1,mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),
        <- rpow_mul (by norm_num:(0:O)≤2),<- rpow_mul (by norm_num:(0:O)≤2),
        <- rpow_mul (v4 s)]
       have E:p*(2/p)=2:=by field_simp [pr.ne']
       have h2:(2:O)^(p*(2/p))=4:=by rw[E];norm_num
       have h3:(2:O)^((k:O)*(p-6/5)*(2/p))=((2:O)^((k:O)*(1-6/(5*p))))^2:=by rw[<- rpow_natCast,<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;field_simp [pr.ne'];ring
       have h4:c s^(p*(2/p))=c s^2:=by rw[E,rpow_two]
       rw[h2,h3,h4]
     _ ≤ 4*((2:O)^((k:O)*(1-6/(5*p))))^2*(c s^2*α k s):=by
       rw[mAs (4*_)]
       refine mL (mL ?_ (sN _)) (by positivity)
       have xc:(1:O)≤2/p:=(one_le_div pr).mpr hp2
       calc
        (α k s)^(2/p)≤(α k s)^(1:O):=rpow_le_rpow_of_exponent_ge' (l s).1 (l s).2 zero_le_one xc
        _=α k s:=rpow_one _
   ·have h0:∀ x,q6 H k s x=0:=λ x=>by dsimp only[q6];rw[iNg (λ h=>hcs h.1)]
    have y4:∀ x:R3,‖q6 H k s x‖^p=0:=λ x=>by simp[h0 x,rZR pr.ne']
    simp_rw [y4];refine ⟨integrable_zero _ _ _,?_⟩;rw[integral_zero,rZR (by positivity:(2/p:O)≠0)];exact mN (by positivity) (mN (sN _) (l s).1)
  have ve:∀ s,Integrable (q6 H k s) vl:=λ s=>by
   have h:=(i 1 lR (by norm_num) s).1;have hm:ASM (q6 H k s) vl:=(v.comp (mC.prodMk mId)).aM;exact (h.congr (oF λ x=>by dsimp only;rw[rpow_one])).mono' hm (oF λ _=>lR)
  have up:∀ s,Integrable (λ x:R3=>‖q6 H k s x‖^(3/2:O)) vl:=λ s =>
   (i (3/2) (by norm_num) (by norm_num) s).1
  have hf:Integrable (λ s=>(∫ x:R3,‖q6 H k s x‖)^2) vl:=by
   have T:ASM (λ s=>(∫ x:R3,‖q6 H k s x‖)^2) vl:=((show SMs (λ p:O × R3=>‖q6 H k p.1 p.2‖) from (cM v).stronglyMeasurable).integral_prod_right.pow 2).aM;refine (e.const_mul (4*((2:O)^(-(k:O)/5))^2)).mono' T (oF λ s=>?_);rw[rN (sN _)];have h:=(i 1 lR (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:O)*(1-6/(5*1))=-(k:O)/5 by ring] at h
  have Y:Integrable (λ s=>(∫ x:R3,‖q6 H k s x‖^(3/2:O))^(4/3:O)) vl:=by
   have T:ASM (λ s=>(∫ x:R3,‖q6 H k s x‖^(3/2:O))^(4/3:O)) vl:=(((show SMs (λ p:O × R3=>‖q6 H k p.1 p.2‖^(3/2:O)) from ((cM v).pow_const (3/2:O)).stronglyMeasurable).integral_prod_right.ms).pow_const (4/3:O)).aM;refine (e.const_mul (4*((2:O)^((k:O)/5))^2)).mono' T (oF λ s=>?_);rw[rN (rNN (iN λ _=>rNN (nN _) _) _)];have h:=(i (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:O)/(3/2:O)=4/3 by norm_num,show (k:O)*(1-6/(5*(3/2:O)))=(k:O)/5 by ring] at h
  have w:Integrable (λ s=>‖q7 (q6 H k s)‖^2) vl:=by
   have T:ASM (λ s=>‖q7 (q6 H k s)‖^2) vl:=((qd v p9).norm.pow 2).aM;refine (e.const_mul (4*((2:O)^(2*(k:O)/5))^2)).mono' T (oF λ s=>?_);rw[rN (sN _),wh (p9 s)];have h:=(i 2 (by norm_num) lR s).2;simp only[rpow_two,div_self (by norm_num:(2:O)≠0),rpow_one] at h;rwa [show (k:O)*(1-6/(5*2:O))=2*(k:O)/5 by ring] at h
  have pg:Integrable (λ s=>q7 (q6 H k s)) vl:=by
   have T:ASM (λ s=>q7 (q6 H k s)) vl:=(qd v p9).aM
   have vn:∀ s∉Icc a b,q7 (q6 H k s)=0:=λ s hs=>by
    have h0:q6 H k s=0:=by ext x;simp[q6,hHsupp s hs]
    rw[h0,zm]
   have he:Integrable (λ s=>(Icc a b).indicator (λ s=>1+‖q7 (q6 H k s)‖^2) s) vl:=(iiIff mIcc).mpr ((iOC (hs:=measure_Icc_lt_top.ne)).add w.integrableOn);refine he.mono' T (oF λ s=>?_)
   by_cases hs:s∈Icc a b
   ·rw[iM hs];nlinarith [sN (‖q7 (q6 H k s)‖-1)]
   ·rw[iNM hs,vn s hs,nZ]
  have v7:(∫ s,(∫ x:R3,‖q6 H k s x‖)^2)≤4*((2:O)^(-(k:O)/5))^2*∫ s,c s^2*α k s:=by
   rw[<- iCM];refine iMo hf (e.const_mul _) λ s=>?_;have h:=(i 1 lR (by norm_num) s).2;simp only[rpow_one,div_one,rpow_two] at h;rwa [show (k:O)*(1-6/(5*1))=-(k:O)/5 by ring] at h
  have uk:(∫ s,(∫ x:R3,‖q6 H k s x‖^(3/2:O))^(4/3:O)) ≤ 4*((2:O)^((k:O)/5))^2*∫ s,c s^2*α k s:=by
   rw[<- iCM];refine iMo Y (e.const_mul _) λ s=>?_;have h:=(i (3/2) (by norm_num) (by norm_num) s).2;rwa [show (2:O)/(3/2:O)=4/3 by norm_num,show (k:O)*(1-6/(5*(3/2:O)))=(k:O)/5 by ring] at h
  have v6:(∫ s,‖q7 (q6 H k s)‖^2)≤4*((2:O)^(2*(k:O)/5))^2*∫ s,c s^2*α k s:=by
   rw[<- iCM];refine iMo w (e.const_mul _) λ s=>?_;rw[wh (p9 s)];have h:=(i 2 (by norm_num) lR s).2;simp only[rpow_two,div_self (by norm_num:(2:O)≠0),rpow_one] at h;rwa [show (k:O)*(1-6/(5*2:O))=2*(k:O)/5 by ring] at h
  exact ⟨v,p9,pg,hα_m',l,e,ve,up,hf,Y,w,v7,uk,v6⟩
 have hd:=X F hFm hFsupp hF2 hF65 hF65_L2;have hq:=X G hGm hGsupp hG2 hG65 hG65_L2
 let pz:ℤ->O->O:=λ k s =>
  if 0<cF s then (2:O)^((6:O)*(k:O)/5) *(vl {x:R3 | (2:O)^k*cF s≤‖F s x‖/\‖F s x‖<(2:O)^(k+1)*cF s}).toReal else 0
 let py:ℤ->O->O:=λ m t =>
  if 0<cG t then (2:O)^((6:O)*(m:O)/5) *(vl {x:R3 | (2:O)^m*cG t≤‖G t x‖/\‖G t x‖<(2:O)^(m+1)*cG t}).toReal else 0
 have p8:∀ (H:O->F3),Msb (uncurry H) -> (∀ s,Integrable (λ x:R3=>‖H s x‖^r65) vl) -> ∀ (S:Finset ℤ) (s:O),
   let c:=(∫ x:R3,‖H s x‖^r65)^(5/6:O)
   ∑ k∈S,(if 0<c then (2:O)^((6:O)*(k:O)/5) *(vl {x:R3 | (2:O)^k*c≤‖H s x‖/\‖H s x‖<(2:O)^(k+1)*c}).toReal else 0)≤1:=by
  intro H hHm hH65 S s c
  by_cases hcs:0<c
  ·simp only[iP hcs]
   let q:ℤ->Set R3:=λ k=>{x:R3 | (2:O)^k*c≤‖H s x‖/\‖H s x‖<(2:O)^(k+1)*c}
   have A:∀ k,MsS (q k):=λ k =>
    (mLe mC (cM (hHm.comp (mC.prodMk mId)))).inter (mLt (cM (hHm.comp (mC.prodMk mId))) mC)
   have vv:PairwiseDisjoint (S:Set ℤ) q:=by
    intro k1 _ k2 _ hne;dsimp only[Function.onFun];rw[disjoint_left];intro x E h2;rcases lt_or_gt_of_ne hne with hlt | hgt
    ·have U:k1+1≤k2:=iA1 hlt
     have:(2:O)^(k1+1)*c≤(2:O)^k2*c:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) U) hcs.le
     linarith [E.2,h2.1]
    ·have U:k2+1≤k1:=iA1 hgt
     have:(2:O)^(k2+1)*c≤(2:O)^k1*c:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) U) hcs.le
     linarith [h2.2,E.1]
   have ub:∀ k∈S,(2:O)^((6:O)*(k:O)/5)*c^r65*(vl (q k)).toReal ≤ ∫ x in q k,‖H s x‖^r65:=by
    intro k _
    have hc:vl (q k)≠⊤:=by
     have u:eR (((2:O)^k*c)^r65)*vl (q k) ≤ ∫⁻ x,eR (‖H s x‖^r65):=by
      calc
       _=∫⁻ x in q k,eR (((2:O)^k*c)^r65):=by rw[setLIntegral_const]
       _ ≤ ∫⁻ x in q k,eR (‖H s x‖^(6/5:O)):=sLM (A k) λ x hx=>eRl (rLP (by positivity) hx.1 (by norm_num))
       _ ≤ _:=setLIntegral_le_lintegral _ _
     have xd:∫⁻ x,eR (‖H s x‖^r65)<⊤:=by rw[<- eFi (hH65 s) (oF λ _=>rNN (nN _) _)];exact ENNReal.ofReal_lt_top
     intro htop;rw[htop,ENNReal.mul_top (eRpos.mpr (by positivity)).ne'] at u;exact not_top_lt (lt_of_le_of_lt u xd)
    have uz:(2:O)^((6:O)*(k:O)/5)*c^(6/5:O)=((2:O)^k*c)^(6/5:O):=by rw[mul_rpow (by positivity) hcs.le,<- rpow_intCast (2:O) k,<- rpow_mul (by norm_num:(0:O)≤2)];congr 2;ring
    rw[uz]
    calc
     ((2:O)^k*c)^r65*(vl (q k)).toReal
      = ∫ _x in q k,((2:O)^k*c)^r65:=by rw[sIC,sEM,Measure.real,mCm]
     _ ≤ ∫ x in q k,‖H s x‖^r65:=by
       refine sIM (iOC (hs:=hc)) (hH65 s).integrableOn (A k) λ x hx=>?_
       exact rLP (by positivity) hx.1 (by norm_num)
   have u3:c^r65*∑ k∈S,(2:O)^((6:O)*(k:O)/5)*(vl (q k)).toReal ≤ c^r65:=by
    calc
     c^r65*∑ k∈S,(2:O)^((6:O)*(k:O)/5)*(vl (q k)).toReal
      = ∑ k∈S,(2:O)^((6:O)*(k:O)/5)*c^r65*(vl (q k)).toReal:=by
       rw[fMS];refine fSC rfl λ k _=>by ring
     _ ≤ ∑ k∈S,∫ x in q k,‖H s x‖^r65:=fSL ub
     _=∫ x in ⋃ k∈S,q k,‖H s x‖^r65:=(integral_biUnion_finset S (λ k _=>A k) vv (λ k _=>(hH65 s).integrableOn)).symm
     _ ≤ ∫ x,‖H s x‖^r65:=
       setIntegral_le_integral (hH65 s) (oF λ _=>rNN (nN _) _)
     _=c^(6/5:O):=by dsimp only[c];rw[<- rpow_mul (iN λ _=>rNN (nN _) _)];norm_num
   exact le_of_mul_le_mul_left (by simpa [mO] using u3) (rpow_pos_of_pos hcs r65)
  ·simp only[iNg hcs,Finset.sum_const_zero];exact zero_le_one
 let R:ℤ->O:=λ k=>√(∫ s,cF s^2*pz k s);let N:ℤ->O:=λ m=>√(∫ t,cG t^2*py m t)
 have pm:∀ (H:O->F3) (hHm:Msb (uncurry H)) (hHsupp:∀ s∉Icc a b,H s=0) (hH65:∀ s,Integrable (λ x:R3=>‖H s x‖^r65) vl) (hH65_L2:Integrable (λ s=>(∫ x:R3,‖H s x‖^r65)^r53) vl),
   let c:O->O:=λ s=>(∫ x:R3,‖H s x‖^r65)^(5/6:O)
   let α:ℤ->O->O:=λ k s =>
    if 0<c s then (2:O)^((6:O)*(k:O)/5) *(vl {x:R3 | (2:O)^k*c s≤‖H s x‖/\‖H s x‖<(2:O)^(k+1)*c s}).toReal else 0
   (∀ k s,0≤α k s)->(∀ k,Integrable (λ s=>c s^2*α k s) vl) ->
   ∀ K₀:ℕ,∑ k∈fIcc (-(K₀:ℤ)) K₀,(√(∫ s,c s^2*α k s))^2 ≤ ∫ s in Icc a b,(∫ x:R3,‖H s x‖^r65)^r53:=by
  intro H hHm hHsupp hH65 hH65_L2 c α hα_nn e K₀;set S:=fIcc (-(K₀:ℤ)) K₀
  have uy:∀ k∈S,(√(∫ s,c s^2*α k s))^2=∫ s,c s^2*α k s:=λ k _ =>
   Real.sq_sqrt (iN λ s=>mN (sN _) (hα_nn k s))
  rw[fSC rfl uy,<- intFS S (λ k _=>e k)]
  have U:∫ s,∑ k∈S,c s^2*α k s≤∫ s,(∫ x:R3,‖H s x‖^r65)^r53:=by
   refine iMo (iFS S λ k _=>e k) hH65_L2 λ s=>?_;rw[<- fMS];have E:=p8 H hHm hH65 S s;have xs:c s^2=(∫ x:R3,‖H s x‖^(6/5:O))^(5/3:O):=by dsimp only[c];rw[<- rpow_natCast,<- rpow_mul (iN λ _=>rNN (nN _) _)];congr 1;norm_num
   rw[<- xs];exact mL1 (sN _) E
  refine U.trans_eq ?_;rw[<- iInd mIcc];congr 1;ext s
  by_cases hs:s∈Icc a b
  ·rw[iM hs]
  ·rw[iNM hs,hHsupp s hs]
   simp[rZR (by norm_num:(6/5:O)≠0),rZR (by norm_num:(5/3:O)≠0)]
 have u6:∀ K₀:ℕ,∑ k∈fIcc (-(K₀:ℤ)) K₀,R k^2 ≤ ∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=pm F hFm hFsupp hF65 hF65_L2 (λ k s=>((hd k).2.2.2.2.1 s).1) (λ k=>(hd k).2.2.2.2.2.1);have u5:∀ K₀:ℕ,∑ m∈fIcc (-(K₀:ℤ)) K₀,N m^2 ≤ ∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53:=pm G hGm hGsupp hG65 hG65_L2 (λ m t=>((hq m).2.2.2.2.1 t).1) (λ m=>(hq m).2.2.2.2.2.1)
 have pt:∀ j k m:ℤ,‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖ ≤ 4*V*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5)) ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)) *(R k*N m):=by
  intro j k m;have g:=hd k;have hGm':=hq m
  have y1:√(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^2) ≤ 2*(2:O)^(-(k:O)/5)*R k:=by
   have d:(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^2) = ∫ s,(∫ x:R3,‖q6 F k s x‖)^2:=by congr 1;ext s;congr 1;exact iCA ((qq (g.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
   rw[d]
   calc
    √(∫ s,(∫ x:R3,‖q6 F k s x‖)^2)
     ≤ √(4*((2:O)^(-(k:O)/5))^2*∫ s,cF s^2*pz k s):=rSqL g.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:O)^(-(k:O)/5)*R k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xz:√(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^2) ≤ 2*(2:O)^(-(m:O)/5)*N m:=by
   have d:(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^2) = ∫ t,(∫ x:R3,‖q6 G m t x‖)^2:=by congr 1;ext t;congr 1;exact iCA ((qq (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
   rw[d]
   calc
    √(∫ t,(∫ x:R3,‖q6 G m t x‖)^2)
     ≤ √(4*((2:O)^(-(m:O)/5))^2*∫ t,cG t^2*py m t):=rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.1
    _=2*(2:O)^(-(m:O)/5)*N m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have y0:√(∫ s,‖q7 (q6 F k s)‖^2)≤2*(2:O)^(2*(k:O)/5)*R k:=by
   calc
    √(∫ s,‖q7 (q6 F k s)‖^2)
     ≤ √(4*((2:O)^(2*(k:O)/5))^2*∫ s,cF s^2*pz k s):=rSqL g.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:O)^(2*(k:O)/5)*R k:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xy:√(∫ t,‖q7 (q6 G m t)‖^2)≤2*(2:O)^(2*(m:O)/5)*N m:=by
   calc
    √(∫ t,‖q7 (q6 G m t)‖^2)
     ≤ √(4*((2:O)^(2*(m:O)/5))^2*∫ t,cG t^2*py m t):=rSqL hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
    _=2*(2:O)^(2*(m:O)/5)*N m:=by
      rw[rSqM (by positivity),rSqM (by norm_num),
       show √4=2 by rw[show (4:O)=2^2 by norm_num,rSqS (by norm_num)],
       rSqS (by positivity)]
  have xg:‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖ ≤ 4*V*(2:O)^(-(j:O)/2-((k:O)+(m:O))/5)*(R k*N m):=by
   have E:=vy j g.2.2.1 hGm'.2.2.1 (λ s=>(g.2.2.2.2.2.2.1 s).congr (qq (g.2.1 s)).symm) (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qq (hGm'.2.1 t)).symm) (g.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
     dsimp only;congr 1;exact iCA ((qq (g.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
    (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
     dsimp only;congr 1;exact iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   refine E.trans ?_;have y9:(4*π)^(-(3/2:O))≤V:=lML _ _
   calc
    (4*π)^(-(3/2:O))*(2:O)^(-(j:O)/2) *
      √(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^2) *
      √(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^2)
     ≤ V*(2:O)^(-(j:O)/2)*(2*(2:O)^(-(k:O)/5)*R k) *
      (2*(2:O)^(-(m:O)/5)*N m):=by
      gcongr
    _=4*V*((2:O)^(-(j:O)/2)*(2:O)^(-(k:O)/5)*(2:O)^(-(m:O)/5)) *
      (R k*N m):=by ring
    _=4*V*(2:O)^(-(j:O)/2-((k:O)+(m:O))/5)*(R k*N m):=by
      rw[<- rpow_add (by norm_num:(0:O)<2),<- rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have L:∀ (P:O -> L2) (I1 I2:O),Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^2) vl -> Integrable (λ s=>‖P s‖^2) vl -> ASM (λ s=>∫ x:R3,‖(P s:F3) x‖) vl -> ASM (λ s=>‖P s‖) vl -> (∫ s,(∫ x:R3,‖(P s:F3) x‖)^2) ≤ I1 -> (∫ s,‖P s‖^2) ≤ I2 -> 0 ≤ I1->0 ≤ I2 -> Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl /\(∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) ≤ I1^r3*I2^(2/3:O):=by
   intro P I1 I2 h1i h2i h1m h2m h1b x6 v8 hI2;have he:Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^2+‖P s‖^2) vl:=h1i.add h2i
   have us:∀ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O) ≤ (∫ x:R3,‖(P s:F3) x‖)^2+‖P s‖^2:=λ s=>by
    set a:=∫ x:R3,‖(P s:F3) x‖;set b:=‖P s‖;have ha:0≤a:=iN λ _=>nN _;have hb:0≤b:=nN _;rcases le_total a b with h | h
    ·calc
      a^(2/3:O)*b^(4/3:O)≤b^(2/3:O)*b^(4/3:O):=mR (rLP ha h (by norm_num)) (rNN hb _)
      _=b^2:=by
       by_cases hb0:b=0
       ·rw[hb0,rZR (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw[<- rpow_add (lt_of_le_of_ne hb (Ne.symm hb0))];norm_num
      _ ≤ a^2+b^2:=le_add_of_nonneg_left (sN _)
    ·calc
      a^(2/3:O)*b^(4/3:O)≤a^(2/3:O)*a^(4/3:O):=mL (rLP hb h (by norm_num)) (rNN ha _)
      _=a^2:=by
       by_cases ha0:a=0
       ·rw[ha0,rZR (by norm_num),zero_mul,zero_pow (by norm_num)]
       ·rw[<- rpow_add (lt_of_le_of_ne ha (Ne.symm ha0))];norm_num
      _ ≤ a^2+b^2:=le_add_of_nonneg_right (sN _)
   have vk:Integrable (λ s=>(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) vl:=
    he.mono' (((h1m.mA.pow_const _).mul (h2m.mA.pow_const _)).aM) (oF λ s=>by
     rw[rN (mN (rNN (iN λ _=>nN _) _) (rNN (nN _) _))]
     exact us s)
   refine ⟨vk,?_⟩;have vx:Real.HolderConjugate 3 (3/2:O):=by rw[Real.holderConjugate_iff];constructor <;> norm_num
   have xb:=eHld vl vx ((h1m.mA.pow_const (2/3:O)).ennreal_ofReal) ((h2m.mA.pow_const (4/3:O)).ennreal_ofReal);have xa:∫⁻ s,eR ((∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) = eR (∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)):=(eFi vk (oF λ _=>by positivity)).symm
   have vu:(∫⁻ s,(eR ((∫ x:R3,‖(P s:F3) x‖)^(2/3:O)))^(3:O))^r3 ≤ eR (I1^r3):=by
    have d:∀ s,(eR ((∫ x:R3,‖(P s:F3) x‖)^(2/3:O)))^(3:O) = eR ((∫ x:R3,‖(P s:F3) x‖)^2):=λ s=>by rw[eRp,<- rpow_mul (iN λ _=>nN _)];norm_num
    simp_rw [d];rw[<- eFi h1i (oF λ _=>sN _),eRp (iN λ _=>sN _)];exact eRl (rLP (iN λ _=>sN _) h1b (by norm_num))
   have vt:(∫⁻ s,(eR (‖P s‖^(4/3:O)))^(3/2:O))^(1/(3/2:O)) ≤ eR (I2^(2/3:O)):=by
    have d:∀ s,(eR (‖P s‖^(4/3:O)))^(3/2:O)=eR (‖P s‖^2):=λ s=>by rw[eRp,<- rpow_mul (nN _)];norm_num
    simp_rw [d]
    rw[<- eFi h2i (oF λ _=>sN _),
     show (1:O)/(3/2:O)=2/3 by norm_num,
     eRp (iN λ _=>sN _)]
    exact eRl (rLP (iN λ _=>sN _) x6 (by norm_num))
   have vz:eR (∫ s,(∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) ≤ eR (I1^r3*I2^(2/3:O)):=by
    rw[<- xa,eRm (rNN v8 _)]
    have u9:∀ s,eR ((∫ x:R3,‖(P s:F3) x‖)^(2/3:O)*‖P s‖^(4/3:O)) = eR ((∫ x:R3,‖(P s:F3) x‖)^(2/3:O))*eR (‖P s‖^(4/3:O)):=λ s =>
     eRm
    simp_rw [u9];exact xb.trans (mM' vu vt)
   exact (eRle (mN (rNN v8 _) (rNN hI2 _))).mp vz
  have um:=L (λ s=>q7 (q6 F k s)) (4*((2:O)^(-(k:O)/5))^2*∫ s,cF s^2*pz k s) (4*((2:O)^(2*(k:O)/5))^2*∫ s,cF s^2*pz k s) (g.2.2.2.2.2.2.2.2.1.congr (oF λ s=>by
    dsimp only;congr 1;exact iCA ((qq (g.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   g.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ s x=>‖q6 F k s x‖) from cM g.1).stronglyMeasurable.integral_prod_right.aM).congr (oF λ s=>iCA ((qq (g.2.1 s)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   g.2.2.1.aM.norm
   (by
    have d:(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^2)=∫ s,(∫ x:R3,‖q6 F k s x‖)^2:=by congr 1;ext s;congr 1;exact iCA ((qq (g.2.1 s)).mono λ x hx=>by dsimp only;rw[hx])
    rw[d];exact g.2.2.2.2.2.2.2.2.2.2.2.1)
   g.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN (by positivity) (iN λ s=>mN (sN _) (g.2.2.2.2.1 s).1))
   (mN (by positivity) (iN λ s=>mN (sN _) (g.2.2.2.2.1 s).1))
  have ul:=L (λ t=>q7 (q6 G m t)) (4*((2:O)^(-(m:O)/5))^2*∫ t,cG t^2*py m t) (4*((2:O)^(2*(m:O)/5))^2*∫ t,cG t^2*py m t) (hGm'.2.2.2.2.2.2.2.2.1.congr (oF λ t=>by
    dsimp only;congr 1;exact iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.2.2.2.2.2.2.2.2.1
   (((show Msb (uncurry λ t x=>‖q6 G m t x‖) from cM hGm'.1).stronglyMeasurable.integral_prod_right.aM).congr (oF λ t=>iCA ((qq (hGm'.2.1 t)).symm.mono λ x hx=>by dsimp only;rw[hx])))
   hGm'.2.2.1.aM.norm
   (by
    have d:(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^2)=∫ t,(∫ x:R3,‖q6 G m t x‖)^2:=by congr 1;ext t;congr 1;exact iCA ((qq (hGm'.2.1 t)).mono λ x hx=>by dsimp only;rw[hx])
    rw[d];exact hGm'.2.2.2.2.2.2.2.2.2.2.2.1)
   hGm'.2.2.2.2.2.2.2.2.2.2.2.2.2
   (mN (by positivity) (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
   (mN (by positivity) (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have hy:∀ (r:ℤ) (I:O),0 ≤ I -> √((4*((2:O)^(-(r:O)/5))^2*I)^r3 *(4*((2:O)^(2*(r:O)/5))^2*I)^(2/3:O)) = 2*(2:O)^((r:O)/5)*√I:=λ r I hI=>by
   have E:(4*((2:O)^(-(r:O)/5))^2*I)^r3 *(4*((2:O)^(2*(r:O)/5))^2*I)^(2/3:O) = (2*(2:O)^((r:O)/5))^2*I:=by
    rw[mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity),mul_rpow (by positivity) hI,mul_rpow (by norm_num) (by positivity)]
    have v8:I ^ r3*I ^ (2/3:O)=I:=by
     by_cases h0:I=0
     ·rw[h0,rZR (by norm_num),zero_mul]
     ·rw[<- rpow_add (lt_of_le_of_ne hI (Ne.symm h0))];norm_num
    have h4:(4:O)^(1/3:O)*(4:O)^(2/3:O)=4:=by rw[<- rpow_add (by norm_num:(0:O)<4)];norm_num
    have y3:(((2:O)^(-(r:O)/5))^2)^(1/3:O)=(2:O)^(-2*(r:O)/15):=by rw[<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:O)≤2),<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
    have x6:(((2:O)^(2*(r:O)/5))^2)^(2/3:O)=(2:O)^(8*(r:O)/15):=by rw[<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:O)≤2),<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
    have y2:(2:O)^(-2*(r:O)/15)*(2:O)^(8*(r:O)/15)=((2:O)^((r:O)/5))^2:=by rw[<- rpow_add (by norm_num:(0:O)<2),<- rpow_natCast _ 2,<- rpow_mul (by norm_num:(0:O)≤2)];congr 1;ring
    rw[y3,x6]
    calc
     (4:O)^r3*(2:O)^(-2*(r:O)/15)*I ^ r3 *
       ((4:O)^(2/3:O)*(2:O)^(8*(r:O)/15)*I ^ (2/3:O))
      = ((4:O)^r3*(4:O)^(2/3:O)) *
       ((2:O)^(-2*(r:O)/15)*(2:O)^(8*(r:O)/15)) *
       (I ^ (1/3:O)*I ^ (2/3:O)):=by ring
     _=4*((2:O)^((r:O)/5))^2*I:=by rw[h4,y2,v8]
     _=(2*(2:O)^((r:O)/5))^2*I:=by ring
   rw[E,rSqM (sN _),rSqS (by positivity)]
  have x3:√(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^(2/3:O) *‖q7 (q6 F k s)‖^(4/3:O))≤2*(2:O)^((k:O)/5)*R k:=(rSqL um.2).trans_eq (hy k _ (iN λ s=>mN (sN _) (g.2.2.2.2.1 s).1));have x2:√(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^(2/3:O) *‖q7 (q6 G m t)‖^(4/3:O))≤2*(2:O)^((m:O)/5)*N m:=(rSqL ul.2).trans_eq (hy m _ (iN λ t=>mN (sN _) (hGm'.2.2.2.2.1 t).1))
  have xf:‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖ ≤ 4*V*(2:O)^(3*(j:O)/4+((k:O)+2*(m:O))/5)*(R k*N m):=by
   have h2:=hTj_32_2 j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t)) g.2.2.1 hGm'.2.2.1 (λ s=>(g.2.2.2.2.2.2.1 s).congr (qq (g.2.1 s)).symm) um.1 hGm'.2.2.2.2.2.2.2.2.2.2.1;refine h2.trans ?_;have y8:C32≤V:=(lML _ _).trans (lMR _ _)
   calc
    C32*(2:O)^(3*(j:O)/4) *
      √(∫ s,(∫ x:R3,‖((q7 (q6 F k s):L2):F3) x‖)^(2/3:O) *
       ‖q7 (q6 F k s)‖^(4/3:O)) *
      √(∫ t,‖q7 (q6 G m t)‖^2)
     ≤ V*(2:O)^(3*(j:O)/4)*(2*(2:O)^((k:O)/5)*R k) *
      (2*(2:O)^(2*(m:O)/5)*N m):=by gcongr
    _=4*V*((2:O)^(3*(j:O)/4)*(2:O)^((k:O)/5)*(2:O)^(2*(m:O)/5)) *
      (R k*N m):=by ring
    _=4*V*(2:O)^(3*(j:O)/4+((k:O)+2*(m:O))/5)*(R k*N m):=by
      rw[<- rpow_add (by norm_num:(0:O)<2),<- rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have xe:‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖ ≤ 4*V*(2:O)^(3*(j:O)/4+(2*(k:O)+(m:O))/5)*(R k*N m):=by
   have h3:=hTj_2_32 j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t)) g.2.2.1 hGm'.2.2.1 g.2.2.2.2.2.2.2.2.2.2.1 (λ t=>(hGm'.2.2.2.2.2.2.1 t).congr (qq (hGm'.2.1 t)).symm) ul.1;refine h3.trans ?_;have y7:C23≤V:=(lMR _ _).trans (lMR _ _)
   calc
    C23*(2:O)^(3*(j:O)/4) *
      √(∫ s,‖q7 (q6 F k s)‖^2) *
      √(∫ t,(∫ x:R3,‖((q7 (q6 G m t):L2):F3) x‖)^(2/3:O) *
       ‖q7 (q6 G m t)‖^(4/3:O))
     ≤ V*(2:O)^(3*(j:O)/4)*(2*(2:O)^(2*(k:O)/5)*R k) *
      (2*(2:O)^((m:O)/5)*N m):=by gcongr
    _=4*V*((2:O)^(3*(j:O)/4)*(2:O)^(2*(k:O)/5)*(2:O)^((m:O)/5)) *
      (R k*N m):=by ring
    _=4*V*(2:O)^(3*(j:O)/4+(2*(k:O)+(m:O))/5)*(R k*N m):=by
      rw[<- rpow_add (by norm_num:(0:O)<2),<- rpow_add (by norm_num:(0:O)<2)]
      congr 2;ring
  have x0:‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖ ≤ 4*V*(2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)*(R k*N m):=by
   rcases le_total (k:O) (m:O) with hkm | hmk
   ·rw[min_eq_left hkm,show (k:O)+(m:O)+(k:O)=2*(k:O)+(m:O) by ring];exact xe
   ·rw[min_eq_right hmk,show (k:O)+(m:O)+(m:O)=(k:O)+2*(m:O) by ring];exact xf
  rw[mul_min_of_nonneg _ _ (by positivity),min_mul_of_nonneg _ _ (mN (rSqN _) (rSqN _))];exact le_min xg x0
 let FK:ℕ->O->F3:=λ K₀ s x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 F k s x;let GK:ℕ->O->F3:=λ K₀ t x=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q6 G m t x
 have C:∀ K₀ s,q7 (FK K₀ s)=∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 F k s):=λ K₀ s =>
  zL _ _ (λ k _=>(hd k).2.1 s)
 have B:∀ K₀ t,q7 (GK K₀ t)=∑ m∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 G m t):=λ K₀ t =>
  zL _ _ (λ m _=>(hq m).2.1 t)
 have pc:∀ J₀ K₀:ℕ,‖∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q7 (FK K₀ s)) (λ t=>q7 (GK K₀ t))‖ ≤ C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by
  intro J₀ K₀;set SJ:=fIcc (-(J₀:ℤ)) J₀;set o:=fIcc (-(K₀:ℤ)) K₀
  have pe:∀ j:ℤ,Tj j (λ s=>q7 (FK K₀ s)) (λ t=>q7 (GK K₀ t)) = ∑ k∈o,∑ m∈o,Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t)):=by
   intro j;unfold Tj
   have ux:∀ t:O,(∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q7 (FK K₀ s)),q0 (-t) (q7 (GK K₀ t))⟫_ℂ) = ∑ k∈o,∑ m∈o,∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ:=by
    intro t;have xn:∀ s,⟪q0 (-s) (q7 (FK K₀ s)),q0 (-t) (q7 (GK K₀ t))⟫_ℂ = ∑ k∈o,∑ m∈o,⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ:=λ s=>by rw[C,B,map_sum,map_sum,sum_inner];refine fSC rfl λ k _=>inner_sum _ _ _
    simp_rw [xn]
    have pa:∀ k∈o,∀ m∈o,IgO (λ s=>⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=λ k _ m _=>by
     have T:ASM (λ s=>⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ) (vl.restrict (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j))):=(q5 (hd k).2.2.1.aM.restrict).inner aestronglyMeasurable_const;have he:IgO (λ s=>‖q7 (q6 G m t)‖*‖q7 (q6 F k s)‖) (Ioc (t-(2:O)^(j+1)) (t-(2:O)^j)) vl:=((hd k).2.2.1.norm.const_mul ‖q7 (q6 G m t)‖).integrableOn
     exact he.mono' T (oF λ s =>
      calc
       ‖⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ‖
        ≤ ‖q0 (-s) (q7 (q6 F k s))‖*‖q0 (-t) (q7 (q6 G m t))‖:=nILN _ _
       _=‖q7 (q6 G m t)‖*‖q7 (q6 F k s)‖:=by rw[(q0 (-s)).norm_map,(q0 (-t)).norm_map,mCm])
    rw[intFS o (λ k hk=>iFS o (λ m hm=>pa k hk m hm))];refine fSC rfl λ k hk=>intFS o (λ m hm=>pa k hk m hm)
   simp_rw [ux]
   have hl:∀ k∈o,∀ m∈o,Integrable (λ t=>∫ s in Ioc (t-(2:O)^(j+1)) (t-(2:O)^j),⟪q0 (-s) (q7 (q6 F k s)),q0 (-t) (q7 (q6 G m t))⟫_ℂ) vl:=λ k _ m _=>by
    set D:Set (O × O):={z | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)};have xj:MsS D:=(mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC)
    have vp:Integrable (λ z:O × O =>
      D.indicator (λ z=>⟪q0 (-z.2) (q7 (q6 F k z.2)),q0 (-z.1) (q7 (q6 G m z.1))⟫_ℂ) z)
      (vl.prod vl):=by
     have T:ASM (λ z:O × O =>
       D.indicator (λ z=>⟪q0 (-z.2) (q7 (q6 F k z.2)),q0 (-z.1) (q7 (q6 G m z.1))⟫_ℂ) z)
       (vl.prod vl):=
      (AEStronglyMeasurable.inner (𝕜:=Cc) (q5 (hd k).2.2.1.aM).comp_snd (q5 (hq m).2.2.1.aM).comp_fst).indicator xj
     refine ((hq m).2.2.1.norm.mul_prod (hd k).2.2.1.norm).mono' T (oF λ z=>?_)
     by_cases hz:z∈D
     ·rw[iM hz]
      calc
       _ ≤ ‖q0 (-z.2) (q7 (q6 F k z.2))‖*‖q0 (-z.1) (q7 (q6 G m z.1))‖:=nILN _ _
       _=‖q7 (q6 G m z.1)‖*‖q7 (q6 F k z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
     ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
    refine vp.integral_prod_left.congr (oF λ t=>?_);dsimp only;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,D,mSO,mem_Ioc];have pb:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨E,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP h,iP (pb.mp h)]
    ·rw[iNg h,iNg (λ h'=>h (pb.mpr h'))]
   rw[intFS o (λ k hk=>iFS o (λ m hm=>hl k hk m hm))];refine fSC rfl λ k hk=>intFS o (λ m hm=>hl k hk m hm)
  calc
   ‖∑ j∈SJ,Tj j (λ s=>q7 (FK K₀ s)) (λ t=>q7 (GK K₀ t))‖
    = ‖∑ k∈o,∑ m∈o,∑ j∈SJ,
      Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖:=by
     congr 1
     simp_rw [pe]
     rw[Finset.sum_comm]
     refine fSC rfl λ k _=>Finset.sum_comm
   _ ≤ ∑ k∈o,∑ m∈o,∑ j∈SJ,
      ‖Tj j (λ s=>q7 (q6 F k s)) (λ t=>q7 (q6 G m t))‖:=by
     refine (norm_sum_le _ _).trans (fSL λ k _=>?_)
     exact (norm_sum_le _ _).trans (fSL λ m _=>norm_sum_le _ _)
   _ ≤ ∑ k∈o,∑ m∈o,∑ j∈SJ,
      (4*V*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5))
       ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)) *
       (R k*N m)):=
     fSL λ k _=>fSL λ m _=>fSL λ j _=>pt j k m
   _ ≤ ∑ k∈o,∑ m∈o,(4*V*7)*((2:O)^(-|(k:O)-(m:O)|/25)*(R k*N m)):=by
     refine fSL λ k _=>fSL λ m _=>?_
     have vo:(∑ j∈SJ,
       4*V*min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5))
        ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5)) *
        (R k*N m)) =
       (4*V)*(∑ j∈SJ,
        min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5))
         ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))) *
        (R k*N m):=by
      rw[<- Finset.sum_mul,<- fMS]
     rw[vo]
     have vs:=vh SJ k m
     calc
      (4*V)*(∑ j∈SJ,
        min ((2:O)^(-(j:O)/2-((k:O)+(m:O))/5))
         ((2:O)^(3*(j:O)/4+((k:O)+(m:O)+min (k:O) (m:O))/5))) *
        (R k*N m)
       ≤ (4*V)*(7*(2:O)^(-|(k:O)-(m:O)|/25))*(R k*N m):=by
        have vc:0≤R k*N m:=mN (rSqN _) (rSqN _)
        exact mR (mL vs (by positivity)) vc
      _=(4*V*7)*((2:O)^(-|(k:O)-(m:O)|/25)*(R k*N m)):=by ring
   _=(4*V*7)*∑ k∈o,∑ m∈o,(2:O)^(-|(k:O)-(m:O)|/25)*(R k*N m):=by rw[fMS];refine fSC rfl λ k _=>(fMS _ _ _).symm
   _ ≤ (4*V*7)*(80*√(∑ k∈o,R k^2)*√(∑ m∈o,N m^2)):=mL (vw K₀ (λ _=>rSqN _) (λ _=>rSqN _)) (by positivity)
   _ ≤ C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by
     have E:=rSqL (u6 K₀);have h2:=rSqL (u5 K₀);dsimp only[C_KT]
     calc
      (4*V*7)*(80*√(∑ k∈o,R k^2)*√(∑ m∈o,N m^2))
       = (4*V*7*80)*√(∑ k∈o,R k^2)*√(∑ m∈o,N m^2):=by ring
      _ ≤ (4*V*7*80) *
        √(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *
        √(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by gcongr
 have ur:∀ K₀:ℕ,‖∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q7 (FK K₀ s)),q0 (-t) (q7 (GK K₀ t))⟫_ℂ‖ ≤ C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by
  intro K₀;set o:=fIcc (-(K₀:ℤ)) K₀
  have h7:Integrable (λ s=>q7 (FK K₀ s)) vl:=by
   have d:(λ s=>q7 (FK K₀ s))=λ s=>∑ k∈o,q7 (q6 F k s):=funext (C K₀);rw[d];exact iFS o λ k _=>(hd k).2.2.1
  have h6:Integrable (λ t=>q7 (GK K₀ t)) vl:=by
   have d:(λ t=>q7 (GK K₀ t))=λ t=>∑ m∈o,q7 (q6 G m t):=funext (B K₀);rw[d];exact iFS o λ m _=>(hq m).2.2.1
  have pv:∀ s∉Icc a b,q7 (FK K₀ s)=0:=λ s hs=>by
   have h0:FK K₀ s=0:=by
    ext x;dsimp only[FK];exact fSZ λ k _=>by simp[q6,hFsupp s hs]
   rw[h0,zm]
  have pu:∀ t∉Icc a b,q7 (GK K₀ t)=0:=λ t ht=>by
   have h0:GK K₀ t=0:=by
    ext x;dsimp only[GK];exact fSZ λ m _=>by simp[q6,hGsupp t ht]
   rw[h0,zm]
  let Φ:O × O->Cc:=λ z=>⟪q0 (-z.2) (q7 (FK K₀ z.2)),q0 (-z.1) (q7 (GK K₀ z.1))⟫_ℂ
  have hΦ_int:Integrable Φ (vl.prod vl):=by
   have T:ASM Φ (vl.prod vl):=AEStronglyMeasurable.inner (q5 h7.aM).comp_snd (q5 h6.aM).comp_fst;refine (h6.norm.mul_prod h7.norm).mono' T (oF λ z=>?_)
   calc
    ‖Φ z‖≤‖q0 (-z.2) (q7 (FK K₀ z.2))‖*‖q0 (-z.1) (q7 (GK K₀ z.1))‖:=nILN _ _
    _=‖q7 (GK K₀ z.1)‖*‖q7 (FK K₀ z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
  let DJ:ℕ->Set (O × O):=λ J₀=>{z | (2:O)^(-(J₀:ℤ))≤z.1-z.2/\z.1-z.2<(2:O)^((J₀:ℤ)+1)};let hg:Set (O × O):={z | 0<z.1-z.2}
  have x4:∀ J₀,MsS (DJ J₀):=λ J₀ =>
   (mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC)
  have un:MsS hg:=mLt mC (mFst.sub mSnd)
  have u4:∀ J₀:ℕ,∑ j∈fIcc (-(J₀:ℤ)) J₀,Tj j (λ s=>q7 (FK K₀ s)) (λ t=>q7 (GK K₀ t)) = ∫ z:O × O,(DJ J₀).indicator Φ z ∂(vl.prod vl):=by
   intro J₀;let Dj:ℤ->Set (O × O):=λ j=>{z | (2:O)^j≤z.1-z.2/\z.1-z.2<(2:O)^(j+1)}
   have uo:∀ j,MsS (Dj j):=λ j =>
    (mLe mC (mFst.sub mSnd)).inter (mLt (mFst.sub mSnd) mC)
   have ps:∀ j:ℤ,Tj j (λ s=>q7 (FK K₀ s)) (λ t=>q7 (GK K₀ t)) = ∫ z:O × O,(Dj j).indicator Φ z ∂(vl.prod vl):=λ j=>by
    rw[integral_prod _ (hΦ_int.indicator (uo j))];unfold Tj;congr 1;ext t;rw[<- iInd mIoc];congr 1;ext s;simp only[indicator,Dj,Φ,mSO,mem_Ioc];have pb:((2:O)^j≤t-s/\t-s<(2:O)^(j+1)) ↔(t-(2:O)^(j+1)<s/\s≤t-(2:O)^j):=by constructor <;> intro ⟨E,h2⟩ <;> constructor <;> linarith
    by_cases h:(2:O)^j≤t-s/\t-s<(2:O)^(j+1)
    ·rw[iP (pb.mp h),iP h]
    ·rw[iNg (λ h'=>h (pb.mpr h')),iNg h]
   simp_rw [ps];rw[<- intFS _ (λ j _=>hΦ_int.indicator (uo j))];congr 1;ext z
   by_cases hz:z∈DJ J₀
   ·rw[iM hz]
    have W:0<z.1-z.2:=lt_of_lt_of_le (by positivity) hz.1;set j0:ℤ:=Int.floor (Real.logb 2 (z.1-z.2))
    have ug:j0∈fIcc (-(J₀:ℤ)) J₀:=by
     rw[Finset.mem_Icc];have ho:∀ n:ℤ,Real.logb 2 ((2:O)^n)=(n:O):=λ n=>by rw[<- rpow_intCast,Real.logb_rpow (by norm_num) (by norm_num)]
     have vr:(-(J₀:ℤ):O)≤Real.logb 2 (z.1-z.2):=by
      have:=Real.logb_le_logb_of_le (by norm_num:(1:O)<2) (by positivity) hz.1
      rw[ho] at this;push_cast at this ⊢;exact this
     have vq:Real.logb 2 (z.1-z.2)<((J₀:ℤ)+1:O):=by
      have:=Real.logb_lt_logb (by norm_num:(1:O)<2) W hz.2
      rw[ho] at this;push_cast at this ⊢;exact this
     exact ⟨Int.le_floor.mpr (by exact_mod_cast vr),Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by exact_mod_cast vq))⟩
    have pi:z∈Dj j0:=by
     refine ⟨?_,?_⟩
     ·have E:(j0:O)≤Real.logb 2 (z.1-z.2):=Int.floor_le _
      have h2:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)≤2) E;rwa [rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) W] at h2
     ·have E:Real.logb 2 (z.1-z.2)<(j0:O)+1:=Int.lt_floor_add_one _
      have h2:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) E;rwa [Real.rpow_logb (by norm_num) (by norm_num) W,<- show ((j0+1:ℤ):O)=(j0:O)+1 by push_cast;ring,rpow_intCast] at h2
    rw[Finset.sum_eq_single j0]
    ·rw[iM pi]
    ·intro j _ hne
     rw[iNM];intro hzj;rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have U:j+1≤j0:=iA1 hlt
      have:(2:O)^(j+1)≤(2:O)^j0:=zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) U
      linarith [hzj.2,pi.1]
     ·have U:j0+1≤j:=iA1 hgt
      have:(2:O)^(j0+1)≤(2:O)^j:=zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) U
      linarith [pi.2,hzj.1]
    ·intro hnot;exact absurd ug hnot
   ·rw[iNM hz]
    refine fSZ λ j hj=>?_;rw[iNM];intro hzj;apply hz;rw[Finset.mem_Icc] at hj;exact ⟨(zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) hj.1).trans hzj.1,lt_of_lt_of_le hzj.2 (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) (by omega))⟩
  have uv:Tendsto (λ J₀:ℕ=>∫ z:O × O,(DJ J₀).indicator Φ z ∂(vl.prod vl)) atTop (𝓝 (∫ z:O × O,hg.indicator Φ z ∂(vl.prod vl))):=by
   refine tDOM (λ z=>‖Φ z‖) (λ J₀=>(hΦ_int.indicator (x4 J₀)).aM) hΦ_int.norm (λ J₀=>oF λ z=>by
     by_cases hz:z∈DJ J₀ <;> simp[indicator,hz])
    (oF λ z=>?_)
   by_cases hz:z∈hg
   ·rw[iM hz]
    change Tendsto _ _ _;have hz':0<z.1-z.2:=hz;obtain ⟨N1,hN1⟩:=exists_nat_gt (z.1-z.2);obtain ⟨N2,hN2⟩:=exists_nat_gt ((z.1-z.2)⁻¹);refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N1 N2,λ J₀ hJ₀=>?_⟩)
    have ua:z∈DJ J₀:=by
     have E:(2:O)^(-(J₀:ℤ))≤z.1-z.2:=by
      have xw:(N2:O)≤(J₀:O):=by exact_mod_cast (lMR N1 N2).trans hJ₀
      have vi:(J₀:O)<(2:O)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have uh:(z.1-z.2)⁻¹<(2:O)^J₀:=lt_trans (lt_of_lt_of_le hN2 xw) vi;rw[zpow_neg,zpow_natCast];exact le_of_lt ((inv_lt_comm₀ hz' (by positivity:(0:O)<(2:O)^J₀)).mp uh)
     have h2:z.1-z.2<(2:O)^((J₀:ℤ)+1):=by
      have ya:(N1:O)≤(J₀:O):=by exact_mod_cast (lML N1 N2).trans hJ₀
      have vi:(J₀:O)<(2:O)^J₀:=by
       have:=Nat.lt_two_pow_self (n:=J₀);exact_mod_cast this
      have xo:(2:O)^J₀≤(2:O)^((J₀:ℤ)+1):=by rw[zpow_add_one₀ (by norm_num:(2:O)≠0),zpow_natCast];linarith [pow_pos (by norm_num:(0:O)<2) J₀]
      linarith
     exact ⟨E,h2⟩
    dsimp only;rw[iM ua]
   ·rw[iNM hz]
    refine tendsto_const_nhds.congr λ J₀=>?_;rw[iNM];intro ua;exact hz (lt_of_lt_of_le (by positivity) ua.1)
  have pw:∫ z:O × O,hg.indicator Φ z ∂(vl.prod vl) = ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q7 (FK K₀ s)),q0 (-t) (q7 (GK K₀ t))⟫_ℂ:=by
   rw[integral_prod _ (hΦ_int.indicator un),<- iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,<- iInd mIoo]
    have v0:(λ s=>hg.indicator Φ (t,s)) =ᵐ[vl] (Ioo a t).indicator (λ s=>⟪q0 (-s) (q7 (FK K₀ s)),q0 (-t) (q7 (GK K₀ t))⟫_ℂ):=by
     have x1:∀ᵐ s:O ∂vl,s≠a:=by rw[ae_iff];simp
     filter_upwards [x1] with s hsa;simp only[indicator,hg,Φ,mSO,mem_Ioo]
     by_cases hst:s<t
     ·rw[iP (sub_pos.mpr hst)]
      by_cases hsa':a<s
      ·rw[iP ⟨hsa',hst⟩]
      ·rw[iNg (λ h=>hsa' h.1)]
       have uq:s∉Icc a b:=λ hs=>hsa (le_antisymm (not_lt.mp hsa') hs.1);rw[pv s uq,map_zero,inner_zero_left]
     ·rw[iNg (λ h=>hst (sub_pos.mp h)),iNg (λ h=>hst h.2)]
    exact iCA v0
   ·rw[iNM ht]
    have h0:∀ s,hg.indicator Φ (t,s)=0:=λ s=>by
     by_cases h:(t,s)∈hg
     ·rw[iM h];dsimp only[Φ];rw[pu t ht,map_zero,inner_zero_right]
     ·rw[iNM h]
    simp[h0]
  rw[<- pw];have pk:=uv.norm;refine le_of_tendsto pk (oF λ J₀=>?_);rw[<- u4 J₀];exact pc J₀ K₀
 let Φfull:O × O->Cc:=λ z=>⟪q0 (-z.2) (q7 (F z.2)),q0 (-z.1) (q7 (G z.1))⟫_ℂ;let ΦK:ℕ->O × O->Cc:=λ K₀ z=>⟪q0 (-z.2) (q7 (FK K₀ z.2)),q0 (-z.1) (q7 (GK K₀ z.1))⟫_ℂ;have p4:Integrable (λ s=>q7 (F s)) vl:=hFL1.mono' (qd hFm hF2).aM (oF λ _=>lR);have p1:Integrable (λ t=>q7 (G t)) vl:=hGL1.mono' (qd hGm hG2).aM (oF λ _=>lR)
 have pp:∀ (H:O->F3) (K₀:ℕ) (s:O) (x:R3),‖∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x‖≤‖H s x‖:=λ H K₀ s x=>by
  set c:O:=(∫ y:R3,‖H s y‖^r65)^(5/6:O)
  by_cases hcs:0<c
  ·by_cases hfx:H s x=0
   ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x=0:=λ k _=>by
     dsimp only[q6];split_ifs <;> [exact hfx;rfl]
    rw[fSZ h0,hfx]
   ·have W:0<‖H s x‖:=norm_pos_iff.mpr hfx
    set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/c))
    have u2:∀ k:ℤ,k≠k0->q6 H k s x=0:=λ k hne=>by
     dsimp only[q6];rw[iNg];rintro ⟨_,E,h2⟩
     have uf:(2:O)^k0*c≤‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)≤2) (Int.floor_le (Real.logb 2 (‖H s x‖/c)))
      rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos W hcs)] at this;exact (le_div_iff₀ hcs).mp this
     have ue:‖H s x‖<(2:O)^(k0+1)*c:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/c)))
      rw[Real.rpow_logb (by norm_num) (by norm_num) (div_pos W hcs),<- show ((k0+1:ℤ):O)=(k0:O)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     rcases lt_or_gt_of_ne hne with hlt | hgt
     ·have U:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) (iA1 hlt)) hcs.le
      linarith
     ·have U:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) (iA1 hgt)) hcs.le
      linarith
    by_cases hk0:k0∈fIcc (-(K₀:ℤ)) K₀
    ·rw[Finset.sum_eq_single k0 (λ k _ hne=>u2 k hne) (λ h=>absurd hk0 h)]
     dsimp only[q6];split_ifs
     ·exact lR
     ·rw[nZ];exact nN _
    ·rw[fSZ (λ k hk=>u2 k (λ d=>hk0 (d ▸ hk))),nZ]
     exact nN _
  ·have h0:∀ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x=0:=λ k _=>by
    dsimp only[q6];rw[iNg (λ h=>hcs h.1)]
   rw[fSZ h0,nZ];exact nN _
 have h5:∀ (H:O->F3) (hH2:∀ s,MemLp (H s) 2 vl) (hHk2:∀ k s,MemLp (q6 H k s) 2 vl) (K₀:ℕ) (s:O),‖q7 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x)‖≤‖q7 (H s)‖:=λ H hH2 hHk2 K₀ s=>by
  have hn:MemLp (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x) 2 vl:=memLp_finset_sum _ λ k _=>hHk2 k s
  have x9:‖q7 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x)‖^2≤‖q7 (H s)‖^2:=by
   rw[wh hn,wh (hH2 s)]
   exact iMo hn.norm.integrable_sq (hH2 s).norm.integrable_sq λ x =>
    pLP (nN _) (pp H K₀ s x) 2
  nlinarith [nN (q7 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x)),nN (q7 (H s))]
 have Z:∀ (H:O->F3) (hH2:∀ s,MemLp (H s) 2 vl) (hH65:∀ s,Integrable (λ x:R3=>‖H s x‖^r65) vl) (hHk2:∀ k s,MemLp (q6 H k s) 2 vl) (s:O),Tendsto (λ K₀:ℕ=>q7 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x)) atTop (𝓝 (q7 (H s))):=by
  intro H hH2 hH65 hHk2 s;let HK:ℕ->F3:=λ K₀ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x;set c:O:=(∫ x:R3,‖H s x‖^r65)^(5/6:O);rw[tendsto_iff_norm_sub_tendsto_zero]
  by_cases hcs:0<c
  ·have x9:∀ K₀:ℕ,‖q7 (HK K₀)-q7 (H s)‖^2=∫ x:R3,‖HK K₀ x-H s x‖^2:=λ K₀=>by
    have hn:MemLp (HK K₀) 2 vl:=memLp_finset_sum _ λ k _=>hHk2 k s;have hw:MemLp (λ x=>HK K₀ x-H s x) 2 vl:=hn.sub (hH2 s);have d:q7 (HK K₀)-q7 (H s)=q7 (λ x=>HK K₀ x-H s x):=by apply Lp.ext;filter_upwards [Lp.coeFn_sub (q7 (HK K₀)) (q7 (H s)),qq hn,qq (hH2 s),qq hw] with x E h2 h3 h4;rw[E,Pi.sub_apply,h2,h3,h4]
    rw[d,wh hw]
   have u8:Tendsto (λ K₀:ℕ=>∫ x:R3,‖HK K₀ x-H s x‖^2) atTop (𝓝 0):=by
    have h0:(0:O)=∫ _x:R3,(0:O):=by simp
    rw[h0]
    refine tDOM (λ x=>4*‖H s x‖^2) (λ K₀=>((memLp_finset_sum _ λ k _=>hHk2 k s).sub (hH2 s)).norm.integrable_sq.aM) ((hH2 s).norm.integrable_sq.const_mul 4) (λ K₀=>oF λ x=>by
      rw[rN (sN _)];have U:‖HK K₀ x-H s x‖≤2*‖H s x‖:=(nS _ _).trans (by linarith [pp H K₀ s x])
      nlinarith [pLP (nN _) U 2])
     (oF λ x=>?_)
    by_cases hfx:H s x=0
    ·refine tendsto_const_nhds.congr λ K₀=>?_
     have h0':HK K₀ x=0:=fSZ λ k _=>by dsimp only[q6];split_ifs <;> [exact hfx;rfl]
     simp[h0',hfx]
    ·have W:0<‖H s x‖:=norm_pos_iff.mpr hfx
     set k0:ℤ:=Int.floor (Real.logb 2 (‖H s x‖/c));refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k0.natAbs,λ K₀ hK₀=>?_⟩);have ud:k0∈fIcc (-(K₀:ℤ)) K₀:=by rw[Finset.mem_Icc];omega
     have uf:(2:O)^k0*c≤‖H s x‖:=by
      have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:O)≤2) (Int.floor_le (Real.logb 2 (‖H s x‖/c)))
      rw[rpow_intCast,Real.rpow_logb (by norm_num) (by norm_num) (div_pos W hcs)] at this;exact (le_div_iff₀ hcs).mp this
     have ue:‖H s x‖<(2:O)^(k0+1)*c:=by
      have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:O)<2) (Int.lt_floor_add_one (Real.logb 2 (‖H s x‖/c)))
      rw[Real.rpow_logb (by norm_num) (by norm_num) (div_pos W hcs),<- show ((k0+1:ℤ):O)=(k0:O)+1 by push_cast;ring,rpow_intCast] at this
      exact (div_lt_iff₀ hcs).mp this
     have v9:HK K₀ x=H s x:=by
      dsimp only[HK];rw[Finset.sum_eq_single k0]
      ·dsimp only[q6];rw[iP ⟨hcs,uf,ue⟩]
      ·intro k _ hne
       dsimp only[q6];rw[iNg];rintro ⟨_,E,h2⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
       ·have U:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) (iA1 hlt)) hcs.le
        linarith
       ·have U:=mR (zpow_le_zpow_right₀ (by norm_num:(1:O)≤2) (iA1 hgt)) hcs.le
        linarith
      ·intro h;exact absurd ud h
     simp[v9]
   have u7:=(Real.continuous_sqrt.tendsto 0).comp u8;rw[rSZ] at u7;exact u7.congr λ K₀=>by dsimp only[Function.comp_apply];rw[<- x9 K₀,rSqS (nN _)]
  ·have xt:∫ x:R3,‖H s x‖^r65=0:=by
    have xp:0≤∫ x:R3,‖H s x‖^r65:=iN λ _=>rNN (nN _) _
    by_contra hne
    exact hcs (rpow_pos_of_pos (lt_of_le_of_ne xp (Ne.symm hne)) _)
   have xh:H s =ᵐ[vl] 0:=by
    have h:=(integral_eq_zero_iff_of_nonneg (λ _=>rNN (nN _) _) (hH65 s)).mp xt;filter_upwards [h] with x hx;simp only[Pi.zero_apply] at hx ⊢
    by_contra hne
    exact (rpow_pos_of_pos (norm_pos_iff.mpr hne) r65).ne' hx
   have xx:q7 (H s)=0:=by apply Lp.ext;filter_upwards [qq (hH2 s),xh,Lp.coeFn_zero Cc 2 (vl:Measure R3)] with x E h2 h3;rw[E,h2,h3]
   have xi:∀ K₀,q7 (HK K₀)=0:=λ K₀=>by
    have h0:HK K₀=0:=by ext x;exact fSZ λ k _=>by dsimp only[q6];rw[iNg (λ h=>hcs h.1)]
    rw[h0,zm]
   have x7:(λ K₀:ℕ=>‖q7 (λ x=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q6 H k s x)-q7 (H s)‖) = λ _=>0:=funext λ K₀=>by change ‖q7 (HK K₀)-q7 (H s)‖=0;rw[xi K₀,xx,sub_self,nZ]
   rw[x7];exact tendsto_const_nhds
 have p6:∀ K₀ s,‖q7 (FK K₀ s)‖≤‖q7 (F s)‖:=h5 F hF2 (λ k s=>(hd k).2.1 s);have p3:∀ K₀ t,‖q7 (GK K₀ t)‖≤‖q7 (G t)‖:=h5 G hG2 (λ m t=>(hq m).2.1 t);have p5:∀ s:O,Tendsto (λ K₀=>q7 (FK K₀ s)) atTop (𝓝 (q7 (F s))):=Z F hF2 hF65 (λ k s=>(hd k).2.1 s);have p2:∀ t:O,Tendsto (λ K₀=>q7 (GK K₀ t)) atTop (𝓝 (q7 (G t))):=Z G hG2 hG65 (λ m t=>(hq m).2.1 t);let M:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};have pd:MsS M:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst))
 have uu:Tendsto (λ K₀:ℕ=>∫ z:O × O,M.indicator (ΦK K₀) z ∂(vl.prod vl)) atTop (𝓝 (∫ z:O × O,M.indicator Φfull z ∂(vl.prod vl))):=by
  refine tDOM (λ z=>‖q7 (G z.1)‖*‖q7 (F z.2)‖) (λ K₀=>?_) (hGL1.mul_prod hFL1) (λ K₀=>oF λ z=>?_) (oF λ z=>?_)
  ·have vb:ASM (λ s=>q7 (FK K₀ s)) vl:=by
    have d:(λ s=>q7 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 F k s):=funext (C K₀);rw[d];exact (iFS _ λ k _=>(hd k).2.2.1).aM
   have va:ASM (λ t=>q7 (GK K₀ t)) vl:=by
    have d:(λ t=>q7 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 G m t):=funext (B K₀);rw[d];exact (iFS _ λ m _=>(hq m).2.2.1).aM
   exact (AEStronglyMeasurable.inner (q5 vb).comp_snd (q5 va).comp_fst).indicator pd
  ·by_cases hz:z∈M
   ·rw[iM hz]
    calc
     ‖ΦK K₀ z‖
      ≤ ‖q0 (-z.2) (q7 (FK K₀ z.2))‖*‖q0 (-z.1) (q7 (GK K₀ z.1))‖:=nILN _ _
     _=‖q7 (GK K₀ z.1)‖*‖q7 (FK K₀ z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
     _ ≤ ‖q7 (G z.1)‖*‖q7 (F z.2)‖:=mul_le_mul (p3 K₀ z.1) (p6 K₀ z.2) (nN _) (nN _)
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  ·by_cases hz:z∈M
   ·simp only[iM hz,ΦK,Φfull]
    have E:Tendsto (λ K₀=>q0 (-z.2) (q7 (FK K₀ z.2))) atTop (𝓝 (q0 (-z.2) (q7 (F z.2)))):=((q0 (-z.2)).continuous.tendsto _).comp (p5 z.2);have h2:Tendsto (λ K₀=>q0 (-z.1) (q7 (GK K₀ z.1))) atTop (𝓝 (q0 (-z.1) (q7 (G z.1)))):=((q0 (-z.1)).continuous.tendsto _).comp (p2 z.1);exact E.inner h2
   ·simp[iNM hz]
 have hi:∀ (P Q:O -> L2),Integrable P vl->Integrable Q vl -> ∫ z:O × O,M.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z ∂(vl.prod vl) = ∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (P s),q0 (-t) (Q t)⟫_ℂ:=by
  intro P Q hP hQ
  have pj:Integrable (λ z:O × O =>
    M.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) z) (vl.prod vl):=by
   have T:=(AEStronglyMeasurable.inner (𝕜:=Cc) (q5 hP.aM).comp_snd (q5 hQ.aM).comp_fst).indicator pd;refine (hQ.norm.mul_prod hP.norm).mono' T (oF λ z=>?_)
   by_cases hz:z∈M
   ·rw[iM hz]
    calc
     _ ≤ ‖q0 (-z.2) (P z.2)‖*‖q0 (-z.1) (Q z.1)‖:=nILN _ _
     _=‖Q z.1‖*‖P z.2‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
   ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
  rw[integral_prod _ pj,<- iInd mIcc];congr 1;ext t
  by_cases ht:t∈Icc a b
  ·rw[iM ht,<- iInd mIoo]
   congr 1;ext s;simp only[indicator,M,mSO,ht,true_and]
  ·rw[iNM ht]
   have h0:∀ s,M.indicator (λ z=>⟪q0 (-z.2) (P z.2),q0 (-z.1) (Q z.1)⟫_ℂ) (t,s)=0:=λ s=>by rw[iNM];intro h;exact ht h.1
   simp[h0]
 rw[<- hi (λ s=>q7 (F s)) (λ t=>q7 (G t)) p4 p1];refine le_of_tendsto uu.norm (oF λ K₀=>?_)
 have h7:Integrable (λ s=>q7 (FK K₀ s)) vl:=by
  have d:(λ s=>q7 (FK K₀ s))=λ s=>∑ k∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 F k s):=funext (C K₀);rw[d];exact iFS _ λ k _=>(hd k).2.2.1
 have h6:Integrable (λ t=>q7 (GK K₀ t)) vl:=by
  have d:(λ t=>q7 (GK K₀ t))=λ t=>∑ m∈fIcc (-(K₀:ℤ)) K₀,q7 (q6 G m t):=funext (B K₀);rw[d];exact iFS _ λ m _=>(hq m).2.2.1
 rw[hi _ _ h7 h6];exact ur K₀
lemma zA:
  ∃ C_D > (0:O),∀ (a b:O),a≤b->∀ (F:O->F3),Msb (uncurry F) -> (∀ s∉Icc a b,F s=0) -> (∀ s,MemLp (F s) 2 vl) -> Integrable (λ s=>‖q7 (F s)‖) vl -> (∀ s,Integrable (λ x:R3=>‖F s x‖^r65) vl) -> Integrable (λ s=>(∫ x:R3,‖F s x‖^r65)^r53) vl -> ‖∫ s in Icc a b,q0 (-s) (q7 (F s))‖^2 ≤ C_D*∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=wt;refine ⟨2*C_KT,by positivity,λ a b hab F hFm hFsupp hF2 hFL1 hF65 hF65_L2=>?_⟩;have g:Integrable (λ s=>q7 (F s)) vl:=hFL1.mono' (qd hFm hF2).aM (oF λ _=>lR);have i:IgO (λ s=>q0 (-s) (q7 (F s))) (Icc a b) vl:=qo g.integrableOn;set V:L2:=∫ s in Icc a b,q0 (-s) (q7 (F s))
 have D:(‖V‖^2:O) = (∫ t in Icc a b,∫ s in Icc a b,⟪q0 (-s) (q7 (F s)),q0 (-t) (q7 (F t))⟫_ℂ).re:=by
  have N:(‖V‖^2:O)=(⟪V,V⟫_ℂ).re:=by rw[inner_self_eq_norm_sq_to_K];norm_cast
  rw[N];congr 1;have M:⟪V,V⟫_ℂ=∫ t in Icc a b,⟪V,q0 (-t) (q7 (F t))⟫_ℂ:=((innerSL Cc V).integral_comp_comm i).symm;rw[M];refine sICF mIcc λ t _=>?_
  let L:L2 →L[O] Cc:=
   {toLinearMap:=
     {toFun:=λ v=>⟪v,q0 (-t) (q7 (F t))⟫_ℂ
      map_add':=λ v w=>inner_add_left v w _
      map_smul':=λ r v=>by
       simp only[RingHom.id_apply];change ⟪(r:Cc) • v,q0 (-t) (q7 (F t))⟫_ℂ=(r:Cc)*⟪v,q0 (-t) (q7 (F t))⟫_ℂ
       rw[inner_smul_left,cCjR] }
    cont:=cId.inner cC }
  exact (L.integral_comp_comm i).symm
 let Φ:O × O->Cc:=λ z=>⟪q0 (-z.2) (q7 (F z.2)),q0 (-z.1) (q7 (F z.1))⟫_ℂ
 have hΦ_int:IgO Φ (Icc a b ×ˢ Icc a b) (vl.prod vl):=by
  have H:ASM Φ ((vl.prod vl).restrict (Icc a b ×ˢ Icc a b)):=(AEStronglyMeasurable.inner (q5 g.aM).comp_snd (q5 g.aM).comp_fst).restrict;refine (hFL1.mul_prod hFL1).integrableOn.mono' H (oF λ z=>?_)
  calc
   ‖Φ z‖≤‖q0 (-z.2) (q7 (F z.2))‖*‖q0 (-z.1) (q7 (F z.1))‖:=nILN _ _
   _=‖q7 (F z.1)‖*‖q7 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
 have p:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) = (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)) +sR (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
  have n:(∫ t in Icc a b,∫ s in Icc a b,Φ (t,s)) = ∫ z in Icc a b ×ˢ Icc a b,Φ z ∂(vl.prod vl):=(setIntegral_prod Φ hΦ_int).symm;let m:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};let y:Set (O × O):={z | z.2∈Icc a b/\z.1∈Ioo a z.2};have e:MsS m:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst));have k:MsS y:=(mIcc.preimage mSnd).inter ((mLt mC mFst).inter (mLt mFst mSnd));have A:Disjoint m y:=disjoint_left.mpr λ z N M=>by linarith [N.2.2,M.2.2]
  have c:m ⊆ Icc a b ×ˢ Icc a b:=λ z hz=>⟨hz.1,hz.2.1.le,hz.2.2.le.trans hz.1.2⟩;have d:y ⊆ Icc a b ×ˢ Icc a b:=λ z hz=>⟨⟨hz.2.1.le,hz.2.2.le.trans hz.1.2⟩,hz.1⟩
  have j:(vl.prod vl) ((Icc a b ×ˢ Icc a b) \ (m ∪ y))=0:=by
   have E:(Icc a b ×ˢ Icc a b) \ (m ∪ y) ⊆ ({z:O × O | z.1=z.2} ∪ {z:O × O | z.1=a} ∪ {z:O × O | z.2=a}):=by
    intro z ⟨hz,hnot⟩;simp only[mem_union,mSO]
    by_contra hall;push_neg at hall
    rcases hall with ⟨⟨hne,h1a⟩,h2a⟩;rcases lt_or_gt_of_ne hne with hlt | hgt
    ·exact hnot (Or.inr ⟨hz.2,lt_of_le_of_ne hz.1.1 (Ne.symm h1a),hlt⟩)
    ·exact hnot (Or.inl ⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm h2a),hgt⟩)
   refine measure_mono_null E (measure_union_null (measure_union_null ?_ ?_) ?_)
   ·have G:MsS {z:O × O | z.1=z.2}:=isClosed_eq cFst cSnd |>.measurableSet
    rw[Measure.prod_apply G]
    have u:∀ t:O,vl (Prod.mk t ⁻¹' {z:O × O | z.1=z.2})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:O × O | z.1=z.2}={t}:=by ext s;simp[eq_comm]
     rw[this];simp
    simp[u]
   ·have G:MsS {z:O × O | z.1=a}:=isClosed_eq cFst cC |>.measurableSet
    rw[Measure.prod_apply_symm G]
    have u:∀ s:O,vl ((λ t=>(t,s)) ⁻¹' {z:O × O | z.1=a})=0:=λ s=>by
     have:(λ t=>(t,s)) ⁻¹' {z:O × O | z.1=a}={a}:=by ext t;simp
     rw[this];simp
    simp[u]
   ·have G:MsS {z:O × O | z.2=a}:=isClosed_eq cSnd cC |>.measurableSet
    rw[Measure.prod_apply G]
    have u:∀ t:O,vl (Prod.mk t ⁻¹' {z:O × O | z.2=a})=0:=λ t=>by
     have:Prod.mk t ⁻¹' {z:O × O | z.2=a}={a}:=by ext s;simp
     rw[this];simp
    simp[u]
  have o:(Icc a b ×ˢ Icc a b:Set (O × O)) =ᵐ[vl.prod vl] ((m ∪ y:Set (O × O))):=by refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_,j⟩);have u:(m ∪ y) \ (Icc a b ×ˢ Icc a b)=∅:=Set.diff_eq_empty.mpr (Set.union_subset c d);rw[u,measure_empty]
  have l:∫ z in m,Φ z ∂(vl.prod vl)=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s):=by
   rw[<- iInd e,integral_prod _ (hΦ_int.mono_set c |> λ h=>(iiIff e).mpr h),<- iInd mIcc];congr 1;ext t
   by_cases ht:t∈Icc a b
   ·rw[iM ht,<- iInd mIoo]
    congr 1;ext s;simp only[indicator,m,mSO,ht,true_and]
   ·rw[iNM ht]
    have u:∀ s,m.indicator Φ (t,s)=0:=λ s=>by rw[iNM];intro h;exact ht h.1
    simp[u]
  have q:∫ z in y,Φ z ∂(vl.prod vl)=sR (∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s)):=by
   have B:sR (∫ z in m,Φ z ∂(vl.prod vl)) = ∫ z in m,sR (Φ z) ∂(vl.prod vl):=(cCLE.toContinuousLinearMap.integral_comp_comm (hΦ_int.mono_set c)).symm;rw[<- l,B,<- iInd k,<- iInd e];rw[integral_prod_symm _ ((iiIff k).mpr (hΦ_int.mono_set d)),integral_prod _ ((iiIff e).mpr (show IgO (λ z=>sR (Φ z)) m (vl.prod vl) from cCLE.toContinuousLinearMap.integrable_comp (hΦ_int.mono_set c)))];congr 1;ext s;congr 1;ext t;simp only[indicator,m,y,mSO]
   by_cases h:s∈Icc a b/\t∈Ioo a s
   ·rw[iP h,iP h];dsimp only[Φ];rw[inner_conj_symm]
   ·rw[iNg h,iNg h]
  rw[n,setIntegral_congr_set o,setIntegral_union A k (hΦ_int.mono_set c) (hΦ_int.mono_set d),l,q]
 rw[D,p];set Z:Cc:=∫ t in Icc a b,∫ s in Ioo a t,Φ (t,s);have J:(Z+sR Z).re=2*Z.re:=by simp;ring
 rw[J];have C:=hbil a b hab F F hFm hFm hFsupp hFsupp hF2 hF2 hFL1 hFL1 hF65 hF65 hF65_L2 hF65_L2;have K:0≤∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=sIN mIcc λ _ _=>rNN (iN λ _=>rNN (nN _) _) _
 calc
  2*Z.re≤2*‖Z‖:=mL (Complex.re_le_norm Z) (by norm_num)
  _ ≤ 2*(C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53) *
      √(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53)):=
    mL C (by norm_num)
  _=(2*C_KT)*∫ s in Icc a b,(∫ x:R3,‖F s x‖^(6/5:O))^(5/3:O):=by rw[mAs C_KT,Real.mul_self_sqrt K];ring
lemma wx {a b M_bd:O} (hab:a≤b) (hM:0≤M_bd)
  {v:O->F3} (hv_m:Msb (uncurry v))
  (hdual:∀ (G:O->F3),Msb (uncurry G) -> (∀ t∉Icc a b,G t=0) -> (∀ t,MemLp (G t) 2 vl) -> Integrable (λ t=>‖q7 (G t)‖) vl -> (∀ t,Integrable (λ x:R3=>‖G t x‖^r65) vl) -> Integrable (λ t=>(∫ x:R3,‖G t x‖^r65)^r53) vl -> (∀ t∈Icc a b,Integrable (λ x:R3=>sR (v t x)*G t x) vl) -> (∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) ≤ M_bd*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53)):
  ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^r3 ≤ eR (M_bd^2):=by
 have h7:∀ (R N:ℕ) (k:ℕ),
   let e:O:=(R:O)+1;let r:O:=(N:O)+1;let ε:O:=((k:O)+1)⁻¹;let c:O->F3:=λ t x=>if ‖x‖≤e/\‖v t x‖≤r then v t x else 0;let A:O->O:=λ t=>(∫ x:R3,‖c t x‖^6)^r3
   ∫ t in Icc a b,(if ε≤A t then A t else 0)≤M_bd^2:=by
  intro R N k e r ε c A;have pb:0<e:=by positivity
  have p6:0<r:=by positivity
  have hf:0<ε:=by positivity
  let u:Set (O × R3):={p | ‖p.2‖≤e/\‖v p.1 p.2‖≤r};have B:MsS u:=(mLe (cM mSnd) mC).inter (mLe (cM hv_m) mC)
  have q:Msb (uncurry c):=by
   have H:uncurry c=u.indicator (uncurry v):=by ext ⟨t,x⟩;simp[c,u,indicator]
   rw[H];exact hv_m.indicator B
  have D:Msb A:=(((cM q).pow_const 6).stronglyMeasurable.integral_prod_right.ms).pow_const r3;have i:∀ t,0≤A t:=λ t=>rNN (iN λ _=>pNN (nN _) 6) _
  have hw:∀ t,A t≤(r^6*(vl (cB (0:R3) e)).toReal)^r3:=λ t=>by
   refine rLP (iN λ _=>pNN (nN _) 6) ?_ (by norm_num);have j:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>r^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
   have ha:Integrable (λ x:R3=>‖c t x‖^6) vl:=
    j.mono' ((cM (q.comp (mC.prodMk mId))).pow_const 6).aM (oF λ x=>by
      rw[rN (pNN (nN _) 6)]
      by_cases hx:‖x‖≤e
      ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
       rw[iM d];dsimp only[c];split_ifs with h
       ·exact pLP (nN _) h.2 6
       ·rw[nZ,zero_pow (by norm_num)];positivity
      ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
       rw[iNM d];dsimp only[c]
       rw[iNg (λ h=>hx h.1),nZ,zero_pow (by norm_num)])
   calc
    ∫ x:R3,‖c t x‖^6
     ≤ ∫ x:R3,(cB (0:R3) e).indicator (λ _=>r^6) x:=
      iMo ha j λ x=>by
       by_cases hx:‖x‖≤e
       ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
        rw[iM d];dsimp only[c]
        split_ifs with h
        ·exact pLP (nN _) h.2 6
        ·rw[nZ,zero_pow (by norm_num)];positivity
       ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
        rw[iNM d];dsimp only[c]
        rw[iNg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
    _=r^6*(vl (cB (0:R3) e)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mCm]
  let E:Set O:={t | t∈Icc a b/\ε≤A t};have S:MsS E:=mIcc.inter (mLe mC D)
  let G:O->F3:=λ t x =>
   if t∈E then ((A t^(-2:O)*‖c t x‖^4:O):Cc)*c t x else 0
  have L:Msb (uncurry G):=by
   have H:uncurry G=(E ×ˢ (univ:Set R3)).indicator (λ p:O × R3=>((A p.1^(-2:O)*‖c p.1 p.2‖^4:O):Cc)*c p.1 p.2):=by ext ⟨t,x⟩;simp[G,indicator]
   rw[H];refine Measurable.indicator ?_ (S.prod mUn);exact (cOR.ms.comp (((D.comp mFst).pow_const (-2:O)).mul ((cM q).pow_const 4))).mul q
  have K:∀ t∉Icc a b,G t=0:=λ t ht=>by ext x;dsimp only[G];rw[iNg (λ h=>ht h.1)];rfl
  have J:∀ t x,‖G t x‖ ≤ if t∈Icc a b/\‖x‖≤e then ε^(-2:O)*r^5 else 0:=λ t x=>by
   dsimp only[G]
   by_cases l:t∈E
   ·rw[iP l]
    by_cases hx:‖x‖≤e
    ·rw[iP ⟨l.1,hx⟩]
     have hd:A t^(-2:O)≤ε^(-2:O):=rpow_le_rpow_of_nonpos hf l.2 (by norm_num)
     have hg:‖c t x‖≤r:=by
      dsimp only[c];split_ifs with h
      ·exact h.2
      ·rw[nZ];exact p6.le
     rw[nM,cNR,rN (mN (rNN (i t) _) (pNN (nN _) 4))]
     calc
      A t^(-2:O)*‖c t x‖^4*‖c t x‖
       = A t^(-2:O)*‖c t x‖^5:=by ring
      _ ≤ ε^(-2:O)*r^5:=mul_le_mul hd (pLP (nN _) hg 5) (by positivity) (by positivity)
    ·rw[iNg (λ h=>hx h.2)]
     have h0:c t x=0:=by dsimp only[c];rw[iNg (λ h=>hx h.1)]
     simp[h0]
   ·rw[iNg l,nZ];split_ifs
    ·positivity
    ·exact lR
  have w:∀ t,MemLp (G t) 2 vl:=λ t=>by
   have hm:ASM (G t) vl:=(L.comp (mC.prodMk mId)).aM
   have j:MemLp (λ x:R3=>(cB (0:R3) e).indicator (λ _=>(ε^(-2:O)*r^5:O)) x) 2 vl:=by
    rw[memLp_indicator_iff_restrict mCB]
    haveI:IsFiniteMeasure (vl.restrict (cB (0:R3) e)):=⟨by rw[Measure.restrict_apply_univ];exact measure_closedBall_lt_top⟩
    exact memLp_const _
   refine j.mono hm (oF λ x=>?_);have o:=J t x
   by_cases hx:‖x‖≤e
   ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iM d,rN (by positivity)];refine o.trans ?_;split_ifs
    ·exact lR
    ·positivity
   ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iNM d,nZ];refine o.trans ?_;rw[iNg (λ h=>hx h.2)]
  have hr:Integrable (λ t=>‖q7 (G t)‖) vl:=by
   have p9:ASM (λ t=>‖q7 (G t)‖) vl:=(qd L w).norm.aM;set p7:=√((ε^(-2:O)*r^5)^2*(vl (cB (0:R3) e)).toReal);have j:Integrable (λ t=>(Icc a b).indicator (λ _=>p7) t) vl:=(iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne));refine j.mono' p9 (oF λ t=>?_);rw[rN (nN _)]
   by_cases ht:t∈Icc a b
   ·rw[iM ht]
    have hh:‖q7 (G t)‖^2≤(ε^(-2:O)*r^5)^2*(vl (cB (0:R3) e)).toReal:=by
     rw[wh (w t)];have hl:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>(ε^(-2:O)*r^5)^2) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
     calc
      ∫ x:R3,‖G t x‖^2
       ≤ ∫ x:R3,(cB (0:R3) e).indicator (λ _=>(ε^(-2:O)*r^5)^2) x:=
        iMo (w t).norm.integrable_sq hl λ x=>by
         have o:=J t x
         by_cases hx:‖x‖≤e
         ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
          rw[iM d];rw[iP ⟨ht,hx⟩] at o
          exact pLP (nN _) o 2
         ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
          rw[iNM d];rw[iNg (λ h=>hx h.2)] at o
          have:‖G t x‖=0:=le_antisymm o (nN _)
          rw[this];norm_num
      _=(ε^(-2:O)*r^5)^2*(vl (cB (0:R3) e)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mCm]
    calc
     ‖q7 (G t)‖=√(‖q7 (G t)‖^2):=(rSqS (nN _)).symm
     _ ≤ p7:=rSqL hh
   ·rw[iNM ht,K t ht,zm,nZ]
  have hu:∀ t,Integrable (λ x:R3=>‖G t x‖^r65) vl:=λ t=>by
   have hm:ASM (λ x:R3=>‖G t x‖^r65) vl:=((cM (L.comp (mC.prodMk mId))).pow_const r65).aM;have j:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>(ε^(-2:O)*r^5)^r65) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne));refine j.mono' hm (oF λ x=>?_);rw[rN (rNN (nN _) _)];have o:=J t x
   by_cases hx:‖x‖≤e
   ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iM d];have h1':‖G t x‖≤ε^(-2:O)*r^5:=o.trans (by split_ifs <;> [exact lR;positivity]);exact rLP (nN _) h1' (by norm_num)
   ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iNM d];rw[iNg (λ h=>hx h.2)] at o
    have:‖G t x‖=0:=le_antisymm o (nN _)
    rw[this,rZR (by norm_num)]
  have s:∀ t,(∫ x:R3,‖G t x‖^r65)^r53=if t∈E then A t else 0:=λ t=>by
   by_cases l:t∈E
   ·rw[iP l]
    have m:0<A t:=lt_of_lt_of_le hf l.2
    have hi:∀ x,‖G t x‖^r65=A t^(-(12/5:O))*‖c t x‖^6:=λ x=>by
     dsimp only[G];rw[iP l,nM,cNR,rN (mN (rNN (i t) _) (pNN (nN _) 4)),mAs,show ‖c t x‖^4*‖c t x‖=‖c t x‖^5 by ring,mul_rpow (rNN (i t) _) (pNN (nN _) 5),<- rpow_mul (i t),<- rpow_natCast ‖c t x‖ 5,<- rpow_mul (nN _)]
     norm_num [rpow_natCast]
    simp_rw [hi];rw[iCM];have hy:∫ x:R3,‖c t x‖^6=A t^(3:O):=by dsimp only[A];rw[<- rpow_mul (iN λ _=>pNN (nN _) 6)];norm_num
    rw[hy,<- rpow_add m,<- rpow_mul m.le];norm_num
   ·rw[iNg l]
    have h0:∀ x,‖G t x‖^(6/5:O)=0:=λ x=>by dsimp only[G];rw[iNg l,nZ,rZR (by norm_num)]
    simp[h0,rZR (by norm_num:(5/3:O)≠0)]
  have V:Integrable (λ t=>(∫ x:R3,‖G t x‖^r65)^r53) vl:=by
   simp_rw [s];have j:Integrable (λ t=>(Icc a b).indicator (λ _=>(r^6*(vl (cB (0:R3) e)).toReal)^r3) t) vl:=(iiIff mIcc).mpr (iOC (hs:=measure_Icc_lt_top.ne));refine j.mono' ((D.ite S mC).aM) (oF λ t=>?_)
   by_cases l:t∈E
   ·rw[iP l,iM l.1,rN (i t)]
    exact hw t
   ·rw[iNg l,nZ];by_cases ht:t∈Icc a b
    ·rw[iM ht];positivity
    ·rw[iNM ht]
  have P:∀ t∈Icc a b,Integrable (λ x:R3=>sR (v t x)*G t x) vl:=λ t ht=>by
   have hm:ASM (λ x:R3=>sR (v t x)*G t x) vl:=((cCC.ms.comp (hv_m.comp (mC.prodMk mId))).mul (L.comp (mC.prodMk mId))).aM;have j:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>r*(ε^(-2:O)*r^5)) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne));refine j.mono' hm (oF λ x=>?_);rw[nM,RCLike.norm_conj]
   by_cases l:t∈E
   ·by_cases hxv:‖x‖≤e/\‖v t x‖≤r
    ·have d:x∈cB (0:R3) e:=mem_closedBall.mpr (by rw[dZR];exact hxv.1)
     rw[iM d];have o:=J t x;rw[iP ⟨ht,hxv.1⟩] at o;exact mul_le_mul hxv.2 o (nN _) p6.le
    ·have h0:G t x=0:=by dsimp only[G,c];rw[iP l,iNg hxv,mZ]
     rw[h0,nZ,mZ];by_cases hx:x∈cB (0:R3) e
     ·rw[iM hx];positivity
     ·rw[iNM hx]
   ·have h0:G t x=0:=by dsimp only[G];rw[iNg l]
    rw[h0,nZ,mZ];by_cases hx:x∈cB (0:R3) e
    ·rw[iM hx];positivity
    ·rw[iNM hx]
  have U:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re)=if ε≤A t then A t else 0:=λ t ht=>by
   by_cases hεA:ε≤A t
   ·have l:t∈E:=⟨ht,hεA⟩
    rw[iP hεA];have m:0<A t:=lt_of_lt_of_le hf hεA
    have hi:∀ x,(sR (v t x)*G t x).re=A t^(-2:O)*‖c t x‖^6:=λ x=>by
     dsimp only[G];rw[iP l]
     by_cases hxv:‖x‖≤e/\‖v t x‖≤r
     ·have M:c t x=v t x:=by dsimp only[c];rw[iP hxv]
      rw[M];have p0:sR (v t x)*(((A t^(-2:O)*‖v t x‖^4:O):Cc)*v t x) = ((A t^(-2:O)*‖v t x‖^4:O):Cc)*(sR (v t x)*v t x):=by ring
      rw[p0,Complex.conj_mul',<- Complex.ofReal_pow,<- Complex.ofReal_mul,Complex.ofReal_re];ring
     ·have M:c t x=0:=by dsimp only[c];rw[iNg hxv]
      simp[M]
    simp_rw [hi];rw[iCM];have hy:∫ x:R3,‖c t x‖^6=A t^(3:O):=by dsimp only[A];rw[<- rpow_mul (iN λ _=>pNN (nN _) 6)];norm_num
    rw[hy,<- rpow_add m];norm_num
   ·have l:t∉E:=λ h=>hεA h.2
    rw[iNg hεA];have h0:∀ x,(sR (v t x)*G t x).re=0:=λ x=>by dsimp only[G];rw[iNg l,mZ,Complex.zero_re]
    simp[h0]
  have pa:=hdual G L K w hr hu V P;have Z:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = ∫ t in Icc a b,(if ε≤A t then A t else 0):=sICF mIcc U
  have X:(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53) = ∫ t in Icc a b,(if ε≤A t then A t else 0):=by
   refine sICF mIcc λ t ht=>?_;rw[s t]
   by_cases hεA:ε≤A t
   ·rw[iP ⟨ht,hεA⟩,iP hεA]
   ·rw[iNg (λ h=>hεA h.2),iNg hεA]
  rw[Z,X] at pa;set y:=∫ t in Icc a b,(if ε≤A t then A t else 0);have Q:0≤y:=sIN mIcc λ t _=>by split_ifs <;> [exact i t;exact lR]
  by_cases hI0:y=0
  ·rw[hI0];exact sN M_bd
  ·have hc:0<y:=lt_of_le_of_ne Q (Ne.symm hI0)
   have hh:√y≤M_bd:=by
    have o:√y*√y≤M_bd*√y:=by rwa [Real.mul_self_sqrt Q]
    exact le_of_mul_le_mul_right o (Real.sqrt_pos.mpr hc)
   calc
    y=(√y)^2:=(Real.sq_sqrt Q).symm
    _ ≤ M_bd^2:=pLP (rSqN _) hh 2
 have T:∀ R N:ℕ,
   let e:O:=(R:O)+1;let r:O:=(N:O)+1;let c:O->F3:=λ t x=>if ‖x‖≤e/\‖v t x‖≤r then v t x else 0
   ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖c t x‖^6))^r3≤eR (M_bd^2):=by
  intro R N e r c;let A:O->O:=λ t=>(∫ x:R3,‖c t x‖^6)^r3;let u:Set (O × R3):={p | ‖p.2‖≤e/\‖v p.1 p.2‖≤r};have B:MsS u:=(mLe (cM mSnd) mC).inter (mLe (cM hv_m) mC)
  have q:Msb (uncurry c):=by
   have H:uncurry c=u.indicator (uncurry v):=by ext ⟨t,x⟩;simp[c,u,indicator]
   rw[H];exact hv_m.indicator B
  have D:Msb A:=(((cM q).pow_const 6).stronglyMeasurable.integral_prod_right.ms).pow_const r3;have i:∀ t,0≤A t:=λ t=>rNN (iN λ _=>pNN (nN _) 6) _
  have F:∀ t,Integrable (λ x:R3=>‖c t x‖^6) vl:=λ t=>by
   have j:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>r^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne));refine j.mono' ((cM (q.comp (mC.prodMk mId))).pow_const 6).aM (oF λ x=>?_);rw[rN (pNN (nN _) 6)]
   by_cases hx:‖x‖≤e
   ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iM d];dsimp only[c];split_ifs with h
    ·exact pLP (nN _) h.2 6
    ·rw[nZ,zero_pow (by norm_num)];positivity
   ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
    rw[iNM d];dsimp only[c];rw[iNg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
  have hv:∀ t,(∫⁻ x:R3,eR (‖c t x‖^6))^(1/3:O)=eR (A t):=λ t=>by rw[<- eFi (F t) (oF λ _=>pNN (nN _) 6),eRp (iN λ _=>pNN (nN _) 6) (by norm_num)]
  simp_rw [hv];let f:ℕ->O->ER:=λ k t=>eR (if ((k:O)+1)⁻¹≤A t then A t else 0)
  have p5:∀ k,Msb (f k):=λ k =>
   eM (D.ite (mLe mC D) mC)
  have h5:Monotone f:=λ k1 k2 hle t=>by
   dsimp only[f];refine eRl ?_;have p2:((k2:O)+1)⁻¹≤((k1:O)+1)⁻¹:=inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
   by_cases o:((k1:O)+1)⁻¹≤A t
   ·rw[iP o,iP (p2.trans o)]
   ·rw[iNg o];split_ifs <;> [exact i t;exact lR]
  have W:(λ t=>eR (A t))=λ t=>⨆ k:ℕ,f k t:=by
   ext t
   by_cases hAt0:A t=0
   ·rw[hAt0,eRz]
    symm;refine le_antisymm (iSup_le λ k=>?_) bot_le;dsimp only[f];rw[hAt0,iNg (not_le_of_gt (by positivity:(0:O)<((k:O)+1)⁻¹)),eRz]
   ·have m:0<A t:=lt_of_le_of_ne (i t) (Ne.symm hAt0)
    refine le_antisymm ?_ (iSup_le λ k=>eRl (by split_ifs <;> [exact lR;exact i t]));obtain ⟨k,hk⟩:=exists_nat_gt (A t)⁻¹
    have hj:((k:O)+1)⁻¹≤A t:=by
     have o:(A t)⁻¹<(k:O)+1:=by linarith
     exact le_of_lt ((inv_lt_comm₀ m (by positivity:(0:O)<(k:O)+1)).mp o)
    refine le_trans ?_ (le_iSup (λ k=>f k t) k);dsimp only[f];rw[iP hj]
  rw[W,lintegral_iSup p5 h5];refine iSup_le λ k=>?_
  have hb:IgO (λ t=>if ((k:O)+1)⁻¹≤A t then A t else 0) (Icc a b) vl:=by
   have hp:∀ t,A t≤(r^6*(vl (cB (0:R3) e)).toReal)^r3:=λ t=>by
    refine rLP (iN λ _=>pNN (nN _) 6) ?_ (by norm_num);have j:Integrable (λ x:R3=>(cB (0:R3) e).indicator (λ _=>r^6) x) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
    calc
     ∫ x:R3,‖c t x‖^6
      ≤ ∫ x:R3,(cB (0:R3) e).indicator (λ _=>r^6) x:=
       iMo (F t) j λ x=>by
        by_cases hx:‖x‖≤e
        ·have d:x∈cB (0:R3) e:=by rwa [mem_closedBall,dZR]
         rw[iM d];dsimp only[c]
         split_ifs with h <;> [exact pLP (nN _) h.2 6;(rw[nZ,zero_pow (by norm_num)];positivity)]
        ·have d:x∉cB (0:R3) e:=by rwa [mem_closedBall,dZR]
         rw[iNM d];dsimp only[c];rw[iNg (λ h=>hx h.1),nZ,zero_pow (by norm_num)]
     _=r^6*(vl (cB (0:R3) e)).toReal:=by rw[iInd mCB,sIC,sEM,Measure.real,mCm]
   refine (iOC (C:=(r^6*(vl (cB (0:R3) e)).toReal)^r3) (hs:=measure_Icc_lt_top.ne)).mono' (D.ite (mLe mC D) mC).aM (oF λ t=>?_);split_ifs
   ·rw[rN (i t)];exact hp t
   ·rw[nZ];positivity
  rw[<- eFi hb (oF λ t=>by
    change (0:O) ≤ if ((k:O)+1)⁻¹≤A t then A t else 0;split_ifs
    ·exact i t
    ·exact lR)]
  exact eRl (h7 R N k)
 let g:ℕ->O->ER:=λ n t =>
  (∫⁻ x:R3,eR (‖if ‖x‖≤(n:O)+1/\‖v t x‖≤(n:O)+1 then v t x else 0‖^6))^r3
 have p4:∀ n,Msb (g n):=λ n=>by
  let Sn:Set (O × R3):={p | ‖p.2‖≤(n:O)+1/\‖v p.1 p.2‖≤(n:O)+1};have hq:MsS Sn:=(mLe (cM mSnd) mC).inter (mLe (cM hv_m) mC);have p8:Msb (λ p:O × R3=>eR (‖Sn.indicator (uncurry v) p‖^6)):=eM ((cM (hv_m.indicator hq)).pow_const 6)
  have H:g n=λ t=>(∫⁻ x:R3,eR (‖Sn.indicator (uncurry v) (t,x)‖^6))^r3:=by
   ext t;dsimp only[g];congr 1;refine lC λ x=>?_
   by_cases o:‖x‖≤(n:O)+1/\‖v t x‖≤(n:O)+1
   ·simp only[Sn,indicator,mSO,uncurry,o,↓reduceIte]
   ·simp only[Sn,indicator,mSO,uncurry,o,↓reduceIte]
  rw[H];exact (Measurable.lintegral_prod_right' p8).pow_const r3
 have h4:Monotone g:=λ n1 n2 hle t=>by
  dsimp only[g];refine eRLP (lM λ x=>eRl ?_);have hle':(n1:O)+1≤(n2:O)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
  by_cases o:‖x‖≤(n1:O)+1/\‖v t x‖≤(n1:O)+1
  ·rw[iP o,iP ⟨o.1.trans hle',o.2.trans hle'⟩]
  ·rw[iNg o,nZ,zero_pow (by norm_num)];exact pNN (nN _) 6
 have h9:(λ t=>(∫⁻ x:R3,eR (‖v t x‖^6))^r3)=λ t=>⨆ n:ℕ,g n t:=by
  ext t
  let h:ℕ->R3->ER:=λ n x =>
   eR (‖if ‖x‖≤(n:O)+1/\‖v t x‖≤(n:O)+1 then v t x else 0‖^6)
  have p3:∀ n,Msb (h n):=λ n=>by
   let Sn:Set R3:={x | ‖x‖≤(n:O)+1/\‖v t x‖≤(n:O)+1};have hz:Msb (v t):=hv_m.comp (mC.prodMk mId);have hq:MsS Sn:=(mLe cN.ms mC).inter (mLe (cM hz) mC)
   have H:h n=λ x=>eR (‖Sn.indicator (v t) x‖^6):=by
    ext x
    by_cases o:‖x‖≤(n:O)+1/\‖v t x‖≤(n:O)+1
    ·simp only[h,Sn,indicator,mSO,o,↓reduceIte]
    ·simp only[h,Sn,indicator,mSO,o,↓reduceIte]
   rw[H];exact eM ((cM (hz.indicator hq)).pow_const 6)
  have h3:Monotone h:=λ n1 n2 hle x=>by
   dsimp only[h];refine eRl ?_;have hle':(n1:O)+1≤(n2:O)+1:=by exact_mod_cast Nat.add_le_add_right hle 1
   by_cases o:‖x‖≤(n1:O)+1/\‖v t x‖≤(n1:O)+1
   ·rw[iP o,iP ⟨o.1.trans hle',o.2.trans hle'⟩]
   ·rw[iNg o,nZ,zero_pow (by norm_num)];exact pNN (nN _) 6
  have h8:(λ x=>eR (‖v t x‖^6))=λ x=>⨆ n:ℕ,h n x:=by
   ext x
   refine le_antisymm ?_ (iSup_le λ n=>eRl (by
    split_ifs <;> [exact lR;(rw[nZ,zero_pow (by norm_num)];exact pNN (nN _) 6)]))
   obtain ⟨n,hn⟩:=exists_nat_ge (max ‖x‖ ‖v t x‖);refine le_trans ?_ (le_iSup (λ n=>h n x) n);dsimp only[h];have o:‖x‖≤(n:O)+1:=(lML _ _).trans (hn.trans (by linarith));have h2:‖v t x‖≤(n:O)+1:=(lMR _ _).trans (hn.trans (by linarith));rw[iP ⟨o,h2⟩]
  rw[h8,lintegral_iSup p3 h3];have ho:Continuous (λ z:ER=>z^r3):=ENNReal.continuous_rpow_const;have Y:Monotone (λ z:ER=>z^r3):=λ a b hab=>eRLP hab;exact Y.map_iSup_of_continuousAt ho.continuousAt (by simp[g,h])
 rw[h9,lintegral_iSup p4 h4];exact iSup_le λ n=>T n n
lemma wU:
  ∃ C_H > (0:O),∀ (a b:O),a≤b->∀ (f:L2) (v:O->F3),Msb (uncurry v) -> (∀ t∈Icc a b,(q0 t f:F3) =ᵐ[vl] v t) -> ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^r3 ≤ eR (C_H*‖f‖^2):=by
 obtain ⟨C_D,hCD_pos,hdual⟩:=zA;refine ⟨C_D,hCD_pos,λ a b hab f v hvm hvae=>?_⟩;set d:O:=√C_D*‖f‖;have k:0≤d:=mN (rSqN _) (nN _);have j:d^2=C_D*‖f‖^2:=by dsimp only[d];rw[mP,Real.sq_sqrt hCD_pos.le]
 rw[<- j];refine wx hab k hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_;have h:Integrable (λ t=>q7 (G t)) vl:=hGL1.mono' (qd hGm hG2).aM (oF λ _=>lR);have c:IgO (λ t=>q0 (-t) (q7 (G t))) (Icc a b) vl:=qo h.integrableOn
 have e:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,∫ t in Icc a b,q0 (-t) (q7 (G t))⟫_ℂ).re:=by
  have l:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (⟪f,q0 (-t) (q7 (G t))⟫_ℂ).re:=λ t ht=>by
   have n:⟪f,q0 (-t) (q7 (G t))⟫_ℂ=⟪q0 t f,q7 (G t)⟫_ℂ:=by rw[qQ]
   rw[n,L2.inner_def];change _=cReL (∫ x:R3,_);rw[<- cReL.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qq (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mCm]
  rw[sICF mIcc l];have i:(⟪f,∫ t in Icc a b,q0 (-t) (q7 (G t))⟫_ℂ) = ∫ t in Icc a b,⟪f,q0 (-t) (q7 (G t))⟫_ℂ:=(innerSL Cc f).integral_comp_comm c |>.symm;rw[i];change _=cReL (∫ t in Icc a b,(innerSL Cc f) (q0 (-t) (q7 (G t))));rw[<- cReL.integral_comp_comm ((innerSL Cc f).integrable_comp c)];rfl
 rw[e];have m:=hdual a b hab G hGm hGsupp hG2 hGL1 hG65 hG65_L2
 have g:‖∫ t in Icc a b,q0 (-t) (q7 (G t))‖ ≤ √C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=by
  calc
   ‖∫ t in Icc a b,q0 (-t) (q7 (G t))‖
    = √(‖∫ t in Icc a b,q0 (-t) (q7 (G t))‖^2):=(rSqS (nN _)).symm
   _ ≤ √(C_D*∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=rSqL m
   _=√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53):=rSqM hCD_pos.le _
 calc
  (⟪f,∫ t in Icc a b,q0 (-t) (q7 (G t))⟫_ℂ).re
   ≤ ‖⟪f,∫ t in Icc a b,q0 (-t) (q7 (G t))⟫_ℂ‖:=Complex.re_le_norm _
  _ ≤ ‖f‖*‖∫ t in Icc a b,q0 (-t) (q7 (G t))‖:=nILN _ _
  _ ≤ ‖f‖*(√C_D*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^r65)^r53)):=mL g (nN _)
  _=d*√(∫ t in Icc a b,(∫ x:R3,‖G t x‖^(6/5:O))^(5/3:O)):=by dsimp only[d];ring
lemma za:
  ∃ C_R > (0:O),∀ (a b:O),a≤b->∀ (F:O->F3) (v:O->F3),Msb (uncurry F) -> (∀ s∉Icc a b,F s=0) -> (∀ s,MemLp (F s) 2 vl) -> Integrable (λ s=>‖q7 (F s)‖) vl -> (∀ s,Integrable (λ x:R3=>‖F s x‖^r65) vl) -> Integrable (λ s=>(∫ x:R3,‖F s x‖^r65)^r53) vl -> Msb (uncurry v) -> (∀ t∈Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q7 (F s))):L2):F3) =ᵐ[vl] v t) -> ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^r3 ≤ eR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53):=by
 obtain ⟨C_KT,hCKT_pos,hbil⟩:=wt;refine ⟨C_KT^2,by positivity,λ a b hab F v hFm hFsupp hF2 hFL1 hF65 hF65_L2 hvm hvae=>?_⟩;have g:Integrable (λ s=>q7 (F s)) vl:=hFL1.mono' (qd hFm hF2).aM (oF λ _=>lR);have o:0≤∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=sIN mIcc λ _ _=>rNN (iN λ _=>rNN (nN _) _) _;set i:O:=C_KT*√(∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53);have n:0 ≤ i:=mN hCKT_pos.le (rSqN _);have m:i^2=C_KT^2*∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=by dsimp only[i];rw[mP,Real.sq_sqrt o]
 rw[<- m];refine wx hab n hvm λ G hGm hGsupp hG2 hGL1 hG65 hG65_L2 hpair_int=>?_;have j:Integrable (λ t=>q7 (G t)) vl:=hGL1.mono' (qd hGm hG2).aM (oF λ _=>lR)
 have e:(∫ t in Icc a b,∫ x:R3,(sR (v t x)*G t x).re) = (∫ t in Icc a b,∫ s in Ioo a t,⟪q0 (-s) (q7 (F s)),q0 (-t) (q7 (G t))⟫_ℂ).re:=by
  have q:∀ t∈Icc a b,(∫ x:R3,(sR (v t x)*G t x).re) = (∫ s in Ioo a t,⟪q0 (-s) (q7 (F s)),q0 (-t) (q7 (G t))⟫_ℂ).re:=λ t ht=>by
   have l:IgO (λ s=>q0 (-s) (q7 (F s))) (Icc a t) vl:=qo g.integrableOn;have u:(∫ x:R3,(sR (v t x)*G t x).re) = (⟪q0 t (∫ s in Icc a t,q0 (-s) (q7 (F s))),q7 (G t)⟫_ℂ).re:=by rw[L2.inner_def];change _=cReL (∫ x:R3,_);rw[<- cReL.integral_comp_comm (L2.integrable_inner _ _)];refine iCA ?_;filter_upwards [hvae t ht,qq (hG2 t)] with x hx1 hx2;rw[hx1,hx2];simp[RCLike.inner_apply',mCm]
   rw[u];congr 1;rw[qQ]
   let L:L2 →L[O] Cc:=
    {toLinearMap:=
      {toFun:=λ w=>⟪w,q0 (-t) (q7 (G t))⟫_ℂ
       map_add':=λ w1 w2=>inner_add_left w1 w2 _
       map_smul':=λ r w=>by
        simp only[RingHom.id_apply];change ⟪(r:Cc) • w,q0 (-t) (q7 (G t))⟫_ℂ=(r:Cc)*⟪w,q0 (-t) (q7 (G t))⟫_ℂ
        rw[inner_smul_left,cCjR] }
     cont:=cId.inner cC }
   change L (∫ s in _,_)=_;rw[<- L.integral_comp_comm l];exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
  rw[sICF mIcc q]
  have c:IgO (λ t=>∫ s in Ioo a t,⟪q0 (-s) (q7 (F s)),q0 (-t) (q7 (G t))⟫_ℂ) (Icc a b) vl:=by
   let d:Set (O × O):={z | z.1∈Icc a b/\z.2∈Ioo a z.1};have h:MsS d:=(mIcc.preimage mFst).inter ((mLt mC mSnd).inter (mLt mSnd mFst))
   have k:Integrable (λ z:O × O =>
     d.indicator (λ z=>⟪q0 (-z.2) (q7 (F z.2)),q0 (-z.1) (q7 (G z.1))⟫_ℂ) z) (vl.prod vl):=by
    have p:ASM (λ z:O × O =>
      d.indicator (λ z=>⟪q0 (-z.2) (q7 (F z.2)),q0 (-z.1) (q7 (G z.1))⟫_ℂ) z) (vl.prod vl):=
     (AEStronglyMeasurable.inner (𝕜:=Cc) (q5 g.aM).comp_snd (q5 j.aM).comp_fst).indicator h
    refine (hGL1.mul_prod hFL1).mono' p (oF λ z=>?_)
    by_cases hz:z∈d
    ·rw[iM hz]
     calc
      _ ≤ ‖q0 (-z.2) (q7 (F z.2))‖*‖q0 (-z.1) (q7 (G z.1))‖:=nILN _ _
      _=‖q7 (G z.1)‖*‖q7 (F z.2)‖:=by rw[(q0 (-z.2)).norm_map,(q0 (-z.1)).norm_map,mCm]
    ·rw[iNM hz,nZ];exact mN (nN _) (nN _)
   refine k.integral_prod_left.integrableOn.congr_fun (λ t ht=>?_) mIcc;dsimp only;rw[<- iInd mIoo];congr 1;ext s;simp only[indicator,d,mSO,ht,true_and]
  change _=cReL (∫ t in Icc a b,_);rw[<- cReL.integral_comp_comm c];rfl
 rw[e];exact (Complex.re_le_norm _).trans (hbil a b hab F G hFm hGm hFsupp hGsupp hF2 hG2 hFL1 hGL1 hF65 hG65 hF65_L2 hG65_L2)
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
def q1 (c:S3) (a:O) (x:R3):Cc:=∫ b,fC ⟪b,x⟫_ℝ • (q3 a b*((𝓕 c:S3):F3) b)
def q2 (c:S3) (j:J3) (a:O) (x:R3):Cc:=∫ b,fC ⟪b,x⟫_ℝ • (((2*π*b j:O):Cc)*cI*q3 a b*((𝓕 c:S3):F3) b)
def qs (c:S3) (j:J3) (a:O) (x:R3):Cc:=∫ b,fC ⟪b,x⟫_ℝ • (((-(4*π^2*(b j)^2):O):Cc)*q3 a b*((𝓕 c:S3):F3) b)
def qj (c:S3) (a:O) (x:R3):Cc:=∫ b,fC ⟪b,x⟫_ℝ • (((-(4*π^2*‖b‖^2):O):Cc)*cI*q3 a b*((𝓕 c:S3):F3) b)
lemma zG (c:S3) (a:O):
  ContDiff O 2 (q1 c a):=by
 let d:S3:=𝓕 c
 have h:=VectorFourier.contDiff_fourierIntegral (V:=R3) (W:=R3) (E:=Cc) (N:=2) (μ:=vl) (-innerSL O) (f:=λ b=>q3 a b*(d:F3) b) (λ n _=>by
   have e:Integrable (λ b:R3=>‖b‖^n*‖(d:F3) b‖) vl:=d.integrable_pow_mul vl n;refine e.congr (oF λ b=>?_);dsimp only
   rw[nM,qa,oM])
 have g:VectorFourier.fourierIntegral fC vl (-innerSL O).toLinearMap₁₂ (λ b=>q3 a b*(d:F3) b)=q1 c a:=by ext x;unfold VectorFourier.fourierIntegral q1;refine iCA (oF λ b=>?_);simp[d]
 rwa [g] at h
lemma qB (c:S3) (a:O):
  (q0 a (c.toLp 2 vl):F3) =ᵐ[vl] q1 c a:=by
 let d:S3:=𝓕 c;have i:q0 a (c.toLp 2 vl) = (FT).symm (qc a (d.toLp 2 vl)):=by show (FT).symm (qc a (FT (c.toLp 2 vl)))=_;congr 2;exact SchwartzMap.toLp_fourier_eq c
 have h:Integrable (λ b=>q3 a b*(d:F3) b) vl:=by refine d.integrable.norm.mono' ((qt a).aM.mul d.continuous.aM) (oF λ b=>by rw[nM,qa,oM])
 have g:MemLp (λ b=>q3 a b*(d:F3) b) 2 vl:=by refine (d.memLp 2 vl).mono ((qt a).aM.mul d.continuous.aM) (oF λ b=>by rw[nM,qa,oM])
 have e:qc a (d.toLp 2 vl) = g.toLp (λ b=>q3 a b*(d:F3) b):=by apply Lp.ext;filter_upwards [qh a (d.toLp 2 vl),SchwartzMap.coeFn_toLp d 2 vl,g.coeFn_toLp] with b ha hb hc;rw[ha,hb,hc]
 rw[i,e];refine (ql h g).trans (oF λ x=>?_);exact fIv _ _
lemma qe (c:S3):
  Continuous (uncurry (q1 c)):=by
 let e:S3:=𝓕 c;refine continuous_of_dominated (bound:=λ b=>‖(e:F3) b‖) ?_ ?_ e.integrable.norm ?_
 ·intro ⟨a,x⟩
  exact ((cfC.comp (cId.inner cC)).smul ((q9 a).mul e.continuous)).aM
 ·intro ⟨a,x⟩
  exact oF λ b=>by simp[e,Circle.smul_def,q8,qa]
 ·refine oF λ b=>?_
  have d:Continuous (λ a:O=>q3 a b):=by unfold q3;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul ((d.comp cFst).mul cC)
lemma qM (c:S3) (j:J3):
  Continuous (uncurry (q2 c j)):=by
 let d:S3:=𝓕 c;have g:Integrable (λ b:R3=>(2*π)*(‖b‖^1*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 1).const_mul (2*π);refine continuous_of_dominated (bound:=λ b=>(2*π)*(‖b‖^1*‖(d:F3) b‖)) ?_ ?_ g ?_
 ·intro ⟨a,x⟩
  have h:Continuous (λ b:R3=>(((2*π*b j:O):Cc)*cI)):=(cOR.comp (cC.mul (pCA 2 _ j))).mul cC;exact ((cfC.comp (cId.inner cC)).smul ((h.mul (q9 a)).mul d.continuous)).aM
 ·intro ⟨a,x⟩
  exact oF λ b=>by
   simp only[cSmd,nM,q8,cNI,qa,oM,mO,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have i:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
   calc 2*π*|b j| * ‖((𝓕 c:S3):F3) b‖
     = (2*π)*(|b j| * ‖(d:F3) b‖):=by dsimp only[d];ring
    _ ≤ (2*π)*(‖b‖*‖(d:F3) b‖):=mL (mR i (nN _)) (by positivity)
 ·refine oF λ b=>?_
  have e:Continuous (λ a:O=>q3 a b):=by unfold q3;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (e.comp cFst))).mul cC)
lemma wp (c:S3):
  Continuous (uncurry (qj c)):=by
 let e:S3:=𝓕 c;have g:Integrable (λ b:R3=>(4*π^2)*(‖b‖^2*‖(e:F3) b‖)) vl:=(e.integrable_pow_mul vl 2).const_mul (4*π^2);refine continuous_of_dominated (bound:=λ b=>(4*π^2)*(‖b‖^2*‖(e:F3) b‖)) ?_ ?_ g ?_
 ·intro ⟨a,x⟩
  have h:Continuous (λ b:R3=>(((-(4*π^2*‖b‖^2):O):Cc)*cI)):=(cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC;exact ((cfC.comp (cId.inner cC)).smul ((h.mul (q9 a)).mul e.continuous)).aM
 ·intro ⟨a,x⟩
  exact oF λ b=>by simp only[cSmd,nM,q8,cNI,qa,oM,mO,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mAs]
 ·refine oF λ b=>?_
  have d:Continuous (λ a:O=>q3 a b):=by unfold q3;exact cCE.comp ((cOR.comp (((cC.mul cId).mul cC).neg)).mul cC)
  exact (cfC.comp (cC.inner cSnd)).smul (((cC.mul (d.comp cFst))).mul cC)
lemma zk (c:S3) (a:O) (x:R3):
  HD (λ s=>q1 c s x) (qj c a x) a:=by
 let d:S3:=𝓕 c;have j:Integrable (λ b:R3=>(4*π^2)*(‖b‖^2*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 2).const_mul (4*π^2)
 have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ) Filter.univ_mem (F:=λ s b=>fC ⟪b,x⟫_ℝ • (q3 s b*(d:F3) b)) (F':=λ s b=>fC ⟪b,x⟫_ℝ • (((-(4*π^2*‖b‖^2):O):Cc)*cI*q3 s b*(d:F3) b)) (bound:=λ b=>(4*π^2)*(‖b‖^2*‖(d:F3) b‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul ((q9 s).mul d.continuous)).aM)
  (d.integrable.norm.mono' ((cfC.comp (cId.inner cC)).smul ((q9 a).mul d.continuous)).aM (oF λ b=>by simp[Circle.smul_def,q8,qa]))
  (by
   have k:Continuous (λ b:R3=>(((-(4*π^2*‖b‖^2):O):Cc)*cI)):=(cOR.comp ((cC.mul (cN.pow 2)).neg)).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((k.mul (q9 a)).mul d.continuous)).aM)
  (oF λ b s _=>by
   simp only[cSmd,nM,q8,cNI,qa,oM,mO,norm_real,norm_eq_abs,abs_neg]
   rw[abs_of_nonneg (by positivity),mAs])
  j
  (oF λ b s _=>by
   have l:HD (λ r:O=>((-(4*π^2*r*‖b‖^2):O):Cc)*cI) (((-(4*π^2*‖b‖^2):O):Cc)*cI) s:=by
    have o:HD (λ r:O=>-(4*π^2*r*‖b‖^2)) (-(4*π^2*‖b‖^2)) s:=by
     have h0:HD (λ r:O=>-(4*π^2*‖b‖^2)*r) (-(4*π^2*‖b‖^2)) s:=by simpa using (hDI s).const_mul (-(4*π^2*‖b‖^2))
     have m:(λ r:O=>-(4*π^2*r*‖b‖^2))=λ r=>-(4*π^2*‖b‖^2)*r:=by ext r;ring
     rwa [m]
    have n:=(cORL.hasFDerivAt.comp_hasDerivAt s o).mul_const cI;exact n
   have i:HD (λ r:O=>q3 r b) (q3 s b*(((-(4*π^2*‖b‖^2):O):Cc)*cI)) s:=l.cexp;have n:=(i.mul_const ((d:F3) b)).const_mul (fC ⟪b,x⟫_ℝ:Cc);have g:(λ r:O=>(fC ⟪b,x⟫_ℝ:Cc)*(q3 r b*(d:F3) b)) = (λ r:O=>fC ⟪b,x⟫_ℝ • (q3 r b*(d:F3) b)):=by ext r;simp[Circle.smul_def]
   have e:(fC ⟪b,x⟫_ℝ:Cc) *(q3 s b*(((-(4*π^2*‖b‖^2):O):Cc)*cI)*(d:F3) b) = fC ⟪b,x⟫_ℝ • (((-(4*π^2*‖b‖^2):O):Cc)*cI*q3 s b*(d:F3) b):=by simp only[cSmd];ring
   rw[<- g,<- e]
   exact n)
 exact h.2
set_option maxHeartbeats 600000 in
lemma qS (c:S3) (j:J3) (a:O) (x:R3):
  HD (λ s:O=>q1 c a (x+s • single j (1:O))) (q2 c j a x) 0:=by
 let d:S3:=𝓕 c;have m:Integrable (λ b:R3=>(2*π)*(‖b‖^1*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 1).const_mul (2*π)
 have k:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s b=>fC ⟪b,x+s • single j (1:O)⟫_ℝ • (q3 a b*(d:F3) b)) (F':=λ s b=>fC ⟪b,x+s • single j (1:O)⟫_ℝ • (((2*π*b j:O):Cc)*cI*q3 a b*(d:F3) b)) (bound:=λ b=>(2*π)*(‖b‖^1*‖(d:F3) b‖)) (oF λ s =>
   ((cfC.comp (cId.inner cC)).smul ((q9 a).mul d.continuous)).aM)
  (d.integrable.norm.mono' ((cfC.comp (cId.inner cC)).smul ((q9 a).mul d.continuous)).aM (oF λ b=>by simp[Circle.smul_def,q8,qa]))
  (by
   have n:Continuous (λ b:R3=>(((2*π*b j:O):Cc)*cI)):=(cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((n.mul (q9 a)).mul d.continuous)).aM)
  (oF λ b s _=>by
   simp only[cSmd,nM,q8,cNI,qa,oM,mO,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have u:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
   calc 2*π*|b j| * ‖(d:F3) b‖
     = (2*π)*(|b j| * ‖(d:F3) b‖):=by ring
    _ ≤ (2*π)*(‖b‖*‖(d:F3) b‖):=
      mL (mR u (nN _)) (by positivity))
  m
  (oF λ b s _=>by
   have i:∀ r:O,⟪b,x+r • single j (1:O)⟫_ℝ=⟪b,x⟫_ℝ+r*b j:=λ r=>by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have e:∀ r:O,(fC ⟪b,x+r • single j (1:O)⟫_ℝ:Cc) = Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)):=λ r=>by rw[fCa,i r];congr 1;push_cast;ring
   have o:HD (λ r:O=>2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)) (((2*π*b j:O):Cc)*cI) s:=by
    have v:HD (λ r:O=>⟪b,x⟫_ℝ+r*b j) (b j) s:=by simpa using ((hDI s).mul_const (b j)).const_add ⟪b,x⟫_ℝ
    have q:=(cORL.hasFDerivAt.comp_hasDerivAt s v).const_mul (2*π*cI);have t:(2*↑π*cI)*(cORL (b j)) = (((2*π*b j:O):Cc)*cI):=by rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [t] at q
   have l:=o.cexp.mul_const (q3 a b*(d:F3) b);have h:(λ r:O=>Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)) *(q3 a b*(d:F3) b)) = (λ r:O=>fC ⟪b,x+r • single j 1⟫_ℝ • (q3 a b*(d:F3) b)):=by ext r;simp only[cSmd,e r]
   have g:Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+s*b j:O):Cc)) *(((2*π*b j:O):Cc)*cI)*(q3 a b*(d:F3) b) = fC ⟪b,x+s • single j 1⟫_ℝ • (((2*π*b j:O):Cc)*cI*q3 a b*(d:F3) b):=by simp only[cSmd,e s];ring
   rw[<- h,<- g];exact l)
 have q:=k.2;simp only[zero_smul,add_zero] at q;exact q
lemma wN (c:S3) (j:J3) (a:O) (x:R3):
  HD (λ s:O=>q2 c j a (x+s • single j (1:O))) (qs c j a x) 0:=by
 let d:S3:=𝓕 c;have q:Integrable (λ b:R3=>(4*π^2)*(‖b‖^2*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 2).const_mul (4*π^2)
 have n:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=(0:O)) (s:=Set.univ) Filter.univ_mem (F:=λ s b=>fC ⟪b,x+s • single j (1:O)⟫_ℝ • (((2*π*b j:O):Cc)*cI*q3 a b*(d:F3) b)) (F':=λ s b=>fC ⟪b,x+s • single j (1:O)⟫_ℝ • (((-(4*π^2*(b j)^2):O):Cc)*q3 a b*(d:F3) b)) (bound:=λ b=>(4*π^2)*(‖b‖^2*‖(d:F3) b‖)) (oF λ s=>by
   have g:Continuous (λ b:R3=>(((2*π*b j:O):Cc)*cI)):=(cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   exact ((cfC.comp (cId.inner cC)).smul ((g.mul (q9 a)).mul d.continuous)).aM)
  (by
   have m:Integrable (λ b:R3=>(2*π)*(‖b‖^1*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 1).const_mul (2*π);have g:Continuous (λ b:R3=>(((2*π*b j:O):Cc)*cI)):=(cOR.comp (cC.mul (pCA 2 _ j))).mul cC
   refine m.mono' ((cfC.comp (cId.inner cC)).smul ((g.mul (q9 a)).mul d.continuous)).aM (oF λ b=>by
     simp only[cSmd,nM,q8,cNI,qa,oM,mO,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have l:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
     calc 2*π*|b j| * ‖(d:F3) b‖
       = (2*π)*(|b j| * ‖(d:F3) b‖):=by ring
      _ ≤ (2*π)*(‖b‖*‖(d:F3) b‖):=
        mL (mR l (nN _)) (by positivity)))
  (by
   have g:Continuous (λ b:R3=>(((-(4*π^2*(b j)^2):O):Cc))):=cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
   exact ((cfC.comp (cId.inner cC)).smul ((g.mul (q9 a)).mul d.continuous)).aM)
  (oF λ b s _=>by
   simp only[cSmd,nM,q8,qa,oM,mO,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mAs]
   have l:(b j)^2≤‖b‖^2:=by
    have y:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
    nlinarith [sq_abs (b j),abs_nonneg (b j),nN b]
   exact mL (mR l (nN _)) (by positivity))
  q
  (oF λ b s _=>by
   have k:∀ r:O,⟪b,x+r • single j (1:O)⟫_ℝ=⟪b,x⟫_ℝ+r*b j:=λ r=>by rw[inner_add_right,inner_smul_right,EuclideanSpace.inner_single_right];simp
   have e:∀ r:O,(fC ⟪b,x+r • single j (1:O)⟫_ℝ:Cc) = Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)):=λ r=>by rw[fCa,k r];congr 1;push_cast;ring
   have t:HD (λ r:O=>2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)) (((2*π*b j:O):Cc)*cI) s:=by
    have y:HD (λ r:O=>⟪b,x⟫_ℝ+r*b j) (b j) s:=by simpa using ((hDI s).mul_const (b j)).const_add ⟪b,x⟫_ℝ
    have u:=(cORL.hasFDerivAt.comp_hasDerivAt s y).const_mul (2*π*cI);have v:(2*↑π*cI)*(cORL (b j)) = (((2*π*b j:O):Cc)*cI):=by rw[Complex.ofRealCLM_apply];push_cast;ring
    rwa [v] at u
   have o:=t.cexp.mul_const ((((2*π*b j:O):Cc)*cI)*q3 a b*(d:F3) b);have i:(λ r:O=>Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+r*b j:O):Cc)) *((((2*π*b j:O):Cc)*cI)*q3 a b*(d:F3) b)) = (λ r:O=>fC ⟪b,x+r • single j 1⟫_ℝ • (((2*π*b j:O):Cc)*cI*q3 a b*(d:F3) b)):=by ext r;simp only[cSmd,e r]
   have h:Complex.exp (2*π*cI*((⟪b,x⟫_ℝ+s*b j:O):Cc)) *(((2*π*b j:O):Cc)*cI) *((((2*π*b j:O):Cc)*cI)*q3 a b*(d:F3) b) = fC ⟪b,x+s • single j 1⟫_ℝ • (((-(4*π^2*(b j)^2):O):Cc)*q3 a b*(d:F3) b):=by
    simp only[cSmd,e s];have w:cI*cI=-1:=Complex.I_mul_I;push_cast
    calc Complex.exp (2*π*cI*(↑⟪b,x⟫_ℝ+↑s*↑(b j))) *
        (2*↑π*↑(b j)*cI)*(2*↑π*↑(b j)*cI*q3 a b*d b)
      = Complex.exp (2*π*cI*(↑⟪b,x⟫_ℝ+↑s*↑(b j))) *
        (4*↑π^2*↑(b j)^2*(cI*cI)*q3 a b*d b):=by ring
     _=Complex.exp (2*π*cI*(↑⟪b,x⟫_ℝ+↑s*↑(b j))) *
        (-(4*↑π^2*↑(b j)^2)*q3 a b*d b):=by rw[w];ring
   rw[<- i,<- h];exact o)
 have u:=n.2;simp only[zero_smul,add_zero] at u;exact u
lemma wS (c:S3) (a:O) (x:R3):
  qj c a x=cI*∑ j:J3,qs c j a x:=by
 let d:S3:=𝓕 c
 have h:∀ j:J3,Integrable (λ b:R3 =>
   fC ⟪b,x⟫_ℝ • (((-(4*π^2*(b j)^2):O):Cc)*q3 a b*(d:F3) b)) vl:=by
  intro j;have i:Integrable (λ b:R3=>(4*π^2)*(‖b‖^2*‖(d:F3) b‖)) vl:=(d.integrable_pow_mul vl 2).const_mul (4*π^2);have k:Continuous (λ b:R3=>(((-(4*π^2*(b j)^2):O):Cc))):=cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg)
  refine i.mono' ((cfC.comp (cId.inner cC)).smul ((k.mul (q9 a)).mul d.continuous)).aM (oF λ b=>by
    simp only[cSmd,nM,q8,qa,oM,mO,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mAs]
    have l:(b j)^2≤‖b‖^2:=by
     have h1:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
     nlinarith [sq_abs (b j),abs_nonneg (b j),nN b]
    exact mL (mR l (nN _)) (by positivity))
 unfold qj qs;rw[<- intFS _ λ j _=>h j,<- iCM];refine iCA (oF λ b=>?_);have e:∑ j:J3,(b j)^2=‖b‖^2:=by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[norm_eq_abs,sq_abs]
 simp only[cSmd,fMS];have g:(∑ j:J3,(((-(4*π^2*(b j)^2):O):Cc))) = (((-(4*π^2*‖b‖^2):O):Cc)):=by rw[<- Complex.ofReal_sum];congr 1;rw[<- e,Finset.sum_neg_distrib,<- fMS]
 calc (fC ⟪b,x⟫_ℝ:Cc)*(((-(4*π^2*‖b‖^2):O):Cc)*cI*q3 a b*(d:F3) b)
   = cI*((fC ⟪b,x⟫_ℝ:Cc)*(∑ j:J3,(((-(4*π^2*(b j)^2):O):Cc))) *
     q3 a b*(d:F3) b):=by rw[g];ring
  _=∑ j:J3,cI*((fC ⟪b,x⟫_ℝ:Cc)*(((-(4*π^2*(b j)^2):O):Cc) *
     q3 a b*(d:F3) b)):=by
    rw[fMS,Finset.sum_mul,Finset.sum_mul,fMS]
    refine fSC rfl λ j _=>by ring
lemma qF (b:S3) (a:O):
  Integrable (λ x:R3=>‖q1 b a x‖^2) vl /\
  ∫ x:R3,‖q1 b a x‖^2=‖b.toLp 2 vl‖^2:=by
 have d:=qB b a;have c:MemLp (q1 b a) 2 vl:=(lpM _).ae_eq d;refine ⟨c.norm.integrable_sq,?_⟩
 have h:∫⁻ x,eR (‖q1 b a x‖^2) = ∫⁻ x,eR (‖(b.toLp 2 vl:F3) x‖^2):=by
  have e:=zO a (lpM (b.toLp 2 vl));rw[wj a (lpM _),Lp.toLp_coeFn] at e;rw[<- e];refine lCA ?_;filter_upwards [d] with x hx;rw[hx]
 have e:∫⁻ x,eR (‖(b.toLp 2 vl:F3) x‖^2) = eR (‖b.toLp 2 vl‖^2):=by
  have g:eLpNorm (b.toLp 2 vl:F3) 2 vl = (∫⁻ x,eR (‖(b.toLp 2 vl:F3) x‖^2))^(1/2:O):=by rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),g,<- eRnc,<- eRM'];norm_num
 rw[e,<- eFi c.norm.integrable_sq (oF λ _=>sN _)] at h;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp h
lemma ww (c:S3) (j:J3):
  ∃ M:O,0≤M/\∀ a:O,Integrable (λ x:R3=>‖q2 c j a x‖^2) vl /\∫ x:R3,‖q2 c j a x‖^2=M:=by
 let e:S3:=𝓕 c;let l:F3:=λ b=>(((2*π*b j:O):Cc)*cI)*(e:F3) b;have g:Continuous l:=((cOR.comp (cC.mul (pCA 2 _ j))).mul cC).mul e.continuous
 have o:Integrable l vl:=by
  have n:Integrable (λ b:R3=>(2*π)*(‖b‖^1*‖(e:F3) b‖)) vl:=(e.integrable_pow_mul vl 1).const_mul (2*π);refine n.mono' g.aM (oF λ b=>?_);dsimp only[l];simp only[nM,cNI,mO,norm_real,norm_eq_abs,pow_one];rw[aOP two_pos,aOP pi_pos];have t:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
  calc 2*π*|b j| * ‖(e:F3) b‖
    = (2*π)*(|b j| * ‖(e:F3) b‖):=by ring
   _ ≤ (2*π)*(‖b‖*‖(e:F3) b‖):=mL (mR t (nN _)) (by positivity)
 have h:MemLp l 2 vl:=by
  rw[memLp_two_iff_integrable_sq_norm g.aM];obtain ⟨C,hC⟩:=e.decay' 0 0;set B:=max C 0;have n:Integrable (λ b:R3=>(4*π^2*B)*(‖b‖^2*‖(e:F3) b‖)) vl:=(e.integrable_pow_mul vl 2).const_mul (4*π^2*B);refine n.mono' (g.norm.pow 2).aM (oF λ b=>?_);rw[rN (sN _)];dsimp only[l];simp only[nM,cNI,mO,norm_real,norm_eq_abs,mP];rw[aOP two_pos,aOP pi_pos,sq_abs]
  have A:‖(e:F3) b‖≤B:=by
   have y:=hC b;simp only[pow_zero,oM,nIF0] at y;exact y.trans (lML _ _)
  have t:(b j)^2≤‖b‖^2:=by
   have w:|b j|≤‖b‖:=by simpa [norm_eq_abs] using pNL (p:=2) b j
   nlinarith [sq_abs (b j),abs_nonneg (b j),nN b]
  have u:(b j)^2*‖(e:F3) b‖^2≤B*(‖b‖^2*‖(e:F3) b‖):=by
   calc (b j)^2*‖(e:F3) b‖^2
     = (b j)^2*‖(e:F3) b‖*‖(e:F3) b‖:=by ring
    _ ≤ ‖b‖^2*‖(e:F3) b‖*B:=mul_le_mul (mR t (nN _)) A (nN _) (by positivity)
    _=B*(‖b‖^2*‖(e:F3) b‖):=by ring
  calc 2^2*π^2*(b j)^2*‖(e:F3) b‖^2
    = 4*π^2*((b j)^2*‖(e:F3) b‖^2):=by ring
   _ ≤ 4*π^2*(B*(‖b‖^2*‖(e:F3) b‖)):=mL u (by positivity)
   _=4*π^2*B*(‖b‖^2*‖(e:F3) b‖):=by ring
 refine ⟨‖h.toLp l‖^2,sN _,λ a=>?_⟩;let i:F3:=λ b=>q3 a b*l b;have m:Integrable i vl:=o.norm.mono' ((qt a).aM.mul g.aM) (oF λ b=>by dsimp only[i];rw[nM,qa,oM]);have d:MemLp i 2 vl:=h.mono ((qt a).aM.mul g.aM) (oF λ b=>by dsimp only[i];rw[nM,qa,oM]);have v:(((FT).symm (d.toLp i):L2):F3) =ᵐ[vl] q2 c j a:=by refine (ql m d).trans (oF λ x=>?_);rw[fIv];unfold q2;refine iCA (oF λ b=>?_);dsimp only[i,l];congr 1;ring
 have r:MemLp (q2 c j a) 2 vl:=(lpM _).ae_eq v;refine ⟨r.norm.integrable_sq,?_⟩
 have k:‖(FT).symm (d.toLp i)‖=‖h.toLp l‖:=by
  rw[(FT).symm.norm_map];have s:d.toLp i=qc a (h.toLp l):=by apply Lp.ext;filter_upwards [d.coeFn_toLp,qh a (h.toLp l),h.coeFn_toLp] with b w h2 h3;rw[w,h2,h3]
  rw[s,(qc a).norm_map]
 have w:∫⁻ x,eR (‖q2 c j a x‖^2) = eR (‖h.toLp l‖^2):=by
  rw[<- k];have q:∫⁻ x,eR (‖q2 c j a x‖^2) = ∫⁻ x,eR (‖(((FT).symm (d.toLp i):L2):F3) x‖^2):=by refine lCA ?_;filter_upwards [v] with x y;rw[y]
  rw[q];have z:eLpNorm (((FT).symm (d.toLp i):L2):F3) 2 vl = (∫⁻ x,eR (‖(((FT).symm (d.toLp i):L2):F3) x‖^2))^(1/2:O):=by rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two]
  rw[lpN,eRpw toReal_nonneg,eRt (Lp.eLpNorm_ne_top _),z,<- eRnc,<- eRM'];norm_num
 rw[<- eFi r.norm.integrable_sq (oF λ _=>sN _)] at w;exact (ENNReal.ofReal_eq_ofReal_iff (iN λ _=>sN _) (sN _)).mp w
lemma wE {u:F3} (hu:ContDiff O 2 u) (x:R3):
  Δ u x=∑ j:J3,deriv (λ s:O=>deriv (λ r:O=>u ((x+s • single j 1) +r • single j 1)) 0) 0:=by
 have d:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (J3) O)) x;rw[d];refine fSC rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply];set v:R3:=single j 1;rw[iteratedFDeriv_two_apply]
 have h:∀ y:R3,deriv (λ r:O=>u (y+r • v)) 0=fderiv O u y v:=λ y=>by
  have a:HD (λ r:O=>y+r • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add y
  have g:HasFDerivAt u (fderiv O u y) (y+(0:O) • v):=by rw[zero_smul,add_zero];exact (hu.differentiable (by norm_num) y).hasFDerivAt
  exact (g.comp_hasDerivAt 0 a).deriv
 simp_rw [h];have b:ContDiff O 1 (fderiv O u):=hu.fderiv_right (m:=1) (by norm_num);have a:HD (λ s:O=>x+s • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
 have e:HasFDerivAt (λ y:R3=>fderiv O u y v) ((ContinuousLinearMap.apply O Cc v).comp (fderiv O (fderiv O u) x)) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact (ContinuousLinearMap.apply O Cc v).hasFDerivAt.comp x (b.differentiable (by simp) x).hasFDerivAt
 have c:HD (λ s:O=>fderiv O u (x+s • v) v) (fderiv O (fderiv O u) x v v) 0:=by simpa [Function.comp_def] using e.comp_hasDerivAt 0 a
 exact c.deriv.symm
lemma qi {F:Type*} [NormedAddCommGroup F] [NormedSpace O F]
  {f:R3->F} (hf:HCS f) (v:R3):
  HCS (λ x=>fderiv O f x v):=
 (hf.fderiv O).comp_left (g:=λ L:R3 →L[O] F=>L v) rfl
lemma qg {F:Type*} [NormedAddCommGroup F] [NormedSpace O F]
  {f:R3->F} (hf:ContDiff O 2 f) (v:R3):
  ContDiff O 1 (λ x=>fderiv O f x v):=
 (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
lemma vs {g u:F3} (hg:ContDiff O 2 g) (hg_supp:HCS g)
  (hu:ContDiff O 2 u) (j:J3) (x₀:R3):
  ∫ t:O,g (x₀+t • single j (1:O)) *fderiv O (λ y=>fderiv O u y (single j (1:O))) (x₀+t • single j (1:O)) (single j (1:O)) =
  ∫ t:O,fderiv O (λ y=>fderiv O g y (single j (1:O))) (x₀+t • single j (1:O)) (single j (1:O)) *u (x₀+t • single j (1:O)):=by
 set v:R3:=single j (1:O);let J:F3:=λ y=>fderiv O g y v;let G:F3:=λ y=>fderiv O J y v;let L:F3:=λ y=>fderiv O u y v;let K:F3:=λ y=>fderiv O L y v;have o:ContDiff O 1 J:=qg hg v;have n:ContDiff O 1 L:=qg hu v;have k:Continuous J:=o.continuous;have w:Continuous G:=(o.continuous_fderiv (by simp)).clm_apply cC;have i:Continuous L:=n.continuous;have q:Continuous K:=(n.continuous_fderiv (by simp)).clm_apply cC;have m:HCS J:=qi hg_supp v;have r:HCS G:=qi m v;let a:O->Cc:=λ t=>g (x₀+t • v);let a':O->Cc:=λ t=>J (x₀+t • v);let a'':O->Cc:=λ t=>G (x₀+t • v);let b:O->Cc:=λ t=>u (x₀+t • v);let b':O->Cc:=λ t=>L (x₀+t • v);let b'':O->Cc:=λ t=>K (x₀+t • v);have h:∀ t:O,HD (λ s:O=>x₀+s • v) v t:=λ t=>by simpa using (hDI t).smul_const v |>.const_add x₀
 have D:∀ t,HD a (a' t) t:=λ t =>
  (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (h t)
 have B:∀ t,HD a' (a'' t) t:=λ t =>
  (o.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h t)
 have C:∀ t,HD b (b' t) t:=λ t =>
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (h t)
 have A:∀ t,HD b' (b'' t) t:=λ t =>
  (n.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h t)
 have e:∀ {c:F3},HCS c->HCS (λ t:O=>c (x₀+t • v)):=by
  intro c hφ;obtain ⟨R,hR⟩:=hφ.isBounded.subset_closedBall (0:R3);refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(max R 0+‖x₀‖)) (b:=max R 0+‖x₀‖)) ?_;intro t ht;have H:x₀+t • v∈tsupport c:=subset_tsupport c ht;have M:‖x₀+t • v‖≤R:=by simpa [mem_closedBall,dZR] using hR H
  have N:|t|≤‖x₀+t • v‖+‖x₀‖:=by
   have P:|t|=‖t • v‖:=by rw[norm_smul,norm_eq_abs,PiLp.norm_single,norm_one,mO]
   calc |t|=‖t • v‖:=P
    _=‖(x₀+t • v)-x₀‖:=by congr 1;abel
    _ ≤ ‖x₀+t • v‖+‖x₀‖:=nS (x₀+t • v) x₀
  exact abs_le.mp (by linarith [lML R 0])
 have d:Continuous (λ t:O=>x₀+t • v):=cC.add (cId.smul cC);have p:HCS a:=e hg_supp;have l:HCS a':=e m;have z:HCS a'':=e r;have F:∫ t:O,a t*b'' t=- ∫ t:O,a' t*b' t:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>D t) (λ t _=>A t) (((hg.continuous.comp d).mul (q.comp d)).iHCS p.mul_right) (((k.comp d).mul (i.comp d)).iHCS l.mul_right) (((hg.continuous.comp d).mul (i.comp d)).iHCS p.mul_right);have E:∫ t:O,a' t*b' t=- ∫ t:O,a'' t*b t:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>B t) (λ t _=>C t) (((k.comp d).mul (i.comp d)).iHCS l.mul_right) (((w.comp d).mul (hu.continuous.comp d)).iHCS z.mul_right) (((k.comp d).mul (hu.continuous.comp d)).iHCS l.mul_right);rw[F,E,neg_neg]
lemma v3 {g u:F3} (hg:ContDiff O 2 g) (hg_supp:HCS g)
  (hu:ContDiff O 2 u) (j:J3):
  ∫ x:R3,g x *deriv (λ s:O=>deriv (λ r:O=>u ((x+s • single j 1) +r • single j 1)) 0) 0 =
  ∫ x:R3,deriv (λ s:O=>deriv (λ r:O=>g ((x+s • single j 1) +r • single j 1)) 0) 0*u x:=by
 set v:R3:=single j (1:O)
 have B:∀ (f:F3),ContDiff O 1 f->∀ y:R3,deriv (λ r:O=>f (y+r • v)) 0=fderiv O f y v:=λ f hf y=>by
  have w:HD (λ r:O=>y+r • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add y
  have C:HasFDerivAt f (fderiv O f y) (y+(0:O) • v):=by rw[zero_smul,add_zero];exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (C.comp_hasDerivAt 0 w).deriv
 have A:∀ (f:F3),ContDiff O 2 f->∀ y:R3,deriv (λ s:O=>deriv (λ r:O=>f ((y+s • v)+r • v)) 0) 0 = fderiv O (λ z=>fderiv O f z v) y v:=λ f hf y=>by simp_rw [B f (hf.of_le (by norm_num))];exact B (λ z=>fderiv O f z v) (qg hf v) y
 simp_rw [A u hu,A g hg];have q:ContDiff O 1 (λ y=>fderiv O g y v):=qg hg v;have o:ContDiff O 1 (λ y=>fderiv O u y v):=qg hu v;have e:Continuous (λ y:R3=>fderiv O (λ z=>fderiv O g z v) y v):=(q.continuous_fderiv (by simp)).clm_apply cC;have c:Continuous (λ y:R3=>fderiv O (λ z=>fderiv O u z v) y v):=(o.continuous_fderiv (by simp)).clm_apply cC;have d:HCS (λ y:R3=>fderiv O (λ z=>fderiv O g z v) y v):=qi (qi hg_supp v) v;have m:Integrable (λ x:R3=>g x*fderiv O (λ z=>fderiv O u z v) x v) vl:=(hg.continuous.mul c).iHCS (hg_supp.mul_right);have l:Integrable (λ x:R3=>fderiv O (λ z=>fderiv O g z v) x v*u x) vl:=(e.mul hu.continuous).iHCS (d.mul_right);let a:R3 ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (J3->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J3=>O) j);have n:MeasurePreserving a (vl:Measure R3) ((vl:Measure O).prod vl):=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (J3)).trans (volume_preserving_piFinSuccAbove (λ _:J3=>O) j);have b:∀ (F:F3),Integrable F vl -> ∫ x:R3,F x=∫ y:Fin 2->O,∫ t:O,F (a.symm (t,y)):=λ F hF=>by rw[<- n.symm.integral_comp a.symm.measurableEmbedding F];have hF':Integrable (λ p:O × (Fin 2->O)=>F (a.symm p)) (vl.prod vl):=(n.symm.integrable_comp_emb a.symm.measurableEmbedding).mpr hF;rw[integral_prod_symm _ hF']
 rw[b _ m,b _ l];refine iCA (oF λ y=>?_)
 have h:∀ t:O,a.symm (t,y)=a.symm (0,y)+t • v:=λ t=>by
  ext i;dsimp only[a,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
  by_cases hij:i=j
  ·subst hij;simp[v]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij
   simp[v,Fin.succAbove_ne]
 have E:∫ t:O,g (a.symm (t,y))*fderiv O (λ z=>fderiv O u z v) (a.symm (t,y)) v = ∫ t:O,g (a.symm (0,y)+t • v)*fderiv O (λ z=>fderiv O u z v) (a.symm (0,y)+t • v) v:=iCA (oF λ t=>by dsimp only;rw[h t]);have D:∫ t:O,fderiv O (λ z=>fderiv O g z v) (a.symm (t,y)) v*u (a.symm (t,y)) = ∫ t:O,fderiv O (λ z=>fderiv O g z v) (a.symm (0,y)+t • v) v*u (a.symm (0,y)+t • v):=iCA (oF λ t=>by dsimp only;rw[h t]);dsimp only;rw[E,D];exact vs hg hg_supp hu j (a.symm (0,y))
def qm:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=one_pos
 rIn_lt_rOut:=by norm_num
def qb (R:O) (x:R3):O:=qm (R⁻¹ • x)
lemma qn (R:O):ContDiff O 2 (qb R):=(qm.contDiff (n:=2)).comp (contDiff_id.const_smul R⁻¹)
lemma qT (R:O) (x:R3):0≤qb R x:=qm.nonneg
lemma qU (R:O) (x:R3):qb R x≤1:=qm.le_one
lemma qL {R:O} (hR:0<R) {x:R3} (hx:‖x‖≤R):
  qb R x=1:=by
 apply qm.one_of_mem_closedBall;simp only[qm,mem_closedBall,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,inv_mul_le_iff₀ hR,mO];exact hx
lemma qx {R:O} (hR:0<R) {x:R3} (hx:2*R≤‖x‖):
  qb R x=0:=by
 apply qm.zero_of_le_dist;simp only[qm,dZR,norm_smul,norm_eq_abs,abs_inv,aOP hR,le_inv_mul_iff₀ hR];linarith
lemma w3 {R:O} (hR:0<R):HCS (qb R):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) ?_;intro x hx;simp only[mem_closedBall,dZR]
 by_contra hgt;push Not at hgt
 exact hx (qx hR hgt.le)
lemma qZ {R:O} (hR:0<R) (j:J3) {x:R3}
  (hor:‖x‖<R ∨ 2*R<‖x‖):
  deriv (λ s:O=>qb R (x+s • single j (1:O))) 0=0 /\
  deriv (λ s:O=>deriv (λ r:O=>qb R ((x+s • single j (1:O)) +r • single j (1:O))) 0) 0=0:=by
 set v:R3:=single j (1:O)
 have d:∃ c:O,qb R =ᶠ[𝓝 x] λ _=>c:=by
  rcases hor with hlt | hgt
  ·refine ⟨1,Filter.eventually_of_mem ((Metric.isOpen_ball (x:=(0:R3)) (ε:=R)).mem_nhds (by simpa [mem_ball,dZR] using hlt)) λ y hy=>?_⟩
   exact qL hR (by rw[mem_ball,dZR] at hy;exact hy.le)
  ·refine ⟨0,Filter.eventually_of_mem ((Metric.isClosed_closedBall (x:=(0:R3)) (ε:=2*R)).isOpen_compl.mem_nhds (by simp[mem_closedBall,dZR,not_le.mpr hgt])) λ y hy=>?_⟩
   exact qx hR (by simp[mem_closedBall,dZR] at hy;linarith)
 obtain ⟨c,hc⟩:=d
 have b:∀ᶠ y in 𝓝 x,deriv (λ s:O=>qb R (y+s • v)) 0=0:=by
  filter_upwards [hc.eventually_nhds] with y hy
  have g:(λ s:O=>qb R (y+s • v)) =ᶠ[𝓝 (0:O)] λ _=>c:=by
   have a:Tendsto (λ s:O=>y+s • v) (𝓝 (0:O)) (𝓝 (y+(0:O) • v)):=(cC.add (cId.smul cC)).continuousAt;rw[zero_smul,add_zero] at a;exact a.eventually hy
  rw[g.deriv_eq,deriv_const]
 refine ⟨b.self_of_nhds,?_⟩
 have e:(λ s:O=>deriv (λ r:O=>qb R ((x+s • v)+r • v)) 0) =ᶠ[𝓝 (0:O)] λ _=>0:=by
  have a:Tendsto (λ s:O=>x+s • v) (𝓝 (0:O)) (𝓝 (x+(0:O) • v)):=(cC.add (cId.smul cC)).continuousAt;rw[zero_smul,add_zero] at a;exact a.eventually b
 rw[e.deriv_eq,deriv_const]
lemma zJ:
  ∃ M:O,0<M/\∀ (R:O),0<R->∀ (j:J3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖ -> deriv (λ s:O=>qb R (x+s • single j (1:O))) 0=0 /\deriv (λ s:O=>deriv (λ r:O=>qb R ((x+s • single j (1:O)) +r • single j (1:O))) 0) 0=0) /\
   |deriv (λ s:O=>qb R (x+s • single j (1:O))) 0|≤M/R /\
   |deriv (λ s:O=>deriv (λ r:O=>qb R ((x+s • single j (1:O)) +r • single j (1:O))) 0) 0|≤M/R^2:=by
 have hχ_cd:ContDiff O 2 qm:=qm.contDiff (n:=2)
 have t:∀ j:J3,∃ M:O,∀ y:R3,|fderiv O qm y (single j (1:O))|≤M:=by
  intro j;have w:Continuous (λ y:R3=>fderiv O qm y (single j (1:O))):=(qg hχ_cd (single j (1:O))).continuous;have b:HCS (λ y:R3=>fderiv O qm y (single j (1:O))):=qi qm.hasCompactSupport _;obtain ⟨M,hM⟩:=b.exists_bound_of_continuous w;exact ⟨M,λ y=>by simpa [norm_eq_abs] using hM y⟩
 have q:∀ j:J3,∃ M:O,∀ y:R3,
   |fderiv O (λ z=>fderiv O qm z (single j (1:O))) y (single j (1:O))|≤M:=by
  intro j;set v:R3:=single j (1:O);have a:ContDiff O 1 (λ z=>fderiv O qm z v):=qg hχ_cd v;have w:Continuous (λ y:R3=>fderiv O (λ z=>fderiv O qm z v) y v):=(a.continuous_fderiv (by simp)).clm_apply cC;have b:HCS (λ y:R3=>fderiv O (λ z=>fderiv O qm z v) y v):=qi (qi qm.hasCompactSupport v) v;obtain ⟨M,hM⟩:=b.exists_bound_of_continuous w;exact ⟨M,λ y=>by simpa [norm_eq_abs] using hM y⟩
 choose M1 hM1 using t
 choose M2 hM2 using q
 set M:O:=max 1 (Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:J3=>max (M1 j) (M2 j));have i:0<M:=lt_of_lt_of_le one_pos (lML _ _)
 have m:∀ j:J3,M1 j≤M:=λ j =>
  (lML _ _).trans ((Finset.le_sup' (λ k:J3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _))
 have l:∀ j:J3,M2 j≤M:=λ j =>
  (lMR _ _).trans ((Finset.le_sup' (λ k:J3=>max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (lMR _ _))
 refine ⟨M,i,λ R hR j x=>?_⟩;set v:R3:=single j (1:O)
 have e:∀ y:R3,deriv (λ s:O=>qb R (y+s • v)) 0 = R⁻¹*fderiv O qm (R⁻¹ • y) v:=λ y=>by
  have c:HD (λ s:O=>R⁻¹ • (y+s • v)) (R⁻¹ • v) 0:=by
   have A:HD (λ s:O=>y+s • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add y
   exact A.const_smul R⁻¹
  have u:HasFDerivAt qm (fderiv O qm (R⁻¹ • y)) (R⁻¹ • (y+(0:O) • v)):=by rw[zero_smul,add_zero];exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have d:=u.comp_hasDerivAt 0 c;change deriv (qm ∘ λ s:O=>R⁻¹ • (y+s • v)) 0=_;rw[d.deriv,map_smul,sEM]
 have g:deriv (λ s:O=>deriv (λ r:O=>qb R ((x+s • v)+r • v)) 0) 0 = R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qm z v) (R⁻¹ • x) v:=by
  simp_rw [e]
  have c:HD (λ s:O=>R⁻¹ • (x+s • v)) (R⁻¹ • v) 0:=by
   have A:HD (λ s:O=>x+s • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
   exact A.const_smul R⁻¹
  have a:ContDiff O 1 (λ z=>fderiv O qm z v):=qg hχ_cd v;have p:HasFDerivAt (λ z:R3=>fderiv O qm z v) (fderiv O (λ z=>fderiv O qm z v) (R⁻¹ • x)) (R⁻¹ • (x+(0:O) • v)):=by rw[zero_smul,add_zero];exact (a.differentiable (by simp) _).hasFDerivAt
  have d:=(p.comp_hasDerivAt 0 c).const_mul R⁻¹;have o:R⁻¹*(fderiv O (λ z=>fderiv O qm z v) (R⁻¹ • x) (R⁻¹ • v)) = R⁻¹*R⁻¹*fderiv O (λ z=>fderiv O qm z v) (R⁻¹ • x) v:=by rw[map_smul,sEM];ring
  rw[<- o];exact d.deriv
 refine ⟨λ hor=>qZ hR j hor,?_,?_⟩
 ·rw[e x,abs_mul,abs_inv,aOP hR,inv_mul_eq_div]
  exact dLD ((hM1 j _).trans (m j)) hR.le
 ·rw[g,abs_mul,abs_mul,abs_inv,aOP hR,<- sq,inv_pow,inv_mul_eq_div]
  exact dLD ((hM2 j _).trans (l j)) (sN R)
lemma wW {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):
  MemLp (s.u t) 2 vl:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht;rw[hf];exact f.memLp 2 vl
lemma qE {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):
  MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl:=by
 obtain ⟨f,hf⟩:=s.schwartz t ht;rw[hf];obtain ⟨C,hC⟩:=f.decay' 0 0;set M:=max C 0
 have c:∀ x,‖(f:F3) x‖≤M:=λ x=>by
  have b:=hC x;simp only[pow_zero,oM,nIF0] at b;exact b.trans (lML _ _)
 have a:MemLp (λ x:R3=>(M^4:O) • (f:F3) x) 2 vl:=(f.memLp 2 vl).const_smul (M^4);refine a.mono ?_ (oF λ x=>?_)
 ·exact (((cOR.comp f.continuous.norm).pow 4).mul f.continuous).aM
 ·rw[nM,norm_pow,norm_real,rN (nN _),norm_smul,rN (by positivity)]
  exact mR (pLP (nN _) (c x) 4) (nN _)
open Classical in
def zK {l:O} (s:Sln l) (t:O):L2:=
 if h:MemLp (s.u t) 2 vl then h.toLp (s.u t) else 0
open Classical in
def qG {l:O} (s:Sln l) (t:O):L2:=
 if h:MemLp (λ x=>‖s.u t x‖^4*s.u t x) 2 vl then h.toLp (λ x=>‖s.u t x‖^4*s.u t x) else 0
lemma ve {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):
  (zK s t:F3) =ᵐ[vl] s.u t:=by
 have h:=wW s ht;simp only[zK,dif_pos h];exact h.coeFn_toLp
lemma zR {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):
  (qG s t:F3) =ᵐ[vl] λ x=>‖s.u t x‖^4*s.u t x:=by
 have h:=qE s ht;simp only[qG,dif_pos h];exact h.coeFn_toLp
lemma v1 {l:O} (s:Sln l) {t:O} (ht:t∈Icc (-l) l):
  ‖qG s t‖^2=∫ x:R3,‖s.u t x‖^10:=by
 have h:=qE s ht;have c:=zR s ht;have a:∀ x:R3,‖(‖s.u t x‖^4:Cc)*s.u t x‖^2=‖s.u t x‖^10:=λ x=>by rw[nM,norm_pow,norm_real,rN (nN _)];ring
 have b:Integrable (λ x:R3=>‖s.u t x‖^10) vl:=h.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact a x);have d:eLpNorm (qG s t:F3) 2 vl = (∫⁻ x:R3,eR (‖s.u t x‖^10))^(1/2:O):=by rw[eCA c,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two,a]
 rw[lpN,<- toReal_pow,d,<- eRnc,<- eRM',
  show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
  <- eFi b (oF λ _=>by positivity),
  toR (iN λ _=>by positivity)]
open Classical in
lemma qV {l:O} (s:Sln l):
  IgO (qG s) (Icc (-l) l) vl:=by
 have j:CO (uncurry s.u) (Icc (-l) l ×ˢ univ):=s.smooth.continuousOn
 let g:ℕ->O->F3:=λ n a x =>
  ((qb ((n:O)+1) x:O):Cc)*(‖s.u a x‖^4*s.u a x)
 have c:∀ n:ℕ,∀ a∈Icc (-l) l,MemLp (g n a) 2 vl:=λ n a hτ=>by
  refine (qE s hτ).mono ?_ (oF λ x=>?_)
  ·have w:Continuous (s.u a):=by
    obtain ⟨f,hf⟩:=s.schwartz a hτ;rw[hf];exact f.continuous
   exact ((cOR.comp (qn ((n:O)+1)).continuous).mul (((cOR.comp w.norm).pow 4).mul w)).aM
  ·dsimp only[g]
   rw[nM,norm_real,rN (qT _ _)];exact mL1L (nN _) (qU _ _)
 let b:ℕ->O -> L2:=λ n a =>
  if h:MemLp (g n a) 2 vl then h.toLp (g n a) else 0
 have m:∀ n:ℕ,CO (b n) (Icc (-l) l):=by
  intro n;set R:O:=(n:O)+1;have S:0<R:=by positivity
  have C:IsCompact (Icc (-l) l ×ˢ cB (0:R3) (2*R)):=isCompact_Icc.prod (isCompact_closedBall _ _);obtain ⟨B,hB⟩:=C.exists_bound_of_continuousOn (j.mono (prod_mono_right (subset_univ _)));set E:=max B 0
  have K:∀ a∈Icc (-l) l,∀ x∈cB (0:R3) (2*R),‖s.u a x‖≤E:=λ a hτ x hx =>
   (hB (a,x) ⟨hτ,hx⟩).trans (lML _ _)
  have k:Integrable (λ x:R3=>if ‖x‖≤2*R then (1:O) else 0) vl:=by
   have J:(λ x:R3=>if ‖x‖≤2*R then (1:O) else 0) = (cB (0:R3) (2*R)).indicator (λ _=>(1:O)):=by ext x;simp[indicator,mem_closedBall,dZR]
   rw[J];exact (iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
  intro a₀ hτ₀;rw[ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have A:∀ a∈Icc (-l) l,‖b n a-b n a₀‖^2=∫ x:R3,‖g n a x-g n a₀ x‖^2:=λ a hτ=>by
   have t:=c n a hτ;have z:=c n a₀ hτ₀;have r:((b n a-b n a₀:L2):F3) =ᵐ[vl] λ x=>g n a x-g n a₀ x:=by simp only[b,dif_pos t,dif_pos z];filter_upwards [Lp.coeFn_sub (t.toLp (g n a)) (z.toLp (g n a₀)),t.coeFn_toLp,z.coeFn_toLp] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc]
   have p:=(lpM (b n a-b n a₀)).ae_eq r;have L:eLpNorm ((b n a-b n a₀:L2):F3) 2 vl = (∫⁻ x:R3,eR (‖g n a x-g n a₀ x‖^2))^(1/2:O):=by rw[eCA r,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two]
   rw[lpN,<- toReal_pow,L,<- eRnc,<- eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    <- eFi p.norm.integrable_sq (oF λ _=>sN _),
    toR (iN λ _=>sN _)]
  have e:Tendsto (λ a=>∫ x:R3,‖g n a x-g n a₀ x‖^2) (𝓝[Icc (-l) l] a₀) (𝓝 0):=by
   have z:(0:O)=∫ _x:R3,(0:O):=by simp
   rw[z]
   refine tendsto_integral_filter_of_dominated_convergence (λ x=>(2*E^5)^2*if ‖x‖≤2*R then (1:O) else 0) (eventually_nhdsWithin_of_forall λ a hτ =>
     (((c n a hτ).aM.sub (c n a₀ hτ₀).aM).norm.pow 2))
    (eventually_nhdsWithin_of_forall λ a hτ=>oF λ x=>by
     rw[rN (sN _)]
     by_cases hx:‖x‖≤2*R
     ·rw[iP hx,mO]
      have F:x∈cB (0:R3) (2*R):=by simpa [mem_closedBall,dZR]
      have v:‖g n a x-g n a₀ x‖≤2*E^5:=by
       have o:∀ σ∈Icc (-l) l,‖g n σ x‖≤E^5:=λ σ hσ=>by
        dsimp only[g];rw[nM,nM,norm_pow,norm_real,norm_real,rN (qT _ _),rN (nN _)]
        calc
         qb R x*(‖s.u σ x‖^4*‖s.u σ x‖)
          ≤ 1*(E^4*E):=mul_le_mul (qU _ _)
           (mul_le_mul (pLP (nN _) (K σ hσ x F) 4) (K σ hσ x F)
            (nN _) (by positivity)) (by positivity) zero_le_one
         _=E^5:=by ring
       exact (nS _ _).trans (by linarith [o a hτ,o a₀ hτ₀])
      exact pLP (nN _) v 2
     ·rw[iNg hx,mZ]
      have hχ0:qb ((n:O)+1) x=0:=qx S (le_of_not_ge hx)
      simp[g,hχ0])
    (k.const_mul _)
    (oF λ x=>by
     have y:CO (λ a=>s.u a x) (Icc (-l) l):=j.comp (continuousOn_id.prodMk continuousOn_const) (λ a hτ=>⟨hτ,mU x⟩);have D:CO (λ a=>g n a x) (Icc (-l) l):=continuousOn_const.mul (((cOR.comp_continuousOn y.norm).pow 4).mul y);have t:=((D a₀ hτ₀).tendsto.sub (tendsto_const_nhds (x:=g n a₀ x))).norm.pow 2
     simpa using t)
  have d:=(Real.continuous_sqrt.tendsto 0).comp e;rw[rSZ] at d;refine d.congr' (eventually_nhdsWithin_of_forall λ a hτ=>?_);dsimp only[Function.comp_apply];rw[<- A a hτ,rSqS (nN _)]
 have i:∀ a∈Icc (-l) l,Tendsto (λ n=>b n a) atTop (𝓝 (qG s a)):=by
  intro a hτ;rw[tendsto_iff_norm_sub_tendsto_zero]
  have A:∀ n:ℕ,‖b n a-qG s a‖^2 = ∫ x:R3,(1-qb ((n:O)+1) x)^2*‖s.u a x‖^10:=λ n=>by
   have t:=c n a hτ;have L:=qE s hτ;have r:((b n a-qG s a:L2):F3) =ᵐ[vl] λ x=>((qb ((n:O)+1) x-1:O):Cc)*(‖s.u a x‖^4*s.u a x):=by simp only[b,dif_pos t,qG,dif_pos L];filter_upwards [Lp.coeFn_sub (t.toLp (g n a)) (L.toLp (λ x=>‖s.u a x‖^4*s.u a x)),t.coeFn_toLp,L.coeFn_toLp] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc];dsimp only[g];push_cast;ring
   have p:=(lpM (b n a-qG s a)).ae_eq r;have o:∀ x:R3,‖((qb ((n:O)+1) x-1:O):Cc)*(‖s.u a x‖^4*s.u a x)‖^2 = (1-qb ((n:O)+1) x)^2*‖s.u a x‖^10:=λ x=>by rw[nM,nM,norm_pow,norm_real,norm_real,norm_eq_abs,rN (nN _),mP,sq_abs];ring
   have H:Integrable (λ x:R3=>(1-qb ((n:O)+1) x)^2*‖s.u a x‖^10) vl:=p.norm.integrable_sq.congr (oF λ x=>by dsimp only;exact o x);have Q:eLpNorm ((b n a-qG s a:L2):F3) 2 vl = (∫⁻ x:R3,eR ((1-qb ((n:O)+1) x)^2*‖s.u a x‖^10))^(1/2:O):=by rw[eCA r,eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>?_;rw[<- eRN,eRp (nN _),rpow_two,o]
   rw[lpN,<- toReal_pow,Q,<- eRnc,<- eRM',
    show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
    <- eFi H (oF λ _=>by positivity),
    toR (iN λ _=>by positivity)]
  have q:Integrable (λ x:R3=>‖s.u a x‖^10) vl:=by
   have h:=(qE s hτ).norm.integrable_sq;refine h.congr (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
  have e:Tendsto (λ n:ℕ=>∫ x:R3,(1-qb ((n:O)+1) x)^2*‖s.u a x‖^10) atTop (𝓝 0):=by
   have z:(0:O)=∫ _x:R3,(0:O):=by simp
   rw[z]
   refine tDOM (λ x=>‖s.u a x‖^10) (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz a hτ;rw[hf]
     exact (((cC.sub (qn _).continuous).pow 2).mul (f.continuous.norm.pow 10)).aM)
    q
    (λ n=>oF λ x=>by
     rw[rN (by positivity)]
     have G:(1-qb ((n:O)+1) x)^2≤1:=by
      have z:=qT ((n:O)+1) x;have t:=qU ((n:O)+1) x;nlinarith
     exact mL1L (by positivity) G)
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have v:‖x‖≤(n:O)+1:=by
      have:(N:O)≤(n:O):=by exact_mod_cast hn
      linarith
     dsimp only
     rw[qL (by positivity) v];ring)
  have d:=(Real.continuous_sqrt.tendsto 0).comp e;rw[rSZ] at d;refine d.congr λ n=>?_;dsimp only[Function.comp_apply];rw[<- A n,rSqS (nN _)]
 have P:ASM (qG s) (vl.restrict (Icc (-l) l)):=aestronglyMeasurable_of_tendsto_ae atTop (λ n=>(m n).aM mIcc) (aRoM mIcc i);have q:IgO (λ a=>1+∫ x:R3,‖s.u a x‖^10) (Icc (-l) l) vl:=(iOC (hs:=measure_Icc_lt_top.ne)).add s.L10_loc;refine q.mono' P (aRoM mIcc λ a hτ=>?_);have M:=v1 s hτ;have v:‖qG s a‖≤1+‖qG s a‖^2:=by nlinarith [sN (‖qG s a‖-1)]
 linarith
lemma qk (b:S3) (a:O):
  Continuous (q1 b a):=by
 have h:q1 b a=uncurry (q1 b) ∘ Prod.mk a:=rfl;rw[h];exact (qe b).comp (Continuous.prodMk_right a)
lemma qC (b:S3) (j:J3) (a:O):
  Continuous (q2 b j a):=by
 have h:q2 b j a=uncurry (q2 b j) ∘ Prod.mk a:=rfl;rw[h];exact (qM b j).comp (Continuous.prodMk_right a)
lemma z7 (b:S3) (a:O):
  Continuous (qj b a):=by
 have h:qj b a=uncurry (qj b) ∘ Prod.mk a:=rfl;rw[h];exact (wp b).comp (Continuous.prodMk_right a)
def qy (R:O) (j:J3) (x:R3):O:=deriv (λ a:O=>qb R (x+a • single j (1:O))) 0
def w4 (R:O) (j:J3) (x:R3):O:=deriv (λ a:O=>qy R j (x+a • single j (1:O))) 0
lemma zp (R:O) (j:J3) (x:R3):
  qy R j x=fderiv O (qb R) x (single j (1:O)):=by
 set v:R3:=single j (1:O);have b:HD (λ a:O=>x+a • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
 have c:HasFDerivAt (qb R) (fderiv O (qb R) x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact ((qn R).differentiable (by norm_num) x).hasFDerivAt
 exact (c.comp_hasDerivAt 0 b).deriv
lemma wm (R:O) (j:J3):ContDiff O 1 (qy R j):=by
 have a:qy R j=λ x=>fderiv O (qb R) x (single j (1:O)):=funext (zp R j);rw[a];exact qg (qn R) _
lemma zg (R:O) (j:J3):Continuous (qy R j):=(wm R j).continuous
lemma zo (R:O) (j:J3) (x:R3):
  w4 R j x=fderiv O (qy R j) x (single j (1:O)):=by
 set v:R3:=single j (1:O);have b:HD (λ a:O=>x+a • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
 have c:HasFDerivAt (qy R j) (fderiv O (qy R j) x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact ((wm R j).differentiable (by simp) x).hasFDerivAt
 exact (c.comp_hasDerivAt 0 b).deriv
lemma zf (R:O) (j:J3):Continuous (w4 R j):=by
 have a:w4 R j=λ x=>fderiv O (qy R j) x (single j (1:O)):=funext (zo R j);rw[a];exact ((wm R j).continuous_fderiv (by simp)).clm_apply cC
lemma qN {a b R:O} (_hR:0<R) {H:O->F3}
  (hH_cont:CO (uncurry H) (Icc a b ×ˢ univ))
  (hH_supp:∀ c∈Icc a b,∀ x:R3,2*R<‖x‖->H c x=0):
  CO (λ c=>∫ x:R3,H c x) (Icc a b):=by
 have e:IsCompact (Icc a b ×ˢ cB (0:R3) (2*R)):=isCompact_Icc.prod (isCompact_closedBall _ _);obtain ⟨B,hB⟩:=e.exists_bound_of_continuousOn (hH_cont.mono (prod_mono_right (subset_univ _)));set i:=max B 0;have d:Integrable ((cB (0:R3) (2*R)).indicator (λ _=>i)) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne));intro c₀ hτ₀
 refine tendsto_integral_filter_of_dominated_convergence ((cB (0:R3) (2*R)).indicator (λ _=>i)) (eventually_nhdsWithin_of_forall λ c hτ=>by
   have h:Continuous (H c):=continuousOn_univ.mp (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (λ x _=>⟨hτ,mU x⟩))
   exact h.aM)
  (eventually_nhdsWithin_of_forall λ c hτ=>oF λ x=>by
   by_cases hx:x∈cB (0:R3) (2*R)
   ·rw[iM hx]
    exact (hB (c,x) ⟨hτ,hx⟩).trans (lML _ _)
   ·rw[iNM hx]
    have g:2*R<‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hx
    rw[hH_supp c hτ x g,nZ])
  d
  (oF λ x=>by
   have h:CO (λ c=>H c x) (Icc a b):=hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (λ c hτ=>⟨hτ,mU x⟩)
   exact (h c₀ hτ₀).tendsto)
lemma va (f:S3):
    ∫ x:R3,‖(f:F3) x‖^2/(‖x‖^2+1) ≤ 4*∫ x:R3,∑ j:J3,‖fderiv O (f:F3) x (single j (1:O))‖^2:=by
  have M:∀ x:R3,DifferentiableAt O (f:F3) x:=λ x =>
    (f.smooth 1).differentiable (by norm_num) x
  have d:∀ x:R3,‖x‖^2=∑ j:J3,(x j)^2:=λ x=>by
    rw[EuclideanSpace.norm_sq_eq];exact fSC rfl λ j _=>by rw[rNA,sq_abs]
  have l:∀ j:J3,Integrable (λ x:R3=>‖fderiv O (f:F3) x (single j (1:O))‖^2) vl:=λ j =>
    (SchwartzMap.evalCLM O R3 Cc (single j (1:O)) (SchwartzMap.fderivCLM O R3 Cc f)).memLp 2 vl |>.norm.integrable_sq
  have c:Integrable (λ x:R3=>‖(f:F3) x‖^2) vl:=(f.memLp 2 vl).norm.integrable_sq
  have w:∀ j:J3,∫ x:R3,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 = - ∫ x:R3,(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ):=λ j=>by
    set v:R3:=single j (1:O);let a:R3->O:=λ x=>x j/(‖x‖^2+1);let a':R3->O:=λ x=>(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2;let b:R3->O:=λ x=>‖(f:F3) x‖^2;let b':R3->O:=λ x=>2*⟪(f:F3) x,fderiv O (f:F3) x v⟫_ℝ
    have S:∀ x:R3,|a x|≤1:=λ x=>by
      dsimp only[a];rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one (by positivity)]
      have u:|x j|≤‖x‖:=by
        have:=pNL x j;simpa [rNA] using this
      nlinarith only [sN (‖x‖-1),u,abs_nonneg (x j)]
    have V:∀ x:R3,|a' x|≤2:=λ x=>by
      dsimp only[a'];rw[abs_div,aOP (by positivity:(0:O)<(‖x‖^2+1)^2),div_le_iff₀ (by positivity)];have u:(x j)^2≤‖x‖^2:=by rw[d];exact Finset.single_le_sum (λ i _=>sN (x i)) (Finset.mem_univ j)
      have W:‖x‖^2+1-2*(x j)^2≤2*(‖x‖^2+1)^2:=by nlinarith only [sN ‖x‖,sN (x j)]
      have h2:-(2*(‖x‖^2+1)^2)≤‖x‖^2+1-2*(x j)^2:=by nlinarith only [u,sN ‖x‖]
      exact abs_le.mpr ⟨h2,W⟩
    have A:Continuous a:=(pCA 2 (λ _:J3=>O) j).div ((cN.pow 2).add cC) (λ x=>by positivity);have J:Continuous a':=(((cN.pow 2).add cC).sub (cC.mul ((pCA 2 (λ _:J3=>O) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (λ x=>by positivity);have z:Continuous b:=f.continuous.norm.pow 2;have H:Continuous b':=cC.mul (f.continuous.inner (SchwartzMap.evalCLM O R3 Cc v (SchwartzMap.fderivCLM O R3 Cc f)).continuous)
    have R:Integrable (λ x=>a x*b x) vl:=
      c.mono' (A.mul z).aM (oF λ x=>by
        rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:F3) x‖)]
        exact mL1L (sN _) (S x))
    have r:Integrable (λ x=>a' x*b x) vl:=
      (c.const_mul 2).mono' (J.mul z).aM (oF λ x=>by
        rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:F3) x‖)]
        exact mR (V x) (sN _))
    have q:Integrable (λ x=>a x*b' x) vl:=by
      refine (c.add (l j)).mono' (A.mul H).aM (oF λ x=>?_);rw[rNA,abs_mul];have h4:|b' x|≤‖(f:F3) x‖^2+‖fderiv O (f:F3) x v‖^2:=by dsimp only[b'];rw[abs_mul,aOP (by norm_num:(0:O)<2)];have N:|⟪(f:F3) x,fderiv O (f:F3) x v⟫_ℝ| ≤ ‖(f:F3) x‖*‖fderiv O (f:F3) x v‖:=abs_real_inner_le_norm _ _;nlinarith only [N,sN (‖(f:F3) x‖-‖fderiv O (f:F3) x v‖)]
      exact (mL1L (abs_nonneg _) (S x)).trans h4
    let e:R3 ≃ᵐ O × (Fin 2->O):=(MeasurableEquiv.toLp 2 (J3->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J3=>O) j);have o:MeasurePreserving e (vl:Measure R3) ((vl:Measure O).prod vl):=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (J3)).trans (volume_preserving_piFinSuccAbove (λ _:J3=>O) j);have B:∀ (F:R3->O),Integrable F vl -> ∫ x:R3,F x=∫ y:Fin 2->O,∫ t:O,F (e.symm (t,y)):=λ F hF=>by rw[<- o.symm.integral_comp e.symm.measurableEmbedding F];exact integral_prod_symm _ ((o.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF)
    rw[B _ r,B _ q,<- integral_neg];refine iCA ?_;have W:=((o.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr R).prod_left_ae;have h2:=((o.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr r).prod_left_ae;have h3:=((o.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr q).prod_left_ae;filter_upwards [W,h2,h3] with y hy1 hy2 hy3
    have m:∀ t:O,e.symm (t,y)=e.symm (0,y)+t • v:=λ t=>by
      ext i;dsimp only[e,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sEM]
      by_cases hij:i=j
      · subst hij;simp[v]
      · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp[v,Fin.succAbove_ne]
    set x₀:R3:=e.symm (0,y);have Y:∀ t:O,HD (λ s:O=>x₀+s • v) v t:=λ t=>by simpa using (hDI t).smul_const v |>.const_add x₀
    have U:∀ t:O,HD (λ s=>a (e.symm (s,y))) (a' (e.symm (t,y))) t:=λ t=>by
      have D:∀ s:O,(e.symm (s,y)) j=s:=λ s=>by rw[m s];simp[x₀,v,e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      have C:∀ s:O,‖e.symm (s,y)‖^2=s^2+‖x₀‖^2:=λ s=>by
        rw[m s,norm_add_sq_real,norm_smul,rNA,PiLp.norm_single,norm_one,mO,sq_abs,inner_smul_right,EuclideanSpace.inner_single_right,oM];have h6:x₀ j=0:=by dsimp only[x₀,e];simp[MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp[h6,add_comm]
      have Z:(λ s:O=>a (e.symm (s,y)))=λ s=>s/(s^2+(‖x₀‖^2+1)):=by ext s;dsimp only[a];rw[D s,C s];ring
      rw[Z];have hc:HD (λ s:O=>s^2+(‖x₀‖^2+1)) (2*t) t:=by simpa using ((hasDerivAt_pow 2 t).add_const (‖x₀‖^2+1))
      have hd:=(hDI t).div hc (by positivity:t^2+(‖x₀‖^2+1)≠0);exact hd.congr_deriv (by dsimp only[a',id];rw[D t,C t];ring)
    have T:∀ t:O,HD (λ s=>b (e.symm (s,y))) (b' (e.symm (t,y))) t:=λ t=>by
      have Z:(λ s:O=>b (e.symm (s,y)))=λ s=>‖(f:F3) (x₀+s • v)‖^2:=by ext s;dsimp only[b];rw[m s]
      rw[Z];have hb:HD (λ s=>(f:F3) (x₀+s • v)) (fderiv O (f:F3) (x₀+t • v) v) t:=(M (x₀+t • v)).hasFDerivAt.comp_hasDerivAt t (Y t);have C:=hb.norm_sq;dsimp only[b'];rw[m t];simpa [real_inner_comm] using C
    have h8:=MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ t _=>U t) (λ t _=>T t) hy3 hy2 hy1;linarith only [h8]
  have K:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 = ∫ x:R3,∑ j:J3,-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ):=by
    have hL:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 = ∑ j:J3,∫ x:R3,((‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2:=by
      rw[<- intFS]
      · refine iCA (oF λ x=>?_)
        dsimp only;rw[<- Finset.sum_mul,<- Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,<- fMS,<- d x];congr 1;push_cast;ring
      · intro j _
        refine (c.const_mul 2).mono' (((((cN.pow 2).add cC).sub (cC.mul ((pCA 2 (λ _:J3=>O) j).pow 2))).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne')).mul (f.continuous.norm.pow 2)).aM (oF λ x=>?_);rw[rNA,abs_mul,abs_of_nonneg (sN ‖(f:F3) x‖)];have u:(x j)^2≤‖x‖^2:=by rw[d];exact Finset.single_le_sum (λ i _=>sN (x i)) (Finset.mem_univ j)
        have he:|(‖x‖^2+1-2*(x j)^2)/(‖x‖^2+1)^2|≤2:=by rw[abs_div,aOP (by positivity:(0:O)<(‖x‖^2+1)^2),div_le_iff₀ (by positivity)];exact abs_le.mpr ⟨by nlinarith only [u,sN ‖x‖],by nlinarith only [sN ‖x‖,sN (x j)]⟩
        exact mR he (sN _)
    rw[hL];simp_rw [w];rw[Finset.sum_neg_distrib,<- intFS]
    · rw[<- integral_neg];refine iCA (oF λ x=>?_)
      dsimp only;rw[<- Finset.sum_neg_distrib];refine fSC rfl λ j _=>by ring
    · intro j _
      refine (c.add (l j)).mono' ((((pCA 2 (λ _:J3=>O) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM O R3 Cc (single j (1:O)) (SchwartzMap.fderivCLM O R3 Cc f)).continuous))).aM) (oF λ x=>?_);rw[rNA,abs_mul,abs_mul,aOP (by norm_num:(0:O)<2)];have u:|x j/(‖x‖^2+1)|≤1:=by rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one (by positivity)];have h:=pNL x j;simp only[rNA] at h;nlinarith only [sN (‖x‖-1),h,abs_nonneg (x j)]
      have N:=abs_real_inner_le_norm ((f:F3) x) (fderiv O (f:F3) x (single j (1:O)));have h2:2*|⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ| ≤ ‖(f:F3) x‖^2+‖fderiv O (f:F3) x (single j (1:O))‖^2:=by nlinarith only [N,sN (‖(f:F3) x‖-‖fderiv O (f:F3) x (single j (1:O))‖)]
      exact (mL1L (by positivity) u).trans h2
  have ha:∀ x:R3,∑ j:J3,-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ) ≤ (1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 +2*∑ j:J3,‖fderiv O (f:F3) x (single j (1:O))‖^2:=λ x=>by
    have X:∀ j:J3,-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ) ≤ (1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 +2*‖fderiv O (f:F3) x (single j (1:O))‖^2:=λ j=>by
      have W:-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ) ≤ 2*(|x j|/(‖x‖^2+1))*‖(f:F3) x‖*‖fderiv O (f:F3) x (single j (1:O))‖:=by
        calc _ ≤ |-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ)|:=le_abs_self _
          _=2*(|x j|/(‖x‖^2+1))*|⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ|:=by
              rw[abs_mul,abs_neg,abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),abs_mul,aOP (by norm_num:(0:O)<2)]
              ring
          _ ≤ 2*(|x j|/(‖x‖^2+1))*(‖(f:F3) x‖*‖fderiv O (f:F3) x (single j (1:O))‖):=mL (abs_real_inner_le_norm _ _) (by positivity)
          _=_:=by ring
      have h9:((|x j|/(‖x‖^2+1))*‖(f:F3) x‖)^2=((x j)^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2:=by rw[mP,div_pow,sq_abs]
      have Q:2*((|x j|/(‖x‖^2+1))*‖(f:F3) x‖)*‖fderiv O (f:F3) x (single j (1:O))‖ ≤ (1/2)*((|x j|/(‖x‖^2+1))*‖(f:F3) x‖)^2+2*‖fderiv O (f:F3) x (single j (1:O))‖^2:=by nlinarith only [sN ((|x j|/(‖x‖^2+1))*‖(f:F3) x‖-2*‖fderiv O (f:F3) x (single j (1:O))‖)]
      rw[h9] at Q;linarith only [W,Q]
    calc _ ≤ ∑ j:J3,((1/2)*((x j)^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 +
            2*‖fderiv O (f:F3) x (single j (1:O))‖^2):=fSL λ j _=>X j
      _=(1/2)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 +
            2*∑ j:J3,‖fderiv O (f:F3) x (single j (1:O))‖^2:=by
          rw[fSA,<- fMS,<- Finset.sum_mul,<- fMS,<- Finset.sum_div,<- d x]
  have G:Integrable (λ x:R3=>‖(f:F3) x‖^2/(‖x‖^2+1)) vl:=
    c.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).aM (oF λ x=>by
        rw[rN (by positivity)]
        exact div_le_self (sN _) (by linarith [sN ‖x‖]))
  have p:Integrable (λ x:R3=>((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2) vl:=
    (c.const_mul 3).mono' (((((cN.pow 2).add cC).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne')).mul (f.continuous.norm.pow 2))).aM (oF λ x=>by
        rw[rN (by positivity)];have W:(‖x‖^2+3)/(‖x‖^2+1)^2≤3:=by rw[div_le_iff₀ (by positivity)];nlinarith only [sN ‖x‖]
        exact mR W (sN _))
  have g:Integrable (λ x:R3=>(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2) vl:=
    c.mono' (((cC.mul ((cN.pow 2).div (((cN.pow 2).add cC).pow 2) (λ x=>(by positivity:(0:O)<(‖x‖^2+1)^2).ne'))).mul (f.continuous.norm.pow 2))).aM (oF λ x=>by
        rw[rN (by positivity)]
        have W:(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)≤1:=by
          have:‖x‖^2/(‖x‖^2+1)^2≤1:=by rw[div_le_one (by positivity)];nlinarith only [sN ‖x‖]
          linarith only [this]
        exact mL1L (sN _) W)
  have n:Integrable (λ x:R3=>∑ j:J3,‖fderiv O (f:F3) x (single j (1:O))‖^2) vl:=iFS _ λ j _=>l j
  have E:Integrable (λ x:R3 =>
      ∑ j:J3,-(x j/(‖x‖^2+1))*(2*⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ)) vl:=by
    refine iFS _ λ j _=>?_;refine (c.add (l j)).mono' ((((pCA 2 (λ _:J3=>O) j).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).neg.mul (cC.mul (f.continuous.inner (SchwartzMap.evalCLM O R3 Cc (single j (1:O)) (SchwartzMap.fderivCLM O R3 Cc f)).continuous))).aM) (oF λ x=>?_);rw[rNA,abs_mul,abs_neg,abs_mul,aOP (by norm_num:(0:O)<2)];have u:|x j/(‖x‖^2+1)|≤1:=by rw[abs_div,aOP (by positivity:(0:O)<‖x‖^2+1),div_le_one (by positivity)];have h:=pNL x j;simp only[rNA] at h;nlinarith only [sN (‖x‖-1),h,abs_nonneg (x j)]
    have N:=abs_real_inner_le_norm ((f:F3) x) (fderiv O (f:F3) x (single j (1:O)));have h2:2*|⟪(f:F3) x,fderiv O (f:F3) x (single j (1:O))⟫_ℝ| ≤ ‖(f:F3) x‖^2+‖fderiv O (f:F3) x (single j (1:O))‖^2:=by nlinarith only [N,sN (‖(f:F3) x‖-‖fderiv O (f:F3) x (single j (1:O))‖)]
    exact (mL1L (by positivity) u).trans h2
  have L:∫ x:R3,((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 ≤ (∫ x:R3,(1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2) +2*∫ x:R3,∑ j:J3,‖fderiv O (f:F3) x (single j (1:O))‖^2:=by rw[K,<- iCM,<- integral_add g (n.const_mul 2)];exact iMo E (g.add (n.const_mul 2)) ha
  have P:∫ x:R3,(1/2:O)*(‖(f:F3) x‖^2/(‖x‖^2+1)) ≤ ∫ x:R3,(((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 - (1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2):=by
    refine iMo (G.const_mul _) (p.sub g) λ x=>?_;have h7:0<(‖x‖^2+1)^2:=by positivity
    have B:((‖x‖^2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 - (1/2:O)*(‖x‖^2/(‖x‖^2+1)^2)*‖(f:F3) x‖^2 = ((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2:=by ring
    rw[B];have h0:(1/2:O)*(1/(‖x‖^2+1))≤(‖x‖^2/2+3)/(‖x‖^2+1)^2:=by rw[<- mul_div_mul_comm,oM,div_le_div_iff₀ (by positivity) h7];nlinarith only [sN ‖x‖]
    calc (1/2:O)*(‖(f:F3) x‖^2/(‖x‖^2+1))
        = ((1/2:O)*(1/(‖x‖^2+1)))*‖(f:F3) x‖^2:=by ring
      _ ≤ ((‖x‖^2/2+3)/(‖x‖^2+1)^2)*‖(f:F3) x‖^2:=mR h0 (sN _)
  rw[iCM,integral_sub p g] at P;linarith only [P,L]
lemma zV {l:O} (s:Sln l):
    ∃ MH:O,0≤MH/\∀ a∈Icc (-l) l,∫ x:R3,‖s.u a x‖^2/(‖x‖^2+1)≤MH:=by
  obtain ⟨v,hv⟩:=s.C0H1;obtain ⟨Mv,hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn (v.continuous.norm.continuousOn (s:=Icc (-l) l));set e:O:=max Mv 0;refine ⟨12*e^2,by positivity,λ a hτ=>?_⟩;obtain ⟨f,hf⟩:=s.schwartz a hτ;rw[hf];refine (va f).trans ?_
  have d:∫ x:R3,‖(v a:R3->(R3 →L[O] Cc)) x‖^2=‖v a‖^2:=by
    have n:eLpNorm (v a:R3->(R3 →L[O] Cc)) 2 vl = (∫⁻ x:R3,eR (‖(v a:R3->(R3 →L[O] Cc)) x‖^2))^(1/2:O):=by
      rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ x=>by rw[<- eRN,eRp (nN _),rpow_two]
    rw[lpN,<- toReal_pow,n,<- eRnc,<- eRM',
      show (1/2:O)*(2:ℕ)=1 by norm_num,eR1',
      <- eFi (lpM (v a)).norm.integrable_sq (oF λ _=>sN _),
      toR (iN λ _=>sN _)]
  have c:∀ j:J3,∫ x:R3,‖fderiv O (f:F3) x (single j (1:O))‖^2≤e^2:=λ j=>by
    have m:∫ x:R3,‖fderiv O (f:F3) x (single j (1:O))‖^2 ≤ ∫ x:R3,‖(v a:R3->(R3 →L[O] Cc)) x‖^2:=by
      refine integral_mono_ae ((SchwartzMap.evalCLM O R3 Cc (single j (1:O)) (SchwartzMap.fderivCLM O R3 Cc f)).memLp 2 vl |>.norm.integrable_sq) (lpM (v a)).norm.integrable_sq ?_;filter_upwards [hv a hτ] with x hx;rw[<- hf,hx]
      have k:‖((v a:R3->(R3 →L[O] Cc)) x) (single j (1:O))‖≤‖(v a:R3->(R3 →L[O] Cc)) x‖:=by
        calc _ ≤ ‖(v a:R3->(R3 →L[O] Cc)) x‖*‖single j (1:O)‖:=ContinuousLinearMap.le_opNorm _ _
          _=_:=by rw[PiLp.norm_single,norm_one,mO]
      exact pLP (nN _) k 2
    rw[d] at m
    have i:‖v a‖≤e:=by
      have h:=hMv a hτ;rw[rN (nN _)] at h;exact h.trans (lML _ _)
    exact m.trans (pLP (nN _) i 2)
  have b:∀ j:J3,Integrable (λ x:R3=>‖fderiv O (f:F3) x (single j (1:O))‖^2) vl:=λ j =>
    (SchwartzMap.evalCLM O R3 Cc (single j (1:O)) (SchwartzMap.fderivCLM O R3 Cc f)).memLp 2 vl |>.norm.integrable_sq
  rw[intFS _ λ j _=>b j]
  have g:∑ j:J3,∫ x:R3,‖fderiv O (f:F3) x (single j (1:O))‖^2≤3*e^2:=by
    calc _ ≤ ∑ _j:J3,e^2:=fSL λ j _=>c j
      _=3*e^2:=by simp
  linarith only [g]
lemma zh {R:O} (hR:1≤R) {g u:F3}
    (hg_m:ASM g vl) (hu_m:ASM u vl)
    (hu_int:Integrable (λ x:R3=>‖u x‖^2/(‖x‖^2+1)) vl):
    ∫⁻ x in {x:R3 | R≤‖x‖/\‖x‖≤2*R},eR (‖g x‖*‖u x‖) ≤ (∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:O) *eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1))) *eR R:=by
  let A:Set R3:={x:R3 | R≤‖x‖/\‖x‖≤2*R};have i:MsS A:=(mLe mC cN.ms).inter (mLe cN.ms mC)
  have k:∫⁻ x in A,eR (‖g x‖*‖u x‖) ≤ (∫⁻ x in A,eR (‖g x‖^2))^(1/2:O) *(∫⁻ x in A,eR (‖u x‖^2))^(1/2:O):=by
    have d:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have l:=lintegral_mul_le_Lp_mul_Lq (vl.restrict A) d (hg_m.norm.mA.ennreal_ofReal.mono_measure Measure.restrict_le_self) (hu_m.norm.mA.ennreal_ofReal.mono_measure Measure.restrict_le_self);refine (lM λ x=>by rw[eRm (nN _)];rfl).trans (l.trans ?_);refine mM' ?_ ?_
    · refine eRLP (lM λ x=>?_)
      rw[eRp (nN _),rpow_two]
    · refine eRLP (lM λ x=>?_)
      rw[eRp (nN _),rpow_two]
  have b:∫⁻ x in A,eR (‖u x‖^2) ≤ eR (5*R^2*∫ x:R3,‖u x‖^2/(‖x‖^2+1)):=by
    rw[eRm,eFi hu_int (oF λ _=>by positivity),<- lCM _ _ eNt];refine (sLM i λ x hx=>?_).trans (setLIntegral_le_lintegral A _);rw[<- eRm];refine eRl ?_;have j:‖x‖^2+1≤5*R^2:=by nlinarith only [hx.2,hR,nN x]
    have e:0<‖x‖^2+1:=by positivity
    rw[mul_div_assoc',le_div_iff₀ e];nlinarith only [j,sN ‖u x‖]
  have a:(∫⁻ x in A,eR (‖u x‖^2))^(1/2:O) ≤ eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1)))*eR R:=by
    refine (eRLP b (by norm_num:(0:O)≤1/2)).trans_eq ?_;have h:0≤∫ x:R3,‖u x‖^2/(‖x‖^2+1):=iN λ _=>by positivity
    rw[eRp,<- Real.sqrt_eq_rpow,<- eRm (rSqN _)];congr 1;rw[show 5*R^2*∫ x:R3,‖u x‖^2/(‖x‖^2+1) = (5*∫ x:R3,‖u x‖^2/(‖x‖^2+1))*R^2 by ring,rSqM (by positivity),rSqS (by linarith only [hR])]
  have c:(∫⁻ x in A,eR (‖g x‖^2))^(1/2:O) ≤ (∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:O):=eRLP (lintegral_mono_set λ _ hx=>hx.1)
  calc ∫⁻ x in A,eR (‖g x‖*‖u x‖)
      ≤ _:=k
    _ ≤ (∫⁻ x in {x:R3 | R≤‖x‖},eR (‖g x‖^2))^(1/2:O) *
        (eR (√(5*∫ x:R3,‖u x‖^2/(‖x‖^2+1)))*eR R):=
        mM' c a
    _=_:=by ring
def wc {l:O} (s:Sln l)
  (a:S3) (t R σ:O):Cc:=
 ∫ x:R3,(qb R x:Cc)*sR (q1 a (σ - t) x)*s.u σ x
def wg {l:O} (s:Sln l)
  (a:S3) (t R σ:O):Cc:=
 ∑ j:J3,∫ x:R3,((w4 R j x:Cc)*sR (q1 a (σ - t) x) +2*(qy R j x:Cc)*sR (q2 a j (σ - t) x))*s.u σ x
def wO {l:O} (s:Sln l)
  (a:S3) (t R σ:O):Cc:=
 ∫ x:R3,(qb R x:Cc)*sR (q1 a (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)
lemma zP {l:O} (s:Sln l)
  (a:S3) (t:O) {R:O} (hR:0<R):
  CO (wc s a t R) (Icc (-l) l):=by
 have b:Continuous (λ p:O × R3=>q1 a (p.1-t) p.2):=(qe a).comp ((cFst.sub cC).prodMk cSnd);refine qN hR (H:=λ σ x=>(qb R x:Cc)*sR (q1 a (σ - t) x)*s.u σ x) ?_ ?_
 ·exact (((cOR.comp ((qn R).continuous.comp cSnd)).mul (cCC.comp b)).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx;rw[qx hR hx.le,cO0,zero_mul,zero_mul]
lemma wX {l:O} (s:Sln l)
  (a:S3) (t:O) {R:O} (hR:0<R):
  CO (wO s a t R) (Icc (-l) l):=by
 have c:Continuous (λ p:O × R3=>q1 a (p.1-t) p.2):=(qe a).comp ((cFst.sub cC).prodMk cSnd);have b:=s.smooth.continuousOn;refine qN hR (H:=λ σ x=>(qb R x:Cc)*sR (q1 a (σ - t) x)*(‖s.u σ x‖^4*s.u σ x)) ?_ ?_
 ·exact (((cOR.comp ((qn R).continuous.comp cSnd)).mul (cCC.comp c)).continuousOn).mul (((cOR.comp_continuousOn b.norm).pow 4).mul b)
 ·intro σ _ x hx;rw[qx hR hx.le,cO0,zero_mul,zero_mul]
lemma wM {l:O} (s:Sln l)
  (a:S3) (t:O) {R:O} (hR:0<R):
  CO (wg s a t R) (Icc (-l) l):=by
 have b:Continuous (λ p:O × R3=>q1 a (p.1-t) p.2):=(qe a).comp ((cFst.sub cC).prodMk cSnd);refine continuousOn_finsetSum _ λ j _=>?_;have c:Continuous (λ p:O × R3=>q2 a j (p.1-t) p.2):=(qM a j).comp ((cFst.sub cC).prodMk cSnd);refine qN hR (H:=λ σ x=>((w4 R j x:Cc)*sR (q1 a (σ - t) x) +2*(qy R j x:Cc)*sR (q2 a j (σ - t) x))*s.u σ x) ?_ ?_
 ·exact ((((cOR.comp ((zf R j).comp cSnd)).mul (cCC.comp b)).add ((cC.mul (cOR.comp ((zg R j).comp cSnd))).mul (cCC.comp c))).continuousOn).mul s.smooth.continuousOn
 ·intro σ _ x hx
  have d:=qZ hR j (Or.inr hx);change qy R j x=0/\w4 R j x=0 at d;rw[d.1,d.2];simp
lemma zs {l:O} (s:Sln l)
  (b:S3) (t:O) {R:O} (hR:0<R) {a:O} (hτ:a∈Ioo (-l) l):
  HD (wc s b t R) (∫ x:R3,(qb R x:Cc) *(sR (qj b (a-t) x)*s.u a x +sR (q1 b (a-t) x)*deriv (s.u · x) a)) a:=by
 have m:a∈Icc (-l) l:=Ioo_subset_Icc_self hτ;set ε:O:=min (a-(-l)) (l-a)/2
 have n:0<ε:=by
  dsimp only[ε];have z:0<a-(-l):=by linarith [hτ.1]
  have H:0<l-a:=by linarith [hτ.2]
  linarith [lt_min z H]
 have e:Icc (a - ε) (a+ε) ⊆ Ioo (-l) l:=λ σ hσ=>by
  have z:ε≤(a-(-l))/2:=dLD (min_le_left _ _) (by norm_num);have H:ε≤(l-a)/2:=dLD (min_le_right _ _) (by norm_num);exact ⟨by linarith [hσ.1,hτ.1],by linarith [hσ.2,hτ.2]⟩
 have c:Metric.ball a ε ⊆ Icc (a - ε) (a+ε):=λ σ hσ=>by rw[mem_ball,Real.dist_eq,abs_lt] at hσ;exact ⟨by linarith,by linarith⟩
 have d:IsOpen (Ioo (-l) l ×ˢ (Set.univ:Set R3)):=isOpen_Ioo.prod isOpen_univ;have g:ContDiffOn O 2 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=(s.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mono (prod_mono_left Ioo_subset_Icc_self)
 have k:CO (λ p:O × R3=>fderiv O (uncurry s.u) p (1,0)) (Ioo (-l) l ×ˢ univ):=by
  have G:ContDiffOn O 1 (uncurry s.u) (Ioo (-l) l ×ˢ univ):=g.of_le (by norm_num)
  have z:CO (fderiv O (uncurry s.u)) (Ioo (-l) l ×ˢ univ):=
   (G.continuousOn_fderivWithin d.uniqueDiffOn (by simp)).congr λ p hp =>
    (fderivWithin_of_isOpen d hp).symm
  exact z.clm_apply continuousOn_const
 have i:∀ σ∈Ioo (-l) l,∀ x:R3,HD (λ r:O=>s.u r x) (fderiv O (uncurry s.u) (σ,x) (1,0)) σ:=λ σ hσ x=>by
  have D:DifferentiableAt O (uncurry s.u) (σ,x):=(g.differentiableOn (by norm_num)).differentiableAt (d.mem_nhds ⟨hσ,mU x⟩);exact D.hasFDerivAt.comp_hasDerivAt σ ((hDI σ).prodMk (hasDerivAt_const σ x))
 let K:Set (O × R3):=Icc (a - ε) (a+ε) ×ˢ cB (0:R3) (2*R);have j:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _);have v:K ⊆ Ioo (-l) l ×ˢ univ:=Set.prod_mono e (subset_univ _);obtain ⟨Bu,hBu⟩:=j.exists_bound_of_continuousOn (g.continuousOn.mono v);obtain ⟨But,hBut⟩:=j.exists_bound_of_continuousOn (k.mono v);have w:Continuous (λ p:O × R3=>q1 b (p.1-t) p.2):=(qe b).comp ((cFst.sub cC).prodMk cSnd);have o:Continuous (λ p:O × R3=>qj b (p.1-t) p.2):=(wp b).comp ((cFst.sub cC).prodMk cSnd);obtain ⟨Bφ,hBφ⟩:=j.exists_bound_of_continuousOn w.continuousOn;obtain ⟨Bφt,hBφt⟩:=j.exists_bound_of_continuousOn o.continuousOn;set M:O:=max Bφt 0*max Bu 0+max Bφ 0*max But 0;have y:Integrable ((cB (0:R3) (2*R)).indicator (λ _=>M)) vl:=(iiIff mCB).mpr (iOC (hs:=measure_closedBall_lt_top.ne))
 have q:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=a) (s:=Metric.ball a ε) (ball_mem_nhds a n) (F:=λ σ x=>(qb R x:Cc)*sR (q1 b (σ - t) x)*s.u σ x) (F':=λ σ x=>(qb R x:Cc) *(sR (qj b (σ - t) x)*s.u σ x +sR (q1 b (σ - t) x)*fderiv O (uncurry s.u) (σ,x) (1,0))) (bound:=(cB (0:R3) (2*R)).indicator (λ _=>M)) (Filter.eventually_of_mem (ball_mem_nhds a n) λ σ hσ=>by
   have hσ_icc:σ∈Icc (-l) l:=Ioo_subset_Icc_self (e (c hσ));obtain ⟨f,hf⟩:=s.schwartz σ hσ_icc;rw[hf];have z:Continuous (q1 b (σ - t)):=qk b (σ - t)
   exact (((cOR.comp (qn R).continuous).mul (cCC.comp z)).mul f.continuous).aM)
  (by
   obtain ⟨f,hf⟩:=s.schwartz a m;rw[hf];have z:Continuous (q1 b (a-t)):=qk b (a-t)
   exact (((cOR.comp (qn R).continuous).mul (cCC.comp z)).mul f.continuous).iHCS ((((w3 hR).comp_left cO0).mul_right).mul_right))
  (by
   have z:Continuous (q1 b (a-t)):=qk b (a-t);have H:Continuous (qj b (a-t)):=z7 b (a-t)
   have P:Continuous (λ x=>s.u a x):=by
    obtain ⟨f,hf⟩:=s.schwartz a m;rw[hf];exact f.continuous
   have N:Continuous (λ x=>fderiv O (uncurry s.u) (a,x) (1,0)):=
    continuous_iff_continuousAt.mpr λ x =>
     (k.continuousAt (d.mem_nhds ⟨hτ,mU x⟩)).comp (cC.prodMk cId).continuousAt
   exact ((cOR.comp (qn R).continuous).mul (((cCC.comp H).mul P).add ((cCC.comp z).mul N))).aM)
  (oF λ x σ hσ=>by
   by_cases hx:x∈cB (0:R3) (2*R)
   ·rw[iM hx]
    have B:(σ,x)∈K:=⟨c hσ,hx⟩;rw[nM,norm_real,rN (qT R x)];refine (mL1L (nN _) (qU R x)).trans ((nA _ _).trans ?_);rw[nM,nM,nCj,nCj];exact add_le_add (mul_le_mul ((hBφt (σ,x) B).trans (lML _ _)) ((hBu (σ,x) B).trans (lML _ _)) (nN _) (lMR _ _)) (mul_le_mul ((hBφ (σ,x) B).trans (lML _ _)) ((hBut (σ,x) B).trans (lML _ _)) (nN _) (lMR _ _))
   ·rw[iNM hx]
    have J:2*R≤‖x‖:=by
     have:¬ ‖x‖≤2*R:=by simpa [mem_closedBall,dZR] using hx
     linarith
    rw[qx hR J,cO0,zero_mul,nZ])
  y
  (oF λ x σ hσ=>by
   have hσ_ioo:σ∈Ioo (-l) l:=e (c hσ)
   have A:HD (λ r:O=>sR (q1 b (r-t) x)) (sR (qj b (σ - t) x)) σ:=by
    have E:HD (λ r:O=>r-t) 1 σ:=(hDI σ).sub_const t;have z:HD (λ r:O=>q1 b (r-t) x) (qj b (σ - t) x) σ:=by simpa [Function.comp_def] using (zk b (σ - t) x).scomp σ E
    simpa [Function.comp_def] using cCLE.hasFDerivAt.comp_hasDerivAt σ z
   have C:=(A.mul (i σ hσ_ioo x)).const_mul (qb R x:Cc)
   exact C.congr_of_eventuallyEq (oF λ r=>by simp[Pi.mul_apply,mAs]))
 have L:(∫ x:R3,(qb R x:Cc) *(sR (qj b (a-t) x)*s.u a x +sR (q1 b (a-t) x)*fderiv O (uncurry s.u) (a,x) (1,0))) = ∫ x:R3,(qb R x:Cc) *(sR (qj b (a-t) x)*s.u a x +sR (q1 b (a-t) x)*deriv (s.u · x) a):=iCA (oF λ x=>by dsimp only;rw[(i a hτ x).deriv]);rw[<- L];exact q.2
lemma v4 {l:O} (s:Sln l)
  (e:S3) (t:O) {R:O} (hR:0<R) {c:O} (hτ:c∈Icc (-l) l):
  (∫ x:R3,(qb R x:Cc) *(sR (qj e (c-t) x)*s.u c x +sR (q1 e (c-t) x)*deriv (s.u · x) c)) =
  cI*wg s e t R c-cI*wO s e t R c:=by
 obtain ⟨f,hf⟩:=s.schwartz c hτ;have m:ContDiff O 2 (s.u c):=by rw[hf];exact f.smooth 2
 have k:Continuous (s.u c):=m.continuous;let g:F3:=λ x=>(qb R x:Cc)*sR (q1 e (c-t) x);have o:ContDiff O 2 g:=(cORL.contDiff.comp (qn R)).mul (cCLE.contDiff.comp (zG e (c-t)));have n:HCS g:=((w3 hR).comp_left cO0).mul_right
 have T:∀ x:R3,deriv (s.u · x) c = cI*Δ (s.u c) x-cI*(‖s.u c x‖^4*s.u c x):=λ x=>by
  have P:=congrArg (λ z:Cc=>-cI*z) (s.solution c hτ x);simp only[mul_add,<- mAs,neg_mul,Complex.I_mul_I,neg_neg,oM] at P
  linear_combination P
 have L:∀ x:R3,sR (qj e (c-t) x) = -cI*∑ j:J3,sR (qs e j (c-t) x):=λ x=>by rw[wS,map_mul,Complex.conj_I,map_sum]
 have A:∀ x:R3,(qb R x:Cc) *(sR (qj e (c-t) x)*s.u c x +sR (q1 e (c-t) x)*deriv (s.u · x) c) = cI*(∑ j:J3,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 - (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x)) - cI*((qb R x:Cc)*sR (q1 e (c-t) x) *(‖s.u c x‖^4*s.u c x)):=λ x=>by
  rw[T x,L x,wE m x]
  have H:(qb R x:Cc)*(-cI*∑ j:J3,sR (qs e j (c-t) x))*s.u c x +(qb R x:Cc)*sR (q1 e (c-t) x) *(cI*∑ j:J3,deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0) = cI*∑ j:J3,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 - (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x):=by
   simp only[g,fMS,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub];rw[<- fSA,<- Finset.sum_sub_distrib];refine fSC rfl λ j _=>by ring
  linear_combination H
 have U:∀ j:J3,Continuous (λ x=>qs e j (c-t) x):=λ j=>by
  let N:S3:=𝓕 e;have V:Integrable (λ d:R3=>(4*π^2)*(‖d‖^2*‖(N:F3) d‖)) vl:=(N.integrable_pow_mul vl 2).const_mul (4*π^2);refine continuous_of_dominated (bound:=λ d=>(4*π^2)*(‖d‖^2*‖(N:F3) d‖)) ?_ ?_ V ?_
  ·intro x
   have W:Continuous (λ d:R3=>(((-(4*π^2*(d j)^2):O):Cc))):=cOR.comp ((cC.mul ((pCA 2 _ j).pow 2)).neg);exact ((cfC.comp (cId.inner cC)).smul ((W.mul (q9 (c-t))).mul N.continuous)).aM
  ·intro x
   exact oF λ d=>by
    simp only[cSmd,nM,q8,qa,oM,mO,norm_real,norm_eq_abs,abs_neg];rw[abs_of_nonneg (by positivity),mAs]
    have Y:(d j)^2≤‖d‖^2:=by
     have h1:|d j|≤‖d‖:=by simpa [norm_eq_abs] using pNL (p:=2) d j
     nlinarith [sq_abs (d j),abs_nonneg (d j),nN d]
    exact mL (mR Y (nN _)) (by positivity)
  ·exact oF λ d =>
    (cfC.comp (cC.inner cId)).smul cC
 have D:∀ (f0:F3),ContDiff O 2 f0->∀ (j:J3) (x:R3),deriv (λ a:O=>deriv (λ b:O=>f0 ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 = fderiv O (λ y=>fderiv O f0 y (single j (1:O))) x (single j (1:O)):=
  λ f0 hf0 j x=>by
   set v:R3:=single j (1:O)
   have Z:∀ y:R3,deriv (λ b:O=>f0 (y+b • v)) 0=fderiv O f0 y v:=λ y=>by
    have i:HD (λ b:O=>y+b • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add y
    have C:HasFDerivAt f0 (fderiv O f0 y) (y+(0:O) • v):=by rw[zero_smul,add_zero];exact (hf0.differentiable (by norm_num) y).hasFDerivAt
    exact (C.comp_hasDerivAt 0 i).deriv
   simp_rw [Z];have i:HD (λ a:O=>x+a • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
   have X:=qg hf0 v;have C:HasFDerivAt (λ y=>fderiv O f0 y v) (fderiv O (λ y=>fderiv O f0 y v) x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact (X.differentiable (by simp) x).hasFDerivAt
   exact (C.comp_hasDerivAt 0 i).deriv
 have B:∀ j:J3,Integrable (λ x:R3 =>
   g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0) vl:=λ j=>by
  simp_rw [D (s.u c) m j];exact (o.continuous.mul (((qg m _).continuous_fderiv (by simp)).clm_apply cC)).iHCS n.mul_right
 have q:∀ j:J3,Integrable (λ x:R3 =>
   (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x) vl:=λ j =>
  (((cOR.comp (qn R).continuous).mul (cCC.comp (U j))).mul k).iHCS ((((w3 hR).comp_left cO0).mul_right).mul_right)
 have K:Integrable (λ x:R3 =>
   (qb R x:Cc)*sR (q1 e (c-t) x)*(‖s.u c x‖^4*s.u c x)) vl:=
  (o.continuous.mul (((cOR.comp k.norm).pow 4).mul k)).iHCS n.mul_right
 have F:Integrable (λ x:R3=>∑ j:J3,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 - (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x)) vl:=iFS _ λ j _=>(B j).sub (q j);rw[iCA (oF A),integral_sub (F.const_mul cI) (K.const_mul cI),iCM,iCM];have E:∫ x:R3,∑ j:J3,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 - (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x) = ∑ j:J3,∫ x:R3,(g x*deriv (λ a:O=>deriv (λ b:O=>s.u c ((x+a • single j (1:O)) +b • single j (1:O))) 0) 0 - (qb R x:Cc)*sR (qs e j (c-t) x)*s.u c x):=intFS Finset.univ λ j _=>(B j).sub (q j);rw[E];congr 2;refine fSC rfl λ j _=>?_;rw[integral_sub (B j) (q j),v3 o n m j];set v:R3:=single j (1:O)
 have hχ_d1:∀ y:R3,HD (λ b:O=>(qb R (y+b • v):Cc)) ((qy R j y:O):Cc) 0:=λ y=>by
  have i:HD (λ b:O=>y+b • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add y
  have C:HasFDerivAt (qb R) (fderiv O (qb R) y) (y+(0:O) • v):=by rw[zero_smul,add_zero];exact ((qn R).differentiable (by norm_num) y).hasFDerivAt
  have r:=C.comp_hasDerivAt 0 i;have M:fderiv O (qb R) y v=qy R j y:=(zp R j y).symm;rw[M] at r;exact cORL.hasFDerivAt.comp_hasDerivAt 0 r
 have S:∀ y:R3,deriv (λ b:O=>g (y+b • v)) 0 = (qy R j y:Cc)*sR (q1 e (c-t) y) +(qb R y:Cc)*sR (q2 e j (c-t) y):=λ y=>by
  have w:HD (λ b:O=>sR (q1 e (c-t) (y+b • v))) (sR (q2 e j (c-t) y)) 0:=cCLE.hasFDerivAt.comp_hasDerivAt 0 (qS e j (c-t) y);have M:=((hχ_d1 y).mul w).deriv;change deriv (λ b:O=>g (y+b • v)) 0=_ at M;simpa only [zero_smul,add_zero] using M
 have Q:∀ x:R3,deriv (λ a:O=>deriv (λ b:O=>g ((x+a • v)+b • v)) 0) 0 = (w4 R j x:Cc)*sR (q1 e (c-t) x) +2*(qy R j x:Cc)*sR (q2 e j (c-t) x) +(qb R x:Cc)*sR (qs e j (c-t) x):=λ x=>by
  simp_rw [S]
  have hχ_d2:HD (λ a:O=>(qy R j (x+a • v):Cc)) (w4 R j x:Cc) 0:=by
   have i:HD (λ a:O=>x+a • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
   have C:HasFDerivAt (qy R j) (fderiv O (qy R j) x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact ((wm R j).differentiable (by simp) x).hasFDerivAt
   have r:=C.comp_hasDerivAt 0 i;have M:fderiv O (qy R j) x v=w4 R j x:=(zo R j x).symm;rw[M] at r;exact cORL.hasFDerivAt.comp_hasDerivAt 0 r
  have w:HD (λ a:O=>sR (q1 e (c-t) (x+a • v))) (sR (q2 e j (c-t) x)) 0:=cCLE.hasFDerivAt.comp_hasDerivAt 0 (qS e j (c-t) x);have J:HD (λ a:O=>sR (q2 e j (c-t) (x+a • v))) (sR (qs e j (c-t) x)) 0:=cCLE.hasFDerivAt.comp_hasDerivAt 0 (wN e j (c-t) x);have M:=((hχ_d2.mul w).add ((hχ_d1 x).mul J)).deriv
  change deriv (λ a:O =>
   (qy R j (x+a • v):Cc)*sR (q1 e (c-t) (x+a • v)) +
   (qb R (x+a • v):Cc)*sR (q2 e j (c-t) (x+a • v))) 0=_ at M
  rw[M];simp only[zero_smul,add_zero];ring
 have G:Integrable (λ x:R3 =>
   deriv (λ a:O=>deriv (λ b:O=>g ((x+a • v)+b • v)) 0) 0*s.u c x) vl:=by
  dsimp only[v];simp_rw [D g o j];exact ((((qg o _).continuous_fderiv (by simp)).clm_apply cC).mul k).iHCS ((qi (qi n _) _).mul_right)
 rw[<- integral_sub G (q j)];refine iCA (oF λ x=>?_);dsimp only;rw[Q x];ring
lemma vb {l:O} (s:Sln l)
  (b:S3) {t:O} (ht:t∈Icc (-l) l) {R:O} (hR:0<R):
  wc s b t R t-wc s b t R 0 = cI*(∫ a in (0:O)..t,wg s b t R a) - cI*(∫ a in (0:O)..t,wO s b t R a):=by
 have d:(0:O)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;have g:=zP s b t hR;have c:IntervalIntegrable (wg s b t R) vl 0 t:=((wM s b t hR).mono (uIcc_subset_Icc d ht)).intervalIntegrable;have e:IntervalIntegrable (wO s b t R) vl 0 t:=((wX s b t hR).mono (uIcc_subset_Icc d ht)).intervalIntegrable;have h:∀ a∈Ioo (-l) l,HD (wc s b t R) (cI*wg s b t R a-cI*wO s b t R a) a:=λ a hτ=>by rw[<- v4 s b t hR (Ioo_subset_Icc_self hτ)];exact zs s b t hR hτ
 have i:∫ a in (0:O)..t,(cI*wg s b t R a-cI*wO s b t R a) = wc s b t R t-wc s b t R 0:=by
  rcases le_total 0 t with hle | hle
  ·exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (g.mono (Icc_subset_Icc d.1 ht.2)) (λ a hτ=>h a ⟨by linarith [hτ.1,ht.1,ht.2],by linarith [hτ.2,ht.2]⟩) ((c.const_mul cI).sub (e.const_mul cI))
  ·rw[intervalIntegral.integral_symm]
   have j:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (g.mono (Icc_subset_Icc ht.1 d.2)) (λ a hτ=>h a ⟨by linarith [hτ.1,ht.1],by linarith [hτ.2,ht.1,ht.2]⟩) (((c.const_mul cI).sub (e.const_mul cI)).symm);rw[j];ring
 rw[<- i,intervalIntegral.integral_sub (c.const_mul cI) (e.const_mul cI),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
lemma zw {l:O} (s:Sln l)
  (a:S3) (t:O) {σ:O} (hσ:σ∈Icc (-l) l):
  Tendsto (λ n:ℕ=>wc s a t ((n:O)+1) σ) atTop (𝓝 (inner Cc (q0 (σ - t) (a.toLp 2 vl)) (zK s σ))):=by
 unfold wc;have b:inner Cc (q0 (σ - t) (a.toLp 2 vl)) (zK s σ) = ∫ x:R3,sR (q1 a (σ - t) x)*s.u σ x:=by rw[L2.inner_def];refine iCA ?_;filter_upwards [qB a (σ - t),ve s hσ] with x e h2;rw[e,h2,RCLike.inner_apply,mCm]
 rw[b];have c:Integrable (λ x:R3=>‖q1 a (σ - t) x‖*‖s.u σ x‖) vl:=((lpM (q0 (σ - t) (a.toLp 2 vl))).ae_eq (qB a (σ - t))).norm.integrable_mul (wW s hσ).norm
 refine tDOM (λ x=>‖q1 a (σ - t) x‖*‖s.u σ x‖) (λ n=>by
   obtain ⟨f,hf⟩:=s.schwartz σ hσ;rw[hf];have e:Continuous (q1 a (σ - t)):=qk a (σ - t)
   exact (((cOR.comp (qn ((n:O)+1)).continuous).mul (cCC.comp e)).mul f.continuous).aM)
  c
  (λ n=>oF λ x=>by
   rw[nM,nM,norm_real,rN (qT _ _),nCj]
   exact mR (mL1L (nN _) (qU _ _)) (nN _))
  (oF λ x=>by
   obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
   have d:‖x‖≤(n:O)+1:=by
    have:(N:O)≤(n:O):=by exact_mod_cast hn
    linarith
   dsimp only
   rw[qL (by positivity) d,Complex.ofReal_one,oM])
lemma vc {l:O} (s:Sln l)
  (b:S3) {t:O} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ a in (0:O)..t,wO s b t ((n:O)+1) a) atTop (𝓝 (inner Cc (b.toLp 2 vl) (q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))))):=by
 have d:(0:O)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;have i:IntervalIntegrable (λ a=>q0 (-a) (qG s a)) vl 0 t:=((qo (qV s)).mono_set (uIcc_subset_Icc d ht)).intervalIntegrable
 have k:inner Cc (b.toLp 2 vl) (q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))) = ∫ a in (0:O)..t,inner Cc (q0 (a-t) (b.toLp 2 vl)) (qG s a):=by
  have q:inner Cc (b.toLp 2 vl) (q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))) = innerSL Cc (q0 (-t) (b.toLp 2 vl)) (∫ a in (0:O)..t,q0 (-a) (qG s a)):=by dsimp only[innerSL_apply_apply];rw[qQ,neg_neg]
  rw[q,<- (innerSL Cc (q0 (-t) (b.toLp 2 vl))).intervalIntegral_comp_comm i];refine intervalIntegral.integral_congr λ a _=>?_;dsimp only[innerSL_apply_apply];rw[<- qQ a,wl,show a+-t=a-t by ring]
 rw[k];have j:IgO (λ a=>‖b.toLp 2 vl‖*‖qG s a‖) (Icc (-l) l) vl:=(qV s).norm.const_mul ‖b.toLp 2 vl‖
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ a=>‖b.toLp 2 vl‖*‖qG s a‖) (oF λ n =>
   ((wX s b t (by positivity:(0:O)<(n:O)+1)).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc d ht))).aM measurableSet_uIoc)
  (oF λ n=>oF λ a hτ=>by
   have c:a∈Icc (-l) l:=uIcc_subset_Icc d ht (uIoc_subset_uIcc hτ);have e:MemLp (q1 b (a-t)) 2 vl:=(lpM _).ae_eq (qB b (a-t));have g:MemLp (λ x=>‖s.u a x‖^4*s.u a x) 2 vl:=qE s c
   have q:‖wO s b t ((n:O)+1) a‖ ≤ ∫ x:R3,‖q1 b (a-t) x‖*‖‖s.u a x‖^4*s.u a x‖:=by
    refine (nIL _).trans (iMN (oF λ _=>nN _) (e.norm.integrable_mul g.norm) (oF λ x=>by
      dsimp only;rw[nM,nM,norm_real,rN (qT _ _),nCj]
      exact mR (mL1L (nN _) (qU _ _)) (nN _)))
   have w:∫ x:R3,‖q1 b (a-t) x‖*‖‖s.u a x‖^4*s.u a x‖ ≤ ‖b.toLp 2 vl‖*‖qG s a‖:=by
    have p:Real.HolderConjugate 2 2:=by constructor <;> norm_num
    have h:=MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg p (oF λ _=>nN _) (oF λ _=>nN _) (by rw[ENNReal.ofReal_ofNat];exact e.norm) (by rw[ENNReal.ofReal_ofNat];exact g.norm);simp only[rpow_two] at h;refine h.trans_eq ?_;rw[(qF b (a-t)).2];have m:∫ x:R3,‖(‖s.u a x‖^4:Cc)*s.u a x‖^2=‖qG s a‖^2:=by rw[v1 s c];refine iCA (oF λ x=>?_);dsimp only;rw[nM,norm_pow,norm_real,rN (nN _)];ring
    rw[m,<- rpow_natCast ‖b.toLp 2 vl‖ 2,<- rpow_natCast ‖qG s a‖ 2,<- rpow_mul (nN _),<- rpow_mul (nN _)];norm_num
   exact q.trans w)
  (j.mono_set (uIcc_subset_Icc d ht)).intervalIntegrable
  (oF λ a hτ=>by
   unfold wO;have c:a∈Icc (-l) l:=uIcc_subset_Icc d ht (uIoc_subset_uIcc hτ);have o:inner Cc (q0 (a-t) (b.toLp 2 vl)) (qG s a) = ∫ x:R3,sR (q1 b (a-t) x)*(‖s.u a x‖^4*s.u a x):=by rw[L2.inner_def];refine iCA ?_;filter_upwards [qB b (a-t),zR s c] with x q h2;rw[q,h2,RCLike.inner_apply,mCm]
   rw[o];have r:Integrable (λ x:R3=>‖q1 b (a-t) x‖*‖‖s.u a x‖^4*s.u a x‖) vl:=((lpM (q0 (a-t) (b.toLp 2 vl))).ae_eq (qB b (a-t))).norm.integrable_mul (qE s c).norm
   refine tDOM _ (λ n=>by
     obtain ⟨f,hf⟩:=s.schwartz a c;rw[hf];have q:Continuous (q1 b (a-t)):=qk b (a-t)
     exact (((cOR.comp (qn ((n:O)+1)).continuous).mul (cCC.comp q)).mul (((cOR.comp f.continuous.norm).pow 4).mul f.continuous)).aM)
    r
    (λ n=>oF λ x=>by
     rw[nM,nM,norm_real,rN (qT _ _),nCj]
     exact mR (mL1L (nN _) (qU _ _)) (nN _))
    (oF λ x=>by
     obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
     have v:‖x‖≤(n:O)+1:=by
      have:(N:O)≤(n:O):=by exact_mod_cast hn
      linarith
     dsimp only
     rw[qL (by positivity) v,Complex.ofReal_one,oM]))
lemma zl {l:O} (s:Sln l)
  (c:S3) (t:O) {M MH:O} (hM_pos:0<M) (hMH_nn:0≤MH)
  (hMH:∀ b∈Icc (-l) l,∫ x:R3,‖s.u b x‖^2/(‖x‖^2+1)≤MH)
  (hχ_bd:∀ (R:O),0<R->∀ (j:J3) (x:R3),(‖x‖<R ∨ 2*R<‖x‖->qy R j x=0/\w4 R j x=0) /\
   |qy R j x|≤M/R/\|w4 R j x|≤M/R^2)
  (hD1_int:∀ (j:J3) (σ:O),Integrable (λ x:R3=>‖q2 c j σ x‖^2) vl)
  {R:O} (hR:1≤R) {b:O} (hτ:b∈Icc (-l) l):
  ‖wg s c t R b‖ ≤ ∑ j:J3,(M/R*‖c.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | R≤‖x‖},‖q2 c j (b-t) x‖^2)^(1/2:O) *√(5*MH)):=by
 have d:0<R:=by linarith only [hR]
 refine (norm_sum_le _ _).trans (fSL λ j _=>?_);obtain ⟨f,hf⟩:=s.schwartz b hτ;have m:ASM (s.u b) vl:=by rw[hf];exact f.continuous.aM
 have e:Integrable (λ x:R3=>‖s.u b x‖^2/(‖x‖^2+1)) vl:=by rw[hf];refine (f.memLp 2 vl).norm.integrable_sq.mono' ((f.continuous.norm.pow 2).div ((cN.pow 2).add cC) (λ x=>(by positivity:(0:O)<‖x‖^2+1).ne')).aM (oF λ x=>by rw[rN (by positivity)];exact div_le_self (sN _) (by linarith [sN ‖x‖]))
 have k:ASM (q1 c (b-t)) vl:=(qk c (b-t)).aM;have y:ASM (q2 c j (b-t)) vl:=(qC c j (b-t)).aM;let A:Set R3:={x:R3 | R≤‖x‖/\‖x‖≤2*R};have F:MsS A:=(mLe mC cN.ms).inter (mLe cN.ms mC)
 have Q:eR ‖∫ x:R3,((w4 R j x:Cc)*sR (q1 c (b-t) x) +2*(qy R j x:Cc)*sR (q2 c j (b-t) x))*s.u b x‖ ≤ eR (M/R^2)*(∫⁻ x in A,eR (‖q1 c (b-t) x‖*‖s.u b x‖)) +eR (2*M/R)*(∫⁻ x in A,eR (‖q2 c j (b-t) x‖*‖s.u b x‖)):=by
  have i:Integrable (λ x:R3 =>
    ((w4 R j x:Cc)*sR (q1 c (b-t) x) +2*(qy R j x:Cc)*sR (q2 c j (b-t) x))*s.u b x) vl:=by
   have P:Continuous (λ x:R3 =>
     ((w4 R j x:Cc)*sR (q1 c (b-t) x) +2*(qy R j x:Cc)*sR (q2 c j (b-t) x))*s.u b x):=by
    have w:Continuous (q1 c (b-t)):=qk c (b-t);have z:Continuous (q2 c j (b-t)):=qC c j (b-t);have D:Continuous (s.u b):=by rw[hf];exact f.continuous
    exact (((cOR.comp (zf R j)).mul (cCC.comp w)).add ((cC.mul (cOR.comp (zg R j))).mul (cCC.comp z))).mul D
   refine P.iHCS (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*R)) λ x hx=>?_)
   by_contra hnot
   have L:2*R<‖x‖:=by simpa [mem_closedBall,dZR,not_le] using hnot
   have G:=(hχ_bd R d j x).1 (Or.inr L);exact hx (by dsimp only;rw[G.1,G.2];simp)
  refine (eRl (nIL _)).trans ?_;have K:AEMeasurable (λ a:R3=>eR (M/R^2) *eR (‖q1 c (b-t) a‖*‖s.u b a‖)) (vl.restrict A):=aemeasurable_const.mul ((k.norm.mul m.norm).mA.ennreal_ofReal.mono_measure Measure.restrict_le_self);rw[eFi i.norm (oF λ _=>nN _),<- lCM _ _ eNt,<- lCM _ _ eNt,<- lintegral_add_left' K,<- lInd F];refine lM λ x=>?_
  by_cases hx:x∈A
  ·rw[iM hx]
   have E:=hχ_bd R d j x
   have H:‖((w4 R j x:Cc)*sR (q1 c (b-t) x) +2*(qy R j x:Cc)*sR (q2 c j (b-t) x))*s.u b x‖ ≤ (M/R^2)*(‖q1 c (b-t) x‖*‖s.u b x‖) +(2*M/R)*(‖q2 c j (b-t) x‖*‖s.u b x‖):=by
    rw[nM];refine (mR (nA _ _) (nN _)).trans ?_;rw[add_mul,nM,nM,nM,norm_real,norm_real,nCj,nCj,norm_eq_abs,norm_eq_abs,Complex.norm_ofNat];refine add_le_add ?_ ?_
    ·rw[mAs];exact mR E.2.2 (by positivity)
    ·have N:2*|qy R j x|≤2*M/R:=by
      have:=mL E.2.1 (by norm_num:(0:O)≤2)
      linarith [show 2*(M/R)=2*M/R by ring]
     rw[mAs (2*|qy R j x|)];exact mR N (by positivity)
   refine (eRl H).trans_eq ?_;rw[eRa,eRm (p:=M/R^2) (by positivity),eRm (p:=2*M/R) (by positivity)]
  ·rw[iNM hx]
   have J:‖x‖<R ∨ 2*R<‖x‖:=by simp only[A,Set.mem_ofPred_eq,not_and_or,not_le] at hx;exact hx
   have G:=(hχ_bd R d j x).1 J;rw[G.1,G.2];simp
 have B:=zh hR k m e;have C:=zh hR y m e;have g:eR (√(5*∫ x:R3,‖s.u b x‖^2/(‖x‖^2+1))) ≤ eR (√(5*MH)):=eRl (rSqL (mL (hMH b hτ) (by norm_num)))
 have n:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q1 c (b-t) x‖^2))^(1/2:O) ≤ eR ‖c.toLp 2 vl‖:=by
  have N:∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q1 c (b-t) x‖^2) ≤ eR (‖c.toLp 2 vl‖^2):=by rw[<- (qF c (b-t)).2,eFi (qF c (b-t)).1 (oF λ _=>sN _)];exact setLIntegral_le_lintegral _ _
  refine (eRLP N (by norm_num:(0:O)≤1/2)).trans_eq ?_;rw[eRp (sN _),<- rpow_natCast ‖c.toLp 2 vl‖ 2,<- rpow_mul (nN _)];norm_num
 have r:(∫⁻ x in {x:R3 | R≤‖x‖},eR (‖q2 c j (b-t) x‖^2))^(1/2:O) = eR ((∫ x in {x:R3 | R≤‖x‖},‖q2 c j (b-t) x‖^2)^(1/2:O)):=by rw[<- eFi (hD1_int j (b-t)).integrableOn (oF λ _=>sN _),eRp (iN λ _=>sN _)]
 have q:eR (M/R^2)*(∫⁻ x in A,eR (‖q1 c (b-t) x‖*‖s.u b x‖)) ≤ eR (M/R*‖c.toLp 2 vl‖*√(5*MH)):=by refine (mM' lR B).trans ?_;refine (mM' lR (mM' (mM' n g) lR)).trans_eq ?_;rw[<- eRm,<- eRm,<- eRm];congr 1;field_simp [d.ne']
 have o:eR (2*M/R)*(∫⁻ x in A,eR (‖q2 c j (b-t) x‖*‖s.u b x‖)) ≤ eR (2*M*(∫ x in {x:R3 | R≤‖x‖},‖q2 c j (b-t) x‖^2)^(1/2:O) *√(5*MH)):=by refine (mM' lR C).trans ?_;rw[r];refine (mM' lR (mM' (mM' lR g) lR)).trans_eq ?_;rw[<- eRm,<- eRm,<- eRm];congr 1;field_simp [d.ne']
 have v:=Q.trans (add_le_add q o);rw[<- eRa] at v;exact (ofReal_le_ofReal_iff (by positivity)).mp v
lemma v0 {l:O} (s:Sln l)
  (b:S3) {t:O} (ht:t∈Icc (-l) l):
  Tendsto (λ n:ℕ=>∫ a in (0:O)..t,wg s b t ((n:O)+1) a) atTop (𝓝 0):=by
 have e:(0:O)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩;obtain ⟨M,hM_pos,hχ_bd⟩:=zJ;obtain ⟨MH,hMH_nn,hMH⟩:=zV s
 choose MD1 hMD1_nn hMD1 using λ j:J3=>ww b j
 set c:O:=Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ λ j:J3=>√(MD1 j);set o:O:=3*(M*‖b.toLp 2 vl‖+2*M*c)*√(5*MH)
 have u:∀ (n:ℕ) (a:O),a∈Icc (-l) l -> ‖wg s b t ((n:O)+1) a‖ ≤ ∑ j:J3,(M/((n:O)+1)*‖b.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O) *√(5*MH)):=λ n a hτ =>
  zl s b t hM_pos hMH_nn hMH hχ_bd (λ j σ=>(hMD1 j σ).1) (by linarith [Nat.cast_nonneg (α:=O) n]) hτ
 have B:(0:Cc)=∫ _τ in (0:O)..t,(0:Cc):=by simp
 rw[B]
 refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>o) (oF λ n =>
   ((wM s b t (by positivity:(0:O)<(n:O)+1)).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc e ht))).aM measurableSet_uIoc)
  (oF λ n=>oF λ a hτ=>by
   have d:a∈Icc (-l) l:=uIcc_subset_Icc e ht (uIoc_subset_uIcc hτ);refine (u n a d).trans ?_;have p:(1:O)≤(n:O)+1:=by linarith [Nat.cast_nonneg (α:=O) n]
   have m:∑ j:J3,(M/((n:O)+1)*‖b.toLp 2 vl‖*√(5*MH) +2*M*(∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O) *√(5*MH)) ≤ ∑ _j:J3,((M*‖b.toLp 2 vl‖+2*M*c)*√(5*MH)):=by
    refine fSL λ j _=>?_;have A:M/((n:O)+1)≤M:=div_le_self (by positivity) p
    have z:(∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O)≤c:=by
     have y:∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2≤MD1 j:=by rw[<- (hMD1 j (a-t)).2];exact setIntegral_le_integral (hMD1 j (a-t)).1 (oF λ _=>sN _)
     have v:=rLP (iN λ _=>sN _) y (by norm_num:(0:O)≤1/2);rw[<- Real.sqrt_eq_rpow (MD1 j)] at v;exact v.trans (Finset.le_sup' (λ k:J3=>√(MD1 k)) (Finset.mem_univ j))
    have hA:M/((n:O)+1)*‖b.toLp 2 vl‖≤M*‖b.toLp 2 vl‖:=mR A (nN _);have hB:2*M*(∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O) ≤ 2*M*c:=mL z (by positivity);have hC:0≤√(5*MH):=rSqN _;nlinarith
   exact m.trans_eq (by simp[o];ring))
  intervalIntegrable_const
  (oF λ a hτ=>by
   have d:a∈Icc (-l) l:=uIcc_subset_Icc e ht (uIoc_subset_uIcc hτ);rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>nN _) (λ n=>u n a d) ?_;have q:(0:O)=∑ _j:J3,(0:O):=by simp
   rw[q];refine tendsto_finsetSum _ λ j _=>?_
   have A:Tendsto (λ n:ℕ=>M/((n:O)+1)*‖b.toLp 2 vl‖*√(5*MH)) atTop (𝓝 0):=by
    have g:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M*‖b.toLp 2 vl‖*√(5*MH));rw[mZ] at g;exact g.congr λ n=>by ring
   have r:Tendsto (λ n:ℕ=>∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2) atTop (𝓝 0):=by
    have h0':(0:O)=∫ _x:R3,(0:O):=by simp
    rw[h0'];have i:(λ n:ℕ=>∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2) = λ n:ℕ=>∫ x:R3,({x:R3 | (n:O)+1≤‖x‖}).indicator (λ x=>‖q2 b j (a-t) x‖^2) x:=by ext n;rw[iInd (mLe mC cN.ms)]
    rw[i]
    refine tDOM (λ x=>‖q2 b j (a-t) x‖^2) (λ n=>(hMD1 j (a-t)).1.aM.indicator (mLe mC cN.ms)) (hMD1 j (a-t)).1 (λ n=>oF λ x=>by
      rw[rN (Set.indicator_nonneg (λ _ _=>sN _) _)]
      exact Set.indicator_le_self' (λ _ _=>sN _) x)
     (oF λ x=>by
      obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖;refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,λ n hn=>?_⟩)
      have w:‖x‖<(n:O)+1:=by
       have:(N:O)≤(n:O):=by exact_mod_cast hn
       linarith
      dsimp only
      exact (iNM (by simp[not_le.mpr w]) _).symm)
   have z:Tendsto (λ n:ℕ=>2*M *(∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O) *√(5*MH)) atTop (𝓝 0):=by
    have v:Tendsto (λ n:ℕ =>
      (∫ x in {x:R3 | (n:O)+1≤‖x‖},‖q2 b j (a-t) x‖^2)^(1/2:O))
      atTop (𝓝 0):=by
     have:=(Real.continuous_sqrt.tendsto 0).comp r
     rw[rSZ] at this;exact this.congr λ n=>by dsimp only[Function.comp_apply];rw[Real.sqrt_eq_rpow]
    have g:=v.const_mul (2*M*√(5*MH));rw[mZ] at g;exact g.congr λ n=>by ring
   simpa using A.add z)
lemma vC {l:O} (s:Sln l)
  (b:S3) {t:O} (ht:t∈Icc (-l) l):
  inner Cc (b.toLp 2 vl) (zK s t) = inner Cc (b.toLp 2 vl) (q0 t (zK s 0)-cI • q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))):=by
 have e:(0:O)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have d:Tendsto (λ n:ℕ =>
   wc s b t ((n:O)+1) t-wc s b t ((n:O)+1) 0)
   atTop (𝓝 (inner Cc (b.toLp 2 vl) (zK s t)-inner Cc (b.toLp 2 vl) (q0 t (zK s 0)))):=by
  have g:=zw s b t ht;have i:=zw s b t e;rw[sub_self,vx] at g;rw[zero_sub,qQ,neg_neg] at i;exact g.sub i
 have c:Tendsto (λ n:ℕ =>
   wc s b t ((n:O)+1) t-wc s b t ((n:O)+1) 0)
   atTop (𝓝 (-cI*inner Cc (b.toLp 2 vl) (q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))))):=by
  have g:=((v0 s b ht).const_mul cI).sub ((vc s b ht).const_mul cI);simp only[mZ,zero_sub,<- neg_mul] at g;exact g.congr λ n=>(vb s b ht (by positivity)).symm
 have h:=tendsto_nhds_unique d c;rw[inner_sub_right,inner_smul_right]
 linear_combination h
lemma vq {l:O} (s:Sln l)
  {t:O} (ht:t∈Icc (-l) l):
  zK s t=q0 t (zK s 0) - cI • q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a)):=by
 set d:L2:=q0 t (zK s 0) - cI • q0 t (∫ a in (0:O)..t,q0 (-a) (qG s a))
 suffices h0:zK s t-d=0 from sub_eq_zero.mp h0
 rw[<- inner_self_eq_zero (𝕜:=Cc)];have e:DenseRange (SchwartzMap.toLpCLM O Cc 2 (vl:Measure R3)):=SchwartzMap.denseRange_toLpCLM (by norm_num);have c:∀ b:S3,inner Cc (b.toLp 2 vl) (zK s t-d)=0:=λ b=>by rw[inner_sub_right,vC s b ht,sub_self]
 have g:Continuous (λ v:L2=>inner Cc v (zK s t-d)):=cId.inner cC;exact congrFun (e.equalizer g cC (funext c)) (zK s t-d)
lemma zZ {l:O} (s:Sln l)
  {t₀ t:O} (ht₀:t₀∈Icc (-l) l) (ht:t∈Icc (-l) l):
  zK s t=q0 (t-t₀) (zK s t₀) - cI • q0 t (∫ c in t₀..t,q0 (-c) (qG s c)):=by
 have j:=vq s ht;have i:=congr_arg (q0 (t-t₀)) (vq s ht₀);simp only[map_sub,map_smul,wl,sub_add_cancel] at i;have d:IgO (λ c=>q0 (-c) (qG s c)) (Icc (-l) l) vl:=qo (qV s);have h:(0:O)∈Icc (-l) l:=⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
 have hii':∀ a b:O,a∈Icc (-l) l->b∈Icc (-l) l -> IntervalIntegrable (λ c=>q0 (-c) (qG s c)) vl a b:=λ a b ha hb=>by
  rcases le_total a b with hab | hba
  ·exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (d.mono_set (Icc_subset_Icc ha.1 hb.2))
  ·exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (d.mono_set (Icc_subset_Icc hb.1 ha.2))).symm
 have g:=intervalIntegral.integral_add_adjacent_intervals (hii' 0 t₀ h ht₀) (hii' t₀ t ht₀ ht);have e:(∫ c in (0:O)..t,q0 (-c) (qG s c)) - (∫ c in (0:O)..t₀,q0 (-c) (qG s c)) = ∫ c in t₀..t,q0 (-c) (qG s c):=(eq_sub_of_add_eq' g).symm
 calc zK s t
   = q0 (t-t₀) (zK s t₀)+(zK s t-q0 (t-t₀) (zK s t₀)):=by abel
  _=q0 (t-t₀) (zK s t₀) -
     cI • q0 t ((∫ c in (0:O)..t,q0 (-c) (qG s c)) -
      (∫ c in (0:O)..t₀,q0 (-c) (qG s c))):=by
    rw[j,i,map_sub,smul_sub];abel
  _=q0 (t-t₀) (zK s t₀) -
     cI • q0 t (∫ c in t₀..t,q0 (-c) (qG s c)):=by rw[e]
lemma v5 {l:O} (s:Sln l)
  {a t:O} (ha:a∈Icc (-l) l) (ht:t∈Icc (-l) l) (hat:a≤t):
  zK s t=q0 (t-a) (zK s a) - cI • q0 t (∫ b in Ioc a t,q0 (-b) (qG s b)):=by
 rw[zZ s ha ht,iIOL hat]
lemma qH (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C) (f:L2):
    MemLp (λ a=>m a*(f:F3) a) 2 vl:=by
  have b:0 ≤ max C 0:=lMR _ _;refine ((lpM f).norm.const_mul (max C 0)).mono' (hm_meas.mul (lpM f).aM) (oF λ a=>?_);rw[nM];exact mR ((hm_bd a).trans (lML _ _)) (nN _)
def vp (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C):L2 →L[Cc] L2:=
  LinearMap.mkContinuous
    { toFun:=λ f=>(qH m hm_meas hm_bd f).toLp (λ a=>m a*(f:F3) a)
      map_add':=λ f g=>by
        apply Lp.ext
        filter_upwards [(qH m hm_meas hm_bd (f+g)).coeFn_toLp,(qH m hm_meas hm_bd f).coeFn_toLp,(qH m hm_meas hm_bd g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add ((qH m hm_meas hm_bd f).toLp _) ((qH m hm_meas hm_bd g).toLp _)]
          with a h1 h2 h3 h4 h5
        rw[h1,h5,Pi.add_apply,h2,h3,h4,Pi.add_apply];ring
      map_smul':=λ c f=>by
        apply Lp.ext;filter_upwards [(qH m hm_meas hm_bd (c • f)).coeFn_toLp,(qH m hm_meas hm_bd f).coeFn_toLp,Lp.coeFn_smul c f,Lp.coeFn_smul c ((qH m hm_meas hm_bd f).toLp _)] with a h1 h2 h3 h4;simp only[RingHom.id_apply] at h4 ⊢
        rw[h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,sEM,sEM];ring }
    (max C 0)
    (λ f=>by
      have b:0 ≤ max C 0:=lMR _ _;dsimp only[LinearMap.coe_mk,AddHom.coe_mk];rw[lpN,lpN]
      have e:eLpNorm ((qH m hm_meas hm_bd f).toLp (λ a=>m a*(f:F3) a):F3) 2 vl ≤ eR (max C 0)*eLpNorm (f:F3) 2 vl:=by
        rw[eCA (qH m hm_meas hm_bd f).coeFn_toLp]
        calc eLpNorm (λ a=>m a*(f:F3) a) 2 vl
            ≤ eLpNorm (λ a=>(max C 0:O) • (f:F3) a) 2 vl:=
              eLpNorm_mono_ae (oF λ a=>by
                rw[nM,norm_smul,rN b]
                exact mR ((hm_bd a).trans (lML _ _)) (nN _))
          _=eR (max C 0)*eLpNorm (f:F3) 2 vl:=by
              have d:=eLpNorm_const_smul (max C 0) (f:F3) 2 vl
              rw[Real.enorm_eq_ofReal b] at d;exact d
      calc (eLpNorm _ 2 vl).toReal
          ≤ (eR (max C 0)*eLpNorm (f:F3) 2 vl).toReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top eNt (Lp.eLpNorm_ne_top f)) e
        _=max C 0*(eLpNorm (f:F3) 2 vl).toReal:=by
            rw[ENNReal.toReal_mul,toR b])
lemma qW (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C) (f:L2):
    ((vp m hm_meas hm_bd f:L2):F3) =ᵐ[vl] λ a=>m a*(f:F3) a:=
  (qH m hm_meas hm_bd f).coeFn_toLp
def wa (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C):L2 →L[Cc] L2:=
  ((FT).symm.toLinearIsometry.toContinuousLinearMap.comp (vp m hm_meas hm_bd)).comp (FT).toLinearIsometry.toContinuousLinearMap
lemma qw (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C) (f:L2):
    wa m hm_meas hm_bd f = (FT).symm (vp m hm_meas hm_bd (FT f)):=rfl
lemma wo (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C) (t:O) (f:L2):
    wa m hm_meas hm_bd (q0 t f)=q0 t (wa m hm_meas hm_bd f):=by
  rw[qw,qw];change (FT).symm (vp m hm_meas hm_bd ((FT) ((FT).symm (qc t (FT f))))) = (FT).symm (qc t ((FT) ((FT).symm (vp m hm_meas hm_bd (FT f)))));simp only[LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [qW m hm_meas hm_bd _,qW m hm_meas hm_bd _,qh t _,qh t _] with a h1 h2 h3 h4;rw[h1,h4,h3,h2];ring
lemma zz (m:F3) {C:O} (hm_meas:ASM m vl)
    (hm_bd:∀ a:R3,‖m a‖≤C) (f:S3):
    ((wa m hm_meas hm_bd (f.toLp 2 vl):L2):F3) =ᵐ[vl] fourierInv (λ a=>m a*fourier (f:F3) a):=by
  set d:S3:=fourier f;have i:0 ≤ max C 0:=lMR _ _;have b:MemLp (λ a=>m a*(d:F3) a) 2 vl:=by refine ((d.memLp 2 vl).norm.const_mul (max C 0)).mono' (hm_meas.mul d.continuous.aM) (oF λ a=>?_);rw[nM];exact mR ((hm_bd a).trans (lML _ _)) (nN _)
  have c:Integrable (λ a=>m a*(d:F3) a) vl:=by refine (d.integrable.norm.const_mul (max C 0)).mono' (hm_meas.mul d.continuous.aM) (oF λ a=>?_);rw[nM];exact mR ((hm_bd a).trans (lML _ _)) (nN _)
  have e:wa m hm_meas hm_bd (f.toLp 2 vl) = (FT).symm (b.toLp (λ a=>m a*(d:F3) a)):=by
    rw[qw];congr 1;apply Lp.ext
    have g:((FT (f.toLp 2 vl):L2):F3) =ᵐ[vl] (d:F3):=by
      have h:=qv f.integrable (f.memLp 2 vl);exact h
    filter_upwards [qW m hm_meas hm_bd _,b.coeFn_toLp,g] with a h h2 h3;rw[h,h2,h3]
  rw[e];exact ql c b
end WeakDuhamel
end
end OMA.EndpointStrichartz

namespace OMA.EndpointStrichartz
noncomputable section
open MeasureTheory Set Filter Real Complex Function Metric OMA.CA
open scoped ENNReal Topology
section Sobolev3D
open EuclideanGeometry
def wr:R3 ≃ᵐ O × O × O:=(((MeasurableEquiv.toLp 2 (J3->O)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:J3=>O) 0)).trans ((MeasurableEquiv.refl O).prodCongr (MeasurableEquiv.finTwoArrow (α:=O))))
lemma z4:
  MeasurePreserving wr (vl:Measure R3) ((vl:Measure O).prod ((vl:Measure O).prod (vl:Measure O))):=by
 unfold wr;refine MeasurePreserving.trans ?_ ((MeasurePreserving.id vl).prod (volume_preserving_finTwoArrow O));exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (J3)).trans (volume_preserving_piFinSuccAbove (λ _:J3=>O) 0)
lemma zI (a b c:O):
  wr.symm (a,b,c)=WithLp.toLp 2 ![a,b,c]:=by
 ext i
 fin_cases i <;> rfl
lemma qX {f:R3->ER} (hf:Msb f):
  ∫⁻ x:R3,f x=∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,f (WithLp.toLp 2 ![a,b,c]):=by
 have g:=z4.symm.lintegral_comp_emb wr.symm.measurableEmbedding f;rw[<- g];have e:Msb (λ p:O × O × O=>f (wr.symm p)):=hf.comp wr.symm.ms;rw[lintegral_prod _ e.mA];refine lC λ a=>?_;have d:Msb (λ q:O × O=>f (wr.symm (a,q))):=e.comp (mC.prodMk mId);rw[lintegral_prod _ d.mA];refine lC λ b=>lC λ c=>?_;rw[zI]
lemma v9 {g₀ g₁ g₂:O × O->ER}
  (hg₀:Msb g₀) (hg₁:Msb g₁) (hg₂:Msb g₂):
  (∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)) ≤ (∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *(∫⁻ a:O,∫⁻ c:O,g₁ (a,c))^(1/2:O) *(∫⁻ a:O,∫⁻ b:O,g₂ (a,b))^(1/2:O):=by
 have e:(2:O).HolderConjugate 2:=by refine Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
 have k:∀ x:ER,(x^(1/2:O))^(2:O)=x:=λ x=>by rw[<- eRM'];norm_num
 have i:∀ a b:O,(∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)) ≤ (∫⁻ c:O,g₁ (a,c))^(1/2:O) *((∫⁻ c:O,g₀ (b,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)):=λ a b=>by
  have hm₀:Msb (λ c:O=>(g₀ (b,c))^(1/2:O)):=(hg₀.comp (mC.prodMk mId)).pow_const (1/2:O);have hm₁:Msb (λ c:O=>(g₁ (a,c))^(1/2:O)):=(hg₁.comp (mC.prodMk mId)).pow_const (1/2:O);have l:(∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)) = (∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O))*(g₂ (a,b))^(1/2:O):=lintegral_mul_const _ (hm₀.mul hm₁);rw[l];have h:=eHld vl e hm₀.mA hm₁.mA;simp_rw [k] at h
  calc
   (∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O))*(g₂ (a,b))^(1/2:O)
    ≤ ((∫⁻ c:O,g₀ (b,c))^(1/2:O)*(∫⁻ c:O,g₁ (a,c))^(1/2:O))*(g₂ (a,b))^(1/2:O):=mM' h lR
   _=(∫⁻ c:O,g₁ (a,c))^(1/2:O) *
      ((∫⁻ c:O,g₀ (b,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)):=by ring
 have j:∀ a:O,(∫⁻ b:O,∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)) ≤ (∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *((∫⁻ c:O,g₁ (a,c))^(1/2:O)*(∫⁻ b:O,g₂ (a,b))^(1/2:O)):=λ a=>by
  have hm₀:Msb (λ b:O=>(∫⁻ c:O,g₀ (b,c))^(1/2:O)):=(hg₀.lintegral_prod_right').pow_const (1/2:O);have hm₂:Msb (λ b:O=>(g₂ (a,b))^(1/2:O)):=(hg₂.comp (mC.prodMk mId)).pow_const (1/2:O);have m:=lM (μ:=vl) (i a);have d:Msb (λ b:O=>(∫⁻ c:O,g₀ (b,c))^(1/2:O)*(g₂ (a,b))^(1/2:O)):=hm₀.mul hm₂;rw[lintegral_const_mul _ d] at m;have h:=eHld vl e hm₀.mA hm₂.mA;simp_rw [k] at h
  calc
   (∫⁻ b:O,∫⁻ c:O,(g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O))
    ≤ (∫⁻ c:O,g₁ (a,c))^(1/2:O) *
      ∫⁻ b:O,(∫⁻ c:O,g₀ (b,c))^(1/2:O)*(g₂ (a,b))^(1/2:O):=m
   _ ≤ (∫⁻ c:O,g₁ (a,c))^(1/2:O) *
      ((∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O)*(∫⁻ b:O,g₂ (a,b))^(1/2:O)):=
     mM' lR h
   _=(∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *
      ((∫⁻ c:O,g₁ (a,c))^(1/2:O)*(∫⁻ b:O,g₂ (a,b))^(1/2:O)):=by ring
 have hm₁:Msb (λ a:O=>(∫⁻ c:O,g₁ (a,c))^(1/2:O)):=(hg₁.lintegral_prod_right').pow_const (1/2:O);have hm₂:Msb (λ a:O=>(∫⁻ b:O,g₂ (a,b))^(1/2:O)):=(hg₂.lintegral_prod_right').pow_const (1/2:O);have m:=lM (μ:=vl) j;have d:Msb (λ a:O=>(∫⁻ c:O,g₁ (a,c))^(1/2:O)*(∫⁻ b:O,g₂ (a,b))^(1/2:O)):=hm₁.mul hm₂;rw[lintegral_const_mul _ d] at m;have h:=eHld vl e hm₁.mA hm₂.mA;simp_rw [k] at h
 calc
  (∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,
     (g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O))
   ≤ (∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *
     ∫⁻ a:O,(∫⁻ c:O,g₁ (a,c))^(1/2:O)*(∫⁻ b:O,g₂ (a,b))^(1/2:O):=m
  _ ≤ (∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *
     ((∫⁻ a:O,∫⁻ c:O,g₁ (a,c))^(1/2:O)*(∫⁻ a:O,∫⁻ b:O,g₂ (a,b))^(1/2:O)):=
    mM' lR h
  _=(∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *
    (∫⁻ a:O,∫⁻ c:O,g₁ (a,c))^(1/2:O) *
    (∫⁻ a:O,∫⁻ b:O,g₂ (a,b))^(1/2:O):=by ring
lemma w8 {h:O->O} (hh:ContDiff O 1 h)
  (hlim:Tendsto h atBot (𝓝 0)) (t:O):
  eR |h t|≤∫⁻ s:O,eR |deriv h s|:=by
 by_cases htop:∫⁻ s:O,eR |deriv h s|=⊤
 ·rw[htop];exact le_top
 have b:Continuous (deriv h):=hh.continuous_deriv lR;have d:Integrable (λ s=>|deriv h s|) vl:=by refine ⟨b.abs.aM,?_⟩;rw[hasFiniteIntegral_iff_ofReal (oF λ _=>abs_nonneg _)];exact lt_top_iff_ne_top.mpr htop
 rw[<- eFi d (oF λ _=>abs_nonneg _)];apply eRl
 have e:∀ a≤t,|h t-h a|≤∫ s:O,|deriv h s|:=λ a hat=>by
  have g:∫ s in a..t,deriv h s=h t-h a:=intervalIntegral.integral_eq_sub_of_hasDerivAt (λ s _=>(hh.differentiable (by simp) s).hasDerivAt) (b.intervalIntegrable a t);rw[<- g,iIOL hat]
  calc
   |∫ s in Ioc a t,deriv h s|
    = ‖∫ s in Ioc a t,deriv h s‖:=(rNA _).symm
   _ ≤ ∫ s in Ioc a t,‖deriv h s‖:=nIL _
   _=∫ s in Ioc a t,|deriv h s|:=by simp_rw [rNA]
   _ ≤ ∫ s:O,|deriv h s|:=setIntegral_le_integral d (oF λ _=>abs_nonneg _)
 have c:Tendsto (λ a=>|h t-h a|) atBot (𝓝 |h t|):=by
  have i:=((tendsto_const_nhds (x:=h t)).sub hlim).abs;simpa using i
 exact le_of_tendsto c (eventually_atBot.mpr ⟨t,e⟩)
lemma vu {g:R3->O} (hg:ContDiff O 1 g)
  (hlim:Tendsto g (cocompact R3) (𝓝 0)):
  (∫⁻ x:R3,eR (|g x|^(3/2:O))) ≤ (∫⁻ x:R3,eR |fderiv O g x (eSg 0 1)|)^(1/2:O) *(∫⁻ x:R3,eR |fderiv O g x (eSg 1 1)|)^(1/2:O) *(∫⁻ x:R3,eR |fderiv O g x (eSg 2 1)|)^(1/2:O):=by
 have r:Continuous g:=hg.continuous
 have d:∀ j:J3,Continuous (λ x:R3=>fderiv O g x (eSg j 1)):=λ j =>
  (hg.continuous_fderiv (by simp)).clm_apply cC
 let w:O->O->O->ER:=λ a b c =>
  eR |fderiv O g (WithLp.toLp 2 ![a,b,c]) (eSg 0 1)|
 let M:O->O->O->ER:=λ a b c =>
  eR |fderiv O g (WithLp.toLp 2 ![a,b,c]) (eSg 1 1)|
 let L:O->O->O->ER:=λ a b c =>
  eR |fderiv O g (WithLp.toLp 2 ![a,b,c]) (eSg 2 1)|
 have k:Continuous (λ p:O × O × O=>WithLp.toLp 2 ![p.1,p.2.1,p.2.2]:O × O × O->R3):=by
  have J:(λ p:O × O × O=>WithLp.toLp 2 ![p.1,p.2.1,p.2.2]:O × O × O->R3) = λ p=>p.1 • eSg 0 1+p.2.1 • eSg 1 1 +p.2.2 • eSg 2 1:=by ext ⟨a,b,c⟩ i;fin_cases i <;> simp
  rw[J];exact ((cFst.smul cC).add ((cFst.comp cSnd).smul cC)).add ((cSnd.comp cSnd).smul cC)
 have m:Msb (λ p:O × O × O=>w p.1 p.2.1 p.2.2):=(((d 0).comp k).abs.ms).ennreal_ofReal;have o:Msb (λ p:O × O × O=>M p.1 p.2.1 p.2.2):=(((d 1).comp k).abs.ms).ennreal_ofReal;have v:Msb (λ p:O × O × O=>L p.1 p.2.1 p.2.2):=(((d 2).comp k).abs.ms).ennreal_ofReal;let g₀:O × O->ER:=λ q=>∫⁻ a:O,w a q.1 q.2;let g₁:O × O->ER:=λ q=>∫⁻ b:O,M q.1 b q.2;let g₂:O × O->ER:=λ q=>∫⁻ c:O,L q.1 q.2 c
 have hg₀_m:Msb g₀:=by
  have A:Msb (λ p:(O × O) × O=>w p.2 p.1.1 p.1.2):=m.comp (f:=λ p:(O × O) × O=>(p.2,p.1.1,p.1.2)) (mSnd.prodMk mFst);exact A.lintegral_prod_right'
 have hg₁_m:Msb g₁:=by
  have A:Msb (λ p:(O × O) × O=>M p.1.1 p.2 p.1.2):=o.comp (f:=λ p:(O × O) × O=>(p.1.1,p.2,p.1.2)) ((mFst.comp mFst).prodMk (mSnd.prodMk (mSnd.comp mFst)));exact A.lintegral_prod_right'
 have hg₂_m:Msb g₂:=by
  have A:Msb (λ p:(O × O) × O=>L p.1.1 p.1.2 p.2):=v.comp (f:=λ p:(O × O) × O=>(p.1.1,p.1.2,p.2)) ((mFst.comp mFst).prodMk ((mSnd.comp mFst).prodMk mSnd));exact A.lintegral_prod_right'
 have h:∀ (x₀:R3) (j:J3),ContDiff O 1 (λ s:O=>g (x₀+s • eSg j 1)) /\(∀ s:O,deriv (λ s:O=>g (x₀+s • eSg j 1)) s = fderiv O g (x₀+s • eSg j 1) (eSg j 1)) /\Tendsto (λ s:O=>g (x₀+s • eSg j 1)) atBot (𝓝 0):=by
  intro x₀ j;have n:ContDiff O 1 (λ s:O=>x₀+s • eSg j 1):=contDiff_const.add (contDiff_id.smul contDiff_const);refine ⟨hg.comp n,λ s=>?_,?_⟩
  ·have E:HD (λ s:O=>x₀+s • eSg j 1) (eSg j 1) s:=by
    simpa using (hDI s).smul_const (eSg j (1:O)) |>.const_add x₀
   exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s E).deriv
  ·refine hlim.comp ?_
   rw[Filter.tendsto_def];intro S hS;rw[Filter.mem_cocompact] at hS;obtain ⟨K,hK,hKS⟩:=hS;obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:R3);change ∀ᶠ s in atBot,x₀+s • eSg j (1:O)∈S;rw[Filter.eventually_atBot];refine ⟨-(max R 0+‖x₀‖+1),λ s hs=>hKS λ hmem=>?_⟩;have N:‖x₀+s • eSg j (1:O)‖≤R:=by simpa [mem_closedBall,dZR] using hR hmem
   have G:|s| - ‖x₀‖≤‖x₀+s • eSg j (1:O)‖:=by
    have E:‖s • eSg j (1:O)‖=|s|:=by rw[norm_smul,rNA,PiLp.norm_single,norm_one,mO]
    have Q:‖s • eSg j (1:O)‖ ≤ ‖x₀+s • eSg j (1:O)‖+‖x₀‖:=by
     calc
      ‖s • eSg j (1:O)‖
       = ‖(x₀+s • eSg j (1:O))-x₀‖:=by rw[add_sub_cancel_left]
      _ ≤ ‖x₀+s • eSg j (1:O)‖+‖x₀‖:=nS _ _
    linarith
   have P:|s|=-s:=abs_of_nonpos (by linarith [nN x₀,lMR R 0]);linarith [lML R 0]
 have F:∀ a b c:O,eR (|g (WithLp.toLp 2 ![a,b,c])|^(3/2:O)) ≤ (g₀ (b,c))^(1/2:O)*(g₁ (a,c))^(1/2:O)*(g₂ (a,b))^(1/2:O):=by
  intro a b c
  have T:eR |g (WithLp.toLp 2 ![a,b,c])|≤g₀ (b,c):=by
   obtain ⟨hcd,hder,hbot⟩:=h (WithLp.toLp 2 ![0,b,c]) 0;have l:=w8 hcd hbot a;have e:∀ s:O,WithLp.toLp 2 ![0,b,c]+s • eSg 0 (1:O) = WithLp.toLp 2 ![s,b,c]:=λ s=>by ext i;fin_cases i <;> simp
   rw[e a] at l;refine l.trans_eq ?_;refine lC λ s=>?_;rw[hder s,e s]
  have E:eR |g (WithLp.toLp 2 ![a,b,c])|≤g₁ (a,c):=by
   obtain ⟨hcd,hder,hbot⟩:=h (WithLp.toLp 2 ![a,0,c]) 1;have l:=w8 hcd hbot b;have e:∀ s:O,WithLp.toLp 2 ![a,0,c]+s • eSg 1 (1:O) = WithLp.toLp 2 ![a,s,c]:=λ s=>by ext i;fin_cases i <;> simp
   rw[e b] at l;refine l.trans_eq ?_;refine lC λ s=>?_;rw[hder s,e s]
  have Q:eR |g (WithLp.toLp 2 ![a,b,c])|≤g₂ (a,b):=by
   obtain ⟨hcd,hder,hbot⟩:=h (WithLp.toLp 2 ![a,b,0]) 2;have l:=w8 hcd hbot c;have e:∀ s:O,WithLp.toLp 2 ![a,b,0]+s • eSg 2 (1:O) = WithLp.toLp 2 ![a,b,s]:=λ s=>by ext i;fin_cases i <;> simp
   rw[e c] at l;refine l.trans_eq ?_;refine lC λ s=>?_;rw[hder s,e s]
  have z:eR (|g (WithLp.toLp 2 ![a,b,c])|^(3/2:O)) = (eR |g (WithLp.toLp 2 ![a,b,c])|)^(1/2:O) *(eR |g (WithLp.toLp 2 ![a,b,c])|)^(1/2:O) *(eR |g (WithLp.toLp 2 ![a,b,c])|)^(1/2:O):=by rw[<- ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num),<- ENNReal.rpow_add_of_nonneg (1/2+1/2) (1/2) (by norm_num) (by norm_num),eRp (abs_nonneg _)];norm_num
  rw[z];exact mM' (mM' (eRLP T) (eRLP E)) (eRLP Q)
 rw[qX ((r.abs.ms.pow_const _).ennreal_ofReal)];have H:=v9 hg₀_m hg₁_m hg₂_m;have u:(∫⁻ a:O,∫⁻ b:O,∫⁻ c:O,eR (|g (WithLp.toLp 2 ![a,b,c])|^(3/2:O))) ≤ (∫⁻ b:O,∫⁻ c:O,g₀ (b,c))^(1/2:O) *(∫⁻ a:O,∫⁻ c:O,g₁ (a,c))^(1/2:O) *(∫⁻ a:O,∫⁻ b:O,g₂ (a,b))^(1/2:O):=(lM λ a=>lM λ b=>lM λ c=>F a b c).trans H;refine u.trans_eq ?_
 have D:(∫⁻ b:O,∫⁻ c:O,g₀ (b,c)) = ∫⁻ x:R3,eR |fderiv O g x (eSg 0 1)|:=by
  rw[qX (((d 0).abs.ms).ennreal_ofReal)]
  have y:∀ b:O,(∫⁻ c:O,∫⁻ a:O,w a b c)=∫⁻ a:O,∫⁻ c:O,w a b c:=λ b =>
   lSwp (m.comp (f:=λ p:O × O=>(p.2,b,p.1)) (mSnd.prodMk (mC.prodMk mFst))).mA
  simp_rw [g₀,y];have t:Msb (λ p:(O × O) × O=>w p.1.2 p.1.1 p.2):=m.comp (f:=λ p:(O × O) × O=>(p.1.2,p.1.1,p.2)) ((mSnd.comp mFst).prodMk ((mFst.comp mFst).prodMk mSnd));exact lSwp t.lintegral_prod_right'.mA
 have C:(∫⁻ a:O,∫⁻ c:O,g₁ (a,c)) = ∫⁻ x:R3,eR |fderiv O g x (eSg 1 1)|:=by rw[qX (((d 1).abs.ms).ennreal_ofReal)];refine lC λ a=>?_;exact lSwp (o.comp (mC.prodMk (mSnd.prodMk mFst))).mA
 have B:(∫⁻ a:O,∫⁻ b:O,g₂ (a,b)) = ∫⁻ x:R3,eR |fderiv O g x (eSg 2 1)|:=by rw[qX (((d 2).abs.ms).ennreal_ofReal)]
 rw[D,C,B]
lemma zc {p:O} (hp1:1<p) (hp3:p<3) (f:S3):
  ∫ x:R3,‖(f:F3) x‖^(3*p/(3-p)) ≤ (2*p/(3-p))^(3*p/(3-p)) *(∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^p)^(1/p)) ^ (3*p/(3-p)):=by
 have m:0<p:=by linarith
 have p0:0<3-p:=by linarith
 have k:0<p-1:=by linarith
 set q:O:=3*p/(3-p) with hq_def;set s:O:=2*p/(3-p) with hs_def;set p':O:=p/(p-1) with hp'_def;have J:0<q:=by positivity
 have pr:1<s:=by rw[hs_def,one_lt_div p0];linarith
 have b:0<s:=by linarith
 have he:1<p':=by rw[hp'_def,one_lt_div k];linarith
 have N:0<p':=by positivity
 have p7:p'.HolderConjugate p:=by refine Real.holderConjugate_iff.mpr ⟨he,?_⟩;rw[hp'_def];field_simp [m.ne',k.ne'];ring
 have G:Integrable (λ x:R3=>‖(f:F3) x‖^q) vl:=by
  have ps:1≤q:=by rw[hq_def,one_le_div p0];linarith
  have pm:∃ M:O,0≤M/\∀ x:R3,‖(f:F3) x‖≤M:=by
   obtain ⟨C,hC⟩:=f.decay' 0 0;refine ⟨max C 0,lMR _ _,λ x=>?_⟩;have hx:=hC x;simp only[pow_zero,oM,nIF0] at hx;exact hx.trans (lML _ _)
  obtain ⟨M,hM_nn,hM⟩:=pm;refine (f.integrable.norm.const_mul (M^(q-1))).mono' (f.continuous.norm.rpow_const λ _=>Or.inr J.le).aM (oF λ x=>?_);rw[rN (rNN (nN _) _)]
  by_cases h0:‖(f:F3) x‖=0
  ·rw[h0,rZR J.ne',mZ]
  ·have F:0<‖(f:F3) x‖:=lt_of_le_of_ne (nN _) (Ne.symm h0)
   conv_lhs=>rw[show q=(q-1)+1 by ring]
   rw[rpow_add F,rpow_one];exact mR (rLP F.le (hM x) (by linarith)) F.le
 have d:∀ j:J3,∃ g:S3,∀ x:R3,(g:F3) x=fderiv O (f:F3) x (eSg j 1):=λ j =>
  ⟨SchwartzMap.evalCLM O R3 Cc (eSg j 1) (SchwartzMap.fderivCLM O R3 Cc f),λ _=>rfl⟩
 have Y:∀ j:J3,Integrable (λ x:R3=>‖fderiv O (f:F3) x (eSg j 1)‖^p) vl:=by
  intro j;obtain ⟨g,hg⟩:=d j;have pi:(λ x:R3=>‖fderiv O (f:F3) x (eSg j 1)‖^p) = λ x:R3=>‖(g:F3) x‖^p:=by ext x;rw[hg x]
  rw[pi];obtain ⟨C,hC⟩:=g.decay' 0 0;set M:=max C 0;refine (g.integrable.norm.const_mul (M^(p-1))).mono' (g.continuous.norm.rpow_const λ _=>Or.inr m.le).aM (oF λ x=>?_);rw[rN (rNN (nN _) _)]
  have pa:‖(g:F3) x‖≤M:=by
   have hx:=hC x;simp only[pow_zero,oM,nIF0] at hx;exact hx.trans (lML _ _)
  by_cases h0:‖(g:F3) x‖=0
  ·rw[h0,rZR m.ne',mZ]
  ·have F:0<‖(g:F3) x‖:=lt_of_le_of_ne (nN _) (Ne.symm h0)
   conv_lhs=>rw[show p=(p-1)+1 by ring]
   rw[rpow_add F,rpow_one];exact mR (rLP F.le pa k.le) F.le
 have H:∀ a:O,0<a -> ∫⁻ x:R3,eR (|((‖(f:F3) x‖^2+a^2)^(s/2)-a^s)|^(3/2:O)) ≤ (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+a^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+a^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+a^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O):=by
  intro a hδ;let c:R3->O:=λ x=>‖(f:F3) x‖^2+a^2;have l:∀ x,0<c x:=λ x=>by dsimp only[c];positivity
  have X:ContDiff O 1 (f:F3):=f.smooth 1
  have hi:ContDiff O 1 c:=by
   have p2:ContDiff O 1 (λ x=>((f:F3) x).re):=cReL.contDiff.comp X;have p3:ContDiff O 1 (λ x=>((f:F3) x).im):=Complex.imCLM.contDiff.comp X;have p6:c=λ x=>(((f:F3) x).re^2+((f:F3) x).im^2)+a^2:=by ext x;dsimp only[c];rw[<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
   rw[p6];exact ((p2.pow 2).add (p3.pow 2)).add contDiff_const
  let g:R3->O:=λ x=>(c x)^(s/2)-a^s;have hj:ContDiff O 1 g:=(hi.rpow_const_of_ne (p:=s/2) (λ x=>(l x).ne')).sub contDiff_const
  have hu:Tendsto g (cocompact R3) (𝓝 0):=by
   have h1:Tendsto c (cocompact R3) (𝓝 (a^2)):=by
    have h0:=(f.tendsto_cocompact.norm.pow 2).add (tendsto_const_nhds (x:=a^2));simpa [c] using h0
   have h2:Tendsto (λ x=>(c x)^(s/2)) (cocompact R3) (𝓝 ((a^2)^(s/2))):=((Real.continuousAt_rpow_const (a^2) (s/2) (Or.inl (by positivity))).tendsto).comp h1;have h3:(a^2)^(s/2)=a^s:=by rw[<- rpow_natCast a 2,<- rpow_mul hδ.le];congr 1;push_cast;ring
   rw[h3] at h2;simpa [g] using h2.sub (tendsto_const_nhds (x:=a^s))
  have T:∀ (j:J3) (x:R3),
    |fderiv O g x (eSg j 1)| ≤ s*(c x)^((s-1)/2)*‖fderiv O (f:F3) x (eSg j 1)‖:=by
   intro j x;set v:R3:=eSg j 1
   have ph:HD (λ t:O=>(f:F3) (x+t • v)) (fderiv O (f:F3) x v) 0:=by
    have W:HD (λ t:O=>x+t • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
    have p4:HasFDerivAt (f:F3) (fderiv O (f:F3) x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact (X.differentiable (by simp) x).hasFDerivAt
    exact p4.comp_hasDerivAt 0 W
   have hf:HD (λ t:O=>c (x+t • v)) (2*((f:F3) x).re*(fderiv O (f:F3) x v).re +2*((f:F3) x).im*(fderiv O (f:F3) x v).im) 0:=by
    have p2:HD (λ t:O=>((f:F3) (x+t • v)).re) (fderiv O (f:F3) x v).re 0:=cReL.hasFDerivAt.comp_hasDerivAt 0 ph;have p3:HD (λ t:O=>((f:F3) (x+t • v)).im) (fderiv O (f:F3) x v).im 0:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ph;have pd:=((p2.pow 2).add (p3.pow 2)).add_const (a^2);have p6:(λ t:O=>c (x+t • v)) = λ t=>((f:F3) (x+t • v)).re^2+((f:F3) (x+t • v)).im^2+a^2:=by ext t;dsimp only[c];rw[<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
    rw[p6];have hl:((2:ℕ):O)*((f:F3) (x+(0:O) • v)).re^(2-1)*(fderiv O (f:F3) x v).re +((2:ℕ):O)*((f:F3) (x+(0:O) • v)).im^(2-1)*(fderiv O (f:F3) x v).im = 2*((f:F3) x).re*(fderiv O (f:F3) x v).re +2*((f:F3) x).im*(fderiv O (f:F3) x v).im:=by rw[zero_smul,add_zero];norm_num
    rwa [hl] at pd
   have hv:HD (λ t:O=>g (x+t • v)) ((s/2)*(c x)^(s/2-1) *(2*((f:F3) x).re*(fderiv O (f:F3) x v).re +2*((f:F3) x).im*(fderiv O (f:F3) x v).im)) 0:=by
    have hd:=(Real.hasDerivAt_rpow_const (p:=s/2) (x:=c (x+(0:O) • v)) (Or.inl (l _).ne')).comp 0 hf;simpa [g,zero_smul,add_zero] using hd.sub_const (a^s)
   have hw:fderiv O g x v = (s/2)*(c x)^(s/2-1) *(2*((f:F3) x).re*(fderiv O (f:F3) x v).re +2*((f:F3) x).im*(fderiv O (f:F3) x v).im):=by
    have W:HD (λ t:O=>x+t • v) v 0:=by simpa using (hDI (0:O)).smul_const v |>.const_add x
    have p4:HasFDerivAt g (fderiv O g x) (x+(0:O) • v):=by rw[zero_smul,add_zero];exact (hj.differentiable (by simp) x).hasFDerivAt
    have p8:HD (g ∘ λ t:O=>x+t • v) (fderiv O g x v) 0:=p4.comp_hasDerivAt 0 W;exact p8.unique hv
   rw[hw]
   have pw:|((f:F3) x).re*(fderiv O (f:F3) x v).re +((f:F3) x).im*(fderiv O (f:F3) x v).im| ≤ ‖(f:F3) x‖*‖fderiv O (f:F3) x v‖:=by
    have ht:((f:F3) x).re*(fderiv O (f:F3) x v).re +((f:F3) x).im*(fderiv O (f:F3) x v).im = (sR ((f:F3) x)*fderiv O (f:F3) x v).re:=by simp[Complex.mul_re]
    rw[ht]
    calc
     |(sR ((f:F3) x)*fderiv O (f:F3) x v).re|
      ≤ ‖sR ((f:F3) x)*fderiv O (f:F3) x v‖:=Complex.abs_re_le_norm _
     _=‖(f:F3) x‖*‖fderiv O (f:F3) x v‖:=by rw[nM,nCj]
   have hk:2*((f:F3) x).re*(fderiv O (f:F3) x v).re +2*((f:F3) x).im*(fderiv O (f:F3) x v).im = 2*(((f:F3) x).re*(fderiv O (f:F3) x v).re +((f:F3) x).im*(fderiv O (f:F3) x v).im):=by ring
   rw[hk,show (s/2)*(c x)^(s/2-1)*(2*(((f:F3) x).re*(fderiv O (f:F3) x v).re +((f:F3) x).im*(fderiv O (f:F3) x v).im)) = s*(c x)^(s/2-1)*(((f:F3) x).re*(fderiv O (f:F3) x v).re +((f:F3) x).im*(fderiv O (f:F3) x v).im) by ring,abs_mul,abs_mul,aOP b,aOP (rpow_pos_of_pos (l x) _)]
   have h8:‖(f:F3) x‖≤(c x)^(1/2:O):=by
    have h1:‖(f:F3) x‖^2≤c x:=by dsimp only[c];linarith [sN a]
    have h2:=rLP (sN _) h1 (by norm_num:(0:O)≤1/2)
    rwa [<- rpow_natCast ‖(f:F3) x‖ 2,<- rpow_mul (nN _),
     show (2:ℕ)*(1/2:O)=1 by norm_num,rpow_one] at h2
   have V:(c x)^(s/2-1)*(c x)^(1/2:O)=(c x)^((s-1)/2):=by rw[<- rpow_add (l x)];congr 1;ring
   calc
    s*(c x)^(s/2-1)*|((f:F3) x).re*(fderiv O (f:F3) x v).re +
       ((f:F3) x).im*(fderiv O (f:F3) x v).im|
     ≤ s*(c x)^(s/2-1)*(‖(f:F3) x‖*‖fderiv O (f:F3) x v‖):=mL pw (by positivity)
    _ ≤ s*(c x)^(s/2-1)*((c x)^(1/2:O)*‖fderiv O (f:F3) x v‖):=mL (mR h8 (nN _)) (by positivity)
    _=s*((c x)^(s/2-1)*(c x)^(1/2:O))*‖fderiv O (f:F3) x v‖:=by ring
    _=s*(c x)^((s-1)/2)*‖fderiv O (f:F3) x v‖:=by rw[V]
  refine (vu hj hu).trans ?_
  refine mM' (mM' ?_ ?_) ?_ <;>
   exact eRLP (lM λ x=>eRl (T _ x)) (by norm_num)
 have o:∫⁻ x:R3,eR (‖(f:F3) x‖^q) ≤ (∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O):=by
  let a:ℕ->O:=λ n=>1/((n:O)+1);have A:∀ n,0<a n:=λ n=>by dsimp only[a];positivity
  have L:∀ n,a n≤1:=λ n=>by dsimp only[a];rw[div_le_one (by positivity)];linarith [Nat.cast_nonneg (α:=O) n]
  have B:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hh:∀ x:R3,eR (‖(f:F3) x‖^q) = atTop.liminf (λ n:ℕ =>
     eR (|((‖(f:F3) x‖^2+(a n)^2)^(s/2)-(a n)^s)|^(3/2:O))):=by
   intro x;have h1:Tendsto (λ n:ℕ=>‖(f:F3) x‖^2+(a n)^2) atTop (𝓝 (‖(f:F3) x‖^2)):=by simpa using (tendsto_const_nhds (x:=‖(f:F3) x‖^2)).add (B.pow 2)
   have h2:Tendsto (λ n:ℕ=>(‖(f:F3) x‖^2+(a n)^2)^(s/2)) atTop (𝓝 ((‖(f:F3) x‖^2)^(s/2))):=((Real.continuous_rpow_const (by positivity:0 ≤ s/2)).tendsto _).comp h1
   have h3:Tendsto (λ n:ℕ=>(a n)^s) atTop (𝓝 0):=by
    have:=((Real.continuous_rpow_const b.le).tendsto 0).comp B
    simpa [Function.comp_def,rZR b.ne'] using this
   have h4:(‖(f:F3) x‖^2)^(s/2)=‖(f:F3) x‖^s:=by rw[<- rpow_natCast ‖(f:F3) x‖ 2,<- rpow_mul (nN _)];congr 1;push_cast;ring
   have h5:Tendsto (λ n:ℕ=>|((‖(f:F3) x‖^2+(a n)^2)^(s/2)-(a n)^s)|^(3/2:O)) atTop (𝓝 (‖(f:F3) x‖^q)):=by
    have p1:=(h2.sub h3).abs;rw[sub_zero,h4,abs_of_nonneg (rNN (nN _) _)] at p1;have hd:=((Real.continuous_rpow_const (by norm_num:(0:O)≤3/2)).tendsto _).comp p1;have pt:(‖(f:F3) x‖^s)^(3/2:O)=‖(f:F3) x‖^q:=by rw[<- rpow_mul (nN _),hs_def,hq_def];congr 1;ring
    rwa [pt] at hd
   exact ((eOR.tendsto _).comp h5).liminf_eq.symm
  have hy:∫⁻ x:R3,eR (‖(f:F3) x‖^q) ≤ atTop.liminf (λ n:ℕ=>∫⁻ x:R3,eR (|((‖(f:F3) x‖^2+(a n)^2)^(s/2)-(a n)^s)|^(3/2:O))):=by
   simp_rw [hh];refine lintegral_liminf_le λ n=>?_
   have hc:Continuous (λ x:R3 =>
     |((‖(f:F3) x‖^2+(a n)^2)^(s/2)-(a n)^s)|^(3/2:O)):=
    (((f.continuous.norm.pow 2 |>.add cC).rpow_const λ _=>Or.inr (by positivity)).sub cC).abs.rpow_const λ _=>Or.inr (by norm_num)
   exact hc.ms.ennreal_ofReal
  have r:∀ j:J3,Tendsto (λ n:ℕ =>
     ∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg j 1)‖))
    atTop (𝓝 (∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖))):=by
   intro j;obtain ⟨g,hg⟩:=d j;obtain ⟨C,hC⟩:=f.decay' 0 0;set M:=max C 0
   have hM:∀ x:R3,‖(f:F3) x‖≤M:=λ x=>by
    have hx:=hC x;simp only[pow_zero,oM,nIF0] at hx;exact hx.trans (lML _ _)
   have u:Integrable (λ x:R3=>s*(M^2+1)^((s-1)/2) *‖fderiv O (f:F3) x (eSg j 1)‖) vl:=by simp_rw [<- hg];exact g.integrable.norm.const_mul _
   have E:∀ n:ℕ,Integrable (λ x:R3 =>
     s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg j 1)‖) vl:=λ n=>by
    refine u.mono' ?_ (oF λ x=>?_)
    ·simp_rw [<- hg]
     exact ((cC.mul ((f.continuous.norm.pow 2 |>.add cC).rpow_const λ _=>Or.inr (by linarith))).mul g.continuous.norm).aM
    ·rw[rN (by positivity)]
     have P:‖(f:F3) x‖^2+(a n)^2≤M^2+1:=by
      have h1:=pLP (nN _) (hM x) 2;have h2:(a n)^2≤1:=by nlinarith [A n,L n]
      linarith
     exact mR (mL (rLP (by positivity) P (by linarith)) b.le) (nN _)
   have h9:Integrable (λ x:R3 =>
     s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖) vl:=by
    refine u.mono' ?_ (oF λ x=>?_)
    ·simp_rw [<- hg]
     exact ((cC.mul (f.continuous.norm.rpow_const λ _=>Or.inr (by linarith))).mul g.continuous.norm).aM
    ·rw[rN (by positivity)]
     have P:‖(f:F3) x‖^2≤M^2+1:=by linarith [pLP (nN _) (hM x) 2]
     have pf:‖(f:F3) x‖^(s-1)≤(M^2+1)^((s-1)/2):=by
      have h1:=rLP (sN _) P (by linarith:0≤(s-1)/2)
      rwa [<- rpow_natCast ‖(f:F3) x‖ 2,<- rpow_mul (nN _),
       show (2:ℕ)*((s-1)/2)=s-1 by push_cast;ring] at h1
     exact mR (mL pf b.le) (nN _)
   have pl:Tendsto (λ n:ℕ=>∫ x:R3,s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg j 1)‖) atTop (𝓝 (∫ x:R3,s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖)):=by
    refine tDOM (λ x=>s*(M^2+1)^((s-1)/2)*‖fderiv O (f:F3) x (eSg j 1)‖) (λ n=>(E n).aM) u (λ n=>oF λ x=>by
      rw[rN (by positivity)]
      have P:‖(f:F3) x‖^2+(a n)^2≤M^2+1:=by
       linarith [pLP (nN _) (hM x) 2,
        show (a n)^2≤1 by nlinarith [A n,L n]]
      exact mR (mL (rLP (by positivity) P (by linarith)) b.le) (nN _))
     (oF λ x=>by
      have h1:Tendsto (λ n:ℕ=>‖(f:F3) x‖^2+(a n)^2) atTop (𝓝 (‖(f:F3) x‖^2)):=by simpa using (tendsto_const_nhds (x:=‖(f:F3) x‖^2)).add (B.pow 2)
      have h2:=((Real.continuous_rpow_const (by linarith:0≤(s-1)/2)).tendsto _).comp h1;have h3:(‖(f:F3) x‖^2)^((s-1)/2)=‖(f:F3) x‖^(s-1):=by rw[<- rpow_natCast ‖(f:F3) x‖ 2,<- rpow_mul (nN _)];congr 1;push_cast;ring
      rw[h3] at h2
      exact (h2.const_mul s).mul_const _)
   have hm:=(eOR.tendsto _).comp pl;rw[eFi h9 (oF λ _=>by positivity)] at hm;refine hm.congr λ n=>?_;dsimp only[Function.comp_apply];exact eFi (E n) (oF λ _=>by positivity)
  have U:Tendsto (λ n:ℕ =>
    (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *
    (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *
    (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O))
   atTop (𝓝 ((∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *(∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O))):=by
   have R:∀ j:J3,(∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖))^(1/2:O)≠⊤:=λ j=>by
    obtain ⟨g,hg⟩:=d j;obtain ⟨C,hC⟩:=f.decay' 0 0;set M:=max C 0
    have hs:Integrable (λ x:R3=>s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖) vl:=by
     simp_rw [<- hg];refine (g.integrable.norm.const_mul (s*M^(s-1))).mono' ((cC.mul (f.continuous.norm.rpow_const λ _=>Or.inr (by linarith))).mul g.continuous.norm).aM (oF λ x=>?_);rw[rN (by positivity)]
     have pa:‖(f:F3) x‖≤M:=by
      have hx:=hC x;simp only[pow_zero,oM,nIF0] at hx;exact hx.trans (lML _ _)
     exact mR (mL (rLP (nN _) pa (by linarith)) b.le) (nN _)
    rw[<- eFi hs (oF λ _=>by positivity)];exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNt
   have pv:=(ENNReal.continuous_rpow_const (y:=1/2)).tendsto _ |>.comp (r 0);have hp1:=(ENNReal.continuous_rpow_const (y:=1/2)).tendsto _ |>.comp (r 1);have pu:=(ENNReal.continuous_rpow_const (y:=1/2)).tendsto _ |>.comp (r 2);have px:=ENNReal.Tendsto.mul pv (Or.inr (R 1)) hp1 (Or.inr (R 0));exact ENNReal.Tendsto.mul px (Or.inr (R 2)) pu (Or.inr (ENNReal.mul_ne_top (R 0) (R 1)))
  calc
   ∫⁻ x:R3,eR (‖(f:F3) x‖^q)
    ≤ atTop.liminf (λ n:ℕ=>∫⁻ x:R3,
      eR (|((‖(f:F3) x‖^2+(a n)^2)^(s/2)-(a n)^s)|^(3/2:O))):=hy
   _ ≤ atTop.liminf (λ n:ℕ =>
      (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *
       ‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *
      (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *
       ‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *
      (∫⁻ x:R3,eR (s*(‖(f:F3) x‖^2+(a n)^2)^((s-1)/2) *
       ‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O)):=
     Filter.liminf_le_liminf (oF λ n=>H (a n) (A n))
   _=_:=U.liminf_eq
 set Q:O:=∫ x:R3,‖(f:F3) x‖^q with hQ_def;have z:0≤Q:=iN λ _=>rNN (nN _) _;set D:J3->O:=λ j=>(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^p)^(1/p);have e:∀ j,0≤D j:=λ j=>rNN (iN λ _=>rNN (nN _) _) _
 have K:∀ j:J3,∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖) ≤ eR (s*Q^(1/p')*D j):=by
  intro j;obtain ⟨g,hg⟩:=d j;have hp:∀ x:R3,eR (s*‖(f:F3) x‖^(s-1) *‖fderiv O (f:F3) x (eSg j 1)‖) = eR s*(eR (‖(f:F3) x‖^(s-1)) *eR ‖fderiv O (f:F3) x (eSg j 1)‖):=λ x=>by rw[eRm,eRm b.le,mAs]
  simp_rw [hp];rw[lCM _ _ eNt]
  have pg:=eHld vl p7 ((f.continuous.norm.rpow_const (p:=s-1) λ _=>Or.inr (by linarith)).ms.ennreal_ofReal).mA (show AEMeasurable (λ x:R3=>eR ‖fderiv O (f:F3) x (eSg j 1)‖) vl by
    simp_rw [<- hg];exact g.continuous.norm.ms.ennreal_ofReal.mA)
  have hq:∫⁻ x:R3,(eR (‖(f:F3) x‖^(s-1)))^p'=eR Q:=by
   rw[hQ_def,eFi G (oF λ _=>rNN (nN _) _)];refine lC λ x=>?_;rw[eRp (rNN (nN _) _) N.le,<- rpow_mul (nN _)];have pj:(s-1)*p'=q:=by rw[hs_def,hp'_def,hq_def];field_simp [p0.ne',k.ne'];ring
   rw[pj]
  have hr:∫⁻ x:R3,(eR ‖fderiv O (f:F3) x (eSg j 1)‖)^p = eR (∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^p):=by rw[eFi (Y j) (oF λ _=>rNN (nN _) _)];refine lC λ x=>eRp (nN _) m.le
  rw[hq,hr,eRp z (by positivity),eRp (iN λ _=>rNN (nN _) _) (by positivity)] at pg
  calc
   eR s*∫⁻ x:R3,eR (‖(f:F3) x‖^(s-1)) *
      eR ‖fderiv O (f:F3) x (eSg j 1)‖
    ≤ eR s*(eR (Q^(1/p'))*eR (D j)):=mM' lR pg
   _=eR (s*Q^(1/p')*D j):=by rw[<- eRm (rNN z _),<- eRm b.le,mAs]
 have Z:eR Q ≤ eR (s^(3/2:O)*Q^(3/(2*p'))*((D 0*D 1*D 2)^(1/2:O))):=by
  have hn:∫⁻ x:R3,eR (‖(f:F3) x‖^q)=eR Q:=(eFi G (oF λ _=>rNN (nN _) _)).symm;rw[hn] at o;refine o.trans ?_
  calc
   (∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *
      ‖fderiv O (f:F3) x (eSg 0 1)‖))^(1/2:O) *
     (∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *
      ‖fderiv O (f:F3) x (eSg 1 1)‖))^(1/2:O) *
     (∫⁻ x:R3,eR (s*‖(f:F3) x‖^(s-1) *
      ‖fderiv O (f:F3) x (eSg 2 1)‖))^(1/2:O)
    ≤ (eR (s*Q^(1/p')*D 0))^(1/2:O) *
     (eR (s*Q^(1/p')*D 1))^(1/2:O) *
     (eR (s*Q^(1/p')*D 2))^(1/2:O):=
     mM' (mM' (eRLP (K 0))
      (eRLP (K 1)))
      (eRLP (K 2))
   _=eR (s^(3/2:O)*Q^(3/(2*p'))*((D 0*D 1*D 2)^(1/2:O))):=by
     rw[eRp,
      eRp,
      eRp,
      <- eRm,<- eRm]
     congr 1
     rw[mul_rpow (by positivity) (e 0),mul_rpow (by positivity) (e 1),
      mul_rpow (by positivity) (e 2),
      mul_rpow b.le (rNN z _),
      mul_rpow (mN (e 0) (e 1)) (e 2),
      mul_rpow (e 0) (e 1)]
     have pe:s^(1/2:O)*s^(1/2:O)*s^(1/2:O)=s^(3/2:O):=by rw[<- rpow_add b,<- rpow_add b];norm_num
     have pn:(Q^(1/p'))^(1/2:O)*(Q^(1/p'))^(1/2:O) *
       (Q^(1/p'))^(1/2:O)=Q^(3/(2*p')):=by
      by_cases hQ0:Q=0
      ·rw[hQ0,rZR (by positivity),rZR (by positivity),
        rZR (by positivity),zero_mul,zero_mul]
      ·have h:0<Q:=lt_of_le_of_ne z (Ne.symm hQ0)
       rw[<- rpow_mul z,<- rpow_add h,<- rpow_add h]
       congr 1;field_simp [N.ne'];ring
     calc
      s^(1/2:O)*(Q^(1/p'))^(1/2:O)*D 0^(1/2:O) *
        (s^(1/2:O)*(Q^(1/p'))^(1/2:O)*D 1^(1/2:O)) *
        (s^(1/2:O)*(Q^(1/p'))^(1/2:O)*D 2^(1/2:O))
       = (s^(1/2:O)*s^(1/2:O)*s^(1/2:O)) *
        ((Q^(1/p'))^(1/2:O)*(Q^(1/p'))^(1/2:O)*(Q^(1/p'))^(1/2:O)) *
        (D 0^(1/2:O)*D 1^(1/2:O)*D 2^(1/2:O)):=by ring
      _=s^(3/2:O)*Q^(3/(2*p')) *
        (D 0^(1/2:O)*D 1^(1/2:O)*D 2^(1/2:O)):=by rw[pe,pn]
 have p9:Q ≤ s^(3/2:O)*Q^(3/(2*p'))*(D 0*D 1*D 2)^(1/2:O):=(eRle (by positivity)).mp Z;set S:O:=∑ j:J3,D j;have w:0≤S:=fSN λ j _=>e j
 have h7:D 0*D 1*D 2≤S^3:=by
  have pb:∀ j:J3,D j≤S:=λ j =>
   Finset.single_le_sum (λ i _=>e i) (Finset.mem_univ j)
  calc
   D 0*D 1*D 2≤S*S*S:=mul_le_mul (mul_le_mul (pb 0) (pb 1) (e 1) w) (pb 2) (e 2) (mN w w)
   _=S^3:=by ring
 by_cases hQ0:Q=0
 ·rw[hQ0];positivity
 have h:0<Q:=lt_of_le_of_ne z (Ne.symm hQ0)
 have pq:Q ≤ s^(3/2:O)*Q^(3/(2*p'))*S^(3/2:O):=by
  have h1:(D 0*D 1*D 2)^(1/2:O)≤S^(3/2:O):=by
   have:=rLP (by positivity) h7 (by norm_num:(0:O)≤1/2)
   rwa [<- rpow_natCast S 3,<- rpow_mul w,show (3:ℕ)*(1/2:O)=3/2 by norm_num] at this
  exact p9.trans (mL h1 (by positivity))
 have p5:1-3/(2*p')=3/(2*q):=by rw[hp'_def,hq_def];field_simp [m.ne',p0.ne',k.ne'];ring
 have hz:Q^(3/(2*q))≤(s*S)^(3/2:O):=by
  have pk:Q^(3/(2*q))=Q/Q^(3/(2*p')):=by
   rw[eq_div_iff (rpow_pos_of_pos h _).ne',<- rpow_add h,
    show 3/(2*q)+3/(2*p')=1 by linarith,rpow_one]
  rw[pk,div_le_iff₀ (rpow_pos_of_pos h _),mul_rpow b.le w];linarith
 have h6:=rLP (by positivity) hz (by positivity:0≤2*q/3);rw[<- rpow_mul h.le,show 3/(2*q)*(2*q/3)=1 by field_simp [J.ne'],rpow_one,<- rpow_mul (by positivity),show (3/2:O)*(2*q/3)=q by ring,mul_rpow b.le w] at h6
 exact h6
lemma wQ (f:S3):
  ∫ x:R3,‖(f:F3) x‖^6 ≤ 4^6*3^6 *(∫ x:R3,∑ j:J3,‖fderiv O (f:F3) x (eSg j 1)‖^2)^3:=by
 have h:=zc (p:=2) (by norm_num) (by norm_num) f;have i:(3*(2:O)/(3-2))=6:=by norm_num
 have l:(2*(2:O)/(3-2))=4:=by norm_num
 rw[i,l] at h;have g:(∫ x:R3,‖(f:F3) x‖^(6:O))=∫ x:R3,‖(f:F3) x‖^6:=by refine iCA (oF λ x=>?_);exact rpow_natCast _ 6
 rw[g] at h;refine h.trans ?_
 have a:∀ j:J3,Integrable (λ x:R3=>‖fderiv O (f:F3) x (eSg j 1)‖^2) vl:=by
  intro j
  exact (SchwartzMap.evalCLM O R3 Cc (eSg j 1) (SchwartzMap.fderivCLM O R3 Cc f)).memLp 2 vl
   |>.norm.integrable_sq
 set E:=∫ x:R3,∑ j:J3,‖fderiv O (f:F3) x (eSg j 1)‖^2;have c:0≤E:=iN λ _=>fSN λ _ _=>sN _
 have b:(∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O))^(1/2:O)) ≤ 3*E^(1/2:O):=by
  have d:∀ j∈(Finset.univ:Finset (J3)),(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O))^(1/2:O)≤E^(1/2:O):=by intro j _;apply rLP (iN λ _=>rNN (nN _) _) _ (by norm_num);have m:(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O)) = ∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^2:=iCA (oF λ x=>rpow_natCast _ 2);rw[m];refine iMo (a j) (iFS _ λ k _=>a k) λ x=>?_;exact Finset.single_le_sum (f:=λ k:J3=>‖fderiv O (f:F3) x (eSg k 1)‖^2) (λ k _=>sN _) (Finset.mem_univ j)
  calc
   ∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O))^(1/2:O)
    ≤ ∑ _j:J3,E^(1/2:O):=fSL d
   _=3*E^(1/2:O):=by simp
 have e:(∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O))^(1/2:O))^(6:O) ≤ 3^6*E^3:=by
  have n:=rLP (fSN λ _ _=>rNN (iN λ _=>rNN (nN _) _) _) b (by norm_num:(0:O)≤6);refine n.trans_eq ?_
  rw[mul_rpow (by norm_num) (rNN c _),<- rpow_mul c,
   show (1/2:O)*6=3 by norm_num]
  norm_cast
 calc
  (4:O)^(6:O)*(∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^(2:O))^(1/2:O))^(6:O)
   ≤ 4^6*(3^6*E^3):=by
    rw[show (4:O)^(6:O)=(4:O)^(6:ℕ) by norm_cast]
    exact mL e (by positivity)
  _=4^6*3^6*E^3:=by ring
lemma zF (f:S3):
  ∫ x:R3,‖(f:F3) x‖^10 ≤ (20/3:O)^10 *(∑ j:J3,(∫ x:R3,‖fderiv O (f:F3) x (eSg j 1)‖^r30)^(13/30:O))^10:=by
 have h:=zc (p:=30/13) (by norm_num) (by norm_num) f;have d:(3*(30/13:O)/(3-30/13))=10:=by norm_num
 have c:(2*(30/13:O)/(3-30/13))=20/3:=by norm_num
 have b:(1/(30/13:O))=13/30:=by norm_num
 rw[d,c,b] at h;have a:(∫ x:R3,‖(f:F3) x‖^(10:O))=∫ x:R3,‖(f:F3) x‖^10:=iCA (oF λ x=>rpow_natCast _ 10);rw[a] at h
 exact_mod_cast h
end Sobolev3D
end
end OMA.EndpointStrichartz

namespace OMA.KV_LTS_H3
open Metric Function NLSCritical OMA.CA
open MeasureTheory Set Filter Topology Real Complex FourierTransform OMA.EndpointStrichartz
open scoped RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
lemma qf {α β:Type*}
  [TopologicalSpace α] [MS α] [OpensMeasurableSpace α]
  [TopologicalSpace β] [MS β] [BorelSpace β] [Zero β]
  {s:Set α} {f:α->β} (hs:MsS s) (hf:CO f s):
  Msb (s.indicator f):=by
 intro U hU;have d:Msb (s.restrict f):=(continuousOn_iff_continuous_restrict.mp hf).ms
 have a:MsS (s ∩ f ⁻¹' U):=by
  have c:=(MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (d hU)
  convert c using 1
  ext x;simp only[mem_inter_iff,mem_preimage,Set.mem_image,Set.restrict_apply,Subtype.exists,exists_and_right,exists_eq_right];tauto
 by_cases h0:(0:β)∈U
 ·have b:s.indicator f ⁻¹' U=(s ∩ f ⁻¹' U) ∪ sᶜ:=by
   ext x;by_cases hx:x∈s <;> simp[hx,h0]
  rw[b];exact a.union hs.compl
 ·have b:s.indicator f ⁻¹' U=s ∩ f ⁻¹' U:=by
   ext x;by_cases hx:x∈s <;> simp[hx,h0]
  rw[b];exact a
lemma wF {G:F3} (hG:Integrable G vl):
  Continuous (𝓕⁻ G):=by
 rw[continuous_iff_continuousAt];intro x₀;have b:𝓕⁻ G=λ x=>∫ a:R3,fC ⟪a,x⟫_ℝ • G a:=funext λ x=>fIv G x;rw[b]
 refine tendsto_integral_filter_of_dominated_convergence (λ a=>‖G a‖) (oF λ x =>
   (cfC.comp (cId.inner cC)).aM.smul hG.aM)
  (oF λ x=>oF λ a=>by
   rw[cSmd,nM,q8,oM])
  hG.norm
  (oF λ a=>by
   have c:Continuous (λ x:R3=>fC ⟪a,x⟫_ℝ • G a):=(cfC.comp (cC.inner cId)).smul cC
   exact (c.continuousAt (x:=x₀)).tendsto)
lemma wC (t:O):ContDiff O wI (q3 t):=by unfold q3;exact Complex.contDiff_exp.comp ((cORL.contDiff.comp (contDiff_const.mul (contDiff_norm_sq O)).neg).mul contDiff_const)
def z3 (f g:S3):S3:=SchwartzMap.smulLeftCLM Cc (f:F3) g
lemma wP (f g:S3) (x:R3):
  (z3 f g:F3) x=(f:F3) x*(g:F3) x:=by
 dsimp only[z3];rw[SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,sEM]
def vA (f:S3):S3 where
 toFun x:=sR ((f:F3) x)
 smooth':=cCLE.contDiff.comp f.smooth'
 decay' k n:=by
  obtain ⟨C,hC⟩:=f.decay' k n;refine ⟨C,λ x=>?_⟩;have a:ContDiffAt O n (f:F3) x:=f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top);have e:iteratedFDeriv O n (λ y=>sR ((f:F3) y)) x = cCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv O n (f:F3) x):=cCLE.toContinuousLinearMap.iteratedFDeriv_comp_left a (by simp);rw[e];have d:‖cCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv O n (f:F3) x)‖ ≤ ‖cCLE.toContinuousLinearMap‖*‖iteratedFDeriv O n (f:F3) x‖:=ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have c:‖cCLE.toContinuousLinearMap‖≤1:=
   ContinuousLinearMap.opNorm_le_bound _ zero_le_one λ z=>by simp
  have b:‖cCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv O n (f:F3) x)‖ ≤ ‖iteratedFDeriv O n (f:F3) x‖:=d.trans (mL1L (nN _) c);exact (mL b (pNN (nN x) k)).trans (hC x)
def wG (us:S3):S3:=
 let a:=z3 us (vA us)
 z3 (z3 a a) us
lemma wV (us:S3) (x:R3):
  (wG us:F3) x=((‖(us:F3) x‖^4:O):Cc)*(us:F3) x:=by
 dsimp only[wG];rw[wP,wP,wP];change (((us:F3) x*sR ((us:F3) x)) *((us:F3) x*sR ((us:F3) x)))*(us:F3) x=_;rw[Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;ring
abbrev vz (C_H:O):Prop:=∀ (a b:O),a≤b->∀ (f:L2) (v:O->F3),Msb (uncurry v) -> (∀ t∈Icc a b,((q0 t f:L2):F3) =ᵐ[vl] v t) -> ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^r3≤eR (C_H*‖f‖^2)
abbrev vF (C_R:O):Prop:=∀ (a b:O),a≤b->∀ (F v:O->F3),Msb (uncurry F)->(∀ s∉Icc a b,F s=0) -> (∀ s:O,MemLp (F s) 2 vl)->Integrable (λ s=>‖q7 (F s)‖) vl -> (∀ s:O,Integrable (λ x=>‖F s x‖^r65) vl) -> Integrable (λ s=>(∫ x:R3,‖F s x‖^r65)^r53) vl -> Msb (uncurry v) -> (∀ t∈Icc a b,((q0 t (∫ s in Icc a t,q0 (-s) (q7 (F s))):L2):F3) =ᵐ[vl] v t) -> ∫⁻ t in Icc a b,(∫⁻ x:R3,eR (‖v t x‖^6))^r3 ≤ eR (C_R*∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53)
lemma wf (f:S3) {k:ℕ} (hk:2≤k):
  Integrable (λ x:R3=>‖(f:F3) x‖^k) vl:=by
 obtain ⟨C,hC⟩:=f.decay' 0 0;refine ((f.memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^(k-2))).mono' (f.continuous.norm.pow k).aM (oF λ x=>?_);rw[rN (pNN (nN _) k)];have b:=hC x;rw[pow_zero,oM,nIF0] at b;have a:‖(f:F3) x‖^k=‖(f:F3) x‖^(k-2)*‖(f:F3) x‖^2:=by rw[<- pow_add,Nat.sub_add_cancel hk]
 rw[a];exact mR (pLP (nN _) (b.trans (lML _ _)) _) (sN _)
lemma z2 (f:S3):
  Integrable (λ a:R3=>‖a‖^2*‖𝓕 (f:F3) a‖^2) vl:=by
 set b:S3:=𝓕 f;have c:𝓕 (f:F3)=(b:F3):=(sFC f).symm;rw[c];obtain ⟨C,hC⟩:=b.decay' 2 0;refine (b.integrable.norm.const_mul (max C 0)).mono' ((cN.pow 2).mul (b.continuous.norm.pow 2)).aM (oF λ a=>?_);rw[rN (by positivity)];have d:=hC a;rw[nIF0] at d
 calc
  ‖a‖^2*‖(b:F3) a‖^2=(‖a‖^2*‖(b:F3) a‖)*‖(b:F3) a‖:=by ring
  _ ≤ max C 0*‖(b:F3) a‖:=mR (d.trans (lML _ _)) (nN _)
lemma wY (f:S3) (j:J3):
  Integrable (λ x:R3=>‖fderiv O (f:F3) x (eSg j (1:O))‖^2) vl:=by
 set b:S3:=lDo (eSg j (1:O)) f;have a:(λ x:R3=>‖fderiv O (f:F3) x (eSg j (1:O))‖^2)=λ x=>‖(b:F3) x‖^2:=by ext x;rw[lDaf _ f x]
 rw[a];exact (b.memLp 2 vl).norm.integrable_sq
lemma zS (a:J3->ER):
  (∑ j:J3,a j)^(10:O)≤eR ((3:O)^10)*∑ j:J3,(a j)^(10:O):=by
 set c:ER:=max (a 0) (max (a 1) (a 2))
 have b:∀ j:J3,a j≤c:=λ j=>by
  fin_cases j
  ·exact lML _ _
  ·exact (lML _ _).trans (lMR _ _)
  ·exact (lMR _ _).trans (lMR _ _)
 have d:∑ j:J3,a j≤eR 3*c:=by
  rw[Fin.sum_univ_three,show eR 3=3 by norm_num]
  calc
   a 0+a 1+a 2≤c+c+c:=add_le_add (add_le_add (b 0) (b 1)) (b 2)
   _=3*c:=by ring
 have e:c^(10:O)≤∑ j:J3,(a j)^(10:O):=by
  rw[Fin.sum_univ_three];rcases le_total (a 1) (a 2) with h12 | h21
  ·rcases le_total (a 0) (a 2) with h02 | h20
   ·dsimp only[c];rw[max_eq_right h12,max_eq_right h02];exact le_add_self
   ·dsimp only[c];rw[max_eq_right h12,max_eq_left h20];exact le_self_add.trans le_self_add
  ·rcases le_total (a 0) (a 1) with h01 | h10
   ·dsimp only[c];rw[max_eq_left h21,max_eq_right h01];exact le_add_self.trans le_self_add
   ·dsimp only[c];rw[max_eq_left h21,max_eq_left h10];exact le_self_add.trans le_self_add
 calc
  (∑ j:J3,a j)^(10:O)
   ≤ (eR 3*c)^(10:O):=eRLP d
  _=eR ((3:O)^10)*c^(10:O):=by
    rw[eRMp _ _,
     eRp,
     show (10:O)=(10:ℕ) by norm_num,rRN]
  _ ≤ eR ((3:O)^10)*∑ j:J3,(a j)^(10:O):=mM' lR e
lemma ze {g:F3} (hg:Msb g) {L2B:O} (hL2B:0≤L2B)
  (hL2:∫⁻ x:R3,eR (‖g x‖^2)≤eR L2B):
  (∫⁻ x:R3,eR (‖g x‖^r30))^r13 ≤ eR (L2B^4)*(∫⁻ x:R3,eR (‖g x‖^6))^r3:=by
 have c:(13/12:O).HolderConjugate 13:=by constructor <;> norm_num
 have a:Msb (λ x:R3=>eR ‖g x‖):=eM (cM hg)
 have b:∫⁻ x:R3,eR (‖g x‖^r30) ≤ (∫⁻ x:R3,eR (‖g x‖^2))^(12/13:O) *(∫⁻ x:R3,eR (‖g x‖^6))^(1/13:O):=by
  have d:(λ x:R3=>eR (‖g x‖^r30)) = λ x=>(eR ‖g x‖)^(24/13:O)*(eR ‖g x‖)^(6/13:O):=by
   ext x;rw[<- ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (24/13:O)+(6/13:O)=30/13 by norm_num,
    eRp (nN _)]
  rw[d];refine (eHld vl c (a.pow_const _).mA (a.pow_const _).mA).trans_eq ?_;congr 1
  ·rw[show (1:O)/(13/12:O)=12/13 by norm_num]
   congr 1;refine lC λ x=>?_;rw[<- eRM',show (24/13:O)*(13/12:O)=(2:ℕ) by norm_num,eRp (nN _),rRN]
  ·congr 1;refine lC λ x=>?_
   rw[<- eRM',show (6/13:O)*13=(6:ℕ) by norm_num,eRp (nN _),rRN]
 have e:=eRLP b (by norm_num:(0:O)≤13/3)
 rw[eRMp _ _,<- eRM',<- eRM',
  show (12/13:O)*(13/3:O)=4 by norm_num,show (1/13:O)*(13/3:O)=1/3 by norm_num] at e
 refine e.trans (mM' ?_ lR);refine (eRLP hL2 (by norm_num:(0:O)≤4)).trans_eq ?_;rw[eRp hL2B (by norm_num),show (4:O)=(4:ℕ) by norm_num,rRN]
lemma wR {f g1 g2:F3}
  (hg1:Msb g1) (hg2:Msb g2) (hpt:∀ x:R3,‖f x‖≤‖g1 x‖+‖g2 x‖):
  (∫⁻ x:R3,eR (‖f x‖^6))^r6 ≤ (∫⁻ x:R3,eR (‖g1 x‖^6))^r6 +(∫⁻ x:R3,eR (‖g2 x‖^6))^r6:=by
 have d:Msb (λ x:R3=>eR ‖g1 x‖):=eM (cM hg1);have c:Msb (λ x:R3=>eR ‖g2 x‖):=eM (cM hg2)
 have e:∀ x:R3,eR (‖f x‖^6)≤(eR ‖g1 x‖+eR ‖g2 x‖)^(6:O):=λ x=>by
  rw[<- eRa (nN _) (nN _),eRp (add_nonneg (nN _) (nN _)) (by norm_num),
   show (6:O)=(6:ℕ) by norm_num,rRN]
  exact eRl (pLP (nN _) (hpt x) 6)
 have a:∀ g:F3,(∫⁻ x:R3,eR ‖g x‖^(6:O))=∫⁻ x:R3,eR (‖g x‖^6):=
  λ g=>lC λ x=>by
   rw[eRp (nN _),show (6:O)=(6:ℕ) by norm_num,rRN]
 have b:=ENNReal.lintegral_Lp_add_le (μ:=vl) d.mA c.mA (by norm_num:(1:O)≤6);dsimp only[Pi.add_apply] at b;rw[a,a] at b;exact (eRLP (lM e)).trans b
abbrev e3 (j:J3):R3:=eSg j (1:O)
def φBump (a:R3):O:=Real.smoothTransition ((4-‖a‖^2)/3)
lemma zDφBump:ContDiff O wI φBump:=Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq O)).div_const 3)
lemma φBump_nonneg (a:R3):0≤φBump a:=Real.smoothTransition.nonneg _
lemma φBump_le_one (a:R3):φBump a≤1:=Real.smoothTransition.le_one _
lemma φBump_eq_one {a:R3} (h:‖a‖≤1):φBump a=1:=Real.smoothTransition.one_of_one_le (by nlinarith [nN a])
lemma φBump_eq_zero {a:R3} (h:2≤‖a‖):φBump a=0:=Real.smoothTransition.zero_of_nonpos (by nlinarith [nN a])
def wu (M:O) (a:R3):Cc:=(φBump (M⁻¹ • a):Cc)
lemma qz (M:O):Continuous (wu M):=cOR.comp (zDφBump.continuous.comp (continuous_const_smul _))
lemma zi (M:O):ContDiff O wI (wu M):=cORL.contDiff.comp (zDφBump.comp ((contDiff_const (c:=M⁻¹)).smul contDiff_id))
lemma wq (M:O) (a:R3):‖wu M a‖≤1:=by dsimp only[wu];rw[cNR,rN (φBump_nonneg _)];exact φBump_le_one _
lemma qu {M:O} (hM:0<M):HCS (wu M):=by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:R3) (2*M)) λ a hξ=>?_;rw[mem_closedBall,dZR]
 by_contra hgt;push_neg at hgt
 have b:2≤‖M⁻¹ • a‖:=by rw[norm_smul,rN (inv_nonneg.mpr hM.le),inv_mul_eq_div,le_div_iff₀ hM];linarith
 exact hξ (by dsimp only[wu];rw[φBump_eq_zero b,cO0])
def vH:S3:=(qu one_pos).toSchwartzMap (zi 1)
def wz:S3:=fourierInv vH
def zt (M:O) (x:R3):Cc:=(M^3:O)*(wz:F3) (M • x)
lemma wn {M:O} (hM:0<M) (x:R3):
  zt M x=𝓕⁻ (wu M) x:=by
 have i:(wz:F3) (M • x)=𝓕⁻ (wu 1) (M • x):=by dsimp only[wz];rw[congrFun (SchwartzMap.fourierInv_coe vH) (M • x)];rfl
 rw[zt,i,fIv,fIv];have e:=Measure.integral_comp_smul vl (λ b:R3=>fC ⟪b,M • x⟫_ℝ • wu 1 b) M⁻¹;have d:|((M⁻¹)^Module.finrank O R3)⁻¹|=M^3:=by rw[finrank_euclideanSpace_fin,inv_pow,inv_inv,aOP (pow_pos hM 3)]
 have c:(∫ b:R3,fC ⟪b,M • x⟫_ℝ • wu 1 b) = (M^3)⁻¹ • ∫ a:R3,fC ⟪a,x⟫_ℝ • wu M a:=by
  have h:(M^3)⁻¹*(M^3)=1:=inv_mul_cancel₀ (by positivity)
  calc
   ∫ b:R3,fC ⟪b,M • x⟫_ℝ • wu 1 b
    = (M^3)⁻¹ • (M^3 • ∫ b:R3,fC ⟪b,M • x⟫_ℝ • wu 1 b):=by rw[smul_smul,h,one_smul]
   _=(M^3)⁻¹ • ∫ a:R3,fC ⟪M⁻¹ • a,M • x⟫_ℝ • wu 1 (M⁻¹ • a):=by rw[<- d,<- e]
   _=(M^3)⁻¹ • ∫ a:R3,fC ⟪a,x⟫_ℝ • wu M a:=by
     congr 1;refine iCA (oF λ a=>?_)
     have g:⟪M⁻¹ • a,M • x⟫_ℝ=⟪a,x⟫_ℝ:=by rw[real_inner_smul_left,real_inner_smul_right,<- mAs,inv_mul_cancel₀ hM.ne',oM]
     dsimp only[wu];rw[g,inv_one,one_smul]
 rw[c,Complex.real_smul,<- mAs,<- Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,oM]
lemma zE {M:O} (hM:0<M):
  Integrable (zt M) vl/\∫ x:R3,‖zt M x‖=∫ z:R3,‖(wz:F3) z‖:=by
 refine ⟨((wz.integrable.comp_smul hM.ne').const_mul _),?_⟩;have a:(λ x:R3=>‖zt M x‖)=λ x=>M^3*‖(wz:F3) (M • x)‖:=by ext x;dsimp only[zt];rw[nM,cNR,rN (by positivity)]
 rw[a,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(wz:F3) z‖) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,<- mAs,mul_inv_cancel₀ (by positivity),oM]
lemma ws (f:S3):
  Integrable (λ x:R3=>‖(f:F3) x‖^r65) vl:=by
 have a:Integrable (λ x:R3=>‖(f:F3) x‖+‖(f:F3) x‖^2) vl:=f.integrable.norm.add (f.memLp 2 vl).norm.integrable_sq;refine a.mono' (f.continuous.norm.aM.mA.pow_const _).aM (oF λ x=>?_);rw[rN (rNN (nN _) _)];set r:O:=‖(f:F3) x‖;have c:0≤r:=nN _;rcases le_total r 1 with hle | hge
 ·have b:r^r65≤r:=by
   rcases eq_or_lt_of_le c with hr0 | hpos
   ·rw[<- hr0,rZR (by norm_num)]
   ·exact (Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num)).trans_eq (rP1 r)
  linarith only [b,sN r]
 ·have b:r^r65≤r^2:=
   (Real.rpow_le_rpow_of_exponent_le hge (by norm_num:(6/5:O)≤2)).trans_eq (by rw[show (2:O)=(2:ℕ) by norm_num,rRN])
  linarith only [b,c]
lemma vo {M:O} (hM:0<M):
  (∫⁻ z:R3,eR (‖zt M z‖^r65))^(5/6:O) = eR (M^(1/2:O) *(∫ z:R3,‖(wz:F3) z‖^r65)^(5/6:O)):=by
 have b:Integrable (λ z:R3=>‖(wz:F3) z‖^r65) vl:=ws wz;have a:(λ z:R3=>‖zt M z‖^r65) = λ z=>(M^3)^r65*‖(wz:F3) (M • z)‖^r65:=by ext z;dsimp only[zt];rw[nM,cNR,rN (by positivity),rMp (by positivity) (nN _)]
 have d:Integrable (λ z:R3=>‖zt M z‖^r65) vl:=by rw[a];exact (b.comp_smul hM.ne').const_mul _
 rw[<- eFi d (oF λ _=>rNN (nN _) _),eRp (iN λ _=>rNN (nN _) _) (by norm_num)];congr 1;rw[a,iCM,Measure.integral_comp_smul vl (λ z:R3=>‖(wz:F3) z‖^(6/5:O)) M,finrank_euclideanSpace_fin,aOP (inv_pos.mpr (pow_pos hM 3)),sEM,<- mAs];have c:(M^3)^(6/5:O)*(M^3)⁻¹=M^(3/5:O):=by rw[<- rRN M 3,<- rRM hM.le,<- Real.rpow_neg hM.le,<- Real.rpow_add hM];congr 1;norm_num
 rw[c,rMp (by positivity) (iN λ _=>rNN (nN _) _),<- rRM hM.le];congr 2;norm_num
def zu (M:O) (hM:0<M) (f:S3):S3:=fourierInv (((qu hM).mul_right).toSchwartzMap ((zi M).mul (𝓕 f).smooth'))
lemma vg {M:O} (hM:0<M) (f:S3) (x:R3):
  (zu M hM f:F3) x=𝓕⁻ (λ a=>wu M a*𝓕 (f:F3) a) x:=by
 dsimp only[zu];rw[congrFun (SchwartzMap.fourierInv_coe _) x]
 exact congrFun (congrArg fourierInv (funext λ a=>by
  change wu M a*((𝓕 f:S3):F3) a=wu M a*𝓕 (f:F3) a
  rw[sFC])) x
lemma wD {M:O} (hM:0<M) (f:S3) (a:R3):
  𝓕 (zu M hM f:F3) a=wu M a*𝓕 (f:F3) a:=by
 rw[<- sFC,zu,FourierTransform.fourier_fourierInv_eq];change wu M a*((𝓕 f:S3):F3) a=wu M a*𝓕 (f:F3) a;rw[sFC]
def wv (M:O) (hM:0<M) (f:S3):S3:=f-zu M hM f
lemma wZ {M:O} (hM:0<M) (f:S3) (a:R3):
  𝓕 (wv M hM f:F3) a=((1 - φBump (M⁻¹ • a):O):Cc)*𝓕 (f:F3) a:=by
 rw[<- sFC,wv];change ((SchwartzMap.fourierTransformCLM Cc (f-zu M hM f):S3):F3) a=_;rw[map_sub];change ((𝓕 f:S3):F3) a-((𝓕 (zu M hM f):S3):F3) a=_;rw[sFC,sFC,wD hM f a];dsimp only[wu];push_cast;ring
lemma vD {M:O} (hM:0<M) (f:S3) (x:R3):
  (wv M hM f:F3) x=𝓕⁻ (λ a=>((1 - φBump (M⁻¹ • a):O):Cc)*𝓕 (f:F3) a) x:=by
 have b:(wv M hM f:F3) x=(𝓕⁻ (𝓕 (wv M hM f)):S3) x:=by rw[FourierTransform.fourierInv_fourier_eq]
 rw[b,congrFun (SchwartzMap.fourierInv_coe _) x]
 exact congrFun (congrArg fourierInv (funext λ a=>by
  rw[sFC,wZ hM f a])) x
def wB (M:O):L2 →L[Cc] L2:=wa (wu M) (qz M).aM (wq M)
lemma zU (M:O) (t:O) (f:L2):
  wB M (q0 t f)=q0 t (wB M f):=
 wo _ _ _ t f
def qI (M:O) (x:R3) (a:R3):Cc:=fC (-⟪x,a⟫_ℝ) • wu M a
lemma zH {M:O} (hM:0<M):MemLp (wu M) 2 vl:=(qz M).memLp_of_hasCompactSupport (qu hM)
lemma qR {M:O} (hM:0<M) (x:R3):MemLp (qI M x) 2 vl:=by refine (zH hM).mono ((cfC.comp (cC.inner cId).neg).aM.smul (qz M).aM) (oF λ ξ=>?_);dsimp only[qI];rw[cSmd,nM,q8,oM]
def z8 (M:O) (hM:0<M) (x:R3):L2:=(FT).symm ((qR hM x).toLp (qI M x))
lemma qO (g:L2):‖g‖^2=∫ a:R3,‖(g:F3) a‖^2:=by
 have b:eLpNorm (g:F3) 2 vl=(∫⁻ a:R3,eR (‖(g:F3) a‖^2))^(1/2:O):=by rw[eLpR (by norm_num) (by norm_num)];simp only[ENNReal.toReal_ofNat];congr 1;refine lC λ a=>?_;rw[<- eRN,eRp (nN _),rP2]
 rw[lpN,<- ENNReal.toReal_pow,b,<- eRnc,<- eRM',
  show (1/2:O)*((2:ℕ):O)=1 by norm_num,eR1']
 rw[<- eFi (lpM g).norm.integrable_sq (oF λ _=>sN _),toR (iN λ _=>sN _)]
lemma w0 {g:F3} (hg:MemLp g 2 vl):
  ‖hg.toLp g‖^2=∫ x:R3,‖g x‖^2:=by
 rw[qO];exact iCA (hg.coeFn_toLp.mono λ x hx=>by dsimp only;rw[hx])
lemma zy {M:O} (hM:0<M):Continuous (z8 M hM):=by
 rw[continuous_iff_continuousAt];intro x₀;rw[Metric.continuousAt_iff'];intro ε hε;have e:Integrable (λ a:R3=>4*‖wu M a‖^2) vl:=(zH hM).norm.integrable_sq.const_mul 4
 have d:Tendsto (λ x:R3=>∫ a:R3,‖qI M x a-qI M x₀ a‖^2) (𝓝 x₀) (𝓝 0):=by
  rw[show (0:O)=∫ _ξ:R3,(0:O) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (λ a=>4*‖wu M a‖^2) (oF λ x=>by
    have h:Continuous (λ a=>qI M x a-qI M x₀ a):=((cfC.comp (cC.inner cId).neg).smul (qz M)).sub ((cfC.comp (cC.inner cId).neg).smul (qz M))
    exact (h.norm.pow 2).aM)
   (oF λ x=>oF λ a=>by
    rw[rN (sN _)]
    have i:‖qI M x a-qI M x₀ a‖≤2*‖wu M a‖:=by
     calc
      ‖qI M x a-qI M x₀ a‖
       ≤ ‖qI M x a‖+‖qI M x₀ a‖:=nS _ _
      _=‖wu M a‖+‖wu M a‖:=by dsimp only[qI];simp only[cSmd,nM,q8,oM]
      _=2*‖wu M a‖:=by ring
    nlinarith [nN (qI M x a-qI M x₀ a),nN (wu M a)])
   e (oF λ a=>by
    have h:Continuous (λ x:R3=>‖qI M x a-qI M x₀ a‖^2):=(((cfC.comp (cId.inner cC).neg).smul cC).sub cC).norm.pow 2
    simpa [sub_self] using (h.continuousAt (x:=x₀)).tendsto)
 have g:∀ᶠ x in 𝓝 x₀,∫ a:R3,‖qI M x a-qI M x₀ a‖^2<ε^2:=d.eventually (gt_mem_nhds (sq_pos_of_pos hε));filter_upwards [g] with x hx;rw[dist_eq_norm]
 have c:‖z8 M hM x-z8 M hM x₀‖^2=∫ a:R3,‖qI M x a-qI M x₀ a‖^2:=by
  have b:z8 M hM x-z8 M hM x₀ = (FT).symm ((qR hM x).toLp (qI M x)-(qR hM x₀).toLp (qI M x₀)):=by dsimp only[z8];rw[map_sub]
  rw[b,LinearIsometryEquiv.norm_map,qO];refine iCA ?_;filter_upwards [Lp.coeFn_sub ((qR hM x).toLp _) ((qR hM x₀).toLp _),(qR hM x).coeFn_toLp,(qR hM x₀).coeFn_toLp] with a h1 h2 h3;rw[h1,Pi.sub_apply,h2,h3]
 nlinarith [nN (z8 M hM x-z8 M hM x₀)]
lemma zQ {M:O} (hM:0<M) (f:L2):
  ((wB M f:L2):F3) =ᵐ[vl] λ x=>⟪z8 M hM x,f⟫_ℂ:=by
 set h:L2:=FT f
 have c:Integrable (λ a:R3=>wu M a*(h:F3) a) vl:=by
  have j:=L2.integrable_inner (𝕜:=Cc) ((zH hM).toLp (wu M)) h;refine j.norm.mono' ((qz M).aM.mul (lpM h).aM) ?_;filter_upwards [(zH hM).coeFn_toLp] with a hξ;rw[hξ,RCLike.inner_apply',nM,nM,RCLike.norm_conj,mCm]
 have b:MemLp (λ a:R3=>wu M a*(h:F3) a) 2 vl:=qH (wu M) (qz M).aM (wq M) h;have i:wB M f=(FT).symm (b.toLp (λ a=>wu M a*(h:F3) a)):=rfl;rw[i];refine (ql c b).mono λ x hx=>?_;dsimp only;rw[hx,fIv];have g:⟪z8 M hM x,f⟫_ℂ=⟪(qR hM x).toLp (qI M x),h⟫_ℂ:=by dsimp only[z8,h];rw[<- (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
 rw[g,L2.inner_def];refine iCA ?_;filter_upwards [(qR hM x).coeFn_toLp] with a hξ;rw[hξ,RCLike.inner_apply',qI];have d:sR (wu M a)=wu M a:=cCjR _;have e:sR (fC (-⟪x,a⟫_ℝ):Cc)=(fC ⟪a,x⟫_ℝ:Cc):=by rw[fCa,fCa,<- Complex.exp_conj];congr 1;push_cast;simp only[map_mul,map_neg,cCjR,Complex.conj_I,map_ofNat,real_inner_comm x a];ring
 simp only[cSmd,map_mul,e,d];ring
lemma vt {M:O} (hM:0<M) (w:L2):
  wB (2*M) (wB M w)=wB M w:=by
 dsimp only[wB];rw[qw,qw,LinearIsometryEquiv.apply_symm_apply];congr 1;apply Lp.ext;filter_upwards [qW (wu (2*M)) _ _ _,qW (wu M) _ _ _] with a h1 h2;rw[h1,h2,<- mAs]
 have c:wu (2*M) a*wu M a=wu M a:=by
  by_cases hle:‖M⁻¹ • a‖≤2
  ·have h1':‖(2*M)⁻¹ • a‖≤1:=by
    have b:(2*M)⁻¹ • a=(1/2:O) • (M⁻¹ • a):=by rw[smul_smul,mul_inv];congr 1;ring
    rw[b,norm_smul,rN (by norm_num:(0:O)≤1/2)];linarith
   dsimp only[wu];rw[φBump_eq_one h1',Complex.ofReal_one,oM]
  ·push_neg at hle
   dsimp only[wu];rw[φBump_eq_zero hle.le,cO0,mZ]
 rw[c]
lemma wH (K:F3) (m:F3) (g:S3)
  (hm_int:Integrable m vl) (hKm:∀ z:R3,K z=𝓕⁻ m z) (x:R3):
  ∫ y:R3,K (x-y)*(g:F3) y=𝓕⁻ (λ a=>m a*𝓕 (g:F3) a) x:=by
 rw[fIv]
 have b:Integrable (λ p:R3 × R3 =>
   fC (⟪p.2,x-p.1⟫_ℝ) • (m p.2*(g:F3) p.1)) (vl.prod vl):=by
  have c:Integrable (λ p:R3 × R3=>‖(g:F3) p.1‖*‖m p.2‖) (vl.prod vl):=g.integrable.norm.mul_prod hm_int.norm;refine c.mono' ?_ (oF λ p=>?_)
  ·exact ((cfC.comp ((cSnd.inner (cC.sub cFst)))).aM.smul ((hm_int.aM.comp_snd).mul (g.continuous.aM.comp_fst)))
  ·rw[cSmd,nM,q8,oM,nM,mCm]
 have c:(∫ y:R3,K (x-y)*(g:F3) y) = ∫ y:R3,∫ a:R3,fC (⟪a,x-y⟫_ℝ) • (m a*(g:F3) y):=by refine iCA (oF λ y=>?_);dsimp only;rw[hKm (x-y),fIv,<- integral_mul_const];refine iCA (oF λ a=>?_);dsimp only;simp only[cSmd];ring
 rw[c,integral_integral_swap b];refine iCA (oF λ a=>?_);dsimp only;have e:(fC ⟪a,x⟫_ℝ • (m a*𝓕 (g:F3) a)) = (fC ⟪a,x⟫_ℝ:Cc)*m a*∫ y:R3,fC (-⟪y,a⟫_ℝ) • (g:F3) y:=by rw[Real.fourier_eq];simp only[cSmd];ring
 rw[e,<- iCM];refine iCA (oF λ y=>?_);dsimp only;simp only[cSmd];have d:(fC ⟪a,x-y⟫_ℝ:Cc) = (fC ⟪a,x⟫_ℝ:Cc)*(fC (-⟪y,a⟫_ℝ):Cc):=by rw[fCa,fCa,fCa,<- Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm y a];push_cast;ring
 rw[d];ring
lemma zb {p:O} (hp:1<p) {K h:F3}
  (hK_cont:Continuous K) (hK1:Integrable K vl) (hh_m:Msb h):
  ∫⁻ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p) ≤ eR ((∫ z:R3,‖K z‖)^p)*∫⁻ y:R3,eR (‖h y‖^p):=by
 have a:0<p:=by linarith
 have d:Real.HolderConjugate p (p/(p-1)):=by refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩;field_simp [sub_ne_zero.mpr hp.ne'];ring
 set q:O:=p/(p-1);have e:0<q:=div_pos a (sub_pos.mpr hp)
 have n:∀ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p) ≤ (∫⁻ y:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p))*(∫⁻ z:R3,‖K z‖ₑ)^(p-1):=λ x=>by
  have i:eR ‖∫ y:R3,K (x-y)*h y‖ ≤ ∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/p)*eR ‖h y‖)*(‖K (x-y)‖ₑ^(1/q)):=by rw[eRN];refine (enorm_integral_le_lintegral_enorm _).trans (lM λ y=>?_);rw[enorm_mul,eRN,mul_right_comm];refine mM' (le_of_eq ?_) lR;symm;rw[<- ENNReal.rpow_add_of_nonneg (1/p) (1/q) (by positivity) (by positivity),one_div,one_div,d.inv_add_inv_eq_one,eR1']
  have c:∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/p)*eR ‖h y‖)*(‖K (x-y)‖ₑ^(1/q)) ≤ (∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/p)*eR ‖h y‖)^p)^(1/p) *(∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/q))^q)^(1/q):=eHld vl d ((((hK_cont.comp (cC.sub cId)).enorm.ms.pow_const (1/p)).mul (eM (cM hh_m))).mA) (((hK_cont.comp (cC.sub cId)).enorm.ms.pow_const (1/q)).mA)
  have s:(∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/p)*eR ‖h y‖)^p) = ∫⁻ y:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p):=
   lC λ y=>by rw[eRMp _ _ a.le,<- eRM',one_div_mul_cancel a.ne',eR1',eRp (nN _) a.le]
  have r:(∫⁻ y:R3,(‖K (x-y)‖ₑ^(1/q))^q)=∫⁻ z:R3,‖K z‖ₑ:=by
   have l:=lintegral_sub_left_eq_self (μ:=(vl:Measure R3)) (λ z:R3=>‖K z‖ₑ) x;rw[<- l];exact lC λ y=>by rw[<- eRM',one_div_mul_cancel e.ne',eR1']
  rw[s,r] at c;have k:=eRLP (i.trans c) a.le
  rw[eRp (nN _) a.le,eRMp _ _ a.le,<- eRM',<- eRM',one_div_mul_cancel a.ne',eR1',
   show (1/q)*p=p-1 by dsimp only[q];field_simp [a.ne',sub_ne_zero.mpr hp.ne']] at k
  exact k
 have b:Msb (λ p':R3 × R3=>‖K (p'.1-p'.2)‖ₑ*eR (‖h p'.2‖^p)):=((hK_cont.comp (cFst.sub cSnd)).enorm.ms).mul (eM ((cM (hh_m.comp mSnd)).pow_const p))
 calc
  ∫⁻ x:R3,eR (‖∫ y:R3,K (x-y)*h y‖^p)
   ≤ ∫⁻ x:R3,(∫⁻ y:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p))*(∫⁻ z:R3,‖K z‖ₑ)^(p-1):=lM n
  _=(∫⁻ x:R3,∫⁻ y:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p))*(∫⁻ z:R3,‖K z‖ₑ)^(p-1):=lintegral_mul_const _ b.lintegral_prod_right'
  _=(∫⁻ y:R3,∫⁻ x:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p))*(∫⁻ z:R3,‖K z‖ₑ)^(p-1):=by rw[lSwp b.mA]
  _=((∫⁻ z:R3,‖K z‖ₑ)*∫⁻ y:R3,eR (‖h y‖^p))*(∫⁻ z:R3,‖K z‖ₑ)^(p-1):=by
    congr 1
    have j:∀ y:R3,∫⁻ x:R3,‖K (x-y)‖ₑ*eR (‖h y‖^p) =
      (∫⁻ z:R3,‖K z‖ₑ)*eR (‖h y‖^p):=λ y=>by
     have o:Msb (λ x:R3=>‖K (x-y)‖ₑ):=(hK_cont.comp (cId.sub cC)).enorm.ms
     rw[lintegral_mul_const _ o,lintegral_sub_right_eq_self (λ z=>‖K z‖ₑ) y]
    simp_rw [j]
    have m:(∫⁻ z:R3,‖K z‖ₑ)≠⊤:=by rw[<- ofReal_integral_norm_eq_lintegral_enorm hK1];exact eNt
    exact lCM _ _ m
  _=eR ((∫ z:R3,‖K z‖)^p)*∫⁻ y:R3,eR (‖h y‖^p):=by
    rw[mul_right_comm]
    congr 1
    have g:(∫⁻ z:R3,‖K z‖ₑ)*(∫⁻ z:R3,‖K z‖ₑ)^(p-1)=(∫⁻ z:R3,‖K z‖ₑ)^p:=by
     conv_lhs=>lhs;rw[<- eR1' (∫⁻ z:R3,‖K z‖ₑ)]
     rw[<- ENNReal.rpow_add_of_nonneg 1 (p-1) (by norm_num) (by linarith),show (1:O)+(p-1)=p by ring]
    rw[g,<- ofReal_integral_norm_eq_lintegral_enorm hK1,
     eRp (iN λ _=>nN _) a.le]
lemma qA (g:S3) (j:J3) (a:R3):
  𝓕 (λ y:R3=>fderiv O (g:F3) y (e3 j)) a = ((2*π*a j:O):Cc)*cI*𝓕 (g:F3) a:=by
 let d:S3:=lDo (e3 j) g;have b:(d:F3)=λ y=>fderiv O (g:F3) y (e3 j):=funext λ y=>lDaf (e3 j) g y;have h:=congr_arg (λ f:S3=>f a) (SchwartzMap.fourier_lineDerivOp_eq g (e3 j));have c:Function.HasTemperateGrowth (λ y:R3=>⟪y,e3 j⟫_ℝ):=((innerSL O).flip (e3 j)).hasTemperateGrowth;have e:⟪a,e3 j⟫_ℝ=a j:=by simp[e3,EuclideanSpace.inner_single_right]
 rw[<- b]
 calc
  𝓕 (d:F3) a=(𝓕 d:S3) a:=(congrFun (sFC d) a).symm
  _=((2*π*cI) • (SchwartzMap.smulLeftCLM Cc (λ y:R3=>⟪y,e3 j⟫_ℝ) (𝓕 g))) a:=h
  _=((2*π*a j:O):Cc)*cI*𝓕 (g:F3) a:=by
    simp only[SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply c,
     sFC,e,Complex.real_smul,sEM]
    push_cast;ring
lemma w5 (us:S3):
  ∑ j:J3,∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2 = (2*π)^2*∫ a:R3,‖a‖^2*‖𝓕 (us:F3) a‖^2:=by
 have d:Integrable (λ a:R3=>‖a‖^2*‖𝓕 (us:F3) a‖^2) vl:=z2 us
 have i:∀ j:J3,∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2 = ∫ a:R3,(2*π)^2*(a j)^2*‖𝓕 (us:F3) a‖^2:=λ j=>by
  set b:S3:=lDo (e3 j) us
  have c:∀ y:R3,(b:F3) y=fderiv O (us:F3) y (e3 j):=λ y =>
   lDaf (e3 j) us y
  have n:MemLp (b:F3) 2 vl:=b.memLp 2 vl;have l:MemLp (𝓕 (b:F3)) 2 vl:=by rw[<- sFC b];exact (𝓕 b).memLp 2 vl
  have g:‖(FT) (n.toLp (b:F3))‖^2=‖n.toLp (b:F3)‖^2:=by rw[LinearIsometryEquiv.norm_map]
  have m:(FT) (n.toLp (b:F3))=l.toLp (𝓕 (b:F3)):=by apply Lp.ext;filter_upwards [qv b.integrable n,l.coeFn_toLp] with a h1 h2';rw[h1,h2']
  rw[m,w0 l,w0 n] at g;have h:(∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2)=∫ y:R3,‖(b:F3) y‖^2:=iCA (oF λ y=>by dsimp only;rw[c y]);rw[h,<- g];refine iCA (oF λ a=>?_);dsimp only;have k:(b:F3)=λ y=>fderiv O (us:F3) y (e3 j):=funext c;rw[k,qA us j a,nM,nM,cNI,mO,cNR,rNA,mP,sq_abs];ring
 simp_rw [i]
 have e:∀ j:J3,Integrable (λ a:R3=>(2*π)^2*(a j)^2*‖𝓕 (us:F3) a‖^2) vl:=by
  intro j;have q:Continuous (𝓕 (us:F3)):=by rw[<- sFC us];exact (𝓕 us).continuous
  refine (d.const_mul ((2*π)^2)).mono' ((cC.mul ((EuclideanSpace.proj j).continuous.pow 2)).mul (q.norm.pow 2)).aM (oF λ a=>?_);rw[rN (by positivity)]
  have p:(a j)^2≤‖a‖^2:=by
   have:=pNL a j;rw[rNA] at this
   have:=pLP (abs_nonneg _) this 2;rwa [sq_abs] at this
  calc
   (2*π)^2*(a j)^2*‖𝓕 (us:F3) a‖^2
    ≤ (2*π)^2*‖a‖^2*‖𝓕 (us:F3) a‖^2:=mR (mL p (by positivity)) (sN _)
   _=(2*π)^2*(‖a‖^2*‖𝓕 (us:F3) a‖^2):=by ring
 rw[<- intFS Finset.univ λ j _=>e j,<- iCM];refine iCA (oF λ a=>?_);dsimp only;have o:∑ j:J3,(a j)^2=‖a‖^2:=by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[rNA,sq_abs]
 calc
  ∑ j:J3,(2*π)^2*(a j)^2*‖𝓕 (us:F3) a‖^2
   = (2*π)^2*(∑ j:J3,(a j)^2)*‖𝓕 (us:F3) a‖^2:=by rw[fMS,Finset.sum_mul]
  _=(2*π)^2*(‖a‖^2*‖𝓕 (us:F3) a‖^2):=by rw[o];ring
lemma qD (us:S3):
  (∑ j:J3,∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2≤2*energy (us:F3)) /\
  (∫ y:R3,‖(us:F3) y‖^6≤6*energy (us:F3)):=by
 have a:∀ j:J3,Integrable (λ x:R3=>‖fderiv O (us:F3) x (e3 j)‖^2) vl:=wY us;have c:Integrable (λ x:R3=>‖(us:F3) x‖^6) vl:=wf us (by norm_num)
 have b:Integrable (λ y:R3 =>
   (1/2:O)*(∑ j:J3,‖fderiv O (us:F3) y (e3 j)‖^2)+r6*‖(us:F3) y‖^6) vl:=
  ((iFS Finset.univ λ j _=>a j).const_mul _).add (c.const_mul _)
 have d:∀ j:J3,e3 j=eSg j (1:O):=λ _=>rfl;refine ⟨?_,?_⟩
 ·rw[<- intFS Finset.univ λ j _=>a j,energy,<- iCM]
  refine iMo (iFS Finset.univ λ j _=>a j) (b.const_mul 2) λ y=>?_;have g:0≤‖(us:F3) y‖^6:=pNN (nN _) 6;simp_rw [d];linarith
 ·rw[energy,<- iCM]
  refine iMo c (b.const_mul 6) λ y=>?_;have e:0≤∑ j:J3,‖fderiv O (us:F3) y (eSg j (1:O))‖^2:=fSN λ _ _=>sN _;linarith
lemma vn {M:O} (hM:0<M) (us:S3)
  {E:O} (hE:0<E) (huE:energy (us:F3)≤(6/5)*E):
  (∫ x:R3,‖(wv M hM us:F3) x‖^2*‖(us:F3) x‖^3)^2 ≤ (120*(1+∫ z:R3,‖(wz:F3) z‖)^3*E^2)*M⁻¹:=by
 set g:O:=1+∫ z:R3,‖(wz:F3) z‖
 have V:1≤g:=by
  have:0≤∫ z:R3,‖(wz:F3) z‖:=iN λ _=>nN _
  dsimp only[g];linarith
 have j:0<g:=by linarith
 set f:F3:=(wv M hM us:F3)
 have h0:∫ x:R3,‖f x‖^2≤M⁻¹^2*(3*E):=by
  have t:MemLp f 2 vl:=(wv M hM us).memLp 2 vl;have o:MemLp (𝓕 f) 2 vl:=by rw[<- sFC (wv M hM us)];exact (𝓕 (wv M hM us)).memLp 2 vl
  have r:‖(FT) (t.toLp f)‖^2=‖t.toLp f‖^2:=by rw[LinearIsometryEquiv.norm_map]
  have U:(FT) (t.toLp f)=o.toLp (𝓕 f):=by apply Lp.ext;filter_upwards [qv (wv M hM us).integrable t,o.coeFn_toLp] with a B h2;rw[B,h2]
  rw[U,w0 o,w0 t] at r
  have m:Integrable (λ a:R3=>‖a‖^2*‖𝓕 (us:F3) a‖^2) vl:=by
   set k:S3:=𝓕 us;have h3:𝓕 (us:F3)=(k:F3):=(sFC us).symm;rw[h3];obtain ⟨C,hC⟩:=k.decay' 2 0;refine (k.integrable.norm.const_mul (max C 0)).mono' ((cN.pow 2).mul (k.continuous.norm.pow 2)).aM (oF λ a=>?_);rw[rN (by positivity)];have B:=hC a;rw[nIF0] at B
   calc
    ‖a‖^2*‖(k:F3) a‖^2=(‖a‖^2*‖(k:F3) a‖)*‖(k:F3) a‖:=by ring
    _ ≤ max C 0*‖(k:F3) a‖:=mR (B.trans (lML _ _)) (nN _)
  have Y:∀ a:R3,‖𝓕 f a‖^2≤M⁻¹^2*(‖a‖^2*‖𝓕 (us:F3) a‖^2):=λ a=>by
   dsimp only[f];rw[wZ hM us a,nM,cNR,mP]
   by_cases s:‖a‖≤M
   ·have B:‖M⁻¹ • a‖≤1:=by
     rw[norm_smul,rN (inv_nonneg.mpr hM.le),inv_mul_eq_div,div_le_one hM];exact s
    rw[φBump_eq_one B,sub_self,nZ,zero_pow (by norm_num),zero_mul];positivity
   ·push_neg at s
    have T:‖1 - φBump (M⁻¹ • a)‖≤1:=by rw[rN (by linarith [φBump_le_one (M⁻¹ • a)])];linarith [φBump_nonneg (M⁻¹ • a)]
    have S:(1:O)≤M⁻¹*‖a‖:=by rw[inv_mul_eq_div,one_le_div hM];exact s.le
    have X:‖1 - φBump (M⁻¹ • a)‖^2≤M⁻¹^2*‖a‖^2:=by
     have:‖1 - φBump (M⁻¹ • a)‖≤M⁻¹*‖a‖:=T.trans S
     have:=pLP (nN _) this 2
     rwa [mP] at this
    calc
     ‖1 - φBump (M⁻¹ • a)‖^2*‖𝓕 (us:F3) a‖^2
      ≤ (M⁻¹^2*‖a‖^2)*‖𝓕 (us:F3) a‖^2:=mR X (sN _)
     _=M⁻¹^2*(‖a‖^2*‖𝓕 (us:F3) a‖^2):=by ring
  have q:∫ a:R3,‖a‖^2*‖𝓕 (us:F3) a‖^2≤3*E:=by
   have h6:=w5 us;have h8:=(qD us).1;have h5:(1:O)≤(2*π)^2:=by have:=Real.pi_gt_three;nlinarith
   have h7:0≤∫ a:R3,‖a‖^2*‖𝓕 (us:F3) a‖^2:=iN λ _=>by positivity
   nlinarith
  calc
   ∫ x:R3,‖f x‖^2
    = ∫ a:R3,‖𝓕 f a‖^2:=r.symm
   _ ≤ ∫ a:R3,M⁻¹^2*(‖a‖^2*‖𝓕 (us:F3) a‖^2):=iMo o.norm.integrable_sq (m.const_mul _) Y
   _=M⁻¹^2*∫ a:R3,‖a‖^2*‖𝓕 (us:F3) a‖^2:=iCM _ _
   _ ≤ M⁻¹^2*(3*E):=mL q (sN _)
 have K:∫ x:R3,‖(us:F3) x‖^6≤8*E:=by
  have:=(qD us).2;linarith
 have v:(∫⁻ x:R3,eR (‖f x‖^6))^r6 ≤ eR (g*(8*E)^r6):=by
  have J:∀ x:R3,(zu M hM us:F3) x=∫ y:R3,zt M (x-y)*(us:F3) y:=λ x=>by rw[vg hM us x];exact (wH (zt M) (wu M) us ((qz M).iHCS (qu hM)) (wn hM) x).symm
  have A:Continuous (zt M):=cC.mul (wz.continuous.comp (continuous_const_smul _));have hY:=zb (p:=6) (by norm_num) A (zE hM).1 us.continuous.ms;rw[(zE hM).2] at hY;have d:Integrable (λ x:R3=>‖(us:F3) x‖^6) vl:=wf us (by norm_num);have b:∫⁻ x:R3,eR (‖(us:F3) x‖^6)≤eR (8*E):=by rw[<- eFi d (oF λ _=>pNN (nN _) 6)];exact eRl K
  have P:(∫⁻ x:R3,eR (‖(zu M hM us:F3) x‖^6))^r6 ≤ eR ((∫ z:R3,‖(wz:F3) z‖)*(8*E)^r6):=by
   have i:(λ x:R3=>eR (‖(zu M hM us:F3) x‖^6)) = λ x=>eR (‖∫ y:R3,zt M (x-y)*(us:F3) y‖^(6:O)):=by
    ext x;rw[J x,show (6:O)=(6:ℕ) by norm_num,rRN]
   rw[i]
   have B:∫⁻ x:R3,eR (‖∫ y:R3,zt M (x-y)*(us:F3) y‖^(6:O)) ≤ eR ((∫ z:R3,‖(wz:F3) z‖)^(6:O))*eR (8*E):=by
    refine hY.trans (mM' lR ?_)
    have H:(λ y:R3=>eR (‖(us:F3) y‖^(6:O))) = λ y=>eR (‖(us:F3) y‖^6):=by
     ext y;rw[show (6:O)=(6:ℕ) by norm_num,rRN]
    rw[H];exact b
   refine (eRLP B).trans_eq ?_
   rw[eRMp _ _,eRp (rNN (iN λ _=>nN _) _) (by norm_num),<- rRM (iN λ _=>nN _),
    show (6:O)*(1/6:O)=1 by norm_num,rP1,
    eRp,
    <- eRm (iN λ _=>nN _)]
  have L:(∫⁻ x:R3,eR (‖f x‖^6))^r6 ≤ (∫⁻ x:R3,eR (‖(us:F3) x‖^6))^r6 +(∫⁻ x:R3,eR (‖(zu M hM us:F3) x‖^6))^r6:=wR us.continuous.ms (zu M hM us).continuous.ms (λ x=>nS _ _)
  calc
   (∫⁻ x:R3,eR (‖f x‖^6))^r6
    ≤ (eR (8*E))^r6 +
      eR ((∫ z:R3,‖(wz:F3) z‖)*(8*E)^r6):=
     L.trans (add_le_add (eRLP b) P)
   _=eR (g*(8*E)^r6):=by
     rw[eRp,
      <- eRa (by positivity) (mN (iN λ _=>nN _) (by positivity))]
     congr 1;dsimp only[g];ring
 have n:(2:O).HolderConjugate 2:=by constructor <;> norm_num
 have c:Msb (λ x:R3=>‖f x‖):=(wv M hM us).continuous.norm.ms;have h:Msb (λ x:R3=>‖(us:F3) x‖):=us.continuous.norm.ms
 have R:∫⁻ x:R3,eR (‖f x‖^2*‖(us:F3) x‖^3) ≤ (∫⁻ x:R3,eR (‖f x‖^4))^(1/2:O) *(∫⁻ x:R3,eR (‖(us:F3) x‖^6))^(1/2:O):=by
  have i:(λ x:R3=>eR (‖f x‖^2*‖(us:F3) x‖^3)) = λ x=>eR (‖f x‖^2)*eR (‖(us:F3) x‖^3):=by ext x;exact eRm (sN _)
  rw[i];refine (eHld vl n (eM (c.pow_const 2)).mA (eM (h.pow_const 3)).mA).trans_eq ?_;congr 1
  ·congr 1;refine lC λ x=>?_
   rw[eRp (sN _),rP2,<- pow_mul]
  ·congr 1;refine lC λ x=>?_
   rw[eRp (pNN (nN _) 3) (by norm_num),rP2,<- pow_mul]
 have Q:∫⁻ x:R3,eR (‖f x‖^4) ≤ (∫⁻ x:R3,eR (‖f x‖^2))^(1/2:O) *(∫⁻ x:R3,eR (‖f x‖^6))^(1/2:O):=by
  have i:(λ x:R3=>eR (‖f x‖^4)) = λ x=>eR ‖f x‖*eR (‖f x‖^3):=by ext x;rw[<- eRm (nN _)];congr 1;ring
  rw[i];refine (eHld vl n (eM c).mA (eM (c.pow_const 3)).mA).trans_eq ?_;congr 1
  ·congr 1;refine lC λ x=>?_
   rw[eRp (nN _),rP2]
  ·congr 1;refine lC λ x=>?_
   rw[eRp (pNN (nN _) 3) (by norm_num),rP2,<- pow_mul]
 have w:∫⁻ x:R3,eR (‖f x‖^2)≤eR (M⁻¹^2*(3*E)):=by rw[<- eFi ((wv M hM us).memLp 2 vl).norm.integrable_sq (oF λ _=>sN _)];exact eRl h0
 have u:∫⁻ x:R3,eR (‖f x‖^6)≤eR (g^6*(8*E)):=by
  have D:=eRLP v (by norm_num:(0:O)≤6)
  rw[<- eRM',show (1/6:O)*6=1 by norm_num,eR1',eRp,rMp j.le (by positivity),<- rRM (by positivity),
   show (1/6:O)*6=1 by norm_num,rP1,
   show (6:O)=(6:ℕ) by norm_num,rRN] at D
  exact D
 have d:Integrable (λ x:R3=>‖(us:F3) x‖^6) vl:=wf us (by norm_num);have b:∫⁻ x:R3,eR (‖(us:F3) x‖^6)≤eR (8*E):=by rw[<- eFi d (oF λ _=>pNN (nN _) 6)];exact eRl K
 have e:(∫⁻ x:R3,eR (‖f x‖^2*‖(us:F3) x‖^3))^(2:O) ≤ eR ((120*g^3*E^2)*M⁻¹):=by
  have B:=eRLP R (by norm_num:(0:O)≤2)
  rw[eRMp _ _,<- eRM',<- eRM',
   show (1/2:O)*2=1 by norm_num,eR1',eR1'] at B
  calc
   (∫⁻ x:R3,eR (‖f x‖^2*‖(us:F3) x‖^3))^(2:O)
    ≤ (∫⁻ x:R3,eR (‖f x‖^4))*(∫⁻ x:R3,eR (‖(us:F3) x‖^6)):=B
   _ ≤ ((∫⁻ x:R3,eR (‖f x‖^2))^(1/2:O) *
      (∫⁻ x:R3,eR (‖f x‖^6))^(1/2:O))*eR (8*E):=
     mM' Q b
   _ ≤ ((eR (M⁻¹^2*(3*E)))^(1/2:O) *
      (eR (g^6*(8*E)))^(1/2:O))*eR (8*E):=
     mM' (mM' (eRLP w)
      (eRLP u)) lR
   _=eR (((M⁻¹^2*(3*E))^(1/2:O)*(g^6*(8*E))^(1/2:O))*(8*E)):=by
     rw[eRp,
      eRp,
      <- eRm,<- eRm]
   _ ≤ eR ((120*g^3*E^2)*M⁻¹):=by
     refine eRl ?_
     have Z:(M⁻¹^2*(3*E))^(1/2:O)=M⁻¹*(3*E)^(1/2:O):=by
      rw[rMp (sN _) (by positivity),<- rRN M⁻¹ 2,
       <- rRM (inv_nonneg.mpr hM.le),show ((2:ℕ):O)*(1/2:O)=1 by norm_num,rP1]
     have W:(g^6*(8*E))^(1/2:O)=g^3*(8*E)^(1/2:O):=by
      rw[rMp,<- rRN g 6,
       <- rRM j.le,show ((6:ℕ):O)*(1/2:O)=(3:ℕ) by norm_num,rRN]
     have G:(3*E)^(1/2:O)*(8*E)^(1/2:O)≤5*E:=by
      rw[<- rMp]
      have s:(3*E)*(8*E)≤(5*E)^2:=by nlinarith
      calc
       ((3*E)*(8*E))^(1/2:O)≤((5*E)^2)^(1/2:O):=rLP (by positivity) s (by norm_num)
       _=5*E:=by
         rw[<- rRN (5*E) 2,<- rRM (by positivity),
          show ((2:ℕ):O)*(1/2:O)=1 by norm_num,rP1]
     rw[Z,W];have N:(M⁻¹*(3*E)^(1/2:O)*(g^3*(8*E)^(1/2:O)))*(8*E) = ((3*E)^(1/2:O)*(8*E)^(1/2:O))*(8*g^3*E*M⁻¹):=by ring
     rw[N]
     calc
      ((3*E)^(1/2:O)*(8*E)^(1/2:O))*(8*g^3*E*M⁻¹)
       ≤ (5*E)*(8*g^3*E*M⁻¹):=mR G (by positivity)
      _ ≤ (120*g^3*E^2)*M⁻¹:=by
        have:0≤g^3*E^2*M⁻¹:=by positivity
        nlinarith
 have l:Integrable (λ x:R3=>‖f x‖^2*‖(us:F3) x‖^3) vl:=by
  refine ⟨((c.pow_const 2).mul (h.pow_const 3)).aM,?_⟩;rw[hasFiniteIntegral_iff_enorm]
  have H:(∫⁻ x:R3,‖‖f x‖^2*‖(us:F3) x‖^3‖ₑ) = ∫⁻ x:R3,eR (‖f x‖^2*‖(us:F3) x‖^3):=
   lC λ x=>by rw[<- eRN,rN (by positivity)]
  rw[H];have F:=eRLP e (by norm_num:(0:O)≤1/2);rw[<- eRM',show (2:O)*(1/2:O)=1 by norm_num,eR1'] at F
  exact F.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNt)
 rw[<- eFi l (oF λ _=>by positivity),eRp (iN λ _=>by positivity),rP2] at e;exact (eRle (by positivity)).mp e
lemma zB {C_H:O} (hCH:0<C_H)
  (hHom:vz C_H)
  {a b:O} (hab:a≤b) (F:O->F3)
  (hF_2:∀ s∈Icc a b,MemLp (F s) 2 vl)
  (hF_int:IgO (λ s:O=>q0 (-s) (q7 (F s))) (Icc a b) vl)
  (hF_65:∀ s∈Icc a b,Integrable (λ x:R3=>‖F s x‖^r65) vl)
  (hF_65_int:IgO (λ s:O=>(∫ x:R3,‖F s x‖^r65)^r53) (Icc a b) vl):
  ‖∫ s in Icc a b,q0 (-s) (q7 (F s))‖^2 ≤ C_H*∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53:=by
 set W:L2:=∫ s in Icc a b,q0 (-s) (q7 (F s));set B:O:=∫ s in Icc a b,(∫ x:R3,‖F s x‖^r65)^r53
 have u:0≤B:=sIN mIcc λ _ _ =>
  rNN (iN λ _=>rNN (nN _) _) _
 have J:∀ R:O,0<R->‖wB R W‖^2≤C_H*B:=by
  intro R hR;set d:L2:=wB R W;have z:0<2*R:=by linarith
  set j:O->F3:=λ t x=>⟪z8 (2*R) z x,q0 t d⟫_ℂ;have g:Msb (uncurry j):=(((zy z).comp cSnd).inner ((wy d).comp cFst)).ms
  have h:∀ t∈Icc a b,((q0 t d:L2):F3) =ᵐ[vl] j t:=λ t _=>by
   have o:=zQ z (q0 t d);have h2:wB (2*R) (q0 t d)=q0 t d:=by rw[zU];dsimp only[d];rw[vt hR]
   rwa [h2] at o
  have V:=hHom a b hab d j g h
  have S:‖d‖^2≤‖⟪d,W⟫_ℂ‖:=by
   set e:L2:=FT W;have H:⟪d,W⟫_ℂ=∫ c:R3,((φBump (R⁻¹ • c):O):Cc)*((‖(e:F3) c‖^2:O):Cc):=by dsimp only[d,wB];rw[qw,<- (FT).inner_map_map,LinearIsometryEquiv.apply_symm_apply,L2.inner_def];refine iCA ?_;filter_upwards [qW (wu R) (qz R).aM (wq R) e] with c hξ;rw[hξ,RCLike.inner_apply',map_mul,wu,cCjR];change (φBump (R⁻¹ • c):Cc)*sR ((e:F3) c)*(e:F3) c=_;rw[mAs,mCm (sR _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
   have y:‖d‖^2=∫ c:R3,(φBump (R⁻¹ • c))^2*‖(e:F3) c‖^2:=by dsimp only[d,wB];rw[qw,LinearIsometryEquiv.norm_map,qO];refine iCA ?_;filter_upwards [qW (wu R) (qz R).aM (wq R) e] with c hξ;rw[hξ,nM,mP,wu,cNR,rN (φBump_nonneg _)]
   have i:Integrable (λ c:R3=>φBump (R⁻¹ • c)*‖(e:F3) c‖^2) vl:=by refine (lpM e).norm.integrable_sq.mono' ((zDφBump.continuous.comp (continuous_const_smul _)).aM.mul (lpM e).norm.integrable_sq.aM) (oF λ c=>?_);rw[rN (mN (φBump_nonneg _) (sN _))];exact mL1L (sN _) (φBump_le_one _)
   have C:Integrable (λ c:R3=>(φBump (R⁻¹ • c))^2*‖(e:F3) c‖^2) vl:=by
    refine i.mono' (((zDφBump.continuous.comp (continuous_const_smul _)).pow 2).aM.mul (lpM e).norm.integrable_sq.aM) (oF λ c=>?_);rw[rN (mN (sN _) (sN _))];have X:=φBump_nonneg (R⁻¹ • c);have o:=φBump_le_one (R⁻¹ • c);have l:(φBump (R⁻¹ • c))^2≤φBump (R⁻¹ • c):=by nlinarith
    exact mR l (sN _)
   have Y:(⟪d,W⟫_ℂ).re=∫ c:R3,φBump (R⁻¹ • c)*‖(e:F3) c‖^2:=by
    rw[H];have L:(λ c:R3=>((φBump (R⁻¹ • c):O):Cc)*((‖(e:F3) c‖^2:O):Cc)) = λ c=>((φBump (R⁻¹ • c)*‖(e:F3) c‖^2:O):Cc):=by ext c;push_cast;rfl
    have Z:=cORL.integral_comp_comm i;rw[L];change (∫ c:R3,cORL (φBump (R⁻¹ • c)*‖(e:F3) c‖^2)).re=_;rw[Z];exact Complex.ofReal_re _
   calc
    ‖d‖^2=∫ c:R3,(φBump (R⁻¹ • c))^2*‖(e:F3) c‖^2:=y
    _ ≤ ∫ c:R3,φBump (R⁻¹ • c)*‖(e:F3) c‖^2:=
      iMo C i λ c=>by
       have X:=φBump_nonneg (R⁻¹ • c);have o:=φBump_le_one (R⁻¹ • c)
       have l:(φBump (R⁻¹ • c))^2≤φBump (R⁻¹ • c):=by nlinarith
       exact mR l (sN _)
    _=(⟪d,W⟫_ℂ).re:=Y.symm
    _ ≤ ‖⟪d,W⟫_ℂ‖:=Complex.re_le_norm _
  have K:eR ‖⟪d,W⟫_ℂ‖≤eR (C_H*‖d‖^2)^(1/2:O)*eR B^(1/2:O):=by
   have G:⟪d,W⟫_ℂ=∫ s in Icc a b,⟪q0 s d,q7 (F s)⟫_ℂ:=by
    have o:=(innerSL Cc d).integral_comp_comm hF_int;change innerSL Cc d W=_;rw[<- o];refine sICF mIcc λ s _=>?_;exact (qQ s d (q7 (F s))).symm
   have m:‖⟪d,W⟫_ℂ‖≤∫ s in Icc a b,‖⟪q0 s d,q7 (F s)⟫_ℂ‖:=by rw[G];exact nIL _
   have p:IgO (λ s:O=>‖⟪q0 s d,q7 (F s)⟫_ℂ‖) (Icc a b) vl:=by
    have o:IgO (λ s:O=>⟪d,q0 (-s) (q7 (F s))⟫_ℂ) (Icc a b) vl:=(innerSL Cc d).integrable_comp hF_int;exact IntegrableOn.congr_fun o.norm (λ s _=>by rw[qQ]) mIcc
   have A:∀ s∈Icc a b,eR ‖⟪q0 s d,q7 (F s)⟫_ℂ‖ ≤ (∫⁻ x:R3,eR (‖j s x‖^6))^r6 *(∫⁻ x:R3,eR (‖F s x‖^r65))^(5/6:O):=λ s hs=>by
    have r:((q7 (F s):L2):F3) =ᵐ[vl] F s:=by dsimp only[q7];rw[dif_pos (hF_2 s hs)];exact (hF_2 s hs).coeFn_toLp
    have U:‖⟪q0 s d,q7 (F s)⟫_ℂ‖≤∫ x:R3,‖j s x‖*‖F s x‖:=by rw[L2.inner_def];refine (nIL _).trans_eq (iCA ?_);filter_upwards [h s hs,r] with x ha hb;rw[ha,hb,RCLike.inner_apply',nM,RCLike.norm_conj,mCm]
    have v:Integrable (λ x:R3=>‖j s x‖*‖F s x‖) vl:=by
     have o:=(L2.integrable_inner (𝕜:=Cc) (q0 s d) (q7 (F s))).norm;refine o.congr ?_;filter_upwards [h s hs,r] with x ha hb;rw[ha,hb,RCLike.inner_apply',nM,RCLike.norm_conj,mCm]
    have E:(6:O).HolderConjugate (6/5:O):=by constructor <;> norm_num
    calc
     eR ‖⟪q0 s d,q7 (F s)⟫_ℂ‖
      ≤ eR (∫ x:R3,‖j s x‖*‖F s x‖):=eRl U
     _=∫⁻ x:R3,eR ‖j s x‖*eR ‖F s x‖:=by
       rw[eFi v (oF λ _=>by positivity)]
       exact lC λ x=>eRm (nN _)
     _ ≤ (∫⁻ x:R3,eR ‖j s x‖^(6:O))^(1/(6:O)) *
       (∫⁻ x:R3,eR ‖F s x‖^r65)^(1/r65):=
       eHld vl E
        (eOR.ms.comp
         ((zy z).inner cC).norm.ms).mA
        (eOR.ms.comp_aemeasurable (hF_2 s hs).aM.norm.mA)
     _=(∫⁻ x:R3,eR (‖j s x‖^6))^r6 *
       (∫⁻ x:R3,eR (‖F s x‖^r65))^(5/6:O):=by
       congr 1
       ·congr 1;refine lC λ x=>?_
        rw[eRp (nN _),
         show (6:O)=(6:ℕ) by norm_num,rRN]
       ·rw[show (1:O)/(6/5:O)=5/6 by norm_num]
        congr 1;refine lC λ x=>?_
        rw[eRp (nN _)]
   have w:(2:O).HolderConjugate 2:=by constructor <;> norm_num
   have P:Msb (λ s:O=>(∫⁻ x:R3,eR (‖j s x‖^6))^r6):=((eM ((cM g).pow_const 6)).lintegral_prod_right').pow_const _
   have Q:AEMeasurable (λ s:O=>(∫⁻ x:R3,eR (‖F s x‖^r65))^(5/6:O)) (vl.restrict (Icc a b)):=by
    have h4:(λ s:O=>(∫⁻ x:R3,eR (‖F s x‖^(6/5:O)))^(5/6:O)) =ᵐ[vl.restrict (Icc a b)] λ s=>eR ((∫ x:R3,‖F s x‖^(6/5:O))^(5/3:O))^(1/2:O):=by filter_upwards [aRM mIcc] with s hs;rw[<- eFi (hF_65 s hs) (oF λ _=>rNN (nN _) _),eRp (iN λ _=>rNN (nN _) _) (by norm_num),eRp (rNN (iN λ _=>rNN (nN _) _) _) (by norm_num),<- rRM (iN λ _=>rNN (nN _) _)];congr 2;norm_num
    exact ((hF_65_int.aM.mA.ennreal_ofReal).pow_const (1/2:O)).congr h4.symm
   calc
    eR ‖⟪d,W⟫_ℂ‖
     ≤ eR (∫ s in Icc a b,‖⟪q0 s d,q7 (F s)⟫_ℂ‖):=eRl m
    _=∫⁻ s in Icc a b,eR ‖⟪q0 s d,q7 (F s)⟫_ℂ‖:=eFi p (oF λ _=>nN _)
    _ ≤ ∫⁻ s in Icc a b,(∫⁻ x:R3,eR (‖j s x‖^6))^r6 *
       (∫⁻ x:R3,eR (‖F s x‖^r65))^(5/6:O):=
      sLM mIcc A
    _ ≤ (∫⁻ s in Icc a b,((∫⁻ x:R3,eR (‖j s x‖^6))^r6)^(2:O))^(1/2:O) *
      (∫⁻ s in Icc a b,((∫⁻ x:R3,eR (‖F s x‖^r65))^(5/6:O))^(2:O))^(1/2:O):=
      eHld (vl.restrict (Icc a b)) w P.mA Q
    _=(∫⁻ s in Icc a b,(∫⁻ x:R3,eR (‖j s x‖^6))^r3)^(1/2:O) *
      (eR B)^(1/2:O):=by
      congr 1
      ·congr 1;refine lC λ s=>?_
       rw[<- eRM'];congr 1;norm_num
      ·congr 1
       rw[eFi hF_65_int
        (oF λ _=>rNN (iN λ _=>rNN (nN _) _) _)]
       refine sLMn mIcc λ s hs=>?_
       rw[<- eRM',show (5/6:O)*2=5/3 by norm_num,
        <- eFi (hF_65 s hs) (oF λ _=>rNN (nN _) _),
        eRp (iN λ _=>rNN (nN _) _) (by norm_num)]
    _ ≤ eR (C_H*‖d‖^2)^(1/2:O)*eR B^(1/2:O):=mM' (eRLP V) lR
  have k:‖⟪d,W⟫_ℂ‖≤(C_H*‖d‖^2)^(1/2:O)*B^(1/2:O):=by rw[eRp,eRp u (by norm_num),<- eRm] at K;exact (eRle (by positivity)).mp K
  have l:(‖d‖^2)^2≤C_H*‖d‖^2*B:=by
   have o:‖d‖^2≤(C_H*‖d‖^2)^(1/2:O)*B^(1/2:O):=S.trans k;have h2:=pLP (sN _) o 2;refine h2.trans_eq ?_
   rw[mP,<- rRN ((C_H*‖d‖^2)^(1/2:O)) 2,<- rRM (by positivity),<- rRN (B^(1/2:O)) 2,<- rRM u,
    show (1/2:O)*((2:ℕ):O)=1 by norm_num,rP1,rP1]
  by_cases X:‖d‖=0
  ·rw[X,zero_pow (by norm_num)];positivity
  ·have h6:0<‖d‖^2:=sq_pos_of_ne_zero X
   nlinarith
 set e:L2:=FT W
 have T:Tendsto (λ n:ℕ=>‖wB ((n:O)+1) W‖^2) atTop (𝓝 (‖W‖^2)):=by
  have D:∀ n:ℕ,‖wB ((n:O)+1) W‖^2 = ∫ c:R3,(φBump (((n:O)+1)⁻¹ • c))^2*‖(e:F3) c‖^2:=λ n=>by dsimp only[wB];rw[qw,LinearIsometryEquiv.norm_map,qO];refine iCA ?_;filter_upwards [qW (wu ((n:O)+1)) (qz _).aM (wq _) e] with c hξ;rw[hξ,nM,mP,wu,cNR,rN (φBump_nonneg _)]
  have q:‖W‖^2=∫ c:R3,‖(e:F3) c‖^2:=by rw[<- (FT).norm_map W,qO]
  simp_rw [D];rw[q]
  refine tDOM (λ c=>‖(e:F3) c‖^2) (λ n=>(((zDφBump.continuous.comp (continuous_const_smul _)).pow 2).aM.mul (lpM e).norm.integrable_sq.aM)) (lpM e).norm.integrable_sq (λ n=>oF λ c=>by
    rw[rN (mN (sN _) (sN _))];have X:=φBump_nonneg (((n:O)+1)⁻¹ • c);have o:=φBump_le_one (((n:O)+1)⁻¹ • c);have l:(φBump (((n:O)+1)⁻¹ • c))^2≤1:=by nlinarith
    exact mL1L (sN _) l)
   (oF λ c=>by
    refine tendsto_const_nhds.congr' ?_;obtain ⟨N,hN⟩:=exists_nat_gt ‖c‖;filter_upwards [eventually_ge_atTop N] with n hn;have M:(0:O)<(n:O)+1:=by positivity
    have h3:‖((n:O)+1)⁻¹ • c‖≤1:=by
     rw[norm_smul,rN (inv_nonneg.mpr M.le),inv_mul_eq_div,div_le_one M]
     have:(N:O)≤(n:O):=Nat.cast_le.mpr hn
     linarith
    rw[φBump_eq_one h3,one_pow,oM])
 exact le_of_tendsto T (oF λ n=>J ((n:O)+1) (by positivity))
lemma we
  {v:F3} {dv:J3->F3} {Fv:F3}
  (hFv_smooth:ContDiff O wI Fv) (hFv_int:Integrable Fv vl)
  (hFv_dint:∀ j:J3,Integrable (λ a:R3=>((2*π*a j:O):Cc)*cI*Fv a) vl)
  (hv_eq:∀ x:R3,v x=𝓕⁻ Fv x)
  (hdv_eq:∀ (j:J3) (x:R3),dv j x=𝓕⁻ (λ a=>((2*π*a j:O):Cc)*cI*Fv a) x):
  (∫⁻ x:R3,eR (‖v x‖^10))^rT ≤ eR ((20/3:O)*(∫ z:R3,‖(wz:F3) z‖)) *∑ j:J3,(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O):=by
 set H:O:=∫ z:R3,‖(wz:F3) z‖;have k:0≤H:=iN λ _=>nN _
 set b:ℕ->S3:=λ m =>
  fourierInv (((qu (by positivity:(0:O)<(2:O)^m)).mul_right).toSchwartzMap ((zi ((2:O)^m)).mul hFv_smooth))
 have r:∀ (m:ℕ) (x:R3),(b m:F3) x=𝓕⁻ (λ a=>wu ((2:O)^m) a*Fv a) x:=λ m x=>by dsimp only[b];rw[congrFun (SchwartzMap.fourierInv_coe _) x];rfl
 have B:∀ x:R3,Tendsto (λ m:ℕ=>eR (‖(b m:F3) x‖^10)) atTop (𝓝 (eR (‖v x‖^10))):=λ x=>by
  have g:Tendsto (λ m:ℕ=>(b m:F3) x) atTop (𝓝 (v x)):=by
   simp_rw [r,fIv];rw[hv_eq x,fIv]
   refine tDOM (λ a=>‖Fv a‖) (λ m=>((cfC.comp (cId.inner cC)).aM.smul ((qz _).aM.mul hFv_smooth.continuous.aM))) hFv_int.norm (λ m=>oF λ a=>by
     rw[cSmd,nM,q8,oM,nM]
     exact mL1L (nN _) (wq _ a))
    (oF λ a=>by
     refine tendsto_const_nhds.congr' ?_;obtain ⟨M0,hM0⟩:=exists_nat_gt ‖a‖;filter_upwards [eventually_ge_atTop M0] with m hm;have S:(0:O)<(2:O)^m:=by positivity
     have F:‖((2:O)^m)⁻¹ • a‖≤1:=by
      rw[norm_smul,rN (inv_nonneg.mpr S.le),inv_mul_eq_div,div_le_one S];have h1':(M0:O)≤(m:O):=Nat.cast_le.mpr hm
      have h2':(m:O)≤(2:O)^m:=by
       have:=Nat.lt_two_pow_self (n:=m);exact_mod_cast this.le
      linarith
     dsimp only[wu];rw[φBump_eq_one F,Complex.ofReal_one,oM])
  exact (eOR.comp (cN.pow 10)).continuousAt.tendsto.comp g
 have i:∀ (m:ℕ) (j:J3) (x:R3),fderiv O (b m:F3) x (e3 j)=∫ y:R3,zt ((2:O)^m) (x-y)*dv j y:=λ m j x=>by
  set R:O:=(2:O)^m;have G:0<R:=by positivity
  have E:∀ a:R3,𝓕 (λ y:R3=>fderiv O (b m:F3) y (e3 j)) a = wu R a*(((2*π*a j:O):Cc)*cI*Fv a):=λ a=>by
   rw[qA (b m) j a];have Q:𝓕 (b m:F3) a=wu R a*Fv a:=by rw[<- sFC];dsimp only[b];rw[FourierTransform.fourier_fourierInv_eq];rfl
   rw[Q];ring
  set A:S3:=lDo (e3 j) (b m);have c:(A:F3)=λ y=>fderiv O (b m:F3) y (e3 j):=funext λ y=>lDaf (e3 j) (b m) y
  have M:fderiv O (b m:F3) x (e3 j) = 𝓕⁻ (λ a=>wu R a*(((2*π*a j:O):Cc)*cI*Fv a)) x:=by
   have g:(A:F3) x=(𝓕⁻ (𝓕 A):S3) x:=by rw[FourierTransform.fourierInv_fourier_eq]
   rw[<- congrFun c x,g,congrFun (SchwartzMap.fourierInv_coe _) x]
   exact congrFun (congrArg fourierInv (funext λ a=>by
    rw[sFC,c,E a])) x
  have l:Integrable (λ a:R3=>((2*π*a j:O):Cc)*cI*Fv a) vl:=hFv_dint j
  have h:Integrable (λ p:R3 × R3 =>
    fC ⟪p.2,x-p.1⟫_ℝ • (zt R p.1*(((2*π*p.2 j:O):Cc)*cI*Fv p.2)))
    (vl.prod vl):=by
   have g:=(zE G).1.norm.mul_prod l.norm;refine g.mono' ?_ (oF λ p=>?_)
   ·exact (cfC.comp (cSnd.inner (cC.sub cFst))).aM.smul (((cC.mul (wz.continuous.comp (continuous_const_smul _))).aM.comp_fst).mul l.aM.comp_snd)
   ·rw[cSmd,nM,q8,oM,nM]
  rw[M,fIv]
  have J:(∫ y:R3,zt R (x-y)*dv j y)=∫ z:R3,zt R z*dv j (x-z):=by
   have g:=integral_sub_left_eq_self (λ y:R3=>zt R (x-y)*dv j y) vl x;rw[<- g];refine iCA (oF λ z=>by dsimp only;rw[sub_sub_cancel])
  rw[J];have g:(∫ z:R3,zt R z*dv j (x-z)) = ∫ z:R3,∫ a:R3,fC ⟪a,x-z⟫_ℝ • (zt R z*(((2*π*a j:O):Cc)*cI*Fv a)):=by refine iCA (oF λ z=>?_);dsimp only;rw[hdv_eq j (x-z),fIv,<- iCM];refine iCA (oF λ a=>?_);dsimp only;simp only[cSmd];ring
  rw[g,integral_integral_swap h];refine iCA (oF λ a=>?_);dsimp only
  have X:𝓕 (zt R) a=wu R a:=by
   have W:∃ KS:S3,(KS:F3)=zt R/\𝓕 (KS:F3) a=wu R a:=by
    set Y:S3:=(qu G).toSchwartzMap (zi R);refine ⟨𝓕⁻ Y,funext λ z=>?_,?_⟩
    ·rw[congrFun (SchwartzMap.fourierInv_coe Y) z,wn G z];rfl
    ·rw[<- sFC,FourierTransform.fourier_fourierInv_eq];rfl
   obtain ⟨KS,hKS1,hKS2⟩:=W;rw[<- hKS1,hKS2]
  have h2:(∫ z:R3,fC ⟪a,x-z⟫_ℝ • (zt R z*(((2*π*a j:O):Cc)*cI*Fv a))) = (fC ⟪a,x⟫_ℝ:Cc)*(𝓕 (zt R) a)*(((2*π*a j:O):Cc)*cI*Fv a):=by
   rw[Real.fourier_eq,<- iCM,<- integral_mul_const];refine iCA (oF λ z=>?_);dsimp only;simp only[cSmd];have he:(fC ⟪a,x-z⟫_ℝ:Cc) = (fC ⟪a,x⟫_ℝ:Cc)*(fC (-⟪z,a⟫_ℝ):Cc):=by rw[fCa,fCa,fCa,<- Complex.exp_add];congr 1;rw[inner_sub_right,real_inner_comm z a];push_cast;ring
   rw[he];ring
  rw[h2,X];simp only[cSmd];ring
 have V:∀ m:ℕ,(∫⁻ x:R3,eR (‖(b m:F3) x‖^10))^rT ≤ eR ((20/3:O)*H) *∑ j:J3,(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O):=λ m=>by
  have K:=zF (b m)
  have w:Integrable (λ x:R3=>‖(b m:F3) x‖^10) vl:=by
   obtain ⟨C,hC⟩:=(b m).decay' 0 0;refine (((b m).memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^8)).mono' ((b m).continuous.norm.pow 10).aM (oF λ y=>?_);rw[rN (pNN (nN _) 10)];have g:=hC y;rw[pow_zero,oM,nIF0] at g
   calc
    ‖(b m:F3) y‖^10=‖(b m:F3) y‖^8*‖(b m:F3) y‖^2:=by ring
    _ ≤ (max C 0)^8*‖(b m:F3) y‖^2:=mR (pLP (nN _) (g.trans (lML _ _)) 8) (sN _)
  have o:(∫⁻ x:R3,eR (‖(b m:F3) x‖^10))^rT ≤ eR (20/3:O) *∑ j:J3,(∫⁻ x:R3,eR (‖fderiv O (b m:F3) x (e3 j)‖^r30))^(13/30:O):=by
   rw[<- eFi w (oF λ _=>pNN (nN _) 10)];have g:=eRLP (eRl K) (by norm_num:(0:O)≤1/10);refine g.trans_eq ?_
   rw[eRp,rMp (by positivity) (pNN (fSN λ _ _ =>
     rNN (iN λ _=>rNN (nN _) _) _) 10),
    <- rRN (20/3:O) 10,<- rRM (by norm_num),
    <- rRN (∑ j:J3,_) 10,
    <- rRM (fSN λ _ _ =>
     rNN (iN λ _=>rNN (nN _) _) _),
    show ((10:ℕ):O)*(1/10:O)=1 by norm_num,rP1,rP1,
    eRm,
    eRSum (λ _ _=>rNN (iN λ _=>rNN (nN _) _) _)]
   congr 1;refine fSC rfl λ j _=>?_;set d:S3:=lDo (e3 j) (b m);have s:(λ x:R3=>‖fderiv O (b m:F3) x (e3 j)‖^r30) = λ x=>‖(d:F3) x‖^r30:=by ext x;rw[lDaf (e3 j) (b m) x]
   have t:Integrable (λ x:R3=>‖fderiv O (b m:F3) x (e3 j)‖^r30) vl:=by
    rw[s];obtain ⟨C,hC⟩:=d.decay' 0 0;refine ((d.memLp 2 vl).norm.integrable_sq.const_mul ((max C 0)^(4/13:O))).mono' (d.continuous.norm.aM.mA.pow_const _).aM (oF λ x=>?_);rw[rN (rNN (nN _) _)];have h1':=hC x;rw[pow_zero,oM,nIF0] at h1';have F:‖(d:F3) x‖ ≤ max C 0:=h1'.trans (lML _ _)
    calc
     ‖(d:F3) x‖^r30
      = ‖(d:F3) x‖^(4/13:O)*‖(d:F3) x‖^(2:O):=by rw[<- Real.rpow_add' (nN _) (by norm_num)];congr 1;norm_num
     _ ≤ (max C 0)^(4/13:O)*‖(d:F3) x‖^2:=by
       rw[rP2]
       exact mR (rLP (nN _) F (by norm_num)) (sN _)
   rw[<- eRp (iN λ _=>rNN (nN _) _) (by norm_num),eFi t (oF λ _=>rNN (nN _) _)]
  have P:∀ j:J3,(∫⁻ x:R3,eR (‖fderiv O (b m:F3) x (e3 j)‖^r30))^(13/30:O) ≤ eR H*(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O):=λ j=>by
   have G:(0:O)<(2:O)^m:=by positivity
   have u:Continuous (zt ((2:O)^m)):=cC.mul (wz.continuous.comp (continuous_const_smul _))
   have q:Continuous (dv j):=by
    have U:dv j=𝓕⁻ (λ a=>((2*π*a j:O):Cc)*cI*Fv a):=funext (hdv_eq j);rw[U];exact wF (hFv_dint j)
   have Z:=zb (p:=30/13) (by norm_num) u (zE G).1 q.ms;rw[(zE G).2] at Z;have L:(λ x:R3=>eR (‖fderiv O (b m:F3) x (e3 j)‖^(30/13:O))) = λ x=>eR (‖∫ y:R3,zt ((2:O)^m) (x-y)*dv j y‖^(30/13:O)):=by ext x;rw[i m j x]
   rw[L];refine (eRLP Z).trans_eq ?_;rw[eRMp _ _,eRp (rNN k _),<- rRM k,show (30/13:O)*(13/30:O)=1 by norm_num,rP1]
  calc
   (∫⁻ x:R3,eR (‖(b m:F3) x‖^10))^rT
    ≤ eR (20/3:O) *
      ∑ j:J3,(eR H*(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O)):=
     o.trans (mM' lR (fSL λ j _=>P j))
   _=eR ((20/3:O)*H) *
      ∑ j:J3,(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O):=by
     rw[<- fMS,<- mAs,<- eRm]
 set T:ER:=eR ((20/3:O)*H) *∑ j:J3,(∫⁻ x:R3,eR (‖dv j x‖^r30))^(13/30:O)
 have D:∫⁻ x:R3,eR (‖v x‖^10)≤T^(10:O):=by
  have e:(λ x:R3=>eR (‖v x‖^10)) = λ x=>liminf (λ m=>eR (‖(b m:F3) x‖^10)) atTop:=by ext x;exact (B x).liminf_eq.symm
  rw[e]
  calc
   ∫⁻ x:R3,liminf (λ m=>eR (‖(b m:F3) x‖^10)) atTop
    ≤ liminf (λ m=>∫⁻ x:R3,eR (‖(b m:F3) x‖^10)) atTop:=lintegral_liminf_le λ m=>eM ((b m).continuous.norm.pow 10).ms
   _ ≤ T^(10:O):=by
     refine liminf_le_of_frequently_le' (oF λ m=>?_).frequently
     have g:=eRLP (V m) (by norm_num:(0:O)≤10)
     rwa [<- eRM',show (1/10:O)*10=1 by norm_num,eR1'] at g
 have N:=eRLP D (by norm_num:(0:O)≤1/10);rwa [<- eRM',show (10:O)*(1/10:O)=1 by norm_num,eR1'] at N
lemma w6 (f:S3) (j:J3) (a:O) (x:R3):
  q2 f j a x=q1 (lDo (e3 j) f) a x:=by
 dsimp only[q2,q1];refine iCA (oF λ b=>?_);dsimp only;congr 1;rw[sFC,sFC];have c:(lDo (e3 j) f:F3)=λ y=>fderiv O (f:F3) y (e3 j):=funext λ y=>lDaf (e3 j) f y;rw[c,qA f j b];ring
set_option maxHeartbeats 800000 in
lemma qK (f:S3) (j:J3) (x:R3) (s:O):
  Integrable (λ a:R3=>fC ⟪a,x⟫_ℝ • (((2*π*a j:O):Cc)*cI*q3 s a*((𝓕 f:S3):F3) a)) vl:=
 ((𝓕 f).integrable_pow_mul vl 1).const_mul (2*π) |>.mono' ((cfC.comp (cId.inner cC)).aM.smul (((((cOR.comp (cC.mul (EuclideanSpace.proj j).continuous)).mul cC).mul (q9 s)).mul (𝓕 f).continuous).aM)) (oF λ a=>by
   rw[cSmd,nM,q8,oM,nM,nM,nM,cNI,mO,qa,mO,cNR,rNA,abs_mul,aOP (by positivity:0<2*π),pow_one,mAs]
   exact mL (mR (by have:=pNL a j;rwa [rNA] at this) (nN _)) (by positivity))
lemma zT {C_H:O} (hCH:0<C_H)
  (hHom:vz C_H)
  {E R_val N0 c d:O} (hE:0<E) (hR:1≤R_val) (hN0:0<N0) (hδ:0<c) (hη:0<d)
  (us:S3) (huE:energy (us:F3)≤(6/5)*E)
  (hfreq_hi:∫ b in {b:R3 | R_val*N0≤‖b‖},‖b‖^2*‖𝓕 (us:F3) b‖^2≤d)
  {t0 t1:O} (ht01:t0≤t1) (hlen:t1-t0≤c/N0^2):
  let IK:O:=∫ z:R3,‖(wz:F3) z‖;let m:O:=(∫ z:R3,‖(wz:F3) z‖^r65)^(5/6:O);let l:O:=(20/3:O)*IK*6*(2*π)*C_H^rT;let k:O:=(2*m+1)^(2/5:O)*16*(20*E)^(1/2:O)
  (∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 us (t-t0) x‖^10))^rT ≤ eR (l*d^(1/2:O)+k*(R_val^2*c)^rT):=by
 intro IK m l k;have pc:0 ≤ IK:=iN λ _=>nN _;have hz:0 ≤ m:=rNN (iN λ _=>rNN (nN _) _) _;set M:O:=R_val*N0;have T:0<M:=by positivity
 set h:S3:=zu M T us;set e:S3:=wv M T us
 have h5:∀ (t:O) (x:R3),q1 us (t-t0) x = q1 h (t-t0) x+q1 e (t-t0) x:=λ t x=>by
  dsimp only[q1];have hc:∀ b:R3,((𝓕 us:S3):F3) b = ((𝓕 h:S3):F3) b+((𝓕 e:S3):F3) b:=λ b=>by rw[sFC,sFC,sFC,wD T us b,wZ T us b];dsimp only[wu];push_cast;ring
  have hf:∀ g:S3,Integrable (λ b:R3 =>
    fC ⟪b,x⟫_ℝ • (q3 (t-t0) b*((𝓕 g:S3):F3) b)) vl:=λ g =>
   (𝓕 g).integrable.norm.mono' ((cfC.comp (cId.inner cC)).aM.smul ((q9 _).aM.mul (𝓕 g).continuous.aM)) (oF λ b=>by
     rw[cSmd,nM,q8,oM,nM,qa,oM])
  rw[<- integral_add (hf h) (hf e)];refine iCA (oF λ b=>?_);dsimp only;rw[hc b,mul_add,smul_add]
 have K:∑ j:J3,∫ y:R3,‖fderiv O (e:F3) y (e3 j)‖^2≤(2*π)^2*d:=by
  rw[w5 e];refine mL ?_ (sN _);have n:Integrable (λ b:R3=>‖b‖^2*‖𝓕 (us:F3) b‖^2) vl:=z2 us;have F:MsS {b:R3 | M≤‖b‖}:=mLe mC cN.ms
  have hj:∀ b:R3,‖b‖^2*‖𝓕 (e:F3) b‖^2 ≤ ({b:R3 | M≤‖b‖}).indicator (λ b=>‖b‖^2*‖𝓕 (us:F3) b‖^2) b:=λ b=>by
   rw[wZ T us b,nM,cNR,mP]
   by_cases hge:M≤‖b‖
   ·rw[iM (show b∈{b:R3 | M≤‖b‖} from hge)]
    have h1:‖1 - φBump (M⁻¹ • b)‖≤1:=by rw[rN (by linarith [φBump_le_one (M⁻¹ • b)])];linarith [φBump_nonneg (M⁻¹ • b)]
    have pd:‖1 - φBump (M⁻¹ • b)‖^2≤1:=by nlinarith [nN (1 - φBump (M⁻¹ • b))]
    calc
     ‖b‖^2*(‖1 - φBump (M⁻¹ • b)‖^2*‖𝓕 (us:F3) b‖^2)
      ≤ ‖b‖^2*(1*‖𝓕 (us:F3) b‖^2):=mL (mR pd (sN _)) (sN _)
     _=‖b‖^2*‖𝓕 (us:F3) b‖^2:=by ring
   ·rw[iNM (show b∉{b:R3 | M≤‖b‖} from hge)]
    push_neg at hge;have p6:‖M⁻¹ • b‖≤1:=by rw[norm_smul,rN (inv_nonneg.mpr T.le),inv_mul_eq_div,div_le_one T];exact hge.le
    rw[φBump_eq_one p6,sub_self,nZ,zero_pow (by norm_num),zero_mul,mZ]
  have H:Integrable (λ b:R3=>‖b‖^2*‖𝓕 (e:F3) b‖^2) vl:=z2 e
  calc
   ∫ b:R3,‖b‖^2*‖𝓕 (e:F3) b‖^2
    ≤ ∫ b:R3,({b:R3 | M≤‖b‖}).indicator (λ b=>‖b‖^2*‖𝓕 (us:F3) b‖^2) b:=iMo H (n.indicator F) hj
   _=∫ b in {b:R3 | M≤‖b‖},‖b‖^2*‖𝓕 (us:F3) b‖^2:=iInd F
   _ ≤ d:=hfreq_hi
 have W:(∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 e (t-t0) x‖^10))^rT ≤ eR (l*d^(1/2:O)):=by
  have hp:∀ j:J3,∫⁻ t in Icc t0 t1,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13 ≤ eR (C_H*((2*π)^2*d)^5):=λ j=>by
   set r:S3:=lDo (e3 j) e
   have w:‖r.toLp 2 vl‖^2≤(2*π)^2*d:=by
    have h1:‖r.toLp 2 vl‖^2=∫ y:R3,‖fderiv O (e:F3) y (e3 j)‖^2:=by
     have h2:r.toLp 2 vl=(r.memLp 2 vl).toLp (r:F3):=by apply Lp.ext;filter_upwards [SchwartzMap.coeFn_toLp r 2 vl,(r.memLp 2 vl).coeFn_toLp] with y ha hb;rw[ha,hb]
     rw[h2,w0]
     exact iCA (oF λ y=>by
      dsimp only;rw[lDaf (e3 j) e y])
    rw[h1];exact (Finset.single_le_sum (f:=λ i:J3=>∫ y:R3,‖fderiv O (e:F3) y (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (Finset.mem_univ j)).trans K
   have G:∀ (t:O) (x:R3),q2 e j (t-t0) x=q1 r (t-t0) x:=λ t x =>
    w6 e j (t-t0) x
   have h8:∫⁻ t in Icc t0 t1,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^6))^r3 ≤ eR (C_H*((2*π)^2*d)):=by
    have p0:Msb (uncurry λ t x=>q2 e j (t-t0) x):=((qM e j).comp ((cFst.sub cC).prodMk cSnd)).ms
    have h1:=hHom t0 t1 ht01 (q0 (-t0) (r.toLp 2 vl)) (λ t x=>q2 e j (t-t0) x) p0 (λ t _=>by
      rw[wl,<- sub_eq_add_neg];filter_upwards [qB r (t-t0)] with x hx
      rw[hx,G t x])
    rw[(q0 (-t0)).norm_map] at h1;exact h1.trans (eRl (mL w hCH.le))
   have R:∀ t:O,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13 ≤ eR (((2*π)^2*d)^4) *(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^6))^r3:=λ t=>by
    have hs:∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^2) ≤ eR ((2*π)^2*d):=by
     have hg:(λ x:R3=>‖q2 e j (t-t0) x‖^2)=λ x=>‖q1 r (t-t0) x‖^2:=by ext x;rw[G t x]
     rw[<- eFi (by rw[hg];exact (qF r (t-t0)).1) (oF λ _=>sN _),hg,(qF r (t-t0)).2];exact eRl w
    exact ze (qC e j (t-t0)).ms (by positivity) hs
   calc
    ∫⁻ t in Icc t0 t1,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13
     ≤ ∫⁻ t in Icc t0 t1,eR (((2*π)^2*d)^4) *
       (∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^6))^r3:=
      sLM mIcc λ t _=>R t
    _=eR (((2*π)^2*d)^4) *
       ∫⁻ t in Icc t0 t1,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^6))^r3:=
      lCM _ _ eNt
    _ ≤ eR (((2*π)^2*d)^4)*eR (C_H*((2*π)^2*d)):=mM' lR h8
    _=eR (C_H*((2*π)^2*d)^5):=by rw[<- eRm];congr 1;ring
  have C:∀ t:O,∫⁻ x:R3,eR (‖q1 e (t-t0) x‖^10) ≤ eR (((20/3:O)*IK*3)^10) *∑ j:J3,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13:=λ t=>by
   set Fv:F3:=λ b=>q3 (t-t0) b*((𝓕 e:S3):F3) b;have u:ContDiff O wI Fv:=(wC (t-t0)).mul (𝓕 e).smooth'
   have Y:Integrable Fv vl:=
    (𝓕 e).integrable.norm.mono' u.continuous.aM (oF λ b=>by
     dsimp only[Fv];rw[nM,qa,oM])
   have L:∀ j:J3,Integrable (λ b:R3=>((2*π*b j:O):Cc)*cI*Fv b) vl:=λ j =>
    (qK e j 0 (t-t0)).congr (oF λ b=>by
     dsimp only[Fv];rw[inner_zero_right,AddChar.map_zero_eq_one,one_smul,mAs])
   have Q:=we (v:=q1 e (t-t0)) (dv:=λ j=>q2 e j (t-t0)) (Fv:=Fv) u Y L (λ x=>by dsimp only[q1,Fv];rw[fIv]) (λ j x=>by
     dsimp only[q2,Fv];rw[fIv]
     refine iCA (oF λ b=>?_);dsimp only;congr 1;ring)
   have he:=eRLP Q (by norm_num:(0:O)≤10);rw[<- eRM',show (1/10:O)*10=1 by norm_num,eR1',eRMp _ _] at he
   refine he.trans ?_;set a:J3->ER:=λ j=>(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^(13/30:O);have h4:=zS a;refine (mM' lR h4).trans_eq ?_
   rw[<- mAs,eRp,
    show (10:O)=(10:ℕ) by norm_num,rRN,<- eRm,<- mP]
   congr 1;refine fSC rfl λ j _=>?_;dsimp only[a];rw[<- eRM'];congr 1;norm_num
  have hk:∀ j:J3,Msb (λ t:O =>
    (∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13):=λ j =>
   ((eM (((qM e j).comp ((cFst.sub cC).prodMk cSnd)).norm.ms.pow_const _)).lintegral_prod_right').pow_const _
  have A:∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 e (t-t0) x‖^10) ≤ eR ((l*d^(1/2:O))^10):=by
   calc
    ∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 e (t-t0) x‖^10)
     ≤ ∫⁻ t in Icc t0 t1,eR (((20/3:O)*IK*3)^10) *
       ∑ j:J3,(∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13:=
      sLM mIcc λ t _=>C t
    _=eR (((20/3:O)*IK*3)^10) *
       ∑ j:J3,∫⁻ t in Icc t0 t1,
        (∫⁻ x:R3,eR (‖q2 e j (t-t0) x‖^r30))^r13:=by
      rw[lCM _ _ eNt,lintegral_finset_sum Finset.univ λ j _=>hk j]
    _ ≤ eR (((20/3:O)*IK*3)^10) *
       ∑ _j:J3,eR (C_H*((2*π)^2*d)^5):=
      mM' lR (fSL λ j _=>hp j)
    _ ≤ eR ((l*d^(1/2:O))^10):=by
      rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
       show ((3:ℕ):ER)=eR 3 by norm_num,
       <- eRm,<- eRm]
      refine eRl ?_
      have pa:(l*d^(1/2:O))^10 =
        ((20/3:O)*IK*3)^10*(2^10*(2*π)^10*C_H*d^5):=by
       dsimp only[l]
       rw[mP,mP,mP,
        <- rRN (C_H^rT) 10,<- rRM hCH.le,
        <- rRN (d^(1/2:O)) 10,<- rRM hη.le,
        show (1/10:O)*((10:ℕ):O)=1 by norm_num,rP1,
        show (1/2:O)*((10:ℕ):O)=(5:ℕ) by norm_num,rRN]
       ring
      rw[pa]
      have hy:(3:O)*(C_H*((2*π)^2*d)^5)≤2^10*(2*π)^10*C_H*d^5:=by
       have p2:(3:O)*(C_H*((2*π)^2*d)^5)=3*((2*π)^10*C_H*d^5):=by ring
       have hi:(2:O)^10*(2*π)^10*C_H*d^5=1024*((2*π)^10*C_H*d^5):=by ring
       rw[p2,hi];nlinarith [show (0:O)≤(2*π)^10*C_H*d^5 by positivity]
      exact mL hy (by positivity)
  have S:=eRLP A (by norm_num:(0:O)≤1/10);refine S.trans_eq ?_
  rw[eRp,<- rRN _ 10,<- rRM (by positivity),
   show ((10:ℕ):O)*(1/10:O)=1 by norm_num,rP1]
 have V:(∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10))^rT ≤ eR (k*(R_val^2*c)^rT):=by
  have hv:0<2*M:=by linarith
  have h7:HCS (λ b:R3=>((𝓕 h:S3):F3) b):=by
   have pg:(λ b:R3=>((𝓕 h:S3):F3) b) = λ b=>wu M b*𝓕 (us:F3) b:=funext λ b=>by rw[sFC,wD T us b]
   rw[pg];exact (qu T).mul_right
  have D:∀ t:O,∃ o:S3,(∀ x:R3,(o:F3) x=q1 h (t-t0) x) /\(∀ b:R3,𝓕 (o:F3) b=q3 (t-t0) b*((𝓕 h:S3):F3) b):=λ t=>by
   set Fv:F3:=λ b=>q3 (t-t0) b*((𝓕 h:S3):F3) b;have u:ContDiff O wI Fv:=(wC (t-t0)).mul (𝓕 h).smooth';set o:S3:=fourierInv (h7.mul_left.toSchwartzMap u);refine ⟨o,λ x=>by dsimp only[o,q1];rw[congrFun (SchwartzMap.fourierInv_coe _) x,fIv];rfl,λ b=>by rw[<- sFC];dsimp only[o];rw[FourierTransform.fourier_fourierInv_eq];rfl⟩
  have U:∀ t:O,∫ x:R3,‖q1 h (t-t0) x‖^6≤(4*3)^6*(3*E)^3:=λ t=>by
   obtain ⟨o,hvS_val,hvS_F⟩:=D t;have Q:=wQ o
   have J:∑ j:J3,∫ y:R3,‖fderiv O (o:F3) y (e3 j)‖^2≤3*E:=by
    rw[w5 o]
    have ht:∀ b:R3,‖𝓕 (o:F3) b‖^2≤‖𝓕 (us:F3) b‖^2:=λ b=>by
     rw[hvS_F b];rw[nM,qa,oM,sFC,wD T us b,nM,mP]
     exact mL1L (sN _) (by
      have:=wq M b;nlinarith [nN (wu M b)])
    have n:=z2
    have h6:=iMo (n o) (n us) λ b =>
     mL (ht b) (sN _)
    have p9:=(qD us).1;rw[w5 us] at p9
    calc
     (2*π)^2*∫ b:R3,‖b‖^2*‖𝓕 (o:F3) b‖^2
      ≤ (2*π)^2*∫ b:R3,‖b‖^2*‖𝓕 (us:F3) b‖^2:=mL h6 (sN _)
     _ ≤ 2*energy (us:F3):=p9
     _ ≤ 3*E:=by linarith
   have hh:(∫ x:R3,‖q1 h (t-t0) x‖^6)=∫ x:R3,‖(o:F3) x‖^6:=iCA (oF λ x=>by dsimp only;rw[hvS_val x]);rw[hh];refine Q.trans ?_;have hq:=wY o;have P:(∫ x:R3,∑ j:J3,‖fderiv O (o:F3) x (e3 j)‖^2) = ∑ j:J3,∫ x:R3,‖fderiv O (o:F3) x (e3 j)‖^2:=intFS Finset.univ λ j _=>hq j;rw[show (4:O)^6*3^6=(4*3)^6 by ring]
   refine mL ?_ (by positivity);rw[P];exact pLP (fSN λ _ _=>iN λ _=>sN _) J 3
  have B:∀ (t:O) (x:R3),‖q1 h (t-t0) x‖ ≤ (2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O)):=λ t x=>by
   obtain ⟨o,hvS_val,hvS_F⟩:=D t
   have p3:(o:F3) x=∫ y:R3,zt (2*M) (x-y)*(o:F3) y:=by
    rw[wH (zt (2*M)) (wu (2*M)) o ((qz _).iHCS (qu hv)) (wn hv) x]
    have hu:(λ b:R3=>wu (2*M) b*𝓕 (o:F3) b) = λ b=>q3 (t-t0) b*((𝓕 h:S3):F3) b:=by
     ext b;rw[hvS_F b];rw[sFC,wD T us b]
     by_cases h6:‖M⁻¹ • b‖≤2
     ·have h1':‖(2*M)⁻¹ • b‖≤1:=by
       have pe:(2*M)⁻¹ • b=(1/2:O) • (M⁻¹ • b):=by rw[smul_smul,mul_inv];congr 1;ring
       rw[pe,norm_smul,rN (by norm_num:(0:O)≤1/2)];linarith
      dsimp only[wu];rw[φBump_eq_one h1',Complex.ofReal_one,oM]
     ·push_neg at h6
      dsimp only[wu];rw[φBump_eq_zero h6.le,cO0,zero_mul,mZ,mZ]
    rw[hu,hvS_val x];dsimp only[q1];rw[fIv]
   have hr:(6/5:O).HolderConjugate 6:=by constructor <;> norm_num
   have N:Integrable (λ y:R3=>‖(o:F3) y‖^6) vl:=wf o (by norm_num);have X:Continuous (zt (2*M)):=cC.mul (wz.continuous.comp (continuous_const_smul _))
   have p5:eR ‖(o:F3) x‖ ≤ eR ((2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O))):=by
    rw[p3,eRN]
    calc
     ‖∫ y:R3,zt (2*M) (x-y)*(o:F3) y‖ₑ
      ≤ ∫⁻ y:R3,eR ‖zt (2*M) (x-y)‖*eR ‖(o:F3) y‖:=
       (enorm_integral_le_lintegral_enorm _).trans (lM λ y=>by
        rw[enorm_mul,eRN,eRN])
     _ ≤ (∫⁻ y:R3,eR ‖zt (2*M) (x-y)‖^r65)^(1/r65) *
       (∫⁻ y:R3,eR ‖(o:F3) y‖^(6:O))^(1/(6:O)):=
       eHld vl hr
        (eM (X.comp (cC.sub cId)).norm.ms).mA
        (eM o.continuous.norm.ms).mA
     _=(∫⁻ z:R3,eR (‖zt (2*M) z‖^r65))^(5/6:O) *
       (∫⁻ y:R3,eR (‖(o:F3) y‖^6))^r6:=by
       congr 1
       ·rw[show (1:O)/(6/5:O)=5/6 by norm_num]
        congr 1
        have p1:=lintegral_sub_left_eq_self (μ:=(vl:Measure R3))
         (λ z:R3=>eR (‖zt (2*M) z‖^r65)) x
        rw[<- p1]
        exact lC λ y=>eRp (nN _)
       ·congr 1;refine lC λ y=>?_
        rw[eRp (nN _),
         show (6:O)=(6:ℕ) by norm_num,rRN]
     _ ≤ eR ((2*M)^(1/2:O)*m)*eR (12*(3*E)^(1/2:O)):=by
       rw[vo hv]
       refine mM' lR ?_
       rw[<- eFi N (oF λ _=>pNN (nN _) 6),
        eRp (iN λ _=>pNN (nN _) 6) (by norm_num)]
       refine eRl ?_
       have hrew6':∫ y:R3,‖(o:F3) y‖^6≤(12*(3*E)^(1/2:O))^6:=by
        have h1:=U t
        have h2:(∫ y:R3,‖(o:F3) y‖^6)=∫ y:R3,‖q1 h (t-t0) y‖^6:=iCA (oF λ y=>by dsimp only;rw[hvS_val y])
        rw[h2];refine h1.trans_eq ?_
        symm
        rw[mP,<- rRN ((3*E)^(1/2:O)) 6,<- rRM (by positivity),
         show (1/2:O)*((6:ℕ):O)=(3:ℕ) by norm_num,rRN];ring
       calc
        (∫ y:R3,‖(o:F3) y‖^6)^r6
         ≤ ((12*(3*E)^(1/2:O))^6)^(1/6:O):=rLP (iN λ _=>pNN (nN _) 6) hrew6' (by norm_num)
        _=12*(3*E)^(1/2:O):=by
          rw[<- rRN _ 6,<- rRM (by positivity),
           show ((6:ℕ):O)*(1/6:O)=1 by norm_num,rP1]
     _ ≤ eR ((2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O))):=by
       rw[<- eRm];refine eRl ?_
       have:(2*M)^(1/2:O)*m≤(2*M)^(1/2:O)*(m+1):=mL (by linarith) (by positivity)
       exact mR this (by positivity)
   rw[<- hvS_val x];exact (eRle (by positivity)).mp p5
  have C:∀ t:O,∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10) ≤ eR (((2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O)))^4 *((4*3)^6*(3*E)^3)):=λ t=>by
   set s:O:=(2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O));have Z:0 ≤ s:=by positivity
   calc
    ∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10)
     ≤ ∫⁻ x:R3,eR (s^4)*eR (‖q1 h (t-t0) x‖^6):=by
      refine lM λ x=>?_
      rw[<- eRm (pNN Z 4)]
      refine eRl ?_
      calc
       ‖q1 h (t-t0) x‖^10
        = ‖q1 h (t-t0) x‖^4*‖q1 h (t-t0) x‖^6:=by ring
       _ ≤ s^4*‖q1 h (t-t0) x‖^6:=mR (pLP (nN _) (B t x) 4) (pNN (nN _) 6)
    _=eR (s^4)*∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^6):=lCM _ _ eNt
    _ ≤ eR (s^4)*eR ((4*3)^6*(3*E)^3):=by
      refine mM' lR ?_
      have pi:Integrable (λ x:R3=>‖q1 h (t-t0) x‖^6) vl:=by
       have pj:=(qF h (t-t0)).1;refine (pj.const_mul (s^4)).mono' ((qk h (t-t0)).norm.pow 6).aM (oF λ x=>?_);rw[rN (pNN (nN _) 6)]
       calc
        ‖q1 h (t-t0) x‖^6
         = ‖q1 h (t-t0) x‖^4*‖q1 h (t-t0) x‖^2:=by ring
        _ ≤ s^4*‖q1 h (t-t0) x‖^2:=mR (pLP (nN _) (B t x) 4) (sN _)
      rw[<- eFi pi (oF λ _=>pNN (nN _) 6)];exact eRl (U t)
    _=eR (s^4*((4*3)^6*(3*E)^3)):=(eRm (pNN Z 4)).symm
  have A:∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10) ≤ eR ((k*(R_val^2*c)^rT)^10):=by
   set B0:O:=((2*M)^(1/2:O)*(m+1)*(12*(3*E)^(1/2:O)))^4*((4*3)^6*(3*E)^3)
   calc
    ∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10)
     ≤ ∫⁻ _t in Icc t0 t1,eR B0:=sLM mIcc λ t _=>C t
    _=eR B0*eR (t1-t0):=by rw[setLIntegral_const,Real.volume_Icc]
    _ ≤ eR (B0*(c/N0^2)):=by
      rw[<- eRm]
      exact eRl (mL hlen (by positivity))
    _ ≤ eR ((k*(R_val^2*c)^rT)^10):=by
      refine eRl ?_
      have hd:B0*(c/N0^2)=4*(m+1)^4*12^10*(3*E)^5*(R_val^2*c):=by
       dsimp only[B0,M]
       have h1:((2*(R_val*N0))^(1/2:O))^4=(2*(R_val*N0))^2:=by
        rw[<- rRN _ 4,<- rRM (by positivity),
         show (1/2:O)*((4:ℕ):O)=(2:ℕ) by norm_num,rRN]
       have h2:((3*E)^(1/2:O))^4=(3*E)^2:=by
        rw[<- rRN _ 4,<- rRM (by positivity),
         show (1/2:O)*((4:ℕ):O)=(2:ℕ) by norm_num,rRN]
       rw[mP,mP,mP,h1,h2]
       have p8:N0^2≠0:=pow_ne_zero 2 hN0.ne'
       field_simp [p8];ring
      have p7:(k*(R_val^2*c)^rT)^10 =
        (2*m+1)^4*16^10*(20*E)^5*(R_val^2*c):=by
       dsimp only[k]
       rw[mP,mP,mP,
        <- rRN ((2*m+1)^(2/5:O)) 10,<- rRM (by positivity),
        <- rRN ((20*E)^(1/2:O)) 10,<- rRM (by positivity),
        <- rRN ((R_val^2*c)^rT) 10,<- rRM (by positivity),
        show (2/5:O)*((10:ℕ):O)=(4:ℕ) by norm_num,
        show (1/2:O)*((10:ℕ):O)=(5:ℕ) by norm_num,
        show (1/10:O)*((10:ℕ):O)=1 by norm_num,
        rRN,rRN,rP1]
      rw[hd,p7]
      have h9:(m+1)^4≤(2*m+1)^4:=pLP (by positivity) (by linarith) 4
      have p4:(4:O)*12^10*3^5≤16^10*20^5:=by norm_num
      have ph:0≤E^5*(R_val^2*c):=by positivity
      have h1:4*(m+1)^4*12^10*(3*E)^5*(R_val^2*c) =
        (m+1)^4*(4*12^10*3^5)*(E^5*(R_val^2*c)):=by ring
      have h2:(2*m+1)^4*16^10*(20*E)^5*(R_val^2*c) =
        (2*m+1)^4*(16^10*20^5)*(E^5*(R_val^2*c)):=by ring
      rw[h1,h2]
      exact mR (mul_le_mul h9 p4 (by positivity) (by positivity)) ph
  have S:=eRLP A (by norm_num:(0:O)≤1/10);refine S.trans_eq ?_
  rw[eRp,<- rRN (k*(R_val^2*c)^rT) 10,<- rRM (by positivity),
   show ((10:ℕ):O)*(1/10:O)=1 by norm_num,rP1]
 have hl:(∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 us (t-t0) x‖^10))^rT ≤ (∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 h (t-t0) x‖^10))^rT +(∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 e (t-t0) x‖^10))^rT:=by
  set μ:Measure (O × R3):=(vl.restrict (Icc t0 t1)).prod vl;have hn:Msb (λ p:O × R3=>eR ‖q1 h (p.1-t0) p.2‖):=eM ((qe h).comp ((cFst.sub cC).prodMk cSnd)).norm.ms;have ho:Msb (λ p:O × R3=>eR ‖q1 e (p.1-t0) p.2‖):=eM ((qe e).comp ((cFst.sub cC).prodMk cSnd)).norm.ms;have pf:Msb (λ p:O × R3=>eR (‖q1 us (p.1-t0) p.2‖^10)):=eM (((qe us).comp ((cFst.sub cC).prodMk cSnd)).norm.pow 10).ms
  have q:∀ g:S3,(∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 g (t-t0) x‖^10)) = ∫⁻ p:O × R3,eR ‖q1 g (p.1-t0) p.2‖^(10:O) ∂μ:=λ g=>by
   have hm:Msb (λ p:O × R3=>eR ‖q1 g (p.1-t0) p.2‖^(10:O)):=(eM ((qe g).comp ((cFst.sub cC).prodMk cSnd)).norm.ms).pow_const _;rw[lintegral_prod _ hm.mA];refine lC λ t=>lC λ x=>?_
   rw[eRp (nN _),
    show (10:O)=(10:ℕ) by norm_num,rRN]
  rw[q us,q h,q e];have hj:∀ p:O × R3,eR ‖q1 us (p.1-t0) p.2‖^(10:O) ≤ (eR ‖q1 h (p.1-t0) p.2‖ +eR ‖q1 e (p.1-t0) p.2‖)^(10:O):=λ p=>by refine eRLP ?_ (by norm_num);rw[<- eRa (nN _) (nN _),h5 p.1 p.2];exact eRl (nA _ _)
  exact (eRLP (lM hj)).trans (ENNReal.lintegral_Lp_add_le hn.mA ho.mA (by norm_num:(1:O)≤10))
 calc
  (∫⁻ t in Icc t0 t1,∫⁻ x:R3,eR (‖q1 us (t-t0) x‖^10))^rT
   ≤ eR (k*(R_val^2*c)^rT)+eR (l*d^(1/2:O)):=hl.trans (add_le_add V W)
  _=eR (l*d^(1/2:O)+k*(R_val^2*c)^rT):=by rw[add_comm,eRa]
lemma zj (θ:O):
  ‖(fC θ:Cc)-1‖≤2*π*|θ|:=by
 rw[fCa];have i:Complex.exp (2*π*(0:O)*cI)=1:=by simp
 rw[<- i]
 have a:∀ s:O,HD (λ r:O=>Complex.exp (2*π*(r:Cc)*cI)) ((2*π*cI)*Complex.exp (2*π*(s:Cc)*cI)) s:=λ s=>by
  have h:HD (λ r:O=>(r:Cc)) 1 s:=cORL.hasDerivAt;have g:HD (λ r:O=>(2*π:Cc)*(r:Cc)*cI) ((2*π:Cc)*1*cI) s:=(h.const_mul (2*π:Cc)).mul_const cI;have e:=g.cexp
  convert e using 1;ring
 have c:∀ s:O,‖(2*π*cI)*Complex.exp (2*π*(s:Cc)*cI)‖≤2*π:=λ s=>by
  rw[nM,nM,cNI,mO,
   show (2:Cc)*(π:Cc)*(s:Cc)*cI=((2*π*s:O):Cc)*cI by push_cast;ring,
   Complex.norm_exp_ofReal_mul_I,mO,
   show (2:Cc)*(π:Cc)=((2*π:O):Cc) by push_cast;rfl,
   cNR,rN (by positivity)]
 have b:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=λ r:O=>Complex.exp (2*π*(r:Cc)*cI)) (λ s _=>(a s).hasDerivWithinAt) (λ s _=>c s) convex_univ (mU 0) (mU θ);rw[sub_zero,rNA] at b;have d:Complex.exp (↑(2*π*θ)*cI)=Complex.exp (2*(π:Cc)*(θ:Cc)*cI):=by congr 1;push_cast;ring
 rw[d];exact b
def vE (j:J3) (h:O) (a:R3):Cc:=((fC (h*a j):Cc)-1)/(h:Cc)
lemma wd (j:J3) (h:O):Continuous (vE j h):=(((cfC.comp (cC.mul (EuclideanSpace.proj j).continuous)).subtype_val).sub cC).div_const _
lemma w9 (j:J3) {h:O} (hh:0<h) (a:R3):
  ‖vE j h a‖≤2/h:=by
 dsimp only[vE];rw[norm_div,cNR,rN hh.le];refine dLD ?_ hh.le
 calc
  ‖(fC (h*a j):Cc)-1‖
   ≤ ‖(fC (h*a j):Cc)‖+‖(1:Cc)‖:=nS _ _
  _=1+1:=by rw[q8,norm_one]
  _=2:=by norm_num
lemma vf (j:J3) {h:O} (hh:0<h) (a:R3):
  ‖vE j h a‖≤2*π*|a j|:=by
 dsimp only[vE];rw[norm_div,cNR,rN hh.le,div_le_iff₀ hh]
 calc
  ‖(fC (h*a j):Cc)-1‖
   ≤ 2*π*|h*a j|:=zj (h*a j)
  _=2*π*(h*|a j|):=by rw[abs_mul,aOP hh]
  _=2*π*|a j| * h:=by ring
def q4 (j:J3) (h:O) (f:F3) (x:R3):Cc:=(h:Cc)⁻¹*(f (x+h • e3 j)-f x)
def qp (j:J3) (h:O) (hh:0<h):L2 →L[Cc] L2:=wa (vE j h) (wd j h).aM (w9 j hh)
lemma qY (j:J3) {h:O} (hh:0<h) (t:O) (f:L2):
  qp j h hh (q0 t f)=q0 t (qp j h hh f):=
 wo _ _ _ t f
lemma qJ (j:J3) {h:O} (hh:0<h) (f:S3):
  ((qp j h hh (f.toLp 2 vl):L2):F3) =ᵐ[vl] q4 j h (f:F3):=by
 have i:=zz (vE j h) (wd j h).aM (w9 j hh) f;refine i.trans (oF λ x=>?_)
 have d:∀ y:R3,(f:F3) y=𝓕⁻ (𝓕 (f:F3)) y:=λ y=>by
  have g:(f:F3) y=(𝓕⁻ (𝓕 f):S3) y:=by rw[FourierTransform.fourierInv_fourier_eq]
  rw[g,congrFun (SchwartzMap.fourierInv_coe _) y];exact congrFun (congrArg fourierInv (sFC f)) y
 dsimp only[q4];rw[d (x+h • e3 j),d x,fIv,fIv,fIv]
 have c:∀ y:R3,Integrable (λ a:R3=>fC ⟪a,y⟫_ℝ • 𝓕 (f:F3) a) vl:=λ y=>by
  have b:Integrable (𝓕 (f:F3)) vl:=by rw[<- sFC f];exact (𝓕 f).integrable
  exact b.norm.mono' ((cfC.comp (cId.inner cC)).aM.smul b.aM) (oF λ a=>by
    rw[cSmd,nM,q8,oM])
 rw[<- integral_sub (c _) (c _),<- iCM];refine iCA (oF λ a=>?_);dsimp only[vE];simp only[cSmd]
 have e:(fC ⟪a,x+h • e3 j⟫_ℝ:Cc) = (fC ⟪a,x⟫_ℝ:Cc)*(fC (h*a j):Cc):=by
  rw[fCa,fCa,fCa,<- Complex.exp_add];congr 1
  rw[inner_add_right,real_inner_smul_right,
   show ⟪a,e3 j⟫_ℝ=a j by simp[e3,EuclideanSpace.inner_single_right]]
  push_cast;ring
 rw[e,div_eq_inv_mul];ring
lemma wK (j:J3) {h:O} (hh:0<h) (us:S3):
  ‖qp j h hh (us.toLp 2 vl)‖^2≤∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2:=by
 have i:MemLp (us:F3) 2 vl:=us.memLp 2 vl;have r:us.toLp 2 vl=i.toLp (us:F3):=by apply Lp.ext;filter_upwards [SchwartzMap.coeFn_toLp us 2 vl,i.coeFn_toLp] with x ha hb;rw[ha,hb]
 rw[r,qp,qw,LinearIsometryEquiv.norm_map,qO]
 have m:∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2 = ∫ a:R3,(2*π*|a j|)^2*‖𝓕 (us:F3) a‖^2:=by
  set b:S3:=lDo (e3 j) us
  have d:∀ y:R3,(b:F3) y=fderiv O (us:F3) y (e3 j):=λ y =>
   lDaf (e3 j) us y
  have o:MemLp (b:F3) 2 vl:=b.memLp 2 vl;have n:MemLp (𝓕 (b:F3)) 2 vl:=by rw[<- sFC b];exact (𝓕 b).memLp 2 vl
  have g:‖(FT) (o.toLp (b:F3))‖^2=‖o.toLp (b:F3)‖^2:=by rw[LinearIsometryEquiv.norm_map]
  have q:(FT) (o.toLp (b:F3))=n.toLp (𝓕 (b:F3)):=by apply Lp.ext;filter_upwards [qv b.integrable o,n.coeFn_toLp] with a p h2';rw[p,h2']
  rw[q,w0 n,w0 o] at g;have k:(∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2)=∫ y:R3,‖(b:F3) y‖^2:=iCA (oF λ y=>by dsimp only;rw[d y]);rw[k,<- g];refine iCA (oF λ a=>?_);dsimp only;have l:(b:F3)=λ y=>fderiv O (us:F3) y (e3 j):=funext d;rw[l,qA us j a,nM,nM,cNI,mO,cNR,rNA,abs_mul,aOP (by positivity:0<2*π),mP]
 rw[m]
 have e:Integrable (λ a:R3=>(2*π*|a j|)^2*‖𝓕 (us:F3) a‖^2) vl:=by
  set c:S3:=𝓕 us;have t:𝓕 (us:F3)=(c:F3):=(sFC us).symm;rw[t];obtain ⟨C,hC⟩:=c.decay' 2 0;refine (c.integrable.norm.const_mul ((2*π)^2*max C 0)).mono' ((((cC.mul (EuclideanSpace.proj j).continuous.abs).pow 2).mul (c.continuous.norm.pow 2))).aM (oF λ a=>?_);rw[rN (by positivity)];have p:=hC a;rw[nIF0] at p
  have s:|a j|^2≤‖a‖^2:=by
   have:=pNL a j;rw[rNA] at this
   exact pLP (abs_nonneg _) this 2
  calc
   (2*π*|a j|)^2*‖(c:F3) a‖^2
    = (2*π)^2*(|a j|^2*‖(c:F3) a‖^2):=by ring
   _ ≤ (2*π)^2*(‖a‖^2*‖(c:F3) a‖^2):=mL (mR s (sN _)) (sN _)
   _=(2*π)^2*((‖a‖^2*‖(c:F3) a‖)*‖(c:F3) a‖):=by ring
   _ ≤ (2*π)^2*(max C 0*‖(c:F3) a‖):=mL (mR (p.trans (lML _ _)) (nN _)) (sN _)
   _=(2*π)^2*max C 0*‖(c:F3) a‖:=by ring
 refine integral_mono_ae (lpM _).norm.integrable_sq e ?_;filter_upwards [qW (vE j h) (wd j h).aM (w9 j hh) ((FT) (i.toLp (us:F3))),qv us.integrable i] with a p o;rw[p,o,nM,mP];exact mR (pLP (nN _) (vf j hh a) 2) (sN _)
lemma zX (z w:Cc):
  ‖((‖z‖^4:O):Cc)*z-((‖w‖^4:O):Cc)*w‖≤5*(‖z‖^4+‖w‖^4)*‖z-w‖:=by
 have c:((‖z‖^4:O):Cc)*z-((‖w‖^4:O):Cc)*w = ((‖z‖^4:O):Cc)*(z-w)+(((‖z‖^4-‖w‖^4:O):Cc))*w:=by push_cast;ring
 rw[c];have p:‖((‖z‖^4:O):Cc)*(z-w)‖=‖z‖^4*‖z-w‖:=by rw[nM,cNR,rN (pNN (nN _) 4)]
 have h2:‖(((‖z‖^4-‖w‖^4:O):Cc))*w‖≤4*(‖z‖^4+‖w‖^4)*‖z-w‖:=by
  rw[nM,cNR,rNA];have i:‖z‖^4-‖w‖^4=(‖z‖-‖w‖)*(‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3):=by ring
  have g:0≤‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3:=by positivity
  rw[i,abs_mul,abs_of_nonneg g];have h:|‖z‖-‖w‖|≤‖z-w‖:=abs_norm_sub_norm_le z w;set m:O:=max ‖z‖ ‖w‖;have e:0 ≤ m:=le_trans (nN z) (lML _ _);have b:‖z‖ ≤ m:=lML _ _;have a:‖w‖ ≤ m:=lMR _ _
  have d:(‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖≤4*(‖z‖^4+‖w‖^4):=by
   have o:m^4≤‖z‖^4+‖w‖^4:=by
    rcases le_total ‖z‖ ‖w‖ with hzw | hwz
    ·dsimp only[m];rw[max_eq_right hzw];linarith [pNN (nN z) 4]
    ·dsimp only[m];rw[max_eq_left hwz];linarith [pNN (nN w) 4]
   have n:‖z‖^3*‖w‖ ≤ m^4:=by
    calc
     ‖z‖^3*‖w‖ ≤ m^3*m:=mul_le_mul (pLP (nN _) b 3) a (nN _) (by positivity)
     _=m^4:=by ring
   have l:‖z‖^2*‖w‖^2 ≤ m^4:=by
    calc
     ‖z‖^2*‖w‖^2 ≤ m^2*m^2:=mul_le_mul (pLP (nN _) b 2) (pLP (nN _) a 2) (by positivity) (by positivity)
     _=m^4:=by ring
   have k:‖z‖*‖w‖^3 ≤ m^4:=by
    calc
     ‖z‖*‖w‖^3 ≤ m*m^3:=mul_le_mul b (pLP (nN _) a 3) (by positivity) e
     _=m^4:=by ring
   have j:‖w‖^4 ≤ m^4:=pLP (nN _) a 4;linarith
  calc
   |‖z‖-‖w‖| * (‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖
    = |‖z‖-‖w‖| * ((‖z‖^3+‖z‖^2*‖w‖+‖z‖*‖w‖^2+‖w‖^3)*‖w‖):=by ring
   _ ≤ ‖z-w‖*(4*(‖z‖^4+‖w‖^4)):=mul_le_mul h d (mN g (nN _)) (nN _)
   _=4*(‖z‖^4+‖w‖^4)*‖z-w‖:=by ring
 calc
  ‖((‖z‖^4:O):Cc)*(z-w)+(((‖z‖^4-‖w‖^4:O):Cc))*w‖
   ≤ ‖((‖z‖^4:O):Cc)*(z-w)‖+‖(((‖z‖^4-‖w‖^4:O):Cc))*w‖:=nA _ _
  _ ≤ ‖z‖^4*‖z-w‖+4*(‖z‖^4+‖w‖^4)*‖z-w‖:=by rw[p];linarith
  _ ≤ 5*(‖z‖^4+‖w‖^4)*‖z-w‖:=by nlinarith [pNN (nN w) 4,nN (z-w)]
lemma zx (j:J3) {h:O} (hh:0<h) (us:S3):
  Integrable (λ x:R3=>‖q4 j h (us:F3) x‖^6) vl:=by
 have d:Integrable (λ x:R3=>‖(us:F3) x‖^6) vl:=wf us (by norm_num);have c:Continuous (q4 j h (us:F3)):=cC.mul ((us.continuous.comp (cId.add cC)).sub us.continuous);refine (((d.comp_add_right (h • e3 j)).add d).const_mul ((2/h)^6)).mono' (c.norm.pow 6).aM (oF λ x=>?_);simp only[rN (pNN (nN _) 6),Pi.add_apply];dsimp only[q4];rw[nM,norm_inv,cNR,rN hh.le,mP];set a:=‖(us:F3) (x+h • e3 j)‖;set b:=‖(us:F3) x‖;set m:=max a b
 have e:m^6≤a^6+b^6:=by
  rcases le_total a b with i | g
  ·dsimp only[m];rw[max_eq_right i];linarith [pNN (nN ((us:F3) (x+h • e3 j))) 6]
  ·dsimp only[m];rw[max_eq_left g];linarith [pNN (nN ((us:F3) x)) 6]
 calc
  (h⁻¹)^6*‖(us:F3) (x+h • e3 j)-(us:F3) x‖^6
   ≤ (h⁻¹)^6*(2^6*(a^6+b^6)):=
    mL ((pLP (nN _) (nS _ _) 6).trans
     ((pLP (by positivity) (by change a+b≤2*m;have i:a ≤ m:=lML a b;have g:b ≤ m:=lMR a b;linarith) 6).trans
      (by rw[mP];exact mL e (by positivity)))) (by positivity)
  _=(2/h)^6*(a^6+b^6):=by rw[div_pow,inv_pow];ring
lemma zn (j:J3) {h:O} (hh:0<h) (us:S3)
  {E:O} (hE:0<E) (huE:energy (us:F3)≤(6/5)*E):
  let NL_u:F3:=λ x=>((‖(us:F3) x‖^4:O):Cc)*(us:F3) x
  Integrable (λ x:R3=>‖q4 j h NL_u x‖^r65) vl /\
  (∫ x:R3,‖q4 j h NL_u x‖^r65)^r53 ≤ (4/h)^2*(8*E)^r53 /\
  (∫ x:R3,‖q4 j h NL_u x‖^r65)^r53 ≤ 400*(3*E)^(4/5:O) *(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O) *(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O):=by
 intro NL_u;have d:Integrable (λ x:R3=>‖(us:F3) x‖^6) vl:=wf us (by norm_num);have e:Integrable (λ x:R3=>‖(us:F3) x‖^10) vl:=wf us (by norm_num);have n:Continuous NL_u:=(cOR.comp (us.continuous.norm.pow 4)).mul us.continuous;have u:Continuous (q4 j h NL_u):=cC.mul ((n.comp (cId.add cC)).sub n);have k:Continuous (q4 j h (us:F3)):=cC.mul ((us.continuous.comp (cId.add cC)).sub us.continuous)
 have g:∀ x:R3,‖q4 j h NL_u x‖^r65 ≤ (2/h)^r65*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6):=λ x=>by
  have M:‖q4 j h NL_u x‖≤h⁻¹*(‖(us:F3) (x+h • e3 j)‖^5+‖(us:F3) x‖^5):=by dsimp only[q4,NL_u];rw[nM,norm_inv,cNR,rN hh.le];refine mL ((nS _ _).trans_eq ?_) (inv_nonneg.mpr hh.le);simp only[nM,cNR,rN (pNN (nN _) 4)];ring
  have Z:(‖(us:F3) (x+h • e3 j)‖^5+‖(us:F3) x‖^5)^r65 ≤ 2^r65*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6):=by
   set a:O:=‖(us:F3) (x+h • e3 j)‖^5;set b:O:=‖(us:F3) x‖^5;set m:O:=max a b;have N:0 ≤ m:=le_trans (by positivity) (lML a b)
   have z:∀ r:O,0≤r->(r^5)^r65=r^6:=λ r hr=>by
    rw[<- rRN r 5,<- rRM hr,show ((5:ℕ):O)*(6/5:O)=(6:ℕ) by norm_num,rRN]
   have U:m^r65≤‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6:=by
    rcases le_total a b with hab | hba
    ·dsimp only[m];rw[max_eq_right hab,z _ (nN _)];linarith [pNN (nN ((us:F3) (x+h • e3 j))) 6]
    ·dsimp only[m];rw[max_eq_left hba,z _ (nN _)];linarith [pNN (nN ((us:F3) x)) 6]
   calc
    (a+b)^(6/5:O)≤(2*m)^(6/5:O):=rLP (by positivity) (by linarith [lML a b,lMR a b]) (by norm_num)
    _=2^(6/5:O)*m^(6/5:O):=rMp (by norm_num) N
    _ ≤ 2^r65*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6):=mL U (by positivity)
  calc
   ‖q4 j h NL_u x‖^r65
    ≤ (h⁻¹*(‖(us:F3) (x+h • e3 j)‖^5+‖(us:F3) x‖^5))^(6/5:O):=rLP (nN _) M (by norm_num)
   _=(h⁻¹)^r65*(‖(us:F3) (x+h • e3 j)‖^5+‖(us:F3) x‖^5)^r65:=rMp (inv_nonneg.mpr hh.le) (by positivity)
   _ ≤ (h⁻¹)^r65*(2^r65*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6)):=mL Z (by positivity)
   _=(2/h)^(6/5:O)*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6):=by rw[<- mAs,<- rMp (inv_nonneg.mpr hh.le) (by norm_num),mCm h⁻¹,<- div_eq_mul_inv]
 have c:Integrable (λ x:R3=>‖(us:F3) (x+h • e3 j)‖^6) vl:=d.comp_add_right (h • e3 j)
 have l:Integrable (λ x:R3=>‖q4 j h NL_u x‖^r65) vl:=
  ((c.add d).const_mul ((2/h)^r65)).mono' (u.norm.aM.mA.pow_const _).aM (oF λ x=>by
    rw[rN (rNN (nN _) _)];exact g x)
 have o:(∫ x:R3,‖q4 j h NL_u x‖^r65)^r53≤(4/h)^2*(8*E)^r53:=by
  have Y:∫ x:R3,‖(us:F3) x‖^6≤8*E:=by have:=(qD us).2;linarith
  have C:∫ x:R3,‖q4 j h NL_u x‖^r65≤(2/h)^r65*(2*(8*E)):=by
   calc
    ∫ x:R3,‖q4 j h NL_u x‖^r65
     ≤ ∫ x:R3,(2/h)^r65*(‖(us:F3) (x+h • e3 j)‖^6+‖(us:F3) x‖^6):=iMo l ((c.add d).const_mul _) g
    _=(2/h)^r65*(2*∫ x:R3,‖(us:F3) x‖^6):=by
      rw[iCM,integral_add c d,
       integral_add_right_eq_self (λ x:R3=>‖(us:F3) x‖^6) (h • e3 j)];ring
    _ ≤ (2/h)^(6/5:O)*(2*(8*E)):=by refine mL (by linarith) (by positivity)
  have h6:(2:O)^r53≤4:=by
   calc
    (2:O)^(5/3:O)≤(2:O)^(2:O):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _=4:=by rw[rP2];norm_num
  calc
   (∫ x:R3,‖q4 j h NL_u x‖^r65)^r53
    ≤ ((2/h)^(6/5:O)*(2*(8*E)))^(5/3:O):=rLP (iN λ _=>rNN (nN _) _) C (by norm_num)
   _=(2/h)^2*(2:O)^r53*(8*E)^r53:=by
     rw[rMp,rMp,
      <- rRM (by positivity),show (6/5:O)*(5/3:O)=(2:ℕ) by norm_num,rRN,mAs]
   _ ≤ (2/h)^2*4*(8*E)^r53:=mR (mL h6 (by positivity)) (by positivity)
   _=(4/h)^2*(8*E)^(5/3:O):=by ring
 have p:Integrable (λ x:R3=>‖q4 j h (us:F3) x‖^6) vl:=zx j hh us
 have t:∫ x:R3,‖q4 j h (us:F3) x‖^2≤3*E:=by
  have h5:=qJ j hh us;have h4:(∫ x:R3,‖q4 j h (us:F3) x‖^2)=‖qp j h hh (us.toLp 2 vl)‖^2:=by rw[qO];exact iCA (h5.symm.mono λ x hx=>by dsimp only;rw[hx])
  rw[h4];have M:=wK j hh us;have Z:=Finset.single_le_sum (f:=λ i:J3=>∫ y:R3,‖fderiv O (us:F3) y (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (Finset.mem_univ j);have h3:=(qD us).1;linarith
 have F:(∫ x:R3,‖q4 j h NL_u x‖^r65)^r53 ≤ 400*(3*E)^(4/5:O)*(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O) *(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O):=by
  have K:(25/12:O).HolderConjugate (25/13:O):=by constructor <;> norm_num
  have J:(13/12:O).HolderConjugate 13:=by constructor <;> norm_num
  have h0:∀ x:R3,eR (‖q4 j h NL_u x‖^r65) ≤ eR (5^r65) *(eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65) *eR (‖q4 j h (us:F3) x‖^r65)):=λ x=>by
   rw[<- eRm,<- eRm,<- rMp (by positivity) (nN _),<- rMp (by norm_num) (mN (by positivity) (nN _))];refine eRl (rLP (nN _) ?_ (by norm_num));dsimp only[q4,NL_u];rw[nM,nM,norm_inv,cNR,rN hh.le];have W:=zX ((us:F3) (x+h • e3 j)) ((us:F3) x)
   calc
    h⁻¹*‖((‖(us:F3) (x+h • e3 j)‖^4:O):Cc)*(us:F3) (x+h • e3 j) -
      ((‖(us:F3) x‖^4:O):Cc)*(us:F3) x‖
     ≤ h⁻¹*(5*(‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4) *
       ‖(us:F3) (x+h • e3 j)-(us:F3) x‖):=mL W (inv_nonneg.mpr hh.le)
    _=5*((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4) *
       (h⁻¹*‖(us:F3) (x+h • e3 j)-(us:F3) x‖)):=by ring
  have Q:∫⁻ x:R3,eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65)^(25/12:O) ≤ eR (2^(7/2:O)*∫ x:R3,‖(us:F3) x‖^10):=by
   have S:∀ x:R3,eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65)^(25/12:O) ≤ eR (2^(5/2:O)*(‖(us:F3) (x+h • e3 j)‖^10+‖(us:F3) x‖^10)):=λ x=>by
    rw[eRp,<- rRM (by positivity),show (6/5:O)*(25/12:O)=5/2 by norm_num]
    refine eRl ?_;set a:=‖(us:F3) (x+h • e3 j)‖^4;set b:=‖(us:F3) x‖^4;set m:=max a b
    have q:∀ r:O,0≤r->(r^4)^(5/2:O)=r^10:=λ r hr=>by
     rw[<- rRN r 4,<- rRM hr,show ((4:ℕ):O)*(5/2:O)=(10:ℕ) by norm_num,rRN]
    have V:m^(5/2:O)≤‖(us:F3) (x+h • e3 j)‖^10+‖(us:F3) x‖^10:=by
     rcases le_total a b with M | Z
     ·dsimp only[m];rw[max_eq_right M,q _ (nN _)];linarith [pNN (nN ((us:F3) (x+h • e3 j))) 10]
     ·dsimp only[m];rw[max_eq_left Z,q _ (nN _)];linarith [pNN (nN ((us:F3) x)) 10]
    calc
     (a+b)^(5/2:O)≤(2*m)^(5/2:O):=rLP (by positivity) (by linarith [lML a b,lMR a b]) (by norm_num)
     _=2^(5/2:O)*m^(5/2:O):=rMp (by norm_num) (le_trans (by positivity) (lML a b))
     _ ≤ 2^(5/2:O)*(‖(us:F3) (x+h • e3 j)‖^10+‖(us:F3) x‖^10):=mL V (by positivity)
   have w:Integrable (λ x:R3=>‖(us:F3) (x+h • e3 j)‖^10) vl:=e.comp_add_right (h • e3 j)
   calc
    ∫⁻ x:R3,eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65)^(25/12:O)
     ≤ ∫⁻ x:R3,eR (2^(5/2:O)*(‖(us:F3) (x+h • e3 j)‖^10+‖(us:F3) x‖^10)):=lM S
    _=eR (∫ x:R3,2^(5/2:O)*(‖(us:F3) (x+h • e3 j)‖^10+‖(us:F3) x‖^10)):=
      (eFi ((w.add e).const_mul _)
       (oF λ _=>mN (by positivity) (add_nonneg (pNN (nN _) _) (pNN (nN _) _)))).symm
    _=eR (2^(7/2:O)*∫ x:R3,‖(us:F3) x‖^10):=by
      congr 1
      rw[iCM,integral_add w e,
       integral_add_right_eq_self (λ x:R3=>‖(us:F3) x‖^10) (h • e3 j),
       <- two_mul,<- mAs]
      congr 1
      conv_lhs=>rhs;rw[<- rP1 (2:O)]
      rw[<- Real.rpow_add (by norm_num)]
      congr 1;norm_num
  have v:∫⁻ x:R3,eR (‖q4 j h (us:F3) x‖^r65)^(25/13:O) ≤ eR ((3*E)^(12/13:O)*(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/13:O)):=by
   have L:Msb (λ x:R3=>eR ‖q4 j h (us:F3) x‖):=eM k.norm.ms
   have R:∀ x:R3,eR (‖q4 j h (us:F3) x‖^r65)^(25/13:O) = (eR ‖q4 j h (us:F3) x‖)^(24/13:O) *(eR ‖q4 j h (us:F3) x‖)^(6/13:O):=λ x=>by
    rw[eRp,<- rRM (nN _),
     show (6/5:O)*(25/13:O)=30/13 by norm_num,
     <- ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
     show (24/13:O)+(6/13:O)=30/13 by norm_num,
     eRp (nN _)]
   simp_rw [R];have P:=eHld vl J (L.pow_const (24/13:O)).mA (L.pow_const (6/13:O)).mA;have X:Integrable (λ x:R3=>‖q4 j h (us:F3) x‖^2) vl:=(lpM (qp j h hh (us.toLp 2 vl))).norm.integrable_sq.congr ((qJ j hh us).mono λ x hx=>by dsimp only;rw[hx]);refine P.trans ?_
   have hA:(∫⁻ x:R3,((eR ‖q4 j h (us:F3) x‖)^(24/13:O))^(13/12:O))^(1/(13/12:O)) ≤ eR ((3*E)^(12/13:O)):=by
    rw[show (1:O)/(13/12:O)=12/13 by norm_num]
    have M:(∫⁻ x:R3,((eR ‖q4 j h (us:F3) x‖)^(24/13:O))^(13/12:O)) = eR (∫ x:R3,‖q4 j h (us:F3) x‖^2):=by
     rw[eFi X (oF λ _=>sN _)];refine lC λ x=>?_;rw[<- eRM',show (24/13:O)*(13/12:O)=(2:ℕ) by norm_num,eRp (nN _),rRN]
    rw[M,<- eRp];exact eRLP (eRl t)
   have hB:(∫⁻ x:R3,((eR ‖q4 j h (us:F3) x‖)^(6/13:O))^(13:O))^(1/(13:O)) = eR ((∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/13:O)):=by
    have M:(∫⁻ x:R3,((eR ‖q4 j h (us:F3) x‖)^(6/13:O))^(13:O)) = eR (∫ x:R3,‖q4 j h (us:F3) x‖^6):=by
     rw[eFi p (oF λ _=>pNN (nN _) 6)];refine lC λ x=>?_;rw[<- eRM',show (6/13:O)*13=(6:ℕ) by norm_num,eRp (nN _),rRN]
    rw[M,eRp (iN λ _=>pNN (nN _) 6) (by norm_num)]
   rw[hB,eRm];exact mM' hA lR
  have B:∫⁻ x:R3,eR (‖q4 j h NL_u x‖^r65) ≤ eR (5^r65*(2^(7/2:O)*∫ x:R3,‖(us:F3) x‖^10)^(12/25:O) *((3*E)^(12/13:O)*(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/13:O))^(13/25:O)):=by
   calc
    ∫⁻ x:R3,eR (‖q4 j h NL_u x‖^r65)
     ≤ eR (5^r65)*∫⁻ x:R3,
       eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65) *
       eR (‖q4 j h (us:F3) x‖^r65):=by
      rw[<- lCM _ _ eNt];exact lM h0
    _ ≤ eR (5^r65) *
       ((∫⁻ x:R3,eR ((‖(us:F3) (x+h • e3 j)‖^4+‖(us:F3) x‖^4)^r65)^(25/12:O))^(1/(25/12:O)) *
       (∫⁻ x:R3,eR (‖q4 j h (us:F3) x‖^r65)^(25/13:O))^(1/(25/13:O))):=by
      refine mM' lR (eHld vl K ?_ ?_)
      ·exact (eM ((((us.continuous.comp (cId.add cC)).norm.pow 4).add
        (us.continuous.norm.pow 4)).ms.pow_const _)).mA
      ·exact (eM (k.norm.ms.pow_const _)).mA
    _ ≤ eR (5^r65) *
       (eR (2^(7/2:O)*∫ x:R3,‖(us:F3) x‖^10)^(12/25:O) *
       eR ((3*E)^(12/13:O)*(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/13:O))^(13/25:O)):=by
      rw[show (1:O)/(25/12:O)=12/25 by norm_num,show (1:O)/(25/13:O)=13/25 by norm_num]
      exact mM' lR (mM' (eRLP Q) (eRLP v))
    _=_:=by
      rw[eRp (mN (by positivity) (iN λ _=>pNN (nN _) 10)) (by norm_num),
       eRp (mN (by positivity) (rNN (iN λ _=>pNN (nN _) 6) _)) (by norm_num),
       <- mAs,<- eRm,<- eRm]
  rw[<- eFi l (oF λ _=>rNN (nN _) _)] at B;have A:=(eRle (by positivity)).mp B;have T:=rLP (iN λ _=>rNN (nN _) _) A (by norm_num:(0:O)≤5/3);refine T.trans ?_;have D:0≤∫ x:R3,‖(us:F3) x‖^10:=iN λ _=>pNN (nN _) 10;have s:0≤∫ x:R3,‖q4 j h (us:F3) x‖^6:=iN λ _=>pNN (nN _) 6;rw[rMp,rMp,<- rRM (by norm_num),show (6/5:O)*(5/3:O)=(2:ℕ) by norm_num,rRN,<- rRM (by positivity),show (12/25:O)*(5/3:O)=4/5 by norm_num,<- rRM (by positivity),show (13/25:O)*(5/3:O)=13/15 by norm_num,rMp (by positivity) D,rMp (by positivity) (rNN s _),<- rRM (by norm_num),show (7/2:O)*(4/5:O)=14/5 by norm_num,<- rRM (by positivity),show (12/13:O)*(13/15:O)=4/5 by norm_num,<- rRM s,show (1/13:O)*(13/15:O)=1/15 by norm_num]
  have H:(5:O)^2*(2:O)^(14/5:O)≤400:=by
   have h7:(2:O)^(14/5:O)≤8:=by
    calc
     (2:O)^(14/5:O)≤(2:O)^(3:O):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
     _=8:=by rw[show (3:O)=(3:ℕ) by norm_num,rRN];norm_num
   nlinarith
  have G:(5:O)^2*((2:O)^(14/5:O)*(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O)) *((3*E)^(4/5:O)*(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O)) = ((5:O)^2*(2:O)^(14/5:O)) *((3*E)^(4/5:O)*(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O) *(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O)):=by ring
  rw[G,show 400*(3*E)^(4/5:O)*(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O) *(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O) = 400*((3*E)^(4/5:O)*(∫ x:R3,‖(us:F3) x‖^10)^(4/5:O) *(∫ x:R3,‖q4 j h (us:F3) x‖^6)^(1/15:O)) by ring]
  exact mR H (by positivity)
 exact ⟨l,o,F⟩
set_option maxHeartbeats 2400000 in
lemma wL {C_H C_R:O} (hCH:0<C_H) (hCR:0<C_R)
  (hHom:vz C_H)
  (hRet:vF C_R)
  {l E ε1:O} (hl:0<l) (hE:0<E) (hε1:0<ε1)
  (s:Sln l) {t0 t:O} (ht0:-l≤t0) (ht0t:t0≤t) (htl:t≤l)
  (hE_le:∀ a∈Icc (-l) l,energy (s.u a)≤(6/5)*E)
  (us0:S3) (hus0:s.u t0=(us0:F3))
  (hY:(∫ a in Icc t0 t,∫ x:R3,‖s.u a x‖^10)≤(2*ε1)^10)
  (hε1_small:C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O)) ≤ (C_H*(3*E))^(1/2:O))
  (j:J3) {h:O} (hh:0<h):
  let NL:O->F3:=λ a x=>((‖s.u a x‖^4:O):Cc)*s.u a x;let hy:O:=20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O);let r:O->F3:=λ a x=>s.u a x-q1 us0 (a-t0) x
  (∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (NL a) x‖^r65))^r53 ≤ eR (hy^2)) /\
  (∀ a∈Icc t0 t,∫⁻ x:R3,eR (‖q4 j h (r a) x‖^2)≤eR (C_H*hy^2)) /\
  (∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (r a) x‖^6))^r3 ≤ eR (C_R*hy^2)):=by
 intro NL hy r;have e:Icc t0 t ⊆ Icc (-l) l:=λ a hτ=>⟨ht0.trans hτ.1,hτ.2.trans htl⟩;have v:CO (uncurry s.u) (Icc t0 t ×ˢ univ):=s.smooth.continuousOn.mono (prod_mono_left e);have G:CO (uncurry NL) (Icc t0 t ×ˢ univ):=(cOR.comp_continuousOn (v.norm.pow 4)).mul v;set F:O->F3:=λ a x=>if a∈Icc t0 t then q4 j h (NL a) x else 0
 have N:Msb (uncurry F):=by
  have T:CO (λ p:O × R3=>q4 j h (NL p.1) p.2) (Icc t0 t ×ˢ univ):=by
   have p8:CO (λ p:O × R3=>uncurry NL (p.1,p.2+h • e3 j)) (Icc t0 t ×ˢ univ):=G.comp (cFst.prodMk (cSnd.add cC)).continuousOn (λ p hp=>⟨hp.1,mU _⟩);exact (p8.sub G).const_mul _
  have q:uncurry F=(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ p:O × R3=>q4 j h (NL p.1) p.2):=by ext ⟨a,x⟩;dsimp only[uncurry,F];by_cases hτ:a∈Icc t0 t <;> simp[hτ]
  rw[q];exact qf (mIcc.prod mUn) T
 have k:∀ a∈Icc t0 t,MemLp (F a) 2 vl/\q7 (F a)=qp j h hh (qG s a):=λ a hτ=>by
  obtain ⟨us,hus⟩:=s.schwartz a (e hτ)
  have hv:((qp j h hh (qG s a):L2):F3) =ᵐ[vl] F a:=by
   have p2:∃ nlS:S3,NL a=(nlS:F3):=
    ⟨wG us,funext λ x=>by dsimp only[NL];rw[hus,wV]⟩
   obtain ⟨nlS,hnlS⟩:=p2;have p5:qG s a=nlS.toLp 2 vl:=by apply Lp.ext;filter_upwards [zR s (e hτ),SchwartzMap.coeFn_toLp nlS 2 vl] with x ha hb;rw[ha,hb,<- hnlS];dsimp only[NL];push_cast;rfl
   rw[p5];filter_upwards [qJ j hh nlS] with x hx;rw[hx];dsimp only[F];rw[iP hτ,hnlS]
  have R:MemLp (F a) 2 vl:=(lpM (qp j h hh (qG s a))).ae_eq hv;refine ⟨R,?_⟩;dsimp only[q7];rw[dif_pos R];apply Lp.ext;filter_upwards [R.coeFn_toLp,hv] with x ha hb;rw[ha,hb]
 have h9:∀ a:O,MemLp (F a) 2 vl:=λ a=>by
  by_cases hτ:a∈Icc t0 t
  ·exact (k a hτ).1
  ·have:F a=0:=by ext x;dsimp only[F];rw[iNg hτ];rfl
   rw[this];exact MemLp.zero
 have L:Integrable (λ a:O=>‖q7 (F a)‖) vl:=by
  have q:(λ a:O=>‖q7 (F a)‖)=(Icc t0 t).indicator (λ a=>‖qp j h hh (qG s a)‖):=by
   ext a
   by_cases hτ:a∈Icc t0 t
   ·rw[iM hτ,(k a hτ).2]
   ·rw[iNM hτ]
    have h0:F a=0:=by ext x;dsimp only[F];rw[iNg hτ];rfl
    have ht0':q7 (F a)=0:=by dsimp only[q7];rw[dif_pos (h9 a)];apply Lp.ext;filter_upwards [(h9 a).coeFn_toLp,Lp.coeFn_zero Cc 2 (vl:Measure R3)] with x ha hb;rw[ha,hb,h0]
    rw[ht0',nZ]
  rw[q,iiIff mIcc];exact ((qp j h hh).integrable_comp ((qV s).mono_set e)).norm
 have B:∀ a:O,Integrable (λ x:R3=>‖F a x‖^r65) vl /\(∫ x:R3,‖F a x‖^r65)^r53 ≤ if a∈Icc t0 t then (4/h)^2*(8*E)^r53 else 0:=λ a=>by
  by_cases hτ:a∈Icc t0 t
  ·rw[iP hτ]
   obtain ⟨us,hus⟩:=s.schwartz a (e hτ);have hw:energy (us:F3)≤(6/5)*E:=by rw[<- hus];exact hE_le a (e hτ)
   have hd:=zn j hh us hE hw;have q:(λ x:R3=>‖F a x‖^r65) = λ x=>‖q4 j h (λ y=>((‖(us:F3) y‖^4:O):Cc)*(us:F3) y) x‖^r65:=by ext x;dsimp only[F,q4,NL];rw[iP hτ,hus]
   rw[q];exact ⟨hd.1,hd.2.1⟩
  ·rw[iNg hτ]
   have h0:(λ x:R3=>‖F a x‖^(6/5:O))=λ _=>0:=by ext x;dsimp only[F];rw[iNg hτ,nZ,rZR (by norm_num)]
   rw[h0,integral_zero,rZR (by norm_num)];exact ⟨integrable_zero _ _ _,lR⟩
 have g:Integrable (λ a:O=>(∫ x:R3,‖F a x‖^r65)^r53) vl:=by
  have pn:Msb (λ a:O=>(∫ x:R3,‖F a x‖^r65)^r53):=by
   have ph:Msb (λ a:O=>(∫⁻ x:R3,eR (‖F a x‖^r65)).toReal):=ENNReal.measurable_toReal.comp ((eM ((cM N).pow_const _)).lintegral_prod_right');have q:(λ a:O=>(∫ x:R3,‖F a x‖^r65)^r53) = λ a=>((∫⁻ x:R3,eR (‖F a x‖^r65)).toReal)^r53:=by ext a;rw[<- eFi (B a).1 (oF λ _=>rNN (nN _) _),toR (iN λ _=>rNN (nN _) _)]
   rw[q];exact ph.pow_const _
  have pi:Integrable (λ a:O=>(Icc t0 t).indicator (λ _=>(4/h)^2*(8*E)^r53) a) vl:=by rw[iiIff mIcc];exact iOC (by rw[Real.volume_Icc];exact eNt)
  refine pi.mono' pn.aM (oF λ a=>?_);rw[rN (rNN (iN λ _=>rNN (nN _) _) _)];have p4:=(B a).2
  by_cases hτ:a∈Icc t0 t
  ·rw[iM hτ];rw[iP hτ] at p4;exact p4
  ·rw[iNM hτ];rw[iNg hτ] at p4;exact p4
 set c:O->F3:=λ a x=>q4 j h (q1 us0 (a-t0)) x;set o:O->F3:=λ a x=>if a∈Icc t0 t then q4 j h (s.u a) x else 0;set d:O->F3:=λ a x=>if a∈Icc t0 t then cI*q4 j h (r a) x else 0
 have n:Msb (uncurry c):=by
  have h1:Continuous (λ p:O × R3=>uncurry (q1 us0) (p.1-t0,p.2)):=(qe us0).comp ((cFst.sub cC).prodMk cSnd);have h2:Continuous (λ p:O × R3=>uncurry (q1 us0) (p.1-t0,p.2+h • e3 j)):=(qe us0).comp ((cFst.sub cC).prodMk (cSnd.add cC));exact (cC.mul (h2.sub h1)).ms
 have W:Msb (uncurry o):=by
  have T:CO (λ p:O × R3=>q4 j h (s.u p.1) p.2) (Icc t0 t ×ˢ univ):=by
   have p8:CO (λ p:O × R3=>uncurry s.u (p.1,p.2+h • e3 j)) (Icc t0 t ×ˢ univ):=v.comp (cFst.prodMk (cSnd.add cC)).continuousOn (λ p hp=>⟨hp.1,mU _⟩);exact (p8.sub v).const_mul _
  have q:uncurry o=(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ p:O × R3=>q4 j h (s.u p.1) p.2):=by ext ⟨a,x⟩;dsimp only[uncurry,o];by_cases hτ:a∈Icc t0 t <;> simp[hτ]
  rw[q];exact qf (mIcc.prod mUn) T
 have w:Msb (uncurry d):=by
  have q:uncurry d=λ p=>cI*(uncurry o p-(Icc t0 t ×ˢ (univ:Set R3)).indicator (uncurry c) p):=by
   ext ⟨a,x⟩;dsimp only[uncurry,d,o,c,r,q4]
   by_cases hτ:a∈Icc t0 t
   ·rw[iP hτ,iP hτ,iM (show (a,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩)]
    dsimp only[uncurry,c,q4];ring
   ·rw[iNg hτ,iNg hτ,iNM (by simp[hτ]),sub_self,mZ]
  rw[q];exact mC.mul (W.sub (n.indicator (mIcc.prod mUn)))
 have Y:zK s t0=us0.toLp 2 vl:=by apply Lp.ext;filter_upwards [ve s (e ⟨lR,ht0t⟩),SchwartzMap.coeFn_toLp us0 2 vl] with x ha hb;rw[ha,hus0,hb]
 have z:∀ a∈Icc t0 t,((q0 a (q0 (-t0) (qp j h hh (zK s t0))):L2):F3) =ᵐ[vl] c a:=λ a _=>by
  rw[wl,<- sub_eq_add_neg,Y,<- qY]
  have pm:Integrable (λ b:R3=>vE j h b*(q3 (a-t0) b*((𝓕 us0:S3):F3) b)) vl:=
   ((𝓕 us0).integrable.norm.const_mul (2/h)).mono' ((wd j h).aM.mul ((q9 _).aM.mul (𝓕 us0).continuous.aM)) (oF λ b=>by
     rw[nM,nM,qa,oM]
     exact mR (w9 j hh b) (nN _))
  have hF_2':MemLp (λ b:R3=>vE j h b*(q3 (a-t0) b*((𝓕 us0:S3):F3) b)) 2 vl:=by
   have p6:MemLp (λ b:R3=>q3 (a-t0) b*((𝓕 us0:S3):F3) b) 2 vl:=((𝓕 us0).memLp 2 vl).mono ((q9 _).aM.mul (𝓕 us0).continuous.aM) (oF λ b=>by rw[nM,qa,oM])
   refine (p6.const_mul (2/h)).mono ((wd j h).aM.mul p6.aM) (oF λ b=>by
     simp only[nM,norm_div,Complex.norm_ofNat,cNR,rN hh.le]
     exact mR (w9 j hh b) (by positivity))
  have hn:qp j h hh (q0 (a-t0) (us0.toLp 2 vl)) = (FT).symm (hF_2'.toLp _):=by
   dsimp only[qp];rw[qw,show (FT) (q0 (a-t0) (us0.toLp 2 vl)) = qc (a-t0) ((FT) (us0.toLp 2 vl)) by simp[q0]]
   congr 1;apply Lp.ext;have pt:(FT) (us0.toLp 2 vl)=(𝓕 us0).toLp 2 vl:=SchwartzMap.toLp_fourier_eq us0;rw[pt]
   filter_upwards [qW (vE j h) (wd j h).aM (w9 j hh) _,qh (a-t0) ((𝓕 us0).toLp 2 vl),SchwartzMap.coeFn_toLp (𝓕 us0) 2 vl,hF_2'.coeFn_toLp]
    with b h1 h2 h3 h4
   rw[h1,h2,h3,h4]
  rw[hn];refine (ql pm hF_2').mono λ x hx=>?_;rw[hx,fIv];dsimp only[c,q4,q1]
  have Z:∀ y:R3,Integrable (λ b:R3 =>
    fC ⟪b,y⟫_ℝ • (q3 (a-t0) b*((𝓕 us0:S3):F3) b)) vl:=λ y =>
   (𝓕 us0).integrable.norm.mono' ((cfC.comp (cId.inner cC)).aM.smul ((q9 _).aM.mul (𝓕 us0).continuous.aM)) (oF λ b=>by
     rw[cSmd,nM,q8,oM,nM,qa,oM])
  rw[<- integral_sub (Z _) (Z _),<- iCM];refine iCA (oF λ b=>?_);dsimp only[vE];simp only[cSmd]
  have pb:(fC ⟪b,x+h • e3 j⟫_ℝ:Cc) = (fC ⟪b,x⟫_ℝ:Cc)*(fC (h*b j):Cc):=by
   rw[fCa,fCa,fCa,<- Complex.exp_add]
   congr 1;rw[inner_add_right,real_inner_smul_right,
    show ⟪b,e3 j⟫_ℝ=b j by simp[e3,EuclideanSpace.inner_single_right]]
   push_cast;ring
  rw[pb,div_eq_inv_mul];ring
 have C:∀ a∈Icc t0 t,((q0 a (∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ))):L2):F3) =ᵐ[vl] d a:=λ a hτ=>by
  have p7:=v5 s (e ⟨lR,ht0t⟩) (e hτ) hτ.1;rw[Measure.restrict_congr_set Ioc_ae_eq_Icc] at p7
  have hI:q0 a (∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ))) = cI • (qp j h hh (zK s a)-q0 (a-t0) (qp j h hh (zK s t0))):=by
   have h1:qp j h hh (zK s a)-q0 (a-t0) (qp j h hh (zK s t0)) = (-cI) • q0 a (∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ))):=by rw[p7,map_sub,map_smul,qY,qY,sub_sub_cancel_left,<- neg_smul];congr 2;have hu:IgO (λ σ:O=>q0 (-σ) (qG s σ)) (Icc t0 a) vl:=qo (((qV s).mono_set e).mono_set (Icc_subset_Icc_right hτ.2));rw[<- (qp j h hh).integral_comp_comm hu];refine sICF mIcc λ σ hσ=>?_;have hσt:σ∈Icc t0 t:=⟨hσ.1,hσ.2.trans hτ.2⟩;rw[(k σ hσt).2,qY]
   rw[h1,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  rw[hI];obtain ⟨usτ,husτ⟩:=s.schwartz a (e hτ);have hi:zK s a=usτ.toLp 2 vl:=by apply Lp.ext;filter_upwards [ve s (e hτ),SchwartzMap.coeFn_toLp usτ 2 vl] with x ha hb;rw[ha,husτ,hb]
  have M:=z a hτ;rw[wl,<- sub_eq_add_neg] at M;have hf:((qp j h hh (zK s a):L2):F3) =ᵐ[vl] q4 j h (usτ:F3):=by rw[hi];exact qJ j hh usτ
  filter_upwards [Lp.coeFn_smul cI (qp j h hh (zK s a)-q0 (a-t0) (qp j h hh (zK s t0))),Lp.coeFn_sub (qp j h hh (zK s a)) (q0 (a-t0) (qp j h hh (zK s t0))),hf,M] with x ha hb hc hd;rw[ha,Pi.smul_apply,sEM,hb,Pi.sub_apply,hc,hd];dsimp only[d,c,r,q4];rw[iP hτ,husτ];ring
 have hg:∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖c a x‖^6))^r3 ≤ eR (C_H*(3*E)):=by
  have h1:=hHom t0 t ht0t (q0 (-t0) (qp j h hh (zK s t0))) c n z;rw[(q0 (-t0)).norm_map,Y] at h1;refine h1.trans (eRl (mL ?_ hCH.le));have h2:=wK j hh us0;have h3:=Finset.single_le_sum (f:=λ i:J3=>∫ y:R3,‖fderiv O (us0:F3) y (e3 i)‖^2) (λ _ _=>iN λ _=>sN _) (Finset.mem_univ j);have h4:=(qD us0).1;have py:energy (us0:F3)≤(6/5)*E:=by rw[<- hus0];exact hE_le t0 (e ⟨lR,ht0t⟩)
  linarith
 have D:=hRet t0 t ht0t F d N (λ σ hσ=>by ext x;dsimp only[F];rw[iNg hσ];rfl) h9 L (λ σ=>(B σ).1) g w C;set U:O:=∫ σ in Icc t0 t,(∫ x:R3,‖F σ x‖^r65)^r53
 have h6:0≤U:=sIN mIcc λ _ _ =>
  rNN (iN λ _=>rNN (nN _) _) _
 set m:ER:=(∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖o a x‖^6))^r3)^(1/2:O)
 have K:m≤eR ((C_H*(3*E))^(1/2:O)+(C_R*U)^(1/2:O)):=by
  have hm:∀ a∈Icc t0 t,(∫⁻ x:R3,eR (‖o a x‖^6))^r6 ≤ (∫⁻ x:R3,eR (‖c a x‖^6))^r6 +(∫⁻ x:R3,eR (‖d a x‖^6))^r6:=λ a hτ=>by
   refine wR (n.of_uncurry_left) (w.of_uncurry_left) λ x=>?_
   have pk:o a x=c a x+(-cI)*d a x:=by
    dsimp only[o,c,d,r,q4];rw[iP hτ,iP hτ]
    generalize s.u a (x+h • e3 j)=a1;generalize s.u a x=a2
    generalize q1 us0 (a-t0) (x+h • e3 j)=b1
    generalize q1 us0 (a-t0) x=b2
    rw[<- mAs (-cI) cI,neg_mul,Complex.I_mul_I,neg_neg,oM];ring
   rw[pk]
   calc
    ‖c a x+(-cI)*d a x‖≤‖c a x‖+‖(-cI)*d a x‖:=nA _ _
    _=‖c a x‖+‖d a x‖:=by rw[nM,norm_neg,cNI,oM]
  have p3:Msb (λ a:O=>(∫⁻ x:R3,eR (‖c a x‖^6))^(1/6:O)):=((eM ((cM n).pow_const 6)).lintegral_prod_right').pow_const _;have p9:Msb (λ a:O=>(∫⁻ x:R3,eR (‖d a x‖^6))^(1/6:O)):=((eM ((cM w).pow_const 6)).lintegral_prod_right').pow_const _;have P:=ENNReal.lintegral_Lp_add_le (μ:=vl.restrict (Icc t0 t)) p3.mA p9.mA (by norm_num:(1:O)≤2);dsimp only[Pi.add_apply] at P
  have hk:∀ f:O->F3,(∫⁻ a in Icc t0 t,((∫⁻ x:R3,eR (‖f a x‖^6))^r6)^(2:O)) = ∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖f a x‖^6))^r3:=λ f =>
   lC λ a=>by rw[<- eRM'];congr 1;norm_num
  rw[hk c,hk d] at P
  have hz:m≤(∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖c a x‖^6))^r3)^(1/2:O) +(∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖d a x‖^6))^r3)^(1/2:O):=by
   refine (eRLP (sLM mIcc λ a hτ=>?_)).trans P;have h1:=eRLP (hm a hτ) (by norm_num:(0:O)≤2);rwa [<- eRM',show (1/6:O)*2=1/3 by norm_num] at h1
  calc
   m
    ≤ eR (C_H*(3*E))^(1/2:O)+eR (C_R*U)^(1/2:O):=hz.trans (add_le_add (eRLP hg) (eRLP D))
   _=eR ((C_H*(3*E))^(1/2:O)+(C_R*U)^(1/2:O)):=by
     rw[eRp,
      eRp,
      eRa]
 have Q:m≠⊤:=ne_top_of_le_ne_top eNt K;set X:O:=m.toReal;have A:0≤X:=eTnn;have hr:eR X=m:=eRt Q;have ps:X≤(C_H*(3*E))^(1/2:O)+(C_R*U)^(1/2:O):=by rw[<- hr] at K;exact (eRle (by positivity)).mp K
 have h7:U≤(20*(3*E)^(2/5:O)*(2*ε1)^4*X^(1/5:O))^2:=by
  have ho:(5/4:O).HolderConjugate 5:=by constructor <;> norm_num
  have H:IgO (λ a:O=>∫ x:R3,‖s.u a x‖^10) (Icc t0 t) vl:=s.L10_loc.mono_set e
  have h5:eR U ≤ eR (400*(3*E)^(4/5:O)) *((eR ((2*ε1)^10))^(4/5:O)*(m^(2:O))^(1/5:O)):=by
   have p1:∀ a∈Icc t0 t,eR ((∫ x:R3,‖F a x‖^r65)^r53) ≤ eR (400*(3*E)^(4/5:O)) *(eR ((∫ x:R3,‖s.u a x‖^10)^(4/5:O)) *(∫⁻ x:R3,eR (‖o a x‖^6))^(1/15:O)):=λ a hτ=>by
    obtain ⟨us,hus⟩:=s.schwartz a (e hτ);have hw:energy (us:F3)≤(6/5)*E:=by rw[<- hus];exact hE_le a (e hτ)
    have hd:=(zn j hh us hE hw).2.2;have h8:(λ x:R3=>‖F a x‖^r65) = λ x=>‖q4 j h (λ y=>((‖(us:F3) y‖^4:O):Cc)*(us:F3) y) x‖^r65:=by ext x;dsimp only[F,q4,NL];rw[iP hτ,hus]
    have pg:(λ x:R3=>eR (‖o a x‖^6)) = λ x=>eR (‖q4 j h (us:F3) x‖^6):=by ext x;dsimp only[o];rw[iP hτ,hus]
    have S:Integrable (λ x:R3=>‖q4 j h (us:F3) x‖^6) vl:=zx j hh us;rw[h8,pg,<- eFi S (oF λ _=>pNN (nN _) 6),eRp (iN λ _=>pNN (nN _) 6) (by norm_num),<- eRm (rNN (iN λ _=>pNN (nN _) 10) _),<- eRm,<- mAs];refine eRl ?_;have pd:(∫ x:R3,‖s.u a x‖^10)=∫ x:R3,‖(us:F3) x‖^10:=by rw[hus]
    rw[pd];exact hd
   have pq:AEMeasurable (λ a:O=>eR ((∫ x:R3,‖s.u a x‖^10)^(4/5:O))) (vl.restrict (Icc t0 t)):=(H.aM.mA.pow_const _).ennreal_ofReal;have pp:Msb (λ a:O=>(∫⁻ x:R3,eR (‖o a x‖^6))^(1/15:O)):=((eM ((cM W).pow_const 6)).lintegral_prod_right').pow_const _
   calc
    eR U
     = ∫⁻ a in Icc t0 t,eR ((∫ x:R3,‖F a x‖^r65)^r53):=
      eFi g.integrableOn
       (oF λ _=>rNN (iN λ _=>rNN (nN _) _) _)
    _ ≤ eR (400*(3*E)^(4/5:O)) *
       ∫⁻ a in Icc t0 t,eR ((∫ x:R3,‖s.u a x‖^10)^(4/5:O)) *
        (∫⁻ x:R3,eR (‖o a x‖^6))^(1/15:O):=by
      rw[<- lCM _ _ eNt]
      exact sLM mIcc p1
    _ ≤ eR (400*(3*E)^(4/5:O)) *
       ((∫⁻ a in Icc t0 t,eR ((∫ x:R3,‖s.u a x‖^10)^(4/5:O))^(5/4:O))^(1/(5/4:O)) *
       (∫⁻ a in Icc t0 t,((∫⁻ x:R3,eR (‖o a x‖^6))^(1/15:O))^(5:O))^(1/(5:O))):=
      mM' lR (eHld (vl.restrict (Icc t0 t)) ho pq pp.mA)
    _ ≤ eR (400*(3*E)^(4/5:O)) *
       ((eR ((2*ε1)^10))^(4/5:O)*(m^(2:O))^(1/5:O)):=by
      refine mM' lR (mM' ?_ (le_of_eq ?_))
      ·rw[show (1:O)/(5/4:O)=4/5 by norm_num]
       refine eRLP ?_ (by norm_num)
       have pj:(∫⁻ a in Icc t0 t,eR ((∫ x:R3,‖s.u a x‖^10)^(4/5:O))^(5/4:O)) =
         eR (∫ a in Icc t0 t,∫ x:R3,‖s.u a x‖^10):=by
        rw[eFi H (oF λ _=>iN λ _=>pNN (nN _) 10)]
        refine lC λ a=>?_
        rw[eRp (rNN (iN λ _=>pNN (nN _) 10) _) (by norm_num),
         <- rRM (iN λ _=>pNN (nN _) 10),
         show (4/5:O)*(5/4:O)=1 by norm_num,rP1]
       rw[pj];exact eRl hY
      ·congr 1
       dsimp only[m]
       rw[<- eRM',show (1/2:O)*2=1 by norm_num,eR1']
       refine lC λ a=>?_
       rw[<- eRM'];congr 1;norm_num
  rw[<- hr,eRp,eRp A (by norm_num),eRp (rNN A _),<- eRm,<- eRm] at h5;refine ((eRle (by positivity)).mp h5).trans_eq ?_
  rw[<- rRN (2*ε1) 10,<- rRM (by positivity),
   show ((10:ℕ):O)*(4/5:O)=(8:ℕ) by norm_num,rRN,
   <- rRM A,show (2:O)*(1/5:O)=2/5 by norm_num,
   show (20*(3*E)^(2/5:O)*(2*ε1)^4*X^(1/5:O))^2 = 20^2*((3*E)^(2/5:O))^2*((2*ε1)^4)^2*(X^(1/5:O))^2 by ring,
   <- rRN ((3*E)^(2/5:O)) 2,<- rRM (by positivity),
   <- rRN (X^(1/5:O)) 2,<- rRM A,
   show (2/5:O)*((2:ℕ):O)=4/5 by norm_num,
   show (1/5:O)*((2:ℕ):O)=2/5 by norm_num]
  ring
 set V:O:=(C_H*(3*E))^(1/2:O);have hs:0<V:=by positivity
 have pc:X≤2*V:=by
  by_contra hgt;push_neg at hgt
  have hq:(C_R*U)^(1/2:O) ≤ C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*ε1)^4*X^(1/5:O)):=by
   rw[rMp hCR.le h6];refine mL ?_ (by positivity)
   calc
    U^(1/2:O)
     ≤ ((20*(3*E)^(2/5:O)*(2*ε1)^4*X^(1/5:O))^2)^(1/2:O):=rLP h6 h7 (by norm_num)
    _=20*(3*E)^(2/5:O)*(2*ε1)^4*X^(1/5:O):=by
      rw[<- rRN _ 2,<- rRM (by positivity),
       show ((2:ℕ):O)*(1/2:O)=1 by norm_num,rP1]
  have p0:X^(1/5:O)≤(2*V)^(1/5:O)*(X/(2*V)):=by
   have po:1≤X/(2*V):=(one_le_div (by positivity)).mpr hgt.le;have h1:(X/(2*V))^(1/5:O)≤X/(2*V):=(Real.rpow_le_rpow_of_exponent_le po (by norm_num:(1/5:O)≤1)).trans_eq (rP1 _);have h2:X^(1/5:O)=(2*V)^(1/5:O)*(X/(2*V))^(1/5:O):=by rw[<- rMp,mul_div_cancel₀ _ (by positivity)]
   rw[h2];exact mL h1 (by positivity)
  have pl:(C_R*U)^(1/2:O)≤X/2:=by
   calc
    (C_R*U)^(1/2:O)
     ≤ C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*ε1)^4*((2*V)^(1/5:O)*(X/(2*V)))):=hq.trans (mL (mL p0 (by positivity)) (by positivity))
    _=(C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*ε1)^4*(2*V)^(1/5:O)))*(X/(2*V)):=by ring
    _ ≤ V*(X/(2*V)):=mR hε1_small (by positivity)
    _=X/2:=by field_simp [hs.ne']
  linarith
 have J:U≤hy^2:=by refine h7.trans (pLP (by positivity) ?_ 2);exact mL (rLP A pc (by norm_num)) (by positivity)
 refine ⟨?_,?_,?_⟩
 ·
  have q:(∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (NL a) x‖^r65))^r53) = eR U:=by
   rw[eFi g.integrableOn (oF λ _=>rNN (iN λ _=>rNN (nN _) _) _)];refine sLMn mIcc λ a hτ=>?_;have h8:(λ x:R3=>‖F a x‖^r65)=λ x=>‖q4 j h (NL a) x‖^r65:=by ext x;dsimp only[F];rw[iP hτ]
   rw[<- h8.symm,<- eFi (by rw[<- h8];exact (B a).1) (oF λ _=>rNN (nN _) _),eRp (iN λ _=>rNN (nN _) _) (by norm_num)]
  rw[q];exact eRl J
 ·
  intro a hτ;have pa:=zB hCH hHom hτ.1 F (λ σ _=>h9 σ) (IntegrableOn.congr_fun (qo (IntegrableOn.mono_set ((qp j h hh).integrable_comp ((qV s).mono_set e)) (Icc_subset_Icc_right hτ.2))) (λ σ hσ=>by rw[(k σ ⟨hσ.1,hσ.2.trans hτ.2⟩).2]) mIcc) (λ σ _=>(B σ).1) (g.integrableOn.mono_set (Icc_subset_Icc_right hτ.2))
  have ht:∫⁻ x:R3,eR (‖q4 j h (r a) x‖^2) = eR (‖∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ))‖^2):=by
   have pr:=C a hτ;have h1:‖∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ))‖^2 = ‖q0 a (∫ σ in Icc t0 a,q0 (-σ) (q7 (F σ)))‖^2:=by rw[(q0 a).norm_map]
   rw[h1,qO,eFi (lpM _).norm.integrable_sq (oF λ _=>sN _)];refine (lCA (pr.mono λ x hx=>?_)).symm;rw[hx];dsimp only[d];rw[iP hτ,nM,cNI,oM]
  rw[ht];refine eRl (pa.trans (mL ?_ hCH.le))
  have hj:∫ σ in Icc t0 a,(∫ x:R3,‖F σ x‖^r65)^r53≤U:=
   setIntegral_mono_set g.integrableOn (oF λ _ =>
    rNN (iN λ _=>rNN (nN _) _) _)
    (oF (Icc_subset_Icc_right hτ.2))
  exact hj.trans J
 ·
  have q:(∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (r a) x‖^6))^r3) = ∫⁻ a in Icc t0 t,(∫⁻ x:R3,eR (‖d a x‖^6))^r3:=by refine sLMn mIcc λ a hτ=>?_;congr 1;refine lC λ x=>?_;dsimp only[d];rw[iP hτ,nM,cNI,oM]
  rw[q];exact D.trans (eRl (mL J hCR.le))
set_option maxHeartbeats 1200000 in
lemma zd {C_H C_R:O} (hCH:0<C_H) (hCR:0<C_R)
  {l E B_Z:O} (hl:0<l) (hE:0<E) (hBZ:0≤B_Z)
  (s:Sln l) {t0 t:O} (ht0:-l≤t0) (ht0t:t0≤t) (htl:t≤l)
  (us0:S3)
  (hboot:∀ (j:J3) (h:O),0<h ->
   let NL:O->F3:=λ b x=>((‖s.u b x‖^4:O):Cc)*s.u b x;let e:O->F3:=λ b x=>s.u b x-q1 us0 (b-t0) x
   (∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (NL b) x‖^r65))^r53 ≤ eR (B_Z^2)) /\
   (∀ b∈Icc t0 t,∫⁻ x:R3,eR (‖q4 j h (e b) x‖^2)≤eR (C_H*B_Z^2)) /\
   (∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖q4 j h (e b) x‖^6))^r3 ≤ eR (C_R*B_Z^2))):
  let NL:O->F3:=λ b x=>((‖s.u b x‖^4:O):Cc)*s.u b x;let e:O->F3:=λ b x=>s.u b x-q1 us0 (b-t0) x;let d:J3->O->F3:=λ j b x=>fderiv O (s.u b) x (e3 j)-q2 us0 j (b-t0) x;let U:O:=∫ z:R3,‖(wz:F3) z‖
  (∀ j:J3,IgO (λ b:O=>(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53) (Icc t0 t) vl /\∫ b in Icc t0 t,(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53≤B_Z^2) /\
  (∀ b∈Icc t0 t,∀ j:J3,∫ x:R3,‖d j b x‖^2≤C_H*B_Z^2) /\
  ((∫⁻ b in Icc t0 t,∫⁻ x:R3,eR (‖e b x‖^10))^rT ≤ eR ((20/3:O)*U*6*(C_H^(2/5:O)*C_R^rT)*B_Z)):=by
 intro NL e d U;have pd:0≤U:=iN λ _=>nN _;have C:Icc t0 t ⊆ Icc (-l) l:=λ b hτ=>⟨ht0.trans hτ.1,hτ.2.trans htl⟩;have k:∀ m:ℕ,(0:O)<((m:O)+1)⁻¹:=λ m=>by positivity
 have Q:Tendsto (λ m:ℕ=>((m:O)+1)⁻¹) atTop (𝓝 (0:O)):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have F:∀ {g:F3} {x:R3} (hg:DifferentiableAt O g x) (j:J3),Tendsto (λ m:ℕ=>q4 j ((m:O)+1)⁻¹ g x) atTop (𝓝 (fderiv O g x (e3 j))):=λ {g x} hg j=>by
  have hd:HD (λ r:O=>g (x+r • e3 j)) (fderiv O g x (e3 j)) 0:=by
   have h1:HD (λ r:O=>x+r • e3 j) (e3 j) 0:=by simpa using (hDI (0:O)).smul_const (e3 j) |>.const_add x
   have pj:HasFDerivAt g (fderiv O g x) (x+(0:O) • e3 j):=by rw[zero_smul,add_zero];exact hg.hasFDerivAt
   exact pj.comp_hasDerivAt 0 h1
  have K:=hd.tendsto_slope_zero_right;have X:=K.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Q (oF λ m=>mem_Ioi.mpr (k m)));refine X.congr λ m=>?_;dsimp only[Function.comp,slope,vsub_eq_sub,q4];rw[zero_add,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_inv]
 have B:CO (uncurry s.u) (Icc t0 t ×ˢ univ):=s.smooth.continuousOn.mono (prod_mono_left C);have J:CO (uncurry NL) (Icc t0 t ×ˢ univ):=(cOR.comp_continuousOn (B.norm.pow 4)).mul B
 have hm:∀ j:J3,IgO (λ b:O=>(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53) (Icc t0 t) vl /\∫ b in Icc t0 t,(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53≤B_Z^2:=λ j=>by
  have H:∀ b∈Icc t0 t,∀ x:R3,DifferentiableAt O (NL b) x:=λ b hτ x=>by
   obtain ⟨us,hus⟩:=s.schwartz b (C hτ);have o:NL b=λ y=>((‖(us:F3) y‖^4:O):Cc)*(us:F3) y:=by ext y;dsimp only[NL];rw[hus]
   rw[o]
   have h1:ContDiff O 1 (λ y:R3=>((‖(us:F3) y‖^4:O):Cc)):=by
    have pf:ContDiff O 1 (λ y:R3=>‖(us:F3) y‖^2):=((contDiff_norm_sq O).comp us.smooth').of_le (by simp)
    have h4:ContDiff O 1 (λ y:R3=>‖(us:F3) y‖^4):=by
     have p9:(λ y:R3=>‖(us:F3) y‖^4)=λ y=>(‖(us:F3) y‖^2)^2:=by ext y;ring
     rw[p9];exact pf.pow 2
    exact (cORL.contDiff.of_le (by exact_mod_cast le_top)).comp h4
   exact (h1.differentiable (by norm_num) x).mul (us.smooth'.differentiable (by simp) x)
  have v:∀ m:ℕ,Msb (λ p:O × R3 =>
    (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
     eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) p):=λ m=>by
   have hc:CO (λ q:O × R3=>eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (Icc t0 t ×ˢ univ):=by
    have hz:CO (λ q:O × R3=>uncurry NL (q.1,q.2+((m:O)+1)⁻¹ • e3 j)) (Icc t0 t ×ˢ univ):=J.comp (cFst.prodMk (cSnd.add cC)).continuousOn (λ q hq=>⟨hq.1,mU _⟩);exact eOR.comp_continuousOn (((hz.sub J).const_mul _).norm.rpow_const (λ _ _=>Or.inr (by norm_num)))
   exact qf (mIcc.prod mUn) hc
  have W:∀ b∈Icc t0 t,(∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^r65))^r53 ≤ liminf (λ m:ℕ=>(∫⁻ x:R3,eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65))^r53) atTop:=λ b hτ=>by
   have M:∀ x:R3,Tendsto (λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65)) atTop (𝓝 (eR (‖fderiv O (NL b) x (e3 j)‖^r65))):=λ x =>
    (eOR.comp ((cN.rpow_const (λ _=>Or.inr (by norm_num))))).continuousAt.tendsto.comp (F (H b hτ x) j)
   have P:∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^r65) ≤ liminf (λ m:ℕ=>∫⁻ x:R3,eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65)) atTop:=by
    have o:(λ x:R3=>eR (‖fderiv O (NL b) x (e3 j)‖^r65)) = λ x=>liminf (λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65)) atTop:=funext λ x=>(M x).liminf_eq.symm;rw[o];refine lintegral_liminf_le λ m=>?_
    have h1:Msb (λ x:R3=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x)):=
     (v m).comp (mC.prodMk mId)
    have h2:(λ x:R3=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x)) =
      λ x=>eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65):=
     funext λ x=>iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩) _
    rwa [<- h2]
   calc
    (∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^r65))^r53
     ≤ (liminf (λ m:ℕ=>∫⁻ x:R3,eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65)) atTop)^r53:=eRLP P
    _=liminf (λ m:ℕ=>(∫⁻ x:R3,eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65))^r53) atTop:=by
      change ENNReal.orderIsoRpow (5/3) (by norm_num) (liminf _ atTop) =
       liminf (λ m:ℕ=>ENNReal.orderIsoRpow (5/3) (by norm_num) _) atTop
      refine OrderIso.liminf_apply (ENNReal.orderIsoRpow (5/3) (by norm_num)) ?_ ?_ ?_ ?_ <;> isBoundedDefault
  have n:∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^r65))^r53 ≤ eR (B_Z^2):=by
   calc
    ∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^r65))^r53
     ≤ ∫⁻ b in Icc t0 t,liminf (λ m:ℕ=>(∫⁻ x:R3,
       (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
        eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x))^r53) atTop:=by
      refine sLM mIcc λ b hτ=>(W b hτ).trans_eq ?_
      congr 1;ext m;congr 1;refine lC λ x=>?_
      rw[iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩)]
    _ ≤ liminf (λ m:ℕ=>∫⁻ b in Icc t0 t,(∫⁻ x:R3,
       (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
        eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x))^r53) atTop:=
      lintegral_liminf_le λ m=>((v m).lintegral_prod_right').pow_const _
    _ ≤ eR (B_Z^2):=by
      refine liminf_le_of_frequently_le' (oF λ m=>?_).frequently
      have hb:=(hboot j ((m:O)+1)⁻¹ (k m)).1
      refine le_trans (le_of_eq ?_) hb
      refine sLMn mIcc λ b hτ=>?_
      congr 1;refine lC λ x=>?_
      rw[iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩)]
  have A:∀ b∈Icc t0 t,Integrable (λ x:R3=>‖fderiv O (NL b) x (e3 j)‖^r65) vl:=λ b hτ=>by
   obtain ⟨us,hus⟩:=s.schwartz b (C hτ);set he:S3:=wG us;have hn:NL b=(he:F3):=funext λ x=>by dsimp only[he,NL];rw[hus,wV]
   set hx:S3:=lDo (e3 j) he;have p4:(λ x:R3=>‖fderiv O (NL b) x (e3 j)‖^r65)=λ x=>‖(hx:F3) x‖^r65:=by ext x;rw[hn,lDaf (e3 j) he x]
   rw[p4];exact ws hx
  have h5:ASM (λ b:O=>(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53) (vl.restrict (Icc t0 t)):=by
   have N:Msb (λ p:O × R3=>liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) p) atTop):=
    Measurable.liminf v
   have p8:Msb (λ b:O=>((∫⁻ x:R3,liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x)) atTop).toReal)^r53):=
    (ENNReal.measurable_toReal.comp N.lintegral_prod_right').pow_const _
   refine p8.aM.congr ?_;filter_upwards [aRM mIcc] with b hτ;congr 1
   have p5:(∫⁻ x:R3,liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x)) atTop) =
     eR (∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65):=by
    rw[eFi (A b hτ) (oF λ _=>rNN (nN _) _)];refine lC λ x=>?_
    have M:Tendsto (λ m:ℕ=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x))
      atTop (𝓝 (eR (‖fderiv O (NL b) x (e3 j)‖^r65))):=by
     have o:(λ m:ℕ=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
       eR (‖q4 j ((m:O)+1)⁻¹ (NL q.1) q.2‖^r65)) (b,x)) =
       λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (NL b) x‖^r65):=
      funext λ m=>iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩) _
     rw[o];exact (eOR.comp (cN.rpow_const (λ _=>Or.inr (by norm_num)))).continuousAt.tendsto.comp (F (H b hτ x) j)
    exact M.liminf_eq
   rw[p5,toR (iN λ _=>rNN (nN _) _)]
  have R:∫⁻ b in Icc t0 t,eR ((∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^(6/5:O))^(5/3:O)) = ∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖fderiv O (NL b) x (e3 j)‖^(6/5:O)))^(5/3:O):=by refine sLMn mIcc λ b hτ=>?_;rw[<- eFi (A b hτ) (oF λ _=>rNN (nN _) _),eRp (iN λ _=>rNN (nN _) _) (by norm_num)]
  have T:IgO (λ b:O=>(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53) (Icc t0 t) vl:=by
   refine ⟨h5,?_⟩;rw[hasFiniteIntegral_iff_enorm]
   have o:∫⁻ b in Icc t0 t,‖(∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53‖ₑ = ∫⁻ b in Icc t0 t,eR ((∫ x:R3,‖fderiv O (NL b) x (e3 j)‖^r65)^r53):=
    lC λ b=>by rw[<- eRN,rN (rNN (iN λ _=>rNN (nN _) _) _)]
   rw[o,R];exact n.trans_lt ENNReal.ofReal_lt_top
  refine ⟨T,?_⟩
  rw[<- R,<- eFi T (oF λ _ =>
   rNN (iN λ _=>rNN (nN _) _) _)] at n
  exact (eRle (sN _)).mp n
 have w:∀ b∈Icc t0 t,∀ (j:J3) (x:R3),Tendsto (λ m:ℕ=>q4 j ((m:O)+1)⁻¹ (e b) x) atTop (𝓝 (d j b x)):=λ b hτ j x=>by
  obtain ⟨usτ,husτ⟩:=s.schwartz b (C hτ);have pl:Tendsto (λ m:ℕ=>q4 j ((m:O)+1)⁻¹ (s.u b) x) atTop (𝓝 (fderiv O (s.u b) x (e3 j))):=F (by rw[husτ];exact usτ.smooth'.differentiable (by simp) x) j
  have pk:Tendsto (λ m:ℕ=>q4 j ((m:O)+1)⁻¹ (q1 us0 (b-t0)) x) atTop (𝓝 (q2 us0 j (b-t0) x)):=by
   have pi:=qS us0 j (b-t0) x;have K:=pi.tendsto_slope_zero_right;have X:=K.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Q (oF λ m=>mem_Ioi.mpr (k m)));refine X.congr λ m=>?_;dsimp only[Function.comp,slope,vsub_eq_sub,q4];rw[zero_add,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_inv]
  refine (pl.sub pk).congr λ m=>?_;dsimp only[q4,e];ring
 have i:∀ b∈Icc t0 t,∀ j:J3,∫⁻ x:R3,eR (‖d j b x‖^2)≤eR (C_H*B_Z^2) /\∫ x:R3,‖d j b x‖^2≤C_H*B_Z^2:=λ b hτ j=>by
  have L:∫⁻ x:R3,eR (‖d j b x‖^2)≤eR (C_H*B_Z^2):=by
   have p6:∀ x:R3,Tendsto (λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (e b) x‖^2)) atTop (𝓝 (eR (‖d j b x‖^2))):=λ x =>
    (eOR.comp (cN.pow 2)).continuousAt.tendsto.comp (w b hτ j x)
   have o:(λ x:R3=>eR (‖d j b x‖^2)) = λ x=>liminf (λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (e b) x‖^2)) atTop:=funext λ x=>(p6 x).liminf_eq.symm;rw[o]
   calc
    ∫⁻ x:R3,liminf (λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (e b) x‖^2)) atTop
     ≤ liminf (λ m:ℕ=>∫⁻ x:R3,eR (‖q4 j ((m:O)+1)⁻¹ (e b) x‖^2)) atTop:=by
      refine lintegral_liminf_le λ m=>?_
      obtain ⟨usτ,husτ⟩:=s.schwartz b (C hτ)
      have hw:Continuous (e b):=by
       have:e b=λ y=>(usτ:F3) y-q1 us0 (b-t0) y:=by ext y;dsimp only[e];rw[husτ]
       rw[this];exact usτ.continuous.sub (qk us0 (b-t0))
      exact eOR.ms.comp
       ((cC.mul ((hw.comp (cId.add cC)).sub hw)).norm.pow 2).ms
    _ ≤ eR (C_H*B_Z^2):=liminf_le_of_frequently_le' (oF λ (m:ℕ)=>(hboot j ((m:O)+1)⁻¹ (k m)).2.1 b hτ).frequently
  have h7:Integrable (λ x:R3=>‖d j b x‖^2) vl:=by
   obtain ⟨usτ,husτ⟩:=s.schwartz b (C hτ);set G:S3:=lDo (e3 j) usτ
   have h1:Integrable (λ x:R3=>‖fderiv O (s.u b) x (e3 j)‖^2) vl:=by
    have o:(λ x:R3=>‖fderiv O (s.u b) x (e3 j)‖^2)=λ x=>‖(G:F3) x‖^2:=by ext x;rw[husτ,lDaf (e3 j) usτ x]
    rw[o];exact (G.memLp 2 vl).norm.integrable_sq
   have h2:Integrable (λ x:R3=>‖q2 us0 j (b-t0) x‖^2) vl:=by
    obtain ⟨_,_,hD1⟩:=ww us0 j;exact (hD1 (b-t0)).1
   refine ((h1.add h2).const_mul 2).mono' ?_ (oF λ x=>?_)
   ·have pm:Continuous (λ x:R3=>fderiv O (s.u b) x (e3 j)):=by
     have:(λ x:R3=>fderiv O (s.u b) x (e3 j))=(G:F3):=funext λ x=>by rw[husτ,lDaf (e3 j) usτ x]
     rw[this];exact G.continuous
    exact ((pm.sub (qC us0 j (b-t0))).norm.pow 2).aM
   ·rw[rN (sN _),Pi.add_apply]
    have po:‖d j b x‖≤‖fderiv O (s.u b) x (e3 j)‖+‖q2 us0 j (b-t0) x‖:=nS _ _;nlinarith [sN (‖fderiv O (s.u b) x (e3 j)‖-‖q2 us0 j (b-t0) x‖),nN (d j b x)]
  refine ⟨L,?_⟩;rw[<- eFi h7 (oF λ _=>sN _)] at L;exact (eRle (by positivity)).mp L
 have hk:∀ b∈Icc t0 t,∀ j:J3,∫ x:R3,‖d j b x‖^2≤C_H*B_Z^2:=λ b hτ j=>(i b hτ j).2
 have hj:(∫⁻ b in Icc t0 t,∫⁻ x:R3,eR (‖e b x‖^10))^rT ≤ eR ((20/3:O)*U*6*(C_H^(2/5:O)*C_R^rT)*B_Z):=by
  have Y:CO (uncurry e) (Icc t0 t ×ˢ univ):=B.sub ((qe us0).comp ((cFst.sub cC).prodMk cSnd)).continuousOn
  have D:∀ (j:J3) (m:ℕ),Msb (λ p:O × R3 =>
    (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
     eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) p):=λ j m=>by
   have hc:CO (λ q:O × R3=>eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (Icc t0 t ×ˢ univ):=by
    have hz:CO (λ q:O × R3=>uncurry e (q.1,q.2+((m:O)+1)⁻¹ • e3 j)) (Icc t0 t ×ˢ univ):=Y.comp (cFst.prodMk (cSnd.add cC)).continuousOn (λ q hq=>⟨hq.1,mU _⟩);exact eOR.comp_continuousOn (((hz.sub Y).const_mul _).norm.pow 6)
   exact qf (mIcc.prod mUn) hc
  have S:∀ (j:J3) (b:O),b∈Icc t0 t->∀ x:R3,Tendsto (λ m:ℕ=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
     eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x))
     atTop (𝓝 (eR (‖d j b x‖^6))):=λ j b hτ x=>by
   have h1:(λ m:ℕ=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
     eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x)) =
     λ m:ℕ=>eR (‖q4 j ((m:O)+1)⁻¹ (e b) x‖^6):=
    funext λ m=>iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩) _
   rw[h1];exact (eOR.comp (cN.pow 6)).continuousAt.tendsto.comp (w b hτ j x)
  have hr:∀ j:J3,∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3 ≤ eR (C_R*B_Z^2):=λ j=>by
   have v:=D j
   have h6:∀ b∈Icc t0 t,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3 ≤ liminf (λ m:ℕ=>(∫⁻ x:R3,(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x))^r3) atTop:=λ b hτ=>by
    have P:∫⁻ x:R3,eR (‖d j b x‖^6) ≤ liminf (λ m:ℕ=>∫⁻ x:R3,(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
       eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x)) atTop:=by
     have o:(λ x:R3=>eR (‖d j b x‖^6)) = λ x=>liminf (λ m:ℕ=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
        eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x)) atTop:=
      funext λ x=>(S j b hτ x).liminf_eq.symm
     rw[o];exact lintegral_liminf_le λ m:ℕ=>(v m).comp (mC.prodMk mId)
    refine (eRLP P).trans_eq ?_;change ENNReal.orderIsoRpow (1/3) (by norm_num) (liminf _ atTop) = liminf (λ m:ℕ=>ENNReal.orderIsoRpow (1/3) (by norm_num) _) atTop;refine OrderIso.liminf_apply (ENNReal.orderIsoRpow (1/3) (by norm_num)) ?_ ?_ ?_ ?_ <;> isBoundedDefault
   calc
    ∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3
     ≤ ∫⁻ b in Icc t0 t,liminf (λ m:ℕ=>(∫⁻ x:R3,(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
       eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x))^r3) atTop:=
      sLM mIcc h6
    _ ≤ liminf (λ m:ℕ=>∫⁻ b in Icc t0 t,(∫⁻ x:R3,(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
       eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (b,x))^r3) atTop:=
      lintegral_liminf_le λ m=>((v m).lintegral_prod_right').pow_const _
    _ ≤ eR (C_R*B_Z^2):=by
      refine liminf_le_of_frequently_le' (oF λ m=>?_).frequently
      refine le_trans (le_of_eq ?_) (hboot j ((m:O)+1)⁻¹ (k m)).2.2
      refine sLMn mIcc λ b hτ=>?_
      congr 1;refine lC λ x=>?_
      rw[iM (show (b,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩)]
  have hi:∀ b∈Icc t0 t,∫⁻ x:R3,eR (‖e b x‖^10) ≤ eR (((20/3:O)*U*3)^10*(C_H*B_Z^2)^4) *∑ j:J3,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3:=λ b hτ=>by
   obtain ⟨usτ,husτ⟩:=s.schwartz b (C hτ);set Fv:F3:=λ c=>((𝓕 usτ:S3):F3) c-q3 (b-t0) c*((𝓕 us0:S3):F3) c;have Z:ContDiff O wI Fv:=(𝓕 usτ).smooth'.sub ((wC (b-t0)).mul (𝓕 us0).smooth');have h9:Integrable Fv vl:=(𝓕 usτ).integrable.sub ((𝓕 us0).integrable.norm.mono' ((q9 _).aM.mul (𝓕 us0).continuous.aM) (oF λ c=>by rw[nM,qa,oM]))
   have h3:∀ j:J3,Integrable (λ c:R3=>((2*π*c j:O):Cc)*cI*Fv c) vl:=λ j=>by
    have pa:=((𝓕 usτ).integrable_pow_mul vl 1).add ((𝓕 us0).integrable_pow_mul vl 1) |>.const_mul (2*π);refine pa.mono' (((cOR.comp (cC.mul (EuclideanSpace.proj j).continuous)).mul cC).mul Z.continuous).aM (oF λ c=>?_);rw[nM,nM,cNI,mO,cNR,rNA,abs_mul,aOP (by positivity:0<2*π),mAs];refine mL ?_ (by positivity);have pe:|c j|≤‖c‖:=by have:=pNL c j;rwa [rNA] at this
    have ht:‖Fv c‖≤‖((𝓕 usτ:S3):F3) c‖+‖((𝓕 us0:S3):F3) c‖:=by
     dsimp only[Fv]
     calc
      ‖((𝓕 usτ:S3):F3) c-q3 (b-t0) c*((𝓕 us0:S3):F3) c‖
       ≤ ‖((𝓕 usτ:S3):F3) c‖+‖q3 (b-t0) c*((𝓕 us0:S3):F3) c‖:=nS _ _
      _=_:=by rw[nM,qa,oM]
    simp only[Pi.add_apply,pow_one]
    calc
     |c j| * ‖Fv c‖≤‖c‖*(‖((𝓕 usτ:S3):F3) c‖+‖((𝓕 us0:S3):F3) c‖):=mul_le_mul pe ht (nN _) (nN _)
     _=‖c‖*‖((𝓕 usτ:S3):F3) c‖+‖c‖*‖((𝓕 us0:S3):F3) c‖:=by ring
   have hy:∀ x:R3,e b x=𝓕⁻ Fv x:=λ x=>by
    dsimp only[e,q1,Fv]
    have hf:s.u b x=∫ c:R3,fC ⟪c,x⟫_ℝ • ((𝓕 usτ:S3):F3) c:=by
     rw[husτ];have h1:(usτ:F3) x=(𝓕⁻ (𝓕 usτ):S3) x:=by rw[FourierTransform.fourierInv_fourier_eq]
     rw[h1,congrFun (SchwartzMap.fourierInv_coe _) x,fIv]
    rw[hf,fIv]
    have h1:Integrable (λ c:R3=>fC ⟪c,x⟫_ℝ • ((𝓕 usτ:S3):F3) c) vl:=
     (𝓕 usτ).integrable.norm.mono' ((cfC.comp (cId.inner cC)).aM.smul (𝓕 usτ).continuous.aM) (oF λ c=>by
       rw[cSmd,nM,q8,oM])
    have h2:Integrable (λ c:R3=>fC ⟪c,x⟫_ℝ • (q3 (b-t0) c*((𝓕 us0:S3):F3) c)) vl:=
     (𝓕 us0).integrable.norm.mono' ((cfC.comp (cId.inner cC)).aM.smul ((q9 _).aM.mul (𝓕 us0).continuous.aM)) (oF λ c=>by
       rw[cSmd,nM,q8,oM,nM,qa,oM])
    rw[<- integral_sub h1 h2];refine iCA (oF λ c=>by dsimp only;rw[smul_sub])
   have hp:∀ (j:J3) (x:R3),d j b x=𝓕⁻ (λ c=>((2*π*c j:O):Cc)*cI*Fv c) x:=λ j x=>by
    dsimp only[d,q2,Fv];set G:S3:=lDo (e3 j) usτ
    have h8:fderiv O (s.u b) x (e3 j)=∫ c:R3,fC ⟪c,x⟫_ℝ • (((2*π*c j:O):Cc)*cI*((𝓕 usτ:S3):F3) c):=by
     rw[husτ,<- lDaf (e3 j) usτ x];have h1:(G:F3) x=(𝓕⁻ (𝓕 G):S3) x:=by rw[FourierTransform.fourierInv_fourier_eq]
     rw[h1,congrFun (SchwartzMap.fourierInv_coe _) x,fIv];refine iCA (oF λ c=>?_);dsimp only;congr 1;rw[sFC];have p2:(G:F3)=λ y=>fderiv O (usτ:F3) y (e3 j):=funext λ y=>lDaf (e3 j) usτ y;rw[p2,qA usτ j c,sFC]
    rw[h8,fIv]
    have ph:Integrable (λ c:R3=>fC ⟪c,x⟫_ℝ • (((2*π*c j:O):Cc)*cI*((𝓕 usτ:S3):F3) c)) vl:=
     (qK usτ j x 0).congr (oF λ c=>by
      dsimp only[q3];simp)
    have pg:=qK us0 j x (b-t0);rw[<- integral_sub ph pg];refine iCA (oF λ c=>?_);dsimp only;simp only[cSmd];ring
   have p3:=we Z h9 h3 hy hp;have hv:=eRLP p3 (by norm_num:(0:O)≤10);rw[<- eRM',show (1/10:O)*10=1 by norm_num,eR1',eRMp _ _] at hv
   set a:J3->ER:=λ j=>(∫⁻ x:R3,eR (‖d j b x‖^r30))^(13/30:O);have hh:=zS a
   have V:∀ j:J3,(a j)^(10:O) ≤ eR ((C_H*B_Z^2)^4)*(∫⁻ x:R3,eR (‖d j b x‖^6))^r3:=λ j=>by
    dsimp only[a];rw[<- eRM',show (13/30:O)*10=13/3 by norm_num]
    have p1:Continuous (d j b):=by
     set G:S3:=lDo (e3 j) usτ
     have:d j b=λ x=>(G:F3) x-q2 us0 j (b-t0) x:=by ext x;dsimp only[d];rw[husτ,lDaf (e3 j) usτ x]
     rw[this];exact G.continuous.sub (qC us0 j (b-t0))
    have hs:∫⁻ x:R3,eR (‖d j b x‖^2)≤eR (C_H*B_Z^2):=(i b hτ j).1;exact ze p1.ms (by positivity) hs
   calc
    ∫⁻ x:R3,eR (‖e b x‖^10)
     ≤ eR ((20/3:O)*U)^(10:O)*(eR ((3:O)^10)*∑ j:J3,(a j)^(10:O)):=hv.trans (mM' lR hh)
    _ ≤ eR ((20/3:O)*U)^(10:O) *
       (eR ((3:O)^10) *
        ∑ j:J3,eR ((C_H*B_Z^2)^4)*(∫⁻ x:R3,eR (‖d j b x‖^6))^r3):=
      mM' lR (mM' lR (fSL λ j _=>V j))
    _=eR (((20/3:O)*U*3)^10*(C_H*B_Z^2)^4) *
       ∑ j:J3,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3:=by
      rw[<- fMS,<- mAs,<- mAs,
       eRp,
       show (10:O)=(10:ℕ) by norm_num,rRN,
       <- eRm,<- mP,<- eRm]
  have ho:∀ j:J3,Msb (λ b:O =>
    (Icc t0 t).indicator (λ τ'=>(∫⁻ x:R3,eR (‖d j τ' x‖^6))^r3) b):=λ j=>by
   have N:Msb (λ p:O × R3=>liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) p) atTop):=Measurable.liminf (D j)
   have pp:Msb (λ b:O=>(Icc t0 t).indicator (λ τ'=>(∫⁻ x:R3,liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (τ',x)) atTop)^r3) b):=
    ((N.lintegral_prod_right').pow_const _).indicator mIcc
   have p0:(λ b:O=>(Icc t0 t).indicator (λ τ'=>(∫⁻ x:R3,liminf (λ m:ℕ =>
     (Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q:O × R3 =>
      eR (‖q4 j ((m:O)+1)⁻¹ (e q.1) q.2‖^6)) (τ',x)) atTop)^r3) b) =
     λ b=>(Icc t0 t).indicator (λ τ'=>(∫⁻ x:R3,eR (‖d j τ' x‖^6))^r3) b:=by
    ext b
    by_cases hτ:b∈Icc t0 t
    ·rw[iM hτ,iM hτ]
     congr 1;exact lC λ x=>(S j b hτ x).liminf_eq
    ·rw[iNM hτ,iNM hτ]
   rwa [<- p0]
  have hu:∫⁻ b in Icc t0 t,∫⁻ x:R3,eR (‖e b x‖^10) ≤ eR (((20/3:O)*U*6*(C_H^(2/5:O)*C_R^rT)*B_Z)^10):=by
   calc
    ∫⁻ b in Icc t0 t,∫⁻ x:R3,eR (‖e b x‖^10)
     ≤ ∫⁻ b in Icc t0 t,eR (((20/3:O)*U*3)^10*(C_H*B_Z^2)^4) *
       ∑ j:J3,(Icc t0 t).indicator (λ τ'=>(∫⁻ x:R3,eR (‖d j τ' x‖^6))^r3) b:=by
      refine sLM mIcc λ b hτ=>(hi b hτ).trans_eq ?_
      congr 1;refine fSC rfl λ j _=>by rw[iM hτ]
    _=eR (((20/3:O)*U*3)^10*(C_H*B_Z^2)^4) *
       ∑ j:J3,∫⁻ b in Icc t0 t,(∫⁻ x:R3,eR (‖d j b x‖^6))^r3:=by
      rw[lCM _ _ eNt,lintegral_finset_sum Finset.univ λ j _=>ho j]
      congr 1;refine fSC rfl λ j _=>sLMn mIcc λ b hτ=>iM hτ _
    _ ≤ eR (((20/3:O)*U*3)^10*(C_H*B_Z^2)^4) *
       ∑ _j:J3,eR (C_R*B_Z^2):=
      mM' lR (fSL λ j _=>hr j)
    _ ≤ eR (((20/3:O)*U*6*(C_H^(2/5:O)*C_R^rT)*B_Z)^10):=by
      rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
       show ((3:ℕ):ER)=eR 3 by norm_num,
       <- eRm,<- eRm]
      refine eRl ?_
      have pb:((20/3:O)*U*6*(C_H^(2/5:O)*C_R^rT)*B_Z)^10 =
        ((20/3:O)*U*3)^10*(2^10*(C_H^4*C_R)*B_Z^10):=by
       simp only[mP]
       rw[<- rRN (C_H^(2/5:O)) 10,<- rRM hCH.le,
        <- rRN (C_R^rT) 10,<- rRM hCR.le,
        show (2/5:O)*((10:ℕ):O)=(4:ℕ) by norm_num,
        show (1/10:O)*((10:ℕ):O)=1 by norm_num,
        rRN,rP1]
       ring
      rw[pb]
      have hL:(((20/3:O)*U*3)^10*(C_H*B_Z^2)^4)*(3*(C_R*B_Z^2)) =
        ((20/3:O)*U*3)^10*(3*(C_H^4*C_R)*B_Z^10):=by ring
      rw[hL]
      refine mL ?_ (by positivity)
      have:0≤(C_H^4*C_R)*B_Z^10:=by positivity
      nlinarith
  have p7:=eRLP hu (by norm_num:(0:O)≤1/10);refine p7.trans_eq ?_
  rw[eRp,<- rRN _ 10,<- rRM (by positivity),
   show ((10:ℕ):O)*(1/10:O)=1 by norm_num,rP1]
 exact ⟨hm,hk,hj⟩
lemma zr {E:O} (hE:0<E) (us:S3)
  (huE:(4/5)*E≤energy (us:F3)):
  min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6)) ≤ ∑ j:J3,∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2:=by
 set K:O:=∑ j:J3,∫ y:R3,‖fderiv O (us:F3) y (e3 j)‖^2;have i:0≤K:=fSN λ _ _=>iN λ _=>sN _
 have h:∫ y:R3,‖(us:F3) y‖^6≤(4*3)^6*K^3:=by
  have d:=wQ us;have e:=wY us;have b:(∫ x:R3,∑ j:J3,‖fderiv O (us:F3) x (e3 j)‖^2)=K:=intFS Finset.univ λ j _=>e j;rw[b,show (4:O)^6*3^6=(4*3)^6 by ring] at d
  exact d
 have k:energy (us:F3)=(1/2)*K+(1/6)*∫ y:R3,‖(us:F3) y‖^6:=by
  have a:=wY us;have c:Integrable (λ y:R3=>‖(us:F3) y‖^6) vl:=wf us (by norm_num);dsimp only[energy,K];rw[integral_add ((iFS Finset.univ λ j _=>a j).const_mul _) (c.const_mul _),iCM,iCM,intFS Finset.univ λ j _=>a j]
 by_cases hK1:1≤K
 ·exact (min_le_left _ _).trans hK1
 ·push_neg at hK1
  have m:K^3≤K:=by nlinarith [sN K]
  have l:(4/5)*E≤(1/2+(1/6)*(4*3)^6)*K:=by nlinarith
  have g:(4/5)*E/(1/2+(1/6)*(4*3)^6)≤K:=(div_le_iff₀ (by norm_num:(0:O)<1/2+(1/6)*(4*3)^6)).mpr (by linarith);exact (min_le_right _ _).trans g
lemma wT {E R_val b N0 Nτ:O}
  (hE:0<E) (hR:1≤R_val) (hN0:0<N0) (hNτ:0<Nτ)
  (us0 usτ:S3) (Δt:O)
  (hE0:(4/5)*E≤energy (us0:F3))
  (hη_small:b≤(min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2)/16)
  (hclose:∑ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j Δt x‖^2 ≤ (2*π)^2*((min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2)/16))
  (hloc0:∫ a in {a:R3 | ‖a‖≤N0/R_val ∨ R_val*N0≤‖a‖},‖a‖^2*‖𝓕 (us0:F3) a‖^2≤b)
  (hlocτ:∫ a in {a:R3 | ‖a‖≤Nτ/R_val ∨ R_val*Nτ≤‖a‖},‖a‖^2*‖𝓕 (usτ:F3) a‖^2≤b):
  N0/R_val^2≤Nτ:=by
 set e:O:=min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2
 have P:0<e:=by
  have Z:0 < min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6)):=lt_min one_pos (div_pos (by positivity) (by norm_num));positivity
 have C:e≤∫ a:R3,‖a‖^2*‖𝓕 (us0:F3) a‖^2:=by
  have L:=zr hE us0 hE0;rw[w5 us0] at L;dsimp only[e];exact (div_le_iff₀ (by positivity:(0:O)<(2*π)^2)).mpr (by linarith)
 have c:=z2
 have d:Integrable (λ a:R3=>‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2) vl:=by
  refine ((c usτ).add (c us0)).const_mul 2 |>.mono' ?_ (oF λ a=>?_)
  ·have D:Continuous (𝓕 (usτ:F3)):=by rw[<- sFC usτ];exact (𝓕 usτ).continuous
   have F:Continuous (𝓕 (us0:F3)):=by rw[<- sFC us0];exact (𝓕 us0).continuous
   exact ((cN.pow 2).mul ((D.sub ((q9 Δt).mul F)).norm.pow 2)).aM
  ·rw[rN (by positivity),Pi.add_apply]
   have J:‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖ ≤ ‖𝓕 (usτ:F3) a‖+‖𝓕 (us0:F3) a‖:=(nS _ _).trans_eq (by rw[nM,qa,oM]);have A:‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2 ≤ 2*(‖𝓕 (usτ:F3) a‖^2+‖𝓕 (us0:F3) a‖^2):=by nlinarith [sN (‖𝓕 (usτ:F3) a‖-‖𝓕 (us0:F3) a‖),nN (𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a)]
   nlinarith [sN ‖a‖]
 have l:∫ a:R3,‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2≤e/16:=by
  have B:∀ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j Δt x‖^2 = ∫ a:R3,(2*π)^2*(a j)^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=λ j=>by
   set g:S3:=lDo (e3 j) usτ;set h:S3:=lDo (e3 j) us0
   have v:∀ x:R3,q2 us0 j Δt x=q1 h Δt x:=λ x =>
    w6 us0 j Δt x
   set k:L2:=g.toLp 2 vl-q0 Δt (h.toLp 2 vl);have z:((k:L2):F3) =ᵐ[vl] λ x=>fderiv O (usτ:F3) x (e3 j)-q2 us0 j Δt x:=by filter_upwards [Lp.coeFn_sub (g.toLp 2 vl) (q0 Δt (h.toLp 2 vl)),SchwartzMap.coeFn_toLp g 2 vl,qB h Δt] with x ha hb hc;rw[ha,Pi.sub_apply,hb,hc,v x,lDaf (e3 j) usτ x]
   have u:(((FT) k:L2):F3) =ᵐ[vl] λ a=>((2*π*a j:O):Cc)*cI*(𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a):=by
    have V:(FT) k=(𝓕 g).toLp 2 vl-qc Δt ((𝓕 h).toLp 2 vl):=by
     dsimp only[k];rw[map_sub,show (FT) (q0 Δt (h.toLp 2 vl)) = qc Δt ((FT) (h.toLp 2 vl)) by simp[q0]]
     change 𝓕 (g.toLp 2 vl)-qc Δt (𝓕 (h.toLp 2 vl))=_;rw[SchwartzMap.toLp_fourier_eq g,SchwartzMap.toLp_fourier_eq h]
    rw[V];filter_upwards [Lp.coeFn_sub ((𝓕 g).toLp 2 vl) (qc Δt ((𝓕 h).toLp 2 vl)),SchwartzMap.coeFn_toLp (𝓕 g) 2 vl,qh Δt ((𝓕 h).toLp 2 vl),SchwartzMap.coeFn_toLp (𝓕 h) 2 vl] with a ha hb hc hd;rw[ha,Pi.sub_apply,hb,hc,hd,sFC,sFC];have S:(g:F3)=λ y=>fderiv O (usτ:F3) y (e3 j):=funext λ y=>lDaf (e3 j) usτ y;have T:(h:F3)=λ y=>fderiv O (us0:F3) y (e3 j):=funext λ y=>lDaf (e3 j) us0 y;rw[S,T,qA usτ j a,qA us0 j a];ring
   have p:‖k‖^2=‖(FT) k‖^2:=by rw[LinearIsometryEquiv.norm_map]
   rw[qO,qO] at p
   calc
    ∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j Δt x‖^2
     = ∫ x:R3,‖(k:F3) x‖^2:=iCA (z.symm.mono λ x hx=>congrArg (·^2) (congrArg norm hx))
    _=∫ a:R3,‖((FT) k:F3) a‖^2:=p
    _=∫ a:R3,(2*π)^2*(a j)^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=
      iCA (u.mono λ a hξ=>by
       dsimp only;rw[hξ,nM,nM,cNI,mO,cNR,
        rNA,mP,sq_abs];ring)
  have o:∑ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j Δt x‖^2 = (2*π)^2*∫ a:R3,‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=by
   simp_rw [B]
   have s:∀ j:J3,Integrable (λ a:R3=>(2*π)^2*(a j)^2 *‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2) vl:=λ j=>by
    refine (d.const_mul ((2*π)^2)).mono' ?_ (oF λ a=>?_)
    ·have D:Continuous (𝓕 (usτ:F3)):=by rw[<- sFC usτ];exact (𝓕 usτ).continuous
     have F:Continuous (𝓕 (us0:F3)):=by rw[<- sFC us0];exact (𝓕 us0).continuous
     exact ((cC.mul ((EuclideanSpace.proj j).continuous.pow 2)).mul ((D.sub ((q9 Δt).mul F)).norm.pow 2)).aM
    ·rw[rN (by positivity)]
     have K:(a j)^2≤‖a‖^2:=by
      have:=pNL a j;rw[rNA] at this
      have:=pLP (abs_nonneg _) this 2;rwa [sq_abs] at this
     calc
      (2*π)^2*(a j)^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2
       ≤ (2*π)^2*‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=mR (mL K (by positivity)) (sN _)
      _=_:=by ring
   rw[<- intFS Finset.univ λ j _=>s j,<- iCM];refine iCA (oF λ a=>?_);dsimp only;have A:∑ j:J3,(a j)^2=‖a‖^2:=by rw[EuclideanSpace.norm_sq_eq];refine fSC rfl λ j _=>?_;rw[rNA,sq_abs]
   calc
    ∑ j:J3,(2*π)^2*(a j)^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2
     = (2*π)^2*(∑ j:J3,(a j)^2)*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=by rw[fMS,Finset.sum_mul]
    _=(2*π)^2*(‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2):=by rw[A];ring
  rw[o] at hclose;have Y:(0:O)<(2*π)^2:=by positivity
  nlinarith
 set r:Set R3:={a:R3 | N0/R_val<‖a‖/\‖a‖<R_val*N0};set X:Set R3:={a:R3 | ‖a‖≤N0/R_val ∨ R_val*N0≤‖a‖};set w:Set R3:={a:R3 | ‖a‖≤Nτ/R_val ∨ R_val*Nτ≤‖a‖};have i:r=Xᶜ:=by ext a;simp only[r,X,mSO,mem_compl_iff,not_or,not_le]
 have q:MsS X:=(mLe cN.ms mC).union (mLe mC cN.ms);have G:MsS r:=by rw[i];exact q.compl
 have Q:MsS w:=(mLe cN.ms mC).union (mLe mC cN.ms)
 have W:(15/16:O)*e≤∫ a in r,‖a‖^2*‖𝓕 (us0:F3) a‖^2:=by
  have M:=integral_add_compl q (c us0);rw[<- i] at M;linarith
 have R:e/4<∫ a in r,‖a‖^2*‖𝓕 (usτ:F3) a‖^2:=by
  have N:∫ a in r,‖a‖^2*‖𝓕 (us0:F3) a‖^2 ≤ 2*(∫ a in r,‖a‖^2*‖𝓕 (usτ:F3) a‖^2) +2*(∫ a in r,‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2):=by
   rw[<- iCM,<- iCM,<- integral_add ((c usτ).integrableOn.const_mul 2) (d.integrableOn.const_mul 2)];refine sIM (c us0).integrableOn (((c usτ).integrableOn.const_mul 2).add (d.integrableOn.const_mul 2)) G λ a _=>?_
   have J:‖𝓕 (us0:F3) a‖≤‖𝓕 (usτ:F3) a‖+‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖:=by
    calc
     ‖𝓕 (us0:F3) a‖=‖q3 Δt a*𝓕 (us0:F3) a‖:=by rw[nM,qa,oM]
     _=‖𝓕 (usτ:F3) a-(𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a)‖:=by congr 1;ring
     _ ≤ _:=nS _ _
   have A:‖𝓕 (us0:F3) a‖^2 ≤ 2*‖𝓕 (usτ:F3) a‖^2+2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2:=by nlinarith [sN (‖𝓕 (usτ:F3) a‖-‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖),nN (𝓕 (us0:F3) a)]
   nlinarith [sN ‖a‖]
  have H:∫ a in r,‖a‖^2*‖𝓕 (usτ:F3) a-q3 Δt a*𝓕 (us0:F3) a‖^2≤e/16:=(setIntegral_le_integral d (oF λ _=>by positivity)).trans l;linarith
 have n:¬ (r ⊆ w):=by
  intro hsub
  have K:∫ a in r,‖a‖^2*‖𝓕 (usτ:F3) a‖^2≤∫ a in w,‖a‖^2*‖𝓕 (usτ:F3) a‖^2:=
   setIntegral_mono_set (c usτ).integrableOn (oF λ _=>by positivity) (oF hsub)
  linarith
 obtain ⟨a,hξA0,hξnotSτ⟩:=Set.not_subset.mp n;simp only[w,mSO,not_or,not_le] at hξnotSτ;have m:0<R_val:=by linarith
 have U:N0/R_val<R_val*Nτ:=hξA0.1.trans hξnotSτ.2;rw[div_le_iff₀ (sq_pos_of_pos m)];have Z:=(div_lt_iff₀ m).mp U;nlinarith
set_option maxHeartbeats 1600000 in
lemma v6 {C_H C_R:O} (hCH:0<C_H) (hCR:0<C_R)
  (hHom:vz C_H)
  (hRet:vF C_R)
  {E R_val g ε1 e:O} (hE:0<E) (hR:1≤R_val) (hη:0<g) (hε1:0<ε1) (hδ:0<e)
  (hε1_1:C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O)) ≤ (C_H*(3*E))^(1/2:O))
  (hε1_2:(20/3:O)*(∫ z:R3,‖(wz:F3) z‖)*6*(C_H^(2/5:O)*C_R^rT) *(20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O))≤ε1/2)
  (hε1_3:3*C_H*(20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O))^2 ≤ (2*π)^2*((min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2)/16))
  (hη_1:g≤(min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2)/16)
  (hY0:((20/3:O)*(∫ z:R3,‖(wz:F3) z‖)*6*(2*π)*C_H^rT)*g^(1/2:O) +((2*(∫ z:R3,‖(wz:F3) z‖^r65)^(5/6:O)+1)^(2/5:O)*16*(20*E)^(1/2:O)) *(R_val^2*e)^rT≤ε1)
  {l:O} (hl:0<l) (s:Sln l)
  {a b:O} (ha:-l≤a) (hb:b≤l)
  {N:O->O} (hN_pos:∀ t∈Icc a b,0<N t)
  (hE_lo:(4/5)*E≤energy (s.u 0))
  (hE_hi:energy (s.u 0)≤(6/5)*E)
  (hE_cons:∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0))
  (hloc:∀ t∈Icc a b,∫ d in {d:R3 | ‖d‖≤N t/R_val ∨ R_val*N t≤‖d‖},‖d‖^2*‖𝓕 (s.u t) d‖^2≤g)
  {t0 t1:O} (ht0_ab:t0∈Icc a b) (ht1_ab:t1∈Icc a b) (ht01:t0≤t1)
  (hlen:t1-t0≤e/(N t0)^2):
  let NL:O->F3:=λ c x=>((‖s.u c x‖^4:O):Cc)*s.u c x;let H:O:=20*(3*E)^(2/5:O)*(2*ε1)^4*(2*(C_H*(3*E))^(1/2:O))^(1/5:O)
  (∀ j:J3,IgO (λ c:O=>(∫ x:R3,‖fderiv O (NL c) x (e3 j)‖^r65)^r53) (Icc t0 t1) vl /\∫ c in Icc t0 t1,(∫ x:R3,‖fderiv O (NL c) x (e3 j)‖^r65)^r53≤H^2) /\
  (∀ c∈Icc t0 t1,N t0/R_val^2≤N c):=by
 intro NL H;have k:Icc t0 t1 ⊆ Icc (-l) l:=λ c hτ=>⟨ha.trans (ht0_ab.1.trans hτ.1),(hτ.2.trans ht1_ab.2).trans hb⟩;have G:∀ c∈Icc (-l) l,energy (s.u c)≤(6/5)*E:=λ c hτ=>by rw[hE_cons c hτ];exact hE_hi
 obtain ⟨us0,hus0⟩:=s.schwartz t0 (k ⟨lR,ht01⟩);set i:O->O:=λ t=>∫ c in Icc t0 t,∫ x:R3,‖s.u c x‖^10
 have r:CO i (Icc t0 t1):=by
  have h6:IgO (λ c:O=>∫ x:R3,‖s.u c x‖^10) (Set.uIcc t0 t1) vl:=by rw[uIcc_of_le ht01];exact s.L10_loc.mono_set k
  have h2:=intervalIntegral.continuousOn_primitive_interval h6;rw[uIcc_of_le ht01] at h2;refine h2.congr λ t ht=>?_;dsimp only[i];rw[iIOL ht.1,Measure.restrict_congr_set Ioc_ae_eq_Icc]
 have h9:∀ t∈Icc t0 t1,i t≤(2*ε1)^10->i t≤((3/2)*ε1)^10:=by
  intro t ht hYt
  have hg:=λ (j:J3) (h:O) (hh:0<h) =>
   wL hCH hCR hHom hRet hl hE hε1 s (ha.trans ht0_ab.1) ht.1 (ht.2.trans (ht1_ab.2.trans hb)) G us0 hus0 hYt hε1_1 j hh
  have he:=zd hCH hCR hl hE (by positivity:0≤H) s (ha.trans ht0_ab.1) ht.1 (ht.2.trans (ht1_ab.2.trans hb)) us0 hg
  have S:∫ d in {d:R3 | R_val*N t0≤‖d‖},‖d‖^2*‖𝓕 (us0:F3) d‖^2≤g:=by
   have y:Integrable (λ d:R3=>‖d‖^2*‖𝓕 (us0:F3) d‖^2) vl:=by
    set Fg:S3:=𝓕 us0;have hr:𝓕 (us0:F3)=(Fg:F3):=(sFC us0).symm;rw[hr];obtain ⟨C,hC⟩:=Fg.decay' 2 0;refine (Fg.integrable.norm.const_mul (max C 0)).mono' ((cN.pow 2).mul (Fg.continuous.norm.pow 2)).aM (oF λ d=>?_);rw[rN (by positivity)];have h1:=hC d;rw[nIF0] at h1
    calc
     ‖d‖^2*‖(Fg:F3) d‖^2=(‖d‖^2*‖(Fg:F3) d‖)*‖(Fg:F3) d‖:=by ring
     _ ≤ max C 0*‖(Fg:F3) d‖:=mR (h1.trans (lML _ _)) (nN _)
   have R:{d:R3 | R_val*N t0≤‖d‖} ⊆ {d:R3 | ‖d‖≤N t0/R_val ∨ R_val*N t0≤‖d‖}:=λ _ h=>Or.inr h;have h1:=setIntegral_mono_set y.integrableOn (oF λ _=>by positivity) (oF R);have o:=hloc t0 ht0_ab;rw[hus0] at o;exact h1.trans o
  have hk:=zT hCH hHom hE hR (hN_pos t0 ht0_ab) hδ hη us0 (by rw[<- hus0];exact G t0 (k ⟨lR,ht01⟩)) S ht.1 ((sub_le_sub_right ht.2 t0).trans hlen);set μ:Measure (O × R3):=(vl.restrict (Icc t0 t)).prod vl;have v:Icc t0 t ⊆ Icc (-l) l:=λ c hτ=>k ⟨hτ.1,hτ.2.trans ht.2⟩;have w:CO (uncurry s.u) (Icc t0 t ×ˢ univ):=s.smooth.continuousOn.mono (prod_mono_left v);have P:Msb (λ p:O × R3=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2‖) p):=qf (mIcc.prod mUn) (eOR.comp_continuousOn w.norm);have M:Msb (λ p:O × R3=>eR ‖q1 us0 (p.1-t0) p.2‖):=eM ((qe us0).comp ((cFst.sub cC).prodMk cSnd)).norm.ms;have m:Msb (λ p:O × R3=>(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2-q1 us0 (q.1-t0) q.2‖) p):=qf (mIcc.prod mUn) (eOR.comp_continuousOn ((w.sub ((qe us0).comp ((cFst.sub cC).prodMk cSnd)).continuousOn).norm))
  have U:(eR (i t))^rT≤eR ((3/2)*ε1):=by
   have h0:eR (i t)=∫⁻ p:O × R3,((Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2‖) p)^(10:O) ∂μ:=by
    rw[lintegral_prod _ (P.pow_const _).mA,eFi (s.L10_loc.mono_set v) (oF λ _=>iN λ _=>pNN (nN _) 10)];refine sLMn mIcc λ c hτ=>?_;obtain ⟨usτ,husτ⟩:=s.schwartz c (v hτ);have h3:Integrable (λ x:R3=>‖s.u c x‖^10) vl:=by rw[husτ];exact wf usτ (by norm_num)
    rw[eFi h3 (oF λ _=>pNN (nN _) 10)];refine lC λ x=>?_
    rw[iM (show (c,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩),eRp (nN _),
     show (10:O)=(10:ℕ) by norm_num,rRN]
   have X:(∫⁻ p:O × R3,(eR ‖q1 us0 (p.1-t0) p.2‖)^(10:O) ∂μ) = ∫⁻ c in Icc t0 t,∫⁻ x:R3,eR (‖q1 us0 (c-t0) x‖^10):=by
    rw[lintegral_prod _ (M.pow_const _).mA];refine lC λ c=>lC λ x=>?_
    rw[eRp (nN _),
     show (10:O)=(10:ℕ) by norm_num,rRN]
   have V:(∫⁻ p:O × R3,((Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2-q1 us0 (q.1-t0) q.2‖) p)^(10:O) ∂μ) = ∫⁻ c in Icc t0 t,∫⁻ x:R3,eR (‖s.u c x-q1 us0 (c-t0) x‖^10):=by
    rw[lintegral_prod _ (m.pow_const _).mA];refine sLMn mIcc λ c hτ=>lC λ x=>?_
    rw[iM (show (c,x)∈Icc t0 t ×ˢ univ from ⟨hτ,mU x⟩),eRp (nN _),
     show (10:O)=(10:ℕ) by norm_num,rRN]
   have hd:∀ p:O × R3,((Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2‖) p)^(10:O) ≤ (eR ‖q1 us0 (p.1-t0) p.2‖ +(Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2-q1 us0 (q.1-t0) q.2‖) p)^(10:O):=λ p=>by
    refine eRLP ?_ (by norm_num)
    by_cases hp:p∈Icc t0 t ×ˢ (univ:Set R3)
    ·rw[iM hp,iM hp,<- eRa (nN _) (nN _)]
     refine eRl ?_
     calc
      ‖s.u p.1 p.2‖=‖q1 us0 (p.1-t0) p.2+(s.u p.1 p.2-q1 us0 (p.1-t0) p.2)‖:=by congr 1;ring
      _ ≤ _:=nA _ _
    ·rw[iNM hp];exact zero_le'
   rw[h0]
   calc
    (∫⁻ p:O × R3,((Icc t0 t ×ˢ (univ:Set R3)).indicator (λ q=>eR ‖s.u q.1 q.2‖) p)^(10:O) ∂μ)^rT
     ≤ (∫⁻ p:O × R3,(eR ‖q1 us0 (p.1-t0) p.2‖)^(10:O) ∂μ)^rT +
      (∫⁻ p:O × R3,((Icc t0 t ×ˢ (univ:Set R3)).indicator
       (λ q=>eR ‖s.u q.1 q.2-q1 us0 (q.1-t0) q.2‖) p)^(10:O) ∂μ)^rT:=
      (eRLP (lM hd)).trans
       (ENNReal.lintegral_Lp_add_le M.mA m.mA (by norm_num:(1:O)≤10))
    _=(∫⁻ c in Icc t0 t,∫⁻ x:R3,eR (‖q1 us0 (c-t0) x‖^10))^rT +
      (∫⁻ c in Icc t0 t,∫⁻ x:R3,eR (‖s.u c x-q1 us0 (c-t0) x‖^10))^rT:=by
      rw[X,V]
    _ ≤ eR ε1+eR (ε1/2):=add_le_add (hk.trans (eRl hY0)) (he.2.2.trans (eRl hε1_2))
    _=eR ((3/2)*ε1):=by rw[<- eRa hε1.le (by positivity)];congr 1;ring
  have h8:=eRLP U (by norm_num:(0:O)≤10)
  rw[<- eRM',show (1/10:O)*10=1 by norm_num,eR1',eRp,
   show (10:O)=(10:ℕ) by norm_num,rRN] at h8
  exact (eRle (by positivity)).mp h8
 have Z:i t1≤(2*ε1)^10:=by
  have n:((3/2)*ε1)^10<(2*ε1)^10:=pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num);set A:Set O:={t∈Icc t0 t1 | i t≤((3/2)*ε1)^10};set B:Set O:={t∈Icc t0 t1 | (2*ε1)^10 ≤ i t};have hi:t0∈A:=by refine ⟨⟨lR,ht01⟩,?_⟩;dsimp only[i];rw[setIntegral_congr_set Ioc_ae_eq_Icc.symm,Ioc_self,setIntegral_empty];positivity
  have h4:Icc t0 t1 ⊆ {t | i t<(2*ε1)^10} ∪ {t | ((3/2)*ε1)^10 < i t}:=λ t _=>by
   rcases lt_or_ge (i t) ((2*ε1)^10) with h1 | h2
   ·exact Or.inl h1
   ·exact Or.inr (lt_of_lt_of_le n h2)
  have hn:Icc t0 t1 ∩ ({t | i t<(2*ε1)^10} ∩ {t | ((3/2)*ε1)^10 < i t})=∅:=by ext t;simp only[mem_inter_iff,mSO,mem_empty_iff_false,iff_false,not_and];intro ht hlt hgt;exact not_le_of_gt hgt (h9 t ht hlt.le)
  have hq:IsOpen ((Icc t0 t1).restrict i ⁻¹' Iio ((2*ε1)^10)):=isOpen_Iio.preimage (continuousOn_iff_continuous_restrict.mp r);have ho:IsOpen ((Icc t0 t1).restrict i ⁻¹' Ioi (((3/2)*ε1)^10)):=isOpen_Ioi.preimage (continuousOn_iff_continuous_restrict.mp r)
  haveI:ConnectedSpace (Icc t0 t1):=Subtype.connectedSpace ⟨⟨t0,lR,ht01⟩,isPreconnected_Icc⟩
  have hf:IsConnected (univ:Set (Icc t0 t1)):=⟨⟨⟨t0,lR,ht01⟩,mU _⟩,isPreconnected_univ⟩
  have T:(univ:Set (Icc t0 t1)) ⊆ ((Icc t0 t1).restrict i ⁻¹' Iio ((2*ε1)^10)) ∪ ((Icc t0 t1).restrict i ⁻¹' Ioi (((3/2)*ε1)^10)):=λ x _ =>
   h4 x.2
  have D:(((Icc t0 t1).restrict i ⁻¹' Iio ((2*ε1)^10)) ∩ ((Icc t0 t1).restrict i ⁻¹' Ioi (((3/2)*ε1)^10)))=∅:=by ext x;simp only[mem_inter_iff,mem_preimage,mem_Iio,mem_Ioi,mem_empty_iff_false,iff_false,not_and];intro hlt hgt;exact not_le_of_gt hgt (h9 x.1 x.2 hlt.le)
  have hj:((univ:Set (Icc t0 t1)) ∩ ((Icc t0 t1).restrict i ⁻¹' Iio ((2*ε1)^10))).Nonempty:=⟨⟨t0,lR,ht01⟩,mU _,lt_of_le_of_lt hi.2 n⟩
  have Y:¬ ((univ:Set (Icc t0 t1)) ∩ ((Icc t0 t1).restrict i ⁻¹' Ioi (((3/2)*ε1)^10))).Nonempty:=by
   intro hne2;obtain ⟨x,_,hx1,hx2⟩:=hf.2 _ _ hq ho T hj hne2
   have:x∈(((Icc t0 t1).restrict i ⁻¹' Iio ((2*ε1)^10)) ∩ ((Icc t0 t1).restrict i ⁻¹' Ioi (((3/2)*ε1)^10))):=⟨hx1,hx2⟩
   rw[D] at this;exact this
  have Q:¬ (((3/2)*ε1)^10 < i t1):=λ hgt =>
   Y ⟨⟨t1,ht01,lR⟩,mU _,hgt⟩
  exact (le_of_not_gt Q).trans n.le
 have h5:=λ (j:J3) (h:O) (hh:0<h) =>
  wL hCH hCR hHom hRet hl hE hε1 s (ha.trans ht0_ab.1) ht01 (ht1_ab.2.trans hb) G us0 hus0 Z hε1_1 j hh
 have K:=zd hCH hCR hl hE (by positivity:0≤H) s (ha.trans ht0_ab.1) ht01 (ht1_ab.2.trans hb) us0 h5;refine ⟨K.1,λ c hτ=>?_⟩;obtain ⟨usτ,husτ⟩:=s.schwartz c (k hτ)
 have F:∑ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j (c-t0) x‖^2 ≤ (2*π)^2*((min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2)/16):=by
  have W:∑ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j (c-t0) x‖^2 ≤ 3*(C_H*H^2):=by
   calc
    ∑ j:J3,∫ x:R3,‖fderiv O (usτ:F3) x (e3 j)-q2 us0 j (c-t0) x‖^2
     ≤ ∑ _j:J3,C_H*H^2:=fSL λ j _=>by
      have h1:=K.2.1 c hτ j;simp only[husτ] at h1;exact h1
    _=3*(C_H*H^2):=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num
  exact W.trans (by linarith [hε1_3])
 have J:c∈Icc a b:=⟨ht0_ab.1.trans hτ.1,hτ.2.trans ht1_ab.2⟩;have o:=hloc t0 ht0_ab;rw[hus0] at o;have L:=hloc c J;rw[husτ] at L;exact wT hE hR (hN_pos t0 ht0_ab) (hN_pos c J) us0 usτ (c-t0) (by rw[<- hus0,hE_cons t0 (k ⟨lR,ht01⟩)];exact hE_lo) hη_1 F o L
set_option maxHeartbeats 1600000 in
theorem char_interval_bounds:
  let R3:=EuclideanSpace O (J3);let e:J3->R3:=λ j=>eSg j 1;let φ:R3->O:=λ ξ=>Real.smoothTransition ((4-‖ξ‖^2)/3)
  let J:O->(F3)->F3:=λ M g=>fourierInv (λ ξ =>
   ((1 - φ (M⁻¹ • ξ):O):Cc)*fourier g ξ)
  ∀ E > (0:O),∀ R:O->O,(∀ η > (0:O),1≤R η) -> ∃ G > (0:O),∃ X > (0:O),∀ l > (0:O),∀ s:Sln l,∀ a b:O,-l≤a->a<b->b≤l -> ∀ N:O->O,CO N (Icc a b)->∀ N₀ > (0:O),(∀ t∈Icc a b,N₀≤N t) -> (4/5)*E≤energy (s.u 0)->energy (s.u 0)≤(6/5)*E -> (∀ t∈Icc (-l) l,energy (s.u t)=energy (s.u 0)) -> (∀ η ≥ G,∀ t∈Icc a b,∃ x:R3,(∫ y in {y | R η/N t≤‖y-x‖},((1/2)*(∑ j:J3,‖fderiv O (s.u t) y (e j)‖^2)+(1/6)*‖s.u t y‖^6)≤η) /\(∫ ξ in {ξ | ‖ξ‖≤N t/R η ∨ R η*N t≤‖ξ‖},‖ξ‖^2*‖fourier (s.u t) ξ‖^2≤η)) ->
     let NL:O->F3:=λ t y=>((‖s.u t y‖^4:O):Cc)*s.u t y
     (∀ j:J3,IgO (λ t=>(∫ x:R3,‖fderiv O (NL t) x (e j)‖^r65)^r53) (Icc a b)) /\
     (∑ j:J3,∫ t in Icc a b,(∫ x:R3,‖fderiv O (NL t) x (e j)‖^r65)^r53 ≤ X*(1+∫ t in Icc a b,N t^2)) /\
     (∃ b'∈Icc a b,(b'<b->∑ j:J3,∫ t in Icc b' b,(∫ x:R3,‖fderiv O (NL t) x (e j)‖^r65)^r53≤X) /\(∀ c > (0:O),c≤1->a<b' -> ∫ t in Icc a b',(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3)^2 ≤ X*c^(-3:ℤ)*∫ t in Icc a b,(N t)⁻¹)):=by
 dsimp only;obtain ⟨C_H,hCH,hHom⟩:=wU;obtain ⟨C_R,hCR,hRet⟩:=za;intro E hE R hR;set IK:O:=∫ z:R3,‖(wz:F3) z‖;have uq:0 ≤ IK:=iN λ _=>nN _;set u2:O:=(∫ z:R3,‖(wz:F3) z‖^r65)^(5/6:O);have ud:0≤u2:=rNN (iN λ _=>rNN (nN _) _) _;set w:O:=min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6))/(2*π)^2
 have L:0<w:=by
  have:0 < min 1 ((4/5)*E/(1/2+(1/6)*(4*3)^6)):=lt_min one_pos (div_pos (by positivity) (by norm_num))
  positivity
 set X0:O:=(C_H*(3*E))^(1/2:O);have ph:0<X0:=by positivity
 set C:O:=20*(3*E)^(2/5:O)*16*(2*X0)^(1/5:O);have pi:0<C:=by positivity
 set S:O:=(20/3:O)*IK*6*(C_H^(2/5:O)*C_R^rT)+1;have u8:0<S:=by positivity
 set B:O:=max 1 (max (C_R^(1/2:O)*C/X0) (max (2*S*C) ((3*C_H*C^2/((2*π)^2*(w/16)))^(1/2:O)+1)));have p5:1≤B:=lML _ _;have F:0<B:=by linarith
 set i:O:=B⁻¹;have U:0 < i:=inv_pos.mpr F;have uc:i≤1:=inv_le_one₀ F |>.mpr p5
 have V:i^4 ≤ i:=by
  have h2:i^2 ≤ i:=by nlinarith
  have h3:i^3 ≤ i:=by nlinarith
  nlinarith
 have hu:i^8 ≤ i^2:=by
  have h4:=pLP (pNN U.le 4) V 2;rwa [<- pow_mul] at h4
 have hv:20*(3*E)^(2/5:O)*(2*i)^4*(2*X0)^(1/5:O)=C*i^4:=by dsimp only[C];ring
 have pq:C_R^(1/2:O)*(20*(3*E)^(2/5:O)*(2*i)^4*(2*X0)^(1/5:O))≤X0:=by
  rw[hv];have h1:C_R^(1/2:O)*C/X0≤B:=(lML _ _).trans (lMR _ _);have h2:C_R^(1/2:O)*C≤X0*B:=by linarith [(div_le_iff₀ ph).mp h1]
  calc
   C_R^(1/2:O)*(C*i^4)
    ≤ C_R^(1/2:O)*(C*i):=mL (mL V pi.le) (by positivity)
   _=(C_R^(1/2:O)*C)*B⁻¹:=by dsimp only[i];ring
   _ ≤ (X0*B)*B⁻¹:=mR h2 (inv_nonneg.mpr F.le)
   _=X0:=by field_simp [F.ne']
 have pp:(20/3:O)*IK*6*(C_H^(2/5:O)*C_R^rT) *(20*(3*E)^(2/5:O)*(2*i)^4*(2*X0)^(1/5:O)) ≤ i/2:=by
  rw[hv];have h1:2*S*C≤B:=((lML _ _).trans (lMR _ _)).trans (lMR _ _);have u9:(20/3:O)*IK*6*(C_H^(2/5:O)*C_R^(1/10:O))≤S:=by dsimp only[S];linarith
  have p9:i^3 ≤ i:=by nlinarith [V]
  calc
   (20/3:O)*IK*6*(C_H^(2/5:O)*C_R^rT)*(C*i^4)
    ≤ S*(C*i^4):=mR u9 (by positivity)
   _=(S*C*i^3)*i:=by ring
   _ ≤ (S*C*B⁻¹)*i:=mR (mL p9 (by positivity)) U.le
   _ ≤ (1/2)*i:=by
     refine mR ?_ U.le
     rw[mul_inv_le_iff₀ F];linarith
   _=i/2:=by ring
 have po:3*C_H*(20*(3*E)^(2/5:O)*(2*i)^4*(2*X0)^(1/5:O))^2 ≤ (2*π)^2*(w/16):=by
  rw[hv]
  have h1:(3*C_H*C^2/((2*π)^2*(w/16)))^(1/2:O)≤B:=by
   have v3:(3*C_H*C^2/((2*π)^2*(w/16)))^(1/2:O)+1≤B:=((lMR _ _).trans (lMR _ _)).trans (lMR _ _);linarith
  have ur:3*C_H*C^2/((2*π)^2*(w/16))≤B^2:=by
   have hp:=pLP (by positivity) h1 2
   rwa [<- rRN _ 2,<- rRM (by positivity),
    show (1/2:O)*((2:ℕ):O)=1 by norm_num,rP1] at hp
  have u0:3*C_H*C^2≤(2*π)^2*(w/16)*B^2:=by linarith [(div_le_iff₀ (by positivity:(0:O)<(2*π)^2*(w/16))).mp ur]
  calc
   3*C_H*(C*i^4)^2
    = (3*C_H*C^2)*i^8:=by ring
   _ ≤ (3*C_H*C^2)*i^2:=mL hu (by positivity)
   _=(3*C_H*C^2)*(B^2)⁻¹:=by dsimp only[i];rw[inv_pow]
   _ ≤ ((2*π)^2*(w/16)*B^2)*(B^2)⁻¹:=mR u0 (by positivity)
   _=(2*π)^2*(w/16):=by field_simp [pow_ne_zero 2 F.ne']
 set v:O:=(20/3:O)*IK*6*(2*π)*C_H^rT+1;have he:0<v:=by positivity
 set G:O:=min (w/16) ((i/(2*v))^2);have T:0<G:=lt_min (by positivity) (by positivity);have pn:G≤w/16:=min_le_left _ _
 have ub:((20/3:O)*IK*6*(2*π)*C_H^rT)*G^(1/2:O) ≤ i/2:=by
  have h1:G^(1/2:O) ≤ i/(2*v):=by
   calc
    G^(1/2:O)≤((i/(2*v))^2)^(1/2:O):=rLP T.le (min_le_right _ _) (by norm_num)
    _=i/(2*v):=by
      rw[<- rRN _ 2,<- rRM (by positivity),
       show ((2:ℕ):O)*(1/2:O)=1 by norm_num,rP1]
  have h2:(20/3:O)*IK*6*(2*π)*C_H^(1/10:O)≤v:=by dsimp only[v];linarith
  calc
   ((20/3:O)*IK*6*(2*π)*C_H^rT)*G^(1/2:O)
    ≤ v*(i/(2*v)):=mul_le_mul h2 h1 (by positivity) he.le
   _=i/2:=by field_simp [he.ne']
 set h:O:=R G;have px:1≤h:=hR G T;have hh:0<h:=by linarith
 set A:O:=(2*u2+1)^(2/5:O)*16*(20*E)^(1/2:O);have p6:0<A:=by positivity
 set K:O:=(i/(2*A))^10/h^2;have H:0<K:=by positivity
 have uf:A*(h^2*K)^rT ≤ i/2:=by
  have p0:h^2*K=(i/(2*A))^10:=by dsimp only[K];field_simp [pow_ne_zero 2 hh.ne']
  rw[p0,<- rRN _ 10,<- rRM (by positivity),
   show ((10:ℕ):O)*(1/10:O)=1 by norm_num,rP1]
  have:A*(i/(2*A))=i/2:=by field_simp [p6.ne']
  linarith
 have uz:((20/3:O)*IK*6*(2*π)*C_H^(1/10:O))*G^(1/2:O) +A*(h^2*K)^(1/10:O) ≤ i:=by linarith
 set pm:O:=20*(3*E)^(2/5:O)*(2*i)^4*(2*X0)^(1/5:O);set D:O:=3*pm^2;set hc:O:=120*(1+IK)^3*E^2;set X:O:=max (D*max 1 (h^4/K)) (hc+1);have hs:0<X:=lt_of_lt_of_le (by positivity:0<hc+1) (lMR _ _);refine ⟨G,T,X,hs,λ l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hE_cons hloc_all=>?_⟩;set NL:O->F3:=λ t y=>((‖s.u t y‖^4:O):Cc)*s.u t y;have n:∀ t∈Icc a b,0<N t:=λ t ht=>lt_of_lt_of_le hN₀ (hN_ge t ht);have uk:∀ t∈Icc a b,∫ ξ in {ξ:R3 | ‖ξ‖≤N t/h ∨ h*N t≤‖ξ‖},‖ξ‖^2*‖𝓕 (s.u t) ξ‖^2≤G:=λ t ht=>(hloc_all G lR t ht).choose_spec.2;set ue:O->O:=λ t=>min b (t+K/(N t)^2);set r:ℕ->O:=λ k=>Nat.rec a (λ _ cur=>ue cur) k
 have d:∀ k:ℕ,r k≤r (k+1)/\r k∈Icc a b:=by
  intro k
  induction k with
  | zero =>
    change a ≤ min b (a+K/(N a)^2)/\a∈Icc a b;refine ⟨le_min hab.le (by linarith [div_pos H (sq_pos_of_pos (n a ⟨lR,hab.le⟩))]),⟨lR,hab.le⟩⟩
  | succ k ih =>
    have pg:r (k+1)∈Icc a b:=⟨ih.2.1.trans ih.1,min_le_left _ _⟩;refine ⟨le_min pg.2 (by linarith [div_pos H (sq_pos_of_pos (n _ pg))]),pg⟩
 obtain ⟨MN,hMN⟩:=isCompact_Icc.exists_bound_of_continuousOn hN_cont;set hw:O:=max MN N₀;have uo:0<hw:=lt_of_lt_of_le hN₀ (lMR _ _)
 have p3:∀ t∈Icc a b,N t≤hw:=λ t ht=>by
  have h1:=hMN t ht;rw[rN (n t ht).le] at h1;exact h1.trans (lML _ _)
 have Z:∃ m:ℕ,r m=b:=by
  have hz:∀ k:ℕ,r k=b ∨ a+(k:O)*(K/hw^2)≤r k:=λ k=>by
   induction k with
   | zero=>exact Or.inr (by simp[r])
   | succ k ih =>
     rcases ih with hkb | hka
     ·left
      have h1:r (k+1)=min b (b+K/(N b)^2):=by change min b (r k+K/(N (r k))^2)=_;rw[hkb]
      rw[h1,min_eq_left (by linarith [div_pos H (sq_pos_of_pos (n b ⟨hab.le,lR⟩))])]
     ·by_cases hfin:b≤r k+K/(N (r k))^2
      ·left;exact min_eq_left hfin
      ·right;push_neg at hfin
       have p0:r (k+1)=r k+K/(N (r k))^2:=min_eq_right hfin.le;have h1:K/hw^2≤K/(N (r k))^2:=div_le_div_of_nonneg_left H.le (sq_pos_of_pos (n _ (d k).2)) (pLP (n _ (d k).2).le (p3 _ (d k).2) 2);rw[p0,Nat.cast_succ];linarith
  obtain ⟨m,hm⟩:=exists_nat_gt ((b-a)/(K/hw^2));refine ⟨m,?_⟩;rcases hz m with hmb | hma
  ·exact hmb
  ·have v4:b<a+(m:O)*(K/hw^2):=by
    have h1:=(div_lt_iff₀ (by positivity:0<K/hw^2)).mp hm;linarith
   linarith [(d m).2.2]
 classical
 set m:ℕ:=Nat.find Z;have hg:r m=b:=Nat.find_spec Z
 have hx:0 < m:=by
  by_contra h0;push_neg at h0
  have uw:m=0:=Nat.eq_zero_of_le_zero h0;rw[uw] at hg;exact hab.ne hg
 have hy:∀ k < m,r k<b:=λ k hk =>
  lt_of_le_of_ne (d k).2.2 (Nat.find_min Z hk)
 have h8:∀ k < m,(∀ j:J3,IgO (λ Y:O=>(∫ x:R3,‖fderiv O (NL Y) x (e3 j)‖^r65)^r53) (Icc (r k) (r (k+1))) vl /\∫ Y in Icc (r k) (r (k+1)),(∫ x:R3,‖fderiv O (NL Y) x (e3 j)‖^r65)^r53≤pm^2) /\(∀ Y∈Icc (r k) (r (k+1)),N (r k)/h^2≤N Y):=λ k _ =>
  v6 hCH hCR hHom hRet hE px T U H pq pp po pn uz hl s ha hb n hE_lo hE_hi hE_cons uk (d k).2 (d (k+1)).2 (d k).1 (by
    have h1:r (k+1)≤r k+K/(N (r k))^2:=min_le_right _ _
    linarith)
 have pe:∀ {k:ℕ} {f:O->O},IgO f (Icc a (r k)) vl->IgO f (Icc (r k) (r (k+1))) vl -> IgO f (Icc a (r (k+1))) vl /\∫ Y in Icc a (r (k+1)),f Y=(∫ Y in Icc a (r k),f Y)+∫ Y in Icc (r k) (r (k+1)),f Y:=λ {k f} hf1 hf2=>by
  have pr:Icc a (r (k+1))=Icc a (r k) ∪ Icc (r k) (r (k+1)):=(Set.Icc_union_Icc_eq_Icc (d k).2.1 (d k).1).symm;have hi:IgO f (Icc a (r (k+1))) vl:=by rw[pr];exact hf1.union hf2
  refine ⟨hi,?_⟩;rw[<- Measure.restrict_congr_set Ioc_ae_eq_Icc,<- Measure.restrict_congr_set (s:=Ioc a (r k)) Ioc_ae_eq_Icc,<- Measure.restrict_congr_set (s:=Ioc (r k) (r (k+1))) Ioc_ae_eq_Icc,<- Set.Ioc_union_Ioc_eq_Ioc (d k).2.1 (d k).1,setIntegral_union (Set.Ioc_disjoint_Ioc_of_le lR) mIoc (hf1.mono_set Ioc_subset_Icc_self) (hf2.mono_set Ioc_subset_Icc_self)]
 have hn:∀ k ≤ m,∀ j:J3,IgO (λ Y:O=>(∫ x:R3,‖fderiv O (NL Y) x (e3 j)‖^r65)^r53) (Icc a (r k)) vl /\∫ Y in Icc a (r k),(∫ x:R3,‖fderiv O (NL Y) x (e3 j)‖^r65)^r53≤(k:O)*pm^2:=by
  intro k hk
  induction k with
  | zero =>
    intro j;refine ⟨?_,?_⟩
    ·change IgO _ (Icc a a) vl
     rw[Icc_self,IgO,IntegrableOn,Measure.restrict_singleton,Real.volume_singleton,zero_smul];exact integrable_zero_measure
    ·change ∫ Y in Icc a a,_ ≤ ((0:ℕ):O)*pm^2
     rw[Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,integral_zero_measure,Nat.cast_zero,zero_mul]
  | succ k ih =>
    intro j;have W:k < m:=Nat.lt_of_succ_le hk;obtain ⟨hi,p0⟩:=pe (ih W.le j).1 ((h8 k W).1 j).1;refine ⟨hi,?_⟩;rw[p0,Nat.cast_succ];linarith [(ih W.le j).2,((h8 k W).1 j).2]
 have h9:IgO (λ Y:O=>N Y^2) (Icc a b) vl:=(hN_cont.pow 2).integrableOn_Icc
 have pt:∀ k < m,(k:O)*(K/h^4)≤∫ Y in Icc a (r k),N Y^2:=by
  intro k hk
  induction k with
  | zero =>
    simp only[Nat.cast_zero,zero_mul];exact sIN mIcc λ _ _=>sN _
  | succ k ih =>
    have W:k < m:=Nat.lt_of_succ_le hk.le;have uj:r (k+1)<b:=hy (k+1) hk
    have pd:r (k+1)-r k=K/(N (r k))^2:=by
     have u5:r k+K/(N (r k))^2<b:=by
      by_contra hge;push_neg at hge
      exact uj.ne (min_eq_left hge)
     have p0:r (k+1)=r k+K/(N (r k))^2:=min_eq_right u5.le;linarith
    have hr:IgO (λ Y:O=>N Y^2) (Icc (r k) (r (k+1))) vl:=h9.mono_set (Icc_subset_Icc (d k).2.1 (d (k+1)).2.2)
    have up:K/h^4≤∫ Y in Icc (r k) (r (k+1)),N Y^2:=by
     calc
      K/h^4
       = (N (r k)/h^2)^2*(r (k+1)-r k):=by
        rw[pd,div_pow,<- pow_mul]
        have un:N (r k)≠0:=(n _ (d k).2).ne'
        field_simp [un,hh.ne']
      _=∫ _τ in Icc (r k) (r (k+1)),(N (r k)/h^2)^2:=by rw[sIC,Measure.real,Real.volume_Icc,toR (sub_nonneg.mpr (d k).1),sEM,mCm]
      _ ≤ ∫ Y in Icc (r k) (r (k+1)),N Y^2:=
        sIM (iOC (by rw[Real.volume_Icc];exact eNt))
         hr mIcc λ Y hτ=>pLP (div_nonneg (n _ (d k).2).le (sN _)) ((h8 k W).2 Y hτ) 2
    obtain ⟨_,heqN⟩:=pe (h9.mono_set (Icc_subset_Icc_right (d k).2.2)) hr;rw[heqN,Nat.cast_succ];linarith [ih W]
 have pv:∀ j:J3,IgO (λ t:O=>(∫ x:R3,‖fderiv O (NL t) x (e3 j)‖^r65)^r53) (Icc a b) vl:=λ j=>by
  have h1:=(hn m lR j).1;rwa [hg] at h1
 have pu:∑ j:J3,∫ t in Icc a b,(∫ x:R3,‖fderiv O (NL t) x (e3 j)‖^r65)^r53 ≤ X*(1+∫ t in Icc a b,N t^2):=by
  have pa:∑ j:J3,∫ t in Icc a b,(∫ x:R3,‖fderiv O (NL t) x (e3 j)‖^r65)^r53 ≤ (m:O)*D:=by
   calc
    ∑ j:J3,∫ t in Icc a b,(∫ x:R3,‖fderiv O (NL t) x (e3 j)‖^r65)^r53
     ≤ ∑ _j:J3,(m:O)*pm^2:=fSL λ j _=>by
      have h1:=(hn m lR j).2;rwa [hg] at h1
    _=(m:O)*D:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp only[D];ring
  have u6:(m:O)≤1+(h^4/K)*∫ t in Icc a b,N t^2:=by
   have ps:m-1 < m:=Nat.sub_lt hx one_pos;have u7:((m-1:ℕ):O)*(K/h^4)≤∫ t in Icc a b,N t^2:=(pt (m-1) ps).trans (setIntegral_mono_set h9 (oF λ _=>sN _) (oF (Icc_subset_Icc_right (d (m-1)).2.2)))
   have ui:(m:O)=1+((m-1:ℕ):O):=by
    have:m=(m-1)+1:=(Nat.sub_add_cancel hx).symm
    conv_lhs=>rw[this]
    push_cast;ring
   have u0:((m-1:ℕ):O)≤(h^4/K)*∫ t in Icc a b,N t^2:=by
    have h1:=mL u7 (by positivity:0≤h^4/K);have v1:(h^4/K)*(((m-1:ℕ):O)*(K/h^4))=((m-1:ℕ):O):=by field_simp [H.ne',pow_ne_zero 4 hh.ne']
    linarith
   linarith
  have ua:D*max 1 (h^4/K)≤X:=lML _ _;have v0:0≤∫ t in Icc a b,N t^2:=sIN mIcc λ _ _=>sN _
  have h1:1+(h^4/K)*∫ t in Icc a b,N t^2 ≤ max 1 (h^4/K)*(1+∫ t in Icc a b,N t^2):=by
   have uv:1 ≤ max 1 (h^4/K):=lML _ _;have uu:h^4/K ≤ max 1 (h^4/K):=lMR _ _;nlinarith
  calc
   ∑ j:J3,∫ t in Icc a b,(∫ x:R3,‖fderiv O (NL t) x (e3 j)‖^r65)^r53
    ≤ (m:O)*D:=pa
   _ ≤ (1+(h^4/K)*∫ t in Icc a b,N t^2)*D:=mR u6 (by positivity)
   _ ≤ (max 1 (h^4/K)*(1+∫ t in Icc a b,N t^2))*D:=mR h1 (by positivity)
   _=(D*max 1 (h^4/K))*(1+∫ t in Icc a b,N t^2):=by ring
   _ ≤ X*(1+∫ t in Icc a b,N t^2):=mR ua (by linarith)
 refine ⟨pv,pu,b,⟨hab.le,lR⟩,λ hlt=>absurd hlt (lt_irrefl b),λ c L hc_le1 _=>?_⟩
 set J:O->(F3)->F3:=λ M g=>fourierInv (λ ξ =>
  ((1 - φBump (M⁻¹ • ξ):O):Cc)*fourier g ξ)
 have P:Icc a b ⊆ Icc (-l) l:=λ t ht=>⟨ha.trans ht.1,ht.2.trans hb⟩;have h5:IgO (λ t:O=>(N t)⁻¹) (Icc a b) vl:=(hN_cont.inv₀ λ t ht=>(n t ht).ne').integrableOn_Icc;have Q:∀ (t:O) (ht:t∈Icc a b),∀ us:S3,s.u t=(us:F3)->∀ x:R3,J (c*N t) (s.u t) x=(wv (c*N t) (mul_pos L (n t ht)) us:F3) x:=λ t ht us hus x=>by rw[vD];dsimp only[J];rw[hus]
 have ho:∀ t∈Icc a b,(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3)^2 ≤ X*c^(-3:ℤ)*(N t)⁻¹:=λ t ht=>by
  obtain ⟨us,hus⟩:=s.schwartz t (P ht);have o:0<c*N t:=mul_pos L (n t ht);have pb:(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3) = ∫ x:R3,‖(wv (c*N t) o us:F3) x‖^2*‖(us:F3) x‖^3:=iCA (oF λ x=>by dsimp only;rw[Q t ht us hus x,hus]);rw[pb];have uy:=vn o us hE (by rw[<- hus,hE_cons t (P ht)];exact hE_hi)
  have pw:c⁻¹≤c^(-3:ℤ):=by
   rw[zpow_neg,show (c:O)^(3:ℤ)=c^3 by norm_cast]
   refine inv_anti₀ (pow_pos L 3) ?_;have v5:c^2≤c:=by nlinarith
   nlinarith
  have pj:hc≤X:=(by linarith:hc≤hc+1).trans (lMR _ _)
  calc
   (∫ x:R3,‖(wv (c*N t) o us:F3) x‖^2*‖(us:F3) x‖^3)^2
    ≤ hc*(c*N t)⁻¹:=uy
   _=hc*c⁻¹*(N t)⁻¹:=by rw[mul_inv];ring
   _ ≤ X*c^(-3:ℤ)*(N t)⁻¹:=
     mR (mul_le_mul pj pw (inv_nonneg.mpr L.le) hs.le)
      (inv_nonneg.mpr (n t ht).le)
 have p4:IgO (λ t:O=>(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3)^2) (Icc a b) vl:=by
  have p2:∀ t∈Icc a b,∀ x:R3,J (c*N t) (s.u t) x=s.u t x - ∫ y:R3,zt (c*N t) (x-y)*s.u t y:=λ t ht x=>by
   obtain ⟨us,hus⟩:=s.schwartz t (P ht);have o:0<c*N t:=mul_pos L (n t ht);rw[Q t ht us hus x];change (us:F3) x-(zu (c*N t) o us:F3) x=_;rw[vg o us x,<- wH (zt (c*N t)) (wu (c*N t)) us ((qz _).iHCS (qu o)) (wn o) x,hus]
  have hj:CO (uncurry s.u) (Icc a b ×ˢ univ):=s.smooth.continuousOn.mono (prod_mono_left P)
  have py:CO (λ q:O × R3=>zt (c*N q.1) q.2) (Icc a b ×ˢ univ):=by
   have u1:CO (λ q:O × R3=>c*N q.1) (Icc a b ×ˢ univ):=(hN_cont.comp cFst.continuousOn (λ q hq=>hq.1)).const_mul c;exact (cOR.comp_continuousOn (u1.pow 3)).mul (wz.continuous.comp_continuousOn (u1.smul cSnd.continuousOn))
  have pc:CO (λ p:(O × R3) × R3=>zt (c*N p.1.1) (p.1.2-p.2)*s.u p.1.1 p.2) ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=by
   have h1:CO (λ p:(O × R3) × R3=>zt (c*N p.1.1) (p.1.2-p.2)) ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=py.comp (cFst.comp cFst |>.prodMk (cSnd.comp cFst |>.sub cSnd)).continuousOn (λ p hp=>⟨hp.1.1,mU _⟩);have h2:CO (λ p:(O × R3) × R3=>uncurry s.u (p.1.1,p.2)) ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=hj.comp ((cFst.comp cFst).prodMk cSnd).continuousOn (λ p hp=>⟨hp.1.1,mU _⟩);exact h1.mul h2
  have pk:Msb (λ p:(O × R3) × R3 =>
    ((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)).indicator (λ q:(O × R3) × R3=>zt (c*N q.1.1) (q.1.2-q.2)*s.u q.1.1 q.2) p):=
   qf ((mIcc.prod mUn).prod mUn) pc
  have p1:SMs (λ q:O × R3=>∫ y:R3,((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)).indicator (λ p:(O × R3) × R3=>zt (c*N p.1.1) (p.1.2-p.2)*s.u p.1.1 p.2) (q,y)):=pk.stronglyMeasurable.integral_prod_right;have hd:Msb (λ q:O × R3=>(Icc a b ×ˢ (univ:Set R3)).indicator (uncurry s.u) q):=qf (mIcc.prod mUn) hj;set h7:O × R3->ER:=λ q=>eR (‖(Icc a b ×ˢ (univ:Set R3)).indicator (uncurry s.u) q - ∫ y:R3,((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)).indicator (λ p:(O × R3) × R3=>zt (c*N p.1.1) (p.1.2-p.2)*s.u p.1.1 p.2) (q,y)‖^2 *‖(Icc a b ×ˢ (univ:Set R3)).indicator (uncurry s.u) q‖^3);have um:Msb h7:=eM ((((hd.sub p1.ms).norm.pow_const 2).mul (hd.norm.pow_const 3)))
  have u4:ASM (λ t:O=>(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3)^2) (vl.restrict (Icc a b)):=by
   have uh:Msb (λ t:O=>((∫⁻ x:R3,h7 (t,x)).toReal)^2):=(ENNReal.measurable_toReal.comp um.lintegral_prod_right').pow_const 2;refine uh.aM.congr ?_;filter_upwards [aRM mIcc] with t ht;congr 1;obtain ⟨us,hus⟩:=s.schwartz t (P ht);have o:0<c*N t:=mul_pos L (n t ht)
   have ut:Integrable (λ x:R3=>‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3) vl:=by
    have pb:(λ x:R3=>‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3) = λ x=>‖(wv (c*N t) o us:F3) x‖^2*‖(us:F3) x‖^3:=by ext x;rw[Q t ht us hus x,hus]
    rw[pb];obtain ⟨C1,hC1⟩:=(wv (c*N t) o us).decay' 0 0;obtain ⟨C2,hC2⟩:=us.decay' 0 0;refine (us.integrable.norm.const_mul ((max C1 0)^2*(max C2 0)^2)).mono' (((wv (c*N t) o us).continuous.norm.pow 2).mul (us.continuous.norm.pow 3)).aM (oF λ x=>?_);rw[rN (by positivity)];have h1:=hC1 x;rw[pow_zero,oM,nIF0] at h1;have h2:=hC2 x;rw[pow_zero,oM,nIF0] at h2
    calc
     ‖(wv (c*N t) o us:F3) x‖^2*‖(us:F3) x‖^3
      = ‖(wv (c*N t) o us:F3) x‖^2*‖(us:F3) x‖^2*‖(us:F3) x‖:=by ring
     _ ≤ (max C1 0)^2*(max C2 0)^2*‖(us:F3) x‖:=
       mR (mul_le_mul (pLP (nN _) (h1.trans (lML _ _)) 2)
        (pLP (nN _) (h2.trans (lML _ _)) 2) (sN _) (sN _)) (nN _)
   have ul:∫⁻ x:R3,h7 (t,x)=eR (∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3):=by
    rw[eFi ut (oF λ _=>by positivity)];refine lC λ x=>?_;dsimp only[h7];rw[iM (show (t,x)∈Icc a b ×ˢ univ from ⟨ht,mU x⟩),uncurry,p2 t ht x]
    have pf:(∫ y:R3,((Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)).indicator (λ p:(O × R3) × R3=>zt (c*N p.1.1) (p.1.2-p.2)*s.u p.1.1 p.2) ((t,x),y)) = ∫ y:R3,zt (c*N t) (x-y)*s.u t y:=
     iCA (oF λ y =>
      iM (show ((t,x),y)∈(Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3) from ⟨⟨ht,mU x⟩,mU y⟩) _)
    rw[pf]
   rw[ul,toR (iN λ _=>by positivity)]
  refine (h5.const_mul (X*c^(-3:ℤ))).mono' u4 ?_;filter_upwards [aRM mIcc] with t ht;rw[rN (sN _)];exact ho t ht
 calc
  ∫ t in Icc a b,(∫ x:R3,‖J (c*N t) (s.u t) x‖^2*‖s.u t x‖^3)^2
   ≤ ∫ t in Icc a b,X*c^(-3:ℤ)*(N t)⁻¹:=sIM p4 (h5.const_mul _) mIcc ho
  _=X*c^(-3:ℤ)*∫ t in Icc a b,(N t)⁻¹:=iCM _ _
end
end OMA.KV_LTS_H3

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.KV_LTS_H3.char_interval_bounds
