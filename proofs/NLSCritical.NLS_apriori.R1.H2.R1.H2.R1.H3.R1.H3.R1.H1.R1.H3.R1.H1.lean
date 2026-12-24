import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
namespace OMA.CA
noncomputable section
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace Metric
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace InnerProductSpace
abbrev Sl:=NLSCritical.LocalSchwartzSolution
abbrev vl {α:Type*} [MeasureSpace α]:Measure α:=volume
abbrev I0 {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f:α→E) (s:Set α) (μ:Measure α:=by volume_tac):=IntegrableOn f s μ
abbrev AM {α β:Type*} [MeasurableSpace α] [TopologicalSpace β] (f:α→β) (μ:Measure α:=by volume_tac):=AEStronglyMeasurable f μ
abbrev Mb {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (f:α→β):=Measurable f
abbrev MsS {α:Type*} [MeasurableSpace α] (s:Set α):=MeasurableSet s
abbrev SW:=SchwartzMap
abbrev fC:=Real.fourierChar
abbrev sR:=starRingEnd ℂ
abbrev cI:=Complex.I
abbrev HC {α β:Type*} [TopologicalSpace α] [Zero β] (f:α→β):=HasCompactSupport f
abbrev MS:=MeasurableSpace
lemma cNR (x:ℝ):‖(x:ℂ)‖=‖x‖:=Complex.norm_real x
lemma rN {r:ℝ} (h:0≤r):‖r‖=r:=Real.norm_of_nonneg h
lemma eRm {p q:ℝ} (hp:0≤p):ENNReal.ofReal (p*q)=ENNReal.ofReal p*ENNReal.ofReal q:=ENNReal.ofReal_mul hp
lemma eRp {p x:ℝ} (hp:0≤p) (hx:0≤x):ENNReal.ofReal p^x=ENNReal.ofReal (p^x):=ENNReal.ofReal_rpow_of_nonneg hp hx
lemma eRl {p q:ℝ} (h:p≤q):ENNReal.ofReal p≤ENNReal.ofReal q:=ENNReal.ofReal_le_ofReal h
lemma toR {p:ℝ} (hp:0≤p):(ENNReal.ofReal p).toReal=p:=ENNReal.toReal_ofReal hp
lemma rNN {x:ℝ} (hx:0≤x) (y:ℝ):0≤x^y:=Real.rpow_nonneg hx y
lemma mI {a b:ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
lemma mB {α:Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α] {x:α} {ε:ℝ}:MeasurableSet (closedBall x ε):=measurableSet_closedBall
lemma mLe {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a≤g a}:=measurableSet_le hf hg
lemma mT {α β:Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopology β] {f g:α→β} (hf:Measurable f) (hg:Measurable g):MeasurableSet {a | f a<g a}:=measurableSet_lt hf hg
lemma sE {α:Type*} [Mul α] (a b:α):a•b=a*b:=smul_eq_mul a b
lemma c1 {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.fst α β):=continuous_fst
lemma c2 {α β:Type*} [TopologicalSpace α] [TopologicalSpace β]:Continuous (@Prod.snd α β):=continuous_snd
lemma c0 {α:Type*} [TopologicalSpace α]:Continuous (@id α):=continuous_id
lemma cN {E:Type*} [SeminormedAddCommGroup E]:Continuous (λ x:E=>‖x‖):=continuous_norm
lemma oF {α:Type*} {p:α→Prop} {l:Filter α} (h:∀ x,p x):∀ᶠ x in l,p x:=Eventually.of_forall h
lemma nN {E:Type*} [SeminormedAddCommGroup E] (x:E):0≤‖x‖:=norm_nonneg x
lemma nM {α:Type*} [SeminormedRing α] [NormMulClass α] (a b:α):‖a*b‖=‖a‖*‖b‖:=norm_mul a b
lemma nA {E:Type*} [SeminormedAddCommGroup E] (a b:E):‖a+b‖≤‖a‖+‖b‖:=norm_add_le a b
lemma sN (x:ℝ):0≤x^2:=sq_nonneg x
lemma mR {a b c:ℝ} (h:a≤b) (hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
lemma mL {a b c:ℝ} (h:b≤c) (ha:0≤a):a*b≤a*c:=mul_le_mul_of_nonneg_left h ha
lemma pL {a b:ℝ} (ha:0≤a) (h:a≤b) (n:ℕ):a^n≤b^n:=pow_le_pow_left₀ ha h n
lemma dZR {E:Type*} [SeminormedAddCommGroup E] (a:E):dist a 0=‖a‖:=dist_zero_right a
lemma nIL {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:α→E):‖∫ x,f x ∂μ‖≤∫ x,‖f x‖ ∂μ:=norm_integral_le_integral_norm f
lemma cC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {y:β}:Continuous (λ _:α=>y):=continuous_const
lemma mC {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {b:β}:Measurable (λ _:α=>b):=measurable_const
lemma iCM {α:Type*} [MeasurableSpace α] {μ:Measure α} {𝕜:Type*} [RCLike 𝕜] (c:𝕜) (f:α→𝕜):∫ x,c*f x ∂μ=c*∫ x,f x ∂μ:=integral_const_mul c f
lemma sIN {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f:α→ℝ} (hs:MeasurableSet s) (h:∀ x∈s,0≤f x):0≤∫ x in s,f x ∂μ:=setIntegral_nonneg hs h
lemma sM {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} {f g:α→ℝ} (hf:IntegrableOn f s μ) (hg:IntegrableOn g s μ) (hs:MeasurableSet s) (h:∀ x∈s,f x≤g x):∫ x in s,f x ∂μ≤∫ x in s,g x ∂μ:=setIntegral_mono_on hf hg hs h
lemma aR {α:Type*} [MeasurableSpace α] {μ:Measure α} {s:Set α} (hs:MeasurableSet s):∀ᵐ x ∂μ.restrict s,x∈s:=ae_restrict_mem hs
lemma iOC {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] {s:Set α} {C:E} (hs:μ s≠⊤):IntegrableOn (λ _:α=>C) s μ:=integrableOn_const hs
lemma mN {a b:ℝ} (ha:0≤a) (hb:0≤b):0≤a*b:=mul_nonneg ha hb
lemma nZ {E:Type*} [SeminormedAddCommGroup E]:‖(0:E)‖=0:=norm_zero
lemma rSqN (x:ℝ):0≤√x:=Real.sqrt_nonneg x
lemma rSqS {x:ℝ} (hx:0≤x):√(x^2)=x:=Real.sqrt_sq hx
lemma rSqL {x y:ℝ} (h:x≤y):√x≤√y:=Real.sqrt_le_sqrt h
lemma rA (x:ℝ):‖x‖=|x|:=Real.norm_eq_abs x
lemma l1 {α:Type*} [LinearOrder α] (a b:α):a ≤ max a b:=le_max_left a b
lemma lMR {α:Type*} [LinearOrder α] (a b:α):b ≤ max a b:=le_max_right a b
lemma fSC {ι M:Type*} [AddCommMonoid M] {s₁ s₂:Finset ι} {f g:ι→M} (h:s₁=s₂) (hfg:∀ x∈s₂,f x=g x):∑ x∈s₁,f x=∑ x∈s₂,g x:=Finset.sum_congr h hfg
lemma fL {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f g:ι→N} {s:Finset ι} (h:∀ i∈s,f i≤g i):∑ i∈s,f i≤∑ i∈s,g i:=Finset.sum_le_sum h
lemma fM {ι R:Type*} [NonUnitalNonAssocSemiring R] (s:Finset ι) (f:ι→R) (a:R):a*∑ i∈s,f i=∑ i∈s,a*f i:=Finset.mul_sum s f a
lemma fN {ι N:Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N] {f:ι→N} {s:Finset ι} (h:∀ i∈s,0≤f i):0≤∑ i∈s,f i:=Finset.sum_nonneg h
lemma fA {ι M:Type*} [AddCommMonoid M] {f g:ι→M} {s:Finset ι}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=Finset.sum_add_distrib
lemma iFS {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ:Measure α} (s:Finset ι) {f:ι→α→E} (hf:∀ i∈s,Integrable (f i) μ):Integrable (λ a=>∑ i∈s,f i a) μ:=integrable_finsetSum s hf
lemma iF {α E ι:Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ:Measure α} (s:Finset ι) {f:ι→α→E} (hf:∀ i∈s,Integrable (f i) μ):∫ a,∑ i∈s,f i a ∂μ=∑ i∈s,∫ a,f i a ∂μ:=integral_finsetSum s hf
lemma sICF {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {s:Set α} (hs:MeasurableSet s) {f g:α→E} (h:EqOn f g s):∫ x in s,f x ∂μ=∫ x in s,g x ∂μ:=setIntegral_congr_fun hs h
lemma cO0:((0:ℝ):ℂ)=0:=Complex.ofReal_zero
lemma mL1 {a b:ℝ} (ha:0≤a) (hb:b≤1):a*b≤a:=mul_le_of_le_one_right ha hb
lemma mL1L {a b:ℝ} (ha:0≤a) (hb:b≤1):b*a≤a:=mul_le_of_le_one_left ha hb
lemma dLD {a b c:ℝ} (h:a≤b) (hc:0≤c):a/c≤b/c:=div_le_div_of_nonneg_right h hc
lemma sFC (f:SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ):⇑(fourier f)=fourier (⇑f):=SchwartzMap.fourier_coe f
lemma aOP {a:ℝ} (ha:0<a):|a|=a:=abs_of_pos ha
lemma hDI {𝕜:Type*} [NontriviallyNormedField 𝕜] (x:𝕜):HasDerivAt id 1 x:=hasDerivAt_id x
lemma nIF0 {𝕜 E F:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f:E→F} {x:E}:‖iteratedFDeriv 𝕜 0 f x‖=‖f x‖:=norm_iteratedFDeriv_zero
lemma r1 (x:ℝ):x^(1:ℝ)=x:=Real.rpow_one x
lemma rC (x:ℝ) (n:ℕ):x^(n:ℝ)=x^n:=Real.rpow_natCast x n
lemma pN {a:ℝ} (ha:0≤a) (n:ℕ):0≤a^n:=pow_nonneg ha n
lemma mM' {a b c d:ℝ≥0∞} (h1:a≤b) (h2:c≤d):a*c≤b*d:=mul_le_mul' h1 h2
lemma mU {α:Type*} (x:α):x∈(Set.univ:Set α):=Set.mem_univ x
lemma rRM {x:ℝ} (hx:0≤x) (y z:ℝ):x^(y*z)=(x^y)^z:=Real.rpow_mul hx y z
lemma s1 {α M:Type*} [Zero M] {s:Set α} {a:α} (h:a∈s) (f:α→M):s.indicator f a=f a:=Set.indicator_of_mem h f
lemma s0 {α M:Type*} [Zero M] {s:Set α} {a:α} (h:a∉s) (f:α→M):s.indicator f a=0:=Set.indicator_of_notMem h f
abbrev aA:=@ae_of_all
lemma aO {a:ℝ} (h:0≤a):|a|=a:=abs_of_nonneg h
lemma dL {a b c:ℝ} (ha:0≤a) (hc:0<c) (h:c≤b):a/b≤a/c:=div_le_div_of_nonneg_left ha hc h
lemma iA {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:α→E} (hf:Integrable f μ) (hg:Integrable g μ):∫ a,f a+g a ∂μ=∫ a,f a ∂μ+∫ a,g a ∂μ:=integral_add hf hg
lemma cS {α β ι:Type*} [TopologicalSpace α] [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s:Finset ι) {f:ι→α→β} (h:∀ i∈s,Continuous (f i)):Continuous (λ a=>∑ i∈s,f i a):=continuous_finset_sum s h
lemma iV {a:ℝ} (h:0≤a):0≤a⁻¹:=inv_nonneg.mpr h
lemma tD {α E:Type*} [MeasurableSpace α] {μ:Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:ℕ→α→E} {f:α→E} (b:α→ℝ) (hF:∀ n,AEStronglyMeasurable (F n) μ) (hb:Integrable b μ) (hbd:∀ n,∀ᵐ a ∂μ,‖F n a‖≤b a) (hl:∀ᵐ a ∂μ,Tendsto (λ n=>F n a) atTop (𝓝 (f a))):Tendsto (λ n=>∫ a,F n a ∂μ) atTop (𝓝 (∫ a,f a ∂μ)):=tendsto_integral_of_dominated_convergence b hF hb hbd hl
lemma dN {a b:ℝ} (ha:0≤a) (hb:0≤b):0≤a/b:=div_nonneg ha hb
lemma aD {a b:ℝ} (ha:0≤a) (hb:0≤b):0≤a+b:=add_nonneg ha hb
lemma aM (a b:ℝ):|a*b|=|a| * |b|:=abs_mul a b
lemma aN (a:ℝ):0≤|a|:=abs_nonneg a
lemma mIL {a b:ℝ}:(volume (Set.Icc a b))<⊤:=measure_Icc_lt_top
lemma cOC {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] {s:Set α} {c:β}:ContinuousOn (λ _=>c) s:=continuousOn_const
lemma sP {α β:Type*} {s₁ s₂:Set α} {t₁ t₂:Set β} (hs:s₁⊆s₂) (ht:t₁⊆t₂):s₁×ˢ t₁⊆s₂×ˢ t₂:=Set.prod_mono hs ht
lemma lT {a b c:ℝ} (h1:a<b) (h2:b≤c):a<c:=lt_of_lt_of_le h1 h2
lemma mmC {α:Type*} [PseudoMetricSpace α] {x y:α} {r:ℝ}:x∈Metric.closedBall y r↔dist x y≤r:=Metric.mem_closedBall
lemma iE {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α→ℝ} (hf:Integrable f μ) (hg:Integrable g μ) (h:f≤g):∫ a,f a ∂μ≤∫ a,g a ∂μ:=integral_mono hf hg h
lemma iNn {α:Type*} [MeasurableSpace α] {μ:Measure α} {f:α→ℝ} (hf:0≤f):0≤∫ a,f a ∂μ:=integral_nonneg hf
lemma zNS (z:ℂ):Complex.normSq z=‖z‖^2:=Complex.normSq_eq_norm_sq z
lemma f1 {α:Type*} [Fintype α] (x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma rS {x:ℝ} (h:0≤x):(√x)^2=x:=Real.sq_sqrt h
lemma rE (x:ℝ):0<Real.exp x:=Real.exp_pos x
lemma zMr (z w:ℂ):(z*w).re=z.re*w.re-z.im*w.im:=Complex.mul_re z w
lemma fCU {α:Type*} [Fintype α]:(Finset.univ:Finset α).card=Fintype.card α:=Finset.card_univ
lemma f2 {ι:Type*} (f:ι→ℝ) (s:Finset ι):|∑ i∈s,f i|≤∑ i∈s,|f i|:=Finset.abs_sum_le_sum_abs f s
lemma iB {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x:E) (r:ℝ):IsCompact (Metric.closedBall x r):=isCompact_closedBall x r
lemma fK {ι:Type*} {s:Finset ι} {f:ι→ℝ} (hf:∀ i∈s,0≤f i) {a:ι} (ha:a∈s):f a≤∑ i∈s,f i:=Finset.single_le_sum hf ha
lemma pP {a:ℝ} (ha:0<a) (n:ℕ):0<a^n:=pow_pos ha n
lemma zOi (r:ℝ):(r:ℂ).im=0:=Complex.ofReal_im r
lemma m0 {α:Type*} [MeasurableSpace α]:Measurable (id:α→α):=measurable_id
lemma m1 {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (Prod.fst:α×β→α):=measurable_fst
lemma m2 {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:Measurable (Prod.snd:α×β→β):=measurable_snd
lemma dC {𝕜 E F:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n:WithTop ℕ∞} {c:F}:ContDiff 𝕜 n (λ _:E=>c):=contDiff_const
lemma dI {𝕜 E:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n:WithTop ℕ∞}:ContDiff 𝕜 n (id:E→E):=contDiff_id
abbrev zR:=Complex.reCLM
abbrev zI:=Complex.imCLM
abbrev eS (j:Fin 3) (a:ℝ):EuclideanSpace ℝ (Fin 3):=EuclideanSpace.single j a
abbrev mUn {α:Type*} [MeasurableSpace α]:MeasurableSet (Set.univ:Set α):=MeasurableSet.univ
abbrev Ig {α E:Type*} [MeasurableSpace α] [NormedAddCommGroup E] (f:α→E) (μ:Measure α:=by volume_tac):=Integrable f μ
abbrev Cn {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] (f:α→β):=Continuous f
abbrev CO {α β:Type*} [TopologicalSpace α] [TopologicalSpace β] (f:α→β) (s:Set α):=ContinuousOn f s
abbrev DA:=@DifferentiableAt
abbrev CD:=@ContDiff
abbrev HD:=@HasDerivAt
abbrev cB {α:Type*} [PseudoMetricSpace α] (x:α) (r:ℝ):=Metric.closedBall x r
abbrev fU {α:Type*} [Fintype α]:Finset α:=Finset.univ
abbrev F3:=Fin 3
abbrev RR:=ℝ
abbrev CC:=ℂ
abbrev C3:=EuclideanSpace ℝ (Fin 3)→ℂ
abbrev _root_.Continuous.aM:=@Continuous.aestronglyMeasurable
abbrev _root_.Measurable.aM:=@Measurable.aestronglyMeasurable
abbrev _root_.ContinuousOn.aM:=@ContinuousOn.aestronglyMeasurable
abbrev _root_.AEMeasurable.aM:=@AEMeasurable.aestronglyMeasurable
abbrev _root_.MeasureTheory.Integrable.aM:=@MeasureTheory.Integrable.aestronglyMeasurable
abbrev _root_.ContDiff.cn:=@ContDiff.continuous
abbrev _root_.SchwartzMap.cn:=@SchwartzMap.continuous
abbrev _root_.ContinuousLinearMap.cn:=@ContinuousLinearMap.continuous
abbrev _root_.ContinuousLinearEquiv.cn:=@ContinuousLinearEquiv.continuous
abbrev _root_.Differentiable.cn:=@Differentiable.continuous
abbrev _root_.Continuous.ms:=@Continuous.measurable
abbrev _root_.MeasurableEquiv.ms:=@MeasurableEquiv.measurable
abbrev _root_.Antitone.ms:=@Antitone.measurable
abbrev _root_.ContDiff.df:=@ContDiff.differentiable
abbrev _root_.Continuous.iC:=@Continuous.integrable_of_hasCompactSupport
abbrev _root_.Continuous.cO:=@Continuous.continuousOn
abbrev _root_.ContDiffOn.cO:=@ContDiffOn.continuousOn
abbrev _root_.Continuous.cC:=@Continuous.comp_continuousOn
abbrev _root_.MeasureTheory.Integrable.iO:=@MeasureTheory.Integrable.integrableOn
abbrev _root_.Continuous.n:=@Continuous.norm
abbrev _root_.ContinuousOn.n:=@ContinuousOn.norm
abbrev _root_.Measurable.n:=@Measurable.norm
abbrev _root_.MeasureTheory.Integrable.n:=@MeasureTheory.Integrable.norm
abbrev _root_.MeasureTheory.AEStronglyMeasurable.n:=@MeasureTheory.AEStronglyMeasurable.norm
abbrev _root_.MeasureTheory.MemLp.n:=@MeasureTheory.MemLp.norm
end
end OMA.CA
namespace OMA.Energy3D
noncomputable section
open Metric Function OMA.CA
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
abbrev R3:=EuclideanSpace RR (F3)
def e3 (j:F3):R3:=eS j (1:RR)
def pdc (j:F3) (f:C3) (x:R3):CC:=fderiv RR f x (e3 j)
lemma j3 (j:F3):‖e3 j‖=1:=by simp[e3,PiLp.norm_single]
lemma q3 {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:CD RR ∞ f) (v:R3):CD RR ∞ (λ x=>fderiv RR f x v):=
 (a.fderiv_right (m:=∞) (by simp)).clm_apply dC
def q2 (j:F3) (f:SW R3 CC):SW R3 CC:=
 SchwartzMap.evalCLM RR R3 CC (e3 j) (SchwartzMap.fderivCLM RR R3 CC f)
lemma schwartz_integrable_pow (f:SW R3 CC) (k:ℕ) (hk:1<=k):Ig (λ x:R3=>‖f x‖^k) vl:=by
 obtain ⟨C,d⟩:=f.decay' 0 0;have c:Ig (λ x:R3=>‖f x‖) vl:=f.integrable.n;refine (c.const_mul (C^(k-1))).mono' (c.aM.pow k) (oF λ x=>?_);have b:‖f x‖<=C:=by change ‖f.toFun x‖<=C;simpa using d x
 rw[rN (pN (nN _) k)];have a:‖f x‖^k=‖f x‖^(k-1)*‖f x‖:=by
  cases k with
  | zero=>omega
  | succ m=>simp[pow_succ]
 rw[a];exact mR (pL (nN _) b (k-1)) (nN _)
def z4:R3 ≃ᵐ RR × (RR × RR):=
 ((MeasurableEquiv.toLp 2 (F3->RR)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:F3=>RR) 0)).trans ((MeasurableEquiv.refl RR).prodCongr (MeasurableEquiv.finTwoArrow))
lemma kH:MeasurePreserving z4 (vl:Measure R3) ((vl:Measure RR).prod ((vl:Measure RR).prod (vl:Measure RR))):=
 ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (F3)).trans (volume_preserving_piFinSuccAbove (λ _:F3=>RR) 0)).trans ((MeasurePreserving.id vl).prod (volume_preserving_finTwoArrow RR))
def mkR3 (a b c:RR):R3:=z4.symm (a,(b,c))
lemma mkR3_coord (a b c:RR):(mkR3 a b c).ofLp 0=a/\(mkR3 a b c).ofLp 1=b/\(mkR3 a b c).ofLp 2=c:=by
 refine ⟨?_,?_,?_⟩
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 0=a;simp
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 1=b;simp
 ·change (Fin.cons a ![b,c]:Fin 3->ℝ) 2=c;simp
lemma k5 (a b c s:RR):mkR3 (a+s) b c=mkR3 a b c+s • e3 0 /\ mkR3 a (b+s) c=mkR3 a b c+s • e3 1 /\ mkR3 a b (c+s)=mkR3 a b c+s • e3 2:=by
 refine ⟨?_,?_,?_⟩
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord (a+s) b c).1,(mkR3_coord (a+s) b c).2.1,(mkR3_coord (a+s) b c).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord a (b+s) c).1,(mkR3_coord a (b+s) c).2.1,(mkR3_coord a (b+s) c).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
 ·ext i;fin_cases i <;>
   simp[e3,(mkR3_coord a b (c+s)).1,(mkR3_coord a b (c+s)).2.1,(mkR3_coord a b (c+s)).2.2,(mkR3_coord a b c).1,(mkR3_coord a b c).2.1,(mkR3_coord a b c).2.2]
lemma lintegral_r3_eq_triple (F:R3->ℝ≥0∞) (g:Mb F):∫⁻ x:R3,F x=∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,F (mkR3 a b c):=by rw[<- kH.symm.lintegral_comp_emb z4.symm.measurableEmbedding F];have d:Mb (λ p:RR × (RR × RR)=>F (z4.symm p)):=g.comp z4.symm.ms;rw[lintegral_prod _ d.aemeasurable];refine lintegral_congr λ a=>?_;have e:Mb (λ q:RR × RR=>F (z4.symm (a,q))):=d.comp (mC.prodMk m0);rw[lintegral_prod _ e.aemeasurable];rfl
lemma zT {e:Type*} [MS e] {d:Measure e} {f g:e->ℝ≥0∞} (k:AEMeasurable f d) (j:AEMeasurable g d):∫⁻ x,f x^(1/2:RR)*g x^(1/2:RR) ∂d <= (∫⁻ x,f x ∂d)^(1/2:RR)*(∫⁻ x,g x ∂d)^(1/2:RR):=by
 have b:(2:RR).HolderConjugate 2:=⟨by norm_num,by norm_num,by norm_num⟩;have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq d b (k.pow_const (1/2:RR)) (j.pow_const (1/2:RR));have c:∀ a:ℝ≥0∞,(a^(1/2:RR))^(2:RR)=a:=λ a=>by rw[<- ENNReal.rpow_mul];norm_num
 simp_rw [c] at h;exact h
lemma vq {u t s:RR->RR->ℝ≥0∞} (x:Mb (uncurry u)) (w:Mb (uncurry t)) (v:Mb (uncurry s)):(∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *(∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *(∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR):=by
 have m:∀ b:RR,Mb (λ c:RR=>u b c):=λ b=>x.comp (mC.prodMk m0);have j:∀ a:RR,Mb (λ c:RR=>t a c):=λ a=>w.comp (mC.prodMk m0);have n:Mb (λ b:RR=>∫⁻ c:RR,u b c):=x.lintegral_prod_right';have k:Mb (λ a:RR=>∫⁻ c:RR,t a c):=w.lintegral_prod_right';have g:∀ a:RR,Mb (λ b:RR=>s a b):=λ a=>v.comp (mC.prodMk m0);have h:Mb (λ a:RR=>∫⁻ b:RR,s a b):=v.lintegral_prod_right';have q:∀ a b:RR,(∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR) *(∫⁻ c:RR,t a c)^(1/2:RR):=λ a b=>by
  have d:Mb (λ c:RR=>u b c^(1/2:RR)*t a c^(1/2:RR)):=((m b).pow_const _).mul ((j a).pow_const _);have r:(λ c:RR=>u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) = λ c=>s a b^(1/2:RR)*(u b c^(1/2:RR)*t a c^(1/2:RR)):=by funext c;ring
  rw[r,lintegral_const_mul _ d,mul_assoc];exact mM' le_rfl (zT (m b).aemeasurable (j a).aemeasurable)
 have p:∀ a:RR,(∫⁻ b:RR,∫⁻ c:RR,u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR)) <= (∫⁻ c:RR,t a c)^(1/2:RR) *(∫⁻ b:RR,s a b)^(1/2:RR) *(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=λ a=>by
  have d:Mb (λ b:RR=>s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR)):=((g a).pow_const _).mul (n.pow_const _)
  calc
   (∫⁻ b:RR,∫⁻ c:RR,
      u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR))
    <= ∫⁻ b:RR,s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR) *
      (∫⁻ c:RR,t a c)^(1/2:RR):=lintegral_mono (q a)
   _=(∫⁻ c:RR,t a c)^(1/2:RR) *
      ∫⁻ b:RR,s a b^(1/2:RR)*(∫⁻ c:RR,u b c)^(1/2:RR):=by
     rw[<- lintegral_const_mul _ d]
     refine lintegral_congr λ b=>by ring
   _<=(∫⁻ c:RR,t a c)^(1/2:RR) *
      ((∫⁻ b:RR,s a b)^(1/2:RR) *
       (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR)):=
     mM' le_rfl (zT (g a).aemeasurable n.aemeasurable)
   _=(∫⁻ c:RR,t a c)^(1/2:RR) *
      (∫⁻ b:RR,s a b)^(1/2:RR) *
      (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=by ring
 have e:Mb (λ a:RR=>(∫⁻ c:RR,t a c)^(1/2:RR)*(∫⁻ b:RR,s a b)^(1/2:RR)):=(k.pow_const _).mul (h.pow_const _)
 calc
  (∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,
     u b c^(1/2:RR)*t a c^(1/2:RR)*s a b^(1/2:RR))
   <= ∫⁻ a:RR,(∫⁻ c:RR,t a c)^(1/2:RR) *
     (∫⁻ b:RR,s a b)^(1/2:RR) *
     (∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR):=lintegral_mono p
  _=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     ∫⁻ a:RR,(∫⁻ c:RR,t a c)^(1/2:RR)*(∫⁻ b:RR,s a b)^(1/2:RR):=by
    rw[<- lintegral_const_mul _ e]
    refine lintegral_congr λ a=>by ring
  _<=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     ((∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *
      (∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR)):=
    mM' le_rfl (zT k.aemeasurable h.aemeasurable)
  _=(∫⁻ b:RR,∫⁻ c:RR,u b c)^(1/2:RR) *
     (∫⁻ a:RR,∫⁻ c:RR,t a c)^(1/2:RR) *
     (∫⁻ a:RR,∫⁻ b:RR,s a b)^(1/2:RR):=by ring
lemma wF (f:SW R3 CC) (j:F3) (x:R3):ENNReal.ofReal (‖f x‖^4) <= ∫⁻ s:RR,ENNReal.ofReal (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
 have z:CD RR ∞ (f:C3):=f.smooth ⊤;have v:∀ s:RR,HD (λ r:RR=>x+r • e3 j) (e3 j) s:=λ s=>by simpa using (hDI s).smul_const (e3 j) |>.const_add x
 have c:∀ s:RR,HD (λ r:RR=>‖f (x+r • e3 j)‖^4) (4*‖f (x+s • e3 j)‖^2 *(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re) s:=λ s=>by
  have t:HD (λ r:RR=>f (x+r • e3 j)) (pdc j f (x+s • e3 j)) s:=(z.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (v s);have u:HD (λ r:RR=>(f (x+r • e3 j)).re) (pdc j f (x+s • e3 j)).re s:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s t;have K:HD (λ r:RR=>(f (x+r • e3 j)).im) (pdc j f (x+s • e3 j)).im s:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt s t;have B:HD (λ r:RR=>‖f (x+r • e3 j)‖^2) (2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re) s:=by
   have N:HD (λ r:RR=>(f (x+r • e3 j)).re^2+(f (x+r • e3 j)).im^2) ((2:ℕ)*(f (x+s • e3 j)).re^(2-1)*(pdc j f (x+s • e3 j)).re +(2:ℕ)*(f (x+s • e3 j)).im^(2-1)*(pdc j f (x+s • e3 j)).im) s:=(u.pow 2).add (K.pow 2);have E:(λ r:RR=>‖f (x+r • e3 j)‖^2) = λ r=>(f (x+r • e3 j)).re^2+(f (x+r • e3 j)).im^2:=by ext r;rw[<- zNS,Complex.normSq_apply];ring
   rw[E]
   convert N using 1
   simp[zMr,Complex.conj_re,Complex.conj_im];ring
  have L:HD (λ r:RR=>(‖f (x+r • e3 j)‖^2)^2) ((2:ℕ)*(‖f (x+s • e3 j)‖^2)^(2-1) *(2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re)) s:=B.pow 2;have w:(λ r:RR=>‖f (x+r • e3 j)‖^4) = λ r=>(‖f (x+r • e3 j)‖^2)^2:=by ext r;ring
  rw[w]
  convert L using 1
  norm_num;ring
 have m:∀ R:RR,0<=R -> ENNReal.ofReal (‖f x‖^4-‖f (x+(-R) • e3 j)‖^4) <= ∫⁻ s:RR,ENNReal.ofReal (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
  intro R hR;let g':RR->RR:=λ s=>4*‖f (x+s • e3 j)‖^2*(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re;have b:Cn g':=by
   have p:Cn (λ s:RR=>x+s • e3 j):=cC.add (c0.smul cC);have G:Cn (λ s:RR=>f (x+s • e3 j)):=f.cn.comp p;have H:Cn (λ s:RR=>pdc j f (x+s • e3 j)):=((q3 z (e3 j)).cn).comp p;exact (cC.mul (G.n.pow 2)).mul (Complex.continuous_re.comp ((Complex.conjCLE.cn.comp G).mul H))
  have F:∫ s in (-R)..0,g' s=‖f x‖^4-‖f (x+(-R) • e3 j)‖^4:=by
   have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (λ s _=>c s) (b.intervalIntegrable (-R) 0);simpa only [zero_smul,add_zero] using h
  have J:∀ s:RR,g' s<=4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=λ s=>by
   dsimp only [g'];have u:(sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re <= ‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖:=by
    calc
     (sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re
      <= ‖sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)‖:=
       (le_abs_self _).trans (Complex.abs_re_le_norm _)
     _=‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖:=by rw[nM,Complex.norm_conj]
   calc
    4*‖f (x+s • e3 j)‖^2 *
       (sR (f (x+s • e3 j))*pdc j f (x+s • e3 j)).re
     <= 4*‖f (x+s • e3 j)‖^2*(‖f (x+s • e3 j)‖*‖pdc j f (x+s • e3 j)‖):=
      mL u (by positivity)
    _=4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=by ring
  have a:Cn (λ s:RR=>4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by
   have p:Cn (λ s:RR=>x+s • e3 j):=cC.add (c0.smul cC);exact (cC.mul ((f.cn.comp p).n.pow 3)).mul (((q3 z (e3 j)).cn.comp p).n)
  have k:‖f x‖^4-‖f (x+(-R) • e3 j)‖^4 <= ∫ s in (-R)..0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖:=by rw[<- F];exact intervalIntegral.integral_mono_on (by linarith) (b.intervalIntegrable (-R) 0) (a.intervalIntegrable (-R) 0) (λ s _=>J s)
  calc
   ENNReal.ofReal (‖f x‖^4-‖f (x+(-R) • e3 j)‖^4)
    <= ENNReal.ofReal (∫ s in (-R)..0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     eRl k
   _=ENNReal.ofReal (∫ s in Ioc (-R) 0,4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=by rw[intervalIntegral.integral_of_le (by linarith)]
   _=∫⁻ s in Ioc (-R) 0,ENNReal.ofReal (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     ofReal_integral_eq_lintegral_ofReal
      (a.integrableOn_Ioc)
      (oF λ _=>by positivity)
   _<=∫⁻ s:RR,ENNReal.ofReal (4*‖f (x+s • e3 j)‖^3*‖pdc j f (x+s • e3 j)‖):=
     setLIntegral_le_lintegral _ _
 have d:Tendsto (λ n:ℕ=>‖f (x+(-(n:RR)) • e3 j)‖) atTop (𝓝 0):=by
  obtain ⟨C,P⟩:=f.decay' 1 0;have q:∀ n:ℕ,‖x‖+1<=(n:RR) -> ‖f (x+(-(n:RR)) • e3 j)‖<=C/((n:RR)-‖x‖):=λ n M=>by
   have I:=P (x+(-(n:RR)) • e3 j);have g:(n:RR)-‖x‖<=‖x+(-(n:RR)) • e3 j‖:=by
    have N:(n:RR)=‖(-(n:RR)) • e3 j‖:=by rw[norm_smul,rA,abs_neg,aO (Nat.cast_nonneg n),j3,mul_one]
    have h2:‖(-(n:RR)) • e3 j‖<=‖x+(-(n:RR)) • e3 j‖+‖x‖:=by
     calc
      ‖(-(n:RR)) • e3 j‖=‖(x+(-(n:RR)) • e3 j)-x‖:=by congr 1;abel
      _<=‖x+(-(n:RR)) • e3 j‖+‖x‖:=norm_sub_le _ _
    linarith
   have A:0<(n:RR)-‖x‖:=by linarith
   have D:((n:RR)-‖x‖)*‖f (x+(-(n:RR)) • e3 j)‖<=C:=by
    have hdec':‖x+(-(n:RR)) • e3 j‖*‖f (x+(-(n:RR)) • e3 j)‖<=C:=by change ‖x+(-(n:ℝ)) • e3 j‖*‖f.toFun (x+(-(n:ℝ)) • e3 j)‖<=C;simpa only [pow_one,iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map] using I
    calc
     ((n:RR)-‖x‖)*‖f (x+(-(n:RR)) • e3 j)‖
      <= ‖x+(-(n:RR)) • e3 j‖*‖f (x+(-(n:RR)) • e3 j)‖:=
       mR g (nN _)
     _<=C:=hdec'
   exact (le_div_iff₀' A).mpr D
  have y:Tendsto (λ n:ℕ=>C/((n:RR)-‖x‖)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);refine squeeze_zero_norm' ?_ y;filter_upwards [eventually_ge_atTop (Nat.ceil (‖x‖+1))] with n M;rw[rN (nN _)];exact q n (by linarith [Nat.le_ceil (‖x‖+1),Nat.cast_le (α:=RR).mpr M])
 have e:Tendsto (λ n:ℕ=>ENNReal.ofReal (‖f x‖^4-‖f (x+(-(n:RR)) • e3 j)‖^4)) atTop (𝓝 (ENNReal.ofReal (‖f x‖^4))):=by
  have L:Tendsto (λ n:ℕ=>‖f x‖^4-‖f (x+(-(n:RR)) • e3 j)‖^4) atTop (𝓝 (‖f x‖^4)):=by simpa using tendsto_const_nhds.sub (d.pow 4)
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp L
 exact le_of_tendsto e (oF λ (n:ℕ)=>m (n:RR) (Nat.cast_nonneg n))
lemma vA (f:SW R3 CC):(∫⁻ x:R3,ENNReal.ofReal (‖f x‖^6)) <= (∫⁻ x:R3,ENNReal.ofReal (4*‖f x‖^3*‖pdc 0 f x‖))^(1/2:RR) *(∫⁻ x:R3,ENNReal.ofReal (4*‖f x‖^3*‖pdc 1 f x‖))^(1/2:RR) *(∫⁻ x:R3,ENNReal.ofReal (4*‖f x‖^3*‖pdc 2 f x‖))^(1/2:RR):=by
 have I:CD RR ∞ (f:C3):=f.smooth ⊤;let G:F3->R3->ℝ≥0∞:=λ j x=>ENNReal.ofReal (4*‖f x‖^3*‖pdc j f x‖);have d:∀ j,Mb (G j):=λ j=>ENNReal.continuous_ofReal.measurable.comp (((cC.mul (f.cn.n.pow 3)).mul ((q3 I (e3 j)).cn.n)).ms);let C:RR->RR->ℝ≥0∞:=λ b c=>∫⁻ a:RR,G 0 (mkR3 a b c);let B:RR->RR->ℝ≥0∞:=λ a c=>∫⁻ b:RR,G 1 (mkR3 a b c);let A:RR->RR->ℝ≥0∞:=λ a b=>∫⁻ c:RR,G 2 (mkR3 a b c);have e:Mb (λ p:RR × (RR × RR)=>mkR3 p.1 p.2.1 p.2.2):=z4.symm.ms;have q:Mb (uncurry C):=by
  have E:Mb (λ p:(RR × RR) × RR=>G 0 (mkR3 p.2 p.1.1 p.1.2)):=(d 0).comp (e.comp (m2.prodMk ((m1.comp m1).prodMk (m2.comp m1))));exact E.lintegral_prod_right'
 have m:Mb (uncurry B):=by
  have E:Mb (λ p:(RR × RR) × RR=>G 1 (mkR3 p.1.1 p.2 p.1.2)):=(d 1).comp (e.comp ((m1.comp m1).prodMk (m2.prodMk (m2.comp m1))));exact E.lintegral_prod_right'
 have k:Mb (uncurry A):=by
  have E:Mb (λ p:(RR × RR) × RR=>G 2 (mkR3 p.1.1 p.1.2 p.2)):=(d 2).comp (e.comp ((m1.comp m1).prodMk ((m2.comp m1).prodMk m2)));exact E.lintegral_prod_right'
 have g:∀ a b c:RR,ENNReal.ofReal (‖f (mkR3 a b c)‖^6) <= C b c^(1/2:RR)*B a c^(1/2:RR)*A a b^(1/2:RR):=λ a b c=>by
  have L:ENNReal.ofReal (‖f (mkR3 a b c)‖^4)<=C b c:=by
   have h:=wF f 0 (mkR3 a b c);refine h.trans (le_of_eq ?_);dsimp only [C,G];have t:∀ s:RR,mkR3 a b c+s • e3 0=mkR3 (a+s) b c:=λ s=>(k5 a b c s).1.symm;simp_rw [t];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>ENNReal.ofReal (4*‖f (mkR3 r b c)‖^3*‖pdc 0 f (mkR3 r b c)‖)) a
  have K:ENNReal.ofReal (‖f (mkR3 a b c)‖^4)<=B a c:=by
   have h:=wF f 1 (mkR3 a b c);refine h.trans (le_of_eq ?_);dsimp only [B,G];have t:∀ s:RR,mkR3 a b c+s • e3 1=mkR3 a (b+s) c:=λ s=>(k5 a b c s).2.1.symm;simp_rw [t];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>ENNReal.ofReal (4*‖f (mkR3 a r c)‖^3*‖pdc 1 f (mkR3 a r c)‖)) b
  have J:ENNReal.ofReal (‖f (mkR3 a b c)‖^4)<=A a b:=by
   have h:=wF f 2 (mkR3 a b c);refine h.trans (le_of_eq ?_);dsimp only [A,G];have t:∀ s:RR,mkR3 a b c+s • e3 2=mkR3 a b (c+s):=λ s=>(k5 a b c s).2.2.symm;simp_rw [t];exact MeasureTheory.lintegral_add_left_eq_self (λ r:RR=>ENNReal.ofReal (4*‖f (mkR3 a b r)‖^3*‖pdc 2 f (mkR3 a b r)‖)) c
  have D:ENNReal.ofReal (‖f (mkR3 a b c)‖^6) = ENNReal.ofReal (‖f (mkR3 a b c)‖^4)^(1/2:RR) *ENNReal.ofReal (‖f (mkR3 a b c)‖^4)^(1/2:RR) *ENNReal.ofReal (‖f (mkR3 a b c)‖^4)^(1/2:RR):=by
   rw[<- ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),<- ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:RR)+1/2+1/2=3/2 by norm_num,
    eRp (by positivity) (by norm_num),
    <- rC ‖f (mkR3 a b c)‖ 4,<- rRM (nN _)]
   congr 1;rw[<- rC ‖f (mkR3 a b c)‖ 6];congr 1;norm_num
  rw[D];exact mM' (mM' (ENNReal.rpow_le_rpow L (by norm_num)) (ENNReal.rpow_le_rpow K (by norm_num))) (ENNReal.rpow_le_rpow J (by norm_num))
 have w:(∫⁻ b:RR,∫⁻ c:RR,C b c)=∫⁻ x:R3,G 0 x:=by rw[lintegral_r3_eq_triple (G 0) (d 0)];have H:Mb (λ p:(RR × RR) × RR=>G 0 (mkR3 p.1.1 p.1.2 p.2)):=(d 0).comp (e.comp ((m1.comp m1).prodMk ((m2.comp m1).prodMk m2)));have F:AEMeasurable (uncurry λ a b:RR=>∫⁻ c:RR,G 0 (mkR3 a b c)) (volume.prod vl):=H.lintegral_prod_right'.aemeasurable;rw[lintegral_lintegral_swap F];refine lintegral_congr λ b=>?_;have y:AEMeasurable (uncurry λ a c:RR=>G 0 (mkR3 a b c)) (volume.prod vl):=((d 0).comp (e.comp (m1.prodMk (mC.prodMk m2)))).aemeasurable;exact (lintegral_lintegral_swap y).symm
 have v:(∫⁻ a:RR,∫⁻ c:RR,B a c)=∫⁻ x:R3,G 1 x:=by rw[lintegral_r3_eq_triple (G 1) (d 1)];refine lintegral_congr λ a=>?_;have y:AEMeasurable (uncurry λ b c:RR=>G 1 (mkR3 a b c)) (volume.prod vl):=((d 1).comp (e.comp (mC.prodMk (m1.prodMk m2)))).aemeasurable;exact (lintegral_lintegral_swap y).symm
 have u:(∫⁻ a:RR,∫⁻ b:RR,A a b)=∫⁻ x:R3,G 2 x:=by rw[lintegral_r3_eq_triple (G 2) (d 2)]
 have z:Mb (λ x:R3=>ENNReal.ofReal (‖f x‖^6)):=ENNReal.continuous_ofReal.measurable.comp (f.cn.n.pow 6).ms;rw[lintegral_r3_eq_triple (λ x:R3=>ENNReal.ofReal (‖f x‖^6)) z]
 calc
  (∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,ENNReal.ofReal (‖f (mkR3 a b c)‖^6))
   <= ∫⁻ a:RR,∫⁻ b:RR,∫⁻ c:RR,
     C b c^(1/2:RR)*B a c^(1/2:RR)*A a b^(1/2:RR):=
    lintegral_mono λ a=>lintegral_mono λ b=>lintegral_mono λ c=>g a b c
  _<=(∫⁻ b:RR,∫⁻ c:RR,C b c)^(1/2:RR) *
    (∫⁻ a:RR,∫⁻ c:RR,B a c)^(1/2:RR) *
    (∫⁻ a:RR,∫⁻ b:RR,A a b)^(1/2:RR):=
    vq q m k
  _=_:=by rw[w,v,u]
lemma sobolev_L6_le_H1 (f:SW R3 CC):∫ x,‖f x‖^6<=4096*(∑ j,∫ x,‖pdc j f x‖^2)^3:=by
 have I:CD RR ∞ (f:C3):=f.smooth ⊤;let G:F3->R3->ℝ≥0∞:=λ j x=>ENNReal.ofReal (4*‖f x‖^3*‖pdc j f x‖);have H:(∫⁻ x:R3,ENNReal.ofReal (‖f x‖^6)) <= (∫⁻ x:R3,G 0 x)^(1/2:RR) *(∫⁻ x:R3,G 1 x)^(1/2:RR) *(∫⁻ x:R3,G 2 x)^(1/2:RR):=vA f;have u:∀ j,(∫⁻ x:R3,G j x) <= ENNReal.ofReal 4 *(∫⁻ x:R3,ENNReal.ofReal (‖f x‖^6))^(1/2:RR) *(∫⁻ x:R3,ENNReal.ofReal (‖pdc j f x‖^2))^(1/2:RR):=λ j=>by
  have E:∀ x:R3,G j x = ENNReal.ofReal 4 *(ENNReal.ofReal (‖f x‖^6)^(1/2:RR)*ENNReal.ofReal (‖pdc j f x‖^2)^(1/2:RR)):=λ x=>by
   dsimp only [G];rw[eRp (by positivity) (by norm_num),eRp (by positivity) (by norm_num),<- eRm (by positivity),<- eRm (by positivity)];congr 1;have N:(‖f x‖^6)^(1/2:RR)=‖f x‖^3:=by rw[<- rC ‖f x‖ 6,<- rRM (nN _),<- rC ‖f x‖ 3];congr 1;norm_num
   have M:(‖pdc j f x‖^2)^(1/2:RR)=‖pdc j f x‖:=by rw[<- rC ‖pdc j f x‖ 2,<- rRM (nN _)];norm_num
   rw[N,M];ring
  simp_rw [E];rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc];exact mM' le_rfl (zT (ENNReal.continuous_ofReal.measurable.comp (f.cn.n.pow 6).ms).aemeasurable (ENNReal.continuous_ofReal.measurable.comp ((q3 I (e3 j)).cn.n.pow 2).ms).aemeasurable)
 have t:Ig (λ x:R3=>‖f x‖^6) vl:=schwartz_integrable_pow f 6 (by norm_num);have s:∀ j,Ig (λ x:R3=>‖pdc j f x‖^2) vl:=λ j=>schwartz_integrable_pow (q2 j f) 2 (by norm_num);set c:RR:=∫ x,‖f x‖^6;set D:F3->RR:=λ j=>∫ x,‖pdc j f x‖^2;have b:0<=c:=iNn λ _=>by positivity
 have a:∀ j,0<=D j:=λ j=>iNn λ _=>by positivity
 have q:∫⁻ x:R3,ENNReal.ofReal (‖f x‖^6)=ENNReal.ofReal c:=(ofReal_integral_eq_lintegral_ofReal t (oF λ _=>by positivity)).symm;have A:∀ j,∫⁻ x:R3,ENNReal.ofReal (‖pdc j f x‖^2)=ENNReal.ofReal (D j):=λ j=>(ofReal_integral_eq_lintegral_ofReal (s j) (oF λ _=>by positivity)).symm;have d:∀ j,(∫⁻ x:R3,G j x)^(1/2:RR) <= ENNReal.ofReal (2*c^(1/4:RR)*D j^(1/4:RR)):=λ j=>by
  have h:=ENNReal.rpow_le_rpow (u j) (show (0:RR)<=1/2 by norm_num)
  rw[q,A j] at h;refine h.trans (le_of_eq ?_);rw[ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),<- ENNReal.rpow_mul,<- ENNReal.rpow_mul,
   show (1/2:RR)*(1/2)=1/4 by norm_num,
   eRp (by norm_num) (by norm_num),
   eRp b (by norm_num),
   eRp (a j) (by norm_num),
   <- eRm (by positivity),<- eRm (by positivity)]
  congr 1;have L:(4:RR)^(1/2:RR)=2:=by rw[show (4:ℝ)=2^(2:ℝ) by norm_num,<- rRM (by norm_num)];norm_num
  rw[L]
 have m:ENNReal.ofReal c <= ENNReal.ofReal (8*c^(3/4:RR)*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR))):=by
  rw[<- q]
  calc
   (∫⁻ x:R3,ENNReal.ofReal (‖f x‖^6))
    <= (∫⁻ x:R3,G 0 x)^(1/2:RR) *
     (∫⁻ x:R3,G 1 x)^(1/2:RR) *
     (∫⁻ x:R3,G 2 x)^(1/2:RR):=H
   _<=ENNReal.ofReal (2*c^(1/4:RR)*D 0^(1/4:RR)) *
     ENNReal.ofReal (2*c^(1/4:RR)*D 1^(1/4:RR)) *
     ENNReal.ofReal (2*c^(1/4:RR)*D 2^(1/4:RR)):=
     mM' (mM' (d 0) (d 1)) (d 2)
   _=_:=by
     rw[<- eRm (by positivity),<- eRm (by positivity)]
     congr 1
     have F:c^(1/4:RR)*c^(1/4:RR)*c^(1/4:RR)=c^(3/4:RR):=by
      rcases eq_or_lt_of_le b with K | k
      ·rw[<- K];norm_num
      ·rw[<- Real.rpow_add k,<- Real.rpow_add k];norm_num
     calc
      2*c^(1/4:RR)*D 0^(1/4:RR) *
        (2*c^(1/4:RR)*D 1^(1/4:RR)) *
        (2*c^(1/4:RR)*D 2^(1/4:RR))
       = 8*(c^(1/4:RR)*c^(1/4:RR)*c^(1/4:RR)) *
        (D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=by ring
      _=_:=by rw[F]
 have w:c<=8*c^(3/4:RR)*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=by
  have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top m;rwa [toR b,toR (by positivity)] at h
 have e:c<=4096*(D 0*D 1*D 2):=by
  rcases eq_or_lt_of_le b with K | k
  ·rw[<- K];positivity
  ·have J:c^(1/4:RR)<=8*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)):=by
    have B:c^(1/4:RR)*c^(3/4:RR)=c:=by rw[<- Real.rpow_add k];norm_num
    have C:0 < c^(3/4:RR):=Real.rpow_pos_of_pos k _;nlinarith [w,B]
   have v:=pL (by positivity) J 4;have g:∀ y:RR,0<=y->(y^(1/4:RR))^4=y:=λ y hy=>by rw[<- rC (y^(1/4:ℝ)) 4,<- rRM hy];norm_num
   calc
    c=(c^(1/4:RR))^4:=(g c b).symm
    _<=(8*(D 0^(1/4:RR)*D 1^(1/4:RR)*D 2^(1/4:RR)))^4:=v
    _=4096*((D 0^(1/4:RR))^4*(D 1^(1/4:RR))^4*(D 2^(1/4:RR))^4):=by ring
    _=4096*(D 0*D 1*D 2):=by rw[g (D 0) (a 0),g (D 1) (a 1),g (D 2) (a 2)]
 set S:RR:=∑ j,D j;have p:∀ j,D j<=S:=λ j=>fK (λ i _=>a i) (f1 j);have r:D 0*D 1*D 2<=S^3:=by
  have z:0<=S:=fN λ i _=>a i
  calc
   D 0*D 1*D 2<=S*S*S:=
     mul_le_mul (mul_le_mul (p 0) (p 1) (a 1) z) (p 2) (a 2) (by positivity)
   _=S^3:=by ring
 exact e.trans (mL r (by norm_num))
end
end OMA.Energy3D
abbrev sIP:=@OMA.Energy3D.schwartz_integrable_pow
namespace OMA.LPToolkit
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology FourierTransform NLSCritical
open scoped ENNReal NNReal ContDiff
abbrev R3:=EuclideanSpace RR (F3)
abbrev e3 (j:F3):R3:=eS j (1:RR)
def qI (a:R3):RR:=Real.smoothTransition ((4-‖a‖^2)/3)
lemma wc (a:R3):0<=qI a:=Real.smoothTransition.nonneg _
lemma wd (a:R3):qI a<=1:=Real.smoothTransition.le_one _
lemma zz {b:R3} (h:‖b‖<=1):qI b=1:=by
 apply Real.smoothTransition.one_of_one_le;have a:‖b‖^2<=1:=by nlinarith [nN b]
 linarith
lemma wO {b:R3} (h:2<=‖b‖):qI b=0:=by
 apply Real.smoothTransition.zero_of_nonpos;have a:4<=‖b‖^2:=by nlinarith [nN b]
 linarith
lemma kk:CD RR ∞ (λ a:R3=>‖a‖^2):=by
 have h:(λ a:R3=>‖a‖^2)=λ a=>inner RR a a:=by ext a;exact (real_inner_self_eq_norm_sq a).symm
 rw[h];exact dI.inner RR dI
lemma wL:CD RR ∞ qI:=by unfold qI;exact Real.smoothTransition.contDiff.comp ((dC.sub kk).div_const 3)
lemma ze:HC qI:=by
 refine HasCompactSupport.of_support_subset_isCompact (iB (0:R3) 2) ?_;intro ξ a;rw[Function.mem_support] at a;rw[mmC,dZR]
 by_contra hlt
 push_neg at hlt;exact a (wO hlt.le)
lemma vN (c:RR):CD RR ∞ (λ a:R3=>qI (c • a)):=
 wL.comp (contDiff_const_smul c)
lemma zs {c:RR} (g:c≠0):HC (λ e:R3=>qI (c • e)):=by
 refine HasCompactSupport.of_support_subset_isCompact (iB (0:R3) (2/|c|)) ?_;intro e b;rw[Function.mem_support] at b;rw[mmC,dZR]
 by_contra hlt
 push_neg at hlt;have d:2<=‖c • e‖:=by
  rw[norm_smul,rA];have a:0 < |c|:=abs_pos.mpr g
  have:=(div_lt_iff₀ a).mp hlt
  linarith
 exact b (wO d)
def vi {f:C3} (a:HC f) (b:CD RR ∞ f):SW R3 CC:=
 a.toSchwartzMap b
def zt (M:RR) (a:0 < M):SW R3 CC:=
 vi ((zs (inv_ne_zero a.ne')).comp_left cO0) (Complex.ofRealCLM.contDiff.comp (vN M⁻¹))
lemma vT (M:RR) (b:0 < M) (a:R3):(zt M b:C3) a=(qI (M⁻¹ • a):CC):=rfl
def q2 (j:F3) (f:SW R3 CC):SW R3 CC:=
 SchwartzMap.evalCLM RR R3 CC (e3 j) (SchwartzMap.fderivCLM RR R3 CC f)
lemma qx (j:F3) (f:SW R3 CC) (x:R3):(q2 j f:C3) x=fderiv RR (f:C3) x (e3 j):=rfl
lemma wz (j:F3) (f:SW R3 CC) (e:R3):fourier ((q2 j f:SW R3 CC):C3) e = (2*Real.pi*cI*(e j:CC))*fourier (f:C3) e:=by
 have b:LineDeriv.lineDerivOp (e3 j) f=q2 j f:=rfl;have h:=congr_arg (λ g:SW R3 CC=>g e) (SchwartzMap.fourier_lineDerivOp_eq f (e3 j));rw[b] at h;have d:(fourier (q2 j f):SW R3 CC) e = fourier ((q2 j f:SW R3 CC):C3) e:=
  congrFun (sFC (q2 j f)) e
 have c:(inner ℝ e (e3 j):ℝ)=e j:=by rw[EuclideanSpace.inner_single_right];simp
 have a:Function.HasTemperateGrowth (λ y:R3=>inner RR y (e3 j)):=((innerSL RR).flip (e3 j)).hasTemperateGrowth;rw[<- d,h];simp only[SchwartzMap.smul_apply,sE];rw[SchwartzMap.smulLeftCLM_apply_apply a,c,congrFun (sFC f) e,Complex.real_smul];ring
def wI (m f:SW R3 CC):SW R3 CC:=
 fourierInv (SchwartzMap.smulLeftCLM CC (m:C3) (fourier f))
lemma kF (m f:SW R3 CC) (x:R3):(wI m f:C3) x=fourierInv (λ a:R3=>m a*fourier (f:C3) a) x:=by
 unfold wI;rw[congrFun (SchwartzMap.fourierInv_coe _) x];refine congr_arg (λ h:C3=>fourierInv h x) (funext λ a=>?_);rw[SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,sE,
  congrFun (sFC f) a]
lemma v2 (m f:SW R3 CC) (b:R3):fourier (wI m f:C3) b=m b*fourier (f:C3) b:=by
 unfold wI;set g:SW R3 CC:=SchwartzMap.smulLeftCLM CC (m:C3) (fourier f);have a:fourier ((fourierInv g:SW R3 CC):C3) b=g b:=by rw[<- congrFun (sFC (fourierInv g)) b];exact congr_arg (λ h:SW R3 CC=>h b) (FourierTransform.fourier_fourierInv_eq g)
 rw[a];change (SchwartzMap.smulLeftCLM ℂ (m:R3->ℂ) (fourier f)) b=_;rw[SchwartzMap.smulLeftCLM_apply_apply m.hasTemperateGrowth,sE,
  congrFun (sFC f) b]
lemma k8 (m f:SW R3 CC) (x:R3):(wI m f:C3) x=∫ y,fourierInv (m:C3) (x-y)*(f:C3) y:=by
 rw[kF];simp only[Real.fourierInv_eq,Real.fourier_eq,Circle.smul_def,sE];have h:∀ a:R3,(fC (inner RR a x):CC)*(m a*∫ y,(fC (-inner RR y a):CC)*f y) = ∫ y,((fC (inner RR a (x-y)):CC)*m a)*f y:=λ a=>by
  rw[<- iCM,<- iCM];congr 1;ext y;have d:(fC (inner RR a x):CC)*(fC (-inner RR y a):CC) = (fC (inner RR a (x-y)):CC):=by
   have g:inner RR a x+-inner RR y a=inner RR a (x-y):=by rw[inner_sub_right,real_inner_comm y a];ring
   rw[<- g,AddChar.map_add_eq_mul,Circle.coe_mul]
  calc
   (fC (inner RR a x):CC)*(m a*((fC (-inner RR y a):CC)*f y))
    = ((fC (inner RR a x):CC)*(fC (-inner RR y a):CC))*m a*f y:=by ring
   _=(fC (inner ℝ a (x-y)):ℂ)*m a*f y:=by rw[d]
 simp_rw [h];have b:Ig (uncurry λ a y:R3=>((fC (inner RR a (x-y)):CC)*m a)*f y) (volume.prod vl):=by
  have e:Ig (uncurry λ a y:R3=>‖m a‖*‖f y‖) (volume.prod vl):=m.integrable.n.mul_prod f.integrable.n;refine e.mono' ?_ (aA _ λ ⟨a,y⟩=>?_)
  ·have c:Cn (λ p:R3 × R3=>((fC (inner RR p.1 (x-p.2)):CC)*m p.1)*f p.2):=by
    fun_prop
   exact c.aM
  ·change ‖((fC (inner ℝ a (x-y)):ℂ)*m a)*f y‖<=‖m a‖*‖f y‖
   rw[nM,nM,Circle.norm_coe,one_mul]
 rw[integral_integral_swap b];congr 1;ext y;rw[integral_mul_const]
def qD (M:RR) (a:0 < M) (f:SW R3 CC):SW R3 CC:=
 wI (zt M a) f
def qA (M:RR) (a:0 < M) (f:SW R3 CC):SW R3 CC:=
 f-qD M a f
lemma zA (M:RR) (b:0 < M) (f:SW R3 CC) (a:R3):fourier (qD M b f:C3) a=((qI (M⁻¹ • a):RR):CC)*fourier (f:C3) a:=
 v2 (zt M b) f a
lemma fourier_P_gtS (M:RR) (c:0 < M) (f:SW R3 CC) (b:R3):fourier (qA M c f:C3) b=((1-qI (M⁻¹ • b):RR):CC)*fourier (f:C3) b:=by
 have a:(fourier (qA M c f):SW R3 CC) b = (fourier f:SW R3 CC) b-(fourier (qD M c f):SW R3 CC) b:=by change (SchwartzMap.fourierTransformCLM ℂ (f-qD M c f)) b=_;rw[map_sub];rfl
 rw[<- congrFun (sFC (qA M c f)) b,a,
  congrFun (sFC f) b,congrFun (sFC (qD M c f)) b,
  zA]
 push_cast;ring
lemma za (f:SW R3 CC):∫ x,‖(f:C3) x‖^2=∫ ξ:R3,‖fourier (f:C3) ξ‖^2:=by simpa [sFC] using (SchwartzMap.integral_norm_sq_fourier f).symm
lemma qm (f:SW R3 CC):Ig (λ e:R3=>‖e‖^2*‖fourier (f:C3) e‖^2) vl:=by
 set g:SW R3 CC:=fourier f;have a:∀ e:R3,fourier (f:C3) e=g e:=λ e=>(congrFun (sFC f) e).symm;simp_rw [a];obtain ⟨C,b⟩:=g.decay' 2 0;refine (g.integrable.n.const_mul (max C 0)).mono' (by fun_prop) (aA _ λ e=>?_);rw[rN (by positivity)];have c:‖e‖^2*‖g e‖<=max C 0:=by
  have d:‖e‖^2*‖g e‖<=C:=by change ‖e‖^2*‖g.toFun e‖<=C;simpa [nIF0] using b e
  exact d.trans (l1 _ _)
 calc
  ‖e‖^2*‖g e‖^2=(‖e‖^2*‖g e‖)*‖g e‖:=by ring
  _ <= max C 0*‖g e‖:=mR c (nN _)
lemma qw (f:SW R3 CC):∫ x,(∑ j,‖fderiv RR (f:C3) x (e3 j)‖^2) = (4*Real.pi^2)*∫ ξ:R3,‖ξ‖^2*‖fourier (f:C3) ξ‖^2:=by
 have a:=qm f;have c:∀ j,Ig (λ ξ:R3=>(ξ j)^2*‖fourier (f:C3) ξ‖^2) vl:=λ j=>by
  refine a.mono' ?_ (aA _ λ ξ=>?_)
  ·rw[<- sFC f]
   exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier f).cn.n.pow 2)).aM
  ·rw[rN (by positivity)]
   have h1:|ξ j|<=‖ξ‖:=by simpa only [rA] using PiLp.norm_apply_le ξ j
   have h:(ξ j)^2<=‖ξ‖^2:=by nlinarith [sq_abs (ξ j),aN (ξ j),nN ξ]
   exact mR h (sN _)
 have b:∀ j,Ig (λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) vl:=λ j=>by
  have k:=(q2 j f).memLp 2 vl;simpa [qx,Real.rpow_two] using k.integrable_norm_rpow (by norm_num) (by norm_num)
 have d:∀ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2 = (4*Real.pi^2)*∫ ξ:R3,(ξ j)^2*‖fourier (f:C3) ξ‖^2:=λ j=>by
  change ∫ x,‖(q2 j f:R3->ℂ) x‖^2=_;rw[za (q2 j f)];have e:(λ ξ:R3=>‖fourier (q2 j f:C3) ξ‖^2) = λ ξ:R3=>(4*Real.pi^2)*((ξ j)^2*‖fourier (f:C3) ξ‖^2):=by
   ext ξ;rw[wz,nM,mul_pow,nM,nM,nM];simp only[Complex.norm_ofNat,cNR,Complex.norm_I,rA,aOP Real.pi_pos,mul_one];have g:|ξ j|^2=(ξ j)^2:=sq_abs _
   calc
    (2*Real.pi*|ξ j|)^2*‖fourier (f:C3) ξ‖^2
     = (4*Real.pi^2)*(|ξ j|^2*‖fourier (f:C3) ξ‖^2):=by ring
    _=(4*Real.pi^2)*((ξ j)^2*‖fourier (f:R3->ℂ) ξ‖^2):=by rw[g]
  rw[e,iCM]
 rw[iF fU λ j _=>b j];simp_rw [d];rw[<- fM];congr 1;rw[<- iF fU λ j _=>c j];congr 1;ext ξ;rw[<- Finset.sum_mul,EuclideanSpace.norm_sq_eq];congr 1;refine fSC rfl λ j _=>by rw[rA,sq_abs]
end
end OMA.LPToolkit
namespace OMA.FLIMWeight
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric
open scoped ENNReal NNReal BigOperators ContDiff
open OMA.LPToolkit
def pd (j:F3) (f:R3->RR) (x:R3):RR:=fderiv RR f x (e3 j)
def q7 (a:RR) (z:R3):RR:=√(‖z‖^2+a^2)
def qe (J a:RR):RR:=
 Real.smoothTransition a*Real.smoothTransition (J-a)
def ar (J Rm r:RR):RR:=
 if r<=Rm then 1
 else (J-1)⁻¹*∫ a in Icc (Real.log (r/Rm)) J,qe J a
def kE (J b r:RR):RR:=
 (J-1)⁻¹*∫ a in (Real.log (r/b))..J,qe J a
def qd (J a r:RR):RR:=
 -(J-1)⁻¹*qe J (Real.log (r/a))/r
def ga (J a:RR) (x:R3):R3:=
 (ar J a ‖x‖/‖x‖) • x
def la (J a:RR) (x:R3):RR:=
 (2*ar J a ‖x‖-if ‖x‖<=a then 0 else (J-1)⁻¹*Real.smoothTransition (Real.log (‖x‖/a)) *Real.smoothTransition (J-Real.log (‖x‖/a)))/‖x‖
def q9 (J b a:RR) (z:R3):R3:=
 (ar J b (q7 a z)/q7 a z) • z
lemma qy (J:RR):CD RR ∞ (qe J):=
 Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp (dC.sub dI))
lemma w5 (J a:RR):0<=qe J a:=
 mN (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
lemma zh (J a:RR):qe J a<=1:=by
 have h1:=Real.smoothTransition.nonneg a;have h2:=Real.smoothTransition.le_one a;have h3:=Real.smoothTransition.nonneg (J-a);have h4:=Real.smoothTransition.le_one (J-a);unfold qe;nlinarith
lemma w4 {J a:RR} (h:a<=0):qe J a=0:=by unfold qe;rw[Real.smoothTransition.zero_of_nonpos h,zero_mul]
lemma w6 {J a:RR} (h:J<=a):qe J a=0:=by unfold qe;rw[Real.smoothTransition.zero_of_nonpos (show J-a<=0 by linarith),mul_zero]
lemma vW (x:RR):Real.smoothTransition x+Real.smoothTransition (1-x)=1:=by
 by_cases h0:x<=0
 ·rw[Real.smoothTransition.zero_of_nonpos h0,Real.smoothTransition.one_of_one_le (by linarith),zero_add]
 ·by_cases h1:1<=x
  ·rw[Real.smoothTransition.one_of_one_le h1,Real.smoothTransition.zero_of_nonpos (by linarith),add_zero]
  ·push Not at h0 h1
   have b:0<1-x:=(by linarith);unfold Real.smoothTransition;have a:expNegInvGlue x+expNegInvGlue (1-x)≠0:=(add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos b)).ne';rw[show 1-(1-x)=x by ring,add_comm (expNegInvGlue (1-x)) (expNegInvGlue x)]
   field_simp [a]
lemma wt:∫ τ in Icc (0:RR) 1,Real.smoothTransition τ=1/2:=by
 have e:Cn Real.smoothTransition:=Real.smoothTransition.continuous;have d:Cn (λ τ:RR=>Real.smoothTransition (1 - τ)):=e.comp (cC.sub c0);have g:∫ τ in Icc (0:RR) 1,Real.smoothTransition τ=∫ τ in (0:RR)..1,Real.smoothTransition τ:=by rw[intervalIntegral.integral_of_le (by norm_num:(0:ℝ)<=1),MeasureTheory.integral_Icc_eq_integral_Ioc]
 have h2:∫ τ in (0:RR)..1,Real.smoothTransition (1 - τ)=∫ τ in (0:RR)..1,Real.smoothTransition τ:=by simpa [sub_zero,sub_self] using intervalIntegral.integral_comp_sub_left (λ x=>Real.smoothTransition x) (1:RR) (a:=(0:RR)) (b:=1)
 have h3:(∫ τ in (0:RR)..1,Real.smoothTransition τ)+(∫ τ in (0:RR)..1,Real.smoothTransition (1 - τ))=1:=by rw[<- intervalIntegral.integral_add (e.intervalIntegrable (μ:=volume) 0 1) (d.intervalIntegrable (μ:=vl) 0 1)];have c:(λ τ=>Real.smoothTransition τ+Real.smoothTransition (1 - τ))=λ _=>(1:RR):=funext vW;rw[c];simp
 rw[g];linarith
lemma zd {J:RR} (hJ:2<=J):∫ τ in (0:RR)..J,qe J τ=J-1:=by
 have h:Cn (qe J):=(qy J).cn;have k:=intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ:=vl) 0 1) (h.intervalIntegrable (μ:=vl) 1 J);have j:=intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ:=vl) 1 (J-1)) (h.intervalIntegrable (μ:=vl) (J-1) J);rw[<- k,<- j];have p:∫ τ in (0:RR)..1,qe J τ=1/2:=by
  have c:EqOn (qe J) Real.smoothTransition (uIcc 0 1):=λ τ hτ=>by rw[uIcc_of_le (by norm_num:(0:ℝ)<=1)] at hτ;unfold qe;rw[Real.smoothTransition.one_of_one_le (x:=J - τ) (by linarith [hτ.2]),mul_one]
  rw[intervalIntegral.integral_congr c,intervalIntegral.integral_of_le (by norm_num),<- MeasureTheory.integral_Icc_eq_integral_Ioc,wt]
 have n:∫ τ in (1:RR)..(J-1),qe J τ=J-2:=by
  have c:EqOn (qe J) (λ _=>(1:RR)) (uIcc 1 (J-1)):=λ τ hτ=>by rw[uIcc_of_le (by linarith:(1:ℝ)<=J-1)] at hτ;unfold qe;rw[Real.smoothTransition.one_of_one_le hτ.1,Real.smoothTransition.one_of_one_le (by linarith [hτ.2]),mul_one]
  rw[intervalIntegral.integral_congr c];simp;ring
 have m:∫ τ in (J-1)..J,qe J τ=1/2:=by
  have c:EqOn (qe J) (λ τ=>Real.smoothTransition (J - τ)) (uIcc (J-1) J):=λ τ hτ=>by rw[uIcc_of_le (by linarith:J-1<=J)] at hτ;unfold qe;rw[Real.smoothTransition.one_of_one_le (by linarith [hτ.1]),one_mul]
  rw[intervalIntegral.integral_congr c];have g:=intervalIntegral.integral_comp_sub_left (λ x=>Real.smoothTransition x) J (a:=J-1) (b:=J);have e:J-(J-1)=(1:RR):=(by ring);have d:J-J=(0:RR):=by ring
  rw[e,d] at g;rw[g,intervalIntegral.integral_of_le (by norm_num),<- MeasureTheory.integral_Icc_eq_integral_Ioc,wt]
 rw[p,n,m];ring
lemma kJ {J h r:RR} (m:2<=J) (j:0 < h) (k:0<r):ar J h r=kE J h r:=by
 have g:Cn (qe J):=(qy J).cn;unfold ar kE;split_ifs with hle
 ·have c:Real.log (r/h)<=0:=Real.log_nonpos (dN k.le j.le) ((div_le_one j).mpr hle)
  have e:=intervalIntegral.integral_add_adjacent_intervals (g.intervalIntegrable (μ:=vl) (Real.log (r/h)) 0) (g.intervalIntegrable (μ:=vl) 0 J);have d:∫ b in (Real.log (r/h))..(0:RR),qe J b=0:=by
   have a:EqOn (qe J) (λ _=>(0:RR)) (uIcc (Real.log (r/h)) 0):=λ b hτ=>by rw[uIcc_of_le c] at hτ;exact w4 hτ.2
   rw[intervalIntegral.integral_congr a];simp
  rw[<- e,d,zero_add,zd m,inv_mul_cancel₀ (by linarith)]
 ·push_neg at hle
  by_cases hJle:Real.log (r/h)<=J
  ·rw[intervalIntegral.integral_of_le hJle,MeasureTheory.integral_Icc_eq_integral_Ioc]
  ·push_neg at hJle
   rw[Set.Icc_eq_empty (not_le.mpr hJle),setIntegral_empty,mul_zero];have d:∫ b in J..(Real.log (r/h)),qe J b=0:=by
    have a:EqOn (qe J) (λ _=>(0:RR)) (uIcc J (Real.log (r/h))):=λ b hτ=>by rw[uIcc_of_le hJle.le] at hτ;exact w6 hτ.1
    rw[intervalIntegral.integral_congr a];simp
   rw[intervalIntegral.integral_symm,d,neg_zero,mul_zero]
lemma zu {J Rm:RR} (hJ:2<=J) (r:RR):0<=ar J Rm r:=by
 unfold ar;split_ifs
 ·norm_num
 ·exact mN (iV (by linarith)) (sIN mI λ a _=>w5 J a)
lemma zX {J j:RR} (m:2<=J) (k:0 < j) (r:RR):ar J j r<=1:=by
 unfold ar;split_ifs with hr
 ·exact le_rfl
 ·push_neg at hr
  have e:0<=Real.log (r/j):=Real.log_nonneg ((one_le_div k).mpr hr.le);have d:Icc (Real.log (r/j)) J ⊆ Icc 0 J:=Icc_subset_Icc_left e;have h:Cn (qe J):=(qy J).cn;have a:∫ b in Icc (Real.log (r/j)) J,qe J b<=∫ b in Icc (0:RR) J,qe J b:=setIntegral_mono_set h.integrableOn_Icc (oF λ _=>w5 J _) d.eventuallyLE;have c:∫ b in Icc (0:RR) J,qe J b=J-1:=by rw[MeasureTheory.integral_Icc_eq_integral_Ioc,<- intervalIntegral.integral_of_le (by linarith),zd m]
  rw[c] at a;have g:0 < J-1:=by linarith
  calc
   (J-1)⁻¹*∫ b in Icc (Real.log (r/j)) J,qe J b
    <= (J-1)⁻¹*(J-1):=mL a (iV g.le)
   _=1:=inv_mul_cancel₀ g.ne'
lemma vy {J g r:RR} (hJ:2<=J) (e:0 < g) (h:Real.exp J*g<=r):ar J g r=0:=by
 have b:g<r:=by
  have he:1 < Real.exp J:=Real.one_lt_exp_iff.mpr (by linarith);nlinarith
 unfold ar;rw[if_neg (not_le.mpr b)];have a:J<=Real.log (r/g):=by rw[Real.le_log_iff_exp_le (div_pos (e.trans b) e),le_div_iff₀ e];exact h
 rcases a.eq_or_lt with d | c
 ·rw[<- d,Set.Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,integral_zero_measure,mul_zero]
 ·rw[Set.Icc_eq_empty (not_le.mpr c),setIntegral_empty,mul_zero]
lemma wr {J n r:RR} (t:2<=J) (p:0<n) (q:0<r):HD (ar J n) (qd J n r) r:=by
 have h:ar J n =ᶠ[𝓝 r] kE J n:=by filter_upwards [isOpen_Ioi.mem_nhds q] with s j;exact kJ t p j
 refine HasDerivAt.congr_of_eventuallyEq ?_ h;have a:HD (λ s:RR=>Real.log (s/n)) (r⁻¹) r:=by
  have m:HD (λ s:RR=>s/n) (1/n) r:=(hDI r).div_const n;have k:=m.log (div_pos q p).ne'
  convert k using 1
  field_simp [p.ne',q.ne']
 have b:HD (λ u:RR=>∫ e in u..J,qe J e) (-qe J (Real.log (r/n))) (Real.log (r/n)):=by
  have g:(λ u:RR=>∫ e in u..J,qe J e)=λ u=>-(∫ e in J..u,qe J e):=funext λ u=>intervalIntegral.integral_symm J u;rw[g];exact (intervalIntegral.integral_hasDerivAt_right ((qy J).cn.intervalIntegrable J (Real.log (r/n))) ((qy J).cn.stronglyMeasurableAtFilter vl (𝓝 _)) (qy J).cn.continuousAt).neg
 have d:=(b.comp r a).const_mul (J-1)⁻¹;have c:(J-1)⁻¹*(-qe J (Real.log (r/n))*r⁻¹)=qd J n r:=by unfold qd;ring
 rwa [c] at d
lemma wP {J Rm r:RR} (hJ:2<=J) (a:0<r):|qd J Rm r|<=(J-1)⁻¹/r:=by unfold qd;rw[abs_div,aM,abs_neg,aO (iV (by linarith)),aO (w5 J _),aOP a];exact dLD (mL1 (iV (by linarith)) (zh J _)) a.le
lemma qo {a:RR} (b:0 < a) (z:R3):0<q7 a z:=
 Real.sqrt_pos.mpr (by positivity)
lemma wh (a:RR) (z:R3):‖z‖<=q7 a z:=by
 calc
  ‖z‖=√(‖z‖^2):=(rSqS (nN z)).symm
  _<=√(‖z‖^2+a^2):=rSqL (by linarith [sN a])
lemma vg {a:RR} (b:0<=a) (z:R3):a<=q7 a z:=by
 calc
  a=√(a^2):=(rSqS b).symm
  _<=√(‖z‖^2+a^2):=rSqL (by linarith [sN ‖z‖])
lemma z2 {J e b:RR} (g:2<=J) (d:0 < e) (c:0 < b) (z:R3):‖q9 J e b z‖<=1:=by
 unfold q9;have a:0<q7 b z:=qo c z;rw[norm_smul,rN (dN (zu g _) a.le),div_mul_eq_mul_div];rw[div_le_one a]
 calc
  ar J e (q7 b z)*‖z‖<=1*q7 b z:=
    mul_le_mul (zX g d _) (wh b z) (nN z) zero_le_one
  _=q7 b z:=one_mul _
lemma kh {J b c:RR} (e:2<=J) (a:0 < b) {z:R3} (d:Real.exp J*b<=‖z‖):q9 J b c z=0:=by unfold q9;rw[vy e a (d.trans (wh c z)),zero_div,zero_smul]
lemma zx (a:RR) (z:R3):q7 a z^2=‖z‖^2+a^2:=
 rS (by positivity)
lemma qL {a:RR} (b:0 < a):CD RR ∞ (q7 a):=
 ((contDiff_norm_sq RR).add dC).sqrt λ z=>ne_of_gt (by positivity)
lemma j0 (j k:F3) (z:R3):pd k (λ y:R3=>y.ofLp j) z=if j=k then (1:RR) else 0:=by
 have a:HasFDerivAt (λ y:R3=>y.ofLp j) (EuclideanSpace.proj j:R3 →L[RR] RR) z:=(EuclideanSpace.proj j:R3 →L[RR] RR).hasFDerivAt;change fderiv ℝ (λ y:R3=>y.ofLp j) z (e3 k)=_;rw[a.fderiv];change (e3 k).ofLp j=if j=k then (1:ℝ) else 0;simp[e3,PiLp.single_apply]
lemma kC {n:RR} (p:0<n) (j:F3) (z:R3):pd j (q7 n) z=z.ofLp j/q7 n z:=by
 have a:(λ y:R3=>‖y‖^2+n^2) = (λ t=>inner RR (id t) (id t))+λ _=>n^2:=by ext y;simp[real_inner_self_eq_norm_sq]
 have d:HasFDerivAt (λ y:R3=>‖y‖^2+n^2) (2 • innerSL RR z) z:=by
  have m:=((hasFDerivAt_id z).inner RR (hasFDerivAt_id z)).add (hasFDerivAt_const (n^2) z);have g:DA RR (λ y:R3=>‖y‖^2+n^2) z:=by rw[a];exact m.differentiableAt
  have e:fderiv RR (λ y:R3=>‖y‖^2+n^2) z=2 • innerSL RR z:=by rw[a,m.fderiv];ext v;simp[two_smul,innerSL_apply_apply,real_inner_comm]
  exact e ▸ g.hasFDerivAt
 have b:HasFDerivAt (q7 n) ((1/(2*√(‖z‖^2+n^2))) • (2 • innerSL RR z)) z:=(Real.hasDerivAt_sqrt (ne_of_gt (by positivity:0<‖z‖^2+n^2))).comp_hasFDerivAt z d;change fderiv ℝ (q7 n) z (e3 j)=_;rw[b.fderiv];simp only[ContinuousLinearMap.smul_apply,sE,innerSL_apply_apply];have c:inner RR z (e3 j)=z.ofLp j:=by
  rw[EuclideanSpace.inner_eq_star_dotProduct];simp only[e3,dotProduct,star_trivial,EuclideanSpace.single_apply];rw[Finset.sum_eq_single j]
  ·simp
  ·intro i _ k;simp[k]
  ·intro h;exact absurd (f1 j) h
 rw[c];unfold q7;have hr:0<√(‖z‖^2+n^2):=Real.sqrt_pos.mpr (by positivity);field_simp;ring
lemma k7 {J r q:RR} (u:2<=J) (t:0<r) (s:0<q) (j k:F3) (z:R3):pd j (λ y:R3=>(q9 J r q y).ofLp k) z = ar J r (q7 q z)*((if k=j then (1:RR) else 0)/q7 q z - z.ofLp k*z.ofLp j/q7 q z^3) +qd J r (q7 q z)*(z.ofLp k*z.ofLp j/q7 q z^2):=by
 have a:0<q7 q z:=qo s z;have b:DA ℝ (q7 q) z:=((qL s).df (by simp)) z;have e:DA RR (λ y:R3=>ar J r (q7 q y)) z:=(wr u t a).differentiableAt.comp z b;have m:=(hasDerivAt_inv a.ne').comp_hasFDerivAt z b.hasFDerivAt;have n:=e.hasFDerivAt.mul m;have g:DA RR (λ y:R3=>y.ofLp k) z:=(EuclideanSpace.proj k:R3 →L[RR] RR).differentiableAt;have p:(λ y:R3=>(q9 J r q y).ofLp k) = λ y=>(ar J r (q7 q y)*(q7 q y)⁻¹)*y.ofLp k:=by ext y;simp[q9,div_eq_mul_inv]
 rw[p];have h:=n.mul g.hasFDerivAt;have c:fderiv RR (λ y:R3=>ar J r (q7 q y)) z (e3 j) = qd J r (q7 q z)*(z.ofLp j/q7 q z):=by
  have d:=(wr u t a).comp_hasFDerivAt z b.hasFDerivAt;change fderiv ℝ (ar J r ∘ q7 q) z (e3 j)=_;rw[d.fderiv];simp only[ContinuousLinearMap.smul_apply,sE];change qd J r (q7 q z)*pd j (q7 q) z=_;rw[kC s j z]
 change fderiv ℝ ((λ y:R3=>ar J r (q7 q y))*((λ y=>y⁻¹) ∘ q7 q)*λ y=>y.ofLp k) z (e3 j)=_;rw[h.fderiv];simp only[ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,sE,Pi.mul_apply,Function.comp_apply];change (ar J r (q7 q z)*(q7 q z)⁻¹)*pd j (λ y:R3=>y.ofLp k) z +z.ofLp k*(ar J r (q7 q z)*(-(q7 q z^2)⁻¹*pd j (q7 q) z) +(q7 q z)⁻¹*fderiv RR (λ y:R3=>ar J r (q7 q y)) z (e3 j))=_;rw[j0 k j z,c,kC s j z];field_simp [a.ne'];ring
lemma zk {r:RR} (hr:0<=r):(vl (cB (0:R3) r)).toReal<=(2*r)^3:=by
 have b:cB (0:R3) r ⊆ (MeasurableEquiv.toLp 2 (F3->RR)) '' (Set.univ.pi λ _:F3=>Icc (-r) r):=by
  intro x d;rw[mmC,dZR] at d;refine ⟨x.ofLp,?_,rfl⟩;intro i _;have j:|x.ofLp i|<=r:=by
   have:=PiLp.norm_apply_le x i;rw[rA] at this;exact this.trans d
  exact abs_le.mp j
 have e:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (F3);have a:vl ((MeasurableEquiv.toLp 2 (F3->RR)) '' (Set.univ.pi λ _:F3=>Icc (-r) r)) = ENNReal.ofReal ((2*r)^3):=by
  have c:(MeasurableEquiv.toLp 2 (F3->RR)) '' (Set.univ.pi λ _:F3=>Icc (-r) r) = (MeasurableEquiv.toLp 2 (F3->RR)).symm ⁻¹' (Set.univ.pi λ _:F3=>Icc (-r) r):=by
   ext x;constructor
   ·rintro ⟨y,h,rfl⟩;exact h
   ·intro d;exact ⟨x.ofLp,d,rfl⟩
  rw[c,e.measure_preimage (MeasurableSet.univ_pi λ _=>mI).nullMeasurableSet];change Measure.pi (λ _:Fin 3=>(volume:Measure ℝ)) (Set.univ.pi λ _:Fin 3=>Icc (-r) r)=_;rw[Measure.pi_pi];simp only[Real.volume_Icc,sub_neg_eq_add,<- two_mul,Finset.prod_const,fCU,Fintype.card_fin];rw[<- ENNReal.ofReal_pow (by positivity)]
 have g:vl (cB (0:R3) r)<=ENNReal.ofReal ((2*r)^3):=(measure_mono b).trans_eq a;exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (toR (by positivity))
lemma zj {R F:RR} (hR:0 < R) (G:0 < F):∫ z in cB (0:R3) R,(1/q7 F z)^2<=64*R:=by
 have g:Cn (λ z:R3=>(1/q7 F z)^2):=(cC.div (qL G).cn λ z=>(qo G z).ne').pow 2;have n:I0 (λ z:R3=>(1/q7 F z)^2) (cB (0:R3) R) vl:=g.cO.integrableOn_compact (iB 0 R);have a:∫⁻ z in cB (0:R3) R,ENNReal.ofReal ((1/q7 F z)^2) <= ENNReal.ofReal (64*R):=by
  let A:ℕ->Set R3:=λ m=>{z:R3 | R/2^(m+1)<‖z‖/\‖z‖<=R/2^m};have y:∀ m,MsS (A m):=λ m=>(mT mC cN.ms).inter (mLe cN.ms mC);have q:cB (0:R3) R \ {(0:R3)} ⊆ ⋃ m:ℕ,A m:=by
   intro z ⟨h,s⟩;rw[mmC,dZR] at h;have r:0<‖z‖:=norm_pos_iff.mpr (by simpa using s);obtain ⟨m,w⟩:∃ m:ℕ,R/2^(m+1)<‖z‖/\‖z‖<=R/2^m:=by
    have c:∃ m:ℕ,R/2^(m+1)<‖z‖:=by
     obtain ⟨m,w⟩:=exists_nat_gt (R/‖z‖);refine ⟨m,?_⟩;have E:(m:RR)<2^(m+1):=by
      have D:(m:RR)<(2:RR)^m:=by exact_mod_cast Nat.lt_two_pow_self
      have C:(2:RR)^(m+1)=2*(2:RR)^m:=(by ring);linarith [show (0:RR)<2^m by positivity]
     rw[div_lt_iff₀ (by positivity:(0:ℝ)<2^(m+1))];have B:=(div_lt_iff₀ r).mp w;nlinarith
    classical
    let m:=Nat.find c;have v:R/2^(m+1)<‖z‖:=Nat.find_spec c;have u:‖z‖<=R/2^m:=by
     rcases hm_eq:m with _ | k
     ·simpa using h
     ·have x:k < Nat.find c:=by change k < m;omega
      have d:=Nat.find_min c x;push Not at d;exact d
    exact ⟨m,v,u⟩
   exact Set.mem_iUnion.mpr ⟨m,w⟩
  have e:vl ({(0:R3)}:Set R3)=0:=measure_singleton (0:R3);have b:∫⁻ z in cB (0:R3) R,ENNReal.ofReal ((1/q7 F z)^2) = ∫⁻ z in cB (0:R3) R \ {(0:R3)},ENNReal.ofReal ((1/q7 F z)^2):=by refine (setLIntegral_congr ?_).symm;exact MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right e)
  rw[b]
  calc
   ∫⁻ z in cB (0:R3) R \ {(0:R3)},ENNReal.ofReal ((1/q7 F z)^2)
    <= ∫⁻ z in ⋃ m:ℕ,A m,ENNReal.ofReal ((1/q7 F z)^2):=lintegral_mono_set q
   _<=∑' m:ℕ,∫⁻ z in A m,ENNReal.ofReal ((1/q7 F z)^2):=lintegral_iUnion_le _ _
   _<=∑' m:ℕ,ENNReal.ofReal (32*R*(1/2:RR)^m):=by
     refine ENNReal.tsum_le_tsum λ m=>?_
     have t:∀ z∈A m,ENNReal.ofReal ((1/q7 F z)^2) <=
       ENNReal.ofReal ((2^(m+1)/R)^2):=λ z hz=>by
      refine eRl ?_
      have D:R/2^(m+1)<=q7 F z:=hz.1.le.trans (wh F z)
      have C:1/q7 F z<=2^(m+1)/R:=by
       rw[one_div,<- inv_div]
       exact inv_anti₀ (by positivity) D
      exact pL (dN zero_le_one (qo G z).le) C 2
     calc
      ∫⁻ z in A m,ENNReal.ofReal ((1/q7 F z)^2)
       <= ∫⁻ _z in A m,ENNReal.ofReal ((2^(m+1)/R)^2):=
        setLIntegral_mono' (y m) t
      _=ENNReal.ofReal ((2^(m+1)/R)^2)*vl (A m):=setLIntegral_const _ _
      _<=ENNReal.ofReal ((2^(m+1)/R)^2)*vl (cB (0:R3) (R/2^m)):=
        mM' le_rfl (measure_mono λ z hz=>by rw[mmC,dZR];exact hz.2)
      _<=ENNReal.ofReal ((2^(m+1)/R)^2)*ENNReal.ofReal ((2*(R/2^m))^3):=by
        refine mM' le_rfl ?_
        have p:vl (cB (0:R3) (R/2^m))≠⊤:=
         measure_closedBall_lt_top.ne
        rw[<- ENNReal.ofReal_toReal p]
        exact eRl (zk (by positivity))
      _=ENNReal.ofReal (32*R*(1/2:RR)^m):=by
        rw[<- eRm (by positivity)]
        congr 1;rw[one_div,inv_pow];field_simp;ring
   _=ENNReal.ofReal (64*R):=by
     have j:Summable (λ m:ℕ=>32*R*(1/2:RR)^m):=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _;rw[<- ENNReal.ofReal_tsum_of_nonneg (λ m=>by positivity) j,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)];congr 1;ring
 rw[<- ofReal_integral_eq_lintegral_ofReal n (oF λ _=>sN _)] at a;exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp a
end
end OMA.FLIMWeight
namespace OMA.KV_FLIM_H3
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma wV {M:RR} (a:0 < M) (f:SW R3 CC) (x:R3):(qD M a f:C3) x+(qA M a f:C3) x=(f:C3) x:=by unfold qA;change (qD M a f:R3->ℂ) x+((f:R3->ℂ) x-(qD M a f:R3->ℂ) x)=(f:R3->ℂ) x;ring
lemma zQ {M:RR} (h:0 < M) (f:SW R3 CC) (x:R3):(qA M h f:C3) x = fourierInv (λ g:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • g‖^2)/3):RR):CC)*fourier (f:C3) g) x:=by
 unfold qA;change (f:R3->ℂ) x-(qD M h f:R3->ℂ) x=_;have b:(f:C3) x=fourierInv (fourier (f:C3)) x:=by
  have a:Ig (fourier (f:C3)) vl:=by rw[<- sFC];exact (fourier f).integrable
  exact (congrFun (f.cn.fourierInv_fourier_eq f.integrable a) x).symm
 rw[b,qD,kF];simp only[Real.fourierInv_eq,Circle.smul_def,sE];have d:Ig (λ g:R3=>(fC (inner RR g x):CC)*fourier (f:C3) g) vl:=by
  have a:Ig (fourier (f:C3)) vl:=by rw[<- sFC];exact (fourier f).integrable
  refine a.n.mono' ?_ (aA _ λ g=>?_)
  ·have e:Cn (fourier (f:C3)):=by
    rw[<- sFC];exact (fourier f).continuous
   exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (c0.inner cC)).mul e).aM
  ·rw[nM,Circle.norm_coe,one_mul]
 have c:Ig (λ g:R3=>(fC (inner RR g x):CC)*((zt M h:C3) g*fourier (f:C3) g)) vl:=by
  have a:Ig (fourier (f:C3)) vl:=by rw[<- sFC];exact (fourier f).integrable
  refine a.n.mono' ?_ (aA _ λ g=>?_)
  ·have e:Cn (fourier (f:C3)):=by
    rw[<- sFC];exact (fourier f).continuous
   exact (((continuous_subtype_val.comp Real.continuous_fourierChar).comp (c0.inner cC)).mul ((zt M h).cn.mul e)).aM
  ·rw[nM,Circle.norm_coe,one_mul,nM,vT,cNR,rN (wc _)]
   exact mL1L (nN _) (wd _)
 rw[<- integral_sub d c];congr 1;ext g;rw[vT];unfold qI;push_cast;ring
end
end OMA.KV_FLIM_H3
namespace OMA.KV_FLIM_H3
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform
open OMA.LPToolkit OMA.FLIMWeight
open scoped ENNReal NNReal BigOperators ContDiff
lemma ka (f g:SW R3 CC) (a:R3):fourier ((f-g:SW R3 CC):C3) a=fourier (f:C3) a-fourier (g:C3) a:=by rw[<- sFC,<- sFC,<- sFC];change (SchwartzMap.fourierTransformCLM ℂ (f-g)) a=_;rw[map_sub,SchwartzMap.sub_apply];rfl
lemma fourier_P_gtS {M:RR} (b:0 < M) (f:SW R3 CC) (a:R3):fourier (qA M b f:C3) a=((1-qI (M⁻¹ • a):RR):CC)*fourier (f:C3) a:=by unfold qA;rw[ka,zA];push_cast;ring
def w2 (f g:SW R3 CC):SW R3 CC:=
 SchwartzMap.smulLeftCLM CC (f:C3) g
lemma qR (f g:SW R3 CC) (x:R3):(w2 f g:C3) x=(f:C3) x*(g:C3) x:=by change SchwartzMap.smulLeftCLM ℂ (f:R3->ℂ) g x=_;rw[SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,sE]
def kQ (f:SW R3 CC):SW R3 CC where
 toFun x:=sR ((f:C3) x)
 smooth':=Complex.conjCLE.contDiff.comp f.smooth'
 decay' k n:=by
  obtain ⟨C,b⟩:=f.decay' k n;refine ⟨C,λ x=>?_⟩;have a:ContDiffAt RR n (f:C3) x:=f.smooth'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top);have g:iteratedFDeriv RR n (λ y=>sR ((f:C3) y)) x = Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x):=Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left a (by simp);rw[g];have e:‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x)‖ <= ‖Complex.conjCLE.toContinuousLinearMap‖*‖iteratedFDeriv RR n (f:C3) x‖:=ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _;have d:‖Complex.conjCLE.toContinuousLinearMap‖<=1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one λ z=>by simp
  have c:‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap (iteratedFDeriv RR n (f:C3) x)‖ <= ‖iteratedFDeriv RR n (f:C3) x‖:=e.trans (mL1L (nN _) d);exact (mL c (pN (nN x) k)).trans (b x)
def qi (b:SW R3 CC):SW R3 CC:=
 let a:=w2 b (kQ b)
 w2 (w2 a a) b
lemma qK (b:SW R3 CC) (x:R3):(qi b:C3) x=((‖(b:C3) x‖^4:RR):CC)*(b:C3) x:=by
 dsimp only [qi];rw[qR,qR,qR];change (((b:R3->ℂ) x*starRingEnd ℂ ((b:R3->ℂ) x)) *((b:C3) x*sR ((b:C3) x)))*(b:C3) x=_;have a:(b:C3) x*sR ((b:C3) x)=((‖(b:C3) x‖^2:RR):CC):=by rw[Complex.mul_conj,zNS]
 rw[a,<- Complex.ofReal_mul];congr 2;ring
lemma vz {M:RR} (r:0 < M) (f:SW R3 CC):(∫ x,‖(qA M r f:C3) x‖^2)^(1/2:RR) <= (2*π*M)⁻¹*(∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2)^(1/2:RR):=by
 have e:∫ x,‖(qA M r f:C3) x‖^2 <= (2*π*M)⁻¹^2*∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by
  rw[za (qA M r f)];have d:=qw f;have b:∀ j,Ig (λ x:R3=>‖fderiv RR (f:C3) x (e3 j)‖^2) vl:=λ j=>by simpa [qx] using ((q2 j f).memLp 2 volume).n.integrable_sq
  rw[iF fU λ j _=>b j] at d;have h:∫ a:R3,‖fourier (qA M r f:C3) a‖^2 <= M⁻¹^2*∫ a:R3,‖a‖^2*‖fourier (f:C3) a‖^2:=by
   rw[<- iCM];have k:Ig (λ a:R3=>‖fourier (qA M r f:C3) a‖^2) vl:=by
    have:=((fourier (qA M r f)).memLp 2 vl).n.integrable_sq
    simpa [sFC] using this
   refine iE k ((qm f).const_mul (M⁻¹^2)) λ a=>?_;rw[fourier_P_gtS r f a,nM,cNR,rN (sub_nonneg.mpr (wd _)),mul_pow]
   by_cases hleM:‖a‖<=M
   ·have q:‖M⁻¹ • a‖<=1:=by
     rw[norm_smul,rN (iV r.le),inv_mul_le_iff₀ r];linarith
    rw[zz q,sub_self,zero_pow two_ne_zero,zero_mul];positivity
   ·push Not at hleM
    have p:(1-qI (M⁻¹ • a))^2<=1:=by
     have h0:=wc (M⁻¹ • a);have q:=wd (M⁻¹ • a);nlinarith
    have m:1<=M⁻¹^2*‖a‖^2:=by rw[<- mul_pow,inv_mul_eq_div,one_le_sq_iff_one_le_abs,aOP (div_pos (r.trans hleM) r),one_le_div r];exact hleM.le
    calc
     (1-qI (M⁻¹ • a))^2*‖fourier (f:C3) a‖^2
      <= 1*‖fourier (f:C3) a‖^2:=mR p (sN _)
     _<=(M⁻¹^2*‖a‖^2)*‖fourier (f:C3) a‖^2:=mR m (sN _)
     _=M⁻¹^2*(‖a‖^2*‖fourier (f:C3) a‖^2):=by ring
  refine h.trans_eq ?_;have g:4*π^2≠0:=(by positivity);have hkin':∫ a:R3,‖a‖^2*‖fourier (f:C3) a‖^2 = (4*π^2)⁻¹*∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by field_simp [g];linarith
  rw[hkin'];field_simp [Real.pi_pos.ne',r.ne'];ring
 have c:=Real.rpow_le_rpow (iNn λ _=>sN _) e (by norm_num:(0:RR)<=1/2);refine c.trans_eq ?_;rw[Real.mul_rpow (by positivity) (fN λ _ _=>iNn λ _=>sN _),<- rC _ 2,<- rRM (by positivity),
  show ((2:ℕ):RR)*(1/2:RR)=1 by norm_num,r1]
end
end OMA.KV_FLIM_H3
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
def qs (J b a:RR) (z:R3):RR:=
 ∑ k,pd k (λ y:R3=>(q9 J b a y).ofLp k) z
lemma kD {J d c:RR} (h:2<=J) (g:0 < d) (e:0 < c) (z:R3):qs J d c z = ar J d (q7 c z)*(3/q7 c z-‖z‖^2/q7 c z^3) +qd J d (q7 c z)*(‖z‖^2/q7 c z^2):=by
 unfold qs;have a:∀ k,pd k (λ y:R3=>(q9 J d c y).ofLp k) z = ar J d (q7 c z)*(1/q7 c z-(z.ofLp k)^2/q7 c z^3) +qd J d (q7 c z)*((z.ofLp k)^2/q7 c z^2):=λ k=>by rw[k7 h g e k k z];simp[sq]
 simp_rw [a,fA,<- fM,Finset.sum_sub_distrib,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul,<- Finset.sum_div];have b:∑ k,(z.ofLp k)^2=‖z‖^2:=by rw[EuclideanSpace.norm_sq_eq];simp[rA,sq_abs]
 rw[b];ring
lemma kg {J j h:RR} (m:2<=J) (g:0 < j) (k:0 < h) {z:R3} (n:Real.exp J*j<=‖z‖):qs J j h z=0:=by
 rw[kD m g k z];have e:Real.exp J*j<=q7 h z:=n.trans (wh h z);have b:ar J j (q7 h z)=0:=vy m g e;have a:J<=Real.log (q7 h z/j):=by
  have c:0<q7 h z:=qo k z;rw[Real.le_log_iff_exp_le (div_pos c g),le_div_iff₀ g];exact e
 have d:qd J j (q7 h z)=0:=by unfold qd;rw[w6 a];ring
 rw[b,d];ring
lemma zP {m J n r:RR} (s:4<=m) (hJ:2*m<=J) (p:0<n) (q:0<r) (t:r<=Real.exp (J-m)*n):(m-1)/(J-1)<=ar J n r:=by
 have k:2<=J:=by linarith
 have h:0 < J-1:=by linarith
 unfold ar;split_ifs with hle
 ·rw[div_le_one h];linarith
 ·push Not at hle
  have e:Real.log (r/n)<=J-m:=by rw[Real.log_le_iff_le_exp (div_pos q p),div_le_iff₀ p];exact t
  have d:Icc (J-m) (J-1) ⊆ Icc (Real.log (r/n)) J:=Icc_subset_Icc e (by linarith);have j:Cn (qe J):=(qy J).cn;have a:∫ c in Icc (J-m) (J-1),qe J c <= ∫ c in Icc (Real.log (r/n)) J,qe J c:=setIntegral_mono_set j.integrableOn_Icc (oF λ _=>w5 J _) d.eventuallyLE;have g:∫ c in Icc (J-m) (J-1),qe J c=m-1:=by
   have b:EqOn (qe J) (λ _=>(1:RR)) (Icc (J-m) (J-1)):=λ c hτ=>by unfold qe;rw[Real.smoothTransition.one_of_one_le (by linarith [hτ.1]),Real.smoothTransition.one_of_one_le (x:=J-c) (by linarith [hτ.2]),mul_one]
   rw[sICF mI b,setIntegral_const,sE,mul_one,Real.volume_real_Icc_of_le (by linarith)];ring
  rw[g] at a;rw[div_eq_inv_mul];exact mL a (iV h.le)
lemma kV {J k e g:RR} (n:2<=J) (m:0 < k) (h:0 < e) (j:e<=g):ar J k g<=ar J k e:=by
 have a:∀ r∈Icc e g,HD (ar J k) (qd J k r) r:=λ r hr=>wr n m (lT h hr.1);have c:∀ r∈Icc e g,qd J k r<=0:=λ r hr=>by
  unfold qd;have d:0<r:=lT h hr.1
  have:0<=(J-1)⁻¹*qe J (Real.log (r/k)):=mN (iV (by linarith)) (w5 J _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) d.le
 have b:=antitoneOn_of_deriv_nonpos (convex_Icc e g) (λ r hr=>(a r hr).continuousAt.continuousWithinAt) (λ r hr=>(a r (interior_subset hr)).differentiableAt.differentiableWithinAt) (λ r hr=>by rw[(a r (interior_subset hr)).deriv];exact c r (interior_subset hr))
 exact b ⟨le_rfl,j⟩ ⟨j,le_rfl⟩ j
lemma kB {J c:RR} (d:2<=J) (b:0 < c):Antitone (ar J c):=λ r₁ r₂ hle=>by
 by_cases h1:r₁<=c
 ·have a:ar J c r₁=1:=by unfold ar;rw[if_pos h1]
  rw[a];exact zX d b r₂
 ·push Not at h1
  exact kV d b (b.trans h1) hle
lemma wm {e J Rm:RR} (g:4<=e) (k:2*e<=J) (h:0 < Rm) {z:R3} (j:‖z‖<=Real.exp (J-e)*Rm):0<=la J Rm z:=by
 unfold la
 by_cases hz0:z=0
 ·subst hz0;simp
 ·have a:0<‖z‖:=norm_pos_iff.mpr hz0
  refine dN ?_ a.le;have c:=zP g k h a j;have b:0 < J-1:=(by linarith);split_ifs
  ·have:0<=ar J Rm ‖z‖:=zu (Rm:=Rm) (by linarith) _;linarith
  ·have hk:(J-1)⁻¹*Real.smoothTransition (Real.log (‖z‖/Rm)) *Real.smoothTransition (J-Real.log (‖z‖/Rm))<=(J-1)⁻¹:=by
    rw[mul_assoc];exact mL1 (iV b.le) (zh J _)
   have h2:(2*e-2)/(J-1)<=2*ar J Rm ‖z‖:=by
    have h':=mL c (by norm_num:(0:RR)<=2);have d:2*((e-1)/(J-1))=(2*e-2)/(J-1):=(by ring);linarith
   have h3:(J-1)⁻¹=1/(J-1):=(one_div _).symm;have h4:(1:RR)/(J-1)<=(2*e-2)/(J-1):=dLD (by linarith) b.le;linarith
lemma wN {J a:RR} (c:2<=J) (b:0 < a):Mb (la J a):=
 (((mC.mul ((kB c b).ms.comp cN.ms)).sub (Measurable.ite (mLe cN.ms mC) mC ((mC.mul (Real.smoothTransition.continuous.ms.comp (Real.measurable_log.comp (cN.ms.div_const a)))).mul (Real.smoothTransition.continuous.ms.comp (mC.sub (Real.measurable_log.comp (cN.ms.div_const a))))))).div cN.ms)
lemma wE {m:RR} (p:0 < m):∫⁻ z in cB (0:R3) m,ENNReal.ofReal ((1/‖z‖)^2)<=ENNReal.ofReal (64*m):=by
 have g:∀ᵐ z ∂(volume.restrict (cB (0:R3) m)),ENNReal.ofReal ((1/‖z‖)^2)=liminf (λ n:ℕ=>ENNReal.ofReal ((1/q7 ((n:RR)+1)⁻¹ z)^2)) atTop:=by
  have hne0':∀ᵐ z:R3 ∂volume,z≠0:=by rw[ae_iff];simp only[not_not];exact measure_singleton (0:R3)
  have e:∀ᵐ z ∂(volume.restrict (cB (0:R3) m)),z≠0:=by rw[ae_restrict_iff' mB];filter_upwards [hne0'] with z h _;exact h
  filter_upwards [e] with z h;have k:Tendsto (λ n:ℕ=>((n:RR)+1)⁻¹) atTop (𝓝 (0:RR)):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);have d:Tendsto (λ n:ℕ=>q7 ((n:RR)+1)⁻¹ z) atTop (𝓝 ‖z‖):=by
   have j:Tendsto (λ n:ℕ=>‖z‖^2+(((n:RR)+1)⁻¹)^2) atTop (𝓝 (‖z‖^2+0^2)):=tendsto_const_nhds.add (k.pow 2);simpa only [Function.comp_def,q7,rSqS (nN z),zero_pow two_ne_zero,add_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp j
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((tendsto_const_nhds.div d (norm_pos_iff.mpr h).ne').pow 2))).liminf_eq.symm
 rw[lintegral_congr_ae g];refine (lintegral_liminf_le' λ n=>(ENNReal.continuous_ofReal.measurable.comp (((cC.div (qL (by positivity)).cn λ z=>(qo (by positivity) z).ne').pow 2)).ms).aemeasurable).trans ?_;refine liminf_le_of_frequently_le' (oF λ n=>?_).frequently;have a:(0:RR)<((n:RR)+1)⁻¹:=by positivity
 have b:I0 (λ z:R3=>(1/q7 ((n:RR)+1)⁻¹ z)^2) (cB (0:R3) m) vl:=((cC.div (qL a).cn λ z=>(qo a z).ne').pow 2).cO.integrableOn_compact (iB 0 m);have c:∫⁻ z in cB (0:R3) m,(ENNReal.ofReal ∘ (((λ _:R3=>(1:RR))/q7 ((n:RR)+1)⁻¹)^2)) z = ∫⁻ z in cB (0:R3) m,ENNReal.ofReal ((1/q7 ((n:RR)+1)⁻¹ z)^2):=lintegral_congr λ _=>rfl;rw[c,<- ofReal_integral_eq_lintegral_ofReal b (oF λ _=>sN _)];exact eRl (zj p a)
end
end OMA.FLIMH1
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
lemma w9 {c:RR} (h:c<0):deriv Real.smoothTransition c=0:=by
 have a:Real.smoothTransition =ᶠ[𝓝 c] λ _=>(0:RR):=by filter_upwards [isOpen_Iio.mem_nhds h] with s b;exact Real.smoothTransition.zero_of_nonpos b.le
 rw[a.deriv_eq,deriv_const]
lemma wa {c:RR} (h:1 < c):deriv Real.smoothTransition c=0:=by
 have a:Real.smoothTransition =ᶠ[𝓝 c] λ _=>(1:RR):=by filter_upwards [isOpen_Ioi.mem_nhds h] with s b;exact Real.smoothTransition.one_of_one_le b.le
 rw[a.deriv_eq,deriv_const]
lemma ww {c:RR} (h:c<0):deriv (deriv Real.smoothTransition) c=0:=by
 have a:deriv Real.smoothTransition =ᶠ[𝓝 c] λ _=>(0:RR):=by filter_upwards [isOpen_Iio.mem_nhds h] with s b;exact w9 b
 rw[a.deriv_eq,deriv_const]
lemma wx {c:RR} (h:1 < c):deriv (deriv Real.smoothTransition) c=0:=by
 have a:deriv Real.smoothTransition =ᶠ[𝓝 c] λ _=>(0:RR):=by filter_upwards [isOpen_Ioi.mem_nhds h] with s b;exact wa b
 rw[a.deriv_eq,deriv_const]
lemma qG {f:RR->RR} (c:CD RR ∞ f):CD RR ∞ (deriv f):=by
 have b:CD RR ∞ (λ x=>fderiv RR f x 1):=(c.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC;have a:deriv f=λ x=>fderiv RR f x 1:=funext λ x=>((c.df (by simp) x).hasFDerivAt.hasDerivAt).deriv;rw[a];exact b
lemma qH:CD RR ∞ (deriv Real.smoothTransition):=
 qG Real.smoothTransition.contDiff
lemma wk:CD RR ∞ (deriv (deriv Real.smoothTransition)):=
 qG qH
lemma qC {g:RR} (h:g<=0):deriv Real.smoothTransition g=0:=by
 rcases h.lt_or_eq with b | rfl
 ·exact w9 b
 ·have a:Tendsto (λ n:ℕ=>deriv Real.smoothTransition (-((n:RR)+1)⁻¹)) atTop (𝓝 (deriv Real.smoothTransition 0)):=by
   have e:Tendsto (λ n:ℕ=>-((n:RR)+1)⁻¹) atTop (𝓝 (0:RR)):=by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
   exact qH.cn.continuousAt.tendsto.comp e
  have d:(λ n:ℕ=>deriv Real.smoothTransition (-((n:RR)+1)⁻¹))=λ _=>(0:RR):=by
   ext n;have c:(0:RR)<((n:RR)+1)⁻¹:=(by positivity);exact w9 (by linarith)
  rw[d] at a;exact tendsto_nhds_unique a tendsto_const_nhds
lemma qY {g:RR} (h:g<=0):deriv (deriv Real.smoothTransition) g=0:=by
 rcases h.lt_or_eq with b | rfl
 ·exact ww b
 ·have a:Tendsto (λ n:ℕ=>deriv (deriv Real.smoothTransition) (-((n:RR)+1)⁻¹)) atTop (𝓝 (deriv (deriv Real.smoothTransition) 0)):=by
   have e:Tendsto (λ n:ℕ=>-((n:RR)+1)⁻¹) atTop (𝓝 (0:RR)):=by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
   exact wk.cn.continuousAt.tendsto.comp e
  have d:(λ n:ℕ=>deriv (deriv Real.smoothTransition) (-((n:RR)+1)⁻¹))=λ _=>(0:RR):=by
   ext n;have c:(0:RR)<((n:RR)+1)⁻¹:=(by positivity);exact ww (by linarith)
  rw[d] at a;exact tendsto_nhds_unique a tendsto_const_nhds
lemma z0 {e:RR} (h:1<=e):deriv Real.smoothTransition e=0:=by
 rcases h.lt_or_eq with b | rfl
 ·exact wa b
 ·have a:Tendsto (λ n:ℕ=>deriv Real.smoothTransition (1+((n:RR)+1)⁻¹)) atTop (𝓝 (deriv Real.smoothTransition 1)):=by
   have d:Tendsto (λ n:ℕ=>(1:RR)+((n:RR)+1)⁻¹) atTop (𝓝 (1:RR)):=by simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
   exact qH.cn.continuousAt.tendsto.comp d
  have c:(λ n:ℕ=>deriv Real.smoothTransition (1+((n:RR)+1)⁻¹))=λ _=>(0:RR):=by ext n;exact wa (by linarith [show (0:RR)<((n:RR)+1)⁻¹ by positivity])
  rw[c] at a;exact tendsto_nhds_unique a tendsto_const_nhds
lemma wY {e:RR} (h:1<=e):deriv (deriv Real.smoothTransition) e=0:=by
 rcases h.lt_or_eq with b | rfl
 ·exact wx b
 ·have a:Tendsto (λ n:ℕ=>deriv (deriv Real.smoothTransition) (1+((n:RR)+1)⁻¹)) atTop (𝓝 (deriv (deriv Real.smoothTransition) 1)):=by
   have d:Tendsto (λ n:ℕ=>(1:RR)+((n:RR)+1)⁻¹) atTop (𝓝 (1:RR)):=by simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
   exact wk.cn.continuousAt.tendsto.comp d
  have c:(λ n:ℕ=>deriv (deriv Real.smoothTransition) (1+((n:RR)+1)⁻¹))=λ _=>(0:RR):=by ext n;exact wx (by linarith [show (0:RR)<((n:RR)+1)⁻¹ by positivity])
  rw[c] at a;exact tendsto_nhds_unique a tendsto_const_nhds
lemma zg:∃ C_st:RR,1<=C_st /\ (∀ τ:RR,|deriv Real.smoothTransition τ|<=C_st) /\ (∀ τ:RR,|deriv (deriv Real.smoothTransition) τ|<=C_st):=by
 obtain ⟨d,b⟩:=isCompact_Icc.exists_bound_of_continuousOn (qH.cn.cO (s:=Icc (0:RR) 1));obtain ⟨c,a⟩:=isCompact_Icc.exists_bound_of_continuousOn (wk.cn.cO (s:=Icc (0:RR) 1));refine ⟨max 1 (max d c),l1 _ _,?_,?_⟩
 ·intro τ
  by_cases h0:τ<=0
  ·rw[qC h0,abs_zero];exact le_trans zero_le_one (l1 _ _)
  ·by_cases h1:1<=τ
   ·rw[z0 h1,abs_zero];exact le_trans zero_le_one (l1 _ _)
   ·push Not at h0 h1
    have h:=b τ ⟨h0.le,h1.le⟩;rw[rA] at h;exact h.trans ((l1 d c).trans (lMR 1 _))
 ·intro τ
  by_cases h0:τ<=0
  ·rw[qY h0,abs_zero];exact le_trans zero_le_one (l1 _ _)
  ·by_cases h1:1<=τ
   ·rw[wY h1,abs_zero];exact le_trans zero_le_one (l1 _ _)
   ·push Not at h0 h1
    have h:=a τ ⟨h0.le,h1.le⟩;rw[rA] at h;exact h.trans ((lMR d c).trans (lMR 1 _))
lemma z3 (J g:RR):deriv (qe J) g = deriv Real.smoothTransition g*Real.smoothTransition (J-g) - Real.smoothTransition g*deriv Real.smoothTransition (J-g):=by
 have a:CD RR ∞ Real.smoothTransition:=Real.smoothTransition.contDiff;have d:HD Real.smoothTransition (deriv Real.smoothTransition g) g:=(a.df (by simp) g).hasDerivAt;have c:HD (λ s=>Real.smoothTransition (J-s)) (deriv Real.smoothTransition (J-g)*(-1)) g:=by
  have b:HD (λ s:RR=>J-s) (-1) g:=((hasDerivAt_const g J).sub (hDI g)).congr_deriv (by ring);exact ((a.df (by simp) (J-g)).hasDerivAt).comp g b
 have e:=d.mul c;change deriv (Real.smoothTransition*λ s=>Real.smoothTransition (J-s)) g=_;rw[e.deriv];ring
lemma zi (J k:RR):deriv (deriv (qe J)) k = deriv (deriv Real.smoothTransition) k*Real.smoothTransition (J-k) - 2*deriv Real.smoothTransition k*deriv Real.smoothTransition (J-k) +Real.smoothTransition k*deriv (deriv Real.smoothTransition) (J-k):=by
 have a:CD RR ∞ Real.smoothTransition:=Real.smoothTransition.contDiff;have d:deriv (qe J) = (deriv Real.smoothTransition*λ s=>Real.smoothTransition (J-s)) - (Real.smoothTransition*λ s=>deriv Real.smoothTransition (J-s)):=funext (z3 J);rw[d];have j:HD Real.smoothTransition (deriv Real.smoothTransition k) k:=(a.df (by simp) k).hasDerivAt;have h:HD (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) k) k:=(qH.df (by simp) k).hasDerivAt;have b:HD (λ s:RR=>J-s) (-1) k:=((hasDerivAt_const k J).sub (hDI k)).congr_deriv (by ring);have g:HD (λ s=>Real.smoothTransition (J-s)) (deriv Real.smoothTransition (J-k)*(-1)) k:=((a.df (by simp) (J-k)).hasDerivAt).comp k b;have e:HD (λ s=>deriv Real.smoothTransition (J-s)) (deriv (deriv Real.smoothTransition) (J-k)*(-1)) k:=((qH.df (by simp) (J-k)).hasDerivAt).comp k b;have c:=(h.mul g).sub (j.mul e);rw[c.deriv];ring
lemma wM {J a:RR} (h:a<=0):deriv (qe J) a=0:=by rw[z3,qC h,Real.smoothTransition.zero_of_nonpos h];ring
lemma wW {J a:RR} (h:J<=a):deriv (qe J) a=0:=by rw[z3,Real.smoothTransition.zero_of_nonpos (show J-a<=0 by linarith),qC (show J-a<=0 by linarith)];ring
lemma zn {J a:RR} (h:a<=0):deriv (deriv (qe J)) a=0:=by rw[zi,qY h,qC h,Real.smoothTransition.zero_of_nonpos h];ring
lemma zH {J b:RR} (h:J<=b):deriv (deriv (qe J)) b=0:=by
 have a:J-b<=0:=by linarith
 rw[zi,Real.smoothTransition.zero_of_nonpos a,qC a,qY a];ring
lemma k4 (J e:RR) {d:RR} (g:∀ s,|deriv Real.smoothTransition s|<=d):|deriv (qe J) e|<=2*d:=by
 rw[z3];have b:|Real.smoothTransition e|<=1:=by rw[aO (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
 have a:|Real.smoothTransition (J-e)|<=1:=by rw[aO (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
 have c:0<=d:=(aN _).trans (g 0)
 calc
  |deriv Real.smoothTransition e*Real.smoothTransition (J-e) -
     Real.smoothTransition e*deriv Real.smoothTransition (J-e)|
   <= |deriv Real.smoothTransition e*Real.smoothTransition (J-e)| +
    |Real.smoothTransition e*deriv Real.smoothTransition (J-e)|:=abs_sub _ _
  _=|deriv Real.smoothTransition e| * |Real.smoothTransition (J-e)| +
    |Real.smoothTransition e| * |deriv Real.smoothTransition (J-e)|:=by rw[aM,aM]
  _<=d*1+1*d:=add_le_add
    (mul_le_mul (g e) a (aN _) c)
    (mul_le_mul b (g (J-e)) (aN _) zero_le_one)
  _=2*d:=by ring
lemma vS (J j:RR) {k:RR} (m:∀ s,|deriv Real.smoothTransition s|<=k) (n:∀ s,|deriv (deriv Real.smoothTransition) s|<=k):|deriv (deriv (qe J)) j|<=2*k+2*k^2:=by
 rw[zi];have b:|Real.smoothTransition j|<=1:=by rw[aO (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
 have a:|Real.smoothTransition (J-j)|<=1:=by rw[aO (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
 have d:0<=k:=(aN _).trans (m 0);have h:|deriv (deriv Real.smoothTransition) j*Real.smoothTransition (J-j)|<=k:=by rw[aM];exact (mul_le_mul (n j) a (aN _) d).trans_eq (mul_one _)
 have g:|2*deriv Real.smoothTransition j*deriv Real.smoothTransition (J-j)|<=2*k^2:=by rw[aM,aM,aOP two_pos,sq];nlinarith [mul_le_mul (m j) (m (J-j)) (aN _) d]
 have e:|Real.smoothTransition j*deriv (deriv Real.smoothTransition) (J-j)|<=k:=by rw[aM];exact (mul_le_mul b (n (J-j)) (aN _) zero_le_one).trans_eq (one_mul _)
 have c:|deriv (deriv Real.smoothTransition) j*Real.smoothTransition (J-j) - 2*deriv Real.smoothTransition j*deriv Real.smoothTransition (J-j) +Real.smoothTransition j*deriv (deriv Real.smoothTransition) (J-j)| <=
   |deriv (deriv Real.smoothTransition) j*Real.smoothTransition (J-j)| +
   |2*deriv Real.smoothTransition j*deriv Real.smoothTransition (J-j)| +
   |Real.smoothTransition j*deriv (deriv Real.smoothTransition) (J-j)|:=by
  calc
   _<=|deriv (deriv Real.smoothTransition) j*Real.smoothTransition (J-j) -
       2*deriv Real.smoothTransition j*deriv Real.smoothTransition (J-j)| +
      |Real.smoothTransition j*deriv (deriv Real.smoothTransition) (J-j)|:=abs_add_le _ _
   _<=_:=add_le_add (abs_sub _ _) le_rfl
 linarith
def wo (J a r:RR):RR:=
 (J-1)⁻¹*(qe J (Real.log (r/a))-deriv (qe J) (Real.log (r/a)))/r^2
def ws (J a r:RR):RR:=
 -(J-1)⁻¹*(2*qe J (Real.log (r/a))-3*deriv (qe J) (Real.log (r/a)) +deriv (deriv (qe J)) (Real.log (r/a)))/r^3
lemma v5 {d r:RR} (c:0 < d) (e:0<r):HD (λ s:RR=>Real.log (s/d)) r⁻¹ r:=by
 have b:HD (λ s:RR=>s/d) (1/d) r:=(hDI r).div_const d;have a:=b.log (div_pos e c).ne';refine a.congr_deriv ?_;field_simp [c.ne',e.ne']
lemma w3 (J:RR) {e r:RR} (h:0 < e) (g:0<r):HD (qd J e) (wo J e r) r:=by
 have b:=v5 h g;have d:HD (λ s:RR=>qe J (Real.log (s/e))) (deriv (qe J) (Real.log (r/e))*r⁻¹) r:=((qy J).df (by simp) _).hasDerivAt.comp r b;have a:HD (λ s:RR=>-(J-1)⁻¹*qe J (Real.log (s/e))) (-(J-1)⁻¹*(deriv (qe J) (Real.log (r/e))*r⁻¹)) r:=d.const_mul _;have c:=a.div (hDI r) g.ne';refine c.congr_deriv ?_;unfold wo;simp only[id_eq];field_simp [g.ne'];ring
lemma z9 (J:RR) {j r:RR} (m:0 < j) (k:0<r):HD (wo J j) (ws J j r) r:=by
 have a:=v5 m k;have h:HD (λ s:RR=>qe J (Real.log (s/j))) (deriv (qe J) (Real.log (r/j))*r⁻¹) r:=((qy J).df (by simp) _).hasDerivAt.comp r a;have e:CD RR ∞ (deriv (qe J)):=qG (qy J);have g:HD (λ s:RR=>deriv (qe J) (Real.log (s/j))) (deriv (deriv (qe J)) (Real.log (r/j))*r⁻¹) r:=(e.df (by simp) _).hasDerivAt.comp r a;have b:HD (λ s:RR=>(J-1)⁻¹*(qe J (Real.log (s/j)) - deriv (qe J) (Real.log (s/j)))) ((J-1)⁻¹*(deriv (qe J) (Real.log (r/j))*r⁻¹ - deriv (deriv (qe J)) (Real.log (r/j))*r⁻¹)) r:=(h.sub g).const_mul _;have d:HD (λ s:RR=>s^2) (2*r) r:=((hDI r).pow 2).congr_deriv (by simp only[id_eq];ring);have c:=b.div d (pP k 2).ne';refine c.congr_deriv ?_;unfold ws;field_simp [k.ne'];ring
lemma k2 {J c r:RR} (b:0 < c) (e:0<r) (d:r<=c):qd J c r=0:=by unfold qd;have a:Real.log (r/c)<=0:=Real.log_nonpos (dN e.le b.le) ((div_le_one b).mpr d);rw[w4 a];ring
lemma k3 {J d r:RR} (c:0 < d) (e:Real.exp J*d<=r):qd J d r=0:=by
 unfold qd;have b:0<r:=lT (mul_pos (rE J) c) e;have a:J<=Real.log (r/d):=by rw[Real.le_log_iff_exp_le (div_pos b c),le_div_iff₀ c];exact e
 rw[w6 a];ring
lemma vQ {J c r:RR} (b:0 < c) (e:0<r) (d:r<=c):wo J c r=0:=by unfold wo;have a:Real.log (r/c)<=0:=Real.log_nonpos (dN e.le b.le) ((div_le_one b).mpr d);rw[w4 a,wM a];ring
lemma vR {J d r:RR} (c:0 < d) (e:Real.exp J*d<=r):wo J d r=0:=by
 unfold wo;have b:0<r:=lT (mul_pos (rE J) c) e;have a:J<=Real.log (r/d):=by rw[Real.le_log_iff_exp_le (div_pos b c),le_div_iff₀ c];exact e
 rw[w6 a,wW a];ring
lemma vO {J c r:RR} (b:0 < c) (e:0<r) (d:r<=c):ws J c r=0:=by unfold ws;have a:Real.log (r/c)<=0:=Real.log_nonpos (dN e.le b.le) ((div_le_one b).mpr d);rw[w4 a,wM a,zn a];ring
lemma vP {J d r:RR} (c:0 < d) (e:Real.exp J*d<=r):ws J d r=0:=by
 unfold ws;have b:0<r:=lT (mul_pos (rE J) c) e;have a:J<=Real.log (r/d):=by rw[Real.le_log_iff_exp_le (div_pos b c),le_div_iff₀ c];exact e
 rw[w6 a,wW a,zH a];ring
lemma v3 {J b r:RR} (hJ:2<=J) (c:0<r):qd J b r<=0:=by
 unfold qd;have a:0<=(J-1)⁻¹*qe J (Real.log (r/b)):=mN (iV (by linarith)) (w5 J _);rw[show -(J-1)⁻¹*qe J (Real.log (r/b))/r = -(((J-1)⁻¹*qe J (Real.log (r/b)))/r) by ring]
 exact neg_nonpos.mpr (dN a c.le)
lemma k1:∃ C_ar:RR,1<=C_ar/\∀ J Rm r:RR,2<=J->0 < Rm->0<r -> |qd J Rm r|<=(J-1)⁻¹/r /\ |wo J Rm r|<=C_ar*(J-1)⁻¹/r^2 /\ |ws J Rm r|<=C_ar*(J-1)⁻¹/r^3:=by
 obtain ⟨a,m,g,n⟩:=zg;refine ⟨2+8*a+2*a^2,by nlinarith,λ J Rm r hJ hRm hr=>?_⟩;have c:0<(J-1)⁻¹:=inv_pos.mpr (by linarith);have k:|qe J (Real.log (r/Rm))|<=1:=by rw[aO (w5 _ _)];exact zh _ _
 have j:|deriv (qe J) (Real.log (r/Rm))|<=2*a:=k4 J _ g;have h:|deriv (deriv (qe J)) (Real.log (r/Rm))|<=2*a+2*a^2:=vS J _ g n;refine ⟨wP hJ hr,?_,?_⟩
 ·unfold wo
  rw[abs_div,aM,aOP c,aOP (pP hr 2)];have b:|qe J (Real.log (r/Rm))-deriv (qe J) (Real.log (r/Rm))| <= 2+8*a+2*a^2:=by
   have:=abs_sub (qe J (Real.log (r/Rm))) (deriv (qe J) (Real.log (r/Rm)))
   nlinarith [sN a]
  exact dLD (by nlinarith) (pN hr.le 2)
 ·unfold ws
  rw[abs_div,aM,abs_neg,aOP c,aOP (pP hr 3)];have b:|2*qe J (Real.log (r/Rm))-3*deriv (qe J) (Real.log (r/Rm)) +deriv (deriv (qe J)) (Real.log (r/Rm))|<=2+8*a+2*a^2:=by
   have e:=abs_add_le (2*qe J (Real.log (r/Rm)) - 3*deriv (qe J) (Real.log (r/Rm))) (deriv (deriv (qe J)) (Real.log (r/Rm)));have d:=abs_sub (2*qe J (Real.log (r/Rm))) (3*deriv (qe J) (Real.log (r/Rm)));have ha:|2*qe J (Real.log (r/Rm))|<=2:=by rw[aM,aOP two_pos];linarith
   have hb:|3*deriv (qe J) (Real.log (r/Rm))|<=6*a:=by rw[aM,aOP (by norm_num:(0:ℝ)<3)];linarith
   linarith
  exact dLD (by nlinarith) (pN hr.le 3)
def qk (J b a:RR) (j k:F3) (z:R3):RR:=
 ar J b (q7 a z)*((if k=j then (1:RR) else 0)/q7 a z - z.ofLp k*z.ofLp j/q7 a z^3) +
 qd J b (q7 a z)*(z.ofLp k*z.ofLp j/q7 a z^2)
def kY (a:RR) (z:R3):RR:=
 (2*‖z‖^2+3*a^2)/q7 a z^3
def qa (a:RR) (z:R3):RR:=
 15*a^4/q7 a z^7
def zo (J b a:RR) (z:R3):RR:=
 ar J b (q7 a z)*kY a z+(‖z‖^2/q7 a z^2)*qd J b (q7 a z)
lemma qO (z:R3):‖z‖^2=∑ j,z.ofLp j^2:=by rw[EuclideanSpace.norm_eq,rS (fN λ j _=>sN _)];exact fSC rfl λ j _=>by simp[rA,sq_abs]
lemma qZ {J m h:RR} (j:0 < h) (z:R3):∑ k,qk J m h k k z=zo J m h z:=by
 have g:0<q7 h z:=qo j z;have d:q7 h z^2=‖z‖^2+h^2:=zx h z;unfold qk zo kY;simp only[↓reduceIte,fA,<- fM];have b:∑ k,(1/q7 h z-z.ofLp k*z.ofLp k/q7 h z^3) = (2*‖z‖^2+3*h^2)/q7 h z^3:=by
  rw[Finset.sum_sub_distrib,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul];have c:∑ k,z.ofLp k*z.ofLp k/q7 h z^3=‖z‖^2/q7 h z^3:=by rw[<- Finset.sum_div,qO];congr 1;exact fSC rfl λ k _=>(sq _).symm
  rw[c];have e:q7 h z≠0:=g.ne';field_simp [e];norm_num;linarith [d]
 have a:∑ k,z.ofLp k*z.ofLp k/q7 h z^2=‖z‖^2/q7 h z^2:=by rw[<- Finset.sum_div,qO];congr 1;exact fSC rfl λ k _=>(sq _).symm
 rw[b,a];ring
lemma wf {J j e:RR} (k:2<=J) (h:0 < j) (g:0 < e) (z:R3):zo J j e z=qs J j e z:=by
 rw[kD k h g z];unfold zo kY;have c:0<q7 e z:=qo g z;have a:q7 e z^2=‖z‖^2+e^2:=zx e z;have b:q7 e z≠0:=c.ne';have d:(2*‖z‖^2+3*e^2)/q7 e z^3=3/q7 e z-‖z‖^2/q7 e z^3:=by field_simp [b];linarith [a]
 rw[d];ring
lemma kG {F:RR->RR} {e:RR} {c:RR} (d:0 < c) {z:R3} (g:HD F e (q7 c z)) (k:F3):pd k (λ y=>F (q7 c y)) z=e*(z.ofLp k/q7 c z):=by
 have b:HasFDerivAt (q7 c) (fderiv RR (q7 c) z) z:=((qL d).df (by simp) z).hasFDerivAt;have a:=g.comp_hasFDerivAt z b;change fderiv ℝ (F ∘ q7 c) z (e3 k)=_;rw[a.fderiv,smul_apply,sE];change e*pd k (q7 c) z=_;rw[kC d k z]
lemma kz {F t:RR->RR} {s:RR} {q:RR} (r:0<q) {z:R3} (v:∀ y:R3,HD F (t (q7 q y)) (q7 q y)) (u:HD t s (q7 q z)) (k:F3):pd k (pd k (λ y=>F (q7 q y))) z = s*(z.ofLp k^2/q7 q z^2) +t (q7 q z)*(1/q7 q z-z.ofLp k^2/q7 q z^3):=by
 have j:0<q7 q z:=qo r z;have c:pd k (λ y=>F (q7 q y))=λ y=>t (q7 q y)*(y.ofLp k*(q7 q y)⁻¹):=by ext y;rw[kG r (v y) k,div_eq_mul_inv]
 rw[c];have a:HasFDerivAt (q7 q) (fderiv RR (q7 q) z) z:=((qL r).df (by simp) z).hasFDerivAt;have p:HasFDerivAt (λ y=>t (q7 q y)) (s • fderiv RR (q7 q) z) z:=u.comp_hasFDerivAt z a;have n:HasFDerivAt (λ y:R3=>y.ofLp k) (EuclideanSpace.proj k:R3 →L[RR] RR) z:=(EuclideanSpace.proj k:R3 →L[RR] RR).hasFDerivAt;have m:HasFDerivAt (λ y=>(q7 q y)⁻¹) ((-(q7 q z^2)⁻¹) • fderiv RR (q7 q) z) z:=(hasDerivAt_inv j.ne').comp_hasFDerivAt z a;have h:=n.mul m;have b:=p.mul h;change fderiv ℝ ((λ y=>t (q7 q y))*((λ y:R3=>y.ofLp k)*λ y=>(q7 q y)⁻¹)) z (e3 k)=_;rw[b.fderiv];simp only[add_apply,smul_apply,sE,Pi.mul_apply];have g:(EuclideanSpace.proj k:R3 →L[ℝ] ℝ) (e3 k)=1:=by simp[e3]
 have d:fderiv RR (q7 q) z (e3 k)=z.ofLp k/q7 q z:=kC r k z;rw[g,d];have e:q7 q z≠0:=j.ne';field_simp [e];ring
lemma vX {F n:RR->RR} {j:RR} {g:RR} (h:0 < g) {z:R3} (p:∀ y:R3,HD F (n (q7 g y)) (q7 g y)) (m:HD n j (q7 g z)):∑ k,pd k (pd k (λ y=>F (q7 g y))) z = (‖z‖^2/q7 g z^2)*j+((2*‖z‖^2+3*g^2)/q7 g z^3)*n (q7 g z):=by
 have c:0<q7 g z:=qo h z;have a:q7 g z^2=‖z‖^2+g^2:=zx g z;simp_rw [kz h p m];rw[fA,<- fM,<- fM];have e:∑ k,z.ofLp k^2/q7 g z^2=‖z‖^2/q7 g z^2:=by rw[<- Finset.sum_div,qO]
 have d:∑ k,(1/q7 g z-z.ofLp k^2/q7 g z^3) = (2*‖z‖^2+3*g^2)/q7 g z^3:=by rw[Finset.sum_sub_distrib,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul,<- Finset.sum_div,<- qO];have b:q7 g z≠0:=c.ne';field_simp [b];norm_num;linarith [a]
 rw[e,d];ring
def kP (a r:RR):RR:=2/r+a^2/r^3
lemma kU {d:RR} (e:0 < d) (z:R3):kY d z=kP d (q7 d z):=by unfold kY kP;have c:0<q7 d z:=qo e z;have a:q7 d z^2=‖z‖^2+d^2:=zx d z;have b:q7 d z≠0:=c.ne';field_simp [b];linarith [a]
def vH (J b a r:RR):RR:=
 ar J b r*(2/r+a^2/r^3)+(1-a^2/r^2)*qd J b r
def vf (J b a r:RR):RR:=
 ar J b r*(-2/r^2-3*a^2/r^4) +
 qd J b r*(2/r+3*a^2/r^3) +
 wo J b r*(1-a^2/r^2)
def k6 (J b a r:RR):RR:=
 ar J b r*(4/r^3+12*a^2/r^5) +
 qd J b r*(-4/r^2-12*a^2/r^4) +
 wo J b r*(2/r+5*a^2/r^3) +
 ws J b r*(1-a^2/r^2)
lemma kI {J h e:RR} (g:0 < e) (z:R3):zo J h e z=vH J h e (q7 e z):=by
 rw[zo,kU g z];unfold vH kP;have c:0<q7 e z:=qo g z;have a:q7 e z^2=‖z‖^2+e^2:=zx e z;have b:q7 e z≠0:=c.ne';have d:‖z‖^2/q7 e z^2=1-e^2/q7 e z^2:=by field_simp [b];linarith [a]
 rw[d]
lemma k0 (p:RR) {J u r:RR} (v:2<=J) (t:0<u) (q:0<r):HD (vH J u p) (vf J u p r) r:=by
 have k:=wr v t q;have j:=w3 J t q;have c:HD (λ s:RR=>2/s+p^2/s^3) (-2/r^2-3*p^2/r^4) r:=by
  have n:HD (λ s:RR=>2*s⁻¹) (2*-(r^2)⁻¹) r:=(hasDerivAt_inv q.ne').const_mul 2;have g:HD (λ s:RR=>s^3) (3*r^2) r:=((hDI r).pow 3).congr_deriv (by simp only[id_eq];ring);have m:HD (λ s:RR=>p^2*(s^3)⁻¹) (p^2*(-(3*r^2)/(r^3)^2)) r:=(g.inv (pP q 3).ne').const_mul (p^2);have e:=n.add m;have a:(λ s:RR=>2/s+p^2/s^3)=λ s=>2*s⁻¹+p^2*(s^3)⁻¹:=by ext s;simp[div_eq_mul_inv]
  rw[a];exact e.congr_deriv (by field_simp [q.ne'];ring)
 have b:HD (λ s:RR=>1-p^2/s^2) (2*p^2/r^3) r:=by
  have h:HD (λ s:RR=>s^2) (2*r) r:=((hDI r).pow 2).congr_deriv (by simp only[id_eq];ring);have m:=((h.inv (pP q 2).ne').const_mul (p^2)).const_sub 1;have a:(λ s:RR=>1-p^2/s^2)=λ s=>1-p^2*(s^2)⁻¹:=by ext s;simp[div_eq_mul_inv]
  rw[a];exact m.congr_deriv (by field_simp [q.ne'])
 have d:=(k.mul c).add (b.mul j);exact d.congr_deriv (by unfold vf;field_simp [q.ne'];ring)
lemma vL (t:RR) {J w r:RR} (x:2<=J) (v:0<w) (u:0<r):HD (vf J w t) (k6 J w t r) r:=by
 have k:=wr x v u;have j:=w3 J v u;have h:=z9 J v u;have q:HD (λ s:RR=>-2/s^2-3*t^2/s^4) (4/r^3+12*t^2/r^5) r:=by
  have b:HD (λ s:RR=>s^2) (2*r) r:=((hDI r).pow 2).congr_deriv (by simp only[id_eq];ring);have e:HD (λ s:RR=>s^4) (4*r^3) r:=((hDI r).pow 4).congr_deriv (by simp only[id_eq];ring);have m:=(b.inv (pP u 2).ne').const_mul (-2:RR);have d:=(e.inv (pP u 4).ne').const_mul (3*t^2);have a:(λ s:RR=>-2/s^2-3*t^2/s^4) = λ s=>(-2:ℝ)*(s^2)⁻¹ - (3*t^2)*(s^4)⁻¹:=by ext s;simp[div_eq_mul_inv]
  rw[a];exact (m.sub d).congr_deriv (by field_simp [u.ne'];ring)
 have p:HD (λ s:RR=>2/s+3*t^2/s^3) (-2/r^2-9*t^2/r^4) r:=by
  have g:HD (λ s:RR=>s^3) (3*r^2) r:=((hDI r).pow 3).congr_deriv (by simp only[id_eq];ring);have m:=(hasDerivAt_inv u.ne').const_mul (2:RR);have d:=(g.inv (pP u 3).ne').const_mul (3*t^2);have a:(λ s:RR=>2/s+3*t^2/s^3) = λ s=>(2:ℝ)*s⁻¹+(3*t^2)*(s^3)⁻¹:=by ext s;simp[div_eq_mul_inv]
  rw[a];exact (m.add d).congr_deriv (by field_simp [u.ne'];ring)
 have n:HD (λ s:RR=>1-t^2/s^2) (2*t^2/r^3) r:=by
  have b:HD (λ s:RR=>s^2) (2*r) r:=((hDI r).pow 2).congr_deriv (by simp only[id_eq];ring);have d:=((b.inv (pP u 2).ne').const_mul (t^2)).const_sub 1;have a:(λ s:RR=>1-t^2/s^2)=λ s=>1-t^2*(s^2)⁻¹:=by ext s;simp[div_eq_mul_inv]
  rw[a];exact d.congr_deriv (by field_simp [u.ne'])
 have c:=((k.mul q).add (j.mul p)).add (h.mul n);exact c.congr_deriv (by unfold k6;field_simp [u.ne'];ring)
def qh (J b a:RR) (z:R3):RR:=
 - ∑ k,pd k (pd k (zo J b a)) z
lemma kA {J k h:RR} (n:2<=J) (m:0 < k) (j:0 < h) (z:R3):qh J k h z = ar J k (q7 h z)*qa h z - (qd J k (q7 h z)*(15*h^4/q7 h z^6) +wo J k (q7 h z)*(4/q7 h z+2*h^2/q7 h z^3-6*h^4/q7 h z^5) +ws J k (q7 h z)*(1-h^2/q7 h z^2)^2):=by
 unfold qh;have b:zo J k h=λ y=>vH J k h (q7 h y):=funext (kI j);rw[b];have a:=vX j (λ y=>k0 h n m (qo j y)) (vL h n m (qo j z));rw[a];have g:0<q7 h z:=qo j z;have d:q7 h z^2=‖z‖^2+h^2:=zx h z;have e:q7 h z≠0:=g.ne';unfold vf k6 qa;field_simp [e];have c:‖z‖^2=q7 h z^2-h^2:=by linarith [d]
 rw[c];ring
lemma vo:∃ C_bi:RR,0 < C_bi/\∀ J Rm δ:RR,2<=J->0 < Rm->0<δ->∀ z:R3,ar J Rm (q7 δ z)*qa δ z-qh J Rm δ z <= if Rm<q7 δ z/\q7 δ z < Real.exp J*Rm then C_bi*(J-1)⁻¹/q7 δ z^3 else 0:=by
 obtain ⟨a,t,h⟩:=k1;refine ⟨28*a,by positivity,λ J Rm δ hJ hRm hδ z=>?_⟩;rw[kA hJ hRm hδ z];set r:=q7 δ z;have c:0<r:=qo hδ z;have d:δ<=r:=vg hδ.le z;have A:0<(J-1)⁻¹:=inv_pos.mpr (by linarith);have e:ar J Rm r*qa δ z - (ar J Rm r*qa δ z - (qd J Rm r*(15*δ^4/r^6) +wo J Rm r*(4/r+2*δ^2/r^3-6*δ^4/r^5) +ws J Rm r*(1 - δ^2/r^2)^2)) = qd J Rm r*(15*δ^4/r^6) +wo J Rm r*(4/r+2*δ^2/r^3-6*δ^4/r^5) +ws J Rm r*(1 - δ^2/r^2)^2:=by ring
 rw[e];split_ifs with hmid
 ·obtain ⟨s,q,p⟩:=h J Rm r hJ hRm c
  have u:δ/r<=1:=(div_le_one c).mpr d;have m:δ^2/r^2<=1:=by rw[<- div_pow];exact pow_le_one₀ (by positivity) u
  have g:δ^4/r^4<=1:=by rw[<- div_pow];exact pow_le_one₀ (by positivity) u
  have y:|qd J Rm r*(15*δ^4/r^6)|<=15*(J-1)⁻¹/r^3:=by
   rw[aM];have v:|15*δ^4/r^6|<=15/r^2:=by
    rw[aO (by positivity),show 15*δ^4/r^6=(15/r^2)*(δ^4/r^4) by ring]
    exact mL1 (by positivity) g
   calc
    |qd J Rm r| * |15*δ^4/r^6|
     <= ((J-1)⁻¹/r)*(15/r^2):=mul_le_mul s v (aN _) (by positivity)
    _=15*(J-1)⁻¹/r^3:=by ring
  have x:|wo J Rm r*(4/r+2*δ^2/r^3-6*δ^4/r^5)| <= 12*a*(J-1)⁻¹/r^3:=by
   rw[aM];have n:|4/r+2*δ^2/r^3-6*δ^4/r^5|<=12/r:=by
    have k:=abs_sub (4/r+2*δ^2/r^3) (6*δ^4/r^5);have j:=abs_add_le (4/r) (2*δ^2/r^3);have v:|4/r|=4/r:=aO (by positivity);have hb:|2*δ^2/r^3|<=2/r:=by
     rw[aO (by positivity),show 2*δ^2/r^3=(2/r)*(δ^2/r^2) by ring]
     exact mL1 (by positivity) m
    have hd:|6*δ^4/r^5|<=6/r:=by
     rw[aO (by positivity),show 6*δ^4/r^5=(6/r)*(δ^4/r^4) by ring]
     exact mL1 (by positivity) g
    have C:4/r+2/r+6/r=12/r:=(by ring);linarith
   calc
    |wo J Rm r| * |4/r+2*δ^2/r^3-6*δ^4/r^5|
     <= (a*(J-1)⁻¹/r^2)*(12/r):=mul_le_mul q n (aN _) (by positivity)
    _=12*a*(J-1)⁻¹/r^3:=by ring
  have w:|ws J Rm r*(1 - δ^2/r^2)^2|<=a*(J-1)⁻¹/r^3:=by
   rw[aM];have n:|(1 - δ^2/r^2)^2|<=1:=by rw[aO (sN _)];nlinarith [show (0:RR)<=δ^2/r^2 by positivity]
   calc
    |ws J Rm r| * |(1 - δ^2/r^2)^2|
     <= (a*(J-1)⁻¹/r^3)*1:=mul_le_mul p n (aN _) (by positivity)
    _=a*(J-1)⁻¹/r^3:=mul_one _
  have h1:15*(J-1)⁻¹/r^3<=15*a*(J-1)⁻¹/r^3:=by apply dLD _ (pN c.le 3);nlinarith
  have B:15*a*(J-1)⁻¹/r^3+12*a*(J-1)⁻¹/r^3 +a*(J-1)⁻¹/r^3=28*a*(J-1)⁻¹/r^3:=(by ring);linarith [le_abs_self (qd J Rm r*(15*δ^4/r^6)),le_abs_self (wo J Rm r*(4/r+2*δ^2/r^3-6*δ^4/r^5)),le_abs_self (ws J Rm r*(1 - δ^2/r^2)^2)]
 ·push Not at hmid
  by_cases hle:r<=Rm
  ·rw[k2 hRm c hle,vQ hRm c hle,vO hRm c hle];norm_num
  ·push Not at hle
   have b:=hmid hle;rw[k3 hRm b,vR hRm b,vP hRm b];norm_num
lemma qQ {a p:RR} (g:0 < a) (h:1<=p):Ig (λ x:RR=>(x^2+a^2)^(-p)):=by
 have e:Ig (λ x:RR=>a^(-(2*p))*(1+(x/a)^2)⁻¹):=(integrable_inv_one_add_sq.comp_div g.ne').const_mul _;refine e.mono' ((c0.pow 2 |>.add cC).rpow_const λ x=>Or.inl (by positivity:(x^2+a^2)≠0)).aM (oF λ x=>?_);have d:0<x^2+a^2:=by positivity
 rw[rN (rNN d.le _)];have b:1<=1+(x/a)^2:=by linarith [sN (x/a)]
 have c:x^2+a^2=a^2*(1+(x/a)^2):=by field_simp [g.ne'];ring
 rw[c,Real.mul_rpow (sN a) (by positivity),<- rC a 2,<- rRM g.le,show ((2:ℕ):RR)*(-p)=-(2*p) by push_cast;ring]
 refine mL ?_ (rNN g.le _);rw[Real.rpow_neg (by positivity)];exact inv_anti₀ (by positivity) (by simpa only [r1] using Real.rpow_le_rpow_of_exponent_le b h)
lemma qV {a p:RR} (E:0 < a) (F:1<=p):∫ x:RR,(x^2+a^2)^(-(p+1)) = ((2*p-1)/(2*p*a^2))*∫ x:RR,(x^2+a^2)^(-p):=by
 have C:∀ x:RR,HD (λ t:RR=>t*(t^2+a^2)^(-p)) ((1-2*p)*(x^2+a^2)^(-p)+2*p*a^2*(x^2+a^2)^(-(p+1))) x:=λ x=>by
  have b:0<x^2+a^2:=(by positivity);have B:HD (λ t:RR=>t^2+a^2) (2*x) x:=(((hDI x).pow 2).add_const (a^2)).congr_deriv (by simp only[id_eq];ring);have D:HD (λ t:RR=>(t^2+a^2)^(-p)) ((-p)*(x^2+a^2)^(-p-1)*(2*x)) x:=(B.rpow_const (Or.inl b.ne')).congr_deriv (by ring);have r:=(hDI x).mul D;refine r.congr_deriv ?_;have g:(x^2+a^2)^(-p)=(x^2+a^2)*(x^2+a^2)^(-(p+1)):=by rw[<- Real.rpow_one_add' b.le (by linarith:(1:ℝ)+-(p+1)≠0)];congr 1;ring
  have u:(-p-1:RR)=-(p+1):=(by ring);simp only[id_eq];rw[u,g];ring
 have d:=qQ E F;have c:=qQ E (by linarith:1<=p+1);have s:Ig (λ x:RR=>(1-2*p)*(x^2+a^2)^(-p) +2*p*a^2*(x^2+a^2)^(-(p+1))):=(d.const_mul _).add (c.const_mul _);have h:∀ x:RR,‖x*(x^2+a^2)^(-p)‖<=|x| * (x^2+a^2)⁻¹*a^(-(2*(p-1))):=λ x=>by
  have b:0<x^2+a^2:=(by positivity);rw[nM,rA,rN (rNN b.le _)];have n:(x^2+a^2)^(-p)=(x^2+a^2)⁻¹*(x^2+a^2)^(-(p-1)):=by rw[<- Real.rpow_neg_one,<- Real.rpow_add b];congr 1;ring
  rw[n,mul_assoc];refine mL (mL ?_ (by positivity)) (aN x);rw[Real.rpow_neg b.le,Real.rpow_neg E.le,show (2:ℝ)*(p-1)=(2:ℕ)*(p-1) by norm_num,rRM E.le,rC]
  exact inv_anti₀ (Real.rpow_pos_of_pos (pP E 2) _) (Real.rpow_le_rpow (pP E 2).le (by linarith [sN x]) (by linarith))
 have e:Tendsto (λ x:RR=>|x| * (x^2+a^2)⁻¹*a^(-(2*(p-1)))) atTop (𝓝 0):=by
  have z:∀ᶠ x:RR in atTop,|x| * (x^2+a^2)⁻¹*a^(-(2*(p-1))) <= x⁻¹*a^(-(2*(p-1))):=by filter_upwards [eventually_gt_atTop (0:RR)] with x y;rw[aOP y];refine mR ?_ (rNN E.le _);have B:x*(x^2+a^2)⁻¹<=x*(x^2)⁻¹:=mL (inv_anti₀ (pP y 2) (by linarith [sN a])) y.le;exact B.trans_eq (by field_simp [y.ne'])
  refine squeeze_zero' (oF λ _=>by positivity) z ?_;simpa using tendsto_inv_atTop_zero.mul_const (a^(-(2*(p-1))))
 have j:Tendsto (λ t:RR=>t*(t^2+a^2)^(-p)) atTop (𝓝 0):=squeeze_zero_norm (λ x=>h x) e;have w:Tendsto (λ t:RR=>t*(t^2+a^2)^(-p)) atBot (𝓝 0):=by
  have m:=j.comp tendsto_neg_atBot_atTop;have A:(λ t:RR=>-(t*(t^2+a^2)^(-p)))=(λ t:RR=>t*(t^2+a^2)^(-p)) ∘ Neg.neg:=by ext t;simp
  have q:Tendsto (λ t:RR=>-(t*(t^2+a^2)^(-p))) atBot (𝓝 0):=A ▸ m;simpa using q.neg
 have k:=MeasureTheory.integral_of_hasDerivAt_of_tendsto C s w j;rw[sub_self,iA (d.const_mul _) (c.const_mul _),iCM,iCM] at k;have v:2*p*a^2≠0:=(by positivity:0<2*p*a^2).ne';rw[div_mul_eq_mul_div,eq_div_iff v];linarith
lemma vE {a:RR} (d:0 < a):∫ x:RR,(x^2+a^2)^(-(1:RR))=π/a:=by
 have b:(λ x:RR=>(x^2+a^2)^(-(1:RR))) = λ x=>a^(-2:ℤ)*(1+(a⁻¹*x)^2)⁻¹:=by ext x;rw[Real.rpow_neg_one,zpow_neg,show (2:ℤ)=(2:ℕ) from rfl,zpow_natCast];field_simp [d.ne'];ring
 rw[b,iCM,Measure.integral_comp_mul_left (λ u:RR=>(1+u^2)⁻¹) a⁻¹,inv_inv,aOP d,sE,integral_univ_inv_one_add_sq];have c:a^(-2:ℤ)=(a^2)⁻¹:=by rw[show (-2:ℤ)=-((2:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
 rw[c];field_simp [d.ne']
lemma wv {a:RR} (u:0 < a):∫ x:RR,(x^2+a^2)^(-(3/2:RR))=2/a^2:=by
 have s:∀ x:RR,HD (λ t:RR=>t/(a^2*√(t^2+a^2))) ((x^2+a^2)^(-(3/2:RR))) x:=λ x=>by
  have b:0<x^2+a^2:=by positivity
  have e:HD (λ t:RR=>√(t^2+a^2)) (x/√(x^2+a^2)) x:=by
   have c:HD (λ t:RR=>t^2+a^2) (2*x) x:=(((hDI x).pow 2).add_const (a^2)).congr_deriv (by simp only[id_eq];ring);exact (c.sqrt b.ne').congr_deriv (by field_simp)
  have n:=(hDI x).div (e.const_mul (a^2)) (mul_pos (pP u 2) (Real.sqrt_pos.mpr b)).ne';refine n.congr_deriv ?_;rw[Real.rpow_neg b.le,show (3/2:ℝ)=(1/2:ℝ)*(3:ℕ) by norm_num,rRM b.le,<- Real.sqrt_eq_rpow,rC]
  have r:√(x^2+a^2)^2=x^2+a^2:=rS b.le;have k:√(x^2+a^2)≠0:=(Real.sqrt_pos.mpr b).ne';simp only[id_eq];field_simp [u.ne',k];linarith [r]
 have h:Tendsto (λ t:RR=>t/(a^2*√(t^2+a^2))) atTop (𝓝 (1/a^2)):=by
  have g:(λ t:RR=>t/(a^2*√(t^2+a^2))) =ᶠ[atTop] λ t=>(1/a^2)*(√(1+a^2/t^2))⁻¹:=by
   filter_upwards [eventually_gt_atTop (0:RR)] with t j;have c:√(t^2+a^2)=t*√(1+a^2/t^2):=by rw[show t^2+a^2=t^2*(1+a^2/t^2) by field_simp [j.ne'],Real.sqrt_mul (sN t),rSqS j.le]
   rw[c];field_simp [j.ne',u.ne']
  rw[tendsto_congr' g];have q:Tendsto (λ t:RR=>a^2/t^2) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num:2≠0));have c:Tendsto (λ t:RR=>(√(1+a^2/t^2))⁻¹) atTop (𝓝 1):=by
   have:=(((tendsto_const_nhds.add q).sqrt).inv₀ (by norm_num:√(1+0)≠0))
   simpa using this
  simpa using tendsto_const_nhds.mul c
 have p:Tendsto (λ t:RR=>t/(a^2*√(t^2+a^2))) atBot (𝓝 (-(1/a^2))):=by
  have g:(λ t:RR=>t/(a^2*√(t^2+a^2))) =ᶠ[atBot] λ t=>-(1/a^2)*(√(1+a^2/t^2))⁻¹:=by
   filter_upwards [eventually_lt_atBot (0:RR)] with t j;have d:t≠0:=ne_of_lt j;have c:√(t^2+a^2)=(-t)*√(1+a^2/t^2):=by rw[show t^2+a^2=(-t)^2*(1+a^2/t^2) by field_simp [d],Real.sqrt_mul (sN (-t)),rSqS (by linarith)]
   rw[c];field_simp [d,u.ne']
  rw[tendsto_congr' g];have q:Tendsto (λ t:RR=>a^2/t^2) atBot (𝓝 0):=by
   have e:Tendsto (λ t:RR=>t^2) atBot atTop:=by
    have:=(tendsto_pow_atTop (by norm_num:2≠0)).comp (tendsto_neg_atBot_atTop:Tendsto (λ t:RR=>-t) atBot atTop)
    simpa [Function.comp_def,neg_sq] using this
   exact tendsto_const_nhds.div_atTop e
  have c:Tendsto (λ t:RR=>(√(1+a^2/t^2))⁻¹) atBot (𝓝 1):=by
   have:=(((tendsto_const_nhds.add q).sqrt).inv₀ (by norm_num:√(1+0)≠0))
   simpa using this
  simpa using tendsto_const_nhds.mul c
 have m:Ig (λ x:RR=>(x^2+a^2)^(-(3/2:RR))):=qQ u (by norm_num)
 have:=MeasureTheory.integral_of_hasDerivAt_of_tendsto s m p h
 rw[this];ring
lemma w7 {B:RR} (C:0 < B):∫ z,qa B z=8*π:=by
 have g:∀ z:R3,0<=qa B z:=λ z=>by unfold qa;exact dN (by positivity) (pN (qo C z).le 7)
 have m:Mb (λ z:R3=>ENNReal.ofReal (qa B z)):=by
  have r:Cn (qa B):=cC.div ((qL C).cn.pow 7) λ z=>(pP (qo C z) 7).ne';exact ENNReal.continuous_ofReal.comp r |>.ms
 have e:∫⁻ z:R3,ENNReal.ofReal (qa B z)=ENNReal.ofReal (8*π):=by
  rw[OMA.Energy3D.lintegral_r3_eq_triple _ m];have k:∀ x y:RR,∫⁻ z:RR,ENNReal.ofReal (qa B (OMA.Energy3D.mkR3 x y z)) = ENNReal.ofReal (16*B^4*(x^2+y^2+B^2)^(-(3:RR))):=λ x y=>by
   set a:RR:=√(x^2+y^2+B^2);have u:0 < a:=Real.sqrt_pos.mpr (by positivity);have t:a^2=x^2+y^2+B^2:=rS (by positivity);have d:(λ z:RR=>qa B (OMA.Energy3D.mkR3 x y z)) = λ z=>(15*B^4)*(z^2+a^2)^(-(7/2:RR)):=by
    ext z;unfold qa q7;have p:‖OMA.Energy3D.mkR3 x y z‖^2+B^2=z^2+a^2:=by rw[qO,Fin.sum_univ_three];have r:=OMA.Energy3D.mkR3_coord x y z;rw[r.1,r.2.1,r.2.2,t];ring
    rw[p,Real.rpow_neg (by positivity),show (7/2:ℝ)=(1/2:ℝ)*(7:ℕ) by norm_num,rRM (by positivity),<- Real.sqrt_eq_rpow,rC,div_eq_mul_inv]
   have c:Ig (λ z:RR=>qa B (OMA.Energy3D.mkR3 x y z)):=by rw[d];exact (qQ u (by norm_num)).const_mul _
   rw[<- MeasureTheory.ofReal_integral_eq_lintegral_ofReal c (oF λ z=>g _)];congr 1;rw[d,iCM,
    show (-(7/2:RR))=-((5/2:RR)+1) by norm_num,
    qV u (by norm_num:(1:RR)<=5/2),
    show (-(5/2:RR))=-((3/2:RR)+1) by norm_num,
    qV u (by norm_num:(1:RR)<=3/2),
    wv u]
   rw[Real.rpow_neg (by positivity),show (3:ℝ)=(3:ℕ) by norm_num,rC,<- t]
   field_simp [u.ne'];ring
  simp_rw [k];have q:∀ x:RR,∫⁻ y:RR,ENNReal.ofReal (16*B^4*(x^2+y^2+B^2)^(-(3:RR))) = ENNReal.ofReal (6*π*B^4*(x^2+B^2)^(-(5/2:RR))):=λ x=>by
   set b:RR:=√(x^2+B^2);have s:0 < b:=Real.sqrt_pos.mpr (by positivity);have w:b^2=x^2+B^2:=rS (by positivity);have d:(λ y:RR=>16*B^4*(x^2+y^2+B^2)^(-(3:RR))) = λ y=>(16*B^4)*(y^2+b^2)^(-(3:RR)):=by ext y;rw[show x^2+y^2+B^2=y^2+b^2 by linarith [w]]
   have h:Ig (λ y:RR=>16*B^4*(x^2+y^2+B^2)^(-(3:RR))):=by rw[d];exact (qQ s (by norm_num)).const_mul _
   rw[<- MeasureTheory.ofReal_integral_eq_lintegral_ofReal h (oF λ y=>by positivity)];congr 1;rw[d,iCM,
    show (-(3:RR))=-((2:RR)+1) by norm_num,
    qV s (by norm_num:(1:RR)<=2),
    show (-(2:RR))=-((1:RR)+1) by norm_num,
    qV s (by norm_num:(1:RR)<=1),
    vE s]
   rw[Real.rpow_neg (by positivity),show (5/2:ℝ)=(1/2:ℝ)*(5:ℕ) by norm_num,rRM (by positivity),<- Real.sqrt_eq_rpow,rC]
   have v:√(x^2+B^2)=b:=rfl;rw[v];field_simp [s.ne'];ring
  simp_rw [q];have j:Ig (λ x:RR=>6*π*B^4*(x^2+B^2)^(-(5/2:RR))):=(qQ C (by norm_num)).const_mul _;rw[<- MeasureTheory.ofReal_integral_eq_lintegral_ofReal j (oF λ x=>by positivity)];congr 1;rw[iCM,
   show (-(5/2:RR))=-((3/2:RR)+1) by norm_num,
   qV C (by norm_num:(1:RR)<=3/2),
   wv C]
  field_simp [C.ne'];ring
 have c:Ig (qa B):=by
  have n:Cn (qa B):=cC.div ((qL C).cn.pow 7) λ z=>(pP (qo C z) 7).ne';refine ⟨n.aM,?_⟩;rw[hasFiniteIntegral_iff_ofReal (oF g),e];exact ENNReal.ofReal_lt_top
 have A:=MeasureTheory.ofReal_integral_eq_lintegral_ofReal c (oF g);rw[e] at A;exact (ENNReal.ofReal_eq_ofReal_iff (iNn g) (by positivity)).mp A
lemma vx {a b M K h7 h3 h6 h5:RR} {f:RR->R3->RR} {uh:RR -> C3} (p:ℕ) (h9:0 < h3) (hb:h3<=h6) (he:h6<=M⁻¹) (ha:0<=h5) (hh:0<=M^(-3:ℤ)+K) (hc:0 < h7) (hf:∀ t∈Icc a b,∀ x:R3,0<=f t x) (hd:∀ t∈Icc a b,Ig (f t)) (hg:∀ t∈Icc a b,∫ x,f t x<=h5) (h4:∀ t∈Icc a b,Ig (λ y:R3=>‖uh t y‖^2)) (h8:∀ ρ > (0:RR),ρ<=M⁻¹ -> I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖uh t y‖^2) (Icc a b)) (hi:∀ ρ > (0:RR),ρ<=M⁻¹ -> ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖uh t y‖^2) <= h7*ρ*(M^(-3:ℤ)+K)) (N:ℕ) (hN:h6<=(2:RR)^N*h3):∫ t in Icc a b,∫ x,f t x *(∫ y in {y:R3 | h3<‖x-y‖/\‖x-y‖<=h6},‖uh t y‖^2/‖x-y‖^p) <= h5*h7*(M^(-3:ℤ)+K) *(∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p*((2:RR)^(k+1)*h3)):=by
 let ρ:ℕ->RR:=λ k=>min ((2:RR)^(k+1)*h3) h6;have e:∀ k,0<ρ k:=λ k=>lt_min (by positivity) (h9.trans_le hb);have h:∀ k,ρ k<=M⁻¹:=λ k=>(min_le_right _ _).trans he;have u:∀ t∈Icc a b,∀ x:R3,∫ y in {y:R3 | h3<‖x-y‖/\‖x-y‖<=h6},‖uh t y‖^2/‖x-y‖^p <= ∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ k},‖uh t y‖^2):=λ t ht x=>by
  let S:Set R3:={y:R3 | h3<‖x-y‖/\‖x-y‖<=h6};let A:ℕ->Set R3:=λ k=>{y:R3 | (2:RR)^k*h3<‖x-y‖/\‖x-y‖<=ρ k};have z:S ⊆ ⋃ k∈Finset.range N,A k:=by
   intro y B;rw[Set.mem_iUnion₂];have R:(Finset.filter (λ k=>(2:RR)^k*h3<‖x-y‖) (Finset.range N)).Nonempty:=by
    have L:0 < N:=by
     by_contra h0;push Not at h0
     have W:N=0:=Nat.eq_zero_of_le_zero h0;rw[W,pow_zero,one_mul] at hN;linarith [B.1,B.2]
    exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr L,by simpa using B.1⟩⟩
   let k:=(Finset.filter (λ k=>(2:RR)^k*h3<‖x-y‖) (Finset.range N)).max' R;have m:=Finset.max'_mem _ R;rw[Finset.mem_filter,Finset.mem_range] at m;refine ⟨k,Finset.mem_range.mpr m.1,m.2,le_min ?_ B.2⟩
   by_cases hk1:k+1 < N
   ·by_contra hgt;push Not at hgt
    have J:k+1∈Finset.filter (λ k=>(2:RR)^k*h3<‖x-y‖) (Finset.range N):=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1,hgt⟩;have Y:=Finset.le_max' _ _ J;omega
   ·have T:k+1=N:=by omega
    rw[T];exact B.2.trans hN
  have c:∀ k,MsS (A k):=λ k=>(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have r:MsS S:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have d:∀ y:R3,0<=‖uh t y‖^2/‖x-y‖^p:=λ y=>by positivity
  have g:AM (λ y:R3=>‖uh t y‖^2/‖x-y‖^p) vl:=by
   have Z:AM (λ y:R3=>‖uh t y‖^2*(‖x-y‖^p)⁻¹) vl:=(h4 t ht).aM.mul (((cC.sub c0).n.pow p).ms.inv.aM);simpa only [div_eq_mul_inv] using Z
  have v:I0 (λ y:R3=>‖uh t y‖^2/‖x-y‖^p) S:=by refine ((h4 t ht).iO.div_const (h3^p)).mono' g.restrict ?_;filter_upwards [aR r] with y B;rw[rN (d y)];exact dL (sN _) (pP h9 p) (pL h9.le B.1.le p)
  have q:∀ k∈Finset.range N,I0 (λ y:R3=>‖uh t y‖^2/‖x-y‖^p) (A k):=λ k _=>by refine ((h4 t ht).iO.div_const (((2:RR)^k*h3)^p)).mono' g.restrict ?_;filter_upwards [aR (c k)] with y B;rw[rN (d y)];exact dL (sN _) (pP (by positivity) p) (pL (by positivity) B.1.le p)
  have C:∫ y in S,‖uh t y‖^2/‖x-y‖^p <= ∑ k∈Finset.range N,∫ y in A k,‖uh t y‖^2/‖x-y‖^p:=by
   rw[<- ENNReal.ofReal_le_ofReal_iff (fN λ k _=>sIN (c k) λ y _=>d y)];rw[MeasureTheory.ofReal_integral_eq_lintegral_ofReal v (oF d),ENNReal.ofReal_sum_of_nonneg λ k _=>sIN (c k) λ y _=>d y];have X:∑ k∈Finset.range N,ENNReal.ofReal (∫ y in A k,‖uh t y‖^2/‖x-y‖^p) = ∑ k∈Finset.range N,∫⁻ y in A k,ENNReal.ofReal (‖uh t y‖^2/‖x-y‖^p):=fSC rfl λ k hk=>MeasureTheory.ofReal_integral_eq_lintegral_ofReal (q k hk) (oF d);rw[X];refine (MeasureTheory.lintegral_mono_set z).trans ?_;clear z X v q r
   induction Finset.range N using Finset.induction_on with
   | empty=>simp
   | insert k s hks ih=>
     rw[Finset.set_biUnion_insert,Finset.sum_insert hks];exact (MeasureTheory.lintegral_union_le _ (A k) (⋃ j∈s,A j)).trans (add_le_add le_rfl ih)
  refine C.trans (fL λ k hk=>?_);have D:A k ⊆ {y:R3 | ‖y-x‖<=ρ k}:=λ y B=>by change ‖y-x‖<=ρ k;rw[norm_sub_rev];exact B.2
  have V:∀ y∈A k,‖uh t y‖^2/‖x-y‖^p<=((2:RR)^k*h3)⁻¹^p*‖uh t y‖^2:=λ y B=>by rw[div_eq_mul_inv,mul_comm,inv_pow];exact mR (inv_anti₀ (pP (by positivity) p) (pL (by positivity) B.1.le p)) (sN _)
  have F:∫ y in A k,‖uh t y‖^2/‖x-y‖^p <= ((2:RR)^k*h3)⁻¹^p*∫ y in {y:R3 | ‖y-x‖<=ρ k},‖uh t y‖^2:=by
   calc
    ∫ y in A k,‖uh t y‖^2/‖x-y‖^p
     <= ∫ y in A k,((2:RR)^k*h3)⁻¹^p*‖uh t y‖^2:=
      sM (q k hk) ((h4 t ht).iO.const_mul _) (c k) V
    _=((2:RR)^k*h3)⁻¹^p*∫ y in A k,‖uh t y‖^2:=iCM _ _
    _<=((2:RR)^k*h3)⁻¹^p*∫ y in {y:R3 | ‖y-x‖<=ρ k},‖uh t y‖^2:=
      mL
       (setIntegral_mono_set (h4 t ht).iO (oF λ _=>sN _)
        D.eventuallyLE) (by positivity)
  refine F.trans (mL ?_ (by positivity));have U:BddAbove (Set.range λ x':R3=>∫ y in {y:R3 | ‖y-x'‖<=ρ k},‖uh t y‖^2):=⟨∫ y,‖uh t y‖^2,λ _ ⟨x',hx'⟩=>hx' ▸ setIntegral_le_integral (h4 t ht) (oF λ _=>sN _)⟩;exact le_ciSup U x
 let G:RR->RR:=λ t=>h5*∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ k},‖uh t y‖^2);have H:I0 G (Icc a b):=(iFS _ λ k _=>(h8 (ρ k) (e k) (h k)).const_mul _).const_mul _;have I:∀ t∈Icc a b,∫ x,f t x*(∫ y in {y:R3 | h3<‖x-y‖/\‖x-y‖<=h6},‖uh t y‖^2/‖x-y‖^p)<=G t:=λ t ht=>by
  set E:=∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ k},‖uh t y‖^2);have w:0<=E:=fN λ k _=>mN (by positivity) (Real.iSup_nonneg λ x'=>iNn λ _=>sN _)
  by_cases hint_x:Ig (λ x:R3=>f t x *(∫ y in {y:R3 | h3<‖x-y‖/\‖x-y‖<=h6},‖uh t y‖^2/‖x-y‖^p))
  ·calc
    ∫ x,f t x*_
     <= ∫ x,f t x*E:=iE hint_x ((hd t ht).mul_const E)
       λ x=>mL (u t ht x) (hf t ht x)
    _=(∫ x,f t x)*E:=integral_mul_const _ _
    _<=h5*E:=mR (hg t ht) w
  ·rw[integral_undef hint_x];exact mN ha w
 have P:∫ t in Icc a b,G t<=h5*h7*(M^(-3:ℤ)+K) *(∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p*((2:RR)^(k+1)*h3)):=by
  dsimp only [G];rw[iCM,iF _ λ k _=>(h8 (ρ k) (e k) (h k)).const_mul _];have Q:∑ k∈Finset.range N,∫ t in Icc a b,((2:RR)^k*h3)⁻¹^p *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ k},‖uh t y‖^2) <= ∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p*(h7*((2:RR)^(k+1)*h3)*(M^(-3:ℤ)+K)):=by refine fL λ k _=>?_;rw[iCM];refine mL ?_ (by positivity);exact (hi (ρ k) (e k) (h k)).trans (mR (mL (min_le_left _ _) hc.le) hh)
  calc
   h5*∑ k∈Finset.range N,_
    <= h5*∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p *
      (h7*((2:RR)^(k+1)*h3)*(M^(-3:ℤ)+K)):=
     mL Q ha
   _=h5*h7*(M^(-3:ℤ)+K) *
      ∑ k∈Finset.range N,((2:RR)^k*h3)⁻¹^p*((2:RR)^(k+1)*h3):=by
     rw[fM,fM]
     refine fSC rfl λ k _=>by ring
 by_cases hint_t:I0 (λ t:RR=>∫ x,f t x *(∫ y in {y:R3 | h3<‖x-y‖/\‖x-y‖<=h6},‖uh t y‖^2/‖x-y‖^p)) (Icc a b)
 ·exact (sM hint_t H mI I).trans P
 ·rw[integral_undef hint_t]
  exact mN (mN (mN ha hc.le) hh) (fN λ k _=>by positivity)
lemma wK {N:ℕ} {c:RR} (d:0 < c):∑ k∈Finset.range N,((2:RR)^k*c)⁻¹^1*((2:RR)^(k+1)*c)=2*(N:RR):=by
 have a:∀ k:ℕ,((2:RR)^k*c)⁻¹^1*((2:RR)^(k+1)*c)=2:=λ k=>by rw[pow_one,pow_succ];have b:(2:RR)^k≠0:=(by positivity:(0:RR)<(2:RR)^k).ne';field_simp [b,d.ne']
 simp_rw [a];simp[Finset.sum_const,nsmul_eq_mul];ring
lemma vd {N:ℕ} {h:RR} (j:0 < h):∑ k∈Finset.range N,((2:RR)^k*h)⁻¹^3*((2:RR)^(k+1)*h)<=4/h^2:=by
 have a:∀ k:ℕ,((2:RR)^k*h)⁻¹^3*((2:RR)^(k+1)*h) = (2/h^2)*((1/4:RR)^k):=λ k=>by
  have g:(2:RR)^k≠0:=(by positivity:(0:RR)<(2:RR)^k).ne';have e:(1/4:RR)^k=(((2:RR)^k)^2)⁻¹:=by rw[one_div,inv_pow,show (4:ℝ)=(2:ℝ)^2 by norm_num,<- pow_mul,mul_comm 2 k,pow_mul]
  rw[e,show (2:ℝ)^(k+1)=(2:ℝ)^k*2 by rw[pow_succ]]
  field_simp [g,j.ne']
 simp_rw [a,<- fM];have b:∑ k∈Finset.range N,(1/4:RR)^k<=2:=by
  rw[geom_sum_eq (by norm_num:(1/4:ℝ)≠1)];have d:0<=(1/4:RR)^N:=(by positivity);have c:((1/4:RR)^N-1)/(1/4-1)=(4/3:RR)*(1-(1/4:RR)^N):=by ring
  rw[c];linarith
 calc
  (2/h^2)*∑ k∈Finset.range N,(1/4:RR)^k
   <= (2/h^2)*2:=mL b (by positivity)
  _=4/h^2:=by ring
end
end OMA.FLIMH1
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
def g2 (g:C3) (x:R3):RR:=
 ∑ j,‖fderiv RR g x (e3 j)‖^2
lemma qq (g:C3) (x:R3):0<=g2 g x:=
 fN λ _ _=>sN _
lemma qp (f:SW R3 CC):Ig (g2 (f:C3)) vl:=by unfold g2;refine iFS fU λ j _=>?_;simpa [qx] using ((q2 j f).memLp 2 volume).n.integrable_sq
lemma kW (f g:SW R3 CC) (x:R3):g2 (λ y=>(f:C3) y+(g:C3) y) x<=2*g2 (f:C3) x+2*g2 (g:C3) x:=by
 unfold g2;rw[fM,fM,<- fA];refine fL λ j _=>?_;have b:fderiv RR (λ y=>(f:C3) y+(g:C3) y) x (e3 j) = fderiv RR (f:C3) x (e3 j)+fderiv RR (g:C3) x (e3 j):=by rw[fderiv_fun_add ((f.smooth 2).differentiable (by norm_num) x) ((g.smooth 2).differentiable (by norm_num) x)];rfl
 rw[b];have a:‖fderiv RR (f:C3) x (e3 j)+fderiv RR (g:C3) x (e3 j)‖ <= ‖fderiv RR (f:C3) x (e3 j)‖+‖fderiv RR (g:C3) x (e3 j)‖:=nA _ _;nlinarith [sN (‖fderiv RR (f:C3) x (e3 j)‖-‖fderiv RR (g:C3) x (e3 j)‖),nN (fderiv RR (f:C3) x (e3 j)+fderiv RR (g:C3) x (e3 j))]
lemma kx (M:RR) (c:0 < M) (f:SW R3 CC):∫ x,g2 (qD M c f:C3) x<=∫ x,g2 (f:C3) x:=by
 unfold g2;rw[qw (qD M c f),qw f];refine mL ?_ (by positivity);refine iE (qm (qD M c f)) (qm f) λ b=>?_;rw[zA,nM,cNR,rN (wc _),mul_pow];have a:qI (M⁻¹ • b)^2<=1:=by
  have h0:=wc (M⁻¹ • b);have h1:=wd (M⁻¹ • b);nlinarith
 exact mL (mL1L (sN _) a) (sN _)
lemma ky (M:RR) (c:0 < M) (f:SW R3 CC):∫ x,g2 (qA M c f:C3) x<=∫ x,g2 (f:C3) x:=by
 unfold g2;rw[qw (qA M c f),qw f];refine mL ?_ (by positivity);refine iE (qm (qA M c f)) (qm f) λ b=>?_;rw[OMA.KV_FLIM_H3.fourier_P_gtS,nM,cNR,rN (sub_nonneg.mpr (wd _)),mul_pow];have a:(1-qI (M⁻¹ • b))^2<=1:=by
  have h0:=wc (M⁻¹ • b);have h1:=wd (M⁻¹ • b);nlinarith
 exact mL (mL1L (sN _) a) (sN _)
lemma wU (f:SW R3 CC):energy (f:C3)=(1/2)*(∫ x,g2 (f:C3) x)+(1/6)*(∫ x,‖(f:C3) x‖^6):=by unfold energy g2;have b:Ig (λ x:R3=>(1/2:RR)*∑ j,‖fderiv RR (f:C3) x (e3 j)‖^2) vl:=(qp f).const_mul _;have a:Ig (λ x:R3=>(1/6:RR)*‖(f:C3) x‖^6) vl:=(sIP f 6 (by norm_num)).const_mul _;rw[iA b a,iCM,iCM]
lemma zc {E:RR} (hE:0 < E) (f:SW R3 CC) (k:(4/5)*E<=energy (f:C3)) (m:energy (f:C3)<=(6/5)*E):min 1 ((4/5)*E/700)<=∫ x,g2 (f:C3) x /\ ∫ x,g2 (f:C3) x<=3*E:=by
 have c:=wU f;set K:=∫ x,g2 (f:C3) x;set P:=∫ x,‖(f:C3) x‖^6;have g:0<=K:=iNn λ _=>qq _ _;have d:0<=P:=iNn λ _=>by positivity
 have a:P<=4096*K^3:=by
  have h:∫ x,‖(f:C3) x‖^6<=4096*(∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2)^3:=OMA.Energy3D.sobolev_L6_le_H1 f;have b:∫ x,g2 (f:C3) x=∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2:=by unfold g2;exact iF fU λ j _=>by simpa [qx] using ((q2 j f).memLp 2 volume).n.integrable_sq
  rwa [<- b] at h
 constructor
 ·by_cases hK1:1<=K
  ·exact (min_le_left _ _).trans hK1
  ·push Not at hK1
   have e:K^3<=K:=by nlinarith [sN K]
   refine (min_le_right _ _).trans ?_;rw[div_le_iff₀ (by norm_num:(0:ℝ)<700)];nlinarith [c,k,a,e]
 ·linarith [c,m,d]
lemma zm {g:C3} {x₁:R3} {r:RR} (w:0<r) (u:AM g vl) (v:I0 (λ y:R3=>‖g y‖^6) (cB x₁ r) vl):∫ y in cB x₁ r,‖g y‖^2 <= (2*r)^2*(∫ y in cB x₁ r,‖g y‖^6)^(1/3:RR):=by
 set B:Set R3:=cB x₁ r;have a:vl B<=ENNReal.ofReal ((2*r)^3):=by
  have e:vl B=vl (cB (0:R3) r):=by
   have c:(λ z:R3=>z+x₁) ⁻¹' B=cB (0:R3) r:=by ext z;simp[B,mmC,dist_eq_norm]
   rw[<- c];exact ((measurePreserving_add_right (vl:Measure R3) x₁).measure_preimage mB.nullMeasurableSet).symm
  rw[e];have d:vl (cB (0:R3) r)≠⊤:=measure_closedBall_lt_top.ne;rw[<- ENNReal.ofReal_toReal d];exact eRl (zk w.le)
 have b:I0 (λ y:R3=>‖g y‖^2) B vl:=by
  have t:I0 (λ _:R3=>(1:RR)) B vl:=iOC (hs:=measure_closedBall_lt_top.ne);refine (t.add v).mono' (u.restrict.n.pow 2) (aA _ λ y=>?_);dsimp only [Pi.add_apply];rw[rN (sN _)];have j:=nN (g y)
  by_cases hle:‖g y‖<=1
  ·nlinarith [pN j 6]
  ·push Not at hle
   have s:1<=‖g y‖^4:=one_le_pow₀ hle.le
   have:‖g y‖^2<=‖g y‖^6:=by nlinarith [sN ‖g y‖]
   linarith
 rw[<- ENNReal.ofReal_le_ofReal_iff (mN (sN _) (rNN (sIN mB λ _ _=>by positivity) _))];rw[ofReal_integral_eq_lintegral_ofReal b (aA _ λ _=>sN _),eRm (sN _),<- eRp (sIN mB λ _ _=>by positivity) (by positivity),ofReal_integral_eq_lintegral_ofReal v (aA _ λ _=>by positivity)];have h:(3:ℝ).HolderConjugate (3/2:ℝ):=by rw[Real.holderConjugate_iff];norm_num
 have p:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) h (u.restrict.enorm.pow_const (2:RR)) (aemeasurable_const:AEMeasurable (λ _:R3=>(1:ℝ≥0∞)) _);have q:∫⁻ y in B,ENNReal.ofReal (‖g y‖^2)=∫⁻ y in B,‖g y‖ₑ^(2:RR)*(1:ℝ≥0∞):=by
  refine lintegral_congr λ y=>?_;rw[mul_one,ENNReal.ofReal_pow (nN _),ofReal_norm,
   show (2:RR)=((2:ℕ):RR) by norm_num,ENNReal.rpow_natCast]
 have m:(∫⁻ y in B,(‖g y‖ₑ^(2:RR))^(3:RR))=∫⁻ y in B,ENNReal.ofReal (‖g y‖^6):=by refine lintegral_congr λ y=>?_;rw[<- ENNReal.rpow_mul,show (2:ℝ)*3=((6:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast,ENNReal.ofReal_pow (nN _),ofReal_norm]
 have k:(∫⁻ _y in B,(1:ℝ≥0∞)^(3/2:RR))^(1/(3/2:RR))<=ENNReal.ofReal ((2*r)^2):=by
  simp only[ENNReal.one_rpow,setLIntegral_const,one_mul,one_div_div]
  calc
   vl B^(2/3:RR)
    <= ENNReal.ofReal ((2*r)^3)^(2/3:RR):=ENNReal.rpow_le_rpow a (by positivity)
   _=ENNReal.ofReal (((2*r)^3)^(2/3:RR)):=eRp (by positivity) (by positivity)
   _=ENNReal.ofReal ((2*r)^2):=by
     congr 1;rw[<- rC (2*r) 3,<- rRM (by positivity)]
     norm_num
 simp only[Pi.mul_apply] at p;rw[q];refine p.trans ?_;rw[m,mul_comm (ENNReal.ofReal ((2*r)^2))];exact mM' le_rfl k
lemma va:∃ C_φ:RR,1<=C_φ/\∀ (j k:F3) (y:R3),|pd j qI y|<=C_φ/\|pd k (pd j qI) y|<=C_φ:=by
 have u:∀ j,∃ C:RR,∀ y:R3,|pd j qI y|<=C:=λ j=>by
  have h:Cn (pd j qI):=((wL.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC).cn;have e:HC (pd j qI):=(ze.fderiv RR).comp_left (g:=λ L:R3 →L[RR] RR=>L (e3 j)) rfl;obtain ⟨C,n⟩:=e.exists_bound_of_continuous h;exact ⟨C,λ y=>by simpa [rA] using n y⟩
 have t:∀ j k,∃ C:RR,∀ y:R3,|pd k (pd j qI) y|<=C:=λ j k=>by
  have d:CD RR ∞ (pd j qI):=(wL.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC;have h:Cn (pd k (pd j qI)):=((d.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC).cn;have c:HC (pd j qI):=(ze.fderiv RR).comp_left (g:=λ L:R3 →L[RR] RR=>L (e3 j)) rfl;have e:HC (pd k (pd j qI)):=(c.fderiv RR).comp_left (g:=λ L:R3 →L[RR] RR=>L (e3 k)) rfl;obtain ⟨C,n⟩:=e.exists_bound_of_continuous h;exact ⟨C,λ y=>by simpa [rA] using n y⟩
 choose C1 hC1 using u
 choose C2 hC2 using t
 let C_φ:=1+(∑ j,max (C1 j) 0)+∑ j,∑ k,max (C2 j k) 0;have c:0<=∑ j,max (C1 j) 0:=fN λ _ _=>lMR _ _;have r:0<=∑ j,∑ k,max (C2 j k) 0:=fN λ _ _=>fN λ _ _=>lMR _ _;refine ⟨C_φ,by linarith,λ j k y=>⟨?_,?_⟩⟩
 ·have s:max (C1 j) 0<=∑ i:F3,max (C1 i) 0:=fK (λ i _=>lMR _ _) (f1 j)
  linarith [hC1 j y,l1 (C1 j) 0]
 ·have q:max (C2 j k) 0<=∑ b:F3,max (C2 j b) 0:=fK (λ b _=>lMR _ _) (f1 k)
  have p:∑ b:F3,max (C2 j b) 0<=∑ a:F3,∑ b:F3,max (C2 a b) 0:=fK (λ a _=>fN λ _ _=>lMR _ _) (f1 j);linarith [hC2 j k y,l1 (C2 j k) 0]
def qE (a:R3) (b:RR) (y:R3):RR:=
 qI (b⁻¹ • (y-a))
lemma zK (a:R3) (b:RR):CD RR ∞ (qE a b):=
 wL.comp ((dI.sub dC).const_smul b⁻¹)
lemma vs (c:R3) {e:RR} (d:0 < e):HC (qE c e):=by
 refine HasCompactSupport.of_support_subset_isCompact (iB c (2*e)) ?_;intro y a;rw[Function.mem_support] at a;rw[mmC,dist_eq_norm]
 by_contra hgt;push Not at hgt
 have b:2<=‖e⁻¹ • (y-c)‖:=by rw[norm_smul,rN (iV d.le),le_inv_mul_iff₀ d];linarith
 exact a (wO b)
def vG (a:R3) (c:RR) (b:0 < c):SW R3 CC:=
 vi ((vs a b).comp_left cO0) (Complex.ofRealCLM.contDiff.comp (zK a c))
lemma zD (a:R3) (b:RR) (c:0 < b) (y:R3):(vG a b c:C3) y=(qE a b y:CC):=rfl
lemma zS (d:R3) (e:RR) (j:F3) (y:R3):pd j (qE d e) y=e⁻¹*pd j qI (e⁻¹ • (y-d)):=by
 have c:HasFDerivAt (λ w:R3=>e⁻¹ • (w-d)) (e⁻¹ • ContinuousLinearMap.id RR R3) y:=((hasFDerivAt_id y).sub_const d).const_smul e⁻¹;have b:HasFDerivAt qI (fderiv RR qI (e⁻¹ • (y-d))) (e⁻¹ • (y-d)):=(wL.df (by simp) _).hasFDerivAt;have a:fderiv RR (qE d e) y=(fderiv RR qI (e⁻¹ • (y-d))).comp (e⁻¹ • ContinuousLinearMap.id RR R3):=(b.comp y c).fderiv;change fderiv ℝ (qE d e) y (e3 j)=_;rw[a];simp[pd,map_smul,sE]
lemma kK (g:R3) (h:RR) (j k:F3) (y:R3):pd k (pd j (qE g h)) y=h⁻¹^2*pd k (pd j qI) (h⁻¹ • (y-g)):=by
 have b:pd j (qE g h)=λ w=>h⁻¹*pd j qI (h⁻¹ • (w-g)):=funext (zS g h j);rw[b];have c:CD RR ∞ (pd j qI):=(wL.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC;have e:HasFDerivAt (λ w:R3=>h⁻¹ • (w-g)) (h⁻¹ • ContinuousLinearMap.id RR R3) y:=((hasFDerivAt_id y).sub_const g).const_smul h⁻¹;have d:HasFDerivAt (pd j qI) (fderiv RR (pd j qI) (h⁻¹ • (y-g))) (h⁻¹ • (y-g)):=(c.df (by simp) _).hasFDerivAt;have a:fderiv RR (λ w=>h⁻¹*pd j qI (h⁻¹ • (w-g))) y = h⁻¹ • ((fderiv RR (pd j qI) (h⁻¹ • (y-g))).comp (h⁻¹ • ContinuousLinearMap.id RR R3)):=((d.comp y e).const_mul h⁻¹).fderiv;change fderiv ℝ (λ w=>h⁻¹*pd j qI (h⁻¹ • (w-g))) y (e3 k)=_;rw[a];simp only[smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
  map_smul,sE,pd];ring
lemma v6 (d:R3) {e:RR} (g:0 < e) (f:SW R3 CC) (j:F3) (y:R3):fderiv RR (w2 (vG d e g) f:C3) y (e3 j) = (pd j (qE d e) y:CC)*(f:C3) y+(qE d e y:CC)*fderiv RR (f:C3) y (e3 j):=by
 have a:(w2 (vG d e g) f:C3)=λ w=>(qE d e w:CC)*(f:C3) w:=by ext w;rw[qR,zD]
 rw[a];have c:HasFDerivAt (λ w:R3=>(qE d e w:CC)) (Complex.ofRealCLM.comp (fderiv RR (qE d e) y)) y:=Complex.ofRealCLM.hasFDerivAt.comp y ((zK d e).df (by simp) y).hasFDerivAt;have b:HasFDerivAt (f:C3) (fderiv RR (f:C3) y) y:=((f.smooth 2).df (by norm_num) y).hasFDerivAt;change fderiv ℝ ((λ w:R3=>(qE d e w:ℂ))*(f:R3->ℂ)) y (e3 j)=_;rw[(c.mul b).fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,sE];change (qE d e y:ℂ)*fderiv ℝ (f:R3->ℂ) y (e3 j)+(f:R3->ℂ) y*(pd j (qE d e) y:ℂ)=_;ring
lemma ki (n:R3) {p:RR} (q:0<p) (f:SW R3 CC) (j k:F3) (y:R3):(q2 k (q2 j (w2 (vG n p q) f)):C3) y = (pd k (pd j (qE n p)) y:CC)*(f:C3) y +(pd j (qE n p) y:CC)*(q2 k f:C3) y +(pd k (qE n p) y:CC)*(q2 j f:C3) y +(qE n p y:CC)*(q2 k (q2 j f):C3) y:=by
 rw[qx];have c:(q2 j (w2 (vG n p q) f):C3) = λ w=>(pd j (qE n p) w:CC)*(f:C3) w+(qE n p w:CC)*(q2 j f:C3) w:=by ext w;rw[qx,v6,qx]
 rw[c];have a:CD RR ∞ (qE n p):=zK n p;have b:CD RR ∞ (pd j (qE n p)):=(a.fderiv_right (m:=(∞:WithTop ℕ∞)) (by simp)).clm_apply dC;have h:HasFDerivAt (λ w:R3=>(pd j (qE n p) w:CC)) (Complex.ofRealCLM.comp (fderiv RR (pd j (qE n p)) y)) y:=Complex.ofRealCLM.hasFDerivAt.comp y (b.df (by simp) y).hasFDerivAt;have g:HasFDerivAt (f:C3) (fderiv RR (f:C3) y) y:=((f.smooth 2).df (by norm_num) y).hasFDerivAt;have e:HasFDerivAt (λ w:R3=>(qE n p w:CC)) (Complex.ofRealCLM.comp (fderiv RR (qE n p) y)) y:=Complex.ofRealCLM.hasFDerivAt.comp y (a.df (by simp) y).hasFDerivAt;have d:HasFDerivAt (q2 j f:C3) (fderiv RR (q2 j f:C3) y) y:=(((q2 j f).smooth 2).df (by norm_num) y).hasFDerivAt;change fderiv ℝ ((λ w:R3=>(pd j (qE n p) w:ℂ))*(f:R3->ℂ) +(λ w:R3=>(qE n p w:CC))*(q2 j f:C3)) y (e3 k)=_;rw[((h.mul g).add (e.mul d)).fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,sE];change ((pd j (qE n p) y:ℂ)*(q2 k f:R3->ℂ) y +(f:C3) y*(pd k (pd j (qE n p)) y:CC)) +((qE n p y:CC)*(q2 k (q2 j f):C3) y +(q2 j f:C3) y*(pd k (qE n p) y:CC))=_;ring
set_option maxHeartbeats 600000 in
lemma k9 {E C_φ R₁ N₁ Λ c_E:RR} (hE:0 < E) (hCφ1:1<=C_φ) (hR₁:1<=R₁) (hN₁:0 < N₁) (hΛ_pos:0<Λ) (hcE_pos:0 < c_E) (hCφ:∀ (j k:F3) (y:R3),|pd j qI y|<=C_φ/\|pd k (pd j qI) y|<=C_φ) (hΛ_sq:16*((4*π^2)⁻¹*(4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E)))*R₁^2/c_E<=Λ^2) (f:SW R3 CC) (hK_hi:∫ x,g2 (f:C3) x<=3*E) (x₁:R3):
  let hR₁_pos:0 < R₁:=lT one_pos hR₁;let q:RR:=R₁/N₁;let t:RR:=R₁*N₁;let p:SW R3 CC:=w2 (vG x₁ q (div_pos hR₁_pos hN₁)) (qD t (mul_pos hR₁_pos hN₁) f)
  (4*π^2)*∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2<=c_E/16:=by
 intro hR₁_pos q t p;have s:0<q:=div_pos hR₁_pos hN₁;have u:0<t:=mul_pos hR₁_pos hN₁;set e:SW R3 CC:=qD t u f;set Y:RR:=(4*π^2)⁻¹*(4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E));have v:∀ (h:SW R3 CC),Ig (λ m:R3=>‖m‖^4*‖fourier (h:C3) m‖^2) vl:=λ h=>by
  set g:SW R3 CC:=fourier h;have hy:∀ m:R3,fourier (h:C3) m=g m:=λ m=>(congrFun (sFC h) m).symm;simp_rw [hy];obtain ⟨C,hC⟩:=g.decay' 4 0;refine (g.integrable.n.const_mul (max C 0)).mono' (by fun_prop) (aA _ λ m=>?_);rw[rN (by positivity)];have R:‖m‖^4*‖g m‖<=max C 0:=(show ‖m‖^4*‖g m‖<=C by change ‖m‖^4*‖g.toFun m‖<=C;simpa [nIF0] using hC m).trans (l1 _ _)
  calc
   ‖m‖^4*‖g m‖^2=(‖m‖^4*‖g m‖)*‖g m‖:=by ring
   _ <= max C 0*‖g m‖:=mR R (nN _)
 have A:∀ (h:SW R3 CC),∑ j,∑ k,∫ y,‖(q2 k (q2 j h):C3) y‖^2 = 16*π^4*∫ m:R3,‖m‖^4*‖fourier (h:C3) m‖^2:=λ h=>by
  have B:=v h;have I:∀ j k,Ig (λ m:R3=>(m j)^2*(m k)^2*‖fourier (h:C3) m‖^2) vl:=λ j k=>by
   refine B.mono' ?_ (aA _ λ m=>?_)
   ·rw[<- sFC h]
    exact ((((PiLp.continuous_apply 2 _ j).pow 2).mul ((PiLp.continuous_apply 2 _ k).pow 2)).mul ((fourier h).cn.n.pow 2)).aM
   ·rw[rN (by positivity)]
    have hj:(m j)^2<=‖m‖^2:=by
     have:=PiLp.norm_apply_le m j;rw[rA] at this;nlinarith [sq_abs (m j),aN (m j),nN m]
    have hk:(m k)^2<=‖m‖^2:=by
     have:=PiLp.norm_apply_le m k;rw[rA] at this;nlinarith [sq_abs (m k),aN (m k),nN m]
    exact mR (by nlinarith [sN (m j),sN (m k),sN ‖m‖]) (sN _)
  have h0:∀ j k,∫ y,‖(q2 k (q2 j h):C3) y‖^2 = 16*π^4*∫ m:R3,(m j)^2*(m k)^2*‖fourier (h:C3) m‖^2:=λ j k=>by
   rw[za (q2 k (q2 j h))];have hi:(λ m:R3=>‖fourier (q2 k (q2 j h):C3) m‖^2) = λ m=>16*π^4*((m j)^2*(m k)^2*‖fourier (h:C3) m‖^2):=by ext m;rw[wz,wz];simp only[nM,mul_pow,Complex.norm_ofNat,cNR,Complex.norm_I,rA,aOP Real.pi_pos,mul_one,sq_abs];ring
   rw[hi,iCM]
  simp_rw [h0,<- fM];congr 1;have ht:∀ j,∑ k,∫ m:R3,(m j)^2*(m k)^2*‖fourier (h:C3) m‖^2 = ∫ m:R3,∑ k,(m j)^2*(m k)^2*‖fourier (h:C3) m‖^2:=λ j=>(iF fU λ k _=>I j k).symm;simp_rw [ht];rw[<- iF fU λ j _=>iFS fU λ k _=>I j k];congr 1;ext m;have hd:∑ j,(m j)^2=‖m‖^2:=by rw[EuclideanSpace.norm_sq_eq];simp[rA,sq_abs]
  have hl:∑ j,∑ k,(m j)^2*(m k)^2*‖fourier (h:C3) m‖^2 = (∑ j,(m j)^2)*(∑ k,(m k)^2)*‖fourier (h:C3) m‖^2:=by rw[Finset.sum_mul,Finset.sum_mul];refine fSC rfl λ j _=>?_;rw[fM,Finset.sum_mul]
  rw[hl,hd];ring_nf
 have K:(4*π^2)*∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2 <= (4*π^2)⁻¹*(Λ*N₁)⁻¹^2 *∑ j,∑ k,∫ y,‖(q2 k (q2 j p):C3) y‖^2:=by
  rw[A p];have B:=v p;have R:∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2 <= (Λ*N₁)⁻¹^2*∫ m:R3,‖m‖^4*‖fourier (p:C3) m‖^2:=by
   calc
    ∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2
     <= ∫ m in {m:R3 | Λ*N₁<=‖m‖},(Λ*N₁)⁻¹^2*(‖m‖^4*‖fourier (p:C3) m‖^2):=by
      refine sM (qm p).iO (B.iO.const_mul _)
       (mLe mC cN.ms) λ m hξ=>?_
      have hx:1<=(Λ*N₁)⁻¹^2*‖m‖^2:=by
       have h2:1<=(Λ*N₁)⁻¹*‖m‖:=by rw[one_le_inv_mul₀ (mul_pos hΛ_pos hN₁)];exact hξ
       nlinarith [mul_pow (Λ*N₁)⁻¹ ‖m‖ 2]
      calc
       ‖m‖^2*‖fourier (p:C3) m‖^2
        = 1*(‖m‖^2*‖fourier (p:C3) m‖^2):=(one_mul _).symm
       _<=((Λ*N₁)⁻¹^2*‖m‖^2)*(‖m‖^2*‖fourier (p:C3) m‖^2):=
         mR hx (mN (sN _) (sN _))
       _=(Λ*N₁)⁻¹^2*(‖m‖^4*‖fourier (p:C3) m‖^2):=by ring
    _=(Λ*N₁)⁻¹^2*∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^4*‖fourier (p:C3) m‖^2:=
      iCM _ _
    _<=(Λ*N₁)⁻¹^2*∫ m:R3,‖m‖^4*‖fourier (p:C3) m‖^2:=mL (setIntegral_le_integral B (aA _ λ _=>by positivity)) (sN _)
  have h4:(4*π^2)*(Λ*N₁)⁻¹^2=(4*π^2)⁻¹*(Λ*N₁)⁻¹^2*(16*π^4):=by field_simp [Real.pi_pos.ne'];ring
  calc
   (4*π^2)*∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2
    <= (4*π^2)*((Λ*N₁)⁻¹^2*∫ m:R3,‖m‖^4*‖fourier (p:C3) m‖^2):=
     mL R (by positivity)
   _=((4*π^2)*(Λ*N₁)⁻¹^2)*∫ m:R3,‖m‖^4*‖fourier (p:C3) m‖^2:=by ring
   _=(4*π^2)⁻¹*(Λ*N₁)⁻¹^2*(16*π^4*∫ m:R3,‖m‖^4*‖fourier (p:C3) m‖^2):=by rw[h4];ring
 have z:∫ y,g2 (e:C3) y<=3*E:=(kx t u f).trans hK_hi;have P:(∫ y,‖(e:C3) y‖^6)^(1/3:RR)<=48*E:=by
  have W:∫ x,‖(e:C3) x‖^6 <= 4096*(∑ j,∫ x,‖fderiv RR (e:C3) x (e3 j)‖^2)^3:=OMA.Energy3D.sobolev_L6_le_H1 e;have h9:∫ x,g2 (e:C3) x=∑ j,∫ x,‖fderiv RR (e:C3) x (e3 j)‖^2:=by unfold g2;exact iF fU λ j _=>by simpa [qx] using ((q2 j e).memLp 2 volume).n.integrable_sq
  rw[<- h9] at W;have h6:∫ y,‖(e:C3) y‖^6<=(48*E)^3:=by
   calc
    ∫ y,‖(e:C3) y‖^6
     <= 4096*(∫ x,g2 (e:C3) x)^3:=W
    _<=4096*(3*E)^3:=mL
      (pL (iNn λ _=>qq _ _) z 3) (by norm_num)
    _=(48*E)^3:=by ring
  have hp:=Real.rpow_le_rpow (iNn λ _=>by positivity) h6 (by norm_num:(0:RR)<=1/3);refine hp.trans_eq ?_;rw[<- rC (48*E) 3,<- rRM (by positivity)];norm_num
 have F:∫ y in cB x₁ (2*q),‖(e:C3) y‖^2<=768*q^2*E:=by
  have hH:=zm (g:=(e:C3)) (x₁:=x₁) (r:=2*q) (by positivity) e.cn.aM (sIP e 6 (by norm_num)).iO;have G:∫ y in cB x₁ (2*q),‖(e:C3) y‖^6<=∫ y,‖(e:C3) y‖^6:=setIntegral_le_integral (sIP e 6 (by norm_num)) (aA _ λ _=>by positivity);have hc:=Real.rpow_le_rpow (sIN mB λ _ _=>by positivity) G (by norm_num:(0:RR)<=1/3)
  calc
   ∫ y in cB x₁ (2*q),‖(e:C3) y‖^2
    <= (2*(2*q))^2*(∫ y in cB x₁ (2*q),‖(e:C3) y‖^6)^(1/3:RR):=hH
   _<=(2*(2*q))^2*(48*E):=mL (hc.trans P) (by positivity)
   _=768*q^2*E:=by ring
 have H:∑ j,∑ k,∫ y,‖(q2 k (q2 j e):C3) y‖^2 <= 48*π^2*t^2*E:=by
  rw[A e];have h7:∫ m:R3,‖m‖^4*‖fourier (e:C3) m‖^2 <= 4*t^2*∫ m:R3,‖m‖^2*‖fourier (e:C3) m‖^2:=by
   rw[<- iCM];refine iE (v e) ((qm e).const_mul _) λ m=>?_
   by_cases hle:‖m‖<=2*t
   ·have hs:‖m‖^2<=4*t^2:=by nlinarith [nN m]
    calc
     ‖m‖^4*‖fourier (e:C3) m‖^2
      = ‖m‖^2*(‖m‖^2*‖fourier (e:C3) m‖^2):=by ring
     _<=(4*t^2)*(‖m‖^2*‖fourier (e:C3) m‖^2):=mR hs (by positivity)
   ·push Not at hle
    rw[zA];have h2:2<=‖t⁻¹ • m‖:=by rw[norm_smul,rN (iV u.le),le_inv_mul_iff₀ u];linarith
    rw[wO h2,cO0,zero_mul,nZ,zero_pow two_ne_zero,mul_zero,mul_zero,mul_zero]
  have U:(4*π^2)*∫ m:R3,‖m‖^2*‖fourier (e:C3) m‖^2<=3*E:=by rw[<- qw e];exact z
  calc
   16*π^4*∫ m:R3,‖m‖^4*‖fourier (e:C3) m‖^2
    <= 16*π^4*(4*t^2*∫ m:R3,‖m‖^2*‖fourier (e:C3) m‖^2):=
     mL h7 (by positivity)
   _=16*π^2*t^2*((4*π^2)*∫ m:R3,‖m‖^2*‖fourier (e:C3) m‖^2):=by ring
   _<=16*π^2*t^2*(3*E):=mL U (by positivity)
   _=48*π^2*t^2*E:=by ring
 have D:∑ j,∑ k,∫ y,‖(q2 k (q2 j p):C3) y‖^2 <= 4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E)*(R₁^2*N₁^2):=by
  have S:∀ j k,∫ y,‖(q2 k (q2 j p):C3) y‖^2 <= 4*(C_φ^2/q^4*(768*q^2*E) +C_φ^2/q^2*(∫ y,‖(q2 k e:C3) y‖^2) +C_φ^2/q^2*(∫ y,‖(q2 j e:C3) y‖^2) +∫ y,‖(q2 k (q2 j e):C3) y‖^2):=λ j k=>by
   set V:Set R3:=cB x₁ (2*q);have hu:∀ y:R3,‖(q2 k (q2 j p):C3) y‖^2 <= 4*(V.indicator (λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) y +C_φ^2/q^2*‖(q2 k e:C3) y‖^2 +C_φ^2/q^2*‖(q2 j e:C3) y‖^2 +‖(q2 k (q2 j e):C3) y‖^2):=λ y=>by
    rw[ki x₁ s e j k y];have hq:∀ a b c d:CC,‖a+b+c+d‖^2<=4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2):=λ a b c d=>by
     have p0:‖a+b+c+d‖<=‖a‖+‖b‖+‖c‖+‖d‖:=by
      calc
       ‖a+b+c+d‖<=‖a+b+c‖+‖d‖:=nA _ _
       _<=‖a+b‖+‖c‖+‖d‖:=by linarith [nA (a+b) c]
       _<=‖a‖+‖b‖+‖c‖+‖d‖:=by linarith [nA a b]
     nlinarith [sN (‖a‖-‖b‖),sN (‖a‖-‖c‖),sN (‖a‖-‖d‖),sN (‖b‖-‖c‖),sN (‖b‖-‖d‖),sN (‖c‖-‖d‖),nN (a+b+c+d)]
    refine (hq _ _ _ _).trans (mL ?_ (by norm_num));have p5:‖(pd k (pd j (qE x₁ q)) y:CC)*(e:C3) y‖^2 <= V.indicator (λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) y:=by
     by_cases hyB:y∈V
     ·rw[s1 hyB,nM,cNR,rA,mul_pow,kK,aM,abs_pow,abs_inv,aOP s,mul_pow,sq_abs]
      have Q:(pd k (pd j qI) (q⁻¹ • (y-x₁)))^2<=C_φ^2:=by rw[<- sq_abs];exact pL (aN _) (hCφ j k (q⁻¹ • (y-x₁))).2 2
      have J:(q⁻¹^2)^2*C_φ^2=C_φ^2/q^4:=by field_simp [s.ne']
      rw[<- J];exact mR (mL Q (by positivity)) (sN _)
     ·rw[s0 hyB]
      have Z:pd k (pd j (qE x₁ q)) y=0:=by
       have hv:2*q<‖y-x₁‖:=by simp only[V,mmC,dist_eq_norm,not_le] at hyB;exact hyB
       have hz:qE x₁ q =ᶠ[𝓝 y] λ _=>(0:RR):=by
        have h3:IsOpen {w:R3 | 2*q<‖w-x₁‖}:=isOpen_lt cC (c0.sub cC).n;filter_upwards [h3.mem_nhds hv] with w hw;unfold qE;exact wO (by rw[norm_smul,rN (iV s.le),le_inv_mul_iff₀ s];linarith)
       have hm:pd j (qE x₁ q) =ᶠ[𝓝 y] λ _=>(0:RR):=by filter_upwards [hz.eventuallyEq_nhds] with w hw;change fderiv ℝ (qE x₁ q) w (e3 j)=0;rw[hw.fderiv_eq];simp
       change fderiv ℝ (pd j (qE x₁ q)) y (e3 k)=0;rw[hm.fderiv_eq];simp
      rw[Z,cO0,zero_mul,nZ,zero_pow two_ne_zero]
    have p4:‖(pd j (qE x₁ q) y:CC)*(q2 k e:C3) y‖^2 <= C_φ^2/q^2*‖(q2 k e:C3) y‖^2:=by
     rw[nM,cNR,rA,mul_pow,zS,aM,abs_inv,aOP s,mul_pow,sq_abs];have Q:(pd j qI (q⁻¹ • (y-x₁)))^2<=C_φ^2:=by rw[<- sq_abs];exact pL (aN _) (hCφ j 0 _).1 2
     have J:q⁻¹^2*C_φ^2=C_φ^2/q^2:=by field_simp [s.ne']
     rw[<- J];exact mR (mL Q (sN _)) (sN _)
    have p3:‖(pd k (qE x₁ q) y:CC)*(q2 j e:C3) y‖^2 <= C_φ^2/q^2*‖(q2 j e:C3) y‖^2:=by
     rw[nM,cNR,rA,mul_pow,zS,aM,abs_inv,aOP s,mul_pow,sq_abs];have Q:(pd k qI (q⁻¹ • (y-x₁)))^2<=C_φ^2:=by rw[<- sq_abs];exact pL (aN _) (hCφ k 0 _).1 2
     have J:q⁻¹^2*C_φ^2=C_φ^2/q^2:=by field_simp [s.ne']
     rw[<- J];exact mR (mL Q (sN _)) (sN _)
    have p2:‖(qE x₁ q y:CC)*(q2 k (q2 j e):C3) y‖^2 <= ‖(q2 k (q2 j e):C3) y‖^2:=by
     rw[nM,cNR];unfold qE;rw[rN (wc _),mul_pow];have R:qI (q⁻¹ • (y-x₁))^2<=1:=by
      have ha:=wc (q⁻¹ • (y-x₁));have hb:=wd (q⁻¹ • (y-x₁));nlinarith
     exact mL1L (sN _) R
    linarith
   have hh:Ig (V.indicator λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) vl:=((sIP e 2 (by norm_num)).const_mul _).indicator mB;have hg:Ig (λ y:R3=>C_φ^2/q^2*‖(q2 k e:C3) y‖^2) vl:=(sIP (q2 k e) 2 (by norm_num)).const_mul _;have hf:Ig (λ y:R3=>C_φ^2/q^2*‖(q2 j e:C3) y‖^2) vl:=(sIP (q2 j e) 2 (by norm_num)).const_mul _;have he:Ig (λ y:R3=>‖(q2 k (q2 j e):C3) y‖^2) vl:=sIP (q2 k (q2 j e)) 2 (by norm_num);have X:Ig (λ y:R3=>V.indicator (λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) y +C_φ^2/q^2*‖(q2 k e:C3) y‖^2) vl:=hh.add hg;have N:Ig (λ y:R3=>V.indicator (λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) y +C_φ^2/q^2*‖(q2 k e:C3) y‖^2 +C_φ^2/q^2*‖(q2 j e:C3) y‖^2) vl:=X.add hf;have M:Ig (λ y:R3=>4*(V.indicator (λ w=>C_φ^2/q^4*‖(e:C3) w‖^2) y +C_φ^2/q^2*‖(q2 k e:C3) y‖^2 +C_φ^2/q^2*‖(q2 j e:C3) y‖^2 +‖(q2 k (q2 j e):C3) y‖^2)) vl:=(N.add he).const_mul 4;have G:=iE (sIP (q2 k (q2 j p)) 2 (by norm_num)) M hu;rw[iCM,iA N he,iA X hf,iA hh hg,integral_indicator mB,iCM,iCM,iCM] at G;refine G.trans (mL ?_ (by norm_num));have hr:C_φ^2/q^4*∫ y in V,‖(e:C3) y‖^2<=C_φ^2/q^4*(768*q^2*E):=mL F (by positivity);linarith
  have L:∑ j,∫ y,‖(q2 j e:C3) y‖^2<=3*E:=by
   have J:∑ j,∫ y,‖(q2 j e:C3) y‖^2=∫ y,g2 (e:C3) y:=by
    unfold g2;exact (iF fU λ j _=>
     by simpa [qx] using ((q2 j e).memLp 2 volume).n.integrable_sq).symm
   rw[J];exact z
  calc
   ∑ j,∑ k,∫ y,‖(q2 k (q2 j p):C3) y‖^2
    <= ∑ j,∑ k,4*(C_φ^2/q^4*(768*q^2*E) +
      C_φ^2/q^2*(∫ y,‖(q2 k e:C3) y‖^2) +
      C_φ^2/q^2*(∫ y,‖(q2 j e:C3) y‖^2) +
      ∫ y,‖(q2 k (q2 j e):C3) y‖^2):=
     fL λ j _=>fL λ k _=>S j k
   _=4*(9*(C_φ^2/q^4*(768*q^2*E)) +
      6*(C_φ^2/q^2)*(∑ j,∫ y,‖(q2 j e:C3) y‖^2) +
      ∑ j,∑ k,∫ y,‖(q2 k (q2 j e):C3) y‖^2):=by
     simp only[fA,<- fM,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul]
     ring
   _<=4*(9*(C_φ^2/q^2*(768*E)) +
      6*(C_φ^2/q^2)*(3*E)+48*π^2*t^2*E):=by
     refine mL ?_ (by norm_num)
     have R:C_φ^2/q^4*(768*q^2*E)=C_φ^2/q^2*(768*E):=by field_simp [s.ne']
     rw[R]
     have h2:=mL L (by positivity:0<=6*(C_φ^2/q^2))
     linarith [H]
   _<=4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E)*(R₁^2*N₁^2):=by
     have T:(q^2)⁻¹<=R₁^2*N₁^2:=by
      have R:(q^2)⁻¹=N₁^2/R₁^2:=by dsimp only [q];field_simp [hR₁_pos.ne',hN₁.ne']
      rw[R,div_le_iff₀ (pP hR₁_pos 2)]
      have p6:1<=R₁^4:=one_le_pow₀ hR₁
      nlinarith [sN N₁]
     have h5:t^2=R₁^2*N₁^2:=by dsimp only [t];ring
     rw[h5]
     have R:C_φ^2/q^2*E<=C_φ^2*(R₁^2*N₁^2)*E:=
      mR (by rw[div_eq_mul_inv];exact mL T (sN _)) hE.le
     have ho:9*(C_φ^2/q^2*(768*E))+6*(C_φ^2/q^2)*(3*E) =
       (9*768+18)*(C_φ^2/q^2*E):=by ring
     have hn:4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E)*(R₁^2*N₁^2) =
       4*((9*768+54)*(C_φ^2*(R₁^2*N₁^2)*E)+48*π^2*(R₁^2*N₁^2)*E):=by ring
     rw[ho,hn]
     have h8:0<=C_φ^2*(R₁^2*N₁^2)*E:=(by positivity);linarith
 calc
  (4*π^2)*∫ m in {m:R3 | Λ*N₁<=‖m‖},‖m‖^2*‖fourier (p:C3) m‖^2
   <= (4*π^2)⁻¹*(Λ*N₁)⁻¹^2 *
     (4*(9*768*C_φ^2*E+18*C_φ^2*3*E+48*π^2*E)*(R₁^2*N₁^2)):=
    K.trans (mL D (by positivity))
  _=Y*R₁^2/Λ^2:=by dsimp only [Y];field_simp [hΛ_pos.ne',hN₁.ne',Real.pi_pos.ne']
  _<=c_E/16:=by
    rw[div_le_div_iff₀ (pP hΛ_pos 2) (by norm_num:(0:ℝ)<16)]
    have p1:=(div_le_iff₀ hcE_pos).mp hΛ_sq
    linarith
set_option maxHeartbeats 600000 in
lemma vB {E:RR} (hE:0 < E) (R:RR->RR) (hR:∀ η > (0:RR),1<=R η):∃ η₁ > (0:RR),∃ c_6 > (0:RR),η₁<=min 1 (min 1 ((4/5)*E/700)/8) /\ ∀ (f:SW R3 CC),(4/5)*E<=energy (f:C3)->energy (f:C3)<=(6/5)*E -> ∀ (x₁:R3) (N₁:RR),0 < N₁ -> (∫ y in {y:R3 | R η₁/N₁<=‖y-x₁‖},((1/2)*g2 (f:C3) y+(1/6)*‖(f:C3) y‖^6)<=η₁) -> (∫ ξ in {ξ:R3 | ‖ξ‖<=N₁/R η₁\/R η₁*N₁<=‖ξ‖},‖ξ‖^2*‖fourier (f:C3) ξ‖^2<=η₁) -> c_6<=∫ y in {y:R3 | ‖y-x₁‖<=2*(R η₁/N₁)},‖(f:C3) y‖^6:=by
 obtain ⟨h,p6,hu⟩:=va;set s:RR:=min 1 ((4/5)*E/700);have M:0 < s:=lt_min one_pos (by positivity);set G:RR:=16*π^2+12*h^2;have D:0 < G:=by positivity
 set η₁:RR:=min 1 (min (s/8) (s/(4*G)));have t:0<η₁:=lt_min one_pos (lt_min (by positivity) (by positivity));have A:η₁<=min 1 (s/8):=le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _));have Q:G*η₁<=s/4:=by
  have h1:η₁<=s/(4*G):=(min_le_right _ _).trans (min_le_right _ _);have h2:=mL h1 D.le;refine h2.trans_eq ?_;field_simp [D.ne']
 set p:RR:=R η₁;have V:1<=p:=hR η₁ t;have u:0<p:=lT one_pos V;set P:RR:=(4*π^2)⁻¹*(4*(9*768*h^2*E+18*h^2*3*E+48*π^2*E));have p7:0 < P:=by positivity
 set z:RR:=√(16*P*p^2/s)+1;have h7:0<z:=by positivity
 have hl:16*P*p^2/s<=z^2:=by
  have p9:0<=√(16*P*p^2/s):=rSqN _;have pe:=rS (show 0<=16*P*p^2/s by positivity);nlinarith
 set c_6:RR:=(s/(256*π^2*z^2*p^2))^3;have hh:0 < c_6:=pP (div_pos M (by positivity)) 3;refine ⟨η₁,t,c_6,hh,A,λ f hElo hEhi x₁ N₁ hN₁ hSp hFr=>?_⟩;set q:RR:=p/N₁;have m:0<q:=div_pos u hN₁;obtain ⟨p4,p5⟩:=zc hE f hElo hEhi;set Z:SW R3 CC:=vG x₁ q m;set d:SW R3 CC:=w2 Z f;have h5:s-2*η₁<=∫ y,g2 (d:C3) y:=by
  set B:Set R3:={y:R3 | ‖y-x₁‖<q};set v:Set R3:={y:R3 | q<=‖y-x₁‖};have W:MsS B:=mT (c0.sub cC).n.ms mC;have hi:MsS v:=mLe mC (c0.sub cC).n.ms;have J:Bᶜ=v:=by ext y;simp[B,v]
  have I:(∫ y in B,g2 (f:C3) y)+(∫ y in v,g2 (f:C3) y) = ∫ y,g2 (f:C3) y:=by rw[<- J];exact integral_add_compl W (qp f)
  have h9:∫ y in v,g2 (f:C3) y<=2*η₁:=by
   have h1:(1/2:RR)*∫ y in v,g2 (f:C3) y <= ∫ y in v,((1/2)*g2 (f:C3) y+(1/6)*‖(f:C3) y‖^6):=by rw[<- iCM];exact sM ((qp f).iO.const_mul _) (((qp f).iO.const_mul _).add ((sIP f 6 (by norm_num)).iO.const_mul _)) hi λ y _=>by linarith [pN (nN ((f:C3) y)) 6]
   linarith [h1.trans hSp]
  have hp:EqOn (g2 (d:C3)) (g2 (f:C3)) B:=λ y hy=>by
   have ph:(d:C3) =ᶠ[𝓝 y] (f:C3):=by
    have p1:IsOpen B:=isOpen_lt (c0.sub cC).n cC;filter_upwards [p1.mem_nhds hy] with w hw;rw[qR,zD];have hd:‖q⁻¹ • (w-x₁)‖<=1:=by rw[norm_smul,rN (iV m.le),inv_mul_le_iff₀ m,mul_one];exact hw.le
    unfold qE;rw[zz hd,Complex.ofReal_one,one_mul]
   unfold g2;refine fSC rfl λ j _=>by rw[ph.fderiv_eq]
  have pb:∫ y in B,g2 (f:C3) y<=∫ y,g2 (d:C3) y:=by rw[<- sICF W hp];exact setIntegral_le_integral (qp d) (oF λ _=>qq _ _)
  linarith [p4,I,h9,pb]
 set e:RR:=p*N₁;have k:0 < e:=mul_pos u hN₁;set hv:SW R3 CC:=qD e k f;set a:SW R3 CC:=qA e k f;set c:SW R3 CC:=w2 Z hv;set b:SW R3 CC:=w2 Z a;have h6:d=c+b:=by refine SchwartzMap.ext λ y=>?_;change (w2 Z f:R3->ℂ) y=(w2 Z hv:R3->ℂ) y+(w2 Z a:R3->ℂ) y;rw[qR,qR,qR,<- mul_add,wV]
 have L:∫ y,g2 (a:C3) y<=4*π^2*η₁:=by
  unfold g2;rw[qw a];refine mL ?_ (by positivity);set F:Set R3:={ξ:R3 | ‖ξ‖<=N₁/p\/p*N₁<=‖ξ‖};have X:MsS F:=(mLe cN.ms mC).union (mLe mC cN.ms);have hc:∫ ξ:R3,‖ξ‖^2*‖fourier (a:C3) ξ‖^2 <= ∫ ξ in F,‖ξ‖^2*‖fourier (f:C3) ξ‖^2:=by
   have T:∀ ξ∉F,‖ξ‖^2*‖fourier (a:C3) ξ‖^2=0:=λ ξ hξ=>by
    have pf:‖ξ‖ < e:=by simp only[F,mem_setOf_eq,not_or,not_le] at hξ;exact hξ.2
    rw[OMA.KV_FLIM_H3.fourier_P_gtS];have h1:‖e⁻¹ • ξ‖<=1:=by rw[norm_smul,rN (iV k.le),inv_mul_le_iff₀ k,mul_one];exact pf.le
    rw[zz h1,sub_self,cO0,zero_mul,nZ,zero_pow two_ne_zero,mul_zero]
   have hf:∫ ξ:R3,‖ξ‖^2*‖fourier (a:C3) ξ‖^2 = ∫ ξ in F,‖ξ‖^2*‖fourier (a:C3) ξ‖^2:=by rw[<- integral_add_compl X (qm a)];have hz:∫ ξ in Fᶜ,‖ξ‖^2*‖fourier (a:C3) ξ‖^2=0:=setIntegral_eq_zero_of_forall_eq_zero λ ξ hξ=>T ξ hξ;rw[hz,add_zero]
   rw[hf];refine sM (qm a).iO (qm f).iO X λ ξ _=>?_;rw[OMA.KV_FLIM_H3.fourier_P_gtS,nM,cNR,rN (sub_nonneg.mpr (wd _)),mul_pow];have pi:(1-qI (e⁻¹ • ξ))^2<=1:=by
    have ha:=wc (e⁻¹ • ξ);have hb:=wd (e⁻¹ • ξ);nlinarith
   exact mL (mL1L (sN _) pi) (sN _)
  exact hc.trans hFr
 have ho:∫ y,‖(a:C3) y‖^2<=e⁻¹^2*η₁:=by
  rw[za a];have he:Ig (λ ξ:R3=>‖fourier (a:C3) ξ‖^2) vl:=by simpa [sFC] using ((fourier a).memLp 2 volume).n.integrable_sq
  have hn:∫ ξ:R3,‖fourier (a:C3) ξ‖^2 <= e⁻¹^2*∫ ξ:R3,‖ξ‖^2*‖fourier (a:C3) ξ‖^2:=by
   rw[<- iCM];refine iE he ((qm a).const_mul _) λ ξ=>?_
   by_cases hle:‖ξ‖<=e
   ·rw[OMA.KV_FLIM_H3.fourier_P_gtS]
    have h1:‖e⁻¹ • ξ‖<=1:=by rw[norm_smul,rN (iV k.le),inv_mul_le_iff₀ k,mul_one];exact hle
    rw[zz h1,sub_self,cO0,zero_mul,nZ,zero_pow two_ne_zero];positivity
   ·push Not at hle
    have h1:1<=e⁻¹^2*‖ξ‖^2:=by
     have:1<=(e⁻¹*‖ξ‖)^2:=by
      have pb:1<=e⁻¹*‖ξ‖:=by rw[one_le_inv_mul₀ k];exact hle.le
      nlinarith
     linarith [mul_pow e⁻¹ ‖ξ‖ 2]
    nlinarith [sN ‖fourier (a:C3) ξ‖]
  have pg:∫ ξ:R3,‖ξ‖^2*‖fourier (a:C3) ξ‖^2<=η₁:=by
   have hg:(4*π^2)*∫ ξ:R3,‖ξ‖^2*‖fourier (a:C3) ξ‖^2 = ∫ y,g2 (a:C3) y:=(qw a).symm;have pj:(0:RR)<4*π^2:=(by positivity);nlinarith [L,hg]
  exact hn.trans (mL pg (sN _))
 have H:∫ y,g2 (b:C3) y<=(G/2)*η₁:=by
  have hx:∀ y:R3,g2 (b:C3) y <= 6*(h/q)^2*‖(a:C3) y‖^2+2*g2 (a:C3) y:=λ y=>by
   unfold g2;have hj:∀ j,‖fderiv RR (b:C3) y (e3 j)‖^2 <= 2*(h/q)^2*‖(a:C3) y‖^2+2*‖fderiv RR (a:C3) y (e3 j)‖^2:=λ j=>by
    rw[v6 x₁ m a j y];have p8:=nA ((pd j (qE x₁ q) y:CC)*(a:C3) y) ((qE x₁ q y:CC)*fderiv RR (a:C3) y (e3 j));have pl:‖(pd j (qE x₁ q) y:CC)*(a:C3) y‖<=(h/q)*‖(a:C3) y‖:=by rw[nM,cNR,rA,zS,aM,abs_inv,aOP m,div_eq_inv_mul];exact mR (mL (hu j 0 _).1 (iV m.le)) (nN _)
    have pm:‖(qE x₁ q y:CC)*fderiv RR (a:C3) y (e3 j)‖<=‖fderiv RR (a:C3) y (e3 j)‖:=by rw[nM,cNR];unfold qE;rw[rN (wc _)];exact mL1L (nN _) (wd _)
    nlinarith [sN ((h/q)*‖(a:C3) y‖-‖fderiv RR (a:C3) y (e3 j)‖),nN (fderiv RR (a:C3) y (e3 j)),nN ((a:C3) y),nN ((pd j (qE x₁ q) y:CC)*(a:C3) y+(qE x₁ q y:CC)*fderiv RR (a:C3) y (e3 j))]
   calc
    ∑ j,‖fderiv RR (b:C3) y (e3 j)‖^2
     <= ∑ j,(2*(h/q)^2*‖(a:C3) y‖^2+2*‖fderiv RR (a:C3) y (e3 j)‖^2):=
      fL λ j _=>hj j
    _=6*(h/q)^2*‖(a:C3) y‖^2+2*∑ j,‖fderiv RR (a:C3) y (e3 j)‖^2:=by rw[fA,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul,<- fM];ring
  have h3:Ig (λ y:R3=>6*(h/q)^2*‖(a:C3) y‖^2+2*g2 (a:C3) y) vl:=((sIP a 2 (by norm_num)).const_mul _).add ((qp a).const_mul _);have K:=iE (qp b) h3 hx;rw[iA ((sIP a 2 (by norm_num)).const_mul _) ((qp a).const_mul _),iCM,iCM] at K;have p0:(h/q)^2*e⁻¹^2<=h^2:=by
   have hg:(h/q)^2*e⁻¹^2=h^2*(p^4)⁻¹:=by dsimp only [q,e];field_simp [u.ne',hN₁.ne']
   rw[hg];have h1:(p^4)⁻¹<=1:=inv_le_one_of_one_le₀ (one_le_pow₀ V);nlinarith [sN h]
  have hm:6*(h/q)^2*∫ y,‖(a:C3) y‖^2<=6*h^2*η₁:=by
   calc
    6*(h/q)^2*∫ y,‖(a:C3) y‖^2
     <= 6*(h/q)^2*(e⁻¹^2*η₁):=mL ho (by positivity)
    _=6*((h/q)^2*e⁻¹^2)*η₁:=by ring
    _<=6*h^2*η₁:=mR (mL p0 (by norm_num)) t.le
  dsimp only [G];linarith [K,hm,L]
 have C:(4*π^2)*∫ ξ in {ξ:R3 | z*N₁<=‖ξ‖},‖ξ‖^2*‖fourier (c:C3) ξ‖^2 <= s/16:=k9 hE p6 V hN₁ h7 M hu hl f p5 x₁;have U:s/4<=(4*π^2)*∫ ξ in {ξ:R3 | ‖ξ‖<z*N₁},‖ξ‖^2*‖fourier (d:C3) ξ‖^2:=by
  set Y:Set R3:={ξ:R3 | ‖ξ‖<z*N₁};set x:Set R3:={ξ:R3 | z*N₁<=‖ξ‖};have hr:MsS Y:=mT cN.ms mC;have hs:MsS x:=mLe mC cN.ms;have J:Yᶜ=x:=by ext ξ;simp[Y,x]
  have I:(4*π^2)*(∫ ξ in Y,‖ξ‖^2*‖fourier (d:C3) ξ‖^2) +(4*π^2)*(∫ ξ in x,‖ξ‖^2*‖fourier (d:C3) ξ‖^2) = ∫ y,g2 (d:C3) y:=by rw[<- mul_add,<- J,integral_add_compl hr (qm d)];exact (qw d).symm
  have S:(4*π^2)*∫ ξ in x,‖ξ‖^2*‖fourier (d:C3) ξ‖^2 <= 2*((4*π^2)*∫ ξ in x,‖ξ‖^2*‖fourier (c:C3) ξ‖^2) +2*∫ y,g2 (b:C3) y:=by
   have h4:(4*π^2)*∫ ξ in x,‖ξ‖^2*‖fourier (b:C3) ξ‖^2 <= ∫ y,g2 (b:C3) y:=by unfold g2;rw[qw b];exact mL (setIntegral_le_integral (qm b) (aA _ λ _=>by positivity)) (by positivity)
   have hq:∀ ξ:R3,fourier (d:C3) ξ=fourier (c:C3) ξ+fourier (b:C3) ξ:=λ ξ=>by rw[h6,<- sFC,<- sFC,<- sFC];change (SchwartzMap.fourierTransformCLM ℂ (c+b)) ξ=_;rw[map_add];rfl
   have hx:∀ ξ:R3,‖ξ‖^2*‖fourier (d:C3) ξ‖^2 <= 2*(‖ξ‖^2*‖fourier (c:C3) ξ‖^2)+2*(‖ξ‖^2*‖fourier (b:C3) ξ‖^2):=λ ξ=>by
    rw[hq ξ];have p8:=nA (fourier (c:C3) ξ) (fourier (b:C3) ξ);have pe:‖fourier (c:C3) ξ+fourier (b:C3) ξ‖^2 <= 2*‖fourier (c:C3) ξ‖^2+2*‖fourier (b:C3) ξ‖^2:=by nlinarith [sN (‖fourier (c:C3) ξ‖-‖fourier (b:C3) ξ‖),nN (fourier (c:C3) ξ+fourier (b:C3) ξ)]
    nlinarith [sN ‖ξ‖]
   have ht:=sM (qm d).iO (show I0 (λ ξ=>2*(‖ξ‖^2*‖fourier (c:C3) ξ‖^2)+2*(‖ξ‖^2*‖fourier (b:C3) ξ‖^2)) x vl from ((qm c).iO.const_mul 2).add ((qm b).iO.const_mul 2)) hs λ ξ _=>hx ξ;rw[iA ((qm c).integrableOn.const_mul 2) ((qm b).iO.const_mul 2),iCM,iCM] at ht;nlinarith [mL ht (by positivity:(0:RR)<=4*π^2),h4]
  have hk:2*η₁<=s/4:=by linarith [A.trans (min_le_right _ _)]
  linarith [h5,I,S,C,H,Q,hk]
 have N:s/4<=4*π^2*(z*N₁)^2*∫ y in cB x₁ (2*q),‖(f:C3) y‖^2:=by
  have h1:∫ ξ in {ξ:R3 | ‖ξ‖<z*N₁},‖ξ‖^2*‖fourier (d:C3) ξ‖^2 <= (z*N₁)^2*∫ ξ:R3,‖fourier (d:C3) ξ‖^2:=by
   have pc:Ig (λ ξ:R3=>‖fourier (d:C3) ξ‖^2) vl:=by simpa [sFC] using ((fourier d).memLp 2 volume).n.integrable_sq
   calc
    ∫ ξ in {ξ:R3 | ‖ξ‖<z*N₁},‖ξ‖^2*‖fourier (d:C3) ξ‖^2
     <= ∫ ξ in {ξ:R3 | ‖ξ‖<z*N₁},(z*N₁)^2*‖fourier (d:C3) ξ‖^2:=by
      refine sM (qm d).iO (pc.iO.const_mul _)
       (mT cN.ms mC) λ ξ hξ=>?_
      exact mR (pL (nN _) hξ.le 2) (sN _)
    _=(z*N₁)^2*∫ ξ in {ξ:R3 | ‖ξ‖<z*N₁},‖fourier (d:C3) ξ‖^2:=iCM _ _
    _<=(z*N₁)^2*∫ ξ:R3,‖fourier (d:C3) ξ‖^2:=
      mL (setIntegral_le_integral pc (aA _ λ _=>sN _)) (sN _)
  have h2:∫ y,‖(d:C3) y‖^2<=∫ y in cB x₁ (2*q),‖(f:C3) y‖^2:=by
   have T:∀ y∉cB x₁ (2*q),‖(d:C3) y‖^2=0:=λ y hy=>by
    have pk:2*q<‖y-x₁‖:=by simpa [mmC,dist_eq_norm] using hy
    rw[qR,zD];unfold qE;rw[wO (by rw[norm_smul,rN (iV m.le),le_inv_mul_iff₀ m];linarith),cO0,zero_mul,nZ,zero_pow two_ne_zero]
   have hg:∫ y,‖(d:C3) y‖^2=∫ y in cB x₁ (2*q),‖(d:C3) y‖^2:=by rw[<- integral_add_compl mB (sIP d 2 (by norm_num))];have hz:∫ y in (cB x₁ (2*q))ᶜ,‖(d:C3) y‖^2=0:=setIntegral_eq_zero_of_forall_eq_zero λ y hy=>T y hy;rw[hz,add_zero]
   rw[hg];refine sM (sIP d 2 (by norm_num)).iO (sIP f 2 (by norm_num)).iO mB λ y _=>?_;rw[qR,zD,nM,cNR];unfold qE;rw[rN (wc _),mul_pow];have hd:qI (q⁻¹ • (y-x₁))^2<=1:=by
    have ha:=wc (q⁻¹ • (y-x₁));have hb:=wd (q⁻¹ • (y-x₁));nlinarith
   exact mL1L (sN _) hd
  rw[<- za d] at h1
  calc
   s/4<=(4*π^2)*((z*N₁)^2*∫ y,‖(d:C3) y‖^2):=
     U.trans (mL h1 (by positivity))
   _=4*π^2*(z*N₁)^2*∫ y,‖(d:C3) y‖^2:=by ring
   _<=4*π^2*(z*N₁)^2*∫ y in cB x₁ (2*q),‖(f:C3) y‖^2:=
     mL h2 (by positivity)
 have hH:=zm (g:=(f:C3)) (x₁:=x₁) (r:=2*q) (by positivity) f.cn.aM (sIP f 6 (by norm_num)).iO;have h8:cB x₁ (2*q)={y:R3 | ‖y-x₁‖<=2*(R η₁/N₁)}:=by ext y;simp[mmC,dist_eq_norm,q,p]
 rw[h8] at N hH;have p3:4*π^2*(z*N₁)^2*(2*(2*q))^2=64*π^2*z^2*p^2:=by dsimp only [q];field_simp [hN₁.ne'];ring
 have h0:s/(256*π^2*z^2*p^2) <= (∫ y in {y:R3 | ‖y-x₁‖<=2*(R η₁/N₁)},‖(f:C3) y‖^6)^(1/3:RR):=by rw[div_le_iff₀ (by positivity:(0:ℝ)<256*π^2*z^2*p^2)];have pa:=N.trans (mL hH (by positivity));rw[<- mul_assoc,p3] at pa;linarith
 have p2:=pL (by positivity) h0 3;refine p2.trans_eq ?_;have p9:0<=∫ y in {y:R3 | ‖y-x₁‖<=2*(R η₁/N₁)},‖(f:C3) y‖^6:=sIN (mLe (c0.sub cC).n.ms mC) λ _ _=>by positivity
 rw[<- rC _ 3,<- rRM p9];norm_num;rfl
lemma vJ {E M Rm h8 η hi h9 hc:RR} (hE:0 < E) (hM:0 < M) (hr:0 < Rm) (hj:1<=h9) (hk:0 < hc) (hd:h8<=min 1 (min 1 ((4/5)*E/700)/8)) (hg:0<η) (he:η<=min 1 h8) (hq:12*(h9/hc)<=Rm) (f:SW R3 CC) (hn:(4/5)*E<=energy (f:C3)) (ho:energy (f:C3)<=(6/5)*E) (h7 h6:R3) (hp:∫ y in {y:R3 | h9/hc<=‖y-h7‖},((1/2)*g2 (f:C3) y+(1/6)*‖(f:C3) y‖^6)<=h8) (hh:hi<=∫ y in {y:R3 | ‖y-h7‖<=2*(h9/hc)},‖(f:C3) y‖^6) (hf:(∫ x,g2 (λ y=>(f:C3) y-(qA M hM f:C3) y) x) +M^2*(∫ x,‖(qA M hM f:C3) x‖^2) +(∫ x in {x:R3 | Rm/2<‖x-h6‖},g2 (qA M hM f:C3) x)<=η^2) (hl:32*4096*η^6<=hi/2):hi/64<=∫ y in {y:R3 | ‖y-h6‖<=(3/4)*Rm},‖(qA M hM f:C3) y‖^6:=by
 set N:RR:=min 1 ((4/5)*E/700);set H:RR:=h9/hc;have P:0 < H:=div_pos (lT one_pos hj) hk;obtain ⟨Y,_⟩:=zc hE f hn ho;have e:η<=h8:=he.trans (min_le_right _ _);have r:η<=1:=he.trans (min_le_left _ _);have t:η^2<=h8:=by
  calc
   η^2=η*η:=sq η
   _<=1*h8:=mul_le_mul r e hg.le zero_le_one
   _=h8:=one_mul _
 have J:‖h7-h6‖<=Rm/2+H:=by
  by_contra hgt;push Not at hgt
  set c:Set R3:={y:R3 | ‖y-h7‖ < H};set d:Set R3:={y:R3 | H<=‖y-h7‖};have p:MsS c:=mT (c0.sub cC).n.ms mC;have w:MsS d:=mLe mC (c0.sub cC).n.ms;have R:c ⊆ {y:R3 | Rm/2<‖y-h6‖}:=λ y hy=>by
   have g:‖h7-h6‖<=‖h7-y‖+‖y-h6‖:=by simpa only [sub_add_sub_cancel] using nA (h7-y) (y-h6)
   rw[norm_sub_rev h7 y] at g;show Rm/2<‖y-h6‖;linarith [g,hgt,show ‖y-h7‖ < H from hy]
  have D:cᶜ=d:=by ext y;simp[c,d]
  have W:(∫ y in c,g2 (f:C3) y)+(∫ y in d,g2 (f:C3) y) = ∫ y,g2 (f:C3) y:=by rw[<- D];exact integral_add_compl p (qp f)
  have U:∫ y in d,g2 (f:C3) y<=2*h8:=by
   have L:(1/2:RR)*∫ y in d,g2 (f:C3) y <= ∫ y in d,((1/2)*g2 (f:C3) y+(1/6)*‖(f:C3) y‖^6):=by rw[<- iCM];exact sM ((qp f).iO.const_mul _) (((qp f).iO.const_mul _).add ((sIP f 6 (by norm_num)).iO.const_mul _)) w λ y _=>by linarith [pN (nN ((f:C3) y)) 6]
   have hSp':∫ y in d,((1/2)*g2 (f:C3) y+(1/6)*‖(f:C3) y‖^6)<=h8:=hp;linarith [L.trans hSp']
  have B:N-2*h8<=∫ y in c,g2 (f:C3) y:=(by linarith);have q:(f:C3)=λ y=>(qD M hM f:C3) y+(qA M hM f:C3) y:=by ext y;exact (wV hM f y).symm
  have h:(qD M hM f:C3)=λ y=>(f:C3) y-(qA M hM f:C3) y:=by ext y;exact eq_sub_of_add_eq (wV hM f y)
  have C:∫ y in c,g2 (f:C3) y<=2*η^2:=by
   have X:∀ y:R3,g2 (f:C3) y<=2*g2 (qD M hM f:C3) y+2*g2 (qA M hM f:C3) y:=λ y=>by rw[q];exact kW (qD M hM f) (qA M hM f) y
   have L:∫ y in c,g2 (f:C3) y <= 2*(∫ y in c,g2 (qD M hM f:C3) y)+2*(∫ y in c,g2 (qA M hM f:C3) y):=by
    have hm:=sM (qp f).iO (show I0 (λ y=>2*g2 (qD M hM f:C3) y+2*g2 (qA M hM f:C3) y) c vl from ((qp (qD M hM f)).iO.const_mul 2).add ((qp (qA M hM f)).iO.const_mul 2)) p λ y _=>X y;rw[iA ((qp (qD M hM f)).integrableOn.const_mul 2) ((qp (qA M hM f)).iO.const_mul 2),iCM,iCM] at hm;exact hm
   have Z:∫ y in c,g2 (qD M hM f:C3) y<=∫ y,g2 (qD M hM f:C3) y:=setIntegral_le_integral (qp _) (aA _ λ _=>qq _ _);have h2':∫ y,g2 (qD M hM f:C3) y=∫ x,g2 (λ y=>(f:C3) y-(qA M hM f:C3) y) x:=by rw[h]
   have h3:∫ y in c,g2 (qA M hM f:C3) y <= ∫ y in {y:R3 | Rm/2<‖y-h6‖},g2 (qA M hM f:C3) y:=setIntegral_mono_set (qp _).iO (aA _ λ _=>qq _ _) R.eventuallyLE;have F:0<=M^2*∫ x,‖(qA M hM f:C3) x‖^2:=mN (sN _) (iNn λ _=>sN _);linarith [L,Z,h2',h3,F,hf]
  have z:h8<=N/8:=hd.trans (min_le_right _ _);have v:0 < N:=lt_min one_pos (by positivity);linarith [B,C,t,z,v]
 have h12':12*H<=Rm:=hq;have m:{y:R3 | ‖y-h7‖<=2*H} ⊆ {y:R3 | ‖y-h6‖<=(3/4)*Rm}:=λ y hy=>by
  have g:‖y-h6‖<=‖y-h7‖+‖h7-h6‖:=by simpa only [sub_add_sub_cancel] using nA (y-h7) (h7-h6)
  have L:‖y-h7‖<=2*H:=hy;show ‖y-h6‖<=(3/4)*Rm;linarith [g,L,J,h12']
 have G:hi<=∫ y in {y:R3 | ‖y-h6‖<=(3/4)*Rm},‖(f:C3) y‖^6:=hh.trans (setIntegral_mono_set (sIP f 6 (by norm_num)).iO (aA _ λ _=>by positivity) m.eventuallyLE);have S:∀ y:R3,‖(f:C3) y‖^6 <= 32*‖(qA M hM f:C3) y‖^6+32*‖(qD M hM f:C3) y‖^6:=λ y=>by
  have g:‖(f:C3) y‖<=‖(qA M hM f:C3) y‖+‖(qD M hM f:C3) y‖:=by rw[<- wV hM f y,add_comm];exact nA _ _
  set a:=‖(qA M hM f:C3) y‖;set b:=‖(qD M hM f:C3) y‖;have ha:0<=a:=nN _;have hb:0<=b:=nN _;have T:(a+b)^6<=32*a^6+32*b^6:=by
   have Z:(a+b)^2<=2*(a^2+b^2):=by nlinarith [sN (a-b)]
   have h3:(a^2+b^2)^3<=4*(a^6+b^6):=by
    have h5:0<=(a^2-b^2)^2*(a^2+b^2):=mN (sN _) (by positivity);linarith
   calc
    (a+b)^6=((a+b)^2)^3:=by ring
    _<=(2*(a^2+b^2))^3:=pL (sN _) Z 3
    _=8*(a^2+b^2)^3:=by ring
    _<=8*(4*(a^6+b^6)):=by linarith
    _=32*a^6+32*b^6:=by ring
  exact (pL (nN _) g 6).trans T
 set V:Set R3:={y:R3 | ‖y-h6‖<=(3/4)*Rm};have K:MsS V:=mLe (c0.sub cC).n.ms mC;have k:=sM (sIP f 6 (by norm_num)).iO (show I0 (λ y=>32*‖(qA M hM f:C3) y‖^6+32*‖(qD M hM f:C3) y‖^6) V vl from ((sIP (qA M hM f) 6 (by norm_num)).iO.const_mul 32).add ((sIP (qD M hM f) 6 (by norm_num)).iO.const_mul 32)) K λ y _=>S y;rw[iA ((sIP (qA M hM f) 6 (by norm_num)).integrableOn.const_mul 32) ((sIP (qD M hM f) 6 (by norm_num)).iO.const_mul 32),iCM,iCM] at k;have A:∫ y in V,‖(qD M hM f:C3) y‖^6<=4096*η^6:=by
  have L:=setIntegral_le_integral (s:=V) (sIP (qD M hM f) 6 (by norm_num)) (aA _ λ _=>by positivity);have I:∫ x,‖(qD M hM f:C3) x‖^6 <= 4096*(∑ j,∫ x,‖fderiv RR (qD M hM f:C3) x (e3 j)‖^2)^3:=OMA.Energy3D.sobolev_L6_le_H1 (qD M hM f);have Q:∫ x,g2 (qD M hM f:C3) x = ∑ j,∫ x,‖fderiv RR (qD M hM f:C3) x (e3 j)‖^2:=by unfold g2;exact iF fU λ j _=>by simpa [qx] using ((q2 j (qD M hM f)).memLp 2 volume).n.integrable_sq
  rw[<- Q] at I;have h:(qD M hM f:C3)=λ y=>(f:C3) y-(qA M hM f:C3) y:=by ext y;exact eq_sub_of_add_eq (wV hM f y)
  have u:∫ x,g2 (qD M hM f:C3) x<=η^2:=by rw[h];have h4:0<=M^2*∫ x,‖(qA M hM f:C3) x‖^2:=mN (sN _) (iNn λ _=>sN _);have h0:0<=∫ x in {x:R3 | Rm/2<‖x-h6‖},g2 (qA M hM f:C3) x:=sIN (mT mC (c0.sub cC).n.ms) λ _ _=>qq _ _;linarith [hf]
  calc
   ∫ y in V,‖(qD M hM f:C3) y‖^6
    <= ∫ y,‖(qD M hM f:C3) y‖^6:=L
   _<=4096*(∫ x,g2 (qD M hM f:C3) x)^3:=I
   _<=4096*(η^2)^3:=mL
     (pL (iNn λ _=>qq _ _) u 3) (by norm_num)
   _=4096*η^6:=by ring
 linarith [G,k,A,hl]
lemma kf {e J h:RR} (g:4<=e) (n:2*e<=J) (k:0 < h) {z:R3} (j:z≠0) (m:‖z‖<=Real.exp (J-e)*h):e/((J-1)*‖z‖)<=la J h z:=by
 have b:0<‖z‖:=norm_pos_iff.mpr j;have a:0 < J-1:=by linarith
 have c:=zP g n k b m;unfold la;rw[div_mul_eq_div_div];refine dLD ?_ b.le;split_ifs
 ·have h1:e/(J-1)<=(2*e-2)/(J-1):=dLD (by linarith) a.le
  have d:(2*e-2)/(J-1)<=2*ar J h ‖z‖:=by
   have:=mL c (by norm_num:(0:RR)<=2)
   linarith [show 2*((e-1)/(J-1))=(2*e-2)/(J-1) by ring]
  linarith
 ·have hk:(J-1)⁻¹*Real.smoothTransition (Real.log (‖z‖/h)) *Real.smoothTransition (J-Real.log (‖z‖/h))<=1/(J-1):=by
   rw[mul_assoc,one_div];exact mL1 (iV a.le) (zh J _)
  have d:(2*e-2)/(J-1)<=2*ar J h ‖z‖:=by
   have:=mL c (by norm_num:(0:RR)<=2)
   linarith [show 2*((e-1)/(J-1))=(2*e-2)/(J-1) by ring]
  have h3:(2*e-2)/(J-1)-1/(J-1)=(2*e-3)/(J-1):=(by ring);have h4:e/(J-1)<=(2*e-3)/(J-1):=dLD (by linarith) a.le;linarith
lemma zW {n:RR} (p:0<n) (z:R3) (w:F3->RR):0<=∑ j,∑ k,((if k=j then (1:RR) else 0)/q7 n z-z.ofLp k*z.ofLp j/q7 n z^3)*w j*w k:=by
 have a:=qo p z;have c:=a.ne';have b:∑ j,∑ k,((if k=j then (1:RR) else 0)/q7 n z-z.ofLp k*z.ofLp j/q7 n z^3)*w j*w k = ((∑ j,w j^2)*q7 n z^2-(∑ j,z.ofLp j*w j)^2)/q7 n z^3:=by
  have m:∀ j,∑ k,((if k=j then (1:RR) else 0)/q7 n z-z.ofLp k*z.ofLp j/q7 n z^3)*w j*w k = w j^2/q7 n z-(z.ofLp j*w j)*(∑ k,z.ofLp k*w k)/q7 n z^3:=λ j=>by
   simp only[sub_mul];rw[Finset.sum_sub_distrib];congr 1
   ·rw[Finset.sum_eq_single j]
    ·simp[sq];ring
    ·intro k _ e;simp[e]
    ·intro h;exact absurd (f1 j) h
   ·rw[fM,Finset.sum_div]
    refine fSC rfl λ k _=>by ring
  simp_rw [m];rw[Finset.sum_sub_distrib,<- Finset.sum_div,<- Finset.sum_div,<- Finset.sum_mul,<- sq];field_simp
 rw[b];refine dN ?_ (by positivity);have g:(∑ j,z.ofLp j*w j)^2 <= (∑ j,z.ofLp j^2)*(∑ j,w j^2):=Finset.sum_mul_sq_le_sq_mul_sq fU (λ j=>z.ofLp j) w;have d:∑ j,z.ofLp j^2<=q7 n z^2:=by rw[zx,qO];linarith [sN n]
 nlinarith [fN (s:=fU) (f:=λ j=>w j^2) (λ _ _=>sN _)]
lemma ke {H:F3->F3->RR} (U:∀ j k,H j k=H k j) (T:∀ w:F3->RR,0<=∑ j,∑ k,H j k*w j*w k) (P N:CC) (S R:F3 -> CC):0<=(∑ j,∑ k,H j k*(sR (S j)*S k).re)*‖N‖^2 +(∑ j,∑ k,H j k*(sR (R j)*R k).re)*‖P‖^2 - 2*∑ j,∑ k,H j k *(sR P*S j).im*(sR N*R k).im:=by
 let p:F3->RR:=λ j=>(sR P*S j).re;let a:F3->RR:=λ j=>(sR P*S j).im;let n:F3->RR:=λ j=>(sR N*R j).re;let b:F3->RR:=λ j=>(sR N*R j).im;let Q:(F3->RR)->RR:=λ w=>∑ j,∑ k,H j k*w j*w k;let B:(F3->RR)->(F3->RR)->RR:=λ w₁ w₂=>∑ j,∑ k,H j k*w₁ j*w₂ k;have y:∀ w₁ w₂,B w₁ w₂=B w₂ w₁:=λ w₁ w₂=>by dsimp only [B];rw[Finset.sum_comm];refine fSC rfl λ j _=>fSC rfl λ k _=>by rw[U k j];ring
 have e:∀ (u:CC) (v:F3 -> CC),(∑ j,∑ k,H j k*(sR (v j)*v k).re)*‖u‖^2 = Q (λ j=>(sR u*v j).re)+Q (λ j=>(sR u*v j).im):=λ u v=>by
  dsimp only [Q];rw[Finset.sum_mul,<- fA];refine fSC rfl λ j _=>?_;rw[Finset.sum_mul,<- fA];refine fSC rfl λ k _=>?_;have q:(sR (v j)*v k).re*‖u‖^2 = (sR u*v j).re*(sR u*v k).re +(sR u*v j).im*(sR u*v k).im:=by rw[<- zNS,Complex.normSq_apply];simp[zMr,Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
  calc
   H j k*(sR (v j)*v k).re*‖u‖^2
    = H j k*((sR (v j)*v k).re*‖u‖^2):=by ring
   _=H j k*((sR u*v j).re*(sR u*v k).re +
     (starRingEnd ℂ u*v j).im*(starRingEnd ℂ u*v k).im):=by rw[q]
   _=H j k*(sR u*v j).re*(sR u*v k).re +
     H j k*(sR u*v j).im*(sR u*v k).im:=by ring
 have g:∀ s t:RR,0<=s^2*Q a+2*s*t*B a b+t^2*Q b:=λ s t=>by
  have G:0<=Q (λ j=>s*a j+t*b j):=T (λ j=>s*a j+t*b j);have L:B a b+B b a=2*B a b:=by rw[y b a];ring
  have d:Q (λ j=>s*a j+t*b j) = s^2*Q a+s*t*(B a b+B b a)+t^2*Q b:=by dsimp only [Q,B];simp only[fM,<- fA];refine fSC rfl λ j _=>fSC rfl λ k _=>by ring
  rw[L] at d;linarith [G,d]
 have J:B a b^2<=Q a*Q b:=by
  by_cases hq1:Q a=0
  ·have m:B a b=0:=by
    by_contra hne
    have M:=g (-(Q b+1)/(2*B a b)) 1;rw[hq1] at M;have F:2*(-(Q b+1)/(2*B a b))*1*B a b=-(Q b+1):=by field_simp
    linarith
   rw[m,hq1];norm_num
  ·have A:0 < Q a:=lt_of_le_of_ne (T a) (Ne.symm hq1)
   have I:=g (-B a b) (Q a);nlinarith
 have c:∀ v:F3 -> CC,0<=∑ j,∑ k,H j k*(sR (v j)*v k).re:=λ v=>by
  have d:∑ j,∑ k,H j k*(sR (v j)*v k).re = Q (λ j=>(v j).re)+Q (λ j=>(v j).im):=by dsimp only [Q];rw[<- fA];refine fSC rfl λ j _=>?_;rw[<- fA];refine fSC rfl λ k _=>by simp[zMr,Complex.conj_re,Complex.conj_im];ring
  rw[d];exact aD (T _) (T _)
 by_cases hu1:‖P‖=0
 ·have x:P=0:=norm_eq_zero.mp hu1
  have m:B a b=0:=by dsimp only [B,a];simp[x]
  change 0<=_-2*B a b;rw[m,mul_zero,sub_zero];exact aD (mN (c S) (sN _)) (mN (c R) (sN _))
 ·by_cases hu2:‖N‖=0
  ·have r:N=0:=norm_eq_zero.mp hu2
   have m:B a b=0:=by dsimp only [B,b];simp[r]
   change 0<=_-2*B a b;rw[m,mul_zero,sub_zero];exact aD (mN (c S) (sN _)) (mN (c R) (sN _))
  ·have h:0<‖P‖^2*‖N‖^2:=mul_pos (sq_pos_of_pos (lt_of_le_of_ne (nN _) (Ne.symm hu1))) (sq_pos_of_pos (lt_of_le_of_ne (nN _) (Ne.symm hu2)))
   suffices hmul:0<=((∑ j,∑ k,H j k*(sR (S j)*S k).re)*‖N‖^2 +(∑ j,∑ k,H j k*(sR (R j)*R k).re)*‖P‖^2 - 2*B a b)*(‖P‖^2*‖N‖^2) by exact nonneg_of_mul_nonneg_left hmul h
   have z:((∑ j,∑ k,H j k*(sR (S j)*S k).re)*‖N‖^2 +(∑ j,∑ k,H j k*(sR (R j)*R k).re)*‖P‖^2 - 2*B a b)*(‖P‖^2*‖N‖^2) = (Q p+Q a)*(‖N‖^2)^2+(Q n+Q b)*(‖P‖^2)^2 - 2*B a b*(‖P‖^2*‖N‖^2):=by dsimp only [p,a,n,b];rw[<- e P S,<- e N R];ring
   rw[z];have K:2*B a b*(‖P‖^2*‖N‖^2) <= Q a*(‖N‖^2)^2+Q b*(‖P‖^2)^2:=by
    have E:(B a b*(‖P‖^2*‖N‖^2))^2 <= (Q a*(‖N‖^2)^2)*(Q b*(‖P‖^2)^2):=by nlinarith [sN (‖P‖^2*‖N‖^2),J]
    have D:0<=Q a*(‖N‖^2)^2:=mN (T a) (sN _);have C:0<=Q b*(‖P‖^2)^2:=mN (T b) (sN _);nlinarith [sN (Q a*(‖N‖^2)^2-Q b*(‖P‖^2)^2),Real.mul_self_sqrt (mN D C),rSqN ((Q a*(‖N‖^2)^2)*(Q b*(‖P‖^2)^2)),sN (√(Q a*(‖N‖^2)^2) - √(Q b*(‖P‖^2)^2))]
   nlinarith [T p,T n,sN (‖P‖^2),sN (‖N‖^2)]
lemma zF {J Y X:RR} (hJ:2<=J) (h0:0 < Y) (Z:0 < X) (z:R3) (W V:CC) (U T:F3 -> CC):- 2*|qd J Y (q7 X z)| * ((∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2) <= (∑ j,∑ k,qk J Y X j k z*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,qk J Y X j k z*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,qk J Y X j k z *(sR W*U j).im*(sR V*T k).im:=by
 let q:F3->F3->RR:=λ j k=>(if k=j then (1:RR) else 0)/q7 X z-z.ofLp k*z.ofLp j/q7 X z^3;let a:F3->F3->RR:=λ j k=>z.ofLp k*z.ofLp j/q7 X z^2;have e:∀ j k,qk J Y X j k z=ar J Y (q7 X z)*q j k+qd J Y (q7 X z)*a j k:=λ _ _=>rfl;have g:(∑ j,∑ k,qk J Y X j k z*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,qk J Y X j k z*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,qk J Y X j k z*(sR W*U j).im*(sR V*T k).im = ar J Y (q7 X z)*((∑ j,∑ k,q j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,q j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,q j k*(sR W*U j).im*(sR V*T k).im) +qd J Y (q7 X z)*((∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im):=by simp only[e,add_mul,fA,<- fM,mul_assoc];ring
 rw[g];have B:0<=ar J Y (q7 X z)*((∑ j,∑ k,q j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,q j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,q j k*(sR W*U j).im*(sR V*T k).im):=by refine mN (zu hJ _) (ke ?_ (zW Z z) W V U T);intro j k;dsimp only [q];by_cases h:k=j <;> simp[h,Ne.symm,mul_comm]
 have b:|(∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im| <= 2*((∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2):=by
  have c:∀ v:F3 -> CC,0<=∑ j,∑ k,a j k*(sR (v j)*v k).re /\ ∑ j,∑ k,a j k*(sR (v j)*v k).re<=∑ j,‖v j‖^2:=λ v=>by
   have d:∑ j,∑ k,a j k*(sR (v j)*v k).re = ((∑ j,z.ofLp j*(v j).re)^2+(∑ j,z.ofLp j*(v j).im)^2)/q7 X z^2:=by
    have p:∀ j k,a j k*(sR (v j)*v k).re = ((z.ofLp j*(v j).re)*(z.ofLp k*(v k).re)+(z.ofLp j*(v j).im)*(z.ofLp k*(v k).im))/q7 X z^2:=λ j k=>by dsimp only [a];simp[zMr,Complex.conj_re,Complex.conj_im];ring
    simp_rw [p,<- Finset.sum_div,fA,sq];congr 1;congr 1
    ·rw[Finset.sum_mul];refine fSC rfl λ j _=>(fM _ _ _).symm
    ·rw[Finset.sum_mul];refine fSC rfl λ j _=>(fM _ _ _).symm
   rw[d];refine ⟨dN (by positivity) (sN _),?_⟩;rw[div_le_iff₀ (pP (qo Z z) 2)];have N:=Finset.sum_mul_sq_le_sq_mul_sq fU (λ j=>z.ofLp j) (λ j=>(v j).re);have M:=Finset.sum_mul_sq_le_sq_mul_sq fU (λ j=>z.ofLp j) (λ j=>(v j).im);have D:∑ j,z.ofLp j^2<=q7 X z^2:=by rw[zx,qO];linarith [sN X]
   have Q:∑ j,(v j).re^2+∑ j,(v j).im^2=∑ j,‖v j‖^2:=by rw[<- fA];refine fSC rfl λ j _=>by rw[<- zNS,Complex.normSq_apply];ring
   nlinarith [fN (s:=fU) (f:=λ j=>‖v j‖^2) (λ _ _=>sN _)]
  have n:|∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im| <= (1/2)*((∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2):=by
   have d:∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im = ((∑ j,z.ofLp j*(sR W*U j).im)/q7 X z) *((∑ k,z.ofLp k*(sR V*T k).im)/q7 X z):=by
    have p:∀ j k,a j k*(sR W*U j).im*(sR V*T k).im = ((z.ofLp j*(sR W*U j).im)/q7 X z) *((z.ofLp k*(sR V*T k).im)/q7 X z):=λ j k=>by dsimp only [a];field_simp [(qo Z z).ne']
    simp_rw [p,<- fM,<- Finset.sum_mul,Finset.sum_div]
   rw[d,aM];have x:∀ (u:CC) (v:F3 -> CC),(|∑ j,z.ofLp j*(sR u*v j).im|/q7 X z)^2 <= ‖u‖^2*∑ j,‖v j‖^2:=λ u v=>by
    rw[div_pow,sq_abs,div_le_iff₀ (pP (qo Z z) 2)];have S:=Finset.sum_mul_sq_le_sq_mul_sq fU (λ j=>z.ofLp j) (λ j=>(sR u*v j).im);have D:∑ j,z.ofLp j^2<=q7 X z^2:=by rw[zx,qO];linarith [sN X]
    have R:∑ j,(sR u*v j).im^2<=‖u‖^2*∑ j,‖v j‖^2:=by rw[fM];refine fL λ j _=>?_;have p:|(sR u*v j).im|<=‖sR u*v j‖:=Complex.abs_im_le_norm _;rw[nM,Complex.norm_conj] at p;have C:=pL (aN _) p 2;rwa [sq_abs,mul_pow] at C
    have w:0<=∑ j,(sR u*v j).im^2:=fN λ _ _=>sN _;nlinarith [sN ‖u‖,fN (s:=fU) (f:=λ j=>‖v j‖^2) (λ _ _=>sN _)]
   set t:=|∑ j,z.ofLp j*(sR W*U j).im|/q7 X z;set r:=|∑ k,z.ofLp k*(sR V*T k).im|/q7 X z;have K:t^2<=‖W‖^2*∑ j,‖U j‖^2:=x W U;have I:r^2<=‖V‖^2*∑ j,‖T j‖^2:=x V T;have m:0<q7 X z:=qo Z z;rw[abs_div,aOP m,abs_div,aOP m];change t*r<=_;have P:(t*r)^2<=((∑ j,‖U j‖^2)*‖V‖^2)*((∑ j,‖T j‖^2)*‖W‖^2):=by
    calc
     (t*r)^2=t^2*r^2:=by ring
     _<=(‖W‖^2*∑ j,‖U j‖^2)*(‖V‖^2*∑ j,‖T j‖^2):=
       mul_le_mul K I (sN _) (by positivity)
     _=((∑ j,‖U j‖^2)*‖V‖^2)*((∑ j,‖T j‖^2)*‖W‖^2):=by ring
   have G:0<=(∑ j,‖U j‖^2)*‖V‖^2:=mN (fN λ _ _=>sN _) (sN _);have F:0<=(∑ j,‖T j‖^2)*‖W‖^2:=mN (fN λ _ _=>sN _) (sN _);have H:0<=t*r:=mN (dN (aN _) m.le) (dN (aN _) m.le);nlinarith [sN ((∑ j,‖U j‖^2)*‖V‖^2-(∑ j,‖T j‖^2)*‖W‖^2),sN (2*t*r-((∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2))]
  have p:=c U;have C:=c T;have y:|(∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2| <= (∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2:=by rw[aO (aD (mN p.1 (sN _)) (mN C.1 (sN _)))];exact add_le_add (mR p.2 (sN _)) (mR C.2 (sN _))
  calc
   _<=|(∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +
       (∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2| +
      |2*∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im|:=
     abs_sub _ _
   _<=_:=by rw[aM,aOP (by norm_num:(0:ℝ)<2)];linarith [y,n]
 have A:-2*|qd J Y (q7 X z)| * ((∑ j,‖U j‖^2)*‖V‖^2+(∑ j,‖T j‖^2)*‖W‖^2) <= qd J Y (q7 X z)*((∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im):=by
  have E:=neg_abs_le (qd J Y (q7 X z)*((∑ j,∑ k,a j k*(sR (U j)*U k).re)*‖V‖^2 +(∑ j,∑ k,a j k*(sR (T j)*T k).re)*‖W‖^2 - 2*∑ j,∑ k,a j k*(sR W*U j).im*(sR V*T k).im));rw[aM] at E;have L:=mL b (aN (qd J Y (q7 X z)));linarith
 linarith
lemma wn (x:RR) (hx:0<=x):∃ N:ℕ,(N:RR)<=2*x+2/\Real.exp x<=(2:RR)^N:=by
 set N:ℕ:=Nat.ceil (2*x)+1;have k:2*x<=(Nat.ceil (2*x):RR):=Nat.le_ceil (2*x);have j:(Nat.ceil (2*x):RR)<2*x+1:=Nat.ceil_lt_add_one (by positivity);have a:(N:RR)<=2*x+2:=by
  have:(N:RR)=(Nat.ceil (2*x):RR)+1:=by exact_mod_cast rfl
  linarith
 have b:Real.exp x<=(2:RR)^N:=by
  have c:(1/2:RR)<=Real.log 2:=by
   have d:Real.exp (1/2:RR)<=2:=by
    have g:Real.exp (1/2:ℝ)^2=Real.exp 1:=by rw[<- Real.exp_nat_mul];norm_num
    have h:Real.exp 1<=4:=by linarith [Real.exp_one_lt_d9]
    nlinarith [rE (1/2:RR)]
   exact (Real.le_log_iff_exp_le (by norm_num)).mpr d
  have d:x<=(N:RR)*Real.log 2:=by
   have e:2*x<=(N:RR):=by
    have:(N:RR)=(Nat.ceil (2*x):RR)+1:=by exact_mod_cast rfl
    linarith
   nlinarith
  calc
   Real.exp x<=Real.exp ((N:RR)*Real.log 2):=Real.exp_le_exp.mpr d
   _=(Real.exp (Real.log 2))^N:=by rw[Real.exp_nat_mul]
   _=(2:ℝ)^N:=by rw[Real.exp_log (by norm_num)]
 exact ⟨N,a,b⟩
lemma vY {a b M K C L J G E δ C_ar:RR} (T:0 < M) (Q:0 < C) (W:0 < C_ar) (R:0<=M^(-3:ℤ)+K) (U:4<=L) (hJ:2*L<=J) (X:0 < G) (P:E=(Real.exp J*M)⁻¹) (Y:0<δ) (S:δ<=E/2) {uh:RR -> C3} (D:∀ t∈Icc a b,Ig (λ y:R3=>‖uh t y‖^2)) (H:∀ t∈Icc a b,M^2*(∫ y,‖uh t y‖^2)<=G^2) (F:∀ ρ > (0:RR),ρ<=M⁻¹ -> I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖uh t y‖^2) (Icc a b)) (V:∀ ρ > (0:RR),ρ<=M⁻¹ -> ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖uh t y‖^2) <= C*ρ*(M^(-3:ℤ)+K)):∫ t in Icc a b,∫ x,‖uh t x‖^2 *(∫ y in {y:R3 | E/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖uh t y‖^2) <= (896*C_ar*C)*(G^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K):=by
 have s:0 < E:=by rw[P];positivity
 have q:0 < E/2:=by positivity
 have d:M⁻¹=Real.exp J*E:=by rw[P,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have p:E/2<=M⁻¹:=by rw[d];have:1<=Real.exp J:=Real.one_le_exp (by linarith);nlinarith
 obtain ⟨N,_,h⟩:=wn (J+1) (by linarith);have B:M⁻¹<=(2:RR)^N*(E/2):=by
  rw[d];have z:2*Real.exp J<=Real.exp (J+1):=by rw[Real.exp_add];nlinarith [Real.exp_one_gt_d9,rE J]
  have h1:2*Real.exp J<=(2:RR)^N:=z.trans h;nlinarith
 have e:∀ t∈Icc a b,∫ x,‖uh t x‖^2<=G^2/M^2:=λ t ht=>by rw[le_div_iff₀ (pP T 2),mul_comm];exact H t ht
 have g:=vx (f:=λ t x=>‖uh t x‖^2) (uh:=uh) 3 q p le_rfl (by positivity:0<=G^2/M^2) R Q (λ _ _ _=>sN _) D e D F V N B;have w:=vd (N:=N) q;have m:(∫ t in Icc a b,∫ x,‖uh t x‖^2 *(∫ y in {y:R3 | E/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖uh t y‖^2)) = (28*C_ar/(J-1))*(∫ t in Icc a b,∫ x,‖uh t x‖^2 *(∫ y in {y:R3 | E/2<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^3)):=by
  rw[<- iCM];refine sICF mI λ t _=>?_;rw[<- iCM];refine integral_congr_ae (aA _ λ x=>?_);dsimp only;have r:‖uh t x‖^2*(∫ y in {y:R3 | E/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖uh t y‖^2) = ‖uh t x‖^2*((28*C_ar/(J-1))*∫ y in {y:R3 | E/2<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^3):=by
   congr 1;rw[<- iCM];refine sICF ((mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC)) λ y _=>by rw[div_mul_eq_div_div];ring
  rw[r];ring
 rw[m];have v:J/2<=J-1:=by linarith
 have j:0 < J:=by linarith
 have c:0 < J-1:=by linarith
 have k:(J-1)⁻¹<=2/J:=by rw[<- one_div,div_le_div_iff₀ c j];linarith
 have u:4/(E/2)^2=16*Real.exp (2*J)*M^2:=by
  rw[P,show (2:ℝ)*J=((2:ℕ):ℝ)*J by norm_num,Real.exp_nat_mul]
  have A:Real.exp J≠0:=(rE J).ne';field_simp [A,T.ne'];ring
 calc
  (28*C_ar/(J-1))*(∫ t in Icc a b,∫ x,‖uh t x‖^2*_)
   <= (28*C_ar/(J-1))*(G^2/M^2*C*(M^(-3:ℤ)+K)*(4/(E/2)^2)):=
    mL (g.trans (mL w (by positivity))) (by positivity)
  _=(448*C_ar*C)*(J-1)⁻¹*(G^2*Real.exp (2*J))*(M^(-3:ℤ)+K):=by rw[u];field_simp [T.ne',c.ne'];ring
  _<=(448*C_ar*C)*(2/J)*(G^2*Real.exp (2*J))*(M^(-3:ℤ)+K):=by
    refine mR (mR
     (mL k (by positivity)) (by positivity)) R
  _=(896*C_ar*C)*(G^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K):=by ring
lemma vK {a b M K D E C J S:RR} (hM:0 < M) (P:0 < D) (hE:0 < E) (R:0<=M^(-3:ℤ)+K) (T:4<=C) (hJ:2*C<=J) (Q:S=(Real.exp J*M)⁻¹) {uh:RR -> C3} (G:∀ t∈Icc a b,Ig (λ y:R3=>‖uh t y‖^2)) (F:∀ t∈Icc a b,Ig (λ x:R3=>‖uh t x‖^6)) (L:∀ t∈Icc a b,∫ x,‖uh t x‖^6<=4096*(3*E)^3) (H:∀ ρ > (0:RR),ρ<=M⁻¹ -> I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖uh t y‖^2) (Icc a b)) (U:∀ ρ > (0:RR),ρ<=M⁻¹ -> ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖uh t y‖^2) <= D*ρ*(M^(-3:ℤ)+K)):∫ t in Icc a b,∫ x,‖uh t x‖^6 *(∫ y in {y:R3 | Real.exp (J-C)*S<‖x-y‖/\‖x-y‖<=M⁻¹},((3*C+1)/((J-1)*‖x-y‖))*‖uh t y‖^2) <= (40*4096*(3*E)^3*D)*(C^2/J)*(M^(-3:ℤ)+K):=by
 have v:0 < S:=by rw[Q];positivity
 set c:=Real.exp (J-C)*S;have m:0 < c:=by positivity
 have j:M⁻¹=Real.exp J*S:=by rw[Q,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have e:M⁻¹=Real.exp C*c:=by dsimp only [c];rw[j,<- mul_assoc,<- Real.exp_add];congr 2;ring
 have s:c<=M⁻¹:=by rw[e];have:1<=Real.exp C:=Real.one_le_exp (by linarith);nlinarith
 obtain ⟨N,w,h⟩:=wn C (by linarith);have B:M⁻¹<=(2:ℝ)^N*c:=by rw[e];exact mR h m.le
 have d:=vx (f:=λ t x=>‖uh t x‖^6) (uh:=uh) 1 m s le_rfl (by positivity) R P (λ _ _ _=>by positivity) F L G H U N B;rw[wK m] at d;have r:(∫ t in Icc a b,∫ x,‖uh t x‖^6 *(∫ y in {y:R3 | c<‖x-y‖/\‖x-y‖<=M⁻¹},((3*C+1)/((J-1)*‖x-y‖))*‖uh t y‖^2)) = ((3*C+1)/(J-1))*(∫ t in Icc a b,∫ x,‖uh t x‖^6 *(∫ y in {y:R3 | c<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^1)):=by
  rw[<- iCM];refine sICF mI λ t _=>?_;rw[<- iCM];refine integral_congr_ae (aA _ λ x=>?_);dsimp only;have u:‖uh t x‖^6*(∫ y in {y:R3 | c<‖x-y‖/\‖x-y‖<=M⁻¹},((3*C+1)/((J-1)*‖x-y‖))*‖uh t y‖^2) = ‖uh t x‖^6*(((3*C+1)/(J-1))*∫ y in {y:R3 | c<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^1):=by
   congr 1;rw[<- iCM];refine sICF ((mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC)) λ y _=>by rw[pow_one,div_mul_eq_div_div];ring
  rw[u];ring
 rw[r];have g:0 < J-1:=by linarith
 have k:0 < J:=by linarith
 have q:((3*C+1)/(J-1))*(2*(N:RR))<=40*(C^2/J):=by
  have A:2*(N:RR)<=5*C:=(by linarith);have z:3*C+1<=4*C:=by linarith
  have p:(J-1)⁻¹<=2/J:=by rw[<- one_div,div_le_div_iff₀ g k];linarith
  calc
   ((3*C+1)/(J-1))*(2*(N:RR))
    = (3*C+1)*(2*(N:RR))*(J-1)⁻¹:=by ring
   _<=(4*C)*(5*C)*(2/J):=by refine mul_le_mul (mul_le_mul z A (by positivity) (by positivity)) p (by positivity) (by positivity)
   _=40*(C^2/J):=by ring
 calc
  ((3*C+1)/(J-1))*(∫ t in Icc a b,∫ x,‖uh t x‖^6*_)
   <= ((3*C+1)/(J-1))*(4096*(3*E)^3*D*(M^(-3:ℤ)+K)*(2*(N:RR))):=
    mL d (by positivity)
  _=4096*(3*E)^3*D*(((3*C+1)/(J-1))*(2*(N:RR)))*(M^(-3:ℤ)+K):=by ring
  _<=4096*(3*E)^3*D*(40*(C^2/J))*(M^(-3:ℤ)+K):=
    mR (mL q (by positivity)) R
  _=(40*4096*(3*E)^3*D)*(C^2/J)*(M^(-3:ℤ)+K):=by ring
lemma wT {J L:RR} {uh:C3} (p:ℕ) (M:0 < J) (P:J<=L) (K:Ig (λ y:R3=>‖uh y‖^2) vl) (N:ℕ) (Q:L<=(2:RR)^N*J) (x:R3):∫ y in {y:R3 | J<‖x-y‖/\‖x-y‖<=L},‖uh y‖^2/‖x-y‖^p <= ∑ k∈Finset.range N,((2:RR)^k*J)⁻¹^p *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=min ((2:RR)^(k+1)*J) L},‖uh y‖^2):=by
 let z:ℕ->RR:=λ k=>min ((2:RR)^(k+1)*J) L;let S:Set R3:={y:R3 | J<‖x-y‖/\‖x-y‖<=L};let A:ℕ->Set R3:=λ k=>{y:R3 | (2:RR)^k*J<‖x-y‖/\‖x-y‖<=z k};have m:S ⊆ ⋃ k∈Finset.range N,A k:=by
  intro y q;rw[Set.mem_iUnion₂];have B:(Finset.filter (λ k=>(2:RR)^k*J<‖x-y‖) (Finset.range N)).Nonempty:=by
   have w:0 < N:=by
    by_contra h0;push Not at h0
    have F:N=0:=Nat.eq_zero_of_le_zero h0;rw[F,pow_zero,one_mul] at Q;linarith [q.1,q.2]
   exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w,by simpa using q.1⟩⟩
  let k:=(Finset.filter (λ k=>(2:RR)^k*J<‖x-y‖) (Finset.range N)).max' B;have d:=Finset.max'_mem _ B;rw[Finset.mem_filter,Finset.mem_range] at d;refine ⟨k,Finset.mem_range.mpr d.1,d.2,le_min ?_ q.2⟩
  by_cases hk1:k+1 < N
  ·by_contra hgt;push Not at hgt
   have v:k+1∈Finset.filter (λ k=>(2:RR)^k*J<‖x-y‖) (Finset.range N):=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1,hgt⟩;have H:=Finset.le_max' _ _ v;omega
  ·have C:k+1=N:=by omega
   rw[C];exact q.2.trans Q
 have a:∀ k,MsS (A k):=λ k=>(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have g:MsS S:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have b:∀ y:R3,0<=‖uh y‖^2/‖x-y‖^p:=λ y=>by positivity
 have c:AM (λ y:R3=>‖uh y‖^2/‖x-y‖^p) vl:=by
  have I:AM (λ y:R3=>‖uh y‖^2*(‖x-y‖^p)⁻¹) vl:=K.aM.mul (((cC.sub c0).n.pow p).ms.inv.aM);simpa only [div_eq_mul_inv] using I
 have h:I0 (λ y:R3=>‖uh y‖^2/‖x-y‖^p) S:=by refine (K.iO.div_const (J^p)).mono' c.restrict ?_;filter_upwards [aR g] with y q;rw[rN (b y)];exact dL (sN _) (pP M p) (pL M.le q.1.le p)
 have e:∀ k∈Finset.range N,I0 (λ y:R3=>‖uh y‖^2/‖x-y‖^p) (A k):=λ k _=>by refine (K.iO.div_const (((2:RR)^k*J)^p)).mono' c.restrict ?_;filter_upwards [aR (a k)] with y q;rw[rN (b y)];exact dL (sN _) (pP (by positivity) p) (pL (by positivity) q.1.le p)
 have r:∫ y in S,‖uh y‖^2/‖x-y‖^p <= ∑ k∈Finset.range N,∫ y in A k,‖uh y‖^2/‖x-y‖^p:=by
  rw[<- ENNReal.ofReal_le_ofReal_iff (fN λ k _=>sIN (a k) λ y _=>b y)];rw[MeasureTheory.ofReal_integral_eq_lintegral_ofReal h (oF b),ENNReal.ofReal_sum_of_nonneg λ k _=>sIN (a k) λ y _=>b y];have G:∑ k∈Finset.range N,ENNReal.ofReal (∫ y in A k,‖uh y‖^2/‖x-y‖^p) = ∑ k∈Finset.range N,∫⁻ y in A k,ENNReal.ofReal (‖uh y‖^2/‖x-y‖^p):=fSC rfl λ k hk=>MeasureTheory.ofReal_integral_eq_lintegral_ofReal (e k hk) (oF b);rw[G];refine (MeasureTheory.lintegral_mono_set m).trans ?_;clear m G h e g
  induction Finset.range N using Finset.induction_on with
  | empty=>simp
  | insert k s hks ih=>
    rw[Finset.set_biUnion_insert,Finset.sum_insert hks];exact (MeasureTheory.lintegral_union_le _ (A k) (⋃ j∈s,A j)).trans (add_le_add le_rfl ih)
 refine r.trans (fL λ k hk=>?_);have t:A k ⊆ {y:R3 | ‖y-x‖<=z k}:=λ y q=>by change ‖y-x‖<=z k;rw[norm_sub_rev];exact q.2
 have E:∀ y∈A k,‖uh y‖^2/‖x-y‖^p<=((2:RR)^k*J)⁻¹^p*‖uh y‖^2:=λ y q=>by rw[div_eq_mul_inv,mul_comm,inv_pow];exact mR (inv_anti₀ (pP (by positivity) p) (pL (by positivity) q.1.le p)) (sN _)
 have u:∫ y in A k,‖uh y‖^2/‖x-y‖^p <= ((2:RR)^k*J)⁻¹^p*∫ y in {y:R3 | ‖y-x‖<=z k},‖uh y‖^2:=by
  calc
   ∫ y in A k,‖uh y‖^2/‖x-y‖^p
    <= ∫ y in A k,((2:RR)^k*J)⁻¹^p*‖uh y‖^2:=
     sM (e k hk) (K.iO.const_mul _) (a k) E
   _=((2:RR)^k*J)⁻¹^p*∫ y in A k,‖uh y‖^2:=iCM _ _
   _<=((2:RR)^k*J)⁻¹^p*∫ y in {y:R3 | ‖y-x‖<=z k},‖uh y‖^2:=
     mL
      (setIntegral_mono_set K.iO (oF λ _=>sN _)
       t.eventuallyLE) (by positivity)
 refine u.trans (mL ?_ (by positivity));have D:BddAbove (Set.range λ x':R3=>∫ y in {y:R3 | ‖y-x'‖<=z k},‖uh y‖^2):=⟨∫ y,‖uh y‖^2,λ _ ⟨x',hx'⟩=>hx' ▸ setIntegral_le_integral K (oF λ _=>sN _)⟩;exact le_ciSup D x
lemma v9 {p J q m:RR} (t:4<=p) (u:2*p<=J) (s:0<q) (r:0 < m) (n:m<=Real.exp (J-p)*q):I0 (la J q) (cB (0:R3) m) vl:=by
 have b:2<=J:=by linarith
 have a:AM (la J q) (volume.restrict (cB (0:R3) m)):=(wN b s).aM;refine ⟨a,?_⟩;have h:∫⁻ z in cB (0:R3) m,‖la J q z‖ₑ <= ∫⁻ z in cB (0:R3) m,(ENNReal.ofReal 2+ENNReal.ofReal ((1/‖z‖)^2)):=by
  refine setLIntegral_mono' mB λ z hz=>?_;have e:‖z‖<=m:=by simpa [mmC,dZR] using hz
  have g:0<=la J q z:=wm t u s (e.trans n);rw[Real.enorm_eq_ofReal g,<- ENNReal.ofReal_add (by norm_num) (sN _)];refine eRl ?_
  by_cases hz0:z=0
  ·subst hz0;simp[la]
  ·have d:0<‖z‖:=norm_pos_iff.mpr hz0
   have c:la J q z<=2/‖z‖:=by
    unfold la;refine dLD ?_ d.le;have k:ar J q ‖z‖<=1:=zX b s ‖z‖;split_ifs
    ·linarith
    ·have hk:0<=(J-1)⁻¹*Real.smoothTransition (Real.log (‖z‖/q)) *Real.smoothTransition (J-Real.log (‖z‖/q)):=by
      rw[mul_assoc];exact mN (iV (by linarith)) (w5 J _)
     linarith
   have j:2/‖z‖=2*(1/‖z‖):=(by ring);nlinarith [sN (1/‖z‖-1),j]
 refine lt_of_le_of_lt h ?_;rw[lintegral_add_left mC,setLIntegral_const];exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top,lt_of_le_of_lt (wE r) ENNReal.ofReal_lt_top⟩
set_option maxHeartbeats 800000 in
open Classical in
lemma vt {a b M K C_DD E J₀ J η Rm δ c_6:RR} (hM:0 < M) (hC_DD:0 < C_DD) (hE:0 < E) (hMK:0<=M^(-3:ℤ)+K) (hJ₀:4<=J₀) (hJ:2*J₀<=J) (hη:0<η) (hη1:η<=1) (hc6:0 < c_6) (hRm:Rm=(Real.exp J*M)⁻¹) (hδ:0<δ) (hδ_le:δ<=Rm/2) {uh:RR -> C3} {x₀:RR->R3} (huh_bd:∀ t∈Icc a b,∃ C_u:RR,∀ x:R3,‖uh t x‖<=C_u) (huh_int2:∀ t∈Icc a b,Ig (λ y:R3=>‖uh t y‖^2)) (huh_int6:∀ t∈Icc a b,Ig (λ x:R3=>‖uh t x‖^6)) (hg2_int:∀ t∈Icc a b,Ig (g2 (uh t))) (hg2_bd:∀ t∈Icc a b,∫ x,g2 (uh t) x<=3*E) (hg2_out:∀ t∈Icc a b,∫ x in {x:R3 | Rm/2<‖x-x₀ t‖},g2 (uh t) x<=η^2) (hL6_case:32*4096*η^6<=c_6/2 -> ∀ t∈Icc a b,c_6/64<=∫ x' in {x':R3 | ‖x'-x₀ t‖<=(3/4)*Rm},‖uh t x'‖^6) (hSup_int:∀ ρ > (0:RR),ρ<=M⁻¹ -> I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖uh t y‖^2) (Icc a b)) (hDD:∀ ρ > (0:RR),ρ<=M⁻¹ -> ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖uh t y‖^2) <= C_DD*ρ*(M^(-3:ℤ)+K)) (hBI_int:I0 (λ t:RR=>∫ x,∫ y in {y:R3 | ‖x-y‖<=Real.exp (J-J₀)*Rm},(4/3)*la J Rm (x-y)*‖uh t x‖^6*‖uh t y‖^2) (Icc a b)):
  let BI:=∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=Real.exp (J-J₀)*Rm},(4/3)*la J Rm (x-y)*‖uh t x‖^6*‖uh t y‖^2
  ∫ t in Icc a b,∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2) <= (16*C_DD+48*E*C_DD+16*3*E*C_DD*(64*4096/c_6))*((η^2+J₀^2/J)*(M^(-3:ℤ)+K)) +(576*E/c_6)*J₀⁻¹*BI:=by
 intro BI;have e:0 < Rm:=by rw[hRm];positivity
 have u0:2<=J:=by linarith
 have g:0 < J-1:=by linarith
 have pb:0 < J:=by linarith
 have h7:M⁻¹=Real.exp J*Rm:=by rw[hRm,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have po:(J-1)⁻¹<=2/J:=by rw[<- one_div,div_le_div_iff₀ g pb];linarith
 have p0:∀ z:R3,¬(Rm/2<‖z‖/\‖z‖<=M⁻¹)->qd J Rm (q7 δ z)=0:=λ z hz=>by
  by_cases hle:‖z‖<=Rm/2
  ·have u6:q7 δ z<=Rm:=by unfold q7;rw[Real.sqrt_le_left e.le];nlinarith [nN z]
   have hq:Real.log (q7 δ z/Rm)<=0:=Real.log_nonpos (dN (qo hδ z).le e.le) ((div_le_one e).mpr u6);unfold qd;rw[w4 hq];ring
  ·push Not at hle
   have ub:M⁻¹<‖z‖:=by by_contra h;push Not at h;exact hz ⟨hle,h⟩
   have u7:Real.exp J*Rm<=q7 δ z:=by rw[<- h7];exact ub.le.trans (wh δ z)
   have hq:J<=Real.log (q7 δ z/Rm):=by rw[Real.le_log_iff_exp_le (div_pos (qo hδ z) e),le_div_iff₀ e];exact u7
   unfold qd;rw[w6 hq];ring
 have B:∀ t∈Icc a b,∀ x:R3,∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2 <= (J-1)⁻¹*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^1:=λ t ht x=>by
  set S:={y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹};have ug:MsS S:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have pq:Cn (λ y:R3=>|qd J Rm (q7 δ (x-y))|):=by
   have D:Cn (λ z:R3=>qd J Rm (q7 δ z)):=by unfold qd;have hq:Cn (λ z:R3=>Real.log (q7 δ z/Rm)):=((qL hδ).cn.div_const Rm).log λ z=>(div_pos (qo hδ z) e).ne';exact (cC.mul ((qy J).cn.comp hq)).div (qL hδ).cn λ z=>(qo hδ z).ne'
   exact (D.comp (cC.sub c0)).abs
  have p9:Ig (λ y:R3=>|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2) vl:=by refine ((huh_int2 t ht).const_mul ((J-1)⁻¹/δ)).mono' (pq.aM.mul (huh_int2 t ht).aM) (aA _ λ y=>?_);rw[rN (mN (aN _) (sN _))];have hd:=(wP (Rm:=Rm) u0 (qo hδ (x-y))).trans (dL (iV g.le) hδ (vg hδ.le (x-y)));exact mR hd (sN _)
  have pp:∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2 = ∫ y in S,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2:=by
   rw[<- integral_add_compl ug p9];have hz:∫ y in Sᶜ,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2=0:=setIntegral_eq_zero_of_forall_eq_zero λ y hy=>by rw[p0 (x-y) hy,abs_zero,zero_mul]
   rw[hz,add_zero]
  rw[pp,<- iCM];have py:I0 (λ y:R3=>(J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1)) S vl:=by
   refine ((huh_int2 t ht).iO.const_mul ((J-1)⁻¹/(Rm/2))).mono' ?_ ?_
   ·have V:AM (λ y:R3=>(‖x-y‖^1)⁻¹) vl:=(((cC.sub c0).n.pow 1).ms.inv).aM
    have W:AM (λ y:R3=>‖uh t y‖^2/‖x-y‖^1) vl:=by
     have D:AM (λ y:R3=>‖uh t y‖^2*(‖x-y‖^1)⁻¹) vl:=(huh_int2 t ht).aM.mul V;simpa only [div_eq_mul_inv] using D
    exact (aestronglyMeasurable_const.mul W).restrict
   ·filter_upwards [aR ug] with y hy
    rw[rN (by positivity),pow_one];have D:‖uh t y‖^2/‖x-y‖<=‖uh t y‖^2/(Rm/2):=dL (sN _) (by positivity) hy.1.le;have h2:=mL D (iV g.le);linarith [show (J-1)⁻¹*(‖uh t y‖^2/(Rm/2))=(J-1)⁻¹/(Rm/2)*‖uh t y‖^2 by ring]
  refine sM p9.iO py ug λ y hy=>?_;have uw:0<‖x-y‖:=lt_trans (by positivity) hy.1;have hd:=(wP (Rm:=Rm) u0 (qo hδ (x-y))).trans (dL (iV g.le) uw (wh δ (x-y)))
  calc
   |qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2
    <= ((J-1)⁻¹/‖x-y‖)*‖uh t y‖^2:=mR hd (sN _)
   _=(J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1):=by rw[pow_one];ring
 set c:RR:=(1/4)*Real.exp (J-J₀)*Rm;have U:0 < c:=by positivity
 have v:Rm/2 < c:=by
  have v7:2 < Real.exp (J-J₀):=by
   have D:(2:RR) < Real.exp 1:=by linarith [Real.exp_one_gt_d9]
   exact D.trans_le (Real.exp_le_exp.mpr (by linarith))
  dsimp only [c];nlinarith
 have G:c<=M⁻¹:=by rw[h7];dsimp only [c];have D:Real.exp (J-J₀)<=Real.exp J:=Real.exp_le_exp.mpr (by linarith);nlinarith [rE (J-J₀)]
 have T:Rm/2<=M⁻¹:=v.le.trans G;obtain ⟨m,hr,hl⟩:=wn (J+1) (by linarith);have hu:M⁻¹<=(2:RR)^m*(Rm/2):=by
  rw[h7];have v5:2*Real.exp J<=Real.exp (J+1):=by rw[Real.exp_add];nlinarith [Real.exp_one_gt_d9,rE J]
  nlinarith [v5.trans hl]
 have ho:(J-1)⁻¹*(2*(m:RR))<=16:=by
  have D:2*(m:RR)<=8*J:=by linarith [hr,hJ₀,hJ]
  calc
   (J-1)⁻¹*(2*(m:RR))<=(2/J)*(8*J):=mul_le_mul po D (by positivity) (by positivity)
   _=16:=by field_simp [pb.ne'];ring
 obtain ⟨R,ul,p2⟩:=wn (J₀+2) (by linarith);have ui:M⁻¹<=(2:RR)^R*c:=by
  rw[h7];dsimp only [c];have v3:4*Real.exp J₀<=Real.exp (J₀+2):=by
   have v8:(4:RR)<=Real.exp 2:=by
    have D:(2:RR)<=Real.exp 1:=by linarith [Real.exp_one_gt_d9]
    have h2:Real.exp 2=Real.exp 1^2:=by rw[<- Real.exp_nat_mul];norm_num
    nlinarith
   rw[Real.exp_add];nlinarith [rE J₀]
  have pp:Real.exp J*Rm=(4*Real.exp J₀)*((1/4)*Real.exp (J-J₀)*Rm):=by rw[show (4*Real.exp J₀)*((1/4)*Real.exp (J-J₀)*Rm)=(Real.exp J₀*Real.exp (J-J₀))*Rm by ring,<- Real.exp_add];congr 2;ring
  rw[pp];exact mR (v3.trans p2) (by positivity)
 have p4:(J-1)⁻¹*(2*(R:RR))<=16*(J₀^2/J):=by
  have D:2*(R:RR)<=8*J₀^2:=by nlinarith
  calc
   (J-1)⁻¹*(2*(R:RR))<=(2/J)*(8*J₀^2):=mul_le_mul po D (by positivity) (by positivity)
   _=16*(J₀^2/J):=by ring
 let L:ℕ->RR:=λ k=>min ((2:RR)^(k+1)*(Rm/2)) M⁻¹;let hb:ℕ->RR:=λ k=>min ((2:RR)^(k+1)*c) M⁻¹;let d:RR->RR:=λ t=>(J-1)⁻¹*∑ k∈Finset.range m,((2:RR)^k*(Rm/2))⁻¹^1*(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=L k},‖uh t y‖^2);let u:RR->RR:=λ t=>(J-1)⁻¹*∑ k∈Finset.range R,((2:RR)^k*c)⁻¹^1*(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=hb k},‖uh t y‖^2);let w:RR->RR:=λ t=>∫ x':R3,∫ y in {y:R3 | ‖x'-y‖<=Real.exp (J-J₀)*Rm},(4/3)*la J Rm (x'-y)*‖uh t x'‖^6*‖uh t y‖^2;have I:∀ t,0<=d t:=λ t=>mN (iV g.le) (fN λ k _=>mN (by positivity) (Real.iSup_nonneg λ _=>sIN (mLe (c0.sub cC).n.ms mC) λ _ _=>sN _));have hg:∀ t,0<=u t:=λ t=>mN (iV g.le) (fN λ k _=>mN (by positivity) (Real.iSup_nonneg λ _=>sIN (mLe (c0.sub cC).n.ms mC) λ _ _=>sN _));have Q:∀ t,0<=w t:=λ t=>iNn λ x'=>sIN (mLe (cC.sub c0).n.ms mC) λ y hy=>mN (mN (mN (by norm_num) (wm hJ₀ hJ e hy)) (by positivity)) (sN _);have C:I0 d (Icc a b):=(iFS _ λ k _=>(hSup_int (L k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).const_mul _).const_mul _;have Z:I0 u (Icc a b):=(iFS _ λ k _=>(hSup_int (hb k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).const_mul _).const_mul _;have hf:∫ t in Icc a b,d t<=16*C_DD*(M^(-3:ℤ)+K):=by
  dsimp only [d];rw[iCM,iF _ λ k _=>(hSup_int (L k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).const_mul _];have pj:∑ k∈Finset.range m,∫ t in Icc a b,((2:RR)^k*(Rm/2))⁻¹^1 *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=L k},‖uh t y‖^2) <= C_DD*(M^(-3:ℤ)+K)*(2*(m:RR)):=by
   rw[<- wK (N:=m) (by positivity:0 < Rm/2),fM];refine fL λ k _=>?_;rw[iCM];have hd:=(hDD (L k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).trans (mR (mL (min_le_left _ _) hC_DD.le) hMK)
   calc
    ((2:RR)^k*(Rm/2))⁻¹^1*_
     <= ((2:RR)^k*(Rm/2))⁻¹^1*(C_DD*((2:RR)^(k+1)*(Rm/2))*(M^(-3:ℤ)+K)):=
      mL hd (by positivity)
    _=C_DD*(M^(-3:ℤ)+K)*(((2:RR)^k*(Rm/2))⁻¹^1*((2:RR)^(k+1)*(Rm/2))):=by ring
  calc
   (J-1)⁻¹*_<=(J-1)⁻¹*(C_DD*(M^(-3:ℤ)+K)*(2*(m:RR))):=
     mL pj (by positivity)
   _=((J-1)⁻¹*(2*(m:RR)))*C_DD*(M^(-3:ℤ)+K):=by ring
   _<=16*C_DD*(M^(-3:ℤ)+K):=
     mR (mR ho hC_DD.le) hMK
 have pr:∫ t in Icc a b,u t<=16*(J₀^2/J)*C_DD*(M^(-3:ℤ)+K):=by
  dsimp only [u];rw[iCM,iF _ λ k _=>(hSup_int (hb k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).const_mul _];have pj:∑ k∈Finset.range R,∫ t in Icc a b,((2:RR)^k*c)⁻¹^1 *(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=hb k},‖uh t y‖^2) <= C_DD*(M^(-3:ℤ)+K)*(2*(R:RR)):=by
   rw[<- wK (N:=R) U,fM];refine fL λ k _=>?_;rw[iCM];have hd:=(hDD (hb k) (lt_min (by positivity) (by positivity)) (min_le_right _ _)).trans (mR (mL (min_le_left _ _) hC_DD.le) hMK)
   calc
    ((2:RR)^k*c)⁻¹^1*_
     <= ((2:RR)^k*c)⁻¹^1*(C_DD*((2:RR)^(k+1)*c)*(M^(-3:ℤ)+K)):=
      mL hd (by positivity)
    _=C_DD*(M^(-3:ℤ)+K)*(((2:RR)^k*c)⁻¹^1*((2:RR)^(k+1)*c)):=by ring
  calc
   (J-1)⁻¹*_<=(J-1)⁻¹*(C_DD*(M^(-3:ℤ)+K)*(2*(R:RR))):=
     mL pj (by positivity)
   _=((J-1)⁻¹*(2*(R:RR)))*C_DD*(M^(-3:ℤ)+K):=by ring
   _<=16*(J₀^2/J)*C_DD*(M^(-3:ℤ)+K):=
     mR (mR p4 hC_DD.le) hMK
 by_cases hcase:32*4096*η^6<=c_6/2
 ·
  have hw:∀ t∈Icc a b,∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2) <= η^2*d t+(3*E)*u t+(576*E/c_6)*J₀⁻¹*w t:=λ t ht=>by
   have uy:=hL6_case hcase t ht;obtain ⟨C_u,v2⟩:=huh_bd t ht;set C_u':=max C_u 0;have hCu':∀ x:R3,‖uh t x‖<=C_u':=λ x=>(v2 x).trans (l1 _ _);have uu:0<=C_u':=lMR _ _;set H:Set R3:={x:R3 | Rm/2<‖x-x₀ t‖};set h9:Set R3:={x:R3 | ‖x-x₀ t‖<=Rm/2};have he:MsS H:=mT mC (c0.sub cC).n.ms;have uv:MsS h9:=mLe (c0.sub cC).n.ms mC;have uj:∀ x∈h9,(J-1)⁻¹*(∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=c},‖uh t y‖^2/‖x-y‖^1) <= (192/c_6)*J₀⁻¹*w t:=λ x hx=>by
    set B0:Set R3:={x':R3 | ‖x'-x₀ t‖<=(3/4)*Rm};set Y:Set R3:={y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=c};have ps:MsS B0:=mLe (c0.sub cC).n.ms mC;have h6:MsS Y:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have uc:∀ y∈Y,∀ x'∈B0,‖x'-y‖<=4*‖x-y‖/\‖x'-y‖<=Real.exp (J-J₀)*Rm:=λ y hy x' pc=>by
     have u5:‖x'-y‖<=‖x'-x₀ t‖+‖x₀ t-x‖+‖x-y‖:=by
      calc
       ‖x'-y‖=‖(x'-x₀ t)+(x₀ t-x)+(x-y)‖:=by congr 1;abel
       _<=‖(x'-x₀ t)+(x₀ t-x)‖+‖x-y‖:=nA _ _
       _<=‖x'-x₀ t‖+‖x₀ t-x‖+‖x-y‖:=by linarith [nA (x'-x₀ t) (x₀ t-x)]
     rw[norm_sub_rev (x₀ t) x] at u5;refine ⟨by linarith [show ‖x'-x₀ t‖<=(3/4)*Rm from pc,show ‖x-x₀ t‖<=Rm/2 from hx,hy.1],?_⟩
     have:4*c=Real.exp (J-J₀)*Rm:=by dsimp only [c];ring
     linarith [show ‖x'-x₀ t‖<=(3/4)*Rm from pc,show ‖x-x₀ t‖<=Rm/2 from hx,hy.1,hy.2]
    set j:RR:=Real.exp (J-J₀)*Rm;have p1:0 < j:=by positivity
    have hi:I0 (la J Rm) (cB (0:R3) j) vl:=v9 hJ₀ hJ e p1 le_rfl;have X:Ig ((cB (0:R3) j).indicator (la J Rm)) vl:=hi.integrable_indicator mB;let r:R3 × R3->RR:=λ p=>(cB (0:R3) j).indicator (λ z=>(4/3)*la J Rm z) (p.1-p.2) *‖uh t p.1‖^6*‖uh t p.2‖^2;have hh:Ig r (volume.prod vl):=by
     have pn:AM r (volume.prod vl):=by
      have D:Mb (λ p:R3 × R3=>(cB (0:R3) j).indicator (λ z=>(4/3)*la J Rm z) (p.1-p.2)):=((mC.mul (wN u0 e)).indicator mB).comp measurable_sub;exact (D.aM.mul ((huh_int6 t ht).aM.comp_fst)).mul ((huh_int2 t ht).aM.comp_snd)
     have pv:Ig (λ p:R3 × R3=>(4/3)*C_u'^2 *((cB (0:R3) j).indicator (la J Rm) (p.1-p.2)*‖uh t p.1‖^6)) (volume.prod vl):=by
      have u9:Ig (λ q:R3 × R3=>‖uh t q.1‖^6*(cB (0:R3) j).indicator (la J Rm) q.2) (volume.prod vl):=(huh_int6 t ht).mul_prod X;let F:R3 × R3 ≃ᵐ R3 × R3:=⟨Equiv.mk (λ p=>(p.1,p.1-p.2)) (λ q=>(q.1,q.1-q.2)) (λ ⟨_,_⟩=>by simp) (λ ⟨_,_⟩=>by simp),m1.prodMk measurable_sub,m1.prodMk measurable_sub⟩;have ud:MeasurePreserving F (volume.prod vl) (volume.prod vl):=by
       refine ⟨F.ms,?_⟩;have D:Measure.map F (volume.prod vl)=volume.prod vl:=by
        refine (Measure.prod_eq λ s t hs ht=>?_).symm;rw[Measure.map_apply F.measurable (hs.prod ht),Measure.prod_apply (F.measurable (hs.prod ht))];have up:(λ a:R3=>vl (Prod.mk a ⁻¹' (F ⁻¹' (s ×ˢ t)))) = s.indicator (λ _=>vl t):=funext λ a=>by
         by_cases ha:a∈s
         ·rw[s1 ha]
          have hp:Prod.mk a ⁻¹' (F ⁻¹' (s ×ˢ t))=(λ b:R3=>a+(-b)) ⁻¹' t:=by ext b;simp[F,ha,sub_eq_add_neg]
          rw[hp];have pm:MeasurePreserving (λ b:R3=>a+(-b)) vl vl:=(measurePreserving_add_left (vl:Measure R3) a).comp (Measure.measurePreserving_neg (vl:Measure R3));exact pm.measure_preimage ht.nullMeasurableSet
         ·rw[s0 ha]
          have hp:Prod.mk a ⁻¹' (F ⁻¹' (s ×ˢ t))=∅:=by ext b;simp[F,ha]
          rw[hp,measure_empty]
        rw[up,lintegral_indicator hs,setLIntegral_const,mul_comm]
       exact D
      have uf:=(ud.integrable_comp_emb F.measurableEmbedding).mpr u9;have pp:(λ p:R3 × R3=>(4/3)*C_u'^2 *((cB (0:R3) j).indicator (la J Rm) (p.1-p.2)*‖uh t p.1‖^6)) = λ p=>((4/3)*C_u'^2)*(‖uh t (F p).1‖^6*(cB (0:R3) j).indicator (la J Rm) (F p).2):=by ext ⟨a,b⟩;simp only[F,MeasurableEquiv.coe_mk,Equiv.coe_fn_mk];ring
      rw[pp];exact uf.const_mul _
     refine pv.mono' pn (aA _ λ ⟨a,b⟩=>?_);dsimp only [r];have pk:0<=(cB (0:R3) j).indicator (λ z=>(4/3)*la J Rm z) (a-b):=Set.indicator_nonneg (λ z hz=>mN (by norm_num) (wm hJ₀ hJ e (by simpa [mmC,dZR] using hz))) _;rw[rN (mN (mN pk (by positivity)) (sN _))]
     by_cases hab:a-b∈cB (0:R3) j
     ·rw[s1 hab,s1 hab]
      have p7:0<=la J Rm (a-b):=wm hJ₀ hJ e (by simpa [mmC,dZR] using hab);have uo:‖uh t b‖^2<=C_u'^2:=pL (nN _) (hCu' b) 2
      calc
       (4/3)*la J Rm (a-b)*‖uh t a‖^6*‖uh t b‖^2
        <= (4/3)*la J Rm (a-b)*‖uh t a‖^6*C_u'^2:=
         mL uo (mN (mN (by norm_num) p7) (by positivity))
       _=(4/3)*C_u'^2*(la J Rm (a-b)*‖uh t a‖^6):=by ring
     ·rw[s0 hab,s0 hab];simp
    have hn:w t=∫ y,∫ x':R3,r (x',y):=by
     have ph:w t=∫ x':R3,∫ y,r (x',y):=by
      dsimp only [w];refine integral_congr_ae (aA _ λ x'=>?_);dsimp only;have hp:{y:R3 | ‖x'-y‖<=Real.exp (J-J₀)*Rm}=(λ y:R3=>x'-y) ⁻¹' cB (0:R3) j:=by ext y;simp[mmC,dZR,j]
      have pw:MsS ((λ y:R3=>x'-y) ⁻¹' cB (0:R3) j):=mB.preimage (cC.sub c0).ms;rw[hp,<- integral_indicator pw];refine integral_congr_ae (aA _ λ y=>?_);dsimp only [r]
      by_cases hy:x'-y∈cB (0:R3) j
      ·have hy':y∈(λ y:R3=>x'-y) ⁻¹' cB (0:R3) j:=hy
       rw[s1 hy',s1 hy]
      ·have hy':y∉(λ y:R3=>x'-y) ⁻¹' cB (0:R3) j:=hy
       rw[s0 hy',s0 hy];ring
     rw[ph,integral_integral_swap hh]
    have pl:(c_6/64)*((J-1)⁻¹*∫ y in Y,‖uh t y‖^2/‖x-y‖^1)<=(3/J₀)*w t:=by
     rw[hn,<- iCM,<- iCM];have pf:I0 (λ y:R3=>(c_6/64)*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1))) Y vl:=by
      refine ((huh_int2 t ht).iO.const_mul ((c_6/64)*((J-1)⁻¹/(Rm/2)))).mono' ?_ ?_
      ·have V:AM (λ y:R3=>(‖x-y‖^1)⁻¹) vl:=(((cC.sub c0).n.pow 1).ms.inv).aM
       have W:AM (λ y:R3=>‖uh t y‖^2/‖x-y‖^1) vl:=by
        have D:AM (λ y:R3=>‖uh t y‖^2*(‖x-y‖^1)⁻¹) vl:=(huh_int2 t ht).aM.mul V;simpa only [div_eq_mul_inv] using D
       exact (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.mul W)).restrict
      ·filter_upwards [aR h6] with y hy
       rw[rN (by positivity),pow_one];have u3:(J-1)⁻¹*(‖uh t y‖^2/‖x-y‖)<=((J-1)⁻¹/(Rm/2))*‖uh t y‖^2:=by
        have D:‖uh t y‖^2/‖x-y‖<=‖uh t y‖^2/(Rm/2):=dL (sN _) (by positivity) hy.1.le;have h2:=mL D (iV g.le);linarith [show (J-1)⁻¹*(‖uh t y‖^2/(Rm/2))=(J-1)⁻¹/(Rm/2)*‖uh t y‖^2 by ring]
       exact (mL u3 (by positivity)).trans_eq (by ring)
     have P:Ig (λ y:R3=>(3/J₀)*∫ x':R3,r (x',y)) vl:=hh.integral_prod_right.const_mul _;have u8:∀ y∈Y,(c_6/64)*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1)) <= (3/J₀)*∫ x':R3,r (x',y):=λ y hy=>by
      have hk:Ig (λ x':R3=>r (x',y)) vl:=by
       have hmeas_x':AM (λ x':R3=>r (x',y)) vl:=by dsimp only [r];have D:Mb (λ x':R3=>(cB (0:R3) j).indicator (λ z=>(4/3)*la J Rm z) (x'-y)):=((mC.mul (wN u0 e)).indicator mB).comp (m0.sub mC);exact (D.aM.mul (huh_int6 t ht).aM).mul aestronglyMeasurable_const
       have uq:Ig (λ x':R3=>((4/3)*C_u'^6*‖uh t y‖^2) *(cB (0:R3) j).indicator (la J Rm) (x'-y)) vl:=(X.comp_sub_right y).const_mul _;refine uq.mono' hmeas_x' (aA _ λ x'=>?_);dsimp only [r]
       by_cases hc:x'-y∈cB (0:R3) j
       ·rw[s1 hc,s1 hc]
        have p7:0<=la J Rm (x'-y):=wm hJ₀ hJ e (by simpa [mmC,dZR] using hc);rw[rN (mN (mN (mN (by norm_num) p7) (by positivity)) (sN _))];have uo:‖uh t x'‖^6<=C_u'^6:=pL (nN _) (hCu' x') 6;nlinarith [mN p7 (sN ‖uh t y‖)]
       ·rw[s0 hc,s0 hc];simp
      have D:(c_6/64)*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1)) <= (∫ x' in B0,‖uh t x'‖^6)*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1)):=mR uy (by positivity);rw[<- integral_mul_const] at D;have h2:∫ x' in B0,‖uh t x'‖^6*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1)) <= ∫ x' in B0,(3/J₀)*r (x',y):=by
       refine setIntegral_mono_ae_restrict ((huh_int6 t ht).iO.mul_const _) (hk.iO.const_mul _) ?_;have ua:∀ᵐ x' ∂(volume.restrict B0),x'≠y:=by
        rw[ae_restrict_iff' ps];have h0:∀ᵐ x':R3 ∂volume,x'≠y:=by rw[ae_iff];simp only[not_not];exact measure_singleton y
        filter_upwards [h0] with x' pc _;exact pc
       filter_upwards [ua,aR ps] with x' ux pc;obtain ⟨va,u4⟩:=uc y hy x' pc;have hc:x'-y∈cB (0:R3) j:=by rw[mmC,dZR];exact u4
       have u2:x'-y≠0:=sub_ne_zero.mpr ux;have px:=kf hJ₀ hJ e u2 u4;have pi:0<‖x-y‖:=lt_trans (by positivity) hy.1;have hj:0<‖x'-y‖:=norm_pos_iff.mpr u2;have pg:(J-1)⁻¹/‖x-y‖<=(3/J₀)*((4/3)*la J Rm (x'-y)):=by
        have ur:(1:RR)/‖x-y‖<=4/‖x'-y‖:=by rw[div_le_div_iff₀ pi hj];linarith
        have v4:(3/J₀)*((4/3)*la J Rm (x'-y))=(4/J₀)*la J Rm (x'-y):=(by ring);rw[v4]
        calc
         (J-1)⁻¹/‖x-y‖=(J-1)⁻¹*(1/‖x-y‖):=by ring
         _<=(J-1)⁻¹*(4/‖x'-y‖):=mL ur (iV g.le)
         _=(4/J₀)*(J₀/((J-1)*‖x'-y‖)):=by field_simp [g.ne',hj.ne',(show (0:RR) < J₀ by linarith).ne']
         _<=(4/J₀)*la J Rm (x'-y):=mL px (by positivity)
       dsimp only [r];rw[s1 hc,pow_one]
       calc
        ‖uh t x'‖^6*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖))
         = ((J-1)⁻¹/‖x-y‖)*(‖uh t x'‖^6*‖uh t y‖^2):=by ring
        _<=((3/J₀)*((4/3)*la J Rm (x'-y)))*(‖uh t x'‖^6*‖uh t y‖^2):=
          mR pg (by positivity)
        _=(3/J₀)*((4/3)*la J Rm (x'-y)*‖uh t x'‖^6*‖uh t y‖^2):=by ring
      have h3:∫ x' in B0,(3/J₀)*r (x',y)<=(3/J₀)*∫ x':R3,r (x',y):=by rw[iCM];refine mL (setIntegral_le_integral hk (aA _ λ x'=>?_)) (by positivity);dsimp only [r];exact mN (mN (Set.indicator_nonneg (λ z hz=>mN (by norm_num) (wm hJ₀ hJ e (by simpa [mmC,dZR] using hz))) _) (by positivity)) (sN _)
      exact D.trans (h2.trans h3)
     calc
      ∫ y in Y,(c_6/64)*((J-1)⁻¹*(‖uh t y‖^2/‖x-y‖^1))
       <= ∫ y in Y,(3/J₀)*∫ x':R3,r (x',y):=
        sM pf P.iO h6 u8
      _<=∫ y,(3/J₀)*∫ x':R3,r (x',y):=
        setIntegral_le_integral P (aA _ λ y=>mN (by positivity)
         (iNn λ x'=>mN (mN (Set.indicator_nonneg (λ z hz=>mN (by norm_num)
          (wm hJ₀ hJ e (by simpa [mmC,dZR] using hz))) _) (by positivity)) (sN _)))
      _=(3/J₀)*∫ y,∫ x':R3,r (x',y):=iCM _ _
    have pz:0 < c_6/64:=(by positivity);have us:=(le_div_iff₀' pz).mpr pl;refine us.trans_eq ?_;field_simp [hc6.ne',(show (0:RR) < J₀ by linarith).ne'];ring
   have hv:∀ x:R3,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2) <= H.indicator (g2 (uh t)) x*d t+g2 (uh t) x*(u t+(192/c_6)*J₀⁻¹*w t):=λ x=>by
    by_cases hxout:x∈H
    ·rw[s1 hxout]
     have D:=B t ht x;have h2:=wT (uh:=uh t) 1 (by positivity) T (huh_int2 t ht) m hu x;have h3:(J-1)⁻¹*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},‖uh t y‖^2/‖x-y‖^1<=d t:=mL h2 (iV g.le);have u3:=mL (D.trans h3) (qq (uh t) x);have v6:0<=g2 (uh t) x*(u t+(192/c_6)*J₀⁻¹*w t):=mN (qq _ _) (aD (hg t) (mN (by positivity) (Q t)));linarith
    ·have un:x∈h9:=by simp only[H,h9,mem_setOf_eq,not_lt] at hxout ⊢;exact hxout
     rw[s0 hxout,zero_mul,zero_add];refine mL ?_ (qq (uh t) x);set p5:={y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹};set Y:={y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=c};set p6:={y:R3 | c<‖x-y‖/\‖x-y‖<=M⁻¹};have h6:MsS Y:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have pa:MsS p6:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have pu:p5=Y ∪ p6:=by
      ext y;simp only[p5,Y,p6,mem_setOf_eq,mem_union];constructor
      ·rintro ⟨D,h2⟩
       by_cases hle:‖x-y‖<=c
       ·exact Or.inl ⟨D,hle⟩
       ·exact Or.inr ⟨lt_of_not_ge hle,h2⟩
      ·rintro (⟨D,h2⟩ | ⟨D,h2⟩)
       ·exact ⟨D,h2.trans G⟩
       ·exact ⟨v.trans D,h2⟩
     have ue:Disjoint Y p6:=Set.disjoint_left.mpr λ y D h2=>not_lt.mpr D.2 h2.1;have p8:∀ A:Set R3,MsS A->(∀ y∈A,Rm/2<‖x-y‖) -> I0 (λ y:R3=>‖uh t y‖^2/‖x-y‖^1) A vl:=λ A hAm ub=>by
      have V:AM (λ y:R3=>(‖x-y‖^1)⁻¹) vl:=(((cC.sub c0).n.pow 1).ms.inv).aM;have W:AM (λ y:R3=>‖uh t y‖^2/‖x-y‖^1) vl:=by
       have D:AM (λ y:R3=>‖uh t y‖^2*(‖x-y‖^1)⁻¹) vl:=(huh_int2 t ht).aM.mul V;simpa only [div_eq_mul_inv] using D
      refine ((huh_int2 t ht).iO.div_const (Rm/2)).mono' W.restrict ?_;filter_upwards [aR hAm] with y hy;rw[rN (by positivity),pow_one];exact dL (sN _) (by positivity) (ub y hy).le
     have pd:(J-1)⁻¹*∫ y in p5,‖uh t y‖^2/‖x-y‖^1 = (J-1)⁻¹*(∫ y in Y,‖uh t y‖^2/‖x-y‖^1) +(J-1)⁻¹*(∫ y in p6,‖uh t y‖^2/‖x-y‖^1):=by rw[pu,setIntegral_union ue pa (p8 Y h6 λ _ h=>h.1) (p8 p6 pa λ _ h=>v.trans h.1),mul_add]
     have ut:(J-1)⁻¹*(∫ y in p6,‖uh t y‖^2/‖x-y‖^1)<=u t:=mL (wT (uh:=uh t) 1 U G (huh_int2 t ht) R ui x) (iV g.le);linarith [B t ht x,pd,uj x un,ut]
   have pe:Ig (λ x:R3=>H.indicator (g2 (uh t)) x*d t +g2 (uh t) x*(u t+(192/c_6)*J₀⁻¹*w t)) vl:=(((hg2_int t ht).indicator he).mul_const _).add ((hg2_int t ht).mul_const _)
   by_cases hint_x:Ig (λ x:R3=>g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)) vl
   ·have hm:=iE hint_x pe hv
    rw[iA (((hg2_int t ht).indicator he).mul_const _) ((hg2_int t ht).mul_const _),integral_mul_const,integral_mul_const,integral_indicator he] at hm;have D:(∫ x in H,g2 (uh t) x)*d t<=η^2*d t:=mR (hg2_out t ht) (I t);have h2:(∫ x,g2 (uh t) x)*(u t+(192/c_6)*J₀⁻¹*w t) <= (3*E)*(u t+(192/c_6)*J₀⁻¹*w t):=mR (hg2_bd t ht) (aD (hg t) (mN (by positivity) (Q t)));have h3:(3*E)*(u t+(192/c_6)*J₀⁻¹*w t)=(3*E)*u t+(576*E/c_6)*J₀⁻¹*w t:=(by ring);linarith [hm,D,h2,h3]
   ·rw[integral_undef hint_x]
    exact aD (aD (mN (sN _) (I t)) (mN (by positivity) (hg t))) (mN (by positivity) (Q t))
  have u1:I0 (λ t:RR=>η^2*d t+(3*E)*u t+(576*E/c_6)*J₀⁻¹*w t) (Icc a b):=((C.const_mul _).add (Z.const_mul _)).add (hBI_int.const_mul _);have p3:∫ t in Icc a b,(η^2*d t+(3*E)*u t+(576*E/c_6)*J₀⁻¹*w t) <= (16*C_DD+48*E*C_DD+16*3*E*C_DD*(64*4096/c_6))*((η^2+J₀^2/J)*(M^(-3:ℤ)+K)) +(576*E/c_6)*J₀⁻¹*BI:=by
   have pt:I0 (λ t:RR=>η^2*d t+(3*E)*u t) (Icc a b):=(C.const_mul _).add (Z.const_mul _);have v1:∫ t in Icc a b,η^2*d t=η^2*∫ t in Icc a b,d t:=iCM _ _;have v0:∫ t in Icc a b,(3*E)*u t=(3*E)*∫ t in Icc a b,u t:=iCM _ _;have uz:∫ t in Icc a b,(576*E/c_6)*J₀⁻¹*w t=(576*E/c_6)*J₀⁻¹*BI:=iCM _ _;rw[iA pt (hBI_int.const_mul _),iA (C.const_mul _) (Z.const_mul _),v1,v0,uz];have D:=mL hf (sN η);have h2:=mL pr (by positivity:(0:RR)<=3*E);have h3:0<=(16*3*E*C_DD*(64*4096/c_6))*((η^2+J₀^2/J)*(M^(-3:ℤ)+K)):=(by positivity);have h4:0<=16*C_DD*(J₀^2/J)*(M^(-3:ℤ)+K):=by positivity
   have h5:0<=48*E*C_DD*η^2*(M^(-3:ℤ)+K):=(by positivity);linarith
  by_cases hint_t:I0 (λ t:RR=>∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)) (Icc a b)
  ·exact (sM hint_t u1 mI hw).trans p3
  ·rw[integral_undef hint_t]
   have h8:0<=BI:=sIN mI λ t _=>Q t;exact aD (by positivity) (mN (by positivity) h8)
 ·
  push Not at hcase;have uk:1<=(64*4096/c_6)*η^2:=by
   have um:η^6<=η^2:=by
    have D:η^4<=1:=pow_le_one₀ hη.le hη1;nlinarith [sN η]
   have D:c_6/2<32*4096*η^2:=lT hcase (by linarith);rw[div_mul_eq_mul_div,one_le_div hc6];linarith
  have hw:∀ t∈Icc a b,∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)<=(3*E)*d t:=λ t ht=>by
   by_cases hint_x:Ig (λ x:R3=>g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)) vl
   ·calc
     ∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)
      <= ∫ x,g2 (uh t) x*d t:=iE hint_x ((hg2_int t ht).mul_const _) λ x=>
       mL ((B t ht x).trans
        (mL (wT (uh:=uh t) 1 (by positivity) T (huh_int2 t ht) m hu x)
         (iV g.le))) (qq (uh t) x)
     _=(∫ x,g2 (uh t) x)*d t:=integral_mul_const _ _
     _<=(3*E)*d t:=mR (hg2_bd t ht) (I t)
   ·rw[integral_undef hint_x];exact mN (by positivity) (I t)
  have h8:0<=BI:=sIN mI λ t _=>Q t;have p3:∫ t in Icc a b,(3*E)*d t <= (16*C_DD+48*E*C_DD+16*3*E*C_DD*(64*4096/c_6))*((η^2+J₀^2/J)*(M^(-3:ℤ)+K)) +(576*E/c_6)*J₀⁻¹*BI:=by
   rw[iCM];have D:(3*E)*∫ t in Icc a b,d t<=16*3*E*C_DD*(M^(-3:ℤ)+K)*1:=by
    have:=mL hf (by positivity:(0:RR)<=3*E);linarith
   have h2:16*3*E*C_DD*(M^(-3:ℤ)+K)*1 <= 16*3*E*C_DD*(M^(-3:ℤ)+K)*((64*4096/c_6)*η^2):=mL uk (by positivity);have h3:0<=(16*C_DD+48*E*C_DD)*((η^2+J₀^2/J)*(M^(-3:ℤ)+K)):=(by positivity);have h4:0<=(16*3*E*C_DD*(64*4096/c_6))*((J₀^2/J)*(M^(-3:ℤ)+K)):=by positivity
   have h5:0<=(576*E/c_6)*J₀⁻¹*BI:=mN (by positivity) h8;linarith
  by_cases hint_t:I0 (λ t:RR=>∫ x,g2 (uh t) x*(∫ y,|qd J Rm (q7 δ (x-y))| * ‖uh t y‖^2)) (Icc a b)
  ·exact (sM hint_t (C.const_mul _) mI hw).trans p3
  ·rw[integral_undef hint_t];exact aD (by positivity) (mN (by positivity) h8)
end
end OMA.FLIMH1
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
def pdc (j:F3) (f:C3) (x:R3):CC:=fderiv RR f x (e3 j)
def rho (u:C3) (x:R3):RR:=‖u x‖^2
def mom (u:C3) (j:F3) (x:R3):RR:=(sR (u x)*pdc j u x).im
def qJ (u:C3) (j k:F3) (x:R3):RR:=
 (1/2)*pd j (pd k (rho u)) x-2*(sR (pdc j u x)*pdc k u x).re
def qg (u:C3) (x:R3):CC:=((‖u x‖^4:RR):CC)*u x
lemma q5 {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:HC f) (v:R3):HC (λ x=>fderiv RR f x v):=
 (a.fderiv RR).comp_left (g:=λ L:R3 →L[RR] F=>L v) rfl
lemma qc {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} {n:ℕ} (a:CD RR (n+1:ℕ) f) (v:R3):CD RR n (λ x=>fderiv RR f x v):=
 (a.fderiv_right (m:=n) (by exact_mod_cast le_rfl)).clm_apply dC
lemma q3 {F:Type*} [NormedAddCommGroup F] [NormedSpace RR F] {f:R3->F} (a:CD RR ∞ f) (v:R3):CD RR ∞ (λ x=>fderiv RR f x v):=
 (a.fderiv_right (m:=∞) (by simp)).clm_apply dC
lemma kO {f g:R3->RR} {x:R3} (b:DA RR f x) (a:DA RR g x) (j:F3):pd j (λ y=>f y+g y) x=pd j f x+pd j g x:=by simp only[pd,fderiv_fun_add b a,ContinuousLinearMap.add_apply]
lemma kZ {f g:R3->RR} {x:R3} (b:DA RR f x) (a:DA RR g x) (j:F3):pd j (λ y=>f y-g y) x=pd j f x-pd j g x:=by simp only[pd,fderiv_fun_sub b a,ContinuousLinearMap.sub_apply]
lemma vI {f:R3->RR} {x:R3} (c:RR) (a:DA RR f x) (j:F3):pd j (λ y=>c*f y) x=c*pd j f x:=by simp only[pd,fderiv_const_mul a,ContinuousLinearMap.smul_apply,sE]
lemma vF {f g:R3->RR} {x:R3} (b:DA RR f x) (a:DA RR g x) (j:F3):pd j (λ y=>f y*g y) x=pd j f x*g x+f x*pd j g x:=by
 have h:fderiv RR (λ y=>f y*g y) x=f x • fderiv RR g x+g x • fderiv RR f x:=(b.hasFDerivAt.mul a.hasFDerivAt).fderiv;simp only[pd,h,add_apply,smul_apply,sE];ring
lemma kn {a:Type*} (s:Finset a) {f:a->R3->RR} {x:R3} (b:∀ i∈s,DA RR (f i) x) (j:F3):pd j (λ y=>∑ i∈s,f i y) x=∑ i∈s,pd j (f i) x:=by simp only[pd,fderiv_fun_sum b,sum_apply]
lemma j1 {f:R3->RR} {x:R3} (h:ContDiffAt RR 2 f x) (j k:F3):pd j (pd k f) x=pd k (pd j f) x:=by
 have e:=h.isSymmSndFDerivAt (by simp);have g:∀ a b:F3,pd a (pd b f) x=fderiv RR (fderiv RR f) x (e3 a) (e3 b):=λ a b=>by
  have c:DA ℝ (fderiv ℝ f) x:=(h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp);have d:fderiv RR (λ y=>fderiv RR f y (e3 b)) x = (ContinuousLinearMap.apply RR RR (e3 b)).comp (fderiv RR (fderiv RR f) x):=((ContinuousLinearMap.apply RR RR (e3 b)).hasFDerivAt.comp x c.hasFDerivAt).fderiv;change fderiv ℝ (λ y=>fderiv ℝ f y (e3 b)) x (e3 a)=_;rw[d];rfl
 rw[g j k,g k j,e.eq (e3 j) (e3 k)]
lemma ko {f:C3} {x:R3} (h:ContDiffAt RR 2 f x) (j k:F3):pdc j (pdc k f) x=pdc k (pdc j f) x:=by
 have e:=h.isSymmSndFDerivAt (by simp);have g:∀ a b:F3,pdc a (pdc b f) x=fderiv RR (fderiv RR f) x (e3 a) (e3 b):=λ a b=>by
  have c:DA ℝ (fderiv ℝ f) x:=(h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp);have d:fderiv RR (λ y=>fderiv RR f y (e3 b)) x = (ContinuousLinearMap.apply RR CC (e3 b)).comp (fderiv RR (fderiv RR f) x):=((ContinuousLinearMap.apply RR CC (e3 b)).hasFDerivAt.comp x c.hasFDerivAt).fderiv;change fderiv ℝ (λ y=>fderiv ℝ f y (e3 b)) x (e3 a)=_;rw[d];rfl
 rw[g j k,g k j,e.eq (e3 j) (e3 k)]
lemma qN {u:C3} (d:CD RR 2 u) (x:R3):Δ u x=∑ j,pdc j (pdc j u) x:=by
 have c:=congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (F3) RR)) x;rw[c];refine fSC rfl λ j _=>?_;rw[EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply];have a:CD RR 1 (fderiv RR u):=d.fderiv_right (m:=1) (by norm_num);have b:fderiv RR (λ y=>fderiv RR u y (e3 j)) x = (ContinuousLinearMap.apply RR CC (e3 j)).comp (fderiv RR (fderiv RR u) x):=((ContinuousLinearMap.apply RR CC (e3 j)).hasFDerivAt.comp x (a.df (by simp) x).hasFDerivAt).fderiv;change fderiv ℝ (fderiv ℝ u) x (e3 j) (e3 j)=fderiv ℝ (λ y=>fderiv ℝ u y (e3 j)) x (e3 j);rw[b];rfl
lemma wS {f:R3->RR} {x y:R3} (b:DA RR f (x-y)) (k:F3):pd k (λ z=>f (z-y)) x=pd k f (x-y):=by
 have a:fderiv RR (λ z=>f (z-y)) x=(fderiv RR f (x-y)).comp (ContinuousLinearMap.id RR R3):=(b.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).fderiv;change fderiv ℝ (λ z=>f (z-y)) x (e3 k)=_;rw[a];rfl
lemma kR {f:R3->RR} {x y:R3} (c:DA RR f (x-y)) (k:F3):pd k (λ z=>f (x-z)) y=- pd k f (x-y):=by
 have b:HasFDerivAt (λ z:R3=>x-z) (0-ContinuousLinearMap.id RR R3) y:=(hasFDerivAt_const x y).sub (hasFDerivAt_id y);rw[zero_sub] at b;have a:HasFDerivAt (λ z:R3=>f (x-z)) ((fderiv RR f (x-y)).comp (-ContinuousLinearMap.id RR R3)) y:=c.hasFDerivAt.comp y b;change fderiv ℝ (λ z=>f (x-z)) y (e3 k)=_;rw[a.fderiv];simp[pd]
lemma km {f:C3} {x y:R3} (c:DA RR f (x-y)) (k:F3):pdc k (λ z=>f (x-z)) y=- pdc k f (x-y):=by
 have b:HasFDerivAt (λ z:R3=>x-z) (0-ContinuousLinearMap.id RR R3) y:=(hasFDerivAt_const x y).sub (hasFDerivAt_id y);rw[zero_sub] at b;have a:HasFDerivAt (λ z:R3=>f (x-z)) ((fderiv RR f (x-y)).comp (-ContinuousLinearMap.id RR R3)) y:=c.hasFDerivAt.comp y b;change fderiv ℝ (λ z=>f (x-z)) y (e3 k)=_;rw[a.fderiv];simp[pdc]
lemma kM {g f:R3->RR} (y:CD RR 1 g) (x:HC g) (z:CD RR 1 f) (j:F3) (w:R3):∫ s:RR,g (w+s • e3 j)*pd j f (w+s • e3 j) = - ∫ s:RR,pd j g (w+s • e3 j)*f (w+s • e3 j):=by
 have k:Cn (pd j g):=(y.continuous_fderiv (by simp)).clm_apply cC;have m:Cn (pd j f):=(z.continuous_fderiv (by simp)).clm_apply cC;have h:HC (pd j g):=q5 x (e3 j);have e:∀ s:RR,HD (λ r:RR=>w+r • e3 j) (e3 j) s:=λ s=>by simpa using (hDI s).smul_const (e3 j) |>.const_add w
 have c:Cn (λ s:RR=>w+s • e3 j):=cC.add (c0.smul cC);have d:∀ {φ:R3->RR},HC φ -> HC (λ s:RR=>φ (w+s • e3 j)):=λ {φ} hφ=>by
  obtain ⟨R,u⟩:=hφ.isBounded.subset_closedBall (0:R3);refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-(max R 0+‖w‖)) (b:=max R 0+‖w‖)) ?_;intro s t;have p:‖w+s • e3 j‖<=R:=by simpa [mmC,dZR] using u (subset_tsupport φ t)
  have q:|s|<=‖w+s • e3 j‖+‖w‖:=by
   have n:‖e3 j‖=1:=(by simp[e3]);have v:|s|=‖s • e3 j‖:=by rw[norm_smul,rA,n,mul_one]
   calc
    |s|=‖(w+s • e3 j)-w‖:=by rw[v];congr 1;abel
    _<=‖w+s • e3 j‖+‖w‖:=norm_sub_le _ _
  exact abs_le.mp (by linarith [l1 R 0])
 exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable (λ s _=>(y.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (e s)) (λ s _=>(z.df (by simp) _).hasFDerivAt.comp_hasDerivAt s (e s)) (((y.cn.comp c).mul (m.comp c)).iC (d x).mul_right) (((k.comp c).mul (z.cn.comp c)).iC (d h).mul_right) (((y.cn.comp c).mul (z.cn.comp c)).iC (d x).mul_right)
lemma wi {g f:R3->RR} (u:CD RR 1 g) (t:HC g) (v:CD RR 1 f) (j:F3):∫ x,g x*pd j f x=- ∫ x,pd j g x*f x:=by
 have m:Cn (pd j g):=(u.continuous_fderiv (by simp)).clm_apply cC;have n:Cn (pd j f):=(v.continuous_fderiv (by simp)).clm_apply cC;have h:HC (pd j g):=q5 t (e3 j);have e:Ig (λ x:R3=>g x*pd j f x) vl:=(u.cn.mul n).iC t.mul_right;have d:Ig (λ x:R3=>pd j g x*f x) vl:=(m.mul v.cn).iC h.mul_right;let a:R3 ≃ᵐ RR × (Fin 2->RR):=(MeasurableEquiv.toLp 2 (F3->RR)).symm.trans (MeasurableEquiv.piFinSuccAbove (λ _:F3=>RR) j);have p:MeasurePreserving a (vl:Measure R3) ((vl:Measure RR).prod vl):=(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (F3)).trans (volume_preserving_piFinSuccAbove (λ _:F3=>RR) j);have b:∀ (F:R3->RR),Ig F vl -> ∫ x,F x=∫ y:Fin 2->RR,∫ s:RR,F (a.symm (s,y)):=λ F hF=>by rw[<- p.symm.integral_comp a.symm.measurableEmbedding F];exact integral_prod_symm _ ((p.symm.integrable_comp_emb a.symm.measurableEmbedding).mpr hF)
 rw[b _ e,b _ d,<- integral_neg];refine integral_congr_ae (oF λ y=>?_);have c:∀ s:RR,a.symm (s,y)=a.symm (0,y)+s • e3 j:=λ s=>by
  ext i;dsimp only [a,MeasurableEquiv.trans_symm,MeasurableEquiv.trans_apply,MeasurableEquiv.symm_symm,MeasurableEquiv.coe_toLp,MeasurableEquiv.piFinSuccAbove_symm_apply];simp only[WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,sE]
  by_cases hij:i=j
  ·subst hij;simp[e3]
  ·obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hij;simp[e3,Fin.succAbove_ne]
 have r:(λ s:RR=>g (a.symm (s,y))*pd j f (a.symm (s,y))) = λ s=>g (a.symm (0,y)+s • e3 j)*pd j f (a.symm (0,y)+s • e3 j):=funext λ s=>by rw[c s]
 have q:(λ s:RR=>pd j g (a.symm (s,y))*f (a.symm (s,y))) = λ s=>pd j g (a.symm (0,y)+s • e3 j)*f (a.symm (0,y)+s • e3 j):=funext λ s=>by rw[c s]
 dsimp only;rw[r,q];exact kM u t v j (a.symm (0,y))
lemma vk {g f:C3} (u:CD RR 1 g) (t:HC g) (v:CD RR 1 f) (j:F3):∫ x,g x*pdc j f x=- ∫ x,pdc j g x*f x:=by
 have q:∀ (h:C3),CD RR 1 h->∀ x,(pdc j h x).re=pd j (λ y=>(h y).re) x:=λ h hh x=>by
  have m:=(Complex.reCLM.hasFDerivAt.comp x (hh.df (by simp) x).hasFDerivAt).fderiv;change (fderiv ℝ h x (e3 j)).re=fderiv ℝ (zR ∘ h) x (e3 j);rw[m];rfl
 have r:∀ (h:C3),CD RR 1 h->∀ x,(pdc j h x).im=pd j (λ y=>(h y).im) x:=λ h hh x=>by
  have m:=(Complex.imCLM.hasFDerivAt.comp x (hh.df (by simp) x).hasFDerivAt).fderiv;change (fderiv ℝ h x (e3 j)).im=fderiv ℝ (zI ∘ h) x (e3 j);rw[m];rfl
 have c:CD RR 1 (λ x=>(g x).re):=Complex.reCLM.contDiff.comp u;have d:CD RR 1 (λ x=>(g x).im):=Complex.imCLM.contDiff.comp u;have e:CD RR 1 (λ x=>(f x).re):=Complex.reCLM.contDiff.comp v;have k:CD RR 1 (λ x=>(f x).im):=Complex.imCLM.contDiff.comp v;have a:HC (λ x=>(g x).re):=t.comp_left Complex.zero_re;have b:HC (λ x=>(g x).im):=t.comp_left Complex.zero_im;have p:Ig (λ x:R3=>g x*pdc j f x) vl:=(u.cn.mul ((v.continuous_fderiv (by simp)).clm_apply cC)).iC t.mul_right;have n:Ig (λ x:R3=>pdc j g x*f x) vl:=(((u.continuous_fderiv (by simp)).clm_apply cC).mul v.cn).iC (q5 t (e3 j)).mul_right;have s:∀ (F G:R3->RR),CD RR 1 F->HC F -> CD RR 1 G -> Ig (λ x=>F x*pd j G x) vl/\Ig (λ x=>pd j F x*G x) vl:=λ F G hF hsF hG=>⟨(hF.cn.mul ((hG.continuous_fderiv (by simp)).clm_apply cC)).iC hsF.mul_right,(((hF.continuous_fderiv (by simp)).clm_apply cC).mul hG.cn).iC (q5 hsF (e3 j)).mul_right⟩;apply Complex.ext
 ·rw[Complex.neg_re,<- Complex.reCLM_apply,<- Complex.reCLM_apply,<- Complex.reCLM.integral_comp_comm p,<- Complex.reCLM.integral_comp_comm n]
  simp only[Complex.reCLM_apply,zMr,q g u,r g u,q f v,r f v];rw[integral_sub (s _ _ c a e).1 (s _ _ d b k).1,integral_sub (s _ _ c a e).2 (s _ _ d b k).2,wi c a e j,wi d b k j];ring
 ·rw[Complex.neg_im,<- Complex.imCLM_apply,<- Complex.imCLM_apply,<- Complex.imCLM.integral_comp_comm p,<- Complex.imCLM.integral_comp_comm n]
  simp only[Complex.imCLM_apply,Complex.mul_im,q g u,r g u,q f v,r f v];rw[iA (s _ _ c a k).1 (s _ _ d b e).1,iA (s _ _ c a k).2 (s _ _ d b e).2,wi c a k j,wi d b e j];ring
lemma kv {p h:R3->RR} (q:CD RR 3 p) (m:HC p) (r:CD RR 3 h) (j k:F3):∫ x,p x*pd k (pd j (pd k h)) x=- ∫ x,pd k (pd j (pd k p)) x*h x:=by
 have a:CD RR 2 (pd k p):=qc (n:=2) q (e3 k);have b:CD RR 1 (pd j (pd k p)):=qc (n:=1) a (e3 j);have d:CD RR 2 (pd k h):=qc (n:=2) r (e3 k);have g:CD RR 1 (pd j (pd k h)):=qc (n:=1) d (e3 j);have c:HC (pd k p):=q5 m (e3 k);have e:HC (pd j (pd k p)):=q5 c (e3 j);rw[wi (q.of_le (by norm_num)) m g k,wi (a.of_le (by norm_num)) c (d.of_le (by norm_num)) j,wi b e (r.of_le (by norm_num)) k];ring
lemma j2 {f g:R3->RR} (L:CD RR 3 f) (K:CD RR 3 g) (j k m:F3) (x:R3):pd m (pd k (pd j (λ y=>f y*g y))) x = f x*pd m (pd k (pd j g)) x +(pd m f x*pd k (pd j g) x+pd k f x*pd m (pd j g) x+pd j f x*pd m (pd k g) x +pd m (pd k f) x*pd j g x+pd m (pd j f) x*pd k g x+pd k (pd j f) x*pd m g x +pd m (pd k (pd j f)) x*g x):=by
 have h:∀ a,CD RR 2 (pd a f):=λ a=>qc (n:=2) L (e3 a);have e:∀ a,CD RR 2 (pd a g):=λ a=>qc (n:=2) K (e3 a);have H:∀ a b,CD RR 1 (pd b (pd a f)):=λ a b=>qc (n:=1) (h a) (e3 b);have G:∀ a b,CD RR 1 (pd b (pd a g)):=λ a b=>qc (n:=1) (e a) (e3 b);have J:pd j (λ y=>f y*g y)=λ y=>pd j f y*g y+f y*pd j g y:=funext λ y=>vF (L.df (by norm_num) y) (K.df (by norm_num) y) j;have I:pd k (pd j (λ y=>f y*g y))=λ y=>(pd k (pd j f) y*g y+pd j f y*pd k g y)+(pd k f y*pd j g y+f y*pd k (pd j g) y):=by ext y;rw[J];have w:=(h j).df (by norm_num) y;have v:=K.df (by norm_num) y;have u:=L.df (by norm_num) y;have t:=(e j).df (by norm_num) y;rw[kO (show DA ℝ (λ z=>pd j f z*g z) y from w.mul v) (show DA RR (λ z=>f z*pd j g z) y from u.mul t) k,vF w v k,vF u t k]
 rw[I];have F:=L.df (by norm_num) x;have E:=K.df (by norm_num) x;have s:=(h j).df (by norm_num) x;have r:=(h k).df (by norm_num) x;have q:=(e j).df (by norm_num) x;have p:=(e k).df (by norm_num) x;have d:=(H j k).df (by simp) x;have c:=(G j k).df (by simp) x;have D:DA RR (λ y=>pd k (pd j f) y*g y) x:=d.mul E;have C:DA RR (λ y=>pd j f y*pd k g y) x:=s.mul p;have B:DA RR (λ y=>pd k f y*pd j g y) x:=r.mul q;have A:DA RR (λ y=>f y*pd k (pd j g) y) x:=F.mul c;rw[kO (show DA ℝ (λ y=>pd k (pd j f) y*g y+pd j f y*pd k g y) x from D.add C) (show DA RR (λ y=>pd k f y*pd j g y+f y*pd k (pd j g) y) x from B.add A) m,kO D C m,kO B A m,vF d E m,vF s p m,vF r q m,vF F c m];ring
def qv:ContDiffBump (0:R3) where
 rIn:=1
 rOut:=2
 rIn_pos:=one_pos
 rIn_lt_rOut:=by norm_num
def q1 (R:RR) (x:R3):RR:=qv (R⁻¹ • x)
lemma q4 (R:RR):CD RR ∞ (q1 R):=
 (qv.contDiff (n:=(⊤:ℕ∞))).comp (dI.const_smul R⁻¹)
lemma qt (R:RR) (x:R3):0<=q1 R x:=qv.nonneg
lemma qP (R:RR) (x:R3):q1 R x<=1:=qv.le_one
lemma wC {R:RR} (a:0 < R) {x:R3} (b:‖x‖<=R):q1 R x=1:=by apply qv.one_of_mem_closedBall;simp only[qv,mmC,dZR,norm_smul,rA,abs_inv,aOP a,inv_mul_le_iff₀ a,mul_one];exact b
lemma qz {R:RR} (a:0 < R) {x:R3} (hx:2*R<=‖x‖):q1 R x=0:=by apply qv.zero_of_le_dist;simp only[qv,dZR,norm_smul,rA,abs_inv,aOP a,le_inv_mul_iff₀ a];linarith
lemma qb {R:RR} (b:0 < R):HC (q1 R):=by
 refine HasCompactSupport.of_support_subset_isCompact (iB (0:R3) (2*R)) ?_;intro x a;simp only[mmC,dZR]
 by_contra hgt;push Not at hgt;exact a (qz b hgt.le)
lemma vV {R:RR} (j:F3) (x:R3):pd j (q1 R) x=R⁻¹*pd j qv (R⁻¹ • x):=by
 have c:HasFDerivAt (λ y:R3=>R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id RR R3) x:=(hasFDerivAt_id x).const_smul R⁻¹;have b:=((qv.contDiff (n:=(⊤:ℕ∞))).df (by simp) (R⁻¹ • x)).hasFDerivAt;have a:HasFDerivAt (λ y:R3=>qv (R⁻¹ • y)) _ x:=b.comp x c;change fderiv ℝ (λ y=>qv (R⁻¹ • y)) x (e3 j)=_;rw[a.fderiv];simp[pd,map_smul,sE]
lemma vv {R:RR} (j k:F3) (x:R3):pd k (pd j (q1 R)) x=R⁻¹^2*pd k (pd j qv) (R⁻¹ • x):=by
 have b:pd j (q1 R)=λ y=>R⁻¹*pd j qv (R⁻¹ • y):=funext (vV j);rw[b];have c:=q3 (qv.contDiff (n:=(⊤:ℕ∞))) (e3 j);have e:HasFDerivAt (λ y:R3=>R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id RR R3) x:=(hasFDerivAt_id x).const_smul R⁻¹;have d:=(c.df (by simp) (R⁻¹ • x)).hasFDerivAt;have a:HasFDerivAt (λ y:R3=>R⁻¹*pd j qv (R⁻¹ • y)) _ x:=(d.comp x e).const_mul R⁻¹;change fderiv ℝ (λ y=>R⁻¹*pd j qv (R⁻¹ • y)) x (e3 k)=_;rw[a.fderiv];simp only[smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,sE,pd];ring_nf;rfl
lemma ks {R:RR} (j k m:F3) (x:R3):pd m (pd k (pd j (q1 R))) x=R⁻¹^3*pd m (pd k (pd j qv)) (R⁻¹ • x):=by
 have b:pd k (pd j (q1 R))=λ y=>R⁻¹^2*pd k (pd j qv) (R⁻¹ • y):=funext (vv j k);rw[b];have c:=q3 (q3 (qv.contDiff (n:=(⊤:ℕ∞))) (e3 j)) (e3 k);have e:HasFDerivAt (λ y:R3=>R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id RR R3) x:=(hasFDerivAt_id x).const_smul R⁻¹;have d:=(c.df (by simp) (R⁻¹ • x)).hasFDerivAt;have a:HasFDerivAt (λ y:R3=>R⁻¹^2*pd k (pd j qv) (R⁻¹ • y)) _ x:=(d.comp x e).const_mul (R⁻¹^2);change fderiv ℝ (λ y=>R⁻¹^2*pd k (pd j qv) (R⁻¹ • y)) x (e3 m)=_;rw[a.fderiv];simp only[smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,sE,pd];ring_nf;rfl
lemma zM:∃ M:RR,0 < M/\∀ (R:RR),0 < R->∀ (j k m:F3) (x:R3),|pd j (q1 R) x|<=M/R /\ |pd k (pd j (q1 R)) x|<=M/R^2 /\ |pd m (pd k (pd j (q1 R))) x|<=M/R^3:=by
 have d:CD RR ∞ qv:=qv.contDiff (n:=(⊤:ℕ∞));have p:∀ j,∃ C:RR,∀ y:R3,|pd j qv y|<=C:=λ j=>by
  obtain ⟨C,e⟩:=(q5 qv.hasCompactSupport (e3 j)).exists_bound_of_continuous (q3 d (e3 j)).cn;exact ⟨C,λ y=>by unfold pd;simpa [rA] using e y⟩
 have h:∀ j k,∃ C:RR,∀ y:R3,|pd k (pd j qv) y|<=C:=λ j k=>by
  obtain ⟨C,e⟩:=(q5 (q5 qv.hasCompactSupport (e3 j)) (e3 k)).exists_bound_of_continuous (q3 (q3 d (e3 j)) (e3 k)).cn;exact ⟨C,λ y=>by unfold pd;simpa [rA] using e y⟩
 have g:∀ j k m:F3,∃ C:RR,∀ y:R3,|pd m (pd k (pd j qv)) y|<=C:=λ j k m=>by
  obtain ⟨C,e⟩:=(q5 (q5 (q5 qv.hasCompactSupport (e3 j)) (e3 k)) (e3 m)).exists_bound_of_continuous (q3 (q3 (q3 d (e3 j)) (e3 k)) (e3 m)).cn;exact ⟨C,λ y=>by unfold pd;simpa [rA] using e y⟩
 choose C1 hC1 using p;choose C2 hC2 using h;choose C3 hC3 using g
 let M:RR:=1+(∑ j,max (C1 j) 0)+(∑ j,∑ k,max (C2 j k) 0) +∑ j,∑ k,∑ m,max (C3 j k m) 0;have s:0<=∑ j,max (C1 j) 0:=fN λ _ _=>lMR _ _;have r:0<=∑ j,∑ k,max (C2 j k) 0:=fN λ _ _=>fN λ _ _=>lMR _ _;have q:0<=∑ j,∑ k,∑ m,max (C3 j k m) 0:=fN λ _ _=>fN λ _ _=>fN λ _ _=>lMR _ _;refine ⟨M,by linarith,λ R hR j k m x=>?_⟩;have z:C1 j<=M:=by
  have:=fK (λ a _=>lMR (C1 a) 0) (f1 j)
  linarith [l1 (C1 j) 0]
 have w:C2 j k<=M:=by
  have u:=fK (f:=λ b:F3=>max (C2 j b) 0) (λ b _=>lMR (C2 j b) 0) (f1 k);have t:=fK (f:=λ a:F3=>∑ b:F3,max (C2 a b) 0) (λ a _=>fN λ b _=>lMR (C2 a b) 0) (f1 j);linarith [l1 (C2 j k) 0]
 have v:C3 j k m<=M:=by
  have u:=fK (f:=λ c:F3=>max (C3 j k c) 0) (λ c _=>lMR (C3 j k c) 0) (f1 m);have t:=fK (f:=λ b:F3=>∑ c:F3,max (C3 j b c) 0) (λ b _=>fN λ c _=>lMR (C3 j b c) 0) (f1 k);have hc:=fK (f:=λ a:F3=>∑ b:F3,∑ c:F3,max (C3 a b c) 0) (λ a _=>fN λ b _=>fN λ c _=>lMR (C3 a b c) 0) (f1 j);linarith [l1 (C3 j k m) 0]
 refine ⟨?_,?_,?_⟩
 ·rw[vV,aM,abs_inv,aOP hR,div_eq_inv_mul]
  exact mL ((hC1 j _).trans z) (iV hR.le)
 ·rw[vv,aM,abs_pow,abs_inv,aOP hR,div_eq_inv_mul,<- inv_pow]
  exact mL ((hC2 j k _).trans w) (pN (iV hR.le) 2)
 ·rw[ks,aM,abs_pow,abs_inv,aOP hR,div_eq_inv_mul,<- inv_pow]
  exact mL ((hC3 j k m _).trans v) (pN (iV hR.le) 3)
lemma qW {E:Type*} [TopologicalSpace E] [MS E] [BorelSpace E] {μ:Measure E} {l:RR} {K:Set E} (e:IsCompact K) (d:MsS K) (g:μ K≠⊤) {F:RR->E->RR} (c:CO (uncurry F) (Icc (-l) l ×ˢ univ)) (h:∀ t∈Icc (-l) l,∀ x:E,x∉K->F t x=0):CO (λ t=>∫ x:E,F t x ∂μ) (Icc (-l) l):=by
 obtain ⟨M,b⟩:=(isCompact_Icc.prod e).exists_bound_of_continuousOn (c.mono (sP Subset.rfl (subset_univ _)));refine MeasureTheory.continuousOn_of_dominated (bound:=indicator K (λ _=>max M 0)) ?_ ?_ ((iOC (hs:=g)).integrable_indicator d) ?_
 ·intro t a
  exact (continuousOn_univ.mp (c.comp (cC.prodMk c0).cO (λ x _=>⟨a,mU x⟩))).aM
 ·intro t a;refine oF λ x=>?_
  by_cases hx:x∈K
  ·simp only[s1 hx];exact (b (t,x) ⟨a,hx⟩).trans (l1 M 0)
  ·simp only[s0 hx,h t a x hx,nZ,le_refl]
 ·refine oF λ x=>c.comp (c0.prodMk cC).cO (λ t a=>⟨a,mU x⟩)
lemma wB {E:Type*} [TopologicalSpace E] [MS E] [BorelSpace E] {z:Measure E} {l:RR} {K:Set E} (r:IsCompact K) (q:MsS K) (u:z K≠⊤) {F F':RR->E->RR} (s:CO (uncurry F) (Icc (-l) l ×ˢ univ)) (p:CO (uncurry F') (Icc (-l) l ×ˢ univ)) (v:∀ t∈Icc (-l) l,∀ x:E,x∉K->F t x=0/\F' t x=0) (w:∀ t∈Ioo (-l) l,∀ x:E,HD (λ τ=>F τ x) (F' t x) t) {t:RR} (y:t∈Ioo (-l) l):HD (λ τ=>∫ x:E,F τ x ∂z) (∫ x:E,F' t x ∂z) t:=by
 let d:RR:=min (t-(-l)) (l-t)/2;have e:0 < d:=div_pos (lt_min (by linarith [y.1]) (by linarith [y.2])) two_pos;have a:Metric.ball t d ⊆ Ioo (-l) l:=λ τ hτ=>by rw[mem_ball,Real.dist_eq,abs_lt] at hτ;have n:d<=(t-(-l))/2:=dLD (min_le_left _ _) (by norm_num);have m:d<=(l-t)/2:=dLD (min_le_right _ _) (by norm_num);exact ⟨by linarith,by linarith⟩
 have b:cB t d ⊆ Icc (-l) l:=λ τ hτ=>by rw[mmC,Real.dist_eq,abs_le] at hτ;have n:d<=(t-(-l))/2:=dLD (min_le_left _ _) (by norm_num);have m:d<=(l-t)/2:=dLD (min_le_right _ _) (by norm_num);exact ⟨by linarith,by linarith⟩
 obtain ⟨M,k⟩:=((iB t d).prod r).exists_bound_of_continuousOn (p.mono (sP b (subset_univ _)));refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t e) (F:=F) (F':=F') (bound:=indicator K (λ _=>max M 0)) ?_ ?_ ?_ ?_ ((iOC (hs:=u)).integrable_indicator q) ?_).2
 ·refine Filter.eventually_of_mem (ball_mem_nhds t e) λ τ hτ=>(continuousOn_univ.mp (s.comp (cC.prodMk c0).cO (λ x _=>⟨Ioo_subset_Icc_self (a hτ),mU x⟩))).aM
 ·have h:Cn (F t):=continuousOn_univ.mp (s.comp (cC.prodMk c0).cO (λ x _=>⟨Ioo_subset_Icc_self y,mU x⟩))
  obtain ⟨j,g⟩:=r.exists_bound_of_continuousOn h.cO;refine ((iOC (C:=max j 0) (hs:=u)).integrable_indicator q).mono' h.aM (oF λ x=>?_)
  by_cases hx:x∈K
  ·simp only[s1 hx];exact (g x hx).trans (l1 j 0)
  ·simp only[s0 hx,(v t (Ioo_subset_Icc_self y) x hx).1,nZ,le_refl]
 ·exact (continuousOn_univ.mp (p.comp (cC.prodMk c0).cO (λ x _=>⟨Ioo_subset_Icc_self y,mU x⟩))).aM
 ·refine oF λ x τ hτ=>?_
  have c:τ∈cB t d:=Metric.ball_subset_closedBall hτ
  by_cases hx:x∈K
  ·simp only[s1 hx];exact (k (τ,x) ⟨c,hx⟩).trans (l1 M 0)
  ·simp only[s0 hx,(v τ (b c) x hx).2,nZ,le_refl]
 ·exact oF λ x τ hτ=>w τ (a hτ) x
lemma zf {E:Type*} [TopologicalSpace E] [MS E] [BorelSpace E] {z:Measure E} {l:RR} {K:Set E} (u:IsCompact K) (s:MsS K) (w:z K≠⊤) {F F':RR->E -> CC} (v:CO (uncurry F) (Icc (-l) l ×ˢ univ)) (r:CO (uncurry F') (Icc (-l) l ×ˢ univ)) (q:∀ t∈Icc (-l) l,∀ x:E,x∉K->F t x=0/\F' t x=0) (y:∀ t∈Ioo (-l) l,∀ x:E,HD (λ τ=>F τ x) (F' t x) t) {t:RR} (A:t∈Ioo (-l) l):HD (λ τ=>∫ x:E,F τ x ∂z) (∫ x:E,F' t x ∂z) t:=by
 have h:=wB u s w (F:=λ τ x=>(F τ x).re) (F':=λ τ x=>(F' τ x).re) (Complex.continuous_re.cC v) (Complex.continuous_re.cC r) (λ τ a x hx=>⟨by rw[(q τ a x hx).1];rfl,by rw[(q τ a x hx).2];rfl⟩) (λ τ a x=>Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (y τ a x)) A;have j:=wB u s w (F:=λ τ x=>(F τ x).im) (F':=λ τ x=>(F' τ x).im) (Complex.continuous_im.cC v) (Complex.continuous_im.cC r) (λ τ a x hx=>⟨by rw[(q τ a x hx).1];rfl,by rw[(q τ a x hx).2];rfl⟩) (λ τ a x=>Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (y τ a x)) A;have b:∀ (G:RR->E -> CC),CO (uncurry G) (Icc (-l) l ×ˢ univ) -> (∀ τ∈Icc (-l) l,∀ x,x∉K->G τ x=0)->∀ τ∈Icc (-l) l,Ig (G τ) z:=λ G hGc hGs τ a=>by
  have n:Cn (G τ):=continuousOn_univ.mp (hGc.comp (cC.prodMk c0).cO (λ x _=>⟨a,mU x⟩));obtain ⟨p,m⟩:=u.exists_bound_of_continuousOn n.cO;refine ((iOC (C:=max p 0) (hs:=w)).integrable_indicator s).mono' n.aM (oF λ x=>?_)
  by_cases hx:x∈K
  ·simp only[s1 hx];exact (m x hx).trans (l1 p 0)
  ·simp only[s0 hx,hGs τ a x hx,nZ,le_refl]
 have k:∀ᶠ τ in 𝓝 t,(∫ x:E,F τ x ∂z)=((∫ x:E,(F τ x).re ∂z:RR):CC)+((∫ x:E,(F τ x).im ∂z:RR):CC)*cI:=by
  filter_upwards [isOpen_Ioo.mem_nhds A] with τ a;have e:=b F v (λ g hσ x hx=>(q g hσ x hx).1) τ (Ioo_subset_Icc_self a);apply Complex.ext
  ·simp only[Complex.add_re,Complex.ofReal_re,zMr,Complex.I_re,Complex.I_im,zOi,mul_zero,sub_zero,add_zero]
   simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm e).symm
  ·simp only[Complex.add_im,zOi,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,zero_add,add_zero]
   simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm e).symm
 have c:(∫ x:E,F' t x ∂z)=((∫ x:E,(F' t x).re ∂z:RR):CC)+((∫ x:E,(F' t x).im ∂z:RR):CC)*cI:=by
  have e:=b F' r (λ g hσ x hx=>(q g hσ x hx).2) t (Ioo_subset_Icc_self A);apply Complex.ext
  ·simp only[Complex.add_re,Complex.ofReal_re,zMr,Complex.I_re,Complex.I_im,zOi,mul_zero,sub_zero,add_zero]
   simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm e).symm
  ·simp only[Complex.add_im,zOi,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,zero_add,add_zero]
   simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm e).symm
 rw[c];have d:=(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h).add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t j).mul_const cI);exact d.congr_of_eventuallyEq k
lemma z8 {l:RR} (s:Sl l) {t:RR} (b:t∈Ioo (-l) l) (x:R3):ContDiffAt RR ∞ (uncurry s.u) (t,x):=by
 have a:Icc (-l) l ×ˢ (univ:Set R3)∈𝓝 (t,x):=Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨b,mU x⟩) (sP Ioo_subset_Icc_self Subset.rfl);exact (s.smooth (t,x) ⟨Ioo_subset_Icc_self b,mU x⟩).contDiffAt a
lemma qF {l:RR} (hl:0 < l) {F:RR × R3 -> CC} (g:ContDiffOn RR ∞ F (Icc (-l) l ×ˢ univ)) (j:F3):ContDiffOn RR ∞ (λ p:RR × R3=>pdc j (λ y=>F (p.1,y)) p.2) (Icc (-l) l ×ˢ univ):=by
 have e:UniqueDiffOn RR (Icc (-l) l ×ˢ (univ:Set R3)):=(uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ;have d:=(g.fderivWithin e (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=((0:ℝ),e3 j)));refine d.congr λ p hp=>?_;have a:HasFDerivWithinAt (λ y:R3=>(p.1,y)) (ContinuousLinearMap.inr RR RR R3) univ p.2:=(hasFDerivAt_const p.1 p.2 |>.prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt;have b:HasFDerivAt (λ y:R3=>F (p.1,y)) ((fderivWithin RR F (Icc (-l) l ×ˢ univ) p).comp (ContinuousLinearMap.inr RR RR R3)) p.2:=by rw[<- hasFDerivWithinAt_univ];exact ((g.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp p.2 a (λ y _=>show (p.1,y)∈Icc (-l) l ×ˢ (univ:Set R3) from ⟨hp.1,mU y⟩)
 change fderiv ℝ (λ y=>F (p.1,y)) p.2 (e3 j)=_;rw[b.fderiv];rfl
lemma kq {F:RR × R3 -> CC} {t:RR} {x:R3} (q:ContDiffAt RR 2 F (t,x)) (j:F3):HD (λ τ=>pdc j (λ y=>F (τ,y)) x) (pdc j (λ y=>deriv (λ τ=>F (τ,y)) t) x) t:=by
 have e:∀ᶠ p:RR × R3 in 𝓝 (t,x),DA RR F p:=((q.of_le (by norm_num:(1:WithTop ℕ∞)<=2)).eventually (by simp)).mono λ p hp=>hp.differentiableAt (by simp);have c:∀ᶠ τ in 𝓝 t,pdc j (λ y=>F (τ,y)) x=fderiv RR F (τ,x) (0,e3 j):=by filter_upwards [(c0.prodMk cC).continuousAt.eventually e] with τ g;have b:HasFDerivAt (λ y:R3=>F (τ,y)) _ x:=g.hasFDerivAt.comp x ((hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x));change fderiv ℝ (λ y=>F (τ,y)) x (e3 j)=_;rw[b.fderiv];rfl
 have d:(λ y:R3=>deriv (λ τ=>F (τ,y)) t) =ᶠ[𝓝 x] (λ y:R3=>fderiv RR F (t,y) (1,0)):=by filter_upwards [(cC.prodMk c0).continuousAt.eventually e] with y h;exact (h.hasFDerivAt.comp_hasDerivAt t ((hDI t).prodMk (hasDerivAt_const t y))).deriv
 have a:DA ℝ (fderiv ℝ F) (t,x):=(q.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp);have n:HD (λ τ=>fderiv RR F (τ,x) (0,e3 j)) (fderiv RR (fderiv RR F) (t,x) (1,0) (0,e3 j)) t:=by simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),e3 j)).hasFDerivAt.comp (t,x) a.hasFDerivAt).comp_hasDerivAt t ((hDI t).prodMk (hasDerivAt_const t x))
 have k:pdc j (λ y=>deriv (λ τ=>F (τ,y)) t) x=fderiv RR (fderiv RR F) (t,x) (0,e3 j) (1,0):=by change fderiv ℝ (λ y=>deriv (λ τ=>F (τ,y)) t) x (e3 j)=_;rw[d.fderiv_eq];have b:HasFDerivAt (λ y:R3=>fderiv RR F (t,y) (1,0)) _ x:=((ContinuousLinearMap.apply RR CC ((1:RR),(0:R3))).hasFDerivAt.comp (t,x) a.hasFDerivAt).comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x));change fderiv ℝ (λ y=>fderiv ℝ F (t,y) (1,0)) x (e3 j)=_;rw[b.fderiv];rfl
 rw[k,<- (q.isSymmSndFDerivAt (by simp)).eq ((1:ℝ),(0:R3)) ((0:ℝ),e3 j)];exact n.congr_of_eventuallyEq c
lemma kb {u:C3} (d:CD RR ∞ u) (k:F3) (x:R3):pd k (rho u) x=2*(sR (u x)*pdc k u x).re:=by
 have a:=(d.df (by simp) x).hasFDerivAt;have c:rho u=λ y=>(u y).re^2+(u y).im^2:=by ext y;rw[rho,<- zNS,Complex.normSq_apply];ring
 have b:HasFDerivAt (λ y=>(u y).re^2+(u y).im^2) _ x:=((Complex.reCLM.hasFDerivAt.comp x a).pow 2).add ((Complex.imCLM.hasFDerivAt.comp x a).pow 2);change fderiv ℝ (rho u) x (e3 k)=_;rw[c,b.fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,sE,nsmul_eq_mul,zMr,Complex.conj_re,Complex.conj_im,Function.comp_apply,pdc];norm_num;ring
lemma v1 {f g:C3} (c:CD RR ∞ f) (b:CD RR ∞ g) (m:F3) (x:R3):pd m (λ y=>(sR (f y)*g y).re) x = (sR (pdc m f x)*g x+sR (f x)*pdc m g x).re:=by
 have a:HasFDerivAt (λ y=>(sR (f y)*g y).re) _ x:=Complex.reCLM.hasFDerivAt.comp x ((Complex.conjCLE.hasFDerivAt.comp x (c.df (by simp) x).hasFDerivAt).mul (b.df (by simp) x).hasFDerivAt);change fderiv ℝ (λ y=>(starRingEnd ℂ (f y)*g y).re) x (e3 m)=_;rw[a.fderiv];simp only[ContinuousLinearMap.comp_apply,add_apply,smul_apply,Complex.reCLM_apply,ContinuousLinearMap.coe_coe,Complex.conjCLE_apply,sE];change (starRingEnd ℂ (f x)*pdc m g x+g x*starRingEnd ℂ (pdc m f x)).re=_;rw[mul_comm (g x),add_comm]
lemma v4 {u:C3} (p:CD RR ∞ u) (j k:F3) (x:R3):pd k (qJ u j k) x = (sR (u x)*pdc j (pdc k (pdc k u)) x - sR (pdc k (pdc k u) x)*pdc j u x).re:=by
 have c:∀ a,CD RR ∞ (pdc a u):=λ a=>q3 p (e3 a);have d:∀ a b,CD RR ∞ (pdc b (pdc a u)):=λ a b=>q3 (c a) (e3 b);have h:qJ u j k=λ y=>(sR (u y)*pdc j (pdc k u) y).re-(sR (pdc j u y)*pdc k u y).re:=by ext y;dsimp only [qJ];rw[show pd k (rho u)=λ w=>2*(starRingEnd ℂ (u w)*pdc k u w).re from funext (kb p k)];have e:DA RR (λ w=>(sR (u w)*pdc k u w).re) y:=(Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp p).mul (c k))).df (by simp) y;rw[vI 2 e j,v1 p (c k) j y,Complex.add_re];ring
 rw[h];have n:DA RR (λ y=>(sR (u y)*pdc j (pdc k u) y).re) x:=(Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp p).mul (d k j))).df (by simp) x;have m:DA RR (λ y=>(sR (pdc j u y)*pdc k u y).re) x:=(Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (c j)).mul (c k))).df (by simp) x;rw[kZ n m k,v1 p (d k j) k x,v1 (c j) (c k) k x,ko (p.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j,ko ((c k).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) k j,Complex.add_re,Complex.add_re,Complex.sub_re];have g:∀ a b:CC,(sR a*b).re=(sR b*a).re:=λ a b=>by simp[zMr,Complex.conj_re,Complex.conj_im];ring
 rw[g (pdc k u x),g (pdc j u x)];ring
lemma kl {J k:RR} (m:2<=J) (j:0 < k):ContDiffOn RR 3 (ar J k) (Ioi 0):=by
 have a:CO (λ r:RR=>Real.log (r/k)) (Ioi 0):=(continuousOn_id.div_const k).log λ r hr=>(div_pos hr j).ne';have h:CO (ws J k) (Ioi 0):=by unfold ws;have g:Cn (qe J):=(qy J).cn;have e:Cn (deriv (qe J)):=(qG (qy J)).cn;have d:Cn (deriv (deriv (qe J))):=(qG (qG (qy J))).cn;exact ((continuousOn_const.mul (((continuousOn_const.mul (g.cC a)).sub (continuousOn_const.mul (e.cC a))).add (d.cC a)))).div (continuousOn_id.pow 3) λ r hr=>(pP hr 3).ne'
 have b:ContDiffOn RR 1 (wo J k) (Ioi 0):=by refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr ⟨λ r hr=>(z9 J j hr).differentiableAt.differentiableWithinAt,h.congr λ r hr=>(z9 J j hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 r hr)⟩
 have c:ContDiffOn RR 2 (qd J k) (Ioi 0):=by
  rw[show (2:WithTop ℕ∞)=(1:ℕ∞)+1 by rfl,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)]
  refine ⟨λ r hr=>(w3 J j hr).differentiableAt.differentiableWithinAt,
   by simp,b.congr λ r hr=>(w3 J j hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 r hr)⟩
 rw[show (3:WithTop ℕ∞)=(2:ℕ∞)+1 by rfl,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioi 0)]
 refine ⟨λ r hr=>(wr m j hr).differentiableAt.differentiableWithinAt,
  by simp,c.congr λ r hr=>(wr m j hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 r hr)⟩
lemma q8 {J g d:RR} (j:2<=J) (h:0 < g) (e:0 < d) (k:F3):CD RR 3 (λ z:R3=>(q9 J g d z).ofLp k):=by
 have c:(λ z:R3=>(q9 J g d z).ofLp k)=λ z=>(ar J g (q7 d z)/q7 d z)*z.ofLp k:=funext λ _=>rfl;rw[c];have a:CD RR 3 (q7 d):=(qL e).of_le (WithTop.coe_le_coe.mpr le_top);have b:CD RR 3 (λ z:R3=>ar J g (q7 d z)):=(kl j h).comp_contDiff a (λ z=>qo e z);exact (b.div a λ z=>(qo e z).ne').mul ((EuclideanSpace.proj k:R3 →L[RR] RR).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
lemma kN (J b a:RR) (j k:F3) (z:R3):qk J b a j k z=qk J b a k j z:=by unfold qk;by_cases h:k=j <;> simp[h,Ne.symm,mul_comm]
lemma kT (J b a:RR) (j k:F3) (z:R3):qk J b a j k (-z)=qk J b a j k z:=by unfold qk q7;rw[norm_neg];simp[WithLp.ofLp_neg,Pi.neg_apply]
lemma qT {J d a:RR} (e:2<=J) (c:0 < d) (b:0 < a) (j k:F3) (z:R3):pd k (λ y:R3=>(q9 J d a y).ofLp j) z=qk J d a j k z:=by rw[k7 e c b k j z,kN];rfl
lemma qr {J e d:RR} (g:2<=J) (c:0 < e) (b:0 < d) (j k:F3):CD RR 2 (qk J e d j k):=by
 have a:qk J e d j k=pd k (λ y:R3=>(q9 J e d y).ofLp j):=funext λ z=>(qT g c b j k z).symm;rw[a];exact qc (n:=2) (q8 g c b j) (e3 k)
lemma wb {J c δ:RR} (e:2<=J) (d:0 < c) (j:F3):HC (λ z:R3=>(q9 J c δ z).ofLp j):=by
 refine HasCompactSupport.of_support_subset_isCompact (iB (0:R3) (Real.exp J*c)) ?_;intro z a;rw[mmC,dZR]
 by_contra hgt;push Not at hgt
 have b:q9 J c δ z=0:=kh e d hgt.le;exact a (by simp[b])
lemma wJ {J x δ:RR} (B:2<=J) (w:0<x) (A:0<δ):∃ C_w:RR,1<=C_w/\∀ (j k m:F3) (z:R3),|(q9 J x δ z).ofLp j|<=C_w/\|qk J x δ j k z|<=C_w/\|pd m (qk J x δ j k) z|<=C_w:=by
 have q:∀ j,∃ C:RR,∀ z:R3,|(q9 J x δ z).ofLp j|<=C:=λ j=>by
  obtain ⟨C,g⟩:=(wb (δ:=δ) B w j).exists_bound_of_continuous (q8 B w A j).cn;exact ⟨C,λ z=>by simpa [rA] using g z⟩
 have p:∀ j k,∃ C:RR,∀ z:R3,|qk J x δ j k z|<=C:=λ j k=>by
  have t:HC (qk J x δ j k):=by
   have d:qk J x δ j k=pd k (λ y=>(q9 J x δ y).ofLp j):=funext λ z=>(qT B w A j k z).symm;rw[d];exact q5 (wb B w j) (e3 k)
  obtain ⟨C,g⟩:=t.exists_bound_of_continuous (qr B w A j k).cn;exact ⟨C,λ z=>by simpa [rA] using g z⟩
 have h:∀ j k m:F3,∃ C:RR,∀ z:R3,|pd m (qk J x δ j k) z|<=C:=λ j k m=>by
  have e:HC (qk J x δ j k):=by
   have d:qk J x δ j k=pd k (λ y=>(q9 J x δ y).ofLp j):=funext λ z=>(qT B w A j k z).symm;rw[d];exact q5 (wb B w j) (e3 k)
  obtain ⟨C,g⟩:=(q5 e (e3 m)).exists_bound_of_continuous (qc (n:=1) (qr B w A j k) (e3 m)).cn;exact ⟨C,λ z=>by simpa [rA,pd] using g z⟩
 choose C1 hC1 using q;choose C2 hC2 using p;choose C3 hC3 using h
 let C_w:RR:=1+(∑ j,max (C1 j) 0)+(∑ j,∑ k,max (C2 j k) 0) +∑ j,∑ k,∑ m,max (C3 j k m) 0;have e:0<=∑ j,max (C1 j) 0:=fN λ _ _=>lMR _ _;have s:0<=∑ j,∑ k,max (C2 j k) 0:=fN λ _ _=>fN λ _ _=>lMR _ _;have r:0<=∑ j,∑ k,∑ m,max (C3 j k m) 0:=fN λ _ _=>fN λ _ _=>fN λ _ _=>lMR _ _;refine ⟨C_w,by linarith,λ j k m z=>⟨?_,?_,?_⟩⟩
 ·have:=fK (λ a _=>lMR (C1 a) 0) (f1 j)
  linarith [hC1 j z,l1 (C1 j) 0]
 ·have v:=fK (f:=λ b:F3=>max (C2 j b) 0) (λ b _=>lMR (C2 j b) 0) (f1 k)
  have u:=fK (f:=λ a:F3=>∑ b:F3,max (C2 a b) 0) (λ a _=>fN λ b _=>lMR (C2 a b) 0) (f1 j);linarith [hC2 j k z,l1 (C2 j k) 0]
 ·have v:=fK (f:=λ c:F3=>max (C3 j k c) 0) (λ c _=>lMR (C3 j k c) 0) (f1 m)
  have u:=fK (f:=λ b:F3=>∑ c:F3,max (C3 j b c) 0) (λ b _=>fN λ c _=>lMR (C3 j b c) 0) (f1 k);have hc:=fK (f:=λ a:F3=>∑ b:F3,∑ c:F3,max (C3 a b c) 0) (λ a _=>fN λ b _=>fN λ c _=>lMR (C3 a b c) 0) (f1 j);linarith [hC3 j k m z,l1 (C3 j k m) 0]
lemma vm {J g e:RR} (p:2<=J) (m:0 < g) (h:0 < e) (z:R3):∑ j,∑ k,pd k (pd j (pd k (λ y:R3=>(q9 J g e y).ofLp j))) z = - qh J g e z:=by
 have b:∀ j k,pd k (pd j (pd k (λ y:R3=>(q9 J g e y).ofLp j))) z=pd k (pd k (qk J g e j j)) z:=λ j k=>by
  have d:pd j (pd k (λ y:R3=>(q9 J g e y).ofLp j))=pd k (qk J g e j j):=by ext y;rw[j1 ((q8 p m h j).contDiffAt.of_le (by norm_num)) j k];congr 1;ext w;exact qT p m h j j w
  rw[d]
 simp_rw [b];rw[Finset.sum_comm];have c:∀ k,∑ j,pd k (pd k (qk J g e j j)) z=pd k (pd k (zo J g e)) z:=λ k=>by
  have a:pd k (zo J g e)=λ y=>∑ j,pd k (qk J g e j j) y:=by ext y;rw[show zo J g e=λ w=>∑ j:Fin 3,qk J g e j j w from funext λ w=>(qZ h w).symm];exact kn fU (λ j _=>(qr p m h j j).df (by norm_num) y) k
  rw[a];exact (kn fU (λ j _=>(qc (n:=1) (qr p m h j j) (e3 k)).df (by simp) z) k).symm
 simp_rw [c];unfold qh;ring
lemma kd (K:SW R3 CC) {ε:RR} (s:0<ε):∃ R₀:RR,1<=R₀/\(∫ z in {z:R3 | R₀<‖z‖},‖(K:C3) z‖)<=ε /\ ∀ z:R3,R₀<‖z‖->‖(K:C3) z‖<=ε:=by
 obtain ⟨e,j⟩:=K.decay' 1 0;have a:Tendsto (λ n:ℕ=>∫ z,{w:R3 | ((n:RR)+1)<‖w‖}.indicator (λ w=>‖(K:C3) w‖) z) atTop (𝓝 (∫ _z:R3,(0:RR))):=by
  refine tD (λ z=>‖(K:C3) z‖) ?_ K.integrable.n ?_ ?_
  ·intro n;exact K.integrable.n.aM.indicator (mT mC cN.ms)
  ·intro n;refine aA _ λ z=>?_
   rw[rN (Set.indicator_nonneg (λ _ _=>nN _) z)]
   by_cases hz:z∈{w:R3 | ((n:RR)+1)<‖w‖}
   ·rw[s1 hz]
   ·rw[s0 hz];exact nN _
  ·refine aA _ λ z=>?_
   obtain ⟨N,hN⟩:=exists_nat_gt ‖z‖;refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have b:z∉{w:R3 | ((n:RR)+1)<‖w‖}:=by
    simp only[mem_setOf_eq,not_lt];have hn':(N:RR)<=(n:RR):=by exact_mod_cast hn
    linarith
   exact (s0 b _).symm
 rw[integral_zero] at a;obtain ⟨p,h⟩:=(Metric.tendsto_atTop.mp a) ε s;obtain ⟨k,q⟩:=exists_nat_gt (max e 0/ε);set N:=max p k;refine ⟨(N:RR)+1,by linarith [Nat.cast_nonneg (α:=RR) N],?_,λ z hz=>?_⟩
 ·have c:=h N (l1 _ _)
  rw[Real.dist_eq,sub_zero,aO (iNn λ w=>Set.indicator_nonneg (λ _ _=>nN _) w),integral_indicator (mT mC cN.ms)] at c;exact c.le
 ·have r:‖z‖*‖(K:C3) z‖<=max e 0:=by
   have c:=j z;rw[pow_one,nIF0] at c;exact c.trans (l1 _ _)
  have d:0<‖z‖:=lt_trans (by positivity) hz;have g:max e 0/ε<‖z‖:=by
   have hN':(k:RR)<=(N:RR):=by exact_mod_cast lMR p k
   linarith
  have m:max e 0<‖z‖*ε:=(div_lt_iff₀ s).mp g;nlinarith
lemma qB {l E:RR} (hl:0 < l) (hE:0 < E) (s:Sl l) (hi:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (K:SW R3 CC) {F:RR -> C3} (hg:ContinuousOn (uncurry F) (Icc (-l) l ×ˢ univ)) (hh:∀ τ∈Icc (-l) l,∀ y:R3,‖F τ y‖<=1+‖s.u τ y‖^6):ContinuousOn (λ p:RR × R3=>∫ w:R3,(K:C3) (p.2-w)*F p.1 w) (Icc (-l) l ×ˢ univ):=by
 have N:∀ τ∈Icc (-l) l,∫ y,‖s.u τ y‖^6<=8*E:=λ τ hτ=>by
  obtain ⟨f,hf⟩:=s.schwartz τ hτ;have he:=wU f;have hd:energy (f:R3->ℂ)<=(6/5)*E:=by rw[<- hf];exact hi τ hτ
  have ha:0<=∫ x,g2 (f:C3) x:=iNn λ _=>qq _ _;rw[hf];linarith
 have h3:∀ p:RR × R3,∫ w:R3,(K:C3) (p.2-w)*F p.1 w = ∫ z,(K:C3) z*F p.1 (p.2-z):=λ p=>by
  have h1:=integral_sub_left_eq_self (λ w:R3=>(K:C3) (p.2-w)*F p.1 w) vl p.2;simpa only [sub_sub_cancel] using h1.symm
 simp_rw [h3];rw[Metric.continuousOn_iff];intro a D ε hb;have T:(0:RR)<1+8*E:=by positivity
 obtain ⟨r,h5,A,v⟩:=kd K (ε:=ε/(6*(1+8*E))) (by positivity);set B:Set R3:=cB (0:R3) r;have U:MsS B:=mB;have h:∀ p∈Icc (-l) l ×ˢ (univ:Set R3),‖∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)‖<=ε/3:=λ p G=>by
  obtain ⟨f,hf⟩:=s.schwartz p.1 G.1;have b:Ig (λ z:R3=>‖s.u p.1 (p.2-z)‖^6) vl:=by
   have W:MeasurePreserving (λ z:R3=>p.2+(-z)) vl vl:=(measurePreserving_add_left (vl:Measure R3) p.2).comp (Measure.measurePreserving_neg (vl:Measure R3));have h1:Ig (λ w:R3=>‖s.u p.1 w‖^6) vl:=by rw[hf];exact sIP f 6 (by norm_num)
   exact (W.integrable_comp_of_integrable h1).congr (aA _ λ z=>by simp[sub_eq_add_neg])
  have S:I0 (λ z:R3=>(K:C3) z*F p.1 (p.2-z)) Bᶜ vl:=by
   obtain ⟨L,Z⟩:=K.decay' 0 0;have hCK':∀ z,‖(K:C3) z‖<=max L 0:=λ z=>(show ‖(K:R3->ℂ) z‖<=L by change ‖K.toFun z‖<=L;simpa [nIF0] using Z z).trans (l1 _ _)
   have Y:Cn (λ z:R3=>F p.1 (p.2-z)):=(continuousOn_univ.mp (hg.comp (cC.prodMk c0).cO (λ w _=>⟨G.1,mU w⟩))).comp (cC.sub c0);refine (K.integrable.n.add (b.const_mul (max L 0))).iO.mono' (K.cn.mul Y).aM.restrict (aA _ λ z=>?_);rw[nM]
   calc
    ‖(K:C3) z‖*‖F p.1 (p.2-z)‖
     <= ‖(K:C3) z‖*(1+‖s.u p.1 (p.2-z)‖^6):=mL (hh p.1 G.1 _) (nN _)
    _=‖(K:C3) z‖+‖(K:C3) z‖*‖s.u p.1 (p.2-z)‖^6:=by ring
    _<=‖(K:C3) z‖+max L 0*‖s.u p.1 (p.2-z)‖^6:=
      add_le_add le_rfl (mR (hCK' z) (by positivity))
  have d:∫ z,‖s.u p.1 (p.2-z)‖^6<=8*E:=by rw[integral_sub_left_eq_self (λ w:R3=>‖s.u p.1 w‖^6) volume p.2];exact N p.1 G.1
  have J:Bᶜ={z:R3 | r<‖z‖}:=by ext z;simp[B,mmC,dZR]
  calc
   ‖∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)‖
    <= ∫ z in Bᶜ,‖(K:C3) z*F p.1 (p.2-z)‖:=nIL _
   _<=∫ z in Bᶜ,(‖(K:C3) z‖+(ε/(6*(1+8*E)))*‖s.u p.1 (p.2-z)‖^6):=by
     refine sM S.n
      (K.integrable.n.iO.add (b.iO.const_mul _)) U.compl λ z hz=>?_
     have h6:r<‖z‖:=by rwa [J] at hz
     rw[nM]
     calc
      ‖(K:C3) z‖*‖F p.1 (p.2-z)‖
       <= ‖(K:C3) z‖*(1+‖s.u p.1 (p.2-z)‖^6):=mL (hh p.1 G.1 _) (nN _)
      _=‖(K:C3) z‖+‖(K:C3) z‖*‖s.u p.1 (p.2-z)‖^6:=by ring
      _<=‖(K:C3) z‖+(ε/(6*(1+8*E)))*‖s.u p.1 (p.2-z)‖^6:=
        add_le_add le_rfl (mR (v z h6) (by positivity))
   _=(∫ z in {z:R3 | r<‖z‖},‖(K:C3) z‖)+(ε/(6*(1+8*E)))*∫ z in Bᶜ,‖s.u p.1 (p.2-z)‖^6:=by rw[iA K.integrable.norm.integrableOn (b.integrableOn.const_mul _),iCM,J]
   _<=ε/(6*(1+8*E))+(ε/(6*(1+8*E)))*(8*E):=
     add_le_add A (mL ((setIntegral_le_integral b (aA _ λ _=>by positivity)).trans d) (by positivity))
   _=ε/6:=by field_simp [T.ne']
   _<=ε/3:=by linarith
 set g:Set (RR × R3):=(Icc (-l) l ∩ cB a.1 1) ×ˢ cB a.2 1;have c:g ⊆ Icc (-l) l ×ˢ (univ:Set R3):=sP Set.inter_subset_left (subset_univ _);have m:IsCompact g:=(isCompact_Icc.inter_right isClosed_closedBall).prod (iB a.2 1);have h4:ContinuousOn (λ q:(RR × R3) × R3=>(q.1.1,q.1.2-q.2)) ((Icc (-l) l ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=((c1.comp c1).prodMk ((c2.comp c1).sub c2)).cO;have h9:Cn (λ q:(RR × R3) × R3=>(K:C3) q.2):=K.cn.comp c2;have Y:ContinuousOn (λ q:(RR × R3) × R3=>F q.1.1 (q.1.2-q.2)) ((Icc (-l) l ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3)):=hg.comp h4 (λ q hq=>⟨hq.1.1,mU _⟩);have e:=h9.cO.mul Y;obtain ⟨h2,R⟩:=(m.prod (iB (0:R3) r)).exists_bound_of_continuousOn (e.mono (sP c (subset_univ _)));have j:ContinuousOn (λ p:RR × R3=>∫ z in B,(K:C3) z*F p.1 (p.2-z)) g:=by
  refine MeasureTheory.continuousOn_of_dominated (bound:=λ _=>max h2 0) ?_ ?_ (iOC (hs:=measure_closedBall_lt_top.ne)) ?_
  ·intro p G
   have hc:Cn (λ z:R3=>(K:C3) z*F p.1 (p.2-z)):=
    continuousOn_univ.mp (e.comp (cC.prodMk c0).cO (λ z _=>⟨c G,mU z⟩))
   exact hc.aM.restrict
  ·intro p G
   filter_upwards [aR U] with z hz;exact (R (p,z) ⟨G,hz⟩).trans (l1 _ _)
  ·filter_upwards [aR U] with z _
   exact (e.mono (sP c (subset_univ _))).comp (c0.prodMk cC).cO (λ p G=>⟨G,mU z⟩)
 have C:a∈g:=⟨⟨D.1,Metric.mem_closedBall_self zero_le_one⟩,Metric.mem_closedBall_self zero_le_one⟩;obtain ⟨V,k,M⟩:=Metric.continuousOn_iff.mp j a C (ε/3) (by positivity);refine ⟨min V 1,lt_min k one_pos,λ p G hdist=>?_⟩;have Q:p∈g:=by rw[Prod.dist_eq] at hdist;have h8:dist p.1 a.1<=1:=((l1 _ _).trans_lt (hdist.trans_le (min_le_right _ _))).le;have h7:dist p.2 a.2<=1:=((lMR _ _).trans_lt (hdist.trans_le (min_le_right _ _))).le;exact ⟨⟨G.1,Metric.mem_closedBall.mpr h8⟩,Metric.mem_closedBall.mpr h7⟩
 have h0:‖(∫ z in B,(K:C3) z*F p.1 (p.2-z)) - ∫ z in B,(K:C3) z*F a.1 (a.2-z)‖<ε/3:=by simpa [dist_eq_norm] using M p Q (hdist.trans_le (min_le_left _ _))
 have H:∀ q∈Icc (-l) l ×ˢ (univ:Set R3),Ig (λ z:R3=>(K:C3) z*F q.1 (q.2-z)) vl:=λ q hq=>by
  obtain ⟨f,hf⟩:=s.schwartz q.1 hq.1;have W:MeasurePreserving (λ z:R3=>q.2+(-z)) vl vl:=(measurePreserving_add_left (vl:Measure R3) q.2).comp (Measure.measurePreserving_neg (vl:Measure R3));have b:Ig (λ z:R3=>‖s.u q.1 (q.2-z)‖^6) vl:=by
   have h1:Ig (λ w:R3=>‖s.u q.1 w‖^6) vl:=by rw[hf];exact sIP f 6 (by norm_num)
   exact (W.integrable_comp_of_integrable h1).congr (aA _ λ z=>by simp[sub_eq_add_neg])
  obtain ⟨L,Z⟩:=K.decay' 0 0;have hCK':∀ z,‖(K:C3) z‖<=max L 0:=λ z=>(show ‖(K:R3->ℂ) z‖<=L by change ‖K.toFun z‖<=L;simpa [nIF0] using Z z).trans (l1 _ _)
  have X:Cn (λ z:R3=>F q.1 (q.2-z)):=(continuousOn_univ.mp (hg.comp (cC.prodMk c0).cO (λ w _=>⟨hq.1,mU w⟩))).comp (cC.sub c0);refine (K.integrable.n.add (b.const_mul (max L 0))).mono' (K.cn.mul X).aM (aA _ λ z=>?_);rw[nM]
  calc
   ‖(K:C3) z‖*‖F q.1 (q.2-z)‖
    <= ‖(K:C3) z‖*(1+‖s.u q.1 (q.2-z)‖^6):=mL (hh q.1 hq.1 _) (nN _)
   _=‖(K:C3) z‖+‖(K:C3) z‖*‖s.u q.1 (q.2-z)‖^6:=by ring
   _<=‖(K:C3) z‖+max L 0*‖s.u q.1 (q.2-z)‖^6:=
     add_le_add le_rfl (mR (hCK' z) (by positivity))
 have I:∀ q∈Icc (-l) l ×ˢ (univ:Set R3),∫ z,(K:C3) z*F q.1 (q.2-z) = (∫ z in B,(K:C3) z*F q.1 (q.2-z))+∫ z in Bᶜ,(K:C3) z*F q.1 (q.2-z):=λ q hq=>(integral_add_compl U (H q hq)).symm;rw[dist_eq_norm,I p G,I a D];have P:((∫ z in B,(K:C3) z*F p.1 (p.2-z))+∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)) - ((∫ z in B,(K:C3) z*F a.1 (a.2-z))+∫ z in Bᶜ,(K:C3) z*F a.1 (a.2-z)) = ((∫ z in B,(K:C3) z*F p.1 (p.2-z)) - ∫ z in B,(K:C3) z*F a.1 (a.2-z)) +((∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)) - ∫ z in Bᶜ,(K:C3) z*F a.1 (a.2-z)):=by ring
 rw[P]
 calc
  ‖((∫ z in B,(K:C3) z*F p.1 (p.2-z)) - ∫ z in B,(K:C3) z*F a.1 (a.2-z)) +
    ((∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)) - ∫ z in Bᶜ,(K:C3) z*F a.1 (a.2-z))‖
   <= ‖(∫ z in B,(K:C3) z*F p.1 (p.2-z)) - ∫ z in B,(K:C3) z*F a.1 (a.2-z)‖ +
    ‖(∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)) - ∫ z in Bᶜ,(K:C3) z*F a.1 (a.2-z)‖:=nA _ _
  _<=‖(∫ z in B,(K:C3) z*F p.1 (p.2-z)) - ∫ z in B,(K:C3) z*F a.1 (a.2-z)‖ +
    (‖∫ z in Bᶜ,(K:C3) z*F p.1 (p.2-z)‖+‖∫ z in Bᶜ,(K:C3) z*F a.1 (a.2-z)‖):=
     add_le_add le_rfl (norm_sub_le _ _)
  _<ε/3+(ε/3+ε/3):=add_lt_add_of_lt_of_le h0 (add_le_add (h p G) (h a D))
  _=ε:=by ring
def qj (M:RR) (a:0 < M):SW R3 CC:=fourierInv (zt M a)
lemma zb {M:RR} (a:0 < M) (f:SW R3 CC) (x:R3):(qD M a f:C3) x=∫ w:R3,(qj M a:C3) (x-w)*(f:C3) w:=by dsimp only [qD,qj];rw[k8];congr 1;ext w;rw[congrFun (SchwartzMap.fourierInv_coe (zt M a)) (x-w)]
lemma wu (K f:SW R3 CC) (x:R3):∫ w:R3,(K:C3) (x-w)*(f:C3) w=(wI (fourier K) f:C3) x:=by
 rw[k8];congr 1;ext w;have a:fourierInv ((fourier K:SW R3 CC):C3) (x-w)=(K:C3) (x-w):=by rw[<- congrFun (SchwartzMap.fourierInv_coe (fourier K)) (x-w)];exact congr_arg (λ g:SW R3 CC=>g (x-w)) (FourierTransform.fourierInv_fourier_eq K)
 rw[a]
lemma z1 (K f:SW R3 CC) (j:F3) (x:R3):pdc j (λ y=>∫ w:R3,(K:C3) (y-w)*(f:C3) w) x = ∫ w:R3,(q2 j K:C3) (x-w)*(f:C3) w:=by
 have b:(λ y:R3=>∫ w:R3,(K:C3) (y-w)*(f:C3) w)=(wI (fourier K) f:C3):=funext (wu K f);rw[b,wu];change (q2 j (wI (fourier K) f):R3->ℂ) x=(wI (fourier (q2 j K)) f:R3->ℂ) x;have e:∀ a:R3,fourier ((q2 j (wI (fourier K) f):SW R3 CC):C3) a = fourier ((wI (fourier (q2 j K)) f:SW R3 CC):C3) a:=λ a=>by
  rw[wz,v2,v2,congrFun (sFC K) a,
   congrFun (sFC (q2 j K)) a,wz];ring
 have d:=congr_arg (λ g:SW R3 CC=>g x) (FourierTransform.fourierInv_fourier_eq (F:=SW R3 CC) (q2 j (wI (fourier K) f)));have c:=congr_arg (λ g:SW R3 CC=>g x) (FourierTransform.fourierInv_fourier_eq (F:=SW R3 CC) (wI (fourier (q2 j K)) f));rw[<- d,<- c,
  congrFun (SchwartzMap.fourierInv_coe (fourier (q2 j (wI (fourier K) f)))) x,
  congrFun (SchwartzMap.fourierInv_coe (fourier (wI (fourier (q2 j K)) f))) x,
  sFC (q2 j (wI (fourier K) f)),
  sFC (wI (fourier (q2 j K)) f)]
 rw[funext e]
lemma qU (z:CC):‖z‖<=1+‖z‖^6:=by
 have a:0<=‖z‖:=nN z
 by_cases h1:‖z‖<=1
 ·linarith [pN a 6]
 ·push Not at h1
  have h2:‖z‖<=‖z‖^6:=by
   have:1<=‖z‖^5:=one_le_pow₀ h1.le
   nlinarith
  linarith
lemma qM (z:CC):‖((‖z‖^4:RR):CC)*z‖<=1+‖z‖^6:=by
 rw[nM,cNR,rN (by positivity)];have a:0<=‖z‖:=nN z;have c:‖z‖^4*‖z‖=‖z‖^5:=by ring
 rw[c]
 by_cases h1:‖z‖<=1
 ·have:‖z‖^5<=1:=pow_le_one₀ a h1
  linarith [pN a 6]
 ·push Not at h1
  have:‖z‖^5<=‖z‖^6:=by
   have b:0<=‖z‖^5:=(by positivity);nlinarith
  linarith
lemma z7 {l:RR} (s:Sl l) {t:RR} (b:t∈Icc (-l) l) (x:R3):deriv (λ τ=>s.u τ x) t=cI*(Δ (s.u t) x-qg (s.u t) x):=by
 have a:cI*deriv (λ τ=>s.u τ x) t+Δ (s.u t) x=qg (s.u t) x:=by
  have h:=s.solution t b x;dsimp only [qg];push_cast;exact h
 calc
  deriv (λ τ=>s.u τ x) t
   = (-cI)*(cI*deriv (λ τ=>s.u τ x) t):=by rw[<- mul_assoc];simp
  _=(-cI)*(qg (s.u t) x - Δ (s.u t) x):=by congr 1;exact eq_sub_of_add_eq a
  _=cI*(Δ (s.u t) x-qg (s.u t) x):=by ring
lemma w8 {l:RR} {H:C3} {F:RR -> C3} (n:Cn H) (q:HC H) (p:CO (uncurry F) (Icc (-l) l ×ˢ univ)):CO (λ σ=>∫ w:R3,H w*F σ w) (Icc (-l) l):=by
 obtain ⟨h,m⟩:=q.isBounded.subset_closedBall (0:R3);have d:IsCompact (cB (0:R3) (max h 1)):=iB _ _;have a:∀ σ∈Icc (-l) l,∀ w:R3,w∉cB (0:R3) (max h 1)->H w*F σ w=0:=λ _ _ w hw=>by
  have g:w∉tsupport H:=λ hm=>hw (Metric.closedBall_subset_closedBall (l1 _ _) (m hm));simp[image_eq_zero_of_notMem_tsupport g]
 have j:=qW (μ:=vl) d mB measure_closedBall_lt_top.ne (F:=λ σ w=>(H w*F σ w).re) (Complex.continuous_re.cC ((n.comp c2).cO.mul p)) (λ σ hσ w hw=>by rw[a σ hσ w hw];rfl);have k:=qW (μ:=vl) d mB measure_closedBall_lt_top.ne (F:=λ σ w=>(H w*F σ w).im) (Complex.continuous_im.cC ((n.comp c2).cO.mul p)) (λ σ hσ w hw=>by rw[a σ hσ w hw];rfl);refine ((Complex.continuous_ofReal.comp_continuousOn j).add ((Complex.continuous_ofReal.comp_continuousOn k).mul (cOC (c:=cI)))).congr λ σ hσ=>?_;have b:Ig (λ w:R3=>H w*F σ w) vl:=by
  have e:Cn (F σ):=continuousOn_univ.mp (p.comp (cC.prodMk c0).cO (λ w _=>⟨hσ,mU w⟩));exact (n.mul e).iC q.mul_right
 apply Complex.ext
 ·simp only[Complex.add_re,Complex.ofReal_re,zMr,Complex.I_re,Complex.I_im,zOi,mul_zero,sub_zero,add_zero]
  simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm b).symm
 ·simp only[Complex.add_im,zOi,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,mul_one,mul_zero,zero_add,add_zero]
  simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm b).symm
lemma wZ {l E:RR} (hE:0 < E) (s:Sl l) (r:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (H:SW R3 CC) (x:R3):∃ C_H:RR,0<=C_H/\∀ σ∈Icc (-l) l,Ig (λ w:R3=>‖(H:C3) (x-w)‖*(1+‖s.u σ w‖^6)) vl /\ ∫ w:R3,‖(H:C3) (x-w)‖*(1+‖s.u σ w‖^6)<=C_H:=by
 obtain ⟨g,m⟩:=H.decay' 0 0;have hCH':∀ z,‖(H:C3) z‖<=max g 0:=λ z=>by
  have h:=m z;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (l1 _ _)
 refine ⟨(∫ z,‖(H:C3) z‖)+max g 0*(8*E),by positivity,λ σ hσ=>?_⟩;obtain ⟨f,j⟩:=s.schwartz σ hσ;have c:∫ w:R3,‖s.u σ w‖^6<=8*E:=by
  have he:=wU f;have q:energy (f:R3->ℂ)<=(6/5)*E:=by rw[<- j];exact r σ hσ
  have p:0<=∫ y,g2 (f:C3) y:=iNn λ _=>qq _ _;rw[j];linarith
 have k:MeasurePreserving (λ w:R3=>x+(-w)) vl vl:=(measurePreserving_add_left (vl:Measure R3) x).comp (Measure.measurePreserving_neg (vl:Measure R3));have a:Ig (λ w:R3=>‖(H:C3) (x-w)‖) vl:=(k.integrable_comp_of_integrable H.integrable.norm).congr (aA _ λ w=>by simp[sub_eq_add_neg]);have e:∫ w:R3,‖(H:C3) (x-w)‖=∫ z,‖(H:C3) z‖:=integral_sub_left_eq_self (λ z:R3=>‖(H:C3) z‖) vl x;have b:Ig (λ w:R3=>‖s.u σ w‖^6) vl:=by rw[j];exact sIP f 6 (by norm_num)
 have d:Ig (λ w:R3=>‖(H:C3) (x-w)‖*(1+‖s.u σ w‖^6)) vl:=by
  refine (a.add (b.const_mul (max g 0))).mono' (((H.cn.comp (cC.sub c0)).n).mul (cC.add (by rw[j];exact f.continuous.norm.pow 6))).aestronglyMeasurable (aA _ λ w=>by
    dsimp only [Pi.add_apply];rw[rN (by positivity),mul_add,mul_one]
    have:=mR (hCH' (x-w)) (pN (nN (s.u σ w)) 6)
    linarith)
 refine ⟨d,?_⟩
 calc
  ∫ w:R3,‖(H:C3) (x-w)‖*(1+‖s.u σ w‖^6)
   <= ∫ w:R3,(‖(H:C3) (x-w)‖+max g 0*‖s.u σ w‖^6):=
    iE d (a.add (b.const_mul _)) λ w=>by
     rw[mul_add,mul_one]
     have:=mR (hCH' (x-w)) (pN (nN (s.u σ w)) 6)
     linarith
  _=(∫ w:R3,‖(H:C3) (x-w)‖)+max g 0*∫ w:R3,‖s.u σ w‖^6:=by rw[iA a (b.const_mul _),iCM]
  _<=(∫ z,‖(H:C3) z‖)+max g 0*(8*E):=by rw[e];exact add_le_add le_rfl (mL c (lMR _ _))
def w1 (K:SW R3 CC) (x:R3) (R:RR) (m:F3) (w:R3):CC:=
 ((pd m (pd m (q1 R)) w:RR):CC)*(K:C3) (x-w) - 2*((pd m (q1 R) w:RR):CC)*(q2 m K:C3) (x-w)
lemma wg (K:SW R3 CC) (x:R3) {R:RR} (a:0 < R) (m:F3):Cn (w1 K x R m)/\HC (w1 K x R m):=by refine ⟨((Complex.continuous_ofReal.comp (q3 (q3 (q4 R) (e3 m)) (e3 m)).cn).mul (K.cn.comp (cC.sub c0))).sub ((cC.mul (Complex.continuous_ofReal.comp (q3 (q4 R) (e3 m)).cn)).mul ((q2 m K).cn.comp (cC.sub c0))),?_⟩;exact (((q5 (q5 (qb a) (e3 m)) (e3 m)).comp_left cO0).mul_right).sub ((((q5 (qb a) (e3 m)).comp_left cO0).mul_left).mul_right)
lemma kr (K:SW R3 CC) (x:R3) (R:RR) (m:F3) (w:R3):pdc m (pdc m (λ y=>((q1 R y:RR):CC)*(K:C3) (x-y))) w = ((q1 R w:RR):CC)*(q2 m (q2 m K):C3) (x-w)+w1 K x R m w:=by
 have c:CD RR ∞ (λ y:R3=>((q1 R y:RR):CC)):=Complex.ofRealCLM.contDiff.comp (q4 R);have n:CD RR ∞ (λ y:R3=>(K:C3) (x-y)):=(K.smooth ⊤).comp (dC.sub dI);have d:∀ y,pdc m (λ z=>((q1 R z:RR):CC)) y=((pd m (q1 R) y:RR):CC):=λ y=>by
  have e:HasFDerivAt (λ z=>((q1 R z:RR):CC)) _ y:=Complex.ofRealCLM.hasFDerivAt.comp y (((q4 R).df (by simp) y).hasFDerivAt);change fderiv ℝ (λ z=>((q1 R z:ℝ):ℂ)) y (e3 m)=_;rw[e.fderiv];rfl
 have g:∀ y,pdc m (λ z=>((pd m (q1 R) z:RR):CC)) y=((pd m (pd m (q1 R)) y:RR):CC):=λ y=>by
  have e:HasFDerivAt (λ z=>((pd m (q1 R) z:RR):CC)) _ y:=Complex.ofRealCLM.hasFDerivAt.comp y (((q3 (q4 R) (e3 m)).df (by simp) y).hasFDerivAt);change fderiv ℝ (λ z=>((pd m (q1 R) z:ℝ):ℂ)) y (e3 m)=_;rw[e.fderiv];rfl
 have j:∀ y,pdc m (λ z=>(K:C3) (x-z)) y=-(q2 m K:C3) (x-y):=λ y=>by rw[km ((K.smooth ⊤).differentiable (by simp) (x-y)) m];rfl
 have r:∀ y,pdc m (λ z=>(q2 m K:C3) (x-z)) y = -(q2 m (q2 m K):C3) (x-y):=λ y=>by rw[km (((q2 m K).smooth ⊤).differentiable (by simp) (x-y)) m];rfl
 have a:∀ {F1 F2:C3} {y:R3},DA RR F1 y->DA RR F2 y -> pdc m (λ z=>F1 z*F2 z) y=pdc m F1 y*F2 y+F1 y*pdc m F2 y:=λ {F1 F2 y} hF1 hF2=>by
  have h:HasFDerivAt (λ z=>F1 z*F2 z) _ y:=hF1.hasFDerivAt.mul hF2.hasFDerivAt;simp only[pdc,h.fderiv,add_apply,smul_apply,sE];ring
 have q:pdc m (λ y=>((q1 R y:RR):CC)*(K:C3) (x-y)) = λ y=>((pd m (q1 R) y:RR):CC)*(K:C3) (x-y) - ((q1 R y:RR):CC)*(q2 m K:C3) (x-y):=by ext y;rw[a (c.differentiable (by simp) y) (n.differentiable (by simp) y),d y,j y];ring
 rw[q];have b:DA RR (λ y=>((pd m (q1 R) y:RR):CC)) w:=(Complex.ofRealCLM.contDiff.comp (q3 (q4 R) (e3 m))).df (by simp) w;have k:DA RR (λ y=>(q2 m K:C3) (x-y)) w:=(((q2 m K).smooth ⊤).comp (dC.sub dI)).df (by simp) w;have t:DA RR (λ y=>((pd m (q1 R) y:RR):CC)*(K:C3) (x-y)) w:=b.mul (n.df (by simp) w);have s:DA RR (λ y=>((q1 R y:RR):CC)*(q2 m K:C3) (x-y)) w:=(c.df (by simp) w).mul k;have p:pdc m (λ y=>((pd m (q1 R) y:RR):CC)*(K:C3) (x-y) - ((q1 R y:RR):CC)*(q2 m K:C3) (x-y)) w = pdc m (λ y=>((pd m (q1 R) y:RR):CC)*(K:C3) (x-y)) w - pdc m (λ y=>((q1 R y:RR):CC)*(q2 m K:C3) (x-y)) w:=by simp only[pdc,fderiv_fun_sub t s,sub_apply]
 rw[p,a b (n.differentiable (by simp) w),a (c.df (by simp) w) k,d w,g w,j w,r w];dsimp only [w1];ring
lemma zq {l E:RR} (hl:0 < l) (hE:0 < E) (s:Sl l) (hE_bd:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (K:SW R3 CC) (x:R3) {t:RR} (ht:t∈Ioo (-l) l):HD (λ τ=>∫ w:R3,(K:C3) (x-w)*s.u τ w) (cI*((∫ w:R3,(∑ m,(q2 m (q2 m K):C3) (x-w))*s.u t w) - (∫ w:R3,(K:C3) (x-w)*qg (s.u t) w))) t:=by
 set q:SW R3 CC:=∑ m,q2 m (q2 m K);have B:∀ z:R3,(q:C3) z=∑ m,(q2 m (q2 m K):C3) z:=λ z=>by
  dsimp only [q]
  induction (fU:Finset (F3)) using Finset.cons_induction with
  | empty=>simp
  | cons a s ha ih=>simp[Finset.sum_cons,ih]
 set G:RR -> CC:=λ τ=>∫ w:R3,(K:C3) (x-w)*s.u τ w;set G':RR -> CC:=λ τ=>cI*((∫ w:R3,(q:C3) (x-w)*s.u τ w) - ∫ w:R3,(K:C3) (x-w)*qg (s.u τ) w);have J:CO (uncurry λ τ y=>qg (s.u τ) y) (Icc (-l) l ×ˢ univ):=(Complex.continuous_ofReal.comp_continuousOn ((s.smooth.cO.n).pow 4)).mul s.smooth.cO;have I:CO G' (Icc (-l) l):=by
  have h1:=(qB hl hE s hE_bd q s.smooth.cO (λ _ _ _=>qU _)).comp (c0.prodMk cC).cO (λ τ P=>⟨P,mU x⟩);have h2:=(qB hl hE s hE_bd K J (λ _ _ _=>qM _)).comp (c0.prodMk cC).cO (λ τ P=>⟨P,mU x⟩);exact continuousOn_const.mul (h1.sub h2)
 obtain ⟨d,h4,p6⟩:=zM;obtain ⟨X,hx,h9⟩:=wZ hE s hE_bd q x;obtain ⟨M,p8,he⟩:=wZ hE s hE_bd K x
 choose C_d1 hCd1_nn hCd1 using λ m=>wZ hE s hE_bd (q2 m K) x
 let hg:RR->RR -> CC:=λ R c=>∫ w:R3,((q1 R w:RR):CC)*(K:C3) (x-w)*s.u c w;let L:RR->RR -> CC:=λ R c=>cI*((∫ w:R3,((q1 R w:RR):CC)*(q:C3) (x-w)*s.u c w) +(∑ m,∫ w:R3,w1 K x R m w*s.u c w) - (∫ w:R3,((q1 R w:RR):CC)*(K:C3) (x-w)*qg (s.u c) w));have C:∀ R:RR,0 < R -> CO (L R) (Icc (-l) l):=λ R hR=>by
  have h1:=w8 (H:=λ w:R3=>((q1 R w:RR):CC)*(q:C3) (x-w)) (F:=s.u) ((Complex.continuous_ofReal.comp (q4 R).cn).mul (q.cn.comp (cC.sub c0))) (((qb hR).comp_left cO0).mul_right) s.smooth.cO;have h2:CO (λ c=>∑ m,∫ w:R3,w1 K x R m w*s.u c w) (Icc (-l) l):=
   continuousOn_finset_sum fU λ m _=>w8 (H:=w1 K x R m) (F:=s.u) (wg K x hR m).1 (wg K x hR m).2 s.smooth.cO
  have h3:=w8 (H:=λ w:R3=>((q1 R w:RR):CC)*(K:C3) (x-w)) (F:=λ c w=>qg (s.u c) w) ((Complex.continuous_ofReal.comp (q4 R).cn).mul (K.cn.comp (cC.sub c0))) (((qb hR).comp_left cO0).mul_right) J;exact continuousOn_const.mul ((h1.add h2).sub h3)
 have T:∀ (R:RR),1<=R->∀ c∈Icc (-l) l,∀ m,‖∫ w:R3,w1 K x R m w*s.u c w‖<=(d*M+2*d*C_d1 m)/R:=λ R hR c hσ m=>by
  have j:0 < R:=(by linarith);obtain ⟨f,V⟩:=s.schwartz c hσ;have hk:Ig (λ w:R3=>‖w1 K x R m w*s.u c w‖) vl:=((wg K x j m).1.mul (by rw[V];exact f.continuous)).integrable_of_hasCompactSupport (wg K x j m).2.mul_right |>.n;have p3:=((he c hσ).1.const_mul (d/R)).add ((hCd1 m c hσ).1.const_mul (2*d/R));refine (nIL _).trans ((iE hk p3 λ w=>?_).trans ?_)
  ·have ⟨hd1,hd2,_⟩:=p6 R j m m m w
   have hd2':|pd m (pd m (q1 R)) w|<=d/R:=hd2.trans (dL h4.le j (by nlinarith));rw[nM];have p9:‖w1 K x R m w‖<=(d/R)*‖(K:C3) (x-w)‖ +(2*d/R)*‖(q2 m K:C3) (x-w)‖:=by
    dsimp only [w1]
    calc
     ‖((pd m (pd m (q1 R)) w:RR):CC)*(K:C3) (x-w) -
       2*((pd m (q1 R) w:RR):CC)*(q2 m K:C3) (x-w)‖
      <= ‖((pd m (pd m (q1 R)) w:RR):CC)*(K:C3) (x-w)‖ +
       ‖2*((pd m (q1 R) w:RR):CC)*(q2 m K:C3) (x-w)‖:=norm_sub_le _ _
     _=|pd m (pd m (q1 R)) w| * ‖(K:C3) (x-w)‖ +
       2*|pd m (q1 R) w| * ‖(q2 m K:R3->ℂ) (x-w)‖:=by simp[nM,cNR]
     _<=(d/R)*‖(K:C3) (x-w)‖+2*(d/R)*‖(q2 m K:C3) (x-w)‖:=
       add_le_add (mR hd2' (nN _))
        (mR (mL hd1 (by norm_num)) (nN _))
     _=(d/R)*‖(K:C3) (x-w)‖+(2*d/R)*‖(q2 m K:C3) (x-w)‖:=by ring
   calc
    ‖w1 K x R m w‖*‖s.u c w‖
     <= ((d/R)*‖(K:C3) (x-w)‖+(2*d/R)*‖(q2 m K:C3) (x-w)‖) *
       (1+‖s.u c w‖^6):=mul_le_mul p9 (qU _) (nN _) (by positivity)
    _=(d/R)*(‖(K:C3) (x-w)‖*(1+‖s.u c w‖^6)) +
      (2*d/R)*(‖(q2 m K:C3) (x-w)‖*(1+‖s.u c w‖^6)):=by ring
  ·simp only[Pi.add_apply]
   rw[iA ((he c hσ).1.const_mul _) ((hCd1 m c hσ).1.const_mul _),iCM,iCM]
   calc
    ((d/R)*∫ w:R3,‖(K:C3) (x-w)‖*(1+‖s.u c w‖^6)) +
      ((2*d/R)*∫ w:R3,‖(q2 m K:C3) (x-w)‖*(1+‖s.u c w‖^6))
     <= (d/R)*M+(2*d/R)*C_d1 m:=
      add_le_add (mL (he c hσ).2 (by positivity))
       (mL (hCd1 m c hσ).2 (by positivity))
    _=(d*M+2*d*C_d1 m)/R:=by ring
 have W:∀ R:RR,1<=R->∀ c∈Ioo (-l) l,HD (hg R) (L R c) c:=λ R hR c hσ=>by
  have j:0 < R:=by linarith
  set g:C3:=λ w=>((q1 R w:RR):CC)*(K:C3) (x-w);have D:CD RR ∞ g:=(Complex.ofRealCLM.contDiff.comp (q4 R)).mul ((K.smooth ⊤).comp (dC.sub dI));have A:HC g:=((qb j).comp_left cO0).mul_right;have h0:CO (uncurry λ σ' w=>deriv (λ r=>s.u r w) σ') (Icc (-l) l ×ˢ univ):=by
   have hi:CO (uncurry λ σ' w=>Δ (s.u σ') w) (Icc (-l) l ×ˢ univ):=by
    have hh:CO (λ p:RR × R3=>∑ m,pdc m (pdc m (s.u p.1)) p.2) (Icc (-l) l ×ˢ univ):=
     continuousOn_finset_sum fU λ m _=>(qF hl (qF hl s.smooth m) m).cO
    refine hh.congr λ p hp=>?_;obtain ⟨f,V⟩:=s.schwartz p.1 hp.1;dsimp only [uncurry];rw[V];exact qN ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p.2
   exact (continuousOn_const.mul (hi.sub J)).congr λ p hp=>z7 s hp.1 p.2
  have p0:=zf (K:=cB (0:R3) (2*R)) (iB _ _) mB (measure_closedBall_lt_top (μ:=(vl:Measure R3))).ne (F:=λ σ' w=>g w*s.u σ' w) (F':=λ σ' w=>g w*deriv (λ r=>s.u r w) σ') ((D.cn.comp c2).cO.mul s.smooth.cO) ((D.cn.comp c2).cO.mul h0) (λ _ _ w hw=>by
    have pb:2*R<‖w‖:=by simpa [mmC,dZR] using hw
    simp[g,qz j pb.le])
   (λ σ' hσ' w=>by
    have hv:=(z8 s hσ' w).comp σ' ((contDiffAt_id (x:=σ')).prodMk contDiffAt_const);have hd:HD (λ r=>s.u r w) (deriv (λ r=>s.u r w) σ') σ':=(hv.differentiableAt (by simp)).hasDerivAt;exact hd.const_mul (g w))
   hσ
  obtain ⟨f,V⟩:=s.schwartz c (Ioo_subset_Icc_self hσ);have hu:∫ w:R3,g w*deriv (λ r=>s.u r w) c=L R c:=by
   have hy:(λ w:R3=>g w*deriv (λ r=>s.u r w) c) = λ w=>cI*((∑ m,g w*pdc m (pdc m (s.u c)) w)-g w*qg (s.u c) w):=by ext w;rw[z7 s (Ioo_subset_Icc_self hσ) w,V,qN ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) w,<- V,<- fM];ring
   rw[hy,iCM];congr 1;have Z:∀ m,Ig (λ w:R3=>g w*pdc m (pdc m (s.u c)) w) vl:=λ m=>by
    have pf:CD RR ∞ (pdc m (pdc m (s.u c))):=by rw[V];exact q3 (q3 (f.smooth ⊤) (e3 m)) (e3 m)
    exact (D.cn.mul pf.cn).iC A.mul_right
   have hj:Ig (λ w:R3=>g w*qg (s.u c) w) vl:=by
    have hc:Cn (qg (s.u c)):=by rw[V];exact (Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous
    exact (D.cn.mul hc).iC A.mul_right
   rw[integral_sub (iFS fU λ m _=>Z m) hj,iF fU λ m _=>Z m];have hm:∀ m,∫ w:R3,g w*pdc m (pdc m (s.u c)) w = (∫ w:R3,((q1 R w:RR):CC)*(q2 m (q2 m K):C3) (x-w)*s.u c w) +∫ w:R3,w1 K x R m w*s.u c w:=λ m=>by
    have h8:CD ℝ ∞ (s.u c):=by rw[V];exact f.smooth ⊤
    have h1:=vk (D.of_le (WithTop.coe_le_coe.mpr le_top)) A ((q3 h8 (e3 m)).of_le (WithTop.coe_le_coe.mpr le_top)) m;have h2:=vk ((q3 D (e3 m)).of_le (WithTop.coe_le_coe.mpr le_top)) (q5 A (e3 m)) (h8.of_le (WithTop.coe_le_coe.mpr le_top)) m;have h1':∫ w:R3,g w*pdc m (pdc m (s.u c)) w=- ∫ w:R3,pdc m g w*pdc m (s.u c) w:=h1;have h2':∫ w:R3,pdc m g w*pdc m (s.u c) w=- ∫ w:R3,pdc m (pdc m g) w*s.u c w:=h2;rw[h1',h2',neg_neg];have p4:(λ w=>pdc m (pdc m g) w*s.u c w)=λ w=>((q1 R w:RR):CC)*(q2 m (q2 m K):C3) (x-w)*s.u c w +w1 K x R m w*s.u c w:=funext λ w=>by rw[kr K x R m w,add_mul]
    rw[p4];have ha:Ig (λ w=>((q1 R w:RR):CC)*(q2 m (q2 m K):C3) (x-w)*s.u c w) vl:=(((Complex.continuous_ofReal.comp (q4 R).cn).mul ((q2 m (q2 m K)).cn.comp (cC.sub c0))).mul (by rw[V];exact f.continuous)).integrable_of_hasCompactSupport (((qb j).comp_left cO0).mul_right.mul_right);have hb:Ig (λ w=>w1 K x R m w*s.u c w) vl:=((wg K x j m).1.mul (by rw[V];exact f.continuous)).integrable_of_hasCompactSupport (wg K x j m).2.mul_right;exact iA ha hb
   simp_rw [hm,fA];congr 1;congr 1;have S:∀ m,Ig (λ w:R3=>((q1 R w:RR):CC) *(q2 m (q2 m K):C3) (x-w)*s.u c w) vl:=λ m=>(((Complex.continuous_ofReal.comp (q4 R).cn).mul ((q2 m (q2 m K)).cn.comp (cC.sub c0))).mul (by rw[V];exact f.continuous)).integrable_of_hasCompactSupport (((qb j).comp_left cO0).mul_right.mul_right);rw[<- iF fU λ m _=>S m];congr 1;ext w;rw[B,fM,Finset.sum_mul]
  rwa [hu] at p0
 set Q:RR:=X+M+∑ m,(d*M+2*d*C_d1 m);have h7:∀ τ∈Ioo (-l) l,G τ - G t=∫ c in t..τ,G' c:=λ τ P=>by
  have k:Set.uIcc t τ ⊆ Ioo (-l) l:=λ c hσ=>⟨lT (lt_min ht.1 P.1) hσ.1,lt_of_le_of_lt hσ.2 (max_lt ht.2 P.2)⟩;have p2:∀ n:ℕ,hg ((n:RR)+1) τ - hg ((n:RR)+1) t=∫ c in t..τ,L ((n:RR)+1) c:=λ n=>(intervalIntegral.integral_eq_sub_of_hasDerivAt (λ c hσ=>W ((n:RR)+1) (by linarith [Nat.cast_nonneg (α:=RR) n]) c (k hσ)) ((C ((n:RR)+1) (by positivity)).mono (k.trans Ioo_subset_Icc_self) |>.intervalIntegrable)).symm;have v:∀ (H:SW R3 CC) (F:RR -> C3),(∀ c∈Icc (-l) l,Cn (F c)/\Ig (λ w=>‖F c w‖) vl) -> ∀ c∈Icc (-l) l,Tendsto (λ n:ℕ=>∫ w:R3,((q1 ((n:RR)+1) w:RR):CC)*(H:C3) (x-w)*F c w) atTop (𝓝 (∫ w:R3,(H:C3) (x-w)*F c w)):=λ H F hF c hσ=>by
   obtain ⟨CH,pj⟩:=H.decay' 0 0;have hCH':∀ z,‖(H:C3) z‖<=max CH 0:=λ z=>by
    have h:=pj z;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (l1 _ _)
   refine tD (λ w=>max CH 0*‖F c w‖) ?_ ((hF c hσ).2.const_mul _) ?_ ?_
   ·intro n;exact (((Complex.continuous_ofReal.comp (q4 _).cn).mul (H.cn.comp (cC.sub c0))).mul (hF c hσ).1).aM
   ·intro n;refine aA _ λ w=>?_
    rw[nM,nM,cNR,rN (qt _ _)];exact mR ((mL1L (nN _) (qP _ _)).trans (hCH' _)) (nN _)
   ·refine aA _ λ w=>?_
    obtain ⟨N,hN⟩:=exists_nat_gt ‖w‖;refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have hn':(N:RR)<=(n:RR):=by exact_mod_cast hn
    have pa:‖w‖<=(n:RR)+1:=(by linarith);dsimp only;rw[wC (by positivity) pa];simp
  have Y:∀ c∈Icc (-l) l,Cn (s.u c)/\Ig (λ w=>‖s.u c w‖) vl:=λ c hσ=>by
   obtain ⟨f,V⟩:=s.schwartz c hσ;rw[V];exact ⟨f.continuous,f.integrable.norm⟩
  have hr:∀ c∈Icc (-l) l,Cn (λ w=>qg (s.u c) w)/\Ig (λ w=>‖qg (s.u c) w‖) vl:=λ c hσ=>by
   obtain ⟨f,V⟩:=s.schwartz c hσ;have pe:∀ w:R3,qg (s.u c) w=(qi f:R3->ℂ) w:=λ w=>by rw[V,qK];rfl
   simp_rw [pe];exact ⟨(qi f).cn,((qi f).integrable (μ:=vl)).n⟩
  have p7:Tendsto (λ n:ℕ=>hg ((n:RR)+1) τ - hg ((n:RR)+1) t) atTop (𝓝 (G τ - G t)):=(v K s.u Y τ (Ioo_subset_Icc_self P)).sub (v K s.u Y t (Ioo_subset_Icc_self ht));have p5:Tendsto (λ n:ℕ=>∫ c in t..τ,L ((n:RR)+1) c) atTop (𝓝 (∫ c in t..τ,G' c)):=by
   refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (λ _=>Q) ?_ ?_ intervalIntegrable_const ?_
   ·exact Filter.Eventually.of_forall λ n=>((C ((n:RR)+1) (by positivity)).mono (Set.uIoc_subset_uIcc.trans (k.trans Ioo_subset_Icc_self))).aM measurableSet_uIoc
   ·refine Filter.Eventually.of_forall λ n=>aA _ λ c hσ=>?_
    have e:c∈Icc (-l) l:=(Set.uIoc_subset_uIcc.trans (k.trans Ioo_subset_Icc_self)) hσ;have hs:(1:RR)<=(n:RR)+1:=by linarith [Nat.cast_nonneg (α:=RR) n]
    have U:(0:RR)<(n:RR)+1:=by positivity
    have pi:‖∫ w:R3,((q1 ((n:RR)+1) w:RR):CC)*(q:C3) (x-w)*s.u c w‖<=X:=by
     refine (nIL _).trans ((iE ?_ (h9 c e).1 λ w=>?_).trans (h9 c e).2)
     ·exact (((Complex.continuous_ofReal.comp (q4 _).cn).mul (q.cn.comp (cC.sub c0))).mul (Y c e).1).iC (((qb U).comp_left cO0).mul_right.mul_right) |>.n
     ·rw[nM,nM,cNR,rN (qt _ _)]
      exact mul_le_mul (mL1L (nN _) (qP _ _)) (qU _) (nN _) (nN _)
    have pg:‖∫ w:R3,((q1 ((n:RR)+1) w:RR):CC)*(K:C3) (x-w)*qg (s.u c) w‖<=M:=by
     refine (nIL _).trans ((iE ?_ (he c e).1 λ w=>?_).trans (he c e).2)
     ·exact (((Complex.continuous_ofReal.comp (q4 _).cn).mul (K.cn.comp (cC.sub c0))).mul (hr c e).1).iC (((qb U).comp_left cO0).mul_right.mul_right) |>.n
     ·rw[nM,nM,cNR,rN (qt _ _)]
      exact mul_le_mul (mL1L (nN _) (qP _ _)) (qM _) (nN _) (nN _)
    have ph:‖∑ m,∫ w:R3,w1 K x ((n:RR)+1) m w*s.u c w‖ <= ∑ m,(d*M+2*d*C_d1 m):=(norm_sum_le _ _).trans (fL λ m _=>(T ((n:RR)+1) hs c e m).trans (div_le_self (by have:=hCd1_nn m;positivity) hs));dsimp only [L];rw[nM,Complex.norm_I,one_mul]
    calc
     ‖_+_-_‖<=‖_‖+‖_‖+‖_‖:=(norm_sub_le _ _).trans (add_le_add (nA _ _) le_rfl)
     _<=X+(∑ m,(d*M+2*d*C_d1 m))+M:=add_le_add (add_le_add pi ph) pg
     _=Q:=by dsimp only [Q];ring
   ·refine aA _ λ c hσ=>?_
    have e:c∈Icc (-l) l:=(Set.uIoc_subset_uIcc.trans (k.trans Ioo_subset_Icc_self)) hσ;have h2:Tendsto (λ n:ℕ=>∑ m,∫ w:R3,w1 K x ((n:RR)+1) m w*s.u c w) atTop (𝓝 0):=by
     rw[show (0:ℂ)=∑ _m:Fin 3,(0:ℂ) by simp]
     refine tendsto_finset_sum fU λ m _=>?_;rw[tendsto_zero_iff_norm_tendsto_zero];refine squeeze_zero (λ _=>nN _) (λ n=>T ((n:RR)+1) (by linarith [Nat.cast_nonneg (α:=RR) n]) c e m) ?_;have p1:Tendsto (λ n:ℕ=>((n:RR)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);simpa [div_eq_mul_inv] using p1.const_mul (d*M+2*d*C_d1 m)
    simpa only [L,G',add_zero] using (((v q s.u Y c e).add h2).sub (v K (λ r=>qg (s.u r)) hr c e)).const_mul cI
  exact tendsto_nhds_unique (p7.congr λ n=>p2 n) p5
 have hq:ContinuousAt G' t:=I.continuousAt (Icc_mem_nhds ht.1 ht.2);have h6:StronglyMeasurableAtFilter G' (𝓝 t) vl:=(I.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht;have h5:HD (λ τ=>G t+∫ c in t..τ,G' c) (G' t) t:=by
  have h1:=intervalIntegral.integral_hasDerivAt_right (f:=G') (a:=t) (b:=t) (I.mono (by simp[ht.1.le,ht.2.le]) |>.intervalIntegrable) h6 hq;simpa using h1.const_add (G t)
 have pc:(λ τ=>G τ) =ᶠ[𝓝 t] λ τ=>G t+∫ c in t..τ,G' c:=by filter_upwards [isOpen_Ioo.mem_nhds ht] with τ P;have h:=h7 τ P;linear_combination h
 have hz:=h5.congr_of_eventuallyEq pc;have ho:G' t=cI*((∫ w:R3,(∑ m,(q2 m (q2 m K):C3) (x-w))*s.u t w) - ∫ w:R3,(K:C3) (x-w)*qg (s.u t) w):=by dsimp only [G'];refine congr_arg (cI*·) (congr_arg (· - _) (integral_congr_ae (Filter.Eventually.of_forall λ w=>?_)));dsimp only;rw[B]
 rwa [ho] at hz
def q0 {l:RR} (s:Sl l) {M:RR} (b:0 < M) (a:RR) (x:R3):CC:=
 s.u a x - ∫ w:R3,(qj M b:C3) (x-w)*s.u a w
def qf {l:RR} (s:Sl l) {M:RR} (b:0 < M) (a:RR) (x:R3):CC:=
 (qg (s.u a) x - ∫ w:R3,(qj M b:C3) (x-w)*qg (s.u a) w) - qg (q0 s b a) x
lemma we {l:RR} (s:Sl l) {M:RR} (a:0 < M) {b:RR} {f:SW R3 CC} (c:s.u b=f) (x:R3):q0 s a b x=(qA M a f:C3) x:=by dsimp only [q0,qA];rw[c,SchwartzMap.sub_apply,zb a f x]
lemma vw {l:RR} (s:Sl l) {M:RR} (c:0 < M) {d:RR} {f:SW R3 CC} (e:s.u d=f) (x:R3):qf s c d x=(qA M c (qi f):C3) x-qg (qA M c f:C3) x:=by
 dsimp only [qf,qA];have b:qg (s.u d)=(qi f:C3):=by ext w;rw[e,qK];rfl
 have a:q0 s c d=(qA M c f:C3):=funext (we s c e);rw[b,a,SchwartzMap.sub_apply,zb c (qi f) x];rfl
lemma ql {l:RR} (s:Sl l) {M:RR} (d:0 < M) {b:RR} (c:b∈Icc (-l) l):∃ h:SW R3 CC,q0 s d b=h:=by
 obtain ⟨f,a⟩:=s.schwartz b c;exact ⟨qA M d f,funext (we s d a)⟩
lemma kw {l:RR} (s:Sl l) {M:RR} (b:0 < M) {c:RR} (d:c∈Icc (-l) l):∃ h:SW R3 CC,qf s b c=h:=by
 obtain ⟨f,a⟩:=s.schwartz c d;refine ⟨qA M b (qi f)-qi (qA M b f),funext λ x=>?_⟩;rw[vw s b a x,SchwartzMap.sub_apply,qK];rfl
lemma zY {l:RR} (s:Sl l) {M:RR} (h:0 < M) {k:RR} (m:k∈Icc (-l) l) (j:F3) (x:R3):pdc j (q0 s h k) x = pdc j (s.u k) x - ∫ w:R3,(q2 j (qj M h):C3) (x-w)*s.u k w:=by
 obtain ⟨f,g⟩:=s.schwartz k m;have b:q0 s h k=λ y=>(f:C3) y - ∫ w:R3,(qj M h:C3) (y-w)*(f:C3) w:=by ext y;dsimp only [q0];rw[g]
 rw[b,g];have e:=((f.smooth ⊤).df (by simp) x);have a:(λ y=>∫ w:R3,(qj M h:C3) (y-w)*(f:C3) w)=(qD M h f:C3):=funext λ y=>(zb h f y).symm;have d:DA RR (λ y=>∫ w:R3,(qj M h:C3) (y-w)*(f:C3) w) x:=by rw[a];exact ((qD M h f).smooth ⊤).differentiable (by simp) x
 have c:pdc j (λ y=>(f:C3) y - ∫ w:R3,(qj M h:C3) (y-w)*(f:C3) w) x = pdc j (f:C3) x-pdc j (λ y=>∫ w:R3,(qj M h:C3) (y-w)*(f:C3) w) x:=by simp only[pdc,fderiv_fun_sub e d,sub_apply]
 rw[c,z1]
lemma zJ {l:RR} (s:Sl l) {M:RR} (h:0 < M) {m:RR} (n:m∈Icc (-l) l) (j k:F3) (x:R3):pdc k (pdc j (q0 s h m)) x = pdc k (pdc j (s.u m)) x - ∫ w:R3,(q2 k (q2 j (qj M h)):C3) (x-w)*s.u m w:=by
 obtain ⟨f,g⟩:=s.schwartz m n;have b:pdc j (q0 s h m)=λ y=>pdc j (f:C3) y - ∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w:=by ext y;rw[zY s h n j y,g]
 rw[b,g];have e:DA RR (pdc j (f:C3)) x:=(q3 (f.smooth ⊤) (e3 j)).df (by simp) x;have a:(λ y=>∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w) = (wI (fourier (q2 j (qj M h))) f:C3):=funext (wu _ _);have d:DA RR (λ y=>∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w) x:=by rw[a];exact ((wI _ f).smooth ⊤).differentiable (by simp) x
 have c:pdc k (λ y=>pdc j (f:C3) y - ∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w) x = pdc k (pdc j (f:C3)) x - pdc k (λ y=>∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w) x:=by change fderiv ℝ (λ y=>pdc j (f:R3->ℂ) y - ∫ w:R3,(q2 j (qj M h):C3) (y-w)*(f:C3) w) x (e3 k)=_;rw[fderiv_fun_sub e d];rfl
 rw[c,z1]
lemma vU {l:RR} (s:Sl l) {M:RR} (h:0 < M) {n:RR} (p:n∈Icc (-l) l) (j k m:F3) (x:R3):pdc m (pdc k (pdc j (q0 s h n))) x = pdc m (pdc k (pdc j (s.u n))) x - ∫ w:R3,(q2 m (q2 k (q2 j (qj M h))):C3) (x-w)*s.u n w:=by
 obtain ⟨f,g⟩:=s.schwartz n p;have b:pdc k (pdc j (q0 s h n))=λ y=>pdc k (pdc j (f:C3)) y - ∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w:=by ext y;rw[zJ s h p j k y,g]
 rw[b,g];have e:DA RR (pdc k (pdc j (f:C3))) x:=(q3 (q3 (f.smooth ⊤) (e3 j)) (e3 k)).df (by simp) x;have a:(λ y=>∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w) = (wI (fourier (q2 k (q2 j (qj M h)))) f:C3):=funext (wu _ _);have d:DA RR (λ y=>∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w) x:=by rw[a];exact ((wI _ f).smooth ⊤).differentiable (by simp) x
 have c:pdc m (λ y=>pdc k (pdc j (f:C3)) y - ∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w) x = pdc m (pdc k (pdc j (f:C3))) x - pdc m (λ y=>∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w) x:=by change fderiv ℝ (λ y=>pdc k (pdc j (f:R3->ℂ)) y - ∫ w:R3,(q2 k (q2 j (qj M h)):C3) (y-w)*(f:C3) w) x (e3 m)=_;rw[fderiv_fun_sub e d];rfl
 rw[c,z1]
lemma zZ {u:C3} (m:CD RR ∞ u) (j:F3) (x:R3):pdc j (qg u) x = 2*((‖u x‖^2:RR):CC)*((pd j (rho u) x:RR):CC)*u x+((‖u x‖^4:RR):CC)*pdc j u x:=by
 have g:=(m.df (by simp) x).hasFDerivAt;have b:CD RR ∞ (rho u):=by
  have h:rho u=λ y=>(u y).re^2+(u y).im^2:=by ext y;rw[rho,<- zNS,Complex.normSq_apply];ring
  rw[h];exact ((Complex.reCLM.contDiff.comp m).pow 2).add ((Complex.imCLM.contDiff.comp m).pow 2)
 have a:=(b.df (by simp) x).hasFDerivAt;have e:qg u=λ y=>((rho u y^2:RR):CC)*u y:=by ext y;dsimp only [qg,rho];congr 2;ring
 have d:HasFDerivAt (λ y=>((rho u y^2:RR):CC)) (Complex.ofRealCLM.comp (((2:ℕ) • (rho u x^(2-1))) • fderiv RR (rho u) x)) x:=by
  have k:=a.pow 2;rw[<- a.fderiv] at k;exact Complex.ofRealCLM.hasFDerivAt.comp x k
 have c:HasFDerivAt (λ y=>((rho u y^2:RR):CC)*u y) _ x:=d.mul g;change fderiv ℝ (qg u) x (e3 j)=_;rw[e,c.fderiv];simp only[add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,sE,nsmul_eq_mul,rho,pd,pdc];push_cast;norm_num;ring
lemma v0 {l:RR} (s:Sl l) {M:RR} (q:0 < M) {r:RR} (t:r∈Icc (-l) l) (j:F3) (x:R3):pdc j (qf s q r) x = pdc j (qg (s.u r)) x - (∫ w:R3,(q2 j (qj M q):C3) (x-w)*qg (s.u r) w) - pdc j (qg (q0 s q r)) x:=by
 obtain ⟨f,p⟩:=s.schwartz r t;have e:qg (s.u r)=(qi f:R3->ℂ):=by ext w;rw[p,qK];rfl
 have d:q0 s q r=(qA M q f:C3):=funext (we s q p);have a:qg (q0 s q r)=(qi (qA M q f):C3):=by ext w;rw[d,qK];rfl
 have b:(λ y=>∫ w,(qj M q:C3) (y-w)*(qi f:C3) w) = (qD M q (qi f):C3):=funext λ y=>(zb q (qi f) y).symm;have c:qf s q r=λ y=>(qi f:C3) y - (∫ w,(qj M q:C3) (y-w)*(qi f:C3) w) - (qi (qA M q f):C3) y:=by ext y;dsimp only [qf];rw[e,a]
 have k:=((qi f).smooth ⊤).df (by simp) x;have g:DA RR (λ y=>∫ w,(qj M q:C3) (y-w)*(qi f:C3) w) x:=by rw[b];exact ((qD M q (qi f)).smooth ⊤).differentiable (by simp) x
 have n:=((qi (qA M q f)).smooth ⊤).df (by simp) x;have h:DA RR (λ y=>(qi f:C3) y - ∫ w,(qj M q:C3) (y-w)*(qi f:C3) w) x:=k.sub g;have m:pdc j (qf s q r) x = pdc j (qi f:C3) x - pdc j (λ y=>∫ w,(qj M q:C3) (y-w)*(qi f:C3) w) x - pdc j (qi (qA M q f):C3) x:=by rw[c];simp only[pdc,fderiv_fun_sub h n,fderiv_fun_sub k g,sub_apply]
 rw[m,z1,<- e,<- a]
set_option maxHeartbeats 600000 in
lemma qu {l E:RR} (L:0 < l) (N:0 < E) (s:Sl l) (K:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {M:RR} (J:0 < M):CO (uncurry (q0 s J)) (Icc (-l) l ×ˢ univ) /\ (∀ j,CO (uncurry λ τ x=>pdc j (q0 s J τ) x) (Icc (-l) l ×ˢ univ)) /\ (∀ j k,CO (uncurry λ τ x=>pdc k (pdc j (q0 s J τ)) x) (Icc (-l) l ×ˢ univ)) /\ (∀ j k m:F3,CO (uncurry λ τ x=>pdc m (pdc k (pdc j (q0 s J τ))) x) (Icc (-l) l ×ˢ univ)) /\ CO (uncurry (qf s J)) (Icc (-l) l ×ˢ univ) /\ (∀ j,CO (uncurry λ τ x=>pdc j (qf s J τ) x) (Icc (-l) l ×ˢ univ)):=by
 have B:CO (uncurry (q0 s J)) (Icc (-l) l ×ˢ univ):=s.smooth.cO.sub (qB L N s K (qj M J) s.smooth.cO λ _ _ _=>qU _);have G:∀ j,CO (uncurry λ τ x=>pdc j (q0 s J τ) x) (Icc (-l) l ×ˢ univ):=λ j=>((qF L s.smooth j).cO.sub (qB L N s K (q2 j (qj M J)) s.smooth.cO λ _ _ _=>qU _)).congr λ p hp=>zY s J hp.1 j p.2;have I:∀ j k,CO (uncurry λ τ x=>pdc k (pdc j (q0 s J τ)) x) (Icc (-l) l ×ˢ univ):=λ j k=>((qF L (qF L s.smooth j) k).cO.sub (qB L N s K (q2 k (q2 j (qj M J))) s.smooth.cO λ _ _ _=>qU _)).congr λ p hp=>zJ s J hp.1 j k p.2;have H:∀ j k m:F3,CO (uncurry λ τ x=>pdc m (pdc k (pdc j (q0 s J τ))) x) (Icc (-l) l ×ˢ univ):=λ j k m=>((qF L (qF L (qF L s.smooth j) k) m).cO.sub (qB L N s K (q2 m (q2 k (q2 j (qj M J)))) s.smooth.cO λ _ _ _=>qU _)).congr λ p hp=>vU s J hp.1 j k m p.2;have d:CO (uncurry λ τ x=>qg (s.u τ) x) (Icc (-l) l ×ˢ univ):=(Complex.continuous_ofReal.comp_continuousOn (s.smooth.cO.n.pow 4)).mul s.smooth.cO;have q:CO (uncurry λ τ x=>qg (q0 s J τ) x) (Icc (-l) l ×ˢ univ):=(Complex.continuous_ofReal.comp_continuousOn (B.n.pow 4)).mul B;have A:CO (uncurry (qf s J)) (Icc (-l) l ×ˢ univ):=(d.sub (qB L N s K (qj M J) d λ _ _ _=>qM _)).sub q;have a:∀ (v:RR -> C3),(∀ τ∈Icc (-l) l,∃ f:SW R3 CC,v τ=(f:C3)) -> CO (uncurry v) (Icc (-l) l ×ˢ univ) -> (∀ j,CO (uncurry λ τ x=>pdc j (v τ) x) (Icc (-l) l ×ˢ univ)) -> ∀ j,CO (uncurry λ τ x=>pdc j (qg (v τ)) x) (Icc (-l) l ×ˢ univ):=by
  intro v b D C j;have hv0':CO (λ p:RR × R3=>v p.1 p.2) (Icc (-l) l ×ˢ univ):=D;have hv1':CO (λ p:RR × R3=>pdc j (v p.1) p.2) (Icc (-l) l ×ˢ univ):=C j;have c:CO (λ p:RR × R3=>2*(sR (v p.1 p.2)*pdc j (v p.1) p.2).re) (Icc (-l) l ×ˢ univ):=
   continuousOn_const.mul (Complex.continuous_re.cC ((Complex.continuous_conj.cC hv0').mul hv1'))
  have h:CO (λ p:RR × R3=>pd j (rho (v p.1)) p.2) (Icc (-l) l ×ˢ univ):=c.congr λ p hp=>by
    obtain ⟨f,F⟩:=b p.1 hp.1;dsimp only;rw[F];exact kb (f.smooth ⊤) j p.2
  have r:CO (λ p:RR × R3=>2*((‖v p.1 p.2‖^2:RR):CC)*((pd j (rho (v p.1)) p.2:RR):CC)*v p.1 p.2 +((‖v p.1 p.2‖^4:RR):CC)*pdc j (v p.1) p.2) (Icc (-l) l ×ˢ univ):=(((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hv0'.n.pow 2))).mul (Complex.continuous_ofReal.comp_continuousOn h)).mul hv0').add ((Complex.continuous_ofReal.comp_continuousOn (hv0'.n.pow 4)).mul hv1');exact r.congr λ p hp=>by
   obtain ⟨f,F⟩:=b p.1 hp.1;change pdc j (qg (v p.1)) p.2=_;dsimp only;rw[F];exact zZ (f.smooth ⊤) j p.2
 have z:∀ j,CO (uncurry λ τ x=>pdc j (qf s J τ) x) (Icc (-l) l ×ˢ univ):=λ j=>by
  have y:=a s.u (λ τ hτ=>s.schwartz τ hτ) s.smooth.cO (λ m=>(qF L s.smooth m).cO) j;have e:=a (q0 s J) (λ τ hτ=>ql s J hτ) B G j;have g:=qB L N s K (q2 j (qj M J)) d λ _ _ _=>qM _;refine ContinuousOn.congr (f:=λ p:RR × R3=>pdc j (qg (s.u p.1)) p.2 - (∫ w:R3,(q2 j (qj M J):C3) (p.2-w)*qg (s.u p.1) w) - pdc j (qg (q0 s J p.1)) p.2) ((y.sub g).sub e) λ p hp=>?_;exact v0 s J hp.1 j p.2
 exact ⟨B,G,I,H,A,z⟩
lemma zl {l E:RR} (D:0 < l) (F:0 < E) (s:Sl l) (B:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {M:RR} (A:0 < M) {t:RR} (C:t∈Ioo (-l) l) (x:R3):HD (λ τ=>q0 s A τ x) (cI*(Δ (q0 s A t) x-qg (q0 s A t) x-qf s A t x)) t:=by
 have a:t∈Icc (-l) l:=Ioo_subset_Icc_self C;have g:HD (λ τ=>s.u τ x) (cI*(Δ (s.u t) x-qg (s.u t) x)) t:=by
  have n:=(z8 s C x).comp t ((contDiffAt_id (x:=t)).prodMk contDiffAt_const);have y:HD (λ τ=>s.u τ x) (deriv (λ τ=>s.u τ x) t) t:=(n.differentiableAt (by simp)).hasDerivAt;rwa [z7 s a x] at y
 have j:=g.sub (zq D F s B (qj M A) x C);obtain ⟨f,k⟩:=s.schwartz t a;obtain ⟨h,v⟩:=ql s A a;have e:Δ (s.u t) x=∑ m,pdc m (pdc m (s.u t)) x:=by rw[k];exact qN ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x
 have d:Δ (q0 s A t) x=∑ m,pdc m (pdc m (q0 s A t)) x:=by rw[v];exact qN ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x
 have b:∫ w:R3,(∑ m,(q2 m (q2 m (qj M A)):C3) (x-w))*s.u t w = ∑ m,∫ w:R3,(q2 m (q2 m (qj M A)):C3) (x-w)*s.u t w:=by
  simp_rw [Finset.sum_mul];exact iF fU λ m _=>by
   set H:=q2 m (q2 m (qj M A));obtain ⟨r,p⟩:=H.decay' 0 0;have hCK':∀ z,‖(H:C3) z‖<=max r 0:=λ z=>by
    have q:=p z;rw[pow_zero,one_mul,nIF0] at q;exact q.trans (l1 _ _)
   refine ((by rw[k];exact f.integrable.norm:Integrable (λ w=>‖s.u t w‖) volume).const_mul (max r 0)).mono' ((H.continuous.comp (cC.sub c0)).mul (by rw[k];exact f.continuous)).aestronglyMeasurable (aA _ λ w=>by rw[nM];exact mR (hCK' _) (nN _))
 have c:cI*(Δ (s.u t) x-qg (s.u t) x) - cI*((∫ w:R3,(∑ m,(q2 m (q2 m (qj M A)):C3) (x-w))*s.u t w) - ∫ w:R3,(qj M A:C3) (x-w)*qg (s.u t) w) = cI*(Δ (q0 s A t) x-qg (q0 s A t) x-qf s A t x):=by rw[e,d,b];simp_rw [zJ s A a];rw[Finset.sum_sub_distrib];dsimp only [qf];ring
 rwa [c] at j
lemma zV {l E:RR} (V:0 < l) (W:0 < E) (s:Sl l) (T:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {M:RR} (S:0 < M) {t:RR} (U:t∈Ioo (-l) l) (j:F3) (x:R3):HD (λ τ=>pdc j (q0 s S τ) x) (cI*(pdc j (Δ (q0 s S t)) x-pdc j (qg (q0 s S t)) x-pdc j (qf s S t) x)) t:=by
 have a:t∈Icc (-l) l:=Ioo_subset_Icc_self U;have F:HD (λ τ=>pdc j (s.u τ) x) (cI*(pdc j (Δ (s.u t)) x-pdc j (qg (s.u t)) x)) t:=by
  have C:HD (λ τ=>pdc j (s.u τ) x) (pdc j (λ y=>deriv (λ τ=>s.u τ y) t) x) t:=kq ((z8 s U x).of_le (WithTop.coe_le_coe.mpr le_top)) j;have r:(λ y:R3=>deriv (λ τ=>s.u τ y) t)=λ y=>cI*(Δ (s.u t) y-qg (s.u t) y):=funext (z7 s a);have D:pdc j (λ y=>deriv (λ τ=>s.u τ y) t) x = cI*(pdc j (Δ (s.u t)) x-pdc j (qg (s.u t)) x):=by
   obtain ⟨f,A⟩:=s.schwartz t a;have k:CD RR ∞ (Δ (s.u t)):=by
    have c:Δ (s.u t)=λ y=>∑ m,pdc m (pdc m (f:C3)) y:=by ext y;rw[A];exact qN ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
    rw[c];exact ContDiff.sum λ m _=>q3 (q3 (f.smooth ⊤) (e3 m)) (e3 m)
   have v:CD RR ∞ (qg (s.u t)):=by
    have c:qg (s.u t)=(qi f:R3->ℂ):=by ext y;rw[A,qK];rfl
    rw[c];exact (qi f).smooth ⊤
   rw[r];have J:=k.df (by simp) x;have I:=v.df (by simp) x;have p:DA RR (λ y=>Δ (s.u t) y-qg (s.u t) y) x:=J.sub I;change fderiv ℝ (λ y=>cI*(Δ (s.u t) y-qg (s.u t) y)) x (e3 j)=_;rw[fderiv_const_mul p,fderiv_fun_sub J I];rfl
  rwa [D] at C
 have n:=zq V W s T (q2 j (qj M S)) x U;have L:(λ τ=>pdc j (q0 s S τ) x) =ᶠ[𝓝 t] λ τ=>pdc j (s.u τ) x - ∫ w:R3,(q2 j (qj M S):C3) (x-w)*s.u τ w:=by filter_upwards [isOpen_Ioo.mem_nhds U] with τ K;exact zY s S (Ioo_subset_Icc_self K) j x
 have G:=(F.sub n).congr_of_eventuallyEq L;obtain ⟨f,A⟩:=s.schwartz t a;obtain ⟨h,P⟩:=ql s S a;have q:pdc j (Δ (s.u t)) x=∑ m,pdc j (pdc m (pdc m (s.u t))) x:=by
  have c:Δ (s.u t)=λ y=>∑ m,pdc m (pdc m (s.u t)) y:=funext λ y=>by rw[A];exact qN ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
  have B:∀ m,DA RR (λ y=>pdc m (pdc m (s.u t)) y) x:=λ m=>by rw[A];exact (q3 (q3 (f.smooth ⊤) (e3 m)) (e3 m)).differentiable (by simp) x
  rw[c];change fderiv ℝ (λ y=>∑ m:Fin 3,pdc m (pdc m (s.u t)) y) x (e3 j)=_;rw[fderiv_fun_sum λ m _=>B m];simp only[sum_apply];rfl
 have g:pdc j (Δ (q0 s S t)) x=∑ m,pdc j (pdc m (pdc m (q0 s S t))) x:=by
  have c:Δ (q0 s S t)=λ y=>∑ m,pdc m (pdc m (q0 s S t)) y:=funext λ y=>by rw[P];exact qN ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) y
  have B:∀ m,DA RR (λ y=>pdc m (pdc m (q0 s S t)) y) x:=λ m=>by rw[P];exact (q3 (q3 (h.smooth ⊤) (e3 m)) (e3 m)).differentiable (by simp) x
  rw[c];change fderiv ℝ (λ y=>∑ m:Fin 3,pdc m (pdc m (q0 s S t)) y) x (e3 j)=_;rw[fderiv_fun_sum λ m _=>B m];simp only[sum_apply];rfl
 have d:∀ m,q2 m (q2 m (q2 j (qj M S))) = q2 j (q2 m (q2 m (qj M S))):=λ m=>by ext y;have Q:=(qj M S).smooth ⊤;have c:pdc m (q2 j (qj M S):C3)=pdc j (q2 m (qj M S):C3):=funext λ w=>ko (Q.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) m j;change pdc m (pdc m (q2 j (qj M S):R3->ℂ)) y=pdc j (pdc m (q2 m (qj M S):R3->ℂ)) y;rw[c];exact ko ((q3 Q (e3 m)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) m j
 have b:∫ w:R3,(∑ m,(q2 m (q2 m (q2 j (qj M S))):C3) (x-w))*s.u t w = ∑ m,∫ w:R3,(q2 j (q2 m (q2 m (qj M S))):C3) (x-w)*s.u t w:=by
  simp_rw [d,Finset.sum_mul];exact iF fU λ m _=>by
   set H:=q2 j (q2 m (q2 m (qj M S)));obtain ⟨R,N⟩:=H.decay' 0 0;have hCK':∀ z,‖(H:C3) z‖<=max R 0:=λ z=>by
    have c:=N z;rw[pow_zero,one_mul,nIF0] at c;exact c.trans (l1 _ _)
   refine ((by rw[A];exact f.integrable.norm:Integrable (λ w=>‖s.u t w‖) volume).const_mul (max R 0)).mono' ((H.continuous.comp (cC.sub c0)).mul (by rw[A];exact f.continuous)).aestronglyMeasurable (aA _ λ w=>by rw[nM];exact mR (hCK' _) (nN _))
 have e:cI*(pdc j (Δ (s.u t)) x-pdc j (qg (s.u t)) x) - cI*((∫ w:R3,(∑ m,(q2 m (q2 m (q2 j (qj M S))):C3) (x-w))*s.u t w) - ∫ w:R3,(q2 j (qj M S):C3) (x-w)*qg (s.u t) w) = cI*(pdc j (Δ (q0 s S t)) x-pdc j (qg (q0 s S t)) x-pdc j (qf s S t) x):=by rw[q,g,b,v0 s S a j x];simp_rw [vU s S a];rw[Finset.sum_sub_distrib];ring
 rwa [e] at G
lemma vc {l E:RR} (J:0 < l) (K:0 < E) (s:Sl l) (G:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {M:RR} (F:0 < M) {t:RR} (H:t∈Ioo (-l) l) (x:R3):HD (λ τ=>rho (q0 s F τ) x) (-2*(∑ j,pd j (mom (q0 s F t) j) x) +2*(qf s F t x*sR (q0 s F t x)).im) t:=by
 have d:=zl J K s G F H x;have w:HD (λ τ=>(sR (q0 s F τ x)*q0 s F τ x).re) (2*(sR (q0 s F t x) *(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))).re) t:=by
  have n:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t d;have r:HD (λ τ=>(sR (q0 s F τ x)*q0 s F τ x).re) ((sR (cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))*q0 s F t x +sR (q0 s F t x)*(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))).re) t:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (n.mul d);have q:(sR (cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))*q0 s F t x +sR (q0 s F t x)*(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))).re = 2*(sR (q0 s F t x) *(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))).re:=by simp only[Complex.add_re,zMr,Complex.conj_re,Complex.conj_im];ring
  rwa [q] at r
 have c:(λ τ=>rho (q0 s F τ) x) = λ τ=>(sR (q0 s F τ x)*q0 s F τ x).re:=by ext τ;rw[rho,mul_comm,Complex.mul_conj,zNS,Complex.ofReal_re]
 rw[c];obtain ⟨h,C⟩:=ql s F (Ioo_subset_Icc_self H);have a:∑ j,pd j (mom (q0 s F t) j) x = (sR (q0 s F t x)*Δ (q0 s F t) x).im:=by
  have k:∀ j,pd j (mom (q0 s F t) j) x = (sR (q0 s F t x)*pdc j (pdc j (q0 s F t)) x).im:=λ j=>by
   have v:CD ℝ ∞ (q0 s F t):=by rw[C];exact h.smooth ⊤
   have B:HasFDerivAt (λ y=>sR (q0 s F t y)) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv RR (q0 s F t) x)) x:=Complex.conjCLE.hasFDerivAt.comp x (v.df (by simp) x).hasFDerivAt;have A:=(q3 v (e3 j)).df (by simp) x |>.hasFDerivAt;have m:HasFDerivAt (λ y=>(sR (q0 s F t y)*pdc j (q0 s F t) y).im) _ x:=Complex.imCLM.hasFDerivAt.comp x (B.mul A);change fderiv ℝ (λ y=>(starRingEnd ℂ (q0 s F t y)*pdc j (q0 s F t) y).im) x (e3 j)=_;rw[m.fderiv];simp only[ContinuousLinearMap.comp_apply,add_apply,smul_apply,Complex.imCLM_apply,ContinuousLinearMap.coe_coe,Complex.conjCLE_apply,sE];change (starRingEnd ℂ (q0 s F t x)*pdc j (pdc j (q0 s F t)) x +pdc j (q0 s F t) x*sR (pdc j (q0 s F t) x)).im=_;have e:(pdc j (q0 s F t) x*sR (pdc j (q0 s F t) x)).im=0:=by rw[Complex.mul_conj,zOi]
   rw[Complex.add_im,e,add_zero]
  simp_rw [k];rw[show Δ (q0 s F t) x=∑ j:Fin 3,pdc j (pdc j (q0 s F t)) x from by rw[C];exact qN ((h.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x]
  rw[fM,Complex.im_sum]
 have b:2*(sR (q0 s F t x) *(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x))).re = -2*(∑ j,pd j (mom (q0 s F t) j) x) +2*(qf s F t x*sR (q0 s F t x)).im:=by
  rw[a];have g:(sR (q0 s F t x)*qg (q0 s F t) x).im=0:=by
   dsimp only [qg]
   have:sR (q0 s F t x)*(((‖q0 s F t x‖^4:RR):CC)*q0 s F t x) = ((‖q0 s F t x‖^6:RR):CC):=by
    have D:sR (q0 s F t x)*q0 s F t x=((‖q0 s F t x‖^2:RR):CC):=by rw[mul_comm,Complex.mul_conj,zNS]
    calc
     _=((‖q0 s F t x‖^4:RR):CC)*(sR (q0 s F t x)*q0 s F t x):=by ring
     _=((‖q0 s F t x‖^4:ℝ):ℂ)*((‖q0 s F t x‖^2:ℝ):ℂ):=by rw[D]
     _=((‖q0 s F t x‖^6:RR):CC):=by push_cast;ring
   rw[this,zOi]
  have p:∀ z:ℂ,(cI*z).re=-z.im:=λ z=>by simp[zMr]
  rw[show starRingEnd ℂ (q0 s F t x)*(cI*(Δ (q0 s F t) x-qg (q0 s F t) x-qf s F t x)) = cI*(sR (q0 s F t x)*Δ (q0 s F t) x - sR (q0 s F t x)*qg (q0 s F t) x - qf s F t x*sR (q0 s F t x)) by ring]
  rw[p,Complex.sub_im,Complex.sub_im,g];ring
 rwa [b] at w
lemma zU {l E:RR} (N:0 < l) (P:0 < E) (s:Sl l) (K:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {M:RR} (J:0 < M) {t:RR} (L:t∈Ioo (-l) l) (j:F3) (x:R3):HD (λ τ=>mom (q0 s J τ) j x) ((∑ k,pd k (qJ (q0 s J t) j k) x) - (2/3)*pd j (λ y=>‖q0 s J t y‖^6) x - (pdc j (qf s J t) x*sR (q0 s J t x) - pdc j (q0 s J t) x*sR (qf s J t x)).re) t:=by
 have r:=zl N P s K J L x;have p:=zV N P s K J L j x;have q:=Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t r;set A:=Δ (q0 s J t) x-qg (q0 s J t) x-qf s J t x;set B:=pdc j (Δ (q0 s J t)) x-pdc j (qg (q0 s J t)) x-pdc j (qf s J t) x;have v:HD (λ τ=>mom (q0 s J τ) j x) ((sR (cI*A)*pdc j (q0 s J t) x +sR (q0 s J t x)*(cI*B)).im) t:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (q.mul p);obtain ⟨h,G⟩:=ql s J (Ioo_subset_Icc_self L);have b:CD ℝ ∞ (q0 s J t):=by rw[G];exact h.smooth ⊤
 have z:∑ k,pd k (qJ (q0 s J t) j k) x = (sR (q0 s J t x)*pdc j (Δ (q0 s J t)) x - sR (Δ (q0 s J t) x)*pdc j (q0 s J t) x).re:=by
  simp_rw [v4 b j];have a:Δ (q0 s J t)=λ y=>∑ k,pdc k (pdc k (q0 s J t)) y:=funext λ y=>qN (b.of_le (WithTop.coe_le_coe.mpr le_top)) y;have e:pdc j (Δ (q0 s J t)) x=∑ k,pdc j (pdc k (pdc k (q0 s J t))) x:=by
   have D:∀ k,DA RR (λ y=>pdc k (pdc k (q0 s J t)) y) x:=λ k=>(q3 (q3 b (e3 k)) (e3 k)).df (by simp) x;rw[a];change fderiv ℝ (λ y=>∑ k:Fin 3,pdc k (pdc k (q0 s J t)) y) x (e3 j)=_;rw[fderiv_fun_sum λ k _=>D k];simp only[sum_apply];rfl
  rw[e,congrFun a x,map_sum,fM,Finset.sum_mul,<- Finset.sum_sub_distrib,Complex.re_sum]
 have C:(2/3:RR)*pd j (λ y=>‖q0 s J t y‖^6) x = (sR (q0 s J t x)*pdc j (qg (q0 s J t)) x - sR (qg (q0 s J t) x)*pdc j (q0 s J t) x).re:=by
  have d:CD RR ∞ (rho (q0 s J t)):=by
   have n:rho (q0 s J t)=λ y=>(q0 s J t y).re^2+(q0 s J t y).im^2:=by ext y;rw[rho,<- zNS,Complex.normSq_apply];ring
   rw[n];exact ((Complex.reCLM.contDiff.comp b).pow 2).add ((Complex.imCLM.contDiff.comp b).pow 2)
  have m:pd j (λ y=>‖q0 s J t y‖^6) x=3*‖q0 s J t x‖^4*pd j (rho (q0 s J t)) x:=by
   have n:(λ y=>‖q0 s J t y‖^6)=λ y=>rho (q0 s J t) y^3:=by ext y;dsimp only [rho];ring
   have H:HasFDerivAt (λ y=>rho (q0 s J t) y^3) _ x:=((d.df (by simp) x).hasFDerivAt).pow 3;change fderiv ℝ (λ y=>‖q0 s J t y‖^6) x (e3 j)=_;rw[n,H.fderiv];simp only[smul_apply,sE,nsmul_eq_mul,rho,pd];norm_num;left;ring
  rw[m,zZ b j x];dsimp only [qg];have F:sR (q0 s J t x)*q0 s J t x=((‖q0 s J t x‖^2:RR):CC):=by rw[mul_comm,Complex.mul_conj,zNS]
  have g:sR (((‖q0 s J t x‖^4:RR):CC)*q0 s J t x) = ((‖q0 s J t x‖^4:RR):CC)*sR (q0 s J t x):=by rw[map_mul,Complex.conj_ofReal]
  rw[g];have w:sR (q0 s J t x) *(2*((‖q0 s J t x‖^2:RR):CC)*((pd j (rho (q0 s J t)) x:RR):CC)*q0 s J t x +((‖q0 s J t x‖^4:RR):CC)*pdc j (q0 s J t) x) - (((‖q0 s J t x‖^4:RR):CC)*sR (q0 s J t x))*pdc j (q0 s J t) x = ((2*‖q0 s J t x‖^4*pd j (rho (q0 s J t)) x:RR):CC):=by
   calc
    _=2*((‖q0 s J t x‖^2:RR):CC)*((pd j (rho (q0 s J t)) x:RR):CC) *
      (sR (q0 s J t x)*q0 s J t x):=by ring
    _=2*((‖q0 s J t x‖^2:RR):CC)*((pd j (rho (q0 s J t)) x:RR):CC) *
      ((‖q0 s J t x‖^2:ℝ):ℂ):=by rw[F]
    _=_:=by push_cast;ring
  rw[w,Complex.ofReal_re];ring
 have c:(sR (cI*A)*pdc j (q0 s J t) x +sR (q0 s J t x)*(cI*B)).im = (∑ k,pd k (qJ (q0 s J t) j k) x) - (2/3)*pd j (λ y=>‖q0 s J t y‖^6) x - (pdc j (qf s J t) x*sR (q0 s J t x) - pdc j (q0 s J t) x*sR (qf s J t x)).re:=by
  rw[z,C];have I:(sR (cI*A)*pdc j (q0 s J t) x +sR (q0 s J t x)*(cI*B)).im = (sR (q0 s J t x)*B-sR A*pdc j (q0 s J t) x).re:=by rw[map_mul,Complex.conj_I];simp only[Complex.add_im,Complex.sub_re,Complex.mul_im,zMr,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im];ring
  rw[I];dsimp only [A,B];simp only[map_sub,mul_sub,sub_mul,Complex.sub_re];ring
 rwa [c] at v
end
end OMA.FLIMH1
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
def wy (w:R3->R3) (u e:C3) (x y:R3):RR:=
 ‖u y‖^2*∑ k,(w (x-y)).ofLp k *(pdc k e x*sR (u x)-pdc k u x*sR (e x)).re
def wp (w:R3->R3) (u e:C3) (x y:R3):RR:=
 (e y*sR (u y)).im*∑ k,(w (x-y)).ofLp k *(pdc k u x*sR (u x)).im
lemma zL {w f:R3->RR} (t:∀ x,0<=w x) (hf:∀ x,0<=f x) (s:Ig w vl) (r:Ig (λ x=>w x*f x) vl) (q:Ig (λ x=>w x*f x^2) vl):(∫ x,w x*f x)^2<=(∫ x,w x)*∫ x,w x*f x^2:=by
 set A:RR:=∫ x,w x;set B:RR:=∫ x,w x*f x;set C:RR:=∫ x,w x*f x^2;have e:0<=A:=iNn t;have b:∀ c:RR,0<=C-2*c*B+c^2*A:=λ c=>by
  have g:0<=∫ x,w x*(f x-c)^2:=iNn λ x=>mN (t x) (sN _);have h:(λ x:R3=>w x*(f x-c)^2)=λ x=>w x*f x^2-(2*c)*(w x*f x)+c^2*w x:=by ext x;ring
  have a:Ig (λ x:R3=>w x*f x^2-(2*c)*(w x*f x)) vl:=q.sub (r.const_mul _);rw[h,iA a (s.const_mul _),integral_sub q (r.const_mul _),iCM,iCM] at g;exact g
 by_cases hA0:A=0
 ·have k:B=0:=by
   by_contra hne
   have j:=b ((C+1)/(2*B));rw[hA0,mul_zero,add_zero] at j;have p:2*((C+1)/(2*B))*B=C+1:=by field_simp [hne]
   linarith
  rw[hA0,k];norm_num
 ·have d:0 < A:=lt_of_le_of_ne e (Ne.symm hA0)
  have j:=b (B/A);have p:C-2*(B/A)*B+(B/A)^2*A=(A*C-B^2)/A:=by field_simp [d.ne'];ring
  rw[p,div_nonneg_iff] at j;rcases j with ⟨m,_⟩ | ⟨_,n⟩
  ·linarith
  ·linarith
lemma wR {a b:R3->RR} (z:∀ x,0<=a x) (y:∀ x,0<=b x) (v:Ig (λ x=>a x^2) vl) (w:Ig (λ x=>b x^2) vl) (u:Ig (λ x=>a x*b x) vl):∫ x,a x*b x<=√(∫ x,a x^2)*√(∫ x,b x^2):=by
 set A:RR:=∫ x,a x^2;set B:RR:=∫ x,b x^2;set I:RR:=∫ x,a x*b x;have r:0<=A:=iNn λ x=>sN _;have hB:0<=B:=iNn λ x=>sN _;have t:0<=I:=iNn λ x=>mN (z x) (y x);have m:I ^ 2<=A*B:=by
  have e:∀ c:RR,0<=c^2*A-2*c*I+B:=λ c=>by
   have h:0<=∫ x,(c*a x-b x)^2:=iNn λ _=>sN _;have j:(λ x:R3=>(c*a x-b x)^2)=λ x=>c^2*a x^2-(2*c)*(a x*b x)+b x^2:=by ext x;ring
   have d:Ig (λ x:R3=>c^2*a x^2-(2*c)*(a x*b x)) vl:=(v.const_mul _).sub (u.const_mul _);rw[j,iA d w,integral_sub (v.const_mul _) (u.const_mul _),iCM,iCM] at h;exact h
  by_cases hA0:A=0
  ·have n:I=0:=by
    by_contra hne
    have k:=e ((B+1)/(2*I));rw[hA0,mul_zero,zero_sub] at k;have s:2*((B+1)/(2*I))*I=B+1:=by field_simp [hne]
    linarith
   rw[hA0,n];norm_num
  ·have g:0 < A:=lt_of_le_of_ne r (Ne.symm hA0)
   have k:=e (I/A);have s:(I/A)^2*A-2*(I/A)*I+B=(A*B-I ^ 2)/A:=by field_simp [g.ne'];ring
   rw[s,div_nonneg_iff] at k;rcases k with ⟨p,_⟩ | ⟨_,q⟩ <;> linarith
 calc
  I=√(I ^ 2):=(rSqS t).symm
  _<=√(A*B):=rSqL m
  _=√A*√B:=Real.sqrt_mul r B
lemma zB (K:SW R3 CC) {G:C3} (D:Cn G) (F:Integrable (λ w:R3=>‖G w‖) vl) (E:Integrable (λ w:R3=>‖G w‖^2) vl):Integrable (λ y:R3=>‖∫ w:R3,(K:C3) (y-w)*G w‖^2) vl /\ ∫ y,‖∫ w:R3,(K:C3) (y-w)*G w‖^2 <= (∫ z,‖(K:C3) z‖)^2*∫ w:R3,‖G w‖^2:=by
 set a:RR:=∫ z,‖(K:C3) z‖;have s:0<=a:=iNn λ _=>nN _;obtain ⟨v,B⟩:=K.decay' 0 0;have hCK':∀ z,‖(K:C3) z‖<=max v 0:=λ z=>by
  have h:=B z;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (l1 _ _)
 have e:Integrable (λ p:R3 × R3=>‖(K:C3) (p.1-p.2)‖*‖G p.2‖^2) (volume.prod vl):=by
  rw[integrable_prod_iff' (by
   exact ((K.cn.comp (c1.sub c2)).n.mul ((D.comp c2).n.pow 2)).aM)]
  refine ⟨aA _ λ w=>(K.integrable.n.comp_sub_right w).mul_const (‖G w‖^2),?_⟩;have A:(λ w:R3=>∫ y,‖‖(K:C3) (y-w)‖*‖G w‖^2‖)=λ w=>a*‖G w‖^2:=by ext w;have C:(λ y:R3=>‖‖(K:C3) (y-w)‖*‖G w‖^2‖)=λ y=>‖(K:C3) (y-w)‖*‖G w‖^2:=funext λ y=>rN (by positivity);rw[C,integral_mul_const,integral_sub_right_eq_self (λ z=>‖(K:R3->ℂ) z‖) w]
  rw[A];exact E.const_mul a
 have c:Integrable (λ y:R3=>a*∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖^2) vl:=e.integral_prod_left.const_mul a;have j:∫ y,a*∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖^2=a^2*∫ w:R3,‖G w‖^2:=by
  rw[iCM,integral_integral_swap e];have k:(λ w:R3=>∫ y,‖(K:C3) (y-w)‖*‖G w‖^2)=λ w=>a*‖G w‖^2:=by ext w;rw[integral_mul_const,integral_sub_right_eq_self (λ z=>‖(K:R3->ℂ) z‖) w]
  rw[k,iCM];ring
 have r:∀ y:R3,‖∫ w:R3,(K:C3) (y-w)*G w‖^2<=a*∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖^2:=λ y=>by
  have g:Integrable (λ w:R3=>‖(K:C3) (y-w)‖) vl:=by
   have x:MeasurePreserving (λ w:R3=>y+(-w)) vl vl:=(measurePreserving_add_left (vl:Measure R3) y).comp (Measure.measurePreserving_neg (vl:Measure R3));exact (x.integrable_comp_of_integrable K.integrable.norm).congr (aA _ λ w=>by simp[sub_eq_add_neg])
  have q:∫ w:R3,‖(K:C3) (y-w)‖=a:=integral_sub_left_eq_self (λ z=>‖(K:C3) z‖) vl y;have u:Integrable (λ w:R3=>‖(K:C3) (y-w)‖*‖G w‖) vl:=(F.const_mul (max v 0)).mono' (((K.cn.comp (cC.sub c0)).n).mul D.n).aM (aA _ λ w=>by rw[rN (by positivity)];exact mR (hCK' _) (nN _))
  have t:Integrable (λ w:R3=>‖(K:C3) (y-w)‖*‖G w‖^2) vl:=(E.const_mul (max v 0)).mono' (((K.cn.comp (cC.sub c0)).n).mul (D.n.pow 2)).aM (aA _ λ w=>by rw[rN (by positivity)];exact mR (hCK' _) (sN _))
  have C:‖∫ w:R3,(K:C3) (y-w)*G w‖<=∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖:=by simpa only [nM] using nIL (λ w:R3=>(K:R3->ℂ) (y-w)*G w)
  calc
   ‖∫ w:R3,(K:C3) (y-w)*G w‖^2
    <= (∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖)^2:=pL (nN _) C 2
   _<=(∫ w:R3,‖(K:C3) (y-w)‖)*∫ w:R3,‖(K:C3) (y-w)‖*‖G w‖^2:=
     zL (λ _=>nN _) (λ _=>nN _) g u t
   _=a*∫ w:R3,‖(K:R3->ℂ) (y-w)‖*‖G w‖^2:=by rw[q]
 have m:AM (λ y:R3=>‖∫ w:R3,(K:C3) (y-w)*G w‖^2) vl:=by
  have d:Cn (λ y:R3=>∫ w:R3,(K:C3) (y-w)*G w):=by
   refine continuous_of_dominated (bound:=λ w=>max v 0*‖G w‖) ?_ ?_ (F.const_mul _) ?_
   ·intro y;exact ((K.cn.comp (cC.sub c0)).mul D).aM
   ·intro y;exact aA _ λ w=>by rw[nM];exact mR (hCK' _) (nN _)
   ·exact aA _ λ w=>(K.cn.comp (c0.sub cC)).mul cC
  exact (d.n.pow 2).aM
 have b:Integrable (λ y:R3=>‖∫ w:R3,(K:C3) (y-w)*G w‖^2) vl:=c.mono' m (aA _ λ y=>by rw[rN (sN _)];exact r y)
 exact ⟨b,(iE b c r).trans_eq j⟩
lemma kX {a b c:RR} (j:0<=a) (hb:0<=b) (k:0<=c):a^4*b*c<=a^10+b^2+c^10:=by
 have h1:(a^4*c)*b<=(a^4*c)^2+b^2:=by nlinarith [sN (a^4*c-b)]
 have h2:(a^4*c)^2<=a^10+c^10:=by
  have d:(a^4*c)^2=a^8*c^2:=(by ring);rw[d];rcases le_total a c with h | g
  ·have:a^8*c^2<=c^8*c^2:=mR (pL j h 8) (sN c)
   have e:0<=a^10:=pN j 10;linarith [show c^8*c^2=c^10 by ring]
  ·have:a^8*c^2<=a^8*a^2:=mL (pL k g 2) (pN j 8)
   have e:0<=c^10:=pN k 10;linarith [show a^8*a^2=a^10 by ring]
 linarith
lemma qn {l a b:RR} (g:-l<=a) (h:b<=l) {F:RR->R3->RR} (j:CO (uncurry F) (Icc (-l) l ×ˢ univ)):AM (λ τ=>∫ x,F τ x) (volume.restrict (Icc a b)):=by
 have e:AM (uncurry F) ((volume.restrict (Icc a b)).prod vl):=by
  have d:Icc a b ×ˢ (univ:Set R3) ⊆ Icc (-l) l ×ˢ univ:=sP (λ τ hτ=>⟨g.trans hτ.1,hτ.2.trans h⟩) Subset.rfl;have c:(volume.restrict (Icc a b)).prod (vl:Measure R3) = ((vl:Measure RR).prod vl).restrict (Icc a b ×ˢ univ):=by rw[<- Measure.prod_restrict,Measure.restrict_univ]
  rw[c];exact (j.mono d).aM (mI.prod mUn)
 exact e.integral_prod_right'
lemma w0 {l a b:RR} (g:-l<=a) (h:b<=l) {F:RR->R3->R3->RR} (j:CO (λ p:(RR × R3) × R3=>F p.1.1 p.1.2 p.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ)):AM (λ τ=>∫ x,∫ y,F τ x y) (volume.restrict (Icc a b)):=by
 have d:(Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3) ⊆ (Icc (-l) l ×ˢ univ) ×ˢ univ:=sP (sP (λ τ hτ=>⟨g.trans hτ.1,hτ.2.trans h⟩) Subset.rfl) Subset.rfl;have e:AM (λ p:(RR × R3) × R3=>F p.1.1 p.1.2 p.2) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
  have c:((volume.restrict (Icc a b)).prod (vl:Measure R3)).prod (vl:Measure R3) = (((vl:Measure RR).prod vl).prod vl).restrict ((Icc a b ×ˢ univ) ×ˢ univ):=by rw[<- Measure.prod_restrict,<- Measure.prod_restrict,Measure.restrict_univ]
  rw[c];exact (j.mono d).aM ((mI.prod mUn).prod mUn)
 exact e.integral_prod_right'.integral_prod_right'
set_option maxHeartbeats 600000 in
lemma vh {l E M a b:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (s:Sl l) (hla:-l<=a) (hbl:b<=l) (hE_bd:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E):∃ (A_pb B_pb A_mb B_mb:RR->R3->RR),(∀ τ∈Icc a b,∀ x y:R3,0<=A_pb τ x/\0<=B_pb τ y/\0<=A_mb τ x/\0<=B_mb τ y) /\ (∀ (w:R3->R3),(∀ z k,|(w z).ofLp k|<=1)->∀ τ∈Icc a b,∀ x y:R3,|wy w (q0 s hM τ) (qf s hM τ) x y|<=A_pb τ x*B_pb τ y /\ |wp w (q0 s hM τ) (qf s hM τ) x y|<=A_mb τ x*B_mb τ y) /\ (∀ τ∈Icc a b,Ig (A_pb τ) vl/\Ig (B_pb τ) vl /\ Ig (A_mb τ) vl/\Ig (B_mb τ) vl) /\ I0 (λ τ=>(∫ x,A_pb τ x)*∫ y,B_pb τ y) (Icc a b) vl /\ I0 (λ τ=>(∫ x,A_mb τ x)*∫ y,B_mb τ y) (Icc a b) vl:=by
 have hn:Icc a b ⊆ Icc (-l) l:=λ τ v=>⟨hla.trans v.1,v.2.trans hbl⟩;set N:SW R3 CC:=qj M hM;let S:RR -> C3:=λ τ x=>∫ w:R3,(N:C3) (x-w)*qg (s.u τ) w;let r:F3->RR -> C3:=λ k τ x=>∫ w:R3,(q2 k N:C3) (x-w)*qg (s.u τ) w;let A_pb:RR->R3->RR:=λ τ x=>36*(‖s.u τ x‖^10+‖q0 s hM τ x‖^10+g2 (s.u τ) x+g2 (q0 s hM τ) x +‖q0 s hM τ x‖^2+‖S τ x‖^2+∑ k,‖r k τ x‖^2);let B_pb:RR->R3->RR:=λ τ y=>‖q0 s hM τ y‖^2;let A_mb:RR->R3->RR:=λ τ x=>3*(g2 (q0 s hM τ) x+‖q0 s hM τ x‖^2);let B_mb:RR->R3->RR:=λ τ y=>3*(‖s.u τ y‖^10+‖q0 s hM τ y‖^10+‖S τ y‖^2+‖q0 s hM τ y‖^2);refine ⟨A_pb,B_pb,A_mb,B_mb,?_,?_,?_,?_⟩
 ·intro τ _ x y
  have uf:=qq (s.u τ) x;have ue:=qq (q0 s hM τ) x;exact ⟨by positivity,sN _,by positivity,by positivity⟩
 ·intro w hw τ v x y
  have hτ':τ∈Icc (-l) l:=hn v;obtain ⟨f,T⟩:=s.schwartz τ hτ';obtain ⟨h,hh⟩:=ql s hM hτ';have pl:∀ z:CC,‖qg (λ _:R3=>z) 0‖=‖z‖^5:=λ z=>by dsimp only [qg];rw[nM,cNR,rN (pN (nN _) 4)];ring
  have h5:∀ z:R3,‖qf s hM τ z‖<=‖s.u τ z‖^5+‖S τ z‖+‖q0 s hM τ z‖^5:=λ z=>by
   dsimp only [qf,S]
   calc
    ‖(qg (s.u τ) z - ∫ w,(N:C3) (z-w)*qg (s.u τ) w)-qg (q0 s hM τ) z‖
     <= ‖qg (s.u τ) z‖+‖∫ w,(N:C3) (z-w)*qg (s.u τ) w‖+‖qg (q0 s hM τ) z‖:=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _=‖s.u τ z‖^5+‖S τ z‖+‖q0 s hM τ z‖^5:=by
      have h1:=pl (s.u τ z);have h2:=pl (q0 s hM τ z)
      dsimp only [qg,S] at h1 h2 ⊢;rw[h1,h2]
  have hc:=h5 x;have X:∀ (u:C3),CD RR ∞ u->∀ k,‖pdc k (qg u) x‖<=5*‖u x‖^4*‖pdc k u x‖:=λ u hu k=>by
   rw[zZ hu k x,kb hu k x]
   calc
    ‖2*((‖u x‖^2:RR):CC)*((2*(sR (u x)*pdc k u x).re:RR):CC)*u x+((‖u x‖^4:RR):CC)*pdc k u x‖
     <= ‖2*((‖u x‖^2:RR):CC)*((2*(sR (u x)*pdc k u x).re:RR):CC)*u x‖+‖((‖u x‖^4:RR):CC)*pdc k u x‖:=
      nA _ _
    _=4*‖u x‖^3*|(sR (u x)*pdc k u x).re|+‖u x‖^4*‖pdc k u x‖:=by
      simp only[nM,cNR,rA,aM,aO (sN ‖u x‖),
       aO (pN (nN (u x)) 4)];norm_num;ring
    _<=4*‖u x‖^3*(‖u x‖*‖pdc k u x‖)+‖u x‖^4*‖pdc k u x‖:=by
      have ud:|(sR (u x)*pdc k u x).re|<=‖u x‖*‖pdc k u x‖:=by
       calc
        |(sR (u x)*pdc k u x).re|<=‖sR (u x)*pdc k u x‖:=Complex.abs_re_le_norm _
        _=‖u x‖*‖pdc k u x‖:=by rw[nM,RingHomIsometric.norm_map]
      gcongr
    _=5*‖u x‖^4*‖pdc k u x‖:=by ring
  constructor
  ·
   dsimp only [wy];rw[aM,aO (sN _),mul_comm (A_pb τ x)];refine mL ?_ (sN _);have pb:∀ k,|(w (x-y)).ofLp k*(pdc k (qf s hM τ) x*sR (q0 s hM τ x) - pdc k (q0 s hM τ) x*sR (qf s hM τ x)).re| <= ‖pdc k (qf s hM τ) x‖*‖q0 s hM τ x‖+‖pdc k (q0 s hM τ) x‖*‖qf s hM τ x‖:=λ k=>by
    rw[aM];refine (mL1L (aN _) (hw (x-y) k)).trans ?_
    calc
     |(pdc k (qf s hM τ) x*sR (q0 s hM τ x) -
       pdc k (q0 s hM τ) x*sR (qf s hM τ x)).re|
      <= ‖pdc k (qf s hM τ) x*sR (q0 s hM τ x) -
       pdc k (q0 s hM τ) x*sR (qf s hM τ x)‖:=Complex.abs_re_le_norm _
     _<=‖pdc k (qf s hM τ) x*sR (q0 s hM τ x)‖ +
       ‖pdc k (q0 s hM τ) x*sR (qf s hM τ x)‖:=norm_sub_le _ _
     _=‖pdc k (qf s hM τ) x‖*‖q0 s hM τ x‖+‖pdc k (q0 s hM τ) x‖*‖qf s hM τ x‖:=by simp only[nM,RingHomIsometric.norm_map]
   refine (f2 _ _).trans ((fL λ k _=>pb k).trans ?_);have p4:∀ k,‖pdc k (qf s hM τ) x‖*‖q0 s hM τ x‖+‖pdc k (q0 s hM τ) x‖*‖qf s hM τ x‖ <= 6*‖s.u τ x‖^10+11*‖q0 s hM τ x‖^10+5*‖pdc k (s.u τ) x‖^2 +8*‖pdc k (q0 s hM τ) x‖^2+‖q0 s hM τ x‖^2+‖S τ x‖^2+‖r k τ x‖^2:=λ k=>by
    have pe:‖pdc k (qf s hM τ) x‖<=5*‖s.u τ x‖^4*‖pdc k (s.u τ) x‖+‖r k τ x‖ +5*‖q0 s hM τ x‖^4*‖pdc k (q0 s hM τ) x‖:=by
     rw[v0 s hM hτ' k x];have h1:=X (s.u τ) (by rw[T];exact f.smooth ⊤) k;have h2:=X (q0 s hM τ) (by rw[hh];exact h.smooth ⊤) k
     calc
      ‖pdc k (qg (s.u τ)) x-r k τ x-pdc k (qg (q0 s hM τ)) x‖
       <= ‖pdc k (qg (s.u τ)) x‖+‖r k τ x‖+‖pdc k (qg (q0 s hM τ)) x‖:=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _<=_:=add_le_add (add_le_add h1 le_rfl) h2
    have ul:‖pdc k (qf s hM τ) x‖*‖q0 s hM τ x‖ <= 5*(‖s.u τ x‖^10+‖pdc k (s.u τ) x‖^2+‖q0 s hM τ x‖^10) +(‖r k τ x‖^2+‖q0 s hM τ x‖^2) +5*(‖q0 s hM τ x‖^10+‖pdc k (q0 s hM τ) x‖^2):=by
     have up:=kX (nN (s.u τ x)) (nN (pdc k (s.u τ) x)) (nN (q0 s hM τ x));have uo:‖r k τ x‖*‖q0 s hM τ x‖<=‖r k τ x‖^2+‖q0 s hM τ x‖^2:=by nlinarith [sN (‖r k τ x‖-‖q0 s hM τ x‖)]
     have un:‖q0 s hM τ x‖^4*‖pdc k (q0 s hM τ) x‖*‖q0 s hM τ x‖ <= ‖q0 s hM τ x‖^10+‖pdc k (q0 s hM τ) x‖^2:=by
      have:=sN (‖q0 s hM τ x‖^5-‖pdc k (q0 s hM τ) x‖)
      nlinarith
     have hm:=mR pe (nN (q0 s hM τ x));linarith
    have uk:‖pdc k (q0 s hM τ) x‖*‖qf s hM τ x‖ <= (‖pdc k (q0 s hM τ) x‖^2+‖s.u τ x‖^10) +(‖pdc k (q0 s hM τ) x‖^2+‖S τ x‖^2) +(‖pdc k (q0 s hM τ) x‖^2+‖q0 s hM τ x‖^10):=by
     have hm:=mL hc (nN (pdc k (q0 s hM τ) x));have ui:‖pdc k (q0 s hM τ) x‖*‖s.u τ x‖^5<=‖pdc k (q0 s hM τ) x‖^2+‖s.u τ x‖^10:=by nlinarith [sN (‖pdc k (q0 s hM τ) x‖-‖s.u τ x‖^5)]
     have uh:‖pdc k (q0 s hM τ) x‖*‖S τ x‖<=‖pdc k (q0 s hM τ) x‖^2+‖S τ x‖^2:=by nlinarith [sN (‖pdc k (q0 s hM τ) x‖-‖S τ x‖)]
     have ug:‖pdc k (q0 s hM τ) x‖*‖q0 s hM τ x‖^5<=‖pdc k (q0 s hM τ) x‖^2+‖q0 s hM τ x‖^10:=by nlinarith [sN (‖pdc k (q0 s hM τ) x‖-‖q0 s hM τ x‖^5)]
     linarith
    linarith
   refine (fL λ k _=>p4 k).trans ?_;simp only[fA,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul,<- fM];push_cast;change _<=A_pb τ x;dsimp only [A_pb,g2,pdc];have pq:0<=‖s.u τ x‖^10:=(by positivity);have pp:0<=‖q0 s hM τ x‖^10:=by positivity
   have po:0<=∑ k,‖fderiv RR (s.u τ) x (e3 k)‖^2:=fN λ _ _=>sN _;have pn:0<=∑ k,‖fderiv RR (q0 s hM τ) x (e3 k)‖^2:=fN λ _ _=>sN _;have ua:0<=‖q0 s hM τ x‖^2:=sN _;have u9:0<=‖S τ x‖^2:=sN _;have u8:0<=∑ k,‖r k τ x‖^2:=fN λ _ _=>sN _;linarith
  ·
   dsimp only [wp];rw[aM,mul_comm (A_mb τ x)];refine mul_le_mul ?_ ?_ (aN _) (by positivity)
   ·calc
     |(qf s hM τ y*sR (q0 s hM τ y)).im|
      <= ‖qf s hM τ y*sR (q0 s hM τ y)‖:=Complex.abs_im_le_norm _
     _=‖qf s hM τ y‖*‖q0 s hM τ y‖:=by rw[nM,RingHomIsometric.norm_map]
     _<=(‖s.u τ y‖^5+‖S τ y‖+‖q0 s hM τ y‖^5)*‖q0 s hM τ y‖:=
       mR (h5 y) (nN _)
     _<=B_mb τ y:=by
       dsimp only [B_mb]
       have h1:‖s.u τ y‖^5*‖q0 s hM τ y‖<=‖s.u τ y‖^10+‖q0 s hM τ y‖^2:=by nlinarith [sN (‖s.u τ y‖^5-‖q0 s hM τ y‖)]
       have h2:‖S τ y‖*‖q0 s hM τ y‖<=‖S τ y‖^2+‖q0 s hM τ y‖^2:=by nlinarith [sN (‖S τ y‖-‖q0 s hM τ y‖)]
       have h3:‖q0 s hM τ y‖^5*‖q0 s hM τ y‖<=‖q0 s hM τ y‖^10+‖q0 s hM τ y‖^2:=by nlinarith [sN (‖q0 s hM τ y‖^5-‖q0 s hM τ y‖)]
       have pq:0<=‖s.u τ y‖^10:=(by positivity);have pp:0<=‖q0 s hM τ y‖^10:=by positivity
       have po:0<=‖S τ y‖^2:=(by positivity);have pn:0<=‖q0 s hM τ y‖^2:=by positivity
       linarith
   ·refine (f2 _ _).trans ?_
    have u1:∀ k,|(w (x-y)).ofLp k*(pdc k (q0 s hM τ) x*sR (q0 s hM τ x)).im| <= ‖pdc k (q0 s hM τ) x‖^2+‖q0 s hM τ x‖^2:=λ k=>by
     rw[aM];refine (mL1L (aN _) (hw (x-y) k)).trans ?_
     calc
      |(pdc k (q0 s hM τ) x*sR (q0 s hM τ x)).im|
       <= ‖pdc k (q0 s hM τ) x‖*‖q0 s hM τ x‖:=by
        calc
         _<=‖pdc k (q0 s hM τ) x*sR (q0 s hM τ x)‖:=Complex.abs_im_le_norm _
         _=_:=by rw[nM,RingHomIsometric.norm_map]
      _<=‖pdc k (q0 s hM τ) x‖^2+‖q0 s hM τ x‖^2:=by nlinarith [sN (‖pdc k (q0 s hM τ) x‖-‖q0 s hM τ x‖)]
    refine (fL λ k _=>u1 k).trans ?_;rw[fA,Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul];push_cast;dsimp only [A_mb,g2,pdc];have pr:0<=∑ k,‖fderiv RR (q0 s hM τ) x (e3 k)‖^2:=fN λ _ _=>sN _;linarith
 ·
  intro τ v;have hτ':τ∈Icc (-l) l:=hn v;obtain ⟨f,T⟩:=s.schwartz τ hτ';obtain ⟨h,hh⟩:=ql s hM hτ';have B:Integrable (λ x=>‖s.u τ x‖^10) volume:=by rw[T];exact sIP f 10 (by norm_num)
  have q:Integrable (λ x=>‖q0 s hM τ x‖^10) volume:=by rw[hh];exact sIP h 10 (by norm_num)
  have A:Integrable (λ x=>‖q0 s hM τ x‖^2) volume:=by rw[hh];exact sIP h 2 (by norm_num)
  have hp:Integrable (g2 (s.u τ)) volume:=by rw[T];exact qp f
  have F:Integrable (g2 (q0 s hM τ)) volume:=by rw[hh];exact qp h
  have m:Cn (qg (s.u τ)):=by rw[T];exact (Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous
  have W:Ig (λ w=>‖qg (s.u τ) w‖) vl:=by
   have p1:(λ w=>‖qg (s.u τ) w‖)=λ w=>‖(qi f:C3) w‖:=by ext w;rw[T,qK];rfl
   rw[p1];exact (qi f).integrable.norm
  have V:Ig (λ w=>‖qg (s.u τ) w‖^2) vl:=by
   have p1:(λ w=>‖qg (s.u τ) w‖^2)=λ w=>‖s.u τ w‖^10:=by ext w;dsimp only [qg];rw[nM,cNR,rN (by positivity)];ring
   rw[p1];exact B
  have h6:Ig (λ x=>‖S τ x‖^2) vl:=(zB N m W V).1;have hq:∀ k,Ig (λ x=>‖r k τ x‖^2) vl:=λ k=>(zB (q2 k N) m W V).1;refine ⟨((((((B.add q).add hp).add F).add A).add h6).add (iFS fU λ k _=>hq k)).const_mul 36,A,(F.add A).const_mul 3,(((B.add q).add h6).add A).const_mul 3⟩
 ·
  set C:RR:=∫ z,‖(N:C3) z‖;set h8:F3->RR:=λ k=>∫ z,‖(q2 k N:C3) z‖;obtain ⟨hr,py⟩:=N.decay' 0 0;have hCK0':∀ z,‖(N:C3) z‖<=max hr 0:=λ z=>by
   have h:=py z;rw[pow_zero,one_mul,nIF0] at h;exact h.trans (l1 _ _)
  set c:RR:=C+max hr 0*(8*E);set e:RR:=1024*(c^4*(4096*(3*E)^3));set d:RR:=3*E/(4*π^2*M^2);have ph:0<=C:=iNn λ _=>nN _;have px:0<=c:=(by positivity);have pg:0<=e:=by positivity
  have pi:0<=d:=by positivity
  have h7:I0 (λ τ=>∫ x,‖s.u τ x‖^10) (Icc a b) vl:=s.L10_loc.mono_set hn;have g:=qu hl hE s hE_bd hM;have m:CO (uncurry λ τ x=>qg (s.u τ) x) (Icc (-l) l ×ˢ univ):=(Complex.continuous_ofReal.comp_continuousOn (s.smooth.cO.n.pow 4)).mul s.smooth.cO;have U:CO (uncurry S) (Icc (-l) l ×ˢ univ):=qB hl hE s hE_bd N m λ _ _ _=>qM _;have hd:∀ k,CO (uncurry (r k)) (Icc (-l) l ×ˢ univ):=λ k=>qB hl hE s hE_bd (q2 k N) m λ _ _ _=>qM _;have h9:CO (uncurry λ τ x=>g2 (s.u τ) x) (Icc (-l) l ×ˢ univ):=
   continuousOn_finset_sum fU λ j _=>((qF hl s.smooth j).cO.n).pow 2
  have L:CO (uncurry λ τ x=>g2 (q0 s hM τ) x) (Icc (-l) l ×ˢ univ):=
   continuousOn_finset_sum fU λ j _=>(g.2.1 j).n.pow 2
  have hj:AM (λ τ=>∫ x,A_pb τ x) (volume.restrict (Icc a b)):=qn hla hbl (continuousOn_const.mul ((((((s.smooth.cO.n.pow 10).add (g.1.n.pow 10)).add h9).add L).add (g.1.n.pow 2)).add (U.n.pow 2) |>.add (continuousOn_finset_sum fU λ k _=>(hd k).n.pow 2)));have hg:AM (λ τ=>∫ y,B_pb τ y) (volume.restrict (Icc a b)):=qn hla hbl (g.1.n.pow 2);have hk:AM (λ τ=>∫ x,A_mb τ x) (volume.restrict (Icc a b)):=qn hla hbl (continuousOn_const.mul (L.add (g.1.n.pow 2)));have hi:AM (λ τ=>∫ y,B_mb τ y) (volume.restrict (Icc a b)):=qn hla hbl (continuousOn_const.mul ((((s.smooth.cO.n.pow 10).add (g.1.n.pow 10)).add (U.n.pow 2)).add (g.1.n.pow 2)));have P:∀ τ∈Icc a b,(∫ x,A_pb τ x)<=36*(e+3*E+3*E+d) +36*(1+1024+C^2+∑ k,h8 k^2)*∫ x,‖s.u τ x‖^10 /\ (∫ y,B_pb τ y)<=d /\ (∫ x,A_mb τ x)<=3*(3*E+d) /\ (∫ y,B_mb τ y)<=3*(e+d)+3*(1+1024+C^2)*∫ x,‖s.u τ x‖^10:=λ τ v=>by
   have hτ':τ∈Icc (-l) l:=hn v;obtain ⟨f,T⟩:=s.schwartz τ hτ';have Q:q0 s hM τ=(qA M hM f:C3):=funext (we s hM T);have he:=wU f;have uq:energy (f:R3->ℂ)<=(6/5)*E:=by rw[<- T];exact hE_bd τ hτ'
   have p3:∫ x,g2 (s.u τ) x<=3*E:=by
    have uc:0<=∫ x,‖(f:C3) x‖^6:=iNn λ _=>by positivity
    rw[T];linarith
   have pz:∫ x,‖s.u τ x‖^6<=8*E:=by
    have ub:0<=∫ x,g2 (f:C3) x:=iNn λ _=>qq _ _;rw[T];linarith
   have u6:∫ x,g2 (q0 s hM τ) x<=3*E:=by rw[Q];exact (ky M hM f).trans (by rw[<- T];exact p3)
   have p9:∫ x,‖q0 s hM τ x‖^2<=d:=by
    rw[Q];have h1:=vz hM f;have hv:0<=∫ x,‖(qA M hM f:C3) x‖^2:=iNn λ _=>sN _;have ht:∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2=∫ x,g2 (f:C3) x:=by unfold g2;exact (iF fU λ j _=>by simpa [qx] using ((q2 j f).memLp 2 volume).n.integrable_sq).symm
    rw[ht] at h1;have pf:0<=∫ x,g2 (f:C3) x:=iNn λ _=>qq _ _;have pc:=pL (rNN hv _) h1 2;rw[<- rC ((∫ x,‖(qA M hM f:R3->ℂ) x‖^2)^(1/2:ℝ)) 2,<- rRM hv,mul_pow,<- rC ((∫ x,g2 (f:C3) x)^(1/2:RR)) 2,<- rRM pf] at pc;have u7:(1/2:RR)*(2:ℕ)=1:=(by norm_num);rw[u7,r1,r1] at pc;have h2:(2*π*M)⁻¹^2*∫ x,g2 (f:C3) x<=(2*π*M)⁻¹^2*(3*E):=mL (by rw[<- T];exact p3) (sN _);refine (pc.trans h2).trans_eq ?_;dsimp only [d];field_simp [Real.pi_pos.ne',hM.ne'];ring
   have pw:∫ x,‖q0 s hM τ x‖^10<=1024*(∫ x,‖s.u τ x‖^10)+e:=by
    have hy:∀ x:R3,‖(qD M hM f:C3) x‖<=c:=λ x=>by
     rw[zb hM f x];have H:Ig (λ w:R3=>‖(N:C3) (x-w)‖) vl:=by
      have u3:MeasurePreserving (λ w:R3=>x+(-w)) vl vl:=(measurePreserving_add_left (vl:Measure R3) x).comp (Measure.measurePreserving_neg (vl:Measure R3));exact (u3.integrable_comp_of_integrable N.integrable.norm).congr (aA _ λ w=>by simp[sub_eq_add_neg])
     have R:Ig (λ w:R3=>‖(f:C3) w‖^6) vl:=sIP f 6 (by norm_num);have ho:∀ w:R3,‖(N:C3) (x-w)*(f:C3) w‖ <= ‖(N:C3) (x-w)‖+max hr 0*‖(f:C3) w‖^6:=λ w=>by rw[nM];have h1:=mL (qU ((f:C3) w)) (nN ((N:C3) (x-w)));have h2:=mR (hCK0' (x-w)) (pN (nN ((f:C3) w)) 6);nlinarith
     have hz:Ig (λ w:R3=>‖(N:C3) (x-w)*(f:C3) w‖) vl:=(H.add (R.const_mul (max hr 0))).mono' ((N.cn.comp (cC.sub c0)).mul f.cn).n.aM (aA _ λ w=>by rw[rN (nN _)];exact ho w)
     calc
      ‖∫ w:R3,(N:C3) (x-w)*(f:C3) w‖
       <= ∫ w:R3,‖(N:C3) (x-w)*(f:C3) w‖:=nIL _
      _<=∫ w:R3,(‖(N:C3) (x-w)‖+max hr 0*‖(f:C3) w‖^6):=
        iE hz (H.add (R.const_mul _)) ho
      _=(∫ w:R3,‖(N:C3) (x-w)‖)+max hr 0*∫ w:R3,‖(f:C3) w‖^6:=by rw[iA H (R.const_mul _),iCM]
      _<=c:=by
        rw[integral_sub_left_eq_self (λ z=>‖(N:R3->ℂ) z‖) volume x,<- T]
        exact add_le_add le_rfl (mL pz (lMR _ _))
    have p6:∫ x,‖(qD M hM f:C3) x‖^6<=4096*(3*E)^3:=by
     have pa:=OMA.Energy3D.sobolev_L6_le_H1 (qD M hM f);have pk:∑ j,∫ x,‖OMA.Energy3D.pdc j (qD M hM f:C3) x‖^2=∫ x,g2 (qD M hM f:C3) x:=by
      have pt:∀ j,Ig (λ x:R3=>‖OMA.Energy3D.pdc j (qD M hM f:C3) x‖^2) vl:=λ j=>((q2 j (qD M hM f)).memLp 2 vl).n.integrable_sq.congr (aA _ λ x=>by simp[OMA.Energy3D.pdc,OMA.Energy3D.e3,qx,e3]);rw[<- iF fU λ j _=>pt j];rfl
     rw[pk] at pa;have ps:∫ x,g2 (qD M hM f:C3) x<=3*E:=(kx M hM f).trans (by rw[<- T];exact p3);exact pa.trans (mL (pL (iNn λ _=>qq _ _) ps 3) (by norm_num))
    have pd:∀ x:R3,‖q0 s hM τ x‖^10<=1024*‖s.u τ x‖^10+1024*(c^4*‖(qD M hM f:C3) x‖^6):=λ x=>by
     rw[Q,qA,SchwartzMap.sub_apply,T];have pj:‖(f:C3) x-(qD M hM f:C3) x‖<=‖(f:C3) x‖+‖(qD M hM f:C3) x‖:=norm_sub_le _ _;have p5:∀ a b:RR,0<=a->0<=b->(a+b)^10<=1024*a^10+1024*b^10:=λ a b ha hb=>by
      rcases le_total a b with um | uj
      ·have:(a+b)^10<=(2*b)^10:=pL (by linarith) (by linarith) 10
       have pr:0<=a^10:=pN ha 10;linarith [show (2*b)^10=1024*b^10 by ring]
      ·have:(a+b)^10<=(2*a)^10:=pL (by linarith) (by linarith) 10
       have pr:0<=b^10:=pN hb 10;linarith [show (2*a)^10=1024*a^10 by ring]
     have u4:‖(qD M hM f:C3) x‖^10<=c^4*‖(qD M hM f:C3) x‖^6:=by
      have h4:‖(qD M hM f:C3) x‖^4<=c^4:=pL (nN _) (hy x) 4
      calc
       ‖(qD M hM f:C3) x‖^10=‖(qD M hM f:C3) x‖^4*‖(qD M hM f:C3) x‖^6:=by ring
       _<=c^4*‖(qD M hM f:C3) x‖^6:=mR h4 (by positivity)
     have:=(pL (nN _) pj 10).trans (p5 _ _ (nN _) (nN _))
     linarith
    have p7:Ig (λ x=>‖q0 s hM τ x‖^10) vl:=by rw[Q];exact sIP (qA M hM f) 10 (by norm_num)
    have h0:Ig (λ x=>‖s.u τ x‖^10) vl:=by rw[T];exact sIP f 10 (by norm_num)
    have Z:Ig (λ x=>‖(qD M hM f:C3) x‖^6) vl:=sIP (qD M hM f) 6 (by norm_num)
    calc
     ∫ x,‖q0 s hM τ x‖^10
      <= ∫ x,(1024*‖s.u τ x‖^10+1024*(c^4*‖(qD M hM f:C3) x‖^6)):=
       iE p7 ((h0.const_mul 1024).add ((Z.const_mul _).const_mul 1024)) pd
     _=1024*(∫ x,‖s.u τ x‖^10)+1024*(c^4*∫ x,‖(qD M hM f:C3) x‖^6):=by
       rw[iA (h0.const_mul _) ((Z.const_mul _).const_mul _),
        iCM,iCM,iCM]
     _<=1024*(∫ x,‖s.u τ x‖^10)+e:=
       add_le_add le_rfl (mL (mL p6 (by positivity)) (by norm_num))
   have B:Integrable (λ x=>‖s.u τ x‖^10) volume:=by rw[T];exact sIP f 10 (by norm_num)
   have q:Integrable (λ x=>‖q0 s hM τ x‖^10) volume:=by rw[Q];exact sIP (qA M hM f) 10 (by norm_num)
   have A:Integrable (λ x=>‖q0 s hM τ x‖^2) volume:=by rw[Q];exact sIP (qA M hM f) 2 (by norm_num)
   have hp:Integrable (g2 (s.u τ)) volume:=by rw[T];exact qp f
   have F:Integrable (g2 (q0 s hM τ)) volume:=by rw[Q];exact qp (qA M hM f)
   have K:Cn (qg (s.u τ)):=by rw[T];exact (Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous
   have J:Ig (λ w=>‖qg (s.u τ) w‖) vl:=by
    have p1:(λ w=>‖qg (s.u τ) w‖)=λ w=>‖(qi f:C3) w‖:=by ext w;rw[T,qK];rfl
    rw[p1];exact ((qi f).integrable (μ:=volume)).norm
   have D:(λ w=>‖qg (s.u τ) w‖^2)=λ w=>‖s.u τ w‖^10:=by ext w;dsimp only [qg];rw[nM,cNR,rN (by positivity)];ring
   have I:Integrable (λ w=>‖qg (s.u τ) w‖^2) volume:=by rw[D];exact B
   have p:=zB N K J I;have G:∀ k,Ig (λ x=>‖r k τ x‖^2) vl /\ ∫ x,‖r k τ x‖^2<=h8 k^2*∫ x,‖s.u τ x‖^10:=λ k=>by
    have h:=zB (q2 k N) K J I;have h2:=h.2;rw[D] at h2;exact ⟨h.1,h2⟩
   have u0:∫ x,‖S τ x‖^2<=C^2*∫ x,‖s.u τ x‖^10:=by
    have h:=p.2;rwa [D] at h
   refine ⟨?_,p9,?_,?_⟩
   ·dsimp only [A_pb]
    have p0:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10) vl:=B.add q;have p8:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10+g2 (s.u τ) x) vl:=p0.add hp;have pv:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10+g2 (s.u τ) x+g2 (q0 s hM τ) x) vl:=p8.add F;have pu:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10+g2 (s.u τ) x+g2 (q0 s hM τ) x+‖q0 s hM τ x‖^2) vl:=pv.add A;have u5:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10+g2 (s.u τ) x+g2 (q0 s hM τ) x+‖q0 s hM τ x‖^2+‖S τ x‖^2) vl:=pu.add p.1;rw[iCM,iA u5 (iFS fU λ k _=>(G k).1),iA pu p.1,iA pv A,iA p8 F,iA p0 hp,iA B q,iF fU λ k _=>(G k).1];have u2:∑ k,∫ x,‖r k τ x‖^2<=(∑ k,h8 k^2)*∫ x,‖s.u τ x‖^10:=by rw[Finset.sum_mul];exact fL λ k _=>(G k).2
    linarith
   ·dsimp only [A_mb];rw[iCM,iA F A];linarith
   ·dsimp only [B_mb]
    have p0:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10) vl:=B.add q;have p8:Ig (λ x=>‖s.u τ x‖^10+‖q0 s hM τ x‖^10+‖S τ x‖^2) vl:=p0.add p.1;rw[iCM,iA p8 A,iA p0 p.1,iA B q];linarith
  constructor
  ·set C1:RR:=36*(e+3*E+3*E+d)*d
   set C2:RR:=36*(1+1024+C^2+∑ k,h8 k^2)*d;have p2:I0 (λ τ=>C1+C2*∫ x,‖s.u τ x‖^10) (Icc a b) vl:=(iOC (hs:=mIL.ne)).add (h7.const_mul C2);refine p2.mono' (hj.mul hg) ?_;filter_upwards [aR mI] with τ v;have hx:0<=∫ x,A_pb τ x:=iNn λ x=>mN (by norm_num) (aD (aD (aD (aD (aD (aD (pN (nN _) 10) (pN (nN _) 10)) (qq _ _)) (qq _ _)) (sN _)) (sN _)) (fN λ _ _=>sN _));have Y:0<=∫ y,B_pb τ y:=iNn λ _=>sN _;have pm:0<=∫ x,‖s.u τ x‖^10:=iNn λ _=>pN (nN _) 10;rw[rN (mN hx Y)];have h1:=(P τ v).1;have h2:=(P τ v).2.1
   calc
    (∫ x,A_pb τ x)*∫ y,B_pb τ y
     <= (36*(e+3*E+3*E+d) +
       36*(1+1024+C^2+∑ k,h8 k^2)*∫ x,‖s.u τ x‖^10)*d:=
      mul_le_mul h1 h2 Y (by positivity)
    _=C1+C2*∫ x,‖s.u τ x‖^10:=by dsimp only [C1,C2];ring
  ·set C1:RR:=(3*(3*E+d))*(3*(e+d))
   set C2:RR:=(3*(3*E+d))*(3*(1+1024+C^2));have p2:I0 (λ τ=>C1+C2*∫ x,‖s.u τ x‖^10) (Icc a b) vl:=(iOC (hs:=mIL.ne)).add (h7.const_mul C2);refine p2.mono' (hk.mul hi) ?_;filter_upwards [aR mI] with τ v;have hx:0<=∫ x,A_mb τ x:=iNn λ x=>mN (by norm_num) (aD (qq _ _) (sN _));have Y:0<=∫ y,B_mb τ y:=iNn λ y=>mN (by norm_num) (aD (aD (aD (pN (nN _) 10) (pN (nN _) 10)) (sN _)) (sN _));have pm:0<=∫ x,‖s.u τ x‖^10:=iNn λ _=>pN (nN _) 10;rw[rN (mN hx Y)];have h3:=(P τ v).2.2.1;have h4:=(P τ v).2.2.2
   calc
    (∫ x,A_mb τ x)*∫ y,B_mb τ y
     <= (3*(3*E+d))*(3*(e+d)+3*(1+1024+C^2)*∫ x,‖s.u τ x‖^10):=
      mul_le_mul h3 h4 Y (by positivity)
    _=C1+C2*∫ x,‖s.u τ x‖^10:=by dsimp only [C1,C2];ring
def z6 (J b a R:RR) (u:C3):RR:=
 ∫ x,∫ y,q1 R x*q1 R y*rho u y *∑ j,(q9 J b a (x-y)).ofLp j*mom u j x
lemma z2 {J h e:RR} (k:2<=J) (j:0 < h) (g:0 < e) (z:R3):‖q9 J h e z‖<=1:=by
 dsimp only [q9];rw[norm_smul,rA,abs_div,aO (zu k _),aOP (qo g z)];have d:ar J h (q7 e z)<=1:=zX k j _;have c:‖z‖<=q7 e z:=wh e z;have b:‖z‖/q7 e z<=1:=(div_le_one (qo g z)).mpr c;have a:0<q7 e z:=qo g z
 calc
  ar J h (q7 e z)/q7 e z*‖z‖
   = ar J h (q7 e z)*(‖z‖/q7 e z):=by ring
  _<=1*1:=mul_le_mul d b (by positivity) zero_le_one
  _=1:=one_mul 1
lemma ku {J N L R E M P:RR} (V:2<=J) (T:0 < N) (Q:0 < L) (hE:0 < E) (X:0 < M) (W:0 < P) (u:SW R3 CC) (U:∫ x,g2 (u:C3) x<=3*E) (S:M^2*∫ x,‖(u:C3) x‖^2<=P^2):|z6 J N L R (u:C3)|<=√(3*E)*P^3*M⁻¹^3:=by
 have B:∫ x,‖(u:C3) x‖^2<=P^2*M⁻¹^2:=by
  have C:=mL S (sN M⁻¹);have G:M⁻¹^2*(M^2*∫ x,‖(u:C3) x‖^2)=∫ x,‖(u:C3) x‖^2:=by field_simp [X.ne']
  linarith [show M⁻¹^2*P^2=P^2*M⁻¹^2 by ring]
 have w:∀ x y:R3,|q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x| <= (‖(u:C3) x‖*√(g2 (u:C3) x))*‖(u:C3) y‖^2:=λ x y=>by
  have D:|∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x| <= ‖(u:C3) x‖*√(g2 (u:C3) x):=by
   have C:(∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x)^2 <= (∑ j,((q9 J N L (x-y)).ofLp j)^2)*∑ j,(mom (u:C3) j x)^2:=Finset.sum_mul_sq_le_sq_mul_sq fU _ _;have G:∑ j,((q9 J N L (x-y)).ofLp j)^2<=1:=by
    have z:∑ j,((q9 J N L (x-y)).ofLp j)^2=‖q9 J N L (x-y)‖^2:=by rw[EuclideanSpace.norm_sq_eq];simp[rA,sq_abs]
    rw[z];nlinarith [z2 V T Q (x-y),nN (q9 J N L (x-y))]
   have h3:∑ j,(mom (u:C3) j x)^2<=‖(u:C3) x‖^2*g2 (u:C3) x:=by
    dsimp only [g2];rw[fM];refine fL λ j _=>?_;have I:|mom (u:C3) j x|<=‖(u:C3) x‖*‖fderiv RR (u:C3) x (e3 j)‖:=by
     dsimp only [mom,pdc]
     calc
      |(sR ((u:C3) x)*fderiv RR (u:C3) x (e3 j)).im|
       <= ‖sR ((u:C3) x)*fderiv RR (u:C3) x (e3 j)‖:=Complex.abs_im_le_norm _
      _=‖(u:R3->ℂ) x‖*‖fderiv ℝ (u:R3->ℂ) x (e3 j)‖:=by rw[nM,RingHomIsometric.norm_map]
    have v:=pL (aN _) I 2;rwa [sq_abs,mul_pow] at v
   have K:(∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x)^2 <= (‖(u:C3) x‖*√(g2 (u:C3) x))^2:=by rw[mul_pow,rS (qq _ _)];exact C.trans ((mR G (fN λ _ _=>sN _)).trans (by linarith))
   rw[<- Real.sqrt_sq_eq_abs];exact (rSqL K).trans_eq (rSqS (mN (nN _) (rSqN _)))
  dsimp only [rho];rw[aM,aM,aM,aO (qt R x),aO (qt R y),aO (sN ‖(u:C3) y‖)];have F:q1 R x*q1 R y<=1:=by
   have:=qt R x;have:=qt R y
   have:=qP R x;have:=qP R y;nlinarith
  calc
   q1 R x*q1 R y*‖(u:C3) y‖^2*|∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x|
    <= 1*‖(u:C3) y‖^2*(‖(u:C3) x‖*√(g2 (u:C3) x)):=
     mul_le_mul (mR F (sN _)) D (aN _) (by positivity)
   _=_:=by ring
 have b:Ig (λ x:R3=>‖(u:C3) x‖^2) vl:=sIP u 2 (by norm_num);have e:Ig (g2 (u:C3)) vl:=qp u;have a:Ig (λ x:R3=>‖(u:C3) x‖*√(g2 (u:C3) x)) vl:=by
  refine (b.add e).mono' ?_ (aA _ λ x=>?_)
  ·exact (u.cn.n.mul (Real.continuous_sqrt.comp (cS fU λ j _=>((q2 j u).cn.n.pow 2)))).aM
  ·rw[rN (by positivity)]
   dsimp only [Pi.add_apply];have v:=sN (‖(u:C3) x‖ - √(g2 (u:C3) x));have H:√(g2 (u:C3) x)^2=g2 (u:C3) x:=rS (qq _ _);nlinarith
 have r:∫ x,‖(u:C3) x‖*√(g2 (u:C3) x)<=√(3*E)*P*M⁻¹:=by
  have C:=wR (λ _=>nN _) (λ _=>rSqN _) b (by simpa [rS (qq _ _)] using e) a;have m:(λ x:R3=>√(g2 (u:C3) x)^2)=g2 (u:C3):=funext λ x=>rS (qq _ _);rw[m] at C;have t:√(∫ x,‖(u:C3) x‖^2)<=P*M⁻¹:=(rSqL B).trans_eq (by rw[<- mul_pow,rSqS (by positivity)]);have s:√(∫ x,g2 (u:C3) x)<=√(3*E):=rSqL U
  calc
   ∫ x,‖(u:C3) x‖*√(g2 (u:C3) x)
    <= √(∫ x,‖(u:C3) x‖^2)*√(∫ x,g2 (u:C3) x):=C
   _<=(P*M⁻¹)*√(3*E):=mul_le_mul t s (rSqN _) (by positivity)
   _=√(3*E)*P*M⁻¹:=by ring
 dsimp only [z6];have g:∀ x:R3,‖∫ y,q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖ <= (‖(u:C3) x‖*√(g2 (u:C3) x))*∫ y,‖(u:C3) y‖^2:=λ x=>by
  have h:Ig (λ y:R3=>(‖(u:C3) x‖*√(g2 (u:C3) x))*‖(u:C3) y‖^2) vl:=b.const_mul _;have A:Cn (λ y:R3=>q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x):=by refine (((cC.mul (q4 R).cn).mul (u.cn.n.pow 2)).mul (cS fU λ j _=>((q8 V T Q j).cn.comp (cC.sub c0)).mul cC))
  have q:Ig (λ y:R3=>‖q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖) vl:=h.mono' A.n.aM (aA _ λ y=>by rw[rN (nN _),rA];exact w x y)
  calc
   ‖∫ y,q1 R x*q1 R y*rho (u:C3) y *
     ∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖
    <= ∫ y,‖q1 R x*q1 R y*rho (u:C3) y *
     ∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖:=nIL _
   _<=∫ y,(‖(u:C3) x‖*√(g2 (u:C3) x))*‖(u:C3) y‖^2:=
     iE q h λ y=>by rw[rA];exact w x y
   _=(‖(u:C3) x‖*√(g2 (u:C3) x))*∫ y,‖(u:C3) y‖^2:=iCM _ _
 have c:AM (λ x:R3=>‖∫ y,q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖) vl:=by
  have k:Cn (λ p:R3 × R3=>q1 R p.1*q1 R p.2*rho (u:C3) p.2 *∑ j,(q9 J N L (p.1-p.2)).ofLp j*mom (u:C3) j p.1):=by refine ((((q4 R).cn.comp c1).mul ((q4 R).cn.comp c2)).mul ((u.cn.comp c2).n.pow 2)).mul (cS fU λ j _=>((q8 V T Q j).cn.comp (c1.sub c2)).mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp (u.cn.comp c1)).mul ((q2 j u).cn.comp c1))))
  exact k.aM.integral_prod_right'.n
 have d:Ig (λ x:R3=>‖∫ y,q1 R x*q1 R y*rho (u:C3) y *∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖) vl:=(a.mul_const _).mono' c (aA _ λ x=>by rw[rN (nN _)];exact g x)
 calc
  |∫ x,∫ y,q1 R x*q1 R y*rho (u:C3) y *
    ∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x|
   <= ∫ x,‖∫ y,q1 R x*q1 R y*rho (u:C3) y *
    ∑ j,(q9 J N L (x-y)).ofLp j*mom (u:C3) j x‖:=by rw[<- rA];exact nIL _
  _<=∫ x,(‖(u:C3) x‖*√(g2 (u:C3) x))*∫ y,‖(u:C3) y‖^2:=
    iE d (a.mul_const _) g
  _=(∫ x,‖(u:C3) x‖*√(g2 (u:C3) x))*∫ y,‖(u:C3) y‖^2:=
    integral_mul_const _ _
  _<=(√(3*E)*P*M⁻¹)*(P^2*M⁻¹^2):=
    mul_le_mul r B (iNn λ _=>sN _) (by positivity)
  _=√(3*E)*P^3*M⁻¹^3:=by ring
def zy (J b a R:RR) (u e:C3):RR:=
 ∫ x,∫ y,q1 R x*q1 R y *((-2*(∑ k,pd k (mom u k) y)+2*(e y*sR (u y)).im) *(∑ j,(q9 J b a (x-y)).ofLp j*mom u j x) +rho u y*∑ j,(q9 J b a (x-y)).ofLp j *((∑ k,pd k (qJ u j k) x) - (2/3)*pd j (λ w=>‖u w‖^6) x - (pdc j e x*sR (u x)-pdc j u x*sR (e x)).re))
set_option maxHeartbeats 600000 in
lemma v7 {J q p R:RR} (r:2<=J) (n:0<q) (m:0<p) (t:0 < R) (j k:F3) (y:R3) {f:R3->RR} (s:CD RR ∞ f):∫ x,(q1 R x*(q9 J q p (x-y)).ofLp j)*pd k f x = -(∫ x,q1 R x*qk J q p j k (x-y)*f x) - (∫ x,pd k (q1 R) x*(q9 J q p (x-y)).ofLp j*f x):=by
 have a:CD RR 1 (λ z:R3=>q1 R z*(q9 J q p (z-y)).ofLp j):=((q4 R).of_le (WithTop.coe_le_coe.mpr le_top)).mul (((q8 r n m j).of_le (by norm_num)).comp (dI.sub dC));rw[wi a ((qb t).mul_right) (s.of_le (WithTop.coe_le_coe.mpr le_top)) k];have b:(λ x:R3=>pd k (λ z=>q1 R z*(q9 J q p (z-y)).ofLp j) x*f x) = λ x=>pd k (q1 R) x*(q9 J q p (x-y)).ofLp j*f x +q1 R x*qk J q p j k (x-y)*f x:=by ext x;have h:=vF (f:=q1 R) (g:=λ z=>(q9 J q p (z-y)).ofLp j) ((q4 R).df (by simp) x) (((q8 r n m j).comp (dI.sub dC)).df (by norm_num) x) k;have e:=wS (f:=λ z=>(q9 J q p z).ofLp j) (y:=y) ((q8 r n m j).df (by norm_num) (x-y)) k;rw[h,e,qT r n m j k (x-y)];ring
 rw[b];have d:Ig (λ x:R3=>pd k (q1 R) x*(q9 J q p (x-y)).ofLp j*f x) vl:=(((q3 (q4 R) (e3 k)).cn.mul ((q8 r n m j).cn.comp (c0.sub cC))).mul s.cn).iC ((q5 (qb t) (e3 k)).mul_right.mul_right);have c:Ig (λ x:R3=>q1 R x*qk J q p j k (x-y)*f x) vl:=(((q4 R).cn.mul ((qr r n m j k).cn.comp (c0.sub cC))).mul s.cn).iC ((qb t).mul_right.mul_right);rw[iA d c];ring
lemma v8 {J m h R b c:RR} (A:2<=J) (s:0 < m) (q:0 < h) (w:0 < R) (d:0 < b) (e:0 < c) (j k:F3) (y:R3) {f g:R3->RR} (v:CD RR ∞ f) (u:Ig g vl) (p:∀ x:R3,|pd k (q1 R) x|<=b/R) (t:∀ z:R3,|(q9 J m h z).ofLp j|<=c) (r:∀ x:R3,|f x|<=g x):|∫ x,pd k (q1 R) x*(q9 J m h (x-y)).ofLp j*f x| <= (b*c/R)*∫ x,g x:=by
 have a:Ig (λ x:R3=>‖pd k (q1 R) x*(q9 J m h (x-y)).ofLp j*f x‖) vl:=((((q3 (q4 R) (e3 k)).cn.mul ((q8 A s q j).cn.comp (c0.sub cC))).mul v.cn).iC ((q5 (qb w) (e3 k)).mul_right.mul_right)).n
 calc
  |∫ x,_|<=∫ x,‖_‖:=by rw[<- rA];exact nIL _
  _<=∫ x,(b*c/R)*g x:=iE a (u.const_mul _) λ x=>by
    rw[rA,aM,aM]
    exact (mul_le_mul (mul_le_mul (p x) (t (x-y)) (aN _) (by positivity)) (r x) (aN _) (by positivity)).trans_eq (by ring)
  _=(b*c/R)*∫ x,g x:=iCM _ _
set_option maxHeartbeats 800000 in
lemma vZ {J Rm δ E M:RR} (hJ:2<=J) (hRm:0 < Rm) (hδ:0<δ) (hE:0 < E) (hM:0 < M):∃ C_err:RR,0<=C_err/\∀ (R:RR),1<=R->∀ (u e:SW R3 CC),(∫ x,g2 (u:C3) x<=3*E) -> (∫ x,‖(u:C3) x‖^2<=3*E/(4*π^2*M^2)) -> (1/2)*(∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖(u:C3) x‖^2*‖(u:C3) y‖^2) +(2/3)*(∫ x,∫ y,q1 R x*q1 R y*qs J Rm δ (x-y)*‖(u:C3) x‖^6*‖(u:C3) y‖^2) - 4*(∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 (u:C3) x*‖(u:C3) y‖^2) - (∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) (u:C3) (e:C3) x y) +2*(∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) (u:C3) (e:C3) x y) - C_err/R<=zy J Rm δ R (u:C3) (e:C3):=by
 obtain ⟨s,h4,po⟩:=zM;obtain ⟨t,xc,p2⟩:=wJ hJ hRm hδ;set B:RR:=3*E/(4*π^2*M^2);set hx:RR:=4096*(3*E)^3;set C_err:RR:=s*t*(32*B^2+18*(3*E)*B+2*hx*B+18*(3*E*B));refine ⟨C_err,by positivity,λ R hR u e hkin hL2=>?_⟩;let d:C3:=u;have v:0 < R:=by linarith
 have hj:CD RR ∞ d:=u.smooth ⊤;have x7:CD RR ∞ (e:C3):=e.smooth ⊤;have C:CD RR ∞ (rho d):=by
  have p0:rho d=λ y=>(d y).re^2+(d y).im^2:=by ext y;rw[rho,<- zNS,Complex.normSq_apply];ring
  rw[p0];exact ((Complex.reCLM.contDiff.comp hj).pow 2).add ((Complex.imCLM.contDiff.comp hj).pow 2)
 have D:∀ j,CD RR ∞ (mom d j):=λ j=>Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hj).mul (q3 hj (e3 j)));have V:∀ j k,CD RR ∞ (λ x=>(sR (pdc j d x)*pdc k d x).re):=λ j k=>Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (q3 hj (e3 j))).mul (q3 hj (e3 k)));have hf:CD RR ∞ (λ x=>‖d x‖^6):=by
  have p0:(λ x=>‖d x‖^6)=λ x=>rho d x^3:=funext λ x=>by dsimp only [rho];ring
  rw[p0];exact C.pow 3
 have m:∀ (F:R3->R3->RR),Cn (uncurry F) -> Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*F p.1 p.2) (volume.prod vl):=λ F hFc=>by
  have u7:HC (λ p:R3 × R3=>q1 R p.1*q1 R p.2*F p.1 p.2):=by
   refine HasCompactSupport.of_support_subset_isCompact ((iB (0:R3) (2*R)).prod (iB (0:R3) (2*R))) ?_;intro p hp;constructor <;> (rw[mmC,dZR];by_contra hgt;push Not at hgt)
   ·exact hp (by simp[qz v hgt.le])
   ·exact hp (by simp[qz v hgt.le])
  have hc:Cn (λ p:R3 × R3=>q1 R p.1*q1 R p.2*F p.1 p.2):=(((q4 R).cn.comp c1).mul ((q4 R).cn.comp c2)).mul hFc;exact hc.iC u7
 let h5:R3->R3->RR:=λ x y=>-2*(∑ k,pd k (mom d k) y)*∑ j,(q9 J Rm δ (x-y)).ofLp j*mom d j x;let X:R3->R3->RR:=λ x y=>2*wp (q9 J Rm δ) d (e:C3) x y;let h6:R3->R3->RR:=λ x y=>(1/2)*rho d y*∑ j,∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (pd j (pd k (rho d))) x;let hd:R3->R3->RR:=λ x y=>-2*rho d y*∑ j,∑ k,(q9 J Rm δ (x-y)).ofLp j *pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x;let hh:R3->R3->RR:=λ x y=>-(2/3)*rho d y*∑ j,(q9 J Rm δ (x-y)).ofLp j*pd j (λ w=>‖d w‖^6) x;let hn:R3->R3->RR:=λ x y=>- wy (q9 J Rm δ) d (e:C3) x y;have p9:∀ j k,∀ x:R3,pd k (qJ d j k) x = (1/2)*pd k (pd j (pd k (rho d))) x - 2*pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x:=λ j k x=>by
  have vj:DA RR (pd j (pd k (rho d))) x:=(q3 (q3 C (e3 k)) (e3 j)).df (by simp) x;have vh:DA RR (λ w=>(sR (pdc j d w)*pdc k d w).re) x:=(V j k).df (by simp) x;have vi:DA RR (λ w=>(1/2:RR)*pd j (pd k (rho d)) w) x:=vj.const_mul _;have vg:DA RR (λ w=>(2:RR)*(sR (pdc j d w)*pdc k d w).re) x:=vh.const_mul _;unfold qJ;rw[kZ vi vg k,vI (1/2) vj k,vI 2 vh k]
 have px:∀ x y:R3,q1 R x*q1 R y *((-2*(∑ k,pd k (mom d k) y)+2*((e:C3) y*sR (d y)).im) *(∑ j,(q9 J Rm δ (x-y)).ofLp j*mom d j x) +rho d y*∑ j,(q9 J Rm δ (x-y)).ofLp j *((∑ k,pd k (qJ d j k) x) - (2/3)*pd j (λ w=>‖d w‖^6) x - (pdc j (e:C3) x*sR (d x)-pdc j d x*sR ((e:C3) x)).re)) = q1 R x*q1 R y*h5 x y+q1 R x*q1 R y*X x y +q1 R x*q1 R y*h6 x y+q1 R x*q1 R y*hd x y +q1 R x*q1 R y*hh x y+q1 R x*q1 R y*hn x y:=λ x y=>by
  dsimp only [h5,X,h6,hd,hh,hn,wy,wp,rho,mom];have hS:∑ j,(q9 J Rm δ (x-y)).ofLp j *((∑ k,pd k (qJ d j k) x) - (2/3)*pd j (λ w=>‖d w‖^6) x - (pdc j (e:C3) x*sR (d x)-pdc j d x*sR ((e:C3) x)).re) = (1/2)*(∑ j,∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (pd j (pd k (rho d))) x) - 2*(∑ j,∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x) - (2/3)*(∑ j,(q9 J Rm δ (x-y)).ofLp j*pd j (λ w=>‖d w‖^6) x) - (∑ j,(q9 J Rm δ (x-y)).ofLp j*(pdc j (e:C3) x*sR (d x)-pdc j d x*sR ((e:C3) x)).re):=by
   have vo:∀ j,(q9 J Rm δ (x-y)).ofLp j *((∑ k,pd k (qJ d j k) x) - (2/3)*pd j (λ w=>‖d w‖^6) x - (pdc j (e:C3) x*sR (d x)-pdc j d x*sR ((e:C3) x)).re) = (1/2)*(∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (pd j (pd k (rho d))) x) - 2*(∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x) - (2/3)*((q9 J Rm δ (x-y)).ofLp j*pd j (λ w=>‖d w‖^6) x) - (q9 J Rm δ (x-y)).ofLp j*(pdc j (e:C3) x*sR (d x)-pdc j d x*sR ((e:C3) x)).re:=λ j=>by
    have pw:∑ k,pd k (qJ d j k) x = (1/2)*(∑ k,pd k (pd j (pd k (rho d))) x) - 2*(∑ k,pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x):=by simp_rw [p9 j _ x,Finset.sum_sub_distrib,<- fM]
    have S:(q9 J Rm δ (x-y)).ofLp j*((1/2:RR)*∑ k,pd k (pd j (pd k (rho d))) x) = (1/2)*∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (pd j (pd k (rho d))) x:=by rw[fM,fM,fM];exact fSC rfl λ k _=>by ring
    have h2:(q9 J Rm δ (x-y)).ofLp j*((2:RR)*∑ k,pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x) = 2*∑ k,(q9 J Rm δ (x-y)).ofLp j*pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x:=by rw[fM,fM,fM];exact fSC rfl λ k _=>by ring
    rw[pw,mul_sub,mul_sub,mul_sub,S,h2];ring
   simp_rw [vo,Finset.sum_sub_distrib,<- fM]
  have pz:∀ j,(sR (d x)*pdc j d x).im = (pdc j d x*starRingEnd ℂ (d x)).im:=λ j=>by rw[mul_comm]
  rw[hS];simp_rw [pz];ring
 have hm:∀ j,Cn (λ p:R3 × R3=>(q9 J Rm δ (p.1-p.2)).ofLp j):=λ j=>(q8 hJ hRm hδ j).cn.comp (c1.sub c2);have u6:Cn (uncurry h5):=(cC.mul (cS fU λ k _=>((q3 (D k) (e3 k)).cn).comp c2)).mul (cS fU λ j _=>(hm j).mul ((D j).cn.comp c1));have ui:Cn (uncurry X):=cC.mul ((Complex.continuous_im.comp ((e.cn.comp c2).mul (Complex.continuous_conj.comp (u.cn.comp c2)))).mul (cS fU λ j _=>(hm j).mul (Complex.continuous_im.comp (((q2 j u).cn.comp c1).mul (Complex.continuous_conj.comp (u.cn.comp c1))))));have pi:Cn (uncurry h6):=(cC.mul (C.cn.comp c2)).mul (cS fU λ j _=>cS fU λ k _=>(hm j).mul ((q3 (q3 (q3 C (e3 k)) (e3 j)) (e3 k)).cn.comp c1));have ph:Cn (uncurry hd):=(cC.mul (C.cn.comp c2)).mul (cS fU λ j _=>cS fU λ k _=>(hm j).mul ((q3 (V j k) (e3 k)).cn.comp c1));have pg:Cn (uncurry hh):=(cC.mul (C.cn.comp c2)).mul (cS fU λ j _=>(hm j).mul ((q3 hf (e3 j)).cn.comp c1));have uh:Cn (uncurry hn):=(((u.cn.comp c2).n.pow 2).mul (cS fU λ k _=>(hm k).mul (Complex.continuous_re.comp ((((q2 k e).cn.comp c1).mul (Complex.continuous_conj.comp (u.cn.comp c1))).sub (((q2 k u).cn.comp c1).mul (Complex.continuous_conj.comp (e.cn.comp c1))))))).neg;have p5:zy J Rm δ R d (e:C3) = (∫ x,∫ y,q1 R x*q1 R y*h5 x y) +(∫ x,∫ y,q1 R x*q1 R y*X x y) +(∫ x,∫ y,q1 R x*q1 R y*h6 x y) +(∫ x,∫ y,q1 R x*q1 R y*hd x y) +(∫ x,∫ y,q1 R x*q1 R y*hh x y) +(∫ x,∫ y,q1 R x*q1 R y*hn x y):=by dsimp only [zy];simp_rw [px];have hv:=m h5 u6;have hu:=m X ui;have uv:=m h6 pi;have uu:=m hd ph;have ut:=m hh pg;have us:=m hn uh;have vx:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*h5 p.1 p.2+q1 R p.1*q1 R p.2*X p.1 p.2) (volume.prod vl):=hv.add hu;have vw:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*h5 p.1 p.2+q1 R p.1*q1 R p.2*X p.1 p.2+q1 R p.1*q1 R p.2*h6 p.1 p.2) (volume.prod vl):=vx.add uv;have vv:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*h5 p.1 p.2+q1 R p.1*q1 R p.2*X p.1 p.2+q1 R p.1*q1 R p.2*h6 p.1 p.2+q1 R p.1*q1 R p.2*hd p.1 p.2) (volume.prod vl):=vw.add uu;have vu:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*h5 p.1 p.2+q1 R p.1*q1 R p.2*X p.1 p.2+q1 R p.1*q1 R p.2*h6 p.1 p.2+q1 R p.1*q1 R p.2*hd p.1 p.2+q1 R p.1*q1 R p.2*hh p.1 p.2) (volume.prod vl):=vv.add ut;have xa:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*h5 p.1 p.2+q1 R p.1*q1 R p.2*X p.1 p.2+q1 R p.1*q1 R p.2*h6 p.1 p.2+q1 R p.1*q1 R p.2*hd p.1 p.2+q1 R p.1*q1 R p.2*hh p.1 p.2+q1 R p.1*q1 R p.2*hn p.1 p.2) (volume.prod vl):=vu.add us;rw[<- integral_prod _ xa,<- integral_prod _ hv,<- integral_prod _ hu,<- integral_prod _ uv,<- integral_prod _ uu,<- integral_prod _ ut,<- integral_prod _ us,iA vu us,iA vv ut,iA vw uu,iA vx uv,iA hv hu]
 have H:Ig (λ x:R3=>‖d x‖^2) vl:=sIP u 2 (by norm_num);have pv:Ig (λ x:R3=>‖d x‖^6) vl:=sIP u 6 (by norm_num);have hg:Ig (g2 d) vl:=qp u;have x8:∫ x,‖d x‖^6<=hx:=by
  have uk:=OMA.Energy3D.sobolev_L6_le_H1 u;have pj:∑ j,∫ x,‖OMA.Energy3D.pdc j (u:C3) x‖^2=∫ x,g2 (u:C3) x:=by unfold g2;exact (iF fU λ j _=>((q2 j u).memLp 2 vl).n.integrable_sq.congr (aA _ λ x=>by simp[OMA.Energy3D.pdc,OMA.Energy3D.e3,qx,e3])).symm
  rw[pj] at uk;exact uk.trans (mL (pL (iNn λ _=>qq _ _) hkin 3) (by norm_num))
 have vt:(1/2)*(∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖d x‖^2*‖d y‖^2) - (32*s*t*B^2)/R<=∫ x,∫ y,q1 R x*q1 R y*h6 x y:=by
  conv_rhs=>rw[integral_integral_swap (m h6 pi)]
  have uq:Cn (λ p:R3 × R3=>qh J Rm δ (p.1-p.2)*‖d p.1‖^2*‖d p.2‖^2):=by
   have ub:qh J Rm δ=λ z=>- ∑ j,∑ k,pd k (pd j (pd k (λ y=>(q9 J Rm δ y).ofLp j))) z:=funext λ z=>by rw[vm hJ hRm hδ z];ring
   have uw:Cn (qh J Rm δ):=by rw[ub];refine (cS fU λ j _=>cS fU λ k _=>?_).neg;have S:=qc (n:=2) (q8 hJ hRm hδ j) (e3 k);have h2:=qc (n:=1) S (e3 j);exact (qc (n:=0) h2 (e3 k)).cn
   exact ((uw.comp (c1.sub c2)).mul ((u.cn.comp c1).n.pow 2)).mul ((u.cn.comp c2).n.pow 2)
  have hk:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*qh J Rm δ (p.1-p.2)*‖d p.1‖^2*‖d p.2‖^2) (volume.prod vl):=(m (λ x y=>qh J Rm δ (x-y)*‖d x‖^2*‖d y‖^2) uq).congr (aA _ λ p=>by ring)
  conv_lhs=>rw[integral_integral_swap hk]
  have Y:∀ y:R3,(1/2)*(∫ x,q1 R x*q1 R y*qh J Rm δ (x-y)*‖d x‖^2*‖d y‖^2) - (32*s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2 <= ∫ x,q1 R x*q1 R y*h6 x y:=λ y=>by
   have h8:∫ x,q1 R x*q1 R y*h6 x y = (1/2)*q1 R y*rho d y *∑ j,∑ k,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd k (pd j (pd k (rho d))) x:=by
    have S:(λ x:R3=>q1 R x*q1 R y*h6 x y) = λ x=>((1/2)*q1 R y*rho d y) *∑ j,∑ k,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd k (pd j (pd k (rho d))) x:=by ext x;dsimp only [h6];rw[fM,fM,fM];refine fSC rfl λ j _=>?_;rw[fM,fM,fM];exact fSC rfl λ k _=>by ring
    rw[S,iCM];congr 1;have A:∀ j k,Ig (λ x:R3=>(q1 R x*(q9 J Rm δ (x-y)).ofLp j) *pd k (pd j (pd k (rho d))) x) vl:=λ j k=>(((q4 R).cn.mul ((q8 hJ hRm hδ j).cn.comp (c0.sub cC))).mul (q3 (q3 (q3 C (e3 k)) (e3 j)) (e3 k)).cn).iC ((qb v).mul_right.mul_right);rw[iF fU λ j _=>iFS fU λ k _=>A j k];exact fSC rfl λ j _=>iF fU λ k _=>A j k
   rw[h8];have h0:∀ j k,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd k (pd j (pd k (rho d))) x = -(∫ x,(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x) - (∫ x,(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x):=λ j k=>by
    have hz:CD RR 3 (λ z:R3=>(q9 J Rm δ (z-y)).ofLp j):=(q8 hJ hRm hδ j).comp (dI.sub dC);have ho:CD RR 3 (λ z:R3=>q1 R z*(q9 J Rm δ (z-y)).ofLp j):=((q4 R).of_le (WithTop.coe_le_coe.mpr le_top)).mul hz;have hw:HC (λ z:R3=>q1 R z*(q9 J Rm δ (z-y)).ofLp j):=(qb v).mul_right;rw[kv ho hw (C.of_le (WithTop.coe_le_coe.mpr le_top)) j k];have pb:Ig (λ x:R3=>(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x) vl:=by
     have uz:=(qc (n:=0) (qc (n:=1) (qc (n:=2) (q8 hJ hRm hδ j) (e3 k)) (e3 j)) (e3 k)).cn;exact (((q4 R).cn.mul (uz.comp (c0.sub cC))).mul C.cn).iC ((qb v).mul_right.mul_right)
    have pp:Ig (λ x:R3=>pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x*rho d x) vl:=by
     have uz:=(qc (n:=0) (qc (n:=1) (qc (n:=2) ho (e3 k)) (e3 j)) (e3 k)).cn;exact (uz.mul C.cn).iC ((q5 (q5 (q5 hw (e3 k)) (e3 j)) (e3 k)).mul_right)
    have pk:=integral_sub pp pb;simp_rw [<- sub_mul] at pk;rw[pk];ring
   have h3:∀ j k,
     |∫ x,(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x| <=
     (7*s*t/R)*∫ x,‖d x‖^2:=λ j k=>by
    have hz:CD RR 3 (λ z:R3=>(q9 J Rm δ (z-y)).ofLp j):=(q8 hJ hRm hδ j).comp (dI.sub dC);have p7:∀ x:R3,|pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y)|<=7*s*t/R:=λ x=>by
     have S:=j2 ((q4 R).of_le (WithTop.coe_le_coe.mpr le_top)) hz k j k x;have v4:∀ a:F3,pd a (λ z=>(q9 J Rm δ (z-y)).ofLp j) x=qk J Rm δ j a (x-y):=λ a=>by rw[wS ((q8 hJ hRm hδ j).differentiable (by norm_num) (x-y)) a,qT hJ hRm hδ j a (x-y)]
     have uo:∀ a b:F3,pd b (pd a (λ z=>(q9 J Rm δ (z-y)).ofLp j)) x=pd b (qk J Rm δ j a) (x-y):=λ a b=>by
      have u2:pd a (λ z=>(q9 J Rm δ (z-y)).ofLp j)=λ z=>qk J Rm δ j a (z-y):=funext λ z=>by rw[wS ((q8 hJ hRm hδ j).differentiable (by norm_num) (z-y)) a,qT hJ hRm hδ j a (z-y)]
      rw[u2];exact wS ((qr hJ hRm hδ j a).differentiable (by norm_num) (x-y)) b
     have vz:pd k (pd j (pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j))) x = pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y):=by
      have u2:pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j)=λ z=>pd k (λ w=>(q9 J Rm δ w).ofLp j) (z-y):=funext λ z=>wS ((q8 hJ hRm hδ j).df (by norm_num) (z-y)) k;have vf:pd j (pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j))=λ z=>pd j (pd k (λ w=>(q9 J Rm δ w).ofLp j)) (z-y):=by ext z;rw[u2];exact wS ((qc (n:=2) (q8 hJ hRm hδ j) (e3 k)).differentiable (by norm_num) (z-y)) j
      rw[vf];exact wS ((qc (n:=1) (qc (n:=2) (q8 hJ hRm hδ j) (e3 k)) (e3 j)).df (by simp) (x-y)) k
     rw[S,vz,add_sub_cancel_left];have W:∀ a b c:F3,|pd a (q1 R) x|<=s/R/\|pd b (pd a (q1 R)) x|<=s/R /\
       |pd c (pd b (pd a (q1 R))) x|<=s/R:=λ a b c=>by
      obtain ⟨b1,b2,b3⟩:=po R v a b c x;exact ⟨b1,b2.trans (dL h4.le v (by nlinarith)),b3.trans (dL h4.le v (by nlinarith [pow_two R]))⟩
     have I:∀ {p q:RR},|p|<=s/R->|q|<=t->|p*q|<=s*t/R:=λ hp hq=>by rw[aM];exact (mul_le_mul hp hq (aN _) (by positivity)).trans_eq (by ring)
     have x3:|pd j (pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j)) x|<=t:=by rw[uo];exact (p2 j k j (x-y)).2.2
     have x2:|pd k (pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j)) x|<=t:=by rw[uo];exact (p2 j k k (x-y)).2.2
     have x1:|pd k (pd j (λ z=>(q9 J Rm δ (z-y)).ofLp j)) x|<=t:=by rw[uo];exact (p2 j j k (x-y)).2.2
     have v5:|pd k (λ z=>(q9 J Rm δ (z-y)).ofLp j) x|<=t:=by rw[v4];exact (p2 j k k (x-y)).2.1
     have x0:|pd j (λ z=>(q9 J Rm δ (z-y)).ofLp j) x|<=t:=by rw[v4];exact (p2 j j k (x-y)).2.1
     have t1:=I (W k j k).1 x3;have t2:=I (W j k k).1 x2;have t3:=I (W k j k).1 x1;have t4:=I (W j k k).2.1 v5;have t5:=I (W k k k).2.1 x0;have t6:=I (W k j k).2.1 v5;have t7:=I (W k j k).2.2 (p2 j k k (x-y)).1;have h7:∀ a1 a2 a3 a4 a5 a6 a7:RR,
       |a1+a2+a3+a4+a5+a6+a7|<=|a1|+|a2|+|a3|+|a4|+|a5|+|a6|+|a7|:=
      λ a1 a2 a3 a4 a5 a6 a7=>by linarith [abs_add_le (a1+a2+a3+a4+a5+a6) a7,abs_add_le (a1+a2+a3+a4+a5) a6,abs_add_le (a1+a2+a3+a4) a5,abs_add_le (a1+a2+a3) a4,abs_add_le (a1+a2) a3,abs_add_le a1 a2]
     exact (h7 _ _ _ _ _ _ _).trans (by linarith [t1,t2,t3,t4,t5,t6,t7,show 7*(s*t/R)=7*s*t/R by ring])
    have pm:Ig (λ x:R3=>(7*s*t/R)*‖d x‖^2) vl:=H.const_mul _;have ho:CD RR 3 (λ z:R3=>q1 R z*(q9 J Rm δ (z-y)).ofLp j):=((q4 R).of_le (WithTop.coe_le_coe.mpr le_top)).mul hz;have u3:Cn (λ x:R3=>(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x):=(((qc (n:=0) (qc (n:=1) (qc (n:=2) ho (e3 k)) (e3 j)) (e3 k)).cn.sub ((q4 R).cn.mul ((qc (n:=0) (qc (n:=1) (qc (n:=2) (q8 hJ hRm hδ j) (e3 k)) (e3 j)) (e3 k)).cn.comp (c0.sub cC)))).mul C.cn);have ps:Ig (λ x:R3=>‖(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x‖) vl:=pm.mono' u3.n.aM (aA _ λ x=>by dsimp only [rho];rw[rN (nN _),rA,aM,aO (sN ‖d x‖)];exact mR (p7 x) (sN _))
    calc
     |∫ x,_|<=∫ x,‖_‖:=by rw[<- rA];exact nIL _
     _<=∫ x,(7*s*t/R)*‖d x‖^2:=
       iE ps pm λ x=>by
        dsimp only [rho]
        rw[rA,aM,aO (sN ‖d x‖)]
        exact mR (p7 x) (sN _)
     _=(7*s*t/R)*∫ x,‖d x‖^2:=iCM _ _
   simp_rw [h0];have p4:∀ j,∑ k,(-(∫ x,(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x) - (∫ x,(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x)) = (∑ k,-(∫ x,(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x)) - (∑ k,∫ x,(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x):=λ j=>by rw[Finset.sum_sub_distrib]
   simp_rw [p4];rw[Finset.sum_sub_distrib];have pa:∑ j,∑ k,-(∫ x,(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x) = ∫ x,q1 R x*qh J Rm δ (x-y)*‖d x‖^2:=by
    have A:∀ j k,Ig (λ x:R3=>(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x) vl:=λ j k=>(((q4 R).cn.mul ((qc (n:=0) (qc (n:=1) (qc (n:=2) (q8 hJ hRm hδ j) (e3 k)) (e3 j)) (e3 k)).cn.comp (c0.sub cC))).mul C.cn).iC ((qb v).mul_right.mul_right);simp_rw [Finset.sum_neg_distrib,<- iF fU λ k _=>A _ k];rw[<- iF fU λ j _=>iFS fU λ k _=>A j k,<- integral_neg];congr 1;ext x;have S:∑ j,∑ k,(q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x = q1 R x*(∑ j,∑ k,pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*‖d x‖^2:=by rw[fM,Finset.sum_mul];refine fSC rfl λ j _=>?_;rw[fM,Finset.sum_mul];exact fSC rfl λ k _=>by dsimp only [rho]
    rw[S,vm hJ hRm hδ (x-y)];ring
   rw[pa];have pq:∫ x,q1 R x*q1 R y*qh J Rm δ (x-y)*‖d x‖^2*‖d y‖^2 = q1 R y*rho d y*∫ x,q1 R x*qh J Rm δ (x-y)*‖d x‖^2:=by rw[<- iCM];congr 1;ext x;dsimp only [rho];ring
   rw[pq];have pt:∑ j,∑ k,∫ x,(pd k (pd j (pd k (λ z=>q1 R z*(q9 J Rm δ (z-y)).ofLp j))) x - q1 R x*pd k (pd j (pd k (λ z=>(q9 J Rm δ z).ofLp j))) (x-y))*rho d x <= (63*s*t/R)*∫ x,‖d x‖^2:=by
    have pj:=fL λ j (_:j∈fU)=>fL λ k (_:k∈fU)=>(le_abs_self _).trans (h3 j k);simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at pj;push_cast at pj;linarith [show (3:RR)*((3:RR)*(7*s*t/R*∫ x,‖d x‖^2)) = 63*s*t/R*∫ x,‖d x‖^2 by ring]
   have P:0<=(1/2)*q1 R y*rho d y:=mN (mN (by norm_num) (qt R y)) (sN _);have Q:(1/2)*q1 R y*rho d y<=(1/2)*‖d y‖^2:=by
    have:=qP R y;dsimp only [rho];nlinarith [sN ‖d y‖]
   have v2:=mL pt P;have xg:(1/2)*q1 R y*rho d y*((63*s*t/R)*∫ x,‖d x‖^2) <= (32*s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2:=by
    have va:0<=(63*s*t/R)*∫ x,‖d x‖^2:=mN (by positivity) (iNn λ _=>sN _);have S:=mR Q va;have xb:0<=(s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2:=mN (mN (by positivity) (iNn λ _=>sN _)) (sN _);have p6:(1/2:RR)*‖d y‖^2*((63*s*t/R)*∫ x,‖d x‖^2) +(1/2:RR)*((s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2) = (32*s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2:=(by ring);linarith
   rw[mul_sub];linarith
  have Z:Ig (λ y:R3=>(1/2)*(∫ x,q1 R x*q1 R y*qh J Rm δ (x-y) *‖d x‖^2*‖d y‖^2) - (32*s*t/R)*(∫ x,‖d x‖^2)*‖d y‖^2) vl:=(hk.integral_prod_right.const_mul _).sub (H.const_mul _);have h9:=iE Z (m h6 pi).integral_prod_right Y;rw[integral_sub (hk.integral_prod_right.const_mul _) (H.const_mul _),iCM,iCM] at h9;have uj:(∫ x,‖d x‖^2)*∫ y,‖d y‖^2<=B^2:=by
   have vb:0<=∫ x,‖d x‖^2:=iNn λ x:R3=>sN ‖d x‖;nlinarith
  have vy:(32*s*t/R)*(∫ x,‖d x‖^2)*∫ y,‖d y‖^2 <= (32*s*t*B^2)/R:=by rw[mul_assoc];exact (mL uj (by positivity)).trans_eq (by ring)
  linarith
 have vr:(2/3)*(∫ x,∫ y,q1 R x*q1 R y*qs J Rm δ (x-y)*‖d x‖^6*‖d y‖^2) - (2*s*t*hx*B)/R<=∫ x,∫ y,q1 R x*q1 R y*hh x y:=by
  conv_rhs=>rw[integral_integral_swap (m hh pg)]
  have ur:Cn (λ p:R3 × R3=>qs J Rm δ (p.1-p.2)*‖d p.1‖^6*‖d p.2‖^2):=by
   have ux:Cn (qs J Rm δ):=by
    have p0:qs J Rm δ=λ z=>∑ j,qk J Rm δ j j z:=funext λ z=>by rw[<- wf hJ hRm hδ z,qZ hδ z]
    rw[p0];exact cS fU λ j _=>(qr hJ hRm hδ j j).continuous
   exact ((ux.comp (c1.sub c2)).mul ((u.cn.comp c1).n.pow 6)).mul ((u.cn.comp c2).n.pow 2)
  have hl:Ig (λ p:R3 × R3=>q1 R p.1*q1 R p.2*qs J Rm δ (p.1-p.2)*‖d p.1‖^6*‖d p.2‖^2) (volume.prod vl):=(m (λ x y=>qs J Rm δ (x-y)*‖d x‖^6*‖d y‖^2) ur).congr (aA _ λ p=>by ring)
  conv_lhs=>rw[integral_integral_swap hl]
  have Y:∀ y:R3,(2/3)*(∫ x,q1 R x*q1 R y*qs J Rm δ (x-y)*‖d x‖^6*‖d y‖^2) - (2*s*t/R)*(∫ x,‖d x‖^6)*‖d y‖^2 <= ∫ x,q1 R x*q1 R y*hh x y:=λ y=>by
   have h8:∫ x,q1 R x*q1 R y*hh x y = -(2/3)*q1 R y*rho d y *∑ j,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd j (λ w=>‖d w‖^6) x:=by
    have S:(λ x:R3=>q1 R x*q1 R y*hh x y) = λ x=>(-(2/3)*q1 R y*rho d y) *∑ j,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd j (λ w=>‖d w‖^6) x:=by ext x;dsimp only [hh];rw[fM,fM,fM];exact fSC rfl λ j _=>by ring
    rw[S,iCM];congr 1;exact iF fU λ j _=>(((q4 R).cn.mul ((q8 hJ hRm hδ j).cn.comp (c0.sub cC))).mul (q3 hf (e3 j)).cn).iC ((qb v).mul_right.mul_right)
   rw[h8];have ud:∀ j,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j)*pd j (λ w=>‖d w‖^6) x = - (∫ x,q1 R x*qk J Rm δ j j (x-y)*‖d x‖^6) - (∫ x,pd j (q1 R) x*(q9 J Rm δ (x-y)).ofLp j*‖d x‖^6):=λ j=>v7 hJ hRm hδ v j j y hf;simp_rw [ud,Finset.sum_sub_distrib,Finset.sum_neg_distrib];have ht:∑ j,∫ x,q1 R x*qk J Rm δ j j (x-y)*‖d x‖^6 = ∫ x,q1 R x*qs J Rm δ (x-y)*‖d x‖^6:=by
    have uc:∀ j,Ig (λ x:R3=>q1 R x*qk J Rm δ j j (x-y)*‖d x‖^6) vl:=λ j=>(((q4 R).cn.mul ((qr hJ hRm hδ j j).cn.comp (c0.sub cC))).mul hf.cn).iC ((qb v).mul_right.mul_right);rw[<- iF fU λ j _=>uc j];congr 1;ext x;rw[<- wf hJ hRm hδ (x-y),<- qZ hδ (x-y),fM,Finset.sum_mul]
   rw[ht];have ug:∀ j,|∫ x,pd j (q1 R) x*(q9 J Rm δ (x-y)).ofLp j*‖d x‖^6| <= (s*t/R)*∫ x,‖d x‖^6:=λ j=>v8 hJ hRm hδ v h4 (by linarith) j j y hf pv (λ x=>(po R v j j j x).1) (λ z=>(p2 j j j z).1) (λ x=>(aO (pN (nN _) 6)).le);have U:|∑ j,∫ x,pd j (q1 R) x*(q9 J Rm δ (x-y)).ofLp j*‖d x‖^6| <= (3*s*t/R)*∫ x,‖d x‖^6:=by
    have S:=(f2 _ fU).trans (fL λ j _=>ug j);simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at S;push_cast at S;exact S.trans_eq (by ring)
   have pr:∫ x,q1 R x*q1 R y*qs J Rm δ (x-y)*‖d x‖^6*‖d y‖^2 = q1 R y*rho d y*∫ x,q1 R x*qs J Rm δ (x-y)*‖d x‖^6:=by rw[<- iCM];congr 1;ext x;dsimp only [rho];ring
   rw[pr];have P:0<=(2/3)*q1 R y*rho d y:=mN (mN (by norm_num) (qt R y)) (sN _);have Q:(2/3)*q1 R y*rho d y<=(2/3)*‖d y‖^2:=by
    have:=qP R y;dsimp only [rho];nlinarith [sN ‖d y‖]
   have S:=mL (neg_le_of_abs_le U) P;have h2:=mR Q (show 0<=(3*s*t/R)*∫ x,‖d x‖^6 from mN (by positivity) (iNn λ _=>by positivity));have p6:(2/3:RR)*‖d y‖^2*((3*s*t/R)*∫ x,‖d x‖^6) = (2*s*t/R)*(∫ x,‖d x‖^6)*‖d y‖^2:=(by ring);rw[mul_sub];nlinarith [S,h2,p6]
  have Z:Ig (λ y:R3=>(2/3)*(∫ x,q1 R x*q1 R y*qs J Rm δ (x-y) *‖d x‖^6*‖d y‖^2) - (2*s*t/R)*(∫ x,‖d x‖^6)*‖d y‖^2) vl:=(hl.integral_prod_right.const_mul _).sub (H.const_mul _);have h9:=iE Z (m hh pg).integral_prod_right Y;rw[integral_sub (hl.integral_prod_right.const_mul _) (H.const_mul _),iCM,iCM] at h9;have x9:(∫ x,‖d x‖^6)*∫ y,‖d y‖^2<=hx*B:=mul_le_mul x8 hL2 (iNn λ _=>sN _) (by positivity);have vn:(2*s*t/R)*(∫ x,‖d x‖^6)*∫ y,‖d y‖^2 <= (2*s*t*hx*B)/R:=by rw[mul_assoc];exact (mL x9 (by positivity)).trans_eq (by ring)
  linarith
 let N:R3->R3->RR:=λ x y=>2*rho d y*∑ j,∑ k,qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re;let he:R3->R3->RR:=λ x y=>-2*∑ j,∑ k,qk J Rm δ j k (x-y)*mom d j x*mom d k y;have L:Cn (uncurry N):=(cC.mul (C.cn.comp c2)).mul (cS fU λ j _=>cS fU λ k _=>((qr hJ hRm hδ j k).cn.comp (c1.sub c2)).mul ((V j k).cn.comp c1));have p1:Cn (uncurry he):=cC.mul (cS fU λ j _=>cS fU λ k _=>(((qr hJ hRm hδ j k).cn.comp (c1.sub c2)).mul ((D j).cn.comp c1)).mul ((D k).cn.comp c2));have vs:(∫ x,∫ y,q1 R x*q1 R y*N x y) - (18*s*t*(3*E)*B)/R<=∫ x,∫ y,q1 R x*q1 R y*hd x y:=by
  conv_rhs=>rw[integral_integral_swap (m hd ph)]
  conv_lhs=>rw[integral_integral_swap (m N L)]
  have Y:∀ y:R3,(∫ x,q1 R x*q1 R y*N x y) - (18*s*t/R)*(∫ x,g2 d x)*‖d y‖^2 <= ∫ x,q1 R x*q1 R y*hd x y:=λ y=>by
   have h8:∫ x,q1 R x*q1 R y*hd x y = (-2*q1 R y*rho d y) *∑ j,∑ k,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j) *pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x:=by
    have S:(λ x:R3=>q1 R x*q1 R y*hd x y) = λ x=>(-2*q1 R y*rho d y) *∑ j,∑ k,(q1 R x*(q9 J Rm δ (x-y)).ofLp j) *pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x:=by ext x;dsimp only [hd];rw[fM,fM,fM];refine fSC rfl λ j _=>?_;rw[fM,fM,fM];exact fSC rfl λ k _=>by ring
    rw[S,iCM];congr 1;have A:∀ j k,Ig (λ x:R3=>(q1 R x*(q9 J Rm δ (x-y)).ofLp j) *pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x) vl:=λ j k=>(((q4 R).cn.mul ((q8 hJ hRm hδ j).cn.comp (c0.sub cC))).mul (q3 (V j k) (e3 k)).cn).iC ((qb v).mul_right.mul_right);rw[iF fU λ j _=>iFS fU λ k _=>A j k];exact fSC rfl λ j _=>iF fU λ k _=>A j k
   rw[h8];have h0:∀ j k,∫ x,(q1 R x*(q9 J Rm δ (x-y)).ofLp j) *pd k (λ w=>(sR (pdc j d w)*pdc k d w).re) x = - (∫ x,q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re) - (∫ x,pd k (q1 R) x*(q9 J Rm δ (x-y)).ofLp j *(sR (pdc j d x)*pdc k d x).re):=λ j k=>v7 hJ hRm hδ v j k y (V j k);simp_rw [h0,Finset.sum_sub_distrib,Finset.sum_neg_distrib];have ht:∫ x,q1 R x*q1 R y*N x y = (2*q1 R y*rho d y)*∑ j,∑ k,∫ x,q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re:=by
    have A:∀ j k,Ig (λ x:R3=>q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re) vl:=λ j k=>(((q4 R).cn.mul ((qr hJ hRm hδ j k).cn.comp (c0.sub cC))).mul (V j k).cn).iC ((qb v).mul_right.mul_right);have hy:∀ j,∑ k,∫ x,q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re = ∫ x,∑ k,q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re:=λ j=>(iF fU λ k _=>A j k).symm;simp_rw [hy];rw[<- iF fU λ j _=>iFS fU λ k _=>A j k];rw[<- iCM];congr 1;ext x;dsimp only [N];rw[fM,fM,fM];refine fSC rfl λ j _=>?_;rw[fM,fM,fM];exact fSC rfl λ k _=>by ring
   have h3:∀ j k,|∫ x,pd k (q1 R) x*(q9 J Rm δ (x-y)).ofLp j *(sR (pdc j d x)*pdc k d x).re| <= (s*t/R)*∫ x,g2 d x:=λ j k=>v8 hJ hRm hδ v h4 (by linarith) j k y (V j k) hg (λ x=>(po R v k k k x).1) (λ z=>(p2 j k k z).1) λ x=>by
      have ha:|(sR (pdc j d x)*pdc k d x).re| <= ‖pdc j d x‖*‖pdc k d x‖:=(Complex.abs_re_le_norm _).trans_eq (by rw[nM,RingHomIsometric.norm_map]);have xf:‖pdc j d x‖^2<=g2 d x:=fK (f:=λ a:F3=>‖fderiv RR d x (e3 a)‖^2) (λ _ _=>sN _) (f1 j);have xe:‖pdc k d x‖^2<=g2 d x:=fK (f:=λ a:F3=>‖fderiv RR d x (e3 a)‖^2) (λ _ _=>sN _) (f1 k);nlinarith [sN (‖pdc j d x‖-‖pdc k d x‖)]
   have U:|∑ j,∑ k,∫ x,pd k (q1 R) x*(q9 J Rm δ (x-y)).ofLp j *(sR (pdc j d x)*pdc k d x).re| <= (9*s*t/R)*∫ x,g2 d x:=by
    have S:=(f2 _ fU).trans (fL λ j _=>(f2 _ fU).trans (fL λ k _=>h3 j k));simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at S;push_cast at S;exact S.trans_eq (by ring)
   have P:0<=2*q1 R y*rho d y:=mN (mN (by norm_num) (qt R y)) (sN _);have Q:2*q1 R y*rho d y<=2*‖d y‖^2:=by
    have:=qP R y;dsimp only [rho];nlinarith [sN ‖d y‖]
   have S:=mL (neg_le_of_abs_le U) P;have h2:=mR Q (show 0<=(9*s*t/R)*∫ x,g2 d x from mN (by positivity) (iNn λ _=>qq _ _));have p6:(2:RR)*‖d y‖^2*((9*s*t/R)*∫ x,g2 d x) = (18*s*t/R)*(∫ x,g2 d x)*‖d y‖^2:=(by ring);rw[show (-2*q1 R y*rho d y) *(-(∑ j,∑ k,∫ x,q1 R x*qk J Rm δ j k (x-y) *(sR (pdc j d x)*pdc k d x).re) - ∑ j,∑ k,∫ x,pd k (q1 R) x*(q9 J Rm δ (x-y)).ofLp j *(sR (pdc j d x)*pdc k d x).re) = (∫ x,q1 R x*q1 R y*N x y) +(2*q1 R y*rho d y) *∑ j,∑ k,∫ x,pd k (q1 R) x*(q9 J Rm δ (x-y)).ofLp j *(starRingEnd ℂ (pdc j d x)*pdc k d x).re from by rw[ht];ring]
   nlinarith [S,h2,p6]
  have Z:Ig (λ y:R3=>(∫ x,q1 R x*q1 R y*N x y) - (18*s*t/R)*(∫ x,g2 d x)*‖d y‖^2) vl:=(m N L).integral_prod_right.sub (H.const_mul _);have h9:=iE Z (m hd ph).integral_prod_right Y;rw[integral_sub (m N L).integral_prod_right (H.const_mul _),iCM] at h9;have x6:(∫ x,g2 d x)*∫ y,‖d y‖^2<=(3*E)*B:=mul_le_mul hkin hL2 (iNn λ _=>sN _) (by positivity);have vn:(18*s*t/R)*(∫ x,g2 d x)*∫ y,‖d y‖^2 <= (18*s*t*(3*E)*B)/R:=by rw[mul_assoc];exact (mL x6 (by positivity)).trans_eq (by ring)
  linarith
 have vq:(∫ x,∫ y,q1 R x*q1 R y*he x y) - (18*s*t*(3*E*B))/R<=∫ x,∫ y,q1 R x*q1 R y*h5 x y:=by
  have T:∀ j,Ig (λ x:R3=>|mom d j x|) vl:=λ j=>by refine (H.add hg).mono' (D j).cn.abs.aM (aA _ λ x=>?_);rw[rN (aN _)];have S:|mom d j x|<=‖d x‖*‖pdc j d x‖:=(Complex.abs_im_le_norm _).trans_eq (by rw[nM,RingHomIsometric.norm_map]);have h2:‖pdc j d x‖^2<=g2 d x:=fK (f:=λ a:F3=>‖fderiv RR d x (e3 a)‖^2) (λ _ _=>sN _) (f1 j);dsimp only [Pi.add_apply];nlinarith [sN (‖d x‖-‖pdc j d x‖)]
  have py:∀ j,∫ x,|mom d j x|<=√(3*E*B):=λ j=>by
   have hs:Ig (λ x:R3=>‖d x‖*√(g2 d x)) vl:=(H.add hg).mono' (u.cn.n.mul (Real.continuous_sqrt.comp (cS fU λ a _=>(q2 a u).cn.n.pow 2))).aM (aA _ λ x=>by rw[rN (by positivity)];dsimp only [Pi.add_apply];have xd:√(g2 d x)^2=g2 d x:=rS (qq _ _);nlinarith [sN (‖d x‖ - √(g2 d x))])
   have x5:∫ x,|mom d j x|<=∫ x,‖d x‖*√(g2 d x):=iE (T j) hs λ x=>by
     have S:|mom d j x|<=‖d x‖*‖pdc j d x‖:=(Complex.abs_im_le_norm _).trans_eq (by rw[nM,RingHomIsometric.norm_map]);have h2:‖pdc j d x‖<=√(g2 d x):=by rw[<- rSqS (nN _)];exact rSqL (fK (f:=λ a:F3=>‖fderiv RR d x (e3 a)‖^2) (λ _ _=>sN _) (f1 j))
     exact S.trans (mL h2 (nN _))
   have vk:=wR (λ _=>nN _) (λ _=>rSqN _) H (by simpa [rS (qq _ _)] using hg) hs;have u9:(λ x:R3=>√(g2 d x)^2)=g2 d:=funext λ x=>rS (qq _ _);rw[u9] at vk
   calc
    ∫ x,|mom d j x|
     <= √(∫ x,‖d x‖^2)*√(∫ x,g2 d x):=x5.trans vk
    _<=√B*√(3*E):=mul_le_mul (rSqL hL2) (rSqL hkin) (rSqN _) (rSqN _)
    _=√(3*E*B):=by rw[<- Real.sqrt_mul (by positivity),mul_comm]
  have pu:∀ x:R3,(∫ y,q1 R x*q1 R y*he x y) - (2*s*t/R)*(∑ j,|mom d j x|)*(∑ k,∫ y,|mom d k y|) <= ∫ y,q1 R x*q1 R y*h5 x y:=λ x=>by
   have h8:∫ y,q1 R x*q1 R y*h5 x y = (-2*q1 R x)*∑ j,∑ k,mom d j x *∫ y,(q1 R y*(q9 J Rm δ (x-y)).ofLp j)*pd k (mom d k) y:=by
    have S:(λ y:R3=>q1 R x*q1 R y*h5 x y) = λ y=>(-2*q1 R x)*∑ j,∑ k,mom d j x *((q1 R y*(q9 J Rm δ (x-y)).ofLp j)*pd k (mom d k) y):=by
     ext y;dsimp only [h5];have h2:∑ j,∑ k,mom d j x*((q1 R y*(q9 J Rm δ (x-y)).ofLp j)*pd k (mom d k) y) = (∑ k,pd k (mom d k) y)*(q1 R y*∑ j,(q9 J Rm δ (x-y)).ofLp j*mom d j x):=by rw[Finset.sum_comm,Finset.sum_mul];refine fSC rfl λ k _=>?_;rw[fM,fM];exact fSC rfl λ j _=>by ring
     rw[h2];ring
    rw[S,iCM];congr 1;have A:∀ j k,Ig (λ y:R3=>mom d j x *((q1 R y*(q9 J Rm δ (x-y)).ofLp j)*pd k (mom d k) y)) vl:=λ j k=>(cC.mul ((((q4 R).cn.mul ((q8 hJ hRm hδ j).cn.comp (cC.sub c0))).mul (q3 (D k) (e3 k)).cn))).iC (((qb v).mul_right.mul_right).mul_left);rw[iF fU λ j _=>iFS fU λ k _=>A j k];refine fSC rfl λ j _=>?_;rw[iF fU λ k _=>A j k];exact fSC rfl λ k _=>iCM _ _
   rw[h8];have h0:∀ j k,∫ y,(q1 R y*(q9 J Rm δ (x-y)).ofLp j)*pd k (mom d k) y = (∫ y,q1 R y*qk J Rm δ j k (x-y)*mom d k y) - (∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y):=λ j k=>by
    have u8:CD RR 1 (λ z:R3=>q1 R z*(q9 J Rm δ (x-z)).ofLp j):=((q4 R).of_le (WithTop.coe_le_coe.mpr le_top)).mul (((q8 hJ hRm hδ j).of_le (by norm_num)).comp (dC.sub dI));rw[wi u8 ((qb v).mul_right) ((D k).of_le (WithTop.coe_le_coe.mpr le_top)) k];have up:(λ y:R3=>pd k (λ z=>q1 R z*(q9 J Rm δ (x-z)).ofLp j) y*mom d k y) = λ y=>pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y - q1 R y*qk J Rm δ j k (x-y)*mom d k y:=by ext y;have S:=vF (f:=q1 R) (g:=λ z=>(q9 J Rm δ (x-z)).ofLp j) ((q4 R).df (by simp) y) (((q8 hJ hRm hδ j).comp (dC.sub dI)).df (by norm_num) y) k;have h2:=kR (f:=λ z=>(q9 J Rm δ z).ofLp j) (x:=x) (y:=y) ((q8 hJ hRm hδ j).df (by norm_num) (x-y)) k;rw[S,h2,qT hJ hRm hδ j k (x-y)];ring
    rw[up];have hv:Ig (λ y:R3=>pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y) vl:=(((q3 (q4 R) (e3 k)).cn.mul ((q8 hJ hRm hδ j).cn.comp (cC.sub c0))).mul (D k).cn).iC ((q5 (qb v) (e3 k)).mul_right.mul_right);have hu:Ig (λ y:R3=>q1 R y*qk J Rm δ j k (x-y)*mom d k y) vl:=(((q4 R).cn.mul ((qr hJ hRm hδ j k).cn.comp (cC.sub c0))).mul (D k).cn).iC ((qb v).mul_right.mul_right);rw[integral_sub hv hu];ring
   simp_rw [h0,mul_sub,Finset.sum_sub_distrib];have ht:∫ y,q1 R x*q1 R y*he x y = (-2*q1 R x)*∑ j,∑ k,mom d j x *∫ y,q1 R y*qk J Rm δ j k (x-y)*mom d k y:=by
    have A:∀ j k,Ig (λ y:R3=>mom d j x *(q1 R y*qk J Rm δ j k (x-y)*mom d k y)) vl:=λ j k=>(cC.mul ((((q4 R).cn.mul ((qr hJ hRm hδ j k).cn.comp (cC.sub c0))).mul (D k).cn))).iC (((qb v).mul_right.mul_right).mul_left);simp_rw [<- iCM];have hy:∀ j,∑ k,∫ y,mom d j x *(q1 R y*qk J Rm δ j k (x-y)*mom d k y) = ∫ y,∑ k,mom d j x *(q1 R y*qk J Rm δ j k (x-y)*mom d k y):=λ j=>(iF fU λ k _=>A j k).symm;simp_rw [hy];rw[<- iF fU λ j _=>iFS fU λ k _=>A j k];rw[<- iCM];congr 1;ext y;dsimp only [he];simp_rw [fM];exact fSC rfl λ j _=>fSC rfl λ k _=>by ring
   have h3:∀ j k,|∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y| <= (s*t/R)*∫ y,|mom d k y|:=λ j k=>by
    have hi:Ig (λ y:R3=>‖pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y‖) vl:=(((q3 (q4 R) (e3 k)).cn.mul ((q8 hJ hRm hδ j).cn.comp (cC.sub c0))).mul (D k).cn).iC ((q5 (qb v) (e3 k)).mul_right.mul_right) |>.n
    calc
     |∫ y,_|<=∫ y,‖_‖:=by rw[<- rA];exact nIL _
     _<=∫ y,(s*t/R)*|mom d k y|:=iE hi ((T k).const_mul _) λ y=>by
       rw[rA,aM,aM]
       have S:=(po R v k k k y).1;have h2:=(p2 j k k (x-y)).1
       exact (mR (mul_le_mul S h2 (aN _) (by positivity)) (aN _)).trans_eq (by ring)
     _=(s*t/R)*∫ y,|mom d k y|:=iCM _ _
   have U:|∑ j,∑ k,mom d j x *∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y| <= (s*t/R)*(∑ j,|mom d j x|)*(∑ k,∫ y,|mom d k y|):=by
    have S:|∑ j,∑ k,mom d j x *∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y| <= ∑ j,∑ k,|mom d j x| * ((s*t/R)*∫ y,|mom d k y|):=(f2 _ _).trans (fL λ j _=>(f2 _ _).trans (fL λ k _=>by rw[aM];exact mL (h3 j k) (aN _)))
    refine S.trans_eq ?_;symm;simp_rw [fM,Finset.sum_mul];rw[Finset.sum_comm];exact fSC rfl λ j _=>fSC rfl λ k _=>by ring
   rw[ht,mul_sub];have P:0<=2*q1 R x:=mN (by norm_num) (qt R x);have Q:2*q1 R x<=2:=by linarith [qP R x]
   have S:=mL (neg_le_of_abs_le U) P;have h2:=mR Q (show 0<=(s*t/R)*(∑ j,|mom d j x|) *(∑ k,∫ y,|mom d k y|) from mN (mN (by positivity) (fN λ _ _=>aN _)) (fN λ _ _=>iNn λ _=>aN _));have v1:-((-2*q1 R x)*∑ j,∑ k,mom d j x *∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y) = (2*q1 R x)*∑ j,∑ k,mom d j x *∫ y,pd k (q1 R) y*(q9 J Rm δ (x-y)).ofLp j*mom d k y:=(by ring);have p6:(2:RR)*((s*t/R)*(∑ j,|mom d j x|)*(∑ k,∫ y,|mom d k y|)) = (2*s*t/R)*(∑ j,|mom d j x|)*(∑ k,∫ y,|mom d k y|):=by ring
   linarith
  have u1:Ig (λ x:R3=>(∫ y,q1 R x*q1 R y*he x y) - (2*s*t/R)*(∑ j,|mom d j x|)*(∑ k,∫ y,|mom d k y|)) vl:=(m he p1).integral_prod_left.sub (((iFS fU λ j _=>T j).const_mul _).mul_const _);have h9:=iE u1 (m h5 u6).integral_prod_left pu;rw[integral_sub (m he p1).integral_prod_left (((iFS fU λ j _=>T j).const_mul _).mul_const _),integral_mul_const,iCM,iF fU λ j _=>T j] at h9;have p3:∑ j,∫ x,|mom d j x|<=3*√(3*E*B):=by
   have h:=fL λ j (_:j∈fU)=>py j;simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at h;exact h
  have ua:(∑ j,∫ x,|mom d j x|)*(∑ k,∫ y,|mom d k y|) <= 9*(3*E*B):=by
   have vb:0<=∑ j,∫ x,|mom d j x|:=fN λ j _=>iNn λ x:R3=>aN (mom d j x)
   calc
    _<=(3*√(3*E*B))*(3*√(3*E*B)):=mul_le_mul p3 p3 vb (by positivity)
    _=9*√(3*E*B)^2:=by ring
    _=9*(3*E*B):=by rw[rS (by positivity)]
  have vn:(2*s*t/R)*(∑ j,∫ x,|mom d j x|)*(∑ k,∫ y,|mom d k y|) <= (18*s*t*(3*E*B))/R:=by rw[mul_assoc];exact (mL ua (by positivity)).trans_eq (by ring)
  linarith
 have um:-4*(∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2) <= (∫ x,∫ y,q1 R x*q1 R y*N x y) +(∫ x,∫ y,q1 R x*q1 R y*he x y):=by
  let G:R3->R3->RR:=λ x y=>(1/2)*N x y+(1/2)*N y x;have p8:∫ x,∫ y,q1 R x*q1 R y*N x y = ∫ x,∫ y,q1 R x*q1 R y*G x y:=by
   have un:∫ x,∫ y,q1 R x*q1 R y*N y x = ∫ x,∫ y,q1 R x*q1 R y*N x y:=by
    have hi:=m (λ x y=>N y x) (L.comp continuous_swap);rw[integral_integral_swap hi];congr 1;ext y;congr 1;ext x;ring
   have hv:=m N L;have hu:=m (λ x y=>N y x) (L.comp continuous_swap);have vd:∫ x,∫ y,q1 R x*q1 R y*G x y = (1/2)*(∫ x,∫ y,q1 R x*q1 R y*N x y) +(1/2)*(∫ x,∫ y,q1 R x*q1 R y*N y x):=by
    have p0:(λ p:R3 × R3=>q1 R p.1*q1 R p.2*G p.1 p.2) = λ p=>(1/2)*(q1 R p.1*q1 R p.2*N p.1 p.2) +(1/2)*(q1 R p.1*q1 R p.2*N p.2 p.1):=by ext p;dsimp only [G];ring
    rw[<- integral_prod _ (m G ((cC.mul L).add (cC.mul (L.comp continuous_swap)))),p0,iA (hv.const_mul _) (hu.const_mul _),iCM,iCM,integral_prod _ hv,integral_prod _ hu]
   rw[vd,un];ring
  have pn:Cn (λ p:R3 × R3=>|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.1*‖d p.2‖^2):=by
   have uy:Cn (λ z:R3=>qd J Rm (q7 δ z)):=ContinuousOn.comp_continuous (λ r hr=>(w3 J hRm hr).continuousAt.continuousWithinAt) (qL hδ).cn (λ z=>qo hδ z);exact ((uy.abs.comp (c1.sub c2)).mul (cS fU λ j _=>((q2 j u).cn.comp c1).n.pow 2)).mul ((u.cn.comp c2).n.pow 2)
  have hb:=m (λ x y=>|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2) pn;have pf:Cn (uncurry λ x y:R3=>|qd J Rm (q7 δ (x-y))| * g2 d y*‖d x‖^2):=by
   have p0:(uncurry λ x y:R3=>|qd J Rm (q7 δ (x-y))| * g2 d y*‖d x‖^2) = (λ p:R3 × R3=>|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.1*‖d p.2‖^2) ∘ Prod.swap:=by ext ⟨x,y⟩;dsimp only [uncurry,Function.comp_apply,Prod.swap,q7];rw[norm_sub_rev]
   rw[p0];exact pn.comp continuous_swap
  have K:=m (λ x y=>|qd J Rm (q7 δ (x-y))| * g2 d y*‖d x‖^2) pf;have pe:∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 d y*‖d x‖^2) = ∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2:=by rw[integral_integral_swap K];congr 1;ext y;congr 1;ext x;dsimp only [q7];rw[norm_sub_rev];ring
  rw[p8];have ve:=m (λ x y=>G x y+he x y) (((cC.mul L).add (cC.mul (L.comp continuous_swap))).add p1);have ue:(∫ x,∫ y,q1 R x*q1 R y*G x y) +(∫ x,∫ y,q1 R x*q1 R y*he x y) = ∫ p:R3 × R3,q1 R p.1*q1 R p.2*(G p.1 p.2+he p.1 p.2):=by
   have hv:=m G ((cC.mul L).add (cC.mul (L.comp continuous_swap)));have hu:=m he p1;rw[<- integral_prod _ hv,<- integral_prod _ hu,<- iA hv hu];congr 1;ext p;ring
  have uf:-4*(∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2) = ∫ p:R3 × R3,(-2)*(q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.1*‖d p.2‖^2) +q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.2*‖d p.1‖^2)) ∂(volume.prod vl):=by
   symm;rw[iCM];rw[show (∫ p:R3 × R3,q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.1*‖d p.2‖^2) +q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.2*‖d p.1‖^2) ∂(volume.prod vl)) = (∫ p:R3 × R3,q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.1*‖d p.2‖^2) ∂(volume.prod vl)) +(∫ p:R3 × R3,q1 R p.1*q1 R p.2*(|qd J Rm (q7 δ (p.1-p.2))| * g2 d p.2*‖d p.1‖^2) ∂(volume.prod vl)) from iA hb K];have v9:=integral_prod _ hb;have v6:=integral_prod _ K;dsimp only [uncurry] at v9 v6;rw[v9,v6,pe];have pc:(∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2)) = ∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2:=by congr 1;ext x;congr 1;ext y;ring
   rw[pc];ring
  rw[ue,uf];change ∫ p:R3 × R3,_ ∂(volume.prod volume)<=∫ p:R3 × R3,_ ∂(volume.prod volume);refine iE ((hb.add K).const_mul (-2)) ve λ ⟨x,y⟩=>?_;have x4:=zF hJ hRm hδ (x-y) (d x) (d y) (λ j=>pdc j d x) (λ j=>pdc j d y);have v0:G x y+he x y = (∑ j,∑ k,qk J Rm δ j k (x-y)*(sR (pdc j d x)*pdc k d x).re)*‖d y‖^2 +(∑ j,∑ k,qk J Rm δ j k (x-y)*(sR (pdc j d y)*pdc k d y).re)*‖d x‖^2 - 2*∑ j,∑ k,qk J Rm δ j k (x-y) *(sR (d x)*pdc j d x).im *(sR (d y)*pdc k d y).im:=by
   dsimp only [G,N,he,rho,mom];have vc:∀ j k,qk J Rm δ j k (y-x)=qk J Rm δ j k (x-y):=λ j k=>by rw[show y-x=-(x-y) by abel,kT]
   have S:∑ j,∑ k,qk J Rm δ j k (y-x)*(sR (pdc j d y)*pdc k d y).re = ∑ j,∑ k,qk J Rm δ j k (x-y)*(sR (pdc j d y)*pdc k d y).re:=fSC rfl λ j _=>fSC rfl λ k _=>by rw[vc j k]
   rw[S];ring
  rw[v0];have ul:=mL x4 (mN (qt R x) (qt R y));have pl:∀ z:R3,∑ j,‖pdc j d z‖^2=g2 d z:=λ _=>rfl;rw[pl x,pl y] at ul;have u0:(-2:RR)*(q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 d x*‖d y‖^2) +q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 d y*‖d x‖^2)) = q1 R x*q1 R y*(-2*|qd J Rm (q7 δ (x-y))| * (g2 d x*‖d y‖^2+g2 d y*‖d x‖^2)):=(by ring);rw[u0];exact ul
 have u4:∫ x,∫ y,q1 R x*q1 R y*hn x y = - ∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) d (e:C3) x y:=by dsimp only [hn];simp_rw [mul_neg,integral_neg]
 have u5:∫ x,∫ y,q1 R x*q1 R y*X x y = 2*∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) d (e:C3) x y:=by
  dsimp only [X];have S:∀ x y:R3,q1 R x*q1 R y*(2*wp (q9 J Rm δ) d (e:C3) x y) = 2*(q1 R x*q1 R y*wp (q9 J Rm δ) d (e:C3) x y):=λ _ _=>by ring
  simp_rw [S,iCM]
 rw[p5,u4,u5];have v3:C_err/R=(32*s*t*B^2)/R+(18*s*t*(3*E)*B)/R +(2*s*t*hx*B)/R+(18*s*t*(3*E*B))/R:=by dsimp only [C_err];ring
 linarith
lemma qX {l E M:RR} (hE:0 < E) (B:0 < M) (s:Sl l) (C:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) {t:RR} (D:t∈Icc (-l) l):Ig (λ x=>‖q0 s B t x‖^2) vl /\ Ig (λ x=>‖q0 s B t x‖^6) vl /\ Ig (g2 (q0 s B t)) vl /\ (∫ x,‖q0 s B t x‖^2<=3*E/(4*π^2*M^2)) /\ (∫ x,‖q0 s B t x‖^6<=4096*(3*E)^3) /\ (∫ x,g2 (q0 s B t) x<=3*E):=by
 obtain ⟨f,w⟩:=s.schwartz t D;have a:q0 s B t=(qA M B f:C3):=funext (we s B w);have p:∫ x,g2 (f:C3) x<=3*E:=by
  have he:=wU f;have A:energy (f:R3->ℂ)<=(6/5)*E:=by rw[<- w];exact C t D
  have y:0<=∫ x,‖(f:C3) x‖^6:=iNn λ _=>by positivity
  linarith
 have m:∫ x,g2 (q0 s B t) x<=3*E:=by rw[a];exact (ky M B f).trans p
 have r:∫ x,‖q0 s B t x‖^2<=3*E/(4*π^2*M^2):=by
  rw[a];have z:=vz B f;have c:0<=∫ x,‖(qA M B f:C3) x‖^2:=iNn λ _=>sN _;have b:∑ j,∫ x,‖fderiv RR (f:C3) x (e3 j)‖^2=∫ x,g2 (f:C3) x:=by unfold g2;exact (iF fU λ j _=>((q2 j f).memLp 2 vl).n.integrable_sq.congr (aA _ λ x=>by simp[qx])).symm
  rw[b] at z;have g:0<=∫ x,g2 (f:C3) x:=iNn λ _=>qq _ _;have e:=pL (rNN c _) z 2;rw[<- rC ((∫ x,‖(qA M B f:R3->ℂ) x‖^2)^(1/2:ℝ)) 2,<- rRM c,mul_pow,<- rC ((∫ x,g2 (f:C3) x)^(1/2:RR)) 2,<- rRM g] at e;have v:(1/2:RR)*(2:ℕ)=1:=(by norm_num);rw[v,r1,r1] at e;refine (e.trans (mL p (sN _))).trans_eq ?_;field_simp [Real.pi_pos.ne',B.ne'];ring
 have q:∫ x,‖q0 s B t x‖^6<=4096*(3*E)^3:=by
  rw[a];have d:=OMA.Energy3D.sobolev_L6_le_H1 (qA M B f);have h:∑ j,∫ x,‖OMA.Energy3D.pdc j (qA M B f:C3) x‖^2=∫ x,g2 (qA M B f:C3) x:=by
   have k:∀ j,Ig (λ x:R3=>‖OMA.Energy3D.pdc j (qA M B f:C3) x‖^2) vl:=λ j=>((q2 j (qA M B f)).memLp 2 vl).n.integrable_sq.congr (aA _ λ x=>by simp[OMA.Energy3D.pdc,OMA.Energy3D.e3,qx,e3]);rw[<- iF fU λ j _=>k j];rfl
  rw[h] at d;have hkin':∫ x,g2 (qA M B f:R3->ℂ) x<=3*E:=by rwa [<- a]
  exact d.trans (mL (pL (iNn λ _=>qq _ _) hkin' 3) (by norm_num))
 exact ⟨by rw[a];exact sIP _ 2 (by norm_num),
  by rw[a];exact sIP _ 6 (by norm_num),
  by rw[a];exact qp _,r,q,m⟩
lemma wQ {c e d:Type*} [TopologicalSpace c] [TopologicalSpace e] [TopologicalSpace d] {s:Set c} {F:c->e->d} (h:CO (uncurry F) (s ×ˢ univ)) {a:c} (g:a∈s):Cn (F a):=
 continuousOn_univ.mp (h.comp (cC.prodMk c0).cO (λ b _=>⟨g,mU b⟩))
lemma vb {d c e:Type*} [TopologicalSpace d] [TopologicalSpace c] [TopologicalSpace e] {s:Set d} {F:d->c->e} (g:CO (uncurry F) (s ×ˢ univ)) (b:c):CO (λ a=>F a b) s:=
 g.comp (c0.prodMk cC).cO (λ a ha=>⟨ha,mU b⟩)
lemma wD {J k h:RR} (r:2<=J) (p:0 < k) (q:0 < h):Cn (qh J k h)/\∃ C_nb:RR,0<=C_nb/\∀ z:R3,|qh J k h z|<=C_nb:=by
 have b:qh J k h=λ z=>- ∑ j,∑ m,pd m (pd j (pd m (λ y=>(q9 J k h y).ofLp j))) z:=funext λ z=>by rw[vm r p q z];ring
 have c:∀ j m,Cn (pd m (pd j (pd m (λ y=>(q9 J k h y).ofLp j)))):=λ j m=>(qc (n:=0) (qc (n:=1) (qc (n:=2) (q8 r p q j) (e3 m)) (e3 j)) (e3 m)).cn;have d:Cn (qh J k h):=by rw[b];exact (cS fU λ j _=>cS fU λ m _=>c j m).neg
 have a:∀ j m,∃ C:RR,0<=C/\∀ z:R3,|pd m (pd j (pd m (λ y=>(q9 J k h y).ofLp j))) z|<=C:=λ j m=>by
  have e:HC (pd m (pd j (pd m (λ y=>(q9 J k h y).ofLp j)))):=q5 (q5 (q5 (wb r p j) (e3 m)) (e3 j)) (e3 m);obtain ⟨C,g⟩:=e.exists_bound_of_continuous (c j m);exact ⟨max C 0,lMR _ _,λ z=>by rw[<- rA];exact (g z).trans (l1 _ _)⟩
 refine ⟨d,∑ j,∑ m,(a j m).choose,fN λ j _=>fN λ m _=>(a j m).choose_spec.1,λ z=>?_⟩;rw[b];dsimp only;rw[abs_neg];exact (f2 _ fU).trans (fL λ j _=>(f2 _ fU).trans (fL λ m _=>(a j m).choose_spec.2 z))
lemma vM {l E M:RR} (x:0 < l) (z:0 < E) (v:0 < M) (s:Sl l) (w:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (k:F3):CO (λ q:RR × (R3 × R3)=>pd k (mom (q0 s v q.1) k) q.2.2) (Icc (-l) l ×ˢ univ):=by
 obtain ⟨p,_,n,_,_,_⟩:=qu x z s w v;have a:CO (λ q:RR × (R3 × R3)=>(q.1,q.2.2)) (Icc (-l) l ×ˢ univ):=(c1.prodMk (c2.comp c2)).cO;have c:=p.comp a (λ q hq=>⟨hq.1,mU _⟩);have b:=(n k k).comp a (λ q hq=>⟨hq.1,mU _⟩);have e:CO (λ q:RR × (R3 × R3)=>(sR (q0 s v q.1 q.2.2)*pdc k (pdc k (q0 s v q.1)) q.2.2).im) (Icc (-l) l ×ˢ univ):=Complex.continuous_im.cC ((Complex.continuous_conj.cC c).mul b);refine e.congr λ q hq=>?_;obtain ⟨h,r⟩:=ql s v hq.1;have g:CD ℝ ∞ (q0 s v q.1):=by rw[r];exact h.smooth ⊤
 have m:HasFDerivAt (λ y=>sR (q0 s v q.1 y)) (Complex.conjCLE.toContinuousLinearMap.comp (fderiv RR (q0 s v q.1) q.2.2)) q.2.2:=Complex.conjCLE.hasFDerivAt.comp q.2.2 (g.df (by simp) q.2.2).hasFDerivAt;have j:=(q3 g (e3 k)).df (by simp) q.2.2 |>.hasFDerivAt;have d:HasFDerivAt (λ y=>(sR (q0 s v q.1 y)*pdc k (q0 s v q.1) y).im) _ q.2.2:=Complex.imCLM.hasFDerivAt.comp q.2.2 (m.mul j);change fderiv ℝ (λ y=>(starRingEnd ℂ (q0 s v q.1 y)*pdc k (q0 s v q.1) y).im) q.2.2 (e3 k)=_;rw[d.fderiv];simp only[ContinuousLinearMap.comp_apply,add_apply,smul_apply,Complex.imCLM_apply,ContinuousLinearMap.coe_coe,Complex.conjCLE_apply,sE];change (starRingEnd ℂ (q0 s v q.1 q.2.2)*pdc k (pdc k (q0 s v q.1)) q.2.2 +pdc k (q0 s v q.1) q.2.2*sR (pdc k (q0 s v q.1) q.2.2)).im=_;rw[Complex.add_im,Complex.mul_conj,zOi,add_zero]
lemma ve {l E M:RR} (y:0 < l) (z:0 < E) (w:0 < M) (s:Sl l) (x:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (j k:F3):CO (λ q:RR × (R3 × R3)=>pd k (qJ (q0 s w q.1) j k) q.2.1) (Icc (-l) l ×ˢ univ):=by
 obtain ⟨r,p,n,m,_,_⟩:=qu y z s x w;have a:CO (λ q:RR × (R3 × R3)=>(q.1,q.2.1)) (Icc (-l) l ×ˢ univ):=(c1.prodMk (c1.comp c2)).cO;have e:=r.comp a (λ q hq=>⟨hq.1,mU _⟩);have d:=(p j).comp a (λ q hq=>⟨hq.1,mU _⟩);have c:=(n k k).comp a (λ q hq=>⟨hq.1,mU _⟩);have b:=(m k k j).comp a (λ q hq=>⟨hq.1,mU _⟩);have g:CO (λ q:RR × (R3 × R3)=>(sR (q0 s w q.1 q.2.1)*pdc j (pdc k (pdc k (q0 s w q.1))) q.2.1 - sR (pdc k (pdc k (q0 s w q.1)) q.2.1)*pdc j (q0 s w q.1) q.2.1).re) (Icc (-l) l ×ˢ univ):=Complex.continuous_re.cC (((Complex.continuous_conj.cC e).mul b).sub ((Complex.continuous_conj.cC c).mul d));refine g.congr λ q hq=>?_;obtain ⟨h,v⟩:=ql s w hq.1;exact v4 (by rw[v];exact h.smooth ⊤) j k q.2.1
lemma vu {l E M:RR} (B:0 < l) (C:0 < E) (z:0 < M) (s:Sl l) (A:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (j:F3):CO (λ q:RR × (R3 × R3)=>pd j (λ w=>‖q0 s z q.1 w‖^6) q.2.1) (Icc (-l) l ×ˢ univ):=by
 obtain ⟨r,p,_,_,_,_⟩:=qu B C s A z;have a:CO (λ q:RR × (R3 × R3)=>(q.1,q.2.1)) (Icc (-l) l ×ˢ univ):=(c1.prodMk (c1.comp c2)).cO;have b:=r.comp a (λ q hq=>⟨hq.1,mU _⟩);have e:=(p j).comp a (λ q hq=>⟨hq.1,mU _⟩);have m:CO (λ q:RR × (R3 × R3)=>6*‖q0 s z q.1 q.2.1‖^4*(sR (q0 s z q.1 q.2.1)*pdc j (q0 s z q.1) q.2.1).re) (Icc (-l) l ×ˢ univ):=((cOC (c:=(6:RR))).mul (b.n.pow 4)).mul (Complex.continuous_re.cC ((Complex.continuous_conj.cC b).mul e));refine m.congr λ q hq=>?_;obtain ⟨h,v⟩:=ql s z hq.1;have k:CD ℝ ∞ (q0 s z q.1):=by rw[v];exact h.smooth ⊤
 have d:CD RR ∞ (rho (q0 s z q.1)):=by
  have g:rho (q0 s z q.1)=λ y=>(q0 s z q.1 y).re^2+(q0 s z q.1 y).im^2:=by ext y;rw[rho,<- zNS,Complex.normSq_apply];ring
  rw[g];exact ((Complex.reCLM.contDiff.comp k).pow 2).add ((Complex.imCLM.contDiff.comp k).pow 2)
 have g:(λ w=>‖q0 s z q.1 w‖^6)=λ w=>rho (q0 s z q.1) w^3:=funext λ w=>by dsimp only [rho];ring
 have x:HasFDerivAt (λ w=>rho (q0 s z q.1) w^3) _ q.2.1:=((d.df (by simp) q.2.1).hasFDerivAt).pow 3;change fderiv ℝ (λ w=>‖q0 s z q.1 w‖^6) q.2.1 (e3 j)=_;rw[g,x.fderiv];simp only[smul_apply,sE,nsmul_eq_mul,rho,pd];rw[show (fderiv ℝ (rho (q0 s z q.1)) q.2.1) (e3 j)=pd j (rho (q0 s z q.1)) q.2.1 from rfl,kb k j q.2.1];norm_num;ring
lemma wX {b a c:Type*} [TopologicalSpace b] [TopologicalSpace a] [TopologicalSpace c] {s:Set (b × a)} {F:b->a->c} (h:CO (λ q:b × a=>F q.1 q.2) s):CO (uncurry F) s:=
 h.congr λ ⟨_,_⟩ _=>rfl
lemma wH {a:Type*} [TopologicalSpace a] {s:Set a} {f:a -> CC} (b:CO f s):CO (λ x=>sR (f x)) s:=
 Complex.continuous_conj.cC b
lemma kj {a:Type*} [TopologicalSpace a] {s:Set a} {f:a -> CC} (b:CO f s):CO (λ x=>(f x).re) s:=
 Complex.continuous_re.cC b
lemma zN {a:Type*} [TopologicalSpace a] {s:Set a} {f:a -> CC} (b:CO f s):CO (λ x=>(f x).im) s:=
 Complex.continuous_im.cC b
lemma wj {b a c:Type*} [TopologicalSpace b] [TopologicalSpace a] [TopologicalSpace c] {s:Set b} {F:b->a->c} (d:CO (uncurry F) (s ×ˢ univ)):CO (λ q:b × (a × a)=>F q.1 q.2.1) (s ×ˢ univ):=
 (d.comp (c1.prodMk (c1.comp c2)).cO (λ q hq=>⟨hq.1,mU _⟩)).congr λ _ _=>rfl
lemma z5 {b a c:Type*} [TopologicalSpace b] [TopologicalSpace a] [TopologicalSpace c] {s:Set b} {F:b->a->c} (d:CO (uncurry F) (s ×ˢ univ)):CO (λ q:b × (a × a)=>F q.1 q.2.2) (s ×ˢ univ):=
 (d.comp (c1.prodMk (c2.comp c2)).cO (λ q hq=>⟨hq.1,mU _⟩)).congr λ _ _=>rfl
lemma zr {l E M J Rm δ R:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ:2<=J) (h3:0 < Rm) (h2:0<δ) (s:Sl l) (h1:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E):CO (uncurry λ τ (p:R3 × R3)=>q1 R p.1*q1 R p.2*rho (q0 s hM τ) p.2 *∑ j,(q9 J Rm δ (p.1-p.2)).ofLp j*mom (q0 s hM τ) j p.1) (Icc (-l) l ×ˢ univ) /\ CO (uncurry λ τ (p:R3 × R3)=>q1 R p.1*q1 R p.2 *((-2*(∑ k,pd k (mom (q0 s hM τ) k) p.2)+2*(qf s hM τ p.2*sR (q0 s hM τ p.2)).im) *(∑ j,(q9 J Rm δ (p.1-p.2)).ofLp j*mom (q0 s hM τ) j p.1) +rho (q0 s hM τ) p.2*∑ j,(q9 J Rm δ (p.1-p.2)).ofLp j *((∑ k,pd k (qJ (q0 s hM τ) j k) p.1) - (2/3)*pd j (λ w=>‖q0 s hM τ w‖^6) p.1 - (pdc j (qf s hM τ) p.1*sR (q0 s hM τ p.1) - pdc j (q0 s hM τ) p.1*sR (qf s hM τ p.1)).re))) (Icc (-l) l ×ˢ univ):=by
 obtain ⟨T,h0,_,_,z,Q⟩:=qu hl hE s h1 hM;set S:Set (RR × (R3 × R3)):=Icc (-l) l ×ˢ univ;set u1:RR × (R3 × R3) -> CC:=λ q=>q0 s hM q.1 q.2.1;set u2:RR × (R3 × R3) -> CC:=λ q=>q0 s hM q.1 q.2.2;set W:F3->RR × (R3 × R3) -> CC:=λ j q=>pdc j (q0 s hM q.1) q.2.1;set ga:F3->RR × (R3 × R3)->RR:=λ j q=>(q9 J Rm δ (q.2.1-q.2.2)).ofLp j;set X:RR × (R3 × R3)->RR:=λ q=>q1 R q.2.1*q1 R q.2.2;set H:RR × (R3 × R3)->RR:=λ q=>rho (q0 s hM q.1) q.2.2;set I:F3->RR × (R3 × R3)->RR:=λ j q=>mom (q0 s hM q.1) j q.2.1;have v:CO u1 S:=wj T;have r:CO u2 S:=z5 T;have d:CO H S:=r.n.pow 2;have g:∀ j,CO (W j) S:=λ j=>wj (h0 j);have y:∀ j,CO (ga j) S:=λ j=>((q8 hJ h3 h2 j).cn.comp ((c1.comp c2).sub (c2.comp c2))).cO;have m:CO X S:=(((q4 R).cn.comp (c1.comp c2)).mul ((q4 R).cn.comp (c2.comp c2))).cO;have x:∀ j,CO (I j) S:=λ j=>zN ((wH v).mul (g j));set e:RR × (R3 × R3)->RR:=λ q=>∑ j,ga j q*I j q;have b:CO e S:=
  continuousOn_finset_sum fU λ j _=>(y j).mul (x j)
 constructor
 ·exact wX ((m.mul d).mul b)
 ·set K:F3->RR × (R3 × R3)->RR:=λ k q=>pd k (mom (q0 s hM q.1) k) q.2.2
  set st:F3->F3->RR × (R3 × R3)->RR:=λ j k q=>pd k (qJ (q0 s hM q.1) j k) q.2.1;set q6:F3->RR × (R3 × R3)->RR:=λ j q=>pd j (λ w=>‖q0 s hM q.1 w‖^6) q.2.1;set V:RR × (R3 × R3) -> CC:=λ q=>qf s hM q.1 q.2.1;set U:RR × (R3 × R3) -> CC:=λ q=>qf s hM q.1 q.2.2;set L:F3->RR × (R3 × R3) -> CC:=λ j q=>pdc j (qf s hM q.1) q.2.1;have G:∀ k,CO (K k) S:=vM hl hE hM s h1;have N:∀ j k,CO (st j k) S:=ve hl hE hM s h1;have P:∀ j,CO (q6 j) S:=vu hl hE hM s h1;have F:CO V S:=wj z;have D:CO U S:=z5 z;have C:∀ j,CO (L j) S:=λ j=>wj (Q j);set a:RR × (R3 × R3)->RR:=λ q=>∑ k,K k q;have h:CO a S:=continuousOn_finset_sum fU λ k _=>G k;set A1:RR × (R3 × R3)->RR:=λ q=>-2*a q+2*(U q*sR (u2 q)).im;have Z:CO A1 S:=((cOC (c:=(-2:RR))).mul h).add ((cOC (c:=(2:RR))).mul (zN (D.mul (wH r))));set A:RR × (R3 × R3)->RR:=λ q=>A1 q*e q;have hA:CO A S:=Z.mul b;set Bj:F3->RR × (R3 × R3)->RR:=λ j q=>ga j q *((∑ k,st j k q)-(2/3)*q6 j q - (L j q*sR (u1 q)-W j q*sR (V q)).re);have Y:∀ j,CO (Bj j) S:=λ j=>(y j).mul (((continuousOn_finset_sum fU λ k _=>N j k).sub ((cOC (c:=(2/3:RR))).mul (P j))).sub (kj (((C j).mul (wH v)).sub ((g j).mul (wH F)))));set B:RR × (R3 × R3)->RR:=λ q=>H q*∑ j,Bj j q;have hB:CO B S:=d.mul (continuousOn_finset_sum fU λ j _=>Y j);exact wX (m.mul (hA.add hB))
set_option maxHeartbeats 600000 in
lemma kL {l E M J Z Y a b R:RR} (hl:0 < l) (hE:0 < E) (W:0 < M) (hJ:2<=J) (h6:0 < Z) (h5:0 < Y) (s:Sl l) (h3:-l<=a) (h0:a < b) (h4:b<=l) (X:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (hR:1<=R):(∫ t in Icc a b,zy J Z Y R (q0 s W t) (qf s W t) = z6 J Z Y R (q0 s W b)-z6 J Z Y R (q0 s W a)) /\ I0 (λ t=>zy J Z Y R (q0 s W t) (qf s W t)) (Icc a b) vl:=by
 have x:Icc a b ⊆ Icc (-l) l:=λ t ht=>⟨h3.trans ht.1,ht.2.trans h4⟩;have B:0 < R:=by linarith
 set P:Set (R3 × R3):=cB (0:R3) (2*R) ×ˢ cB (0:R3) (2*R);have d:IsCompact P:=(iB _ _).prod (iB _ _);have m:MsS P:=mB.prod mB;have r:((vl:Measure R3).prod vl) P≠⊤:=by rw[Measure.prod_prod];exact ENNReal.mul_ne_top (measure_closedBall_lt_top (μ:=(vl:Measure R3))).ne (measure_closedBall_lt_top (μ:=(vl:Measure R3))).ne
 let g:RR->R3 × R3->RR:=λ c p=>q1 R p.1*q1 R p.2*rho (q0 s W c) p.2 *∑ j,(q9 J Z Y (p.1-p.2)).ofLp j*mom (q0 s W c) j p.1;let e:RR->R3 × R3->RR:=λ c p=>q1 R p.1*q1 R p.2 *((-2*(∑ k,pd k (mom (q0 s W c) k) p.2)+2*(qf s W c p.2*sR (q0 s W c p.2)).im) *(∑ j,(q9 J Z Y (p.1-p.2)).ofLp j*mom (q0 s W c) j p.1) +rho (q0 s W c) p.2*∑ j,(q9 J Z Y (p.1-p.2)).ofLp j *((∑ k,pd k (qJ (q0 s W c) j k) p.1) - (2/3)*pd j (λ w=>‖q0 s W c w‖^6) p.1 - (pdc j (qf s W c) p.1*sR (q0 s W c p.1) - pdc j (q0 s W c) p.1*sR (qf s W c p.1)).re));obtain ⟨y,v⟩:=zr (R:=R) hl hE W hJ h6 h5 s X;have n:∀ c∈Icc (-l) l,∀ p:R3 × R3,p∉P->g c p=0/\e c p=0:=λ _ _ p hp=>by
  have S:2*R<‖p.1‖\/2*R<‖p.2‖:=by
   by_contra h;push Not at h
   exact hp ⟨by simpa [mmC,dZR] using h.1,
    by simpa [mmC,dZR] using h.2⟩
  rcases S with V | U
  ·simp[g,e,qz B V.le]
  ·simp[g,e,qz B U.le]
 have A:∀ c∈Ioo (-l) l,∀ p:R3 × R3,HD (λ H=>g H p) (e c p) c:=λ c hτ p=>by
  have K:=vc hl hE s X W hτ p.2;have I:HD (λ H=>∑ j,(q9 J Z Y (p.1-p.2)).ofLp j*mom (q0 s W H) j p.1) (∑ j,(q9 J Z Y (p.1-p.2)).ofLp j *((∑ k,pd k (qJ (q0 s W c) j k) p.1) - (2/3)*pd j (λ w=>‖q0 s W c w‖^6) p.1 - (pdc j (qf s W c) p.1*sR (q0 s W c p.1) - pdc j (q0 s W c) p.1*sR (qf s W c p.1)).re)) c:=HasDerivAt.fun_sum λ j _=>(zU hl hE s X W hτ j p.1).const_mul _;have L:=(K.mul I).const_mul (q1 R p.1*q1 R p.2);have N:(λ H=>q1 R p.1*q1 R p.2*(((λ c=>rho (q0 s W c) p.2) *λ H=>∑ j,(q9 J Z Y (p.1-p.2)).ofLp j*mom (q0 s W H) j p.1) H))=λ H=>g H p:=by ext H;dsimp only [g,Pi.mul_apply];ring
  rwa [N] at L
 have F:=qW d m r y (λ c hτ p hp=>(n c hτ p hp).1);have q:=qW d m r v (λ c hτ p hp=>(n c hτ p hp).2);have C:∀ c∈Icc (-l) l,∫ p:R3 × R3,g c p ∂((vl:Measure R3).prod vl) = z6 J Z Y R (q0 s W c):=λ c hτ=>by
  have T:Cn (g c):=wQ y hτ;have Q:HC (g c):=HasCompactSupport.of_support_subset_isCompact d λ p hp=>by by_contra hnot;exact hp (n c hτ p hnot).1
  exact integral_prod _ (T.iC Q)
 have z:∀ c∈Icc (-l) l,∫ p:R3 × R3,e c p ∂((vl:Measure R3).prod vl) = zy J Z Y R (q0 s W c) (qf s W c):=λ c hτ=>by
  have T:Cn (e c):=wQ v hτ;have Q:HC (e c):=HasCompactSupport.of_support_subset_isCompact d λ p hp=>by by_contra hnot;exact hp (n c hτ p hnot).2
  exact integral_prod _ (T.iC Q)
 have G:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le (F.mono x) (λ c hτ=>wB d m r y v n A ⟨h3.trans_lt hτ.1,hτ.2.trans_le h4⟩) ((q.mono (by rwa [uIcc_of_le h0.le])).intervalIntegrable);rw[intervalIntegral.integral_of_le h0.le,<- MeasureTheory.integral_Icc_eq_integral_Ioc] at G;rw[C b (x (right_mem_Icc.mpr h0.le)),C a (x (left_mem_Icc.mpr h0.le))] at G;have D:I0 (λ t=>zy J Z Y R (q0 s W t) (qf s W t)) (Icc a b) vl:=((q.mono x).congr λ t ht=>(z t (x ht)).symm).integrableOn_Icc;exact ⟨by rw[<- G];exact sICF mI λ c hτ=>(z c (x hτ)).symm,D⟩
set_option maxHeartbeats 800000 in
lemma vn {l E M K J Rm η δ a b R C_err:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ:2<=J) (hRm:0 < Rm) (hδ:0<δ) (hη:0<η) (hη1:η<=1) (hK:0<=K) (hR1:1<=R) (s:Sl l) (hla:-l<=a) (hab:a < b) (hbl:b<=l) (hE_bd:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (hmass:∀ t∈Icc a b,M^2*∫ x,‖q0 s hM t x‖^2<=η^2) (hnb_c:Cn (qh J Rm δ)) (hIBP:∀ (u e:SW R3 CC),∫ x,g2 (u:C3) x<=3*E -> ∫ x,‖(u:C3) x‖^2<=3*E/(4*π^2*M^2) -> (1/2)*(∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖(u:C3) x‖^2*‖(u:C3) y‖^2) +(2/3)*(∫ x,∫ y,q1 R x*q1 R y*qs J Rm δ (x-y)*‖(u:C3) x‖^6*‖(u:C3) y‖^2) - 4*(∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 (u:C3) x*‖(u:C3) y‖^2) - (∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) (u:C3) (e:C3) x y) +2*(∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) (u:C3) (e:C3) x y) - C_err/R<=zy J Rm δ R (u:C3) (e:C3)):(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) +(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*((4/3)*qs J Rm δ (x-y))*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) <= 4*√(3*E)*η^2*(M^(-3:ℤ)+K) +8*(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2) +2*(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) - 4*(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) +2*(b-a)*C_err/R:=by
 have m:Icc a b ⊆ Icc (-l) l:=λ t ht=>⟨hla.trans ht.1,ht.2.trans hbl⟩;have N:0 < R:=lT one_pos hR1;obtain ⟨p6,hw,_,_,h0,ho⟩:=qu hl hE s hE_bd hM;have G:=kL hl hE hM hJ hRm hδ s hla hab hbl hE_bd hR1;have D:∀ t∈Icc a b,|z6 J Rm δ R (q0 s hM t)|<=√(3*E)*η^2*(M^(-3:ℤ)+K):=λ t ht=>by
  obtain ⟨hv,w⟩:=ql s hM (m ht);have L:=qX hE hM s hE_bd (m ht);have h1:|z6 J Rm δ R (q0 s hM t)|<=√(3*E)*η^3*M⁻¹^3:=by rw[w];exact ku hJ hRm hδ hE hM hη hv (by rw[<- w];exact L.2.2.2.2.2) (by rw[<- w];exact hmass t ht)
  have hy:η^3<=η^2:=by nlinarith [sN η]
  have pb:M⁻¹^3=M^(-3:ℤ):=by rw[zpow_neg,zpow_ofNat,inv_pow]
  calc
   |z6 J Rm δ R (q0 s hM t)|
    <= √(3*E)*η^3*M⁻¹^3:=h1
   _<=√(3*E)*η^2*M^(-3:ℤ):=by rw[pb];exact mR (mL hy (rSqN _)) (by positivity)
   _<=√(3*E)*η^2*(M^(-3:ℤ)+K):=
     mL (le_add_of_nonneg_right hK) (by positivity)
 have Z:2*∫ t in Icc a b,zy J Rm δ R (q0 s hM t) (qf s hM t) <= 4*√(3*E)*η^2*(M^(-3:ℤ)+K):=by rw[G.1];have hb:=D b (right_mem_Icc.mpr hab.le);have ha:=D a (left_mem_Icc.mpr hab.le);linarith [le_abs_self (z6 J Rm δ R (q0 s hM b)),neg_le_of_abs_le ha]
 have d:∀ (F:RR->R3 × R3->RR),CO (λ q:RR × (R3 × R3)=>F q.1 q.2) (Icc (-l) l ×ˢ univ) -> I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y*F t (x,y)) (Icc a b) vl:=λ F hFc=>by
  set K2:Set (R3 × R3):=cB (0:R3) (2*R) ×ˢ cB (0:R3) (2*R);have h3:((vl:Measure R3).prod vl) K2≠⊤:=by rw[Measure.prod_prod];exact ENNReal.mul_ne_top (measure_closedBall_lt_top (μ:=(vl:Measure R3))).ne (measure_closedBall_lt_top (μ:=(vl:Measure R3))).ne
  have hj:CO (λ q:RR × (R3 × R3)=>q1 R q.2.1*q1 R q.2.2) (Icc (-l) l ×ˢ univ):=(((q4 R).cn.comp (c1.comp c2)).mul ((q4 R).cn.comp (c2.comp c2))).cO;have H:CO (uncurry λ τ (p:R3 × R3)=>q1 R p.1*q1 R p.2*F τ p) (Icc (-l) l ×ˢ univ):=(hj.mul hFc).congr λ ⟨_,_⟩ _=>rfl;have B:∀ τ∈Icc (-l) l,∀ p:R3 × R3,p∉K2->q1 R p.1*q1 R p.2*F τ p=0:=λ _ _ p hp=>by
   have p8:2*R<‖p.1‖\/2*R<‖p.2‖:=by
    by_contra h;push Not at h
    exact hp ⟨by simpa [mmC,dZR] using h.1,
     by simpa [mmC,dZR] using h.2⟩
   rcases p8 with h1 | h2
   ·simp[qz N h1.le]
   ·simp[qz N h2.le]
  have hc:=qW ((iB _ _).prod (iB _ _)) (mB.prod mB) h3 H B;have hd:CO (λ t=>∫ x,∫ y,q1 R x*q1 R y*F t (x,y)) (Icc a b):=by
   refine (hc.mono m).congr λ t ht=>?_;have p5:Cn (λ p:R3 × R3=>q1 R p.1*q1 R p.2*F t p):=wQ H (m ht);have hz:HC (λ p:R3 × R3=>q1 R p.1*q1 R p.2*F t p):=HasCompactSupport.of_support_subset_isCompact ((iB _ _).prod (iB _ _)) λ p hp=>by by_contra hnot;exact hp (B t (m ht) p hnot)
   exact (integral_prod _ (p5.iC hz)).symm
  exact hd.integrableOn_Icc
 have g:CO (λ q:RR × (R3 × R3)=>(q.1,q.2.1)) (Icc (-l) l ×ˢ univ):=(c1.prodMk (c1.comp c2)).cO;have I:CO (λ q:RR × (R3 × R3)=>(q.1,q.2.2)) (Icc (-l) l ×ˢ univ):=(c1.prodMk (c2.comp c2)).cO;have A:=p6.comp g (λ q hq=>⟨hq.1,mU _⟩);have v:=p6.comp I (λ q hq=>⟨hq.1,mU _⟩);have Y:CO (λ q:RR × (R3 × R3)=>g2 (q0 s hM q.1) q.2.1) (Icc (-l) l ×ˢ univ):=
  continuousOn_finset_sum fU λ j _=>((hw j).comp g (λ q hq=>⟨hq.1,mU _⟩)).n.pow 2
 have hn:Cn (qs J Rm δ):=by
  have p9:qs J Rm δ=λ z=>∑ j,qk J Rm δ j j z:=funext λ z=>by rw[<- wf hJ hRm hδ z,qZ hδ z]
  rw[p9];exact cS fU λ j _=>(qr hJ hRm hδ j j).continuous
 have hu:Cn (λ z:R3=>|qd J Rm (q7 δ z)|):=(ContinuousOn.comp_continuous (λ r hr=>(w3 J hRm hr).continuousAt.continuousWithinAt) (qL hδ).cn (λ z=>qo hδ z)).abs;have c:CO (λ q:RR × (R3 × R3)=>q.2.1-q.2.2) (Icc (-l) l ×ˢ univ):=((c1.comp c2).sub (c2.comp c2)).cO;have U:I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y *(qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2)) (Icc a b) vl:=d (λ t p=>qh J Rm δ (p.1-p.2)*‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2) (((hnb_c.cC c).mul (A.n.pow 2)).mul (v.n.pow 2));have W:I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y *(qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)) (Icc a b) vl:=d (λ t p=>qs J Rm δ (p.1-p.2)*‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (((hn.cC c).mul (A.n.pow 6)).mul (v.n.pow 2));have X:I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y *(|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2)) (Icc a b) vl:=d (λ t p=>|qd J Rm (q7 δ (p.1-p.2))| * g2 (q0 s hM t) p.1*‖q0 s hM t p.2‖^2) (((hu.cC c).mul Y).mul (v.n.pow 2));have P:CO (λ q:RR × (R3 × R3)=>wy (q9 J Rm δ) (q0 s hM q.1) (qf s hM q.1) q.2.1 q.2.2) (Icc (-l) l ×ˢ univ):=((v.n.pow 2).mul (continuousOn_finset_sum fU λ k _=>((q8 hJ hRm hδ k).cn.cC c).mul (Complex.continuous_re.cC ((((ho k).comp g (λ q hq=>⟨hq.1,mU _⟩)).mul (Complex.continuous_conj.cC A)).sub (((hw k).comp g (λ q hq=>⟨hq.1,mU _⟩)).mul (Complex.continuous_conj.cC (h0.comp g (λ q hq=>⟨hq.1,mU _⟩)))))))).congr λ _ _=>rfl;have T:I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y *wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) (Icc a b) vl:=d (λ t p=>wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) p.1 p.2) P;have Q:CO (λ q:RR × (R3 × R3)=>wp (q9 J Rm δ) (q0 s hM q.1) (qf s hM q.1) q.2.1 q.2.2) (Icc (-l) l ×ˢ univ):=((Complex.continuous_im.cC ((h0.comp I (λ q hq=>⟨hq.1,mU _⟩)).mul (Complex.continuous_conj.cC v))).mul (continuousOn_finset_sum fU λ k _=>((q8 hJ hRm hδ k).cn.cC c).mul (Complex.continuous_im.cC (((hw k).comp g (λ q hq=>⟨hq.1,mU _⟩)).mul (Complex.continuous_conj.cC A))))).congr λ _ _=>rfl;have V:I0 (λ t=>∫ x,∫ y,q1 R x*q1 R y *wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) (Icc a b) vl:=d (λ t p=>wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) p.1 p.2) Q;have h6:=G.2;have hk:∀ t∈Icc a b,(1/2)*(∫ x,∫ y,q1 R x*q1 R y*(qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2)) +(2/3)*(∫ x,∫ y,q1 R x*q1 R y*(qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)) - 4*(∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2)) - (∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) +2*(∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) - C_err/R<=zy J Rm δ R (q0 s hM t) (qf s hM t):=λ t ht=>by
  obtain ⟨hv,w⟩:=ql s hM (m ht);obtain ⟨pa,p1⟩:=kw s hM (m ht);have L:=qX hE hM s hE_bd (m ht);have p0:=hIBP hv pa (by rw[<- w];exact L.2.2.2.2.2) (by rw[<- w];exact L.2.2.2.1);rw[<- w,<- p1] at p0;have p4:(∫ x,∫ y,q1 R x*q1 R y*(qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2)) = ∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=by congr 1;ext x;congr 1;ext y;ring
  have p3:(∫ x,∫ y,q1 R x*q1 R y*(qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)) = ∫ x,∫ y,q1 R x*q1 R y*qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by congr 1;ext x;congr 1;ext y;ring
  have p2:(∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2)) = ∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2:=by congr 1;ext x;congr 1;ext y;ring
  rwa [p4,p3,p2]
 let h4:RR->RR:=λ t=>∫ x,∫ y,q1 R x*q1 R y*(qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2);let h5:RR->RR:=λ t=>∫ x,∫ y,q1 R x*q1 R y*(qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2);let he:RR->RR:=λ t=>∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2);let hx:RR->RR:=λ t=>∫ x,∫ y,q1 R x*q1 R y*wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y;let p7:RR->RR:=λ t=>∫ x,∫ y,q1 R x*q1 R y*wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y;have hi:I0 (λ t=>(1/2)*h4 t+(2/3)*h5 t) (Icc a b) vl:=(U.const_mul (1/2:RR)).add (W.const_mul (2/3:RR));have hh:I0 (λ t=>(1/2)*h4 t+(2/3)*h5 t-4*he t) (Icc a b) vl:=hi.sub (X.const_mul (4:RR));have hg:I0 (λ t=>(1/2)*h4 t+(2/3)*h5 t-4*he t-hx t) (Icc a b) vl:=hh.sub T;have hf:I0 (λ t=>(1/2)*h4 t+(2/3)*h5 t-4*he t-hx t+2*p7 t) (Icc a b) vl:=hg.add (V.const_mul (2:RR));have S:I0 (λ t=>(1/2)*h4 t+(2/3)*h5 t-4*he t-hx t+2*p7 t-C_err/R) (Icc a b) vl:=hf.sub (iOC (C:=C_err/R) (hs:=mIL.ne));have hm:=sM S h6 mI hk;rw[integral_sub hf (iOC (hs:=mIL.ne)),iA hg (V.const_mul _),integral_sub hh T,integral_sub hi (X.const_mul _),iA (U.const_mul _) (W.const_mul _),iCM,iCM,iCM,iCM,setIntegral_const,sE,Measure.real,Real.volume_Icc,toR (by linarith)] at hm;have h7:(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*(qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2)) = ∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=by congr 1;ext t;congr 1;ext x;congr 1;ext y;ring
 have h8:(4/3:RR)*(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*(qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)) = ∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*((4/3)*qs J Rm δ (x-y))*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by rw[<- iCM];congr 1;ext t;rw[<- iCM];congr 1;ext x;rw[<- iCM];congr 1;ext y;ring
 have h9:(∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*(|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2)) = ∫ t in Icc a b,∫ x,∫ y,q1 R x*q1 R y*|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2:=by congr 1;ext t;congr 1;ext x;congr 1;ext y;ring
 linarith [Z,h7,h8,h9,show 2*((b-a)*(C_err/R))=2*(b-a)*C_err/R by ring]
set_option maxHeartbeats 800000 in
theorem vC {l E M K J Rm η δ a b:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ:2<=J) (hRm:0 < Rm) (hδ:0<δ) (hη:0<η) (hη1:η<=1) (hK:0<=K) (s:Sl l) (hla:-l<=a) (hab:a < b) (hbl:b<=l) (hE_bd:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (hmass:∀ t∈Icc a b,M^2*∫ x,‖q0 s hM t x‖^2<=η^2):(∫ t in Icc a b,∫ x,∫ y,qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) +(∫ t in Icc a b,∫ x,∫ y,(4/3)*qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) <= 4*√(3*E)*η^2*(M^(-3:ℤ)+K) +8*(∫ t in Icc a b,∫ x,∫ y,|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2) +2*(∫ t in Icc a b,∫ x,∫ y,wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) - 4*(∫ t in Icc a b,∫ x,∫ y,wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y):=by
 have h2:Icc a b ⊆ Icc (-l) l:=λ t e=>⟨hla.trans e.1,e.2.trans hbl⟩;obtain ⟨hj,hi,_,_,ha,hz⟩:=qu hl hE s hE_bd hM;obtain ⟨V,p2,p6⟩:=vZ hJ hRm hδ hE hM;obtain ⟨hk,pf,pe⟩:=wJ hJ hRm hδ;obtain ⟨Q,hc,T,p8⟩:=wD hJ hRm hδ;obtain ⟨pb,p9,pc,pa,I,W,F,h3,h4⟩:=vh hl hE hM s hla hbl hE_bd;have p0:∀ n:ℕ,
   let Rn:RR:=(n:RR)+1
   (∫ t in Icc a b,∫ x,∫ y,q1 Rn x*q1 Rn y*qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) +
   (∫ t in Icc a b,∫ x,∫ y,q1 Rn x*q1 Rn y*((4/3)*qs J Rm δ (x-y))*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) <=
   4*√(3*E)*η^2*(M^(-3:ℤ)+K) +
   8*(∫ t in Icc a b,∫ x,∫ y,q1 Rn x*q1 Rn y*|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2) +
   2*(∫ t in Icc a b,∫ x,∫ y,q1 Rn x*q1 Rn y*wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) -
   4*(∫ t in Icc a b,∫ x,∫ y,q1 Rn x*q1 Rn y*wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) +
   2*(b-a)*V/Rn:=λ n=>
  vn hl hE hM hJ hRm hδ hη hη1 hK (by linarith [Nat.cast_nonneg (α:=RR) n]) s hla hab hbl hE_bd hmass Q (p6 ((n:RR)+1) (by linarith [Nat.cast_nonneg (α:=RR) n]))
 have h0:∀ (n:ℕ) (x y:R3),q1 ((n:RR)+1) x*q1 ((n:RR)+1) y<=1:=λ n x y=>by
  have:=qt ((n:RR)+1) x;have:=qt ((n:RR)+1) y
  have:=qP ((n:RR)+1) x;have:=qP ((n:RR)+1) y;nlinarith
 have h:∀ (G:RR->R3->R3->RR) (A B:RR->R3->RR),CO (λ q:(RR × R3) × R3=>G q.1.1 q.1.2 q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ) -> (∀ t∈Icc a b,∀ x y:R3,|G t x y|<=A t x*B t y) -> (∀ t∈Icc a b,∀ x y:R3,0<=A t x/\0<=B t y) -> (∀ t∈Icc a b,Ig (A t) vl/\Ig (B t) vl) -> I0 (λ t=>(∫ x,A t x)*∫ y,B t y) (Icc a b) vl -> Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*G t x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,G t x y)):=λ G A B hGc hGbd hABnn hABi hAB_t=>by
  have H:∀ t∈Icc a b,∀ (n:ℕ) (p:R3 × R3),‖q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2‖<=A t p.1*B t p.2:=λ t e n ⟨x,y⟩=>by rw[rA,aM,aM,aO (qt _ _),aO (qt _ _)];exact (mul_le_mul (h0 n x y) (hGbd t e x y) (aN _) zero_le_one).trans_eq (one_mul _)
  refine tD (λ t=>(∫ x,A t x)*∫ y,B t y) ?_ hAB_t ?_ ?_
  ·intro n
   have p3:CO (λ q:(RR × R3) × R3=>q1 ((n:RR)+1) q.1.2*q1 ((n:RR)+1) q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=(((q4 _).cn.comp (c2.comp c1)).mul ((q4 _).cn.comp c2)).cO;exact w0 hla hbl (p3.mul hGc)
  ·intro n;filter_upwards [aR mI] with t e
   have D:Cn (uncurry (G t)):=continuousOn_univ.mp (hGc.comp (((cC (y:=t)).prodMk c1).prodMk c2).cO (λ p _=>⟨⟨h2 e,mU _⟩,mU _⟩));have g:Ig (λ p:R3 × R3=>A t p.1*B t p.2) (volume.prod vl):=(hABi t e).1.mul_prod (hABi t e).2;have m:Ig (λ p:R3 × R3=>q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2) (volume.prod vl):=g.mono' ((((q4 _).cn.comp c1).mul ((q4 _).cn.comp c2)).mul D).aM (aA _ (H t e n));rw[<- integral_prod _ m]
   calc
    ‖∫ p:R3 × R3,q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2 ∂(volume.prod vl)‖
     <= ∫ p:R3 × R3,‖q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2‖ ∂(volume.prod vl):=
      nIL _
    _<=∫ p:R3 × R3,A t p.1*B t p.2 ∂(volume.prod vl):=iE m.n g (H t e n)
    _=(∫ x,A t x)*∫ y,B t y:=integral_prod_mul (A t) (B t)
  ·filter_upwards [aR mI] with t e
   have D:Cn (uncurry (G t)):=continuousOn_univ.mp (hGc.comp (((cC (y:=t)).prodMk c1).prodMk c2).cO (λ p _=>⟨⟨h2 e,mU _⟩,mU _⟩));have g:Ig (λ p:R3 × R3=>A t p.1*B t p.2) (volume.prod vl):=(hABi t e).1.mul_prod (hABi t e).2;have hb:Ig (uncurry (G t)) (volume.prod vl):=g.mono' D.aestronglyMeasurable (aA _ λ ⟨x,y⟩=>by rw[rA];exact hGbd t e x y);have hf:Tendsto (λ n:ℕ=>∫ p:R3 × R3,q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2 ∂(volume.prod vl)) atTop (𝓝 (∫ p:R3 × R3,G t p.1 p.2 ∂(volume.prod vl))):=by
    refine tD (λ p:R3 × R3=>A t p.1*B t p.2) ?_ g ?_ ?_
    ·intro n;exact ((((q4 _).cn.comp c1).mul ((q4 _).cn.comp c2)).mul D).aM
    ·intro n;exact aA _ (H t e n)
    ·refine aA _ λ ⟨x,y⟩=>?_
     obtain ⟨N,hN⟩:=exists_nat_gt (max ‖x‖ ‖y‖);refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N,λ n hn=>?_⟩);have hn':(N:RR)<=(n:RR):=by exact_mod_cast hn
     have hx:‖x‖<=(n:RR)+1:=by linarith [l1 ‖x‖ ‖y‖]
     have hy:‖y‖<=(n:RR)+1:=by linarith [lMR ‖x‖ ‖y‖]
     dsimp only;rw[wC (by positivity) hx,wC (by positivity) hy];ring
   have p7:=integral_prod _ hb;dsimp only [uncurry] at p7;rw[<- p7];refine hf.congr λ n=>?_;have m:Ig (λ p:R3 × R3=>q1 ((n:RR)+1) p.1*q1 ((n:RR)+1) p.2*G t p.1 p.2) (volume.prod vl):=g.mono' ((((q4 _).cn.comp c1).mul ((q4 _).cn.comp c2)).mul D).aM (aA _ (H t e n));exact integral_prod _ m
 have hg:∀ z:R3,|(4/3)*qs J Rm δ z|<=4*hk:=λ z=>by rw[<- wf hJ hRm hδ z,<- qZ hδ z,aM,aO (by norm_num)];have h1:=(f2 (λ j=>qk J Rm δ j j z) fU).trans (fL λ j _=>(pe j j j z).2.1);simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at h1;push_cast at h1;linarith
 have hh:∀ z:R3,|qd J Rm (q7 δ z)|<=(J-1)⁻¹/δ:=λ z=>by
  have h1:=wP (Rm:=Rm) hJ (qo hδ z);have ho:δ<=q7 δ z:=vg hδ.le z;exact h1.trans (dL (iV (by linarith)) hδ ho)
 set U:RR:=3*E/(4*π^2*M^2);set hm:RR:=4096*(3*E)^3;have d:∀ t∈Icc a b,Ig (λ x=>‖q0 s hM t x‖^2) vl /\ Ig (λ x=>‖q0 s hM t x‖^6) vl /\ Ig (g2 (q0 s hM t)) vl /\ (∫ x,‖q0 s hM t x‖^2<=U) /\ (∫ x,‖q0 s hM t x‖^6<=hm) /\ (∫ x,g2 (q0 s hM t) x<=3*E):=λ t e=>qX hE hM s hE_bd (h2 e);have S:AM (λ t=>∫ x,‖q0 s hM t x‖^2) (volume.restrict (Icc a b)):=qn hla hbl (hj.n.pow 2);have hp:AM (λ t=>∫ x,‖q0 s hM t x‖^6) (volume.restrict (Icc a b)):=qn hla hbl (hj.n.pow 6);have hu:AM (λ t=>∫ x,g2 (q0 s hM t) x) (volume.restrict (Icc a b)):=qn hla hbl (continuousOn_finset_sum fU λ j _=>(hi j).n.pow 2);have Y:CO (λ q:(RR × R3) × R3=>(q.1.1,q.1.2)) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=c1.cO;have p4:CO (λ q:(RR × R3) × R3=>(q.1.1,q.2)) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((c1.comp c1).prodMk c2).cO;have w:CO (λ q:(RR × R3) × R3=>q.1.2-q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((c2.comp c1).sub c2).cO;have R:=hj.comp Y (λ q hq=>hq.1);have L:=hj.comp p4 (λ q hq=>⟨hq.1.1,mU _⟩);have h6:Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2)):=by
  have h1:=h (λ t x y=>qh J Rm δ (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) (λ t x=>hc*‖q0 s hM t x‖^2) (λ t y=>‖q0 s hM t y‖^2) (((Q.cC w).mul (R.n.pow 2)).mul (L.n.pow 2)) (λ t _ x y=>by
    rw[aM,aM,aO (sN ‖q0 s hM t x‖),aO (sN ‖q0 s hM t y‖)];exact mR (mR (p8 _) (sN _)) (sN _))
   (λ _ _ _ _=>⟨by positivity,sN _⟩)
   (λ t e=>⟨(d t e).1.const_mul _,(d t e).1⟩)
   ((iOC (C:=hc*U*U) (hs:=mIL.ne)).mono' ((S.const_mul hc).congr (aA _ λ t=>(iCM _ _).symm) |>.mul S) (by
     filter_upwards [aR mI] with t e;rw[iCM,rN (mN (mN T (iNn λ _=>sN _)) (iNn λ _=>sN _))];exact mul_le_mul (mL (d t e).2.2.2.1 T) (d t e).2.2.2.1 (iNn λ _=>sN _) (by positivity)))
  refine h1.congr λ n=>?_;congr 1;ext t;congr 1;ext x;congr 1;ext y;ring
 have h8:Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*((4/3)*qs J Rm δ (x-y))*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,(4/3)*qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)):=by
  have hv:Cn (qs J Rm δ):=by
   have pd:qs J Rm δ=λ z=>∑ j,qk J Rm δ j j z:=funext λ z=>by rw[<- wf hJ hRm hδ z,qZ hδ z]
   rw[pd];exact cS fU λ j _=>(qr hJ hRm hδ j j).continuous
  have h1:=h (λ t x y=>(4/3)*qs J Rm δ (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (λ t x=>(4*hk)*‖q0 s hM t x‖^6) (λ t y=>‖q0 s hM t y‖^2) ((((cOC (c:=(4/3:RR))).mul (hv.cC w)).mul (R.n.pow 6)).mul (L.n.pow 2)) (λ t _ x y=>by
    rw[aM,aM,aO (pN (nN (q0 s hM t x)) 6),aO (sN ‖q0 s hM t y‖)];exact mR (mR (hg _) (pN (nN _) 6)) (sN _))
   (λ _ _ _ _=>⟨by positivity,sN _⟩)
   (λ t e=>⟨(d t e).2.1.const_mul _,(d t e).1⟩)
   ((iOC (C:=4*hk*hm*U) (hs:=mIL.ne)).mono' ((hp.const_mul (4*hk)).congr (aA _ λ t=>(iCM _ _).symm) |>.mul S) (by
     filter_upwards [aR mI] with t e;rw[iCM,rN (mN (mN (by positivity) (iNn λ _=>by positivity)) (iNn λ _=>sN _))];exact mul_le_mul (mL (d t e).2.2.2.2.1 (by positivity)) (d t e).2.2.2.1 (iNn λ _=>sN _) (by positivity)))
  refine h1.congr λ n=>?_;congr 1;ext t;congr 1;ext x;congr 1;ext y;ring
 have h9:Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2)):=by
  have p1:Cn (λ z:R3=>|qd J Rm (q7 δ z)|):=(ContinuousOn.comp_continuous (λ r hr=>(w3 J hRm hr).continuousAt.continuousWithinAt) (qL hδ).cn (λ z=>qo hδ z)).abs;have hw:CO (λ q:(RR × R3) × R3=>g2 (q0 s hM q.1.1) q.1.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=
   continuousOn_finset_sum fU λ j _=>((hi j).comp Y (λ q hq=>hq.1)).n.pow 2
  set X:RR:=(J-1)⁻¹/δ;have P:0<=X:=dN (iV (by linarith)) hδ.le;have h1:=h (λ t x y=>|qd J Rm (q7 δ (x-y))| * g2 (q0 s hM t) x*‖q0 s hM t y‖^2) (λ t x=>X*g2 (q0 s hM t) x) (λ t y=>‖q0 s hM t y‖^2) (((p1.cC w).mul hw).mul (L.n.pow 2)) (λ t _ x y=>by
    rw[aM,aM,abs_abs,aO (qq _ _),aO (sN ‖q0 s hM t y‖)];exact mR (mR (hh _) (qq _ _)) (sN _))
   (λ t _ x _=>⟨mN P (qq _ _),sN _⟩)
   (λ t e=>⟨(d t e).2.2.1.const_mul _,(d t e).1⟩)
   ((iOC (C:=X*(3*E)*U) (hs:=mIL.ne)).mono' ((hu.const_mul X).congr (aA _ λ t=>(iCM _ _).symm) |>.mul S) (by
     filter_upwards [aR mI] with t e;rw[iCM,rN (mN (mN P (iNn λ _=>qq _ _)) (iNn λ _=>sN _))];exact mul_le_mul (mL (d t e).2.2.2.2.2 P) (d t e).2.2.2.1 (iNn λ _=>sN _) (by positivity)))
  refine h1.congr λ n=>?_;congr 1;ext t;congr 1;ext x;congr 1;ext y;ring
 have v:∀ z k,|(q9 J Rm δ z).ofLp k|<=1:=λ z k=>(by simpa [rA] using PiLp.norm_apply_le (q9 J Rm δ z) k:|(q9 J Rm δ z).ofLp k|<=‖q9 J Rm δ z‖).trans (z2 hJ hRm hδ z);have hd:CO (λ q:(RR × R3) × R3=>wy (q9 J Rm δ) (q0 s hM q.1.1) (qf s hM q.1.1) q.1.2 q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((L.n.pow 2).mul (continuousOn_finset_sum fU λ k _=>((q8 hJ hRm hδ k).cn.cC w).mul (Complex.continuous_re.cC ((((hz k).comp Y (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC R)).sub (((hi k).comp Y (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC (ha.comp Y (λ q hq=>hq.1)))))))).congr λ _ _=>rfl;have h5:Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y)):=h (λ t x y=>wy (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) pb p9 hd (λ t e x y=>(W (q9 J Rm δ) v t e x y).1) (λ t e x y=>⟨(I t e x y).1,(I t e x y).2.1⟩) (λ t e=>⟨(F t e).1,(F t e).2.1⟩) h3;have he:CO (λ q:(RR × R3) × R3=>wp (q9 J Rm δ) (q0 s hM q.1.1) (qf s hM q.1.1) q.1.2 q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((Complex.continuous_im.cC ((ha.comp p4 (λ q hq=>⟨hq.1.1,mU _⟩)).mul (Complex.continuous_conj.cC L))).mul (continuousOn_finset_sum fU λ k _=>((q8 hJ hRm hδ k).cn.cC w).mul (Complex.continuous_im.cC (((hi k).comp Y (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC R))))).congr λ _ _=>rfl;have h7:Tendsto (λ n:ℕ=>∫ t in Icc a b,∫ x,∫ y,q1 ((n:RR)+1) x*q1 ((n:RR)+1) y*wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y)):=h (λ t x y=>wp (q9 J Rm δ) (q0 s hM t) (qf s hM t) x y) pc pa he (λ t e x y=>(W (q9 J Rm δ) v t e x y).2) (λ t e x y=>⟨(I t e x y).2.2.1,(I t e x y).2.2.2⟩) (λ t e=>⟨(F t e).2.2.1,(F t e).2.2.2⟩) h4;have Z:Tendsto (λ n:ℕ=>2*(b-a)*V/((n:RR)+1)) atTop (𝓝 0):=by
  have p5:Tendsto (λ n:ℕ=>((n:RR)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds);simpa [div_eq_mul_inv] using p5.const_mul (2*(b-a)*V)
 have hL:=h6.add h8;have hR:=(((tendsto_const_nhds (x:=4*√(3*E)*η^2*(M^(-3:ℤ)+K)).add (h9.const_mul 8)).add (h5.const_mul 2)).sub (h7.const_mul 4)).add Z;rw[add_zero] at hR;exact le_of_tendsto_of_tendsto hL hR (oF p0)
end
end OMA.FLIMH1
namespace OMA.FLIMH1
noncomputable section
open Metric Function OMA.CA
open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical
open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3
open scoped ENNReal NNReal BigOperators ContDiff Laplacian
lemma wq {a b:RR} (e:0<=a) (d:0<=b):a*b<=1+a^2+b^3:=by
 by_cases ha1:a<=1
 ·have h1:a*b<=b:=mL1L d ha1
  have h2:b<=1+b^3:=by
   by_cases hb1:b<=1
   ·linarith [pN d 3]
   ·push Not at hb1
    have:1<=b^2:=(by nlinarith);nlinarith
  linarith [sN a]
 ·push Not at ha1
  rcases le_total a (b^2) with h | h
  ·have:a*b<=b^3:=by nlinarith
   linarith [sN a]
  ·have c:b<=a:=by nlinarith
   have:a*b<=a^2:=by rw[sq];exact mL c e
   linarith [pN d 3]
lemma wA {Rm:RR} (hp:0 < Rm) (h:SW R3 CC):
  let δs:ℕ->RR:=λ k=>min (Rm/2) ((k:RR)+1)⁻¹
  (∀ k:ℕ,0<=∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖(h:C3) x‖^2*‖(h:C3) y‖^2) /\
  (∀ k:ℕ,∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖(h:C3) x‖^2*‖(h:C3) y‖^2 <= 8*π*∫ x,‖(h:C3) x‖^4) /\
  Tendsto (λ k:ℕ=>∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖(h:C3) x‖^2*‖(h:C3) y‖^2) atTop (𝓝 (8*π*∫ x,‖(h:C3) x‖^4)):=by
 intro δs;have g:∀ k:ℕ,0<δs k:=λ k=>lt_min (by positivity) (by positivity);have t:Tendsto δs atTop (𝓝 0):=by refine squeeze_zero (λ k=>(g k).le) (λ k=>min_le_right _ _) ?_;exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have b:∀ q > (0:RR),∀ z:R3,0<=qa q z:=λ q hδ z=>by unfold qa;exact dN (by positivity) (pN (qo hδ z).le 7)
 have m:∀ q > (0:RR),Cn (qa q):=λ q hδ=>by unfold qa;exact cC.div ((qL hδ).cn.pow 7) λ z=>(pP (qo hδ z) 7).ne'
 have d:∀ q > (0:RR),Integrable (qa q) vl:=λ q hδ=>by
  have v:Integrable (qa 1) vl:=by
   have h0:Integrable (λ w:R3=>(1+‖w‖)^(-7:RR)) vl:=by simpa [Real.rpow_neg (by positivity:(0:ℝ)<=1+‖(_:R3)‖)] using integrable_one_add_norm (E:=R3) (r:=7) (by simp[R3];norm_num)
   refine (h0.const_mul (15*(2:RR)^7)).mono' (m 1 one_pos).aM (aA _ λ w=>?_);rw[rN (b 1 one_pos w)];unfold qa q7;have hj:(1+‖w‖)/2<=√(‖w‖^2+1^2):=by rw[Real.le_sqrt (by positivity) (by positivity)];nlinarith [sN (‖w‖-1)]
   have h5:((1+‖w‖)/2)^7<=(√(‖w‖^2+1^2))^7:=pL (by positivity) hj 7;rw[div_pow,one_pow] at h5;have v:15*1^4/(√(‖w‖^2+1^2))^7<=15/((1+‖w‖)^7/(2:RR)^7):=by simp only[one_pow,mul_one];exact dL (by norm_num) (by positivity) h5
   refine v.trans_eq ?_;rw[div_div_eq_mul_div,Real.rpow_neg (by positivity),
    show (7:RR)=((7:ℕ):RR) by norm_num,rC,div_eq_mul_inv]
  have hg:∀ w:R3,qa q (q • w)=q^(-3:RR)*qa 1 w:=λ w=>by
   unfold qa q7;have hr:√(‖q • w‖^2+q^2)=q*√(‖w‖^2+1^2):=by
    rw[norm_smul,rN hδ.le,mul_pow,
     show q^2*‖w‖^2+q^2=q^2*(‖w‖^2+1^2) by ring,
     Real.sqrt_mul (sN q),rSqS hδ.le]
   rw[hr,mul_pow];have h3:q^(-3:RR)=(q^3)⁻¹:=by rw[Real.rpow_neg hδ.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rC]
   rw[h3];simp only[one_pow,mul_one];field_simp [hδ.ne']
  have h9:Integrable (λ z:R3=>qa 1 (q⁻¹ • z)) vl:=v.comp_smul (inv_ne_zero hδ.ne');refine (h9.const_mul (q^(-3:RR))).congr (aA _ λ z=>?_);have X:z=q • (q⁻¹ • z):=by rw[smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  conv_rhs=>rw[X]
  exact (hg (q⁻¹ • z)).symm
 have s:∀ r > (0:RR),Tendsto (λ k:ℕ=>∫ z in cB (0:R3) r,qa (δs k) z) atTop (𝓝 (8*π)):=λ r hr=>by
  have I:∀ k:ℕ,∫ z in cB (0:R3) r,qa (δs k) z = ∫ w:R3,(cB (0:R3) (r/δs k)).indicator (qa 1) w:=λ k=>by
   have a:=g k;rw[<- integral_indicator mB];have v:=Measure.integral_comp_smul_of_nonneg (μ:=vl) (f:=(cB (0:R3) r).indicator (qa (δs k))) (δs k) (hR:=a.le);rw[show Module.finrank ℝ R3=3 by simp[R3],sE] at v
   have h8:∫ z,(cB (0:R3) r).indicator (qa (δs k)) z = (δs k)^3*∫ w:R3,(cB (0:R3) r).indicator (qa (δs k)) (δs k • w):=by rw[v];field_simp [a.ne']
   rw[h8,<- iCM];refine integral_congr_ae (aA _ λ w=>?_);dsimp only;have Q:δs k • w∈cB (0:R3) r↔w∈cB (0:R3) (r/δs k):=by simp only[mmC,dZR,norm_smul,rN a.le,le_div_iff₀' a]
   by_cases H:w∈cB (0:R3) (r/δs k)
   ·rw[s1 (Q.mpr H),s1 H]
    unfold qa q7;have hh:√(‖δs k • w‖^2+δs k^2)=δs k*√(‖w‖^2+1^2):=by
     rw[norm_smul,rN a.le,mul_pow,
      show δs k^2*‖w‖^2+δs k^2=δs k^2*(‖w‖^2+1^2) by ring,
      Real.sqrt_mul (sN _),rSqS a.le]
    rw[hh,mul_pow];field_simp [a.ne']
   ·rw[s0 (mt Q.mp H),s0 H,mul_zero]
  simp_rw [I];rw[<- w7 one_pos];refine tD (qa 1) ?_ (d 1 one_pos) ?_ ?_
  ·intro k;exact (m 1 one_pos).aM.indicator mB
  ·intro k;refine aA _ λ w=>?_
   rw[rN (Set.indicator_nonneg (λ _ _=>b 1 one_pos _) w)]
   by_cases H:w∈cB (0:R3) (r/δs k)
   ·rw[s1 H]
   ·rw[s0 H];exact b 1 one_pos w
  ·refine aA _ λ w=>?_
   have ha:Tendsto (λ k:ℕ=>r/δs k) atTop atTop:=Tendsto.const_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ t (oF λ k=>g k)));refine tendsto_const_nhds.congr' ((ha.eventually_ge_atTop ‖w‖).mono λ k hk=>?_);have H:w∈Metric.closedBall (0:R3) (r/δs k):=by simpa [mmC,dZR] using hk
   exact (s1 H _).symm
 let e:R3->RR:=λ z=>∫ x,‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2;have D:e 0=∫ x,‖(h:C3) x‖^4:=by dsimp only [e];congr 1;ext x;rw[sub_zero];ring
 have c:∀ z:R3,0<=e z/\e z<=e 0:=λ z=>by
  refine ⟨iNn λ x=>by positivity,?_⟩
  have V:Integrable (λ x:R3=>‖(h:C3) x‖^4) vl:=sIP h 4 (by norm_num);have G:Integrable (λ x:R3=>‖(h:C3) (x-z)‖^4) vl:=V.comp_sub_right z;have h7:∀ x:R3,‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2 <= (1/2)*‖(h:C3) x‖^4+(1/2)*‖(h:C3) (x-z)‖^4:=λ x=>by nlinarith [sN (‖(h:C3) x‖^2-‖(h:C3) (x-z)‖^2)]
  have u:Integrable (λ x:R3=>‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2) vl:=((V.const_mul (1/2)).add (G.const_mul (1/2))).mono' ((h.cn.n.pow 2).mul ((h.cn.comp (c0.sub cC)).n.pow 2)).aM (aA _ λ x=>by rw[rN (by positivity)];exact h7 x)
  calc
   e z<=∫ x,((1/2)*‖(h:C3) x‖^4+(1/2)*‖(h:C3) (x-z)‖^4):=
     iE u ((V.const_mul _).add (G.const_mul _)) h7
   _=(1/2)*(∫ x,‖(h:C3) x‖^4)+(1/2)*∫ x,‖(h:C3) (x-z)‖^4:=by rw[iA (V.const_mul _) (G.const_mul _),iCM,iCM]
   _=e 0:=by rw[integral_sub_right_eq_self (λ x=>‖(h:R3->ℂ) x‖^4) z,D];ring
 have j:Cn e:=by
  obtain ⟨Ch,hn⟩:=h.decay' 0 0;have hCh':∀ x,‖(h:C3) x‖<=max Ch 0:=λ x=>by
   have v:=hn x;rw[pow_zero,one_mul,nIF0] at v;exact v.trans (l1 _ _)
  have h2:Integrable (λ x:R3=>‖(h:C3) x‖^2) vl:=sIP h 2 (by norm_num);refine continuous_of_dominated (bound:=λ x=>(max Ch 0)^2*‖(h:C3) x‖^2) ?_ ?_ (h2.const_mul _) ?_
  ·intro z;exact ((h.cn.n.pow 2).mul ((h.cn.comp (c0.sub cC)).n.pow 2)).aM
  ·intro z;refine aA _ λ x=>?_
   rw[rN (by positivity),mul_comm ((max Ch 0)^2)];exact mL (pL (nN _) (hCh' _) 2) (sN _)
  ·exact aA _ λ x=>cC.mul ((h.cn.comp (cC.sub c0)).n.pow 2)
 have h6:∀ k:ℕ,∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖(h:C3) x‖^2*‖(h:C3) y‖^2 = ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z:=λ k=>by
  have a:=g k;have L:∀ x:R3,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖(h:C3) x‖^2*‖(h:C3) y‖^2 = ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*(‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2):=λ x=>by
   have Z:{y:R3 | ‖x-y‖<=Rm/2}=(λ y:R3=>x-y) ⁻¹' cB (0:R3) (Rm/2):=by ext y;simp[mmC,dZR]
   have hm:MsS ((λ y:R3=>x-y) ⁻¹' cB (0:R3) (Rm/2)):=mB.preimage (cC.sub c0).ms;rw[Z,<- integral_indicator hm,<- integral_indicator mB];have v:=integral_sub_left_eq_self (λ z:R3=>(cB (0:R3) (Rm/2)).indicator (λ z=>qa (δs k) z*(‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2)) z) vl x;rw[<- v];refine integral_congr_ae (aA _ λ y=>?_)
   by_cases hy:x-y∈cB (0:R3) (Rm/2)
   ·have hy':y∈(λ y:R3=>x-y) ⁻¹' cB (0:R3) (Rm/2):=hy
    dsimp only;rw[s1 hy',s1 hy,sub_sub_cancel];ring
   ·have hy':y∉(λ y:R3=>x-y) ⁻¹' cB (0:R3) (Rm/2):=hy
    dsimp only;rw[s0 hy',s0 hy]
  simp_rw [L];have T:Integrable (λ p:R3 × R3=>qa (δs k) p.2*(‖(h:C3) p.1‖^2*‖(h:C3) (p.1-p.2)‖^2)) (volume.prod (volume.restrict (cB (0:R3) (Rm/2)))):=by
   rw[integrable_prod_iff' (by
    exact (((m (δs k) a).comp c2).mul (((h.cn.comp c1).n.pow 2).mul ((h.cn.comp (c1.sub c2)).n.pow 2))).aM)]
   refine ⟨aA _ λ z=>?_,?_⟩
   ·have V:Integrable (λ x:R3=>‖(h:C3) x‖^4) vl:=sIP h 4 (by norm_num)
    have G:=V.comp_sub_right z;have hi:Integrable (λ x:R3=>‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2) vl:=((V.const_mul (1/2)).add (G.const_mul (1/2))).mono' ((h.cn.n.pow 2).mul ((h.cn.comp (c0.sub cC)).n.pow 2)).aM (aA _ λ x=>by rw[rN (by positivity)];dsimp only [Pi.add_apply];nlinarith [sN (‖(h:C3) x‖^2-‖(h:C3) (x-z)‖^2)])
    exact hi.const_mul (qa (δs k) z)
   ·have hl:(λ z:R3=>∫ x,‖qa (δs k) z*(‖(h:C3) x‖^2*‖(h:C3) (x-z)‖^2)‖) = λ z=>qa (δs k) z*e z:=by
     ext z;rw[<- iCM];congr 1;ext x;exact rN (mN (b _ a z) (by positivity))
    rw[hl];refine ((d (δs k) a).iO.const_mul (e 0)).mono' ((m (δs k) a).mul j).aM.restrict (aA _ λ z=>?_);rw[rN (mN (b _ a z) (c z).1),mul_comm (e 0)];exact mL (c z).2 (b _ a z)
  rw[integral_integral_swap T];refine sICF mB λ z _=>iCM _ _
 simp_rw [h6];refine ⟨λ k=>sIN mB λ z _=>mN (b _ (g k) z) (c z).1,λ k=>?_,?_⟩
 ·have a:=g k
  have u:I0 (λ z:R3=>qa (δs k) z*e z) (cB (0:R3) (Rm/2)) vl:=((d (δs k) a).iO.const_mul (e 0)).mono' ((m (δs k) a).mul j).aM.restrict (aA _ λ z=>by rw[rN (mN (b _ a z) (c z).1),mul_comm (e 0)];exact mL (c z).2 (b _ a z))
  calc
   ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z
    <= ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e 0:=
     sM u ((d (δs k) a).iO.mul_const (e 0)) mB
      λ z _=>mL (c z).2 (b _ a z)
   _=(∫ z in cB (0:R3) (Rm/2),qa (δs k) z)*e 0:=integral_mul_const _ _
   _<=(∫ z,qa (δs k) z)*e 0:=
     mR (setIntegral_le_integral (d (δs k) a) (aA _ λ z=>b _ a z)) (c 0).1
   _=8*π*∫ x,‖(h:R3->ℂ) x‖^4:=by rw[w7 a,D]
 ·
  rw[<- D,Metric.tendsto_atTop];intro A ho;obtain ⟨C,R,S⟩:=Metric.continuousAt_iff.mp j.continuousAt (A/(16*π)) (by positivity);set r:RR:=min (Rm/2) (C/2);have J:0<r:=lt_min (by positivity) (by positivity);have F:r<=Rm/2:=min_le_left _ _;have B:∀ z∈cB (0:R3) r,|e z-e 0|<=A/(16*π):=λ z X=>by
   have v:dist z 0 < C:=by
    have:dist z 0<=r:=Metric.mem_closedBall.mp X
    linarith [min_le_right (Rm/2) (C/2)]
   have h2:=S v;rw[Real.dist_eq] at h2;exact h2.le
  have K:=s r J;obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp K (A/(2*(e 0+1))) (by have:=(c 0).1;positivity);refine ⟨N,λ k hk=>?_⟩;have a:=g k;have P:8*π - A/(2*(e 0+1))<∫ z in cB (0:R3) r,qa (δs k) z:=by
   have v:=hN k hk;rw[Real.dist_eq,abs_lt] at v;linarith
  have M:∫ z in cB (0:R3) r,qa (δs k) z<=8*π:=by rw[<- w7 a];exact setIntegral_le_integral (d (δs k) a) (aA _ λ z=>b _ a z)
  have hb:∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z<=8*π*e 0:=by
   have u:I0 (λ z:R3=>qa (δs k) z*e z) (cB (0:R3) (Rm/2)) vl:=((d (δs k) a).iO.const_mul (e 0)).mono' ((m (δs k) a).mul j).aM.restrict (aA _ λ z=>by rw[rN (mN (b _ a z) (c z).1),mul_comm (e 0)];exact mL (c z).2 (b _ a z))
   calc
    ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z
     <= ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e 0:=
      sM u ((d (δs k) a).iO.mul_const (e 0)) mB
       λ z _=>mL (c z).2 (b _ a z)
    _=(∫ z in cB (0:R3) (Rm/2),qa (δs k) z)*e 0:=integral_mul_const _ _
    _<=8*π*e 0:=by
      rw[<- w7 a]
      exact mR (setIntegral_le_integral (d (δs k) a) (aA _ λ z=>b _ a z)) (c 0).1
  have hf:8*π*e 0-A<∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z:=by
   have u:I0 (λ z:R3=>qa (δs k) z*e z) (cB (0:R3) (Rm/2)) vl:=((d (δs k) a).iO.const_mul (e 0)).mono' ((m (δs k) a).mul j).aM.restrict (aA _ λ z=>by rw[rN (mN (b _ a z) (c z).1),mul_comm (e 0)];exact mL (c z).2 (b _ a z))
   have Y:∫ z in cB (0:R3) r,qa (δs k) z*e z <= ∫ z in cB (0:R3) (Rm/2),qa (δs k) z*e z:=setIntegral_mono_set u (aA _ λ z=>mN (b _ a z) (c z).1) (oF (Metric.closedBall_subset_closedBall F));have U:(e 0-A/(16*π))*(∫ z in cB (0:R3) r,qa (δs k) z) <= ∫ z in cB (0:R3) r,qa (δs k) z*e z:=by
    rw[<- iCM];refine sM ((d (δs k) a).iO.const_mul _) (u.mono_set (Metric.closedBall_subset_closedBall F)) mB λ z X=>?_;have v:e 0-A/(16*π)<=e z:=by linarith [(abs_le.mp (B z X)).1]
    rw[mul_comm (qa (δs k) z)];exact mR v (b _ a z)
   have he:(A/(16*π))*(∫ z in cB (0:R3) r,qa (δs k) z)<=A/2:=by
    calc
     (A/(16*π))*(∫ z in cB (0:R3) r,qa (δs k) z)
      <= (A/(16*π))*(8*π):=mL M (by positivity)
     _=A/2:=by field_simp [Real.pi_pos.ne'];ring
   have hd:e 0*(8*π - A/(2*(e 0+1)))<=e 0*∫ z in cB (0:R3) r,qa (δs k) z:=mL P.le (c 0).1;have hc:e 0*(A/(2*(e 0+1))) < A/2:=by
    have W:=(c 0).1;rw[mul_div_assoc',div_lt_div_iff₀ (by positivity) two_pos];nlinarith
   linarith
  rw[Real.dist_eq,abs_lt];exact ⟨by linarith,by linarith⟩
set_option maxHeartbeats 600000 in
lemma vr {l E M a b ρ:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (s:Sl l) (h4:-l<=a) (h5:b<=l) (h6:0<ρ) (h3:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E):I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2) (Icc a b) vl:=by
 have k:Icc a b ⊆ Icc (-l) l:=λ t g=>⟨h4.trans g.1,g.2.trans h5⟩;have h2:=(qu hl hE s h3 hM).1;set q:RR:=3*E/(4*π^2*M^2);have J:∀ (t:RR) (x':R3),∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2 = ∫ w in cB (0:R3) ρ,‖q0 s hM t (x'+w)‖^2:=λ t x'=>by
  have hm:MsS {y:R3 | ‖y-x'‖<=ρ}:=mLe (c0.sub cC).n.ms mC;have W:=measurePreserving_add_left (vl:Measure R3) x';rw[<- integral_indicator hm,<- integral_indicator mB,<- W.integral_comp (measurableEmbedding_addLeft x')];refine integral_congr_ae (aA _ λ w=>?_);dsimp only
  by_cases N:w∈cB (0:R3) ρ
  ·have hw':x'+w∈{y:R3 | ‖y-x'‖<=ρ}:=by simpa [mmC,dZR] using N
   rw[s1 hw',s1 N]
  ·have hw':x'+w∉{y:R3 | ‖y-x'‖<=ρ}:=by simpa [mmC,dZR] using N
   rw[s0 hw',s0 N]
 have B:∀ t∈Icc a b,Cn (λ x':R3=>∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2):=λ t g=>by
  simp_rw [J t];obtain ⟨h,R⟩:=ql s hM (k g);obtain ⟨Ch,h0⟩:=h.decay' 0 0;have hCh':∀ z,‖(h:C3) z‖<=max Ch 0:=λ z=>by
   have U:=h0 z;rw[pow_zero,one_mul,nIF0] at U;exact U.trans (l1 _ _)
  refine continuous_of_dominated (bound:=λ _=>(max Ch 0)^2) ?_ ?_ (iOC (hs:=measure_closedBall_lt_top.ne)) ?_
  ·intro x'
   have X:Cn (λ w:R3=>‖q0 s hM t (x'+w)‖^2):=by rw[R];exact (h.continuous.comp (cC.add c0)).norm.pow 2
   exact X.aM.restrict
  ·intro x';exact aA _ λ w=>by rw[rN (sN _),R];exact pL (nN _) (hCh' _) 2
  ·exact aA _ λ w=>by rw[R];exact (h.continuous.comp (c0.add cC)).norm.pow 2
 have G:∀ x':R3,CO (λ t:RR=>∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2) (Icc a b):=λ x'=>by
  simp_rw [J _ x'];have P:CO (λ p:RR × R3=>(p.1,x'+p.2)) (Icc a b ×ˢ univ):=(c1.prodMk (cC.add c2)).cO;have T:CO (λ p:RR × R3=>‖q0 s hM p.1 (x'+p.2)‖^2) (Icc a b ×ˢ univ):=(h2.comp P (λ p hp=>⟨k hp.1,mU _⟩)).n.pow 2;obtain ⟨M0,Y⟩:=(isCompact_Icc.prod (iB (0:R3) ρ)).exists_bound_of_continuousOn (T.mono (sP Subset.rfl (subset_univ _)));refine MeasureTheory.continuousOn_of_dominated (bound:=λ _=>max M0 0) ?_ ?_ (iOC (hs:=measure_closedBall_lt_top.ne)) ?_
  ·intro t g
   obtain ⟨h,R⟩:=ql s hM (k g);have X:Cn (λ w:R3=>‖q0 s hM t (x'+w)‖^2):=by rw[R];exact (h.continuous.comp (cC.add c0)).norm.pow 2
   exact X.aM.restrict
  ·intro t g;filter_upwards [aR mB] with w N
   exact (Y (t,w) ⟨g,N⟩).trans (l1 _ _)
  ·filter_upwards [aR mB] with w _
   exact vb (F:=λ t w=>‖q0 s hM t (x'+w)‖^2) T w
 have j:∀ t∈Icc a b,0<=(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2) /\ (⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2)<=q:=λ t g=>by
  have m:=qX hE hM s h3 (k g);have c:∀ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2<=q:=λ x'=>(setIntegral_le_integral m.1 (aA _ λ _=>sN _)).trans m.2.2.2.1;refine ⟨le_ciSup_of_le ⟨q,Set.forall_mem_range.mpr c⟩ (0:R3) (sIN (mLe (c0.sub cC).n.ms mC) λ _ _=>sN _),ciSup_le c⟩
 obtain ⟨D,I,e⟩:=TopologicalSpace.exists_countable_dense R3
 haveI:Countable D:=I.to_subtype
 have Z:Nonempty D:=by
  obtain ⟨d,hd⟩:=e.nonempty;exact ⟨⟨d,hd⟩⟩
 have v:∀ t∈Icc a b,(⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2) = ⨆ d:D,∫ y in {y:R3 | ‖y-d.1‖<=ρ},‖q0 s hM t y‖^2:=λ t g=>by
  have m:=qX hE hM s h3 (k g);have K:BddAbove (Set.range λ x':R3=>∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2):=⟨q,Set.forall_mem_range.mpr λ x'=>(setIntegral_le_integral m.1 (aA _ λ _=>sN _)).trans m.2.2.2.1⟩;have H:BddAbove (Set.range λ d:D=>∫ y in {y:R3 | ‖y-d.1‖<=ρ},‖q0 s hM t y‖^2):=K.mono (by rintro _ ⟨d,rfl⟩;exact ⟨d.1,rfl⟩);apply le_antisymm
  ·refine ciSup_le λ x'=>?_
   refine le_of_forall_pos_le_add λ ε hε=>?_;obtain ⟨δ,r,V⟩:=Metric.continuousAt_iff.mp (B t g).continuousAt ε hε;obtain ⟨d,A,S⟩:=Metric.dense_iff.mp e x' δ r;have U:=V (by simpa [mem_ball,dist_comm] using A);rw[Real.dist_eq,abs_lt] at U;have Q:=le_ciSup H ⟨d,S⟩;linarith
  ·exact ciSup_le λ d=>le_ciSup K d.1
 have x:AM (λ t=>⨆ d:D,∫ y in {y:R3 | ‖y-d.1‖<=ρ},‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=(AEMeasurable.iSup λ d:D=>((G d.1).aM mI).aemeasurable).aM;have L:AM (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=x.congr (by filter_upwards [aR mI] with t g;exact (v t g).symm);refine (iOC (C:=q) (hs:=mIL.ne)).mono' L ?_;filter_upwards [aR mI] with t g;rw[rN (j t g).1];exact (j t g).2
lemma kp (w:R3->RR) (r:RR) (x y:R3):(cB (0:R3) r).indicator w (x-y) = ({y:R3 | ‖x-y‖<=r}).indicator (λ y=>w (x-y)) y:=by
 by_cases hy:‖x-y‖<=r
 ·have b:x-y∈Metric.closedBall (0:R3) r:=by simpa [mmC,dZR] using hy
  have a:y∈{y:R3 | ‖x-y‖<=r}:=hy;rw[s1 b,s1 a]
 ·have b:x-y∉Metric.closedBall (0:R3) r:=by simpa [mmC,dZR] using hy
  have a:y∉{y:R3 | ‖x-y‖<=r}:=hy;rw[s0 b,s0 a]
lemma vj (w:R3->RR) (a b r:RR) (x y:R3):(cB (0:R3) r).indicator w (x-y)*a*b = ({y:R3 | ‖x-y‖<=r}).indicator (λ y=>w (x-y)*a*b) y:=by
 by_cases hy:‖x-y‖<=r
 ·have d:x-y∈Metric.closedBall (0:R3) r:=by simpa [mmC,dZR] using hy
  have c:y∈{y:R3 | ‖x-y‖<=r}:=hy;rw[s1 d,s1 c]
 ·have d:x-y∉Metric.closedBall (0:R3) r:=by simpa [mmC,dZR] using hy
  have c:y∉{y:R3 | ‖x-y‖<=r}:=hy;rw[s0 d,s0 c];ring
lemma kt (w:R3->RR) (a b g e:RR) (x y:R3):({z:R3 | g<‖z‖/\‖z‖<=e}).indicator w (x-y)*a*b = ({y:R3 | g<‖x-y‖/\‖x-y‖<=e}).indicator (λ y=>a*(w (x-y)*b)) y:=by
 by_cases hy:g<‖x-y‖/\‖x-y‖<=e
 ·have d:x-y∈{z:R3 | g<‖z‖/\‖z‖<=e}:=hy
  have c:y∈{y:R3 | g<‖x-y‖/\‖x-y‖<=e}:=hy;rw[s1 d,s1 c];ring
 ·have d:x-y∉{z:R3 | g<‖z‖/\‖z‖<=e}:=hy
  have c:y∉{y:R3 | g<‖x-y‖/\‖x-y‖<=e}:=hy;rw[s0 d,s0 c];ring
lemma qS (w f:R3->RR) (a r:RR) (x:R3):∫ y,(cB (0:R3) r).indicator w (x-y)*a*f y = ∫ y in {y:R3 | ‖x-y‖<=r},w (x-y)*a*f y:=by
 have b:MsS {y:R3 | ‖x-y‖<=r}:=mLe (cC.sub c0).n.ms mC;rw[<- integral_indicator b];exact integral_congr_ae (aA _ λ y=>vj w a (f y) r x y)
lemma wl (w f:R3->RR) (a d c:RR) (x:R3):∫ y,({z:R3 | d<‖z‖/\‖z‖<=c}).indicator w (x-y)*a*f y = a*∫ y in {y:R3 | d<‖x-y‖/\‖x-y‖<=c},w (x-y)*f y:=by
 have b:MsS {y:R3 | d<‖x-y‖/\‖x-y‖<=c}:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);rw[<- iCM,<- integral_indicator b];exact integral_congr_ae (aA _ λ y=>kt w a (f y) d c x y)
lemma zp {r:RR} (d:I0 (λ z:R3=>(1/‖z‖)^2) (cB (0:R3) r) vl) (x:R3):I0 (λ y:R3=>1+(1/‖x-y‖)^2) {y:R3 | ‖x-y‖<=r} vl /\ ∫ y in {y:R3 | ‖x-y‖<=r},(1+(1/‖x-y‖)^2)=∫ z in cB (0:R3) r,(1+(1/‖z‖)^2):=by
 have b:MsS {y:R3 | ‖x-y‖<=r}:=mLe (cC.sub c0).n.ms mC;have c:Ig ((cB (0:R3) r).indicator (λ z:R3=>1+(1/‖z‖)^2)) vl:=((iOC (hs:=measure_closedBall_lt_top.ne)).add d).integrable_indicator mB;have a:MeasurePreserving (λ y:R3=>x+(-y)) vl vl:=(measurePreserving_add_left (vl:Measure R3) x).comp (Measure.measurePreserving_neg (vl:Measure R3));refine ⟨(integrable_indicator_iff b).mp ((a.integrable_comp_of_integrable c).congr (aA _ λ y=>by change ((Metric.closedBall (0:R3) r).indicator (λ z:R3=>1+(1/‖z‖)^2)) (x+-y)=_;rw[<- sub_eq_add_neg];exact kp (λ z=>1+(1/‖z‖)^2) r x y)),?_⟩
 rw[<- integral_indicator b,<- integral_indicator mB,<- integral_sub_left_eq_self ((cB (0:R3) r).indicator (λ z:R3=>1+(1/‖z‖)^2)) vl x];exact integral_congr_ae (aA _ λ y=>(kp (λ z=>1+(1/‖z‖)^2) r x y).symm)
set_option maxHeartbeats 600000 in
lemma zG {l E M J₀ J Rm a b:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ₀:4<=J₀) (hJ:2*J₀<=J) (hRm:Rm=(Real.exp J*M)⁻¹) (s:Sl l) (hla:-l<=a) (hbl:b<=l) (hE_bd:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E):
  let R₀:RR:=Real.exp (J-J₀)*Rm;let c:ℕ->RR:=λ k=>min (Rm/2) ((k:RR)+1)⁻¹;let BI:RR:=∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*la J Rm (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
  0<=BI /\
  I0 (λ t:RR=>∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*la J Rm (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (Icc a b) vl /\
  (∀ k:ℕ,∀ z:R3,R₀<‖z‖ -> -(if R₀<‖z‖/\‖z‖<=M⁻¹ then (3*J₀+1)/((J-1)*‖z‖) else 0)<=(4/3)*qs J Rm (c k) z) /\
  Tendsto (λ k:ℕ=>∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) atTop (𝓝 BI):=by
 intro R₀ c BI;have ha:Icc a b ⊆ Icc (-l) l:=λ t T=>⟨hla.trans T.1,T.2.trans hbl⟩;have d:0 < Rm:=by rw[hRm];positivity
 have h0:0 < R₀:=by positivity
 have N:2<=J:=by linarith
 have p2:M⁻¹=Real.exp J*Rm:=by rw[hRm,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have D:∀ k:ℕ,0 < c k:=λ k=>lt_min (by positivity) (by positivity);have hy:∀ k:ℕ,c k<=Rm/2:=λ k=>min_le_left _ _;have I:Tendsto c atTop (𝓝 0):=squeeze_zero (λ k=>(D k).le) (λ k=>min_le_right _ _) (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds));have H:∀ k:ℕ,∀ z:R3,qs J Rm (c k) z = 2*ar J Rm (q7 (c k) z)/q7 (c k) z +qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2) +ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3:=λ k z=>by
  have hr:=qo (D k) z;have pi:=zx (c k) z;rw[kD N d (D k) z];have R:3/q7 (c k) z-‖z‖^2/q7 (c k) z^3=2/q7 (c k) z+(c k)^2/q7 (c k) z^3:=by field_simp [hr.ne'];nlinarith
  have h2:‖z‖^2/q7 (c k) z^2=1-(c k)^2/q7 (c k) z^2:=by field_simp [hr.ne'];linarith
  rw[R,h2];ring
 have h7:∀ k:ℕ,∀ z:R3,R₀<‖z‖ -> -(if R₀<‖z‖/\‖z‖<=M⁻¹ then (3*J₀+1)/((J-1)*‖z‖) else 0)<=(4/3)*qs J Rm (c k) z:=λ k z hgt=>by
  have h9:=D k;have m:=qo h9 z;have Q:0<‖z‖:=lt_trans h0 hgt
  by_cases hMle:‖z‖<=M⁻¹
  ·rw[if_pos ⟨hgt,hMle⟩,H k z]
   have po:0<=ar J Rm (q7 (c k) z):=zu N _;have R:0<=2*ar J Rm (q7 (c k) z)/q7 (c k) z:=(by positivity);have h2:0<=ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3:=by positivity
   have h3:-(J-1)⁻¹/‖z‖<=qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2):=by
    have pz:=wP (Rm:=Rm) N m;have h8:-(J-1)⁻¹/q7 (c k) z<=qd J Rm (q7 (c k) z):=by
     have:=(abs_le.mp pz).1;rw[neg_div];linarith
    have Z:1-(c k)^2/q7 (c k) z^2<=1:=by linarith [dN (sN (c k)) (sN (q7 (c k) z))]
    have pt:qd J Rm (q7 (c k) z)<=0:=v3 N m;have h6:‖z‖<=q7 (c k) z:=wh (c k) z;have u1:(J-1)⁻¹/q7 (c k) z<=(J-1)⁻¹/‖z‖:=dL (iV (by linarith)) Q h6
    calc
     -(J-1)⁻¹/‖z‖<=-(J-1)⁻¹/q7 (c k) z:=by rw[neg_div,neg_div];linarith
     _<=qd J Rm (q7 (c k) z):=h8
     _=qd J Rm (q7 (c k) z)*1:=(mul_one _).symm
     _<=qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2):=
       mul_le_mul_of_nonpos_left Z pt
   have h4:-((3*J₀+1)/((J-1)*‖z‖))<=(4/3)*(-(J-1)⁻¹/‖z‖):=by
    have pl:0 < J-1:=(by linarith);have pc:(4/3:RR)<=3*J₀+1:=by linarith
    have u2:(4/3)*((J-1)⁻¹/‖z‖)<=(3*J₀+1)/((J-1)*‖z‖):=by
     rw[show (3*J₀+1)/((J-1)*‖z‖)=(3*J₀+1)*((J-1)⁻¹/‖z‖) by field_simp [pl.ne',Q.ne']]
     exact mR pc (dN (iV pl.le) Q.le)
    rw[neg_div];linarith
   linarith
  ·push Not at hMle
   rw[if_neg (λ h=>not_lt.mpr h.2 hMle),neg_zero,kg N d h9 (p2 ▸ hMle.le),mul_zero]
 have e:∀ k:ℕ,∀ z:R3,z≠0->‖z‖<=R₀ -> 0<=qs J Rm (c k) z/\qs J Rm (c k) z<=3/‖z‖:=λ k z hz0 h5=>by
  have h9:=D k;have m:=qo h9 z;have Q:0<‖z‖:=norm_pos_iff.mpr hz0;have h6:‖z‖<=q7 (c k) z:=wh (c k) z;have Z:1-(c k)^2/q7 (c k) z^2<=1:=by linarith [dN (sN (c k)) (sN (q7 (c k) z))]
  have hu:0<=1-(c k)^2/q7 (c k) z^2:=by
   have:(c k)^2<=q7 (c k) z^2:=by unfold q7;rw[rS (by positivity)];linarith [sN ‖z‖]
   linarith [(div_le_one (pP m 2)).mpr this]
  constructor
  ·rw[H k z]
   have p1:2/(J-1)<=ar J Rm (q7 (c k) z):=by
    have p7:q7 (c k) z<=Real.exp (J-3)*Rm:=by
     have R:q7 (c k) z<=‖z‖+c k:=by unfold q7;rw[Real.sqrt_le_left (by positivity)];nlinarith [nN z,h9.le]
     have h2:R₀+Rm/2<=Real.exp (J-3)*Rm:=by
      dsimp only [R₀];have u5:Real.exp (J-J₀)+1/2<=Real.exp (J-3):=by
       have p9:J-J₀<=J-4:=(by linarith);have py:Real.exp (J-J₀)<=Real.exp (J-4):=Real.exp_le_exp.mpr p9;have pn:Real.exp (J-3)=Real.exp 1*Real.exp (J-4):=by rw[<- Real.exp_add];congr 1;ring
       have u4:1<=Real.exp (J-4):=Real.one_le_exp (by linarith);nlinarith [Real.exp_one_gt_d9]
      nlinarith
     linarith [hy k]
    by_cases hrm:q7 (c k) z<=Rm
    ·rw[show ar J Rm (q7 (c k) z)=1 by unfold ar;rw[if_pos hrm],div_le_one (by linarith)];linarith
    ·push Not at hrm
     rw[show ar J Rm (q7 (c k) z)=(J-1)⁻¹*∫ τ in Icc (Real.log (q7 (c k) z/Rm)) J,qe J τ by unfold ar;rw[if_neg (not_le.mpr hrm)]]
     have ho:Real.log (q7 (c k) z/Rm)<=J-3:=by rw[Real.log_le_iff_le_exp (div_pos m d),div_le_iff₀ d];exact p7
     have hz:Icc (J-3) (J-1) ⊆ Icc (Real.log (q7 (c k) z/Rm)) J:=λ τ hτ=>⟨ho.trans hτ.1,hτ.2.trans (by linarith)⟩;have hg:∀ τ∈Icc (J-3) (J-1),qe J τ=1:=λ τ hτ=>by unfold qe;rw[Real.smoothTransition.one_of_one_le (by linarith [hτ.1]),Real.smoothTransition.one_of_one_le (by linarith [hτ.2]),mul_one]
     have hp:(2:RR)<=∫ τ in Icc (Real.log (q7 (c k) z/Rm)) J,qe J τ:=by
      have R:∫ τ in Icc (J-3) (J-1),qe J τ=2:=by rw[sICF mI hg,setIntegral_const,sE,Measure.real,Real.volume_Icc,toR (by norm_num)];ring
      rw[<- R];exact setIntegral_mono_set ((qy J).cn.integrableOn_Icc) (aA _ λ τ=>w5 J τ) (oF hz)
     rw[div_eq_inv_mul];exact mL hp (iV (by linarith))
   have h8:-(J-1)⁻¹/q7 (c k) z<=qd J Rm (q7 (c k) z):=by
    have:=(abs_le.mp (wP (Rm:=Rm) N m)).1;rw[neg_div];linarith
   have pp:-(J-1)⁻¹/q7 (c k) z<=qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2):=h8.trans (by simpa [mul_one] using mul_le_mul_of_nonpos_left Z (v3 N m));have pu:4/((J-1)*q7 (c k) z)<=2*ar J Rm (q7 (c k) z)/q7 (c k) z:=by
    rw[show 4/((J-1)*q7 (c k) z)=2*(2/(J-1))/q7 (c k) z by field_simp [(by linarith:(J-1)≠0),m.ne'];ring]
    exact dLD (mL p1 (by norm_num)) m.le
   have u0:0<=ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3:=dN (mN (zu N _) (sN _)) (pN m.le 3);have R:-(J-1)⁻¹/q7 (c k) z=-(1/((J-1)*q7 (c k) z)):=by rw[neg_div,inv_eq_one_div,div_div]
   have u3:0<=3/((J-1)*q7 (c k) z):=dN (by norm_num) (mN (by linarith) m.le);have u6:4/((J-1)*q7 (c k) z)-1/((J-1)*q7 (c k) z)=3/((J-1)*q7 (c k) z):=(by ring);linarith
  ·rw[H k z]
   have p4:ar J Rm (q7 (c k) z)<=1:=zX N d _;have R:2*ar J Rm (q7 (c k) z)/q7 (c k) z<=2/‖z‖:=by
    calc
     2*ar J Rm (q7 (c k) z)/q7 (c k) z<=2/q7 (c k) z:=
       dLD (by linarith) m.le
     _<=2/‖z‖:=dL (by norm_num) Q h6
   have h2:qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2)<=0:=mul_nonpos_of_nonpos_of_nonneg (v3 N m) hu;have h3:ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3<=1/‖z‖:=by
    have p5:(c k)^2<=q7 (c k) z^2:=by unfold q7;rw[rS (by positivity)];linarith [sN ‖z‖]
    calc
     ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3
      <= 1*q7 (c k) z^2/q7 (c k) z^3:=
       dLD (mul_le_mul p4 p5 (sN _) zero_le_one) (pN m.le 3)
     _=1/q7 (c k) z:=by field_simp [m.ne']
     _<=1/‖z‖:=dL zero_le_one Q h6
   linarith [show 2/‖z‖+1/‖z‖=3/‖z‖ by ring]
 have hc:∀ z:R3,z≠0->Tendsto (λ k:ℕ=>qs J Rm (c k) z) atTop (𝓝 (la J Rm z)):=λ z hz0=>by
  have Q:0<‖z‖:=norm_pos_iff.mpr hz0;have P:Tendsto (λ k:ℕ=>q7 (c k) z) atTop (𝓝 ‖z‖):=by
   have pi:Tendsto (λ k:ℕ=>‖z‖^2+(c k)^2) atTop (𝓝 (‖z‖^2+0^2)):=tendsto_const_nhds.add (I.pow 2);simpa [q7,rSqS Q.le] using pi.sqrt
  have hv:ContinuousAt (ar J Rm) ‖z‖:=(wr N d Q).continuousAt;have pd:ContinuousAt (qd J Rm) ‖z‖:=(w3 J d Q).continuousAt;have ps:Tendsto (λ k:ℕ=>2*ar J Rm (q7 (c k) z)/q7 (c k) z) atTop (𝓝 (2*ar J Rm ‖z‖/‖z‖)):=((hv.tendsto.comp P).const_mul 2).div P Q.ne';have pr:Tendsto (λ k:ℕ=>qd J Rm (q7 (c k) z)*(1-(c k)^2/q7 (c k) z^2)) atTop (𝓝 (qd J Rm ‖z‖*(1-0^2/‖z‖^2))):=(pd.tendsto.comp P).mul (tendsto_const_nhds.sub ((I.pow 2).div (P.pow 2) (pP Q 2).ne'));have pq:Tendsto (λ k:ℕ=>ar J Rm (q7 (c k) z)*(c k)^2/q7 (c k) z^3) atTop (𝓝 (ar J Rm ‖z‖*0^2/‖z‖^3)):=((hv.tendsto.comp P).mul (I.pow 2)).div (P.pow 3) (pP Q 3).ne';have pg:=((ps.add pr).add pq).congr λ k=>(H k z).symm;have pf:2*ar J Rm ‖z‖/‖z‖+qd J Rm ‖z‖*(1-0^2/‖z‖^2)+ar J Rm ‖z‖*0^2/‖z‖^3=la J Rm z:=by
   unfold la qd qe
   by_cases h5:‖z‖<=Rm
   ·rw[if_pos h5]
    have ph:Real.smoothTransition (Real.log (‖z‖/Rm))=0:=Real.smoothTransition.zero_of_nonpos (Real.log_nonpos (dN Q.le d.le) ((div_le_one d).mpr h5));rw[ph];ring
   ·rw[if_neg h5];ring
  rwa [pf] at pg
 have S:I0 (λ z:R3=>(1/‖z‖)^2) (cB (0:R3) R₀) vl:=by refine ⟨((mC.div cN.ms).pow_const 2).aM,?_⟩;unfold HasFiniteIntegral;have R:∫⁻ z in cB (0:R3) R₀,‖(1/‖z‖)^2‖ₑ = ∫⁻ z in cB (0:R3) R₀,ENNReal.ofReal ((1/‖z‖)^2):=setLIntegral_congr_fun mB λ z _=>Real.enorm_eq_ofReal (sN _);rw[R];exact lt_of_le_of_lt (wE h0) ENNReal.ofReal_lt_top
 set g:RR:=∫ z in cB (0:R3) R₀,(1+(1/‖z‖)^2);set v:RR:=4096*(3*E)^3;have he:0<=g:=sIN mB λ _ _=>by positivity
 have A:∀ t∈Icc a b,Ig (λ x:R3=>‖q0 s hM t x‖^6) vl /\ ∫ x,‖q0 s hM t x‖^6<=v:=λ t T=>⟨(qX hE hM s hE_bd (ha T)).2.1,(qX hE hM s hE_bd (ha T)).2.2.2.2.1⟩;have G:∀ (w:R3->RR),Mb w->(∀ z:R3,z≠0->‖z‖<=R₀->0<=w z/\w z<=3/‖z‖) -> ∀ t∈Icc a b,0<=(∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) /\ (∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) <= 4*(g+v)*v:=λ w hwm hw t T=>by
  obtain ⟨h,hh⟩:=ql s hM (ha T);have V:∀ x:R3,0<=(∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) /\ (∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) <= 4*(g+v)*‖q0 s hM t x‖^6:=λ x=>by
   have K:MsS {y:R3 | ‖x-y‖<=R₀}:=mLe (cC.sub c0).n.ms mC;have B:∀ᵐ y ∂(volume.restrict {y:R3 | ‖x-y‖<=R₀}),x-y≠0/\‖x-y‖<=R₀:=by
    have hm:∀ᵐ y:R3 ∂vl,y≠x:=by rw[ae_iff];simp only[Classical.not_not,Set.setOf_eq_eq_singleton,measure_singleton]
    filter_upwards [ae_restrict_of_ae hm,aR K] with y hi hj;exact ⟨sub_ne_zero.mpr hi.symm,hj⟩
   have p8:0<=∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=integral_nonneg_of_ae (B.mono λ y ⟨R,h2⟩=>by have:=(hw (x-y) R h2).1;positivity)
   refine ⟨p8,?_⟩;obtain ⟨r,Y⟩:=zp S x;have U:I0 (λ y:R3=>(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6))
     {y:R3 | ‖x-y‖<=R₀} vl:=
    (r.add (A t T).1.iO).const_mul _
   have W:∀ᵐ y ∂(volume.restrict {y:R3 | ‖x-y‖<=R₀}),(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2 <= (4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=B.mono λ y ⟨R,h2⟩=>by
     have pe:=(hw (x-y) R h2).2;have hd:=wq (a:=1/‖x-y‖) (b:=‖q0 s hM t y‖^2) (by positivity) (sN _);have pb:(‖q0 s hM t y‖^2)^3=‖q0 s hM t y‖^6:=(by ring);rw[pb] at hd
     calc
      (4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
       <= (4/3)*(3/‖x-y‖)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by gcongr
      _=(4*‖q0 s hM t x‖^6)*((1/‖x-y‖)*‖q0 s hM t y‖^2):=by ring
      _<=(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=by
        have:=mL hd (by positivity:(0:RR)<=4*‖q0 s hM t x‖^6)
        linarith
   have hn:AM (λ y:R3=>(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (volume.restrict {y:R3 | ‖x-y‖<=R₀}):=((((hwm.comp (cC.sub c0).ms).aM.const_mul _).mul_const _).mul (by rw[hh];exact (h.continuous.norm.pow 2).aestronglyMeasurable)).restrict;have pa:I0 (λ y:R3=>(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)
     {y:R3 | ‖x-y‖<=R₀} vl:=
    U.mono' hn (by
     filter_upwards [B,W] with y ⟨R,h2⟩ h5;rw[rN (by have:=(hw (x-y) R h2).1;positivity)];exact h5)
   calc
    ∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
     <= ∫ y in {y:R3 | ‖x-y‖<=R₀},(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=
      integral_mono_ae pa U W
    _=(4*‖q0 s hM t x‖^6)*(g+∫ y in {y:R3 | ‖x-y‖<=R₀},‖q0 s hM t y‖^6):=by rw[iCM,iA r (A t T).1.integrableOn,Y]
    _<=(4*‖q0 s hM t x‖^6)*(g+v):=
      mL (add_le_add le_rfl
       ((setIntegral_le_integral (A t T).1 (aA _ λ _=>by positivity)).trans (A t T).2)) (by positivity)
    _=4*(g+v)*‖q0 s hM t x‖^6:=by ring
  refine ⟨iNn λ x=>(V x).1,?_⟩;have pj:AM (λ x:R3=>∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) vl:=by
   have X:AM (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*w z) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=by
    have R:Mb (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*w z) (p.1-p.2)):=((mC.mul hwm).indicator mB).comp (c1.sub c2).ms;exact ((R.aestronglyMeasurable.mul (by rw[hh];exact ((h.continuous.comp c1).norm.pow 6).aestronglyMeasurable)).mul (by rw[hh];exact ((h.continuous.comp c2).norm.pow 2).aestronglyMeasurable))
   refine X.integral_prod_right'.congr (aA _ λ x=>?_);have K:MsS {y:R3 | ‖x-y‖<=R₀}:=mLe (cC.sub c0).n.ms mC;dsimp only
   conv_rhs=>rw[<- integral_indicator K]
   refine integral_congr_ae (aA _ λ y=>?_);dsimp only;exact vj _ _ _ (R₀) x y
  have pk:Ig (λ x:R3=>∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) vl:=((A t T).1.const_mul (4*(g+v))).mono' pj (aA _ λ x=>by rw[rN (V x).1];exact (V x).2)
  calc
   ∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
    <= ∫ x,4*(g+v)*‖q0 s hM t x‖^6:=
     iE pk ((A t T).1.const_mul _) λ x=>(V x).2
   _=4*(g+v)*∫ x,‖q0 s hM t x‖^6:=iCM _ _
   _<=4*(g+v)*v:=
     mL (A t T).2 (mN (by norm_num) (aD he (by positivity)))
 have pm:=(qu hl hE s hE_bd hM).1;have hb:∀ (w:R3->RR),Mb w -> AM (λ t:RR=>∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*w (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=λ w hwm=>by
  have p6:(Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3) ⊆ (Icc (-l) l ×ˢ univ) ×ˢ univ:=sP (sP ha Subset.rfl) Subset.rfl;have pv:AM (λ q:(RR × R3) × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*w z) (q.1.2-q.2) *‖q0 s hM q.1.1 q.1.2‖^6*‖q0 s hM q.1.1 q.2‖^2) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
   have R:Mb (λ q:(RR × R3) × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*w z) (q.1.2-q.2)):=((mC.mul hwm).indicator mB).comp ((c2.comp c1).sub c2).ms;have h2:CO (λ q:(RR × R3) × R3=>‖q0 s hM q.1.1 q.1.2‖^6*‖q0 s hM q.1.1 q.2‖^2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((pm.comp c1.cO (λ q hq=>hq.1)).n.pow 6).mul ((pm.comp ((c1.comp c1).prodMk c2).cO (λ q hq=>⟨hq.1.1,mU _⟩)).n.pow 2);have pw:AM (λ q:(RR × R3) × R3=>‖q0 s hM q.1.1 q.1.2‖^6*‖q0 s hM q.1.1 q.2‖^2) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
    have hf:((volume.restrict (Icc a b)).prod (vl:Measure R3)).prod (vl:Measure R3) = (((vl:Measure RR).prod vl).prod vl).restrict ((Icc a b ×ˢ univ) ×ˢ univ):=by rw[<- Measure.prod_restrict,<- Measure.prod_restrict,Measure.restrict_univ]
    rw[hf];exact (h2.mono p6).aM ((mI.prod mUn).prod mUn)
   have p0:=R.aM.mul pw;exact p0.congr (aA _ λ q=>by dsimp only [Pi.mul_apply];ring)
  refine pv.integral_prod_right'.integral_prod_right'.congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (qS _ _ _ (R₀) x)
 have L:∀ z:R3,z≠0->‖z‖<=R₀->0<=la J Rm z/\la J Rm z<=3/‖z‖:=λ z hz0 h5=>by
  have Q:0<‖z‖:=norm_pos_iff.mpr hz0;refine ⟨wm hJ₀ hJ d h5,?_⟩;unfold la;have p4:ar J Rm ‖z‖<=1:=zX N d ‖z‖;refine dLD ?_ Q.le;split_ifs
  ·linarith
  ·have hk:0<=(J-1)⁻¹*Real.smoothTransition (Real.log (‖z‖/Rm)) *Real.smoothTransition (J-Real.log (‖z‖/Rm)):=by
    rw[mul_assoc];exact mN (iV (by linarith)) (w5 J _)
   linarith
 have p3:0<=BI:=sIN mI λ t T=>(G (la J Rm) (wN N d) L t T).1;have hx:I0 (λ t:RR=>∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*la J Rm (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (Icc a b) vl:=by refine (iOC (C:=4*(g+v)*v) (hs:=mIL.ne)).mono' (hb (la J Rm) (wN N d)) ?_;filter_upwards [aR mI] with t T;rw[rN (G (la J Rm) (wN N d) L t T).1];exact (G (la J Rm) (wN N d) L t T).2
 have F:∀ k:ℕ,Cn (qs J Rm (c k)):=λ k=>by
  have px:qs J Rm (c k)=λ z=>∑ j,qk J Rm (c k) j j z:=funext λ z=>by rw[<- wf N d (D k) z,qZ (D k) z]
  rw[px];exact cS fU λ j _=>(qr N d (D k) j j).continuous
 refine ⟨p3,hx,h7,?_⟩;refine tD (λ _=>4*(g+v)*v) (λ k=>hb (qs J Rm (c k)) (F k).ms) (iOC (hs:=mIL.ne)) (λ k=>by filter_upwards [aR mI] with t T;rw[rN (G (qs J Rm (c k)) (F k).measurable (e k) t T).1];exact (G (qs J Rm (c k)) (F k).ms (e k) t T).2) ?_
 filter_upwards [aR mI] with t T;obtain ⟨h,hh⟩:=ql s hM (ha T);refine tD (λ x=>4*(g+v)*‖q0 s hM t x‖^6) (λ k=>by
   have X:AM (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=by
    have R:Mb (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (p.1-p.2)):=((mC.mul (F k).ms).indicator mB).comp (c1.sub c2).ms;exact ((R.aestronglyMeasurable.mul (by rw[hh];exact ((h.continuous.comp c1).norm.pow 6).aestronglyMeasurable)).mul (by rw[hh];exact ((h.continuous.comp c2).norm.pow 2).aestronglyMeasurable))
   refine X.integral_prod_right'.congr (aA _ λ x=>?_);dsimp only;exact (qS _ _ _ (R₀) x))
  ((A t T).1.const_mul _) ?_ ?_
 ·intro k;refine aA _ λ x=>?_
  have K:MsS {y:R3 | ‖x-y‖<=R₀}:=mLe (cC.sub c0).n.ms mC;have B:∀ᵐ y ∂(volume.restrict {y:R3 | ‖x-y‖<=R₀}),x-y≠0/\‖x-y‖<=R₀:=by
   have hm:∀ᵐ y:R3 ∂volume,y≠x:=by rw[ae_iff];simp only[Classical.not_not,Set.setOf_eq_eq_singleton,measure_singleton]
   filter_upwards [ae_restrict_of_ae hm,aR K] with y hi hj;exact ⟨sub_ne_zero.mpr hi.symm,hj⟩
  have p8:0<=∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=integral_nonneg_of_ae (B.mono λ y ⟨R,h2⟩=>by have:=(e k (x-y) R h2).1;positivity)
  rw[rN p8];obtain ⟨r,Y⟩:=zp S x;have U:I0 (λ y:R3=>(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6))
    {y:R3 | ‖x-y‖<=R₀} vl:=(r.add (A t T).1.iO).const_mul _
  have W:∀ᵐ y ∂(volume.restrict {y:R3 | ‖x-y‖<=R₀}),(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2 <= (4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=B.mono λ y ⟨R,h2⟩=>by
    have pe:=(e k (x-y) R h2).2;have hd:=wq (a:=1/‖x-y‖) (b:=‖q0 s hM t y‖^2) (by positivity) (sN _);rw[show (‖q0 s hM t y‖^2)^3=‖q0 s hM t y‖^6 by ring] at hd
    calc
     (4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
      <= (4/3)*(3/‖x-y‖)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by gcongr
     _=(4*‖q0 s hM t x‖^6)*((1/‖x-y‖)*‖q0 s hM t y‖^2):=by ring
     _<=(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=by
       have:=mL hd (by positivity:(0:RR)<=4*‖q0 s hM t x‖^6);linarith
  have pa:I0 (λ y:R3=>(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2)
    {y:R3 | ‖x-y‖<=R₀} vl:=
   U.mono' ((((F k).comp (cC.sub c0)).const_mul _).mul_const _ |>.mul (by rw[hh];exact h.continuous.norm.pow 2)).aestronglyMeasurable.restrict (by filter_upwards [B,W] with y ⟨R,h2⟩ h5;rw[rN (by have:=(e k (x-y) R h2).1;positivity)];exact h5)
  calc
   ∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
    <= ∫ y in {y:R3 | ‖x-y‖<=R₀},(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=
     integral_mono_ae pa U W
   _=(4*‖q0 s hM t x‖^6)*(g+∫ y in {y:R3 | ‖x-y‖<=R₀},‖q0 s hM t y‖^6):=by rw[iCM,iA r (A t T).1.integrableOn,Y]
   _<=4*(g+v)*‖q0 s hM t x‖^6:=by
     have:=mL (add_le_add (le_rfl:g<=g)
      ((setIntegral_le_integral (A t T).1 (s:={y:R3 | ‖x-y‖<=R₀}) (aA _ λ _=>by positivity)).trans (A t T).2))
      (by positivity:(0:RR)<=4*‖q0 s hM t x‖^6)
     linarith [show 4*‖q0 s hM t x‖^6*(g+v)=4*(g+v)*‖q0 s hM t x‖^6 by ring]
 ·refine aA _ λ x=>?_
  have K:MsS {y:R3 | ‖x-y‖<=R₀}:=mLe (cC.sub c0).n.ms mC;have B:∀ᵐ y ∂(volume.restrict {y:R3 | ‖x-y‖<=R₀}),x-y≠0/\‖x-y‖<=R₀:=by
   have hm:∀ᵐ y:R3 ∂volume,y≠x:=by rw[ae_iff];simp only[Classical.not_not,Set.setOf_eq_eq_singleton,measure_singleton]
   filter_upwards [ae_restrict_of_ae hm,aR K] with y hi hj;exact ⟨sub_ne_zero.mpr hi.symm,hj⟩
  have r:=(zp S x).1;refine tD (λ y=>(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6)) (λ k=>((((F k).comp (cC.sub c0)).const_mul _).mul_const _ |>.mul (by rw[hh];exact h.continuous.norm.pow 2)).aestronglyMeasurable.restrict) ((r.add (A t T).1.iO).const_mul _) (λ k=>B.mono λ y ⟨R,h2⟩=>by
    rw[rN (by have:=(e k (x-y) R h2).1;positivity)];have pe:=(e k (x-y) R h2).2;have hd:=wq (a:=1/‖x-y‖) (b:=‖q0 s hM t y‖^2) (by positivity) (sN _);rw[show (‖q0 s hM t y‖^2)^3=‖q0 s hM t y‖^6 by ring] at hd
    calc
     (4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2
      <= (4/3)*(3/‖x-y‖)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by gcongr
     _=(4*‖q0 s hM t x‖^6)*((1/‖x-y‖)*‖q0 s hM t y‖^2):=by ring
     _<=(4*‖q0 s hM t x‖^6)*((1+(1/‖x-y‖)^2)+‖q0 s hM t y‖^6):=by
       have:=mL hd (by positivity:(0:RR)<=4*‖q0 s hM t x‖^6);linarith)
   (B.mono λ y ⟨R,_⟩=>(((hc (x-y) R).const_mul _).mul_const _).mul_const _)
lemma kc {l E M J Rm a b:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ:2<=J) (h9:0 < Rm) (s:Sl l) (ha:-l<=a) (hb:b<=l) (h8:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E):
  let δs:ℕ->RR:=λ k=>min (Rm/2) ((k:RR)+1)⁻¹
  Tendsto (λ k:ℕ=>∫ t in Icc a b,∫ x,∫ y,wy (q9 J Rm (δs k)) (q0 s hM t) (qf s hM t) x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,wy (ga J Rm) (q0 s hM t) (qf s hM t) x y)) /\
  Tendsto (λ k:ℕ=>∫ t in Icc a b,∫ x,∫ y,wp (q9 J Rm (δs k)) (q0 s hM t) (qf s hM t) x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,wp (ga J Rm) (q0 s hM t) (qf s hM t) x y)):=by
 intro δs;have H:Icc a b ⊆ Icc (-l) l:=λ t c=>⟨ha.trans c.1,c.2.trans hb⟩;have d:∀ k:ℕ,0<δs k:=λ k=>lt_min (by positivity) (by positivity);have r:Tendsto δs atTop (𝓝 0):=squeeze_zero (λ k=>(d k).le) (λ k=>min_le_right _ _) (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds));have C:∀ z:R3,z≠0->∀ m,Tendsto (λ k:ℕ=>(q9 J Rm (δs k) z).ofLp m) atTop (𝓝 ((ga J Rm z).ofLp m)):=λ z hz0 m=>by
  have V:0<‖z‖:=norm_pos_iff.mpr hz0;have I:Tendsto (λ k:ℕ=>q7 (δs k) z) atTop (𝓝 ‖z‖):=by
   have h6:Tendsto (λ k:ℕ=>‖z‖^2+(δs k)^2) atTop (𝓝 (‖z‖^2+0^2)):=tendsto_const_nhds.add (r.pow 2);simpa [q7,rSqS V.le] using h6.sqrt
  have X:ContinuousAt (ar J Rm) ‖z‖:=(wr hJ h9 V).continuousAt;exact (((X.tendsto.comp I).div I V.ne').mul_const (z.ofLp m))
 have D:∀ k:ℕ,∀ z m,|(q9 J Rm (δs k) z).ofLp m|<=1:=λ k z m=>by
  have h1:|(q9 J Rm (δs k) z).ofLp m|<=‖q9 J Rm (δs k) z‖:=by simpa [rA] using PiLp.norm_apply_le (q9 J Rm (δs k) z) m
  exact h1.trans (z2 hJ h9 (d k) z)
 obtain ⟨h0,Z,_,_,T,W⟩:=qu hl hE s h8 hM;obtain ⟨h4,h2,h5,h3,g,L,e,Q,S⟩:=vh hl hE hM s ha hb h8;have R:CO (λ q:(RR × R3) × R3=>(q.1.1,q.1.2)) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=c1.cO;have Y:CO (λ q:(RR × R3) × R3=>(q.1.1,q.2)) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((c1.comp c1).prodMk c2).cO;have K:CO (λ q:(RR × R3) × R3=>q.1.2-q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((c2.comp c1).sub c2).cO;have P:=h0.comp R (λ q hq=>hq.1);have N:=h0.comp Y (λ q hq=>⟨hq.1.1,mU _⟩);have G:∀ (F:(R3->R3)->RR->R3->R3->RR) (A B:RR->R3->RR),(∀ k:ℕ,CO (λ q:(RR × R3) × R3=>F (q9 J Rm (δs k)) q.1.1 q.1.2 q.2) ((Icc (-l) l ×ˢ univ) ×ˢ univ)) -> (∀ k:ℕ,∀ t∈Icc a b,∀ x y:R3,|F (q9 J Rm (δs k)) t x y|<=A t x*B t y) -> (∀ t∈Icc a b,∀ x y:R3,0<=A t x/\0<=B t y) -> (∀ t∈Icc a b,Ig (A t) vl/\Ig (B t) vl) -> I0 (λ t=>(∫ x,A t x)*∫ y,B t y) (Icc a b) vl -> (∀ t∈Icc a b,∀ x y:R3,x≠y->Tendsto (λ k:ℕ=>F (q9 J Rm (δs k)) t x y) atTop (𝓝 (F (ga J Rm) t x y))) -> Tendsto (λ k:ℕ=>∫ t in Icc a b,∫ x,∫ y,F (q9 J Rm (δs k)) t x y) atTop (𝓝 (∫ t in Icc a b,∫ x,∫ y,F (ga J Rm) t x y)):=λ F A B hFc hFbd hABnn hABi hAB_t hFlim=>by
  refine tD (λ t=>(∫ x,A t x)*∫ y,B t y) (λ k=>w0 ha hb (hFc k)) hAB_t ?_ ?_
  ·intro k;filter_upwards [aR mI] with t c
   have j:Ig (λ p:R3 × R3=>A t p.1*B t p.2) (volume.prod vl):=(hABi t c).1.mul_prod (hABi t c).2;have v:Cn (uncurry (F (q9 J Rm (δs k)) t)):=continuousOn_univ.mp ((hFc k).comp (((cC (y:=t)).prodMk c1).prodMk c2).cO (λ p _=>⟨⟨H c,mU _⟩,mU _⟩));have h:Ig (uncurry (F (q9 J Rm (δs k)) t)) (volume.prod vl):=j.mono' v.aestronglyMeasurable (aA _ λ ⟨x,y⟩=>by rw[rA];exact hFbd k t c x y);change ‖∫ x,∫ y,uncurry (F (q9 J Rm (δs k)) t) (x,y)‖<=_;rw[<- integral_prod _ h]
   calc
    ‖∫ p:R3 × R3,F (q9 J Rm (δs k)) t p.1 p.2 ∂(volume.prod vl)‖
     <= ∫ p:R3 × R3,‖F (q9 J Rm (δs k)) t p.1 p.2‖ ∂(volume.prod vl):=nIL _
    _<=∫ p:R3 × R3,A t p.1*B t p.2 ∂(volume.prod vl):=
      iE h.norm j λ ⟨x,y⟩=>by rw[rA];exact hFbd k t c x y
    _=(∫ x,A t x)*∫ y,B t y:=integral_prod_mul (A t) (B t)
  ·filter_upwards [aR mI] with t c
   refine tD (λ x=>A t x*∫ y,B t y) (λ k=>by
     have v:Cn (uncurry (F (q9 J Rm (δs k)) t)):=continuousOn_univ.mp ((hFc k).comp (((cC (y:=t)).prodMk c1).prodMk c2).cO (λ p _=>⟨⟨H c,mU _⟩,mU _⟩));exact v.aM.integral_prod_right')
    ((hABi t c).1.mul_const _)
    (λ k=>aA _ λ x=>by
     have U:Cn (F (q9 J Rm (δs k)) t x):=continuousOn_univ.mp ((hFc k).comp (((cC (y:=t)).prodMk (cC (y:=x))).prodMk c0).cO (λ y _=>⟨⟨H c,mU _⟩,mU _⟩));have hi:Ig (F (q9 J Rm (δs k)) t x) vl:=((hABi t c).2.const_mul (A t x)).mono' U.aM (aA _ λ y=>by rw[rA];exact hFbd k t c x y)
     calc
      ‖∫ y,F (q9 J Rm (δs k)) t x y‖<=∫ y,‖F (q9 J Rm (δs k)) t x y‖:=nIL _
      _<=∫ y,A t x*B t y:=iE hi.norm ((hABi t c).2.const_mul _) λ y=>by rw[rA];exact hFbd k t c x y
      _=A t x*∫ y,B t y:=iCM _ _)
    (aA _ λ x=>by
     have h7:∀ᵐ y:R3 ∂vl,x≠y:=by rw[ae_iff];simp only[Classical.not_not,eq_comm (a:=x),Set.setOf_eq_eq_singleton,measure_singleton]
     refine tD (λ y=>A t x*B t y) (λ k=>(continuousOn_univ.mp ((hFc k).comp (((cC (y:=t)).prodMk (cC (y:=x))).prodMk c0).cO (λ y _=>⟨⟨H c,mU _⟩,mU _⟩))).aM) ((hABi t c).2.const_mul _) (λ k=>aA _ λ y=>by rw[rA];exact hFbd k t c x y) (h7.mono λ y hxy=>hFlim t c x y hxy))
 constructor
 ·exact G (λ w t x y=>wy w (q0 s hM t) (qf s hM t) x y) h4 h2 (λ k=>(N.n.pow 2).mul (continuousOn_finset_sum fU λ m _=>((q8 hJ h9 (d k) m).cn.cC K).mul (Complex.continuous_re.cC ((((W m).comp R (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC P)).sub (((Z m).comp R (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC (T.comp R (λ q hq=>hq.1)))))))) (λ k t c x y=>(L (q9 J Rm (δs k)) (D k) t c x y).1) (λ t c x y=>⟨(g t c x y).1,(g t c x y).2.1⟩) (λ t c=>⟨(e t c).1,(e t c).2.1⟩) Q (λ t _ x y hxy=>(tendsto_finset_sum fU λ m _=>(C (x-y) (sub_ne_zero.mpr hxy) m).mul_const _).const_mul _)
 ·exact G (λ w t x y=>wp w (q0 s hM t) (qf s hM t) x y) h5 h3 (λ k=>(Complex.continuous_im.cC ((T.comp Y (λ q hq=>⟨hq.1.1,mU _⟩)).mul (Complex.continuous_conj.cC N))).mul (continuousOn_finset_sum fU λ m _=>((q8 hJ h9 (d k) m).cn.cC K).mul (Complex.continuous_im.cC (((Z m).comp R (λ q hq=>hq.1)).mul (Complex.continuous_conj.cC P))))) (λ k t c x y=>(L (q9 J Rm (δs k)) (D k) t c x y).2) (λ t c x y=>⟨(g t c x y).2.2.1,(g t c x y).2.2.2⟩) (λ t c=>⟨(e t c).2.2.1,(e t c).2.2.2⟩) S (λ t _ x y hxy=>(tendsto_finset_sum fU λ m _=>(C (x-y) (sub_ne_zero.mpr hxy) m).mul_const _).const_mul _)
lemma zE {b:RR} (a:0 < b):Cn (qa b):=by unfold qa;exact cC.div ((qL a).cn.pow 7) λ z=>(pP (qo a z) 7).ne'
lemma zv {b:RR} (a:0 < b) (z:R3):0<=qa b z:=by unfold qa;exact dN (by positivity) (pN (qo a z).le 7)
lemma kS {c:RR} (b:0 < c) (z:R3):qa c z<=15/c^3:=by unfold qa;have a:c^7<=(q7 c z)^7:=pL b.le (vg b.le z) 7;refine (dL (by positivity:(0:RR)<=15*c^4) (pP b 7) a).trans_eq ?_;field_simp [b.ne']
lemma wG {l E M a b:RR} (D:0 < l) (F:0 < E) (v:0 < M) (s:Sl l) (B:-l<=a) (C:b<=l) (z:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (p q:ℕ) (w:R3->RR) (A:Mb w):AM (λ t:RR=>∫ x,∫ y,w (x-y)*‖q0 s v t x‖^p*‖q0 s v t y‖^q) (volume.restrict (Icc a b)):=by
 have e:Icc a b ⊆ Icc (-l) l:=λ t ht=>⟨B.trans ht.1,ht.2.trans C⟩;have g:=(qu D F s z v).1;have d:(Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3) ⊆ (Icc (-l) l ×ˢ univ) ×ˢ univ:=sP (sP e Subset.rfl) Subset.rfl;have h:AM (λ r:(RR × R3) × R3=>w (r.1.2-r.2)*‖q0 s v r.1.1 r.1.2‖^p*‖q0 s v r.1.1 r.2‖^q) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
  have m:AM (λ r:(RR × R3) × R3=>w (r.1.2-r.2)) (((volume.restrict (Icc a b)).prod vl).prod vl):=(A.comp ((c2.comp c1).sub c2).ms).aM;have k:CO (λ r:(RR × R3) × R3=>‖q0 s v r.1.1 r.1.2‖^p*‖q0 s v r.1.1 r.2‖^q) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((g.comp c1.cO (λ r hr=>hr.1)).n.pow p).mul ((g.comp ((c1.comp c1).prodMk c2).cO (λ r hr=>⟨hr.1.1,mU _⟩)).n.pow q);have j:AM (λ r:(RR × R3) × R3=>‖q0 s v r.1.1 r.1.2‖^p*‖q0 s v r.1.1 r.2‖^q) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
   have c:((volume.restrict (Icc a b)).prod (vl:Measure R3)).prod (vl:Measure R3) = (((vl:Measure RR).prod vl).prod vl).restrict ((Icc a b ×ˢ univ) ×ˢ univ):=by rw[<- Measure.prod_restrict,<- Measure.prod_restrict,Measure.restrict_univ]
   rw[c];exact (k.mono d).aM ((mI.prod mUn).prod mUn)
  exact (m.mul j).congr (aA _ λ r=>by dsimp only [Pi.mul_apply];ring)
 exact h.integral_prod_right'.integral_prod_right'
set_option maxHeartbeats 600000 in
lemma zw {l E M J₀ J Rm a b K η C_ar C_DD:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hC_DD:0 < C_DD) (hCar_pos:0 < C_ar) (hJ₀:4<=J₀) (hJ:2*J₀<=J) (hη:0<η) (hRm:Rm=(Real.exp J*M)⁻¹) (s:Sl l) (hla:-l<=a) (hbl:b<=l) (hE_hi:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (hmass_t:∀ t∈Icc a b,M^2*∫ x,‖q0 s hM t x‖^2<=η^2) (hL6_t:∀ t∈Icc a b,∫ x,‖q0 s hM t x‖^6<=4096*(3*E)^3) (huh_int2:∀ t∈Icc a b,Ig (λ y:R3=>‖q0 s hM t y‖^2) vl) (hnegBi_lb:∀ (J Rm δ:RR),2<=J->0 < Rm->0<δ->∀ z:R3,ar J Rm (q7 δ z)*qa δ z-qh J Rm δ z <= if Rm<q7 δ z/\q7 δ z < Real.exp J*Rm then (28*C_ar)*(J-1)⁻¹/q7 δ z^3 else 0) (hMM_bd:∫ t in Icc a b,∫ x,‖q0 s hM t x‖^2 *∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2 <= 896*C_ar*C_DD*(η^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K)) (k:ℕ):
  let δs:ℕ->RR:=λ k=>min (Rm/2) ((k:RR)+1)⁻¹
  (∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) - (896*C_ar*C_DD)*(η^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K) <= ∫ t in Icc a b,∫ x,∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=by
 intro δs;have T:Icc a b ⊆ Icc (-l) l:=λ t d=>⟨hla.trans d.1,d.2.trans hbl⟩;have e:0 < Rm:=by rw[hRm];positivity
 have m:0 < Rm/2:=by positivity
 have hn:2<=J:=by linarith
 have h3:0 < J-1:=by linarith
 have hd:M⁻¹=Real.exp J*Rm:=by rw[hRm,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have j:0<δs k:=lt_min (by positivity) (by positivity);have G:δs k<=Rm/2:=min_le_left _ _;obtain ⟨D,q,h9,X⟩:=wD hn e j;have F:Cn (qa (δs k)):=zE j;have H:∀ z:R3,qa (δs k) z<=15/(δs k)^3:=kS j;have v:∀ t∈Icc a b,∫ x,‖q0 s hM t x‖^2<=η^2/M^2:=λ t d=>by rw[le_div_iff₀ (sq_pos_of_pos hM)];linarith [hmass_t t d]
 have hj:∀ t∈Icc a b,(∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) - (∫ x,‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) <= ∫ x,∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=λ t d=>by
  obtain ⟨h,hh⟩:=ql s hM (T d);have S:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^2):=by rw[hh];exact (h.continuous.comp c1).norm.pow 2
  have R:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have hi:∀ x:R3,(∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) - (‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) <= ∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=λ x=>by
   set B:Set R3:={y:R3 | ‖x-y‖<=Rm/2};set A:Set R3:={y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹};have W:MsS B:=mLe (cC.sub c0).n.ms mC;have V:MsS A:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have h5:Cn (λ y:R3=>‖q0 s hM t y‖^2):=by rw[hh];exact h.continuous.norm.pow 2
   have ha:Ig (λ y:R3=>qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) vl:=((huh_int2 t d).const_mul (q*‖q0 s hM t x‖^2)).mono' (((D.comp (cC.sub c0)).mul_const _).mul h5).aM (aA _ λ y=>by rw[rA,aM,aM,aO (sN ‖q0 s hM t x‖),aO (sN ‖q0 s hM t y‖)];exact mR (mR (X _) (sN _)) (sN _))
   have h8:Ig (B.indicator λ y:R3=>qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) vl:=(((huh_int2 t d).const_mul (15/(δs k)^3*‖q0 s hM t x‖^2)).mono' (((F.comp (cC.sub c0)).mul_const _).mul h5).aM (aA _ λ y=>by
      have hp:=zv j (x-y);dsimp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,id_eq];rw[rN (mN (mN hp (sN _)) (sN _))];exact mR (mR (H _) (sN _)) (sN _))).indicator W
   have h7:Ig (A.indicator λ y:R3=>‖q0 s hM t x‖^2*((28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2)) vl:=by
    refine ((huh_int2 t d).const_mul (‖q0 s hM t x‖^2*(28*C_ar/((J-1)*(Rm/2)^3)))).mono' ?_ (aA _ λ y=>?_)
    ·refine (Measurable.aestronglyMeasurable ?_).indicator V
     exact mC.mul ((mC.div (mC.mul ((cC.sub c0).n.ms.pow_const 3))).mul h5.ms)
    ·by_cases hy:y∈A
     ·have Y:0<‖x-y‖:=lt_trans m hy.1
      rw[s1 hy,rN (by positivity)];have Q:28*C_ar/((J-1)*‖x-y‖^3)<=28*C_ar/((J-1)*(Rm/2)^3):=dL (by positivity) (by positivity) (mL (pL m.le hy.1.le 3) h3.le)
      have:=mL (mR Q (sN ‖q0 s hM t y‖)) (sN ‖q0 s hM t x‖)
      linarith
     ·rw[s0 hy,nZ];positivity
   rw[<- integral_indicator W,<- iCM,<- integral_indicator V,<- integral_sub h8 h7];refine iE (h8.sub h7) ha λ y=>?_;have hx:=hnegBi_lb J Rm (δs k) hn e j (x-y);have h6:=zv j (x-y);have hb:0<=ar J Rm (q7 (δs k) (x-y)):=zu hn _;have hg:B.indicator (λ y=>qa (δs k) (x-y)) y - A.indicator (λ y=>28*C_ar/((J-1)*‖x-y‖^3)) y<=qh J Rm (δs k) (x-y):=by
    have Q:B.indicator (λ y=>qa (δs k) (x-y)) y<=ar J Rm (q7 (δs k) (x-y))*qa (δs k) (x-y):=by
     by_cases hy:y∈B
     ·rw[s1 hy]
      have hf:q7 (δs k) (x-y)<=Rm:=by unfold q7;rw[Real.sqrt_le_left e.le];have hu:‖x-y‖<=Rm/2:=hy;nlinarith [nN (x-y),G,j.le]
      rw[show ar J Rm (q7 (δs k) (x-y))=1 by unfold ar;rw[if_pos hf],one_mul]
     ·rw[s0 hy];exact mN hb h6
    have h2:(if Rm<q7 (δs k) (x-y)/\q7 (δs k) (x-y) < Real.exp J*Rm then (28*C_ar)*(J-1)⁻¹/q7 (δs k) (x-y)^3 else 0) <= A.indicator (λ y=>28*C_ar/((J-1)*‖x-y‖^3)) y:=by
     split_ifs with hcond
     ·have h4:y∈A:=by
       refine ⟨?_,(wh (δs k) (x-y)).trans (hd ▸ hcond.2.le)⟩;have hv:Rm^2<‖x-y‖^2+(δs k)^2:=by
        have hq:=hcond.1;unfold q7 at hq;rwa [Real.lt_sqrt e.le] at hq
       nlinarith [nN (x-y),G,j.le]
      rw[s1 h4];have Y:0<‖x-y‖:=lt_trans m h4.1;rw[show (28*C_ar)*(J-1)⁻¹/q7 (δs k) (x-y)^3=28*C_ar/((J-1)*q7 (δs k) (x-y)^3) by field_simp [h3.ne',(qo j _).ne']]
      exact dL (by positivity) (by positivity) (mL (pL Y.le (wh _ _) 3) h3.le)
     ·exact Set.indicator_nonneg (λ w hw=>by have Y:0<‖x-w‖:=lt_trans m hw.1;positivity) y
    linarith
   have U:=mR hg (mN (sN ‖q0 s hM t x‖) (sN ‖q0 s hM t y‖))
   by_cases Q:y∈B <;> by_cases h2:y∈A
   ·simp only[s1 Q,s1 h2] at U ⊢;linarith
   ·simp only[s1 Q,s0 h2] at U ⊢;linarith
   ·simp only[s0 Q,s1 h2] at U ⊢;linarith
   ·simp only[s0 Q,s0 h2] at U ⊢;linarith
  have N:Ig (λ x:R3=>∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) vl:=by
   have c:Ig (λ p:R3 × R3=>(cB (0:R3) (Rm/2)).indicator (qa (δs k)) (p.1-p.2) *‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((huh_int2 t d).const_mul (15/(δs k)^3)).mul_prod (huh_int2 t d)).mono' (((((F.ms.indicator mB).comp (c1.sub c2).ms).aM.mul S.aM).mul R.aM)) (aA _ λ ⟨x,y⟩=>by
      have hp:0<=(cB (0:R3) (Rm/2)).indicator (qa (δs k)) (x-y):=Set.indicator_nonneg (λ z _=>zv j z) _;rw[rN (by positivity)];have hr:(cB (0:R3) (Rm/2)).indicator (qa (δs k)) (x-y)<=15/(δs k)^3:=by
       by_cases hz:x-y∈cB (0:R3) (Rm/2)
       ·rw[s1 hz];exact H _
       ·rw[s0 hz];positivity
      have:=mR (mR hr (sN ‖q0 s hM t x‖)) (sN ‖q0 s hM t y‖)
      linarith)
   refine c.integral_prod_left.congr (aA _ λ x=>?_);dsimp only;exact (qS _ _ _ (Rm/2) x)
  have I:Ig (λ x:R3=>‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) vl:=by
   have hc:MsS {z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=(mT mC cN.ms).inter (mLe cN.ms mC);have c:Ig (λ p:R3 × R3=>({z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>28*C_ar/((J-1)*‖z‖^3)) (p.1-p.2) *‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2) (volume.prod vl):=by
    refine (((huh_int2 t d).const_mul (28*C_ar/((J-1)*(Rm/2)^3))).mul_prod (huh_int2 t d)).mono' ?_ (aA _ λ ⟨x,y⟩=>?_)
    ·exact ((((mC.div (mC.mul (cN.ms.pow_const 3))).indicator hc).comp (c1.sub c2).ms).aM.mul S.aM).mul R.aM
    ·by_cases hz:Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹
     ·have hz':x-y∈{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
      have Y:0<‖x-y‖:=lt_trans m hz.1;rw[s1 hz',rN (by positivity)];have Q:28*C_ar/((J-1)*‖x-y‖^3)<=28*C_ar/((J-1)*(Rm/2)^3):=dL (by positivity) (by positivity) (mL (pL m.le hz.1.le 3) h3.le)
      have:=mR (mR Q (sN ‖q0 s hM t x‖)) (sN ‖q0 s hM t y‖)
      linarith
     ·have hz':x-y∉{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
      rw[s0 hz',zero_mul,zero_mul,nZ];positivity
   refine c.integral_prod_left.congr (aA _ λ x=>?_);dsimp only;exact (wl _ _ _ (Rm/2) M⁻¹ x)
  have Z:Ig (λ x:R3=>∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) vl:=((((huh_int2 t d).const_mul q).mul_prod (huh_int2 t d)).mono' (((D.comp (c1.sub c2)).mul S).mul R).aM (aA _ λ ⟨x,y⟩=>by dsimp only [Pi.mul_apply,Function.comp_apply];rw[rA,aM,aM,aO (sN ‖q0 s hM t x‖),aO (sN ‖q0 s hM t y‖)];exact mR (mR (X _) (sN _)) (sN _))).integral_prod_left
  rw[<- integral_sub N I];exact iE (N.sub I) Z hi
 have r:=wG hl hE hM s hla hbl hE_hi 2 2;have P:I0 (λ t=>∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  have hm:AM (λ t=>∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=by refine (r ((cB (0:R3) (Rm/2)).indicator (qa (δs k))) (F.ms.indicator mB)).congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (qS _ _ _ (Rm/2) x)
  refine (iOC (C:=8*π*(η^2/M^2+4096*(3*E)^3)) (hs:=mIL.ne)).mono' hm ?_;filter_upwards [aR mI] with t d;obtain ⟨h,hh⟩:=ql s hM (T d);have Q:=wA e h;rw[hh,rN (Q.1 k)];refine (Q.2.1 k).trans (mL ?_ (by positivity));have he:∫ x,‖(h:C3) x‖^4<=∫ x,(‖(h:C3) x‖^2+‖(h:C3) x‖^6):=iE (sIP h 4 (by norm_num)) ((sIP h 2 (by norm_num)).add (sIP h 6 (by norm_num))) λ x=>by nlinarith [sN (‖(h:C3) x‖^2-1),sN ‖(h:C3) x‖]
  rw[iA (sIP h 2 (by norm_num)) (sIP h 6 (by norm_num))] at he;have h4le':∫ x,‖(h:C3) x‖^4<=(∫ x,‖q0 s hM t x‖^2)+∫ x,‖q0 s hM t x‖^6:=by simpa only [hh] using he
  exact h4le'.trans (add_le_add (v t d) (hL6_t t d))
 have L:I0 (λ t=>∫ x,‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  have hc:MsS {z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=(mT mC cN.ms).inter (mLe cN.ms mC);have hm:AM (λ t=>∫ x,‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=by refine (r (({z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>28*C_ar/((J-1)*‖z‖^3))) ((mC.div (mC.mul (cN.ms.pow_const 3))).indicator hc)).congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (wl _ _ _ (Rm/2) M⁻¹ x)
  refine (iOC (C:=(28*C_ar/((J-1)*(Rm/2)^3))*(η^2/M^2)^2) (hs:=mIL.ne)).mono' hm ?_;filter_upwards [aR mI] with t d;obtain ⟨h,hh⟩:=ql s hM (T d);have S:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^2):=by rw[hh];exact (h.continuous.comp c1).norm.pow 2
  have R:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have c:Ig (λ p:R3 × R3=>({z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>28*C_ar/((J-1)*‖z‖^3)) (p.1-p.2) *‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((huh_int2 t d).const_mul (28*C_ar/((J-1)*(Rm/2)^3))).mul_prod (huh_int2 t d)).mono' (((((mC.div (mC.mul (cN.ms.pow_const 3))).indicator hc).comp (c1.sub c2).ms).aM.mul S.aM).mul R.aM) (aA _ λ ⟨x,y⟩=>by
     by_cases hz:Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹
     ·have hz':x-y∈{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
      have Y:0<‖x-y‖:=lt_trans m hz.1;rw[s1 hz',rN (by positivity)];have Q:28*C_ar/((J-1)*‖x-y‖^3)<=28*C_ar/((J-1)*(Rm/2)^3):=dL (by positivity) (by positivity) (mL (pL m.le hz.1.le 3) h3.le)
      have:=mR (mR Q (sN ‖q0 s hM t x‖)) (sN ‖q0 s hM t y‖)
      linarith
     ·have hz':x-y∉{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
      rw[s0 hz',zero_mul,zero_mul,nZ];positivity)
  have ho:(∫ x,‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2) = ∫ p:R3 × R3,({z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>28*C_ar/((J-1)*‖z‖^3)) (p.1-p.2) *‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=by rw[integral_prod _ c];congr 1;ext x;dsimp only;exact (wl (λ z=>28*C_ar/((J-1)*‖z‖^3)) _ _ (Rm/2) M⁻¹ x).symm
  rw[ho]
  calc
   ‖∫ p:R3 × R3,_ ∂(volume.prod vl)‖<=∫ p:R3 × R3,‖_‖ ∂(volume.prod vl):=nIL _
   _<=∫ p:R3 × R3,((28*C_ar/((J-1)*(Rm/2)^3))*‖q0 s hM t p.1‖^2)*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=
     iE c.n (((huh_int2 t d).const_mul (28*C_ar/((J-1)*(Rm/2)^3))).mul_prod (huh_int2 t d)) λ ⟨x,y⟩=>by
      by_cases hz:Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹
      ·have hz':x-y∈{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
       have Y:0<‖x-y‖:=lt_trans m hz.1
       rw[s1 hz',rN (by positivity)]
       have Q:28*C_ar/((J-1)*‖x-y‖^3)<=28*C_ar/((J-1)*(Rm/2)^3):=
        dL (by positivity) (by positivity)
         (mL (pL m.le hz.1.le 3) h3.le)
       have:=mR (mR Q (sN ‖q0 s hM t x‖)) (sN ‖q0 s hM t y‖)
       linarith
      ·have hz':x-y∉{z:R3 | Rm/2<‖z‖/\‖z‖<=M⁻¹}:=hz
       rw[s0 hz',zero_mul,zero_mul,nZ];positivity
   _=(28*C_ar/((J-1)*(Rm/2)^3))*((∫ x,‖q0 s hM t x‖^2)*∫ y,‖q0 s hM t y‖^2):=by
     rw[integral_prod_mul (f:=λ x=>(28*C_ar/((J-1)*(Rm/2)^3))*‖q0 s hM t x‖^2) (g:=λ y=>‖q0 s hM t y‖^2),
      iCM,mul_assoc]
   _<=(28*C_ar/((J-1)*(Rm/2)^3))*(η^2/M^2)^2:=by
     rw[sq];exact mL
      (mul_le_mul (v t d) (v t d) (iNn λ _=>sN _) (by positivity)) (by positivity)
 have h0:I0 (λ t=>∫ x,∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  refine (iOC (C:=q*(η^2/M^2)^2) (hs:=mIL.ne)).mono' (r _ D.ms) ?_;filter_upwards [aR mI] with t d;obtain ⟨h,hh⟩:=ql s hM (T d);have S:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^2):=by rw[hh];exact (h.continuous.comp c1).norm.pow 2
  have R:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have c:Ig (λ p:R3 × R3=>qh J Rm (δs k) (p.1-p.2)*‖q0 s hM t p.1‖^2*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((huh_int2 t d).const_mul q).mul_prod (huh_int2 t d)).mono' (((D.comp (c1.sub c2)).mul S).mul R).aM (aA _ λ ⟨x,y⟩=>by dsimp only [Pi.mul_apply,Function.comp_apply];rw[rA,aM,aM,aO (sN ‖q0 s hM t x‖),aO (sN ‖q0 s hM t y‖)];exact mR (mR (X _) (sN _)) (sN _))
  rw[<- integral_prod _ c]
  calc
   ‖∫ p:R3 × R3,_ ∂(volume.prod vl)‖<=∫ p:R3 × R3,‖_‖ ∂(volume.prod vl):=nIL _
   _<=∫ p:R3 × R3,(q*‖q0 s hM t p.1‖^2)*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=
     iE c.n (((huh_int2 t d).const_mul q).mul_prod (huh_int2 t d)) λ ⟨x,y⟩=>by
      dsimp only
      rw[rA,aM,aM,aO (sN ‖q0 s hM t x‖),aO (sN ‖q0 s hM t y‖)]
      exact mR (mR (X _) (sN _)) (sN _)
   _=q*((∫ x,‖q0 s hM t x‖^2)*∫ y,‖q0 s hM t y‖^2):=by
     rw[integral_prod_mul (f:=λ x=>q*‖q0 s hM t x‖^2) (g:=λ y=>‖q0 s hM t y‖^2),
      iCM,mul_assoc]
   _<=q*(η^2/M^2)^2:=by
     rw[sq];exact mL
      (mul_le_mul (v t d) (v t d) (iNn λ _=>sN _) (by positivity)) h9
 have hk:=sM (P.sub L) h0 mI hj;have hmono':(∫ t in Icc a b,(∫ x,∫ y in {y:R3 | ‖x-y‖<=Rm/2},qa (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2) - (∫ x,‖q0 s hM t x‖^2*∫ y in {y:R3 | Rm/2<‖x-y‖/\‖x-y‖<=M⁻¹},(28*C_ar/((J-1)*‖x-y‖^3))*‖q0 s hM t y‖^2)) <= ∫ t in Icc a b,∫ x,∫ y,qh J Rm (δs k) (x-y)*‖q0 s hM t x‖^2*‖q0 s hM t y‖^2:=hk;rw[integral_sub P L] at hmono';linarith [hMM_bd]
set_option maxHeartbeats 600000 in
lemma vD {l E M hk J Rm a b K η hw:RR} (hl:0 < l) (hE:0 < E) (hM:0 < M) (hJ₀:4<=hk) (hJ:2*hk<=J) (hRm:Rm=(Real.exp J*M)⁻¹) (s:Sl l) (hx:-l<=a) (hbl:b<=l) (hv:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E) (hu:∀ t∈Icc a b,M^2*∫ x,‖q0 s hM t x‖^2<=η^2) (hq:∀ t∈Icc a b,∫ x,‖q0 s hM t x‖^6<=4096*(3*E)^3) (hn:∀ t∈Icc a b,Ig (λ y:R3=>‖q0 s hM t y‖^2) vl) (ho:∀ t∈Icc a b,Ig (λ x:R3=>‖q0 s hM t x‖^6) vl) (hp:∀ k:ℕ,∀ z:R3,Real.exp (J-hk)*Rm<‖z‖ -> -(if Real.exp (J-hk)*Rm<‖z‖/\‖z‖<=M⁻¹ then (3*hk+1)/((J-1)*‖z‖) else 0) <= (4/3)*qs J Rm (min (Rm/2) ((k:RR)+1)⁻¹) z) (hr:∫ t in Icc a b,∫ x,‖q0 s hM t x‖^6 *∫ y in {y:R3 | Real.exp (J-hk)*Rm<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2 <= 40*4096*(3*E)^3*hw*(hk^2/J)*(M^(-3:ℤ)+K)) (k:ℕ):
  let R₀:RR:=Real.exp (J-hk)*Rm;let c:ℕ->RR:=λ k=>min (Rm/2) ((k:RR)+1)⁻¹
  (∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) - (40*4096*(3*E)^3*hw)*(hk^2/J)*(M^(-3:ℤ)+K) <= ∫ t in Icc a b,∫ x,∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=by
 intro R₀ c;have S:Icc a b ⊆ Icc (-l) l:=λ t q=>⟨hx.trans q.1,q.2.trans hbl⟩;have w:0 < Rm:=by rw[hRm];positivity
 have v:0 < R₀:=by dsimp only [R₀];positivity
 have h7:2<=J:=by linarith
 have hd:0 < J-1:=by linarith
 have D:0 < c k:=lt_min (by positivity) (by positivity);obtain ⟨e,hi,hg⟩:=wJ h7 w D;have A:0<=4*e:=by linarith
 have r:Cn (qs J Rm (c k)):=by
  have hf:qs J Rm (c k)=λ z=>∑ j,qk J Rm (c k) j j z:=funext λ z=>by rw[<- wf h7 w D z,qZ D z]
  rw[hf];exact cS fU λ j _=>(qr h7 w D j j).continuous
 have m:∀ z:R3,|(4/3)*qs J Rm (c k) z|<=4*e:=λ z=>by rw[<- wf h7 w D z,<- qZ D z,aM,aO (by norm_num)];have X:=(f2 (λ j=>qk J Rm (c k) j j z) fU).trans (fL λ j _=>(hg j j j z).2.1);simp only[Finset.sum_const,fCU,Fintype.card_fin,nsmul_eq_mul] at X;push_cast at X;linarith
 have R:∀ t∈Icc a b,∫ x,‖q0 s hM t x‖^2<=η^2/M^2:=λ t q=>by rw[le_div_iff₀ (sq_pos_of_pos hM)];linarith [hu t q]
 have hj:=(qu hl hE s hv hM).1;have hb:∀ t∈Icc a b,(∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) - (∫ x,‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) <= ∫ x,∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=λ t q=>by
  obtain ⟨h,hh⟩:=ql s hM (S q);have I:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^6):=by rw[hh];exact (h.continuous.comp c1).norm.pow 6
  have H:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have h8:Cn (λ y:R3=>‖q0 s hM t y‖^2):=by rw[hh];exact h.continuous.norm.pow 2
  have ha:∀ x:R3,(∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) - (‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) <= ∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=λ x=>by
   set h4:Set R3:={y:R3 | ‖x-y‖<=R₀};set F:Set R3:={y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹};have W:MsS h4:=mLe (cC.sub c0).n.ms mC;have V:MsS F:=(mT mC (cC.sub c0).n.ms).inter (mLe (cC.sub c0).n.ms mC);have U:Ig (λ y:R3=>(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) vl:=((hn t q).const_mul (4*e*‖q0 s hM t x‖^6)).mono' ((((r.comp (cC.sub c0)).const_mul _).mul_const _).mul h8).aM (aA _ λ y=>by rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)];exact mR (mR (m _) (pN (nN _) 6)) (sN _))
   have h3:=U.indicator W;have h2:Ig (F.indicator λ y:R3=>‖q0 s hM t x‖^6*(((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2)) vl:=by
    refine ((hn t q).const_mul (‖q0 s hM t x‖^6*((3*hk+1)/((J-1)*R₀)))).mono' ?_ (aA _ λ y=>?_)
    ·refine (Measurable.aestronglyMeasurable ?_).indicator V
     exact mC.mul ((mC.div (mC.mul (cC.sub c0).n.ms)).mul h8.ms)
    ·by_cases hy:y∈F
     ·have he:0<‖x-y‖:=lt_trans v hy.1
      rw[s1 hy,rN (by positivity)];have X:(3*hk+1)/((J-1)*‖x-y‖)<=(3*hk+1)/((J-1)*R₀):=dL (by positivity) (by positivity) (mL hy.1.le hd.le)
      have:=mL (mR X (sN ‖q0 s hM t y‖)) (pN (nN (q0 s hM t x)) 6)
      linarith
     ·rw[s0 hy,nZ];positivity
   rw[<- integral_indicator W,<- iCM,<- integral_indicator V,<- integral_sub h3 h2];refine iE (h3.sub h2) U λ y=>?_
   by_cases hy:‖x-y‖<=R₀
   ·have h9:y∈h4:=hy
    have h0:y∉F:=λ h=>not_lt.mpr hy h.1;rw[s1 h9,s0 h0,sub_zero]
   ·push Not at hy
    have h9:y∉h4:=not_le.mpr hy;rw[s0 h9,zero_sub];have h5:=hp k (x-y) hy
    by_cases hMle:‖x-y‖<=M⁻¹
    ·have h0:y∈F:=⟨hy,hMle⟩
     rw[if_pos ⟨hy,hMle⟩] at h5;rw[s1 h0]
     have:=mR h5 (mN (pN (nN (q0 s hM t x)) 6) (sN ‖q0 s hM t y‖))
     linarith
    ·have h0:y∉F:=λ h=>hMle h.2
     rw[if_neg (λ h=>hMle h.2),neg_zero] at h5;rw[s0 h0,neg_zero]
     have:=mR h5 (mN (pN (nN (q0 s hM t x)) 6) (sN ‖q0 s hM t y‖))
     linarith
  have Y:Ig (λ x:R3=>∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) vl:=((((ho t q).const_mul (4*e)).mul_prod (hn t q)).mono' ((((r.comp (c1.sub c2)).const_mul _).mul I).mul H).aM (aA _ λ ⟨x,y⟩=>by dsimp only [Pi.mul_apply,Function.comp_apply];rw[rA,aM,aM,aO (pN (nN (q0 s hM t x)) 6),aO (sN ‖q0 s hM t y‖)];exact mR (mR (m _) (pN (nN (q0 s hM t x)) 6)) (sN _))).integral_prod_left
  have P:Ig (λ x:R3=>∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) vl:=by
   have d:Ig (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((ho t q).const_mul (4*e)).mul_prod (hn t q)).mono' (((((r.ms.const_mul _).indicator mB).comp (c1.sub c2).ms).aM.mul I.aM).mul H.aM) (aA _ λ ⟨x,y⟩=>by
      dsimp only;rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)];have X:|(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (x-y)|<=4*e:=by
       by_cases hz:x-y∈cB (0:R3) R₀
       ·rw[s1 hz];exact m _
       ·rw[s0 hz,abs_zero];exact A
      exact mR (mR X (pN (nN _) 6)) (sN _))
   refine d.integral_prod_left.congr (aA _ λ x=>?_);dsimp only;exact (qS _ _ _ (R₀) x)
  have L:Ig (λ x:R3=>‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) vl:=by
   have h6:MsS {z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=(mT mC cN.ms).inter (mLe cN.ms mC);have d:Ig (λ p:R3 × R3=>({z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>(3*hk+1)/((J-1)*‖z‖)) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((ho t q).const_mul ((3*hk+1)/((J-1)*R₀))).mul_prod (hn t q)).mono' (((((mC.div (mC.mul cN.ms)).indicator h6).comp (c1.sub c2).ms).aM.mul I.aM).mul H.aM) (aA _ λ ⟨x,y⟩=>by
      by_cases hz:R₀<‖x-y‖/\‖x-y‖<=M⁻¹
      ·have hz':x-y∈{z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=hz
       have he:0<‖x-y‖:=lt_trans v hz.1;rw[s1 hz',rN (by positivity)];have X:(3*hk+1)/((J-1)*‖x-y‖)<=(3*hk+1)/((J-1)*R₀):=dL (by positivity) (by positivity) (mL hz.1.le hd.le)
       have:=mR (mR X (pN (nN (q0 s hM t x)) 6)) (sN ‖q0 s hM t y‖)
       linarith
      ·have hz':x-y∉{z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=hz
       rw[s0 hz',zero_mul,zero_mul,nZ];positivity)
   refine d.integral_prod_left.congr (aA _ λ x=>?_);dsimp only;exact (wl _ _ _ (R₀) M⁻¹ x)
  rw[<- integral_sub P L];exact iE (P.sub L) Y ha
 have B:=wG hl hE hM s hx hbl hv 6 2;have Q:I0 (λ t=>∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  have hm:AM (λ t=>∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=by refine (B ((cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z)) ((r.ms.const_mul _).indicator mB)).congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (qS _ _ _ (R₀) x)
  refine (iOC (C:=4*e*(4096*(3*E)^3)*(η^2/M^2)) (hs:=mIL.ne)).mono' hm ?_;filter_upwards [aR mI] with t q;obtain ⟨h,hh⟩:=ql s hM (S q);have I:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^6):=by rw[hh];exact (h.continuous.comp c1).norm.pow 6
  have H:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have d:Ig (λ p:R3 × R3=>(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((ho t q).const_mul (4*e)).mul_prod (hn t q)).mono' (((((r.ms.const_mul _).indicator mB).comp (c1.sub c2).ms).aM.mul I.aM).mul H.aM) (aA _ λ ⟨x,y⟩=>by
     dsimp only;rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)];have X:|(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (x-y)|<=4*e:=by
      by_cases hz:x-y∈cB (0:R3) R₀
      ·rw[s1 hz];exact m _
      ·rw[s0 hz,abs_zero];exact A
     exact mR (mR X (pN (nN _) 6)) (sN _))
  have G:(∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) = ∫ p:R3 × R3,(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=by rw[integral_prod _ d];congr 1;ext x;dsimp only;exact (qS (λ z=>(4/3)*qs J Rm (c k) z) _ _ R₀ x).symm
  rw[G]
  calc
   ‖∫ p:R3 × R3,_ ∂(volume.prod vl)‖<=∫ p:R3 × R3,‖_‖ ∂(volume.prod vl):=nIL _
   _<=∫ p:R3 × R3,(4*e*‖q0 s hM t p.1‖^6)*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=
     iE d.n (((ho t q).const_mul (4*e)).mul_prod (hn t q)) λ ⟨x,y⟩=>by
      dsimp only
      rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)]
      have X:|(cB (0:R3) R₀).indicator (λ z=>(4/3)*qs J Rm (c k) z) (x-y)|<=4*e:=by
       by_cases hz:x-y∈cB (0:R3) R₀
       ·rw[s1 hz];exact m _
       ·rw[s0 hz,abs_zero];exact A
      exact mR (mR X (pN (nN _) 6)) (sN _)
   _=4*e*(∫ x,‖q0 s hM t x‖^6)*∫ y,‖q0 s hM t y‖^2:=by rw[integral_prod_mul (f:=λ x=>4*e*‖q0 s hM t x‖^6) (g:=λ y=>‖q0 s hM t y‖^2),iCM]
   _<=4*e*(4096*(3*E)^3)*(η^2/M^2):=
     mul_le_mul (mL (hq t q) A) (R t q) (iNn λ _=>sN _) (by positivity)
 have N:I0 (λ t=>∫ x,‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  have h6:MsS {z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=(mT mC cN.ms).inter (mLe cN.ms mC);have hm:AM (λ t=>∫ x,‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) (volume.restrict (Icc a b)):=by refine (B (({z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>(3*hk+1)/((J-1)*‖z‖))) ((mC.div (mC.mul cN.ms)).indicator h6)).congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (wl _ _ _ (R₀) M⁻¹ x)
  refine (iOC (C:=((3*hk+1)/((J-1)*R₀))*(4096*(3*E)^3)*(η^2/M^2)) (hs:=mIL.ne)).mono' hm ?_;filter_upwards [aR mI] with t q;obtain ⟨h,hh⟩:=ql s hM (S q);have I:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^6):=by rw[hh];exact (h.continuous.comp c1).norm.pow 6
  have H:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have T:∀ p:R3 × R3,‖({z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>(3*hk+1)/((J-1)*‖z‖)) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2‖ <= (((3*hk+1)/((J-1)*R₀))*‖q0 s hM t p.1‖^6)*‖q0 s hM t p.2‖^2:=λ ⟨x,y⟩=>by
   by_cases hz:R₀<‖x-y‖/\‖x-y‖<=M⁻¹
   ·have hz':x-y∈{z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=hz
    have he:0<‖x-y‖:=lt_trans v hz.1;rw[s1 hz',rN (by positivity)];have X:(3*hk+1)/((J-1)*‖x-y‖)<=(3*hk+1)/((J-1)*R₀):=dL (by positivity) (by positivity) (mL hz.1.le hd.le)
    have:=mR (mR X (pN (nN (q0 s hM t x)) 6)) (sN ‖q0 s hM t y‖)
    linarith
   ·have hz':x-y∉{z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}:=hz
    rw[s0 hz',zero_mul,zero_mul,nZ];positivity
  have d:Ig (λ p:R3 × R3=>({z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>(3*hk+1)/((J-1)*‖z‖)) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((ho t q).const_mul ((3*hk+1)/((J-1)*R₀))).mul_prod (hn t q)).mono' (((((mC.div (mC.mul cN.ms)).indicator h6).comp (c1.sub c2).ms).aM.mul I.aM).mul H.aM) (aA _ T);have G:(∫ x,‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2) = ∫ p:R3 × R3,({z:R3 | R₀<‖z‖/\‖z‖<=M⁻¹}).indicator (λ z=>(3*hk+1)/((J-1)*‖z‖)) (p.1-p.2) *‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=by rw[integral_prod _ d];congr 1;ext x;dsimp only;exact (wl (λ z=>(3*hk+1)/((J-1)*‖z‖)) _ _ R₀ M⁻¹ x).symm
  rw[G]
  calc
   ‖∫ p:R3 × R3,_ ∂(volume.prod vl)‖<=∫ p:R3 × R3,‖_‖ ∂(volume.prod vl):=nIL _
   _<=∫ p:R3 × R3,(((3*hk+1)/((J-1)*R₀))*‖q0 s hM t p.1‖^6)*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=
     iE d.n (((ho t q).const_mul ((3*hk+1)/((J-1)*R₀))).mul_prod (hn t q)) T
   _=((3*hk+1)/((J-1)*R₀))*(∫ x,‖q0 s hM t x‖^6)*∫ y,‖q0 s hM t y‖^2:=by rw[integral_prod_mul (f:=λ x=>((3*hk+1)/((J-1)*R₀))*‖q0 s hM t x‖^6) (g:=λ y=>‖q0 s hM t y‖^2),iCM]
   _<=((3*hk+1)/((J-1)*R₀))*(4096*(3*E)^3)*(η^2/M^2):=
     mul_le_mul (mL (hq t q) (by positivity)) (R t q) (iNn λ _=>sN _) (by positivity)
 have Z:I0 (λ t=>∫ x,∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) (Icc a b) vl:=by
  refine (iOC (C:=4*e*(4096*(3*E)^3)*(η^2/M^2)) (hs:=mIL.ne)).mono' (B (λ z=>(4/3)*qs J Rm (c k) z) (r.ms.const_mul _)) ?_;filter_upwards [aR mI] with t q;obtain ⟨h,hh⟩:=ql s hM (S q);have I:Cn (λ p:R3 × R3=>‖q0 s hM t p.1‖^6):=by rw[hh];exact (h.continuous.comp c1).norm.pow 6
  have H:Cn (λ p:R3 × R3=>‖q0 s hM t p.2‖^2):=by rw[hh];exact (h.continuous.comp c2).norm.pow 2
  have d:Ig (λ p:R3 × R3=>(4/3)*qs J Rm (c k) (p.1-p.2)*‖q0 s hM t p.1‖^6*‖q0 s hM t p.2‖^2) (volume.prod vl):=(((ho t q).const_mul (4*e)).mul_prod (hn t q)).mono' ((((r.comp (c1.sub c2)).const_mul _).mul I).mul H).aM (aA _ λ ⟨x,y⟩=>by dsimp only [Pi.mul_apply,Function.comp_apply];rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)];exact mR (mR (m _) (pN (nN _) 6)) (sN _))
  rw[<- integral_prod _ d]
  calc
   ‖∫ p:R3 × R3,_ ∂(volume.prod vl)‖<=∫ p:R3 × R3,‖_‖ ∂(volume.prod vl):=nIL _
   _<=∫ p:R3 × R3,(4*e*‖q0 s hM t p.1‖^6)*‖q0 s hM t p.2‖^2 ∂(volume.prod vl):=
     iE d.n (((ho t q).const_mul (4*e)).mul_prod (hn t q)) λ ⟨x,y⟩=>by
      dsimp only
      rw[rA,aM,aM,aO (pN (nN _) 6),aO (sN ‖q0 s hM t y‖)]
      exact mR (mR (m _) (pN (nN _) 6)) (sN _)
   _=4*e*(∫ x,‖q0 s hM t x‖^6)*∫ y,‖q0 s hM t y‖^2:=by rw[integral_prod_mul (f:=λ x=>4*e*‖q0 s hM t x‖^6) (g:=λ y=>‖q0 s hM t y‖^2),iCM]
   _<=4*e*(4096*(3*E)^3)*(η^2/M^2):=
     mul_le_mul (mL (hq t q) A) (R t q) (iNn λ _=>sN _) (by positivity)
 have hc:=sM (Q.sub N) Z mI hb;have hmono':(∫ t in Icc a b,(∫ x,∫ y in {y:R3 | ‖x-y‖<=R₀},(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2) - (∫ x,‖q0 s hM t x‖^6*∫ y in {y:R3 | R₀<‖x-y‖/\‖x-y‖<=M⁻¹},((3*hk+1)/((J-1)*‖x-y‖))*‖q0 s hM t y‖^2)) <= ∫ t in Icc a b,∫ x,∫ y,(4/3)*qs J Rm (c k) (x-y)*‖q0 s hM t x‖^6*‖q0 s hM t y‖^2:=hc;rw[integral_sub Q N] at hmono';linarith [hr]
end
end OMA.FLIMH1
set_option maxHeartbeats 800000 in
open Metric Function OMA.CA in
theorem OMA.solution:OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1:=by
 intro E A hE h8 R hR
 open MeasureTheory Set Filter Topology Real Complex Function Metric FourierTransform NLSCritical in
 open OMA.LPToolkit OMA.FLIMWeight OMA.KV_FLIM_H3 OMA.FLIMH1 in
 obtain ⟨N,U,h9,p9,hc,u4⟩:=vB hE R hR;obtain ⟨pu,u2,hd⟩:=vo;set C_ar:RR:=pu/28;have Z:0 < C_ar:=by positivity
 set h0:RR:=896*C_ar*A;set H:RR:=40*4096*(3*E)^3*A;set F:RR:=8*(16*A+48*E*A+16*3*E*A*(64*4096/h9));set L:RR:=8*(576*E/h9);set ha:RR:=max 1 (4*√(3*E)+h0+H+F+L);refine ⟨ha,lT one_pos (l1 _ _),N,U,?_⟩;intro l hl s a b K hi uh hk hK X n e J T S hJ hy hm;dsimp only;intro pk pl uk;have m:Icc a b ⊆ Icc (-l) l:=λ t g=>⟨hi.trans g.1,g.2.trans hk⟩;set M:RR:=(2:RR)^n;have c:0 < M:=zpow_pos two_pos n;set p:RR:=(Real.exp J*M)⁻¹;have h6:p=(Real.exp J*M)⁻¹:=rfl;have D:0<p:=by positivity
 have u5:2<=J:=by linarith
 have u7:M⁻¹=Real.exp J*p:=by rw[h6,mul_inv,mul_inv_cancel_left₀ (rE J).ne']
 have G:0<=M^(-3:ℤ)+K:=by positivity
 have pq:T<=1:=hm.trans (min_le_left _ _);have j:∀ t∈Icc (-l) l,energy (s.u t)<=(6/5)*E:=λ t g=>(X t g).2;have w:∀ t∈Icc a b,fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) = q0 s c t:=λ t g=>by
  obtain ⟨f,hf⟩:=s.schwartz t (m g);ext x;rw[we s c hf x,hf,zQ c f x]
 have h5:∀ t∈Icc a b,∀ x:R3,fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) x - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x = qf s c t x:=λ t g x=>by
  obtain ⟨f,hf⟩:=s.schwartz t (m g);rw[w t g,vw s c hf x,<- funext (we s c hf)];congr 1;have ue:(λ y:R3=>((‖s.u t y‖^4:RR):CC)*s.u t y)=(qi f:C3):=by ext y;rw[hf,qK]
  rw[ue,zQ c (qi f) x]
 have hSmall':∀ t∈Icc a b,∃ B:R3,(∫ x,g2 (λ y=>s.u t y-q0 s c t y) x) +M^2*(∫ x,‖q0 s c t x‖^2) +(∫ x in {x:R3 | p/2<‖x-B‖},g2 (q0 s c t) x)<=T^2:=λ t g=>by
  obtain ⟨B,p0⟩:=pl t g;refine ⟨B,?_⟩;simpa only [w t g,g2,e3] using p0
 have hDD':∀ ρ > (0:RR),ρ<=M⁻¹ -> ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖q0 s c t y‖^2)<=A*ρ*(M^(-3:ℤ)+K):=λ ρ hρ hρM=>by
  have h1:=uk ρ hρ hρM;have u0:∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖q0 s c t y‖^2) = ∫ t in Icc a b,(⨆ x:R3,∫ y in {y:R3 | ‖y-x‖<=ρ},‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y‖^2):=sICF mI λ t g=>by simp_rw [w t g]
  rwa [u0]
 have Q:∀ ρ > (0:RR),ρ<=M⁻¹ -> I0 (λ t=>⨆ x':R3,∫ y in {y:R3 | ‖y-x'‖<=ρ},‖q0 s c t y‖^2) (Icc a b) vl:=λ ρ hρ _=>vr hl hE c s hi hk hρ j;set v:RR:=Real.exp (J-e)*p;set I:ℕ->RR:=λ k=>min (p/2) ((k:RR)+1)⁻¹;have W:∀ k:ℕ,0 < I k:=λ k=>lt_min (by positivity) (by positivity);have hn:∀ k:ℕ,I k<=p/2:=λ k=>min_le_left _ _;obtain ⟨ho,pe,h4,pd⟩:=zG hl hE c S hJ h6 s hi hk j;have pp:(∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*((2*(if ‖x-y‖<=p then (1:RR) else (J-1)⁻¹*∫ τ in Icc (Real.log (‖x-y‖/p)) J,Real.smoothTransition τ*Real.smoothTransition (J - τ)) - if ‖x-y‖<=p then 0 else (J-1)⁻¹*Real.smoothTransition (Real.log (‖x-y‖/p))*Real.smoothTransition (J-Real.log (‖x-y‖/p)))/‖x-y‖) *‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^6 *‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y‖^2) = ∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2:=sICF mI λ t g=>by simp_rw [w t g];rfl
 have po:(∫ t in Icc a b,∫ x,‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^4) = ∫ t in Icc a b,∫ x,‖q0 s c t x‖^4:=sICF mI λ t g=>by simp_rw [w t g]
 have pg:(∫ t in Icc a b,∫ x,∫ y,‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y‖^2 *∑ k,(((if ‖x-y‖<=p then (1:RR) else (J-1)⁻¹*∫ τ in Icc (Real.log (‖x-y‖/p)) J,Real.smoothTransition τ*Real.smoothTransition (J - τ))/‖x-y‖) • (x-y)) k *(fderiv RR (λ x=>fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) x - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x) x (eS k 1) *star (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x) - fderiv RR (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d)) x (eS k 1) *star (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) x - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x)).re) = ∫ t in Icc a b,∫ x,∫ y,wy (ga J p) (q0 s c t) (qf s c t) x y:=sICF mI λ t g=>by
   have hj:(λ x=>fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) x - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x) = qf s c t:=funext (h5 t g);simp_rw [hj,h5 t g,w t g];rfl
 have pi:(∫ t in Icc a b,∫ x,∫ y,((fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) y - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y) *star (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y)).im *∑ k,(((if ‖x-y‖<=p then (1:RR) else (J-1)⁻¹*∫ τ in Icc (Real.log (‖x-y‖/p)) J,Real.smoothTransition τ*Real.smoothTransition (J - τ))/‖x-y‖) • (x-y)) k *(fderiv RR (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d)) x (eS k 1) *star (fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) x)).im) = ∫ t in Icc a b,∫ x,∫ y,wp (ga J p) (q0 s c t) (qf s c t) x y:=sICF mI λ t g=>by
   have hj:∀ y,fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC) *fourier (λ y=>((‖s.u t y‖^4:RR):CC)*s.u t y) d) y - ((‖fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y‖^4:RR):CC) *fourierInv (λ d:R3=>((1-Real.smoothTransition ((4-‖M⁻¹ • d‖^2)/3):RR):CC)*fourier (s.u t) d) y = qf s c t y:=h5 t g;simp_rw [hj,w t g];rfl
 rw[pp,po,pg,pi];refine ⟨ho,?_⟩;have C:∀ t∈Icc a b,M^2*∫ x,‖q0 s c t x‖^2<=T^2:=λ t g=>by
  obtain ⟨B,p0⟩:=hSmall' t g;have h1:0<=∫ x,g2 (λ y=>s.u t y-q0 s c t y) x:=iNn λ _=>qq _ _;have h3:0<=∫ x in {x:R3 | p/2<‖x-B‖},g2 (q0 s c t) x:=sIN (mT mC (c0.sub cC).n.ms) λ _ _=>qq _ _;linarith
 have pj:∀ t∈Icc a b,∫ x,g2 (q0 s c t) x<=3*E:=λ t g=>(qX hE c s j (m g)).2.2.2.2.2;have h7:∀ t∈Icc a b,∫ x,‖q0 s c t x‖^6<=4096*(3*E)^3:=λ t g=>(qX hE c s j (m g)).2.2.2.2.1;have r:∀ t∈Icc a b,Ig (λ y:R3=>‖q0 s c t y‖^2) vl:=λ t g=>(qX hE c s j (m g)).1;have P:∀ t∈Icc a b,Ig (λ x:R3=>‖q0 s c t x‖^6) vl:=λ t g=>(qX hE c s j (m g)).2.1;have p8:∀ t∈Icc a b,Ig (g2 (q0 s c t)) vl:=λ t g=>(qX hE c s j (m g)).2.2.1;have pf:∀ t∈Icc a b,∃ C_u:RR,∀ x:R3,‖q0 s c t x‖<=C_u:=λ t g=>by
  obtain ⟨h,hh⟩:=ql s c (m g);obtain ⟨Ch,ul⟩:=h.decay' 0 0;exact ⟨Ch,λ x=>by rw[hh];have h1:=ul x;rwa [pow_zero,one_mul,nIF0] at h1⟩
 let B:RR->R3:=λ t=>if g:t∈Icc a b then (hSmall' t g).choose else 0;have V:∀ t∈Icc a b,(∫ x,g2 (λ y=>s.u t y-q0 s c t y) x) +M^2*(∫ x,‖q0 s c t x‖^2) +(∫ x in {x:R3 | p/2<‖x-B t‖},g2 (q0 s c t) x)<=T^2:=λ t g=>by dsimp only [B];rw[dif_pos g];exact (hSmall' t g).choose_spec
 have p7:∀ t∈Icc a b,∫ x in {x:R3 | p/2<‖x-B t‖},g2 (q0 s c t) x<=T^2:=λ t g=>by
  have h1:0<=∫ x,g2 (λ y=>s.u t y-q0 s c t y) x:=iNn λ _=>qq _ _;have h2:0<=M^2*∫ x,‖q0 s c t x‖^2:=mN (sN _) (iNn λ _=>sN _);linarith [V t g]
 have hw:32*4096*T^6<=h9/2 -> ∀ t∈Icc a b,h9/64<=∫ x' in {x':R3 | ‖x'-B t‖<=(3/4)*p},‖q0 s c t x'‖^6:=λ hη6 t g=>by
  obtain ⟨f,hf⟩:=s.schwartz t (m g);have ps:q0 s c t=(qA M c f:C3):=funext (we s c hf);obtain ⟨hx,hb,pa,ur,u3,uj⟩:=pk t g;have pn:h9<=∫ y in {y:R3 | ‖y-hx‖<=2*(R N/hb)},‖(f:C3) y‖^6:=u4 f (by rw[<- hf];exact (X t (m g)).1) (by rw[<- hf];exact (X t (m g)).2) hx hb pa (by simpa only [hf,g2,e3] using u3) (by simpa only [hf] using uj);have h12':12*(R N/hb)<=p:=by linarith [show 12*R N/hb=12*(R N/hb) by ring]
  rw[ps];exact vJ hE c D (hR N U) pa hc hy hm h12' f (by rw[<- hf];exact (X t (m g)).1) (by rw[<- hf];exact (X t (m g)).2) hx (B t) (by simpa only [hf,g2,e3] using u3) pn (by simpa only [hf,ps] using V t g) hη6
 have pm:=vY (δ:=I 0) (C_ar:=C_ar) c h8 Z G S hJ hy h6 (W 0) (hn 0) r C Q hDD';have hr:=vK c h8 hE G S hJ h6 r P h7 Q hDD';have p5:∀ k:ℕ,(∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=p/2},qa (I k) (x-y)*‖q0 s c t x‖^2*‖q0 s c t y‖^2) +(∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*qs J p (I k) (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2) <= ha*((T^2+e^2/J+T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K) +e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2) +2*|∫ t in Icc a b,∫ x,∫ y,wy (q9 J p (I k)) (q0 s c t) (qf s c t) x y| +4*|∫ t in Icc a b,∫ x,∫ y,wp (q9 J p (I k)) (q0 s c t) (qf s c t) x y|:=λ k=>by
  have pr:=W k;have hz:=hn k;have ui:=vC hl hE c u5 D pr hy pq hK s hi uh hk j C;have uq:=vt c h8 hE G S hJ hy pq p9 h6 pr hz pf r P p8 pj p7 hw Q hDD' pe;have hGH':∫ t in Icc a b,∫ x,∫ y,
    |qd J p (q7 (I k) (x-y))| * g2 (q0 s c t) x*‖q0 s c t y‖^2 <=
    (16*A+48*E*A+16*3*E*A*(64*4096/h9))*((T^2+e^2/J)*(M^(-3:ℤ)+K)) +
    (576*E/h9)*e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2:=by
   have u0:(∫ t in Icc a b,∫ x,∫ y,
     |qd J p (q7 (I k) (x-y))| * g2 (q0 s c t) x*‖q0 s c t y‖^2) =
     ∫ t in Icc a b,∫ x,g2 (q0 s c t) x*∫ y,|qd J p (q7 (I k) (x-y))| * ‖q0 s c t y‖^2:=
    sICF mI λ t _=>by congr 1;ext x;rw[<- iCM];congr 1;ext y;ring
   rwa [u0]
  have he:=zw hl hE c h8 Z S hJ hy h6 s hi hk j C h7 r (λ J p δ hJ h6 hδ z=>by
    have h1:=hd J p δ hJ h6 hδ z;have pc:pu=28*C_ar:=by dsimp only [C_ar];ring
    rwa [pc] at h1) pm k
  have hg:=vD hl hE c S hJ h6 s hi hk j C h7 r P h4 hr k;have ud:4*√(3*E)+h0+H+F+L<=ha:=lMR _ _;have pz:0<=T^2*(M^(-3:ℤ)+K):=mN (sN _) G;have py:0<=(e^2/J)*(M^(-3:ℤ)+K):=mN (by positivity) G;have px:0<=(T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K):=mN (by positivity) G;have pw:0<=e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2:=mN (by positivity) ho;have uc:0<=4*√(3*E):=(by positivity);have ub:0<=h0:=by positivity
  have ua:0<=H:=(by positivity);have u9:0<=F:=by positivity
  have u8:0<=L:=by positivity
  have Y: 4*√(3*E)*T^2*(M^(-3:ℤ)+K) +h0*(T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K) +H*(e^2/J)*(M^(-3:ℤ)+K) +F*((T^2+e^2/J)*(M^(-3:ℤ)+K)) +L*e⁻¹*(∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2) <= ha*((T^2+e^2/J+T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K) +e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2):=by
   have up:(4*√(3*E)+F)*(T^2*(M^(-3:ℤ)+K))<=ha*(T^2*(M^(-3:ℤ)+K)):=mR (by linarith) pz;have uo:(H+F)*((e^2/J)*(M^(-3:ℤ)+K))<=ha*((e^2/J)*(M^(-3:ℤ)+K)):=mR (by linarith) py;have un:h0*((T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K))<=ha*((T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K)):=mR (by linarith) px;have um:L*(e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2) <= ha*(e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2):=mR (by linarith) pw;linarith
  have p2:=le_abs_self (∫ t in Icc a b,∫ x,∫ y,wy (q9 J p (I k)) (q0 s c t) (qf s c t) x y);have p4:=neg_le_abs (∫ t in Icc a b,∫ x,∫ y,wp (q9 J p (I k)) (q0 s c t) (qf s c t) x y);have p6:8*((16*A+48*E*A+16*3*E*A*(64*4096/h9))*((T^2+e^2/J)*(M^(-3:ℤ)+K)) +(576*E/h9)*e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2) = F*((T^2+e^2/J)*(M^(-3:ℤ)+K)) +L*e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2:=by dsimp only [F,L];ring
  dsimp only [h0,H] at Y;linarith [ui,hGH',he,hg,Y,p2,p4,p6]
 have pb:Tendsto (λ k:ℕ=>∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=p/2},qa (I k) (x-y)*‖q0 s c t x‖^2*‖q0 s c t y‖^2) atTop (𝓝 (8*π*∫ t in Icc a b,∫ x,‖q0 s c t x‖^4)):=by
  rw[<- iCM];have u6:=(qu hl hE s j c).1;have u1:∀ t∈Icc a b,∫ x,‖q0 s c t x‖^2<=T^2/M^2:=λ t g=>by rw[le_div_iff₀ (sq_pos_of_pos c)];linarith [C t g]
  refine tD (λ _=>8*π*(T^2/M^2+4096*(3*E)^3)) (λ k=>by
    have ph:Cn (qa (I k)):=zE (W k);have pv:(Icc a b ×ˢ (univ:Set R3)) ×ˢ (univ:Set R3) ⊆ (Icc (-l) l ×ˢ univ) ×ˢ univ:=sP (sP m Subset.rfl) Subset.rfl;have uf:AM (λ q:(RR × R3) × R3=>(cB (0:R3) (p/2)).indicator (qa (I k)) (q.1.2-q.2) *‖q0 s c q.1.1 q.1.2‖^2*‖q0 s c q.1.1 q.2‖^2) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
     have h1:AM (λ q:(RR × R3) × R3=>(cB (0:R3) (p/2)).indicator (qa (I k)) (q.1.2-q.2)) (((volume.restrict (Icc a b)).prod vl).prod vl):=((ph.ms.indicator mB).comp ((c2.comp c1).sub c2).ms).aM;have h2:CO (λ q:(RR × R3) × R3=>‖q0 s c q.1.1 q.1.2‖^2*‖q0 s c q.1.1 q.2‖^2) ((Icc (-l) l ×ˢ univ) ×ˢ univ):=((u6.comp c1.cO (λ q hq=>hq.1)).n.pow 2).mul ((u6.comp ((c1.comp c1).prodMk c2).cO (λ q hq=>⟨hq.1.1,mU _⟩)).n.pow 2);have ug:AM (λ q:(RR × R3) × R3=>‖q0 s c q.1.1 q.1.2‖^2*‖q0 s c q.1.1 q.2‖^2) (((volume.restrict (Icc a b)).prod vl).prod vl):=by
      have hp:((volume.restrict (Icc a b)).prod (vl:Measure R3)).prod (vl:Measure R3) = (((vl:Measure RR).prod vl).prod vl).restrict ((Icc a b ×ˢ univ) ×ˢ univ):=by rw[<- Measure.prod_restrict,<- Measure.prod_restrict,Measure.restrict_univ]
      rw[hp];exact (h2.mono pv).aM ((mI.prod mUn).prod mUn)
     exact (h1.mul ug).congr (aA _ λ q=>by dsimp only [Pi.mul_apply];ring)
    refine uf.integral_prod_right'.integral_prod_right'.congr (aA _ λ t=>?_);dsimp only;congr 1;ext x;exact (qS _ _ _ (p/2) x))
   (iOC (hs:=mIL.ne))
   (λ k=>by
    filter_upwards [aR mI] with t g;obtain ⟨h,hh⟩:=ql s c (m g);have h1:=wA D h;rw[hh,rN (h1.1 k)];refine (h1.2.1 k).trans (mL ?_ (by positivity));have pt:∫ x,‖(h:C3) x‖^4<=∫ x,(‖(h:C3) x‖^2+‖(h:C3) x‖^6):=iE (sIP h 4 (by norm_num)) ((sIP h 2 (by norm_num)).add (sIP h 6 (by norm_num))) λ x=>by nlinarith [sN (‖(h:C3) x‖^2-1),sN ‖(h:C3) x‖]
    rw[iA (sIP h 2 (by norm_num)) (sIP h 6 (by norm_num))] at pt;have h4le':∫ x,‖(h:C3) x‖^4<=(∫ x,‖q0 s c t x‖^2)+∫ x,‖q0 s c t x‖^6:=by simpa only [hh] using pt
    exact h4le'.trans (add_le_add (u1 t g) (h7 t g)))
   (by
    filter_upwards [aR mI] with t g;obtain ⟨h,hh⟩:=ql s c (m g);simpa only [hh] using (wA D h).2.2)
 obtain ⟨p1,p3⟩:=kc hl hE c u5 D s hi hk j;have hv:=pb.add pd;have hu:=((tendsto_const_nhds (x:=ha*((T^2+e^2/J+T^2*Real.exp (2*J)/J)*(M^(-3:ℤ)+K) +e⁻¹*∫ t in Icc a b,∫ x,∫ y in {y:R3 | ‖x-y‖<=v},(4/3)*la J p (x-y)*‖q0 s c t x‖^6*‖q0 s c t y‖^2))).add ((p1.abs).const_mul 2)).add ((p3.abs).const_mul 4);exact le_of_tendsto_of_tendsto hv hu (oF p5)
