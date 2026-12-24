import OMAStatements.S_mo_203729
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Weierstrass
namespace MO203729
open MeasureTheory
open Set Filter Topology Function Real intervalIntegral Classical
open Finset hiding Icc Ioo Ioc Ico uIcc uIcc_comm univ mem_Icc
open Metric (ball closedBall sphere isOpen_ball mem_ball mem_closedBall mem_sphere isOpen_iff
  continuousAt_iff)
private abbrev Q0 {α β:Type*}[TopologicalSpace α] [TopologicalSpace β] (f : α → β):=Continuous f
private abbrev Q1 {α β:Type*}[TopologicalSpace α] [TopologicalSpace β] (f : α → β) (s:Set α):=
  ContinuousOn f s
private abbrev Q2(f:ℝ→ℝ) (μ:Measure ℝ) (a b:ℝ):=IntervalIntegrable f μ a b
private abbrev Q3 {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F] (f:ℝ→F) (f':F) (x:ℝ):=
  HasDerivAt f f' x
private abbrev Q5 {E F:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f:E→F):=ContDiff ℝ (⊤ : ℕ∞) f
private abbrev Q6 {E F:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f:E→F) (s:Set E):=ContDiffOn ℝ (⊤ : ℕ∞) f s
private abbrev Q7 {a b:ℝ} {f:ℝ→ℝ}(h:a≤b) (c:Q1 f (Icc a b)):Q2 f volume a b:=
  c.intervalIntegrable_of_Icc h
private abbrev Q9 {a b:ℝ} {f g:ℝ→ℝ}:=integral_mono_on (μ:=volume) (a:=a) (b:=b) (f:=f) (g:=g)
private abbrev Qa {a b c:ℝ}:Q2 (fun _=>c) volume a b:=intervalIntegrable_const
private abbrev Qb {a b:ℝ}(h:a≤b) {c:ℝ}(hc:0≤c):c*a≤c*b:=mul_le_mul_of_nonneg_left h hc
private abbrev Qc {a b:ℝ}(h:a≤b) {c:ℝ}(hc:0≤c):a*c≤b*c:=mul_le_mul_of_nonneg_right h hc
private abbrev Qd:(0:ℝ)≤1:=zero_le_one
private abbrev Qe:(0:ℝ)≤2:=zero_le_two
private abbrev Qf:(0:ℝ)<1:=zero_lt_one
private abbrev Qg(x:ℝ):0≤x^2:=sq_nonneg x
private abbrev Qh(x:ℝ):0 ≤ |x| := abs_nonneg x
private abbrev Qi(n:ℕ):Q0 (fun x:ℝ=>x^n):=continuous_pow n
private abbrev Qj {α β:Type*}[TopologicalSpace α] [TopologicalSpace β] {b:β}:Q0 (fun _ : α => b):=
  continuous_const
private abbrev Qk {α : Type*}[TopologicalSpace α]:Q0 (@id α):=continuous_id
private abbrev Ql {α β:Type*}[TopologicalSpace α] [TopologicalSpace β] {s:Set α} {b:β}:Q1 (fun _ :
  α => b) s:=continuousOn_const
private abbrev Qm {α : Type*}[TopologicalSpace α] {s:Set α}:Q1 id s:=continuousOn_id
private abbrev Qn(x:ℝ):Q3 (fun y:ℝ=>y) 1 x:=hasDerivAt_id' x
private abbrev Qq {a b:ℝ} {f f':ℝ→ℝ}:=integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (f:=f) (f':=f')
private abbrev Qr {a b c:ℝ} {f:ℝ→ℝ}:=integral_add_adjacent_intervals (μ:=volume) (a:=a) (b:=b) (c:=
  c) (f:=f)
private abbrev Qs {a b:ℝ} {f:ℝ→ℝ}(h:a≤b):=abs_integral_le_integral_abs (μ:=volume) (a:=a) (b:=b)
  (f:=f) h
private abbrev Qt {a b:ℝ} {f:ℝ→ℝ}:=integral_nonneg (μ:=volume) (a:=a) (b:=b) (f:=f)
private noncomputable abbrev Qu {α : Type*}[MeasureSpace α]:Measure α := volume
private abbrev Qo {s:ℝ}:Q0 (fun t:ℝ=>(s,t)):=Qj.prodMk Qk
private abbrev Qw {t:ℝ}:Q0 (fun s:ℝ=>(s,t)):=Qk.prodMk Qj
private abbrev Qy {a b:ℝ}(h:a≤b):=uIcc_of_le h
private abbrev Qz(r:ℝ) (f:ℝ→ℝ) {a b:ℝ}:(∫ x in a..b,r*f x)=r*∫ x in a..b,f x:=integral_const_mul r
  f
private abbrev QA {a b:ℝ} {f g:ℝ→ℝ}(h:EqOn f g (uIcc a b)):(∫ x in a..b,f x)=∫ x in a..b,g x:=
  integral_congr h
private abbrev QB {a b:ℝ} {f g:ℝ→ℝ}:=integral_add (μ:=volume) (a:=a) (b:=b) (f:=f) (g:=g)
private abbrev QC {a b:ℝ} {f g:ℝ→ℝ}:=integral_sub (μ:=volume) (a:=a) (b:=b) (f:=f) (g:=g)
private abbrev QD(c:ℝ) {a b:ℝ}:(∫ _:ℝ in a..b,c)=(b-a) • c:=integral_const c
private abbrev QF {a b:ℝ}(ha:0≤a) (hb:0≤b):0≤a+b:=add_nonneg ha hb
private abbrev QG {a b:ℝ}(ha:0≤a) (hb:0≤b):0≤a*b:=mul_nonneg ha hb
private abbrev QH {a b:ℝ}(ha:0≤a) (hb:0≤b):0≤a/b:=div_nonneg ha hb
private abbrev QI {a:ℝ}(h:0≤a) (n:ℕ):0≤a^n:=pow_nonneg h n
private abbrev QJ {α : Type*}[Add α] [Preorder α] [AddLeftMono α] [AddRightMono α] {a b c d :
  α}(h1:a≤b) (h2:c≤d):a+c≤b+d:=add_le_add h1 h2
private abbrev QK {a:ℝ}(h:0<a):0<a^2:=sq_pos_of_pos h
private abbrev QL {α : Type*}[LinearOrder α] (a b : α):=le_max_left a b
private abbrev QM {α : Type*}[LinearOrder α] (a b : α):=le_max_right a b
private abbrev QN(a:ℝ):=neg_le_abs a
private abbrev QO(a:ℝ):=le_abs_self a
private abbrev QP {a:ℝ}(h:0≤a):=abs_of_nonneg h
private abbrev QQ {a:ℝ}(h:0<a):=abs_of_pos h
private abbrev QR(a b:ℝ):a • b=a*b:=smul_eq_mul a b
private abbrev QS(x:ℝ):=exp_pos x
private abbrev QT {E F:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n:WithTop ℕ∞} {b:F}:ContDiff ℝ n (fun _:E=>b):=contDiff_const
private abbrev QU {E:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] {n:WithTop ℕ∞}:ContDiff ℝ n
  (@id E):=contDiff_id
private abbrev QV {n:WithTop ℕ∞}:ContDiff ℝ n (@Prod.fst ℝ ℝ):=contDiff_fst
private abbrev QW {n:WithTop ℕ∞}:ContDiff ℝ n (@Prod.snd ℝ ℝ):=contDiff_snd
private abbrev QX {n:ℕ}:((n:ℕ∞):WithTop ℕ∞)≤(⊤ : ℕ∞):=WithTop.coe_le_coe.mpr le_top
private abbrev QY {a:ℝ}(h:0<a):=half_pos h
private abbrev QZ {a b:ℝ}(ha:0≤a) (hb:1≤b):a≤b*a:=le_mul_of_one_le_left ha hb
private abbrev X0 {a b:ℝ}(ha:0≤a) (hb:1≤b):a≤a*b:=le_mul_of_one_le_right ha hb
private abbrev X1 {α : Type*}[Preorder α] {a b c : α} := @le_trans α _ a b c
private abbrev X2 {α : Type*}[Preorder α] {a b c : α} := @lt_of_le_of_lt α _ a b c
private abbrev X3 {α : Type*}[Preorder α] {a b c : α} := @lt_of_lt_of_le α _ a b c
private abbrev X4 {a b:ℝ}(ha:0≤a) (h:a≤b) (n:ℕ):=pow_le_pow_left₀ ha h n
private abbrev X5 {a b:ℝ}(ha:0<a) (hb:0≤b):0<a+b:=add_pos_of_pos_of_nonneg ha hb
private abbrev X6 {a b:ℝ}(ha:0≤a) (hb:0<b):0<a+b:=add_pos_of_nonneg_of_pos ha hb
private abbrev X7 {α : Type*} {p : α → Prop} {l:Filter α}(h:∀ x,p x):∀ᶠ x in l,p x:=
  Eventually.of_forall h
private abbrev X8 {α β:Type*}[TopologicalSpace β] {x:β} {f:Filter α}:Tendsto (fun _ : α => x) f
  (nhds x):=tendsto_const_nhds
private abbrev X9 {α : Type*} {f : α → ℝ} {l:Filter α} {a b:ℝ}[l.NeBot]:=tendsto_nhds_unique (f:=
  f) (l:=l) (a:=a) (b:=b)
private abbrev Xa := @Finset.Icc ℕ _
private abbrev Xb {a b x:ℕ}:x∈Finset.Icc a b↔a≤x∧x≤b:=Finset.mem_Icc
private noncomputable abbrev Xc:ℝ:=Real.pi
private abbrev Xh {F:Type*}[NormedAddCommGroup F] [NormedSpace ℝ F] (x:ℝ) (c:F):Q3 (fun _:ℝ=>c) 0
  x:=hasDerivAt_const x c
private abbrev Xl {x:ℝ}:DifferentiableAt ℝ exp x:=differentiableAt_exp
private abbrev Xm:Q0 exp:=continuous_exp
private abbrev Xn:Q5 exp:=contDiff_exp
private abbrev Xo:Q0 cos:=continuous_cos
private abbrev Xp:Q0 sin:=continuous_sin
private abbrev Xq(x:ℝ):=abs_cos_le_one x
private abbrev Xr(x:ℝ):=abs_sin_le_one x
private abbrev Q4:ℝ:=0
private abbrev Q8 {ι : Type*} {v2 vm:Finset ι} {f g : ι → ℝ}(ZI:v2=vm) (h₂:∀ x∈vm,f x=g x):∑ x∈v2,
  f x=∑ x∈vm,g x:=sum_congr ZI h₂
private abbrev Qv {ι α : Type*}[AddCommMonoid α] [Preorder α] [AddLeftMono α] {s:Finset ι} {f g :
  ι → α}(h:∀ i∈s,f i≤g i):∑ i∈s,f i≤∑ i∈s,g i:=sum_le_sum h
private abbrev QE {ι : Type*} {s:Finset ι} {f : ι → ℝ}(h:∀ i∈s,0≤f i):0≤∑ i∈s,f i:=sum_nonneg h
private abbrev Xe {x y:ℝ}:exp x≤exp y↔x≤y:=exp_le_exp
private abbrev Xs {x y:ℝ}(h:x≤y):sqrt x≤sqrt y:=sqrt_le_sqrt h
private abbrev Xt(x:ℝ):0≤sqrt x:=sqrt_nonneg x
private abbrev Xu(a:ℝ):a < ↑⌊a⌋₊ + 1:=Nat.lt_floor_add_one a
private abbrev Xv {E F:Type*}[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f:E→F) (x:E):=DifferentiableAt ℝ f x
private abbrev Xi {X:Type*}[TopologicalSpace X] {f:X→ℝ→ℝ}(hf:Q0 (uncurry f)) (a b:ℝ):Q0 (fun x=>∫
  t in a..b,f x t):=continuous_parametric_intervalIntegral_of_continuous' hf a b
private abbrev Xz(x:ℝ) : ‖x‖ = |x| := norm_eq_abs x
private abbrev Xd {ι : Type*} {a b:ℝ} {s:Finset ι} {f : ι → ℝ→ℝ}:=integral_finsetSum (μ:=volume)
  (a:=a) (b:=b) (s:=s) (f:=f)
private abbrev Xf {a b C:ℝ} {f:ℝ→ℝ}:=norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=C) (f:=f)
private abbrev Xg(f:ℝ→ℝ) {m:ℝ}(hm:m≠0) (d:ℝ) {a b:ℝ}:(∫ x in a..b,f (m*x+d))=m⁻¹ • ∫ x in m*a+
  d..m*b+d,f x:=integral_comp_mul_add f hm d
private abbrev Xj {ι : Type*} {s:Finset ι} {f g : ι → ℝ}:=sum_add_distrib (s:=s) (f:=f) (g:=g)
private abbrev Xk {a b:ℝ}:=le_of_forall_pos_le_add (a:=a) (b:=b)
private abbrev Xw {α : Type*}[Preorder α] (a : α):=eventually_ge_atTop a
private lemma z00 {F:ℝ→ℝ→ℝ}(hF:Q0 (uncurry F)) (c d:ℝ) : Q0 (fun s:ℝ=>∫ t in c..d,F s t):=Xi hF c d
private lemma z01 {F:ℝ→ℝ→ℝ}(hF:Q0 (uncurry F))
 {a b c d:ℝ}(yu:a≤b) (vx:c≤d) :
 (∫ s in a..b,∫ t in c..d,F s t)=∫ t in c..d,∫ s in a..b,F s t:=by
 simp_rw[integral_of_le yu,integral_of_le vx]
 have hint:IntegrableOn (uncurry F) (Ioc a b ×ˢ Ioc c d)
  (volume.prod Qu):=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 rw[IntegrableOn,←Measure.prod_restrict] at hint
 exact MeasureTheory.integral_integral_swap hint
private noncomputable def ds(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=deriv (fun x=>g x t) s
private noncomputable def dt(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=deriv (fun y=>g s y) t
private noncomputable def z02(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=iteratedDeriv 2 (fun x=>g x t) s
private noncomputable def z03(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=iteratedDeriv 2 (fun y=>g s y) t
private lemma z04 {n:ℕ∞} {g:ℝ→ℝ→ℝ} (hg:ContDiff ℝ (n+1) (uncurry g)) :
 ContDiff ℝ n (uncurry (ds g)):=by
 have h1:ContDiff ℝ n (fun p:ℝ × ℝ=>(fderiv ℝ (uncurry g) p) (1,0)):=
  (hg.fderiv_right (m:=n) le_rfl).clm_apply QT
 have heq:uncurry (ds g)=fun p:ℝ × ℝ=>(fderiv ℝ (uncurry g) p) (1,0):=by
  ext p
  have hd:Xv (uncurry g) p:=(hg.differentiable (by simp)).differentiableAt
  have hc:Q3 (fun x=>g x p.2) ((fderiv ℝ (uncurry g) p) (1,0)) p.1:=
   HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.1 hd.hasFDerivAt ((Qn p.1).prodMk (Xh p.1 p.2))
  exact hc.deriv
 rwa [heq]
private lemma z05 {n:ℕ∞} {g:ℝ→ℝ→ℝ} (hg:ContDiff ℝ (n+1) (uncurry g)) :
 ContDiff ℝ n (uncurry (dt g)):=by
 have h1:ContDiff ℝ n (fun p:ℝ × ℝ=>(fderiv ℝ (uncurry g) p) (0,1)):=
  (hg.fderiv_right (m:=n) le_rfl).clm_apply QT
 have heq:uncurry (dt g)=fun p:ℝ × ℝ=>(fderiv ℝ (uncurry g) p) (0,1):=by
  ext p
  have hd:Xv (uncurry g) p:=(hg.differentiable (by simp)).differentiableAt
  have hc:Q3 (fun y=>g p.1 y) ((fderiv ℝ (uncurry g) p) (0,1)) p.2:=
   HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.2 hd.hasFDerivAt ((Xh p.2 p.1).prodMk (Qn p.2))
  exact hc.deriv
 rwa [heq]
private lemma z06(g:ℝ→ℝ→ℝ) (s t:ℝ):z02 g s t=ds (ds g) s t:=by
 simp[z02,ds,iteratedDeriv_succ,iteratedDeriv_zero]
private lemma z07(g:ℝ→ℝ→ℝ) (s t:ℝ):z03 g s t=dt (dt g) s t:=by
 simp[z03,dt,iteratedDeriv_succ,iteratedDeriv_zero]
private lemma z08 {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 1 (uncurry g)) (s t:ℝ) : Q3 (fun x=>g x t) (ds g s t) s:=
 ((hg.comp (QU.prodMk QT)).differentiable one_ne_zero).differentiableAt.hasDerivAt
private lemma z09 {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 1 (uncurry g)) (s t:ℝ) : Q3 (fun y=>g s y) (dt g s t) t:=
 ((hg.comp (QT.prodMk QU)).differentiable one_ne_zero).differentiableAt.hasDerivAt
private lemma z0a {g:ℝ→ℝ→ℝ}(vj:∀ s t,g s (t+1)=g s t) (s t:ℝ) :
 dt g s (t+1)=dt g s t:=by
 have hfun:(fun y=>g s (y+1))=(fun y=>g s y):=funext (vj s)
 calc dt g s (t+1)=deriv (fun y=>g s (y+1)) t:=(deriv_comp_add_const (fun y=>g s y) 1 t).symm
  _=dt g s t:=by rw[hfun];rfl
private lemma z0b {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 2 (uncurry g)) : ContDiff ℝ 1 (uncurry (ds g)):=
 z04 (n:=1) (by change ContDiff ℝ 2 _;exact hg)
private lemma z0c {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 2 (uncurry g)) : ContDiff ℝ 1 (uncurry (dt g)):=
 z05 (n:=1) (by change ContDiff ℝ 2 _;exact hg)
private lemma z0d {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 2 (uncurry g)) :
 Q0 (uncurry (z02 g)):=by
 have h0:ContDiff ℝ 0 (uncurry (ds (ds g))):=z04 (n:=0) (by simpa using z0b hg)
 exact h0.continuous.congr fun p=>(z06 g p.1 p.2).symm
private lemma z0e {g:ℝ→ℝ→ℝ}(hg:ContDiff ℝ 2 (uncurry g)) :
 Q0 (uncurry (z03 g)):=by
 have h0:ContDiff ℝ 0 (uncurry (dt (dt g))):=z05 (n:=0) (by simpa using z0c hg)
 exact h0.continuous.congr fun p=>(z07 g p.1 p.2).symm
private noncomputable def z0f(δ r:ℝ):ℝ:=if 0<r then r^2/(r^2+δ^2) else 0
private noncomputable def z0g(δ r:ℝ):ℝ:=if 0<r then 2*δ^2*r/(r^2+δ^2)^2 else 0
private lemma z0h {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 0≤z0f δ r∧z0f δ r≤1:=by
 unfold z0f
 split_ifs with hr
 · exact⟨by positivity,div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
 · exact⟨le_rfl,Qd⟩
private lemma z0i {δ:ℝ}(hδ:0<δ) (r:ℝ):0≤z0g δ r:=by
 unfold z0g
 split_ifs with hr
 · positivity
 · exact le_rfl
private lemma z0j {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 r^2*z0g δ r≤δ:=by
 unfold z0g
 split_ifs with hr
 · have heq:r^2*(2*δ^2*r/(r^2+δ^2)^2) =(2*δ^2*r^3)/(r^2+δ^2)^2:=by ring
   rw[heq,div_le_iff₀ (by positivity)]
   nlinarith[QG (QG hδ.le (Qg (r-δ))) (Qg r),pow_pos hδ 3,pow_pos hδ 5,Qg r]
 · simp[hδ.le]
private lemma z0k {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 Q3 (z0f δ) (z0g δ r) r:=by
 by_cases hr:0<r
 · have hq:Q3 (fun x:ℝ=>x^2/(x^2+δ^2))
    (2*δ^2*r/(r^2+δ^2)^2) r:=by
    have hn:Q3 (fun x:ℝ=>x^2) (2*r) r:=by simpa using hasDerivAt_pow 2 r
    have hd:Q3 (fun x:ℝ=>x^2+δ^2) (2*r) r:=by
     simpa using hn.add_const (δ^2)
    refine (hn.div hd (by positivity)).congr_deriv ?_
    congr 1;ring
   simp only [z0g,hr,↓reduceIte]
   refine hq.congr_of_eventuallyEq ?_
   filter_upwards[lt_mem_nhds hr] with x hx
   simp[z0f,hx]
 · have hr':r≤0:=le_of_not_gt hr
   rcases hr'.lt_or_eq with yc | rfl
   · simp only [z0g,hr,↓reduceIte]
     refine (Xh r (0:ℝ)).congr_of_eventuallyEq ?_
     filter_upwards[gt_mem_nhds yc] with x hx
     simp[z0f,not_lt.mpr hx.le]
   · simp only [z0g,lt_irrefl,↓reduceIte]
     refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
     refine squeeze_zero_norm (fun t => ?_)
      (by simpa using ((continuous_abs.tendsto 0).div_const (δ^2)).mono_left nhdsWithin_le_nhds)
     simp only [z0f,zero_add,lt_irrefl,↓reduceIte,sub_zero,QR,norm_eq_abs]
     split_ifs with ht
     · rw[QP (by positivity),QQ ht]
       have:t⁻¹ * (t^2/(t^2+δ^2))=t/(t^2+δ^2):=by field_simp
       rw[this]
       exact div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith)
     · simp;positivity
private lemma z0l {δ:ℝ}(hδ:0<δ):Q0 (z0f δ):=
 (show Differentiable ℝ (z0f δ) from fun x=>(z0k hδ x).differentiableAt).continuous
private lemma z0m {δ:ℝ}(hδ:0<δ):Q0 (z0g δ):=by
 refine continuous_iff_continuousAt.mpr fun r => ?_
 by_cases hr:0<r
 · have hc:ContinuousAt (fun x:ℝ=>2*δ^2*x/(x^2+δ^2)^2) r:=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
   refine hc.congr ?_
   filter_upwards[lt_mem_nhds hr] with x hx
   simp[z0g,hx]
 · have hr':r≤0:=le_of_not_gt hr
   rcases hr'.lt_or_eq with yc | rfl
   · have YO:ContinuousAt (fun _:ℝ=>(0:ℝ)) r:=continuousAt_const
     refine YO.congr ?_
     filter_upwards[gt_mem_nhds yc] with x hx
     simp[z0g,not_lt.mpr hx.le]
   · rw[ContinuousAt]
     simp only [z0g,lt_irrefl,↓reduceIte]
     refine squeeze_zero_norm (fun x => ?_)
      (show Tendsto (fun x:ℝ=>(2:ℝ) * |x| / δ^2) (𝓝 0) (𝓝 0) from by
        simpa using (((Qj:Q0 fun _:ℝ=>(2:ℝ)).mul continuous_abs).tendsto 0).div_const (δ^2))
     dsimp only [z0g]
     split_ifs with hx
     · rw[Xz,QP (by positivity),QQ hx,div_le_div_iff₀ (by positivity) (by positivity)]
       have:δ^4≤(x^2+δ^2)^2:=by nlinarith[Qg x,Qg δ]
       nlinarith
     · simp;positivity
private lemma z0n {δ:ℝ}(hδ:0<δ):Monotone (z0f δ):=
 monotone_of_deriv_nonneg (fun r=>(z0k hδ r).differentiableAt)
  (fun r=>by rw[(z0k hδ r).deriv];exact z0i hδ r)
private noncomputable def z0o(δ r:ℝ):ℝ:=∫ u in (0:ℝ)..r,z0f δ u
private lemma z0p {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 Q3 (z0o δ) (z0f δ r) r:=by
 have hc:=z0l hδ
 exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
  (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
private lemma z0q {δ:ℝ}(hδ:0<δ):Q0 (z0o δ):=(show Differentiable ℝ (z0o δ) from
  fun x=>(z0p hδ x).differentiableAt).continuous
private lemma z0r {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 0≤z0o δ r∧z0o δ r≤r*z0f δ r:=by
 have hc:=z0l hδ;by_cases hr:0<r
 · refine⟨Qt hr.le fun u _=>(z0h hδ u).1,?_⟩
   calc z0o δ r≤∫ _ in (0:ℝ)..r,z0f δ r:=Q9 hr.le (hc.intervalIntegrable 0 r)
          Qa fun u hu=>z0n hδ hu.2
    _=r*z0f δ r:=by simp
 · have hr':r≤0:=le_of_not_gt hr
   have hz:z0o δ r=0:=by
    unfold z0o
    rw[integral_symm,neg_eq_zero]
    have:∫ u in r..(0:ℝ),z0f δ u=∫ _ in r..(0:ℝ),(0:ℝ):=QA fun u hu=>by
      rw[Qy hr'] at hu;simp[z0f,not_lt.mpr hu.2]
    simp[this]
   simp[hz,z0f,hr]
private lemma z0s {δ:ℝ}(hδ:0<δ) (r:ℝ) :
 z0o δ r≤max r 0∧max r 0-z0o δ r≤2*δ:=by
 set g:ℝ→ℝ:=fun u=>1-z0f δ u
 have vA:Q0 g:=Qj.sub (z0l hδ);by_cases hr:0<r
 · rw[max_eq_left hr.le]
   have vd:z0o δ r≤r:=X1 (z0r hδ r).2 (by nlinarith[(z0h hδ r).2])
   refine⟨vd,?_⟩
   have Jx:r-z0o δ r=∫ u in (0:ℝ)..r,g u:=by
    simp only [g,z0o]
    rw[QC intervalIntegrable_const ((z0l hδ).intervalIntegrable 0 r)];simp
   rw[Jx]
   by_cases hrd:r≤δ
   · calc ∫ u in (0:ℝ)..r,g u≤∫ _ in (0:ℝ)..r,(1:ℝ):=Q9 hr.le (vA.intervalIntegrable 0 r)
            Qa fun u _=>by simp only [g];linarith[(z0h hδ u).1]
      _=r:=by simp
      _≤2*δ:=by linarith
   · have v2h:δ<r:=lt_of_not_ge hrd
     rw[←Qr (vA.intervalIntegrable 0 δ) (vA.intervalIntegrable δ r)]
     have h1:∫ u in (0:ℝ)..δ,g u≤δ:=by
      calc ∫ u in (0:ℝ)..δ,g u≤∫ _ in (0:ℝ)..δ,(1:ℝ):=Q9 hδ.le (vA.intervalIntegrable 0 δ)
             Qa fun u _=>by simp only [g];linarith[(z0h hδ u).1]
       _=δ:=by simp
     have h2:∫ u in δ..r,g u≤δ:=by
      have hint:Q2 (fun u:ℝ=>δ^2*(u^2)⁻¹) Qu δ r:=Q7 v2h.le
        (Ql.mul (ContinuousOn.inv₀ (Qi 2).continuousOn
         fun u hu=>by nlinarith[hu.1]))
      have hdom:∫ u in δ..r,g u≤∫ u in δ..r,δ^2*(u^2)⁻¹ :=
       Q9 v2h.le (vA.intervalIntegrable δ r) hint fun u hu=>by
        have hu0:0<u:=X3 hδ hu.1;simp only [g,z0f,hu0,↓reduceIte]
        have:1-u^2/(u^2+δ^2)=δ^2/(u^2+δ^2):=by field_simp;ring_nf
        rw[this,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have vh:∫ u in δ..r,δ^2*(u^2)⁻¹ = δ-δ^2/r:=by
       have hd:∀ u∈uIcc δ r,Q3 (fun x:ℝ => -(δ^2/x)) (δ^2*(u^2)⁻¹) u:=fun u hu=>by
        rw[Qy v2h.le] at hu
        have hu0:u≠0:=by linarith[hu.1]
        refine (((Xh u (δ^2)).div (hasDerivAt_id u) hu0).neg).congr_deriv ?_
        simp only [id];field_simp;ring_nf
       rw[Qq hd hint]
       have:=hδ.ne';field_simp;ring_nf
      have:0≤δ^2/r:=by positivity
      linarith
     linarith
 · have hr':r≤0:=le_of_not_gt hr
   rw[max_eq_right hr']
   have hz:z0o δ r=0:=by
    have hp0:z0f δ r=0:=by simp[z0f,hr]
    nlinarith[(z0r hδ r).1,(z0r hδ r).2]
   rw[hz];exact⟨le_rfl,by linarith⟩
private lemma z0t {g:ℝ→ℝ→ℝ} (v1v:Q0 (uncurry g)) (vj:∀ s t,g s (t+1)=g s t)
 {aM aP:ℝ}
 (hM:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |g s t-aM| < ε)
 (hP:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |g s t-aP| < ε) :
 ∃ m M:ℝ,∀ s t,m≤g s t∧g s t≤M:=by
 obtain⟨S1,hS1⟩:=hM 1 Qf
 obtain⟨S2,hS2⟩:=hP 1 Qf
 set S:=max 1 (max S1 S2)
 have hK:IsCompact (Icc (-S) S ×ˢ Icc (0:ℝ) 1):=isCompact_Icc.prod isCompact_Icc
 have hSpos:0<S:=X3 Qf (QL _ _)
 have Yb:(Icc (-S) S ×ˢ Icc (0:ℝ) 1).Nonempty:=⟨(0,0),⟨⟨by linarith,by linarith⟩,⟨le_rfl,Qd⟩⟩⟩
 obtain⟨pmin,_,hmin⟩:=hK.exists_isMinOn Yb v1v.continuousOn
 obtain⟨pmax,_,Jl⟩:=hK.exists_isMaxOn Yb v1v.continuousOn
 refine⟨min (uncurry g pmin) (min (aM-1) (aP-1)),
  max (uncurry g pmax) (max (aM+1) (aP+1)),fun s t => ?_⟩
 by_cases hs1:s ≤ -S
 · have hS1le:S1≤S:=X1 (QL S1 S2) (QM 1 _)
   have h:=abs_lt.mp (hS1 s t (by linarith))
   exact⟨X1 (min_le_of_right_le (min_le_left _ _)) (by linarith[h.1]),
    X1 (by linarith[h.2]) (le_max_of_le_right (QL _ _))⟩
 · by_cases Vo:S≤s
   · have hS2le:S2≤S:=X1 (QM S1 S2) (QM 1 _)
     have h:=abs_lt.mp (hS2 s t (by linarith))
     exact⟨X1 (min_le_of_right_le (min_le_right _ _)) (by linarith[h.1]),
      X1 (by linarith[h.2]) (le_max_of_le_right (QM _ _))⟩
   · have Yj:Periodic (g s) 1:=vj s
     set t0:=t - ↑⌊t⌋
     have Z0:g s t0=g s t:=by
      simpa[t0,sub_eq_add_neg] using Yj.int_mul (-(⌊t⌋)) t
     have Ye:(s,t0)∈Icc (-S) S ×ˢ Icc (0:ℝ) 1:=
      ⟨⟨by linarith,by linarith⟩,⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩⟩
     rw[←Z0]
     exact⟨X1 (min_le_left _ _) (hmin Ye),X1 (Jl Ye) (QL _ _)⟩
private lemma z0u {g:ℝ→ℝ}(hg:Q0 g) {M η:ℝ}
 (hM:0<M) (hη:0<η) (hint:∫ t in Q4..1,(g t)^2≤M*(min η (η/sqrt M))^2) :
 ∫ t in Q4..1,|g t| ≤ η:=by
 set a:=sqrt M*min η (η/sqrt M)
 have ha:0<a:=mul_pos (sqrt_pos.mpr hM) (lt_min hη (div_pos hη (sqrt_pos.mpr hM)))
 have hja:∫ t in Q4..1,(g t)^2≤a^2:=by rwa [mul_pow,sq_sqrt hM.le]
 calc ∫ t in Q4..1,|g t|
  ≤ ∫ t in Q4..1,((g t)^2/(2*a)+a/2):=Q9 Qd (hg.abs.intervalIntegrable _ _)
        ((((hg.pow 2).div_const (2*a)).add Qj).intervalIntegrable _ _) fun t _=>by
        rw[show (g t)^2/(2*a)+a/2=((g t)^2+a^2)/(2*a) from by
         have:=ha.ne';field_simp,le_div_iff₀ (by positivity)]
        nlinarith[Qg (|g t| - a),sq_abs (g t)]
  _=(∫ t in Q4..1,(g t)^2)/(2*a)+a/2:=by
   have hi:Q2 (fun t=>(g t)^2/(2*a)) Qu 0 1:=((hg.pow 2).div_const (2*a)).intervalIntegrable _ _
   rw[QB hi Qa,intervalIntegral.integral_div,QD,QR];ring
  _≤a^2/(2*a)+a/2:=by gcongr
  _=a:=by have:=ha.ne';field_simp;ring_nf
  _≤sqrt M*(η/sqrt M):=Qb (min_le_right _ _) (by positivity)
  _=η:=mul_div_cancel₀ η (sqrt_pos.mpr hM).ne'
private lemma z0v {vl σ s w ds_w dt_w D:ℝ} (hs:s∈Icc (σ-2) (σ+2)) (hD : |D| ≤ vl * |w|) :
 let ζ:=(1-((s-σ)/2)^2)^2;let ζ' := -(s-σ)*(1-((s-σ)/2)^2)
 (1/4:ℝ)*ζ^2*ds_w^2 ≤(ζ^2*ds_w^2+2*ζ*ζ'*w*ds_w-(2*ζ*ζ'*w*D+ζ^2*ds_w*D) +
   ζ^2*dt_w^2)+((48+8*vl^2)/4)*w^2:=by
 intro ζ ζ'
 set u:=1-((s-σ)/2)^2;have hu0:0≤u:=by dsimp only [u];nlinarith[hs.1,hs.2]
 have hu1:u≤1:=by dsimp only [u];nlinarith[Qg ((s-σ)/2)]
 have hζ1:ζ≤1:=by change u^2≤1;nlinarith
 have v1M:ζ^2≤1:=by have:0≤ζ:=Qg u;nlinarith
 have v3U:ζ'^2≤4:=by
  have Vo:(s-σ)^2≤4:=by nlinarith[hs.1,hs.2]
  change (-(s-σ)*u)^2≤4;nlinarith[Qg (s-σ),Qg u,hζ1]
 have hD2:D^2≤vl^2*w^2:=by
  simpa[mul_pow,sq_abs] using X4 (Qh _) hD 2
 nlinarith[Qg (ζ*ds_w+2*ζ'*w),Qg (ζ*ds_w-2*ζ*D),Qg (ζ*D-ζ'*w),Qg (ζ*dt_w),Qc v3U (Qg w),
  Qc v1M (Qg D)]
private lemma z0w {w D dD:ℝ→ℝ→ℝ} {vl:ℝ}(Yu:0<vl) (Z9:ContDiff ℝ 2 (uncurry w))
 (yi:∀ s t,w s (t+1)=w s t)
 (Vt:Q0 (uncurry D))
 (Vb:Q0 (uncurry dD))
 (Vj:∀ s t,Q3 (fun x=>D x t) (dD s t) s)
 (yZ:∀ s t,|D s t| ≤ vl * |w s t|)
 (Jk:∀ s t,z02 w s t+z03 w s t=dD s t)
 (ZQ:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |w s t| < ε)
 {η:ℝ}(hη:0<η) (s₀:ℝ) :
 ∃ v2≤s₀,(∀ t,|w v2 t| ≤ η)∧∫ t in Q4..1,|ds w v2 t| ≤ η:=by
 have yE:ContDiff ℝ 1 (uncurry w):=Z9.of_le one_le_two
 have vJ:ContDiff ℝ 1 (uncurry (ds w)):=z0b Z9;have Zl:ContDiff ℝ 1 (uncurry (dt w)):=z0c Z9
 have K6:Q0 (uncurry (z02 w)):=z0d Z9;have YK:Q0 (uncurry (z03 w)):=z0e Z9;set K:ℝ:=48+8*vl^2
 have hKpos:0<K:=by positivity
 set ε : ℝ:=min η (η / √(8*K))
 have hε : 0 < ε := lt_min hη (div_pos hη (sqrt_pos.mpr (by positivity)))
 obtain⟨S,hS⟩:=ZQ ε hε
 set σ:ℝ:=min (s₀-1) (-S-2);set ζ:ℝ→ℝ:=fun s=>(1-((s-σ)/2)^2)^2
 set ζ':ℝ→ℝ:=fun s => -(s-σ)*(1-((s-σ)/2)^2)
 have Z5:Q0 ζ:=by fun_prop
 have v18:Q0 ζ':=by fun_prop
 have v3T:∀ s,Q3 ζ (ζ' s) s:=fun s=>by
  have h1:Q3 (fun x=>(x-σ)/2) (1/2) s:=by
   simpa using ((hasDerivAt_id s).sub_const σ).div_const 2
  have h2:Q3 (fun x=>1-((x-σ)/2)^2) (-((s-σ)/2)) s:=((h1.pow 2).const_sub 1).congr_deriv (by ring)
  exact (h2.pow 2).congr_deriv (by ring)
 have Kj:ζ (σ-2)=0∧ζ (σ+2)=0:=by
  constructor <;> (dsimp only [ζ];ring_nf)
 set J3:ℝ→ℝ→ℝ:=fun s t=>
  ζ s^2*(ds w s t)^2+2*ζ s*ζ' s*w s t*ds w s t -
  (2*ζ s*ζ' s*w s t*D s t+ζ s^2*ds w s t*D s t)
 set J2:ℝ→ℝ→ℝ:=fun s t=>ζ s^2*(dt w s t)^2
 set yd:ℝ→ℝ→ℝ:=fun s t => -(ζ s^2*w s t*(z02 w s t-dD s t))
 set yn:ℝ→ℝ→ℝ:=fun s t => -(ζ s^2*w s t*z03 w s t)
 have Y9:Q0 (uncurry J3):=by
  have hwc:=yE.continuous;have v30:=vJ.continuous
  exact ((((Z5.comp continuous_fst).pow 2).mul (v30.pow 2)).add
   ((((Qj.mul (Z5.comp continuous_fst)).mul (v18.comp continuous_fst)).mul hwc).mul v30)).sub
   (((((Qj.mul (Z5.comp continuous_fst)).mul (v18.comp continuous_fst)).mul hwc).mul Vt).add
    (((Z5.comp continuous_fst).pow 2).mul v30 |>.mul Vt))
 have YW:Q0 (uncurry J2):=((Z5.comp continuous_fst).pow 2).mul (Zl.continuous.pow 2)
 have YV:Q0 (uncurry yd):=
  ((((Z5.comp continuous_fst).pow 2).mul yE.continuous).mul (K6.sub Vb)).neg
 have Kf:Q0 (uncurry yn):=((((Z5.comp continuous_fst).pow 2).mul yE.continuous).mul YK).neg
 have v2J:∀ t,∫ s in (σ-2)..(σ+2),J3 s t=∫ s in (σ-2)..(σ+2),yd s t:=fun t=>by
  set G:ℝ→ℝ:=fun s=>ζ s^2*w s t*(D s t-ds w s t)
  have hGd:∀ s∈uIcc (σ-2) (σ+2),Q3 G (yd s t-J3 s t) s:=fun s _=>by
   have v1M:Q3 (fun x=>ζ x^2) (2*ζ s*ζ' s) s:=((v3T s).pow 2).congr_deriv (by ring)
   have hzw:=v1M.mul (z08 yE s t)
   have hDds:Q3 (fun x=>D x t-ds w x t) (dD s t-z02 w s t) s:=by
    rw[z06];exact (Vj s t).sub (z08 vJ s t)
   exact (hzw.mul hDds).congr_deriv (by dsimp only [J3,yd,Pi.mul_apply];ring)
  have ye:Q2 (fun s=>yd s t) volume (σ-2) (σ+2):=(YV.comp Qw).intervalIntegrable _ _
  have yr:Q2 (fun s=>J3 s t) volume (σ-2) (σ+2):=(Y9.comp Qw).intervalIntegrable _ _
  have hi:=Qq hGd (ye.sub yr);have hG0:G (σ+2)-G (σ-2)=0:=by simp[G,Kj.1,Kj.2]
  rw[hG0,QC ye yr] at hi
  linarith
 have v2I:∀ s,∫ t in Q4..1,J2 s t=∫ t in Q4..1,yn s t:=fun s=>by
  set H:ℝ→ℝ:=fun t=>ζ s^2*w s t*dt w s t
  have hHd:∀ t∈uIcc (0:ℝ) 1,Q3 H (J2 s t-yn s t) t:=fun t _=>by
   rw[show yn s t = -(ζ s^2*w s t*dt (dt w) s t) from by simp[yn,z07]]
   exact (((z09 yE s t).const_mul (ζ s^2)).mul
    (z09 Zl s t)).congr_deriv (by dsimp only [J2];ring)
  have ye:Q2 (fun t=>J2 s t) Qu 0 1:=(YW.comp Qo).intervalIntegrable _ _
  have yr:Q2 (fun t=>yn s t) Qu 0 1:=(Kf.comp Qo).intervalIntegrable _ _
  have hi:=Qq hHd (ye.sub yr)
  have hH0:H 1-H 0=0:=by
   have a:=yi s 0;have b:=z0a yi s 0;simp only [zero_add] at a b;simp[H,a,b]
  rw[hH0,QC ye yr] at hi
  linarith
 have v3X:∫ s in (σ-2)..(σ+2),∫ t in Q4..1,(J3 s t+J2 s t)=0:=by
  have Zq:∀ s,∫ t in Q4..1,(J3 s t+J2 s t) =(∫ t in Q4..1,J3 s t)+(∫ t in Q4..1,J2 s t):=fun s=>
   QB ((Y9.comp Qo).intervalIntegrable _ _) ((YW.comp Qo).intervalIntegrable _ _)
  simp_rw[Zq]
  rw[QB ((z00 Y9 0 1).intervalIntegrable _ _) ((z00 YW 0 1).intervalIntegrable _ _)]
  rw[z01 Y9 (by linarith) Qd]
  simp_rw[v2J,v2I]
  rw[←z01 YV (by linarith) Qd,←QB
    ((z00 YV 0 1).intervalIntegrable _ _)
    ((z00 Kf 0 1).intervalIntegrable _ _)]
  have h0s:∀ s,(∫ t in Q4..1,yd s t)+(∫ t in Q4..1,yn s t)=0:=fun s=>by
   have ye:Q2 (fun t=>yd s t) Qu 0 1:=(YV.comp Qo).intervalIntegrable _ _
   have yr:Q2 (fun t=>yn s t) Qu 0 1:=(Kf.comp Qo).intervalIntegrable _ _
   rw[←QB ye yr]
   have h0t:∀ t,yd s t+yn s t=0:=fun t=>by
    have hp:z02 w s t-dD s t+z03 w s t=0:=by linarith[Jk s t]
    calc yd s t+yn s t = -(ζ s^2*w s t*(z02 w s t-dD s t+z03 w s t)):=by
          dsimp only [yd,yn];ring
     _=0:=by rw[hp,mul_zero,neg_zero]
   simp[h0t]
  simp[h0s]
 have v2q:∀ s∈Icc (σ-2) (σ+2),∀ t:ℝ,(1/4:ℝ)*ζ s^2*(ds w s t)^2 ≤
   (J3 s t+J2 s t)+(K/4)*(w s t)^2:=fun s hs t=>
  z0v hs (yZ s t)
 set Lf:ℝ→ℝ→ℝ:=fun s t=>(1/4:ℝ)*ζ s^2*(ds w s t)^2
 set Wf:ℝ→ℝ→ℝ:=fun s t=>(K/4)*(w s t)^2
 have WW:Q0 (uncurry Lf):=(Qj.mul ((Z5.comp continuous_fst).pow 2)).mul (vJ.continuous.pow 2)
 have WN:Q0 (uncurry Wf):=Qj.mul (yE.continuous.pow 2)
 have hup:∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Lf s t≤K * ε ^ 2:=by
  have hAc:Q0 (uncurry (fun s t=>J3 s t+J2 s t)):=Y9.add YW
  have hAWc:Q0 (uncurry (fun s t=>(J3 s t+J2 s t)+Wf s t)):=hAc.add WN
  have hm:∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Lf s t ≤
   ∫ s in (σ-2)..(σ+2),∫ t in Q4..1,((J3 s t+J2 s t)+Wf s t):=
   Q9 (by linarith)
    ((z00 WW 0 1).intervalIntegrable _ _)
    ((z00 hAWc 0 1).intervalIntegrable _ _) fun s hs=>
    Q9 Qd ((WW.comp Qo).intervalIntegrable _ _) ((hAWc.comp Qo).intervalIntegrable _ _)
     fun t _=>v2q s hs t
  have J6:∫ s in (σ-2)..(σ+2),∫ t in Q4..1,((J3 s t+J2 s t)+Wf s t) =
   ∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Wf s t:=by
   have ha:∀ s,∫ t in Q4..1,((J3 s t+J2 s t)+Wf s t) =
    (∫ t in Q4..1,(J3 s t+J2 s t))+(∫ t in Q4..1,Wf s t):=fun s=>
    QB ((hAc.comp Qo).intervalIntegrable _ _) ((WN.comp Qo).intervalIntegrable _ _)
   simp_rw[ha]
   rw[QB ((z00 hAc 0 1).intervalIntegrable _ _) ((z00 WN 0 1).intervalIntegrable _ _),v3X,zero_add]
  have hwb:∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Wf s t≤K * ε ^ 2:=by
   calc ∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Wf s t
    ≤ ∫ _ in (σ-2)..(σ+2),(K/4) * ε ^ 2:=Q9 (by linarith)
          ((z00 WN 0 1).intervalIntegrable _ _)
          Qa fun s hs=>by
           have hsS:s ≤ -S:=by linarith[hs.2,min_le_right (s₀-1) (-S-2)]
           calc ∫ t in Q4..1,Wf s t≤∫ _ in Q4..1,(K/4) * ε ^ 2:=Q9 Qd
                  ((WN.comp Qo).intervalIntegrable _ _)
                  Qa fun t _=>Qb
                   (by simpa[sq_abs] using X4 (Qh _) (hS s t hsS).le 2)
                   (by positivity)
            _=(K/4) * ε ^ 2:=by simp
    _=K * ε ^ 2:=by simp;ring_nf
  linarith
 set J:ℝ→ℝ:=fun s=>∫ t in Q4..1,(ds w s t)^2
 have hJc:Q0 J:=z00 (F:=fun s t=>(ds w s t)^2) ((Qi 2).comp vJ.continuous) 0 1
 obtain⟨v2,JO,VI⟩:=isCompact_Icc.exists_isMinOn
  (⟨σ,by linarith,by linarith⟩:(Icc (σ-1) (σ+1)).Nonempty) hJc.continuousOn
 have v3p:J v2≤8*K * ε ^ 2:=by
  have vA:Q0 (fun s=>∫ t in Q4..1,Lf s t):=z00 WW 0 1
  have hgnn:∀ s,0≤∫ t in Q4..1,Lf s t:=fun s=>Qt Qd fun t _=>by dsimp only [Lf];positivity
  have h1:(1/16:ℝ)*(2*J v2)≤∫ s in (σ-1)..(σ+1),∫ t in Q4..1,Lf s t:=by
   have hci:(1/16:ℝ)*(2*J v2)=∫ _ in (σ-1)..(σ+1),(1/16:ℝ)*J v2:=by
    rw[QD,QR];ring
   rw[hci]
   refine Q9 (by linarith) intervalIntegrable_const
    (vA.intervalIntegrable _ _) fun s hs => ?_
   have v1L:(1/16:ℝ)≤(1/4:ℝ)*ζ s^2:=by
    have hu:(3/4:ℝ)≤1-((s-σ)/2)^2:=by nlinarith[hs.1,hs.2]
    have hζlo:(9/16:ℝ)≤ζ s:=by change (9/16:ℝ)≤(1-((s-σ)/2)^2)^2;nlinarith
    nlinarith
   calc (1/16:ℝ)*J v2≤(1/16:ℝ)*J s:=Qb (VI hs) (by norm_num)
    _≤((1/4:ℝ)*ζ s^2)*J s:=Qc v1L
      (Qt Qd fun _ _=>Qg _)
    _=∫ t in Q4..1,Lf s t:=by
     dsimp only [J,Lf];exact (intervalIntegral.integral_const_mul ((1/4:ℝ)*ζ s^2) (fun t=>(ds w s
       t)^2)).symm
  have h2:∫ s in (σ-1)..(σ+1),∫ t in Q4..1,Lf s t ≤∫ s in (σ-2)..(σ+2),∫ t in Q4..1,Lf s t:=by
   rw[←Qr (vA.intervalIntegrable (σ-2) (σ-1)) (vA.intervalIntegrable (σ-1) (σ+2)),←Qr
     (vA.intervalIntegrable (σ-1) (σ+1)) (vA.intervalIntegrable (σ+1) (σ+2))]
   linarith[intervalIntegral.integral_nonneg (μ:=Qu) (by linarith:σ-2≤σ-1) fun s _=>hgnn s,
    intervalIntegral.integral_nonneg (μ:=Qu) (by linarith:σ+1≤σ+2) fun s _=>hgnn s]
  linarith
 refine⟨v2,by linarith[JO.2,min_le_left (s₀-1) (-S-2)],
  fun t=>X1 (hS v2 t (by linarith[JO.2,min_le_right (s₀-1) (-S-2)])).le
   (min_le_left _ _),?_⟩
 exact z0u (vJ.continuous.comp Qo)
  (by positivity:0<8*K) hη v3p
private lemma z0x {w D dD:ℝ→ℝ→ℝ} {vl:ℝ}(Yu:0<vl) (Z9:ContDiff ℝ 2 (uncurry w))
 (yi:∀ s t,w s (t+1)=w s t)
 (Vt:Q0 (uncurry D))
 (Vb:Q0 (uncurry dD))
 (Vj:∀ s t,Q3 (fun x=>D x t) (dD s t) s)
 (yZ:∀ s t,|D s t| ≤ vl * |w s t|)
 (Jk:∀ s t,z02 w s t+z03 w s t=dD s t)
 {δ:ℝ}(hδ:0<δ) {v2 s:ℝ}(hs:v2≤s) :
 (∫ t in Q4..1,z0f δ (w s t)*(D s t-ds w s t)) ≤
 (∫ t in Q4..1,z0f δ (w v2 t)*(D v2 t-ds w v2 t)) +(1/2:ℝ)*vl^2*(s-v2)*δ:=by
 have yE:ContDiff ℝ 1 (uncurry w):=Z9.of_le one_le_two;have vJ:=z0b Z9;have Zl:=z0c Z9
 have K6:=z0d Z9;have YK:=z0e Z9;have J4:=z0l hδ;have Vu:=z0m hδ
 set q:ℝ→ℝ→ℝ:=fun x t=>
  z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2) +
  z0f δ (w x t)*(dD x t-z02 w x t)
 have V3:Q0 (uncurry q):=
  ((Vu.comp yE.continuous).mul ((vJ.continuous.mul Vt).sub (vJ.continuous.pow 2))).add
   ((J4.comp yE.continuous).mul (Vb.sub K6))
 have v2Q:∀ t,z0f δ (w s t)*(D s t-ds w s t) -
  z0f δ (w v2 t)*(D v2 t-ds w v2 t)=∫ x in v2..s,q x t:=fun t=>by
  have hqd:∀ x∈uIcc v2 s,Q3 (fun z=>z0f δ (w z t)*(D z t-ds w z t)) (q x t) x:=fun x _=>by
   have h1:Q3 (fun z=>z0f δ (w z t)) (z0g δ (w x t)*ds w x t) x:=
    HasDerivAt.comp (h₂:=z0f δ) x (z0k hδ (w x t)) (z08 yE x t)
   have h2:Q3 (fun z=>D z t-ds w z t) (dD x t-z02 w x t) x:=by
    rw[z06];exact (Vj x t).sub (z08 vJ x t)
   exact (h1.mul h2).congr_deriv (by dsimp only [q];ring)
  exact (Qq hqd ((V3.comp Qw).intervalIntegrable _ _)).symm
 have v2P:∀ x,∫ t in Q4..1,z0f δ (w x t)*z03 w x t =
  -(∫ t in Q4..1,z0g δ (w x t)*(dt w x t)^2):=fun x=>by
  set H:ℝ→ℝ:=fun t=>z0f δ (w x t)*dt w x t
  have hHd:∀ t∈uIcc (0:ℝ) 1,Q3 H
   (z0g δ (w x t)*(dt w x t)^2+z0f δ (w x t)*z03 w x t) t:=fun t _=>by
   have h1:Q3 (fun y=>z0f δ (w x y)) (z0g δ (w x t)*dt w x t) t:=
    HasDerivAt.comp (h₂:=z0f δ) t (z0k hδ (w x t)) (z09 yE x t)
   have h2:Q3 (fun y=>dt w x y) (z03 w x t) t:=by
    rw[z07];exact z09 Zl x t
   exact (h1.mul h2).congr_deriv (by ring)
  have hc1:Q0 (fun t=>z0g δ (w x t)*(dt w x t)^2):=
   ((Vu.comp yE.continuous).mul (Zl.continuous.pow 2)).comp Qo
  have hc2:Q0 (fun t=>z0f δ (w x t)*z03 w x t):=((J4.comp yE.continuous).mul YK).comp Qo
  have hi:=Qq hHd
   ((hc1.add hc2).intervalIntegrable _ _)
  have h0:H 1-H 0=0:=by
   have a:=yi x 0;have b:=z0a yi x 0;simp only [zero_add] at a b;simp[H,a,b]
  rw[h0,QB (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hi
  linarith
 have hFi:∀ x,Q2
  (fun t=>z0f δ (w x t)*(D x t-ds w x t)) Qu 0 1:=fun x=>
  (((J4.comp yE.continuous).mul (Vt.sub vJ.continuous)).comp Qo).intervalIntegrable _ _
 have Jx:(∫ t in Q4..1,z0f δ (w s t)*(D s t-ds w s t)) -
  (∫ t in Q4..1,z0f δ (w v2 t)*(D v2 t-ds w v2 t)) =
  ∫ x in v2..s,∫ t in Q4..1,q x t:=by
  rw[←QC (hFi s) (hFi v2)]
  simp_rw[v2Q]
  exact (z01 V3 hs Qd).symm
 have hqbd:∀ x,∫ t in Q4..1,q x t≤(1/2:ℝ)*vl^2*δ:=fun x=>by
  have hqeq:∀ t,q x t =z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2) +
   z0f δ (w x t)*z03 w x t:=fun t=>by
   have v0:dD x t-z02 w x t=z03 w x t:=by linarith[Jk x t]
   simp only [q,v0]
  simp_rw[hqeq]
  have hc1:Q0
   (fun t=>z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2)):=
   ((Vu.comp yE.continuous).mul ((vJ.continuous.mul Vt).sub (vJ.continuous.pow 2))).comp Qo
  have hc2:Q0 (fun t=>z0f δ (w x t)*z03 w x t):=((J4.comp yE.continuous).mul YK).comp Qo
  rw[QB (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),v2P x]
  have hdt_nn:0≤∫ t in Q4..1,z0g δ (w x t)*(dt w x t)^2:=Qt Qd fun t _=>QG (z0i hδ _) (Qg _)
  have h1:∫ t in Q4..1,z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2) ≤(1/2:ℝ)*vl^2*δ:=by
   calc ∫ t in Q4..1,z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2)
    ≤ ∫ _ in Q4..1,(1/2:ℝ)*vl^2*δ:=Q9 Qd (hc1.intervalIntegrable _ _)
          Qa fun t _=>by
          have hD2:(D x t)^2≤vl^2*(w x t)^2:=by
           simpa[mul_pow,sq_abs] using X4 (Qh _) (yZ x t) 2
          have ZD:ds w x t*D x t-(ds w x t)^2 ≤(1/2:ℝ)*vl^2*(w x t)^2:=by
           nlinarith[Qg (ds w x t-(1/2:ℝ)*D x t),Qg (ds w x t)]
          calc z0g δ (w x t)*(ds w x t*D x t-(ds w x t)^2)
           ≤ z0g δ (w x t)*((1/2:ℝ)*vl^2*(w x t)^2):=Qb ZD (z0i hδ _)
           _=(1/2:ℝ)*vl^2*((w x t)^2*z0g δ (w x t)):=by ring
           _≤(1/2:ℝ)*vl^2*δ:=Qb (z0j hδ _) (by positivity)
    _=(1/2:ℝ)*vl^2*δ:=by simp
  have:=Yu.le
  linarith
 have hint_bd:∫ x in v2..s,∫ t in Q4..1,q x t≤(1/2:ℝ)*vl^2*(s-v2)*δ:=by
  calc ∫ x in v2..s,∫ t in Q4..1,q x t
   ≤ ∫ _ in v2..s,(1/2:ℝ)*vl^2*δ:=Q9 hs ((z00 V3 0 1).intervalIntegrable _ _) Qa fun x _=>hqbd x
   _=(1/2:ℝ)*vl^2*(s-v2)*δ:=by simp;ring_nf
 linarith
private lemma z0y {E v8 vg:ℝ→ℝ→ℝ} {aM aP:ℝ}
 (vY:ContDiff ℝ 2 (uncurry v8)) (yf:ContDiff ℝ 2 (uncurry vg))
 (Ze:∀ s t,v8 s (t+1)=v8 s t) (Zd:∀ s t,vg s (t+1)=vg s t)
 (YJ:∀ s t,z02 v8 s t+z03 v8 s t-exp (v8 s t)*ds v8 s t=E s t)
 (YI:∀ s t,z02 vg s t+z03 vg s t-exp (vg s t)*ds vg s t=E s t)
 (Zv:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |v8 s t-aM| < ε)
 (Zt:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |v8 s t-aP| < ε)
 (Zu:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |vg s t-aM| < ε)
 (Zs:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |vg s t-aP| < ε) :
 ∀ s t,v8 s t≤vg s t:=by
 obtain⟨v9,M₁,v1x⟩:=z0t vY.continuous Ze Zv Zt
 obtain⟨va,M₂,WF⟩:=z0t yf.continuous Zd Zu Zs
 set v0h:=min v9 va;set YX:=max M₁ M₂;set v3:=exp v0h;set vl:=exp YX;have vZ:0<v3:=QS v0h
 have Yu:0<vl:=QS YX;set w:ℝ→ℝ→ℝ:=fun s t=>v8 s t-vg s t
 set D:ℝ→ℝ→ℝ:=fun s t=>exp (v8 s t)-exp (vg s t)
 set dD:ℝ→ℝ→ℝ:=fun s t=>exp (v8 s t)*ds v8 s t-exp (vg s t)*ds vg s t
 have Z9:ContDiff ℝ 2 (uncurry w):=vY.sub yf;have yE:ContDiff ℝ 1 (uncurry w):=Z9.of_le one_le_two
 have vJ:=z0b Z9;have yi:∀ s t,w s (t+1)=w s t:=fun s t=>by simp[w,Ze,Zd]
 have Vt:Q0 (uncurry D):=(Xm.comp vY.continuous).sub (Xm.comp yf.continuous)
 have Vb:Q0 (uncurry dD):=((Xm.comp vY.continuous).mul (z0b vY).continuous).sub
   ((Xm.comp yf.continuous).mul (z0b yf).continuous)
 have Vj:∀ s t,Q3 (fun x=>D x t) (dD s t) s:=fun s t=>
  ((z08 (vY.of_le one_le_two) s t).exp).sub ((z08 (yf.of_le one_le_two) s t).exp)
 have Jk:∀ s t,z02 w s t+z03 w s t=dD s t:=fun s t=>by
  have hs:z02 w s t=z02 v8 s t-z02 vg s t:=by
   rw[z06,z06,z06]
   have:(fun x=>ds w x t)=fun x=>ds v8 x t-ds vg x t:=funext fun x=>
    ((z08 (vY.of_le one_le_two) x t).sub (z08 (yf.of_le one_le_two) x t)).deriv
   rw[ds,this]
   exact ((z08 (z0b vY) s t).sub (z08 (z0b yf) s t)).deriv
  have ht:z03 w s t=z03 v8 s t-z03 vg s t:=by
   rw[z07,z07,z07]
   have:(fun y=>dt w s y)=fun y=>dt v8 s y-dt vg s y:=funext fun y=>
    ((z09 (vY.of_le one_le_two) s y).sub (z09 (yf.of_le one_le_two) s y)).deriv
   rw[dt,this]
   exact ((z09 (z0c vY) s t).sub (z09 (z0c yf) s t)).deriv
  dsimp only [dD];linarith[YJ s t,YI s t]
 have yZ:∀ s t,|D s t| ≤ vl * |w s t| := fun s t=>
  (convex_Icc v0h YX).norm_image_sub_le_of_norm_deriv_le (fun _ _=>Xl)
   (fun x hx=>by
    rw[Real.deriv_exp,norm_eq_abs,QQ (QS x)]
    exact Xe.mpr hx.2)
   ⟨X1 (min_le_right _ _) (WF s t).1,X1 (WF s t).2 (QM _ _)⟩
   ⟨X1 (min_le_left _ _) (v1x s t).1,X1 (v1x s t).2 (QL _ _)⟩
 have v06:∀ s t,0<w s t→v3*w s t≤D s t:=fun s t vi=>by
  have yc:vg s t<v8 s t:=sub_pos.mp vi
  obtain⟨ξ,hξ,JR⟩:=exists_deriv_eq_slope exp yc Xm.continuousOn differentiable_exp.differentiableOn
  rw[Real.deriv_exp,eq_div_iff (sub_ne_zero.mpr yc.ne')] at JR
  have hξm:v0h≤ξ:=X1 (X1 (min_le_right _ _) (WF s t).1) hξ.1.le
  calc v3*w s t≤exp ξ*(v8 s t-vg s t):=Qc (Xe.mpr hξm) vi.le
   _=D s t:=JR
 have ZQ:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |w s t| < ε := fun ε hε => by
  obtain⟨S1,h1⟩:=Zv (ε / 2) (QY hε)
  obtain⟨S2,h2⟩:=Zu (ε / 2) (QY hε)
  refine⟨max S1 S2,fun s t hs => ?_⟩
  have a1:=h1 s t (by linarith[QL S1 S2])
  have a2:=h2 s t (by linarith[QM S1 S2])
  calc |v8 s t-vg s t| = |(v8 s t-aM)-(vg s t-aM)| := by ring_nf
   _ ≤ |v8 s t-aM| + |vg s t-aM| := abs_sub _ _
   _ < ε := by linarith
 have v1W:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |w s t| < ε := fun ε hε => by
  obtain⟨S1,h1⟩:=Zt (ε / 2) (QY hε)
  obtain⟨S2,h2⟩:=Zs (ε / 2) (QY hε)
  refine⟨max S1 S2,fun s t hs => ?_⟩
  have a1:=h1 s t (by linarith[QL S1 S2])
  have a2:=h2 s t (by linarith[QM S1 S2])
  calc |v8 s t-vg s t| = |(v8 s t-aP)-(vg s t-aP)| := by ring_nf
   _ ≤ |v8 s t-aP| + |vg s t-aP| := abs_sub _ _
   _ < ε := by linarith
 set P:ℝ→ℝ:=fun s=>∫ t in Q4..1,max (w s t) 0
 have v0V:∀ s₀:ℝ,P s₀≤0:=fun s₀=>by
  refine Xk fun ε hε => ?_
  rw[zero_add]
  set η:=v3*(ε / 2)/(vl+1)
  obtain⟨v2,JO,v1V,hdss₁⟩:=z0w Yu Z9 yi Vt Vb Vj
   yZ Jk ZQ (by positivity:0<η) s₀
  obtain⟨SR,hSR⟩:=v1W 1 Qf
  set R:=max (max s₀ SR) (s₀+(log (2 / ε)+1)/v3);have VJ:s₀≤R:=X1 (QL s₀ SR) (QL _ _)
  have hSRR:SR≤R:=X1 (QM s₀ SR) (QL _ _)
  have hexpR:exp (-v3*(R-s₀)) ≤ ε / 2:=by
   have hR2:s₀+(log (2 / ε)+1)/v3≤R:=QM _ _;have h1:(log (2 / ε)+1)/v3≤R-s₀:=by linarith
   rw[div_le_iff₀ vZ] at h1
   have h2 : -v3*(R-s₀)≤log (ε / 2):=by
    have:log (ε / 2) = -log (2 / ε):=by rw[←Real.log_inv,inv_div]
    linarith
   exact X1 (Xe.mpr h2) (exp_log (QY hε)).le
  have v2U:∀ δ>0,P s₀≤exp (-v3*(R-s₀))*P R + ε / 2 +(2+vl^2*(R-v2)/(2*v3))*δ:=fun δ hδ=>by
   have J4:=z0l hδ;have KY:=z0q hδ;set Pδ:ℝ→ℝ:=fun s=>∫ t in Q4..1,z0o δ (w s t)
   have v3l:∀ s,Q3 Pδ (∫ t in Q4..1,z0f δ (w s t)*ds w s t) s:=fun s=>by
    obtain⟨B,hB⟩:=(isCompact_Icc.prod isCompact_Icc :
     IsCompact (Icc (s-1) (s+1) ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn
     vJ.continuous.continuousOn
    have v2a:Ioo (s-1) (s+1)∈𝓝 s:=Ioo_mem_nhds (by linarith) (by linarith)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun x t=>z0o δ (w x t))
     (F':=fun x t=>z0f δ (w x t)*ds w x t)
     (bound:=fun _=>max B 0)
     v2a
     (X7 fun _=>
      (KY.comp (yE.continuous.comp Qo)).aestronglyMeasurable)
     ((KY.comp (yE.continuous.comp Qo)).intervalIntegrable _ _)
     (((J4.comp yE.continuous).mul vJ.continuous).comp Qo).aestronglyMeasurable
     (ae_of_all _ fun t ht x hx=>by
      have ht':t∈Ioc (0:ℝ) 1:=by rwa [Set.uIoc_of_le Qd] at ht
      rw[Xz,abs_mul,QP (z0h hδ _).1]
      calc z0f δ (w x t) * |ds w x t| ≤ 1 * |ds w x t| :=Qc (z0h hδ _).2 (Qh _)
       _ = ‖uncurry (ds w) (x,t)‖ := by simp[norm_eq_abs]
       _≤max B 0:=X1 (hB (x,t) ⟨⟨hx.1.le,hx.2.le⟩,⟨ht'.1.le,ht'.2⟩⟩)
        (QL _ _))
     intervalIntegrable_const
     (ae_of_all _ fun t _ x _=>HasDerivAt.comp (h₂:=z0o δ) x (z0p hδ (w x t)) (z08 yE x t))).2
   have hFs₁:∫ t in Q4..1,z0f δ (w v2 t)*(D v2 t-ds w v2 t)≤v3*(ε / 2):=by
    have hca:Q0 (fun t => |ds w v2 t|):=(vJ.continuous.comp Qo).abs
    calc ∫ t in Q4..1,z0f δ (w v2 t)*(D v2 t-ds w v2 t)
     ≤ ∫ t in Q4..1,(vl*η + |ds w v2 t|):=Q9 Qd
           ((((J4.comp yE.continuous).mul (Vt.sub vJ.continuous)).comp Qo).intervalIntegrable _ _)
           ((Qj.add hca).intervalIntegrable _ _) fun t _=>by
           have hpb:=z0h hδ (w v2 t);have h2 : |D v2 t| ≤ vl*η:=X1 (yZ v2 t) (Qb (v1V t) Yu.le)
           have h1:D v2 t-ds w v2 t≤vl*η + |ds w v2 t| := by
            linarith[QO (D v2 t),QN (ds w v2 t)]
           calc z0f δ (w v2 t)*(D v2 t-ds w v2 t)
            ≤ z0f δ (w v2 t)*(vl*η + |ds w v2 t|):=Qb h1 hpb.1
            _≤1*(vl*η + |ds w v2 t|):=Qc hpb.2 (by positivity)
            _=vl*η + |ds w v2 t| := one_mul _
     _=vl*η+∫ t in Q4..1,|ds w v2 t| := by
      rw[QB intervalIntegrable_const (hca.intervalIntegrable _ _)];simp
     _≤(vl+1)*η:=by linarith
     _=v3*(ε / 2):=by simp only [η];field_simp
   set Mδ:=v3*(ε / 2)+(1/2:ℝ)*vl^2*(R-v2)*δ;have v0W:0≤Mδ:=by have:v2≤R:=X1 JO VJ;positivity
   have hode:∀ s∈Icc s₀ R,v3*Pδ s-(∫ t in Q4..1,z0f δ (w s t)*ds w s t)≤Mδ:=fun s hs=>by
    have h1:v3*Pδ s≤∫ t in Q4..1,z0f δ (w s t)*D s t:=by
     rw[←Qz]
     refine Q9 Qd ((Qj.mul (KY.comp (yE.continuous.comp Qo))).intervalIntegrable _ _)
      ((((J4.comp yE.continuous).mul Vt).comp
       Qo).intervalIntegrable _ _) fun t _=>by
      by_cases vi:0<w s t
      · calc v3*z0o δ (w s t)
              ≤ v3*(w s t*z0f δ (w s t)):=Qb (z0r hδ _).2 vZ.le
         _=z0f δ (w s t)*(v3*w s t):=by ring
         _≤z0f δ (w s t)*D s t:=Qb (v06 s t vi) (z0h hδ _).1
      · have hp0:z0f δ (w s t)=0:=by simp[z0f,vi]
        have hP0:z0o δ (w s t)=0:=by
         nlinarith[(z0r hδ (w s t)).1,(z0r hδ (w s t)).2]
        simp[hp0,hP0]
    have v0:(∫ t in Q4..1,z0f δ (w s t)*D s t) -
     (∫ t in Q4..1,z0f δ (w s t)*ds w s t) =
     ∫ t in Q4..1,z0f δ (w s t)*(D s t-ds w s t):=by
     have ye:Q2 (fun t=>z0f δ (w s t)*D s t) Qu 0 1:=(((J4.comp yE.continuous).mul Vt).comp
       Qo).intervalIntegrable _ _
     have yr:Q2 (fun t=>z0f δ (w s t)*ds w s t) Qu 0 1:=
      (((J4.comp yE.continuous).mul vJ.continuous).comp Qo).intervalIntegrable _ _
     rw[←QC ye yr]
     congr 1;ext t;ring
    have hf:=z0x Yu Z9 yi Vt Vb Vj yZ Jk hδ
     (X1 JO hs.1)
    have hrle:(1/2:ℝ)*vl^2*(s-v2)*δ≤(1/2:ℝ)*vl^2*(R-v2)*δ:=Qc
      (Qb (by linarith[hs.2]) (by positivity)) hδ.le
    dsimp only [Mδ];linarith
   set Q:ℝ→ℝ:=fun s => -exp (-v3*(s-s₀))*Pδ s
   set q':ℝ→ℝ:=fun s=>exp (-v3*(s-s₀)) *(v3*Pδ s-∫ t in Q4..1,z0f δ (w s t)*ds w s t)
   have hQd:∀ s∈uIcc s₀ R,Q3 Q (q' s) s:=fun s _=>by
    have he:Q3 (fun x=>exp (-v3*(x-s₀)))
     (-v3*exp (-v3*(s-s₀))) s:=
     ((((Qn s).sub_const s₀).const_mul (-v3)).exp).congr_deriv (by ring)
    have Jz:Q3 (fun x => -exp (-v3*(x-s₀)))
     (v3*exp (-v3*(s-s₀))) s:=he.neg.congr_deriv (by ring)
    exact (Jz.mul (v3l s)).congr_deriv (by dsimp only [q'];ring)
   have hq'c:Q0 q':=(Xm.comp (Qj.mul (Qk.sub Qj))).mul
     ((Qj.mul (z00 (F:=fun x t=>z0o δ (w x t)) (KY.comp yE.continuous) 0 1)).sub
      (z00 (F:=fun x t=>z0f δ (w x t)*ds w x t) ((J4.comp yE.continuous).mul vJ.continuous) 0 1))
   have hiq:Q R-Q s₀≤Mδ/v3:=by
    rw[←Qq hQd (hq'c.intervalIntegrable _ _)]
    have hec:Q0 (fun s=>exp (-v3*(s-s₀))*Mδ):=by fun_prop
    calc ∫ s in s₀..R,q' s
     ≤ ∫ s in s₀..R,exp (-v3*(s-s₀))*Mδ:=Q9 VJ (hq'c.intervalIntegrable _ _)
           (hec.intervalIntegrable _ _) fun s hs=>
           Qb (hode s hs) (QS _).le
     _=(1-exp (-v3*(R-s₀)))*(Mδ/v3):=by
      have vh:∀ s∈uIcc s₀ R,Q3 (fun x => -(exp (-v3*(x-s₀))*(Mδ/v3)))
        (exp (-v3*(s-s₀))*Mδ) s:=fun s _=>by
       have he:Q3 (fun x=>exp (-v3*(x-s₀)))
        (-v3*exp (-v3*(s-s₀))) s:=
        ((((Qn s).sub_const s₀).const_mul (-v3)).exp).congr_deriv (by ring)
       refine ((he.mul_const (Mδ/v3)).neg).congr_deriv ?_
       have:=vZ.ne';field_simp
      rw[Qq vh (hec.intervalIntegrable _ _)]
      simp;ring_nf
     _≤1*(Mδ/v3):=Qc
      (by linarith[QS (-v3*(R-s₀))]) (QH v0W vZ.le)
     _=Mδ/v3:=one_mul _
   have v4U:Pδ s₀≤exp (-v3*(R-s₀))*Pδ R+Mδ/v3:=by
    simp only [Q,sub_self,mul_zero,exp_zero,neg_one_mul] at hiq;linarith
   have v1g:Q0 (fun t=>max (w s₀ t) 0):=(yE.continuous.comp Qo).max Qj
   have v19:Q0 (fun t=>z0o δ (w s₀ t)):=KY.comp (yE.continuous.comp Qo)
   have v3K:P s₀-Pδ s₀≤2*δ:=by
    rw[←QC (v1g.intervalIntegrable _ _) (v19.intervalIntegrable _ _)]
    calc ∫ t in Q4..1,(max (w s₀ t) 0-z0o δ (w s₀ t))
     ≤ ∫ _ in Q4..1,2*δ:=Q9 Qd ((v1g.sub v19).intervalIntegrable _ _) Qa
           fun t _=>(z0s hδ (w s₀ t)).2
     _=2*δ:=by simp
   have WU:Pδ R≤P R:=Q9 Qd
     ((KY.comp (yE.continuous.comp Qo)).intervalIntegrable _ _)
     (((yE.continuous.comp Qo).max Qj).intervalIntegrable _ _)
     fun t _=>(z0s hδ (w R t)).1
   have hMdiv:Mδ/v3 = ε / 2+vl^2*(R-v2)/(2*v3)*δ:=by
    simp only [Mδ];have:=vZ.ne';field_simp
   have JA:=Qb WU (QS (-v3*(R-s₀))).le;linarith
  have VY:P s₀≤exp (-v3*(R-s₀))*P R + ε / 2:=by
   refine Xk fun μ hμ => ?_
   set A:=2+vl^2*(R-v2)/(2*v3)
   have hA:0<A:=by
    have hRs₁:0≤R-v2:=by linarith
    dsimp only [A];positivity
   have h:=v2U (μ/A) (div_pos hμ hA);have:A*(μ/A)=μ:=mul_div_cancel₀ μ hA.ne'
   linarith
  have hPR:P R≤1:=by
   calc P R≤∫ _ in Q4..1,(1:ℝ):=Q9 Qd
          (((yE.continuous.comp Qo).max Qj).intervalIntegrable _ _)
          Qa fun t _=>
          max_le (X1 (QO _) (hSR R t hSRR).le) Qd
    _=1:=by simp
  have Kr:exp (-v3*(R-s₀))*P R ≤ ε / 2:=X1 (Qb hPR (QS _).le) (by linarith)
  linarith
 intro s₀ t
 have Yj:Periodic (w s₀) 1:=yi s₀;set v4:=t - ↑⌊t⌋
 have hwt:w s₀ v4=w s₀ t:=by
  simpa[v4,sub_eq_add_neg] using Yj.int_mul (-(⌊t⌋)) t
 have vv:v4∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
 have vA:Q0 (fun y=>max (w s₀ y) 0):=(yE.continuous.comp Qo).max Qj
 have v1j:∫ y in Q4..1,max (w s₀ y) 0=0:=le_antisymm (v0V s₀) (Qt Qd fun _ _=>QM _ _)
 rw[integral_of_le Qd] at v1j
 have Z7:(fun y=>max (w s₀ y) 0) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0:=
  (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _=>QM _ _)
   (vA.intervalIntegrable 0 1).1).mp v1j
 have h0:max (w s₀ v4) 0=0:=by
  by_contra Yb
  have vi:0<max (w s₀ v4) 0:=lt_of_le_of_ne (QM _ _) (Ne.symm Yb)
  obtain⟨r,hr,WJ⟩:=isOpen_iff.mp (isOpen_lt Qj vA) v4 vi
  set a:=max 0 (v4-r/2);set b:=min 1 (v4+r/2)
  have yu:a<b:=by
   simp only [a,b,lt_min_iff,max_lt_iff]
   exact⟨⟨Qf,by linarith[vv.2]⟩,⟨by linarith[vv.1],by linarith⟩⟩
  have v0:Ioo a b⊆{y∈Ioc (0:ℝ) 1 | max (w s₀ y) 0≠0}:=fun y hy=>by
   refine⟨⟨X2 (QL _ _) hy.1,X1 hy.2.le (min_le_left _ _)⟩,(WJ ?_).ne'⟩
   rw[mem_ball,dist_eq,abs_lt]
   constructor <;> linarith[hy.1,hy.2,QM 0 (v4-r/2),min_le_right 1 (v4+r/2)]
  have hzo:∀ᵐ x ∂Qu,x∈Ioc (0:ℝ) 1→max (w s₀ x) 0=0:=by
   rw[EventuallyEq,ae_restrict_iff' measurableSet_Ioc] at Z7
   exact Z7
  have v2x:Qu {y∈Ioc (0:ℝ) 1 | max (w s₀ y) 0≠0}=0:=by
   have hz0:Qu {x:ℝ | ¬(x∈Ioc (0:ℝ) 1→max (w s₀ x) 0=0)}=0:=ae_iff.mp hzo
   have hss:{y∈Ioc (0:ℝ) 1 | max (w s₀ y) 0≠0} ⊆
    {x:ℝ | ¬(x∈Ioc (0:ℝ) 1→max (w s₀ x) 0=0)}:=
    fun y hy h=>hy.2 (h hy.1)
   exact measure_mono_null hss hz0
  have v2p:0<volume (Ioo a b):=by
   rw[Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (X3 v2p (measure_mono v0)).ne' v2x
 have:w s₀ t≤0:=by rw[←hwt];linarith[QL (w s₀ v4) 0]
 exact sub_nonpos.mp this
private theorem z0z {E v8 vg:ℝ→ℝ→ℝ} {aM aP:ℝ}
 (vY:ContDiff ℝ 2 (uncurry v8)) (yf:ContDiff ℝ 2 (uncurry vg))
 (Ze:∀ s t,v8 s (t+1)=v8 s t) (Zd:∀ s t,vg s (t+1)=vg s t)
 (YJ:∀ s t,z02 v8 s t+z03 v8 s t-exp (v8 s t)*ds v8 s t=E s t)
 (YI:∀ s t,z02 vg s t+z03 vg s t-exp (vg s t)*ds vg s t=E s t)
 (Zv:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |v8 s t-aM| < ε)
 (Zt:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |v8 s t-aP| < ε)
 (Zu:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |vg s t-aM| < ε)
 (Zs:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |vg s t-aP| < ε) :
 v8=vg:=by
 ext s t
 exact le_antisymm (z0y vY yf Ze Zd YJ YI Zv Zt Zu Zs s t) (z0y yf vY Zd Ze YI YJ Zu Zs Zv Zt s t)
open MeasureTheory Set Filter Topology BigOperators
private lemma z0A {d:ℕ} (g:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d)) (hg:ContDiff ℝ 1 g)
 (WH:∀ x,‖x‖ = 1→g x=x)
 (v29:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖g x‖ = 1) :
 False:=by
 by_cases hd0:d=0
 · subst hd0
   have h:=v29 0 (Metric.mem_closedBall_self Qd);have h0:g 0=0:=Subsingleton.elim _ _
   rw[h0,norm_zero] at h
   exact zero_ne_one h
 let E:=EuclideanSpace ℝ (Fin d);set B:=closedBall (0:E) 1;set U:=ball (0:E) 1
 set h:E→E:=fun x=>g x-x
 have hh:ContDiff ℝ 1 h:=hg.sub QU;have YD:∀ x,‖x‖ = 1→h x=0:=fun x hx=>sub_eq_zero.mpr (WH x hx)
 set yn:=closedBall (0:E) 2
 obtain⟨L₀,v4W⟩:=(isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn
  (hh.continuous_fderiv one_ne_zero).continuousOn
 set L:=max L₀ 1;have hLpos:0<L:=X3 Qf (QM _ _)
 have v05:∀ x∈yn,‖fderiv ℝ h x‖ ≤ L:=fun x hx=>X1 (v4W x hx) (QL _ _)
 have Yf:∀ x∈B,∀ y∈B,‖h x-h y‖ ≤ L * ‖x-y‖ := fun x hx y hy=>
  (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
   (fun z _=>(hh.differentiable one_ne_zero).differentiableAt)
   (fun z hz=>v05 z (Metric.closedBall_subset_closedBall (by norm_num) hz)) hy hx
 have KG:∀ x∈B,‖h x‖ ≤ L*(1 - ‖x‖):=by
  intro x hx
  have hxn : ‖x‖ ≤ 1:=by simpa[B] using hx
  by_cases hx0:x=0
  · subst hx0
    obtain⟨i⟩:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
    set e:E:=EuclideanSpace.single i 1
    have he : ‖e‖ = 1:=by simp[e,PiLp.norm_single 2 (fun _:Fin d=>ℝ) i (1:ℝ)]
    have:=Yf 0 (Metric.mem_closedBall_self Qd) e (by simp[B,he])
    simpa[YD e he,he] using this
  · have vi:0 < ‖x‖ := norm_pos_iff.mpr hx0
    set z:E:=(‖x‖⁻¹) • x
    have hz : ‖z‖ = 1:=by rw[norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ vi.ne']
    have hxz : ‖x-z‖ = 1 - ‖x‖ := by
     have:x-z=(1 - ‖x‖⁻¹) • x:=by simp[z,sub_smul]
     rw[this,norm_smul,norm_eq_abs]
     have h1:1 - ‖x‖⁻¹ ≤ 0:=sub_nonpos.mpr (one_le_inv₀ vi |>.mpr hxn);rw[abs_of_nonpos h1]
     have:=vi.ne';field_simp;ring_nf
    have:=Yf x hx z (by simp[B,hz])
    rwa [YD z hz,sub_zero,hxz] at this
 set gτ:ℝ→E→E:=fun τ x=>x+τ • h x
 set Dτ:ℝ→E→(E →L[ℝ] E):=fun τ x=>ContinuousLinearMap.id ℝ E+τ • fderiv ℝ h x
 have Jv:∀ τ x,HasFDerivAt (gτ τ) (Dτ τ x) x:=fun τ x=>
  (hasFDerivAt_id x).add (((hh.differentiable
    one_ne_zero).differentiableAt.hasFDerivAt).const_smul τ)
 set J:ℝ→ℝ:=fun τ=>∫ x in U,LinearMap.det (Dτ τ x).toLinearMap
 have v10:∃ p:Polynomial ℝ,∀ τ:ℝ,J τ=p.eval τ:=by
  let b:=EuclideanSpace.basisFun (Fin d) ℝ
  let M:E→Matrix (Fin d) (Fin d) ℝ:=fun x=>LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ h
    x).toLinearMap
  have v0Z:∀ i j,Q0 (fun x=>M x i j):=fun i j=>by
   have:(fun x=>M x i j)=fun x=>(fderiv ℝ h x (b j)).ofLp i:=by
    ext x;simp[M,b,LinearMap.toMatrix_apply,EuclideanSpace.basisFun_apply,
     EuclideanSpace.basisFun_repr]
   rw[this]
   exact (PiLp.continuous_apply 2 _ i).comp (((hh.continuous_fderiv one_ne_zero).clm_apply Qj))
  let Pmat:E→Matrix (Fin d) (Fin d) (Polynomial ℝ):=fun x i j=>
   (if i=j then (1:Polynomial ℝ) else 0)+Polynomial.C (M x i j)*Polynomial.X
  let Px:E→Polynomial ℝ:=fun x=>Matrix.det (Pmat x)
  have v0N:∀ τ x,LinearMap.det (Dτ τ x).toLinearMap=(Px x).eval τ:=by
   intro τ x
   rw[←LinearMap.det_toMatrix b.toBasis]
   have hmat:LinearMap.toMatrix b.toBasis b.toBasis (Dτ τ x).toLinearMap =1+τ • M x:=by
    change LinearMap.toMatrix b.toBasis b.toBasis
     (LinearMap.id+τ • (fderiv ℝ h x).toLinearMap)=1+τ • M x
    rw[map_add,map_smul,LinearMap.toMatrix_id]
   rw[hmat]
   have vT:(Polynomial.evalRingHom τ).mapMatrix (Pmat x)=1+τ • M x:=by
    ext i j
    change Polynomial.eval τ (Pmat x i j)=(1+τ • M x) i j
    dsimp only [Pmat]
    by_cases hij:i=j
    · subst hij;simp only [↓reduceIte,Polynomial.eval_add,Polynomial.eval_one,
       Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Matrix.add_apply,
       Matrix.one_apply_eq,Matrix.smul_apply,QR];ring
    · simp only [hij,↓reduceIte,Polynomial.eval_add,Polynomial.eval_zero,
       Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Matrix.add_apply,
       Matrix.one_apply_ne hij,Matrix.smul_apply,QR];ring
   rw[←vT,←RingHom.map_det]
   rfl
  have hdeg:∀ x (k:ℕ),d<k→(Px x).coeff k=0:=fun x k hk=>by
   refine Polynomial.coeff_eq_zero_of_natDegree_lt (X2 ?_ hk)
   simp only [Px,Matrix.det_apply]
   refine X1 (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
   have h1:∀ i:Fin d,((Pmat x) (σ i) i).natDegree≤1:=fun i=>by
    simp only [Pmat]
    refine X1 (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · split_ifs <;> simp
    · calc (Polynomial.C (M x (σ i) i)*Polynomial.X).natDegree
            ≤ (Polynomial.C (M x (σ i) i)).natDegree+Polynomial.X.natDegree:=
             Polynomial.natDegree_mul_le
       _≤0+1:=QJ (by rw[Polynomial.natDegree_C]) Polynomial.natDegree_X_le
       _=1:=zero_add 1
   calc (Equiv.Perm.sign σ • ∏ i:Fin d,Pmat x (σ i) i).natDegree
    ≤ (∏ i:Fin d,Pmat x (σ i) i).natDegree:=by
         rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp[hs]
    _≤∑ i:Fin d,(Pmat x (σ i) i).natDegree:=Polynomial.natDegree_prod_le _ _
    _≤∑ _i:Fin d,1:=Qv fun i _=>h1 i
    _=d:=by simp
  have Zo:∀ k:ℕ,Q0 (fun x=>(Px x).coeff k):=fun k=>by
   have:(fun x=>(Px x).coeff k)=fun x=>
    ∑ σ:Equiv.Perm (Fin d),(Equiv.Perm.sign σ:ℝ) *(∏ i:Fin d,Pmat x (σ i) i).coeff k:=by
    ext x
    simp only [Px,Matrix.det_apply,Polynomial.finsetSum_coeff]
    refine Q8 rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp[hs]
   rw[this]
   refine continuous_finsetSum _ fun σ _=>Qj.mul ?_
   suffices ∀(S:Finset (Fin d)) (m:ℕ),
    Q0 (fun x=>(∏ i∈S,Pmat x (σ i) i).coeff m) from this Finset.univ k
   intro S
   induction S using Finset.induction_on with
   | empty=>intro m;simp;exact Qj
   | @insert a S ha ih=>
    intro m
    simp_rw[Finset.prod_insert ha,Polynomial.coeff_mul]
    refine continuous_finsetSum _ fun p _=>Continuous.mul ?_ (ih p.2)
    simp only [Pmat,Polynomial.coeff_add,Polynomial.coeff_C_mul_X]
    refine Continuous.add Qj ?_
    split_ifs <;> [exact v0Z (σ a) a;exact Qj]
  have hUfin:Qu U < ⊤ :=
   X2 (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall _ _).measure_lt_top
  have K0:∀ k:ℕ,IntegrableOn (fun x=>(Px x).coeff k) U Qu:=fun k=>
   (Zo k).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)
    |>.mono_set Metric.ball_subset_closedBall
  refine⟨∑ k∈range (d+1),Polynomial.C (∫ x in U,(Px x).coeff k)*Polynomial.X^k,fun τ => ?_⟩
  have JV:∀ x,LinearMap.det (Dτ τ x).toLinearMap =∑ k∈range (d+1),(Px x).coeff k*τ^k:=fun x=>by
   have v4l:(Px x).natDegree≤d:=by
    by_contra yc
    have Z0:d<(Px x).natDegree:=Nat.lt_of_not_le yc;have YO:=hdeg x (Px x).natDegree Z0
    have hpx:Px x≠0:=fun h0=>by simp[h0] at Z0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hpx) YO
   exact (v0N τ x).trans (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le v4l) τ)
  simp only [J,JV,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X]
  rw[MeasureTheory.integral_finsetSum _ fun k _=>(K0 k).mul_const (τ^k)]
  refine Q8 rfl fun k _ => ?_
  rw[MeasureTheory.integral_mul_const]
 obtain⟨p,hp⟩:=v10
 have WX:∀ τ∈Ioo (0:ℝ) (1/(2*L)),J τ=(Qu U).toReal:=by
  intro τ hτ
  have v1I:τ*L<1/2:=by
   have:=(lt_div_iff₀ (by positivity:0<2*L)).mp hτ.2
   linarith
  have hinj:InjOn (gτ τ) B:=by
   intro x hx y hy VB
   have h1 : ‖x-y‖ = τ * ‖h y-h x‖ := by
    have:x-y=τ • (h y-h x):=by
     have:x+τ • h x=y+τ • h y:=VB
     calc x-y=(x+τ • h x)-τ • h x-y:=by rw[add_sub_cancel_right]
      _=(y+τ • h y)-τ • h x-y:=by rw[this]
      _=τ • h y-τ • h x:=by abel
      _=τ • (h y-h x):=(smul_sub τ (h y) (h x)).symm
    rw[this,norm_smul,norm_eq_abs,QQ hτ.1]
   have h2:τ * ‖h y-h x‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
    calc τ * ‖h y-h x‖ ≤ τ*(L * ‖y-x‖):=Qb (Yf y hy x hx) hτ.1.le
     _=(τ*L) * ‖x-y‖ := by rw[norm_sub_rev];ring
     _≤(1/2:ℝ) * ‖x-y‖ := Qc v1I.le (norm_nonneg _)
   have : ‖x-y‖ = 0:=by linarith[norm_nonneg (x-y)]
   exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have W4:∀ s∈Icc (0:ℝ) τ,∀ x∈B,Function.Injective (Dτ s x).toLinearMap:=by
   intro s hs x hx
   have VS:s * ‖fderiv ℝ h x‖ ≤ 1/2:=by
    have hx2:x∈yn:=Metric.closedBall_subset_closedBall (by norm_num) hx
    exact X1 (mul_le_mul hs.2 (v05 x hx2) (norm_nonneg _) hτ.1.le) v1I.le
   have v2E:∀ w:E,Dτ s x w=0→w=0:=fun w hw=>by
    have hweq:w = -(s • fderiv ℝ h x w):=eq_neg_of_add_eq_zero_left hw
    have h1 : ‖w‖ ≤ (1/2:ℝ) * ‖w‖ := by
     calc ‖w‖ = s * ‖fderiv ℝ h x w‖ := by
           conv_lhs=>rw[hweq]
           rw[norm_neg,norm_smul,norm_eq_abs,QP hs.1]
      _≤s*(‖fderiv ℝ h x‖ * ‖w‖):=Qb
       (ContinuousLinearMap.le_opNorm _ _) hs.1
      _=(s * ‖fderiv ℝ h x‖) * ‖w‖ := by ring
      _≤(1/2:ℝ) * ‖w‖ := Qc VS (norm_nonneg _)
    exact norm_eq_zero.mp (by linarith[norm_nonneg w])
   exact fun v w hvw=>sub_eq_zero.mp (v2E (v-w) (by rw[map_sub];exact sub_eq_zero.mpr hvw))
  have Wu:∀ x∈B,0<LinearMap.det (Dτ τ x).toLinearMap:=by
   intro x hx
   have Yb:∀ s∈Icc (0:ℝ) τ,LinearMap.det (Dτ s x).toLinearMap≠0:=fun s hs=>
    fun h0=>by
     obtain⟨v,hv0,v2E⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rwa [←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis] at h0)
     let b0:=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis
     have v4e:(Dτ s x).toLinearMap (b0.equivFun.symm v)=0:=b0.equivFun.injective (by
      ext i
      have hmv:=LinearMap.toMatrix_mulVec_repr b0 b0 (Dτ s x).toLinearMap (b0.equivFun.symm v)
      have hrv : ⇑(b0.repr (b0.equivFun.symm v))=v:=b0.equivFun.apply_symm_apply v
      rw[hrv,v2E] at hmv
      have hi:=(congr_fun hmv i).symm;rw[Pi.zero_apply] at hi
      rw[map_zero,Pi.zero_apply]
      exact hi)
     exact hv0 (b0.equivFun.symm.injective (by
       rw[map_zero];exact W4 s hs x hx (by rw[v4e,map_zero])))
   by_contra vd
   push Not at vd
   have yc:LinearMap.det (Dτ τ x).toLinearMap<0:=lt_of_le_of_ne vd (Yb τ ⟨hτ.1.le,le_rfl⟩)
   have h0:LinearMap.det (Dτ 0 x).toLinearMap=1:=by simp[Dτ]
   have v0O:Q0 (fun s:ℝ=>LinearMap.det (Dτ s x).toLinearMap):=by
    let b:=EuclideanSpace.basisFun (Fin d) ℝ
    have:(fun s:ℝ=>LinearMap.det (Dτ s x).toLinearMap) =
     fun s=>Matrix.det (1+s • LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ h x).toLinearMap):=
       by
     ext s;rw[←LinearMap.det_toMatrix b.toBasis]
     congr 1
     change LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id+s • (fderiv ℝ h x).toLinearMap)=_
     rw[map_add,map_smul,LinearMap.toMatrix_id]
    rw[this]
    exact Continuous.matrix_det (Qj.add (Qk.smul Qj))
   have Ye:(0:ℝ)∈Icc (LinearMap.det (Dτ τ x).toLinearMap) (LinearMap.det (Dτ 0 x).toLinearMap):=
    ⟨yc.le,by linarith⟩
   obtain⟨s,hs,hs0⟩:=intermediate_value_Icc' hτ.1.le v0O.continuousOn Ye
   exact Yb s hs hs0
  have himg:gτ τ '' U=U:=by
   ext y;constructor
   · rintro ⟨x,hx,rfl⟩
     have hxn : ‖x‖ < 1:=by simpa[U] using hx
     have hxb:x∈B:=Metric.ball_subset_closedBall hx
     have : ‖x+τ • h x‖ < 1:=by
      have h1 : ‖x+τ • h x‖ ≤ ‖x‖ + τ * ‖h x‖ := by
       simpa[norm_smul,norm_eq_abs,QQ hτ.1] using norm_add_le x (τ • h x)
      have h2:τ * ‖h x‖ ≤ (τ*L)*(1 - ‖x‖):=by
       have:=Qb (KG x hxb) hτ.1.le;linarith
      have h3:(τ*L)*(1 - ‖x‖)<(1/2:ℝ)*(1 - ‖x‖):=mul_lt_mul_of_pos_right v1I (by linarith)
      linarith
     simpa[U] using this
   · intro hy
     have hyn : ‖y‖ < 1:=by simpa[U] using hy
     set φ:E→ℝ:=fun x => ‖gτ τ x-y‖ ^ 2
     have v4v:Q0 (gτ τ):=Qk.add ((Qj:Q0 fun _:E=>τ).smul hh.continuous)
     have y3:Q0 φ:=((v4v.sub (Qj:Q0 fun _:E=>y)).norm).pow 2
     obtain⟨v1,yq,hmin⟩:=(isCompact_closedBall (0:E) 1).exists_isMinOn
      ⟨0,Metric.mem_closedBall_self Qd⟩ y3.continuousOn
     have Z8:v1∈U:=by
      have v1U : ‖v1‖ ≤ 1:=by simpa[B] using yq
      rcases v1U.lt_or_eq with yc | heq
      · simpa[U] using yc
      · exfalso
        have h1:1 - ‖y‖ ≤ ‖gτ τ v1-y‖ := by
         have:gτ τ v1=v1:=by simp[gτ,YD v1 heq]
         rw[this]
         have:=norm_sub_norm_le v1 y
         rw[heq] at this;linarith
        have h2 : ‖gτ τ y-y‖ < 1 - ‖y‖ := by
         simp only [gτ,add_sub_cancel_left,norm_smul,norm_eq_abs,QQ hτ.1]
         calc τ * ‖h y‖ ≤ τ*(L*(1 - ‖y‖)):=Qb (KG y (Metric.ball_subset_closedBall hy)) hτ.1.le
          _=(τ*L)*(1 - ‖y‖):=by ring
          _<1*(1 - ‖y‖):=mul_lt_mul_of_pos_right (by linarith) (by linarith)
          _=1 - ‖y‖ := one_mul _
        have vd:φ v1≤φ y:=hmin (Metric.ball_subset_closedBall hy);dsimp only [φ] at vd
        nlinarith[norm_nonneg (gτ τ y-y),norm_nonneg (gτ τ v1-y)]
     have hopt:∀ v:E,@inner ℝ E _ (gτ τ v1-y) (Dτ τ v1 v)=0:=fun v=>by
      have JX:Q3 (fun t:ℝ=>gτ τ (v1+t • v)-y) (Dτ τ v1 v) 0:=by
       have hγ:Q3 (fun t:ℝ=>v1+t • v) v 0:=
        (((Qn (0:ℝ)).smul_const v).const_add v1).congr_deriv (by simp)
       have Z1:HasFDerivAt (fun x:E=>gτ τ x-y) (Dτ τ v1) (v1+(0:ℝ) • v):=by
        rw[zero_smul,add_zero];exact (Jv τ v1).sub_const y
       exact HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>v1+t • v) 0 Z1 hγ
      have YL:Q3 (fun t:ℝ=>φ (v1+t • v))
       (2 * @inner ℝ E _ (gτ τ v1-y) (Dτ τ v1 v)) 0:=by
       let u0:ℝ→E:=fun t=>gτ τ (v1+t • v)-y
       have hbl:=(isBoundedBilinearMap_inner (𝕜 := ℝ) (E:=E)).hasFDerivAt (u0 0,u0 0)
       have v2i:=HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(u0 t,u0 t))
        0 hbl (JX.prodMk JX)
       have ZD:(fun t:ℝ=>φ (v1+t • v)) =
        ((fun p:E × E => @inner ℝ E _ p.1 p.2)∘fun t=>(u0 t,u0 t)):=by
        funext t;simp[φ,u0]
       rw[ZD]
       refine v2i.congr_deriv ?_
       simp only [IsBoundedBilinearMap.deriv,u0,zero_smul,add_zero]
       change @inner ℝ E _ (gτ τ v1-y) (Dτ τ v1 v) +@inner ℝ E _ (Dτ τ v1 v) (gτ τ v1-y)=_
       rw[real_inner_comm (Dτ τ v1 v)];ring
      have hloc:IsLocalMin (fun t:ℝ=>φ (v1+t • v)) 0:=by
       have hc:Q0 (fun t:ℝ=>v1+t • v):=by fun_prop
       have vT:∀ᶠ t:ℝ in 𝓝 0,v1+t • v∈U:=
        hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds Z8)
       filter_upwards[vT] with t ht
       show φ (v1+(0:ℝ) • v)≤φ (v1+t • v)
       rw[zero_smul,add_zero]
       exact hmin (Metric.ball_subset_closedBall ht)
      linarith[hloc.hasDerivAt_eq_zero YL]
     obtain⟨w,hw⟩:=(LinearMap.injective_iff_surjective.mp
      (W4 τ ⟨hτ.1.le,le_rfl⟩ v1 yq)) (gτ τ v1-y)
     have hv:Dτ τ v1 w=gτ τ v1-y:=hw;have h0:=hopt w;rw[hv,inner_self_eq_zero,sub_eq_zero] at h0
     exact⟨v1,Z8,h0⟩
  have v36:=MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul Qu
   measurableSet_ball (fun x hx=>(Jv τ x).hasFDerivWithinAt)
   (hinj.mono Metric.ball_subset_closedBall) (fun _:E=>(1:ℝ))
  rw[himg] at v36
  simp only [MeasureTheory.integral_const,MeasurableSet.univ,measureReal_restrict_apply,
   Set.univ_inter,QR,mul_one] at v36
  rw[←MeasureTheory.measureReal_def,v36]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw[QQ (Wu x (Metric.ball_subset_closedBall hx))]
 have hpeq:p=Polynomial.C (Qu U).toReal:=by
  by_contra Yb
  have v0:p-Polynomial.C (Qu U).toReal≠0:=sub_ne_zero.mpr Yb
  have Wk:(Ioo (0:ℝ) (1/(2*L))).Infinite:=Set.Ioo_infinite (by positivity)
  have ZS:Ioo (0:ℝ) (1/(2*L)) ⊆
   ↑(p-Polynomial.C (Qu U).toReal).roots.toFinset:=by
   intro τ hτ
   change τ∈(p-Polynomial.C (Qu U).toReal).roots.toFinset
   rw[Multiset.mem_toFinset,Polynomial.mem_roots v0,Polynomial.IsRoot,
    Polynomial.eval_sub,Polynomial.eval_C,←hp τ,WX τ hτ,sub_self]
  exact Wk (Set.Finite.subset (Finset.finite_toSet _) ZS)
 have hJ1_pos:0<J 1:=by
  rw[hp 1,hpeq,Polynomial.eval_C]
  have vi:0<Qu U:=Metric.measure_ball_pos Qu 0 Qf
  have Wk:Qu U < ⊤ :=
   X2 (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall _ _).measure_lt_top
  exact ENNReal.toReal_pos vi.ne' Wk.ne
 have v4Z:J 1=0:=by
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hD1:Dτ 1 x=fderiv ℝ g x:=by
   have hfh:fderiv ℝ h x=fderiv ℝ g x-ContinuousLinearMap.id ℝ E:=
    ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
   simp[Dτ,hfh]
  rw[hD1]
  have J8:∀ v:E,@inner ℝ E _ (g x) (fderiv ℝ g x v)=0:=fun v=>by
   have v4i:Q3 (fun t:ℝ=>x+t • v) v 0:=((Xh (0:ℝ) x).add ((Qn (0:ℝ)).smul_const v)).congr_deriv
     (by simp)
   have hgx:HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • v):=by
    rw[zero_smul,add_zero];exact (hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt
   have JX:Q3 (fun t:ℝ=>g (x+t • v)) (fderiv ℝ g x v) 0:=
    HasFDerivAt.comp_hasDerivAt (l:=g) 0 hgx v4i
   have YL:Q3 (fun t:ℝ => @inner ℝ E _ (g (x+t • v)) (g (x+t • v)))
    (2 * @inner ℝ E _ (g x) (fderiv ℝ g x v)) 0:=by
    refine (JX.inner ℝ JX).congr_deriv ?_
    simp only [zero_smul,add_zero]
    rw[real_inner_comm (fderiv ℝ g x v) (g x),two_mul]
   have JY:(fun t:ℝ => @inner ℝ E _ (g (x+t • v)) (g (x+t • v))) =ᶠ[𝓝 0]
    fun _=>(1:ℝ):=by
    have hc:Q0 (fun t:ℝ=>x+t • v):=by fun_prop
    filter_upwards[hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hx)]
     with t ht
    rw[real_inner_self_eq_norm_sq,v29 _ (Metric.ball_subset_closedBall ht),one_pow]
   have h0:Q3 (fun t:ℝ => @inner ℝ E _ (g (x+t • v)) (g (x+t • v))) 0 0:=
    (Xh (0:ℝ) (1:ℝ)).congr_of_eventuallyEq JY
   linarith[YL.unique h0]
  by_contra Yb
  have v2G:Function.Injective (fderiv ℝ g x).toLinearMap:=fun v w hvw=>by
   by_contra hne_vw
   let b0:=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis
   have hmv:(LinearMap.toMatrix b0 b0 (fderiv ℝ g x).toLinearMap).mulVec
    (b0.equivFun (v-w))=0:=by
    have hz:(fderiv ℝ g x).toLinearMap (v-w)=0:=by rw[map_sub,hvw,sub_self]
    have hmv:=LinearMap.toMatrix_mulVec_repr b0 b0 (fderiv ℝ g x).toLinearMap (v-w)
    rw[hz,map_zero] at hmv;exact hmv
   have V4:b0.equivFun (v-w)≠0:=fun h0=>
    hne_vw (sub_eq_zero.mp (b0.equivFun.injective (by simpa using h0)))
   exact Yb (by
     rw[←LinearMap.det_toMatrix b0];exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,V4,hmv⟩)
  have v44:Function.Surjective (fderiv ℝ g x).toLinearMap:=
   LinearMap.injective_iff_surjective.mp v2G
  obtain⟨v,hv⟩:=v44 (g x)
  have h0:=J8 v;change @inner ℝ E _ (g x) ((fderiv ℝ g x).toLinearMap v)=0 at h0
  rw[hv,real_inner_self_eq_norm_sq,v29 x (Metric.ball_subset_closedBall hx),one_pow] at h0
  exact one_ne_zero h0
 linarith
private lemma z0B {d:ℕ} (f:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d))
 (hf:Q1 f (closedBall 0 1))
 {ε : ℝ}(hε : 0 < ε) :
 ∃ p:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d),
  ContDiff ℝ 1 p∧∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖p x-f x‖ < ε := by
 by_cases hd0:d=0
 · subst hd0
   refine⟨fun _=>0,QT,fun x _ => ?_⟩
   rw[Subsingleton.elim (0:EuclideanSpace ℝ (Fin 0)) (f x),sub_self,norm_zero];exact hε
 let E:=EuclideanSpace ℝ (Fin d);set B:=closedBall (0:E) 1
 set clamp:E→E:=fun x=>(max (1:ℝ) ‖x‖)⁻¹ • x
 have WB:Q0 clamp:=(Continuous.inv₀ (Qj.max continuous_norm) fun x=>by positivity).smul Qk
 have JZ:∀ x,clamp x∈B:=fun x=>by
  simp only [B,mem_closedBall,dist_zero_right,clamp,norm_smul,norm_inv,
   norm_eq_abs,QQ (X3 Qf (QL 1 ‖x‖))]
  rw[inv_mul_le_iff₀ (X3 Qf (QL 1 ‖x‖)),mul_one]
  exact QM 1 ‖x‖
 have Vc:∀ x∈B,clamp x=x:=fun x hx=>by
  have : ‖x‖ ≤ 1:=by simpa[B] using hx
  simp[clamp,max_eq_left this]
 set F:E→E:=fun x=>f (clamp x)
 have yY:Q0 F:=hf.comp_continuous WB JZ
 have y2:=(isCompact_closedBall (0:E) 2).uniformContinuousOn_of_continuous yY.continuousOn
 rw[Metric.uniformContinuousOn_iff] at y2
 obtain⟨v3N,hδ₀,hδ⟩:=y2 (ε / 2) (QY hε)
 set δ:=min (v3N/2) (1/2);have v1N:0<δ:=lt_min (QY hδ₀) (by norm_num)
 let φ:ContDiffBump (0:E):=⟨δ/2,δ,QY v1N,by linarith⟩
 set p:E→E:=fun x=>∫ y:E,φ.normed volume (x-y) • F y
 have v52:∃ M>0,∀ y:E,‖F y‖ ≤ M:=by
  obtain⟨YX,Zw⟩:=(isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf
  exact⟨max YX 1,X3 Qf (QM _ _),fun y=>X1 (Zw (clamp y) (JZ y)) (QL _ _)⟩
 obtain⟨M,hMpos,hFM⟩:=v52
 have hpc:ContDiff ℝ 1 p:=by
  have JD:Q5 (φ.normed Qu):=φ.contDiff_normed;have hli:LocallyIntegrable F Qu:=yY.locallyIntegrable
  have Wy:Q5 (MeasureTheory.convolution (φ.normed Qu) F
   (ContinuousLinearMap.lsmul ℝ ℝ) Qu):=
   HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.hasCompactSupport_normed JD hli
  have heq:p=MeasureTheory.convolution (φ.normed Qu) F
   (ContinuousLinearMap.lsmul ℝ ℝ) Qu:=by
   funext x
   simp only [p,MeasureTheory.convolution_def,ContinuousLinearMap.lsmul_apply]
   have hsw:=MeasureTheory.integral_sub_left_eq_self
    (fun y:E=>φ.normed volume (x-y) • F y) Qu x
   have v37:(∫ y:E,φ.normed volume (x-(x-y)) • F (x-y)) =
    ∫ y:E,φ.normed Qu y • F (x-y):=by simp_rw[sub_sub_cancel]
   exact hsw.symm.trans v37
  rw[heq]
  exact Wy.of_le (by simp)
 refine⟨p,hpc,fun x hx => ?_⟩
 have h1:∫ y:E,φ.normed volume (x-y)=1:=by
  rw[MeasureTheory.integral_sub_left_eq_self (φ.normed Qu) Qu x]
  exact φ.integral_normed
 have Yl:Integrable (fun y:E=>φ.normed volume (x-y) • F y) Qu:=by
  refine Integrable.mono' ((φ.integrable_normed.comp_sub_left x).mul_const M)
   (((φ.contDiff_normed (n:=(⊤ : ℕ∞))).continuous.comp (Qj.sub Qk)).smul yY).aestronglyMeasurable
   (ae_of_all _ fun y => ?_)
  rw[norm_smul,norm_eq_abs,QP (φ.nonneg_normed _)]
  exact Qb (hFM y) (φ.nonneg_normed _)
 have KD:Integrable (fun y:E=>φ.normed volume (x-y) • F x) Qu:=
  (φ.integrable_normed.comp_sub_left x).smul_const (F x)
 have Jx:p x-F x=∫ y:E,φ.normed volume (x-y) • (F y-F x):=by
  have hfx:F x=∫ y:E,φ.normed volume (x-y) • F x:=by
   rw[_root_.integral_smul_const,h1,one_smul]
  calc p x-F x=(∫ y:E,φ.normed volume (x-y) • F y) -
        (∫ y:E,φ.normed volume (x-y) • F x):=by dsimp[p];rw[←hfx]
   _=∫ y:E,φ.normed volume (x-y) • (F y-F x):=by
    rw[←MeasureTheory.integral_sub Yl KD]
    congr 1;ext y;rw[smul_sub]
 have hFx:F x=f x:=by simp[F,Vc x hx]
 rw[←hFx,Jx]
 calc ‖∫ y:E,φ.normed volume (x-y) • (F y-F x)‖
  ≤ ∫ y:E,‖φ.normed volume (x-y) • (F y-F x)‖ :=MeasureTheory.norm_integral_le_integral_norm _
  _≤∫ y:E,φ.normed volume (x-y)*(ε / 2):=by
   have W3:Integrable (fun y:E=>φ.normed volume (x-y) • (F y-F x)) Qu:=
    (Yl.sub KD).congr (ae_of_all _ fun y=>(smul_sub _ _ _).symm)
   refine MeasureTheory.integral_mono W3.norm
    ((φ.integrable_normed.comp_sub_left x).mul_const (ε / 2)) fun y => ?_
   dsimp only
   rw[norm_smul,norm_eq_abs,QP (φ.nonneg_normed _)]
   by_cases hsupp:φ.normed volume (x-y)=0
   · simp[hsupp]
   · have VB:x-y∈Function.support (φ.normed Qu):=hsupp
     rw[φ.support_normed_eq] at VB
     have hdxy : ‖x-y‖ < δ:=by simpa using VB
     have hx2:x∈closedBall (0:E) 2:=Metric.closedBall_subset_closedBall (by norm_num) hx
     have hy2:y∈closedBall (0:E) 2:=by
      rw[mem_closedBall,dist_zero_right]
      have hxn : ‖x‖ ≤ 1:=by simpa[B] using hx
      have hyn : ‖y-x‖ < 1/2:=by
       rw[norm_sub_rev];exact X3 hdxy (min_le_right _ _)
      linarith[norm_sub_norm_le y x]
     have yc : ‖F y-F x‖ < ε / 2:=hδ y hy2 x hx2 (by
      rw[dist_eq_norm,norm_sub_rev]
      exact lt_trans (X3 hdxy (min_le_left _ _)) (half_lt_self hδ₀))
     exact Qb yc.le (φ.nonneg_normed _)
  _ = ε / 2:=by rw[MeasureTheory.integral_mul_const,h1,one_mul]
  _ < ε := half_lt_self hε
private lemma z0C {v3:ℝ}(vZ:0<v3) :
 ∃ sc:ℝ→ℝ,ContDiff ℝ 1 sc∧(∀ r,0<sc r)∧(∀ r,v3≤r→sc r=r):=by
 let ρ:ContDiffBump (0:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let sc:ℝ→ℝ:=fun r=>
  if r≤v3/2 then v3/2
  else v3/2+(1-ρ ((r-v3/2)/(v3/2)))*(r-v3/2)
 refine⟨sc,?_,fun r => ?_,fun r hr => ?_⟩
 · have h1:ContDiff ℝ 1 (fun r:ℝ=>
    v3/2+(1-ρ ((r-v3/2)/(v3/2)))*(r-v3/2)):=
    QT.add ((QT.sub ((ρ.contDiff (n:=1)).comp ((QU.sub QT).div_const _))).mul (QU.sub QT))
   rw[contDiff_iff_contDiffAt];intro r
   by_cases hr:r<(3/4:ℝ)*v3
   · refine (contDiffAt_const (c:=v3/2)).congr_of_eventuallyEq ?_
     filter_upwards[gt_mem_nhds hr] with y hy
     dsimp only [sc];split_ifs with vd
     · rfl
     · have Vg : |(y-v3/2)/(v3/2)| ≤ 1/2:=by
        rw[QQ (div_pos (by linarith) (QY vZ)),div_le_iff₀ (QY vZ)]
        linarith
       have hρ1:ρ ((y-v3/2)/(v3/2))=1:=
        ρ.one_of_mem_closedBall (by rw[mem_closedBall,dist_eq,sub_zero];exact Vg)
       rw[hρ1];ring
   · refine h1.contDiffAt.congr_of_eventuallyEq ?_
     filter_upwards[lt_mem_nhds (show v3/2<r by linarith)] with y hy
     dsimp only [sc];exact if_neg (not_le.mpr hy)
 · dsimp only [sc];split_ifs with vd
   · positivity
   · linarith[QG (sub_nonneg.mpr (ρ.le_one (x:=(r-v3/2)/(v3/2))))
      (show 0≤r-v3/2 by linarith),QY vZ]
 · dsimp only [sc];rw[if_neg (by linarith)]
   have hρ0:ρ ((r-v3/2)/(v3/2))=0:=ρ.zero_of_le_dist (by
    rw[dist_eq,sub_zero,QQ (div_pos (by linarith) (QY vZ))]
    exact (one_le_div (QY vZ)).mpr (by linarith))
   rw[hρ0];ring
private lemma z0D {d:ℕ} {x v:EuclideanSpace ℝ (Fin d)} {t:ℝ} (hv:0 < ‖v‖ ^ 2)
 (ht:t=(-@inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v +
  √((@inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v)^2 + ‖v‖ ^ 2*(1 - ‖x‖ ^ 2))) / ‖v‖ ^ 2)
 (hd:0≤(@inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v)^2 + ‖v‖ ^ 2*(1 - ‖x‖ ^ 2)) :
 ‖x+t • v‖ = 1:=by
 set b := @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v;set dR:=b^2 + ‖v‖ ^ 2*(1 - ‖x‖ ^ 2)
 have JA : ‖v‖ ^ 2*(‖v‖ ^ 2*t^2+2*b*t+(‖x‖ ^ 2-1))=0:=by
  rw[ht]
  have ht1 : ‖v‖ ^ 2*((-b+sqrt dR) / ‖v‖ ^ 2) = -b+sqrt dR:=mul_div_cancel₀ _ hv.ne'
  calc ‖v‖ ^ 2*(‖v‖ ^ 2*((-b+sqrt dR) / ‖v‖ ^ 2)^2 +2*b*((-b+sqrt dR) / ‖v‖ ^ 2)+(‖x‖ ^ 2-1))
   = (‖v‖ ^ 2*((-b+sqrt dR) / ‖v‖ ^ 2))^2 +
        2*b*(‖v‖ ^ 2*((-b+sqrt dR) / ‖v‖ ^ 2))+(‖x‖ ^ 2-1) * ‖v‖ ^ 2:=by ring
   _=0:=by rw[ht1];linear_combination sq_sqrt hd
 have hq : ‖v‖ ^ 2*t^2+2*b*t+(‖x‖ ^ 2-1)=0:=(mul_eq_zero.mp JA).resolve_left hv.ne'
 have hgn2 : ‖x+t • v‖ ^ 2=1:=by
  rw[←real_inner_self_eq_norm_sq (x+t • v),inner_add_left,inner_add_right,
   inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
   real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
   show @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v x=b from real_inner_comm x v]
  change ‖x‖ ^ 2+t*b+(t*b+t*(t * ‖v‖ ^ 2))=1;linarith
 nlinarith[norm_nonneg (x+t • v)]
private lemma z0E {d:ℕ} {η:ℝ}(hη:0<η) (_hη1:η≤1/2)
 {x p:EuclideanSpace ℝ (Fin d)}(hxn : ‖x‖ ≤ 1) (hpn : ‖p‖ ≤ 1) (hvn:η ≤ ‖x-p‖) :
 (η^2/4)^2≤(@inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (x-p))^2 +
  (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (x-p) (x-p)) *
  (1 - @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x x):=by
 set v:=x-p;set b := @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v
 have VC : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v v = ‖v‖ ^ 2:=real_inner_self_eq_norm_sq v
 have hx2 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x x = ‖x‖ ^ 2:=real_inner_self_eq_norm_sq x
 have hbx:2*b = ‖x‖ ^ 2 + ‖v‖ ^ 2 - ‖p‖ ^ 2:=by
  have hpv:p=x-v:=by dsimp only [v];abel
  rw[hpv,←real_inner_self_eq_norm_sq (x-v),inner_sub_left,
   inner_sub_right x x v,inner_sub_right v x v,
   show @inner ℝ (EuclideanSpace ℝ (Fin d)) _ v x=b from real_inner_comm x v,
   show @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x v=b from rfl,VC,hx2];ring
 rw[VC,hx2]
 have h1mx:0≤1 - ‖x‖ ^ 2:=by nlinarith[norm_nonneg x]
 have hη2:η^2 ≤ ‖v‖ ^ 2:=X4 hη.le hvn 2;by_cases hcase:1 - ‖x‖ ^ 2≥η^2/4
 · have h1:(η^2/4)^2 ≤ ‖v‖ ^ 2*(1 - ‖x‖ ^ 2):=X1 (by nlinarith[Qg η]:(η^2/4)^2≤η^2*(η^2/4))
     (mul_le_mul hη2 hcase (by positivity) (Qg _))
   nlinarith[Qg b]
 · have v4L:η^2/4≤b:=by nlinarith[Qg ‖p‖,norm_nonneg p,QK hη]
   nlinarith[X4 (by positivity:0≤η^2/4) v4L 2,QG (Qg ‖v‖) h1mx]
private lemma z0F {d:ℕ} {p:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d)}
 {sc:ℝ→ℝ}(hp:ContDiff ℝ 1 p) (Yd:ContDiff ℝ 1 sc) (vi:∀ r,0<sc r) :
 ContDiff ℝ 1 (fun x:EuclideanSpace ℝ (Fin d)=>
  x+((-@inner ℝ _ _ x (x-p x) + √(sc ((@inner ℝ _ _ x (x-p x))^2 +
   (@inner ℝ _ _ (x-p x) (x-p x))*(1 - @inner ℝ _ _ x x)))) /
   sc (@inner ℝ _ _ (x-p x) (x-p x))) • (x-p x)):=by
 have Ju:ContDiff ℝ 1 (fun x=>x-p x):=QU.sub hp
 have ha:ContDiff ℝ 1 (fun x => @inner ℝ _ _ (x-p x) (x-p x)):=Ju.inner ℝ Ju
 have hb:ContDiff ℝ 1 (fun x => @inner ℝ _ _ x (x-p x)):=QU.inner ℝ Ju
 have hd:ContDiff ℝ 1 (fun x=>(@inner ℝ _ _ x (x-p x))^2 +
  (@inner ℝ _ _ (x-p x) (x-p x))*(1 - @inner ℝ _ _ x x)):=
  (hb.pow 2).add (ha.mul (QT.sub (QU.inner ℝ QU)))
 have ZD:ContDiff ℝ 1 (fun x => √(sc ((@inner ℝ _ _ x (x-p x))^2 +
  (@inner ℝ _ _ (x-p x) (x-p x))*(1 - @inner ℝ _ _ x x)))):=
  contDiff_iff_contDiffAt.mpr fun x=>
   (Real.contDiffAt_sqrt (vi _).ne').comp x (Yd.comp hd).contDiffAt
 exact QU.add (((hb.neg.add ZD).div (Yd.comp ha) fun x=>(vi _).ne').smul Ju)
private lemma z0G {d:ℕ} {η:ℝ}(hη:0<η) (hη1:η≤1/2)
 (p:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d))
 (hp:ContDiff ℝ 1 p)
 (hpm:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖p x‖ ≤ 1)
 (hsep:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,η ≤ ‖x-p x‖) :
 ∃ g:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d),ContDiff ℝ 1 g∧(∀ x,‖x‖ = 1→g x=x) ∧
  (∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖g x‖ = 1):=by
 let E:=EuclideanSpace ℝ (Fin d);let B:=closedBall (0:E) 1;let v:E→E:=fun x=>x-p x
 let b:E→ℝ:=fun x => @inner ℝ E _ x (v x)
 have Yo:∀ x∈B,(η^2/4)^2 ≤(b x)^2+(@inner ℝ E _ (v x) (v x))*(1 - @inner ℝ E _ x x):=fun x hx=>
  z0E hη hη1 (by simpa[B] using hx) (hpm x hx) (hsep x hx)
 set v3:=(η^2/4)^2;have vZ:0<v3:=by dsimp[v3];positivity
 obtain⟨sc,hsc_sm,hsc_pos,hsc_id⟩:=z0C vZ
 let aRaw:E→ℝ:=fun x => @inner ℝ E _ (v x) (v x)
 let dRaw:E→ℝ:=fun x=>(b x)^2+aRaw x*(1 - @inner ℝ E _ x x)
 let tFn:E→ℝ:=fun x=>(-b x + √(sc (dRaw x)))/sc (aRaw x)
 let g:E→E:=fun x=>x+tFn x • v x
 have vA:ContDiff ℝ 1 g:=z0F hp hsc_sm hsc_pos
 have v4N:∀ x∈B,sc (aRaw x) = ‖v x‖ ^ 2∧0 < ‖v x‖ ^ 2:=fun x hx=>by
  have VC:aRaw x = ‖v x‖ ^ 2:=real_inner_self_eq_norm_sq (v x)
  have hlo:v3 ≤ ‖v x‖ ^ 2:=by
   have h1:η^2 ≤ ‖v x‖ ^ 2:=X4 hη.le (hsep x hx) 2;have h2:η^2≤1/4:=by nlinarith
   dsimp only [v3];nlinarith[Qg η]
  rw[VC];exact⟨hsc_id _ hlo,X3 vZ hlo⟩
 have v1t:∀ x∈B,sc (dRaw x)=dRaw x∧0≤dRaw x:=fun x hx=>⟨hsc_id _ (Yo x hx),X1 vZ.le (Yo x hx)⟩
 refine⟨g,vA,?_,?_⟩
 · intro x hx
   have hxb:x∈B:=by simp[B,hx]
   have JX:dRaw x=(b x)^2:=by
    dsimp[dRaw];rw[real_inner_self_eq_norm_sq,hx,one_pow,sub_self,mul_zero,add_zero]
   have v4K:0≤b x:=by
    have hpn : ‖p x‖ ≤ 1:=hpm x hxb
    have:b x=1 - @inner ℝ E _ x (p x):=by
     dsimp[b,v];rw[inner_sub_right,real_inner_self_eq_norm_sq,hx,one_pow]
    have hcs : @inner ℝ E _ x (p x)≤1:=
     X1 (real_inner_le_norm x (p x)) (by rw[hx,one_mul];exact hpn)
    linarith
   have ht0:tFn x=0:=by
    dsimp[tFn];rw[(v1t x hxb).1,JX,sqrt_sq v4K,neg_add_cancel,zero_div]
   simp[g,ht0]
 · intro x hx
   have KP:=v4N x hx;have JX:=v1t x hx
   have Wx:dRaw x=(b x)^2 + ‖v x‖ ^ 2*(1 - ‖x‖ ^ 2):=by
    dsimp only [dRaw,aRaw];rw[real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
   exact z0D KP.2
    (by dsimp only [tFn];rw[KP.1,JX.1,Wx]) (Wx ▸ JX.2)
private lemma z0H {d:ℕ} {x fx p0:EuclideanSpace ℝ (Fin d)} {δ ε : ℝ}
 (hε : 0 < ε) (hδx:δ ≤ ‖x-fx‖) (hfx : ‖fx‖ ≤ 1) (hap : ‖p0-fx‖ < ε) (hεδ:4 * ε = δ) :
 δ/2 ≤ ‖x-(1 + ε)⁻¹ • p0‖ := by
 have h1e:0<1 + ε := by linarith
 have v0a:(1 + ε)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (by linarith)
 have heq:(1 + ε)⁻¹ • p0-fx=(1 + ε)⁻¹ • (p0-fx)-(ε * (1 + ε)⁻¹) • fx:=by
  have h1:(1 + ε)⁻¹ - 1 = -(ε * (1 + ε)⁻¹):=by field_simp[h1e.ne'];ring
  rw[smul_sub,sub_eq_add_neg ((1 + ε)⁻¹ • p0-_),←neg_smul,←h1,sub_smul,one_smul];abel
 have Jx : ‖(1 + ε)⁻¹ • p0-fx‖ ≤ 2 * ε := by
  have hle1 : ‖(1 + ε)⁻¹ • p0-fx‖ ≤ (1 + ε)⁻¹ * ‖p0-fx‖ + ε * (1 + ε)⁻¹ * ‖fx‖ := by
   rw[heq];refine X1 (norm_sub_le _ _) (QJ ?_ ?_)
   · rw[norm_smul,norm_inv,norm_eq_abs,QQ h1e]
   · rw[norm_smul,norm_eq_abs,QQ (mul_pos hε (inv_pos.mpr h1e))]
  have ha:(1 + ε)⁻¹ * ‖p0-fx‖ ≤ 1 * ε := mul_le_mul v0a hap.le (norm_nonneg _) Qd
  have hb : ε * (1 + ε)⁻¹ * ‖fx‖ ≤ (ε * 1)*1:=
   mul_le_mul (Qb v0a hε.le) hfx (norm_nonneg _) (by linarith)
  linarith
 have htri : ‖x-fx‖ ≤ ‖x-(1 + ε)⁻¹ • p0‖ + ‖(1 + ε)⁻¹ • p0-fx‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (x-(1 + ε)⁻¹ • p0) ((1 + ε)⁻¹ • p0-fx)
 linarith
private lemma z0I {d:ℕ} (v8:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d))
 (Wh:Q1 v8 (closedBall 0 1))
 (Wg:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖v8 x‖ ≤ 1) :
 ∃ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,v8 x=x:=by
 by_contra hno
 have vi:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,0 < ‖x-v8 x‖ :=
  fun x hx=>norm_pos_iff.mpr (sub_ne_zero.mpr fun heq=>hno ⟨x,hx,heq.symm⟩)
 obtain⟨v1,yq,hmin⟩:=(isCompact_closedBall (0:EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
  ⟨0,Metric.mem_closedBall_self Qd⟩ (Qm.sub Wh).norm
 obtain⟨δ,hδ,v0l,hδ_le⟩:∃ δ:ℝ,0<δ∧δ≤1 ∧
  ∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,δ ≤ ‖x-v8 x‖ :=
  ⟨min ‖v1-v8 v1‖ 1,lt_min (vi v1 yq) Qf,min_le_right _ _,fun x hx=>X1 (min_le_left _ _) (hmin hx)⟩
 obtain⟨ε,hε,hεδ⟩:∃ ε : ℝ,0 < ε ∧ 4 * ε = δ:=⟨δ/4,by linarith,by ring⟩
 have h1e:0<1 + ε := by linarith
 obtain⟨v6,v2n,hp₀_ap⟩:=z0B v8 Wh hε
 obtain⟨g,vA,hgb,hgs⟩:=z0G (QY hδ) (by linarith)
  (fun x=>(1 + ε)⁻¹ • v6 x) (v2n.const_smul (1 + ε)⁻¹)
  (fun x hx=>by
   rw[norm_smul,norm_inv,norm_eq_abs,QQ h1e]
   exact (inv_mul_le_iff₀ h1e).mpr
    (by linarith[norm_sub_norm_le (v6 x) (v8 x),hp₀_ap x hx,Wg x hx]))
  (fun x hx=>z0H hε (hδ_le x hx) (Wg x hx) (hp₀_ap x hx) hεδ)
 exact z0A g vA hgb hgs
private theorem z0J {d:ℕ} {R:ℝ}(hR:0≤R) (f:EuclideanSpace ℝ (Fin d)→EuclideanSpace ℝ (Fin d))
 (hf:Q1 f (closedBall 0 R))
 (hmap:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) R,
  f x∈closedBall (0:EuclideanSpace ℝ (Fin d)) R) :
 ∃ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) R,f x=x:=by
 by_cases hR0:R=0
 · have h0m:(0:EuclideanSpace ℝ (Fin d))∈closedBall 0 R:=Metric.mem_closedBall_self hR
   have Z1:=mem_closedBall.mp (hmap 0 h0m);rw[hR0,dist_le_zero] at Z1
   exact⟨0,h0m,Z1⟩
 · have WS:0<R:=lt_of_le_of_ne hR (Ne.symm hR0)
   have hRm:MapsTo (fun x:EuclideanSpace ℝ (Fin d)=>R • x)
    (closedBall 0 1) (closedBall 0 R):=fun x hx=>by
    rw[mem_closedBall_zero_iff] at hx ⊢
    rw[norm_smul,norm_eq_abs,QQ WS]
    exact mul_le_of_le_one_right WS.le hx
   have vA:Q1 (fun x=>R⁻¹ • f (R • x)) (closedBall 0 1):=
    (hf.comp (Qk.const_smul R).continuousOn hRm).const_smul R⁻¹
   have hgm:∀ x∈closedBall (0:EuclideanSpace ℝ (Fin d)) 1,‖R⁻¹ • f (R • x)‖ ≤ 1:=fun x hx=>by
    have hfx : ‖f (R • x)‖ ≤ R:=mem_closedBall_zero_iff.mp (hmap (R • x) (hRm hx))
    rw[norm_smul,norm_inv,norm_eq_abs,QQ WS]
    exact inv_mul_le_one_of_le₀ hfx hR
   obtain⟨x,hx,hfix⟩:=z0I (fun x=>R⁻¹ • f (R • x)) vA hgm
   exact⟨R • x,hRm hx,by simpa only [smul_inv_smul₀ hR0] using congr_arg (R • ·) hfix⟩
open MeasureTheory Set Filter Topology BigOperators
private noncomputable def z0K(aM r:ℝ):ℝ:=(1-Real.smoothTransition (r-(max aM 0+1)))*exp r
private lemma z0L(aM:ℝ):Q5 (z0K aM):=(QT.sub (Real.smoothTransition.contDiff.comp
  (QU.sub QT))).mul Xn
private lemma z0M(aM:ℝ) {r:ℝ}(hr:r≤max aM 0+1) :
 z0K aM r=exp r:=by
 simp[z0K,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr)]
private lemma z0N(aM:ℝ) {r:ℝ}(hr:max aM 0+2≤r) :
 z0K aM r=0:=by
 simp[z0K,Real.smoothTransition.one_of_one_le (by linarith:1≤r-(max aM 0+1))]
private lemma z0O(aM:ℝ) {r:ℝ}(hr:r≤aM) :
 deriv (z0K aM) r=exp r:=by
 have yc:r<max aM 0+1:=by linarith[QL aM 0]
 have vT:z0K aM =ᶠ[𝓝 r] exp:=by
  filter_upwards[gt_mem_nhds yc] with x hx
  exact z0M aM hx.le
 rw[vT.deriv_eq,Real.deriv_exp]
private lemma z0P(aM:ℝ) (k:ℕ) :
 ∃ B>0,∀ r:ℝ,|iteratedDeriv k (z0K aM) r| ≤ B:=by
 set M:=max aM 0
 obtain⟨B₀,v56⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc M (M+3))
  (((z0L aM).continuous_iteratedDeriv k QX).continuousOn)
 refine⟨max 1 (max B₀ (exp (M+1))),X3 Qf (QL _ _),fun r => ?_⟩
 by_cases h1:r<M+1
 · have vT:z0K aM =ᶠ[𝓝 r] exp:=by
    filter_upwards[gt_mem_nhds h1] with x hx;exact z0M aM hx.le
   rw[vT.iteratedDeriv_eq k,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,QQ (QS r)]
   exact X1 (Xe.mpr h1.le) (X1 (QM _ _) (QM _ _))
 · by_cases h2:r≤M+3
   · have Ye:r∈Icc M (M+3):=⟨by linarith,h2⟩
     exact X1 (by simpa[norm_eq_abs] using v56 r Ye)
      (X1 (QL _ _) (QM _ _))
   · have Z0:M+2<r:=by linarith
     have vT:z0K aM =ᶠ[𝓝 r] (fun _=>(0:ℝ)):=by
      filter_upwards[lt_mem_nhds Z0] with x hx;exact z0N aM hx.le
     rw[vT.iteratedDeriv_eq k]
     rcases k with _ | k
     · simp
     · rw[iteratedDeriv_const,if_neg (Nat.succ_ne_zero k),abs_zero]
       exact X1 Qd (QL _ _)
private noncomputable def z0Q(R:ℝ) (m:ℕ):ℝ:=(m:ℝ)*Xc/(2*R)
private noncomputable def z0R(R:ℝ) (m:ℕ) (s:ℝ):ℝ:=(√R)⁻¹ * sin (z0Q R m*(s+R))
private noncomputable def z0S(R:ℝ) (m:ℕ) (s:ℝ):ℝ:=(√R)⁻¹ * cos (z0Q R m*(s+R))
private noncomputable def z0T:ℕ→ℝ
 | 0=>0
 | n+1=>2*Xc*((n/2+1:ℕ):ℝ)
private noncomputable def z0U:ℕ→ℝ→ℝ
 | 0,_=>1
 | n+1,t=>
  if n % 2=0 then √2*cos (2*Xc*((n/2+1:ℕ):ℝ)*t)
  else √2*sin (2*Xc*((n/2+1:ℕ):ℝ)*t)
private def z0V:ℕ→ℕ
 | 0=>0
 | n+1=>if n % 2=0 then n+2 else n
private def z0W:ℕ→ℝ
 | 0=>1
 | n+1=>if n % 2=0 then -1 else 1
private lemma z0X(n:ℕ):0≤z0T n:=by
 cases n with
 | zero=>simp[z0T]
 | succ n=>simp only [z0T];positivity
private lemma z0Y(n:ℕ):z0T (z0V n)=z0T n:=by
 cases n with
 | zero=>rfl
 | succ n=>
  by_cases h:n % 2=0
  · simp only [z0V,h,↓reduceIte,z0T]
    congr 2;omega
  · have hn1:1≤n:=by omega
    obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
    simp only [z0V,h,↓reduceIte,z0T]
    congr 2;omega
private lemma z0Z {N n:ℕ}(hn:n<2*N+1):z0V n<2*N+1:=by
 cases n with
 | zero=>simp[z0V]
 | succ n=>simp only [z0V];split_ifs with h <;> omega
private lemma z10(n:ℕ):z0V (z0V n)=n:=by
 cases n with
 | zero=>rfl
 | succ n=>
  by_cases h:n % 2=0
  · have h2:(n+1) % 2≠0:=by omega
    simp[z0V,h,h2]
  · obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
    have hm:m % 2=0:=by omega
    simp[z0V,h,hm]
private lemma z11(n:ℕ) (t:ℝ):z0U n (t+1)=z0U n t:=by
 cases n with
 | zero=>rfl
 | succ n=>
  set k:ℕ:=n/2+1
  have Vg:2*Xc*(k:ℝ)*(t+1)=2*Xc*(k:ℝ)*t+k*(2*Xc):=by
   ring
  simp only [z0U];split_ifs
  · rw[Vg,Real.cos_add_nat_mul_two_pi]
  · rw[Vg,Real.sin_add_nat_mul_two_pi]
private lemma z12(n:ℕ) (t:ℝ) :
 Q3 (z0U n) (z0W n*z0T n*z0U (z0V n) t) t:=by
 cases n with
 | zero=>
  have h0:z0W 0*z0T 0*z0U (z0V 0) t=0:=by simp[z0W,z0T]
  rw[h0];exact Xh t (1:ℝ)
 | succ n=>
  by_cases h:n % 2=0
  · have h2:(n+1) % 2≠0:=by omega
    have hk:(n+1)/2=n/2:=by omega
    set ω:=2*Xc*((n/2+1:ℕ):ℝ)
    have heq:z0U (n+1)=fun y => √2*cos (ω*y):=by
     ext y;simp[z0U,h,ω]
    have Yz:z0W (n+1)*z0T (n+1)*z0U (z0V (n+1)) t =√2*(-sin (ω*t)*(ω*1)):=by
     simp only [z0W,z0T,z0V,z0U,h,h2,↓reduceIte,hk,ω];ring
    rw[heq,Yz]
    exact (((Qn t).const_mul ω).cos).const_mul (√2)
  · obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
    have hm:m % 2=0:=by omega
    have hk:(m+1)/2=m/2:=by omega
    set ω:=2*Xc*((m/2+1:ℕ):ℝ)
    have heq:z0U (m+1+1)=fun y => √2*sin (ω*y):=by
     ext y;simp[z0U,h,hk,ω]
    have Yz:z0W (m+1+1)*z0T (m+1+1)*z0U (z0V (m+1+1)) t =√2*(cos (ω*t)*(ω*1)):=by
     simp only [z0W,z0T,z0V,z0U,h,hm,↓reduceIte,hk,ω];ring
    rw[heq,Yz]
    exact (((Qn t).const_mul ω).sin).const_mul (√2)
private lemma z13(R:ℝ) (m:ℕ) (s:ℝ) : Q3 (z0R R m) (z0Q R m*z0S R m s) s:=
 (((((Qn s).add_const R).const_mul (z0Q R m)).sin).const_mul
  (√R)⁻¹).congr_deriv (by simp only [z0S];ring)
private lemma z14(R:ℝ) (m:ℕ) (s:ℝ) : Q3 (z0S R m) (-(z0Q R m*z0R R m s)) s:=
 (((((Qn s).add_const R).const_mul (z0Q R m)).cos).const_mul
  (√R)⁻¹).congr_deriv (by simp only [z0R];ring)
private lemma z15 {R:ℝ}(hR:0<R) (m:ℕ) :
 z0R R m (-R)=0∧z0R R m R=0:=by
 constructor
 · simp[z0R]
 · simp only [z0R,z0Q]
   have:(m:ℝ)*Xc/(2*R)*(R+R)=(m:ℝ)*Xc:=by
    have:=hR.ne';field_simp;ring_nf
   rw[this,sin_nat_mul_pi,mul_zero]
private lemma z16 {R:ℝ}(_hR:0<R) (m:ℕ) (s:ℝ) :
 |z0R R m s| ≤ (√R)⁻¹ ∧ |z0S R m s| ≤ (√R)⁻¹ := by
 have hri:0≤(√R)⁻¹ := inv_nonneg.mpr (Xt R)
 exact⟨by
  simp only [z0R,abs_mul,QP hri]
  exact mul_le_of_le_one_right hri (Xr _),
  by
   simp only [z0S,abs_mul,QP hri]
   exact mul_le_of_le_one_right hri (Xq _)⟩
private lemma z17(n:ℕ) (t:ℝ) : |z0U n t| ≤ √2:=by
 have Vo:(1:ℝ) ≤ √2:=by
  rw[←sqrt_one];exact Xs (by norm_num)
 cases n with
 | zero=>simp[z0U,Vo]
 | succ n=>
  simp only [z0U];split_ifs
  · rw[abs_mul,QP (Xt 2)]
    exact mul_le_of_le_one_right (Xt 2) (Xq _)
  · rw[abs_mul,QP (Xt 2)]
    exact mul_le_of_le_one_right (Xt 2) (Xr _)
private lemma z18(k : ℤ) :
 (∫ u in Q4..1,cos ((k:ℝ)*Xc*u))=if k=0 then 1 else 0:=by
 split_ifs with hk
 · subst hk;simp
 · have hω:(k:ℝ)*Xc≠0:=mul_ne_zero (Int.cast_ne_zero.mpr hk) pi_ne_zero
   have hd:∀ u∈uIcc (0:ℝ) 1,Q3 (fun x=>sin ((k:ℝ)*Xc*x)/((k:ℝ)*Xc))
     (cos ((k:ℝ)*Xc*u)) u:=fun u _=>
    ((((Qn u).const_mul ((k:ℝ)*Xc)).sin).div_const _).congr_deriv
     (by field_simp)
   rw[Qq hd
    ((by fun_prop:Q0 _).intervalIntegrable 0 1)]
   simp[Real.sin_int_mul_pi]
private lemma z19 {R:ℝ}(hR:0<R) {v9 va:ℕ}(v4c:1≤v9) (v4b:1≤va) :
 (∫ s in (-R)..R,z0R R v9 s*z0R R va s)=if v9=va then 1 else 0:=by
 set vV : ℤ := (v9 : ℤ)-(va : ℤ);set yb : ℤ := (v9 : ℤ)+(va : ℤ)
 have yH:∀ s,z0R R v9 s*z0R R va s =(2*R)⁻¹ * (cos ((vV:ℝ)*Xc*((s+R)/(2*R))) -
   cos ((yb:ℝ)*Xc*((s+R)/(2*R)))):=fun s=>by
  simp only [z0R,z0Q,vV,yb,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  have ZD:(√R)⁻¹ * (√R)⁻¹ = R⁻¹ := by
   rw[←mul_inv,Real.mul_self_sqrt hR.le]
  have v43:=cos_sub ((v9:ℝ)*Xc*((s+R)/(2*R)))
   ((va:ℝ)*Xc*((s+R)/(2*R)))
  have v25:=cos_add ((v9:ℝ)*Xc*((s+R)/(2*R)))
   ((va:ℝ)*Xc*((s+R)/(2*R)))
  have v0:(v9:ℝ)*Xc*((s+R)/(2*R)) -
   (va:ℝ)*Xc*((s+R)/(2*R)) =
   ((v9:ℝ)-(va:ℝ))*Xc*((s+R)/(2*R)):=by ring
  have Zq:(v9:ℝ)*Xc*((s+R)/(2*R)) +(va:ℝ)*Xc*((s+R)/(2*R)) =
   ((v9:ℝ)+(va:ℝ))*Xc*((s+R)/(2*R)):=by ring
  rw[v0] at v43;rw[Zq] at v25
  have KP:(v9:ℝ)*Xc/(2*R)*(s+R) =(v9:ℝ)*Xc*((s+R)/(2*R)):=by ring
  have ha2:(va:ℝ)*Xc/(2*R)*(s+R) =(va:ℝ)*Xc*((s+R)/(2*R)):=by ring
  rw[KP,ha2]
  set s1:=sin ((v9:ℝ)*Xc*((s+R)/(2*R)));set s2:=sin ((va:ℝ)*Xc*((s+R)/(2*R)))
  calc (√R)⁻¹ * s1*((√R)⁻¹ * s2)
   = ((√R)⁻¹ * (√R)⁻¹)*(s1*s2):=by ring
   _=R⁻¹ * (s1*s2):=by rw[ZD]
   _=(2*R)⁻¹ * (2*(s1*s2)):=by rw[mul_inv];ring
   _=_:=by congr 1;linarith
 have YM:∀ k : ℤ,(∫ s in (-R)..R,cos ((k:ℝ)*Xc*((s+R)/(2*R)))) =
  (2*R)*(if k=0 then 1 else 0):=fun k=>by
  have hc:=Xg
   (fun u=>cos ((k:ℝ)*Xc*u)) (by positivity:(2*R)⁻¹ ≠ 0) (R*(2*R)⁻¹)
   (a := -R) (b:=R)
  have JB:(∫ s in (-R)..R,cos ((k:ℝ)*Xc*((s+R)/(2*R)))) =
   ∫ s in (-R)..R,cos ((k:ℝ)*Xc*((2*R)⁻¹ * s+R*(2*R)⁻¹)):=
   QA fun s _=>by congr 2;ring
  have he1:(2*R)⁻¹ * (-R)+R*(2*R)⁻¹ = 0:=by ring
  have he2:(2*R)⁻¹ * R+R*(2*R)⁻¹ = 1:=by have:=hR.ne';field_simp;ring_nf
  rw[JB,hc,he1,he2,z18 k,QR,inv_inv]
 simp_rw[yH,Qz]
 rw[QC ((by fun_prop:Q0 _).intervalIntegrable _ _)
  ((by fun_prop:Q0 _).intervalIntegrable _ _),YM vV,YM yb]
 have hk2:yb≠0:=by dsimp[yb];omega
 have hk1:vV=0↔v9=va:=by dsimp[vV];omega
 rw[if_neg hk2]
 by_cases hm:v9=va
 · rw[if_pos hm,if_pos (hk1.mpr hm)];have:=hR.ne';field_simp;ring_nf
 · rw[if_neg hm,if_neg (mt hk1.mp hm)];simp
private lemma z1a {R:ℝ}(hR:0<R) {v9 va:ℕ}(v4c:1≤v9) (v4b:1≤va) :
 (∫ s in (-R)..R,z0S R v9 s*z0S R va s)=if v9=va then 1 else 0:=by
 set vV : ℤ := (v9 : ℤ)-(va : ℤ);set yb : ℤ := (v9 : ℤ)+(va : ℤ)
 have yH:∀ s,z0S R v9 s*z0S R va s =(2*R)⁻¹ * (cos ((vV:ℝ)*Xc*((s+R)/(2*R))) +
   cos ((yb:ℝ)*Xc*((s+R)/(2*R)))):=fun s=>by
  simp only [z0S,z0Q,vV,yb,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  have ZD:(√R)⁻¹ * (√R)⁻¹ = R⁻¹ := by
   rw[←mul_inv,Real.mul_self_sqrt hR.le]
  have h1:=cos_sub ((v9:ℝ)*Xc*((s+R)/(2*R)))
   ((va:ℝ)*Xc*((s+R)/(2*R)))
  have h2:=cos_add ((v9:ℝ)*Xc*((s+R)/(2*R)))
   ((va:ℝ)*Xc*((s+R)/(2*R)))
  rw[show (v9:ℝ)*Xc*((s+R)/(2*R))-(va:ℝ)*Xc*((s+R)/(2*R)) =
   ((v9:ℝ)-(va:ℝ))*Xc*((s+R)/(2*R)) by ring] at h1
  rw[show (v9:ℝ)*Xc*((s+R)/(2*R))+(va:ℝ)*Xc*((s+R)/(2*R)) =
   ((v9:ℝ)+(va:ℝ))*Xc*((s+R)/(2*R)) by ring] at h2
  rw[show (v9:ℝ)*Xc/(2*R)*(s+R) =(v9:ℝ)*Xc*((s+R)/(2*R)) by ring,show (va:ℝ)*Xc/(2*R)*(s+R) =
    (va:ℝ)*Xc*((s+R)/(2*R)) by ring]
  set c1:=cos ((v9:ℝ)*Xc*((s+R)/(2*R)));set c2:=cos ((va:ℝ)*Xc*((s+R)/(2*R)))
  calc (√R)⁻¹ * c1*((√R)⁻¹ * c2)
   = R⁻¹ * (c1*c2):=by rw[←ZD];ring
   _=(2*R)⁻¹ * (2*(c1*c2)):=by rw[mul_inv];ring
   _=_:=by congr 1;linarith
 have YM:∀ k : ℤ,(∫ s in (-R)..R,cos ((k:ℝ)*Xc*((s+R)/(2*R)))) =
  (2*R)*(if k=0 then 1 else 0):=fun k=>by
  have hc:=Xg
   (fun u=>cos ((k:ℝ)*Xc*u)) (by positivity:(2*R)⁻¹ ≠ 0) (R*(2*R)⁻¹)
   (a := -R) (b:=R)
  have JB:(∫ s in (-R)..R,cos ((k:ℝ)*Xc*((s+R)/(2*R)))) =
   ∫ s in (-R)..R,cos ((k:ℝ)*Xc*((2*R)⁻¹ * s+R*(2*R)⁻¹)):=
   QA fun s _=>by congr 2;ring
  rw[JB,hc,show (2*R)⁻¹ * (-R)+R*(2*R)⁻¹ = 0 by ring,
   show (2*R)⁻¹ * R+R*(2*R)⁻¹ = 1 by have:=hR.ne';field_simp;ring_nf,
   z18 k,QR,inv_inv]
 simp_rw[yH,Qz]
 rw[QB ((by fun_prop:Q0 _).intervalIntegrable _ _)
  ((by fun_prop:Q0 _).intervalIntegrable _ _),YM vV,YM yb,
  if_neg (show yb≠0 by dsimp[yb];omega)]
 have hk1:vV=0↔v9=va:=by dsimp[vV];omega
 by_cases hm:v9=va
 · rw[if_pos hm,if_pos (hk1.mpr hm)];have:=hR.ne';field_simp;ring_nf
 · rw[if_neg hm,if_neg (mt hk1.mp hm)];simp
private lemma z1b(k : ℤ) :
 (∫ t in Q4..1,sin (2*Xc*(k:ℝ)*t))=0:=by
 by_cases hk:k=0
 · subst hk;simp
 · have hω:2*Xc*(k:ℝ)≠0:=mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Int.cast_ne_zero.mpr hk)
   have hd:∀ t∈uIcc (0:ℝ) 1,Q3 (fun x => -(cos (2*Xc*(k:ℝ)*x)/(2*Xc*(k:ℝ))))
     (sin (2*Xc*(k:ℝ)*t)) t:=fun t _=>
    (((((Qn t).const_mul _).cos).div_const _).neg).congr_deriv (by field_simp)
   rw[Qq hd
    ((by fun_prop:Q0 _).intervalIntegrable 0 1)]
   have:2*Xc*(k:ℝ)*1=(k:ℝ)*(2*Xc):=by ring
   rw[this,Real.cos_int_mul_two_pi];simp
private lemma z1c(v1F v0g:ℕ) :
 (∫ t in Q4..1,z0U v1F t*z0U v0g t)=if v1F=v0g then 1 else 0:=by
 have Zn:∀ k : ℤ,(∫ t in Q4..1,cos (2*Xc*(k:ℝ)*t)) =if k=0 then 1 else 0:=fun k=>by
  have:(fun t:ℝ=>cos (2*Xc*(k:ℝ)*t)) =fun t=>cos (((2*k : ℤ):ℝ)*Xc*t):=by
   ext t;push_cast;ring_nf
  rw[this,z18 (2*k)]
  simp
 cases v1F with
 | zero=>
  cases v0g with
  | zero=>simp[z0U]
  | succ m=>
   simp only [z0U,one_mul,Nat.zero_ne_add_one,↓reduceIte]
   set j:ℕ:=m/2+1;have hk:(j : ℤ)≠0:=by dsimp[j];omega
   have YO:=Zn (j : ℤ);rw[if_neg hk,Int.cast_natCast] at YO
   have hs0:=z1b (j : ℤ);rw[Int.cast_natCast] at hs0
   split_ifs
   · change (∫ t in Q4..1,√2*cos (2*Xc*(j:ℝ)*t))=0
     rw[Qz,YO,mul_zero]
   · change (∫ t in Q4..1,√2*sin (2*Xc*(j:ℝ)*t))=0
     rw[Qz,hs0,mul_zero]
 | succ v9=>
  cases v0g with
  | zero=>
   simp only [z0U,mul_one,Nat.add_one_ne_zero,↓reduceIte]
   set j:ℕ:=v9/2+1;have hk:(j : ℤ)≠0:=by dsimp[j];omega
   have YO:=Zn (j : ℤ);rw[if_neg hk,Int.cast_natCast] at YO
   have hs0:=z1b (j : ℤ);rw[Int.cast_natCast] at hs0
   split_ifs
   · change (∫ t in Q4..1,√2*cos (2*Xc*(j:ℝ)*t))=0
     rw[Qz,YO,mul_zero]
   · change (∫ t in Q4..1,√2*sin (2*Xc*(j:ℝ)*t))=0
     rw[Qz,hs0,mul_zero]
  | succ va=>
   set vo:ℕ:=v9/2+1;set vn:ℕ:=va/2+1;set yv : ℤ := (vo : ℤ)-(vn : ℤ)
   set yL : ℤ := (vo : ℤ)+(vn : ℤ);have YL:yL≠0:=by dsimp[yL,vo,vn];omega
   have Vo : √2 * √2=2:=Real.mul_self_sqrt (by norm_num)
   simp only [z0U,Nat.add_right_cancel_iff]
   by_cases p1:v9 % 2=0 <;> by_cases p2:va % 2=0 <;> simp only [p1,p2,↓reduceIte]
   ·
    have heq:(fun t:ℝ => √2*cos (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t))) =
     fun t=>cos (2*Xc*(yv:ℝ)*t) +cos (2*Xc*(yL:ℝ)*t):=by
     ext t
     have c1:=cos_sub (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     have c2:=cos_add (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     have a1:2*Xc*(vo:ℝ)*t-2*Xc*(vn:ℝ)*t =2*Xc*(yv:ℝ)*t:=by simp[yv];ring
     have a2:2*Xc*(vo:ℝ)*t+2*Xc*(vn:ℝ)*t =2*Xc*(yL:ℝ)*t:=by simp[yL];ring
     rw[a1] at c1;rw[a2] at c2
     have : √2*cos (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t)) =(√2 * √2) *
      (cos (2*Xc*(vo:ℝ)*t)*cos (2*Xc*(vn:ℝ)*t)):=by ring
     rw[this,Vo];linarith
    change (∫ t in Q4..1,√2*cos (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t)))=_
    rw[heq,QB ((by fun_prop:Q0 _).intervalIntegrable _ _)
     ((by fun_prop:Q0 _).intervalIntegrable _ _),Zn yv,Zn yL,if_neg YL,add_zero]
    have:yv=0↔v9=va:=by dsimp[yv,vo,vn];omega
    by_cases hm:v9=va <;> simp[hm,this]
   ·
    have Yb:v9≠va:=fun h=>p2 (h ▸ p1)
    rw[if_neg Yb]
    have heq:(fun t:ℝ => √2*cos (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t))) =
     fun t=>sin (2*Xc*(yL:ℝ)*t) -
      sin (2*Xc*(yv:ℝ)*t):=by
     ext t
     have s1:=sin_add (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     have s2:=sin_sub (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     rw[show 2*Xc*(vo:ℝ)*t+2*Xc*(vn:ℝ)*t =2*Xc*(yL:ℝ)*t by simp[yL];ring] at s1
     rw[show 2*Xc*(vo:ℝ)*t-2*Xc*(vn:ℝ)*t =2*Xc*(yv:ℝ)*t by simp[yv];ring] at s2
     have : √2*cos (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t)) =(√2 * √2) *
      (cos (2*Xc*(vo:ℝ)*t)*sin (2*Xc*(vn:ℝ)*t)):=by ring
     rw[this,Vo];linarith
    change (∫ t in Q4..1,√2*cos (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t)))=0
    rw[heq,QC ((by fun_prop:Q0 _).intervalIntegrable _ _)
     ((by fun_prop:Q0 _).intervalIntegrable _ _),
     z1b,z1b,sub_self]
   ·
    have Yb:v9≠va:=fun h=>p1 (h ▸ p2)
    rw[if_neg Yb]
    have heq:(fun t:ℝ => √2*sin (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t))) =
     fun t=>sin (2*Xc*(yL:ℝ)*t) +sin (2*Xc*(yv:ℝ)*t):=by
     ext t
     have s1:=sin_add (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     have s2:=sin_sub (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     rw[show 2*Xc*(vo:ℝ)*t+2*Xc*(vn:ℝ)*t =2*Xc*(yL:ℝ)*t by simp[yL];ring] at s1
     rw[show 2*Xc*(vo:ℝ)*t-2*Xc*(vn:ℝ)*t =2*Xc*(yv:ℝ)*t by simp[yv];ring] at s2
     have : √2*sin (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t)) =(√2 * √2) *
      (sin (2*Xc*(vo:ℝ)*t)*cos (2*Xc*(vn:ℝ)*t)):=by ring
     rw[this,Vo];linarith
    change (∫ t in Q4..1,√2*sin (2*Xc*(vo:ℝ)*t) *(√2*cos (2*Xc*(vn:ℝ)*t)))=0
    rw[heq,QB ((by fun_prop:Q0 _).intervalIntegrable _ _)
     ((by fun_prop:Q0 _).intervalIntegrable _ _),
     z1b,z1b,add_zero]
   ·
    have heq:(fun t:ℝ => √2*sin (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t))) =
     fun t=>cos (2*Xc*(yv:ℝ)*t) -
      cos (2*Xc*(yL:ℝ)*t):=by
     ext t
     have c1:=cos_sub (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     have c2:=cos_add (2*Xc*(vo:ℝ)*t) (2*Xc*(vn:ℝ)*t)
     rw[show 2*Xc*(vo:ℝ)*t-2*Xc*(vn:ℝ)*t =2*Xc*(yv:ℝ)*t by simp[yv];ring] at c1
     rw[show 2*Xc*(vo:ℝ)*t+2*Xc*(vn:ℝ)*t =2*Xc*(yL:ℝ)*t by simp[yL];ring] at c2
     have : √2*sin (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t)) =(√2 * √2) *
      (sin (2*Xc*(vo:ℝ)*t)*sin (2*Xc*(vn:ℝ)*t)):=by ring
     rw[this,Vo];linarith
    change (∫ t in Q4..1,√2*sin (2*Xc*(vo:ℝ)*t) *(√2*sin (2*Xc*(vn:ℝ)*t)))=_
    rw[heq,QC ((by fun_prop:Q0 _).intervalIntegrable _ _)
     ((by fun_prop:Q0 _).intervalIntegrable _ _),Zn yv,Zn yL,if_neg YL,sub_zero]
    have:yv=0↔v9=va:=by dsimp[yv,vo,vn];omega
    by_cases hm:v9=va <;> simp[hm,this]
private lemma z1d {R:ℝ}(hR:0<R) {W:ℝ→ℝ} (hWc:Q1 W (Icc (-R) R)) (hWL:W (-R)=0)
 (J8:∀ m:ℕ,1≤m→(∫ s in (-R)..R,W s*z0S R m s)=0) :
 ∀ s∈Icc (-R) R,W s=0:=by
 set w:ℝ→ℝ:=fun u=>W (2*R*u-R)
 have hwc:Q1 w (Icc (0:ℝ) 1):=
  hWc.comp (by fun_prop) fun u hu=>⟨by nlinarith[hu.1],by nlinarith[hu.2]⟩
 set v3:ℝ:=∫ u in Q4..1,w u;set v:ℝ→ℝ:=fun u=>w u-v3
 have Ju:Q1 v (Icc (0:ℝ) 1):=hwc.sub Ql
 have v1Y:∀ m:ℕ,(∫ u in Q4..1,v u*cos ((m:ℝ)*Xc*u))=0:=by
  intro m
  rcases m with _ | m
  · simp only [Nat.cast_zero,zero_mul,cos_zero,mul_one,v]
    rw[QC (Q7 Qd hwc) Qa];simp[v3]
  · have hm:1≤m+1:=Nat.succ_pos m
    have ye:Q2
     (fun u:ℝ=>w u*cos (((m+1:ℕ):ℝ)*Xc*u)) Qu 0 1:=
     Q7 Qd
      (hwc.mul (by fun_prop:Q0 fun u:ℝ=>cos (((m+1:ℕ):ℝ)*Xc*u)).continuousOn)
    have yr:Q2
     (fun u:ℝ=>v3*cos (((m+1:ℕ):ℝ)*Xc*u)) Qu 0 1:=
     ((by fun_prop:Q0 fun u:ℝ=>cos (((m+1:ℕ):ℝ)*Xc*u)).intervalIntegrable (μ:=Qu) 0 1).const_mul v3
    have J6:(fun u:ℝ=>v u*cos (((m+1:ℕ):ℝ)*Xc*u)) =fun u=>w u*cos (((m+1:ℕ):ℝ)*Xc*u) -
      v3*cos (((m+1:ℕ):ℝ)*Xc*u):=by ext u;dsimp[v];ring
    rw[J6,QC ye yr,Qz]
    have YO:(∫ u in Q4..1,cos (((m+1:ℕ):ℝ)*Xc*u))=0:=by
     have h1:=z18 ((m+1:ℕ) : ℤ);rw[if_neg (by omega)] at h1
     simpa only [Int.cast_natCast] using h1
    rw[YO,mul_zero,sub_zero]
    have Ve:=intervalIntegral.integral_comp_mul_sub
     (fun s=>W s*z0S R (m+1) s) (by positivity:2*R≠0) R (a:=0) (b:=1)
    rw[show 2*R*0-R = -R by ring,show 2*R*1-R=R by ring,J8 (m+1) hm,smul_zero] at Ve
    have v37:(∫ u in Q4..1,W (2*R*u-R)*z0S R (m+1) (2*R*u-R)) =
     (√R)⁻¹ * (∫ u in Q4..1,w u*cos (((m+1:ℕ):ℝ)*Xc*u)):=by
     rw[←Qz]
     refine QA fun u _ => ?_
     dsimp only [z0S,z0Q,w]
     have:((m+1:ℕ):ℝ)*Xc/(2*R)*(2*R*u-R+R) =((m+1:ℕ):ℝ)*Xc*u:=by have:=hR.ne';field_simp;ring_nf
     rw[this];ring
    rw[v37,mul_eq_zero] at Ve
    exact Ve.resolve_left (inv_ne_zero (sqrt_pos.mpr hR).ne')
 have v1X:∀ k:ℕ,(∫ u in Q4..1,v u*(cos (Xc*u))^k)=0:=by
  have v46:∀ k:ℕ,(fun u:ℝ=>(cos (Xc*u))^k) ∈
   Submodule.span ℝ (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)):=by
   intro k
   induction k with
   | zero=>
    have h0:(fun u:ℝ=>cos ((0:ℕ)*Xc*u)) ∈
     Submodule.span ℝ (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)):=
     Submodule.subset_span ⟨0,rfl⟩
    simpa using h0
   | succ k ih=>
    have JA:∀ f∈Submodule.span ℝ
     (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)),
     (fun u=>f u*cos (Xc*u))∈Submodule.span ℝ
      (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)):=by
     intro f hf
     refine Submodule.span_induction (p:=fun f _=>
      (fun u=>f u*cos (Xc*u))∈Submodule.span ℝ
       (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u))) ?_ ?_ ?_ ?_ hf
     · rintro _ ⟨m,rfl⟩
       rcases m with _ | m
       · have h1:(fun u:ℝ=>cos (((1:ℕ):ℝ)*Xc*u))∈Submodule.span ℝ
          (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)):=
          Submodule.subset_span ⟨1,rfl⟩
         simpa using h1
       · have heq:(fun u:ℝ=>cos (((m+1:ℕ):ℝ)*Xc*u) *cos (Xc*u)) =
          (1/2:ℝ) • (fun u=>cos (((m+2:ℕ):ℝ)*Xc*u)) +
          (1/2:ℝ) • (fun u=>cos ((m:ℝ)*Xc*u)):=by
          ext u;dsimp only [Pi.add_apply,Pi.smul_apply,QR]
          have c1:=cos_add (((m+1:ℕ):ℝ)*Xc*u) (Xc*u);have c2:=cos_sub (((m+1:ℕ):ℝ)*Xc*u) (Xc*u)
          rw[show ((m+1:ℕ):ℝ)*Xc*u+Xc*u =((m+2:ℕ):ℝ)*Xc*u by push_cast;ring] at c1
          rw[show ((m+1:ℕ):ℝ)*Xc*u-Xc*u =(m:ℝ)*Xc*u by push_cast;ring] at c2
          simp only [QR];linarith
         exact heq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m+2,rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩))
     · have:(fun u:ℝ=>(0:ℝ→ℝ) u*cos (Xc*u))=0:=by ext u;simp
       rw[this];exact Submodule.zero_mem _
     · intro v8 vg _ _ ZI h₂
       have:(fun u=>(v8+vg) u*cos (Xc*u)) =(fun u=>v8 u*cos (Xc*u))+(fun u=>vg u*cos (Xc*u)):=by
        ext u;simp[add_mul]
       rw[this];exact Submodule.add_mem _ ZI h₂
     · intro a v8 _ vY
       have:(fun u=>(a • v8) u*cos (Xc*u)) =a • (fun u=>v8 u*cos (Xc*u)):=by
        ext u;simp[mul_assoc]
       rw[this];exact Submodule.smul_mem _ a vY
    simpa only [pow_succ] using JA _ ih
  intro k
  let S:Submodule ℝ C(Icc (0:ℝ) 1,ℝ):=
   {
    carrier:={f | (∫ u in Q4..1,v u *
     f ⟨max 0 (min 1 u),QL _ _,max_le Qd (min_le_left _ _)⟩)=0}
    zero_mem':=by simp
    add_mem':=fun {v8 vg} ZI h₂=>by
     have cl:∀ g:C(Icc (0:ℝ) 1,ℝ),Q2
      (fun u=>v u*g ⟨max 0 (min 1 u),QL _ _,max_le Qd (min_le_left _ _)⟩) Qu 0 1:=fun g=>
      Q7 Qd
       (Ju.mul (g.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).continuousOn)
     change (∫ u in Q4..1,v u*(v8 _+vg _))=0;simp_rw[mul_add]
     rw[QB (cl v8) (cl vg),ZI,h₂,add_zero]
    smul_mem':=fun a {f} hf=>by
     change (∫ u in Q4..1,v u*(a*f _))=0
     have:(fun u:ℝ=>v u*(a*f ⟨max 0 (min 1 u),QL _ _,max_le Qd (min_le_left _ _)⟩)) =
      fun u=>a*(v u*f ⟨max 0 (min 1 u),QL _ _,max_le Qd (min_le_left _ _)⟩):=by ext u;ring
     rw[this,Qz,hf,mul_zero] }
  have Ye:∀ f∈Submodule.span ℝ
   (Set.range fun m:ℕ=>fun u:ℝ=>cos ((m:ℝ)*Xc*u)),
   ∃ hc:Q0 f,(⟨fun x=>f x.1,hc.comp continuous_subtype_val⟩ : C(Icc (0:ℝ) 1,ℝ))∈S:=fun f hf=>
   Submodule.span_induction (p:=fun f _=>∃ hc:Q0 f,
     (⟨fun x=>f x.1,hc.comp continuous_subtype_val⟩:C(Icc (0:ℝ) 1,ℝ))∈S)
    (by
     rintro _ ⟨m,rfl⟩;refine⟨by fun_prop,?_⟩
     show (∫ u in Q4..1,v u*cos ((m:ℝ)*Xc*max 0 (min 1 u)))=0
     refine (QA fun u hu => ?_).trans (v1Y m)
     rw[Qy Qd] at hu
     rw[min_eq_right hu.2,max_eq_right hu.1])
    ⟨Qj,S.zero_mem⟩
    (fun v8 vg _ _ ⟨c₁,ZI⟩ ⟨c₂,h₂⟩=>⟨c₁.add c₂,S.add_mem ZI h₂⟩)
    (fun a f _ ⟨c,h⟩=>⟨(Qj:Q0 fun _:ℝ=>a).mul c,S.smul_mem a h⟩) hf
  obtain⟨_,hkS⟩:=Ye _ (v46 k)
  have hkS0:(∫ u in Q4..1,v u*(cos (Xc*max 0 (min 1 u)))^k)=0:=hkS
  refine (QA fun u hu => ?_).trans hkS0
  rw[Qy Qd] at hu
  rw[min_eq_right hu.2,max_eq_right hu.1]
 have v0m:∀ P:Polynomial ℝ,(∫ u in Q4..1,v u*P.eval (cos (Xc*u)))=0:=fun P=>by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>
   simp only [Polynomial.eval_add,mul_add]
   have cp:Q0 (fun u:ℝ=>p.eval (cos (Xc*u))):=p.continuous.comp (Xo.comp (Qj.mul Qk))
   have cq:Q0 (fun u:ℝ=>q.eval (cos (Xc*u))):=q.continuous.comp (Xo.comp (Qj.mul Qk))
   have ip:Q2 (fun u=>v u*p.eval (cos (Xc*u))) Qu 0 1:=Q7 Qd (Ju.mul cp.continuousOn)
   have iq:Q2 (fun u=>v u*q.eval (cos (Xc*u))) Qu 0 1:=Q7 Qd (Ju.mul cq.continuousOn)
   rw[QB ip iq,hp,hq,add_zero]
  | monomial k a=>
   simp only [Polynomial.eval_monomial]
   have:(fun u:ℝ=>v u*(a*cos (Xc*u)^k)) =fun u=>a*(v u*cos (Xc*u)^k):=by ext u;ring
   rw[this,Qz,v1X k,mul_zero]
 have hv_sq:(∫ u in Q4..1,(v u)^2)=0:=by
  refine le_antisymm ?_ (Qt Qd fun u _=>Qg _)
  refine Xk fun ε hε => ?_
  rw[zero_add]
  obtain⟨YX,Zw⟩:=isCompact_Icc.exists_bound_of_continuousOn Ju
  set M:=max YX 1;have hMp:0<M:=X3 Qf (QM _ _);set g:ℝ→ℝ:=fun x=>v (Real.arccos x/Xc)
  have vA:Q1 g (Icc (-1:ℝ) 1):=Ju.comp (Real.continuous_arccos.div_const Xc).continuousOn fun x _=>
    ⟨QH (Real.arccos_nonneg x) pi_pos.le,(div_le_one pi_pos).mpr (Real.arccos_le_pi x)⟩
  let gcm:C(Icc (-1:ℝ) 1,ℝ):=⟨fun x=>g x.1,vA.domRestrict⟩
  obtain⟨P,hP_cm⟩:=exists_polynomial_near_continuousMap (-1) 1 gcm (ε / M) (div_pos hε hMp)
  have hP:∀ x∈Icc (-1:ℝ) 1,|P.eval x-g x| < ε / M:=fun x hx=>by
   have yH:=(ContinuousMap.norm_lt_iff _ (div_pos hε hMp)).mp hP_cm ⟨x,hx⟩
   change ‖P.eval x-g x‖ < ε / M at yH
   rwa [norm_eq_abs] at yH
  have v0:(∫ u in Q4..1,(v u)^2) =∫ u in Q4..1,v u*(v u-P.eval (cos (Xc*u))):=by
   have:(fun u:ℝ=>v u*(v u-P.eval (cos (Xc*u)))) =
    fun u=>(v u)^2-v u*P.eval (cos (Xc*u)):=by ext u;ring
   have hiA:Q2 (fun u:ℝ=>(v u)^2) Qu 0 1:=Q7 Qd
     ((Qi 2).comp_continuousOn Ju)
   have hiB:Q2
    (fun u:ℝ=>v u*P.eval (cos (Xc*u))) Qu 0 1:=
    Q7 Qd
     (Ju.mul (by fun_prop:Q0 fun u:ℝ=>P.eval (cos (Xc*u))).continuousOn)
   rw[this,QC hiA hiB,v0m P,sub_zero]
  rw[v0]
  calc (∫ u in Q4..1,v u*(v u-P.eval (cos (Xc*u))))
   ≤ ∫ _ in Q4..1,M*(ε / M):=Q9 Qd (Q7 Qd
          (Ju.mul (Ju.sub (by fun_prop))))
         Qa fun u hu=>by
         have hvu:v u=g (cos (Xc*u)):=by
          dsimp only [g]
          rw[Real.arccos_cos (QG pi_pos.le hu.1) (mul_le_of_le_one_right pi_pos.le hu.2),
           mul_div_cancel_left₀ u pi_ne_zero]
         have WA : |P.eval (cos (Xc*u))-v u| < ε / M:=by
          rw[hvu]
          exact hP (cos (Xc*u)) ⟨neg_one_le_cos _,cos_le_one _⟩
         rw[abs_sub_comm] at WA
         have hvM : |v u| ≤ M:=X1 (by simpa[norm_eq_abs] using Zw u hu) (QL _ _)
         calc v u*(v u-P.eval (cos (Xc*u)))
          ≤ |v u*(v u-P.eval (cos (Xc*u)))| := QO _
          _ = |v u| * |v u-P.eval (cos (Xc*u))| := abs_mul _ _
          _≤M*(ε / M):=mul_le_mul hvM WA.le (Qh _) hMp.le
   _ = ε := by simp[mul_div_cancel₀ ε hMp.ne']
 have hv0:∀ u∈Icc (0:ℝ) 1,v u=0:=by
  intro u hu
  by_contra Yb
  have vi:0<(v u)^2:=sq_pos_of_ne_zero Yb;have hcw:=(Ju.pow 2) u hu
  rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds] at hcw
  obtain⟨δ,hδ,Vd⟩:=hcw ((v u)^2/2) (QY vi)
  set a:=max 0 (u-δ/2);set b:=min 1 (u+δ/2)
  have yu:a<b:=by
   simp only [a,b,lt_min_iff,max_lt_iff]
   exact⟨⟨Qf,by linarith[hu.2]⟩,⟨by linarith[hu.1],by linarith⟩⟩
  have hlo:(b-a)*((v u)^2/2)≤∫ x in a..b,(v x)^2:=by
   calc (b-a)*((v u)^2/2)=∫ _ in a..b,(v u)^2/2:=by
         rw[QD,QR]
    _≤∫ x in a..b,(v x)^2:=Q9 yu.le intervalIntegrable_const
      ((Q7 Qd (Ju.pow 2)).mono_set
       (by
        rw[Qy yu.le,Qy Qd]
        exact Icc_subset_Icc (QL _ _) (min_le_left _ _)))
      fun x hx=>by
       have hxI:x∈Icc (0:ℝ) 1:=⟨X1 (QL _ _) hx.1,X1 hx.2 (min_le_left _ _)⟩
       have hd:dist x u<δ:=by
        rw[dist_eq,abs_lt]
        constructor <;> linarith[hx.1,hx.2,QM 0 (u-δ/2),min_le_right 1 (u+δ/2)]
       have yc : |(v x)^2-(v u)^2| < (v u)^2/2:=by
        simpa[dist_eq] using Vd hxI hd
       linarith[(abs_lt.mp yc).1]
  have hj:∀ p q,0≤p→p≤q→q≤1→Q2 (fun x=>(v x)^2) Qu p q:=fun p q hp hpq hq=>
    (Q7 Qd (Ju.pow 2)).mono_set
     (by rw[Qy hpq,Qy Qd];exact Icc_subset_Icc hp hq)
  have ha0:0≤a:=QL _ _;have Vf:b≤1:=min_le_left _ _
  have v0p:(∫ x in a..b,(v x)^2)≤∫ x in Q4..1,(v x)^2:=by
   rw[←Qr (hj 0 a le_rfl ha0 (by linarith))
    (hj a 1 ha0 (by linarith) le_rfl),
    ←Qr (hj a b ha0 yu.le Vf)
     (hj b 1 (by linarith) Vf le_rfl)]
   linarith[intervalIntegral.integral_nonneg (μ:=Qu) ha0 fun x _=>Qg (v x),
    intervalIntegral.integral_nonneg (μ:=Qu) Vf fun x _=>Qg (v x)]
  have:0<(b-a)*((v u)^2/2):=mul_pos (by linarith) (QY vi)
  linarith
 have K7:v3=0:=by
  have h0:=hv0 0 ⟨le_rfl,Qd⟩;dsimp only [v,w] at h0
  rw[show 2*R*0-R = -R by ring,hWL,zero_sub,neg_eq_zero] at h0
  exact h0
 intro s hs
 set u:=(s+R)/(2*R)
 have hu:u∈Icc (0:ℝ) 1:=⟨QH (by linarith[hs.1]) (by positivity),
   (div_le_one (by positivity)).mpr (by linarith[hs.2])⟩
 have h:=hv0 u hu;dsimp only [v,w,u] at h
 have:2*R*((s+R)/(2*R))-R=s:=by have:=hR.ne';field_simp;ring_nf
 rw[this,K7,sub_zero] at h
 exact h
private lemma z1e {R:ℝ}(hR:0<R) {g h:ℝ→ℝ→ℝ} (hg:Q1 (uncurry g) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (hh:Q1 (uncurry h) (Icc (-R) R ×ˢ Icc (0:ℝ) 1)) :
 (∫ s in (-R)..R,∫ t in Q4..1,(g s t-h s t)^2) =(∫ s in (-R)..R,∫ t in Q4..1,(g s t)^2) -
  2*(∫ s in (-R)..R,∫ t in Q4..1,g s t*h s t) +
  (∫ s in (-R)..R,∫ t in Q4..1,(h s t)^2):=by
 have vp : -R≤R:=by linarith
 have c1:Q1 (uncurry (fun s t=>(g s t)^2)) _:=(Qi 2).comp_continuousOn hg
 have c2:Q1 (uncurry (fun s t=>g s t*h s t)) _:=hg.mul hh
 have c3:Q1 (uncurry (fun s t=>(h s t)^2)) _:=(Qi 2).comp_continuousOn hh
 have sl:∀{F:ℝ→ℝ→ℝ},Q1 (uncurry F) (Icc (-R) R ×ˢ Icc (0:ℝ) 1) →
  Q2 (fun s=>∫ t in Q4..1,F s t) volume (-R) R:=fun {F} yY=>
  Q7 vp fun s hs=>by
   have hu:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous yY)
   rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds];intro ε hε
   obtain⟨δ,hδ,hd⟩:=hu (ε / 2) (QY hε)
   refine⟨δ,hδ,fun s' JE hss' => ?_⟩
   have is':Q2 (fun t=>F s' t) Qu 0 1:=Q7 Qd
     (yY.comp (Ql.prodMk Qm) fun t ht=>⟨JE,ht⟩)
   have is0:Q2 (fun t=>F s t) Qu 0 1:=Q7 Qd
     (yY.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   have idiff:Q2 (fun t => |F s' t-F s t|) Qu 0 1:=(is'.sub is0).norm
   rw[dist_eq,←QC is' is0]
   refine X2 (Qs Qd) (X2 (Q9 Qd idiff Qa fun t ht=>
      (hd (s',t) ⟨JE,ht⟩ (s,t) ⟨hs,ht⟩ (by simpa[Prod.dist_eq] using hss')).le) ?_)
   simp[half_lt_self hε]
 have hc:(∫ s in (-R)..R,∫ t in Q4..1,(g s t-h s t)^2) =∫ s in (-R)..R,(((∫ t in Q4..1,(g s t)^2) -
   2*(∫ t in Q4..1,g s t*h s t))+(∫ t in Q4..1,(h s t)^2)):=
  QA fun s hs=>by
   rw[Qy vp] at hs
   have i1:Q2 (fun t=>(g s t)^2) Qu 0 1:=Q7 Qd
     (c1.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   have i2:Q2 (fun t=>g s t*h s t) Qu 0 1:=Q7 Qd
     (c2.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   have i3:Q2 (fun t=>(h s t)^2) Qu 0 1:=Q7 Qd
     (c3.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   rw[show (fun t=>(g s t-h s t)^2)=fun t=>
    ((g s t)^2-2*(g s t*h s t))+(h s t)^2 from funext fun _=>by ring,
    QB (i1.sub (i2.const_mul 2)) i3,
    QC i1 (i2.const_mul 2),Qz]
 rw[hc,QB ((sl c1).sub ((sl c2).const_mul 2)) (sl c3),QC (sl c1) ((sl c2).const_mul 2),Qz]
private lemma z1f {R:ℝ}(hR:0<R) {g:ℝ→ℝ→ℝ} (vA:Q1 (uncurry g) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,1≤p.1) :
 (∑ p∈S,(∫ s in (-R)..R,∫ t in Q4..1,g s t*(z0R R p.1 s*z0U p.2 t))^2) ≤
  ∫ s in (-R)..R,∫ t in Q4..1,(g s t)^2:=by
 have vp : -R≤R:=by linarith
 let Φ:ℕ × ℕ→ℝ→ℝ→ℝ:=fun p s t=>z0R R p.1 s*z0U p.2 t
 let c:ℕ × ℕ→ℝ:=fun p=>∫ s in (-R)..R,∫ t in Q4..1,g s t*Φ p s t
 have yh:∀ p,Q0 (uncurry (Φ p)):=fun p=>by
  refine ((by unfold z0R;fun_prop:Q0 (z0R R p.1)).comp continuous_fst).mul
   ((?_:Q0 (z0U p.2)).comp continuous_snd)
  rcases p with ⟨_,_ | n⟩
  · exact Qj
  · unfold z0U;dsimp only;split_ifs <;> fun_prop
 have Vy:∀ p∈S,∀ q∈S,(∫ s in (-R)..R,∫ t in Q4..1,Φ p s t*Φ q s t)=if p=q then 1 else 0:=by
  intro p hp q hq
  have v0L:∀ s t,Φ p s t*Φ q s t =(z0R R p.1 s*z0R R q.1 s)*(z0U p.2 t*z0U q.2 t):=fun _ _=>by ring
  simp_rw[v0L,Qz,intervalIntegral.integral_mul_const,z19 hR (hS p hp) (hS q hq),z1c p.2 q.2]
  rcases p with ⟨p1,p2⟩;rcases q with ⟨q1,q2⟩
  by_cases h1:p1=q1 <;> by_cases h2:p2=q2 <;> simp[h1,h2]
 let rem:ℝ→ℝ→ℝ:=fun s t=>g s t-∑ p∈S,c p*Φ p s t
 have Jh:0≤∫ s in (-R)..R,∫ t in Q4..1,(rem s t)^2:=Qt vp fun _ _=>Qt Qd fun _ _=>Qg _
 have v45:Q0 (fun x:ℝ × ℝ=>∑ p∈S,c p*Φ p x.1 x.2):=continuous_finsetSum S fun p _=>Qj.mul (yh p)
 have Jm:∀ F:ℝ→ℝ→ℝ,Q1 (uncurry F) (Icc (-R) R ×ˢ Icc (0:ℝ) 1) →
  Q2 (fun s=>∫ t in Q4..1,F s t) volume (-R) R:=by
  intro F hF
  refine Q7 vp fun s hs => ?_
  rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds];intro ε hε
  have y2:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw[Metric.uniformContinuousOn_iff] at y2
  obtain⟨δ,hδ,hdu⟩:=y2 (ε / 2) (QY hε)
  refine⟨δ,hδ,fun s' JE hss' => ?_⟩
  have hi:∀ x∈Icc (-R) R,Q2 (fun t=>F x t) Qu 0 1:=fun x hx=>
   Q7 Qd (hF.comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
  rw[dist_eq,←QC (hi s' JE) (hi s hs)]
  have : |∫ t in Q4..1,(F s' t-F s t)| ≤ ε / 2:=by
   calc |∫ t in Q4..1,(F s' t-F s t)|
    ≤ ∫ t in Q4..1,|F s' t-F s t| := Qs Qd
    _≤∫ _ in Q4..1,(ε / 2):=Q9 Qd
     ((hi s' JE).sub (hi s hs)).abs Qa fun t ht=>
     (hdu (s',t) ⟨JE,ht⟩ (s,t) ⟨hs,ht⟩ (by simpa[Prod.dist_eq] using hss')).le
    _ = ε / 2:=by simp
  linarith
 have JS:∀{ι : Type}(T:Finset ι) (F : ι → ℝ→ℝ→ℝ),
  (∀ i∈T,Q1 (uncurry (F i)) (Icc (-R) R ×ˢ Icc (0:ℝ) 1)) →
  (∫ s in (-R)..R,∫ t in Q4..1,∑ i∈T,F i s t) =∑ i∈T,∫ s in (-R)..R,∫ t in Q4..1,F i s t:=by
  intro ι T F yY
  have hc:(∫ s in (-R)..R,∫ t in Q4..1,∑ i∈T,F i s t) =∫ s in (-R)..R,∑ i∈T,∫ t in Q4..1,F i s t:=
   QA fun s hs=>by
    rw[Qy vp] at hs
    exact Xd fun i hi=>
     Q7 Qd ((yY i hi).comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  rw[hc,Xd fun i hi=>Jm (F i) (yY i hi)]
 have v35:(∫ s in (-R)..R,∫ t in Q4..1,g s t*∑ p∈S,c p*Φ p s t) =∑ p∈S,(c p)^2:=by
  simp_rw[mul_sum]
  have V8:∀ p∈S,Q1 (uncurry (fun s t=>g s t*(c p*Φ p s t)))
   (Icc (-R) R ×ˢ Icc (0:ℝ) 1):=fun p _=>
   vA.mul ((Ql:Q1 (fun _:ℝ × ℝ=>c p) _).mul (yh p).continuousOn)
  refine (JS (ι := ℕ × ℕ) S (fun p s t=>g s t*(c p*Φ p s t)) V8).trans ?_
  refine Q8 rfl fun p _ => ?_
  have:∀ s t,g s t*(c p*Φ p s t)=c p*(g s t*Φ p s t):=fun _ _=>by ring
  simp_rw[this,Qz];dsimp[c];ring
 have v0u:(∫ s in (-R)..R,∫ t in Q4..1,(∑ p∈S,c p*Φ p s t)^2) =∑ p∈S,(c p)^2:=by
  have JV:∀ s t,(∑ p∈S,c p*Φ p s t)^2 =∑ p∈S,∑ q∈S,(c p*c q)*(Φ p s t*Φ q s t):=fun s t=>by
   rw[sq,sum_mul];refine Q8 rfl fun p _ => ?_
   rw[mul_sum];refine Q8 rfl fun q _ => ?_;ring
  simp_rw[JV]
  have v2W:∀ p∈S,Q1 (uncurry
   (fun s t=>∑ q∈S,(c p*c q)*(Φ p s t*Φ q s t)))
   (Icc (-R) R ×ˢ Icc (0:ℝ) 1):=fun p _=>
   (continuous_finsetSum S fun q _=>
    (Qj:Q0 fun _:ℝ × ℝ=>c p*c q).mul ((yh p).mul (yh q))).continuousOn
  rw[JS (ι := ℕ × ℕ) S (fun p s t=>∑ q∈S,(c p*c q)*(Φ p s t*Φ q s t)) v2W]
  refine Q8 rfl fun p hp => ?_
  rw[JS (ι := ℕ × ℕ) S (fun q s t=>(c p*c q)*(Φ p s t*Φ q s t))
   fun q _=>((Qj:Q0 fun _:ℝ × ℝ=>c p*c q).mul ((yh p).mul (yh q))).continuousOn]
  have:∀ q∈S,(∫ s in (-R)..R,∫ t in Q4..1,(c p*c q)*(Φ p s t*Φ q s t)) =
   if p=q then (c p)^2 else 0:=fun q hq=>by
   simp_rw[Qz]
   rw[Vy p hp q hq];split_ifs with h
   · subst h;ring
   · ring
  rw[Q8 rfl this];simp[hp]
 have hrem_eq:(∫ s in (-R)..R,∫ t in Q4..1,(rem s t)^2) =
  (∫ s in (-R)..R,∫ t in Q4..1,(g s t)^2)-∑ p∈S,(c p)^2:=by
  have he:=z1e hR vA (h:=fun s t=>∑ p∈S,c p*Φ p s t) v45.continuousOn
  dsimp only [rem];rw[he,v35,v0u];ring
 linarith
private lemma z1g {R:ℝ}(hR:0<R) (S:Finset (ℕ × ℕ)) (d:ℕ × ℕ→ℝ) (hS:∀ p∈S,1≤p.1) :
 (∫ s in (-R)..R,∫ t in Q4..1,(∑ p∈S,d p*(z0R R p.1 s*z0U p.2 t))^2)=∑ p∈S,(d p)^2 ∧
 (∫ s in (-R)..R,∫ t in Q4..1,(∑ p∈S,z0Q R p.1*d p*(z0S R p.1 s*z0U p.2 t))^2) =
  ∑ p∈S,(z0Q R p.1)^2*(d p)^2:=by
 have Kz:∀ n,Q0 (z0U n):=fun n=>by
  cases n with
  | zero=>exact Qj
  | succ m=>unfold z0U;dsimp only;split_ifs <;> fun_prop
 have Wc:∀(sm:ℕ→ℝ→ℝ) (w:ℕ × ℕ→ℝ),(∀ m,Q0 (sm m)) →
  (∀ v9 va,1≤v9→1≤va→(∫ s in (-R)..R,sm v9 s*sm va s)=if v9=va then 1 else 0) →
  (∫ s in (-R)..R,∫ t in Q4..1,(∑ p∈S,w p*(sm p.1 s*z0U p.2 t))^2) =∑ p∈S,(w p)^2:=by
  intro sm w hsm_c hsm_o
  have JV:∀ s t,(∑ p∈S,w p*(sm p.1 s*z0U p.2 t))^2 =
   ∑ p∈S,∑ q∈S,(w p*w q)*((sm p.1 s*sm q.1 s)*(z0U p.2 t*z0U q.2 t)):=by
   intro s t;rw[sq,sum_mul];refine Q8 rfl fun p _ => ?_
   rw[mul_sum];refine Q8 rfl fun q _ => ?_;ring
  simp_rw[JV]
  have h1:∀ s,(∫ t in Q4..1,∑ p∈S,∑ q∈S,(w p*w q)*((sm p.1 s*sm q.1 s)*(z0U p.2 t*z0U q.2 t))) =
   ∑ p∈S,∑ q∈S,(w p*w q)*(sm p.1 s*sm q.1 s) *(if p.2=q.2 then (1:ℝ) else 0):=fun s=>by
   have hip:∀ p∈S,Q2 (fun t=>∑ q∈S,(w p*w q)*((sm p.1 s*sm q.1 s)*(z0U p.2 t*z0U q.2 t))) Qu 0 1:=
    fun p _=>(continuous_finsetSum S fun q _=>Qj.mul
     (Qj.mul ((Kz p.2).mul (Kz q.2)))).intervalIntegrable 0 1
   rw[Xd hip]
   refine Q8 rfl fun p _ => ?_
   have hiq:∀ q∈S,Q2 (fun t=>
    (w p*w q)*((sm p.1 s*sm q.1 s)*(z0U p.2 t*z0U q.2 t))) Qu 0 1:=
    fun q _=>(Qj.mul (Qj.mul ((Kz p.2).mul (Kz q.2)))).intervalIntegrable 0 1
   rw[Xd hiq]
   refine Q8 rfl fun q _ => ?_
   have V2:(fun t=>(w p*w q)*((sm p.1 s*sm q.1 s)*(z0U p.2 t*z0U q.2 t))) =
    fun t=>((w p*w q)*(sm p.1 s*sm q.1 s))*(z0U p.2 t*z0U q.2 t):=by
    ext t;ring
   rw[V2,Qz,z1c]
  simp_rw[h1]
  have his:∀ p∈S,Q2 (fun s=>∑ q∈S,
   (w p*w q)*(sm p.1 s*sm q.1 s)*(if p.2=q.2 then (1:ℝ) else 0)) volume (-R) R:=
   fun p _=>(continuous_finsetSum S fun q _=>(Qj.mul
    ((hsm_c p.1).mul (hsm_c q.1))).mul Qj).intervalIntegrable _ _
  rw[Xd his]
  refine Q8 rfl fun p hp => ?_
  have hiqs:∀ q∈S,Q2 (fun s=>
   (w p*w q)*(sm p.1 s*sm q.1 s)*(if p.2=q.2 then (1:ℝ) else 0)) volume (-R) R:=
   fun q _=>((Qj.mul ((hsm_c p.1).mul (hsm_c q.1))).mul Qj).intervalIntegrable _ _
  rw[Xd hiqs]
  have h2:∀ q∈S,(∫ s in (-R)..R,(w p*w q)*(sm p.1 s*sm q.1 s) *
   (if p.2=q.2 then (1:ℝ) else 0))=if p=q then (w p)^2 else 0:=fun q hq=>by
   rw[intervalIntegral.integral_mul_const,Qz,hsm_o p.1 q.1 (hS p hp) (hS q hq)]
   rcases p with ⟨p1,p2⟩;rcases q with ⟨q1,q2⟩
   by_cases e1:p1=q1 <;> by_cases e2:p2=q2 <;> simp[e1,e2,sq]
  rw[Q8 rfl h2];simp[hp]
 refine⟨Wc (z0R R) d (fun m=>by unfold z0R;fun_prop)
  fun _ _=>z19 hR,?_⟩
 have h2:=Wc (z0S R) (fun p=>z0Q R p.1*d p) (fun m=>by unfold z0S;fun_prop)
  fun _ _=>z1a hR
 convert h2 using 1
 exact (Q8 rfl fun p _=>by ring).symm
private lemma z1h {g:ℝ→ℝ}(hg:Q5 g) (d:ℕ) : Q5 (iteratedDeriv d g):=contDiff_infty.mpr fun n=>by
  rw[iteratedDeriv_eq_iterate]
  exact (hg.of_le (WithTop.coe_le_coe.mpr le_top :
   (((n+d:ℕ):ℕ∞):WithTop ℕ∞)≤(⊤ : ℕ∞))).iterate_deriv' n d
private lemma z1i {g:ℝ→ℝ}(hg:Q5 g) :
 Q5 (deriv g):=by
 simpa only [iteratedDeriv_one] using z1h hg 1
private lemma z1j(k:ℕ) (B:ℕ→ℝ) (hB:∀ r,0≤B r) (A:ℝ) (_hA:0≤A) : ∃ C≥0,∀(β u:ℝ→ℝ),Q5 β→Q5 u →
  (∀ r≤k,∀ x,|iteratedDeriv r β x| ≤ B r) →
  (∀ j,1≤j→j≤k→∀ t,|iteratedDeriv j u t| ≤ A) →
  ∀ t,|iteratedDeriv k (β∘u) t| ≤ C:=by
 induction k generalizing B with
 | zero=>
  refine⟨B 0,hB 0,fun β u _ _ hβ _ t => ?_⟩
  simpa[iteratedDeriv_zero] using hβ 0 le_rfl (u t)
 | succ k ih=>
  clear ih
  suffices hstr:∀(m:ℕ) (Bm:ℕ→ℝ),(∀ r,0≤Bm r) →∃ Cm≥0,∀ j≤m,∀(β u:ℝ→ℝ),Q5 β→Q5 u →
    (∀ r≤j,∀ x,|iteratedDeriv r β x| ≤ Bm r) →
    (∀ i,1≤ i→i≤j→∀ t,|iteratedDeriv i u t| ≤ A) →
    ∀ t,|iteratedDeriv j (β∘u) t| ≤ Cm by
   obtain⟨Cm,hCm,hm⟩:=hstr (k+1) B hB
   exact⟨Cm,hCm,hm (k+1) le_rfl⟩
  intro m
  induction m with
  | zero=>
   intro Bm hBm
   refine⟨Bm 0,hBm 0,fun j hj β u _ _ hβ _ t => ?_⟩
   obtain rfl:j=0:=Nat.le_zero.mp hj
   simpa[iteratedDeriv_zero] using hβ 0 le_rfl (u t)
  | succ m Z2=>
   intro Bm hBm
   obtain⟨C1,hC1,h1⟩:=Z2 Bm hBm
   obtain⟨C2,hC2,h2⟩:=Z2 (fun r=>Bm (r+1)) (fun r=>hBm (r+1))
   set Cnew:=max C1 ((∑ j∈range (m+1),(Nat.choose m j:ℝ))*C2*A)
   refine⟨Cnew,le_max_of_le_left hC1,fun j hj β u vr y2 hβ hu t => ?_⟩
   rcases Nat.of_le_succ hj with hjm | rfl
   · exact X1 (h1 j hjm β u vr y2 hβ hu t) (QL _ _)
   ·
    have Ww:deriv (β∘u)=fun x=>(deriv β (u x))*deriv u x:=by
     ext x
     exact (((vr.differentiable (by simp)).differentiableAt.hasDerivAt.comp x
      (y2.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
    rw[iteratedDeriv_succ',Ww]
    have hfg:=iteratedDeriv_mul (n:=m) (x:=t)
     (f:=deriv β∘u) (g:=deriv u)
     (((z1i vr).comp y2).contDiffAt.of_le QX)
     ((z1i y2).contDiffAt.of_le QX)
    change |iteratedDeriv m ((deriv β∘u)*deriv u) t| ≤ _
    rw[hfg]
    refine X1 (Finset.abs_sum_le_sum_abs _ _) (X1 ?_ (QM _ _))
    calc (∑ i∈range (m+1),
          |(Nat.choose m i:ℝ)*iteratedDeriv i (deriv β∘u) t *iteratedDeriv (m-i) (deriv u) t|)
     ≤ ∑ i∈range (m+1),(Nat.choose m i:ℝ)*(C2*A):=by
          refine Qv fun i hi => ?_
          have him:i≤m:=Nat.lt_succ_iff.mp (mem_range.mp hi)
          rw[mul_assoc,abs_mul,abs_mul,QP (Nat.cast_nonneg _)]
          refine Qb (mul_le_mul ?_ ?_ (Qh _) hC2) (Nat.cast_nonneg _)
          · exact h2 i him (deriv β) u (z1i vr) y2
             (fun r hr x=>by rw[←iteratedDeriv_succ'];exact hβ (r+1) (by omega) x)
             (fun l hl1 hli x=>hu l hl1 (by omega) x) t
          · rw[←iteratedDeriv_succ']
            exact hu (m-i+1) (by omega) (by omega) t
     _=(∑ i∈range (m+1),(Nat.choose m i:ℝ))*C2*A:=by
      rw[←sum_mul];ring
private lemma z1k(k:ℕ) (B:ℕ→ℝ) (hB:∀ r,0≤B r) (A:ℝ) (hA:0≤A) : ∃ C≥0,∀(β u:ℝ→ℝ),Q5 β→Q5 u →
  (∀ r≤k+1,∀ x,|iteratedDeriv r β x| ≤ B r) →
  (∀ j,1≤j→j≤k→∀ t,|iteratedDeriv j u t| ≤ A) →
  ∀ t,|iteratedDeriv (k+1) (β∘u) t| ≤ B 1 * |iteratedDeriv (k+1) u t| + C:=by
 let v3G:ℕ→ℝ:=fun j=>choose (z1j j (fun r=>B (r+1)) (fun r=>hB (r+1)) A hA)
 have Wb:∀ j,0≤v3G j∧∀(β' u:ℝ→ℝ),Q5 β'→Q5 u →(∀ r≤j,∀ x,|iteratedDeriv r β' x| ≤ B (r+1)) →
  (∀ i,1≤ i→i≤j→∀ t,|iteratedDeriv i u t| ≤ A) →
  ∀ t,|iteratedDeriv j (β'∘u) t| ≤ v3G j:=fun j=>
  choose_spec (z1j j (fun r=>B (r+1)) (fun r=>hB (r+1)) A hA)
 set C:=∑ j∈(range (k+1)).erase 0,(Nat.choose k j:ℝ)*v3G j*A
 have hC:0≤C:=QE fun j _=>QG (QG (Nat.cast_nonneg _) (Wb j).1) hA
 refine⟨C,hC,fun β u vr y2 hβ hu t => ?_⟩
 have Ww:deriv (β∘u)=fun x=>deriv β (u x)*deriv u x:=funext fun x=>
  (((vr.differentiable (by simp)).differentiableAt.hasDerivAt.comp x
   (y2.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
 have hfg:=iteratedDeriv_mul (n:=k) (x:=t) (f:=deriv β∘u) (g:=deriv u)
  (((z1i vr).comp y2).contDiffAt.of_le QX)
  ((z1i y2).contDiffAt.of_le QX)
 rw[iteratedDeriv_succ',Ww]
 change |iteratedDeriv k ((deriv β∘u)*deriv u) t| ≤ _
 rw[hfg,←Finset.add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ k))]
 refine X1 (abs_add_le _ _) (QJ ?_ ?_)
 · simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,
    Function.comp_apply,Nat.sub_zero,←iteratedDeriv_succ',abs_mul]
   exact Qc (by simpa[iteratedDeriv_one] using hβ 1 (by omega) (u t))
    (Qh _)
 · refine X1 (Finset.abs_sum_le_sum_abs _ _) (Qv fun j hj => ?_)
   have hj0:1≤j:=Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
   have hjk:j≤k:=Nat.lt_succ_iff.mp (mem_range.mp (Finset.mem_erase.mp hj).2)
   rw[mul_assoc,abs_mul,abs_mul,QP (Nat.cast_nonneg _),mul_assoc]
   refine Qb (mul_le_mul ?_ ?_ (Qh _) (Wb j).1) (Nat.cast_nonneg _)
   · exact (Wb j).2 (deriv β) u (z1i vr) y2
      (fun r hr x=>by rw[←iteratedDeriv_succ'];exact hβ (r+1) (by omega) x)
      (fun i ye hij x=>hu i ye (by omega) x) t
   · rw[←iteratedDeriv_succ'];exact hu (k-j+1) (by omega) (by omega) t
open MeasureTheory Set Filter Topology BigOperators
private noncomputable def z1l(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=deriv (fun x=>g x t) s
private noncomputable def z1m(g:ℝ→ℝ→ℝ) (s t:ℝ):ℝ:=deriv (fun y=>g s y) t
private noncomputable def dp:ℕ→ℕ→(ℝ→ℝ→ℝ)→ℝ→ℝ→ℝ
 | 0=>fun b=>Nat.rec (fun g=>g) (fun _ ih g=>z1m (ih g)) b
 | a+1=>fun b g=>z1l (dp a b g)
private lemma z1n(g:ℝ→ℝ→ℝ):dp 0 0 g=g:=rfl
private lemma z1o {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 Q6 (uncurry (z1l g)) (Ioo (-R) R ×ˢ univ):=by
 have vH:IsOpen (Ioo (-R) R ×ˢ (univ:Set ℝ)):=isOpen_Ioo.prod isOpen_univ
 have hf:Q6 (fderiv ℝ (uncurry g)) (Ioo (-R) R ×ˢ univ):=
  (hg.fderivWithin vH.uniqueDiffOn (m:=(⊤ : ℕ∞)) (by simp)).congr
   fun p hp=>(fderivWithin_of_isOpen vH hp).symm
 refine (hf.clm_apply (contDiffOn_const (c:=((1,0):ℝ × ℝ)))).congr fun p hp => ?_
 have hd:Xv (uncurry g) p:=(hg.contDiffAt (vH.mem_nhds hp)).differentiableAt (by simp)
 exact (HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.1 hd.hasFDerivAt
  ((Qn p.1).prodMk (Xh p.1 p.2))).deriv
private lemma z1p {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 Q6 (uncurry (z1m g)) (Ioo (-R) R ×ˢ univ):=by
 have vH:IsOpen (Ioo (-R) R ×ˢ (univ:Set ℝ)):=isOpen_Ioo.prod isOpen_univ
 have hf:Q6 (fderiv ℝ (uncurry g)) (Ioo (-R) R ×ˢ univ):=
  (hg.fderivWithin vH.uniqueDiffOn (m:=(⊤ : ℕ∞)) (by simp)).congr
   fun p hp=>(fderivWithin_of_isOpen vH hp).symm
 refine (hf.clm_apply (contDiffOn_const (c:=((0,1):ℝ × ℝ)))).congr fun p hp => ?_
 have hd:Xv (uncurry g) p:=(hg.contDiffAt (vH.mem_nhds hp)).differentiableAt (by simp)
 exact (HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.2 hd.hasFDerivAt
  ((Xh p.2 p.1).prodMk (Qn p.2))).deriv
private lemma z1q {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 ∀ a b:ℕ,Q6 (uncurry (dp a b g)) (Ioo (-R) R ×ˢ univ)
 | 0,0=>hg
 | 0,b+1=>z1p (z1q hg 0 b)
 | a+1,b=>z1o (z1q hg a b)
private lemma z1r {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ))
 {s:ℝ}(hs:s∈Ioo (-R) R) (t:ℝ) :
 z1l (z1m g) s t=z1m (z1l g) s t:=by
 have vH:IsOpen (Ioo (-R) R ×ˢ (univ:Set ℝ)):=isOpen_Ioo.prod isOpen_univ
 have hca:ContDiffAt ℝ (⊤ : ℕ∞) (uncurry g) (s,t):=hg.contDiffAt (vH.mem_nhds ⟨hs,trivial⟩)
 have hfg:∀ᶠ p:ℝ × ℝ in 𝓝 (s,t),z1l g p.1 p.2=(fderiv ℝ (uncurry g) p) (1,0) ∧
  z1m g p.1 p.2=(fderiv ℝ (uncurry g) p) (0,1):=by
  filter_upwards[vH.mem_nhds ⟨hs,trivial⟩] with p hp
  have hd:Xv (uncurry g) p:=(hg.contDiffAt (vH.mem_nhds hp)).differentiableAt (by simp)
  have h1:Q3 (fun x=>g x p.2) ((fderiv ℝ (uncurry g) p) (1,0)) p.1:=
   HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.1 hd.hasFDerivAt ((Qn p.1).prodMk (Xh p.1 p.2))
  have h2:Q3 (fun y=>g p.1 y) ((fderiv ℝ (uncurry g) p) (0,1)) p.2:=
   HasFDerivAt.comp_hasDerivAt (l:=uncurry g) p.2 hd.hasFDerivAt ((Xh p.2 p.1).prodMk (Qn p.2))
  exact⟨h1.deriv,h2.deriv⟩
 have Vr:Xv (fderiv ℝ (uncurry g)) (s,t):=
  (hca.fderiv_right (m:=(1:ℕ∞)) QX).differentiableAt one_ne_zero
 have JB:Q3 (fun x=>z1m g x t)
  ((fderiv ℝ (fderiv ℝ (uncurry g)) (s,t) (1,0)) (0,1)) s:=by
  have h0:Q3 (fun x=>(fderiv ℝ (uncurry g) (x,t)) (0,1))
   ((fderiv ℝ (fderiv ℝ (uncurry g)) (s,t) (1,0)) (0,1)) s:=by
   have hc:=Vr.hasFDerivAt.comp_hasDerivAt s
    ((Qn s).prodMk (Xh s t))
   exact (ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hc
  refine h0.congr_of_eventuallyEq ?_
  have hc:Q0 (fun x:ℝ=>(x,t)):=by fun_prop
  filter_upwards[hc.continuousAt.preimage_mem_nhds hfg] with x hx
  exact hx.2
 have Yz:Q3 (fun y=>z1l g s y)
  ((fderiv ℝ (fderiv ℝ (uncurry g)) (s,t) (0,1)) (1,0)) t:=by
  have h0:Q3 (fun y=>(fderiv ℝ (uncurry g) (s,y)) (1,0))
   ((fderiv ℝ (fderiv ℝ (uncurry g)) (s,t) (0,1)) (1,0)) t:=by
   have hc:=Vr.hasFDerivAt.comp_hasDerivAt t
    ((Xh t s).prodMk (Qn t))
   exact (ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc
  refine h0.congr_of_eventuallyEq ?_
  have hc:Q0 (fun y:ℝ=>(s,y)):=by fun_prop
  filter_upwards[hc.continuousAt.preimage_mem_nhds hfg] with y hy
  exact hy.1
 rw[z1l,JB.deriv,z1m,Yz.deriv]
 exact hca.isSymmSndFDerivAt
  ((by simp:minSmoothness ℝ 2≤(2:WithTop ℕ∞)).trans QX)
  (1,0) (0,1)
private lemma z1s {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t:ℝ,dp a (b+1) g s t=z1m (dp a b g) s t
 | 0,_,_,_,_=>rfl
 | a+1,b,s,hs,t=>by
  have vH:IsOpen (Ioo (-R) R):=isOpen_Ioo
  have heq:(fun x=>dp a (b+1) g x t) =ᶠ[𝓝 s] (fun x=>z1m (dp a b g) x t):=by
   filter_upwards[vH.mem_nhds hs] with x hx
   exact z1s hg a b hx t
  calc dp (a+1) (b+1) g s t=deriv (fun x=>dp a (b+1) g x t) s:=rfl
   _=deriv (fun x=>z1m (dp a b g) x t) s:=EventuallyEq.deriv_eq heq
   _=z1l (z1m (dp a b g)) s t:=rfl
   _=z1m (z1l (dp a b g)) s t:=z1r (z1q hg a b) hs t
   _=z1m (dp (a+1) b g) s t:=rfl
private lemma z1t {g:ℝ→ℝ→ℝ}(vj:∀ s t,g s (t+1)=g s t) : ∀ a b s t,dp a b g s (t+1)=dp a b g s t
 | 0,0,s,t=>vj s t
 | 0,b+1,s,t=>by
  have ih:(fun y=>dp 0 b g s (y+1))=(fun y=>dp 0 b g s y):=funext (z1t vj 0 b s)
  calc z1m (dp 0 b g) s (t+1)=deriv (fun y=>dp 0 b g s (y+1)) t:=
        (deriv_comp_add_const (fun y=>dp 0 b g s y) 1 t).symm
   _=z1m (dp 0 b g) s t:=by rw[ih];rfl
 | a+1,b,s,t=>by
  simp only [dp,z1l,z1t vj a b _ t]
private lemma z1u {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ))
 (a b:ℕ) {s:ℝ}(hs:s∈Ioo (-R) R) (t:ℝ) :
 Q3 (fun x=>dp a b g x t) (dp (a+1) b g s t) s:=by
 have vH:IsOpen (Ioo (-R) R ×ˢ (univ:Set ℝ)):=isOpen_Ioo.prod isOpen_univ
 have hd:Xv (uncurry (dp a b g)) (s,t):=
  ((z1q hg a b).contDiffAt (vH.mem_nhds ⟨hs,trivial⟩)).differentiableAt (by simp)
 exact (hd.comp s (differentiableAt_id.prodMk (differentiableAt_const t))).hasDerivAt
private lemma z1v {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ))
 (a b:ℕ) {s:ℝ}(hs:s∈Ioo (-R) R) (t:ℝ) :
 Q3 (fun y=>dp a b g s y) (dp a (b+1) g s t) t:=by
 rw[z1s hg a b hs t]
 have vH:IsOpen (Ioo (-R) R ×ˢ (univ:Set ℝ)):=isOpen_Ioo.prod isOpen_univ
 have hd:Xv (uncurry (dp a b g)) (s,t):=
  ((z1q hg a b).contDiffAt (vH.mem_nhds ⟨hs,trivial⟩)).differentiableAt (by simp)
 exact (hd.comp t ((differentiableAt_const s).prodMk differentiableAt_id)).hasDerivAt
private lemma z1w {R:ℝ} {u v:ℝ→ℝ→ℝ} (hu:Q6 (uncurry u) (Ioo (-R) R ×ˢ univ))
 (hv:Q6 (uncurry v) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t:ℝ,dp a b (fun x y=>u x y*v x y) s t =
   ∑ i∈range (a+1),∑ j∈range (b+1),(Nat.choose a i:ℝ)*(Nat.choose b j:ℝ) *
     dp i j u s t*dp (a-i) (b-j) v s t
 | 0,0,s,_,t=>by simp[dp]
 | 0,b+1,s,hs,t=>by
  have hd:Q3 (fun y=>∑ j∈range (b+1),(Nat.choose b j:ℝ)*dp 0 j u s y*dp 0 (b-j) v s y)
   (∑ j∈range (b+1),((Nat.choose b j:ℝ)*dp 0 (j+1) u s t*dp 0 (b-j) v s t +
     (Nat.choose b j:ℝ)*dp 0 j u s t*dp 0 (b-j+1) v s t)) t:=by
   exact HasDerivAt.fun_sum fun j _=>
    (((((z1v hu 0 j hs t).congr_deriv (by rw[Nat.add_comm]))).const_mul
     (Nat.choose b j:ℝ)).mul
     ((z1v hv 0 (b-j) hs t).congr_deriv (by rw[Nat.add_comm]))).congr_deriv
     (by ring)
  have heq:(fun y=>dp 0 b (fun x z=>u x z*v x z) s y) =fun y=>∑ j∈range (b+1),
    (Nat.choose b j:ℝ)*dp 0 j u s y*dp 0 (b-j) v s y:=by
   ext y;simpa using z1w hu hv 0 b hs y
  change deriv (fun y=>dp 0 b (fun x z=>u x z*v x z) s y) t=_
  rw[heq,hd.deriv,Finset.sum_range_one]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  rw[Xj]
  have h1:∑ j∈range (b+1),(Nat.choose b j:ℝ)*dp 0 (j+1) u s t*dp 0 (b-j) v s t =∑ j∈range (b+2),
    (if j=0 then 0 else (Nat.choose b (j-1):ℝ)) *dp 0 j u s t*dp 0 (b+1-j) v s t:=by
   symm
   rw[Finset.sum_range_succ',if_pos rfl,zero_mul,zero_mul,add_zero]
   refine Q8 rfl fun j _=>by
    rw[if_neg (Nat.succ_ne_zero j),Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub]
  have h2:∑ j∈range (b+1),(Nat.choose b j:ℝ)*dp 0 j u s t*dp 0 (b-j+1) v s t =∑ j∈range (b+2),
    (Nat.choose b j:ℝ)*dp 0 j u s t*dp 0 (b+1-j) v s t:=by
   symm
   rw[sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
   simp only [Nat.cast_zero,zero_mul,add_zero]
   symm
   refine Q8 rfl fun j hj => ?_
   have hjb:j≤b:=Nat.lt_succ_iff.mp (mem_range.mp hj);rw[show b+1-j=b-j+1 by omega]
  rw[h1,h2,←Xj]
  refine Q8 rfl fun j _ => ?_
  rcases j with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel,
     Nat.choose_succ_succ,Nat.cast_add];ring
 | a+1,b,s,hs,t=>by
  have hd:Q3 (fun x=>∑ i∈range (a+1),∑ j∈range (b+1),
   (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp i j u x t*dp (a-i) (b-j) v x t)
   (∑ i∈range (a+1),∑ j∈range (b+1),
    ((Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp (i+1) j u s t*dp (a-i) (b-j) v s t +
     (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp i j u s t*dp (a-i+1) (b-j) v s t)) s:=by
   exact HasDerivAt.fun_sum fun i _=>HasDerivAt.fun_sum fun j _=>
    (((((z1u hu i j hs t).congr_deriv (by rw[Nat.add_comm]))).const_mul
     ((Nat.choose a i:ℝ)*(Nat.choose b j:ℝ))).mul
     ((z1u hv (a-i) (b-j) hs t).congr_deriv (by rw[Nat.add_comm]))).congr_deriv
     (by ring)
  have vT:(fun x=>dp a b (fun z y=>u z y*v z y) x t) =ᶠ[𝓝 s]
   fun x=>∑ i∈range (a+1),∑ j∈range (b+1),
    (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp i j u x t*dp (a-i) (b-j) v x t:=by
   filter_upwards[isOpen_Ioo.mem_nhds hs] with x hx
   exact z1w hu hv a b hx t
  change deriv (fun x=>dp a b (fun z y=>u z y*v z y) x t) s=_
  rw[vT.deriv_eq,hd.deriv]
  simp_rw[Xj]
  have h1:∑ i∈range (a+1),∑ j∈range (b+1),
   (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp (i+1) j u s t*dp (a-i) (b-j) v s t =
   ∑ i∈range (a+2),∑ j∈range (b+1),(if i=0 then 0 else (Nat.choose a (i-1):ℝ))*(Nat.choose b j:ℝ) *
     dp i j u s t*dp (a+1-i) (b-j) v s t:=by
   symm
   rw[Finset.sum_range_succ',if_pos rfl]
   simp only [zero_mul,sum_const_zero,add_zero]
   refine Q8 rfl fun i _=>Q8 rfl fun j _=>by
    rw[if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,Nat.succ_sub_succ_eq_sub]
  have h2:∑ i∈range (a+1),∑ j∈range (b+1),
   (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp i j u s t*dp (a-i+1) (b-j) v s t =
   ∑ i∈range (a+2),∑ j∈range (b+1),
    (Nat.choose a i:ℝ)*(Nat.choose b j:ℝ)*dp i j u s t*dp (a+1-i) (b-j) v s t:=by
   symm
   rw[sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
   simp only [Nat.cast_zero,zero_mul,sum_const_zero,add_zero]
   symm
   refine Q8 rfl fun i hi=>Q8 rfl fun j _ => ?_
   have hia:i≤a:=Nat.lt_succ_iff.mp (mem_range.mp hi);rw[show a+1-i=a-i+1 by omega]
  rw[h1,h2,←Xj]
  refine Q8 rfl fun i _ => ?_
  rw[←Xj]
  refine Q8 rfl fun j _ => ?_
  rcases i with _ | i
  · simp
  · simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel,
     Nat.choose_succ_succ,Nat.cast_add];ring
private noncomputable def z1x(g:ℝ→ℝ→ℝ) (s₀ r:ℝ):ℝ:=∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(g s t)^2
private lemma z1y(s₀:ℝ) {r₁ r₂:ℝ}(h1:0<r₁) (Yg:r₁<r₂) : ∃ χ:ℝ→ℝ,Q5 χ ∧(∀ s,0≤χ s∧χ s≤1) ∧
  (∀ s∈Icc (s₀-r₁) (s₀+r₁),χ s=1) ∧
  (∀ s,r₁+3*(r₂-r₁)/4 ≤ |s-s₀| → χ s=0) ∧
  ∃ A>0,(∀ s,|deriv χ s| ≤ A)∧(∀ s,|iteratedDeriv 2 χ s| ≤ A):=by
 set δ:=(r₂-r₁)/2;have hδ:0<δ:=by positivity
 set τ:=Real.smoothTransition;set φ:ℝ→ℝ:=fun u=>τ ((r₁+3*δ/2+u)/(δ/2))*τ ((r₁+3*δ/2-u)/(δ/2))
 have y3:Q5 φ:=(Real.smoothTransition.contDiff.comp ((QT.add QU).div_const _)).mul
   (Real.smoothTransition.contDiff.comp ((QT.sub QU).div_const _))
 have ZJ:∀ u,r₁+3*δ/2 ≤ |u| → φ u=0:=fun u hu=>by
  rcases le_abs.mp hu with h | h
  · have hz:τ ((r₁+3*δ/2-u)/(δ/2))=0:=Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    dsimp only [φ];rw[hz,mul_zero]
  · have hz:τ ((r₁+3*δ/2+u)/(δ/2))=0:=Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    dsimp only [φ];rw[hz,zero_mul]
 obtain⟨B1,hB1⟩:=isCompact_Icc.exists_bound_of_continuousOn
  (s:=Icc (-r₂) r₂) ((y3.continuous_deriv (by simp)).continuousOn)
 obtain⟨B2,hB2⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-r₂) r₂)
   ((y3.continuous_iteratedDeriv 2 QX).continuousOn)
 set A:=max 1 (max B1 B2)
 refine⟨fun s=>φ (s-s₀),y3.comp (QU.sub QT),
  fun s=>⟨QG (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)⟩,
  fun s hs => ?_,fun s hs=>ZJ (s-s₀) (by simp only [δ];linarith),
  A,X3 Qf (QL _ _),fun s => ?_,fun s => ?_⟩
 · have Kg:1≤(r₁+3*δ/2+(s-s₀))/(δ/2):=(one_le_div (by positivity)).mpr (by linarith[hs.1])
   have h2':1≤(r₁+3*δ/2-(s-s₀))/(δ/2):=(one_le_div (by positivity)).mpr (by linarith[hs.2])
   have e1:τ ((r₁+3*δ/2+(s-s₀))/(δ/2))=1:=Real.smoothTransition.one_of_one_le Kg
   have e2:τ ((r₁+3*δ/2-(s-s₀))/(δ/2))=1:=Real.smoothTransition.one_of_one_le h2'
   dsimp only [φ];rw[e1,e2,mul_one]
 · rw[deriv_comp_sub_const]
   by_cases hu:s-s₀∈Icc (-r₂) r₂
   · exact X1 (by simpa[norm_eq_abs] using hB1 (s-s₀) hu)
      (X1 (QL _ _) (QM _ _))
   · have Z0:r₁+3*δ/2 < |s-s₀| := by
      rw[mem_Icc,not_and_or] at hu
      rcases hu with h | h
      · rw[abs_of_neg (by linarith)];simp only [δ];linarith
      · rw[QQ (by linarith)];simp only [δ];linarith
     have vT:φ =ᶠ[𝓝 (s-s₀)] fun _=>(0:ℝ):=by
      filter_upwards[(isOpen_lt Qj continuous_abs).mem_nhds Z0] with u hu'
      exact ZJ u hu'.le
     rw[vT.deriv_eq,deriv_const,abs_zero]
     exact X1 Qd (QL _ _)
 · have v3E:iteratedDeriv 2 (fun x=>φ (x-s₀)) s=iteratedDeriv 2 φ (s-s₀):=by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    have h1:deriv (fun x=>φ (x-s₀))=fun y=>deriv φ (y-s₀):=
     funext fun y=>deriv_comp_sub_const φ s₀ y
    rw[h1,deriv_comp_sub_const (deriv φ) s₀ s]
   rw[v3E]
   by_cases hu:s-s₀∈Icc (-r₂) r₂
   · exact X1 (by simpa[norm_eq_abs] using hB2 (s-s₀) hu)
      (X1 (QM _ _) (QM _ _))
   · have Z0:r₁+3*δ/2 < |s-s₀| := by
      rw[mem_Icc,not_and_or] at hu
      rcases hu with h | h
      · rw[abs_of_neg (by linarith)];simp only [δ];linarith
      · rw[QQ (by linarith)];simp only [δ];linarith
     have vT:φ =ᶠ[𝓝 (s-s₀)] fun _=>(0:ℝ):=by
      filter_upwards[(isOpen_lt Qj continuous_abs).mem_nhds Z0] with u hu'
      exact ZJ u hu'.le
     rw[vT.iteratedDeriv_eq 2,iteratedDeriv_const,if_neg (by norm_num),abs_zero]
     exact X1 Qd (QL _ _)
private lemma z1z {r₁ r₂:ℝ}(h1:0<r₁) (Yg:r₁<r₂) : ∃(φ:ℝ→ℝ) (A:ℝ),Q5 φ∧0<A ∧(∀ u,0≤φ u∧φ u≤1) ∧
  (∀ u∈Icc (-r₁) r₁,φ u=1) ∧
  (∀ u,(r₁+3*r₂)/4 ≤ |u| → φ u=0) ∧
  (∀ u,|deriv φ u| ≤ A)∧(∀ u,|iteratedDeriv 2 φ u| ≤ A):=by
 obtain⟨χ,yU,hχb,v0i,hχ0,A,hA,JX,YL⟩:=z1y 0 h1 Yg
 refine⟨χ,A,yU,hA,hχb,fun u hu=>v0i u (by simpa using hu),
  fun u hu=>hχ0 u (by rw[sub_zero];linarith),JX,YL⟩
private lemma z1A(g:ℝ→ℝ→ℝ) (s₀:ℝ) {r:ℝ}(hr:0≤r):0≤z1x g s₀ r:=Qt (by linarith) fun _ _=>
  Qt Qd fun _ _=>Qg _
private lemma z1B {R:ℝ} {g:ℝ→ℝ→ℝ} (vA:Q1 (uncurry g) (Ioo (-R) R ×ˢ univ))
 {s₀ r₁ r₂:ℝ}(h1:0≤r₁) (Yg:r₁≤r₂) (v0:Icc (s₀-r₂) (s₀+r₂)⊆Ioo (-R) R) :
 z1x g s₀ r₁≤z1x g s₀ r₂:=by
 have hc:Q1 (uncurry g) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=vA.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have hJ:∀ a b,s₀-r₂≤a→a≤b→b≤s₀+r₂ →Q2 (fun s=>∫ t in Q4..1,(g s t)^2) Qu a b:=by
  intro a b ha yu hb
  refine Q7 yu ?_
  have hc':Q1 (fun p:ℝ × ℝ=>(g p.1 p.2)^2) (Icc a b ×ˢ Icc (0:ℝ) 1):=
   (hc.pow 2).mono fun p hp=>⟨⟨X1 ha hp.1.1,X1 hp.1.2 hb⟩,hp.2⟩
  intro s hs
  rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have y2:=(isCompact_Icc.prod isCompact_Icc :
   IsCompact (Icc a b ×ˢ Icc (0:ℝ) 1)).uniformContinuousOn_of_continuous hc'
  rw[Metric.uniformContinuousOn_iff] at y2
  obtain⟨δ,hδ,hdu⟩:=y2 (ε / 2) (QY hε)
  refine⟨δ,hδ,fun s' JE hss' => ?_⟩
  have hi:∀ x∈Icc a b,Q2 (fun t=>(g x t)^2) Qu 0 1:=fun x hx=>
   Q7 Qd (hc'.comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
  rw[dist_eq,←QC (hi s' JE) (hi s hs)]
  have vd : |∫ t in Q4..1,((g s' t)^2-(g s t)^2)| ≤ ε / 2:=by
   calc |∫ t in Q4..1,((g s' t)^2-(g s t)^2)|
    ≤ ∫ t in Q4..1,|(g s' t)^2-(g s t)^2| :=Qs Qd
    _≤∫ _ in Q4..1,(ε / 2):=Q9 Qd
      ((hi s' JE).sub (hi s hs)).abs Qa fun t ht=>
      (hdu (s',t) ⟨JE,ht⟩ (s,t) ⟨hs,ht⟩ (by simpa[Prod.dist_eq] using hss')).le
    _ = ε / 2:=by simp
  linarith
 have Jh:∀ a b,a≤b→0≤∫ s in a..b,∫ t in Q4..1,(g s t)^2:=fun a b yu=>
  Qt yu fun _ _=>Qt Qd fun _ _=>Qg _
 unfold z1x
 rw[←Qr
  (hJ (s₀-r₂) (s₀-r₁) le_rfl (by linarith) (by linarith))
  (hJ (s₀-r₁) (s₀+r₂) (by linarith) (by linarith) le_rfl),
  ←Qr
   (hJ (s₀-r₁) (s₀+r₁) (by linarith) (by linarith) (by linarith))
   (hJ (s₀+r₁) (s₀+r₂) (by linarith) (by linarith) le_rfl)]
 linarith[Jh (s₀-r₂) (s₀-r₁) (by linarith),Jh (s₀+r₁) (s₀+r₂) (by linarith)]
private lemma z1C {F:ℝ→ℝ→ℝ} {a b:ℝ} (yY:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 Q1 (fun s=>∫ t in Q4..1,F s t) (Icc a b):=by
 intro s hs
 rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
 intro ε hε
 have y2:=(isCompact_Icc.prod isCompact_Icc :
  IsCompact (Icc a b ×ˢ Icc (0:ℝ) 1)).uniformContinuousOn_of_continuous yY
 rw[Metric.uniformContinuousOn_iff] at y2
 obtain⟨δ,hδ,hdu⟩:=y2 (ε / 2) (QY hε)
 refine⟨δ,hδ,fun s' JE hss' => ?_⟩
 have hi:∀ x∈Icc a b,Q2 (fun t=>F x t) Qu 0 1:=fun x hx=>
  Q7 Qd (yY.comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
 rw[dist_eq,←QC (hi s' JE) (hi s hs)]
 have vd : |∫ t in Q4..1,(F s' t-F s t)| ≤ ε / 2:=by
  calc |∫ t in Q4..1,(F s' t-F s t)|
   ≤ ∫ t in Q4..1,|F s' t-F s t| :=Qs Qd
   _≤∫ _ in Q4..1,(ε / 2):=Q9 Qd
     ((hi s' JE).sub (hi s hs)).abs Qa fun t ht=>
     (hdu (s',t) ⟨JE,ht⟩ (s,t) ⟨hs,ht⟩ (by simpa[Prod.dist_eq] using hss')).le
   _ = ε / 2:=by simp
 linarith
private lemma z1D {F:ℝ→ℝ→ℝ} {a b:ℝ}(yu:a≤b) (yY:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 (∫ s in a..b,∫ t in Q4..1,F s t)=∫ t in Q4..1,∫ s in a..b,F s t:=by
 simp_rw[integral_of_le yu,integral_of_le Qd]
 have hint:IntegrableOn (uncurry F) (Ioc a b ×ˢ Ioc (0:ℝ) 1)
  (volume.prod Qu):=
  (yY.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 rw[IntegrableOn,←Measure.prod_restrict] at hint
 exact MeasureTheory.integral_integral_swap hint
private lemma z1E {F:ℝ→ℝ→ℝ} {a b s:ℝ}(hs:s∈Icc a b) (hF:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 Q2 (fun t=>F s t) Qu 0 1:=
 Q7 Qd (hF.comp (Ql.prodMk Qm) fun _ ht=>⟨hs,ht⟩)
private lemma z1F {F:ℝ→ℝ→ℝ} {a b:ℝ}(yu:a≤b) (hF:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 Q2 (fun s=>∫ t in Q4..1,F s t) Qu a b:=
 Q7 yu (z1C hF)
private lemma z1G {F G:ℝ→ℝ→ℝ} {a b:ℝ}(yu:a≤b) (hF:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1))
 (hG:Q1 (uncurry G) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 (∫ s in a..b,∫ t in Q4..1,(F s t+G s t)) =
  (∫ s in a..b,∫ t in Q4..1,F s t)+(∫ s in a..b,∫ t in Q4..1,G s t):=by
 have hc:∀ s∈uIcc a b,(∫ t in Q4..1,(F s t+G s t)) =
  (∫ t in Q4..1,F s t)+(∫ t in Q4..1,G s t):=fun s hs=>by
  rw[Qy yu] at hs
  exact QB (z1E hs hF) (z1E hs hG)
 rw[QA hc,QB (z1F yu hF) (z1F yu hG)]
private lemma z1H {F G:ℝ→ℝ→ℝ} {a b:ℝ}(yu:a≤b) (hF:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1))
 (hG:Q1 (uncurry G) (Icc a b ×ˢ Icc (0:ℝ) 1))
 (vd:∀ s∈Icc a b,∀ t∈Icc (0:ℝ) 1,F s t≤G s t) :
 (∫ s in a..b,∫ t in Q4..1,F s t)≤∫ s in a..b,∫ t in Q4..1,G s t:=
 Q9 yu (z1F yu hF) (z1F yu hG) fun s hs=>Q9 Qd (z1E hs hF) (z1E hs hG) (vd s hs)
private lemma z1I {R s₀ r₂:ℝ} {g:ℝ→ℝ→ℝ} {χ χ':ℝ→ℝ}
 (yN:s₀-r₂≤s₀+r₂) (yU:Continuous χ) (Kh:Continuous χ')
 (v1G:∀ s,Q3 χ (χ' s) s) (JC:χ (s₀-r₂)=0∧χ (s₀+r₂)=0)
 (hg:ContDiffOn ℝ (⊤ : ℕ∞) (uncurry g) (Ioo (-R) R ×ˢ univ))
 (vj:∀ s t,g s (t+1)=g s t) (v0:Icc (s₀-r₂) (s₀+r₂)⊆Ioo (-R) R) :
 ((∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,χ s^2*(dp 1 0 g s t)^2) +
  (∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,2*χ s*χ' s*g s t*dp 1 0 g s t) =
  (∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,-(χ s^2*g s t*dp 2 0 g s t))) ∧
 ((∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,χ s^2*(dp 0 1 g s t)^2) =
  (∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,-(χ s^2*g s t*dp 0 2 g s t))):=by
 have vx:∀ a b,ContinuousOn (uncurry (dp a b g))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q hg a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have v11:ContinuousOn (uncurry fun s t=>χ s^2*(dp 1 0 g s t)^2) _:=
  ((yU.comp continuous_fst).pow 2).continuousOn.mul ((continuous_pow 2).comp_continuousOn (vx 1 0))
 have v14:ContinuousOn (uncurry fun s t=>2*χ s*χ' s*g s t*dp 1 0 g s t) _:=
  (((Qj.mul (yU.comp continuous_fst)).mul
   (Kh.comp continuous_fst)).continuousOn.mul (vx 0 0)).mul (vx 1 0)
 have WT:ContinuousOn (uncurry fun s t=>
  χ s^2*(dp 1 0 g s t)^2+2*χ s*χ' s*g s t*dp 1 0 g s t) _:=v11.add v14
 have Y4:ContinuousOn (uncurry fun s t => -(χ s^2*g s t*dp 2 0 g s t)) _:=
  ((((yU.comp continuous_fst).pow 2).continuousOn.mul (vx 0 0)).mul (vx 2 0)).neg
 have v3k:ContinuousOn (uncurry fun s t=>χ s^2*(dp 0 1 g s t)^2) _:=
  ((yU.comp continuous_fst).pow 2).continuousOn.mul ((continuous_pow 2).comp_continuousOn (vx 0 1))
 have YQ:ContinuousOn (uncurry fun s t => -(χ s^2*g s t*dp 0 2 g s t)) _:=
  ((((yU.comp continuous_fst).pow 2).continuousOn.mul (vx 0 0)).mul (vx 0 2)).neg
 refine⟨?_,QA fun s hs => ?_⟩
 · rw[←z1G yN v11 v14,z1D yN WT,z1D yN Y4]
   refine QA fun t ht => ?_
   rw[Qy Qd] at ht
   have ye:IntervalIntegrable (fun s=>χ s^2*(dp 1 0 g s t)^2 +
    2*χ s*χ' s*g s t*dp 1 0 g s t) volume (s₀-r₂) (s₀+r₂):=
    ContinuousOn.intervalIntegrable_of_Icc yN
     (WT.comp (continuousOn_id.prodMk continuousOn_const) fun s hs=>⟨hs,ht⟩)
   have yr:IntervalIntegrable (fun s => -(χ s^2*g s t*dp 2 0 g s t))
    volume (s₀-r₂) (s₀+r₂):=
    ContinuousOn.intervalIntegrable_of_Icc yN
     (Y4.comp (continuousOn_id.prodMk continuousOn_const) fun s hs=>⟨hs,ht⟩)
   have hi:=integral_eq_sub_of_hasDerivAt
    (f:=fun s=>χ s^2*g s t*dp 1 0 g s t)
    (f':=fun s=>(χ s^2*(dp 1 0 g s t)^2+2*χ s*χ' s*g s t*dp 1 0 g s t) -
     -(χ s^2*g s t*dp 2 0 g s t))
    (fun s hs=>by
     rw[Qy yN] at hs
     have Kg:Q3 (fun x=>χ x^2) (2*χ s*χ' s) s:=((v1G s).pow 2).congr_deriv (by ring)
     have hg0:Q3 (fun x=>g x t) (dp 1 0 g s t) s:=z1u hg 0 0 (v0 hs) t
     have hg1:Q3 (fun x=>dp 1 0 g x t) (dp 2 0 g s t) s:=z1u hg 1 0 (v0 hs) t
     exact ((Kg.mul hg0).mul hg1).congr_deriv (by
      change ((2*χ s*χ' s)*g s t+χ s^2*dp 1 0 g s t)*dp 1 0 g s t +
       χ s^2*g s t*dp 2 0 g s t=_;ring))
    (ye.sub yr)
   rw[JC.1,JC.2] at hi;simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sub_zero,QC ye yr] at hi
   linarith
 · rw[Qy yN] at hs
   have ye:IntervalIntegrable (fun t=>χ s^2*(dp 0 1 g s t)^2) volume 0 1:=z1E hs v3k
   have yr:IntervalIntegrable (fun t => -(χ s^2*g s t*dp 0 2 g s t)) volume 0 1:=z1E hs YQ
   have hi:=integral_eq_sub_of_hasDerivAt
    (f:=fun t=>χ s^2*g s t*dp 0 1 g s t)
    (f':=fun t=>χ s^2*(dp 0 1 g s t)^2 - -(χ s^2*g s t*dp 0 2 g s t))
    (fun t _=>(((z1v hg 0 0 (v0 hs) t).const_mul (χ s^2)).mul
     (z1v hg 0 1 (v0 hs) t)).congr_deriv (by
      change (χ s^2*dp 0 1 g s t)*dp 0 1 g s t+χ s^2*g s t*dp 0 2 g s t=_;ring))
    (ye.sub yr)
   have a:=vj s 0;have b:=z1t vj 0 1 s 0;rw[zero_add] at a b;rw[a,b,sub_self,QC ye yr] at hi
   linarith
private lemma z1J {r₁ r₂:ℝ}(h1:0<r₁) (Yg:r₁<r₂) : ∃ C>0,∀{R:ℝ} {g:ℝ→ℝ→ℝ} {s₀:ℝ},
  ContDiffOn ℝ (⊤ : ℕ∞) (uncurry g) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,g s (t+1)=g s t) →
  Icc (s₀-r₂) (s₀+r₂)⊆Ioo (-R) R →
  z1x (dp 1 0 g) s₀ r₁+z1x (dp 0 1 g) s₀ r₁ ≤
   C*(z1x g s₀ r₂+z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂):=by
 obtain⟨φ,A,y3,hA,hφb,hφ1,ZJ,hφd1,_⟩:=z1z h1 Yg
 refine⟨16*A^2+2,by positivity,fun {R g s₀} hg vj v0 => ?_⟩
 set χ:ℝ→ℝ:=fun s=>φ (s-s₀)
 set χ':ℝ→ℝ:=fun s=>deriv φ (s-s₀)
 have v1G:∀ s,Q3 χ (χ' s) s:=fun s=>
  ((y3.differentiable (by simp)).differentiableAt.hasDerivAt.comp s
   ((Qn s).sub_const s₀)).congr_deriv (by ring)
 have JC:χ (s₀-r₂)=0∧χ (s₀+r₂)=0:=by
  constructor <;> refine ZJ _ ?_
  · rw[show s₀-r₂-s₀ = -r₂ by ring,abs_neg,QQ (lt_trans h1 Yg)];linarith
  · rw[show s₀+r₂-s₀=r₂ by ring,QQ (lt_trans h1 Yg)];linarith
 have vx:∀ a b,ContinuousOn (uncurry (dp a b g))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q hg a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have yU:Continuous χ:=y3.continuous.comp (Qk.sub Qj)
 have Kh:Continuous χ':=(y3.continuous_deriv (by simp)).comp (Qk.sub Qj)
 have yN:s₀-r₂≤s₀+r₂:=by linarith[lt_trans h1 Yg]
 obtain⟨hibp1,hibp2⟩:=z1I yN yU Kh v1G JC hg vj v0
 let v0f:ℝ→ℝ→ℝ:=fun s t => -(χ s^2*g s t*dp 2 0 g s t)
 let v0e:ℝ→ℝ→ℝ:=fun s t => -(χ s^2*g s t*dp 0 2 g s t)
 let Cr:ℝ→ℝ→ℝ:=fun s t=>2*χ s*χ' s*g s t*dp 1 0 g s t
 let Gs:=∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,χ s^2*(dp 1 0 g s t)^2
 let Gt:=∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,χ s^2*(dp 0 1 g s t)^2
 have v11:ContinuousOn (uncurry fun s t=>χ s^2*(dp 1 0 g s t)^2)
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  ((yU.comp continuous_fst).pow 2).continuousOn.mul ((continuous_pow 2).comp_continuousOn (vx 1 0))
 have Y4:ContinuousOn (uncurry v0f) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  ((((yU.comp continuous_fst).pow 2).continuousOn.mul (vx 0 0)).mul (vx 2 0)).neg
 have YQ:ContinuousOn (uncurry v0e) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  ((((yU.comp continuous_fst).pow 2).continuousOn.mul (vx 0 0)).mul (vx 0 2)).neg
 have v14:ContinuousOn (uncurry Cr) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  (((Qj.mul (yU.comp continuous_fst)).mul
   (Kh.comp continuous_fst)).continuousOn.mul (vx 0 0)).mul (vx 1 0)
 have hmain:Gs+Gt≤(1/2:ℝ)*Gs+(8*A^2+1)*z1x g s₀ r₂ +
  z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂:=by
  let Lf:ℝ→ℝ→ℝ:=fun s t=>(v0f s t+v0e s t) + -Cr s t
  let cA:ℝ→ℝ→ℝ:=fun s t=>(1/2:ℝ)*(χ s^2*(dp 1 0 g s t)^2)
  let cB:ℝ→ℝ→ℝ:=fun s t=>(8*A^2+1)*(g s t)^2
  let cC:ℝ→ℝ→ℝ:=fun s t=>(dp 2 0 g s t+dp 0 2 g s t)^2
  have hcA:ContinuousOn (uncurry cA) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   continuousOn_const.mul v11
  have hcB:ContinuousOn (uncurry cB) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   continuousOn_const.mul ((continuous_pow 2).comp_continuousOn (vx 0 0))
  have hcC:ContinuousOn (uncurry cC) (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   (continuous_pow 2).comp_continuousOn ((vx 2 0).add (vx 0 2))
  have hQ12:ContinuousOn (uncurry fun s t=>v0f s t+v0e s t)
   (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   fun p hp=>(Y4 p hp).add (YQ p hp)
  have hmCr:ContinuousOn (uncurry fun s t => -Cr s t)
   (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun p hp=>(v14 p hp).neg
  have WW:ContinuousOn (uncurry Lf)
   (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun p hp=>(hQ12 p hp).add (hmCr p hp)
  have hcAB:ContinuousOn (uncurry fun s t=>cA s t+cB s t)
   (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   fun p hp=>(hcA p hp).add (hcB p hp)
  have v4H:ContinuousOn (uncurry fun s t=>(cA s t+cB s t)+cC s t)
   (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
   fun p hp=>(hcAB p hp).add (hcC p hp)
  have hm:=z1H yN (F:=Lf) (G:=fun s t=>(cA s t+cB s t)+cC s t) WW v4H
   fun s _ t _=>by
    have v3O:(χ' s)^2≤A^2:=by nlinarith[abs_le.mp (hφd1 (s-s₀)),hA]
    have hχ2:χ s^2≤1:=by nlinarith[(hφb (s-s₀)).1,(hφb (s-s₀)).2]
    have hχ4:(χ s^2)^2≤1:=by nlinarith[hχ2,Qg (χ s)]
    dsimp only [Lf,v0f,v0e,Cr,cA,cB,cC]
    nlinarith[Qg ((1/2:ℝ)*(χ s*dp 1 0 g s t)+2*χ' s*g s t),Qc v3O (Qg (g s t)),
     Qg (χ s^2*g s t+(dp 2 0 g s t+dp 0 2 g s t)),
     Qc hχ4 (Qg (g s t))]
  have Jz:(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,-Cr s t) =
   -(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,Cr s t):=by
   simp_rw[intervalIntegral.integral_neg]
  rw[show Lf=fun s t=>(v0f s t+v0e s t) + -Cr s t from rfl,z1G yN hQ12 hmCr,z1G yN Y4 YQ,Jz,
   z1G yN hcAB hcC,z1G yN hcA hcB] at hm
  have eA:(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,cA s t)=(1/2:ℝ)*Gs:=by
   dsimp only [cA,Gs];rw[←Qz]
   exact QA fun _ _=>Qz _ _
  have eB:(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,cB s t) =(8*A^2+1)*z1x g s₀ r₂:=by
   dsimp only [cB,z1x];rw[←Qz]
   exact QA fun _ _=>Qz _ _
  have eC:(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,cC s t) =
   z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂:=rfl
  rw[eA,eB,eC] at hm
  linarith[hibp1,hibp2]
 have v0i:∀ s∈Icc (s₀-r₁) (s₀+r₁),χ s=1:=fun s hs=>hφ1 (s-s₀) ⟨by linarith[hs.1],by linarith[hs.2]⟩
 have h1s:z1x (dp 1 0 g) s₀ r₁≤Gs:=by
  have Kg:=z1B (g:=fun s t=>χ s*dp 1 0 g s t)
   ((yU.comp continuous_fst).continuousOn.mul (z1q hg 1 0).continuousOn)
   h1.le Yg.le v0
  have e1:z1x (fun s t=>χ s*dp 1 0 g s t) s₀ r₁=z1x (dp 1 0 g) s₀ r₁:=
   QA fun s hs=>by rw[Qy (by linarith:s₀-r₁≤s₀+r₁)] at hs;simp only [v0i s hs,one_mul]
  have e2:z1x (fun s t=>χ s*dp 1 0 g s t) s₀ r₂=Gs:=QA fun _ _=>QA fun _ _=>by ring
  linarith
 have h1t:z1x (dp 0 1 g) s₀ r₁≤Gt:=by
  have Kg:=z1B (g:=fun s t=>χ s*dp 0 1 g s t)
   ((yU.comp continuous_fst).continuousOn.mul (z1q hg 0 1).continuousOn)
   h1.le Yg.le v0
  have e1:z1x (fun s t=>χ s*dp 0 1 g s t) s₀ r₁=z1x (dp 0 1 g) s₀ r₁:=
   QA fun s hs=>by rw[Qy (by linarith:s₀-r₁≤s₀+r₁)] at hs;simp only [v0i s hs,one_mul]
  have e2:z1x (fun s t=>χ s*dp 0 1 g s t) s₀ r₂=Gt:=QA fun _ _=>QA fun _ _=>by ring
  linarith
 have hL0:0≤z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂:=z1A _ s₀ (lt_trans h1 Yg).le
 have v0c:0≤z1x (dp 0 1 g) s₀ r₁:=z1A (dp 0 1 g) s₀ h1.le;have hGt_nn:0≤Gt:=X1 v0c h1t
 have v50:(1/2:ℝ)*Gs+Gt≤(8*A^2+1)*z1x g s₀ r₂ +
  z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂:=by linarith
 have hGT:Gs+Gt≤(16*A^2+2)*z1x g s₀ r₂ +
  2*z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂:=by linarith
 nlinarith[QG (Qg A) hL0]
private lemma z1K {R s₀ r₂:ℝ} {h:ℝ→ℝ→ℝ}(Ky:0<r₂)
 (Ji:ContDiffOn ℝ (⊤ : ℕ∞) (uncurry h) (Ioo (-R) R ×ˢ univ))
 (KE:∀ s t,h s (t+1)=h s t)
 (v0:Icc (s₀-r₂) (s₀+r₂)⊆Ioo (-R) R)
 (JW:∀ a b t,dp a b h (s₀-r₂) t=0∧dp a b h (s₀+r₂) t=0) :
 z1x (dp 2 0 h) s₀ r₂+2*z1x (dp 1 1 h) s₀ r₂+z1x (dp 0 2 h) s₀ r₂ =
  z1x (fun s t=>dp 2 0 h s t+dp 0 2 h s t) s₀ r₂:=by
 have yN:s₀-r₂≤s₀+r₂:=by linarith
 have yt:∀ a b,ContinuousOn (uncurry (dp a b h))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q Ji a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have v0v:∀ t∈Icc (0:ℝ) 1,(∫ s in (s₀-r₂)..(s₀+r₂),dp 2 0 h s t*dp 0 2 h s t) =
  -(∫ s in (s₀-r₂)..(s₀+r₂),dp 1 0 h s t*dp 1 2 h s t):=fun t ht=>by
  have ye:IntervalIntegrable (fun s=>dp 2 0 h s t*dp 0 2 h s t) volume (s₀-r₂) (s₀+r₂):=
   ContinuousOn.intervalIntegrable_of_Icc yN
    (((yt 2 0).mul (yt 0 2)).comp (continuousOn_id.prodMk continuousOn_const) fun s hs=>⟨hs,ht⟩)
  have yr:IntervalIntegrable (fun s=>dp 1 0 h s t*dp 1 2 h s t) volume (s₀-r₂) (s₀+r₂):=
   ContinuousOn.intervalIntegrable_of_Icc yN
    (((yt 1 0).mul (yt 1 2)).comp (continuousOn_id.prodMk continuousOn_const) fun s hs=>⟨hs,ht⟩)
  have hi:=integral_eq_sub_of_hasDerivAt
   (f:=fun s=>dp 1 0 h s t*dp 0 2 h s t)
   (f':=fun s=>dp 2 0 h s t*dp 0 2 h s t+dp 1 0 h s t*dp 1 2 h s t)
   (fun s hs=>by
    rw[Qy yN] at hs
    exact (z1u Ji 1 0 (v0 hs) t).mul (z1u Ji 0 2 (v0 hs) t))
   (ye.add yr)
  rw[(JW 1 0 t).1,(JW 1 0 t).2,zero_mul,zero_mul,sub_zero,QB ye yr] at hi
  linarith
 have v0r:∀ s∈Icc (s₀-r₂) (s₀+r₂), -(∫ t in Q4..1,dp 1 0 h s t*dp 1 2 h s t) =
  ∫ t in Q4..1,(dp 1 1 h s t)^2:=fun s hs=>by
  have ye:IntervalIntegrable (fun t=>(dp 1 1 h s t)^2) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd (((continuous_pow 2).comp_continuousOn (yt 1 1)).comp
     (continuousOn_const.prodMk continuousOn_id) fun t ht=>⟨hs,ht⟩)
  have yr:IntervalIntegrable (fun t=>dp 1 0 h s t*dp 1 2 h s t) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd
    (((yt 1 0).mul (yt 1 2)).comp (continuousOn_const.prodMk continuousOn_id) fun t ht=>⟨hs,ht⟩)
  have hi:=integral_eq_sub_of_hasDerivAt
   (f:=fun t=>dp 1 0 h s t*dp 1 1 h s t)
   (f':=fun t=>(dp 1 1 h s t)^2+dp 1 0 h s t*dp 1 2 h s t)
   (fun t _=>((z1v Ji 1 0 (v0 hs) t).mul
    (z1v Ji 1 1 (v0 hs) t)).congr_deriv (by ring))
   (ye.add yr)
  have a:=z1t KE 1 0 s 0;have b:=z1t KE 1 1 s 0;simp only [zero_add] at a b
  rw[a,b,sub_self,QB ye yr] at hi
  linarith
 have K2:(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,dp 2 0 h s t*dp 0 2 h s t) =z1x (dp 1 1 h) s₀ r₂:=by
  have e1:=z1D (F:=fun s t=>dp 2 0 h s t*dp 0 2 h s t) yN ((yt 2 0).mul (yt 0 2))
  have e2:(∫ t in Q4..1,∫ s in (s₀-r₂)..(s₀+r₂),dp 2 0 h s t*dp 0 2 h s t) =
   -(∫ t in Q4..1,∫ s in (s₀-r₂)..(s₀+r₂),dp 1 0 h s t*dp 1 2 h s t):=by
   rw[←intervalIntegral.integral_neg]
   exact QA fun t ht=>v0v t (by rwa [Qy Qd] at ht)
  have e3:=z1D (F:=fun s t=>dp 1 0 h s t*dp 1 2 h s t) yN ((yt 1 0).mul (yt 1 2))
  have e4 : -(∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,dp 1 0 h s t*dp 1 2 h s t) =
   z1x (dp 1 1 h) s₀ r₂:=by
   rw[←intervalIntegral.integral_neg]
   exact QA fun s hs=>v0r s (by rwa [Qy yN] at hs)
  linarith
 have hc20:ContinuousOn (uncurry (fun s t=>(dp 2 0 h s t)^2))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=(continuous_pow 2).comp_continuousOn (yt 2 0)
 have hc02:ContinuousOn (uncurry (fun s t=>(dp 0 2 h s t)^2))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=(continuous_pow 2).comp_continuousOn (yt 0 2)
 have hc2m:ContinuousOn (uncurry (fun s t=>2*(dp 2 0 h s t*dp 0 2 h s t)))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  continuousOn_const.mul ((yt 2 0).mul (yt 0 2))
 have JV:z1x (fun s t=>dp 2 0 h s t+dp 0 2 h s t) s₀ r₂ =∫ s in (s₀-r₂)..(s₀+r₂),∫ t in Q4..1,
   (((dp 2 0 h s t)^2+2*(dp 2 0 h s t*dp 0 2 h s t))+(dp 0 2 h s t)^2):=
  QA fun _ _=>QA fun _ _=>by ring
 have v4I:ContinuousOn (uncurry
  fun s t=>(dp 2 0 h s t)^2+2*(dp 2 0 h s t*dp 0 2 h s t))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=
  fun p hp=>(hc20 p hp).add (hc2m p hp)
 rw[JV,z1G yN v4I hc02,z1G yN hc20 hc2m]
 simp_rw[Qz]
 rw[K2];rfl
private lemma z1L {r₁ r₂:ℝ}(h1:0<r₁) (Yg:r₁<r₂) : ∃ C>0,∀{R:ℝ} {g:ℝ→ℝ→ℝ} {s₀:ℝ},
  Q6 (uncurry g) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,g s (t+1)=g s t) →
  Icc (s₀-r₂) (s₀+r₂)⊆Ioo (-R) R →
  z1x (dp 2 0 g) s₀ r₁+2*z1x (dp 1 1 g) s₀ r₁+z1x (dp 0 2 g) s₀ r₁ ≤
   C*(z1x g s₀ r₂+z1x (dp 1 0 g) s₀ r₂ +z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂):=by
 obtain⟨φ,A,y3,hA,hφb,hφ1,ZJ,hφ',hφ''⟩:=z1z h1 Yg
 refine⟨12*A^2+3,by positivity,fun {R g s₀} hg vj v0 => ?_⟩
 have yN:s₀-r₂≤s₀+r₂:=by linarith
 have v2j:0<r₂:=lt_trans h1 Yg;let h:ℝ→ℝ→ℝ:=fun s t=>φ (s-s₀)*g s t
 have Ji:Q6 (uncurry h) (Ioo (-R) R ×ˢ univ):=((y3.comp (QV.sub QT)).contDiffOn).mul hg
 have KE:∀ s t,h s (t+1)=h s t:=fun s t=>by dsimp only [h];rw[vj]
 have vx:∀ a b,Q1 (uncurry (dp a b g))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q hg a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have yt:∀ a b,Q1 (uncurry (dp a b h))
  (Icc (s₀-r₂) (s₀+r₂) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q Ji a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have W9:∀ a b s,(r₁+3*r₂)/4 < |s-s₀| → ∀ t,dp a b h s t=0:=by
  have vH:IsOpen {x:ℝ | (r₁+3*r₂)/4 < |x-s₀|}:=
   isOpen_lt continuous_const (continuous_abs.comp (Qk.sub Qj))
  intro a b;induction a with
  | zero=>
   induction b with
   | zero=>intro s hs t;change φ (s-s₀)*g s t=0;rw[ZJ _ hs.le,zero_mul]
   | succ b ih=>
    intro s hs t
    change deriv (fun y=>dp 0 b h s y) t=0
    rw[show (fun y=>dp 0 b h s y)=fun _=>0 from funext (ih s hs),deriv_const]
  | succ a ih=>
   intro s hs t
   have vT:(fun x=>dp a b h x t) =ᶠ[𝓝 s] fun _=>(0:ℝ):=by
    filter_upwards[vH.mem_nhds hs] with x hx;exact ih x hx t
   change deriv (fun x=>dp a b h x t) s=0;rw[vT.deriv_eq,deriv_const]
 have JW:∀ a b t,dp a b h (s₀-r₂) t=0∧dp a b h (s₀+r₂) t=0:=fun a b t=>
  ⟨W9 a b _ (by rw[show s₀-r₂-s₀ = -r₂ by ring,abs_neg,QQ v2j];linarith) t,
   W9 a b _ (by rw[show s₀+r₂-s₀=r₂ by ring,QQ v2j];linarith) t⟩
 have hmt:z1x (dp 2 0 h) s₀ r₂+2*z1x (dp 1 1 h) s₀ r₂+z1x (dp 0 2 h) s₀ r₂ =
  z1x (fun s t=>dp 2 0 h s t+dp 0 2 h s t) s₀ r₂:=
  z1K v2j Ji KE v0 JW
 have K9:∀ a b,z1x (dp a b g) s₀ r₁≤z1x (dp a b h) s₀ r₂:=fun a b=>by
  have heq:z1x (dp a b g) s₀ r₁=z1x (dp a b h) s₀ r₁:=by
   have hr1:s₀-r₁≤s₀+r₁:=by linarith
   unfold z1x
   refine QA fun s hs => ?_
   rw[Qy hr1] at hs
   by_cases hend':s=s₀-r₁∨s=s₀+r₁
   ·
    have v0C:∀ x∈Ioo (s₀-r₁) (s₀+r₁),∀ t,dp a b g x t=dp a b h x t:=by
     intro x hx t
     have WJ:∀ᶠ z in 𝓝 x,φ (z-s₀)=1:=by
      filter_upwards[Ioo_mem_nhds hx.1 hx.2] with z hz
      exact hφ1 (z-s₀) ⟨by linarith[hz.1],by linarith[hz.2]⟩
     have Yy:∀ p q,∀ᶠ z in 𝓝 x,∀ y,dp p q g z y=dp p q h z y:=by
      intro p q
      induction p with
      | zero=>
       induction q with
       | zero=>filter_upwards[WJ] with z hz y;simp[dp,h,hz]
       | succ q ih=>
        filter_upwards[ih] with z hz y
        change deriv (fun y'=>dp 0 q g z y') y=deriv (fun y'=>dp 0 q h z y') y
        rw[funext (hz)]
      | succ p ih=>
       rw[eventually_nhds_iff] at ih ⊢
       obtain⟨V,hV,hVo,hxV⟩:=ih
       refine⟨V,fun z hz y => ?_,hVo,hxV⟩
       have vT:(fun z'=>dp p q g z' y) =ᶠ[𝓝 z] (fun z'=>dp p q h z' y):=by
        filter_upwards[hVo.mem_nhds hz] with z' hz';exact hV z' hz' y
       exact vT.deriv_eq
     exact Yy a b |>.self_of_nhds t
    have v2o:∀ t,dp a b g s t=dp a b h s t:=fun t=>by
     have Vm:s∈Ioo (-R) R:=v0 ⟨by linarith[hs.1],by linarith[hs.2]⟩
     have hcg:ContinuousWithinAt (fun x=>dp a b g x t) (Ioo (s₀-r₁) (s₀+r₁)) s:=
      (((z1q hg a b).continuousOn.comp (Qm.prodMk Ql)
       fun x (hx:x∈Ioo (-R) R)=>⟨hx,trivial⟩) s Vm).mono
       fun x hx=>v0 ⟨by linarith[hx.1],by linarith[hx.2]⟩
     have Ve:ContinuousWithinAt (fun x=>dp a b h x t) (Ioo (s₀-r₁) (s₀+r₁)) s:=
      (((z1q Ji a b).continuousOn.comp (Qm.prodMk Ql)
       fun x (hx:x∈Ioo (-R) R)=>⟨hx,trivial⟩) s Vm).mono
       fun x hx=>v0 ⟨by linarith[hx.1],by linarith[hx.2]⟩
     have v4a:(nhdsWithin s (Ioo (s₀-r₁) (s₀+r₁))).NeBot:=by
      rw[←mem_closure_iff_nhdsWithin_neBot,closure_Ioo (by linarith:s₀-r₁≠s₀+r₁)]
      exact hs
     exact tendsto_nhds_unique_of_eventuallyEq hcg Ve
      (eventually_nhdsWithin_of_forall fun x hx=>v0C x hx t)
    simp[v2o]
   · have JE:s∈Ioo (s₀-r₁) (s₀+r₁):=by
      rcases not_or.mp hend' with ⟨Kg,h2'⟩
      exact⟨lt_of_le_of_ne hs.1 (Ne.symm Kg),lt_of_le_of_ne hs.2 h2'⟩
     have Yy:∀ p q,∀ᶠ z in 𝓝 s,∀ y,dp p q g z y=dp p q h z y:=by
      intro p q
      induction p with
      | zero=>
       induction q with
       | zero=>
        filter_upwards[Ioo_mem_nhds JE.1 JE.2] with z hz y
        simp[dp,h,hφ1 (z-s₀) ⟨by linarith[hz.1],by linarith[hz.2]⟩]
       | succ q ih=>
        filter_upwards[ih] with z hz y
        change deriv (fun y'=>dp 0 q g z y') y=deriv (fun y'=>dp 0 q h z y') y
        rw[funext hz]
      | succ p ih=>
       rw[eventually_nhds_iff] at ih ⊢
       obtain⟨V,hV,hVo,hsV⟩:=ih
       refine⟨V,fun z hz y => ?_,hVo,hsV⟩
       have hfeq:(fun z'=>dp p q g z' y) =ᶠ[𝓝 z] fun z'=>dp p q h z' y:=
        Filter.eventually_of_mem (hVo.mem_nhds hz) fun z' hz'=>hV z' hz' y
       exact hfeq.deriv_eq
     simp[(Yy a b).self_of_nhds]
  rw[heq]
  exact z1B (z1q Ji a b).continuousOn h1.le Yg.le v0
 have v2C:∀ s∈Icc (s₀-r₂) (s₀+r₂),∀ t,dp 2 0 h s t+dp 0 2 h s t =
   φ (s-s₀)*(dp 2 0 g s t+dp 0 2 g s t) +
   2*deriv φ (s-s₀)*dp 1 0 g s t +
   iteratedDeriv 2 φ (s-s₀)*g s t:=fun s hs t=>by
  have Vm:=v0 hs
  have hφd:∀ x,Q3 (fun z=>φ (z-s₀)) (deriv φ (x-s₀)) x:=fun x=>
   ((y3.differentiable (by simp)).differentiableAt.hasDerivAt.comp x
    ((Qn x).sub_const s₀)).congr_deriv (by ring)
  have v3P:Q3 (fun x=>deriv φ (x-s₀)) (iteratedDeriv 2 φ (s-s₀)) s:=by
   have hcd1:ContDiff ℝ 1 (deriv φ):=(contDiff_succ_iff_deriv.mp
     (show ContDiff ℝ (2:ℕ) φ from y3.of_le QX)).2.2
   have hd:=(hcd1.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp s
    ((Qn s).sub_const s₀)
   exact hd.congr_deriv (by simp[iteratedDeriv_succ,iteratedDeriv_zero])
  have h10:∀ x∈Ioo (-R) R,dp 1 0 h x t =deriv φ (x-s₀)*g x t+φ (x-s₀)*dp 1 0 g x t:=fun x hx=>
   ((hφd x).mul (z1u hg 0 0 hx t)).deriv
  have h20:dp 2 0 h s t=iteratedDeriv 2 φ (s-s₀)*g s t +
   2*deriv φ (s-s₀)*dp 1 0 g s t+φ (s-s₀)*dp 2 0 g s t:=by
   have vT:(fun x=>dp 1 0 h x t) =ᶠ[𝓝 s]
    fun x=>deriv φ (x-s₀)*g x t+φ (x-s₀)*dp 1 0 g x t:=by
    filter_upwards[isOpen_Ioo.mem_nhds Vm] with x hx;exact h10 x hx
   have hg0:Q3 (fun x=>g x t) (dp 1 0 g s t) s:=z1u hg 0 0 Vm t
   have hd:Q3 (fun x=>deriv φ (x-s₀)*g x t+φ (x-s₀)*dp 1 0 g x t)
    (iteratedDeriv 2 φ (s-s₀)*g s t+2*deriv φ (s-s₀)*dp 1 0 g s t +φ (s-s₀)*dp 2 0 g s t) s:=
    ((v3P.mul hg0).add ((hφd s).mul (z1u hg 1 0 Vm t))).congr_deriv (by ring)
   change deriv (fun x=>dp 1 0 h x t) s=_
   rw[vT.deriv_eq,hd.deriv]
  have h01:∀ y,dp 0 1 h s y=φ (s-s₀)*dp 0 1 g s y:=fun y=>
   ((z1v hg 0 0 Vm y).const_mul (φ (s-s₀))).deriv
  have h02:dp 0 2 h s t=φ (s-s₀)*dp 0 2 g s t:=by
   change deriv (fun y=>dp 0 1 h s y) t=_
   rw[funext h01,((z1v hg 0 1 Vm t).const_mul (φ (s-s₀))).deriv]
  rw[h20,h02];ring
 let C:ℝ:=12*A^2+3;have c1:Q1 (uncurry fun s t=>(g s t)^2) _:=(Qi 2).comp_continuousOn (vx 0 0)
 have c2:Q1 (uncurry fun s t=>(dp 1 0 g s t)^2) _:=(Qi 2).comp_continuousOn (vx 1 0)
 have c3:Q1 (uncurry fun s t=>(dp 2 0 g s t+dp 0 2 g s t)^2) _:=
  (Qi 2).comp_continuousOn (fun p hp=>(vx 2 0 p hp).add (vx 0 2 p hp))
 have c12:Q1 (uncurry fun s t=>(g s t)^2+(dp 1 0 g s t)^2) _:=fun p hp=>(c1 p hp).add (c2 p hp)
 have c123:Q1 (uncurry fun s t=>
  ((g s t)^2+(dp 1 0 g s t)^2)+(dp 2 0 g s t+dp 0 2 g s t)^2) _:=
  fun p hp=>(c12 p hp).add (c3 p hp)
 have hlc:Q1 (uncurry fun s t=>(dp 2 0 h s t+dp 0 2 h s t)^2) _:=
  (Qi 2).comp_continuousOn (fun p hp=>(yt 2 0 p hp).add (yt 0 2 p hp))
 have J9:=z1H yN
  (F:=fun s t=>(dp 2 0 h s t+dp 0 2 h s t)^2)
  (G:=fun s t=>C*(((g s t)^2+(dp 1 0 g s t)^2)+(dp 2 0 g s t+dp 0 2 g s t)^2))
  hlc (show Q1 (uncurry fun s t=>C*(((g s t)^2+(dp 1 0 g s t)^2)+(dp 2 0 g s t+dp 0 2 g s t)^2)) _
    from Ql.mul c123) fun s hs t _=>by
   rw[v2C s hs t]
   let x:=φ (s-s₀)*(dp 2 0 g s t+dp 0 2 g s t);let y:=2*deriv φ (s-s₀)*dp 1 0 g s t
   let z:=iteratedDeriv 2 φ (s-s₀)*g s t
   have h3:(x+y+z)^2≤3*x^2+3*y^2+3*z^2:=by
    nlinarith[Qg (x-y),Qg (x-z),Qg (y-z)]
   have hx:x^2≤(dp 2 0 g s t+dp 0 2 g s t)^2:=by
    have hb:=hφb (s-s₀);have hφ2:φ (s-s₀)^2≤1:=by nlinarith
    dsimp only [x];rw[mul_pow];nlinarith[Qg (dp 2 0 g s t+dp 0 2 g s t)]
   have hy:y^2≤4*A^2*(dp 1 0 g s t)^2:=by
    have YL:(deriv φ (s-s₀))^2≤A^2:=by
     simpa[sq_abs] using X4 (Qh _) (hφ' (s-s₀)) 2
    dsimp only [y];nlinarith[Qg (dp 1 0 g s t)]
   have hz:z^2≤A^2*(g s t)^2:=by
    have hdd2:(iteratedDeriv 2 φ (s-s₀))^2≤A^2:=by
     simpa[sq_abs] using X4 (Qh _) (hφ'' (s-s₀)) 2
    dsimp only [z];nlinarith[Qg (g s t)]
   change (x+y+z)^2≤_
   dsimp only [C]
   nlinarith[Qg (g s t),Qg (dp 1 0 g s t),Qg (dp 2 0 g s t+dp 0 2 g s t),Qg A]
 simp_rw[Qz] at J9
 rw[z1G yN c12 c3,z1G yN c1 c2] at J9
 change z1x (fun s t=>dp 2 0 h s t+dp 0 2 h s t) s₀ r₂ ≤C*((z1x g s₀ r₂+z1x (dp 1 0 g) s₀ r₂) +
   z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r₂) at J9
 dsimp only [C] at J9
 linarith[K9 2 0,K9 1 1,K9 0 2]
private lemma z1M {r:ℝ}(hr:0<r) : ∃ C>0,∀{R:ℝ} {g:ℝ→ℝ→ℝ} {s₀:ℝ},
  ContDiffOn ℝ (⊤ : ℕ∞) (uncurry g) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,g s (t+1)=g s t) →
  Icc (s₀-r) (s₀+r)⊆Ioo (-R) R →
  ∀ s∈Icc (s₀-r) (s₀+r),∀ t:ℝ,(g s t)^2≤C*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r +
    z1x (dp 0 1 g) s₀ r+z1x (dp 1 1 g) s₀ r):=by
 set C:=2*((2*r)⁻¹ + 1);refine⟨C,by positivity,fun {R g s₀} hg vj v0 s hs t => ?_⟩
 set v4:=t - ↑⌊t⌋
 have Z0:g s v4=g s t:=by
  simpa[v4,sub_eq_add_neg] using (show Periodic (g s) 1 from vj s).int_mul (-(⌊t⌋)) t
 rw[←Z0]
 have vv:v4∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
 have vx:∀ a b,ContinuousOn (uncurry (dp a b g))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q hg a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have vG:s₀-r≤s₀+r:=by linarith
 have v57:∀ y∈Icc (0:ℝ) 1,(g s y)^2 ≤((2*r)⁻¹ + 1)*(∫ x in (s₀-r)..(s₀+r),(g x y)^2) +
  (∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x y)^2):=fun y hy=>by
  have hxc:ContinuousOn (fun x=>(g x y)^2) (Icc (s₀-r) (s₀+r)):=
   ((continuous_pow 2).comp_continuousOn (vx 0 0)).comp (continuousOn_id.prodMk
     continuousOn_const) fun x hx=>⟨hx,hy⟩
  obtain⟨v1,yq,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨s,hs⟩ hxc
  have VA:(g v1 y)^2≤(2*r)⁻¹ * ∫ x in (s₀-r)..(s₀+r),(g x y)^2:=by
   have:2*r*(g v1 y)^2≤∫ x in (s₀-r)..(s₀+r),(g x y)^2:=by
    calc 2*r*(g v1 y)^2=∫ _ in (s₀-r)..(s₀+r),(g v1 y)^2:=by
          rw[QD,QR];ring
     _≤∫ x in (s₀-r)..(s₀+r),(g x y)^2:=Q9 vG intervalIntegrable_const
       (ContinuousOn.intervalIntegrable_of_Icc vG hxc) fun x hx=>hmin hx
   rw[inv_mul_eq_div,le_div_iff₀' (by positivity)];exact this
  have vh:(g s y)^2-(g v1 y)^2 =∫ x in v1..s,2*g x y*dp 1 0 g x y:=by
   have Kw:uIcc v1 s⊆Icc (s₀-r) (s₀+r):=Set.uIcc_subset_Icc yq hs
   refine (integral_eq_sub_of_hasDerivAt (f:=fun x=>(g x y)^2) (fun x hx => ?_) ?_).symm
   · have hg0:Q3 (fun z=>g z y) (dp 1 0 g x y) x:=z1u hg 0 0 (v0 (Kw hx)) y
     exact (hg0.pow 2).congr_deriv (by ring)
   · exact (ContinuousOn.intervalIntegrable_of_Icc vG
      ((((continuousOn_const.mul (vx 0 0)).mul (vx 1 0)).comp
       (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,hy⟩))).mono_set
      (by rwa [Qy vG])
  have hi_g:IntervalIntegrable (fun x=>(g x y)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG hxc
  have hi_d:IntervalIntegrable (fun x=>(dp 1 0 g x y)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG
    (((continuous_pow 2).comp_continuousOn (vx 1 0)).comp (continuousOn_id.prodMk
      continuousOn_const) fun x hx=>⟨hx,hy⟩)
  have v2s : |∫ x in v1..s,2*g x y*dp 1 0 g x y| ≤(∫ x in (s₀-r)..(s₀+r),(g x y)^2) +
   (∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x y)^2):=by
   set qf:ℝ→ℝ:=fun x=>(g x y)^2+(dp 1 0 g x y)^2
   have VM:=hi_g.add hi_d;have hqnn:∀ x,0≤qf x:=fun x=>by dsimp only [qf];positivity
   have WL:∀ x,|2*g x y*dp 1 0 g x y| ≤ qf x:=fun x=>
    abs_le.mpr ⟨by dsimp only [qf];nlinarith[Qg (g x y+dp 1 0 g x y)],
     by dsimp only [qf];nlinarith[Qg (g x y-dp 1 0 g x y)]⟩
   have vW:∀ a b,a∈Icc (s₀-r) (s₀+r)→b∈Icc (s₀-r) (s₀+r)→a≤b →
    (∫ x in a..b,|2*g x y*dp 1 0 g x y|)≤∫ x in (s₀-r)..(s₀+r),qf x:=by
    intro a b ha hb yu
    have hia:IntervalIntegrable (fun x => |2*g x y*dp 1 0 g x y|) volume a b:=
     (ContinuousOn.intervalIntegrable_of_Icc vG
      ((((continuousOn_const.mul (vx 0 0)).mul (vx 1 0)).abs.comp
       (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,hy⟩))).mono_set
      (by rw[Qy yu,Qy vG];exact Icc_subset_Icc ha.1 hb.2)
    have Kg:(∫ x in a..b,|2*g x y*dp 1 0 g x y|)≤∫ x in a..b,qf x:=Q9 yu hia
      (VM.mono_set (by rw[Qy yu,Qy vG];exact Icc_subset_Icc ha.1 hb.2))
      fun x _=>WL x
    have hj:∀ u v,s₀-r≤u→u≤v→v≤s₀+r→IntervalIntegrable qf volume u v:=fun u v hu YY hv=>VM.mono_set
      (by rw[Qy YY,Qy vG];exact Icc_subset_Icc hu hv)
    rw[←Qr (hj _ _ le_rfl ha.1 ha.2)
     (hj _ _ ha.1 (by linarith[hb.2]) le_rfl),
     ←Qr (hj _ _ ha.1 yu hb.2) (hj _ _ hb.1 hb.2 le_rfl)]
    linarith[intervalIntegral.integral_nonneg (μ:=volume) ha.1 fun x _=>hqnn x,
     intervalIntegral.integral_nonneg (μ:=volume) hb.2 fun x _=>hqnn x]
   rw[←QB hi_g hi_d]
   rcases le_total v1 s with hxs | hsx
   · exact X1 (Qs hxs) (vW v1 s yq hs hxs)
   · rw[integral_symm,abs_neg]
     exact X1 (Qs hsx) (vW s v1 hs yq hsx)
  have:=QO (∫ x in v1..s,2*g x y*dp 1 0 g x y)
  have:(g s y)^2≤(g v1 y)^2+(∫ x in (s₀-r)..(s₀+r),(g x y)^2) +
   (∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x y)^2):=by linarith
  calc (g s y)^2≤(2*r)⁻¹ * (∫ x in (s₀-r)..(s₀+r),(g x y)^2) +(∫ x in (s₀-r)..(s₀+r),(g x y)^2) +
        (∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x y)^2):=by linarith
   _=_:=by ring
 have v1C:∀(a:ℕ),(∫ x in (s₀-r)..(s₀+r),(dp a 0 g x v4)^2) ≤
  2*z1x (dp a 0 g) s₀ r+z1x (dp a 1 g) s₀ r:=fun a=>by
  have yH:∀ x∈Icc (s₀-r) (s₀+r),(dp a 0 g x v4)^2 ≤
   2*(∫ y in Q4..1,(dp a 0 g x y)^2)+(∫ y in Q4..1,(dp a 1 g x y)^2):=by
   intro x hx
   have KZ:ContinuousOn (fun y=>(dp a 0 g x y)^2) (Icc (0:ℝ) 1):=
    ((vx a 0).pow 2).comp (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hx,hy⟩
   obtain⟨vs,yp,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨v4,vv⟩ KZ
   have Vz:(dp a 0 g x vs)^2≤∫ y in Q4..1,(dp a 0 g x y)^2:=by
    have hm:=Q9 Qd
     (intervalIntegrable_const (μ:=volume))
     (ContinuousOn.intervalIntegrable_of_Icc Qd KZ) fun y hy=>hmin hy
    rwa [QD,QR,sub_zero,one_mul] at hm
   have vh:(dp a 0 g x v4)^2-(dp a 0 g x vs)^2 =∫ y in vs..v4,2*dp a 0 g x y*dp a 1 g x y:=by
    have Kw:=Set.uIcc_subset_Icc yp vv
    refine (integral_eq_sub_of_hasDerivAt (f:=fun y=>(dp a 0 g x y)^2) (fun y _ => ?_) ?_).symm
    · exact ((z1v hg a 0 (v0 hx) y).pow 2).congr_deriv (by ring)
    · exact (ContinuousOn.intervalIntegrable_of_Icc Qd
       ((((continuousOn_const.mul (vx a 0)).mul (vx a 1)).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hx,hy⟩))).mono_set
       (by rwa [Qy Qd])
   have ye:IntervalIntegrable (fun y=>(dp a 0 g x y)^2) volume 0 1:=
    ContinuousOn.intervalIntegrable_of_Icc Qd KZ
   have yr:IntervalIntegrable (fun y=>(dp a 1 g x y)^2) volume 0 1:=
    ContinuousOn.intervalIntegrable_of_Icc Qd (((continuous_pow 2).comp_continuousOn (vx a 1)).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hx,hy⟩)
   set qf:ℝ→ℝ:=fun y=>(dp a 0 g x y)^2+(dp a 1 g x y)^2
   have VM:=ye.add yr
   have vW:∀ u v,u∈Icc (0:ℝ) 1→v∈Icc (0:ℝ) 1→u≤v →
    (∫ y in u..v,|2*dp a 0 g x y*dp a 1 g x y|)≤∫ y in Q4..1,qf y:=by
    intro u v hu hv YY
    have hia:IntervalIntegrable (fun y => |2*dp a 0 g x y*dp a 1 g x y|) volume u v:=
     (ContinuousOn.intervalIntegrable_of_Icc Qd
      ((((continuousOn_const.mul (vx a 0)).mul (vx a 1)).abs.comp
       (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hx,hy⟩))).mono_set
      (by rw[Qy YY,Qy Qd];exact Icc_subset_Icc hu.1 hv.2)
    have Kg:=Q9 YY hia
     (VM.mono_set (by rw[Qy YY,Qy Qd];exact Icc_subset_Icc hu.1 hv.2))
     fun y _=>abs_le.mpr
      ⟨by nlinarith[Qg (dp a 0 g x y+dp a 1 g x y)],by nlinarith[Qg (dp a 0 g x y-dp a 1 g x y)]⟩
    have hj:∀ p q,0≤p→p≤q→q≤1→IntervalIntegrable qf volume p q:=fun p q hp hpq hq=>VM.mono_set
      (by rw[Qy hpq,Qy Qd];exact Icc_subset_Icc hp hq)
    rw[←Qr (hj _ _ le_rfl hu.1 hu.2)
     (hj _ _ hu.1 (by linarith[hv.2]) le_rfl),
     ←Qr (hj _ _ hu.1 YY hv.2) (hj _ _ hv.1 hv.2 le_rfl)]
    linarith[intervalIntegral.integral_nonneg (μ:=volume) hu.1 fun y _=>show 0≤qf y by
      dsimp[qf];positivity,
     intervalIntegral.integral_nonneg (μ:=volume) hv.2 fun y _=>show 0≤qf y by
       dsimp[qf];positivity]
   have v2s : |∫ y in vs..v4,2*dp a 0 g x y*dp a 1 g x y| ≤
    (∫ y in Q4..1,(dp a 0 g x y)^2)+(∫ y in Q4..1,(dp a 1 g x y)^2):=by
    rw[←QB ye yr]
    rcases le_total vs v4 with vd | vd
    · exact X1 (Qs vd) (vW vs v4 yp vv vd)
    · rw[integral_symm,abs_neg]
      exact X1 (Qs vd) (vW v4 vs vv yp vd)
   linarith[QO (∫ y in vs..v4,2*dp a 0 g x y*dp a 1 g x y)]
  have j1:IntervalIntegrable (fun x=>∫ y in Q4..1,(dp a 0 g x y)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG (z1C (F:=fun x y=>(dp a 0 g x y)^2) ((vx a 0).pow 2))
  have j2:IntervalIntegrable (fun x=>∫ y in Q4..1,(dp a 1 g x y)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG (z1C (F:=fun x y=>(dp a 1 g x y)^2) ((vx a 1).pow 2))
  have j0:IntervalIntegrable (fun x=>(dp a 0 g x v4)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG
    (((vx a 0).pow 2).comp (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,vv⟩)
  calc (∫ x in (s₀-r)..(s₀+r),(dp a 0 g x v4)^2)
   ≤ ∫ x in (s₀-r)..(s₀+r),(2*(∫ y in Q4..1,(dp a 0 g x y)^2)+(∫ y in Q4..1,(dp a 1 g x y)^2)):=
        Q9 vG j0 ((j1.const_mul 2).add j2) yH
   _=2*z1x (dp a 0 g) s₀ r+z1x (dp a 1 g) s₀ r:=by
    rw[QB (j1.const_mul 2) j2,Qz];rfl
 have hA:=v57 v4 vv;have hB0:=v1C 0;have hB1:=v1C 1;have hrinv:0<(2*r)⁻¹ := by positivity
 simp only [z1n] at hB0
 have hn0:=z1A g s₀ hr.le;have hn1:=z1A (dp 1 0 g) s₀ hr.le;have hn2:=z1A (dp 0 1 g) s₀ hr.le
 have hn3:=z1A (dp 1 1 g) s₀ hr.le;dsimp only [C]
 nlinarith[Qb hB0 (by positivity:0≤(2*r)⁻¹ + 1)]
private lemma z1N {r:ℝ}(hr:0<r) : ∃ C>0,∀{R:ℝ} {g:ℝ→ℝ→ℝ} {s₀:ℝ},
  ContDiffOn ℝ (⊤ : ℕ∞) (uncurry g) (Ioo (-R) R ×ˢ univ) →
  Icc (s₀-r) (s₀+r)⊆Ioo (-R) R →
  (∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(g s t)^4) ≤
   C*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r)^2:=by
 set C:=2*((2*r)⁻¹ + 2);refine⟨C,by positivity,fun {R g s₀} hg v0 => ?_⟩
 have vx:∀ a b,ContinuousOn (uncurry (dp a b g))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=fun a b=>
  (z1q hg a b).continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
 have vG:s₀-r≤s₀+r:=by linarith
 set As:ℝ→ℝ:=fun t=>
  ((2*r)⁻¹ + 1)*(∫ x in (s₀-r)..(s₀+r),(g x t)^2) +
  (∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x t)^2)
 set Bt:ℝ→ℝ:=fun s=>2*(∫ y in Q4..1,(g s y)^2)+(∫ y in Q4..1,(dp 0 1 g s y)^2)
 have v4m:∀ s∈Icc (s₀-r) (s₀+r),∀ t∈Icc (0:ℝ) 1,(g s t)^2≤As t:=by
  intro s hs t ht
  have hxc:ContinuousOn (fun x=>(g x t)^2) (Icc (s₀-r) (s₀+r)):=
   ((continuous_pow 2).comp_continuousOn (vx 0 0)).comp (continuousOn_id.prodMk
     continuousOn_const) fun x hx=>⟨hx,ht⟩
  obtain⟨v1,yq,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨s,hs⟩ hxc
  have VA:(g v1 t)^2≤(2*r)⁻¹ * ∫ x in (s₀-r)..(s₀+r),(g x t)^2:=by
   have:2*r*(g v1 t)^2≤∫ x in (s₀-r)..(s₀+r),(g x t)^2:=by
    calc 2*r*(g v1 t)^2=∫ _ in (s₀-r)..(s₀+r),(g v1 t)^2:=by
          rw[QD,QR];ring
     _≤_:=Q9 vG intervalIntegrable_const
      (ContinuousOn.intervalIntegrable_of_Icc vG hxc) fun x hx=>hmin hx
   rw[inv_mul_eq_div,le_div_iff₀' (by positivity)];exact this
  have Kw:=Set.uIcc_subset_Icc yq hs
  have vh:(g s t)^2-(g v1 t)^2=∫ x in v1..s,2*g x t*dp 1 0 g x t:=
   (integral_eq_sub_of_hasDerivAt (f:=fun x=>(g x t)^2) (f':=fun x=>2*g x t*dp 1 0 g x t)
    (fun x hx=>((show Q3 (fun z=>g z t) (dp 1 0 g x t) x from
     z1u hg 0 0 (v0 (Kw hx)) t).pow 2).congr_deriv (by ring))
    ((ContinuousOn.intervalIntegrable_of_Icc vG
     (((continuousOn_const.mul (vx 0 0)).mul (vx 1 0)).comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,ht⟩)).mono_set
     (by rwa [Qy vG]))).symm
  set qf:ℝ→ℝ:=fun x=>(g x t)^2+(dp 1 0 g x t)^2
  have ye:IntervalIntegrable (fun x=>(g x t)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG hxc
  have yr:IntervalIntegrable (fun x=>(dp 1 0 g x t)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG (((continuous_pow 2).comp_continuousOn (vx 1 0)).comp
     (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,ht⟩)
  have VM:=ye.add yr
  have vW:∀ u v,u∈Icc (s₀-r) (s₀+r)→v∈Icc (s₀-r) (s₀+r)→u≤v →
   (∫ x in u..v,|2*g x t*dp 1 0 g x t|)≤∫ x in (s₀-r)..(s₀+r),qf x:=by
   intro u v hu hv YY
   have hia:IntervalIntegrable (fun x => |2*g x t*dp 1 0 g x t|) volume u v:=
    (ContinuousOn.intervalIntegrable_of_Icc vG
     ((((continuousOn_const.mul (vx 0 0)).mul (vx 1 0)).abs.comp
      (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,ht⟩))).mono_set
     (by rw[Qy YY,Qy vG];exact Icc_subset_Icc hu.1 hv.2)
   have Kg:=Q9 YY hia
    (VM.mono_set (by rw[Qy YY,Qy vG];exact Icc_subset_Icc hu.1 hv.2))
    fun x _=>abs_le.mpr ⟨by nlinarith[Qg (g x t+dp 1 0 g x t)],
     by nlinarith[Qg (g x t-dp 1 0 g x t)]⟩
   have hj:∀ p q,s₀-r≤p→p≤q→q≤s₀+r→IntervalIntegrable qf volume p q:=fun p q hp hpq hq=>VM.mono_set
     (by rw[Qy hpq,Qy vG];exact Icc_subset_Icc hp hq)
   rw[←Qr (hj _ _ le_rfl hu.1 hu.2)
    (hj _ _ hu.1 (by linarith[hv.2]) le_rfl),
    ←Qr (hj _ _ hu.1 YY hv.2) (hj _ _ hv.1 hv.2 le_rfl)]
   linarith[intervalIntegral.integral_nonneg (μ:=volume) hu.1 fun x _=>show 0≤qf x by
     dsimp[qf];positivity,
    intervalIntegral.integral_nonneg (μ:=volume) hv.2 fun x _=>show 0≤qf x by dsimp[qf];positivity]
  have v2s : |∫ x in v1..s,2*g x t*dp 1 0 g x t| ≤
   (∫ x in (s₀-r)..(s₀+r),(g x t)^2)+(∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x t)^2):=by
   rw[←QB ye yr]
   rcases le_total v1 s with vd | vd
   · exact X1 (Qs vd) (vW v1 s yq hs vd)
   · rw[integral_symm,abs_neg]
     exact X1 (Qs vd) (vW s v1 hs yq vd)
  dsimp only [As]
  linarith[QO (∫ x in v1..s,2*g x t*dp 1 0 g x t)]
 have v1h:∀ s∈Icc (s₀-r) (s₀+r),∀ t∈Icc (0:ℝ) 1,(g s t)^2≤Bt s:=by
  intro s hs t ht
  have KZ:ContinuousOn (fun y=>(g s y)^2) (Icc (0:ℝ) 1):=
   ((continuous_pow 2).comp_continuousOn (vx 0 0)).comp (continuousOn_const.prodMk
     continuousOn_id) fun y hy=>⟨hs,hy⟩
  obtain⟨vs,yp,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨t,ht⟩ KZ
  have Vz:(g s vs)^2≤∫ y in Q4..1,(g s y)^2:=by
   have hm:=Q9 Qd
    (intervalIntegrable_const (μ:=volume))
    (ContinuousOn.intervalIntegrable_of_Icc Qd KZ) fun y hy=>hmin hy
   rwa [QD,QR,sub_zero,one_mul] at hm
  have vh:(g s t)^2-(g s vs)^2=∫ y in vs..t,2*g s y*dp 0 1 g s y:=
   (integral_eq_sub_of_hasDerivAt (f:=fun y=>(g s y)^2) (f':=fun y=>2*g s y*dp 0 1 g s y)
    (fun y _=>((show Q3 (fun z=>g s z) (dp 0 1 g s y) y from
     z1v hg 0 0 (v0 hs) y).pow 2).congr_deriv (by ring))
    ((ContinuousOn.intervalIntegrable_of_Icc Qd
     (((continuousOn_const.mul (vx 0 0)).mul (vx 0 1)).comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hs,hy⟩)).mono_set
     (by rw[Qy Qd];exact Set.uIcc_subset_Icc yp ht))).symm
  set qf:ℝ→ℝ:=fun y=>(g s y)^2+(dp 0 1 g s y)^2
  have ye:IntervalIntegrable (fun y=>(g s y)^2) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd KZ
  have yr:IntervalIntegrable (fun y=>(dp 0 1 g s y)^2) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd
   (((continuous_pow 2).comp_continuousOn (vx 0 1)).comp (continuousOn_const.prodMk
     continuousOn_id) fun y hy=>⟨hs,hy⟩)
  have VM:=ye.add yr
  have vW:∀ u v,u∈Icc (0:ℝ) 1→v∈Icc (0:ℝ) 1→u≤v →
   (∫ y in u..v,|2*g s y*dp 0 1 g s y|)≤∫ y in Q4..1,qf y:=by
   intro u v hu hv YY
   have hia:IntervalIntegrable (fun y => |2*g s y*dp 0 1 g s y|) volume u v:=
    (ContinuousOn.intervalIntegrable_of_Icc Qd
    ((((continuousOn_const.mul (vx 0 0)).mul (vx 0 1)).abs.comp
     (continuousOn_const.prodMk continuousOn_id) fun y hy=>⟨hs,hy⟩))).mono_set
    (by rw[Qy YY,Qy Qd];exact Icc_subset_Icc hu.1 hv.2)
   have Kg:=Q9 YY hia
    (VM.mono_set (by rw[Qy YY,Qy Qd];exact Icc_subset_Icc hu.1 hv.2))
    fun y _=>abs_le.mpr ⟨by nlinarith[Qg (g s y+dp 0 1 g s y)],
     by nlinarith[Qg (g s y-dp 0 1 g s y)]⟩
   have hj:∀ p q,0≤p→p≤q→q≤1→IntervalIntegrable qf volume p q:=fun p q hp hpq hq=>VM.mono_set
     (by rw[Qy hpq,Qy Qd];exact Icc_subset_Icc hp hq)
   rw[←Qr (hj _ _ le_rfl hu.1 hu.2)
    (hj _ _ hu.1 (by linarith[hv.2]) le_rfl),
    ←Qr (hj _ _ hu.1 YY hv.2) (hj _ _ hv.1 hv.2 le_rfl)]
   linarith[intervalIntegral.integral_nonneg (μ:=volume) hu.1 fun y _=>show 0≤qf y by
     dsimp[qf];positivity,
    intervalIntegral.integral_nonneg (μ:=volume) hv.2 fun y _=>show 0≤qf y by dsimp[qf];positivity]
  have v2s : |∫ y in vs..t,2*g s y*dp 0 1 g s y| ≤
   (∫ y in Q4..1,(g s y)^2)+(∫ y in Q4..1,(dp 0 1 g s y)^2):=by
   rw[←QB ye yr]
   rcases le_total vs t with vd | vd
   · exact X1 (Qs vd) (vW vs t yp ht vd)
   · rw[integral_symm,abs_neg]
     exact X1 (Qs vd) (vW t vs ht yp vd)
  dsimp only [Bt]
  linarith[QO (∫ y in vs..t,2*g s y*dp 0 1 g s y)]
 have hBtc:ContinuousOn Bt (Icc (s₀-r) (s₀+r)):=
  (continuousOn_const.mul (z1C (F:=fun s t=>(g s t)^2) ((continuous_pow 2).comp_continuousOn (vx 0
    0)))).add
   (z1C (F:=fun s t=>(dp 0 1 g s t)^2) ((continuous_pow 2).comp_continuousOn (vx 0 1)))
 have hAsc:ContinuousOn As (Icc (0:ℝ) 1):=by
  have hsw:∀(F:ℝ→ℝ→ℝ),ContinuousOn (uncurry F) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1) →
   ContinuousOn (fun t=>∫ x in (s₀-r)..(s₀+r),F x t) (Icc (0:ℝ) 1):=by
   intro F hF t ht
   rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
   intro ε hε
   have y2:=(isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1)).uniformContinuousOn_of_continuous hF
   rw[Metric.uniformContinuousOn_iff] at y2
   obtain⟨δ,hδ,hdu⟩:=y2 (ε / (4*r)) (by positivity)
   refine⟨δ,hδ,fun t' ht' htt' => ?_⟩
   have hi:∀ y∈Icc (0:ℝ) 1,IntervalIntegrable (fun x=>F x y) volume (s₀-r) (s₀+r):=
    fun y hy=>ContinuousOn.intervalIntegrable_of_Icc vG
     (hF.comp (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,hy⟩)
   rw[dist_eq,←QC (hi t' ht') (hi t ht)]
   have vd : |∫ x in (s₀-r)..(s₀+r),(F x t'-F x t)| ≤ ε / 2:=by
    calc |∫ x in (s₀-r)..(s₀+r),(F x t'-F x t)|
     ≤ ∫ x in (s₀-r)..(s₀+r),|F x t'-F x t| :=Qs vG
     _≤∫ _ in (s₀-r)..(s₀+r),(ε / (4*r)):=Q9 vG ((hi t' ht').sub (hi t ht)).abs
       Qa fun x hx=>
       (hdu (x,t') ⟨hx,ht'⟩ (x,t) ⟨hx,ht⟩ (by simpa[Prod.dist_eq] using htt')).le
     _ = ε / 2:=by simp;have:=hr.ne';field_simp;ring_nf
   linarith
  exact (continuousOn_const.mul (hsw (fun s t=>(g s t)^2) ((continuous_pow 2).comp_continuousOn
    (vx 0 0)))).add (hsw (fun s t=>(dp 1 0 g s t)^2) ((continuous_pow 2).comp_continuousOn (vx 1
    0)))
 have v4p:(∫ t in Q4..1,As t)=((2*r)⁻¹ + 1)*z1x g s₀ r+z1x (dp 1 0 g) s₀ r:=by
  have hsw:∀(F:ℝ→ℝ→ℝ),ContinuousOn (uncurry F) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1) →
   ContinuousOn (fun t=>∫ x in (s₀-r)..(s₀+r),F x t) (Icc (0:ℝ) 1):=by
   intro F hF
   have Kg:ContinuousOn (fun p:ℝ × ℝ=>F p.2 p.1) (Icc (0:ℝ) 1 ×ˢ Icc (s₀-r) (s₀+r)):=
    hF.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp=>⟨hp.2,hp.1⟩
   intro t ht
   rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds];intro ε hε
   have y2:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous Kg
   rw[Metric.uniformContinuousOn_iff] at y2
   obtain⟨δ,hδ,hdu⟩:=y2 (ε / (4*r)) (by positivity)
   refine⟨δ,hδ,fun t' ht' htt' => ?_⟩
   have hi:∀ y∈Icc (0:ℝ) 1,IntervalIntegrable (fun x=>F x y) volume (s₀-r) (s₀+r):=
    fun y hy=>ContinuousOn.intervalIntegrable_of_Icc vG
     (hF.comp (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hx,hy⟩)
   rw[dist_eq,←QC (hi t' ht') (hi t ht)]
   have vd : |∫ x in (s₀-r)..(s₀+r),(F x t'-F x t)| ≤ ε / 2:=by
    calc |∫ x in (s₀-r)..(s₀+r),(F x t'-F x t)|
     ≤ ∫ x in (s₀-r)..(s₀+r),|F x t'-F x t| := Qs vG
     _≤∫ _ in (s₀-r)..(s₀+r),(ε / (4*r)):=Q9 vG ((hi t' ht').sub (hi t ht)).abs
       Qa fun x hx=>
       (hdu (t',x) ⟨ht',hx⟩ (t,x) ⟨ht,hx⟩ (by simpa[Prod.dist_eq] using htt')).le
     _ = ε / 2:=by simp;have:=hr.ne';field_simp;ring_nf
   linarith
  have i1:IntervalIntegrable (fun t=>∫ x in (s₀-r)..(s₀+r),(g x t)^2) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd (hsw (fun s t=>(g s t)^2) ((continuous_pow
     2).comp_continuousOn (vx 0 0)))
  have i2:IntervalIntegrable (fun t=>∫ x in (s₀-r)..(s₀+r),(dp 1 0 g x t)^2) volume 0 1:=
   ContinuousOn.intervalIntegrable_of_Icc Qd (hsw (fun s t=>(dp 1 0 g s t)^2) ((continuous_pow
     2).comp_continuousOn (vx 1 0)))
  dsimp only [As]
  rw[QB (i1.const_mul _) i2,Qz,
   ←z1D (F:=fun s t=>(g s t)^2) vG ((continuous_pow 2).comp_continuousOn (vx 0 0)),←z1D (F:=fun s
     t=>(dp 1 0 g s t)^2) vG ((continuous_pow 2).comp_continuousOn (vx 1 0))]
  rfl
 have v4o:(∫ s in (s₀-r)..(s₀+r),Bt s)=2*z1x g s₀ r+z1x (dp 0 1 g) s₀ r:=by
  have j1:IntervalIntegrable (fun s=>∫ t in Q4..1,(g s t)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG (z1C (F:=fun s t=>(g s t)^2) ((continuous_pow
     2).comp_continuousOn (vx 0 0)))
  have j2:IntervalIntegrable (fun s=>∫ t in Q4..1,(dp 0 1 g s t)^2) volume (s₀-r) (s₀+r):=
   ContinuousOn.intervalIntegrable_of_Icc vG (z1C (F:=fun s t=>(dp 0 1 g s t)^2) ((continuous_pow
     2).comp_continuousOn (vx 0 1)))
  dsimp only [Bt]
  rw[QB (j1.const_mul 2) j2,Qz];rfl
 calc (∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(g s t)^4)
  ≤ ∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,Bt s*As t:=Q9 vG
        (ContinuousOn.intervalIntegrable_of_Icc vG (z1C (F:=fun s t=>(g s t)^4) ((continuous_pow
          4).comp_continuousOn (vx 0 0))))
        (ContinuousOn.intervalIntegrable_of_Icc vG
         (z1C (F:=fun s t=>Bt s*As t) ((hBtc.comp continuousOn_fst fun p hp=>hp.1).mul (hAsc.comp
           continuousOn_snd fun p hp=>hp.2))))
        fun s hs=>Q9 Qd (ContinuousOn.intervalIntegrable_of_Icc Qd
          (((continuous_pow 4).comp_continuousOn (vx 0 0)).comp (continuousOn_const.prodMk
            continuousOn_id) fun t ht=>⟨hs,ht⟩))
         ((ContinuousOn.intervalIntegrable_of_Icc Qd hAsc).const_mul (Bt s))
         fun t ht=>by
          have:(g s t)^4=(g s t)^2*(g s t)^2:=by ring
          rw[this]
          exact mul_le_mul (v1h s hs t ht) (v4m s hs t ht) (Qg _) (X1 (Qg _) (v1h s hs t ht))
  _=(∫ s in (s₀-r)..(s₀+r),Bt s)*(∫ t in Q4..1,As t):=by
   simp_rw[Qz,intervalIntegral.integral_mul_const]
  _=(2*z1x g s₀ r+z1x (dp 0 1 g) s₀ r) *
   (((2*r)⁻¹ + 1)*z1x g s₀ r+z1x (dp 1 0 g) s₀ r):=by rw[v4o,v4p]
  _≤C*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r)^2:=by
   have n0:=z1A g s₀ hr.le;have n1:=z1A (dp 1 0 g) s₀ hr.le;have n2:=z1A (dp 0 1 g) s₀ hr.le
   have hri:0<(2*r)⁻¹ := by positivity
   have Kg:2*z1x g s₀ r+z1x (dp 0 1 g) s₀ r ≤
    2*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r):=by linarith
   have h2':((2*r)⁻¹ + 1)*z1x g s₀ r+z1x (dp 1 0 g) s₀ r ≤
    ((2*r)⁻¹ + 2)*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r):=by
    nlinarith
   calc (2*z1x g s₀ r+z1x (dp 0 1 g) s₀ r) *(((2*r)⁻¹ + 1)*z1x g s₀ r+z1x (dp 1 0 g) s₀ r)
    ≤ (2*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r)) *
         (((2*r)⁻¹ + 2)*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r)):=
         mul_le_mul Kg h2' (by positivity) (by positivity)
    _=C*(z1x g s₀ r+z1x (dp 1 0 g) s₀ r+z1x (dp 0 1 g) s₀ r)^2:=by
     dsimp only [C];ring
private lemma z1O {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t,dp a b (z1l g) s t=dp (a+1) b g s t
 | 0,0,_,_,_=>rfl
 | 0,b+1,s,hs,t=>by
  have heq:(fun y=>dp 0 b (z1l g) s y)=fun y=>dp 1 b g s y:=funext (z1O hg 0 b hs)
  change deriv (fun y=>dp 0 b (z1l g) s y) t=dp 1 (b+1) g s t
  rw[heq,z1s hg 1 b hs t];rfl
 | a+1,b,s,hs,t=>by
  have vT:(fun x=>dp a b (z1l g) x t) =ᶠ[𝓝 s] fun x=>dp (a+1) b g x t:=by
   filter_upwards[Ioo_mem_nhds hs.1 hs.2] with x hx using z1O hg a b hx t
  change deriv (fun x=>dp a b (z1l g) x t) s=deriv (fun x=>dp (a+1) b g x t) s
  exact vT.deriv_eq
private lemma z1P {R:ℝ} {g:ℝ→ℝ→ℝ} (_hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t,dp a b (z1m g) s t=dp a (b+1) g s t
 | 0,0,_,_,_=>rfl
 | 0,b+1,s,hs,t=>by
  have heq:(fun y=>dp 0 b (z1m g) s y)=fun y=>dp 0 (b+1) g s y:=funext (z1P _hg 0 b hs)
  change deriv (fun y=>dp 0 b (z1m g) s y) t=deriv (fun y=>dp 0 (b+1) g s y) t
  rw[heq]
 | a+1,b,s,hs,t=>by
  have vT:(fun x=>dp a b (z1m g) x t) =ᶠ[𝓝 s] fun x=>dp a (b+1) g x t:=by
   filter_upwards[Ioo_mem_nhds hs.1 hs.2] with x hx using z1P _hg a b hx t
  change deriv (fun x=>dp a b (z1m g) x t) s=deriv (fun x=>dp a (b+1) g x t) s
  exact vT.deriv_eq
private lemma z1Q {R:ℝ} {g:ℝ→ℝ→ℝ} (hg:Q6 (uncurry g) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b c d:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t,dp a b (dp c d g) s t=dp (a+c) (b+d) g s t
 | a,b,0,0,_,_,_=>by simp[dp]
 | a,b,0,d+1,s,hs,t=>by
  calc dp a b (z1m (dp 0 d g)) s t=dp a (b+1) (dp 0 d g) s t:=z1P (z1q hg 0 d) a b hs t
   _=dp (a+0) (b+1+d) g s t:=z1Q hg a (b+1) 0 d hs t
   _=dp (a+0) (b+(d+1)) g s t:=by rw[show b+1+d=b+(d+1) by omega]
 | a,b,c+1,d,s,hs,t=>by
  calc dp a b (z1l (dp c d g)) s t=dp (a+1) b (dp c d g) s t:=z1O (z1q hg c d) a b hs t
   _=dp (a+1+c) (b+d) g s t:=z1Q hg (a+1) b c d hs t
   _=dp (a+(c+1)) (b+d) g s t:=by rw[show a+1+c=a+(c+1) by omega]
private lemma z1R {R:ℝ} {u v:ℝ→ℝ→ℝ} (h:∀ s∈Ioo (-R) R,∀ t,u s t=v s t) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t,dp a b u s t=dp a b v s t
 | 0,0,s,hs,t=>h s hs t
 | 0,b+1,s,hs,t=>by
  change deriv (fun y=>dp 0 b u s y) t=deriv (fun y=>dp 0 b v s y) t
  rw[show (fun y=>dp 0 b u s y)=fun y=>dp 0 b v s y from funext (z1R h 0 b hs)]
 | a+1,b,s,hs,t=>by
  have vT:(fun x=>dp a b u x t) =ᶠ[𝓝 s] fun x=>dp a b v x t:=by
   filter_upwards[Ioo_mem_nhds hs.1 hs.2] with x hx using z1R h a b hx t
  exact vT.deriv_eq
private lemma z1S {R:ℝ} {u v:ℝ→ℝ→ℝ} (hu:Q6 (uncurry u) (Ioo (-R) R ×ˢ univ))
 (hv:Q6 (uncurry v) (Ioo (-R) R ×ˢ univ)) :
 ∀(a b:ℕ) {s:ℝ},s∈Ioo (-R) R→∀ t,dp a b (fun x y=>u x y+v x y) s t=dp a b u s t+dp a b v s t
 | 0,0,_,_,_=>rfl
 | 0,b+1,s,hs,t=>by
  change deriv (fun y=>dp 0 b (fun x z=>u x z+v x z) s y) t=_
  rw[show (fun y=>dp 0 b (fun x z=>u x z+v x z) s y) =
   fun y=>dp 0 b u s y+dp 0 b v s y from funext (z1S hu hv 0 b hs)]
  exact ((z1v hu 0 b hs t).add (z1v hv 0 b hs t)).deriv
 | a+1,b,s,hs,t=>by
  have vT:(fun x=>dp a b (fun w z=>u w z+v w z) x t) =ᶠ[𝓝 s]
   fun x=>dp a b u x t+dp a b v x t:=by
   filter_upwards[Ioo_mem_nhds hs.1 hs.2] with x hx using z1S hu hv a b hx t
  change deriv (fun x=>dp a b (fun w z=>u w z+v w z) x t) s=_
  rw[vT.deriv_eq]
  exact ((z1u hu a b hs t).add (z1u hv a b hs t)).deriv
private lemma z1T {u v:ℝ→ℝ→ℝ} {s₀ r:ℝ}(hr:0≤r) (h:∀ s∈Icc (s₀-r) (s₀+r),∀ t,u s t=v s t) :
 z1x u s₀ r=z1x v s₀ r:=
 QA fun s hs=>by
  rw[Qy (by linarith)] at hs
  exact QA fun t _=>by rw[h s hs t]
private lemma z1U {g:ℝ→ℝ→ℝ} {s₀ r M:ℝ}(hr:0<r) (_hM:0≤M)
 (vA:Q1 (uncurry g) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (hbd:∀ s∈Icc (s₀-r) (s₀+r),∀ t∈Icc (0:ℝ) 1,|g s t| ≤ M) :
 z1x g s₀ r≤2*r*M^2:=by
 have vG:s₀-r≤s₀+r:=by linarith
 have V6:Q1 (uncurry (fun s t=>(g s t)^2))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  (Qi 2).comp_continuousOn vA
 calc z1x g s₀ r≤∫ _ in (s₀-r)..(s₀+r),M^2:=Q9 vG
        (Q7 vG (z1C V6))
        Qa fun s hs=>by
         calc (∫ t in Q4..1,(g s t)^2)≤∫ _ in Q4..1,M^2:=Q9 Qd
                (Q7 Qd (V6.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))
                Qa fun t ht=>by
                simpa[sq_abs] using X4 (Qh _) (hbd s hs t ht) 2
          _=M^2:=by simp
  _=2*r*M^2:=by rw[QD,QR];ring
private lemma z1V {u v:ℝ→ℝ→ℝ} {s₀ r M:ℝ}(hr:0<r) (_hM:0≤M)
 (y2:Q1 (uncurry u) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (Ju:Q1 (uncurry v) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (hbd:∀ s∈Icc (s₀-r) (s₀+r),∀ t∈Icc (0:ℝ) 1,|u s t| ≤ M) :
 z1x (fun s t=>u s t*v s t) s₀ r≤M^2*z1x v s₀ r:=by
 have vG:s₀-r≤s₀+r:=by linarith
 have h1c:Q1 (uncurry (fun s t=>(u s t*v s t)^2))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  (Qi 2).comp_continuousOn (y2.mul Ju)
 have h2c:Q1 (uncurry (fun s t=>(v s t)^2))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  (Qi 2).comp_continuousOn Ju
 unfold z1x
 rw[←Qz]
 refine Q9 vG (Q7 vG (z1C h1c)) ((Q7 vG (z1C h2c)).const_mul _) fun s hs => ?_
 rw[←Qz]
 refine Q9 Qd (Q7 Qd (h1c.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))
  ((show Q2 (fun t=>(v s t)^2) Qu 0 1 from Q7 Qd
    (h2c.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)).const_mul _)
  fun t ht => ?_
 rw[mul_pow]
 exact Qc
  (by simpa[sq_abs] using X4 (Qh _) (hbd s hs t ht) 2) (Qg _)
private lemma z1W {u v:ℝ→ℝ→ℝ} {s₀ r:ℝ}(hr:0<r)
 (y2:Q1 (uncurry u) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (Ju:Q1 (uncurry v) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1)) :
 z1x (fun s t=>u s t+v s t) s₀ r≤2*z1x u s₀ r+2*z1x v s₀ r:=by
 have vG:s₀-r≤s₀+r:=by linarith
 set Q:=Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1
 have Yd:Q1 (uncurry (fun s t=>(u s t+v s t)^2)) Q:=(Qi 2).comp_continuousOn (y2.add Ju)
 have hu2:Q1 (uncurry (fun s t=>(u s t)^2)) Q:=(Qi 2).comp_continuousOn y2
 have VC:Q1 (uncurry (fun s t=>(v s t)^2)) Q:=(Qi 2).comp_continuousOn Ju
 have hrc:Q1 (uncurry (fun s t=>2*(u s t)^2+2*(v s t)^2)) Q:=
  ((continuousOn_const (c:=(2:ℝ))).mul hu2).add ((continuousOn_const (c:=(2:ℝ))).mul VC)
 calc z1x (fun s t=>u s t+v s t) s₀ r
  ≤ ∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(2*(u s t)^2+2*(v s t)^2):=Q9 vG (Q7 vG (z1C Yd))
        (Q7 vG (z1C hrc))
        fun s hs=>Q9 Qd (Q7 Qd (Yd.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)) (Q7 Qd
          (hrc.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))
         fun t _=>by nlinarith[Qg (u s t-v s t)]
  _=2*z1x u s₀ r+2*z1x v s₀ r:=by
   have J6:∀ s∈Icc (s₀-r) (s₀+r),(∫ t in Q4..1,(2*(u s t)^2+2*(v s t)^2)) =
    2*(∫ t in Q4..1,(u s t)^2)+2*(∫ t in Q4..1,(v s t)^2):=
    fun s hs=>by
    have iu:Q2 (fun t=>(u s t)^2) Qu 0 1:=Q7 Qd
      (hu2.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
    have iv:Q2 (fun t=>(v s t)^2) Qu 0 1:=Q7 Qd
      (VC.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
    rw[QB (iu.const_mul 2) (iv.const_mul 2),Qz,Qz]
   rw[QA fun s hs=>J6 s (by rwa [Qy vG] at hs),QB
     ((Q7 vG (z1C hu2)).const_mul 2)
     ((Q7 vG (z1C VC)).const_mul 2),
    Qz,Qz]
   rfl
private lemma z1X {ι : Type*}(S:Finset ι) {g : ι → ℝ→ℝ→ℝ}
 {s₀ r M:ℝ}(hr:0<r) (_hM:0≤M)
 (vA:∀ i∈S,Q1 (uncurry (g i)) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (hbd:∀ i∈S,z1x (g i) s₀ r≤M) :
 z1x (fun s t=>∑ i∈S,g i s t) s₀ r≤((S.card:ℝ)^2)*M:=by
 have vG:s₀-r≤s₀+r:=by linarith
 have yr:∀ i∈S,Q1 (uncurry (fun s t=>(g i s t)^2))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  fun i hi=>(Qi 2).comp_continuousOn (vA i hi)
 have h1:=z1H vG
  (F:=fun s t=>(∑ i∈S,g i s t)^2)
  (G:=fun s t=>(S.card:ℝ)*∑ i∈S,(g i s t)^2)
  ((Qi 2).comp_continuousOn (continuousOn_finsetSum S fun i hi=>vA i hi))
  (Ql.mul (continuousOn_finsetSum S fun i hi=>yr i hi))
  fun s _ t _=>by
   simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) (fun i=>g i s t)
 simp_rw[Qz] at h1
 have h2:(∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,∑ i∈S,(g i s t)^2) =∑ i∈S,z1x (g i) s₀ r:=by
  rw[QA fun s hs=>
   Xd fun i hi=>z1E (by rwa [Qy vG] at hs) (yr i hi)]
  exact Xd fun i hi=>z1F vG (yr i hi)
 have h3:∑ i∈S,z1x (g i) s₀ r≤(S.card:ℝ)*M:=by
  simpa only [sum_const,nsmul_eq_mul] using Qv hbd
 rw[h2] at h1
 calc z1x (fun s t=>∑ i∈S,g i s t) s₀ r
  ≤ (S.card:ℝ)*((S.card:ℝ)*M):=X1 h1 (Qb h3 (Nat.cast_nonneg _))
  _=((S.card:ℝ)^2)*M:=by ring
private lemma z1Y {u v f:ℝ→ℝ→ℝ} {s₀ r aM:ℝ}(hr:0<r)
 (y2:Q1 (uncurry u) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (Ju:Q1 (uncurry v) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (ZE:Q1 (uncurry f) (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1))
 (yW:∀ s∈Icc (s₀-r) (s₀+r),∀ t,f s t≤aM) :
 z1x (fun s t=>(exp (f s t)*u s t)*v s t) s₀ r ≤(1/2:ℝ)*(exp aM)^4 *
   (∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(u s t)^4) +
  (1/2:ℝ) *(∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(v s t)^4):=by
 have vG:s₀-r≤s₀+r:=by linarith
 let α : ℝ:=(1/2:ℝ)*(exp aM)^4
 have h4u:Q1 (uncurry (fun s t => α * (u s t)^4))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  Ql.mul ((Qi 4).comp_continuousOn y2)
 have h4v:Q1 (uncurry (fun s t=>(1/2:ℝ)*(v s t)^4))
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=
  Ql.mul ((Qi 4).comp_continuousOn Ju)
 have h4uv:Q1 (uncurry fun s t => α * (u s t)^4+(1/2:ℝ)*(v s t)^4)
  (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=h4u.add h4v
 have h1:=z1H vG
  (F:=fun s t=>((exp (f s t)*u s t)*v s t)^2)
  (G:=fun s t => α * (u s t)^4+(1/2:ℝ)*(v s t)^4)
  ((Qi 2).comp_continuousOn (((Xm.comp_continuousOn ZE).mul y2).mul Ju)) h4uv
  fun s hs t _=>by
   have he2:(exp (f s t))^2≤(exp aM)^2:=X4 (QS _).le (Xe.mpr (yW s hs t)) 2
   have hm:=Qc he2 (QG (Qg (u s t)) (Qg (v s t)));dsimp only [α]
   nlinarith[Qg ((exp aM)^2*(u s t)^2-(v s t)^2),show (exp (f s t)*u s t*v s t)^2 =
     (exp (f s t))^2*((u s t)^2*(v s t)^2) by ring]
 rw[z1G vG h4u h4v] at h1
 simp_rw[Qz] at h1
 exact h1
private lemma z1Z(K:ℕ) (aM CK r:ℝ) (hCK:0≤CK) (hr:0<r) : ∃ DK>0,∀{R:ℝ} {f:ℝ→ℝ→ℝ} {s₀:ℝ},
  Q6 (uncurry f) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,f s (t+1)=f s t) →
  Icc (s₀-r) (s₀+r)⊆Ioo (-R) R →
  (∀ s∈Icc (s₀-r) (s₀+r),∀ t,f s t≤aM) →
  (∀ a b,a+b≤K+2→z1x (dp a b f) s₀ r≤CK) →
  ∀ p q,p+q≤K+2→z1x (dp p q (fun s t=>exp (f s t))) s₀ r≤DK:=by
 obtain⟨Csup,hCsup,hsup⟩:=z1M hr
 obtain⟨Cl4,hCl4,hl4⟩:=z1N hr
 have v3F:∀{R:ℝ} {f:ℝ→ℝ→ℝ},Q6 (uncurry f) (Ioo (-R) R ×ˢ univ) →
  ∀(e1 e2:ℕ),e1+e2=1→∀ s∈Ioo (-R) R,∀ t,
   dp e1 e2 (fun x y=>exp (f x y)) s t=exp (f s t)*dp e1 e2 f s t:=by
  intro R f hf e1 e2 he s hs t
  rcases e1 with _ | _ | e1
  · obtain rfl:e2=1:=by omega
    exact ((z1v hf 0 0 hs t).exp).deriv
  · obtain rfl:e2=0:=by omega
    exact ((z1u hf 0 0 hs t).exp).deriv
  · omega
 suffices hstr:∀ m:ℕ,m≤K+2 →∃ Dm>0,∀{R:ℝ} {f:ℝ→ℝ→ℝ} {s₀:ℝ},Q6 (uncurry f) (Ioo (-R) R ×ˢ univ) →
   (∀ s t,f s (t+1)=f s t) →
   Icc (s₀-r) (s₀+r)⊆Ioo (-R) R →
   (∀ s∈Icc (s₀-r) (s₀+r),∀ t,f s t≤aM) →
   (∀ a b,a+b≤K+2→z1x (dp a b f) s₀ r≤CK) →
   ∀ p q,p+q≤m→z1x (dp p q (fun s t=>exp (f s t))) s₀ r≤Dm from
  hstr (K+2) le_rfl
 intro m
 induction m with
 | zero=>
  intro _
  refine⟨2*r*(exp aM)^2+1,by positivity,fun {R f s₀} hf _ v0 yW _ p q hpq => ?_⟩
  obtain rfl:p=0:=by omega
  obtain rfl:q=0:=by omega
  have vd:=z1U (g:=fun s t=>exp (f s t)) hr (QS aM).le
   (((Xn.comp_contDiffOn hf)).continuousOn.mono fun x hx=>⟨v0 hx.1,trivial⟩)
   fun s hs t _=>by rw[QQ (QS _)];exact Xe.mpr (yW s hs t)
  change z1x (fun s t=>exp (f s t)) s₀ r≤_
  linarith
 | succ m ih=>
  intro hm1
  obtain⟨Dm,hDm,hih⟩:=ih (by omega)
  set T:ℝ:=(exp aM)^2*CK+Csup*(4*CK)*Dm +((1/2:ℝ)*(exp aM)^4+1/2)*(Cl4*(3*CK)^2)
  have hT:0≤T:=by dsimp only [T];positivity
  set Dnew:ℝ:=max Dm ((((m+1:ℕ):ℝ)^4)*((4:ℝ)^(2*m))*T+1)
  refine⟨Dnew,X3 hDm (QL _ _),fun {R f s₀} hf vj v0 yW YH p q hpq => ?_⟩
  by_cases yc:p+q≤m
  · exact X1 (hih hf vj v0 yW YH p q yc) (QL _ _)
  have hpqm:p+q=m+1:=by omega
  set ef:ℝ→ℝ→ℝ:=fun s t=>exp (f s t)
  have Zk:Q6 (uncurry ef) (Ioo (-R) R ×ˢ univ):=Xn.comp_contDiffOn hf
  obtain⟨p',q',e1,e2,he12,hpq',hdecomp⟩ : ∃ p' q' e1 e2:ℕ,e1+e2=1∧p'+q'=m ∧∀ s∈Ioo (-R) R,∀ t,
     dp p q ef s t=dp p' q' (fun x y=>ef x y*dp e1 e2 f x y) s t:=by
   rcases p with _ | p'
   · obtain⟨q',rfl⟩:∃ q',q=q'+1:=⟨q-1,by omega⟩
     refine⟨0,q',0,1,rfl,by omega,fun s hs t => ?_⟩
     rw[←z1P Zk 0 q' hs t]
     exact z1R (fun x hx y=>v3F hf 0 1 rfl x hx y) 0 q' hs t
   · refine⟨p',q,1,0,rfl,by omega,fun s hs t => ?_⟩
     rw[←z1O Zk p' q hs t]
     exact z1R (fun x hx y=>v3F hf 1 0 rfl x hx y) p' q hs t
  let S:Finset (ℕ × ℕ):=range (p'+1) ×ˢ range (q'+1)
  let term:ℕ × ℕ→ℝ→ℝ→ℝ:=fun x s t=>
   ((Nat.choose p' x.1:ℝ)*(Nat.choose q' x.2:ℝ)) *
    (dp x.1 x.2 ef s t*dp (p'-x.1+e1) (q'-x.2+e2) f s t)
  have v4j:∀ s∈Icc (s₀-r) (s₀+r),∀ t,dp p q ef s t=∑ x∈S,term x s t:=fun s hs t=>by
   have YZ:=v0 hs;rw[hdecomp s YZ t,z1w Zk (z1q hf e1 e2) p' q' YZ t,Finset.sum_product]
   refine Q8 rfl fun i _=>Q8 rfl fun j _ => ?_
   dsimp only [term]
   rw[z1Q hf (p'-i) (q'-j) e1 e2 YZ t];ring
  have Y0:∀ a b,Q1 (uncurry (dp a b f))
   (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=fun a b=>
   (z1q hf a b).continuousOn.mono fun z hz=>⟨v0 hz.1,trivial⟩
  have KO:∀ a b,Q1 (uncurry (dp a b ef))
   (Icc (s₀-r) (s₀+r) ×ˢ Icc (0:ℝ) 1):=fun a b=>
   (z1q Zk a b).continuousOn.mono fun z hz=>⟨v0 hz.1,trivial⟩
  have VG:∀ x∈S,z1x (term x) s₀ r≤(4:ℝ)^(2*m)*T:=fun x hx=>by
   rcases x with ⟨i,j⟩
   have hip:i≤p':=Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hx).1)
   have hjq:j≤q':=Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hx).2);set c:=p'-i+e1
   set d:=q'-j+e2
   have v3d:(Nat.choose p' i:ℝ)*(Nat.choose q' j:ℝ)≤(4:ℝ)^m:=by
    have b1:(Nat.choose p' i:ℝ)≤(2:ℝ)^p':=by
     exact_mod_cast Nat.choose_le_two_pow p' i
    have b2:(Nat.choose q' j:ℝ)≤(2:ℝ)^q':=by
     exact_mod_cast Nat.choose_le_two_pow q' j
    calc (Nat.choose p' i:ℝ)*(Nat.choose q' j:ℝ)
     ≤ (2:ℝ)^p'*(2:ℝ)^q':=mul_le_mul b1 b2 (Nat.cast_nonneg _) (by positivity)
     _=(2:ℝ)^m:=by rw[←pow_add,hpq']
     _≤(4:ℝ)^m:=X4 (by norm_num) (by norm_num) m
   have VP:z1x (fun s t=>dp i j ef s t*dp c d f s t) s₀ r≤T:=by
    by_cases hij0:i+j=0
    · have hi0:i=0:=by omega
      have hj0:j=0:=by omega
      subst hi0;subst hj0
      have h1:=z1V hr (QS aM).le (KO 0 0) (Y0 c d)
       fun s hs t _=>by
        change |exp (f s t)| ≤ exp aM;rw[QQ (QS _)]
        exact Xe.mpr (yW s hs t)
      have h2:z1x (dp c d f) s₀ r≤CK:=YH c d (by omega)
      have h3:=Qb h2 (Qg (exp aM))
      dsimp only [T];linarith[QG (QG hCsup.le (by positivity:0≤4*CK)) hDm.le,
       QG (by positivity:0≤(1/2:ℝ)*exp aM^4+1/2)
        (QG hCl4.le (Qg (3*CK)))]
    · by_cases hcdK:c+d≤K
      · set Mcd := √(Csup*(4*CK))
        have yH:∀ s∈Icc (s₀-r) (s₀+r),∀ t,|dp c d f s t| ≤ Mcd:=fun s hs t=>by
         have ZD:=hsup (z1q hf c d) (z1t vj c d) v0 s hs t
         have h00:z1x (dp c d f) s₀ r≤CK:=YH c d (by omega)
         have h10:z1x (dp 1 0 (dp c d f)) s₀ r≤CK:=by
          rw[z1T hr.le fun x hx y=>z1Q hf 1 0 c d (v0 hx) y]
          exact YH (1+c) (0+d) (by omega)
         have h01:z1x (dp 0 1 (dp c d f)) s₀ r≤CK:=by
          rw[z1T hr.le fun x hx y=>z1Q hf 0 1 c d (v0 hx) y]
          exact YH (0+c) (1+d) (by omega)
         have h11:z1x (dp 1 1 (dp c d f)) s₀ r≤CK:=by
          rw[z1T hr.le fun x hx y=>z1Q hf 1 1 c d (v0 hx) y]
          exact YH (1+c) (1+d) (by omega)
         have vd:(dp c d f s t)^2≤Csup*(4*CK):=X1 ZD (Qb (by linarith) hCsup.le)
         rw[←sqrt_sq_eq_abs];exact Xs vd
        have v4F:z1x (fun s t=>dp i j ef s t*dp c d f s t) s₀ r =
         z1x (fun s t=>dp c d f s t*dp i j ef s t) s₀ r:=
         z1T hr.le fun _ _ _=>mul_comm _ _
        rw[v4F]
        have h1:=z1V hr (Xt _) (Y0 c d) (KO i j)
         fun s hs t _=>yH s hs t
        rw[sq_sqrt (by positivity)] at h1
        have h2:=hih hf vj v0 yW YH i j (by omega)
        have h3:=Qb h2 (by positivity:0≤Csup*(4*CK))
        dsimp only [T];linarith[QG (Qg (exp aM)) hCK,QG (by positivity:0≤(1/2:ℝ)*exp aM^4+1/2)
          (QG hCl4.le (Qg (3*CK)))]
      ·
       have hij1:i+j=1:=by omega
       have hcd1:c+d=K+1:=by omega
       have W0:∀ a b,a+b≤K+1 →(∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(dp a b f s t)^4) ≤
         Cl4*(3*CK)^2:=fun a b yu=>by
        have h4:=hl4 (z1q hf a b) v0;have j0:z1x (dp a b f) s₀ r≤CK:=YH a b (by omega)
        have j1:z1x (dp 1 0 (dp a b f)) s₀ r≤CK:=by
         rw[z1T hr.le fun x hx y=>z1Q hf 1 0 a b (v0 hx) y]
         exact YH (1+a) (0+b) (by omega)
        have j2:z1x (dp 0 1 (dp a b f)) s₀ r≤CK:=by
         rw[z1T hr.le fun x hx y=>z1Q hf 0 1 a b (v0 hx) y]
         exact YH (0+a) (1+b) (by omega)
        have v0s:0≤z1x (dp a b f) s₀ r+z1x (dp 1 0 (dp a b f)) s₀ r +z1x (dp 0 1 (dp a b f)) s₀ r:=
         QF (QF (z1A _ _ hr.le) (z1A _ _ hr.le)) (z1A _ _ hr.le)
        exact X1 h4 (Qb
         (X4 v0s (by linarith) 2) hCl4.le)
       set α := (1/2:ℝ)*(exp aM)^4
       have v39:z1x (fun s t=>dp i j ef s t*dp c d f s t) s₀ r =
        z1x (fun s t=>(exp (f s t)*dp i j f s t)*dp c d f s t) s₀ r:=
        z1T hr.le fun s hs t=>by rw[v3F hf i j hij1 s (v0 hs) t]
       have ham:z1x (fun s t=>dp i j ef s t*dp c d f s t) s₀ r ≤
        α * (∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(dp i j f s t)^4) +
        (1/2:ℝ)*(∫ s in (s₀-r)..(s₀+r),∫ t in Q4..1,(dp c d f s t)^4):=by
        rw[v39];exact z1Y hr (Y0 i j) (Y0 c d) (Y0 0 0) yW
       have b_ij:=W0 i j (by omega)
       have b_cd:=W0 c d (by omega)
       have hα : 0 ≤ α := by dsimp only [α];positivity
       dsimp only [T,α] at ham hα ⊢
       linarith[Qb b_ij hα,QG (Qg (exp aM)) hCK,QG (QG hCsup.le (by positivity:0≤4*CK)) hDm.le]
   have VK:=z1V
    (u:=fun _ _=>(Nat.choose p' i:ℝ)*(Nat.choose q' j:ℝ))
    (v:=fun s t=>dp i j ef s t*dp c d f s t)
    hr (by positivity:0≤(4:ℝ)^m)
    (continuousOn_const (c:=(Nat.choose p' i:ℝ)*(Nat.choose q' j:ℝ)))
    ((KO i j).mul (Y0 c d))
    fun _ _ _ _=>by rw[QP (by positivity)];exact v3d
   rw[show ((4:ℝ)^m)^2=(4:ℝ)^(2*m) by ring] at VK
   exact X1 VK (Qb VP (by positivity))
  rw[z1T hr.le v4j]
  have Yc:=z1X (g:=term) S hr (by positivity:0≤(4:ℝ)^(2*m)*T)
   (fun x _=>(continuousOn_const (c:=(Nat.choose p' x.1:ℝ)*(Nat.choose q' x.2:ℝ))).mul
    ((KO x.1 x.2).mul (Y0 (p'-x.1+e1) (q'-x.2+e2))))
   VG
  have v4G:(S.card:ℝ)≤((m+1:ℕ):ℝ)^2:=by
   have:S.card=(p'+1)*(q'+1):=by simp[S]
   have vd:(p'+1)*(q'+1)≤(m+1)*(m+1):=Nat.mul_le_mul (by omega) (by omega)
   rw[sq];exact_mod_cast this ▸ vd
  have v3a:(S.card:ℝ)^2≤((m+1:ℕ):ℝ)^4:=by
   calc (S.card:ℝ)^2≤(((m+1:ℕ):ℝ)^2)^2:=X4 (Nat.cast_nonneg _) v4G 2
    _=((m+1:ℕ):ℝ)^4:=by ring
  refine X1 (X1 Yc ?_) (QM _ _)
  have hm_le:=Qc v3a (by positivity:0≤(4:ℝ)^(2*m)*T)
  linarith
private noncomputable def z20(K:ℕ):ℝ:=1+(1/2:ℝ)^(K+1)
private lemma z21(K:ℕ) :
 1<z20 K∧z20 (K+1)<z20 K∧z20 K≤3/2:=by
 refine⟨by unfold z20;linarith[show (0:ℝ)<(1/2:ℝ)^(K+1) by positivity],by
   unfold z20;have h:(0:ℝ)<(1/2:ℝ)^(K+1):=by positivity
   rw[pow_succ];linarith,
  by
   unfold z20
   have h:(1/2:ℝ)^(K+1)≤(1/2:ℝ)^1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
   linarith⟩
private lemma z22(K:ℕ) (aM M0 vO:ℝ) (Eb:ℕ→ℝ) (hM0:0<M0) (Zx:0<vO) (hEb:∀ k,0≤Eb k) :
 ∃ CK>0,∀{R:ℝ} {E f:ℝ→ℝ→ℝ} {s₀:ℝ},Q5 (uncurry E) →Q6 (uncurry f) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,f s (t+1)=f s t) →
  Icc (s₀-2) (s₀+2)⊆Ioo (-R) R →
  (∀ s∈Ioo (-R) R,∀ t,f s t≤aM) →
  (∀ s∈Ioo (-R) R,∀ t,dp 2 0 f s t+dp 0 2 f s t=exp (f s t)*dp 1 0 f s t+E s t) →
  z1x f s₀ 2≤M0 →
  z1x (fun s t=>dp 2 0 f s t+dp 0 2 f s t) s₀ 2≤vO →
  (∀ a b,a+b≤K+1→∀ s t,|dp a b E s t| ≤ Eb (a+b)) →
  ∀ a b,a+b≤K+2→z1x (dp a b f) s₀ (z20 K)≤CK:=by
 induction K with
 | zero=>
  obtain⟨Cc,hCc,hcac⟩:=z1J (r₁:=7/4) (r₂:=2) (by norm_num) (by norm_num)
  obtain⟨Ch,hCh,hh2⟩:=z1L (r₁:=3/2) (r₂:=7/4)
   (by norm_num) (by norm_num)
  set C1:=Cc*(M0+vO);set C2:=Ch*(M0+C1+vO)
  refine⟨M0+C1+C2,by positivity,fun {R E f s₀} _ hf vj v0 _ _ Z1 yO _ a b yu => ?_⟩
  have hr0:z20 0=3/2:=by unfold z20;norm_num
  rw[hr0]
  have h1:=hcac hf vj v0
  have h1_bd:z1x (dp 1 0 f) s₀ (7/4)+z1x (dp 0 1 f) s₀ (7/4)≤C1:=X1 h1 (Qb (QJ Z1 yO) hCc.le)
  have ZT:Icc (s₀-7/4) (s₀+7/4)⊆Ioo (-R) R:=fun x hx=>v0 ⟨by linarith[hx.1],by linarith[hx.2]⟩
  have hf_74:z1x f s₀ (7/4)≤M0:=X1 (z1B hf.continuousOn (by norm_num) (by norm_num) v0) Z1
  have v2D:Q6
   (uncurry (fun s t=>dp 2 0 f s t+dp 0 2 f s t)) (Ioo (-R) R ×ˢ univ):=
   (z1q hf 2 0).add (z1q hf 0 2)
  have hlap_74:z1x (fun s t=>dp 2 0 f s t+dp 0 2 f s t) s₀ (7/4)≤vO:=
   X1 (z1B v2D.continuousOn (by norm_num) (by norm_num) v0) yO
  have h10_nn:=z1A (dp 1 0 f) s₀ (by norm_num:(0:ℝ)≤7/4)
  have v0c:=z1A (dp 0 1 f) s₀ (by norm_num:(0:ℝ)≤7/4)
  have h2_bd:z1x (dp 2 0 f) s₀ (3/2)+2*z1x (dp 1 1 f) s₀ (3/2) +z1x (dp 0 2 f) s₀ (3/2)≤C2:=
   X1 (hh2 hf vj ZT)
    (Qb (by linarith) hCh.le)
  have n20:=z1A (dp 2 0 f) s₀ (by norm_num:(0:ℝ)≤3/2)
  have n11:=z1A (dp 1 1 f) s₀ (by norm_num:(0:ℝ)≤3/2)
  have n02:=z1A (dp 0 2 f) s₀ (by norm_num:(0:ℝ)≤3/2)
  have hC1:0<C1:=by positivity
  have hC2:0<C2:=by positivity
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b
  · have:=X1 (z1B hf.continuousOn (by norm_num:(0:ℝ)≤3/2)
     (by norm_num:(3/2:ℝ)≤2) v0) Z1
    change z1x f s₀ (3/2)≤_;linarith
  · have:=z1B (z1q hf 0 1).continuousOn
     (by norm_num:(0:ℝ)≤3/2) (by norm_num:(3/2:ℝ)≤7/4) ZT
    linarith
  · linarith
  · omega
  · have:=z1B (z1q hf 1 0).continuousOn
     (by norm_num:(0:ℝ)≤3/2) (by norm_num:(3/2:ℝ)≤7/4) ZT
    linarith
  · linarith
  · omega
  · omega
  · linarith
  · omega
  · omega
  · omega
  all_goals omega
 | succ K ih=>
  obtain⟨CK,hCK,hih⟩:=ih
  have ZV:=z21 K;have hrp1:=z21 (K+1);set r:=z20 K;set r':=z20 (K+1);have JP:0<r:=by linarith[ZV.1]
  have vR:0<r':=by linarith[hrp1.1]
  obtain⟨DK,hDK,hexp_bd⟩:=z1Z K aM CK r hCK.le JP
  obtain⟨Ch,hCh,hh2⟩:=z1L vR ZV.2.1
  set Cnext:=max CK (Ch*(2*CK+(2*DK+4*r*(Eb (K+1))^2)))
  refine⟨Cnext,X3 hCK (QL _ _),fun {R E f s₀} hEc hf vj v0 yW ys Z1 yO hEbd a b yu => ?_⟩
  have vF:Icc (s₀-r) (s₀+r)⊆Ioo (-R) R:=
   fun x hx=>v0 ⟨by linarith[hx.1,ZV.2.2],by linarith[hx.2,ZV.2.2]⟩
  have YH:∀ p q,p+q≤K+2→z1x (dp p q f) s₀ r≤CK:=
   hih hEc hf vj v0 yW ys Z1 yO (fun p q hpq=>hEbd p q (by omega))
  by_cases vd:a+b≤K+2
  · exact X1 (X1 (z1B (z1q hf a b).continuousOn vR.le ZV.2.1.le
     vF) (YH a b vd)) (QL _ _)
  have V0:a+b=K+3:=by omega
  have y7:∀ a' b',a'+b'=K+1 →z1x (dp (a'+2) b' f) s₀ r'+2*z1x (dp (a'+1) (b'+1) f) s₀ r' +
    z1x (dp a' (b'+2) f) s₀ r' ≤
    Ch*(2*CK+(2*DK+4*r*(Eb (K+1))^2)):=fun a' b' hab'=>by
   set g:=dp a' b' f;have vA:=z1q hf a' b';have hh:=hh2 vA (z1t vj a' b') vF
   have e20:z1x (dp 2 0 g) s₀ r'=z1x (dp (a'+2) b' f) s₀ r':=z1T vR.le fun s hs t=>by
     rw[z1Q hf 2 0 a' b' (vF ⟨by linarith[hs.1,ZV.2.1],
      by linarith[hs.2,ZV.2.1]⟩) t];rw[Nat.add_comm 2 a',Nat.zero_add]
   have e11:z1x (dp 1 1 g) s₀ r'=z1x (dp (a'+1) (b'+1) f) s₀ r':=z1T vR.le fun s hs t=>by
     rw[z1Q hf 1 1 a' b' (vF ⟨by linarith[hs.1,ZV.2.1],
      by linarith[hs.2,ZV.2.1]⟩) t];congr 1 <;> omega
   have e02:z1x (dp 0 2 g) s₀ r'=z1x (dp a' (b'+2) f) s₀ r':=z1T vR.le fun s hs t=>by
     rw[z1Q hf 0 2 a' b' (vF ⟨by linarith[hs.1,ZV.2.1],
      by linarith[hs.2,ZV.2.1]⟩) t];congr 1 <;> omega
   rw[e20,e11,e02] at hh
   have b0:z1x g s₀ r≤CK:=YH a' b' (by omega)
   have b1:z1x (dp 1 0 g) s₀ r≤CK:=by
    rw[z1T JP.le fun s hs t=>z1Q hf 1 0 a' b' (vF hs) t]
    exact YH (1+a') (0+b') (by omega)
   set ef:ℝ→ℝ→ℝ:=fun s t=>exp (f s t)
   have Zk:Q6 (uncurry ef) (Ioo (-R) R ×ˢ univ):=Xn.comp_contDiffOn hf
   have v0A:z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r =
    z1x (fun s t=>dp (a'+1) b' ef s t+dp a' b' E s t) s₀ r:=
    z1T JP.le fun s hs t=>by
     have YZ:=vF hs
     calc dp 2 0 g s t+dp 0 2 g s t
      = dp a' b' (dp 2 0 f) s t+dp a' b' (dp 0 2 f) s t:=by
           rw[z1Q hf 2 0 a' b' YZ t,z1Q hf 0 2 a' b' YZ t,
            z1Q hf a' b' 2 0 YZ t,z1Q hf a' b' 0 2 YZ t]
           simp[Nat.add_comm]
      _=dp a' b' (fun x y=>dp 2 0 f x y+dp 0 2 f x y) s t:=
       (z1S (z1q hf 2 0) (z1q hf 0 2) a' b' YZ t).symm
      _=dp a' b' (fun x y=>z1l ef x y+E x y) s t:=z1R (fun x hx y=>by
        rw[ys x hx y]
        have hd:z1l ef x y=exp (f x y)*dp 1 0 f x y:=((z1u hf 0 0 hx y).exp).deriv
        rw[hd]) a' b' YZ t
      _=dp a' b' (z1l ef) s t+dp a' b' E s t:=z1S (z1o Zk) hEc.contDiffOn a' b' YZ t
      _=dp (a'+1) b' ef s t+dp a' b' E s t:=by rw[z1O Zk a' b' YZ t]
   have blap:z1x (fun s t=>dp 2 0 g s t+dp 0 2 g s t) s₀ r ≤2*DK+4*r*(Eb (K+1))^2:=by
    rw[v0A]
    have Zq:=z1W JP
     ((z1q Zk (a'+1) b').continuousOn.mono fun z hz=>⟨vF hz.1,trivial⟩)
     ((z1q hEc.contDiffOn a' b').continuousOn.mono fun z hz=>⟨vF hz.1,trivial⟩)
    have be:=hexp_bd hf vj vF (fun s hs t=>yW s (vF hs) t) YH
     (a'+1) b' (by omega)
    have bE:=z1U JP (hEb (K+1))
     ((z1q hEc.contDiffOn a' b').continuousOn.mono fun z hz=>⟨vF hz.1,trivial⟩)
     fun s _ t _=>by rw[←hab'];exact hEbd a' b' (by omega) s t
    linarith
   exact X1 hh (Qb (by linarith) hCh.le)
  refine X1 ?_ (QM _ _)
  by_cases ha2:2≤a
  · have hs:=y7 (a-2) b (by omega)
    rw[show a-2+2=a by omega] at hs
    linarith[z1A (dp (a-2+1) (b+1) f) s₀ vR.le,z1A (dp (a-2) (b+2) f) s₀ vR.le]
  · have hb2:2≤b:=by omega
    have hs:=y7 a (b-2) (by omega)
    rw[show b-2+2=b by omega] at hs
    linarith[z1A (dp (a+2) (b-2) f) s₀ vR.le,z1A (dp (a+1) (b-2+1) f) s₀ vR.le]
private lemma z23(a b:ℕ) (aM M0 vO:ℝ) (Eb:ℕ→ℝ) (hM0:0<M0) (Zx:0<vO) (hEb:∀ k,0≤Eb k) :
 ∃ C>0,∀{R:ℝ} {E f:ℝ→ℝ→ℝ} {s₀:ℝ},Q5 (uncurry E) →Q6 (uncurry f) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,f s (t+1)=f s t) →
  Icc (s₀-2) (s₀+2)⊆Ioo (-R) R →
  (∀ s∈Ioo (-R) R,∀ t,f s t≤aM) →
  (∀ s∈Ioo (-R) R,∀ t,dp 2 0 f s t+dp 0 2 f s t=exp (f s t)*dp 1 0 f s t+E s t) →
  z1x f s₀ 2≤M0 →
  z1x (fun s t=>dp 2 0 f s t+dp 0 2 f s t) s₀ 2≤vO →
  (∀ p q,p+q≤a+b+1→∀ s t,|dp p q E s t| ≤ Eb (p+q)) →
  ∀ t:ℝ,|dp a b f s₀ t| ≤ C:=by
 obtain⟨CK,hCK,hhk⟩:=z22 (a+b) aM M0 vO Eb hM0 Zx hEb
 obtain⟨Cs,hCs,hsup⟩:=z1M (r:=1) Qf
 refine⟨√(Cs*(4*CK)),sqrt_pos.mpr (by positivity),
  fun {R E f s₀} hEc hf vj v0 yW ys Z1 yO hEbd t => ?_⟩
 have ZV:=z21 (a+b)
 have vF:Icc (s₀-z20 (a+b)) (s₀+z20 (a+b))⊆Ioo (-R) R:=
  fun x hx=>v0 ⟨by linarith[hx.1,ZV.2.2],by linarith[hx.2,ZV.2.2]⟩
 have Kv:Icc (s₀-1) (s₀+1)⊆Ioo (-R) R:=fun x hx=>v0 ⟨by linarith[hx.1],by linarith[hx.2]⟩
 have YH:=hhk hEc hf vj v0 yW ys Z1 yO hEbd
 have h1:∀ p q,p+q≤a+b+2→z1x (dp p q f) s₀ 1≤CK:=fun p q hpq=>
  X1 (z1B (z1q hf p q).continuousOn Qd ZV.1.le vF) (YH p q hpq)
 have ZD:=hsup (z1q hf a b) (z1t vj a b) Kv s₀
  ⟨by linarith,by linarith⟩ t
 have j0:z1x (dp a b f) s₀ 1≤CK:=h1 a b (by omega)
 have j1:z1x (dp 1 0 (dp a b f)) s₀ 1≤CK:=by
  rw[z1T Qd fun x hx y=>z1Q hf 1 0 a b (Kv hx) y]
  exact h1 (1+a) (0+b) (by omega)
 have j2:z1x (dp 0 1 (dp a b f)) s₀ 1≤CK:=by
  rw[z1T Qd fun x hx y=>z1Q hf 0 1 a b (Kv hx) y]
  exact h1 (0+a) (1+b) (by omega)
 have j3:z1x (dp 1 1 (dp a b f)) s₀ 1≤CK:=by
  rw[z1T Qd fun x hx y=>z1Q hf 1 1 a b (Kv hx) y]
  exact h1 (1+a) (1+b) (by omega)
 rw[←sqrt_sq_eq_abs]
 exact Xs (X1 ZD (Qb (by linarith) hCs.le))
open MeasureTheory Set Filter Topology BigOperators
private structure z24(E:ℝ→ℝ→ℝ) (aM aP R:ℝ) (f:ℝ→ℝ→ℝ):Prop where
 smooth_int:Q6 (uncurry f) (Ioo (-R) R ×ˢ univ)
 cont_f:Q1 (uncurry f) (Icc (-R) R ×ˢ univ)
 cont_fs:∃ fs:ℝ→ℝ→ℝ,Q1 (uncurry fs) (Icc (-R) R ×ˢ univ) ∧
  (∀ s∈Icc (-R) R,∀ t,HasDerivWithinAt (fun x=>f x t) (fs s t) (Icc (-R) R) s) ∧
  ∃ fss:ℝ→ℝ→ℝ,Q1 (uncurry fss) (Icc (-R) R ×ˢ univ) ∧(∀ s∈Icc (-R) R,∀ t,
    HasDerivWithinAt (fun x=>fs x t) (fss s t) (Icc (-R) R) s) ∧
   ∃ ft ftt:ℝ→ℝ→ℝ,Q1 (uncurry ft) (Icc (-R) R ×ˢ univ) ∧Q1 (uncurry ftt) (Icc (-R) R ×ˢ univ) ∧
    (∀ s∈Icc (-R) R,∀ t,Q3 (fun y=>f s y) (ft s t) t) ∧
    (∀ s∈Icc (-R) R,∀ t,Q3 (fun y=>ft s y) (ftt s t) t) ∧
    (∀ s∈Icc (-R) R,∀ t,fss s t+ftt s t-exp (f s t)*fs s t=E s t)
 periodic:∀ s t,f s (t+1)=f s t
 bc_left:∀ t,f (-R) t=aM
 bc_right:∀ t,f R t=aP
private lemma z25 {f f':ℝ→ℝ} {a b:ℝ}(yu:a≤b) (Vr:∀ x∈Icc a b,HasDerivWithinAt f (f' x) (Icc a b) x)
 (hfi:Q2 f' Qu a b) :
 ∫ x in a..b,f' x=f b-f a:=
 intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le yu (fun x hx=>(Vr x hx).continuousWithinAt)
  (fun x hx=>(Vr x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hfi
private lemma z26 {g:ℝ→ℝ} {a b x:ℝ} (vA:Q1 g (Icc a b)) (hx:x∈Icc a b) :
 HasDerivWithinAt (fun y=>∫ σ in a..y,g σ) (g x) (Icc a b) x:=by
 rw[hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
 intro ε hε
 obtain⟨δ,hδ,Vd⟩:=Metric.continuousWithinAt_iff.mp (vA x hx) ε hε
 filter_upwards[nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ),self_mem_nhdsWithin] with y hy hyI
 have Vq:∀ p q,p∈Icc a b→q∈Icc a b→Q2 g Qu p q:=fun p q hp hq=>(Q7 (X1 hx.1 hx.2) vA).mono_set
   (by rw[Qy (X1 hx.1 hx.2)];exact Set.uIcc_subset_Icc hp hq)
 have v0:(∫ σ in a..y,g σ)-(∫ σ in a..x,g σ)-(y-x) • g x =∫ σ in x..y,(g σ-g x):=by
  have v3f:=Qr (Vq a x ⟨le_rfl,X1 hx.1 hx.2⟩ hx)
   (Vq x y hx hyI)
  have hi:=QC (Vq x y hx hyI) (intervalIntegrable_const (c:=g x));rw[QD,QR] at hi
  rw[hi,QR];linarith
 simp only [v0,norm_eq_abs]
 have yH:∀ σ∈uIcc x y,|g σ-g x| ≤ ε := fun σ hσ=>by
  have hσI:σ∈Icc a b:=Set.uIcc_subset_Icc hx hyI hσ
  have hd:dist σ x<δ:=by
   rw[mem_ball,dist_eq] at hy;rw[dist_eq]
   rcases mem_uIcc.mp hσ with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · rw[QP (by linarith)];exact X2 (by linarith[QO (y-x)]) hy
   · rw[abs_of_nonpos (by linarith)];exact X2 (by linarith[QN (y-x)]) hy
  have yc : |g σ-g x| < ε := by simpa[dist_eq] using Vd hσI hd
  exact yc.le
 rcases le_total x y with VB | hyx
 · rw[show |y-x| = y-x from QP (by linarith)]
   calc |∫ σ in x..y,(g σ-g x)| ≤ ∫ σ in x..y,|g σ-g x| :=Qs VB
    _≤∫ _ in x..y,ε := Q9 VB
     ((Vq x y hx hyI).sub Qa).abs intervalIntegrable_const
     (fun σ hσ=>yH σ (by rwa [Qy VB]))
    _ = ε * (y-x):=by rw[QD,QR];ring
 · rw[show |y-x| = -(y-x) from abs_of_nonpos (by linarith),integral_symm,abs_neg]
   calc |∫ σ in y..x,(g σ-g x)| ≤ ∫ σ in y..x,|g σ-g x| :=Qs hyx
    _≤∫ _ in y..x,ε := Q9 hyx
     ((Vq y x hyI hx).sub Qa).abs intervalIntegrable_const
     (fun σ hσ=>yH σ (by rw[uIcc_comm,Qy hyx];exact hσ))
    _ = ε * -(y-x):=by rw[QD,QR];ring
private lemma z27 {φ φ':ℝ→ℝ} {v1 φ'':ℝ} (Jl:IsLocalMax φ v1) (JX:∀ᶠ x in 𝓝 v1,Q3 φ (φ' x) x)
 (YL:Q3 φ' φ'' v1) :
 φ''≤0:=by
 have v3R:φ' v1=0:=Jl.hasDerivAt_eq_zero JX.self_of_nhds;by_contra vi
 have v48:0<φ'':=lt_of_not_ge vi;obtain⟨r₁,VL,Y1⟩:=Metric.eventually_nhds_iff.mp (Jl.and JX)
 have VY:∀ᶠ h in nhdsWithin (0:ℝ) (Set.Ioi 0),dist (h⁻¹ * (φ' (v1+h)-φ' v1)) φ''<φ''/2:=
  YL.tendsto_slope_zero_right (Metric.ball_mem_nhds φ'' (QY v48))
 rw[Filter.Eventually,Metric.mem_nhdsWithin_iff] at VY
 obtain⟨r₂,Ky,WI⟩:=VY
 set h:=min (r₁/2) (r₂/2);have hh:0<h:=lt_min (QY VL) (QY Ky)
 have v0:∀ x∈Icc v1 (v1+h),dist x v1<r₁:=fun x hx=>by
  rw[dist_eq,QP (by linarith[hx.1])]
  linarith[hx.2,min_le_left (r₁/2) (r₂/2)]
 obtain⟨ξ,hξ,JR⟩:=exists_hasDerivAt_eq_slope φ φ' (by linarith:v1<v1+h)
  (fun x hx=>(Y1 (v0 x hx)).2.continuousAt.continuousWithinAt)
  (fun x hx=>(Y1 (v0 x ⟨hx.1.le,hx.2.le⟩)).2)
 have vd:φ' ξ≤0:=by
  rw[JR]
  exact div_nonpos_of_nonpos_of_nonneg
   (sub_nonpos.mpr (Y1 (v0 (v1+h) ⟨by linarith,le_rfl⟩)).1) (by linarith)
 have ZN:0<ξ-v1:=by linarith[hξ.1]
 have hξd:dist (ξ-v1) 0<r₂:=by
  rw[dist_eq,sub_zero,QQ ZN]
  linarith[hξ.2,min_le_right (r₁/2) (r₂/2)]
 have Vd:dist ((ξ-v1)⁻¹ * (φ' (v1+(ξ-v1))-φ' v1)) φ''<φ''/2:=WI ⟨hξd,ZN⟩
 rw[show v1+(ξ-v1)=ξ by ring,v3R,sub_zero,dist_eq] at Vd
 have Jz:(ξ-v1)⁻¹ * φ' ξ≤0:=mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ZN.le) vd
 linarith[(abs_lt.mp Vd).1]
private lemma z28 {E b f fs fss ft ftt:ℝ→ℝ→ℝ} {aM aP R yd:ℝ} (hR:0<R) (ha:aP≤aM) (hB₁:0≤yd)
 (yQ:∀ s t,0≤E s t)
 (v4M:∀ s∈Icc (-R) R,∀ t,b s t≤yd)
 (ZE:Q1 (uncurry f) (Icc (-R) R ×ˢ univ))
 (hfs:∀ s∈Ioo (-R) R,∀ t,Q3 (fun x=>f x t) (fs s t) s)
 (hfss:∀ s∈Ioo (-R) R,∀ t,Q3 (fun x=>fs x t) (fss s t) s)
 (hft:∀ s∈Ioo (-R) R,∀ t,Q3 (fun y=>f s y) (ft s t) t)
 (hftt:∀ s∈Ioo (-R) R,∀ t,Q3 (fun y=>ft s y) (ftt s t) t)
 (ys:∀ s∈Ioo (-R) R,∀ t,fss s t+ftt s t-b s t*fs s t=E s t)
 (vj:∀ s t,f s (t+1)=f s t)
 (v0R:∀ t,f (-R) t=aM) (v0Q:∀ t,f R t=aP) :
 ∀ s∈Icc (-R) R,∀ t,f s t≤aM:=by
 intro s hs t
 refine Xk fun ε hε => ?_
 set K:=yd+1;have hK:0<K:=by linarith
 set g:ℝ→ℝ→ℝ:=fun x y=>f x y + ε * exp (K*(x-R))
 have vA:Q1 (uncurry g) (Icc (-R) R ×ˢ Icc (0:ℝ) 1):=
  (ZE.mono (Set.prod_mono_right (Set.subset_univ _))).add (Qj.mul (Xm.comp
    (Qj.mul (continuous_fst.sub Qj)))).continuousOn
 obtain⟨⟨s₀,v4⟩,⟨vE,vv⟩,Jl⟩:=(isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
  ⟨(0,0),⟨by linarith,by linarith⟩,⟨le_rfl,Qd⟩⟩ vA
 have K3:∀ x∈Icc (-R) R,∀ y:ℝ,g x y≤g s₀ v4:=fun x hx y=>by
  set vs:=y - ↑⌊y⌋
  have hfy:f x vs=f x y:=by
   simpa[vs,sub_eq_add_neg] using (show Periodic (f x) 1 from vj x).int_mul (-(⌊y⌋)) y
  have hgy:g x vs=g x y:=by simp[g,hfy]
  have yp:vs∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg y,(Int.fract_lt_one y).le⟩
  rw[←hgy];exact Jl (show (x,vs)∈Icc (-R) R ×ˢ Icc (0:ℝ) 1 from ⟨hx,yp⟩)
 have WH:s₀ = -R∨s₀=R:=by
  by_contra hint
  rcases not_or.mp hint with ⟨hneL,hneR⟩
  have yj:s₀∈Ioo (-R) R:=⟨lt_of_le_of_ne vE.1 (Ne.symm hneL),lt_of_le_of_ne vE.2 hneR⟩
  set Jg := ε * exp (K*(s₀-R));have v1o:0<Jg:=by positivity
  have v0I:∀ x∈Ioo (-R) R,Q3 (fun z=>g z v4) (fs x v4+K*(ε * exp (K*(x-R)))) x:=fun x hx=>by
   have he:Q3 (fun z => ε * exp (K*(z-R)))
    (K*(ε * exp (K*(x-R)))) x:=
    ((((Qn x).sub_const R).const_mul K).exp.const_mul ε).congr_deriv (by ring)
   exact (hfs x hx v4).add he
  have hgd2:Q3 (fun x=>fs x v4+K*(ε * exp (K*(x-R))))
   (fss s₀ v4+K^2*Jg) s₀:=by
   have he:Q3 (fun x=>K*(ε * exp (K*(x-R)))) (K^2*Jg) s₀:=
    (((((Qn s₀).sub_const R).const_mul K).exp.const_mul ε).const_mul K).congr_deriv
     (by dsimp only [Jg];ring)
   exact (hfss s₀ yj v4).add he
  have VU:IsLocalMax (fun x=>g x v4) s₀:=by
   filter_upwards[Ioo_mem_nhds yj.1 yj.2] with x hx
   exact K3 x ⟨hx.1.le,hx.2.le⟩ v4
  have hgs0:fs s₀ v4 = -K*Jg:=by
   linarith[VU.hasDerivAt_eq_zero (v0I s₀ yj)]
  have hgss_le:fss s₀ v4+K^2*Jg≤0:=z27 VU
    (by filter_upwards[Ioo_mem_nhds yj.1 yj.2] with x hx using v0I x hx) hgd2
  have v2y:IsLocalMax (fun y=>f s₀ y) v4:=X7 fun y=>by
    have h:=K3 s₀ vE y;dsimp only [g] at h;linarith
  have hftt_le:ftt s₀ v4≤0:=z27 v2y
    (X7 fun y=>hft s₀ yj y) (hftt s₀ yj v4)
  have hble:b s₀ v4*(K*Jg)≤yd*(K*Jg):=Qc (v4M s₀ vE v4) (mul_pos hK v1o).le;have hp:=ys s₀ yj v4
  rw[hgs0] at hp
  have hKe:0<K*Jg:=mul_pos hK v1o;have hEnn:=yQ s₀ v4
  have hKB:K^2*Jg-yd*(K*Jg)=K*Jg:=by dsimp only [K];ring
  linarith[show -b s₀ v4*(-K*Jg)=b s₀ v4*(K*Jg) by ring]
 have hg_le:g s₀ v4≤aM + ε := by
  rcases WH with rfl | rfl
  · simp only [g,v0R]
    have:exp (K*(-R-R))≤1:=exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · simp only [g,v0Q,sub_self,mul_zero,exp_zero,mul_one];linarith
 have hcur:=K3 s hs t;have:0 < ε * exp (K*(s-R)):=by positivity
 dsimp only [g] at hcur;linarith
private lemma z29 {R κ Λ Ya:ℝ} {y h U φ:ℝ→ℝ} (hR:0<R) (hκ : 0 < κ) (hΛ : 0 < Λ) (_hK₀:0≤Ya)
 (KZ:Q1 y (Icc (-R) R))
 (Yi:∀ s∈Icc (-R) R,0≤y s)
 (hyR:y R = κ⁻¹)
 (Ji:Q1 h (Icc (-R) R))
 (v4u:∀ s∈Icc (-R) R,h s ≤ -κ)
 (Yp:Q1 U (Icc (-R) R))
 (v4P:∀ s∈Icc (-R) R,0≤U s)
 (y3:Q1 φ (Icc (-R) R))
 (v1H:∀ s∈Icc (-R) R,0≤φ s)
 (v1T:∀ s∈Icc (-R) R,y s*U s≤1 + Λ * φ s*y s)
 (Yw:∫ s in (-R)..R,(φ s)^2≤Ya^2)
 (Wt:∀ s c,-R≤s→s≤c→c≤R →y s=exp (∫ σ in s..c,h σ)*y c +
   ∫ τ in s..c,exp (∫ σ in s..τ,h σ)*(y τ*U τ)) :
 ∀ s∈Icc (-R) R,y s≤(2:ℝ)^(Nat.floor (4 * Λ ^ 2*Ya^2 / κ)+4) * κ⁻¹ := by
 set ε2 := κ / (4 * Λ ^ 2);have hε2:0 < ε2:=by positivity
 have y7:∀ b c,-R≤b→b≤c→c≤R→(∫ τ in b..c,(φ τ)^2) ≤ ε2 →∀ s∈Icc b c,y s≤2*y c+2 * κ⁻¹ := by
  intro b c hb hbc hc hbc_int
  obtain⟨s_m,JD,Jl⟩:=isCompact_Icc.exists_isMaxOn ⟨c,hbc,le_rfl⟩ (KZ.mono (Icc_subset_Icc hb hc))
  set M:=y s_m;have v4V:0≤M:=Yi s_m ⟨X1 hb JD.1,X1 JD.2 hc⟩
  have yk:Icc s_m c⊆Icc (-R) R:=Icc_subset_Icc (X1 hb JD.1) hc
  have KN:∀ τ,s_m≤τ→τ≤c →exp (∫ σ in s_m..τ,h σ)≤exp (-κ * (τ-s_m)):=fun τ h1 h2=>by
   refine Xe.mpr ?_
   calc (∫ σ in s_m..τ,h σ)≤∫ _ in s_m..τ,(-κ):=Q9 h1
          (Q7 h1 (Ji.mono (Icc_subset_Icc (X1 hb JD.1) (X1 h2 hc))))
          Qa
          fun σ hσ=>v4u σ ⟨by linarith[hσ.1,JD.1],by linarith[hσ.2,JD.2]⟩
    _ = -κ * (τ-s_m):=by rw[QD,QR];ring
  have hec:Q0 (fun τ=>exp (-κ * (τ-s_m))):=by fun_prop
  have hsm_le:M≤y c + κ⁻¹ + (1/2:ℝ)*M:=by
   have hd:=Wt s_m c (X1 hb JD.1) JD.2 hc
   have ht1:exp (∫ σ in s_m..c,h σ)*y c≤y c:=by
    calc exp (∫ σ in s_m..c,h σ)*y c
     ≤ exp (-κ * (c-s_m))*y c:=Qc (KN c JD.2 le_rfl) (Yi c ⟨by linarith,hc⟩)
     _≤1*y c:=Qc
      (exp_le_one_iff.mpr (by nlinarith[sub_nonneg.mpr JD.2,hκ]))
      (Yi c ⟨by linarith,hc⟩)
     _=y c:=one_mul _
   have hlc:Q1 (fun τ=>exp (∫ σ in s_m..τ,h σ)*(y τ*U τ))
    (Icc s_m c):=by
    have K0:Q1 (fun τ=>∫ σ in s_m..τ,h σ) (Icc s_m c):=
     (intervalIntegral.continuousOn_primitive_interval
      (by rw[Qy JD.2];exact (Ji.mono yk).integrableOn_Icc)).mono
      (by rw[Qy JD.2])
    exact (Xm.comp_continuousOn K0).mul ((KZ.mono yk).mul (Yp.mono yk))
   have v1l:Q2 (fun τ=>exp (-κ * (τ-s_m))) Qu s_m c:=hec.intervalIntegrable s_m c
   have W7:Q2 (fun τ=>exp (-κ * (τ-s_m))*φ τ) Qu s_m c:=Q7 JD.2 (hec.continuousOn.mul (y3.mono yk))
   have ht2:(∫ τ in s_m..c,exp (∫ σ in s_m..τ,h σ)*(y τ*U τ)) ≤(∫ τ in s_m..c,exp (-κ * (τ-s_m))) +
    Λ * M*(∫ τ in s_m..c,exp (-κ * (τ-s_m))*φ τ):=by
    calc (∫ τ in s_m..c,exp (∫ σ in s_m..τ,h σ)*(y τ*U τ))
     ≤ ∫ τ in s_m..c,(exp (-κ * (τ-s_m)) +(Λ * M)*(exp (-κ * (τ-s_m))*φ τ)):=Q9 JD.2 (Q7 JD.2 hlc)
           (v1l.add (W7.const_mul (Λ * M))) fun τ hτ=>by
           have ZK:=yk hτ
           calc exp (∫ σ in s_m..τ,h σ)*(y τ*U τ)
            ≤ exp (-κ * (τ-s_m))*(y τ*U τ):=Qc (KN τ hτ.1 hτ.2) (QG (Yi τ ZK) (v4P τ ZK))
            _≤exp (-κ * (τ-s_m))*(1 + Λ * φ τ*y τ):=Qb (v1T τ ZK) (QS _).le
            _≤exp (-κ * (τ-s_m))*(1 + Λ * φ τ*M):=Qb
              (add_le_add_right (Qb (Jl ⟨X1 JD.1 hτ.1,hτ.2⟩) (QG hΛ.le (v1H τ ZK))) 1)
              (QS _).le
            _=_:=by ring
     _=_:=by
      rw[QB v1l (W7.const_mul (Λ * M)),Qz]
   have Zj:∀ μ>0,(∫ τ in s_m..c,exp (-μ*(τ-s_m)))≤μ⁻¹ :=fun μ hμ=>by
    have vh:∀ τ∈uIcc s_m c,Q3 (fun x => -(μ⁻¹ * exp (-μ*(x-s_m))))
      (exp (-μ*(τ-s_m))) τ:=fun τ _=>
     by
      have he:Q3 (fun x=>μ⁻¹ * exp (-μ*(x-s_m)))
       (-(exp (-μ*(τ-s_m)))) τ:=
       ((((Qn τ).sub_const s_m).const_mul (-μ)).exp.const_mul μ⁻¹).congr_deriv
        (by have:=hμ.ne';field_simp)
      exact he.neg.congr_deriv (neg_neg _)
    rw[Qq vh
     ((by fun_prop:Q0 fun τ=>exp (-μ*(τ-s_m))).intervalIntegrable _ _)]
    simp only [sub_self,mul_zero,exp_zero,mul_one,sub_neg_eq_add]
    linarith[mul_pos (inv_pos.mpr hμ) (QS (-μ*(c-s_m)))]
   have hcs : Λ * (∫ τ in s_m..c,exp (-κ * (τ-s_m))*φ τ)≤1/2:=by
    rw[←Qz]
    have he2c:Q0 (fun τ=>exp (-(2 * κ)*(τ-s_m))):=by fun_prop
    have hi_e:Q2 (fun τ=>(κ / 2)*exp (-(2 * κ)*(τ-s_m))) Qu s_m c:=
     (he2c.intervalIntegrable (μ:=Qu) s_m c).const_mul (κ / 2)
    have hi_p:Q2 (fun τ=>(Λ ^ 2/(2 * κ))*(φ τ)^2) Qu s_m c:=(Q7 JD.2
      ((Qi 2).comp_continuousOn (y3.mono yk))).const_mul (Λ ^ 2/(2 * κ))
    have hyoung:(∫ τ in s_m..c,Λ * (exp (-κ * (τ-s_m))*φ τ)) ≤
     (κ / 2)*(∫ τ in s_m..c,exp (-(2 * κ)*(τ-s_m))) +
     (Λ ^ 2/(2 * κ))*(∫ τ in s_m..c,(φ τ)^2):=by
     rw[←Qz,←Qz,←QB hi_e hi_p]
     refine Q9 JD.2 (W7.const_mul Λ) (hi_e.add hi_p) fun τ _ => ?_
     have hesq:(exp (-κ * (τ-s_m)))^2=exp (-(2 * κ)*(τ-s_m)):=by
      rw[←exp_nat_mul];congr 1;ring
     rw[←hesq]
     have:0≤(κ * exp (-κ * (τ-s_m)) - Λ * φ τ)^2:=Qg _
     have hk0:=hκ.ne'
     rw[show (κ / 2)*exp (-κ * (τ-s_m))^2+(Λ ^ 2/(2 * κ))*φ τ^2 =
      (κ ^ 2*exp (-κ * (τ-s_m))^2 + Λ ^ 2*φ τ^2)/(2 * κ) by field_simp,
      le_div_iff₀ (by positivity)]
     nlinarith
    have v0j:(∫ τ in s_m..c,(φ τ)^2) ≤ ε2:=by
     have i1:Q2 (fun τ=>(φ τ)^2) Qu b s_m:=Q7 JD.1
       ((Qi 2).comp_continuousOn (y3.mono (Icc_subset_Icc hb (X1 JD.2 hc))))
     have i2:Q2 (fun τ=>(φ τ)^2) Qu s_m c:=Q7 JD.2
       ((Qi 2).comp_continuousOn (y3.mono yk))
     have v3f:=Qr i1 i2;have Jh:0≤∫ τ in b..s_m,(φ τ)^2:=Qt JD.1 fun τ _=>Qg (φ τ)
     linarith
    have t1:(κ / 2)*(∫ τ in s_m..c,exp (-(2 * κ)*(τ-s_m)))≤1/4:=by
     calc (κ / 2)*(∫ τ in s_m..c,exp (-(2 * κ)*(τ-s_m)))
      ≤ (κ / 2)*(2 * κ)⁻¹ :=Qb (Zj (2 * κ) (by positivity)) (by positivity)
      _=1/4:=by have:=hκ.ne';field_simp;ring_nf
    have t2:(Λ ^ 2/(2 * κ))*(∫ τ in s_m..c,(φ τ)^2)≤1/8:=by
     calc (Λ ^ 2/(2 * κ))*(∫ τ in s_m..c,(φ τ)^2)
      ≤ (Λ ^ 2/(2 * κ)) * ε2:=Qb v0j (by positivity)
      _=1/8:=by dsimp only [ε2];have:=hκ.ne';have:=hΛ.ne';field_simp;ring_nf
    linarith
   have hmulM : Λ * M*(∫ τ in s_m..c,exp (-κ * (τ-s_m))*φ τ)≤(1/2:ℝ)*M:=by
    rw[show Λ * M*(∫ τ in s_m..c,exp (-κ * (τ-s_m))*φ τ) =
     (Λ * (∫ τ in s_m..c,exp (-κ * (τ-s_m))*φ τ))*M by ring]
    exact Qc hcs v4V
   linarith[Zj κ hκ]
  exact fun s hs=>by have hms:y s≤M:=Jl hs;linarith
 have K1:∀(k:ℕ) (c:ℝ),c∈Icc (-R) R →(∫ τ in (-R)..c,(φ τ)^2)≤(k:ℝ) * ε2 + ε2/2 →∀ s∈Icc (-R) c,
   y s≤(2:ℝ)^(k+1)*y c+((2:ℝ)^(k+2)-2) * κ⁻¹ := by
  intro k
  induction k with
  | zero=>
   intro c hc hint s hs
   have v4q:(∫ τ in (-R)..c,(φ τ)^2) ≤ ε2:=by push_cast at hint;linarith
   have h:=y7 (-R) c le_rfl hc.1 hc.2 v4q s hs;norm_num;linarith
  | succ k ih=>
   intro c hc hint
   have VQ:(2:ℝ)≤(2:ℝ)^(k+1+1):=X1 (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega:1≤k+2))
   have hp2:(2:ℝ)≤(2:ℝ)^(k+1+2)-2:=by
    have:(4:ℝ)≤(2:ℝ)^(k+3):=X1 (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega:2≤k+3))
    linarith
   by_cases hsmall:(∫ τ in (-R)..c,(φ τ)^2) ≤ ε2
   · intro s hs
     exact X1 (y7 (-R) c le_rfl hc.1 hc.2 hsmall s hs) (QJ (Qc VQ (Yi c hc))
       (Qc hp2 (inv_nonneg.mpr hκ.le)))
   · have v3e : ε2<∫ τ in (-R)..c,(φ τ)^2:=lt_of_not_ge hsmall
     have Ki:∀ p q,-R≤p→p≤q→q≤R →Q2 (fun τ=>(φ τ)^2) Qu p q:=fun p q hp hpq hq=>
      Q7 hpq ((Qi 2).comp_continuousOn (y3.mono (Icc_subset_Icc hp hq)))
     set F:ℝ→ℝ:=fun b=>∫ τ in b..c,(φ τ)^2
     have yY:Q1 F (Icc (-R) c):=by
      have Zg:Q1 (fun b=>∫ τ in (-R)..b,(φ τ)^2) (Icc (-R) c):=
       (intervalIntegral.continuousOn_primitive_interval (by
        rw[Qy hc.1]
        exact ((Qi 2).comp_continuousOn
         (y3.mono (Icc_subset_Icc le_rfl hc.2))).integrableOn_Icc)).mono
        (by rw[Qy hc.1])
      exact ((continuousOn_const (c:=∫ τ in (-R)..c,(φ τ)^2)).sub Zg).congr fun b hb=>by
       have v3f:=Qr
        (Ki (-R) b le_rfl hb.1 (X1 hb.2 hc.2))
        (Ki b c hb.1 hb.2 hc.2)
       change ∫ τ in b..c,(φ τ)^2=(∫ τ in (-R)..c,(φ τ)^2)-(∫ τ in (-R)..b,(φ τ)^2)
       linarith
     obtain⟨b,hb,hFb⟩:=intermediate_value_Icc' hc.1 yY
      ⟨by simp only [F,integral_same];exact hε2.le,v3e.le⟩
     have hbR:b∈Icc (-R) R:=⟨hb.1,X1 hb.2 hc.2⟩
     have hrem:(∫ τ in (-R)..b,(φ τ)^2)≤(k:ℝ) * ε2 + ε2/2:=by
      have v3f:=Qr
       (Ki (-R) b le_rfl hb.1 hbR.2) (Ki b c hb.1 hb.2 hc.2)
      dsimp only [F] at hFb;push_cast at hint;linarith
     have hyb:y b≤2*y c+2 * κ⁻¹ :=y7 b c hb.1 hb.2 hc.2 hFb.le b ⟨le_rfl,hb.2⟩;intro s hs
     by_cases hsb:b≤s
     · exact X1 (y7 b c hb.1 hb.2 hc.2 hFb.le s ⟨hsb,hs.2⟩)
        (QJ (Qc VQ (Yi c hc)) (Qc hp2 (inv_nonneg.mpr hκ.le)))
     · calc y s≤(2:ℝ)^(k+1)*y b+((2:ℝ)^(k+2)-2) * κ⁻¹ :=
             ih b hbR hrem s ⟨hs.1,(lt_of_not_ge hsb).le⟩
        _≤(2:ℝ)^(k+1)*(2*y c+2 * κ⁻¹)+((2:ℝ)^(k+2)-2) * κ⁻¹ :=by gcongr
        _=(2:ℝ)^(k+1+1)*y c+((2:ℝ)^(k+1+2)-2) * κ⁻¹ := by ring
 set N:=Nat.floor (4 * Λ ^ 2*Ya^2 / κ)
 have hN:Ya^2≤((N+1:ℕ):ℝ) * ε2 + ε2/2:=by
  have yc:4 * Λ ^ 2*Ya^2 / κ < (N:ℝ)+1:=Xu _;have JA:=Qc yc.le hε2.le
  have v0P:(4 * Λ ^ 2*Ya^2 / κ) * ε2=Ya^2:=by
   dsimp only [ε2];have:=hκ.ne';have:=hΛ.ne';field_simp
  rw[v0P] at JA;push_cast;linarith
 intro s hs
 have h:=K1 (N+1) R ⟨by linarith,le_rfl⟩ (X1 Yw hN) s hs
 rw[hyR] at h
 have hpow:(2:ℝ)^(N+2)+((2:ℝ)^(N+3)-2)≤(2:ℝ)^(N+4):=by
  have h2:(0:ℝ)≤(2:ℝ)^N:=by positivity
  linarith[show (2:ℝ)^(N+2)=4*(2:ℝ)^N by ring,show (2:ℝ)^(N+3)=8*(2:ℝ)^N by ring,
   show (2:ℝ)^(N+4)=16*(2:ℝ)^N by ring]
 calc y s≤((2:ℝ)^(N+2)+((2:ℝ)^(N+3)-2)) * κ⁻¹ := by linarith
  _≤(2:ℝ)^(N+4) * κ⁻¹ := Qc hpow (inv_nonneg.mpr hκ.le)
private lemma z2a {g g':ℝ→ℝ} (vA:Q0 g) (v0J:Q0 g') (hgd:∀ t,Q3 g (g' t) t)
 (v1f:∫ t in Q4..1,g t=0) :
 (∫ t in Q4..1,(g t)^2)≤∫ t in Q4..1,(g' t)^2:=by
 obtain⟨vL,Kq,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨0,le_rfl,Qd⟩ vA.continuousOn
 obtain⟨yw,Kp,Jl⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,Qd⟩ vA.continuousOn
 have hle0:g vL≤0:=by
  have:∫ _ in Q4..1,g vL≤∫ t in Q4..1,g t:=Q9 Qd intervalIntegrable_const
    (vA.intervalIntegrable 0 1) fun t ht=>hmin ht
  rw[v1f,QD,QR,sub_zero,one_mul] at this
  exact this
 have hge0:0≤g yw:=by
  have:∫ t in Q4..1,g t≤∫ _ in Q4..1,g yw:=Q9 Qd (vA.intervalIntegrable 0 1)
    Qa fun t ht=>Jl ht
  rw[v1f,QD,QR,sub_zero,one_mul] at this
  exact this
 obtain⟨v4,vv,v2M⟩:∃ v4∈Icc (0:ℝ) 1,g v4=0:=by
  rcases le_total vL yw with Yg | h21
  · obtain⟨v4,vv,h0⟩:=intermediate_value_Icc Yg
     (vA.continuousOn.mono (Icc_subset_Icc Kq.1 Kp.2)) ⟨hle0,hge0⟩
    exact⟨v4,⟨X1 Kq.1 vv.1,X1 vv.2 Kp.2⟩,h0⟩
  · obtain⟨v4,vv,h0⟩:=intermediate_value_Icc' h21
     (vA.continuousOn.mono (Icc_subset_Icc Kp.1 Kq.2)) ⟨hle0,hge0⟩
    exact⟨v4,⟨X1 Kp.1 vv.1,X1 vv.2 Kq.2⟩,h0⟩
 set L:=∫ y in Q4..1,|g' y|
 have yH:∀ t∈Icc (0:ℝ) 1,|g t| ≤ L:=fun t ht=>by
  have vh:g t=∫ y in v4..t,g' y:=by
   have h:=Qq (fun y _=>hgd y)
    (v0J.intervalIntegrable v4 t)
   rw[v2M,sub_zero] at h;exact h.symm
  have v0:∀ a b,0≤a→a≤b→b≤1→(∫ y in a..b,|g' y|)≤L:=fun a b ha yu hb=>by
   have hi:∀ p q,Q2 (fun y => |g' y|) Qu p q:=fun p q=>v0J.abs.intervalIntegrable p q
   have h1:=Qr (hi 0 a) (hi a 1);have h2:=Qr (hi a b) (hi b 1);dsimp only [L]
   linarith[intervalIntegral.integral_nonneg (μ:=Qu) ha fun y _=>Qh (g' y),
    intervalIntegral.integral_nonneg (μ:=Qu) (by linarith:b≤1) fun y _=>Qh (g' y)]
  rw[vh]
  rcases le_total v4 t with vd | vd
  · exact X1 (Qs vd) (v0 v4 t vv.1 vd ht.2)
  · rw[integral_symm,abs_neg]
    exact X1 (Qs vd) (v0 t v4 ht.1 vd vv.2)
 have hL2:L^2≤∫ y in Q4..1,(g' y)^2:=by
  have:∫ y in Q4..1,(|g' y| - L)^2≥0:=Qt Qd fun y _=>Qg _
  have JV:(fun y=>(|g' y| - L)^2)=fun y=>(g' y)^2+(-2*L) * |g' y| + L^2:=by
   ext y;rw[sub_sq,sq_abs];ring
  rw[JV] at this
  have i1:Q2 (fun y=>(g' y)^2) Qu 0 1:=(v0J.pow 2).intervalIntegrable 0 1
  have i2:Q2 (fun y=>(-2*L) * |g' y|) Qu 0 1:=(v0J.abs.intervalIntegrable 0 1).const_mul (-2*L)
  rw[QB (i1.add i2) Qa,QB i1 i2,Qz,QD,QR] at this
  dsimp only [L] at this ⊢;nlinarith
 calc (∫ t in Q4..1,(g t)^2)≤∫ _ in Q4..1,L^2:=Q9 Qd ((vA.pow 2).intervalIntegrable 0 1)
        Qa fun t ht=>by
        simpa[sq_abs] using X4 (Qh _) (yH t ht) 2
  _=L^2:=by simp
  _≤∫ t in Q4..1,(g' t)^2:=hL2
private lemma z2b {g:ℝ→ℝ}(vA:Q0 g) :
 (∫ t in Q4..1,|g t|) ≤ √(∫ t in Q4..1,(g t)^2):=by
 set L:=∫ t in Q4..1,|g t|;have hL:0≤L:=Qt Qd fun _ _=>Qh _
 have Jh:0≤∫ t in Q4..1,(|g t| - L)^2:=Qt Qd fun _ _=>Qg _
 have JV:(fun t=>(|g t| - L)^2)=fun t=>(g t)^2+(-2*L) * |g t| + L^2:=by
  ext t;rw[sub_sq,sq_abs];ring
 rw[JV] at Jh
 have i1:Q2 (fun t=>(g t)^2) Qu 0 1:=(vA.pow 2).intervalIntegrable 0 1
 have i2:Q2 (fun t=>(-2*L) * |g t|) Qu 0 1:=(vA.abs.intervalIntegrable 0 1).const_mul (-2*L)
 rw[QB (i1.add i2) Qa,QB i1 i2,Qz,QD,QR] at Jh
 exact le_sqrt_of_sq_le (by dsimp only [L] at Jh ⊢;nlinarith)
private lemma z2c {F:ℝ→ℝ→ℝ} {a b:ℝ}(yu:a≤b) (yY:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 (∫ s in a..b,∫ t in Q4..1,F s t)=∫ t in Q4..1,∫ s in a..b,F s t:=by
 simp_rw[integral_of_le yu,integral_of_le Qd]
 have hint:IntegrableOn (uncurry F) (Ioc a b ×ˢ Ioc (0:ℝ) 1)
  (volume.prod Qu):=
  (yY.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 rw[IntegrableOn,←Measure.prod_restrict] at hint
 exact MeasureTheory.integral_integral_swap hint
private lemma z2d {F:ℝ→ℝ→ℝ} {a b:ℝ} (yY:Q1 (uncurry F) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
 Q1 (fun s=>∫ t in Q4..1,F s t) (Icc a b):=by
 intro s hs
 rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
 intro ε hε
 have y2:=(isCompact_Icc.prod isCompact_Icc :
  IsCompact (Icc a b ×ˢ Icc (0:ℝ) 1)).uniformContinuousOn_of_continuous yY
 rw[Metric.uniformContinuousOn_iff] at y2
 obtain⟨δ,hδ,hdu⟩:=y2 (ε / 2) (QY hε)
 refine⟨δ,hδ,fun s' JE hss' => ?_⟩
 have hi:∀ x∈Icc a b,Q2 (fun t=>F x t) Qu 0 1:=fun x hx=>
  Q7 Qd (yY.comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
 rw[dist_eq,←QC (hi s' JE) (hi s hs)]
 have vd : |∫ t in Q4..1,(F s' t-F s t)| ≤ ε / 2:=by
  calc |∫ t in Q4..1,(F s' t-F s t)|
   ≤ ∫ t in Q4..1,|F s' t-F s t| :=Qs Qd
   _≤∫ _ in Q4..1,(ε / 2):=Q9 Qd
     ((hi s' JE).sub (hi s hs)).abs Qa fun t ht=>
     (hdu (s',t) ⟨JE,ht⟩ (s,t) ⟨hs,ht⟩ (by simpa[Prod.dist_eq] using hss')).le
   _ = ε / 2:=by simp
 linarith
private lemma z2e {f fs fss ft ftt E:ℝ→ℝ→ℝ} {vc v7:ℝ→ℝ} {s:ℝ} (v2X:v7 s=∫ t in Q4..1,fs s t)
 (ZE:Q1 (fun t=>f s t) (Icc (0:ℝ) 1))
 (y4:Q1 (fun t=>fs s t) (Icc (0:ℝ) 1))
 (Wj:Q1 (fun t=>fss s t) (Icc (0:ℝ) 1))
 (vh:Q1 (fun t=>ft s t) (Icc (0:ℝ) 1))
 (Wi:Q1 (fun t=>ftt s t) (Icc (0:ℝ) 1))
 (hEc:Q1 (fun t=>E s t) (Icc (0:ℝ) 1))
 (vD:∀ t,Q3 (fun y=>f s y) (ft s t) t)
 (yl:∀ t,Q3 (fun y=>ft s y) (ftt s t) t)
 (hf_p:f s 1=f s 0) (v4x:ft s 1=ft s 0)
 (ys:∀ t,fss s t+ftt s t-exp (f s t)*fs s t=E s t) :
 (∫ t in Q4..1,(ft s t)^2) ≤(∫ t in Q4..1,((1/4:ℝ)*(f s t-vc s)^2 +
   2*(exp (f s t)*fs s t)^2+2*(E s t)^2)) +
  (∫ t in Q4..1,((fs s t-v7 s)*fs s t+(f s t-vc s)*fss s t)):=by
 have VF:Q1 (fun t=>f s t-vc s) (Icc (0:ℝ) 1):=ZE.sub Ql
 have ifs:Q2 (fun t=>fs s t) Qu 0 1:=Q7 Qd y4
 have W6:Q2 (fun t=>(fs s t-v7 s)*fs s t) Qu 0 1:=Q7 Qd ((y4.sub Ql).mul y4)
 have Jh:0≤∫ t in Q4..1,(fs s t-v7 s)*fs s t:=by
  have iB:Q2 (fun t=>(fs s t-v7 s)*v7 s) Qu 0 1:=(ifs.sub Qa).mul_const _
  have h0:(∫ t in Q4..1,(fs s t-v7 s)*v7 s)=0:=by
   rw[intervalIntegral.integral_mul_const,QC ifs Qa,←v2X];simp
  have hsub0:(∫ t in Q4..1,(fs s t-v7 s)*fs s t) -
   (∫ t in Q4..1,(fs s t-v7 s)*v7 s) =
   ∫ t in Q4..1,(fs s t-v7 s)^2:=
   (QC W6 iB).symm.trans
    (QA fun t _=>by ring)
  have hge:0≤∫ t in Q4..1,(fs s t-v7 s)^2:=Qt Qd fun _ _=>Qg _
  linarith
 have v0D:Q2 (fun t=>(ft s t)^2+(f s t-vc s)*ftt s t) Qu 0 1:=Q7 Qd ((vh.pow 2).add (VF.mul Wi))
 have yr:(∫ t in Q4..1,((ft s t)^2+(f s t-vc s)*ftt s t))=0:=by
  rw[integral_eq_sub_of_hasDerivAt (f:=fun y=>(f s y-vc s)*ft s y)
   (fun t _=>(((vD t).sub_const (vc s)).mul (yl t)).congr_deriv (by ring)) v0D]
  simp[hf_p,v4x]
 have v2H:Q2
  (fun t=>(fs s t-v7 s)*fs s t+(f s t-vc s)*fss s t) Qu 0 1:=
  Q7 Qd (((y4.sub Ql).mul y4).add (VF.mul Wj))
 have v1k:Q2 (fun t=>(ft s t)^2) Qu 0 1:=Q7 Qd (vh.pow 2)
 have v1i:Q2 (fun t=>(1/4:ℝ)*(f s t-vc s)^2 +2*(exp (f s t)*fs s t)^2+2*(E s t)^2) Qu 0 1:=Q7 Qd
   (((Ql.mul (VF.pow 2)).add (Ql.mul (((Xm.comp_continuousOn ZE).mul y4).pow 2))).add
    (Ql.mul (hEc.pow 2)))
 have yH:=Q9 Qd (v1k.add W6)
  (v1i.add (v2H.add v0D)) fun t _=>by
   have hp:=ys t
   nlinarith[Qg ((1/2:ℝ)*(f s t-vc s)+(exp (f s t)*fs s t+E s t)),Qg (exp (f s t)*fs s t-E s t),
    show (f s t-vc s)*fss s t+(f s t-vc s)*ftt s t =(f s t-vc s)*(exp (f s t)*fs s t+E s t) by
     rw[←mul_add];congr 1;linarith]
 rw[QB v1k W6,QB v1i (v2H.add v0D),QB v2H v0D,yr,add_zero] at yH
 linarith
private lemma z2f {E f fs fss ft ftt:ℝ→ℝ→ℝ}
 {aM aP R yd yn:ℝ}(hR:0<R) (_hB₁:0≤yd) (_hB₂:0≤yn)
 (hf:z24 E aM aP R f)
 (Zz:Q1 (uncurry E) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (vI:Q1 (uncurry fs) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (JT:Q1 (uncurry fss) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (vh:Q1 (uncurry ft) (Icc (-R) R ×ˢ univ))
 (yy:Q1 (uncurry ftt) (Icc (-R) R ×ˢ Icc (0:ℝ) 1))
 (vw:∀ s∈Icc (-R) R,∀ t,HasDerivWithinAt (fun x=>f x t) (fs s t) (Icc (-R) R) s)
 (vM:∀ s∈Icc (-R) R,∀ t,HasDerivWithinAt (fun x=>fs x t) (fss s t) (Icc (-R) R) s)
 (vD:∀ s∈Icc (-R) R,∀ t,Q3 (fun y=>f s y) (ft s t) t)
 (yl:∀ s∈Icc (-R) R,∀ t,Q3 (fun y=>ft s y) (ftt s t) t)
 (Ja:∀ s∈Icc (-R) R,∀ t,ft s (t+1)=ft s t)
 (ys:∀ s∈Icc (-R) R,∀ t,fss s t+ftt s t-exp (f s t)*fs s t=E s t)
 (Ws:(∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*fs s t)^2)≤yd)
 (hE_en:(∫ s in (-R)..R,∫ t in Q4..1,(E s t)^2)≤yn)
 (vc v7:ℝ→ℝ)
 (V9:∀ s,vc s=∫ t in Q4..1,f s t)
 (K5:∀ s,v7 s=∫ t in Q4..1,fs s t)
 (vS:Q1 vc (Icc (-R) R))
 (yA:Q1 v7 (Icc (-R) R))
 (JI:vc (-R)=aM) (Jb:vc R=aP)
 (JH:∀ s∈Icc (-R) R,HasDerivWithinAt vc (v7 s) (Icc (-R) R) s) :
 (∫ s in (-R)..R,∫ t in Q4..1,(ft s t)^2)≤4*(yd+yn)+1 ∧
  (∫ s in (-R)..R,∫ t in Q4..1,(f s t-vc s)^2)≤4*(yd+yn)+1:=by
 have vp : -R≤R:=by linarith
 let Q:Set (ℝ × ℝ):=Icc (-R) R ×ˢ Icc (0:ℝ) 1
 have yI:Q1 (uncurry f) Q:=hf.cont_f.mono (Set.prod_mono_right (Set.subset_univ _))
 have KI:Q1 (uncurry ft) Q:=vh.mono (Set.prod_mono_right (Set.subset_univ _))
 let ftilde:ℝ→ℝ→ℝ:=fun s t=>f s t-vc s
 have JF:Q1 (uncurry ftilde) Q:=yI.sub (vS.comp continuousOn_fst fun p hp=>hp.1)
 have K4:∀ s∈Icc (-R) R,(∫ t in Q4..1,(ftilde s t)^2)≤∫ t in Q4..1,(ft s t)^2:=fun s hs=>by
  refine z2a (continuousOn_univ.mp ((hf.cont_f.comp (Ql.prodMk Qm) fun t _=>⟨hs,trivial⟩).sub Ql))
   (continuousOn_univ.mp (vh.comp (Ql.prodMk Qm) fun t _=>⟨hs,trivial⟩))
   (fun t=>(vD s hs t).sub_const (vc s)) ?_
  have if1:Q2 (fun t=>f s t) Qu 0 1:=Q7 Qd
    (yI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  dsimp only [ftilde];rw[QC if1 Qa,←V9 s];simp
 let g1:ℝ→ℝ→ℝ:=fun s t=>(fs s t-v7 s)*fs s t+ftilde s t*fss s t
 have v2O:Q1 (uncurry g1) Q:=((vI.sub (yA.comp continuousOn_fst fun p hp=>hp.1)).mul vI).add
   (JF.mul JT)
 have ye:(∫ s in (-R)..R,∫ t in Q4..1,g1 s t)=0:=by
  rw[z2c vp v2O]
  have h0:∀ t∈Icc (0:ℝ) 1,∫ s in (-R)..R,g1 s t=0:=fun t ht=>by
   have hg1i:Q2 (fun s=>g1 s t) volume (-R) R:=Q7 vp
     (v2O.comp (Qm.prodMk Ql) fun s hs=>⟨hs,ht⟩)
   have v0I:∀ s∈Icc (-R) R,HasDerivWithinAt (fun x=>ftilde x t*fs x t) (g1 s t) (Icc (-R) R) s:=
    fun s hs=>((vw s hs t).sub (JH s hs)).mul (vM s hs t)
   rw[z25 vp v0I hg1i]
   simp[ftilde,hf.bc_left,hf.bc_right,JI,Jb]
  rw[QA (by rwa [Qy Qd])];simp
 set FT2:=∫ s in (-R)..R,∫ t in Q4..1,(ft s t)^2
 have v1m:Q1 (uncurry (fun s t=>(ft s t)^2)) Q:=KI.pow 2
 have JG:Q1 (uncurry (fun s t=>(ftilde s t)^2)) Q:=JF.pow 2
 have v26:(∫ s in (-R)..R,∫ t in Q4..1,(ftilde s t)^2)≤FT2:=Q9 vp
   (Q7 vp (z2d JG))
   (Q7 vp (z2d v1m)) K4
 let rhsF:ℝ→ℝ→ℝ:=fun s t=>
  (1/4:ℝ)*(ftilde s t)^2 +2*(exp (f s t)*fs s t)^2+2*(E s t)^2
 have K8:Q1 (uncurry
  (fun s t=>(exp (f s t)*fs s t)^2)) Q:=
  ((Xm.comp_continuousOn yI).mul vI).pow 2
 have WE:Q1 (uncurry (fun s t=>(E s t)^2)) Q:=Zz.pow 2
 have v2f:Q1 (uncurry rhsF) Q:=((Ql.mul JG).add (Ql.mul K8)).add
   (Ql.mul WE)
 have v2c:∀ s∈Icc (-R) R,(∫ t in Q4..1,(ft s t)^2) ≤
   (∫ t in Q4..1,rhsF s t)+(∫ t in Q4..1,g1 s t):=fun s hs=>
  z2e (K5 s) (yI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩) (vI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   (JT.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   (KI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   (yy.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   (Zz.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
   (vD s hs) (yl s hs)
   (by simpa only [zero_add] using hf.periodic s 0)
   (by simpa only [zero_add] using Ja s hs 0) (ys s hs)
 have step1:FT2≤(∫ s in (-R)..R,∫ t in Q4..1,rhsF s t) +(∫ s in (-R)..R,∫ t in Q4..1,g1 s t):=by
  have ir:Q2 (fun s=>∫ t in Q4..1,rhsF s t) volume (-R) R:=Q7 vp (z2d v2f)
  have ig:Q2 (fun s=>∫ t in Q4..1,g1 s t) volume (-R) R:=Q7 vp (z2d v2O)
  rw[←QB ir ig]
  exact Q9 vp (Q7 vp (z2d v1m)) (ir.add ig) v2c
 rw[ye,add_zero] at step1
 have hsp_s:∀ s∈Icc (-R) R,(∫ t in Q4..1,rhsF s t) =(1/4:ℝ)*(∫ t in Q4..1,(ftilde s t)^2) +
  2*(∫ t in Q4..1,(exp (f s t)*fs s t)^2) +
  2*(∫ t in Q4..1,(E s t)^2):=fun s hs=>by
  have j1:Q2 (fun t=>(ftilde s t)^2) Qu 0 1:=Q7 Qd
    (JG.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  have j2:Q2 (fun t=>(exp (f s t)*fs s t)^2) Qu 0 1:=Q7 Qd
    (K8.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  have j3:Q2 (fun t=>(E s t)^2) Qu 0 1:=Q7 Qd
    (WE.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  dsimp only [rhsF]
  rw[QB ((j1.const_mul _).add (j2.const_mul _)) (j3.const_mul _),
   QB (j1.const_mul _) (j2.const_mul _),
   Qz,Qz,
   Qz]
 have i1:Q2 (fun s=>∫ t in Q4..1,(ftilde s t)^2) volume (-R) R:=Q7 vp (z2d JG)
 have i2:Q2
  (fun s=>∫ t in Q4..1,(exp (f s t)*fs s t)^2) volume (-R) R:=
  Q7 vp (z2d K8)
 have i3:Q2 (fun s=>∫ t in Q4..1,(E s t)^2) volume (-R) R:=Q7 vp (z2d WE)
 have ZU:(∫ s in (-R)..R,∫ t in Q4..1,rhsF s t) =
  (1/4:ℝ)*(∫ s in (-R)..R,∫ t in Q4..1,(ftilde s t)^2) +
  2*(∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*fs s t)^2) +
  2*(∫ s in (-R)..R,∫ t in Q4..1,(E s t)^2):=by
  rw[QA (by rwa [Qy vp]),QB ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
   QB (i1.const_mul _) (i2.const_mul _),
   Qz,Qz,
   Qz]
 have Jh:0≤(∫ s in (-R)..R,∫ t in Q4..1,(ftilde s t)^2):=Qt vp fun _ _=>Qt Qd fun _ _=>Qg _
 constructor <;> linarith
private lemma z2g {E:ℝ→ℝ→ℝ} {aM aP E2:ℝ} (ha:aP≤aM) (hE2:0≤E2) (hEc:Q0 (uncurry E))
 (yQ:∀ s t,0≤E s t)
 (ZA:∀ a b:ℝ,a≤b →(∫ σ in a..b,∫ t in Q4..1,E σ t)≤exp aM-exp aP)
 (KV:∀ R:ℝ,0<R →(∫ s in (-R)..R,∫ t in Q4..1,(E s t)^2)≤E2) :
 ∃ Jt vB Yh:ℝ,0≤Jt∧0<vB∧0<Yh ∧∀{R:ℝ} {f:ℝ→ℝ→ℝ},1≤R →z24 E aM aP R f →
   (∀ s∈Icc (-R) R,∀ t,f s t≤aM) →
   (∃ η∈Icc (0:ℝ) Jt,∀ s∈Icc (-R) R,(∫ t in Q4..1,deriv (fun x=>f x t) s) =if s∈Ioo (-R) R then
       (∫ t in Q4..1,exp (f s t))-exp aM-η +(∫ σ in (-R)..s,∫ t in Q4..1,E σ t)
      else (∫ t in Q4..1,deriv (fun x=>f x t) s)) ∧
   (∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*deriv (fun x=>f x t) s)^2)≤vB ∧
   (∫ s in (-R)..R,∫ t in Q4..1,(deriv (fun y=>f s y) t)^2)≤vB ∧
   (∫ s in (-R)..R,∫ t in Q4..1,(f s t-∫ y in Q4..1,f s y)^2)≤vB ∧
   (∀ s∈Icc (-R) R,|∫ t in Q4..1,f s t| ≤ Yh):=by
 set Jt:ℝ:=(exp aM-exp aP)+(aM-aP)/2
 have v1z:0≤Jt:=by
  have:exp aP≤exp aM:=Xe.mpr ha
  dsimp only [Jt];linarith
 set 𝓔₀:ℝ:=(1/2:ℝ)*(exp (2*aM)-exp (2*aP))+exp aM*Jt
 have h𝓔₀:0 ≤ 𝓔₀:=by
  have:exp (2*aP)≤exp (2*aM):=Xe.mpr (by linarith)
  dsimp only [𝓔₀];positivity
 set vB:ℝ:=4*(exp aM * 𝓔₀+E2)+1;have Ys:0<vB:=by dsimp only [vB];positivity
 set Ya:ℝ:=sqrt vB;set Ymax:ℝ:=(2:ℝ)^(Nat.floor (4*(exp aM)^2*Ya^2/exp aP)+4)*(exp aP)⁻¹
 have hYmax:0<Ymax:=by dsimp only [Ymax];positivity
 set Yh:ℝ:=max |aM| |log Ymax| + 1;have v00:0<Yh:=by dsimp only [Yh];positivity
 refine⟨Jt,vB,Yh,v1z,Ys,v00,fun {R f} hR1 hf Jc => ?_⟩
 have hR:0<R:=by linarith
 have vp : -R≤R:=by linarith
 obtain⟨fs,y4,vw,fss,Wj,vM,ft,ftt,vh,Wi,vD,yl,ys⟩:=hf.cont_fs
 set Q:Set (ℝ × ℝ):=Icc (-R) R ×ˢ Icc (0:ℝ) 1
 have Zr:Q⊆Icc (-R) R ×ˢ univ:=Set.prod_mono_right (Set.subset_univ _);have yI:=hf.cont_f.mono Zr
 have vI:=y4.mono Zr;have JT:=Wj.mono Zr;have KI:=vh.mono Zr;have yy:=Wi.mono Zr
 have Zz:Q1 (uncurry E) Q:=hEc.continuousOn
 have Ja:∀ s∈Icc (-R) R,∀ t,ft s (t+1)=ft s t:=fun s hs t=>by
  have h1:Q3 (fun y=>f s (y+1)) (ft s (t+1)) t:=by
   exact (HasDerivAt.comp (h₂:=f s) t (vD s hs (t+1)) ((Qn t).add_const 1)).congr_deriv (mul_one _)
  have heq:(fun y=>f s (y+1))=f s:=funext (hf.periodic s)
  rw[heq] at h1;exact h1.unique (vD s hs t)
 have V7:∀ s∈Icc (-R) R,∫ t in Q4..1,ftt s t=0:=fun s hs=>by
  rw[Qq (fun t _=>yl s hs t) (Q7 Qd (yy.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))]
  have:=Ja s hs 0;simp only [zero_add] at this;linarith
 set vc:ℝ→ℝ:=fun s=>∫ t in Q4..1,f s t
 set v7:ℝ→ℝ:=fun s=>∫ t in Q4..1,fs s t
 set U:ℝ→ℝ:=fun s=>∫ t in Q4..1,exp (f s t)
 set vb:ℝ→ℝ:=fun s=>∫ t in Q4..1,E s t
 set η:ℝ := -v7 (-R);have vS:Q1 vc (Icc (-R) R):=z2d yI;have yA:Q1 v7 (Icc (-R) R):=z2d vI
 have Yp:Q1 U (Icc (-R) R):=z2d (Xm.comp_continuousOn yI);have YU:Q1 vb (Icc (-R) R):=z2d Zz
 have JI:vc (-R)=aM:=by simp[vc,hf.bc_left]
 have Jb:vc R=aP:=by simp[vc,hf.bc_right]
 have hU_L:U (-R)=exp aM:=by simp[U,hf.bc_left]
 have hU_R:U R=exp aP:=by simp[U,hf.bc_right]
 have WR:∀ s∈Icc (-R) R,0≤U s∧U s≤exp aM:=fun s hs=>
  ⟨Qt Qd fun t _=>(QS _).le,by
   calc U s≤∫ _ in Q4..1,exp aM:=Q9 Qd
          (Q7 Qd ((Xm.comp_continuousOn yI).comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))
          Qa fun t _=>Xe.mpr (Jc s hs t)
    _=exp aM:=by simp⟩
 have JL:0≤η:=by
  have hfsL:∀ t,fs (-R) t≤0:=fun t=>by
   have hd:HasDerivWithinAt (fun z=>f z t) (fs (-R) t) (Ioo (-R) R) (-R):=
    (vw (-R) ⟨le_rfl,vp⟩ t).mono Ioo_subset_Icc_self
   have v2b:=(hasDerivWithinAt_iff_tendsto_slope' (fun h=>lt_irrefl _ h.1)).mp hd
   have vT:∀ᶠ x in nhdsWithin (-R) (Ioo (-R) R),slope (fun z=>f z t) (-R) x≤0:=
    eventually_nhdsWithin_of_forall fun x hx=>by
     rw[slope_def_field,hf.bc_left t]
     exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Jc x ⟨hx.1.le,hx.2.le⟩ t)) (by linarith[hx.1])
   have Yb:(nhdsWithin (-R) (Ioo (-R) R)).NeBot:=nhdsWithin_neBot.mpr fun U hU=>by
     obtain⟨r,hr,hrb⟩:=Metric.mem_nhds_iff.mp hU
     set z := -R+min (r/2) R;have vi:0<min (r/2) R:=lt_min (QY hr) hR
     refine⟨z,hrb ?_,by dsimp[z];linarith,by dsimp[z];linarith[min_le_right (r/2) R]⟩
     rw[mem_ball,dist_eq,show z-(-R)=min (r/2) R by dsimp[z];ring,QQ vi]
     linarith[min_le_left (r/2) R]
   exact le_of_tendsto v2b vT
  have:v7 (-R)≤0:=by
   calc v7 (-R)≤∫ _ in Q4..1,(0:ℝ):=Q9 Qd
          (Q7 Qd (vI.comp (Ql.prodMk Qm) fun t ht=>⟨⟨le_rfl,vp⟩,ht⟩))
          Qa fun t _=>hfsL t
    _=0:=by simp
  dsimp only [η];linarith
 have Jo:∀ s∈Icc (-R) R,vc s-aM=∫ σ in (-R)..s,v7 σ:=fun s hs=>by
  have v0:Icc (-R) s⊆Icc (-R) R:=Icc_subset_Icc le_rfl hs.2
  have ifs1:Q2 (fun t=>f s t) Qu 0 1:=Q7 Qd
    (yI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  have ifs2:Q2 (fun t=>f (-R) t) Qu 0 1:=Q7 Qd
    (yI.comp (Ql.prodMk Qm) fun t ht=>⟨⟨le_rfl,vp⟩,ht⟩)
  rw[←JI];dsimp only [vc];rw[←QC ifs1 ifs2]
  have h1:∀ t∈Icc (0:ℝ) 1,f s t-f (-R) t=∫ σ in (-R)..s,fs σ t:=fun t ht=>
   (z25 hs.1 (fun σ hσ=>(vw σ (v0 hσ) t).mono v0) (Q7 hs.1
     (vI.comp (Qm.prodMk Ql) fun σ hσ=>⟨v0 hσ,ht⟩))).symm
  rw[QA (by rwa [Qy Qd])]
  exact (z2c hs.1 (vI.mono (Set.prod_mono_left v0))).symm
 have KK:∀ s∈Icc (-R) R,v7 s-U s = -exp aM-η+∫ σ in (-R)..s,vb σ:=fun s hs=>by
  have v0:Icc (-R) s⊆Icc (-R) R:=Icc_subset_Icc le_rfl hs.2
  set Jf:ℝ→ℝ→ℝ:=fun σ t=>fs σ t-exp (f σ t)
  have hJfc:Q1 (uncurry Jf) Q:=vI.sub (Xm.comp_continuousOn yI)
  have h1:∀ t∈Icc (0:ℝ) 1,Jf s t-Jf (-R) t=∫ σ in (-R)..s,(E σ t-ftt σ t):=fun t ht=>by
   have hEi:Q2 (fun σ=>E σ t-ftt σ t) volume (-R) s:=Q7 hs.1
     ((Zz.sub yy).comp (Qm.prodMk Ql) fun σ hσ=>⟨v0 hσ,ht⟩)
   refine (z25 (f:=fun σ=>Jf σ t) hs.1 (fun σ hσ => ?_) hEi).symm
   have ZL:=v0 hσ
   have hd:HasDerivWithinAt (fun x=>Jf x t)
    (fss σ t-exp (f σ t)*fs σ t) (Icc (-R) R) σ:=
    (vM σ ZL t).sub ((vw σ ZL t).exp)
   exact (hd.mono v0).congr_deriv (by linarith[ys σ ZL t])
  have hi_s:Q2 (fun t=>Jf s t) Qu 0 1:=Q7 Qd
   (hJfc.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
  have hi_L:Q2 (fun t=>Jf (-R) t) Qu 0 1:=Q7 Qd
   (hJfc.comp (Ql.prodMk Qm) fun t ht=>⟨⟨le_rfl,vp⟩,ht⟩)
  have hLHS:(∫ t in Q4..1,(Jf s t-Jf (-R) t)) =(v7 s-U s)-(-η-exp aM):=by
   have i_fs:∀ x∈Icc (-R) R,Q2 (fun t=>fs x t) Qu 0 1:=fun x hx=>Q7 Qd
     (vI.comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
   have i_ef:∀ x∈Icc (-R) R,Q2 (fun t=>exp (f x t)) Qu 0 1:=fun x hx=>Q7 Qd
     ((Xm.comp_continuousOn yI).comp (Ql.prodMk Qm) fun t ht=>⟨hx,ht⟩)
   rw[QC hi_s hi_L]
   dsimp only [Jf]
   rw[QC (i_fs s hs) (i_ef s hs),QC (i_fs (-R) ⟨le_rfl,vp⟩) (i_ef (-R) ⟨le_rfl,vp⟩)]
   change (v7 s-U s)-(v7 (-R)-U (-R))=_
   rw[hU_L];dsimp only [η];ring
  have hRHS:(∫ t in Q4..1,∫ σ in (-R)..s,(E σ t-ftt σ t)) =∫ σ in (-R)..s,vb σ:=by
   rw[←z2c (F:=fun σ t=>E σ t-ftt σ t) hs.1 ((Zz.sub yy).mono (Set.prod_mono_left v0))]
   refine QA fun σ hσ => ?_
   rw[Qy hs.1] at hσ
   have ZL:=v0 hσ
   have hiE:Q2 (fun t=>E σ t) Qu 0 1:=Q7 Qd
     (Zz.comp (Ql.prodMk Qm) fun t ht=>⟨ZL,ht⟩)
   have hiF:Q2 (fun t=>ftt σ t) Qu 0 1:=Q7 Qd
     (yy.comp (Ql.prodMk Qm) fun t ht=>⟨ZL,ht⟩)
   rw[QC hiE hiF,V7 σ ZL,sub_zero]
  have hmid:(∫ t in Q4..1,(Jf s t-Jf (-R) t)) =∫ t in Q4..1,∫ σ in (-R)..s,(E σ t-ftt σ t):=
   QA (by rwa [Qy Qd])
  linarith
 have Vx:η≤Jt:=by
  have yH:∀ s∈Icc (-R) R,v7 s≤(exp aM-exp aP)-η:=fun s hs=>by
   linarith[KK s hs,(WR s hs).2,ZA (-R) s hs.1]
  have hint:aP-aM≤2*R*((exp aM-exp aP)-η):=by
   have:=Jo R ⟨vp,le_rfl⟩
   rw[Jb] at this;rw[this]
   calc (∫ σ in (-R)..R,v7 σ)
    ≤ ∫ _ in (-R)..R,((exp aM-exp aP)-η):=Q9 vp (Q7 vp yA) Qa yH
    _=2*R*((exp aM-exp aP)-η):=by
     rw[QD,QR];ring
  have hdiv:η≤(exp aM-exp aP)+(aM-aP)/(2*R):=by
   have h2R:0<2*R:=by linarith
   rw[add_comm,←sub_le_iff_le_add,le_div_iff₀ h2R];linarith
  have hleR:(aM-aP)/(2*R)≤(aM-aP)/2:=
   div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  dsimp only [Jt];linarith
 have Wm:v7 R≤0:=by
  have hfR:=KK R ⟨vp,le_rfl⟩;rw[hU_R] at hfR
  linarith[ZA (-R) R vp,JL]
 have yz:∀ s∈Ioo (-R) R,∀ t,deriv (fun x=>f x t) s=fs s t:=fun s hs t=>
  ((vw s ⟨hs.1.le,hs.2.le⟩ t).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
 have v2S:∀ s∈Icc (-R) R,∀ t,deriv (fun y=>f s y) t=ft s t:=fun s hs t=>(vD s hs t).deriv
 have Ws:(∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*fs s t)^2) ≤exp aM * 𝓔₀:=by
  set ef:ℝ→ℝ→ℝ:=fun s t=>exp (f s t)
  have Jw:Q1 (uncurry ef) Q:=Xm.comp_continuousOn yI
  set A1:ℝ→ℝ→ℝ:=fun s t=>ef s t*(fs s t)^2+ef s t*(fss s t-ef s t*fs s t)
  set A2:ℝ→ℝ→ℝ:=fun s t=>ef s t*(ft s t)^2+ef s t*ftt s t
  have v09:Q1 (uncurry A1) Q:=(Jw.mul ((Qi 2).comp_continuousOn vI)).add
    (Jw.mul (JT.sub (Jw.mul vI)))
  have v15:Q1 (uncurry A2) Q:=(Jw.mul ((Qi 2).comp_continuousOn KI)).add (Jw.mul yy)
  have Yl:(∫ s in (-R)..R,∫ t in Q4..1,A1 s t) ≤ 𝓔₀:=by
   rw[z2c vp v09]
   have hftc1:∀ t∈Icc (0:ℝ) 1,(∫ s in (-R)..R,A1 s t) =(exp aP*fs R t-(1/2:ℝ)*exp (2*aP)) -
    (exp aM*fs (-R) t-(1/2:ℝ)*exp (2*aM)):=fun t ht=>by
    set P:ℝ→ℝ:=fun s=>ef s t*fs s t-(1/2:ℝ)*exp (2*f s t)
    have hPd:∀ s∈Icc (-R) R,HasDerivWithinAt P (A1 s t) (Icc (-R) R) s:=fun s hs=>by
     have JX:=((vw s hs t).exp).mul (vM s hs t)
     have YL:=(((vw s hs t).const_mul 2).exp).const_mul (1/2:ℝ);refine (JX.sub YL).congr_deriv ?_
     have he2:exp (2*f s t)=ef s t*ef s t:=by
      dsimp only [ef];rw[←exp_add,two_mul]
     dsimp only [A1,ef] at he2 ⊢;rw[he2];ring
    rw[z25 vp hPd (Q7 vp (v09.comp (Qm.prodMk Ql) fun s hs=>⟨hs,ht⟩))]
    simp only [P,ef,hf.bc_left t,hf.bc_right t]
   rw[QA (by rwa [Qy Qd])]
   have iR:Q2 (fun t=>fs R t) Qu 0 1:=Q7 Qd
     (vI.comp (Ql.prodMk Qm) fun t ht=>⟨⟨vp,le_rfl⟩,ht⟩)
   have iL:Q2 (fun t=>fs (-R) t) Qu 0 1:=Q7 Qd
     (vI.comp (Ql.prodMk Qm) fun t ht=>⟨⟨le_rfl,vp⟩,ht⟩)
   have hval:(∫ t in Q4..1,((exp aP*fs R t-(1/2:ℝ)*exp (2*aP)) -
     (exp aM*fs (-R) t-(1/2:ℝ)*exp (2*aM)))) =
    exp aP*v7 R+exp aM*η +(1/2:ℝ)*(exp (2*aM)-exp (2*aP)):=by
    have tR:(∫ t in Q4..1,(exp aP*fs R t-(1/2:ℝ)*exp (2*aP))) =exp aP*v7 R-(1/2:ℝ)*exp (2*aP):=by
     rw[QC (iR.const_mul _) Qa,Qz,QD,QR];ring
    have tL:(∫ t in Q4..1,(exp aM*fs (-R) t-(1/2:ℝ)*exp (2*aM))) =
     exp aM*v7 (-R)-(1/2:ℝ)*exp (2*aM):=by
     rw[QC (iL.const_mul _) Qa,Qz,QD,QR];ring
    rw[QC ((iR.const_mul _).sub Qa) ((iL.const_mul _).sub Qa),tR,tL]
    dsimp only [η];ring
   rw[hval]
   have h1:exp aP*v7 R≤0:=mul_nonpos_of_nonneg_of_nonpos (QS aP).le Wm
   have h2:exp aM*η≤exp aM*Jt:=Qb Vx (QS aM).le;dsimp only [𝓔₀];linarith
  have KD:∀ s∈Icc (-R) R,∫ t in Q4..1,A2 s t=0:=fun s hs=>by
   have hd:∀ t∈uIcc (0:ℝ) 1,Q3 (fun y=>ef s y*ft s y) (A2 s t) t:=fun t _=>
    (((vD s hs t).exp).mul (yl s hs t)).congr_deriv (by dsimp only [A2,ef];ring)
   rw[Qq hd (Q7 Qd (v15.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))]
   have p1:=hf.periodic s 0;have p2:=Ja s hs 0;simp only [zero_add] at p1 p2;simp[ef,p1,p2]
  have hef1:(∫ s in (-R)..R,∫ t in Q4..1,ef s t*(fs s t)^2) ≤ 𝓔₀:=by
   have hLc:Q1 (uncurry (fun s t=>ef s t*(fs s t)^2)) Q:=Jw.mul ((Qi 2).comp_continuousOn vI)
   calc (∫ s in (-R)..R,∫ t in Q4..1,ef s t*(fs s t)^2)
    ≤ ∫ s in (-R)..R,((∫ t in Q4..1,A1 s t)+(∫ t in Q4..1,A2 s t)):=Q9 vp (Q7 vp (z2d hLc))
          ((Q7 vp (z2d v09)).add (Q7 vp (z2d v15)))
          fun s hs=>by
           have ia1:Q2 (fun t=>A1 s t) Qu 0 1:=Q7 Qd
             (v09.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
           have ia2:Q2 (fun t=>A2 s t) Qu 0 1:=Q7 Qd
             (v15.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
           rw[←QB ia1 ia2]
           refine Q9 Qd (Q7 Qd (hLc.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)) (Q7 Qd
             ((v09.add v15).comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)) fun t _ => ?_
           have heq:A1 s t+A2 s t =ef s t*(fs s t)^2+ef s t*(ft s t)^2+ef s t*E s t:=by
            have hp:=ys s hs t;dsimp only [A1,A2]
            calc ef s t*(fs s t)^2+ef s t*(fss s t-ef s t*fs s t) +
                  (ef s t*(ft s t)^2+ef s t*ftt s t)
             = ef s t*(fs s t)^2+ef s t*(ft s t)^2 +ef s t*(fss s t+ftt s t-ef s t*fs s t):=by ring
             _=_:=by rw[hp]
           change ef s t*(fs s t)^2≤A1 s t+A2 s t;rw[heq]
           have vi:0<ef s t:=QS _;have hEn:=yQ s t;nlinarith[Qg (ft s t)]
    _=∫ s in (-R)..R,∫ t in Q4..1,A1 s t:=QA fun s hs=>by
      rw[Qy vp] at hs;rw[KD s hs,add_zero]
    _ ≤ 𝓔₀:=Yl
  have hL2c:Q1 (uncurry (fun s t=>(ef s t*fs s t)^2)) Q:=(Qi 2).comp_continuousOn (Jw.mul vI)
  have hL1c:Q1 (uncurry (fun s t=>ef s t*(fs s t)^2)) Q:=Jw.mul ((Qi 2).comp_continuousOn vI)
  calc (∫ s in (-R)..R,∫ t in Q4..1,(ef s t*fs s t)^2)
   ≤ ∫ s in (-R)..R,exp aM*(∫ t in Q4..1,ef s t*(fs s t)^2):=Q9 vp (Q7 vp (z2d hL2c))
         ((Q7 vp (z2d hL1c)).const_mul _)
         fun s hs=>by
          rw[←Qz]
          exact Q9 Qd (Q7 Qd (hL2c.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)) ((Q7 Qd
            (hL1c.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)).const_mul _)
           fun t _=>by
            rw[show (ef s t*fs s t)^2=ef s t*(ef s t*(fs s t)^2) by ring]
            exact Qc (Xe.mpr (Jc s hs t)) (QG (QS _).le (Qg _))
   _=exp aM*(∫ s in (-R)..R,∫ t in Q4..1,ef s t*(fs s t)^2):=Qz _ _
   _≤exp aM * 𝓔₀:=Qb hef1 (QS aM).le
 have JH:∀ s∈Icc (-R) R,HasDerivWithinAt vc (v7 s) (Icc (-R) R) s:=fun s hs=>by
  have Zg:HasDerivWithinAt (fun x=>aM+∫ σ in (-R)..x,v7 σ) (v7 s)
   (Icc (-R) R) s:=by
   exact (z26 yA hs).const_add aM
  exact Zg.congr (fun x hx=>by linarith[Jo x hx]) (by linarith[Jo s hs])
 set ftilde:ℝ→ℝ→ℝ:=fun s t=>f s t-vc s
 have JF:Q1 (uncurry ftilde) Q:=yI.sub (vS.comp continuousOn_fst fun p hp=>hp.1)
 have YB:(∫ s in (-R)..R,∫ t in Q4..1,(ft s t)^2)≤vB ∧
  (∫ s in (-R)..R,∫ t in Q4..1,(ftilde s t)^2)≤vB:=
  z2f hR (QG (QS aM).le h𝓔₀) hE2 hf Zz vI JT vh yy vw vM vD yl Ja ys
   Ws (KV R hR) vc v7 (fun _=>rfl) (fun _=>rfl)
   vS yA JI Jb JH
 have Va:∀ s∈Icc (-R) R,|vc s| ≤ Yh:=by
  set y:ℝ→ℝ:=fun s=>exp (-vc s)
  set h:ℝ→ℝ:=fun s => -exp aM-η+∫ σ in (-R)..s,vb σ
  set φ:ℝ→ℝ:=fun s => √(∫ t in Q4..1,(ftilde s t)^2)
  have KZ:Q1 y (Icc (-R) R):=Xm.comp_continuousOn vS.neg
  have Ji:Q1 h (Icc (-R) R):=(continuousOn_const (c := -exp aM-η)).add
    ((intervalIntegral.continuousOn_primitive_interval
     (by rw[Qy vp];exact YU.integrableOn_Icc)).mono
     (by rw[Qy vp]))
  have v3Q:Q1 (fun s=>∫ t in Q4..1,(ftilde s t)^2) (Icc (-R) R):=z2d ((Qi 2).comp_continuousOn JF)
  have y3:Q1 φ (Icc (-R) R):=continuous_sqrt.comp_continuousOn v3Q
  have hyU:∀ s∈Icc (-R) R,y s*U s≤1+exp aM*φ s*y s:=fun s hs=>by
   dsimp only [U];rw[←Qz]
   have Wl:Q0 (fun t=>ftilde s t):=continuousOn_univ.mp
     ((hf.cont_f.comp (Ql.prodMk Qm) fun t _=>⟨hs,trivial⟩).sub Ql)
   have yH:∀ t∈Icc (0:ℝ) 1,y s*exp (f s t)≤1+(exp aM*y s) * |ftilde s t| := fun t _=>by
    by_cases Z0:vc s<f s t
    · obtain⟨ξ,hξ,JR⟩:=exists_deriv_eq_slope exp Z0
       Xm.continuousOn differentiable_exp.differentiableOn
      rw[Real.deriv_exp,eq_div_iff (sub_ne_zero.mpr Z0.ne')] at JR
      have v3S:exp ξ≤exp aM:=Xe.mpr (X1 hξ.2.le (Jc s hs t))
      have Jx:exp (f s t)≤exp (vc s)+exp aM * |ftilde s t| := by
       have WL:f s t-vc s = |ftilde s t| := (QQ (sub_pos.mpr Z0)).symm
       have hm:=Qc v3S (sub_pos.mpr Z0).le;rw[WL] at hm JR;linarith
      have JA:=Qb Jx (QS (-vc s)).le
      have h1:y s*exp (vc s)=1:=by
       dsimp only [y];rw[←exp_add,neg_add_cancel,exp_zero]
      linarith[show y s*(exp (vc s)+exp aM * |ftilde s t|) =
       y s*exp (vc s)+(exp aM*y s) * |ftilde s t| by ring]
    · have vd:y s*exp (f s t)≤1:=by
       dsimp only [y];rw[←exp_add]
       exact exp_le_one_iff.mpr (by linarith)
      have Jh:0≤(exp aM*y s) * |ftilde s t| :=QG (QG (QS _).le (QS _).le) (Qh _);linarith
   calc (∫ t in Q4..1,y s*exp (f s t))
    ≤ ∫ t in Q4..1,(1+(exp aM*y s) * |ftilde s t|):=Q9 Qd
          ((show Q2 (fun t=>exp (f s t)) Qu 0 1 from Q7 Qd ((Xm.comp_continuousOn yI).comp
             (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)).const_mul _)
          (Qa.add ((Wl.abs.intervalIntegrable 0 1).const_mul _)) yH
    _=1+(exp aM*y s)*(∫ t in Q4..1,|ftilde s t|):=by
     rw[QB intervalIntegrable_const ((Wl.abs.intervalIntegrable 0 1).const_mul _),Qz];simp
    _≤1+(exp aM*y s)*φ s:=by
     linarith[Qb (z2b Wl) (QG (QS aM).le (QS (-vc s)).le)]
    _=1+exp aM*φ s*y s:=by ring
  have Yw:(∫ s in (-R)..R,(φ s)^2)≤Ya^2:=by
   have heq:(∫ s in (-R)..R,(φ s)^2) =∫ s in (-R)..R,∫ t in Q4..1,(ftilde s t)^2:=
    QA fun s _=>sq_sqrt (Qt Qd fun _ _=>Qg _)
   rw[heq,sq_sqrt Ys.le];exact YB.2
  have hduh:∀ s c,-R≤s→s≤c→c≤R →y s=exp (∫ σ in s..c,h σ)*y c +
    ∫ τ in s..c,exp (∫ σ in s..τ,h σ)*(y τ*U τ):=
   fun s c hs Yd hc=>by
   have v0:Icc s c⊆Icc (-R) R:=Icc_subset_Icc hs hc;set H:ℝ→ℝ:=fun τ=>exp (∫ σ in s..τ,h σ)*y τ
   have v0w:Q1 (fun τ=>∫ σ in s..τ,h σ) (Icc s c):=
    (intervalIntegral.continuousOn_primitive_interval
     (by rw[Qy Yd];exact (Ji.mono v0).integrableOn_Icc)).mono
     (by rw[Qy Yd])
   have hHd:∀ τ∈Icc s c,HasDerivWithinAt H
    (-(exp (∫ σ in s..τ,h σ)*(y τ*U τ))) (Icc s c) τ:=fun τ hτ=>by
    have ZK:=v0 hτ
    have v33:HasDerivWithinAt (fun x=>∫ σ in s..x,h σ) (h τ) (Icc s c) τ:=z26 (Ji.mono v0) hτ
    have hd_y:HasDerivWithinAt y (y τ*(-v7 τ)) (Icc s c) τ:=(((JH τ ZK).mono v0).neg).exp
    refine (v33.exp.mul hd_y).congr_deriv ?_
    have hfl:h τ-v7 τ = -U τ:=by linarith[KK τ ZK]
    calc exp (∫ σ in s..τ,h σ)*h τ*y τ +exp (∫ σ in s..τ,h σ)*(y τ * -v7 τ)
     = exp (∫ σ in s..τ,h σ)*(y τ*(h τ-v7 τ)):=by ring
     _ = -(exp (∫ σ in s..τ,h σ)*(y τ*U τ)):=by rw[hfl];ring
   have V3:Q1 (fun τ=>exp (∫ σ in s..τ,h σ)*(y τ*U τ)) (Icc s c):=
    (Xm.comp_continuousOn v0w).mul ((KZ.mono v0).mul (Yp.mono v0))
   have vh:=z25 Yd hHd (Q7 Yd V3).neg;rw[intervalIntegral.integral_neg] at vh
   have hHs:H s=y s:=by simp[H]
   linarith
  have v3Y:=z29 hR (QS aP) (QS aM)
   (Xt _) KZ (fun s _=>(QS _).le)
   (by simp[y,Jb,exp_neg]) Ji
   (fun s hs=>by dsimp only [h];linarith[JL,ZA (-R) s hs.1])
   Yp (fun s hs=>(WR s hs).1) y3 (fun s _=>Xt _)
   hyU Yw hduh
  intro s hs
  have hhi:vc s≤aM:=by
   calc vc s≤∫ _ in Q4..1,aM:=Q9 Qd
          (Q7 Qd (yI.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩))
          Qa fun t _=>Jc s hs t
    _=aM:=by simp
  have hlo : -log Ymax≤vc s:=by
   have h1:=Real.log_le_log (QS (-vc s)) (v3Y s hs);rw[log_exp] at h1;linarith
  rw[abs_le]
  dsimp only [Yh]
  exact⟨by linarith[QO (log Ymax),QM |aM| |log Ymax|],by linarith[QO aM,QL |aM| |log Ymax|]⟩
 refine⟨⟨η,⟨JL,Vx⟩,fun s hs => ?_⟩,?_,?_,YB.2,Va⟩
 · split_ifs with YZ
   · have:(∫ t in Q4..1,deriv (fun x=>f x t) s)=v7 s:=QA fun t _=>yz s YZ t
     rw[this];linarith[KK s hs]
   · rfl
 · have heq:(∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*deriv (fun x=>f x t) s)^2) =
    ∫ s in (-R)..R,∫ t in Q4..1,(exp (f s t)*fs s t)^2:=by
    rw[integral_of_le vp,integral_of_le vp]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hR0:({R}:Set ℝ)ᶜ ∈ ae Qu:=mem_ae_iff.mpr (by rw[compl_compl];exact Real.volume_singleton)
    filter_upwards[hR0] with s Vm hs
    have YZ:s∈Ioo (-R) R:=⟨hs.1,lt_of_le_of_ne hs.2 (fun h=>Vm (Set.mem_singleton_iff.mpr h))⟩
    exact QA fun t _=>by rw[yz s YZ t]
   rw[heq];dsimp only [vB];linarith
 · have heq:(∫ s in (-R)..R,∫ t in Q4..1,(deriv (fun y=>f s y) t)^2) =
    ∫ s in (-R)..R,∫ t in Q4..1,(ft s t)^2:=
    QA fun s hs=>by
     rw[Qy vp] at hs
     exact QA fun t _=>by rw[v2S s hs t]
   rw[heq];exact YB.1
private lemma z2h {U:Set ℝ}(hU:IsOpen U) {h hs ht:ℝ→ℝ→ℝ} (hhsc:Q1 (uncurry hs) (U ×ˢ univ))
 (hhtc:Q1 (uncurry ht) (U ×ˢ univ))
 (hds:∀ s∈U,∀ t,Q3 (fun x=>h x t) (hs s t) s)
 (hdt:∀ s∈U,∀ t,Q3 (fun y=>h s y) (ht s t) t)
 {p:ℝ × ℝ}(hp:p∈U ×ˢ univ) :
 HasFDerivAt (uncurry h) (hs p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
   ht p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=by
 rw[hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
 intro ε hε
 obtain⟨r₀,v47,hrU⟩:=isOpen_iff.mp hU p.1 hp.1
 have hc1:ContinuousAt (uncurry hs) p:=hhsc.continuousAt ((hU.prod isOpen_univ).mem_nhds hp)
 have hc2:ContinuousAt (uncurry ht) p:=hhtc.continuousAt ((hU.prod isOpen_univ).mem_nhds hp)
 obtain⟨r₁,VL,Vf⟩:=continuousAt_iff.mp hc1 (ε / 2) (QY hε)
 obtain⟨r₂,Ky,hb2⟩:=continuousAt_iff.mp hc2 (ε / 2) (QY hε)
 set δ:=min r₀ (min r₁ r₂);have hδ:0<δ:=lt_min v47 (lt_min VL Ky)
 filter_upwards[Metric.ball_mem_nhds (0:ℝ × ℝ) hδ] with v hv
 have hv1 : |v.1| < δ:=by
  have : ‖v‖ < δ:=by simpa using hv
  exact X2 (QL |v.1| |v.2|) this
 have VC : |v.2| < δ:=by
  have : ‖v‖ < δ:=by simpa using hv
  exact X2 (QM |v.1| |v.2|) this
 have Ku:∀ x,|x-p.1| ≤ |v.1| → x∈U:=fun x hx=>
  hrU (by rw[mem_ball,dist_eq];exact X2 hx (X3 hv1 (min_le_left _ _)))
 have JX : |h (p.1+v.1) (p.2+v.2)-h p.1 (p.2+v.2)-hs p.1 p.2*v.1| ≤(ε / 2) * |v.1| := by
  by_cases hv10:v.1=0
  · simp[hv10]
  · have JR:∃ ξ,|ξ-p.1| ≤ |v.1| ∧h (p.1+v.1) (p.2+v.2)-h p.1 (p.2+v.2)=hs ξ (p.2+v.2)*v.1:=by
     rcases lt_or_gt_of_ne hv10 with Jz | vi
     · have yc:p.1+v.1<p.1:=by linarith
       obtain⟨ξ,hξ,heq⟩:=exists_hasDerivAt_eq_slope (fun x=>h x (p.2+v.2))
        (fun x=>hs x (p.2+v.2)) yc
        (fun x hx=>(hds x (Ku x (by rw[abs_le];constructor <;>
         linarith[hx.1,hx.2,neg_abs_le v.1])) (p.2+v.2)).continuousAt.continuousWithinAt)
        (fun x hx=>hds x (Ku x (by rw[abs_le];constructor <;>
         linarith[hx.1,hx.2,neg_abs_le v.1])) (p.2+v.2))
       rw[eq_div_iff (by linarith)] at heq
       exact⟨ξ,by rw[abs_of_neg Jz,abs_le];constructor <;> linarith[hξ.1,hξ.2],by linarith⟩
     · have yc:p.1<p.1+v.1:=by linarith
       obtain⟨ξ,hξ,heq⟩:=exists_hasDerivAt_eq_slope (fun x=>h x (p.2+v.2))
        (fun x=>hs x (p.2+v.2)) yc
        (fun x hx=>(hds x (Ku x (by rw[QQ vi,abs_le];constructor <;>
         linarith[hx.1,hx.2])) (p.2+v.2)).continuousAt.continuousWithinAt)
        (fun x hx=>hds x (Ku x (by rw[QQ vi,abs_le];constructor <;>
         linarith[hx.1,hx.2])) (p.2+v.2))
       rw[eq_div_iff (by linarith)] at heq
       exact⟨ξ,by rw[QQ vi,abs_le];constructor <;> linarith[hξ.1,hξ.2],by linarith⟩
    obtain⟨ξ,hξ,heq⟩:=JR
    have hdξ:dist (ξ,p.2+v.2) p<r₁:=by
     have hr1:δ≤r₁:=X1 (min_le_right _ _) (min_le_left _ _);rw[Prod.dist_eq]
     exact max_lt (X2 (by simpa[dist_eq] using hξ) (X3 hv1 hr1))
      (X3 (by simpa[dist_eq] using VC) hr1)
    rw[heq,show hs ξ (p.2+v.2)*v.1-hs p.1 p.2*v.1 =(hs ξ (p.2+v.2)-hs p.1 p.2)*v.1 by ring,abs_mul]
    have h1lt : |hs ξ (p.2+v.2)-hs p.1 p.2| < ε / 2:=by rw[←dist_eq];exact Vf hdξ
    exact Qc h1lt.le (Qh _)
 have YL : |h p.1 (p.2+v.2)-h p.1 p.2-ht p.1 p.2*v.2| ≤ (ε / 2) * |v.2| := by
  by_cases hv20:v.2=0
  · simp[hv20]
  · have JR:∃ η,|η-p.2| ≤ |v.2| ∧h p.1 (p.2+v.2)-h p.1 p.2=ht p.1 η*v.2:=by
     rcases lt_or_gt_of_ne hv20 with Jz | vi
     · obtain⟨η,hη,heq⟩:=exists_hasDerivAt_eq_slope (fun y=>h p.1 y) (fun y=>ht p.1 y)
        (by linarith:p.2+v.2<p.2)
        (fun y _=>(hdt p.1 hp.1 y).continuousAt.continuousWithinAt)
        (fun y _=>hdt p.1 hp.1 y)
       rw[eq_div_iff (by linarith)] at heq
       exact⟨η,by rw[abs_of_neg Jz,abs_le];constructor <;> linarith[hη.1,hη.2],by linarith⟩
     · obtain⟨η,hη,heq⟩:=exists_hasDerivAt_eq_slope (fun y=>h p.1 y) (fun y=>ht p.1 y)
        (by linarith:p.2<p.2+v.2)
        (fun y _=>(hdt p.1 hp.1 y).continuousAt.continuousWithinAt)
        (fun y _=>hdt p.1 hp.1 y)
       rw[eq_div_iff (by linarith)] at heq
       exact⟨η,by rw[QQ vi,abs_le];constructor <;> linarith[hη.1,hη.2],by linarith⟩
    obtain⟨η,hη,heq⟩:=JR
    have hdη:dist (p.1,η) p<r₂:=by
     have yN:δ≤r₂:=X1 (min_le_right _ _) (min_le_right _ _);rw[Prod.dist_eq]
     exact max_lt (by simpa using X3 hδ yN)
      (X2 (by simpa[dist_eq] using hη) (X3 VC yN))
    rw[heq,show ht p.1 η*v.2-ht p.1 p.2*v.2=(ht p.1 η-ht p.1 p.2)*v.2 by ring,abs_mul]
    have h2lt : |ht p.1 η-ht p.1 p.2| < ε / 2:=by rw[←dist_eq];exact hb2 hdη
    exact Qc h2lt.le (Qh _)
 have h1le : |v.1| ≤ ‖v‖ := QL |v.1| |v.2|;have h2le : |v.2| ≤ ‖v‖ := QM |v.1| |v.2|
 change |h (p.1+v.1) (p.2+v.2)-h p.1 p.2-(hs p.1 p.2*v.1+ht p.1 p.2*v.2)| ≤ ε * ‖v‖
 have ZU:h (p.1+v.1) (p.2+v.2)-h p.1 p.2-(hs p.1 p.2*v.1+ht p.1 p.2*v.2) =
  (h (p.1+v.1) (p.2+v.2)-h p.1 (p.2+v.2)-hs p.1 p.2*v.1) +
  (h p.1 (p.2+v.2)-h p.1 p.2-ht p.1 p.2*v.2):=by ring
 rw[ZU]
 calc |(h (p.1+v.1) (p.2+v.2)-h p.1 (p.2+v.2)-hs p.1 p.2*v.1) +
       (h p.1 (p.2+v.2)-h p.1 p.2-ht p.1 p.2*v.2)|
  ≤ (ε / 2) * |v.1| + (ε / 2) * |v.2| := X1 (abs_add_le _ _) (QJ JX YL)
  _≤(ε / 2) * ‖v‖ + (ε / 2) * ‖v‖ :=QJ (Qb h1le (QY hε).le)
    (Qb h2le (QY hε).le)
  _ = ε * ‖v‖ := by ring
private lemma z2i {U:Set ℝ}(hU:IsOpen U) {k:ℕ} {h hs ht:ℝ→ℝ→ℝ}
 (hhs:ContDiffOn ℝ k (uncurry hs) (U ×ˢ univ))
 (hht:ContDiffOn ℝ k (uncurry ht) (U ×ˢ univ))
 (hds:∀ s∈U,∀ t,Q3 (fun x=>h x t) (hs s t) s)
 (hdt:∀ s∈U,∀ t,Q3 (fun y=>h s y) (ht s t) t) :
 ContDiffOn ℝ ((k+1:ℕ):ℕ∞) (uncurry h) (U ×ˢ univ):=by
 exact (contDiffOn_succ_iff_fderiv_of_isOpen (n:=(k:ℕ∞)) (hU.prod isOpen_univ)).mpr (by
  have Vr:∀ p∈U ×ˢ univ,HasFDerivAt (uncurry h)
   (hs p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +ht p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
   fun p hp=>z2h hU hhs.continuousOn hht.continuousOn hds hdt hp
  refine⟨fun p hp=>(Vr p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact ((hhs.smul contDiffOn_const).add (hht.smul contDiffOn_const)).congr
   fun p hp=>(Vr p hp).fderiv)
private lemma z2j {D:ℕ→ℕ→ℝ→ℝ→ℝ} (hc:∀ a b,Q0 (uncurry (D a b)))
 (hds:∀ a b s t,Q3 (fun x=>D a b x t) (D (a+1) b s t) s)
 (hdt:∀ a b s t,Q3 (fun y=>D a b s y) (D a (b+1) s t) t) :
 Q5 (uncurry (D 0 0)):=by
 have K1:∀(k a b:ℕ),ContDiffOn ℝ (k:ℕ∞) (uncurry (D a b)) (univ ×ˢ univ):=by
  intro k
  induction k with
  | zero=>exact fun a b=>contDiffOn_zero.mpr (hc a b).continuousOn
  | succ k ih=>
   exact fun a b=>z2i isOpen_univ (ih (a+1) b) (ih a (b+1))
    (fun s _ t=>hds a b s t) (fun s _ t=>hdt a b s t)
 refine contDiff_infty.mpr ?_
 intro k
 rw[←contDiffOn_univ,show (univ:Set (ℝ × ℝ))=univ ×ˢ univ by ext;simp]
 exact K1 k 0 0
private lemma z2k {q:ℝ→ℝ} {L B:ℝ}(hL:0<L) (_hB:0≤B) (Zc:∀ s,0≤q s)
 (VO:∀ v2 vm,|q v2-q vm| ≤ L * |v2-vm|)
 (v2l:∀ M:ℝ,0<M→(∫ s in (-M)..M,q s)≤B) :
 ∀ ε > 0,∃ S>0,∀ s:ℝ,S ≤ |s| → q s < ε := by
 have V3:Q0 q:=continuous_iff_continuousAt.mpr fun x=>by
  rw[continuousAt_iff];intro ε hε
  refine⟨ε / L,div_pos hε hL,fun y hy => ?_⟩
  rw[dist_eq] at hy ⊢
  exact X2 (VO y x) (by rwa [←lt_div_iff₀' hL])
 intro ε hε
 set δ := ε / (2*L);have hδ:0<δ:=div_pos hε (by positivity)
 set c:=δ*(ε / 2);have hc:0<c:=mul_pos hδ (QY hε)
 have v4J:∀ s₀,ε ≤ q s₀→2*c≤∫ s in (s₀-δ)..(s₀+δ),q s:=fun s₀ vE=>by
  calc 2*c=∫ _ in (s₀-δ)..(s₀+δ),(ε / 2):=by
        rw[QD,QR];dsimp only [c];ring
   _≤∫ s in (s₀-δ)..(s₀+δ),q s:=Q9 (by linarith) intervalIntegrable_const
     (V3.intervalIntegrable _ _) fun s hs=>by
     have hd : |s-s₀| ≤ δ:=abs_le.mpr ⟨by linarith[hs.1],by linarith[hs.2]⟩
     have hl : |q s-q s₀| ≤ ε / 2:=by
      calc |q s-q s₀| ≤ L*δ:=X1 (VO s s₀) (Qb hd hL.le)
       _ = ε / 2:=by dsimp only [δ];have:=hL.ne';field_simp
     linarith[(abs_le.mp hl).1]
 have v2m:Integrable q Qu:=by
  refine integrable_of_intervalIntegral_norm_bounded B (fun n:ℕ=>V3.integrableOn_Ioc)
   (a:=fun n:ℕ => -((n:ℝ)+1)) (b:=fun n:ℕ=>(n:ℝ)+1)
   (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add X8))
   (tendsto_natCast_atTop_atTop.atTop_add X8)
   (X7 fun n => ?_)
  have hM:0<(n:ℝ)+1:=by positivity
  have heq:(∫ s in (-((n:ℝ)+1))..((n:ℝ)+1),‖q s‖) =∫ s in (-((n:ℝ)+1))..((n:ℝ)+1),q s:=
   QA fun s _=>by
    rw[Xz,QP (Zc s)]
  rw[heq];exact v2l _ hM
 have VH:Tendsto (fun n:ℕ=>∫ s:ℝ,({x:ℝ | (n:ℝ) ≤ |x|}).indicator q s)
  atTop (𝓝 0):=by
  have v4d:∀ n:ℕ,MeasurableSet {x:ℝ | (n:ℝ) ≤ |x|}:=fun n=>
   isClosed_le Qj continuous_abs |>.measurableSet
  have yH:∀ s:ℝ,Tendsto (fun n:ℕ=>({x:ℝ | (n:ℝ) ≤ |x|}).indicator q s)
   atTop (𝓝 0):=fun s=>
   X8.congr' (by
    filter_upwards[Filter.eventually_gt_atTop (⌊|s|⌋₊)] with n hn
    have yc : |s| < (n:ℝ):=X3 (Xu |s|) (by exact_mod_cast hn)
    have hnm:s∉{x:ℝ | (n:ℝ) ≤ |x|}:=not_le.mpr yc;exact (indicator_of_notMem hnm q).symm)
  simpa using tendsto_integral_of_dominated_convergence q
   (fun n=>v2m.aestronglyMeasurable.indicator (v4d n)) v2m
   (fun n=>ae_of_all _ fun s=>by
    by_cases hm:s∈{x:ℝ | (n:ℝ) ≤ |x|}
    · simp[indicator_of_mem hm,norm_eq_abs,QP (Zc s)]
    · simp[indicator_of_notMem hm,Zc s])
   (ae_of_all _ yH)
 obtain⟨N,hN⟩:=(Metric.tendsto_atTop.mp VH c hc)
 refine⟨(N:ℝ)+δ+1,by positivity,fun s₀ vE => ?_⟩
 by_contra hge
 have h2c:=v4J s₀ (le_of_not_gt hge)
 have v0:Ioc (s₀-δ) (s₀+δ)⊆{x:ℝ | (N:ℝ) ≤ |x|}:=fun x hx=>by
  change (N:ℝ) ≤ |x|
  rcases le_or_gt 0 s₀ with vi | Jz
  · rw[QP vi] at vE
    exact X1 (by linarith[hx.1]) (QO x)
  · rw[abs_of_neg Jz] at vE
    exact X1 (by linarith[hx.2]) (QN x)
 have v2w:MeasurableSet {x:ℝ | (N:ℝ) ≤ |x|}:=(isClosed_le Qj continuous_abs).measurableSet
 have v4k:(∫ s in (s₀-δ)..(s₀+δ),q s) ≤∫ s:ℝ,({x:ℝ | (N:ℝ) ≤ |x|}).indicator q s:=by
  rw[integral_of_le (by linarith),MeasureTheory.integral_indicator v2w]
  exact MeasureTheory.setIntegral_mono_set v2m.integrableOn (ae_of_all _ fun s=>Zc s) (X7 v0)
 have v4f:=hN N le_rfl
 rw[dist_eq,sub_zero,QP
  (MeasureTheory.integral_nonneg fun s=>Set.indicator_nonneg (fun x _=>Zc x) s)] at v4f
 linarith
private lemma z2l {g:ℕ→ℝ→ℝ→ℝ} {M B L:ℝ} (_hM:0<M) (_hB:0≤B) (hL:0≤L)
 (vj:∀ j s t,g j s (t+1)=g j s t)
 (hbd:∀ j,∀ s∈Icc (-M) M,∀ t,|g j s t| ≤ B)
 (Yf:∀ j,∀ v2∈Icc (-M) M,∀ vm∈Icc (-M) M,∀ vL yw,
  |g j v2 vL-g j vm yw| ≤ L*(|v2-vm| + |vL-yw|)) :
 ∃(θ:ℕ→ℕ) (Vk:ℝ→ℝ→ℝ),StrictMono θ ∧(∀ ε > 0,∃ J:ℕ,∀ j≥J,∀ s∈Icc (-M) M,∀ t:ℝ,
   |g (θ j) s t-Vk s t| < ε):=by
 let K:Set (ℝ × ℝ):=Icc (-M) M ×ˢ Icc (0:ℝ) 1
 have hKc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
 have vA:∀ j,Q1 (uncurry (g j)) K:=fun j p hp=>by
  rw[ContinuousWithinAt,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine⟨ε / (2*(L+1)),by positivity,fun q hq hqp => ?_⟩
  rw[Prod.dist_eq] at hqp
  have h1 : |q.1-p.1| < ε / (2*(L+1)):=X2 (QL _ _) hqp
  have h2 : |q.2-p.2| < ε / (2*(L+1)):=X2 (QM _ _) hqp;rw[dist_eq]
  calc |g j q.1 q.2-g j p.1 p.2|
   ≤ L*(|q.1-p.1| + |q.2-p.2|):=Yf j q.1 hq.1 p.1 hp.1 q.2 p.2
   _≤(L+1)*(|q.1-p.1| + |q.2-p.2|):=Qc (by linarith) (by positivity)
   _<(L+1)*(ε / (L+1)):=by
    have Yg : |q.1-p.1| + |q.2-p.2| < ε / (L+1):=by
     have Yc:=add_lt_add h1 h2
     have h2e : ε / (2*(L+1)) + ε / (2*(L+1)) = ε / (L+1):=by
      have:L+1≠0:=by linarith
      field_simp;ring_nf
     rwa [h2e] at Yc
    exact mul_lt_mul_of_pos_left Yg (by positivity)
   _ = ε := mul_div_cancel₀ ε (by linarith)
 have:CompactSpace K:=isCompact_iff_compactSpace.mp hKc
 let F:ℕ→(BoundedContinuousFunction K ℝ):=fun j=>
  BoundedContinuousFunction.mkOfCompact ⟨fun x=>g j x.1.1 x.1.2,(vA j).domRestrict⟩
 let A:Set (BoundedContinuousFunction K ℝ):=Set.range F
 have v3D:IsCompact (closure A):=by
  have v2i:=BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A
   (fun f x hf=>by
    rcases hf with ⟨j,rfl⟩
    exact abs_le.mp (hbd j x.1.1 x.2.1 x.1.2))
   (fun x=>Metric.equicontinuousAt_iff.mpr fun ε hε => ⟨ε / (2*(L+1)),by positivity,fun y VB f=>by
     rcases f with ⟨_,j,rfl⟩
     have h1 : |y.1.1-x.1.1| < ε / (2*(L+1)):=
      by rw[←dist_eq];exact X2 (QL _ _) (by rwa [Subtype.dist_eq,Prod.dist_eq] at VB)
     have h2 : |y.1.2-x.1.2| < ε / (2*(L+1)):=
      by rw[←dist_eq];exact X2 (QM _ _) (by rwa [Subtype.dist_eq,Prod.dist_eq] at VB)
     rw[dist_comm,dist_eq]
     show |g j y.1.1 y.1.2-g j x.1.1 x.1.2| < ε
     have Yg : |y.1.1-x.1.1| + |y.1.2-x.1.2| < ε / (L+1):=by
      have hs:=add_lt_add h1 h2
      have he : ε / (2*(L+1)) + ε / (2*(L+1)) = ε / (L+1):=by
       have:L+1≠0:=by linarith
       field_simp;ring_nf
      rwa [he] at hs
     calc |g j y.1.1 y.1.2-g j x.1.1 x.1.2|
      ≤ (L+1)*(|y.1.1-x.1.1| + |y.1.2-x.1.2|):=X1 (Yf j y.1.1 y.2.1 x.1.1 x.2.1 y.1.2 x.1.2)
            (Qc (by linarith) (by positivity))
      _<(L+1)*(ε / (L+1)):=mul_lt_mul_of_pos_left Yg (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)⟩)
  exact v2i
 obtain⟨v3H,_,θ,hθ,Wy⟩:=v3D.isSeqCompact (fun j=>subset_closure (Set.mem_range_self j))
 let Vk:ℝ→ℝ→ℝ:=fun s t=>
  if hs:s∈Icc (-M) M then
   v3H ⟨(s,t - ↑⌊t⌋),hs,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
  else 0
 refine⟨θ,Vk,hθ,fun ε hε => ?_⟩
 obtain⟨J,hJ⟩:=Metric.tendsto_atTop.mp Wy ε hε
 refine⟨J,fun j hj s hs t => ?_⟩
 have v2r:g (θ j) s (t - ↑⌊t⌋)=g (θ j) s t:=by
  simpa[sub_eq_add_neg] using (show Periodic (g (θ j) s) 1 from vj (θ j) s).int_mul (-(⌊t⌋)) t
 simp only [Vk,dif_pos hs,←v2r]
 have VS : ‖F (θ j)-v3H‖ < ε := by simpa[dist_eq_norm] using hJ j hj
 have yc:=(BoundedContinuousFunction.norm_lt_iff_of_compact hε).mp VS
  ⟨(s,t - ↑⌊t⌋),hs,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
 change |g (θ j) s (t - ↑⌊t⌋)-v3H ⟨(s,t - ↑⌊t⌋),hs,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩| < ε
 rwa [←norm_eq_abs]
private lemma z2m {h:ℝ→ℝ}(Ji:Q0 h) (vj:∀ t,h (t+1)=h t) (J8:∀ n:ℕ,(∫ t in Q4..1,h t*z0U n t)=0) :
 ∀ t:ℝ,h t=0:=by
 have Zn:∀ m:ℕ,(∫ t in Q4..1,h t*cos (2*Xc*(m:ℝ)*t))=0:=by
  intro m
  rcases m with _ | m
  · simpa[z0U] using J8 0
  · have h1:=J8 (2*m+1)
    have heq:z0U (2*m+1) =fun t => √2*cos (2*Xc*((m+1:ℕ):ℝ)*t):=by
     ext t;unfold z0U
     have hp:(2*m) % 2=0:=Nat.mul_mod_right 2 m;have hd:2*m/2=m:=by omega
     simp[hp,hd]
    rw[heq] at h1
    have h2 : √2 *(∫ t in Q4..1,h t*cos (2*Xc*((m+1:ℕ):ℝ)*t))=0:=by
     have hc:(∫ t in Q4..1,√2 *(h t*cos (2*Xc*((m+1:ℕ):ℝ)*t))) =
      ∫ t in Q4..1,h t*(√2*cos (2*Xc*((m+1:ℕ):ℝ)*t)):=
      QA fun _ _=>by ring
     rw[←Qz,hc];exact h1
    exact (mul_eq_zero.mp h2).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
 have hsin:∀ m:ℕ,1≤m →(∫ t in Q4..1,h t*sin (2*Xc*(m:ℝ)*t))=0:=by
  intro m hm
  obtain⟨k,rfl⟩:∃ k,m=k+1:=⟨m-1,by omega⟩
  have h1:=J8 (2*k+2)
  have heq:z0U (2*k+2) =fun t => √2*sin (2*Xc*((k+1:ℕ):ℝ)*t):=by
   ext t;unfold z0U
   have hd:(2*k+1)/2=k:=by omega
   simp[hd]
  rw[heq] at h1
  have h2 : √2 *(∫ t in Q4..1,h t*sin (2*Xc*((k+1:ℕ):ℝ)*t))=0:=by
   have hc:(∫ t in Q4..1,√2 *(h t*sin (2*Xc*((k+1:ℕ):ℝ)*t))) =
    ∫ t in Q4..1,h t*(√2*sin (2*Xc*((k+1:ℕ):ℝ)*t)):=
    QA fun _ _=>by ring
   rw[←Qz,hc];exact h1
  exact (mul_eq_zero.mp h2).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
 have v4B:∀ t:ℝ,h t+h (1-t)=0:=by
  set he:ℝ→ℝ:=fun t=>h t+h (1-t)
  have v2K:Q0 he:=Ji.add (Ji.comp (Qj.sub Qk))
  have Zi:∀ m:ℕ,(∫ t in (0:ℝ)..(1/2),he t*cos (2*Xc*(m:ℝ)*t))=0:=fun m=>by
   set ϕ : ℝ→ℝ:=fun t=>cos (2*Xc*(m:ℝ)*t)
   have hϕ_sym:∀ t,ϕ (1-t) = ϕ t:=fun t=>by
    dsimp only [ϕ]
    rw[show 2*Xc*(m:ℝ)*(1-t) = -(2*Xc*(m:ℝ)*t)+(m:ℝ)*(2*Xc) by ring,
     Real.cos_add_nat_mul_two_pi,cos_neg]
   have hfl:(∫ t in Q4..1,h (1-t) * ϕ t)=∫ t in Q4..1,h t * ϕ t:=by
    have y0:=intervalIntegral.integral_comp_sub_left (fun u=>h u * ϕ u) (1:ℝ)
     (a:=(0:ℝ)) (b:=1)
    rw[sub_zero,sub_self] at y0
    rw[←y0];exact QA fun t _=>by rw[hϕ_sym]
   have hϕc:Q0 ϕ := by dsimp only [ϕ];fun_prop
   have v4w:(∫ t in Q4..1,he t * ϕ t)=0:=by
    have i1:Q2 (fun t=>h t * ϕ t) Qu 0 1:=(Ji.mul hϕc).intervalIntegrable 0 1
    have i2:Q2 (fun t=>h (1-t) * ϕ t) Qu 0 1:=
     ((Ji.comp (Qj.sub Qk)).mul hϕc).intervalIntegrable 0 1
    simp_rw[he,add_mul]
    rw[QB i1 i2,hfl,Zn m,add_zero]
   have J6:(∫ t in (0:ℝ)..(1/2),he t * ϕ t)+(∫ t in (1/2:ℝ)..1,he t * ϕ t) =
    ∫ t in Q4..1,he t * ϕ t:=
    Qr ((v2K.mul hϕc).intervalIntegrable 0 (1/2)) ((v2K.mul hϕc).intervalIntegrable (1/2) 1)
   have v3E:(∫ t in (1/2:ℝ)..1,he t * ϕ t) =∫ t in (0:ℝ)..(1/2),he t * ϕ t:=by
    have y0:=intervalIntegral.integral_comp_sub_left (fun u=>he u * ϕ u) (1:ℝ)
     (a:=(1/2:ℝ)) (b:=1)
    rw[show (1:ℝ)-1=0 by norm_num,show (1:ℝ)-1/2=1/2 by norm_num] at y0
    rw[←y0];refine QA fun t _ => ?_
    dsimp only [he];rw[hϕ_sym,show 1-(1-t)=t by ring,add_comm]
   linarith
  set We:ℝ→ℝ:=fun s=>he (s/2+1/4)-he 0
  have hWe0:∀ s∈Icc (-(1/2:ℝ)) (1/2),We s=0:=by
   refine z1d (by norm_num:(0:ℝ)<1/2)
    (by fun_prop) (by dsimp only [We];ring_nf) fun m hm => ?_
   have hcm:∀ s,z0S (1/2) m s =√2*cos (2*Xc*(m:ℝ)*(s/2+1/4)):=fun s=>by
    unfold z0S z0Q
    rw[show (√(1/2:ℝ))⁻¹ = √2 by
     rw[sqrt_div Qd,sqrt_one,one_div,inv_inv]]
    congr 2;ring
   have YM:=Xg
    (fun t:ℝ=>(he t-he 0)*(√2*cos (2*Xc*(m:ℝ)*t)))
    (by norm_num:(1/2:ℝ)≠0) (1/4:ℝ) (a := -(1/2:ℝ)) (b:=1/2)
   have h1:(∫ s in (-(1/2:ℝ))..(1/2),We s*z0S (1/2) m s) =2 * √2 *
     ((∫ t in (0:ℝ)..(1/2),he t*cos (2*Xc*(m:ℝ)*t)) -
      he 0*(∫ t in (0:ℝ)..(1/2),cos (2*Xc*(m:ℝ)*t))):=by
    have JB:(∫ s in (-(1/2:ℝ))..(1/2),We s*z0S (1/2) m s) =∫ s in (-(1/2:ℝ))..(1/2),
      (he (1/2*s+1/4)-he 0) *(√2*cos (2*Xc*(m:ℝ)*(1/2*s+1/4))):=
     QA fun s _=>by
      rw[hcm s];dsimp only [We]
      rw[show s/2+1/4=1/2*s+1/4 by ring]
    rw[JB,YM,show (1/2:ℝ) * -(1/2)+1/4=0 by norm_num,show (1/2:ℝ)*(1/2)+1/4=1/2 by norm_num,QR,
     show ((1/2:ℝ)⁻¹ : ℝ)=2 by norm_num]
    have heq_i:(fun t:ℝ=>(he t-he 0) *(√2*cos (2*Xc*(m:ℝ)*t))) =
     fun t => √2*(he t*cos (2*Xc*(m:ℝ)*t) -
      he 0*cos (2*Xc*(m:ℝ)*t)):=by ext t;ring
    have v1w:Q0 (fun t:ℝ=>cos (2*Xc*(m:ℝ)*t)):=by fun_prop
    have i1:Q2 (fun t:ℝ=>he t*cos (2*Xc*(m:ℝ)*t))
     Qu 0 (1/2):=(v2K.mul v1w).intervalIntegrable _ _
    have i2:Q2 (fun t:ℝ=>he 0*cos (2*Xc*(m:ℝ)*t))
     Qu 0 (1/2):=(Qj.mul v1w).intervalIntegrable _ _
    rw[heq_i,Qz,QC i1 i2,Qz];ring
   have YO:(∫ t in (0:ℝ)..(1/2),cos (2*Xc*(m:ℝ)*t))=0:=by
    have y0:=integral_comp_mul_left
     (fun u=>cos ((m:ℝ)*Xc*u)) (by norm_num:(2:ℝ)≠0)
     (a:=(0:ℝ)) (b:=1/2)
    have Vg:(∫ t in (0:ℝ)..(1/2),cos (2*Xc*(m:ℝ)*t)) =∫ t in (0:ℝ)..(1/2),cos ((m:ℝ)*Xc*(2*t)):=
     QA fun t _=>by congr 1;ring
    rw[Vg,y0,mul_zero,show (2:ℝ)*(1/2)=1 by norm_num,
     show (m:ℝ)=((m : ℤ):ℝ) from (Int.cast_natCast m).symm,
     z18 (m : ℤ),if_neg (by omega),QR,mul_zero]
   rw[h1,Zi m,YO];ring
  have JY:∀ t∈Icc (0:ℝ) (1/2),he t=he 0:=fun t ht=>by
   have:=hWe0 (2*t-1/2) ⟨by linarith[ht.1],by linarith[ht.2]⟩
   dsimp only [We] at this
   rw[show (2*t-1/2)/2+1/4=t by ring] at this;linarith
  have hhe0:he 0=0:=by
   have hi:=Zi 0;simp only [Nat.cast_zero,mul_zero,zero_mul,cos_zero,mul_one] at hi
   have h2:(∫ t in (0:ℝ)..(1/2),he t)=(1/2:ℝ)*he 0:=by
    rw[QA fun t ht=>
     JY t (by rwa [Qy (by norm_num)] at ht),
     QD,QR];ring
   linarith
  have v4t:∀ t∈Icc (0:ℝ) 1,he t=0:=fun t ht=>by
   by_cases vd:t≤1/2
   · rw[JY t ⟨ht.1,vd⟩,hhe0]
   · have hsym:he t=he (1-t):=by dsimp only [he];rw[sub_sub_cancel,add_comm]
     rw[hsym,JY (1-t) ⟨by linarith[ht.2],by linarith⟩,hhe0]
  intro t
  have Yj:Periodic h 1:=vj;set v4:=t - ↑⌊t⌋
  have h1:h v4=h t:=by simpa[v4,sub_eq_add_neg] using Yj.int_mul (-(⌊t⌋)) t
  have h2:h (1-v4)=h (1-t):=by
   have:1-v4=(1-t)+(⌊t⌋ : ℝ)*1:=by dsimp only [v4];ring
   rw[this];exact Yj.int_mul ⌊t⌋ (1-t)
  rw[←h1,←h2];exact v4t v4 ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
 have VR:∀ t,h (1-t) = -h t:=fun t=>by linarith[v4B t]
 have V1:∀ m:ℕ,1≤m →(∫ t in (0:ℝ)..(1/2),h t*sin (2*Xc*(m:ℝ)*t))=0:=fun m hm=>by
  set ψ:ℝ→ℝ:=fun t=>sin (2*Xc*(m:ℝ)*t)
  have v4w:=hsin m hm;have J4:Q0 ψ:=by dsimp only [ψ];fun_prop
  have J6:(∫ t in (0:ℝ)..(1/2),h t*ψ t)+(∫ t in (1/2:ℝ)..1,h t*ψ t) =∫ t in Q4..1,h t*ψ t:=Qr
    ((Ji.mul J4).intervalIntegrable 0 (1/2))
    ((Ji.mul J4).intervalIntegrable (1/2) 1)
  have v3E:(∫ t in (1/2:ℝ)..1,h t*ψ t)=∫ t in (0:ℝ)..(1/2),h t*ψ t:=by
   have y0:=intervalIntegral.integral_comp_sub_left (fun u=>h u*ψ u) (1:ℝ)
    (a:=(1/2:ℝ)) (b:=1)
   rw[show (1:ℝ)-1=0 by norm_num,show (1:ℝ)-1/2=1/2 by norm_num] at y0
   rw[←y0];refine QA fun t _ => ?_
   have hψ:ψ (1-t) = -ψ t:=by
    dsimp only [ψ]
    rw[show 2*Xc*(m:ℝ)*(1-t) = -(2*Xc*(m:ℝ)*t)+(m:ℝ)*(2*Xc) by ring,
     Real.sin_add_nat_mul_two_pi,sin_neg]
   rw[VR t,hψ];ring
  linarith
 set H:ℝ→ℝ:=fun t=>∫ τ in (0:ℝ)..t,h τ
 have hHd:∀ t,Q3 H (h t) t:=fun t=>
  intervalIntegral.integral_hasDerivAt_right (Ji.intervalIntegrable 0 t)
   (Ji.stronglyMeasurableAtFilter volume (𝓝 t)) Ji.continuousAt
 have hHc:Q0 H:=continuous_iff_continuousAt.mpr fun t=>(hHd t).continuousAt
 set Wo:ℝ→ℝ:=fun s=>H (s/2+1/4)
 have hWo0:∀ s∈Icc (-(1/2:ℝ)) (1/2),Wo s=0:=by
  refine z1d (by norm_num:(0:ℝ)<1/2)
   (hHc.comp (by fun_prop)).continuousOn
   (by dsimp only [Wo,H];rw[show -(1/2:ℝ)/2+1/4=0 by norm_num];simp)
   fun m hm => ?_
  have hcm:∀ s,z0S (1/2) m s =√2*cos (2*Xc*(m:ℝ)*(s/2+1/4)):=fun s=>by
   unfold z0S z0Q
   rw[show (√(1/2:ℝ))⁻¹ = √2 by
    rw[sqrt_div Qd,sqrt_one,one_div,inv_inv]]
   congr 2;ring
  have YM:=Xg
   (fun t:ℝ=>H t*(√2*cos (2*Xc*(m:ℝ)*t)))
   (by norm_num:(1/2:ℝ)≠0) (1/4:ℝ) (a := -(1/2:ℝ)) (b:=1/2)
  have JB:(∫ s in (-(1/2:ℝ))..(1/2),Wo s*z0S (1/2) m s) =2 * √2*(∫ t in (0:ℝ)..(1/2),
    H t*cos (2*Xc*(m:ℝ)*t)):=by
   have hc1:(∫ s in (-(1/2:ℝ))..(1/2),Wo s*z0S (1/2) m s) =∫ s in (-(1/2:ℝ))..(1/2),H (1/2*s+1/4) *
      (√2*cos (2*Xc*(m:ℝ)*(1/2*s+1/4))):=
    QA fun s _=>by
     rw[hcm s];dsimp only [Wo]
     rw[show s/2+1/4=1/2*s+1/4 by ring]
   rw[hc1,YM,show (1/2:ℝ) * -(1/2)+1/4=0 by norm_num,show (1/2:ℝ)*(1/2)+1/4=1/2 by norm_num,QR,
    show ((1/2:ℝ)⁻¹ : ℝ)=2 by norm_num]
   have:(fun t:ℝ=>H t*(√2*cos (2*Xc*(m:ℝ)*t))) =fun t => √2*(H t*cos (2*Xc*(m:ℝ)*t)):=by ext t;ring
   rw[this,Qz];ring
  let ω:ℝ:=2*Xc*(m:ℝ);have hω:0<ω:=mul_pos (mul_pos two_pos pi_pos) (Nat.cast_pos.mpr hm)
  have hibp:(∫ t in (0:ℝ)..(1/2),H t*cos (ω*t))=0:=by
   have hd:∀ t∈uIcc (0:ℝ) (1/2),Q3 (fun x=>H x*(ω⁻¹ * sin (ω*x)))
     (ω⁻¹ * (h t*sin (ω*t))+H t*cos (ω*t)) t:=fun t _=>by
    have hs:Q3 (fun x=>ω⁻¹ * sin (ω*x)) (cos (ω*t)) t:=
     ((((Qn t).const_mul ω).sin).const_mul ω⁻¹).congr_deriv
      (by have:=hω.ne';field_simp)
    exact ((hHd t).mul hs).congr_deriv (by ring)
   have i1:Q2 (fun t=>ω⁻¹ * (h t*sin (ω*t))) Qu 0 (1/2):=
    ((Ji.mul (by fun_prop)).intervalIntegrable _ _).const_mul ω⁻¹
   have i2:Q2 (fun t=>H t*cos (ω*t)) Qu 0 (1/2):=(hHc.mul (by fun_prop)).intervalIntegrable _ _
   have vh:=Qq hd (i1.add i2)
   have JW:H (1/2)*(ω⁻¹ * sin (ω*(1/2))) -
    H 0*(ω⁻¹ * sin (ω*0))=0:=by
    rw[mul_zero,sin_zero,show ω*(1/2)=(m:ℝ)*Xc by dsimp[ω];ring,sin_nat_mul_pi];ring
   rw[JW,QB i1 i2,Qz,V1 m hm,mul_zero,zero_add] at vh
   exact vh
  rw[JB,hibp,mul_zero]
 have hH0:∀ t∈Icc (0:ℝ) (1/2),H t=0:=fun t ht=>by
  have:=hWo0 (2*t-1/2) ⟨by linarith[ht.1],by linarith[ht.2]⟩
  dsimp only [Wo] at this
  rwa [show (2*t-1/2)/2+1/4=t by ring] at this
 have W8:∀ t∈Ioo (0:ℝ) (1/2),h t=0:=fun t ht=>by
  have vT:H =ᶠ[𝓝 t] 0:=by
   filter_upwards[Ioo_mem_nhds ht.1 ht.2] with x hx using hH0 x ⟨hx.1.le,hx.2.le⟩
  exact (hHd t).unique ((Xh t (0:ℝ)).congr_of_eventuallyEq vT)
 have h01:∀ t∈Icc (0:ℝ) 1,h t=0:=fun t ht=>by
  rcases eq_or_lt_of_le ht.1 with rfl | vi
  · have hp0:=vj 0;rw[zero_add] at hp0
    have h0:=VR 0;rw[sub_zero,hp0] at h0;linarith
  · by_cases yc:t<1/2
    · exact W8 t ⟨vi,yc⟩
    · rcases eq_or_lt_of_le (le_of_not_gt yc) with rfl | Z0
      · have:=VR (1/2);norm_num at this;linarith
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
        · have:=vj 0;simp only [zero_add] at this;rw[this]
          have h0:=VR 0;rw[sub_zero,this] at h0;linarith
        · rw[show t=1-(1-t) by ring,VR (1-t),W8 (1-t) ⟨by linarith,by linarith⟩,neg_zero]
 intro t
 set v4:=t - ↑⌊t⌋
 have h1:h v4=h t:=by
  simpa[v4,sub_eq_add_neg] using (show Periodic h 1 from vj).int_mul (-(⌊t⌋)) t
 rw[←h1];exact h01 v4 ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
private def z2n(n k:ℕ):ℕ:=if k % 2=0 then n else z0V n
private def z2o(n:ℕ):ℕ→ℝ
 | 0=>1
 | k+1=>z2o n k*z0W (z2n n k)
private lemma z2p(n k:ℕ):(z2o n k)^2=1:=by
 induction k with
 | zero=>simp[z2o]
 | succ k ih=>
  have hs:(z0W (z2n n k))^2=1:=by
   cases z2n n k with
   | zero=>simp[z0W]
   | succ m=>simp only [z0W];split_ifs <;> norm_num
  simp only [z2o,mul_pow,ih,hs,one_mul]
private lemma z2q(n k:ℕ) : |z2o n k| = 1:=by
 rcases sq_eq_one_iff.mp (z2p n k) with h | h <;> simp[h]
private lemma z2r(n k:ℕ) (t:ℝ) : iteratedDeriv k (z0U n) t =z2o n k*(z0T n)^k*z0U (z2n n k) t:=by
 induction k generalizing t with
 | zero=>simp[z2o,z2n]
 | succ k ih=>
  rw[iteratedDeriv_succ,show iteratedDeriv k (z0U n) =
   fun y=>z2o n k*(z0T n)^k*z0U (z2n n k) y from funext ih]
  have hd:=(z12 (z2n n k) t).const_mul (z2o n k*(z0T n)^k);rw[hd.deriv]
  have hnu:z0T (z2n n k)=z0T n:=by
   unfold z2n;split_ifs <;> simp[z0Y]
  have YC:z0V (z2n n k)=z2n n (k+1):=by
   unfold z2n
   by_cases hk:k % 2=0
   · have hk1:(k+1) % 2≠0:=by omega
     simp[hk,hk1]
   · have hk1:(k+1) % 2=0:=by omega
     simp[hk,hk1,z10]
  rw[hnu,YC];simp only [z2o,pow_succ];ring
private lemma z2s(n:ℕ) (t:ℝ) :
 iteratedDeriv 2 (z0U n) t = -((z0T n)^2)*z0U n t:=by
 rw[z2r]
 have YC:z2n n 2=n:=by simp[z2n]
 rw[YC]
 cases n with
 | zero=>simp[z0T]
 | succ m=>
  have hs:z2o (m+1) 2 = -1:=by
   simp only [z2o,z2n,one_mul]
   by_cases hm:m % 2=0
   · have h1:(m+1) % 2≠0:=by omega
     simp[z0W,z0V,hm,h1]
   · obtain⟨j,rfl⟩:∃ j,m=j+1:=⟨m-1,by omega⟩
     have hj:j % 2=0:=by omega
     simp[z0W,z0V,hm,hj]
  rw[hs];ring
private lemma z2t(n:ℕ):Q5 (z0U n):=by
 cases n with
 | zero=>exact QT
 | succ m=>unfold z0U Q5;dsimp only;split_ifs <;> fun_prop
private lemma z2u(R:ℝ) (m:ℕ):ContDiff ℝ (⊤ : ℕ∞) (z0R R m):=by
 unfold z0R;fun_prop
private lemma z2v(R:ℝ) (m:ℕ):ContDiff ℝ (⊤ : ℕ∞) (z0S R m):=by
 unfold z0S;fun_prop
private lemma z2w(N:ℕ) :
 ∑ m∈Xa 1 N,(((m:ℝ)^2)⁻¹)≤2:=by
 rcases N with _ | k
 · simp
 suffices h:∀ j:ℕ,∑ m∈Xa 1 (j+1),(((m:ℝ)^2)⁻¹)≤2-((j+1:ℕ):ℝ)⁻¹ from
  X1 (h k) (by linarith[show (0:ℝ)≤((k+1:ℕ):ℝ)⁻¹ by positivity])
 intro j
 induction j with
 | zero=>norm_num
 | succ j ih=>
  rw[show Xa 1 (j+1+1)=insert (j+2) (Xa 1 (j+1)) by
   ext x;simp only [Xb,Finset.mem_insert];omega,
   Finset.sum_insert (by simp)]
  set a:ℝ:=((j+1:ℕ):ℝ);have ha:0<a:=by positivity
  have KP:0<a+1:=by positivity
  have WD:((j+2:ℕ):ℝ)=a+1:=by dsimp[a];push_cast;ring
  have y7:((a+1)^2)⁻¹ ≤ a⁻¹ - (a+1)⁻¹ := by
   have h1:a⁻¹ - (a+1)⁻¹ = (a*(a+1))⁻¹ := by
    have:=ha.ne';have:=KP.ne';field_simp;ring_nf
   rw[h1];exact inv_anti₀ (mul_pos ha KP) (by nlinarith)
  rw[WD];linarith
private def VN(N:ℕ):Finset (ℕ × ℕ):=Xa 1 N ×ˢ range (2*N+1)
private noncomputable def z2x(R:ℝ) (p:ℕ × ℕ):ℝ:=(z0Q R p.1)^2+(z0T p.2)^2
private noncomputable def z2y(R:ℝ) (p:ℕ × ℕ) (s t:ℝ):ℝ:=z0R R p.1 s*z0U p.2 t
private noncomputable def z2z(R:ℝ) (p:ℕ × ℕ):ℝ:=
 if p.1=0 then 0 else ((z0Q R p.1)^2)⁻¹ * (1+(z0T p.2)^2)⁻¹
private lemma z2A {R:ℝ}(hR:0<R) {p:ℕ × ℕ}(hp:1≤p.1) :
 (Xc/(2*R))^2≤z2x R p∧0<z2x R p:=by
 have hm1:(1:ℝ)≤(p.1:ℝ):=by exact_mod_cast hp
 have hmu:Xc/(2*R)≤z0Q R p.1:=by
  unfold z0Q;rw[div_le_div_iff_of_pos_right (by positivity)]
  nlinarith[pi_pos]
 have vd:(Xc/(2*R))^2≤z2x R p:=by
  unfold z2x
  linarith[X4 (by positivity) hmu 2,Qg (z0T p.2)]
 exact⟨vd,X3 (by positivity) vd⟩
private lemma z2B {R:ℝ}(hR:0<R) :
 Summable (z2z R)∧∑' p:ℕ × ℕ,z2z R p≤10*(2*R/Xc)^2:=by
 have Jh:∀ p,0≤z2z R p:=fun p=>by
  unfold z2z;split_ifs
  · exact le_rfl
  · exact QG (inv_nonneg.mpr (Qg _)) (inv_nonneg.mpr (by positivity))
 have v3g:∀ N:ℕ,∑ p∈VN N,z2z R p≤10*(2*R/Xc)^2:=fun N=>by
  have heq:∑ p∈VN N,z2z R p =(∑ m∈Xa 1 N,((z0Q R m)^2)⁻¹) *(∑ n∈range (2*N+1),(1+(z0T n)^2)⁻¹):=by
   unfold VN;rw[Finset.sum_product,sum_mul]
   refine Q8 rfl fun m hm => ?_
   rw[mul_sum];refine Q8 rfl fun n _ => ?_
   have hm0:m≠0:=by have:=(Xb.mp hm).1;omega
   simp[z2z,hm0]
  have h1:∑ m∈Xa 1 N,((z0Q R m)^2)⁻¹ ≤ 2*(2*R/Xc)^2:=by
   have YA:∀ m∈Xa 1 N,((z0Q R m)^2)⁻¹ = (2*R/Xc)^2*((m:ℝ)^2)⁻¹ := fun m _=>by
    unfold z0Q;have:=hR.ne';have:=pi_ne_zero;field_simp
   rw[Q8 rfl YA,←mul_sum]
   have:=Qb (z2w N) (Qg (2*R/Xc))
   linarith
  have h2:∑ n∈range (2*N+1),(1+(z0T n)^2)⁻¹ ≤ 5:=by
   have K1:∀ k:ℕ,∑ n∈range (2*k+1),(1+(z0T n)^2)⁻¹ =
    1+2*∑ j∈Xa 1 k,(1+(2*Xc*(j:ℝ))^2)⁻¹ := fun k=>by
    induction k with
    | zero=>simp[z0T]
    | succ k ih=>
     rw[show 2*(k+1)+1=(2*k+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      show Xa 1 (k+1)=insert (k+1) (Xa 1 k) by
       ext x;simp only [Xb,Finset.mem_insert];omega,
      Finset.sum_insert (by simp)]
     have n1:z0T (2*k+1)=2*Xc*((k+1:ℕ):ℝ):=by
      simp only [z0T,show 2*k/2=k by omega]
     have n2:z0T (2*k+2)=2*Xc*((k+1:ℕ):ℝ):=by
      simp only [z0T,show (2*k+1)/2=k by omega]
     rw[n1,n2];ring
   rw[K1 N]
   have vd:∑ j∈Xa 1 N,(1+(2*Xc*(j:ℝ))^2)⁻¹ ≤∑ j∈Xa 1 N,((j:ℝ)^2)⁻¹ :=Qv fun j hj=>by
     have hjp:(0:ℝ)<j:=by exact_mod_cast (Xb.mp hj).1
     have hpi:(1:ℝ)≤2*Xc:=by linarith[pi_gt_three]
     have:(j:ℝ)^2≤(2*Xc*(j:ℝ))^2:=by
      rw[mul_pow];exact QZ (Qg _) (by nlinarith)
     exact inv_anti₀ (QK hjp) (by linarith)
   linarith[z2w N]
  rw[heq]
  have nn1:0≤∑ m∈Xa 1 N,((z0Q R m)^2)⁻¹ :=QE fun _ _=>inv_nonneg.mpr (Qg _)
  have nn2:0≤∑ n∈range (2*N+1),(1+(z0T n)^2)⁻¹ :=QE fun _ _=>inv_nonneg.mpr (by positivity)
  calc _≤(2*(2*R/Xc)^2)*5:=mul_le_mul h1 h2 nn2 (by positivity)
   _=10*(2*R/Xc)^2:=by ring
 have KL:∀ T:Finset (ℕ × ℕ),∑ p∈T,z2z R p≤10*(2*R/Xc)^2:=fun T=>by
  let N:=T.sup (fun p=>max p.1 p.2)+1
  calc ∑ p∈T,z2z R p
   = ∑ p∈T.filter (· ∈ VN N),z2z R p:=(sum_filter_of_ne fun p hp V4=>by
         have VQ:1≤p.1:=by
          by_contra h0
          have hp0:p.1=0:=by omega
          exact V4 (if_pos hp0)
         have vd:max p.1 p.2≤T.sup (fun q=>max q.1 q.2):=
          Finset.le_sup (f:=fun q:ℕ × ℕ=>max q.1 q.2) hp
         have h1:p.1≤N:=by have:=X1 (QL _ _) vd;dsimp[N];omega
         have h2:p.2<2*N+1:=by have:=X1 (QM _ _) vd;dsimp[N];omega
         exact mem_product.mpr ⟨Xb.mpr ⟨VQ,h1⟩,mem_range.mpr h2⟩).symm
   _≤∑ p∈VN N,z2z R p:=sum_le_sum_of_subset_of_nonneg (fun _ h=>(Finset.mem_filter.mp h).2)
     (fun p _ _=>Jh p)
   _≤10*(2*R/Xc)^2:=v3g N
 have Yc:Summable (z2z R):=summable_of_sum_le Jh KL;exact⟨Yc,Yc.tsum_le_of_sum_le KL⟩
private lemma z2C {R:ℝ}(hR:0<R) {k:ℕ} {S:ℝ}(_hS:0≤S)
 {c:ℕ × ℕ→ℝ}(T:Finset (ℕ × ℕ)) (hT:∀ p∈T,1≤p.1)
 (hen:∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^(k+1)*(c p)^2≤S) :
 (∀ i≤k+1,∑ p∈T,|c p| * (z0T p.2)^i ≤√((1+(2*R/Xc)^2)*(∑ p∈T,z2z R p)*S)) ∧
 (∀ i≤k,∑ p∈T,|c p| * z0Q R p.1*(z0T p.2)^i ≤√((∑ p∈T,z2z R p)*S)):=by
 have Jj:∀ p∈T,0<z2x R p∧0<z0Q R p.1:=fun p hp=>by
  have hm:(0:ℝ)<p.1:=by exact_mod_cast hT p hp
  exact⟨(z2A hR (hT p hp)).2,by unfold z0Q;positivity⟩
 have Vp:∀ p∈T,z2z R p=((z0Q R p.1)^2)⁻¹ * (1+(z0T p.2)^2)⁻¹ :=
  fun p hp=>if_neg (by have:=hT p hp;omega)
 have Jn:0≤∑ p∈T,z2z R p:=QE fun p hp=>by rw[Vp p hp];positivity
 refine⟨fun i hi => ?_,fun i hi => ?_⟩
 ·
  set α := 1+(2*R/Xc)^2;let a:ℕ × ℕ→ℝ:=fun p=>(z0T p.2)^i/(z2x R p * √((1+(z0T p.2)^2)^(k+1)))
  let b:ℕ × ℕ→ℝ:=fun p=>
   |c p| * (z2x R p * √((1+(z0T p.2)^2)^(k+1)))
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq T a b
  have Zf:∑ p∈T,a p*b p=∑ p∈T,|c p| * (z0T p.2)^i:=Q8 rfl fun p hp=>by
    have vi:0<z2x R p * √((1+(z0T p.2)^2)^(k+1)):=
     mul_pos (Jj p hp).1 (sqrt_pos.mpr (by positivity))
    have hdn:z2x R p * √((1+(z0T p.2)^2)^(k+1))≠0:=vi.ne';dsimp only [a,b]
    rw[div_mul_eq_mul_div,←mul_assoc,mul_div_cancel_right₀ _ hdn,mul_comm]
  have hb2:∑ p∈T,(b p)^2≤S:=by
   refine X1 (le_of_eq (Q8 rfl fun p _ => ?_)) hen
   dsimp only [b];rw[mul_pow,mul_pow,sq_abs,sq_sqrt (by positivity)];ring
  have ha2:∑ p∈T,(a p)^2 ≤ α * ∑ p∈T,z2z R p:=by
   rw[mul_sum];refine Qv fun p hp => ?_
   have hmu:=(Jj p hp).2;have hlp:=(Jj p hp).1;set μ:=z0Q R p.1;set ν:=z0T p.2
   have v32:0<(z2x R p)^2*(1+ν^2)^(k+1):=by positivity
   dsimp only [a];rw[Vp p hp,div_pow,mul_pow,sq_sqrt (by positivity),div_le_iff₀ v32]
   have Yz : α * ((μ^2)⁻¹ * (1+ν^2)⁻¹)*((z2x R p)^2*(1+ν^2)^(k+1)) =
    α * (z2x R p)^2*(1+ν^2)^k/μ^2:=by
    have h1:(1+ν^2:ℝ)≠0:=by positivity
    rw[pow_succ]
    calc α * ((μ^2)⁻¹ * (1+ν^2)⁻¹)*(z2x R p^2*((1+ν^2)^k*(1+ν^2)))
     = (α * z2x R p^2*(1+ν^2)^k*(μ^2)⁻¹)*((1+ν^2)⁻¹ * (1+ν^2)):=by ring
     _ = α * z2x R p^2*(1+ν^2)^k/μ^2:=by rw[inv_mul_cancel₀ h1,mul_one,div_eq_mul_inv]
   rw[Yz,le_div_iff₀ (QK hmu),show (ν^i)^2=(ν^2)^i by ring]
   rcases Nat.of_le_succ hi with hik | rfl
   · have hν:(ν^2)^i≤(1+ν^2)^k:=X1 (X4 (Qg ν) (by linarith) i)
       (pow_le_pow_right₀ (by linarith[Qg ν]) hik)
     have hμ:μ^2 ≤ α * (z2x R p)^2:=by
      have h1:(Xc/(2*R))^2≤μ^2:=X4 (by positivity) (by
        have hm1:(1:ℝ)≤p.1:=by exact_mod_cast hT p hp
        dsimp[μ,z0Q];rw[div_le_div_iff_of_pos_right (by positivity)]
        nlinarith[pi_pos]) 2
      have h2:μ^2≤(2*R/Xc)^2*μ^4:=by
       have:=Qb h1 (QG (Qg (2*R/Xc)) (Qg μ))
       have hc:(2*R/Xc)^2*μ^2*(Xc/(2*R))^2=μ^2:=by
        have:=hR.ne';have:=pi_ne_zero;field_simp
       linarith
      have h3:μ^4≤(z2x R p)^2:=by
       unfold z2x;change μ^4≤(μ^2+ν^2)^2
       nlinarith[Qg μ,Qg ν]
      dsimp only [α]
      calc μ^2≤(2*R/Xc)^2*μ^4:=h2
       _≤(1+(2*R/Xc)^2)*(z2x R p)^2:=mul_le_mul (by linarith) h3 (by positivity) (by positivity)
     calc (ν^2)^i*μ^2≤(1+ν^2)^k*(α * (z2x R p)^2):=mul_le_mul hν hμ (Qg μ) (by positivity)
      _ = α * (z2x R p)^2*(1+ν^2)^k:=by ring
   · cases hp2:p.2 with
     | zero=>
      have hν0:ν=0:=by simp[ν,hp2,z0T]
      rw[hν0,zero_pow (by norm_num),zero_pow (Nat.succ_ne_zero k),zero_mul]
      exact QG (QG (by dsimp only [α];positivity) (Qg _)) (by positivity)
     | succ m=>
      have hν1:1≤ν:=by
       dsimp only [ν];rw[hp2];unfold z0T
       have hj:(1:ℝ)≤((m/2+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos (m/2)
       nlinarith[pi_gt_three]
      have h2μν:2*(μ^2*ν^2)≤(z2x R p)^2:=by
       simp only [z2x,μ,ν];nlinarith[Qg (z0Q R p.1^2-z0T p.2^2)]
      have v1K:(ν^2)^k≤(1+ν^2)^k:=X4 (Qg ν) (by linarith) k
      have hα1:1 ≤ α := by dsimp[α];linarith[Qg (2*R/Xc)]
      calc (ν^2)^(k+1)*μ^2=(μ^2*ν^2)*(ν^2)^k:=by rw[pow_succ];ring
       _≤(1*(z2x R p)^2)*(1+ν^2)^k:=mul_le_mul (by linarith[QG (Qg μ) (Qg ν)]) v1K
         (by positivity) (by positivity)
       _ ≤ α * (z2x R p)^2*(1+ν^2)^k:=Qc (Qc hα1 (Qg _))
         (by positivity)
  rw[Zf] at hcs
  refine le_sqrt_of_sq_le (X1 hcs ?_)
  have v1R:0 ≤ α := by dsimp only [α];positivity
  exact mul_le_mul ha2 hb2 (QE fun _ _=>Qg _) (QG v1R Jn)
 ·
  let a:ℕ × ℕ→ℝ:=fun p=>
   z0Q R p.1*(z0T p.2)^i /(z2x R p * √((1+(z0T p.2)^2)^(k+1)))
  let b:ℕ × ℕ→ℝ:=fun p=>
   |c p| * (z2x R p * √((1+(z0T p.2)^2)^(k+1)))
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq T a b
  have Zf:∑ p∈T,a p*b p=∑ p∈T,|c p| * z0Q R p.1*(z0T p.2)^i:=Q8 rfl fun p hp=>by
    have vi:0<z2x R p * √((1+(z0T p.2)^2)^(k+1)):=
     mul_pos (Jj p hp).1 (sqrt_pos.mpr (by positivity))
    have hdn:z2x R p * √((1+(z0T p.2)^2)^(k+1))≠0:=vi.ne';dsimp only [a,b]
    rw[div_mul_eq_mul_div,←mul_assoc,mul_div_cancel_right₀ _ hdn,mul_comm,←mul_assoc]
  have hb2:∑ p∈T,(b p)^2≤S:=by
   refine X1 (le_of_eq (Q8 rfl fun p _ => ?_)) hen
   dsimp only [b];rw[mul_pow,mul_pow,sq_abs,sq_sqrt (by positivity)];ring
  have ha2:∑ p∈T,(a p)^2≤∑ p∈T,z2z R p:=Qv fun p hp=>by
   have hmu:=(Jj p hp).2;have hlp:=(Jj p hp).1;set μ:=z0Q R p.1;set ν:=z0T p.2
   dsimp only [a];rw[Vp p hp,div_pow,mul_pow,mul_pow,sq_sqrt (by positivity),
    div_le_iff₀ (by positivity)]
   have Yz:(μ^2)⁻¹ * (1+ν^2)⁻¹ * ((z2x R p)^2*(1+ν^2)^(k+1)) =(z2x R p)^2*(1+ν^2)^k/μ^2:=by
    have h1:(1+ν^2:ℝ)≠0:=by positivity
    rw[pow_succ]
    calc (μ^2)⁻¹ * (1+ν^2)⁻¹ * (z2x R p^2*((1+ν^2)^k*(1+ν^2)))
     = (z2x R p^2*(1+ν^2)^k*(μ^2)⁻¹)*((1+ν^2)⁻¹ * (1+ν^2)):=by ring
     _=z2x R p^2*(1+ν^2)^k/μ^2:=by rw[inv_mul_cancel₀ h1,mul_one,div_eq_mul_inv]
   rw[Yz,le_div_iff₀ (QK hmu),show μ^2*(ν^i)^2*μ^2=μ^4*(ν^2)^i by ring]
   have hμ:μ^4≤(z2x R p)^2:=by
    unfold z2x;change μ^4≤(μ^2+ν^2)^2;nlinarith[Qg μ,Qg ν]
   have hν:(ν^2)^i≤(1+ν^2)^k:=X1 (X4 (Qg ν) (by linarith) i)
     (pow_le_pow_right₀ (by linarith[Qg ν]) hi)
   exact mul_le_mul hμ hν (by positivity) (by positivity)
  rw[Zf] at hcs
  exact le_sqrt_of_sq_le (X1 hcs (mul_le_mul ha2 hb2 (QE fun _ _=>Qg _) Jn))
private lemma z2D {X:Type*}[TopologicalSpace X] (R:ℝ)
 {F:X→ℝ→ℝ→ℝ}(hF:Q0 (fun z:X × ℝ × ℝ=>F z.1 z.2.1 z.2.2)) :
 Q0 (fun x:X=>∫ s in (-R)..R,∫ t in Q4..1,F x s t):=by
 have h1:Q0 (fun w:X × ℝ=>∫ t in Q4..1,F w.1 w.2 t):=Xi
   (f:=fun (w:X × ℝ) (t:ℝ)=>F w.1 w.2 t)
   (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) 0 1
 exact Xi (f:=fun x s=>∫ t in Q4..1,F x s t) h1 (-R) R
private lemma z2E {E:ℝ→ℝ→ℝ} {aM aP R EM:ℝ} (hR:0<R) (hEM:0≤EM) (hEc:Q0 (uncurry E))
 (v04:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,|E s t| ≤ EM)
 (N:ℕ) :
 let β:=z0K aM;let B0:=choose (z0P aM 0);let MR:=(B0+(2*R/Xc)*EM) * √(2*R)+1
 let linR:ℝ→ℝ:=fun s=>(aM+aP)/2+((aP-aM)/(2*R))*s
 let linSlope:ℝ:=(aP-aM)/(2*R)
 ∃ c:ℕ × ℕ→ℝ,(∀ p,p∉VN N→c p=0) ∧(∑ p∈VN N,z2x R p*(c p)^2≤MR^2) ∧(∀ p∈VN N,
   let u:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,c q*z2y R q s t
   let us:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,c q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
   z2x R p*c p = -(∫ s in (-R)..R,∫ t in Q4..1,
     (deriv β (linR s+u s t)*(linSlope+us s t)+E s t)*z2y R p s t)):=by
 intro β B0 MR linR linSlope
 have ZC:=choose_spec (z0P aM 0);have hB0:0<B0:=ZC.1;have ZP:∀ r,|β r| ≤ B0:=ZC.2
 have vr:Q5 β:=z0L aM;have hMR:0<MR:=by dsimp only [MR];positivity
 have vp : -R≤R:=by linarith
 have ym:∀ p∈VN N,1≤p.1:=fun p hp=>(Xb.mp (mem_product.mp hp).1).1
 let d:=(VN N).card
 let e:Fin d ≃ {p // p∈VN N}:=(Fintype.equivFinOfCardEq (Fintype.card_coe (VN N))).symm
 let Ev:=EuclideanSpace ℝ (Fin d);let sl:Fin d→ℝ:=fun i => √(z2x R (e i).1)
 have hsl:∀ i,0<sl i:=fun i=>sqrt_pos.mpr (z2A hR (ym (e i).1 (e i).2)).2
 let uOf:Ev→ℝ→ℝ→ℝ:=fun y s t=>∑ i:Fin d,((sl i)⁻¹ * y.ofLp i)*z2y R (e i).1 s t
 let phiS:ℕ × ℕ→ℝ→ℝ→ℝ:=fun p s t=>z0Q R p.1*z0S R p.1 s*z0U p.2 t
 let gComp:Fin d→Ev→ℝ:=fun i y=>
  (sl i)⁻¹ * ∫ s in (-R)..R,∫ t in Q4..1,
   (β (linR s+uOf y s t)*phiS (e i).1 s t-E s t*z2y R (e i).1 s t)
 let T:Ev→Ev:=fun y=>WithLp.toLp 2 (fun i=>gComp i y)
 have yh:∀ p,Q0 (uncurry (z2y R p)):=fun p=>
  ((z2u R p.1).continuous.comp continuous_fst).mul ((z2t p.2).continuous.comp continuous_snd)
 have Z6:∀ p,Q0 (uncurry (phiS p)):=fun p=>
  ((Qj.mul ((z2v R p.1).continuous.comp continuous_fst))).mul
   ((z2t p.2).continuous.comp continuous_snd)
 have hTc:Q0 T:=by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>Qj.mul ?_)
  have v3e:Q0 (fun z:Ev × ℝ × ℝ=>
   β (linR z.2.1+uOf z.1 z.2.1 z.2.2)*phiS (e i).1 z.2.1 z.2.2 -
   E z.2.1 z.2.2*z2y R (e i).1 z.2.1 z.2.2):=by
   have hu:Q0 (fun z:Ev × ℝ × ℝ=>uOf z.1 z.2.1 z.2.2):=continuous_finsetSum Finset.univ fun j _=>
     (Qj.mul ((continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 (fun _:Fin d=>ℝ)).comp continuous_fst))).mul
      ((yh (e j).1).comp continuous_snd)
   have hl:Q0 (fun z:Ev × ℝ × ℝ=>linR z.2.1):=by
    dsimp only [linR];fun_prop
   exact ((vr.continuous.comp (hl.add hu)).mul ((Z6 (e i).1).comp continuous_snd)).sub
    ((hEc.comp continuous_snd).mul ((yh (e i).1).comp continuous_snd))
  exact z2D R v3e
 have v4R:∀ y:Ev,‖T y‖ ≤ MR:=fun y=>by
  set z:=T y;by_cases hz0 : ‖z‖ = 0
  · linarith
  have hzp:0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
  let coeff:ℕ × ℕ→ℝ:=fun p=>
   if hp:p∈VN N then (sl (e.symm ⟨p,hp⟩))⁻¹ * z.ofLp (e.symm ⟨p,hp⟩) else 0
  set w:ℝ→ℝ→ℝ:=fun s t=>∑ p∈VN N,coeff p*z2y R p s t
  set ws:ℝ→ℝ→ℝ:=fun s t=>∑ p∈VN N,coeff p*phiS p s t
  have Zp:∀(F:ℕ × ℕ→ℝ),∑ i:Fin d,F (e i).1=∑ p∈VN N,F p:=fun F=>by
   rw[←Finset.sum_attach (VN N) F]
   exact Fintype.sum_equiv e (fun i=>F (e i).1) (fun x=>F x.1) (fun _=>rfl)
  have Wz:∀ i:Fin d,coeff (e i).1=(sl i)⁻¹ * z.ofLp i:=fun i=>by
   simp[coeff,(e i).2]
  have v2t : ‖z‖ ^ 2=∫ s in (-R)..R,∫ t in Q4..1,(β (linR s+uOf y s t)*ws s t-E s t*w s t):=by
   have hz2 : ‖z‖ ^ 2=∑ i:Fin d,z.ofLp i*gComp i y:=by
    rw[EuclideanSpace.norm_eq,sq_sqrt (QE fun _ _=>Qg _)]
    refine Q8 rfl fun i _ => ?_
    rw[Xz,sq_abs,sq]
   rw[hz2]
   have Kr:∀ i:Fin d,z.ofLp i*gComp i y =∫ s in (-R)..R,∫ t in Q4..1,
     coeff (e i).1*(β (linR s+uOf y s t)*phiS (e i).1 s t -
      E s t*z2y R (e i).1 s t):=fun i=>by
    rw[Wz i];dsimp only [gComp]
    rw[show z.ofLp i*((sl i)⁻¹ * ∫ s in (-R)..R,∫ t in Q4..1,
     (β (linR s+uOf y s t)*phiS (e i).1 s t-E s t*z2y R (e i).1 s t)) =
     ((sl i)⁻¹ * z.ofLp i)*∫ s in (-R)..R,∫ t in Q4..1,
      (β (linR s+uOf y s t)*phiS (e i).1 s t-E s t*z2y R (e i).1 s t) by ring,
     ←Qz]
    exact QA fun s _=>(Qz _ _).symm
   simp_rw[Kr]
   rw[Zp (fun p=>∫ s in (-R)..R,∫ t in Q4..1,
    coeff p*(β (linR s+uOf y s t)*phiS p s t-E s t*z2y R p s t))]
   have Kk:Q0 (uncurry (fun s t=>β (linR s+uOf y s t))):=
    vr.continuous.comp (((by dsimp[linR];fun_prop:Q0 linR).comp continuous_fst).add
     (continuous_finsetSum Finset.univ fun j _=>Qj.mul (yh (e j).1)))
   have hpc:∀ p,Q0 (uncurry (fun s t=>
    coeff p*(β (linR s+uOf y s t)*phiS p s t-E s t*z2y R p s t))):=fun p=>
    Qj.mul ((Kk.mul (Z6 p)).sub (hEc.mul (yh p)))
   have v2e:∀ s,(∑ p∈VN N,∫ t in Q4..1,
    coeff p*(β (linR s+uOf y s t)*phiS p s t-E s t*z2y R p s t)) =
    ∫ t in Q4..1,∑ p∈VN N,coeff p*(β (linR s+uOf y s t)*phiS p s t-E s t*z2y R p s t):=fun s=>
    (Xd fun p _=>((hpc p).comp Qo).intervalIntegrable 0 1).symm
   rw[(Xd (f:=fun p s=>∫ t in Q4..1,
    coeff p*(β (linR s+uOf y s t)*phiS p s t-E s t*z2y R p s t)) fun p _=>
    (Xi (hpc p) 0 1).intervalIntegrable _ _).symm]
   refine QA fun s _ => ?_
   rw[v2e s]
   refine QA fun t _ => ?_
   dsimp only [w,ws]
   simp_rw[mul_sum,←sum_sub_distrib]
   exact Q8 rfl fun p _=>by ring
  have hpar:=z1g hR (VN N) coeff ym
  have hws2:(∫ s in (-R)..R,∫ t in Q4..1,(ws s t)^2) ≤ ‖z‖ ^ 2:=by
   have heq:(∫ s in (-R)..R,∫ t in Q4..1,(ws s t)^2) =∑ p∈VN N,(z0Q R p.1)^2*(coeff p)^2:=by
    rw[←hpar.2];exact QA fun s _=>
     QA fun t _=>by
      dsimp only [ws,phiS];congr 1;exact Q8 rfl fun _ _=>by ring
   rw[heq,←Zp (fun p=>(z0Q R p.1)^2*(coeff p)^2),EuclideanSpace.norm_eq,sq_sqrt (QE fun _ _=>Qg _)]
   refine Qv fun i _ => ?_
   rw[Wz i,norm_eq_abs,sq_abs,mul_pow,inv_pow,sq_sqrt (z2A hR (ym (e i).1 (e i).2)).2.le]
   have vd:(z0Q R (e i).1.1)^2*(z2x R (e i).1)⁻¹ ≤ 1:=
    (mul_inv_le_iff₀ (z2A hR (ym (e i).1 (e i).2)).2).mpr
     (by unfold z2x;linarith[Qg (z0T (e i).1.2)])
   calc (z0Q R (e i).1.1)^2*((z2x R (e i).1)⁻¹ * (z.ofLp i)^2)
    = ((z0Q R (e i).1.1)^2*(z2x R (e i).1)⁻¹)*(z.ofLp i)^2:=by ring
    _≤1*(z.ofLp i)^2:=Qc vd (Qg _)
    _=(z.ofLp i)^2:=one_mul _
  have Z9:(∫ s in (-R)..R,∫ t in Q4..1,(w s t)^2) ≤(2*R/Xc)^2 * ‖z‖ ^ 2:=by
   have heq:(∫ s in (-R)..R,∫ t in Q4..1,(w s t)^2) =∑ p∈VN N,(coeff p)^2:=hpar.1
   rw[heq,←Zp (fun p=>(coeff p)^2),EuclideanSpace.norm_eq,sq_sqrt (QE fun _ _=>Qg _),mul_sum]
   refine Qv fun i _ => ?_
   rw[Wz i,norm_eq_abs,sq_abs,mul_pow,inv_pow,sq_sqrt (z2A hR (ym (e i).1 (e i).2)).2.le]
   have v2F:(z2x R (e i).1)⁻¹ ≤ (2*R/Xc)^2:=by
    have hlo:=(z2A hR (ym (e i).1 (e i).2)).1;have h1:=inv_anti₀ (by positivity) hlo
    rwa [←inv_pow,inv_div] at h1
   exact Qc v2F (Qg _)
  have v1u:∀(U V:ℝ→ℝ→ℝ) (MU A:ℝ),Q0 (uncurry U)→Q0 (uncurry V) →0≤MU→0<A →
   (∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,|U s t| ≤ MU) →
   (∫ s in (-R)..R,∫ t in Q4..1,(V s t)^2)≤A^2 →
   (∫ s in (-R)..R,∫ t in Q4..1,U s t*V s t) ≤MU * √(2*R)*A:=by
   intro U V MU A Yp hVc hMU hA hUbd hV2
   set γ:=A / √(2*R);have hγ:0<γ:=div_pos hA (sqrt_pos.mpr (by positivity))
   have yH:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,
    U s t*V s t≤MU*((γ/2)+(2*γ)⁻¹ * (V s t)^2):=fun s hs t ht=>by
    have h1:U s t*V s t≤MU * |V s t| := by
     calc U s t*V s t ≤ |U s t*V s t| := QO _
      _ = |U s t| * |V s t| := abs_mul _ _
      _≤MU * |V s t| := Qc (hUbd s hs t ht) (Qh _)
    have h2 : |V s t| ≤ γ/2+(2*γ)⁻¹ * (V s t)^2:=by
     have V2:γ/2+(2*γ)⁻¹ * (V s t)^2=(γ^2+(V s t)^2)/(2*γ):=by
      have hγ0:=hγ.ne';field_simp[hγ0]
     rw[V2,le_div_iff₀ (by positivity)]
     nlinarith[Qg (|V s t| - γ),sq_abs (V s t)]
    exact X1 h1 (Qb h2 hMU)
   have v0T:Q0 (uncurry (fun s t=>(V s t)^2)):=(Qi 2).comp hVc
   calc (∫ s in (-R)..R,∫ t in Q4..1,U s t*V s t)
    ≤ ∫ s in (-R)..R,∫ t in Q4..1,MU*(γ/2+(2*γ)⁻¹ * (V s t)^2):=Q9 vp ((Xi
           (Yp.mul hVc) 0 1).intervalIntegrable _ _)
          ((Xi (Qj.mul (Qj.add (Qj.mul v0T))) 0 1).intervalIntegrable _ _)
          fun s hs=>Q9 Qd (((Yp.mul hVc).comp Qo).intervalIntegrable 0 1) ((Qj.mul (Qj.add (Qj.mul
            (v0T.comp Qo)))).intervalIntegrable 0 1)
           fun t ht=>yH s hs t ht
    _=MU*(R*γ+(2*γ)⁻¹ * ∫ s in (-R)..R,∫ t in Q4..1,(V s t)^2):=by
     simp_rw[Qz]
     have J6:∀ s,(∫ t in Q4..1,(γ/2+(2*γ)⁻¹ * (V s t)^2)) =
      γ/2+(2*γ)⁻¹ * ∫ t in Q4..1,(V s t)^2:=fun s=>by
      have iv:Q2 (fun t=>(V s t)^2) Qu 0 1:=(v0T.comp Qo).intervalIntegrable 0 1
      rw[QB intervalIntegrable_const (iv.const_mul _),Qz,QD,QR]
      ring
     rw[QA fun s _=>J6 s]
     have ivs:Q2 (fun s=>∫ t in Q4..1,(V s t)^2)
      volume (-R) R:=
      (Xi v0T 0 1).intervalIntegrable _ _
     rw[QB intervalIntegrable_const (ivs.const_mul _),Qz,QD,QR]
     ring
    _≤MU*(R*γ+(2*γ)⁻¹ * A^2):=Qb
      (add_le_add_right (Qb hV2 (by positivity)) _) hMU
    _=MU * √(2*R)*A:=by
     set sr := √(2*R);have hsr:0<sr:=sqrt_pos.mpr (by positivity)
     have v4T:R=sr^2/2:=by dsimp only [sr];rw[sq_sqrt (by positivity)];ring
     have h1:R*γ+(2*γ)⁻¹ * A^2=sr*A:=by
      change R*(A/sr)+(2*(A/sr))⁻¹ * A^2=sr*A
      rw[v4T];have ha0:=hA.ne';have hr0:=hsr.ne';field_simp[ha0,hr0];ring
     rw[h1,mul_assoc]
  have Kk:Q0 (uncurry (fun s t=>β (linR s+uOf y s t))):=
   vr.continuous.comp (((by dsimp[linR];fun_prop:Q0 linR).comp continuous_fst).add
    (continuous_finsetSum Finset.univ fun j _=>Qj.mul (yh (e j).1)))
  have hwc:Q0 (uncurry w):=continuous_finsetSum (VN N) fun p _=>Qj.mul (yh p)
  have hwsc:Q0 (uncurry ws):=continuous_finsetSum (VN N) fun p _=>Qj.mul (Z6 p)
  have b1:=v1u (fun s t=>β (linR s+uOf y s t)) ws B0 ‖z‖ Kk hwsc hB0.le hzp
   (fun s _ t _=>ZP _) hws2
  set A2:=(2*R/Xc) * ‖z‖
  have b2:=v1u (fun s t => -E s t) w EM A2 hEc.neg hwc hEM (by dsimp[A2];positivity)
   (fun s hs t ht=>by rw[abs_neg];exact v04 s hs t ht)
   (by dsimp only [A2];rwa [mul_pow])
  have ZU : ‖z‖ ^ 2 =(∫ s in (-R)..R,∫ t in Q4..1,β (linR s+uOf y s t)*ws s t) +
   (∫ s in (-R)..R,∫ t in Q4..1,(-E s t)*w s t):=by
   rw[v2t]
   have h1c:=Kk.mul hwsc;have h2c:=hEc.neg.mul hwc
   rw[←QB ((Xi h1c 0 1).intervalIntegrable _ _) ((Xi h2c 0 1).intervalIntegrable _ _)]
   refine QA fun s _ => ?_
   have i1:Q2 (fun t=>β (linR s+uOf y s t)*ws s t) Qu 0 1:=(h1c.comp Qo).intervalIntegrable 0 1
   have i2:Q2 (fun t=>(-E s t)*w s t) Qu 0 1:=(h2c.comp Qo).intervalIntegrable 0 1
   rw[←QB i1 i2]
   exact QA fun t _=>by ring
  have v0p : ‖z‖ ^ 2≤MR * ‖z‖ := by
   have:B0 * √(2*R) * ‖z‖ + EM * √(2*R)*A2 =((B0+(2*R/Xc)*EM) * √(2*R)) * ‖z‖ := by dsimp[A2];ring
   dsimp only [MR];linarith
  nlinarith
 obtain⟨y,hy,hfix⟩:=z0J hMR.le T hTc.continuousOn
  fun x _=>by rw[mem_closedBall,dist_zero_right];exact v4R x
 let c:ℕ × ℕ→ℝ:=fun p=>if hp:p∈VN N then (sl (e.symm ⟨p,hp⟩))⁻¹ * y.ofLp (e.symm ⟨p,hp⟩) else 0
 have Zp:∀(F:ℕ × ℕ→ℝ),∑ i:Fin d,F (e i).1=∑ p∈VN N,F p:=fun F=>by
  rw[←Finset.sum_attach (VN N) F]
  exact Fintype.sum_equiv e (fun i=>F (e i).1) (fun x=>F x.1) (fun _=>rfl)
 have VE:∀ s t,uOf y s t=∑ q∈VN N,c q*z2y R q s t:=fun s t=>by
  dsimp only [uOf];rw[←Zp (fun q=>c q*z2y R q s t)]
  exact Q8 rfl fun i=>by simp[c,(e i).2]
 refine⟨c,fun p hp=>dif_neg hp,?_,fun p hp => ?_⟩
 · rw[←Zp (fun p=>z2x R p*(c p)^2)]
   have heq:∑ i:Fin d,z2x R (e i).1*(c (e i).1)^2 = ‖y‖ ^ 2:=by
    rw[EuclideanSpace.norm_eq,sq_sqrt (QE fun _ _=>Qg _)]
    refine Q8 rfl fun i _ => ?_
    have hco:c (e i).1=(sl i)⁻¹ * y.ofLp i:=by simp[c,(e i).2]
    rw[hco,norm_eq_abs,sq_abs,mul_pow,inv_pow,
     sq_sqrt (z2A hR (ym (e i).1 (e i).2)).2.le,←mul_assoc,
     mul_inv_cancel₀ (z2A hR (ym (e i).1 (e i).2)).2.ne',one_mul]
   rw[heq]
   have hyn : ‖y‖ ≤ MR:=by simpa[mem_closedBall,dist_zero_right] using hy
   exact X4 (norm_nonneg y) hyn 2
 · intro u us
   set i:=e.symm ⟨p,hp⟩;have hei:(e i).1=p:=by simp[i]
   have hfi:gComp i y=y.ofLp i:=by
    have:=congr_arg (fun v:Ev=>v.ofLp i) hfix;exact this
   have JB:z2x R p*c p =∫ s in (-R)..R,∫ t in Q4..1,
     (β (linR s+u s t)*phiS p s t-E s t*z2y R p s t):=by
    have hcp:c p=(sl i)⁻¹ * y.ofLp i:=by simp[c,hp,i]
    rw[hcp,←hfi];dsimp only [gComp];rw[hei]
    have hsl2:z2x R p*((sl i)⁻¹ * (sl i)⁻¹)=1:=by
     rw[←mul_inv,←sq,←hei,sq_sqrt (z2A hR (ym (e i).1 (e i).2)).2.le,
      mul_inv_cancel₀ (z2A hR (ym (e i).1 (e i).2)).2.ne']
    simp_rw[VE]
    set I:=∫ s in (-R)..R,∫ t in Q4..1,(β (linR s+u s t)*phiS p s t-E s t*z2y R p s t)
    calc z2x R p*((sl i)⁻¹ * ((sl i)⁻¹ * I))
     = (z2x R p*((sl i)⁻¹ * (sl i)⁻¹))*I:=by ring
     _=I:=by rw[hsl2,one_mul]
   have y2:Q0 (uncurry u):=continuous_finsetSum (VN N) fun q _=>Qj.mul (yh q)
   have husc:Q0 (uncurry us):=continuous_finsetSum (VN N) fun q _=>Qj.mul (Z6 q)
   have ZE:Q0 (uncurry (fun s t=>linR s+u s t)):=
    ((by dsimp[linR];fun_prop:Q0 linR).comp continuous_fst).add y2
   have y4:Q0 (uncurry (fun s t=>linSlope+us s t)):=Qj.add husc
   have hA:Q0 (uncurry (fun s t=>β (linR s+u s t)*phiS p s t)):=(vr.continuous.comp ZE).mul (Z6 p)
   have hB:Q0 (uncurry
    (fun s t=>deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t)):=
    (((vr.continuous_deriv (by simp)).comp ZE).mul y4).mul (yh p)
   have hC:Q0 (uncurry (fun s t=>E s t*z2y R p s t)):=hEc.mul (yh p)
   have hibp:(∫ s in (-R)..R,∫ t in Q4..1,β (linR s+u s t)*phiS p s t) =
    -(∫ s in (-R)..R,∫ t in Q4..1,deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t):=by
    rw[z2c vp hA.continuousOn,z2c vp hB.continuousOn,←intervalIntegral.integral_neg]
    refine QA fun t _ => ?_
    have hd:∀ s∈uIcc (-R) R,Q3 (fun x=>β (linR x+u x t)*z2y R p x t)
      (deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t +
       β (linR s+u s t)*phiS p s t) s:=fun s _=>by
     have hld:Q3 linR linSlope s:=by
      dsimp only [linR,linSlope]
      exact (((Qn s).const_mul _).const_add _).congr_deriv (by ring)
     have hud:Q3 (fun x=>u x t) (us s t) s:=by
      dsimp only [u,us]
      simpa[z2y,mul_assoc] using HasDerivAt.fun_sum fun q _=>
       ((z13 R q.1 s).mul_const (z0U q.2 t)).const_mul (c q)
     have hβd:Q3 (fun x=>β (linR x+u x t))
      (deriv β (linR s+u s t)*(linSlope+us s t)) s:=
      HasDerivAt.comp (h₂:=β) s
       ((vr.differentiable (by simp)).differentiableAt.hasDerivAt) (hld.add hud)
     have hpd:Q3 (fun x=>z2y R p x t) (phiS p s t) s:=by
      dsimp only [z2y,phiS]
      exact (z13 R p.1 s).mul_const (z0U p.2 t)
     exact (hβd.mul hpd).congr_deriv (by ring)
    have i1:Q2
     (fun s=>deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t)
     volume (-R) R:=(hB.comp Qw).intervalIntegrable _ _
    have i2:Q2 (fun s=>β (linR s+u s t)*phiS p s t) volume (-R) R:=
     (hA.comp Qw).intervalIntegrable _ _
    have vh:=Qq hd (i1.add i2);have JW:=z15 hR p.1
    rw[show z2y R p R t=0 by simp[z2y,JW.2],
     show z2y R p (-R) t=0 by simp[z2y,JW.1],mul_zero,mul_zero,sub_self,
     QB i1 i2] at vh;linarith
   have hsp1:(∫ s in (-R)..R,∫ t in Q4..1,(β (linR s+u s t)*phiS p s t-E s t*z2y R p s t)) =
    (∫ s in (-R)..R,∫ t in Q4..1,β (linR s+u s t)*phiS p s t) -
    (∫ s in (-R)..R,∫ t in Q4..1,E s t*z2y R p s t):=by
    rw[←QC ((Xi hA 0 1).intervalIntegrable _ _) ((Xi hC 0 1).intervalIntegrable _ _)]
    refine QA fun s _ => ?_
    have i1:Q2 (fun t=>β (linR s+u s t)*phiS p s t) Qu 0 1:=(hA.comp Qo).intervalIntegrable 0 1
    have i2:Q2 (fun t=>E s t*z2y R p s t) Qu 0 1:=(hC.comp Qo).intervalIntegrable 0 1
    exact QC i1 i2
   have hsp2:(∫ s in (-R)..R,∫ t in Q4..1,
    (deriv β (linR s+u s t)*(linSlope+us s t)+E s t)*z2y R p s t) =
    (∫ s in (-R)..R,∫ t in Q4..1,deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t) +
    (∫ s in (-R)..R,∫ t in Q4..1,E s t*z2y R p s t):=by
    simp_rw[add_mul]
    rw[←QB ((Xi hB 0 1).intervalIntegrable _ _) ((Xi hC 0 1).intervalIntegrable _ _)]
    refine QA fun s _ => ?_
    have i1:Q2
     (fun t=>deriv β (linR s+u s t)*(linSlope+us s t)*z2y R p s t) Qu 0 1:=
     (hB.comp Qo).intervalIntegrable 0 1
    have i2:Q2 (fun t=>E s t*z2y R p s t) Qu 0 1:=(hC.comp Qo).intervalIntegrable 0 1
    exact QB i1 i2
   linarith
private lemma z2F {G:ℝ→ℝ→ℝ} (hG:Q5 (uncurry G)) (m:ℕ) :
 Q5 (uncurry fun s t=>iteratedDeriv m (G s) t):=by
 induction m with
 | zero=>simpa only [iteratedDeriv_zero] using hG
 | succ m ih=>
  have h1:Q5 (fun p:ℝ × ℝ=>
   (fderiv ℝ (uncurry fun s t=>iteratedDeriv m (G s) t) p) (0,1)):=
   (ih.fderiv_right (m:=(⊤ : ℕ∞)) (by norm_cast)).clm_apply QT
  have heq:(uncurry fun s t=>iteratedDeriv (m+1) (G s) t) =
   fun p:ℝ × ℝ=>(fderiv ℝ (uncurry fun s t=>iteratedDeriv m (G s) t) p) (0,1):=
   funext fun p=>by
    simp only [uncurry,iteratedDeriv_succ]
    exact (HasFDerivAt.comp_hasDerivAt (l:=uncurry fun s t=>iteratedDeriv m (G s) t) p.2
     (ih.differentiable (by simp)).differentiableAt.hasFDerivAt
     ((Xh p.2 p.1).prodMk (Qn p.2))).deriv
  rwa [heq]
private lemma z2G {b1 b2 e1 B1 B2 E1 a u v w:ℝ}
 (Vf : |b1| ≤ B1) (hb2 : |b2| ≤ B2) (he1 : |e1| ≤ E1) :
 (b2*u*(a+v)+b1*w+e1)^2 ≤(6*B2^2*a^2)*u^2+(3*B2^2)*u^4+(3*B2^2)*v^4 +(3*B1^2)*w^2+3*E1^2:=by
 have s1:b1^2≤B1^2:=by rw[←sq_abs b1];exact X4 (Qh _) Vf 2
 have s2:b2^2≤B2^2:=by rw[←sq_abs b2];exact X4 (Qh _) hb2 2
 have se:e1^2≤E1^2:=by rw[←sq_abs e1];exact X4 (Qh _) he1 2
 have h3:(b2*u*(a+v)+b1*w+e1)^2 ≤3*(b2^2*(u^2*(a+v)^2))+3*(b1^2*w^2)+3*e1^2:=by
  nlinarith[Qg (b2*u*(a+v)-b1*w),Qg (b2*u*(a+v)-e1),Qg (b1*w-e1)]
 have hq:u^2*(a+v)^2≤2*a^2*u^2+u^4+v^4:=by
  have h0:(a+v)^2≤2*a^2+2*v^2:=by nlinarith[Qg (a-v)]
  nlinarith[Qb h0 (Qg u),Qg (u^2-v^2)]
 have hx:b2^2*(u^2*(a+v)^2)≤B2^2*(2*a^2*u^2+u^4+v^4):=X1 (Qc s2 (QG (Qg u) (Qg (a+v))))
   (Qb hq (Qg B2))
 have hy:b1^2*w^2≤B1^2*w^2:=Qc s1 (Qg w);linarith
private lemma z2H {R:ℝ}(hR:0<R) (S:Finset (ℕ × ℕ)) (c:ℕ × ℕ→ℝ) (i:ℕ) (s t:ℝ) :
 (|∑ p∈S,c p*z0R R p.1 s*iteratedDeriv i (z0U p.2) t| ≤(√R)⁻¹ * √2*∑ p∈S,|c p| * (z0T p.2)^i) ∧
 (|∑ p∈S,c p*(z0Q R p.1*z0S R p.1 s)*iteratedDeriv i (z0U p.2) t| ≤
  (√R)⁻¹ * √2*∑ p∈S,|c p| * z0Q R p.1*(z0T p.2)^i):=by
 refine⟨?_,?_⟩ <;> rw[mul_sum] <;> refine X1 (Finset.abs_sum_le_sum_abs _ _) (Qv fun p _ => ?_)
 · have bs:=(z16 hR p.1 s).1;have bp:=z17 (z2n p.2 i) t
   rw[z2r,abs_mul,abs_mul,abs_mul,abs_mul,z2q,one_mul,abs_pow,QP (z0X p.2)]
   calc |c p| * |z0R R p.1 s| * ((z0T p.2)^i * |z0U (z2n p.2 i) t|)
    = (|z0R R p.1 s| * |z0U (z2n p.2 i) t|)*(|c p| * (z0T p.2)^i):=by ring
    _≤((√R)⁻¹ * √2)*(|c p| * (z0T p.2)^i):=Qc (mul_le_mul bs bp (Qh _) (by positivity))
      (QG (Qh _) (QI (z0X p.2) i))
 · have bc:=(z16 hR p.1 s).2;have bp:=z17 (z2n p.2 i) t
   have hm:0≤z0Q R p.1:=by unfold z0Q;positivity
   rw[z2r,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,QP hm,z2q,one_mul,abs_pow,QP (z0X p.2)]
   calc |c p| * (z0Q R p.1 * |z0S R p.1 s|)*((z0T p.2)^i * |z0U (z2n p.2 i) t|)
    = (|z0S R p.1 s| * |z0U (z2n p.2 i) t|) *(|c p| * z0Q R p.1*(z0T p.2)^i):=by ring
    _≤((√R)⁻¹ * √2)*(|c p| * z0Q R p.1*(z0T p.2)^i):=Qc (mul_le_mul bc bp (Qh _) (by positivity))
      (QG (QG (Qh _) hm) (QI (z0X p.2) i))
private lemma z2I {α β:Type*}[NormedAddCommGroup α] [NormedSpace ℝ α]
 (S:Finset β) (g:β → α → ℝ) (hg:∀ q∈S,Q5 (g q)) :
 Q5 (fun p=>∑ q∈S,g q p):=
 ContDiff.sum hg
private lemma z2J {E:ℝ→ℝ→ℝ} {β linR:ℝ→ℝ}
 {R linSlope Sr A Ctop Ej:ℝ} {Bβ CsupL:ℕ→ℝ} {cSeq:ℕ→ℕ × ℕ→ℝ}
 {k N:ℕ}(hk:1≤k) (hR:0<R) (hSr:0<Sr) (hA:0≤A) (yS:0≤Ctop) (hEj:0<Ej)
 (hEc:Q5 (uncurry E))
 (vr:Q5 β)
 (y6:∀ r,0<Bβ r∧∀ x,|iteratedDeriv r β x| ≤ Bβ r)
 (Kd:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,
  |iteratedDeriv (k+1) (fun y=>E s y) t| ≤ Ej)
 (y1:∀ l,0≤CsupL l∧∀(β' u:ℝ→ℝ),Q5 β'→Q5 u →(∀ m≤l,∀ x,|iteratedDeriv m β' x| ≤ Bβ (m+1)) →
  (∀ i,1≤ i→i≤l→∀ t,|iteratedDeriv i u t| ≤ A) →
  ∀ t,|iteratedDeriv l (β'∘u) t| ≤ CsupL l)
 (V0:∀(β' u:ℝ→ℝ),Q5 β'→Q5 u →(∀ m≤k+1,∀ x,|iteratedDeriv m β' x| ≤ Bβ (m+1)) →
  (∀ i,1≤ i→i≤k→∀ t,|iteratedDeriv i u t| ≤ A) →
  ∀ t,|iteratedDeriv (k+1) (β'∘u) t| ≤Bβ (1+1) * |iteratedDeriv (k+1) u t| + Ctop)
 (W5:∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq N p)^2≤Sr)
 (yX:∀ i,1≤ i→i≤k→∀ s t,
  |iteratedDeriv i (fun y=>linR s+∑ q∈VN N,cSeq N q*z2y R q s y) t| ≤ A)
 (yF:∀ i≤k-1,∀ s t,
  |iteratedDeriv i (fun y=>linSlope +∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 y)) t| ≤ A)
 (YE:Q5 (uncurry (fun s t=>linSlope +∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t))))
 (Jq:Q5 (uncurry (fun s t=>deriv β (linR s+∑ q∈VN N,cSeq N q*z2y R q s t))))
 (v2A:Continuous linR)
 (vX:∀ m,(∫ s in (-R)..R,∫ t in Q4..1,
   (iteratedDeriv m (fun y=>∑ q∈VN N,cSeq N q*z2y R q s y) t)^2) =
   ∑ p∈VN N,(z0T p.2)^(2*m)*(cSeq N p)^2 ∧
  (∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv m (fun y=>
    ∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 y)) t)^2) =
   ∑ p∈VN N,(z0Q R p.1)^2*(z0T p.2)^(2*m)*(cSeq N p)^2) :
 let yC:ℝ:=(∑ l∈range (k+1),CsupL l)*A+Ctop*A
 let yT:ℝ:=(4:ℝ)^(2*(k+1)) *((Bβ 1)^2*Sr+(Bβ 2*A)^2*Sr+2*R*yC^2 +2*(Bβ 2*A)^2*Sr+2*R*(Ctop*A)^2)
 (∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv (k+1) (fun y=>
   deriv β (linR s+∑ q∈VN N,cSeq N q*z2y R q s y) *
    (linSlope+∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 y)) +
   E s y) t)^2) ≤
  2*(((k+2:ℕ):ℝ)^2)*yT+4*R*Ej^2:=by
 intro yC yT
 set Yv:ℝ:=2*(((k+2:ℕ):ℝ)^2)*yT+4*R*Ej^2;have vp : -R≤R:=by linarith
 let uN:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*z2y R q s t
 let usN:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
 let fN:ℝ→ℝ→ℝ:=fun s t=>linR s+uN s t
 let fsN:ℝ→ℝ→ℝ:=fun s t=>linSlope+usN s t
 let FN:ℝ→ℝ→ℝ:=fun s t=>deriv β (fN s t)*fsN s t+E s t
 set r:ℕ:=k-1;have hkr:k=r+1:=by omega
 have Kc:0≤yT:=by
  have:=(y6 1).1;have:=(y6 2).1
  have:0≤yC:=QF (QG (QE fun l _=>(y1 l).1) hA)
   (QG yS hA)
  dsimp only [yT];positivity
 let yB:ℕ→ℝ→ℝ→ℝ:=fun l s t=>
  (Nat.choose (k+1) l:ℝ) *iteratedDeriv l (deriv β∘fN s) t*iteratedDeriv (k+1-l) (fsN s) t
 have KH:∀ l,Continuous (uncurry (yB l)):=fun l=>
  (Qj.mul (z2F Jq l).continuous).mul (z2F YE (k+1-l)).continuous
 have v4n:∀ l∈range (k+2),z1x (yB l) 0 R≤yT:=fun l hl=>by
  have hlk:l≤k+1:=Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hbin:(Nat.choose (k+1) l:ℝ)≤(4:ℝ)^(k+1):=
   X1 (b:=(2:ℝ)^(k+1)) (by exact_mod_cast Nat.choose_le_two_pow (k+1) l)
    (X4 (by norm_num) (by norm_num) (k+1))
  have Yd:=z1V (s₀:=0) hR (by positivity:0≤(4:ℝ)^(k+1))
   (continuousOn_const (c:=(Nat.choose (k+1) l:ℝ)))
   (by
    have hc:=KH l;by_cases h0:(Nat.choose (k+1) l:ℝ)=0
    · exact absurd h0 (Nat.cast_ne_zero.mpr (Nat.choose_pos hlk).ne')
    · have:uncurry (fun s t=>
       iteratedDeriv l (deriv β∘fN s) t*iteratedDeriv (k+1-l) (fsN s) t) =
       fun p=>(Nat.choose (k+1) l:ℝ)⁻¹ * yB l p.1 p.2:=by
       ext p
       dsimp only [uncurry,yB]
       rw[←mul_assoc,←mul_assoc,inv_mul_cancel₀ h0,one_mul]
      rw[this];exact (Qj.mul hc).continuousOn)
   fun _ _ _ _=>by rw[QP (Nat.cast_nonneg _)];exact hbin
  have YA:z1x (yB l) 0 R=z1x (fun s t=>(Nat.choose (k+1) l:ℝ) *
   (iteratedDeriv l (deriv β∘fN s) t*iteratedDeriv (k+1-l) (fsN s) t)) 0 R:=
   z1T hR.le fun _ _ _=>by dsimp[yB];ring
  rw[←YA,show ((4:ℝ)^(k+1))^2=(4:ℝ)^(2*(k+1)) by ring] at Yd
  refine X1 Yd (Qb ?_ (by positivity))
  set vN:ℝ→ℝ→ℝ:=fun s t=>iteratedDeriv l (deriv β∘fN s) t*iteratedDeriv (k+1-l) (fsN s) t
  have J7:Continuous (uncurry vN):=by
   have h0:(Nat.choose (k+1) l:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos hlk).ne'
   have:uncurry vN =fun p=>(Nat.choose (k+1) l:ℝ)⁻¹ * yB l p.1 p.2:=by
    ext p;dsimp only [uncurry,vN,yB]
    rw[←mul_assoc,←mul_assoc,inv_mul_cancel₀ h0,one_mul]
   rw[this];exact Qj.mul (KH l)
  have Ym:∀ m≥1,∀ s t,iteratedDeriv m (fsN s) t=iteratedDeriv m (usN s) t:=fun m hm s t=>by
   obtain⟨m',rfl⟩:∃ m',m=m'+1:=⟨m-1,by omega⟩
   rw[iteratedDeriv_succ',show deriv (fsN s)=deriv (usN s) from
    funext fun y=>by exact deriv_const_add (c:=linSlope) (f:=usN s) (x:=y),
    ←iteratedDeriv_succ']
  have Wp:∀ s,Q5 (fN s):=fun s=>
   QT.add (ContDiff.sum fun q _=>QT.mul (QT.mul (z2t q.2)))
  rcases l with _ | _ | l'
  ·
   have h1:z1x vN 0 R≤(Bβ 1)^2 *z1x (fun s t=>iteratedDeriv (k+1) (usN s) t) 0 R:=by
    have v39:z1x vN 0 R=z1x (fun s t=>
     deriv β (fN s t)*iteratedDeriv (k+1) (usN s) t) 0 R:=
     z1T hR.le fun s _ t=>by
      rw[show vN s t=deriv β (fN s t)*iteratedDeriv (k+1) (fsN s) t from rfl,Ym (k+1) (by omega)]
    rw[v39]
    have v22:ContinuousOn (uncurry
     (fun s t=>iteratedDeriv (k+1) (usN s) t))
     (Icc (0-R) (0+R) ×ˢ Icc (0:ℝ) 1):=
     (z2F (G:=usN) (ContDiff.sum fun q _=>
      QT.mul ((QT.mul ((z2v R q.1).comp QV)).mul
       ((z2t q.2).comp QW))) (k+1)).continuous.continuousOn
    have v1O:ContinuousOn (uncurry (fun s t=>deriv β (fN s t)))
     (Icc (0-R) (0+R) ×ˢ Icc (0:ℝ) 1):=
     ((vr.continuous_deriv (by simp)).comp
      ((v2A.comp continuous_fst).add (continuous_finsetSum (VN N) fun q _=>Qj.mul
        (((z2u R q.1).continuous.comp continuous_fst).mul
         ((z2t q.2).continuous.comp continuous_snd))))).continuousOn
    exact z1V hR (y6 1).1.le v1O v22 fun _ _ _ _=>by
     simpa[iteratedDeriv_one] using (y6 1).2 _
   have h2:z1x (fun s t=>iteratedDeriv (k+1) (usN s) t) 0 R≤Sr:=by
    unfold z1x;simp only [zero_sub,zero_add];rw[(vX (k+1)).2]
    refine X1 (Qv fun p _=>Qc ?_ (Qg _)) (W5)
    set μ:=z0Q R p.1;set ν:=z0T p.2
    have Vw:μ^2*ν^2≤(z2x R p)^2:=by
     unfold z2x;change μ^2*ν^2≤(μ^2+ν^2)^2
     nlinarith[Qg μ,Qg ν]
    have v1K:(ν^2)^k≤(1+ν^2)^k:=X4 (Qg ν) (by linarith) k
    calc μ^2*ν^(2*(k+1))=(μ^2*ν^2)*(ν^2)^k:=by ring
     _≤(z2x R p)^2*(1+ν^2)^k:=mul_le_mul Vw v1K (by positivity) (by positivity)
   have:=Qb h2 (Qg (Bβ 1))
   linarith[show 0≤(Bβ 2*A)^2*Sr+2*R*yC^2 +2*(Bβ 2*A)^2*Sr+2*R*(Ctop*A)^2 by
    have:0≤yC:=QF (QG (QE fun j _=>(y1 j).1) hA) (QG yS hA);positivity]
  ·
   have v34:∀ s t,|iteratedDeriv 1 (deriv β∘fN s) t| ≤ Bβ 2*A:=fun s t=>by
    rw[iteratedDeriv_one]
    have hd:=HasDerivAt.comp (h₂:=deriv β) t
     (((z1i vr).differentiable
      (by simp)).differentiableAt.hasDerivAt)
     (((Wp s).differentiable (by simp)).differentiableAt.hasDerivAt)
    rw[hd.deriv,abs_mul]
    have hβ2 : |deriv (deriv β) (fN s t)| ≤ Bβ 2:=by
     simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (y6 2).2 (fN s t)
    have hf1 : |deriv (fN s) t| ≤ A:=by
     simpa only [iteratedDeriv_one] using yX 1 le_rfl hk s t
    exact mul_le_mul hβ2 hf1 (Qh _) (y6 2).1.le
   have v40:z1x (fun s t=>iteratedDeriv k (usN s) t) 0 R≤Sr:=by
    unfold z1x;simp only [zero_sub,zero_add];rw[(vX k).2]
    refine X1 (Qv fun p _=>Qc ?_ (Qg _)) (W5)
    set μ:=z0Q R p.1;set ν:=z0T p.2
    have Vw:μ^2*ν^2≤(z2x R p)^2:=by
     unfold z2x;change μ^2*ν^2≤(μ^2+ν^2)^2
     nlinarith[Qg μ,Qg ν]
    have v1J:(ν^2)^r≤(1+ν^2)^k:=X1 (X4 (Qg ν) (by linarith) r)
      (pow_le_pow_right₀ (by linarith[Qg ν]) (by omega))
    calc μ^2*ν^(2*k)=(μ^2*ν^2)*(ν^2)^r:=by rw[hkr];ring
     _≤(z2x R p)^2*(1+ν^2)^k:=mul_le_mul Vw v1J (by positivity) (by positivity)
   have JN:Continuous (uncurry (fun s t=>iteratedDeriv k (usN s) t)):=
    (z2F (G:=usN) (ContDiff.sum fun q _=>
     QT.mul ((QT.mul ((z2v R q.1).comp QV)).mul ((z2t q.2).comp QW))) k).continuous
   have h1:z1x vN 0 R≤(Bβ 2*A)^2*Sr:=by
    have hrr':(0:ℝ)-R≤0+R:=by linarith
    calc z1x vN 0 R
     ≤ ∫ s in ((0:ℝ)-R)..(0+R),∫ t in Q4..1,(Bβ 2*A)^2*(iteratedDeriv k (usN s) t)^2:=Q9 hrr' ((Xi
            (J7.pow 2) 0 1).intervalIntegrable _ _)
           ((Xi (Qj.mul (JN.pow 2)) 0 1).intervalIntegrable _ _)
           fun s _=>Q9 Qd ((((continuous_pow 2).comp J7).comp Qo).intervalIntegrable 0 1)
            ((Qj.mul (((continuous_pow 2).comp JN).comp Qo)).intervalIntegrable 0 1)
            fun t _=>by
             dsimp only [vN]
             rw[Nat.add_sub_cancel,Ym k hk,mul_pow]
             exact Qc
              (by
               simpa[sq_abs] using X4 (Qh _) (v34 s t) 2) (Qg _)
     _=(Bβ 2*A)^2*z1x (fun s t=>iteratedDeriv k (usN s) t) 0 R:=by
      simp_rw[Qz];rfl
     _≤(Bβ 2*A)^2*Sr:=Qb v40 (Qg _)
   have ZB:0≤yC:=QF
    (QG (QE fun j _=>(y1 j).1) hA) (QG yS hA)
   linarith[show 0≤(Bβ 1)^2*Sr+2*R*yC^2 +2*(Bβ 2*A)^2*Sr+2*R*(Ctop*A)^2 by positivity]
  · by_cases htop_l:l'+2≤k
    ·
     have ZB:0≤yC:=QF
      (QG (QE fun j _=>(y1 j).1) hA) (QG yS hA)
     have h1:=z1U (s₀:=0) hR ZB J7.continuousOn fun s _ t _=>by
      dsimp only [vN];rw[abs_mul]
      have b1:=(y1 (l'+2)).2 (deriv β) (fN s)
       (z1i vr) (Wp s)
       (fun m _ x=>by rw[←iteratedDeriv_succ'];exact (y6 (m+1)).2 x)
       (fun i ye hil x=>yX i ye (by omega) s x) t
      have b2:=yF (k+1-(l'+2)) (by omega) s t
      have v0z:CsupL (l'+2)≤∑ j∈range (k+1),CsupL j:=single_le_sum (fun j _=>(y1 j).1)
        (mem_range.mpr (by omega))
      calc _≤CsupL (l'+2)*A:=mul_le_mul b1 b2 (Qh _) (y1 (l'+2)).1
       _≤(∑ j∈range (k+1),CsupL j)*A:=Qc v0z hA
       _≤yC:=by dsimp[yC];linarith[QG yS hA]
     linarith[show 0≤(Bβ 1)^2*Sr+(Bβ 2*A)^2*Sr +2*(Bβ 2*A)^2*Sr+2*R*(Ctop*A)^2 by positivity]
    ·
     have ZX:l'+2=k+1:=by omega
     have yH:∀ s t,(vN s t)^2 ≤2*(Bβ 2*A)^2*(iteratedDeriv (k+1) (uN s) t)^2 +
      2*(Ctop*A)^2:=fun s t=>by
      dsimp only [vN];rw[ZX,Nat.sub_self,iteratedDeriv_zero]
      have b1:=V0 (deriv β) (fN s) (z1i vr) (Wp s)
       (fun m _ x=>by rw[←iteratedDeriv_succ'];exact (y6 (m+1)).2 x)
       (fun i ye hik x=>yX i ye hik s x) t
      have b2:=yF 0 (Nat.zero_le r) s t
      have hfu:iteratedDeriv (k+1) (fN s) t=iteratedDeriv (k+1) (uN s) t:=by
       rw[iteratedDeriv_succ',show deriv (fN s)=deriv (uN s) from
        funext fun y=>by exact deriv_const_add (c:=linR s) (f:=uN s) (x:=y),
        ←iteratedDeriv_succ']
      rw[hfu] at b1
      have WL : |iteratedDeriv (k+1) (deriv β∘fN s) t*fsN s t| ≤
       (Bβ 2*A) * |iteratedDeriv (k+1) (uN s) t| + Ctop*A:=by
       rw[abs_mul]
       calc _≤(Bβ 2 * |iteratedDeriv (k+1) (uN s) t| + Ctop)*A:=mul_le_mul b1 b2 (Qh _)
              (QF (QG (y6 2).1.le (Qh _)) yS)
        _=_:=by ring
      have ZD:(vN s t)^2 ≤((Bβ 2*A) * |iteratedDeriv (k+1) (uN s) t| + Ctop*A)^2:=by
       have:=X4 (Qh _) WL 2
       rw[sq_abs] at this;dsimp[vN];rwa [ZX,Nat.sub_self]
      dsimp[vN] at ZD;rw[ZX,Nat.sub_self,iteratedDeriv_zero] at ZD
      set U:=(Bβ 2*A) * |iteratedDeriv (k+1) (uN s) t|
      have:(U+Ctop*A)^2≤2*U^2+2*(Ctop*A)^2:=by
       nlinarith[Qg (U-Ctop*A)]
      have hU2:U^2=(Bβ 2*A)^2*(iteratedDeriv (k+1) (uN s) t)^2:=by
       dsimp[U];rw[mul_pow,sq_abs]
      linarith
     have Ko:Continuous (uncurry
      (fun s t=>(iteratedDeriv (k+1) (uN s) t)^2)):=
      (z2F (G:=uN) (ContDiff.sum fun q _=>QT.mul (((z2u R q.1).comp QV).mul
         ((z2t q.2).comp QW))) (k+1)).continuous.pow 2
     have v0o:(∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv (k+1) (uN s) t)^2)≤Sr:=by
      rw[(vX (k+1)).1]
      refine X1 (Qv fun p _=>Qc ?_ (Qg _)) (W5)
      set μ:=z0Q R p.1;set ν:=z0T p.2
      have hν4:ν^4≤(z2x R p)^2:=by
       unfold z2x;change ν^4≤(μ^2+ν^2)^2
       nlinarith[Qg μ,Qg ν]
      have v1J:(ν^2)^r≤(1+ν^2)^k:=X1 (X4 (Qg ν) (by linarith) r)
        (pow_le_pow_right₀ (by linarith[Qg ν]) (by omega))
      calc ν^(2*(k+1))=ν^4*(ν^2)^r:=by rw[hkr];ring
       _≤(z2x R p)^2*(1+ν^2)^k:=mul_le_mul hν4 v1J (by positivity) (by positivity)
     have h1:z1x vN 0 R ≤2*(Bβ 2*A)^2*Sr+2*R*yC^2+2*R*(Ctop*A)^2:=by
      unfold z1x;simp only [zero_sub,zero_add]
      calc (∫ s in (-R)..R,∫ t in Q4..1,(vN s t)^2)
       ≤ ∫ s in (-R)..R,∫ t in Q4..1,(2*(Bβ 2*A)^2*(iteratedDeriv (k+1) (uN s) t)^2 +
             2*(Ctop*A)^2):=
            Q9 vp ((Xi (J7.pow 2) 0 1).intervalIntegrable _ _) ((Xi ((Qj.mul Ko).add Qj)
              0 1).intervalIntegrable _ _)
             fun s _=>Q9 Qd ((((continuous_pow 2).comp J7).comp Qo).intervalIntegrable 0 1)
              ((((Qj.mul Ko).add Qj).comp Qo).intervalIntegrable 0 1)
              fun t _=>yH s t
       _=2*(Bβ 2*A)^2*(∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv (k+1) (uN s) t)^2) +
        4*R*(Ctop*A)^2:=by
        have J6:∀ s,(∫ t in Q4..1,(2*(Bβ 2*A)^2*(iteratedDeriv (k+1) (uN s) t)^2 +2*(Ctop*A)^2)) =
         2*(Bβ 2*A)^2*(∫ t in Q4..1,(iteratedDeriv (k+1) (uN s) t)^2)+2*(Ctop*A)^2:=
         fun s=>by
         have iu:IntervalIntegrable
          (fun t=>(iteratedDeriv (k+1) (uN s) t)^2) volume 0 1:=
          (Ko.comp Qo).intervalIntegrable 0 1
         rw[QB (iu.const_mul _) Qa,Qz,QD,QR,sub_zero,one_mul]
        rw[QA fun s _=>J6 s]
        have ius:IntervalIntegrable
         (fun s=>∫ t in Q4..1,(iteratedDeriv (k+1) (uN s) t)^2)
         volume (-R) R:=
         (Xi Ko 0 1).intervalIntegrable _ _
        rw[QB (ius.const_mul _) Qa,Qz,QD,QR];ring
       _≤2*(Bβ 2*A)^2*Sr+4*R*(Ctop*A)^2:=by
        have:=Qb v0o
         (by positivity:0≤2*(Bβ 2*A)^2)
        linarith
       _≤2*(Bβ 2*A)^2*Sr+2*R*yC^2+2*R*(Ctop*A)^2:=by
        have hca:Ctop*A≤yC:=le_add_of_nonneg_left (QG (QE fun j _=>(y1 j).1) hA)
        have hca2:(Ctop*A)^2≤yC^2:=X4 (QG yS hA) hca 2;linarith[Qb hca2 (by positivity:0≤2*R)]
     linarith[show 0≤(Bβ 1)^2*Sr+(Bβ 2*A)^2*Sr by positivity]
 have v0t:=z1X (g:=yB) (s₀:=0) (range (k+2)) hR Kc
  (fun l _=>(KH l).continuousOn) v4n
 rw[card_range] at v0t
 have VZ:z1x (fun s t=>iteratedDeriv (k+1) (FN s) t) 0 R =
  z1x (fun s t=>(∑ l∈range (k+2),yB l s t) +iteratedDeriv (k+1) (E s) t) 0 R:=
  z1T hR.le fun s _ t=>by
   have VT:(((k+1:ℕ):ℕ∞):WithTop ℕ∞)≤(⊤ : ℕ∞):=WithTop.coe_le_coe.mpr le_top
   have hf1:Q5 (fN s):=QT.add
    (ContDiff.sum fun q _=>QT.mul (QT.mul (z2t q.2)))
   have hfs1:Q5 (fsN s):=QT.add
    (ContDiff.sum fun q _=>QT.mul (QT.mul (z2t q.2)))
   have hE1:Q5 (E s):=hEc.comp (QT.prodMk QU)
   have Zq:=iteratedDeriv_add (x:=t) (n:=k+1)
    ((((z1i vr).comp hf1).mul hfs1).contDiffAt.of_le VT)
    (hE1.contDiffAt.of_le VT)
   have JA:=iteratedDeriv_mul (x:=t) (n:=k+1)
    (((z1i vr).comp hf1).contDiffAt.of_le VT)
    (hfs1.contDiffAt.of_le VT)
   exact Zq.trans (by
    change iteratedDeriv (k+1) ((deriv β∘fN s)*fsN s) t+_=_;rw[JA])
 have v1B:ContinuousOn (uncurry (fun s t=>iteratedDeriv (k+1) (E s) t))
  (Icc (0-R) (0+R) ×ˢ Icc (0:ℝ) 1):=
  (z2F hEc (k+1)).continuous.continuousOn
 have Yd:ContinuousOn (uncurry (fun s t=>∑ l∈range (k+2),yB l s t))
  (Icc (0-R) (0+R) ×ˢ Icc (0:ℝ) 1):=
  (continuous_finsetSum (range (k+2)) fun l _=>KH l).continuousOn
 have hadd_le:=z1W hR Yd v1B
 have hE_le:=z1U hR hEj.le v1B fun s hs t ht=>Kd s ⟨by linarith[hs.1],by linarith[hs.2]⟩ t ht
 have v0p:z1x (fun s t=>iteratedDeriv (k+1) (FN s) t) 0 R≤Yv:=by
  rw[VZ];dsimp only [Yv];linarith
 dsimp only [z1x] at v0p;rwa [zero_sub,zero_add] at v0p
private lemma z2K {linR:ℝ→ℝ} {R linSlope Sr yM:ℝ}
 {cSeq:ℕ→ℕ × ℕ→ℝ} {r N:ℕ}(hR:0<R) (hSr:0<Sr) (WM:0<yM)
 (v0H:∑ p∈VN N,z2z R p≤yM)
 (W5:∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^(r+1)*(cSeq N p)^2≤Sr) :
 let A:ℝ := |linSlope| + (√R)⁻¹ * √2 *√((1+(2*R/Xc)^2)*yM*Sr)
 (∀ i,1≤ i→i≤r+1→∀ s t,
  |iteratedDeriv i (fun y=>linR s+∑ q∈VN N,cSeq N q*z2y R q s y) t| ≤ A) ∧
 (∀ i≤r,∀ s t,
  |iteratedDeriv i (fun y=>linSlope +
   ∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 y)) t| ≤ A):=by
 intro A
 set k:=r+1;have ym:∀ p∈VN N,1≤p.1:=fun _ hp=>(Xb.mp (mem_product.mp hp).1).1
 have J6:=z2C hR hSr.le (VN N) ym W5;let uN:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*z2y R q s t
 let usN:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
 set fN:ℝ→ℝ→ℝ:=fun s t=>linR s+uN s t
 set fsN:ℝ→ℝ→ℝ:=fun s t=>linSlope+usN s t
 have yX:∀ i,1≤ i→i≤k→∀ s t,|iteratedDeriv i (fN s) t| ≤ A:=fun i ye hik s t=>by
  have heq:iteratedDeriv i (fN s) t =∑ p∈VN N,cSeq N p*z0R R p.1 s*iteratedDeriv i (z0U p.2) t:=by
   obtain⟨i',rfl⟩:∃ i',i=i'+1:=⟨i-1,by omega⟩
   have hd:deriv (fN s)=deriv (uN s):=funext fun y=>by
    exact deriv_const_add (c:=linR s) (f:=uN s) (x:=y)
   rw[iteratedDeriv_succ',hd,←iteratedDeriv_succ']
   have v2g:∀ m y,iteratedDeriv m (uN s) y =
    ∑ p∈VN N,cSeq N p*z0R R p.1 s*iteratedDeriv m (z0U p.2) y:=by
    intro m;induction m with
    | zero=>
     intro y;simp only [uN,z2y,iteratedDeriv_zero]
     exact Q8 rfl fun _ _=>by ring
    | succ m Z2=>
     intro y;rw[iteratedDeriv_succ,show iteratedDeriv m (uN s)=_ from funext Z2,
      (HasDerivAt.fun_sum fun p _=>((z1h (z2t p.2) m
       |>.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul
       (cSeq N p*z0R R p.1 s))).deriv]
     exact Q8 rfl fun _ _=>by rw[iteratedDeriv_succ]
   exact v2g (i'+1) t
  rw[heq]
  calc |∑ p∈VN N,cSeq N p*z0R R p.1 s*iteratedDeriv i (z0U p.2) t|
   ≤ ∑ p∈VN N,((√R)⁻¹ * √2)*(|cSeq N p| * (z0T p.2)^i):=
        X1 (Finset.abs_sum_le_sum_abs _ _) (Qv fun p _=>by
         rw[z2r,abs_mul,abs_mul,abs_mul,abs_mul,z2q,one_mul,abs_pow,QP (z0X p.2)]
         have bs:=(z16 hR p.1 s).1;have bp:=z17 (z2n p.2 i) t
         calc |cSeq N p| * |z0R R p.1 s| * ((z0T p.2)^i * |z0U _ t|)
          = (|cSeq N p| * (z0T p.2)^i)*(|z0R R p.1 s| * |z0U _ t|):=by ring
          _≤(|cSeq N p| * (z0T p.2)^i)*((√R)⁻¹ * √2):=Qb
            (mul_le_mul bs bp (Qh _) (by positivity))
            (QG (Qh _) (QI (z0X p.2) i))
          _=_:=by ring)
   _=(√R)⁻¹ * √2*∑ p∈VN N,|cSeq N p| * (z0T p.2)^i:=by
    rw[←mul_sum]
   _≤A:=by
    have h1:=J6.1 i (by dsimp[k] at hik;omega)
    have h2 : √((1+(2*R/Xc)^2)*(∑ p∈VN N,z2z R p)*Sr) ≤√((1+(2*R/Xc)^2)*yM*Sr):=Xs (Qc
      (Qb v0H (by positivity)) hSr.le)
    have h3:=Qb (X1 h1 h2)
     (by positivity:0≤(√R)⁻¹ * √2)
    dsimp only [A];linarith[Qh linSlope]
 have yF:∀ i≤r,∀ s t,|iteratedDeriv i (fsN s) t| ≤ A:=fun i hir s t=>by
  have v23:∀ m y,iteratedDeriv m (usN s) y=∑ p∈VN N,
   cSeq N p*(z0Q R p.1*z0S R p.1 s)*iteratedDeriv m (z0U p.2) y:=by
   intro m;induction m with
   | zero=>
    intro y;simp only [usN,iteratedDeriv_zero]
    exact Q8 rfl fun _ _=>by ring
   | succ m Z2=>
    intro y;rw[iteratedDeriv_succ,show iteratedDeriv m (usN s)=_ from funext Z2,
     (HasDerivAt.fun_sum fun p _=>((z1h (z2t p.2) m
      |>.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul _)).deriv]
    exact Q8 rfl fun _ _=>by rw[iteratedDeriv_succ]
  have hle1 : |iteratedDeriv i (fsN s) t| ≤
   |linSlope| + |iteratedDeriv i (usN s) t| := by
   rcases i with _ | i'
   · simpa[fsN] using abs_add_le linSlope (usN s t)
   · have hd:deriv (fsN s)=deriv (usN s):=funext fun y=>by
      exact deriv_const_add (c:=linSlope) (f:=usN s) (x:=y)
     rw[iteratedDeriv_succ',hd,←iteratedDeriv_succ']
     linarith[Qh linSlope]
  have hle2 : |iteratedDeriv i (usN s) t| ≤(√R)⁻¹ * √2 *
    ∑ p∈VN N,|cSeq N p| * z0Q R p.1*(z0T p.2)^i:=by
   rw[v23 i t];exact (z2H hR (VN N) (cSeq N) i s t).2
  have h1:=J6.2 i hir
  have h2 : √((∑ p∈VN N,z2z R p)*Sr) ≤√((1+(2*R/Xc)^2)*yM*Sr):=Xs (Qc
    (X1 v0H (QZ (WM.le)
     (by linarith[Qg (2*R/Xc)]))) hSr.le)
  dsimp only [A]
  linarith[Qb (X1 h1 h2)
   (by positivity:0≤(√R)⁻¹ * √2)]
 exact⟨yX,yF⟩
private lemma z2L {E dβf fs:ℝ→ℝ→ℝ} (hEc:Q5 (uncurry E)) (hd:Q5 (uncurry dβf))
 (hfs:Q5 (uncurry fs)) (j:ℕ) :
 Q0 (uncurry (fun s t=>iteratedDeriv j (fun y=>dβf s y*fs s y+E s y) t)):=
 (z2F (G:=fun s t=>dβf s t*fs s t+E s t) ((hd.mul hfs).add hEc) j).continuous
private lemma z2M {E:ℝ→ℝ→ℝ} {β linR:ℝ→ℝ}
 {R linSlope:ℝ} {c:ℕ × ℕ→ℝ} {S:Finset (ℕ × ℕ)}
 (hEc:Q5 (uncurry E))
 (vr:Q5 β) (KB:Q5 linR) :
 let fs:=fun s t=>linSlope+∑ q∈S,c q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
 let dβf:=fun s t=>deriv β (linR s+∑ q∈S,c q*z2y R q s t)
 Q5 (uncurry fs) ∧
 Q5 (uncurry dβf) ∧
 ∀ j,Q0 (uncurry (fun s t=>iteratedDeriv j (fun y=>dβf s y*fs s y+E s y) t)):=by
 intro fs dβf
 have hf:Q5
  (uncurry (fun s t=>linR s+∑ q∈S,c q*z2y R q s t)):=
  (KB.comp QV).add (z2I S _ fun q _=>
   QT.mul (((z2u R q.1).comp QV).mul ((z2t q.2).comp QW)))
 have hfs:Q5 (uncurry fs):=QT.add (z2I S _ fun q _=>
   QT.mul ((QT.mul ((z2v R q.1).comp QV)).mul ((z2t q.2).comp QW)))
 have hd:Q5 (uncurry dβf):=(z1i vr).comp hf;exact⟨hfs,hd,z2L hEc hd hfs⟩
private lemma z2N {R S0 Fj:ℝ} {c:ℕ × ℕ→ℝ} {S:Finset (ℕ × ℕ)} {j:ℕ}
 (h0:∑ p∈S,(z2x R p)^2*(c p)^2≤S0)
 (hj:∑ p∈S,(z2x R p)^2*(z0T p.2)^(2*j)*(c p)^2≤Fj)
 (hpw:∀{x:ℝ},0≤x→(1+x)^j≤(2:ℝ)^j*(1+x^j)) :
 ∑ p∈S,(z2x R p)^2*(1+(z0T p.2)^2)^j*(c p)^2 ≤(2:ℝ)^j*(S0+Fj)+1:=by
 have h1:∑ p∈S,(z2x R p)^2*(1+(z0T p.2)^2)^j*(c p)^2 ≤(2:ℝ)^j*((∑ p∈S,(z2x R p)^2*(c p)^2) +
   (∑ p∈S,(z2x R p)^2*(z0T p.2)^(2*j)*(c p)^2)):=by
  rw[←Xj,mul_sum]
  refine Qv fun p _ => ?_
  have hp:=hpw (Qg (z0T p.2));rw[←pow_mul] at hp
  have h2:=Qc hp (QG (Qg (z2x R p)) (Qg (c p)))
  linarith[show (1+(z0T p.2)^2)^j*((z2x R p)^2*(c p)^2) =
   (z2x R p)^2*(1+(z0T p.2)^2)^j*(c p)^2 by ring,
   show ((2:ℝ)^j*(1+(z0T p.2)^(2*j)))*((z2x R p)^2*(c p)^2) =(2:ℝ)^j*((z2x R p)^2*(c p)^2 +
     (z2x R p)^2*(z0T p.2)^(2*j)*(c p)^2) by ring]
 have h3:=Qb (QJ h0 hj) (QI Qe j);linarith
private lemma z2O {E:ℝ→ℝ→ℝ} {β linR:ℝ→ℝ}
 {R linSlope S0 Sr:ℝ} {Bβ:ℕ→ℝ} {cSeq:ℕ→ℕ × ℕ→ℝ}
 (hR:0<R) (hEc:Q5 (uncurry E))
 (vr:Q5 β) (KB:Q5 linR)
 (y6:∀ r,0<Bβ r∧∀ x,|iteratedDeriv r β x| ≤ Bβ r)
 (Y6:∀ j:ℕ,∃ Ej>0,∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,
  |iteratedDeriv j (fun y=>E s y) t| ≤ Ej)
 (Jd:0<S0)
 (hS0:∀ N,∑ p∈VN N,(z2x R p)^2*(cSeq N p)^2≤S0)
 (yg:∀ N j,let uN:=fun s t=>∑ q∈VN N,cSeq N q*z2y R q s t
  let usN:=fun s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
  let FN:=fun s t=>deriv β (linR s+uN s t)*(linSlope+usN s t)+E s t
  Continuous (uncurry (fun s t=>iteratedDeriv j (FN s) t)) →
  ∑ p∈VN N,(z2x R p)^2*(z0T p.2)^(2*j)*(cSeq N p)^2 ≤
   ∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv j (FN s) t)^2)
 (yV:∀(k:ℕ) {x:ℝ},0≤x→(1+x)^k≤(2:ℝ)^k*(1+x^k))
 (vX:∀ N m,(∫ s in (-R)..R,∫ t in Q4..1,
   (iteratedDeriv m (fun y=>∑ q∈VN N,cSeq N q*z2y R q s y) t)^2) =
   ∑ p∈VN N,(z0T p.2)^(2*m)*(cSeq N p)^2 ∧
  (∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv m (fun y=>
    ∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 y)) t)^2) =
   ∑ p∈VN N,(z0Q R p.1)^2*(z0T p.2)^(2*m)*(cSeq N p)^2)
 (r:ℕ) (hSr:0<Sr)
 (hih:∀ N,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^(r+1)*(cSeq N p)^2≤Sr) :
 ∃ KX>0,∀ N:ℕ,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^(r+1+1)*(cSeq N p)^2≤KX:=by
 let uN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>∑ q∈VN N,cSeq N q*z2y R q s t
 let usN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
 let FN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>deriv β (linR s+uN N s t)*(linSlope+usN N s t)+E s t
 set k:=r+1;have v0G:=(z2B hR).2;set yM:ℝ:=10*(2*R/Xc)^2
 have WM:0<yM:=by dsimp only [yM];positivity
 set A:ℝ := |linSlope| + (√R)⁻¹ * √2 *√((1+(2*R/Xc)^2)*yM*Sr)
 have hA:0≤A:=by dsimp only [A,yM];positivity
 have hB':∀ m,0≤Bβ (m+1):=fun m=>(y6 (m+1)).1.le
 let CsupL:ℕ→ℝ:=fun l=>choose (z1j l (fun m=>Bβ (m+1)) hB' A hA)
 have y1:∀ l,0≤CsupL l∧∀(β' u:ℝ→ℝ),Q5 β'→Q5 u →(∀ m≤l,∀ x,|iteratedDeriv m β' x| ≤ Bβ (m+1)) →
  (∀ i,1≤ i→i≤l→∀ t,|iteratedDeriv i u t| ≤ A) →
  ∀ t,|iteratedDeriv l (β'∘u) t| ≤ CsupL l:=fun l=>
  choose_spec (z1j l (fun m=>Bβ (m+1)) hB' A hA)
 obtain⟨Ctop,yS,V0⟩:=z1k k (fun m=>Bβ (m+1)) hB' A hA
 obtain⟨Ej,hEj,Kd⟩:=Y6 (k+1)
 set yC:ℝ:=(∑ l∈range (k+1),CsupL l)*A+Ctop*A
 set yT:ℝ:=(4:ℝ)^(2*(k+1)) *((Bβ 1)^2*Sr+(Bβ 2*A)^2*Sr+2*R*yC^2 +2*(Bβ 2*A)^2*Sr+2*R*(Ctop*A)^2)
 set Yv:ℝ:=2*(((k+2:ℕ):ℝ)^2)*yT+4*R*Ej^2;set KX:ℝ:=(2:ℝ)^(k+1)*(S0+Yv)+1
 have Kc:0≤yT:=by
  have:=(y6 1).1;have:=(y6 2).1
  have:0≤yC:=QF (QG (QE fun l _=>(y1 l).1) hA)
   (QG yS hA)
  dsimp only [yT];positivity
 have v3t:0≤Yv:=QF
  (QG (QG Qe (Qg _)) Kc)
  (QG (QG (by norm_num) hR.le) (Qg _))
 have v3j:0<KX:=X6
  (QG (QI Qe _) (QF Jd.le v3t)) Qf
 refine⟨KX,v3j,fun N => ?_⟩
 have v0H:∑ p∈VN N,z2z R p≤yM:=(z2B hR).1.sum_le_tsum (VN N) (fun p _=>by
   unfold z2z;split_ifs <;> positivity) |> fun h=>X1 h v0G
 obtain⟨YE,Jq,hFN_all⟩:=z2M (R:=R) (linSlope:=linSlope) (c:=cSeq N) (S:=VN N) hEc vr KB
 have v55:=hFN_all (k+1);obtain⟨yX,yF⟩:=z2K (linR:=linR) (linSlope:=linSlope) hR hSr WM v0H (hih N)
 have hFj:(∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv (k+1) (FN N s) t)^2)≤Yv:=
  z2J (E:=E) (β:=β) (linR:=linR) (R:=R) (linSlope:=linSlope)
   (Sr:=Sr) (A:=A) (Ctop:=Ctop) (Ej:=Ej) (Bβ:=Bβ) (CsupL:=CsupL) (cSeq:=cSeq)
   (k:=k) (N:=N) (by omega) hR hSr hA yS hEj hEc vr y6 Kd y1 V0
   (hih N) yX yF YE Jq KB.continuous (vX N)
 have hbj:=X1 (yg N (k+1) (v55)) hFj;exact z2N (hS0 N) hbj (yV (k+1))
private lemma z2P {E:ℝ→ℝ→ℝ} {aM aP R MR:ℝ} (hR:0<R) (hMR:0<MR) (hEc:Q5 (uncurry E))
 (Js:∀ s t,E s (t+1)=E s t)
 (cSeq:ℕ→ℕ × ℕ→ℝ)
 (_hsupp:∀ N p,p∉VN N→cSeq N p=0)
 (hH1:∀ N,∑ p∈VN N,z2x R p*(cSeq N p)^2≤MR^2)
 (v2N:∀ N,∀ p∈VN N,let linR:ℝ→ℝ:=fun s=>(aM+aP)/2+((aP-aM)/(2*R))*s
  let linSlope:ℝ:=(aP-aM)/(2*R);let u:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*z2y R q s t
  let us:ℝ→ℝ→ℝ:=fun s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
  z2x R p*cSeq N p = -(∫ s in (-R)..R,∫ t in Q4..1,
    (deriv (z0K aM) (linR s+u s t)*(linSlope+us s t)+E s t) *z2y R p s t)) :
 ∀ k:ℕ,∃ Sk>0,∀ N:ℕ,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq N p)^2≤Sk:=by
 set β:=z0K aM;have vr:Q5 β:=z0L aM;let Bβ:ℕ→ℝ:=fun r=>choose (z0P aM r)
 have y6:∀ r,0<Bβ r∧∀ x,|iteratedDeriv r β x| ≤ Bβ r:=fun r=>choose_spec (z0P aM r)
 let linR:ℝ→ℝ:=fun s=>(aM+aP)/2+((aP-aM)/(2*R))*s
 let linSlope:ℝ:=(aP-aM)/(2*R);have vp : -R≤R:=by linarith
 have ym:∀ N,∀ p∈VN N,1≤p.1:=fun _ _ hp=>(Xb.mp (mem_product.mp hp).1).1
 let uN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>∑ q∈VN N,cSeq N q*z2y R q s t
 let usN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>∑ q∈VN N,cSeq N q*(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
 let FN:ℕ→ℝ→ℝ→ℝ:=fun N s t=>deriv β (linR s+uN N s t)*(linSlope+usN N s t)+E s t
 have Y6:∀ j:ℕ,∃ Ej>0,∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,
  |iteratedDeriv j (fun y=>E s y) t| ≤ Ej:=fun j=>by
  have hcj:Continuous (uncurry (fun s t=>iteratedDeriv j (fun y=>E s y) t)):=(z2F hEc j).continuous
  obtain⟨YX,Zw⟩:=(isCompact_Icc.prod isCompact_Icc :
   IsCompact (Icc (-R) R ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn hcj.continuousOn
  exact⟨max YX 1,X3 Qf (QM _ _),fun s hs t ht=>
   X1 (by simpa[norm_eq_abs] using Zw (s,t) ⟨hs,ht⟩) (QL _ _)⟩
 have yg:∀(N j:ℕ),Continuous (uncurry (fun s t=>iteratedDeriv j (FN N s) t)) →
  ∑ p∈VN N,(z2x R p)^2*(z0T p.2)^(2*j)*(cSeq N p)^2 ≤
   ∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv j (FN N s) t)^2:=by
  intro N j hFj_c
  have v3w:∀ s,Q5 (FN N s):=fun s=>by
   have v42:Q5 (uN N s):=ContDiff.sum fun q _=>QT.mul (QT.mul (z2t q.2))
   have Yx:Q5 (usN N s):=ContDiff.sum fun q _=>QT.mul (QT.mul (z2t q.2))
   have KU:Q5 (E s):=hEc.comp (QT.prodMk QU)
   exact (((z1i vr).comp (QT.add v42)).mul (QT.add Yx)).add KU
  have v13:∀ s t,FN N s (t+1)=FN N s t:=fun s t=>by
   have hu_p:uN N s (t+1)=uN N s t:=Q8 rfl fun q _=>by simp[z2y,z11]
   have v3Z:usN N s (t+1)=usN N s t:=Q8 rfl fun q _=>by simp[z11]
   simp only [FN,hu_p,v3Z,Js]
  let σ:ℕ × ℕ→ℕ × ℕ:=fun p=>(p.1,z2n p.2 j)
  have vz:∀ p,σ (σ p)=p:=fun⟨m,n⟩=>by
   dsimp only [σ,z2n];split_ifs <;> simp[z10]
  have vQ:∀ p∈VN N,σ p∈VN N:=fun⟨m,n⟩ hp=>by
   rcases mem_product.mp hp with ⟨hm,hn⟩
   refine mem_product.mpr ⟨hm,mem_range.mpr ?_⟩
   dsimp only [σ];unfold z2n;split_ifs
   · exact mem_range.mp hn
   · exact z0Z (mem_range.mp hn)
  have Kr:∀ p∈VN N,(z2x R p)^2*(z0T p.2)^(2*j)*(cSeq N p)^2 =(∫ s in (-R)..R,∫ t in Q4..1,
    iteratedDeriv j (FN N s) t*z2y R (σ p) s t)^2:=fun p hp=>by
   have hg:=v2N N p hp
   have h1:(z2x R p)^2*(z0T p.2)^(2*j)*(cSeq N p)^2 =((z0T p.2)^j*(z2x R p*cSeq N p))^2:=by ring
   rw[h1,hg,mul_neg,neg_sq]
   have h2:(z0T p.2)^j *(∫ s in (-R)..R,∫ t in Q4..1,FN N s t*z2y R p s t) =
    ∫ s in (-R)..R,z0R R p.1 s *((z0T p.2)^j*∫ t in Q4..1,FN N s t*z0U p.2 t):=by
    rw[←Qz]
    refine QA fun s _ => ?_
    have heq:(fun t=>FN N s t*z2y R p s t) =
     fun t=>z0R R p.1 s*(FN N s t*z0U p.2 t):=by ext t;simp[z2y];ring
    rw[heq,Qz];ring
   have hsgn:∃ εs:ℝ,εs^2=1∧∀ s,(z0T p.2)^j*(∫ t in Q4..1,FN N s t*z0U p.2 t) =εs*(∫ t in Q4..1,
      iteratedDeriv j (FN N s) t*z0U (z2n p.2 j) t):=by
    clear h2 hg h1 hFj_c
    have v2g:∀(l:ℕ),∃ εl:ℝ,εl^2=1∧∀ s,(z0T p.2)^l*(∫ t in Q4..1,FN N s t*z0U p.2 t) =
      εl*(∫ t in Q4..1,iteratedDeriv l (FN N s) t*z0U (z2n p.2 l) t):=by
     intro l;induction l with
     | zero=>exact⟨1,one_pow 2,fun _=>by simp[z2n]⟩
     | succ l ih=>
      obtain⟨εl,hεl,hihl⟩:=ih
      set m:=z2n p.2 l;set q:=z0V m
      have YC:q=z2n p.2 (l+1):=by
       dsimp only [q,m,z2n]
       by_cases hl:l % 2=0
       · have hl1:(l+1) % 2≠0:=by omega
         simp[hl,hl1]
       · have hl1:(l+1) % 2=0:=by omega
         simp[hl,hl1,z10]
      have v2k:(z0W q)^2=1:=by
       cases q with
       | zero=>simp[z0W]
       | succ r=>simp only [z0W];split_ifs <;> norm_num
      refine⟨εl*(-z0W q),by rw[mul_pow,neg_sq,hεl,v2k,one_mul],fun s => ?_⟩
      have JA:(z0T p.2)^(l+1)*(∫ t in Q4..1,FN N s t*z0U p.2 t) =εl*(z0T m*∫ t in Q4..1,
        iteratedDeriv l (FN N s) t*z0U m t):=by
       have hnu:z0T p.2=z0T m:=by
        dsimp[m,z2n];split_ifs <;> simp[z0Y]
       rw[pow_succ,mul_comm ((z0T p.2)^l),mul_assoc,hihl s,hnu];ring
      rw[JA,←YC,mul_assoc];congr 1
      have Yn:Q5 (iteratedDeriv l (FN N s)):=z1h (v3w s) l
      have v1n:∀ t,iteratedDeriv l (FN N s) (t+1)=iteratedDeriv l (FN N s) t:=by
       clear Yn JA YC v2k q m hihl hεl εl
       induction l with
       | zero=>simpa using v13 s
       | succ l ihl=>
        intro t;rw[iteratedDeriv_succ,←deriv_comp_add_const,
         show (fun y=>iteratedDeriv l (FN N s) (y+1))=iteratedDeriv l (FN N s)
          from funext ihl,←iteratedDeriv_succ]
      cases hm0:m with
      | zero=>
       have hz:(∫ t in Q4..1,iteratedDeriv (l+1) (FN N s) t*z0U 0 t)=0:=by
        simp only [z0U,mul_one,iteratedDeriv_succ]
        rw[Qq
         (fun t _=>(Yn.differentiable (by simp)).differentiableAt.hasDerivAt)
         ((Yn.continuous_deriv (by simp)).intervalIntegrable 0 1)]
        have:=v1n 0;simp only [zero_add] at this;linarith
       simp[q,hm0,z0T,z0V,hz]
      | succ r=>
       have V3:z0V q=r+1:=by simp[q,hm0,z10]
       have hqn:z0T q=z0T (r+1):=by simp[q,hm0,z0Y]
       have hd:∀ t∈uIcc (0:ℝ) 1,Q3 (fun y=>iteratedDeriv l (FN N s) y*z0U q y)
         (iteratedDeriv (l+1) (FN N s) t*z0U q t +z0W q*z0T (r+1) *
           (iteratedDeriv l (FN N s) t*z0U (r+1) t)) t:=fun t _=>by
        have d1:=(Yn.differentiable (by simp)).differentiableAt.hasDerivAt (x:=t)
        have d2:=z12 q t;rw[V3,hqn] at d2
        rw[iteratedDeriv_succ];exact (d1.mul d2).congr_deriv (by ring)
       have i1:IntervalIntegrable
        (fun t=>iteratedDeriv (l+1) (FN N s) t*z0U q t) volume 0 1:=
        (by
         rw[iteratedDeriv_succ]
         exact ((Yn.continuous_deriv (by simp)).mul
          (z2t q).continuous).intervalIntegrable 0 1)
       have i2:IntervalIntegrable (fun t=>z0W q*z0T (r+1) *
        (iteratedDeriv l (FN N s) t*z0U (r+1) t)) volume 0 1:=
        ((Yn.continuous.mul (z2t (r+1)).continuous).intervalIntegrable 0 1).const_mul _
       have vh:=Qq hd (i1.add i2)
       have JW:iteratedDeriv l (FN N s) 1*z0U q 1 -
        iteratedDeriv l (FN N s) 0*z0U q 0=0:=by
        have a:=v1n 0;have b:=z11 q 0;simp only [zero_add] at a b;simp[a,b]
       rw[JW,QB i1 i2,Qz] at vh
       have Yd:=congr_arg (z0W q * ·) vh;rw[mul_zero,mul_add] at Yd
       set J:=∫ t in Q4..1,iteratedDeriv l (FN N s) t*z0U (r+1) t
       have hps:z0W q*(z0W q*z0T (r+1)*J)=z0T (r+1)*J:=by
        calc z0W q*(z0W q*z0T (r+1)*J)
         = (z0W q)^2*(z0T (r+1)*J):=by ring
         _=z0T (r+1)*J:=by rw[v2k,one_mul]
       linarith
    exact v2g j
   obtain⟨εs,hεs,hsgn_eq⟩:=hsgn
   rw[h2]
   have h3:(∫ s in (-R)..R,z0R R p.1 s *((z0T p.2)^j*∫ t in Q4..1,FN N s t*z0U p.2 t)) =
    εs*(∫ s in (-R)..R,∫ t in Q4..1,iteratedDeriv j (FN N s) t*z2y R (σ p) s t):=by
    simp_rw[hsgn_eq]
    rw[←Qz]
    refine QA fun s _ => ?_
    have:(fun t=>iteratedDeriv j (FN N s) t*z2y R (σ p) s t) =fun t=>z0R R p.1 s *
      (iteratedDeriv j (FN N s) t*z0U (z2n p.2 j) t):=by
     ext t;simp[z2y,σ];ring
    rw[this,Qz];ring
   rw[h3,mul_pow,hεs,one_mul]
  rw[Q8 rfl Kr]
  have WG:∑ p∈VN N,(∫ s in (-R)..R,∫ t in Q4..1,iteratedDeriv j (FN N s) t*z2y R (σ p) s t)^2 =
   ∑ q∈VN N,(∫ s in (-R)..R,∫ t in Q4..1,iteratedDeriv j (FN N s) t*z2y R q s t)^2:=
   Finset.sum_bij (fun p _=>σ p) vQ
    (fun v1E _ v1D _ h=>by simpa[vz] using congr_arg σ h)
    (fun q hq=>⟨σ q,vQ q hq,vz q⟩) (fun _ _=>rfl)
  rw[WG]
  exact z1f hR hFj_c.continuousOn (VN N) (ym N)
 have YT:∀ N j,Continuous (uncurry (fun s t=>iteratedDeriv j (FN N s) t)):=fun N j=>by
  have v12:Q5 (uncurry (FN N)):=by
   have hu:Q5 (uncurry (uN N)):=ContDiff.sum fun q _=>QT.mul
     (((z2u R q.1).comp QV).mul ((z2t q.2).comp QW))
   have hus:Q5 (uncurry (usN N)):=ContDiff.sum fun q _=>QT.mul
     ((QT.mul ((z2v R q.1).comp QV)).mul ((z2t q.2).comp QW))
   have hl:ContDiff ℝ (⊤ : ℕ∞) (fun p:ℝ × ℝ=>linR p.1):=by dsimp[linR];fun_prop
   exact (((z1i vr).comp (hl.add hu)).mul (QT.add hus)).add hEc
  exact (z2F v12 j).continuous
 obtain⟨E0,hE0,hE0_bd⟩:=Y6 0
 set S0:ℝ:=4*(Bβ 1)^2*(2*R*linSlope^2+MR^2)+4*R*E0^2+1
 have Jd:0<S0:=by dsimp only [S0];have:=(y6 1).1;positivity
 have hS0:∀ N,∑ p∈VN N,(z2x R p)^2*(cSeq N p)^2≤S0:=fun N=>by
  have hb:=yg N 0 (YT N 0);simp only [mul_zero,pow_zero,mul_one,iteratedDeriv_zero] at hb
  have hus2:(∫ s in (-R)..R,∫ t in Q4..1,(usN N s t)^2)≤MR^2:=by
   have hp:=(z1g hR (VN N) (cSeq N) (ym N)).2
   have heq:(∫ s in (-R)..R,∫ t in Q4..1,(usN N s t)^2) =∑ p∈VN N,(z0Q R p.1)^2*(cSeq N p)^2:=by
    rw[←hp]
    exact QA fun s _=>
     QA fun t _=>by
      dsimp only [usN];congr 1;exact Q8 rfl fun _ _=>by ring
   rw[heq]
   exact X1 (Qv fun p _=>
    Qc (by unfold z2x;linarith[Qg (z0T p.2)])
     (Qg _)) (hH1 N)
  have JN:Continuous (uncurry (fun s t=>(usN N s t)^2)):=
   (continuous_pow 2).comp (continuous_finsetSum (VN N) fun q _=>Qj.mul
    ((Qj.mul ((z2v R q.1).continuous.comp continuous_fst)).mul
     ((z2t q.2).continuous.comp continuous_snd)))
  have v02:Continuous (uncurry (fun s t=>(FN N s t)^2)):=(continuous_pow 2).comp (YT N 0)
  set c1:=4*(Bβ 1)^2*linSlope^2+2*E0^2;set c2:=4*(Bβ 1)^2
  have vd:(∫ s in (-R)..R,∫ t in Q4..1,(FN N s t)^2) ≤2*R*c1+c2*MR^2:=by
   calc (∫ s in (-R)..R,∫ t in Q4..1,(FN N s t)^2)
    ≤ ∫ s in (-R)..R,∫ t in Q4..1,(c1+c2*(usN N s t)^2):=Q9 vp ((Xi v02
           0 1).intervalIntegrable _ _)
          ((Xi (Qj.add (Qj.mul JN)) 0 1).intervalIntegrable _ _)
          fun s hs=>Q9 Qd ((v02.comp Qo).intervalIntegrable 0 1) ((Qj.add (Qj.mul
            (JN.comp Qo))).intervalIntegrable 0 1)
           fun t ht=>by
            dsimp only [FN,c1,c2]
            have JX : |deriv β (linR s+uN N s t)| ≤ Bβ 1:=by
             simpa[iteratedDeriv_one] using (y6 1).2 _
            have v4E:(deriv β (linR s+uN N s t))^2≤(Bβ 1)^2:=by
             simpa[sq_abs] using X4 (Qh _) JX 2
            have hE2:(E s t)^2≤E0^2:=by
             have hEb : |E s t| ≤ E0:=by simpa only [iteratedDeriv_zero] using hE0_bd s hs t ht
             simpa only [sq_abs] using X4 (Qh (E s t)) hEb 2
            have h1:(deriv β (linR s+uN N s t)*(linSlope+usN N s t)+E s t)^2 ≤
             2*((deriv β (linR s+uN N s t))^2*(linSlope+usN N s t)^2) +
             2*(E s t)^2:=by
             nlinarith[Qg (deriv β (linR s+uN N s t)*(linSlope+usN N s t)-E s t)]
            have h2:(linSlope+usN N s t)^2≤2*linSlope^2+2*(usN N s t)^2:=
             by nlinarith[Qg (linSlope-usN N s t)]
            have h3:(deriv β (linR s+uN N s t))^2*(linSlope+usN N s t)^2 ≤
             (Bβ 1)^2*(2*linSlope^2+2*(usN N s t)^2):=
             X1 (Qc v4E (Qg _)) (Qb h2 (Qg _))
            linarith
    _=2*R*c1+c2*(∫ s in (-R)..R,∫ t in Q4..1,(usN N s t)^2):=by
     have J6:∀ s,(∫ t in Q4..1,(c1+c2*(usN N s t)^2)) =c1+c2*∫ t in Q4..1,(usN N s t)^2:=fun s=>by
      have i1:IntervalIntegrable (fun t=>(usN N s t)^2) volume 0 1:=
       (JN.comp Qo).intervalIntegrable 0 1
      rw[QB intervalIntegrable_const (i1.const_mul c2),Qz,QD,QR]
      ring
     rw[QA fun s _=>J6 s]
     have i1:IntervalIntegrable (fun s=>∫ t in Q4..1,(usN N s t)^2)
      volume (-R) R:=
      (Xi JN 0 1).intervalIntegrable _ _
     rw[QB intervalIntegrable_const (i1.const_mul c2),Qz,QD,QR]
     ring
    _≤2*R*c1+c2*MR^2:=add_le_add_right (Qb hus2 (by positivity)) _
  exact X1 hb (by dsimp only [S0,c1,c2] at vd ⊢;linarith)
 have yV:∀(k:ℕ) {x:ℝ},0≤x →(1+x)^k≤(2:ℝ)^k*(1+x^k):=fun k {x} hx=>by
  rcases le_total x 1 with h1 | h1
  · calc (1+x)^k≤(2:ℝ)^k:=X4 (by linarith) (by linarith) k
     _≤(2:ℝ)^k*(1+x^k):=X0 (by positivity) (by linarith[QI hx k])
  · calc (1+x)^k≤(2*x)^k:=X4 (by linarith) (by linarith) k
     _=(2:ℝ)^k*x^k:=mul_pow 2 x k
     _≤(2:ℝ)^k*(1+x^k):=Qb (by linarith) (by positivity)
 have vX:∀ N m,(∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv m (uN N s) t)^2) =
   ∑ p∈VN N,(z0T p.2)^(2*m)*(cSeq N p)^2 ∧
  (∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv m (usN N s) t)^2) =
   ∑ p∈VN N,(z0Q R p.1)^2*(z0T p.2)^(2*m)*(cSeq N p)^2:=by
  intro N m
  have Yk:∀(g:ℕ × ℕ→ℝ→ℝ),(∀ q∈VN N,Q5 (g q))→∀ t,iteratedDeriv m (fun y=>∑ q∈VN N,g q y) t =
    ∑ q∈VN N,iteratedDeriv m (g q) t:=by
   intro g vA
   induction m with
   | zero=>intro t;simp
   | succ l ihl=>
    intro t;rw[iteratedDeriv_succ,show iteratedDeriv l (fun y=>∑ q∈VN N,g q y) =
     fun y=>∑ q∈VN N,iteratedDeriv l (g q) y from funext ihl]
    have hd:=HasDerivAt.fun_sum (u:=VN N) fun q hq=>
     ((z1h (vA q hq) l).differentiable
      (by simp)).differentiableAt.hasDerivAt (x:=t)
    rw[hd.deriv];exact Q8 rfl fun q _=>by rw[iteratedDeriv_succ]
  let σ:ℕ × ℕ→ℕ × ℕ:=fun p=>(p.1,z2n p.2 m)
  have vz:∀ p,σ (σ p)=p:=fun⟨a,b⟩=>by
   dsimp[σ,z2n];split_ifs <;> simp[z10]
  have vQ:∀ p∈VN N,σ p∈VN N:=fun⟨a,b⟩ hp=>by
   rcases mem_product.mp hp with ⟨ha,hb⟩
   refine mem_product.mpr ⟨ha,mem_range.mpr ?_⟩
   dsimp only [σ];unfold z2n;split_ifs
   · exact mem_range.mp hb
   · exact z0Z (mem_range.mp hb)
  let dCoeff:ℕ × ℕ→ℝ:=fun q=>cSeq N (σ q)*z2o (σ q).2 m*(z0T q.2)^m
  have hp:=z1g hR (VN N) dCoeff (ym N)
  have VE:∀ s t,iteratedDeriv m (uN N s) t =∑ q∈VN N,dCoeff q*(z0R R q.1 s*z0U q.2 t):=fun s t=>by
   dsimp only [uN,z2y]
   rw[Yk _ (fun q _=>QT.mul (QT.mul (z2t q.2))) t]
   have h1:∀ p∈VN N,iteratedDeriv m (fun y=>cSeq N p*(z0R R p.1 s*z0U p.2 y)) t =
     dCoeff (σ p)*(z0R R (σ p).1 s*z0U (σ p).2 t):=fun p _=>by
    have Yd:(fun y=>cSeq N p*(z0R R p.1 s*z0U p.2 y)) =
     fun y=>(cSeq N p*z0R R p.1 s)*z0U p.2 y:=by ext y;ring
    rw[Yd,iteratedDeriv_const_mul_field,z2r]
    have W2:z2n (z2n p.2 m) m=p.2:=congr_arg Prod.snd (vz p);dsimp only [dCoeff,σ];rw[W2]
    have hnu:z0T (z2n p.2 m)=z0T p.2:=by
     simp only [z2n];split_ifs <;> simp[z0Y]
    rw[hnu];ring
   rw[Q8 rfl h1]
   exact Finset.sum_bij (fun p _=>σ p) vQ
    (fun v1E _ v1D _ h=>by simpa[vz] using congr_arg σ h)
    (fun q hq=>⟨σ q,vQ q hq,vz q⟩) (fun _ _=>rfl)
  have v24:∀ s t,iteratedDeriv m (usN N s) t =
   ∑ q∈VN N,z0Q R q.1*dCoeff q*(z0S R q.1 s*z0U q.2 t):=fun s t=>by
   dsimp only [usN]
   rw[Yk _ (fun q _=>QT.mul (QT.mul (z2t q.2))) t]
   have h1:∀ p∈VN N,iteratedDeriv m (fun y=>cSeq N p*(z0Q R p.1*z0S R p.1 s*z0U p.2 y)) t =
     z0Q R (σ p).1*dCoeff (σ p)*(z0S R (σ p).1 s*z0U (σ p).2 t):=
    fun p _=>by
    have Yd:(fun y=>cSeq N p*(z0Q R p.1*z0S R p.1 s*z0U p.2 y)) =
     fun y=>(cSeq N p*z0Q R p.1*z0S R p.1 s)*z0U p.2 y:=by ext y;ring
    rw[Yd,iteratedDeriv_const_mul_field,z2r]
    have W2:z2n (z2n p.2 m) m=p.2:=congr_arg Prod.snd (vz p);dsimp only [dCoeff,σ];rw[W2]
    have hnu:z0T (z2n p.2 m)=z0T p.2:=by
     simp only [z2n];split_ifs <;> simp[z0Y]
    rw[hnu];ring
   rw[Q8 rfl h1]
   exact Finset.sum_bij (fun p _=>σ p) vQ
    (fun v1E _ v1D _ h=>by simpa[vz] using congr_arg σ h)
    (fun q hq=>⟨σ q,vQ q hq,vz q⟩) (fun _ _=>rfl)
  have v1s:∀(w:ℕ→ℝ),∑ q∈VN N,w q.1*(dCoeff q)^2 =
   ∑ p∈VN N,w p.1*(z0T p.2)^(2*m)*(cSeq N p)^2:=fun w=>by
   have Zp:∑ p∈VN N,w (σ p).1*(dCoeff (σ p))^2 =∑ q∈VN N,w q.1*(dCoeff q)^2:=
    Finset.sum_bij (fun p _=>σ p) vQ
     (fun v1E _ v1D _ h=>by simpa[vz] using congr_arg σ h)
     (fun q hq=>⟨σ q,vQ q hq,vz q⟩) (fun _ _=>rfl)
   rw[←Zp];refine Q8 rfl fun p _ => ?_
   dsimp only [dCoeff];rw[vz p]
   have hnu:z0T (σ p).2=z0T p.2:=by
    dsimp[σ,z2n];split_ifs <;> simp[z0Y]
   rw[hnu,mul_pow,mul_pow,z2p];ring
  refine⟨?_,?_⟩
  · simp_rw[VE];rw[hp.1]
    simpa using v1s (fun _=>(1:ℝ))
  · simp_rw[v24];rw[hp.2];exact v1s (fun a=>(z0Q R a)^2)
 obtain⟨E1,hE1,hE1_bd⟩:=Y6 1
 obtain⟨Cl4,hCl4,hl4⟩:=z1N hR
 set H1scale:ℝ:=(1+(2*R/Xc)^2)*S0;set L4bd:ℝ:=Cl4*(3*H1scale)^2
 set Vl:ℝ:=6*(Bβ 2)^2*(linSlope^2*H1scale+L4bd) +3*(Bβ 1)^2*S0+6*R*E1^2;set S1:ℝ:=2*(S0+Vl)+1
 have v0U:0<S1:=by
  have:=(y6 1).1;have:=(y6 2).1
  have hH1p:0<H1scale:=by dsimp[H1scale];positivity
  have hL4p:0<L4bd:=by dsimp[L4bd];positivity
  dsimp only [S1,Vl];positivity
 have hS1:∀ N,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^1*(cSeq N p)^2≤S1:=fun N=>by
  set ut:ℝ→ℝ→ℝ:=fun s t=>iteratedDeriv 1 (uN N s) t
  set ust:ℝ→ℝ→ℝ:=fun s t=>iteratedDeriv 1 (usN N s) t
  have v1b:Icc ((0:ℝ)-R) (0+R)⊆Ioo (-(R+1)) (R+1):=fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
  have JM:Q5 (uncurry ut):=by
   have:ut=fun s t=>∑ q∈VN N,cSeq N q*(z0W q.2*z0T q.2)*(z0R R q.1 s*z0U (z0V q.2) t):=by
    ext s t;simp only [ut,iteratedDeriv_one,uN,z2y]
    rw[(HasDerivAt.fun_sum fun q _=>
     ((z12 q.2 t).const_mul (z0R R q.1 s)).const_mul (cSeq N q)).deriv]
    exact Q8 rfl fun q _=>by ring
   rw[this];exact ContDiff.sum fun q _=>QT.mul (((z2u R q.1).comp QV).mul
     ((z2t (z0V q.2)).comp QW))
  have Yx:Q5 (uncurry (usN N)):=ContDiff.sum fun q _=>QT.mul
    ((QT.mul ((z2v R q.1).comp QV)).mul ((z2t q.2).comp QW))
  have Zh:∀ p∈VN N,z2x R p≤(1+(2*R/Xc)^2)*(z2x R p)^2:=fun p hp=>by
   have hlo:=(z2A hR (ym N p hp)).1;have hlp:=(z2A hR (ym N p hp)).2
   have h1:1≤(2*R/Xc)^2*z2x R p:=by
    have:=Qb hlo (Qg (2*R/Xc))
    have hc:(2*R/Xc)^2*(Xc/(2*R))^2=1:=by
     have:=hR.ne';have:=pi_ne_zero;field_simp
    rwa [hc] at this
   calc z2x R p=1*z2x R p:=(one_mul _).symm
    _≤((1+(2*R/Xc)^2)*z2x R p)*z2x R p:=Qc (by nlinarith) hlp.le
    _=_:=by ring
  have v20:z1x ut 0 R≤H1scale:=by
   unfold z1x;simp only [zero_sub,zero_add,ut];rw[(vX N 1).1]
   refine X1 (Qv fun p hp=>Qc
    (X1 (by unfold z2x;simp[pow_two];linarith[Qg (z0Q R p.1)])
     (Zh p hp)) (Qg _)) ?_
   simp_rw[mul_assoc];rw[←mul_sum]
   exact Qb (hS0 N) (by positivity)
  have hus_l2:z1x (usN N) 0 R≤H1scale:=by
   unfold z1x;simp only [zero_sub,zero_add]
   have h0:=(vX N 0).2;simp only [iteratedDeriv_zero,mul_zero,pow_zero,mul_one] at h0
   rw[h0]
   refine X1 (Qv fun p hp=>Qc
    (X1 (by unfold z2x;linarith[Qg (z0T p.2)])
     (Zh p hp)) (Qg _)) ?_
   simp_rw[mul_assoc];rw[←mul_sum]
   exact Qb (hS0 N) (by positivity)
  have v0n:z1x ust 0 R≤S0:=by
   unfold z1x;simp only [zero_sub,zero_add,ust];rw[(vX N 1).2]
   exact X1 (Qv fun p _=>Qc
    (by
     unfold z2x;simp only [mul_one]
     nlinarith[Qg (z0Q R p.1),Qg (z0T p.2)]) (Qg _)) (hS0 N)
  have hutt_l2:z1x (dp 0 1 ut) 0 R≤S0:=by
   have heq:dp 0 1 ut=fun s t=>iteratedDeriv 2 (uN N s) t:=by
    ext s t;simp[dp,z1m,ut,iteratedDeriv_succ]
   rw[heq];unfold z1x;simp only [zero_sub,zero_add];rw[(vX N 2).1]
   exact X1 (Qv fun p _=>Qc
    (by
     unfold z2x
     have:(z0T p.2)^(2*2)=((z0T p.2)^2)^2:=by ring
     rw[this];nlinarith[Qg (z0Q R p.1),Qg (z0T p.2)])
    (Qg _)) (hS0 N)
  have Kn:dp 1 0 ut=ust:=by
   ext s t
   have h1:∀ x,ut x t=∑ q∈VN N,cSeq N q*(z0R R q.1 x*(z0W q.2*z0T q.2*z0U (z0V q.2) t)):=fun x=>by
    simp only [ut,iteratedDeriv_one,uN,z2y]
    exact (HasDerivAt.fun_sum fun q _=>
     ((z12 q.2 t).const_mul (z0R R q.1 x)).const_mul (cSeq N q)).deriv
   have h2:ust s t=∑ q∈VN N,cSeq N q *(z0Q R q.1*z0S R q.1 s*(z0W q.2*z0T q.2*z0U (z0V q.2) t)):=by
    simp only [ust,iteratedDeriv_one,usN]
    exact (HasDerivAt.fun_sum fun q _=>((z12 q.2 t).const_mul _).const_mul (cSeq N q)).deriv
   change deriv (fun x=>ut x t) s=ust s t;rw[h2];simp_rw[h1]
   exact (HasDerivAt.fun_sum fun q _=>((z13 R q.1 s).mul_const _).const_mul (cSeq N q)).deriv
  have huss_l2:z1x (dp 1 0 (usN N)) 0 R≤S0:=by
   have heq:dp 1 0 (usN N)=fun s t=>
    ∑ q∈VN N,(-(z0Q R q.1)^2*cSeq N q)*(z0R R q.1 s*z0U q.2 t):=by
    ext s t;change deriv (fun x=>usN N x t) s=_;dsimp only [usN]
    rw[(HasDerivAt.fun_sum fun q _=>
     (((z14 R q.1 s).const_mul (z0Q R q.1)).mul_const (z0U q.2 t)).const_mul (cSeq N q)).deriv]
    exact Q8 rfl fun _ _=>by ring
   rw[heq];unfold z1x;simp only [zero_sub,zero_add]
   rw[(z1g hR (VN N) (fun q => -(z0Q R q.1)^2*cSeq N q) (ym N)).1]
   exact X1 (Qv fun p _=>by
    rw[mul_pow,neg_sq];refine Qc ?_ (Qg _)
    unfold z2x;nlinarith[Qg (z0Q R p.1),Qg (z0T p.2)]) (hS0 N)
  have v3J:S0≤H1scale:=QZ Jd.le (by linarith[Qg (2*R/Xc)])
  have v1Z:(∫ s in (-R)..R,∫ t in Q4..1,(ut s t)^4)≤L4bd:=by
   have h4:=hl4 (R:=R+1) JM.contDiffOn v1b;simp only [zero_sub,zero_add] at h4
   rw[Kn] at h4
   have Jh:0≤z1x ut 0 R+z1x ust 0 R+z1x (dp 0 1 ut) 0 R:=QF (QF (z1A _ _ hR.le) (z1A _ _ hR.le))
     (z1A _ _ hR.le)
   exact X1 h4 (Qb
    (X4 Jh (by linarith) 2) hCl4.le)
  have v21:(∫ s in (-R)..R,∫ t in Q4..1,(usN N s t)^4)≤L4bd:=by
   have h4:=hl4 (R:=R+1) Yx.contDiffOn v1b;simp only [zero_sub,zero_add] at h4
   have v2Z:dp 0 1 (usN N)=ust:=by ext s t;simp[dp,z1m,ust,iteratedDeriv_one]
   rw[v2Z] at h4
   have Jh:0≤z1x (usN N) 0 R+z1x (dp 1 0 (usN N)) 0 R+z1x ust 0 R:=
    QF (QF (z1A _ _ hR.le) (z1A _ _ hR.le)) (z1A _ _ hR.le)
   exact X1 h4 (Qb
    (X4 Jh (by linarith) 2) hCl4.le)
  have KS:(∫ s in (-R)..R,∫ t in Q4..1,(iteratedDeriv 1 (FN N s) t)^2)≤Vl:=by
   have yH:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,(iteratedDeriv 1 (FN N s) t)^2 ≤
     (6*(Bβ 2)^2*linSlope^2)*(ut s t)^2 +
     (3*(Bβ 2)^2)*(ut s t)^4 +
     (3*(Bβ 2)^2)*(usN N s t)^4 +
     (3*(Bβ 1)^2)*(ust s t)^2+3*E1^2:=fun s hs t ht=>by
    have hu_d:Q3 (uN N s) (ut s t) t:=by
     change Q3 (uN N s) (iteratedDeriv 1 (uN N s) t) t
     rw[iteratedDeriv_one]
     exact ((HasDerivAt.fun_sum (u:=VN N) fun q _=>
      ((z12 q.2 t).const_mul (z0R R q.1 s)).const_mul (cSeq N q)).differentiableAt).hasDerivAt
    have v41:Q3 (usN N s) (ust s t) t:=by
     change Q3 (usN N s) (iteratedDeriv 1 (usN N s) t) t
     rw[iteratedDeriv_one]
     exact ((HasDerivAt.fun_sum (u:=VN N) fun q _=>
      ((z12 q.2 t).const_mul
       (z0Q R q.1*z0S R q.1 s)).const_mul (cSeq N q)).differentiableAt).hasDerivAt
    have hE_d:Q3 (E s) (iteratedDeriv 1 (E s) t) t:=by
     rw[iteratedDeriv_one]
     exact ((hEc.comp (QT.prodMk QU)).differentiable
      (by simp)).differentiableAt.hasDerivAt
    have v1P:Q3 (fun y=>deriv β (linR s+uN N s y))
     (iteratedDeriv 2 β (linR s+uN N s t)*ut s t) t:=by
     have YL:Q3 (deriv β) (iteratedDeriv 2 β (linR s+uN N s t))
      (linR s+uN N s t):=by
      rw[iteratedDeriv_succ,iteratedDeriv_one]
      exact ((z1i vr).differentiable (by simp)).differentiableAt.hasDerivAt
     exact HasDerivAt.comp (h₂:=deriv β) t YL (hu_d.const_add (linR s))
    have v54:iteratedDeriv 1 (FN N s) t =
     iteratedDeriv 2 β (linR s+uN N s t)*ut s t*(linSlope+usN N s t) +
     deriv β (linR s+uN N s t)*ust s t+iteratedDeriv 1 (E s) t:=by
     rw[iteratedDeriv_one]
     exact ((v1P.mul (v41.const_add linSlope)).add hE_d).deriv
    rw[v54]
    exact z2G (by rw[←iteratedDeriv_one];exact (y6 1).2 _)
     ((y6 2).2 _) (hE1_bd s hs t ht)
   have v3b:Continuous (uncurry ust):=by
    rw[←Kn];exact ((JM.fderiv_right (m:=(⊤ : ℕ∞)) (by norm_cast)).clm_apply
     (contDiff_const (c:=((1,0):ℝ × ℝ)))).continuous.congr fun p=>by
     simp only [uncurry,dp,z1l]
     exact (HasFDerivAt.comp_hasDerivAt (l:=uncurry ut) p.1
      (JM.differentiable (by simp)).differentiableAt.hasFDerivAt
      ((Qn p.1).prodMk (Xh p.1 p.2))).deriv.symm
   have Jm:∀(G:ℝ→ℝ→ℝ),Continuous (uncurry G) →
    IntervalIntegrable (fun s=>∫ t in Q4..1,G s t) volume (-R) R:=fun G hG=>
    (Xi hG 0 1).intervalIntegrable _ _
   let g1:ℝ→ℝ→ℝ:=fun s t=>(6*(Bβ 2)^2*linSlope^2)*(ut s t)^2
   let g2:ℝ→ℝ→ℝ:=fun s t=>(3*(Bβ 2)^2)*(ut s t)^4
   let g3:ℝ→ℝ→ℝ:=fun s t=>(3*(Bβ 2)^2)*(usN N s t)^4
   let g4:ℝ→ℝ→ℝ:=fun s t=>(3*(Bβ 1)^2)*(ust s t)^2
   let g5:ℝ→ℝ→ℝ:=fun _ _=>3*E1^2
   have c1:Continuous (uncurry g1):=Qj.mul ((continuous_pow 2).comp JM.continuous)
   have c2:Continuous (uncurry g2):=Qj.mul ((continuous_pow 4).comp JM.continuous)
   have c3:Continuous (uncurry g3):=Qj.mul ((continuous_pow 4).comp Yx.continuous)
   have c4:Continuous (uncurry g4):=Qj.mul ((continuous_pow 2).comp v3b)
   have c5:Continuous (uncurry g5):=Qj
   have cL:Continuous (uncurry (fun s t=>(iteratedDeriv 1 (FN N s) t)^2)):=
    (continuous_pow 2).comp (YT N 1)
   have cR:Continuous (uncurry
    (fun s t=>g1 s t+g2 s t+g3 s t+g4 s t+g5 s t)):=
    (((c1.add c2).add c3).add c4).add c5
   have hm:=Q9 vp (Jm _ cL) (Jm _ cR) fun s hs=>
    Q9 Qd ((cL.comp Qo).intervalIntegrable 0 1) ((cR.comp Qo).intervalIntegrable 0 1)
     fun t ht=>yH s hs t ht
   have KC:∀(P Q:ℝ→ℝ→ℝ),Continuous (uncurry P)→Continuous (uncurry Q) →
    (∫ s in (-R)..R,∫ t in Q4..1,(P s t+Q s t)) =(∫ s in (-R)..R,∫ t in Q4..1,P s t) +
     (∫ s in (-R)..R,∫ t in Q4..1,Q s t):=fun P Q hP hQ=>by
    have hs:∀ s,(∫ t in Q4..1,(P s t+Q s t)) =(∫ t in Q4..1,P s t)+(∫ t in Q4..1,Q s t):=fun s=>
     QB ((hP.comp Qo).intervalIntegrable 0 1) ((hQ.comp Qo).intervalIntegrable 0 1)
    simp_rw[hs];exact QB (Jm P hP) (Jm Q hQ)
   rw[KC (fun s t=>g1 s t+g2 s t+g3 s t+g4 s t) g5 (((c1.add c2).add c3).add c4) c5,
    KC (fun s t=>g1 s t+g2 s t+g3 s t) g4 ((c1.add c2).add c3) c4,
    KC (fun s t=>g1 s t+g2 s t) g3 (c1.add c2) c3,KC g1 g2 c1 c2] at hm
   simp only [g1,g2,g3,g4,g5,Qz,QD,QR,sub_zero,one_mul,show R - -R=2*R by ring] at hm
   have e_ut:(∫ s in (-R)..R,∫ t in Q4..1,(ut s t)^2)=z1x ut 0 R:=by
    simp[z1x]
   have e_ust:(∫ s in (-R)..R,∫ t in Q4..1,(ust s t)^2)=z1x ust 0 R:=by
    simp[z1x]
   rw[e_ut,e_ust] at hm
   dsimp only [Vl]
   linarith[Qb v20 (by positivity:0≤6*(Bβ 2)^2*linSlope^2),Qb v1Z (by positivity:0≤3*(Bβ 2)^2),
    Qb v21 (by positivity:0≤3*(Bβ 2)^2),
    Qb v0n (by positivity:0≤3*(Bβ 1)^2)]
  have Vf:=X1 (yg N 1 (YT N 1)) KS
  calc ∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^1*(cSeq N p)^2
   = (∑ p∈VN N,(z2x R p)^2*(cSeq N p)^2) +(∑ p∈VN N,(z2x R p)^2*(z0T p.2)^(2*1)*(cSeq N p)^2):=by
        rw[←Xj];refine Q8 rfl fun p _=>by ring
   _≤S0+Vl:=QJ (hS0 N) Vf
   _≤S1:=by
    have:0≤Vl:=X1
     (Qt vp fun _ _=>Qt Qd fun _ _=>Qg _) KS
    dsimp[S1];linarith
 have K1:∀ r:ℕ,∃ Sr>0,∀ N:ℕ,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^(r+1)*(cSeq N p)^2≤Sr:=by
  intro r
  induction r with
  | zero=>exact⟨S1,v0U,hS1⟩
  | succ r ih=>
   obtain⟨Sr,hSr,hih⟩:=ih
   exact z2O hR hEc vr (by dsimp[linR];unfold Q5;fun_prop) y6 Y6
    Jd hS0 yg yV vX r hSr hih
 intro k
 rcases k with _ | r
 · exact⟨S0,Jd,fun N=>by simpa using hS0 N⟩
 · exact K1 r
private lemma z2Q {P:ℕ→(ℕ→ℕ)→Prop} (v0:∀ k (ψ θ:ℕ→ℕ),StrictMono θ→P k ψ→P k (ψ∘θ))
 (v2d:∀ k (ψ:ℕ→ℕ),P k (fun j=>ψ (j+1))→P k ψ)
 (y7:∀ k (ψ:ℕ→ℕ),StrictMono ψ→∃ θ:ℕ→ℕ,StrictMono θ∧P k (ψ∘θ)) :
 ∃ φ:ℕ→ℕ,StrictMono φ∧∀ k,P k φ:=by
 have Ve:∀ k (ψ:ℕ→ℕ),StrictMono ψ→∃ θ:ℕ→ℕ,StrictMono θ∧P k (ψ∘θ):=y7
 let next:ℕ→(ψ:{f:ℕ→ℕ // StrictMono f})→{f:ℕ→ℕ // StrictMono f}:=fun k ψ=>
   let θ:=choose (Ve k ψ.1 ψ.2);⟨ψ.1∘θ,ψ.2.comp (choose_spec (Ve k ψ.1 ψ.2)).1⟩
 let seq:ℕ→{f:ℕ→ℕ // StrictMono f}:=Nat.rec ⟨id,strictMono_id⟩ (fun k ih=>next k ih)
 have v3m:∀ k,P k (seq (k+1)).1:=fun k=>(choose_spec (Ve k (seq k).1 (seq k).2)).2
 have y0:∀ n m,n≤m→∃ τ:ℕ→ℕ,StrictMono τ∧(seq m).1=(seq n).1∘τ:=by
  intro n m hnm
  induction hnm with
  | refl=>exact⟨id,strictMono_id,rfl⟩
  | @step m _ ih=>
   obtain⟨τ,hτ,heq⟩:=ih
   let θ:=choose (Ve m (seq m).1 (seq m).2)
   have hθ:StrictMono θ:=(choose_spec (Ve m (seq m).1 (seq m).2)).1
   exact⟨τ∘θ,hτ.comp hθ,by change (seq m).1∘θ=_;rw[heq];rfl⟩
 let φ:ℕ→ℕ:=fun j=>(seq (j+1)).1 j
 have Z3:StrictMono φ:=strictMono_nat_of_lt_succ fun j=>by
  let θ:=choose (Ve (j+1) (seq (j+1)).1 (seq (j+1)).2)
  have hθ:StrictMono θ:=(choose_spec (Ve (j+1) (seq (j+1)).1 (seq (j+1)).2)).1
  have hge:j+1≤θ (j+1):=hθ.id_le (j+1);exact (seq (j+1)).2 (X3 (Nat.lt_succ_self j) hge)
 refine⟨φ,Z3,fun k => ?_⟩
 have VH:∃ ρ:ℕ→ℕ,StrictMono ρ ∧(fun j=>φ (j+k))=(seq (k+1)).1∘ρ:=by
  let ρ:ℕ→ℕ:=fun j=>choose (y0 (k+1) (j+k+1) (by omega)) (j+k)
  have ZM:∀ j,(seq (k+1)).1 (ρ j)=φ (j+k):=fun j=>by
   have h:=(choose_spec (y0 (k+1) (j+k+1) (by omega))).2
   exact (congr_fun h (j+k)).symm
  have Vv:StrictMono ρ:=fun i j hij=>by
   by_contra hge
   have vd:=(seq (k+1)).2.monotone (le_of_not_gt hge);rw[ZM i,ZM j] at vd
   exact not_lt.mpr vd (Z3 (by omega))
  exact⟨ρ,Vv,funext fun j=>(ZM j).symm⟩
 obtain⟨ρ,hρ,hρeq⟩:=VH
 have W1:P k (fun j=>φ (j+k)):=hρeq ▸ v0 k _ ρ hρ (v3m k)
 have VD:∀ m,P k (fun j=>φ (j+m))→P k φ:=by
  intro m;induction m with
  | zero=>exact fun h=>h
  | succ m Z2=>
   intro h
   have heq:(fun j:ℕ=>φ (j+1+m))=fun j:ℕ=>φ (j+(m+1)):=
    funext fun j=>congr_arg φ ((Nat.add_right_comm j 1 m).trans (Nat.add_assoc j m 1))
   exact Z2 (v2d k (fun j=>φ (j+m)) (heq.symm ▸ h))
 exact VD k W1
private lemma z2R {G:ℝ→ℝ→ℝ}(R:ℝ) (hR:0<R) (ZF:Q0 (uncurry G)) :
 Q0 (fun p:ℝ × ℝ=>∫ σ in (-R)..p.1,G σ p.2):=by
 refine continuous_iff_continuousAt.mpr ?_;intro v6
 let M:ℝ:=max R (|v6.1| + 2);have hM:0<M:=X3 hR (QL _ _)
 let K:Set (ℝ × ℝ):=Icc (-M) M ×ˢ Icc (v6.2-1) (v6.2+1)
 have hKc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
 have y2:=Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous ZF.continuousOn)
 obtain⟨v59,v3n⟩:=hKc.exists_bound_of_continuousOn ZF.continuousOn
 let MG:ℝ:=max v59 1;have hMG:0<MG:=X3 Qf (QM _ _);rw[continuousAt_iff];intro ε hε
 obtain⟨v3M,hδ₁,v4D⟩:=y2 (ε / (4*M)) (by positivity)
 let δ:ℝ:=min (1/2) (min v3M (ε / (4*MG)))
 refine⟨δ,lt_min (by norm_num) (lt_min hδ₁ (by positivity)),fun p hp => ?_⟩
 rw[Prod.dist_eq,max_lt_iff,dist_eq,dist_eq] at hp
 have v31 : |p.1-v6.1| < δ:=hp.1;have Wv : |p.2-v6.2| < δ:=hp.2;have v3W:δ≤1/2:=min_le_left _ _
 have hp1M:p.1∈Icc (-M) M:=⟨by linarith[QM R (|v6.1| + 2),QN v6.1,(abs_lt.mp v31).1],
   by linarith[QM R (|v6.1| + 2),QO v6.1,(abs_lt.mp v31).2]⟩
 have v0x:v6.1∈Icc (-M) M:=⟨by linarith[QM R (|v6.1| + 2),QN v6.1],
   by linarith[QM R (|v6.1| + 2),QO v6.1]⟩
 have hRM : -R∈Icc (-M) M:=⟨by linarith[QL R (|v6.1| + 2)],by linarith[QL R (|v6.1| + 2)]⟩
 have Vq:∀ y a b,Q2 (fun σ=>G σ y) Qu a b:=fun y a b=>(ZF.comp Qw).intervalIntegrable a b
 have J6:(∫ σ in (-R)..p.1,G σ p.2)-(∫ σ in (-R)..v6.1,G σ v6.2) =
  (∫ σ in v6.1..p.1,G σ p.2)+(∫ σ in (-R)..v6.1,(G σ p.2-G σ v6.2)):=by
  linarith[Qr (Vq p.2 (-R) v6.1) (Vq p.2 v6.1 p.1),QC (Vq p.2 (-R) v6.1) (Vq v6.2 (-R) v6.1)]
 rw[dist_eq,J6]
 have b1 : |∫ σ in v6.1..p.1,G σ p.2| ≤ MG * |p.1-v6.1| := by
  simpa only [norm_eq_abs] using Xf (a:=v6.1) (b:=p.1) (f:=fun σ=>G σ p.2) (C:=MG) fun σ hσ=>
    X1 (v3n (σ,p.2) ⟨Set.uIcc_subset_Icc v0x hp1M (Set.uIoc_subset_uIcc hσ),
     by linarith[(abs_lt.mp Wv).1],by linarith[(abs_lt.mp Wv).2]⟩) (QL _ _)
 have b2 : |∫ σ in (-R)..v6.1,(G σ p.2-G σ v6.2)| ≤ (ε / (4*M))*(2*M):=by
  have h1:=Xf (a := -R) (b:=v6.1)
   (f:=fun σ=>G σ p.2-G σ v6.2) (C := ε / (4*M)) fun σ hσ=>by
    have hσM:σ∈Icc (-M) M:=Set.uIcc_subset_Icc hRM v0x (Set.uIoc_subset_uIcc hσ)
    have yc:=v4D (σ,p.2) ⟨hσM,by linarith[(abs_lt.mp Wv).1],
     by linarith[(abs_lt.mp Wv).2]⟩ (σ,v6.2) ⟨hσM,by linarith,by linarith⟩
     (by
      rw[Prod.dist_eq,dist_self,dist_eq,max_eq_right (Qh _)]
      exact X3 Wv (X1 (min_le_right _ _) (min_le_left _ _)))
    rw[dist_eq] at yc;rw[Xz];exact yc.le
  rw[Xz] at h1
  refine X1 h1 (Qb (abs_le.mpr ⟨by linarith[v0x.1,hRM.2],
   by linarith[v0x.2,hRM.1]⟩) (by positivity))
 have b1':MG * |p.1-v6.1| < ε / 4:=by
  calc MG * |p.1-v6.1| < MG*(ε / (4*MG)):=mul_lt_mul_of_pos_left
        (X3 v31 (X1 (min_le_right _ _) (min_le_right _ _))) hMG
   _ = ε / 4:=by field_simp[hMG.ne']
 have b2':(ε / (4*M))*(2*M) = ε / 2:=by field_simp[hM.ne'];ring
 linarith[abs_add_le (∫ σ in v6.1..p.1,G σ p.2) (∫ σ in (-R)..v6.1,(G σ p.2-G σ v6.2))]
private lemma z2S {R:ℝ}(hR:0<R) {m:ℕ}(hm:1≤m) {g:ℝ→ℝ}(vA:Q0 g) :
 (∫ s in (-R)..R,(∫ σ in (-R)..s,g σ)*z0S R m s) = -((z0Q R m)⁻¹ * ∫ s in (-R)..R,g s*z0R R m s) ∧
 Q2 (fun s=>(∫ σ in (-R)..s,g σ)*z0S R m s) volume (-R) R:=by
 have hμ:0<z0Q R m:=div_pos (mul_pos (Nat.cast_pos.mpr hm) pi_pos) (mul_pos two_pos hR)
 have hPd:∀ s,Q3 (fun x=>∫ σ in (-R)..x,g σ) (g s) s:=fun s=>
  intervalIntegral.integral_hasDerivAt_right (vA.intervalIntegrable (-R) s)
   (vA.stronglyMeasurableAtFilter volume (𝓝 s)) vA.continuousAt
 have hPc:Q0 (fun s=>∫ σ in (-R)..s,g σ):=
  continuous_iff_continuousAt.mpr fun s=>(hPd s).continuousAt
 have j1:Q2 (fun s=>(z0Q R m)⁻¹ * (g s*z0R R m s)) volume (-R) R:=
  ((vA.mul (z2u R m).continuous).intervalIntegrable _ _).const_mul _
 have j2:Q2 (fun s=>(∫ σ in (-R)..s,g σ)*z0S R m s) volume (-R) R:=
  (hPc.mul (z2v R m).continuous).intervalIntegrable _ _
 refine⟨?_,j2⟩
 have hd:∀ s∈uIcc (-R) R,Q3 (fun x=>(∫ σ in (-R)..x,g σ)*((z0Q R m)⁻¹ * z0R R m x))
   ((z0Q R m)⁻¹ * (g s*z0R R m s)+(∫ σ in (-R)..s,g σ)*z0S R m s) s:=
  fun s _=>((hPd s).mul (((z13 R m s).const_mul (z0Q R m)⁻¹).congr_deriv
   (inv_mul_cancel_left₀ hμ.ne' _))).congr_deriv (by ring)
 have vh:=Qq hd (j1.add j2)
 rw[(z15 hR m).1,(z15 hR m).2,mul_zero,mul_zero,mul_zero,sub_self,QB j1 j2,Qz] at vh
 linarith
private lemma z2T {R:ℝ}(hR:0<R) {c:ℕ × ℕ→ℝ}
 {U0 U2 Us0 F:ℝ→ℝ→ℝ}
 (v3i:Q0 (uncurry U0)) (hU2c:Q0 (uncurry U2))
 (WP:Q0 (uncurry Us0)) (yY:Q0 (uncurry F))
 (_hU0_p:∀ s t,U0 s (t+1)=U0 s t) (v4Q:∀ s t,U2 s (t+1)=U2 s t)
 (v3h:∀ s t,Us0 s (t+1)=Us0 s t) (hF_p:∀ s t,F s (t+1)=F s t)
 (Y3:∀ s t,Q3 (fun x=>U0 x t) (Us0 s t) s)
 (Jr:∀ t,U0 (-R) t=0∧U0 R t=0)
 (v2N:∀ p:ℕ × ℕ,1≤p.1 →z2x R p*c p = -(∫ s in (-R)..R,∫ t in Q4..1,F s t*z2y R p s t))
 (v38:∀ p:ℕ × ℕ,1≤p.1 →(∫ s in (-R)..R,∫ t in Q4..1,U0 s t*z2y R p s t)=c p ∧
  (∫ s in (-R)..R,∫ t in Q4..1,U2 s t*z2y R p s t) = -((z0T p.2)^2)*c p) :
 ∀ s∈Icc (-R) R,∀ t:ℝ,Us0 s t-Us0 (-R) t-(∫ σ in (-R)..s,(-U2 σ t+F σ t))=0:=by
 have vp : -R≤R:=by linarith
 let G:ℝ→ℝ→ℝ:=fun s t => -U2 s t+F s t
 have ZF:Q0 (uncurry G):=hU2c.neg.add yY
 have hG_p:∀ s t,G s (t+1)=G s t:=fun s t=>by simp only [G,v4Q,hF_p]
 let W:ℝ→ℝ→ℝ:=fun s t=>Us0 s t-Us0 (-R) t-∫ σ in (-R)..s,G σ t
 have hWc:Q0 (uncurry W):=(WP.sub (WP.comp (Qj.prodMk continuous_snd))).sub
   (z2R R hR ZF)
 have v0S:∀ m:ℕ,1≤m→∀ t:ℝ,(∫ s in (-R)..R,W s t*z0S R m s)=0:=fun m hm=>by
  have hμ:0<z0Q R m:=div_pos (mul_pos (Nat.cast_pos.mpr hm) pi_pos) (mul_pos two_pos hR)
  have v4r:Q0 (fun t=>∫ s in (-R)..R,W s t*z0S R m s):=Xi
    (f:=fun t s=>W s t*z0S R m s)
    ((hWc.comp (continuous_snd.prodMk continuous_fst)).mul
     ((z2v R m).continuous.comp continuous_snd)) (-R) R
  have v0E:∀ t,(∫ s in (-R)..R,W s (t+1)*z0S R m s) =∫ s in (-R)..R,W s t*z0S R m s:=fun t=>
   QA fun s _=>by simp only [W,v3h,hG_p]
  have v0F:∀ t,(∫ s in (-R)..R,W s t*z0S R m s) =z0Q R m*(∫ s in (-R)..R,U0 s t*z0R R m s) +
   (z0Q R m)⁻¹ * (∫ s in (-R)..R,G s t*z0R R m s):=fun t=>by
   have hU0t:Q0 (fun s=>U0 s t):=v3i.comp Qw
   have v4O:Q0 (fun s=>Us0 s t):=WP.comp Qw
   have hGt:Q0 (fun s=>G s t):=ZF.comp Qw
   have k1:Q2 (fun s=>Us0 s t*z0S R m s) volume (-R) R:=
    (v4O.mul (z2v R m).continuous).intervalIntegrable _ _
   have k2:Q2 (fun s=>Us0 (-R) t*z0S R m s) volume (-R) R:=
    ((z2v R m).continuous.intervalIntegrable _ _).const_mul _
   have j2:Q2 (fun s=>z0Q R m*(U0 s t*z0R R m s)) volume (-R) R:=
    ((hU0t.mul (z2u R m).continuous).intervalIntegrable _ _).const_mul _
   have i1:(∫ s in (-R)..R,Us0 s t*z0S R m s) =z0Q R m*∫ s in (-R)..R,U0 s t*z0R R m s:=by
    have vh:=integral_eq_sub_of_hasDerivAt
     (f:=fun x=>U0 x t*z0S R m x)
     (fun s _=>((Y3 s t).mul (z14 R m s)).congr_deriv (by ring))
     (k1.sub j2)
    rw[(Jr t).1,(Jr t).2,zero_mul,zero_mul,sub_self,QC k1 j2,Qz] at vh
    linarith
   have i2:(∫ s in (-R)..R,Us0 (-R) t*z0S R m s)=0:=by
    rw[Qz,integral_eq_sub_of_hasDerivAt (f:=fun x=>(z0Q R m)⁻¹ * z0R R m x)
     (fun s _=>((z13 R m s).const_mul _).congr_deriv (inv_mul_cancel_left₀ hμ.ne' _))
     ((z2v R m).continuous.intervalIntegrable _ _),
     (z15 hR m).1,(z15 hR m).2];ring
   obtain⟨i3,k3⟩:=z2S hR hm hGt
   have YA:(∫ s in (-R)..R,W s t*z0S R m s) =
    ∫ s in (-R)..R,((Us0 s t*z0S R m s-Us0 (-R) t*z0S R m s) - (∫ σ in (-R)..s,G σ t)*z0S R m s):=
    QA fun _ _=>by dsimp only [W];ring
   rw[YA,QC (k1.sub k2) k3,QC k1 k2,i1,i2,i3];ring
  refine z2m v4r v0E fun n => ?_
  simp_rw[v0F,add_mul]
  have hsw:∀(H:ℝ→ℝ→ℝ),Q0 (uncurry H) →(∫ t in Q4..1,(∫ s in (-R)..R,H s t*z0R R m s)*z0U n t) =
    ∫ s in (-R)..R,∫ t in Q4..1,H s t*z2y R (m,n) s t:=fun H hH=>by
   have hc:Q0 (uncurry fun s t=>H s t*z2y R (m,n) s t):=
    hH.mul (((z2u R m).continuous.comp continuous_fst).mul
     ((z2t n).continuous.comp continuous_snd))
   rw[z2c vp hc.continuousOn]
   exact QA fun t _=>by
    rw[←intervalIntegral.integral_mul_const]
    exact QA fun s _=>by dsimp only [z2y];ring
  have cA:Q0 (fun t=>
   z0Q R m*(∫ s in (-R)..R,U0 s t*z0R R m s)*z0U n t):=
   (Qj.mul (Xi (f:=fun t s=>U0 s t*z0R R m s)
    ((v3i.comp (continuous_snd.prodMk continuous_fst)).mul
     ((z2u R m).continuous.comp continuous_snd)) (-R) R)).mul
    (z2t n).continuous
  have cB:Q0 (fun t=>
   (z0Q R m)⁻¹ * (∫ s in (-R)..R,G s t*z0R R m s)*z0U n t):=
   (Qj.mul (Xi (f:=fun t s=>G s t*z0R R m s) ((ZF.comp (continuous_snd.prodMk continuous_fst)).mul
     ((z2u R m).continuous.comp continuous_snd)) (-R) R)).mul
    (z2t n).continuous
  rw[QB (cA.intervalIntegrable 0 1) (cB.intervalIntegrable 0 1)]
  simp_rw[mul_assoc,Qz]
  rw[hsw U0 v3i,hsw G ZF]
  have yh:Q0 (uncurry (z2y R (m,n))):=((z2u R m).continuous.comp continuous_fst).mul
    ((z2t n).continuous.comp continuous_snd)
  have hGs:(∫ s in (-R)..R,∫ t in Q4..1,G s t*z2y R (m,n) s t) =
   -(∫ s in (-R)..R,∫ t in Q4..1,U2 s t*z2y R (m,n) s t) +
   (∫ s in (-R)..R,∫ t in Q4..1,F s t*z2y R (m,n) s t):=by
   have p1:Q0 (uncurry fun s t => -(U2 s t*z2y R (m,n) s t)):=(hU2c.mul yh).neg
   have p2:Q0 (uncurry fun s t=>F s t*z2y R (m,n) s t):=yY.mul yh
   have j1:Q2 (fun s=>∫ t in Q4..1,-(U2 s t*z2y R (m,n) s t))
    volume (-R) R:=
    (Xi p1 0 1).intervalIntegrable _ _
   have j2:Q2 (fun s=>∫ t in Q4..1,F s t*z2y R (m,n) s t)
    volume (-R) R:=
    (Xi p2 0 1).intervalIntegrable _ _
   have v49 : -(∫ s in (-R)..R,∫ t in Q4..1,U2 s t*z2y R (m,n) s t) =
    ∫ s in (-R)..R,∫ t in Q4..1,-(U2 s t*z2y R (m,n) s t):=by
    rw[←intervalIntegral.integral_neg]
    exact QA fun s _=>(intervalIntegral.integral_neg).symm
   rw[v49,←QB j1 j2]
   refine QA fun s _ => ?_
   have i1:Q2 (fun t => -(U2 s t*z2y R (m,n) s t)) Qu 0 1:=(p1.comp Qo).intervalIntegrable 0 1
   have i2:Q2 (fun t=>F s t*z2y R (m,n) s t) Qu 0 1:=(p2.comp Qo).intervalIntegrable 0 1
   rw[←QB i1 i2]
   exact QA fun _ _=>by dsimp only [G];ring
  have y2:=v38 (m,n) hm
  have hfg:(∫ s in (-R)..R,∫ t in Q4..1,F s t*z2y R (m,n) s t) =
   -(z2x R (m,n)*c (m,n)):=by linarith[v2N (m,n) hm]
  rw[hGs,y2.1,y2.2,hfg];unfold z2x;dsimp only
  have hμ0:=hμ.ne';field_simp[hμ0];ring
 intro s hs t
 exact z1d hR (hWc.comp Qw).continuousOn
  (by simp[W]) (fun m hm=>v0S m hm t) s hs
private lemma z2U {R:ℝ} {G:ℝ→ℝ→ℝ} (ZF:Q0 (uncurry G)) (c s t:ℝ) :
 HasDerivWithinAt (fun x=>c+∫ σ in (-R)..x,G σ t) (G s t) (Icc (-R) R) s:=by
 have hGt:Q0 (fun σ=>G σ t):=ZF.comp Qw
 exact ((intervalIntegral.integral_hasDerivAt_right (hGt.intervalIntegrable (-R) s)
  (hGt.stronglyMeasurableAtFilter volume (𝓝 s)) hGt.continuousAt).const_add c).hasDerivWithinAt
private lemma z2V {R:ℝ} {E f fs G:ℝ→ℝ→ℝ}
 {U Us:ℕ→ℝ→ℝ→ℝ} {linSlope:ℝ}
 (hEc:Q5 (uncurry E))
 (v0K:∀ s t,fs s t=linSlope+Us 0 s t)
 (v1A:∀ s∈Ioo (-R) R,∀ t,G s t = -U 2 s t+exp (f s t)*fs s t+E s t)
 (ZE:Q0 (uncurry f))
 (y4:Q0 (uncurry fs))
 (ZF:Q0 (uncurry G))
 (Yp:∀ b,Q0 (uncurry (U b)))
 (WO:∀ b,Q0 (uncurry (Us b)))
 (vw:∀ s t,Q3 (fun x=>f x t) (fs s t) s)
 (vD:∀ s t,Q3 (fun y=>f s y) (U 1 s t) t)
 (vM:∀ s∈Ioo (-R) R,∀ t,Q3 (fun x=>fs x t) (G s t) s)
 (Y3:∀ b s t,Q3 (fun x=>U b x t) (Us b s t) s)
 (Yq:∀ b s t,Q3 (fun y=>U b s y) (U (b+1) s t) t)
 (YP:∀ b s t,Q3 (fun y=>Us b s y) (Us (b+1) s t) t) :
 Q6 (uncurry f) (Ioo (-R) R ×ˢ univ):=by
 let Ω:Set (ℝ × ℝ):=Ioo (-R) R ×ˢ univ;let D0:ℕ→ℝ→ℝ→ℝ:=fun b s t=>if b=0 then f s t else U b s t
 let D1:ℕ→ℝ→ℝ→ℝ:=fun b s t=>if b=0 then fs s t else Us b s t
 have v08:∀ b,Q0 (uncurry (D0 b)):=fun b=>by
  cases b with | zero=>exact ZE | succ b=>exact Yp (b+1)
 have KW:∀ b,Q0 (uncurry (D1 b)):=fun b=>by
  cases b with | zero=>exact y4 | succ b=>exact WO (b+1)
 have v07:∀ b,∀ s∈Ioo (-R) R,∀ t,Q3 (fun x=>D0 b x t) (D1 b s t) s:=
  fun b s _ t=>by cases b with | zero=>exact vw s t | succ b=>exact Y3 (b+1) s t
 have Y8:∀ b s t,Q3 (fun y=>D0 b s y) (D0 (b+1) s t) t:=
  fun b s t=>by cases b with | zero=>exact vD s t | succ b=>exact Yq (b+1) s t
 have Y7:∀ b s t,Q3 (fun y=>D1 b s y) (D1 (b+1) s t) t:=fun b s t=>by
   cases b with
   | zero=>
    change Q3 (fs s) (Us 1 s t) t
    rw[show fs s=fun y=>linSlope+Us 0 s y from funext (v0K s)]
    exact (YP 0 s t).const_add linSlope
   | succ b=>exact YP (b+1) s t
 have Ke:∀ b s t,iteratedDeriv b (f s) t=D0 b s t:=fun b=>by
  induction b with
  | zero=>intro s t;rfl
  | succ b ih=>
   intro s t;rw[iteratedDeriv_succ,show iteratedDeriv b (f s)=D0 b s from funext (ih s)]
   exact (Y8 b s t).deriv
 have v3B:∀ b s t,iteratedDeriv b (fs s) t=D1 b s t:=fun b=>by
  induction b with
  | zero=>intro s t;rfl
  | succ b ih=>
   intro s t;rw[iteratedDeriv_succ,show iteratedDeriv b (fs s)=D1 b s from funext (ih s)]
   exact (Y7 b s t).deriv
 have v0b:∀(A:ℕ→ℝ→ℝ),(∀ b,Q0 (A b)) →(∀ b t,Q3 (A b) (A (b+1) t) t)→Q5 (A 0):=by
  intro A hAc hAd
  refine contDiff_infty.mpr fun k => ?_
  suffices h:∀(n:ℕ) b,ContDiff ℝ (n:ℕ) (A b) from h k 0
  intro n;induction n with
  | zero=>exact fun b=>contDiff_zero.mpr (hAc b)
  | succ n ihn=>
   intro b
   change ContDiff ℝ ((n:ℕ∞)+1) (A b)
   refine (contDiff_succ_iff_deriv (n:=(n:ℕ∞))).mpr
    ⟨fun t=>(hAd b t).differentiableAt,by simp,?_⟩
   rw[show deriv (A b)=A (b+1) from funext fun t=>(hAd b t).deriv]
   exact ihn (b+1)
 have Jp:∀ s,Q5 (f s):=fun s=>
  v0b (fun b=>D0 b s) (fun b=>(v08 b).comp Qo) (fun b=>Y8 b s)
 have KJ:∀ s,Q5 (fs s):=fun s=>
  v0b (fun b=>D1 b s) (fun b=>(KW b).comp Qo) (fun b=>Y7 b s)
 have v0M:∀(m:ℕ),(∀ b,ContDiffOn ℝ (m:ℕ) (uncurry (D0 b)) Ω) →∀ j,ContDiffOn ℝ (m:ℕ)
   (uncurry fun s t=>iteratedDeriv j (exp∘f s) t) Ω:=by
  intro m hD0m j
  induction j using Nat.strongRecOn with
  | ind l ihl=>
   rcases l with _ | l
   · exact (Xn.of_le QX).comp_contDiffOn (hD0m 0)
   · have Yc:ContDiffOn ℝ (m:ℕ) (fun p:ℝ × ℝ=>∑ q∈range (l+1),
      (Nat.choose l q:ℝ)*iteratedDeriv q (exp∘f p.1) p.2 *D0 (l-q+1) p.1 p.2) Ω:=
      ContDiffOn.sum fun q hq=>(contDiffOn_const.mul (ihl q (mem_range.mp hq))).mul (hD0m (l-q+1))
     refine Yc.congr fun p _ => ?_
     have hd:deriv (exp∘f p.1)=(exp∘f p.1)*deriv (f p.1):=
      funext fun _=>(((Jp p.1).differentiable (by simp)).differentiableAt.hasDerivAt.exp).deriv
     dsimp only [uncurry];rw[iteratedDeriv_succ',hd,iteratedDeriv_mul
      ((Xn.comp (Jp p.1)).contDiffAt.of_le QX)
      ((z1i (Jp p.1)).contDiffAt.of_le QX)]
     exact Q8 rfl fun q _=>by rw[←iteratedDeriv_succ',Ke]
 let Gb:ℕ→ℝ→ℝ→ℝ:=fun b s t => -D0 (b+2) s t +(∑ i∈range (b+1),(Nat.choose b i:ℝ) *
   iteratedDeriv i (exp∘f s) t*D1 (b-i) s t)+iteratedDeriv b (E s) t
 have WY:∀(m:ℕ),(∀ b,ContDiffOn ℝ (m:ℕ) (uncurry (D0 b)) Ω) →
  (∀ b,ContDiffOn ℝ (m:ℕ) (uncurry (D1 b)) Ω) →
  ∀ b,ContDiffOn ℝ (m:ℕ) (uncurry (Gb b)) Ω:=fun m h0 h1 b=>
  (((h0 (b+2)).neg).add (ContDiffOn.sum fun i _=>
   (contDiffOn_const.mul (v0M m h0 i)).mul (h1 (b-i)))).add
   ((z2F hEc b).contDiffOn.of_le QX)
 have v3r:∀ b,∀ s∈Ioo (-R) R,∀ t,Q3 (fun y=>Gb b s y) (Gb (b+1) s t) t:=fun b s hs t=>by
  have hu2f:(fun z => -U 2 s z)=fun z => -(iteratedDeriv 2 (f s) z):=funext fun z=>by rw[Ke 2];rfl
  have Kb:Q5 (fun z => -U 2 s z):=by
   rw[hu2f];exact (z1h (Jp s) 2).neg
  have WV:Q5 ((exp∘f s)*fs s):=(Xn.comp (Jp s)).mul (KJ s)
  have KU:Q5 (E s):=hEc.comp (QT.prodMk QU)
  have hGs:G s=(((fun z => -U 2 s z)+((exp∘f s)*fs s))+E s):=funext (v1A s hs)
  have v3q:∀ m y,Gb m s y=iteratedDeriv m (G s) y:=fun m y=>by
   have VT:((m:ℕ∞):WithTop ℕ∞)≤(⊤ : ℕ∞):=WithTop.coe_le_coe.mpr le_top
   have KP:=iteratedDeriv_add (x:=y) (n:=m)
    ((Kb.add WV).contDiffAt.of_le VT) (KU.contDiffAt.of_le VT)
   have ha2:=iteratedDeriv_add (x:=y) (n:=m)
    (Kb.contDiffAt.of_le VT) (WV.contDiffAt.of_le VT)
   have hm1:=iteratedDeriv_mul (x:=y) (n:=m)
    ((Xn.comp (Jp s)).contDiffAt.of_le VT)
    ((KJ s).contDiffAt.of_le VT)
   have hit2:∀ k z,iteratedDeriv k (iteratedDeriv 2 (f s)) z=D0 (k+2) s z:=by
    intro k;induction k with
    | zero=>exact fun z=>by rw[iteratedDeriv_zero,Ke]
    | succ k ihk=>
     intro z
     have YH:iteratedDeriv k (iteratedDeriv 2 (f s))=D0 (k+2) s:=funext ihk
     rw[iteratedDeriv_succ,YH];exact (Y8 (k+2) s z).deriv
   have hu2:iteratedDeriv m (fun z => -U 2 s z) y = -D0 (m+2) s y:=by
    rw[hu2f];change iteratedDeriv m (-iteratedDeriv 2 (f s)) y=_
    rw[iteratedDeriv_neg,hit2]
   rw[hGs];refine Eq.symm (KP.trans ?_)
   change iteratedDeriv m ((fun z => -U 2 s z)+((exp∘f s)*fs s)) y+_=_
   rw[ha2,hm1,hu2];dsimp only [Gb];congr 2
   exact Q8 rfl fun i _=>by rw[v3B]
  have v51:Q5 (G s):=by rw[hGs];exact (Kb.add WV).add KU
  simp_rw[v3q];rw[iteratedDeriv_succ]
  exact ((z1h v51 b).differentiable (by simp)).differentiableAt.hasDerivAt
 have v1a:∀{s₀ s:ℝ},s₀∈Ioo (-R) R→s∈Ioo (-R) R →uIcc s₀ s⊆Ioo (-R) R:=fun vE hs x hx=>by
  rcases mem_uIcc.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
   exact⟨by linarith[vE.1,hs.1],by linarith[vE.2,hs.2]⟩
 have KR:∀ m,Q1 (uncurry (Gb m)) Ω:=fun m=>
  contDiffOn_zero.mp (WY 0 (fun q=>contDiffOn_zero.mpr (v08 q).continuousOn)
   (fun q=>contDiffOn_zero.mpr (KW q).continuousOn) m)
 have v2R:∀ m,∀ s₀∈Ioo (-R) R,∀ s∈Ioo (-R) R,∀ t,D1 m s t-D1 m s₀ t=∫ σ in s₀..s,Gb m σ t:=by
  intro m;induction m with
  | zero=>
   intro s₀ vE s hs t
   have huI:=v1a vE hs
   have hG0:∀ σ∈uIcc s₀ s,Gb 0 σ t=G σ t:=fun σ hσ=>by
    rw[v1A σ (huI hσ) t];simp[Gb,D0,D1]
   rw[QA hG0]
   exact (Qq (fun σ hσ=>vM σ (huI hσ) t) ((ZF.comp Qw).intervalIntegrable _ _)).symm
  | succ m Z2=>
   intro s₀ vE s hs t
   have huI:=v1a vE hs
   obtain⟨B,hB⟩:=(isCompact_uIcc.prod isCompact_Icc :
    IsCompact (uIcc s₀ s ×ˢ Icc (t-1) (t+1))).exists_bound_of_continuousOn
    ((KR (m+1)).mono fun p hp=>⟨huI hp.1,trivial⟩)
   have hcm:∀ y,Q1 (fun σ=>Gb m σ y) (uIcc s₀ s):=fun y=>
    (KR m).comp (Qm.prodMk Ql) fun σ hσ=>⟨huI hσ,trivial⟩
   have hcm1:Q1 (fun σ=>Gb (m+1) σ t) (uIcc s₀ s):=
    (KR (m+1)).comp (Qm.prodMk Ql) fun σ hσ=>⟨huI hσ,trivial⟩
   have hpd:Q3 (fun y=>∫ σ in s₀..s,Gb m σ y)
    (∫ σ in s₀..s,Gb (m+1) σ t) t:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F:=fun y σ=>Gb m σ y) (F':=fun y σ=>Gb (m+1) σ y)
     (bound:=fun _=>max B 0) (Ioo_mem_nhds (by linarith) (by linarith))
     (X7 fun y=>((hcm y).aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
     (ContinuousOn.intervalIntegrable (hcm t))
     ((hcm1.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
     (ae_of_all _ fun σ hσ y hy=>X1 (hB (σ,y) ⟨Set.uIoc_subset_uIcc hσ,hy.1.le,hy.2.le⟩) (QL _ _))
     intervalIntegrable_const
     (ae_of_all _ fun σ hσ y _=>v3r m σ (huI (Set.uIoc_subset_uIcc hσ)) y)).2
   exact (((Y7 m s t).sub (Y7 m s₀ t)).congr_of_eventuallyEq
    (X7 fun y=>(Z2 s₀ vE s hs y).symm)).unique hpd
 have v3C:∀ b,∀ s∈Ioo (-R) R,∀ t,Q3 (fun x=>D1 b x t) (Gb b s t) s:=fun b s hs t=>by
   let a:=(s+(-R))/2;let b':=(s+R)/2
   have Zb:s∈Ioo a b':=⟨by dsimp[a];linarith[hs.1],by dsimp[b'];linarith[hs.2]⟩
   have v0:Icc a b'⊆Ioo (-R) R:=
    fun x hx=>⟨by dsimp[a] at hx;linarith[hx.1,hs.1],by dsimp[b'] at hx;linarith[hx.2,hs.2]⟩
   have vA:Q1 (fun σ=>Gb b σ t) (Icc a b'):=(KR b).comp (Qm.prodMk Ql) fun σ hσ=>⟨v0 hσ,trivial⟩
   exact (((z26 vA ⟨Zb.1.le,Zb.2.le⟩).hasDerivAt
    (Icc_mem_nhds Zb.1 Zb.2)).const_add (D1 b a t)).congr_of_eventuallyEq (by
     filter_upwards[Ioo_mem_nhds Zb.1 Zb.2] with x hx
     linarith[v2R b a (v0 ⟨le_rfl,by linarith[Zb.1,Zb.2]⟩)
      x (v0 ⟨hx.1.le,hx.2.le⟩) t])
 have hmut:∀ m:ℕ,(∀ b,ContDiffOn ℝ ((m+1:ℕ):ℕ) (uncurry (D0 b)) Ω) ∧
  (∀ b,ContDiffOn ℝ (m:ℕ) (uncurry (D1 b)) Ω):=by
  intro m;induction m with
  | zero=>exact⟨fun b=>z2i isOpen_Ioo
   (contDiffOn_zero.mpr (KW b).continuousOn)
   (contDiffOn_zero.mpr (v08 (b+1)).continuousOn)
   (v07 b) (fun s _ t=>Y8 b s t),
   fun b=>contDiffOn_zero.mpr (KW b).continuousOn⟩
  | succ m Z2=>
   have h1:∀ b,ContDiffOn ℝ ((m+1:ℕ):ℕ) (uncurry (D1 b)) Ω:=fun b=>
    z2i isOpen_Ioo
     (WY m (fun q=>(Z2.1 q).of_le (by norm_cast;omega)) Z2.2 b)
     (Z2.2 (b+1)) (v3C b) (fun s _ t=>Y7 b s t)
   exact⟨fun b=>z2i isOpen_Ioo (h1 b) (Z2.1 (b+1)) (v07 b) (fun s _ t=>Y8 b s t),h1⟩
 exact contDiffOn_infty.mpr fun m=>((hmut m).1 0).of_le (by norm_cast;omega)
private theorem z2W {E:ℝ→ℝ→ℝ} {aM aP R:ℝ} (hR:0<R) (ha:aP≤aM) (hEc:Q5 (uncurry E))
 (yQ:∀ s t,0≤E s t)
 (Js:∀ s t,E s (t+1)=E s t) :
 ∃ f:ℝ→ℝ→ℝ,z24 E aM aP R f ∧∀ s∈Icc (-R) R,∀ t:ℝ,f s t≤aM:=by
 have vp : -R≤R:=by linarith
 obtain⟨v5a,v3A⟩:=(isCompact_Icc.prod isCompact_Icc :
  IsCompact (Icc (-R) R ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn
  hEc.continuous.continuousOn
 set EM:=max v5a 0;have hEM:0≤EM:=QM _ _
 have v04:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,|E s t| ≤ EM:=fun s hs t ht=>
  X1 (by simpa[norm_eq_abs] using v3A (s,t) ⟨hs,ht⟩) (QL _ _)
 set β:=z0K aM;have vr:Q5 β:=z0L aM;let B0:=choose (z0P aM 0);let MR:=(B0+(2*R/Xc)*EM) * √(2*R)+1
 have hMR:0<MR:=by
  have:=(choose_spec (z0P aM 0)).1
  dsimp only [MR];positivity
 let linR:ℝ→ℝ:=fun s=>(aM+aP)/2+((aP-aM)/(2*R))*s
 let linSlope:ℝ:=(aP-aM)/(2*R);have hfp:=fun N=>z2E (aM:=aM) (aP:=aP) hR hEM hEc.continuous v04 N
 let cSeq:ℕ→ℕ × ℕ→ℝ:=fun N=>choose (hfp N)
 have y9:=fun N=>choose_spec (hfp N)
 have v1d:=z2P (aM:=aM) (aP:=aP) hR hMR hEc Js cSeq
  (fun N=>(y9 N).1) (fun N=>(y9 N).2.1) (fun N=>(y9 N).2.2)
 let Sk:ℕ→ℝ:=fun k=>choose (v1d k)
 have Vs:∀ k,0<Sk k∧∀ N,∑ p∈VN N,(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq N p)^2≤Sk k:=
  fun k=>choose_spec (v1d k)
 set Cpt:ℝ:=(2*R/Xc)^2 * √(Sk 0)
 have v3c:∀ N p,|cSeq N p| ≤ Cpt:=fun N p=>by
  by_cases hp:p∈VN N
  · have VQ:1≤p.1:=(Xb.mp (mem_product.mp hp).1).1
    have h1:(z2x R p)^2*(cSeq N p)^2≤Sk 0:=by
     have vd:=single_le_sum
      (f:=fun q=>(z2x R q)^2*(1+(z0T q.2)^2)^0*(cSeq N q)^2)
      (fun _ _=>by positivity) hp
     simpa using X1 vd ((Vs 0).2 N)
    have h2 : |z2x R p*cSeq N p| ≤ √(Sk 0):=le_sqrt_of_sq_le (by rwa [sq_abs,mul_pow])
    have hlo:=(z2A hR VQ).1;have hlp:=(z2A hR VQ).2;rw[abs_mul,QQ hlp] at h2
    have v2F:(z2x R p)⁻¹ ≤ (2*R/Xc)^2:=by
     have h1:=inv_anti₀ (by positivity) hlo;rwa [←inv_pow,inv_div] at h1
    calc |cSeq N p| = (z2x R p)⁻¹ * (z2x R p * |cSeq N p|):=by
          rw[inv_mul_cancel_left₀ hlp.ne']
     _≤(2*R/Xc)^2 * √(Sk 0):=mul_le_mul v2F h2 (by positivity) (by positivity)
  · have h0:cSeq N p=0:=(y9 N).1 p hp
    rw[h0,abs_zero];dsimp only [Cpt];positivity
 let enc:ℕ ≃ ℕ × ℕ:=Denumerable.eqv (ℕ × ℕ) |>.symm
 obtain⟨φ,hφ,hφ_conv⟩:=z2Q (P:=fun k ψ=>∃ l:ℝ,Tendsto (fun j=>cSeq (ψ j) (enc k)) atTop (𝓝 l))
  (fun _ _ θ hθ ⟨l,hl⟩=>⟨l,hl.comp hθ.tendsto_atTop⟩)
  (fun _ ψ ⟨l,hl⟩=>⟨l,(tendsto_add_atTop_iff_nat 1).mp hl⟩)
  (fun k ψ _=>by
   obtain⟨l,_,θ,hθ,hl⟩:=(isCompact_Icc (a := -Cpt) (b:=Cpt)).isSeqCompact
    (fun j=>abs_le.mp (v3c (ψ j) (enc k)))
   exact⟨θ,hθ,l,hl⟩)
 let c:ℕ × ℕ→ℝ:=fun p=>choose (hφ_conv (enc.symm p))
 have YN:∀ p,Tendsto (fun j=>cSeq (φ j) p) atTop (𝓝 (c p)):=fun p=>by
  simpa[c] using choose_spec (hφ_conv (enc.symm p))
 have yG:∀ n,c (0,n)=0:=fun n=>
  X9 (YN (0,n))
   (X8.congr fun j=>((y9 (φ j)).1 (0,n) (by simp[VN])).symm)
 have y8:∀(k:ℕ) (T:Finset (ℕ × ℕ)),∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^k*(c p)^2≤Sk k:=fun k T=>by
  have VV:Tendsto (fun j=>
   ∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq (φ j) p)^2)
   atTop (𝓝 (∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^k*(c p)^2)):=
   tendsto_finsetSum T fun p _=>((YN p).pow 2).const_mul _
  refine le_of_tendsto VV (X7 fun j => ?_)
  calc ∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq (φ j) p)^2
   = ∑ p∈T.filter (· ∈ VN (φ j)),(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq (φ j) p)^2:=
        (sum_filter_of_ne fun p _ V4=>by
         by_contra hnm
         have h0:cSeq (φ j) p=0:=(y9 (φ j)).1 p hnm;simp[h0] at V4).symm
   _≤∑ p∈VN (φ j),(z2x R p)^2*(1+(z0T p.2)^2)^k*(cSeq (φ j) p)^2:=
    sum_le_sum_of_subset_of_nonneg (fun _ h=>(Finset.mem_filter.mp h).2)
     (fun _ _ _=>by positivity)
   _≤Sk k:=(Vs k).2 (φ j)
 set v5:ℝ:=(√R)⁻¹ * √2;have Zy:0<v5:=by dsimp[v5];positivity
 let majU:ℕ→ℕ × ℕ→ℝ:=fun b p=>v5*(|c p| * (z0T p.2)^b)
 let majUs:ℕ→ℕ × ℕ→ℝ:=fun b p=>v5*(|c p| * z0Q R p.1*(z0T p.2)^b)
 have vf:∀ b:ℕ,Summable (majU b)∧Summable (majUs b):=fun b=>by
  have Vp:=z2B hR;set yM:=10*(2*R/Xc)^2
  have v4y:∀ T:Finset (ℕ × ℕ),∑ p∈T,majU b p ≤v5 * √((1+(2*R/Xc)^2)*yM*Sk (b+1)):=fun T=>by
   let T1:=T.filter (fun p=>1≤p.1)
   have heq:∑ p∈T,majU b p=∑ p∈T1,majU b p:=(sum_filter_of_ne fun p _ V4=>by
     by_contra h0;obtain⟨n,rfl⟩:∃ n,p=(0,n):=⟨p.2,Prod.ext (by omega) rfl⟩
     simp[majU,yG] at V4).symm
   rw[heq];dsimp only [majU];rw[←mul_sum]
   refine Qb ?_ Zy.le
   have h1:=(z2C hR (Vs (b+1)).1.le T1
    (fun p hp=>(Finset.mem_filter.mp hp).2) (y8 (b+1) T1)).1 b (Nat.le_succ b)
   have v2L:∑ p∈T1,z2z R p≤yM:=
    X1 (Vp.1.sum_le_tsum T1 fun p _=>by unfold z2z;split_ifs <;> positivity)
     Vp.2
   exact X1 h1 (Xs (Qc
    (Qb v2L (by positivity)) (Vs (b+1)).1.le))
  have v2V:∀ T:Finset (ℕ × ℕ),∑ p∈T,majUs b p ≤v5 * √(yM*Sk (b+1)):=fun T=>by
   let T1:=T.filter (fun p=>1≤p.1)
   have heq:∑ p∈T,majUs b p=∑ p∈T1,majUs b p:=(sum_filter_of_ne fun p _ V4=>by
     by_contra h0;obtain⟨n,rfl⟩:∃ n,p=(0,n):=⟨p.2,Prod.ext (by omega) rfl⟩
     simp[majUs,yG] at V4).symm
   rw[heq];dsimp only [majUs];rw[←mul_sum]
   refine Qb ?_ Zy.le
   have h1:=(z2C hR (Vs (b+1)).1.le T1
    (fun p hp=>(Finset.mem_filter.mp hp).2) (y8 (b+1) T1)).2 b le_rfl
   have v2L:∑ p∈T1,z2z R p≤yM:=
    X1 (Vp.1.sum_le_tsum T1 fun p _=>by unfold z2z;split_ifs <;> positivity)
     Vp.2
   exact X1 h1 (Xs (Qc v2L (Vs (b+1)).1.le))
  have v17:∀ p:ℕ × ℕ,0≤(z0T p.2)^b:=fun p=>QI (z0X p.2) b
  exact⟨summable_of_sum_le (fun p=>QG Zy.le (QG (Qh _) (v17 p))) v4y,
   summable_of_sum_le (fun p=>QG Zy.le
    (QG (QG (Qh _) (by unfold z0Q;positivity)) (v17 p))) v2V⟩
 let termU:ℕ→ℕ × ℕ→ℝ→ℝ→ℝ:=fun b p s t=>c p*z0R R p.1 s*iteratedDeriv b (z0U p.2) t
 let termUs:ℕ→ℕ × ℕ→ℝ→ℝ→ℝ:=fun b p s t=>c p*(z0Q R p.1*z0S R p.1 s)*iteratedDeriv b (z0U p.2) t
 have ve:∀ b p s t,‖termU b p s t‖ ≤ majU b p ∧ ‖termUs b p s t‖ ≤ majUs b p:=fun b p s t=>by
  have bs:=z16 hR p.1 s;have bp:=z17 (z2n p.2 b) t;have v2u:0≤z0Q R p.1:=by unfold z0Q;positivity
  refine⟨?_,?_⟩
  · dsimp only [termU,majU,v5]
    rw[Xz,z2r,abs_mul,abs_mul,abs_mul,abs_mul,z2q,one_mul,abs_pow,QP (z0X p.2)]
    calc |c p| * |z0R R p.1 s| * ((z0T p.2)^b * |z0U _ t|)
     = (|z0R R p.1 s| * |z0U _ t|)*(|c p| * (z0T p.2)^b):=by ring
     _≤((√R)⁻¹ * √2)*(|c p| * (z0T p.2)^b):=Qc
       (mul_le_mul bs.1 bp (Qh _) (by positivity))
       (QG (Qh _) (QI (z0X p.2) b))
  · dsimp only [termUs,majUs,v5]
    rw[Xz,z2r,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,QP v2u,z2q,one_mul,abs_pow,QP (z0X p.2)]
    calc |c p| * (z0Q R p.1 * |z0S R p.1 s|)*((z0T p.2)^b * |z0U _ t|)
     = (|z0S R p.1 s| * |z0U _ t|)*(|c p| * z0Q R p.1*(z0T p.2)^b):=by ring
     _≤((√R)⁻¹ * √2)*(|c p| * z0Q R p.1*(z0T p.2)^b):=Qc
       (mul_le_mul bs.2 bp (Qh _) (by positivity))
       (QG (QG (Qh _) (by unfold z0Q;positivity)) (QI (z0X p.2) b))
 let U:ℕ→ℝ→ℝ→ℝ:=fun b s t=>∑' p:ℕ × ℕ,termU b p s t
 let Us:ℕ→ℝ→ℝ→ℝ:=fun b s t=>∑' p:ℕ × ℕ,termUs b p s t
 have Yp:∀ b,Q0 (uncurry (U b)):=fun b=>
  continuous_tsum (fun p=>((Qj.mul ((z2u R p.1).continuous.comp continuous_fst)).mul
   (((z2t p.2).continuous_iteratedDeriv b QX).comp continuous_snd)))
   (vf b).1 (fun p x=>(ve b p x.1 x.2).1)
 have WO:∀ b,Q0 (uncurry (Us b)):=fun b=>
  continuous_tsum (fun p=>((Qj.mul (Qj.mul ((z2v R p.1).continuous.comp continuous_fst))).mul
   (((z2t p.2).continuous_iteratedDeriv b QX).comp continuous_snd)))
   (vf b).2 (fun p x=>(ve b p x.1 x.2).2)
 have Y3:∀ b s t,Q3 (fun x=>U b x t) (Us b s t) s:=fun b s t=>
  hasDerivAt_tsum_of_isPreconnected (g':=fun p x=>termUs b p x t) (t:=univ)
   (vf b).2 isOpen_univ isPreconnected_univ (fun p x _=>by
    dsimp only [termU,termUs]
    simpa[mul_assoc] using ((z13 R p.1 x).const_mul (c p)).mul_const (iteratedDeriv b (z0U p.2) t))
   (fun p x _=>(ve b p x t).2) (mem_univ s)
   ((vf b).1.of_norm_bounded fun p=>(ve b p s t).1) (mem_univ s)
 have Yq:∀ b s t,Q3 (fun y=>U b s y) (U (b+1) s t) t:=fun b s t=>
  hasDerivAt_tsum_of_isPreconnected (g':=fun p y=>termU (b+1) p s y) (t:=univ)
   (vf (b+1)).1 isOpen_univ isPreconnected_univ (fun p y _=>by
    dsimp only [termU];rw[iteratedDeriv_succ]
    exact (((z1h (z2t p.2) b).differentiable
     (by simp)).differentiableAt.hasDerivAt).const_mul (c p*z0R R p.1 s))
   (fun p y _=>(ve (b+1) p s y).1) (mem_univ t)
   ((vf b).1.of_norm_bounded fun p=>(ve b p s t).1) (mem_univ t)
 have YP:∀ b s t,Q3 (fun y=>Us b s y) (Us (b+1) s t) t:=fun b s t=>
  hasDerivAt_tsum_of_isPreconnected (g':=fun p y=>termUs (b+1) p s y) (t:=univ)
   (vf (b+1)).2 isOpen_univ isPreconnected_univ (fun p y _=>by
    dsimp only [termUs];rw[iteratedDeriv_succ]
    exact (((z1h (z2t p.2) b).differentiable
     (by simp)).differentiableAt.hasDerivAt).const_mul
     (c p*(z0Q R p.1*z0S R p.1 s)))
   (fun p y _=>(ve (b+1) p s y).2) (mem_univ t)
   ((vf b).2.of_norm_bounded fun p=>(ve b p s t).2) (mem_univ t)
 have Ka:∀ s t,U 0 s (t+1)=U 0 s t:=fun s t=>by
  dsimp only [U,termU];congr 1;ext p;simp[z11]
 have Jr:∀ t,U 0 (-R) t=0∧U 0 R t=0:=fun t=>by
  constructor <;> (dsimp only [U,termU];convert tsum_zero with p)
  · rw[(z15 hR p.1).1];ring
  · rw[(z15 hR p.1).2];ring
 have ZR:∀ ε > 0,∃ J:ℕ,∀ j≥J,∀ s t:ℝ,
  |(∑ p∈VN (φ j),cSeq (φ j) p*z2y R p s t)-U 0 s t| < ε ∧
  |(∑ p∈VN (φ j),cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)) -
   Us 0 s t| < ε := fun ε hε => by
  have Vp:=z2B hR
  have Jn:∀ p,0≤z2z R p:=fun p=>by
   unfold z2z;split_ifs <;> positivity
  set α := 1+(2*R/Xc)^2;set δ:=(ε / (3*v5))^2/(α * Sk 1)
  have hδ:0<δ:=by have:=(Vs 1).1;dsimp[δ,α];positivity
  obtain⟨S,hS_tail⟩:∃ S:Finset (ℕ × ℕ),∀ T:Finset (ℕ × ℕ),Disjoint T S→∑ p∈T,z2z R p≤δ:=by
   have hhs:=Metric.tendsto_nhds.mp Vp.1.hasSum;obtain⟨v16,hUset⟩:=eventually_atTop.mp (hhs δ hδ)
   refine⟨v16,fun T hdisj => ?_⟩
   have h1:=hUset v16 le_rfl
   have h2:∑ p∈T ∪ v16,z2z R p≤∑' p,z2z R p:=Vp.1.sum_le_tsum _ fun p _=>Jn p
   rw[Finset.sum_union hdisj] at h2
   rw[dist_eq,abs_of_nonpos (sub_nonpos.mpr (Vp.1.sum_le_tsum v16 fun p _=>Jn p))] at h1
   linarith
  have yx:∀(T:Finset (ℕ × ℕ)) (d:ℕ × ℕ→ℝ),(∀ p∈T,1≤p.1)→Disjoint T S →
   (∑ p∈T,(z2x R p)^2*(1+(z0T p.2)^2)^1*(d p)^2≤Sk 1) →
   v5*(∑ p∈T,|d p|) ≤ ε / 3∧v5*(∑ p∈T,|d p| * z0Q R p.1) ≤ ε / 3:=
   fun T d hT1 hdisj hen=>by
   have J6:=z2C (k:=0) hR (Vs 1).1.le T hT1 hen
   have h1:=J6.1 0 (Nat.zero_le 1);simp only [pow_zero,mul_one] at h1
   have h2:=J6.2 0 le_rfl;simp only [pow_zero,mul_one] at h2
   have v3V:=hS_tail T hdisj
   have v28 : α * (∑ p∈T,z2z R p)*Sk 1≤(ε / (3*v5))^2:=by
    calc α * (∑ p∈T,z2z R p)*Sk 1 ≤ α * δ*Sk 1:=Qc (Qb v3V (by dsimp[α];positivity))
           (Vs 1).1.le
     _=(ε / (3*v5))^2:=by
      dsimp[δ];have:=(Vs 1).1.ne';have : α ≠ 0:=by dsimp[α];positivity
      field_simp
   have hr1 : √(α * (∑ p∈T,z2z R p)*Sk 1) ≤ ε / (3*v5):=by
    rw[←sqrt_sq (by positivity:0 ≤ ε / (3*v5))]
    exact Xs v28
   have yN : √((∑ p∈T,z2z R p)*Sk 1) ≤ ε / (3*v5):=X1 (Xs (Qc
     (QZ (QE fun p _=>Jn p)
      (by dsimp[α];linarith[Qg (2*R/Xc)])) (Vs 1).1.le)) hr1
   have hcan:v5*(ε / (3*v5)) = ε / 3:=by
    have:=Zy.ne';field_simp
   exact⟨by simpa[hcan] using Qb (X1 h1 hr1) Zy.le,by simpa[hcan] using Qb (X1 h2 yN) Zy.le⟩
  have V5:∀ s t,
   |U 0 s t-∑ p∈S,termU 0 p s t| ≤ ε / 3 ∧
   |Us 0 s t-∑ p∈S,termUs 0 p s t| ≤ ε / 3:=fun s t=>by
   have ht1:Summable (fun p=>termU 0 p s t):=(vf 0).1.of_norm_bounded fun p=>(ve 0 p s t).1
   have ht2:Summable (fun p=>termUs 0 p s t):=(vf 0).2.of_norm_bounded fun p=>(ve 0 p s t).2
   have v4A:∀ W:Finset (ℕ × ℕ),S⊆W →
    |(∑ p∈W,termU 0 p s t)-∑ p∈S,termU 0 p s t| ≤ ε / 3:=fun W hSW=>by
    rw[←Finset.sum_sdiff hSW,add_sub_cancel_right]
    let T:=(W \ S).filter (fun p=>1≤p.1)
    have heq:∑ p∈W \ S,termU 0 p s t=∑ p∈T,termU 0 p s t:=(sum_filter_of_ne fun p _ V4=>by
      by_contra h0;obtain⟨n,rfl⟩:∃ n,p=(0,n):=⟨p.2,Prod.ext (by omega) rfl⟩
      simp[termU,yG] at V4).symm
    rw[heq]
    refine X1 (Finset.abs_sum_le_sum_abs (fun p=>termU 0 p s t) T) ?_
    have vd:∑ p∈T,|termU 0 p s t| ≤ v5*∑ p∈T,|c p| := by
     rw[mul_sum];refine Qv fun p _ => ?_
     simpa[majU,norm_eq_abs] using (ve 0 p s t).1
    exact X1 vd (yx T c (fun p hp=>(Finset.mem_filter.mp hp).2)
     (Finset.disjoint_left.mpr fun p hp=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2)
     (y8 1 T)).1
   have v4z:∀ W:Finset (ℕ × ℕ),S⊆W →
    |(∑ p∈W,termUs 0 p s t)-∑ p∈S,termUs 0 p s t| ≤ ε / 3:=fun W hSW=>by
    rw[←Finset.sum_sdiff hSW,add_sub_cancel_right]
    let T:=(W \ S).filter (fun p=>1≤p.1)
    have heq:∑ p∈W \ S,termUs 0 p s t=∑ p∈T,termUs 0 p s t:=(sum_filter_of_ne fun p _ V4=>by
      by_contra h0;obtain⟨n,rfl⟩:∃ n,p=(0,n):=⟨p.2,Prod.ext (by omega) rfl⟩
      simp[termUs,yG] at V4).symm
    rw[heq]
    refine X1 (Finset.abs_sum_le_sum_abs (fun p=>termUs 0 p s t) T) ?_
    have vd:∑ p∈T,|termUs 0 p s t| ≤ v5*∑ p∈T,|c p| * z0Q R p.1:=by
     rw[mul_sum];refine Qv fun p _ => ?_
     simpa[majUs,norm_eq_abs] using (ve 0 p s t).2
    exact X1 vd (yx T c (fun p hp=>(Finset.mem_filter.mp hp).2)
     (Finset.disjoint_left.mpr fun p hp=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2)
     (y8 1 T)).2
   exact⟨le_of_tendsto ((Tendsto.sub ht1.hasSum X8).abs) (eventually_atTop.mpr ⟨S,v4A⟩),
    le_of_tendsto ((Tendsto.sub ht2.hasSum X8).abs) (eventually_atTop.mpr ⟨S,v4z⟩)⟩
  set Mmu:ℝ:=1+∑ p∈S,z0Q R p.1
  have v0X:0<Mmu:=by
   have:0≤∑ p∈S,z0Q R p.1:=QE fun p _=>by unfold z0Q;positivity
   dsimp[Mmu];linarith
  have v4s:Tendsto (fun j=>∑ p∈S,|cSeq (φ j) p-c p|) atTop (𝓝 0):=by
   have h1:Tendsto (fun j=>∑ p∈S,|cSeq (φ j) p-c p|) atTop
    (𝓝 (∑ _p∈S,|(0:ℝ)|)):=
    tendsto_finsetSum S fun p _=>by
     simpa only [sub_self] using ((YN p).sub (X8 (x:=c p))).abs
   simpa only [abs_zero,sum_const_zero] using h1
  obtain⟨J,hJ⟩:=eventually_atTop.mp
   (v4s (gt_mem_nhds (show 0 < ε / (3*v5*Mmu) by positivity)))
  refine⟨J,fun j hj s t => ?_⟩
  have KF:∑ p∈S,|cSeq (φ j) p-c p| < ε / (3*v5*Mmu):=hJ j hj
  have Kx:∀(ψm:ℕ × ℕ→ℝ),∑ p∈VN (φ j),cSeq (φ j) p*ψm p =
    (∑ p∈S,cSeq (φ j) p*ψm p)+(∑ p∈VN (φ j) \ S,cSeq (φ j) p*ψm p):=
   fun ψm=>by
   have h1:∑ p∈S,cSeq (φ j) p*ψm p=∑ p∈VN (φ j) ∩ S,cSeq (φ j) p*ψm p:=by
    refine (Finset.sum_subset Finset.inter_subset_right fun p hpS hni => ?_).symm
    have hnm:p∉VN (φ j):=fun h=>hni (Finset.mem_inter.mpr ⟨h,hpS⟩)
    have h0:cSeq (φ j) p=0:=(y9 (φ j)).1 p hnm;rw[h0,zero_mul]
   rw[h1,add_comm,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
  have hts:=yx (VN (φ j) \ S) (cSeq (φ j))
   (fun p hp=>(Xb.mp (mem_product.mp (Finset.mem_sdiff.mp hp).1).1).1)
   Finset.sdiff_disjoint
   (X1 (sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    fun _ _ _=>by positivity) ((Vs 1).2 (φ j)))
  have KA:=V5 s t
  have YR:∀ p,|z2y R p s t| ≤ v5 ∧
   |z0Q R p.1*z0S R p.1 s*z0U p.2 t| ≤ v5*z0Q R p.1:=fun p=>by
   have bs:=z16 hR p.1 s;have bp:=z17 p.2 t;have hmn:0≤z0Q R p.1:=by unfold z0Q;positivity
   exact⟨by
    dsimp[z2y,v5];rw[abs_mul]
    exact mul_le_mul bs.1 bp (Qh _) (by positivity),
    by
     dsimp[v5];rw[abs_mul,abs_mul,QP hmn]
     calc z0Q R p.1 * |z0S R p.1 s| * |z0U p.2 t|
      = (|z0S R p.1 s| * |z0U p.2 t|)*z0Q R p.1:=by ring
      _≤((√R)⁻¹ * √2)*z0Q R p.1:=Qc
        (mul_le_mul bs.2 bp (Qh _) (by positivity)) hmn⟩
  refine⟨?_,?_⟩
  · rw[Kx (fun p=>z2y R p s t)]
    have JX : |(∑ p∈S,cSeq (φ j) p*z2y R p s t)-∑ p∈S,termU 0 p s t| < ε / 3:=by
     have YA:(∑ p∈S,cSeq (φ j) p*z2y R p s t)-∑ p∈S,termU 0 p s t =
      ∑ p∈S,(cSeq (φ j) p-c p)*z2y R p s t:=by
      rw[←sum_sub_distrib];refine Q8 rfl fun p _ => ?_
      simp only [termU,z2y,iteratedDeriv_zero];ring
     rw[YA]
     calc |∑ p∈S,(cSeq (φ j) p-c p)*z2y R p s t|
      ≤ v5*Mmu*∑ p∈S,|cSeq (φ j) p-c p| := by
           rw[mul_sum];refine X1 (Finset.abs_sum_le_sum_abs _ _) (Qv fun p _ => ?_)
           rw[abs_mul]
           have h1:v5≤v5*Mmu:=X0 Zy.le (by
            have:0≤∑ q∈S,z0Q R q.1:=QE fun q _=>by unfold z0Q;positivity
            dsimp[Mmu];linarith)
           calc |cSeq (φ j) p-c p| * |z2y R p s t|
            ≤ |cSeq (φ j) p-c p| * (v5*Mmu):=Qb (X1 (YR p).1 h1) (Qh _)
            _=_:=by ring
      _<v5*Mmu*(ε / (3*v5*Mmu)):=mul_lt_mul_of_pos_left KF (mul_pos Zy v0X)
      _ = ε / 3:=by have:=Zy.ne';have:=v0X.ne';field_simp
    have YL : |∑ p∈VN (φ j) \ S,cSeq (φ j) p*z2y R p s t| ≤ ε / 3:=by
     refine X1 (Finset.abs_sum_le_sum_abs _ _) (X1 ?_ hts.1)
     rw[mul_sum];refine Qv fun p _ => ?_
     rw[abs_mul,mul_comm]
     exact Qc (YR p).1 (Qh _)
    set a1:=∑ p∈S,cSeq (φ j) p*z2y R p s t;set a2:=∑ p∈VN (φ j) \ S,cSeq (φ j) p*z2y R p s t
    set b1:=∑ p∈S,termU 0 p s t
    calc |(a1+a2)-U 0 s t| = |(a1-b1)+a2-(U 0 s t-b1)| := by ring_nf
     _ ≤ |(a1-b1)+a2| + |U 0 s t-b1| := abs_sub _ _
     _ ≤ |a1-b1| + |a2| + |U 0 s t-b1| := add_le_add_left (abs_add_le _ _) _
     _ < ε := by linarith[KA.1]
  · rw[Kx (fun p=>z0Q R p.1*z0S R p.1 s*z0U p.2 t)]
    have JX : |(∑ p∈S,cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)) -
     ∑ p∈S,termUs 0 p s t| < ε / 3:=by
     have YA:(∑ p∈S,cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)) -
      ∑ p∈S,termUs 0 p s t =
      ∑ p∈S,(cSeq (φ j) p-c p)*(z0Q R p.1*z0S R p.1 s*z0U p.2 t):=by
      rw[←sum_sub_distrib];refine Q8 rfl fun p _ => ?_
      simp only [termUs,iteratedDeriv_zero];ring
     rw[YA]
     calc |∑ p∈S,(cSeq (φ j) p-c p)*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)|
      ≤ v5*Mmu*∑ p∈S,|cSeq (φ j) p-c p| := by
           rw[mul_sum];refine X1 (Finset.abs_sum_le_sum_abs _ _) (Qv fun p hp => ?_)
           rw[abs_mul]
           have v2v:z0Q R p.1≤Mmu:=by
            have:=single_le_sum (f:=fun q=>z0Q R q.1)
             (fun q _=>by unfold z0Q;positivity) hp
            dsimp[Mmu];linarith
           calc _ ≤ |cSeq (φ j) p-c p| * (v5*Mmu):=Qb
                 (X1 (YR p).2 (Qb v2v Zy.le))
                 (Qh _)
            _=_:=by ring
      _<v5*Mmu*(ε / (3*v5*Mmu)):=mul_lt_mul_of_pos_left KF (mul_pos Zy v0X)
      _ = ε / 3:=by have:=Zy.ne';have:=v0X.ne';field_simp
    have YL : |∑ p∈VN (φ j) \ S,cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)| ≤ ε / 3:=by
     refine X1 (Finset.abs_sum_le_sum_abs _ _) (X1 ?_ hts.2)
     rw[mul_sum];refine Qv fun p _ => ?_
     rw[abs_mul]
     calc |cSeq (φ j) p| * |z0Q R p.1*z0S R p.1 s*z0U p.2 t|
      ≤ |cSeq (φ j) p| * (v5*z0Q R p.1):=Qb (YR p).2 (Qh _)
      _=v5*(|cSeq (φ j) p| * z0Q R p.1):=by ring
    set a1:=∑ p∈S,cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)
    set a2:=∑ p∈VN (φ j) \ S,cSeq (φ j) p*(z0Q R p.1*z0S R p.1 s*z0U p.2 t)
    set b1:=∑ p∈S,termUs 0 p s t
    calc |(a1+a2)-Us 0 s t| = |(a1-b1)+a2-(Us 0 s t-b1)| := by ring_nf
     _ ≤ |(a1-b1)+a2| + |Us 0 s t-b1| := abs_sub _ _
     _ ≤ |a1-b1| + |a2| + |Us 0 s t-b1| := add_le_add_left (abs_add_le _ _) _
     _ < ε := by linarith[KA.2]
 let f:ℝ→ℝ→ℝ:=fun s t=>linR s+U 0 s t
 let fs:ℝ→ℝ→ℝ:=fun s t=>linSlope+Us 0 s t
 let F:ℝ→ℝ→ℝ:=fun s t=>deriv β (f s t)*fs s t+E s t
 let G:ℝ→ℝ→ℝ:=fun s t => -U 2 s t+F s t
 have ZE:Q0 (uncurry f):=((by dsimp[linR];fun_prop:Q0 linR).comp continuous_fst).add (Yp 0)
 have y4:Q0 (uncurry fs):=Qj.add (WO 0)
 have yY:Q0 (uncurry F):=(((vr.continuous_deriv (by simp)).comp ZE).mul y4).add hEc.continuous
 have ZF:Q0 (uncurry G):=(Yp 2).neg.add yY
 have VX:∀ p:ℕ × ℕ,1≤p.1 →z2x R p*c p = -(∫ s in (-R)..R,∫ t in Q4..1,F s t*z2y R p s t):=
  fun p VQ=>by
  let B1:=choose (z0P aM 1);have hB1:=choose_spec (z0P aM 1);let B2:=choose (z0P aM 2)
  have hB2:=choose_spec (z0P aM 2)
  obtain⟨v3I,v0Y⟩:=(isCompact_Icc.prod isCompact_Icc :
   IsCompact (Icc (-R) R ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn
   y4.continuousOn
  set Mfs:=max v3I 1;have hMfs:0<Mfs:=X3 Qf (QM _ _)
  have VW:Tendsto (fun j => -(∫ s in (-R)..R,∫ t in Q4..1,
   (deriv β (linR s+∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t) *(linSlope+∑ q∈VN (φ j),cSeq (φ j) q *
     (z0Q R q.1*z0S R q.1 s*z0U q.2 t))+E s t)*z2y R p s t))
   atTop (𝓝 (-(∫ s in (-R)..R,∫ t in Q4..1,F s t*z2y R p s t))):=by
   refine Tendsto.neg (Metric.tendsto_atTop.mpr fun ε hε => ?_)
   set C1:=(B2*Mfs+B1)*v5*(2*R);have hC1:0<C1:=by have:=hB1.1;have:=hB2.1;dsimp[C1];positivity
   obtain⟨J,hJ⟩:=ZR (ε / (2*C1)) (div_pos hε (by positivity))
   refine⟨J,fun j hj => ?_⟩
   set δ0 := ε / (2*C1)
   let Fj:ℝ→ℝ→ℝ:=fun s t=>
    deriv β (linR s+∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t) *(linSlope+∑ q∈VN (φ j),cSeq (φ j) q *
      (z0Q R q.1*z0S R q.1 s*z0U q.2 t))+E s t
   have v3s:Q0 (uncurry Fj):=by
    have h1:Q0 (uncurry (fun s t=>
     linR s+∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t)):=
     ((by dsimp[linR];fun_prop:Q0 linR).comp continuous_fst).add
      (continuous_finsetSum (VN (φ j)) fun q _=>Qj.mul
       (((z2u R q.1).continuous.comp continuous_fst).mul
        ((z2t q.2).continuous.comp continuous_snd)))
    have h2:Q0 (uncurry (fun s t=>
     linSlope+∑ q∈VN (φ j),cSeq (φ j) q *(z0Q R q.1*z0S R q.1 s*z0U q.2 t))):=
     Qj.add (continuous_finsetSum (VN (φ j)) fun q _=>Qj.mul
      ((Qj.mul ((z2v R q.1).continuous.comp continuous_fst)).mul
       ((z2t q.2).continuous.comp continuous_snd)))
    exact (((vr.continuous_deriv (by simp)).comp h1).mul h2).add hEc.continuous
   have yo:Q0 (uncurry (z2y R p)):=((z2u R p.1).continuous.comp continuous_fst).mul
     ((z2t p.2).continuous.comp continuous_snd)
   rw[dist_eq,←QC ((Xi (v3s.mul yo) 0 1).intervalIntegrable _ _) ((Xi
     (yY.mul yo) 0 1).intervalIntegrable _ _)]
   have J6:∀ s,(∫ t in Q4..1,Fj s t*z2y R p s t) -
    (∫ t in Q4..1,F s t*z2y R p s t) =
    ∫ t in Q4..1,(Fj s t-F s t)*z2y R p s t:=fun s=>by
    have i1:Q2 (fun t=>Fj s t*z2y R p s t) Qu 0 1:=((v3s.mul yo).comp Qo).intervalIntegrable 0 1
    have i2:Q2 (fun t=>F s t*z2y R p s t) Qu 0 1:=((yY.mul yo).comp Qo).intervalIntegrable 0 1
    rw[←QC i1 i2]
    exact QA fun t _=>by ring
   rw[QA fun s _=>J6 s]
   have yH:∀ s∈Icc (-R) R,∀ t∈Icc (0:ℝ) 1,
    |(Fj s t-F s t)*z2y R p s t| ≤ (B2*Mfs+B1)*v5*δ0:=fun s hs t ht=>by
    have Vd:=hJ j hj s t;set fj:=linR s+∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t
    set fsj:=linSlope+∑ q∈VN (φ j),cSeq (φ j) q *(z0Q R q.1*z0S R q.1 s*z0U q.2 t)
    have hdf : |fj-f s t| ≤ δ0:=by
     have h1:=Vd.1;rw[show (∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t)-U 0 s t =
      fj-f s t by dsimp only [fj,f];ring] at h1;exact h1.le
    have hdfs : |fsj-fs s t| ≤ δ0:=by
     have h2:=Vd.2;rw[show (∑ q∈VN (φ j),cSeq (φ j) q *
      (z0Q R q.1*z0S R q.1 s*z0U q.2 t))-Us 0 s t =
      fsj-fs s t by dsimp only [fsj,fs];ring] at h2;exact h2.le
    have v0y : |deriv β fj-deriv β (f s t)| ≤ B2 * |fj-f s t| := by
     have:=convex_univ.norm_image_sub_le_of_norm_deriv_le (f:=deriv β)
      (fun x _=>((z1i vr).differentiable (by simp)).differentiableAt)
      (fun x _=>by
       rw[Xz,←iteratedDeriv_one (f:=β),←iteratedDeriv_succ]
       exact hB2.2 x) (mem_univ (f s t)) (mem_univ fj)
     simpa[norm_eq_abs] using this
    have v2T : |fs s t| ≤ Mfs:=X1 (by simpa[norm_eq_abs] using v0Y (s,t) ⟨hs,ht⟩) (QL _ _)
    have ZP : |deriv β fj| ≤ B1:=by rw[←iteratedDeriv_one];exact hB1.2 fj
    have v3u : |Fj s t-F s t| ≤ (B2*Mfs+B1)*δ0:=by
     have V2:Fj s t-F s t =deriv β fj*(fsj-fs s t)+(deriv β fj-deriv β (f s t))*fs s t:=by
      dsimp[Fj,F];ring
     rw[V2]
     calc |deriv β fj*(fsj-fs s t)+(deriv β fj-deriv β (f s t))*fs s t|
      ≤ |deriv β fj| * |fsj-fs s t| + |deriv β fj-deriv β (f s t)| * |fs s t| := by
           rw[←abs_mul,←abs_mul];exact abs_add_le _ _
      _≤B1*δ0+(B2*δ0)*Mfs:=QJ
       (mul_le_mul ZP hdfs (Qh _) hB1.1.le)
       (mul_le_mul (X1 v0y (Qb hdf hB2.1.le))
        v2T (Qh _) (QG hB2.1.le (by positivity)))
      _=(B2*Mfs+B1)*δ0:=by ring
    have v1S : |z2y R p s t| ≤ v5:=by
     dsimp[z2y,v5];rw[abs_mul]
     exact mul_le_mul (z16 hR p.1 s).1 (z17 p.2 t)
      (Qh _) (by positivity)
    rw[abs_mul]
    calc |Fj s t-F s t| * |z2y R p s t|
     ≤ ((B2*Mfs+B1)*δ0)*v5:=mul_le_mul v3u v1S (Qh _) (by have:=hB1.1;have:=hB2.1;positivity)
     _=_:=by ring
   have vd : |∫ s in (-R)..R,∫ t in Q4..1,(Fj s t-F s t)*z2y R p s t| ≤ε / 2:=by
    have hdc:=(v3s.sub yY).mul yo
    calc |∫ s in (-R)..R,∫ t in Q4..1,(Fj s t-F s t)*z2y R p s t|
     ≤ ∫ s in (-R)..R,|∫ t in Q4..1,(Fj s t-F s t)*z2y R p s t| :=Qs vp
     _≤∫ _ in (-R)..R,(B2*Mfs+B1)*v5*δ0:=Q9 vp
       ((Xi hdc 0 1).abs.intervalIntegrable _ _)
       Qa fun s hs=>
       X1 (Qs Qd) (X1 (Q9 Qd ((hdc.comp Qo).abs.intervalIntegrable 0 1)
         Qa fun t ht=>yH s hs t ht) (by simp))
     _ = ε / 2:=by
      rw[QD,QR,show R - -R=2*R by ring]
      change 2*R*((B2*Mfs+B1)*v5*(ε / (2*C1))) = ε / 2
      rw[show 2*R*((B2*Mfs+B1)*v5*(ε / (2*C1))) =C1*(ε / (2*C1)) by dsimp only [C1];ring]
      have YO:=hC1.ne';field_simp[YO]
   linarith
  have vT:∀ᶠ j in atTop,z2x R p*cSeq (φ j) p = -(∫ s in (-R)..R,∫ t in Q4..1,
    (deriv β (linR s+∑ q∈VN (φ j),cSeq (φ j) q*z2y R q s t) *(linSlope+∑ q∈VN (φ j),cSeq (φ j) q *
      (z0Q R q.1*z0S R q.1 s*z0U q.2 t))+E s t)*z2y R p s t):=by
   filter_upwards[Xw (max p.1 p.2+1)] with j hj
   have hge:max p.1 p.2+1≤φ j:=X1 hj (hφ.id_le j)
   have Ye:p∈VN (φ j):=mem_product.mpr
    ⟨Xb.mpr ⟨VQ,by have:=QL p.1 p.2;omega⟩,mem_range.mpr (by have:=QM p.1 p.2;omega)⟩
   exact (y9 (φ j)).2.2 p Ye
  exact X9 ((YN p).const_mul _) (VW.congr' (EventuallyEq.symm vT))
 have WQ:∀ p:ℕ × ℕ,1≤p.1 →(∫ s in (-R)..R,∫ t in Q4..1,U 0 s t*z2y R p s t)=c p ∧
  (∫ s in (-R)..R,∫ t in Q4..1,U 2 s t*z2y R p s t) = -((z0T p.2)^2)*c p:=fun p VQ=>by
  have Wc:∀(b:ℕ) (val:ℝ),(∀ q:ℕ × ℕ,(∫ s in (-R)..R,∫ t in Q4..1,termU b q s t*z2y R p s t) =
    if q=p then val else 0) →
   (∫ s in (-R)..R,∫ t in Q4..1,U b s t*z2y R p s t)=val:=
   fun b val J8=>by
   have yo:Q0 (uncurry (z2y R p)):=((z2u R p.1).continuous.comp continuous_fst).mul
     ((z2t p.2).continuous.comp continuous_snd)
   have VY:Tendsto (fun S:Finset (ℕ × ℕ)=>
    ∫ s in (-R)..R,∫ t in Q4..1,(∑ q∈S,termU b q s t)*z2y R p s t)
    atTop (𝓝 (∫ s in (-R)..R,∫ t in Q4..1,U b s t*z2y R p s t)):=by
    rw[Metric.tendsto_nhds];intro ε hε
    set δ := ε / (2*(2*R*v5));have hδ:0<δ:=by dsimp[δ];positivity
    have hhs:=(vf b).1.hasSum;obtain⟨S₀,v4S⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hhs δ hδ)
    refine eventually_atTop.mpr ⟨S₀,fun S hS => ?_⟩
    have yH:∀ s t,|((∑ q∈S,termU b q s t)-U b s t)*z2y R p s t| ≤v5*δ:=fun s t=>by
     have ht:Summable (fun q=>termU b q s t):=(vf b).1.of_norm_bounded fun q=>(ve b q s t).1
     have h1 : |(∑ q∈S,termU b q s t)-U b s t| ≤ δ:=by
      have Wk:∀ W:Finset (ℕ × ℕ),S⊆W →
       |(∑ q∈S,termU b q s t)-∑ q∈W,termU b q s t| ≤ δ:=fun W hSW=>by
       rw[abs_sub_comm,←Finset.sum_sdiff hSW,add_sub_cancel_right]
       refine X1 (Finset.abs_sum_le_sum_abs (fun q=>termU b q s t) (W \ S)) ?_
       have hm:∑ q∈W \ S,|termU b q s t| ≤ ∑ q∈W \ S,majU b q:=
        Qv fun q _=>by simpa[norm_eq_abs] using (ve b q s t).1
       have hts:∑ q∈W,majU b q≤∑' q,majU b q:=
        (vf b).1.sum_le_tsum W fun q _=>QG Zy.le (QG (Qh _) (QI (z0X _) b))
       rw[←Finset.sum_sdiff hSW] at hts
       have Vd:=v4S S hS
       rw[dist_eq,abs_of_nonpos (sub_nonpos.mpr
        ((vf b).1.sum_le_tsum S fun q _=>QG Zy.le (QG (Qh _) (QI (z0X _) b))))] at Vd
       linarith
      exact le_of_tendsto ((X8.sub ht.hasSum).abs) (eventually_atTop.mpr ⟨S,Wk⟩)
     have hΦb : |z2y R p s t| ≤ v5:=by
      dsimp[z2y,v5];rw[abs_mul]
      exact mul_le_mul (z16 hR p.1 s).1 (z17 p.2 t)
       (Qh _) (by positivity)
     rw[abs_mul,mul_comm];exact mul_le_mul hΦb h1 (Qh _) Zy.le
    have hSc:Q0 (uncurry (fun s t=>∑ q∈S,termU b q s t)):=continuous_finsetSum S fun q _=>(Qj.mul
      ((z2u R q.1).continuous.comp continuous_fst)).mul
      (((z2t q.2).continuous_iteratedDeriv b QX).comp continuous_snd)
    have hdc:=(hSc.sub (Yp b)).mul yo
    have heq_d:(∫ s in (-R)..R,∫ t in Q4..1,(∑ q∈S,termU b q s t)*z2y R p s t) -
     (∫ s in (-R)..R,∫ t in Q4..1,U b s t*z2y R p s t) =
     ∫ s in (-R)..R,∫ t in Q4..1,((∑ q∈S,termU b q s t)-U b s t)*z2y R p s t:=by
     rw[←QC ((Xi (hSc.mul yo) 0 1).intervalIntegrable _ _) ((Xi
       ((Yp b).mul yo) 0 1).intervalIntegrable _ _)]
     refine QA fun s _ => ?_
     have i1:Q2
      (fun t=>(∑ q∈S,termU b q s t)*z2y R p s t) Qu 0 1:=
      ((hSc.mul yo).comp Qo).intervalIntegrable 0 1
     have i2:Q2 (fun t=>U b s t*z2y R p s t) Qu 0 1:=
      (((Yp b).mul yo).comp Qo).intervalIntegrable 0 1
     rw[←QC i1 i2]
     exact QA fun t _=>by ring
    rw[dist_eq,heq_d]
    have vd : |∫ s in (-R)..R,∫ t in Q4..1,((∑ q∈S,termU b q s t)-U b s t)*z2y R p s t| ≤ ε / 2:=by
     calc _≤∫ s in (-R)..R,|∫ t in Q4..1,((∑ q∈S,termU b q s t)-U b s t)*z2y R p s t| :=Qs vp
      _≤∫ _ in (-R)..R,v5*δ:=Q9 vp
        ((Xi hdc 0 1).abs.intervalIntegrable _ _)
        Qa fun s _=>
        X1 (Qs Qd) (X1 (Q9 Qd ((hdc.comp Qo).abs.intervalIntegrable 0 1)
          Qa fun t _=>yH s t) (by simp))
      _ = ε / 2:=by
       rw[QD,QR]
       dsimp[δ];have:=Zy.ne';have:=hR.ne';field_simp;ring_nf
    linarith
   have vT:∀ᶠ S:Finset (ℕ × ℕ) in atTop,
    (∫ s in (-R)..R,∫ t in Q4..1,(∑ q∈S,termU b q s t)*z2y R p s t)=val:=by
    filter_upwards[Xw ({p}:Finset (ℕ × ℕ))] with S hS
    have V3:∀ q,Q0 (uncurry (fun s t=>termU b q s t*z2y R p s t)):=
     fun q=>((Qj.mul ((z2u R q.1).continuous.comp continuous_fst)).mul
      (((z2t q.2).continuous_iteratedDeriv b QX).comp continuous_snd)).mul yo
    simp_rw[sum_mul]
    have hs:∀ s,(∫ t in Q4..1,∑ q∈S,termU b q s t*z2y R p s t) =
     ∑ q∈S,∫ t in Q4..1,termU b q s t*z2y R p s t:=fun s=>
     Xd fun q _=>((V3 q).comp Qo).intervalIntegrable 0 1
    simp_rw[hs]
    rw[Xd fun q _=>
     (Xi (V3 q) 0 1).intervalIntegrable _ _,
     Q8 rfl fun q _=>J8 q]
    simp[Finset.singleton_subset_iff.mp hS]
   exact X9 VY (X8.congr' (EventuallyEq.symm vT))
  have v0L:∀(w:ℝ) (q:ℕ × ℕ),1≤q.1 →(∫ s in (-R)..R,∫ t in Q4..1,
    (w*z0R R q.1 s*z0U q.2 t)*z2y R p s t) =
    if q=p then w else 0:=fun w q hq1=>by
   have V2:∀ s t,(w*z0R R q.1 s*z0U q.2 t)*z2y R p s t =
    (w*(z0R R q.1 s*z0R R p.1 s))*(z0U q.2 t*z0U p.2 t):=
    fun _ _=>by dsimp[z2y];ring
   simp_rw[V2,Qz,z1c,intervalIntegral.integral_mul_const,Qz,z19 hR hq1 VQ]
   rcases q with ⟨q1,q2⟩;rcases p with ⟨p1,p2⟩
   by_cases e1:q1=p1 <;> by_cases e2:q2=p2 <;> simp[e1,e2]
  refine⟨Wc 0 (c p) fun q => ?_,Wc 2 (-((z0T p.2)^2)*c p) fun q => ?_⟩
  · by_cases hq0:q.1=0
    · have Yb:q≠p:=fun h=>by rw[h] at hq0;omega
      have YO:c q=0:=by rw[show q=(0,q.2) from Prod.ext hq0 rfl];exact yG q.2
      simp[termU,YO,Yb]
    · have Z1:=v0L (c q) q (by omega)
      simp only [termU,iteratedDeriv_zero];rw[Z1]
      split_ifs with heq
      · rw[heq]
      · rfl
  · by_cases hq0:q.1=0
    · have Yb:q≠p:=fun h=>by rw[h] at hq0;omega
      have YO:c q=0:=by rw[show q=(0,q.2) from Prod.ext hq0 rfl];exact yG q.2
      simp[termU,YO,Yb]
    · have V2:∀ s t,termU 2 q s t =(-((z0T q.2)^2)*c q)*z0R R q.1 s*z0U q.2 t:=fun s t=>by
       dsimp[termU];rw[z2s];ring
      simp_rw[V2]
      have:=v0L (-((z0T q.2)^2)*c q) q (by omega)
      rw[this];split_ifs with heq
      · rw[heq]
      · rfl
 let W:ℝ→ℝ→ℝ:=fun s t=>Us 0 s t-Us 0 (-R) t-∫ σ in (-R)..s,G σ t
 have KQ:∀ s∈Icc (-R) R,∀ t:ℝ,W s t=0:=z2T hR (Yp 0) (Yp 2) (WO 0) yY Ka
   (fun s t=>by dsimp only [U,termU];congr 1;ext q;simp[z2r,z11])
   (fun s t=>by dsimp only [Us,termUs];congr 1;ext q;simp[z11])
   (fun s t=>by
    have hus0:Us 0 s (t+1)=Us 0 s t:=by
     dsimp only [Us,termUs];congr 1;ext q;simp[z11]
    simp only [F,f,fs,Ka,hus0,Js])
   (Y3 0) Jr VX WQ
 have vM:∀ s∈Icc (-R) R,∀ t,HasDerivWithinAt (fun x=>fs x t) (G s t) (Icc (-R) R) s:=fun s hs t=>by
  have Zg:=z2U (R:=R) ZF (linSlope+Us 0 (-R) t) s t
  exact Zg.congr (fun x hx=>by have:=KQ x hx t;dsimp[W,fs] at this ⊢;linarith)
   (by have:=KQ s hs t;dsimp[W,fs] at this ⊢;linarith)
 have vw:∀ s t,Q3 (fun x=>f x t) (fs s t) s:=fun s t=>by
  have hl:Q3 linR linSlope s:=by
   dsimp[linR,linSlope]
   exact (((Qn s).const_mul _).const_add _).congr_deriv (by ring)
  exact hl.add (Y3 0 s t)
 have vD:∀ s t,Q3 (fun y=>f s y) (U 1 s t) t:=fun s t=>(Yq 0 s t).const_add (linR s)
 have v0R:∀ t,f (-R) t=aM:=fun t=>by
  dsimp[f,linR];rw[(Jr t).1];have:=hR.ne';field_simp;ring_nf
 have v0Q:∀ t,f R t=aP:=fun t=>by
  dsimp[f,linR];rw[(Jr t).2];have:=hR.ne';field_simp;ring_nf
 have Wq:∀ s t,f s (t+1)=f s t:=fun s t=>by dsimp[f];rw[Ka]
 have Jc:∀ s∈Icc (-R) R,∀ t,f s t≤aM:=by
  let B1:=choose (z0P aM 1);have hB1:=choose_spec (z0P aM 1)
  exact z28 hR ha hB1.1.le yQ
   (fun s _ t=>X1 (QO _) (by simpa[iteratedDeriv_one] using hB1.2 (f s t)))
   ZE.continuousOn (fun s _ t=>vw s t)
   (fun s hs t=>(vM s ⟨hs.1.le,hs.2.le⟩ t).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
   (fun s _ t=>vD s t) (fun s _ t=>Yq 1 s t)
   (fun s _ t=>by dsimp[G,F];ring) Wq v0R v0Q
 have ZW:∀ s∈Icc (-R) R,∀ t,G s t+U 2 s t-exp (f s t)*fs s t=E s t:=fun s hs t=>by
  have hβe:deriv β (f s t)=exp (f s t):=z0O aM (Jc s hs t);dsimp[G,F];rw[hβe];ring
 have Za:Q6 (uncurry f) (Ioo (-R) R ×ˢ univ):=z2V hEc (fun _ _=>rfl)
   (fun s hs t=>by
    dsimp only [G,F];rw[z0O aM (Jc s ⟨hs.1.le,hs.2.le⟩ t),←add_assoc])
   ZE y4 ZF Yp WO vw vD
   (fun s hs t=>(vM s ⟨hs.1.le,hs.2.le⟩ t).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
   Y3 Yq YP
 exact⟨f,⟨Za,ZE.continuousOn,⟨fs,y4.continuousOn,fun s _ t=>(vw s t).hasDerivWithinAt,
   G,ZF.continuousOn,vM,
   U 1,U 2,(Yp 1).continuousOn,(Yp 2).continuousOn,
   fun s _ t=>vD s t,fun s _ t=>Yq 1 s t,ZW⟩,
  Wq,v0R,v0Q⟩,Jc⟩
private lemma z2X {g:ℝ→ℝ→ℝ} (hg:Q5 (uncurry g)) (a b:ℕ) (s t:ℝ) :
 |dp a b g s t| ≤ ‖iteratedFDeriv ℝ (a+b) (uncurry g) (s,t)‖ := by
 have heq:∀(m n:ℕ) (p:ℝ × ℝ),dp m n g p.1 p.2=iteratedFDeriv ℝ (m+n) (uncurry g) p
   (fun i:Fin (m+n)=>if i.1<m then ((1,0):ℝ × ℝ) else (0,1)):=by
  intro m;induction m with
  | zero=>
   intro n;induction n with
   | zero=>intro p;simp[dp,iteratedFDeriv_zero_apply,uncurry]
   | succ n ihn=>
    intro p
    have y7:Q3
     (fun y=>iteratedFDeriv ℝ n (uncurry g) (p.1,y) (fun _:Fin n=>((0,1):ℝ × ℝ)))
     (iteratedFDeriv ℝ (n+1) (uncurry g) p
      (Fin.cons ((0,1):ℝ × ℝ) (fun _:Fin n=>(0,1)))) p.2:=by
     have Vr:HasFDerivAt (iteratedFDeriv ℝ n (uncurry g))
      (fderiv ℝ (iteratedFDeriv ℝ n (uncurry g)) p) p:=
      ((hg.iteratedFDeriv_right (m:=(⊤ : ℕ∞)) (by norm_cast)).differentiable
       (by simp)).differentiableAt.hasFDerivAt
     have hc:=HasFDerivAt.comp_hasDerivAt (l:=iteratedFDeriv ℝ n (uncurry g)) p.2
      Vr ((Xh p.2 p.1).prodMk (Qn p.2))
     let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>ℝ × ℝ) ℝ
      (fun _:Fin n=>((0,1):ℝ × ℝ))
     have h2:=ev.hasFDerivAt.comp_hasDerivAt p.2 hc;refine h2.congr_deriv ?_
     rw[iteratedFDeriv_succ_apply_left];rfl
    have WC:∀(vV yb:ℕ) (hk:vV=yb) (q:ℝ × ℝ) (ZH:Fin vV→ℝ × ℝ) (ZG:Fin yb→ℝ × ℝ),
     (∀ i:Fin vV,ZH i=ZG (finCongr hk i)) →
     iteratedFDeriv ℝ vV (uncurry g) q ZH =iteratedFDeriv ℝ yb (uncurry g) q ZG:=by
     intro vV yb hk;cases hk;intro q ZH ZG hw
     exact congr_arg _ (funext fun i=>hw i)
    have y5:(fun y=>dp 0 n g p.1 y) =fun y=>iteratedFDeriv ℝ n (uncurry g) (p.1,y)
      (fun _:Fin n=>((0,1):ℝ × ℝ)):=funext fun y=>
     (ihn (p.1,y)).trans (WC (0+n) n (Nat.zero_add n) (p.1,y) _ _ fun i=>by simp)
    change deriv (fun y=>dp 0 n g p.1 y) p.2=_
    rw[y5,y7.deriv]
    refine WC (n+1) (0+(n+1)) (Nat.zero_add _).symm p _ _ fun i => ?_
    cases i using Fin.cases <;> simp
  | succ m Z2=>
   intro n p
   let v:Fin (m+n)→ℝ × ℝ:=fun i=>if i.1<m then (1,0) else (0,1)
   have y7:Q3
    (fun x=>iteratedFDeriv ℝ (m+n) (uncurry g) (x,p.2) v)
    (iteratedFDeriv ℝ (m+n+1) (uncurry g) p
     (Fin.cons ((1,0):ℝ × ℝ) v)) p.1:=by
    have Vr:HasFDerivAt (iteratedFDeriv ℝ (m+n) (uncurry g))
     (fderiv ℝ (iteratedFDeriv ℝ (m+n) (uncurry g)) p) p:=
     ((hg.iteratedFDeriv_right (m:=(⊤ : ℕ∞)) (by norm_cast)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
    have hc:=HasFDerivAt.comp_hasDerivAt
     (l:=iteratedFDeriv ℝ (m+n) (uncurry g)) p.1
     Vr ((Qn p.1).prodMk (Xh p.1 p.2))
    let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin (m+n)=>ℝ × ℝ) ℝ v
    exact (ev.hasFDerivAt.comp_hasDerivAt p.1 hc).congr_deriv (by
     rw[iteratedFDeriv_succ_apply_left];rfl)
   have y5:(fun x=>dp m n g x p.2) =fun x=>iteratedFDeriv ℝ (m+n) (uncurry g) (x,p.2) v:=
    funext fun x=>Z2 n (x,p.2)
   change deriv (fun x=>dp m n g x p.2) p.1=_
   rw[y5,y7.deriv]
   have hlen:m+1+n=(m+n)+1:=by omega
   have WD:∀(vV yb:ℕ) (hk:vV=yb) (ZH:Fin vV→ℝ × ℝ) (ZG:Fin yb→ℝ × ℝ),
    (∀ i:Fin vV,ZH i=ZG (finCongr hk i)) →
    iteratedFDeriv ℝ vV (uncurry g) p ZH =iteratedFDeriv ℝ yb (uncurry g) p ZG:=by
    intro vV yb hk;cases hk;intro ZH ZG hw
    exact congr_arg _ (funext fun i=>hw i)
   refine (WD (m+1+n) (m+n+1) hlen _ _ fun i => ?_).symm
   rcases i with ⟨_ | iv',hiv⟩
   · simp[finCongr]
   · have v0B:iv'<m+n:=by omega
     have heq':Fin.cons (α := fun _:Fin (m+n+1)=>ℝ × ℝ) ((1,0):ℝ × ℝ) v
      (Fin.succ ⟨iv',v0B⟩)=v ⟨iv',v0B⟩:=rfl
     have hmk:(⟨iv'+1,Nat.succ_lt_succ v0B⟩:Fin (m+n+1))=Fin.succ ⟨iv',v0B⟩:=rfl
     simp only [finCongr_apply,Fin.cast_mk,hmk,heq',v,Nat.succ_lt_succ_iff]
 rw[heq a b (s,t),←norm_eq_abs]
 refine X1 (ContinuousMultilinearMap.le_opNorm _ _) ?_
 have Zf:(∏ i:Fin (a+b),‖if i.1<a then ((1,0):ℝ × ℝ) else (0,1)‖)=1:=
  Finset.prod_eq_one fun i _=>by split_ifs <;> simp[Prod.norm_def]
 rw[Zf,mul_one]
private lemma z2Y {α : ℝ}(hα : 0 < α) (R:ℝ) (hR:0<R) :
 (∫ s in (-R)..R,exp (-α * |s|))≤2 / α := by
 have hc:Q0 (fun s:ℝ=>exp (-α * |s|)):=by fun_prop
 have J6:(∫ s in (-R)..R,exp (-α * |s|)) =
  (∫ s in (-R)..(0:ℝ),exp (-α * |s|))+(∫ s in (0:ℝ)..R,exp (-α * |s|)):=
  (Qr (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)).symm
 have vi:(∫ s in (0:ℝ)..R,exp (-α * |s|)) ≤ α⁻¹ := by
  have heq:(∫ s in (0:ℝ)..R,exp (-α * |s|)) =∫ s in (0:ℝ)..R,exp (-α * s):=QA fun s hs=>by
    rw[Qy hR.le] at hs;rw[QP hs.1]
  rw[heq]
  have hd:∀ s∈uIcc (0:ℝ) R,Q3 (fun x => -(α⁻¹ * exp (-α * x))) (exp (-α * s)) s:=fun s _=>by
   have h1:Q3 (fun x => α⁻¹ * exp (-α * x)) (-(exp (-α * s))) s:=
    ((((Qn s).const_mul (-α)).exp).const_mul α⁻¹).congr_deriv
     (by have:=hα.ne';field_simp)
   exact h1.neg.congr_deriv (neg_neg _)
  rw[Qq hd
   ((by fun_prop:Q0 _).intervalIntegrable 0 R)]
  simp only [mul_zero,exp_zero,mul_one,sub_neg_eq_add]
  linarith[mul_pos (inv_pos.mpr hα) (QS (-α * R))]
 have Jz:(∫ s in (-R)..(0:ℝ),exp (-α * |s|)) =∫ s in (0:ℝ)..R,exp (-α * |s|):=by
  have y0:=integral_comp_neg (fun s=>exp (-α * |s|))
   (a := -R) (b:=0)
  simpa[abs_neg] using y0
 rw[J6,Jz,div_eq_mul_inv];linarith
private lemma z2Z {α : ℝ}(hα : 0 < α) :
 Integrable (fun s:ℝ=>exp (-α * |s|)) Qu:=by
 have hc:Q0 (fun s:ℝ=>exp (-α * |s|)):=by fun_prop
 refine integrable_of_intervalIntegral_norm_bounded (2 / α) (fun _:ℕ=>hc.integrableOn_Ioc)
  (a:=fun n:ℕ => -((n:ℝ)+1)) (b:=fun n:ℕ=>(n:ℝ)+1)
  (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add X8))
  (tendsto_natCast_atTop_atTop.atTop_add X8)
  (X7 fun n => ?_)
 have Jh : -((n:ℝ)+1)≤(n:ℝ)+1:=by linarith
 have heq:(∫ s in (-((n:ℝ)+1))..((n:ℝ)+1),‖exp (-α * |s|)‖) =
  ∫ s in (-((n:ℝ)+1))..((n:ℝ)+1),exp (-α * |s|):=
  QA fun s _=>by
   rw[Xz,QQ (QS _)]
 rw[heq];exact z2Y hα ((n:ℝ)+1) (by positivity)
private lemma z30 {g g':ℝ→ℝ}(hg':Q0 g') (vh:∀ x,g x-g 0=∫ u in (0:ℝ)..x,g' u) (v1:ℝ) :
 Q3 g (g' v1) v1:=
 ((intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable 0 v1)
  (hg'.stronglyMeasurableAtFilter volume (𝓝 v1)) hg'.continuousAt).const_add
  (g 0)).congr_of_eventuallyEq (X7 fun x=>by linarith[vh x])
private lemma z31 {aM aP vB η:ℝ} {vb:ℝ→ℝ}
 {D:ℕ→ℕ→ℝ→ℝ→ℝ} {yD:ℕ→ℕ→ℝ}
 (Ys:0<vB) (JL:0≤η)
 (vk:∀ s,0≤vb s) (vt:Integrable vb Qu)
 (JJ:exp aM-exp aP=∫ s:ℝ,vb s)
 (yJ:∀ a b,0<yD a b)
 (vy:∀ a b,Q0 (uncurry (D a b)))
 (vP:∀ a b s t,|D a b s t| ≤ yD a b)
 (yR:∀ a b s t,Q3 (fun x=>D a b x t) (D (a+1) b s t) s)
 (Jy:∀ a b s t,Q3 (fun y=>D a b s y) (D a (b+1) s t) t)
 (YS:∀ s t,D 0 0 s (t+1)=D 0 0 s t)
 (yP:∀ s t,D 0 0 s t≤aM)
 (vU:∀ M:ℝ,0<M →(∫ s in (-M)..M,∫ t in Q4..1,(exp (D 0 0 s t)*D 1 0 s t)^2)≤vB ∧
  (∫ s in (-M)..M,∫ t in Q4..1,(D 0 1 s t)^2)≤vB)
 (vC:∀ s:ℝ,(∫ t in Q4..1,D 1 0 s t) =(∫ t in Q4..1,exp (D 0 0 s t))-exp aM-η +
    (∫ σ in Iic s,vb σ)) :
 (∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |D 0 0 s t-aM| < ε) ∧
 (∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |D 0 0 s t-aP| < ε):=by
 let F:ℝ→ℝ→ℝ:=D 0 0;let vq:ℝ→ℝ:=fun s=>∫ t in Q4..1,F s t
 let vK:ℝ→ℝ:=fun s=>∫ t in Q4..1,D 1 0 s t
 have Y5:∀ ε > 0,∃ S>0,∀ s,S ≤ |s| → |vK s| < ε := by
  let q1:ℝ→ℝ:=fun s=>(vK s)^2
  set L1:=2*yD 1 0*yD 2 0+1;have hL1:0<L1:=by have:=(yJ 1 0);have:=(yJ 2 0);dsimp[L1];positivity
  have v4h:∀ v2 vm,|q1 v2-q1 vm| ≤ L1 * |v2-vm| := fun v2 vm=>by
   have hF'd:∀ s,Q3 vK (∫ t in Q4..1,D 2 0 s t) s:=fun s=>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F:=fun x t=>D 1 0 x t) (F':=fun x t=>D 2 0 x t)
     (bound:=fun _=>yD 2 0) (Ioo_mem_nhds (by linarith:s-1<s) (by linarith:s<s+1))
     (X7 fun x=>((vy 1 0).comp Qo).aestronglyMeasurable)
     (((vy 1 0).comp Qo).intervalIntegrable 0 1)
     (((vy 2 0).comp Qo).aestronglyMeasurable)
     (ae_of_all _ fun t _ x _=>by simpa[norm_eq_abs] using vP 2 0 x t)
     intervalIntegrable_const (ae_of_all _ fun t _ x _=>yR 1 0 x t)).2
   have hqd:∀ s,Q3 q1 (2*vK s*∫ t in Q4..1,D 2 0 s t) s:=fun s=>
    ((hF'd s).pow 2).congr_deriv (by ring)
   have:=convex_univ.norm_image_sub_le_of_norm_deriv_le (f:=q1) (C:=L1)
    (fun s _=>(hqd s).differentiableAt)
    (fun s _=>by
     rw[Xz,(hqd s).deriv,abs_mul,abs_mul,QQ two_pos]
     have b1 : |vK s| ≤ yD 1 0:=by
      simpa[norm_eq_abs] using Xf (a:=(0:ℝ)) (b:=1) (f:=fun t=>D 1 0 s t) (C:=yD 1 0)
        fun t _=>by simpa[norm_eq_abs] using vP 1 0 s t
     have b2 : |∫ t in Q4..1,D 2 0 s t| ≤ yD 2 0:=by
      simpa[norm_eq_abs] using Xf (a:=(0:ℝ)) (b:=1) (f:=fun t=>D 2 0 s t) (C:=yD 2 0)
        fun t _=>by simpa[norm_eq_abs] using vP 2 0 s t
     have hm:2 * |vK s| * |∫ t in Q4..1,D 2 0 s t| ≤ 2*yD 1 0*yD 2 0:=by
      rw[mul_assoc,mul_assoc (2:ℝ)];exact Qb (mul_le_mul b1 b2 (Qh _) (yJ 1 0).le) Qe
     dsimp[L1];linarith) (mem_univ vm) (mem_univ v2)
   simpa[norm_eq_abs] using this
  set B1:=exp (2*yD 0 0)*vB
  have Yl:∀ M:ℝ,0<M→(∫ s in (-M)..M,q1 s)≤B1:=fun M hM=>by
   have hF'c:Q0 vK:=Xi (vy 1 0) 0 1
   have v1r:Q0 (uncurry
    (fun s t=>(exp (F s t)*D 1 0 s t)^2)):=
    (Qi 2).comp (((Xm.comp (vy 0 0)).mul (vy 1 0)))
   calc (∫ s in (-M)..M,q1 s)
    ≤ ∫ s in (-M)..M,exp (2*yD 0 0) *(∫ t in Q4..1,(exp (F s t)*D 1 0 s t)^2):=Q9 (by linarith)
          ((hF'c.pow 2).intervalIntegrable _ _)
          (((Xi
           v1r 0 1).intervalIntegrable _ _).const_mul _) fun s _=>by
           have hcs:(vK s)^2≤∫ t in Q4..1,(D 1 0 s t)^2:=by
            have hc:Q0 (fun t=>D 1 0 s t):=(vy 1 0).comp Qo
            have h1 : |vK s| ≤ ∫ t in Q4..1,|D 1 0 s t| :=Qs Qd;have h2:=X1 h1 (z2b hc)
            simpa[sq_abs] using X1 (X4 (Qh _) h2 2) (sq_sqrt (Qt Qd fun _ _=>Qg _)).le
           refine X1 hcs ?_
           rw[←Qz]
           exact Q9 Qd ((((Qi 2).comp (vy 1 0)).comp Qo).intervalIntegrable 0 1)
            ((v1r.comp Qo).intervalIntegrable
             0 1 |>.const_mul _) fun t _=>by
             rw[mul_pow,←mul_assoc]
             refine QZ (Qg _) ?_
             rw[←exp_nat_mul,←exp_add]
             exact one_le_exp (by push_cast;linarith[(abs_le.mp (vP 0 0 s t)).1])
    _=exp (2*yD 0 0) *(∫ s in (-M)..M,∫ t in Q4..1,(exp (F s t)*D 1 0 s t)^2):=Qz _ _
    _≤B1:=Qb (vU M hM).1 (QS _).le
  intro ε hε
  obtain⟨S,hS,hq⟩:=z2k hL1 (by dsimp[B1];positivity)
   (fun s=>Qg _) v4h Yl (ε ^ 2) (QK hε)
  exact⟨S,hS,fun s hs=>by
   have:=sqrt_lt_sqrt (Qg _) (hq s hs)
   rwa [sqrt_sq_eq_abs,sqrt_sq hε.le] at this⟩
 have JQ:∀ ε > 0,∃ S>0,∀ s,S ≤ |s| → ∀ t,|F s t-vq s| < ε := by
  let q2:ℝ→ℝ:=fun s=>∫ t in Q4..1,(D 0 1 s t)^2
  set L2:=2*yD 0 1*yD 1 1+1;have hL2:0<L2:=by have:=(yJ 0 1);have:=(yJ 1 1);dsimp[L2];positivity
  have v4g:∀ v2 vm,|q2 v2-q2 vm| ≤ L2 * |v2-vm| := fun v2 vm=>by
   have hqd:∀ s,Q3 q2 (∫ t in Q4..1,2*D 0 1 s t*D 1 1 s t) s:=fun s=>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
     (F:=fun x t=>(D 0 1 x t)^2) (F':=fun x t=>2*D 0 1 x t*D 1 1 x t)
     (bound:=fun _=>2*yD 0 1*yD 1 1)
     (Ioo_mem_nhds (by linarith:s-1<s) (by linarith:s<s+1))
     (X7 fun x=>(((Qi 2).comp (vy 0 1)).comp Qo).aestronglyMeasurable)
     ((((Qi 2).comp (vy 0 1)).comp Qo).intervalIntegrable 0 1)
     (((Qj.mul (vy 0 1)).mul (vy 1 1)).comp Qo).aestronglyMeasurable
     (ae_of_all _ fun t _ x _=>by
      rw[Xz,abs_mul,abs_mul,QQ two_pos,mul_assoc,mul_assoc]
      exact Qb (mul_le_mul (vP 0 1 x t) (vP 1 1 x t) (Qh _) (yJ 0 1).le) Qe)
     intervalIntegrable_const
     (ae_of_all _ fun t _ x _=>((yR 0 1 x t).pow 2).congr_deriv (by ring))).2
   have:=convex_univ.norm_image_sub_le_of_norm_deriv_le (f:=q2) (C:=L2)
    (fun s _=>(hqd s).differentiableAt)
    (fun s _=>by
     rw[Xz,(hqd s).deriv]
     have hb : |∫ t in Q4..1,2*D 0 1 s t*D 1 1 s t| ≤ 2*yD 0 1*yD 1 1:=by
      simpa[norm_eq_abs] using Xf (a:=(0:ℝ)) (b:=1)
        (f:=fun t=>2*D 0 1 s t*D 1 1 s t) (C:=2*yD 0 1*yD 1 1)
        fun t _=>by
         rw[Xz,abs_mul,abs_mul,QQ two_pos,mul_assoc,mul_assoc]
         exact Qb (mul_le_mul (vP 0 1 s t) (vP 1 1 s t) (Qh _) (yJ 0 1).le) Qe
     dsimp[L2];linarith) (mem_univ vm) (mem_univ v2)
   simpa[norm_eq_abs] using this
  intro ε hε
  obtain⟨S,hS,hq⟩:=z2k hL2 Ys.le (fun s=>Qt Qd fun _ _=>Qg _)
   v4g (fun M hM=>(vU M hM).2) (ε ^ 2) (QK hε)
  refine⟨S,hS,fun s hs t => ?_⟩
  set v4:=t - ↑⌊t⌋
  have hFt:F s v4=F s t:=by
   simpa[v4,sub_eq_add_neg] using (show Periodic (F s) 1 from YS s).int_mul (-(⌊t⌋)) t
  rw[←hFt]
  have vv:v4∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
  have Yt:Q0 (F s):=(vy 0 0).comp Qo;have WZ:Q0 (D 0 1 s):=(vy 0 1).comp Qo
  obtain⟨y₁,Km,hmin⟩:=isCompact_Icc.exists_isMinOn ⟨0,le_rfl,Qd⟩ Yt.continuousOn
  obtain⟨y₂,Kl,Jl⟩:=isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,Qd⟩ Yt.continuousOn
  have h1:F s y₁≤vq s:=by
   have hm:=Q9 Qd intervalIntegrable_const
    (Yt.intervalIntegrable 0 1) fun y hy=>hmin hy
   rw[QD,QR,sub_zero,one_mul] at hm;exact hm
  have h2:vq s≤F s y₂:=by
   have hm:=Q9 Qd (Yt.intervalIntegrable 0 1)
    Qa fun y hy=>Jl hy
   rw[QD,QR,sub_zero,one_mul] at hm;exact hm
  obtain⟨vs,yp,hy₀_eq⟩:∃ vs∈Icc (0:ℝ) 1,F s vs=vq s:=by
   rcases le_total y₁ y₂ with vd | vd
   · obtain⟨vs,hy,he⟩:=intermediate_value_Icc vd
      (Yt.continuousOn.mono (Icc_subset_Icc Km.1 Kl.2)) ⟨h1,h2⟩
     exact⟨vs,⟨X1 Km.1 hy.1,X1 hy.2 Kl.2⟩,he⟩
   · obtain⟨vs,hy,he⟩:=intermediate_value_Icc' vd
      (Yt.continuousOn.mono (Icc_subset_Icc Kl.1 Km.2)) ⟨h1,h2⟩
     exact⟨vs,⟨X1 Kl.1 hy.1,X1 hy.2 Km.2⟩,he⟩
  have vh:F s v4-vq s=∫ y in vs..v4,D 0 1 s y:=by
   rw[←hy₀_eq]
   exact (Qq (fun y _=>Jy 0 0 s y) (WZ.intervalIntegrable vs v4)).symm
  have v2B : |F s v4-vq s| ≤ ∫ y in Q4..1,|D 0 1 s y| := by
   have v0:∀ p q,0≤p→p≤q→q≤1 →
    (∫ y in p..q,|D 0 1 s y|)≤∫ y in Q4..1,|D 0 1 s y| := fun p q hp hpq hq=>by
    have hi:∀ u v,Q2 (fun y => |D 0 1 s y|) Qu u v:=fun u v=>WZ.abs.intervalIntegrable u v
    linarith[Qr (hi 0 p) (hi p 1),Qr (hi p q) (hi q 1),
     intervalIntegral.integral_nonneg (μ:=Qu) hp fun y _=>Qh (D 0 1 s y),
     intervalIntegral.integral_nonneg (μ:=Qu) (by linarith:q≤1)
      fun y _=>Qh (D 0 1 s y)]
   rw[vh]
   rcases le_total vs v4 with vd | vd
   · exact X1 (Qs vd)
      (v0 vs v4 yp.1 vd vv.2)
   · rw[integral_symm,abs_neg]
     exact X1 (Qs vd) (v0 v4 vs vv.1 vd yp.2)
  have v27 : √(q2 s) < ε := by
   simpa[sqrt_sq hε.le] using sqrt_lt_sqrt (Qt Qd fun _ _=>Qg _) (hq s hs)
  exact X2 (X1 v2B (z2b WZ)) v27
 have Yr:∀ ε > 0,∃ S>0,∀ s,S ≤ |s| →
  |(∫ t in Q4..1,exp (F s t))-exp (vq s)| < ε := fun ε hε => by
  obtain⟨S,hS,ho⟩:=JQ (ε / (2*exp aM)) (by positivity)
  refine⟨S,hS,fun s hs => ?_⟩
  have v01:vq s≤aM:=by
   have hm:=Q9 Qd
    (((vy 0 0).comp Qo).intervalIntegrable 0 1)
    Qa fun t _=>yP s t
   rw[QD,QR,sub_zero,one_mul] at hm;exact hm
  have heq:(∫ t in Q4..1,exp (F s t))-exp (vq s) =∫ t in Q4..1,(exp (F s t)-exp (vq s)):=by
   have ie:Q2 (fun t=>exp (F s t)) Qu 0 1:=(Xm.comp ((vy 0 0).comp
     Qo)).intervalIntegrable 0 1
   rw[QC ie Qa,QD,sub_zero,one_smul]
  rw[heq]
  have hnb:=Xf (a:=(0:ℝ)) (b:=1)
   (f:=fun t=>exp (F s t)-exp (vq s)) (C := ε / 2) fun t _=>by
    have Yf:=(convex_Iic aM).norm_image_sub_le_of_norm_deriv_le (f:=exp)
     (fun _ _=>Xl)
     (fun x hx=>by
      rw[Real.deriv_exp,norm_eq_abs,QQ (QS x)]
      exact Xe.mpr hx) v01 (yP s t)
    calc ‖exp (F s t)-exp (vq s)‖
     ≤ exp aM*(ε / (2*exp aM)):=X1 Yf
          (Qb (by simpa[norm_eq_abs] using (ho s hs t).le)
           (QS aM).le)
     _ = ε / 2:=by have:=(QS aM).ne';field_simp
  have : |∫ t in Q4..1,(exp (F s t)-exp (vq s))| ≤ ε / 2:=by
   simpa[norm_eq_abs] using hnb
  linarith
 have v3z:Tendsto (fun s:ℝ=>∫ σ in Iic s,vb σ) atBot (𝓝 0):=by
  have ZY:Tendsto (fun n:ℕ=>∫ σ in Iic (-(n:ℝ)),vb σ) atTop (𝓝 0):=by
   simp_rw[←MeasureTheory.integral_indicator measurableSet_Iic]
   simpa using tendsto_integral_of_dominated_convergence vb
    (fun _=>vt.aestronglyMeasurable.indicator measurableSet_Iic) vt
    (fun n=>ae_of_all _ fun σ=>by
     by_cases hm:σ∈Iic (-(n:ℝ))
     · simp[indicator_of_mem hm,norm_eq_abs,QP (vk σ)]
     · simp[indicator_of_notMem hm,vk σ])
    (ae_of_all _ fun σ=>(X8 (x:=(0:ℝ))).congr' (by
     filter_upwards[Filter.eventually_gt_atTop (Nat.floor |σ|)] with n hn
     have yc : -(n:ℝ)<σ:=by
      have : |σ| < (n:ℝ):=X3 (Xu |σ|)
       (by exact_mod_cast hn)
      linarith[QN σ]
     exact (indicator_of_notMem (show σ∉Iic (-(n:ℝ)) from not_le.mpr yc) vb).symm))
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_atBot.mpr ?_
  obtain⟨N,hN⟩:=Metric.tendsto_atTop.mp ZY ε hε
  refine⟨-(N:ℝ),fun s hs => ?_⟩
  have Jh:0≤∫ σ in Iic s,vb σ:=setIntegral_nonneg
   measurableSet_Iic fun σ _=>vk σ
  have vd:(∫ σ in Iic s,vb σ)≤∫ σ in Iic (-(N:ℝ)),vb σ:=
   MeasureTheory.setIntegral_mono_set vt.integrableOn (ae_of_all _ vk) (X7 fun σ hσ=>X1 hσ hs)
  have yc:=hN N le_rfl;rw[dist_eq,sub_zero,QP (X1 Jh vd)] at yc
  rw[dist_eq,sub_zero,QP Jh];linarith
 have v3y:Tendsto (fun s:ℝ=>∫ σ in Iic s,vb σ) atTop
  (𝓝 (exp aM-exp aP)):=by
  rw[JJ]
  have ZY:Tendsto (fun n:ℕ=>∫ σ in Iic (n:ℝ),vb σ) atTop
   (𝓝 (∫ σ:ℝ,vb σ)):=by
   simp_rw[←MeasureTheory.integral_indicator measurableSet_Iic]
   exact tendsto_integral_of_dominated_convergence vb
    (fun _=>vt.aestronglyMeasurable.indicator measurableSet_Iic) vt
    (fun n=>ae_of_all _ fun σ=>by
     by_cases hm:σ∈Iic (n:ℝ)
     · simp[indicator_of_mem hm,norm_eq_abs,QP (vk σ)]
     · simp[indicator_of_notMem hm,vk σ])
    (ae_of_all _ fun σ=>(X8 (x:=vb σ)).congr' (by
     filter_upwards[Filter.eventually_gt_atTop (Nat.floor |σ|)] with n hn
     have vd:σ≤(n:ℝ):=X1 (QO σ)
      (X1 (Xu |σ|).le (by exact_mod_cast hn))
     exact (indicator_of_mem (show σ∈Iic (n:ℝ) from vd) vb).symm))
  rw[Metric.tendsto_atTop];intro ε hε
  obtain⟨N,hN⟩:=Metric.tendsto_atTop.mp ZY ε hε
  refine⟨(N:ℝ),fun s hs => ?_⟩
  have h1:(∫ σ in Iic (N:ℝ),vb σ)≤∫ σ in Iic s,vb σ:=
   MeasureTheory.setIntegral_mono_set vt.integrableOn (ae_of_all _ vk) (X7 fun σ hσ=>X1 hσ hs)
  have h2:(∫ σ in Iic s,vb σ)≤∫ σ:ℝ,vb σ:=MeasureTheory.setIntegral_le_integral vt (ae_of_all _ vk)
  have yc:=hN N le_rfl;rw[dist_eq,abs_of_nonpos (sub_nonpos.mpr (X1 h1 h2))] at yc
  rw[dist_eq,abs_of_nonpos (sub_nonpos.mpr h2)];linarith
 have JU:Tendsto (fun s:ℝ=>exp (vq s)) atBot (𝓝 (exp aM+η)):=by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_atBot.mpr ?_
  obtain⟨S1,_,h1⟩:=Y5 (ε / 3) (by positivity)
  obtain⟨S2,_,h2⟩:=Yr (ε / 3) (by positivity)
  obtain⟨S3,h3⟩:=eventually_atBot.mp (Metric.tendsto_nhds.mp v3z (ε / 3) (by positivity))
  refine⟨min (-S1) (min (-S2) S3),fun s hs => ?_⟩
  have hs1:S1 ≤ |s| := X1 (by linarith[min_le_left (-S1) (min (-S2) S3)]) (QN s)
  have Vo:S2 ≤ |s| := X1
   (by linarith[X1 (min_le_right (-S1) (min (-S2) S3)) (min_le_left (-S2) S3)])
   (QN s)
  have hs3:s≤S3:=X1 hs (X1 (min_le_right _ _) (min_le_right _ _))
  have b1:=h1 s hs1;have b2:=h2 s Vo
  have b3 : |∫ σ in Iic s,vb σ| < ε / 3:=by have h3s:=h3 s hs3;rwa [dist_eq,sub_zero] at h3s
  have hfl:=vC s;rw[dist_eq]
  have V2:exp (vq s)-(exp aM+η) =vK s-((∫ t in Q4..1,exp (F s t))-exp (vq s)) -
    (∫ σ in Iic s,vb σ):=by linarith
  rw[V2]
  calc _ ≤ |vK s-((∫ t in Q4..1,exp (F s t))-exp (vq s))| +
        |∫ σ in Iic s,vb σ| := abs_sub _ _
   _ ≤ |vK s| + |(∫ t in Q4..1,exp (F s t))-exp (vq s)| +
    |∫ σ in Iic s,vb σ| := QJ (abs_sub _ _) le_rfl
   _ < ε := by linarith
 have Z4:η=0:=by
  have vd:exp aM+η≤exp aM:=le_of_tendsto JU (X7
   fun s=>Xe.mpr (by
    have hm:=Q9 Qd
     (((vy 0 0).comp Qo).intervalIntegrable 0 1)
     Qa fun t _=>yP s t
    rw[QD,QR,sub_zero,one_mul] at hm;exact hm))
  linarith[JL]
 rw[Z4,add_zero] at JU
 have Wr:Tendsto (fun s:ℝ=>exp (vq s)) atTop (𝓝 (exp aP)):=by
  rw[Metric.tendsto_atTop];intro ε hε
  obtain⟨S1,_,h1⟩:=Y5 (ε / 3) (by positivity)
  obtain⟨S2,_,h2⟩:=Yr (ε / 3) (by positivity)
  obtain⟨S3,h3⟩:=Metric.tendsto_atTop.mp v3y (ε / 3) (by positivity)
  refine⟨max S1 (max S2 S3),fun s hs => ?_⟩
  have hs1:S1 ≤ |s| := X1 (X1 (QL _ _) hs) (QO s)
  have Vo:S2 ≤ |s| :=X1 (X1 (X1 (QL _ _) (QM _ _)) hs) (QO s)
  have hs3:S3≤s:=X1 (X1 (QM _ _) (QM _ _)) hs;have b1:=h1 s hs1;have b2:=h2 s Vo
  have b3 : |(∫ σ in Iic s,vb σ)-(exp aM-exp aP)| < ε / 3:=by
   have h3s:=h3 s hs3;rwa [dist_eq] at h3s
  have hfl:=vC s;rw[Z4] at hfl
  rw[dist_eq]
  have V2:exp (vq s)-exp aP =vK s-((∫ t in Q4..1,exp (F s t))-exp (vq s)) -
    ((∫ σ in Iic s,vb σ)-(exp aM-exp aP)):=by linarith
  rw[V2]
  calc _ ≤ |vK s| + |(∫ t in Q4..1,exp (F s t))-exp (vq s)| +
        |(∫ σ in Iic s,vb σ)-(exp aM-exp aP)| :=
        X1 (abs_sub _ _) (QJ (abs_sub _ _) le_rfl)
   _ < ε := by linarith
 have Vi:Tendsto vq atBot (𝓝 aM):=by
  have h:=(continuousAt_log (QS aM).ne').tendsto.comp JU
  rw[log_exp] at h;exact h.congr fun s=>log_exp (vq s)
 have Vh:Tendsto vq atTop (𝓝 aP):=by
  have h:=(continuousAt_log (QS aP).ne').tendsto.comp Wr
  rw[log_exp] at h;exact h.congr fun s=>log_exp (vq s)
 refine⟨fun ε hε => ?_,fun ε hε => ?_⟩
 · obtain⟨S1,h1⟩:=eventually_atBot.mp (Metric.tendsto_nhds.mp Vi (ε / 2) (QY hε))
   obtain⟨S2,_,h2⟩:=JQ (ε / 2) (QY hε)
   refine⟨max (-S1) S2,fun s t hs => ?_⟩
   have b1 : |vq s-aM| < ε / 2:=by
    have h1s:=h1 s (by linarith[QL (-S1) S2]);rwa [dist_eq] at h1s
   have b2:=h2 s (X1 (by linarith[QM (-S1) S2]) (QN s)) t
   calc |F s t-aM| = |(F s t-vq s)+(vq s-aM)| := by ring_nf
    _ ≤ |F s t-vq s| + |vq s-aM| := abs_add_le _ _
    _ < ε := by linarith
 · obtain⟨S1,h1⟩:=Metric.tendsto_atTop.mp Vh (ε / 2) (QY hε)
   obtain⟨S2,_,h2⟩:=JQ (ε / 2) (QY hε)
   refine⟨max S1 S2,fun s t hs => ?_⟩
   have b1 : |vq s-aP| < ε / 2:=by
    have h1s:=h1 s (X1 (QL _ _) hs);rwa [dist_eq] at h1s
   have b2:=h2 s (X1 (X1 (QM _ _) hs) (QO s)) t
   calc |F s t-aP| = |(F s t-vq s)+(vq s-aP)| := by ring_nf
    _ ≤ |F s t-vq s| + |vq s-aP| := abs_add_le _ _
    _ < ε := by linarith
private lemma z32 {Ec:ℝ→ℝ→ℝ} {aM aP vB η:ℝ}
 {vb:ℝ→ℝ}(vt:Integrable vb)
 {yD:ℕ→ℕ→ℝ}(yJ:∀ a b,0<yD a b)
 {fn:ℕ→ℝ→ℝ→ℝ} {ηn:ℕ→ℝ} {φ:ℕ→ℕ}
 (hφ:StrictMono φ)
 (ZO:Tendsto (fun j=>ηn (φ j)) atTop (𝓝 η))
 (y5:∀ n:ℕ,z24 Ec aM aP ((n:ℝ)+4) (fn n) ∧∀ s∈Icc (-((n:ℝ)+4)) ((n:ℝ)+4),∀ t,fn n s t≤aM)
 (v1q:∀ n:ℕ,(∫ s in (-((n:ℝ)+4))..((n:ℝ)+4),∫ t in Q4..1,
   (exp (fn n s t)*deriv (fun x=>fn n x t) s)^2)≤vB ∧
  (∫ s in (-((n:ℝ)+4))..((n:ℝ)+4),∫ t in Q4..1,(deriv (fun y=>fn n s y) t)^2)≤vB)
 (v0k:∀ n:ℕ,∀ s∈Ioo (-((n:ℝ)+4)) ((n:ℝ)+4),(∫ t in Q4..1,dp 1 0 (fn n) s t) =
   (∫ t in Q4..1,exp (fn n s t))-exp aM-ηn n +(∫ σ in (-((n:ℝ)+4))..s,vb σ))
 {D:ℕ→ℕ→ℝ→ℝ→ℝ}
 (vu:∀ a b (K:ℝ),0<K→∀ ε > 0,∃ J,∀ j≥J,∀ s∈Icc (-K) K,∀ t,|dp a b (fn (φ j)) s t-D a b s t| < ε)
 (vy:∀ a b,Q0 (uncurry (D a b)))
 (vP:∀ a b s t,|D a b s t| ≤ yD a b)
 (yP:∀ s t,D 0 0 s t≤aM) :
 (∀ M:ℝ,0<M →(∫ s in (-M)..M,∫ t in Q4..1,(exp (D 0 0 s t)*D 1 0 s t)^2)≤vB ∧
  (∫ s in (-M)..M,∫ t in Q4..1,(D 0 1 s t)^2)≤vB) ∧
 (∀ s:ℝ,(∫ t in Q4..1,D 1 0 s t) =(∫ t in Q4..1,exp (D 0 0 s t))-exp aM-η +(∫ σ in Iic s,vb σ)):=by
 let Rn:ℕ→ℝ:=fun n=>(n:ℝ)+4
 let F:ℝ→ℝ→ℝ:=D 0 0;let vq:ℝ→ℝ:=fun s=>∫ t in Q4..1,F s t
 let vK:ℝ→ℝ:=fun s=>∫ t in Q4..1,D 1 0 s t
 have vU:∀ M:ℝ,0<M →(∫ s in (-M)..M,∫ t in Q4..1,(exp (F s t)*D 1 0 s t)^2)≤vB ∧
  (∫ s in (-M)..M,∫ t in Q4..1,(D 0 1 s t)^2)≤vB:=fun M hM=>by
  have v1e:∀(gj:ℕ→ℝ→ℝ→ℝ) (g:ℝ→ℝ→ℝ),Q0 (uncurry g) →(∀ᶠ j in atTop,Q1 (uncurry (gj j))
    (Icc (-M) M ×ˢ Icc (0:ℝ) 1) ∧
    (∫ s in (-M)..M,∫ t in Q4..1,(gj j s t)^2)≤vB) →
   (∀ ε > 0,∃ J,∀ j≥J,∀ s∈Icc (-M) M,∀ t∈Icc (0:ℝ) 1,
    |(gj j s t)^2-(g s t)^2| < ε) →
   (∫ s in (-M)..M,∫ t in Q4..1,(g s t)^2)≤vB:=
   fun gj g vA vT hun=>by
   refine Xk fun ε hε => ?_
   obtain⟨J₁,v4Y⟩:=eventually_atTop.mp vT
   obtain⟨J₂,v4X⟩:=hun (ε / (4*M)) (by positivity)
   let j:=max J₁ J₂;have hj1:=v4Y j (QL _ _);have hj2:=v4X j (QM _ _);have V6:=(Qi 2).comp vA
   have Wa:=(Qi 2).comp_continuousOn hj1.1
   have Jx:(∫ s in (-M)..M,∫ t in Q4..1,(g s t)^2) -
    (∫ s in (-M)..M,∫ t in Q4..1,(gj j s t)^2) ≤ ε / 2:=by
    have hMM : -M≤M:=by linarith
    rw[←QC ((Xi (f:=fun s t=>(g s t)^2) V6 0 1).intervalIntegrable _ _)
     (Q7 hMM (z2d (F:=fun s t=>(gj j s t)^2) Wa))]
    calc (∫ s in (-M)..M,((∫ t in Q4..1,(g s t)^2) -
          (∫ t in Q4..1,(gj j s t)^2)))
     ≤ ∫ _ in (-M)..M,(ε / (4*M)):=Q9 hMM (((Xi
            (f:=fun s t=>(g s t)^2) V6 0 1).intervalIntegrable _ _).sub
            (Q7 hMM (z2d (F:=fun s t=>(gj j s t)^2) Wa)))
           Qa fun s hs=>by
            have i1:Q2 (fun t=>(g s t)^2) Qu 0 1:=(V6.comp Qo).intervalIntegrable 0 1
            have i2:Q2 (fun t=>(gj j s t)^2) Qu 0 1:=Q7 Qd
              (Wa.comp (Ql.prodMk Qm) fun t ht=>⟨hs,ht⟩)
            rw[←QC i1 i2]
            calc (∫ t in Q4..1,((g s t)^2-(gj j s t)^2))
             ≤ ∫ _ in Q4..1,(ε / (4*M)):=Q9 Qd (i1.sub i2)
                   Qa fun t ht=>by
                   linarith[(abs_lt.mp (hj2 s hs t ht)).1]
             _ = ε / (4*M):=by rw[QD,QR,sub_zero,one_mul]
     _ = ε / 2:=by
      rw[QD,QR]
      have:=hM.ne';field_simp;ring_nf
   linarith[hj1.2]
  have Kt:∀ᶠ j in atTop,M<Rn (φ j):=by
   filter_upwards[Xw (⌊M⌋₊)] with j hj
   have h1:(⌊M⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast X1 hj (hφ.id_le j)
   have:=Xu M;dsimp[Rn];linarith
  have Zm:∀(h:ℝ→ℝ) {R:ℝ},M<R →(∀ x∈Icc (-R) R,0≤h x) →Q2 h volume (-R) R →
   (∫ x in (-M)..M,h x)≤∫ x in (-R)..R,h x:=fun h {R} hMR Jh hi=>by
   have hm:∀ p q,-R≤p→p≤q→q≤R→Q2 h Qu p q:=fun p q hp hpq hq=>hi.mono_set (by
     rw[Qy hpq,Qy (by linarith)];exact Icc_subset_Icc hp hq)
   have j1:=Qr
    (hm (-R) (-M) le_rfl (by linarith) (by linarith))
    (hm (-M) R (by linarith) (by linarith) le_rfl)
   have j2:=Qr
    (hm (-M) M (by linarith) (by linarith) hMR.le)
    (hm M R (by linarith) hMR.le le_rfl)
   linarith[intervalIntegral.integral_nonneg (μ:=Qu) (by linarith : -R ≤ -M)
    fun x hx=>Jh x ⟨hx.1,by linarith[hx.2]⟩,
    intervalIntegral.integral_nonneg (μ:=Qu) hMR.le
     fun x hx=>Jh x ⟨by linarith[hx.1],hx.2⟩]
  refine⟨v1e (fun j s t=>exp (fn (φ j) s t)*dp 1 0 (fn (φ j)) s t) (fun s t=>exp (F s t)*D 1 0 s t)
   ((Xm.comp (vy 0 0)).mul (vy 1 0)) ?_ ?_,
   v1e (fun j s t=>dp 0 1 (fn (φ j)) s t) (D 0 1) (vy 0 1) ?_ ?_⟩
  · filter_upwards[Kt] with j hj
    have J5:Icc (-M) M⊆Ioo (-Rn (φ j)) (Rn (φ j)):=fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
    refine⟨((Xm.comp_continuousOn (y5 (φ j)).1.smooth_int.continuousOn).mul
     (z1q (y5 (φ j)).1.smooth_int 1 0).continuousOn).mono
     fun p hp=>⟨J5 hp.1,trivial⟩,?_⟩
    obtain⟨fs,y4,vw,_⟩:=(y5 (φ j)).1.cont_fs
    have yz:∀ x∈Ioo (-Rn (φ j)) (Rn (φ j)),∀ y,dp 1 0 (fn (φ j)) x y=fs x y:=fun x hx y=>
     ((vw x ⟨hx.1.le,hx.2.le⟩ y).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
    have hcQ:Q1 (uncurry
     (fun x y=>(exp (fn (φ j) x y)*fs x y)^2))
     (Icc (-Rn (φ j)) (Rn (φ j)) ×ˢ Icc (0:ℝ) 1):=
     (Qi 2).comp_continuousOn ((Xm.comp_continuousOn
      ((y5 (φ j)).1.cont_f.mono (Set.prod_mono_right (Set.subset_univ _)))).mul
      (y4.mono (Set.prod_mono_right (Set.subset_univ _))))
    have he1:(∫ s in (-M)..M,∫ t in Q4..1,(exp (fn (φ j) s t)*dp 1 0 (fn (φ j)) s t)^2) =
     ∫ s in (-M)..M,∫ t in Q4..1,(exp (fn (φ j) s t)*fs s t)^2:=
     QA fun s hs=>by
      rw[Qy (by linarith)] at hs
      exact QA fun t _=>by rw[yz s (J5 hs) t]
    have he2:(∫ s in (-Rn (φ j))..(Rn (φ j)),∫ t in Q4..1,(exp (fn (φ j) s t)*fs s t)^2) =
     ∫ s in (-Rn (φ j))..(Rn (φ j)),∫ t in Q4..1,
      (exp (fn (φ j) s t)*deriv (fun x=>fn (φ j) x t) s)^2:=by
     have vp : -Rn (φ j)≤Rn (φ j):=by linarith
     rw[integral_of_le vp,integral_of_le vp]
     refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
     have hR0:({Rn (φ j)}:Set ℝ)ᶜ ∈ ae Qu:=
      mem_ae_iff.mpr (by rw[compl_compl];exact Real.volume_singleton)
     filter_upwards[hR0] with s Vm hs
     have YZ:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=
      ⟨hs.1,lt_of_le_of_ne hs.2 fun h=>Vm (Set.mem_singleton_iff.mpr h)⟩
     exact QA fun t _=>by rw[←yz s YZ t];rfl
    rw[he1]
    exact X1 (Zm _ hj (fun _ _=>Qt Qd fun _ _=>Qg _)
     (Q7 (by linarith) (z2d hcQ)))
     (he2.symm ▸ (v1q (φ j)).1)
  · intro ε hε
    let E1:ℝ:=exp (aM+1);let C10:ℝ:=yD 1 0+1
    have hC10:0<C10:=by have:=yJ 1 0;dsimp only [C10];positivity
    have hE1:0<E1:=QS _;let A:ℝ:=E1*C10;let Mlip:ℝ:=E1*C10+E1;have hA:0<A:=mul_pos hE1 hC10
    have v1y:0<Mlip:=add_pos hA hE1;let δ:ℝ:=min 1 (ε / (4*A*Mlip))
    have hδ:0<δ:=lt_min Qf (by positivity)
    have v0l:δ≤1:=min_le_left _ _;have hδ2:δ ≤ ε / (4*A*Mlip):=min_le_right _ _
    obtain⟨J0,hJ0⟩:=vu 0 0 M hM δ hδ
    obtain⟨J1,hJ1⟩:=vu 1 0 M hM δ hδ
    refine⟨max J0 J1,fun j hj s hs t _ => ?_⟩
    have d0 : |fn (φ j) s t-F s t| < δ:=hJ0 j (X1 (QL _ _) hj) s hs t
    have d1 : |dp 1 0 (fn (φ j)) s t-D 1 0 s t| < δ:=hJ1 j (X1 (QM _ _) hj) s hs t
    have hF1:F s t≤aM+1:=by linarith[yP s t]
    have hf1:fn (φ j) s t≤aM+1:=by linarith[yP s t,(abs_lt.mp d0).2,v0l]
    have h1a : |dp 1 0 (fn (φ j)) s t| ≤ C10:=by
     dsimp only [C10]
     exact abs_le.mpr ⟨by linarith[(abs_le.mp (vP 1 0 s t)).1,(abs_lt.mp d1).1,v0l],
      by linarith[(abs_le.mp (vP 1 0 s t)).2,(abs_lt.mp d1).2,v0l]⟩
    have hDa : |D 1 0 s t| ≤ C10:=by dsimp only [C10];linarith[vP 1 0 s t]
    have heF:exp (F s t)≤E1:=Xe.mpr hF1;have hef:exp (fn (φ j) s t)≤E1:=Xe.mpr hf1
    have v4C : |exp (fn (φ j) s t)-exp (F s t)| ≤ E1*δ:=by
     have hm:=(convex_Iic (aM+1)).norm_image_sub_le_of_norm_deriv_le (f:=exp)
      (fun _ _=>Xl)
      (fun x hx=>by
       rw[Real.deriv_exp,norm_eq_abs,QQ (QS x)]
       exact Xe.mpr hx)
      hF1 hf1
     rw[Xz,norm_eq_abs] at hm
     exact X1 hm (Qb d0.le hE1.le)
    set u:=exp (fn (φ j) s t)*dp 1 0 (fn (φ j)) s t;set v:=exp (F s t)*D 1 0 s t
    have hu : |u| ≤ A:=by
     rw[abs_mul,QQ (QS _)]
     exact mul_le_mul hef h1a (Qh _) hE1.le
    have hv : |v| ≤ A:=by
     rw[abs_mul,QQ (QS _)]
     exact mul_le_mul heF hDa (Qh _) hE1.le
    have YY : |u-v| ≤ Mlip*δ:=by
     have J6:u-v=(exp (fn (φ j) s t)-exp (F s t))*dp 1 0 (fn (φ j)) s t +
      exp (F s t)*(dp 1 0 (fn (φ j)) s t-D 1 0 s t):=by ring
     rw[J6]
     refine X1 (abs_add_le _ _) ?_
     rw[abs_mul,abs_mul,QQ (QS _)]
     have p1 : |exp (fn (φ j) s t)-exp (F s t)| * |dp 1 0 (fn (φ j)) s t| ≤
      (E1*δ)*C10:=mul_le_mul v4C h1a (Qh _) (by positivity)
     have p2:exp (F s t) * |dp 1 0 (fn (φ j)) s t-D 1 0 s t| ≤ E1*δ:=
      mul_le_mul heF d1.le (Qh _) hE1.le
     dsimp only [Mlip];linarith
    calc |u^2-v^2| = |u+v| * |u-v| := by rw[←abs_mul];congr 1;ring
     _≤(2*A)*(Mlip*δ):=mul_le_mul (by linarith[abs_add_le u v]) YY
      (Qh _) (by positivity)
     _≤(2*A)*(Mlip*(ε / (4*A*Mlip))):=Qb (Qb hδ2 v1y.le) (by positivity)
     _ = ε / 2:=by have:=hA.ne';have:=v1y.ne';field_simp;ring_nf
     _ < ε := half_lt_self hε
  · filter_upwards[Kt] with j hj
    have J5:Icc (-M) M⊆Ioo (-Rn (φ j)) (Rn (φ j)):=fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
    refine⟨(z1q (y5 (φ j)).1.smooth_int 0 1).continuousOn.mono fun p hp=>⟨J5 hp.1,trivial⟩,?_⟩
    obtain⟨_,_,_,_,_,_,ft,_,vh,_,vD,_⟩:=(y5 (φ j)).1.cont_fs
    have hcQ:Q1 (uncurry (fun x y=>(deriv (fun z=>fn (φ j) x z) y)^2))
     (Icc (-Rn (φ j)) (Rn (φ j)) ×ˢ Icc (0:ℝ) 1):=
     ((Qi 2).comp_continuousOn (vh.mono (Set.prod_mono_right (Set.subset_univ _)))).congr
      fun p hp=>by simp only [uncurry,Function.comp_apply,(vD p.1 hp.1 p.2).deriv]
    exact X1 (Zm _ hj (fun _ _=>Qt Qd fun _ _=>Qg _)
     (Q7 (by linarith) (z2d hcQ)))
     (v1q (φ j)).2
  · intro ε hε
    set C1:=2*yD 0 1+1;have hC1:0<C1:=by have:=yJ 0 1;dsimp[C1];positivity
    set δ:=min 1 (ε / (2*C1));obtain⟨J,hJ⟩:=vu 0 1 M hM δ (lt_min Qf (by positivity))
    refine⟨J,fun j hj s hs t _ => ?_⟩
    have d1:=hJ j hj s hs t
    have Yc : |dp 0 1 (fn (φ j)) s t+D 0 1 s t| ≤ C1:=by
     have b0:=vP 0 1 s t;have:δ≤1:=min_le_left _ _
     rw[abs_le];dsimp[C1]
     constructor <;> linarith[(abs_le.mp b0).1,(abs_le.mp b0).2,(abs_lt.mp d1).1,(abs_lt.mp d1).2]
    rw[show (dp 0 1 (fn (φ j)) s t)^2-(D 0 1 s t)^2 =
     (dp 0 1 (fn (φ j)) s t+D 0 1 s t)*(dp 0 1 (fn (φ j)) s t-D 0 1 s t) by ring,
     abs_mul]
    calc _≤C1*(ε / (2*C1)):=mul_le_mul Yc
          (X3 d1 (min_le_right _ _)).le (Qh _) hC1.le
     _ = ε / 2:=by have:=hC1.ne';field_simp
     _ < ε := half_lt_self hε
 have vC:∀ s:ℝ,vK s=(∫ t in Q4..1,exp (F s t))-exp aM-η +∫ σ in Iic s,vb σ:=fun s=>by
  set K := |s| + 1
  have tL:Tendsto (fun j=>∫ t in Q4..1,dp 1 0 (fn (φ j)) s t)
   atTop (𝓝 (vK s)):=
   Metric.tendsto_atTop.mpr fun ε hε => by
    obtain⟨J,hJ⟩:=vu 1 0 K (by positivity) (ε / 2) (QY hε)
    refine⟨max J (⌊K⌋₊),fun j hj => ?_⟩
    have Vn:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=by
     have h1:(⌊K⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast X1 (X1 (QM J (⌊K⌋₊)) hj) (hφ.id_le j)
     have:=Xu K
     exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[QO s]⟩
    have i1:Q2 (fun t=>dp 1 0 (fn (φ j)) s t) Qu 0 1:=Q7 Qd
      ((z1q (y5 (φ j)).1.smooth_int 1 0).continuousOn.comp (Ql.prodMk Qm) fun t _=>⟨Vn,trivial⟩)
    have i2:Q2 (fun t=>D 1 0 s t) Qu 0 1:=((vy 1 0).comp Qo).intervalIntegrable 0 1
    rw[dist_eq];dsimp only [vK];rw[←QC i1 i2]
    have hnb:=Xf (a:=(0:ℝ)) (b:=1)
     (f:=fun t=>dp 1 0 (fn (φ j)) s t-D 1 0 s t) (C := ε / 2) fun t _=>by
      simpa[norm_eq_abs] using (hJ j (X1 (QL _ _) hj) s
       ⟨by dsimp[K];linarith[QN s],by dsimp[K];linarith[QO s]⟩ t).le
    have : |∫ t in Q4..1,(dp 1 0 (fn (φ j)) s t-D 1 0 s t)| ≤ ε / 2:=by
     simpa[norm_eq_abs] using hnb
    linarith
  have tU:Tendsto (fun j=>∫ t in Q4..1,exp (fn (φ j) s t))
   atTop (𝓝 (∫ t in Q4..1,exp (F s t))):=
   Metric.tendsto_atTop.mpr fun ε hε => by
    obtain⟨J,hJ⟩:=vu 0 0 K (by positivity)
     (ε / (2*exp aM)) (by positivity)
    refine⟨max J (⌊K⌋₊),fun j hj => ?_⟩
    have Vn:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=by
     have h1:(⌊K⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast X1 (X1 (QM J (⌊K⌋₊)) hj) (hφ.id_le j)
     have:=Xu K
     exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[QO s]⟩
    have i1:Q2 (fun t=>exp (fn (φ j) s t)) Qu 0 1:=Q7 Qd
      ((Xm.comp_continuousOn (y5 (φ j)).1.smooth_int.continuousOn).comp
       (Ql.prodMk Qm) fun t _=>⟨Vn,trivial⟩)
    have i2:Q2 (fun t=>exp (F s t)) Qu 0 1:=((Xm.comp (vy 0 0)).comp
      Qo).intervalIntegrable 0 1
    rw[dist_eq,←QC i1 i2]
    have hnb:=Xf (a:=(0:ℝ)) (b:=1)
     (f:=fun t=>exp (fn (φ j) s t)-exp (F s t)) (C := ε / 2) fun t _=>by
      have Yf:=(convex_Iic aM).norm_image_sub_le_of_norm_deriv_le (f:=exp)
       (fun _ _=>Xl)
       (fun x hx=>by
        rw[Real.deriv_exp,norm_eq_abs,QQ (QS x)]
        exact Xe.mpr hx)
       (yP s t) ((y5 (φ j)).2 s ⟨Vn.1.le,Vn.2.le⟩ t)
      have hd:=(hJ j (X1 (QL _ _) hj) s
       ⟨by dsimp[K];linarith[QN s],by dsimp[K];linarith[QO s]⟩ t).le
      calc ‖exp (fn (φ j) s t)-exp (F s t)‖
       ≤ exp aM*(ε / (2*exp aM)):=X1 Yf (Qb (by rw[Xz];exact hd)
             (QS aM).le)
       _ = ε / 2:=by have:=(QS aM).ne';field_simp
    have : |∫ t in Q4..1,(exp (fn (φ j) s t)-exp (F s t))| ≤ ε / 2:=by
     simpa[norm_eq_abs] using hnb
    linarith
  have tE:Tendsto (fun j=>∫ σ in (-Rn (φ j))..s,vb σ)
   atTop (𝓝 (∫ σ in Iic s,vb σ)):=
   intervalIntegral_tendsto_integral_Iic s vt.integrableOn (tendsto_neg_atTop_atBot.comp
     (((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add X8)))
  have vT:∀ᶠ j in atTop,(∫ t in Q4..1,dp 1 0 (fn (φ j)) s t) =
   (∫ t in Q4..1,exp (fn (φ j) s t))-exp aM-ηn (φ j) +(∫ σ in (-Rn (φ j))..s,vb σ):=by
   filter_upwards[Xw (⌊K⌋₊)] with j hj
   have h1:(⌊K⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast X1 hj (hφ.id_le j)
   have:=Xu K
   exact v0k (φ j) s ⟨by linarith[QN s],by linarith[QO s]⟩
  exact X9 tL ((((tU.sub X8).sub ZO).add tE).congr' (EventuallyEq.symm vT))
 exact⟨vU,vC⟩
private lemma z33 {Ec:ℝ→ℝ→ℝ} {aM aP:ℝ}
 {fn:ℕ→ℝ→ℝ→ℝ} {φ:ℕ→ℕ} {D:ℕ→ℕ→ℝ→ℝ→ℝ}
 (hφ:StrictMono φ)
 (y5:∀ n:ℕ,Q6 (uncurry (fn n)) (Ioo (-((n:ℝ)+4)) ((n:ℝ)+4) ×ˢ univ))
 (vu:∀ a b (K:ℝ),0<K→∀ ε > 0,∃ J,∀ j≥J,∀ s∈Icc (-K) K,∀ t,|dp a b (fn (φ j)) s t-D a b s t| < ε)
 (ya:∀ a b s t,Tendsto (fun j=>dp a b (fn (φ j)) s t) atTop (𝓝 (D a b s t)))
 (vy:∀ a b,Q0 (uncurry (D a b))) :
 (∀ a b s t,Q3 (fun x=>D a b x t) (D (a+1) b s t) s) ∧
 (∀ a b s t,Q3 (fun y=>D a b s y) (D a (b+1) s t) t):=by
 let _:=(Ec,aM,aP);let Rn:ℕ→ℝ:=fun n=>(n:ℝ)+4
 have yR:∀ a b s t,Q3 (fun x=>D a b x t) (D (a+1) b s t) s:=fun a b s₀ t=>by
  have vh:∀ s,D a b s t-D a b 0 t=∫ x in (0:ℝ)..s,D (a+1) b x t:=fun s=>by
   set K := |s| + 1
   have ZZ:Tendsto (fun j=>∫ x in (0:ℝ)..s,dp (a+1) b (fn (φ j)) x t)
    atTop (𝓝 (∫ x in (0:ℝ)..s,D (a+1) b x t)):=
    Metric.tendsto_atTop.mpr fun ε hε => by
     obtain⟨J,hJ⟩:=vu (a+1) b K (by positivity) (ε / (2*K)) (by positivity)
     refine⟨max J (⌊K⌋₊ + 1),fun j hj => ?_⟩
     have hjO:uIcc (0:ℝ) s⊆Ioo (-Rn (φ j)) (Rn (φ j)):=fun x hx=>by
      have hxK : |x| ≤ |s| := by
       rcases mem_uIcc.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rw[QP h1];exact X1 h2 (QO s)
       · rw[abs_of_nonpos h2];exact X1 (neg_le_neg h1) (QN s)
      have v3o:K≤(φ j:ℝ):=X1 (Xu K).le
       (by exact_mod_cast X1 (X1 (QM J (⌊K⌋₊ + 1)) hj) (hφ.id_le j))
      exact⟨by dsimp[Rn];linarith[QN x],by dsimp[Rn];linarith[QO x]⟩
     have i1:Q2 (fun x=>dp (a+1) b (fn (φ j)) x t) Qu 0 s:=ContinuousOn.intervalIntegrable
       ((z1q (y5 (φ j)) (a+1) b).continuousOn.comp (Qm.prodMk Ql) fun x hx=>⟨hjO hx,trivial⟩)
     have i2:Q2 (fun x=>D (a+1) b x t) Qu 0 s:=((vy (a+1) b).comp Qw).intervalIntegrable 0 s
     rw[dist_eq,←QC i1 i2]
     have hnb:=Xf (a:=(0:ℝ)) (b:=s)
      (f:=fun x=>dp (a+1) b (fn (φ j)) x t-D (a+1) b x t) (C := ε / (2*K))
      fun x hx=>by
       have hxK:x∈Icc (-K) K:=by
        rcases mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact⟨by dsimp[K];linarith[Qh s],by dsimp[K];linarith[QO s]⟩
        · exact⟨by dsimp[K];linarith[QN s],by dsimp[K];linarith[Qh s]⟩
       simpa[norm_eq_abs] using (hJ j (X1 (QL _ _) hj) x hxK t).le
     have vd:(ε / (2*K)) * |s-0| ≤ ε / 2:=by
      rw[sub_zero]
      calc (ε / (2*K)) * |s| ≤ (ε / (2*K))*K:=Qb (by dsimp[K];linarith) (by positivity)
       _ = ε / 2:=by
        have hk0:K≠0:=by positivity
        field_simp
     linarith[show |∫ x in (0:ℝ)..s,
      (dp (a+1) b (fn (φ j)) x t-D (a+1) b x t)| ≤ (ε / (2*K)) * |s-0| by
      simpa[norm_eq_abs] using hnb]
   have vT:∀ᶠ j in atTop,dp a b (fn (φ j)) s t-dp a b (fn (φ j)) 0 t =
    ∫ x in (0:ℝ)..s,dp (a+1) b (fn (φ j)) x t:=by
    filter_upwards[Xw (⌊K⌋₊ + 1)] with j hj
    have hjO:uIcc (0:ℝ) s⊆Ioo (-Rn (φ j)) (Rn (φ j)):=fun x hx=>by
     have v3o:K≤(φ j:ℝ):=X1 (Xu K).le
      (by exact_mod_cast X1 hj (hφ.id_le j))
     rcases mem_uIcc.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact⟨by dsimp[Rn];linarith[Qh s],by dsimp[Rn];linarith[QO s]⟩
     · exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[Qh s]⟩
    exact (Qq (fun x hx=>z1u (y5 (φ j)) a b (hjO hx) t) (ContinuousOn.intervalIntegrable
      ((z1q (y5 (φ j)) (a+1) b).continuousOn.comp (Qm.prodMk Ql) fun x hx=>⟨hjO hx,trivial⟩))).symm
   exact X9 ((ya a b s t).sub (ya a b 0 t)) (ZZ.congr' (EventuallyEq.symm vT))
  exact z30 ((vy (a+1) b).comp Qw) vh s₀
 have Jy:∀ a b s t,Q3 (fun y=>D a b s y) (D a (b+1) s t) t:=fun a b s v4=>by
  have vh:∀ t,D a b s t-D a b s 0=∫ y in (0:ℝ)..t,D a (b+1) s y:=fun t=>by
   set K := |s| + 1;set T := |t| + 1
   have ZZ:Tendsto (fun j=>∫ y in (0:ℝ)..t,dp a (b+1) (fn (φ j)) s y)
    atTop (𝓝 (∫ y in (0:ℝ)..t,D a (b+1) s y)):=
    Metric.tendsto_atTop.mpr fun ε hε => by
     obtain⟨J,hJ⟩:=vu a (b+1) K (by positivity) (ε / (2*T)) (by positivity)
     refine⟨max J (⌊K⌋₊ + 1),fun j hj => ?_⟩
     have Vn:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=by
      have v3o:K≤(φ j:ℝ):=X1 (Xu K).le
       (by exact_mod_cast X1 (X1 (QM J (⌊K⌋₊ + 1)) hj) (hφ.id_le j))
      exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[QO s]⟩
     have i1:Q2 (fun y=>dp a (b+1) (fn (φ j)) s y) Qu 0 t:=ContinuousOn.intervalIntegrable
       ((z1q (y5 (φ j)) a (b+1)).continuousOn.comp (Ql.prodMk Qm) fun y _=>⟨Vn,trivial⟩)
     have i2:Q2 (fun y=>D a (b+1) s y) Qu 0 t:=((vy a (b+1)).comp Qo).intervalIntegrable 0 t
     rw[dist_eq,←QC i1 i2]
     have hnb:=Xf (a:=(0:ℝ)) (b:=t)
      (f:=fun y=>dp a (b+1) (fn (φ j)) s y-D a (b+1) s y) (C := ε / (2*T))
      fun y _=>by
       simpa[norm_eq_abs] using (hJ j (X1 (QL _ _) hj) s
        ⟨by dsimp[K];linarith[QN s],by dsimp[K];linarith[QO s]⟩ y).le
     have vd:(ε / (2*T)) * |t-0| ≤ ε / 2:=by
      rw[sub_zero]
      calc (ε / (2*T)) * |t| ≤ (ε / (2*T))*T:=Qb (by dsimp[T];linarith) (by positivity)
       _ = ε / 2:=by
        have ht0:T≠0:=by positivity
        field_simp
     linarith[show |∫ y in (0:ℝ)..t,
      (dp a (b+1) (fn (φ j)) s y-D a (b+1) s y)| ≤ (ε / (2*T)) * |t-0| by
      simpa[norm_eq_abs] using hnb]
   have vT:∀ᶠ j in atTop,dp a b (fn (φ j)) s t-dp a b (fn (φ j)) s 0 =
    ∫ y in (0:ℝ)..t,dp a (b+1) (fn (φ j)) s y:=by
    filter_upwards[Xw (⌊K⌋₊ + 1)] with j hj
    have Vn:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=by
     have v3o:K≤(φ j:ℝ):=X1 (Xu K).le
      (by exact_mod_cast X1 hj (hφ.id_le j))
     exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[QO s]⟩
    exact (Qq (fun y _=>z1v (y5 (φ j)) a b Vn y) (ContinuousOn.intervalIntegrable
      ((z1q (y5 (φ j)) a (b+1)).continuousOn.comp (Ql.prodMk Qm) fun y _=>⟨Vn,trivial⟩))).symm
   exact X9 ((ya a b s t).sub (ya a b s 0)) (ZZ.congr' (EventuallyEq.symm vT))
  exact z30 ((vy a (b+1)).comp Qo) vh v4
 set F:=D 0 0;exact⟨yR,Jy⟩
private theorem z34 {Ec:ℝ→ℝ→ℝ} {aM aP:ℝ} (hEc:Q5 (uncurry Ec)) (yQ:∀ s t,0≤Ec s t)
 (Js:∀ s t,Ec s (t+1)=Ec s t)
 (Je:∀ k:ℕ,∃ C α : ℝ,0<C∧0 < α ∧∀ s t:ℝ,‖iteratedFDeriv ℝ k (uncurry Ec) (s,t)‖ ≤ C*exp (-α * |s|))
 (JJ:exp aM-exp aP=∫ s:ℝ,∫ t in Q4..1,Ec s t) :
 ∃ F:ℝ→ℝ→ℝ,Q5 (uncurry F) ∧(∀ s t,F s (t+1)=F s t) ∧
  (∀ s t,z02 F s t+z03 F s t-exp (F s t)*ds F s t=Ec s t) ∧
  (∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |F s t-aM| < ε) ∧
  (∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |F s t-aP| < ε):=by
 obtain⟨C0,α0,hC0,hα0,hdec0⟩:=Je 0
 have KT:∀ s t,Ec s t≤C0*exp (-α0 * |s|):=fun s t=>by
  have h:=hdec0 s t;rw[iteratedFDeriv_zero_eq_comp] at h
  exact X1 (QO _) (by simpa[norm_eq_abs] using h)
 let vb:ℝ→ℝ:=fun s=>∫ t in Q4..1,Ec s t
 have YU:Continuous vb:=Xi hEc.continuous 0 1;have vk:∀ s,0≤vb s:=fun s=>Qt Qd fun t _=>yQ s t
 have vt:Integrable vb volume:=Integrable.mono' ((z2Z hα0).const_mul C0) YU.aestronglyMeasurable
   (ae_of_all _ fun s=>by
    rw[Xz,QP (vk s)]
    calc vb s≤∫ _ in Q4..1,C0*exp (-α0 * |s|):=Q9 Qd
           ((hEc.continuous.comp Qo).intervalIntegrable 0 1)
           Qa fun t _=>KT s t
     _=C0*exp (-α0 * |s|):=by simp)
 have ha:aP≤aM:=Xe.mp (by
  have hnn_i:0≤∫ s:ℝ,vb s:=MeasureTheory.integral_nonneg vk;linarith)
 have ZA:∀ a b:ℝ,a≤b→(∫ σ in a..b,vb σ)≤exp aM-exp aP:=fun a b yu=>by
  rw[JJ,integral_of_le yu]
  exact MeasureTheory.setIntegral_le_integral vt (ae_of_all _ vk)
 set E2:ℝ:=C0^2*(2/(2 * α0));have hE2:0≤E2:=by dsimp[E2];positivity
 have KV:∀ R:ℝ,0<R →(∫ s in (-R)..R,∫ t in Q4..1,(Ec s t)^2)≤E2:=fun R hR=>by
  have hE2c:Continuous (uncurry (fun s t=>(Ec s t)^2)):=(continuous_pow 2).comp hEc.continuous
  calc (∫ s in (-R)..R,∫ t in Q4..1,(Ec s t)^2)
   ≤ ∫ s in (-R)..R,C0^2*exp (-(2 * α0) * |s|):=Q9 (by linarith)
         ((Xi hE2c 0 1).intervalIntegrable _ _)
         ((by fun_prop:Continuous _).intervalIntegrable _ _) fun s _=>by
          calc (∫ t in Q4..1,(Ec s t)^2)
           ≤ ∫ _ in Q4..1,C0^2*exp (-(2 * α0) * |s|):=Q9 Qd ((hE2c.comp Qo).intervalIntegrable 0 1)
                 Qa fun t _=>by
                 have h:=X4 (yQ s t) (KT s t) 2;rw[mul_pow,←exp_nat_mul] at h
                 rwa [show ((2:ℕ):ℝ)*(-α0 * |s|) = -(2 * α0) * |s| by push_cast;ring] at h
           _=_:=by simp
   _=C0^2*(∫ s in (-R)..R,exp (-(2 * α0) * |s|)):=Qz _ _
   _≤E2:=Qb
    (z2Y (by positivity) R hR) (Qg C0)
 let Eb:ℕ→ℝ:=fun k=>choose (Je k)
 have v03:∀ k,0≤Eb k:=fun k=>by
  obtain⟨_,h,_⟩:=choose_spec (Je k);exact h.le
 have v3x:∀ a b s t,|dp a b Ec s t| ≤ Eb (a+b):=fun a b s t=>by
  have J6:=choose_spec (Je (a+b));let αk:=choose J6;have v1Q:=choose_spec J6
  refine X1 (z2X hEc a b s t) (X1 (v1Q.2.2 s t) ?_)
  exact mul_le_of_le_one_right v1Q.1.le
   (exp_le_one_iff.mpr (by nlinarith[v1Q.2.1,Qh s]))
 obtain⟨Jt,vB,Yh,v1z,Ys,v00,WK⟩:=z2g ha hE2 hEc.continuous yQ ZA KV
 set M0:ℝ:=8*Yh^2+2*vB;set vO:ℝ:=2*vB+2*E2;have hM0:0<M0:=by dsimp[M0];positivity
 have Zx:0<vO:=by dsimp[vO];positivity
 let yD:ℕ→ℕ→ℝ:=fun a b=>choose (z23 a b aM M0 vO Eb hM0 Zx v03)
 have yJ:∀ a b,0<yD a b∧∀{R:ℝ} {f:ℝ→ℝ→ℝ} {s₀:ℝ},
  ContDiffOn ℝ (⊤ : ℕ∞) (uncurry f) (Ioo (-R) R ×ˢ univ) →
  (∀ s t,f s (t+1)=f s t) →
  Icc (s₀-2) (s₀+2)⊆Ioo (-R) R →
  (∀ s∈Ioo (-R) R,∀ t,f s t≤aM) →
  (∀ s∈Ioo (-R) R,∀ t,dp 2 0 f s t+dp 0 2 f s t=exp (f s t)*dp 1 0 f s t+Ec s t) →
  z1x f s₀ 2≤M0 →
  z1x (fun s t=>dp 2 0 f s t+dp 0 2 f s t) s₀ 2≤vO →
  ∀ t:ℝ,|dp a b f s₀ t| ≤ yD a b:=fun a b=>by
  have h:=choose_spec
   (z23 a b aM M0 vO Eb hM0 Zx v03)
  exact⟨h.1,fun hf vj v0 yW ys Z1 yO t=>h.2 hEc hf vj v0 yW ys Z1 yO (fun p q _=>v3x p q) t⟩
 let Rn:ℕ→ℝ:=fun n=>(n:ℝ)+4
 have v1p:∀ n:ℕ,∃ f:ℝ→ℝ→ℝ,z24 Ec aM aP (Rn n) f ∧∀ s∈Icc (-Rn n) (Rn n),∀ t,f s t≤aM:=fun n=>
  z2W (by dsimp[Rn];positivity) ha hEc yQ Js
 let fn:ℕ→ℝ→ℝ→ℝ:=fun n=>choose (v1p n)
 have y5:∀ n,z24 Ec aM aP (Rn n) (fn n) ∧∀ s∈Icc (-Rn n) (Rn n),∀ t,fn n s t≤aM:=
  fun n=>choose_spec (v1p n)
 have Y2:=fun n=>WK (show 1≤Rn n by dsimp[Rn];linarith) (y5 n).1 (y5 n).2
 let ηn:ℕ→ℝ:=fun n=>choose (Y2 n).1
 have v0k:∀ n,ηn n∈Icc (0:ℝ) Jt ∧∀ s∈Ioo (-Rn n) (Rn n),(∫ t in Q4..1,dp 1 0 (fn n) s t) =
    (∫ t in Q4..1,exp (fn n s t))-exp aM-ηn n +(∫ σ in (-Rn n)..s,vb σ):=fun n=>by
  have h:=choose_spec (Y2 n).1;refine⟨h.1,fun s hs => ?_⟩
  have JE:=h.2 s ⟨hs.1.le,hs.2.le⟩;rw[if_pos hs] at JE;exact JE
 have YF:∀ n,∀ s∈Ioo (-Rn n) (Rn n),∀ t,dp 2 0 (fn n) s t+dp 0 2 (fn n) s t =
   exp (fn n s t)*dp 1 0 (fn n) s t+Ec s t:=fun n s hs t=>by
  obtain⟨fs,_,vw,fss,_,vM,ft,ftt,_,_,vD,yl,ys⟩:=(y5 n).1.cont_fs
  have e1:dp 1 0 (fn n) s t=fs s t:=
   ((vw s ⟨hs.1.le,hs.2.le⟩ t).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
  have e2:dp 2 0 (fn n) s t=fss s t:=by
   have vT:(fun x=>dp 1 0 (fn n) x t) =ᶠ[𝓝 s] fun x=>fs x t:=by
    filter_upwards[Ioo_mem_nhds hs.1 hs.2] with x hx
    exact ((vw x ⟨hx.1.le,hx.2.le⟩ t).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
   change deriv (fun x=>dp 1 0 (fn n) x t) s=fss s t
   rw[vT.deriv_eq]
   exact ((vM s ⟨hs.1.le,hs.2.le⟩ t).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
  have e3:dp 0 2 (fn n) s t=ftt s t:=by
   have heq:(fun y=>dp 0 1 (fn n) s y)=ft s:=funext fun y=>(vD s ⟨hs.1.le,hs.2.le⟩ y).deriv
   change deriv (fun y=>dp 0 1 (fn n) s y) t=ftt s t
   rw[heq];exact (yl s ⟨hs.1.le,hs.2.le⟩ t).deriv
  rw[e1,e2,e3];linarith[ys s ⟨hs.1.le,hs.2.le⟩ t]
 have YG:∀(n:ℕ) (a b:ℕ),∀ s∈Icc (-((n:ℝ)+1)) ((n:ℝ)+1),∀ t,
  |dp a b (fn n) s t| ≤ yD a b:=fun n a b s₀ vE t=>by
  have v0:Icc (s₀-2) (s₀+2)⊆Ioo (-Rn n) (Rn n):=fun x hx=>
   ⟨by dsimp[Rn];linarith[vE.1,hx.1],by dsimp[Rn];linarith[vE.2,hx.2]⟩
  have sub_int:∀(g:ℝ→ℝ→ℝ),ContinuousOn (uncurry g) (Ioo (-Rn n) (Rn n) ×ˢ univ) →
   (∀ x∈Icc (-Rn n) (Rn n),0≤∫ y in Q4..1,g x y) →
   IntervalIntegrable (fun x=>∫ y in Q4..1,g x y) volume (-Rn n) (Rn n) →
   (∫ x in (s₀-2)..(s₀+2),∫ y in Q4..1,g x y) ≤∫ x in (-Rn n)..(Rn n),∫ y in Q4..1,g x y:=
   fun g _ Jh Vq=>by
   have KP : -Rn n≤s₀-2:=(v0 ⟨by linarith,by linarith⟩).1.le
   have Vf:s₀+2≤Rn n:=(v0 ⟨by linarith,by linarith⟩).2.le
   have hmi:∀ p q,-Rn n≤p→p≤q→q≤Rn n →IntervalIntegrable (fun x=>∫ y in Q4..1,g x y) volume p q:=
    fun p q hp hpq hq=>Vq.mono_set (by
     rw[Qy hpq,Qy (by linarith : -Rn n≤Rn n)]
     exact Icc_subset_Icc hp hq)
   have j1:=Qr
    (hmi (-Rn n) (s₀-2) le_rfl KP (by linarith))
    (hmi (s₀-2) (Rn n) KP (by linarith) le_rfl)
   have j2:=Qr
    (hmi (s₀-2) (s₀+2) KP (by linarith) Vf)
    (hmi (s₀+2) (Rn n) (by linarith) Vf le_rfl)
   linarith[intervalIntegral.integral_nonneg (μ:=volume) KP
    fun x hx=>Jh x ⟨hx.1,by linarith[hx.2]⟩,
    intervalIntegral.integral_nonneg (μ:=volume) Vf
     fun x hx=>Jh x ⟨by linarith[hx.1],hx.2⟩]
  have KM:ContinuousOn (uncurry (fn n))
   (Icc (s₀-2) (s₀+2) ×ˢ Icc (0:ℝ) 1):=
   (y5 n).1.smooth_int.continuousOn.mono fun p hp=>⟨v0 hp.1,trivial⟩
  have vS:ContinuousOn (fun s=>∫ y in Q4..1,fn n s y)
   (Icc (-Rn n) (Rn n)):=
   z2d ((y5 n).1.cont_f.mono (Set.prod_mono_right (Set.subset_univ _)))
  have Z1:z1x (fn n) s₀ 2≤M0:=by
   let fbar_n:ℝ→ℝ:=fun x=>∫ y in Q4..1,fn n x y
   let ftil_n:ℝ→ℝ→ℝ:=fun x y=>fn n x y-fbar_n x
   have heq:z1x (fn n) s₀ 2=z1x (fun x y=>fbar_n x+ftil_n x y) s₀ 2:=
    z1T (by norm_num) fun _ _ _=>by dsimp[ftil_n];ring
   have Wn:ContinuousOn (uncurry (fun x (_:ℝ)=>fbar_n x))
    (Icc (s₀-2) (s₀+2) ×ˢ Icc (0:ℝ) 1):=
    vS.comp continuousOn_fst fun p hp=>⟨(v0 hp.1).1.le,(v0 hp.1).2.le⟩
   rw[heq]
   have Zq:=z1W (u:=fun x _=>fbar_n x) (v:=ftil_n) (by
     norm_num:(0:ℝ)<2) Wn (show ContinuousOn (uncurry ftil_n) _ from KM.sub Wn)
   have b1:=z1U (by norm_num:(0:ℝ)<2) v00.le Wn fun x hx _ _=>
    (Y2 n).2.2.2.2 x ⟨(v0 hx).1.le,(v0 hx).2.le⟩
   have v0q:ContinuousOn (uncurry (fun x y=>(ftil_n x y)^2))
    (Icc (-Rn n) (Rn n) ×ˢ Icc (0:ℝ) 1):=
    (continuous_pow 2).comp_continuousOn
     (((y5 n).1.cont_f.mono (Set.prod_mono_right (Set.subset_univ _))).sub
      (vS.comp continuousOn_fst fun p hp=>hp.1))
   have b2:z1x ftil_n s₀ 2≤vB:=X1
    (sub_int (fun x y=>(ftil_n x y)^2)
     ((continuous_pow 2).comp_continuousOn ((y5 n).1.smooth_int.continuousOn.sub
      (vS.comp continuousOn_fst fun p hp=>⟨hp.1.1.le,hp.1.2.le⟩)))
     (fun _ _=>Qt Qd fun _ _=>Qg _)
     (ContinuousOn.intervalIntegrable_of_Icc (by dsimp[Rn];linarith)
      (z2d v0q)))
    (Y2 n).2.2.2.1
   dsimp only [M0];linarith
  have yO:z1x (fun x y=>dp 2 0 (fn n) x y+dp 0 2 (fn n) x y) s₀ 2≤vO:=by
   have heq:=z1T (s₀:=s₀) (r:=2) (by norm_num)
    (fun x hx y=>YF n x (v0 hx) y)
   rw[heq]
   have v2Y:ContinuousOn (uncurry
    (fun x y=>exp (fn n x y)*dp 1 0 (fn n) x y))
    (Icc (s₀-2) (s₀+2) ×ˢ Icc (0:ℝ) 1):=
    (Xm.comp_continuousOn KM).mul ((z1q (y5 n).1.smooth_int 1 0).continuousOn.mono
      fun p hp=>⟨v0 hp.1,trivial⟩)
   have Zq:=z1W (by norm_num:(0:ℝ)<2) v2Y hEc.continuous.continuousOn
   have b1:z1x (fun x y=>exp (fn n x y)*dp 1 0 (fn n) x y) s₀ 2≤vB:=by
    obtain⟨fs,y4,vw,_⟩:=(y5 n).1.cont_fs
    have yz:∀ x∈Ioo (-Rn n) (Rn n),∀ y,dp 1 0 (fn n) x y=fs x y:=
     fun x hx y=>((vw x ⟨hx.1.le,hx.2.le⟩ y).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
    have h1:z1x (fun x y=>exp (fn n x y)*dp 1 0 (fn n) x y) s₀ 2 =
     z1x (fun x y=>exp (fn n x y)*fs x y) s₀ 2:=
     z1T (by norm_num) fun x hx y=>by rw[yz x (v0 hx) y]
    have h2:(∫ x in (-Rn n)..(Rn n),∫ y in Q4..1,(exp (fn n x y)*fs x y)^2) =
     ∫ x in (-Rn n)..(Rn n),∫ y in Q4..1,(exp (fn n x y)*deriv (fun z=>fn n z y) x)^2:=by
     have vp : -Rn n≤Rn n:=by dsimp[Rn];linarith
     rw[integral_of_le vp,integral_of_le vp]
     refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
     have hR0:({Rn n}:Set ℝ)ᶜ ∈ ae volume:=
      mem_ae_iff.mpr (by rw[compl_compl];exact Real.volume_singleton)
     filter_upwards[hR0] with x hxR hx
     have hxo:x∈Ioo (-Rn n) (Rn n):=
      ⟨hx.1,lt_of_le_of_ne hx.2 fun h=>hxR (Set.mem_singleton_iff.mpr h)⟩
     exact QA fun y _=>by rw[←yz x hxo y];rfl
    have hcQ:ContinuousOn (uncurry (fun x y=>(exp (fn n x y)*fs x y)^2))
     (Icc (-Rn n) (Rn n) ×ˢ Icc (0:ℝ) 1):=
     (continuous_pow 2).comp_continuousOn ((Xm.comp_continuousOn
       ((y5 n).1.cont_f.mono (Set.prod_mono_right (Set.subset_univ _)))).mul
       (y4.mono (Set.prod_mono_right (Set.subset_univ _))))
    rw[h1]
    exact X1 (sub_int (fun x y=>(exp (fn n x y)*fs x y)^2) ((continuous_pow 2).comp_continuousOn
      ((Xm.comp_continuousOn ((y5 n).1.cont_f.mono (Set.prod_mono_left Ioo_subset_Icc_self))).mul
       (y4.mono (Set.prod_mono_left Ioo_subset_Icc_self))))
     (fun _ _=>Qt Qd fun _ _=>Qg _)
     (ContinuousOn.intervalIntegrable_of_Icc (by dsimp[Rn];linarith)
      (z2d hcQ))) (h2.symm ▸ (Y2 n).2.1)
   have b2:z1x Ec s₀ 2≤E2:=X1
    (sub_int (fun x y=>(Ec x y)^2) (((continuous_pow 2).comp hEc.continuous).continuousOn)
     (fun _ _=>Qt Qd fun _ _=>Qg _)
     ((Xi
      (f:=fun s t=>(Ec s t)^2) ((continuous_pow 2).comp hEc.continuous) 0 1).intervalIntegrable _
        _))
    (KV (Rn n) (by dsimp[Rn];positivity))
   dsimp only [vO];linarith
  exact (yJ a b).2 (y5 n).1.smooth_int (y5 n).1.periodic v0
   (fun x hx y=>(y5 n).2 x ⟨hx.1.le,hx.2.le⟩ y) (YF n) Z1 yO t
 obtain⟨η,hη_mem,JK,hψ₀,hη_lim⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=Jt)).isSeqCompact (fun n=>(v0k n).1)
 let yK:ℕ ≃ (ℕ × ℕ) × ℕ:=(Denumerable.eqv ((ℕ × ℕ) × ℕ)).symm
 let v58:ℕ→(ℕ→ℕ)→Prop:=fun k ψ=>
  let a:=(yK k).1.1;let b:=(yK k).1.2;let M:=(yK k).2
  ∃ g:ℝ→ℝ→ℝ,∀ ε > 0,∃ J:ℕ,∀ j≥J,∀ s∈Icc (-((M:ℝ)+1)) ((M:ℝ)+1),∀ t:ℝ,
    |dp a b (fn (JK (ψ j))) s t-g s t| < ε
 obtain⟨v3L,hφ₁,hdiag⟩:=z2Q (P:=v58)
  (fun k ψ θ hθ ⟨g,hg⟩=>⟨g,fun ε hε => by
   obtain⟨J,hJ⟩:=hg ε hε
   exact⟨J,fun j hj=>hJ (θ j) (X1 hj (hθ.id_le j))⟩⟩)
  (fun k ψ ⟨g,hg⟩=>⟨g,fun ε hε => by
   obtain⟨J,hJ⟩:=hg ε hε
   exact⟨J+1,fun j hj=>by
    obtain⟨i,rfl⟩:∃ i,j=i+1:=⟨j-1,by omega⟩
    exact hJ i (by omega)⟩⟩)
  (fun k ψ hψ=>by
   set a:=(yK k).1.1;set b:=(yK k).1.2;set M:=(yK k).2;set Mr:ℝ:=(M:ℝ)+1
   let gk:ℕ→ℝ→ℝ→ℝ:=fun i=>dp a b (fn (JK (ψ (i+M))))
   have YC:∀ i,M≤JK (ψ (i+M)):=fun i=>X1 (by omega:M≤ i+M) (X1 (hψ.id_le _) (hψ₀.id_le _))
   set L:=max (yD (a+1) b) (yD a (b+1));have hL:0<L:=X3 (yJ (a+1) b).1 (QL _ _)
   have v2z:∀ i,∀ v2∈Icc (-Mr) Mr,∀ vm∈Icc (-Mr) Mr,∀ vL yw,
    |gk i v2 vL-gk i vm yw| ≤ L*(|v2-vm| + |vL-yw|):=
    fun i v2 JO vm Ks vL yw=>by
    set N:=JK (ψ (i+M))
    have hMle:Mr≤(N:ℝ)+1:=by
     have:(M:ℝ)≤(N:ℝ):=by exact_mod_cast YC i
     dsimp[Mr];linarith
    have v1c:Icc (-Mr) Mr⊆Icc (-((N:ℝ)+1)) ((N:ℝ)+1):=
     fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
    have J5:Icc (-Mr) Mr⊆Ioo (-Rn N) (Rn N):=
     fun x hx=>⟨by dsimp[Rn];linarith[hx.1],by dsimp[Rn];linarith[hx.2]⟩
    have d1 : |gk i v2 vL-gk i vm vL| ≤ L * |v2-vm| := by
     have:=(convex_Icc (-Mr) Mr).norm_image_sub_le_of_norm_deriv_le
      (f:=fun x=>dp a b (fn N) x vL) (C:=L)
      (fun x hx=>(z1u (y5 N).1.smooth_int a b (J5 hx) vL).differentiableAt)
      (fun x hx=>by
       rw[Xz,(z1u (y5 N).1.smooth_int a b (J5 hx) vL).deriv]
       exact X1 (YG N (a+1) b x (v1c hx) vL) (QL _ _)) Ks JO
     simpa[gk,N,norm_eq_abs] using this
    have d2 : |gk i vm vL-gk i vm yw| ≤ L * |vL-yw| := by
     have:=convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f:=fun y=>dp a b (fn N) vm y) (C:=L)
      (fun y _=>(z1v (y5 N).1.smooth_int a b (J5 Ks) y).differentiableAt)
      (fun y _=>by
       rw[Xz,(z1v (y5 N).1.smooth_int a b (J5 Ks) y).deriv]
       exact X1 (YG N a (b+1) vm (v1c Ks) y) (QM _ _))
      (mem_univ yw) (mem_univ vL)
     simpa[gk,N,norm_eq_abs] using this
    calc |gk i v2 vL-gk i vm yw|
     = |(gk i v2 vL-gk i vm vL)+(gk i vm vL-gk i vm yw)| := by ring_nf
     _ ≤ |gk i v2 vL-gk i vm vL| + |gk i vm vL-gk i vm yw| := abs_add_le _ _
     _≤L*(|v2-vm| + |vL-yw|):=by linarith
   obtain⟨θ,Vk,hθ,hunif⟩:=z2l (g:=gk) (M:=Mr) (B:=yD a b)
    (L:=L) (by dsimp[Mr];positivity) (yJ a b).1.le hL.le
    (fun i=>z1t (y5 (JK (ψ (i+M)))).1.periodic a b)
    (fun i s hs t=>by
     have:(M:ℝ)≤(JK (ψ (i+M)):ℝ):=by exact_mod_cast YC i
     exact YG _ a b s ⟨by dsimp[Mr] at hs;linarith[hs.1],by dsimp[Mr] at hs;linarith[hs.2]⟩ t) v2z
   exact⟨fun j=>θ j+M,fun i j hij=>Nat.add_lt_add_right (hθ hij) M,Vk,hunif⟩)
 let φ:ℕ→ℕ:=fun j=>JK (v3L j)
 have hφ:StrictMono φ:=hψ₀.comp hφ₁
 have ZO:Tendsto (fun j=>ηn (φ j)) atTop (𝓝 η):=hη_lim.comp hφ₁.tendsto_atTop
 let v0d:ℕ→ℕ→ℕ→ℝ→ℝ→ℝ:=fun a b M=>choose (hdiag (yK.symm ((a,b),M)))
 have Wd:∀(a b M:ℕ),∀ ε > 0,∃ J:ℕ,∀ j≥J,∀ s∈Icc (-((M:ℝ)+1)) ((M:ℝ)+1),∀ t:ℝ,
   |dp a b (fn (φ j)) s t-v0d a b M s t| < ε := fun a b M=>by
  have h:=choose_spec (hdiag (yK.symm ((a,b),M)))
  change ∀ ε > 0,∃ J,∀ j≥J,∀ s∈Icc (-(((yK (yK.symm ((a,b),M))).2:ℝ)+1))
    (((yK (yK.symm ((a,b),M))).2:ℝ)+1),∀ t,
   |dp (yK (yK.symm ((a,b),M))).1.1 (yK (yK.symm ((a,b),M))).1.2 (fn (φ j)) s t -
    v0d a b M s t| < ε at h
  simpa only [Equiv.apply_symm_apply] using h
 let D:ℕ→ℕ→ℝ→ℝ→ℝ:=fun a b s t=>v0d a b (⌊|s|⌋₊) s t
 have vu:∀ a b (K:ℝ),0<K→∀ ε > 0,∃ J:ℕ,∀ j≥J,
  ∀ s∈Icc (-K) K,∀ t:ℝ,|dp a b (fn (φ j)) s t-D a b s t| < ε :=
  fun a b K _ ε hε => by
  let M := ⌊K⌋₊
  have v0:∀ s∈Icc (-K) K,s∈Icc (-((M:ℝ)+1)) ((M:ℝ)+1):=fun s hs=>by
   have hKM:K<(M:ℝ)+1:=Xu K;exact⟨by linarith[hs.1],by linarith[hs.2]⟩
  have heq:∀ s∈Icc (-K) K,∀ t,D a b s t=v0d a b M s t:=fun s hs t=>by
   have hs1:s∈Icc (-((⌊|s|⌋₊ : ℝ)+1)) ((⌊|s|⌋₊ : ℝ)+1):=by
    have:=Xu |s|
    exact⟨by linarith[QN s],by linarith[QO s]⟩
   have t1:Tendsto (fun j=>dp a b (fn (φ j)) s t) atTop (𝓝 (D a b s t)):=
    Metric.tendsto_atTop.mpr fun δ hδ=>by
     obtain⟨J,hJ⟩:=Wd a b (⌊|s|⌋₊) δ hδ
     exact⟨J,fun j hj=>by simpa[dist_eq,D] using hJ j hj s hs1 t⟩
   have t2:Tendsto (fun j=>dp a b (fn (φ j)) s t) atTop (𝓝 (v0d a b M s t)):=
    Metric.tendsto_atTop.mpr fun δ hδ=>by
     obtain⟨J,hJ⟩:=Wd a b M δ hδ
     exact⟨J,fun j hj=>by simpa[dist_eq] using hJ j hj s (v0 s hs) t⟩
   exact X9 t1 t2
  obtain⟨J,hJ⟩:=Wd a b M ε hε
  exact⟨J,fun j hj s hs t=>by rw[heq s hs t];exact hJ j hj s (v0 s hs) t⟩
 have ya:∀ a b s t,Tendsto (fun j=>dp a b (fn (φ j)) s t) atTop (𝓝 (D a b s t)):=
  fun a b s t=>Metric.tendsto_atTop.mpr fun ε hε => by
   obtain⟨J,hJ⟩:=vu a b (|s| + 1) (by positivity) ε hε
   exact⟨J,fun j hj=>by
    simpa[dist_eq] using hJ j hj s
     ⟨by linarith[QN s],by linarith[QO s]⟩ t⟩
 have vy:∀ a b,Continuous (uncurry (D a b)):=fun a b=>
  continuous_iff_continuousAt.mpr fun v6=>continuousAt_iff.mpr fun ε hε => by
   set K := |v6.1| + 2;obtain⟨J,hJ⟩:=vu a b K (by positivity) (ε / 3) (by positivity)
   let j:=max J (⌊K⌋₊ + 1)
   have hjO:Icc (-K) K⊆Ioo (-Rn (φ j)) (Rn (φ j)):=fun x hx=>by
    have h1:K<(j:ℝ):=X3 (Xu K)
     (by exact_mod_cast QM J (⌊K⌋₊ + 1))
    have h2:(j:ℝ)≤(φ j:ℝ):=by exact_mod_cast hφ.id_le j
    exact⟨by dsimp[Rn];linarith[hx.1],by dsimp[Rn];linarith[hx.2]⟩
   have hcj:ContinuousAt (uncurry (dp a b (fn (φ j)))) v6:=
    (z1q (y5 (φ j)).1.smooth_int a b).continuousOn.continuousAt
     ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hjO ⟨by dsimp[K];linarith[QN v6.1],by dsimp[K];linarith[QO v6.1]⟩,trivial⟩)
   obtain⟨δ,hδ,Vd⟩:=continuousAt_iff.mp hcj (ε / 3) (by positivity)
   refine⟨min δ 1,lt_min hδ Qf,fun p hp => ?_⟩
   have hpK:p.1∈Icc (-K) K:=by
    have hpm:max (dist p.1 v6.1) (dist p.2 v6.2)<1:=
     X3 (by rwa [Prod.dist_eq] at hp) (min_le_right _ _)
    have : |p.1-v6.1| < 1:=by rw[←dist_eq];exact X2 (QL _ _) hpm
    exact⟨by dsimp[K];linarith[QN v6.1,(abs_lt.mp this).1],
     by dsimp[K];linarith[QO v6.1,(abs_lt.mp this).2]⟩
   have hp0K:v6.1∈Icc (-K) K:=⟨by dsimp[K];linarith[QN v6.1],by dsimp[K];linarith[QO v6.1]⟩
   have c1:=hJ j (QL _ _) p.1 hpK p.2;have c2:=hJ j (QL _ _) v6.1 hp0K v6.2
   have c3 : |dp a b (fn (φ j)) p.1 p.2-dp a b (fn (φ j)) v6.1 v6.2| < ε / 3:=by
    have hc:=Vd (X3 hp (min_le_left _ _));rwa [dist_eq] at hc
   rw[dist_eq]
   calc |D a b p.1 p.2-D a b v6.1 v6.2|
    = |-(dp a b (fn (φ j)) p.1 p.2-D a b p.1 p.2) +
         (dp a b (fn (φ j)) p.1 p.2-dp a b (fn (φ j)) v6.1 v6.2) +
         (dp a b (fn (φ j)) v6.1 v6.2-D a b v6.1 v6.2)| := by ring_nf
    _ ≤ |dp a b (fn (φ j)) p.1 p.2-D a b p.1 p.2| +
     |dp a b (fn (φ j)) p.1 p.2-dp a b (fn (φ j)) v6.1 v6.2| +
     |dp a b (fn (φ j)) v6.1 v6.2-D a b v6.1 v6.2| := by
     refine X1 (abs_add_le _ _) (add_le_add_left ?_ _)
     exact X1 (abs_add_le _ _) (by rw[abs_neg])
    _ < ε := by linarith
 have vP:∀ a b s t,|D a b s t| ≤ yD a b:=fun a b s t=>
  le_of_tendsto (ya a b s t).abs (by
   filter_upwards[Xw (⌊|s|⌋₊)] with j hj
   have h1 : |s| < (φ j:ℝ)+1:=X3 (Xu |s|)
     (by have:=X1 hj (hφ.id_le j);exact_mod_cast Nat.add_le_add_right this 1)
   exact YG (φ j) a b s ⟨by linarith[QN s],by linarith[QO s]⟩ t)
 obtain⟨yR,Jy⟩:=z33 (Ec:=Ec) (aM:=aM) (aP:=aP) hφ (fun n=>(y5 n).1.smooth_int) vu ya vy
 let F:ℝ→ℝ→ℝ:=D 0 0;have v53:Q5 (uncurry F):=z2j vy yR Jy
 have YS:∀ s t,F s (t+1)=F s t:=fun s t=>
  X9 (ya 0 0 s (t+1)) ((ya 0 0 s t).congr fun j=>((y5 (φ j)).1.periodic s t).symm)
 have yP:∀ s t,F s t≤aM:=fun s t=>
  le_of_tendsto (ya 0 0 s t) (by
   filter_upwards[Xw (⌊|s|⌋₊)] with j hj
   have h1 : |s| ≤ Rn (φ j):=X1 (Xu |s|).le
    (by
     have:=X1 hj (hφ.id_le j);dsimp[Rn]
     have h2:(⌊|s|⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast this
     linarith)
   exact (y5 (φ j)).2 s ⟨by linarith[QN s],by linarith[QO s]⟩ t)
 have v3v:∀ s t,z02 F s t+z03 F s t-exp (F s t)*ds F s t=Ec s t:=fun s t=>by
  have e1:ds F s t=D 1 0 s t:=(yR 0 0 s t).deriv
  have e2:z02 F s t=D 2 0 s t:=by
   rw[z06]
   have:(fun x=>ds F x t)=fun x=>D 1 0 x t:=funext fun x=>(yR 0 0 x t).deriv
   change deriv (fun x=>ds F x t) s=_;rw[this];exact (yR 1 0 s t).deriv
  have e3:z03 F s t=D 0 2 s t:=by
   rw[z07]
   have:(fun y=>dt F s y)=fun y=>D 0 1 s y:=funext fun y=>(Jy 0 0 s y).deriv
   change deriv (fun y=>dt F s y) t=_;rw[this];exact (Jy 0 1 s t).deriv
  rw[e1,e2,e3]
  have JB:=(((ya 2 0 s t).add (ya 0 2 s t)).sub
   (((Xm.continuousAt.tendsto.comp (ya 0 0 s t)).mul (ya 1 0 s t))))
  have vT:∀ᶠ j in atTop,dp 2 0 (fn (φ j)) s t+dp 0 2 (fn (φ j)) s t -
   exp (dp 0 0 (fn (φ j)) s t)*dp 1 0 (fn (φ j)) s t=Ec s t:=by
   filter_upwards[Xw (⌊|s|⌋₊)] with j hj
   have Vn:s∈Ioo (-Rn (φ j)) (Rn (φ j)):=by
    have h2:(⌊|s|⌋₊ : ℝ)≤(φ j:ℝ):=by exact_mod_cast X1 hj (hφ.id_le j)
    have:=Xu |s|
    exact⟨by dsimp[Rn];linarith[QN s],by dsimp[Rn];linarith[QO s]⟩
   change dp 2 0 (fn (φ j)) s t+dp 0 2 (fn (φ j)) s t -
    exp (fn (φ j) s t)*dp 1 0 (fn (φ j)) s t=Ec s t
   linarith[YF (φ j) s Vn t]
  exact X9 JB (X8.congr' (EventuallyEq.symm vT))
 obtain⟨vU,vC⟩:=z32 vt (fun a b=>(yJ a b).1)
  hφ ZO y5 (fun n=>⟨(Y2 n).2.1,(Y2 n).2.2.1⟩) (fun n=>(v0k n).2)
  vu vy vP yP
 obtain⟨hbot,V0⟩:=z31 Ys hη_mem.1 vk vt JJ (fun a b=>(yJ a b).1) vy vP yR Jy YS yP vU vC
 exact⟨F,v53,YS,v3v,hbot,V0⟩
end MO203729
theorem OMA.solution : type_of% @OMA.S_mo_203729.main := by
 intro E aM aP hE hE_nn hcompat
 let Ec:ℝ→ℝ→ℝ:=fun s t=>OMA.S_mo_203729.cylinderLift E (s,t)
 have hEc_per:∀ s t,Ec s (t+1)=Ec s t:=fun s t=>by
  simp only [Ec,OMA.S_mo_203729.cylinderLift,AddCircle.coe_add_period]
 have hcompat':Real.exp aM-Real.exp aP=∫ s:ℝ,∫ t in (0:ℝ)..1,Ec s t:=by
  rw[hcompat]
  have hslice:∀ s:ℝ,(∫ x:AddCircle (1:ℝ),E s x)=∫ t in (0:ℝ)..1,Ec s t:=fun s=>by
   have h:=AddCircle.intervalIntegral_preimage (1:ℝ) (0:ℝ) (E s)
   simpa[Ec,OMA.S_mo_203729.cylinderLift,zero_add] using h.symm
  have hE_cont:Continuous (Function.uncurry E):=by
   have hqm:Topology.IsQuotientMap
    (Prod.map (id:ℝ→ℝ) ((↑):ℝ→AddCircle (1:ℝ))):=
    (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe (N:=AddSubgroup.zmultiples
      (1:ℝ)))).isQuotientMap
     (continuous_id.prodMap continuous_quot_mk)
     (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
   exact hqm.continuous_iff.mpr hE.1.continuous
  obtain⟨C0,α0,hC0,hα0,hdec0⟩:=hE.2 0
  have hint_prod:MeasureTheory.Integrable (Function.uncurry E)
   (MeasureTheory.volume.prod MeasureTheory.volume):=by
   refine MeasureTheory.integrable_prod_iff hE_cont.aestronglyMeasurable |>.mpr ⟨?_,?_⟩
   · exact Filter.Eventually.of_forall fun s=>
      (hE_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
       (HasCompactSupport.of_compactSpace _)
   · have hnorm_eq:(fun s:ℝ=>∫ x:AddCircle (1:ℝ),‖E s x‖) =
      fun s:ℝ=>∫ t in (0:ℝ)..1,Ec s t:=funext fun s=>by
      have:(fun x:AddCircle (1:ℝ) => ‖E s x‖)=E s:=funext fun x=>by
       rw[Real.norm_eq_abs,abs_of_nonneg (hE_nn s x)]
      rw[this,hslice s]
     simp only [Function.uncurry];rw[hnorm_eq]
     exact MeasureTheory.Integrable.mono' ((MO203729.z2Z hα0).const_mul C0)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
       (f:=Ec) hE.1.continuous 0 1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s=>by
       have hnn_s:0≤∫ t in (0:ℝ)..1,Ec s t:=
        intervalIntegral.integral_nonneg zero_le_one fun t _=>hE_nn s (t:AddCircle (1:ℝ))
       rw[Real.norm_eq_abs,abs_of_nonneg hnn_s]
       calc (∫ t in (0:ℝ)..1,Ec s t)
        ≤ ∫ _ in (0:ℝ)..1,C0*Real.exp (-α0 * |s|):=intervalIntegral.integral_mono_on zero_le_one
              ((hE.1.continuous.comp
               (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
              intervalIntegrable_const fun t _=>by
              have h:=hdec0 s t;rw[iteratedFDeriv_zero_eq_comp] at h
              exact le_trans (le_abs_self _) (by simpa[Real.norm_eq_abs] using h)
        _=C0*Real.exp (-α0 * |s|):=by simp)
  change (∫ p:ℝ × AddCircle (1:ℝ),Function.uncurry E p
   ∂(MeasureTheory.volume.prod MeasureTheory.volume))=_
  rw[MeasureTheory.integral_prod _ hint_prod]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hslice)
 obtain⟨F,hF_sm,hF_per,hF_pde,hF_bot,hF_top⟩:=
  MO203729.z34 (Ec:=Ec) hE.1 (fun s t=>hE_nn s (t:AddCircle (1:ℝ))) hEc_per hE.2 hcompat'
 let f:ℝ→AddCircle (1:ℝ)→ℝ:=fun s=>
  Function.Periodic.lift (show Function.Periodic (F s) (1:ℝ) from hF_per s)
 have hlift:OMA.S_mo_203729.cylinderLift f=Function.uncurry F:=by
  ext ⟨s,t⟩
  exact Function.Periodic.lift_coe (show Function.Periodic (F s) (1:ℝ) from hF_per s) t
 have hsol:OMA.S_mo_203729.IsCylinderPDESolution E aM aP f:=by
  refine⟨hlift ▸ hF_sm,fun s t => ?_,?_,?_⟩
  · rw[hlift];exact hF_pde s t
  · rw[Metric.tendsto_nhds];intro ε hε
    obtain⟨S,hS⟩:=hF_bot ε hε
    refine Filter.mem_comap.mpr ⟨Set.Iic (-S),Filter.Iic_mem_atBot (-S),fun p hp => ?_⟩
    obtain⟨t,ht⟩:=QuotientAddGroup.mk_surjective p.2
    have hft:f p.1 (t:AddCircle (1:ℝ))=F p.1 t:=
     Function.Periodic.lift_coe (show Function.Periodic (F p.1) (1:ℝ) from hF_per p.1) t
    change dist (f p.1 p.2) aM < ε
    rw[←ht,hft,Real.dist_eq];exact hS p.1 t hp
  · rw[Metric.tendsto_nhds];intro ε hε
    obtain⟨S,hS⟩:=hF_top ε hε
    refine Filter.mem_comap.mpr ⟨Set.Ici S,Filter.Ici_mem_atTop S,fun p hp => ?_⟩
    obtain⟨t,ht⟩:=QuotientAddGroup.mk_surjective p.2
    have hft:f p.1 (t:AddCircle (1:ℝ))=F p.1 t:=
     Function.Periodic.lift_coe (show Function.Periodic (F p.1) (1:ℝ) from hF_per p.1) t
    change dist (f p.1 p.2) aP < ε
    rw[←ht,hft,Real.dist_eq];exact hS p.1 t hp
 refine⟨f,hsol,fun g hg => ?_⟩
 let G:ℝ→ℝ→ℝ:=fun s t=>OMA.S_mo_203729.cylinderLift g (s,t)
 have hG_bot:∀ ε > 0,∃ S:ℝ,∀ s t,s ≤ -S → |G s t-aM| < ε := fun ε hε => by
  obtain⟨V,hV,hVU⟩:=Filter.mem_comap.mp (Metric.tendsto_nhds.mp hg.2.2.1 ε hε)
  obtain⟨a,ha⟩:=Filter.mem_atBot_sets.mp hV
  exact⟨-a,fun s t hs=>by
   have hd:dist (g s (t:AddCircle (1:ℝ))) aM < ε := @hVU (s,(t:AddCircle (1:ℝ))) (ha s (by
     linarith))
   simpa[G,OMA.S_mo_203729.cylinderLift,Real.dist_eq] using hd⟩
 have hG_top:∀ ε > 0,∃ S:ℝ,∀ s t,S≤s → |G s t-aP| < ε := fun ε hε => by
  obtain⟨V,hV,hVU⟩:=Filter.mem_comap.mp (Metric.tendsto_nhds.mp hg.2.2.2 ε hε)
  obtain⟨a,ha⟩:=Filter.mem_atTop_sets.mp hV
  exact⟨a,fun s t hs=>by
   have:dist (g s (t:AddCircle (1:ℝ))) aP < ε := @hVU (s,(t:AddCircle (1:ℝ))) (ha s hs)
   simpa[G,OMA.S_mo_203729.cylinderLift,Real.dist_eq] using this⟩
 have hGF:G=F:=MO203729.z0z
  (hg.1.of_le (WithTop.coe_le_coe.mpr le_top)) (hF_sm.of_le (WithTop.coe_le_coe.mpr le_top))
  (fun s t=>by simp[G,OMA.S_mo_203729.cylinderLift]) hF_per
  hg.2.1 hF_pde hG_bot hG_top hF_bot hF_top
 ext s x
 obtain⟨t,rfl⟩:=QuotientAddGroup.mk_surjective x
 have hft:f s (t:AddCircle (1:ℝ))=F s t:=
  Function.Periodic.lift_coe (show Function.Periodic (F s) (1:ℝ) from hF_per s) t
 rw[hft,←hGF];rfl
