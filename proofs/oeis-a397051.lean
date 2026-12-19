import OMAStatements.S_oeis_a397051

-- Problem: A397051, primes in the decimal digit-sum sieve.
-- Credit: @wzwzwz9394
/- The proof compares digit sums over primes with the distribution over
   all integers, normalized separately in each residue class modulo 9.
   A two-dimensional sieve bounds the loss from pairs near the square
   root. The remaining central mass admits a comparison across lengths.
   Differences of cumulative prime counts give the required ratio.

   This file includes adapted sections (Apache 2.0) from
   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
   https://github.com/jyh/salt/tree/520c2ac8a6653427d746434001517b0e0d9d84f9
   with unused declarations omitted, explicit estimates and changes
   to imports, notation, attributes and proofs for this toolchain.
   The variable-frequency argument shares lemmas with our proof of
   A001101 (https://lefttosolve.com/r/110246). Background on digit sums:
   https://www.dmg.tuwien.ac.at/drmota/DMRcomp2.pdf
   The frequency grouping was inspired by the parity proof at
   https://github.com/lefttosolve2/open-math-agents/blob/691bc30d77ca1c749fffe7d0c127daec6f23e8a6/proofs/oeis-a397047.R1.H1.lean
   All required estimates are established in this file. -/

noncomputable section
-- Short names used throughout the estimates.
open _root_ renaming Real → RR, Nat → NN, Complex → CC, Int → ZZ, Finset → FS,
 mul_le_mul_of_nonneg_left → mulL, mul_le_mul_of_nonneg_right → mulR, mul_le_mul → mulLe,
 div_le_div_of_nonneg_right → divR, le_trans → leT, nsmul_eq_mul → nsmulEq, add_le_add → addLe,
 norm_nonneg → normNN, norm_mul → normM, pow_le_pow_left₀ → powL, pow_le_pow_right₀ → powR,
 norm_sum_le → normSum, le_of_eq → eqLe, le_div_iff₀ → leDiv, div_le_iff₀ → divLe, mul_comm → mulC,
 mul_assoc → mulA, abs_of_nonneg → absNN, mul_nonneg → mulNN, one_mul → oneM, mul_one → mul1,
 norm_pow → normP, le_self_pow₀ → lePow, sq_nonneg → sqNN, le_rfl → leR, pow_mul → powM,
 one_le_pow₀ → pow1, mul_div_assoc → mulDiv, smul_eq_mul → smulEq, pow_add → powA,
 div_mul_eq_mul_div → divMul, div_eq_mul_inv → divEq, mul_pow → mulP, pow_right_comm → powRC,
 div_le_div_iff₀ → divIff, le_of_mul_le_mul_right → leMulR, abs_nonneg → absN,
 one_div_le_one_div_of_le → invLe, le_mul_of_one_le_right → leMul1, mul_le_of_le_one_left → mulLe1,
 mul_le_mul_iff_right₀ → mulIffR, le_add_of_nonneg_left → leAddL, le_of_mul_le_mul_left → leMulL,
 norm_sub_le → normSub, norm_add_le → normAdd, div_nonneg → divNN, zero_lt_one → pos1,
 abs_eq_self → absEq, HasCompactSupport → HasCS, HasDerivAt → DerAt, ArithmeticFunction → ArFn,
 tendsto_natCast_atTop_atTop → castTop
open Filter renaming atTop → topF, Tendsto → Tends, eventually_ge_atTop → evGe,
 eventually_gt_atTop → evGt, eventually_of_mem → evMem, tendsto_add_atTop_nat → addTop
open Finset renaming mem_filter → memF, mem_range → memR, sum_congr → sumEq, sum_le_sum → sumLe,
 sum_le_sum_of_subset_of_nonneg → sumSubLe, sum_add_distrib → sumAdd, sum_sub_distrib → sumSub,
 mul_sum → mulS, sum_mul → sumM, sum_const → sumK, sum_comm → sumC, sum_filter → sumF,
 sum_le_card_nsmul → sumCard, sum_range_succ → sumSucc, sum_range_add → sumRA, card_range → cardR,
 card_le_card → cardLe, filter_subset → filtSub, mem_Icc → inIcc, mem_Ioc → inIoc, mem_Ico → inIco,
 mem_insert_of_mem → memIns, mem_insert_self → inIns, mem_image → inImg, mem_powerset → inPow,
 range → rng
open Nat renaming cast_nonneg → castNN, mul_le_mul_left → nMulL, mul_le_mul_right → nMulR,
 pow_le_pow_right → nPowR, pow_le_pow_left → nPowL, le_mul_of_pos_left → nLeMulL,
 le_mul_of_pos_right → nLeMulR, cast_ofNat → nCast, cast_pow → castP, le_div_iff_mul_le → nLeDiv,
 mod_lt → modLt, zero_lt_of_lt → nPos, le_of_dvd → dvdLe, cast_succ → castS, div_lt_iff_lt_mul → nDivLt,
 mul_div_cancel' → nMulDiv, prime_of_mem_primesLE → isPrime, div_le_self → divSelf,
 mod_eq_of_lt → modEq, cast_add → castA, mul_le_mul → nMulLe, card_Icc → nCard, mul_pos → nMulPos,
 le_succ → leSucc, le_add_right → nLeAdd, cast_sub → castSub, pos_of_ne_zero → nePos,
 div_le_div_right → nDivR, mul_comm → nMulC, cast_zero → cast0, le_of_lt_succ → ltSucc,
 gcd_dvd_right → gcdR, gcd_dvd_left → gcdL, div_mul_le_self → divMulLe, mod_add_div → modDiv,
 mem_primesLE → inPrimes, cast_one → cast1, cast_mul → castM, div_add_mod → divMod, zero_le → nNN
open Real renaming log → ln, sin → rSin, cos → rCos, log_natCast_nonneg → logNN, norm_eq_abs → rNorm,
 log_pow → logP, log_le_sub_one_of_pos → logSub, sq_sqrt → sqRoot, log_nonneg → lnNN, log_le_log → logLe,
 pi_pos → piPos, tendsto_log_atTop → logTop, sqrt_nonneg → rootNN, add_one_le_exp → leExp,
 log_two_gt_d9 → log2, sin_sq_add_cos_sq → trigSq, sqrt_le_sqrt → rootLe, exp_log → expLn,
 exp_nat_mul → expN
open Complex renaming norm_real → normR, normSq_eq_norm_sq → normSqEq, norm_conj → normConj,
 exp_nat_mul → cExpN, mul_conj → mulConj, norm_natCast → normNat, exp → cExp, ofReal_sum → cSum, I → iC,
 exp_add → cExpAdd, ofReal_natCast → ofNatR, ofReal_one → cOne, norm_exp → normExp
open ArithmeticFunction renaming vonMangoldt_nonneg → vmNN

-- PNT/PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
section
open Filter Topology

namespace Asymptotics

variable {E : Type*} [Norm E]

lemma _root_.Filter.Eventually.natCast {f:RR->Prop} (hf:∀ᶠx in topF,f x):
  ∀ᶠn:NN in topF,f n:=
 tendsto_natCast_atTop_atTop.eventually hf

lemma IsBigO.natCast {f g:RR->E} (h:f =O[topF] g):
  (fun n:NN=>f n) =O[topF] fun n:NN=>g n:=
 h.comp_tendsto castTop

end Asymptotics
end

-- PNT/PrimeNumberTheoremAnd/Sobolev.lean
section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace RR E] {n:NN}

structure CS (n:NN) (E:Type*) [NormedAddCommGroup E] [NormedSpace RR E] where
 toFun:RR->E
 h1:ContDiff RR n toFun
 h2:HasCS toFun

lemma CS.field_ext {a b:CS n E} (h:∀t,a.toFun t=b.toFun t):a=b:=by
 cases a
 cases b
 congr
 exact funext h

structure trunc extends (CS 2 RR) where
 h3:(Set.Icc (-1) (1)).indicator 1<=toFun
 h4:toFun<=Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n:NN) (E:Type*) [NormedAddCommGroup E] [NormedSpace RR E] where
 toFun:RR->E
 smooth:ContDiff RR n toFun
 integrable:∀⦃k⦄,k<=n->Integrable (iteratedDeriv k toFun)

abbrev W21:=W1 2 CC

section lemmas

def funscale {E:Type*} (g:RR->E) (R x:RR):E:=g (R⁻¹•x)

lemma contDiff_ofReal:ContDiff RR ∞ ofReal:=by
 have key x:DerAt ofReal 1 x:=hasDerivAt_id x |>.ofReal_comp
 have key':deriv ofReal=fun _=>1:=by ext x;exact (key x).deriv
 refine contDiff_infty_iff_deriv.mpr ⟨fun x=>(key x).differentiableAt,?_⟩
 simpa[key'] using contDiff_const

omit [NormedSpace RR E] in
lemma tendsto_funscale {f:RR->E} (hf:ContinuousAt f 0) (x:RR):
  Tends (fun R=>funscale f R x) topF (𝓝 (f 0)):=
 hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f:CS n E} {R x v:RR}

instance:CoeFun (CS n E) (fun _=>RR->E) where coe:=CS.toFun

instance:Coe (CS n RR) (CS n CC) where coe f:=⟨fun x=>f x,
 contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1,f.h2.comp_left (g:=ofReal) rfl⟩

def neg (f:CS n E):CS n E where
 toFun:=-f
 h1:=f.h1.neg
 h2:=by simpa[HasCS,tsupport] using f.h2

instance:Neg (CS n E) where neg:=neg

@[simp] lemma neg_apply {x:RR}:(-f) x=- (f x):=rfl

def smul (R:RR) (f:CS n E):CS n E:=⟨R•f,f.h1.const_smul R,f.h2.smul_left⟩

instance:HSMul RR (CS n E) (CS n E) where hSMul:=smul

@[simp] lemma smul_apply:(R•f) x=R•f x:=rfl

lemma continuous (f:CS n E):Continuous f:=f.h1.continuous

def deriv (f:CS (n+1) E):CS n E where
 toFun:=_root_.deriv f
 h1:=(contDiff_succ_iff_deriv.mp f.h1).2.2
 h2:=f.h2.deriv

lemma hasDerivAt (f:CS (n+1) E) (x:RR):DerAt f (f.deriv x) x:=
 (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f:CS (n+1) E}:(R•f).deriv=R•f.deriv:=by
 apply CS.field_ext;intro x;exact (f.hasDerivAt x |>.const_smul R).deriv

def scale (g:CS n E) (R:RR):CS n E:=by
 by_cases h:R=0
 ·exact ⟨0,contDiff_const,by simp[HasCS,tsupport]⟩
 ·refine ⟨fun x=>funscale g R x,?_,?_⟩
  ·exact g.h1.comp (contDiff_const_smul R⁻¹)
  ·exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f:CS (n+1) E}:(f.scale R).deriv=R⁻¹•f.deriv.scale R:=by
 apply CS.field_ext;intro v;by_cases hR:R=0
 ·simp[hR,scale,deriv]
 ·simp only[scale,hR,↓reduceDIte,smul_apply]
  exact ((f.hasDerivAt (R⁻¹•v)).scomp v
   (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f:CS (n+1) E}:
  (f.scale R).deriv v=R⁻¹•f.deriv (R⁻¹•v):=by
 rw[deriv_scale,smul_apply]
 by_cases hR:R=0<;>simp[hR,scale,funscale]

lemma hasDerivAt_scale (f:CS (n+1) E) (R x:RR):
  DerAt (f.scale R) (R⁻¹•_root_.deriv f (R⁻¹•x)) x:=by
 convert hasDerivAt (f.scale R) x;rw[deriv_scale'];rfl

lemma tendsto_scale (f:CS n E) (x:RR):Tends (fun R=>f.scale R x) topF (𝓝 (f 0)):=by
 apply (tendsto_funscale f.continuous.continuousAt x).congr'
 filter_upwards[eventually_ne_atTop 0] with R hR;simp[scale,hR]

lemma bounded:∃C,∀v,‖f v‖<=C:=by
 have ⟨x,hx⟩:=
  (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
 exact ⟨_,hx⟩

end CS

namespace trunc

instance:CoeFun trunc (fun _=>RR->RR) where coe f:=f.toFun

instance:Coe trunc (CS 2 RR) where coe:=trunc.toCS

lemma nonneg (g:trunc) (x:RR):0<=g x:=(Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g:trunc) (x:RR):g x<=1:=
 (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g:trunc):g =ᶠ[𝓝 0] 1:=by
 have:Set.Icc (-1) 1∈𝓝 (0:RR):=by apply Icc_mem_nhds<;>linarith
 exact evMem this (fun x hx=>le_antisymm (g.le_one x) (by simpa[hx] using g.h3 x))

@[simp] lemma zero_at {g:trunc}:g 0=1:=g.zero.eq_of_nhds

end trunc

namespace W1

instance:CoeFun (W1 n E) (fun _=>RR->E) where coe:=W1.toFun

lemma continuous (f:W1 n E):Continuous f:=f.smooth.continuous

lemma differentiable (f:W1 (n+1) E):Differentiable RR f:=
 f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g:RR->E} (hf:ContDiff RR n f) (hg:ContDiff RR n g):
  iteratedDeriv n (f-g)=iteratedDeriv n f-iteratedDeriv n g:=by
 induction n generalizing f g with
 |zero=>rfl
 |succ n ih=>
  have hf':ContDiff RR n (deriv f):=hf.iterate_deriv' n 1
  have hg':ContDiff RR n (deriv g):=hg.iterate_deriv' n 1
  have hfg:deriv (f-g)=deriv f-deriv g:=by
   ext x;apply deriv_sub
   ·exact (hf.differentiable (by simp)).differentiableAt
   ·exact (hg.differentiable (by simp)).differentiableAt
  simp_rw[iteratedDeriv_succ',←ih hf' hg',hfg]

def deriv (f:W1 (n+1) E):W1 n E where
 toFun:=_root_.deriv f
 smooth:=contDiff_succ_iff_deriv.mp f.smooth |>.2.2
 integrable k hk:=by
  simpa[iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f:W1 (n+1) E) (x:RR):DerAt f (f.deriv x) x:=
 f.differentiable.differentiableAt.hasDerivAt

def sub (f g:W1 n E):W1 n E where
 toFun:=f-g
 smooth:=f.smooth.sub g.smooth
 integrable k hk:=by
  have hf:ContDiff RR k f:=f.smooth.of_le (by simp[hk])
  have hg:ContDiff RR k g:=g.smooth.of_le (by simp[hk])
  simpa[iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance:Sub (W1 n E) where sub:=sub

lemma integrable_iteratedDeriv_Schwarz {f:𝓢(RR,CC)}:Integrable (iteratedDeriv n f):=by
 induction n generalizing f with
 |zero=>exact f.integrable
 |succ n ih=>simpa[iteratedDeriv_succ'] using! ih (f:=SchwartzMap.derivCLM RR CC f)

def of_Schwartz (f:𝓢(RR,CC)):W1 n CC where
 toFun:=f
 smooth:=f.smooth n
 integrable _ _:=integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f:W21}

def norm (f:RR->CC):RR:=
  (∫v,‖f v‖)+(4*π^2)⁻¹*(∫v,‖deriv (deriv f) v‖)

lemma norm_nonneg {f:RR->CC}:0<=norm f:=
 add_nonneg (integral_nonneg (fun t=>by simp))
  (mulNN (by positivity) (integral_nonneg (fun t=>by simp)))

instance:Norm W21 where norm:=norm ∘ W1.toFun

instance:Coe 𝓢(RR,CC) W21 where coe:=W1.of_Schwartz

def ofCS2 (f:CS 2 CC):W21:=by
 refine ⟨f,f.h1,fun k hk=>?_⟩;match k with
 |0=>exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
 |1=>simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
 |2=>simpa[iteratedDeriv_succ] using
  (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance:Coe (CS 2 CC) W21 where coe:=ofCS2

instance:HMul (CS 2 CC) W21 (CS 2 CC) where
 hMul g f:=⟨g*f,g.h1.mul f.smooth,g.h2.mul_right⟩

instance:HMul (CS 2 RR) W21 (CS 2 CC) where hMul g f:=(g:CS 2 CC)*f

lemma hf (f:W21):Integrable f:=f.integrable zero_le_two

lemma hf' (f:W21):Integrable (deriv f):=by
 simpa[iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f:W21):Integrable (deriv (deriv f)):=by
 simpa[iteratedDeriv_succ] using f.integrable leR

end W21

lemma W21_approximation (f:W21) (g:trunc):
  Tends (fun R=>‖f-(g.scale R*f:W21)‖) topF (𝓝 0):=by

 let f':=f.deriv
 let f'':=f'.deriv
 let g':=(g:CS 2 RR).deriv
 let g'':=g'.deriv
 let h R v:=1-g.scale R v
 let h' R:=- (g.scale R).deriv
 let h'' R:=- (g.scale R).deriv.deriv

 have ch {R}:Continuous (fun v=>(h R v:CC)):=
  continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
 have ch' {R}:Continuous (fun v=>(h' R v:CC)):=continuous_ofReal.comp (CS.continuous _)
 have ch'' {R}:Continuous (fun v=>(h'' R v:CC)):=continuous_ofReal.comp (CS.continuous _)
 have dh R v:DerAt (h R) (h' R v) v:=by
  convert! CS.hasDerivAt_scale (g:CS 2 RR) R v |>.const_sub 1 using 1
  simp[h',CS.deriv_scale',show g.deriv.toFun=deriv g.toFun from rfl]
 have dh' R v:DerAt (h' R) (h'' R v) v:=((g.scale R).deriv.hasDerivAt v).neg
 have hh1 R v:|h R v|<=1:=by
  by_cases hR:R=0<;>
   simp only[CS.scale,funscale,smulEq,hR,↓reduceDIte,Pi.zero_apply,sub_zero,
    abs_one,le_refl,h]
  rw[abs_le];constructor<;>
  linarith[g.le_one (R⁻¹*v),g.nonneg (R⁻¹*v)]
 have vR v:Tends (fun R:RR=>v*R⁻¹) topF (𝓝 0):=by
  simpa using tendsto_inv_atTop_zero.const_mul v

 convert_to Tends (fun R=>W21.norm (fun v=>h R v*f v)) topF (𝓝 0)
 ·ext R;change W21.norm _=_;congr;ext v;simp[h,sub_mul];rfl
 rw[show (0:RR)=0+((4*π^2)⁻¹:RR)*0 by simp]
 refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

 ·let F R v:=‖h R v*f v‖
  have eh v:∀ᶠR in topF,h R v=0:=by
   filter_upwards[(vR v).eventually g.zero,eventually_ne_atTop 0] with R hR hR'
   simp[h,hR,CS.scale,hR',funscale,mulC R⁻¹]
  have e1:∀ᶠ(n:RR) in topF,AEStronglyMeasurable (F n) volume:=by
   apply Eventually.of_forall;intro R
   exact (ch.mul f.continuous).norm.aestronglyMeasurable
  have e2:∀ᶠ(n:RR) in topF,∀ᵐ (a:RR),‖F n a‖<=‖f a‖:=by
   apply Eventually.of_forall;intro R
   apply Eventually.of_forall;intro v
   simpa[F] using mulLe (hh1 R v) leR (by simp) zero_le_one
  have e4:∀ᵐ (a:RR),Tends (fun n=>F n a) topF (𝓝 0):=by
   apply Eventually.of_forall;intro v
   apply tendsto_nhds_of_eventually_eq;filter_upwards[eh v] with R hR;simp[F,hR]
  simpa[F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

 ·let F R v:=‖h'' R v*f v+2*h' R v*f' v+h R v*f'' v‖
  convert_to Tends (fun R=>∫(v:RR),F R v) topF (𝓝 0)
  ·have this R v:
    deriv (deriv (fun v=>h R v*f v)) v=
     h'' R v*f v+2*h' R v*f' v+h R v*f'' v:=by
    have df v:DerAt f (f' v) v:=f.hasDerivAt v
    have df' v:DerAt f' (f'' v) v:=f'.hasDerivAt v
    have l3 v:DerAt (fun v=>h R v*f v) (h' R v*f v+h R v*f' v) v:=
     (dh R v).ofReal_comp.mul (df v)
    have l5:DerAt (fun v=>h' R v*f v) (h'' R v*f v+h' R v*f' v) v:=
     (dh' R v).ofReal_comp.mul (df v)
    have l7:DerAt (fun v=>h R v*f' v) (h' R v*f' v+h R v*f'' v) v:=
     (dh R v).ofReal_comp.mul (df' v)
    have d1:deriv (fun v=>h R v*f v)=fun v=>h' R v*f v+h R v*f' v:=
     funext (fun v=>(l3 v).deriv)
    rw[d1];convert! (l5.add l7).deriv using 1;ring
   simp_rw[this,F]

  have ⟨c1,mg'⟩:=g'.bounded
  have ⟨c2,mg''⟩:=g''.bounded
  let bound v:=c2*‖f v‖+2*c1*‖f' v‖+‖f'' v‖
  have e1:∀ᶠ(n:RR) in topF,AEStronglyMeasurable (F n) volume:=by
   apply Eventually.of_forall;intro R;apply (Continuous.norm ?_).aestronglyMeasurable
   exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
    (ch.mul f.deriv.deriv.continuous)
  have e2:∀ᶠR in topF,∀ᵐ (a:RR),‖F R a‖<=bound a:=by
   have hc1:∀ᶠR in topF,∀v,|h' R v|<=c1:=by
    filter_upwards[evGe 1] with R hR v
    have hR':R≠0:=by linarith
    have:0<=R:=by linarith
    simp only[CS.deriv_scale,CS.neg_apply,CS.smul_apply,smulEq,abs_neg,abs_mul,
     abs_inv,abs_eq_self.mpr this,ge_iff_le,h']
    simp only[CS.scale,hR',↓reduceDIte,funscale,smulEq]
    convert_to _<=c1*1
    ·simp
    ·rw[mulC]
     apply mulLe (mg' _)
      (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
     exact (absN _).trans (mg' 0)
   have hc2:∀ᶠR in topF,∀v,|h'' R v|<=c2:=by
    filter_upwards[evGe 1] with R hR v
    have e1:0<=R:=by linarith
    have e2:R⁻¹<=1:=inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
    have e3:R≠0:=by linarith
    simp only[CS.deriv_scale,CS.deriv_smul,CS.neg_apply,CS.smul_apply,smulEq,abs_neg,
     abs_mul,abs_inv,abs_eq_self.mpr e1,ge_iff_le,h'']
    convert_to _<=1*(1*c2)
    ·simp
    apply mulLe e2 ?_ (by positivity) zero_le_one
    apply mulLe e2 ?_ (by positivity) zero_le_one
    simp only[CS.scale,e3,↓reduceDIte,funscale,smulEq];apply mg''
   filter_upwards[hc1,hc2] with R hc1 hc2
   apply Eventually.of_forall;intro v;specialize hc1 v;specialize hc2 v
   simp only[F,bound,norm_norm]
   refine (normAdd _ _).trans ?_;apply addLe
   ·refine (normAdd _ _).trans ?_;apply addLe<;>simp only[Complex.norm_mul,
    Complex.norm_ofNat,norm_real,norm_eq_abs]<;>gcongr
   ·simpa using mulLe (hh1 R v) leR (by simp) zero_le_one
  have e3:Integrable bound volume:=
   (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
  have e4:∀ᵐ (a:RR),Tends (fun n=>F n a) topF (𝓝 0):=by
   apply Eventually.of_forall;intro v
   have evg':g' =ᶠ[𝓝 0] 0:=by convert! ←g.zero.deriv;exact deriv_const' _
   have evg'':g'' =ᶠ[𝓝 0] 0:=by convert! ←evg'.deriv;exact deriv_const' _
   refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
   ·have eh'' v:∀ᶠR in topF,h'' R v=0:=by
     filter_upwards[(vR v).eventually evg'',eventually_ne_atTop 0] with R hR hR'
     simp only[CS.deriv_scale,CS.deriv_smul,CS.neg_apply,CS.smul_apply,smulEq,
      neg_eq_zero,mul_eq_zero,inv_eq_zero,hR',false_or,h'']
     simp only[CS.scale,hR',↓reduceDIte,funscale,smulEq,mulC R⁻¹]
     exact hR
    apply tendsto_nhds_of_eventually_eq
    filter_upwards[eh'' v] with R hR;simp[hR]
   ·have eh' v:∀ᶠR in topF,h' R v=0:=by
     filter_upwards[(vR v).eventually evg'] with R hR
     simp[g'] at hR
     simp[h',CS.deriv_scale',mulC R⁻¹,hR]
    apply tendsto_nhds_of_eventually_eq
    filter_upwards[eh' v] with R hR;simp[hR]
   ·simpa[h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
  simpa[F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end

-- PNT/PrimeNumberTheoremAnd/Fourier.lean
section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
 SchwartzMap VectorFourier BigOperators

local instance {E:Type*}:Coe (E->RR) (E->CC):=⟨fun f n=>f n⟩

section lemmas

@[simp]
lemma nnnorm_eq_of_mem_circle (z:Circle):‖z.val‖₊=1:=
 NNReal.coe_eq_one.mp (by simp[Circle.norm_coe])

@[simp]
lemma nnnorm_circle_smul (z:Circle) (s:CC):‖z•s‖₊=‖s‖₊:=by
 simp[show z•s=z.val*s from rfl]

def e (u:RR):RR →ᵇ CC where
 toFun v:=𝐞 (-v*u)
 map_bounded':=
  ⟨2,fun x y=>(dist_le_norm_add_norm _ _).trans (by simp[Circle.norm_coe,one_add_one_eq_two])⟩

@[simp] lemma e_apply (u:RR) (v:RR):e u v=𝐞 (-v*u):=rfl

@[simp] lemma F_neg {f:RR->CC} {u:RR}:𝓕 (fun x=>-f x) u=- 𝓕 f u:=by
 simp[fourier_eq,integral_neg]

@[simp] lemma F_add {f g:RR->CC} (hf:Integrable f) (hg:Integrable g) (x:RR):
  𝓕 (fun x=>f x+g x) x=𝓕 f x+𝓕 g x:=by
 have:Continuous fun p:RR×RR=>((innerₗ RR) p.1) p.2:=continuous_inner
 have:=fourierIntegral_add continuous_fourierChar this hf hg
 exact congr_fun this x

@[simp] lemma F_sub {f g:RR->CC} (hf:Integrable f) (hg:Integrable g) (x:RR):
  𝓕 (fun x=>f x-g x) x=𝓕 f x-𝓕 g x:=by
 simpa[sub_eq_add_neg,Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f:RR->CC} {c:CC} {u:RR}:
  𝓕 (fun x=>c*f x) u=c*𝓕 f u:=by
 exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

lemma fourierIntegral_self_add_deriv_deriv (f:W21) (u:RR):
  (1+u^2)*𝓕 (f:RR->CC) u=
   𝓕 (fun u:RR=>(f u-(1/(4*π^2))*deriv^[2] f u:CC)) u:=by
 have l1:Integrable (fun x=>(((π:CC)^2)⁻¹*4⁻¹)*deriv (deriv f) x):=by
  apply Integrable.const_mul;simpa[iteratedDeriv_succ] using f.integrable leR
 have l4:Differentiable RR f:=f.differentiable
 have l5:Differentiable RR (deriv f):=f.deriv.differentiable
 simp[f.hf,l1,add_mul,Real.fourier_deriv f.hf' l5 f.hf'',Real.fourier_deriv f.hf l4 f.hf']
 field_simp[pi_ne_zero];ring_nf;simp

@[simp] lemma deriv_ofReal:deriv ofReal=fun _=>1:=by
 ext x;exact ((hasDerivAt_id x).ofReal_comp).deriv

end

-- PNT/PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
section
namespace Function

variable {α:Type*} [Zero α]

end Function
end

-- PNT/PrimeNumberTheoremAnd/SmoothExistence.lean
section
-- Adapted from AlexKontorovich/PrimeNumberTheoremAnd at 55270df807213fc3584523d09e0311d7dc073ff5.
-- This copy omits LeanArchitect documentation and unrelated incomplete decay lemmas.

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d:RR} (h1:a<b) (h3:c<d):
  ∃Ψ:RR->RR,(ContDiff RR ∞ Ψ)∧(HasCS Ψ)∧
  Set.indicator (Set.Icc b c) 1<=Ψ∧Ψ<=Set.indicator (Set.Ioo a d) 1∧
  (Function.support Ψ=Set.Ioo a d):=by
 have:=exists_contMDiff_zero_iff_one_iff_of_isClosed (n:=⊤)
  (modelWithCornersSelf RR RR) (s:=Set.Iic a∪Set.Ici d) (t:=Set.Icc b c)
  (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
  (by
   simp_rw[Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
    Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
    and_imp,imp_false,not_le,Set.mem_Ici]
   constructor<;>intros<;>linarith)
 have ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩:=this
 simp only[Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at*
 use Ψ
 simp only[range_subset_iff,mem_Icc] at hΨrange
 refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
 ·apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc a d) isCompact_Icc
  simp only[Function.support_subset_iff,ne_eq,mem_Icc,←hΨ0,not_or]
  bound
 ·apply Set.indicator_le'
  ·intro x hx
   rw[hΨ1 x |>.mp,Pi.one_apply]
   simpa using hx
  ·exact fun x _=>(hΨrange x).1
 ·intro x
  apply Set.le_indicator_apply
  ·exact fun _=>(hΨrange x).2
  ·intro hx
   rw[←hΨ0 x |>.mp]
   simpa[-not_and,mem_Ioo,not_and_or,not_lt] using hx
 ·ext x
  simp only[Function.mem_support,ne_eq,mem_Ioo,←hΨ0,not_or,not_le]

end

-- PNT/PrimeNumberTheoremAnd/Wiener.lean
section
-- Adapted from AlexKontorovich/PrimeNumberTheoremAnd at 55270df807213fc3584523d09e0311d7dc073ff5.
-- This copy omits LeanArchitect documentation and unrelated incomplete decay lemmas.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
 Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n:NN} {A a b c d u x y t σ':RR} {ψ Ψ:RR->CC} {F G:CC->CC} {f:NN->CC} {𝕜:Type}
 [RCLike 𝕜]


def nterm (f:NN->CC) (σ':RR) (n:NN):RR:=if n=0 then 0 else ‖f n‖/n^σ'

lemma nterm_eq_norm_term {f:NN->CC}:nterm f σ' n=‖term f σ' n‖:=by
 by_cases h:n=0<;>simp[nterm,term,h]

lemma norm_term_eq_nterm_re (s:CC):
  ‖term f s n‖=nterm f (s.re) n:=by
 simp only[nterm,term,apply_ite (‖·‖),norm_zero,norm_div]
 apply ite_congr rfl (fun _=>rfl)
 intro h
 congr
 refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (hσ:1<σ'):
  ∑'i,(‖term f σ' i‖₊:ENNReal)≠⊤:=by
 simp_rw[ENNReal.tsum_coe_ne_top_iff_summable_coe,←norm_toNNReal]
 norm_cast
 apply Summable.toNNReal
 convert hf σ' hσ with i
 simp[nterm_eq_norm_term]

instance instMeasurableSpace:MeasurableSpace Circle:=
 inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace:BorelSpace Circle:=
 inferInstanceAs <| BorelSpace <| Subtype (·∈Metric.sphere (0:CC) 1)

lemma first_fourier_aux1 (hψ:AEMeasurable ψ) {x:RR} (n:NN):AEMeasurable fun (u:RR)=>
  (‖fourierChar (-(u*((1:RR)/((2:RR)*π)*(n/x).log)))•ψ u‖ₑ:ENNReal):=by
 fun_prop

lemma first_fourier_aux2a:
  (2:CC)*π*-(y*(1/(2*π)*ln ((n)/x)))=-(y*((n)/x).log):=by
 calc
  _=-(y*(((2:CC)*π)/(2*π)*ln ((n)/x))):=by ring
  _=_:=by rw[div_self (by norm_num),oneM]

lemma first_fourier_aux2 (hx:0<x) (n:NN):
  term f σ' n*𝐞 (-(y*(1/(2*π)*ln (n/x))))•ψ y=
  term f (σ'+y*I) n•(ψ y*x^(y*I)):=by
 by_cases hn:n=0
 ·simp[term,hn]
 simp only[term,hn,↓reduceIte]
 calc
  _=(f n*(cexp ((2*π*-(y*(1/(2*π)*ln (n/x))))*I)/
    ↑((n:RR)^σ')))•ψ y:=by
   rw[Circle.smul_def,fourierChar_apply,ofReal_cpow (by norm_num)]
   simp only[one_div,mul_inv_rev,mul_neg,ofReal_neg,ofReal_mul,ofReal_ofNat,ofReal_inv,
    neg_mul,smulEq,ofReal_natCast]
   ring
  _=(f n*(x^(y*I)/n^(σ'+y*I)))•ψ y:=by
   congr 2
   have l1:0<(n:RR):=by simpa using Nat.pos_iff_ne_zero.mpr hn
   have l2:(x:CC)≠0:=by simp[hx.ne.symm]
   have l3:(n:CC)≠0:=by simp[hn]
   rw[Real.rpow_def_of_pos l1,Complex.cpow_def_of_ne_zero l2,Complex.cpow_def_of_ne_zero l3]
   push_cast
   simp_rw[←Complex.exp_sub]
   congr 1
   rw[first_fourier_aux2a,Real.log_div l1.ne.symm hx.ne.symm]
   push_cast
   rw[Complex.ofReal_log hx.le]
   ring
  _=_:=by simp;group

lemma first_fourier (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hsupp:Integrable ψ) (hx:0<x) (hσ:1<σ'):
  ∑'n:NN,term f σ' n*(𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x)))=
  ∫t:RR,LSeries f (σ'+t*I)*ψ t*x^(t*I):=by

 calc
  _=∑'n,term f σ' n*∫(v:RR),𝐞 (-(v*((1:RR)/
    ((2:RR)*π)*ln (n/x))))•ψ v:=by
   simp only[Real.fourier_eq]
   simp only[one_div,mul_inv_rev,RCLike.inner_apply',conj_trivial]
  _=∑'n,∫(v:RR),term f σ' n*𝐞 (-(v*((1:RR)/
    ((2:RR)*π)*ln (n/x))))•ψ v:=by
   simp[integral_const_mul]
  _=∫(v:RR),∑'n,term f σ' n*𝐞 (-(v*((1:RR)/
    ((2:RR)*π)*ln (n/x))))•ψ v:=by
   refine (integral_tsum ?_ ?_).symm
   ·refine fun _=>AEMeasurable.aestronglyMeasurable ?_
    have:=hsupp.aemeasurable
    fun_prop
   ·simp only[enorm_mul]
    simp_rw[lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
    calc
     _=(∑'(i:NN),‖term f σ' i‖ₑ)*∫⁻ (a:RR),‖ψ a‖ₑ ∂volume:=by
      simp[ENNReal.tsum_mul_right,enorm_eq_nnnorm]
     _≠⊤:=ENNReal.mul_ne_top (hf_coe1 hf hσ)
      (ne_top_of_lt hsupp.2)
  _=_:=by
   congr 1;ext y
   simp_rw[mulA (LSeries _ _),←smulEq (a:=(LSeries _ _)),LSeries]
   rw[←Summable.tsum_smul_const]
   ·simp_rw[first_fourier_aux2 hx]
   ·apply Summable.of_norm
    convert hf σ' hσ with n
    rw[norm_term_eq_nterm_re]
    simp

lemma second_fourier_integrable_aux1a (hσ:1<σ'):
  IntegrableOn (fun (x:RR)=>cexp (-((x:CC)*((σ':CC)-1)))) (Ici (-ln x)):=by
 norm_cast
 suffices IntegrableOn (fun (x:RR)=>(rexp (-(x*(σ'-1))))) (Ici (-x.log)) _ from this.ofReal
 simp_rw[fun (a x:RR)=>(by ring:-(x*a)=-a*x)]
 rw[integrableOn_Ici_iff_integrableOn_Ioi]
 apply exp_neg_integrableOn_Ioi
 linarith

lemma second_fourier_integrable_aux1 (hcont:Measurable ψ) (hsupp:Integrable ψ) (hσ:1<σ'):
  let ν:Measure (RR×RR):=(volume.restrict (Ici (-ln x))).prod volume
  Integrable (Function.uncurry fun (u:RR) (a:RR)=>((rexp (-u*(σ'-1))):CC)•
  (𝐞 (Multiplicative.ofAdd (-(a*(u/(2*π))))):CC)•ψ a) ν:=by
 intro ν
 constructor
 ·apply Measurable.aestronglyMeasurable

  change Measurable (Function.uncurry fun (u:RR) (a:RR)=>((rexp (-u*(σ'-1))):CC)•
   (𝐞 (-(a*(u/(2*π)))):CC)•ψ a)
  simp only[neg_mul,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_sub,ofReal_one,smulEq]
  fun_prop
 ·let f1:RR->ENNReal:=fun a1=>‖cexp (-(↑a1*(↑σ'-1)))‖ₑ
  let f2:RR->ENNReal:=fun a2=>‖ψ a2‖ₑ
  suffices ∫⁻ (a:RR×RR),f1 a.1*f2 a.2 ∂ν<⊤ by
   simpa[hasFiniteIntegral_iff_enorm,enorm_eq_nnnorm,Function.uncurry]
  refine (lintegral_prod_mul ?_ ?_).trans_lt ?_<;>try fun_prop
  exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ:1<σ'):
  IntegrableOn (fun (u:RR)=>cexp ((1-↑σ'-↑t*I)*↑u)) (Ioi (-ln x)):=by
 refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
 suffices IntegrableOn (fun a=>rexp (-(σ'-1)*a)) (Ioi (-x.log)) _ by simpa[normExp]
 apply exp_neg_integrableOn_Ioi
 linarith

lemma second_fourier_aux (hx:0<x):
  -(cexp (-((1-↑σ'-↑t*I)*↑(ln x)))/(1-↑σ'-↑t*I))=
  ↑(x^(σ'-1))*(↑σ'+↑t*I-1)⁻¹*↑x^(↑t*I):=by
 calc
  _=cexp (↑(ln x)*((↑σ'-1)+↑t*I))*(↑σ'+↑t*I-1)⁻¹:=by
   rw[←div_neg];ring_nf
  _=(x^((↑σ'-1)+↑t*I))*(↑σ'+↑t*I-1)⁻¹:=by
   rw[Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)),Complex.ofReal_log hx.le]
  _=(x^((σ':CC)-1))*(x^(↑t*I))*(↑σ'+↑t*I-1)⁻¹:=by
   rw[Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
  _=_:=by rw[ofReal_cpow hx.le];push_cast;ring

lemma second_fourier (hcont:Measurable ψ) (hsupp:Integrable ψ)
  {x σ':RR} (hx:0<x) (hσ:1<σ'):
  ∫u in Ici (-log x),Real.exp (-u*(σ'-1))*𝓕 (ψ:RR->CC) (u/(2*π))=
  (x^(σ'-1):RR)*∫t,(1/(σ'+t*I-1))*ψ t*x^(t*I) ∂ volume:=by

 conv in ↑(rexp _)*_=>{ rw[Real.fourier_real_eq,←smulEq,←integral_smul] }
 rw[MeasureTheory.integral_integral_swap]
 swap
 ·exact second_fourier_integrable_aux1 hcont hsupp hσ
 rw[←integral_const_mul]
 congr 1;ext t
 dsimp[Real.fourierChar,Circle.exp]

 simp_rw[mul_smul_comm,←smul_mul_assoc,integral_mul_const]
 rw[fun (a b d:CC)=>show a*(b*(ψ t)*d)=(a*b*d)*ψ t by ring]
 congr 1
 conv=>
  lhs
  enter [2]
  ext a
  erw [AddChar.coe_mk,Submonoid.mk_smul,smulEq]
 push_cast
 simp_rw[←cExpAdd]
 have (u:RR):
   2*↑π*-(↑t*(↑u/(2*↑π)))*I+-↑u*(↑σ'-1)=(1-σ'-t*I)*u:=calc
  _=-↑u*(↑σ'-1)+(2*↑π)/(2*↑π)*-(↑t*↑u)*I:=by ring
  _=-↑u*(↑σ'-1)+1*-(↑t*↑u)*I:=by rw[div_self (by norm_num)]
  _=_:=by ring
 simp_rw[this]
 let c:CC:=(1-↑σ'-↑t*I)
 have:c≠0:=by simp[Complex.ext_iff,c,sub_ne_zero.mpr hσ.ne]
 let f' (u:RR):=cexp (c*u)
 let f:=fun (u:RR)=>(f' u)/c
 have hderiv:∀u∈Ici (-ln x),DerAt f (f' u) u:=by
  intro u _
  rw[show f' u=cexp (c*u)*(c*1)/c by simp only[f'];field_simp]
  exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
 have hf:Tends f topF (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  suffices Tends (fun (x:RR)=>‖cexp (c*↑x)‖/‖c‖) topF (𝓝 (0/‖c‖)) by
   simpa[f,f'] using this
  apply Tends.div_const
  suffices Tends (·*(1-σ')) topF atBot by simpa[normExp,mulC (1-σ'),c]
  exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h=>h
 rw[integral_Ici_eq_integral_Ioi,
  integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
 simpa[f,f'] using second_fourier_aux hx

lemma one_add_sq_pos (u:RR):0<1+u^2:=zero_lt_one.trans_le (by simpa using sqNN u)

lemma decay_bounds_key (f:W21) (u:RR):‖𝓕 (f:RR->CC) u‖<=‖f‖*(1+u^2)⁻¹:=by
 have l1:0<1+u^2:=one_add_sq_pos _
 have l2:1+u^2=‖(1:CC)+u^2‖:=by
  norm_cast;simp only[rNorm,abs_eq_self.2 l1.le]
 have l3:‖1/((4:CC)*↑π^2)‖<=(4*π^2)⁻¹:=by simp
 have key:=fourierIntegral_self_add_deriv_deriv f u
 simp only[Function.iterate_succ _ 1,Function.iterate_one,Function.comp_apply] at key
 rw[F_sub f.hf (f.hf''.const_mul (1/(4*↑π^2)))] at key
 rw[←divEq,leDiv l1,mulC,l2,←normM,key,sub_eq_add_neg]
 apply normAdd _ _ |>.trans
 change _<=W21.norm _
 rw[norm_neg,F_mul,normM,W21.norm]
 gcongr<;>apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ:W21):
  ∃C:RR,∀u,‖𝓕 (ψ:RR->CC) u‖<=C/(1+u^2):=by
 simpa only[divEq] using ⟨_,decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ:W21):Continuous (𝓕 (ψ:RR->CC)):=
 VectorFourier.fourierIntegral_continuous continuous_fourierChar
  (by simp only[innerₗ_apply_apply,RCLike.inner_apply',conj_trivial,continuous_mul])
  ψ.hf

lemma W21.integrable_fourier (ψ:W21) (hc:c≠0):
  Integrable fun u=>𝓕 (ψ:RR->CC) (u/c):=by
 have l1 (C):Integrable (fun u=>C/(1+(u/c)^2)) volume:=by
  simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
 have l2:AEStronglyMeasurable (fun u=>𝓕 (ψ:RR->CC) (u/c)) volume:=by
  exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
 have ⟨C,h⟩:=decay_bounds_cor ψ
 apply @Integrable.mono' RR CC _ volume _ _ (fun u=>C/(1+(u/c)^2)) (l1 C) l2 ?_
 apply Eventually.of_forall (fun x=>h _)

lemma continuous_LSeries_aux (hf:Summable (nterm f σ')):
  Continuous fun x:RR=>LSeries f (σ'+x*I):=by

 have l1 i:Continuous fun x:RR=>term f (σ'+x*I) i:=by
  by_cases h:i=0
  ·simpa[h] using continuous_const
  ·simpa[h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp[h]))
    (fun x=>by simp[h])
 have l2 n (x:RR):‖term f (σ'+x*I) n‖=nterm f σ' n:=by
  by_cases h:n=0
  ·simp[h,nterm]
  ·simp[h,nterm,cpow_add _ _ (Nat.cast_ne_zero.mpr h),
    Complex.norm_natCast_cpow_of_pos (nePos h)]
 exact continuous_tsum l1 hf (fun n x=>eqLe (l2 n x))

lemma limiting_fourier_aux (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re})
  (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (ψ:CS 2 CC) (hx:1<=x) (σ':RR)
  (hσ':1<σ'):
  ∑'n,term f σ' n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
  A*(x^(1-σ'):RR)*∫u in Ici (- log x),rexp (-u*(σ'-1))*𝓕 (ψ:RR->CC)
   (u/(2*π))=∫t:RR,G (σ'+t*I)*ψ t*x^(t*I):=by
 have hint:Integrable ψ:=ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
 have l3:0<x:=zero_lt_one.trans_le hx
 have l1 (σ') (hσ':1<σ'):=first_fourier hf hint l3 hσ'
 have l2 (σ') (hσ':1<σ'):=second_fourier ψ.h1.continuous.measurable hint l3 hσ'
 have l8:Continuous fun t:RR=>(x:CC)^(t*I):=
  continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp[l3])
 have l6:Continuous fun t:RR=>LSeries f (↑σ'+↑t*I)*ψ t*↑x^(↑t*I):=by
  apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
 have l4:Integrable fun t:RR=>LSeries f (↑σ'+↑t*I)*ψ t*↑x^(↑t*I):=by
  exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
 have e2 (u:RR):σ'+u*I-1≠0:=by
  intro h;have:=congr_arg Complex.re h;simp at this;linarith
 have l7:Continuous fun a=>A*↑(x^(1-σ'))*(↑(x^(σ'-1))*
   (1/(σ'+a*I-1)*ψ a*x^(a*I))):=by
  simp only[one_div,←mulA]
  refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
  fun_prop
 have l5:Integrable fun a=>A*↑(x^(1-σ'))*(↑(x^(σ'-1))*
   (1/(σ'+a*I-1)*ψ a*x^(a*I))):=by
  apply l7.integrable_of_hasCompactSupport
  exact ψ.h2.mul_left.mul_right.mul_left.mul_left

 simp_rw[l1 σ' hσ',l2 σ' hσ',←integral_const_mul,←integral_sub l4 l5]
 apply integral_congr_ae
 apply Eventually.of_forall
 intro u
 have e1:1<((σ':CC)+(u:CC)*I).re:=by simp[hσ']
 simp_rw[hG' e1,sub_mul,←mulA]
 simp only[one_div,sub_right_inj,mul_eq_mul_right_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq,
  mul_eq_zero,I_ne_zero,or_false]
 left;left
 field_simp[e2]
 norm_cast
 simp[mulA,←rpow_add l3]

section nabla

variable {α E:Type*} [OfNat α 1] [Add α] [Sub α] {u:α->CC}

def cumsum [AddCommMonoid E] (u:NN->E) (n:NN):E:=∑i∈rng n,u i

def nabla [Sub E] (u:α->E) (n:α):E:=u (n+1)-u n

def nnabla [Sub E] (u:α->E) (n:α):E:=u n-u (n+1)

def shift (u:α->E) (n:α):E:=u (n+1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u:NN->E}:cumsum u 0=0:=by simp[cumsum]

lemma cumsum_succ [AddCommMonoid E] {u:NN->E} (n:NN):
  cumsum u (n+1)=cumsum u n+u n:=by
 simp[cumsum,sumSucc]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u:NN->E}:nabla (cumsum u)=u:=by
 ext n;simp[nabla,cumsum,Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u:NN->E}:-(cumsum u)=cumsum (-u):=
 funext (fun n=>by simp[cumsum])

lemma cumsum_nonneg {u:NN->RR} (hu:0<=u):0<=cumsum u:=
 fun _=>Finset.sum_nonneg (fun i _=>hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u:α->E}:-(nabla u)=nnabla u:=by ext n;simp[nabla,nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u:α->E} {c:E}:nabla (fun n=>c*u n)=c•nabla u:=by
 ext n;simp[nabla,mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u:α->E} {c:E}:
  nnabla (fun n=>c*u n)=c•nnabla u:=by
 ext n;simp[nnabla,mul_sub]

end nabla

lemma Finset.sum_shift_front {E:Type*} [Ring E] {u:NN->E} {n:NN}:
  cumsum u (n+1)=u 0+cumsum (shift u) n:=by
 simp_rw[add_comm n,cumsum,sum_range_add,sum_range_one,add_comm 1];rfl

lemma Finset.sum_shift_back {E:Type*} [Ring E] {u:NN->E} {n:NN}:
  cumsum u (n+1)=cumsum u n+u n:=by
 simp[cumsum,Finset.range_add_one,add_comm]

lemma Finset.sum_shift_back' {E:Type*} [Ring E] {u:NN->E}:
  shift (cumsum u)=cumsum u+u:=by
 ext n;apply Finset.sum_shift_back

lemma summation_by_parts {E:Type*} [Ring E] {a A b:NN->E} (ha:a=nabla A) {n:NN}:
  cumsum (a*b) (n+1)=A (n+1)*b n-A 0*b 0-
  cumsum (shift A*fun i=>(b (i+1)-b i)) n:=by
 have l1:∑x∈rng (n+1),A (x+1)*b x=∑x∈rng n,
   A (x+1)*b x+A (n+1)*b n:=
  Finset.sum_shift_back
 have l2:∑x∈rng (n+1),A x*b x=A 0*b 0+∑x∈rng n,
   A (x+1)*b (x+1):=
  Finset.sum_shift_front
 simp only[cumsum,ha,Pi.mul_apply,nabla,sub_mul,sumSub,l1,l2,shift,
  mul_sub]
 abel

lemma summation_by_parts' {E:Type*} [Ring E] {a b:NN->E} {n:NN}:
  cumsum (a*b) (n+1)=cumsum a (n+1)*b n-cumsum (shift (cumsum a)*nabla b) n:=by
 simpa using! summation_by_parts (a:=a) (b:=b) (A:=cumsum a) (by simp)

lemma summation_by_parts'' {E:Type*} [Ring E] {a b:NN->E}:
  shift (cumsum (a*b))=shift (cumsum a)*b-cumsum (shift (cumsum a)*nabla b):=by
 ext n;apply summation_by_parts'

lemma summable_iff_bounded {u:NN->RR} (hu:0<=u):
  Summable u↔BoundedAtFilter topF (cumsum u):=by
 have l1:(cumsum u =O[topF] 1)↔_:=isBigO_one_nat_atTop_iff
 have l2 n:‖cumsum u n‖=cumsum u n:=by simpa using cumsum_nonneg hu n
 simp only[BoundedAtFilter,l1,l2]
 constructor<;>intro ⟨C,h1⟩
 ·exact ⟨C,fun n=>sum_le_hasSum _ (fun i _=>hu i) h1⟩
 ·exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v:NN->RR} (h:u =ᶠ[topF] v) (hu:Summable v):
  Summable u:=
 summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v:NN->RR} (huv:u =ᶠ[topF] v):Summable u↔Summable v:=by
 constructor<;>intro h<;>simp[huv.summable,huv.symm.summable,h]

lemma BoundedAtFilter.add_const {u:NN->RR} {c:RR}:
  BoundedAtFilter topF (fun n=>u n+c)↔BoundedAtFilter topF u:=by
 have:u=fun n=>(u n+c)+(-c):=by ext n;ring
 simp only[BoundedAtFilter]
 constructor<;>intro h
 on_goal 1=>rw[this]
 all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u:NN->RR} {N:NN}:
  BoundedAtFilter topF (fun n=>u (n+N))↔BoundedAtFilter topF u:=by
 simp only[BoundedAtFilter,isBigO_iff,norm_eq_abs,Pi.one_apply,
  eventually_atTop]
 constructor<;>intro ⟨C,n₀,h⟩<;>use C
 ·refine ⟨n₀+N,fun n hn=>?_⟩
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' (m:=N) (n:=n) (by grind)
  exact h _ <| Nat.add_le_add_iff_right.mp hn
 ·exact ⟨n₀,fun n hn=>h _ (by grind)⟩

lemma summable_iff_bounded' {u:NN->RR} (hu:∀ᶠn in topF,0<=u n):
  Summable u↔BoundedAtFilter topF (cumsum u):=by
 have ⟨N,hu⟩:=eventually_atTop.mp hu
 have e2:cumsum (fun i=>u (i+N))=fun n=>cumsum u (n+N)-cumsum u N:=by
  ext n;simp_rw[cumsum,add_comm _ N,sumRA];ring
 rw[←summable_nat_add_iff N,summable_iff_bounded (fun n=>hu _ <| Nat.le_add_left N n),e2]
 simp_rw[sub_eq_add_neg,BoundedAtFilter.add_const,BoundedAtFilter.comp_add]

lemma bounded_of_shift {u:NN->RR} (h:BoundedAtFilter topF (shift u)):
  BoundedAtFilter topF u:=by
 simp only[BoundedAtFilter,isBigO_iff,eventually_atTop] at h ⊢
 have ⟨C,N,hC⟩:=h
 refine ⟨C,N+1,fun n hn=>?_⟩
 simp only[shift] at hC
 have r1:n-1>=N:=Nat.le_sub_one_of_lt hn
 have r2:n-1+1=n:=Nat.sub_add_cancel (by omega)
 simpa[r2] using hC (n-1) r1

lemma dirichlet_test' {a b:NN->RR} (ha:0<=a) (hb:0<=b)
  (hAb:BoundedAtFilter topF (shift (cumsum a)*b)) (hbb:∀ᶠn in topF,b (n+1)<=b n)
  (h:Summable (shift (cumsum a)*nnabla b)):Summable (a*b):=by
 have l1:∀ᶠn in topF,0<=(shift (cumsum a)*nnabla b) n:=by
  filter_upwards[hbb] with n hb
  exact mulNN (by simpa[shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
 rw[summable_iff_bounded (mulNN ha hb)]
 rw[summable_iff_bounded' l1] at h
 apply bounded_of_shift
 simpa only[summation_by_parts'',sub_eq_add_neg,neg_cumsum,←mul_neg,neg_nabla]
  using hAb.add h

lemma exists_antitone_of_eventually {u:NN->RR} (hu:∀ᶠn in topF,u (n+1)<=u n):
  ∃v:NN->RR,range v⊆range u∧Antitone v∧v =ᶠ[topF] u:=by
 have ⟨N,hN⟩:=eventually_atTop.mp hu
 let v (n:NN):=u (if n<N then N else n)
 refine ⟨v,?_,?_,?_⟩
 ·exact fun x ⟨n,hn⟩=>⟨if n<N then N else n,hn⟩
 ·refine antitone_nat_of_succ_le (fun n=>?_)
  by_cases h:n<N
  ·by_cases h':n+1<N<;>simp[v,h,h']
   have:n+1=N:=by linarith
   simp[this]
  ·have:¬(n+1<N):=by linarith
   simp only[this,↓reduceIte,h,ge_iff_le,v];apply hN;linarith
 ·have:∀ᶠn in topF,¬(n<N):=by simpa using ⟨N,fun b hb=>by linarith⟩
  filter_upwards[this] with n hn;simp[v,hn]

lemma summable_inv_mul_log_sq:Summable (fun n:NN=>(n*(ln n)^2)⁻¹):=by
 let u (n:NN):=(n*(ln n)^2)⁻¹
 have l7:∀ᶠn:NN in topF,1<=ln n:=
  tendsto_atTop.mp (tendsto_log_atTop.comp castTop) 1
 have l8:∀ᶠn:NN in topF,1<=n:=evGe 1
 have l9:∀ᶠn in topF,u (n+1)<=u n:=by
  filter_upwards[l7,l8] with n l2 l8;dsimp[u];gcongr<;>simp
 have ⟨v,l1,l2,l3⟩:=exists_antitone_of_eventually l9
 rw[summable_congr_ae l3.symm]
 have l4 (n:NN):0<=v n:=by have ⟨k,hk⟩:=l1 ⟨n,rfl⟩;rw[←hk];positivity
 apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a=>l2 a)).mp
 suffices this:∀ᶠk:NN in topF,2^k*v (2^k)=((k:RR)^2)⁻¹*((ln 2)^2)⁻¹ by
  exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
 have l5:∀ᶠk in topF,v (2^k)=u (2^k):=
  l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
 filter_upwards[l5,l8] with k l5 l8
 simp only[l5,mul_inv_rev,castP,nCast,log_pow,u]
 field_simp

lemma tendsto_mul_add_atTop {a:RR} (ha:0<a) (b:RR):
  Tends (fun x=>a*x+b) topF topF:=
 tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α:Type*} [Preorder α] (a:RR) {f:α->RR}
  (hf:Tends f topF topF):(fun _=>a) =o[topF] f:=by
 simp[tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b:RR):(fun x=>a*x+b) =o[topF] (fun x=>x^2):=by
 apply IsLittleO.add
 ·apply IsLittleO.const_mul_left;simpa using isLittleO_pow_pow_atTop_of_lt (𝕜:=RR) one_lt_two
 ·apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a:RR} (ha:0<a) (b:RR):
  (fun x=>ln (a*x+b)) =O[topF] ln:=by
 apply IsBigO.of_bound (2:NN)
 have l2:∀ᶠx:RR in topF,0<=log x:=tendsto_atTop.mp tendsto_log_atTop 0
 have l3:∀ᶠx:RR in topF,0<=log (a*x+b):=
  tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
 have l5:∀ᶠx:RR in topF,1<=a*x+b:=tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
 have l1:∀ᶠx:RR in topF,a*x+b<=x^2:=by
  filter_upwards[(isLittleO_mul_add_sq a b).eventuallyLE,l5] with x r2 l5
  simpa[abs_eq_self.mpr (zero_le_one.trans l5)] using r2
 filter_upwards[l1,l2,l3,l5] with x l1 l2 l3 l5
 simpa[abs_eq_self.mpr l2,abs_eq_self.mpr l3,logP] using
  logLe (by linarith) l1

lemma isBigO_log_mul_add {a:RR} (ha:0<a) (b:RR):
  ln =O[topF] (fun x=>ln (a*x+b)):=by
 convert! (log_mul_add_isBigO_log (b:=-b/a) (inv_pos.mpr ha)).comp_tendsto
  (tendsto_mul_add_atTop (b:=b) ha) using 1
 ext x
 simp only[Function.comp_apply]
 congr
 field_simp
 simp

lemma log_isbigo_log_div {d:RR} (hb:0<d):
  (fun n=>ln n) =O[topF] (fun n=>ln (n/d)):=by
 convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1;simp only[add_zero];field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g:RR->RR} (h:g =o[topF] f):
  f =O[topF] (f+g):=by
 rw[isLittleO_iff] at h;specialize h (c:=2⁻¹) (by norm_num)
 rw[isBigO_iff'']
 refine ⟨2⁻¹,by norm_num,?_⟩
 filter_upwards[h] with x h
 simp only[norm_eq_abs,Pi.add_apply] at h ⊢
 calc
  _=|f x|-2⁻¹*|f x|:=by ring
   _<=|f x|-|g x|:=by linarith
   _<=|(|f x|-|g x|)|:=le_abs_self _
   _<=_:=by rw[←sub_neg_eq_add,←abs_neg (g x)];exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α:Type*} [Preorder α] {f g:α->RR} (h:f =O[topF] g):
  (fun n=>f n^2) =O[topF] (fun n=>g n^2):=by
 simpa[pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b:RR} (hb:0<b):
  (fun x=>ln x^2) =O[topF] (fun x=>a+ln (x/b)^2):=by
 apply (log_isbigo_log_div hb).sq.trans;simp_rw[add_comm a]
 refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
 exact (tendsto_pow_atTop two_ne_zero).comp <|
  tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma log_add_div_isBigO_log (a:RR) {b:RR} (hb:0<b):
  (fun x=>ln ((x+a)/b)) =O[topF] fun x=>ln x:=by
 convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a/b) using 3;ring

lemma log_add_one_sub_log_le {x:RR} (hx:0<x):nabla ln x<=x⁻¹:=by
 have l1:ContinuousOn ln (Icc x (x+1)):=by
  apply continuousOn_log.mono;intro t ⟨h1,_⟩;simp;linarith
 have l2 t (ht:t∈Ioo x (x+1)):DerAt ln t⁻¹ t:=
  Real.hasDerivAt_log (by linarith[ht.1])
 have ⟨t,⟨ht1,_⟩,htx⟩:=exists_hasDerivAt_eq_slope ln (·⁻¹) (by linarith) l1 l2
 simp only[add_sub_cancel_left,div_one] at htx
 rw[nabla,←htx,inv_le_inv₀ (by linarith) hx]
 exact ht1.le

lemma nabla_log_main:nabla ln =O[topF] fun x=>1/x:=by
 apply IsBigO.of_bound 1
 filter_upwards[evGt 0] with x l1
 have l2:log x<=log (x+1):=log_le_log l1 (by linarith)
 simpa[nabla,abs_eq_self.mpr l1.le,abs_eq_self.mpr (sub_nonneg.mpr l2)] using
  log_add_one_sub_log_le l1

lemma nabla_log {b:RR} (hb:0<b):
  nabla (fun x=>ln (x/b)) =O[topF] (fun x=>1/x):=by
 refine EventuallyEq.trans_isBigO ?_ nabla_log_main
 filter_upwards[evGt 0] with x l2
 rw[nabla,log_div (by linarith) (by linarith),log_div l2.ne.symm (by linarith),nabla];ring

lemma nnabla_mul_log_sq (a:RR) {b:RR} (hb:0<b):
  nabla (fun x=>x*(a+ln (x/b)^2)) =O[topF] (fun x=>ln x^2):=by

 have l1:nabla (fun n=>n*(a+ln (n/b)^2))=fun n=>
   a+ln ((n+1)/b)^2+
    (n*(ln ((n+1)/b)^2-ln (n/b)^2)):=by
  ext n;simp[nabla];ring
 have l2:=(isLittleO_const_of_tendsto_atTop a
  ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
 have l3:=(log_add_div_isBigO_log 1 hb).sq
 have l4:(fun x=>ln ((x+1)/b)+ln (x/b)) =O[topF] ln:=by
  simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
 have e2:(fun x:RR=>x*(ln x*(1/x))) =ᶠ[topF] ln:=by
  filter_upwards[evGe 1] with x hx using by field_simp
 have l5:(fun n=>n*(ln n*(1/n))) =O[topF] (fun n=>(ln n)^2):=
  e2.trans_isBigO
   (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto logTop)

 simp_rw[l1,_root_.sq_sub_sq]
 exact ((l2.add l3).add (isBigO_refl (·) topF |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a:RR) {b:RR} (hb:0<b):
  Tends (fun x=>x*(a+ln (x/b)^2)) topF topF:=
 tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
  (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a:RR) {b:RR} (hb:0<b):
  ∀ᶠx in topF,0<x*(a+ln (x/b)^2):=
 (nnabla_bound_aux1 a hb).eventually (evGt 0)

lemma Real.log_eventually_gt_atTop (a:RR):
  ∀ᶠx in topF,a<ln x:=
 logTop.eventually (evGt a)

lemma norm_lt_norm_of_nonneg (x y:RR) (hx:0<=x) (hxy:x<=y):
  ‖x‖<=‖y‖:=by
 simp_rw[rNorm]
 apply abs_le_abs hxy
 linarith

lemma nnabla_bound_aux {x:RR} (hx:0<x):
  nnabla (fun n=>1/(n*((2*π)^2+ln (n/x)^2))) =O[topF]
  (fun n=>1/(ln n^2*n^2)):=by

 let d n:RR:=n*((2*π)^2+ln (n/x)^2)
 change (fun x_1=>nnabla (fun n=>1/d n) x_1) =O[topF] _

 have l2:∀ᶠn in topF,0<d n:=(nnabla_bound_aux2 ((2*π)^2) hx)
 have l3:∀ᶠn in topF,0<d (n+1):=
  (tendsto_atTop_add_const_right topF (1:RR) tendsto_id).eventually l2
 have l1:∀ᶠn:RR in topF,
   nnabla (fun n=>1/d n) n=(d (n+1)-d n)*(d n)⁻¹*(d (n+1))⁻¹:=by
  filter_upwards[l2,l3] with n l2 l3
  rw[nnabla,one_div,one_div,inv_sub_inv l2.ne.symm l3.ne.symm,divEq,mul_inv,
   mulA]

 have l4:(fun n=>(d n)⁻¹) =O[topF] (fun n=>(n*(ln n)^2)⁻¹):=by
  apply IsBigO.inv_rev
  ·refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
  ·filter_upwards[Real.log_eventually_gt_atTop 0,evGt 0] with x hx hx'
   rw[←not_imp_not]
   intro _
   positivity
 have l5:(fun n=>(d (n+1))⁻¹) =O[topF] (fun n=>(n*(ln n)^2)⁻¹):=by
  refine IsBigO.trans ?_ l4
  rw[isBigO_iff];use 1
  have e3:∀ᶠn in topF,d n<=d (n+1):=by
   filter_upwards[evGe x] with n hn
   have e2:1<=n/x:=(one_le_div hx).mpr hn
   have:0<=n:=hx.le.trans hn
   simp only[d]
   gcongr<;>simp[lnNN, *]
  filter_upwards[l2,l3,e3] with n e1 e2 e3
  simp_rw[oneM]
  exact norm_lt_norm_of_nonneg _ _ (by positivity) (by simpa only[one_div] using invLe e1 e3)

 have l6:(fun n=>d (n+1)-d n) =O[topF] (fun n=>(ln n)^2):=by
  simpa[d,nabla] using! (nnabla_mul_log_sq ((2*π)^2) hx)

 apply EventuallyEq.trans_isBigO l1

 apply ((l6.mul l4).mul l5).trans_eventuallyEq
 filter_upwards[evGe 2,Real.log_eventually_gt_atTop 0] with n hn hn'
 field_simp

lemma nnabla_bound (C:RR) {x:RR} (hx:0<x):
  nnabla (fun n=>C/(1+(ln (n/x)/(2*π))^2)/n) =O[topF]
  (fun n=>(n^2*(ln n)^2)⁻¹):=by
 field_simp
 simp only[divEq,mul_inv,nnabla_mul,oneM]
 apply IsBigO.const_mul_left
 simpa[divEq,mulP,mulC] using nnabla_bound_aux hx

def chebyWith (C:RR) (f:NN->CC):Prop:=∀n,cumsum (‖f ·‖) n<=C*n

def cheby (f:NN->CC):Prop:=∃C,chebyWith C f

lemma cheby.bigO (h:cheby f):cumsum (‖f ·‖) =O[topF] ((↑):NN->RR):=by
 have l1:0<=cumsum (‖f ·‖):=cumsum_nonneg (fun _=>normNN _)
 have ⟨C,hC⟩:=h
 apply isBigO_of_le' (c:=C) topF
 intro n
 rw[rNorm,abs_eq_self.mpr (l1 n)]
 simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby:cheby f) (hx:0<x) (C:RR) (hC:0<=C):
  Summable fun n=>‖f n‖/↑n*(C/(1+(1/(2*π)*ln (↑n/x))^2)):=by

 let a (n:NN):=(C/(1+(ln (↑n/x)/(2*π))^2)/↑n)
 replace hcheby:=hcheby.bigO

 have l1:shift (cumsum (‖f ·‖)) =O[topF] (fun n:NN=>(↑(n+1):RR)):=
  hcheby.comp_tendsto <| addTop 1
 have l2:shift (cumsum (‖f ·‖)) =O[topF] (fun n=>(n:RR)):=
  l1.trans
   (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1,by simpa using ⟨1,by tauto⟩⟩)
 have l5:BoundedAtFilter topF (fun n:NN=>C/(1+(ln (↑n/x)/(2*π))^2)):=by
  simp only[BoundedAtFilter]
  field_simp
  apply isBigO_of_le' (c:=C);intro n
  have:0<=2^2*π^2+ln (n/x)^2:=by positivity
  simp only[norm_div,normM,norm_eq_abs,abs_eq_self.mpr hC,normP,
   abs_eq_self.mpr pi_nonneg,abs_eq_self.mpr this,Pi.one_apply,one_mem,
   CStarRing.norm_of_mem_unitary,mul1,ge_iff_le,Nat.abs_ofNat]
  apply div_le_of_le_mul₀ this hC
  rw[mul_add,←mulA]
  apply le_add_of_le_of_nonneg leR
  positivity
 have l3:a =O[topF] (fun n=>1/(n:RR)):=by
  simpa[a] using! IsBigO.mul l5 (isBigO_refl (fun n:NN=>1/(n:RR)) _)
 have l4:nnabla a =O[topF] (fun n:NN=>(n^2*(ln n)^2)⁻¹):=by
  convert (nnabla_bound C hx).natCast;simp[nnabla,a]

 simp_rw[divMul,mulDiv,oneM]
 apply dirichlet_test'
 ·intro n;exact normNN _
 ·intro n;positivity
 ·apply (l2.mul l3).trans_eventuallyEq
  apply evMem (Ici_mem_atTop 1)
  intro x (hx:1<=x)
  have:x≠0:=Nat.one_le_iff_ne_zero.mp hx
  simp[this]
 ·have:∀ᶠn:NN in topF,x<=n:=by simpa using evGe ⌈x⌉₊
  filter_upwards[this] with n hn
  have e1:0<(n:RR):=by linarith
  have e2:1<=n/x:=(one_le_div hx).mpr hn
  have e3:=leSucc n
  gcongr
  refine divNN (lnNN e2) (by norm_num[pi_nonneg])
 ·apply summable_of_isBigO_nat summable_inv_mul_log_sq
  apply (l2.mul l4).trans_eventuallyEq
  apply evMem (Ici_mem_atTop 2)
  intro x (hx:2<=x)
  have:(x:RR)≠0:=by simp;linarith
  have:ln x≠0:=by
   have ll:2<=(x:RR):=by simp[hx]
   simp
   grind
  field_simp

lemma limiting_fourier_lim1 (hcheby:cheby f) (ψ:W21) (hx:0<x):
  Tends (fun σ':RR=>
    ∑'n,term f σ' n*𝓕 (ψ:RR->CC) (1/(2*π)*ln (n/x))) (𝓝[>] 1)
   (𝓝 (∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*ln (n/x)))):=by

 have ⟨C,hC⟩:=decay_bounds_cor ψ
 have:0<=C:=by simpa using (normNN _).trans (hC 0)
 refine tendsto_tsum_of_dominated_convergence
  (limiting_fourier_lim1_aux hcheby hx C this) (fun n=>?_) ?_
 ·apply Tendsto.mul_const
  by_cases h:n=0<;>simp only[term,h,↓reduceIte,CharP.cast_eq_zero,div_zero,
   tendsto_const_nhds_iff]
  refine tendsto_const_nhds.div ?_ (by simp[h])
  simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
 ·rw[eventually_nhdsWithin_iff]
  apply Eventually.of_forall
  intro σ' (hσ':1<σ') n
  rw[normM,←nterm_eq_norm_term]
  refine mulLe ?_ (hC _) (normNN _) (divNN (normNN _) (castNN _))
  by_cases h:n=0<;>simp only[nterm,h,↓reduceIte,CharP.cast_eq_zero,div_zero,le_refl]
  have:1<=(n:RR):=by simpa using! Nat.pos_iff_ne_zero.mpr h
  refine div_le_div₀ (normNN _) leR (by simpa[Nat.pos_iff_ne_zero]) ?_
  simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

lemma limiting_fourier_lim2_aux (x:RR) (C:RR):
  Integrable (fun t=>max |x| 1*(C/(1+(t/(2*π))^2)))
   (Measure.restrict volume (Ici (-ln x))):=by
 simp_rw[divEq C]
 exact (((integrable_inv_one_add_sq.comp_div
  (by simp[pi_ne_zero])).const_mul _).const_mul _).restrict

lemma limiting_fourier_lim2 (A:RR) (ψ:W21) (hx:1<=x):
  Tends (fun σ'=>A*↑(x^(1-σ'))*
    ∫u in Ici (-ln x),rexp (-u*(σ'-1))*𝓕 (ψ:RR->CC) (u/(2*π)))
   (𝓝[>] 1) (𝓝 (A*∫u in Ici (-ln x),𝓕 (ψ:RR->CC) (u/(2*π)))):=by

 have ⟨C,hC⟩:=decay_bounds_cor ψ
 apply Tendsto.mul
 ·suffices h:Tends (fun σ':RR=>ofReal (x^(1-σ'))) (𝓝[>] 1) (𝓝 1) by
   simpa using h.const_mul ↑A
  suffices h:Tends (fun σ':RR=>x^(1-σ')) (𝓝[>] 1) (𝓝 1) from
   (continuous_ofReal.tendsto 1).comp h
  have:Tends (fun σ':RR=>σ') (𝓝 1) (𝓝 1):=fun _ a=>a
  have:Tends (fun σ':RR=>1-σ') (𝓝[>] 1) (𝓝 0):=
   tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
  simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
 ·refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
   (limiting_fourier_lim2_aux x C) ?_
  ·apply Eventually.of_forall;intro σ'
   apply Continuous.aestronglyMeasurable
   have:=continuous_FourierIntegral ψ
   continuity
  ·apply evMem (U:=Ioo 1 2)
   ·apply Ioo_mem_nhdsGT_of_mem;simp
   ·intro σ' ⟨h1,h2⟩
    rw[ae_restrict_iff' measurableSet_Ici]
    apply Eventually.of_forall
    intro t (ht:- ln x<=t)
    rw[normM]
    have hdom_nonneg:0<=max |x| 1:=by
     exact (absN x).trans (le_max_left _ _)
    refine mulLe ?_ (hC _) (normNN _) hdom_nonneg
    simp only[neg_mul,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_sub,ofReal_one,norm_exp,
     neg_re,mul_re,ofReal_re,sub_re,one_re,ofReal_im,sub_im,one_im,sub_self,mul_zero,
     sub_zero]
    have:-ln x*(σ'-1)<=t*(σ'-1):=mulR ht (by linarith)
    have:-(t*(σ'-1))<=ln x*(σ'-1):=by simpa using neg_le_neg this
    have:=Real.exp_monotone this
    apply this.trans
    have l1:σ'-1<=1:=by linarith
    have:0<=ln x:=lnNN hx
    have:=mulL l1 this
    refine (Real.exp_monotone this).trans ?_
    have hxabs:|x|=x:=absNN (zero_le_one.trans hx)
    calc
     Real.exp (ln x*1)=|x|:=by
      simpa[mul1,hxabs] using (expLn (zero_lt_one.trans_le hx))
     _<=max |x| 1:=le_max_left _ _
  ·apply Eventually.of_forall
   intro x
   suffices h:Tends (fun n=>((rexp (-x*(n-1))):CC)) (𝓝[>] 1) (𝓝 1) by
    simpa using h.mul_const _
   apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
   suffices h:Continuous (fun n=>((rexp (-x*(n-1))):CC)) by simpa using h.tendsto 1
   continuity

lemma limiting_fourier_lim3 (hG:ContinuousOn G {s | 1<=s.re}) (ψ:CS 2 CC) (hx:1<=x):
  Tends (fun σ':RR=>∫t:RR,G (σ'+t*I)*ψ t*x^(t*I)) (𝓝[>] 1)
   (𝓝 (∫t:RR,G (1+t*I)*ψ t*x^(t*I))):=by

 by_cases hh:tsupport ψ=∅
 ·simp[tsupport_eq_empty_iff.mp hh]
 have ⟨a₀,ha₀⟩:=Set.nonempty_iff_ne_empty.mpr hh

 let S:Set CC:=reProdIm (Icc 1 2) (tsupport ψ)
 have l1:IsCompact S:=by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_,?_⟩
  ·exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
  ·exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
 have l2:S⊆{s:CC | 1<=s.re}:=fun z hz=>(mem_reProdIm.mp hz).1.1
 have l3:ContinuousOn (‖G ·‖) S:=(hG.mono l2).norm
 have l4:S.Nonempty:=⟨1+a₀*I,by simp[S,mem_reProdIm,ha₀]⟩
 obtain ⟨z,-,hmax⟩:=l1.exists_isMaxOn l4 l3
 let MG:=‖G z‖
 let bound (a:RR):RR:=MG*‖ψ a‖

 apply tendsto_integral_filter_of_dominated_convergence (bound:=bound)
 ·apply evMem (U:=Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp));intro u hu
  apply Continuous.aestronglyMeasurable
  apply Continuous.mul
  ·exact (hG.comp_continuous (by fun_prop) (by simp[hu.1])).mul ψ.h1.continuous
  ·apply Continuous.const_cpow (by fun_prop);simp;linarith
 ·apply evMem (U:=Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
  intro u hu
  apply Eventually.of_forall;intro v
  by_cases h:v∈tsupport ψ
  ·have r1:u+v*I∈S:=by simp[S,mem_reProdIm,hu.1,hu.2,h]
   have r2:=isMaxOn_iff.mp hmax _ r1
   have r4:(x:CC)≠0:=by simp;linarith
   have r5:arg x=0:=by simp[arg_eq_zero_iff];linarith
   have r3:‖(x:CC)^(v*I)‖=1:=by simp[norm_cpow_of_ne_zero r4,r5]
   simp_rw[normM,r3,mul1]
   exact mulR r2 (normNN _)
  ·have:v∉Function.support ψ:=fun a=>h (subset_tsupport ψ a)
   simp at this;simp[this,bound]

 ·suffices h:Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
  have:=ψ.h1.continuous;fun_prop
 ·apply Eventually.of_forall;intro t
  apply Tendsto.mul_const
  apply Tendsto.mul_const
  refine (hG (1+t*I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  ·exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  ·exact eventually_nhdsWithin_of_forall (fun x (hx:1<x)=>by simp[hx.le])

lemma limiting_fourier (hcheby:cheby f)
  (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re})
  (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (ψ:CS 2 CC) (hx:1<=x):
  ∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
   A*∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))=
   ∫(t:RR),(G (1+t*I))*(ψ t)*x^(t*I):=by

 have l1:=limiting_fourier_lim1 hcheby ψ (by linarith)
 have l2:=limiting_fourier_lim2 A ψ hx
 have l3:=limiting_fourier_lim3 hG ψ hx
 apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
 simpa[eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

lemma limiting_cor_aux {f:RR->CC}:Tends (fun x:RR=>∫t,f t*x^(t*I)) topF (𝓝 0):=by

 have l1:∀ᶠx:RR in topF,∀t:RR,x^(t*I)=exp (log x*t*I):=by
  filter_upwards[eventually_ne_atTop 0,evGe 0] with x hx hx' t
  rw[Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx),ofReal_log hx'];ring_nf

 have l2:∀ᶠx:RR in topF,∫t,f t*x^(t*I)=∫t,f t*exp (log x*t*I):=by
  filter_upwards[l1] with x hx
  refine integral_congr_ae (Eventually.of_forall (fun x=>by simp[hx]))

 simp_rw[tendsto_congr' l2]
 convert_to Tends (fun x=>𝓕 f (-ln x/(2*π))) topF (𝓝 0)
 ·ext x;congr;ext t
  simp only[innerₗ_apply_apply,RCLike.inner_apply,conj_trivial]
  rw[Circle.smul_def,Real.fourierChar_apply,smulEq,mulC (f t)]
  congr 2
  push_cast
  have hp:(π:CC)≠0:=mod_cast Real.pi_ne_zero
  field_simp
 refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
 exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ:CS 2 CC) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (hcheby:cheby f)
  (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}):
  Tends (fun x:RR=>∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
   A*∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))) topF (𝓝 0):=by

 apply limiting_cor_aux.congr'
 filter_upwards[evGe 1] with x hx using
  limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d:RR) (h1:a<b) (h3:c<d):∃Ψ:RR->RR,
  (ContDiff RR ∞ Ψ)∧(HasCS Ψ)∧
   Set.indicator (Set.Icc b c) 1<=Ψ∧Ψ<=Set.indicator (Set.Ioo a d) 1:=by

 obtain ⟨ψ,l1,l2,l3,l4,-⟩:=smooth_urysohn_support_Ioo h1 h3
 refine ⟨ψ,l1,l2,l3,l4⟩

def exists_trunc:trunc:=by
 choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
 exact ⟨⟨ψ,h1.of_le (by norm_cast),h2⟩,h3,h4⟩

def pp (a x:RR):RR:=a^2*(x+1)^2+(1-a)*(1+a)

lemma pp_pos {a:RR} (ha:a∈Ioo (-1) 1) (x:RR):0<pp a x:=by
 simp only[pp]
 have:0<1-a:=by linarith[ha.2]
 have:0<1+a:=by linarith[ha.1]
 positivity

def hh (a t:RR):RR:=(t*(1+(a*log t)^2))⁻¹

def hh' (a t:RR):RR:=- pp a (log t)*hh a t^2

lemma hh_nonneg (a:RR) {t:RR} (ht:0<=t):0<=hh a t:=by dsimp only[hh];positivity

lemma hh_deriv (a:RR) {t:RR} (ht:t≠0):DerAt (hh a) (hh' a t) t:=by
 have e1:t*(1+(a*log t)^2)≠0:=mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
 have l5:DerAt (fun t:RR=>log t) t⁻¹ t:=Real.hasDerivAt_log ht
 have l4:DerAt (fun t:RR=>a*log t) (a*t⁻¹) t:=l5.const_mul _
 have l3:DerAt (fun t:RR=>(a*log t)^2) (2*a^2*t⁻¹*log t) t:=by
  convert! l4.pow 2 using 1;ring
 have l2:DerAt (fun t:RR=>1+(a*log t)^2) (2*a^2*t⁻¹*log t) t:=
  l3.const_add _
 have l1:DerAt (fun t:RR=>t*(1+(a*log t)^2))
   (1+2*a^2*log t+a^2*log t^2) t:=by
  convert! (hasDerivAt_id' t).mul l2 using 1;field_simp;ring
 convert! l1.inv e1 using 1;simp only[hh',pp,hh];field_simp;ring

lemma hh_continuous (a:RR):ContinuousOn (hh a) (Ioi 0):=
 fun t (ht:0<t)=>(hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x:RR} (ha:a∈Ioo (-1) 1):hh' a x<=0:=by
 have:=pp_pos ha (log x)
 simp only[hh',neg_mul,Left.neg_nonpos_iff,ge_iff_le]
 positivity

lemma hh_antitone {a:RR} (ha:a∈Ioo (-1) 1):AntitoneOn (hh a) (Ioi 0):=by
 have l1 x (hx:x∈interior (Ioi 0)):
   HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x:=by
  have:x≠0:=by contrapose! hx;simp[hx]
  exact (hh_deriv a this).hasDerivWithinAt
 apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
  (fun x _=>hh'_nonpos ha)

def gg (x i:RR):RR:=1/i*(1+(1/(2*π)*log (i/x))^2)⁻¹

lemma gg_of_hh {x:RR} (hx:x≠0) (i:RR):gg x i=x⁻¹*hh (1/(2*π)) (i/x):=by
 simp only[gg,hh]
 field_simp

lemma gg_le_one (i:NN):gg x i<=1:=by
 by_cases hi:i=0<;>simp only[gg,hi,CharP.cast_eq_zero,div_zero,one_div,mul_inv_rev,
  zero_div,Real.log_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
  add_zero,inv_one,mul1,zero_le_one]
 have l1:1<=(i:RR):=by simp;omega
 have l2:1<=1+(π⁻¹*2⁻¹*ln (↑i/x))^2:=by
  simp only[le_add_iff_nonneg_right];positivity
 rw[←mul_inv];apply inv_le_one_of_one_le₀;simpa using mulLe l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo:1/(2*π)∈Ioo (-1) 1:=by
 constructor
 ·trans 0
  ·linarith
  ·positivity
 ·rw[div_lt_iff₀ (by positivity)]
  convert_to! 1*1<2*π
  ·simp
  ·simp
  apply mul_lt_mul one_lt_two ?_ pos1 zero_le_two
  trans 2
  ·exact one_le_two
  ·exact two_le_pi

lemma cancel_aux {C:RR} {f g:NN->RR} (hf:0<=f) (hg:0<=g)
  (hf':∀n,cumsum f n<=C*n) (hg':Antitone g) (n:NN):
  ∑i∈rng n,f i*g i<=g (n-1)*(C*n)+(C*(↑(n-1-1)+1)*g 0
   - C*(↑(n-1-1)+1)*g (n-1)-
  ((n-1-1)•(C*g 0)-∑x∈rng (n-1-1),C*g (x+1))):=by

 have l1 (n:NN):
   (g n-g (n+1))*∑i∈rng (n+1),f i<=(g n-g (n+1))*(C*(n+1)):=by
  apply mulLe leR (by simpa using! hf' (n+1)) (Finset.sum_nonneg' hf) ?_
  simp only[sub_nonneg];apply hg';simp
 have l2 (x:NN):C*(↑(x+1)+1)-C*(↑x+1)=C:=by simp;ring
 have l3 (n:NN):0<=cumsum f n:=Finset.sum_nonneg' hf

 convert_to ∑i∈rng n,(g i)•(f i)<=_
 ·simp[mulC]
 rw[Finset.sum_range_by_parts,sub_eq_add_neg,←Finset.sum_neg_distrib]
 simp_rw[←neg_smul,neg_sub,smulEq]
 apply addLe
 ·exact mulLe leR (hf' n) (l3 n) (hg _)
 ·apply sumLe (fun n _=>l1 n) |>.trans
  convert_to! ∑i∈rng (n-1),(C*(↑i+1))•(g i-g (i+1))<=_
  ·congr;ext i;simp;ring
  rw[Finset.sum_range_by_parts]
  simp_rw[Finset.sum_range_sub',l2,smul_sub,smulEq,sumSub,
   sumK,cardR]
  apply eqLe;ring_nf

lemma sum_range_succ (a:NN->RR) (n:NN):
  ∑i∈rng n,a (i+1)=(∑i∈rng (n+1),a i)-a 0:=by
 have:=Finset.sum_range_sub a n
 rw[sumSub,sub_eq_iff_eq_add] at this
 rw[sumSucc,this];ring

lemma cancel_aux' {C:RR} {f g:NN->RR} (hf:0<=f) (hg:0<=g)
  (hf':∀n,cumsum f n<=C*n) (hg':Antitone g) (n:NN):
  ∑i∈rng n,f i*g i<=
    C*n*g (n-1)
   + C*cumsum g (n-1-1+1)
   - C*(↑(n-1-1)+1)*g (n-1)
   :=by
 have:=cancel_aux hf hg hf' hg' n
 simp only[nsmulEq,←mulS,sum_range_succ] at this
 convert this using 1;unfold cumsum;ring

lemma cancel_main' {C:RR} {f g:NN->RR} (hf:0<=f) (hf0:f 0=0) (hg:0<=g)
  (hf':∀n,cumsum f n<=C*n) (hg':Antitone g) (n:NN):
  cumsum (f*g) n<=C*cumsum g n:=by
 match n with
 |0=>simp[cumsum]
 |1=>specialize hg 0;specialize hf' 1;simp only[cumsum,Finset.range_one,
  Finset.sum_singleton,hf0,cast1,mul1,Pi.zero_apply,Pi.mul_apply,zero_mul,
  ge_iff_le] at hf' hg ⊢;positivity
 |n+2=>convert! cancel_aux' hf hg hf' hg' (n+2) using 1;simp[cumsum_succ];ring

lemma sum_le_integral {x₀:RR} {f:RR->RR} {n:NN} (hf:AntitoneOn f (Ioc x₀ (x₀+n)))
  (hfi:IntegrableOn f (Icc x₀ (x₀+n))):
  (∑i∈rng n,f (x₀+↑(i+1)))<=∫x in x₀..x₀+n,f x:=by

 cases n with simp only[castA,cast1,CharP.cast_eq_zero,add_zero,
   lt_self_iff_false,not_false_eq_true,
  Ioc_eq_empty,Finset.range_zero,castA,cast1,Finset.sum_empty,
  intervalIntegral.integral_same,le_refl] at hf ⊢
 |succ n=>
 have:rng (n+1)={0}∪Finset.Ico 1 (n+1):=by
  ext i;by_cases hi:i=0<;>simp[hi];omega
 simp only[this,Finset.singleton_union,inIco,nonpos_iff_eq_zero,one_ne_zero,
  lt_add_iff_pos_left,add_pos_iff,pos1,or_true,and_true,not_false_eq_true,
  Finset.sum_insert,CharP.cast_eq_zero,zero_add,ge_iff_le]

 have l4:IntervalIntegrable f volume x₀ (x₀+1):=by
  apply IntegrableOn.intervalIntegrable
  simp only[le_add_iff_nonneg_right,zero_le_one,uIcc_of_le]
  apply hfi.mono_set
  apply Icc_subset_Icc leR
  simp
 have l5 x (hx:x∈Ioc x₀ (x₀+1)):(fun x=>f (x₀+1)) x<=f x:=by
  rcases hx with ⟨hx1,hx2⟩
  refine hf ⟨hx1,by linarith⟩ ⟨by linarith,by linarith⟩ hx2
 have l6:∫x in x₀..x₀+1,f (x₀+1)=f (x₀+1):=by simp

 have l1:f (x₀+1)<=∫x in x₀..x₀+1,f x:=by
  rw[←l6];apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
  apply evMem _ l5
  have:(Ioc x₀ (x₀+1))ᶜ∩Icc x₀ (x₀+1)={x₀}:=by simp[←sdiff_eq_compl_inter]
  rw[mem_ae_iff,Measure.restrict_apply measurableSet_Ioc.compl,this]
  simp

 have l2:AntitoneOn (fun x=>f (x₀+x)) (Icc 1 ↑(n+1)):=by
  intro u ⟨hu1,_⟩ v ⟨_,hv2⟩ huv;push_cast at hv2
  refine hf ⟨?_,?_⟩ ⟨?_,?_⟩ ?_<;>linarith

 have l3:=@AntitoneOn.sum_le_integral_Ico 1 (n+1) (fun x=>f (x₀+x)) (by simp)
  (by simpa using l2)

 simp only[castA,cast1,intervalIntegral.integral_comp_add_left] at l3
 convert! addLe l1 l3

 have:=@intervalIntegral.integral_comp_mul_add RR _ _ 1 (n+1) 1 f one_ne_zero x₀
 rw[intervalIntegral.integral_add_adjacent_intervals]
 ·exact l4
 ·apply IntegrableOn.intervalIntegrable
  simp only[add_le_add_iff_left,le_add_iff_nonneg_left,castNN,uIcc_of_le]
  apply hfi.mono_set
  apply Icc_subset_Icc
  ·linarith
  ·simp

lemma hh_integrable_aux (ha:0<a) (hb:0<b) (hc:0<c):
  (IntegrableOn (fun t=>a*hh b (t/c)) (Ici 0))∧
  (∫(t:RR) in Ioi 0,a*hh b (t/c)=a*c/b*π):=by

 rw[integrableOn_Ici_iff_integrableOn_Ioi]
 simp only[hh]

 let g (x:RR):=(a*c/b)*Real.arctan (b*log (x/c))
 let g₀ (x:RR):=if x=0 then ((a*c/b)*(- (π/2))) else g x
 let g' (x:RR):=a*(x/c*(1+(b*ln (x/c))^2))⁻¹

 have l3 (x) (hx:0<x):DerAt ln x⁻¹ x:=by apply Real.hasDerivAt_log (by linarith)
 have l4 (x):DerAt (fun t=>t/c) (1/c) x:=(hasDerivAt_id x).div_const c
 have l2 (x) (hx:0<x):DerAt (fun t=>log (t/c)) x⁻¹ x:=by
  have:=@HasDerivAt.comp _ _ _ _ _ _ (fun t=>t/c) _ _ _  (l3 (x/c) (by positivity)) (l4 x)
  convert! this using 1;field_simp
 have l5 (x) (hx:0<x):=(l2 x hx).const_mul b
 have l1 (x) (hx:0<x):=(l5 x hx).arctan
 have l6 (x) (hx:0<x):DerAt g (g' x) x:=by
  convert! (l1 x hx).const_mul (a*c/b) using 1
  simp only[g']
  field_simp
 have key (x) (hx:0<x):DerAt g₀ (g' x) x:=by
  apply (l6 x hx).congr_of_eventuallyEq
  apply evMem <| Ioi_mem_nhds hx
  intro y (hy:0<y)
  simp[g₀,hy.ne.symm]

 have k1:Tends g₀ topF (𝓝 ((a*c/b)*(π/2))):=by
  have:g =ᶠ[topF] g₀:=by
   apply evMem (Ioi_mem_atTop 0)
   intro y (hy:0<y)
   simp[g₀,hy.ne.symm]
  apply Tendsto.congr' this
  apply Tendsto.const_mul
  apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
  apply Tendsto.const_mul_atTop hb
  apply tendsto_log_atTop.comp
  apply Tendsto.atTop_div_const hc
  apply tendsto_id

 have k2:Tends g₀ (𝓝[>] 0) (𝓝 (g₀ 0)):=by
  have:g =ᶠ[𝓝[>] 0] g₀:=by
   apply evMem self_mem_nhdsWithin
   intro x (hx:0<x);simp[g₀,hx.ne.symm]
  simp only[g₀]
  apply Tendsto.congr' this
  apply Tendsto.const_mul
  apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
  apply Tendsto.const_mul_atBot hb
  apply tendsto_log_nhdsGT_zero.comp
  rw[Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨c*ε,by positivity,fun x hx1 hx2=>⟨?_,?_⟩⟩
  ·simp only[mem_Ioi] at hx1 ⊢;positivity
  ·simp only[dist_zero_right,norm_eq_abs,norm_div,abs_eq_self.mpr hc.le] at hx2 ⊢
   rwa[div_lt_iff₀ hc,mulC]

 have k3:ContinuousWithinAt g₀ (Ici 0) 0:=by
  rw[Metric.continuousWithinAt_iff]
  rw[Metric.tendsto_nhdsWithin_nhds] at k2
  peel k2 with ε hε δ hδ x h
  intro (hx:0<=x)
  have:=le_iff_lt_or_eq.mp hx
  cases this with
  |inl hx=>exact h hx
  |inr hx=>simp[g₀,hx.symm,hε]

 have k4:∀x∈Ioi 0,0<=g' x:=by
  intro x (hx:0<x);simp only[mul_inv_rev,inv_div,g'];positivity

 constructor
 ·convert_to IntegrableOn g' _
  exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
 ·have:=integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
  simp only[mul_inv_rev,inv_div,mul_neg,↓reduceIte,sub_neg_eq_add,g',g₀] at this ⊢
  convert this using 1;field_simp;ring

lemma hh_integrable (ha:0<a) (hb:0<b) (hc:0<c):
  IntegrableOn (fun t=>a*hh b (t/c)) (Ici 0):=
 hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha:0<a) (hb:0<b) (hc:0<c):
  ∫(t:RR) in Ioi 0,a*hh b (t/c)=a*c/b*π:=
 hh_integrable_aux ha hb hc |>.2

lemma hh_integral':∫t in Ioi 0,hh (1/(2*π)) t=2*π^2:=by
 have:=hh_integral (a:=1) (b:=1/(2*π)) (c:=1)
  (by positivity) (by positivity) (by positivity)
 convert this using 1<;>simp;ring

lemma bound_sum_log {C:RR} (hf0:f 0=0) (hf:chebyWith C f) {x:RR} (hx:1<=x):
  ∑'i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹<=
   C*(1+∫t in Ioi 0,hh (1/(2*π)) t):=by

 let ggg (i:NN):RR:=if i=0 then 1 else gg x i

 have l0:x≠0:=by linarith
 have l1 i:0<=ggg i:=by by_cases hi:i=0<;>simp only[gg,one_div,mul_inv_rev,hi,
  ↓reduceIte,zero_le_one,ggg];positivity
 have l2:Antitone ggg:=by
  intro i j hij;by_cases hi:i=0<;>by_cases hj:j=0<;>simp only[hj,↓reduceIte,hi,
   le_refl,ggg]
  ·exact gg_le_one _
  ·omega
  ·simp only[gg_of_hh l0]
   gcongr
   apply hh_antitone one_div_two_pi_mem_Ioo
   ·simp only[mem_Ioi];positivity
   ·simp only[mem_Ioi];positivity
   ·gcongr
 have l3:0<=C:=by simpa[cumsum,hf0] using hf 1

 have l4:0<=∫(t:RR) in Ioi 0,hh (π⁻¹*2⁻¹) t:=
  setIntegral_nonneg measurableSet_Ioi (fun x hx=>hh_nonneg _ (LT.lt.le hx))

 have l5 {n:NN}:AntitoneOn (fun t=>x⁻¹*hh (1/(2*π)) (t/x)) (Ioc 0 n):=by
  intro u ⟨hu1,_⟩ v ⟨hv1,_⟩ huv
  simp only
  apply mulLe leR ?_ (hh_nonneg _ (by positivity)) (by positivity)
  apply hh_antitone one_div_two_pi_mem_Ioo (by simp only[mem_Ioi];positivity)
   (by simp only[mem_Ioi];positivity)
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

 have l6 {n:NN}:IntegrableOn (fun t=>x⁻¹*hh (π⁻¹*2⁻¹) (t/x)) (Icc 0 n) volume:=by
  apply IntegrableOn.mono_set
   (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

 apply Real.tsum_le_of_sum_range_le (fun n=>by positivity);intro n
 convert_to! ∑i∈rng n,‖f i‖*ggg i<=_
 ·congr;ext i
  by_cases hi:i=0
  ·simp[hi,hf0]
  ·simp only[gg,hi,↓reduceIte,ggg]
   field_simp

 apply cancel_main' (fun _=>normNN _) (by simp[hf0]) l1 hf l2 n |>.trans
 gcongr;simp only[cumsum,gg_of_hh l0,one_div,mul_inv_rev,ggg]

 by_cases hn:n=0
 ·simp only[hn,Finset.range_zero,Finset.sum_empty];positivity
 replace hn:0<n:=by omega
 have:rng n={0}∪Finset.Ico 1 n:=by
  ext i;simp;by_cases hi:i=0<;>simp[hi,hn];omega
 simp only[this,Finset.singleton_union,inIco,nonpos_iff_eq_zero,one_ne_zero,
  false_and,not_false_eq_true,Finset.sum_insert,↓reduceIte,add_le_add_iff_left,ge_iff_le]
 convert_to! ∑x_1∈Finset.Ico 1 n,x⁻¹*hh (π⁻¹*2⁻¹) (↑x_1/x)<=_
 ·apply sumEq rfl (fun i hi=>?_)
  simp at hi
  have:i≠0:=by omega
  simp[this]
 simp_rw[Finset.sum_Ico_eq_sum_range,add_comm 1]
 have:=@sum_le_integral 0 (fun t=>x⁻¹*hh (π⁻¹*2⁻¹) (t/x)) (n-1)
  (by simpa using l5) (by simpa using l6)
 simp only[zero_add] at this
 apply this.trans
 rw[@intervalIntegral.integral_comp_div RR _ _ 0 ↑(n-1) x (fun t=>x⁻¹*hh (π⁻¹*2⁻¹) (t)) l0]
 simp only[zero_div,intervalIntegral.integral_const_mul,smulEq,←mulA,
  mul_inv_cancel₀ l0,oneM]
 have:(0:RR)<=↑(n-1)/x:=by positivity
 rw[intervalIntegral.intervalIntegral_eq_integral_uIoc]
 simp only[this,↓reduceIte,uIoc_of_le,smulEq,oneM,ge_iff_le]
 apply integral_mono_measure
 ·apply Measure.restrict_mono Ioc_subset_Ioi_self leR
 ·apply evMem (self_mem_ae_restrict measurableSet_Ioi)
  intro x (hx:0<x)
  apply hh_nonneg _ hx.le
 ·have:=(@hh_integrable 1 (1/(2*π)) 1 (by positivity) (by positivity) (by positivity))
  simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C:RR} (hf:chebyWith C f) {x:RR} (hx:1<=x):
  ∑'i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹<=
   C*(1+∫t in Ioi 0,hh (1/(2*π)) t):=by

 let f0 i:=if i=0 then 0 else f i
 have l1:chebyWith C f0:=by
  intro n;refine sumLe (fun i _=>?_) |>.trans (hf n)
  by_cases hi:i=0<;>simp[hi,f0]
 have l2 i:‖f i‖/i=‖f0 i‖/i:=by by_cases hi:i=0<;>simp[hi,f0]
 simp_rw[l2];apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C:RR} (hf:chebyWith C f) {x:RR} (hx:1<=x):
  ∑'i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹<=C*(1+2*π^2):=by
 simpa only[hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ:W21) (i:NN):
  ‖f i/i*𝓕 (ψ:RR->CC) (1/(2*π)*ln (i/x))‖<=
   W21.norm ψ*(‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹):=by
 convert! mulL (decay_bounds_key ψ (1/(2*π)*log (i/x)))
  (normNN (f i/i)) using 1
 ·simp
 ·change _=_*(W21.norm ψ*_)
  simp only[W21.norm,mul_inv_rev,one_div,Complex.norm_div,RCLike.norm_natCast]
  ring

lemma summable_fourier (x:RR) (hx:0<x) (ψ:W21) (hcheby:cheby f):
  Summable fun i=>‖f i/↑i*𝓕 (ψ:RR->CC) (1/(2*π)*ln (↑i/x))‖:=by
 have l5:Summable fun i=>‖f i‖/↑i*((1+(1/(2*↑π)*↑(ln (↑i/x)))^2)⁻¹):=by
  simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' RR)
 have l6:=summable_fourier_aux x f ψ
 exact Summable.of_nonneg_of_le (fun _=>normNN _) l6
  (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x:RR) (hx:0<x) (ψ:W21) (hcheby:cheby f):
  ‖∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))‖<=
  W21.norm ψ•∑'i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹:=by

 have l5:Summable fun i=>‖f i‖/↑i*((1+(1/(2*↑π)*↑(ln (↑i/x)))^2)⁻¹):=by
  simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' RR)
 have l6:=summable_fourier_aux x f ψ
 have l1:Summable fun i=>‖f i/↑i*𝓕 (ψ:RR->CC) (1/(2*π)*ln (↑i/x))‖:=by
  exact summable_fourier x hx ψ hcheby
 apply (norm_tsum_le_tsum_norm l1).trans
 simpa only[←Summable.tsum_const_smul _ l5] using!
  Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C:RR} (x:RR) (hx:1<=x) (ψ:W21) (hcheby:chebyWith C f):
  ‖∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))‖<=
   W21.norm ψ*C*(1+2*π^2):=by

 apply bound_I1 x (by linarith) ψ ⟨_,hcheby⟩ |>.trans
 rw[smulEq,mulA]
 apply mulLe leR (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
 apply tsum_nonneg (fun i=>by positivity)

lemma bound_I2 (x:RR) (ψ:W21):
  ‖∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))‖<=W21.norm ψ*(2*π^2):=by

 have key a:‖𝓕 (ψ:RR->CC) (a/(2*π))‖<=W21.norm ψ*(1+(a/(2*π))^2)⁻¹:=
  decay_bounds_key ψ _
 have twopi:0<=2*π:=by simp[pi_nonneg]
 have l3:Integrable (fun a=>(1+(a/(2*π))^2)⁻¹):=
  integrable_inv_one_add_sq.comp_div (by norm_num[pi_ne_zero])
 have l2:IntegrableOn (fun i=>W21.norm ψ*(1+(i/(2*π))^2)⁻¹) (Ici (-ln x)):=by
  exact (l3.const_mul _).integrableOn
 have l1:IntegrableOn (fun i=>‖𝓕 (ψ:RR->CC) (i/(2*π))‖) (Ici (-ln x)):=by
  refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
  ·exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const (2*π))).norm.aestronglyMeasurable
  ·simp only[norm_norm,key];simp
 have l5:0 ≤ᵐ[volume] fun a=>(1+(a/(2*π))^2)⁻¹:=by
  apply Eventually.of_forall;intro x;positivity
 refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
 rw[integral_const_mul];gcongr
 ·apply W21.norm_nonneg
 refine (setIntegral_le_integral l3 l5).trans ?_
 rw[Measure.integral_comp_div (fun x=>(1+x^2)⁻¹) (2*π)]
 simp[abs_eq_self.mpr twopi];ring_nf;rfl

lemma bound_main {C:RR} (A:CC) (x:RR) (hx:1<=x) (ψ:W21)
  (hcheby:chebyWith C f):
  ‖∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
   A*∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))‖<=
   W21.norm ψ*(C*(1+2*π^2)+‖A‖*(2*π^2)):=by

 have l1:=bound_I1' x hx ψ hcheby
 have l2:=mulLe (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
 apply normSub _ _ |>.trans;rw[normM]
 convert addLe l1 l2 using 1;ring

lemma limiting_cor_W21 (ψ:W21) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}):
  Tends (fun x:RR=>∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
   A*∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))) topF (𝓝 0):=by

 let S1 x (ψ:RR->CC):=∑'(n:NN),f n/↑n*𝓕 (ψ:RR->CC) (1/(2*π)*ln (↑n/x))
 let S2 x (ψ:RR->CC):=↑A*∫(u:RR) in Ici (-ln x),𝓕 (ψ:RR->CC) (u/(2*π))
 let S x ψ:=S1 x ψ-S2 x ψ;change Tends (fun x=>S x ψ) topF (𝓝 0)

 obtain g:=exists_trunc
 let Ψ R:=g.scale R*ψ
 have key R:Tends (fun x=>S x (Ψ R)) topF (𝓝 0):=limiting_cor (Ψ R) hf hcheby hG hG'

 have ⟨C,hcheby⟩:=hcheby
 have hC:0<=C:=by
  have:‖f 0‖<=C:=by simpa[cumsum] using hcheby 1
  have:0<=‖f 0‖:=by positivity
  linarith
 have key2:Tends (fun R=>W21.norm (ψ-Ψ R)) topF (𝓝 0):=W21_approximation ψ g
 simp_rw[Metric.tendsto_nhds] at key key2 ⊢;intro ε hε
 let M:=C*(1+2*π^2)+‖(A:CC)‖*(2*π^2)
 have ⟨R,hRψ⟩:=(key2 ((ε/2)/(1+M)) (by positivity)).exists
 simp only[dist_zero_right,rNorm,abs_eq_self.mpr W21.norm_nonneg] at hRψ key

 filter_upwards[evGe 1,key R (ε/2) (by positivity)] with x hx key

 have key3:‖S x (ψ-Ψ R)‖<ε/2:=by
  have:‖S x _‖<=_*M:=@bound_main f C A x hx (ψ-Ψ R) hcheby
  apply this.trans_lt
  apply (mulLe (d:=1+M) leR (by simp) (by positivity) W21.norm_nonneg).trans_lt
  have:0<1+M:=by positivity
  convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1;field_simp

 have S1_sub_1 x:𝓕 (⇑ψ-⇑(Ψ R)) x=𝓕 (ψ:RR->CC) x-𝓕 ⇑(Ψ R) x:=by
  have l1:AEStronglyMeasurable (fun x_1:RR=>cexp (-(2*↑π*(↑x_1*↑x)*I))) volume:=by
   refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
   apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
  simp only[Real.fourier_eq',neg_mul,RCLike.inner_apply',conj_trivial,ofReal_neg,
   ofReal_mul,ofReal_ofNat,Pi.sub_apply,smulEq,mul_sub]
  apply integral_sub
  ·apply ψ.hf.bdd_mul (c:=1) l1;simp[normExp]
  ·apply (Ψ R:W21) |>.hf |>.bdd_mul (c:=1) l1
   simp[normExp]

 have S1_sub:S1 x (ψ-Ψ R)=S1 x ψ-S1 x (Ψ R):=by
  simp only[one_div,mul_inv_rev,S1_sub_1,mul_sub,S1];apply Summable.tsum_sub
  ·have:=summable_fourier x (by positivity) ψ ⟨_,hcheby⟩
   rw[summable_norm_iff] at this
   simpa using this
  ·have:=summable_fourier x (by positivity) (Ψ R) ⟨_,hcheby⟩
   rw[summable_norm_iff] at this
   simpa using! this

 have S2_sub:S2 x (ψ-Ψ R)=S2 x ψ-S2 x (Ψ R):=by
  simp only[S1_sub_1,S2];rw[integral_sub]
  ·ring
  ·exact ψ.integrable_fourier (by positivity) |>.restrict
  ·exact (Ψ R:W21).integrable_fourier (by positivity) |>.restrict

 have S_sub:S x (ψ-Ψ R)=S x ψ-S x (Ψ R):=by simp[S,S1_sub,S2_sub];ring
 simpa[S_sub,Ψ] using normAdd _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ:𝓢(RR,CC)) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}):
  Tends (fun x:RR=>∑'n,f n/n*𝓕 (ψ:RR->CC) (1/(2*π)*log (n/x))-
   A*∫u in Set.Ici (-log x),𝓕 (ψ:RR->CC) (u/(2*π))) topF (𝓝 0):=
 limiting_cor_W21 ψ hf hcheby hG hG'

lemma fourier_surjection_on_schwartz (f:𝓢(RR,CC)):∃g:𝓢(RR,CC),𝓕 g=f:=by
 refine ⟨𝓕⁻ f,?_⟩
 exact FourierTransform.fourier_fourierInv_eq f

def toSchwartz (f:RR->CC) (h1:ContDiff RR ∞ f)
  (h2:HasCS f):𝓢(RR,CC) where
 toFun:=f
 smooth':=h1
 decay' k n:=by
  have l1:Continuous (fun x=>‖x‖^k*‖iteratedFDeriv RR n f x‖):=by
   have:ContDiff RR ∞ (iteratedFDeriv RR n f):=h1.iteratedFDeriv_right (mod_cast le_top)
   exact Continuous.mul (by continuity) this.continuous.norm
  have l2:HasCS (fun x=>‖x‖^k*‖iteratedFDeriv RR n f x‖):=
   (h2.iteratedFDeriv _).norm.mul_left
  simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f:RR->CC) {h1 h2 x}:SchwartzMap.mk f h1 h2 x=f x:=rfl

lemma comp_exp_support0 {Ψ:RR->CC} (hplus:closure (Function.support Ψ)⊆Ioi 0):
  ∀ᶠx in 𝓝 0,Ψ x=0:=
 notMem_tsupport_iff_eventuallyEq.mp (fun h=>lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ:RR->CC} (hplus:closure (Function.support Ψ)⊆Ioi 0):
  ∀ᶠx in atBot,Ψ (exp x)=0:=
 Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ:RR->CC} (hsupp:HasCS Ψ):
  ∀ᶠ(x:RR) in topF,(Ψ ∘ rexp) x=0:=by
 simp only[hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact,
  cocompact_eq_atBot_atTop] at hsupp
 exact Real.tendsto_exp_atTop hsupp.2

lemma comp_exp_support {Ψ:RR->CC} (hsupp:HasCS Ψ)
  (hplus:closure (Function.support Ψ)⊆Ioi 0):HasCS (Ψ ∘ rexp):=by
 simp only[hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact,
  cocompact_eq_atBot_atTop]
 exact ⟨comp_exp_support1 hplus,comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0:Continuous Ψ) (hsupp:HasCS Ψ)
  (hplus:closure (Function.support Ψ)⊆Ioi 0) (x:RR) (hx:0<x):
  ∫(u:RR) in Ioi (-ln x),↑(rexp u)*Ψ (rexp u)=∫(y:RR) in Ioi (1/x),Ψ y:=by

 have l1:ContinuousOn rexp (Ici (-ln x)):=by fun_prop
 have l2:Tends rexp topF topF:=Real.tendsto_exp_atTop
 have l3 t (_:t∈Ioi (-log x)):HasDerivWithinAt rexp (rexp t) (Ioi t) t:=
  (Real.hasDerivAt_exp t).hasDerivWithinAt
 have l4:ContinuousOn Ψ (rexp '' Ioi (-ln x)):=by fun_prop
 have l5:IntegrableOn Ψ (rexp '' Ici (-ln x)) volume:=
  (l0.integrable_of_hasCompactSupport hsupp).integrableOn
 have l6:IntegrableOn (fun x=>rexp x•(Ψ ∘ rexp) x) (Ici (-ln x)) volume:=by
  refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
  change HasCS (rexp•(Ψ ∘ rexp))
  exact (comp_exp_support hsupp hplus).smul_left
 have:=MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
 simpa[Real.exp_neg,expLn hx] using this

lemma wiener_ikehara_smooth_sub (h1:Integrable Ψ)
  (hplus:closure (Function.support Ψ)⊆Ioi 0):
  Tends (fun x=>(↑A*∫(y:RR) in Ioi x⁻¹,Ψ y)-↑A*∫(y:RR) in Ioi 0,Ψ y)
   topF (𝓝 0):=by

 have ⟨ε,hε,hh⟩:=Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
 apply tendsto_nhds_of_eventually_eq;filter_upwards[evGt ε⁻¹] with x hxε

 have l1:Integrable (indicator (Ioi x⁻¹) (fun x:RR=>Ψ x)):=h1.indicator measurableSet_Ioi
 have l2:Integrable (indicator (Ioi 0) (fun x:RR=>Ψ x)):=h1.indicator measurableSet_Ioi

 simp_rw[←MeasureTheory.integral_indicator measurableSet_Ioi,←mul_sub,←integral_sub l1 l2]
 simp only[mul_eq_zero,ofReal_eq_zero]
 right
 apply MeasureTheory.integral_eq_zero_of_ae
 apply Eventually.of_forall
 intro t
 simp only[Pi.zero_apply]

 have hε':0<ε⁻¹:=by positivity
 have hx:0<x:=by linarith
 have hx':0<x⁻¹:=by positivity
 have hεx:x⁻¹<ε:=(inv_lt_comm₀ hε hx).mp hxε

 have l3:Ioi 0=Ioc 0 x⁻¹∪Ioi x⁻¹:=by
  ext t;simp only[mem_Ioi,mem_union,mem_Ioc];constructor<;>intro h
  ·simp[h,le_or_gt]
  ·cases h with
   |inl h=>exact h.1
   |inr h=>exact hx'.trans h
 have l4:Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹):=by simp
 have l5:=Set.indicator_union_of_disjoint l4 Ψ
 rw[l3,l5]
 simp only
 rw[add_comm,sub_add_cancel_left]
 by_cases ht:t∈Ioc 0 x⁻¹
 ·simp only[ht,indicator_of_mem,neg_eq_zero]
  apply hh;simp only[mem_Ioc,dist_zero_right,norm_eq_abs] at ht ⊢
  apply hεx.trans_le'
  rw[abs_le];constructor<;>linarith
 simp[ht]

lemma wiener_ikehara_smooth (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (hcheby:cheby f)
  (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re})
  (hsmooth:ContDiff RR ∞ Ψ) (hsupp:HasCS Ψ)
  (hplus:closure (Function.support Ψ)⊆Set.Ioi 0):
  Tends (fun x:RR=>(∑'n,f n*Ψ (n/x))/x-A*∫y in Set.Ioi 0,Ψ y)
   topF (𝓝 0):=by

 let h (x:RR):CC:=rexp (2*π*x)*Ψ (exp (2*π*x))
 have h1:ContDiff RR ∞ h:=by
  have:ContDiff RR ∞ (fun x:RR=>(rexp (2*π*x))):=(contDiff_const.mul contDiff_id).exp
  exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
 have h2:HasCS h:=by
  have:2*π≠0:=by simp[pi_ne_zero]
  simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
 have ⟨g,hg⟩:=fourier_surjection_on_schwartz (toSchwartz h h1 h2)

 have l1 {y} (hy:0<y):y*Ψ y=𝓕 g (1/(2*π)*ln y):=by
  simp only[one_div,mul_inv_rev,hg,toSchwartz,ofReal_exp,ofReal_mul,ofReal_ofNat,
   toSchwartz_apply,ofReal_inv,h]
  field_simp
  norm_cast
  rw[expLn hy]

 have key:=limiting_cor_schwartz g hf hcheby hG hG'

 have l2:∀ᶠx in topF,∑'(n:NN),f n/↑n*𝓕 g (1/(2*π)*ln (↑n/x))=
   ∑'(n:NN),f n*Ψ (↑n/x)/x:=by
  filter_upwards[evGt 0] with x hx
  congr;ext n
  by_cases hn:n=0
  ·simp[hn,(comp_exp_support0 hplus).self_of_nhds]
  rw[←l1 (by positivity)]
  have:(n:CC)≠0:=by simpa using hn
  have:(x:CC)≠0:=by simpa using hx.ne.symm
  simp only[ofReal_div,ofReal_natCast]
  field_simp

 have l3:∀ᶠx in topF,↑A*∫(u:RR) in Ici (-ln x),𝓕 g (u/(2*π))=
   ↑A*∫(y:RR) in Ioi x⁻¹,Ψ y:=by
  filter_upwards[evGt 0] with x hx
  congr 1
  simp only[hg,toSchwartz,ofReal_exp,ofReal_mul,ofReal_ofNat,toSchwartz_apply,
   ofReal_div,h]
  norm_cast;field_simp;norm_cast
  rw[MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

 have l4:Tends (fun x=>(↑A*∫(y:RR) in Ioi x⁻¹,Ψ y)-↑A*∫(y:RR) in Ioi 0,Ψ y)
   topF (𝓝 0):=by
  exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

 simpa[tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf:∀(σ':RR),1<σ'->Summable (nterm f σ')) (hcheby:cheby f)
  (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re})
  (hsmooth:ContDiff RR ∞ Ψ) (hsupp:HasCS Ψ)
  (hplus:closure (Function.support Ψ)⊆Set.Ioi 0):
  Tends (fun x:RR=>(∑'n,f n*Ψ (n/x))/x) topF (nhds (A*∫y in Set.Ioi 0,Ψ y)):=
 tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E:Type*}:Coe (E->RR) (E->CC):=⟨fun f n=>f n⟩

lemma wiener_ikehara_smooth_real {f:NN->RR} {Ψ:RR->RR}
  (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re})
  (hsmooth:ContDiff RR ∞ Ψ) (hsupp:HasCS Ψ)
  (hplus:closure (Function.support Ψ)⊆Set.Ioi 0):
  Tends (fun x:RR=>(∑'n,f n*Ψ (n/x))/x) topF (nhds (A*∫y in Set.Ioi 0,Ψ y)):=by

 let Ψ':=ofReal ∘ Ψ
 have l1:ContDiff RR ∞ Ψ':=contDiff_ofReal.comp hsmooth
 have l2:HasCS Ψ':=hsupp.comp_left rfl
 have l3:closure (Function.support Ψ')⊆Ioi 0:=by rwa[Function.support_comp_eq];simp
 have key:=(continuous_re.tendsto _).comp
  (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
 simp at key;norm_cast at key

lemma interval_approx_inf (ha:0<a) (hab:a<b):
  ∀ᶠε in 𝓝[>] 0,∃ψ:RR->RR,ContDiff RR ∞ ψ∧HasCS ψ∧
   closure (Function.support ψ)⊆Set.Ioi 0∧
    ψ<=indicator (Ico a b) 1∧b-a-ε<=∫y in Ioi 0,ψ y:=by

 have l1:Iio ((b-a)/3)∈𝓝[>] 0:=nhdsWithin_le_nhds <| Iio_mem_nhds <| by
  rw[←sub_pos] at hab
  positivity
 filter_upwards[self_mem_nhdsWithin,l1] with ε (hε:0<ε) (hε':ε<(b-a)/3)
 have l2:a<a+ε/2:=by simp[hε]
 have l3:b-ε/2<b:=by simp[hε]
 have ⟨ψ,h1,h2,h3,h4,h5⟩:=smooth_urysohn_support_Ioo l2 l3
 refine ⟨ψ,h1,h2,?_,?_,?_⟩
 ·simp[h5,hab.ne,Icc_subset_Ioi_iff hab.le,ha]
 ·exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
 ·have l4:0<=b-a-ε:=by linarith
  have l5:Icc (a+ε/2) (b-ε/2)⊆Ioi 0:=by
   intro t ht
   simp only[mem_Icc,mem_Ioi] at ht ⊢
   exact ha.trans <| l2.trans_le <| ht.1
  have l6:Icc (a+ε/2) (b-ε/2)∩Ioi 0=Icc (a+ε/2) (b-ε/2):=
   inter_eq_left.mpr l5
  have l7:∫y in Ioi 0,indicator (Icc (a+ε/2) (b-ε/2)) 1 y=b-a-ε:=by
   simp only[measurableSet_Icc,integral_indicator_one,measureReal_restrict_apply,l6,
    volume_real_Icc]
   convert max_eq_left l4 using 1;ring_nf
  have l8:IntegrableOn ψ (Ioi 0) volume:=
   (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
  rw[←l7];apply setIntegral_mono ?_ l8 h3
  rw[IntegrableOn,integrable_indicator_iff measurableSet_Icc]
  apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
  apply integrableOn_const<;>
  simp

lemma interval_approx_sup (ha:0<a) (hab:a<b):
  ∀ᶠε in 𝓝[>] 0,∃ψ:RR->RR,ContDiff RR ∞ ψ∧HasCS ψ∧
   closure (Function.support ψ)⊆Set.Ioi 0∧
    indicator (Ico a b) 1<=ψ∧∫y in Ioi 0,ψ y<=b-a+ε:=by

 have l1:Iio (a/2)∈𝓝[>] 0:=nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
 filter_upwards[self_mem_nhdsWithin,l1] with ε (hε:0<ε) (hε':ε<a/2)
 have l2:a-ε/2<a:=by linarith
 have l3:b<b+ε/2:=by linarith
 have ⟨ψ,h1,h2,h3,h4,h5⟩:=smooth_urysohn_support_Ioo l2 l3
 refine ⟨ψ,h1,h2,?_,?_,?_⟩
 ·have l4:a-ε/2<b+ε/2:=by linarith
  have l5:ε/2<a:=by linarith
  simp[h5,l4.ne,Icc_subset_Ioi_iff l4.le,l5]
 ·apply leT ?_ h3
  apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
 ·have l4:0<=b-a+ε:=by linarith
  have l5:Ioo (a-ε/2) (b+ε/2)⊆Ioi 0:=by intro t ht;simp at ht ⊢;linarith
  have l6:Ioo (a-ε/2) (b+ε/2)∩Ioi 0=Ioo (a-ε/2) (b+ε/2):=inter_eq_left.mpr l5
  have l7:∫y in Ioi 0,indicator (Ioo (a-ε/2) (b+ε/2)) 1 y=b-a+ε:=by
   simp only[measurableSet_Ioo,integral_indicator_one,measureReal_restrict_apply,l6,
    volume_real_Ioo]
   convert max_eq_left l4 using 1;ring_nf
  have l8:IntegrableOn ψ (Ioi 0) volume:=(h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
  rw[←l7]
  refine setIntegral_mono l8 ?_ h4
  rw[IntegrableOn,integrable_indicator_iff measurableSet_Ioo]
  apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
  apply integrableOn_const<;>
  simp

lemma WI_summable {f:NN->RR} {g:RR->RR} (hg:HasCS g) (hx:0<x):
  Summable (fun n=>f n*g (n/x)):=by
 have ⟨M,hM⟩:=hg.bddAbove.mono subset_closure
 apply summable_of_hasFiniteSupport
 unfold Function.HasFiniteSupport
 simp only[Function.support_mul];apply Finite.inter_of_right;rw[finite_iff_bddAbove]
 exact ⟨Nat.ceil (M*x),fun i hi=>by simpa using Nat.ceil_mono ((divLe hx).mp (hM hi))⟩

lemma WI_sum_le {f:NN->RR} {g₁ g₂:RR->RR} (hf:0<=f) (hg:g₁<=g₂) (hx:0<x)
  (hg₁:HasCS g₁) (hg₂:HasCS g₂):
  (∑'n,f n*g₁ (n/x))/x<=(∑'n,f n*g₂ (n/x))/x:=by
 apply divR ?_ hx.le
 exact Summable.tsum_le_tsum (fun n=>mulL (hg _) (hf _))
  (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f:NN->RR} (hpos:0<=f) {C:RR} (hcheby:chebyWith C f) (hb:0<b) (hxb:2/b<x):
  (∑'n,f n*indicator (Ico a b) 1 (n/x))/x<=C*2*b:=by
 have hb':0<2/b:=by positivity
 have hx:0<x:=by linarith
 have hxb':2<x*b:=(div_lt_iff₀ hb).mp hxb
 have l1 (i:NN) (hi:i∉rng ⌈b*x⌉₊):f i*indicator (Ico a b) 1 (i/x)=0:=by
  simp_all[leDiv hx]
 have l2 (i:NN) (_:i∈rng ⌈b*x⌉₊):f i*indicator (Ico a b) 1 (i/x)<=|f i|:=by
  rw[abs_eq_self.mpr (hpos _)]
  convert_to _<=f i*1
  ·ring
  apply mulL ?_ (hpos _)
  by_cases hi:(i/x)∈(Ico a b)<;>simp[hi]
 rw[tsum_eq_sum l1,divLe hx,mulA,mulA]
 apply sumLe l2 |>.trans
 have:=hcheby ⌈b*x⌉₊;simp only[norm_real,norm_eq_abs] at this;apply this.trans
 have:0<=C:=by have:=hcheby 1;simp only[cumsum,Finset.range_one,norm_real,
  Finset.sum_singleton,cast1,mul1] at this;exact (absN _).trans this
 refine mulL ?_ this
 apply (Nat.ceil_lt_add_one (by positivity)).le.trans
 linarith

lemma WI_sum_Iab_le' {f:NN->RR} (hpos:0<=f) {C:RR} (hcheby:chebyWith C f) (hb:0<b):
  ∀ᶠx:RR in topF,(∑'n,f n*indicator (Ico a b) 1 (n/x))/x<=C*2*b:=by
 filter_upwards[evGt (2/b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b:RR} (h:∀ᶠc in 𝓝[>] b,a<=c):a<=b:=by
 apply le_of_forall_gt;intro d hd
 have key:∀ᶠc in 𝓝[>] b,c<d:=by
  apply evMem (U:=Iio d) ?_ (fun x hx=>hx)
  rw[mem_nhdsWithin]
  refine ⟨Iio d,isOpen_Iio,hd,inter_subset_left⟩
 have ⟨x,h1,h2⟩:=(h.and key).exists
 linarith

lemma ge_of_eventually_nhdsWithin {a b:RR} (h:∀ᶠc in 𝓝[<] b,c<=a):b<=a:=by
 apply le_of_forall_lt;intro d hd
 have key:∀ᶠc in 𝓝[<] b,c>d:=by
  apply evMem (U:=Ioi d) ?_ (fun x hx=>hx)
  rw[mem_nhdsWithin]
  refine ⟨Ioi d,isOpen_Ioi,hd,inter_subset_left⟩
 have ⟨x,h1,h2⟩:=(h.and key).exists
 linarith

lemma WI_tendsto_aux (a b:RR) {A:RR} (hA:0<A):
  Tends (fun c=>c/A-(b-a)) (𝓝[>] (A*(b-a))) (𝓝[>] 0):=by
 rw[Metric.tendsto_nhdsWithin_nhdsWithin]
 intro ε hε
 refine ⟨A*ε,by positivity,?_⟩
 intro x hx1 hx2
 constructor
 ·simpa[lt_div_iff₀' hA]
 ·simp only[Real.dist_eq,dist_zero_right,rNorm] at hx2 ⊢
  have:|x/A-(b-a)|=|x-A*(b-a)|/A:=by
   rw[←abs_eq_self.mpr hA.le,←abs_div,abs_eq_self.mpr hA.le];congr;field_simp
  rwa[this,div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b:RR) {A:RR} (hA:0<A):
  Tends (fun c=>(b-a)-c/A) (𝓝[<] (A*(b-a))) (𝓝[>] 0):=by
 rw[Metric.tendsto_nhdsWithin_nhdsWithin]
 intro ε hε
 refine ⟨A*ε,by positivity,?_⟩
 intro x hx1 hx2
 constructor
 ·simpa[div_lt_iff₀' hA]
 ·simp only[Real.dist_eq,dist_zero_right,norm_eq_abs] at hx2 ⊢
  have:|(b-a)-x/A|=|A*(b-a)-x|/A:=by
   rw[←abs_eq_self.mpr hA.le,←abs_div,abs_eq_self.mpr hA.le];congr;field_simp
  rwa[this,div_lt_iff₀' hA,←neg_sub,abs_neg]

lemma residue_nonneg {f:NN->RR} (hpos:0<=f)
  (hf:∀(σ':RR),1<σ'->Summable (nterm (fun n=>↑(f n)) σ')) (hcheby:cheby fun n=>↑(f n))
  (hG:ContinuousOn G {s | 1<=s.re}) (hG':EqOn G (fun s=>LSeries (fun n=>↑(f n)) s-↑A/(s-1)) {s | 1<s.re}):0<=A:=by
 let S (g:RR->RR) (x:RR):=(∑'n,f n*g (n/x))/x
 have hSnonneg {g:RR->RR} (hg:0<=g):∀ᶠx:RR in topF,0<=S g x:=by
  filter_upwards[evGe 0] with x hx
  exact divNN (tsum_nonneg (fun i=>mulNN (hpos _) (hg _))) hx
 obtain ⟨ε,ψ,h1,h2,h3,h4,-⟩:=(interval_approx_sup pos1 one_lt_two).exists
 have key:=@wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
 have l2:0<=ψ:=by apply leT _ h4;apply indicator_nonneg;simp
 have l1:∀ᶠx in topF,0<=S ψ x:=hSnonneg l2
 have l3:0<=A*∫(y:RR) in Ioi 0,ψ y:=ge_of_tendsto key l1
 have l4:0<∫(y:RR) in Ioi 0,ψ y:=by
  have r1:0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ:=Eventually.of_forall l2
  have r2:IntegrableOn (fun y=>ψ y) (Ioi 0) volume:=
   (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
  have r3:Ico 1 2⊆Function.support ψ:=by intro x hx;have:=h4 x;simp[hx] at this ⊢;linarith
  have r4:Ico 1 2⊆Function.support ψ∩Ioi 0:=by
   simp only[subset_inter_iff,r3,true_and];apply Ico_subset_Icc_self.trans;rw[Icc_subset_Ioi_iff]<;>linarith
  have r5:1<=volume ((Function.support fun y=>ψ y)∩Ioi 0):=by convert! volume.mono r4;norm_num
  simpa[setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
 have:=divNN l3 l4.le;field_simp at this;exact this

lemma WienerIkeharaInterval {f:NN->RR} (hpos:0<=f) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}) (ha:0<a) (hb:a<=b):
  Tends (fun x:RR=>(∑'n,f n*(indicator (Ico a b) 1 (n/x)))/x) topF (nhds (A*(b-a))):=by

 by_cases hab:a=b
 ·simp[hab]
 replace hb:a<b:=lt_of_le_of_ne hb hab;clear hab

 let S (g:RR->RR) (x:RR):=(∑'n,f n*g (n/x))/x
 have hSnonneg {g:RR->RR} (hg:0<=g):∀ᶠx:RR in topF,0<=S g x:=by
  filter_upwards[evGe 0] with x hx
  refine divNN ?_ hx
  refine tsum_nonneg (fun i=>mulNN (hpos _) (hg _))
 have hA:0<=A:=residue_nonneg hpos hf hcheby hG hG'

 let Iab:RR->RR:=indicator (Ico a b) 1
 change Tends (S Iab) topF (𝓝 (A*(b-a)))
 have hIab:HasCS Iab:=by simpa[Iab,HasCS,tsupport,hb.ne] using isCompact_Icc
 have Iab_nonneg:∀ᶠx:RR in topF,0<=S Iab x:=hSnonneg (indicator_nonneg (by simp))
 have Iab2:IsBoundedUnder (·<=·) topF (S Iab):=by
  have ⟨C,hC⟩:=hcheby;exact ⟨C*2*b,WI_sum_Iab_le' hpos hC (by linarith)⟩
 have Iab3:IsBoundedUnder (·>=·) topF (S Iab):=⟨0,Iab_nonneg⟩
 have Iab0:IsCoboundedUnder (·>=·) topF (S Iab):=Iab2.isCoboundedUnder_ge
 have Iab1:IsCoboundedUnder (·<=·) topF (S Iab):=Iab3.isCoboundedUnder_le

 have sup_le:limsup (S Iab) topF<=A*(b-a):=by
  have l_sup:∀ᶠε in 𝓝[>] 0,limsup (S Iab) topF<=A*(b-a+ε):=by
   filter_upwards[interval_approx_sup ha hb] with ε ⟨ψ,h1,h2,h3,h4,h6⟩
   have l1:Tends (S ψ) topF _:=wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
   have l6:S Iab ≤ᶠ[topF] S ψ:=by
    filter_upwards[evGt 0] with x hx using WI_sum_le hpos h4 hx hIab h2
   have l5:IsBoundedUnder (·<=·) topF (S ψ):=l1.isBoundedUnder_le
   have l3:limsup (S Iab) topF<=limsup (S ψ) topF:=limsup_le_limsup l6 Iab1 l5
   apply l3.trans;rw[l1.limsup_eq];gcongr
  obtain rfl | h:=eq_or_ne A 0
  ·simpa using l_sup
  apply le_of_eventually_nhdsWithin
  have key:0<A:=lt_of_le_of_ne hA h.symm
  filter_upwards[WI_tendsto_aux a b key l_sup] with x hx
  simpa[mul_div_cancel₀ _ h] using hx

 have le_inf:A*(b-a)<=liminf (S Iab) topF:=by
  have l_inf:∀ᶠε in 𝓝[>] 0,A*(b-a-ε)<=liminf (S Iab) topF:=by
   filter_upwards[interval_approx_inf ha hb] with ε ⟨ψ,h1,h2,h3,h5,h6⟩
   have l1:Tends (S ψ) topF _:=wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
   have l2:S ψ ≤ᶠ[topF] S Iab:=by
    filter_upwards[evGt 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
   have l4:IsBoundedUnder (·>=·) topF (S ψ):=l1.isBoundedUnder_ge
   have l3:liminf (S ψ) topF<=liminf (S Iab) topF:=liminf_le_liminf l2 l4 Iab0
   apply leT ?_ l3;rw[l1.liminf_eq];gcongr
  obtain rfl | h:=eq_or_ne A 0
  ·simpa using l_inf
  apply ge_of_eventually_nhdsWithin
  have key:0<A:=lt_of_le_of_ne hA h.symm
  filter_upwards[WI_tendsto_aux' a b key l_inf] with x hx
  simpa[mul_div_cancel₀ _ h] using hx

 have:liminf (S Iab) topF<=limsup (S Iab) topF:=liminf_le_limsup Iab2 Iab3
 refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3<;>linarith

lemma lt_ceil_mul_iff (hx:0<x):n<⌈b*x⌉₊↔n/x<b:=by
 rw[div_lt_iff₀ hx,Nat.lt_ceil]

lemma ceil_mul_le_iff (hx:0<x):⌈a*x⌉₊<=n↔a<=n/x:=by
 rw[leDiv hx,Nat.ceil_le]

lemma mem_Ico_iff_div (hx:0<x):n∈Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊↔n/x∈Ico a b:=by
 rw[inIco,mem_Ico,ceil_mul_le_iff hx,lt_ceil_mul_iff hx]

lemma tsum_indicator {f:NN->RR} (hx:0<x):
  ∑'n,f n*(indicator (Ico a b) 1 (n/x))=∑n∈Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n:=by
 have l1:∀n∉Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n*indicator (Ico a b) 1 (↑n/x)=0:=by
  simp[mem_Ico_iff_div hx];tauto
 rw[tsum_eq_sum l1];apply sumEq rfl;simp only[mem_Ico_iff_div hx];intro n hn;simp[hn]

lemma WienerIkeharaInterval_discrete {f:NN->RR} (hpos:0<=f) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}) (ha:0<a) (hb:a<=b):
  Tends (fun x:RR=>(∑n∈Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n)/x) topF (nhds (A*(b-a))):=by
 apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
 filter_upwards[evGt 0] with x hx
 rw[tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f:NN->RR} (hpos:0<=f) (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}) (ha:0<a) (hb:a<=b):
  Tends (fun N:NN=>(∑n∈Finset.Ico ⌈a*N⌉₊ ⌈b*N⌉₊,f n)/N) topF (nhds (A*(b-a))):=
 WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp castTop

lemma tendsto_mul_ceil_div:
  Tends (fun (p:RR×NN)=>⌈p.1*p.2⌉₊/(p.2:RR)) (𝓝[>] 0 ×ˢ topF) (𝓝 0):=by
 rw[Metric.tendsto_nhds];intro δ hδ
 have l1:∀ᶠε:RR in 𝓝[>] 0,ε∈Ioo 0 (δ/2):=inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
 have l2:∀ᶠN:NN in topF,1<=δ/2*N:=by
  apply Tendsto.eventually_ge_atTop
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
 filter_upwards[l1.prod_mk l2] with (ε,N) ⟨⟨hε,h1⟩,h2⟩;dsimp only at*
 have l3:0<(N:RR):=by
  simp only[Nat.cast_pos,Nat.pos_iff_ne_zero];rintro rfl;simp[zero_lt_one.not_ge] at h2
 have l5:0<=ε*↑N:=by positivity
 have l6:ε*N<=δ/2*N:=mulLe h1.le leR (by positivity) (by positivity)
 simp only[dist_zero_right,norm_div,RCLike.norm_natCast,div_lt_iff₀ l3,gt_iff_lt]
 convert (Nat.ceil_lt_add_one l5).trans_le (addLe l6 h2) using 1;ring

def S (f:NN->𝕜) (ε:RR) (N:NN):𝕜:=(∑n∈Finset.Ico ⌈ε*N⌉₊ N,f n)/N

lemma S_sub_S {f:NN->𝕜} {ε:RR} {N:NN} (hε:ε<=1):S f 0 N-S f ε N=cumsum f ⌈ε*N⌉₊/N:=by
 have hceilN:⌈ε*N⌉₊<=N:=by
  simp only[Nat.ceil_le]
  exact mulLe1 N.cast_nonneg hε
 have r1:rng N=rng ⌈ε*N⌉₊∪Finset.Ico ⌈ε*N⌉₊ N:=by
  ext n
  simp only[memR,Finset.mem_union,inIco]
  omega
 have r2:Disjoint (rng ⌈ε*N⌉₊) (Finset.Ico ⌈ε*N⌉₊ N):=by
  rw[Finset.range_eq_Ico];apply Finset.Ico_disjoint_Ico_consecutive
 simp[S,r1,Finset.sum_union r2,cumsum,add_div]

lemma tendsto_S_S_zero {f:NN->RR} (hpos:0<=f) (hcheby:cheby f):
  TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) topF:=by
 rw[Metric.tendstoUniformlyOnFilter_iff];intro δ hδ
 have ⟨C,hC⟩:=hcheby
 have l1:∀ᶠ(p:RR×NN) in 𝓝[>] 0 ×ˢ topF,C*⌈p.1*p.2⌉₊/p.2<δ:=by
  have r1:=tendsto_mul_ceil_div.const_mul C
  simp only[mul_div_assoc',mul_zero] at r1;exact r1 (Iio_mem_nhds hδ)
 have:Ioc 0 1∈𝓝[>] (0:RR):=inter_mem_nhdsWithin _ (Iic_mem_nhds pos1)
 filter_upwards[l1,Eventually.prod_inl this _] with (ε,N) h1 h2
 have l2:‖cumsum f ⌈ε*↑N⌉₊/↑N‖<=C*⌈ε*N⌉₊/N:=by
  have r1:=hC ⌈ε*N⌉₊
  have r2:0<=cumsum f ⌈ε*N⌉₊:=by apply cumsum_nonneg hpos
  simp only[norm_real,norm_of_nonneg (hpos _),norm_div,
   norm_of_nonneg r2,Real.norm_natCast] at r1 ⊢
  apply divR r1 (by positivity)
 simpa[←S_sub_S h2.2] using! l2.trans_lt h1

lemma WienerIkeharaTheorem' {f:NN->RR} (hpos:0<=f)
  (hf:∀(σ':RR),1<σ'->Summable (nterm f σ'))
  (hcheby:cheby f) (hG:ContinuousOn G {s | 1<=s.re})
  (hG':Set.EqOn G (fun s=>LSeries f s-A/(s-1)) {s | 1<s.re}):
  Tends (fun N=>cumsum f N/N) topF (𝓝 A):=by

 convert_to Tends (S f 0) topF (𝓝 A);· ext N;simp[S,cumsum]
 apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
 ·have L0:Ioc 0 1∈𝓝[>] (0:RR):=inter_mem_nhdsWithin _ (Iic_mem_nhds pos1)
  apply evMem L0
  ·intro ε hε
   simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
 ·have:Tends (fun ε:RR=>ε) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  simpa using (this.const_sub 1).const_mul A

lemma vonMangoldt_cheby:cheby Λ:=by
 use ln 4+4
 intro N
 by_cases! h:N=0
 ·simp[h,cumsum]
 simp only[cumsum,norm_real,norm_eq_abs]
 rw[Nat.range_eq_Icc_zero_sub_one _ h,(by simp:N-1=⌊(N:RR)-1⌋₊)]
 simp_rw[absNN vmNN]
 rw[←Chebyshev.psi_eq_sum_Icc]
 grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
 gcongr
 linarith

lemma WeakPNT_AP_prelim {q:NN} {a:NN} (hq:q>=1) (ha:Nat.Coprime a q) (ha':a<q):
  ∃G: CC->CC,(ContinuousOn G {s | 1<=s.re})∧
  (Set.EqOn G (fun s=>LSeries (fun n=>if n%q=a then Λ n else 0) s-1/
   ((Nat.totient q)*(s-1))) {s | 1<s.re}):=by
 have:NeZero q:=NeZero.of_pos hq
 have hG:∃G:CC->CC,ContinuousOn G {s | 1<=s.re}∧Set.EqOn G
   (fun s=>LSeries (fun n=>if (n:ZMod q)=a then Λ n else 0) s-(q.totient:CC)⁻¹/(s-1)) {s | 1<s.re}:=by
  use vonMangoldt.LFunctionResidueClassAux (a:ZMod q),vonMangoldt.continuousOn_LFunctionResidueClassAux (q:=q) (a:=a)
  have:=vonMangoldt.eqOn_LFunctionResidueClassAux ((ZMod.isUnit_iff_coprime a q).mpr ha)
  convert this using 6;split<;>simp_all
 convert hG using 6
 ·simp[ZMod.natCast_eq_natCast_iff',modEq ha']
 ·rw[inv_eq_one_div,div_div]

lemma summable_vonMangoldt_div_rpow {s:RR} (hs:1<s):Summable (fun n=>Λ n/n^s):=by
 have h_log_bound:∀n:NN,(Λ n:RR)<=ln n:=fun n=>vonMangoldt_le_log
 suffices h_log_sum:Summable fun n:NN=>ln n/(n:RR)^s by
  exact .of_nonneg_of_le (fun n=>divNN vmNN (by positivity))
   (fun n=>divR (h_log_bound n) (by positivity)) h_log_sum
 have h_log_le_n_eps:∀ε>0,∃C>0,∀n:NN,n>=2->ln n/(n:RR)^s<=C*(n:RR)^(ε-s):=by
  intro ε hε_pos
  have ⟨C,hC_pos,hC⟩:∃C>0,∀n:NN,n>=2->ln n<=C*(n:RR)^ε:=by
   refine ⟨1/ε,by positivity,fun n hn=>?_⟩
   have:=log_le_sub_one_of_pos (by positivity:0<(n:RR)^ε)
   rw[log_rpow (by positivity)] at this
   nlinarith[rpow_pos_of_pos (by positivity:0<(n:RR)) ε,mul_div_cancel₀ 1 hε_pos.ne']
  refine ⟨C,hC_pos,fun n hn=>?_⟩
  rw[rpow_sub (by positivity)]
  exact leT (divR (hC n hn) (by positivity)) (by rw[divEq];ring_nf;norm_num)
 have ⟨C,_,hC⟩:∃C>0,∀n:NN,n>=2->ln n/(n:RR)^s<=C*(n:RR)^((s-1)/2-s):=
  h_log_le_n_eps ((s-1)/2) (by linarith)
 rw[←summable_nat_add_iff 2]
 exact Summable.of_nonneg_of_le (fun n=>divNN (log_nonneg (by norm_cast;omega))
  (rpow_nonneg (by positivity) _)) (fun n=>hC _ (by omega)) (Summable.mul_left _ <| by
   simpa using summable_nat_add_iff 2 |>.2 <| summable_nat_rpow.2 <| by linarith)

lemma WeakPNT_AP {q:NN} {a:NN} (hq:q>=1) (ha:a.Coprime q) (ha':a<q):
  Tends (fun N=>cumsum (fun n=>if n%q=a then Λ n else 0) N/N) topF (𝓝 (1/q.totient)):=by
 have h_summable:∀s:RR,1<s->Summable (fun n=>(if n%q=a then Λ n else 0)/n^s):=by
  intro s hs
  refine .of_nonneg_of_le (fun n=>?_) (fun n=>?_) (summable_vonMangoldt_div_rpow hs)
  ·split_ifs<;>positivity
  ·split_ifs<;>norm_num;exact divNN vmNN (by positivity)
 have ⟨G,hG₁,hG₂⟩:=WeakPNT_AP_prelim hq ha ha'
 convert WienerIkeharaTheorem' _ _ _ _ _ using 1
 ·use G
 ·intro n
  simp_all only[ge_iff_le,one_div,mul_inv_rev,Pi.ofNat_apply]
  split
  next h=>subst h;simp_all only[vmNN]
  next h=>simp_all only[le_refl]
 ·intro σ' hσ'
  specialize h_summable σ' hσ'
  simp_all only[ge_iff_le,one_div,mul_inv_rev]
  convert h_summable using 1
  ext
  simp only[nterm,norm_real,norm_eq_abs]
  ring_nf
  split_ifs<;>simp[*,mulC]
 ·have ⟨C,hC⟩:=vonMangoldt_cheby
  refine ⟨C,fun n=>leT ?_ (hC n)⟩
  unfold cumsum
  apply sumLe
  intro k hk
  by_cases h:k%q=a<;>simp[h]
 ·assumption
 ·convert hG₂ using 3
  ·exact tsum_congr fun n=>by cases n<;>aesop
  ·norm_num[divEq,mulA,mulC,mul_left_comm]
end

open Finset hiding val
-- Salt/Salt/LS/Vaughan.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma sum_le_add_lt (P:NN) (s:FS NN) (g:NN->RR):
  (∑c∈s.filter (·<=P),g c)+(∑c∈s.filter (P<·),g c)=∑c∈s,g c:=by
 have h:s.filter (P<·)=s.filter (fun c=>¬ c<=P):=
  filter_congr (fun c _=>by rw[not_le])
 rw[h,sum_filter_add_sum_filter_not]

private def vmLE (V:NN):ArFn RR:=
 ⟨fun c=>if c<=V then Λ c else 0,by simp⟩

@[simp] private lemma vmLE_apply (V c:NN):vmLE V c=if c<=V then Λ c else 0:=rfl

private lemma mu_mul_vmLE_mul_zeta (V:NN):
  (μ:ArFn RR)*(vmLE V*ζ)=vmLE V:=by
 rw[←mulA,mulC (μ:ArFn RR) (vmLE V),mulA,
   coe_moebius_mul_coe_zeta,mul1]

private lemma Tall_eq_zero {n:NN} (V:NN) (hn:V<n):
  (∑d∈n.divisors,(μ d:RR)*∑c∈(n/d).divisors.filter (·<=V),Λ c)=0:=by
 have hconv:(∑d∈n.divisors,(μ d:RR)*∑c∈(n/d).divisors.filter (·<=V),Λ c)
   = ((μ:ArFn RR)*(vmLE V*ζ)) n:=by
  rw[mul_apply,
    Nat.sum_divisorsAntidiagonal
     (fun a b=>(μ:ArFn RR) a*(vmLE V*ζ) b)]
  refine sumEq rfl (fun d _=>?_)
  rw[coe_mul_zeta_apply,intCoe_apply,sumF]
  simp only[vmLE_apply]
 rw[hconv,mu_mul_vmLE_mul_zeta,vmLE_apply,if_neg (by omega)]

lemma vaughan {U V:NN} (_hU:1<=U) (_hV:1<=V) {n:NN} (hn:V<n):
  Λ n
   = (∑d∈n.divisors.filter (·<=U),(μ d:RR)*ln ((n/d:NN):RR))
   - (∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
      (μ d:RR)*Λ c)
   + (∑d∈n.divisors.filter (U<·),∑c∈(n/d).divisors.filter (V<·),
      (μ d:RR)*Λ c):=by

 have hfull:Λ n=∑d∈n.divisors,(μ d:RR)*∑c∈(n/d).divisors,Λ c:=by
  conv_lhs=>rw[←moebius_mul_log_eq_vonMangoldt,mul_apply]
  rw[Nat.sum_divisorsAntidiagonal
     (fun a b=>(μ:ArFn RR) a*ArithmeticFunction.log b)]
  refine sumEq rfl (fun d _=>?_)
  rw[intCoe_apply,ArithmeticFunction.log_apply,←ArithmeticFunction.vonMangoldt_sum]

 have hTall:(∑d∈n.divisors,(μ d:RR)*∑c∈(n/d).divisors.filter (·<=V),Λ c)=0:=
  Tall_eq_zero V hn

 have hP1:(∑d∈n.divisors.filter (·<=U),(μ d:RR)*ln ((n/d:NN):RR))
   = ∑d∈n.divisors.filter (·<=U),(μ d:RR)*∑c∈(n/d).divisors,Λ c:=by
  refine sumEq rfl (fun d _=>?_)
  rw[←ArithmeticFunction.vonMangoldt_sum]

 have hP2:(∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
       (μ d:RR)*Λ c)
   = ∑d∈n.divisors.filter (·<=U),
     (μ d:RR)*∑c∈(n/d).divisors.filter (·<=V),Λ c:=by
  refine sumEq rfl (fun d _=>?_)
  rw[mulS]
 have hP3:(∑d∈n.divisors.filter (U<·),∑c∈(n/d).divisors.filter (V<·),
       (μ d:RR)*Λ c)
   = ∑d∈n.divisors.filter (U<·),
     (μ d:RR)*∑c∈(n/d).divisors.filter (V<·),Λ c:=by
  refine sumEq rfl (fun d _=>?_)
  rw[mulS]
 rw[hP1,hP2,hP3]

 have hbody:∀d∈n.divisors.filter (·<=U),
   (μ d:RR)*(∑c∈(n/d).divisors,Λ c)
    - (μ d:RR)*(∑c∈(n/d).divisors.filter (·<=V),Λ c)
   = (μ d:RR)*∑c∈(n/d).divisors.filter (V<·),Λ c:=by
  intro d _
  rw[←mul_sub]
  congr 1
  rw[←sum_le_add_lt V ((n/d).divisors) (fun c=>Λ c)]
  ring
 rw[←sumSub,sumEq rfl hbody,
   sum_le_add_lt U n.divisors
    (fun d=>(μ d:RR)*∑c∈(n/d).divisors.filter (V<·),Λ c)]

 rw[hfull]
 have hsplit:∀d∈n.divisors,
   (μ d:RR)*∑c∈(n/d).divisors,Λ c
   = (μ d:RR)*∑c∈(n/d).divisors.filter (·<=V),Λ c
    + (μ d:RR)*∑c∈(n/d).divisors.filter (V<·),Λ c:=by
  intro d _
  rw[←mul_add,sum_le_add_lt V ((n/d).divisors) (fun c=>Λ c)]
 rw[sumEq rfl hsplit,sumAdd,hTall,zero_add]

lemma vaughan_sum {U V:NN} (hU:1<=U) (hV:1<=V) (x:NN) (f:NN->CC):
  (∑n∈Ioc V x,(Λ n:CC)*f n)
   = (∑n∈Ioc V x,
     ((∑d∈n.divisors.filter (·<=U),
       (μ d:RR)*ln ((n/d:NN):RR):RR):CC)*f n)
   - (∑n∈Ioc V x,
     ((∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
       (μ d:RR)*Λ c:RR):CC)*f n)
   + (∑n∈Ioc V x,
     ((∑d∈n.divisors.filter (U<·),∑c∈(n/d).divisors.filter (V<·),
       (μ d:RR)*Λ c:RR):CC)*f n):=by
 rw[←sumSub,←sumAdd]
 refine sumEq rfl (fun n hn=>?_)
 have hn':V<n:=(inIoc.mp hn).1
 rw[vaughan hU hV hn']
 push_cast
 ring

end Salt.LS
end

-- Salt/Salt/LS/TypeSums.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma reindex_core {V x:NN} (P:NN->Prop) [DecidablePred P] (F:NN->NN->CC):
  (∑n∈Ioc V x,∑d∈n.divisors.filter P,F n d)
   = ∑d∈(Icc 1 x).filter P,
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),F (d*m) d:=by
 have hcomm:(∑n∈Ioc V x,∑d∈n.divisors.filter P,F n d)
   = ∑d∈(Icc 1 x).filter P,
     ∑n∈(Ioc V x).filter (d∣·),F n d:=by
  apply sum_comm'
  intro n d
  simp only[memF,inIoc,inIcc,Nat.mem_divisors]
  constructor
  ·rintro ⟨⟨hVn,hnx⟩,⟨hdvd,_hn0⟩,hP⟩
   have hdpos:0<d:=Nat.pos_of_dvd_of_pos hdvd (by omega)
   have hdx:d<=x:=leT (dvdLe (by omega) hdvd) hnx
   exact ⟨⟨⟨hVn,hnx⟩,hdvd⟩,⟨⟨hdpos,hdx⟩,hP⟩⟩
  ·rintro ⟨⟨⟨hVn,hnx⟩,hdvd⟩,⟨_hd,hP⟩⟩
   exact ⟨⟨hVn,hnx⟩,⟨hdvd,by omega⟩,hP⟩
 rw[hcomm]
 refine sumEq rfl (fun d hd=>?_)
 have hd1:0<d:=by
  have:=(inIcc.mp (memF.mp hd).1).1;omega
 refine sum_nbij' (fun n=>n/d) (fun m=>d*m) ?_ ?_ ?_ ?_ ?_
 ·intro n hn
  simp only[memF,inIoc,inIcc] at hn ⊢
  have ⟨⟨hVn,hnx⟩,hdvd⟩:=hn
  have hdn:d*(n/d)=n:=nMulDiv hdvd
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  ·have:=Nat.div_pos (dvdLe (by omega) hdvd) hd1;omega
  ·exact leT (divSelf n d) hnx
  ·rw[hdn];exact hVn
  ·rw[hdn];exact hnx
 ·intro m hm
  simp only[memF,inIoc,inIcc] at hm ⊢
  have ⟨⟨_hm1,_hmx⟩,hV,hx⟩:=hm
  exact ⟨⟨hV,hx⟩,Dvd.intro m rfl⟩
 ·intro n hn
  simp only[memF] at hn
  exact nMulDiv hn.2
 ·intro m _hm
  exact Nat.mul_div_cancel_left m hd1
 ·intro n hn
  simp only[memF] at hn
  rw[nMulDiv hn.2]

private lemma reindex_core_all {V x:NN} (F:NN->NN->CC):
  (∑n∈Ioc V x,∑d∈n.divisors,F n d)
   = ∑d∈Icc 1 x,
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),F (d*m) d:=by
 simpa only[filter_true] using reindex_core (fun _=>True) F

private lemma abs_moebius_real_le_one (d:NN):|(μ d:RR)|<=1:=by
 rw[←Int.cast_abs]
 exact_mod_cast abs_moebius_le_one

def typeICoeff (U V t:NN):RR:=
 ∑d∈t.divisors.filter (fun d=>d<=U∧t/d<=V),(μ d:RR)*Λ (t/d)

def typeIIData (V m:NN):RR:=
 ∑c∈m.divisors.filter (V<·),Λ c

lemma abs_typeICoeff_le (U V t:NN):|typeICoeff U V t|<=ln t:=by
 rw[typeICoeff]
 calc
  |∑d∈t.divisors.filter (fun d=>d<=U∧t/d<=V),(μ d:RR)*Λ (t/d)|
   <= ∑d∈t.divisors.filter (fun d=>d<=U∧t/d<=V),|(μ d:RR)*Λ (t/d)|:=
    abs_sum_le_sum_abs _ _
  _<=∑d∈t.divisors.filter (fun d=>d<=U∧t/d<=V),Λ (t/d):=by
    refine sumLe (fun d _=>?_)
    rw[abs_mul,absNN vmNN]
    calc
     |(μ d:RR)| *Λ (t/d)<=1*Λ (t/d):=
       mulR (abs_moebius_real_le_one d) vmNN
     _=Λ (t/d):=oneM _
  _<=∑d∈t.divisors,Λ (t/d):=
    sumSubLe (filtSub _ _)
     (fun d _ _=>vmNN)
  _=∑c∈t.divisors,Λ c:=Nat.sum_div_divisors t Λ
  _=ln t:=vonMangoldt_sum

lemma typeICoeff_eq_zero {U V t:NN} (h:U*V<t):typeICoeff U V t=0:=by
 rw[typeICoeff]
 apply sum_eq_zero
 intro d hd
 exfalso
 simp only[memF,Nat.mem_divisors] at hd
 have ⟨⟨hdvd,_⟩,hdU,htV⟩:=hd
 have ht:d*(t/d)=t:=nMulDiv hdvd
 have:t<=U*V:=by
  calc
   t=d*(t/d):=ht.symm
   _<=U*V:=nMulLe hdU htV
 omega

lemma typeIIData_nonneg (V m:NN):0<=typeIIData V m:=
 sum_nonneg (fun _ _=>vmNN)

lemma typeIIData_le_log (V m:NN):typeIIData V m<=ln m:=by
 rw[typeIIData]
 calc
  ∑c∈m.divisors.filter (V<·),Λ c
   <= ∑c∈m.divisors,Λ c:=
    sumSubLe (filtSub _ _)
     (fun _ _ _=>vmNN)
  _=ln m:=vonMangoldt_sum

private def muTr (U:NN):ArFn RR:=
 ⟨fun d=>if d<=U then (μ d:RR) else 0,by simp⟩

@[simp] private lemma muTr_apply (U d:NN):muTr U d=if d<=U then (μ d:RR) else 0:=rfl

private def vmTr (V:NN):ArFn RR:=
 ⟨fun c=>if c<=V then Λ c else 0,by simp⟩

@[simp] private lemma vmTr_apply (V c:NN):vmTr V c=if c<=V then Λ c else 0:=rfl

private lemma vmTr_mul_zeta_apply (V m:NN):
  (vmTr V*ζ) m=∑c∈m.divisors.filter (·<=V),Λ c:=by
 rw[coe_mul_zeta_apply,sumF]
 exact sumEq rfl (fun c _=>rfl)

private lemma typeICoeff_eq (U V t:NN):typeICoeff U V t=(muTr U*vmTr V) t:=by
 rw[mul_apply,Nat.sum_divisorsAntidiagonal (fun a b=>muTr U a*vmTr V b),
  typeICoeff,sumF]
 refine sumEq rfl (fun d _=>?_)
 rw[muTr_apply,vmTr_apply]
 split_ifs with h1 h2 h2<;>simp_all

private lemma muTr_vmTr_zeta_apply (U V n:NN):
  (muTr U*(vmTr V*ζ)) n
   = ∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
     (μ d:RR)*Λ c:=by
 rw[mul_apply,Nat.sum_divisorsAntidiagonal (fun a b=>muTr U a*(vmTr V*ζ) b),
  sumF]
 refine sumEq rfl (fun d _=>?_)
 rw[muTr_apply,vmTr_mul_zeta_apply]
 split_ifs with h
 ·rw[mulS]
 ·rw[zero_mul]

private lemma sigma2_inner (U V n:NN):
  (∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),(μ d:RR)*Λ c)
   = ∑t∈n.divisors,typeICoeff U V t:=by
 rw[←muTr_vmTr_zeta_apply,←mulA,coe_mul_zeta_apply]
 exact sumEq rfl (fun t _=>(typeICoeff_eq U V t).symm)

lemma typeI_one_eq {U V x:NN} (f:NN->CC):
  (∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (·<=U),
      (μ d:RR)*ln ((n/d:NN):RR):RR):CC)*f n)
   = ∑d∈(Icc 1 x).filter (·<=U),(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (ln ((m:NN):RR):CC)*f (d*m):=by
 have step:(∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (·<=U),
      (μ d:RR)*ln ((n/d:NN):RR):RR):CC)*f n)
   = ∑n∈Ioc V x,∑d∈n.divisors.filter (·<=U),
     (((μ d:RR)*ln ((n/d:NN):RR):RR):CC)*f n:=by
  refine sumEq rfl (fun n _=>?_)
  rw[cSum,sumM]
 rw[step,reindex_core (·<=U)
   (fun n d=>(((μ d:RR)*ln ((n/d:NN):RR):RR):CC)*f n)]
 refine sumEq rfl (fun d hd=>?_)
 rw[mulS]
 refine sumEq rfl (fun m _=>?_)
 have hd1:0<d:=by
  have:=(inIcc.mp (memF.mp hd).1).1;omega
 rw[Nat.mul_div_cancel_left m hd1]
 push_cast
 ring

lemma typeI_two_eq {U V x:NN} (f:NN->CC):
  (∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
      (μ d:RR)*Λ c:RR):CC)*f n)
   = ∑t∈Icc 1 x,(typeICoeff U V t:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),f (t*m):=by
 have step:(∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (·<=U),∑c∈(n/d).divisors.filter (·<=V),
      (μ d:RR)*Λ c:RR):CC)*f n)
   = ∑n∈Ioc V x,∑t∈n.divisors,(typeICoeff U V t:CC)*f n:=by
  refine sumEq rfl (fun n _=>?_)
  rw[sigma2_inner,cSum,sumM]
 rw[step,reindex_core_all (fun n t=>(typeICoeff U V t:CC)*f n)]
 refine sumEq rfl (fun t _=>?_)
 rw[mulS]

lemma typeII_eq {U V x:NN} (f:NN->CC):
  (∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (U<·),∑c∈(n/d).divisors.filter (V<·),
      (μ d:RR)*Λ c:RR):CC)*f n)
   = ∑d∈Ioc U x,(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (typeIIData V m:CC)*f (d*m):=by
 have step:(∑n∈Ioc V x,
    ((∑d∈n.divisors.filter (U<·),∑c∈(n/d).divisors.filter (V<·),
      (μ d:RR)*Λ c:RR):CC)*f n)
   = ∑n∈Ioc V x,∑d∈n.divisors.filter (U<·),
     (((μ d:RR)*typeIIData V (n/d):RR):CC)*f n:=by
  refine sumEq rfl (fun n _=>?_)
  rw[cSum,sumM]
  refine sumEq rfl (fun d _=>?_)
  have hc:(∑c∈(n/d).divisors.filter (V<·),(μ d:RR)*Λ c)
    = (μ d:RR)*typeIIData V (n/d):=by
   rw[typeIIData,mulS]
  rw[hc]
 rw[step,reindex_core (U<·) (fun n d=>(((μ d:RR)*typeIIData V (n/d):RR):CC)*f n)]
 have hrange:(Icc 1 x).filter (U<·)=Ioc U x:=by
  ext k;simp only[memF,inIcc,inIoc];omega
 rw[hrange]
 refine sumEq rfl (fun d hd=>?_)
 rw[mulS]
 refine sumEq rfl (fun m _=>?_)
 have hd1:0<d:=by
  have:=(inIoc.mp hd).1;omega
 rw[Nat.mul_div_cancel_left m hd1]
 push_cast
 ring

lemma tail_decomp {U V:NN} (hU:1<=U) (hV:1<=V) (x:NN) (f:NN->CC):
  (∑n∈Ioc V x,(Λ n:CC)*f n)
   = (∑d∈(Icc 1 x).filter (·<=U),(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (ln ((m:NN):RR):CC)*f (d*m))
   - (∑t∈Icc 1 x,(typeICoeff U V t:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),f (t*m))
   + (∑d∈Ioc U x,(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (typeIIData V m:CC)*f (d*m)):=by
 rw[vaughan_sum hU hV x f,typeI_one_eq,typeI_two_eq,typeII_eq]

end Salt.LS
end

-- Salt/Salt/LS/Dist.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

def dist₁ (x y:RR):RR:=|x-y-round (x-y)|

@[simp]
lemma dist₁_self (x:RR):dist₁ x x=0:=by simp[dist₁]

lemma dist₁_nonneg (x y:RR):0<=dist₁ x y:=absN _

lemma dist₁_le_half (x y:RR):dist₁ x y<=1/2:=abs_sub_round (x-y)

lemma dist₁_le_abs (x y:RR):dist₁ x y<=|x-y|:=by
 unfold dist₁
 simpa using round_le (x-y) 0

lemma dist₁_comm (x y:RR):dist₁ x y=dist₁ y x:=by
 have h1:dist₁ x y<=dist₁ y x:=by
  have:=round_le (x-y) (-round (y-x))
  have he:x-y-((-round (y-x):ZZ):RR)=-(y-x-round (y-x)):=by
   push_cast;ring
  rw[he,abs_neg] at this
  exact this
 have h2:dist₁ y x<=dist₁ x y:=by
  have:=round_le (y-x) (-round (x-y))
  have he:y-x-((-round (x-y):ZZ):RR)=-(x-y-round (x-y)):=by
   push_cast;ring
  rw[he,abs_neg] at this
  exact this
 exact le_antisymm h1 h2

lemma dist₁_triangle (x y z:RR):dist₁ x z<=dist₁ x y+dist₁ y z:=by
 unfold dist₁
 have h1:|x-z-round (x-z)|
   <= |x-z-((round (x-y)+round (y-z):ZZ):RR)|:=
  round_le (x-z) (round (x-y)+round (y-z))
 have h2:x-z-((round (x-y)+round (y-z):ZZ):RR)
   = (x-y-round (x-y))+(y-z-round (y-z)):=by push_cast;ring
 calc
  |x-z-round (x-z)|
   <= |x-z-((round (x-y)+round (y-z):ZZ):RR)|:=h1
  _=|(x-y-round (x-y))+(y-z-round (y-z))|:=by rw[h2]
  _<=|x-y-round (x-y)|+|y-z-round (y-z)|:=abs_add_le _ _

end Salt.LS
end

-- Salt/Salt/LS/Spacing.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.LS

open scoped BigOperators
open MeasureTheory intervalIntegral Set

lemma dist₁_le_sub_int (x y:RR) (k:ZZ):dist₁ x y<=|x-y-(k:RR)|:=by
 unfold dist₁
 exact round_le (x-y) k

end Salt.LS
end

-- Salt/Salt/ExpSum/Basic.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Finset
open scoped ComplexConjugate

def eR (x:RR):CC:=cExp (2*Real.pi*iC*x)

@[simp] lemma norm_eR (x:RR):‖eR x‖=1:=by
 have h:eR x=cExp (((2*Real.pi*x:RR):CC)*iC):=by
  rw[eR];congr 1;push_cast;ring
 rw[h,Complex.norm_exp_ofReal_mul_I]

lemma eR_add (x y:RR):eR (x+y)=eR x*eR y:=by
 rw[eR,eR,eR,←cExpAdd];congr 1;push_cast;ring

lemma eR_neg (x:RR):eR (-x)=(eR x)⁻¹:=by
 rw[eR,eR,←Complex.exp_neg];congr 1;push_cast;ring

lemma conj_eR (x:RR):conj (eR x)=eR (-x):=by
 rw[eR_neg];exact (Complex.inv_eq_conj (norm_eR x)).symm

lemma eR_mul_conj (x y:RR):eR x*conj (eR y)=eR (x-y):=by
 rw[conj_eR,←eR_add,←sub_eq_add_neg]

end Salt.ExpSum
end

-- Salt/Salt/ExpSum/Kusmin.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Real Finset

def eK (x:RR):CC:=cExp (((2*π*x:RR):CC)*iC)

@[simp] lemma eK_norm (x:RR):‖eK x‖=1:=by
 simp only[eK]
 exact Complex.norm_exp_ofReal_mul_I _

lemma eK_add (x y:RR):eK (x+y)=eK x*eK y:=by
 simp only[eK,←cExpAdd]
 congr 1
 push_cast;ring

lemma eK_add_intCast (x:RR) (k:ZZ):eK (x+(k:RR))=eK x:=by
 have h:(((2*π*(x+(k:RR))):RR):CC)*iC
   = (((2*π*x:RR)):CC)*iC+(k:CC)*(2*(π:CC)*iC):=by
  push_cast;ring
 simp only[eK,h,cExpAdd,Complex.exp_int_mul_two_pi_mul_I,mul1]

lemma eK_eq (s:RR):
  eK s=(rCos (2*π*s):CC)+(rSin (2*π*s):CC)*iC:=by
 simp only[eK,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma eK_re (s:RR):(eK s).re=rCos (2*π*s):=by
 rw[eK_eq]
 simp only[Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
  Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

lemma eK_im (s:RR):(eK s).im=rSin (2*π*s):=by
 rw[eK_eq]
 simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
  Complex.I_re,Complex.I_im,mul_zero,mul1,add_zero,zero_add]

lemma one_sub_eK_re (s:RR):(1-eK s).re=2*rSin (π*s)^2:=by
 have h1:(1-eK s).re=1-rCos (2*π*s):=by simp[eK_re]
 rw[h1,show (2:RR)*π*s=2*(π*s) by ring,Real.cos_two_mul]
 nlinarith[trigSq (π*s)]

lemma one_sub_eK_im (s:RR):(1-eK s).im=-(2*rSin (π*s)*rCos (π*s)):=by
 have h1:(1-eK s).im=-rSin (2*π*s):=by simp[eK_im]
 rw[h1,show (2:RR)*π*s=2*(π*s) by ring,Real.sin_two_mul]

lemma normSq_one_sub_eK (s:RR):Complex.normSq (1-eK s)=4*rSin (π*s)^2:=by
 rw[Complex.normSq_apply,one_sub_eK_re,one_sub_eK_im]
 nlinarith[trigSq (π*s)]

lemma norm_one_sub_eK (s:RR):‖1-eK s‖=2*|rSin (π*s)|:=by
 rw[Complex.norm_def,normSq_one_sub_eK]
 rw[show (4:RR)*rSin (π*s)^2=(2*|rSin (π*s)|)^2 by
    rw[mulP];rw[sq_abs];ring]
 exact Real.sqrt_sq (by positivity)

def wK (s:RR):CC:=(1-eK s)⁻¹

lemma wK_re (s:RR) (hs:rSin (π*s)≠0):(wK s).re=1/2:=by
 rw[wK,Complex.inv_re,normSq_one_sub_eK,one_sub_eK_re]
 have:rSin (π*s)^2≠0:=pow_ne_zero 2 hs
 field_simp
 ring

lemma wK_im (s:RR) (hs:rSin (π*s)≠0):
  (wK s).im=rCos (π*s)/(2*rSin (π*s)):=by
 rw[wK,Complex.inv_im,normSq_one_sub_eK,one_sub_eK_im]
 field_simp
 ring

lemma norm_wK (s:RR):‖wK s‖=1/(2*|rSin (π*s)|):=by
 rw[wK,norm_inv,norm_one_sub_eK,inv_eq_one_div]

lemma sin_pi_mul_pos {s:RR} (h0:0<s) (h1:s<1):0<rSin (π*s):=by
 apply Real.sin_pos_of_pos_of_lt_pi
 ·positivity
 ·nlinarith only[h1,piPos]

lemma sin_pi_mul_ge {δ s:RR} (hδ0:0<δ) (hδ:δ<=1/2) (hs1:δ<=s)
  (hs2:s<=1-δ):2*δ<=rSin (π*s):=by
 have hkey:∀t:RR,0<=t->t<=1/2->2*t<=rSin (π*t):=by
  intro t ht0 ht1
  have hj:=Real.mul_le_sin (x:=π*t) (by positivity) (by nlinarith[piPos])
  have hid:2/π*(π*t)=2*t:=by field_simp
  linarith[hid ▸ hj]
 by_cases h:s<=1/2
 ·exact leT (by linarith) (hkey s (by linarith) h)
 ·replace h:=not_le.mp h
  have hsym:rSin (π*s)=rSin (π*(1-s)):=by
   rw[show π*(1-s)=π-π*s by ring,Real.sin_pi_sub]
  rw[hsym]
  exact leT (by linarith) (hkey (1-s) (by linarith) (by linarith))

lemma wK_im_antitone {s₁ s₂:RR} (h1:0<s₁) (h12:s₁<=s₂) (h2:s₂<1):
  rCos (π*s₂)/(2*rSin (π*s₂))
   <= rCos (π*s₁)/(2*rSin (π*s₁)):=by
 have hs1:0<rSin (π*s₁):=sin_pi_mul_pos h1 (lt_of_le_of_lt h12 h2)
 have hs2:0<rSin (π*s₂):=sin_pi_mul_pos (lt_of_lt_of_le h1 h12) h2
 rw[divIff (by positivity) (by positivity)]
 have hsin:0<=rSin (π*s₂-π*s₁):=by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  ·nlinarith only[h12,piPos]
  ·nlinarith only[h2,h12,h1,piPos,mul_pos piPos h1]
 rw[Real.sin_sub] at hsin
 linarith only[hsin]

lemma norm_eq_abs_im_of_re_eq_zero {z:CC} (h:z.re=0):‖z‖=|z.im|:=by
 rw[Complex.norm_def,Complex.normSq_apply,h,zero_mul,zero_add,←sq,
  Real.sqrt_sq_eq_abs]

lemma abel_range (C B:NN->CC) (N:NN):
  ∑k∈rng (N+1),C k*(B k-B (k+1))
   = C 0*B 0-C N*B (N+1)+∑k∈rng N,(C (k+1)-C k)*B (k+1):=by
 induction N with
 |zero=>simp;ring
 |succ n ih=>rw[sumSucc,ih,sumSucc];ring

lemma kusmin_landau {f:NN->RR} {a b:NN} {δ:RR} {m:ZZ}
  (hδ0:0<δ) (hδ:δ<=1/2)
  (hg_lb:∀n,a<n->n<=b->(m:RR)+δ<=f (n+1)-f n)
  (hg_ub:∀n,a<n->n<=b->f (n+1)-f n<=(m:RR)+1-δ)
  (hmono:∀n,a<n->n<b->f (n+1)-f n<=f (n+2)-f (n+1)):
  ‖∑n∈Ioc a b,eK (f n)‖<=1/δ:=by
 rcases Nat.lt_or_ge a b with hab | hab
 ·
  set N:NN:=b-a-1 with hNdef
  have hbN:b=a+1+N:=by omega

  have hIoc:Ioc a b=Ico (a+1) (b+1):=by
   ext x;simp only[inIoc,inIco];omega
  rw[hIoc,sum_Ico_eq_sum_range,show b+1-(a+1)=N+1 by omega]

  set σ:NN->RR:=fun k=>f (a+1+k+1)-f (a+1+k)-(m:RR) with hσdef
  set B:NN->CC:=fun k=>eK (f (a+1+k)) with hBdef
  set W:NN->CC:=fun k=>wK (σ k) with hWdef

  have hσ_range:∀k,k<=N->δ<=σ k∧σ k<=1-δ:=by
   intro k hk
   have h1:a<a+1+k:=by omega
   have h2:a+1+k<=b:=by omega
   have hlb:=hg_lb (a+1+k) h1 h2
   have hub:=hg_ub (a+1+k) h1 h2
   simp only[hσdef];constructor<;>[linarith;linarith]
  have hsin_pos:∀k,k<=N->0<rSin (π*σ k):=by
   intro k hk
   have ⟨hl,hu⟩:=hσ_range k hk
   exact sin_pi_mul_pos (by linarith) (by linarith)
  have hsin_ge:∀k,k<=N->2*δ<=rSin (π*σ k):=by
   intro k hk
   have ⟨hl,hu⟩:=hσ_range k hk
   exact sin_pi_mul_ge hδ0 hδ hl hu
  have hσ_mono:∀k,k<N->σ k<=σ (k+1):=by
   intro k hk
   have h1:a<a+1+k:=by omega
   have h2:a+1+k<b:=by omega
   have:=hmono (a+1+k) h1 h2
   simp only[hσdef]
   have he:a+1+(k+1)=a+1+k+1:=by ring
   have he2:a+1+k+1+1=a+1+k+2:=by ring
   rw[he,he2];linarith

  have hWre:∀k,k<=N->(W k).re=1/2:=by
   intro k hk;simp only[hWdef];exact wK_re _ (ne_of_gt (hsin_pos k hk))
  have hWim:∀k,k<=N->
    (W k).im=rCos (π*σ k)/(2*rSin (π*σ k)):=by
   intro k hk;simp only[hWdef];exact wK_im _ (ne_of_gt (hsin_pos k hk))
  have hWmono:∀k,k<N->(W (k+1)).im<=(W k).im:=by
   intro k hk
   rw[hWim (k+1) (by omega),hWim k (by omega)]
   have ⟨hl,_⟩:=hσ_range k (by omega)
   have ⟨_,hu⟩:=hσ_range (k+1) (by omega)
   exact wK_im_antitone (by linarith) (hσ_mono k hk) (by linarith)
  have hWimabs:∀k,k<=N->|(W k).im|<=1/(4*δ):=by
   intro k hk
   have hs:=hsin_pos k hk
   have hsg:=hsin_ge k hk
   rw[hWim k hk,abs_div,abs_of_pos (mul_pos (by norm_num) hs)]
   rw[divIff (mul_pos (by norm_num) hs) (by positivity)]
   have hcos:|rCos (π*σ k)|<=1:=Real.abs_cos_le_one _
   linarith only[hsg,
     mulR hcos (by positivity:(0:RR)<=4*δ)]
  have hWnorm:∀k,k<=N->‖W k‖<=1/(4*δ):=by
   intro k hk
   simp only[hWdef,norm_wK]
   have hs:=hsin_pos k hk
   have hsg:=hsin_ge k hk
   rw[abs_of_pos hs]
   apply invLe (by positivity)
   linarith

  have hid:∀k,k<=N->W k*(B k-B (k+1))=B k:=by
   intro k hk
   have hne:1-eK (σ k)≠0:=by
    intro hzero
    rw[←norm_eq_zero,norm_one_sub_eK] at hzero
    have hs:=hsin_pos k hk
    have:|rSin (π*σ k)|=0:=by linarith[absN (rSin (π*σ k))]
    rw[abs_eq_zero] at this;linarith
   have hBrec:B (k+1)=B k*eK (σ k):=by
    simp only[hBdef]
    rw[show f (a+1+(k+1))=f (a+1+k)+(σ k+(m:RR)) by
       simp only[hσdef];ring]
    rw[eK_add,eK_add_intCast]
   rw[hBrec]
   have hfac:B k-B k*eK (σ k)=B k*(1-eK (σ k)):=by ring
   rw[hfac]
   simp only[hWdef,wK]
   rw[mulC (B k) (1-eK (σ k)),←mulA,inv_mul_cancel₀ hne,oneM]

  have hsumeq:∑k∈rng (N+1),B k
    = ∑k∈rng (N+1),W k*(B k-B (k+1)):=
   sumEq rfl fun k hk=>(hid k (by simpa using memR.mp hk)).symm
  have hBnorm:∀k,‖B k‖=1:=fun k=>by simp only[hBdef];exact eK_norm _
  rw[hsumeq,abel_range W B N]

  have hvar:∀k,k<N->‖W (k+1)-W k‖=(W k).im-(W (k+1)).im:=by
   intro k hk
   have hre:(W (k+1)-W k).re=0:=by
    rw[Complex.sub_re,hWre (k+1) (by omega),hWre k (by omega)];ring
   rw[norm_eq_abs_im_of_re_eq_zero hre,Complex.sub_im,
    abs_of_nonpos (by linarith[hWmono k hk])];ring
  have hvarsum:∑k∈rng N,‖W (k+1)-W k‖=(W 0).im-(W N).im:=by
   rw[sumEq rfl fun k hk=>hvar k (memR.mp hk)]
   exact sum_range_sub' (fun k=>(W k).im) N
  calc
   ‖W 0*B 0-W N*B (N+1)
       + ∑k∈rng N,(W (k+1)-W k)*B (k+1)‖
    <= ‖W 0*B 0-W N*B (N+1)‖
      + ‖∑k∈rng N,(W (k+1)-W k)*B (k+1)‖:=normAdd _ _
   _<=(‖W 0*B 0‖+‖W N*B (N+1)‖)
      + ∑k∈rng N,‖(W (k+1)-W k)*B (k+1)‖:=by
     gcongr
     ·exact normSub _ _
     ·exact normSum _ _
   _=(‖W 0‖+‖W N‖)+∑k∈rng N,‖W (k+1)-W k‖:=by
     simp only[normM,hBnorm,mul1]
   _=(‖W 0‖+‖W N‖)+((W 0).im-(W N).im):=by rw[hvarsum]
   _<=(1/(4*δ)+1/(4*δ))+(1/(4*δ)+1/(4*δ)):=by
     gcongr
     ·exact hWnorm 0 (by omega)
     ·exact hWnorm N (by omega)
     ·have h0:=leT (le_abs_self (W 0).im) (hWimabs 0 (by omega))
      have hN:=leT (neg_le_abs (W N).im) (hWimabs N (by omega))
      linarith
   _=1/δ:=by field_simp;ring
 ·
  rw[Ioc_eq_empty (by omega),sum_empty,norm_zero]
  positivity

end Salt.ExpSum
end

-- Salt/Salt/ExpSum/VdCorput2.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.ExpSum

open Real Finset

lemma step_accum {g:NN->RR} {a b:NN} {β:RR}
  (hstep:∀n,a<n->n<b->g (n+1)-g n<=β)
  (p:NN) (hp:a<p):
  ∀q,p<=q->q<=b->g q-g p<=((q:RR)-p)*β:=by
 intro q hpq
 induction q,hpq using Nat.le_induction with
 |base=>intro _;simp
 |succ q hpq ih=>
   intro hqb
   have h1:=ih (by omega)
   have h2:=hstep q (by omega) (by omega)
   have hexp:((q+1:NN):RR)-p=((q:RR)-p)+1:=by push_cast;ring
   rw[hexp,add_mul,oneM]
   linarith

lemma fibre_is_interval {g:NN->RR} {a b:NN}
  (hmono:∀p q,a<p->p<q->q<=b->g p<g q) (u v:RR):
  ∃a' b':NN,a<=a'∧b'<=b∧
   (Ioc a b).filter (fun n=>u<=g n∧g n<=v)=Ioc a' b':=by
 set T:=(Ioc a b).filter (fun n=>u<=g n∧g n<=v) with hTdef
 rcases T.eq_empty_or_nonempty with he | hne
 ·exact ⟨a,0,le_refl a,nNN b,by rw[he,Ioc_eq_empty (by omega)]⟩
 ·have hn0mem:T.min' hne∈T:=T.min'_mem hne
  have hn1mem:T.max' hne∈T:=T.max'_mem hne
  set n0:=T.min' hne with hn0def
  set n1:=T.max' hne with hn1def
  have ⟨hn0Ioc,hn0lb,hn0ub⟩:=memF.mp hn0mem
  have ⟨hn1Ioc,hn1lb,hn1ub⟩:=memF.mp hn1mem
  have ⟨ha0,hb0⟩:=inIoc.mp hn0Ioc
  have ⟨ha1,hb1⟩:=inIoc.mp hn1Ioc
  refine ⟨n0-1,n1,by omega,hb1,?_⟩
  ext x
  simp only[inIoc]
  constructor
  ·intro hx
   have hx0:n0<=x:=min'_le T x hx
   have hx1:x<=n1:=le_max' T x hx
   omega
  ·rintro ⟨hlt,hle⟩
   have hx0:n0<=x:=by omega
   have hxa:a<x:=by omega
   have hxb:x<=b:=leT hle hb1
   have hgx_lb:u<=g x:=by
    rcases eq_or_lt_of_le hx0 with h | h
    ·rw[←h];exact hn0lb
    ·exact leT hn0lb (le_of_lt (hmono n0 x ha0 h hxb))
   have hgx_ub:g x<=v:=by
    rcases eq_or_lt_of_le hle with h | h
    ·rw[h];exact hn1ub
    ·exact leT (le_of_lt (hmono x n1 hxa h hb1)) hn1ub
   exact memF.mpr ⟨inIoc.mpr ⟨hxa,hxb⟩,hgx_lb,hgx_ub⟩

lemma count_window {g:NN->RR} {a b:NN} {lam:RR} (hlam:0<lam)
  (hacc:∀p q,a<p->p<=q->q<=b->((q:RR)-p)*lam<=g q-g p)
  (u w:RR) (hw:0<=w):
  (((Ioc a b).filter (fun n=>u<=g n∧g n<u+w)).card:RR)
   <= w/lam+1:=by
 set T:=(Ioc a b).filter (fun n=>u<=g n∧g n<u+w) with hTdef
 rcases T.eq_empty_or_nonempty with he | hne
 ·rw[he]
  simp only[card_empty,cast0]
  have:0<=w/lam:=divNN hw (le_of_lt hlam)
  linarith
 ·have hn0mem:T.min' hne∈T:=T.min'_mem hne
  have hn1mem:T.max' hne∈T:=T.max'_mem hne
  set n0:=T.min' hne with hn0def
  set n1:=T.max' hne with hn1def
  have ⟨hn0Ioc,hn0lb,hn0ub⟩:=memF.mp hn0mem
  have ⟨hn1Ioc,hn1lb,hn1ub⟩:=memF.mp hn1mem
  have ⟨ha0,hb0⟩:=inIoc.mp hn0Ioc
  have ⟨ha1,hb1⟩:=inIoc.mp hn1Ioc
  have hn01:n0<=n1:=T.min'_le_max' hne
  have hsub:T⊆Icc n0 n1:=by
   intro x hx
   rw[inIcc]
   exact ⟨min'_le T x hx,le_max' T x hx⟩
  have hcard:T.card<=(Icc n0 n1).card:=cardLe hsub
  rw[nCard] at hcard
  have hcardR:(T.card:RR)<=(n1:RR)-n0+1:=by
   calc
    (T.card:RR)<=((n1+1-n0:NN):RR):=mod_cast hcard
    _=(n1:RR)-n0+1:=by rw[castSub (by omega)];push_cast;ring
  have hspread:((n1:RR)-n0)*lam<=g n1-g n0:=hacc n0 n1 ha0 hn01 hb1
  have hgdiff:g n1-g n0<w:=by linarith
  have hn1n0:(n1:RR)-n0<=w/lam:=by
   rw[leDiv hlam];linarith
  linarith

lemma vdC_second_derivative {f:NN->RR} {a b:NN} {lam c:RR}
  (hab:a<=b) (hlam:0<lam) (hc:1<=c)
  (h2nd_lb:∀n,a<n->n<b->
    lam<=(f (n+1+1)-f (n+1))-(f (n+1)-f n))
  (h2nd_ub:∀n,a<n->n<b->
    (f (n+1+1)-f (n+1))-(f (n+1)-f n)<=c*lam):
  ‖∑n∈Ioc a b,eK (f n)‖
   <= 8*(c*((b:RR)-a)*Real.sqrt lam+1/Real.sqrt lam):=by
 set g:NN->RR:=fun n=>f (n+1)-f n with hgdef
 set δ:=Real.sqrt lam with hδdef
 have hδpos:0<δ:=Real.sqrt_pos.mpr hlam
 have hne:δ≠0:=ne_of_gt hδpos

 have hstep_lb:∀n,a<n->n<b->lam<=g (n+1)-g n:=by
  intro n h1 h2;have:=h2nd_lb n h1 h2;simpa only[hgdef] using this
 have hstep_ub:∀n,a<n->n<b->g (n+1)-g n<=c*lam:=by
  intro n h1 h2;have:=h2nd_ub n h1 h2;simpa only[hgdef] using this

 have hacc_hi:∀p q,a<p->p<=q->q<=b->g q-g p<=((q:RR)-p)*(c*lam):=by
  intro p q hp hpq hqb;exact step_accum hstep_ub p hp q hpq hqb
 have hacc_lo:∀p q,a<p->p<=q->q<=b->((q:RR)-p)*lam<=g q-g p:=by
  intro p q hp hpq hqb
  have hstep':∀n,a<n->n<b->(fun m=>-g m) (n+1)-(fun m=>-g m) n<=-lam:=by
   intro n hn1 hn2;dsimp only;linarith[hstep_lb n hn1 hn2]
  have key:-g q- -g p<=((q:RR)-p)*(-lam):=
   step_accum (g:=fun m=>-g m) hstep' p hp q hpq hqb
  rw[mul_neg] at key;linarith
 have hstrictmono:∀p q,a<p->p<q->q<=b->g p<g q:=by
  intro p q hp hpq hqb
  have h:=hacc_lo p q hp (le_of_lt hpq) hqb
  have hpos:(0:RR)<((q:RR)-p)*lam:=by
   apply mul_pos _ hlam
   have:(p:RR)<q:=mod_cast hpq
   linarith
  linarith
 by_cases hsmall:lam<=1/4
 ·
  have hδhalf:δ<=1/2:=by
   rw[hδdef,show (1:RR)/2=Real.sqrt (1/4) by
    rw[show (1/4:RR)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
   exact rootLe hsmall
  have hδsq:lam=δ^2:=by rw[hδdef];exact (sqRoot (le_of_lt hlam)).symm
  have hδlam:δ/lam=1/δ:=by rw[hδsq,sq];field_simp
  rcases eq_or_lt_of_le hab with hEq | haltb
  ·
   have hEq2:b=a:=hEq.symm
   subst hEq2
   rw[Ioc_self,sum_empty,norm_zero]
   simp only[sub_self,mul_zero,zero_mul,zero_add]
   positivity
  ·
   have hLpos:(0:RR)<(b:RR)-a:=by
    have:(a:RR)<b:=mod_cast haltb
    linarith
   have hLnn:(0:RR)<=(b:RR)-a:=le_of_lt hLpos
   set φ:NN->ZZ:=fun n=>⌊g n⌋ with hφdef
   set K:=(Ioc a b).image φ with hKdef
   have hmaps:∀n∈Ioc a b,φ n∈K:=fun n hn=>mem_image_of_mem φ hn

   have hStep1:‖∑n∈Ioc a b,eK (f n)‖
     <= ∑k∈K,‖∑n∈(Ioc a b).filter (fun n=>φ n=k),eK (f n)‖:=by
    rw[←sum_fiberwise_of_maps_to hmaps (fun n=>eK (f n))]
    exact normSum _ _

   have hfibre:∀k∈K,
     ‖∑n∈(Ioc a b).filter (fun n=>φ n=k),eK (f n)‖<=3/δ+2:=by
    intro k _
    set Fk:=(Ioc a b).filter (fun n=>φ n=k) with hFkdef
    set Gk:=(Ioc a b).filter
     (fun n=>(k:RR)+δ<=g n∧g n<=(k:RR)+1-δ) with hGkdef
    have hGsub:Gk⊆Fk:=by
     intro n hn
     rw[hGkdef,memF] at hn
     have ⟨hnIoc,hlb,hub⟩:=hn
     rw[hFkdef,memF]
     refine ⟨hnIoc,?_⟩
     rw[hφdef]
     exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    have hsplit:∑n∈Fk,eK (f n)
      = (∑n∈Fk \ Gk,eK (f n))+(∑n∈Gk,eK (f n)):=
     (sum_sdiff hGsub).symm
    rw[hsplit]
    refine leT (normAdd _ _) ?_

    have hgood:‖∑n∈Gk,eK (f n)‖<=1/δ:=by
     have ⟨a',b',ha',hb',hGeq⟩:=
      fibre_is_interval hstrictmono ((k:RR)+δ) ((k:RR)+1-δ)
     have hGkeq:Gk=Ioc a' b':=by rw[hGkdef];exact hGeq
     rw[hGkeq]
     apply kusmin_landau hδpos hδhalf
     ·intro n hn1 hn2
      have hnmem:n∈Gk:=by rw[hGkeq];exact inIoc.mpr ⟨hn1,hn2⟩
      rw[hGkdef,memF] at hnmem
      exact hnmem.2.1
     ·intro n hn1 hn2
      have hnmem:n∈Gk:=by rw[hGkeq];exact inIoc.mpr ⟨hn1,hn2⟩
      rw[hGkdef,memF] at hnmem
      exact hnmem.2.2
     ·intro n hn1 hn2
      exact le_of_lt (hstrictmono n (n+1) (by omega) (by omega) (by omega))

    have hbad:‖∑n∈Fk \ Gk,eK (f n)‖<=2/δ+2:=by
     have hcardbound:((Fk \ Gk).card:RR)<=2/δ+2:=by
      set Left:=(Ioc a b).filter
       (fun n=>(k:RR)<=g n∧g n<(k:RR)+δ) with hLeftdef
      set Right:=(Ioc a b).filter
       (fun n=>(k:RR)+1-δ<=g n∧g n<(k:RR)+1-δ+δ) with hRightdef
      have hsubLR:Fk \ Gk⊆Left∪Right:=by
       intro n hn
       rw[mem_sdiff] at hn
       have ⟨hnFk,hnGk⟩:=hn
       rw[hFkdef,memF] at hnFk
       have ⟨hnIoc,hφk⟩:=hnFk
       rw[hφdef] at hφk
       have ⟨hgk1,hgk2⟩:=Int.floor_eq_iff.mp hφk
       rw[hGkdef,memF,not_and] at hnGk
       have hnotpred:=hnGk hnIoc
       rw[not_and_or] at hnotpred
       rw[mem_union]
       rcases hnotpred with h | h
       ·left
        rw[hLeftdef,memF]
        rw[not_le] at h
        exact ⟨hnIoc,hgk1,h⟩
       ·right
        rw[hRightdef,memF]
        rw[not_le] at h
        refine ⟨hnIoc,le_of_lt h,?_⟩
        have he:(k:RR)+1-δ+δ=(k:RR)+1:=by ring
        rw[he];exact hgk2
      have hcLR:(Fk \ Gk).card<=Left.card+Right.card:=
       leT (cardLe hsubLR) (card_union_le Left Right)
      have hLeftC:(Left.card:RR)<=δ/lam+1:=
       count_window hlam hacc_lo (k:RR) δ (le_of_lt hδpos)
      have hRightC:(Right.card:RR)<=δ/lam+1:=
       count_window hlam hacc_lo ((k:RR)+1-δ) δ (le_of_lt hδpos)
      rw[hδlam] at hLeftC hRightC
      have hcast:((Fk \ Gk).card:RR)<=(Left.card:RR)+(Right.card:RR):=by
       exact_mod_cast hcLR
      have hbridge:(2:RR)/δ=1/δ+1/δ:=by ring
      linarith[hcast,hLeftC,hRightC,hbridge]
     calc
      ‖∑n∈Fk \ Gk,eK (f n)‖
       <= ∑n∈Fk \ Gk,‖eK (f n)‖:=normSum _ _
      _=∑n∈Fk \ Gk,(1:RR):=by simp[eK_norm]
      _=((Fk \ Gk).card:RR):=by rw[sumK,nsmulEq,mul1]
      _<=2/δ+2:=hcardbound
    have hbridge:(3:RR)/δ=2/δ+1/δ:=by ring
    linarith[hgood,hbad,hbridge]

   have hStep2:∑k∈K,
     ‖∑n∈(Ioc a b).filter (fun n=>φ n=k),eK (f n)‖
     <= (K.card:RR)*(3/δ+2):=by
    calc
     ∑k∈K,‖∑n∈(Ioc a b).filter (fun n=>φ n=k),eK (f n)‖
      <= ∑_k∈K,(3/δ+2):=sumLe hfibre
     _=(K.card:RR)*(3/δ+2):=by rw[sumK,nsmulEq]

   have hKcard:(K.card:RR)<=c*lam*((b:RR)-a)+2:=by
    have hφmono:∀n∈Ioc a b,φ (a+1)<=φ n∧φ n<=φ b:=by
     intro n hn
     have ⟨hna,hnb⟩:=inIoc.mp hn
     simp only[hφdef]
     refine ⟨Int.floor_mono ?_,Int.floor_mono ?_⟩
     ·rcases eq_or_lt_of_le (Nat.succ_le_of_lt hna) with h | h
      ·exact eqLe (congrArg g h)
      ·exact le_of_lt (hstrictmono (a+1) n (by omega) h hnb)
     ·rcases eq_or_lt_of_le hnb with h | h
      ·exact eqLe (congrArg g h)
      ·exact le_of_lt (hstrictmono n b hna h (le_refl b))
    have hKsub:K⊆Icc (φ (a+1)) (φ b):=by
     intro z hz
     rw[hKdef,inImg] at hz
     obtain ⟨n,hn,rfl⟩:=hz
     rw[inIcc]
     exact hφmono n hn
    have hmemA:a+1∈Ioc a b:=
     inIoc.mpr ⟨by omega,by omega⟩
    have hφab:φ (a+1)<=φ b:=(hφmono (a+1) hmemA).2
    have hcardZ:(K.card:ZZ)<=φ b+1-φ (a+1):=by
     have h1:K.card<=(Icc (φ (a+1)) (φ b)).card:=cardLe hKsub
     have h2:((Icc (φ (a+1)) (φ b)).card:ZZ)=φ b+1-φ (a+1):=by
      rw[Int.card_Icc,Int.toNat_of_nonneg (show (0:ZZ)<=φ b+1-φ (a+1) by omega)]
     calc
      (K.card:ZZ)<=((Icc (φ (a+1)) (φ b)).card:ZZ):=mod_cast h1
      _=φ b+1-φ (a+1):=h2
    have hKR:(K.card:RR)<=(φ b:RR)+1-(φ (a+1):RR):=by
     calc
      (K.card:RR)=((K.card:ZZ):RR):=by push_cast;ring
      _<=((φ b+1-φ (a+1):ZZ):RR):=mod_cast hcardZ
      _=(φ b:RR)+1-(φ (a+1):RR):=by push_cast;ring
    have hfb:(φ b:RR)<=g b:=by rw[hφdef];exact Int.floor_le (g b)
    have hfa:g (a+1)-1<(φ (a+1):RR):=by
     rw[hφdef];exact Int.sub_one_lt_floor (g (a+1))
    have hgub:=hacc_hi (a+1) b (by omega) (by omega) (le_refl b)
    have hclam:(0:RR)<=c*lam:=mulNN (by linarith) (le_of_lt hlam)
    have hgub2:g b-g (a+1)<=c*lam*((b:RR)-a):=by
     have hstep:((b:RR)-(a+1))*(c*lam)<=c*lam*((b:RR)-a):=by
      linarith only[hclam]
     push_cast at hgub
     linarith[hgub,hstep]
    linarith[hKR,hfb,hfa,hgub2]

   have hfinal:(K.card:RR)*(3/δ+2)<=8*(c*((b:RR)-a)*δ+1/δ):=by
    have hcleared:(c*lam*((b:RR)-a)+2)*(3+2*δ)
      <= 8*(c*((b:RR)-a)*δ)*δ+8:=by
     rw[hδsq]
     linarith only
       [hδhalf,mulNN
       (mulNN (mulNN (by linarith:(0:RR)<=c) hLnn) (sqNN δ))
       (by linarith:(0:RR)<=5-2*δ)]
    have e1:(c*lam*((b:RR)-a)+2)*(3/δ+2)
      = ((c*lam*((b:RR)-a)+2)*(3+2*δ))/δ:=by field_simp
    have e2:8*(c*((b:RR)-a)*δ+1/δ)
      = (8*(c*((b:RR)-a)*δ)*δ+8)/δ:=by field_simp
    calc
     (K.card:RR)*(3/δ+2)
      <= (c*lam*((b:RR)-a)+2)*(3/δ+2):=
       mulR hKcard (by positivity)
     _=((c*lam*((b:RR)-a)+2)*(3+2*δ))/δ:=e1
     _<=(8*(c*((b:RR)-a)*δ)*δ+8)/δ:=
       (div_le_div_iff_of_pos_right hδpos).mpr hcleared
     _=8*(c*((b:RR)-a)*δ+1/δ):=e2.symm
   calc
    ‖∑n∈Ioc a b,eK (f n)‖
     <= ∑k∈K,‖∑n∈(Ioc a b).filter (fun n=>φ n=k),eK (f n)‖:=hStep1
    _<=(K.card:RR)*(3/δ+2):=hStep2
    _<=8*(c*((b:RR)-a)*δ+1/δ):=hfinal
 ·
  have hbig:(1:RR)/4<lam:=not_le.mp hsmall
  have hδhalf:(1:RR)/2<δ:=by
   rw[hδdef,show (1:RR)/2=Real.sqrt (1/4) by
    rw[show (1/4:RR)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
   exact Real.sqrt_lt_sqrt (by norm_num) hbig
  have hL:(0:RR)<=(b:RR)-a:=by
   have:(a:RR)<=b:=mod_cast hab
   linarith
  have hnorm:‖∑n∈Ioc a b,eK (f n)‖<=(b:RR)-a:=by
   calc
    ‖∑n∈Ioc a b,eK (f n)‖
     <= ∑n∈Ioc a b,‖eK (f n)‖:=normSum _ _
    _=∑n∈Ioc a b,(1:RR):=by simp[eK_norm]
    _=((Ioc a b).card:RR):=by rw[sumK,nsmulEq,mul1]
    _=(b:RR)-a:=by rw[Nat.card_Ioc,castSub hab]
  have hcδ:(1:RR)/2<=c*δ:=by
   linarith only[hδhalf,mulNN (sub_nonneg.mpr hc) (le_of_lt hδpos)]
  have hbound:(b:RR)-a<=8*(c*((b:RR)-a)*δ):=by
   linarith only[hL,mulNN hL (by linarith[hcδ]:(0:RR)<=c*δ-1/2)]
  have h1δ:(0:RR)<=1/δ:=by positivity
  calc
   ‖∑n∈Ioc a b,eK (f n)‖<=(b:RR)-a:=hnorm
   _<=8*(c*((b:RR)-a)*δ):=hbound
   _<=8*(c*((b:RR)-a)*δ+1/δ):=by linarith

end Salt.ExpSum
end

-- Salt/Salt/MR/MinorArcVaughan.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.MR

open Finset ArithmeticFunction Salt.LS Salt.ExpSum
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

lemma eK_eq_eR (x:RR):eK x=eR x:=by
 rw[eK,eR]
 congr 1
 push_cast
 ring

lemma norm_one_sub_eR (s:RR):‖1-eR s‖=2*|rSin (Real.pi*s)|:=by
 rw[←eK_eq_eR];exact norm_one_sub_eK s

lemma eR_add_intCast (x:RR) (k:ZZ):eR (x+(k:RR))=eR x:=by
 rw[←eK_eq_eR,←eK_eq_eR];exact eK_add_intCast x k

lemma eR_mul_natCast (θ:RR) (m:NN):eR (θ*m)=eR θ^m:=by
 induction m with
 |zero=>simp[eR]
 |succ n ih=>
   have hcast:θ*((n+1:NN):RR)=θ*n+θ:=by push_cast;ring
   rw[hcast,eR_add,ih,pow_succ]

lemma dist₁_eq_sub_zero (x y:RR):dist₁ x y=dist₁ (x-y) 0:=by
 simp only[dist₁,sub_zero]

lemma abs_sin_pi_mul_add_intCast (x:RR) (k:ZZ):
  |rSin (Real.pi*(x+(k:RR)))|=|rSin (Real.pi*x)|:=by
 have h1:=norm_one_sub_eR (x+(k:RR))
 have h2:=norm_one_sub_eR x
 rw[eR_add_intCast,h2] at h1
 linarith

lemma two_mul_dist₁_le_abs_sin (θ:RR):2*dist₁ θ 0<=|rSin (Real.pi*θ)|:=by
 have hkey:∀t:RR,0<=t->t<=1/2->2*t<=rSin (Real.pi*t):=by
  intro t ht0 ht1
  have hjordan:=Real.mul_le_sin (x:=Real.pi*t) (by positivity)
   (by nlinarith only[ht1,piPos])
  have hid:2/Real.pi*(Real.pi*t)=2*t:=by
   field_simp
  linarith
 have hd:dist₁ θ 0=|θ-(round θ:RR)|:=by simp only[dist₁,sub_zero]
 have habs:|θ-(round θ:RR)|<=1/2:=abs_sub_round θ
 have h1:2*|θ-(round θ:RR)|<=rSin (Real.pi*|θ-(round θ:RR)|):=
  hkey _ (absN _) habs
 have h2:rSin (Real.pi*|θ-(round θ:RR)|)
   <= |rSin (Real.pi*(θ-(round θ:RR)))|:=by
  rcases abs_cases (θ-(round θ:RR)) with ⟨he,_⟩ | ⟨he,_⟩
  ·rw[he];exact le_abs_self _
  ·rw[he,show Real.pi*(-(θ-(round θ:RR)))=-(Real.pi*(θ-(round θ:RR))) by ring,
    Real.sin_neg]
   exact neg_le_abs _
 have h3:|rSin (Real.pi*θ)|=|rSin (Real.pi*(θ-(round θ:RR)))|:=by
  have:=abs_sin_pi_mul_add_intCast (θ-(round θ:RR)) (round θ)
  rwa[show θ-(round θ:RR)+(round θ:RR)=θ by ring] at this
 rw[hd,h3]
 linarith

lemma inv_le_dist₁_intCast_div {t:ZZ} {q:NN} (hq:0<q) (h:¬ ((q:ZZ)∣t)):
  1/(q:RR)<=dist₁ ((t:RR)/(q:RR)) 0:=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 have hd:dist₁ ((t:RR)/(q:RR)) 0
   = |(t:RR)/(q:RR)-(round ((t:RR)/(q:RR)):RR)|:=by
  simp only[dist₁,sub_zero]
 set j:ZZ:=round ((t:RR)/(q:RR)) with hj
 have hne:t-j*(q:ZZ)≠0:=by
  intro hz
  exact h ⟨j,by linear_combination hz⟩
 have h1:(1:RR)<=|(t:RR)-(j:RR)*(q:RR)|:=by
  have hz:=Int.one_le_abs hne
  have hz':((1:ZZ):RR)<=((|t-j*(q:ZZ)|:ZZ):RR):=mod_cast hz
  rw[Int.cast_abs] at hz'
  push_cast at hz'
  exact hz'
 rw[hd,show (t:RR)/(q:RR)-(j:RR)=((t:RR)-(j:RR)*(q:RR))/(q:RR) by
  field_simp,abs_div,abs_of_pos hQ]
 gcongr

lemma vaughan_expSum {U V:NN} (hU:1<=U) (hV:1<=V) (x:NN) (α:RR):
  (∑n∈Ioc V x,(Λ n:CC)*eR (α*(n:RR)))
   = (∑d∈(Icc 1 x).filter (·<=U),(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (ln ((m:NN):RR):CC)*eR (α*((d*m:NN):RR)))
   - (∑t∈Icc 1 x,(typeICoeff U V t:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),
      eR (α*((t*m:NN):RR)))
   + (∑d∈Ioc U x,(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (typeIIData V m:CC)*eR (α*((d*m:NN):RR))):=
 Salt.LS.tail_decomp hU hV x (fun n=>eR (α*(n:RR)))

lemma norm_moebius_le (d:NN):‖((μ d:ZZ):CC)‖<=1:=by
 have hcast:((μ d:ZZ):CC)=((((μ d:ZZ):RR)):CC):=by push_cast;ring
 rw[hcast,normR,rNorm]
 calc
  |((μ d:ZZ):RR)|=((|(μ d:ZZ)|:ZZ):RR):=by rw[Int.cast_abs]
  _<=((1:ZZ):RR):=mod_cast abs_moebius_le_one
  _=1:=by norm_num

lemma norm_typeICoeff_le (U V t:NN):‖((typeICoeff U V t:RR):CC)‖<=ln t:=by
 rw[normR,rNorm]
 exact abs_typeICoeff_le U V t

lemma norm_typeIIData_le (V m:NN):‖((typeIIData V m:RR):CC)‖<=ln m:=by
 rw[normR,rNorm,absNN (typeIIData_nonneg V m)]
 exact typeIIData_le_log V m

lemma geom_phase_card_bound (θ:RR) {M₁ M₂:NN} (h:M₁<=M₂):
  ‖∑m∈Ioc M₁ M₂,eR (θ*(m:RR))‖<=(M₂:RR)-(M₁:RR):=by
 calc
  ‖∑m∈Ioc M₁ M₂,eR (θ*(m:RR))‖
   <= ∑m∈Ioc M₁ M₂,‖eR (θ*(m:RR))‖:=normSum _ _
  _=(M₂:RR)-(M₁:RR):=by
    simp only[norm_eR,sumK,Nat.card_Ioc,nsmulEq,mul1]
    rw[castSub h]

lemma geom_phase_dist_bound (θ:RR) (M₁ M₂:NN) (hθ:dist₁ θ 0≠0):
  ‖∑m∈Ioc M₁ M₂,eR (θ*(m:RR))‖<=1/(2*dist₁ θ 0):=by
 have hd0:0<dist₁ θ 0:=lt_of_le_of_ne (dist₁_nonneg θ 0) (Ne.symm hθ)
 have hsin:4*dist₁ θ 0<=‖1-eR θ‖:=by
  rw[norm_one_sub_eR];linarith[two_mul_dist₁_le_abs_sin θ]
 have hz1:eR θ≠1:=by
  intro hz
  rw[hz] at hsin
  simp only[sub_self,norm_zero] at hsin
  linarith
 have hsum:∑m∈Ioc M₁ M₂,eR (θ*(m:RR))
   = eR θ^(M₁+1)*∑i∈rng (M₂-M₁),eR θ^i:=by
  have hIoc:Ioc M₁ M₂=Ico (M₁+1) (M₂+1):=by
   ext k;simp only[inIoc,inIco];omega
  rw[hIoc,sum_Ico_eq_sum_range]
  rw[show M₂+1-(M₁+1)=M₂-M₁ by omega,mulS]
  refine sumEq rfl (fun i _=>?_)
  rw[eR_mul_natCast,←powA]
 rw[hsum,normM,normP,norm_eR,one_pow,oneM,geom_sum_eq hz1,norm_div,
  norm_sub_rev (eR θ) 1]
 have h2:‖eR θ^(M₂-M₁)-1‖<=2:=by
  calc
   ‖eR θ^(M₂-M₁)-1‖<=‖eR θ^(M₂-M₁)‖+‖(1:CC)‖:=normSub _ _
   _=2:=by rw[normP,norm_eR,one_pow,norm_one];norm_num
 rw[divIff (by linarith) (by positivity)]
 have hstep:‖eR θ^(M₂-M₁)-1‖*(2*dist₁ θ 0)<=2*(2*dist₁ θ 0):=
  mulR h2 (by positivity)
 linarith

def minTerm (Y t:RR):RR:=if t=0 then Y else min Y (1/(2*t))

lemma minTerm_le_left (Y t:RR):minTerm Y t<=Y:=by
 unfold minTerm;split
 ·exact leR
 ·exact min_le_left _ _

lemma minTerm_le_inv {t:RR} (Y:RR) (ht:t≠0):minTerm Y t<=1/(2*t):=by
 unfold minTerm;rw[if_neg ht];exact min_le_right _ _

lemma minTerm_nonneg {Y t:RR} (hY:0<=Y) (ht:0<=t):0<=minTerm Y t:=by
 unfold minTerm;split
 ·exact hY
 ·rename_i h
  exact le_min hY (by positivity)

lemma minTerm_mono_left {Y Y' t:RR} (h:Y<=Y'):minTerm Y t<=minTerm Y' t:=by
 unfold minTerm;split
 ·exact h
 ·exact min_le_min h leR

lemma geom_phase_bound (θ:RR) {M₁ M₂:NN} (h:M₁<=M₂):
  ‖∑m∈Ioc M₁ M₂,eR (θ*(m:RR))‖
   <= minTerm ((M₂:RR)-(M₁:RR)) (dist₁ θ 0):=by
 unfold minTerm
 by_cases ht:dist₁ θ 0=0
 ·rw[if_pos ht];exact geom_phase_card_bound θ h
 ·rw[if_neg ht]
  exact le_min (geom_phase_card_bound θ h) (geom_phase_dist_bound θ M₁ M₂ ht)

def blockExc (α:RR) (q M:NN) (u:RR):FS NN:=
 (Ioc M (M+q)).filter (fun n=>dist₁ ((n:RR)*α) u<=1/(2*(q:RR)))

lemma sum_range_inv_succ_le (n:NN):
  ∑i∈rng n,(1:RR)/((i:RR)+1)<=1+ln n:=by
 have h:=harmonic_le_one_add_log n
 have hcast:((harmonic n:ℚ):RR)=∑i∈rng n,(1:RR)/((i:RR)+1):=by
  rw[harmonic]
  push_cast
  simp[one_div]
 rwa[hcast] at h

lemma minsum_residue_count {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) (M:NN) (u:RR):
  (blockExc α q M u).card<=6:=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 have hc0:0<=c:=by
  by_contra hcon
  push Not at hcon
  have hneg:c/(q:RR)^2<0:=div_neg_of_neg_of_pos hcon (by positivity)
  linarith[absN (α-(a:RR)/(q:RR)),happ]
 set v:RR:=u-(M:RR)*α with hv
 set L:ZZ:=⌈(q:RR)*v-5/2⌉ with hL

 set W:NN->ZZ:=fun n=>
  a*((n-M:NN):ZZ)
   - (q:ZZ)*round (((a*((n-M:NN):ZZ):ZZ):RR)/(q:RR)-v) with hW
 have hcard:(Icc L (L+5)).card=6:=by
  rw[Int.card_Icc,show L+5+1-L=6 by ring]
  rfl

 have hkey:∀n∈blockExc α q M u,|((W n:ZZ):RR)-(q:RR)*v|<=5/2:=by
  intro n hn
  simp only[blockExc,memF,inIoc] at hn
  have ⟨⟨hn1,hn2⟩,hn3⟩:=hn
  have hmn:(n:RR)=(M:RR)+((n-M:NN):RR):=by
   have hsplit:(n-M:NN)+M=n:=by omega
   calc
    (n:RR)=(((n-M:NN)+M:NN):RR):=by rw[hsplit]
    _=(M:RR)+((n-M:NN):RR):=by push_cast;ring
  have hmq:((n-M:NN):RR)<=(q:RR):=by
   have:(n-M:NN)<=q:=by omega
   exact_mod_cast this
  have hmnn:(0:RR)<=((n-M:NN):RR):=by positivity

  have hphase:(n:RR)*α-u=((n-M:NN):RR)*α-v:=by rw[hmn,hv];ring
  have hdelta:|((n-M:NN):RR)*(α-(a:RR)/(q:RR))|<=c/(q:RR):=by
   rw[abs_mul,absNN hmnn]
   calc
    ((n-M:NN):RR)*|α-(a:RR)/(q:RR)|<=(q:RR)*(c/(q:RR)^2):=
      mulLe hmq happ (absN _) (le_of_lt hQ)
    _=c/(q:RR):=by field_simp

  have hx:dist₁ ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v) 0
    <= 5/(2*(q:RR)):=by
   have hstep1:=dist₁_triangle ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v)
    (((n-M:NN):RR)*α-v) 0
   have hstep2:dist₁ ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v)
     (((n-M:NN):RR)*α-v)<=c/(q:RR):=by
    refine leT (dist₁_le_abs _ _) ?_
    have hrw:(((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v
      - (((n-M:NN):RR)*α-v)
      = -(((n-M:NN):RR)*(α-(a:RR)/(q:RR))):=by
     push_cast
     field_simp
     ring
    rw[hrw,abs_neg]
    exact hdelta
   have hstep3:dist₁ (((n-M:NN):RR)*α-v) 0<=1/(2*(q:RR)):=by
    rw[←hphase,←dist₁_eq_sub_zero]
    exact hn3
   have hcq:c/(q:RR)<=2/(q:RR):=by gcongr
   have harith:2/(q:RR)+1/(2*(q:RR))=5/(2*(q:RR)):=by
    field_simp;ring
   linarith
  simp only[dist₁,sub_zero] at hx
  have hmul:|(((a*((n-M:NN):ZZ):ZZ)):RR)
    - (q:RR)*((round ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v):ZZ):RR)
    - (q:RR)*v|<=5/2:=by
   have hexp:(((a*((n-M:NN):ZZ):ZZ)):RR)
     - (q:RR)*((round ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v):ZZ):RR)
     - (q:RR)*v
     = (q:RR)*((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v
       - ((round ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v):ZZ):RR)):=by
    field_simp
    ring
   rw[hexp,abs_mul,abs_of_pos hQ]
   calc
    (q:RR)*|(((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v
       - ((round ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v):ZZ):RR)|
     <= (q:RR)*(5/(2*(q:RR))):=by
      exact mulL hx (le_of_lt hQ)
    _=5/2:=by field_simp
  have hgoal:((W n:ZZ):RR)
    = (((a*((n-M:NN):ZZ):ZZ)):RR)
     - (q:RR)*((round ((((a*((n-M:NN):ZZ):ZZ)):RR)/(q:RR)-v):ZZ):RR):=by
   simp only[hW]
   push_cast
   ring
  rw[hgoal]
  exact hmul
 refine leT (card_le_card_of_injOn W ?_ ?_) (eqLe hcard)
 ·
  intro n hn
  rw[mem_coe] at hn
  have hb:=hkey n hn
  rw[mem_coe,inIcc]
  have hlow:(q:RR)*v-5/2<=((W n:ZZ):RR):=by
   rw[abs_le] at hb;linarith[hb.1]
  have hhigh:((W n:ZZ):RR)<=(q:RR)*v+5/2:=by
   rw[abs_le] at hb;linarith[hb.2]
  constructor
  ·exact Int.ceil_le.mpr hlow
  ·have hLge:(q:RR)*v-5/2<=(L:RR):=Int.le_ceil _
   have:((W n:ZZ):RR)<=((L+5:ZZ):RR):=by push_cast;linarith
   exact_mod_cast this
 ·
  intro n hn n' hn' heq
  rw[mem_coe] at hn hn'
  simp only[blockExc,memF,inIoc] at hn hn'
  obtain ⟨⟨hn1,hn2⟩,-⟩:=hn
  obtain ⟨⟨hn1',hn2'⟩,-⟩:=hn'

  have hdvd:(q:ZZ)∣a*(((n-M:NN):ZZ)-((n'-M:NN):ZZ)):=by
   simp only[hW] at heq
   refine ⟨round (((a*((n-M:NN):ZZ):ZZ):RR)/(q:RR)-v)
    - round (((a*((n'-M:NN):ZZ):ZZ):RR)/(q:RR)-v),?_⟩
   linear_combination heq
  have hcop':IsCoprime ((q:ZZ)) a:=by
   rw[Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm];exact hcop
  have hdvd':(q:ZZ)∣(((n-M:NN):ZZ)-((n'-M:NN):ZZ)):=by
   exact hcop'.dvd_of_dvd_mul_left hdvd
  have hlt:|(((n-M:NN):ZZ)-((n'-M:NN):ZZ))|<(q:ZZ):=by
   rw[abs_lt]
   omega
  have hzero:=Int.eq_zero_of_abs_lt_dvd hdvd' hlt
  omega

lemma minsum_block_core {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) (M:NN)
  (Y:NN->RR) (hY:∀n,0<=Y n):
  ∑n∈Ioc M (M+q),minTerm (Y n) (dist₁ ((n:RR)*α) 0)
   <= (∑n∈blockExc α q M 0,Y n)+12*(q:RR)*(1+ln q):=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 set f:NN->RR:=fun n=>minTerm (Y n) (dist₁ ((n:RR)*α) 0) with hf
 set g:NN->NN:=fun n=>(round ((q:RR)*dist₁ ((n:RR)*α) 0)).toNat with hg

 have hgmaps:∀n∈Ioc M (M+q),g n∈rng (q+1):=by
  intro n _
  simp only[hg,memR]
  have hle:dist₁ ((n:RR)*α) 0<=1/2:=dist₁_le_half _ _
  have hnn:(0:RR)<=dist₁ ((n:RR)*α) 0:=dist₁_nonneg _ _
  have hbound:round ((q:RR)*dist₁ ((n:RR)*α) 0)<=(q:ZZ):=by
   rw[round_eq]
   refine Int.lt_add_one_iff.mp (Int.floor_lt.mpr ?_)
   push_cast
   nlinarith only[hle,hQ,(castNN _:0<=↑q)]
  have hcast:=Int.toNat_le.mpr hbound
  omega

 have hband:∀n j:NN,g n=j->
   |(q:RR)*dist₁ ((n:RR)*α) 0-(j:RR)|<=1/2:=by
  intro n j hj
  have hnn:(0:RR)<=(q:RR)*dist₁ ((n:RR)*α) 0:=by
   have:=dist₁_nonneg ((n:RR)*α) 0;positivity
  have hround0:0<=round ((q:RR)*dist₁ ((n:RR)*α) 0):=by
   rw[round_eq];exact Int.floor_nonneg.mpr (by linarith)
  have hjeq:round ((q:RR)*dist₁ ((n:RR)*α) 0)=(j:ZZ):=by
   simp only[hg] at hj
   omega
  have hab:=abs_sub_round ((q:RR)*dist₁ ((n:RR)*α) 0)
  rw[hjeq] at hab
  push_cast at hab
  exact hab

 have hzero:∑n∈(Ioc M (M+q)).filter (fun n=>g n=0),f n
   <= ∑n∈blockExc α q M 0,Y n:=by
  refine leT (sumLe (fun n _=>minTerm_le_left (Y n) _)) ?_
  refine sumSubLe ?_ (fun n _ _=>hY n)
  intro n hn
  simp only[memF,inIoc] at hn
  have ⟨hnI,hn0⟩:=hn
  have hb:=hband n 0 hn0
  simp only[cast0,sub_zero] at hb
  simp only[blockExc,memF,inIoc]
  refine ⟨hnI,?_⟩
  have hnn:(0:RR)<=dist₁ ((n:RR)*α) 0:=dist₁_nonneg _ _
  rw[absNN (by positivity)] at hb
  rw[leDiv (by positivity)]
  linarith

 have hfibcard:∀i:NN,
   ((Ioc M (M+q)).filter (fun n=>g n=i+1)).card<=12:=by
  intro i
  have hsub:(Ioc M (M+q)).filter (fun n=>g n=i+1)
    ⊆ blockExc α q M (((i:RR)+1)/(q:RR))
     ∪ blockExc α q M (-(((i:RR)+1)/(q:RR))):=by
   intro n hn
   simp only[memF,inIoc] at hn
   have ⟨hnI,hj⟩:=hn
   have hb:=hband n (i+1) hj
   push_cast at hb
   have hdist:|dist₁ ((n:RR)*α) 0-((i:RR)+1)/(q:RR)|<=1/(2*(q:RR)):=by
    have hrw:dist₁ ((n:RR)*α) 0-((i:RR)+1)/(q:RR)
      = ((q:RR)*dist₁ ((n:RR)*α) 0-((i:RR)+1))/(q:RR):=by
     field_simp
    rw[hrw,abs_div,abs_of_pos hQ,divIff hQ (by positivity)]
    nlinarith only[hb,(castNN _:0<=↑q)]
   have hdr:dist₁ ((n:RR)*α) 0=|(n:RR)*α-(round ((n:RR)*α):RR)|:=by
    simp only[dist₁,sub_zero]
   rcases le_or_gt 0 ((n:RR)*α-(round ((n:RR)*α):RR)) with hpos | hneg
   ·refine mem_union_left _ ?_
    simp only[blockExc,memF,inIoc]
    refine ⟨hnI,?_⟩
    refine leT
     (dist₁_le_sub_int ((n:RR)*α) (((i:RR)+1)/(q:RR)) (round ((n:RR)*α))) ?_
    rw[show (n:RR)*α-((i:RR)+1)/(q:RR)-(round ((n:RR)*α):RR)
      = ((n:RR)*α-(round ((n:RR)*α):RR))-((i:RR)+1)/(q:RR) by ring]
    rwa[hdr,absNN hpos] at hdist
   ·refine mem_union_right _ ?_
    simp only[blockExc,memF,inIoc]
    refine ⟨hnI,?_⟩
    refine leT
     (dist₁_le_sub_int ((n:RR)*α) (-(((i:RR)+1)/(q:RR))) (round ((n:RR)*α))) ?_
    rw[show (n:RR)*α- -(((i:RR)+1)/(q:RR))-(round ((n:RR)*α):RR)
      = -((-((n:RR)*α-(round ((n:RR)*α):RR)))-((i:RR)+1)/(q:RR)) by ring,
     abs_neg]
    rwa[hdr,abs_of_neg hneg] at hdist
  calc
   ((Ioc M (M+q)).filter (fun n=>g n=i+1)).card
    <= (blockExc α q M (((i:RR)+1)/(q:RR))
      ∪ blockExc α q M (-(((i:RR)+1)/(q:RR)))).card:=cardLe hsub
   _<=(blockExc α q M (((i:RR)+1)/(q:RR))).card
      + (blockExc α q M (-(((i:RR)+1)/(q:RR)))).card:=card_union_le _ _
   _<=6+6:=addLe (minsum_residue_count hq hc hcop happ M _)
      (minsum_residue_count hq hc hcop happ M _)
 have hfibsum:∀i:NN,
   ∑n∈(Ioc M (M+q)).filter (fun n=>g n=i+1),f n
    <= 12*((q:RR)/((i:RR)+1)):=by
  intro i
  have hterm:∀n∈(Ioc M (M+q)).filter (fun n=>g n=i+1),
    f n<=(q:RR)/((i:RR)+1):=by
   intro n hn
   simp only[memF] at hn
   have hb:=hband n (i+1) hn.2
   push_cast at hb
   rw[abs_le] at hb
   have hdlow:((i:RR)+1)/(2*(q:RR))<=dist₁ ((n:RR)*α) 0:=by
    rw[divLe (by positivity)]
    linarith only[hb,(castNN _:0<=↑i)]
   have hdpos:0<dist₁ ((n:RR)*α) 0:=
    lt_of_lt_of_le (by positivity) hdlow
   calc
    f n<=1/(2*dist₁ ((n:RR)*α) 0):=minTerm_le_inv _ (ne_of_gt hdpos)
    _<=(q:RR)/((i:RR)+1):=by
      rw[divIff (by positivity) (by positivity)]
      linarith only[hb,(castNN _:0<=↑i)]
  have hcnt:(((Ioc M (M+q)).filter (fun n=>g n=i+1)).card:RR)<=12:=by
   exact_mod_cast hfibcard i
  calc
   ∑n∈(Ioc M (M+q)).filter (fun n=>g n=i+1),f n
    <= ((Ioc M (M+q)).filter (fun n=>g n=i+1)).card
      • ((q:RR)/((i:RR)+1)):=sumCard _ _ _ hterm
   _=(((Ioc M (M+q)).filter (fun n=>g n=i+1)).card:RR)
      * ((q:RR)/((i:RR)+1)):=by rw[nsmulEq]
   _<=12*((q:RR)/((i:RR)+1)):=
     mulR hcnt (by positivity)
 rw[←sum_fiberwise_of_maps_to hgmaps f,sum_range_succ']
 have hsum1:∑i∈rng q,
   (∑n∈(Ioc M (M+q)).filter (fun n=>g n=i+1),f n)
    <= 12*(q:RR)*(1+ln q):=by
  calc
   ∑i∈rng q,
     (∑n∈(Ioc M (M+q)).filter (fun n=>g n=i+1),f n)
    <= ∑i∈rng q,12*((q:RR)/((i:RR)+1)):=
     sumLe (fun i _=>hfibsum i)
   _=12*(q:RR)*∑i∈rng q,(1:RR)/((i:RR)+1):=by
     rw[mulS]
     refine sumEq rfl (fun i _=>?_)
     ring
   _<=12*(q:RR)*(1+ln q):=by
     have hh:=sum_range_inv_succ_le q
     nlinarith only[hh,(castNN _:0<=↑q)]
 linarith[hzero,hsum1]

lemma minsum_block {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) (M:NN) {Y:RR} (hY:0<=Y):
  ∑n∈Ioc M (M+q),minTerm Y (dist₁ ((n:RR)*α) 0)
   <= 6*Y+12*(q:RR)*(1+ln q):=by
 have hcore:=minsum_block_core hq hc hcop happ M (fun _=>Y) (fun _=>hY)
 have hexc:∑_n∈blockExc α q M 0,Y<=6*Y:=by
  rw[sumK,nsmulEq]
  have hc6:((blockExc α q M 0).card:RR)<=6:=by
   exact_mod_cast minsum_residue_count hq hc hcop happ M (0:RR)
  exact mulR hc6 hY
 linarith

private lemma sum_Ioc_blocks (F:NN->RR) (D q K:NN):
  ∑n∈Ioc D (D+K*q),F n
   = ∑k∈rng K,∑n∈Ioc (D+k*q) (D+k*q+q),F n:=by
 induction K with
 |zero=>simp
 |succ K ih=>
   rw[sumSucc,←ih,show D+(K+1)*q=D+K*q+q by ring]
   exact (sum_Ioc_consecutive F (nLeAdd _ _) (nLeAdd _ _)).symm

lemma minsum_shift {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) (D H:NN) {Y:RR} (hY:0<=Y):
  ∑n∈Ioc D (D+H),minTerm Y (dist₁ ((n:RR)*α) 0)
   <= ((H:RR)/(q:RR)+1)*(6*Y+12*(q:RR)*(1+ln q)):=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 have hlogq:0<=ln q:=lnNN (mod_cast hq)
 have hHK:H<=(H/q+1)*q:=by
  rcases Nat.lt_or_ge H ((H/q+1)*q) with h | h
  ·omega
  ·exfalso
   have hle:H/q+1<=H/q:=(nLeDiv hq).mpr h
   omega
 have hnn:∀n:NN,0<=minTerm Y (dist₁ ((n:RR)*α) 0):=
  fun n=>minTerm_nonneg hY (dist₁_nonneg _ _)
 have hbr:0<=6*Y+12*(q:RR)*(1+ln q):=by positivity
 calc
  ∑n∈Ioc D (D+H),minTerm Y (dist₁ ((n:RR)*α) 0)
   <= ∑n∈Ioc D (D+(H/q+1)*q),minTerm Y (dist₁ ((n:RR)*α) 0):=
    sumSubLe
     (Ioc_subset_Ioc_right (by omega)) (fun n _ _=>hnn n)
  _=∑k∈rng (H/q+1),
     ∑n∈Ioc (D+k*q) (D+k*q+q),minTerm Y (dist₁ ((n:RR)*α) 0):=
    sum_Ioc_blocks _ D q _
  _<=∑_k∈rng (H/q+1),(6*Y+12*(q:RR)*(1+ln q)):=
    sumLe (fun k _=>minsum_block hq hc hcop happ (D+k*q) hY)
  _=((H/q+1:NN):RR)*(6*Y+12*(q:RR)*(1+ln q)):=by
    rw[sumK,cardR,nsmulEq]
  _<=((H:RR)/(q:RR)+1)*(6*Y+12*(q:RR)*(1+ln q)):=by
    refine mulR ?_ hbr
    push_cast
    have:=Nat.cast_div_le (α:=RR) (m:=H) (n:=q)
    linarith

lemma four_mul_ge_of_mem_blockExc_zero {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) {d:NN} (hd:d∈blockExc α q 0 0):
  (q:RR)<=4*(d:RR):=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 simp only[blockExc,memF,inIoc,zero_add] at hd
 have ⟨⟨hd1,hd2⟩,hd3⟩:=hd
 have hdR:(0:RR)<(d:RR):=mod_cast hd1
 rcases eq_or_lt_of_le hd2 with heq | hlt
 ·rw[heq];linarith
 ·have hnotdvd:¬ ((q:ZZ)∣((d:ZZ)*a)):=by
   intro hdvd
   have hcop':IsCoprime ((q:ZZ)) a:=by
    rw[Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm];exact hcop
   have hqd:(q:ZZ)∣(d:ZZ):=hcop'.dvd_of_dvd_mul_right hdvd
   have:q<=d:=dvdLe (by omega) (mod_cast hqd)
   omega
  have hlow:=inv_le_dist₁_intCast_div (t:=(d:ZZ)*a) (q:=q) (by omega) hnotdvd
  have hstep:dist₁ ((((d:ZZ)*a:ZZ):RR)/(q:RR)) ((d:RR)*α)
    <= (d:RR)*(c/(q:RR)^2):=by
   refine leT (dist₁_le_abs _ _) ?_
   have hrw:(((d:ZZ)*a:ZZ):RR)/(q:RR)-(d:RR)*α
     = -((d:RR)*(α-(a:RR)/(q:RR))):=by
    push_cast
    field_simp
    ring
   rw[hrw,abs_neg,abs_mul,absNN (le_of_lt hdR)]
   exact mulL happ (le_of_lt hdR)
  have htri:=dist₁_triangle ((((d:ZZ)*a:ZZ):RR)/(q:RR)) ((d:RR)*α) 0
  have hkey:1/(q:RR)<=(d:RR)*(2/(q:RR)^2)+1/(2*(q:RR)):=by
   have hmono:(d:RR)*(c/(q:RR)^2)<=(d:RR)*(2/(q:RR)^2):=by
    gcongr
   linarith
  have h2q:(0:RR)<2*(q:RR)^2:=by positivity
  have e1:1/(q:RR)*(2*(q:RR)^2)=2*(q:RR):=by field_simp
  have e2:((d:RR)*(2/(q:RR)^2)+1/(2*(q:RR)))*(2*(q:RR)^2)
    = 4*(d:RR)+(q:RR):=by field_simp;ring
  have hmul:=mulR hkey (le_of_lt h2q)
  rw[e1,e2] at hmul
  linarith

lemma minsum_d_dependent {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q)
  (hc:c<=2) (hcop:Int.gcd a (q:ZZ)=1)
  (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2) {X:RR} (hX:0<=X)
  {D:NN} (hD:1<=D):
  ∑d∈Icc 1 D,minTerm (X/(d:RR)) (dist₁ ((d:RR)*α) 0)
   <= 30*(X/(q:RR))*(1+ln (2*(D:RR)))
    + 12*((D:RR)+(q:RR))*(1+ln q):=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 have hDR:(1:RR)<=(D:RR):=mod_cast hD
 have hlogq:0<=ln q:=lnNN (mod_cast hq)
 have hlogD:0<=ln (2*(D:RR)):=lnNN (by linarith)
 set Yw:NN->RR:=fun n=>X/(n:RR) with hYw
 have hYnn:∀n,0<=Yw n:=fun n=>by simp only[hYw];positivity
 have hnn:∀n:NN,0<=minTerm (Yw n) (dist₁ ((n:RR)*α) 0):=
  fun n=>minTerm_nonneg (hYnn n) (dist₁_nonneg _ _)
 have hDK:D<=(D/q+1)*q:=by
  rcases Nat.lt_or_ge D ((D/q+1)*q) with h | h
  ·omega
  ·exfalso
   have hle:D/q+1<=D/q:=(nLeDiv hq).mpr h
   omega

 have hS0:∑d∈Ioc (0:NN) (0+q),minTerm (Yw d) (dist₁ ((d:RR)*α) 0)
   <= 24*(X/(q:RR))+12*(q:RR)*(1+ln q):=by
  have hcore:=minsum_block_core hq hc hcop happ 0 Yw hYnn
  have hterm:∀d∈blockExc α q 0 0,Yw d<=4*(X/(q:RR)):=by
   intro d hd
   have h4:=four_mul_ge_of_mem_blockExc_zero hq hc hcop happ hd
   have hd1:1<=d:=by
    simp only[blockExc,memF,inIoc] at hd;omega
   have hdR:(0:RR)<(d:RR):=mod_cast hd1
   simp only[hYw]
   rw[show 4*(X/(q:RR))=(4*X)/(q:RR) by ring,divIff hdR hQ]
   nlinarith only[hX,h4]
  have hexc:∑d∈blockExc α q 0 0,Yw d<=24*(X/(q:RR)):=by
   calc
    ∑d∈blockExc α q 0 0,Yw d
     <= (blockExc α q 0 0).card•(4*(X/(q:RR))):=
      sumCard _ _ _ hterm
    _=((blockExc α q 0 0).card:RR)*(4*(X/(q:RR))):=by rw[nsmulEq]
    _<=6*(4*(X/(q:RR))):=
      mulR
       (mod_cast minsum_residue_count hq hc hcop happ 0 (0:RR))
       (by positivity)
    _=24*(X/(q:RR)):=by ring
  linarith

 have hSi:∀i:NN,
   ∑d∈Ioc ((i+1)*q) ((i+1)*q+q),minTerm (Yw d) (dist₁ ((d:RR)*α) 0)
    <= 6*X/(((i:RR)+1)*(q:RR))+12*(q:RR)*(1+ln q):=by
  intro i
  have hcore:=minsum_block_core hq hc hcop happ ((i+1)*q) Yw hYnn
  have hpos:(0:RR)<((i:RR)+1)*(q:RR):=by positivity
  have hterm:∀d∈blockExc α q ((i+1)*q) 0,Yw d<=X/(((i:RR)+1)*(q:RR)):=by
   intro d hd
   simp only[blockExc,memF,inIoc] at hd
   have hdgt:((i+1)*q:NN)<d:=hd.1.1
   have hdR:((i:RR)+1)*(q:RR)<=(d:RR):=by
    have:(((i+1)*q:NN):RR)<=(d:RR):=mod_cast le_of_lt hdgt
    push_cast at this
    linarith
   simp only[hYw]
   gcongr
  have hexc:∑d∈blockExc α q ((i+1)*q) 0,Yw d
    <= 6*X/(((i:RR)+1)*(q:RR)):=by
   calc
    ∑d∈blockExc α q ((i+1)*q) 0,Yw d
     <= (blockExc α q ((i+1)*q) 0).card•(X/(((i:RR)+1)*(q:RR))):=
      sumCard _ _ _ hterm
    _=((blockExc α q ((i+1)*q) 0).card:RR)*(X/(((i:RR)+1)*(q:RR))):=by
      rw[nsmulEq]
    _<=6*(X/(((i:RR)+1)*(q:RR))):=
      mulR
       (mod_cast minsum_residue_count hq hc hcop happ ((i+1)*q) (0:RR))
       (by positivity)
    _=6*X/(((i:RR)+1)*(q:RR)):=by ring
  linarith

 have hharm:∑i∈rng (D/q),(1:RR)/((i:RR)+1)
   <= 1+ln (2*(D:RR)):=by
  refine leT (sum_range_inv_succ_le (D/q)) ?_
  have hle:((D/q:NN):RR)<=2*(D:RR):=by
   have h1:((D/q:NN):RR)<=(D:RR):=mod_cast divSelf D q
   linarith
  rcases Nat.eq_zero_or_pos (D/q) with h0 | hpos
  ·rw[h0]
   simp only[cast0,Real.log_zero]
   linarith
  ·have:ln ((D/q:NN):RR)<=ln (2*(D:RR)):=
    logLe (mod_cast hpos) hle
   linarith

 have hIcc:Icc 1 D=Ioc 0 D:=by
  ext k;simp only[inIcc,inIoc];omega
 have hmain:∑d∈Icc 1 D,minTerm (Yw d) (dist₁ ((d:RR)*α) 0)
   <= (6*(X/(q:RR))*(1+ln (2*(D:RR)))+24*(X/(q:RR)))
    + ((D/q:NN)+1:RR)*(12*(q:RR)*(1+ln q)):=by
  calc
   ∑d∈Icc 1 D,minTerm (Yw d) (dist₁ ((d:RR)*α) 0)
    = ∑d∈Ioc 0 D,minTerm (Yw d) (dist₁ ((d:RR)*α) 0):=by rw[hIcc]
   _<=∑d∈Ioc 0 (0+(D/q+1)*q),
      minTerm (Yw d) (dist₁ ((d:RR)*α) 0):=
     sumSubLe
      (Ioc_subset_Ioc_right (by omega)) (fun n _ _=>hnn n)
   _=∑k∈rng (D/q+1),
      ∑d∈Ioc (0+k*q) (0+k*q+q),
       minTerm (Yw d) (dist₁ ((d:RR)*α) 0):=sum_Ioc_blocks _ 0 q _
   _=(∑i∈rng (D/q),
       ∑d∈Ioc ((i+1)*q) ((i+1)*q+q),
        minTerm (Yw d) (dist₁ ((d:RR)*α) 0))
      + ∑d∈Ioc (0:NN) (0+q),minTerm (Yw d) (dist₁ ((d:RR)*α) 0):=by
     rw[sum_range_succ']
     simp only[Nat.zero_add,Nat.zero_mul]
   _<=(∑i∈rng (D/q),
       (6*X/(((i:RR)+1)*(q:RR))+12*(q:RR)*(1+ln q)))
      + (24*(X/(q:RR))+12*(q:RR)*(1+ln q)):=
     addLe (sumLe (fun i _=>hSi i)) hS0
   _=(6*(X/(q:RR))*(∑i∈rng (D/q),(1:RR)/((i:RR)+1))
       + ((D/q:NN):RR)*(12*(q:RR)*(1+ln q)))
      + (24*(X/(q:RR))+12*(q:RR)*(1+ln q)):=by
     rw[sumAdd,sumK,cardR,nsmulEq,
      mulS]
     congr 2
     refine sumEq rfl (fun i _=>?_)
     field_simp
   _<=(6*(X/(q:RR))*(1+ln (2*(D:RR)))+24*(X/(q:RR)))
      + ((D/q:NN)+1:RR)*(12*(q:RR)*(1+ln q)):=by
     have hXq:0<=X/(q:RR):=by positivity
     nlinarith only[hharm,hXq]
 have hblocks:((D/q:NN)+1:RR)*(q:RR)<=(D:RR)+(q:RR):=by
  have:((D/q:NN):RR)*(q:RR)<=(D:RR):=by
   have h1:(D/q)*q<=D:=divMulLe D q
   exact_mod_cast h1
  linarith[this]
 have hXq:0<=X/(q:RR):=by positivity
 calc
  ∑d∈Icc 1 D,minTerm (X/(d:RR)) (dist₁ ((d:RR)*α) 0)
   = ∑d∈Icc 1 D,minTerm (Yw d) (dist₁ ((d:RR)*α) 0):=by
    simp only[hYw]
  _<=(6*(X/(q:RR))*(1+ln (2*(D:RR)))+24*(X/(q:RR)))
     + ((D/q:NN)+1:RR)*(12*(q:RR)*(1+ln q)):=hmain
  _<=30*(X/(q:RR))*(1+ln (2*(D:RR)))
     + 12*((D:RR)+(q:RR))*(1+ln q):=by
    have h1:((D/q:NN)+1:RR)*(12*(q:RR)*(1+ln q))
      <= 12*((D:RR)+(q:RR))*(1+ln q):=by
     nlinarith only[hlogq,hblocks]
    nlinarith only[hlogD,hXq,h1]

end Salt.MR
end

-- Salt/Salt/MR/MinorArcCore.lean
section
/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/

namespace Salt.MR

open Finset ArithmeticFunction Salt.LS Salt.ExpSum
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta ComplexConjugate

lemma log_nat_mono {m n:NN} (h:m<=n):ln m<=ln n:=by
 rcases Nat.eq_zero_or_pos m with hm | hm
 ·rw[hm]
  simpa using logNN n
 ·exact logLe (mod_cast hm) (mod_cast h)

lemma log_nat_monotone:Monotone (fun n:NN=>ln n):=fun _ _ h=>log_nat_mono h

lemma dist₁_neg_zero (y:RR):dist₁ (-y) 0=dist₁ y 0:=by
 rw[dist₁_comm y 0]
 simp only[dist₁,sub_zero,zero_sub]

lemma inner_range_eq {V x d:NN} (hd:0<d):
  (Icc 1 x).filter (fun m=>V<d*m∧d*m<=x)=Ioc (V/d) (x/d):=by
 ext m
 simp only[memF,inIcc,inIoc]
 constructor
 ·rintro ⟨-,hV,hx⟩
  refine ⟨(nDivLt hd).mpr ?_,(nLeDiv hd).mpr ?_⟩
  ·rw[mulC];exact hV
  ·rw[mulC];exact hx
 ·rintro ⟨h1,h2⟩
  have hV:V<d*m:=by rw[mulC];exact (nDivLt hd).mp h1
  have hx:d*m<=x:=by rw[mulC];exact (nLeDiv hd).mp h2
  have hm1:1<=m:=by
   rcases Nat.eq_zero_or_pos m with h | h
   ·rw[h,mul_zero] at hV;omega
   ·exact h
  exact ⟨⟨hm1,leT (nLeMulL m hd) hx⟩,hV,hx⟩

lemma eR_phase_reindex (α:RR) (d m:NN):
  eR (α*((d*m:NN):RR))=eR (((d:RR)*α)*(m:RR)):=by
 congr 1
 push_cast
 ring

lemma partial_phase_bound {V x d:NN} (hd:0<d) (α:RR) {K:NN} (hK:K<=x/d):
  ‖∑m∈Ioc (V/d) K,eR (((d:RR)*α)*(m:RR))‖
   <= minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=by
 have hnn:(0:RR)<=(x:RR)/(d:RR):=by positivity
 rcases le_or_gt (V/d) K with h | h
 ·refine leT (geom_phase_bound _ h) (minTerm_mono_left ?_)
  have h1:((K:NN):RR)<=((x/d:NN):RR):=mod_cast hK
  have h2:((x/d:NN):RR)<=(x:RR)/(d:RR):=Nat.cast_div_le
  have h3:(0:RR)<=((V/d:NN):RR):=by positivity
  linarith
 ·rw[Ioc_eq_empty (by omega)]
  simpa using minTerm_nonneg hnn (dist₁_nonneg ((d:RR)*α) 0)

lemma inner_phase_bound {V x d:NN} (hd:0<d) (α:RR):
  ‖∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
    eR (α*((d*m:NN):RR))‖
   <= minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=by
 rw[inner_range_eq hd]
 simp only[eR_phase_reindex]
 exact partial_phase_bound hd α (le_refl (x/d))

private lemma sum_Ico_telescope (w:NN->RR) {M N:NN} (hMN:M<=N):
  ∑i∈Ico M N,(w (i+1)-w i)=w N-w M:=by
 induction N,hMN using Nat.le_induction with
 |base=>simp
 |succ N hN ih=>rw[sum_Ico_succ_top hN,ih];ring

lemma sum_Ioc_abel (M:NN) (w:NN->RR) (A:NN->CC) {N:NN} (hMN:M<=N):
  ∑m∈Ioc M N,((w m:RR):CC)*A m
   = ((w N:RR):CC)*(∑m∈Ioc M N,A m)
    - ∑i∈Ico M N,((w (i+1)-w i:RR):CC)*(∑m∈Ioc M i,A m):=by
 induction N,hMN using Nat.le_induction with
 |base=>simp
 |succ N hN ih=>
   rw[sum_Ioc_succ_top hN (fun m=>((w m:RR):CC)*A m),
    sum_Ico_succ_top hN
     (fun i=>((w (i+1)-w i:RR):CC)*(∑m∈Ioc M i,A m)),
    sum_Ioc_succ_top hN A,ih]
   push_cast
   ring

lemma norm_sum_Ioc_weighted_le {M N:NN} (hMN:M<=N) {w:NN->RR} {A:NN->CC} {B W:RR}
  (hB:0<=B) (hmono:Monotone w) (hw0:0<=w M) (hwN:w N<=W)
  (hpart:∀K,M<=K->K<=N->‖∑m∈Ioc M K,A m‖<=B):
  ‖∑m∈Ioc M N,((w m:RR):CC)*A m‖<=2*W*B:=by
 have hwMN:w M<=w N:=hmono hMN
 have hWnn:(0:RR)<=W:=leT (leT hw0 hwMN) hwN
 rw[sum_Ioc_abel M w A hMN]
 refine leT (normSub _ _) ?_
 have h1:‖((w N:RR):CC)*(∑m∈Ioc M N,A m)‖<=W*B:=by
  rw[normM,normR,rNorm,absNN (leT hw0 hwMN)]
  exact mulLe hwN (hpart N hMN leR) (normNN _) hWnn
 have h2:‖∑i∈Ico M N,((w (i+1)-w i:RR):CC)*(∑m∈Ioc M i,A m)‖
   <= (w N-w M)*B:=by
  calc
   ‖∑i∈Ico M N,((w (i+1)-w i:RR):CC)*(∑m∈Ioc M i,A m)‖
    <= ∑i∈Ico M N,
      ‖((w (i+1)-w i:RR):CC)*(∑m∈Ioc M i,A m)‖:=normSum _ _
   _<=∑i∈Ico M N,(w (i+1)-w i)*B:=by
     refine sumLe (fun i hi=>?_)
     simp only[inIco] at hi
     have hdi:0<=w (i+1)-w i:=by
      have:=hmono (leSucc i)
      linarith
     rw[normM,normR,rNorm,absNN hdi]
     exact mulL (hpart i hi.1 (le_of_lt hi.2)) hdi
   _=(w N-w M)*B:=by rw[←sumM,sum_Ico_telescope w hMN]
 have h3:(w N-w M)*B<=W*B:=mulR (by linarith) hB
 linarith

lemma inner_log_phase_bound {V x d:NN} (hd:0<d) (α:RR):
  ‖∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
    (ln ((m:NN):RR):CC)*eR (α*((d*m:NN):RR))‖
   <= 2*ln x*minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=by
 have hmt:0<=minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=
  minTerm_nonneg (by positivity) (dist₁_nonneg _ _)
 rw[inner_range_eq hd]
 simp only[eR_phase_reindex]
 rcases le_or_gt (V/d) (x/d) with h | h
 ·exact norm_sum_Ioc_weighted_le (w:=fun n:NN=>ln n) h hmt log_nat_monotone
   (logNN _) (log_nat_mono (divSelf x d))
   (fun _ _ hK2=>partial_phase_bound hd α hK2)
 ·rw[Ioc_eq_empty (by omega)]
  simp only[sum_empty,norm_zero]
  exact mulNN (by linarith[logNN x]) hmt

private lemma typeI_skeleton {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {x D:NN} (hD:1<=D) {s:FS NN} (hs:s⊆Icc 1 D)
  (F:NN->CC) {κ:RR} (hκ:0<=κ)
  (hF:∀d∈s,‖F d‖<=κ*minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0)):
  ‖∑d∈s,F d‖<=κ*(30*((x:RR)/(q:RR))*(1+ln (2*(D:RR)))
    + 12*((D:RR)+(q:RR))*(1+ln q)):=by
 calc
  ‖∑d∈s,F d‖<=∑d∈s,‖F d‖:=normSum _ _
  _<=∑d∈s,κ*minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=
    sumLe hF
  _<=∑d∈Icc 1 D,κ*minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=
    sumSubLe hs
     (fun d _ _=>mulNN hκ (minTerm_nonneg (by positivity) (dist₁_nonneg _ _)))
  _=κ*∑d∈Icc 1 D,minTerm ((x:RR)/(d:RR)) (dist₁ ((d:RR)*α) 0):=by
    rw[mulS]
  _<=κ*(30*((x:RR)/(q:RR))*(1+ln (2*(D:RR)))
     + 12*((D:RR)+(q:RR))*(1+ln q)):=
    mulL
     (minsum_d_dependent hq hc hcop happ (by positivity) hD) hκ

lemma typeI_one_bound {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {U V x:NN} (hU:1<=U):
  ‖∑d∈(Icc 1 x).filter (·<=U),(μ d:CC)*
    ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
     (ln ((m:NN):RR):CC)*eR (α*((d*m:NN):RR))‖
   <= 2*ln x*(30*((x:RR)/(q:RR))*(1+ln (2*(U:RR)))
     + 12*((U:RR)+(q:RR))*(1+ln q)):=by
 refine typeI_skeleton hq hc hcop happ hU ?_ _
  (by linarith[logNN x]) ?_
 ·intro d hd
  simp only[memF,inIcc] at hd ⊢
  exact ⟨hd.1.1,hd.2⟩
 ·intro d hd
  have hd0:0<d:=by
   simp only[memF,inIcc] at hd
   omega
  rw[normM]
  exact leT
   (mulLe (norm_moebius_le d) (inner_log_phase_bound hd0 α) (normNN _) zero_le_one)
   (eqLe (oneM _))

lemma typeI_two_bound {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {U V x:NN} (hU:1<=U) (hV:1<=V):
  ‖∑t∈Icc 1 x,(typeICoeff U V t:CC)*
    ∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),
     eR (α*((t*m:NN):RR))‖
   <= ln ((U*V:NN):RR)*
     (30*((x:RR)/(q:RR))*(1+ln (2*((U*V:NN):RR)))
      + 12*(((U*V:NN):RR)+(q:RR))*(1+ln q)):=by
 have hUV:1<=U*V:=nMulLe hU hV
 have hsupp:∀t∈Icc 1 x,t∉(Icc 1 x).filter (·<=U*V)->
   (typeICoeff U V t:CC)*
    (∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),
     eR (α*((t*m:NN):RR)))=0:=by
  intro t ht htn
  simp only[memF,not_and,not_le] at htn
  rw[typeICoeff_eq_zero (htn ht)]
  simp
 rw[←sum_subset (filtSub _ _) hsupp]
 refine typeI_skeleton hq hc hcop happ hUV ?_ _ (logNN _) ?_
 ·intro t ht
  simp only[memF,inIcc] at ht ⊢
  exact ⟨ht.1.1,ht.2⟩
 ·intro t ht
  have ht0:0<t:=by
   simp only[memF,inIcc] at ht
   omega
  have htUV:t<=U*V:=by
   simp only[memF] at ht
   exact ht.2
  rw[normM]
  exact mulLe (leT (norm_typeICoeff_le U V t) (log_nat_mono htUV))
   (inner_phase_bound ht0 α) (normNN _) (logNN _)

lemma typeI_bound {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {U V x:NN} (hU:1<=U) (hV:1<=V):
  ‖(∑d∈(Icc 1 x).filter (·<=U),(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (ln ((m:NN):RR):CC)*eR (α*((d*m:NN):RR)))
    - (∑t∈Icc 1 x,(typeICoeff U V t:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<t*m∧t*m<=x),
      eR (α*((t*m:NN):RR)))‖
   <= 2*ln x*(30*((x:RR)/(q:RR))*(1+ln (2*(U:RR)))
      + 12*((U:RR)+(q:RR))*(1+ln q))
    + ln ((U*V:NN):RR)*
      (30*((x:RR)/(q:RR))*(1+ln (2*((U*V:NN):RR)))
       + 12*(((U*V:NN):RR)+(q:RR))*(1+ln q)):=
 leT (normSub _ _)
  (addLe (typeI_one_bound hq hc hcop happ hU) (typeI_two_bound hq hc hcop happ hU hV))

private def typeIIterm (V x:NN) (α:RR) (d m:NN):CC:=
 if V<d*m∧d*m<=x then (typeIIData V m:CC)*eR (α*((d*m:NN):RR)) else 0

lemma typeIIData_eq_zero_of_le {V m:NN} (h:m<=V):typeIIData V m=0:=by
 rw[typeIIData]
 refine sum_eq_zero (fun c hc=>?_)
 exfalso
 simp only[memF,Nat.mem_divisors] at hc
 have ⟨⟨hdvd,hm0⟩,hcV⟩:=hc
 have hcm:c<=m:=dvdLe (nePos hm0) hdvd
 omega

lemma typeII_inner_vanishes {V x d:NN} (h:x<d*(V+1)) (α:RR):
  (∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
   (typeIIData V m:CC)*eR (α*((d*m:NN):RR)))=0:=by
 refine sum_eq_zero (fun m hm=>?_)
 simp only[memF] at hm
 rcases le_or_gt m V with hmV | hmV
 ·rw[typeIIData_eq_zero_of_le hmV]
  simp
 ·exfalso
  have h1:d*(V+1)<=d*m:=nMulL d (by omega)
  omega

lemma typeII_block_eq_zero {V x D E:NN} (h:x<(D+1)*(V+1)) (α:RR):
  (∑d∈Ioc D E,(μ d:CC)*
   ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
    (typeIIData V m:CC)*eR (α*((d*m:NN):RR)))=0:=by
 refine sum_eq_zero (fun d hd=>?_)
 simp only[inIoc] at hd
 have hlt:x<d*(V+1):=
  lt_of_lt_of_le h (nMulR (V+1) (by omega))
 rw[typeII_inner_vanishes hlt α,mul_zero]

lemma dpair_range_eq (V x:NN) {m m':NN} (hm:0< m) (hm':0< m') (D E:NN):
  (Ioc D E).filter (fun d=>(V<d*m∧d*m<=x)∧(V<d*m'∧d*m'<=x))
   = Ioc (max D (max (V/m) (V/m'))) (min E (min (x/m) (x/m'))):=by
 ext d
 simp only[memF,inIoc,max_lt_iff,le_min_iff,
  nDivLt hm,nDivLt hm',
  nLeDiv hm,nLeDiv hm']
 tauto

private lemma phase_block_sum_bound {A B D E:NN} (hDA:D<=A) (hBE:B<=E) (hDE:D<=E)
  (θ:RR):
  ‖∑d∈Ioc A B,eR (θ*(d:RR))‖<=minTerm ((E:RR)-(D:RR)) (dist₁ θ 0):=by
 have hL:(0:RR)<=(E:RR)-(D:RR):=by
  have:(D:RR)<=(E:RR):=mod_cast hDE
  linarith
 rcases le_or_gt A B with h | h
 ·refine leT (geom_phase_bound θ h) (minTerm_mono_left ?_)
  have h1:(D:RR)<=(A:RR):=mod_cast hDA
  have h2:(B:RR)<=(E:RR):=mod_cast hBE
  linarith
 ·rw[Ioc_eq_empty (by omega)]
  simpa using minTerm_nonneg hL (dist₁_nonneg θ 0)

private lemma typeII_pair_sum_eq (V x:NN) {m m':NN} (hm:0< m) (hm':0< m')
  (α:RR) (D E:NN):
  ∑d∈Ioc D E,typeIIterm V x α d m*conj (typeIIterm V x α d m')
   = ((typeIIData V m*typeIIData V m':RR):CC)*
     ∑d∈Ioc (max D (max (V/m) (V/m'))) (min E (min (x/m) (x/m'))),
      eR ((α*((m:RR)-(m':RR)))*(d:RR)):=by
 rw[mulS,←dpair_range_eq V x hm hm' D E,sumF]
 refine sumEq rfl (fun d _=>?_)
 by_cases h1:V<d*m∧d*m<=x
 ·by_cases h2:V<d*m'∧d*m'<=x
  ·rw[if_pos ⟨h1,h2⟩]
   simp only[typeIIterm,if_pos h1,if_pos h2,map_mul,Complex.conj_ofReal]
   rw[show ((typeIIData V m:CC)*eR (α*((d*m:NN):RR)))*
      ((typeIIData V m':CC)*conj (eR (α*((d*m':NN):RR))))
     = ((typeIIData V m:CC)*(typeIIData V m':CC))*
      (eR (α*((d*m:NN):RR))*conj (eR (α*((d*m':NN):RR)))) by ring,
    eR_mul_conj]
   have hph:α*((d*m:NN):RR)-α*((d*m':NN):RR)
     = (α*((m:RR)-(m':RR)))*(d:RR):=by push_cast;ring
   rw[hph]
   push_cast
   ring
  ·rw[if_neg (by tauto)]
   simp only[typeIIterm,if_neg h2]
   simp
 ·rw[if_neg (by tauto)]
  simp only[typeIIterm,if_neg h1]
  simp

private lemma typeII_pair_bound (V:NN) {x m m' D E:NN} (hm:0< m) (hm':0< m')
  (hmx:m<=x) (hm'x:m'<=x) (hDE:D<=E) (α:RR):
  ‖∑d∈Ioc D E,typeIIterm V x α d m*conj (typeIIterm V x α d m')‖
   <= ln x*ln x*
     minTerm ((E:RR)-(D:RR)) (dist₁ (α*((m:RR)-(m':RR))) 0):=by
 rw[typeII_pair_sum_eq V x hm hm' α D E,normM]
 have hcoef:‖((typeIIData V m*typeIIData V m':RR):CC)‖<=ln x*ln x:=by
  rw[normR,rNorm,
   absNN (mulNN (typeIIData_nonneg V m) (typeIIData_nonneg V m'))]
  exact mulLe (leT (typeIIData_le_log V m) (log_nat_mono hmx))
   (leT (typeIIData_le_log V m') (log_nat_mono hm'x)) (typeIIData_nonneg V m')
   (logNN x)
 exact mulLe hcoef
  (phase_block_sum_bound (le_max_left _ _) (min_le_left _ _) hDE (α*((m:RR)-(m':RR))))
  (normNN _) (mulNN (logNN x) (logNN x))

private lemma cs_expand (s R:FS NN) (G:NN->NN->CC):
  (∑d∈s,‖∑m∈R,G d m‖)^2
   <= (s.card:RR)*∑m∈R,∑m'∈R,‖∑d∈s,G d m*conj (G d m')‖:=by
 have hCS:(∑d∈s,‖∑m∈R,G d m‖)^2
   <= (s.card:RR)*∑d∈s,‖∑m∈R,G d m‖^2:=by
  have h:=sum_mul_sq_le_sq_mul_sq s (fun _=>(1:RR)) (fun d=>‖∑m∈R,G d m‖)
  simpa using h
 have hnn:(0:RR)<=∑d∈s,‖∑m∈R,G d m‖^2:=
  sum_nonneg (fun _ _=>sqNN _)
 have hz:∀z:CC,((‖z‖:RR):CC)^2=z*conj z:=by
  intro z
  rw[mulConj,←Complex.ofReal_pow,Complex.sq_norm]
 have hd:∀d:NN,((‖∑m∈R,G d m‖:RR):CC)^2
   = ∑m∈R,∑m'∈R,G d m*conj (G d m'):=by
  intro d
  rw[hz,map_sum,sum_mul_sum]
 have hcast:((∑d∈s,‖∑m∈R,G d m‖^2:RR):CC)
   = ∑m∈R,∑m'∈R,∑d∈s,G d m*conj (G d m'):=by
  calc
   ((∑d∈s,‖∑m∈R,G d m‖^2:RR):CC)
    = ∑d∈s,((‖∑m∈R,G d m‖:RR):CC)^2:=by push_cast;ring
   _=∑d∈s,∑m∈R,∑m'∈R,G d m*conj (G d m'):=
     sumEq rfl (fun d _=>hd d)
   _=∑m∈R,∑d∈s,∑m'∈R,G d m*conj (G d m'):=sumC
   _=∑m∈R,∑m'∈R,∑d∈s,G d m*conj (G d m'):=
     sumEq rfl (fun _ _=>sumC)
 have hexp:∑d∈s,‖∑m∈R,G d m‖^2
   <= ∑m∈R,∑m'∈R,‖∑d∈s,G d m*conj (G d m')‖:=by
  calc
   ∑d∈s,‖∑m∈R,G d m‖^2
    = ‖((∑d∈s,‖∑m∈R,G d m‖^2:RR):CC)‖:=by
     rw[normR,rNorm,absNN hnn]
   _=‖∑m∈R,∑m'∈R,∑d∈s,G d m*conj (G d m')‖:=by rw[hcast]
   _<=∑m∈R,‖∑m'∈R,∑d∈s,G d m*conj (G d m')‖:=normSum _ _
   _<=∑m∈R,∑m'∈R,‖∑d∈s,G d m*conj (G d m')‖:=
     sumLe (fun _ _=>normSum _ _)
 exact leT hCS (mulL hexp (by positivity))

private lemma shift_row_bound (α:RR) {Mm k:NN} (hk:k<=Mm) {L:RR} (hL:0<=L):
  ∑n∈Icc 1 Mm,minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
   <= 2*∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
 have hw:∀h:NN,0<=minTerm L (dist₁ ((h:RR)*α) 0):=
  fun h=>minTerm_nonneg hL (dist₁_nonneg _ _)
 have hlow:∑n∈(Icc 1 Mm).filter (fun n=>n<=k),
    minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
   <= ∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
  have hrw:∀n∈(Icc 1 Mm).filter (fun n=>n<=k),
    minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
     = minTerm L (dist₁ (((k-n:NN):RR)*α) 0):=by
   intro n hn
   simp only[memF] at hn
   have he:α*((k:RR)-(n:RR))=((k-n:NN):RR)*α:=by
    rw[castSub hn.2];ring
   rw[he]
  have hinj:∀i∈(Icc 1 Mm).filter (fun n=>n<=k),
    ∀j∈(Icc 1 Mm).filter (fun n=>n<=k),k-i=k-j->i=j:=by
   intro i hi j hj hij
   simp only[memF,inIcc] at hi hj
   omega
  calc
   ∑n∈(Icc 1 Mm).filter (fun n=>n<=k),
     minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
    = ∑n∈(Icc 1 Mm).filter (fun n=>n<=k),
      minTerm L (dist₁ (((k-n:NN):RR)*α) 0):=sumEq rfl hrw
   _=∑h∈((Icc 1 Mm).filter (fun n=>n<=k)).image (fun n=>k-n),
      minTerm L (dist₁ ((h:RR)*α) 0):=
     (sum_image (f:=fun h:NN=>minTerm L (dist₁ ((h:RR)*α) 0)) hinj).symm
   _<=∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
     refine sumSubLe ?_ (fun h _ _=>hw h)
     intro h hh
     simp only[inImg,memF,inIcc] at hh
     obtain ⟨i,⟨⟨_,_⟩,_⟩,rfl⟩:=hh
     simp only[memR]
     omega
 have hhigh:∑n∈(Icc 1 Mm).filter (fun n=>¬ n<=k),
    minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
   <= ∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
  have hrw:∀n∈(Icc 1 Mm).filter (fun n=>¬ n<=k),
    minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
     = minTerm L (dist₁ (((n-k:NN):RR)*α) 0):=by
   intro n hn
   simp only[memF] at hn
   have he:α*((k:RR)-(n:RR))=-(((n-k:NN):RR)*α):=by
    rw[castSub (by omega:k<=n)];ring
   rw[he,dist₁_neg_zero]
  have hinj:∀i∈(Icc 1 Mm).filter (fun n=>¬ n<=k),
    ∀j∈(Icc 1 Mm).filter (fun n=>¬ n<=k),i-k=j-k->i=j:=by
   intro i hi j hj hij
   simp only[memF,inIcc] at hi hj
   omega
  calc
   ∑n∈(Icc 1 Mm).filter (fun n=>¬ n<=k),
     minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0)
    = ∑n∈(Icc 1 Mm).filter (fun n=>¬ n<=k),
      minTerm L (dist₁ (((n-k:NN):RR)*α) 0):=sumEq rfl hrw
   _=∑h∈((Icc 1 Mm).filter (fun n=>¬ n<=k)).image (fun n=>n-k),
      minTerm L (dist₁ ((h:RR)*α) 0):=
     (sum_image (f:=fun h:NN=>minTerm L (dist₁ ((h:RR)*α) 0)) hinj).symm
   _<=∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
     refine sumSubLe ?_ (fun h _ _=>hw h)
     intro h hh
     simp only[inImg,memF,inIcc] at hh
     obtain ⟨i,⟨⟨_,_⟩,_⟩,rfl⟩:=hh
     simp only[memR]
     omega
 have hsplit:=sum_filter_add_sum_filter_not (Icc 1 Mm) (fun n=>n<=k)
  (fun n=>minTerm L (dist₁ (α*((k:RR)-(n:RR))) 0))
 linarith

private lemma shift_double_sum_bound {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  (Mm:NN) {L:RR} (hL:0<=L):
  ∑m∈Icc 1 Mm,∑m'∈Icc 1 Mm,
    minTerm L (dist₁ (α*((m:RR)-(m':RR))) 0)
   <= 2*(Mm:RR)*
     (L+((Mm:RR)/(q:RR)+1)*(6*L+12*(q:RR)*(1+ln q))):=by
 have hQ:(0:RR)<(q:RR):=mod_cast hq
 have hlogq:0<=ln q:=lnNN (mod_cast hq)
 have hSr:∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0)
   <= L+((Mm:RR)/(q:RR)+1)*(6*L+12*(q:RR)*(1+ln q)):=by
  have hins:rng (Mm+1)=insert 0 (Ioc 0 Mm):=by
   ext k
   simp only[memR,mem_insert,inIoc]
   omega
  have hms:=minsum_shift hq hc hcop happ 0 Mm hL
  rw[Nat.zero_add] at hms
  rw[hins,sum_insert (by simp)]
  have h0:minTerm L (dist₁ (((0:NN):RR)*α) 0)=L:=by
   simp[minTerm]
  rw[h0]
  linarith
 have hrow:∀m∈Icc 1 Mm,
   ∑m'∈Icc 1 Mm,minTerm L (dist₁ (α*((m:RR)-(m':RR))) 0)
    <= 2*∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=by
  intro m hm
  simp only[inIcc] at hm
  exact shift_row_bound α hm.2 hL
 calc
  ∑m∈Icc 1 Mm,∑m'∈Icc 1 Mm,
    minTerm L (dist₁ (α*((m:RR)-(m':RR))) 0)
   <= ∑_m∈Icc 1 Mm,
     2*∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0):=
    sumLe hrow
  _=(Mm:RR)*(2*∑h∈rng (Mm+1),minTerm L (dist₁ ((h:RR)*α) 0)):=by
    rw[sumK,nCard,nsmulEq]
    push_cast[Nat.add_sub_cancel]
    ring
  _<=(Mm:RR)*(2*(L+((Mm:RR)/(q:RR)+1)
     * (6*L+12*(q:RR)*(1+ln q)))):=by
    refine mulL (by linarith) (by positivity)
  _=2*(Mm:RR)*(L+((Mm:RR)/(q:RR)+1)
     * (6*L+12*(q:RR)*(1+ln q))):=by ring

private lemma typeII_inner_eq {V x D d:NN} (hd:D<d) (α:RR):
  (∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
    (typeIIData V m:CC)*eR (α*((d*m:NN):RR)))
   = ∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m:=by
 have hd0:0<d:=by omega
 have hsub:(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x)
   ⊆ Icc 1 (x/(D+1)):=by
  intro m hm
  simp only[memF,inIcc] at hm ⊢
  refine ⟨hm.1.1,(nLeDiv (by omega)).mpr ?_⟩
  calc
   m*(D+1)<=m*d:=nMulLe leR (by omega)
   _=d*m:=nMulC m d
   _<=x:=hm.2.2
 calc
  (∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
    (typeIIData V m:CC)*eR (α*((d*m:NN):RR)))
   = ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
     typeIIterm V x α d m:=by
    refine sumEq rfl (fun m hm=>?_)
    simp only[memF] at hm
    simp only[typeIIterm,if_pos hm.2]
  _=∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m:=by
    refine sum_subset hsub (fun m _ hmn=>?_)
    simp only[typeIIterm]
    rw[if_neg]
    intro hP
    refine hmn (memF.mpr ⟨inIcc.mpr ⟨?_,?_⟩,hP⟩)
    ·rcases Nat.eq_zero_or_pos m with h | h
     ·rw[h,mul_zero] at hP;omega
     ·exact h
    ·exact leT (nLeMulL m hd0) hP.2

def typeIIBlockBd (q x D E:NN):RR:=
 Real.sqrt (((E:RR)-(D:RR))*(ln x*ln x*
  (2*((x/(D+1):NN):RR)*
   (((E:RR)-(D:RR))+(((x/(D+1):NN):RR)/(q:RR)+1)*
    (6*((E:RR)-(D:RR))+12*(q:RR)*(1+ln q))))))

lemma typeII_block_bound {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {V x D E:NN} (hDE:D<=E):
  ‖∑d∈Ioc D E,(μ d:CC)*
    ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
     (typeIIData V m:CC)*eR (α*((d*m:NN):RR))‖
   <= typeIIBlockBd q x D E:=by
 rw[typeIIBlockBd]
 have hL:(0:RR)<=(E:RR)-(D:RR):=by
  have:(D:RR)<=(E:RR):=mod_cast hDE
  linarith
 have hlogx:0<=ln x:=logNN x
 have hSnn:(0:RR)<=∑d∈Ioc D E,
   ‖∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m‖:=
  sum_nonneg (fun _ _=>normNN _)
 have hcard:((Ioc D E).card:RR)=(E:RR)-(D:RR):=by
  rw[Nat.card_Ioc,castSub hDE]
 have hdouble:∑m∈Icc 1 (x/(D+1)),∑m'∈Icc 1 (x/(D+1)),
    ‖∑d∈Ioc D E,typeIIterm V x α d m*conj (typeIIterm V x α d m')‖
   <= ln x*ln x*
     (2*((x/(D+1):NN):RR)*
      (((E:RR)-(D:RR))+(((x/(D+1):NN):RR)/(q:RR)+1)*
       (6*((E:RR)-(D:RR))+12*(q:RR)*(1+ln q)))):=by
  have hterm:∀m∈Icc 1 (x/(D+1)),∀m'∈Icc 1 (x/(D+1)),
    ‖∑d∈Ioc D E,typeIIterm V x α d m*conj (typeIIterm V x α d m')‖
     <= ln x*ln x*
       minTerm ((E:RR)-(D:RR)) (dist₁ (α*((m:RR)-(m':RR))) 0):=by
   intro m hm m' hm'
   simp only[inIcc] at hm hm'
   exact typeII_pair_bound V (by omega) (by omega)
    (leT hm.2 (divSelf x (D+1)))
    (leT hm'.2 (divSelf x (D+1))) hDE α
  calc
   ∑m∈Icc 1 (x/(D+1)),∑m'∈Icc 1 (x/(D+1)),
     ‖∑d∈Ioc D E,typeIIterm V x α d m*conj (typeIIterm V x α d m')‖
    <= ∑m∈Icc 1 (x/(D+1)),∑m'∈Icc 1 (x/(D+1)),
      ln x*ln x*
       minTerm ((E:RR)-(D:RR)) (dist₁ (α*((m:RR)-(m':RR))) 0):=
     sumLe (fun m hm=>sumLe (fun m' hm'=>hterm m hm m' hm'))
   _=ln x*ln x*∑m∈Icc 1 (x/(D+1)),
      ∑m'∈Icc 1 (x/(D+1)),
       minTerm ((E:RR)-(D:RR)) (dist₁ (α*((m:RR)-(m':RR))) 0):=by
     rw[mulS]
     exact sumEq rfl (fun _ _=>(mulS _ _ _).symm)
   _<=ln x*ln x*
      (2*((x/(D+1):NN):RR)*
       (((E:RR)-(D:RR))+(((x/(D+1):NN):RR)/(q:RR)+1)*
        (6*((E:RR)-(D:RR))+12*(q:RR)*(1+ln q)))):=
     mulL
      (shift_double_sum_bound hq hc hcop happ (x/(D+1)) hL)
      (mulNN hlogx hlogx)
 have hsq:(∑d∈Ioc D E,
    ‖∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m‖)^2
   <= ((E:RR)-(D:RR))*(ln x*ln x*
     (2*((x/(D+1):NN):RR)*
      (((E:RR)-(D:RR))+(((x/(D+1):NN):RR)/(q:RR)+1)*
       (6*((E:RR)-(D:RR))+12*(q:RR)*(1+ln q))))):=by
  refine leT
   (cs_expand (Ioc D E) (Icc 1 (x/(D+1))) (typeIIterm V x α)) ?_
  rw[hcard]
  exact mulL hdouble hL
 calc
  ‖∑d∈Ioc D E,(μ d:CC)*
     ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
      (typeIIData V m:CC)*eR (α*((d*m:NN):RR))‖
   <= ∑d∈Ioc D E,
     ‖∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m‖:=by
    refine leT (normSum _ _) (sumLe (fun d hd=>?_))
    rw[typeII_inner_eq (inIoc.mp hd).1 α,normM]
    exact leT (mulR (norm_moebius_le d) (normNN _))
     (eqLe (oneM _))
  _=Real.sqrt ((∑d∈Ioc D E,
     ‖∑m∈Icc 1 (x/(D+1)),typeIIterm V x α d m‖)^2):=
    (Real.sqrt_sq hSnn).symm
  _<=Real.sqrt (((E:RR)-(D:RR))*(ln x*ln x*
     (2*((x/(D+1):NN):RR)*
      (((E:RR)-(D:RR))+(((x/(D+1):NN):RR)/(q:RR)+1)*
       (6*((E:RR)-(D:RR))+12*(q:RR)*(1+ln q)))))):=
    rootLe hsq

lemma norm_lambda_head_le (α:RR) (V:NN):
  ‖∑n∈Icc 1 V,(Λ n:CC)*eR (α*(n:RR))‖<=(V:RR)*ln V:=by
 calc
  ‖∑n∈Icc 1 V,(Λ n:CC)*eR (α*(n:RR))‖
   <= ∑n∈Icc 1 V,‖(Λ n:CC)*eR (α*(n:RR))‖:=normSum _ _
  _<=∑_n∈Icc 1 V,ln V:=by
    refine sumLe (fun n hn=>?_)
    simp only[inIcc] at hn
    rw[normM,normR,rNorm,absNN vmNN,
     norm_eR,mul1]
    exact leT vonMangoldt_le_log (log_nat_mono hn.2)
  _=(V:RR)*ln V:=by
    rw[sumK,nCard,nsmulEq]
    push_cast[Nat.add_sub_cancel]
    ring

lemma lambda_head_add_tail (α:RR) {V x:NN} (hVx:V<=x):
  ∑n∈Icc 1 x,(Λ n:CC)*eR (α*(n:RR))
   = (∑n∈Icc 1 V,(Λ n:CC)*eR (α*(n:RR)))
    + ∑n∈Ioc V x,(Λ n:CC)*eR (α*(n:RR)):=by
 have hIcc:Icc 1 x=Ioc 0 x:=by
  ext k;simp only[inIcc,inIoc];omega
 have hIccV:Icc 1 V=Ioc 0 V:=by
  ext k;simp only[inIcc,inIoc];omega
 rw[hIcc,hIccV,←sum_Ioc_consecutive _ (nNN V) hVx]

lemma vinogradov_lambda {α:RR} {a:ZZ} {q:NN} {c:RR} (hq:1<=q) (hc:c<=2)
  (hcop:Int.gcd a (q:ZZ)=1) (happ:|α-(a:RR)/(q:RR)|<=c/(q:RR)^2)
  {U V x:NN} (hU:1<=U) (hV:1<=V) (hVx:V<=x):
  ‖∑n∈Icc 1 x,(Λ n:CC)*eR (α*(n:RR))‖
   <= (V:RR)*ln V
    + (2*ln x*(30*((x:RR)/(q:RR))*(1+ln (2*(U:RR)))
       + 12*((U:RR)+(q:RR))*(1+ln q))
      + ln ((U*V:NN):RR)*
       (30*((x:RR)/(q:RR))*(1+ln (2*((U*V:NN):RR)))
        + 12*(((U*V:NN):RR)+(q:RR))*(1+ln q)))
    + ‖∑d∈Ioc U x,(μ d:CC)*
      ∑m∈(Icc 1 x).filter (fun m=>V<d*m∧d*m<=x),
       (typeIIData V m:CC)*eR (α*((d*m:NN):RR))‖:=by
 rw[lambda_head_add_tail α hVx,vaughan_expSum hU hV x α]
 refine leT (normAdd _ _) ?_
 refine leT (addLe (norm_lambda_head_le α V) (leT (normAdd _ _)
  (addLe (typeI_bound (x:=x) hq hc hcop happ hU hV) (le_refl _)))) (eqLe (by ring))

end Salt.MR
end

open Real Filter Topology OMA.S_oeis_a397051
-- A001101/Fibres.lean
namespace MoranCount

def S (u:NN):=(Nat.digits 10 u).sum

def width (X:NN):=9*(Nat.log 10 X+1)

lemma digit_bound {u X:NN} (hu:u<=X):S u<=width X:=by
 by_cases h:u=0
 ·simp[S,h]
 have h₀:=(Nat.digits 10 u).sum_le_card_nsmul 9 (fun _ ha=>
  ltSucc (Nat.digits_lt_base (by decide) ha))
 rw[Nat.length_digits _ _ (by decide) h,smulEq,mulC] at h₀
 exact h₀.trans (nMulL 9 (Nat.add_le_add_right (Nat.log_mono_right hu) 1))

end MoranCount

-- A001101/Reference.lean
namespace MoranCount

def refSize (X:NN):=9*(X/9)
def refCard (X d:NN):=((rng (refSize X)).filter (fun i=>S (i+1)=d)).card

def levels (X:NN):=Icc 1 (width X)
def coeff:RR:=2*ln 10/3

lemma ref_le (X:NN):refSize X<=X:=Nat.mul_div_le X 9

end MoranCount

-- A001101/Moments.lean
namespace MoranCount

def dev (k d:NN):RR:=2*(d:RR)-9*(k:RR)

lemma decimal_add {i:NN} (hi:i<10) (u:NN):S (i+10*u)=i+S u:=by
 by_cases h:i+10*u=0
 ·have h₁:i=0:=by omega
  have h₂:u=0:=by omega
  subst i;subst u;simp
 ·unfold S
  rw[Nat.digits_of_two_le_of_pos (by decide) (nePos h),
   List.sum_cons,Nat.add_mul_mod_self_left,modEq hi,
   Nat.add_mul_div_left i u (by decide),Nat.div_eq_of_lt hi,zero_add]

lemma decimal_blocks (n:NN) (f:NN->RR):
  (∑u∈rng (10*n),f u)=∑a∈rng n,∑i∈rng 10,f (i+10*a):=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[Nat.mul_succ,sumRA,ih,sumSucc _ n]
  simp only[add_comm (10*n)]

lemma moment_eq (k:NN) (t:RR):
  (∑u∈rng (10^k),exp (t*dev k (S u)))=
  (∑i∈rng 10,exp (t*(2*(i:RR)-9)))^k:=by
 induction k with
 |zero=>simp[dev,S]
 |succ k ih=>
  rw[pow_succ',decimal_blocks,pow_succ,←ih,sumM]
  refine sumEq rfl (fun a _=>?_)
  rw[mulS]
  apply sumEq rfl
  intro i hi
  rw[decimal_add (memR.mp hi),←Real.exp_add]
  congr 1
  unfold dev
  push_cast
  ring

lemma moment_digit (t:RR):
  (∑i∈rng 10,exp (t*(2*(i:RR)-9)))<=10*exp (81*t^2/2):=by
 let f:NN->RR:=fun i=>exp (t*(2*(i:RR)-9))
 have h:∑i∈rng 10,(f i+f (10-1-i))<=
   ∑_i∈rng 10,(2*exp (81*t^2/2)):=by
  apply sumLe
  intro i hi
  have hi':i<=9:=by have:=memR.mp hi;omega
  have hi'':(i:RR)<=9:=mod_cast hi'
  have he:f (10-1-i)=exp (-(t*(2*(i:RR)-9))):=by
   unfold f
   rw[show (10-1-i:NN)=9-i by rfl,castSub hi']
   congr 1;push_cast;ring
  rw[he]
  have hb:(2*(i:RR)-9)^2<=81:=by
   nlinarith[castNN (α:=RR) i,mulNN (castNN (α:=RR) i)
    (sub_nonneg.mpr hi'')]
  have hc:cosh (t*(2*(i:RR)-9))<=exp (81*t^2/2):=by
   refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
   rw[mulP]
   nlinarith[mulL hb (sqNN t)]
  rw[Real.cosh_eq] at hc
  unfold f
  linarith
 rw[sumAdd,sum_range_reflect,sumK,cardR,nsmulEq] at h
 change ∑i∈rng 10,f i<=_
 norm_num at h
 linarith

lemma moment_bound (k:NN) (t:RR):
  (∑u∈rng (10^k),exp (t*dev k (S u)))<=10^k*exp (81*k*t^2/2):=by
 rw[moment_eq]
 refine leT (powL (by positivity) (moment_digit t) k) ?_
 rw[mulP,←expN]
 exact eqLe (by congr 2;ring)

end MoranCount

-- A001101/Extraction.lean
namespace MoranCount

def modulus (X:NN):=width X+9
def root (X:NN):CC:=cExp (2*Real.pi*iC/(modulus X:CC))
def phase (X d j u:NN):CC:=(root X^S u/root X^d)^j
def refs (X d:NN):FS NN:=
 (rng (refSize X)).filter (fun i=>(i+1)%9=d%9)

lemma modulus_pos (X:NN):0< modulus X:=by unfold modulus;omega
lemma root_primitive (X:NN):IsPrimitiveRoot (root X) (modulus X):=
 Complex.isPrimitiveRoot_exp _ (modulus_pos X).ne'

lemma orthogonality {N:NN} {z:CC} (hn:0<N) (hz:IsPrimitiveRoot z N)
  {i j:NN} (hi:i<N) (hj:j<N):
  (∑h∈rng N,(z^i/z^j)^h)=(N:CC)*if i=j then 1 else 0:=by
 have hz0:=hz.ne_zero hn.ne'
 by_cases hij:i=j
 ·subst i
  simp[div_self (pow_ne_zero j hz0)]
 ·have hne:z^i/z^j≠1:=fun h=>
   hij (hz.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero j hz0)).mp h))
  have hp:(z^i/z^j)^N=1:=by
   rw[div_pow,powRC z i,powRC z j N,hz.pow_eq_one]
   simp
  rw[if_neg hij,mul_zero]
  have eq:=geom_sum_mul (z^i/z^j) N
  rw[hp,sub_self] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hne)

lemma extract {X d:NN} (hd:d∈levels X) (s:FS NN) (u:NN->NN)
  (hu:∀i∈s,u i<=X) (w:RR):
  ∑j∈rng (modulus X),(w:CC)*∑i∈s,phase X d j (u i)=
  (modulus X:CC)*((w:CC)*(s.filter (fun i=>S (u i)=d)).card):=by
 rw[←mulS,sumC]
 have he:∀i∈s,(∑j∈rng (modulus X),phase X d j (u i))=
   (modulus X:CC)*if S (u i)=d then 1 else 0:=by
  intro i hi
  exact orthogonality (modulus_pos X) (root_primitive X)
   (lt_of_le_of_lt (digit_bound (hu i hi)) (by unfold modulus;omega))
   (lt_of_le_of_lt (inIcc.mp hd).2 (by unfold modulus;omega))
 rw[sumEq rfl he,←mulS,sum_boole]
 ring

end MoranCount

-- A001101/Tails.lean
namespace MoranCount

def len (X:NN):=Nat.log 10 X+1

lemma len_pos (X:NN):0<len X:=Nat.succ_pos _
lemma pow_above (X:NN):X<10^len X:=Nat.lt_pow_succ_log_self (by decide) X
lemma pow_below {X:NN} (hx:0<X):(10:RR)^len X<=10*X:=by
 have hh:=Nat.pow_log_le_self 10 hx.ne'
 unfold len
 rw[pow_succ']
 exact_mod_cast nMulL 10 hh

lemma len_tendsto:Tends len topF topF:=by
 apply tendsto_atTop.mpr
 intro b
 filter_upwards[evGe (10^b)] with X hX
 exact leT (Nat.le_log_of_pow_le (by decide:1<10) hX) (leSucc _)

lemma coeff_pos:0<coeff:=by
 have:0<ln 10:=Real.log_pos (by norm_num)
 unfold coeff
 positivity

lemma lenR_tendsto:Tends (fun X=>(len X:RR)) topF topF:=
 castTop.comp len_tendsto

end MoranCount

-- A001101/Arcs.lean
namespace MoranCount

def u (X:NN):RR:=√(√(len X:RR))
def l (X:NN):RR:=ln (len X)
def arc (X r:NN):FS NN:=
 (rng (modulus X)).filter (fun j=>
  |(j:RR)-r*((len X:RR)+1)|<=100*(u X)^2*(l X)^2)
def major (X:NN):=(rng 10).biUnion (arc X)
def minor (X:NN):=rng (modulus X) \ major X

lemma u_ge (X:NN):1<=u X:=
 Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (mod_cast len_pos X))
lemma u_pos (X:NN):0<u X:=lt_of_lt_of_le pos1 (u_ge X)
lemma u_sq (X:NN):(u X)^2=√(len X:RR):=sqRoot (rootNN _)
lemma modulus_ge (X:NN):(u X)^4<=(modulus X:RR):=by
 rw[show (u X)^4=((u X)^2)^2 by ring,u_sq,sqRoot (by positivity)]
 exact_mod_cast (show len X<=modulus X by unfold len modulus width;omega)

lemma card_diam {s:FS NN} {D:RR} (hD:0<=D)
  (h:∀a∈s,∀b∈s,(b:RR)-a<=D):(s.card:RR)<=D+1:=by
 rcases s.eq_empty_or_nonempty with he|hs
 ·simp[he];linarith
 have hb:s⊆Icc (s.min' hs) (s.max' hs):=
  fun i hi=>inIcc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
 have hc:=cardLe hb
 rw[nCard] at hc
 have hmin:=s.min'_le (s.max' hs) (s.max'_mem hs)
 have hh:=h _ (s.min'_mem hs) _ (s.max'_mem hs)
 have he:(s.card:RR)<=(((s.max' hs)+1-(s.min' hs):NN):RR):=mod_cast hc
 rw[castSub (by omega),castA,cast1] at he
 linarith

lemma major_subset (X:NN):major X⊆rng (modulus X):=by
 intro j hj
 have ⟨r,_,hr⟩:=mem_biUnion.mp hj
 exact (memF.mp hr).1

lemma major_bound {X:NN} (hl:1<=l X):
  ((major X).card:RR)<=2010*(u X)^2*(l X)^2:=by
 have h₁:1<=(u X)^2*(l X)^2:=
  one_le_mul_of_one_le_of_one_le (pow1 (u_ge X)) (pow1 hl)
 have h₂ (r:NN):((arc X r).card:RR)<=201*(u X)^2*(l X)^2:=by
  apply leT (b:=200*(u X)^2*(l X)^2+1)
  ·apply card_diam (by positivity)
   intro a ha b hb
   linarith[(abs_le.mp (memF.mp ha).2).1,(abs_le.mp (memF.mp hb).2).2]
  ·linarith
 calc
  _<=∑r∈rng 10,((arc X r).card:RR):=by
   unfold major
   exact_mod_cast (card_biUnion_le (s:=rng 10) (t:=arc X))
  _<=∑_r∈rng 10,201*(u X)^2*(l X)^2:=sumLe (fun r _=>h₂ r)
  _=_:=by rw[sumK,cardR,nsmulEq];push_cast;ring

def spectralFor (gap:NN->NN->NN->CC) (X d:NN):RR:=
 (∑j∈rng (modulus X),‖gap X d j‖)/modulus X


end MoranCount

-- A001101/Balanced.lean

-- A001101/DigitContraction.lean
namespace MoranCount.Decimal

def term (z:CC) (d r n:NN):CC:=if (n+r)%9=d%9 then z^S n else 0
def F (z:CC) (d r n:NN):CC:=∑m∈rng n,term z d r m
def rho (z:CC):RR:=(8+‖1+z^9‖)/10

lemma term_bound {z:CC} (hz:‖z‖=1) (d r n:NN):‖term z d r n‖<=1:=by
 unfold term
 split<;>simp[normP,hz]

lemma trivial {z:CC} (hz:‖z‖=1) (d r n a:NN):
  ‖∑i∈rng n,term z d r (a+i)‖<=n:=by
 refine (normSum _ _).trans ?_
 exact leT (sumCard _ _ 1 (fun _ _=>term_bound hz _ _ _)) (by simp)

lemma block_sum (n:NN) (f:NN->CC):
  (∑m∈rng (10*n),f m)=∑a∈rng n,∑i∈rng 10,f (i+10*a):=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[Nat.mul_succ,sumRA,ih,sumSucc _ n]
  simp only[add_comm (10*n)]

lemma recurrence (z:CC) (d r n:NN):
  F z d r (10*n)=(1+z^9)*F z d r n+
   ∑i∈rng 8,z^(i+1)*F z d (r+(i+1)) n:=by
 have eq:F z d r (10*n)=∑i∈rng 10,z^i*F z d (r+i) n:=by
  unfold F
  rw[block_sum,sumC]
  apply sumEq rfl
  intro i hi
  rw[mulS]
  apply sumEq rfl
  intro a _
  have he:(i+10*a+r)%9=(a+(r+i))%9:=by omega
  simp only[term,he,decimal_add (memR.mp hi),powA,mul_ite,mul_zero]
 have he:F z d (r+9) n=F z d r n:=by
  apply sumEq rfl
  intro a _
  simp only[term,show (a+(r+9))%9=(a+r)%9 by omega]
 rw[eq,sumSucc _ 9,sum_range_succ' _ 8,he,pow_zero,add_zero,oneM]
 ring

lemma contraction {z:CC} (hz:‖z‖=1) {d n:NN} {U:RR}
  (h:∀r,‖F z d r n‖<=U) (r:NN):
  ‖F z d r (10*n)‖<=10*rho z*U:=by
 rw[recurrence]
 refine (normAdd _ _).trans ?_
 rw[normM]
 have hs:‖∑i∈rng 8,z^(i+1)*F z d (r+(i+1)) n‖<=(8:RR)*U:=by
  refine (normSum _ _).trans ?_
  have hi (i:NN) (_:i∈rng 8):‖z^(i+1)*F z d (r+(i+1)) n‖<=U:=by
   rw[normM,normP,hz,one_pow,oneM]
   exact h _
  simpa[nsmulEq] using sumCard (rng 8) _ U hi
 refine (addLe (mulL (h r) (normNN _)) hs).trans ?_
 exact eqLe (by unfold rho;ring)

lemma rho_nonneg (z:CC):0<=rho z:=by unfold rho;positivity
lemma rho_le {z:CC} (hz:‖z‖=1):rho z<=1:=by
 have h:=normAdd (1:CC) (z^9)
 rw[norm_one,normP,hz,one_pow] at h
 unfold rho
 linarith

lemma interval_bound {z:CC} (hz:‖z‖=1) (d h n r:NN):
  ‖F z d r n‖<=rho z^h*n+((10:RR)^h-1):=by
 induction h generalizing n r with
 |zero=>simpa[F] using trivial hz d r n 0
 |succ h ih=>
  have he:F z d r n=F z d r (10*(n/10))+
    ∑i∈rng (n%10),term z d r (10*(n/10)+i):=by
   unfold F
   rw[←sumRA,divMod]
  rw[he]
  have h₀:=contraction hz (n:=n/10) (d:=d) (fun s=>ih (n/10) s) r
  have h₁:=trivial hz d r (n%10) (10*(n/10))
  refine (normAdd _ _).trans ((addLe h₀ h₁).trans ?_)
  have hu:(10:RR)*((n/10:NN):RR)<=(n:RR):=mod_cast Nat.mul_div_le n 10
  have hr:((n%10:NN):RR)<=9:=by exact_mod_cast (show n%10<=9 by omega)
  have ha:=mulL hu (pow_nonneg (rho_nonneg z) (h+1))
  have hpow:1<=(10:RR)^h:=pow1 (by norm_num)
  have hb:=mulR (rho_le hz) (sub_nonneg.mpr hpow)
  rw[pow_succ] at ha
  rw[pow_succ,pow_succ]
  linarith

lemma ref_sum_bound {X:NN} (d j h:NN):
  ‖∑i∈refs X d,phase X d j (i+1)‖<=
   rho (root X^j)^h*(refSize X+1:NN)+(10:RR)^h:=by
 let z:=root X^j
 have hr:=(root_primitive X).norm'_eq_one (modulus_pos X).ne'
 have hz:‖z‖=1:=by simp[z,normP,hr]
 have he:(∑i∈refs X d,phase X d j (i+1))=
   (F z d 0 (refSize X+1)-term z d 0 0)/z^d:=by
  rw[refs,sumF,F,sum_range_succ',add_sub_cancel_right,sum_div]
  apply sumEq rfl
  intro i _
  simp only[phase,term,add_zero,z,div_pow,powRC (root X) _ j]
  split<;>simp
 rw[he,norm_div,normP,hz,one_pow,div_one]
 refine (normSub _ _).trans ?_
 have h₀:=interval_bound hz d h (refSize X+1) 0
 have h₁:=term_bound hz d 0 0
 change _<=rho z^h*(refSize X+1:NN)+(10:RR)^h
 linarith

end MoranCount.Decimal

-- A001101/MinorGeometry.lean
namespace MoranCount.Decimal

lemma angle_norm {z:CC} {v:RR} (hz:z^9=cExp (((2*(π*v):RR):CC)*iC)):
  rho z<=1-rSin (π*v)^2/10:=by
 have hn:‖z^9‖=1:=by rw[hz,Complex.norm_exp_ofReal_mul_I]
 have hcos:(z^9).re=rCos (π*v)^2-rSin (π*v)^2:=by
  rw[hz,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
 have hs:‖1+z^9‖^2=4-4*rSin (π*v)^2:=by
  rw[←normSqEq,Complex.normSq_add,Complex.normSq_one,
   normSqEq,hn,oneM]
  simp only[Complex.conj_re,hcos]
  nlinarith[trigSq (π*v)]
 unfold rho
 nlinarith[sqNN (‖1+z^9‖-2)]

lemma sine_lower {δ v:RR} (hd:0<=δ) (ha:δ<=v) (hb:δ<=1-v):
  2*δ<=rSin (π*v):=by
 have hp:=piPos
 rcases le_total v (1/2) with hv|hv
 ·have h:=Real.mul_le_sin (show 0<=π*v by nlinarith)
    (show π*v<=π/2 by nlinarith)
  exact leT (by field_simp;linarith) h
 ·have h:=Real.mul_le_sin (show 0<=π*(1-v) by nlinarith)
    (show π*(1-v)<=π/2 by nlinarith)
  rw[show π*(1-v)=π-π*v by ring,Real.sin_pi_sub] at h
  exact leT (by field_simp;nlinarith) h

lemma exp_repr (X j r:NN):
  (root X^j)^9=
   cExp (((2*(π*((j:RR)/(len X+1)-r)):RR):CC)*iC):=by
 have he:modulus X=9*(len X+1):=by unfold modulus width len;omega
 rw[root,←cExpN,←cExpN,he]
 have hx:(len X:CC)+1≠0:=by exact_mod_cast (show len X+1≠0 by omega)
 calc
  _=cExp ((((2*(π*((j:RR)/(len X+1)-r)):RR):CC)*iC)+
    (r:CC)*(2*π*iC)):=by
   congr 1
   push_cast
   field_simp
   ring
  _=_:=by rw[cExpAdd,Complex.exp_nat_mul_two_pi_mul_I,mul1]

lemma minor_separation {X j:NN} (hj:j∈minor X):
  ∃r:NN,let v:=(j:RR)/(len X+1)-r
       let δ:=10*(l X)^2/(u X)^2
       δ<=v∧δ<=1-v:=by
 let r:=j/(len X+1)
 have hK:(0:RR)< (len X:RR)+1:=by positivity
 have hn:(j:RR)<(len X+1:RR)*(r+1:RR):=by
  exact_mod_cast Nat.lt_mul_div_succ j (show 0<len X+1 by omega)
 have hm:(r:RR)*(len X+1:RR)<=j:=mod_cast divMulLe j (len X+1)
 have he:modulus X=9*(len X+1):=by unfold modulus width len;omega
 have hmem:=mem_sdiff.mp hj
 have hr:r<9:=(nDivLt (by omega:0<len X+1)).mpr
  (he ▸ memR.mp hmem.1)
 have far (a:NN) (ha:a<10):100*(u X)^2*(l X)^2< |(j:RR)-a*(len X+1:RR)|:=by
  by_contra! h
  exact hmem.2 (mem_biUnion.mpr ⟨a,memR.mpr ha,memF.mpr ⟨hmem.1,h⟩⟩)
 have h₁:=far r (by omega)
 have h₂:=far (r+1) (by omega)
 rw[absNN (sub_nonneg.mpr hm)] at h₁
 rw[castS,abs_of_nonpos (by nlinarith:(j:RR)-((r:RR)+1)*(len X+1:RR)<=0)] at h₂
 have hu:=u_pos X
 have hlen:(u X)^4=len X:=by
  rw[show (u X)^4=((u X)^2)^2 by ring,u_sq,sqRoot (castNN _)]
 have hl:(1:RR)<=len X:=mod_cast len_pos X
 have hδ:(10*(l X)^2/(u X)^2)*(len X+1:RR)<=100*(u X)^2*(l X)^2:=by
  rw[divMul,divLe (by positivity)]
  nlinarith[mulR
   (show (len X+1:RR)<=10*(u X)^4 by linarith) (sqNN (l X))]
 refine ⟨r,?_⟩
 dsimp
 constructor
 ·rw[le_sub_iff_add_le,leDiv hK]
  nlinarith
 ·have ha:(j:RR)/(len X+1)<=1+r-10*(l X)^2/(u X)^2:=by
   rw[divLe hK]
   nlinarith
  linarith

lemma rho_bound {X j:NN} (hj:j∈minor X):
  rho (root X^j)<=1-40*(l X)^4/len X:=by
 have ⟨r,hr⟩:=minor_separation hj
 dsimp at hr
 have hu:=u_pos X
 have hd:0<=10*(l X)^2/(u X)^2:=by positivity
 have hs:=sine_lower hd hr.1 hr.2
 have he:=powL (show 0<=2*(10*(l X)^2/(u X)^2) by positivity) hs 2
 have h₀:=angle_norm (exp_repr X j r)
 have hh:(2*(10*(l X)^2/(u X)^2))^2=400*(l X)^4/(len X:RR):=by
  rw[u_sq,mulP,div_pow,sqRoot (castNN _)]
  ring
 rw[hh] at he
 rw[show 40*(l X)^4/(len X:RR)=(400*(l X)^4/(len X:RR))/10 by ring]
 linarith

lemma half_lower {k:NN} (hk:3<=k):(k:RR)<=3*((k/2:NN):RR):=by
 exact_mod_cast (show k<=3*(k/2) by omega)

lemma rho_power {X j:NN} (hj:j∈minor X) (hk:3<=len X) (hl:1<=l X):
  rho (root X^j)^(len X/2)<=1/(len X:RR)^4:=by
 have hp:(0:RR)<len X:=mod_cast len_pos X
 have h:=rho_bound hj
 have hh:rho (root X^j)<=Real.exp (-(40*(l X)^4/len X)):=
  h.trans ((eqLe (by ring)).trans (leExp _))
 have hr:=powL (rho_nonneg _) hh (len X/2)
 rw[←expN] at hr
 refine hr.trans ?_
 have he:(l X)^4>=l X:=by
  calc
   _=l X*(l X)^3:=by ring
   _>=l X*1:=mulL (pow1 hl) (by linarith)
   _=_:=by ring
 calc
  _<=Real.exp (-ln ((len X:RR)^4)):=by
   apply Real.exp_le_exp.mpr
   rw[logP,nCast,mul_neg,neg_le_neg_iff,
    ←mulDiv,leDiv hp]
   change 4*l X*(len X:RR)<=_
   have hh₁:=mulL he (castNN (α:=RR) (len X/2))
   have hh₂:=mulR (half_lower hk) (by linarith:0<=l X)
   nlinarith[mulNN (castNN (α:=RR) (len X/2)) (by linarith:0<=l X)]
  _=_:=by rw[Real.exp_neg,expLn (by positivity),one_div]

end MoranCount.Decimal

-- A001101/MinorReference.lean
namespace MoranCount.Decimal

lemma fourth_power {k:NN} (hk:10<=k):(k:RR)^4<=(3:RR)^k:=by
 induction k,hk using Nat.le_induction with
 |base=>norm_num
 |succ k hk ih=>
  have h₀:(10:RR)<=k:=mod_cast hk
  have h₁:(k:RR)+1<=6/5*(k:RR):=by linarith
  rw[castS,pow_succ (3:RR)]
  refine (powL (by positivity) h₁ 4).trans ?_
  rw[mulP]
  linarith[show 0<=(3:RR)^k by positivity]

lemma block_scale {k:NN} (hk:10<=k):
  (k:RR)^4*(10:RR)^(k/2)<=(10:RR)^k:=by
 refine (mulR (fourth_power hk) (by positivity)).trans ?_
 apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:2≠0)).mp
 rw[mulP,powRC (3:RR) k 2,←powM (10:RR) (k/2),pow_two ((10:RR)^k)]
 exact mulLe (powL (by norm_num) (by norm_num) _)
  (powR (by norm_num) (by omega)) (by positivity) (by positivity)

lemma Bpos {X:NN} (hx:9<=X):(0:RR)<(X/9:NN):=by
 exact_mod_cast (show 0<X/9 by omega)

lemma reference_minor_raw {X j:NN} (hx:9<=X) (hk:10<=len X)
  (hl:1<=l X) (hj:j∈minor X) (d:NN):
  ‖∑i∈refs X d,phase X d j (i+1)‖<=190*(X/9:NN)/(len X:RR)^4:=by
 have hh:=ref_sum_bound (X:=X) d j (len X/2)
 have h1:=mulR (rho_power hj (by omega) hl)
  (castNN (α:=RR) (refSize X+1))
 have hb:(X:RR)<=18*(X/9:NN):=by exact_mod_cast (show X<=18*(X/9) by omega)
 have hr:((refSize X+1:NN):RR)<=10*(X/9:NN):=by
  exact_mod_cast (show refSize X+1<=10*(X/9) by unfold refSize;omega)
 have h2:=(block_scale hk).trans (pow_below (X:=X) (by omega))
 have hp:(0:RR)<len X:=mod_cast len_pos X
 refine hh.trans ((addLe h1 leR).trans ?_)
 field_simp
 nlinarith

def massCeil:=coeff+1
lemma massCeil_pos:0< massCeil:=by unfold massCeil;linarith[coeff_pos]

end MoranCount.Decimal


-- A001101/DigitFrequency.lean
namespace MoranCount.Harmonic

def grid (j:NN):=10^(j+1)
def ζ (q:NN):=cExp (2*(π:CC)*iC/q)
def wave (q h x:NN):CC:=(ζ q^h)^x
def digit (j x:NN):=x/10^j%10

lemma grid_pos (j:NN):0<grid j:=by unfold grid;positivity
lemma primitive {q:NN} (hq:0<q):IsPrimitiveRoot (ζ q) q:=
 Complex.isPrimitiveRoot_exp q hq.ne'
lemma ζ_norm {q:NN} (hq:0<q):‖ζ q‖=1:=
 (primitive hq).norm'_eq_one hq.ne'
lemma wave_norm {q:NN} (hq:0<q) (h x:NN):‖wave q h x‖=1:=by
 simp[wave,normP,ζ_norm hq]

lemma wave_eq {q r:NN} (hq:0<q) (hr:0<r) {h i:NN} (e:h*r=i*q):
  wave q h=wave r i:=by
 have h₀:(q:CC)≠0:=mod_cast hq.ne'
 have h₁:(r:CC)≠0:=mod_cast hr.ne'
 have hc:(h:CC)*r=(i:CC)*q:=mod_cast e
 funext x
 unfold wave ζ
 rw[←cExpN _ h,←cExpN _ i]
 congr 2
 field_simp
 simpa only[mulC (i:CC)] using hc

lemma combine {i j:NN} (hij:i<j) (a b:NN) (x:NN):
  wave (grid j) a x*wave (grid i) b x=
   wave (grid j) (a+b*10^(j-i)) x:=by
 have hg:grid j=10^(j-i)*grid i:=by
  unfold grid
  rw[←powA,show j-i+(i+1)=j+1 by omega]
 rw[wave_eq (grid_pos i) (grid_pos j) (h:=b) (i:=b*10^(j-i)) (by rw[hg,mulA])]
 unfold wave
 rw[powA,mulP]

lemma combine_nonzero {i j a:NN} (hij:i<j) (ha:¬ 10∣a) (b:NN):
  ¬ 10∣a+b*10^(j-i):=by
 have h:10∣b*10^(j-i):=dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
 rw[←Nat.dvd_add_iff_left h]
 exact ha

def numer (j h d r:NN):=9*(h*d)+r*grid j
def denom (j:NN):=9*grid j
def num (j h d r:NN):=numer j h d r/Nat.gcd (numer j h d r) (denom j)
def den (j h d r:NN):=denom j/Nat.gcd (numer j h d r) (denom j)

lemma denom_pos (j:NN):0<denom j:=nMulPos (by decide) (grid_pos j)

lemma red (j h d r:NN):
  0<den j h d r∧(num j h d r).Coprime (den j h d r)∧
   (num j h d r)*denom j=numer j h d r*den j h d r:=by
 let g:=Nat.gcd (numer j h d r) (denom j)
 have hg:0<g:=Nat.gcd_pos_of_pos_right _ (denom_pos j)
 have hn:g*num j h d r=numer j h d r:=nMulDiv (gcdL _ _)
 have hd:g*den j h d r=denom j:=nMulDiv (gcdR _ _)
 refine ⟨?_,Nat.coprime_div_gcd_div_gcd hg,?_⟩
 ·have hp:=denom_pos j
  by_contra! hle
  rw[show den j h d r=0 by omega,mul_zero] at hd
  omega
 ·rw[←hd,←hn]
  ring

lemma cast_wave (j h d r x:NN):
  wave (grid j) h (d*x)*wave 9 r x=wave (den j h d r) (num j h d r) x:=by
 have ⟨hp,_,hcross⟩:=red j h d r
 rw[wave_eq hp (denom_pos j) hcross]
 have he:wave (grid j) h (d*x)=wave (grid j) (h*d) x:=by
  unfold wave
  rw[←powM,←powM]
  ring_nf
 rw[he,wave_eq (grid_pos j) (denom_pos j) (h:=h*d) (i:=9*(h*d)) (by unfold denom;ring)]
 rw[wave_eq (by decide:0<9) (denom_pos j) (h:=r) (i:=r*grid j) (by unfold denom;ring)]
 unfold wave numer
 rw[powA,mulP]

lemma lower_aux {p j h:NN} (h₀:p.Prime) (h₁:p∣10) (h₂:¬p∣9)
  (h₃:¬p∣h) (d r:NN):
  p^(j+1)∣d*den j h d r:=by
 have hc:=(h₀.coprime_iff_not_dvd.mpr h₂).mul_right (h₀.coprime_iff_not_dvd.mpr h₃)
 have hd:=hc.pow_left (j+1)
 have hp:p^(j+1)∣grid j:=pow_dvd_pow_of_dvd h₁ _
 have hq:p^(j+1)∣numer j h d r*den j h d r:=by
  rw[←(red j h d r).2.2]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _
 have hx:p^(j+1)∣(r*grid j)*den j h d r:=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _
 unfold numer at hq
 rw[add_mul,←Nat.dvd_add_iff_left hx] at hq
 apply hd.dvd_of_dvd_mul_left
 convert hq using 1
 ring

lemma denominator_bounds {j h d:NN} (hd:0<d) (hh:¬10∣h) (r:NN):
  2^(j+1)<=d*den j h d r∧den j h d r<=9*10^(j+1):=by
 have hp:=(red j h d r).1
 refine ⟨?_,divSelf _ _⟩
 by_cases h₂:2∣h
 ·have h₅:¬5∣h:=fun h₅=>hh ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h₂ h₅)
  exact leT (nPowL (by decide:2<=5) _)
   (dvdLe (nMulPos hd hp) (lower_aux (by decide) (by decide) (by decide) h₅ d r))
 ·exact dvdLe (nMulPos hd hp) (lower_aux (by decide) (by decide) (by decide) h₂ d r)

end MoranCount.Harmonic

-- A001101/DigitDFT.lean
namespace MoranCount.Harmonic

def hit (j a x:NN):CC:=if digit j x=a then 1 else 0
def coeff (j a h:NN):CC:=
 (∑s∈rng (10^j),((ζ (grid j))⁻¹^h)^(a*10^j+s))/(grid j:CC)

lemma grid_mul (j:NN):grid j=10*10^j:=by unfold grid;rw[pow_succ']

lemma coeff_factor (j a h:NN):coeff j a h=
  ((ζ (grid j))⁻¹^h)^(a*10^j)*
   (∑s∈rng (10^j),((ζ (grid j))⁻¹^h)^s)/(grid j:CC):=by
 simp only[coeff,powA,mulS]

lemma coeff_zero (j a:NN):coeff j a 0=1/10:=by
 have hp:(10:CC)≠0:=by norm_num
 simp only[coeff,pow_zero,one_pow,sumK,cardR,nsmulEq,grid_mul]
 push_cast
 field_simp

lemma no_tenth {j h:NN} (a:NN) (hh:h∈rng (grid j))
  (hn:h≠0) (hd:10∣h):coeff j a h=0:=by
 let y:=(ζ (grid j))⁻¹^h
 have hz:=(primitive (grid_pos j)).inv
 have he:y^(10^j)=1:=by
  unfold y
  rw[←powM]
  apply (hz.pow_eq_one_iff_dvd _).mpr
  rw[grid_mul]
  exact (Nat.mul_dvd_mul_iff_right (by positivity)).mpr hd
 have hy:y≠1:=by
  intro h1
  have hdv:=(hz.pow_eq_one_iff_dvd h).mp h1
  exact (not_le.mpr (memR.mp hh)) (dvdLe (nePos hn) hdv)
 have hsum:=geom_sum_mul y (10^j)
 rw[he,sub_self] at hsum
 have hs:=(mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hy)
 rw[coeff_factor,hs,mul_zero,zero_div]

lemma wave_mod {q:NN} (hq:0<q) (h x:NN):
  wave q h (x%q)=wave q h x:=by
 have hp:(ζ q^h)^q=1:=by
  rw[powRC,(primitive hq).pow_eq_one,one_pow]
 unfold wave
 conv_rhs=>rw[←modDiv x q,powA,powM,hp,one_pow,mul1]

lemma block_orth {q:NN} (hq:0<q) (x:NN) {u:NN} (hu:u<q):
  ∑h∈rng q,((ζ q)⁻¹^h)^u*wave q h x=
   (q:CC)*if x%q=u then 1 else 0:=by
 rw[←MoranCount.orthogonality hq (primitive hq) (modLt x hq) hu]
 apply sumEq rfl
 intro h _
 rw[←wave_mod hq h x,wave,powRC ((ζ q)⁻¹) h u,powRC (ζ q) h,
  inv_pow,div_pow,divEq,mulC,inv_pow]

lemma block_criterion {a j:NN} (_ha:a<10) (x:NN):
  x%grid j=a*10^j+(x%grid j)%(10^j)↔digit j x=a:=by
 have hdiv:x%grid j/10^j=digit j x:=by
  rw[grid_mul,Nat.mod_mul_left_div_self]
  rfl
 have hp:0<10^j:=by positivity
 constructor
 ·intro he
  rw[←hdiv]
  conv_lhs=>rw[he,mulC a,Nat.mul_add_div hp,Nat.div_eq_of_lt (modLt _ hp),add_zero]
 ·intro he
  rw[←he,←hdiv,mulC,divMod]

lemma digit_expansion {a:NN} (ha:a<10) (j x:NN):
  ∑h∈rng (grid j),coeff j a h*wave (grid j) h x=hit j a x:=by
 have hg:=grid_pos j
 have hn:(grid j:CC)≠0:=mod_cast hg.ne'
 have hp:0<10^j:=by positivity
 simp only[coeff,divMul,sumM]
 rw[←sum_div,sumC]
 have hb (s:NN) (hs:s∈rng (10^j)):a*10^j+s<grid j:=by
  rw[grid_mul]
  calc
   _<a*10^j+10^j:=Nat.add_lt_add_left (memR.mp hs) _
   _=(a+1)*10^j:=by ring
   _<=_:=nMulR _ ha
 rw[sumEq rfl (fun s hs=>block_orth hg x (hb s hs))]
 rw[←mulS]
 have h₀:(∑s∈rng (10^j),if x%grid j=a*10^j+s then (1:CC) else 0)=
   hit j a x:=by
  rw[sum_eq_single (x%grid j%(10^j))]
  ·simp only[block_criterion ha,hit]
  ·intro b hb he
   apply if_neg
   intro h
   apply he
   rw[h,add_comm (a*_ ),Nat.add_mul_mod_self_right,modEq (memR.mp hb)]
  ·exact fun h=>False.elim (h (memR.mpr (modLt _ hp)))
 rw[h₀]
 field_simp

end MoranCount.Harmonic

-- A001101/DigitNorm.lean
namespace MoranCount.Harmonic

lemma root_power {q:NN} (hq:0<q) (h:NN):
  ζ q^h=cExp (((2*(π*((h:RR)/q)):RR):CC)*iC):=by
 have hp:(q:CC)≠0:=mod_cast hq.ne'
 unfold ζ
 rw[←cExpN]
 congr 1
 push_cast
 field_simp

lemma chord {q h:NN} (hh:h<q):
  4*(min (h:RR) ((q:RR)-h)/q)<=‖(ζ q)⁻¹^h-1‖:=by
 have hq:0<q:=by omega
 have hq':(0:RR)<q:=mod_cast hq
 have hh':(h:RR)<q:=mod_cast hh
 let z:=ζ q^h
 have hz:‖z‖=1:=by simp[z,normP,ζ_norm hq]
 have hn:z≠0:=norm_ne_zero_iff.mp (by rw[hz];norm_num)
 have he:‖(ζ q)⁻¹^h-1‖=‖z-1‖:=by
  rw[inv_pow]
  change ‖z⁻¹-1‖=_
  calc
   _=‖z*(z⁻¹-1)‖:=by rw[normM,hz,oneM]
   _=_:=by rw[mul_sub,mul_inv_cancel₀ hn,mul1,norm_sub_rev]
 let t:=π*((h:RR)/q)
 have hc:z.re=rCos t^2-rSin t^2:=by
  rw[show z=_ from root_power hq h,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul']
 have hs:‖z-1‖^2=4*rSin t^2:=by
  rw[←normSqEq,Complex.normSq_sub,Complex.normSq_one,
   normSqEq,hz,map_one,mul1,hc]
  nlinarith[trigSq t]
 let δ:=min (h:RR) ((q:RR)-h)/q
 have hd:0<=δ:=divNN (le_min (castNN _) (by linarith)) hq'.le
 have hv₁:δ<=(h:RR)/q:=divR (min_le_left _ _) hq'.le
 have hv₂:δ<=1-(h:RR)/q:=by
  have h₁:δ<=((q:RR)-h)/q:=divR (min_le_right _ _) hq'.le
  rwa[sub_div,div_self hq'.ne'] at h₁
 have hn':2*δ<=rSin t:=Decimal.sine_lower hd hv₁ hv₂
 rw[he]
 change 4*δ<=_
 nlinarith[normNN (z-1),powL (by linarith:0<=2*δ) hn' 2]

lemma coeff_mul_bound (j a h:NN):
  ‖coeff j a h‖*grid j*‖(ζ (grid j))⁻¹^h-1‖<=2:=by
 let z:=(ζ (grid j))⁻¹^h
 have hz:‖z‖=1:=by simp[z,normP,norm_inv,ζ_norm (grid_pos j)]
 have hq:(0:RR)<grid j:=mod_cast grid_pos j
 rw[coeff_factor,norm_div,normM,normNat]
 change ‖z^(a*10^j)‖*‖∑s∈rng (10^j),z^s‖/grid j*grid j*‖z-1‖<=_
 rw[div_mul_cancel₀ _ hq.ne',normP,hz,one_pow,oneM,←normM,geom_sum_mul]
 exact (normSub _ _).trans (by simp[normP,hz];norm_num)

lemma coeff_bound (j a h:NN) (hh:h<grid j):
  ‖coeff j a h‖<=1/((h:RR)+1)+1/((grid j:RR)-h):=by
 have hp:(0:RR)<grid j:=mod_cast grid_pos j
 have hh':(h:RR)<grid j:=mod_cast hh
 by_cases h₀:h=0
 ·subst h
  rw[coeff_zero]
  simp only[norm_div,norm_one,cast0,zero_add,div_one,sub_zero]
  norm_num
  linarith[inv_pos.mpr hp]
 have hpos:(1:RR)<=h:=by exact_mod_cast (show 1<=h by omega)
 have hb:=(mulL (chord hh)
  (show 0<=‖coeff j a h‖*grid j by positivity)).trans (coeff_mul_bound j a h)
 have he:4*‖coeff j a h‖*min (h:RR) ((grid j:RR)-h)<=2:=by
  refine (eqLe ?_).trans hb
  field_simp
 rcases le_total (h:RR) ((grid j:RR)-h) with hl|hr
 ·rw[min_eq_left hl] at he
  refine leT ?_ (le_add_of_nonneg_right (one_div_pos.mpr (sub_pos.mpr hh')).le)
  rw[leDiv (by positivity)]
  nlinarith[normNN (coeff j a h)]
 ·rw[min_eq_right hr] at he
  refine leT ?_ (leAddL (by positivity))
  rw[leDiv (sub_pos.mpr hh')]
  linarith

lemma harmonic_sum (n:NN):
  (∑h∈rng n,(1:RR)/(h+1:RR))<=1+ln n:=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[sumSucc,castS]
  by_cases h:n=0
  ·simp[h]
  have hp:(0:RR)<n:=mod_cast nePos h
  have hq:(0:RR)<n+1:=by positivity
  have hh:=logSub (div_pos hp hq)
  rw[Real.log_div hp.ne' hq.ne'] at hh
  have he:(n:RR)/(n+1)-1= -1/(n+1:RR):=by field_simp;ring
  rw[he,neg_div] at hh
  linarith

lemma coeff_l1 (j a:NN):
  (∑h∈rng (grid j),‖coeff j a h‖)<=2*(1+ln (grid j)):=by
 refine leT (sumLe (fun h hh=>coeff_bound j a h (memR.mp hh))) ?_
 rw[sumAdd]
 have he:∑h∈rng (grid j),(1:RR)/((grid j:RR)-h)=
   ∑h∈rng (grid j),(1:RR)/(h+1:RR):=by
  rw[←sum_range_reflect (fun h=>(1:RR)/(h+1:RR)) (grid j)]
  refine sumEq rfl ?_
  intro h hh
  have h₁:=memR.mp hh
  rw[castSub (by omega),castSub (by omega)]
  push_cast
  ring
 rw[he]
 linarith[harmonic_sum (grid j)]

end MoranCount.Harmonic

-- A001101/DigitJoint.lean
namespace MoranCount.Harmonic

def oneDigit (j:NN) (f:NN->CC):=fun x=>f (digit j x)
def coef (j:NN) (f:NN->CC) (h:NN):=∑a∈rng 10,f a*coeff j a h
def loss (U:NN):RR:=20*(1+ln (grid U))

lemma loss_bound (U:NN):1<=loss U:=by
 unfold loss
 linarith[logNN (grid U)]

lemma coef_zero (j h:NN) (f:NN->CC) (h₁:h∈rng (grid j)) (h₂:h≠0)
  (h₃:10∣h):coef j f h=0:=by
 simp[coef,fun a=>no_tenth a h₁ h₂ h₃]

lemma oneDigit_eq (j:NN) (f:NN->CC) (x:NN):
  (∑h∈rng (grid j),coef j f h*wave (grid j) h x)=f (digit j x):=by
 unfold coef
 simp only[sumM,mulA]
 rw[sumC]
 have he (a:NN) (ha:a∈rng 10):
   (∑h∈rng (grid j),f a*(coeff j a h*wave (grid j) h x))=
    if digit j x=a then f a else 0:=by
  rw[←mulS,digit_expansion (memR.mp ha)]
  simp[hit]
 rw[sumEq rfl he,sum_ite_eq_of_mem]
 exact memR.mpr (modLt _ (by decide))

lemma oneDigit_norm {j U:NN} (hj:j<=U) {f:NN->CC}
  (hf:∀a<10,‖f a‖<=1):∑h∈rng (grid j),‖coef j f h‖<=loss U:=by
 have hl:ln (grid j)<=ln (grid U):=by
  apply logLe (mod_cast grid_pos j)
  exact_mod_cast nPowR (by decide:0<10) (Nat.succ_le_succ hj)
 calc
  _<=∑h∈rng (grid j),∑a∈rng 10,‖f a*coeff j a h‖:=
   sumLe (fun _ _=>normSum _ _)
  _=∑a∈rng 10,∑h∈rng (grid j),‖f a*coeff j a h‖:=sumC
  _<=∑_a∈rng 10,2*(1+ln (grid U)):=by
   apply sumLe
   intro a ha
   refine leT ?_ ((coeff_l1 j a).trans (by linarith))
   exact sumLe (fun h _=>by
    rw[normM]
    exact mulLe1 (normNN _) (hf a (memR.mp ha)))
  _=_:=by rw[sumK,cardR,nsmulEq];unfold loss;push_cast;ring

def higherWave (D U:NN) (I:FS NN) (v:NN->CC):Prop:=
 v=1∨∃j h,j∈Icc D U∧(∀i∈I,i<j)∧¬10∣h∧v=wave (grid j) h

lemma over_step {D U i:NN} {I:FS NN} {v:NN->CC}
  (hv:higherWave D U (insert i I) v) (hi:i∈Icc D U) (hi':∀a∈I,a< i)
  {h:NN} (hh:h=0∨¬ 10∣h):
  higherWave D U I (v*wave (grid i) h):=by
 rcases hv with he|⟨j,a,hj,hij,ha,he⟩
 ·rw[he,oneM]
  rcases hh with h₀|h₁
  ·left;ext;simp[wave,h₀]
  ·exact Or.inr ⟨i,h,hi,hi',h₁,rfl⟩
 ·have hm:=hij i (inIns i I)
  right
  refine ⟨j,a+h*10^(j-i),hj,fun b hb=>hij b (memIns hb),
   combine_nonzero hm ha h,?_⟩
  rw[he]
  ext x
  exact combine hm a h x

def Small (D U:NN) (T:(NN->CC) →ₗ[CC] CC) (ε:RR):Prop:=
 T 1=0∧∀j∈Icc D U,∀h,¬10∣h->‖T (wave (grid j) h)‖<=ε

lemma transfer_aux {D U:NN} {ε:RR} (hε:0<=ε) {T:(NN->CC) →ₗ[CC] CC}
  (hs:Small D U T ε) (g:NN->NN->CC)
  (I:FS NN) (hI:I⊆Icc D U) (hg:∀i∈I,∀a<10,‖g i a‖<=1)
  (v:NN->CC) (hv:higherWave D U I v):
  ‖T (v*∏i∈I,oneDigit i (g i))‖<=loss U^I.card*ε:=by
 induction I using Finset.induction_on_max generalizing v with
 |empty=>
  simp only[prod_empty,mul1,card_empty,pow_zero,oneM]
  rcases hv with rfl|⟨j,h,hj,_,hh,rfl⟩
  ·simpa[hs.1] using hε
  ·exact hs.2 j hj h hh
 |insert i I hi ih=>
  have hn:i∉I:=fun h=>(lt_irrefl _) (hi i h)
  have hiu:=hI (inIns i I)
  have hsub:I⊆Icc D U:=fun _ h=>hI (memIns h)
  have hgg:∀j∈I,∀a<10,‖g j a‖<=1:=fun j h=>hg j (memIns h)
  let P:=∏j∈I,oneDigit j (g j)
  have he:v*∏j∈insert i I,oneDigit j (g j)=
    ∑h∈rng (grid i),coef i (g i) h•((v*wave (grid i) h)*P):=by
   rw[prod_insert hn]
   ext x
   change (v*(oneDigit i (g i)*P)) x=_
   simp only[Pi.mul_apply,oneDigit,Finset.sum_apply,Pi.smul_apply,smulEq]
   rw[←oneDigit_eq i (g i) x,sumM,mulS]
   exact sumEq rfl (fun _ _=>by ring)
  rw[he,map_sum]
  apply leT (normSum _ _)
  calc
   _<=∑h∈rng (grid i),‖coef i (g i) h‖*(loss U^I.card*ε):=by
    apply sumLe
    intro h hh
    rw[map_smul,smulEq,normM]
    by_cases hc:coef i (g i) h=0
    ·simp[hc]
    ·have hgood:h=0∨¬10∣h:=or_iff_not_imp_left.mpr (fun h0 h10=>
      hc (coef_zero i h _ hh h0 h10))
     exact mulL (ih hsub hgg _ (over_step hv hiu hi hgood)) (normNN _)
   _<=loss U*(loss U^I.card*ε):=by
    rw[←sumM]
    have hl:0<=loss U:=leT zero_le_one (loss_bound _)
    exact mulR (oneDigit_norm (inIcc.mp hiu).2
     (hg i (inIns _ _))) (by positivity)
   _=_:=by rw[card_insert_of_notMem hn,pow_succ'];ring

lemma joint {D U:NN} {ε:RR} (hε:0<=ε) {T:(NN->CC) →ₗ[CC] CC}
  (hs:Small D U T ε) (g:NN->NN->CC)
  (I:FS NN) (hI:I⊆Icc D U) (hg:∀i∈I,∀a<10,‖g i a‖<=1):
  ‖T (∏i∈I,oneDigit i (g i))‖<=loss U^I.card*ε:=by
 simpa only[oneM] using transfer_aux hε hs g I hI hg 1 (Or.inl rfl)
end MoranCount.Harmonic

-- A001101/DigitPolynomial.lean
namespace MoranCount.Harmonic

def centerDigit (a:NN):RR:=(2*(a:RR)-9)/9
def middle (I:FS NN) (x:NN):=∑j∈I,centerDigit (digit j x)
def test (I:FS NN) (x:NN):CC:=middle I x

lemma centerDigit_bound {a:NN} (ha:a<10):|centerDigit a|<=1:=by
 have hh:(a:RR)<=9:=by exact_mod_cast (show a<=9 by omega)
 unfold centerDigit
 rw[abs_le]
 constructor<;>linarith[castNN (α:=RR) a]

lemma tuple {D U:NN} {ε:RR} (hε:0<=ε) {T:(NN->CC) →ₗ[CC] CC}
  (hs:Small D U T ε) {I:FS NN} (hI:I⊆Icc D U)
  {h:NN} (p:Fin h->I):
  ‖T (∏i,oneDigit (p i).val (fun a=>(centerDigit a:CC)))‖<=loss U^h*ε:=by
 let f:=fun i=>(p i).val
 let J:=univ.image f
 let g:=fun (j a:NN)=>∏_i∈univ.filter (fun i=>f i=j),(centerDigit a:CC)
 have hsub:J⊆Icc D U:=by
  intro j hj
  obtain ⟨i,_,rfl⟩:=inImg.mp hj
  exact hI (p i).property
 have hg:∀j∈J,∀a<10,‖g j a‖<=1:=by
  intro j _ a ha
  unfold g
  rw[norm_prod]
  refine prod_le_one (fun _ _=>normNN _) (fun _ _=>?_)
  rw[normR,rNorm]
  exact centerDigit_bound ha
 have hj:∀i∈univ,f i∈J:=fun _ hi=>mem_image_of_mem f hi
 have he:(∏j∈J,oneDigit j (g j))=
   ∏i,oneDigit (p i).val (fun a=>(centerDigit a:CC)):=by
  funext x
  rw[prod_apply,prod_apply]
  exact prod_fiberwise_of_maps_to' hj (fun j=>(centerDigit (digit j x):CC))
 have hc:J.card<=h:=card_image_le.trans (by simp)
 rw[←he]
 exact (joint hε hs g J hsub hg).trans
  (mulR (powR (loss_bound _) hc) hε)

lemma moment {D U:NN} {ε:RR} (hε:0<=ε) {T:(NN->CC) →ₗ[CC] CC}
  (hs:Small D U T ε) {I:FS NN} (hI:I⊆Icc D U) (h:NN):
  ‖T (test I ^ h)‖<=((I.card:RR)*loss U)^h*ε:=by
 have he:test I=∑j:I,oneDigit j.val (fun a=>(centerDigit a:CC)):=by
  funext x
  rw[Finset.sum_apply,univ_eq_attach,sum_attach I (fun j=>oneDigit j
   (fun a=>(centerDigit a:CC)) x)]
  simp[test,middle,oneDigit]
 rw[he,Fintype.sum_pow,map_sum]
 apply leT (normSum _ _)
 refine (sumCard _ _ _ (fun p _=>tuple hε hs hI p)).trans ?_
 rw[card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,nsmulEq,castP,
  mulP,mulA]

def poly (z:CC) (I:FS NN) (H:NN):NN->CC:=
 ∑n∈rng H,(z^n/n.factorial)•(test I ^ n)

lemma poly_eq (z:CC) (I:FS NN) (H x:NN):
  poly z I H x=∑n∈rng H,(z*test I x)^n/n.factorial:=by
 simp only[poly,Finset.sum_apply,Pi.smul_apply,Pi.pow_apply,smulEq,mulP,
  divMul]

lemma polynomial {D U:NN} {ε:RR} (hε:0<=ε) {T:(NN->CC) →ₗ[CC] CC}
  (hs:Small D U T ε) {I:FS NN} (hI:I⊆Icc D U) (H:NN)
  {z:CC} (hz:‖z‖<=1) {B:RR} (hb:1<=B) (hc:(I.card:RR)*loss U<=B):
  ‖T (poly z I H)‖<=(H:RR)*B^H*ε:=by
 unfold poly
 rw[map_sum]
 apply leT (normSum _ _)
 have hl:0<=loss U:=zero_le_one.trans (loss_bound U)
 refine leT (b:=∑_n∈rng H,B^H*ε) ?_ (by
  rw[sumK,cardR,nsmulEq,mulA])
 apply sumLe
 intro n hn
 rw[map_smul,smulEq,normM,norm_div,normP,normNat]
 have hf:(1:RR)<=n.factorial:=mod_cast Nat.factorial_pos n
 have hu:‖z‖^n/(n.factorial:RR)<=1:=
  (div_le_one (by linarith)).mpr ((pow_le_one₀ (normNN _) hz).trans hf)
 exact (mulLe1 (normNN _) hu).trans ((moment hε hs hI n).trans
  (mulR ((powL (by positivity) hc n).trans
   (powR hb (memR.mp hn).le)) hε))
end MoranCount.Harmonic

-- A001101/DigitTaylor.lean
namespace MoranCount.Harmonic

lemma exp_tail (z:CC) (H:NN):
  ‖cExp z-∑n∈rng H,z^n/n.factorial‖<=Real.exp (2*‖z‖)/2^H:=by
 refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z H).trans ?_
 have ht:=(NormedSpace.expSeries_div_hasSum_exp ‖z‖).tendsto_sum_nat
 rw[←Real.exp_eq_exp_ℝ] at ht
 apply le_of_tendsto (ht.sub_const _)
 filter_upwards[evGe H] with N hN
 rw[sum_range_sub_sum_range hN,leDiv (by positivity),sumM]
 refine leT ?_ (Real.sum_le_exp_of_nonneg (by positivity) N)
 refine leT (b:=∑n∈(rng N).filter (fun n=>H<=n),(2*‖z‖)^n/n.factorial)
  (sumLe ?_) (sumSubLe (filtSub _ _) (by intros;positivity))
 intro n hn
 rw[mulP,divMul,mulC (‖z‖^n)]
 exact divR (mulR
  (powR (by norm_num) (memF.mp hn).2) (by positivity)) (by positivity)

lemma full {k x:NN} (hx:x<10^k):
  middle (rng k) x=dev k (S x)/9:=by
 induction k generalizing x with
 |zero=>
  have he:x=0:=by simpa using hx
  simp[middle,he,S,dev]
 |succ k ih=>
  have h:x/10<10^k:=Nat.div_lt_of_lt_mul (by rwa[←pow_succ'])
  have hd (j:NN):digit (j+1) x=digit j (x/10):=by
   rw[digit,digit,Nat.div_div_eq_div_mul,pow_succ']
  have hs:S x=(x%10)+S (x/10):=by
   simpa only[modDiv] using decimal_add (modLt x (by decide:0<10)) (x/10)
  rw[middle,sum_range_succ']
  simp only[hd]
  change middle (rng k) (x/10)+_=_
  rw[ih h,hs]
  unfold centerDigit digit dev
  simp only[pow_zero,Nat.div_one]
  push_cast
  ring

lemma omitted {k:NN} {I:FS NN} (hi:I⊆rng k) (x:NN):
  |middle (rng k) x-middle I x|<=((rng k \ I).card:RR):=by
 unfold middle
 rw[←sum_sdiff hi,add_sub_cancel_right]
 refine (abs_sum_le_sum_abs _ _).trans ?_
 refine (sumCard _ _ 1 (fun j _=>
  centerDigit_bound (modLt _ (by decide:0<10)))).trans ?_
 rw[nsmulEq,mul1]

def char (z:CC) (I:FS NN) (x:NN):=cExp (z*test I x)

lemma char_norm {z:CC} (hz:z.re=0) (I:FS NN) (x:NN):
  ‖char z I x‖=1:=by
 simp[char,test,normExp,Complex.mul_re,hz]

lemma char_diff {k:NN} {I:FS NN} (hi:I⊆rng k)
  {z:CC} (hz:z.re=0) (h:‖z‖*(rng k \ I).card<=1) (x:NN):
  ‖char z (rng k) x-char z I x‖<=2*(‖z‖*(rng k \ I).card):=by
 let w:=z*(test (rng k) x-test I x)
 have hw:‖w‖<=‖z‖*(rng k \ I).card:=by
  unfold w test
  rw[normM,←Complex.ofReal_sub,normR,rNorm]
  exact mulL (omitted hi x) (normNN _)
 have he:char z (rng k) x-char z I x=(cExp w-1)*char z I x:=by
  unfold char w
  rw[sub_mul,oneM,←cExpAdd]
  ring_nf
 rw[he,normM,char_norm hz,mul1]
 exact (Complex.norm_exp_sub_one_le (hw.trans h)).trans (by gcongr)

def remCost (k H:NN) (z:CC):=2*Real.exp (2+2*k*‖z‖^2)/2^H

lemma remainder {k H:NN} {I:FS NN} (hi:I⊆rng k)
  {z:CC} (h:‖z‖*(rng k \ I).card<=1):
  (∑x∈rng (10^k),‖char z I x-poly z I H x‖)<=10^k*remCost k H z:=by
 let t:=2*‖z‖/9
 have ht:0<=t:=by unfold t;positivity
 have hpt (x:NN) (hx:x∈rng (10^k)):
   ‖char z I x-poly z I H x‖<=
    Real.exp 2*(Real.exp (t*dev k (S x))+Real.exp (-t*dev k (S x)))/2^H:=by
  rw[poly_eq,char]
  refine (exp_tail _ _).trans (divR ?_ (by positivity))
  have he:2*‖z*test I x‖<=2+t*|dev k (S x)|:=by
   have hh:|middle I x|<=|dev k (S x)|/9+(rng k \ I).card:=by
    have h₁:=abs_sub_abs_le_abs_sub (middle I x) (middle (rng k) x)
    rw[abs_sub_comm (middle I x)] at h₁
    have h₂:=h₁.trans (omitted hi x)
    rw[full (memR.mp hx),abs_div,abs_of_pos (by norm_num:(0:RR)<9)] at h₂
    linarith
   rw[normM,test,normR,rNorm]
   unfold t
   linarith[mulL hh (normNN z)]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw[Real.exp_add]
  apply mulL _ (Real.exp_pos _).le
  rcases le_total 0 (dev k (S x)) with hp|hn
  ·rw[absNN hp]
   exact le_add_of_nonneg_right (Real.exp_pos _).le
  ·rw[abs_of_nonpos hn,mul_neg,←neg_mul]
   exact leAddL (Real.exp_pos _).le
 refine (sumLe hpt).trans ?_
 rw[←sum_div,←mulS,sumAdd]
 refine leT (divR (mulL
  (addLe (moment_bound k t) (moment_bound k (-t))) (Real.exp_pos _).le) (by positivity)) ?_
 rw[neg_sq,show 81*(k:RR)*t^2/2=2*k*‖z‖^2 by unfold t;ring,remCost,Real.exp_add]
 exact eqLe (by ring)
end MoranCount.Harmonic

-- A001101/DigitSieve.lean
namespace MoranCount.Harmonic

lemma mod_nine (a b:NN):
  ∑r∈rng 9,wave 9 r a/wave 9 r b=
   (9:CC)*if a%9=b%9 then 1 else 0:=by
 have h₉:0<9:=by decide
 simpa only[nCast] using calc
  _=∑r∈rng 9,(ζ 9^(a%9)/ζ 9^(b%9))^r:=by
   apply sumEq rfl
   intro r _
   rw[←wave_mod h₉ r a,←wave_mod h₉ r b,wave,wave,div_pow,
    powRC (ζ 9) r (a%9),powRC (ζ 9) r (b%9)]
  _=((9:NN):CC)*if a%9=b%9 then 1 else 0:=
   orthogonality h₉ (primitive h₉) (modLt a h₉) (modLt b h₉)

lemma sieve_identity (s:FS NN) (u:NN->NN) (v b j h:NN):
  9*(∑i∈s with v*u i%9=b%9,wave (grid j) h (v*u i))=
   ∑r∈rng 9,(∑i∈s,wave (den j h v (r*v)) (num j h v (r*v)) (u i))/wave 9 r b:=by
 simp only[sum_div]
 rw[sumC,sumF,mulS]
 apply sumEq rfl
 intro i _
 have he (r:NN):wave (den j h v (r*v)) (num j h v (r*v)) (u i)=
   wave (grid j) h (v*u i)*wave 9 r (v*u i):=by
  rw[←cast_wave]
  congr 1
  unfold wave
  rw[powM]
  rw[←powM]
 simp only[he,mulDiv]
 rw[←mulS,mod_nine]
 split<;>ring

lemma sieve {s:FS NN} {u:NN->NN} {v:NN} (hv:0<v) (b:NN)
  {D U j h:NN} (hj:j∈Icc D U) (hh:¬10∣h) {E:RR}
  (he:∀q a:NN,0<q->a.Coprime q->2^(D+1)<=v*q->q<=9*grid U->
   ‖∑i∈s,wave q a (u i)‖<=E):
  ‖∑i∈s with v*u i%9=b%9,wave (grid j) h (v*u i)‖<=E:=by
 have h₉:(0:RR)<9:=by norm_num
 apply (mulIffR h₉).mp
 rw[show (9:RR)=‖(9:CC)‖ by norm_num,←normM,sieve_identity]
 refine (normSum _ _).trans (leT (b:=∑_r∈rng 9,E) ?_ (by simp))
 apply sumLe
 intro r _
 rw[norm_div,wave_norm (by decide:0<9),div_one]
 have ⟨hq,hcop,_⟩:=red j h v (r*v)
 have ⟨hl,hu⟩:=denominator_bounds (j:=j) hv hh (r*v)
 have ⟨hd,hj'⟩:=inIcc.mp hj
 exact he _ _ hq hcop
  ((nPowR (by decide:0<2) (Nat.succ_le_succ hd)).trans hl)
  (hu.trans (nMulL _ (nPowR (by decide) (Nat.succ_le_succ hj'))))

lemma wave_interval {q a:NN} (hq:1<q) (hcop:a.Coprime q) (n:NN):
  ‖∑i∈rng n,wave q a (i+1)‖<=q:=by
 have hq':0<q:=by omega
 have hz:=(primitive hq').pow_of_coprime a hcop
 have hf (k:NN):(∑i∈rng (q*k),wave q a (i+1))=0:=by
  induction k with
  |zero=>simp
  |succ k ih=>
   rw[Nat.mul_succ,sumRA,ih,zero_add]
   have he (i:NN):wave q a (q*k+i+1)=(ζ q^a)^i*(ζ q^a):=by
    rw[wave,add_assoc,powA,powM,hz.pow_eq_one,one_pow,oneM,pow_succ]
   simp only[he,←sumM,hz.geom_sum_eq_zero hq,zero_mul]
 have he:q*(n/q)+n%q=n:=divMod n q
 conv_lhs=>rw[←he,sumRA,hf,zero_add]
 refine (normSum _ _).trans ?_
 simp only[wave_norm hq',sumK,cardR,nsmulEq,mul1]
 exact_mod_cast (modLt n hq').le

lemma reference_wave (X d:NN) {D U j h:NN} (hj:j∈Icc D U) (hh:¬10∣h):
  ‖∑i∈refs X d,wave (grid j) h (i+1)‖<=9*(grid U:RR):=by
 have he (q a:NN) (_:0<q) (hcop:a.Coprime q) (hl:2^(D+1)<=1*q)
   (hu:q<=9*grid U):‖∑i∈rng (refSize X),wave q a (i+1)‖<=9*(grid U:RR):=by
  have hq:1<q:=by
   rw[oneM] at hl
   exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hl
  exact (wave_interval hq hcop _).trans (mod_cast hu)
 simpa only[oneM,refs] using sieve (s:=rng (refSize X)) (u:=fun i=>i+1)
  (v:=1) (by decide) d hj hh he

def PrimeLinear (X d D U:NN) (E:RR):Prop:=
 ∀q a:NN,0<q->a.Coprime q->2^(D+1)<=d*q->q<=9*grid U->
  ‖∑p∈rng (X/d+1) with p.Prime,wave q a p‖<=E

end MoranCount.Harmonic

-- A001101/DigitSample.lean
namespace MoranCount.Harmonic

lemma ref_card (X d:NN):(refs X d).card=X/9:=by
 rw[refs,refSize,card_filter]
 suffices ∀t:NN,(∑i∈rng (9*t),if (i+1)%9=d%9 then 1 else 0)=t from this _
 intro t
 induction t with
 |zero=>simp
 |succ t ih=>
  rw[Nat.mul_succ,sumRA,ih]
  have he (i:NN):(9*t+i+1)%9=(i+1)%9:=by omega
  simp only[he]
  have hh:∀r:Fin 9,(∑i∈rng 9,if (i+1)%9=r.val then 1 else 0)=1:=by decide
  rw[hh ⟨d%9,modLt _ (by decide)⟩]

end MoranCount.Harmonic

-- A001101/DigitPhase.lean
namespace MoranCount.Harmonic

def angle (X j r:NN):CC:=
 ((π*((j:RR)-r*((len X:RR)+1))/((len X:RR)+1):RR):CC)*iC

lemma angle_re (X j r:NN):(angle X j r).re=0:=by rw[angle,Complex.mul_re,Complex.ofReal_im];simp

lemma u_four (X:NN):(u X)^4=len X:=by
 rw[show (u X)^4=((u X)^2)^2 by ring,u_sq,sqRoot (castNN _)]

lemma angle_bound {X j r:NN} (hj:j∈arc X r):
  ‖angle X j r‖<=400*(l X)^2/(u X)^2:=by
 have hu:=u_pos X
 have hh:=(memF.mp hj).2
 rw[angle,normM,Complex.norm_I,mul1,normR,rNorm,
  abs_div,abs_mul,abs_of_pos piPos,abs_of_pos (by positivity:(0:RR)<len X+1)]
 refine (divR (mulLe Real.pi_lt_four.le hh
  (absN _) (by norm_num)) (by positivity)).trans ?_
 have h:(u X)^4<=(len X:RR)+1:=by rw[u_four];linarith
 refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans ?_
 exact eqLe (by field_simp;ring)

lemma root_angle (X j r:NN):
  root X^j=ζ 9^r*cExp (angle X j r*2/9):=by
 have he:modulus X=9*(len X+1):=by unfold modulus width len;omega
 have hx:(len X:CC)+1≠0:=by exact_mod_cast (show len X+1≠0 by omega)
 rw[root,ζ,angle,←cExpN,←cExpN,←cExpAdd,he]
 congr 1
 push_cast
 field_simp
 ring

def rotate (X d:NN) (z:CC):=cExp (-(z*((dev (len X) d:CC)/9)))

lemma rotate_norm (X d:NN) {z:CC} (hz:z.re=0):‖rotate X d z‖=1:=by
 rw[rotate,normExp]
 simp[Complex.mul_re,hz]

lemma phase_angle {X x d:NN} (hx:x<=X) (hm:x%9=d%9) (j r:NN):
  phase X d j x=
   rotate X d (angle X j r)*char (angle X j r) (rng (len X)) x:=by
 have hs:S x%9=d%9:=Eq.trans (Nat.modEq_nine_digits_sum x).symm hm
 have hw:(ζ 9^r)^S x=(ζ 9^r)^d:=by
  change wave 9 r (S x)=wave 9 r d
  rw[←wave_mod (by decide:0<9) r (S x),hs,wave_mod (by decide)]
 have hn:(ζ 9^r)^d≠0:=pow_ne_zero _ (pow_ne_zero _
  ((primitive (by decide:0<9)).ne_zero (by decide)))
 rw[phase,div_pow,powRC (root X) (S x),powRC (root X) d,root_angle X j r,
  mulP,mulP,hw,mul_div_mul_left _ _ hn,←cExpN,←cExpN,
  ←Complex.exp_sub,rotate,char,test,full (hx.trans_lt (pow_above X)),←cExpAdd]
 congr 1
 unfold dev
 push_cast
 ring

end MoranCount.Harmonic

-- A001101/VaughanBlock.lean
namespace MoranCount.Vaughan
open Salt.MR Salt.LS Salt.ExpSum ArithmeticFunction

lemma log_len {X x:NN} (hx:x<=X):ln x<=9*(len X:RR):=by
 have h:=log_nat_mono (hx.trans (pow_above X).le)
 rw[castP,logP] at h
 refine h.trans ?_
 push_cast
 rw[mulC (len X:RR)]
 exact mulR (by linarith[logSub (by norm_num:(0:RR)<10)]) (castNN _)

lemma log_bound {X x:NN} (hx:x<=X):1+ln x<=20*(len X:RR):=by
 have h:(1:RR)<=len X:=mod_cast len_pos X
 linarith[log_len hx]

lemma log_double {X x:NN} (hp:0<x) (hx:x<=X):
  1+ln (2*(x:RR))<=20*(len X:RR):=by
 have h:(1:RR)<=len X:=mod_cast len_pos X
 rw[Real.log_mul (by norm_num) (by positivity)]
 linarith[log_len hx,logSub (by norm_num:(0:RR)<2)]

lemma active_real {Z M q X w K L P:RR} (hz:0<=Z) (hm:0<=M) (hq:0<q)
  (hx:0<=X) (hw:0<w) (hk:1<=K) (hl:0<=L) (hl':L<=K)
  (hp:P<=K) (hzm:Z*M<=X)
  (hZ:Z<=X/w^2) (hM:M<=X/w^2) (hQ:q<=X/w^2) (hL:Z*M/q<=X/w^2):
  √(Z*(L*L*(2*M*(Z+(M/q+1)*(6*Z+12*q*P)))))<=10*K^2*X/w:=by
 have hk':0<K:=by linarith
 let A:=X/w^2
 have ha:0<=A:=by unfold A;positivity
 have hi:Z+(M/q+1)*(6*Z+12*q*P)<=37*A*K:=by
  have he:Z+(M/q+1)*(6*Z+12*q*P)=
    7*Z+6*(Z*M/q)+12*(M*P)+12*(q*P):=by field_simp;ring
  rw[he]
  have hmp:M*P<=A*K:=(mulL hp hm).trans
   (mulR hM hk'.le)
  have hqp:q*P<=A*K:=(mulL hp hq.le).trans
   (mulR hQ hk'.le)
  have hak:=leMul1 ha hk
  change Z<=A at hZ
  change Z*M/q<=A at hL
  linarith
 rw[Real.sqrt_le_iff]
 refine ⟨by positivity,?_⟩
 rw[show ∀b:RR,Z*(L*L*(2*M*b))=2*(Z*M)*L^2*b by intro b;ring]
 refine (mulL hi (by positivity)).trans ?_
 have hprod:2*(Z*M)*L^2<=2*X*K^2:=by gcongr
 refine (mulR hprod (by positivity:0<=37*A*K)).trans ?_
 have hk3:=powR hk (show 3<=4 by decide)
 have he:2*X*K^2*(37*A*K)=74*(X/w)^2*K^3:=by unfold A;ring
 rw[he]
 refine (mulL hk3 (by positivity:0<=74*(X/w)^2)).trans ?_
 rw[show (10*K^2*X/w)^2=100*(X/w)^2*K^4 by ring]
 gcongr
 norm_num

lemma active_block {x X D E q w:NN} (hx:x<=X) (hD:w^2<=D)
  (hd:D<=E) (he:E<=2*D) (hw:1<=w) (hq:w^2<=q)
  (hqx:q*w^2<=X) (ha:(D+1)*(w^2+1)<=x):
  typeIIBlockBd q x D E<=10*(20*(len X:RR))^2*X/w:=by
 have hp:0<w^2:=by positivity
 have hqp:=hp.trans_le hq
 have hq':q<=X:=(nLeMulR _ hp).trans hqx
 have he':(E:RR)<=2*D:=mod_cast he
 have hd':(D:RR)<=E:=mod_cast hd
 have hD':(D:RR)*w^2<=X:=by
  exact_mod_cast ((nMulLe (leSucc D) (leSucc (w^2))).trans (ha.trans hx))
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 let M:=x/(D+1)
 have hmd:(M:RR)*D<=X:=by
  exact_mod_cast ((nMulL M (leSucc D)).trans ((divMulLe _ _).trans hx))
 have hmd':(M:RR)*w^2<=X:=(mulL
  (show (w:RR)^2<=D by exact_mod_cast hD) (castNN M)).trans hmd
 have hzm:((E:RR)-D)*M<=X:=by
  rw[mulC]
  exact (mulL (by linarith:(E:RR)-D<=D) (castNN M)).trans hmd
 unfold typeIIBlockBd
 apply active_real (by linarith) (castNN _) (by positivity) (by positivity)
  (by positivity) (by linarith) (logNN _)
  (by linarith[log_len hx]) (log_bound hq') hzm
 ·exact (show (E:RR)-D<=D by linarith).trans ((leDiv (by positivity)).mpr hD')
 ·exact (leDiv (by positivity)).mpr hmd'
 ·rw[leDiv (by positivity)]
  exact_mod_cast hqx
 ·exact div_le_div₀ (by positivity) hzm (by positivity) (mod_cast hq)

def row (V x:NN) (α:RR) (d:NN):=(moebius d:CC)*
 ∑m∈Icc 1 x with V<d*m∧d*m<=x,(typeIIData V m:CC)*eR (α*((d*m:NN):RR))

lemma block {x X D E q w a:NN} (hx:x<=X) (hD:w^2<=D)
  (hd:D<=E) (he:E<=2*D) (hw:1<=w) (hq:w^2<=q)
  (hqx:q*w^2<=X) (hcop:a.Coprime q):
  ‖∑d∈Ioc D E,row (w^2) x ((a:RR)/q) d‖<=10*(20*(len X:RR))^2*X/w:=by
 rcases lt_or_ge x ((D+1)*(w^2+1)) with h|h
 ·unfold row
  rw[typeII_block_eq_zero h,norm_zero]
  positivity
 ·have hcop':Int.gcd (a:ZZ) (q:ZZ)=1:=by rw[Int.gcd_natCast_natCast];exact hcop
  have hq':1<=q:=leT (by positivity:0<w^2) hq
  have ha:|(a:RR)/q-((a:ZZ):RR)/q|<=0/(q:RR)^2:=by simp
  exact (typeII_block_bound (V:=w^2) (x:=x) hq' (by norm_num) hcop' ha hd).trans
   (active_block hx hD hd he hw hq hqx h)
end MoranCount.Vaughan

-- A001101/VaughanTotal.lean
namespace MoranCount.Vaughan
open Salt.MR Salt.LS Salt.ExpSum ArithmeticFunction

lemma interval_cost (F:NN->CC) {A:NN->NN} (ha:Monotone A) (n:NN)
  (B:RR) (h:∀j,‖∑d∈Ioc (A j) (A (j+1)),F d‖<=B):
  ‖∑d∈Ioc (A 0) (A n),F d‖<=n*B:=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[←sum_Ioc_consecutive F (ha (nNN n)) (ha (leSucc n)),castS,add_mul,oneM]
  exact (normAdd _ _).trans (addLe ih (h n))

lemma type_two {x X q w a:NN} (hx:x<=X) (hw:1<=w) (hwx:w^2<=x)
  (hq:w^2<=q) (hqx:q*w^2<=X) (hcop:a.Coprime q):
  ‖∑d∈Ioc (w^2) x,row (w^2) x ((a:RR)/q) d‖<=16000*(len X:RR)^3*X/w:=by
 let A (j:NN):=min x (w^2*2^j)
 have ha:Monotone A:=fun _ _ h=>min_le_min leR
  (nMulL _ (nPowR (by decide) h))
 have he (j:NN):A (j+1)<=2*A j:=by
  unfold A
  by_cases h:x<=w^2*2^j
  ·rw[min_eq_left h]
   exact (min_le_left _ _).trans (by omega)
  ·rw[min_eq_right (by omega:w^2*2^j<=x)]
   exact (min_le_right _ _).trans (by rw[pow_succ];exact eqLe (by ring))
 have h₀:A 0=w^2:=by simp[A,min_eq_right hwx]
 have h₁:A (4*len X)=x:=by
  apply min_eq_left
  have h:x<=2^(4*len X):=by
   rw[powM]
   exact (hx.trans (pow_above X).le).trans (nPowL (by decide) _)
  exact h.trans (nLeMulL _ (by positivity))
 have h (j:NN):‖∑d∈Ioc (A j) (A (j+1)),row (w^2) x ((a:RR)/q) d‖<=
   10*(20*(len X:RR))^2*X/w:=
  block hx (h₀ ▸ ha (nNN j)) (ha (leSucc _)) (he _) hw hq hqx hcop
 have hh:=interval_cost _ ha (4*len X) _ h
 rw[h₀,h₁] at hh
 exact hh.trans (eqLe (by push_cast;ring))

lemma type_one_real {A K x q W T L J L₁ L₂ L₃:RR} (hA:0<=A) (hk:1<=K)
  (hx:0<=x) (hqx:x<=A) (hq:0<=q) (hqa:q<=A) (hw:0<=W)
  (hwa:W<=A) (ht:0<=T) (hta:T<=A)
  (hl:0<=L) (hlk:L<=K) (hj:0<=J) (hjk:J<=K)
  (h₁:L₁<=K) (h₂:L₂<=K) (h₃:L₃<=K):
  2*L*(30*x*L₁+12*(W+q)*L₃)+J*(30*x*L₂+12*(T+q)*L₃)<=162*A*K^2:=by
 have hk':0<K:=by linarith
 have hb (y P:RR) (hy:0<=y) (hya:y<=A) (hp:P<=K):
   30*x*P+12*(y+q)*L₃<=54*A*K:=by
  have hm:x*P<=A*K:=(mulL hp hx).trans
   (mulR hqx hk'.le)
  have hm':(y+q)*L₃<=(A+A)*K:=(mulL h₃
   (by positivity:0<=y+q)).trans (mulR (addLe hya hqa) hk'.le)
  linarith
 refine leT (addLe (mulL (hb W L₁ hw hwa h₁) (by positivity))
  (mulL (hb T L₂ ht hta h₂) hj)) ?_
 rw[←add_mul]
 exact (mulR (show 2*L+J<=3*K by linarith)
  (by positivity:0<=54*A*K)).trans (eqLe (by ring))

lemma k_bound {X w:NN} (hw:1<=w):(X:RR)/w^2<=(X:RR)/w:=by
 have hp:(1:RR)<=w:=mod_cast hw
 exact div_le_div_of_nonneg_left (by positivity) (by positivity) (lePow hp (by decide))

lemma basic_cost {X x w:NN} (hx:x*w^2<=X) (hw:1<=w):
  x*ln x<=20*(len X:RR)^3*X/w:=by
 have h₁:(x:RR)<=X/(w:RR)^2:=(leDiv (by positivity)).mpr (mod_cast hx)
 have h₂:=log_bound ((nLeMulR _ (by positivity:0<w^2)).trans hx)
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 refine (mulLe (h₁.trans (k_bound hw)) (show ln x<=20*(len X:RR)^3 by
  linarith[lePow hk (by decide:3≠0)]) (logNN _) (by positivity)).trans ?_
 exact eqLe (by ring)

lemma lambda_sum {x X q w a:NN} (hx:x<=X) (hw:1<=w)
  (hww:(w^2*w^2)*w^2<=X) (hq:w^2<=q) (hqx:q*w^2<=X) (hcop:a.Coprime q):
  ‖∑n∈Icc 1 x,(vonMangoldt n:CC)*eR (((a:RR)/q)*n)‖<=
   100000*(len X:RR)^3*X/w:=by
 let W:=w^2
 have hp:1<=W:=by change 0<w^2;positivity
 have hwx:W*W<=X:=(nLeMulR (W*W) hp).trans hww
 have hw':W<=X:=(nLeMulR W hp).trans hwx
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 rcases le_total x W with h|h
 ·refine ((norm_lambda_head_le _ _).trans
   (basic_cost ((nMulR W h).trans hwx) hw)).trans ?_
  gcongr
  norm_num
 have hcop':Int.gcd (a:ZZ) (q:ZZ)=1:=by rw[Int.gcd_natCast_natCast];exact hcop
 have hq':=hp.trans hq
 have ha:|(a:RR)/q-((a:ZZ):RR)/q|<=0/(q:RR)^2:=by simp
 refine (vinogradov_lambda hq' (by norm_num) hcop' ha hp hp h).trans ?_
 have hn:=(nLeMulR q hp).trans hqx
 have hqA:(q:RR)<=X/(w:RR)^2:=(leDiv (by positivity)).mpr (mod_cast hqx)
 have hwA:(W:RR)<=X/(w:RR)^2:=(leDiv (by positivity)).mpr (by
  exact_mod_cast hwx)
 have htA:((W*W:NN):RR)<=X/(w:RR)^2:=(leDiv (by positivity)).mpr (by
  exact_mod_cast hww)
 have hxA:(x:RR)/q<=X/(w:RR)^2:=
  div_le_div₀ (by positivity) (mod_cast hx) (by positivity) (mod_cast hq)
 have h₁:=type_one_real (by positivity) (show (1:RR)<=20*(len X:RR) by linarith)
  (by positivity) hxA (by positivity) hqA (by positivity) hwA (by positivity) htA
  (logNN x) (by linarith[log_bound hx])
  (logNN (W*W)) (by linarith[log_bound hwx])
  (log_double hp hw') (log_double (nMulPos hp hp) hwx) (log_bound hn)
 have h₂:=type_two hx hw h hq hqx hcop
 refine (addLe (addLe (basic_cost hwx hw) h₁) h₂).trans ?_
 have h₃:162*((X:RR)/w^2)*(20*(len X:RR))^2<=64800*(len X:RR)^3*X/w:=by
  refine (mulR (mulL (k_bound (X:=X) hw)
   (by norm_num:(0:RR)<=162)) (sqNN _)).trans ?_
  rw[show 162*((X:RR)/w)*(20*(len X:RR))^2=64800*(len X:RR)^2*X/w by ring]
  exact divR (mulR
   (mulL (powR hk (by decide:2<=3)) (by norm_num))
   (by positivity)) (by positivity)
 refine (addLe (addLe leR h₃) leR).trans ?_
 simp only[divEq]
 linarith[show 0<=(len X:RR)^3*X*(w:RR)⁻¹ by positivity]
end MoranCount.Vaughan

-- A001101/VaughanPrime.lean
namespace MoranCount.Vaughan
open Salt.MR Salt.ExpSum ArithmeticFunction Chebyshev

def lw (n:NN):RR:=if n.Prime then ln n else 0
def invlog (n:NN):=1/ln ((max 2 n:NN):RR)
lemma log_pos (n:NN):0<ln ((max 2 n:NN):RR):=by
 have h:=log_nat_mono (le_max_left 2 n)
 push_cast at h ⊢
 linarith[log2]
lemma invlog_pos (n:NN):0<=invlog n:=(one_div_pos.mpr (log_pos n)).le
lemma invlog_anti:Antitone invlog:=fun n _ h=>
 invLe (log_pos n) (log_nat_mono (max_le_max leR h))
lemma invlog_zero:invlog 0<=2:=by
 rw[invlog,divLe (log_pos _)]
 norm_num
 linarith[log2]

lemma abel {B:RR} (hB:0<=B) (A:NN->CC) {N:NN}
  (hh:∀k≤N,‖∑i∈Ioc 0 k,A i‖≤B):
  ‖∑i∈Ioc 0 N,(invlog i:CC)*A i‖<=2*B:=by
 rw[sum_Ioc_abel _ _ _ (nNN N)]
 refine (normSub _ _).trans ?_
 rw[normM,normR,rNorm,absNN (invlog_pos _)]
 have h:(∑i∈Ico 0 N,
   ‖((invlog (i+1)-invlog i:RR):CC)*∑j∈Ioc 0 i,A j‖)<=
   (invlog 0-invlog N)*B:=by
  have he:invlog 0-invlog N=∑i∈Ico 0 N,-(invlog (i+1)-invlog i):=by
   rw[sum_neg_distrib,sum_Ico_sub _ (nNN N),neg_sub]
  rw[he,sumM]
  apply sumLe
  intro i hi
  rw[normM,normR,rNorm,
   abs_of_nonpos (sub_nonpos.mpr (invlog_anti (leSucc i)))]
  exact mulL (hh i (inIco.mp hi).2.le)
   (neg_nonneg.mpr (sub_nonpos.mpr (invlog_anti (leSucc i))))
 refine (addLe (mulL (hh N leR) (invlog_pos _))
  ((normSum _ _).trans h)).trans ?_
 rw[←add_mul,add_sub_cancel]
 exact mulR invlog_zero hB

lemma prime_powers {f:NN->CC} (hf:∀i,‖f i‖=1) (x:NN):
  ‖∑i∈Ioc 0 x,(lw i:CC)*f i‖<=
   ‖∑i∈Icc 1 x,(vonMangoldt i:CC)*f i‖+(psi x-theta x):=by
 have he:Icc 1 x=Ioc 0 x:=by ext;simp only[inIcc,inIoc];omega
 rw[he,psi_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast,sumF,
  Icc_eq_cons_Ioc (nNN x),sum_cons,sum_cons]
 simp only[ArithmeticFunction.map_zero,Nat.not_prime_zero,if_false,zero_add]
 rw[add_comm _ ((∑_∈Ioc 0 x,_)-_)]
 refine (norm_le_norm_sub_add _ _).trans (addLe ?_ leR)
 rw[←sumSub,←sumSub]
 refine (normSum _ _).trans (sumLe ?_)
 intro i _
 rw[←sub_mul,normM,hf,mul1,←Complex.ofReal_sub,normR,rNorm]
 by_cases hp:i.Prime
 ·simp[lw,hp,vonMangoldt_apply_prime hp]
 ·simp[lw,hp,absNN vmNN]

lemma primes_of_lambda {f:NN->CC} (hf:∀i,‖f i‖=1) {B C:RR}
  (hB:0<=B) (hC:0<=C) (hc:∀x:RR,psi x-theta x<=C*√x)
  {N X:NN} (hx:N<=X)
  (h:∀x≤N,‖∑i∈Icc 1 x,(vonMangoldt i:CC)*f i‖≤B):
  ‖∑p∈rng (N+1) with p.Prime,f p‖<=2*(B+C*√X):=by
 have he:(∑p∈rng (N+1) with p.Prime,f p)=
   ∑i∈Ioc 0 N,(invlog i:CC)*((lw i:CC)*f i):=by
  rw[Nat.range_succ_eq_Icc_zero,sumF,Icc_eq_cons_Ioc (nNN N),sum_cons]
  simp only[Nat.not_prime_zero,if_false,zero_add]
  apply sumEq rfl
  intro i _
  by_cases hi:i.Prime
  ·have hpos:=log_pos i
   rw[max_eq_right hi.two_le] at hpos
   rw[if_pos hi,←mulA,←Complex.ofReal_mul,lw,if_pos hi,invlog,
    max_eq_right hi.two_le,one_div,inv_mul_cancel₀ hpos.ne',cOne,oneM]
  ·simp[lw,hi]
 rw[he]
 apply abel (by positivity)
 intro k hk
 exact (prime_powers hf k).trans (addLe (h k hk) ((hc k).trans
  (mulL (rootLe (mod_cast hk.trans hx)) hC)))

open Harmonic

lemma wave_phase {q:NN} (hq:0<q) (a n:NN):
  wave q a n=eR (((a:RR)/q)*n):=by
 have hp:(q:CC)≠0:=mod_cast hq.ne'
 rw[wave,ζ,←cExpN,←cExpN,eR]
 congr 1
 push_cast
 field_simp

lemma linear_bound:
  ∃C:RR,0<C∧∀X N q w a:NN,N<=X->1<=w->
   (w^2*w^2)*w^2<=X->w^2<=q->q*w^2<=X->a.Coprime q->
   ‖∑p∈rng (N+1) with p.Prime,wave q a p‖<=C*(len X:RR)^3*X/w:=by
 have ⟨K,hK⟩:=psi_sub_theta_le_mul_sqrt
 have hc (x:RR):psi x-theta x<=|K| *√x:=
  (hK x).trans (mulR (le_abs_self _) (rootNN _))
 refine ⟨2*(100000+|K|),by positivity,?_⟩
 intro X N q w a hx hw hw' hq hqx hcop
 have hqp:=(show 0<w^2 by positivity).trans_le hq
 have h (x:NN) (hxn:x<=N):
   ‖∑i∈Icc 1 x,(vonMangoldt i:CC)*wave q a i‖<=100000*(len X:RR)^3*X/w:=by
  simp only[wave_phase hqp]
  exact lambda_sum (hxn.trans hx) hw hw' hq hqx hcop
 refine (primes_of_lambda (wave_norm hqp a) (by positivity) (absN K) hc hx h).trans ?_
 have hk:(1:RR)<=(len X:RR)^3:=pow1 (mod_cast len_pos X)
 have hws:(w:RR)<=√X:=by
  rw[Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast (nLeMulL (w^2) hqp).trans hqx
 have hs:√(X:RR)<=(len X:RR)^3*X/w:=by
  rw[leDiv (by positivity)]
  refine (mulL hws (rootNN _)).trans ?_
  rw[Real.mul_self_sqrt (by positivity)]
  exact le_mul_of_one_le_left (by positivity) hk
 exact (mulL (addLe leR
  (mulL hs (absN K))) (by norm_num:(0:RR)<=2)).trans
   (eqLe (by ring))
end MoranCount.Vaughan

-- A001101/MajorSize.lean
namespace MoranCount.Harmonic

def low (X:NN):=⌊u X⌋₊
def high (X:NN):=len X-low X-1
def mid (X:NN):=Icc (low X) (high X)
def degree (X:NN):=⌈(l X)^6⌉₊
def gain (X:NN):=len X^(10*(degree X+1))

structure Good (X:NN):Prop where
 base:9<=X
 lenmin:200<=len X
 logmin:1000<=l X
 large:1000*(l X)^7<=u X

lemma eventually_good:∀ᶠX in topF,Good X:=by
 have hu:Tends u topF topF:=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp lenR_tendsto)
 have h:=((Real.tendsto_pow_log_div_mul_add_atTop 1 0 7 one_ne_zero).comp hu).const_mul
  (1000*(4:RR)^7)
 rw[mul_zero] at h
 filter_upwards[evGe 9,len_tendsto.eventually_ge_atTop 200,
  (logTop.comp lenR_tendsto).eventually_ge_atTop 1000,
  h.eventually_le_const pos1] with X hx hk hl hh
 refine ⟨hx,hk,hl,?_⟩
 have he:1000*(l X)^7/u X<=1:=by
  refine leT (eqLe ?_) hh
  simp only[Function.comp_def,oneM,add_zero,u,l,Real.log_sqrt (rootNN _),
   Real.log_sqrt (castNN _)]
  ring
 exact (div_le_one (u_pos X)).mp he

variable {X:NN}
lemma Good.umin (g:Good X):2<=u X:=by
 linarith[g.large,pow1 (show 1<=l X by linarith[g.logmin]) (n:=7)]

lemma Good.gap (g:Good X):2*low X+1<=len X:=by
 have h:=g.umin
 have he:(2:RR)*low X+1<=len X:=by
  rw[←u_four]
  have hm:4*u X<=u X^3:=by
   nlinarith[mulR (show (4:RR)<=u X^2 by nlinarith) (u_pos X).le]
  linarith[powR (show 1<=u X by linarith) (show 3<=4 by decide),
   show (low X:RR)<=u X from Nat.floor_le (u_pos _).le]
 exact_mod_cast he

lemma Good.top (g:Good X):high X+1+low X=len X:=by
 have h:=g.gap
 unfold high
 omega

lemma Good.sub (g:Good X):mid X⊆rng (len X):=by
 intro j hj
 exact memR.mpr (by have:=(inIcc.mp hj).2;have:=g.top;omega)

lemma Good.edges (g:Good X):((rng (len X) \ mid X).card:RR)<=2*u X:=by
 rw[card_sdiff_of_subset g.sub,cardR,mid,nCard]
 have he:len X-(high X+1-low X)=2*low X:=by
  have:=g.top;have:=g.gap;omega
 rw[he,castM,nCast]
 exact mulL (Nat.floor_le (u_pos X).le) (by norm_num)

lemma Good.deg (g:Good X):(degree X:RR)+1<=3*(l X)^6:=by
 have h:=Nat.ceil_lt_add_one (show 0<=(l X)^6 by positivity)
 unfold degree
 linarith[pow1 (show 1<=l X by linarith[g.logmin]) (n:=6)]

lemma Good.degree_le (g:Good X):degree X<=len X:=by
 have h:(degree X:RR)<=len X:=by
  have hl:1<=l X:=by linarith[g.logmin]
  have hu:u X<=(len X:RR):=by rw[←u_four];exact lePow (u_ge _) (by decide)
  linarith[g.deg,g.large,powR hl (by decide:6<=7),
   pow1 hl (n:=6)]
 exact_mod_cast h

lemma Good.gain_big (g:Good X):9*len X<=gain X:=by
 have h:=g.lenmin
 exact (nMulR _ (show 9<=len X by omega)).trans
  ((sq (len X)).ge.trans (nPowR (len_pos _) (by omega:2<=10*(degree X+1))))

lemma Good.gain_pos (g:Good X):1<=gain X:=
 leT (show 0<9*len X by have:=len_pos X;positivity) g.gain_big

lemma Good.saving (g:Good X):gain X^8<=2^low X:=by
 have h:((gain X:RR)^8)<=(2:RR)^low X:=by
  have hg:(0:RR)<gain X:=mod_cast g.gain_pos
  rw[←Real.log_le_log_iff (by positivity) (by positivity),gain,castP,
   logP,logP,logP]
  push_cast
  have hp:=Nat.lt_floor_add_one (u X)
  have hl:1<=l X:=by linarith[g.logmin]
  have hh:=mulR g.deg (show 0<=l X by linarith)
  have he:(low X:RR)*log 2>=(low X:RR)/2:=by
   nlinarith[mulL (show 1/2<=ln 2 by linarith[log2])
    (castNN (α:=RR) (low X))]
  have hf:u X<(low X:RR)+1:=hp
  change (8:RR)*(10*((degree X:RR)+1)*l X)<=_
  linarith[g.large,pow1 hl (n:=7)]
 exact_mod_cast h

lemma Good.power_small (g:Good X):
  (gain X^2*gain X^2)*gain X^2<=X:=by
 have hd:10^low X<=X:=Nat.pow_le_of_le_log (by linarith[g.base]:X≠0)
  (by have h:=g.gap;unfold len at h;omega)
 rw[←powA,←powA]
 exact (nPowR g.gain_pos (by decide:2+2+2<=8)).trans
  (g.saving.trans ((nPowL (by decide:2<=10) _).trans hd))

lemma Good.upper_q (g:Good X):(9*grid (high X))*gain X^2<=X:=by
 have h₁:90*gain X^2<=10^low X:=by
  have hb:90<=gain X:=by linarith[g.lenmin,g.gain_big]
  refine (nMulR _ hb).trans ?_
  rw[←pow_succ']
  exact (nPowR g.gain_pos (by decide:2+1<=8)).trans
   (g.saving.trans (nPowL (by decide:2<=10) _))
 apply Nat.le_of_mul_le_mul_left _ (by decide:0<10)
 calc
  _=grid (high X)*(90*gain X^2):=by ring
  _<=grid (high X)*10^low X:=nMulL _ h₁
  _=10^len X:=by rw[grid,←powA,g.top]
  _<=10*X:=mod_cast pow_below (X:=X) (by linarith[g.base])

end MoranCount.Harmonic

-- A001101/MajorBudget.lean
namespace MoranCount.Harmonic
open MoranCount.Decimal

def budget:=81+18*massCeil
lemma budget_pos:0<budget:=by unfold budget;linarith[massCeil_pos]

variable {X d:NN}
lemma Good.price (g:Good X):(mid X).card*loss (high X)<=(len X:RR)^3:=by
 have hc:((mid X).card:RR)<=len X:=by
  exact_mod_cast (cardLe g.sub).trans (cardR _).le
 have hl:0<=loss (high X):=zero_le_one.trans (loss_bound _)
 have hk:(200:RR)<=len X:=mod_cast g.lenmin
 have hh:grid (high X)<=X:=by
  have he:=(nLeMulL (grid (high X)) (by decide:0<9))
  exact he.trans ((nLeMulR _ (by have:=g.gain_pos;positivity:
   0<gain X^2)).trans g.upper_q)
 have hu:loss (high X)<=(len X:RR)^2:=by
  unfold loss
  nlinarith[Vaughan.log_len hh]
 rw[pow_succ']
 exact mulLe hc hu hl (by positivity)

lemma Good.char_bounds (g:Good X) {z:CC} (hz:‖z‖<=400*(l X)^2/(u X)^2):
  ‖z‖<=1∧‖z‖*(rng (len X) \ mid X).card<=800*(l X)^2/u X∧
  800*(l X)^2/u X<=1:=by
 have hu:=u_pos X
 have hl:1<=l X:=by linarith[g.logmin]
 have hc:800*(l X)^2<=u X:=
  (show 800*(l X)^2<=1000*(l X)^7 by gcongr;norm_num;norm_num).trans g.large
 refine ⟨hz.trans ((div_le_one (by positivity)).mpr ?_),?_,(div_le_one hu).mpr hc⟩
 ·nlinarith[g.umin,sqNN (l X)]
 ·exact (mulLe hz g.edges (castNN _) (by positivity)).trans
   (eqLe (by field_simp;ring))

lemma Good.rem (g:Good X) {z:CC} (hz:‖z‖<=400*(l X)^2/(u X)^2):
  remCost (len X) (degree X) z<=1/(len X:RR)^4:=by
 have hu:=u_pos X
 have hk:(0:RR)<len X:=mod_cast len_pos X
 have hl:=g.logmin
 have hh:2*(len X:RR)*‖z‖^2<=320000*(l X)^4:=by
  refine (mulL (powL (normNN _) hz 2)
   (by positivity:0<=2*(len X:RR))).trans ?_
  rw[←u_four]
  exact eqLe (by field_simp;ring)
 have hH:(l X)^6<=degree X:=Nat.le_ceil _
 have he:1000000*(l X)^4<=(l X)^6:=by
  rw[show (l X)^6=(l X)^2*(l X)^4 by ring]
  exact mulR (by nlinarith) (by positivity)
 have hm:1<=l X:=by linarith
 have hd:(l X)^6/2<=(degree X:RR)*ln 2:=by
  have h:=mulL (show 1/2<=ln 2 by linarith[log2])
   (castNN (α:=RR) (degree X))
  linarith
 rw[remCost,divIff (by positivity) (by positivity),oneM,
  ←Real.log_le_log_iff (by positivity) (by positivity),
  Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
  Real.log_exp,logP,logP]
 push_cast
 change ln 2+(2+2*(len X:RR)*‖z‖^2)+4*l X<=_
 linarith[logSub (by norm_num:(0:RR)<2),lePow hm (by decide:4≠0)]

end MoranCount.Harmonic

-- A001101/MinorDFT.lean
namespace MoranCount.Minor
open scoped ComplexConjugate
open Harmonic

lemma blocks {A:Type} [AddCommMonoid A] (p n:NN) (f:NN->A):
  ∑x∈rng (p*n),f x=∑j∈rng n,∑i∈rng p,f (i+j*p):=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[Nat.mul_succ,sumRA,ih,sumSucc _ n]
  simp only[nMulC n p,add_comm (p*n)]

def W (q h:NN):=(ζ q)⁻¹^h
def dft (q:NN) (f:NN->CC) (h:NN):=(∑i∈rng q,f i*W q h^i)/q
def mask (t:CC):=(∑i∈rng 10,t^i)/10
def pol (y:CC) (k:NN) (t:CC):=(∑x∈rng (10^k),y^(S x)*t^x)/10^k
def F (y:CC) (k h:NN):=pol y k (W (10^k) h)

lemma W_norm {q:NN} (hq:0<q) (h:NN):‖W q h‖=1:=by
 simp[W,normP,norm_inv,ζ_norm hq]

lemma conj_W {q:NN} (hq:0<q) (h x:NN):
  conj (W q h^x)=wave q h x:=by
 have he:=mulConj (ζ q)
 rw[normSqEq,ζ_norm hq] at he
 have hc:conj (ζ q)=(ζ q)⁻¹:=by
  apply eq_inv_of_mul_eq_one_left
  rw[mulC,he];simp
 simp[W,wave,hc]

lemma dft_inv {q:NN} (hq:0<q) (f:NN->CC) (x:NN):
  ∑h∈rng q,dft q f h*wave q h x=f (x%q):=by
 have hp:(q:CC)≠0:=mod_cast hq.ne'
 simp only[dft,divMul,sumM,mulA]
 rw[←sum_div,sumC]
 have he (i:NN) (hi:i∈rng q):(∑h∈rng q,f i*(W q h^i*wave q h x))=
   if x%q=i then f i*q else 0:=by
  unfold W
  rw[←mulS,block_orth hq x (memR.mp hi)]
  split<;>ring
 rw[sumEq rfl he,sum_ite_eq_of_mem,mul_div_cancel_right₀ _ hp]
 exact memR.mpr (modLt _ hq)

lemma parseval {q:NN} (hq:0<q) (f:NN->CC) (hf:∀x,‖f x‖=1):
  (∑h∈rng q,‖dft q f h‖^2)=1:=by
 apply Complex.ofReal_injective
 rw[cSum,cOne]
 simp only[←normSqEq,←mulConj]
 have he (h:NN):conj (dft q f h)=(∑i∈rng q,conj (f i)*wave q h i)/q:=by
  simp only[dft,map_div₀,map_sum,map_mul,map_natCast,conj_W hq]
 simp only[he,←mulDiv,mulS]
 rw[←sum_div,sumC]
 have hh (i:NN) (hi:i∈rng q):
   (∑h∈rng q,dft q f h*(conj (f i)*wave q h i))=1:=by
  simp_rw[mul_left_comm _ (conj (f i)),←mulS,dft_inv hq,modEq (memR.mp hi)]
  rw[mulC,mulConj,normSqEq,hf]
  simp
 rw[sumEq rfl hh,sumK,cardR,nsmulEq,mul1]
 exact div_self (mod_cast hq.ne')

lemma mask_parseval {t:CC} (ht:‖t‖=1):
  (∑h∈rng 10,‖mask (t*W 10 h)‖^2)=1:=by
 simpa only[mask,dft,mulP,nCast] using parseval
  (by decide:0<10) (fun i=>t^i) (fun _=>by simp[normP,ht])

lemma pol_succ (y:CC) (k:NN) (t:CC):
  pol y (k+1) t=mask (y*t)*pol y k (t^10):=by
 unfold pol mask
 rw[pow_succ',blocks,sumC,pow_succ',div_mul_div_comm]
 congr 1
 rw[sumM]
 refine sumEq rfl (fun i hi=>?_)
 rw[mulS]
 apply sumEq rfl
 intro j _
 rw[nMulC j 10,decimal_add (memR.mp hi),powA,powA,powM,mulP]
 ring

lemma inverse (y:CC) (k x:NN):
  ∑h∈rng (10^k),F y k h*wave (10^k) h x=y^S (x%10^k):=by
 simpa only[F,pol,dft,castP,nCast] using
  dft_inv (show 0<10^k by positivity) (fun i=>y^S i) x

lemma W_lift (k h i:NN):
  W (10^(k+1)) (h+i*10^k)=W (10^(k+1)) h*W 10 i∧
  W (10^(k+1)) (h+i*10^k)^10=W (10^k) h:=by
 have he {p q a b:NN} (hp:0<p) (hq:0<q) (hab:a*q=b*p):W p a=W q b:=by
  have h:=congrFun (wave_eq hp hq hab) 1
  simpa[W,wave] using congrArg Inv.inv h
 have h₁:W (10^(k+1)) (i*10^k)=W 10 i:=
  he (by positivity) (by decide) (by ring)
 have h₂:W (10^(k+1)) (h*10)=W (10^k) h:=
  he (by positivity) (by positivity) (by ring)
 have h₃:W (10^(k+1)) (h+i*10^k)=W (10^(k+1)) h*W 10 i:=by
  rw[←h₁,W,W,W,powA]
 refine ⟨h₃,?_⟩
 rw[h₃,mulP,←h₂,W,W,W,←powM,powRC ((ζ 10)⁻¹) i 10,
  (primitive (by decide:0<10)).inv.pow_eq_one,one_pow,mul1]

lemma F_lift (y:CC) (k h i:NN):
  F y (k+1) (h+i*10^k)=mask (y*W (10^(k+1)) h*W 10 i)*F y k h:=by
 rw[F,pol_succ,(W_lift k h i).2,(W_lift k h i).1,←mulA,F]
end MoranCount.Minor

-- A001101/MinorGelfond.lean
namespace MoranCount.Minor
open Harmonic

def decay (y:CC):=1-‖y^9-1‖^2/10000

variable {y t:CC}
lemma decay_lb (hy:‖y‖=1):999/1000<=decay y:=by
 have h:‖y^9-1‖<=2:=(normSub _ _).trans (by simp[normP,hy];norm_num)
 unfold decay
 nlinarith[normNN (y^9-1)]
lemma decay_pos (hy:‖y‖=1):0<decay y:=by linarith[decay_lb hy]
lemma decay_ub (y:CC):decay y<=1:=by unfold decay;linarith[sqNN ‖y^9-1‖]

lemma chord_eq (ht:‖t‖=1):‖1+t‖^2+‖t-1‖^2=4:=by
 rw[norm_sub_rev,←normSqEq,←normSqEq,
  Complex.normSq_sub,Complex.normSq_add,Complex.normSq_one,normSqEq,ht]
 ring

lemma mask_contraction (ht:‖t‖=1):‖mask t‖<=1-‖t-1‖^2/40:=by
 have he:(∑i∈rng 2,t^i)=1+t:=by simp[sumSucc]
 have hb:‖∑i∈rng 8,t^(2+i)‖<=8:=by
  exact (normSum _ _).trans (by simp[normP,ht])
 rw[mask,show 10=2+8 from rfl,sumRA,he,norm_div]
 norm_num
 rw[divLe (by norm_num:(0:RR)<10)]
 refine (normAdd _ _).trans ?_
 nlinarith[chord_eq ht,sqNN (‖1+t‖-2)]

lemma mask_one (ht:‖t‖=1):‖mask t‖<=1:=
 (mask_contraction ht).trans (sub_le_self _ (by positivity))

lemma pow_chord (ht:‖t‖=1) (n:NN):‖t^n-1‖<=n*‖t-1‖:=by
 rw[←geom_sum_mul,normM]
 refine mulR ((normSum _ _).trans ?_) (normNN _)
 simp[normP,ht]

lemma mask_pair (hy:‖y‖=1) (ht:‖t‖=1):
  ‖mask (y*t)‖*‖mask (y*t^10)‖<=decay y^2:=by
 let v:=y*t
 let w:=y*t^10
 have hv:‖v‖=1:=by simp[v,hy,ht]
 have hw:‖w‖=1:=by simp[w,hy,normP,ht]
 have he:‖y^9-1‖<=10*‖v-1‖+‖w-1‖:=by
  have hh:w*(y^9-1)=v^10-w:=by unfold v w;ring
  rw[←oneM ‖y^9-1‖,←hw,←normM,hh]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
   (addLe (by simpa using pow_chord hv 10) (norm_sub_rev _ _).le)
 have h (x:CC) (hx:‖x‖=1) (hb:‖y^9-1‖<=11*‖x-1‖):
   ‖mask x‖<=decay y^2:=by
  refine (mask_contraction hx).trans ?_
  unfold decay
  nlinarith[powL (normNN _) hb 2,
   sqNN (‖y^9-1‖^2),sqNN ‖x-1‖]
 rcases le_total ‖v-1‖ ‖w-1‖ with hl|hl
 ·exact (mulLe1 (normNN _) (mask_one hv)).trans (h w hw (by linarith))
 ·exact (mul_le_of_le_one_right (normNN _) (mask_one hw)).trans (h v hv (by linarith))

lemma pol_bound (hy:‖y‖=1) (k:NN) (ht:‖t‖=1):
  ‖pol y k t‖<=decay y^(k-1):=by
 induction k using Nat.twoStepInduction generalizing t with
 |zero=>simp[pol,S]
 |one=>
  rw[pol_succ]
  simpa[pol,S] using mask_one (show ‖y*t‖=1 by simp[hy,ht])
 |more k ih _=>
  rw[pol_succ,pol_succ,normM,normM,←mulA]
  have h:=ih (show ‖(t^10)^10‖=1 by simp[normP,ht])
  have hp:=decay_pos hy
  refine (mulLe (mask_pair hy ht) h (normNN _) (sqNN _)).trans ?_
  rw[←powA]
  exact pow_le_pow_of_le_one hp.le (decay_ub _) (by omega)

lemma minor_decay {X j:NN} (hj:j∈minor X) (hy:‖y‖=1)
  (he:y^9=(root X^j)^9):
  decay y<=1-(l X)^4/(20*len X):=by
 have hh:=Decimal.rho_bound hj
 unfold Decimal.rho at hh
 rw[←he] at hh
 have hp:(0:RR)<len X:=mod_cast len_pos X
 have h₁:‖1+y^9‖<=2:=by
  exact (normAdd _ _).trans (by simp[normP,hy];norm_num)
 have hc:=chord_eq (show ‖y^9‖=1 by simp[normP,hy])
 have h₂:800*(l X)^4/(len X:RR)<=‖y^9-1‖^2:=by
  rw[divEq] at ⊢
  rw[divEq (40*(l X)^4)] at hh
  nlinarith[mulNN (normNN (1+y^9)) (sub_nonneg.mpr h₁)]
 rw[divLe hp] at h₂
 rw[decay,sub_le_sub_iff_left,divIff (by positivity) (by positivity)]
 nlinarith[show 0<=(l X)^4 by positivity]
end MoranCount.Minor

-- A001101/MinorClasses.lean
namespace MoranCount.Minor
open Harmonic

def lifts (Q g a b:NN):=(rng 10).filter (fun j=>(b+j*Q)%g=a%g)

lemma allowed_shift {k g:NN} (hd:g∣10^(k+1)) (hs:g<10^(k+1)):
  ∃t:NN,(t=4∨t=5)∧g∣t*10^k:=by
 have ⟨m,hm⟩:=hd
 have hn:m≠1:=by
  intro h
  rw[h,mul1] at hm
  omega
 have ⟨p,hp,hdp⟩:=Nat.exists_prime_and_dvd hn
 have hpg:p*g∣10^(k+1):=by rw[hm,nMulC p];exact Nat.mul_dvd_mul_left _ hdp
 have hp10:=hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p g) hpg)
 rcases hp.dvd_mul.mp (show p∣2*5 from hp10) with h|h
 ·have he:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
  rw[he,pow_succ',show (10:NN)=2*5 from rfl,mulA] at hpg
  exact ⟨5,Or.inr rfl,Nat.dvd_of_mul_dvd_mul_left (by decide) hpg⟩
 ·have he:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
  rw[he,pow_succ'] at hpg
  refine ⟨4,Or.inl rfl,?_⟩
  have h₂:g∣2*10^k:=Nat.dvd_of_mul_dvd_mul_left (by decide:0<5)
   (by rw[←mulA];exact hpg)
  exact h₂.trans (Nat.mul_dvd_mul_right (by decide:2∣4) _)

lemma lift_card {Q g:NN} (hg:0<g) (hd:g∣10*Q) (a b:NN):
  ((lifts Q g a b).card:RR)*g<=10*(g.gcd Q:RR):=by
 let d:=g.gcd Q
 let r:=g/d
 have hp:0<d:=Nat.gcd_pos_of_pos_left _ hg
 have he:d*r=g:=nMulDiv (gcdL _ _)
 have hr:0<r:=Nat.div_pos (dvdLe hg (gcdL _ _)) hp
 have hr10:r∣10:=by
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw[Nat.mul_left_comm d 10,nMulDiv (gcdR _ _),he]
  exact hd
 have hc:(lifts Q g a b).card<=(rng (10/r)).card:=by
  refine card_le_card_of_injOn (fun i=>i/r) ?_ ?_
  ·intro i hi
   rw[SetLike.mem_coe,memR,nDivLt hr,Nat.div_mul_cancel hr10]
   exact memR.mp (memF.mp hi).1
  ·intro i hi j hj hij
   have hi':b+i*Q≡a [MOD g]:=(memF.mp hi).2
   have hj':b+j*Q≡a [MOD g]:=(memF.mp hj).2
   have hm:i%r=j%r:=(Nat.ModEq.add_left_cancel' b
    (hi'.trans hj'.symm)).cancel_right_div_gcd hg
   change i/r=j/r at hij
   have h:=modDiv i r
   rw[hm,hij,modDiv] at h
   exact h.symm
 rw[cardR] at hc
 have he':(lifts Q g a b).card*g<=10*d:=by
  calc
   _<=10/r*g:=nMulR _ hc
   _=10*d:=by rw[←he,nMulC d,←Nat.mul_assoc,Nat.div_mul_cancel hr10]
 exact_mod_cast he'

lemma lift_empty {Q g a b:NN} (h:b%(g.gcd Q)≠a%(g.gcd Q)):
  lifts Q g a b=∅:=by
 apply eq_empty_iff_forall_notMem.mpr
 intro i hi
 have he:b+i*Q≡a [MOD g]:=(memF.mp hi).2
 have hd:b+i*Q≡a [MOD g.gcd Q]:=he.of_dvd (gcdL _ _)
 apply h
 have h₀:(i*Q)%(g.gcd Q)=0:=Nat.mod_eq_zero_of_dvd
  (dvd_mul_of_dvd_right (gcdR _ _) i)
 simpa only[Nat.ModEq,Nat.add_mod b,h₀,add_zero,Nat.mod_mod] using hd

lemma W_mod {q:NN} (hq:0<q) (i:NN):W q (i%q)=W q i:=by
 simpa[W,wave] using congrArg Inv.inv (wave_mod hq 1 i)

lemma far_lift {Q g a b:NN} (hg:g∣10*Q) {t:NN} (ht:t=4∨t=5) (hd:g∣t*Q)
  (hn:(lifts Q g a b).Nonempty) {z:CC} (hz:‖z‖=1):
  ∃i∈lifts Q g a b,4/5<=‖z*W 10 i-1‖:=by
 have ⟨j,hj⟩:=hn
 let i:=(j+t)%10
 have hi:i∈lifts Q g a b:=by
  refine memF.mpr ⟨memR.mpr (modLt _ (by decide)),?_⟩
  have h₁:i*Q≡(j+t)*Q [MOD g]:=by
   have h₀:i≡j+t [MOD 10]:=Nat.mod_mod _ _
   exact (h₀.mul_right' Q).of_dvd hg
  have h₂:b+i*Q≡b+(j+t)*Q [MOD g]:=h₁.add_left _
  apply Eq.trans (show (b+i*Q)%g=_ from h₂)
  rw[add_mul,←add_assoc,Nat.add_mod _ (t*Q),Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  exact (memF.mp hj).2
 have h₁:8/5<=‖W 10 t-1‖:=by
  have h:=chord (q:=10) (h:=t) (by omega)
  exact leT (by rcases ht with rfl|rfl<;>norm_num) h
 have h₂:8/5<=‖z*W 10 i-z*W 10 j‖:=by
  have he:W 10 i=W 10 j*W 10 t:=by
   rw[show i=(j+t)%10 from rfl,W_mod (by decide),W,W,W,powA]
  rw[he,←mulA,←mul_sub_one,normM,normM,hz,W_norm (by decide),oneM,oneM]
  exact h₁
 have h:=h₂.trans (norm_sub_le_norm_sub_add_norm_sub _ 1 _)
 rw[norm_sub_rev 1] at h
 rcases le_total (4/5) ‖z*W 10 i-1‖ with h'|h'
 ·exact ⟨i,hi,h'⟩
 ·exact ⟨j,hj,by linarith⟩
end MoranCount.Minor

-- A001101/MinorFibre.lean
namespace MoranCount.Minor
open Harmonic

lemma deficit {s:FS NN} {f:NN->RR} (hc:s.card<=10)
  (hf:(∑i∈s,f i^2)<=1) (hs:∃i∈s,f i<=1/4):
  ∑i∈s,f i<=999/1000*√(s.card:RR):=by
 have ⟨i,hi,hh⟩:=hs
 have hp:(0:RR)<s.card:=mod_cast card_pos.mpr ⟨i,hi⟩
 have hr:=Real.sqrt_pos.mpr hp
 have hd:(s.card:RR)<=10:=mod_cast hc
 let b:=√(s.card:RR)
 have hb:b<=16/5:=Real.sqrt_le_iff.mpr (by constructor<;>linarith)
 have h₁:1/25<=(b*f i -1)^2:=by
  have hx:b*f i<=4/5:=(mulL hh hr.le).trans (by linarith)
  nlinarith
 have h₂:=h₁.trans (single_le_sum (s:=s) (f:=fun j=>(b*f j-1)^2)
  (fun _ _=>sqNN _) hi)
 have he (j:NN):(b*f j-1)^2=b^2*f j^2-2*b*f j+1:=by ring
 simp only[he,sumAdd,sumSub,←mulS,sumK,nsmulEq,mul1] at h₂
 have h₃:b^2=s.card:=sqRoot hp.le
 apply (mulIffR (show 0<b from hr)).mp
 change _<=b*(999/1000*b)
 linarith[mulL hf (sqNN b)]

lemma mask_small {z:CC} (hz:‖z‖=1) (hf:4/5<=‖z-1‖):‖mask z‖<=1/4:=by
 have h:‖mask z‖*‖z-1‖<=2/10:=by
  rw[←normM,mask,divMul,geom_sum_mul,norm_div]
  have h₁:=normSub (z^10) 1
  rw[normP,hz,norm_one,one_pow] at h₁
  norm_num
  linarith
 nlinarith[mulL hf (normNN (mask z))]

lemma lift_bound {k g:NN} (hg:0<g) (hd:g∣10^(k+1)) (hs:g<10^(k+1))
  (a b:NN) {z:CC} (hz:‖z‖=1):
  ∑i∈lifts (10^k) g a b,‖mask (z*W 10 i)‖<=
   999/1000*√(10*((g.gcd (10^k)):RR)/g):=by
 let s:=lifts (10^k) g a b
 have hs':s⊆rng 10:=filtSub _ _
 have h₁:(s.card:RR)<=10*((g.gcd (10^k)):RR)/g:=
  (leDiv (by positivity)).mpr (lift_card hg (by rwa[←pow_succ']) a b)
 refine leT ?_ (mulL (rootLe h₁) (by norm_num))
 rcases s.eq_empty_or_nonempty with he|hn
 ·change ∑i∈s,_<=_
  simp[he]
 have h₂:=(sumSubLe hs' (f:=fun i=>‖mask (z*W 10 i)‖^2)
  (fun _ _ _=>sqNN _)).trans (mask_parseval hz).le
 have ⟨t,ht,ht'⟩:=allowed_shift hd hs
 have ⟨i,hi,hf⟩:=far_lift (by rwa[←pow_succ']) ht ht' hn hz
 exact deficit ((cardLe hs').trans (cardR _).le) h₂
  ⟨i,hi,mask_small (by simp[hz,W_norm (by decide:0<10)]) hf⟩

def fibre (y:CC) (k g a:NN):=
 ∑h∈rng (10^k) with h%g=a%g,‖F y k h‖

lemma fibre_nonneg (y:CC) (k g a:NN):0<=fibre y k g a:=by
 unfold fibre;exact sum_nonneg (fun _ _=>normNN _)

lemma fibre_full {y:CC} (hy:‖y‖=1) (k a:NN):
  fibre y k (10^k) a<=decay y^(k-1):=by
 have hq:0<10^k:=by positivity
 have hh:(rng (10^k)).filter (fun h=>h%10^k=a%10^k)={a%10^k}:=by
  ext i
  rw[memF,memR,mem_singleton]
  refine ⟨fun h=>(modEq h.1).symm.trans h.2,?_⟩
  rintro rfl
  exact ⟨modLt _ hq,Nat.mod_mod _ _⟩
 rw[fibre,hh,sum_singleton,F]
 exact pol_bound hy _ (W_norm hq _)

lemma fibre_step {y:CC} (hy:‖y‖=1) {k g:NN}
  (hg:0<g) (hd:g∣10^(k+1)) (hs:g<10^(k+1)) (a:NN):
  fibre y (k+1) g a<=(999/1000*√(10*((g.gcd (10^k)):RR)/g))*
   fibre y k (g.gcd (10^k)) a:=by
 unfold fibre
 rw[sumF,sumF,pow_succ,blocks,sumC,mulS]
 apply sumLe
 intro b _
 let z:=y*W (10^(k+1)) b
 have hz:‖z‖=1:=by simp[z,hy,W_norm (show 0<10^(k+1) by positivity)]
 have he:(∑i∈rng 10,if (b+i*10^k)%g=a%g then ‖F y (k+1) (b+i*10^k)‖ else 0)=
   (∑i∈lifts (10^k) g a b,‖mask (z*W 10 i)‖)*‖F y k b‖:=by
  rw[←sumF,sumM]
  exact sumEq rfl (fun i _=>by rw[F_lift,normM])
 rw[he]
 split_ifs with h
 ·exact mulR (lift_bound hg hd hs a b hz) (normNN _)
 ·rw[lift_empty h,sum_empty,zero_mul,mul_zero]

lemma fibre_sq {y:CC} (hy:‖y‖=1) {k g:NN} (hd:g∣10^k) (a:NN):
  fibre y k g a^2<=(10:RR)^k/g*decay y^(k-1):=by
 have hp:0<10^k:=by positivity
 have hg:=Nat.pos_of_dvd_of_pos hd hp
 have hr:=decay_pos hy
 induction k generalizing g with
 |zero=>
  have h:g=1:=Nat.eq_one_of_dvd_one hd
  rw[h]
  simpa using powL (fibre_nonneg y 0 1 a) (fibre_full hy 0 a) 2
 |succ k ih=>
  rcases (dvdLe hp hd).eq_or_lt with he|hs
  ·subst g
   rw[castP,nCast,div_self (by positivity),oneM]
   refine (powL (fibre_nonneg _ _ _ _) (fibre_full hy _ _) 2).trans ?_
   exact pow_le_of_le_one (by positivity) (pow_le_one₀ hr.le (decay_ub _)) (by decide)
  let d:=g.gcd (10^k)
  have hdp:0<d:=Nat.gcd_pos_of_pos_left _ hg
  have hi:=ih (g:=d) (gcdR _ _) (by positivity) hdp
  refine (powL (fibre_nonneg _ _ _ _) (fibre_step hy hg hd hs a) 2).trans ?_
  rw[mulP,mulP,sqRoot (by positivity)]
  change ((999/1000:RR)^2*(10*(d:RR)/g))*_<=_
  refine (mulL hi (by positivity)).trans ?_
  have hc:(999/1000:RR)^2<=decay y^2:=powL (by norm_num) (decay_lb hy) _
  refine (mulR (mulR hc (by positivity))
   (by positivity)).trans ?_
  rw[show decay y^2*(10*(d:RR)/g)*(10^k/d*decay y^(k-1))=
   10^(k+1)/(g:RR)*decay y^(2+(k-1)) by rw[powA];field_simp;ring]
  exact mulL (pow_le_pow_of_le_one hr.le (decay_ub _) (by omega))
   (by positivity)
end MoranCount.Minor

-- A001101/MinorKernel.lean
namespace MoranCount.Minor
open Harmonic

def K (Q t:NN):=1/((t%Q:NN)+1:RR)+1/((Q:RR)-(t%Q:NN))
def L (q:NN):=1+ln q

lemma L_pos (q:NN):0<L q:=by unfold L;linarith[logNN q]
lemma L_mono:Monotone L:=fun _ _ h=>addLe leR (Salt.MR.log_nat_mono h)
lemma K_pos {Q:NN} (hq:0<Q) (t:NN):0<=K Q t:=by
 have h:((t%Q:NN):RR)<Q:=mod_cast modLt t hq
 unfold K
 exact add_nonneg (by positivity) (by have:=sub_pos.mpr h;positivity)
lemma K_zero {Q:NN} (hq:0<Q):K Q 0<=2:=by
 have h:(1:RR)<=Q:=mod_cast hq
 simp only[K,Nat.zero_mod,cast0,zero_add,div_one,sub_zero]
 linarith[invLe pos1 h]

lemma reciprocal {a:RR} (ha:0<a) {p n:NN} (hp:0<p) (hn:0<n):
  ∑i∈rng n,1/(a+(i:RR)*p)<=1/a+L n/p:=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
 rw[sum_range_succ',cast0,zero_mul,add_zero,add_comm]
 apply addLe leR
 refine leT (b:=∑i∈rng m,(1/(i+1:RR))/p) (sumLe ?_) ?_
 ·intro i _
  rw[div_div,castS]
  exact invLe (by positivity) (leAddL ha.le)
 ·rw[←sum_div]
  exact divR ((harmonic_sum m).trans (L_mono (leSucc _))) (by positivity)

lemma K_class {g Q:NN} (hq:0<Q) (hd:g∣Q) (b:NN):
  ∑j∈rng Q with j%g=b%g,K Q j<=K g b+2*L Q/g:=by
 have hg:=Nat.pos_of_dvd_of_pos hd hq
 obtain ⟨n,rfl⟩:=hd
 have hn:=Nat.pos_of_mul_pos_left hq
 have hr:=modLt b hg
 have hr':((b%g:NN):RR)<g:=mod_cast hr
 rw[sumF,blocks]
 have he (i:NN) (hi:i∈rng n):
  (∑j∈rng g,if (j+i*g)%g=b%g then K (g*n) (j+i*g) else 0)=
   1/(((b%g:NN):RR)+1+(i:RR)*g)+
    1/((g:RR)-(b%g:NN)+((n-1-i:NN):RR)*g):=by
  have hi':=memR.mp hi
  have hlt:b%g+i*g<g*n:=by
   rw[nMulC g n]
   exact (Nat.add_lt_add_right hr _).trans_le (by
    rw[Nat.add_comm,←Nat.succ_mul];exact nMulR _ hi')
  rw[sum_eq_single (b%g)]
  ·rw[Nat.add_mul_mod_self_right,Nat.mod_mod,if_pos rfl,K,modEq hlt,
    castSub (by omega),castSub (by omega)]
   push_cast
   ring
  ·intro j hj hne
   rw[Nat.add_mul_mod_self_right,modEq (memR.mp hj),if_neg hne]
  ·exact fun h=>(h (memR.mpr hr)).elim
 rw[sumEq rfl he,sumAdd,sum_range_reflect (fun i=>
  1/((g:RR)-(b%g:NN)+(i:RR)*g)) n]
 refine (addLe (reciprocal (by positivity) hg hn) (reciprocal (sub_pos.mpr hr') hg hn)).trans ?_
 have h:=divR (L_mono (nLeMulL n hg))
  (castNN (α:=RR) g)
 unfold K
 rw[mulDiv 2]
 linarith

lemma K_points {Q:NN} (hq:0<Q) (a b t:NN):
  ((rng Q).filter (fun i=>(b+a*i)%Q=t)).card<=a.gcd Q:=by
 let g:=a.gcd Q
 let r:=Q/g
 have hg:0<g:=Nat.gcd_pos_of_pos_right _ hq
 have hr:0<r:=Nat.div_pos (dvdLe hq (gcdR _ _)) hg
 have hr':g*r=Q:=nMulDiv (gcdR _ _)
 refine leT (card_le_card_of_injOn (t:=rng g) (fun i=>i/r) ?_ ?_) (cardR g).le
 ·intro i hi
  rw[SetLike.mem_coe,memR,nDivLt hr,hr']
  exact memR.mp (memF.mp hi).1
 ·intro i hi j hj he
  have h:b+a*i≡b+a*j [MOD Q]:=((memF.mp hi).2.trans (memF.mp hj).2.symm)
  have hm:=(Nat.ModEq.add_left_cancel' _ h).cancel_left_div_gcd hq
  rw[Nat.gcd_comm Q a] at hm
  have hh:=modDiv i r
  rw[show i%r=j%r from hm,show i/r=j/r from he,modDiv] at hh
  exact hh.symm

lemma K_affine {Q:NN} (hq:0<Q) (a b:NN):
  ∑i∈rng Q,K Q (b+a*i)<=(a.gcd Q:RR)*K (a.gcd Q) b+2*L Q:=by
 let g:=a.gcd Q
 have hg:0<g:=Nat.gcd_pos_of_pos_right _ hq
 have hd:g∣Q:=gcdR _ _
 let s:=(rng Q).filter (fun t=>t%g=b%g)
 have he (i:NN) (_:i∈rng Q):(b+a*i)%Q∈s:=by
  refine memF.mpr ⟨memR.mpr (modLt _ hq),?_⟩
  rw[Nat.mod_mod_of_dvd _ hd,Nat.add_mod,Nat.mod_eq_zero_of_dvd
   (dvd_mul_of_dvd_left (gcdL a Q) i),add_zero,Nat.mod_mod]
 have hu:=sum_fiberwise_of_maps_to' he (K Q)
 simp only[sumK,nsmulEq,show ∀t,K Q (t%Q)=K Q t by intro t;simp[K]] at hu
 rw[←hu]
 refine (sumLe (fun t _=>mulR
  (show (_:RR)<=(g:RR) by exact_mod_cast K_points hq a b t) (K_pos hq t))).trans ?_
 rw[←mulS]
 refine (mulL (K_class hq hd b) (castNN _)).trans ?_
 change (g:RR)*(K g b+2*L Q/g)<=g*K g b+2*L Q
 rw[mul_add,mul_div_cancel₀ _ (show (g:RR)≠0 by positivity)]
end MoranCount.Minor

-- A001101/MinorWeighted.lean
namespace MoranCount.Minor

lemma divisor_count (k:NN):((10^k:NN).divisors.card:RR)=((k:RR)+1)^2:=by
 have hh:=Nat.Coprime.card_divisors_mul
  ((show Nat.Coprime 2 5 by decide).pow k k)
 rw[←mulP,Nat.divisors_prime_pow (by decide:Nat.Prime 2),Nat.divisors_prime_pow (by decide:Nat.Prime 5),
  card_map,card_map,cardR] at hh
 have he:(10^k:NN).divisors.card=(k+1)*(k+1):=hh
 rw[he,sq]
 push_cast
 rfl

def slope (Q h b:NN):=h+(Q-b)
def peak (r g h b:NN):=if b%g=h%g then g*K g (h*r) else 0

lemma peak_nn {g:NN} (hg:0<g) (r h b:NN):0<=peak r g h b:=by
 unfold peak
 split
 ·exact mulNN (castNN _) (K_pos hg _)
 ·exact leR

lemma K_majorant {Q b:NN} (hb:b∈rng Q) (h r:NN):
  ∑i∈rng Q,K Q (h*r+slope Q h b*i)<=
   (∑g∈Q.divisors,peak r g h b)+2*L Q:=by
 have h₁:=memR.mp hb
 have hq:0<Q:=by omega
 let g:=(slope Q h b).gcd Q
 have hd:g∣Q:=gcdR _ _
 have hm:b%g=h%g:=by
  have he:b+slope Q h b=h+Q:=by unfold slope;omega
  have ha:=Nat.mod_eq_zero_of_dvd (gcdL (slope Q h b) Q)
  have hh:=congrArg (fun n=>n%g) he
  change (b+slope Q h b)%g=(h+Q)%g at hh
  rw[Nat.add_mod b,Nat.add_mod h Q,Nat.mod_eq_zero_of_dvd hd,
   show slope Q h b%g=0 from ha,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at hh
  exact hh
 refine (K_affine hq _ _).trans (addLe ?_ leR)
 have hh:=single_le_sum (s:=Q.divisors) (f:=fun e=>peak r e h b)
  (fun e he=>peak_nn (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hq) _ _ _)
  (Nat.mem_divisors.mpr ⟨hd,hq.ne'⟩)
 rwa[peak,if_pos hm] at hh

lemma peak_identity {g:NN} (hg:0<g) (k r:NN) (y:CC):
  (∑h∈rng (10^k),∑b∈rng (10^k),‖F y k h‖*‖F y k b‖*peak r g h b)=
   ∑t∈rng g,fibre y k g t^2*((g:RR)*K g (t*r)):=by
 have hm:∀h∈rng (10^k),h%g∈rng g:=
  fun _ _=>memR.mpr (modLt _ hg)
 rw[←sum_fiberwise_of_maps_to hm]
 apply sumEq rfl
 intro t ht
 rw[sq,fibre,modEq (memR.mp ht),sumM,sumM]
 refine sumEq rfl (fun h hh=>?_)
 rw[mulS,sumM]
 have he:=(memF.mp hh).2
 have hk:K g (h*r)=K g (t*r):=by
  unfold K
  rw[Nat.mul_mod h r,he,Nat.mul_mod t r,modEq (memR.mp ht)]
 rw[sumF]
 apply sumEq rfl
 intro b _
 rw[peak,he,hk]
 split<;>simp

lemma peak_bound {y:CC} (hy:‖y‖=1) {k g r:NN} (hd:g∣10^k) (hr:0<r):
  (∑h∈rng (10^k),∑b∈rng (10^k),‖F y k h‖*‖F y k b‖*peak r g h b)<=
   (10:RR)^k*decay y^(k-1)*(2*r+2*L (10^k)):=by
 have hg:=Nat.pos_of_dvd_of_pos hd (by positivity)
 have hgp:(0:RR)<g:=mod_cast hg
 have hh:=decay_pos hy
 have hn:(∑t∈rng g,K g (t*r))<=2*r+2*L (10^k):=by
  have hk:=K_affine hg r 0
  simp only[zero_add,mulC r] at hk
  refine hk.trans (addLe ?_ (mulL
   (L_mono (dvdLe (by positivity) hd)) (by norm_num)))
  rw[mulC (2:RR)]
  have h₁:=Nat.gcd_pos_of_pos_right r hg
  exact mulLe (mod_cast dvdLe hr (gcdL r g))
   (K_zero h₁) (K_pos h₁ _) (by positivity)
 rw[peak_identity hg]
 refine leT ?_ (mulL hn (by positivity))
 rw[mulS]
 apply sumLe
 intro t _
 exact (mulR (fibre_sq hy hd t)
  (mulNN hgp.le (K_pos hg _))).trans (eqLe (by field_simp))

def weight (k r:NN):=((k:RR)+1)^2*(2*r+2*L (10^k))+2*L (10^k)

lemma kernel_bound {y:CC} (hy:‖y‖=1) (k:NN) {r:NN} (hr:0<r):
  (∑h∈rng (10^k),∑b∈rng (10^k),‖F y k h‖*‖F y k b‖*
   ∑i∈rng (10^k),K (10^k) (h*r+slope (10^k) h b*i))<=
   (10:RR)^k*decay y^(k-1)*weight k r:=by
 let Q:=10^k
 let T:=(10:RR)^k*decay y^(k-1)
 have h₀:fibre y k 1 0=∑h∈rng Q,‖F y k h‖:=by simp[fibre,Q,Nat.mod_one]
 have h₁:(∑h∈rng Q,‖F y k h‖)^2<=T:=by
  rw[←h₀]
  simpa only[cast1,div_one] using fibre_sq hy (one_dvd (10^k)) 0
 refine (sumLe (fun h _=>sumLe (fun b hb=>
  mulL (K_majorant hb h r) (by positivity)))).trans ?_
 simp only[mul_add,sumAdd]
 rw[weight,mul_add]
 refine addLe ?_ ?_
 ·simp only[mulS]
  conv_lhs=>arg 2;ext h;rw[sumC]
  rw[sumC]
  refine (sumCard _ _ _ (fun g hg=>
   peak_bound hy (Nat.mem_divisors.mp hg).1 hr)).trans ?_
  rw[nsmulEq,divisor_count]
  exact eqLe (by ring)
 ·have hl:=L_pos Q
  refine leT ?_ (mulR h₁ (by positivity:0<=2*L Q))
  exact eqLe (by simp only[sq,mulS,sumM,Q];rw[sumC])
end MoranCount.Minor

-- A001101/MinorCorrelation.lean
namespace MoranCount.Minor
open scoped ComplexConjugate
open Harmonic

lemma geom {q M:NN} (hq:0<q) (hm:M<=q) (t:NN):
  ‖∑m∈rng M,wave q t m‖<=q*K q t:=by
 have hp:(0:RR)<q:=mod_cast hq
 have hs:((t%q:NN):RR)<q:=mod_cast modLt t hq
 by_cases h:t%q=0
 ·refine ((normSum _ _).trans ?_)
  simp only[wave_norm hq,sumK,cardR,nsmulEq,mul1]
  have h₁:1<=K q t:=by
   simp only[K,h,cast0,zero_add,div_one,sub_zero]
   exact le_add_of_nonneg_right (by positivity)
  exact (show (M:RR)<=q by exact_mod_cast hm).trans (leMul1 hp.le h₁)
 have h₀:(1:RR)<=(t%q:NN):=mod_cast nePos h
 have hc:=chord (modLt t hq)
 have he:‖(ζ q)⁻¹^(t%q)-1‖=‖ζ q^t -1‖:=by
  change ‖W q (t%q)-1‖=_
  have hu:=conj_W hq t 1
  rw[pow_one,wave,pow_one] at hu
  rw[W_mod hq,←hu,←normConj (W q t-1),map_sub,map_one]
 rw[he] at hc
 let S:=‖∑m∈rng M,wave q t m‖
 have hd:S*‖ζ q^t -1‖<=2:=by
  unfold S wave
  rw[←normM,geom_sum_mul]
  exact (normSub _ _).trans (by simp[normP,ζ_norm hq];norm_num)
 have hS:0<=S:=normNN _
 have hh:=(mulL hc hS).trans hd
 rw[←mulDiv,←mulDiv,divLe hp] at hh
 change S<=_
 rw[K,mul_add,←mulDiv,←mulDiv,mul1]
 have hx:=sub_pos.mpr hs
 rcases le_total ((t%q:NN):RR) ((q:RR)-(t%q:NN)) with hl|hl
 ·rw[min_eq_left hl] at hh
  refine leT ?_ (le_add_of_nonneg_right (by positivity))
  rw[leDiv (by positivity)]
  nlinarith
 ·rw[min_eq_right hl] at hh
  refine leT ?_ (leAddL (by positivity))
  rw[leDiv hx]
  nlinarith

lemma periodic_sum {q:NN} (hq:0<q) (f:NN->RR) (hf:∀n,0<=f n) (N:NN):
  (∑n∈rng N,f (n%q))<=((N:RR)/q+1)*∑i∈rng q,f i:=by
 have hle:N<=q*(N/q+1):=by
  rw[mul_add,mul1];have:=modLt N hq;have:=divMod N q;omega
 refine (sumSubLe (range_mono hle) (fun _ _ _=>hf _)).trans ?_
 rw[blocks]
 have he (j:NN):(∑i∈rng q,f ((i+j*q)%q))=∑i∈rng q,f i:=by
  exact sumEq rfl (fun i hi=>by rw[Nat.add_mul_mod_self_right,modEq (memR.mp hi)])
 simp only[he,sumK,cardR,nsmulEq,castS]
 apply mulR _ (sum_nonneg (fun i _=>hf i))
 exact addLe (by rw[leDiv (by positivity)];exact_mod_cast divMulLe N q) leR

lemma wave_pair {q b:NN} (hb:b∈rng q) (h n m r:NN):
  wave q h (m*(n+r))*conj (wave q b (m*n))=
   wave q (h*r+slope q h b*n) m:=by
 have hq:0<q:=by have:=memR.mp hb;omega
 have hw:conj (wave q b (m*n))=wave q (q-b) (m*n):=by
  have hz:W q b=ζ q^(q-b):=by
   rw[W,inv_pow]
   apply inv_eq_of_mul_eq_one_right
   rw[←powA,Nat.add_sub_of_le (memR.mp hb).le,(primitive hq).pow_eq_one]
  rw[←conj_W hq b,starRingEnd_self_apply,hz,wave]
 rw[hw,wave,wave,wave,←powM,←powM,←powM,←powA]
 unfold slope
 congr 1
 ring

def tr (y:CC) (k x:NN):=y^S (x%10^k)
def corr (y:CC) (k r n M:NN):=
 ∑m∈rng M,tr y k (m*(n+r))*conj (tr y k (m*n))
def majorant (y:CC) (k r i:NN):=
 ∑h∈rng (10^k),∑b∈rng (10^k),‖F y k h‖*‖F y k b‖*
  K (10^k) (h*r+slope (10^k) h b*i)

lemma corr_bound (y:CC) (k r n:NN) {M:NN} (hm:M<=10^k):
  ‖corr y k r n M‖<=(10:RR)^k*majorant y k r n:=by
 let Q:=10^k
 have hq:0<Q:=by positivity
 have he:corr y k r n M=∑h∈rng Q,∑b∈rng Q,
   (F y k h*conj (F y k b))*∑m∈rng M,wave Q (h*r+slope Q h b*n) m:=by
  unfold corr tr
  simp only[←inverse,map_sum,map_mul,sumM,mulS,Q]
  conv_lhs=>arg 2;ext m;rw[sumC]
  rw[sumC]
  apply sumEq rfl
  intro h _
  rw[sumC]
  refine sumEq rfl (fun b hb=>sumEq rfl (fun m _=>?_))
  rw[←wave_pair hb]
  ring
 rw[he,majorant,mulS]
 apply (normSum _ _).trans
 apply sumLe
 intro h _
 rw[mulS]
 refine (normSum _ _).trans (sumLe ?_)
 intro b _
 rw[normM,normM,normConj]
 refine (mulL (geom hq hm _) (by positivity)).trans ?_
 exact eqLe (by unfold Q;push_cast;ring)

lemma corr_mod (y:CC) (k r n M:NN):corr y k r n M=corr y k r (n%10^k) M:=by
 apply sumEq rfl
 intro m _
 unfold tr
 rw[Nat.mul_mod m (n+r),Nat.add_mod n r,Nat.mul_mod m n]
 simp only[Nat.mul_mod m (n%10^k+r),Nat.add_mod (n%10^k) r,Nat.mod_mod,
  Nat.mul_mod m (n%10^k)]

lemma corr_sum {y:CC} (hy:‖y‖=1) (k N:NN) {r:NN} (hr:0<r)
  (M:NN->NN) (hm:∀n,M n<=10^k):
  ∑n∈rng N,‖corr y k r n (M n)‖<=
   (N+10^k:RR)*((10:RR)^k*decay y^(k-1)*weight k r):=by
 have hq:0<10^k:=by positivity
 have hh (i:NN):0<=majorant y k r i:=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>mulNN (by positivity) (K_pos hq _)))
 have ha (n:NN) (_:n∈rng N):
   ‖corr y k r n (M n)‖<=(10:RR)^k*majorant y k r (n%10^k):=by
  rw[corr_mod];exact corr_bound _ _ _ _ (hm n)
 refine (sumLe ha).trans ?_
 rw[←mulS]
 refine (mulL (periodic_sum hq _ hh N) (by positivity)).trans ?_
 rw[←mulA,castP,nCast,show (10:RR)^k*(N/10^k+1)=N+10^k by
  rw[mul_add,mul_div_cancel₀ _ (by positivity),mul1]]
 apply mulL _ (by positivity)
 unfold majorant
 rw[sumC]
 conv_lhs=>arg 2;ext h;rw[sumC]
 simp only[←mulS]
 exact kernel_bound hy k hr
end MoranCount.Minor

-- A001101/MinorCarry.lean
namespace MoranCount.Minor
open scoped ComplexConjugate

lemma append_sum {k a:NN} (ha:a<10^k) (b:NN):
  S (a+10^k*b)=S a+S b:=by
 induction k generalizing a with
 |zero=>
  have h:a=0:=by simpa using ha
  simp[h,S]
 |succ k ih=>
  rw[pow_succ'] at ha ⊢
  have h:=ih (Nat.div_lt_of_lt_mul ha)
  have he:S a=a%10+S (a/10):=by
   simpa only[modDiv] using decimal_add (modLt a (by decide:0<10)) (a/10)
  rw[show a+10*10^k*b=a%10+10*(a/10+10^k*b) by
   rw[mul_add,←add_assoc,modDiv,mulA]]
  rw[decimal_add (modLt _ (by decide)),h,he,add_assoc]

lemma split_sum (k x:NN):S x=S (x%10^k)+S (x/10^k):=by
 simpa only[modDiv] using
  append_sum (k:=k) (modLt x (show 0<10^k by positivity)) (x/10^k)

lemma carry_point {y:CC} (hy:‖y‖=1) (k:NN) {x z:NN} (hx:x<=z):
  ‖y^S z*conj (y^S x)-tr y k z*conj (tr y k x)‖<=
   2*(((z/10^k:NN):RR)-(x/10^k:NN)):=by
 rcases (show x/10^k<=z/10^k from nDivR hx).eq_or_lt with h|h
 ·rw[split_sum k z,split_sum k x,h,powA,powA,map_mul]
  have he:=mulConj (y^S (z/10^k))
  rw[normSqEq,normP,hy,one_pow,one_pow,cOne] at he
  rw[mul_mul_mul_comm,he,mul1,tr,tr,sub_self,norm_zero,sub_self,mul_zero]
 ·refine (normSub _ _).trans ?_
  simp only[tr,normM,normConj,normP,hy,one_pow,mul1]
  have h₁:((x/10^k:NN):RR)+1<=(z/10^k:NN):=mod_cast h
  linarith

def raw (y:CC) (r n M:NN):=
 ∑m∈rng M,y^S (m*(n+r))*conj (y^S (m*n))

lemma telescoping (f:NN->RR) (hf:Monotone f) (hn:∀n,0<=f n) (N r:NN):
  ∑n∈rng N,(f (n+r)-f n)<=r*f (N+r):=by
 have hh:(∑n∈rng r,f n)+∑n∈rng N,f (n+r)=
   (∑n∈rng N,f n)+∑n∈rng r,f (N+n):=by
  rw[←sumRA f N r,add_comm N r,sumRA]
  simp only[add_comm r]
 have h:=sumCard (rng r) (fun n=>f (N+n)) (f (N+r))
  (fun n hn=>hf (Nat.add_le_add_left (memR.mp hn).le N))
 rw[nsmulEq,cardR] at h
 rw[sumSub]
 linarith[sum_nonneg (s:=rng r) (fun n _=>hn n)]

lemma carries {y:CC} (hy:‖y‖=1) (k N M r:NN) (B:NN->NN) (hb:∀n,B n<=M):
  ∑n∈rng N,‖raw y r n (B n)-corr y k r n (B n)‖<=
   M*(2*(r*((M:RR)*(N+r)/10^k))):=by
 let f:=fun m n:NN=>((m*n/10^k:NN):RR)
 have hf (m:NN):Monotone (f m):=
  fun _ _ h=>by unfold f;exact_mod_cast nDivR (nMulL m h)
 have hh (n:NN) (_:n∈rng N):
   ‖raw y r n (B n)-corr y k r n (B n)‖<=
    ∑m∈rng M,2*(f m (n+r)-f m n):=by
  rw[raw,corr,←sumSub]
  refine (normSum _ _).trans ((sumLe (fun m _=>carry_point hy k
   (nMulL m (nLeAdd n r)))).trans ?_)
  exact sumSubLe (range_mono (hb n)) (fun m _ _=>
   mulNN (by norm_num) (sub_nonneg.mpr (hf m (nLeAdd _ _))))
 refine (sumLe hh).trans ?_
 rw[sumC]
 refine (sumCard _ _ (2*((r:RR)*((M:RR)*(N+r)/10^k))) ?_).trans
  (by rw[nsmulEq,cardR])
 intro m hm
 rw[←mulS]
 have h:f m (N+r)<=(M:RR)*(N+r)/10^k:=by
  rw[leDiv (by positivity)]
  unfold f
  exact_mod_cast (divMulLe _ _).trans
   (nMulR (N+r) (memR.mp hm).le)
 exact mulL ((telescoping (f m) (hf m) (fun _=>castNN _) N r).trans
  (mulL h (by positivity))) (by norm_num)

lemma raw_bound {y:CC} (hy:‖y‖=1) {k r M:NN} (hm:M<=10^k) (N:NN)
  (hr:0<r) (B:NN->NN) (hb:∀n,B n<=M):
  ∑n∈rng N,‖raw y r n (B n)‖<=
   M*(2*(r*((M:RR)*(N+r)/10^k)))+
   (N+10^k:RR)*((10:RR)^k*decay y^(k-1)*weight k r):=by
 refine (sumLe (fun n _=>norm_le_norm_sub_add _ (corr y k r n (B n)))).trans ?_
 rw[sumAdd]
 exact addLe (carries hy k N M r B hb) (corr_sum hy k N hr B (fun n=>(hb n).trans hm))
end MoranCount.Minor

-- A001101/MinorShift.lean
namespace MoranCount.Minor
open scoped ComplexConjugate

def shift (f:NN->NN->CC) (m n s:NN):=if s<=n then f m (n-s) else 0

lemma shift_sum {N R:NN} (f:NN->NN->CC) (hf:∀m n,N<=n->f m n=0) (m:NN):
  ∑n∈rng (N+R),∑s∈rng R,shift f m n s=
   (R:CC)*∑n∈rng N,f m n:=by
 rw[sumC]
 have h (s:NN) (hs:s∈rng R):
   ∑n∈rng (N+R),shift f m n s=∑n∈rng N,f m n:=by
  have h₀:=memR.mp hs
  have h₁:s+(N+R-s)=N+R:=by omega
  conv_lhs=>rw[←h₁,sumRA]
  rw[sum_eq_zero (s:=rng s) (f:=fun n=>shift f m n s)
   (fun n hn=>if_neg (not_le.mpr (memR.mp hn))),zero_add]
  simp only[shift,nLeAdd,if_true,Nat.add_sub_cancel_left]
  exact (sum_subset (range_mono (by omega:N<=N+R-s))
   (fun n _ hn=>hf m n (not_lt.mp (mt memR.mpr hn)))).symm
 rw[sumEq rfl h,sumK,cardR,nsmulEq]

def pair (M U:NN) (f:NN->NN->CC) (r:NN):=
 ∑n∈rng U,‖∑m∈rng M,f m (n+r)*conj (f m n)‖

def shiftedPair (M U:NN) (f:NN->NN->CC) (s t:NN):=
 ∑n∈rng U,‖∑m∈rng M,shift f m n s*conj (shift f m n t)‖

lemma pair_symm (M U:NN) (f:NN->NN->CC) (s t:NN):
  shiftedPair M U f s t=shiftedPair M U f t s:=by
 refine sumEq rfl (fun n _=>?_)
 conv_lhs=>rw[←normConj]
 simp only[map_sum,map_mul,starRingEnd_self_apply]
 exact congrArg norm (sumEq rfl (fun _ _=>mulC _ _))

lemma pair_ble {M U s t:NN} (f:NN->NN->CC) (hs:s<=t) (ht:t<=U):
  shiftedPair M U f s t<=pair M U f (t-s):=by
 rw[shiftedPair]
 conv_lhs=>rw[←Nat.add_sub_of_le ht,sumRA]
 have hz (n:NN) (hn:n∈rng t):
   ‖∑m∈rng M,shift f m n s*conj (shift f m n t)‖=0:=by
  simp[shift,not_le.mpr (memR.mp hn)]
 rw[sum_eq_zero hz,zero_add]
 refine leT ?_ (sumSubLe (range_mono (Nat.sub_le U t))
  (f:=fun n=>‖∑m∈rng M,f m (n+(t-s))*conj (f m n)‖) (fun _ _ _=>normNN _))
 apply sumLe
 intro n _
 simp only[shift,if_pos (hs.trans (nLeAdd t n)),if_pos (nLeAdd t n),
  Nat.add_sub_cancel_left,show t+n-s=n+(t-s) by omega,le_refl]

lemma shift_energy (M U R:NN) (f:NN->NN->CC):
  ∑m∈rng M,∑n∈rng U,‖∑s∈rng R,shift f m n s‖^2<=
   ∑s∈rng R,∑t∈rng R,shiftedPair M U f s t:=by
 rw[sumC]
 unfold shiftedPair
 conv_rhs=>
  arg 2;ext s;rw[sumC]
 rw[sumC (s:=rng R) (t:=rng U)]
 apply sumLe
 intro n _
 let z:=fun m s=>shift f m n s
 have he (m:NN):‖∑s∈rng R,z m s‖^2=
   ∑s∈rng R,∑t∈rng R,(z m s*conj (z m t)).re:=by
  rw[←normSqEq]
  have h:=congrArg Complex.re (mulConj (∑s∈rng R,z m s))
  rw[Complex.ofReal_re] at h
  conv_rhs=>rw[sumC]
  simpa only[map_sum,sumM,mulS,Complex.re_sum] using h.symm
 simp_rw[show ∀m,‖∑s∈rng R,shift f m n s‖^2=_ from he]
 rw[sumC]
 apply sumLe
 intro s _
 rw[sumC]
 exact sumLe (fun t _=>by rw[←Complex.re_sum];exact Complex.re_le_norm _)

lemma cs (N:NN) (f:NN->CC):‖∑n∈rng N,f n‖^2<=N*∑n∈rng N,‖f n‖^2:=by
 refine (powL (normNN _) (normSum _ _) 2).trans ?_
 simpa only[cardR] using (sq_sum_le_card_mul_sum_sq (s:=rng N) (f:=fun n=>‖f n‖))

lemma shifted_cs {M N R:NN} (A:NN->CC) (f:NN->NN->CC) {T:RR}
  (ha:∀m∈rng M,‖A m‖<=T) (hf:∀m n,N<=n->f m n=0):
  ((R:RR)*‖∑m∈rng M,A m*∑n∈rng N,f m n‖)^2<=
   M*(T^2*(((N+R:NN):RR)*(∑s∈rng R,∑t∈rng R,shiftedPair M (N+R) f s t))):=by
 have he:(R:CC)*(∑m∈rng M,A m*∑n∈rng N,f m n)=
   ∑m∈rng M,A m*∑n∈rng (N+R),∑s∈rng R,shift f m n s:=by
  rw[mulS]
  exact sumEq rfl fun m _=>by rw[shift_sum f hf,mul_left_comm]
 rw[←normNat R,←normM,he]
 refine (cs _ _).trans (mulL ?_ (castNN _))
 refine leT ?_ (mulL (mulL
  (shift_energy M (N+R) R f) (castNN _)) (sqNN T))
 rw[mulS,mulS]
 apply sumLe
 intro m hm
 rw[normM,mulP]
 exact mulLe (powL (normNN _) (ha m hm) _) (cs _ _) (by positivity)
  (sqNN _)

lemma differencing {M N R:NN} (A:NN->CC) (f:NN->NN->CC) {T E D:RR}
  (ha:∀m∈rng M,‖A m‖<=T) (hf:∀m n,N<=n->f m n=0)
  (h₀:pair M (N+R) f 0<=D) (hE:0<=E)
  (hr:∀r,0<r->r<=R->pair M (N+R) f r<=E):
  ((R:RR)*‖∑m∈rng M,A m*∑n∈rng N,f m n‖)^2<=
   M*(T^2*(((N+R:NN):RR)*(R*(D+R*E)))):=by
 refine (shifted_cs (R:=R) A f ha hf).trans (mulL
  (mulL (mulL ?_ (castNN _))
   (sqNN _)) (castNN _))
 refine (sumCard _ _ (D+R*E) ?_).trans (by rw[nsmulEq,cardR])
 intro s hs
 have hs':=memR.mp hs
 refine leT (b:=∑t∈rng R,((if s=t then D else 0)+E)) (sumLe ?_) ?_
 ·intro t ht
  have ht':=memR.mp ht
  rcases lt_trichotomy s t with h|rfl|h
  ·rw[if_neg h.ne,zero_add]
   exact (pair_ble f h.le (by omega)).trans (hr _ (by omega) (by omega))
  ·rw[if_pos rfl]
   have h:=pair_ble (M:=M) (U:=N+R) f (le_refl s) (by omega)
   rw[Nat.sub_self] at h
   exact (h.trans h₀).trans (le_add_of_nonneg_right hE)
  ·rw[if_neg h.ne',zero_add,pair_symm]
   exact (pair_ble f h.le (by omega)).trans (hr _ (by omega) (by omega))
 ·rw[sumAdd,sum_ite_eq_of_mem _ s _ hs,sumK,cardR,nsmulEq]
end MoranCount.Minor

-- A001101/MinorBilinear.lean
namespace MoranCount.Minor
open scoped ComplexConjugate

def data (B:NN->CC) (y:CC) (x N m n:NN):=
 if n<N∧m*n<=x then B n*y^S (m*n) else 0

def bill (A B:NN->CC) (y:CC) (x M N:NN):=
 ∑m∈rng M,A m*∑n∈rng N,data B y x N m n

variable {M N R x k:NN} {A B:NN->CC} {y:CC} {T:RR}

lemma diagonal (hy:‖y‖=1) (ht:0<=T) (hb:∀n∈rng N,‖B n‖<=T):
  pair M (N+R) (data B y x N) 0<=((N+R:NN):RR)*(M*T^2):=by
 have hh (m n:NN):‖data B y x N m n‖<=T:=by
  rw[data]
  split
  ·next h=>rw[normM,normP,hy,one_pow,mul1];exact hb _ (memR.mpr h.1)
  ·rwa[norm_zero]
 refine (sumCard _ _ (M*T^2) ?_).trans (by rw[nsmulEq,cardR])
 intro n _
 refine (normSum _ _).trans ((sumCard _ _ (T^2) ?_).trans (by rw[nsmulEq,cardR]))
 intro m _
 rw[Nat.add_zero,normM,normConj,←sq]
 exact powL (normNN _) (hh m n) _

lemma offdiagonal (ht:0<=T) (hb:∀n∈rng N,‖B n‖<=T) {r:NN} (hr:0<r)
  (x M U:NN):
  pair M U (data B y x N) r<=
   T^2*∑n∈rng U,‖raw y r n (min M (x/(n+r)+1))‖:=by
 rw[pair,mulS]
 apply sumLe
 intro n _
 by_cases h:n+r<N
 ·have he:(∑m∈rng M,data B y x N m (n+r)*conj (data B y x N m n))=
    (B (n+r)*conj (B n))*raw y r n (min M (x/(n+r)+1)):=by
   have hf:rng (min M (x/(n+r)+1))=
     (rng M).filter (fun m=>m*(n+r)<=x):=by
    ext m
    simp only[memF,memR,lt_min_iff,Nat.lt_succ_iff,
     nLeDiv (by omega:0<n+r)]
   rw[raw,hf,sumF,mulS]
   apply sumEq rfl
   intro m _
   by_cases hh:m*(n+r)<=x
   ·have hh':=(nMulL m (nLeAdd n r)).trans hh
    simp only[data,if_pos (And.intro h hh),if_pos (And.intro (by omega:n<N) hh'),
     map_mul,if_pos hh]
    ring
   ·simp[data,hh]
  rw[he,normM,normM,normConj]
  apply mulR _ (normNN _)
  rw[sq]
  exact mulLe (hb _ (memR.mpr h)) (hb _ (memR.mpr (by omega)))
   (normNN _) ht
 ·simp only[data,h,false_and,if_false,zero_mul,sum_const_zero,norm_zero]
  positivity

lemma weight_bound (hr:120<=R) (hk:k+1<=R) {r:NN} (hs:r<=R):
  weight k r<=(R:RR)^5:=by
 have h₁:(120:RR)<=R:=mod_cast hr
 have h₂:(k:RR)+1<=R:=mod_cast hk
 have h₃:(r:RR)<=R:=mod_cast hs
 have h₄:L (10^k)<=10*(R:RR):=by
  rw[L,castP,logP,nCast]
  have hl:=logSub (by norm_num:(0:RR)<10)
  nlinarith[castNN (α:=RR) k]
 have h₅:=L_pos (10^k)
 have hh:(R:RR)^3<=(R:RR)^5/42:=by
  rw[show (R:RR)^5=(R:RR)^3*R^2 by ring,leDiv (by norm_num)]
  exact mulL (by nlinarith) (by positivity)
 unfold weight
 have h₆:=mulLe (powL (by positivity) h₂ 2)
  (show 2*(r:RR)+2*L (10^k)<=22*R by linarith)
  (by positivity) (by positivity)
 linarith[lePow (show (1:RR)<=R by linarith) (by decide:3≠0)]

structure Params (y:CC) (M N R k:NN):Prop where
 base:120<=R
 large:R<=N
 ratio:M<=R*N
 minq:M*R^2<=10^k
 maxq:10^k<=10*M*R^2
 len:k+1<=R
 saving:(R:RR)^12*decay y^(k-1)<=1

lemma raw_paid (hy:‖y‖=1) (h:Params y M N R k)
  {r:NN} (hr:0<r) (hs:r<=R) (P:NN->NN) (hp:∀n,P n<=M):
  ∑n∈rng (N+R),‖raw y r n (P n)‖<=7*M*N/(R:RR):=by
 have h₁:(120:RR)<=R:=mod_cast h.base
 have h₂:(R:RR)<=N:=mod_cast h.large
 have h₃:(r:RR)<=R:=mod_cast hs
 have h₄:(M:RR)*R^2<=10^k:=mod_cast h.minq
 have h₅:(10:RR)^k<=10*M*R^2:=mod_cast h.maxq
 have h₆:(M:RR)<=R*N:=mod_cast h.ratio
 have h₇:(0:RR)<R:=by linarith
 have h₈:M<=10^k:=(nLeMulR _ (Nat.pow_pos (by linarith[h.base]:0<R) (n:=2))).trans h.minq
 refine (raw_bound hy h₈ (N+R) hr P hp).trans ?_
 rw[castA]
 have ha:M*(2*(r*((M:RR)*(N+R+r)/10^k)))<=6*M*N/(R:RR):=by
  field_simp
  have h':=mulLe h₃ (show (N:RR)+R+r<=3*N by linarith) (by positivity) (by positivity)
  nlinarith[mulL h' (show 0<=(M:RR)^2*R by positivity),
   mulR h₄ (show 0<=(M:RR)*N by positivity)]
 have h₉:=decay_pos hy
 have hu:(N:RR)+R+10^k<=12*N*R^3:=by
  have h':=mulR h₆ (sqNN (R:RR))
  have h'':=leMul1 (castNN (α:=RR) N)
   (pow1 (show (1:RR)<=R by linarith) (n:=3))
  linarith
 have hb:(N+R+10^k:RR)*(10^k*decay y^(k-1)*weight k r)<=M*N/(R:RR):=by
  have hpos:0<=weight k r:=by have:=L_pos (10^k);unfold weight;positivity
  refine (mulLe hu (mulLe (mulR h₅ (by positivity))
   (weight_bound h.base h.len hs) hpos (by positivity)) (by positivity) (by positivity)).trans ?_
  rw[leDiv h₇]
  refine leT ?_ (eqLe (mul1 ((M:RR)*N)))
  calc
   _=M*(N:RR)*(120*R^11*decay y^(k-1)):=by ring
   _<=_:=by
    refine mulL (leT ?_ h.saving) (by positivity)
    rw[show (R:RR)^12=R*R^11 by ring]
    gcongr
 exact (addLe ha hb).trans (eqLe (by ring))
lemma bill_bound {P:NN} (hy:‖y‖=1) (h:Params y M N (P^2) k)
  (ht:0<=T) (ha:∀m∈rng M,‖A m‖<=T) (hb:∀n∈rng N,‖B n‖<=T) (x:NN):
  ‖bill A B y x M N‖<=5*T^2*M*N/P:=by
 have hp:0<P:=by nlinarith[h.base]
 have hp':(0:RR)<P:=mod_cast hp
 have h₀ (m n:NN) (hn:N<=n):data B y x N m n=0:=by simp[data,not_lt.mpr hn]
 let E:=T^2*(7*M*N/(P^2:NN))
 have hr (r:NN) (hr:0<r) (hs:r<=P^2):pair M (N+P^2) (data B y x N) r<=E:=
  (offdiagonal ht hb hr x M _).trans (mulL
   (raw_paid hy h hr hs _ (fun n=>min_le_left _ _)) (sqNN _))
 have hh:=differencing A _ ha h₀ (diagonal hy ht hb) (by unfold E;positivity) hr
 have hn:(P:RR)^2<=N:=mod_cast h.large
 unfold E at hh
 change (((P^2:NN):RR)*‖bill A B y x M N‖)^2<=_ at hh
 push_cast at hh
 rw[leDiv hp']
 apply (mulIffR hp').mp
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw[show (P:RR)*(‖bill A B y x M N‖*P)=P^2*‖bill A B y x M N‖ by ring]
 refine hh.trans ?_
 rw[show (P:RR)^2*(T^2*(7*M*N/P^2))=7*T^2*M*N by field_simp]
 have h₂:(N:RR)+P^2<=2*N:=by linarith
 refine leT (b:=(M:RR)*(T^2*(2*N*(P^2*(2*N*(M*T^2)+7*T^2*M*N)))))
  (by gcongr) ?_
 nlinarith[show (0:RR)<=(M:RR)^2*T^4*N^2*P^2 by positivity]
end MoranCount.Minor

-- A001101/MinorCollision.lean
namespace MoranCount.Minor
open Harmonic

lemma harmonic (H:NN):∑v∈Icc 1 H,1/(v:RR)<=L H:=by
 rw[show Icc 1 H=Ico 1 (H+1) by ext;simp,sum_Ico_eq_sum_range]
 simpa only[L,Nat.add_sub_cancel,castA,cast1,add_comm (1:RR)] using harmonic_sum H

lemma multiple_sum {g:NN} (hg:0<g) (H:NN):
  ∑v∈Icc 1 H with g∣v,1/(v:RR)<=L H/g:=by
 have h:((Icc 1 H).filter (g∣·))⊆(Icc 1 H).image (fun i=>g*i):=by
  intro v hv
  have ⟨h₁,h₂⟩:=memF.mp hv
  have ⟨h₃,h₄⟩:=inIcc.mp h₁
  exact inImg.mpr ⟨v/g,inIcc.mpr ⟨Nat.div_pos (dvdLe h₃ h₂) hg,
   (divSelf _ _).trans h₄⟩,nMulDiv h₂⟩
 refine (sumSubLe h (by intros;positivity)).trans ?_
 rw[sum_image (fun i _ j _ he=>Nat.mul_left_cancel hg he)]
 refine leT ?_ (divR (harmonic H) (castNN g))
 rw[sum_div]
 exact sumLe (fun i _=>by rw[castM,mulC (g:RR),div_div])

def common (v w g:NN):=if g∣v then if g∣w then (g:RR)/(v*w) else 0 else 0

lemma gcd_total (H:NN):
  ∑v∈Icc 1 H,∑w∈Icc 1 H,(v.gcd w:RR)/(v*w)<=L H^3:=by
 have h (v:NN) (hv:v∈Icc 1 H) (w:NN) (_:w∈Icc 1 H):
   (v.gcd w:RR)/(v*w)<=∑g∈Icc 1 H,common v w g:=by
  have ⟨ha,hb⟩:=inIcc.mp hv
  have he:=single_le_sum (s:=Icc 1 H) (f:=common v w)
   (fun _ _=>by unfold common;split_ifs<;>positivity)
   (inIcc.mpr ⟨Nat.gcd_pos_of_pos_left w ha,
    (dvdLe ha (gcdL v w)).trans hb⟩)
  rwa[common,if_pos (gcdL _ _),if_pos (gcdR _ _)] at he
 refine (sumLe (fun v hv=>sumLe (h v hv))).trans ?_
 conv_lhs=>arg 2;ext v;rw[sumC]
 rw[sumC]
 have hu (g:NN) (hg:g∈Icc 1 H):
   (∑v∈Icc 1 H,∑w∈Icc 1 H,common v w g)<=L H^2*(1/(g:RR)):=by
  have hp:0<g:=(inIcc.mp hg).1
  have he:(∑v∈Icc 1 H,∑w∈Icc 1 H,common v w g)=
    (g:RR)*(∑v∈Icc 1 H with g∣v,1/(v:RR))^2:=by
   rw[sq,mulS]
   simp only[sumM,mulS,sumF]
   apply sumEq rfl
   intro v _
   split_ifs with hh
   ·rw[mulS]
    exact sumEq rfl fun w _=>by unfold common;split_ifs<;>ring
   ·simp[common,hh]
  rw[he]
  exact (mulL
   (powL (by positivity) (multiple_sum hp H) 2) (castNN _)).trans
   (eqLe (by field_simp))
 refine (sumLe hu).trans ?_
 rw[←mulS]
 exact (mulL (harmonic H) (sqNN _)).trans (eqLe (by ring))

abbrev Frac:=Σ _:NN,NN
def gridPts (H:NN):FS Frac:=(Icc 1 H).sigma (fun q=>rng q)
def same (a b:Frac):=
 if a.2*b.1=b.2*a.1 then (1:RR)/((a.1:RR)*b.1) else 0

lemma grid_card (H:NN):((gridPts H).card:RR)<=(H:RR)^2:=by
 have h:(gridPts H).card<=H^2:=by
  rw[gridPts,card_sigma]
  refine (sumCard _ _ H (fun _ h=>(cardR _).le.trans (inIcc.mp h).2)).trans ?_
  rw[nCard,Nat.add_sub_cancel,smulEq,sq]
 exact_mod_cast h

lemma same_bound (H:NN):
  ∑a∈gridPts H,∑b∈gridPts H,same a b<=L H^3:=by
 simp only[gridPts,sum_sigma,same]
 refine leT ?_ (gcd_total H)
 apply sumLe
 intro v hv
 have hp:0<v:=(inIcc.mp hv).1
 rw[sumC]
 apply sumLe
 intro w hw
 have hw₀:0<w:=(inIcc.mp hw).1
 let s:=(rng v).filter (fun j=>(0+w*j)%v=0)
 have he:s.card<=v.gcd w:=by
  simpa only[s,Nat.gcd_comm v w] using K_points hp w 0 0
 have hi (i:NN) (hi:i∈rng v):
   ∑j∈rng w,(if i*w=j*v then 1/((v:RR)*w) else 0)<=
    if (0+w*i)%v=0 then 1/((v:RR)*w) else 0:=by
  by_cases h:(0+w*i)%v=0
  ·rw[if_pos h,sum_eq_single (i*w/v)]
   ·split<;>first | exact leR | positivity
   ·intro j _ hj
    exact if_neg (fun hx=>hj (by rw[hx,Nat.mul_div_cancel _ hp]))
   ·intro hj
    exact (hj (memR.mpr ((nDivLt hp).mpr
     (by rw[nMulC w v];exact Nat.mul_lt_mul_of_pos_right (memR.mp hi) hw₀)))).elim
  ·rw[if_neg h]
   exact eqLe (sum_eq_zero (fun j _=>if_neg (fun hx=>h (by
    rw[zero_add,mulC w,hx];exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)))))
 refine (sumLe hi).trans ?_
 rw[←sumF,sumK,nsmulEq]
 exact (mulR (show (s.card:RR)<=v.gcd w by exact_mod_cast he)
  (by positivity:0<=1/((v:RR)*w))).trans (eqLe (by ring))
end MoranCount.Minor

-- A001101/MinorSieve.lean
namespace MoranCount.Minor
open scoped ComplexConjugate
open Harmonic

lemma geom_period {z:CC} (hz:‖z‖=1) (hn:z≠1) {q:NN} (hq:0<q)
  (he:z^q=1) (N:NN):‖∑i∈rng N,z^i‖<=q:=by
 have hu:z^N=z^(N%q):=by
  conv_lhs=>rw[←modDiv N q,powA,powM,he,one_pow,mul1]
 have h:(∑i∈rng N,z^i)=∑i∈rng (N%q),z^i:=
  mul_right_cancel₀ (sub_ne_zero.mpr hn) (by rw[geom_sum_mul,geom_sum_mul,hu])
 rw[h]
 refine (normSum _ _).trans ?_
 simp only[normP,hz,one_pow,sumK,cardR,nsmulEq,mul1]
 exact_mod_cast (modLt N hq).le

def ray (a:Frac) (x:NN):=wave a.1 a.2 x
def pt (a:Frac):=ζ a.1^a.2

lemma unequal {H:NN} {a b:Frac} (ha:a∈gridPts H) (hb:b∈gridPts H)
  (hne:a.2*b.1≠b.2*a.1):pt a*conj (pt b)≠1:=by
 have ha':0<a.1:=(inIcc.mp (mem_sigma.mp ha).1).1
 have hb':0<b.1:=(inIcc.mp (mem_sigma.mp hb).1).1
 have hn:‖pt b‖=1:=by simp[pt,normP,ζ_norm hb']
 have hc:=mulConj (pt b)
 rw[normSqEq,hn,one_pow,cOne] at hc
 intro h
 have he:pt a=pt b:=mul_right_cancel₀
  (show conj (pt b)≠0 from norm_ne_zero_iff.mp (by rw[normConj,hn];norm_num))
  (h.trans hc.symm)
 have hq:=nMulPos ha' hb'
 have hu:ζ (a.1*b.1)^(a.2*b.1)=ζ (a.1*b.1)^(b.2*a.1):=by
  have e (p t j:NN) (hp:0<p) (htt:0<t):
    ζ (p*t)^(j*t)=ζ p^j:=by
   have hh:=congrFun (wave_eq (nMulPos hp htt) hp (h:=j*t) (i:=j) (by ring)) 1
   simpa only[wave,pow_one] using hh
  rw[e _ _ _ ha' hb',nMulC a.1 b.1,e _ _ _ hb' ha']
  exact he
 exact hne ((primitive hq).pow_inj
  (Nat.mul_lt_mul_of_pos_right (memR.mp (mem_sigma.mp ha).2) hb')
  (by rw[nMulC a.1 b.1];exact Nat.mul_lt_mul_of_pos_right (memR.mp (mem_sigma.mp hb).2) ha') hu)

lemma cross_ray {H:NN} {a b:Frac} (ha:a∈gridPts H) (hb:b∈gridPts H)
  (A:NN) {u v:CC} (hu:‖u‖<=1/(a.1:RR)) (hv:‖v‖<=1/(b.1:RR)):
  ‖∑x∈rng A,u*ray a x*conj (v*ray b x)‖<=A*same a b+1:=by
 have ha':0<a.1:=(inIcc.mp (mem_sigma.mp ha).1).1
 have hb':0<b.1:=(inIcc.mp (mem_sigma.mp hb).1).1
 let z:=pt a*conj (pt b)
 have hz:‖z‖=1:=by simp[z,pt,normP,ζ_norm ha',ζ_norm hb']
 have he (x:NN):u*ray a x*conj (v*ray b x)=(u*conj v)*z^x:=by
  change u*pt a^x*conj (v*pt b^x)=_
  unfold z
  rw[map_mul,map_pow,mulP]
  ring
 rw[sumEq rfl (fun i _=>he i),←mulS,normM,normM,normConj]
 refine (mulR (mulLe hu hv (normNN _) (by positivity))
  (normNN _)).trans ?_
 rw[same]
 split_ifs with h
 ·have h₁:‖∑x∈rng A,z^x‖<=A:=
   (normSum _ _).trans (by simp[normP,hz])
  exact (mulL h₁ (by positivity)).trans
   (by rw[div_mul_div_comm,oneM,mulC];linarith)
 ·have hp:z^(a.1*b.1)=1:=by
   unfold z pt
   rw[mulP,powM,powRC (ζ a.1) a.2 a.1,
    (primitive ha').pow_eq_one,one_pow,one_pow,oneM,←map_pow,
    nMulC a.1 b.1,powM,powRC (ζ b.1) b.2 b.1,
    (primitive hb').pow_eq_one,one_pow,one_pow,map_one]
  have h₁:=geom_period hz (unequal ha hb h) (nMulPos ha' hb') hp A
  refine (mulL h₁ (by positivity)).trans ?_
  rw[castM,mul_zero,zero_add]
  exact eqLe (by field_simp)

lemma sieve_energy {H A:NN} (b:Frac->CC) (hb:∀a∈gridPts H,‖b a‖<=1/(a.1:RR)):
  (∑x∈rng A,‖∑i∈gridPts H,b i*ray i x‖^2)<=A*L H^3+(H:RR)^4:=by
 have he (x:NN):‖∑i∈gridPts H,b i*ray i x‖^2=
   ∑i∈gridPts H,∑j∈gridPts H,(b i*ray i x*conj (b j*ray j x)).re:=by
  have h:=congrArg Complex.re (mulConj (∑i∈gridPts H,b i*ray i x))
  rw[Complex.ofReal_re,normSqEq] at h
  conv_rhs=>rw[sumC]
  simpa only[map_sum,sumM,mulS,Complex.re_sum] using h.symm
 rw[sumEq rfl (fun x _=>he x),sumC]
 conv_lhs=>arg 2;ext i;rw[sumC]
 refine leT (b:=∑i∈gridPts H,∑j∈gridPts H,(A*same i j+1)) ?_ ?_
 ·exact sumLe (fun i hi=>sumLe (fun j hj=>by
   rw[←Complex.re_sum]
   exact (Complex.re_le_norm _).trans (cross_ray hi hj A (hb _ hi) (hb _ hj))))
 ·simp only[sumAdd,←mulS,sumK,nsmulEq,mul1]
  rw[←sq,show (H:RR)^4=((H:RR)^2)^2 by ring]
  exact addLe (mulL (same_bound H) (by positivity))
   (powL (by positivity) (grid_card H) _)

def adjust (z:CC):=conj z/(‖z‖:CC)
lemma align (z:CC):adjust z*z=(‖z‖:CC):=by
 by_cases h:z=0
 ·simp[h]
 rw[adjust,divMul,mulC,mulConj,normSqEq,
  Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (mod_cast norm_ne_zero_iff.mpr h)]
lemma adjust_le (z:CC):‖adjust z‖<=1:=by
 by_cases h:z=0
 ·simp[h,adjust]
 rw[adjust,norm_div,normConj,normR,rNorm,
  absNN (normNN _),div_self (norm_ne_zero_iff.mpr h)]

def localMass (y:CC) (k v:NN):=
 ∑a∈rng v,‖pol y k (ζ v^a)‖/(v:RR)

lemma large_sieve {H k:NN} (hH:H^4<=10^k) {y:CC} (hy:‖y‖=1):
  ∑v∈Icc 1 H,localMass y k v<=1+L H^3:=by
 let b:=fun i:Frac=>adjust (pol y k (pt i))/(i.1:CC)
 have hb (i:Frac) (_:i∈gridPts H):‖b i‖<=1/(i.1:RR):=by
  rw[show b i=_ from rfl,norm_div,normNat]
  exact divR (adjust_le _) (by positivity)
 let J:=fun x=>y^S x*∑i∈gridPts H,b i*ray i x
 let m:=∑v∈Icc 1 H,localMass y k v
 have he:(∑x∈rng (10^k),J x)=(10:CC)^k*(m:CC):=by
  have e (i:Frac):
    (∑x∈rng (10^k),y^S x*(b i*ray i x))=
     (10:CC)^k*((‖pol y k (pt i)‖:CC)/i.1):=by
   rw[←align]
   simp_rw[mul_left_comm _ (b i),←mulS]
   change b i*(∑x∈rng (10^k),y^S x*pt i^x)=_
   have h:(∑x∈rng (10^k),y^S x*pt i^x)=(10:CC)^k*pol y k (pt i):=by
    rw[pol,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num:(10:CC)≠0))]
   rw[h]
   unfold b
   ring
  unfold J
  simp only[mulS]
  rw[sumC,sumEq rfl (fun i _=>e i),←mulS]
  simp only[gridPts,sum_sigma,m,localMass,pt,cSum,Complex.ofReal_div,
   ofNatR]
 have hm:0<=m:=sum_nonneg (fun _ _=>sum_nonneg (by intros;positivity))
 have h:=cs (10^k) J
 rw[he,normM,normP,normR,rNorm,absNN hm,
  castP,nCast] at h
 norm_num at h
 have hj (x:NN):‖J x‖=‖∑i∈gridPts H,b i*ray i x‖:=by simp[J,hy,normP]
 simp only[hj] at h
 have hs:=h.trans (mulL (sieve_energy b hb) (by positivity))
 push_cast at hs
 have hh:(H:RR)^4<=(10:RR)^k:=mod_cast hH
 have hu:m^2<=1+L H^3:=by
  apply (mulIffR (show (0:RR)<(10^k)^2 by positivity)).mp
  linarith[mulL hh (show (0:RR)<=10^k by positivity)]
 change m<=_
 have hl:=L_pos H
 nlinarith[show 0<=L H^3 by positivity]
end MoranCount.Minor

-- A001101/MinorPrefix.lean
namespace MoranCount.Minor
open Harmonic

def twisted (y z:CC) (x:NN):=∑i∈rng x,y^S i*z^i

lemma aligned (y z:CC) (k n:NN):
  twisted y z (10^k*n)=twisted y z (10^k)*twisted y (z^(10^k)) n:=by
 unfold twisted
 rw[blocks,mulS]
 refine sumEq rfl (fun j _=>?_)
 rw[sumM]
 refine sumEq rfl (fun i hi=>?_)
 rw[nMulC j,append_sum (memR.mp hi),powA,powA,powM]
 ring

lemma twisted_norm (y z:CC) (k:NN):
  ‖twisted y z (10^k)‖=10^k*‖pol y k z‖:=by
 have he:(10:CC)^k≠0:=pow_ne_zero _ (by norm_num)
 have hh:twisted y z (10^k)=(10:CC)^k*pol y k z:=by
  rw[pol,mul_div_cancel₀ _ he];rfl
 rw[hh,normM,normP];norm_num

variable {y z:CC}

lemma twist_bound (hy:‖y‖=1) (hz:‖z‖=1) (k n:NN) {X:NN} (hn:n<=X+1):
  ‖twisted y z n‖<=(X+1:RR)*decay y^(k-1)*‖pol y k z‖+10^(2*k):=by
 let Q:=10^(2*k)
 let a:=n/Q
 let r:=n%Q
 have hq:0<Q:=by positivity
 have hdec:=decay_pos hy
 have ht (t:CC) (ht:‖t‖=1) (m:NN):‖twisted y t m‖<=m:=
  (normSum _ _).trans (by simp[hy,ht,normP])
 have ha:‖twisted y z (Q*a)‖<=(X+1:RR)*decay y^(k-1)*‖pol y k z‖:=by
  rw[show Q=10^(2*k) from rfl,aligned,normM]
  rw[show (2:NN)*k=k+k by omega,powA 10 k k,aligned,normM,twisted_norm,twisted_norm]
  have hh:=pol_bound hy k (show ‖z^(10^k)‖=1 by simp[normP,hz])
  refine (mulLe (mulL (mulL hh
   (by positivity)) (by positivity)) (ht _ (by simp[normP,hz]) a)
   (normNN _) (by positivity)).trans ?_
  have h₀:(10:RR)^(2*k)*a<=(X:RR)+1:=by
   exact_mod_cast (Nat.mul_div_le n Q).trans hn
  refine leT ?_ (mulR (mulR h₀
   (by positivity)) (normNN _))
  exact eqLe (by ring)
 have he:n=Q*a+r:=(divMod _ _).symm
 conv_lhs=>rw[he,twisted,sumRA]
 refine (normAdd _ _).trans (addLe ha ?_)
 refine (normSum _ _).trans ?_
 simp only[normM,normP,hy,hz,one_pow,mul1,sumK,cardR,nsmulEq]
 exact_mod_cast (modLt n hq).le

lemma residue_identity {v:NN} (hv:0<v) (y:CC) (K:NN):
  (v:CC)*∑m∈rng (K+1),y^S (v*m)=∑a∈rng v,twisted y (ζ v^a) (v*K+1):=by
 have hh:((rng (v*K+1)).filter (v∣·))=(rng (K+1)).image (fun i=>v*i):=by
  ext i
  rw[memF,memR,inImg]
  constructor
  ·rintro ⟨h,hd⟩
   refine ⟨i/v,memR.mpr (Nat.lt_succ_of_le ?_),nMulDiv hd⟩
   exact (Nat.le_of_mul_le_mul_left (by rw[nMulDiv hd];omega) hv)
  ·rintro ⟨m,hm,rfl⟩
   exact ⟨Nat.lt_succ_of_le (nMulL _ (ltSucc
    (memR.mp hm))),dvd_mul_right _ _⟩
 rw[←sum_image (s:=rng (K+1)) (g:=fun i=>v*i) (f:=fun x=>y^S x)
  (fun _ _ _ _ he=>Nat.mul_left_cancel hv he),←hh,sumF,mulS]
 unfold twisted
 rw[sumC]
 apply sumEq rfl
 intro i _
 rw[←mulS]
 have h:=block_orth hv i (show 0<v from hv)
 simp only[pow_zero,oneM,wave,←Nat.dvd_iff_mod_eq_zero] at h
 rw[h]
 split<;>ring

def cost (y:CC) (k X v:NN):=
 (X+1:RR)*decay y^(k-1)*localMass y k v+10^(2*k)
lemma cost_nn (hy:‖y‖=1) (k X v:NN):0<=cost y k X v:=by
 have h:=decay_pos hy
 have hh:0<=localMass y k v:=sum_nonneg (by intros;positivity)
 unfold cost;positivity

lemma multiple_bound (hy:‖y‖=1) {v:NN} (hv:0<v) (k:NN) {K X:NN} (hk:v*K<=X):
  ‖∑m∈rng (K+1),y^S (v*m)‖<=cost y k X v:=by
 have hp:(0:RR)<v:=mod_cast hv
 apply (mulIffR hp).mp
 rw[←normNat v,←normM,residue_identity hv,normNat]
 refine (normSum _ _).trans ((sumLe (fun a _=>twist_bound hy
  (show ‖ζ v^a‖=1 by simp[normP,ζ_norm hv]) k _ (Nat.succ_le_succ hk))).trans ?_)
 rw[sumAdd,←mulS,sumK,cardR,nsmulEq,cost,localMass,←sum_div]
 exact eqLe (by field_simp)

lemma multiples_Ioc (hy:‖y‖=1) {v:NN} (hv:0<v) (k:NN) {K X:NN} (hk:v*K<=X)
  {m:NN} (hm:m<=K):
  ‖∑i∈Ioc m K,y^S (v*i)‖<=2*cost y k X v:=by
 have he:Ioc m K=Ico (m+1) (K+1):=by ext;simp
 rw[he,sum_Ico_eq_sub _ (Nat.succ_le_succ hm)]
 exact (normSub _ _).trans ((addLe (multiple_bound hy hv k hk)
  (multiple_bound hy hv k ((nMulL v hm).trans hk))).trans (eqLe (by ring)))

lemma total_cost (hy:‖y‖=1) {H k:NN} (hH:H^4<=10^k) (X:NN):
  ∑v∈Icc 1 H,cost y k X v<=
   (X+1:RR)*decay y^(k-1)*(1+L H^3)+H*10^(2*k):=by
 have hh:=decay_pos hy
 unfold cost
 rw[sumAdd,←mulS,sumK,nsmulEq,nCard,Nat.add_sub_cancel]
 exact addLe (mulL (large_sieve hH hy) (by positivity)) leR
end MoranCount.Minor

-- A001101/MinorTypeI.lean
namespace MoranCount.Minor
open Salt.MR Salt.LS ArithmeticFunction

lemma small_factors {y:CC} (hy:‖y‖=1) {d X x U:NN} (hd:0<d) (hx:d*x<=X)
  (hu:U<=x) {s:FS NN} (hs:s⊆Icc 1 x)
  {a:NN->CC} {b:NN->RR} (ha:∀t∈s,‖a t‖<=L X)
  (hc:∀t∈s,U*U<t->a t=0)
  (hb:Monotone b) (hb₀:∀n,0<=b n) (hb₁:b X<=L X) (k:NN):
  ‖∑t∈s,a t*∑m∈Icc 1 x with U<t*m∧t*m<=x,
    (b m:CC)*y^S (d*(t*m))‖<=4*L X^2*∑v∈Icc 1 (d*(U*U)),cost y k X v:=by
 have hl:=L_pos X
 let r:=s.filter (fun t=>t<=U*U)
 let F:=fun t=>a t*∑m∈Icc 1 x with U<t*m∧t*m<=x,(b m:CC)*y^S (d*(t*m))
 have he:(∑t∈s,F t)=∑t∈r,F t:=by
  symm
  exact sum_subset (filtSub _ _) (fun t ht h=>by
   have h₁:U*U<t:=lt_of_not_ge (fun e=>h (memF.mpr ⟨ht,e⟩))
   simp[F,hc t ht h₁])
 have hpt (t:NN) (ht:t∈r):‖F t‖<=4*L X^2*cost y k X (d*t):=by
  have ht':=(memF.mp ht).1
  have hp:0<t:=(inIcc.mp (hs ht')).1
  have hp':=nMulPos hd hp
  have hf (K:NN) (h₁:U/t<=K) (h₂:K<=x/t):
    ‖∑m∈Ioc (U/t) K,y^S (d*(t*m))‖<=2*cost y k X (d*t):=by
   have he':d*t*K<=X:=by
    rw[mulA]
    exact (nMulL d ((nMulL t h₂).trans (Nat.mul_div_le _ _))).trans hx
   simpa only[Nat.mul_assoc] using multiples_Ioc hy hp' k he' h₁
  have h₁:x/t<=X:=(divSelf _ _).trans ((nLeMulL x hd).trans hx)
  have hw:=norm_sum_Ioc_weighted_le (nDivR hu)
   (mulNN (by norm_num) (cost_nn hy k X (d*t))) hb (hb₀ _) ((hb h₁).trans hb₁) hf
  unfold F
  rw[inner_range_eq hp,normM]
  exact (mulLe (ha t ht') hw (normNN _) hl.le).trans (eqLe (by ring))
 rw[he]
 refine (normSum _ _).trans ((sumLe hpt).trans ?_)
 rw[←mulS,←sum_image (s:=r) (f:=cost y k X) (g:=fun t=>d*t)
  (fun _ _ _ _ h=>Nat.mul_left_cancel hd h)]
 apply mulL _ (by positivity)
 refine sumSubLe ?_ (fun _ _ _=>cost_nn hy _ _ _)
 intro v hv
 obtain ⟨t,ht,rfl⟩:=inImg.mp hv
 exact inIcc.mpr ⟨nMulPos hd (inIcc.mp (hs (memF.mp ht).1)).1,
  nMulL _ (memF.mp ht).2⟩

def highSum (y:CC) (d U x:NN):=
 ∑t∈Ioc U x,(moebius t:CC)*
  ∑m∈Icc 1 x with U<t*m∧t*m<=x,(typeIIData U m:CC)*y^S (d*(t*m))

lemma head {y:CC} (hy:‖y‖=1) (d x:NN):
  ‖∑n∈Icc 1 x,(vonMangoldt n:CC)*y^S (d*n)‖<=x*ln x:=by
 refine (normSum _ _).trans ((sumCard _ _ (ln x) ?_).trans
  (by rw[nCard,Nat.add_sub_cancel,nsmulEq]))
 intro n hn
 rw[normM,normP,hy,one_pow,normR,rNorm,
  absNN vmNN,mul1]
 exact vonMangoldt_le_log.trans (log_nat_mono (inIcc.mp hn).2)

lemma lambda_cut {y:CC} (hy:‖y‖=1) {d X x U:NN} (hd:0<d) (hx:d*x<=X)
  (hu:U<=x) (hu':1<=U) (k:NN):
  ‖∑n∈Icc 1 x,(vonMangoldt n:CC)*y^S (d*n)‖<=
   U*ln U+8*L X^2*(∑v∈Icc 1 (d*(U*U)),cost y k X v)+‖highSum y d U x‖:=by
 have he:Icc 1 x=Ioc 0 x:=by ext;simp only[inIcc,inIoc];omega
 have he':Ioc 0 U=Icc 1 U:=by ext;simp only[inIcc,inIoc];omega
 have hl:1<=L X:=by unfold L;linarith[logNN X]
 have hxu:=(nLeMulL x hd).trans hx
 have h₁:=small_factors hy hd hx hu
  (filtSub (fun t=>t<=U) (Icc 1 x))
  (a:=fun t=>(moebius t:CC)) (b:=fun i=>ln i)
  (fun t _=>(norm_moebius_le t).trans hl)
  (fun t ht h=>False.elim ((not_le.mpr h) ((memF.mp ht).2.trans
   (nLeMulL U hu')))) log_nat_monotone logNN
  (by unfold L;linarith) k
 have h₂:=small_factors hy hd hx hu
  (subset_refl (Icc 1 x)) (a:=fun t=>(typeICoeff U U t:CC)) (b:=fun _=>1)
  (fun t ht=>(norm_typeICoeff_le _ _ t).trans ((log_nat_mono
   ((inIcc.mp ht).2.trans hxu)).trans (by unfold L;linarith)))
  (fun _ _ h=>by rw[typeICoeff_eq_zero h,Complex.ofReal_zero])
  monotone_const (fun _=>zero_le_one) hl k
 simp only[cOne,oneM] at h₂
 rw[he,←sum_Ioc_consecutive _ (nNN U) hu,he',
  tail_decomp hu' hu' x (fun n=>y^S (d*n))]
 refine (normAdd _ _).trans ((addLe (head hy d U) ((normAdd _ _).trans
  (addLe ((normSub _ _).trans (addLe h₁ h₂)) leR))).trans ?_)
 exact eqLe (by unfold highSum;ring)
end MoranCount.Minor

-- A001101/MinorBlocks.lean
namespace MoranCount.Minor
open Salt.MR Salt.LS ArithmeticFunction

def box (A B:NN->CC) (y:CC) (d x M N:NN):=
 ∑m∈rng M,A m*∑n∈rng N,if m*n<=x then B n*y^S (d*(m*n)) else 0
def lifted (A:NN->CC) (d i:NN):=if d∣i then A (i/d) else 0

variable {A B:NN->CC} {y:CC} {d M N U P X x:NN}

lemma swap (A B:NN->CC) (y:CC) (d x M N:NN):
  box A B y d x M N=box B A y d x N M:=by
 simp only[box,mulS]
 rw[sumC]
 apply sumEq rfl
 intro n _
 apply sumEq rfl
 intro m _
 rw[nMulC n m]
 split_ifs<;>ring

lemma lift_box (hd:0<d):
  box A B y d x M N=bill (lifted A d) B y (d*x) (d*M) N:=by
 let f (i:NN):=lifted A d i*∑n∈rng N,data B y (d*x) N i n
 have hi:(rng M).image (fun m=>d*m)⊆rng (d*M):=by
  intro i hi
  obtain ⟨m,hm,rfl⟩:=inImg.mp hi
  exact memR.mpr (Nat.mul_lt_mul_of_pos_left (memR.mp hm) hd)
 have hz (i:NN) (hi:i∈rng (d*M)) (hn:i∉(rng M).image (fun m=>d*m)):
   f i=0:=by
  have he:¬d∣i:=by
   rintro ⟨m,rfl⟩
   exact hn (inImg.mpr ⟨m,memR.mpr (Nat.lt_of_mul_lt_mul_left (memR.mp hi)),rfl⟩)
  simp[f,lifted,he]
 change box _ _ _ _ _ _ _=∑i∈rng (d*M),f i
 rw[←sum_subset hi hz,sum_image (fun _ _ _ _ h=>Nat.mul_left_cancel hd h)]
 apply sumEq rfl
 intro m _
 unfold f
 rw[lifted,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]
 congr 1
 refine sumEq rfl fun n hn=>?_
 rw[data,mulA]
 simp only[memR.mp hn,true_and,mulIffR hd]

def AllBlocks (y:CC) (d U X P:NN):Prop:=
 ∀m n:NN,U<=m->U<=n->m*n<=6*X->m<=d*n->∃k,Params y m n (P^2) k

lemma box_bound (hy:‖y‖=1) (hd:0<d) (h:AllBlocks y d U X P) (hm:U<=M)
  (hn:U<=N) (hx:d*M*N<=6*X) (ha:∀m∈rng M,‖A m‖<=L X)
  (hb:∀n∈rng N,‖B n‖<=L X) (x:NN):
  ‖box A B y d x M N‖<=30*L X^2*X/P:=by
 have hh {I J:NN} {f g:NN->CC} (hi:U<=I) (hj:U<=J) (h₀:d*I*J<=6*X)
   (hf:∀m∈rng I,‖f m‖<=L X) (hg:∀n∈rng J,‖g n‖<=L X)
   (hle:I<=J):‖box f g y d x I J‖<=30*L X^2*X/P:=by
  have ⟨k,hk⟩:=h _ _ (hi.trans (nLeMulL _ hd)) hj h₀ (nMulL d hle)
  have hf' (i:NN) (hii:i∈rng (d*I)):‖lifted f d i‖<=L X:=by
   rw[lifted]
   split
   ·exact hf _ (memR.mpr (Nat.div_lt_of_lt_mul (memR.mp hii)))
   ·rw[norm_zero];exact (L_pos _).le
  rw[lift_box hd]
  refine (bill_bound hy hk (L_pos _).le hf' hg _).trans ?_
  rw[mulA _ ((d*I:NN):RR)]
  exact divR ((mulL
   (show ((d*I:NN):RR)*J<=6*X by exact_mod_cast h₀) (by positivity)).trans
   (eqLe (by ring))) (by positivity)
 rcases le_total M N with h₁|h₁
 ·exact hh hm hn hx ha hb h₁
 ·rw[swap]
  exact hh hn hm (by rwa[mul_right_comm]) hb ha h₁

def row (y:CC) (d U x t:NN):=
 (moebius t:CC)*∑m∈Icc 1 x with U<t*m∧t*m<=x,(typeIIData U m:CC)*y^S (d*(t*m))

def first (D E t:NN):=if t∈Ioc D E then (moebius t:CC) else 0

lemma row_eq {D E:NN} (hd:0<D):
  (∑t∈Ioc D E,row y d U x t)=
   box (first D E) (fun n=>(typeIIData U n:CC)) y d x (E+1) (x/D+1):=by
 have h₁:Ioc D E=(rng (E+1)).filter (fun t=>t∈Ioc D E):=by
  ext t;simp only[inIoc,memF,memR];omega
 rw[box]
 conv_lhs=>rw[h₁,sumF]
 apply sumEq rfl
 intro t _
 rw[first]
 split_ifs with ht
 ·have ⟨hD,_⟩:=inIoc.mp ht
  have hp:=hd.trans hD
  rw[row]
  congr 1
  have hs:((Icc 1 x).filter (fun m=>U<t*m∧t*m<=x))⊆rng (x/D+1):=by
   intro m hm
   rw[memR,Nat.lt_succ_iff,nLeDiv hd,mulC]
   exact (nMulR _ hD.le).trans (memF.mp hm).2.2
  apply sum_subset_zero_on_sdiff hs
  ·intro n hn
   rw[Finset.mem_sdiff] at hn
   split_ifs with h
   ·have h₀:n<=U:=by
     by_contra! h₀
     have ht₀:=nLeMulL n hp
     exact hn.2 (memF.mpr ⟨inIcc.mpr ⟨by omega,ht₀.trans h⟩,h₀.trans_le ht₀,h⟩)
    rw[typeIIData_eq_zero_of_le h₀,Complex.ofReal_zero,zero_mul]
   ·rfl
  ·exact fun n hn=>(if_pos (memF.mp hn).2.2).symm
 ·exact (zero_mul _).symm

lemma row_block (hy:‖y‖=1) (hd:0<d) (h:AllBlocks y d U X P)
  (hu:1<=U) (hx:d*x<=X) {D E:NN} (huD:U<=D) (hD:D<=E)
  (hE:E<=x) (he:E<=2*D):
  ‖∑t∈Ioc D E,row y d U x t‖<=30*L X^2*X/P:=by
 have hp:0<D:=hu.trans huD
 rw[row_eq hp]
 by_cases h₀:U<=x/D+1
 ·have hq:=divMulLe x D
  have h₁:(E+1)*(x/D+1)<=6*x:=by
   have h₂:E+1<=3*D:=by omega
   refine (nMulR _ h₂).trans ?_
   nlinarith
  have hz:d*(E+1)*(x/D+1)<=6*X:=by
   rw[mulA]
   exact (nMulL _ h₁).trans (by rw[mul_left_comm];exact nMulL _ hx)
  refine box_bound hy hd h (by omega) h₀ hz ?_ ?_ x
  ·intro m _
   unfold first
   have h₃:1<=L X:=by unfold L;linarith[logNN X]
   split
   ·exact (norm_moebius_le _).trans h₃
   ·rw[norm_zero];exact (L_pos _).le
  ·intro n hn
   have h₃:n<=X:=(ltSucc (memR.mp hn)).trans
    ((divSelf x D).trans ((nLeMulL _ hd).trans hx))
   exact (norm_typeIIData_le _ _).trans ((log_nat_mono h₃).trans (by unfold L;linarith))
 ·unfold box
  rw[sum_eq_zero,norm_zero]
  ·positivity
  ·intro m _
   rw[sum_eq_zero,mul_zero]
   intro n hn
   have h₁:n<=U:=by have:=memR.mp hn;omega
   simp[typeIIData_eq_zero_of_le h₁]
lemma high_bound (hy:‖y‖=1) (hd:0<d) (h:AllBlocks y d U X P)
  (hu:1<=U) (hux:U<=x) (hx:d*x<=X):
  ‖highSum y d U x‖<=4*(len X:RR)*(30*L X^2*X/P):=by
 let C (j:NN):=min x (U*2^j)
 have hc:Monotone C:=fun _ _ h₁=>min_le_min leR
  (nMulL _ (nPowR (by decide) h₁))
 have h₀:C 0=U:=by simp[C,min_eq_right hux]
 have h₁:C (4*len X)=x:=by
  apply min_eq_left
  have h₂:x<=2^(4*len X):=by
   rw[powM]
   refine ((nLeMulL x hd).trans hx).trans ?_
   exact (pow_above X).le.trans (nPowL (by decide) _)
  exact h₂.trans (nLeMulL _ hu)
 have hh (j:NN):‖∑t∈Ioc (C j) (C (j+1)),row y d U x t‖<=30*L X^2*X/P:=by
  refine row_block hy hd h hu hx (h₀ ▸ hc (nNN j))
   (hc (leSucc _)) (min_le_left _ _) ?_
  unfold C
  by_cases h₂:x<=U*2^j
  ·rw[min_eq_left h₂];exact (min_le_left _ _).trans (by omega)
  ·rw[min_eq_right (by omega:U*2^j<=x)]
   exact (min_le_right _ _).trans (eqLe (by ring))
 have h₂:=Vaughan.interval_cost _ hc (4*len X) _ hh
 rw[h₀,h₁,castM,nCast] at h₂
 exact h₂
end MoranCount.Minor

-- A001101/MinorParams.lean
namespace MoranCount.Minor
open Harmonic

def short (X:NN):=len X/100
def cutoff (X:NN):=10^short X
def P (X:NN):=len X^10
def R (X:NN):=P X^2
def mesh (X d:NN):=d*(cutoff X*cutoff X)
def Strong (X:NN) (y:CC):Prop:=
 ‖y‖=1∧decay y<=1-(l X)^4/(20*len X)

variable {X d:NN} {y:CC}

lemma cutoff_pos (X:NN):0<cutoff X:=by unfold cutoff;positivity
lemma P_pos (X:NN):0<P X:=by have:=len_pos X;unfold P;positivity
lemma R_eq (X:NN):R X=len X^20:=by rw[R,P,←powM]
lemma R_large (g:Good X):9*len X<=R X:=by
 rw[R_eq]
 exact (nMulR _ (show 9<=len X by linarith[g.lenmin])).trans
  ((sq (len X)).ge.trans (nPowR (len_pos _) (by decide)))

lemma short_big (g:Good X):len X<=200*(short X-1):=by
 have hl:=g.logmin
 have hk:(1000:RR)<=len X:=by
  have hh:u X<=len X:=by rw[←u_four];exact lePow (u_ge _) (by decide)
  linarith[g.large,pow1 (show 1<=l X by linarith) (n:=7)]
 have h:1000<=len X:=mod_cast hk
 unfold short
 omega

lemma R_small (g:Good X):R X<=cutoff X:=by
 suffices ((len X:RR)^20)<=(10:RR)^short X by
  rw[R_eq,cutoff]
  exact_mod_cast this
 have hk:(0:RR)<len X:=mod_cast len_pos X
 have hs:(len X:RR)<=200*short X:=by
  exact_mod_cast (short_big g).trans (nMulL _ (Nat.sub_le _ _))
 have hl:1000*l X^7<=len X:=
  g.large.trans (by rw[←u_four];exact lePow (u_ge _) (by decide))
 have he:l X*8<=l X^7:=by
  have h₁:1<=l X:=by linarith[g.logmin]
  nlinarith[g.logmin,powR h₁ (show 2<=7 by decide)]
 have ht:1/2<=ln 10:=by
  linarith[logLe (by norm_num:(0:RR)<2) (by norm_num:(2:RR)<=10),log2]
 rw[←Real.log_le_log_iff (by positivity) (by positivity),logP,logP]
 push_cast
 change 20*l X<=_
 linarith[mulL ht (castNN (α:=RR) (short X))]

lemma P_small (g:Good X):P X<=cutoff X:=
 (show P X<=R X by rw[R];exact lePow (P_pos _) (by decide)).trans (R_small g)

lemma cutoff_power (g:Good X):cutoff X^99<=X:=by
 rw[cutoff,←powM]
 apply Nat.pow_le_of_le_log (by linarith[g.base]:X≠0)
 have h:=g.lenmin
 unfold short len at*
 omega

lemma cutoff_le (g:Good X):cutoff X<=X:=
 (lePow (cutoff_pos X) (by decide:99≠0)).trans (cutoff_power g)

lemma decay_paid (g:Good X) (hy:Strong X y) {k:NN} (hk:short X<=k):
  (R X:RR)^12*decay y^(k-1)<=1:=by
 have h₀:=decay_pos hy.1
 have hp:(0:RR)<len X:=mod_cast len_pos X
 have h₁:(len X:RR)<=200*((k-1:NN):RR):=by
  exact_mod_cast (short_big g).trans (nMulL _ (Nat.sub_le_sub_right hk 1))
 have h₂:=hy.2.trans ((eqLe (show 1-(l X)^4/(20*len X)=
  -((l X)^4/(20*len X))+1 by ring)).trans (leExp _))
 have h₃:960000*l X<=(l X)^4:=by
  have hl:=g.logmin
  have he:=powL (by norm_num:(0:RR)<=1000) hl 3
  nlinarith[mulR he (by linarith:0<=l X)]
 have he:(R X:RR)^12=Real.exp (240*l X):=by
  rw[R_eq,castP,←powM]
  rw[show (240:RR)=↑(20*12:NN) by norm_num,expN,l,expLn hp]
 rw[he]
 refine (mulL (powL h₀.le h₂ _) (Real.exp_pos _).le).trans ?_
 rw[←expN,←Real.exp_add,Real.exp_le_one_iff,mul_neg,←sub_eq_add_neg,
  sub_nonpos,←mulDiv,leDiv (by positivity)]
 have h₄:=mulR h₃ (castNN (α:=RR) (k-1))
 linarith[mulL h₁ (show 0<=l X by linarith[g.logmin])]

end MoranCount.Minor

-- A001101/MinorLambda.lean
namespace MoranCount.Minor
open ArithmeticFunction
open Harmonic

variable {X x d:NN} {y:CC}

lemma L_cap (X:NN):L X<=20*(len X:RR):=Vaughan.log_bound leR

lemma small_head (g:Good X) (hx:x<=cutoff X):
  x*ln x<=20*(len X:RR)^5*X/P X:=by
 have hp:(0:RR)<P X:=mod_cast P_pos X
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hh:x*P X<=X:=(nMulLe hx (P_small g)).trans
  ((sq (cutoff X)).ge.trans ((nPowR (cutoff_pos X)
   (by decide:2<=99)).trans (cutoff_power g)))
 have hx':(x:RR)<=X/(P X:RR):=(leDiv hp).mpr (mod_cast hh)
 have hl:ln x<=20*(len X:RR)^5:=by
  linarith[Vaughan.log_len (hx.trans (cutoff_le g)),lePow hk (by decide:5≠0)]
 exact (mulLe hx' hl (logNN _) (by positivity)).trans (eqLe (by ring))

end MoranCount.Minor

-- A001101/MinorFinal.lean
namespace MoranCount.Minor
open Harmonic

def shiftedRoot (X j r:NN):=root X^j*ζ 9^r

lemma shifted_strong {X j:NN} (hj:j∈minor X) (r:NN):
  Strong X (shiftedRoot X j r):=by
 have h₉:0<9:=by decide
 have h₁:‖root X‖=1:=(root_primitive X).norm'_eq_one (modulus_pos X).ne'
 have h₂:‖shiftedRoot X j r‖=1:=by simp[shiftedRoot,normP,h₁,ζ_norm h₉]
 refine ⟨h₂,minor_decay hj h₂ ?_⟩
 rw[shiftedRoot,mulP,powRC (ζ 9) r 9,(primitive h₉).pow_eq_one,one_pow,mul1]

lemma shifted_sum (X j x d:NN):
  (∑r∈rng 9,shiftedRoot X j r^S x/shiftedRoot X j r^d)=
   9*(if x%9=d%9 then phase X d j x else 0):=by
 have he (r:NN):shiftedRoot X j r^S x/shiftedRoot X j r^d=
   phase X d j x*(wave 9 r (S x)/wave 9 r d):=by
  rw[shiftedRoot,mulP,mulP,phase,div_pow,powRC (root X) (S x) j,
   powRC (root X) d j,div_mul_div_comm]
  rfl
 rw[sumEq rfl (fun r _=>he r),←mulS,mod_nine,
  show S x%9=x%9 from (Nat.modEq_nine_digits_sum x).symm]
 split<;>ring

end MoranCount.Minor


-- A001101/Progressions.lean
namespace MoranCount.AP
open Chebyshev ArithmeticFunction

def weighted (q a n:NN):RR:=
 ∑i∈rng (n+1),if i%q=a then vonMangoldt i else 0
def counted (q a n:NN):NN:=
 ((rng (n+1)).filter (fun i=>i.Prime∧i%q=a)).card

lemma weighted_limit {q a:NN} (hq:0<q) (ha:Nat.Coprime a q) (ha':a<q):
  Tends (fun n=>weighted q a n/n) topF (𝓝 (1/(q.totient:RR))):=by
 have hw:=(WeakPNT_AP hq ha ha').comp (addTop 1)
 have ht:=(tendsto_one_div_atTop_nhds_zero_nat (𝕜:=RR)).const_add 1
 have h:=hw.mul ht
 rw[add_zero,mul1] at h
 refine h.congr' ?_
 filter_upwards[evGe 1] with n hn
 have hp:(0:RR)<n:=mod_cast hn
 change weighted q a n/((n+1:NN):RR)*(1+1/(n:RR))=weighted q a n/n
 rw[castS]
 field_simp

lemma count_sandwich (q a n:NN):
  weighted q a n-(psi n-theta n)<=(counted q a n:RR)*ln n∧
  (counted q a n:RR)*ln n<=weighted q a n+
   ((n.primeCounting:RR)*ln n-theta n):=by
 have hpsi:psi n=∑i∈rng (n+1),vonMangoldt i:=by
  rw[psi_eq_sum_Icc,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero]
 have htheta:theta n=
   ∑i∈rng (n+1),if i.Prime then ln i else 0:=by
  rw[theta_eq_sum_Icc,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero,sumF]
 have hp:(n.primeCounting:RR)*ln n=
   ∑i∈rng (n+1),if i.Prime then ln n else 0:=by
  rw[←sumF,sumK,nsmulEq,Nat.range_succ_eq_Icc_zero,
   ←Nat.primesLE_eq_filter_Icc_zero,Nat.primesLE_card_eq_primeCounting]
 have hcount:(counted q a n:RR)*ln n=
   ∑i∈rng (n+1),if i.Prime∧i%q=a then ln n else 0:=by
  rw[←sumF,sumK,nsmulEq]
  rfl
 rw[hp,htheta,hpsi,hcount]
 unfold weighted
 rw[←sumSub,←sumSub,←sumSub,←sumAdd]
 constructor<;>apply sumLe<;>intro i hi
 all_goals
  have h0:0<=(vonMangoldt i:RR):=vmNN
  by_cases h:i.Prime
  ·have hpos:(0:RR)< i:=mod_cast h.pos
   have hn:(i:RR)<=n:=mod_cast ltSucc (memR.mp hi)
   have hlog:=logLe hpos hn
   by_cases he:i%q=a<;>simp[h,he,vonMangoldt_apply_prime h]
   linarith
  ·by_cases he:i%q=a<;>simp[h,he]

lemma psi_error_limit:
  Tends (fun n:NN=>(psi n-theta n)/(n:RR)) topF (𝓝 0):=by
 have ⟨C,hC⟩:=psi_sub_theta_le_mul_sqrt
 apply squeeze_zero' (Eventually.of_forall (fun n:NN=>
  divNN (sub_nonneg.mpr (theta_le_psi n)) (castNN n))) _
  ((Real.tendsto_sqrt_atTop.comp (castTop (R:=RR))).const_div_atTop C)
 filter_upwards[evGe 1] with n hn
 have hpos:(0:RR)<n:=mod_cast hn
 refine (divR (hC n) hpos.le).trans ?_
 change C*√(n:RR)/(n:RR)<=C/√(n:RR)
 have hs:=Real.sqrt_pos.mpr hpos
 apply eqLe
 field_simp
 rw[sqRoot hpos.le]

lemma pi_error_limit:
  Tends (fun n:NN=>((n.primeCounting:RR)*ln n-theta n)/(n:RR)) topF (𝓝 0):=by
 have hi:=integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
  (castTop (R:=RR))
 refine hi.congr' ?_
 filter_upwards[evGe 2] with n hn
 have h:(2:RR)<=n:=mod_cast hn
 have hp:(0:RR)<n:=by linarith
 have hl:=Real.log_pos (by linarith:(1:RR)<n)
 have hx:=primeCounting_eq_theta_div_log_add_integral h
 rw[Nat.floor_natCast] at hx
 simp only[Function.comp_apply,hx]
 field_simp
 ring

lemma count_limit {q a:NN} (hq:0<q) (ha:Nat.Coprime a q) (ha':a<q):
  Tends (fun n=>(counted q a n:RR)*ln n/n)
   topF (𝓝 (1/(q.totient:RR))):=by
 have hl:=(weighted_limit hq ha ha').sub psi_error_limit
 have hu:=(weighted_limit hq ha ha').add pi_error_limit
 rw[sub_zero] at hl
 rw[add_zero] at hu
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
 ·intro n
  simp only[←sub_div]
  exact divR (count_sandwich q a n).1 (castNN n)
 ·intro n
  simp only[←add_div]
  exact divR (count_sandwich q a n).2 (castNN n)

end MoranCount.AP

-- A397051/Transfer.lean
namespace A397051Transfer

private lemma digit_bounds (x:NN):
  (Nat.digits 10 x).sum<=x∧(x≠0->0<(Nat.digits 10 x).sum):=by
 induction x using Nat.strong_induction_on with
 |h x ih=>
  by_cases h:x=0
  ·simp[h]
  rw[Nat.digits_def' (by decide:1<10) (by omega:0<x),List.sum_cons]
  have:=ih (x/10) (by omega)
  omega

def allowed (T:Set NN) (k:NN):Prop:=0<k∧∀d∈T,¬ d∣k

lemma sieve_iff {T:Set NN} (hT:IsSieve T) {x:NN} (hx:10<=x):
  x∈T↔allowed T (Nat.digits 10 x).sum:=by
 have hsum:(Nat.digits 10 x).sum<x:=by
  rw[Nat.digits_def' (by decide:1<10) (by omega:0<x),List.sum_cons]
  have:=digit_bounds (x/10)
  omega
 have hp:=(digit_bounds x).2 (by omega)
 rw[hT x]
 constructor
 ·exact fun h=>⟨hp,fun d hd dvd=>h.2 d hd
    (lt_of_le_of_lt (dvdLe hp dvd) hsum) dvd⟩
 ·exact fun h=>⟨by omega,fun d hd _=>h.2 d hd⟩

def cumulativeSet (T:Set NN) (n:NN):Set NN:=
 {p | p∈T∧p.Prime∧p<10^n}

def P (T:Set NN) (n:NN):RR:=(cumulativeSet T n).ncard

lemma count_identity (T:Set NN) (n:NN):
  (cnt T (n+1):RR)=P T (n+1)-P T n:=by
 let V:={p:NN | p∈T∧p.Prime∧(Nat.digits 10 p).length=n+1}
 have fin (m:NN):(cumulativeSet T m).Finite:=
  (Set.finite_Iio (10^m:NN)).subset fun _ h=>h.2.2
 have eq:cumulativeSet T (n+1)=cumulativeSet T n∪V:=by
  ext p
  simp only[cumulativeSet,V,Set.mem_ofPred_eq,Set.mem_union,
   ←Nat.digits_length_le_iff (by decide:1<10)]
  grind
 have disj:Disjoint (cumulativeSet T n) V:=by
  apply Set.disjoint_left.mpr
  intro p hp hv
  have hl:=(Nat.digits_length_le_iff (by decide:1<10) p).mpr hp.2.2
  rw[hv.2.2] at hl
  omega
 have fv:V.Finite:=(fin (n+1)).subset (by rw[eq];exact Set.subset_union_right)
 change (V.ncard:RR)=_
 unfold P
 rw[eq,Set.ncard_union_eq disj (fin n) fv,castA]
 ring

private lemma ratio_calc (x y z:RR) (hx:x≠0) (hy:y≠0):
  ((z/y)*(y/x)-y/x)/(y/x-1)=(z-y)/(y-x):=by
 rw[div_mul_div_cancel₀ hy,←sub_div,div_sub_one hx,
  div_div_div_cancel_right₀ hx]

lemma from_cumulative
  (h:∀T:Set NN,IsSieve T->
   (∀ᶠn in topF,0<P T n)∧
   Tends (fun n=>P T (n+1)/P T n) topF (nhds 10)):
  (type_of% @OMA.S_oeis_a397051.main):=by
 intro T hT
 have ⟨hp,hr⟩:=h T hT
 have hs:=hr.comp (addTop 1)
 have hc:Tends (fun _:NN=>(1:RR)) topF (nhds 1):=tendsto_const_nhds
 have ht:=((hs.mul hr).sub hr).div (hr.sub hc) (by norm_num)
 norm_num at ht
 apply (tendsto_add_atTop_iff_nat 1).mp
 refine ht.congr' ?_
 filter_upwards[hp,(addTop 1).eventually hp] with n h0 h1
 change ((P T (n+1+1)/P T (n+1))*(P T (n+1)/P T n)-P T (n+1)/P T n)/
  (P T (n+1)/P T n-1)=(cnt T (n+1+1):RR)/cnt T (n+1)
 rw[count_identity,count_identity]
 exact ratio_calc _ _ _ h0.ne' h1.ne'

end A397051Transfer

-- A397051/Moment.lean
namespace A397051Transfer

def ds (m:NN):=(Nat.digits 10 m).sum
def centered (n k:NN):RR:=2*(k:RR)-9*n

private lemma ds_step (m d:NN) (hd:d<10):ds (10*m+d)=ds m+d:=by
 by_cases h:d≠0∨m≠0
 ·unfold ds
  rw[Nat.add_comm,Nat.digits_add 10 (by decide) _ _ hd h,List.sum_cons,Nat.add_comm]
 push Not at h
 simp[h.1,h.2]

private lemma range_split (f:NN->RR) (N:NN):
  ∑m∈rng (10*N),f m=
  ∑m∈rng N,∑d∈rng 10,f (10*m+d):=by
 induction N with
 |zero=>simp
 |succ N ih=>rw[Nat.mul_succ,sumRA,ih,sumSucc _ N]

private lemma one_digit {t:RR} (ht:9*|t|<=1):
  ∑d∈rng 10,exp (t*(2*(d:RR)-9))<=10*exp (81*t^2):=by
 have h:∀d∈rng 10,exp (t*(2*(d:RR)-9))<=
   1+t*(2*(d:RR)-9)+81*t^2:=by
  intro d hd
  have hd':(d:RR)<=9:=mod_cast ltSucc (memR.mp hd)
  have h₁:|2*(d:RR)-9|<=9:=abs_le.mpr (by constructor<;>linarith[castNN (α:=RR) d])
  have h₂:|t*(2*(d:RR)-9)|<=9*|t|:=by
   rw[abs_mul,mulC]
   exact mulR h₁ (absN _)
  have h₃:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h₂.trans ht))).2
  have h₄:=powL (absN _) h₂ 2
  rw[sq_abs,mulP 9,sq_abs] at h₄
  linarith
 refine (sumLe h).trans ?_
 simp only[sumAdd,sumK,cardR,nsmulEq,←mulS,sumSub]
 have hd:∑i∈rng 10,(i:RR)=45:=by norm_num[sumSucc]
 rw[hd]
 norm_num
 linarith[leExp (81*t^2)]

lemma digit_mgf (n:NN) {t:RR} (ht:9*|t|<=1):
  ∑m∈rng (10^n),exp (t*centered n (ds m))<=
  (10:RR)^n*exp (n*(81*t^2)):=by
 induction n with
 |zero=>simp[ds,centered]
 |succ n ih=>
  rw[pow_succ',range_split]
  calc
   _=∑m∈rng (10^n),exp (t*centered n (ds m))*
      ∑d∈rng 10,exp (t*(2*(d:RR)-9)):=by
    refine sumEq rfl ?_
    intro m _
    rw[mulS]
    refine sumEq rfl ?_
    intro d hd
    rw[ds_step _ _ (memR.mp hd),←Real.exp_add]
    unfold centered
    push_cast
    ring_nf
   _<=((10:RR)^n*exp (n*(81*t^2)))*(10*exp (81*t^2)):=by
    rw[←sumM]
    exact mulLe ih (one_digit ht) (by positivity) (by positivity)
   _=_:=by
    rw[pow_succ,castS,add_mul,oneM,Real.exp_add]
    ring

lemma tail_bound (n:NN) (U:FS NN) {w t:RR} (ht:0<=t) (ht':9*t<=1)
  (hr:U⊆rng (10^n)) (hw:∀m∈U,w<=|centered n (ds m)|):
  (U.card:RR)<=2*10^n*exp (n*(81*t^2)-t*w):=by
 have H (m:NN) (hm:m∈U):
   exp (t*w)<=exp (t*centered n (ds m))+exp (-t*centered n (ds m)):=by
  rcases le_abs.mp (hw m hm) with h|h
  ·exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mulL h ht)) (exp_pos _).le
  ·apply le_add_of_nonneg_of_le (exp_pos _).le
   rw[neg_mul,←mul_neg]
   exact exp_le_exp.mpr (mulL h ht)
 have sums:=(sumLe H).trans (sumSubLe hr (fun _ _ _=>by positivity))
 rw[sumK,nsmulEq,sumAdd] at sums
 have hi:=digit_mgf n (t:=t) (by rwa[absNN ht])
 have lo:=digit_mgf n (t:=-t) (by rwa[abs_neg,absNN ht])
 rw[neg_sq] at lo
 rw[Real.exp_sub,←mulDiv,leDiv (exp_pos _)]
 linarith
end A397051Transfer

-- A397051/Slices.lean
namespace A397051Transfer
open scoped Classical

lemma allowed_coprime {T:Set NN} (hT:IsSieve T) {k:NN} (hk:allowed T k):
  Nat.Coprime k 9:=by
 have h3:3∈T:=by
  rw[hT 3]
  refine ⟨by decide,fun j hj hj3=>?_⟩
  have:=((hT j).mp hj).1
  have:j=2:=by omega
  subst j
  decide
 exact (Nat.prime_three.coprime_iff_not_dvd.mpr (hk.2 3 h3)).symm.pow_right 2

def band (T:Set NN) (n:NN) (w:RR):FS NN:=
 (rng (5*n+1)).filter fun k=>allowed T k∧|centered n k|<=w

lemma mem_band {T:Set NN} {n k:NN} {w:RR} (hw:w<=n):
  k∈band T n w↔allowed T k∧|centered n k|<=w:=by
 simp only[band,memF,memR]
 refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
 have:(k:RR)<=5*n:=by
  have u:=(abs_le.mp h.2).2
  unfold centered at u
  linarith
 exact Nat.lt_succ_of_le (mod_cast this)

lemma band_card (T:Set NN) (n:NN) {w:RR} (hw:0<=w):
  ((band T n w).card:RR)<=w+1:=by
 by_cases he:(band T n w).Nonempty
 ·let a:=(band T n w).min' he
  let b:=(band T n w).max' he
  have ha:a∈band T n w:=min'_mem _ he
  have hb:b∈band T n w:=max'_mem _ he
  have hab:a<=b:=le_max' _ _ ha
  have hsub:band T n w⊆Icc a b:=fun x hx=>
   inIcc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  have hc:=cardLe hsub
  rw[nCard] at hc
  have hc':(band T n w).card+a<=b+1:=by omega
  have hd:((band T n w).card:RR)+a<=(b:RR)+1:=mod_cast hc'
  have h₁:=(abs_le.mp (memF.mp ha).2.2).1
  have h₂:=(abs_le.mp (memF.mp hb).2.2).2
  unfold centered at h₁ h₂
  linarith
 ·rw[not_nonempty_iff_eq_empty.mp he]
  simp
  linarith

def primeSlice (m k:NN):RR:=
 (((rng (10^m)).filter fun p=>p.Prime∧ds p=k).card:RR)

def selected (T:Set NN) (m:NN):FS NN:=
 (rng (10^m)).filter fun p=>p∈T∧p.Prime

lemma selected_count (T:Set NN) (m:NN):((selected T m).card:RR)=P T m:=by
 have eq:cumulativeSet T m=↑(selected T m):=by
  ext p
  simp only[selected,cumulativeSet,Set.mem_ofPred_eq,mem_coe,memF,memR]
  tauto
 rw[P,eq,Set.ncard_coe_finset]

def inside (T:Set NN) (m:NN) (A:FS NN):FS NN:=
 (selected T m).filter fun p=>ds p∈A

lemma slice_sum {T:Set NN} (hT:IsSieve T) (m:NN) (A:FS NN)
  (hA:∀k∈A,allowed T k):
  ∑k∈A,primeSlice m k=((inside T m A).card:RR):=by
 have hf:=sum_fiberwise_of_maps_to
  (s:=inside T m A) (t:=A) (g:=ds) (fun _ hp=>(memF.mp hp).2) (fun _=>(1:RR))
 simp only[sumK,nsmulEq,mul1] at hf
 refine Eq.trans ?_ hf
 apply sumEq rfl
 intro k hk
 have eq:((rng (10^m)).filter fun p=>p.Prime∧ds p=k)=
   (inside T m A).filter fun p=>ds p=k:=by
  ext p
  simp only[inside,selected,memF]
  refine ⟨fun ⟨hr,hp,hd⟩=>⟨⟨⟨hr,?_,hp⟩,hd ▸ hk⟩,hd⟩,
   fun ⟨⟨⟨hr,_,hp⟩,_⟩,hd⟩=>⟨hr,hp,hd⟩⟩
  exact (hT p).mpr ⟨hp.two_le,fun d hd' _=>by
    change ¬ d∣ds p
    rw[hd]
    exact (hA k hk).2 d hd'⟩
 rw[primeSlice,eq]

lemma band_error {T:Set NN} (hT:IsSieve T) {m n:NN} {w r t:RR}
  (hw:w<=n) (hcover:∀k,|centered m k|<r->|centered n k|<=w)
  (ht:0<=t) (ht':9*t<=1):
  |P T m-∑k∈band T n w,primeSlice m k|<=
  10+2*10^m*exp (m*(81*t^2)-t*r):=by
 let A:=band T n w
 let V:=(selected T m).filter fun p=>ds p∉A
 let U:=V.filter fun p=>10<=p
 have hr:U⊆rng (10^m):=fun _ hp=>
  (memF.mp (memF.mp (memF.mp hp).1).1).1
 have hu:∀p∈U,r<=|centered m (ds p)|:=by
  intro p hp
  have ⟨hv,hl⟩:=memF.mp hp
  have ⟨hs,hnot⟩:=memF.mp hv
  have ha:=(sieve_iff hT hl).mp (memF.mp hs).2.1
  by_contra! hlt
  exact hnot ((mem_band hw).mpr ⟨ha,hcover _ hlt⟩)
 have hs:V⊆rng 10∪U:=by
  intro p hp
  by_cases h:10<=p
  ·exact mem_union_right _ (memF.mpr ⟨hp,h⟩)
  ·exact mem_union_left _ (memR.mpr (by omega))
 have hcard:=(cardLe hs).trans (card_union_le _ _)
 rw[cardR] at hcard
 have hc:(V.card:RR)<=10+(U.card:RR):=mod_cast hcard
 have hc':(inside T m A).card+V.card=(selected T m).card:=
  card_filter_add_card_filter_not _
 have he:((inside T m A).card:RR)+(V.card:RR)=P T m:=by
  rw[←selected_count]
  exact_mod_cast hc'
 rw[slice_sum hT _ _ (fun _ hk=>(memF.mp hk).2.1),←he,add_sub_cancel_left,
   absNN (castNN _)]
 exact hc.trans (by gcongr;exact tail_bound m U ht ht' hr hu)
end A397051Transfer

-- A397051/Gaussian.lean
namespace A397051Transfer
open scoped Classical

def u (n:NN):RR:=(n:RR)^(1/16:RR)
lemma u_pow (n:NN):u n^16=n:=by
 unfold u
 rw[←Real.rpow_mul_natCast (by positivity)]
 norm_num

lemma u_tendsto:Tends u topF topF:=
 (tendsto_rpow_atTop (by norm_num:(0:RR)<1/16)).comp castTop

def CentralMass (T:Set NN):Prop:=
 ∀ᶠn in topF,u n^6<=((band T n (5*u n^8)).card:RR)

end A397051Transfer

-- A397051/Tail.lean
namespace A397051Transfer

lemma exp_tail_small:
  ∀ᶠn in topF,8*u n^32*exp (-(u n/4))<=1:=by
 have h:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 32).comp
  (u_tendsto.atTop_div_const (by norm_num:(0:RR)<4))).const_mul (8*(4:RR)^32)
 rw[mul_zero] at h
 filter_upwards[h.eventually_le_const (by norm_num:(0:RR)<1)] with n hn
 change 8*(4:RR)^32*((u n/4)^32*exp (-(u n/4)))<=1 at hn
 convert hn using 1
 ring

end A397051Transfer

-- A397051/SieveCount.lean
namespace A397051Transfer
open scoped Classical

def recip (D:FS NN):=∑d∈D,1/(d:RR)
def budget (y:NN):=1+∑k∈Icc 2 y,1/(k:RR)
private def potential (D:FS NN) (i:NN):=∑d∈D,1/((max i d:NN):RR)

private lemma potential_step (D:FS NN) (i:NN):
  potential D i-potential D (i+1)=
  ((D.filter (·<=i)).card:RR)*(1/(i:RR)-1/((i+1:NN):RR)):=by
 unfold potential
 rw[←sumSub]
 let c:=1/(i:RR)-1/((i+1:NN):RR)
 calc
  _=∑d∈D,if d<=i then c else 0:=by
   apply sumEq rfl
   intro d _
   by_cases hd:d<=i
   ·simp only[if_pos hd,max_eq_left hd,max_eq_left (Nat.le_succ_of_le hd),c]
   ·have he:i+1<=d:=by omega
    simp only[if_neg hd,max_eq_right he,max_eq_right (Nat.le_of_succ_le he),sub_self]
  _=_:=by rw[←sumF,sumK,nsmulEq]

lemma recip_bound {D:FS NN} {y:NN} (hy:1<=y)
  (hD:∀d∈D,1<=d∧d<=y)
  {A:RR} (hc:∀i:NN,1<=i->i<=y->
    ((D.filter (·<=i)).card:RR)<=A*i):
  recip D<=A*budget y:=by
 have aux:∀m:NN,1<=m->m<=y->
   potential D 1<=potential D m+A*∑k∈Icc 2 m,1/(k:RR):=by
  intro m hm
  induction m,hm using Nat.le_induction with
  |base=>simp
  |succ i hi ih=>
   intro hiy
   have ih':=ih (by omega)
   have hip:(0:RR)< i:=mod_cast hi
   have hpos:0<=1/(i:RR)-1/((i+1:NN):RR):=by
    apply sub_nonneg.mpr
    exact invLe hip (by push_cast;linarith)
   have step:potential D i-potential D (i+1)<=A*(1/((i+1:NN):RR)):=by
    rw[potential_step]
    apply leT (mulR (hc i hi (by omega)) hpos)
    push_cast
    apply eqLe
    field_simp
    ring
   rw[sum_Icc_succ_top (by omega:2<=i+1)]
   linarith only[step,ih']
 have e1:potential D 1=recip D:=by
  exact sumEq rfl (fun d hd=>by rw[max_eq_right (hD d hd).1])
 have ey:potential D y<=A:=by
  have c:=hc y hy leR
  rw[filter_true_of_mem (fun d hd=>(hD d hd).2)] at c
  have hpos:(0:RR)<y:=mod_cast hy
  calc
   _=∑_∈D,1/(y:RR):=
    sumEq rfl (fun d hd=>by rw[max_eq_left (hD d hd).2])
   _<=_:=by
    rw[sumK,nsmulEq,←mulDiv,mul1,divLe hpos]
    exact c
 unfold budget
 rw[←e1]
 linarith only[ey,aux y hy leR]

def Rough (z m:NN):Prop:=
 0< m∧∀p:NN,p.Prime->p∣m->z<p

lemma rough_of_dvd {z k d:NN} (hk:Rough z k) (hd:d∣k):Rough z d:=
 ⟨Nat.pos_of_dvd_of_pos hd hk.1,fun p hp h=>hk.2 p hp (dvd_trans h hd)⟩

def short (n:NN):FS NN:=
 (rng (5*n+1)).filter fun k=>0<k∧|centered n k|<=5*u n^8
def pool (n z:NN):FS NN:=(short n).filter (Rough z)
def small (z y:NN):FS NN:=(Icc 1 y).filter (Rough z)
def fibre (n z d:NN):FS NN:=
 (rng (5*n+1)).filter fun b=>Rough z b∧d*b∈short n
def marked (T:Set NN) (D:FS NN):FS NN:=D.filter (·∈T)
def middle (n z y:NN):FS NN:=
 (pool n z).filter fun k=>∃a b:NN,y<a∧y<b∧k=a*b
def cover (D:FS NN) (f:NN->FS NN):FS NN:=
 D.biUnion fun d=>(f d).image (d*·)

lemma cover_bound {D:FS NN} {f:NN->FS NN} {C:RR}
  (h:∀d∈D,((f d).card:RR)<=C/d):
  ((cover D f).card:RR)<=C*recip D:=by
 have s:(cover D f).card<=∑d∈D,(f d).card:=
  card_biUnion_le.trans (sumLe (fun d _=>card_image_le))
 have s':((cover D f).card:RR)<=∑d∈D,((f d).card:RR):=mod_cast s
 apply s'.trans
 unfold recip
 rw[mulS]
 apply sumLe
 intro d hd
 simpa only[←mulDiv,mul1] using h d hd

lemma split_bad (T:Set NN) (n z y:NN):
  pool n z⊆band T n (5*u n^8)∪middle n z y∪
   cover (marked T (small z y)) (fibre n z)∪
   cover (small z y) (fun b=>marked T (fibre n z b)):=by
 intro k hk
 have ⟨hJ,hr⟩:=memF.mp hk
 have ⟨hk5,hk0,hw⟩:=memF.mp hJ
 by_cases h:allowed T k
 ·exact mem_union_left _ (mem_union_left _ (mem_union_left _ (memF.mpr ⟨hk5,h,hw⟩)))
 have bad:¬ ∀d∈T,¬ d∣k:=fun a=>h ⟨hk0,a⟩
 push Not at bad
 obtain ⟨d,hT,b,rfl⟩:=bad
 have hd:=rough_of_dvd hr (dvd_mul_right d b)
 have hb:=rough_of_dvd hr (dvd_mul_left b d)
 have hd':=dvdLe hk0 (dvd_mul_right d b)
 have hb':=dvdLe hk0 (dvd_mul_left b d)
 by_cases hy:d<=y
 ·apply mem_union_left
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d,memF.mpr ⟨memF.mpr ⟨inIcc.mpr ⟨hd.1,hy⟩,hd⟩,hT⟩,?_⟩
  exact inImg.mpr ⟨b,memF.mpr ⟨memR.mpr
   (lt_of_le_of_lt hb' (memR.mp hk5)),hb,hJ⟩,rfl⟩
 by_cases hy':b<=y
 ·apply mem_union_right
  refine mem_biUnion.mpr ⟨b,memF.mpr ⟨inIcc.mpr ⟨hb.1,hy'⟩,hb⟩,?_⟩
  rw[mulC d b] at hJ
  exact inImg.mpr ⟨d,memF.mpr ⟨memF.mpr ⟨memR.mpr
   (lt_of_le_of_lt hd' (memR.mp hk5)),hd,hJ⟩,hT⟩,mulC _ _⟩
 exact mem_union_left _ (mem_union_left _ (mem_union_right _
  (memF.mpr ⟨hk,d,b,by omega,by omega,rfl⟩)))
end A397051Transfer

-- A397051/SieveBridge.lean
namespace A397051Transfer
open scoped Classical

def Thin (D:FS NN) (y:NN) (K:RR):Prop:=
 ∀i:NN,1<=i->i<=y->
  ((D.filter (·<=i)).card:RR)*budget y<=K*i

lemma budget_pos (y:NN):0<budget y:=by
 unfold budget
 positivity

lemma thin_recip {D:FS NN} {y:NN} {K:RR}
  (hy:1<=y) (hD:∀d∈D,1<=d∧d<=y)
  (hc:Thin D y K):recip D<=K:=by
 have hp:=budget_pos y
 have h:∀i:NN,1<=i->i<=y->
   ((D.filter (·<=i)).card:RR)<=K/budget y*i:=by
  intro i hi hi'
  rw[divMul,leDiv hp]
  exact hc i hi hi'
 simpa only[div_mul_cancel₀ _ hp.ne'] using recip_bound hy hD h

structure RoughEstimates (T:Set NN) (n z y:NN) (Q K:RR):Prop where
 y_pos:1<=y
 K_pos:0<K
 Q_large:u n^6<=Q
 pool_lower:4*Q<=((pool n z).card:RR)
 middle_upper:((middle n z y).card:RR)<=Q
 small_upper:Thin ((small z y).erase 1) y (K-1)
 marked_upper:Thin (marked T (small z y)) y (1/K)
 fibre_upper:∀d∈small z y,((fibre n z d).card:RR)<=Q*K/d
 marked_fibre:∀d∈small z y,((marked T (fibre n z d)).card:RR)<=Q/K/d

lemma mass_of_rough {T:Set NN} {n z y:NN} {Q K:RR}
  (h:RoughEstimates T n z y Q K):
  u n^6<=((band T n (5*u n^8)).card:RR):=by
 let D:=small z y
 let E:=marked T D
 let A:=band T n (5*u n^8)
 let B:=middle n z y
 let C:=cover E (fibre n z)
 let F:=cover D (fun d=>marked T (fibre n z d))
 have hK:=h.K_pos
 have hQ:0<=Q:=leT (by positivity) h.Q_large
 have hd:∀d∈D,1<=d∧d<=y:=
  fun d hi=>inIcc.mp (memF.mp hi).1
 have he:E⊆D:=filtSub _ _
 have hD:recip D<=K:=by
  have hu:=thin_recip (D:=D.erase 1) h.y_pos
   (fun d hi=>hd d (mem_of_mem_erase hi)) h.small_upper
  have h1:1∈D:=by
   refine memF.mpr ⟨inIcc.mpr ⟨leR,h.y_pos⟩,Nat.one_pos,?_⟩
   intro p hp hdv
   exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one hdv))
  have he1:recip (D.erase 1)+1=recip D:=by
   simpa only[recip,cast1,div_one] using
    (sum_erase_add _ (fun d:NN=>1/(d:RR)) h1)
  linarith only[he1,hu]
 have hE:=thin_recip (D:=E) h.y_pos (fun d hi=>hd _ (he hi)) h.marked_upper
 have hC:(C.card:RR)<=Q:=by
  calc
   _<=Q*K*recip E:=cover_bound (fun d hi=>h.fibre_upper d (he hi))
   _<=Q*K*(1/K):=mulL hE (by positivity)
   _=Q:=by field_simp
 have hF:(F.card:RR)<=Q:=by
  calc
   _<=Q/K*recip D:=cover_bound h.marked_fibre
   _<=Q/K*K:=mulL hD (by positivity)
   _=Q:=div_mul_cancel₀ _ hK.ne'
 have hs:(pool n z).card<=A.card+B.card+C.card+F.card:=by
  have h₀:(pool n z).card<=(A∪B∪C∪F).card:=
   cardLe (split_bad T n z y)
  have h₁:=card_union_le A B
  have h₂:=card_union_le (A∪B) C
  have h₃:=card_union_le (A∪B∪C) F
  omega
 have hs':((pool n z).card:RR)<=(A.card:RR)+B.card+C.card+F.card:=by
  exact_mod_cast hs
 have hm:(B.card:RR)<=Q:=h.middle_upper
 change _<=(A.card:RR)
 linarith only[hs',hC,hF,h.pool_lower,hm,h.Q_large]

end A397051Transfer

-- A397051/Hyperbola.lean
namespace A397051Transfer
open Salt.ExpSum

lemma reciprocal_difference (Y:RR) {m:NN} (hm:0< m):
  (Y/((m+1+1:NN):RR)-Y/((m+1:NN):RR))-
   (Y/((m+1:NN):RR)-Y/(m:RR))=
  2*Y/((m:RR)*((m:RR)+1)*((m:RR)+2)):=by
 have h:(0:RR)< m:=mod_cast hm
 push_cast
 rw[show (m:RR)+1+1=(m:RR)+2 by ring]
 field_simp
 ring

end A397051Transfer

-- A397051/PairBound.lean
namespace A397051Transfer

def phase (x:RR):CC:=Real.fourierChar x

@[simp] lemma phase_zero:phase 0=1:=by
 simp[phase,AddChar.map_zero_eq_one]

lemma phase_add (x y:RR):phase (x+y)=phase x*phase y:=by
 simp[phase,AddChar.map_add_eq_mul]

@[simp] lemma phase_norm (x:RR):‖phase x‖=1:=Circle.norm_coe _

lemma phase_one_iff (x:RR):phase x=1↔∃k:ZZ,x=k:=by
 rw[phase,Circle.coe_eq_one,Real.fourierChar_apply',Circle.exp_eq_one]
 constructor
 ·rintro ⟨k,hk⟩
  rw[mulC (k:RR)] at hk
  exact ⟨k,mul_left_cancel₀ (by positivity:2*Real.pi≠0) hk⟩
 ·rintro ⟨k,rfl⟩
  exact ⟨k,mulC _ _⟩

def delta (x:RR):RR:=‖1-phase x‖
lemma delta_nonneg (x:RR):0<=delta x:=normNN _

lemma delta_two (x:RR):delta x<=2:=by
 unfold delta
 simpa[one_add_one_eq_two] using normSub (1:CC) (phase x)

lemma delta_diff (x y:RR):delta (x-y)<=delta x+delta y:=by
 have he:(1-phase (x-y))*phase y=phase y-phase x:=by
  rw[sub_mul,oneM,←phase_add,sub_add_cancel]
 unfold delta
 calc
  _=‖(1-phase (x-y))*phase y‖:=by rw[normM,phase_norm,mul1]
  _=‖phase y-phase x‖:=by rw[he]
  _<=‖phase y-1‖+‖1-phase x‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
  _=_:=by rw[norm_sub_rev (phase y),add_comm]

lemma delta_nat (x:RR) (n:NN):delta ((n:RR)*x)<=n*delta x:=by
 induction n with
 |zero=>simp[delta]
 |succ n ih=>
  have h':=delta_diff ((n:RR)*x) (-x)
  have he:delta (-x)<=delta x:=by
   simpa[show delta 0=0 by simp[delta]] using delta_diff 0 x
  rw[show (n:RR)*x- -x=((n:RR)+1)*x by ring] at h'
  push_cast
  linarith only[he,h',ih]

def kernel10 (x:RR):CC:=∑d∈rng 10,phase (x*d)

lemma kernel_loss (x:RR):‖kernel10 x‖<=10-delta x^2/4:=by
 have hpar:=parallelogram_law_with_norm RR (1:CC) (phase x)
 rw[norm_one,phase_norm] at hpar
 have hsmall:‖1+phase x‖<=2-delta x^2/4:=by
  unfold delta
  linarith only[hpar,sqNN (‖1+phase x‖-2)]
 have hrest:‖∑i∈rng 8,phase (x*((2+i:NN):RR))‖<=8:=
  (normSum _ _).trans (by simp)
 unfold kernel10
 rw[show (10:NN)=2+8 by decide,sumRA]
 have hfirst:∑d∈rng 2,phase (x*d)=1+phase x:=by
  simp[sumSucc]
 rw[hfirst]
 exact (normAdd _ _).trans (by linarith only[hsmall,hrest])

lemma kernel_le (x:RR):‖kernel10 x‖<=10:=
 (kernel_loss x).trans (by linarith only[sqNN (delta x)])

def contraction (θ:RR):RR:=1-delta (9*θ)^2/16000

lemma contraction_pos (θ:RR):0<contraction θ:=by
 unfold contraction
 nlinarith[delta_nonneg (9*θ),delta_two (9*θ)]

lemma contraction_lt_one {θ:RR} (hθ:¬ ∃k:ZZ,9*θ=k):
  contraction θ<1:=by
 have hn:phase (9*θ)≠1:=mt (phase_one_iff _).mp hθ
 have hd:0<delta (9*θ):=norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
 unfold contraction
 linarith[sq_pos_of_pos hd]

lemma kernel_pair (θ t:RR):
  ‖kernel10 (θ+t)‖*‖kernel10 (θ+10*t)‖<=100*contraction θ:=by
 let a:=θ+t
 let b:=θ+10*t
 have hd:delta (9*θ)<=10*delta a+delta b:=by
  have h:=delta_diff (10*a) b
  rw[show 10*a-b=9*θ by unfold a b;ring] at h
  have hn:delta (10*a)<=10*delta a:=by
   simpa using delta_nat a 10
  exact h.trans (by gcongr)
 have hd':=powL (delta_nonneg _) hd 2
 have h₁:=mulL (kernel_le b) (normNN (kernel10 a))
 have h₂:=mulR (kernel_le a) (normNN (kernel10 b))
 change ‖kernel10 a‖*‖kernel10 b‖<=_
 unfold contraction
 linarith only[hd',sqNN (10*delta a-delta b),sqNN (delta b),
  kernel_loss a,kernel_loss b,h₁,h₂]
end A397051Transfer

-- A397051/Block.lean
namespace A397051Transfer

def block (h w:NN) (θ t:RR):CC:=
 ∑m∈rng (10^h),phase (θ*ds (10^h*w+m)+t*(10^h*w+m:NN))

private lemma decade (f:NN->CC) (N:NN):
  ∑m∈rng (10*N),f m=∑m∈rng N,∑d∈rng 10,f (10*m+d):=by
 induction N with
 |zero=>simp
 |succ N ih=>rw[Nat.mul_succ,sumRA,ih,sumSucc _ N]

private lemma last_digit (m d:NN) (hd:d<10):ds (10*m+d)=ds m+d:=by
 by_cases h:d≠0∨m≠0
 ·unfold ds
  rw[Nat.add_comm,Nat.digits_add 10 (by decide) _ _ hd h,List.sum_cons,Nat.add_comm]
 push Not at h
 simp[h.1,h.2]

lemma block_zero (w:NN) (θ t:RR):
  block 0 w θ t=phase (θ*ds w+t*w):=by simp[block]

lemma block_step (h w:NN) (θ t:RR):
  block (h+1) w θ t=block h w θ (10*t)*kernel10 (θ+t):=by
 unfold block kernel10
 rw[pow_succ',decade,sumM]
 refine sumEq rfl ?_
 intro m _
 rw[mulS]
 refine sumEq rfl ?_
 intro d hd
 rw[show 10*10^h*w+(10*m+d)=10*(10^h*w+m)+d by ring,
  last_digit _ _ (memR.mp hd),←phase_add]
 push_cast
 congr 1
 ring

lemma block_product (h w:NN) (θ t:RR):
  block h w θ t=
   phase (θ*ds w+(10:RR)^h*t*w)*
    ∏i∈rng h,kernel10 (θ+(10:RR)^i*t):=by
 induction h generalizing t with
 |zero=>simp[block_zero]
 |succ h ih=>
  rw[block_step,ih,prod_range_succ']
  simp_rw[pow_succ,mulA]
  simp

lemma block_halves (h w:NN) (θ t:RR):
  block (h+h) w θ t=phase (θ*ds w+(10:RR)^(h+h)*t*w)*
   (block h 0 θ t*block h 0 θ ((10:RR)^h*t)):=by
 rw[block_product,block_product,block_product,prod_range_add]
 simp only[cast0,mul_zero,add_zero,ds,Nat.digits_zero,List.sum_nil,phase_zero,
  oneM,powA]
 congr 2
 apply prod_congr rfl
 intro i _
 congr 1
 ring

lemma block_bound (h w:NN) (θ t:RR):
  ‖block h w θ t‖<=(10:RR)^h*contraction θ^(h/2):=by
 induction h using Nat.strong_induction_on generalizing t with
 |h h ih=>
  match h with
  |0=>simp[block_zero]
  |1=>
   rw[block_step,block_zero,normM,phase_norm,oneM]
   simpa using kernel_le (θ+t)
  |k+2=>
   rw[block_step,block_step,normM,normM,mulA]
   have hb:=ih k (by omega) (10*(10*t))
   have hpair:=kernel_pair θ t
   rw[mulC ‖kernel10 (θ+10*t)‖]
   refine (mulLe hb hpair (by positivity)
    (mulNN (by positivity) (pow_nonneg (contraction_pos θ).le _))).trans ?_
   rw[show (k+2)/2=k/2+1 by omega,powA,pow_succ (contraction θ)]
   exact eqLe (by ring)

lemma block_even_bound (h w:NN) (θ t:RR):
  ‖block (h+h) w θ t‖/(10:RR)^(h+h)<=contraction θ^h:=by
 rw[divLe (by positivity),mulC]
 simpa only[show (h+h)/2=h by omega] using block_bound (h+h) w θ t

end A397051Transfer

-- A397051/DigitalSaving.lean
namespace A397051Transfer

lemma phase_pow (x:RR) (n:NN):phase x^n=phase (x*n):=by
 induction n with
 |zero=>simp
 |succ n ih=>rw[pow_succ,ih,castS,mul_add,mul1,phase_add]

lemma digit_resonance {θ:RR} (hθ:∃k:ZZ,9*θ=k) (t:RR) (m:NN):
  phase (θ*ds m+t*m)=phase ((θ+t)*m):=by
 have ⟨k,hk⟩:=hθ
 have ⟨b,hb⟩:=(Nat.modEq_nine_digits_sum m).dvd
 have he:(ds m:RR)-m=9*b:=by unfold ds;exact_mod_cast hb
 have hphase:phase ((θ*ds m+t*m)-(θ+t)*m)=1:=by
  apply (phase_one_iff _).mpr
  refine ⟨k*b,?_⟩
  push_cast
  rw[←hk]
  linarith only[congrArg (fun y:RR=>θ*y) he]
 have hh:=congrArg (fun z:CC=>z*phase ((θ+t)*m)) hphase
 simpa only[←phase_add,sub_add_cancel,oneM] using hh

lemma resonant_geom {θ:RR} (hθ:∃k:ZZ,9*θ=k) (t:RR) (h w:NN):
  block h w θ t=phase ((θ+t)*(10^h*w:NN))*
   ∑j∈rng (10^h),phase (θ+t)^j:=by
 unfold block
 rw[mulS]
 refine sumEq rfl ?_
 intro m _
 rw[digit_resonance hθ,phase_pow,castA,mul_add,phase_add]

lemma resonant_bound {θ t:RR} (hθ:∃k:ZZ,9*θ=k)
  (hne:¬ ∃k:ZZ,θ+t=k) {r:NN} (hr:0<r) (hper:∃a:ZZ,t*r=a)
  (h w:NN):‖block h w θ t‖<=9*(r:RR):=by
 have hu:phase (θ+t)≠1:=mt (phase_one_iff _).mp hne
 rw[resonant_geom hθ,normM,phase_norm,oneM]
 have hp:phase (θ+t)^(9*r)=1:=by
  rw[phase_pow,phase_one_iff]
  have ⟨a,ha⟩:=hper
  have ⟨b,hb⟩:=hθ
  refine ⟨b*r+9*a,?_⟩
  push_cast
  rw[←hb,←ha]
  ring
 rw[geom_sum_eq hu,pow_eq_pow_mod (10^h) hp,←geom_sum_eq hu]
 have hr':(0:NN)<9*r:=by omega
 apply leT (normSum _ _)
 simp only[normP,phase_norm,one_pow,sumK,cardR,nsmulEq,mul1]
 exact_mod_cast (modLt (10^h) hr').le
end A397051Transfer

-- A397051/SmallDenominator.lean
namespace A397051Transfer

lemma no_cancel {θ t:RR} {r:NN} (hr:r.Coprime 9)
  (hθ:∃k:ZZ,9*θ=k) (ht:∃k:ZZ,t*r=k)
  (hn:¬ ((∃k:ZZ,θ=k)∧∃k:ZZ,t=k)):
  ¬ ∃k:ZZ,θ+t=k:=by
 rintro ⟨k,hk⟩
 have ⟨a,ha⟩:=hθ
 have ⟨b,hb⟩:=ht
 have h9:t*9=↑(9*k-a:ZZ):=by push_cast;linarith
 have hbez:(1:RR)=(r:RR)*↑(Nat.gcdA r 9)+9*↑(Nat.gcdB r 9):=by
  have h:=Nat.gcd_eq_gcd_ab r 9
  rw[hr.gcd_eq_one] at h
  exact_mod_cast h
 let q:=b*Nat.gcdA r 9+(9*k-a)*Nat.gcdB r 9
 have hq:t=(q:RR):=by
  unfold q
  rw[Int.cast_add,Int.cast_mul,Int.cast_mul (9*k-a),←hb,←h9]
  linear_combination t*hbez
 apply hn
 refine ⟨⟨k-q,?_⟩,⟨q,hq⟩⟩
 rw[Int.cast_sub]
 linarith only[hk,hq]

lemma small_denominator (θ:RR) (A B:NN):
  ∀ᶠh:NN in topF,∀(r w:NN) (t:RR),0<r->r<=h^B->r.Coprime 9->
   (∃a:ZZ,t*r=a)->(¬ ((∃k:ZZ,θ=k)∧∃k:ZZ,t=k))->
   (h:RR)^A*‖block (h+h) w θ t‖<=(10:RR)^(h+h):=by
 by_cases he:∃k:ZZ,9*θ=k
 ·have hz:=(tendsto_pow_const_mul_const_pow_of_lt_one (A+B)
    (by norm_num:(0:RR)<=(100:RR)⁻¹) (by norm_num)).const_mul 9
  rw[mul_zero] at hz
  filter_upwards[hz.eventually_le_const (by norm_num:(0:RR)<1)] with h hh
  intro r w t hr hsmall h9 ht hn
  have hs:=resonant_bound he (no_cancel h9 he ht hn) hr ht (h+h) w
  have hs':(r:RR)<=(h:RR)^B:=mod_cast hsmall
  change 9*((h:RR)^(A+B)*(100⁻¹:RR)^h)<=1 at hh
  rw[inv_pow,←mulA,←divEq,divLe (by positivity),oneM] at hh
  calc
   _<=(h:RR)^A*(9*(h:RR)^B):=mulL
     (hs.trans (by gcongr)) (by positivity)
   _=9*(h:RR)^(A+B):=by rw[powA];ring
   _<=(100:RR)^h:=hh
   _=_:=by rw[show (100:RR)=10^2 by norm_num,←powM,two_mul]
 ·have hz:=tendsto_pow_const_mul_const_pow_of_lt_one A
   (contraction_pos θ).le (contraction_lt_one he)
  filter_upwards[hz.eventually_le_const (by norm_num:(0:RR)<1)] with h hh
  intro r w t _ _ _ _ _
  have hu:=(divLe (by positivity:0<(10:RR)^(h+h))).mp
   (block_even_bound h w θ t)
  calc
   _<=(h:RR)^A*(contraction θ^h*10^(h+h)):=
    mulL hu (by positivity)
   _<=_:=by rw[←mulA];exact mulLe1 (by positivity) hh

lemma fixed_modulus_small (Q A B:NN):
  ∀ᶠh:NN in topF,∀j∈rng Q,∀(r w:NN) (t:RR),
   0<r->r<=h^B->r.Coprime 9->(∃a:ZZ,t*r=a)->
   (¬ ((∃k:ZZ,(j:RR)/Q=k)∧∃k:ZZ,t=k))->
   (h:RR)^A*‖block (h+h) w (j/Q) t‖<=(10:RR)^(h+h):=by
 apply (Finset.eventually_all (rng Q)).mpr
 intro j _
 exact small_denominator ((j:RR)/Q) A B
end A397051Transfer

-- A397051/SmallSum.lean
namespace A397051Transfer

private lemma integral_fraction {a b:NN} (hab:a<b)
  (he:∃k:ZZ,(a:RR)/b=k):a=0:=by
 have ⟨k,hk⟩:=he
 have hb:0<(b:RR):=mod_cast (by omega:0<b)
 have hk₁:0<=(k:RR):=by rw[←hk];positivity
 have hk₂:(k:RR)<1:=by
  rw[←hk,div_lt_one hb]
  exact_mod_cast hab
 have h₁:(0:ZZ)<=k:=mod_cast hk₁
 have h₂:k<(1:ZZ):=mod_cast hk₂
 rw[show k=0 by omega,Int.cast_zero,div_eq_iff hb.ne',zero_mul] at hk
 exact_mod_cast hk

def smallPairs (h B j:NN):FS (NN×NN):=
 (Icc 1 (h^B) ×ˢ rng (h^B)).filter
  (fun ra=>ra.2<ra.1∧ra.1.Coprime 9∧(j≠0∨ra.2≠0))

lemma small_sum (Q A B:NN):
  ∀ᶠh:NN in topF,∀j∈rng Q,∀w:NN,
   (h:RR)^A*(harmonic (10^(h+h)):RR)*
   ∑ra∈smallPairs h B j,‖block (h+h) w (j/Q) (ra.2/ra.1)‖<=
   (1+2*log 10)*(10:RR)^(h+h):=by
 filter_upwards[fixed_modulus_small Q (A+1+2*B) B,evGe 1] with h hs hh
 intro j hj w
 have hp:(1:RR)<=h:=mod_cast hh
 have h0:0<(h:RR):=by linarith
 let S:=smallPairs h B j
 let f:=fun ra:NN×NN=>‖block (h+h) w (j/Q) (ra.2/ra.1)‖
 have hc:S.card<=h^(2*B):=by
  apply (card_filter_le _ _).trans
  rw[card_product,cardR,nCard,two_mul,powA]
  simp
 have hsum:(h:RR)^(A+1+2*B)*∑ra∈S,f ra<=
   (h:RR)^(2*B)*(10:RR)^(h+h):=by
  rw[mulS]
  calc
   _<=∑_∈S,(10:RR)^(h+h):=by
    apply sumLe
    rintro ⟨r,a⟩ hmem
    have ⟨hr,har,h9,hne⟩:=memF.mp hmem
    have ⟨hr1,hr2⟩:=inIcc.mp (mem_product.mp hr).1
    have hr':(0:RR)<r:=mod_cast hr1
    apply hs j hj r w (a/(r:RR)) hr1 hr2 h9
    ·exact ⟨a,by rw[div_mul_cancel₀ _ hr'.ne'];norm_cast⟩
    ·rintro ⟨hj',ha'⟩
     exact hne.elim (fun h=>h (integral_fraction (memR.mp hj) hj'))
      (fun h=>h (integral_fraction har ha'))
   _<=_:=by
    rw[sumK,nsmulEq]
    exact mulR (mod_cast hc) (by positivity)
 rw[powA,mul_right_comm] at hsum
 have hs':=leMulL (show (h:RR)^(2*B)*
   ((h:RR)^(A+1)*∑ra∈S,f ra)<=(h:RR)^(2*B)*(10:RR)^(h+h) from
   (by rw[mulC ((h:RR)^(2*B))];exact hsum))
   (by positivity:(0:RR)<(h:RR)^(2*B))
 have H:(harmonic (10^(h+h)):RR)<=(1+2*log 10)*h:=by
  have hH:=harmonic_le_one_add_log (10^(h+h))
  rw[castP,nCast,logP,castA] at hH
  linarith
 change (h:RR)^A*(harmonic (10^(h+h)):RR)*(∑ra∈S,f ra)<=_
 have hf:0<=∑ra∈S,f ra:=sum_nonneg (fun _ _=>normNN _)
 have hL:=log_pos (by norm_num:(1:RR)<10)
 calc
  _<=(h:RR)^A*((1+2*log 10)*h)*(∑ra∈S,f ra):=
   mulR (mulL H (by positivity)) hf
  _=(1+2*log 10)*((h:RR)^(A+1)*∑ra∈S,f ra):=by ring
  _<=_:=mulL hs' (by positivity)
end A397051Transfer

-- A397051/FiniteBessel.lean
namespace A397051Transfer
open scoped ComplexConjugate
variable {ι κ:Type*}

private lemma cauchy_card (A:FS ι) (f:ι->RR):
  (∑i∈A,f i)^2<=(A.card:RR)*∑i∈A,f i^2:=by
 simpa using (sum_mul_sq_le_sq_mul_sq A (fun _=>(1:RR)) f)

lemma energy_repr (A:FS ι) (f:ι->CC):
  ∑i∈A,‖f i‖^2=‖∑i∈A,f i*conj (f i)‖:=by
 simp only[mulConj,normSqEq,←cSum,
  normR]
 exact (Real.norm_of_nonneg (by positivity)).symm

lemma gram_bound [DecidableEq ι] {A:FS ι} {V:FS κ}
  (F:ι->κ->CC) (b:ι->CC) {B:RR} (hB:0<=B)
  (hgram:∀i∈A,∀j∈A,‖∑m∈V,F i m*conj (F j m)‖<=
   B+if i=j then (V.card:RR) else 0):
  ∑m∈V,‖∑i∈A,b i*F i m‖^2<=
  ((V.card:RR)+A.card*B)*∑i∈A,‖b i‖^2:=by
 let G:=fun i j=>∑m∈V,F i m*conj (F j m)
 let f:=fun m=>∑i∈A,b i*F i m
 have eq:∑m∈V,f m*conj (f m)=
   ∑i∈A,∑j∈A,(b i*conj (b j))*G i j:=by
  simp only[f,map_sum,map_mul,sum_mul_sum]
  simp only[G,mulS]
  rw[sumC]
  refine sumEq rfl (fun i _=>?_)
  rw[sumC]
  refine sumEq rfl (fun j _=>sumEq rfl (fun m _=>?_))
  ring
 have row (i:ι) (hi:i∈A):‖∑j∈A,(b i*conj (b j))*G i j‖<=
   (∑j∈A,‖b i‖*‖b j‖*B)+‖b i‖^2*(V.card:RR):=by
  apply leT (normSum _ _)
  calc
   _<=∑j∈A,(‖b i‖*‖b j‖*B+if i=j then ‖b i‖^2*(V.card:RR) else 0):=by
    refine sumLe (fun j hj=>?_)
    rw[normM,normM,normConj]
    refine (mulL (hgram i hi j hj) (by positivity)).trans ?_
    by_cases h:i=j
    ·subst j
     simp only[if_true]
     exact eqLe (by ring)
    ·simp[h]
   _=_:=by rw[sumAdd];simp[hi]
 have hr:=(normSum A (fun i=>∑j∈A,(b i*conj (b j))*G i j)).trans
   (sumLe row)
 rw[energy_repr V f,eq]
 refine hr.trans ?_
 rw[sumAdd]
 simp_rw[←sumM]
 rw[←sum_mul_sum,←sq]
 have hc:=mulR (cauchy_card A (fun i=>‖b i‖)) hB
 linarith only[hc]

lemma finite_bessel [DecidableEq ι] {A:FS ι} {V:FS κ}
  (F:ι->κ->CC) (f:κ->CC) {B:RR} (hB:0<=B)
  (hgram:∀i∈A,∀j∈A,‖∑m∈V,F i m*conj (F j m)‖<=
   B+if i=j then (V.card:RR) else 0) (hf:∀m∈V,‖f m‖<=1):
  ∑i∈A,‖∑m∈V,f m*F i m‖^2<=
   (V.card:RR)*(V.card+A.card*B):=by
 let c:=fun i=>∑m∈V,f m*F i m
 let K:=∑i∈A,‖c i‖^2
 let g:=fun m=>∑i∈A,conj (c i)*F i m
 have heq:∑i∈A,c i*conj (c i)=∑m∈V,f m*g m:=by
  simp only[c,g,sumM,mulS]
  rw[sumC]
  refine sumEq rfl (fun i _=>sumEq rfl (fun _ _=>?_))
  ring
 have hK:K<=∑m∈V,‖g m‖:=by
  rw[show K=_ from energy_repr A c,heq]
  refine (normSum _ _).trans (sumLe (fun m hm=>?_))
  rw[normM]
  exact mulLe1 (normNN _) (hf m hm)
 have hg:∑m∈V,‖g m‖^2<=((V.card:RR)+A.card*B)*K:=by
  simpa only[g,K,normConj] using gram_bound F (fun i=>conj (c i)) hB hgram
 have hk0:0<=K:=by unfold K;positivity
 have hsq:K^2<=(V.card:RR)*((V.card+A.card*B)*K):=
  (powL hk0 hK 2).trans
   ((cauchy_card V (fun m=>‖g m‖)).trans (mulL hg (by positivity)))
 change K<=_
 by_cases h:K=0
 ·rw[h];positivity
 have hp:=lt_of_le_of_ne hk0 (Ne.symm h)
 rw[sq,←mulA] at hsq
 exact leMulR hsq hp
end A397051Transfer

-- A397051/RationalPhases.lean
namespace A397051Transfer
open scoped ComplexConjugate

def reduced (D:NN):FS (NN×NN):=
 (Icc 1 D ×ˢ rng D).filter
  fun x=>x.2<x.1∧x.1.Coprime 30∧x.1.Coprime x.2

lemma mem_reduced {D:NN} {x:NN×NN}:
  x∈reduced D↔x.1<=D∧x.2<x.1∧x.1.Coprime 30∧x.1.Coprime x.2:=by
 simp only[reduced,memF,mem_product,memR,inIcc]
 grind

lemma card_reduced (D:NN):(reduced D).card<=D^2:=by
 apply (card_filter_le _ _).trans
 rw[card_product,nCard,cardR,sq]
 simp

def ratPhase (x:NN×NN):RR:=(x.2:RR)/x.1

private lemma twomults {x:RR} {M N:NN} (hc:M.Coprime N)
  (hm:∃a:ZZ,(M:RR)*x=a) (hn:∃b:ZZ,(N:RR)*x=b):
  ∃k:ZZ,x=k:=by
 have ⟨a,ha⟩:=hm
 have ⟨b,hb⟩:=hn
 have hbez:(1:RR)=(M:RR)*↑(Nat.gcdA M N)+(N:RR)*↑(Nat.gcdB M N):=by
  have h:=Nat.gcd_eq_gcd_ab M N
  rw[hc.gcd_eq_one] at h
  exact_mod_cast h
 refine ⟨a*Nat.gcdA M N+b*Nat.gcdB M N,?_⟩
 push_cast
 rw[←ha,←hb]
 linear_combination x*hbez

lemma reduced_period {D:NN} {x y:NN×NN} (hx:x∈reduced D) (hy:y∈reduced D):
  ∃k:ZZ,((x.1*y.1:NN):RR)*(ratPhase x-ratPhase y)=k:=by
 have hp:(0:RR)<x.1:=mod_cast (nPos (mem_reduced.mp hx).2.1)
 have hq:(0:RR)<y.1:=mod_cast (nPos (mem_reduced.mp hy).2.1)
 refine ⟨(x.2:ZZ)*y.1-(y.2:ZZ)*x.1,?_⟩
 unfold ratPhase
 push_cast
 field_simp

lemma reduced_unique {D:NN} {x y:NN×NN} (hx:x∈reduced D) (hy:y∈reduced D)
  (he:ratPhase x=ratPhase y):x=y:=by
 have ⟨_,hx,hx30,hxa⟩:=mem_reduced.mp hx
 have ⟨_,hy,hy30,hya⟩:=mem_reduced.mp hy
 have hp:(0:RR)<x.1:=mod_cast nPos hx
 have hq:(0:RR)<y.1:=mod_cast nPos hy
 unfold ratPhase at he
 rw[div_eq_div_iff hp.ne' hq.ne'] at he
 have h:x.2*y.1=y.2*x.1:=mod_cast he
 have h₁:x.1∣y.1:=hxa.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left _ _)
 have h₂:y.1∣x.1:=hya.dvd_of_dvd_mul_left (h ▸ dvd_mul_left _ _)
 have hd:=Nat.dvd_antisymm h₁ h₂
 rw[hd] at h
 exact Prod.ext hd (Nat.eq_of_mul_eq_mul_right (nPos hy) h)

lemma distinct_mod_one {D M:NN} {x y:NN×NN} (hx:x∈reduced D)
  (hy:y∈reduced D) (hc:M.Coprime (x.1*y.1)) (hne:x≠y):
  ¬ ∃k:ZZ,(M:RR)*(ratPhase x-ratPhase y)=k:=by
 intro h
 have ⟨k,hk⟩:=twomults hc h (reduced_period hx hy)
 have ht:∀a∈reduced D,0<=ratPhase a∧ratPhase a<1:=by
  intro a ha
  have hlt:=(mem_reduced.mp ha).2.1
  have hp:(0:RR)<a.1:=mod_cast nPos hlt
  exact ⟨by unfold ratPhase;positivity,(div_lt_one hp).mpr (mod_cast hlt)⟩
 have h1:(-1:RR)<k:=by linarith[ht x hx,ht y hy]
 have h2:(k:RR)<1:=by linarith[ht x hx,ht y hy]
 have h1':(-1:ZZ)<k:=mod_cast h1
 have h2':k<1:=mod_cast h2
 rw[show k=0 by omega,Int.cast_zero] at hk
 exact hne (reduced_unique hx hy (sub_eq_zero.mp hk))

lemma phase_sub (x y:RR):phase (x-y)=phase x*conj (phase y):=by
 rw[sub_eq_add_neg,phase_add]
 simp only[phase,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma geom_period {x:RR} {r:NN} (hr:0<r) (h:∃k:ZZ,(r:RR)*x=k)
  (hn:¬ ∃k:ZZ,x=k) (N:NN):
  ‖∑m∈rng N,phase (x*m)‖<=(r:RR):=by
 have hne:phase x≠1:=mt (phase_one_iff x).mp hn
 have he:phase x^r=1:=by rw[phase_pow,phase_one_iff,mulC];exact h
 simp_rw[←phase_pow]
 rw[geom_sum_eq hne,pow_eq_pow_mod N he,←geom_sum_eq hne]
 apply leT (normSum _ _)
 simp only[normP,phase_norm,one_pow,sumK,cardR,nsmulEq,mul1]
 exact_mod_cast (modLt N hr).le

def twister (M:NN) (x:NN×NN) (m:NN):=phase (M*ratPhase x*m)

lemma rational_gram {D M:NN} (N:NN) {x y:NN×NN}
  (hx:x∈reduced D) (hy:y∈reduced D) (hc:M.Coprime (x.1*y.1)):
  ‖∑m∈rng N,twister M x m*conj (twister M y m)‖<=
   (D:RR)^2+if x=y then ((rng N).card:RR) else 0:=by
 by_cases he:x=y
 ·subst y
  rw[if_pos rfl]
  refine (normSum _ _).trans ?_
  simp only[normM,normConj,twister,phase_norm,mul1,sumK,nsmulEq]
  exact leAddL (sqNN _)
 rw[if_neg he,add_zero]
 have hi:∃k:ZZ,((x.1*y.1:NN):RR)*(M*(ratPhase x-ratPhase y))=k:=by
  have ⟨k,hk⟩:=reduced_period hx hy
  refine ⟨M*k,?_⟩
  rw[Int.cast_mul,Int.cast_natCast,←hk]
  ring
 have hp:=nMulPos (nPos (mem_reduced.mp hx).2.1)
   (nPos (mem_reduced.mp hy).2.1)
 have hs:(x.1*y.1:NN)<=D^2:=by
  rw[sq]
  exact nMulLe (mem_reduced.mp hx).1 (mem_reduced.mp hy).1
 simp only[twister,←phase_sub,←sub_mul,←mul_sub]
 exact (geom_period hp hi (distinct_mod_one hx hy hc he) N).trans (mod_cast hs)
end A397051Transfer

-- A397051/LargeSieve.lean
namespace A397051Transfer

lemma rational_large_sieve {D h:NN} (hD:D^4<=10^h) (θ:RR) (l:NN):
  ∑x∈reduced D,‖block h 0 θ ((10:RR)^l*ratPhase x)‖^2<=
   2*(10:RR)^(h+h):=by
 let f:=fun m:NN=>phase (θ*ds m)
 have hgram:∀x∈reduced D,∀y∈reduced D,
   ‖∑m∈rng (10^h),twister (10^l) x m*(starRingEnd CC) (twister (10^l) y m)‖<=
    (D:RR)^2+if x=y then ((rng (10^h)).card:RR) else 0:=by
  intro x hx y hy
  apply rational_gram _ hx hy
  have cop (a:NN×NN) (ha:a∈reduced D):(10:NN).Coprime a.1:=
   ((mem_reduced.mp ha).2.2.1.of_dvd_right (by decide:(10:NN)∣30)).symm
  exact ((cop _ hx).mul_right (cop _ hy)).pow_left _
 have H:=finite_bessel (twister (10^l)) f (sqNN _) hgram
  (fun _ _=>(phase_norm _).le)
 have id (x:NN×NN):block h 0 θ ((10:RR)^l*ratPhase x)=
   ∑m∈rng (10^h),f m*twister (10^l) x m:=by
  simp only[block,f,twister,phase_add,mul_zero,zero_add,castP,nCast]
 simp_rw[id]
 refine H.trans ?_
 rw[cardR]
 push_cast
 have hAux:((reduced D).card:RR)*(D:RR)^2<=(10:RR)^h:=by
  have hs:(reduced D).card*D^2<=10^h:=by
   calc
    _<=D^2*D^2:=nMulR _ (card_reduced D)
    _=D^4:=by ring
    _<=_:=hD
  exact_mod_cast hs
 rw[powA]
 linarith only[mulL hAux (by positivity:0<=(10:RR)^h)]

lemma paired_large_sieve {D h:NN} (hD:D^4<=10^h) (w:NN) (θ:RR):
  ∑x∈reduced D,‖block (h+h) w θ (ratPhase x)‖<=2*(10:RR)^(h+h):=by
 have H₀:=rational_large_sieve hD θ 0
 simp only[pow_zero,oneM] at H₀
 have H₁:=rational_large_sieve hD θ h
 let g:=fun x=>‖block h 0 θ (ratPhase x)‖
 let k:=fun x=>‖block h 0 θ ((10:RR)^h*ratPhase x)‖
 have hi:2*∑x∈reduced D,‖block (h+h) w θ (ratPhase x)‖<=
   ∑x∈reduced D,(g x^2+k x^2):=by
  rw[mulS]
  refine sumLe (fun x _=>?_)
  rw[block_halves,normM,phase_norm,oneM,normM]
  change 2*(g x*k x)<=_
  linarith only[sqNN (g x-k x)]
 rw[sumAdd] at hi
 change (∑x∈reduced D,g x^2)<=_ at H₀
 change (∑x∈reduced D,k x^2)<=_ at H₁
 linarith only[hi,H₀,H₁]

def highDen (h D A:NN):=(reduced D).filter fun x=>h^(A+1)<x.1

lemma large_denominator_sum {D h:NN} (hD:D^4<=10^h) (hh:1<=h)
  (A w:NN) (θ:RR):
  (h:RR)^A*(harmonic (10^(h+h)):RR)*
   ∑x∈highDen h D A,‖block (h+h) w θ (ratPhase x)‖/x.1<=
   2*(1+2*log 10)*(10:RR)^(h+h):=by
 let F:=fun x=>‖block (h+h) w θ (ratPhase x)‖
 have H:(harmonic (10^(h+h)):RR)<=(1+2*log 10)*h:=by
  have hH:=harmonic_le_one_add_log (10^(h+h))
  rw[castP,nCast,logP,castA] at hH
  linarith[show (1:RR)<=h by exact_mod_cast hh]
 have h₁:(h:RR)^(A+1)*∑x∈highDen h D A,F x/x.1<=2*(10:RR)^(h+h):=by
  rw[mulS]
  calc
   _<=∑x∈highDen h D A,F x:=by
    refine sumLe (fun x hx=>?_)
    have hlt:=(memF.mp hx).2
    have hp:(0:RR)<x.1:=mod_cast nPos hlt
    rw[←mulDiv,divLe hp,mulC]
    exact mulL (mod_cast hlt.le) (normNN _)
   _<=∑x∈reduced D,F x:=sumSubLe
    (filtSub _ _) (fun _ _ _=>normNN _)
   _<=_:=paired_large_sieve hD w θ
 have hp:0<log 10:=log_pos (by norm_num)
 calc
  _<=(h:RR)^A*((1+2*log 10)*h)*
    ∑x∈highDen h D A,F x/x.1:=
   mulR (mulL H (by positivity))
    (sum_nonneg (fun _ _=>divNN (normNN _) (by positivity)))
  _=(1+2*log 10)*((h:RR)^(A+1)*∑x∈highDen h D A,F x/x.1):=by ring
  _<=_:=by linarith only[mulL h₁ (by positivity:0<=1+2*log 10)]

end A397051Transfer

-- A397051/FractionSum.lean
namespace A397051Transfer

def moduli (D:NN):=(Icc 1 D).filter fun d=>d.Coprime 30
def rawPairs (D:NN):=((moduli D) ×ˢ rng D).filter fun x=>x.2<x.1

lemma sum_pairs (D:NN) (f:NN×NN->RR):
  ∑x∈rawPairs D,f x=∑d∈moduli D,∑a∈rng d,f (d,a):=by
 rw[rawPairs,sumF,sum_product]
 apply sumEq rfl
 intro d hd
 have h:d<=D:=(inIcc.mp (memF.mp hd).1).2
 have he:(rng D).filter (fun a=>a<d)=rng d:=by
  ext x
  simp only[memF,memR]
  omega
 simp only
 rw[←sumF,he]

def expandPair (p:(NN×NN)×NN):NN×NN:=(p.1.1*p.2,p.1.2*p.2)

lemma reduce_all {D N:NN} (hD:D<=N):
  rawPairs D⊆(reduced D ×ˢ Icc 1 N).image expandPair:=by
 rintro ⟨d,a⟩ h
 have ⟨hpair,ha⟩:=memF.mp h
 have ⟨hi,hc⟩:=memF.mp (mem_product.mp hpair).1
 have ⟨hd,hd'⟩:=inIcc.mp hi
 have ⟨r,b,hcop,hr,hb⟩:=Nat.exists_coprime d a
 have hdiv:r∣d:=⟨_,hr⟩
 have hrD:=(dvdLe (show 0<d from hd) hdiv).trans hd'
 have hbr:b<r:=Nat.lt_of_mul_lt_mul_right
  (show b*d.gcd a<r*d.gcd a by rw[←hb,←hr];exact ha)
 have hred:(r,b)∈reduced D:=mem_reduced.mpr ⟨hrD,hbr,hc.of_dvd_left hdiv,hcop⟩
 have hM:d.gcd a∈Icc 1 N:=
  inIcc.mpr ⟨Nat.gcd_pos_of_pos_left a hd,(Nat.gcd_le_left a hd).trans (hd'.trans hD)⟩
 exact inImg.mpr ⟨((r,b),d.gcd a),mem_product.mpr ⟨hred,hM⟩,Prod.ext hr.symm hb.symm⟩

lemma harmonic_reduction {D N:NN} (hD:D<=N) (f:NN×NN->RR)
  (hf:∀x,0<=f x)
  (hscale:∀x:NN×NN,∀m:NN,0< m->f (expandPair (x,m))=f x/m):
  ∑x∈rawPairs D,f x<=(harmonic N:RR)*∑x∈reduced D,f x:=by
 apply leT (sumSubLe (reduce_all hD) (fun x _ _=>hf x))
 apply leT (sum_image_le_of_nonneg (fun x _=>hf x))
 rw[sum_product,mulS,harmonic_eq_sum_Icc,Rat.cast_sum]
 apply sumLe
 intro x _
 rw[sumM]
 apply sumLe
 intro m hm
 rw[hscale x m (inIcc.mp hm).1,Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul]

def spectralWeight (h w Q j:NN) (x:NN×NN):RR:=
 if j=0∧x.2=0 then 0 else ‖block (h+h) w (j/Q) (ratPhase x)‖/(x.1:RR)

lemma weight_nonneg (h w Q j:NN) (x:NN×NN):0<=spectralWeight h w Q j x:=by
 unfold spectralWeight
 split<;>positivity

lemma weight_scale (h w Q j:NN) (x:NN×NN) (m:NN) (hm:0< m):
  spectralWeight h w Q j (expandPair (x,m))=spectralWeight h w Q j x/m:=by
 have hp:(m:RR)≠0:=by positivity
 have h0:x.2*m=0↔x.2=0:=by simp[hm.ne']
 have he:ratPhase (expandPair (x,m))=ratPhase x:=by
  simp only[expandPair,ratPhase,castM]
  exact mul_div_mul_right _ _ hp
 unfold spectralWeight
 rw[he]
 simp only[expandPair,h0,castM]
 split<;>simp[div_div]

end A397051Transfer

-- A397051/AllFrequencies.lean
namespace A397051Transfer

lemma low_subset (h D A j:NN):
  ((reduced D).filter fun x=>¬ h^(A+1)<x.1∧(j≠0∨x.2≠0))
   ⊆ smallPairs h (A+1) j:=by
 intro x hx
 have ⟨hr,hl,hj⟩:=memF.mp hx
 have ⟨_,ha,h30,_⟩:=mem_reduced.mp hr
 have h9:x.1.Coprime 9:=by
  have h3:=h30.of_dvd_right (by decide:3∣30)
  exact h3.pow_right 2
 exact memF.mpr ⟨mem_product.mpr
  ⟨inIcc.mpr ⟨nPos ha,not_lt.mp hl⟩,
   memR.mpr (lt_of_lt_of_le ha (not_lt.mp hl))⟩,ha,h9,hj⟩

lemma split_weights (h D A j Q w:NN):
  ∑x∈reduced D,spectralWeight h w Q j x<=
   (∑x∈smallPairs h (A+1) j,‖block (h+h) w (j/Q) (ratPhase x)‖)+
   (∑x∈highDen h D A,‖block (h+h) w (j/Q) (ratPhase x)‖/x.1):=by
 let f:=spectralWeight h w Q j
 let F:=fun x=>‖block (h+h) w (j/Q) (ratPhase x)‖
 let L:=(reduced D).filter fun x=>¬ h^(A+1)<x.1∧(j≠0∨x.2≠0)
 have hsum:∑x∈reduced D,f x=(∑x∈L,f x)+∑x∈highDen h D A,f x:=by
  unfold L highDen
  rw[sumF,sumF,←sumAdd]
  apply sumEq rfl
  intro x _
  by_cases h₁:h^(A+1)<x.1
  ·simp[h₁]
  ·by_cases h₂:j=0∧x.2=0
   ·simp[h₁,h₂.1,h₂.2,f,spectralWeight]
   ·have:j≠0∨x.2≠0:=by tauto
    simp[h₁,this]
 rw[hsum]
 apply addLe
 ·apply leT _ (sumSubLe (low_subset h D A j)
   (f:=F) (fun _ _ _=>normNN _))
  apply sumLe
  intro x hx
  have hm:=(memF.mp (low_subset h D A j hx)).1
  have hden:(1:RR)<=x.1:=mod_cast (inIcc.mp (mem_product.mp hm).1).1
  unfold f spectralWeight
  split
  ·exact normNN _
  ·exact div_le_self (normNN _) hden
 ·apply sumLe
  intro x _
  unfold f spectralWeight
  split
  ·positivity
  ·exact leR

lemma all_frequencies (Q A:NN):
  ∀ᶠh:NN in topF,∀j∈rng Q,∀D:NN,D^4<=10^h->∀w:NN,
  (h:RR)^A*(∑d∈moduli D,∑a∈rng d,spectralWeight h w Q j (d,a))<=
   3*(1+2*log 10)*(10:RR)^(h+h):=by
 filter_upwards[A397051Transfer.small_sum Q A (A+1),evGe 1] with h hs hh
 intro j hj D hD w
 have hDN:D<=10^(h+h):=by
  calc
   D<=D^4:=Nat.le_self_pow (by decide) _
   _<=10^h:=hD
   _<=_:=nPowR (by decide) (by omega)
 have H:0<=(harmonic (10^(h+h)):RR):=by
  rw[harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only[Rat.cast_inv,Rat.cast_natCast]
  positivity
 have hb:=(harmonic_reduction hDN (spectralWeight h w Q j)
  (weight_nonneg _ _ _ _) (weight_scale _ _ _ _)).trans
  (mulL (split_weights h D A j Q w) H)
 rw[←sum_pairs D (spectralWeight h w Q j)]
 apply leT (mulL hb (by positivity))
 rw[←mulA,mul_add]
 have hi:=large_denominator_sum hD hh A w ((j:RR)/Q)
 have hl:=hs j hj w
 unfold ratPhase at*
 linarith only[hi,hl]

end A397051Transfer

-- A397051/DigitOrthogonal.lean
namespace A397051Transfer

lemma orthogonal_int (d:NN) (hd:0<d) (x:ZZ):
  ∑a∈rng d,phase ((a:RR)/d*x)=if (d:ZZ)∣x then (d:CC) else 0:=by
 have hp:(0:RR)<d:=mod_cast hd
 let z:=phase ((x:RR)/d)
 have he:∀a:NN,phase ((a:RR)/d*x)=z^a:=by
  intro a
  unfold z
  rw[phase_pow]
  congr 1
  ring
 have hpow:z^d=1:=by
  unfold z
  rw[phase_pow,div_mul_cancel₀ _ hp.ne',phase_one_iff]
  exact ⟨x,rfl⟩
 have hz:z=1↔(d:ZZ)∣x:=by
  unfold z
  rw[phase_one_iff]
  constructor
  ·rintro ⟨k,hk⟩
   rw[div_eq_iff hp.ne',mulC] at hk
   exact ⟨k,mod_cast hk⟩
  ·rintro ⟨k,hk⟩
   refine ⟨k,?_⟩
   rw[div_eq_iff hp.ne',mulC]
   exact_mod_cast hk
 simp_rw[he]
 split
 ·rename_i h
  simp[hz.mpr h]
 ·rename_i h
  rw[geom_sum_eq (mt hz.mp h),hpow,sub_self,zero_div]

lemma orthogonal_mod (Q:NN) (hQ:0<Q) (x r:NN) (hr:r<Q):
  ∑j∈rng Q,phase (-((j:RR)/Q*r))*phase ((j:RR)/Q*x)=
   if x%Q=r then (Q:CC) else 0:=by
 have hmod:(Q:ZZ)∣(x:ZZ)-r↔x%Q=r:=by
  rw[←Nat.modEq_iff_dvd]
  change r%Q=x%Q↔_
  rw[modEq hr,eq_comm]
 have he:=orthogonal_int Q hQ ((x:ZZ)-r)
 simp only[hmod] at he
 rw[←he]
 apply sumEq rfl
 intro j _
 rw[←phase_add]
 push_cast
 congr 1
 ring

def residueFreq (Q j:NN) (R:FS NN):CC:=
 ∑r∈R,phase (-((j:RR)/Q*r))

lemma residueFreq_zero (Q:NN) (R:FS NN):
  residueFreq Q 0 R=(R.card:CC):=by simp[residueFreq]

lemma residueFreq_bound {Q:NN} {R:FS NN} (hR:R⊆rng Q) (j:NN):
  ‖residueFreq Q j R‖<=(Q:RR):=by
 unfold residueFreq
 apply leT (normSum _ _)
 simp only[phase_norm,sumK,nsmulEq,mul1]
 exact_mod_cast (cardLe hR).trans_eq (cardR Q)

lemma indicator_residues {Q:NN} (hQ:0<Q) {R:FS NN} (hR:R⊆rng Q)
  (x:NN):
  ∑j∈rng Q,residueFreq Q j R*phase ((j:RR)/Q*x)=
   if x%Q∈R then (Q:CC) else 0:=by
 simp only[residueFreq,sumM]
 rw[sumC]
 calc
  _=∑r∈R,if x%Q=r then (Q:CC) else 0:=
   sumEq rfl (fun r hr=>orthogonal_mod Q hQ x r (memR.mp (hR hr)))
  _=_:=by simp

def hitCount (h w Q:NN) (R:FS NN) (d:NN):NN:=
 ((rng (10^(h+h))).filter fun m=>
  ds (10^(h+h)*w+m)%Q∈R∧d∣10^(h+h)*w+m).card

def mode (h w Q:NN) (R:FS NN) (d j a:NN):CC:=
 residueFreq Q j R*block (h+h) w (j/Q) (a/d)

lemma fourier_count (h w:NN) {Q d:NN} (hQ:0<Q) (hd:0<d)
  {R:FS NN} (hR:R⊆rng Q):
  ∑j∈rng Q,∑a∈rng d,mode h w Q R d j a=
   (Q:CC)*d*hitCount h w Q R d:=by
 have hmod (x:NN):∑a∈rng d,phase ((a:RR)/d*x)=
   if d∣x then (d:CC) else 0:=by
  simpa only[Int.cast_natCast,Int.natCast_dvd_natCast] using orthogonal_int d hd x
 have hpair (x:NN):
   (∑j∈rng Q,∑a∈rng d,
    residueFreq Q j R*phase ((j:RR)/Q*ds x+(a:RR)/d*x))=
   (Q:CC)*d*(if ds x%Q∈R∧d∣x then 1 else 0):=by
  simp only[phase_add,←mulA,←mulS,←sumM]
  rw[indicator_residues hQ hR,hmod]
  split_ifs<;>simp_all only[mul_zero,zero_mul,mul1]<;>tauto
 unfold mode block
 simp_rw[mulS]
 have hh:(∑j∈rng Q,∑a∈rng d,
   ∑m∈rng (10^(h+h)),residueFreq Q j R*
    phase ((j:RR)/Q*ds (10^(h+h)*w+m)+(a:RR)/d*((10^(h+h)*w+m:NN):RR)))=
  ∑m∈rng (10^(h+h)),∑j∈rng Q,∑a∈rng d,
    residueFreq Q j R*phase ((j:RR)/Q*ds (10^(h+h)*w+m)+(a:RR)/d*((10^(h+h)*w+m:NN):RR)):=by
  conv_rhs=>rw[sumC]
  apply sumEq rfl
  intro j _
  rw[sumC]
 rw[hh]
 simp_rw[hpair]
 rw[←mulS,sum_boole]
 rfl

end A397051Transfer

-- A397051/DigitDistribution.lean
namespace A397051Transfer

def nonzeroMode (h w Q:NN) (R:FS NN) (d j a:NN):CC:=
 if j=0∧a=0 then 0 else mode h w Q R d j a

lemma mode_zero (h w Q d:NN) (R:FS NN):
  mode h w Q R d 0 0=(R.card:CC)*10^(h+h):=by
 simp[mode,residueFreq_zero,block]

lemma nonzero_sum (h w:NN) {Q d:NN} (hQ:0<Q) (hd:0<d)
  {R:FS NN} (hR:R⊆rng Q):
  ∑j∈rng Q,∑a∈rng d,nonzeroMode h w Q R d j a=
   (Q:CC)*d*hitCount h w Q R d-(R.card:CC)*10^(h+h):=by
 let z:=mode h w Q R d 0 0
 have he (j a:NN):nonzeroMode h w Q R d j a=mode h w Q R d j a-
   if j=0 then (if a=0 then z else 0) else 0:=by
  by_cases hj:j=0<;>by_cases ha:a=0<;>simp[nonzeroMode,hj,ha,z]
 have hmain:(∑j∈rng Q,∑a∈rng d,
   if j=0 then (if a=0 then z else 0) else 0)=z:=by
  simp[hd,hQ]
 simp_rw[he,sumSub]
 rw[fourier_count h w hQ hd hR,hmain]
 unfold z
 rw[mode_zero]

lemma nonzero_bound (h w j a:NN) {Q d:NN} (hd:0<d)
  {R:FS NN} (hR:R⊆rng Q):
  ‖nonzeroMode h w Q R d j a‖<=
   (Q:RR)*d*spectralWeight h w Q j (d,a):=by
 simp only[nonzeroMode,spectralWeight]
 split
 ·simp
 ·rw[mode,normM]
  have hd':(0:RR)<d:=mod_cast hd
  apply leT (mulR (residueFreq_bound hR j) (normNN _))
  exact eqLe (by simp only[ratPhase];field_simp)

lemma discrepancy_at (h w:NN) {Q d:NN} (hQ:0<Q) (hd:0<d)
  {R:FS NN} (hR:R⊆rng Q):
  |(hitCount h w Q R d:RR)-(R.card:RR)/Q*10^(h+h)/d|<=
   ∑j∈rng Q,∑a∈rng d,spectralWeight h w Q j (d,a):=by
 have hq':(0:RR)<Q:=mod_cast hQ
 have hd':(0:RR)<d:=mod_cast hd
 apply leMulL _ (show 0<(Q:RR)*d by positivity)
 have he:(Q:RR)*d*|(hitCount h w Q R d:RR)-(R.card:RR)/Q*10^(h+h)/d|=
   ‖∑j∈rng Q,∑a∈rng d,nonzeroMode h w Q R d j a‖:=by
  rw[nonzero_sum h w hQ hd hR,←abs_of_pos (mul_pos hq' hd'),←abs_mul]
  have hi:(Q:RR)*d*((hitCount h w Q R d:RR)-(R.card:RR)/Q*10^(h+h)/d)=
    (Q:RR)*d*hitCount h w Q R d-(R.card:RR)*10^(h+h):=by field_simp
  rw[hi,←rNorm,←normR]
  push_cast
  rfl
 rw[he,mulS]
 apply leT (normSum _ _)
 apply sumLe
 intro j _
 rw[mulS]
 exact (normSum _ _).trans (sumLe (fun a _=>nonzero_bound _ _ _ _ hd hR))

lemma digit_distribution {Q:NN} (hQ:0<Q) (A:NN):
  ∀ᶠh:NN in topF,∀D:NN,D^4<=10^h->∀(w:NN) (R:FS NN),
   R⊆rng Q->
   (h:RR)^A*∑d∈moduli D,
    |(hitCount h w Q R d:RR)-(R.card:RR)/Q*10^(h+h)/d|<=
   (Q:RR)*(3*(1+2*log 10)*(10:RR)^(h+h)):=by
 filter_upwards[all_frequencies Q A] with h hh
 intro D hD w R hR
 have he (d:NN) (hd:d∈moduli D):=
  discrepancy_at h w hQ (show 0<d from (inIcc.mp (memF.mp hd).1).1) hR
 apply leT (mulL (sumLe he) (by positivity:0<=(h:RR)^A))
 rw[sumC,mulS]
 simpa only[cardR,nsmulEq] using
  (sumCard (rng Q) _ _ (fun j hj=>hh j hj D hD w))
end A397051Transfer

-- A397051/Fejer.lean
namespace A397051Transfer.Grid
open Salt.ExpSum
open scoped ComplexConjugate

def kernel (M:NN) (x:RR):=‖∑i∈rng M,phase x^i‖^2/(M:RR)^2
lemma kernel_nn (M:NN) (x:RR):0<=kernel M x:=by unfold kernel;positivity

lemma phase_e (x:RR):phase x=eK x:=Real.fourierChar_apply _

lemma kernel_expand (M r:NN) (x:RR):
  (kernel M (x-r/(M:RR)):CC)=
   (∑i∈rng M,∑j∈rng M,phase (x*(i:RR)-x*(j:RR))*
    (phase (-(r/(M:RR)*i))*phase (r/(M:RR)*j)))/(M:CC)^2:=by
 rw[kernel,Complex.ofReal_div,Complex.ofReal_pow (M:RR),ofNatR,
  ←normSqEq,←mulConj,map_sum,sumM]
 refine congrArg (·/(M:CC)^2) (sumEq rfl ?_)
 intro i _
 rw[mulS]
 apply sumEq rfl
 intro j _
 rw[phase_pow,phase_pow,←phase_sub,←phase_add,←phase_add]
 congr 1
 ring

lemma partition {M:NN} (hM:0<M) (x:RR):
  ∑r∈rng M,kernel M (x-r/(M:RR))=1:=by
 apply Complex.ofReal_injective
 rw[cSum,cOne]
 simp_rw[kernel_expand]
 rw[←sum_div,sumC]
 have hc (i:NN) (hi:i∈rng M):
   (∑r∈rng M,∑j∈rng M,phase (x*(i:RR)-x*(j:RR))*
    (phase (-(r/(M:RR)*i))*phase (r/(M:RR)*j)))=(M:CC):=by
  rw[sumC]
  simp_rw[←mulS]
  have aux (j:NN) (hj:j∈rng M):
    phase (x*(i:RR)-x*(j:RR))*
    (∑r∈rng M,phase (-(r/(M:RR)*i))*phase (r/(M:RR)*j))=
    if i=j then (M:CC) else 0:=by
   rw[orthogonal_mod M hM j i (memR.mp hi),modEq (memR.mp hj)]
   by_cases he:i=j
   ·simp[he]
   simp[he,Ne.symm he]
  rw[sumEq rfl aux,sum_ite_eq_of_mem _ _ _ hi]
 rw[sumEq rfl hc,sumK,nsmulEq,cardR,sq]
 exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hM.ne'))

lemma sine_lower {x δ:RR} (hδ:0<δ) (hl:δ<=x) (hr:x<=1-δ):
  2*δ<=rSin (π*x):=by
 have hp:=piPos
 have low (y:RR) (ha:δ<=y) (hb:y<=1/2):
   2*δ<=rSin (π*y):=by
  have hy:0<=y:=hδ.le.trans ha
  refine leT ?_ (Real.mul_le_sin (mulNN hp.le hy)
   (show π*y<=π/2 by nlinarith))
  rw[←mulA,div_mul_cancel₀ _ hp.ne']
  linarith
 rcases le_total x (1/2) with h|h
 ·exact low x hl h
 rw[←Real.sin_pi_sub (π*x),show π-π*x=π*(1-x) by ring]
 exact low (1-x) (by linarith) (by linarith)

lemma kernel_far {M:NN} {q x:RR} (hq:0<q)
  (hl:1/q<=|x|) (hr:|x|<=1-1/q):
  kernel M x<=q^2/(M:RR)^2:=by
 have hs:=sine_lower (by positivity:(0:RR)<1/q) hl hr
 have hd:2*(1/q)<=|rSin (π*x)|:=by
  rcases le_total 0 x with h|h
  ·rw[absNN h] at hs
   exact hs.trans (le_abs_self _)
  rw[abs_of_nonpos h,mul_neg,Real.sin_neg] at hs
  exact hs.trans (neg_le_abs _)
 have he:2<=q*‖1-phase x‖:=by
  rw[phase_e,norm_one_sub_eK]
  have ha:=mulL hd hq.le
  rw[mul_left_comm,mul_one_div,div_self hq.ne'] at ha
  linarith
 have hp:0<‖1-phase x‖:=pos_of_mul_pos_right (by linarith:0<q*‖1-phase x‖) hq.le
 unfold kernel
 apply divR _ (by positivity)
 apply powL (normNN _)
 apply leMulR _ hp
 rw[←normM,geom_sum_mul_neg]
 exact (normSub _ _).trans (by simp[normP];linarith)

end A397051Transfer.Grid

-- A397051/FejerSample.lean
namespace A397051Transfer.Grid
open Salt.ExpSum
open scoped ComplexConjugate
variable {A:FS NN} {x:NN->RR} {B:RR} {M:NN}

def Strong (A:FS NN) (x:NN->RR) (M:NN) (B:RR):=
 ∀k:NN,0<k->k<M->‖∑i∈A,phase (x i*k)‖<=B

lemma fract_phase (a:RR) (n:NN):
  phase (Int.fract a*n)=phase (a*n):=by
 rw[phase_e,phase_e,Int.fract,sub_mul,sub_eq_add_neg]
 simpa using eK_add_intCast (a*n) (-(⌊a⌋*(n:ZZ)))

lemma pair_bound (h:Strong A x M B) {i j:NN}
  (hi:i<M) (hj:j<M) (hne:i≠j):
  ‖∑a∈A,phase (Int.fract (x a)*i-Int.fract (x a)*j)‖<=B:=by
 have small {i j:NN} (hi:i<M) (hlt:j< i):
   ‖∑a∈A,phase (Int.fract (x a)*i-Int.fract (x a)*j)‖<=B:=by
  have he (a:NN):phase (Int.fract (x a)*i-Int.fract (x a)*j)=phase (x a*(i-j:NN)):=by
   rw[←fract_phase,castSub hlt.le,mul_sub]
  simp_rw[he]
  exact h _ (by omega) (by omega)
 rcases lt_or_gt_of_ne hne with hl|hl
 ·have he (a:NN):phase (Int.fract (x a)*i-Int.fract (x a)*j)=
    conj (phase (Int.fract (x a)*j-Int.fract (x a)*i)):=by
   rw[phase_sub,phase_sub,map_mul,starRingEnd_self_apply,mulC]
  simp_rw[he]
  rw[←map_sum,normConj]
  exact small hj hl
 exact small hi hl

lemma sampled (hM:0<M) (hB:0<=B) (h:Strong A x M B) (r:NN):
  |(∑a∈A,kernel M (Int.fract (x a)-r/(M:RR)))-A.card/(M:RR)|<=B:=by
 let c (i j:NN):=phase (-(r/(M:RR)*i))*phase (r/(M:RR)*j)
 let f (i j:NN):=(∑a∈A,phase (Int.fract (x a)*i-Int.fract (x a)*j))*c i j
 let d (i j:NN):=if i=j then (A.card:CC) else (0:CC)
 have he (i j:NN) (hi:i<M) (hj:j<M):‖f i j-d i j‖<=B:=by
  by_cases hh:i=j
  ·subst j
   have hc:c i i=1:=by unfold c;rw[←phase_add,neg_add_cancel,phase_zero]
   simpa[f,d,hc] using hB
  ·simp only[f,d,if_neg hh,sub_zero,normM,c,phase_norm,mul1]
   exact pair_bound h hi hj hh
 have htot:‖(∑i∈rng M,∑j∈rng M,f i j)-
   (∑i∈rng M,∑j∈rng M,d i j)‖<=B*(M:RR)^2:=by
  rw[←sumSub]
  refine (normSum _ _).trans ?_
  have ht (i:NN) (hi:i∈rng M):
    ‖(∑j∈rng M,f i j)-∑j∈rng M,d i j‖<=(M:RR)*B:=by
   rw[←sumSub]
   exact (normSum _ _).trans (by
    simpa only[cardR,nsmulEq] using sumCard (rng M) _ _ (fun j hj=>he i j (memR.mp hi) (memR.mp hj)))
  refine (sumCard _ _ _ ht).trans ?_
  rw[nsmulEq,cardR];exact eqLe (by ring)
 have hd (i:NN) (hi:i∈rng M):∑j∈rng M,d i j=A.card:=
  sum_ite_eq_of_mem _ _ _ hi
 have heq:
   (((∑a∈A,kernel M (Int.fract (x a)-r/(M:RR)))-A.card/(M:RR):RR):CC)=
   ((∑i∈rng M,∑j∈rng M,f i j)-
    (∑i∈rng M,∑j∈rng M,d i j))/(M:CC)^2:=by
  have hm:(M:CC)≠0:=Nat.cast_ne_zero.mpr hM.ne'
  rw[Complex.ofReal_sub,Complex.ofReal_div,ofNatR,ofNatR,
   cSum,sumEq rfl hd,sumK,nsmulEq,cardR]
  simp_rw[kernel_expand]
  rw[←sum_div,sumC]
  have hu (i:NN):∑a∈A,∑j∈rng M,
    phase (Int.fract (x a)*i-Int.fract (x a)*j)*c i j=∑j∈rng M,f i j:=by
   unfold f
   rw[sumC];simp_rw[sumM]
  unfold c at hu
  simp_rw[hu]
  field_simp
 rw[←rNorm,←normR,heq,norm_div,normP,normNat,
  divLe (by positivity)]
 exact htot
end A397051Transfer.Grid

-- A397051/GridError.lean
namespace A397051Transfer.Grid

def edge (M K:NN):=rng K∪Ico (M-K) M
def margin (M K r:NN) (q:RR):=1/q+if r∈edge M K then (1:RR) else 0

lemma margin_nn (M K r:NN) {q:RR} (hq:0<q):0<=margin M K r q:=by
 unfold margin;split<;>positivity

lemma margins (M K:NN) {q:RR} (hq:0<q) (he:(M:RR)=q*K):
  ∑r∈rng M,margin M K r q<=3*K:=by
 have hc:((rng M).filter (·∈edge M K)).card<=2*K:=by
  have h:(rng M).filter (·∈edge M K)⊆edge M K:=fun _ h=>(memF.mp h).2
  refine (cardLe h).trans ((card_union_le _ _).trans ?_)
  rw[cardR,Nat.card_Ico];omega
 unfold margin
 rw[sumAdd,←sumF,sumK,sumK,cardR,nsmulEq,nsmulEq,
  he,mulC q,mulA,mul_one_div,div_self hq.ne']
 linarith[show (((rng M).filter (·∈edge M K)).card:RR)<=2*K by exact_mod_cast hc]

lemma point {M K r:NN} (hr:r<M) {q:RR} (hq:0<q) (he:(M:RR)=q*K) (x:RR):
  |Int.fract x-r/(M:RR)| *kernel M (Int.fract x-r/(M:RR))<=
   margin M K r q*kernel M (Int.fract x-r/(M:RR))+q^2/(M:RR)^2:=by
 have hp:(0:RR)<M:=mod_cast nPos hr
 have h₁:0<=(r:RR)/M:=by positivity
 have h₂:(r:RR)/M<=1:=(div_le_one hp).mpr (mod_cast hr.le)
 have h₃:=Int.fract_nonneg x
 have h₄:=Int.fract_lt_one x
 have hh:|Int.fract x-r/(M:RR)|<=1:=abs_le.mpr ⟨by linarith,by linarith⟩
 by_cases ha:|Int.fract x-r/(M:RR)|<=margin M K r q
 ·exact le_add_of_le_of_nonneg (mulR ha (kernel_nn _ _)) (by positivity)
 have he':r∉edge M K:=by
  intro h
  apply ha
  rw[margin,if_pos h]
  exact hh.trans (leAddL (by positivity))
 rw[margin,if_neg he',add_zero] at ha
 have hb:1/q<=(r:RR)/M:=by
  rw[divIff hq hp,oneM,he,mulC (r:RR)]
  apply mulL _ hq.le
  exact_mod_cast le_of_not_gt (fun h=>he' (mem_union_left _ (memR.mpr h)))
 have hc:(r:RR)/M<=1-1/q:=by
  have h:r+K<=M:=by
   simp only[edge,mem_union,memR,inIco,not_or] at he'
   omega
  have h':(r:RR)+K<=M:=mod_cast h
  rw[divLe hp,sub_mul,oneM,he,←mulA,one_div_mul_cancel hq.ne',oneM]
  linarith
 have far:=kernel_far (M:=M) hq (not_le.mp ha).le
  (abs_le.mpr ⟨by linarith,by linarith⟩)
 exact le_add_of_nonneg_of_le (mulNN (margin_nn _ _ _ hq) (kernel_nn _ _))
  ((mulLe1 (kernel_nn _ _) hh).trans far)

def average (M:NN):=∑r∈rng M,(r:RR)/M/M

lemma discrepancy {A:FS NN} {x:NN->RR} {B:RR} {q:NN} (hq:0<q)
  (hB:0<=B) (h:Strong A x (q^4) B):
  |(∑a∈A,Int.fract (x a))-(A.card:RR)*average (q^4)|<=
   4*((q:RR)^4*B+A.card/(q:RR)):=by
 let M:=q^4
 let K:=q^3
 have hp:(0:RR)<q:=mod_cast hq
 have hm:0<M:=by unfold M;positivity
 have he:(M:RR)=q*(K:RR):=by unfold M K;push_cast;ring
 let D (r a:NN):=kernel M (Int.fract (x a)-r/(M:RR))
 let E (r:NN):=(∑a∈A,Int.fract (x a)*D r a)-(r/(M:RR))*(A.card/(M:RR))
 have heq:(∑a∈A,Int.fract (x a))-(A.card:RR)*average M=
   ∑r∈rng M,E r:=by
  unfold E average
  rw[sumSub,sumC,mulS]
  refine congrArg₂ (·-·) (sumEq rfl ?_) (sumEq rfl ?_)
  ·intro a _;unfold D;rw[←mulS,partition hm,mul1]
  ·intro r _;ring
 have aux (r:NN) (hr:r∈rng M):
   |E r|<=margin M K r q*(A.card/(M:RR)+B)+
    A.card*((q:RR)^2/(M:RR)^2)+B:=by
  have hw:=sampled hm hB h r
  change |(∑a∈A,D r a)-_|<=B at hw
  have hr':(r:RR)/M<=1:=(div_le_one (by positivity)).mpr
   (mod_cast (memR.mp hr).le)
  have hid:E r=(∑a∈A,(Int.fract (x a)-r/(M:RR))*D r a)+
    (r/(M:RR))*((∑a∈A,D r a)-A.card/(M:RR)):=by
   unfold E;simp_rw[sub_mul];rw[sumSub,←mulS];ring
  rw[hid]
  refine (abs_add_le _ _).trans (addLe ?_ ?_)
  ·apply (abs_sum_le_sum_abs _ _).trans
   have hpoint (a:NN):
     |(Int.fract (x a)-r/(M:RR))*D r a|<=margin M K r q*D r a+(q:RR)^2/(M:RR)^2:=by
    rw[abs_mul,absNN (show 0<=D r a from kernel_nn _ _)]
    exact point (memR.mp hr) hp he _
   refine (sumLe (fun a _=>hpoint a)).trans ?_
   rw[sumAdd,←mulS,sumK,nsmulEq]
   exact addLe (mulL (by linarith[(abs_le.mp hw).2])
    (margin_nn _ _ _ hp)) leR
  ·rw[abs_mul,absNN (by positivity:0<=(r:RR)/M)]
   exact (mulLe1 (absN _) hr').trans hw
 rw[heq]
 refine (abs_sum_le_sum_abs _ _).trans ((sumLe aux).trans ?_)
 rw[sumAdd,sumAdd,←sumM,sumK,sumK,nsmulEq,nsmulEq,
  cardR]
 refine (addLe (addLe
  (mulR (margins M K hp he) (by positivity)) leR) leR).trans ?_
 unfold M K;push_cast
 field_simp
 have hq':1<=(q:RR):=mod_cast hq
 nlinarith only[mulNN (mulNN (show 0<=(q:RR)-1 by linarith)
  (castNN (α:=RR) A.card)) (by norm_num:(0:RR)<=1),
  mulNN (mulNN (show 0<=(q:RR)-1 by linarith) hB) (pow_nonneg hp.le 5)]
end A397051Transfer.Grid

-- A397051/HyperKernel.lean
namespace A397051Transfer.Grid
open Salt.ExpSum

structure Sector (H D:RR) (a b:NN):Prop where
 large:100<=D
 tall:D^250<=H
 start:2<=a
 left:H<=D^3*a
 stop:a<=b
 right:(b:RR)<=D^2*H

variable {H D Y:RR} {a b:NN}

lemma Sector.Dpos (s:Sector H D a b):0<D:=by linarith[s.large]
lemma Sector.Done (s:Sector H D a b):1<=D:=by linarith[s.large]
lemma Sector.Hpos (s:Sector H D a b):0<H:=
 (pow_pos s.Dpos _).trans_le s.tall
lemma Sector.Hsmall (s:Sector H D a b) (k:NN) (hk:k<=250):D^k<=H:=
 (powR s.Done hk).trans s.tall

lemma Sector.bounds (s:Sector H D a b)
  (hl:H^2<=D^2*Y) (hu:Y<=D^33*H^2)
  {m:NN} (hm:a< m) (hm':m<b):
  1/(D^11*H)<=2*Y/((m:RR)*(m+1)*(m+2))∧
  2*Y/((m:RR)*(m+1)*(m+2))<=D^55*(1/(D^11*H)):=by
 have hd:=s.Dpos
 have hh:=s.Hpos
 have hmp:(0:RR)< m:=mod_cast nPos hm
 have h1:=s.Done
 have hmh:H<=D^3*m:=s.left.trans (by gcongr)
 have hb:(m:RR)+2<=D^3*H:=by
  have h:(m:RR)<=D^2*H:=(show (m:RR)<=b by exact_mod_cast hm'.le).trans s.right
  have h':(2:RR)<=m:=mod_cast (s.start.trans hm.le)
  exact (show (m:RR)+2<=2*(D^2*H) by linarith).trans
   ((mulR (by linarith[s.large]:2<=D)
    (by positivity:0<=D^2*H)).trans (eqLe (by ring)))
 constructor
 ·rw[divIff (by positivity) (by positivity),oneM]
  calc
   _<=(D^3*H)*(D^3*H)*(D^3*H):=by gcongr<;>linarith
   _=H^2*(D^9*H):=by ring
   _<=2*(D^2*Y)*(D^9*H):=
    mulR (by linarith[sqNN H]) (by positivity)
   _=_:=by ring
 ·rw[←mulDiv,mul1,divIff (by positivity) (by positivity)]
  calc
   _<=2*(D^33*H^2)*(D^11*H):=by gcongr
   _=2*D^44*H^3:=by ring
   _<=D^2*D^44*(D^3*m)^3:=by gcongr;nlinarith[s.large]
   _=D^55*((m:RR)*m*m):=by ring
   _<=_:=by gcongr<;>linarith

lemma sector_sum (s:Sector H D a b) (hl:H^2<=D^2*Y) (hu:Y<=D^33*H^2):
  ‖∑m∈Ioc a b,phase (Y/m)‖<=H/D^42:=by
 have hd:=s.Dpos
 have hh:=s.Hpos
 have h1:=s.Done
 let lam:=1/(D^11*H)
 have hp:0<lam:=by unfold lam;positivity
 have hs:=vdC_second_derivative (f:=fun m=>Y/m) (c:=D^55)
  s.stop hp (pow1 h1) (by
   intro m hm hm'
   rw[reciprocal_difference Y (nPos hm)]
   exact (s.bounds hl hu hm hm').1) (by
   intro m hm hm'
   rw[reciprocal_difference Y (nPos hm)]
   exact (s.bounds hl hu hm hm').2)
 simp_rw[phase_e]
 apply hs.trans
 have hy:√lam<=1/√H:=by
  apply Real.sqrt_le_iff.mpr
  rw[div_pow,one_pow,sqRoot hh.le]
  exact ⟨by positivity,invLe hh (le_mul_of_one_le_left hh.le (pow1 h1))⟩
 have hx:1/√lam<=D^6*√H:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw[div_pow,one_pow,sqRoot hp.le,one_div,show lam⁻¹=D^11*H by unfold lam;simp,
   mulP,←powM,sq_sqrt hh.le]
  gcongr;norm_num
 have hz:D^55*(b-a:RR)*√lam<=D^57*√H:=by
  calc
   _<=D^55*(D^2*H)*(1/√H):=by
    have hba:0<=(b:RR)-a:=sub_nonneg.mpr (mod_cast s.stop)
    gcongr
    exact (sub_le_self _ (castNN _)).trans s.right
   _=_:=by field_simp;rw[sq_sqrt hh.le]
 have hv:D^6*√H<=D^57*√H:=by gcongr;norm_num
 refine leT (b:=16*(D^57*√H)) (by linarith only[hz,hx,hv]) ?_
 rw[leDiv (by positivity)]
 have hsq:D^100<=√H:=by
  apply Real.le_sqrt_of_sq_le
  rw[←powM]
  exact s.Hsmall _ (by decide)
 calc
  _<=D*(D^57*√H)*D^42:=by gcongr;linarith[s.large]
  _=D^100*√H:=by ring
  _<=√H*√H:=by gcongr
  _=H:=Real.mul_self_sqrt hh.le

lemma sector_discrepancy {d:NN} (s:Sector H d a b)
  (hl:H^2<=(d:RR)^2*Y) (hu:Y<=d*H^2):
  |(∑m∈Ioc a b,Int.fract (Y/m))-((Ioc a b).card:RR)*average ((d^8)^4)|<=
   H/(d:RR)^5:=by
 have hd:=s.Dpos
 have hd':0<d:=mod_cast hd
 have hh:=s.Hpos
 have h1:=s.Done
 have hy:0<Y:=pos_of_mul_pos_right ((pow_pos hh 2).trans_le hl) (by positivity)
 have h:Strong (Ioc a b) (fun m=>Y/m) ((d^8)^4) (H/(d:RR)^42):=by
  intro k hk hk'
  have hkl:(1:RR)<=k:=mod_cast hk
  have hku:(k:RR)<=(d:RR)^32:=by exact_mod_cast (show k<=d^32 by rw[←powM] at hk';exact hk'.le)
  simp_rw[divMul]
  apply sector_sum s
  ·exact hl.trans (mulL (leMul1 hy.le hkl) (by positivity))
  ·exact (mulLe hu hku (by positivity) (by positivity)).trans (eqLe (by ring))
 refine (discrepancy (by positivity) (by positivity) h).trans ?_
 rw[Nat.card_Ioc,castSub s.stop,castP]
 have hm:(b:RR)-a<=(d:RR)^2*H:=(sub_le_self _ (castNN _)).trans s.right
 refine leT (b:=4*((((d:RR)^8)^4*(H/(d:RR)^42))+(d:RR)^2*H/(d:RR)^8)) (by gcongr) ?_
 field_simp
 nlinarith only[mulR s.large (by positivity:0<=(d:RR)^4),
  pow1 h1 (n:=4)]

end A397051Transfer.Grid

-- A397051/PrimeBlocks.lean
namespace A397051Transfer

lemma weighted_primes_le {z:NN} (hz:1<=z) {P:FS NN}
  (hP:∀p∈P,p.Prime∧p<=z):
  ∑p∈P,log (p:RR)/p<=2*log (z:RR):=by
 have hz':(0:RR)<z:=mod_cast hz
 have hcount:∀n∈Ioc 0 z,
   (∑p∈P,if p∣n then log (p:RR) else 0)<=log (z:RR):=by
  intro n hn
  have ⟨hn0,hnz⟩:=inIoc.mp hn
  have hsub:(P.filter (·∣n))⊆n.primeFactors:=
   fun p hp=>Nat.mem_primeFactors.mpr
    ⟨(hP p (memF.mp hp).1).1,(memF.mp hp).2,hn0.ne'⟩
  rw[←sumF]
  have hl:∀p∈n.primeFactors,0<=log (p:RR):=by
   intro p hp
   exact lnNN (mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  refine leT (sumSubLe hsub (f:=fun p:NN=>log (p:RR))
    (fun p hp _=>hl p hp)) ?_
  rw[←Real.log_prod (s:=n.primeFactors) (f:=fun p=>(p:RR)) (fun p hp=>by exact_mod_cast
   (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply logLe (prod_pos (fun p hp=>by
   exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))
  rw[←Nat.cast_prod]
  exact_mod_cast (dvdLe hn0 (Nat.prod_primeFactors_dvd n)).trans hnz
 have hh:=sumLe hcount
 rw[sumC,sumK,nsmulEq,Nat.card_Ioc,Nat.sub_zero] at hh
 have hh':∑p∈P,((z/p:NN):RR)*log (p:RR)<=z*log (z:RR):=by
  refine leT (eqLe ?_) hh
  exact sumEq rfl fun p _=>by
   rw[←sumF,sumK,nsmulEq,Nat.Ioc_filter_dvd_card_eq_div]
 apply leMulL _ hz'
 rw[mul_left_comm (z:RR) 2,mulS]
 refine leT ?_ (mulL hh' (by norm_num:(0:RR)<=2))
 rw[mulS]
 apply sumLe
 intro p hp
 have ⟨hp',hpz⟩:=hP p hp
 have hp0:(0:RR)<p:=mod_cast hp'.pos
 have h₁:z<=2*(z/p)*p:=by
  have ha:=Nat.lt_div_mul_add (a:=z) hp'.pos
  have hb:p<=(z/p)*p:=nLeMulL _ (Nat.div_pos hpz hp'.pos)
  rw[mulA]
  omega
 have h₂:(z:RR)/p<=2*((z/p:NN):RR):=by
  rw[divLe hp0]
  exact_mod_cast h₁
 have h₃:=lnNN (show (1:RR)<=p by exact_mod_cast hp'.pos)
 calc
  _=(z:RR)/p*log (p:RR):=by ring
  _<=_:=by rw[←mulA];gcongr

lemma prime_block_bound {z:NN} (hz:1<z) {P:FS NN}
  (hP:∀p∈P,p.Prime∧p<=z∧z.sqrt<p):
  ∑p∈P,1/(p:RR)<=4:=by
 have h:=weighted_primes_le hz.le (P:=P) (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1⟩)
 have hl:=log_pos (show (1:RR)<z by exact_mod_cast hz)
 apply leMulL _ hl
 calc
  _<=2*∑p∈P,log (p:RR)/p:=by
   rw[mulS,mulS]
   apply sumLe
   intro p hp
   have hs:=Nat.sqrt_lt.mp (hP p hp).2.2
   have he:(z:RR)<=(p:RR)^2:=by
    rw[sq]
    exact_mod_cast hs.le
   have hlog:=log_le_log (show (0:RR)<z by exact_mod_cast hz.le) he
   rw[logP,nCast] at hlog
   rw[mul_one_div,←mulDiv]
   exact divR hlog (by positivity)
  _<=_:=by linarith

lemma positive_block {z:NN} (hz:1<z) {P:FS NN} {g:NN->RR}
  (hP:∀p∈P,p.Prime∧p<=z∧z.sqrt<p)
  (hg:∀p∈P,0<=g p∧g p<=3/4∧g p<=2/p):
  ∏p∈P,(1+2*g p)<=exp 96*∏p∈P,(1-g p):=by
 have hs:∑p∈P,g p<=8:=by
  have h:=prime_block_bound hz hP
  calc
   _<=∑p∈P,2*(1/(p:RR)):=by
    apply sumLe
    intro p hp
    rw[mul_one_div]
    exact (hg p hp).2.2
   _<=_:=by rw[←mulS];linarith
 have hp0:0<=∏p∈P,(1-g p):=
  prod_nonneg (fun p hp=>sub_nonneg.mpr ((hg p hp).2.1.trans (by norm_num)))
 have aux:∀p∈P,1+2*g p<=exp (12*g p)*(1-g p):=by
  intro p hp
  have ⟨hl,hh,_⟩:=hg p hp
  have he:=mulR (leExp (12*g p))
   (by linarith:0<=1-g p)
  nlinarith
 calc
  _<=∏p∈P,exp (12*g p)*(1-g p):=
   prod_le_prod (fun p hp=>by have:=(hg p hp).1;positivity) aux
  _<=_:=by
   rw[prod_mul_distrib,←Real.exp_sum,←mulS]
   exact mulR (exp_le_exp.mpr (by linarith)) hp0

end A397051Transfer

-- A397051/BrunBlock.lean
namespace A397051Transfer.Brun
open scoped Classical
variable {α:Type*}
def sift (f:α->NN) (V:FS α) (P:FS NN):=V.filter fun x=>∀p∈P,¬p∣f x
def meet (f:α->NN) (V:FS α) (P:FS NN):=V.filter fun x=>∀p∈P,p∣f x
def mass (g:NN->RR) (P:FS NN):=∏p∈P,(1-g p)
def extra (g:NN->RR) (P:FS NN):=∏p∈P,(1+2*g p)
def err (f:α->NN) (V:FS α) (Y:RR) (g:NN->RR) (S:FS NN):=
 |((meet f V S).card:RR)-Y*∏p∈S,g p|
def cut (P:FS NN) (K:NN):=P.powerset.filter (fun S=>S.card<=K)

lemma sift_insert (f:α->NN) (V:FS α) (p:NN) (P:FS NN):
  ((sift f V (insert p P)).card:RR)=
   ((sift f V P).card:RR)-((sift f (V.filter (fun x=>p∣f x)) P).card:RR):=by
 have he:sift f V (insert p P)=(sift f V P).filter (fun x=>¬p∣f x):=by
  ext x;simp[sift];tauto
 have he':sift f (V.filter (fun x=>p∣f x)) P=(sift f V P).filter (fun x=>p∣f x):=by
  ext x;simp[sift];tauto
 rw[he,he',eq_sub_iff_add_eq,add_comm]
 exact_mod_cast card_filter_add_card_filter_not (s:=sift f V P) (fun x=>p∣f x)

lemma cut_insert (f:α->NN) (V:FS α) (Y:RR) (g:NN->RR)
  {p:NN} {P:FS NN} (hp:p∉P) (K:NN):
  ∑S∈cut (insert p P) (K+1),err f V Y g S=
   (∑S∈cut P (K+1),err f V Y g S)+
   ∑S∈cut P K,err f (V.filter (fun x=>p∣f x)) (Y*g p) g S:=by
 unfold cut
 rw[sumF,sumF,sumF,sum_powerset_insert hp]
 refine congrArg (_+·) (sumEq rfl ?_)
 intro S hS
 have h:p∉S:=fun a=>hp (inPow.mp hS a)
 have he:meet f V (insert p S)=meet f (V.filter (fun x=>p∣f x)) S:=by
  ext x;simp[meet,and_assoc]
 simp only[card_insert_of_notMem h,Nat.add_le_add_iff_right,err,he,prod_insert h,mulA]

lemma truncate (f:α->NN) (g:NN->RR) (P:FS NN)
  (hg:∀p∈P,0<=g p∧g p<=1)
  (V:FS α) {Y:RR} (hY:0<=Y) (K:NN):
  |((sift f V P).card:RR)-Y*mass g P|<=
   Y*(1/2:RR)^K*extra g P+∑S∈cut P K,err f V Y g S:=by
 induction P using Finset.induction_on generalizing V Y K with
 |empty=>
  have he:cut ∅ K={∅}:=by ext S;simp[cut];rintro rfl;simp
  simp[he,sift,meet,err,mass,extra]
  positivity
 |@insert p P hp ih=>
  have h₁:=hg p (inIns _ _)
  have h':=fun q hq=>hg q (memIns hq)
  cases K with
  |zero=>
   have hcut:cut (insert p P) 0={∅}:=by ext S;simp[cut];rintro rfl;simp
   have hb:1<=extra g (insert p P):=
    one_le_prod (fun q hq=>by linarith[(hg q hq).1])
   have hm:0<=mass g (insert p P):=
    prod_nonneg (fun q hq=>sub_nonneg.mpr (hg q hq).2)
   have hm':mass g (insert p P)<=1:=
    prod_le_one (fun q hq=>sub_nonneg.mpr (hg q hq).2)
     (fun q hq=>sub_le_self _ (hg q hq).1)
   have hv:((sift f V (insert p P)).card:RR)<=V.card:=
    mod_cast cardLe (filtSub _ _)
   have e:err f V Y g ∅=|(V.card:RR)-Y|:=by simp[err,meet]
   rw[hcut,sum_singleton,e,pow_zero,mul1]
   have hh:=leMul1 hY hb
   apply abs_le.mpr
   constructor
   ·linarith[mul_le_of_le_one_right hY hm',absN ((V.card:RR)-Y),
     castNN (α:=RR) (sift f V (insert p P)).card]
   ·linarith[mulNN hY hm,le_abs_self ((V.card:RR)-Y)]
  |succ K=>
   have he:mass g (insert p P)=(1-g p)*mass g P:=prod_insert hp
   have he':extra g (insert p P)=(1+2*g p)*extra g P:=prod_insert hp
   rw[he,he',sift_insert,cut_insert _ _ _ _ hp K]
   rw[show ∀a b:RR,a-b-Y*((1-g p)*mass g P)=
     (a-Y*mass g P)-(b-Y*g p*mass g P) from fun a b=>by ring]
   refine (abs_sub _ _).trans ((addLe (ih h' V hY (K+1))
    (ih h' _ (mulNN hY h₁.1) K)).trans (eqLe ?_))
   ring

end A397051Transfer.Brun

-- A397051/BrunCollect.lean
namespace A397051Transfer.Brun
open scoped Classical
variable {α:Type*}
def val (S:FS NN):=∏p∈S,p
def support (P:FS NN) (D:NN):=P.powerset.filter (fun S=>val S<=D)
def level (z K:NN):=z^(2*(K+200))
def fee (K:NN):RR:=2^193*(1/2:RR)^K

lemma level_step (z K:NN):
  z^K*level z.sqrt (K+200)<=level z K:=by
 unfold level
 rw[powM,sq]
 exact (nMulL _ (nPowL (Nat.sqrt_le z) _)).trans
  (by rw[←powA,show K+(K+200+200)=2*(K+200) by omega])

lemma fee_step (K:NN):
  ((1/2:RR)^K+fee (K+200))*Real.exp 96<=fee K:=by
 have hh:Real.exp 96<=(2:RR)^192:=by
  rw[show (96:RR)=↑(96:NN)*1 by norm_num,expN]
  exact (powL (exp_pos 1).le (Real.exp_one_lt_three.le) 96).trans (by norm_num)
 unfold fee
 rw[powA]
 refine leT (mulL hh (by positivity)) ?_
 nlinarith only[show (0:RR)<=(1/2:RR)^K by positivity]

lemma cut_sum {P:FS NN} {g:NN->RR} (hg:∀p∈P,0<=g p) (K:NN):
  (∑S∈cut P K,∏p∈S,g p)<=extra g P:=by
 unfold extra
 rw[prod_one_add]
 refine leT ?_ (sumSubLe (show cut P K⊆P.powerset from filtSub _ _)
  (fun S hS _=>prod_nonneg (fun p hp=>
   mulNN (by norm_num:(0:RR)<=2) (hg p (inPow.mp hS hp)))))
 apply sumLe
 intro S hS
 have h:=inPow.mp (memF.mp hS).1
 exact prod_le_prod (fun p hp=>hg p (h hp)) (fun p hp=>by linarith[hg p (h hp)])

lemma support_sum {P B:FS NN} (hpb:Disjoint P B) {z:NN} (hz:0<z)
  (hB:∀p∈B,p<=z) (K:NN) (E:FS NN->RR) (hE:∀S,0<=E S):
  ∑S∈cut B K,∑T∈support P (level z.sqrt (K+200)),E (S∪T)<=
   ∑T∈support (B∪P) (level z K),E T:=by
 let V:=cut B K ×ˢ support P (level z.sqrt (K+200))
 let F (w:FS NN×FS NN):=w.1∪w.2
 have spec (w) (hw:w∈V):
   B∩F w=w.1∧P∩F w=w.2∧F w∈support (B∪P) (level z K):=by
  have ⟨hs,ht⟩:=mem_product.mp hw
  have ⟨hs₀,hs₁⟩:=memF.mp hs
  have ⟨ht₀,ht₁⟩:=memF.mp ht
  have hs':=inPow.mp hs₀
  have ht':=inPow.mp ht₀
  have he:w.1∩P=∅:=disjoint_iff_inter_eq_empty.mp (hpb.symm.mono_left hs')
  have he':w.2∩B=∅:=disjoint_iff_inter_eq_empty.mp (hpb.mono_left ht')
  refine ⟨?_,?_,memF.mpr ⟨inPow.mpr (union_subset_union hs' ht'),?_⟩⟩
  ·unfold F;rw[inter_union_distrib_left,inter_comm B w.2,he',union_empty,
    inter_eq_right.mpr hs']
  ·unfold F;rw[inter_union_distrib_left,inter_comm P w.1,he,empty_union,
    inter_eq_right.mpr ht']
  ·have hb:val w.1<=z^K:=
    (prod_le_pow_card _ _ _ (fun p hp=>hB p (hs' hp))).trans
     (nPowR hz hs₁)
   unfold F;rw[val,prod_union (hpb.symm.mono hs' ht')]
   exact (nMulLe hb ht₁).trans (level_step _ _)
 have inj:Set.InjOn F V:=by
  intro a ha b hb he
  apply Prod.ext
  ·rw[←(spec a ha).1,←(spec b hb).1,he]
  ·rw[←(spec a ha).2.1,←(spec b hb).2.1,he]
 have sub:V.image F⊆support (B∪P) (level z K):=by
  intro S hS
  obtain ⟨w,hw,rfl⟩:=inImg.mp hS
  exact (spec w hw).2.2
 refine leT (eqLe ?_) (sumSubLe sub (fun S _ _=>hE S))
 rw[sum_image inj]
 exact (sum_product (cut B K) (support P (level z.sqrt (K+200))) (fun x=>E (F x))).symm

end A397051Transfer.Brun

-- A397051/Brun.lean
namespace A397051Transfer.Brun
open scoped Classical
variable {α:Type*}

def Valid (z:NN) (g:NN->RR) (P:FS NN):=
 ∀p∈P,p.Prime∧p<=z∧0<=g p∧g p<=3/4∧g p<=2/p

lemma mass_nonneg {P:FS NN} {g:NN->RR} {z:NN} (hg:Valid z g P):
  0<=mass g P:=by
 apply prod_nonneg
 intro p hp
 linarith[(hg p hp).2.2.2.1]

lemma recursive_bound (f:α->NN) (g:NN->RR) {z:NN} (hz:0<z)
  {P:FS NN} (hg:Valid z g P) (V:FS α) {Y:RR} (hY:0<=Y) (K:NN):
  |((sift f V P).card:RR)-Y*mass g P|<=
   Y*fee K*mass g P+∑S∈support P (level z K),err f V Y g S:=by
 induction z using Nat.strong_induction_on generalizing P V Y K with
 |h z ih=>
  by_cases hz':1<z
  ·let A:=P.filter (fun p=>p<=z.sqrt)
   let B:=P.filter (fun p=>z.sqrt<p)
   have hu:B∪A=P:=by ext p;simp[B,A];grind
   have hd:Disjoint A B:=disjoint_left.mpr (fun p ha hb=>
    (not_lt.mpr (memF.mp ha).2) (memF.mp hb).2)
   have ha:Valid z.sqrt g A:=by
    intro p hp
    have ⟨hr,hl⟩:=memF.mp hp
    exact ⟨(hg p hr).1,hl,(hg p hr).2.2⟩
   have hb:Valid z g B:=fun p hp=>hg p (memF.mp hp).1
   have hbp:∀p∈B,0<=g p:=fun p hp=>(hb p hp).2.2.1
   have hma:=mass_nonneg ha
   have hmb:=mass_nonneg hb
   have he:extra g B<=exp 96*mass g B:=
    positive_block hz' (fun p hp=>⟨(hb p hp).1,(hb p hp).2.1,(memF.mp hp).2⟩)
     (fun p hp=>(hb p hp).2.2)
   have hem:mass g P=mass g A*mass g B:=
    by rw[←hu,mass,prod_union hd.symm,mulC];rfl
   have hs:sift f V P=sift f (sift f V A) B:=by
    rw[←hu]
    ext x;simp only[sift,memF,mem_union];grind
   have htr:=truncate f g B
    (fun p hp=>⟨hbp p hp,(hb p hp).2.2.2.1.trans (by norm_num)⟩)
    (sift f V A) (mulNN hY hma) K
   rw[hs,hem,←mulA]
   apply htr.trans
   have hi (S:FS NN) (hS:S∈cut B K):
     err f (sift f V A) (Y*mass g A) g S<=
     Y*fee (K+200)*mass g A*(∏p∈S,g p)+
      ∑T∈support A (level z.sqrt (K+200)),err f V Y g (S∪T):=by
    have ss:=inPow.mp (memF.mp hS).1
    have he:meet f (sift f V A) S=sift f (meet f V S) A:=by
     ext x;simp only[meet,sift,memF];tauto
    have hπ:=prod_nonneg (f:=g) (fun p hp=>hbp p (ss hp))
    have h:=ih z.sqrt (Nat.sqrt_lt_self hz') (Nat.sqrt_pos.mpr hz)
     ha (meet f V S) (mulNN hY hπ) (K+200)
    unfold err
    rw[he,mul_right_comm Y]
    refine h.trans (eqLe ?_)
    refine congrArg₂ (·+·) (by ring) (sumEq rfl ?_)
    intro T hT
    have st:=inPow.mp (memF.mp hT).1
    have he:meet f (meet f V S) T=meet f V (S∪T):=by
     ext x;simp only[meet,memF,mem_union];grind
    rw[err,he,prod_union (hd.symm.mono ss st),mulA]
   refine leT (addLe leR (sumLe hi)) ?_
   rw[sumAdd,←mulS,←add_assoc]
   have hσ:=support_sum hd hz (fun p hp=>(hb p hp).2.1) K
    (err f V Y g) (fun _=>absN _)
   rw[hu] at hσ
   refine addLe ?_ hσ
   have hfn:0<=fee (K+200):=by unfold fee;positivity
   refine leT (addLe leR
    (mulL (cut_sum hbp K) (by positivity))) ?_
   have hc:=mulL (fee_step K) (show 0<=Y*mass g A*mass g B by positivity)
   have he':=mulL he
    (show 0<=Y*mass g A*((1/2:RR)^K+fee (K+200)) by positivity)
   linarith only[he',hc]
  ·have hp:P=∅:=eq_empty_of_forall_notMem (fun p h=>
    hz' ((hg p h).1.one_lt.trans_le (hg p h).2.1))
   have he:support ∅ (level z K)={∅}:=by
    have:1<=level z K:=Nat.one_le_pow _ _ hz
    ext S
    unfold support
    rw[memF,inPow,mem_singleton]
    simp[val]
    rintro rfl
    simpa using this
   rw[hp,he,sum_singleton]
   simp[err,sift,meet,mass]
   unfold fee
   positivity

lemma fundamental (f:α->NN) (g:NN->RR) {z:NN} (hz:0<z)
  {P:FS NN} (hg:Valid z g P) (V:FS α) {Y:RR} (hY:0<=Y):
  |((sift f V P).card:RR)-Y*mass g P|<=
   Y/2*mass g P+∑S∈support P (z^800),err f V Y g S:=by
 have hm:=mass_nonneg hg
 refine (recursive_bound f g hz hg V hY 200).trans (addLe ?_ leR)
 apply mulR _ hm
 rw[div_eq_mul_one_div]
 exact mulL (by norm_num[fee]) hY

end A397051Transfer.Brun

-- A397051/SieveMass.lean
namespace A397051Transfer.Brun
open scoped Classical

def g (p:NN):=(p:RR)⁻¹
def h (p:NN):=1-(1-g p)^2
def piP (z:NN):=mass g z.primesLE

lemma g_le {p:NN} (hp:p.Prime):g p<=1/2:=by
 rw[g,←one_div]
 exact invLe (by norm_num) (mod_cast hp.two_le)

lemma gval {z:NN} {P:FS NN} (hP:P⊆z.primesLE):Valid z g P:=by
 intro p hp
 have ⟨hx,hy⟩:=inPrimes.mp (hP hp)
 exact ⟨hy,hx,by unfold g;positivity,(g_le hy).trans (by norm_num),
  by rw[g,←one_div];gcongr;norm_num⟩

lemma hval (z:NN):Valid z h z.primesLE:=by
 intro p hp
 have ⟨hx,hy⟩:=inPrimes.mp hp
 have hg:=g_le hy
 have h0:0<=g p:=by unfold g;positivity
 refine ⟨hy,hx,?_,?_,?_⟩
 ·unfold h;nlinarith
 ·unfold h;nlinarith
 ·rw[show (2:RR)/p=2*g p by rw[g,divEq],h]
  nlinarith

lemma hmass (z:NN):mass h z.primesLE=piP z^2:=by
 simp only[piP,mass,h,sub_sub_cancel,prod_pow]

lemma piP_pos (z:NN):0<piP z:=by
 unfold piP mass
 apply prod_pos
 intro p hp
 linarith[g_le (isPrime hp)]

lemma val_pos {P:FS NN} (hP:∀p∈P,p.Prime):0<val P:=
 prod_pos (fun p hp=>(hP p hp).pos)

lemma val_factors {P:FS NN} (hP:∀p∈P,p.Prime):(val P).primeFactors=P:=
 Nat.primeFactors_prod hP

lemma val_inj {P:FS NN} (hP:∀p∈P,p.Prime)
  {A:FS (FS NN)} (hA:A⊆P.powerset):Set.InjOn val A:=by
 intro S hs T ht he
 rw[←val_factors (P:=S) (fun p hp=>hP p (inPow.mp (hA hs) hp)),
  ←val_factors (P:=T) (fun p hp=>hP p (inPow.mp (hA ht) hp)),he]

lemma prod_g (P:FS NN):∏p∈P,g p=(val P:RR)⁻¹:=by
 rw[val,Nat.cast_prod,←prod_inv_distrib]
 rfl

lemma upper_piP (z:NN) (hz:1<=z):piP z*log (z:RR)<=1:=by
 let F:NN →* RR:=⟨⟨g,by simp[g]⟩,by intro a b;simp[g,mulC]⟩
 have hf:∀{p:NN},p.Prime->‖F p‖<1:=by
  intro p hp
  change ‖g p‖<1
  rw[norm_of_nonneg (by unfold g;positivity)]
  exact (g_le hp).trans_lt (by norm_num)
 have ha:=(EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
  hf (z+1)).2
 let A:=(Icc 1 z).subtype (·∈(z+1).smoothNumbers)
 have hs:=ha.summable.sum_le_tsum A (fun m _=>by change 0<=g _;unfold g;positivity)
 rw[ha.tsum_eq,prod_inv_distrib] at hs
 have he:(harmonic z:RR)<=(piP z)⁻¹:=by
  refine leT (eqLe ?_) hs
  rw[harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only[Rat.cast_inv,Rat.cast_natCast]
  exact (sum_subtype_of_mem (p:=(·∈(z+1).smoothNumbers)) g
   (fun i hi=>Nat.mem_smoothNumbers_of_lt (inIcc.mp hi).1
    (Nat.lt_succ_of_le (inIcc.mp hi).2))).symm
 have hlog:=(log_le_log (show (0:RR)<z by exact_mod_cast hz)
  (show (z:RR)<=((z+1:NN):RR) by exact_mod_cast leSucc z)).trans (log_add_one_le_harmonic z)
 exact (mulL (hlog.trans he) (piP_pos z).le).trans_eq
  (mul_inv_cancel₀ (piP_pos z).ne')

def plusMass (P:FS NN):=∏p∈P,(1+g p)

lemma plus_moment {P:FS NN} (hP:∀p∈P,p.Prime):
  ∑S∈P.powerset,g (val S)*log (val S:RR)<=
  plusMass P*∑p∈P,log (p:RR)/p:=by
 induction P using Finset.induction_on with
 |empty=>simp[val]
 |@insert p P hp ih=>
  have hi:=hP p (inIns _ _)
  have hP':∀q∈P,q.Prime:=fun q hq=>hP q (memIns hq)
  have ht:=ih hP'
  have hS (S) (h:S∈P.powerset):
    g (val (insert p S))*log (val (insert p S):RR)=
    g p*(g (val S)*log (val S:RR))+(log (p:RR)/p)*g (val S):=by
   have he:val (insert p S)=p*val S:=prod_insert (fun h'=>hp (inPow.mp h h'))
   have hsp:=val_pos (fun q hq=>hP' q (inPow.mp h hq))
   rw[he,castM,Real.log_mul (mod_cast hi.ne_zero)
    (mod_cast hsp.ne')]
   unfold g;rw[castM,mul_inv];ring
  have hs:∑S∈P.powerset,g (val S)=plusMass P:=by
   rw[plusMass,prod_one_add]
   exact sumEq rfl (fun S _=>(prod_g S).symm)
  have h0:0<=g p:=by unfold g;positivity
  have h1:0<=plusMass P:=prod_nonneg (fun _ _=>by unfold g;positivity)
  have h2:0<=log (p:RR)/p:=divNN (logNN _) (by positivity)
  rw[sum_powerset_insert hp,sumEq rfl hS,sumAdd,←mulS,←mulS,hs,
   show plusMass (insert p P)=(1+g p)*plusMass P from prod_insert hp,sum_insert hp]
  linarith only[ht,mulL ht h0,mulNN (mulNN h0 h1) h2]

end A397051Transfer.Brun

-- A397051/Mertens.lean
namespace A397051Transfer.Brun
open scoped Classical

lemma plus_bound (z:NN) (hz:1<z):
  plusMass z.primesLE<=2*(1+4*log (z:RR)):=by
 let P:=z.primesLE
 have hp (p:NN) (hx:p∈P):=isPrime hx
 have hm:0<=plusMass P:=prod_nonneg (fun _ _=>by unfold g;positivity)
 have hq:=plus_moment hp
 have ht:=weighted_primes_le hz.le (P:=P) (fun p hx=>(inPrimes.mp hx).symm)
 have hh:=hq.trans (mulL ht hm)
 have hl:0<log (z:RR):=Real.log_pos (mod_cast hz)
 have hs:∑S∈support P (z^4),g (val S)<=1+4*log (z:RR):=by
  have H:=harmonic_le_one_add_log (z^4)
  rw[harmonic_eq_sum_Icc,Rat.cast_sum,castP,log_pow,nCast] at H
  simp only[Rat.cast_inv,Rat.cast_natCast] at H
  have sub:(support P (z^4)).image val⊆Icc 1 (z^4):=by
   intro d hd
   obtain ⟨S,hS,rfl⟩:=inImg.mp hd
   have ⟨hr,he⟩:=memF.mp hS
   exact inIcc.mpr ⟨val_pos (fun p h=>hp p (inPow.mp hr h)),he⟩
  rw[←sum_image (f:=g) (val_inj hp (show support P (z^4)⊆P.powerset from filtSub _ _))]
  exact (sumSubLe sub (f:=g) (fun _ _ _=>by unfold g;positivity)).trans H
 have he:∑S∈P.powerset,g (val S)=plusMass P:=by
  rw[plusMass,prod_one_add]
  exact sumEq rfl (fun S _=>(prod_g S).symm)
 have hb:(∑S∈P.powerset,g (val S))*(4*log (z:RR))<=
   (∑S∈P.powerset,g (val S)*log (val S:RR))+
   (∑S∈support P (z^4),g (val S))*(4*log (z:RR)):=by
  unfold support
  rw[sumM,sumM,sumF,←sumAdd]
  apply sumLe
  intro S _
  have h0:0<=g (val S):=by unfold g;positivity
  split
  ·exact leAddL (mulNN h0 (logNN _))
  ·rename_i h
   rw[add_zero]
   apply mulL _ h0
   have h1:=log_le_log (show (0:RR)<(z:RR)^4 by positivity)
    (show (z:RR)^4<=val S by exact_mod_cast (not_le.mp h).le)
   simpa using h1
 rw[he] at hb
 apply leMulR _ hl
 change plusMass P*_<=_
 linarith only[hb,hh,mulR hs hl.le]

lemma telescope_product {z:NN} (hz:1<=z):
  (∏p∈Icc 2 z,(1-(g p)^2))=(z+1)/(2*(z:RR)):=by
 induction z,hz using Nat.le_induction with
 |base=>norm_num
 |succ z hz ih=>
  rw[prod_Icc_succ_top (by omega),ih,g,castS]
  have h:(0:RR)<z:=mod_cast hz
  field_simp
  ring

lemma lower_piP {z:NN} (hz:1<z):1<=piP z*(4*(1+4*log (z:RR))):=by
 have h0:(0:RR)<z:=mod_cast hz.le
 have hs:z.primesLE⊆Icc 2 z:=fun p h=>
  inIcc.mpr ⟨(isPrime h).two_le,(inPrimes.mp h).1⟩
 have ht:(1:RR)/2<=piP z*plusMass z.primesLE:=by
  rw[piP,mass,plusMass,←prod_mul_distrib]
  have he (p:NN):(1-g p)*(1+g p)=1-g p^2:=by ring
  simp_rw[he]
  refine leT ?_ (prod_le_prod_of_subset_of_le_one hs ?_
   (fun p _ _=>sub_le_self _ (sqNN _)))
  ·rw[telescope_product hz.le]
   field_simp
   linarith
  ·intro p hp
   have hl:(1:RR)<=p:=by exact_mod_cast (show 1<=p by have:=inIcc.mp hp;omega)
   have h1:g p<=1:=inv_le_one_of_one_le₀ hl
   have h2:0<=g p:=by unfold g;positivity
   nlinarith
 linarith only[ht,mulL (plus_bound z hz) (piP_pos z).le]

def sieving (z:NN):=z.primesLE.filter (fun p=>5<p)
lemma sieving_sub (z:NN):sieving z⊆z.primesLE:=filtSub _ _
lemma upper_sieving {z:NN} (hz:5<=z):mass g (sieving z)*log (z:RR)<=4:=by
 have he:z.primesLE=({2,3,5}:FS NN)∪sieving z:=by
  ext p
  simp only[sieving,mem_union,mem_insert,mem_singleton,memF,inPrimes]
  by_cases h:5<p
  ·grind
  ·have hr:p.Prime↔p=2∨p=3∨p=5:=by interval_cases p<;>decide
   grind
 have hd:Disjoint ({2,3,5}:FS NN) (sieving z):=by
  apply disjoint_left.mpr
  intro p hp hp'
  simp only[mem_insert,mem_singleton] at hp
  have:=(memF.mp hp').2;omega
 have h:=upper_piP z (by omega)
 rw[piP,he,mass,prod_union hd] at h
 have hm:mass g {2,3,5}=4/15:=by norm_num[mass,g]
 change mass g {2,3,5}*mass g (sieving z)*_<=_ at h
 rw[hm] at h;linarith

end A397051Transfer.Brun

-- A397051/SieveOne.lean
namespace A397051Transfer.Brun
open scoped Classical

lemma prod_dvd {S:FS NN} (hs:∀p∈S,p.Prime) (x:NN):
  (∀p∈S,p∣x)↔val S∣x:=by
 induction S using Finset.induction_on with
 |empty=>simp[val]
 |@insert p S hp ih=>
  have h:=hs p (inIns _ _)
  have hr:∀q∈S,q.Prime:=fun q hq=>hs _ (memIns hq)
  have hc:p.Coprime (val S):=
   Nat.Coprime.prod_right (fun q hq=>(Nat.coprime_primes h (hr q hq)).mpr
    (by rintro rfl;exact hp hq))
  rw[forall_mem_insert,ih hr,show val (insert p S)=p*val S from prod_insert hp]
  exact ⟨fun h=>hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
   fun h=>⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩⟩

lemma meet_eq {α:Type*} (f:α->NN) (V:FS α) {S:FS NN}
  (hs:∀p∈S,p.Prime):
  meet f V S=V.filter (fun x=>val S∣f x):=by
 ext x;simp only[meet,memF,prod_dvd hs]

lemma support_card {P:FS NN} {D:NN} (hp:∀p∈P,p.Prime):
  (support P D).card<=D:=by
 have hs:support P D⊆P.powerset:=filtSub _ _
 have he:(support P D).image val⊆Icc 1 D:=by
  intro d hd
  obtain ⟨S,hS,rfl⟩:=inImg.mp hd
  exact inIcc.mpr ⟨val_pos (fun p h=>hp p (inPow.mp (hs hS) h)),(memF.mp hS).2⟩
 have hc:=cardLe he
 rw[card_image_of_injOn (val_inj hp hs),nCard] at hc
 omega

lemma support_primes {P:FS NN} {D:NN} (hp:∀p∈P,p.Prime)
  {S:FS NN} (hs:S∈support P D):∀p∈S,p.Prime:=
 fun p h=>hp p (inPow.mp (memF.mp hs).1 h)

lemma div_approx {m d:NN} (hd:0<d):
  |((m/d:NN):RR)-m/(d:RR)|<=1:=by
 have hp:(0:RR)<d:=mod_cast hd
 have hb:(m:RR)/d<=((m/d:NN):RR)+1:=by
  rw[divLe hp,add_mul,oneM]
  exact_mod_cast (Nat.lt_div_mul_add (a:=m) hd).le
 exact abs_le.mpr ⟨by linarith,by linarith[Nat.cast_div_le (m:=m) (n:=d) (α:=RR)]⟩

lemma count_multiples {a b d:NN} (hab:a<=b):
  (((Ioc a b).filter (fun i=>d∣i)).card:RR)=((b/d:NN):RR)-((a/d:NN):RR):=by
 have he:((Ioc a b).filter (fun i=>d∣i)).card+a/d=b/d:=by
  rw[←Nat.Ioc_filter_dvd_card_eq_div a,←Nat.Ioc_filter_dvd_card_eq_div b,
   ←Ioc_union_Ioc_eq_Ioc (nNN a) hab,filter_union,card_union_of_disjoint,add_comm]
  exact disjoint_left.mpr (fun i hi hj=>by
   have h₁:=(inIoc.mp (memF.mp hi).1).2
   have h₂:=(inIoc.mp (memF.mp hj).1).1;omega)
 rw[eq_sub_iff_add_eq];exact_mod_cast he

lemma is_sift {z x:NN} (hx:0<x):
  Rough z x↔∀p∈z.primesLE,¬p∣x:=
 ⟨fun r p h h'=>(not_lt.mpr (inPrimes.mp h).1)
  (r.2 p (isPrime h) h'),
  fun r=>⟨hx,fun p hp h=>lt_of_not_ge (fun a=>r p (inPrimes.mpr ⟨a,hp⟩) h)⟩⟩

lemma interval_lower {z:NN} (hz:0<z) (a H:NN):
  H/2*piP z<=(((Ioc a (a+H)).filter (Rough z)).card:RR)+2*(z:RR)^800:=by
 have ht:=fundamental id g hz (gval (subset_refl _)) (Ioc a (a+H)) (castNN H)
 have hp (p:NN) (h:p∈z.primesLE):=isPrime h
 have hu (S:FS NN) (h:S∈support z.primesLE (z^800)):
   err id (Ioc a (a+H)) H g S<=2:=by
  have hS:=support_primes hp h
  rw[err,prod_g,meet_eq id _ hS]
  simp only[id_eq]
  rw[count_multiples (by omega)]
  have h₁:=div_approx (m:=a+H) (val_pos hS)
  have h₂:=div_approx (m:=a) (val_pos hS)
  rw[castA,add_div] at h₁
  rw[←divEq]
  exact abs_le.mpr ⟨by linarith[abs_le.mp h₁,abs_le.mp h₂],
   by linarith[abs_le.mp h₁,abs_le.mp h₂]⟩
 have hc:=sumCard _ _ _ hu
 have hs:((support z.primesLE (z^800)).card:RR)<=(z:RR)^800:=by
  exact_mod_cast support_card (D:=z^800) hp
 have he:sift id (Ioc a (a+H)) z.primesLE=(Ioc a (a+H)).filter (Rough z):=by
  ext x;rw[sift,memF,memF]
  exact and_congr_right fun hx=>(is_sift (nPos (inIoc.mp hx).1)).symm
 rw[he] at ht
 rw[nsmulEq] at hc
 unfold piP
 linarith only[(abs_le.mp ht).1,hc,hs]

def blockSet (h w Q:NN) (R:FS NN):=
 (rng (10^(h+h))).filter (fun m=>ds (10^(h+h)*w+m)%Q∈R)
def blockSift (h w z Q:NN) (R:FS NN):=
 sift (fun m=>10^(h+h)*w+m) (blockSet h w Q R) (sieving z)

lemma block_upper {z Q h w:NN} (hz:0<z) (R:FS NN):
  ((blockSift h w z Q R).card:RR)<=
   2*((R.card:RR)/Q*10^(h+h))*mass g (sieving z)+
    ∑d∈moduli (z^800),|(hitCount h w Q R d:RR)-(R.card:RR)/Q*10^(h+h)/d|:=by
 let f (m:NN):=10^(h+h)*w+m
 let Y:=(R.card:RR)/Q*10^(h+h)
 have hy:0<=Y:=by unfold Y;positivity
 let P:=sieving z
 let A:=support P (z^800)
 have hp (p:NN) (h:p∈P):=isPrime (sieving_sub z h)
 have hs:A⊆P.powerset:=filtSub _ _
 have sub:A.image val⊆moduli (z^800):=by
  intro d hd
  obtain ⟨S,hS,rfl⟩:=inImg.mp hd
  have hsp:=support_primes hp hS
  refine memF.mpr ⟨inIcc.mpr ⟨val_pos hsp,(memF.mp hS).2⟩,?_⟩
  apply Nat.Coprime.prod_left
  intro p h
  have h₁:=(memF.mp (inPow.mp (hs hS) h)).2
  rw[show 30=2*(3*5) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,
   Nat.coprime_primes (hsp p h) Nat.prime_two,Nat.coprime_primes (hsp p h) Nat.prime_three,
   Nat.coprime_primes (hsp p h) (by decide:Nat.Prime 5)]
  omega
 have hT:=fundamental f g hz (gval (sieving_sub z)) (blockSet h w Q R) hy
 have hm:=mass_nonneg (gval (sieving_sub z))
 refine leT (b:=2*Y*mass g P+∑d∈A.image val,|(hitCount h w Q R d:RR)-Y/d|)
  ?_ (addLe leR (sumSubLe sub (fun _ _ _=>absN _)))
 rw[sum_image (val_inj hp hs)]
 have he (S:FS NN) (hS:S∈A):
   |(hitCount h w Q R (val S):RR)-Y/val S|=err f (blockSet h w Q R) Y g S:=by
  rw[err,meet_eq _ _ (support_primes hp hS),prod_g,divEq]
  simp only[hitCount,blockSet,f,filter_filter]
 rw[sumEq rfl he]
 change ((sift f (blockSet h w Q R) P).card:RR)<=_
 unfold P A
 linarith only[(abs_le.mp hT).2,mulNN hy hm]
end A397051Transfer.Brun

-- A397051/SectorCount.lean
namespace A397051Transfer.Grid

def box (X L A B:NN):=
 (Ioc A B ×ˢ Ioc 0 (X+L)).filter (fun v=>v.1*v.2∈Ioc X (X+L))

def pairs (V:FS (NN×NN)) (r s:NN):RR:=
 ∑v∈V,if r∣v.1∧s∣v.2 then 1 else 0

lemma scale_strip (X L a s:NN) (ha:0<a):
  (∑b∈Ioc 0 (X+L),if a*b∈Ioc X (X+L) then
   (if s∣b then (1:RR) else 0) else 0)=
   (((X+L)/a/s:NN):RR)-((X/a/s:NN):RR):=by
 have e:((Ioc 0 (X+L)).filter (fun b=>a*b∈Ioc X (X+L)))=
   Ioc (X/a) ((X+L)/a):=by
  ext b
  rw[memF,inIoc,inIoc,inIoc,nDivLt ha,nLeDiv ha,
   mulC b a]
  refine ⟨fun x=>x.2,fun h=>⟨⟨?_,?_⟩,h⟩⟩
  ·exact nePos (fun he=>by simp[he] at h)
  ·exact (nLeMulL _ ha).trans h.2
 rw[←sumF,e,←sumF,sumK,nsmulEq,mul1]
 exact Brun.count_multiples (nDivR (nLeAdd _ _))

lemma pairs_sum (X L A B r s:NN) (hr:0<r):
  pairs (box X L A B) r s=
   ∑m∈Ioc (A/r) (B/r),
    ((((X+L)/(r*s)/m:NN):RR)-((X/(r*s)/m:NN):RR)):=by
 let I:=(Ioc A B).filter (fun a=>r∣a)
 have e:I=(Ioc (A/r) (B/r)).image (fun m=>r*m):=by
  ext a
  rw[inImg]
  simp only[I,memF,inIoc,nDivLt hr,nLeDiv hr]
  constructor
  ·rintro ⟨h,m,rfl⟩
   exact ⟨m,by rwa[mulC],rfl⟩
  ·rintro ⟨m,h,rfl⟩
   exact ⟨by rwa[mulC],⟨m,rfl⟩⟩
 let f (a:NN):=∑b∈Ioc 0 (X+L),if a*b∈Ioc X (X+L) then
   (if s∣b then (1:RR) else 0) else 0
 have he:pairs (box X L A B) r s=∑a∈I,f a:=by
  rw[pairs,box,sumF,sum_product]
  unfold I
  rw[sumF]
  apply sumEq rfl
  intro a _
  by_cases h:r∣a<;>simp[f,h]
 rw[he,e,sum_image (fun u _ v _ h=>Nat.eq_of_mul_eq_mul_left hr h)]
 refine sumEq rfl (fun m hm=>?_)
 have hp:=nPos (inIoc.mp hm).1
 unfold f
 rw[scale_strip _ _ _ _ (by positivity)]
 simp only[Nat.div_div_eq_div_mul]
 rw[mul_right_comm r m s]

lemma harmonic_diff {a b:NN} (hab:a<=b):
  ∑m∈Ioc a b,1/(m:RR)=(harmonic b:RR)-(harmonic a:RR):=by
 have e (n:NN):(harmonic n:RR)=∑m∈Ioc 0 n,1/(m:RR):=by
  rw[harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only[Rat.cast_inv,Rat.cast_natCast,one_div]
  have he:Icc 1 n=Ioc 0 n:=by ext i;simp;omega
  rw[he]
 rw[e,e,←Ioc_union_Ioc_eq_Ioc (nNN a) hab,sum_union]
 ·ring
 ·exact disjoint_left.mpr (fun m h k=>(not_lt.mpr (inIoc.mp h).2) (inIoc.mp k).1)

lemma harmonic_near {A r:NN} (hr:0<r) (ha:0<A/r):
  |(harmonic (A/r):RR)-(log ((A:RR)/r)+Real.eulerMascheroniConstant)|<=
   1/((A/r:NN):RR):=by
 let k:=A/r
 have hk:(0:RR)<k:=mod_cast ha
 have hl:(k:RR)<=(A:RR)/r:=Nat.cast_div_le
 have hu:(A:RR)/r<=(k:RR)+1:=by
  rw[divLe (by positivity),add_mul,oneM]
  exact_mod_cast (Nat.lt_div_mul_add (a:=A) hr).le
 have ht:=log_le_log hk hl
 have ht':=log_le_log (hk.trans_le hl) hu
 have h₁:=eulerMascheroniSeq_lt_eulerMascheroniConstant k
 have h₂:=eulerMascheroniConstant_lt_eulerMascheroniSeq' k
 rw[eulerMascheroniSeq] at h₁
 rw[eulerMascheroniSeq',if_neg ha.ne'] at h₂
 have he:=log_le_sub_one_of_pos (show (0:RR)<((k:RR)+1)/k by positivity)
 rw[log_div (by positivity) hk.ne',add_div,div_self hk.ne'] at he
 change |(harmonic k:RR)-_|<=1/(k:RR)
 exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma floor_as_fract (X r s m:NN):
  (((X/(r*s)/m:NN):RR))=((X:RR)/(r*s))/m-Int.fract (((X:RR)/(r*s))/m):=by
 rw[Int.fract,sub_sub_cancel,←Int.natCast_floor_eq_floor (by positivity),
  Int.cast_natCast,Nat.floor_div_natCast,←castM,Nat.floor_div_natCast,Nat.floor_natCast]

end A397051Transfer.Grid

-- A397051/PairEstimate.lean
namespace A397051Transfer.Grid

structure Region (H D X L A B:NN):Prop where
 big:100<=D
 tall:D^250<=H
 lo:H^2<=X
 hi:X+L<=D*H^2
 span:L<=8*H
 first:H<=D*A
 last:B<=D^2*H
 le:A<=B

variable {H D X L A B r s:NN}

lemma Region.large (u:Region H D X L A B):(100:RR)<=D:=mod_cast u.big
lemma Region.very (u:Region H D X L A B):(D:RR)^250<=H:=mod_cast u.tall
lemma Region.Dpos (u:Region H D X L A B):0<D:=by linarith[u.big]
lemma Region.Hpos (u:Region H D X L A B):0<H:=
 (Nat.pow_pos u.Dpos).trans_le u.tall
lemma Region.Apos (u:Region H D X L A B):0<A:=
 nePos (fun h=>by have:=u.first;rw[h,mul_zero] at this;exact u.Hpos.not_ge this)

lemma Region.sector (u:Region H D X L A B) (hr:0<r) (hr':r<=D):
  Sector H D (A/r) (B/r):=by
 have hd:=u.Dpos
 have hp:D^3<=H:=(nPowR hd (by decide:3<=250)).trans u.tall
 have hs:2<=A/r:=by
  rw[nLeDiv hr]
  apply Nat.le_of_mul_le_mul_left _ hd
  refine leT ?_ (hp.trans u.first)
  rw[show D^3=D*(D*D) by ring]
  exact nMulL _ (nMulLe (by linarith[u.big]) hr')
 refine ⟨u.large,u.very,hs,?_,nDivR u.le,?_⟩
 ·have ha:A<=D^2*(A/r):=by
   refine (Nat.lt_mul_div_succ A hr).le.trans ?_
   rw[sq,mulA]
   exact nMulLe hr' (by
    have:=nMulR (A/r) (by linarith[u.big]:2<=D);omega)
  exact_mod_cast (u.first.trans (nMulL _ ha)).trans_eq
   (show D*(D^2*(A/r))=D^3*(A/r) by ring)
 ·exact_mod_cast (divSelf B r).trans u.last

lemma Region.fraction (u:Region H D X L A B) (hr:0<r) (hr':r<=D)
  (hs:0<s) (hs':s<=D) {Y:NN} (h₁:X<=Y) (h₂:Y<=X+L):
  |(∑m∈Ioc (A/r) (B/r),Int.fract (((Y:RR)/(r*s))/m))-
   ((Ioc (A/r) (B/r)).card:RR)*average ((D^8)^4)|<=H/(D:RR)^5:=by
 have hd:=u.Dpos
 apply sector_discrepancy (u.sector hr hr')
 ·have ha:(r:RR)*s<=(D:RR)^2:=by exact_mod_cast
   (show r*s<=D^2 by rw[sq];exact nMulLe hr' hs')
  have hb:(H:RR)^2<=(Y:RR):=mod_cast u.lo.trans h₁
  rw[←mulDiv,leDiv (by positivity),mulC ((D:RR)^2)]
  gcongr
 ·have ha:(1:RR)<=(r:RR)*s:=mod_cast nMulPos hr hs
  exact (div_le_self (castNN _) ha).trans (mod_cast h₂.trans u.hi)

lemma Region.harmonic (u:Region H D X L A B) (hr:0<r) (hr':r<=D)
  (hs:0<s):
  |(L:RR)/(r*s)*(∑m∈Ioc (A/r) (B/r),1/(m:RR))-
   ((L:RR)*log ((B:RR)/A))/(r*s)|<=H/(D:RR)^5:=by
 have hd:=u.Dpos
 have hh:=u.Hpos
 have h:=u.sector hr hr'
 have hp:0<A/r:=by linarith[h.start]
 have hb:0<B:=u.Apos.trans_le u.le
 have ha:=u.Apos
 have hl:=harmonic_near hr hp
 have hu:=(harmonic_near hr (hp.trans_le h.stop)).trans
  (invLe (show (0:RR)<(A/r:NN) by exact_mod_cast hp)
   (show ((A/r:NN):RR)<=(B/r:NN) by exact_mod_cast h.stop))
 rw[Real.log_div (by positivity) (by positivity)] at hl hu
 have he:|(∑m∈Ioc (A/r) (B/r),1/(m:RR))-log ((B:RR)/A)|<=
   2/((A/r:NN):RR):=by
  rw[harmonic_diff h.stop,log_div (by positivity) (by positivity)]
  rw[show (2:RR)/((A/r:NN):RR)=2*(1/((A/r:NN):RR)) by ring]
  exact abs_le.mpr ⟨by linarith[abs_le.mp hl,abs_le.mp hu],
   by linarith[abs_le.mp hl,abs_le.mp hu]⟩
 have hL:(L:RR)/(r*s)<=8*H:=
  (div_le_self (by positivity) (mod_cast nMulPos hr hs)).trans
   (mod_cast u.span)
 rw[mul_div_right_comm,←mul_sub,abs_mul,absNN (by positivity:(0:RR)<=L/(r*s))]
 refine (mulLe hL he (absN _) (by positivity)).trans ?_
 apply leT (b:=16*(D:RR)^3)
 ·rw[←mulDiv,divLe (by positivity)]
  linarith only[h.left]
 ·rw[leDiv (by positivity)]
  calc
   _<=(D:RR)*D^3*D^5:=by gcongr;linarith[u.large]
   _=(D:RR)^9:=by ring
   _<=_:=h.Hsmall _ (by decide)

lemma pair_estimate (u:Region H D X L A B) (hr:0<r) (hr':r<=D)
  (hs:0<s) (hs':s<=D):
  |pairs (box X L A B) r s-((L:RR)*log ((B:RR)/A))/(r*s)|<=H/(D:RR)^4:=by
 have he (m:NN):
   (((X+L)/(r*s)/m:NN):RR)-((X/(r*s)/m:NN):RR)=
   L/((r:RR)*s)*(1/(m:RR))-Int.fract ((((X+L:NN):RR)/(r*s))/m)+
    Int.fract (((X:RR)/(r*s))/m):=by
  rw[floor_as_fract,floor_as_fract,castA]
  ring
 have hd:=u.Dpos
 have hu:=u.fraction hr hr' hs hs' (nLeAdd X L) leR
 have hl:=u.fraction hr hr' hs hs' leR (nLeAdd X L)
 have hh:=u.harmonic hr hr' hs
 have hpay:3*(H/(D:RR)^5)<=H/(D:RR)^4:=by
  field_simp
  nlinarith[u.large,castNN (α:=RR) H]
 rw[pairs_sum _ _ _ _ _ _ hr,sumEq rfl (fun m _=>he m),
  sumAdd,sumSub,←mulS]
 exact abs_le.mpr ⟨by linarith only[abs_le.mp hl,abs_le.mp hu,abs_le.mp hh,hpay],
  by linarith only[abs_le.mp hl,abs_le.mp hu,abs_le.mp hh,hpay]⟩

end A397051Transfer.Grid

-- A397051/TwoSieve.lean
namespace A397051Transfer.Grid
open Finset hiding val
open Brun
open scoped Classical

def mult (v:NN×NN):=v.1*v.2

lemma paired_insert (V:FS (NN×NN)) (S:FS NN) {p r s:NN}
  (hp:p.Prime) (hr:p.Coprime r) (hs:p.Coprime s):
  pairs (meet mult V (insert p S)) r s=
   pairs (meet mult V S) (p*r) s+pairs (meet mult V S) r (p*s)-
   pairs (meet mult V S) (p*r) (p*s):=by
 have he:meet mult V (insert p S)=(meet mult V S).filter (fun v=>p∣mult v):=by
  ext x;simp only[meet,memF,forall_mem_insert];tauto
 have hd {d:NN} (h:p.Coprime d) (a:NN):p*d∣a↔p∣a∧d∣a:=
  ⟨fun ha=>⟨dvd_trans (dvd_mul_right _ _) ha,dvd_trans (dvd_mul_left _ _) ha⟩,
   fun ha=>h.mul_dvd_of_dvd_of_dvd ha.1 ha.2⟩
 rw[he,pairs,pairs,pairs,pairs,sumF,←sumAdd,←sumSub]
 refine sumEq rfl (fun v _=>?_)
 simp only[mult,hp.dvd_mul,hd hr,hd hs]
 by_cases ha:p∣v.1<;>by_cases hb:p∣v.2<;>simp[ha,hb]

lemma product_main (Y G:RR) (p r s:NN):
  Y/(↑(p*r:NN)*(s:RR))*G+Y/((r:RR)*↑(p*s:NN))*G-
   Y/(↑(p*r:NN)*(↑(p*s:NN):RR))*G=Y/(r*(s:RR))*(h p*G):=by
 simp only[castM,h,g,divEq,mul_inv]
 ring

lemma uniform_error {D:NN} {V:FS (NN×NN)} {Y E:RR}
  (hE:0<=E) (he:∀r:NN,0<r->r<=D->∀s:NN,0<s->s<=D->
   |pairs V r s-Y/(r*(s:RR))|<=E) (S:FS NN) (hP:∀p∈S,p.Prime)
  (r s:NN) (hr:0<r) (hs:0<s) (hr':val S*r<=D) (hs':val S*s<=D)
  (hcop:∀p∈S,p.Coprime r∧p.Coprime s):
  |pairs (meet mult V S) r s-Y/(r*(s:RR))*(∏p∈S,h p)|<=(val S:RR)^2*E:=by
 induction S using Finset.induction_on generalizing r s with
 |empty=>
  simp only[val,prod_empty,oneM] at hr' hs'
  simpa[meet,val] using he r hr hr' s hs hs'
 |@insert p S hp ih=>
  have hp':=hP p (inIns _ _)
  have hp0:=hp'.pos
  have hp2:(2:RR)<=p:=mod_cast hp'.two_le
  have hg (a:NN) (ha:a∈S):=hP a (memIns ha)
  have hk (a:NN) (ha:a∈S):=hcop a (memIns ha)
  have hc (a:NN) (ha:a∈S):=(Nat.coprime_primes (hg a ha) hp').mpr
   (show a≠p from fun h=>hp (h ▸ ha))
  have hpr (a:NN) (ha:a∈S):=(hc a ha).mul_right (hk a ha).1
  have hps (a:NN) (ha:a∈S):=(hc a ha).mul_right (hk a ha).2
  have ⟨h₁,h₂⟩:=hcop p (inIns _ _)
  have hv:val (insert p S)=p*val S:=prod_insert hp
  rw[hv,mulC p,mulA] at hr' hs'
  have er:=ih hg (p*r) s (nMulPos hp0 hr) hs hr'
   ((nMulL _ (nLeMulL _ hp0)).trans hs')
   (fun a ha=>⟨hpr a ha,(hk a ha).2⟩)
  have es:=ih hg r (p*s) hr (nMulPos hp0 hs)
   ((nMulL _ (nLeMulL _ hp0)).trans hr') hs'
   (fun a ha=>⟨(hk a ha).1,hps a ha⟩)
  have eb:=ih hg (p*r) (p*s) (nMulPos hp0 hr) (nMulPos hp0 hs) hr' hs'
   (fun a ha=>⟨hpr a ha,hps a ha⟩)
  rw[paired_insert V S hp' h₁ h₂,prod_insert hp,←product_main,hv,castM p (val S),mulP]
  have hpay:=mulR (by nlinarith:(3:RR)<=p^2)
   (show 0<=(val S:RR)^2*E by positivity)
  exact abs_le.mpr ⟨by linarith only[abs_le.mp er,abs_le.mp es,abs_le.mp eb,hpay],
   by linarith only[abs_le.mp er,abs_le.mp es,abs_le.mp eb,hpay]⟩

lemma region_sieve {H X L A B z:NN} (hz:0<z) (u:Region H (z^800) X L A B):
  ((sift mult (box X L A B) z.primesLE).card:RR)<=
   2*((L:RR)*log ((B:RR)/A))*(piP z)^2+H/(z^800:NN):=by
 let D:=z^800
 let Y:=(L:RR)*log ((B:RR)/A)
 let V:=box X L A B
 have hd:0<D:=u.Dpos
 have ha:(0:RR)<A:=mod_cast u.Apos
 have hy:0<=Y:=mulNN (castNN _) (log_nonneg
  ((one_le_div ha).mpr (mod_cast u.le)))
 have hth:=fundamental mult h hz (hval z) V hy
 have he (S:FS NN) (hs:S∈support z.primesLE D):
   err mult V Y h S<=(D:RR)^2*(H/(D:RR)^4):=by
  have hp:=support_primes (fun p h=>isPrime h) hs
  have hS:=(memF.mp hs).2
  have hpair (r:NN) (hr:0<r) (hr':r<=D) (s:NN) (hs:0<s) (hs':s<=D):=
   pair_estimate u hr hr' hs hs'
  have ht:=uniform_error (by positivity) hpair S hp 1 1 Nat.one_pos Nat.one_pos
   (by simpa using hS) (by simpa using hS) (by simp)
  have eh:pairs (meet mult V S) 1 1=((meet mult V S).card:RR):=by
   simp[pairs]
  change |pairs (meet mult V S) 1 1-Y/((1:NN)*((1:NN):RR))*_|<=(val S:RR)^2*(H/(D:RR)^4) at ht
  rw[eh,cast1,oneM,div_one] at ht
  unfold err
  exact ht.trans (by gcongr)
 have hsum:=sumCard _ _ _ he
 rw[nsmulEq] at hsum
 have hc:((support z.primesLE D).card:RR)<=D:=by
  exact_mod_cast support_card (D:=D) (fun p hp=>isPrime hp)
 have hpay:∑S∈support z.primesLE D,err mult V Y h S<=H/(D:RR):=
  hsum.trans ((mulR hc (by positivity)).trans (eqLe (by field_simp)))
 rw[hmass] at hth
 change ((sift mult V z.primesLE).card:RR)<=2*Y*(piP z)^2+H/(D:RR)
 change |((sift mult V z.primesLE).card:RR)-Y*(piP z)^2|<=
  Y/2*(piP z)^2+∑S∈support z.primesLE D,err mult V Y h S at hth
 linarith only[(abs_le.mp hth).2,hpay,mulNN hy (sqNN (piP z))]
end A397051Transfer.Grid

-- A397051/ShortRule.lean
namespace A397051Transfer.Brun
open scoped Classical

def width (t:NN):NN:=10^(4000*t+4000*t)
def Rule (W z:NN) (F:NN->Prop) (B:RR):=
 ∀V:FS NN,(∀x∈V,x≠1∧Rough z x∧F x)->
  ∀D L:RR,0<D->D*W<=L->
  (∀x∈V,∀y∈V,((x:RR)-y)*D<=L)->
  (V.card:RR)*log (W:RR)*D<=B*L

variable {t z Q:NN}
lemma block_cost (hQ:0<Q) {R:FS NN} (hR:R⊆rng Q)
  {ε:RR} (hε:0<ε):
  ∀ᶠt:NN in topF,∀w:NN,
   ((blockSift (4000*t) w (10^t) Q R).card:RR)*log (width t:RR)<=
    (64000*((R.card:RR)/Q)+ε)*width t:=by
 have hl:=log_pos (by norm_num:(1:RR)<10)
 have ht:Tends (fun t:NN=>4000*t) topF topF:=
  tendsto_atTop_mono (fun t=>nLeMulL t (by decide:0<4000)) tendsto_id
 filter_upwards[ht.eventually (digit_distribution hQ 2),evGe 1,
  (castTop (R:=RR)).eventually_ge_atTop
   (2*log 10*((Q:RR)*(3*(1+2*log 10)))/ε)] with t hd ht hc
 intro w
 let m:=4000*t
 let q:=10^t
 have hq:5<=q:=leT (by decide:5<=10^1)
  (nPowR (by decide) ht)
 let E:=∑d∈moduli (q^800),
   |(hitCount m w Q R d:RR)-(R.card:RR)/Q*10^(m+m)/d|
 have hh:(m:RR)^2*E<=Q*(3*(1+2*log 10)*(width t:RR)):=by
  have hu:(q^800)^4<=10^m:=by
   unfold q m
   rw[←powM,←powM]
   exact nPowR (by decide) (by omega)
  simpa only[width,castP,nCast] using hd _ hu w R hR
 have hw:log (width t:RR)=2*m*log 10:=by
  rw[width,castP,nCast,log_pow,castA];unfold m;ring
 have hwq:log (width t:RR)=8000*log (q:RR):=by
  unfold q
  rw[hw,castP,nCast,log_pow]
  unfold m;push_cast;ring
 have he:E*log (width t:RR)<=ε*width t:=by
  have hp:(0:RR)< m:=by unfold m;positivity
  have h₀:2*log 10*((Q:RR)*(3*(1+2*log 10)))<=m*ε:=
   (divLe hε).mp (hc.trans (by exact_mod_cast (show t<=m by unfold m;omega)))
  rw[hw]
  apply leMulL _ hp
  linarith only[mulL hh hl.le,
   mulR h₀ (castNN (α:=RR) (width t))]
 have hh':=block_upper (h:=m) (w:=w) (Q:=Q) (z:=q) (by omega) R
 have hm:=upper_sieving hq
 have hx:(10:RR)^(m+m)=width t:=by unfold width m;push_cast;rfl
 unfold E at he
 rw[hx] at hh' he
 apply leT (mulR hh' (logNN _))
 rw[add_mul,add_mul]
 apply addLe _ he
 rw[hwq]
 linarith only[mulL hm
  (by positivity:0<=(R.card:RR)/Q*width t)]

lemma rule_of_cost {t z Q:NN} (hz:10^t<=z) (hz':10<=z) {R:FS NN}
  {F:NN->Prop} (hF:∀x:NN,10<=x->F x->ds x%Q∈R)
  {B:RR} (hb:0<=B) (h:∀w:NN,
   ((blockSift (4000*t) w (10^t) Q R).card:RR)*log (width t:RR)<=B*width t):
  Rule (width t) z F (3*B):=by
 intro V hv D L hD hL hspan
 let W:=width t
 have hw:0<W:=by unfold W width;positivity
 have h1:0<=L:=leT (by positivity) hL
 by_cases hV:V.Nonempty
 ·let a:=V.min' hV
  let b:=V.max' hV
  have ha:a∈V:=min'_mem _ hV
  have hb':b∈V:=max'_mem _ hV
  have hab:a/W<=b/W:=nDivR (le_max' _ _ ha)
  let J:=Icc (a/W) (b/W)
  have hj:(J.card:RR)*W<=(b:RR)-a+2*W:=by
   have hn:J.card*W+a<=b+2*W:=by
    unfold J
    have eq:(Icc (a/W) (b/W)).card+a/W=b/W+1:=by rw[nCard];omega
    have eq':=congrArg (·*W) eq
    rw[Nat.add_mul,Nat.add_mul,oneM] at eq'
    have h:=Nat.lt_div_mul_add (a:=a) hw
    have h':=divMulLe b W
    omega
   have hn':(J.card:RR)*W+a<=b+2*(W:RR):=mod_cast hn
   linarith
  have hc:(J.card:RR)*W*D<=3*L:=
   (mulR hj hD.le).trans (by
    change D*(W:RR)<=L at hL
    linarith only[hL,hspan b hb' a ha])
  have hvw:Set.MapsTo (·/W) (↑V:Set NN) J:=by
   intro x hx
   exact inIcc.mpr ⟨nDivR (min'_le _ _ hx),
    nDivR (le_max' _ _ hx)⟩
  have per (w:NN):
    ((V.filter fun x=>x/W=w).card:RR)*log (W:RR)<=B*W:=by
   have sub:(V.filter fun x=>x/W=w).card<=(blockSift (4000*t) w (10^t) Q R).card:=by
    apply card_le_card_of_injOn (fun x=>x%W)
    ·intro x hx
     have ⟨hr,hw'⟩:=memF.mp hx
     have ⟨hn,hx,hfx⟩:=hv x hr
     have ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd hn
     have hx10:10<=x:=hz'.trans ((hx.2 p hp hd).le.trans (dvdLe hx.1 hd))
     have he:10^(4000*t+4000*t)*w+x%W=x:=by rw[←hw'];exact divMod x W
     refine memF.mpr ⟨memF.mpr ⟨memR.mpr (modLt x hw),?_⟩,?_⟩
     ·rw[he];exact hF x hx10 hfx
     ·intro p hp
      dsimp only
      rw[he]
      exact (is_sift hx.1).mp hx p
       (inPrimes.mpr ⟨(inPrimes.mp (sieving_sub _ hp)).1.trans hz,
        isPrime (sieving_sub _ hp)⟩)
    ·intro x hx y hy he
     change x%W=y%W at he
     have h₁:=(memF.mp hx).2
     have h₂:=(memF.mp hy).2
     calc
      x=W*(x/W)+x%W:=(divMod x W).symm
      _=y:=by rw[h₁,←h₂,he,divMod]
   exact (mulR (Nat.cast_le.mpr sub) (logNN _)).trans (h w)
  rw[card_eq_sum_card_fiberwise hvw,Nat.cast_sum,sumM]
  have ht:=sumLe (s:=J) (fun w _=>per w)
  rw[sumK,nsmulEq] at ht
  exact (mulR ht hD.le).trans
   (by linarith only[mulL hc hb])
 ·rw[not_nonempty_iff_eq_empty.mp hV]
  simp only[card_empty,cast0,zero_mul]
  positivity
end A397051Transfer.Brun

-- A397051/Rules.lean
namespace A397051Transfer.Brun
open scoped Classical

def Obstruction (T:Set NN):Prop:=
 ∀δ:RR,0<δ->∃(Q:NN) (R:FS NN),0<Q∧R⊆rng Q∧
  (R.card:RR)/Q<δ∧∀x:NN,10<=x->x∈T->ds x%Q∈R

lemma width_ge (t:NN):10^t<=width t:=nPowR (by decide) (by omega)
lemma width_top:Tends width topF topF:=
 tendsto_atTop_mono width_ge (tendsto_pow_atTop_atTop_of_one_lt (by decide:1<(10:NN)))

lemma rules {T:Set NN} (ho:Obstruction T) {ε:RR} (hε:0<ε):
  ∀ᶠt:NN in topF,∀z:NN,width t<=z->
   Rule (width t) z (fun _=>True) 200000∧Rule (width t) z (·∈T) ε:=by
 have ⟨Q,R,hQ,hR,hδ,hF⟩:=ho (ε/1000000) (by positivity)
 have up:=block_cost hQ hR (show 0<ε/6 by positivity)
 have un:=block_cost (by decide:0<1) (subset_refl _) pos1
 filter_upwards[up,un,width_top.eventually_ge_atTop 10] with t ht hn hw
 intro z hz
 have hl:=width_ge t |>.trans hz
 have ha:∀x:NN,10<=x->True->ds x%1∈rng 1:=by intro x _ _;exact memR.mpr (modLt _ Nat.one_pos)
 have hup:=rule_of_cost hl (hw.trans hz) hF (by positivity) ht
 have hun:=rule_of_cost hl (hw.trans hz) ha (by positivity) hn
 have mono {F:NN->Prop} {B C:RR} (h:Rule (width t) z F B) (hc:B<=C):
   Rule (width t) z F C:=by
  intro V hv D L hD hL hs
  exact (h V hv D L hD hL hs).trans (mulR hc
   (leT (by positivity) hL))
 exact ⟨mono hun (by norm_num),mono hup (by linarith)⟩

lemma nonunit {x z:NN} (hr:Rough z x) (h:x≠1):z<x:=by
 have ⟨p,hp,hd⟩:=Nat.exists_prime_and_dvd h
 exact (hr.2 p hp hd).trans_le (dvdLe hr.1 hd)

lemma budget_le {y:NN} (hy:1<=y):budget y<=1+log (y:RR):=by
 refine leT (eqLe ?_) (harmonic_le_one_add_log _)
 rw[harmonic_eq_sum_Icc,Rat.cast_sum,show Icc 1 y=insert 1 (Icc 2 y) by ext i;simp;omega,
  sum_insert (by simp)]
 simp only[Rat.cast_inv,Rat.cast_natCast,cast1,inv_one,budget,one_div,Rat.cast_one]

lemma thin_by_rule {W z:NN} (hw:W<=z) (hl:0<log (W:RR))
  {y:NN} {F:NN->Prop} {B K:RR} (hk:0<=K)
  (hr:Rule W z F B) (hpay:B*budget y<=K*log (W:RR))
  {D:FS NN} (hd:∀x∈D,x≠1∧Rough z x∧F x):
  Thin D y K:=by
 intro i hi _
 let V:=D.filter (·<=i)
 by_cases hv:V.Nonempty
 ·have ⟨x,hx⟩:=hv
  have ⟨h₁,h₂⟩:=memF.mp hx
  have hh:=hd x h₁
  have hwi:=hw.trans ((nonunit hh.2.1 hh.1).le.trans h₂)
  have hu:=hr V (fun _ h=>hd _ (memF.mp h).1) 1 i pos1
   (by rw[oneM];exact_mod_cast hwi) (fun a ha b _=>by
    have:(a:RR)<=i:=mod_cast (memF.mp ha).2
    linarith[castNN (α:=RR) b])
  apply leMulR _ hl
  change (V.card:RR)*_*_<=_
  linarith only[mulR hu (budget_pos y).le,
   mulR hpay (castNN (α:=RR) i)]
 ·change (V.card:RR)*_<=_
  rw[not_nonempty_iff_eq_empty.mp hv,card_empty,cast0,zero_mul]
  positivity

lemma fibre_by_rule {W z n d:NN} (hl:0<log (W:RR))
  {F:NN->Prop} {B C:RR} (hr:Rule W z F B)
  (hd:1<=d) (hW:d*(W:RR)<=5*u n^8) (hpay:B*(5*u n^8)<=C*log (W:RR))
  (h1:d∉short n)
  {V:FS NN} (hv:∀x∈V,x∈fibre n z d∧F x):
  (V.card:RR)<=C/d:=by
 have hp:(0:RR)<d:=mod_cast hd
 have hu:=hr V (by
  intro x hx
  have ⟨h,h'⟩:=hv x hx
  have ⟨_,hr,hdx⟩:=memF.mp h
  exact ⟨fun he=>h1 (by simpa[he] using hdx),hr,h'⟩) d _ hp hW (by
   intro x hx y hy
   have xx:=(abs_le.mp (memF.mp (memF.mp (hv x hx).1).2.2).2.2).2
   have yy:=(abs_le.mp (memF.mp (memF.mp (hv y hy).1).2.2).2.2).1
   unfold centered at xx yy
   push_cast at xx yy
   linarith)
 rw[leDiv hp]
 apply leMulR _ hl
 linarith only[hu,hpay]

end A397051Transfer.Brun

-- A397051/CenterGeometry.lean
namespace A397051Transfer.Brun
open Grid
open scoped Classical

structure Stage (n H W z:NN):Prop where
 w0:100<=W
 wz:W<=z
 h0:(z^800)^250<=H
 h1:H^2<=n
 h2:n<(H+1)^2
 rate:log (z:RR)=100000000*log (W:RR)
 span:log (H:RR)<=1000000*log (z:RR)

variable {n H W z:NN}
def pivot (n H:NN):=9*n/2-4*H

lemma Stage.z0 (s:Stage n H W z):100<=z:=s.w0.trans s.wz
lemma Stage.zp (s:Stage n H W z):0<z:=by linarith[s.z0]
lemma Stage.wp (s:Stage n H W z):0<W:=by linarith[s.w0]
lemma Stage.wD (s:Stage n H W z):2*W<=z^800:=by
 exact (nMulLe (by linarith[s.z0]:2<=z) s.wz).trans
  (by rw[←sq];exact nPowR s.zp (by decide))
lemma Stage.d0 (s:Stage n H W z):100<=z^800:=
 s.z0.trans (lePow s.zp (by decide))
lemma Stage.dh (s:Stage n H W z):z^800<=H:=
 (lePow (by linarith[s.d0]:1<=z^800) (by decide:250≠0)).trans s.h0
lemma Stage.wh (s:Stage n H W z):W<=H:=by linarith[s.wD,s.dh]
lemma Stage.hbig (s:Stage n H W z):100<=H:=s.w0.trans s.wh
lemma Stage.hp (s:Stage n H W z):0<H:=by linarith[s.hbig]
lemma Stage.y1 (s:Stage n H W z):1<=H/W:=Nat.div_pos s.wh s.wp
lemma Stage.yh (s:Stage n H W z):H<=2*W*(H/W):=by
 have h:W<=H/W*W:=nLeMulL _ s.y1
 rw[mulA,mulC W]
 linarith[Nat.lt_div_mul_add (a:=H) s.wp]
lemma Stage.X (s:Stage n H W z):
  H^2<=pivot n H∧pivot n H+8*H<=20*H^2∧
  9*n-1<=2*pivot n H+8*H∧2*pivot n H+8*H<=9*n:=by
 have h₁:100*H<=H^2:=by nlinarith[s.hbig]
 have h₂:n<=2*H^2:=by nlinarith[s.hbig,s.h2]
 have h₃:=s.h1
 unfold pivot
 omega

lemma Stage.region (s:Stage n H W z):
  Region H (z^800) (pivot n H) (8*H) (H/W) (20*H*W):=by
 let D:=z^800
 have hw:=s.wD
 have ha:=s.X
 refine ⟨s.d0,s.h0,ha.1,ha.2.1.trans (nMulR _ (by linarith[s.d0])),
  leR,s.yh.trans (nMulR _ hw),?_,?_⟩
 ·rw[show 20*H*W=20*W*H by ring,sq]
  exact nMulR _ (nMulLe (by linarith[s.d0]) (by linarith))
 ·exact (divSelf _ _).trans ((nLeMulL H (by decide:0<20)).trans
   (nLeMulR _ s.wp))

lemma Stage.Hbounds (s:Stage n H W z):
  (H:RR)<=u n^8∧u n^8<=H+(1:RR):=by
 have h:(u n^8)^2=n:=by rw[←powM,show 8*2=16 by decide,u_pow]
 constructor
 ·apply le_of_sq_le_sq _ (by positivity)
  rw[h];exact_mod_cast s.h1
 ·apply le_of_sq_le_sq _ (by positivity)
  rw[h];exact_mod_cast s.h2.le

lemma Stage.short_le (s:Stage n H W z) {x:NN} (hx:x∈short n):
  x∈Ioc (pivot n H) (pivot n H+8*H):=by
 have ht:=(memF.mp hx).2.2
 unfold centered at ht
 have hh:(100:RR)<=H:=mod_cast s.hbig
 have hl:9*n<=2*pivot n H+8*H+1:=by have:=s.X.2.2.1;omega
 have he:9*(n:RR)<=2*pivot n H+8*H+1:=mod_cast hl
 have hu:2*(pivot n H:RR)+8*H<=9*n:=mod_cast s.X.2.2.2
 exact inIoc.mpr ⟨by exact_mod_cast (show (pivot n H:RR)<x by linarith[abs_le.mp ht,s.Hbounds.2]),
  by exact_mod_cast (show (x:RR)<=pivot n H+8*H by linarith[abs_le.mp ht,s.Hbounds.2])⟩

lemma Stage.in_pool (s:Stage n H W z):
  (Ioc (9*n/2) (9*n/2+H)).filter (Rough z)⊆pool n z:=by
 intro x hx
 have ⟨hr,ha⟩:=memF.mp hx
 have ⟨hl,hu⟩:=inIoc.mp hr
 have hn:100*H<=n:=by nlinarith[s.hbig,s.h1]
 refine memF.mpr ⟨memF.mpr ⟨memR.mpr (by omega),ha.1,?_⟩,ha⟩
 have he:9*(n:RR)<=2*x:=by exact_mod_cast (show 9*n<=2*x by omega)
 have he':2*(x:RR)<=9*n+2*H:=by exact_mod_cast (show 2*x<=9*n+2*H by omega)
 unfold centered
 exact abs_le.mpr ⟨by linarith[s.Hbounds.1,castNN (α:=RR) H],
  by linarith[s.Hbounds.1,castNN (α:=RR) H]⟩

lemma Stage.mid_cover (s:Stage n H W z):
  middle n z (H/W)⊆
  (sift mult (box (pivot n H) (8*H) (H/W) (20*H*W)) z.primesLE).image mult:=by
 intro k hk
 obtain ⟨h,a,b,ha,hb,rfl⟩:=memF.mp hk
 have ⟨hS,hr⟩:=memF.mp h
 have hI:=s.short_le hS
 have hU:=(inIoc.mp hI).2
 have hD:=(nDivLt s.wp).mp hb
 have hu:a<=20*H*W:=by
  apply Nat.le_of_mul_le_mul_right _ s.hp
  calc
   _<=a*(b*W):=nMulL a hD.le
   _=a*b*W:=by ring
   _<=20*H^2*W:=nMulR _ (hU.trans s.X.2.1)
   _=_:=by ring
 have hv:b<=pivot n H+8*H:=
  (nLeMulL b (nPos ha)).trans hU
 exact inImg.mpr ⟨(a,b),memF.mpr ⟨memF.mpr
  ⟨mem_product.mpr ⟨inIoc.mpr ⟨ha,hu⟩,inIoc.mpr ⟨nPos hb,hv⟩⟩,hI⟩,
   (is_sift hr.1).mp hr⟩,rfl⟩

end A397051Transfer.Brun

-- A397051/CenterBounds.lean
namespace A397051Transfer.Brun
open Grid
open scoped Classical

def quota (H z:NN):=(H:RR)/(1000*log (z:RR))
def reserve:RR:=10^25
def tiny:RR:=1/10^50

variable {n H W z:NN}
lemma Stage.logW (s:Stage n H W z):1<=log (W:RR):=by
 rw[←Real.exp_le_exp,expLn (mod_cast s.wp)]
 exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3<=W by linarith[s.w0]))
lemma Stage.logZ (s:Stage n H W z):1<=log (z:RR):=by linarith[s.logW,s.rate]

lemma Stage.z_tall (s:Stage n H W z):(z:RR)^100<=H:=by
 exact_mod_cast (nPowR s.zp (by decide:100<=800)).trans s.dh

lemma Stage.z_error (s:Stage n H W z):
  1000000*log (z:RR)<=(z:RR)^800∧
  1000000*log (z:RR)*(z:RR)^800<=H:=by
 have h:(100:RR)<=z:=mod_cast s.z0
 have hz:1<=(z:RR):=by linarith
 have h1:1000000*log (z:RR)<=(z:RR)^800:=by
  calc
   _<=(100:RR)^3*z:=by norm_num;linarith[logSub (by linarith:(0:RR)<z)]
   _<=(z:RR)^3*z:=by gcongr
   _=(z:RR)^4:=by ring
   _<=_:=powR hz (by decide)
 have he:((z:RR)^800)^2<=H:=by
  exact_mod_cast (nPowR (Nat.pow_pos s.zp (n:=800))
   (by decide:2<=250)).trans s.h0
 exact ⟨h1,(mulR h1 (by positivity)).trans ((sq _).ge.trans he)⟩

lemma Stage.quota_large (s:Stage n H W z):u n^6<=quota H z:=by
 have hp:=s.hp
 have hd:(100:RR)<=z:=mod_cast s.z0
 have hl:0<log (z:RR):=pos1.trans_le s.logZ
 have hv:0<u n:=by
  have hn:=lt_of_lt_of_le (Nat.pow_pos hp (n:=2)) s.h1
  unfold u;positivity
 have hh:2000*log (z:RR)<=u n^2:=by
  have h1:2000*log (z:RR)<=(z:RR)^3:=by
   calc
    _<=(z:RR)^2*z:=mulLe (by nlinarith)
     (by linarith[log_le_sub_one_of_pos (by linarith:(0:RR)<z)]) hl.le (by positivity)
    _=_:=by ring
  apply h1.trans
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:4≠0)).mp
  rw[←powM,←powM]
  exact (powR (by linarith:1<=(z:RR)) (by decide:3*4<=100)).trans
   (s.z_tall.trans s.Hbounds.1)
 rw[quota,leDiv (by positivity)]
 have hb:(100:RR)<=H:=mod_cast s.hbig
 linarith only[mulL hh (by positivity:0<=u n^6),s.Hbounds.2,hb]

lemma Stage.pool (s:Stage n H W z):
  4*quota H z<=((A397051Transfer.pool n z).card:RR):=by
 have hp:=s.hp
 have hz:=s.zp
 have hl:0<log (z:RR):=pos1.trans_le s.logZ
 have hm:=lower_piP (show 1<z by linarith[s.z0])
 have hmp:=piP_pos z
 have hh:1<=20*log (z:RR)*piP z:=by
  linarith only[hm,mulR s.logZ hmp.le]
 have ha:=interval_lower s.zp (9*n/2) H
 have hb:(((Ioc (9*n/2) (9*n/2+H)).filter (Rough z)).card:RR)<=
   (A397051Transfer.pool n z).card:=mod_cast cardLe s.in_pool
 rw[quota,←mulDiv,divLe (by positivity)]
 linarith only[mulR hh (castNN (α:=RR) H),
  mulR ha hl.le,mulR hb hl.le,
  s.z_error.2,castNN (α:=RR) H]

lemma Stage.span_ratio (s:Stage n H W z):
  log (((20*H*W:NN):RR)/(H/W:NN))<=3*log (W:RR):=by
 have hy:=s.y1
 have hw:=s.wp
 have hh:=s.hp
 have h:(20*H*W:NN)<=W^3*(H/W):=by
  calc
   _<=20*(2*W*(H/W))*W:=nMulR _ (nMulL _ s.yh)
   _=40*W^2*(H/W):=by ring
   _<=W*W^2*(H/W):=by gcongr;linarith[s.w0]
   _=_:=by ring
 have hu:(((20*H*W:NN):RR)/(H/W:NN))<=(W:RR)^3:=
  (divLe (by positivity)).mpr (mod_cast h)
 simpa only[log_pow,nCast] using log_le_log (by positivity) hu

lemma Stage.middle (s:Stage n H W z):
  ((A397051Transfer.middle n z (H/W)).card:RR)<=quota H z:=by
 have hm:=region_sieve s.zp s.region
 have hc:=(cardLe s.mid_cover).trans card_image_le
 have hz:=s.zp
 have hl:0<log (z:RR):=pos1.trans_le s.logZ
 have hp:=piP_pos z
 refine leT (mod_cast hc) (hm.trans ?_)
 rw[castM,nCast,castP,quota,leDiv (by positivity),add_mul]
 have hi:=powL (mulNN hp.le hl.le) (upper_piP z hz) 2
 have hu:log (((20*H*W:NN):RR)/(H/W:NN))<=3*log (z:RR)/100000000:=by
  linarith only[s.rate,s.span_ratio]
 have h₁:2*(8*(H:RR)*log (((20*H*W:NN):RR)/(H/W:NN)))*(piP z)^2*
   (1000*log (z:RR))<=H/2:=by
  linarith only[mulR hu
   (show 0<=H*(piP z)^2*log (z:RR) by positivity),
   mulL hi (castNN (α:=RR) H),castNN (α:=RR) H]
 have h₂:(H:RR)/z^800*(1000*log (z:RR))<=H/2:=by
  rw[divMul,divLe (by positivity)]
  linarith only[mulL s.z_error.1 (castNN (α:=RR) H),
   mulNN (castNN (α:=RR) H) hl.le]
 linarith only[h₁,h₂]

end A397051Transfer.Brun

-- A397051/CenterMass.lean
namespace A397051Transfer.Brun
open scoped Classical

variable {n H W z:NN}
lemma Stage.ybudget (s:Stage n H W z):
  budget (H/W)<=1000000000000000*log (W:RR):=by
 have he:=logLe (show (0:RR)<(H/W:NN) by exact_mod_cast s.y1)
  (show ((H/W:NN):RR)<=H by exact_mod_cast divSelf H W)
 exact (budget_le s.y1).trans (by linarith[s.logW,s.rate,s.span])

lemma Stage.not_short (s:Stage n H W z) {d:NN} (hd:d<=H/W):d∉short n:=by
 intro hx
 have he:=(inIoc.mp (s.short_le hx)).1
 have hh:=s.X.1
 exact he.not_ge (((hd.trans (divSelf H W)).trans
  (lePow s.hp (by decide:2≠0))).trans hh)

lemma Stage.upper_pay (s:Stage n H W z):
  200000*(5*u n^8)<=quota H z*reserve*log (W:RR)∧
  tiny*(5*u n^8)<=quota H z/reserve*log (W:RR):=by
 have hh:u n^8<=2*H:=by
  have hb:(100:RR)<=H:=mod_cast s.hbig
  linarith only[s.Hbounds.2,hb]
 have hl:0<log (W:RR):=pos1.trans_le s.logW
 rw[quota,s.rate]
 unfold reserve tiny
 constructor<;>field_simp<;>linarith[castNN (α:=RR) H]

lemma Stage.rough_estimates (s:Stage n H W z) {T:Set NN} (ht:IsSieve T)
  (hr:Rule W z (fun _=>True) 200000)
  (hm:Rule W z (·∈T) tiny):
  RoughEstimates T n z (H/W) (quota H z) reserve:=by
 have hl:0<log (W:RR):=pos1.trans_le s.logW
 have hd (d:NN) (h:d∈small z (H/W)):1<=d∧d<=H/W:=
  inIcc.mp (memF.mp h).1
 have hw (d:NN) (h:d∈small z (H/W)):d*(W:RR)<=5*u n^8:=by
  have he:(d:RR)*W<=H:=mod_cast (nLeDiv s.wp).mp (hd d h).2
  linarith only[he,s.Hbounds.1,castNN (α:=RR) H]
 refine ⟨s.y1,by unfold reserve;positivity,s.quota_large,s.pool,s.middle,?_,?_,?_,?_⟩
 ·refine thin_by_rule s.wz hl (by norm_num[reserve]) hr ?_ ?_
  ·unfold reserve;linarith only[s.ybudget,s.logW]
  ·intro x hx
   exact ⟨ne_of_mem_erase hx,(memF.mp (mem_of_mem_erase hx)).2,trivial⟩
 ·refine thin_by_rule s.wz hl (by norm_num[reserve]) hm ?_ ?_
  ·unfold reserve tiny;linarith only[s.ybudget,s.logW]
  ·intro x hx
   have ⟨h,h'⟩:=memF.mp hx
   have hx2:=((ht x).mp h').1
   exact ⟨by omega,(memF.mp h).2,h'⟩
 ·intro d h
  exact fibre_by_rule hl hr (hd d h).1 (hw d h) s.upper_pay.1
   (s.not_short (hd d h).2) (fun _ hp=>⟨hp,trivial⟩)
 ·intro d h
  exact fibre_by_rule hl hm (hd d h).1 (hw d h) s.upper_pay.2
   (s.not_short (hd d h).2) (fun _ hp=>memF.mp hp)

def step:NN:=8000*100000000*800*250
lemma schedule {t n:NN} (ht:1<=t)
  (h:t=Nat.log 10 n.sqrt/step):
  Stage n n.sqrt (width t) ((width t)^100000000):=by
 have hstep:0<step:=by unfold step;positivity
 let W:=width t
 let z:=W^100000000
 have hw:100<=W:=
  (show 100=10^2 by decide).le.trans (nPowR (by decide:0<10)
   (show 2<=4000*t+4000*t by omega))
 have hW:0<W:=by linarith
 have hz:W<=z:=lePow hW (by decide)
 have hz':0<z:=hW.trans_le hz
 have hc:(z^800)^250=10^(t*step):=by
  unfold z W width step
  rw[←powM,←powM,←powM]
  rw[show 4000*t+4000*t=8000*t by omega]
  simp only[Nat.mul_assoc,Nat.mul_left_comm,nMulC]
 have ht':t*step<=Nat.log 10 n.sqrt:=h ▸ divMulLe _ _
 have hp:0<n.sqrt:=nePos (by
  intro he
  simp[he] at ht'
  omega)
 have hu:n.sqrt<=((z^800)^250)^2:=by
  rw[hc,←powM]
  refine (Nat.lt_pow_succ_log_self (by decide:1<10) n.sqrt).le.trans
   (nPowR (by decide) ?_)
  have hb:=Nat.lt_div_mul_add (a:=Nat.log 10 n.sqrt) hstep
  rw[←h] at hb
  have ht'':=nLeMulL step ht
  omega
 refine ⟨hw,hz,hc.le.trans (Nat.pow_le_of_le_log hp.ne' ht'),
  by rw[sq];exact Nat.sqrt_le _,Nat.lt_succ_sqrt' _,?_,?_⟩
 ·rw[castP,log_pow];norm_num
 ·have hm:=log_le_log (show (0:RR)<n.sqrt by exact_mod_cast hp)
   (show (n.sqrt:RR)<=(((z^800)^250)^2:NN) by exact_mod_cast hu)
  rw[castP,castP,castP,log_pow,log_pow,log_pow] at hm
  norm_num only[nCast] at hm
  change _<=1000000*log (z:RR)
  linarith only[hm,logNN z]

lemma mass_of_obstruction {T:Set NN} (ht:IsSieve T) (ho:Obstruction T):
  CentralMass T:=by
 have ⟨t₀,h₀⟩:=eventually_atTop.1 ((rules ho
  (show 0<tiny by unfold tiny;positivity)).and (evGe 1))
 let M:=10^(t₀*step)
 filter_upwards[evGe (M*M)] with n hn
 have ht':t₀<=Nat.log 10 n.sqrt/step:=
  (nLeDiv (by unfold step;positivity)).mpr
   (Nat.le_log_of_pow_le (by decide) (Nat.le_sqrt.mpr hn))
 have ⟨h,hl⟩:=h₀ _ ht'
 have s:=schedule hl (n:=n) rfl
 have ⟨hr,hm⟩:=h _ s.wz
 exact mass_of_rough (s.rough_estimates ht hr hm)

end A397051Transfer.Brun

-- A397051/HarmonicTransfer.lean
namespace A397051Transfer
open scoped Classical

lemma sqrt_u (n:NN):√(n:RR)=u n^8:=by
 have h:(u n^8)^2=n:=by
  rw[←powM,show 8*2=16 by decide,u_pow]
 exact h ▸ (Real.sqrt_sq (by positivity:0<=u n^8))

def lengthWindow (k:NN):FS NN:=
 Icc (2*k/9) (2*k/9+⌊√(k:RR)/5⌋₊)

lemma window_size (k:NN):√(k:RR)/5<=((lengthWindow k).card:RR):=by
 unfold lengthWindow
 rw[nCard,show 2*k/9+⌊√(k:RR)/5⌋₊+1-2*k/9=⌊√(k:RR)/5⌋₊+1 by omega,castS]
 exact (Nat.lt_floor_add_one _).le

lemma window_spec {k n:NN} (hk:45<=k) (hn:n∈lengthWindow k):
  2*k/9<=n∧n<=k∧|centered n k|<=5*√(n:RR):=by
 have ⟨hl,hr⟩:=inIcc.mp hn
 have h1:5<=(n:RR):=by exact_mod_cast (show 5<=n by omega)
 have h2:(k:RR)<=5*n:=by exact_mod_cast (show k<=5*n by omega)
 have h3:2*(k:RR)<=9*n+8:=by exact_mod_cast (show 2*k<=9*n+8 by omega)
 have h4:9*(n:RR)<=2*k+9*(⌊√(k:RR)/5⌋₊:RR):=by
  exact_mod_cast (show 9*n<=2*k+9*⌊√(k:RR)/5⌋₊ by omega)
 have h5:=Nat.floor_le (by positivity:(0:RR)<=√(k:RR)/5)
 have h6:45<=(k:RR):=mod_cast hk
 have h7:√(k:RR)<=k:=sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
 have h8:2<=√(n:RR):=Real.le_sqrt_of_sq_le (by linarith)
 have h9:√(k:RR)<=5/2*√(n:RR):=by
  apply sqrt_le_iff.mpr
  rw[mulP,sq_sqrt (castNN _)]
  exact ⟨by positivity,by linarith⟩
 refine ⟨hl,?_,?_⟩
 ·exact_mod_cast (show (n:RR)<=k by linarith)
 ·unfold centered
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end A397051Transfer

-- A397051/DigitRecip.lean
namespace A397051Transfer
open scoped Classical

lemma weighted_multiplicity {p k:NN} (hp:p<10^k):
  (∑n∈rng (k+1),if p<10^n then (p:RR)/10^n else 0)<=2-p/(10:RR)^k:=by
 induction k with
 |zero=>
  have h:p=0:=by simpa using hp
  simp[h]
 |succ k ih=>
  rw[sumSucc,if_pos hp]
  by_cases h:p<10^k
  ·rw[pow_succ (10:RR)]
   have h0:0<=(p:RR)/10^k:=by positivity
   rw[←div_div]
   linarith[ih h]
  ·have hz:∀n∈rng (k+1),¬ p<10^n:=by
    intro n hn
    exact not_lt.mpr ((nPowR (by decide:0<10)
     (ltSucc (memR.mp hn))).trans (not_lt.mp h))
   rw[sum_eq_zero (fun n hn=>if_neg (hz n hn))]
   have hx:(p:RR)/10^(k+1)<1:=by
    rw[div_lt_iff₀ (by positivity),oneM]
    exact_mod_cast hp
   linarith

def slicePrimes (k:NN):=(rng (10^k)).filter (fun p=>p.Prime∧ds p=k)

lemma digit_recip_bound (k:NN):
  ∑n∈rng (k+1),primeSlice n k/10^n<=2*recip (slicePrimes k):=by
 have he:∀n∈rng (k+1),
   primeSlice n k/10^n=
   ∑p∈slicePrimes k,(if p<10^n then 1/(10:RR)^n else 0):=by
  intro n hn
  have hsub:=nPowR (by decide:0<10) (ltSucc (memR.mp hn))
  have he:((slicePrimes k).filter (fun p=>p<10^n))=
    ((rng (10^n)).filter fun p=>p.Prime∧ds p=k):=by
   ext p
   simp only[slicePrimes,memF,memR]
   exact ⟨fun ⟨⟨_,hp⟩,hr⟩=>⟨hr,hp⟩,fun ⟨hr,hp⟩=>⟨⟨hr.trans_le hsub,hp⟩,hr⟩⟩
  rw[←sumF,he,sumK,nsmulEq,←mulDiv,mul1,primeSlice]
 rw[sumEq rfl he,sumC,recip,mulS]
 apply sumLe
 intro p hp
 have ⟨hr,hpr,_⟩:=memF.mp hp
 have hp0:(0:RR)<p:=mod_cast hpr.pos
 apply leMulL _ hp0
 rw[mulS,mul_left_comm (p:RR) 2,mul_one_div,div_self hp0.ne',mul1]
 have hx:=weighted_multiplicity (memR.mp hr)
 refine leT ?_ (leT hx (sub_le_self 2 (by positivity)))
 apply sumLe
 intro n _
 split<;>simp[divEq]

lemma slice_selected {T:Set NN} (hT:IsSieve T) {k p:NN} (hk:allowed T k)
  (hp:p∈slicePrimes k):p.Prime∧p∈T:=by
 have ⟨_,hpr,he⟩:=memF.mp hp
 refine ⟨hpr,(hT p).mpr ⟨hpr.two_le,fun d hd _=>?_⟩⟩
 change ¬ d∣ds p
 rw[he]
 exact hk.2 d hd

lemma slice_disjoint (D:FS NN):
  Set.PairwiseDisjoint (D:Set NN) slicePrimes:=by
 intro i _ j _ hne
 refine Finset.disjoint_left.mpr (fun p hi hj=>hne ?_)
 exact (memF.mp hi).2.2.symm.trans (memF.mp hj).2.2

lemma prime_omitted {T:Set NN} (hT:IsSieve T) {p:NN} (hp:p.Prime)
  (h:p∉T):allowed T p:=by
 refine ⟨hp.pos,fun d hd hdv=>?_⟩
 rcases (Nat.dvd_prime hp).mp hdv with rfl|rfl
 ·have:=((hT 1).mp hd).1
  omega
 ·exact h hd

end A397051Transfer

-- A397051/MarkedPrimes.lean
namespace A397051Transfer
open scoped Classical

def unitsMod (Q:NN):=(rng Q).filter (fun a=>Q.Coprime a)

lemma density_units {F:FS NN} (hp:∀p∈F,p.Prime):
  let Q:=∏p∈F,p
  ((unitsMod Q).card:RR)/Q<=exp (- recip F):=by
 intro Q
 have hQ:0<Q:=prod_pos (fun p h=>(hp p h).pos)
 have hQr:(0:RR)<Q:=mod_cast hQ
 have he:=congrArg (fun r:ℚ=>(r:RR)) (Nat.totient_eq_mul_prod_factors Q)
 simp only[Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
  Rat.cast_inv] at he
 have e:Q.primeFactors=F:=Nat.primeFactors_prod hp
 rw[e] at he
 unfold unitsMod
 rw[←Nat.totient_eq_card_coprime,he,mul_div_cancel_left₀ _ hQr.ne',recip,
  ←sum_neg_distrib,Real.exp_sum]
 apply Finset.prod_le_prod
 ·intro p hp'
  have h1:(1:RR)<=p:=mod_cast (hp _ hp').pos
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
 ·intro p _
  rw[one_div,sub_eq_add_neg,add_comm]
  exact leExp _

end A397051Transfer

-- A397051/FreeMinor.lean
namespace MoranCount.Minor
open ArithmeticFunction
open Harmonic
variable {X x d:NN} {y:CC}
lemma free_mesh_size (g:Good X) (hd:d∈levels X):
  mesh X d<=cutoff X^3:=by
 have he:d<=9*len X:=(inIcc.mp hd).2
 have hh:=he.trans ((R_large g).trans (R_small g))
 rw[mesh,pow_succ',sq]
 exact nMulR _ hh

lemma free_mesh_four (g:Good X) (hd:d∈levels X):
  mesh X d^4<=10^(24*short X):=by
 refine (nPowL (free_mesh_size g hd) 4).trans ?_
 rw[←powM,cutoff,←powM]
 exact nPowR (by decide) (by omega)

lemma free_mesh_error (g:Good X) (hd:d∈levels X):
  mesh X d*10^(2*(24*short X))*P X<=X:=by
 refine leT ?_ (cutoff_power g)
 have he:(10:NN)^(2*(24*short X))=cutoff X^48:=by
  rw[cutoff,←powM,show 2*(24*short X)=short X*48 by ring]
 rw[he]
 refine (nMulLe (nMulR _ (free_mesh_size g hd)) (P_small g)).trans ?_
 rw[←powA,←pow_succ]
 exact nPowR (cutoff_pos X) (by decide)

lemma free_all_blocks (g:Good X) (hy:Strong X y) (hd:d∈levels X):
  AllBlocks y d (cutoff X) X (P X):=by
 intro m n hm hn hmn hratio
 have hR:=R_large g
 have hs:=R_small g
 have hl:=g.lenmin
 have hd':d<=R X:=((inIcc.mp hd).2).trans hR
 have hp:=(cutoff_pos X).trans_le hm
 have hq:=(cutoff_pos X).trans_le hn
 have hr:0<R X:=by omega
 let Z:=m*R X^2
 have hz:0<Z:=by unfold Z;positivity
 have hm':m<=Z:=nLeMulR m (Nat.pow_pos hr (n:=2))
 let k:=len Z
 have hk:short X<=k:=(Nat.le_log_of_pow_le (by decide:1<10)
  (hm.trans hm')).trans (leSucc _)
 have htop:Z<10^(2*len X):=by
  have h₁:m<10^(len X+1):=by
   rw[pow_succ']
   linarith[(nLeMulR m hq).trans hmn,pow_above X]
  have h₂:R X^2<=10^(short X*2):=by
   rw[powM]
   exact nPowL hs _
  exact ((Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos hr (n:=2))).trans_le
   (nMulL _ h₂)).trans_le
   (by rw[←powA];exact nPowR (by decide) (by unfold short;omega))
 have hlk:k<=2*len X:=Nat.log_lt_of_lt_pow hz.ne' htop
 refine ⟨k,?_⟩
 change Params y m n (R X) k
 refine ⟨by omega,hs.trans hn,hratio.trans (nMulR _ hd'),(pow_above Z).le,
   ?_,by omega,decay_paid g hy hk⟩
 have hh:10^k<=10*Z:=by exact_mod_cast pow_below hz
 exact hh.trans (eqLe (by unfold Z;ring))
lemma free_cost_bound (g:Good X) (hy:Strong X y) (hd:d∈levels X):
  ∑v∈Icc 1 (mesh X d),cost y (24*short X) X v<=
   20000*(len X:RR)^3*X/P X:=by
 have hp:(0:RR)<P X:=mod_cast P_pos X
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have h₀:(1:RR)<=X:=by exact_mod_cast (show 1<=X by linarith[g.base])
 have h₁:mesh X d<=X:=(free_mesh_size g hd).trans
  ((nPowR (cutoff_pos X) (by decide:3<=99)).trans (cutoff_power g))
 have hl:L (mesh X d)<=20*(len X:RR):=(L_mono h₁).trans (L_cap X)
 have hl':=L_pos (mesh X d)
 have h₂:decay y^(24*short X-1)<=1/(P X:RR):=by
  rw[leDiv hp,mulC]
  have h₃:P X<=R X^12:=
   (lePow (P_pos X) (by decide:2≠0)).trans
    (lePow (show 1<=R X from (P_pos X).trans_le (lePow (P_pos X)
     (by decide:2≠0))) (by decide:12≠0))
  have hp':=decay_pos hy.1
  exact (mulR (show (P X:RR)<=(R X:RR)^12 by exact_mod_cast h₃)
   (by positivity)).trans (decay_paid g hy (by omega))
 have hm:(mesh X d:RR)*10^(2*(24*short X))<=(X:RR)/P X:=by
  rw[leDiv hp]
  exact_mod_cast free_mesh_error g hd
 have h₄:=decay_pos hy.1
 have h₅:1+L (mesh X d)^3<=9000*(len X:RR)^3:=by
  linarith[powL hl'.le hl 3,pow1 hk (n:=3)]
 refine (total_cost hy.1 (free_mesh_four g hd) X).trans ?_
 refine (addLe (mulLe (mulLe (show (X:RR)+1<=2*X by linarith) h₂
  (by positivity) (by positivity)) h₅ (by positivity) (by positivity)) hm).trans ?_
 field_simp
 linarith[pow1 hk (n:=3)]

lemma free_lambda_bound (g:Good X) (hy:Strong X y) (hd:d∈levels X) (hx:d*x<=X):
  ‖∑n∈Icc 1 x,(vonMangoldt n:CC)*y^S (d*n)‖<=
   100000000*X/(len X:RR)^5:=by
 have hd':0<d:=(inIcc.mp hd).1
 have hp:(0:RR)<P X:=mod_cast P_pos X
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hk':(0:RR)<len X:=by linarith
 have he:100000000*(X:RR)/(len X:RR)^5=100000000*(len X:RR)^5*X/P X:=by
  rw[P,castP];field_simp
 rw[he]
 rcases le_total x (cutoff X) with h|h
 ·exact ((head hy.1 d x).trans (small_head g h)).trans (by gcongr;norm_num)
 have hb:=high_bound hy.1 hd' (free_all_blocks g hy hd) (cutoff_pos _) h hx
 have hc:=free_cost_bound g hy hd
 refine (lambda_cut hy.1 hd' hx h (cutoff_pos _) (24*short X)).trans ?_
 refine (addLe (addLe (small_head g leR)
  (mulL hc (by positivity))) hb).trans ?_
 have hl:=L_pos X
 have h₁:=powL hl.le (L_cap X) 2
 have h₂:4*(len X:RR)*(30*L X^2*X/P X)<=48000*(len X:RR)^5*X/P X:=by
  refine leT (b:=4*(len X:RR)*(30*(20*(len X:RR))^2*X/P X)) (by gcongr) ?_
  rw[show 4*(len X:RR)*(30*(20*(len X:RR))^2*X/P X)=48000*(len X:RR)^3*X/P X by ring]
  gcongr
  norm_num
 refine (addLe (addLe leR (mulR
  (mulL h₁ (by norm_num:(0:RR)<=8)) (by positivity))) h₂).trans ?_
 rw[show 20*(len X:RR)^5*X/P X+8*(20*(len X:RR))^2*(20000*(len X:RR)^3*X/P X)+
  48000*(len X:RR)^5*X/P X=64048020*(len X:RR)^5*X/P X by ring]
 gcongr
 norm_num

lemma free_digit_prime_bound:
  ∃C:RR,0<C∧∀X:NN,Good X->∀d∈levels X,∀y:CC,Strong X y->
   ‖∑p∈rng (X/d+1) with p.Prime,y^S (d*p)‖<=C*X/(len X:RR)^5:=by
 have ⟨K,hK⟩:=Chebyshev.psi_sub_theta_le_mul_sqrt
 have hc (x:RR):Chebyshev.psi x-Chebyshev.theta x<=|K| *√x:=
  (hK x).trans (mulR (le_abs_self _) (rootNN _))
 refine ⟨2*(100000000+|K|),by positivity,?_⟩
 intro X g d hd y hy
 have hk:(0:RR)<len X:=mod_cast len_pos X
 have hh (i:NN):‖y^S (d*i)‖=1:=by rw[normP,hy.1,one_pow]
 have hl:(len X:RR)^5<=√X:=by
  rw[Real.le_sqrt (by positivity) (by positivity),←powM]
  exact_mod_cast (P_small g).trans (cutoff_le g)
 have hs:√(X:RR)<=X/(len X:RR)^5:=by
  rw[leDiv (by positivity)]
  exact (mulL hl (rootNN _)).trans
   (Real.mul_self_sqrt (by positivity)).le
 refine (Vaughan.primes_of_lambda hh (by positivity) (absN K) hc (divSelf X d)
  (fun x hx=>free_lambda_bound g hy hd ((nMulL d hx).trans
   (Nat.mul_div_le _ _)))).trans ?_
 exact (mulL (addLe leR
  (mulL hs (absN _))) (by norm_num:(0:RR)<=2)).trans
   (eqLe (by ring))
end MoranCount.Minor

-- A397051/FreeSample.lean
namespace MoranCount.Free
open Harmonic Decimal

def factor (X:NN):=ln X/X
def basket (X d:NN):=(rng (X+1)).filter fun p=>p.Prime∧p%9=d%9
def amount (X d:NN):=factor X*(basket X d).card
def unitPay (X d:NN):=factor X*(basket X d).card/(X/9:NN)
def actual (X d j:NN):=(factor X:CC)*∑p∈basket X d,phase X d j p
def gap (X d j:NN):=actual X d j-(unitPay X d:CC)*∑i∈refs X d,phase X d j (i+1)
def counts (X d:NN):=((basket X d).filter fun p=>S p=d).card

lemma basket_bound {X d p:NN} (hp:p∈basket X d):p<=X:=
 ltSucc (memR.mp (memF.mp hp).1)

lemma class_wave {X d D U j h:NN} (hj:j∈Icc D U)
  (hh:¬10∣h) {E:RR} (he:PrimeLinear X 1 D U E):
  ‖∑p∈basket X d,wave (grid j) h p‖<=E:=by
 simpa only[filter_filter,basket,id_eq,oneM,Nat.div_one] using sieve
  (s:=(rng (X/1+1)).filter Nat.Prime) (u:=id) Nat.one_pos d hj hh he

def recorded (X d:NN):(NN->CC) →ₗ[CC] CC where
 toFun:=fun f=>(factor X:CC)*∑p∈basket X d,f p-
  (unitPay X d:CC)*∑i∈refs X d,f (i+1)
 map_add':=by
  intro f g
  simp only[Pi.add_apply,sumAdd]
  ring
 map_smul':=by
  intro c f
  simp only[Pi.smul_apply,smulEq,RingHom.id_apply,←mulS]
  ring

lemma recorded_apply (X d:NN) (f:NN->CC):
  recorded X d f=(factor X:CC)*∑p∈basket X d,f p-
  (unitPay X d:CC)*∑i∈refs X d,f (i+1):=rfl

lemma factor_nn (X:NN):0<=factor X:=by unfold factor;positivity
lemma unitPay_nn (X d:NN):0<=unitPay X d:=by unfold unitPay factor;positivity

lemma unitPay_mass {X:NN} (hx:9<=X) (d:NN):
  unitPay X d*(refs X d).card=amount X d:=by
 rw[ref_card,unitPay,div_mul_cancel₀ _ (Decimal.Bpos hx).ne']
 rfl

lemma recorded_constant {X:NN} (hx:9<=X) (d:NN):recorded X d 1=0:=by
 rw[recorded_apply]
 simp only[Pi.one_apply,sumK,nsmulEq,mul1]
 have h:=congrArg (fun x:RR=>(x:CC)) (unitPay_mass hx d)
 simp only[Complex.ofReal_mul,ofNatR,amount] at h
 rw[h,sub_self]

lemma recorded_bound (X d:NN) (f:NN->CC):
  ‖recorded X d f‖<=factor X*‖∑p∈basket X d,f p‖+
   unitPay X d*‖∑i∈refs X d,f (i+1)‖:=by
 rw[recorded_apply]
 refine (normSub _ _).trans ?_
 rw[normM,normM,normR,normR,rNorm,rNorm,
  absNN (factor_nn _),absNN (unitPay_nn _ _)]

lemma recorded_sup {X:NN} (hx:9<=X) (d:NN) {f:NN->CC} {C:RR}
  (hf:∀x,‖f x‖<=C):‖recorded X d f‖<=2*amount X d*C:=by
 have h (s:FS NN) (g:NN->NN):‖∑i∈s,f (g i)‖<=s.card*C:=by
  rw[←nsmulEq]
  exact (normSum _ _).trans (sumCard _ _ _ (fun i _=>hf (g i)))
 refine (recorded_bound X d f).trans ((addLe
  (mulL (h _ (fun p=>p)) (factor_nn _))
  (mulL (h _ (fun i=>i+1)) (unitPay_nn _ _))).trans ?_)
 rw[←mulA,←mulA (unitPay X d),unitPay_mass hx]
 exact eqLe (by unfold amount;ring)

lemma recorded_total {X d:NN} (f:NN->CC):
  ‖recorded X d f‖<=(factor X+unitPay X d)*∑x∈rng (10^len X),‖f x‖:=by
 have h (s:FS NN) (g:NN->NN) (hg:Set.InjOn g ↑s) (hb:∀i∈s,g i<=X):
   ‖∑i∈s,f (g i)‖<=∑x∈rng (10^len X),‖f x‖:=by
  rw[←sum_image (f:=f) hg]
  refine (normSum _ _).trans (sumSubLe ?_ (fun _ _ _=>normNN _))
  intro x hx
  obtain ⟨i,hi,rfl⟩:=inImg.mp hx
  exact memR.mpr ((hb i hi).trans_lt (pow_above X))
 rw[add_mul]
 exact (recorded_bound _ _ f).trans (addLe
  (mulL (h _ (fun p=>p) (fun _ _ _ _ he=>he) (fun _ hp=>basket_bound hp)) (factor_nn _))
  (mulL (h _ (fun i=>i+1) (fun _ _ _ _ he=>
   Nat.add_right_cancel he) (fun _ hi=>(memR.mp (memF.mp hi).1).trans_le
    (ref_le X))) (unitPay_nn _ _)))

def fee (X d U:NN) (E:RR):=factor X*E+unitPay X d*(9*(grid U:RR))

lemma recorded_small {X d D U:NN} (hx:9<=X) {E:RR}
  (he:PrimeLinear X 1 D U E):Small D U (recorded X d) (fee X d U E):=by
 refine ⟨recorded_constant hx d,?_⟩
 intro j hj h hh
 exact (recorded_bound _ _ _).trans (addLe
  (mulL (class_wave hj hh he) (factor_nn _))
  (mulL (reference_wave X d hj hh) (unitPay_nn _ _)))

lemma class_estimate {X d D U:NN} (hx:9<=X) {E:RR}
  (hE:0<=E) (he:PrimeLinear X 1 D U E)
  {I:FS NN} (hI:I⊆Icc D U) (hi:I⊆rng (len X)) (H:NN)
  {z:CC} (hz:z.re=0) (hz':‖z‖<=1) (h:‖z‖*(rng (len X) \ I).card<=1)
  {B:RR} (hb:1<=B) (hc:(I.card:RR)*loss U<=B):
  ‖recorded X d (char z (rng (len X)))‖<=
   2*amount X d*(2*(‖z‖*(rng (len X) \ I).card))+
   ((factor X+unitPay X d)*(10^len X*remCost (len X) H z)+
   (H:RR)*B^H*fee X d U E):=by
 have he':0<=fee X d U E:=by
  have h₁:=factor_nn X
  have h₂:=unitPay_nn X d
  unfold fee
  positivity
 have h₁:=recorded_sup hx d (f:=char z (rng (len X))-char z I)
  (fun x=>char_diff hi hz h x)
 have h₂:=(recorded_total (X:=X) (d:=d) (char z I-poly z I H)).trans
  (mulL (remainder (H:=H) hi h) (add_nonneg (factor_nn _) (unitPay_nn _ _)))
 have h₃:=polynomial he' (recorded_small hx he) hI H hz' hb hc
 rw[map_sub] at h₁ h₂
 exact (norm_le_norm_sub_add _ (recorded X d (char z I))).trans (addLe h₁
  ((norm_le_norm_sub_add _ (recorded X d (poly z I H))).trans (addLe h₂ h₃)))
lemma class_phase (X d j r:NN):
  ‖gap X d j‖=‖recorded X d (char (angle X j r) (rng (len X)))‖:=by
 let z:=angle X j r
 let f:=char z (rng (len X))
 have hp (p:NN) (h:p∈basket X d):
   phase X d j p=rotate X d z*f p:=
  phase_angle (basket_bound h) (memF.mp h).2.2 j r
 have hi (i:NN) (h:i∈refs X d):
   phase X d j (i+1)=rotate X d z*f (i+1):=
  phase_angle ((memR.mp (memF.mp h).1).trans_le (ref_le X)) (memF.mp h).2 j r
 have he:gap X d j=rotate X d z*recorded X d f:=by
  rw[gap,actual,recorded_apply,sumEq rfl hp,sumEq rfl hi,
   ←mulS,←mulS]
  ring
 rw[he,normM,rotate_norm _ _ (angle_re _ _ _),oneM]
end MoranCount.Free

-- A397051/FreeMajor.lean
namespace MoranCount.Free
open Harmonic Decimal

lemma total_limit:Tends (fun X=>factor X*(AP.counted 1 0 X:RR)) topF (𝓝 1):=by
 have h:=AP.count_limit (by decide:0<1) (by decide:Nat.Coprime 0 1) (by decide)
 norm_num at h
 exact h.congr fun X=>by unfold factor;ring

lemma amount_bound:∀ᶠX in topF,∀d,amount X d<=massCeil:=by
 filter_upwards[total_limit.eventually_le_const
  (show 1< massCeil by unfold massCeil;linarith[coeff_pos])] with X hx
 intro d
 have hs:(basket X d).card<=AP.counted 1 0 X:=by
  apply cardLe
  intro p hp
  exact memF.mpr ⟨(memF.mp hp).1,(memF.mp hp).2.1,Nat.mod_one _⟩
 exact (mulL (Nat.cast_le.mpr hs) (factor_nn X)).trans hx

lemma linear:∃C:RR,0<C∧∀X:NN,Good X->
  PrimeLinear X 1 (low X) (high X) (C*(len X:RR)^3*X/gain X):=by
 have ⟨C,hC,h⟩:=Vaughan.linear_bound
 refine ⟨C,hC,?_⟩
 intro X g q a _ hcop hl hu
 have hq:gain X^2<=q:=by
  rw[oneM] at hl
  exact (nPowR g.gain_pos (by decide:2<=8)).trans
   (g.saving.trans ((nPowR (by decide:0<2) (leSucc _)).trans hl))
 exact h X (X/1) q (gain X) a (divSelf _ _) g.gain_pos g.power_small
  hq ((nMulR _ hu).trans g.upper_q) hcop

lemma factor_le (X:NN):factor X<=81*(len X:RR)^2/X:=by
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 unfold factor
 exact divR (by nlinarith[Vaughan.log_len (le_refl X)]) (by positivity)

variable {X d:NN}
lemma weights (g:Good X) (hm:amount X d<=massCeil):
  factor X+unitPay X d<=budget*(len X:RR)^2/X:=by
 have hp:(0:RR)<X:=by exact_mod_cast (show 0<X by linarith[g.base])
 have hx:(X:RR)<=18*(X/9:NN):=by
  exact_mod_cast (show X<=18*(X/9:NN) by have:=g.base;omega)
 have hb:=Bpos g.base
 have hk:(1:RR)<=(len X:RR)^2:=pow1 (mod_cast len_pos X)
 have hs:=factor_le X
 have ho:unitPay X d<=18*massCeil/X:=by
  change amount X d/(X/9:NN)<=_
  rw[divIff hb hp]
  exact (mulLe hm hx hp.le massCeil_pos.le).trans (eqLe (by ring))
 refine (addLe hs ho).trans ?_
 rw[←add_div]
 apply divR _ hp.le
 unfold budget
 rw[add_mul]
 exact addLe leR (leMul1
  (mulNN (by norm_num) massCeil_pos.le) hk)

lemma rem_paid (g:Good X) (hm:amount X d<=massCeil)
  {z:CC} (hz:‖z‖<=400*(l X)^2/(u X)^2):
  (factor X+unitPay X d)*(10^len X*remCost (len X) (degree X) z)<=
   10*budget/(len X:RR):=by
 have hp:(0:RR)<X:=by exact_mod_cast (show 0<X by linarith[g.base])
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hb:=budget_pos
 have hr:0<=remCost (len X) (degree X) z:=by unfold remCost;positivity
 refine (mulLe (weights g hm) (mulLe (pow_below (X:=X) (by linarith[g.base]))
  (g.rem hz) hr (by positivity)) (by positivity) (by positivity)).trans ?_
 have hk':(0:RR)<len X:=by linarith
 field_simp
 linarith

lemma joint_paid (g:Good X) (hm:amount X d<=massCeil) {C:RR} (hC:0<C):
  (degree X:RR)*((len X:RR)^3)^degree X*
   fee X d (high X) (C*(len X:RR)^3*X/gain X)<=budget*(C+1)/len X:=by
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hk':(0:RR)<len X:=by linarith
 have hg:(0:RR)<gain X:=mod_cast g.gain_pos
 have hp:(0:RR)<X:=by exact_mod_cast (show 0<X by linarith[g.base])
 have hb:=budget_pos
 let A:=(len X:RR)^3*X/gain X
 have ha:0<=A:=by unfold A;positivity
 have h₁:9*(grid (high X):RR)<=A:=by
  unfold A
  rw[leDiv hg]
  refine leT ?_ (le_mul_of_one_le_left hp.le (pow1 hk))
  exact_mod_cast ((nMulL _ (lePow g.gain_pos (by decide:2≠0))).trans g.upper_q)
 have hcost:fee X d (high X) (C*(len X:RR)^3*X/gain X)<=
   budget*(len X:RR)^2/X*((C+1)*A):=by
  refine leT ?_ (mulR (weights g hm) (by positivity))
  rw[fee,add_mul]
  apply addLe
  ·apply mulL _ (factor_nn _)
   rw[show C*(len X:RR)^3*X/gain X=C*A by unfold A;ring]
   exact mulR (by linarith) ha
  ·exact mulL (h₁.trans (le_mul_of_one_le_left ha (by linarith))) (unitPay_nn _ _)
 refine (mulL hcost (by positivity)).trans ?_
 refine (mulR (mulR
  (show (degree X:RR)<=len X by exact_mod_cast g.degree_le) (by positivity)) (by positivity)).trans ?_
 have hpow:(len X:RR)^(3*degree X+7)<=gain X:=by
  rw[gain,castP]
  exact powR hk (by omega)
 unfold A
 rw[←powM]
 rw[powA] at hpow
 field_simp
 rwa[mulC]
lemma major_estimate:∃C:RR,0<C∧∀ᶠX in topF,∀d,∀j∈major X,‖gap X d j‖<=C*(l X)^2/u X:=by
 have ⟨C,hC,h⟩:=linear
 have hm:=massCeil_pos
 have hb:=budget_pos
 refine ⟨3200*massCeil+(10*budget+budget*(C+1)),by positivity,?_⟩
 filter_upwards[eventually_good,amount_bound] with X g ha
 intro d j hj
 have ⟨r,_,hr⟩:=mem_biUnion.mp hj
 have hu:=u_pos X
 have hl:1<=l X:=by linarith[g.logmin]
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hk':(0:RR)<len X:=by linarith
 have hle:1/(len X:RR)<=l X^2/u X:=by
  have h₀:u X<=(len X:RR):=by rw[←u_four];exact lePow (u_ge _) (by decide)
  exact div_le_div₀ (by positivity) (pow1 hl) hu h₀
 have hangle:=angle_bound hr
 have ⟨hz,he,he'⟩:=g.char_bounds hangle
 have hm':=ha d
 rw[class_phase X d j r]
 refine (class_estimate (d:=d) g.base (by positivity) (h X g) (I:=mid X) (subset_refl _)
  g.sub (degree X) (angle_re _ _ _) hz (he.trans he') (pow1 hk) g.price).trans ?_
 have hh:=mulLe (mulL hm' (by norm_num:(0:RR)<=2))
  (mulL he (by norm_num:(0:RR)<=2)) (by positivity) (by positivity)
 refine (addLe hh (addLe (rem_paid g hm' hangle) (joint_paid g hm' hC))).trans ?_
 rw[←add_div]
 refine (addLe leR (show (10*budget+budget*(C+1))/(len X:RR)<=
  (10*budget+budget*(C+1))*(l X^2/u X) by
   rw[←mul_one_div];exact mulL hle (by positivity))).trans ?_
 exact eqLe (by ring)

end MoranCount.Free

-- A397051/FreeEstimate.lean
namespace MoranCount.Free
open Harmonic Decimal Minor

lemma filtered {X j d:NN} (hj:j∈minor X) {E:RR}
  (h:∀y:CC,Strong X y->‖∑p∈rng (X+1) with p.Prime,y^S p‖<=E):
  ‖∑p∈basket X d,phase X d j p‖<=E:=by
 let s:=(rng (X+1)).filter Nat.Prime
 have hs:basket X d=s.filter (fun p=>p%9=d%9):=by rw[basket,show s=_ from rfl,filter_filter]
 have he:(9:CC)*(∑p∈basket X d,phase X d j p)=
   ∑r∈rng 9,(∑p∈s,shiftedRoot X j r^S p)/shiftedRoot X j r^d:=by
  simp only[sum_div]
  rw[hs,sumF,mulS,sumC]
  exact sumEq rfl (fun p _=>(shifted_sum _ _ _ _).symm)
 apply (mulIffR (by norm_num:(0:RR)<9)).mp
 rw[show (9:RR)=‖(9:CC)‖ by norm_num,←normM,he]
 refine (normSum _ _).trans (leT (b:=∑_r∈rng 9,E) ?_ (by simp))
 apply sumLe
 intro r _
 have hy:=shifted_strong hj r
 rw[norm_div,normP,hy.1,one_pow,div_one]
 exact h _ hy

lemma minor_estimate:∃C:RR,0<C∧∀ᶠX in topF,∀d,∀j∈minor X,‖actual X d j‖<=C*(l X)^4/(u X)^3:=by
 have ⟨C,hC,h⟩:=free_digit_prime_bound
 refine ⟨81*C,by positivity,?_⟩
 filter_upwards[eventually_good] with X g
 intro d j hj
 have hx:(0:RR)<X:=by exact_mod_cast (show 0<X by linarith[g.base])
 have hk:(1:RR)<=len X:=mod_cast len_pos X
 have hk':(0:RR)<len X:=by linarith
 have hu:=u_pos X
 have hl:1<=l X:=by linarith[g.logmin]
 have hs:=factor_le X
 have h₁:1∈levels X:=inIcc.mpr ⟨leR,by unfold width;omega⟩
 have hh:∀y:CC,Strong X y->‖∑p∈rng (X+1) with p.Prime,y^S p‖<=C*X/(len X:RR)^5:=by
  simpa only[Nat.div_one,oneM] using h X g 1 h₁
 rw[actual,normM,normR,rNorm,absNN (factor_nn X)]
 refine (mulLe hs (filtered (d:=d) hj hh) (normNN _) (by positivity)).trans ?_
 have hh:u X<=len X:=by rw[←u_four];exact lePow (u_ge X) (by decide)
 refine leT (b:=81*C/(len X:RR)^3) (eqLe (by field_simp)) ?_
 exact div_le_div₀ (by positivity) (leMul1 (by positivity) (pow1 hl))
  (by positivity) (powL hu.le hh _)
lemma reference_minor:
  ∀ᶠX in topF,∀d,∀j∈minor X,
   ‖(unitPay X d:CC)*∑i∈refs X d,phase X d j (i+1)‖<=
    190*massCeil/(len X:RR)^4:=by
 filter_upwards[evGe 9,len_tendsto.eventually_ge_atTop 10,
  (logTop.comp lenR_tendsto).eventually_ge_atTop 1,amount_bound]
  with X hx hk hl hm
 intro d j hj
 have hb:=Bpos hx
 have ho:0<=unitPay X d:=by unfold unitPay factor;positivity
 rw[normM,normR,rNorm,absNN ho]
 have ha:unitPay X d<=massCeil/(X/9:NN):=
  divR (hm d) hb.le
 have hp:(0:RR)<len X:=mod_cast len_pos X
 have hh:=massCeil_pos
 refine (mulLe ha (reference_minor_raw hx hk hl hj d) (normNN _) (by positivity)).trans ?_
 exact eqLe (by field_simp)

lemma matched_error {X d:NN} (hd:d∈levels X):
  |factor X*(counts X d:RR)-unitPay X d*(refCard X d:RR)|<=spectralFor gap X d:=by
 have hs:((refs X d).filter (fun i=>S (i+1)=d))=
   ((rng (refSize X)).filter (fun i=>S (i+1)=d)):=by
  ext i
  simp only[refs,memF]
  refine ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,?_⟩,h.2⟩⟩
  rw[←h.2]
  exact Nat.modEq_nine_digits_sum _
 have hm:(0:RR)< modulus X:=mod_cast modulus_pos X
 unfold spectralFor
 rw[leDiv hm,mulC]
 have hh:=normSum (rng (modulus X)) (gap X d)
 unfold gap at*
 unfold actual at hh
 rw[sumSub,extract hd (basket X d) (fun i=>i) (fun _ h=>basket_bound h),extract hd (refs X d) (fun i=>i+1)
  (fun _ hi=>leT (memR.mp (memF.mp hi).1) (ref_le X)),hs,
  ←mul_sub,normM] at hh
 change ‖(modulus X:CC)‖*‖(factor X:CC)*(counts X d:CC)-
  (unitPay X d:CC)*(refCard X d:CC)‖<=_ at hh
 have hc:(factor X:CC)*(counts X d:CC)-(unitPay X d:CC)*(refCard X d:CC)=
   ((factor X*(counts X d:RR)-unitPay X d*(refCard X d:RR):RR):CC):=by push_cast;rfl
 rw[hc,normR,rNorm,normNat] at hh
 exact hh

lemma spectrum_bound {C:RR} {X:NN} (hc:0<=C) (hl:1<=l X)
  (h₁:∀d,∀j∈major X,‖gap X d j‖<=C*(l X)^2/u X)
  (h₂:∀d,∀j∈minor X,‖gap X d j‖<=C*(l X)^4/(u X)^3) (d:NN):
  spectralFor gap X d<=2011*C*(l X)^4/(u X)^3:=by
 have hu:=u_pos X
 have hm:(0:RR)< modulus X:=mod_cast modulus_pos X
 let f (j:NN):=‖gap X d j‖
 have hminor:((minor X).card:RR)<=modulus X:=by
  exact_mod_cast leT (cardLe (sdiff_subset (s:=rng (modulus X)) (t:=major X)))
   (cardR _).le
 have ha:(∑j∈minor X,f j)<=modulus X*(C*(l X)^4/(u X)^3):=by
  have h:=sumCard (minor X) f _ (h₂ d)
  rw[nsmulEq] at h
  exact h.trans (mulR hminor (by positivity))
 have hb:(∑j∈major X,f j)<=modulus X*(2010*C*(l X)^4/(u X)^3):=by
  have h:=sumCard (major X) f _ (h₁ d)
  rw[nsmulEq] at h
  refine h.trans ((mulR (major_bound hl) (by positivity)).trans ?_)
  exact leT (eqLe (show 2010*(u X)^2*(l X)^2*(C*(l X)^2/u X)=
   (u X)^4*(2010*C*(l X)^4/(u X)^3) by field_simp))
   (mulR (modulus_ge X) (by positivity))
 change (∑j∈rng (modulus X),f j)/(modulus X:RR)<=_
 rw[divLe hm,←sum_sdiff (major_subset X)]
 exact (addLe ha hb).trans (eqLe (by ring))

lemma slice_error:∃C:RR,0<C∧∀ᶠX in topF,∀d∈levels X,
  |factor X*(counts X d:RR)-unitPay X d*(refCard X d:RR)|<=
   C*(l X)^4/(u X)^3:=by
 have ⟨A,hA,ha⟩:=major_estimate
 have ⟨B,hB,hb⟩:=minor_estimate
 have hm:=massCeil_pos
 refine ⟨2011*(A+B+190*massCeil),by positivity,?_⟩
 filter_upwards[ha,hb,reference_minor,(logTop.comp lenR_tendsto).eventually_ge_atTop 1]
  with X h₁ h₂ hr hl
 intro d hd
 have hu:=u_pos X
 have hl':1<=l X:=hl
 refine (matched_error hd).trans (spectrum_bound (by positivity) hl' ?_ ?_ d)
 ·intro a j hj
  exact (h₁ a j hj).trans (divR
   (mulR (by linarith) (sqNN _)) hu.le)
 intro a j hj
 have hk:(0:RR)<len X:=mod_cast len_pos X
 have hk':(1:RR)<=len X:=mod_cast len_pos X
 have he:u X^3<=(len X:RR)^4:=
  (powR (u_ge X) (by decide:3<=4)).trans
   ((u_four X).le.trans (lePow hk' (by decide:4≠0)))
 have hp:0<l X:=by linarith
 rw[gap,add_mul (A+B),add_div]
 refine (normSub _ _).trans (addLe ?_ ?_)
 ·exact (h₂ a j hj).trans (divR
   (mulR (by linarith) (by positivity)) (by positivity))
 exact (hr a j hj).trans (div_le_div₀ (by positivity)
  (leMul1 (by positivity) (pow1 hl')) (by positivity) he)

end MoranCount.Free

-- A397051/IntegerLaw.lean
namespace A397051Transfer.Model
open scoped Classical

def bin (n:NN) (j:ZZ):RR:=
 ((rng (10^n)).filter (fun x=>(ds x:ZZ)=j)).card
def prob (n k:NN):RR:=bin n k/(10:RR)^n

lemma bin_nn (n:NN) (j:ZZ):0<=bin n j:=by unfold bin;positivity
lemma prob_nn (n k:NN):0<=prob n k:=divNN (bin_nn _ _) (by positivity)

lemma bin_nat (n k:NN):
  bin n k=(((rng (10^n)).filter (fun x=>ds x=k)).card:RR):=by
 simp[bin]

lemma append_digit (m d:NN) (hd:d<10):ds (10*m+d)=ds m+d:=by
 by_cases h:d≠0∨m≠0
 ·unfold ds
  rw[Nat.add_comm,Nat.digits_add 10 (by decide) _ _ hd h,List.sum_cons,Nat.add_comm]
 push Not at h
 simp[h.1,h.2]

lemma split_digit (f:NN->RR) (N:NN):
  ∑m∈rng (10*N),f m=∑m∈rng N,∑d∈rng 10,f (10*m+d):=by
 induction N with
 |zero=>simp
 |succ N ih=>rw[Nat.mul_succ,sumRA,ih,sumSucc _ N]

lemma recurrence (n:NN) (j:ZZ):bin (n+1) j=∑d∈rng 10,bin n (j-d):=by
 simp only[bin,←sum_boole,pow_succ' (10:NN)]
 rw[split_digit,sumC]
 refine sumEq rfl (fun d hd=>sumEq rfl (fun m _=>?_))
 simp only[append_digit _ _ (memR.mp hd),castA,eq_sub_iff_add_eq]

lemma symmetric (n:NN) (j:ZZ):bin n (9*(n:ZZ)-j)=bin n j:=by
 induction n generalizing j with
 |zero=>simp[bin,←sum_boole,ds,eq_comm]
 |succ n ih=>
  rw[recurrence,recurrence,←sum_range_reflect (fun d=>bin n (j-d)) 10]
  refine sumEq rfl (fun d hd=>?_)
  have:d<10:=memR.mp hd
  rw[show 9*((n+1:NN):ZZ)-j-d=9*n-(j-((10-1-d:NN):ZZ)) by omega,ih]

lemma left_mono {n:NN} (h:∀k:ZZ,2*k+1<=9*n->bin n k<=bin n (k+1))
  {i j:ZZ} (hi:i<=j) (hj:2*j<=9*n):bin n i<=bin n j:=by
 induction j,hi using Int.leInduction with
 |base=>exact leR
 |succ j _ ih=>exact (ih (by omega)).trans (h j (by omega))

lemma by_distance {n:NN} (h:∀k:ZZ,2*k+1<=9*n->bin n k<=bin n (k+1))
  {i j:ZZ} (hi:|2*j-9*(n:ZZ)|<=|2*i-9*(n:ZZ)|):bin n i<=bin n j:=by
 have aux (k:ZZ):bin n (min k (9*n-k))=bin n k:=by
  rcases le_total k (9*n-k) with he|he
  ·rw[min_eq_left he]
  rw[min_eq_right he,symmetric]
 rw[←aux i,←aux j]
 simp only[abs_eq_max_neg] at hi
 apply left_mono h<;>omega

lemma unimodal (n:NN) (k:ZZ) (hk:2*k+1<=9*n):bin n k<=bin n (k+1):=by
 induction n generalizing k with
 |zero=>
  have h:k≠0:=by omega
  have he:bin 0 k=0:=by simp[bin,ds,Ne.symm h]
  rw[he];exact bin_nn _ _
 |succ n ih=>
  have hd:bin n (k-9)<=bin n (k+1):=by
   apply by_distance ih;simp only[abs_eq_max_neg];omega
  rw[recurrence,recurrence,sumSucc _ 9,sum_range_succ' _ 9]
  simp only[castS,cast0,sub_zero,add_sub_add_right_eq_sub]
  exact addLe leR hd

lemma coefficient_order {n k j:NN} (h:|centered n k|<=|centered n j|):
  bin n j<=bin n k:=by
 apply by_distance (unimodal n)
 unfold centered at h
 exact_mod_cast h

end A397051Transfer.Model

-- A397051/IntegerMass.lean
namespace A397051Transfer.Model
open scoped Classical

def moment (n j:NN):=∑x∈rng (10^n),centered n (ds x)^j

lemma moment_step (n j:NN):
  moment (n+1) j=∑x∈rng (10^n),∑d∈rng 10,
   (centered n (ds x)+(2*(d:RR)-9))^j:=by
 rw[moment,pow_succ' (10:NN),split_digit]
 refine sumEq rfl (fun x _=>sumEq rfl (fun d hd=>?_))
 rw[append_digit _ _ (memR.mp hd),centered,centered,castA,castA,cast1]
 ring

lemma second (n:NN):moment n 2=33*n*(10:RR)^n:=by
 have he (u:RR):∑d∈rng 10,(u+(2*(d:RR)-9))^2=10*u^2+330:=by
  norm_num[sumSucc];ring
 induction n with
 |zero=>simp[moment,centered,ds]
 |succ n ih=>
  rw[moment_step]
  simp_rw[he]
  rw[sumAdd,←mulS,sumK,cardR,nsmulEq,←moment,ih,castS,
   castP,nCast,pow_succ (10:RR)]
  ring

lemma fourth (n:NN):moment n 4<=4000*(n:RR)^2*10^n:=by
 have he (u:RR):∑d∈rng 10,(u+(2*(d:RR)-9))^4=
   10*u^4+1980*u^2+19338:=by
  norm_num[sumSucc];ring
 induction n with
 |zero=>simp[moment,centered,ds]
 |succ n ih=>
  rw[moment_step]
  simp_rw[he]
  rw[sumAdd,sumAdd,←mulS,←mulS,sumK,cardR,nsmulEq,
   ←moment,←moment,second,castS,castP,nCast,pow_succ (10:RR)]
  linarith only[ih,show (0:RR)<=n*(10:RR)^n by positivity,
   show (0:RR)<=10^n by positivity]

def rim (n:NN):=((rng (10^n)).image ds).filter fun j=>
 5*√(n:RR)<=|centered n j|∧|centered n j|<=100*√(n:RR)
def rimSet (n:NN):=(rng (10^n)).filter fun x=>ds x∈rim n

lemma rim_count (n:NN) (hn:0<n):(10:RR)^n<=2000*(rimSet n).card:=by
 have hp:(0:RR)<n:=mod_cast hn
 let z x:=centered n (ds x)
 have e (x:NN) (hx:x∈rng (10^n)):
   10000*(n:RR)*(z x)^2<=250000*n^2+(z x)^4+
    if ds x∈rim n then 100000000*(n:RR)^2 else 0:=by
  have ha:(z x)^2<=25*n∨10000*n<=(z x)^2∨ds x∈rim n:=by
   by_cases h:5*√(n:RR)<=|z x|
   ·by_cases h':|z x|<=100*√(n:RR)
    ·exact Or.inr (Or.inr (memF.mpr ⟨mem_image_of_mem _ hx,h,h'⟩))
    ·have hq:=powL (by positivity) (not_le.mp h').le 2
     rw[sq_abs,mulP,sq_sqrt hp.le] at hq
     exact Or.inr (Or.inl (by linarith))
   ·have hq:=powL (absN _) (not_le.mp h).le 2
    rw[sq_abs,mulP,sq_sqrt hp.le] at hq
    exact Or.inl (by linarith)
  rcases ha with h | h | h
  ·split<;>nlinarith[sqNN ((z x)^2)]
  ·have ht:=mulR h (sqNN (z x))
   split<;>nlinarith
  ·rw[if_pos h]
   nlinarith[sqNN ((z x)^2-5000*n)]
 have hh:=sumLe e
 rw[←mulS,sumAdd,sumAdd,←sumF,sumK,sumK,nsmulEq,
  nsmulEq,cardR,castP,nCast] at hh
 change 10000*(n:RR)*moment n 2<=(10:RR)^n*(250000*n^2)+moment n 4+
  (rimSet n).card*(100000000*(n:RR)^2) at hh
 rw[second] at hh
 apply leMulL _ (by positivity:0<(n:RR)^2)
 linarith only[hh,fourth n,show 0<=(10:RR)^n*(n:RR)^2 by positivity]

lemma rim_card (n:NN) (hn:0<n):((rim n).card:RR)<=101*√(n:RR):=by
 by_cases h:(rim n).Nonempty
 ·let a:=(rim n).min' h
  let b:=(rim n).max' h
  have ha:a∈rim n:=min'_mem _ _
  have hb:b∈rim n:=max'_mem _ _
  have hs:rim n⊆Icc a b:=fun x hx=>inIcc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
  have hc:=cardLe hs
  have ha':=(abs_le.mp (memF.mp ha).2.2).1
  have hb':=(abs_le.mp (memF.mp hb).2.2).2
  unfold centered at ha' hb'
  have h1:=Real.one_le_sqrt.mpr (show (1:RR)<=n by exact_mod_cast hn)
  rw[nCard] at hc
  have hx:a<=b:=le_max' _ _ ha
  have hl:((rim n).card:RR)+a<=b+1:=by
   exact_mod_cast (show (rim n).card+a<=b+1 by omega)
  linarith
 rw[not_nonempty_iff_eq_empty.mp h,card_empty,cast0];positivity

lemma prob_lower {n k:NN} (hn:0<n) (hk:|centered n k|<=5*√(n:RR)):
  1<=202000*prob n k*√(n:RR):=by
 have he:=card_eq_sum_card_fiberwise (f:=ds) (s:=rimSet n) (t:=rim n)
  (fun _ hx=>(memF.mp hx).2)
 have hu (j:NN) (hj:j∈rim n):
   (((rimSet n).filter (fun x=>ds x=j)).card:RR)<=bin n k:=by
  apply leT _ (coefficient_order (hk.trans (memF.mp hj).2.1))
  rw[bin_nat]
  exact_mod_cast cardLe (show (rimSet n).filter (fun x=>ds x=j)⊆
   (rng (10^n)).filter (fun x=>ds x=j) from fun _ hx=>
    memF.mpr ⟨(memF.mp (memF.mp hx).1).1,(memF.mp hx).2⟩)
 have hh:=sumCard _ _ _ hu
 rw[nsmulEq,←Nat.cast_sum,←he] at hh
 have hb:=hh.trans (mulR (rim_card n hn) (bin_nn _ _))
 rw[prob,←mulDiv,divMul,leDiv (by positivity),oneM]
 linarith only[hb,rim_count n hn]

end A397051Transfer.Model

-- A397051/IntegerStep.lean
namespace A397051Transfer.Model
open scoped Classical

def bonus (d:NN):RR:=if d=0 then 9 else -1
def score:NN->NN->RR
 | 0,_=>0
 | n+1,x=>score n (x/10)+bonus (x%10)
def total (n:NN) (f:NN->RR):=∑x∈rng (10^n),f (ds x)
def weighted (n:NN) (f:NN->RR):=
 ∑x∈rng (10^n),score n x*f (ds x)

lemma score_append (n x d:NN) (hd:d<10):
  score (n+1) (10*x+d)=score n x+bonus d:=by
 rw[score,add_comm (10*x),Nat.add_mul_div_left _ _ (by decide:0<10),
  Nat.div_eq_of_lt hd,zero_add,Nat.add_mul_mod_self_left,modEq hd]

lemma score_sq (n:NN):∑x∈rng (10^n),score n x^2=9*n*(10:RR)^n:=by
 have h (a:RR):∑d∈rng 10,(a+bonus d)^2=10*a^2+90:=by
  norm_num[sumSucc,bonus];ring
 induction n with
 |zero=>simp[score]
 |succ n ih=>
  rw[pow_succ' (10:NN),split_digit]
  have he (x:NN):∑d∈rng 10,score (n+1) (10*x+d)^2=10*score n x^2+90:=
   (sumEq rfl (fun d hd=>congrArg (·^2)
    (score_append n x d (memR.mp hd)))).trans (h _)
  simp_rw[he]
  rw[sumAdd,←mulS,ih,sumK,nsmulEq,cardR,castP,
   nCast,castS,pow_succ (10:RR)]
  ring

lemma total_step (n:NN) (f:NN->RR):
  total (n+1) f=∑d∈rng 10,total n (fun j=>f (j+d)):=by
 unfold total
 rw[pow_succ' (10:NN),split_digit,sumC]
 exact sumEq rfl fun d hd=>sumEq rfl fun x _=>
  congrArg f (append_digit x d (memR.mp hd))

lemma weighted_step (n:NN) (f:NN->RR):
  weighted (n+1) f=
  (∑d∈rng 10,weighted n (fun j=>f (j+d)))+(10*total n f-total (n+1) f):=by
 have h (x d:NN) (hd:d∈rng 10):
   score (n+1) (10*x+d)*f (ds (10*x+d))=
   score n x*f (ds x+d)+((if d=0 then 10*f (ds x) else 0)-f (ds x+d)):=by
  rw[score_append _ _ _ (memR.mp hd),append_digit _ _ (memR.mp hd),bonus]
  by_cases he:d=0<;>simp[he]<;>ring
 rw[total_step]
 unfold weighted total
 rw[pow_succ' (10:NN),split_digit,sumC (s:=rng 10) (t:=rng (10^n)),
  sumC (s:=rng 10) (t:=rng (10^n)),mulS,←sumSub,←sumAdd]
 apply sumEq rfl
 intro x _
 rw[sumEq rfl (h x),sumAdd,sumSub]
 simp

lemma weighted_identity (n:NN) (f:NN->RR):
  weighted (n+1) f=((n:RR)+1)*(10*total n f-total (n+1) f):=by
 induction n generalizing f with
 |zero=>rw[weighted_step];simp[weighted,score]
 |succ n ih=>
  rw[weighted_step]
  simp_rw[ih]
  rw[←mulS,sumSub,←mulS,←total_step,←total_step,castS]
  ring

def test (T:Set NN) (k:NN):RR:=if allowed T k then 1 else 0
def accepted (T:Set NN) (n:NN):=total n (test T)/(10:RR)^n

lemma adjacent (T:Set NN) (n:NN):
  |accepted T (n+1)-accepted T n| *√((n:RR)+1)<=3:=by
 have he:|weighted (n+1) (test T)|<=3*√((n:RR)+1)*10^(n+1):=by
  apply le_of_sq_le_sq _ (by positivity)
  rw[sq_abs,weighted]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw[score_sq,castS]
  have hb:(∑x∈rng (10^(n+1)),test T (ds x)^2)<=(10:RR)^(n+1):=by
   have hs:=sumCard (rng (10^(n+1))) (fun x=>test T (ds x)^2)
    (1:RR) (by intro x _;unfold test;split<;>norm_num)
   simpa using hs
  refine (mulL hb (by positivity)).trans ?_
  rw[mulP,mulP,sqRoot (by positivity)]
  exact eqLe (by ring)
 have h0:(0:RR)<n+1:=by positivity
 have heq:weighted (n+1) (test T)=
   ((n:RR)+1)*(accepted T n-accepted T (n+1))*10^(n+1):=by
  rw[weighted_identity,accepted,accepted,pow_succ (10:RR)]
  field_simp
 rw[heq,abs_mul,abs_mul,abs_of_pos h0,abs_of_pos (by positivity:0<(10:RR)^(n+1)),
  abs_sub_comm] at he
 apply leMulR _ (by positivity:0<√((n:RR)+1)*(10:RR)^(n+1))
 rw[←mulA,←mulA,mulA _ (√((n:RR)+1)) (√((n:RR)+1)),Real.mul_self_sqrt h0.le]
 linarith only[he]
end A397051Transfer.Model

-- A397051/PrimeLaw.lean
namespace A397051Transfer.Model
open MoranCount.Free
open scoped Classical

lemma ten_top:Tends (fun n:NN=>(10:NN)^n) topF topF:=
 tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma decimal_factor (n:NN):
  factor (10^n)=((n:RR)*log 10)/(10:RR)^n:=by
 rw[factor,castP,nCast,logP]

lemma decimal_len (n:NN):MoranCount.len (10^n)=n+1:=by
 rw[MoranCount.len,Nat.log_pow (by decide:1<10)]

lemma decimal_size (n:NN):9*((10^n:NN)/9)+1=10^n:=by
 have hh:=divMod (10^n) 9
 rw[Nat.pow_mod,show 10%9=1 by decide,one_pow,show 1%9=1 by decide] at hh
 exact hh

lemma decimal_reference {n k:NN} (hk:0<k):
  (MoranCount.refCard (10^n) k:RR)=bin n k:=by
 rw[bin_nat,MoranCount.refCard,MoranCount.refSize]
 set N:=9*((10^n:NN)/9)
 have he:N+1=10^n:=decimal_size n
 conv_rhs=>rw[←he]
 rw[card_filter,card_filter,sum_range_succ']
 have h0:ds 0≠k:=by simp[ds,hk.ne]
 rw[if_neg h0,add_zero];rfl

lemma decimal_prime {n:NN} (hn:2<=n) (k:NN):
  (counts (10^n) k:RR)=primeSlice n k:=by
 unfold counts basket primeSlice
 congr 2
 ext p
 simp only[memF,memR]
 constructor
 ·rintro ⟨⟨hr,hp,_⟩,he⟩
  have hy:p≠10^n:=by rintro rfl;exact Nat.Prime.not_prime_pow hn hp
  exact ⟨by omega,hp,he⟩
 rintro ⟨hr,hp,he⟩
 exact ⟨⟨by omega,hp,by rw[←he];exact Nat.modEq_nine_digits_sum _⟩,he⟩

lemma relative_size:
  Tends (fun n:NN=>((10^n:NN):RR)/(((10^n:NN)/9:NN):RR)) topF (𝓝 9):=by
 have ha:Tends (fun n:NN=>((10^n:NN)/9:NN)) topF topF:=by
  exact tendsto_atTop.2 (fun a=>(ten_top.eventually_ge_atTop (a*9)).mono
   (fun n h=>(nLeDiv (by decide:0<9)).mpr h))
 have h:=(tendsto_one_div_atTop_nhds_zero_nat (𝕜:=RR)).comp ha
 have hh:=h.const_add 9
 rw[add_zero] at hh
 apply hh.congr'
 filter_upwards[ha.eventually_ge_atTop 1] with n hn
 have hp:(0:RR)<((10^n:NN)/9:NN):=mod_cast hn
 change 9+1/(((10^n:NN)/9:NN):RR)=_
 rw[eq_div_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
 exact_mod_cast decimal_size n

def rate (n a:NN):=factor (10^n)*MoranCount.AP.counted 9 a (10^n)*
 (((10^n:NN):RR)/(((10^n:NN)/9:NN):RR))

lemma rate_limit {a:NN} (ha:a<9) (hc:a.Coprime 9):
  Tends (fun n=>rate n a) topF (𝓝 (3/2)):=by
 have he:Nat.totient 9=6:=
  Nat.totient_prime_pow Nat.prime_three (by decide:0<2)
 have h:=((MoranCount.AP.count_limit (by decide:0<9) hc ha).comp ten_top).mul relative_size
 rw[he] at h
 norm_num at h
 refine h.congr (fun n=>?_)
 unfold rate factor
 push_cast;rw[logP];ring

lemma uniform_rate {ε:RR} (he:0<ε):
  ∀ᶠn in topF,∀k:NN,k.Coprime 9->|rate n (k%9)-3/2|<=ε:=by
 have hs:∀ᶠn in topF,∀i:Fin 9,i.val.Coprime 9->|rate n i.val-3/2|<=ε:=by
  apply eventually_all.mpr
  intro i
  by_cases h:i.val.Coprime 9
  ·filter_upwards[(Metric.tendsto_nhds.mp (rate_limit i.isLt h)) ε he] with n hn _
   simpa[Real.dist_eq] using hn.le
  exact Eventually.of_forall (fun _ h'=>(h h').elim)
 filter_upwards[hs] with n hn
 intro k hk
 exact hn ⟨k%9,modLt _ (by decide)⟩ (by
  change (k%9).Coprime 9
  rw[Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec]
  exact hk.symm)

lemma rate_mul {n k:NN} (hk:0<k):
  unitPay (10^n) k*(MoranCount.refCard (10^n) k:RR)=rate n (k%9)*prob n k:=by
 rw[decimal_reference hk,unitPay,rate,prob]
 change factor (10^n)*(MoranCount.AP.counted 9 (k%9) (10^n):RR)/_*_=_
 rw[castP,nCast]
 field_simp

end A397051Transfer.Model

-- A397051/FreeLaw.lean
namespace A397051Transfer.Model
open MoranCount.Free

lemma pay_error {C ε:RR} (hC:0<C) (he:0<ε):
  ∀ᶠn in topF,C*MoranCount.l (10^n)^4/MoranCount.u (10^n)^3<=ε/u n^11:=by
 have ht:=((Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
  u_tendsto).const_mul (C*32^4)
 rw[mul_zero] at ht
 filter_upwards[ht.eventually_le_const he,u_tendsto.eventually_ge_atTop 2,
  evGe 1] with n hn hu hp
 have h0:0<u n:=by linarith
 have h1:1<=u n:=by linarith
 have h₂:(u n)^4<=MoranCount.u (10^n):=by
  apply (pow_le_pow_iff_left₀ (by positivity) (MoranCount.u_pos _).le (by decide:4≠0)).mp
  rw[←powM,show 4*4=16 by decide,u_pow,MoranCount.Harmonic.u_four,decimal_len]
  exact_mod_cast leSucc n
 have hl:MoranCount.l (10^n)<=32*log (u n):=by
  have hh:(n:RR)+1<=u n^32:=by
   rw[show 32=16+16 by decide,powA,u_pow]
   have hk:2<=(n:RR):=hu.trans ((lePow h1
    (by decide:16≠0)).trans (u_pow n).le)
   nlinarith
  rw[MoranCount.l,decimal_len,castS]
  simpa only[log_pow,nCast] using logLe (by positivity) hh
 have hl':0<=MoranCount.l (10^n):=logNN _
 have hx:0<=log (u n):=log_nonneg h1
 have hh:=div_le_div₀ (show 0<=C*(32*log (u n))^4 by positivity)
  (mulL (powL hl' hl 4) hC.le)
  (show 0<(u n^4)^3 by positivity) (powL (by positivity) h₂ 3)
 refine hh.trans ?_
 simp only[Function.comp_apply,oneM,add_zero] at hn
 field_simp at hn ⊢
 linarith only[hn]

lemma close {ε:RR} (he:0<ε):
  ∀ᶠn:NN in topF,∀k:NN,0<k->k<=5*n->k.Coprime 9->
   |factor (10^n)*primeSlice n k-3/2*prob n k|<=ε/u n^11+ε*prob n k:=by
 have ⟨C,hc,h⟩:=slice_error
 filter_upwards[ten_top.eventually h,pay_error hc he,uniform_rate he,
  evGe 2] with n h₁ h₂ h₃ hn
 intro k hk hkle h9
 have hd:k∈MoranCount.levels (10^n):=
  inIcc.mpr ⟨hk,by rw[MoranCount.width,Nat.log_pow (by decide:1<10)];omega⟩
 have ht:=(h₁ k hd).trans h₂
 rw[decimal_prime hn k,rate_mul hk] at ht
 refine (abs_sub_le _ (rate n (k%9)*prob n k) _).trans (addLe ht ?_)
 rw[←sub_mul,abs_mul,absNN (prob_nn _ _)]
 exact mulR (h₃ k h9) (prob_nn _ _)

lemma central_prime:
  ∃c:RR,0<c∧∀ᶠn in topF,∀k:NN,0<k->k.Coprime 9->
  |centered n k|<=5*√(n:RR)->
  c<=primeSlice n k/10^n*(n*√(n:RR)):=by
 have hl:=log_pos (show (1:RR)<10 by norm_num)
 refine ⟨1/(404000*log 10),by positivity,?_⟩
 filter_upwards[close (by norm_num:(0:RR)<1/2),u_tendsto.eventually_ge_atTop 500000,
  evGe 25] with n hn hu hp
 intro k hk hc hcen
 have hn':(25:RR)<=n:=mod_cast hp
 have hnp:0<n:=by omega
 have hle:5*√(n:RR)<=n:=by
  apply le_of_sq_le_sq _ (castNN _)
  rw[mulP,sq_sqrt (castNN _)]
  nlinarith
 have hkn:k<=5*n:=by
  have hx:=(abs_le.mp hcen).2
  unfold centered at hx
  exact_mod_cast (show (k:RR)<=5*n by linarith)
 have ha:=(abs_le.mp (hn k hk hkn hc)).1
 have hb:=prob_lower hnp hcen
 have hu':1<=u n:=by linarith
 have hu0:0<u n:=by linarith
 have hh:1/2/u n^11*√(n:RR)<=1/404000:=by
  rw[sqrt_u]
  field_simp
  linarith[lePow hu' (by decide:3≠0)]
 have hx:1/404000<=factor (10^n)* primeSlice n k*√(n:RR):=by
  linarith only[hh,hb,mulR ha (sqrt_nonneg (n:RR))]
 rw[decimal_factor] at hx
 rw[←div_div,divLe hl]
 refine hx.trans (eqLe ?_)
 ring
end A397051Transfer.Model

-- A397051/FullSieve.lean
namespace A397051Transfer.Model
open scoped Classical
lemma length_average:
  ∃c:RR,0<c∧∀ᶠk:NN in topF,k.Coprime 9->
   c*(1/(k:RR))<=∑n∈rng (k+1),primeSlice n k/10^n:=by
 have ⟨c,hc,hf⟩:=central_prime
 have ⟨N,hN⟩:=eventually_atTop.1 hf
 refine ⟨c/5,by positivity,?_⟩
 filter_upwards[evGe (9*N+45)] with k hk
 intro h9
 have hp:0<k:=by omega
 have hkp:(0:RR)<k:=mod_cast hp
 have hs:lengthWindow k⊆rng (k+1):=
  fun n hn=>memR.mpr (Nat.lt_succ_of_le (window_spec (by omega) hn).2.1)
 have hx:∀n∈lengthWindow k,
   c<=primeSlice n k/10^n*(k*√(k:RR)):=by
  intro n hn
  have ⟨hl,hr,hcen⟩:=window_spec (by omega) hn
  refine leT (hN n (by omega) k hp h9 hcen) ?_
  have hnn:0<=primeSlice n k:=by unfold primeSlice;positivity
  gcongr
 apply leT _ (sumSubLe hs (f:=fun n=>primeSlice n k/10^n)
  (fun n _ _=>by unfold primeSlice;positivity))
 have hh:=card_nsmul_le_sum _ _ _ hx
 rw[nsmulEq,←sumM] at hh
 have hg:=(mulR (window_size k) hc.le).trans hh
 apply leMulR _ (by positivity:0<k*√(k:RR))
 refine leT (eqLe ?_) hg
 field_simp

lemma reciprocal_transfer:
  ∃c:RR,0<c∧∃N:NN,∀K:FS NN,(∀k∈K,N<=k∧k.Coprime 9)->
  c*recip K<=recip (K.biUnion slicePrimes):=by
 have ⟨c,hc,hf⟩:=length_average
 have ⟨N,hN⟩:=eventually_atTop.1 hf
 refine ⟨c/2,by positivity,N,fun K hK=>?_⟩
 rw[recip,recip,sum_biUnion (slice_disjoint K),mulS]
 apply sumLe
 intro k hk
 have he:=(hN k (hK k hk).1 (hK k hk).2).trans (digit_recip_bound k)
 unfold recip at he
 linarith

lemma marked_recip_unbounded {T:Set NN} (hT:IsSieve T) (M:RR):
  ∃F:FS NN,(∀p∈F,p.Prime∧p∈T)∧M<recip F:=by
 have ⟨c,hc,N,hN⟩:=reciprocal_transfer
 by_contra! hb
 apply not_summable_one_div_on_primes
 apply summable_of_sum_le (c:=M+(M/c+recip (rng N)))
 ·intro p
  simp only[Set.indicator,Pi.zero_apply]
  split<;>positivity
 intro V
 let U:=V.filter Nat.Prime
 let A:=U.filter fun p=>p∈T
 let B:=U.filter fun p=>p∉T
 let K:=B.filter fun p=>N<=p
 let S:=B.filter fun p=>¬N<=p
 have hA:recip A<=M:=
  hb A (fun p hp=>⟨(memF.mp (memF.mp hp).1).2,(memF.mp hp).2⟩)
 have hS:recip S<=recip (rng N):=
  sumSubLe
   (fun p hp=>memR.mpr (not_le.mp (memF.mp hp).2))
   (fun _ _ _=>by positivity)
 have hk:∀k∈K,N<=k∧allowed T k:=by
  intro k hx
  have ⟨h₁,h₂⟩:=memF.mp hx
  have ⟨h₃,h₄⟩:=memF.mp h₁
  exact ⟨h₂,prime_omitted hT (memF.mp h₃).2 h₄⟩
 have hK:recip K<=M/c:=by
  rw[leDiv hc,mulC]
  apply leT (hN K (fun k hx=>⟨(hk k hx).1,allowed_coprime hT (hk k hx).2⟩))
  apply hb
  intro p hp
  have ⟨k,hk',hp'⟩:=mem_biUnion.mp hp
  exact slice_selected hT (hk k hk').2 hp'
 have eU:recip A+recip B=recip U:=
  sum_filter_add_sum_filter_not U (fun p=>p∈T) _
 have eB:recip K+recip S=recip B:=
  sum_filter_add_sum_filter_not B (fun p=>N<=p) _
 have he:∑x∈V,({p | Nat.Prime p}.indicator (fun n=>1/(n:RR))) x=recip U:=by
  unfold recip U
  rw[sumF]
  simp only[Set.indicator,Set.mem_ofPred_eq]
 rw[he,←eU,←eB]
 exact addLe hA (addLe hK hS)

lemma finite_obstruction {T:Set NN} (hT:IsSieve T)
  {δ:RR} (hδ:0<δ):
  ∃Q:NN,0<Q∧((unitsMod Q).card:RR)/Q<δ∧
   ∀x:NN,10<=x->x∈T->ds x%Q∈unitsMod Q:=by
 have ⟨F,hF,hM⟩:=marked_recip_unbounded hT (-log δ)
 let Q:=∏p∈F,p
 have hp:∀p∈F,p.Prime:=fun p hp=>(hF p hp).1
 have hQ:0<Q:=prod_pos (fun p h=>(hp p h).pos)
 refine ⟨Q,hQ,lt_of_le_of_lt (density_units hp) ?_,?_⟩
 ·exact (Real.exp_lt_exp.mpr (show -recip F<log δ by linarith)).trans_eq
   (expLn hδ)
 intro x hx ht
 have ha:=(sieve_iff hT hx).mp ht
 have he:(ds x).Coprime Q:=
  Nat.Coprime.prod_right (fun p h=>((hp p h).coprime_iff_not_dvd.mpr
   (ha.2 p (hF p h).2)).symm)
 refine memF.mpr ⟨memR.mpr (modLt _ hQ),?_⟩
 rw[Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,←Nat.gcd_rec]
 exact he.symm

lemma integer_sieve {T:Set NN} (ht:IsSieve T):CentralMass T:=by
 apply Brun.mass_of_obstruction ht
 intro δ hδ
 have ⟨Q,hQ,hsmall,hcover⟩:=finite_obstruction ht hδ
 exact ⟨Q,unitsMod Q,hQ,filtSub _ _,hsmall,hcover⟩

end A397051Transfer.Model

-- A397051/MassLimit.lean
namespace A397051Transfer.Model
open scoped Classical

def good (T:Set NN) (n:NN):=(rng (10^n)).filter (fun x=>allowed T (ds x))

lemma accepted_eq (T:Set NN) (n:NN):accepted T n=(good T n).card/(10:RR)^n:=by
 rw[accepted,total,good,←sum_boole];rfl

lemma prob_sum (n:NN) (A:FS NN):
  ∑k∈A,prob n k=(((rng (10^n)).filter fun x=>ds x∈A).card:RR)/(10:RR)^n:=by
 let V:=(rng (10^n)).filter fun x=>ds x∈A
 have he:=card_eq_sum_card_fiberwise (s:=V) (t:=A) (f:=ds) (fun _ hx=>(memF.mp hx).2)
 simp only[prob,←sum_div]
 change _=(V.card:RR)/_
 rw[he,Nat.cast_sum]
 refine congrArg (·/(10:RR)^n) (sumEq rfl ?_)
 intro k hk
 have he:V.filter (fun x=>ds x=k)=(rng (10^n)).filter (fun x=>ds x=k):=by
  ext x;simp only[V,memF];grind
 rw[he,bin_nat]

lemma prob_band_le (T:Set NN) (n:NN) (w:RR):∑k∈band T n w,prob n k<=accepted T n:=by
 rw[prob_sum,accepted_eq]
 apply divR _ (by positivity)
 apply Nat.cast_le.mpr
 apply cardLe
 intro x hx
 have ⟨hr,h⟩:=memF.mp hx
 exact memF.mpr ⟨hr,(memF.mp h).2.1⟩

lemma accepted_lower {T:Set NN} (ht:IsSieve T):
  ∀ᶠn:NN in topF,1<=202000*accepted T n*u n^2:=by
 filter_upwards[integer_sieve ht,evGe 1] with n hC hn
 let V:=band T n (5*u n^8)
 have hm (k:NN) (hk:k∈V):1<=202000*prob n k*√(n:RR):=
  prob_lower hn (by rw[sqrt_u];exact (memF.mp hk).2.2)
 have he:=sumLe hm
 rw[sumK,nsmulEq,mul1,←sumM,←mulS,sqrt_u] at he
 have hle:(∑k∈V,prob n k)<=accepted T n:=prob_band_le _ _ _
 have hu:0<u n:=by unfold u;positivity
 apply leMulR _ (show 0<u n^6 by positivity)
 rw[oneM,mulA,←powA]
 exact (hC.trans he).trans (mulR
  (mulL hle (by norm_num)) (by positivity))

lemma accepted_pos {T:Set NN} (ht:IsSieve T):∀ᶠn in topF,0<accepted T n:=by
 filter_upwards[accepted_lower ht] with n h
 exact pos_of_mul_pos_right (pos_of_mul_pos_left (pos1.trans_le h) (sqNN _))
  (by norm_num)

lemma accepted_ratio {T:Set NN} (ht:IsSieve T):
  Tends (fun n=>accepted T (n+1)/accepted T n) topF (𝓝 1):=by
 have hz:Tends (fun n:NN=>(606000:RR)/u n) topF (𝓝 0):=
  tendsto_const_nhds.div_atTop u_tendsto
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  (Eventually.of_forall (fun _=>normNN _)) ?_
 filter_upwards[accepted_lower ht,accepted_pos ht,u_tendsto.eventually_ge_atTop 1]
  with n hl hp hu
 have h0:0<u n:=by linarith
 have hs:u n^3<=√((n:RR)+1):=(powR hu (show 3<=8 by decide)).trans
  ((sqrt_u n).ge.trans (rootLe (by linarith)))
 have ha:=(mulL hs (absN (accepted T (n+1)-accepted T n))).trans
  (adjacent T n)
 rw[rNorm,div_sub_one hp.ne',abs_div,abs_of_pos hp,divIff hp h0]
 apply leMulR _ (show 0<u n^2 by positivity)
 linarith only[ha,hl]
end A397051Transfer.Model

-- A397051/LawTails.lean
namespace A397051Transfer.Model
open MoranCount.Free
open scoped Classical

private lemma power_lower (n:NN):(n:RR)^2<=10^n:=by
 induction n with
 |zero=>norm_num
 |succ n ih=>
  rw[castS,pow_succ (10:RR)]
  rcases Nat.eq_zero_or_pos n with h|h
  ·subst n;norm_num
  have h₁:(1:RR)<=n:=mod_cast h
  nlinarith

lemma costs {n:NN} (hv:648<=u n) (ht:8*u n^32*exp (-(u n/4))<=1):
  factor (10^n)*(10+2*10^n*exp (-(u n/4)))+3/2*(2*exp (-(u n/4)))<=1/u n^3:=by
 have hu:1<=u n:=by linarith
 have h0:0<u n:=by linarith
 have hn:(1:RR)<=n:=by rw[←u_pow];exact pow1 hu
 have hp:(0:RR)<n:=by linarith
 have hl:log 10<=10:=by linarith[log_le_sub_one_of_pos (show (0:RR)<10 by norm_num)]
 have ha:factor (10^n)*10*n<=100:=by
  rw[decimal_factor,divMul,divMul,divLe (by positivity)]
  linarith only[power_lower n,mulL hl (sqNN (n:RR))]
 have hb:(n:RR)^2*exp (-(u n/4))<=1:=by
  rw[show (n:RR)^2=u n^32 by rw[←u_pow n,←powM]]
  linarith only[ht]
 have hc:(n:RR)*exp (-(u n/4))<=1:=
  (mulR (lePow hn (by decide:2≠0)) (exp_pos _).le).trans hb
 have hd:factor (10^n)*(2*10^n*exp (-(u n/4)))*n<=20:=by
  rw[decimal_factor]
  have he:(n:RR)*log 10/10^n*(2*10^n*exp (-(u n/4)))*n=
    2*log 10*((n:RR)^2*exp (-(u n/4))):=by field_simp
  rw[he]
  exact (mulLe (mulL hl (by norm_num:(0:RR)<=2))
   hb (by positivity) (by positivity)).trans (by norm_num)
 apply leMulR _ hp
 have he:1/u n^3*n=u n^13:=by
  conv_lhs=>rhs;rw[←u_pow n]
  field_simp
 rw[he]
 linarith only[ha,hd,hc,hv,lePow hu (by decide:13≠0)]

lemma tail_control {T:Set NN} (ht:IsSieve T) {n:NN} (hv:648<=u n):
  let A:=band T n (u n^9)
  |P T n-∑k∈A,primeSlice n k|<=10+2*10^n*exp (-(u n/4))∧
  |accepted T n-∑k∈A,prob n k|<=2*exp (-(u n/4)):=by
 intro A
 have hu:1<=u n:=by linarith
 have h0:0<u n:=by linarith
 have hw:u n^9<=n:=(powR hu (show 9<=16 by decide)).trans_eq (u_pow n)
 have h₈:9<=u n^8:=(by linarith:(9:RR)<=u n).trans (lePow hu (by decide))
 have h₀:0<=1/u n^8:=by positivity
 have h₁:9*(1/u n^8)<=1:=by
  rw[←mulDiv,divLe (by positivity)];linarith
 have he:exp ((n:RR)*(81*(1/u n^8)^2)-1/u n^8*u n^9)<=exp (-(u n/4)):=by
  apply Real.exp_le_exp.mpr
  rw[←u_pow n]
  field_simp
  linarith
 constructor
 ·have h:=band_error (m:=n) ht hw (fun k hk=>hk.le) h₀ h₁
  exact h.trans (by gcongr)
 let V:=(good T n).filter fun x=>ds x∉A
 have hs:V⊆rng (10^n):=fun _ hx=>(memF.mp (memF.mp hx).1).1
 have hh:((V.card:RR))<=2*10^n*exp (-(u n/4)):=by
  refine leT (tail_bound n V (w:=u n^9) h₀ h₁ hs ?_) (by gcongr)
  intro x hx
  have ⟨h,h'⟩:=memF.mp hx
  exact le_of_not_ge (fun hle=>h' ((mem_band hw).mpr ⟨(memF.mp h).2,hle⟩))
 have hsub:((good T n).filter (fun x=>ds x∈A))=
   ((rng (10^n)).filter (fun x=>ds x∈A)):=by
  ext x
  simp only[good,memF]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,(memF.mp h.2).2.1⟩,h.2⟩⟩
 have hcard:(((rng (10^n)).filter (fun x=>ds x∈A)).card:RR)+(V.card:RR)=
   (good T n).card:=by
  rw[←hsub]
  exact_mod_cast (card_filter_add_card_filter_not (s:=good T n) (fun x=>ds x∈A))
 rw[accepted_eq,prob_sum,←hcard,←sub_div,add_sub_cancel_left,
  absNN (by positivity),divLe (by positivity)]
 linarith only[hh]
end A397051Transfer.Model

-- A397051/Ratio.lean
namespace A397051Transfer.Model
open MoranCount.Free
open scoped Classical

lemma cumulative_error {T:Set NN} (ht:IsSieve T) {ε:RR} (he:0<ε):
  ∀ᶠn in topF,|factor (10^n)*P T n-3/2*accepted T n|<=
   3*ε/u n^2+ε*accepted T n:=by
 filter_upwards[close he,exp_tail_small,u_tendsto.eventually_ge_atTop 648,
  u_tendsto.eventually_ge_atTop (1/ε)] with n h₁ h₂ hv hε
 let A:=band T n (u n^9)
 have hu:1<=u n:=by linarith
 have hp:0<u n:=by linarith
 have hw:(A.card:RR)<=2*u n^9:=
  (band_card T n (by positivity:0<=u n^9)).trans (by linarith[pow1 hu (n:=9)])
 have hb (k:NN) (hk:k∈A):
   |factor (10^n)*primeSlice n k-3/2*prob n k|<=ε/u n^11+ε*prob n k:=by
  have ⟨h,ha,_⟩:=memF.mp hk
  exact h₁ k ha.1 (ltSucc (memR.mp h)) (allowed_coprime ht ha)
 have ha:|factor (10^n)*(∑k∈A,primeSlice n k)-
   3/2*∑k∈A,prob n k|<=2*ε/u n^2+ε*accepted T n:=by
  rw[mulS,mulS,←sumSub]
  refine (abs_sum_le_sum_abs _ _).trans ((sumLe hb).trans ?_)
  rw[sumAdd,sumK,nsmulEq,←mulS]
  refine addLe ?_ (mulL (prob_band_le _ _ _) he.le)
  exact (mulR hw (by positivity:0<=ε/u n^11)).trans (eqLe
   (by field_simp))
 have ⟨hp',hr⟩:=tail_control ht hv
 have hu':1/u n^3<=ε/u n^2:=by
  rw[divIff (by positivity) (by positivity)]
  rw[divLe he] at hε
  linarith only[mulR hε (sqNN (u n))]
 have g₁:=mulL hp' (factor_nn (10^n))
 have g₂:=mulL hr (show (0:RR)<=3/2 by norm_num)
 rw[←absNN (factor_nn (10^n)),←abs_mul,absNN (factor_nn (10^n)),mul_sub] at g₁
 rw[←absNN (show (0:RR)<=3/2 by norm_num),←abs_mul,
  absNN (show (0:RR)<=3/2 by norm_num),mul_sub (3/2:RR)] at g₂
 unfold A at ha
 have pay:=(costs hv h₂).trans hu'
 rw[mulDiv 2 ε (u n^2)] at ha
 rw[mulDiv 3 ε (u n^2)]
 exact abs_le.mpr ⟨by linarith only[abs_le.mp g₁,abs_le.mp g₂,abs_le.mp ha,pay],
  by linarith only[abs_le.mp g₁,abs_le.mp g₂,abs_le.mp ha,pay]⟩

def normalizedCount (T:Set NN) (n:NN):=factor (10^n)*P T n/accepted T n

lemma prime_reference_limit {T:Set NN} (ht:IsSieve T):
  Tends (normalizedCount T) topF (𝓝 (3/2)):=by
 apply Metric.tendsto_nhds.mpr
 intro ε he
 filter_upwards[cumulative_error ht (show 0<ε/1000000 by positivity),
  accepted_pos ht,accepted_lower ht,u_tendsto.eventually_ge_atTop 1]
  with n hh hp hl hu
 have hu':0<u n:=by linarith
 rw[Real.dist_eq,normalizedCount,div_sub' hp.ne',mulC (accepted T n) (3/2),abs_div,abs_of_pos hp,div_lt_iff₀ hp]
 refine hh.trans_lt ?_
 have hs:3*(ε/1000000)/u n^2<=(606000*ε/1000000)*accepted T n:=by
  rw[divLe (by positivity)]
  linarith only[mulL hl he.le]
 linarith only[hs,mul_pos he hp]

lemma factor_ratio:Tends (fun n:NN=>factor (10^n)/factor (10^(n+1)))
  topF (𝓝 10):=by
 have h:=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=RR)).const_sub 1).const_mul 10
 norm_num at h
 apply h.congr'
 filter_upwards with n
 rw[decimal_factor,decimal_factor,castS,pow_succ (10:RR)]
 have hl:=log_pos (show (1:RR)<10 by norm_num)
 field_simp
 ring

lemma positive_count {T:Set NN} (ht:IsSieve T):∀ᶠn in topF,0<P T n:=by
 filter_upwards[(prime_reference_limit ht).eventually_const_lt (by norm_num:(0:RR)<3/2),
  accepted_pos ht] with n h hp
 have h':=(lt_div_iff₀ hp).mp h
 rw[zero_mul] at h'
 exact pos_of_mul_pos_right h' (factor_nn _)

lemma cumulative_limit {T:Set NN} (ht:IsSieve T):
  Tends (fun n=>P T (n+1)/P T n) topF (𝓝 10):=by
 have h:=prime_reference_limit ht
 have hg:=(((h.comp (addTop 1)).div h (by norm_num)).mul
  (accepted_ratio ht)).mul factor_ratio
 norm_num at hg
 apply hg.congr'
 filter_upwards[accepted_pos ht,(addTop 1).eventually (accepted_pos ht),
  evGe 1,positive_count ht] with n hn hn' hi hc
 have hl:=log_pos (show (1:RR)<10 by norm_num)
 have h₁:0<factor (10^n):=by rw[decimal_factor];positivity
 have h₂:0<factor (10^(n+1)):=by rw[decimal_factor];positivity
 change normalizedCount T (n+1)/normalizedCount T n*(accepted T (n+1)/accepted T n)*
  (factor (10^n)/factor (10^(n+1)))=P T (n+1)/P T n
 unfold normalizedCount
 field_simp
end A397051Transfer.Model

theorem A397051Transfer.solution : (type_of% @OMA.S_oeis_a397051.main) :=
  A397051Transfer.from_cumulative (fun _ h =>
    ⟨A397051Transfer.Model.positive_count h,A397051Transfer.Model.cumulative_limit h⟩)

end
theorem OMA.solution : type_of% @OMA.S_oeis_a397051.main :=
  A397051Transfer.solution
