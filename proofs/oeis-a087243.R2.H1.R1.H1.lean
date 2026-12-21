import OMAReductions.R_oeis_a087243_R2_H1_R1
import Mathlib

/-!
# An eighth-root lower sieve for every fixed positive even shift
Credit: @GearoidDC (Apache-2.0)

This formalizes a classical linear sieve application. It proves only the
eighth-root step of @pRizz's reduction. No prime pair conclusion is claimed.

The weighted BV proof below is from the merged mse-511808 proof via
@ksepehr in PR 268666, including the modulus comparison adapted here.
The Mertens, delay equation and finite signed family arguments are adapted
from @xor2k, PR 182563, with the original registry source credits below.
Thanks to PrimeNumberTheoremAnd, the OpenAI authors and contributors.
https://github.com/lefttosolve2/open-math-agents/pull/182563
https://github.com/lefttosolve2/open-math-agents/pull/268666

We use the full prefix with log weights. A fixed initial segment of the
Euler product contains all prime divisors of h. Setting their densities to
zero multiplies both signed sums by W h without affecting later decisions.
At z=(2X)^(1/8), take s=3.98 and a modulus ceiling (2X)^0.499.
The linear lower function and Mertens constant cancel the exponential
factors. The model coefficient is above 5.76. The BV error and the loss
of p at most h or p=X are negligible for each fixed h.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d19c829ff3823c11f91450d5bb0a60d25235a7/proofs/mse-511808.lean#L1617-L8195 (via LTS Wiki)
-- Credit: @LordMike
-- The Bombieri-Vinogradov theorem (namespaces OAI and PrimeCluster, everything before the
-- M511 declarations) is copied from the merged proof
-- proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean by @Kay0k1 (merged PR 92915);
-- its own source credits are kept in the comment below.
/- The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The bounded-interval and zero-density lemmas are adapted from the merged
Erdos968.erdos_968.variants.infinite_decreasingTriples.R2 and its step H2. -/
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev Ja (q:ℕ):=DirichletCharacter ℂ q
namespace OAI
namespace LargePrimeGaps
open Filter
open Set MeasureTheory
open scoped Topology ContDiff
def Ww (k n:ℕ):ℕ:= (arithZeta^k) n
lemma Ja7 (k n:ℕ) :
   Ww (k+1) n=∑ d∈n.divisors,Ww k d:= by
 simp only [Ww,pow_succ,ArithmeticFunction.mul_zeta_apply]
lemma Jbu (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) =
     ∑ x∈s,f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← cast_mul,Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]
lemma XZ (k Q:ℕ) :
   (∑ q∈IccF 1 Q,(Ww k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:1≤Q:= one_le_iff_ne_zeroN.mpr hQ
     simp only [Ww,pow_zero,ArithmeticFunction.one_apply,Nat.cast_ite,cast_one,CharP.cast_eq_zero,ite_div,one_div,zero_div,Finset.sum_ite_eq',Finset.mem_Icc,Std.le_refl,hQ1,and_self,↓reduceIte,inv_one]
 | succ k ih =>
   have h:= Jbu (fun n=>(Ww k n:ℝ))
     (fun n=>cast_nonneg _) Q
   simp only [Ja7,Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _=>inv_nonneg.mpr (cast_nonneg _))
def JaX (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n∈(IocF L U).filter (fun n=>n%q=c),f n
def Zd (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 JaX f 0 Y q c
def Jr (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma Ja6 (X:ℕ) {q c:ℕ} (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt X q c-(X:ℝ)/q.totient| ≤
     (Jr X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,Jr] using hr
def Wr:Prop :=
 ∀ A:ℝ,0<A → ∃ b:ℝ,0<b∧∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x →
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (Jr x q:ℝ))≤M*x*(realLog x)^(-A)
lemma U1 {Q X:ℕ} (hQX:Q≤X) (hL:1≤realLog (X:ℝ)) :
   (harmonic Q:ℝ)≤2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):= by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith only [hh,hmono,hL]
open Asymptotics
open Topology
open scoped Convolution Pointwise
def Zf (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
open scoped Classical in
def Jh (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 Zf x χ-if χ=1 then (x:ℂ) else 0
lemma Qj (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Zf x χ=
     (q.totient:ℂ)*(Zd mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Zf
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [Zd,JaX,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma QN (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ=
     (q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [Jh,mul_sub,sum_sub_distrib]
 rw [Qj x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma Ux (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= QN x hq hc hcop
 calc
   _=‖(q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _=‖∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ‖:= congrArg norm hh.symm
   _≤∑ χ:Ja q,‖χ (c:ZMod q)⁻¹*Jh x χ‖:= norm_sum_le _ _
   _≤_:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def Yl (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ)
lemma Jai (x:ℝ) (q:ℕ):0≤Yl x q:= by
 unfold Yl
 positivity
lemma Uw (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤Yl x q:= by
 change (Jr x q:ℝ)≤(⟨Yl x q,Jai x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (Ux x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma UN (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n=>¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':p.Prime:= Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _=n:= hpkn
       _≤X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>vonMangoldt_nonneg)
   _=realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _=_:= by rw [cast_pow,log_powR]
lemma JaA {q:ℕ} (hq:0<q) (χ:Ja q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma Ve (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Zf x χ-Zf x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [Zf,sub_mul,sum_sub_distrib]
   _≤∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:= UN _ hq
open scoped Classical in
lemma Vo (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ-Jh x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:Jh x χ-Jh x χ.primitiveCharacter=
     Zf x χ-Zf x χ.primitiveCharacter:= by
   simp only [Jh,JaA hq χ]
   ring
 rw [he]
 exact Ve x hq χ
lemma Xj (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ‖≤‖Jh x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (Jh x χ.primitiveCharacter)
   (Jh x χ-Jh x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Vo x hq χ) _)
lemma VM (x:ℝ) {q:ℕ} (hq:0<q) :
   Yl x q≤
     (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (Ja q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold Yl
 calc
   _≤(∑ χ:Ja q,(‖Jh x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _=>Xj x hq χ)) hphi.le
   _=_:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
open scoped Classical in
def Jx (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive,
   ‖Jh x χ‖
lemma Vp (x:ℝ) (d:ℕ):0≤Jx x d:= by
 unfold Jx
 positivity
open scoped Classical in
lemma JaG (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,Jx x d:= by
 classical
 let i:Ja q → Sigma (Ja) :=
   fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (Ja) → Ja q :=
   fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:Ja q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈univF.image i,‖Jh x p.2‖:= by rw [sum_image (fun _ _ _ _ h=>hi h)]
   _≤∑ p∈S,‖Jh x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>norm_nonneg _)
   _=_:= by rw [Finset.sum_sigma]; rfl
lemma QL (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (Uw x hq).trans
 apply (VM x hq).trans
 exact add_le_add_left (divRight_le (JaG x hq) (cast_nonneg _)) _
lemma QF (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q=∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:= by simp
lemma Jci (q:ℕ):Ww 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,Ja7]
 calc
   _=∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [Ww,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:= by simp
lemma Qr (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q=>(Ww 2 q:ℝ)/(q:ℝ)) ?_)
   (XZ 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [Jci,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast QF q
lemma X5 (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0:0<q/d:= Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:= mulLeft_le (Qr Q)
     (sum_nonneg (fun _ _=>div_nonneg (hf _) (cast_nonneg _)))
lemma V9 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ))≤
     (∑ d∈IccF 1 Q,Jx x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _≤∑ q∈IccF 1 Q,((∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq=>QL x (memIccF.mp hq).1)
   _=(∑ q∈IccF 1 Q,(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _≤_:= by
     apply add_le_add (X5 _ (Vp x) Q)
     calc
       _≤∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:= by simp [mul_assoc]
def Jc (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n=>if n≤T then f n else 0,by simp⟩
@[simp] lemma ZI (T n:ℕ) (f:ArithmeticFunction ℝ) :
   Jc T f n=if n≤T then f n else 0:= rfl
lemma Jbo (U V:ℕ) :
   mangoldt =
     Jc U mangoldt+
     Jc V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     Jc V (moebius:ArithmeticFunction ℝ)*
       Jc U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-Jc V moebius)*
       (mangoldt-Jc U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (Jc U mangoldt-mangoldt)*hmu
def Jg (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-Jc U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma Yz (U n:ℕ) :
   Jg U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [Jg,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma Qa (U n:ℕ) :
   0≤Jg U n:= by
 rw [Yz]
 exact sum_nonneg (fun _ _=>by split_ifs <;> positivity)
lemma Qb (U n:ℕ) :
   Jg U n≤realLog n:= by
 rw [Yz,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma VC {U n:ℕ} (hn:n≤U) :
   Jg U n=0:= by
 rw [Yz]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate
lemma Qp {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   linarith only [h]
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:= hh
   _=_:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma Wl {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i•v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:= Qp s (fun i=>‖c i‖)
     (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>norm_nonneg _)
     (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])
lemma Jbz {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i=>inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i•v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _=>sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (Wl s v c).trans
   calc
     _≤∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi=>mulLeft_le (hrows i hi) (sq_nonneg _))
     _=B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith only [hA,hn,norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:= by ring
     _≤_:= hn2.trans hprod
     _=(B*‖x‖^2)*A:= by ring
def JI (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma Jcr:JI 0=1:= by simp [JI]
@[simp] lemma Jcq (x:ℝ):‖JI x‖=1:= by simp [JI,Complex.norm_exp]
lemma JbY (x y:ℝ):JI (x+y)=JI x*JI y:= by
 unfold JI
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma JbO (x:ℝ):conj (JI x)=JI (-x):= by
 unfold JI
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma Jap (n:ℕ) (x:ℝ):JI ((n:ℝ)*x)=JI x^n:= by
 unfold JI
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma JaK {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖JI x-1‖:= by
 rw [JI,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith only [hx,pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith only [h]
lemma XS (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,JI ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= JaK hx
 have hn:0<‖JI x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (JI x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖JI x^N-1‖≤2:= by
   calc
     _≤‖JI x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _=2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,JI x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [Jap]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 linarith only [htimes]
lemma Jbc {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i∧t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i=>⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith only [hjl,hiu,h,hil,hju]
 calc
   _≤∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ=>(1:ℝ)/k) hinj).symm
   _≤∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _=>by positivity)
   _=_:= by simp [harmonic_eq_sum_Icc]
lemma Qw {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= Jbc s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    linarith only [h],
     by nlinarith only [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     linarith only [h])
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma Jcp (m:ℤ):JI m=1:= by
 unfold JI
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma Jb7 (x:ℝ) (m:ℤ):JI (x-m)=JI x:= by
 rw [sub_eq_add_neg,JbY]
 have h:JI (-(m:ℝ))=1:= by simpa using Jcp (-m)
 rw [h,mul_one]
def Yr (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma U6 (x:ℝ):|Yr x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [Yr]
 exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
lemma JbV (x:ℝ):JI (Yr x)=JI x:= Jb7 _ _
lemma QJ (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,JI ((n:ℝ)*Yr x))=
     ∑ n∈rangeF N,JI ((n:ℝ)*x):= by
 simp_rw [Jap,JbV]
lemma VN {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|Yr (θ i-a)-Yr (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Yr]
 convert h using 2
 push_cast
 ring
lemma YI {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j=>Yr (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact VN s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j=>decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply Qw _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(U6 _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j=>0≤r j) (fun j=>1/|r j|)
   linarith only [hp,hm,he]
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _≤∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←QJ]
       exact XS N (U6 _) (hn j hj)
     _=(∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:= by linarith only [hrec]
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith only [hoff]
def Zo (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n=>JI (-((n:ℕ):ℝ)*θ))
lemma Qf (N:ℕ) (θ η:ℝ) :
   inner ℂ (Zo N θ) (Zo N η)=
     ∑ n∈rangeF N,JI ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 simp_rw [mul_comm (JI _)]
 simp_rw [JbO,←JbY]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>JI ((n:ℝ)*(θ-η))) N
lemma WZ (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (Zo N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 apply sum_congr rfl
 intro n _
 rw [JbO]
 congr 2
 ring
lemma Jal {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Zo N (θ i))
     (Zo N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [Qf]
   have hh:= YI s (fun i=>-θ i) hD
     (fun j hj k hk hjk m=>by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= Jbz s (fun i=>Zo N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [WZ,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma Jb4 (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma VG {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith only [he,hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith only [he,ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= Jb4 (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma VH (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r∧r<1∧r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= Jal s (fun r=>(r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m=>VG
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma JbN {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Ua {q:ℕ} [NeZero q] (χ:Ja q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:Ja q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [JbN]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma QA {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:Ja q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [Ua,mul_comm]
 exact hh
lemma Up {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= QA hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def Z0 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (Ja q):= WithLp.toLp 2 (fun χ=>χ u)
lemma JbU {q:ℕ} [NeZero q] (χ:Ja q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma Jae {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (Z0 u) (Z0 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Z0]
 simp_rw [JbU]
 have he:(∑ χ:Ja q,χ v*χ (u.val⁻¹))=
     ∑ χ:Ja q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma Jbj {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (Z0 u) (Z0 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [Jae]
   simp_rw [apply_ite norm]
   simp
 have h:= Wl univF (fun u:(ZMod q)ˣ=>Z0 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Z0,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def JY {q N:ℕ} (a:Fin N→ℂ) (χ:Ja q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Jt {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma Qz {q:ℕ} {χ:Ja q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma Ja1 {q:ℕ} [NeZero q] (χ:Ja q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma Y8 {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:Ja q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*JY a χ=
     ∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (Qz hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold JY
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*Jt a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,Jt]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*Jt (q:=q) a (u:ZMod q):= Ja1 _ _
   _=_:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
open scoped Classical in
lemma Jaz {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ=>‖z‖^2) (Y8 a hp)
       rwa [norm_mul,mul_pow,Up (Qz hp)] at h
     _≤∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
     _=∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:Ja q=>χ⁻¹)
         inv_involutive.bijective _ _ (fun _=>rfl)
     _≤_:= Jbj _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def ZU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma UX {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(ZU u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:ZU u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [ZU,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma Vi {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤ZU u∧ZU u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def Wu {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= ZU x.2
lemma QI (Q:ℕ) :
   Injective (Wu (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [Wu,UX] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma UL {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   Jt (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(ZU u:ℝ)):= by
 unfold Jt
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI ZU
 push_cast
 congr 1
 ring
open scoped Classical in
lemma Z6 (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),
       ‖JY a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (Wu (Q:=Q))
 have hs:∀ r∈s,0≤r∧r<1∧r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(Vi u).1,(Vi u).2,by
     rw [Wu,UX]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Jt (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _=>Jaz a)
   _=∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (QI Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [UL]
     rfl
   _≤_:= VH s hQpos hs N a
lemma JaN {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
open scoped Classical in
def Jl (Q:ℕ)
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
open scoped Classical in
lemma Y3 {Q:ℕ}
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤Jl Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _=>hf q χ))
open scoped Classical in
lemma JaB {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   (Jl Q (fun q χ=>f q χ*g q χ))^2≤
     Jl Q (fun q χ=>f q χ^2)*
     Jl Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,Ja (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,Ja (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→Ja (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,Ja (q.val+1),w x*a x.1 x.2)=
       Jl Q a:= by
   rw [Fintype.sum_sigma]
   unfold Jl
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split_ifs <;> simp
 have h:=JaN univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _=>hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
open scoped Classical in
lemma Wz (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (Jl Q (fun _ χ=>‖JY a χ*JY b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=JaB (Q:=Q)
   (fun _ χ=>‖JY a χ‖) (fun _ χ=>‖JY b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (Z6 Q M a) (Z6 Q N b)
   (Y3 _ (fun _ _=>sq_nonneg _))
   ((Y3 _ (fun _ _=>sq_nonneg _)).trans (Z6 Q M a)))
lemma Wm {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=YI s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith only [h]
lemma V2 {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma XP {q N:ℕ} [NeZero q] (u:ZMod q) :
   Jt (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,JI ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold Jt
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI
 push_cast
 congr 1
 ring
lemma W9 {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,JI ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=Wm univF θ (by omega:0<q)
     (fun _ _ _ _ hne m=>V2 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=Y8 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _=‖∑ u:(ZMod q)ˣ,Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,JY,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,XP]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _=>norm_nonneg _)
     _≤_:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=Up (Qz hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _=_:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
lemma UK (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _≤w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:= by nlinarith only [hw0,hB]
lemma Jq:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma Jax {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=UK (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   Jq (by simp) hB N (fun n _=>by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact W9 hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (Jq (sub_leN N 1)) (by norm_num)) hB)
lemma Jaa {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (Jax hq hχ _).trans
         (mulRight_le
           (mulLeft_le (Jq (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
lemma Jbx {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact W9 hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
def Js {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma J7 {N:ℕ} (a:Fin N→ℂ):0 ≤ Js a:= sqrt_nonneg _
lemma Ws {N:ℕ} (a:Fin N→ℂ) :
   Js a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
open scoped Classical in
def Jz {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
open scoped Classical in
lemma Yq {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a) ≤ Js a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [Jz]
 split <;> simp
open scoped Classical in
lemma WO {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a)^2+Js (Jz (fun n=>¬p n) a)^2=
     Js a^2:= by
 rw [Ws,Ws,Ws,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [Jz,h]
lemma JbQ {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Js (Jz p a)*Js (Jz r b)+
     Js (Jz (fun m=>¬p m) a)*Js (Jz (fun n=>¬r n) b) ≤
     Js a*Js b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then Js (Jz p a) else Js (Jz (fun m=>¬p m) a))
   (fun z=>if z then Js (Jz r b) else Js (Jz (fun n=>¬r n) b))
 simp at h
 rw [WO,WO,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (J7 _) (J7 _))
   (mul_nonneg (J7 _) (J7 _))) (mul_nonneg (J7 a) (J7 b))).mp h
def JD (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma ZP (Q M N:ℕ):0 ≤ JD Q M N:= by
 unfold JD
 positivity
lemma Vb (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Jl Q (fun _ χ=>‖JY a χ*JY b χ‖) ≤
     JD Q M N*Js a*Js b:= by
 have h:=Wz Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(JD Q M N*Js a*Js b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,Ws,Ws]
   unfold JD
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (Y3 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (ZP _ _ _) (J7 _))
     (J7 _))).mp h
open scoped Classical in
lemma UZ {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,f q χ≤g q χ):Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
open scoped Classical in
lemma YU {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>f q χ+g q χ)=
     Jl Q f+Jl Q g:= by
 simp only [Jl,sum_add_distrib,mul_add]
def JT {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
open scoped Classical in
lemma Jbq {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (H:ℕ) :
   JT a b t χ=
     JT (Jz (fun m=>t m≤H) a) (Jz (fun n=>n.val<H) b) t χ+
     JY (Jz (fun m=>¬t m≤H) a) χ*
       JY (Jz (fun n=>n.val<H) b) χ+
     JT (Jz (fun m=>¬t m≤H) a) (Jz (fun n=>¬n.val<H) b) t χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [Jz,hm,hn,ht] <;> (try omega) ; ring
open scoped Classical in
lemma Jba {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (hb:∀ n,b n≠0→n.val=L) :
   JT a b t χ=
     JY (Jz (fun m=>L<t m) a) χ*JY b χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,Jz]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [Jz,he,ht] ; ring
lemma XY (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:Ja (q.val+1)) :=
     Jba a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (Vb Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (Yq _ _) (ZP _ _ _))
       (J7 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=Jz p a
   let a₁:=Jz (fun m=>¬p m) a
   let b₀:=Jz r b
   let b₁:=Jz (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,Jz,r] at hn
       split_ifs at hn with h;exacts [⟨hn,h⟩,absurd rfl hn]
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,Jz,r] at hn
       split_ifs at hn with h;exacts [absurd rfl hn,⟨hn,h⟩]
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= UZ (Q:=Q)
     (f:=fun _ χ=>‖JT a b t χ‖)
     (g:=fun _ χ=>‖JT a₀ b₀ t χ‖+
       ‖JY a₁ χ*JY b₀ χ‖+
       ‖JT a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Jbq a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [YU,YU] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=Vb Q M N a₁ b₀
   have hpair:=JbQ p r a b
   have hcross:Js a₁*Js b₀ ≤ Js a*Js b :=
     mul_le_mul (Yq _ _) (Yq _ _)
       (J7 _) (J7 _)
   have hC:=ZP Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change Js a₀*Js b₀+Js a₁*Js b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*JD Q M N*
     (Js a₀*Js b₀+Js a₁*Js b₁) ≤ _ at hp
   push_cast
   linarith only [hsplit,h0,h1,hR,hp,hc]
lemma Jbp (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 apply XY Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma Vk (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith only [hnX,hdm,hm]⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by linarith only [hnX,hdm])⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith only [hd1,hm1],
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; linarith only [h]⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def Jf {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:Ja q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma ZT {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold Jf
 calc
   _=∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he: p.1*p.2=n:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _=_:= by
     rw [Vk X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma JbE {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f+g) χ=Jf X f χ+Jf X g χ:= by
 simp [Jf,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma JbD {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f-g) χ=Jf X f χ-Jf X g χ:= by
 unfold Jf
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma Xw {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X mangoldt χ=
     Jf X (Jc U mangoldt) χ+
     Jf X (Jc V moebius*ArithmeticFunction.log) χ-
     Jf X (Jc V moebius*
       Jc U mangoldt*arithZeta) χ+
     Jf X ((moebius-Jc V moebius)*
       Jg U) χ:= by
 have h:=congrArg (fun f=>Jf X f χ) (Jbo U V)
 simpa only [JbE,JbD,Jg,mul_assoc] using h
lemma W8 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):Js a ≤ sqrtR N*A:= by
 have hh:Js a^2 ≤ (N:ℝ)*A^2:= by
   rw [Ws]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (J7 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def Ze (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def Zi (U N:ℕ):Fin N→ℂ :=
 fun n=>(Jg U n.val:ℂ)
lemma QU (V M:ℕ) (m:Fin M) :
   ‖Ze V M m‖ ≤ 1:= by
 unfold Ze
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma QT (V M:ℕ) :
   Js (Ze V M) ≤ sqrtR M:= by
 simpa only [mul_one] using W8 (Ze V M)
   zero_le_one (QU V M)
lemma Qo (U N:ℕ) (n:Fin N) :
   ‖Zi U N n‖≤realLog N:= by
 rw [Zi,norm_real,norm_eq_absR,
   abs_of_nonneg (Qa _ _)]
 exact (Qb _ _).trans (Jq n.isLt.le)
lemma Qn (U N:ℕ) :
   Js (Zi U N) ≤ sqrtR N*realLog N:= by
 apply W8 _ _ (Qo U N)
 simpa using Jq (zero_leN N)
lemma U8 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   Jl Q (fun _ χ=>‖JT
     (Jz p (Ze V M))
     (Jz r (Zi U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=Jbp Q M N k hk
   (Jz p (Ze V M))
   (Jz r (Zi U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*JD Q M N :=
   mul_nonneg (by positivity) (ZP _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((Yq _ _).trans (QT _ _)) hC
 · exact (Yq _ _).trans (Qn _ _)
 · exact J7 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma Zq {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤n∧n≤N):=by simpa only [not_and,not_le,Finset.mem_Icc] using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma WB {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma Uc {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     JT (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [ZT]
 rw [Zq (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul,Nat.div_zero,Order.lt_one_iff,Finset.Icc_eq_empty_of_lt,Finset.sum_empty,mul_zero])]
 have he:JT (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [←WB (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma Vh {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [Uc]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [Ze,hm,not_lt_of_ge hm]
 · simp [Ze,hm,lt_of_not_ge hm]
def Ym (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma Ja8 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:Ja q) :
   ‖Jf X f χ‖≤Ym X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma WK (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤A) (hf:∀ n∈IccF 1 D,|f n|≤A) :
   Ym X (Jc D f)≤(D:ℝ)*A:= by
 have he:Ym X (Jc D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤D),|f n|:= by
   simp only [Ym,ZI,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤D)⊆IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤D)).card:ℝ)*A:= by simp
   _≤(D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa only [Nat.card_Icc,add_tsub_cancel_right] using card_le_cardF hs)
lemma WL {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*ArithmeticFunction.log) χ‖ ≤
     Ym X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact Zq _ (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul]) _
 simp only [he]
 have h:=Jaa hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma WA {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     Ym X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact Zq _ (by simpa only [cast_zero] using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=Jbx hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma Q5 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V<n):(Jc U f*Jc V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤U
 · by_cases h2:p.2≤V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [ZI,h2]
 · simp [ZI,h1]
lemma Qm (U V n:ℕ) :
   |(Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt) n|≤realLog n:= by
 rw [mul_apply]
 calc
   _≤∑ p∈n.divisorsAntidiagonal,
       |Jc V (moebius:ArithmeticFunction ℝ) p.1*
         Jc U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _≤∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |Jc V (moebius:ArithmeticFunction ℝ) p.1|≤1:= by
       rw [ZI]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |Jc U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [ZI]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma Qk (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):Jc D f=f:= by
 ext n
 by_cases hn:n≤D
 · simp [ZI,hn]
 · simp [ZI,hn,hf n (lt_of_not_ge hn)]
lemma Ja2 (X U:ℕ) :
   Ym X (Jc U mangoldt)≤(U:ℝ)*realLog U:= by
 apply WK
 · simpa using Jq (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Jq (memIccF.mp hn).2)
lemma Jbf (X V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ))≤V:= by
 have h:=WK X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma XX (X U V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)≤(V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=Jc V (moebius:ArithmeticFunction ℝ)*
   Jc U mangoldt
 have he:Jc (V*U) f=f :=
   Qk _ _ (fun n hn=>Q5 V U n _ _ hn)
 change Ym X f≤_
 rw [←he]
 apply WK
 · simpa only [cast_mul,CharP.cast_eq_zero,Real.log_zero] using Jq (zero_leN (V * U))
 · intro n hn
   exact (Qm U V n).trans (Jq (memIccF.mp hn).2)
lemma JaZ {q:ℕ} (hq:1 < q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (Ja8 X (Jc U mangoldt) χ).trans
   (Ja2 X U)
 have h1:= (WL hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (Jbf X V) hL)
 have h2:= (WA hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)).trans
     (mulRight_le (XX X U V) hK)
 rw [Xw,Vh]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def JS {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:Ja q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma UQ {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:Ja q) :
   JS X D E a b χ=
     JT (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:JT
     (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT Jz
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold JS
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←WB (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma Jar {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
open scoped Classical in
lemma Uh (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*JD Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=U8 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:Jz (fun _:Fin (X/D+1)=>True)
     (Zi U (X/D+1))=Zi U (X/D+1):= by
   funext n
   simp [Jz]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JT
       (Jz (fun m:Fin E=>D ≤ m.val) (Ze V E))
       (Zi U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [UQ X D E hD]
   rfl
 rw [he]
 exact h
lemma XQ {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:Ja q) :
   JS X 1 (X+1) a b χ=JS X 1 E a b χ:= by
 unfold JS
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp only [Nat.div_eq_of_lt hx,zero_add,Finset.range_one,Finset.sum_singleton,hb,cast_zero,zero_mul,mul_zero]
lemma Vg {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [ZT]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     JS X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold JS
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp only [Finset.mem_Ico,Order.lt_add_one_iff,Finset.mem_Icc]]
   apply sum_congr rfl
   intro m _
   rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [he,XQ X (2^k) hk _ _ (by simp)]
 exact Jar _ k
lemma Xv {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Vg X k hk]
 have hf:(fun m=>(((moebius-
       Jc V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
open scoped Classical in
lemma Jby {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,Jl Q (f i):= by
 induction s using Finset.cons_induction with
 | empty=>simp [Jl]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,YU,ih]
lemma WR {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma WN {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(Jg U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [VC hnle]
 rw [hz,mul_zero]
lemma VV {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
       JS X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Xv X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1<2^(j+1)∧U<X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1<2^(j+1)
 · exact WN X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact WR X U V (2^j) (2^(j+1)) (by omega) χ
lemma UD (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=UZ (Q:=Q)
   (f:=fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ‖) (fun _ χ=>by
         rw [VV X U V k hk]
         exact norm_sum_le _ _)
 rw [Jby] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact Uh Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma Y5 {a b:ℝ} (ha:0≤a) (hb:0≤b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith only [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma QW {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (Y5 hm hz) (Y5 hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _=_:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma YB {a b x:ℝ} (ha:0≤a) (hb:0≤b)
   (hx:0≤x) (hab:a*b≤4*x) :
   sqrtR a*sqrtR b≤2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma Vl {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= YB hm hn hx hmn
 have hmt':= YB hm ht.le hx hmt
 have hnt':= YB hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:= by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:= by ring
     _≤(2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith only [hmt',hnt']) (by positivity) (by positivity)
     _=_:= by linarith only [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m≤8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (QW hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma U9 (X T j:ℕ)
   (hleft:T+1<2^(j+1)) (hright:T<X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:= by
 have hD:0<2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j≤X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j≤X:= by nlinarith only [hprod]
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:= by rw [hpow]; linarith only [hX,hdiv]
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   linarith only [hprod]
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def J1 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma Yf (n:ℕ):0≤(harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma YK (Q X T:ℕ):0≤J1 Q X T:= by
 have hh:=Yf (Q^2)
 unfold J1
 positivity
lemma VB (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   JD Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       J1 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=U9 X T j hleft hright
 apply Vl (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (Yf _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma WQ (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc T moebius)*
       Jg T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 apply (UD Q X T T k hk).trans
 let K:=((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ)
 have hK:0≤K:= mul_nonneg
   (mul_nonneg (by positivity) (YK _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=VB Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ)≤realLog (X+1:ℕ) :=
     Jq (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1≤X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _≤K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (YK _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
open scoped Classical in
lemma Xk {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ≤g q χ) :
   Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
open scoped Classical in
lemma XM (Q:ℕ) {A:ℝ} (hA:0≤A) :
   Jl Q (fun _ _=>A)≤(Q:ℝ)^2*A:= by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0<d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0<(d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (Ja d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (Ja d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (Ja d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,A)≤_
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _=(d:ℝ)*A:= by field_simp
       _≤(Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d≤Q by dsimp [d]; omega)) hA
   _=_:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
def Jn (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma JP (n:ℕ):0≤realLog (n:ℝ):= by simpa using Jq (zero_leN n)
lemma ZB (Q X T:ℕ):0≤Jn Q X T:= by
 have hQ:=JP Q
 have hT:=JP T
 have hX:=JP (X+1)
 have hTT:=JP (T*T)
 unfold Jn
 positivity
lemma XN {q Q:ℕ} (hqQ:q≤Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (Jq hqQ)))
   (Yf _) (sqrt_nonneg _)
lemma UI {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖:= by
 rw [Vh]
 apply (JaZ hq hχ X T T).trans
 apply add_le_add_left
 unfold Jn
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (XN hqQ)
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)
 · exact mulLeft_le (XN hqQ)
     (mul_nonneg (cast_nonneg _) (JP _))
lemma QH (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun q χ=>if 1<q.val+1 then
     ‖Jf X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have h:=Xk (Q:=Q)
   (f:=fun q χ=>if 1<q.val+1 then ‖Jf X mangoldt χ‖ else 0)
   (g:=fun _ χ=>Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖) (fun q χ hχ=>by
     by_cases hq:1<q.val+1
     · rw [if_pos hq]
       exact UI hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (ZB _ _ _) (norm_nonneg _))
 rw [YU] at h
 exact h.trans (add_le_add (XM _ (ZB _ _ _))
   (WQ Q X T k hk))
lemma Jch {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive):χ≠1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma Jaw {q:ℕ} (X:ℕ) (χ:Ja q) :
   Zf (X:ℝ) χ=Jf X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [Zf,Jf,floor_natCast,he,mul_comm]
open scoped Classical in
lemma VJ (X:ℕ) {q:ℕ} (hq:1<q) :
   Jx (X:ℝ) q=
     ∑ χ∈(univF:Finset (Ja q)).filter DirichletCharacter.IsPrimitive,
       ‖Jf X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [Jh,if_neg (Jch hq (mem_filter.mp hχ).2),
   sub_zero,Jaw]
lemma Xb {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
open scoped Classical in
lemma Vz (Q X T k R:ℕ) (hR:1≤R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R<d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R<q.val+1 then Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,Xb]
 rw [he,mul_sum]
 apply le_trans (b:=Jl Q (fun q χ=>if 1<q.val+1 then
   ‖Jf X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R<q.val+1
   · have hq1:1<q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←VJ X hq1]
     have hrq:(R:ℝ)≤q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (Vp _ _) (cast_nonneg _))
       _=_:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact QH Q X T k hk
lemma Xa {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   Jn Q X T ≤ Jn P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (Jq hQP))
     (by have h:=JP Q; positivity) (sqrt_nonneg _)
 unfold Jn
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (JP _)))
def JZ (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma WI (Q:ℕ):0<JZ Q:= by
 unfold JZ
 have h:=JP (Q^2)
 linarith only [h]
lemma Jcf {q Q:ℕ} (hqQ:q≤Q) :
   (harmonic (q^2):ℝ)≤JZ Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (Jq (Nat.pow_le_pow_left hqQ 2)))
def Jw (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*Jn Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)
lemma Qg (Q X T R k:ℕ) :
   0≤Jw Q X T R k:= by
 have hs:=ZB Q X T
 have hh:=(WI Q).le
 have hl:=JP (X+1)
 unfold Jw
 positivity
lemma VD (Q X T D:ℕ) (hD:1≤D) (hQ:2*D≤Q) :
   J1 (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X):= by
 let H:=JZ Q
 have hH:0≤H:= (WI Q).le
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hQr:2*(D:ℝ)≤Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (Jcf hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _=_:= by ring
 unfold J1
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _=_:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
lemma Xn (Q X T k D:ℕ) (hD:1≤D)
   (hQ:2*D≤Q) (hk:X+1≤2^k) :
   (∑ d∈IocF D (2*D),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     Jw Q X T D k:= by
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hdq:((2*D:ℕ):ℝ)≤Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith only [hdq,show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*Jn (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*Jn Q X T):= by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*Jn Q X T :=
       mulLeft_le (Xa hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Jn Q X T :=
       mulRight_le hsq (ZB _ _ _)
     _=_:= by push_cast; ring
 have hbilin:=VD Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 have h:=(Vz (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Jw
 ring
lemma WH (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤R) (hRD:R≤D) :
   Jw Q X T D k≤Jw Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0<R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 unfold Jw
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma JbP {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma Ja4 (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*Jw (2^(r+n)) X T (2^r) k:= by
 rw [JbP]
 calc
   _≤∑ _j∈rangeF n,Jw (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (Xn (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact WH _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:= by simp
lemma Wg (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r≤2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=V9 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (Ja4 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma Yy (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (Wg X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma JaH (x:ℝ) (q:ℕ) :
   (Jr x q:ℝ)≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (Jr x q:ℝ) ≤
   ((⟨(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤_
   calc
     _≤|Zd mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (Ja6 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma QV (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _=>JaH x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:= mulLeft_le (Qr Q) (abs_nonneg _)
lemma WS {x:ℝ} (hx:0≤x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (QV x Q).trans
 apply add_le_add le_rfl
 have h1:0≤x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith only [h]
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
def Jaq:Prop :=
 ∀ A B:ℝ,0<A → 0<B → ∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x → ∀ d:ℕ,0<d → (d:ℝ)≤(realLog x)^B →
     ∀ χ:Ja d,χ.IsPrimitive →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A)
open scoped Classical in
lemma Jab {x M:ℝ} (hM:0≤M) {d:ℕ} (hd:0<d)
   (h:∀ χ:Ja d,χ.IsPrimitive → ‖Jh x χ‖≤M) :
   Jx x d/(d.totient:ℝ)≤M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0<(d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (Ja d)=d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,M:= by
     exact sum_le_sum (fun χ hχ=>h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:Ja d,M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>hM)
   _=_:= by simp [hcard,mul_comm]
lemma JaS {x M:ℝ} (hM:0≤M) (R:ℕ)
   (h:∀ d:ℕ,0<d → d≤R → ∀ χ:Ja d,
     χ.IsPrimitive → ‖Jh x χ‖≤M) :
   (∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))≤(R:ℝ)*M:= by
 calc
   _≤∑ _d∈IccF 1 R,M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:= memIccF.mp hd
     exact Jab hM (by omega) (h d (by omega) hdR)
   _=_:= by simp
def J8 (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma VR:Monotone J8:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma Wn {x:ℝ} (hx:1≤x) :
   x<((2^(J8 x):ℕ):ℝ)∧((2^(J8 x):ℕ):ℝ)≤2*x:= by
 have hf:0<⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold J8
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (floor_le (by linarith only [hx]))
   push_cast at hh
   linarith only [hh]
lemma Ya {X:ℕ} (hX:2≤X) :
   realLog (X+1:ℕ)≤2*realLog (X:ℝ):= by
 have hx:(2:ℝ)≤X:= by exact_mod_cast hX
 calc
   _≤realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith only [hx])
   _=_:= by rw [log_powR]; ring
lemma YA {X:ℕ} (hX:2≤X) (hL:1≤realLog (X:ℝ)) :
   X+1≤2^(J8 (X+1:ℕ)) ∧
     (J8 (X+1:ℕ):ℝ)≤6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (Wn (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤X+1))).1.le
 · rw [J8,floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤realLog 2:= by linarith only [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2≤4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= Ya hX
     nlinarith only [hL,hl2,h]
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith only [hL,hd,hn]
lemma UE {Q X T:ℕ} (hX:2≤X)
   (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   Jn Q X T≤32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤L:= by dsimp [L,x]; linarith only [hL]
 have htX:(T:ℝ)≤x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:realLog (T:ℝ)≤L:= Jq (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ)≤L:= Jq hQX
 have hxxL:realLog (X+1:ℕ)≤2*L:= Ya hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q)≤4*x^(1/4:ℝ)*L:= by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith only [hL,hqL])
       (by have hh:=JP Q; linarith only [hh]) (by positivity)
     _=_:= by ring
 have ht2:((T*T:ℕ):ℝ)≤x^(1/8:ℝ):= by
   calc
     _=(T:ℝ)^2:= by push_cast; ring
     _≤(x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ)≤2*L:= by
   calc
     _=2*realLog (T:ℝ):= by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:= by linarith only [htL]
 have he1:x^(1/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T≤x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (JP _) (by positivity)
     _≤_:= mulLeft_le (by dsimp [L,x] at *; nlinarith only [hL]) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _=16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _=_:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold Jn
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 linarith only [h1,h2,h3,mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma QM {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   JZ Q≤3*realLog (X:ℝ):= by
 unfold JZ
 rw [cast_pow,log_powR]
 have h:= Jq hQ
 norm_num only [Nat.cast_ofNat]
 linarith only [h,hL]
lemma XA {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   sqrtR (JZ Q)≤2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (QM hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith only [hL])).mpr
 nlinarith only [hL]
lemma JbK {x L a b c:ℝ} (hx:0<x) (hL:0<L)
   (h:L^a≤x^b):x^(1-b)*L^c≤x*L^(c-a):= by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _=_:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma ZX {x L a b a' b' c:ℝ}
   (hx:1≤x) (hL:1≤L) (h:L^a≤x^b) (ha:a'≤a) (hb:b≤b') :
   x^(1-b')*L^c≤x*L^(c-a') :=
 JbK (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma YO (a:ℝ) {s:ℝ} (hs:0<s) :
   ∀ᶠ x:ℝ in atTop,(realLog x)^a≤x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith only [hx]:0≤x) _),one_mul] using h
lemma Qh {Q X T R k:ℕ} {A:ℝ}
   (hA:0<A) (hX:2≤X) (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*realLog (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   Jw Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤L:= hL
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith only [hA])
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= ZB Q X T
 have hHnonneg:= (WI Q).le
 have hshort:= UE hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤x*L^(-A-3):= by
   convert ZX (c:=2) hx1 hL1 hpower
     (show A+5≤A+10 by linarith only []) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*Jn Q X T≤256*x*L^(-A-3):= by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _=256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:= by linarith only [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ)≤84*L^3:= by
   calc
     _≤(6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith only [hL,hk]
       · exact Ya hX
     _=_:= by ring
 have hRpos:0<(R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):= by
   calc
     _≤4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤x*L^(-A-6):= by
   convert ZX (c:=1) hx1 hL1 hpower
     (show A+7≤A+10 by linarith only []) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact XA hQX hL
     _=32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:= by linarith only [habs2]
 have hb3:4*(Q:ℝ)*JZ Q*sqrtR X≤48*x*L^(-A-6):= by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact QM hQX hL
     _=48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _=_:= by rw [hh]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)≤7056*x*L^(-A-3):= by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith only [hbracket]) (by positivity) (by positivity)
     _=_:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold Jw
 change _≤8000*x*L^(-A-3)
 linarith only [hshortTotal,hlarge,mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
lemma VK {A:ℝ} (hA:0<A) {X:ℕ}
   (hX:16≤X) (hL:2≤realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*realLog (X:ℝ) ∧
     (k:ℝ)≤6*realLog (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= J8 (X+1:ℕ)
 let r:ℕ:= J8 (L^B)
 let m:ℕ:= J8 y
 have hx16:(16:ℝ)≤x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1≤x:= by linarith only [hx16]
 have hx:0<x:= by linarith only [hx1]
 have hL1:1≤L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0<L:= by linarith only [hL1]
 have hB:0<B:= by dsimp [B]; linarith only [hA]
 have hLB:1≤L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤x^(1/2:ℝ):= by
   calc
     _≤x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _≤_:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B=-A-10:= by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B≤y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _≤x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _≤y:= by dsimp [y]; linarith only [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤y:= hLB.trans hLy
 have hry:r ≤ m:= VR hLy
 have hrbounds:= Wn hLB
 have hmbounds:= Wn hy1
 have hsqrt:4*x^(1/2:ℝ)≤x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith only [hx16]
   linarith only [hs]
 have hymX:2*y≤x:= by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:= hsqrt
 have hmX:2^m≤X:= by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):= by
   have hy0:0≤y:= by positivity
   have hyx:y≤x:= by linarith only [hymX,hy0]
   push_cast
   change y≤x+1
   linarith only [hyx]
 have hmk:m≤k:= VR hymk
 have hkbounds:= YA (show 2≤X by omega) (show 1≤realLog (X:ℝ) by linarith only [hL1])
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:= hmbounds.2
     _=_:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma UR {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   VK hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= U1 hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf P]
 have hsmallR:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply JaS (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hhi:= Qh hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (Qg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ J8 (X+1:ℕ):= by
     unfold J8
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (J8 (X+1:ℕ):ℝ)).trans
     (YA (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= Jq hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity) (by positivity)
 have hfinite:= Yy X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))+
   (n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 linarith only [hsmallTotal,hhighTotal,hcost]
lemma Uv {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith only [hX16]
 have hX0:(0:ℝ) < X:= by linarith only [hX1]
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith only [hL]
 have hL0:0 < L:= by linarith only [hL1]
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith only [hceil])
     _ ≤ _:= Ya (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith only [hX1,hceil])
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith only [hA])) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith only [hA])
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith only [hX16]
     linarith only [hs]
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= UR hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= U1 hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert ZX (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith only []) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= WS hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf Q]
   linarith only [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith only [hlogx0])
       (by linarith only [hloghi]) (by linarith only [hA])
     _ = _:= by
       rw [Real.div_rpow (by linarith only [hlogx0]:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma Wy (hs:Jaq):Wr:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith only [hA]) (by linarith only [hA])
 refine ⟨A+10,by linarith only [hA],(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (YO (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply Uv hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith only [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex
def Jd {q:ℕ} [NeZero q] (χ:Ja q):ℂ → ℂ :=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def Zm {q:ℕ} [NeZero q]
   (χ:Ja q) (s:ℂ):ℂ :=
 -deriv (Jd χ) s/Jd χ s
lemma WG {q:ℕ} [NeZero q]
   (χ:Ja q):Differentiable ℂ (Jd χ):= by
 unfold Jd
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma YV {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1 ≤ s.re) :
   Jd χ s≠0:= by
 unfold Jd
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma WF {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:Jd χ s≠0) :
   AnalyticAt ℂ (Zm χ) s:= by
 have h:= (WG χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma V5 {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   Zm χ s =
     LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):= by
 have hs1:s≠1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s /
     LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:Ja q) (.inr hs1) hs.le
   simp only [Zm,Jd,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   change -((s-1)*deriv (charL (1:Ja q)) s +
     charL (1:Ja q) s) /
     ((s-1)*charL (1:Ja q) s)=_
   field_simp
   ring
 · simp [Zm,Jd,hχ]
def Zw (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma YW {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith only [hs]
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma U2 {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (_hD:0≤D)
   (_hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖Zw A u s‖≤D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re=-s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu]
     ring_nf
lemma JaI {A:ℝ → ℂ} {u:ℝ} (hu:0≤u) (s:ℂ) :
   Zw A u s=mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:= Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Zw
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma JbB {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (Zw A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤D:= by
   intro t
   by_cases ht:u<t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re<0) hbot (by simp:-s.re-1<(-s).re)
 have he:Zw A u=fun z=>mellin B (-z):= funext (JaI hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma Jac {f:ℕ → ℂ} {q:ℕ} (hq:0<q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,(1:ℝ):= sum_le_sum (fun n _=>hb n)
       _=N:= by simp
       _≤q:= by exact_mod_cast hN.le
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma VS {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:= hz
lemma Jah {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤q+1:= by
 have hr:= Jac (NeZero.pos q)
   (f:= fun n=>χ (n:ZMod q)) (by intro n; simp)
   (VS hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp only [zero_add,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero]
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _≤q+1:= add_le_add hr (χ.norm_le_one _)
def Je (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma Zv (f:ℕ → ℂ) (c:ℂ) :
   Measurable (Je f c):= by
 exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def JC (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*Zw (Je f c) 1 s
lemma YS {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (JC f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (JbB zero_lt_one hD (Zv f c) hb hs))
lemma ZY {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,‖f n‖≤1) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:1<s.re) :
   JC f c s=LSeries f s-c/(s-1):= by
 have hO:(fun n=>∑ k∈Icc 1 n,‖f k‖) =O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))]
   calc
     _≤∑ _k∈Icc 1 n,(1:ℝ):= sum_le_sum (fun n _=>hf n)
     _≤|(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= YW zero_lt_one hD (Zv f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1<t) :
     (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     Je f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [Je]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=-(s-1):= by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [JC,Zw]
 field_simp [hs0]
 ring
lemma Q6 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
   ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma JbZ {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
   {s:ℂ} (hs:0<s.re) :
   ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hs0:s≠0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1)=-s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa only [Set.mem_Icc,cast_one] using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Q6 hf]
   ring
 simp only [cast_one,ofReal_natCast,ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,Q6 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs=>rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma Uy {N:ℝ} (hN:1≤N) (s:ℂ) :
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ)∉Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=1-s:= by ring
   rw [he]
   field_simp
lemma X4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤D) (hb:∀ t,1<t → ‖Je f c t‖≤D)
   {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0<s.re) :
   JC f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     Je f c N*(N:ℂ)^(-s) +
     s*Zw (Je f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= YW zero_lt_one hD (Zv f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp only [Set.mem_Icc,cast_nonneg,and_true,not_le,zero_lt_one]))
 have hiA:IntervalIntegrable (fun t:ℝ=>Je f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,Je f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [Je]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= JbZ hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= Uy hNR s
 simp only [ofReal_natCast] at hc
 dsimp [JC,Zw]
 rw [hab]
 simp only [Je,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma Jbt {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0<ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith only [hε])
 calc
   _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):= by simpa only [one_mul] using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _≤_:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _≤_:= mulRight_le (hsumm.sum_le_tsum _ (fun n _=>rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma QD {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith only [hs])
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith only [hε]:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith only []) hε.le
lemma Qc {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤D)
   (hb:∀ t,1≤t → ‖Je f c t‖≤D)
   (hε:0<ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖JC f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith only [hε1,hs]
 have hhalf:1/2 ≤ s.re:= by linarith only [hε1,hs]
 have htail:= U2 hNP hD (Zv f c)
   (fun t ht=>hb t (hNR.trans ht.le)) hs0
 have hboundary:‖Je f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):= by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖Je f c N*(N:ℂ)^(-s)‖ +
     ‖s*Zw (Je f c) N s‖≤2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     linarith only [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith only [hs]
   calc
     _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):= by linarith only [hD,hNs]
       linarith only [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:= by linarith only [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa only [one_mul] using QD hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith only [hε])
 rw [X4 hf0 hD (fun t ht=>hb t ht.le) hN hs0]
 calc
   _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖Je f c N*(N:ℂ)^(-s)‖ +
       ‖s*Zw (Je f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= by
     calc
       _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s) +
            s*Zw (Je f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= norm_sub_le _ _
       _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s)‖ +
            ‖s*Zw (Je f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _≤_:= by
         have htri:= norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (Je f c N*(N:ℂ)^(-s))
         linarith only [htri]
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (Jbt hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith only [hp,divRight_le hp hε.le]
   _=_:= by ring
lemma Zx {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖JC f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith only [hD,norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith only [hB,this]
 have hcut:= Qc hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; linarith only [hD,hBN,norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith only [hN2]:0 ≤ B)]; ring
def JA (f:ℕ → ℂ) (n:ℕ):ℂ:= if n=0 then 0 else f n
lemma ZW (f:ℕ → ℂ):JA f 0=0:= by simp [JA]
lemma J5 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖JA f n‖≤1:= by
 by_cases hn:n=0 <;> simp [JA,hn,hf]
lemma Wj (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈Icc 1 N,JA f n=∑ n∈Icc 1 N,f n:= by
 apply sum_congr rfl
 intro n hn
 simp [JA,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma Yv (f:ℕ → ℂ) (s:ℂ) :
   LSeries (JA f) s=LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [JA,hn]
lemma ZZ {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (t:ℝ) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) 0 t‖≤q+1:= by
 simpa [Je,Wj] using Jah hχ ⌊t⌋₊
lemma Z8 {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun _=>1)) 1 t‖≤1:= by
 simp only [Je,Wj,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤t by linarith only [ht])
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith only [this]
lemma ZO {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re) :
   JC (JA (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:= by
 let f:= JA (fun n=>χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (JC f 0) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (YS (by positivity:(0:ℝ)≤q+1)
     (fun t _=>ZZ hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0<s.re} :=
   fun s _=>(differentiable_LFunction hχ).analyticAt s
 have he:JC f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   rw [ZY (J5 (fun n=>χ.norm_le_one _))
     (by positivity:(0:ℝ)≤q+1) (fun t _=>ZZ hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [Yv,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma UW {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 rw [ZO hχ (by linarith only [hε1,hs])] at he
 convert he using 1
 congr 3
 ring
lemma Z3 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (JC f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith only [hs,hz,hd]
 have hd:DiffContOnCl ℂ (JC f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (YS hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith only [hε1,this])).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖JC f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     linarith only [hε1,this,norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith only [hD,hnorm]) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
lemma QZ {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤M)
   (hr:0<r) (hz:0≤z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):= by
 have hρ:0≤z/r:= div_nonneg hz hr.le
 have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):= by rw [div_pow]; ring
     _=_:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _=_:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma VE {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤M) (hr:0<r) (hz:1<z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (ha0:1-R≤a 0)
   (ha:∀ n,-R≤a n) (hN:1≤N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤R*z^N:= by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     linarith only [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _=>heach n)
 have hzero:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:= by simp [show 0<N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= QZ hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith only [this]
 have hs:Summable (fun n:ℕ=>a n*z^n):= by
   have hρ:0≤z/r:= by positivity
   have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2≤R/(z-1)+R*(∑ n∈range N,z^n):= by linarith only [hvalue,hsum,ht,hdecomp]
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:= by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith only [hv]
def Jp (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma Qt {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z|<r) :
   HasSum (fun n=>Jp H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Jp]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma VY {H:ℂ → ℂ} {r M:ℝ} (hr:0<r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n:ℕ) :
   |Jp H n|≤M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ)≠0:= by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp only [Complex.norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_inv,RCLike.norm_natCast,one_mul]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _=_:= by field_simp
lemma Xc (R:ℝ) (n:ℕ) :
   Jp (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:= by
 unfold Jp
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:= by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _=_:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma XB {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   Jp (fun s=>F s-G s) n=Jp F n-Jp G n:= by
 unfold Jp
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma WU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ) :
   0 ≤ Jp (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold Jp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma XU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (ha1:1≤a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) :
   1≤(LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma WT {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n,0≤a n) (ha1:1≤a 1)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ Jp H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= XU ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith only [h]
 · intro n
   unfold Jp
   rw [he.iteratedDeriv_eq]
   change -R ≤ Jp (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [XB hL hP,Xc]
   linarith only [WU ha hc n]
lemma JaW {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
   (hz:1<z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤a 0) (ha:∀ n,-R≤a n)
   (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤R:= by
 have hQ0:0<Q:= by linarith only [hQ]
 have hQ1:1≤Q:= by linarith only [hQ]
 have hlogQ:0<realLog Q:= log_posR (by linarith only [hQ])
 have hz0:0<z:= by linarith only [hz]
 have hlogz:0<realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q≤(N:ℝ):= le_ceil _
 have hNhi:(N:ℝ)<60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1≤N:= by
   have:0<(N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤z/(3/2):= by positivity
 have hρ1:z/(3/2)≤5/6:= by linarith only [hz1]
 have hlogρ:realLog (5/6:ℝ)≤-(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
   linarith only [this]
 have hdecay:(z/(3/2))^N≤Q^(-10:ℝ):= by
   calc
     _≤(5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<5/6)]
     _≤Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤N:= cast_nonneg N
       linarith only [hNlo,mulRight_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:= by
   have hden:0<1-z/(3/2):= by linarith only [hρ1]
   have hpow:Q^4*Q^(-10:ℝ)≤Q⁻¹:= by
     calc
       _=Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:= by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _≤A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _=_:= by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith only [hQA])
   apply (div_le_iff₀ hden).mpr
   linarith only [hρ1,hp,hAQ]
 have hres:= VE (by positivity:(0:ℝ)≤A*Q^4)
   (by norm_num:(0:ℝ)<3/2) hz (by linarith only [hρ1]:z<3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤z*Q^ε:= by
   have hlogz':60*realLog z≤ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith only [hzε,this]
   calc
     _=Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       linarith only [h1,h2]
     _=_:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith only [hz,hres,this]
 have hres':(z-1)/2≤R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ)<2*z)).mpr
 linarith only [hres']
def JB:ℂ → ℂ :=
 JC (JA (fun _=>1)) 1
lemma Yn {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ JB s :=
 YS zero_le_one (fun _ ht=>Z8 ht.le) hs
lemma Uf {s:ℂ} (hs:1<s.re) :
   JB s=riemannZeta s-1/(s-1):= by
 rw [JB,ZY (J5 (by simp))
   zero_le_one (fun _ ht=>Z8 ht.le) hs,Yv]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma Uq {s:ℂ} (hs:0<s.re) :
   LFunctionTrivChar₁ 1 s=(s-1)*JB s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0<s.re} :=
   fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*JB s+1) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (Yn hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ=>(s-1)*JB s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   have hz1:z≠1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     Uf hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma VU {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   JB s=riemannZeta s-1/(s-1):= by
 have h:= Uq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1≠0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma Y7 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖JC f c s‖≤‖c‖+‖s‖*D/s.re:= by
 have h:= U2 zero_lt_one hD (Zv f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _≤‖c‖+‖s*Zw (Je f c) 1 s‖:= norm_add_le _ _
   _≤‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _=_:= by ring
lemma Yu {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa only [dist_eq_norm,norm_ofNat,sub_add_cancel] using norm_add_le (s - 2) (2 : ℂ)
 norm_num at hr hn
 constructor <;> linarith only [hd,hr,hn]
lemma Yw {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖JB s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have h:= Y7 zero_le_one (fun _ ht => Z8 ht.le) hp
 change ‖JB s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith only [hre,hnorm])
 linarith only [h,hq]
lemma Yj {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have hb:= Y7 (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => ZZ hχ t) hp
 rw [ZO hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith only [hre,hnorm,cast_nonneg (α:=ℝ) q]
def J3 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 JB s*P s+dslope P 1 s
lemma VF {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}) :
   DifferentiableOn ℂ (J3 P) {s:ℂ | 0<s.re}:= by
 have hs:{s:ℂ | 0<s.re}∈𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ JB {s:ℂ | 0<s.re} :=
   fun s hs=>(Yn hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma Y6 {P:ℂ → ℂ} {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   J3 P s=riemannZeta s*P s-P 1/(s-1):= by
 rw [J3,VU hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma V3 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (J3 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖J3 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (Yu hs).1
   linarith only [this]
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith only [hdist,hz',hs']
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (VF hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖JB s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact Yw hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open ArithmeticFunction
open scoped ComplexOrder
def JF (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma JF.refl (p:ℕ) (f:ArithmeticFunction ℂ):JF p f f:= fun _=>rfl
lemma JF.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:JF p f f') (hg:JF p g g'):JF p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma Q7 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:= by
 simp [hp.ne_zero]
lemma XL {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:= by
 cases k with
 | zero=>simp
 | succ k =>
   have hn:p^(k+1)≠1:= by
     have h:1<p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma Zy {q p:ℕ} (χ:Ja q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma Yh {f g:ArithmeticFunction ℂ}
   (hf:∀ n,0≤f n) (hg:∀ n,0≤g n) (n:ℕ):0≤(f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _=>mul_nonneg (hf x.1) (hg x.2))
def JX {q r:ℕ}
   (χ:Ja q) (ψ:Ja r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma YQ {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   (JX χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma U5 {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   JX χ ψ=JX ψ χ:= by
 unfold JX
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma U4 {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0) :
   JF p (JX χ ψ) ψ.zetaMul:= by
 have hf:JF p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [Zy χ hp,hχ,XL hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,←mul_pow,zero_mul,XL hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,JX,zetaMul] using h
lemma QQ {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1) :
   JF p (JX χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:JF p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [Zy χ hp,hχ,one_pow,Q7 hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,Zy χ hp,hχ,one_pow,one_mul]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma Jak {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1) :
   JF p (JX χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:JF p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [Zy ψ hp,Zy χ hp,hχ,hψ]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,Q7 hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (JF.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma JaM {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤JX χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤JX χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [U4 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [QQ χ ψ hp h1 k]
     exact Yh (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [U5 χ ψ,U4 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [U5 χ ψ,QQ ψ χ hp h1 k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [Jak χ ψ hp hm hm' k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(YQ χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp'=>hp p (prime_of_mem_primeFactors hp') _)
section
lemma Jcc {q:ℕ} {χ:Ja q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma XI {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {x:ℝ} (hx:0<x) :
   (JC f c x).im=0:= by
 have hi:= YW zero_lt_one hD (Zv f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Zw (Je f c) 1 x).im=0:= by
   unfold Zw
   change RCLike.im (∫ t in Ioi (1:ℝ),Je f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (Je f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(Je f c t).im=0:= by simp [Je,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [JC,mul_im,hc,he]
lemma ZH {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←ZO hχ hx]
 apply XI _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _=>ZZ hχ t) hx
 intro n
 simp only [JA]
 split_ifs <;> simp [Jcc hχ2]
lemma ZJ {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma Wf {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma WE {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma UB {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (ZJ χ hs),Wf χ hs,WE hs]
open scoped ComplexOrder in
lemma Vc {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [UB χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma Qd {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (Vc hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using ZH hχ hχ2 (x:=1) zero_lt_one
lemma WW {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(Qd hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using ZH hχ hχ2 (hβ.trans_le hx.1)
end
section
def JO {q r:ℕ} (χ:Ja q)
   (ψ:Ja r):Ja (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma JaJ {q m:ℕ} (χ:Ja q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma Jbd {q r n:ℕ} (χ:Ja q)
   (ψ:Ja r):JO χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [JO,MulChar.mul_apply,JaJ _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma Jbv {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (JO χ ψ)^2=1:= by
 simp [JO,mul_pow,←map_pow,hχ,hψ]
lemma Vd {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   JO χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma YL {q r:ℕ} (χ:Ja q)
   (ψ:Ja r) :
   toArithmeticFunction (JO χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp only [hn,ArithmeticFunction.map_zero]
 · rw [pmul_apply]
   simp only [toArithmeticFunction,Jbd,coe_mk,hn,↓reduceIte]
end
section
open scoped ComplexOrder in
lemma YX {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= J3 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= V3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=J3 P s from rfl,Y6 (by linarith only [hs]) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= WT ha ha1 hac he
 have hz:1<2-β:= by linarith only [hβ1]
 have hz0:0<2-β:= by linarith only [hz]
 have hzr:2-β<(3/2:ℝ):= by linarith only [hβ]
 have hv:(∑' n:ℕ, Jp H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(Qt hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith only [hzr]
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hz,this]
   rw [show (2-(2-β):ℝ)=β by ring]
   change (J3 P β).re≤_
   rw [Y6 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Jp H n|≤(A*Q^4)/(3/2)^n:= by
   apply (VY (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= JaW (ε:=ε) hA hQ hQA hz (by linarith only [hβ]) (by linarith only [hβε]) hn
   (by simpa only [Jp,pow_zero,Nat.factorial_zero,cast_one,inv_one,mul_one,iteratedDeriv_zero,one_mul,tsub_le_iff_right] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma XV {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith only [hβ]
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hβ1,this]
 have hmem:(β:ℂ)∈closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith only [hβ1]:β-2<0)]
   linarith only [hβ]
 have hb:= (re_le_norm (JB β)).trans (Yw hmem)
 rw [VU hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith only [hβ1]:β-1<0)).mpr (by linarith only [hβ])
 linarith only [hb,hd]
end
lemma We {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma Jbl {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (JX χ ψ) s:= by
 rw [JX,←YL]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (We hs) (ZJ χ hs))
     (ZJ ψ hs)) (ZJ (JO χ ψ) hs)
lemma Jbm {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeries (JX χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s):= by
 have hz:= We hs
 have hχ:= ZJ χ hs
 have hψ:= ZJ ψ hs
 have hp:= ZJ (JO χ ψ) hs
 rw [JX,←YL,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,WE hs,
   Wf χ hs,Wf ψ hs,
   Wf (JO χ ψ) hs]
 ring
lemma VI {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith only [hq]
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith only []) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,ZH hχ hχ2 (by linarith only [hβ]),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (XV hβ hβ1).le
     (WW hχ hχ2 (by linarith only [hβ]) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply YX (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs=>Yj hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by linarith only [hpow]) (by linarith only [hβ]) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
   (fun s hs=>UB χ hs) hv
   (by simpa using ZH hχ hχ2 (x:=1) zero_lt_one)
lemma Jbk {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:JO χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= Yj hp hs
 simp only [cast_mul] at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact Yj hχ hs
     · exact Yj hψ hs
   _≤_:= by nlinarith only [mul_nonneg hq0 hr0]
lemma Ub {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:JO ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖:= by
 let P:= fun s=>ψ.LFunction s*χ.LFunction s*(JO ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith only []) (by norm_num)
 have hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs=>Jbk hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using ZH hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using ZH hχ hχ2 (x:=1) zero_lt_one
 have hip:((JO ψ χ).LFunction 1).im=0:= by
   simpa using ZH hp (Jbv hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= YX (P:=P) (a:=JX ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by linarith only [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (JaM hψ2 hχ2)
   (by simp only [(YQ ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>Jbl ψ χ hs))
   (fun s hs=>Jbm ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma X6 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith only [hε1]
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith only [hε]
 by_cases hex:∃ r:ℕ, ∃ ψ:Ja (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith only [hβ1,hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= UW (by linarith only [hβ1,hβε]:0<ε/4)
     (by linarith only [hε1]:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith only [hβ1]) (by linarith only [hβ1])) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith only [hr]
   have hp:JO ψ χ≠1 :=
     Vd hψprim hχprim hχ2 hqr
   have hl:= Ub hχ hχ2 hψ hψ2 hp
     (by linarith only [hβ]) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (JO ψ χ) hp 1 (by simp only [one_re,tsub_le_iff_right,le_add_iff_nonneg_right]; linarith only [hβ1,hβε])
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; linarith only [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(JO ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith only [hβ1,hβε])
         dsimp [D]
         linarith only [hbase]
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_comm,mul_assoc] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith only [hβ₀1]) (by linarith only [hβ₀1]),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply VI hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith only [hε]) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma XR {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c∧∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi=>hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma UV (N:ℕ) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero=>exact ⟨1,zero_lt_one,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= XR
     ((univF:Finset (Ja (N+1))).filter (·≠1))
     (fun χ=>‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma Jcg {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= X6 hε hε1
 obtain ⟨d,hd,hdb⟩:= UV ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith only [hq,this]
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith only []) (by linarith only [hε])
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
section
lemma QC {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,D:= sum_le_sum (fun n _=>hb n)
       _=N*D:= by simp
       _≤q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def Yg {q:ℕ} (χ:Ja q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma W3 {q:ℕ} [NeZero q] (χ:Ja q) :
   ‖Yg χ‖≤1:= by
 rw [Yg,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _≤∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _=>χ.norm_le_one _)
   _=q:= by simp
lemma JbC {q:ℕ} [NeZero q] {χ:Ja q} (hχ:χ≠1) :
   Yg χ=0:= by simp [Yg,VS hχ]
lemma Vy {q:ℕ} [NeZero q] (χ:Ja q)
   {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) (Yg χ) t‖≤2*q+3:= by
 let c:= Yg χ
 have hc:‖c‖≤1:= W3 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith only [hc,χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,Yg]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= QC (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp only [zero_add,sum_sub_distrib,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero,sum_const,card_insert_of_notMem,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_add,cast_one]
   ring
 have ht0:0≤t:= by linarith only [ht]
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith only [this]
 have heq:Je (JA (fun n=>χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [Je,Wj,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:= by
     gcongr
     · simpa only [cast_zero] using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:= by ring
lemma W4 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s=JC (JA (fun n=>χ (n:ZMod q))) (Yg χ) s+
     Yg χ/(s-1):= by
 rw [ZY (J5 (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>Vy χ ht.le) hs,
   sub_add_cancel,Yv,←χ.LFunction_eq_LSeries hs]
lemma Yi {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Z3 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:JC (JA (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith only [hε1,hs]:0<s.re))] with z hz
   exact ZO hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 convert hb using 1
 congr 3
 ring
def ZE {q:ℕ} (χ:Ja q):ℂ → ℂ :=
 JC (JA (fun n=>χ (n:ZMod q))) (Yg χ)
lemma W2 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖ZE χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Yi hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith only [hp₀,hp₁]
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (Yg χ) (2*q+3) (ZW _)
     (J5 (fun n => χ.norm_le_one _)) (W3 χ)
     (by positivity) (fun t ht => Vy χ ht) s (by linarith only [he,hs])
   change ‖ZE χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₁]
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith only [he,hs])
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₀]
lemma YH {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp only [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
     ⟨hz,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
end
lemma Vj {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith only [hD]
 have hE0:0<E:= by linarith only [hE]
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith only [hp']
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith only [han]
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith only [hh,hu]
lemma JR {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith only [hδ]:(0:ℝ)≤1+δ)] at h
 linarith only [hδ1,hu,h,abs_nonneg t]
lemma J0 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖ZE χ s‖+1/‖s-1‖:= by
 rw [W4 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [ZE]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (W3 χ) (norm_nonneg _)
lemma Uz {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):ZE χ s=χ.LFunction s:= by
 rw [ZE,JbC hχ,ZO hχ hs]
lemma Ut {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith only [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= YH (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith only [hdiff',htri,hsi']
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply Vj (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith only [hK,div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa only [ofReal_zero,mul_zero,add_zero] using JR hδ.le hδ1 (t := t) (u := 0) (by simp)
       have hreg:= hr (1:Ja q) (1+δ) (by simp; linarith only [hδ]) hn
       have hp:= J0 (1:Ja q)
         (s:=1+δ) (by simp; linarith only [hδ])
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:Ja q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       linarith only [hKP,hd]
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= YH (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith only [hδ]) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith only [hl,ht]
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= J0 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ])
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa only [ge_iff_le,sub_im,add_im,one_im,ofReal_im,add_zero,mul_im,mul_re,re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,ofReal_re,zero_add,sub_zero,abs_mul,Nat.abs_ofNat] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           linarith only [ht']
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         have hP2:P≤P^2:= by nlinarith only [hP]
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         rw [Uz hχ2 (by rw [hrδ2]; linarith only [hδ])] at hreg
         have hP2:P≤P^2:= by nlinarith only [hP]
         exact hreg.trans (by nlinarith only [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma Q0 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= W2 (by linarith only [hε]:0<ε/16) (by linarith only [hε1]:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= Jcg (by linarith only [hε]:0<ε/8) (by linarith only [hε1]:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith only [hK]
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith only [hε]))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= Ut hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma VT {q:ℕ} [NeZero q] (χ:Ja q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith only [hKP]
 have hb (ψ:Ja q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= J0 ψ (s:=1+δ+I*u) (by simp; linarith only [hδ])
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa only [sub_re,add_re,one_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_sub_cancel_left] using re_le_norm ((1 : ℂ) + δ + I * u - 1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith only [hδ]) (JR hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   linarith only [hKP,hd]
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:Ja q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma V7 {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hdif:= YH (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa only [pow_one] using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (VT χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma QE {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W2 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Q0 (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= V7 hχ hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma Ug {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖JB s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv JB s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Z3 hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s (by linarith only [hε,hs])
 have hb₁:= h₁ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s hs
 change ‖JB s‖ ≤ _ at hb₀
 change ‖deriv JB s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₁,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₀,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Xs {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   deriv riemannZeta s=deriv JB s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z=>JB z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [VU hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (Yn hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma YN {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1≤z.re) (hw:1≤w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
   ⟨⟨hz,hzt⟩,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
lemma W5 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖ZE ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= W2 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Ug hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith only [hK₀]
 have hK₁':0 < K₁:= by linarith only [hK₁]
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith only [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith only [hε,hs])).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [Xs (by linarith only [hs]) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith only [hK₁',hP,hnorm]
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Ql {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖ZE ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith only [hK]
 have hP0:0 < P:= by linarith only [hP]
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply Vj (norm_nonneg _) hKP (by linarith only [hKP])
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using JR hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith only [hδ]) hn
     have hp:= J0 (1:Ja 1)
       (s:=1+δ) (by simp; linarith only [hδ])
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:Ja 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     linarith only [hKP,hd]
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= YN hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith only [hδ]) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith only [hl,hh]
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= J0 (1:Ja 1)
       (s:=1+δ+2*I*t) (by simp; linarith only [hδ])
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith only [hδ]) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith only [ht,hb]
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith only [hKP,hp,hreg,hfrac]
   have hprod:= (1:Ja 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma XW {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ t:ℝ,1≤|t| →
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0 < ε/14) (by linarith only [hε1]:ε/14 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤P:= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= Ql ht hK hP
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0≤|t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0≤|t|+2),div_eq_mul_inv] using hh
lemma U7 {t c K P δ:ℝ} (ht:1≤|t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= YN hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ≤K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _=_:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= VT (1:Ja 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _≤δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma Xr {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= XW (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= U7 ht hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma UG {s:ℂ} (hs:0<s.re) :
   deriv (Jd (1:Ja 1)) s=JB s+(s-1)*deriv JB s:= by
 have he:Jd (1:Ja 1) =ᶠ[𝓝 s] (fun z=>(z-1)*JB z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [Jd,ite_true] using Uq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (Yn hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma Xh {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (Jd (1:Ja 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= Ug (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith only [hs])
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [UG (by linarith only [hε1,hs])]
 have hn:‖s-1‖≤‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _≤‖JB s‖+‖s-1‖*‖deriv JB s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _=_:= by ring
lemma XJ {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= Xr hε hε1
 let F:= Jd (1:Ja 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa only [add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_im,mul_im,one_mul,zero_add,abs_le,Set.mem_Icc,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((WG 1).continuous.continuousAt).inv₀
     (YV 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith only [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,Jd,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith only [ht,hi]
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (YV 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     linarith only [hh]
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith only [ht1]) (by positivity) (by positivity)
     _ = 1/D:= by ring
def JW (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma Va {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r) :
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖≤r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤w.re:= by linarith only [hz,hr,hd,hre]
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp only [add_re,one_re,zero_re] at this
   linarith only [hwre,this]
 have hna:3/4≤‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4≤‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith only [hwre,h]
 have ha:|z.im|≤‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith only [hd,ht,abs_im_le_norm z]
 have hb:|z.im|≤‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith only [hd,ht,hi]
 have ha':|z.im|+2≤4*‖w‖:= by linarith only [hr,hna,ha]
 have hb':|z.im|+2≤4*‖w+1‖:= by linarith only [hr,hnb,hb]
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 linarith only [hp]
lemma JbT {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (JW f) (ball z r) ∧
     ∀ w∈closedBall z r,‖JW f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith only [hl,hMr,hd',ht]
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= Va hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= Va hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     linarith only [hden]
   simp only [JW,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma V8 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (JW f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= JbT hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma Vs {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (JW f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith only [hP]
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= V8 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma VQ {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤P) (hd:0≤d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤w.re∧‖w‖+2≤3*(|t|+2):= by
 have hr:d/P^2≤d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith only [hσ]:0≤σ)] at hnz
 constructor <;> linarith only [hσ,hdη,hr,hdist,hre,hσ2,hd1,hnorm,hnz,abs_nonneg t]
lemma Us (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0<ε:= by dsimp [ε]; positivity
 have hε1:ε≤1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= QE hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Yi (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0<K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:= by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX hε.le
 have hlow:c*1/P≤‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith only [hre])
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:= by
     dsimp [X]
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤K₀*((q+2)*(‖w‖+2))^ε:= h
     _≤K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= Vs n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _=>(differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
open Real
def JE:ℝ → ℂ:= (Set.Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma Z5 {s:ℂ} (hs:0<s.re) :
   HasMellin JE s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith only [hs]:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ=>(Set.Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
     (Set.Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=JE:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [JE,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma Uo {x:ℝ} (hx:0<x):JE x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_self,indicator_of_mem,sub_nonneg,sup_of_le_left,ofReal_sub,ofReal_one]
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_false,not_false_eq_true,indicator_of_notMem,max_eq_right (by linarith only [hx1] : 1 - x ≤ (0 : ℝ)),ofReal_zero]
lemma Ye {x:ℝ} (hx:0<x):ContinuousAt JE x:= by
 have he:JE =ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact Uo hy
 exact ((continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)).continuousAt).congr he.symm
lemma Xf {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith only [hs,h]
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 linarith only [hpi,hp]
lemma ZG {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= Xf (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma XG {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=JE x:= by
 have hσ0:(0:ℝ)<σ:= by linarith only [hσ]
 have hm (t:ℝ):mellin JE (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (Z5 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin JE) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact ZG hσ
 rw [←mellinInv_mellin_eq σ JE hx (Z5 (by simpa using hσ0)).1 hF
   (Ye hx)]
 simp only [mellinInv,hm]
lemma Qx (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= XJ hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Xh hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0 < X:= by linarith only [hX]
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (Jd (1:Ja 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= Vs n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (WG (1:Ja 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma Jay (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW (Jd χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= Us n
 obtain ⟨D₁,hD₁,h₁⟩:= Qx n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith only [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [Jd,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma Yx {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (JW (Jd χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith only [hs,hh]
 exact (WF χ (YV χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open scoped FourierTransform
lemma Ud {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv
lemma Ja9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma Q9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ=>f (z+a*t)) =
     fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero=>ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((Ud (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def ZM (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma Wo:Integrable ZM:= by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma Wb {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t):Integrable g:= by
 exact (Wo.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma UP {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t) :
   ∫ t,‖g t‖≤M*(∫ t,ZM t):= by
 rw [←integral_const_mul]
 exact integral_mono (Wb hg hb).norm
   (Wo.const_mul M) hb
lemma JbA {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:= by linarith only [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 linarith only [hn',mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
lemma JaF (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma Jad {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp only [mellinInv,one_div,mul_inv_rev,neg_add_rev,hn,LSeries.term_zero,zero_div,smul_eq_mul,mul_zero,integral_zero,smul_zero,↓reduceIte]
 rw [if_neg hn]
 have hi:= XG hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma YD {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma V1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [YD hy]
   exact (ZG hσ).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [YD hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma Q1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= V1 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Jad hσ hy a n
def YR (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma Jat {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*(1/x)))=YR a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),JE,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Set.Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h=>hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,JE,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),mul_zero]
lemma JaV {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=YR a x:= by
 rw [Q1 hσ (one_div_pos.mpr hx) a ha,Jat hx]
def Zs (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*JE y-JE y)
lemma Wc {s:ℂ} (hs:1<s.re) :
   HasMellin Zs s (1/((s-1)*s*(s+1))):= by
 have h₀:= Z5 (s:=s) (by linarith only [hs])
 have h₁:= Z5 (s:=s+(-1)) (by simp; linarith only [hs])
 have hshift:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ)•JE t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul JE s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*JE t-JE t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma V6 {y:ℝ} (hy:0<y) :
   ContinuousAt Zs y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Ye hy)
 apply ContinuousAt.mul _ (Ye hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma YE {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
   · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((ZG hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:= by simpa only [tsub_le_iff_right,sub_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,one_re] using re_le_norm ((σ : ℂ) + t * I - 1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith only [hσ]) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):= one_div_le_one_div_of_le (by linarith only [hσ]) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma JaC {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=Zs y:= by
 have hm (t:ℝ):mellin Zs (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (Wc (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin Zs) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact YE hσ
 rw [←mellinInv_mellin_eq σ Zs hy
   (Wc (by simpa using hσ)).1 hf (V6 hy)]
 simp only [mellinInv,hm]
lemma JaD {x:ℝ} (hx:1≤x) :
   Zs (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith only [hx]
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [Zs,Uo hy,max_eq_left (by linarith only [hy1]:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma Vr {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma Wt {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (Vr hy hf) (Vr hy hg),mul_add]
def Zb {q:ℕ} [NeZero q] (χ:Ja q)
   (σ t:ℝ):ℂ:= JW (Jd χ) (σ+2*π*t*I)
lemma Y9 {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (Zb χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 convert Ja9 h using 1
 ext t
 dsimp [Zb]
 congr 1
 ring
lemma Vt {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (Zb χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (JW (Jd χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 have he:Zb χ σ=(fun t:ℝ => JW (Jd χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [Zb]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (Q9 h n) t
lemma WP (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (Zb χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*ZM t:= by
 obtain ⟨D,hD,hb⟩:= Jay n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [Vt χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ZM t:= by
   dsimp [ZM]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith only [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*ZM t):= by gcongr
   _=_:= by ring
lemma YM {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (Zb χ σ)):= by
 obtain ⟨D,hD,hb⟩:= WP n
 exact Wb
   ((Y9 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma QG (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (JW (Jd χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= WP n
 let J:ℝ:= ∫ t,ZM t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hi:= YM χ hp hσ hσ2
 have hg:= Y9 χ hσ
 have hb':(∫ t,‖iteratedDeriv n (Zb χ σ) t‖)≤D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   UP (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= JbA hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Zb χ σ) (realLog x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J≤|J|+1:= by linarith only [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _=_:= by ring
def J4 {q:ℕ} (χ:Ja q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def Zk {q:ℕ} (χ:Ja q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma QO {q:ℕ} (χ:Ja q):‖Zk χ‖≤1:= by
 unfold Zk
 split_ifs <;> norm_num
lemma Jbw {q:ℕ} (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (J4 χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma Jav {q:ℕ} [NeZero q] (χ:Ja q) (n:ℕ) :
   ‖J4 χ n‖≤realLog n:= by
 rw [J4,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma Jau {q:ℕ} [NeZero q] (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeries (J4 χ) s/(s*(s+1))=
     JW (Jd χ) s+Zk χ*(1/((s-1)*s*(s+1))):= by
 have he:= V5 χ hs
 change Zm χ s=LSeries (J4 χ) s-_ at he
 have hlog:JW (Jd χ) s=Zm χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 rw [hlog,he,Zk]
 split_ifs <;> field_simp <;> ring
lemma Uu {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (JW (Jd χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (YM χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>Zb χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ=>JW (Jd χ) (σ+t*I)):= by
   ext t
   dsimp [Zb]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma X8 {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (JW (Jd χ)) (1/x)=
     YR (J4 χ) x-Zk χ*Zs (1/x):= by
 have he:YR (J4 χ) x=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*Zs (1/x):= by
   rw [←JaV hσ.le hx _ (Jbw χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s=>JW (Jd χ) s+
         Zk χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Jau χ (by simpa using hσ)]
     _=mellinInv σ (JW (Jd χ)) (1/x)+
         mellinInv σ (fun s=>Zk χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       Wt (one_div_pos.mpr hx)
         (Uu χ hp hσ.le hσ2) ((YE hσ).const_mul _)
     _=_:= by rw [JaF,JaC hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma Xi (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖YR (J4 χ) x-Zk χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= QG n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= X8 χ hp hσ hσ2 (by linarith only [hx]:0<x)
 rw [JaD hx.le] at he
 have he':YR (J4 χ) x-Zk χ*(x:ℂ)/2=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith only [hx]
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith only [hx])
   constructor <;> linarith only [ht0,ht1]
 exact (mul_le_mul (QO χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
def ZF (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma Xu {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   ZF a (x+h)-ZF a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊∪IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold ZF
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma Xt {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ)∧x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith only [hn',lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hx,hh])).mp h₂
   constructor <;> linarith only [hup,hlo]
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith only [hh,hx]:0≤x+h)
   linarith only [hlo,hup]
 calc
   _≤∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _≤∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul]
   _≤_:= mulRight_le hc (mul_nonneg hh hL)
lemma Ja0 {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖ZF a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖ZF a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= ZF a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= Xu (x:=x) hh.le a
   change ZF a (x+h)-ZF a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _=‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= Xt hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
lemma UC (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   ZF a x=(x:ℂ)*YR a x:= by
 unfold ZF YR
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma X3 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith only [hx]
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma XK (a:ℝ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤realLog x →
       ‖ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= Xi ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith only [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith only [this]
 have he:ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2=
     (x:ℂ)*(YR (J4 χ) x-Zk χ*(x:ℂ)/2):= by
   rw [UC _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [X3 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr
open scoped Classical in
lemma Qy (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= XK (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith only [hx]
 have hx1:1<x:= by linarith only [hx]
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith only [hA]
 have ha:0<a:= by dsimp [a]; linarith only [hA,hB]
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith only [hA])).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith only [hh1]
 have hy:1<x+h:= by linarith only [hhx,hh1]
 have hy2:x+h≤2*x:= by linarith only [hhx]
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _≤realLog (x^2):= log_le_log (by linarith only [hy]) (by nlinarith only [hx,hy2])
     _=_:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith only []
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith only [hq,hqpow,hLB]
 let E (y:ℝ):= ‖ZF (J4 χ) y-Zk χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _≤D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _≤D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖J4 χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hy]:0≤x+h)).mp (memIocF.mp hn).2
   exact (Jav χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:Jh x χ=
     (∑ n∈IocF 0 ⌊x⌋₊,J4 χ n)-Zk χ*(x:ℂ):= by
   classical
   simp only [Jh,Zf,J4,Zk]
   split_ifs <;> simp
 rw [heq]
 have hu:= Ja0 hx0.le hh0 (show 0≤2*L by positivity)
   (J4 χ) (Zk χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2 at hu
 have hδ:‖Zk χ‖*h/2≤h:= by
   have:= mulRight_le (QO χ) hh0.le
   linarith only [hyx,this]
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith only [hh1,hLy1,hLy2]
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith only [hEx,hEy]
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _=15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _=L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:= mulRight_le hpower (by positivity)
       linarith only [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith only [])) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _=4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith only [])) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2:= hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:= by ring
lemma Jb2:Jaq:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= Qy A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤x∧1≤realLog x∧(realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     YO (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith only [this],?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov:Wr :=
 Wy Jb2
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma Jcn {x:ℝ} (hx:2≤x) {q c:ℕ} (hc:c<q)
   (hcop:c.Coprime q) :
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c),realLog p) -
       x/q.totient|≤(Jr x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n=>n%q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c)
 have hP:s.filter Nat.Prime=P:= by
   ext n
   simp only [s,P,mem_filter,mem_Ioc,mem_range]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈s.filter Nat.Prime,mangoldt n =
     ∑ p∈P,realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈s.filter (fun n=>¬ n.Prime),mangoldt n
 have hD:D≤2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith only [hx]))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _=>vonMangoldt_nonneg)
 have hD0:0≤D:= sum_nonneg fun n _=>vonMangoldt_nonneg
 have hsplit:(∑ p∈P,realLog p)+D =
     Zd mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|Zd mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (Jr x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r=>if Nat.Coprime r q then
     NNReal.mk |Zd mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,Jr] using NNReal.coe_le_coe.mpr h
 change |(∑ p∈P,realLog p)-x/q.totient|≤_
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end PrimeCluster
namespace PrimeCluster
lemma Jb9 {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q∈Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith only [hX]
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith only [hX])
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:= by linarith only [hx]
 have lx:0<log x:= log_pos (by linarith only [hx])
 have lp:= rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)).card≤⌊X⌋₊+1 :=
   (card_filter_le _ _).trans (by simpa only [card_range,add_le_add_iff_right] using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
       log p-x/(totient q:ℝ)|≤T:= by
   let S:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)
   have su:(∑ p∈S,log p)≤((⌊X⌋₊:ℝ)+1)*X:= by
     calc _≤∑ p∈S,X:= by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:= mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _≤_:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p∈S,log p:= sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p∈S,log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [abs_le]
   constructor <;> linarith only [hxX,sl,dv,xp,su,div_nonneg xp.le (by positivity:(0:ℝ)≤totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
     (fun p=>p.Prime∧p%q=a q%q),log p-x/(totient q:ℝ)|)≤K*T:= by
   calc _≤∑ _q∈Icc 1 Q,T:= sum_le_sum each
        _≤_:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _≤K*T*(log X)^A:= mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _≤_:= le_mul_of_one_le_right (by positivity) (by linarith only [hx])
end PrimeCluster
namespace PrimeCluster
lemma primeBV (hbv:Wr) :
   ∀ A:ℝ,0<A → ∃ B C:ℝ,∀ x:ℝ,2≤x → ∀ a:ℕ → ℕ,
     (∀ q,(a q).Coprime q) →
     (∑ q∈Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/q.totient|)≤C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3≤T:= le_max_right _ _
 obtain ⟨D,hD,small⟩:= Jb9 hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have hx0:0<x:= by linarith only [hx]
 have hl:0<log x:= log_pos (by linarith only [hx])
 by_cases hxT:x≤T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X≤T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1≤T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1≤log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ)≤√x/log x^B:= floor_le (by positivity)
 have hB:log x^b≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1)≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q≤⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow,rpow_neg hl.le,← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:= h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr=>rw [rpow_neg hl.le,← div_eq_mul_inv]
 have hmain:(∑ q∈Icc 1 Q,(Jr x q:ℝ))≤M*x/log x^A:= by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _=>NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x)≤√x:= by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl,rpow_one] at hBA
   exact (mulLeft_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:= by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   linarith only [mulRight_le hQ' (sqrt_nonneg x),sq_sqrt hx0.le]
 calc
   _≤∑ q∈Icc 1 Q,((Jr x q:ℝ)+2*√x*log x):= by
     apply sum_le_sum
     intro q hq
     exact Jcn hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _=(∑ q∈Icc 1 Q,(Jr x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _≤M*x/log x^A+2*x/log x^A:= add_le_add hmain hprimepow
   _≤_:= by rw [← add_div,← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster
end

/- Analytic prerequisites from the merged proof `Erdos946.erdos_946.variants.heathbrown_lower_bound.R1.H1`. -/
section
theorem Filter.EventuallyEq.iff_eventually {α:Type _} {β:Type _} {l:Filter α} {f g:α→β}:f=ᶠ[l] g ↔ ∀ᶠ (x:α) in l,f x=g x:=by rfl
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one:(fun x↦1/log x)=o[atTop] (fun _↦(1:ℝ)):=by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open MeasureTheory Set Filter Topology
private lemma integrableOn_log_mul_exp_neg:
    IntegrableOn (fun v:ℝ=> Real.log v*Real.exp (-v)) (Ioi 0):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union]
  constructor
  ·
    have hlog:IntegrableOn (fun v:ℝ=> Real.log v) (Ioc 0 1) volume:=by
      have:=(intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have h1:|Real.exp (-v)|=Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      have h2:Real.exp (-v)≤1:=Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v),Real.exp_pos (-v)]
  ·
    have hexp:IntegrableOn (fun v:ℝ=> (2:ℝ)*Real.exp ((-1/2)*v)) (Ioi 1) volume:=by
      exact (integrableOn_exp_mul_Ioi (by norm_num:(-1/2:ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1:(1:ℝ)≤v:=le_of_lt hv
      have hvpos:(0:ℝ) < v:=by linarith
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hlogabs:|Real.log v|=Real.log v:=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs:|Real.exp (-v)|=Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      rw [hlogabs,hexpabs]
      have hlogv:Real.log v≤v:=(Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp:v≤2*Real.exp (v/2):=by
        have:=Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep:Real.log v*Real.exp (-v)≤2*Real.exp (v/2)*Real.exp (-v):=by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq:2*Real.exp (v/2)*Real.exp (-v)=2*Real.exp ((-1/2)*v):=by
        rw [mul_assoc,← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma:
    ∫ t in Ioi (0:ℝ),Real.log t*Real.exp (-t)=deriv Real.Gamma 1:=by
  set I:ℝ:=∫ t in Ioi (0:ℝ),Real.log t*Real.exp (-t) with hI
  have h1:=Complex.hasDerivAt_GammaIntegral (s:=(1:ℂ)) (by norm_num)
  have hval:(∫ t:ℝ in Ioi 0,(↑t:ℂ) ^ ((1:ℂ) - 1)*(↑(Real.log t)*↑(Real.exp (-t))))
      =(I:ℂ):=by
    have key:∀ t:ℝ,(↑t:ℂ) ^ ((1:ℂ) - 1)*(↑(Real.log t)*↑(Real.exp (-t)))
        =((Real.log t*Real.exp (-t):ℝ):ℂ):=by
      intro t
      rw [sub_self,Complex.cpow_zero,one_mul,Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal,hI]
  rw [hval] at h1
  have h2:HasDerivAt Complex.Gamma (I:ℂ) 1:=by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3:=h2.real_of_complex
  have h4:HasDerivAt Real.Gamma I 1:=by
    have hcongr:(fun x:ℝ=> (Complex.Gamma ↑x).re)=Real.Gamma:=by
      funext x
      rw [Complex.Gamma_ofReal,Complex.ofReal_re]
    rw [hcongr,Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem mul_integ_log_log_eq_aux (s:ℝ) (hs:1 < s):
    (s - 1)*∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x ^ (-s)=
      - Real.log (s - 1)+deriv Real.Gamma 1:=by
  have hs0:0 < s - 1:=by linarith
  set f:ℝ→ℝ:=fun x=> (s - 1)*Real.log x with hf_def
  set f':ℝ→ℝ:=fun x=> (s - 1)/x with hf'_def
  set g:ℝ→ℝ:=fun u=> (Real.log u - Real.log (s - 1))*Real.exp (-u) with hg_def
  have hf1:f 1=0:=by simp [hf_def]
  have hf_cont:ContinuousOn f (Ici 1):=by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    linarith
  have hft:Tendsto f atTop atTop:=by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff':∀ x∈Ioi (1:ℝ),HasDerivWithinAt f (f' x) (Ioi x) x:=by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne:x≠0:=by linarith
    have:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2:HasDerivAt f ((s - 1)*x⁻¹) x:=this
    have:(s - 1)*x⁻¹=f' x:=by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono:StrictMonoOn f (Ici 1):=by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi:f '' Ioi 1=Ioi 0:=by
    ext y
    simp only [Set.mem_image,mem_Ioi]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0 < Real.log x:=Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y/(s - 1)),?_,?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici:f '' Ici 1=Ici 0:=by
    ext y
    simp only [Set.mem_image,mem_Ici]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0≤Real.log x:=Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y/(s - 1)),?_,?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont:ContinuousOn g (f '' Ioi 1):=by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1:IntegrableOn g (f '' Ici 1):=by
    rw [himg_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
    have e1:IntegrableOn (fun u=> Real.log u*Real.exp (-u)) (Ioi 0):=
      integrableOn_log_mul_exp_neg
    have e2:IntegrableOn (fun u=> Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have:g=fun u=> Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2:IntegrableOn (fun x=> (g ∘ f) x*f' x) (Ici 1):=by
    have hff'_Ici:∀ x∈Ici (1:ℝ),HasDerivWithinAt f (f' x) (Ici 1) x:=by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne:x≠0:=by linarith
      have hd:HasDerivAt f ((s - 1)*x⁻¹) x:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq:(s - 1)*x⁻¹=f' x:=by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj:InjOn f (Ici 1):=hmono.injOn
    have hiff:=integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s:=Ici (1:ℝ)) (f:=f) (f':=f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos:(0:ℝ) < x:=by linarith
    have hf'pos:0 < f' x:=by rw [hf'_def]; positivity
    simp only [smul_eq_mul,Function.comp,abs_of_pos hf'pos]
    ring
  have hcov:=integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs:∫ u in Ioi (0:ℝ),g u=deriv Real.Gamma 1 - Real.log (s - 1):=by
    have e1:IntegrableOn (fun u=> Real.log u*Real.exp (-u)) (Ioi 0):=
      integrableOn_log_mul_exp_neg
    have e2:IntegrableOn (fun u=> Real.log (s - 1)*Real.exp (-u)) (Ioi 0):=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit:(fun u=> g u)
        =fun u=> Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ),g u)
        =∫ u in Ioi (0:ℝ),(Real.log u*Real.exp (-u) - Real.log (s - 1)*Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2,integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  have hlhs:∫ x in Ioi (1:ℝ),(g ∘ f) x*f' x
      =(s - 1)*∫ x in Ioi (1:ℝ),Real.log (Real.log x)*x ^ (-s):=by
    have hpt:∀ x∈Ioi (1:ℝ),(g ∘ f) x*f' x
        =(s - 1)*(Real.log (Real.log x)*x ^ (-s)):=by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos:(0:ℝ) < x:=by linarith
      have hlogpos:0 < Real.log x:=Real.log_pos hx
      have hlogne:Real.log x≠0:=ne_of_gt hlogpos
      have hs1ne:s - 1≠0:=ne_of_gt hs0
      simp only [Function.comp,hf_def,hg_def,hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp:Real.exp (-((s - 1)*Real.log x))=x ^ (-(s - 1)):=by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1:x ^ (-(s - 1))*((s - 1)/x)=(s - 1)*x ^ (-s):=by
        rw [div_eq_mul_inv,← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1))*((s - 1)*x ^ (-1:ℝ))
            =(s - 1)*(x ^ (-(s - 1))*x ^ (-1:ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1)+Real.log (Real.log x) - Real.log (s - 1))
          =Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x)*hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,integral_const_mul]
  rw [hlhs,hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f:ℕ→ℝ} {x:ℕ} (hx:1≤x) (hf:f 1=0):
    ∑ n∈Ioc 1 x,f n=∑ n∈Ioc 0 x,f n:=by
  rw [(by rfl:Ioc 0 x=Icc 1 x),← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x:ℝ} (hx:1≤x):
    ∑ n∈Ioc 0 ⌊ x ⌋₊,log n≤x*log x:=by
  calc
  _≤∑ n∈Ioc 0 ⌊ x ⌋₊,log x:=by
    refine sum_le_sum fun n hn↦?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _=⌊x⌋₊*log x:=by simp
  _≤_:=by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b:ℝ} (ha:1≤a) (hab:a≤b):
    ∫ t in a..b,log t≤log b*(b - a):=by
  apply le_of_abs_le
  have:∀ t∈Set.uIoc a b,‖log t‖≤log b:=by
    intro t ht
    rw [Set.uIoc_of_le hab,Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x:ℝ} (hx:1≤x):
    ∑ n∈Ioc 0 ⌊ x ⌋₊,log n≥x*log x - 2*x:=by
  have one_le_floor:1≤⌊x⌋₊:=by simpa
  calc
  _=∑ n∈Icc 1 ⌊ x ⌋₊,log n:=by rfl
  _=∑ n∈Ico (1+1) (⌊ x ⌋₊+1),log n:=by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _=∑ n∈Ico 1 ⌊ x ⌋₊,log ((n+1:ℕ)):=by
    rw [← Finset.sum_Ico_add']
  _≥∫ t in 1..⌊x⌋₊,log t:=by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy↦(by simp_all; linarith))
  _=(∫ t in 1..x,log t) - ∫ t in ⌊x⌋₊..x,log t:=by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _≥(∫ t in 1..x,log t) - log x:=by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _≥x*log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _≥_:=by linarith [log_le_self (by linarith:0≤x)]
theorem sum_log_eq_sum_mangoldt {x:ℝ}:
    ∑ n∈Ioc 0 ⌊x⌋₊,log n=∑ d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
  have:∀ n:ℕ,log n=(Λ*zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum,← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x:ℝ):ℝ:=∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x
theorem sum_mangoldt_div_eq (x:ℝ):∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/d=log x+E₁Λ x:=by
    grind
theorem E₁Λ.ge {x:ℝ} (hx:1≤x):
    E₁Λ x≥-2:=by
  unfold E₁Λ
  suffices x*∑ d∈Ioc 0 ⌊x⌋₊,Λ d/d≥x*(log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _=∑ d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _≥∑ d∈Ioc 0 ⌊x⌋₊,Λ d*⌊x/d⌋₊:=by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _≥x*log x - 2*x:=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _=_:=by ring
theorem E₁Λ.le {x:ℝ} (hx:1≤x):
    E₁Λ x≤log 4+4:=by
  unfold E₁Λ
  suffices x*∑ d∈Ioc 0 ⌊x⌋₊,Λ d/d≤x*(log x+log 4+4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _=∑ d∈Ioc 0 ⌊x⌋₊,Λ d*(x/d):=by
    rw [Finset.mul_sum]
    ring_nf
  _≤∑ d∈Ioc 0 ⌊x⌋₊,Λ d*(⌊x/d⌋₊+1):=by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _=(∑ d∈Ioc 0 ⌊x⌋₊,log d)+∑ d∈Ioc 0 ⌊x⌋₊,Λ d:=by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,sum_log_eq_sum_mangoldt]
  _≤x*log x+(log 4+4)*x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _=_:=by ring
theorem sum_mangoldt_div_eq_log {x:ℝ} (hx:1≤x):
    |∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/d - log x|≤log 4+4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]
theorem E₁Λ.bounded':∃ c > 0,∀ x≥1,|E₁Λ x|≤c:=by
  exact ⟨log 4+4,(by positivity),fun x hx↦sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded:E₁Λ=O[atTop] (fun _↦(1:ℝ)):=by
  simp only [isBigO_iff,norm_eq_abs,norm_one,mul_one,
    eventually_atTop]
  exact ⟨log 4+4,1,fun _ hx↦sum_mangoldt_div_eq_log hx⟩
noncomputable abbrev E₁p (x:ℝ):ℝ:=∑ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x
theorem sum_log_prime_div_eq (x:ℝ):∑ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p=log x+E₁p x:=by
    grind
theorem E₁p.le_E₁Λ (x:ℝ):
    E₁p x≤E₁Λ x:=by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have:0≤Λ p:=vonMangoldt_nonneg
    positivity
theorem E₁p.le {x:ℝ} (hx:1≤x):
    E₁p x≤log 4+4:=by
    linarith [E₁Λ.le hx,E₁p.le_E₁Λ x]
noncomputable abbrev E₁:ℝ:=∑' p:ℕ,if p.Prime then (log p)/(p*(p-1)) else 0
lemma E₁.summand_nonneg (p:ℕ):0≤ if p.Prime then (log p)/(p*(p-1)) else 0:=by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1≤(p:ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable:Summable (fun p:ℕ↦if p.Prime then (log p)/(p*(p-1)) else 0):=by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num:1 < (3:ℝ)/2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n↦?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ)/2)]
    · have denom:(n:ℝ)*((n:ℝ) - 1)≥n ^ 2/2:=by
        rw [sq,mul_div_assoc]
        gcongr
        suffices (n:ℝ)≥2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc,← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1≤(n:ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq:
    AntitoneOn (fun t↦log (t+2)/(t+2) ^ 2) (Set.Ici 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht↦ContinuousAt.continuousWithinAt ?_
    simp at ht
    have:(t+2)≠0:=by simp; linarith
    fun_prop (disch:=grind)
  · refine fun t ht↦DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have:(t+2) ^ 2≠0:=by simp; grind
    fun_prop (disch:=grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch:=grind)) (by fun_prop) (by simp; grind),deriv_comp_add_const,deriv_log]
    simp
    field_simp
    simp only [mul_zero,tsub_le_iff_right,zero_add]
    rw [← log_rpow (by linarith),← log_exp 1,rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg:
    ∀ t∈Set.Ioi 0,0≤log (t+2)/(t+2) ^ 2:=by
  exact fun t ht↦div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv:
    ∀ x∈Set.Ici 0,HasDerivAt (fun t↦(-log (t+2) - 1)/(t+2)) (log (x+2)/(x+2) ^ 2) x:=by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f:=(fun t↦(-log t - 1)/t)) t 2
  convert! HasDerivAt.fun_div (c':=-1/(t+2)) (d':=(1:ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith:t+2≠0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq:
    Tendsto (fun t↦(-log (t+2) - 1)/(t+2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ)↦t+2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t↦(-log t - 1)/t)) _ this
  convert! Tendsto.sub (f:=(fun t↦-log t/t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma integrableOn_log_div_sq:
    MeasureTheory.IntegrableOn (fun t↦log (t+2)/(t+2) ^ 2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq:
    ∫ t in Set.Ioi 0,log (t+2)/(t+2) ^ 2=(log 2+1)/2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq:
    Summable (fun (n:ℕ)↦log (n+3)/(n+3) ^ 2):=by
  let g:ℝ→ℝ:=(fun n↦log (n+2)/(n+2) ^ 2)
  suffices Summable (fun (n:ℕ)↦g n) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le:
    ∑' (n:ℕ),log (n+3)/(n+3) ^2≤(log 2+1)/2:=by
  let g:ℝ→ℝ:=(fun n↦log (n+2)/(n+2) ^ 2)
  calc
  _=∑' (n:ℕ),g (n+1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _≤∫ x in Set.Ioi 0,g x:=by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _=_:=by
    exact integral_log_div_sq
theorem E₁.le:E₁≤(5*log 2+3)/4:=by
  unfold E₁
  calc
  _=log 2/2+∑' (n:ℕ),if (n+3).Prime then log (n+3)/((n+3)*(n+2)) else 0:=by
    rw [← E₁.summable.sum_add_tsum_nat_add 3,(by rfl:range 3={0,1,2})]
    simp [Nat.prime_two]
    ring_nf
  _≤log 2/2+∑' (n:ℕ),(3/2)*(log (n+3)/(n+3) ^ 2):=by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n+2:ℝ)≥2*(n+3)/3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _=log 2/2+(3/2)*∑' (n:ℕ),log (n+3)/(n+3) ^ 2:=by
    rw [tsum_mul_left]
  _≤_:=by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁Λ.le_E₁p_add_E₁ {x:ℝ} (hx:1≤x):
    E₁Λ x≤E₁p x+E₁:=by
  unfold E₁Λ E₁p
  suffices ∑ d∈Ioc 0 ⌊x⌋₊,Λ d/d≤∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/p+E₁ by linarith
  simp_rw [vonMangoldt_apply,ite_div,zero_div,← sum_filter,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _=∑ k∈Icc 1 ⌊log x/log 2⌋₊,∑ p∈Ioc 0 ⌊x ^ (1/(k:ℝ))⌋₊ with Nat.Prime p,log p/(p ^ k:ℕ):=by
    refine sum_congr rfl fun k hk↦sum_congr rfl fun p hp↦?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _≤∑ k∈Icc 1 ⌊log x/log 2⌋₊,∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p ^ k:ℕ):=by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _≤∑ k∈Icc 1 (max 1 ⌊log x/log 2⌋₊),∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p ^ k:ℕ):=by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _↦sum_nonneg fun _ _↦(by positivity)
  _=∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,(log p/p)+∑ k∈Ioc 1 (max 1 ⌊log x/log 2⌋₊),∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p ^ k:ℕ):=by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _≤_:=by
    gcongr
    rw [sum_comm]
    conv=> lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div,Nat.cast_pow,← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _≤∑ p∈Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p/(p*(p - 1)):=by
      gcongr with p hp
      simp only [mem_filter,mem_Ioc] at hp
      conv=> rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl:Ioc 1 (max 1 ⌊log x/log 2⌋₊)=Ico 2 (max 1 ⌊log x/log 2⌋₊+1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have:(p:ℝ)≠0:=by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _≤_:=by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp↦E₁.summand_nonneg p
theorem E₁p.ge {x:ℝ} (hx:1≤x):
    E₁p x≥-2 - E₁:=by
    linarith [E₁Λ.le_E₁p_add_E₁ hx,E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x:ℝ} (hx:1≤x):
    |∑ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p)/p - log x|≤log 4+4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx,?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4=2*log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]
theorem E₁p.bounded:∃ c > 0,∀ x≥1,|E₁p x|≤c:=by
  exact ⟨log 4+4,(by positivity),fun _ hx↦sum_log_prime_div_eq_log  hx⟩
noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t/(t*log t^2))+1 - log (log 2)
noncomputable abbrev E₂Λ (x:ℝ):ℝ:=∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f:ℕ→ℝ} {x:ℕ} (hx:1≤x) (hf1:f 1=0) (hf0:f 0=0):
    ∑ n∈Ioc 1 x,f n=∑ n∈Icc 0 x,f n:=by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1,← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x:ℝ} (hx:2≤x) (f:ℕ→ℝ):
    ∑ n∈Ioc 1 ⌊ x ⌋₊,f n/log n=
      (∑ n∈Ioc 1 ⌊ x ⌋₊,f n)/log x+∫ t in 2..x,(∑ n∈Ioc 1 ⌊ t ⌋₊,f n)/(t*log t^2):=by
  let g:ℕ→ℝ:=(fun n↦if n < 2 then 0 else f n)
  trans ∑ n∈Icc 0 ⌊ x ⌋₊,(log n)⁻¹*g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn↦?_
    have:¬(n≤1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n↦(log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn↦?_
      simp only [mem_Ioc] at hn
      have:¬(n≤1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht↦?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn↦?_
      simp only [mem_Ioc] at hn
      have:¬(n≤1):=by linarith
      simp [g,this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have:log t≠0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht↦ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv=> arg 1; ext x; rw [deriv_inv_log]
    have:log t ^2≠0:=by simp; grind
    fun_prop (disch:=grind)
private theorem integrable_const_div_mul_log_sq {x:ℝ} (c:ℝ) (hx:2≤x):
    MeasureTheory.IntegrableOn (fun x↦c/(x*log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  conv=> arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have:log t≠0:=by simp; grind
    have:DifferentiableAt ℝ (fun t↦-(log t)⁻¹) t:=by
      fun_prop (disch:=grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem integrable_E₁Λ_div_mul_log_sq {x:ℝ} (hx:2≤x):
    MeasureTheory.IntegrableOn (fun x↦E₁Λ x/(x*log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem integrable_E₁p_div_mul_log_sq {x:ℝ} (hx:2≤x):
    MeasureTheory.IntegrableOn (fun x↦E₁p x/(x*log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x:ℝ} (hx:1 < x):
    deriv (fun t↦log (log t)) x=1/(x*log x):=by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind),deriv_log]
  field
lemma integral_one_div_mul_log {x:ℝ} (hx:2≤x):
    ∫ t in 2..x,1/(t*log t)=log (log x) - log (log 2):=by
  rw [← intervalIntegral.integral_deriv_eq_sub (f:=fun t↦log (log t))]
  · refine intervalIntegral.integral_congr fun t ht↦?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:log t≠0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f:=(fun t↦1/(t*log t)))
    · refine fun t ht↦ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:log t≠0:=by simp; grind
      fun_prop (disch:=grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x:ℝ} (hx:2≤x):
    IntervalIntegrable (fun t↦1/(t*log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht↦ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t≠0:=by simp; grind
  fun_prop (disch:=grind)
theorem E₂Λ.eq {x:ℝ} (hx:2≤x):
    E₂Λ x=E₁Λ x/log x - ∫ t in Set.Ioi x,E₁Λ t/(t*log t^2):=by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv=> lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n/(n*log n)=(Λ n/n)/log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
  have:∫ t in 2..x,(∑ n∈Ioc 1 ⌊t⌋₊,Λ n/n)/(t*log t ^ 2)=∫ t in 2..x,(1/(t*log t)+E₁Λ t/(t*log t ^ 2)):=by
    refine intervalIntegral.integral_congr fun t ht↦?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _=E₁Λ x/log x+(∫ (x:ℝ) in 2..x,E₁Λ x/(x*log x ^ 2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t/(t*log t ^ 2))):=by ring
    _=_:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x:=2) (by rfl)|>.mono (by grind) (by rfl)
private theorem integ_div_mul_log_sq {x:ℝ} (c:ℝ) (hx:2≤x):
    ∫ t in Set.Ioi x,c/(t*log t^2)=c/log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x↦- c/log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x:ℝ} (hx:2≤x):
    |E₂Λ x|≤(log 4+6)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂Λ.eq hx,abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have:∫ t in Set.Ioi x,E₁Λ t/(t*log t^2)≥- 2/log x:=calc
        _≥∫ t in Set.Ioi x,(-2)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _=_:=integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have:∫ t in Set.Ioi x,E₁Λ t/(t*log t^2)≤(log 4+4)/log x:=calc
        _≤∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _=_:=integ_div_mul_log_sq (log 4+4) hx
    grw [this]
    grind
theorem E₂Λ.bound:E₂Λ=O[atTop] (fun x↦1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6,2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound':E₂Λ=o[atTop] (fun _↦(1:ℝ)):=E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s:ℝ) (hs:1 < s):
    log (riemannZeta (s:ℂ)).re=∑' n,Λ n/(n^s*log n):=by
  have hsc:(1:ℝ) < ((s:ℂ)).re:=by simpa using hs
  have hep:=riemannZeta_eulerProduct_exp_log (s:=(s:ℂ)) hsc
  set S:ℂ:=∑' p:Nat.Primes,-Complex.log (1 - (p:ℂ) ^ (-(s:ℂ))) with hS
  have hcpow:∀ p:Nat.Primes,(p:ℂ) ^ (-(s:ℂ))=(((p:ℝ) ^ (-s):ℝ):ℂ):=by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z:Nat.Primes→ℝ:=fun p=> (p:ℝ) ^ (-s) with hz
  have hz_pos:∀ p:Nat.Primes,0 < z p:=fun p=> by
    have:(0:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one:∀ p:Nat.Primes,z p < 1:=by
    intro p
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    change (p:ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity),inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1,by linarith⟩)
  have hterm:∀ p:Nat.Primes,
      -Complex.log (1 - (p:ℂ) ^ (-(s:ℂ)))=((-Real.log (1 - z p):ℝ):ℂ):=by
    intro p
    rw [hcpow p]
    have h1z:(0:ℝ) < 1 - z p:=by have:=hz_lt_one p; linarith
    rw [show (1:ℂ) - ((z p:ℝ):ℂ)=(((1 - z p:ℝ)):ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr:ℝ:=∑' p:Nat.Primes,-Real.log (1 - z p) with hSr
  have hSeq:S=(Sr:ℂ):=by
    rw [hS,hSr,Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim:S.im=0:=by rw [hSeq]; exact Complex.ofReal_im _
  have hSre:S.re=Sr:=by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta:Complex.log (riemannZeta (s:ℂ))=S:=by
    rw [← hep,Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey:Real.log (riemannZeta (s:ℂ)).re=Sr:=by
    have hζim:(riemannZeta (s:ℂ)).im=0:=riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq:riemannZeta (s:ℂ)=((riemannZeta (s:ℂ)).re:ℂ):=by
      apply Complex.ext <;> simp [hζim]
    have:Real.log (riemannZeta (s:ℂ)).re
        =(Complex.log (riemannZeta (s:ℂ))).re:=by
      conv_rhs=> rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this,hlog_zeta,hSre]
  rw [hkey]
  have habs:∀ p:Nat.Primes,|z p| < 1:=by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor:∀ p:Nat.Primes,
      HasSum (fun n:ℕ=> (z p) ^ (n+1)/(n+1)) (-Real.log (1 - z p)):=
    fun p=> hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double:Sr=∑' (p:Nat.Primes) (n:ℕ),(z p) ^ (n+1)/(n+1):=by
    rw [hSr]
    exact tsum_congr fun p=> ((htaylor p).tsum_eq).symm
  have hsummable_z:Summable z:=Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime:Summable (fun p:Nat.Primes=> -Real.log (1 - z p)):=by
    have:=Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg:∀ pk:Nat.Primes × ℕ,0≤(z pk.1) ^ (pk.2+1)/(pk.2+1):=by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g:Summable (fun pk:Nat.Primes × ℕ=> (z pk.1) ^ (pk.2+1)/(pk.2+1)):=by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p=> (htaylor p).summable,?_⟩
    refine hsummable_prime.congr (fun p=> ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint:∀ (p:Nat.Primes) (n:ℕ),
      Λ ((p:ℕ) ^ (n+1))/
        ((((p:ℕ) ^ (n+1):ℕ):ℝ) ^ s*Real.log (((p:ℕ) ^ (n+1):ℕ):ℝ))
      =(z p) ^ (n+1)/(n+1):=by
    intro p n
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    have hlogp:0 < Real.log (p:ℝ):=Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n),vonMangoldt_apply_prime p.prop]
    have hcast:(((p:ℕ) ^ (n+1):ℕ):ℝ)=(p:ℝ) ^ (n+1):=by push_cast; ring
    rw [hcast,Real.log_pow]
    rw [show (z p) ^ (n+1)=((p:ℝ) ^ (n+1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p:ℝ) ^ (-s)) (n+1),
        ← Real.rpow_natCast ((p:ℝ)) (n+1),← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F:ℕ→ℝ:=fun n=> Λ n/((n:ℝ) ^ s*Real.log n) with hF
  have hsupp:Function.support F ⊆ {n:ℕ | IsPrimePow n}:=by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF,vonMangoldt_eq_zero_iff.mpr hpp,zero_div]
  have hprod_eq:(∑' pk:Nat.Primes × ℕ,(z pk.1) ^ (pk.2+1)/(pk.2+1))
      =∑' m:{n:ℕ//IsPrimePow n},F m.val:=by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m:{n:ℕ//IsPrimePow n}=> F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply,hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double,← hsummable_g.tsum_prod' (fun p=> (htaylor p).summable),hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d:ℕ):ℝ:=Λ d/(d*Real.log d)
private noncomputable def f (s:ℝ) (d:ℕ) (x:ℝ):ℝ:=
    c d*(Set.Ici (d:ℝ)).indicator (fun x=> x ^ (-s)) x
@[simp] private lemma c_zero:c 0=0:=by simp [c]
@[simp] private lemma c_one:c 1=0:=by simp [c,vonMangoldt_apply_one]
private lemma c_nonneg (d:ℕ):0≤c d:=by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have:(0:ℝ)≤(d:ℝ):=Nat.cast_nonneg d
    have hlog:0≤Real.log d:=Real.log_natCast_nonneg d
    positivity
private lemma summable_log_rpow_div_rpow (a:ℝ) {s:ℝ} (hs:1 < s):
    Summable (fun n:ℕ=> (Real.log n) ^ a/(n:ℝ) ^ s):=by
  have hε:(0:ℝ) < (s - 1)/2:=by linarith
  refine summable_of_isBigO_nat (g:=fun n:ℕ=> (n:ℝ) ^ ((s - 1)/2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho:(fun x:ℝ=> (Real.log x) ^ a)=O[atTop] (fun x:ℝ=> x ^ ((s - 1)/2)):=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul:(fun x:ℝ=> (Real.log x) ^ a/x ^ s)
        =O[atTop] (fun x:ℝ=> x ^ ((s - 1)/2)/x ^ s):=by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x:ℝ=> (x ^ s)⁻¹) atTop)
    have heq:(fun x:ℝ=> x ^ ((s - 1)/2)/x ^ s)
        =ᶠ[atTop] (fun x:ℝ=> x ^ ((s - 1)/2 - s)):=by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma summable_vonMangoldt_div_rpow (s:ℝ) (hs:1 < s):
    Summable (fun n:ℕ=> (Λ n:ℝ)/(n:ℝ) ^ s):=by
  refine Summable.of_nonneg_of_le (fun n=> div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma summable_c_term (s:ℝ) (hs:1 < s):
    Summable (fun d:ℕ=> c d*((d:ℝ) ^ (1 - s)/(s - 1))):=by
  have hs1:(0:ℝ) < s - 1:=by linarith
  have hlog2:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d=> ?_) (fun d=> ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1/(Real.log 2*(s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd,Real.zero_rpow (by linarith:(1 - s)≠0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc:c d=0:=by interval_cases d <;> simp
      rw [hc,zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2:(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hd0:(0:ℝ) < (d:ℝ):=by linarith
      have hlogge:Real.log 2≤Real.log d:=Real.log_le_log (by norm_num) hd2
      have hds:(0:ℝ) < (d:ℝ) ^ s:=Real.rpow_pos_of_pos hd0 s
      have hkey:c d*((d:ℝ) ^ (1 - s)/(s - 1))=Λ d/((d:ℝ) ^ s*Real.log d*(s - 1)):=by
        unfold c
        rw [show (1 - s:ℝ)=-s+1 by ring,Real.rpow_add hd0,Real.rpow_one,Real.rpow_neg hd0.le]
        field_simp
      have hcb:(d:ℝ) ^ s*Real.log 2*(s - 1)≤(d:ℝ) ^ s*Real.log d*(s - 1):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey,show (1/(Real.log 2*(s - 1)))*((Λ d:ℝ)/(d:ℝ) ^ s)
          =Λ d/((d:ℝ) ^ s*Real.log 2*(s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s:ℝ) (hs:1 < s):
    Real.log (riemannZeta (s:ℂ)).re=
      (s - 1)*∫ x in Set.Ioi 1,(Real.log (Real.log x)+γ+E₂Λ x)*x ^ (-s):=by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1:∀ x∈Set.Ioi (1:ℝ),
      (Real.log (Real.log x)+γ+E₂Λ x)*x ^ (-s)
        =(∑ d∈Finset.Ioc 0 ⌊x⌋₊,c d)*x ^ (-s):=by
    intro x hx
    simp only [Mertens.E₂Λ,c]
    ring
  have hstep2:∀ x∈Set.Ioi (1:ℝ),
      (Real.log (Real.log x)+γ+E₂Λ x)*x ^ (-s)=∑' d:ℕ,f s d x:=by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0:(0:ℝ)≤x:=by have:=hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx:(d:ℝ)≤x:=by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc,not_and,not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor:⌊x⌋₊ < d:=hd hd0
        have hdx:x < (d:ℝ):=by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm:∀ d:ℕ,∫ x in Set.Ioi (1:ℝ),f s d x=c d*((d:ℝ) ^ (1 - s)/(s - 1)):=by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul,MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR:(1:ℝ)≤(d:ℝ):=by exact_mod_cast hd0
    have hdR0:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    set A:Set ℝ:=Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae:A=ᵐ[volume] Set.Ioi (d:ℝ):=by
      have h1:A=ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ):Set ℝ):=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici,max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) hdR0,
      show (-s+1:ℝ)=1 - s by ring]
    have hs1:(1 - s)≠0:=by linarith
    have hs2:(s - 1)≠0:=by linarith
    field_simp
    ring
  have hint:∀ d:ℕ,MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)):=by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x=> x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x=> x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) (by norm_num:(0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int:∀ d:ℕ,
      ∫ x in Set.Ioi (1:ℝ),‖f s d x‖=c d*((d:ℝ) ^ (1 - s)/(s - 1)):=by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn:0≤f s d x:=by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd:(d:ℝ)≤x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖=f s d x
    rw [Real.norm_eq_abs,abs_of_nonneg hfnn]
  have hinterchange:∫ x in Set.Ioi (1:ℝ),∑' d:ℕ,f s d x
      =∑' d:ℕ,∫ x in Set.Ioi (1:ℝ),f s d x:=by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    have hsub:(d:ℝ) ^ (1 - s)=(d:ℝ) ^ (-s)*(d:ℝ):=by
      rw [show (1 - s:ℝ)=-s+1 by ring,Real.rpow_add hdR,Real.rpow_one]
    have hs1:s - 1≠0:=by linarith
    have hneg:(d:ℝ) ^ (-s)=((d:ℝ) ^ s)⁻¹:=by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub,hneg]
    field_simp
end LogZetaInteg
end
private theorem log_zeta_eq_integ (s:ℝ) (hs:1 < s):
    log (riemannZeta (s:ℂ)).re=(s - 1)*∫ x in .Ioi 1,(log (log x)+γ+E₂Λ x)*x^(-s):=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
private theorem mul_integ_log_log_eq (s:ℝ) (hs:1 < s):
    (s - 1)*∫ x in .Ioi 1,log (log x)*x^(-s)=- log (s - 1)+deriv Gamma 1:=
  mul_integ_log_log_eq_aux s hs
private theorem mul_integ_gamma_eq (s) (hs:1 < s):(s - 1)*∫ x in .Ioi 1,γ*x^(-s)=γ:=by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)),@integral_Ioi_rpow_of_lt (-s),one_rpow] <;>
    grind
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s:ℝ} (hc:0 < c) (has:a+1 < s) {f:ℝ→ℝ} (hf:Measurable f)
    (hbound:∀ x∈Set.Ioi c,|f x|≤B*x ^ a):
    MeasureTheory.IntegrableOn (fun x=> f x*x ^ (-s)) (Set.Ioi c):=by
  have hg:MeasureTheory.IntegrableOn (fun x=> B*x ^ (a - s)) (Set.Ioi c):=
    (integrableOn_Ioi_rpow_of_lt (by linarith:a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos:(0:ℝ) < x:=hc.trans hx
  have hxs:(0:ℝ) < x ^ (-s):=Real.rpow_pos_of_pos hxpos _
  rw [norm_mul,norm_eq_abs,norm_eq_abs,abs_of_pos hxs]
  calc |f x| *x ^ (-s)≤B*x ^ a*x ^ (-s):=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _=B*x ^ (a - s):=by rw [mul_assoc,← Real.rpow_add hxpos,sub_eq_add_neg]
private theorem integrableOn_log_log_mul_rpow (s:ℝ) (hs:1 < s):
    MeasureTheory.IntegrableOn (fun x=> log (log x)*x ^ (-s)) (Set.Ioi 1):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num:(1:ℝ)≤2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll:MeasureTheory.IntegrableOn (fun x=> log (log x)) (Set.Ioc 1 2):=by
      have h:IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2:=by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num:(1:ℝ)≤2)] at hx
        exact (analyticAt_log (by linarith [hx.1]:0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul:MeasureTheory.IntegrableOn (fun x=> x ^ (-s)*log (log x)) (Set.Ioc 1 2):=by
      apply hll.bdd_mul (c:=1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]:(0:ℝ)≤x) _)]
        calc x ^ (-s)≤(1:ℝ) ^ (-s):=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _=1:=Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε:=(s - 1)/2 with hε
    have hεpos:0 < ε:=by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a:=ε) (B:=1/ε+|log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1:(1:ℝ)≤x ^ ε:=Real.one_le_rpow (by linarith) hεpos.le
    have hlogx:0 < log x:=Real.log_pos (by linarith)
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hmono:log 2≤log x:=Real.log_le_log (by norm_num) (by linarith)
    have hub:log (log x)≤x ^ ε/ε:=
      calc log (log x)≤log x:=(Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _≤x ^ ε/ε:=Real.log_le_rpow_div (by linarith) hεpos
    have hlb:log (log 2)≤log (log x):=Real.log_le_log hlog2 hmono
    have hxε:0≤x ^ ε/ε:=by positivity
    calc |log (log x)|≤x ^ ε/ε+|log (log 2)|:=by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _≤(1/ε+|log (log 2)|)*x ^ ε:=by
          have h2:|log (log 2)|≤|log (log 2)| *x ^ ε:=le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1:x ^ ε/ε=1/ε*x ^ ε:=by ring
          rw [add_mul]; linarith
private theorem integrableOn_γ_mul_rpow (s:ℝ) (hs:1 < s):
    MeasureTheory.IntegrableOn (fun x=> γ*x ^ (-s)) (Set.Ioi 1):=by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith:-s < -1) one_pos).const_mul γ
private theorem integrableOn_E₂Λ_mul_rpow (s:ℝ) (hs:1 < s):
    MeasureTheory.IntegrableOn (fun x=> E₂Λ x*x ^ (-s)) (Set.Ioi 1):=by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num:(1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub:Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1:=fun x hx=> hx.1
    have h1:=(integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2:=(integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb:MeasureTheory.IntegrableOn
        (fun x=> -(log (log x)*x ^ (-s)) - γ*x ^ (-s)) (Set.Ioo 1 2):=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor:⌊ x ⌋₊=1:=by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1],by push_cast; linarith [hx.2]⟩
    have hsum:(∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/((d:ℝ)*log d))=0:=by rw [hfloor]; norm_num
    change -(log (log x)*x ^ (-s)) - γ*x ^ (-s)
        =(∑ d∈Ioc 0 ⌊ x ⌋₊,(Λ d)/(d*log d) - log (log x) - γ)*x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a:=0) (B:=(log 4+6)/log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hc:0≤log 4+6:=by positivity
    rw [Real.rpow_zero,mul_one]
    have hb2:(log 4+6)/log x≤(log 4+6)/log 2:=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s:ℝ) (hs:1 < s):
    log (riemannZeta (s:ℂ)).re=- log (s - 1)+deriv Gamma 1+γ+(s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x^(-s):=by
  rw [log_zeta_eq_integ s hs]
  have key:(∫ x in Set.Ioi 1,(log (log x)+γ+E₂Λ x)*x ^ (-s))
      =(∫ x in Set.Ioi 1,log (log x)*x ^ (-s))
        +(∫ x in Set.Ioi 1,γ*x ^ (-s))
        +(∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s)):=by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f:=fun x=> log (log x)*x ^ (-s)+γ*x ^ (-s))
      (g:=fun x=> E₂Λ x*x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key,mul_add,mul_add,mul_integ_log_log_eq s hs,mul_integ_gamma_eq s hs]
private lemma zeta_pole_mul_re_tendsto_one:
    Filter.Tendsto (fun s:ℝ=> (s - 1)*(riemannZeta (s:ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1):=by
  have hofReal:
      Filter.Tendsto (fun s:ℝ=> (s:ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1:ℂ) ({1}:Set ℂ)ᶜ):=by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex:
      Filter.Tendsto (fun s:ℝ=> ((s:ℂ) - 1)*riemannZeta (s:ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1):=
    riemannZeta_residue_one.comp hofReal
  have hreal:
      Filter.Tendsto
        (fun s:ℝ=> (((s:ℂ) - 1)*riemannZeta (s:ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1:ℝ)):=
    (Complex.continuous_re.tendsto (1:ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub,Complex.ofReal_mul] using hreal
private theorem log_zeta_limit:
    Filter.Tendsto
      (fun s:ℝ=> Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  have hlog:
      Filter.Tendsto
        (fun s:ℝ=> Real.log ((s - 1)*(riemannZeta (s:ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)):=
    (Real.continuousAt_log (by norm_num:(1:ℝ)≠0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq:
      (fun s:ℝ=> Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s:ℝ=> Real.log ((s - 1)*(riemannZeta (s:ℂ)).re):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos:0 < s - 1:=sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos:0 < (riemannZeta (s:ℂ)).re:=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs=> hs.symm)
section
open MeasureTheory Set
private lemma measurable_E₂Λ:Measurable E₂Λ:=by fun_prop
private lemma E₂Λ_eq_on_Ioo {x:ℝ} (hx:x∈Set.Ioo (1:ℝ) 2):
    E₂Λ x=- log (log x) - γ:=by
  obtain ⟨h1,h2⟩:=hx
  have hf:⌊x⌋₊=1:=by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma abs_E₂Λ_le_on_Ioo {x:ℝ} (hx:x∈Set.Ioo (1:ℝ) 2):
    |E₂Λ x|≤|log (x - 1)|+log 2+|γ|:=by
  obtain ⟨hx1,hx2⟩:=hx
  have hloglog:|log (log x)|≤|log (x - 1)|+log 2:=by
    have hxpos:(0:ℝ) < x:=by linarith
    have hlogx_pos:0 < log x:=Real.log_pos hx1
    have hxm1:0 < x - 1:=by linarith
    have hub:log x≤x - 1:=by have:=Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2:(x - 1)/2≤log x:=by
      have h:=Real.log_le_sub_one_of_pos (x:=1/x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity),Real.log_one] at h
      simp only [zero_sub] at h
      have h12:(x - 1)/2≤1 - 1/x:=by
        rw [← sub_nonneg]
        have e:(1 - 1/x) - (x - 1)/2=(3*x - 2 - x ^ 2)/(2*x):=by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1,hx2]) (by positivity)
      linarith
    have hupper:log (log x)≤log (x - 1):=Real.log_le_log hlogx_pos hub
    have hlower:log (x - 1) - log 2≤log (log x):=by
      have:=Real.log_le_log (show (0:ℝ) < (x - 1)/2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2:(0:ℝ)≤log 2:=Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have:=neg_abs_le (log (x - 1)); linarith,
          by have:=le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1,hx2⟩]
  have htri:|(- log (log x) - γ)|≤|log (log x)|+|γ|:=by
    have h:=abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma abs_E₂Λ_le_const {x:ℝ} (hx:2≤x):
    |E₂Λ x|≤(log 4+6)/log 2:=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma integrableOn_log_sub_one_bound:
    IntegrableOn (fun x=> |log (x - 1)|+log 2+|γ|) (Set.Ioo 1 2) volume:=by
  have hlog:IntegrableOn (fun x=> |log (x - 1)|) (Set.Ioo 1 2) volume:=by
    have h0:IntervalIntegrable (fun x=> log x) volume 0 1:=
      intervalIntegral.intervalIntegrable_log'
    have h1:IntervalIntegrable (fun x=> log (x - 1)) volume (0+1) (1+1):=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc:IntegrableOn (fun _:ℝ=> log 2+|γ|) (Set.Ioo (1:ℝ) 2) volume:=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum:IntegrableOn (fun x=> |log (x - 1)|+(log 2+|γ|)) (Set.Ioo 1 2) volume:=
    hlog.add hc
  exact hsum.congr_fun (fun x _=> by ring) measurableSet_Ioo
private lemma integrableOn_E₂Λ_Ioo {X:ℝ} (_hX:2≤X):
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume:=by
  have hsub:Set.Ioo (1:ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X:=by
    intro x hx; simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Icc] at*
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg:=integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g:=fun _=> (log 4+6)/log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
private lemma sub_one_mul_integral_E₂Λ_tendsto:
    Filter.Tendsto (fun s:ℝ=> (s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀,hX₀⟩:∃ X,∀ x≥X,|E₂Λ x|≤ε/2:=by
    have:=E₂Λ.bound'.def (by positivity:(0:ℝ) < ε/2)
    simp only [Real.norm_eq_abs,abs_one,mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X:=max X₀ 2 with hXdef
  have hX2:2≤X:=le_max_right _ _
  have hXge:∀ x≥X,|E₂Λ x|≤ε/2:=fun x hx=> hX₀ x (le_trans (le_max_left _ _) hx)
  set B:=∫ x in Set.Ioo 1 X,|E₂Λ x| with hBdef
  have hB0:0≤B:=setIntegral_nonneg measurableSet_Ioo (fun x _=> abs_nonneg _)
  refine ⟨min 1 (ε/2/(B+1)),by positivity,?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1:s - 1 < min 1 (ε/2/(B+1)):=by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1:0 < s - 1:=by linarith
  have hintAbs:IntegrableOn (fun x=> |E₂Λ x| *x ^ (-s)) (Set.Ioi 1) volume:=by
    have h2:IntegrableOn (fun x=> |E₂Λ x*x ^ (-s)|) (Set.Ioi 1) volume:=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x*x ^ (-s)|=|E₂Λ x| *x ^ (-s)
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc:IntegrableOn (fun x=> |E₂Λ x| *x ^ (-s)) (Set.Ioc 1 X) volume:=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX:IntegrableOn (fun x=> |E₂Λ x| *x ^ (-s)) (Set.Ioi X) volume:=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit:∫ x in Set.Ioi 1,|E₂Λ x| *x ^ (-s)=
      (∫ x in Set.Ioc 1 X,|E₂Λ x| *x ^ (-s))+∫ x in Set.Ioi X,|E₂Λ x| *x ^ (-s):=by
    have hu:Set.Ioi (1:ℝ)=Set.Ioc 1 X ∪ Set.Ioi X:=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu,setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1:∫ x in Set.Ioc 1 X,|E₂Λ x| *x ^ (-s)≤B:=by
    rw [hBdef]
    have ha:IntegrableOn (fun x=> |E₂Λ x|) (Set.Ioo 1 X) volume:=(integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc:IntegrableOn (fun x=> |E₂Λ x|) (Set.Ioc 1 X) volume:=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1:(1:ℝ)≤x:=by have:=hx.1; linarith
    have hle1:x ^ (-s)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| *x ^ (-s)≤|E₂Λ x| *1:=by gcongr
      _=|E₂Λ x|:=mul_one _
  have hp2:∫ x in Set.Ioi X,|E₂Λ x| *x ^ (-s)≤(ε/2)*(X ^ (1 - s)/(s - 1)):=by
    have hrpow_int:IntegrableOn (fun x:ℝ=> x ^ (-s)) (Set.Ioi X) volume:=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X)
    have hval:∫ x in Set.Ioi X,x ^ (-s)=X ^ (1 - s)/(s - 1):=by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X),
        show -s+1=1 - s by ring,show (1:ℝ) - s=-(s - 1) by ring]
      rw [div_neg,neg_div,neg_neg]
    rw [← hval,← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε/2)) measurableSet_Ioi
    intro x hx
    have hxpos:(0:ℝ) < x:=by simp only [Set.mem_Ioi] at hx; linarith
    have hnn:0≤x ^ (-s):=Real.rpow_nonneg hxpos.le _
    have hb:|E₂Λ x|≤ε/2:=hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow:X ^ (1 - s)≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound:(s - 1)*∫ x in Set.Ioi 1,|E₂Λ x| *x ^ (-s)≤(s - 1)*B+ε/2:=by
    rw [hsplit,mul_add]
    have ht2:(s - 1)*∫ x in Set.Ioi X,|E₂Λ x| *x ^ (-s)≤ε/2:=by
      calc (s - 1)*∫ x in Set.Ioi X,|E₂Λ x| *x ^ (-s)
          ≤(s - 1)*((ε/2)*(X ^ (1 - s)/(s - 1))):=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _=(ε/2)*X ^ (1 - s):=by
              have hne:s - 1≠0:=by linarith
              field_simp
        _≤(ε/2)*1:=by gcongr
        _=ε/2:=mul_one _
    have ht1:(s - 1)*∫ x in Set.Ioc 1 X,|E₂Λ x| *x ^ (-s)≤(s - 1)*B:=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le:|(s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s)|
      ≤(s - 1)*∫ x in Set.Ioi 1,|E₂Λ x| *x ^ (-s):=by
    rw [abs_mul,abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx=> ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x*x ^ (-s)‖=|E₂Λ x| *x ^ (-s)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq,sub_zero]
  have hfin:(s - 1)*B+ε/2 < ε:=by
    have hlt:s - 1 < ε/2/(B+1):=lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp:0 < B+1:=by linarith
    have h1:(s - 1)*B≤(s - 1)*(B+1):=by nlinarith
    have h2:(s - 1)*(B+1) < (ε/2/(B+1))*(B+1):=mul_lt_mul_of_pos_right hlt hBp
    have h3:(ε/2/(B+1))*(B+1)=ε/2:=by field_simp
    linarith
  calc |(s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s)|
      ≤(s - 1)*∫ x in Set.Ioi 1,|E₂Λ x| *x ^ (-s):=habs_le
    _≤(s - 1)*B+ε/2:=hbound
    _ < ε:=hfin
end
theorem deriv_gamma_add_γ_eq_zero:deriv Gamma 1+γ=0:=by
  have key:∀ s:ℝ,1 < s→
      (Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        - (s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s)=deriv Gamma 1+γ:=by
    intro s hs
    have h:=log_zeta_eq s hs
    linarith
  have hconst:Filter.Tendsto
      (fun s:ℝ=> (Real.log (riemannZeta (s:ℂ)).re+Real.log (s - 1))
        - (s - 1)*∫ x in Set.Ioi 1,E₂Λ x*x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1+γ)):=by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim:=log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni:γ=eulerMascheroniConstant:=by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv,deriv_gamma_add_γ_eq_zero]
noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t/(t*log t^2))+1 - log (log 2)
theorem M.le:M≤(log 4+4)/log 2+1 - log (log 2):=calc
    _≤(∫ t in Set.Ioi 2,(log 4+4)/(t*log t^2))+1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _=_:=by rw [integ_div_mul_log_sq _ (by norm_num)]
theorem M.ge:M≥(-2 - E₁)/log 2+1 - log (log 2):=calc
    _≥(∫ t in Set.Ioi 2,(-2 - E₁)/(t*log t^2))+1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _=_:=by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x:ℝ):ℝ:=∑ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ)/p - log (log x) - M
theorem E₂p.eq {x:ℝ} (hx:2≤x):
    E₂p x=E₁p x/log x - ∫ t in Set.Ioi x,E₁p t/(t*log t^2):=by
  unfold E₂p
  rw [sum_filter,← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ)/n else 0)=(if Nat.Prime n then log n/n else 0)/log n:=by
    split_ifs with h
    · have:log n≠0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx,sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),← sum_filter]
  rw [sum_log_prime_div_eq]
  have:∫ t in 2..x,(∑ n∈Ioc 1 ⌊t⌋₊,if Nat.Prime n then log ↑n/↑n else 0)/(t*log t ^ 2)=∫ t in 2..x,(1/(t*log t)+E₁p t/(t*log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht↦?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),← sum_filter,sum_log_prime_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _=E₁p x/log x+(∫ (x:ℝ) in 2..x,E₁p x/(x*log x ^ 2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t/(t*log t ^ 2))):=by ring
    _=_:=by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x:=2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x:ℝ} (hx:2≤x):
    |E₂p x|≤(log 4+6+E₁)/log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have:∫ t in Set.Ioi x,E₁p t/(t*log t^2)≥(- 2 - E₁)/log x:=calc
        _≥∫ t in Set.Ioi x,(-2 - E₁)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _=_:=integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have:∫ t in Set.Ioi x,E₁p t/(t*log t^2)≤(log 4+4)/log x:=calc
        _≤∫ t in Set.Ioi x,(log 4+4)/(t*log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4+4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _=_:=integ_div_mul_log_sq (log 4+4) hx
    grw [this]
    grind
theorem E₂p.bound:E₂p=O[atTop] (fun x↦1/log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4+6+E₁,2
    intro x hx
    convert E₂p.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound':E₂p=o[atTop] (fun _↦(1:ℝ)):=E₂p.bound.trans_isLittleO inv_log_eq_o_one
lemma HasSum_log_one_sub_one_div_prime {p:ℕ} (hp:p.Prime):
    HasSum (fun n:ℕ↦(-1:ℝ)/((n+1)*p ^ (n+1))) (log (1 - 1/p)):=by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x:=1/p) _|>.neg using 1
  · ext
    rw [div_pow,one_pow,div_div]
    ring
  · ring
  · simp only [one_div,abs_inv,Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto:
    Tendsto (E₂Λ - E₂p) atTop (nhds 0):=by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n:ℕ):=
    if ¬n.Prime then Λ n/(n*log n) else 0
lemma E₂Λ_sub_E₂p_eq (x:ℝ):
    E₂Λ x - E₂p x=∑ n∈Ioc 0 ⌊x⌋₊,M_eq_f n - (γ - M):=by
  calc
  _=∑ n∈Ioc 0 ⌊x⌋₊,Λ n/(n*log n) - ∑ p∈Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ)/p - (γ - M):=by ring
  _=_:=by
    rw [sum_filter,← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have:log n≠0:=by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto:
    Tendsto (fun (x:ℝ)↦∑ n∈Ioc 0 ⌊x⌋₊,M_eq_f n) atTop (nhds (γ - M)):=by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto':
    Tendsto (fun (N:ℕ)↦∑ n∈range N,M_eq_f n) atTop (nhds (γ - M)):=by
  have:Tendsto (fun (N:ℕ)↦(∑ n∈Ioc 0 ⌊(N:ℝ)⌋₊,M_eq_f n)) atTop (nhds (γ - M)):=M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one,← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum:
    HasSum M_eq_f (γ - M):=by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n↦?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes:
    ∑' (p:Nat.Primes),M_eq_f p=0:=by
  convert! tsum_zero with p
  grind
lemma tsum_primes_eq_tsum_ite (f:ℕ→ℝ):
    ∑' (n:Nat.Primes),f n=∑' (n:ℕ),if n.Prime then f n else 0:=by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma tsum_M_eq_f_eq_tsum:
    -∑' (n:ℕ),M_eq_f n=∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn↦(by simp_all [vonMangoldt_ne_zero_iff])),M_eq_f.sum_primes,zero_add,
    tsum_primes_eq_tsum_ite (fun p↦∑' (k:ℕ),M_eq_f (p ^ (k+2))),← tsum_neg]
  refine tsum_congr fun n↦?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq,HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not,Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_ofNat,CharP.cast_eq_zero,
      zero_add,pow_one,one_mul,Nat.cast_one,one_div]
    trans -∑' (k:ℕ),(1:ℝ)/((k+2)*n ^ (k+2))
    · congr
      ext k
      have:¬(Nat.Prime (n ^ (k+2))):=by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this,↓reduceIte,one_div,mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind),vonMangoldt_apply_prime hn]
      have:log n≠0:=by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq:M=γ+∑' p:ℕ,if p.Prime then log (1 - 1/p)+1/p else 0:=by
  rw [← tsum_M_eq_f_eq_tsum,M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x:ℝ):ℝ:=∑ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,log (1 - (1:ℝ)/p)+log (log x)+eulerMascheroniConstant
theorem prod_one_minus_div_prime_eq {x:ℝ} (hx:1 < x):
    ∏ p∈Ioc 0 ⌊x⌋₊ with p.Prime,(1 - (1:ℝ)/p)=
      exp (-eulerMascheroniConstant)*exp (E₃ x)/log x:=by
  have hlog:0 < log x:=log_pos hx
  have hpos:∀ {p:ℕ},p.Prime→(0:ℝ) < 1 - 1/p:=fun {p} hp↦by
    have:(2:ℝ)≤p:=mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃,exp_add,exp_add,exp_sum,exp_log hlog,exp_neg,
    prod_congr rfl fun p hp↦exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p:ℕ):=if p.Prime then log (1 - 1/p)+1/p else 0
lemma M_eq_summand_bound (n:ℕ):
    |M_eq_summand n|≤2/n ^ 2:=by
  unfold M_eq_summand
  split_ifs with h
  · trans 1/n ^ 2/(1 - 1/n)
    · convert abs_log_sub_add_sum_range_le (x:=1/n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring:(2:ℝ)/n ^ 2=1/n ^ 2/(1/2))]
    gcongr
    suffices (1:ℝ)/n≤1/2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable:Summable M_eq_summand:=by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma tsum_M_eq_summand_eq:
    ∑' (n:ℕ),M_eq_summand n=M - γ:=by
  rw [M.eq]
  grind
lemma sum_one_div_sq_le {N:ℝ} (hN:1≤N):
    ∑' (n:ℕ),(1:ℝ)/(n+N) ^ 2≤2/N:=by
  grw [AntitoneOn.tsum_le_integral (f:=(fun t↦1/(t+N) ^ 2))]
  · have hd:∀ x∈Set.Ici 0,HasDerivAt (fun t↦-1/(t+N)) (1/(x+N) ^ 2) x:=by
      intro t ht
      convert! HasDerivAt.fun_div (d':=(1:ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim:Tendsto (fun t↦-1/(t+N)) atTop (nhds 0):=by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _↦(by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num:(-2:ℝ) < -1) (by linarith:-N < 0) using 2
    simp
  · exact fun _ _↦(by positivity)
lemma sum_M_eq_summand_le {N:ℕ} (hN:0 < N):
    |∑ n∈range N,M_eq_summand n - (M - γ)|≤4/N:=by
  rw [← tsum_M_eq_summand_eq,← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left,abs_neg]
  rw [← norm_eq_abs]
  have summable:=summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _↦M_eq_summand_bound _) summable _|>.trans
  · conv=> lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x:ℝ} (hx:2≤x):
    |∑ n∈Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)|≤4/x:=by
  have:=sum_M_eq_summand_le (by grind:0 < ⌊x⌋₊+1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind),← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp:M_eq_summand 0=0),zero_add] at this
  simp only [add_tsub_cancel_right,Nat.cast_add,Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le:∃ C,∀ x,2≤x→|E₃ x|≤C/log x:=by
  unfold E₃
  refine ⟨4+(log 4+6+E₁),fun x hx↦?_⟩
  calc
  _=|(∑ n∈Ioc 0 ⌊x⌋₊,M_eq_summand n - (M - γ)) - E₂p x|:=by
    unfold E₂p
    have (n:ℕ):M_eq_summand n=(if n.Prime then log (1 - 1/n) else 0)+(if n.Prime then (1:ℝ)/n else 0):=by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter,sum_filter,sum_add_distrib,γ.eq_eulerMascheroni]
    ring_nf
  _≤_:=by
    grw [abs_sub,E₂p.abs_le hx,sum_M_eq_summand_le' hx]
    have:4/x≤4/log x:=by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound:E₃=O[atTop] (fun x↦1/log x):=by
    simp only [isBigO_iff,norm_eq_abs,eventually_atTop]
    obtain ⟨ C,hC ⟩:=E₃.abs_le
    use C,2
    convert hC using 3 with x hx
    have:0 < log x:=by apply log_pos; linarith
    have:0 < 1/log x:=by positivity
    grind [abs_of_pos this]
theorem E₃.bound':E₃=o[atTop] (fun _↦(1:ℝ)):=E₃.bound.trans_isLittleO inv_log_eq_o_one
theorem E₃.bound'':(fun x↦∏ p∈Ioc 0 ⌊ x ⌋₊ with p.Prime,(1 - (1:ℝ)/p)) ~[atTop] (fun x↦exp (-eulerMascheroniConstant)/log x):=by
   rw [isEquivalent_iff_tendsto_one]
   · convert Tendsto.congr' ?_ (Tendsto.rexp ((isLittleO_one_iff ℝ).mp E₃.bound')) using 2 with x
     · simp
     simp only [EventuallyEq.iff_eventually,Pi.div_apply,eventually_atTop]; use 2; intro x hx
     rw [prod_one_minus_div_prime_eq (by linarith)]
     have:0 < log x:=by apply log_pos; linarith
     field_simp
   simp only [ne_eq,div_eq_zero_iff,exp_ne_zero,log_eq_zero,eventually_atTop]; use 2
   grind
end Mertens
end

/- Analytic prerequisites from the merged proof `Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H1`. -/
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.PairedDeficitPositivity
open Filter Set
open scoped Topology
theorem mass_lower_bound {b:ℝ→ℝ} {l u m:ℝ} (hl:0 < l) (hlu:l≤u)
    (hc:ContinuousOn b (Icc l u)) (hbl:m≤b l)
    (hd:∀ t∈Ioo l u,∃ v,HasDerivAt (fun s=> s*b s) v t∧m≤v):
    m≤b u:=by
  have hcM:ContinuousOn (fun s=> s*b s) (Icc l u):=continuousOn_id.mul hc
  have hdM:DifferentiableOn ℝ (fun s=> s*b s) (interior (Icc l u)):=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,_⟩:=hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder:∀ t∈interior (Icc l u),m≤deriv (fun s=> s*b s) t:=by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v,hv,hm⟩:=hd t ht
    simpa only [hv.deriv] using hm
  have h:=(convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl,hlu⟩ u ⟨hlu,le_rfl⟩ hlu
  have hbase:l*m≤l*b l:=mul_le_mul_of_nonneg_left hbl hl.le
  have hu:0 < u:=lt_of_lt_of_le hl hlu
  nlinarith
theorem feedback_lower_bound_upto {b:ℝ→ℝ} {r m:ℝ} (hr:0 < r)
    (hc:ContinuousOn b (Ici r))
    (hi:∀ s∈Icc r (r+1),m≤b s)
    (hd:∀ s,r+1 < s→
      ∃ v,HasDerivAt (fun t=> t*b t) v s∧b (s - 1)≤v)
    (n:ℕ):∀ s∈Icc r (r+1+n),m≤b s:=by
  induction n with
  | zero=> simpa using hi
  | succ n ih=>
    intro s hs
    by_cases hsn:s≤ r+1+n
    · exact ih s ⟨hs.1,hsn⟩
    · have hbase:r+1+n < s:=lt_of_not_ge hsn
      apply mass_lower_bound (l:=r+1+n) (by positivity) hbase.le
      · exact hc.mono (fun t ht=> by change r≤t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],le_rfl⟩
      · intro t ht
        obtain ⟨v,hv,hvb⟩:=hd t (by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n])
        refine ⟨v,hv,le_trans (ih (t - 1) ⟨?_,?_⟩) hvb⟩
        · linarith [ht.1,Nat.cast_nonneg (α:=ℝ) n]
        · push_cast at hs
          linarith [ht.2,hs.2]
theorem feedback_lower_bound {b:ℝ→ℝ} {r m:ℝ} (hr:0 < r)
    (hc:ContinuousOn b (Ici r))
    (hi:∀ s∈Icc r (r+1),m≤b s)
    (hd:∀ s,r+1 < s→
      ∃ v,HasDerivAt (fun t=> t*b t) v s∧b (s - 1)≤v)
    {s:ℝ} (hs:r≤ s):m≤b s:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs,by linarith⟩
theorem feedback_not_tendsto_zero {b d:ℝ→ℝ} {r:ℝ} (hr:0 < r)
    (hc:ContinuousOn b (Ici r)) (hz:b r=0)
    (hi:∀ s∈Ioc r (r+1),0 < b s)
    (hp:∀ s,r < s→0 < d s)
    (hd:∀ s,r+1 < s→
      HasDerivAt (fun t=> t*b t) (b (s - 1)+d (s - 1)) s):
    ¬ Tendsto b atTop (𝓝 0):=by
  have hder:∀ s,r+1 < s→
      ∃ v,HasDerivAt (fun t=> t*b t) v s∧b (s - 1)≤v:=by
    intro s hs
    exact ⟨_,hd s hs,by linarith [hp (s - 1) (by linarith)]⟩
  have hn:∀ s,r≤ s→0≤b s:=by
    apply fun s hs=> feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h,hz]
    · exact (hi s ⟨h,hs.2⟩).le
  have hpos:∀ s∈Icc (r+1) (r+2),0 < b s:=by
    intro s hs
    have hmono:StrictMonoOn (fun t=> t*b t) (Icc (r+1) s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r≤t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=> t*b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass:(r+1)*b (r+1)≤ s*b s:=
      hmono.monotoneOn ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩ hs.1
    have hfirst:0 < b (r+1):=hi _ ⟨by linarith,le_rfl⟩
    have hstart:0 < (r+1)*b (r+1):=mul_pos (by linarith) hfirst
    have hspos:0 < s:=by linarith [hs.1]
    nlinarith
  obtain ⟨m,hm,hmin⟩:=isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r≤t; linarith [ht.1])) hpos
  have htail:∀ s,r+1≤ s→ m≤b s:=by
    intro s hs
    apply feedback_lower_bound (r:=r+1) (by linarith)
      (hc.mono (by intro t ht; change r≤t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc,one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent:∀ᶠ s in atTop,b s < m:=(tendsto_order.mp hlim).2 m hm
  obtain ⟨s,hs,hsm⟩:=(hevent.and (eventually_ge_atTop (r+1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs
theorem first_zero_of_nonpos {z:ℝ→ℝ} (hc:ContinuousOn z (Ici 1))
    (hi:∀ s∈Icc 1 2,0 < z s) {S:ℝ} (hS:1≤S) (hzS:z S≤0):
    ∃ r,2 < r∧z r=0∧∀ s∈Ico 1 r,0 < z s:=by
  have h2:0 < z 2:=hi _ ⟨by norm_num,le_rfl⟩
  have hS2:2 < S:=by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS,le_of_not_gt h⟩)
  let Z:Set ℝ:=Icc 2 S ∩ z ⁻¹' {0}
  have hcont:ContinuousOn z (Icc 2 S):=hc.mono (by intro t ht; change 1≤t; linarith [ht.1])
  have hcompact:IsCompact Z:=isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' hS2.le hcont ⟨hzS,h2.le⟩
  have hne:Z.Nonempty:=⟨t,ht,hzt⟩
  obtain ⟨r,hr⟩:=hcompact.exists_isLeast hne
  have hr2:2≤ r:=hr.1.1.1
  have hrS:r≤S:=hr.1.1.2
  have hzr:z r=0:=hr.1.2
  have hr2':2 < r:=lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r,hr2',hzr,?_⟩
  intro s hs
  by_cases hs2:s≤2
  · exact hi s ⟨hs.1,hs2⟩
  · by_contra h
    have hz:z s≤0:=le_of_not_gt h
    have hcs:ContinuousOn z (Icc 2 s):=hc.mono (by intro t ht; change 1≤t; linarith [ht.1])
    obtain ⟨t,ht,hzt⟩:=intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz,h2.le⟩
    have htr:r≤t:=hr.2 ⟨⟨ht.1,by linarith [ht.2,hs.2]⟩,hzt⟩
    linarith [ht.2,hs.2]
theorem no_first_zero {a c:ℝ→ℝ} {r:ℝ} (hr:2 < r)
    (ha:ContinuousOn a (Ici 1)) (har:a r=0)
    (hcprev:∀ s∈Ico 1 r,0 < c s)
    (hsum:∀ s,1≤ s→0 < a s+c s)
    (hd:∀ s,2 < s→HasDerivAt (fun t=> t*a t) (-c (s - 1)) s)
    (hlim:Tendsto a atTop (𝓝 0)):False:=by
  let b:ℝ→ℝ:=fun s=> -a s
  have hbc:ContinuousOn b (Ici r):=ha.neg.mono (by intro t ht; change 1≤t; exact le_trans (by linarith) ht)
  have hbder:∀ s,2 < s→HasDerivAt (fun t=> t*b t) (c (s - 1)) s:=by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi:∀ s∈Ioc r (r+1),0 < b s:=by
    intro s hs
    have hm:StrictMonoOn (fun t=> t*b t) (Icc r s):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht=> ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t=> t*b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1],by linarith [ht.2,hs.2]⟩
    have hmass:=hm ⟨le_rfl,hs.1.le⟩ ⟨hs.1.le,le_rfl⟩ hs.1
    have hbr:b r=0:=by simp [b,har]
    change r*b r < s*b s at hmass
    rw [hbr,mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1]:0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d:=fun s=> a s+c s) (by linarith) hbc
    (by simp [b,har]) hbi (fun s hs=> hsum s (by linarith)) ?_
  · simpa only [b,neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring
theorem paired_pos {a c:ℝ→ℝ}
    (ha:ContinuousOn a (Ici 1)) (hc:ContinuousOn c (Ici 1))
    (hai:∀ s∈Icc 1 2,0 < a s) (hci:∀ s∈Icc 1 2,0 < c s)
    (hsum:∀ s,1≤ s→0 < a s+c s)
    (hda:∀ s,2 < s→HasDerivAt (fun t=> t*a t) (-c (s - 1)) s)
    (hdc:∀ s,2 < s→HasDerivAt (fun t=> t*c t) (-a (s - 1)) s)
    (hla:Tendsto a atTop (𝓝 0)) (hlc:Tendsto c atTop (𝓝 0)):
    ∀ s,1≤ s→0 < a s∧0 < c s:=by
  intro S hS
  by_contra h
  have hbad:min (a S) (c S)≤0:=by
    exact le_of_not_gt (fun hpos=> h (lt_min_iff.mp hpos))
  obtain ⟨r,hr,hzero,hpre⟩:=first_zero_of_nonpos (ha.inf hc)
    (fun s hs=> lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc:a r≤c r
  · have har:a r=0:=by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs=> (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr:c r=0:=by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs=> (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs=> by simpa only [add_comm] using hsum s hs) hdc hlc
end NumberTheoryLean.PairedDeficitPositivity
end
end Erdos970
end OAI
/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/
/-
Generated attribution header:the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source:https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License:Apache License 2.0.
This code has been modified.
-/
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal
lemma integrableOn_one_sub_exp_neg_div:
    IntegrableOn (fun t=> (1 - exp (-t))/t) (Ioc 0 1):=by
  have h_bound:∀ t∈Set.Ioc 0 1,(1 - Real.exp (-t))/t≤1:=by
    exact fun t ht=> by rw [div_le_iff₀ ht.1] ; linarith [Real.add_one_le_exp (-t)] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [fun t=> 1,by norm_num,by exact Measurable.aestronglyMeasurable (by exact Measurable.div (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_neg))) measurable_id'),Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun t ht=> by rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ht.1,ht.2]) ht.1.le)] ; exact h_bound t ht]
lemma integrableOn_exp_neg_div_Ioi:
    IntegrableOn (fun t=> exp (-t)/t) (Ioi 1):=by
  have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> Real.exp (-t)) (Set.Ioi 1):=by
    exact MeasureTheory.IntegrableOn.mono_set (by exact MeasureTheory.integrable_of_integral_eq_one (by simpa using integral_exp_neg_Ioi_zero)) (Set.Ioi_subset_Ioi zero_le_one);
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable (fun t ht=> ContinuousAt.continuousWithinAt (by exact ContinuousAt.div (ContinuousAt.rexp (continuousAt_id.neg)) continuousAt_id (by linarith [ht.out]))) measurableSet_Ioi;
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx using by rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _ |> le_of_lt) (by linarith [hx.out]))] ; exact div_le_self (Real.exp_pos _ |> le_of_lt) (by linarith [hx.out]) ;
lemma tendsto_integral_one_sub_exp_neg_div:
    Tendsto (fun ε=> ∫ t in ε..1,(1 - exp (-t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in (0:ℝ)..1,(1 - exp (-t))/t)):=by
  have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> (1 - Real.exp (-t))/t) (Set.Ioc 0 1):=by
    exact integrableOn_one_sub_exp_neg_div;
  have h_cont:ContinuousOn (fun ε=> ∫ t in (ε)..1,(1 - Real.exp (-t))/t) (Set.Icc 0 1):=by
    have h_cont:ContinuousOn (fun ε=> ∫ t in (1:ℝ)..ε,(1 - Real.exp (-t))/t) (Set.Icc 0 1):=by
      intro ε hε; apply_rules [intervalIntegral.continuousWithinAt_primitive] ; aesop;
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le] <;> aesop;
    exact ContinuousOn.congr (h_cont.fun_neg) fun x hx=> by rw [← intervalIntegral.integral_symm] ;
  have:=h_cont 0 (by norm_num);
  convert this.tendsto.mono_left _ using 2 ; norm_num [Set.Ioi_subset_Ici_self];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self
lemma eulerMascheroni_eq_integral:
    eulerMascheroniConstant=
      (∫ t in (0:ℝ)..1,(1 - exp (-t))/t) - ∫ t in Ioi (1:ℝ),exp (-t)/t:=by
  have h_gamma_deriv:Real.eulerMascheroniConstant=-∫ t in Set.Ioi 0,Real.exp (-t)*Real.log t:=by
    have h_gamma_deriv:deriv Real.Gamma 1=∫ t in Set.Ioi 0,Real.exp (-t)*Real.log t:=by
      have h_gamma_deriv:deriv Real.Gamma 1=∫ t in Set.Ioi 0,t^0*Real.exp (-t)*Real.log t:=by
        have h_def:∀ s > 0,Real.Gamma s=∫ t in Set.Ioi 0,t^(s-1)*Real.exp (-t):=by
          exact fun s hs=> by rw [Real.Gamma_eq_integral hs] ; congr; ext; ring;
        have h_dominated:Filter.Tendsto (fun h=> ∫ t in Set.Ioi 0,(t^h - 1)/h*Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0,Real.log t*Real.exp (-t))):=by
          have h_dominate:∀ h∈Set.Ioo 0 1,∀ t∈Set.Ioi 0,abs ((t^h - 1)/h*Real.exp (-t))≤abs (Real.log t)*Real.exp (-t)*(t+1):=by
            intros h hh t ht
            have h_abs:abs ((t^h - 1)/h)≤abs (Real.log t)*(t+1):=by
              obtain ⟨c,hc⟩:∃ c∈Set.Ioo 0 h,t^h - 1=h*t^c*Real.log t:=by
                have h_mean_value:∃ c∈Set.Ioo 0 h,deriv (fun x=> t^x) c=(t^h - 1)/h:=by
                  have:=exists_deriv_eq_slope (f:=fun x=> t ^ x) hh.1;
                  simpa using this (continuousOn_of_forall_continuousAt fun x hx=> by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ht.out]) (fun x hx=> by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow (differentiableAt_const _) differentiableAt_id <| by linarith [ht.out]);
                norm_num [Real.rpow_def_of_pos ht,mul_assoc,mul_comm,mul_left_comm] at*;
                exact h_mean_value.imp fun x hx=> ⟨ hx.1,by rw [hx.2,mul_div_cancel₀ _ hh.1.ne'] ⟩;
              by_cases h_zero:h=0 <;> simp_all+decide [abs_mul,mul_assoc,mul_comm];
              by_cases h₂:t≤1;
              · exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (Real.rpow_nonneg ht.le _)] ; exact le_trans (Real.rpow_le_one ht.le h₂ (by linarith)) (by linarith)) (abs_nonneg _);
              · exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (Real.rpow_nonneg ht.le _)] ; exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (show c≤1 by linarith)) (by norm_num)) (abs_nonneg _);
            rw [abs_mul,abs_of_nonneg (Real.exp_pos _ |> LT.lt.le)] ; nlinarith [Real.exp_pos (-t)];
          have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)*Real.exp (-t)*(t+1)) (Set.Ioi 0):=by
            have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)*Real.exp (-t)*t) (Set.Ioi 0):=by
              have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*abs (Real.log t)) (Set.Ioi 0):=by
                have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*abs (Real.log t)) (Set.Ioc 0 1):=by
                  have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*abs (Real.log t)) (Set.Ioc 0 1):=by
                    have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.log t) (Set.Ioc 0 1):=by
                      exact Continuous.integrableOn_Ioc (Real.continuous_mul_log);
                    refine' h_integrable.norm.congr _;
                    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht using by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1.le] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul (MeasureTheory.AEStronglyMeasurable.mul (measurable_id.aestronglyMeasurable) (Real.continuous_exp.comp_aestronglyMeasurable (measurable_neg.aestronglyMeasurable))) (Real.measurable_log.norm.aestronglyMeasurable);
                  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht using by rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht.1.le (Real.exp_nonneg _)) (abs_nonneg _))] ; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.1.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))) (abs_nonneg _) ;
                have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*abs (Real.log t)) (Set.Ioi 1):=by
                  have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*t) (Set.Ioi 1):=by
                    have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t^2*Real.exp (-t)) (Set.Ioi 1):=by
                      have h_gamma:∫ t in Set.Ioi 0,t^2*Real.exp (-t)=Real.Gamma 3:=by
                        rw [h_def] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set (by exact (by contrapose! h_gamma; rw [MeasureTheory.integral_undef h_gamma] ; positivity)) (Set.Ioi_subset_Ioi zero_le_one);
                    exact h_integrable.congr_fun (fun x hx=> by ring) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable (by exact Measurable.mul (measurable_id.mul (Real.continuous_exp.measurable.comp measurable_neg)) (Real.measurable_log.norm));
                  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht using by rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith [ht.out]) (Real.exp_nonneg _)) (abs_nonneg _))] ; exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (Real.log_nonneg (by linarith [ht.out]))] ; exact le_trans (Real.log_le_sub_one_of_pos (by linarith [ht.out])) (by linarith [ht.out])) (mul_nonneg (by linarith [ht.out]) (Real.exp_nonneg _)) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*|log t|) (Set.Ioc 0 1) volume› ‹IntegrableOn (fun t:ℝ=> t*Real.exp (-t)*|log t|) (Set.Ioi 1) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun (fun x hx=> by ring) measurableSet_Ioi;
            have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)*Real.exp (-t)) (Set.Ioi 0):=by
              have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)*Real.exp (-t)) (Set.Ioc 0 1):=by
                have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)) (Set.Ioc 0 1):=by
                  have h_integrable:∫ t in Set.Ioc 0 1,abs (Real.log t)=1:=by
                    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=> abs_of_nonpos (Real.log_nonpos hx.1.le hx.2),← intervalIntegral.integral_of_le] <;> norm_num;
                  exact (by contrapose! h_integrable; rw [MeasureTheory.integral_undef h_integrable] ; norm_num);
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul (h_integrable.aestronglyMeasurable) (Continuous.aestronglyMeasurable (by continuity));
                · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht using by simpa [abs_mul] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le) <| abs_nonneg <| Real.log t;
              have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> abs (Real.log t)*Real.exp (-t)) (Set.Ioi 1):=by
                have h_integrable:MeasureTheory.IntegrableOn (fun t:ℝ=> t*Real.exp (-t)) (Set.Ioi 1):=by
                  have:=@integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set (by exact (by exact (by exact (by exact (by exact (by exact by contrapose! this; rw [MeasureTheory.integral_undef this] ; norm_num)))))) (Set.Ioi_subset_Ioi zero_le_one);
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable (by exact Measurable.mul (Real.measurable_log.norm) (Real.continuous_exp.measurable.comp measurable_neg));
                · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht using by rw [Real.norm_of_nonneg (by positivity)] ; exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (Real.log_nonneg ht.out.le)] ; exact le_trans (Real.log_le_sub_one_of_pos (by linarith [ht.out])) (by linarith [ht.out])) (by positivity) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn (fun t:ℝ=> |Real.log t| *Real.exp (-t)) (Set.Ioc 0 1) volume› ‹IntegrableOn (fun t:ℝ=> |Real.log t| *Real.exp (-t)) (Set.Ioi 1) volume› using 1 ; norm_num;
            simp_all+decide [mul_add];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t=> |Real.log t| *Real.exp (-t)*(t+1);
          · filter_upwards [self_mem_nhdsWithin] with n hn using Measurable.aestronglyMeasurable (by exact Measurable.mul (Measurable.div_const (by exact Measurable.sub (measurable_id.pow_const _) measurable_const) _) (Real.continuous_exp.measurable.comp measurable_neg));
          · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh using Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioi) fun t ht=> h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [div_eq_inv_mul,Real.rpow_def_of_pos ht] using HasDerivAt.tendsto_slope_zero_right (HasDerivAt.sub (HasDerivAt.exp (HasDerivAt.const_mul (Real.log t) (hasDerivAt_id 0))) (hasDerivAt_const 0 1));
        have h_deriv:Filter.Tendsto (fun h=> (Real.Gamma (1+h) - Real.Gamma 1)/h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)):=by
          have h_deriv:HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1:=by
            exact DifferentiableAt.hasDerivAt (Real.differentiableAt_Gamma fun m=> by linarith);
          simpa [div_eq_inv_mul] using h_deriv.tendsto_slope_zero_right;
        have h_gamma_def:∀ h > 0,(Real.Gamma (1+h) - Real.Gamma 1)/h=∫ t in Set.Ioi 0,(t^h - 1)/h*Real.exp (-t):=by
          intro h hh; rw [h_def (1+h) (by linarith),h_def 1 zero_lt_one] ; simp+decide [sub_mul,div_mul_eq_mul_div,MeasureTheory.integral_div] ;
          rw [MeasureTheory.integral_sub] <;> norm_num [integral_exp_Iic];
          · have:=@integral_rpow_mul_exp_neg_rpow 1;
            exact (by have:=@this h (by norm_num) (by linarith) ; exact (by contrapose! this; rw [MeasureTheory.integral_undef (by aesop)] ; positivity));
          · exact MeasureTheory.integrable_of_integral_eq_one (by simpa using integral_exp_neg_Ioi_zero);
        simpa [mul_assoc,mul_comm,mul_left_comm] using tendsto_nhds_unique h_deriv (h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx=> h_gamma_def x hx ▸ rfl);
      aesop;
    rw [← h_gamma_deriv,Real.eulerMascheroniConstant_eq_neg_deriv];
  have h_split:∫ t in Set.Ioi 0,Real.exp (-t)*Real.log t=(∫ t in Set.Ioc 0 1,Real.exp (-t)*Real.log t)+(∫ t in Set.Ioi 1,Real.exp (-t)*Real.log t):=by
    rw [← MeasureTheory.setIntegral_union] <;> norm_num;
    · have h_integrable:MeasureTheory.IntegrableOn (fun t=> Real.log t) (Set.Ioc 0 1):=by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one];
        norm_num+zetaDelta at*;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by continuity)) h_integrable.aestronglyMeasurable;
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx using by rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _ |> le_of_lt)] ; exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr <| by linarith [hx.1,hx.2]) ;
    ·
      have h_conv:MeasureTheory.IntegrableOn (fun t:ℝ=> Real.exp (-t)*t) (Set.Ioi 1):=by
        have h_integrable:∫ t in Set.Ioi 0,Real.exp (-t)*t=Real.Gamma 2:=by
          rw [Real.Gamma_eq_integral] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set (by exact (by contrapose! h_integrable; rw [MeasureTheory.integral_undef h_integrable] ; positivity)) (Set.Ioi_subset_Ioi zero_le_one);
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable (fun t ht=> ContinuousAt.continuousWithinAt (by exact ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.neg)) (Real.continuousAt_log (by linarith [ht.out])))) measurableSet_Ioi;
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht using by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _ |> le_of_lt) (Real.log_nonneg ht.out.le))] ; exact mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht.out)) (by linarith)) (Real.exp_pos _ |> le_of_lt) ;
  have h_log_zero_one:∫ t in Set.Ioc 0 1,Real.exp (-t)*Real.log t=-∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t)/s:=by
    have h_log_zero_one:∀ t∈Set.Ioc 0 1,Real.log t=-∫ s in t..1,1/s:=by
      intro t ht; rw [integral_one_div_of_pos] <;> aesop;
    rw [← MeasureTheory.integral_neg] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=> by rw [h_log_zero_one x hx] ; simp+decide [div_eq_mul_inv,mul_comm] ;
  have h_fubini:∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t)/s=∫ s in Set.Ioc 0 1,∫ t in Set.Ioc 0 s,Real.exp (-t)/s:=by
    have h_fubini:∫ t in Set.Ioc 0 1,∫ s in t..1,Real.exp (-t)/s=∫ t in Set.Ioc 0 1,∫ s in Set.Ioc 0 1,(if t≤ s then Real.exp (-t)/s else 0):=by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht=> _;
      rw [← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
      rw [intervalIntegral.integral_of_le ht.2];
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc,← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
      grind;
    rw [h_fubini,← MeasureTheory.integral_integral_swap];
    · norm_num [← MeasureTheory.integral_indicator,Set.indicator_apply];
      grind+splitImp;
    · rw [MeasureTheory.integrable_prod_iff];
      · field_simp;
        constructor;
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc (by exact Continuous.div_const (Real.continuous_exp.comp <| ContinuousNeg.continuous_neg) _);
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x=> ∫ y in Set.Ioc 0 x,Real.exp (-y)/x;
          ·
            have h_inner:∀ x∈Set.Ioc 0 1,∫ y in Set.Ioc 0 x,Real.exp (-y)/x=(1 - Real.exp (-x))/x:=by
              intro x hx; rw [← intervalIntegral.integral_of_le hx.1.le] ; norm_num [intervalIntegral.integral_comp_neg] ;
            rw [MeasureTheory.integrable_congr (Filter.eventuallyEq_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun x hx=> h_inner x hx)];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x=> 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable (fun x hx=> ContinuousAt.continuousWithinAt (by exact ContinuousAt.div (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (ContinuousAt.neg continuousAt_id))) continuousAt_id (ne_of_gt hx.1))) measurableSet_Ioc;
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx using by rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [hx.1,hx.2]) hx.1.le)] ; exact div_le_one_of_le₀ (by linarith [hx.1,hx.2,Real.add_one_le_exp (-x)]) hx.1.le;
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx;
            rw [← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
            congr with y ; split_ifs <;> norm_num;
            · rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hx.1.le)];
            · grind+revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable (by exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by exact Measurable.div (Real.continuous_exp.measurable.comp (measurable_neg.comp measurable_snd)) measurable_fst) measurable_const);
  have h_log_one_infty:∫ t in Set.Ioi 1,Real.exp (-t)*Real.log t=∫ t in Set.Ioi 1,∫ s in (1:ℝ)..t,Real.exp (-t)/s:=by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=> _;
    norm_num [div_eq_mul_inv,ht.out.le];
  have h_fubini_one_infty:∫ t in Set.Ioi 1,∫ s in (1:ℝ)..t,Real.exp (-t)/s=∫ s in Set.Ioi 1,∫ t in Set.Ioi s,Real.exp (-t)/s:=by
    have h_fubini_one_infty:∫ t in Set.Ioi 1,∫ s in (1:ℝ)..t,Real.exp (-t)/s=∫ s in Set.Ioi 1,∫ t in Set.Ioi 1,Real.exp (-t)/s*(if s≤t then 1 else 0):=by
      rw [← MeasureTheory.integral_integral_swap];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht=> _;
        rw [intervalIntegral.integral_of_le ht.out.le,← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
        rw [← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
        simp only [← ite_and];
      · rw [MeasureTheory.integrable_prod_iff];
        · constructor;
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht;
            have h_integrable:MeasureTheory.IntegrableOn (fun y=> Real.exp (-t)/y) (Set.Ioc 1 t):=by
              exact ContinuousOn.integrableOn_Icc (by exact continuousOn_of_forall_continuousAt fun x hx=> ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [hx.1]) |> fun h=> h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [← MeasureTheory.integrable_indicator_iff (measurableSet_Ioc)] at h_integrable;
            rw [MeasureTheory.integrable_congr];
            convert h_integrable.restrict;
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy using by rw [Set.indicator_apply] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x=> ∫ y in Set.Ioc 1 x,Real.exp (-x)/y;
            ·
              have h_inner:∀ x∈Set.Ioi 1,∫ y in Set.Ioc 1 x,Real.exp (-x)/y=Real.exp (-x)*Real.log x:=by
                intro x hx; rw [← intervalIntegral.integral_of_le hx.out.le] ; norm_num [div_eq_mul_inv,hx.out.le] ;
              rw [MeasureTheory.integrable_congr (Filter.eventuallyEq_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioi) h_inner)];
              have h_integrable:MeasureTheory.IntegrableOn (fun x=> Real.exp (-x)*x) (Set.Ioi 1):=by
                have h_integrable:MeasureTheory.IntegrableOn (fun x=> Real.exp (-x)*x) (Set.Ioi 0):=by
                  have h_integrable:∫ x in Set.Ioi 0,Real.exp (-x)*x=Real.Gamma 2:=by
                    rw [Real.Gamma_eq_integral] <;> norm_num;
                  exact (by contrapose! h_integrable; rw [MeasureTheory.integral_undef h_integrable] ; positivity);
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by continuity)) (Real.measurable_log.aestronglyMeasurable);
              · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx using by rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _ |> le_of_lt) (Real.log_nonneg hx.out.le))] ; exact mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos (zero_lt_one.trans hx.out)) (by linarith)) (Real.exp_pos _ |> le_of_lt) ;
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx;
              rw [← MeasureTheory.integral_indicator,← MeasureTheory.integral_indicator] <;> norm_num [Set.indicator];
              congr with y ; split_ifs <;> norm_num;
              · rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (by linarith))];
              · linarith;
              · grind+revert;
              · grind+qlia;
        · exact Measurable.aestronglyMeasurable (by exact Measurable.mul (by exact Measurable.mul (Real.continuous_exp.measurable.comp (measurable_neg.comp measurable_fst)) (measurable_snd.inv)) (by exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const));
    rw [h_fubini_one_infty];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs=> _;
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioi),← MeasureTheory.integral_indicator (measurableSet_Ioi)];
    simp+decide [Set.indicator];
    rw [← MeasureTheory.integral_congr_ae];
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp (MeasureTheory.measure_singleton s)] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [hs.out] ;
  simp_all+decide [div_eq_mul_inv,← intervalIntegral.integral_of_le zero_le_one];
  rw [intervalIntegral.integral_of_le zero_le_one] ; norm_num [MeasureTheory.integral_mul_const,integral_exp_neg_Ioi] ; ring_nf;
  norm_num [integral_exp_Iic,← intervalIntegral.integral_of_le zero_le_one] ; ring_nf;
  rw [intervalIntegral.integral_of_le zero_le_one] ; rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx=> by rw [← intervalIntegral.integral_of_le hx.1.le]] ; norm_num [intervalIntegral.integral_comp_neg] ; ring_nf;
  rw [intervalIntegral.integral_of_le zero_le_one]
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
open scoped Interval
namespace ErdosAverageCertificates
noncomputable section
theorem exponentialIntegral_log_limit:
    Tendsto
      (fun s:ℝ↦Real.log s+
        ∫ t in Set.Ioi s,Real.exp (-t)/t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)):=by
  have hbase:=tendsto_integral_one_sub_exp_neg_div
  have htail:Tendsto
      (fun _s:ℝ↦∫ t in Set.Ioi (1:ℝ),Real.exp (-t)/t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1:ℝ),Real.exp (-t)/t)):=
    tendsto_const_nhds
  have hlim:=hbase.neg.add htail
  have htarget:
      -(∫ t in (0:ℝ)..1,(1 - Real.exp (-t))/t)+
          ∫ t in Set.Ioi (1:ℝ),Real.exp (-t)/t=
        -Real.eulerMascheroniConstant:=by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs:0 < s:=hs0
  have hsle:s≤1:=hs1.le
  have hfinite:IntervalIntegrable
      (fun t:ℝ↦Real.exp (-t)/t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht':=Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t≠0
        linarith
      · change t≠0
        linarith
  have hone:IntervalIntegrable (fun t:ℝ↦1/t) volume s 1:=by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht':=Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t≠0
      linarith
    · change t≠0
      linarith
  have hsplitSet:Set.Ioi s=Set.Ioc s 1 ∪ Set.Ioi 1:=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj:Disjoint (Set.Ioc s 1) (Set.Ioi 1):=
    Set.Ioc_disjoint_Ioi_same
  have htailInt:IntegrableOn
      (fun t:ℝ↦Real.exp (-t)/t) (Set.Ioi 1):=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn:IntegrableOn
      (fun t:ℝ↦Real.exp (-t)/t) (Set.Ioc s 1):=by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet,setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog:(∫ t in s..1,(1:ℝ)/t)=-Real.log s:=by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub:
      (∫ t in s..1,(1 - Real.exp (-t))/t)=
        (∫ t in s..1,(1:ℝ)/t) -
          ∫ t in s..1,Real.exp (-t)/t:=by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub,hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring
theorem exponentialIntegral_exp_limit:
    Tendsto
      (fun s:ℝ↦s*Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t)/t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
  have h:=(continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s+
      ∫ t in Set.Ioi s,Real.exp (-t)/t)=_
  rw [Real.exp_add,Real.exp_log hs]
theorem laplace_final_value_of_tendsto
    (f:ℝ→ℝ) (L C:ℝ)
    (hf:Measurable f) (hC:0≤C)
    (hbound:∀ u:ℝ,1≤u→|f u|≤C)
    (hlim:Tendsto f atTop (nhds L)):
    Tendsto
      (fun s:ℝ↦s*∫ u in Set.Ioi 1,f u*Real.exp (-s*u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L):=by
  let F:ℝ→ℝ→ℝ:=fun s t↦
    (Set.Ioi s).indicator (fun t↦f (t/s)*Real.exp (-t)) t
  let G:ℝ→ℝ:=fun t↦
    (Set.Ioi (0:ℝ)).indicator (fun t↦L*Real.exp (-t)) t
  let B:ℝ→ℝ:=fun t↦
    (Set.Ioi (0:ℝ)).indicator (fun t↦C*Real.exp (-t)) t
  have hBint:Integrable B:=by
    have hexp:IntegrableOn (fun t:ℝ↦Real.exp (-t)) (Set.Ioi 0):=
      integrableOn_exp_neg_Ioi 0
    have hmul:IntegrableOn (fun t:ℝ↦C*Real.exp (-t)) (Set.Ioi 0):=
      hexp.const_mul C
    simpa [B,integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas:∀ᶠ s:ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0:s≠0:=ne_of_gt hs
    have hcomp:Measurable (fun t:ℝ↦f (t/s)):=
      hf.comp (measurable_id.div_const s)
    have hprod:Measurable (fun t:ℝ↦
        f (t/s)*Real.exp (-t)):=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound:∀ᶠ s:ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t:ℝ,‖F s t‖≤B t:=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst:s < t
    · have hs0:0 < s:=hs
      have ht0:0 < t:=hs0.trans hst
      have hratio:1≤t/s:=by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC:=hbound (t/s) hratio
      have hstmem:t∈Set.Ioi s:=hst
      have htmem:t∈Set.Ioi (0:ℝ):=ht0
      change ‖(Set.Ioi s).indicator
          (fun v↦f (v/s)*Real.exp (-v)) t‖≤
        (Set.Ioi 0).indicator (fun v↦C*Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem,Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot:t ∉ Set.Ioi s:=hst
      change ‖(Set.Ioi s).indicator
          (fun v↦f (v/s)*Real.exp (-v)) t‖≤
        (Set.Ioi 0).indicator (fun v↦C*Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot,norm_zero]
      by_cases ht0:0 < t
      · have htmem:t∈Set.Ioi (0:ℝ):=ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem:t ∉ Set.Ioi (0:ℝ):=ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim:∀ᵐ t:ℝ,
      Tendsto (fun s:ℝ↦F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)):=by
    filter_upwards with t
    by_cases ht:0 < t
    · have hevent:∀ᶠ s:ℝ in nhdsWithin 0 (Set.Ioi 0),s < t:=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio:Tendsto (fun s:ℝ↦t/s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop:=by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart:=hlim.comp hratio
      have hconst:Tendsto (fun _s:ℝ↦Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))):=
        tendsto_const_nhds
      have hprod:=hfpart.mul hconst
      have hprod':Tendsto
          (fun s:ℝ↦f (t/s)*Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L*Real.exp (-t))):=hprod
      have hG:G t=L*Real.exp (-t):=by simp [G,ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F,hst]
    · have ht0:t≤0:=le_of_not_gt ht
      have hevent:∀ᶠ s:ℝ in nhdsWithin 0 (Set.Ioi 0),0 < s:=
        self_mem_nhdsWithin
      have hzero:Tendsto (fun _s:ℝ↦(0:ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=tendsto_const_nhds
      have hzero':G t=0:=by simp [G,ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot:¬s < t:=by linarith
      simp [F,hnot]
  have hint:=MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint:(∫ t:ℝ,G t)=L:=by
    have hGset:(∫ t:ℝ,G t)=
        ∫ t in Set.Ioi (0:ℝ),L*Real.exp (-t):=by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset,integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0:0 < s:=hs
  have hsne:s≠0:=hs0.ne'
  have hscale:=integral_comp_mul_left_Ioi
    (fun t:ℝ↦f (t/s)*Real.exp (-t)) 1 hs0
  have hscale':
      (∫ u in Set.Ioi (1:ℝ),f u*Real.exp (-s*u))=
        s⁻¹*∫ t in Set.Ioi s,f (t/s)*Real.exp (-t):=by
    simpa [hsne,smul_eq_mul] using hscale
  have hFset:(∫ t:ℝ,F s t)=
      ∫ t in Set.Ioi s,f (t/s)*Real.exp (-t):=by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open Real Set MeasureTheory Filter Topology
namespace ErdosAverageCertificates
noncomputable section
theorem laplace_ode_solution
    {F:ℝ→ℝ}
    (hF:DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos:∀ s:ℝ,0 < s→0 < 1+F s)
    (hode:∀ s:ℝ,0 < s→
      s*deriv F s+Real.exp (-s)*(1+F s)=0)
    (hinfty:Tendsto F atTop (nhds 0)):
    ∀ s:ℝ,0 < s→
      1+F s=Real.exp
        (∫ t in Set.Ioi s,Real.exp (-t)/t):=by
  intro s hs
  have hlogDeriv:∀ x∈Set.Ici s,
      HasDerivAt (fun y:ℝ↦Real.log (1+F y))
        (-Real.exp (-x)/x) x:=by
    intro x hx
    have hx0:0 < x:=lt_of_lt_of_le hs hx
    have hFx:DifferentiableAt ℝ F x:=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner:HasDerivAt (fun y:ℝ↦1+F y) (deriv F x) x:=
      hFx.hasDerivAt.const_add 1
    have hlog:=(Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne:x≠0:=hx0.ne'
    have hHne:1+F x≠0:=(hpos x hx0).ne'
    have hratio:(1+F x)⁻¹*deriv F x=-Real.exp (-x)/x:=by
      rw [inv_mul_eq_div]
      field_simp [hxne,hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim:Tendsto (fun x:ℝ↦Real.log (1+F x))
      atTop (nhds 0):=by
    have hinner:Tendsto (fun x:ℝ↦1+F x) atTop (nhds 1):=by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x:ℝ↦1+F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg:∀ x∈Set.Ioi s,-Real.exp (-x)/x≤0:=by
    intro x hx
    have hx0:0 < x:=hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint:=MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq:Real.log (1+F s)=
      ∫ t in Set.Ioi s,Real.exp (-t)/t:=by
    have hrewrite:(fun x:ℝ↦-Real.exp (-x)/x)=
        fun x:ℝ↦-(Real.exp (-x)/x):=by
      funext x
      ring
    rw [hrewrite,integral_neg] at hint
    linarith
  rw [← hlogEq,Real.exp_log (hpos s hs)]
end
end ErdosAverageCertificates
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.DelayConstruction
open MeasureTheory Filter
open scoped Topology
noncomputable def kernel (f:ℝ→ℝ) (t:ℝ):ℝ:=f (t - 1)/max 1 t
theorem kernel_continuous {f:ℝ→ℝ} (hf:Continuous f):Continuous (kernel f):=by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1:ℝ) t≠0
  have h:=le_max_left (1:ℝ) t
  linarith
noncomputable def stepApprox (σ:ℝ):ℕ→ℝ→ℝ
  | 0=> fun _=> 1
  | n+1=> fun u=> 1+σ*∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t
theorem stepApprox_continuous (σ:ℝ) (n:ℕ):Continuous (stepApprox σ n):=by
  induction n with
  | zero=> exact continuous_const
  | succ n ih=>
      have hk:=kernel_continuous ih
      have hInt:Continuous (fun u:ℝ=> ∫ t in (1:ℝ)..u,kernel (stepApprox σ n) t):=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))
theorem stepApprox_succ_stable (σ:ℝ) (n:ℕ) {u:ℝ} (hu:u≤(n:ℝ)+1):
    stepApprox σ (n+1) u=stepApprox σ n u:=by
  induction n generalizing u with
  | zero=> simp only [Nat.cast_zero,zero_add] at hu; simp [stepApprox,max_eq_left hu]
  | succ n ih=>
      change 1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ (n+1)) t)=
        1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t)
      apply congrArg (fun I:ℝ=> 1+σ*I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1:ℝ) u)] at ht
      have hmax:max 1 u≤(n:ℝ)+2:=by
        apply max_le
        · have hn0:=Nat.cast_nonneg (α:=ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound:t - 1≤(n:ℝ)+1:=by linarith [ht.2]
      unfold kernel
      rw [ih htbound]
theorem stepApprox_stable (σ:ℝ) {n m:ℕ} (hnm:n≤ m) {u:ℝ}
    (hu:u≤(n:ℝ)+1):stepApprox σ m u=stepApprox σ n u:=by
  induction m,hnm using Nat.le_induction with
  | base=> rfl
  | succ m hm ih=>
      rw [stepApprox_succ_stable σ m,ih]
      have hcast:(n:ℝ)≤ m:=by exact_mod_cast hm
      linarith
noncomputable def delay (σ u:ℝ):ℝ:=stepApprox σ ⌈u⌉₊ u
theorem delay_eq_stepApprox (σ:ℝ) (n:ℕ) {u:ℝ} (hu:u≤(n:ℝ)+1):
    delay σ u=stepApprox σ n u:=by
  unfold delay
  have hceil:u≤(⌈u⌉₊:ℝ)+1:=by have h:=Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm
theorem delay_continuous (σ:ℝ):Continuous (delay σ):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n:=⌈u⌉₊+1
  have hu:u < (n:ℝ)+1:=by have h:=Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq:delay σ=ᶠ[𝓝 u] stepApprox σ n:=by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt
theorem delay_initial (σ:ℝ) {u:ℝ} (hu:u≤1):delay σ u=1:=by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl
theorem delay_integral (σ u:ℝ):
    delay σ u=1+σ*∫ t in (1:ℝ)..max 1 u,kernel (delay σ) t:=by
  let n:=⌈u⌉₊
  have hu:u≤(n:ℝ):=Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n+1) (by push_cast; linarith)]
  change 1+σ*(∫ t in (1:ℝ)..max 1 u,kernel (stepApprox σ n) t)=_
  apply congrArg (fun I:ℝ=> 1+σ*I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1:ℝ) u)] at ht
  have hmax:max 1 u≤(n:ℝ)+1:=max_le (by have hn0:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by linarith)
  have htbound:t - 1≤(n:ℝ)+1:=by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]
theorem delay_integral_of_one_le (σ:ℝ) {u:ℝ} (hu:1≤u):
    delay σ u=1+σ*∫ t in (1:ℝ)..u,delay σ (t - 1)/t:=by
  rw [delay_integral σ u,max_eq_right hu]
  apply congrArg (fun I:ℝ=> 1+σ*I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel,max_eq_right ht.1]
theorem delay_hasDerivAt (σ:ℝ) {u:ℝ} (hu:1 < u):
    HasDerivAt (delay σ) (σ*delay σ (u - 1)/u) u:=by
  have hk:=kernel_continuous (delay_continuous σ)
  have hInt:=intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim:=(hInt.const_mul σ).const_add 1
  have heq:delay σ=ᶠ[𝓝 u] (fun x=> 1+σ*∫ t in (1:ℝ)..x,kernel (delay σ) t):=by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x,max_eq_right hx.le]
  have hD:=hPrim.congr_of_eventuallyEq heq
  simpa only [kernel,max_eq_right hu.le,mul_div_assoc] using hD
end NumberTheoryLean.DelayConstruction
end
section
namespace NumberTheoryLean.DelayUniqueness
theorem shifted_unique_upto (σ:ℝ) (F G:ℝ→ℝ)
    (hFinit:∀ u:ℝ,1≤u→u≤2→F u=1)
    (hGinit:∀ u:ℝ,1≤u→u≤2→G u=1)
    (hFrec:∀ u:ℝ,2 < u→F u=1+σ*∫ t in (1:ℝ)..u - 1,F t/t)
    (hGrec:∀ u:ℝ,2 < u→G u=1+σ*∫ t in (1:ℝ)..u - 1,G t/t)
    (n:ℕ):∀ u:ℝ,1≤u→u≤(n:ℝ)+2→F u=G u:=by
  induction n with
  | zero=>
      intro u hu1 hu2
      have hu:u≤2:=by simpa only [Nat.cast_zero,zero_add] using hu2
      rw [hFinit u hu1 hu,hGinit u hu1 hu]
  | succ n ih=>
      intro u hu1 hun
      by_cases hu2:u≤2
      · rw [hFinit u hu1 hu2,hGinit u hu1 hu2]
      · have hu:2 < u:=lt_of_not_ge hu2
        rw [hFrec u hu,hGrec u hu]
        apply congrArg (fun I:ℝ=> 1+σ*I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] at ht
        change F t/t=G t/t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]
theorem shifted_unique (σ:ℝ) (F G:ℝ→ℝ)
    (hFinit:∀ u:ℝ,1≤u→u≤2→F u=1)
    (hGinit:∀ u:ℝ,1≤u→u≤2→G u=1)
    (hFrec:∀ u:ℝ,2 < u→F u=1+σ*∫ t in (1:ℝ)..u - 1,F t/t)
    (hGrec:∀ u:ℝ,2 < u→G u=1+σ*∫ t in (1:ℝ)..u - 1,G t/t)
    {u:ℝ} (hu:1≤u):F u=G u:=by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h:=Nat.le_ceil u
  linarith
end NumberTheoryLean.DelayUniqueness
end
section
namespace NumberTheoryLean.Dickman
open MeasureTheory Filter
open scoped Topology
noncomputable def rho:ℝ→ℝ:=DelayConstruction.delay (-1)
theorem rho_continuous:Continuous rho:=DelayConstruction.delay_continuous (-1)
theorem rho_initial {u:ℝ} (hu:u≤1):rho u=1:=DelayConstruction.delay_initial (-1) hu
theorem rho_hasDerivAt {u:ℝ} (hu:1 < u):
    HasDerivAt rho (-rho (u - 1)/u) u:=by
  simpa only [rho,neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu
theorem rho_integral {u:ℝ} (hu:1≤u):
    rho u=1 - ∫ t in (1:ℝ)..u,rho (t - 1)/t:=by
  simpa only [rho,neg_one_mul,sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu
theorem rho_first_interval {u:ℝ} (hu1:1≤u) (hu2:u≤2):rho u=1 - Real.log u:=by
  rw [rho_integral hu1]
  have hInt:(∫ t in (1:ℝ)..u,rho (t - 1)/t)=∫ t in (1:ℝ)..u,1/t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1)/t=1/t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt,integral_one_div_of_pos (by norm_num) (by linarith),div_one]
noncomputable def primitive (u:ℝ):ℝ:=∫ t in (0:ℝ)..u,rho t
theorem primitive_continuous:Continuous primitive:=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous
theorem primitive_hasDerivAt (u:ℝ):HasDerivAt primitive (rho u) u:=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt
noncomputable def identityDifference (u:ℝ):ℝ:=u*rho u - (primitive u - primitive (u - 1))
theorem identityDifference_continuous:Continuous identityDifference:=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))
theorem identityDifference_hasDerivAt {u:ℝ} (hu:1 < u):
    HasDerivAt identityDifference 0 u:=by
  have hProd:=(hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift:=(primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff:=hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue:(1*rho u+id u*(-rho (u - 1)/u) - (rho u - rho (u - 1)*1))=0:=by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1
theorem identityDifference_one:identityDifference 1=0:=by
  have hp1:primitive 1=1:=by
    unfold primitive
    calc
      (∫ t in (0:ℝ)..1,rho t)=∫ _t in (0:ℝ)..1,(1:ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num:(0:ℝ)≤1)] at ht
        exact rho_initial ht.2
      _=1:=by simp
  have hp0:primitive 0=0:=by simp [primitive]
  simp only [identityDifference,rho_initial (le_refl 1),one_mul,sub_self,hp1,hp0,sub_zero]
theorem rho_unit_integral {u:ℝ} (hu:1≤u):
    u*rho u=∫ t in u - 1..u,rho t:=by
  have hzero:identityDifference u=0:=by
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx=> identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=> (0:ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero,identityDifference_one,sub_zero] using hFTC.symm
  have hInt:=intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ:=volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  change primitive (u - 1)+(∫ t in u - 1..u,rho t)=primitive u at hInt
  unfold identityDifference at hzero
  linarith
theorem rho_antitone_segment (b:ℝ)
    (hprev:∀ t:ℝ,0≤t→t≤b - 1→0≤ rho t):AntitoneOn rho (Set.Icc 1 b):=by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])
theorem rho_nonneg_upto (n:ℕ):∀ u:ℝ,0≤u→u≤(n:ℝ)+1→0≤ rho u:=by
  induction n with
  | zero=>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero,zero_add] using hu)]
      norm_num
  | succ n ih=>
      intro u hu0 hu
      have hub:u≤(n:ℝ)+2:=by push_cast at hu; linarith
      have hmono:AntitoneOn rho (Set.Icc 1 ((n:ℝ)+2)):=
        rho_antitone_segment _ (fun t ht0 htb=> ih t ht0 (by linarith))
      by_cases hu1:u≤1
      · rw [rho_initial hu1]; norm_num
      · have hu1':1 < u:=lt_of_not_ge hu1
        have hpoint:∀ t∈Set.Icc (u - 1) u,rho u≤ rho t:=by
          intro t ht
          by_cases ht1:1≤t
          · exact hmono ⟨ht1,ht.2.trans hub⟩ ⟨hu1'.le,hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h:=hmono ⟨le_rfl,by linarith⟩ ⟨hu1'.le,hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint:=intervalIntegral.integral_mono_on (by linarith:u - 1≤u)
          (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=> rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u) hpoint
        have hconst:(∫ _t in u - 1..u,rho u)=rho u:=by simp
        rw [hconst,← rho_unit_integral hu1'.le] at hint
        have hprod:0≤(u - 1)*rho u:=by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)
theorem rho_nonneg (u:ℝ):0≤ rho u:=by
  by_cases hu:u≤1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h:=Nat.le_ceil u
    linarith
theorem rho_antitone:Antitone rho:=by
  intro x y hxy
  by_cases hy:y≤1
  · rw [rho_initial hy,rho_initial (hxy.trans hy)]
  · have hy1:1 < y:=lt_of_not_ge hy
    have hmono:=rho_antitone_segment y (fun t _ _=> rho_nonneg t)
    by_cases hx:x≤1
    · rw [rho_initial hx]
      have h:=hmono ⟨le_rfl,hy1.le⟩ ⟨hy1.le,le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx,hxy⟩ ⟨hy1.le,le_rfl⟩ hxy
theorem rho_half_step {u:ℝ} (hu:1≤u):rho (u - 1/2)≤2*u*rho u:=by
  have hconst:=intervalIntegral.integral_mono_on (by linarith:u - 1≤u - 1/2)
    (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=> rho (u - 1/2)) volume (u - 1) (u - 1/2))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) (u - 1/2))
    (fun t ht=> rho_antitone ht.2)
  have hvalue:(∫ _t in u - 1..u - 1/2,rho (u - 1/2))=(1/2:ℝ)*rho (u - 1/2):=by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub:=intervalIntegral.integral_mono_interval (μ:=volume)
    (a:=u - 1) (b:=u - 1/2) (c:=u - 1) (d:=u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t=> rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith
theorem rho_lower_comparison {u:ℝ} (hu:2≤u):rho (u - 1)≤4*u ^ 2*rho u:=by
  have h1:=rho_half_step (u:=u) (by linarith)
  have h2:=rho_half_step (u:=u - 1/2) (by linarith)
  have harg:u - 1/2 - 1/2=u - 1:=by ring
  rw [harg] at h2
  calc
    rho (u - 1)≤2*(u - 1/2)*rho (u - 1/2):=h2
    _≤2*(u - 1/2)*(2*u*rho u):=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _=(4*u*(u - 1/2))*rho u:=by ring
    _≤4*u ^ 2*rho u:=mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)
theorem rho_pos_initial {u:ℝ} (hu:u≤2):0 < rho u:=by
  by_cases hu1:u≤1
  · rw [rho_initial hu1]; norm_num
  · have hu1':1 < u:=lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2:Real.log 2 < 1:=by
      have h:=Real.log_lt_log (by norm_num:(0:ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu:=Real.log_le_log (show 0 < u by linarith) hu
    linarith
theorem rho_pos_upto (n:ℕ):∀ u:ℝ,u≤(n:ℝ)+2→0 < rho u:=by
  induction n with
  | zero=> intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero,zero_add] using hu)
  | succ n ih=>
      intro u hu
      by_cases hu2:u≤2
      · exact rho_pos_initial hu2
      · have hu2':2 < u:=lt_of_not_ge hu2
        have hprev:0 < rho (u - 1):=ih (u - 1) (by push_cast at hu; linarith)
        have hbound:=rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos:rho u≤0:=le_of_not_gt hnot
        have hprod:=mul_nonpos_of_nonneg_of_nonpos (show 0≤4*u ^ 2 by positivity) hnonpos
        linarith
theorem rho_pos (u:ℝ):0 < rho u:=by
  apply rho_pos_upto ⌈u⌉₊ u
  have h:=Nat.le_ceil u
  linarith
theorem rho_upper_comparison {u:ℝ} (hu:1≤u):u*rho u≤ rho (u - 1):=by
  have hInt:=intervalIntegral.integral_mono_on (by linarith:u - 1≤u)
    (rho_continuous.intervalIntegrable (μ:=volume) (u - 1) u)
    (intervalIntegrable_const:IntervalIntegrable (fun _:ℝ=> rho (u - 1)) volume (u - 1) u)
    (fun t ht=> rho_antitone ht.1)
  have hconst:(∫ _t in u - 1..u,rho (u - 1))=rho (u - 1):=by simp
  rw [hconst,← rho_unit_integral hu] at hInt
  exact hInt
end NumberTheoryLean.Dickman
end
section
namespace NumberTheoryLean.DickmanDecay
open MeasureTheory Filter
open scoped Topology
open Dickman
theorem rho_tendsto_zero:Tendsto rho atTop (𝓝 0):=by
  refine squeeze_zero' (Eventually.of_forall rho_nonneg) ?_
    ((tendsto_const_nhds (x:=rho 0)).div_atTop (tendsto_id:Tendsto (fun u:ℝ=> u) atTop atTop))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  rw [le_div_iff₀ (by change 0 < u; linarith),mul_comm]
  exact (rho_upper_comparison hu).trans (rho_antitone (by linarith))
end NumberTheoryLean.DickmanDecay
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.LinearSieveFunctions
open MeasureTheory Filter
open scoped Topology
noncomputable def plus:ℝ→ℝ:=DelayConstruction.delay 1
theorem plus_continuous:Continuous plus:=DelayConstruction.delay_continuous 1
theorem plus_initial {u:ℝ} (hu:u≤1):plus u=1:=DelayConstruction.delay_initial 1 hu
noncomputable def f (A s:ℝ):ℝ:=
  if s≤2 then 0 else A*(plus (s - 1) - Dickman.rho (s - 1))/(2*s)
noncomputable def F (A s:ℝ):ℝ:=
  A*(plus (s - 1)+Dickman.rho (s - 1))/(2*s)
theorem f_initial (A:ℝ) {s:ℝ} (hs:s≤2):f A s=0:=by simp only [f,if_pos hs]
theorem f_eq_difference (A s:ℝ):
    f A s=A*(plus (s - 1) - Dickman.rho (s - 1))/(2*s):=by
  by_cases hs:s≤2
  · rw [f_initial A hs,plus_initial (by linarith),Dickman.rho_initial (by linarith)]
    simp
  · simp only [f,if_neg hs]
theorem plus_add_rho_initial {u:ℝ} (hu:u≤2):plus u+Dickman.rho u=2:=by
  change DelayConstruction.delay 1 u+DelayConstruction.delay (-1) u=2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox,DelayConstruction.kernel,one_mul,neg_one_mul]
  ring
theorem mass_f (A:ℝ) {s:ℝ} (hs:s≠0):
    s*f A s=(A/2)*(plus (s - 1) - Dickman.rho (s - 1)):=by
  rw [f_eq_difference]
  field_simp
theorem mass_F (A:ℝ) {s:ℝ} (hs:s≠0):
    s*F A s=(A/2)*(plus (s - 1)+Dickman.rho (s - 1)):=by
  unfold F
  field_simp
theorem F_initial (A:ℝ) {s:ℝ} (hs0:0 < s) (hs3:s≤3):F A s=A/s:=by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp
theorem f_continuousAt_of_ne_zero (A:ℝ) {s:ℝ} (hs:s≠0):ContinuousAt (f A) s:=by
  have hnum:Continuous (fun x:ℝ=> A*(plus (x - 1) - Dickman.rho (x - 1))):=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw:ContinuousAt (fun x:ℝ=> A*(plus (x - 1) - Dickman.rho (x - 1))/(2*x)) s:=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw
theorem f_continuous (A:ℝ):Continuous (f A):=by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs:s=0
  · subst s
    have heq:f A=ᶠ[𝓝 0] (fun _=> 0):=by
      filter_upwards [Iio_mem_nhds (by norm_num:(0:ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs
theorem F_continuousAt (A:ℝ) {s:ℝ} (hs:s≠0):ContinuousAt (F A) s:=by
  have hnum:Continuous (fun x:ℝ=> A*(plus (x - 1)+Dickman.rho (x - 1))):=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)
theorem gap_identity (A:ℝ) {s:ℝ} (hs:1≤ s):
    F A s - f A s=A*Dickman.rho (s - 1)/s:=by
  rw [f_eq_difference]
  unfold F
  have hs0:s≠0:=by linarith
  field_simp
  ring
theorem mass_f_hasDerivAt (A:ℝ) {s:ℝ} (hs:2 < s):
    HasDerivAt (fun x=> x*f A x) (F A (s - 1)) s:=by
  have hp:HasDerivAt plus (plus (s - 1 - 1)/(s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have hpShift:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw:=(hpShift.sub hrShift).const_mul (A/2)
  have heq:(fun x=> x*f A x)=ᶠ[𝓝 s]
      (fun x=> (A/2)*(plus (x - 1) - Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd:=hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring
theorem mass_F_hasDerivAt (A:ℝ) {s:ℝ} (hs:2 < s):
    HasDerivAt (fun x=> x*F A x) (f A (s - 1)) s:=by
  have hp:HasDerivAt plus (plus (s - 1 - 1)/(s - 1)) (s - 1):=by
    simpa only [plus,one_mul] using DelayConstruction.delay_hasDerivAt 1 (u:=s - 1) (by linarith)
  have hpShift:=hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift:=(Dickman.rho_hasDerivAt (u:=s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw:=(hpShift.add hrShift).const_mul (A/2)
  have heq:(fun x=> x*F A x)=ᶠ[𝓝 s]
      (fun x=> (A/2)*(plus (x - 1)+Dickman.rho (x - 1))):=by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd:=hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring
theorem F_continuousOn (A:ℝ):ContinuousOn (F A) (Set.Ioi 0):=by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt
theorem mass_f_integral (A:ℝ) {s:ℝ} (hs:2≤ s):
    s*f A s=∫ t in (2:ℝ)..s,F A (t - 1):=by
  have hInt:IntervalIntegrable (fun t:ℝ=> F A (t - 1)) volume 2 s:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF:=F_continuousAt A (s:=t - 1) (by linarith [ht.1])
    have hshift:ContinuousAt (fun x:ℝ=> x - 1) t:=(continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f:=fun x:ℝ=> x - 1) (x:=t) hshift).continuousWithinAt
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (f_continuous A)).continuousOn
    (fun t ht=> mass_f_hasDerivAt A ht.1) hInt
  simpa only [Pi.mul_apply,id_eq,f_initial A (le_refl 2),mul_zero,sub_zero] using hFTC.symm
theorem f_first_formula (A:ℝ) {s:ℝ} (hs2:2≤ s) (hs4:s≤4):
    f A s=A*Real.log (s - 1)/s:=by
  have hMass:=mass_f_integral A hs2
  have hInt:(∫ t in (2:ℝ)..s,F A (t - 1))=A*Real.log (s - 1):=by
    calc
      (∫ t in (2:ℝ)..s,F A (t - 1))=∫ t in (2:ℝ)..s,A/(t - 1):=by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1)=A/(t - 1)
        exact F_initial A (by linarith [ht.1]) (by linarith [ht.2])
      _=∫ t in (1:ℝ)..s - 1,A/t:=by
        simpa only [show (2:ℝ) - 1=1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t:ℝ=> A/t) 1 (a:=2) (b:=s)
      _=A*∫ t in (1:ℝ)..s - 1,1/t:=by
        simp only [div_eq_mul_inv,one_mul,intervalIntegral.integral_const_mul]
      _=_:=by rw [integral_one_div_of_pos (by norm_num) (by linarith),div_one]
  rw [hInt] at hMass
  apply (eq_div_iff (show s≠0 by linarith)).mpr
  nlinarith
theorem gap_pos {A s:ℝ} (hA:0 < A) (hs:1≤ s):0 < F A s - f A s:=by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)
end NumberTheoryLean.LinearSieveFunctions
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
open scoped Interval
open MeasureTheory
open Filter
namespace ErdosAverageCertificates
noncomputable section
noncomputable def buchstabStage:ℕ→ℝ→ℝ
  | 0,_=> 1
  | n+1,u=>
      if u≤2 then 1
      else 1+∫ t in 1..u - 1,buchstabStage n t/t
@[simp] theorem buchstabStage_zero (u:ℝ):buchstabStage 0 u=1:=rfl
theorem buchstabStage_succ_eq_integral {n:ℕ} {u:ℝ} (hu:2 < u):
    buchstabStage (n+1) u=
      1+∫ t in 1..u - 1,buchstabStage n t/t:=by
  rw [buchstabStage,if_neg (not_le_of_gt hu)]
theorem buchstabStage_succ_eq_stage {n:ℕ} {u:ℝ}
    (hu1:1≤u) (hun:u≤n+2):
    buchstabStage (n+1) u=buchstabStage n u:=by
  induction n generalizing u with
  | zero=>
      have hu2:u≤2:=by simpa using hun
      simp [buchstabStage,hu2]
  | succ n ih=>
      by_cases hu2:u≤2
      · simp [buchstabStage,hu2]
      · have hu2':2 < u:=lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht':t∈Set.Icc (1:ℝ) (u - 1):=by
          simpa [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] using ht
        have htupper:t≤n+2:=by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n+1) t/t=buchstabStage n t/t
        rw [ih ht'.1 htupper]
theorem buchstabStage_eq_of_le {m n:ℕ} {u:ℝ}
    (hu1:1≤u) (hum:u≤ m+2) (hmn:m≤n):
    buchstabStage n u=buchstabStage m u:=by
  induction n,hmn using Nat.le_induction with
  | base=> rfl
  | succ n hmn ih=>
      have hun:u≤n+2:=by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun,ih]
noncomputable def buchstabAux (u:ℝ):ℝ:=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u
noncomputable def buchstabFunction (u:ℝ):ℝ:=
  if u < 1 then 0 else buchstabAux u/u
theorem buchstabAux_eq_stage {n:ℕ} {u:ℝ}
    (hu1:1≤u) (hun:u≤n+2):
    buchstabAux u=buchstabStage n u:=by
  rw [buchstabAux,if_neg (not_lt_of_ge hu1)]
  let k:ℕ:=max ⌈u⌉₊ n
  have huceil:u≤(⌈u⌉₊:ℝ)+2:=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk:⌈u⌉₊≤k:=le_max_left _ _
  have hnk:n≤k:=le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u=buchstabStage k u:=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _=buchstabStage n u:=buchstabStage_eq_of_le hu1 hun hnk
theorem buchstabFunction_eq_aux_div {u:ℝ} (hu:1≤u):
    buchstabFunction u=buchstabAux u/u:=by
  rw [buchstabFunction,if_neg (not_lt_of_ge hu)]
theorem buchstabAux_eq_one {u:ℝ} (hu1:1≤u) (hu2:u≤2):
    buchstabAux u=1:=by
  simpa using buchstabAux_eq_stage (n:=0) hu1 (by simpa using hu2)
theorem buchstabFunction_eq_inv {u:ℝ} (hu1:1≤u) (hu2:u≤2):
    buchstabFunction u=u⁻¹:=by
  rw [buchstabFunction_eq_aux_div hu1,buchstabAux_eq_one hu1 hu2]
  exact one_div u
theorem mul_buchstabFunction {u:ℝ} (hu:1≤u):
    u*buchstabFunction u=buchstabAux u:=by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u≠0 by linarith]
theorem buchstabAux_eq_one_add_integral {u:ℝ} (hu:2 < u):
    buchstabAux u=1+∫ t in 1..u - 1,buchstabFunction t:=by
  let n:ℕ:=⌈u⌉₊
  have hu1:1≤u:=by linarith
  have hun:u≤((n+1:ℕ):ℝ)+2:=by
    dsimp [n]
    have hceil:=Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t∈Set.Icc (1:ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] using ht
  have htn:t≤(n:ℝ)+2:=by
    dsimp [n]
    have hceil:=Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t/t=buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]
private noncomputable def buchstabStageIntegrand (n:ℕ) (t:ℝ):ℝ:=
  buchstabStage n (max t 1)/max t 1
private theorem integral_buchstabStageIntegrand_eq {n:ℕ} {u:ℝ}
    (hu:2≤u):
    (∫ t in 1..u - 1,buchstabStageIntegrand n t)=
      ∫ t in 1..u - 1,buchstabStage n t/t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t∈Set.Icc (1:ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] using ht
  simp [buchstabStageIntegrand,max_eq_left ht'.1]
private theorem continuous_buchstabStage:∀ n:ℕ,
    Continuous (buchstabStage n)
  | 0=> by exact continuous_const
  | n+1=> by
      have hstage:=continuous_buchstabStage n
      have hmax:Continuous (fun t:ℝ↦max t 1):=
        continuous_id.max continuous_const
      have hmax0:∀ t:ℝ,max t 1≠0:=fun t↦by
        have:(1:ℝ)≤ max t 1:=le_max_right _ _
        linarith
      have hint:Continuous (buchstabStageIntegrand n):=by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright:Continuous (fun u:ℝ↦
          1+∫ t in 1..u - 1,buchstabStageIntegrand n t):=by
        have hprimitive:Continuous (fun v:ℝ↦
            ∫ t in 1..v,buchstabStageIntegrand n t):=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n+1)=fun u:ℝ↦
          if u≤2 then 1
          else 1+∫ t in 1..u - 1,buchstabStageIntegrand n t by
        funext u
        by_cases hu:u≤2
        · simp [buchstabStage,hu]
        · rw [buchstabStage,if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num
theorem continuousOn_buchstabAux:ContinuousOn buchstabAux (Set.Ici 1):=by
  intro u hu
  let n:ℕ:=⌈u⌉₊
  have huBound:u < (n:ℝ)+2:=by
    dsimp [n]
    have hceil:=Nat.le_ceil u
    linarith
  have hlocal:∀ᶠ v in nhdsWithin u (Set.Ici (1:ℝ)),
      buchstabAux v=buchstabStage n v:=by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)
theorem continuousOn_buchstabFunction:
    ContinuousOn buchstabFunction (Set.Ici 1):=by
  have hdiv:ContinuousOn (fun u↦buchstabAux u/u) (Set.Ici (1:ℝ)):=
    continuousOn_buchstabAux.div continuousOn_id fun u hu↦by
      change 1≤u at hu
      linarith
  exact hdiv.congr fun u hu↦buchstabFunction_eq_aux_div hu
private noncomputable def buchstabContinuousExtension (t:ℝ):ℝ:=
  buchstabFunction (max t 1)
private theorem continuous_buchstabContinuousExtension:
    Continuous buchstabContinuousExtension:=by
  have hmax:Continuous (fun t:ℝ↦max t 1):=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t↦le_max_right t 1)
private theorem integral_buchstabContinuousExtension_eq {u:ℝ} (hu:2≤u):
    (∫ t in 1..u - 1,buchstabContinuousExtension t)=
      ∫ t in 1..u - 1,buchstabFunction t:=by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t∈Set.Icc (1:ℝ) (u - 1):=by
    simpa [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] using ht
  simp [buchstabContinuousExtension,max_eq_left ht'.1]
theorem hasDerivAt_buchstabAux {u:ℝ} (hu:2 < u):
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u:=by
  have hext:=continuous_buchstabContinuousExtension
  have hprim:=intervalIntegral.integral_hasDerivAt_right
    (a:=(1:ℝ)) (b:=u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp:=hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright:HasDerivAt
      (fun v:ℝ↦1+∫ t in 1..v - 1,buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u:=by
    have h:=hcomp.const_add 1
    change HasDerivAt
      (fun v:ℝ↦1+∫ t in 1..v - 1,buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)*1) u at h
    simpa only [mul_one] using h
  have heq:buchstabAux=ᶠ[nhds u]
      fun v:ℝ↦1+∫ t in 1..v - 1,buchstabContinuousExtension t:=by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h:=hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension,max_eq_left (by linarith:(1:ℝ)≤u - 1)] using h
theorem hasDerivAt_mul_buchstabFunction {u:ℝ} (hu:2 < u):
    HasDerivAt (fun v↦v*buchstabFunction v)
      (buchstabFunction (u - 1)) u:=by
  have heq:(fun v:ℝ↦v*buchstabFunction v)=ᶠ[nhds u] buchstabAux:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq
theorem hasDerivAt_buchstabFunction {u:ℝ} (hu:2 < u):
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u)/u) u:=by
  have hu0:u≠0:=by linarith
  have hquot:=(hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq:∀ᶠ v in nhds u,buchstabFunction v=buchstabAux v/v:=by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h:=hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq,one_mul]
  rw [← mul_buchstabFunction (show 1≤u by linarith)]
  field_simp
private theorem buchstabStage_nonneg:∀ n:ℕ,∀ {u:ℝ},1≤u→
    0≤buchstabStage n u
  | 0,_,_=> by simp [buchstabStage]
  | n+1,u,hu=> by
      by_cases hu2:u≤2
      · simp [buchstabStage,hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt:0≤∫ t in 1..u - 1,buchstabStage n t/t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1:1≤t:=by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith
private theorem buchstabStage_one_le:∀ n:ℕ,∀ {u:ℝ},1≤u→
    1≤buchstabStage n u
  | 0,_,_=> by simp [buchstabStage]
  | n+1,u,hu=> by
      by_cases hu2:u≤2
      · simp [buchstabStage,hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt:0≤∫ t in 1..u - 1,buchstabStage n t/t:=by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1:1≤t:=by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith
theorem buchstabAux_one_le {u:ℝ} (hu:1≤u):
    1≤buchstabAux u:=by
  rw [buchstabAux_eq_stage (n:=⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu
theorem buchstabFunction_nonneg {u:ℝ} (hu:1≤u):
    0≤buchstabFunction u:=by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)
private theorem buchstabFunction_le_one_induction:∀ n:ℕ,
    ∀ {u:ℝ},1≤u→u≤n+2→buchstabFunction u≤1
  | 0,u,hu1,hu2=> by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n+1,u,hu1,huN=> by
      by_cases hu2:u≤2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2':2 < u:=lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith:0 < u)]
        have hInt:(∫ t in 1..u - 1,buchstabFunction t)≤u - 2:=by
          have hcont:ContinuousOn buchstabFunction (Set.Icc (1:ℝ) (u - 1)):=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1,buchstabFunction t)≤
                ∫ _t in 1..u - 1,(1:ℝ):=by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1:1≤t:=ht.1
                have htu:t≤n+2:=by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _=u - 2:=by simp; ring
        linarith
theorem buchstabFunction_le_one {u:ℝ} (hu:1≤u):
    buchstabFunction u≤1:=by
  let n:ℕ:=⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)
theorem abs_buchstabFunction_le_one {u:ℝ} (hu:1≤u):
    |buchstabFunction u|≤1:=by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu
theorem abs_deriv_buchstabFunction_le_two_div {u:ℝ} (hu:2 < u):
    |deriv buchstabFunction u|≤2/u:=by
  rw [(hasDerivAt_buchstabFunction hu).deriv,abs_div,
    abs_of_pos (by linarith:0 < u)]
  have hnum:|buchstabFunction (u - 1) - buchstabFunction u|≤2:=by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u|≤
          |buchstabFunction (u - 1)|+|buchstabFunction u|:=abs_sub _ _
      _≤1+1:=add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _=2:=by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)
theorem abs_buchstabFunction_sub_shift_le_two_div {u:ℝ} (hu:3 < u):
    |buchstabFunction u - buchstabFunction (u - 1)|≤2/(u - 1):=by
  have hdiff:∀ x∈Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x:=by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound:∀ x∈Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖≤2/(u - 1):=by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x|≤2/x:=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _≤2/(u - 1):=by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv:=(convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1)=1 by ring,norm_one,mul_one,Real.norm_eq_abs] using hmv
theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u:ℝ}
    (hu:3 < u):
    |deriv buchstabFunction u|≤2/(u*(u - 1)):=by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv,abs_div,
    abs_of_pos (by linarith:0 < u)]
  have h:=abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u|/u≤
        (2/(u - 1))/u:=
      div_le_div_of_nonneg_right h (by linarith)
    _=2/(u*(u - 1)):=by
      field_simp [show u≠0 by linarith,show u - 1≠0 by linarith]
theorem continuousOn_deriv_buchstabFunction:
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2):=by
  have hω:ContinuousOn buchstabFunction (Set.Ioi (2:ℝ)):=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift:ContinuousOn (fun u:ℝ↦buchstabFunction (u - 1))
      (Set.Ioi 2):=by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1≤u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula:ContinuousOn
      (fun u:ℝ↦(buchstabFunction (u - 1) - buchstabFunction u)/u)
      (Set.Ioi 2):=
    (hshift.sub hω).div continuousOn_id fun u hu↦by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv
theorem integrableOn_deriv_buchstabFunction:
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3):=by
  have hmodel:IntegrableOn
      (fun x:ℝ↦2*(x+(-1)) ^ (-2:ℝ)) (Set.Ioi 3):=
    (integrableOn_add_rpow_Ioi_of_lt (a:=(-2:ℝ)) (c:=(3:ℝ))
      (m:=(-1:ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3:3 < x:=Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x|≤2/(x*(x - 1)):=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _≤2/((x - 1)*(x - 1)):=by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _=2*(x+(-1)) ^ (-2:ℝ):=by
        rw [show x+(-1)=x - 1 by ring,
          show (-2:ℝ)=((-2:ℤ):ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv,zpow_neg]
        field_simp [show x - 1≠0 by linarith]
noncomputable def buchstabLimit:ℝ:=
  limUnder atTop buchstabFunction
theorem tendsto_buchstabFunction_atTop:
    Tendsto buchstabFunction atTop (nhds buchstabLimit):=by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a:=(3:ℝ))
    (fun x hx↦((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction
noncomputable def buchstabLaplace (s:ℝ):ℝ:=
  ∫ u in Set.Ioi (1:ℝ),buchstabFunction u*Real.exp (-s*u)
theorem measurable_buchstabFunction:Measurable buchstabFunction:=by
  have hlow:ContinuousOn buchstabFunction (Set.Iio (1:ℝ)):=by
    have hz:∀ u∈Set.Iio (1:ℝ),buchstabFunction u=0:=by
      intro u hu
      rw [buchstabFunction,if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu↦hz u hu
  have hhigh:ContinuousOn buchstabFunction (Set.Ici (1:ℝ)):=
    continuousOn_buchstabFunction
  have hpiece:buchstabFunction=(Set.Ici (1:ℝ)).piecewise
      buchstabFunction (fun _↦0):=by
    funext u
    by_cases hu:1≤u
    · simp [hu]
    · simp [Set.piecewise,hu,buchstabFunction,lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici
theorem integrableOn_buchstabLaplace_integrand {s:ℝ} (hs:0 < s):
    IntegrableOn (fun u:ℝ↦
      buchstabFunction u*Real.exp (-s*u)) (Set.Ioi 1):=by
  have hexp:IntegrableOn (fun u:ℝ↦Real.exp (-s*u)) (Set.Ioi 1):=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod:Measurable (fun u:ℝ↦
        buchstabFunction u*Real.exp (-s*u)):=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u:ℝ↦-s*u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
private theorem integrableOn_id_mul_exp_neg_mul {s:ℝ} (hs:0 < s):
    IntegrableOn (fun u:ℝ↦u*Real.exp (-s*u)) (Set.Ioi 1):=by
  let f:ℝ→ℝ:=fun t↦Real.exp (-t)*t
  have hf:IntegrableOn f (Set.Ioi 0):=by
    have h:=Real.GammaIntegral_convergent (s:=(2:ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f,Real.rpow_one,mul_comm]
  have hcomp:IntegrableOn (fun u:ℝ↦f (s*u)) (Set.Ioi 0):=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled:IntegrableOn (fun u:ℝ↦s⁻¹*f (s*u)) (Set.Ioi 0):=
    Integrable.const_mul hcomp s⁻¹
  have htarget:IntegrableOn (fun u:ℝ↦
      u*Real.exp (-s*u)) (Set.Ioi 0):=by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))
private theorem integrableOn_buchstabLaplace_deriv_integrand {s:ℝ}
    (hs:0 < s):
    IntegrableOn (fun u:ℝ↦
      -u*buchstabFunction u*Real.exp (-s*u)) (Set.Ioi 1):=by
  have hmodel:=integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm:Measurable (fun u:ℝ↦
        -u*buchstabFunction u*Real.exp (-s*u)):=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u:ℝ↦-s*u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1:1≤u:=(Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_neg,abs_of_pos (by linarith:0 < u)]
    calc
      u*|buchstabFunction u| *Real.exp (-s*u)≤
          u*1*Real.exp (-s*u):=by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _=u*Real.exp (-s*u):=by ring
theorem hasDerivAt_buchstabLaplace {s:ℝ} (hs:0 < s):
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1:ℝ),
        -(u*buchstabFunction u*Real.exp (-s*u))) s:=by
  let P:ℝ→ℝ→ℝ:=fun x u↦
    buchstabFunction u*Real.exp (-x*u)
  let P':ℝ→ℝ→ℝ:=fun x u↦
    -u*buchstabFunction u*Real.exp (-x*u)
  let b:ℝ→ℝ:=fun u↦
    u*Real.exp (-(s/2)*u)
  have hsHalf:0 < s/2:=by linarith
  have hnhds:Set.Ioi (s/2)∈nhds s:=Ioi_mem_nhds (by linarith)
  have hPmeas:∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)):=by
    filter_upwards with x
    have hm:Measurable (P x):=by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u:ℝ↦-x*u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint:Integrable (P s) (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas:AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)):=by
    have hm:Measurable (P' s):=by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u:ℝ↦-s*u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint:Integrable b (volume.restrict (Set.Ioi 1)):=by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound:∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x∈Set.Ioi (s/2),‖P' x u‖≤b u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1:1≤u:=(Set.mem_Ioi.mp hu).le
    have hu0:0≤u:=zero_le_one.trans hu1
    have hexp:Real.exp (-x*u)≤Real.exp (-(s/2)*u):=by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
    dsimp [P',b]
    calc
      u*|buchstabFunction u| *Real.exp (-x*u)≤
          u*1*Real.exp (-x*u):=by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _≤u*Real.exp (-(s/2)*u):=by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff:∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x∈Set.Ioi (s/2),HasDerivAt (P · u) (P' x u) x:=by
    filter_upwards with u
    intro x hx
    have hexp:HasDerivAt (fun y:ℝ↦Real.exp (-y*u))
        (-u*Real.exp (-x*u)) x:=by
      have hinner:HasDerivAt (fun y:ℝ↦-y*u) (-u) x:=by
        simpa [mul_neg,neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P,P']
    have hc:=hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=P) (x₀:=s) (s:=Set.Ioi (s/2)) (bound:=b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n:ℝ↦∫ u in Set.Ioi (1:ℝ),
      buchstabFunction u*Real.exp (-n*u))
    (∫ u in Set.Ioi (1:ℝ),
      -(u*buchstabFunction u*Real.exp (-s*u))) s
  simpa [P,P'] using hmain.2
theorem differentiableOn_buchstabLaplace:
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0):=by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt
private theorem integrableOn_buchstabShift_mul_exp {s:ℝ} (hs:0 < s):
    IntegrableOn (fun u:ℝ↦
      buchstabFunction (u - 1)*Real.exp (-s*u)) (Set.Ioi 2):=by
  have hexp:IntegrableOn (fun u:ℝ↦Real.exp (-s*u)) (Set.Ioi 2):=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm:Measurable (fun u:ℝ↦
        buchstabFunction (u - 1)*Real.exp (-s*u)):=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u:ℝ↦-s*u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1:1≤u - 1:=by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)
private theorem integrableOn_mul_buchstab_mul_exp_deriv {s:ℝ} (hs:0 < s):
    IntegrableOn (fun u:ℝ↦
      (u*buchstabFunction u)*(-s*Real.exp (-s*u))) (Set.Ioi 2):=by
  have hbase:=integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled:IntegrableOn (fun u:ℝ↦
      s*(-u*buchstabFunction u*Real.exp (-s*u))) (Set.Ioi 1):=
    Integrable.const_mul hbase s
  have hcongr:IntegrableOn (fun u:ℝ↦
      (u*buchstabFunction u)*(-s*Real.exp (-s*u))) (Set.Ioi 1):=by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))
theorem integral_mul_buchstab_mul_exp_Ioi_two {s:ℝ} (hs:0 < s):
    (∫ u in Set.Ioi (2:ℝ),
      (u*buchstabFunction u)*Real.exp (-s*u))=
      Real.exp (-s*2)/s+
        (1/s)*∫ u in Set.Ioi (2:ℝ),
          buchstabFunction (u - 1)*Real.exp (-s*u):=by
  let g:ℝ→ℝ:=fun u↦u*buchstabFunction u
  let g':ℝ→ℝ:=fun u↦buchstabFunction (u - 1)
  let e:ℝ→ℝ:=fun u↦Real.exp (-s*u)
  let e':ℝ→ℝ:=fun u↦-s*Real.exp (-s*u)
  have hg:∀ u∈Set.Ioi (2:ℝ),HasDerivAt g (g' u) u:=by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he:∀ u∈Set.Ioi (2:ℝ),HasDerivAt e (e' u) u:=by
    intro u hu
    dsimp [e,e']
    have hinner:HasDerivAt (fun x:ℝ↦-s*x) (-s) u:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge':IntegrableOn (g*e') (Set.Ioi (2:ℝ)):=by
    change IntegrableOn (fun u:ℝ↦
      (u*buchstabFunction u)*(-s*Real.exp (-s*u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e:IntegrableOn (g'*e) (Set.Ioi (2:ℝ)):=by
    change IntegrableOn (fun u:ℝ↦
      buchstabFunction (u - 1)*Real.exp (-s*u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero:Tendsto (g*e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s*2))):=by
    have hω2:ContinuousAt buchstabFunction 2:=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod:ContinuousAt (fun u:ℝ↦
        (u*buchstabFunction u)*Real.exp (-s*u)) 2:=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht:Tendsto (fun u:ℝ↦
        (u*buchstabFunction u)*Real.exp (-s*u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2*buchstabFunction 2)*Real.exp (-s*2))):=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u:ℝ↦
      (u*buchstabFunction u)*Real.exp (-s*u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s*2)))
    simpa [buchstabFunction_eq_inv (u:=(2:ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty:Tendsto (g*e) atTop (nhds 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun u:ℝ↦
      u ^ (1:ℝ)*Real.exp (-s*u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
      have hu0:0≤u:=zero_le_one.trans hu
      change ‖(u*buchstabFunction u)*Real.exp (-s*u)‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_mul,
        abs_of_nonneg hu0,abs_of_pos (Real.exp_pos _)]
      calc
        u*|buchstabFunction u| *Real.exp (-s*u)≤
            u*1*Real.exp (-s*u):=by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _=u ^ (1:ℝ)*Real.exp (-s*u):=by
          rw [Real.rpow_one,mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp:=integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft:(∫ u in Set.Ioi (2:ℝ),g u*e' u)=
      -s*∫ u in Set.Ioi (2:ℝ),g u*e u:=by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g,g',e] at hibp ⊢
  have hs0:s≠0:=hs.ne'
  let A:=∫ u in Set.Ioi (2:ℝ),
    u*buchstabFunction u*Real.exp (-s*u)
  let B:=∫ u in Set.Ioi (2:ℝ),
    buchstabFunction (u - 1)*Real.exp (-s*u)
  let E:=Real.exp (-s*2)
  have hAB:s*A=E+B:=by
    dsimp [A,B,E]
    linarith [hibp]
  change A=E/s+(1/s)*B
  calc
    A=(E+B)/s:=(eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _=E/s+(1/s)*B:=by field_simp [hs0]
theorem integral_buchstabShift_mul_exp_Ioi_two {s:ℝ}:
    (∫ u in Set.Ioi (2:ℝ),
      buchstabFunction (u - 1)*Real.exp (-s*u))=
      Real.exp (-s)*buchstabLaplace s:=by
  let h:ℝ→ℝ:=fun u↦
    buchstabFunction (u - 1)*Real.exp (-s*u)
  calc
    (∫ u in Set.Ioi (2:ℝ),
        buchstabFunction (u - 1)*Real.exp (-s*u))=
        ∫ u:ℝ,(Set.Ioi (2:ℝ)).indicator h u:=by
      rw [integral_indicator measurableSet_Ioi]
    _=∫ v:ℝ,(Set.Ioi (2:ℝ)).indicator h (v+1):=by
      rw [integral_add_right_eq_self]
    _=∫ v:ℝ,(Set.Ioi (1:ℝ)).indicator
        (fun v↦Real.exp (-s)*
          (buchstabFunction v*Real.exp (-s*v))) v:=by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv:1 < v
      · rw [Set.indicator_of_mem (show v+1∈Set.Ioi (2:ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v+1 - 1=v by ring,
          show -s*(v+1)=-s+(-s*v) by ring,Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v+1 ∉ Set.Ioi (2:ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1:ℝ) by exact hv)]
    _=∫ v in Set.Ioi (1:ℝ),Real.exp (-s)*
          (buchstabFunction v*Real.exp (-s*v)):=by
      rw [integral_indicator measurableSet_Ioi]
    _=Real.exp (-s)*buchstabLaplace s:=by
      rw [integral_const_mul]
      rfl
theorem integral_mul_buchstab_mul_exp_Ioi_one {s:ℝ} (hs:0 < s):
    (∫ u in Set.Ioi (1:ℝ),
      (u*buchstabFunction u)*Real.exp (-s*u))=
      (Real.exp (-s)/s)*(1+buchstabLaplace s):=by
  let q:ℝ→ℝ:=fun u↦
    (u*buchstabFunction u)*Real.exp (-s*u)
  have hq1:IntegrableOn q (Set.Ioi (1:ℝ)):=by
    have h:=(integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2:IntegrableOn q (Set.Ioi (2:ℝ)):=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit:=intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite:(∫ u in (1:ℝ)..2,q u)=
      ∫ u in (1:ℝ)..2,Real.exp (-s*u):=by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu':u∈Set.Icc (1:ℝ) 2:=by
      simpa [Set.uIcc_of_le (by norm_num:(1:ℝ)≤2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0:u≠0:=ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1:IntegrableOn (fun u:ℝ↦Real.exp (-s*u))
      (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
  have hexp2:IntegrableOn (fun u:ℝ↦Real.exp (-s*u))
      (Set.Ioi 2):=exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit:=intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c:ℝ):
      (∫ u in Set.Ioi c,Real.exp (-s*u))=Real.exp (-s*c)/s:=by
    have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1,hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail:=integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0:s≠0:=hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit,hexpSplit]
theorem buchstabLaplace_nonneg {s:ℝ}:0≤buchstabLaplace s:=by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le
theorem buchstabLaplace_ode {s:ℝ} (hs:0 < s):
    s*deriv buchstabLaplace s+
      Real.exp (-s)*(1+buchstabLaplace s)=0:=by
  have hd:=(hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal:=integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd,htotal]
  field_simp [hs.ne']
  ring
theorem tendsto_buchstabLaplace_atTop:
    Tendsto buchstabLaplace atTop (nhds 0):=by
  apply squeeze_zero' (g:=fun s:ℝ↦Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs1
    have hs:0 < s:=zero_lt_one.trans_le hs1
    have hFint:=integrableOn_buchstabLaplace_integrand hs
    have hexp:IntegrableOn (fun u:ℝ↦Real.exp (-s*u))
        (Set.Ioi 1):=exp_neg_integrableOn_Ioi 1 hs
    have hle:buchstabLaplace s≤
        ∫ u in Set.Ioi (1:ℝ),Real.exp (-s*u):=by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval:(∫ u in Set.Ioi (1:ℝ),Real.exp (-s*u))=
        Real.exp (-s)/s:=by
      have h:=integral_exp_mul_Ioi (a:=-s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
theorem one_add_buchstabLaplace_eq_exponentialIntegral {s:ℝ} (hs:0 < s):
    1+buchstabLaplace s=Real.exp
      (∫ t in Set.Ioi s,Real.exp (-t)/t):=by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx↦by linarith [buchstabLaplace_nonneg (s:=x)])
    (fun x hx↦buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs
theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant:
    buchstabLimit=Real.exp (-Real.eulerMascheroniConstant):=by
  let l:=nhdsWithin (0:ℝ) (Set.Ioi 0)
  have hzero:Tendsto (fun s:ℝ↦s) l (nhds 0):=
    tendsto_id.mono_left inf_le_left
  have hleft:Tendsto (fun s:ℝ↦
      s*(1+buchstabLaplace s)) l (nhds buchstabLimit):=by
    have hab:Tendsto (fun s:ℝ↦s*buchstabLaplace s) l
        (nhds buchstabLimit):=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu↦abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum:=hzero.add hab
    simpa [mul_add] using hsum
  have hright:Tendsto (fun s:ℝ↦
      s*(1+buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))):=by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright
end
end ErdosAverageCertificates
end
section
namespace NumberTheoryLean.BuchstabBridge
open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions
theorem plus_eq_buchstabAux {s:ℝ} (hs:1≤ s):
    plus (s - 1)=ErdosAverageCertificates.buchstabAux s:=by
  apply DelayUniqueness.shifted_unique 1 (fun u=> plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus,one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u:=u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu,one_mul]
    apply congrArg (fun I:ℝ=> 1+I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith:(1:ℝ)≤u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs
theorem plus_div_eq_buchstabFunction {s:ℝ} (hs:1≤ s):
    plus (s - 1)/s=ErdosAverageCertificates.buchstabFunction s:=by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm
theorem pair_sum_eq_buchstab (A:ℝ) {s:ℝ} (hs:1≤ s):
    F A s+f A s=A*ErdosAverageCertificates.buchstabFunction s:=by
  rw [← plus_div_eq_buchstabFunction hs,f_eq_difference]
  unfold F
  have hs0:s≠0:=by linarith
  field_simp
  ring
noncomputable def sieveA:ℝ:=2*Real.exp Real.eulerMascheroniConstant
theorem sieveA_pos:0 < sieveA:=by unfold sieveA; positivity
theorem sieveA_gt_two:2 < sieveA:=by
  have hgamma:0 < Real.eulerMascheroniConstant:=by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp:1 < Real.exp Real.eulerMascheroniConstant:=Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith
theorem sieveA_normalization:sieveA*Real.exp (-Real.eulerMascheroniConstant)=2:=by
  unfold sieveA
  rw [mul_assoc,← Real.exp_add]
  simp
theorem normalized_pair_sum_tendsto_two:
    Tendsto (fun s:ℝ=> F sieveA s+f sieveA s) atTop (𝓝 2):=by
  have hlim:=ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm
theorem pair_gap_tendsto_zero (A:ℝ):
    Tendsto (fun s:ℝ=> F A s - f A s) atTop (𝓝 0):=by
  have hshift:Tendsto (fun s:ℝ=> s - 1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b+1,fun s hs=> by linarith⟩
  have hrho:=DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim:=(hrho.const_mul A).mul (tendsto_inv_atTop_zero:Tendsto (fun s:ℝ=> s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [gap_identity A hs,div_eq_mul_inv]
  rfl
theorem normalized_F_tendsto_one:Tendsto (F sieveA) atTop (𝓝 1):=by
  have hlim:=(normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring
theorem normalized_f_tendsto_one:Tendsto (f sieveA) atTop (𝓝 1):=by
  have hlim:=(normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring
end NumberTheoryLean.BuchstabBridge
end
end Erdos970
end OAI
namespace OAI
namespace Erdos970
section
namespace NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
noncomputable def lowerDeficit (s:ℝ):ℝ:=1 - f sieveA s
noncomputable def upperDeficit (s:ℝ):ℝ:=F sieveA s - 1
noncomputable def gap (s:ℝ):ℝ:=F sieveA s - f sieveA s
theorem deficit_sum (s:ℝ):lowerDeficit s+upperDeficit s=gap s:=by
  unfold lowerDeficit upperDeficit gap
  ring
theorem lowerDeficit_continuous:Continuous lowerDeficit:=
  continuous_const.sub (f_continuous sieveA)
theorem upperDeficit_continuousOn:ContinuousOn upperDeficit (Ici 1):=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const
theorem gap_pos {s:ℝ} (hs:1≤ s):0 < gap s:=
  LinearSieveFunctions.gap_pos sieveA_pos hs
theorem lowerDeficit_mass_deriv {s:ℝ} (hs:2 < s):
    HasDerivAt (fun t=> t*lowerDeficit t) (-upperDeficit (s - 1)) s:=by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t*(1 - f sieveA t)=t - t*f sieveA t
    ring
  · simp only [upperDeficit]
    ring
theorem upperDeficit_mass_deriv {s:ℝ} (hs:2 < s):
    HasDerivAt (fun t=> t*upperDeficit t) (-lowerDeficit (s - 1)) s:=by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t*(F sieveA t - 1)=t*F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring
theorem lowerDeficit_tendsto_zero:Tendsto lowerDeficit atTop (𝓝 0):=by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp
theorem upperDeficit_tendsto_zero:Tendsto upperDeficit atTop (𝓝 0):=by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp
theorem deficits_pos {s:ℝ} (hs:1≤ s):0 < lowerDeficit s∧0 < upperDeficit s:=by
  apply PairedDeficitPositivity.paired_pos lowerDeficit_continuous.continuousOn
    upperDeficit_continuousOn ?_ ?_ ?_ (fun _ h=> lowerDeficit_mass_deriv h)
    (fun _ h=> upperDeficit_mass_deriv h) lowerDeficit_tendsto_zero upperDeficit_tendsto_zero s hs
  · intro t ht
    simp only [lowerDeficit,f_initial sieveA ht.2,sub_zero,zero_lt_one]
  · intro t ht
    have ht0:0 < t:=lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [F_initial sieveA ht0 (by linarith [ht.2])]
    have h:=(lt_div_iff₀ ht0).mpr (show 1*t < sieveA by linarith [sieveA_gt_two,ht.2])
    linarith
  · intro t ht
    rw [deficit_sum]
    exact gap_pos ht
end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI

/- Finite inclusion-exclusion with costs determined by the Euler product. -/
namespace EighthRoot
open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section
abbrev Eligible (p:ℕ):Prop:=Nat.Prime p∧p≠2
def primes (n:ℕ):Finset ℕ:=(Nat.primesLE n).erase 2
@[simp] lemma mem_primes {p n:ℕ}:p∈primes n ↔ p≤n∧Eligible p:=by
  simp only [primes,Eligible,mem_erase,Nat.mem_primesLE]
  tauto
lemma primes_succ (n:ℕ):primes (n+1)=
    if Eligible (n+1) then insert (n+1) (primes n) else primes n:=by
  have hn:n+1 ∉ primes n:=by simp
  by_cases h:Eligible (n+1)
  · rw [if_pos h]
    ext p
    by_cases hp:p=n+1
    · subst p
      simp only [mem_primes,le_refl,true_and,mem_insert_self,iff_true]
      exact h
    · simp only [mem_insert,hp,false_or,mem_primes]
      have:p≤n+1 ↔ p≤n:=by omega
      rw [this]
  · rw [if_neg h]
    ext p
    by_cases hp:p=n+1
    · subst p
      simp [h,hn]
    · simp only [mem_primes]
      have:p≤n+1 ↔ p≤n:=by omega
      rw [this]
lemma primes_mono:Monotone primes:=by
  intro a b hab p hp
  exact mem_primes.mpr ⟨(mem_primes.mp hp).1.trans hab,(mem_primes.mp hp).2⟩
noncomputable def g (p:ℕ):ℝ:=((p.totient:ℝ))⁻¹
lemma eligible_three {p:ℕ} (hp:Eligible p):3≤p:=by
  have:=hp.1.two_le
  have:=hp.2
  omega
lemma g_eq {p:ℕ} (hp:p.Prime):g p=((p:ℝ) - 1)⁻¹:=by
  simp [g,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le]
lemma g_bounds {p:ℕ} (hp:Eligible p):0 < g p∧g p < 1:=by
  rw [g_eq hp.1]
  have:(3:ℝ)≤p:=by exact_mod_cast eligible_three hp
  exact ⟨inv_pos.mpr (by linarith),(inv_lt_one₀ (by linarith)).mpr (by linarith)⟩
noncomputable def volume (n:ℕ):ℝ:=∏ p∈primes n,(1 - g p)
lemma volume_pos (n:ℕ):0 < volume n:=
  prod_pos fun _ hp=> sub_pos.mpr (g_bounds (mem_primes.mp hp).2).2
lemma volume_succ (n:ℕ):volume (n+1)=
    if Eligible (n+1) then (1 - g (n+1))*volume n else volume n:=by
  have hn:n+1 ∉ primes n:=by simp
  unfold volume
  rw [primes_succ]
  by_cases h:Eligible (n+1)
  · rw [if_pos h,if_pos h,prod_insert hn]
  · rw [if_neg h,if_neg h]
lemma volume_antitone:Antitone volume:=by
  apply antitone_nat_of_succ_le
  intro n
  rw [volume_succ]
  split_ifs with h
  · nlinarith only [(volume_pos n).le,(g_bounds h).1.le,
      mul_nonneg (volume_pos n).le (g_bounds h).1.le]
  · rfl
/-- The selected subsets index the signed coefficients. The upper weight omits
    the subtraction when the next prime would leave too little budget. -/
noncomputable def family (base:ℕ) (upper:Bool) (budget:ℝ):
    ℕ→Finset (Finset ℕ)
  | 0=> (primes base).powerset
  | i+1=>
    let p:=base+i+1
    let v:=volume (base+i)
    if Eligible p∧(upper=false∨3≤budget*v) then
      family base upper budget i ∪
        (family base (!upper) (budget - v⁻¹) i).image (insert p)
    else family base upper budget i
lemma family_subset {base i:ℕ} {u:Bool} {t:ℝ} {S:Finset ℕ}
    (hS:S∈family base u t i):S ⊆ primes (base+i):=by
  induction i generalizing u t S with
  | zero=> simpa [family] using hS
  | succ i ih=>
    have he:base+(i+1)=base+i+1:=Nat.add_assoc .. |>.symm
    rw [family] at hS
    split_ifs at hS with h
    · rw [he,primes_succ,if_pos h.1]
      rcases mem_union.mp hS with hs | hs
      · exact (ih hs).trans (subset_insert ..)
      · obtain ⟨T,ht,rfl⟩:=mem_image.mp hs
        exact insert_subset_insert _ (ih ht)
    · exact (ih hS).trans (primes_mono (by omega))
noncomputable def weightSum (base:ℕ) (u:Bool) (t:ℝ) (i:ℕ) (a:ℕ→ℝ):ℝ:=
  ∑ S∈family base u t i,∏ p∈S,(-a p)
lemma weightSum_zero (base:ℕ) (u:Bool) (t:ℝ) (a:ℕ→ℝ):
    weightSum base u t 0 a=∏ p∈primes base,(1 - a p):=by
  simp [weightSum,family,sub_eq_add_neg,add_comm (1:ℝ),Finset.prod_add]
lemma weightSum_succ (base:ℕ) (u:Bool) (t:ℝ) (i:ℕ) (a:ℕ→ℝ):
    let p:=base+i+1
    let v:=volume (base+i)
    weightSum base u t (i+1) a=
      if Eligible p∧(u=false∨3≤t*v) then
        weightSum base u t i a - a p*weightSum base (!u) (t - v⁻¹) i a
      else weightSum base u t i a:=by
  dsimp only
  let p:=base+i+1
  change _=if Eligible p∧_ then _ else _
  have hn (S:Finset ℕ) (hS:S ⊆ primes (base+i)):p ∉ S:=
    fun hp=> by have:=(mem_primes.mp (hS hp)).1; dsimp [p] at this; omega
  rw [weightSum,family]
  split_ifs with h
  · have hdis:Disjoint (family base u t i)
        ((family base (!u) (t - (volume (base+i))⁻¹) i).image (insert p)):=by
      apply Finset.disjoint_left.mpr
      intro S hS hT
      obtain ⟨T,_,rfl⟩:=mem_image.mp hT
      exact hn _ (family_subset hS) (mem_insert_self ..)
    rw [sum_union hdis,sum_image]
    · simp only [weightSum]
      simp_rw [sub_eq_add_neg,← neg_mul,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro S hS
      exact prod_insert (hn _ (family_subset hS))
    · intro S hS T hT he
      have h:=congrArg (fun U:Finset ℕ=> U.erase p) he
      simpa only [erase_insert (hn _ (family_subset hS)),erase_insert (hn _ (family_subset hT))] using h
  · rfl
lemma pointwise (base i:ℕ) (a:ℕ→ℝ) (ha:∀ p,a p=0∨a p=1):
    (∀ t,weightSum base false t i a≤∏ p∈primes (base+i),(1 - a p))∧
      (∀ t,(∏ p∈primes (base+i),(1 - a p))≤weightSum base true t i a):=by
  induction i with
  | zero=> simp [weightSum_zero]
  | succ i ih=>
    let p:=base+i+1
    have hn:p ∉ primes (base+i):=by simp [p]
    have he:base+(i+1)=p:=by simp [p,Nat.add_assoc]
    have hV:0≤∏ q∈primes (base+i),(1 - a q):=
      prod_nonneg fun q _=> by rcases ha q with h | h <;> simp [h]
    constructor <;> intro t <;> rw [weightSum_succ,he,primes_succ] <;> by_cases hp:Eligible p
    · rw [if_pos (show Eligible p∧(false=false∨3≤t*volume (base+i)) from
          ⟨hp,Or.inl rfl⟩),if_pos hp,prod_insert hn]
      rcases ha (base+i+1) with h | h
      · have hp0:a p=0:=h
        simpa only [h,hp0,zero_mul,sub_zero,one_mul] using ih.1 t
      · have hp1:a p=1:=h
        have h1:=ih.1 t
        have h2:=ih.2 (t - (volume (base+i))⁻¹)
        simp only [h,hp1,Bool.not_false,sub_self,zero_mul,one_mul]
        linarith
    · rw [if_neg (show ¬(Eligible p∧(false=false∨3≤t*volume (base+i))) from
          fun h=> hp h.1),if_neg hp]
      exact ih.1 t
    · rw [if_pos hp,prod_insert hn]
      simp only [Bool.true_eq_false,false_or,Bool.not_true]
      rcases ha (base+i+1) with h | h
      · have hp0:a p=0:=h
        simp only [h,hp0,zero_mul,sub_zero,one_mul,ite_self]
        exact ih.2 t
      · have hp1:a p=1:=h
        have h1:=ih.2 t
        have h2:=ih.1 (t - (volume (base+i))⁻¹)
        simp only [h,hp1,sub_self,zero_mul,one_mul]
        split_ifs <;> linarith
    · rw [if_neg (show ¬(Eligible p∧(true=false∨3≤t*volume (base+i))) from
          fun h=> hp h.1),if_neg hp]
      exact ih.2 t
noncomputable def cost (base:ℕ) (p:ℕ):ℝ:=
  if p≤base then 0 else (volume (p - 1))⁻¹
lemma family_cost {base i:ℕ} {u:Bool} {t:ℝ} (ht:(if u then 1 else 2)≤t*volume (base+i))
    {S:Finset ℕ} (hS:S∈family base u t i):∑ p∈S,cost base p≤t:=by
  induction i generalizing u t S with
  | zero=>
    have ht0:0≤t:=nonneg_of_mul_nonneg_left (le_trans (by split_ifs <;> norm_num) ht) (volume_pos _)
    have hz:∀ p∈S,cost base p=0:=fun p hp=>
      if_pos (mem_primes.mp (family_subset hS hp)).1
    simpa [sum_eq_zero hz] using ht0
  | succ i ih=>
    let p:=base+i+1
    let v:=volume (base+i)
    have ht0:0≤t:=nonneg_of_mul_nonneg_left (le_trans (by split_ifs <;> norm_num) ht) (volume_pos _)
    have hv:0 < v:=volume_pos _
    have ht':(if u then 1 else 2)≤t*v:=
      ht.trans (mul_le_mul_of_nonneg_left (volume_antitone (by omega)) ht0)
    rw [family] at hS
    split_ifs at hS with h
    · rcases mem_union.mp hS with hs | hs
      · exact ih ht' hs
      · obtain ⟨T,hT,rfl⟩:=mem_image.mp hs
        have hTn:p ∉ T:=fun hp=> by have:=(mem_primes.mp (family_subset hT hp)).1; dsimp [p] at this; omega
        have hchild:(if !u then 1 else 2)≤(t - v⁻¹)*v:=by
          rw [sub_mul,inv_mul_cancel₀ hv.ne']
          cases u <;> simp_all <;> linarith
        rw [sum_insert hTn,show cost base p=v⁻¹ by
          simp [cost,p,show ¬base+i+1≤base by omega,v]]
        have hle:=ih hchild hT
        linarith
    · exact ih ht' hS
end
end EighthRoot
/- Model mass for the Euler-product costs. -/
namespace EighthRoot
open Finset Set Filter
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge
open OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
private lemma lower_nonneg (s:ℝ):0≤lowerDeficit s:=by
  by_cases hs:1≤ s
  · exact (deficits_pos hs).1.le
  · simp [lowerDeficit,f_initial _ (by linarith:s≤2)]
private lemma upper_mass_deriv {s:ℝ} (hs:1 < s):
    HasDerivAt (fun t=> t*upperDeficit t) (-lowerDeficit (s - 1)) s:=by
  by_cases hs2:2 < s
  · exact upperDeficit_mass_deriv hs2
  · have heq:(fun t=> t*upperDeficit t)=ᶠ[𝓝 s] (fun t=> sieveA - t):=by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t*(F sieveA t - 1)=sieveA - t
      rw [F_initial sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h:=((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [lowerDeficit,f_initial sieveA (s:=s - 1) (by linarith),sub_zero,zero_sub]
private lemma mass_antitone {a b:ℝ} {e:ℝ→ℝ} (hc:ContinuousOn e (Icc a b))
    {H:ℝ→ℝ} (hd:∀ s∈Ioo a b,HasDerivAt (fun t=> t*e t) (-H s) s)
    (hn:∀ s∈Ioo a b,0≤H s) (hab:a≤b):b*e b≤a*e a:=by
  have hw:=antitoneOn_of_deriv_nonpos (f:=fun t=> t*e t) (convex_Icc a b)
    (continuousOn_id.mul hc) (by
      rw [interior_Icc]
      intro t ht
      exact (hd t ht).differentiableAt.differentiableWithinAt) (by
      rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      exact neg_nonpos.mpr (hn t ht))
  exact hw ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
private lemma lower_antitone:Antitone lowerDeficit:=by
  have h {a b:ℝ} (ha:2≤a) (hab:a≤b):lowerDeficit b≤lowerDeficit a:=by
    have hmass:=mass_antitone (e:=lowerDeficit) lowerDeficit_continuous.continuousOn
      (fun s hs=> lowerDeficit_mass_deriv (ha.trans_lt hs.1))
      (fun s hs=> (deficits_pos (s:=s-1) (by linarith [hs.1])).2.le) hab
    apply le_of_mul_le_mul_left ?_ (by linarith:0 < a)
    exact (mul_le_mul_of_nonneg_right hab (lower_nonneg b)).trans hmass
  intro a b hab
  by_cases ha:2≤a
  · exact h ha hab
  · have hea:lowerDeficit a=1:=by simp [lowerDeficit,f_initial _ (by linarith:a≤2)]
    by_cases hb:2≤b
    · rw [hea]
      have h2:lowerDeficit 2=1:=by simp [lowerDeficit,f_initial _ le_rfl]
      exact (h le_rfl hb).trans (le_of_eq h2)
    · have heb:lowerDeficit b=1:=by simp [lowerDeficit,f_initial _ (by linarith:b≤2)]
      rw [hea,heb]
private lemma upper_antitone:AntitoneOn upperDeficit (Ici 1):=by
  intro a ha b hb hab
  have ha':1≤a:=ha
  have hmass:=mass_antitone (e:=upperDeficit)
    (upperDeficit_continuousOn.mono fun t ht=> ha'.trans ht.1)
    (fun s hs=> upper_mass_deriv (ha'.trans_lt hs.1))
    (fun s _=> lower_nonneg (s-1)) hab
  apply le_of_mul_le_mul_left ?_ (by linarith:0 < a)
  exact (mul_le_mul_of_nonneg_right hab (deficits_pos hb).2.le).trans hmass
private lemma deficit_step {t v w:ℝ} {e opp:ℝ→ℝ} (ht:0 < t) (hwv:w≤v)
    (hc:ContinuousOn e (Icc (t*w) (t*v)))
    (hd:∀ s∈Ioo (t*w) (t*v),HasDerivAt (fun u=> u*e u) (-opp (s - 1)) s)
    (hm:∀ s∈Ioo (t*w) (t*v),opp (t*v-1)≤opp (s-1)):
    v*e (t*v)+(v-w)*opp (t*v-1)≤w*e (t*w):=by
  let k:=opp (t*v-1)
  have he:ContinuousOn (fun s=> e s+k) (Icc (t*w) (t*v)):=hc.add continuousOn_const
  have hder (s:ℝ) (hs:s∈Ioo (t*w) (t*v)):
      HasDerivAt (fun u=> u*(e u+k)) (-(opp (s-1)-k)) s:=by
    have hh:=(hd s hs).add ((hasDerivAt_id s).mul_const k)
    have heq:(fun u=> u*(e u+k))=
        ((fun u=> u*e u)+fun u=> id u*k):=by
      funext u
      simp [mul_add]
    rw [heq]
    rw [show -(opp (s-1)-k)=-opp (s-1)+1*k by ring]
    exact hh
  have hmass:=mass_antitone he hder (fun s hs=> sub_nonneg.mpr (hm s hs))
    (mul_le_mul_of_nonneg_left hwv ht.le)
  apply le_of_mul_le_mul_left ?_ ht
  calc
    t*(v*e (t*v)+(v-w)*opp (t*v-1))=(t*v)*(e (t*v)+k) - (t*w)*k:=by
      dsimp [k]; ring
    _≤(t*w)*(e (t*w)+k) - (t*w)*k:=sub_le_sub_right hmass _
    _=t*(w*e (t*w)):=by ring
lemma model_bounds (base i:ℕ):
    (∀ t,2≤t*volume (base+i)→
      volume (base+i) - weightSum base false t i g≤
        volume (base+i)*lowerDeficit (t*volume (base+i)))∧
    (∀ t,1≤t*volume (base+i)→
      weightSum base true t i g - volume (base+i)≤
        volume (base+i)*upperDeficit (t*volume (base+i))):=by
  induction i with
  | zero=>
    have he (u:Bool) (t:ℝ):weightSum base u t 0 g=volume base:=weightSum_zero base u t g
    constructor <;> intro t ht <;> simp only [Nat.add_zero,he,sub_self]
    · exact mul_nonneg (volume_pos _).le (lower_nonneg _)
    · exact mul_nonneg (volume_pos _).le (deficits_pos ht).2.le
  | succ i ih=>
    let v:=volume (base+i)
    let w:=volume (base+(i+1))
    let p:=base+i+1
    have hpw:w=if Eligible p then (1 - g p)*v else v:=by
      simpa only [w,v,p,← Nat.add_assoc] using volume_succ (base+i)
    have hwv:w≤v:=volume_antitone (Nat.le_succ _)
    have hv:0 < v:=volume_pos _
    have hw:0 < w:=volume_pos _
    have htv (t:ℝ) (c:ℝ) (hc:0 < c) (ht:c≤t*w):0 < t∧c≤t*v:=by
      have ht0:=pos_of_mul_pos_left (hc.trans_le ht) hw.le
      exact ⟨ht0,ht.trans (mul_le_mul_of_nonneg_left hwv ht0.le)⟩
    have hchild (t:ℝ):(t - v⁻¹)*v=t*v - 1:=by
      rw [sub_mul,inv_mul_cancel₀ hv.ne']
    constructor <;> intro t ht
    · change 2≤t*w at ht
      obtain ⟨ht0,htv'⟩:=htv t 2 (by norm_num) ht
      rw [weightSum_succ]
      by_cases hp:Eligible p
      · rw [if_pos (show Eligible p∧(false=false∨3≤t*v) from ⟨hp,Or.inl rfl⟩)]
        have hg:=(g_bounds hp).1.le
        have hvw:v - w=g p*v:=by rw [hpw,if_pos hp]; ring
        have h1:=ih.1 t htv'
        have h2:=ih.2 (t-v⁻¹) (by rw [hchild]; linarith)
        change weightSum base true (t-v⁻¹) i g - v≤v*upperDeficit ((t-v⁻¹)*v) at h2
        rw [hchild] at h2
        have hs:=deficit_step ht0 hwv lowerDeficit_continuous.continuousOn
          (fun s hs=> lowerDeficit_mass_deriv (ht.trans_lt hs.1))
          (fun s hs=> upper_antitone (by change 1≤ s-1; linarith [hs.1])
            (by change 1≤t*v-1; linarith) (by linarith [hs.2]))
        change w - (weightSum base false t i g - g p*weightSum base true (t-v⁻¹) i g)≤_
        change v - weightSum base false t i g≤_ at h1
        rw [hvw] at hs
        exact (show _≤v*lowerDeficit (t*v)+(g p*v)*upperDeficit (t*v-1) by
          linarith only [h1,mul_le_mul_of_nonneg_left h2 hg,hvw]).trans hs
      · rw [if_neg (fun h=> hp h.1)]
        change w - _≤w*lowerDeficit (t*w)
        rw [hpw,if_neg hp]
        exact ih.1 t htv'
    · change 1≤t*w at ht
      obtain ⟨ht0,htv'⟩:=htv t 1 (by norm_num) ht
      rw [weightSum_succ]
      by_cases hp:Eligible p
      · have hg:=(g_bounds hp).1.le
        have hvw:v - w=g p*v:=by rw [hpw,if_pos hp]; ring
        have h1:=ih.2 t htv'
        change weightSum base true t i g - v≤_ at h1
        have hs:=deficit_step ht0 hwv
          (upperDeficit_continuousOn.mono fun s hs=> ht.trans hs.1)
          (fun s hs=> upper_mass_deriv (ht.trans_lt hs.1))
          (fun _ hs=> lower_antitone (by linarith [hs.2]))
        rw [hvw] at hs
        by_cases h3:3≤t*v
        · rw [if_pos (show Eligible p∧(true=false∨3≤t*v) from ⟨hp,Or.inr h3⟩)]
          have h2:=ih.1 (t-v⁻¹) (by rw [hchild]; linarith)
          change v - weightSum base false (t-v⁻¹) i g≤v*lowerDeficit ((t-v⁻¹)*v) at h2
          rw [hchild] at h2
          change weightSum base true t i g - g p*weightSum base false (t-v⁻¹) i g - w≤_
          exact (show _≤v*upperDeficit (t*v)+(g p*v)*lowerDeficit (t*v-1) by
            linarith only [h1,mul_le_mul_of_nonneg_left h2 hg,hvw]).trans hs
        · rw [if_neg (show ¬(Eligible p∧(true=false∨3≤t*v)) from by simp [h3])]
          have he:lowerDeficit (t*v-1)=1:=by
            simp [lowerDeficit,f_initial _ (by linarith:t*v-1≤2)]
          rw [he,mul_one] at hs
          change weightSum base true t i g - w≤_
          exact (show _≤v*upperDeficit (t*v)+g p*v by linarith only [h1,hvw]).trans hs
      · rw [if_neg (fun h=> hp h.1)]
        change _ - w≤w*upperDeficit (t*w)
        rw [hpw,if_neg hp]
        exact ih.2 t htv'
lemma model_lower (base i:ℕ) {t:ℝ} (ht:2≤t*volume (base+i)):
    volume (base+i)*f sieveA (t*volume (base+i))≤weightSum base false t i g:=by
  have h:=(model_bounds base i).1 t ht
  unfold lowerDeficit at h
  linarith only [h]
end EighthRoot

namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology BigOperators
noncomputable section
noncomputable def twinProduct (n:ℕ):ℝ:=∏ p∈primes n,(1 - ((p:ℝ) - 1)⁻¹ ^ 2)
private lemma correction_pos {p:ℕ} (hp:Eligible p):0 < 1 - ((p:ℝ) - 1)⁻¹ ^ 2:=by
  have h:=g_bounds hp
  rw [g_eq hp.1] at h
  nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+((p:ℝ) - 1)⁻¹ by linarith [h.1])]
private lemma correction_antitone:Antitone twinProduct:=by
  intro a b hab
  exact prod_le_prod_of_subset_of_le_one (primes_mono hab)
    (fun p hp=> (correction_pos (mem_primes.mp hp).2).le) (fun p _ _=> by nlinarith)
private lemma one_sub_sum_le_prod (S:Finset ℕ) (a:ℕ→ℝ)
    (ha:∀ p∈S,0≤a p∧a p≤1):
    1 - (∑ p∈S,a p)≤∏ p∈S,(1 - a p):=by
  induction S using Finset.induction_on with
  | empty=> simp
  | @insert p S hp ih=>
    rw [sum_insert hp,prod_insert hp]
    have hp':=ha p (mem_insert_self ..)
    have hS (q:ℕ) (hq:q∈S):=ha q (mem_insert_of_mem hq)
    have hsum:0≤∑ q∈S,a q:=sum_nonneg fun q hq=> (hS q hq).1
    have h:=mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr hp'.2)
    nlinarith only [h,mul_nonneg hp'.1 hsum]
private lemma reciprocal_tail (n:ℕ):
    (∑ p∈Ioc 200 n,((p:ℝ) - 1)⁻¹ ^ 2)≤(1:ℝ)/199:=by
  by_cases hn:200≤n
  · have hset:Ioc 200 n=(Ico 200 n).image (fun p:ℕ=> p+1):=by
      ext p
      simp only [mem_Ioc,mem_image,mem_Ico]
      constructor
      · intro hp
        exact ⟨p-1,⟨by omega,by omega⟩,by omega⟩
      · rintro ⟨q,hq,rfl⟩
        omega
    calc
      _=∑ p∈Ico 200 n,((p:ℝ))⁻¹ ^ 2:=by
        rw [hset,sum_image]
        · simp
        · intro a _ b _ hab
          change a+1=b+1 at hab
          omega
      _≤∑ p∈Ico 200 n,(((p:ℝ)-1)⁻¹ - (((p+1:ℕ):ℝ)-1)⁻¹):=by
        apply sum_le_sum
        intro p hp
        have hp':(200:ℝ)≤p:=by exact_mod_cast (mem_Ico.mp hp).1
        rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        have h1:(0:ℝ) < p:=by linarith
        have h2:(0:ℝ) < (p:ℝ)-1:=by linarith
        have h:((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹=(p:ℝ)⁻¹*((p:ℝ)-1)⁻¹:=by
          field_simp [h1.ne',h2.ne']
          ring
        rw [h,pow_two]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ h2 (by linarith)) (inv_nonneg.mpr h1.le)
      _=(199:ℝ)⁻¹ - ((n:ℝ)-1)⁻¹:=by
        have h:=sum_Ico_sub (fun p:ℕ=> -(((p:ℝ)-1)⁻¹)) hn
        norm_num [sub_neg_eq_add,add_comm,sub_eq_add_neg] at h ⊢
        exact h
      _≤_:=by
        have:(200:ℝ)≤n:=by exact_mod_cast hn
        rw [one_div]
        exact sub_le_self _ (inv_nonneg.mpr (by linarith))
  · have he:Ioc 200 n=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have:=mem_Ioc.mp hp
      omega
    rw [he,sum_empty]
    positivity
set_option maxHeartbeats 4000000 in
private lemma initial_product:(6606:ℝ)/10000≤twinProduct 200:=by
  have h:primes 200={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199}:=by
    decide+kernel
  norm_num [twinProduct,h,Finset.prod_insert]
lemma twinProduct_lower (n:ℕ):(657:ℝ)/1000≤twinProduct n:=by
  by_cases hn:200≤n
  · let T:=primes n \ primes 200
    have hdis:Disjoint (primes 200) T:=disjoint_sdiff
    have hU:primes 200 ∪ T=primes n:=union_sdiff_of_subset (primes_mono hn)
    have hsub:T ⊆ Ioc 200 n:=by
      intro p hp
      obtain ⟨hp',hnp⟩:=mem_sdiff.mp hp
      obtain ⟨hle,hpr⟩:=mem_primes.mp hp'
      exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h=> hnp (mem_primes.mpr ⟨h,hpr⟩)),hle⟩
    have hsum:(∑ p∈T,((p:ℝ) - 1)⁻¹ ^ 2)≤1/199:=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> sq_nonneg _)).trans (reciprocal_tail n)
    have hprod:(198:ℝ)/199≤∏ p∈T,(1 - ((p:ℝ)-1)⁻¹ ^ 2):=by
      apply le_trans (show (198:ℝ)/199≤1 - (∑ p∈T,((p:ℝ)-1)⁻¹ ^ 2) by linarith only [hsum])
      apply one_sub_sum_le_prod
      intro p hp
      exact ⟨sq_nonneg _,by linarith [(correction_pos (mem_primes.mp (mem_sdiff.mp hp).1).2).le]⟩
    rw [twinProduct,← hU,prod_union hdis]
    calc
      _≤((6606:ℝ)/10000)*(198/199):=by norm_num
      _≤_:=mul_le_mul initial_product hprod (by norm_num) (le_trans (by norm_num) initial_product)
  · exact (show (657:ℝ)/1000≤6606/10000 by norm_num).trans
      (initial_product.trans (correction_antitone (by omega)))
noncomputable def twinConstant:ℝ:=⨅ n,twinProduct n
lemma twinConstant_lower:(657:ℝ)/1000≤twinConstant:=le_ciInf twinProduct_lower
lemma twinProduct_limit:Tendsto twinProduct atTop (𝓝 twinConstant):=
  tendsto_atTop_ciInf correction_antitone ⟨657/1000,fun _ ⟨n,hn⟩=> hn ▸ twinProduct_lower n⟩
noncomputable def K:ℝ:=2*twinConstant*exp (-eulerMascheroniConstant)
lemma K_pos:0 < K:=by
  have:0 < twinConstant:=lt_of_lt_of_le (by norm_num) twinConstant_lower
  unfold K
  positivity
private lemma volume_formula {n:ℕ} (hn:2≤n):
    volume n=2*twinProduct n*(∏ p∈Nat.primesLE n,(1 - (p:ℝ)⁻¹)):=by
  have htwo:2∈Nat.primesLE n:=Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩
  have he:Nat.primesLE n=insert 2 (primes n):=by
    simp [primes,htwo]
  have ht:2 ∉ primes n:=by simp [mem_primes,Eligible]
  conv_rhs=> rw [he,prod_insert ht]
  have hfac (p:ℕ) (hp:p∈primes n):
      1 - g p=(1 - ((p:ℝ) - 1)⁻¹ ^ 2)*(1 - (p:ℝ)⁻¹):=by
    have hpr:=(mem_primes.mp hp).2.1
    have hp2:(2:ℝ)≤p:=by exact_mod_cast hpr.two_le
    rw [g_eq hpr]
    field_simp [(show (p:ℝ)≠0 by linarith),(show (p:ℝ)-1≠0 by linarith)]
    ring
  rw [volume,prod_congr rfl hfac,prod_mul_distrib]
  unfold twinProduct
  push_cast
  ring
lemma volume_limit:Tendsto (fun x:ℝ=> log x*volume ⌊x⌋₊) atTop (𝓝 K):=by
  have hp:=Mertens.E₃.bound''
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at hp
  · have hz:=hp.const_mul (exp (-eulerMascheroniConstant))
    simp only [mul_one] at hz
    have hh:=((twinProduct_limit.comp (tendsto_nat_floor_atTop (α:=ℝ))).const_mul 2).mul hz
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hx2:2≤⌊x⌋₊:=Nat.le_floor (by simpa using hx)
    have he:Nat.primesLE ⌊x⌋₊=(Ioc 0 ⌊x⌋₊).filter Nat.Prime:=by
      ext p
      simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
      exact ⟨fun h=> ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h=> ⟨h.1.2,h.2⟩⟩
    simp only [Function.comp_apply,Pi.div_apply]
    rw [volume_formula hx2,he]
    field_simp [ne_of_gt (Real.log_pos (by linarith:1 < x)),Real.exp_ne_zero]
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact div_ne_zero (exp_ne_zero _) (ne_of_gt (Real.log_pos (by linarith:1 < x)))
lemma volume_limit_nat:Tendsto (fun n:ℕ=> log n*volume n) atTop (𝓝 K):=by
  simpa only [Function.comp_def,Nat.floor_natCast] using
    volume_limit.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
end
end EighthRoot

namespace EighthRoot
open Finset Real Filter
open scoped Classical BigOperators Topology
noncomputable section
abbrev primeProduct (S:Finset ℕ):ℕ:=∏ p∈S,p
lemma product_factors {S:Finset ℕ} (hS:∀ p∈S,p.Prime):
    (primeProduct S).primeFactors=S:=Nat.primeFactors_prod hS
lemma product_pos {S:Finset ℕ} (hS:∀ p∈S,p.Prime):0 < primeProduct S:=
  prod_pos fun p hp=> (hS p hp).pos
lemma product_dvd_iff {S:Finset ℕ} {m:ℕ} (hm:m≠0):
    (∀ p∈S,p.Prime)→(primeProduct S ∣ m ↔ ∀ p∈S,p ∣ m):=by
  intro hS
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    have hs:S ⊆ m.primeFactors:=fun p hp=> Nat.mem_primeFactors.mpr ⟨hS p hp,h p hp,hm⟩
    exact (prod_dvd_prod_of_subset S m.primeFactors id hs).trans (Nat.prod_primeFactors_dvd m)
lemma product_g {S:Finset ℕ} (hS:∀ p∈S,p.Prime):g (primeProduct S)=∏ p∈S,g p:=by
  have h:=Nat.totient_mul_prod_primeFactors (primeProduct S)
  rw [product_factors hS,mul_comm (primeProduct S)] at h
  have ht:(primeProduct S).totient=∏ p∈S,(p-1):=Nat.mul_right_cancel (product_pos hS) h
  have he:(primeProduct S).totient=∏ p∈S,p.totient:=by
    rw [ht]
    exact prod_congr rfl fun p hp=> (Nat.totient_prime (hS p hp)).symm
  simp only [g,he,Nat.cast_prod,prod_inv_distrib]
lemma product_log {S:Finset ℕ} (hS:∀ p∈S,p.Prime):
    Real.log (primeProduct S:ℝ)=∑ p∈S,Real.log p:=by
  rw [Nat.cast_prod,Real.log_prod]
  exact fun p hp=> Nat.cast_ne_zero.mpr (hS p hp).ne_zero
noncomputable def weights (A:Finset (Finset ℕ)) (d:ℕ):ℝ:=
  if d∈A.image primeProduct then (-1) ^ d.primeFactors.card else 0
lemma weights_abs (A:Finset (Finset ℕ)) (d:ℕ):|weights A d|≤1:=by
  unfold weights
  split_ifs <;> simp [abs_pow]
lemma sum_weights (A:Finset (Finset ℕ)) (D:Finset ℕ)
    (hD:A.image primeProduct ⊆ D) (hA:∀ S∈A,∀ p∈S,p.Prime) (a:ℕ→ℝ):
    (∑ d∈D,weights A d*a d)=∑ S∈A,(-1:ℝ)^S.card*a (primeProduct S):=by
  have inj:Set.InjOn primeProduct ↑A:=by
    intro S hS T hT he
    rw [← product_factors (hA S hS),← product_factors (hA T hT),he]
  calc
    _=∑ d∈A.image primeProduct,weights A d*a d:=by
      symm
      apply sum_subset hD
      intro d _ hd
      simp [weights,hd]
    _=∑ S∈A,(-1:ℝ)^S.card*a (primeProduct S):=by
      rw [sum_image inj]
      apply sum_congr rfl
      intro S hS
      have hm:primeProduct S∈A.image primeProduct:=mem_image_of_mem _ hS
      rw [weights,if_pos hm,product_factors (hA S hS)]
lemma sum_weights_model (A:Finset (Finset ℕ)) (D:Finset ℕ) (X:ℝ)
    (hD:A.image primeProduct ⊆ D) (hA:∀ S∈A,∀ p∈S,p.Prime):
    (∑ d∈D,weights A d*(X/(d.totient:ℝ)))=X*(∑ S∈A,∏ p∈S,(-g p)):=by
  rw [sum_weights A D hD hA,mul_sum]
  apply sum_congr rfl
  intro S hS
  simp only [show ∀ p,-g p=(-1:ℝ)*g p by intro p; ring,prod_mul_distrib,prod_const]
  rw [← product_g (hA S hS)]
  unfold g
  ring
lemma sum_weights_dvd (A:Finset (Finset ℕ)) (D:Finset ℕ) (m:ℕ)
    (hm:m≠0) (hD:A.image primeProduct ⊆ D) (hA:∀ S∈A,∀ p∈S,p.Prime):
    (∑ d∈D,if d ∣ m then weights A d else 0)=
      ∑ S∈A,∏ p∈S,(-(if p ∣ m then (1:ℝ) else 0)):=by
  have he (d:ℕ):(if d ∣ m then weights A d else 0)=weights A d*(if d ∣ m then 1 else 0):=by
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_weights A D hD hA]
  apply sum_congr rfl
  intro S hS
  by_cases h:primeProduct S ∣ m
  · have hh:=(product_dvd_iff hm (hA S hS)).mp h
    rw [if_pos h,mul_one]
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    rw [if_pos (hh p hp)]
  · rw [if_neg h,mul_zero]
    have he:∃ p∈S,¬p ∣ m:=by
      rw [product_dvd_iff hm (hA S hS)] at h
      push Not at h
      exact h
    obtain ⟨p,hp,hn⟩:=he
    rw [Finset.prod_eq_zero hp (by simp [hn])]
noncomputable def siftingLimit (N:ℕ):ℝ:=((2:ℝ)*N)^(1/8:ℝ)
lemma siftingLimit_ge (N p:ℕ):p≤⌊siftingLimit N⌋₊ ↔ p^8≤2*N:=by
  have hn:(0:ℝ)≤(2:ℝ)*N:=by positivity
  have hp:(0:ℝ)≤p:=by positivity
  have hz0:0≤ siftingLimit N:=Real.rpow_nonneg hn _
  have he:siftingLimit N ^ (8:ℝ)=(2:ℝ)*N:=by
    rw [siftingLimit,← Real.rpow_mul hn]
    norm_num
  constructor
  · intro h
    have h':(p:ℝ)≤ siftingLimit N:=(Nat.cast_le.mpr h).trans (Nat.floor_le hz0)
    have hpow:=Real.rpow_le_rpow hp h' (by norm_num:(0:ℝ)≤8)
    rw [he,← show ((8:ℕ):ℝ)=8 by norm_num,Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  · intro h
    apply Nat.le_floor
    apply (Real.rpow_le_rpow_iff hp hz0 (by norm_num:(0:ℝ) < 8)).mp
    rw [he,← show ((8:ℕ):ℝ)=8 by norm_num,Real.rpow_natCast]
    exact_mod_cast h
end
end EighthRoot

namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology BigOperators
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions (f f_first_formula)
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge (sieveA)
noncomputable section
abbrev s0:ℝ:=398/100
noncomputable def costMultiplier:ℝ:=(1001/1000)*K
lemma costMultiplier_pos:0 < costMultiplier:=by
  unfold costMultiplier
  exact mul_pos (by norm_num) K_pos
lemma realLog_top:Tendsto (fun n:ℕ=> log n) atTop atTop:=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
lemma volume_zero:Tendsto volume atTop (𝓝 0):=by
  have h:=volume_limit_nat.div_atTop realLog_top
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h2:(2:ℝ)≤n:=by exact_mod_cast hn
  field_simp [ne_of_gt (Real.log_pos (by linarith:1 < (n:ℝ)))]
lemma eventual_cost (r:ℕ):∃ A:ℕ,r≤A∧∀ p:ℕ,A < p→
    log p≤costMultiplier*cost A p:=by
  have h:=volume_limit_nat.add (volume_zero.const_mul (log 2))
  simp only [mul_zero,add_zero] at h
  have hlt:K < costMultiplier:=by
    unfold costMultiplier
    linarith only [K_pos]
  have he:=h.eventually (gt_mem_nhds hlt)
  obtain ⟨A,hA⟩:=eventually_atTop.mp ((he.and (eventually_ge_atTop (1:ℕ))).and (eventually_ge_atTop r))
  refine ⟨A,(hA A le_rfl).2,fun p hp=> ?_⟩
  have hb:A≤p-1:=by omega
  obtain ⟨hl,hm⟩:=(hA (p-1) hb).1
  have hm':(1:ℝ)≤((p-1:ℕ):ℝ):=by exact_mod_cast hm
  have hp0:0 < p-1:=by omega
  have hlp:log (p:ℝ)≤log ((p-1:ℕ):ℝ)+log 2:=by
    have hp':(0:ℝ) < p:=by exact_mod_cast (show 0 < p by omega)
    have hp0':(0:ℝ) < ((p-1:ℕ):ℝ):=by exact_mod_cast hp0
    rw [add_comm,← log_mul (by norm_num:(2:ℝ)≠0) hp0'.ne']
    apply log_le_log hp'
    exact_mod_cast (show p≤2*(p-1) by omega)
  rw [cost,if_neg (not_le_of_gt hp),← div_eq_mul_inv]
  apply (le_div_iff₀ (volume_pos _)).mpr
  have hx:=mul_le_mul_of_nonneg_right hlp (volume_pos (p-1)).le
  change log ((p-1:ℕ):ℝ)*volume (p-1)+log 2*volume (p-1) < costMultiplier at hl
  linarith only [hx,hl]
lemma log_limit (N:ℕ) (hN:0 < N):log (siftingLimit N)=log ((2:ℝ)*N)/8:=by
  rw [siftingLimit,log_rpow (by positivity)]
  ring
lemma siftingLimit_top:Tendsto siftingLimit atTop atTop:=
  (tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/8)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num:(0:ℝ) < 2))
lemma volume_sift_limit:Tendsto (fun N:ℕ=> log ((2:ℝ)*N)*volume ⌊siftingLimit N⌋₊)
    atTop (𝓝 (8*K)):=by
  have h:=(volume_limit.comp siftingLimit_top).const_mul 8
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change 8*(log (siftingLimit N)*volume ⌊siftingLimit N⌋₊)=_
  rw [log_limit N hN]
  ring
lemma volume_sift_limit':Tendsto (fun N:ℕ=> log (N:ℝ)*volume ⌊siftingLimit N⌋₊)
    atTop (𝓝 (8*K)):=by
  have hzero:=(volume_zero.comp (tendsto_nat_floor_atTop.comp siftingLimit_top)).const_mul (log 2)
  simp only [mul_zero] at hzero
  have h:=volume_sift_limit.sub hzero
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change log ((2:ℝ)*N)*volume ⌊siftingLimit N⌋₊ - log 2*volume ⌊siftingLimit N⌋₊=_
  rw [log_mul (by norm_num) (by positivity)]
  ring
noncomputable def budget (N:ℕ):ℝ:=s0/volume ⌊siftingLimit N⌋₊
lemma budget_eq (N:ℕ):budget N*volume ⌊siftingLimit N⌋₊=s0:=by
  unfold budget
  exact div_mul_cancel₀ _ (volume_pos _).ne'
lemma eventual_budget (C:ℝ):∀ᶠ N:ℕ in atTop,
    C+costMultiplier*budget N≤(499/1000:ℝ)*log ((2:ℝ)*N):=by
  have htop:Tendsto (fun N:ℕ=> log ((2:ℝ)*N)) atTop atTop:=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (by norm_num:(0:ℝ) < 2))
  have h0:Tendsto (fun N:ℕ=> C/log ((2:ℝ)*N)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop htop
  have h1:=(tendsto_const_nhds (x:=s0)).div volume_sift_limit
    (mul_ne_zero (by norm_num) K_pos.ne')
  have h:=h0.add (h1.const_mul costMultiplier)
  have hl:0+costMultiplier*(s0/(8*K)) < (499:ℝ)/1000:=by
    unfold costMultiplier
    rw [zero_add,← mul_div_assoc]
    apply (div_lt_iff₀ (mul_pos (by norm_num) K_pos)).mpr
    norm_num [s0]
    linarith only [K_pos]
  have he:=h.eventually (gt_mem_nhds hl)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with N hN hn
  have hlog:0 < log ((2:ℝ)*N):=log_pos (by
    have hn':(1:ℝ)≤(N:ℝ):=by exact_mod_cast hn
    linarith)
  apply (div_le_iff₀ hlog).mp
  change C/log ((2:ℝ)*N)+costMultiplier*(s0/(log ((2:ℝ)*N)*volume ⌊siftingLimit N⌋₊)) < _ at hN
  convert hN.le using 1
  unfold budget
  field_simp [hlog.ne',(volume_pos _).ne']
end
end EighthRoot

namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def W (h : ℕ) : ℝ := ∏ q ∈ (range (h+1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h),
  ((q:ℝ)-1)/(q-2)

lemma Wpos (h : ℕ) : 0 < W h := by
  apply prod_pos
  intro p hp
  have : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  exact div_pos (by linarith) (by linarith)

def keep (h : ℕ) (a : ℕ → ℝ) (p : ℕ) : ℝ := if h.Coprime p then a p else 0

def selected (h b : ℕ) (t : ℝ) (i : ℕ) :=
  (family b false t i).filter (fun S => h.Coprime (primeProduct S))

lemma trunc (h b : ℕ) (t : ℝ) (i : ℕ) (a : ℕ → ℝ) :
    (∑ S ∈ selected h b t i, ∏ p ∈ S, -a p) = weightSum b false t i (keep h a) := by
  rw [selected,sum_filter,weightSum]
  refine sum_congr rfl fun S _ => ?_
  simp only [primeProduct,Nat.coprime_prod_right_iff]
  split_ifs with hs
  · exact prod_congr rfl fun q hq => by rw [keep,if_pos (hs q hq)]
  · push Not at hs
    obtain ⟨q,hq,hn⟩ := hs
    exact (prod_eq_zero hq (by simp [keep,hn])).symm

lemma factor {h b : ℕ} (hh : 0 < h) (hb : h ≤ b) (u : Bool) (t : ℝ) (i : ℕ) :
    weightSum b u t i (keep h g) = W h * weightSum b u t i g := by
  induction i generalizing u t with
  | zero =>
    have he : (range (h+1)).filter (fun q => 2 < q ∧ q.Prime ∧ q ∣ h) =
        (primes b).filter (fun q => q ∣ h) := by
      ext q
      simp only [mem_filter,mem_range,mem_primes,Eligible]
      constructor
      · rintro ⟨hl,ht,hp,hd⟩
        exact ⟨⟨by omega,hp,by omega⟩,hd⟩
      rintro ⟨⟨hl,hp,hn⟩,hd⟩
      have := Nat.le_of_dvd hh hd
      have := hp.two_le
      exact ⟨by omega,by omega,hp,hd⟩
    rw [weightSum_zero,weightSum_zero,W,he,prod_filter,← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hp := (mem_primes.mp hq).2
    have hc : h.Coprime q ↔ ¬q ∣ h := Nat.coprime_comm.trans hp.1.coprime_iff_not_dvd
    by_cases hd : q ∣ h
    · rw [keep,if_neg (mt hc.mp (not_not.mpr hd)),if_pos hd,g_eq hp.1]
      have hq' : (3:ℝ) ≤ q := by exact_mod_cast eligible_three hp
      have h1 : (0:ℝ) < q-1 := by linarith
      have h2 : (0:ℝ) < q-2 := by linarith
      field_simp
      ring
    · rw [keep,if_pos (hc.mpr hd),if_neg hd,one_mul]
  | succ i ih =>
    rw [weightSum_succ,weightSum_succ]
    split_ifs with H
    · have hp : (b+i+1).Prime := H.1.1
      have hd : ¬ (b+i+1) ∣ h := fun d => by have := Nat.le_of_dvd hh d; omega
      rw [ih,ih,show keep h g (b+i+1) = g (b+i+1) from if_pos (hp.coprime_iff_not_dvd.mpr hd).symm]
      ring
    exact ih _ _
end
end EighthRoot

namespace EighthRoot
open Real Filter Finset
lemma modulus_range (B : ℝ) : ∀ᶠ x : ℝ in atTop,
    ⌊(2*x)^(499/1000:ℝ)⌋₊ ≤ ⌊Real.sqrt x / (Real.log x)^B⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/1000)).def
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have xp : 0 < x := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le B),
      Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at hx
  apply Nat.floor_mono
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl B),Real.mul_rpow (by norm_num : (0:ℝ)≤2) xp.le]
  calc
    _ ≤ (2 * x^(499/1000:ℝ)) * ((1/2) * x^(1/1000:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
        hx (by positivity) (by positivity)
    _ = x^(499/1000:ℝ) * x^(1/1000:ℝ) := by ring
    _ = _ := by rw [← Real.rpow_add xp, Real.sqrt_eq_rpow]; norm_num

end EighthRoot
namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def res (h d : ℕ) :=
  if e : h.Coprime d then ((-ZMod.unitOfCoprime h e : (ZMod d)ˣ) : ZMod d).val else 1

lemma res_ok (h d : ℕ) : (res h d).Coprime d := by
  unfold res
  split_ifs
  · exact ZMod.val_coe_unit_coprime _
  exact Nat.coprime_one_left _

lemma res_eq {h d : ℕ} (hd : 1 ≤ d) (hc : h.Coprime d) (p : ℕ) :
    p%d = res h d % d ↔ d ∣ p+h := by
  haveI : NeZero d := ⟨by omega⟩
  change p ≡ res h d [MOD d] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff,res,dif_pos hc,ZMod.natCast_zmod_val,
    Units.val_neg,ZMod.coe_unitOfCoprime,← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]

def inputs (X : ℕ) := (range (X+1)).filter Nat.Prime
def theta (h X d : ℕ) : ℝ := ∑ p ∈ inputs X, if d ∣ p+h then log p else 0
def level (X : ℕ) := Icc 1 ⌊(2*(X:ℝ))^(499/1000:ℝ)⌋₊

lemma distribution (h : ℕ) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, ∀ D ⊆ level X, (∀ d ∈ D, h.Coprime d) →
      ∀ w : ℕ → ℝ, (∀ d ∈ D, |w d| ≤ 1) →
      (∑ d ∈ D, w d * (X / (d.totient:ℝ))) - C*X/(log X)^2 ≤
        ∑ d ∈ D, w d * theta h X d := by
  obtain ⟨B,C,H⟩ := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov 2 (by norm_num)
  refine ⟨C,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (modulus_range B),ht.eventually_ge_atTop 2] with X hb hx
  intro D hD hc w hw
  have hh := H X hx (res h) (res_ok h)
  rw [Nat.floor_natCast, Real.rpow_two] at hh
  suffices |∑ d ∈ D, w d * (theta h X d - X/(d.totient:ℝ))| ≤ C*X/(log X)^2 by
    simp only [mul_sub,sum_sub_distrib] at this
    linarith only [(abs_le.mp this).1]
  apply le_trans _ hh
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (hD.trans (Icc_subset_Icc_right hb)) (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro d hd
  rw [abs_mul,theta,← sum_filter,inputs,filter_filter]
  simp_rw [← res_eq (mem_Icc.mp (hD hd)).1 (hc d hd)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)
end
end EighthRoot

namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge
noncomputable section

lemma margin : (576:ℝ)/100 < 8*K*f sieveA s0 := by
  rw [f_first_formula sieveA (show 2 ≤ s0 by norm_num) (show s0 ≤ 4 by norm_num)]
  have he : exp (-eulerMascheroniConstant) * exp eulerMascheroniConstant = 1 := by
    rw [← exp_add,neg_add_cancel,exp_zero]
  have hl : (1091:ℝ)/1000 < log (s0-1) := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 3/(s0-1) by norm_num)
    rw [log_div (by norm_num) (by norm_num : s0-1 ≠ 0)] at h
    norm_num [s0] at h ⊢
    linarith only [h,Real.log_three_gt_d9]
  have hm := mul_le_mul twinConstant_lower hl.le (by norm_num : (0:ℝ) ≤ 1091/1000)
    (le_trans (by norm_num) twinConstant_lower)
  unfold K sieveA
  calc
    _ < 32*twinConstant*log (s0-1)/s0 := by
      rw [div_eq_mul_inv]
      unfold s0 at *
      linarith only [hm]
    _ = _ := by linear_combination (-32*twinConstant*log (s0-1)/s0) * he

lemma support (h : ℕ) :
    ∃ b : ℕ, h ≤ b ∧ ∀ᶠ X : ℕ in atTop, ∃ i : ℕ, b+i = ⌊siftingLimit X⌋₊ ∧
      (selected h b (budget X) i).image primeProduct ⊆ Icc 1 ⌊(2*(X:ℝ))^(499/1000:ℝ)⌋₊ := by
  obtain ⟨b,hb,hc⟩ := eventual_cost h
  let L := ∑ p ∈ range (b+1), log p
  refine ⟨b,hb,?_⟩
  filter_upwards [eventual_budget L,(tendsto_nat_floor_atTop.comp siftingLimit_top).eventually_ge_atTop b,
    eventually_gt_atTop 0] with X hl hz hx
  let i := ⌊siftingLimit X⌋₊ - b
  have hi : b+i = ⌊siftingLimit X⌋₊ := Nat.add_sub_of_le hz
  refine ⟨i,hi,?_⟩
  intro d hd
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
  have hs := (mem_filter.mp hS).1
  have hp : ∀ p ∈ S, p.Prime := fun p h => (mem_primes.mp (family_subset hs h)).2.1
  have hd0 := product_pos hp
  refine mem_Icc.mpr ⟨hd0,Nat.le_floor ?_⟩
  apply (log_le_log_iff (by exact_mod_cast hd0) (by positivity)).mp
  rw [log_rpow (by positivity),product_log hp]
  have ht := family_cost (by rw [hi,budget_eq]; norm_num [s0]) hs
  refine le_trans ?_ (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht costMultiplier_pos.le)) hl)
  have hsub : S.filter (fun p => p ≤ b) ⊆ range (b+1) :=
    fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  apply le_trans _ (add_le_add (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => log_natCast_nonneg p)) le_rfl)
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  split_ifs with h
  · rw [cost,if_pos h,mul_zero,add_zero]
  · rw [zero_add]; exact hc p (by omega)

lemma amount {h b X i : ℕ} (hh : 0 < h) (hb : h ≤ b) (hi : b+i = ⌊siftingLimit X⌋₊) :
    W h * (volume ⌊siftingLimit X⌋₊ * f sieveA s0) ≤
      ∑ S ∈ selected h b (budget X) i, ∏ p ∈ S, -g p := by
  rw [trunc,factor hh hb]
  apply mul_le_mul_of_nonneg_left _ (Wpos h).le
  have H := model_lower b i (t:=budget X) (by rw [hi,budget_eq]; norm_num [s0])
  rwa [hi,budget_eq] at H
end
end EighthRoot

namespace EighthRoot
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def survivors (h X : ℕ) := (range X).filter fun p => p.Prime ∧ X+h < (p+h).minFac ^ 8
def pool (h X : ℕ) := survivors h X ∪ insert X (range (h+1))

lemma detect {h X p : ℕ} (hh : 0 < h) (heven : Even h) (hx : h ≤ X) (hp : p ∈ inputs X)
    (hn : p ∉ pool h X) :
    ∃ q ∈ primes ⌊siftingLimit X⌋₊, h.Coprime q ∧ q ∣ p+h := by
  obtain ⟨hl,pr⟩ := mem_filter.mp hp
  rw [mem_range] at hl
  simp only [pool,mem_union,mem_insert,mem_range,survivors,mem_filter] at hn
  have ht := pr.two_le
  have eh := Nat.even_iff.mp heven
  have hq := Nat.minFac_prime (show p+h ≠ 1 by omega)
  have hd := Nat.minFac_dvd (p+h)
  have hc : ¬ (p+h).minFac ∣ h := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq hq pr).mp ((Nat.dvd_add_left he).mp hd)
    have hh' : 0 < h := by omega
    have := Nat.le_of_dvd hh' he
    omega
  have ne : (p+h).minFac ≠ 2 := by
    intro he
    apply hc
    rw [he,Nat.dvd_iff_mod_eq_zero]; exact eh
  have hu : (p+h).minFac^8 ≤ X+h := by
    by_contra! hlt
    exact hn (Or.inl ⟨by omega,pr,hlt⟩)
  exact ⟨_,mem_primes.mpr ⟨(siftingLimit_ge X _).mpr (by omega),hq,ne⟩,
    (hq.coprime_iff_not_dvd.mpr hc).symm,hd⟩

lemma bound {h b X i : ℕ} (he : Even h) (hh : 0 < h) (hx : h ≤ X)
    (hi : b+i = ⌊siftingLimit X⌋₊)
    (A : Finset (Finset ℕ)) (ha : A = selected h b (budget X) i)
    (D : Finset ℕ) (hd : A.image primeProduct ⊆ D)
    (hp : ∀ S ∈ A, ∀ p ∈ S, p.Prime) :
    (∑ d ∈ D, weights A d * theta h X d) ≤ ((survivors h X).card + ((h:ℝ)+2))*log X := by
  have hl := log_natCast_nonneg X
  unfold theta
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ inputs X, if p ∈ pool h X then log X else 0 := by
      refine sum_le_sum fun p hP => ?_
      let a := fun q : ℕ => if q ∣ p+h then (1:ℝ) else 0
      have hw : (∑ d ∈ D, weights A d * (if d ∣ p+h then log p else 0)) =
          weightSum b false (budget X) i (keep h a) * log p := by
        have h1 (d : ℕ) : weights A d * (if d ∣ p+h then log p else 0) =
            (if d ∣ p+h then weights A d else 0) * log p := by split_ifs <;> simp
        simp_rw [h1]
        rw [← sum_mul,sum_weights_dvd A D (p+h) (by omega) hd hp,ha,trunc]
      rw [hw]
      have hm := (pointwise b i (keep h a) (by intro q; simp only [keep,a]; split_ifs <;> simp)).1 (budget X)
      rw [hi] at hm
      apply le_trans (mul_le_mul_of_nonneg_right hm (log_natCast_nonneg _))
      split_ifs with hpool
      · have hv : (∏ q ∈ primes ⌊siftingLimit X⌋₊, (1 - keep h a q)) ≤ (1:ℝ) := by
          apply prod_le_one
          all_goals intro q _; unfold keep a; split_ifs <;> norm_num
        apply le_trans (mul_le_of_le_one_left (log_natCast_nonneg p) hv)
        obtain ⟨h1,h2⟩ := mem_filter.mp hP
        exact log_le_log (by exact_mod_cast h2.pos)
          (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp h1))
      · obtain ⟨q,hq,hc,hdiv⟩ := detect hh he hx hP hpool
        rw [prod_eq_zero hq (by rw [keep,if_pos hc]; simp [a,hdiv]),zero_mul]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      have hs : (inputs X).filter (· ∈ pool h X) ⊆ pool h X := fun _ h => (mem_filter.mp h).2
      have hu := (card_le_card hs).trans (card_union_le (survivors h X) (insert X (range (h+1))))
      have hv := card_insert_le X (range (h+1))
      rw [card_range] at hv
      exact_mod_cast (show ((inputs X).filter (· ∈ pool h X)).card ≤ (survivors h X).card + (h+2) by omega)
end
end EighthRoot

open EighthRoot Finset Real Filter
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions (f)
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge (sieveA)
open scoped Topology Classical

theorem OMA.solution : OMA.R_oeis_a087243_R2_H1_R1.H1 := by
  intro h hh he
  change ∀ᶠ X : ℕ in atTop, 23/4 * (W h * X / (log X)^2) ≤ ((survivors h X).card:ℝ)
  obtain ⟨C,hC⟩ := distribution h
  obtain ⟨b,hb,hb'⟩ := support h
  have hw := Wpos h
  have ht : Tendsto (fun n : ℕ => log n ^ 2 / (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ((((volume_sift_limit'.mul_const (f sieveA s0)).const_mul (W h)).sub
    ((tendsto_const_nhds (x:=C)).div_atTop realLog_top)).sub (ht.const_mul ((h:ℝ)+2)))
  have hm := hl.eventually_const_le (show 23/4*W h < _ by nlinarith [margin])
  filter_upwards [hC,hb',hm,eventually_ge_atTop h,eventually_gt_atTop 1] with X hc hs hm hx hx1
  obtain ⟨i,hi,hd⟩ := hs
  let A := selected h b (budget X) i
  let D := A.image primeProduct
  have hp : ∀ S ∈ A, ∀ p ∈ S, p.Prime :=
    fun S hS p hP => (mem_primes.mp (family_subset (mem_filter.mp hS).1 hP)).2.1
  have hu : ∀ d ∈ D, h.Coprime d := by
    intro d hD
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hD
    exact (mem_filter.mp hS).2
  have H := (hc D hd hu (weights A) (fun d _ => weights_abs A d)).trans
    (bound he hh hx hi A rfl D Subset.rfl hp)
  rw [sum_weights_model A D _ Subset.rfl hp] at H
  have H' := (sub_le_sub (mul_le_mul_of_nonneg_left (amount hh hb hi) (Nat.cast_nonneg (α:=ℝ) X)) le_rfl).trans H
  have h1 : (0:ℝ) < X := by positivity
  have h2 := log_pos (show (1:ℝ) < X by exact_mod_cast hx1)
  field_simp at hm H' ⊢
  apply le_of_mul_le_mul_right _ h2
  linarith only [hm,H']
