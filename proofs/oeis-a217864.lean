import OMAStatements.S_oeis_a217864
import Mathlib

/-!
The mesh comparison is due to @Mapika, reductions/oeis-a217864.R1.lean (8d1ca93346b6).
The empty interval proof is due to @fullstackzach, proofs/oeis-a217864.R1.H2.lean (fa97aaa0a962).
For the Maynard–Tao prime-cluster theorem we reuse the Apache-2.0 development distributed in
PR 189115 by @LordMike (744039350089), adapted from the merged work of @Kay0k1 in PR 92915.
The original credits, including @mucoucah and OpenAI, are retained below.
The interval construction uses shifts that are consecutive multiples of a factorial.
-/

-- Credit: @LordMike
-- The Maynard-Tao prime cluster theorem (namespaces OAI and PrimeCluster, everything before the
-- A217864 declarations) is copied from the merged proof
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
namespace PrimeCluster
def PrimeClusters:Prop :=
 ∀ r:ℕ,∃ k:ℕ,∀ (H:Finset ℕ) (M b:ℕ),k≤H.card → 0<M →
   (∀ p,p.Prime → ∃ x,∀ a∈H,¬ p∣M*x+b+a) →
   ∀ N:ℕ,∃ x,N<x∧r≤(H.filter fun a=>(M*x+b+a).Prime).card
lemma factorial_offset_admissible {k M b:ℕ} {H:Finset ℕ}
   (hcard:H.card=k) (hfac:∀ a∈H,k.factorial∣a)
   (hcop:∀ p,p.Prime → p∣M → ∀ a∈H,¬ p∣b+a) :
   ∀ p,p.Prime → ∃ x,∀ a∈H,¬ p∣M*x+b+a:= by
 classical
 intro p hp
 by_cases hM:p∣M
 · refine ⟨0,?_⟩
   simpa only [mul_zero,zero_add] using hcop p hp hM
 let:Fact p.Prime:= ⟨hp⟩
 have hM':(M:ZMod p)≠0:= fun h=>hM ((ZMod.natCast_eq_zero_iff M p).mp h)
 obtain ⟨r,hr⟩:∃ r:ZMod p,∀ a∈H,r+(a:ZMod p)≠0:= by
   by_cases hpk:p≤k
   · refine ⟨1,?_⟩
     intro a ha
     have hd:= (Nat.dvd_factorial hp.pos hpk).trans (hfac a ha)
     rw [(ZMod.natCast_eq_zero_iff a p).mpr hd,add_zero]
     exact one_ne_zero
   · let T:Finset (ZMod p):= H.image (fun a:ℕ=>-(a:ZMod p))
     have hT:T.card<Fintype.card (ZMod p):= by
       rw [ZMod.card p]
       exact Finset.card_image_le.trans_lt (hcard.symm ▸ Nat.lt_of_not_ge hpk)
     obtain ⟨r,hr⟩:∃ r:ZMod p,r∉T:= by
       by_contra h
       push Not at h
       have heq:T=univF:= Finset.eq_univ_of_forall h
       rw [heq,card_univ] at hT
       exact (lt_irrefl _ hT)
     refine ⟨r,fun a ha h=>hr ?_⟩
     exact mem_imageF.mpr ⟨a,ha,(eq_neg_of_add_eq_zero_left h).symm⟩
 let t:ZMod p:= (M:ZMod p)⁻¹*(r-(b:ZMod p))
 refine ⟨t.val,?_⟩
 intro a ha hd
 have hz:= (ZMod.natCast_eq_zero_iff _ p).mpr hd
 push_cast at hz
 rw [ZMod.natCast_zmod_val] at hz
 have heq:(M:ZMod p)*t+(b:ZMod p)=r:= by
   dsimp [t]
   rw [← mul_assoc,mul_inv_cancel₀ hM',one_mul,sub_add_cancel]
 rw [heq] at hz
 exact hr a ha hz
end PrimeCluster
namespace MaynardH2
open scoped BigOperators
lemma JbM (n:ℕ) :
   1+(n:ℝ)/2≤∑ j∈rangeF (2^n),(1:ℝ)/((j+1:ℕ):ℝ):= by
 induction n with
 | zero=>simp
 | succ n ih =>
   have hpow:2^(n+1)=2^n+2^n:= by ring
   rw [hpow,Finset.sum_range_add]
   have htail:(1:ℝ)/2≤∑ j∈rangeF (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
     have hterm:∀ j∈rangeF (2^n),
         (1:ℝ)/(2*(2^n:ℝ))≤(1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
       intro j hj
       have hjlt:j<2^n:= mem_rangeF.mp hj
       have hpos:(0:ℝ)<((2^n+j+1:ℕ):ℝ):= by positivity
       rw [one_div_le_one_div (by positivity) hpos]
       have hle:2^n+j+1≤2*2^n:= by omega
       exact_mod_cast hle
     calc (1:ℝ)/2
         = (2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):= by
             have hne:(2^n:ℝ)≠0:= by positivity
             field_simp
       _=∑ _j∈rangeF (2^n),(1:ℝ)/(2*(2^n:ℝ)):= by simp [sum_const,nsmul_eq_mul]
       _≤∑ j∈rangeF (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ) :=
             sum_le_sum hterm
   have hcast:((n+1:ℕ):ℝ)=(n:ℝ)+1:= by push_cast; ring
   rw [hcast]
   linarith only [ih,htail]
lemma Jbb (B:ℕ) (hB:1≤B) :
   1≤∑ j∈rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j∈rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):= by
 induction B with
 | zero=>omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1 ≤ m+1:= by omega
     obtain ⟨hlo,hhi⟩:= ih hm
     rw [sum_range_succ]
     constructor
     · have hnn:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith only [hlo,hnn]
     · have hstep:(1:ℝ)/((m+1+1:ℕ):ℝ)^2 ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ)<((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ)<((m+1+1:ℕ):ℝ):= by positivity
         have hdiff:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [hdiff,one_div_le_one_div (by positivity) (by positivity)]
         have hle:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith only [hle]
       linarith only [hstep,hhi]
lemma WX {k L:ℕ} (hL:1≤L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a=>a m=⟨0,hL⟩),
     ∏ i∈univF.erase m,w i (a i) =
   ∏ i∈univF.erase m,∑ b:Fin L,w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have hprod:∏ i∈S,∑ b:Fin L,w i b =
     ∑ f∈(univF:Finset (Fin k → Fin L)).filter (fun f=>f m=⟨0,hL⟩),
       ∏ i∈S,w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f=>fun i _=>f i)
     (fun g=>fun i=>if hi:i∈S then g i hi else ⟨0,hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _=>mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _,by simp only [mem_erase,ne_eq,not_true_eq_false,mem_univ,and_true,↓reduceDIte,S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i∈S
     · simp [hi]
     · have him:i=m:= by
         by_contra hne
         exact hi (mem_eraseF.mpr ⟨hne,mem_univF i⟩)
       subst him
       simp [hi,hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i=>w i (f i))).symm
 exact hprod.symm
lemma Q2 (M_target:ℝ) (B k L:ℕ)
   (hB4:4 ≤ B) (hkB:k = 4*B)
   (hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L = ceil (2*(k:ℝ) *
     ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 have hB1:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have hS0_bounds:= Jbb B hB1
 have hS0_ge:1 ≤ S0:= hS0_bounds.1
 have hS0_lt:S0 < 2:= by
   have hpos:(0:ℝ) < 1/(B:ℝ):= one_div_pos.mpr (cast_posN.mpr hB1)
   linarith only [hpos,hS0_bounds.2]
 have hS1_gt16:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith only [hS1_gt,this]
 set mu:ℝ:= S1/S0 with hmu_def
 have hmu_gt8:8 < mu:= by
   rw [hmu_def, lt_div_iff₀ (by linarith only [hS0_ge])]
   linarith only [hS0_lt,hS1_gt16]
 have hmu_ge1:1 ≤ mu:= by linarith only [hmu_gt8]
 have hk1:1 ≤ k:= by omega
 have hL_eq:L = ceil (2*(k:ℝ)*mu)+B:= hL_def
 have hL_ge_2kmu:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have hsub:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [hsub]
   exact le_ceil _
 have hL_gt_k:k < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
     nlinarith only [hmu_ge1,hkpos]
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= le_ceil _
       _ ≤ (L:ℝ):= by
         have hle:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast hle
   exact_mod_cast lt_of_lt_of_le h1 h2
 have hL1:1 ≤ L:= by omega
 have hBL:B ≤ L:= by omega
 have hL_le:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have hceil:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith only [hmu_ge1]))
   have hLcast:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [hL_eq]; push_cast; ring
   have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast hB4
   nlinarith only [hmu_ge1,hceil,hLcast,hkB_r,hBpos]
 let g:Fin L → ℝ:= fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have hg_nonneg:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have hg_sum_sq:∑ b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (fun j _ => ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [hS0_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_sum:∑ b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [hS1_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_mean:∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact hg_sum
 have hS0_ne:S0 ≠ 0:= by linarith only [hS0_ge]
 have hS1_eq_mu_S0:S1 = mu*S0:= by rw [hmu_def, div_mul_cancel₀ _ hS0_ne]
 have hg_centered:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 = 0:= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑ b:Fin L, (g b)^2):= by
     rw [mul_sum, ← sum_sub_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   rw [h1, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   ring
 have hg_var:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 ≤ (B:ℝ):= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑ b:Fin L, (g b)^2):= by
     simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   have hsq:∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 = (B:ℝ):= by
     have hterm:∀ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 =
         if b.val < B then (1:ℝ) else 0:= by
       intro b; dsimp [g]; split_ifs
       · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
         field_simp
       · ring
     simp_rw [hterm]
     rw [Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ) else 0) L]
     rw [← sum_filter]
     have heq:(rangeF L).filter (· < B) = rangeF B:= by
       ext j; simp only [mem_filter, mem_rangeF]; omega
     rw [heq]
     rw [sum_const, card_range, nsmul_eq_mul, mul_one]
   rw [h1, hsq, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   have hnn:0 ≤ mu^2*S0:= mul_nonneg (sq_nonneg _) (by linarith only [hS0_ge])
   linarith only [hnn]
 let c:(Fin k → Fin L) → ℝ:= fun a =>
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨hk1, hL1, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp only [c]; split_ifs
   · exact prod_nonneg (fun i _ => hg_nonneg (a i))
   · linarith only []
 · intro a hgt
   dsimp only [c]
   rw [if_neg (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:= fun _ => ⟨0, hL1⟩
   have ha0:c a0 = 1:= by
     dsimp only [zero_add,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,Nat.reduceAdd,c,a0]
     have hsum:∑ _i:Fin k, (0+1) = k:= by simp only [zero_add,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
     rw [hsum, if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [if_pos (by omega)]; norm_num
   have hge:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Finset.single_le_sum (f:= fun a => (c a)^2) (fun a _ => sq_nonneg _) (mem_univF a0)
   rw [ha0] at hge
   linarith only [hge]
 · have hI_le:∑ a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine sum_le_sum (fun a _ => ?_)
             dsimp only [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact prod_nonneg (fun i _ => sq_nonneg _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp only [hg_sum_sq,prod_const,card_univ,Fintype.card_fin]
   have hJm_ge:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have hSm_card:Sm.card = k-1:= by simp only [mem_univ,card_erase_of_mem,card_univ,Fintype.card_fin,Sm]
     let W:(Fin k → Fin L) → ℝ:= fun a => ∏ i ∈ Sm, (g (a i))^2
     have hW_nonneg:∀ a, 0 ≤ W a:= fun a => prod_nonneg (fun i _ => sq_nonneg _)
     have hW_sum:∑ a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= WX hL1 m (fun _ b => (g b)^2)
         _ = S0^(k-1):= by simp only [hg_sum_sq,prod_const,hSm_card]
     let Y:(Fin k → Fin L) → ℕ:= fun a => ∑ i ∈ Sm, ((a i).val+1)
     have hgood:∀ a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ hYa
       have hterm:∀ b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have hsum_le:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have heq:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (fun i hi => ?_)
               have hne:i ≠ m:= (mem_eraseF.mp hi).1
               simp [update_of_ne hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp only [c]
           rw [if_pos hsum_le, ← mul_prod_erase _ _ (mem_univF m)]
           simp only [Function.update_self]
           congr 1
           refine prod_congr rfl (fun i hi => ?_)
           have hne:i ≠ m:= (mem_eraseF.mp hi).1
           simp [update_of_ne hne]
         · have hgb:g b = 0:= by dsimp [g]; rw [if_neg hb]
           rw [hgb, zero_mul]
           dsimp only [c]
           split_ifs with hle
           · rw [← mul_prod_erase _ _ (mem_univF m)]
             simp only [Function.update_self,hgb,zero_mul]
           · rfl
       simp_rw [hterm]
       rw [← sum_mul, hg_sum, mul_pow, ← prod_pow]
     have hJm_good:S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (fun a => Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (fun a ha => ?_)
             rw [mem_filter] at ha
             exact (hgood a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
               (fun _ _ _ => sq_nonneg _)
     have hvar_sum:∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a ≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):= by
       have hY_rewrite:∀ a, (Y a:ℝ)-((k-1:ℕ):ℝ)*mu =
           ∑ i ∈ Sm, ((((a i).val+1:ℕ):ℝ)-mu):= by
         intro a
         dsimp [Y]
         rw [Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hSm_card]
       simp_rw [hY_rewrite, sq, Finset.sum_mul_sum, sum_mul]
       rw [sum_comm]
       have hinner:∀ i ∈ Sm,
           ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a ≤
           (B:ℝ)*S0^(k-2):= by
         intro i hi
         rw [sum_comm]
         have hpair:∀ j ∈ Sm,
             ∑ a ∈ Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
             if j = i then
               (∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:= by
           intro j hj
           by_cases hji:j = i
           · subst j
             rw [if_pos rfl]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:= by simp [w]
               have h2:∏ r ∈ Sm.erase i, w r (a r) = ∏ r ∈ Sm.erase i, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp [w, hne]
               rw [h1, h2]; ring
             simp_rw [hrew]
             rw [WX hL1 m w]
             rw [← mul_prod_erase Sm _ hi]
             have h1:∑ b:Fin L, w i b =
                 ∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:= by
               simp only [w, ↓reduceIte]
             have h2:∏ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0^(k-2):= by
               have heq:∀ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0:= by
                 intro r hr
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp only [w, hne, ↓reduceIte, hg_sum_sq]
               rw [prod_congr rfl heq, prod_const]
               have hcard2:(Sm.erase i).card = k-2:= by rw [Finset.card_erase_of_mem hi, hSm_card]; omega
               rw [hcard2]
             rw [h1, h2]
           · rw [if_neg hji]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i ∨ r = j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have hj':j ∈ Sm.erase i:= mem_eraseF.mpr ⟨hji, hj⟩
               rw [← mul_prod_erase (Sm.erase i) (fun r => (g (a r))^2) hj']
               rw [← mul_prod_erase (Sm.erase i) (fun r => w r (a r)) hj']
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:= by simp [w]
               have h2:w j (a j) = ((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:= by simp [w]
               have h3:∏ r ∈ (Sm.erase i).erase j, w r (a r) =
                   ∏ r ∈ (Sm.erase i).erase j, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hnej:r ≠ j:= (mem_eraseF.mp hr).1
                 have hnei:r ≠ i:= (mem_eraseF.mp (mem_eraseF.mp hr).2).1
                 simp [w, hnei, hnej]
               rw [h1, h2, h3]; ring
             simp_rw [hrew]
             rw [WX hL1 m w]
             refine prod_eq_zero hi ?_
             simp only [w, true_or, ↓reduceIte]
             exact hg_centered
         rw [sum_congr rfl hpair]
         simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
         exact mulRight_le hg_var (pow_nonneg (by linarith only [hS0_ge]) _)
       calc ∑ i ∈ Sm, ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
           ≤ ∑ _i ∈ Sm, (B:ℝ)*S0^(k-2):= sum_le_sum hinner
         _ = ((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):= by rw [sum_const, hSm_card, nsmul_eq_mul]
         _ ≤ (k:ℝ)*((B:ℝ)*S0^(k-1)):= by
             have hk_le:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
             have hpow_le:S0^(k-2) ≤ S0^(k-1) :=
               pow_le_pow_right₀ hS0_ge (by omega)
             have hBnn:(0:ℝ) ≤ (B:ℝ):= cast_nonneg B
             have hpnn:0 ≤ S0^(k-2):= pow_nonneg (by linarith only [hS0_ge]) (k-2)
             exact mul_le_mul hk_le (mulLeft_le hpow_le hBnn)
               (mul_nonneg hBnn hpnn) (cast_nonneg k)
         _ = (k:ℝ)*(B:ℝ)*S0^(k-1):= by ring
     have hbad:∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
       have hBpos:(0:ℝ) < (B:ℝ):= cast_posN.mpr hB1
       have hkmu_pos:0 < (k:ℝ)*mu:= mul_pos hkpos (by linarith only [hmu_ge1])
       have hmarkov:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
         rw [mul_sum]
         calc ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), ((k:ℝ)*mu)^2*W a
             ≤ ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
               refine sum_le_sum (fun a ha => ?_)
               rw [mem_filter] at ha
               have hYgt:((L-B:ℕ):ℝ) < (Y a:ℝ):= by exact_mod_cast not_le.mp ha.2
               have hdiff:(k:ℝ)*mu ≤ (Y a:ℝ)-((k-1:ℕ):ℝ)*mu:= by
                 have hksub:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
                 have hmul:((k-1:ℕ):ℝ)*mu ≤ (k:ℝ)*mu :=
                   mulRight_le hksub (by linarith only [hmu_ge1])
                 linarith only [hL_ge_2kmu,hYgt,hmul]
               have hsq:((k:ℝ)*mu)^2 ≤ ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:= by
                 rw [sq, sq]
                 exact mul_self_le_mul_self (le_of_lt hkmu_pos) hdiff
               exact mulRight_le hsq (hW_nonneg a)
           _ ≤ ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a :=
               sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                 (fun a _ _ => mul_nonneg (sq_nonneg _) (hW_nonneg a))
       have hcomb:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):= hmarkov.trans hvar_sum
       have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
       have hden:(0:ℝ) < ((k:ℝ)*mu)^2:= sq_pos_of_pos hkmu_pos
       have hle1:(k:ℝ)*(B:ℝ) ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
         have hmu2:1 ≤ mu^2:= by rw [sq]; exact one_le_mul_of_one_le_of_one_le hmu_ge1 hmu_ge1
         have hk2:(k:ℝ)*(B:ℝ) = (1/4:ℝ)*(k:ℝ)^2:= by rw [hkB_r]; ring
         have h1:(1/4:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*(k:ℝ)^2:= by
           have:= sq_nonneg (k:ℝ); linarith only [this]
         have h2:(1/2:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1 ≤ (k:ℝ)^2*mu^2 :=
             mulLeft_le hmu2 (sq_nonneg _)
           linarith only [h3]
         linarith only [hk2,h1,h2]
       have hcomb2:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by
         calc ((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a
             ≤ (k:ℝ)*(B:ℝ)*S0^(k-1):= hcomb
           _ ≤ (1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1) :=
               mulRight_le hle1 (pow_nonneg (by linarith only [hS0_ge]) _)
           _ = ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by ring
       exact le_of_mul_le_mul_left hcomb2 hden
     have hsplit:∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, hW_sum]
     have hgood_ge:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a:= by linarith only [hbad,hsplit]
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a :=
           mulLeft_le hgood_ge (sq_nonneg S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= hJm_good
   have hsum_Jm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= sum_le_sum (fun m _ => hJm_ge m)
   have hS0_pow:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have hLHS:M_target*(∑ a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have hInn:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (fun a _ => sq_nonneg _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) hInn
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le hI_le (le_max_right _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have hLpos:(0:ℝ) < (L:ℝ):= cast_posN.mpr hL1
     rw [one_div_mul_eq_div, lt_div_iff₀' hLpos]
     have hS0pos:0 < S0^(k-1):= pow_pos (by linarith only [hS0_ge]) (k-1)
     have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
     have hfac:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos hkpos (by linarith only [hmu_ge1])) (by linarith only [hS0_ge])) hS0pos
     have hkey:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le hL_le
               (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith only [hS0_ge]) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [hS0_pow]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith only [hS1_gt]) hfac
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [hS1_eq_mu_S0]; ring
     exact hkey
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le hsum_Jm (one_div_nonneg.mpr (cast_nonneg L))
   linarith only [hLHS,hmid,hRHS]
lemma Jco (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1≤k) (hL:1≤L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤c a) ∧
     (∀ a,L<∑ i:Fin k,((a i).val+1) → c a=0) ∧
     0<∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a=>a m=⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:= by
 let n:ℕ:= max 2 (ceil (16*max M_target 0+32))
 let B:ℕ:= 2^n
 have hn2:2≤n:= le_max_left _ _
 have hB4:4≤B:= by
   calc 4=2^2:= by norm_num
     _≤2^n:= Nat.pow_le_pow_right (by norm_num) hn2
 have hS1_gt:8*max M_target 0+16<∑ j∈rangeF B,(1:ℝ)/((j+1:ℕ):ℝ):= by
   have h1:= JbM n
   have h2:16*max M_target 0+32≤(n:ℝ):= by
     calc 16*max M_target 0+32
         ≤ (ceil (16*max M_target 0+32):ℝ):= le_ceil _
       _≤(n:ℝ):= by exact_mod_cast le_max_right 2 _
   linarith only [h2,h1]
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j∈rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j∈rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1,hL1,c,hc⟩:= Q2 M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k,L,hk1,hL1,c,hc⟩
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def Z2:ArithmeticFunction ℝ :=
 ⟨fun n=>(n:ℝ)⁻¹,by simp⟩
lemma JbX (a b:ℕ) :
   Z2 (a*b)=Z2 a*Z2 b:= by
 change ((↑(a*b):ℝ))⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul,mul_inv]
lemma Jcl:Z2.IsMultiplicative :=
 ⟨by simp [Z2],fun {_ _} _=>JbX _ _⟩
lemma Xg (f g:ArithmeticFunction ℝ) :
   (f*g).pmul Z2=f.pmul Z2*g.pmul Z2:= by
 ext n
 simp only [pmul_apply,mul_apply,sum_mul]
 refine sum_congr rfl (fun x hx=>?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1,JbX]
 ring
def JK (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨fun n=>if Squarefree n∧n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩
lemma VX (W:ℕ):(JK W).IsMultiplicative:= by
 classical
 refine ⟨by simp [JK],?_⟩
 intro a b hab
 change (if Squarefree (a*b)∧(a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a∧a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b∧b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b)∧(a*b).Coprime W) ↔
     (Squarefree a∧a.Coprime W)∧(Squarefree b∧b.Coprime W):= by
   rw [Nat.squarefree_mul hab,Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul hab,cast_mul,mul_inv]
 by_cases ha:Squarefree a∧a.Coprime W
 · by_cases hb:Squarefree b∧b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb]
   · rw [if_neg (fun h=>hb (hc.mp h).2),if_pos ha,if_neg hb,mul_zero]
 · rw [if_neg (fun h=>ha (hc.mp h).1),if_neg ha,zero_mul]
def ZL (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul Z2)*JK W
lemma Vq (W:ℕ):(ZL W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul Jcl).mul (VX W)
lemma JaE (W:ℕ) :
   ZL W*Z2=JK W:= by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul Z2=Z2:= zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul Z2=1:= by
   ext n
   rw [pmul_apply]
   by_cases hn:n=1 <;> simp [hn,one_apply,Z2]
 have hinv:(μ:ArithmeticFunction ℝ).pmul Z2*Z2=1:= by
   calc
     _=(μ:ArithmeticFunction ℝ).pmul Z2*(ζ:ArithmeticFunction ℝ).pmul Z2:= by rw [hzeta]
     _=1:= by rw [← Xg,coe_moebius_mul_coe_zeta,hone]
 rw [ZL,mul_right_comm,hinv,one_mul]
lemma UT (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (hf₁:f 1=1) (hf:∀ j:ℕ,2≤j → f (p^j)=0) :
   (f*g) (p^(k+1))=g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b=>f a*g b),Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,hf₁,one_mul,Nat.div_one,zero_add]
 have hzero:∑ j∈rangeF k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1))=0:= by
   exact sum_eq_zero (fun j _=>by rw [hf _ (by omega),zero_mul])
 rw [hzero,zero_add,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma Yt (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   ZL W (p^(k+1)) =
     JK W (p^(k+1))-Z2 p*JK W (p^k):= by
 unfold ZL
 rw [UT _ _ hp k]
 · rw [pmul_apply,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
   ring
 · rw [pmul_apply]
   simp only [intCoe_apply,isUnit_iff_eq_one,IsUnit.squarefree,moebius_apply_of_squarefree,Int.reduceNeg,cardFactors_one,pow_zero,Int.cast_one,Z2,coe_mk,cast_one,inv_one,mul_one]
 · intro j hj
   rw [pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega),if_neg (by omega),
     Int.cast_zero,zero_mul]
lemma Jb1 (W:ℕ):JK W 1=1 :=
 (VX W).1
lemma Vm (W:ℕ) {p:ℕ} (hp:p.Prime) :
   JK W p=if p∣W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold JK
 change (if Squarefree p∧p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0)=_
 rw [Nat.totient_prime hp,cast_subN hp.one_le,cast_one]
 by_cases h:p∣W
 · simp only [if_pos h,if_neg (fun hc:Squarefree p∧p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h,if_pos ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma Y2 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤k) :
   JK W (p^k)=0:= by
 have hsf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h=>by omega
 simp [JK,hsf]
lemma UJ (W:ℕ) {p:ℕ} (hp:p.Prime) :
   ZL W p =
     if p∣W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= Yt W hp 0
 simp only [pow_zero,zero_add,pow_one] at h
 rw [h,Jb1,mul_one,Vm W hp]
 change (if p∣W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹=_
 by_cases hd:p∣W
 · simp [hd]
 · rw [if_neg hd,if_neg hd]
   have hp':(2:ℝ)≤p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ)≠0:= by linarith only [hp']
   have hb:(p:ℝ)-1≠0:= by linarith only [hp']
   field_simp
   ring
lemma WY (W:ℕ) {p:ℕ} (hp:p.Prime) :
   ZL W (p^2) =
     if p∣W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ)=1+1 by rfl,Yt W hp,
   Y2 W hp (by decide),pow_one,Vm W hp]
 change 0-(p:ℝ)⁻¹*(if p∣W then 0 else ((p:ℝ)-1)⁻¹)=_
 by_cases hd:p∣W <;> simp [hd,mul_comm]
lemma YY (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3≤k):ZL W (p^k)=0:= by
 obtain ⟨j,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [Yt W hp,Y2 W hp (by omega),
   Y2 W hp (by omega),mul_zero,sub_zero]
lemma Yd {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k,3≤k → f (p^k)=0) :
   Summable (fun k:ℕ=>f (p^k)) ∧
   (∑' k:ℕ,f (p^k))=f 1+f p+f (p^2):= by
 have hzero:∀ k∉rangeF 3,f (p^k)=0 :=
   fun k hk=>hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero,?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]
lemma Ur (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,ZL W (p^k)) =
     if p∣W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(Yd (fun _ hk=>YY W hp hk)).2,
   (Vq W).1,UJ W hp,WY W hp]
 by_cases hd:p∣W <;> simp [hd,sub_eq_add_neg]
lemma Qq {f:ℕ → ℝ} (hf₀:f 0=0) (hf₁:f 1=1)
   (hf:∀ n,0≤f n) (hmul:∀ {m n},m.Coprime n → f (m*n)=f m*f n)
   {b:ℕ → ℝ} (hb:∀ n,0≤b n) (hbs:Summable b)
   (hs:∀ p:ℕ,p.Prime → Summable (fun k:ℕ=>f (p^k)))
   (hle:∀ p:ℕ,p.Prime → (∑' k:ℕ,f (p^k))≤1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p,b p)) fun N=>?_
 obtain ⟨hsm,hsum⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf₁ (fun {m n} h=>hmul h) (fun {p} hp=>by simpa only [norm_eq_absR,abs_of_nonneg (hf _)] using hs p hp) N
 have hsub:Summable (fun n:N.smoothNumbers=>f n):= hsm.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n∈S} ↪ N.smoothNumbers :=
   ⟨fun n=>⟨n,Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h=>Subtype.ext (congrArg (fun z:N.smoothNumbers=>(z:ℕ)) h)⟩
 have hS:∑ n∈S,f n=∑ n∈S.attach.map e,f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n∈rangeF N,f n=∑ n∈S,f n:= by
   change _=∑ n∈(rangeF N).erase 0,f n
   by_cases hN:0∈rangeF N
   · rw [← Finset.sum_erase_add _ f hN,hf₀,add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
   ∑ n∈S.attach.map e,f n≤∑' n:N.smoothNumbers,f n :=
     hsub.sum_le_tsum _ (fun n _=>hf n)
   _=∏ p∈N.primesBelow,∑' k:ℕ,f (p^k):= hsum.tsum_eq
   _≤∏ p∈N.primesBelow,Real.exp (b p):= by
     refine prod_le_prod (fun p _=>tsum_nonneg (fun _=>hf _)) (fun p hp=>?_)
     exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
   _=Real.exp (∑ p∈N.primesBelow,b p):= by rw [Real.exp_sum]
   _≤Real.exp (∑' p,b p):= exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _=>hb p)
def Zh (W n:ℕ):ℝ :=
 |ZL W n| *(n:ℝ)^(1/4:ℝ)
lemma JbI (W n:ℕ):0≤Zh W n :=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)
lemma JaO (W:ℕ):Zh W 1=1:= by simp [Zh,(Vq W).1]
lemma Jcb (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   Zh W (a*b)=Zh W a*Zh W b:= by
 rw [Zh,Zh,Zh,
   (Vq W).2 h,abs_mul,cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring
lemma W6 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤k) :
   Zh W (p^k)=0:= by
 simp [Zh,YY W hp hk]
lemma Q8 {W:ℕ} (hW:0<W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,Zh W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(Yd (fun _ hk=>W6 W hp hk)).2,
   JaO]
 have hp2:(2:ℝ)≤p:= by exact_mod_cast hp.two_le
 have hp0:(0:ℝ)<p:= by linarith only [hp2]
 have hp1:(1:ℝ)≤p:= by linarith only [hp2]
 have ha:(0:ℝ)<p-1:= by linarith only [hp2]
 have hpow:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ) :=
   rpow_le_rpow_of_exponent_le hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ)=(p:ℝ)^(1/2:ℝ):= by
   rw [cast_pow,← rpow_natCast,← rpow_mul hp0.le]
   norm_num
 have hnn:0≤(p:ℝ)^(-3/2:ℝ):= rpow_nonneg hp0.le _
 by_cases hd:p∣W
 · simp only [Zh,UJ W hp,WY W hp,
     if_pos hd,abs_neg,abs_of_pos (inv_pos.mpr hp0),abs_zero,zero_mul,add_zero]
   have hpW:(p:ℝ)≤W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs=>rw [← Real.rpow_neg_one,← rpow_add hp0]
     rw [show (-1:ℝ)+1/2=1+-3/2 by norm_num,rpow_add hp0,rpow_one]
   have h:= (mulLeft_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulRight_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith only [h]
 · rw [show Zh W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [Zh,UJ W hp,if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show Zh W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [Zh,WY W hp,if_neg hd,abs_neg,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)),hsq]]
   have hden:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
     linarith only [mul_nonneg hp0.le (show 0≤(p:ℝ)-2 by linarith only [hp2])]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast,← rpow_neg hp0.le,← rpow_add hp0]
     norm_num
   have key:= mulRight_le hden (rpow_nonneg hp0.le (1/2:ℝ))
   rw [mul_assoc,he] at key
   have hsmall:= mulLeft_le hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
   have hmax:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) hnn
   linarith only [key,hsmall,hmax]
lemma Jb0 {W:ℕ} (hW:0<W) :
   Summable (Zh W):= by
 apply Qq (by simp [Zh]) (JaO W)
   (JbI W) (fun h=>Jcb W h)
   (b:= fun p:ℕ=>max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n=>mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp=>(Yd
     (fun _ hk=>W6 W hp hk)).1
 · exact fun _ hp=>Q8 hW hp
lemma VP {W:ℕ} (hW:0<W) :
   Summable (fun n:ℕ=>|ZL W n| *(1+realLog n)):= by
 refine ((Jb0 hW).mul_left 5).of_nonneg_of_le
   (fun n=>mul_nonneg (abs_nonneg _) (by linarith only [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n=0
 · subst n
   simp [Zh]
 have hn1:(1:ℝ)≤n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ)≤1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ)<1/4 by norm_num)
 unfold Zh
 rw [mul_left_comm]
 exact mulLeft_le (by linarith only [hl,hr]) (abs_nonneg _)
lemma U0 {W:ℕ} (hW:0<W) :
   Summable (fun n:ℕ=>‖ZL W n‖):= by
 refine (VP hW).of_nonneg_of_le (fun n=>norm_nonneg _) (fun n=>?_)
 rw [norm_eq_absR]
 conv_lhs=>rw [← mul_one |ZL W n|]
 exact mulLeft_le (by linarith only [log_natCast_nonneg n]) (abs_nonneg _)
lemma QB {W:ℕ} (hW:0<W) :
   ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹)=(W.totient:ℝ)/W:= by
 have hprod:(0:ℝ)<∏ p∈W.primeFactors,(p:ℝ) :=
   prod_pos (fun p hp=>cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have hcast:(W.totient:ℝ)*(∏ p∈W.primeFactors,(p:ℝ)) =
     W*∏ p∈W.primeFactors,((p-1:ℕ):ℝ):= by
   rw [← cast_prod,← cast_prod,← cast_mul,← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p∈W.primeFactors,(1-(p:ℝ)⁻¹) =
       ∏ p∈W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (fun p hp=>?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le,cast_one]
     have hp0:(p:ℝ)≠0:= cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _=(W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff hprod.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])
open scoped Topology
lemma Jcd {W:ℕ} (hW:0<W) :
   (∑' n:ℕ,ZL W n)=(W.totient:ℝ)/W:= by
 have ht:= (Vq W).eulerProduct (U0 hW)
 have he:(fun N:ℕ=>∏ p∈N.primesBelow,∑' k:ℕ,ZL W (p^k))
     =ᶠ[atTop] (fun _=>(W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← QB hW]
   have hsub:W.primeFactors⊆N.primesBelow:= by
     intro p hp
     obtain ⟨hpp,hd,_⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN,hpp⟩
   calc
     ∏ p∈N.primesBelow,∑' k:ℕ,ZL W (p^k) =
         ∏ p∈W.primeFactors,∑' k:ℕ,ZL W (p^k):= by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW=>?_)
       have hpp:= Nat.prime_of_mem_primesBelow hp
       rw [Ur W hpp,
         if_neg (fun hd=>hpW (mem_primeFactors.mpr ⟨hpp,hd,hW.ne'⟩))]
     _=_:= prod_congr rfl (fun p hp=>by
       obtain ⟨hpp,hd,_⟩:= mem_primeFactors.mp hp
       rw [Ur W hpp,if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma Jcm (N:ℕ) :
   ∑ n∈IocF 0 N,Z2 n=(harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl
lemma Ja5 {x:ℝ} (hx:1≤x) {n:ℕ} (hn:0<n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x|≤1+realLog n:= by
 have hn':(0:ℝ)<n:= cast_posN.mpr hn
 by_cases h:1≤x/(n:ℝ)
 · have hlo:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have hhi:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x≠0 by positivity) hn'.ne'] at hlo hhi
   rw [abs_le]
   constructor <;> linarith only [hlo,hhi,log_natCast_nonneg n]
 · have hdiv:x/(n:ℝ)<1:= lt_of_not_ge h
   have hfloor:⌊x/(n:ℝ)⌋₊=0:= Nat.floor_eq_zero.mpr hdiv
   have hle:x≤(n:ℝ):= by
     have:= (div_lt_iff₀ hn').mp hdiv
     linarith only [this]
   simp only [hfloor,harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
   rw [abs_of_nonneg (log_nonnegR hx)]
   linarith only [log_le_log (by positivity:0<x) hle]
lemma UY {W:ℕ} (hW:0<W) :
   ∃ C:ℝ,∀ x:ℝ,1≤x →
     |(∑ d∈IocF 0 ⌊x⌋₊,JK W d) -
       (W.totient:ℝ)/W*realLog x|≤C:= by
 let g:= ZL W
 have hg:= VP hW
 refine ⟨∑' n:ℕ,|g n| *(1+realLog n),fun x hx=>?_⟩
 let F:ℕ → ℝ:= fun n=>g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n∉IocF 0 ⌊x⌋₊,F n=0:= by
   intro n hn
   by_cases hn₀:n=0
   · simp [F,g,hn₀]
   · have hgt:⌊x⌋₊<n:= by
       have:= pos_of_ne_zeroN hn₀
       simp only [memIocF] at hn
       omega
     have hlt:= (Nat.floor_lt (by positivity:0≤x)).mp hgt
     have hdiv:x/(n:ℝ)<1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN hn₀)),one_mul]
       exact hlt
     simp [F,Nat.floor_eq_zero.mpr hdiv]
 have he:(∑ d∈IocF 0 ⌊x⌋₊,JK W d)=∑' n,F n:= by
   rw [tsum_eq_sum hz,← JaE W,sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _=>?_)
   change _=g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [Jcm,Nat.floor_div_natCast]
 have hsum:= (U0 hW).of_norm.mul_right (realLog x)
 rw [he,← Jcd hW,← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*realLog x‖≤|g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*realLog x|≤_
   rw [← mul_sub,abs_mul]
   by_cases hn:n=0
   · simp [g,hn]
   exact mulLeft_le (Ja5 hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:= hg.of_nonneg_of_le (fun n=>norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)
lemma Jaj {N d:ℕ} (hd:0<d) (hdN:d≤N) :
   (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):= by
 have hd':(0:ℝ)<d:= cast_posN.mpr hd
 rw [div_le_iff₀ hd']
 have hq:1≤N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using hdN)
 have hdq:d≤N/d*d:= by simpa only [one_mul] using Nat.mul_le_mul_right d hq
 have hmod:= mod_ltN N hd
 have hdecomp:= div_add_modN N d
 have hle:N≤2*(N/d*d):= by
   rw [mul_comm d (N/d)] at hdecomp
   omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [mul_assoc])
lemma Uj (N:ℕ) (hN:0<N) :
   ∑ p∈(IocF 0 N).filter Nat.Prime,realLog p/(p:ℝ)≤2*realLog N:= by
 classical
 have he:∑ d∈IocF 0 N,vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n∈IocF 0 N,realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
   rfl
 have hN':(0:ℝ)<N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ hN'
 rw [mul_sum]
 calc
   ∑ p∈(IocF 0 N).filter Nat.Prime,(N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d∈IocF 0 N,2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (sum_le_sum (fun p hp=>?_)).trans
       (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
         mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (cast_nonneg _))))
     obtain ⟨hpd,hprime⟩:= mem_filter.mp hp
     rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,← vonMangoldt_apply_prime hprime]
     have h:= mulLeft_le
       (Jaj hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _=2*∑ n∈IocF 0 N,realLog n:= by rw [← mul_sum,he]
   _≤(N:ℝ)*(2*realLog N):= by
     have h:= sum_le_sum (s:= IocF 0 N) (g:= fun _=>realLog N)
       (fun n hn=>log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h
     linarith only [h]
lemma Jbe {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i∈S,0≤w i) :
   ∑ t∈S.powerset,(∏ i∈t,w i)*(∑ i∈t,L i) =
     (∏ i∈S,(1+w i))*∑ i∈S,w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty=>simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha,prod_insert ha,sum_insert ha]
   have hins:∀ t∈S.powerset,
       (∏ i∈insert a t,w i)*(∑ i∈insert a t,L i) =
         w a*((∏ i∈t,w i)*(∑ i∈t,L i))+w a*L a*(∏ i∈t,w i):= by
     intro t ht
     have hat:a∉t:= fun h=>ha (mem_powerset.mp ht h)
     rw [prod_insert hat,sum_insert hat]
     ring
   rw [sum_congr rfl hins,sum_add_distrib,← mul_sum,← mul_sum,
     ih (fun i hi=>hw i (mem_insert_of_memF hi)),← prod_one_add]
   have hn:1+w a≠0:= by linarith only [hw a (mem_insert_selfF a S)]
   have hcancel:(1+w a)*(w a*L a/(1+w a))=w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i∈S,(1+w i)),mul_assoc,mul_add,hcancel]
   ring
lemma W7 {W:ℕ} {s:Finset ℕ}
   (hprime:∀ p∈s,p.Prime) (hW:∀ p∈s,¬ p∣W) :
   JK W (∏ p∈s,p)=∏ p∈s,((p:ℝ)-1)⁻¹:= by
 rw [(VX W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp=>by rw [Vm W (hprime p hp),if_neg (hW p hp)])
lemma Xx {W:ℕ} {T:Finset ℕ}
   (hp:∀ p∈T,p.Prime) (hc:∀ p∈T,¬ p∣W) {x:ℝ} :
   ∑ s∈T.powerset.filter (fun s:Finset ℕ=>(∏ p∈s,(p:ℝ))≤x),
       ∏ p∈s,((p:ℝ)-1)⁻¹ ≤
     ∑ d∈IocF 0 ⌊x⌋₊,JK W d:= by
 classical
 let S:= T.powerset.filter (fun s:Finset ℕ=>(∏ p∈s,(p:ℝ))≤x)
 let g:Finset ℕ → ℕ:= fun s=>∏ p∈s,p
 have hprime:∀ s∈S,∀ p∈s,p.Prime :=
   fun s hs p hps=>hp p (mem_powerset.mp (mem_filter.mp hs).1 hps)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g,primeFactors_prod (hprime s hs),primeFactors_prod (hprime t ht)]
     using congrArg Nat.primeFactors he
 have hsub:S.image g⊆IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s,hs,rfl⟩
   refine memIocF.mpr ⟨prod_pos (fun p hp=>(hprime s hs p hp).pos),le_floor ?_⟩
   rw [show g s=∏ p∈s,p from rfl,cast_prod]
   exact (mem_filter.mp hs).2
 calc
   _=∑ s∈S,JK W (g s):= by
     refine sum_congr rfl (fun s hs=>?_)
     exact (W7 (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _=∑ a∈S.image g,JK W a:= (sum_image hg).symm
   _≤_:= sum_le_sum_of_subset_of_nonneg hsub (fun n _ _=>by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)
lemma WC {W:ℕ} (hW:0<W) :
   ∃ C:ℝ,∀ R:ℝ,2≤R →
     ∏ p∈((IocF 0 ⌊R⌋₊).filter fun p=>p.Prime∧¬ p∣W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C,hC⟩:= UY hW
 refine ⟨2*C,fun R hR=>?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter fun p=>p.Prime∧¬ p∣W
 let w:ℕ → ℝ:= fun p=>((p:ℝ)-1)⁻¹
 let A:= ∏ p∈T,(1+w p)
 let weight:Finset ℕ → ℝ:= fun s=>∏ p∈s,w p
 let value:Finset ℕ → ℝ:= fun s=>∏ p∈s,(p:ℝ)
 have hp:∀ p∈T,p.Prime:= fun p hp=>(mem_filter.mp hp).2.1
 have hc:∀ p∈T,¬ p∣W:= fun p hp=>(mem_filter.mp hp).2.2
 have hw:∀ p∈T,0≤w p:= by
   intro p h
   have h':(2:ℝ)≤p:= by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith only [h'])
 have hA:0≤A:= prod_nonneg (fun p h=>by linarith only [hw p h])
 have hAeq:∑ s∈T.powerset,weight s=A:= (prod_one_add T).symm
 have hm:∑ s∈T.powerset,weight s*realLog (value s) =
     A*∑ p∈T,realLog p/(p:ℝ):= by
   calc
     _=∑ s∈T.powerset,weight s*(∑ p∈s,realLog p):= by
       refine sum_congr rfl (fun s hs=>?_)
       rw [Real.log_prod (fun p h=>cast_ne_zero.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _=A*∑ p∈T,w p*realLog p/(1+w p) :=
       Jbe T w (fun p=>realLog p) hw
     _=_:= by
       congr 1
       refine sum_congr rfl (fun p h=>?_)
       have h2:(2:ℝ)≤p:= by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*realLog p/(1+((p:ℝ)-1)⁻¹)=_
       have he:1+((p:ℝ)-1)⁻¹=p/((p:ℝ)-1):= by
         field_simp [show (p:ℝ)-1≠0 by linarith only [h2]]
         ring
       rw [he]
       field_simp [show (p:ℝ)≠0 by linarith only [h2],show (p:ℝ)-1≠0 by linarith only [h2]]
 have hlog:0<realLog R:= log_posR (by linarith only [hR])
 have hprimeSum:∑ p∈T,realLog p/(p:ℝ)≤2*realLog R:= by
   have hN1:1≤⌊R⌋₊:= le_floor (by norm_num; linarith only [hR])
   have hs:T⊆(IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     fun p h=>mem_filter.mpr ⟨mem_of_mem_filter p h,hp p h⟩
   exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
     div_nonneg (log_natCast_nonneg p) (cast_nonneg _))).trans
     ((Uj ⌊R⌋₊ hN1).trans (mulLeft_le
       (log_le_log (cast_posN.mpr hN1) (floor_le (by linarith only [hR]))) (by norm_num)))
 let bad:= T.powerset.filter (fun s=>¬ value s≤R^4)
 have hbad:∑ s∈bad,weight s≤A/2:= by
   have hh:(4*realLog R)*∑ s∈bad,weight s≤A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _≤∑ s∈bad,weight s*realLog (value s):= by
         refine sum_le_sum (fun s hs=>?_)
         obtain ⟨hS,hlt⟩:= mem_filter.mp hs
         have hlt':= lt_of_not_ge hlt
         have hpow:0<R^(4:ℕ):= by positivity
         have hle:= log_le_log hpow hlt'.le
         rw [log_powR] at hle
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le hle
           (prod_nonneg (fun p hp=>hw p (mem_powerset.mp hS hp)))
       _≤∑ s∈T.powerset,weight s*realLog (value s):= by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs _=>?_)
         have hsT:= mem_powerset.mp hs
         refine mul_nonneg (prod_nonneg (fun p hp=>hw p (hsT hp))) (log_nonnegR ?_)
         exact Finset.one_le_prod (fun p h=>by exact_mod_cast (hp p (hsT h)).one_le)
       _≤_:= hm.trans_le (mulLeft_le hprimeSum hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _≤_:= hh
        _=_:= by ring
 have hsplit:(∑ s∈T.powerset.filter (fun s=>value s≤R^4),weight s) +
     (∑ s∈bad,weight s)=A:= by
   rw [show bad=T.powerset.filter (fun s=>¬ value s≤R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not,hAeq]
 have hpow:(1:ℝ)≤R^(4:ℕ):= one_le_pow₀ (by linarith only [hR])
 have hsmall:= Xx (W:= W) (x:= R^4) hp hc
 change (∑ s∈T.powerset.filter (fun s=>value s≤R^4),weight s)≤_ at hsmall
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 change A≤_
 linarith only [hbad,hsplit,hsmall,hmain]
lemma Jam {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i∈s,f i)-∏ i∈s,g i| ≤
     (∏ i∈s,(|g i|+|f i-g i|))-∏ i∈s,|g i|:= by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih =>
   rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha]
   let D:= (∏ i∈s,(|g i|+|f i-g i|))-∏ i∈s,|g i|
   have hD:0≤D:= (abs_nonneg _).trans ih
   have ha':|f a|≤|g a|+|f a-g a|:= by
     have h:= abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a)=f a by ring] at h
   have hcalc:f a*(∏ i∈s,f i)-g a*(∏ i∈s,g i) =
       f a*((∏ i∈s,f i)-∏ i∈s,g i)+(f a-g a)*(∏ i∈s,g i):= by ring
   rw [hcalc]
   calc
     _≤|f a*((∏ i∈s,f i)-∏ i∈s,g i)| +
         |(f a-g a)*(∏ i∈s,g i)|:= abs_add_le _ _
     _≤(|g a|+|f a-g a|)*D+|f a-g a| *(∏ i∈s,|g i|):= by
       rw [abs_mul,abs_mul,Finset.abs_prod]
       exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
     _=_:= by unfold D; ring
lemma X7 {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i∈s,1≤b i) (hδ:∀ i∈s,0≤δ i) :
   (∏ i∈s,(b i+δ i))-∏ i∈s,b i ≤
     (∏ i∈s,b i)*(Real.exp (∑ i∈s,δ i)-1):= by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,mul_one,sub_add_cancel,Real.exp_sum,← prod_mul_distrib]
 refine prod_le_prod (fun i hi=>by linarith only [hb i hi,hδ i hi]) (fun i hi=>?_)
 calc
   b i+δ i≤b i*(1+δ i):= by linarith only [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
   _≤b i*Real.exp (δ i):= mulLeft_le
     (by simpa [add_comm] using Real.add_one_le_exp (δ i)) (by linarith only [hb i hi])
lemma Ue {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι → Type*} [∀ i,Fintype (α i)] (f g:∀ i,α i → ℝ)
   (w:(∀ i,α i) → ℝ) (C:ℝ) (hC₀:0≤C) (hC:∀ a,|w a|≤C)
   (b δ:ι → ℝ) (hb:∀ i,b i=∑ a:α i,|g i a|)
   (hδ:∀ i,δ i=∑ a:α i,|f i a-g i a|) (hb₁:∀ i,1≤b i) :
   |(∑ a:∀ i,α i,w a*∏ i,f i (a i)) -
     ∑ a:∀ i,α i,w a*∏ i,g i (a i)| ≤
     C*(∏ i,b i)*(Real.exp (∑ i,δ i)-1):= by
 classical
 let u:(∀ i,α i) → ℝ:= fun a =>
   (∏ i,(|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i,|g i (a i)|
 have hu:∀ a,|(∏ i,f i (a i))-∏ i,g i (a i)|≤u a :=
   fun a=>Jam univF (fun i=>f i (a i)) (fun i=>g i (a i))
 have htail:∑ a:∀ i,α i,u a≤(∏ i,b i)*(Real.exp (∑ i,δ i)-1):= by
   simp only [u,sum_sub_distrib]
   rw [← prod_sumT (fun i (a:α i)=>|g i a|+|f i a-g i a|),
     ← prod_sumT (fun i (a:α i)=>|g i a|)]
   simp only [sum_add_distrib,← hb,← hδ]
   exact X7 _ _ _ (fun i _=>hb₁ i)
     (fun i _=>hδ i ▸ sum_nonneg (fun _ _=>abs_nonneg _))
 rw [← sum_sub_distrib]
 calc
   _≤∑ a:∀ i,α i,|w a*(∏ i,f i (a i))-w a*(∏ i,g i (a i))| :=
     abs_sum_le_sum_abs _ _
   _≤∑ a:∀ i,α i,C*u a:= by
     refine sum_le_sum (fun a _=>?_)
     rw [← mul_sub,abs_mul]
     exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
   _≤_:= by rw [← mul_sum,mul_assoc]; exact mulLeft_le htail hC₀
lemma Ja3 (D n:ℕ) (hD:0<D) :
   ∑ j∈rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:= by
 have hstrong:∑ j∈rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:= by
   induction n with
   | zero=>simp
   | succ n ih =>
     rw [sum_range_succ]
     have ha:(0:ℝ)<((D+n:ℕ):ℝ):= by positivity
     have hb:(0:ℝ)<((D+n+1:ℕ):ℝ):= by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:= by
       field_simp
       push_cast
       ring
     have hmono:((D+n+1:ℕ):ℝ)⁻¹≤((D+n:ℕ):ℝ)⁻¹ :=
       inv_anti₀ ha (cast_le.mpr (le_succN _))
     have hstep:= mulRight_le hmono (inv_nonneg.mpr hb.le)
     rw [← he,← sq] at hstep
     rw [show D+(n+1)=D+n+1 by omega]
     exact (add_le_add ih hstep).trans_eq (by ring)
 exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (cast_nonneg _)))
def Jv {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (fun i=>a.erase i)
lemma WV {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   Jv m a⊆a:= by
 cases m with
 | none=>exact Finset.Subset.rfl
 | some i=>exact Finset.erase_subset _ _
def J2 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ :=
 if ab.1.card≤1∧ab.2.card≤1 then
   let a:= Jv m ab.1
   let b:= Jv m ab.2
   let q:= m.elim p (fun _=>p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a∩b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def JJ {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ :=
 if Jv m ab.1=Jv m ab.2 then
   w^(ab.1.card+ab.2.card-(Jv m ab.1).card)
 else 0
lemma Un {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3≤p) (m:Option ι) (ab:Finset ι×Finset ι) :
   |J2 p m ab-JJ ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a,b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= Jv m a
 let b':= Jv m b
 let q:= m.elim p (fun _=>p-1)
 have hq:0<q:= by cases m <;> dsimp [q] <;> linarith only [hp]
 have hw₀:0<w:= inv_pos.mpr (by linarith only [hp])
 have hw₁:w≤1:= inv_le_one_of_one_le₀ (by linarith only [hp])
 have ha:a'.card≤a.card:= card_le_cardF (WV _ _)
 have hb:b'.card≤b.card:= card_le_cardF (WV _ _)
 have hia:(a'∩b').card≤a'.card:= card_le_cardF Finset.inter_subset_left
 have hib:(a'∩b').card≤b'.card:= card_le_cardF Finset.inter_subset_right
 have hsquare:0≤w^2:= sq_nonneg w
 change |(if a.card≤1∧b.card≤1 then
     w^(a.card+b.card) *
       (1+(p^2*(a'∩b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a'=b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
 by_cases hvalid:a.card≤1∧b.card≤1
 · rw [if_pos hvalid]
   obtain hzero | hone | htwo:a'.card+b'.card=0∨a'.card+b'.card=1 ∨
       a'.card+b'.card=2:= by omega
   · have ha₀:a'.card=0:= by omega
     have hb₀:b'.card=0:= by omega
     have he:a'=b':= (Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
     have hi:(a'∩b').card=0:= by omega
     rw [hzero,hi,if_pos he,ha₀]
     simp only [cast_zero,mul_zero,sub_self,zero_div,add_zero,mul_one,Nat.sub_zero,abs_zero]
     linarith only [hsquare]
   · have hi:(a'∩b').card=0:= by omega
     have he:a'≠b':= by intro he; rw [he] at hone; omega
     simp only [hone,hi,cast_one,cast_zero,mul_zero,mul_one,zero_sub,
       if_neg he,sub_zero,abs_mul,abs_of_pos (pow_pos hw₀ _)]
     have hcoef:|1+-p/q|≤w:= by
       cases m with
       | none=>dsimp [q]; rw [neg_div,div_self (by linarith only [hp]),add_neg_cancel,abs_zero]; exact hw₀.le
       | some i =>
         change |1+-p/(p-1)|≤(p-1)⁻¹
         have heq:1+-p/(p-1) =-(p-1)⁻¹:= by
           field_simp [show p-1≠0 by linarith only [hp]]
           ring
         rw [heq,abs_neg,abs_of_pos hw₀]
     have hexp:2≤a.card+b.card+1:= by omega
     calc
       _≤w^(a.card+b.card)*w:= mulLeft_le hcoef (by positivity)
       _=w^(a.card+b.card+1):= (pow_succ _ _).symm
       _≤w^2:= pow_le_pow_of_le_one hw₀.le hw₁ hexp
       _≤_:= by linarith only [hsquare]
   · have ha₁:a'.card=1:= by omega
     have hb₁:b'.card=1:= by omega
     have hab:a.card+b.card=2:= by omega
     rw [htwo,hab,ha₁]
     norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
     by_cases he:a'=b'
     · have hi:(a'∩b').card=1:= by rw [he,Finset.inter_self,hb₁]
       rw [if_pos he,hi,cast_one,mul_one]
       have hwi:w^2*(p-1)=w:= by
         unfold w
         field_simp [show p-1≠0 by linarith only [hp]]
       have heq:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):= by
         rw [mul_sub,hwi]
       rw [heq,abs_mul,abs_of_nonneg hsquare]
       have hcoef:|1+(p^2-p*2)/q-(p-1)|≤1:= by
         cases m with
         | none =>
           have heq:1+(p^2-p*2)/p-(p-1)=0:= by
             field_simp [show p≠0 by linarith only [hp]]
             ring
           rw [show q=p by rfl,heq,abs_zero]; norm_num
         | some i =>
           have heq:1+(p^2-p*2)/(p-1)-(p-1)=(p-2)/(p-1):= by
             field_simp [show p-1≠0 by linarith only [hp]]
             ring
           rw [show q=p-1 by rfl,heq,abs_of_nonneg (div_nonneg (by linarith only [hp]) (by linarith only [hp]))]
           exact (div_le_one₀ (by linarith only [hp])).mpr (by linarith only)
       exact (mulLeft_le hcoef hsquare).trans (by linarith only [hsquare])
     · have hi:(a'∩b').card=0:= by
         by_contra h
         have hi₁:(a'∩b').card=1:= by omega
         exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
           a'.card≤(a'∩b').card)).symm.trans
           (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
             b'.card≤(a'∩b').card)))
       rw [if_neg he,hi,cast_zero,mul_zero,zero_sub,sub_zero,abs_mul,abs_of_nonneg hsquare]
       have hratio:1≤p/q∧p/q≤3/2:= by
         have hlo:q≤p:= by cases m <;> dsimp [q] <;> linarith only
         have hhi:p≤3/2*q:= by cases m <;> dsimp [q] <;> linarith only [hp]
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using hlo),(div_le_iff₀ hq).mpr hhi⟩
       have hcoef:|1+-(p*2)/q|≤2:= by
         rw [neg_div,mul_comm p (2:ℝ),mul_div_assoc,abs_le]
         constructor <;> linarith only [hratio.1,hratio.2]
       simpa only [mul_comm (w^2)] using mulLeft_le hcoef hsquare
 · rw [if_neg hvalid]
   by_cases he:a'=b'
   · have hexp:2≤a.card+b.card-a'.card:= by
       rw [← he] at hb
       omega
     rw [if_pos he,zero_sub,abs_neg,abs_of_pos (pow_pos hw₀ _)]
     exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith only [hsquare])
   · rw [if_neg he,sub_zero,abs_zero]
     positivity
lemma X1 {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ JJ w m ab:= by
 unfold JJ
 split
 · exact pow_nonneg hw _
 · exact le_rfl
lemma Y1 {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι,w^a.card)=(1+w)^Fintype.card ι:= by
 calc
   _=∑ a∈(univF:Finset ι).powerset,∏ _i∈a,w:= by simp only [Finset.powerset_univ,prod_const]
   _=∏ _i:ι,(1+w):= (prod_one_add _).symm
   _=_:= by rw [prod_const,card_univ]
lemma Jb6 {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i=a.erase i ↔ b=a.erase i∨b=insert i (a.erase i):= by
 constructor
 · intro h
   by_cases hi:i∈b
   · right
     rw [← h,Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h,Finset.erase_idem]
   · rw [h,Finset.erase_insert (Finset.notMem_erase _ _)]
lemma Jas {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι,JJ w m (a,b)) =
     w^a.card*m.elim 1 (fun _=>1+w):= by
 classical
 cases m with
 | none =>
   simp only [Option.elim_none,mul_one]
   rw [sum_eq_single a]
   · simp [JJ,Jv]
   · intro b _ hb
     exact if_neg (Ne.symm hb)
   · simp only [mem_univ,not_true_eq_false,IsEmpty.forall_iff]
 | some i =>
   let a₀:= a.erase i
   let a₁:= insert i a₀
   have h₀:i∉a₀:= Finset.notMem_erase _ _
   have h₁:i∈a₁:= mem_insert_selfF _ _
   have hne:a₀≠a₁:= fun he=>h₀ (he.symm ▸ h₁)
   have he₀:a₀.erase i=a₀:= erase_eq_of_notMem h₀
   have he₁:a₁.erase i=a₀:= Finset.erase_insert h₀
   have hcard:a₁.card=a₀.card+1:= Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀,a₁}) (s₂:= univF) (subset_univ _)]
   · rw [sum_insert (by simpa using hne),Finset.sum_singleton]
     change (if a₀=a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀=a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [if_pos he₀.symm,if_pos he₁.symm,hcard,
       show a.card+(a₀.card+1)-a₀.card=a.card+1 by omega,
       add_sub_cancelN,pow_succ,mul_add,mul_one]
   · intro b _ hb
     apply if_neg
     intro h
     have he:b.erase i=a.erase i:= h.symm
     exact hb (by simpa [a₀,a₁] using (Jb6 i a b).mp he)
lemma JaT {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0≤w)
   (m:Option ι) :
   (∑ ab:Finset ι×Finset ι,|JJ w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (fun _ => 1)):= by
 simp only [abs_of_nonneg (X1 hw _ _), sum_prod_type,
   Jas,← sum_mul,Y1]
 cases m <;> simp [pow_succ]
lemma V0 {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3≤p)
   (m:Option ι) :
   (∑ ab:Finset ι×Finset ι,|J2 p m ab-JJ ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι×Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):= by
 calc
   _≤∑ _ab:Finset ι×Finset ι,2*((p-1)⁻¹)^(2:ℕ) :=
     sum_le_sum (fun ab _=>Un hp m ab)
   _=_:= by rw [sum_const,card_univ,nsmul_eq_mul]; ring
lemma Xz (D N:ℕ) (hD:0<D) :
   (∑ j∈IocF D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:= by
 have he:(∑ j∈IocF D N,((j:ℝ)⁻¹)^2) =
     ∑ j∈rangeF (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:= by
   symm
   refine sum_nbij' (fun j=>D+j+1) (fun j=>j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have hj':= mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega,by omega⟩
   · intro j hj
     obtain ⟨hl,hu⟩:= memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl,_⟩:= memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact Ja3 D (N-D) hD
def Jy (W:ℕ) (R:ℝ):Finset ℕ :=
 (IocF 0 ⌊R⌋₊).filter (fun p=>p.Prime∧¬ p∣W)
lemma J9 {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈Jy W R) :
   p.Prime:= (mem_filter.mp hp).2.1
lemma Yb {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈Jy W R) :
   ¬ p∣W:= (mem_filter.mp hp).2.2
def JQ (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹
lemma Yc {p:ℕ} (hp:p.Prime):0≤JQ p:= by
 have hp₂:(2:ℝ)≤p:= by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith only [hp₂])
lemma QX {D W:ℕ} (hD:0<D)
   (hW:∀ p≤D,p.Prime → p∣W) (R:ℝ) :
   ∑ p∈Jy W R,(JQ p)^2≤4/(D:ℝ):= by
 have hsub:Jy W R⊆IocF D ⌊R⌋₊:= by
   intro p hp
   have hbound:D<p:= lt_of_not_ge (fun h=>Yb hp (hW p h (J9 hp)))
   exact memIocF.mpr ⟨hbound,(memIocF.mp (mem_of_mem_filter p hp)).2⟩
 have hpoint:∀ p∈Jy W R,(JQ p)^2≤4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have hp₂:(2:ℝ)≤p:= by exact_mod_cast (J9 hp).two_le
   have hp₀:(0:ℝ)<p:= by linarith only [hp₂]
   have hle:JQ p≤2*(p:ℝ)⁻¹:= by
     unfold JQ
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith only [hp₂]) hp₀,one_mul]
     linarith only [hp₂]
   have hs:= pow_le_pow_left₀ (Yc (J9 hp)) hle 2
   exact hs.trans_eq (by ring)
 calc
   _≤∑ p∈Jy W R,4*((p:ℝ)⁻¹)^2:= sum_le_sum hpoint
   _≤∑ p∈IocF D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2 :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
   _≤_:= by
     rw [← mul_sum,div_eq_mul_inv]
     exact mulLeft_le (Xz D ⌊R⌋₊ hD) (by norm_num)
lemma Vu {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2≤D) (hW:∀ p≤D,p.Prime → p∣W) (R:ℝ) (m:Option ι)
   (v:(Jy W R → Finset ι×Finset ι) → ℝ) {C:ℝ} (hC:0≤C)
   (hv:∀ a,|v a|≤C) :
   |(∑ a:Jy W R → Finset ι×Finset ι,v a*∏ p:Jy W R,J2 p m (a p)) -
     ∑ a:Jy W R → Finset ι×Finset ι,
       v a*∏ p:Jy W R,JJ (JQ p) m (a p)| ≤
   C*(∏ p∈Jy W R,(1+JQ p))^(Fintype.card ι+m.elim 0 (fun _=>1)) *
     (Real.exp (8*(Fintype.card (Finset ι×Finset ι):ℝ)/D)-1):= by
 classical
 let T:= Jy W R
 let K:ℝ:= Fintype.card (Finset ι×Finset ι)
 let n:= Fintype.card ι+m.elim 0 (fun _=>1)
 let b:T → ℝ:= fun p=>(1+JQ p)^n
 let δ:T → ℝ:= fun p=>∑ ab:Finset ι×Finset ι,
   |J2 (p:ℕ) m ab-JJ (JQ p) m ab|
 have hb:∀ p:T,1≤b p:= fun p=>one_le_pow₀
   (by linarith only [Yc (J9 p.2)])
 have h:= Ue (ι:= T) (α:= fun _=>Finset ι×Finset ι)
   (fun p=>J2 (p:ℕ) m) (fun p=>JJ (JQ p) m)
   v C hC hv b δ (fun p=>(JaT
     (Yc (J9 p.2)) m).symm) (fun _=>rfl) hb
 have hδ:∑ p:T,δ p≤8*K/(D:ℝ):= by
   calc
     _≤∑ p:T,(2*K)*(JQ p)^2:= by
       refine sum_le_sum (fun p _=>?_)
       have hprime:= J9 p.2
       have hdvd:= Yb p.2
       have hgt:D<(p:ℕ):= lt_of_not_ge (fun he=>hdvd (hW p he hprime))
       have hp3:3≤(p:ℕ):= by omega
       exact V0 (by exact_mod_cast hp3) m
     _=2*K*∑ p∈T,(JQ p)^2:= by
       rw [← mul_sum]
       exact congrArg (fun x:ℝ=>2*K*x)
         (Finset.sum_subtype T (fun _=>Iff.rfl) (fun p=>(JQ p)^2)).symm
     _≤2*K*(4/(D:ℝ)):= mulLeft_le
       (QX (by omega) hW R) (mul_nonneg (by norm_num) (cast_nonneg _))
     _=_:= by ring
 have he:(∏ p:T,b p)=(∏ p∈T,(1+JQ p))^n:= by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _=>Iff.rfl) (fun p=>(1+JQ p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
   (mul_nonneg hC (pow_nonneg (prod_nonneg (fun p hp =>
     by linarith only [Yc (J9 hp)])) _)))
lemma Q3 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0<M)
   (hadm:∀ p,p.Prime → ∃ x,∀ i,¬ p∣M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ,0<W∧M∣W∧ν<W∧ν ≡ b [MOD M] ∧
     (∀ p≤D,p.Prime → p∣W) ∧
     (∀ i,(ν+h i).Coprime W) ∧
     (∀ p,p.Prime → ¬ p∣W → Injective (fun i=>h i%p)):= by
 classical
 let δ:ι×ι → ℕ:= fun ij=>if ij.1=ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:= M*(D.factorial*∏ ij:ι×ι,δ ij)
 have hδ:∀ ij,0<δ ij:= by
   intro ij
   unfold δ
   split_ifs with hi
   · exact Nat.one_pos
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0<W:= mul_posN hM (mul_posN (Nat.factorial_pos D)
   (prod_pos (fun ij _=>hδ ij)))
 have hMW:M∣W:= dvd_mul_right _ _
 have hpW:∀ p≤D,p.Prime → p∣W:= by
   intro p hp hp'
   exact ((hp'.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:= fun p=>if hp:p.Prime then Classical.choose (hadm p hp) else 0
 have ha:∀ p,p.Prime → ∀ i,¬ p∣M*a p+b+h i:= by
   intro p hp i
   rw [show a p=Classical.choose (hadm p hp) by exact dif_pos hp]
   exact Classical.choose_spec (hadm p hp) i
 let z:= Nat.chineseRemainderOfFinset a id W.primeFactors
   (fun p hp=>(prime_of_mem_primeFactors hp).ne_zero)
   (fun p hp q hq hpq=>(Nat.coprime_primes (prime_of_mem_primeFactors hp)
     (prime_of_mem_primeFactors hq)).mpr hpq)
 let ν:= (M*(z:ℕ)+b)%W
 refine ⟨W,ν,hW,hMW,mod_ltN _ hW,?_,hpW,?_,?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd hMW).trans (Nat.modEq_modulus_mul_add_iff.mp (ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p,hp,hdiv,hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:= z.2 p (mem_primeFactors.mpr ⟨hp,hdW,hW.ne'⟩)
   have hmod:ν+h i ≡ M*a p+b+h i [MOD p] :=
     (((Nat.mod_modEq _ _).of_dvd hdW).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (modEq_zero_iff_dvd.mp (hmod.symm.trans (modEq_zero_iff_dvd.mpr hdiv)))
 · intro p hp hnp i j hij
   by_contra hne
   have hdist:p∣Nat.dist (h i) (h j):= by
     obtain hle | hle:= le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le hle]
       exact (Nat.modEq_iff_dvd' hle).mp hij
     · rw [Nat.dist_eq_sub_of_le_right hle]
       exact (Nat.modEq_iff_dvd' hle).mp (Eq.symm hij)
   have hd:δ (i,j)∣∏ ij:ι×ι,δ ij :=
     Finset.dvd_prod_of_mem δ (mem_univF (i,j))
   have hv:δ (i,j)=Nat.dist (h i) (h j):= if_neg hne
   exact hnp (((hv ▸ hdist:p∣δ (i,j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
def YT (n:ℕ):ℝ:= if n.Prime then realLog n else 0
lemma X9 {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i,(n i).Prime → realLog (n i)≤L) :
   ∑ i:ι,YT (n i) ≤
     (((univF:Finset ι).filter fun i=>(n i).Prime).card:ℝ)*L:= by
 unfold YT
 rw [← sum_filter]
 calc
   _≤∑ _i∈(univF:Finset ι).filter (fun i=>(n i).Prime),L :=
     sum_le_sum (fun i hi=>hL i (mem_filter.mp hi).2)
   _=_:= by rw [sum_const,nsmul_eq_mul]
lemma VL {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0≤L)
   (hlog:∀ n∈S,∀ i,(f n i).Prime → realLog (f n i)≤L)
   (h:(r:ℝ)*L*(∑ n∈S,u n^2) <
     ∑ n∈S,u n^2*∑ i:ι,YT (f n i)) :
   ∃ n∈S,r≤((univF:Finset ι).filter fun i=>(f n i).Prime).card:= by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine sum_le_sum (fun n hnS=>?_)
 have hcard:(((univF:Finset ι).filter fun i=>(f n i).Prime).card:ℝ)≤r :=
   cast_le.mpr (hn n hnS).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulLeft_le ((X9 (f n) (hlog n hnS)).trans
   (mulRight_le hcard hL)) (sq_nonneg _)
lemma Q4 {M b n N:ℕ} (h:M*N+b<n)
   (hmod:n ≡ b [MOD M]) :
   ∃ x,N<x∧n=M*x+b:= by
 have hbn:b≤n:= by omega
 obtain ⟨x,hx⟩:= (Nat.modEq_iff_dvd' hbn).mp hmod.symm
 have hnx:n=M*x+b:= by omega
 refine ⟨x,?_,hnx⟩
 by_contra! hle
 exact (not_le_of_gt h) (hnx ▸ add_le_add_rightN (Nat.mul_le_mul_left _ hle) _)
def Zc {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)
def ZD {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)
def Zg {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val=0 then 0 else ⌊ZD R j⌋₊) ⌊Zc R j⌋₊
lemma U3 {L:ℕ} {R:ℝ} (hR:1≤R) (j:Fin L) :
   ZD R j≤Zc R j:= by
 unfold ZD Zc
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast le_succN j.val) (cast_nonneg L))
lemma Jb8 {L:ℕ} {R:ℝ} (hR:1≤R) (j:Fin L) :
   Zc R j≤R:= by
 unfold Zc
 conv_rhs=>rw [← rpow_one R]
 exact rpow_le_rpow_of_exponent_le hR ((div_le_one₀ (cast_posN.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma Jb5 {L:ℕ} {R:ℝ} (hR:1≤R) (j:Fin L) :
   Zg R j⊆IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨hlo,hhi⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt hlo,
   hhi.trans (floor_mono (Jb8 hR j))⟩
lemma Jbn {L:ℕ} {R:ℝ} (hR:1≤R) {i j:Fin L} (hij:i≠j) :
   Disjoint (Zg R i) (Zg R j):= by
 suffices H:∀ a b:Fin L,a<b → Disjoint (Zg R a) (Zg R b) by
   obtain h | h:= lt_or_gt_of_ne hij
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have hab:a.val<b.val:= h
 have hb:b.val≠0:= by omega
 unfold Zg
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast Nat.succ_le_of_lt hab) (cast_nonneg L))
lemma Jbg {ι:Type*} [Fintype ι] {L:ℕ} (hL:0<L)
   {R:ℝ} (hR:1≤R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i,((a i).val+1)≤L) (hn:∀ i,n i∈Zg R (a i)) :
   (∏ i,(n i:ℝ))≤R:= by
 have hR₀:0<R:= by linarith only [hR]
 have hexp:(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:= by
   rw [← sum_div,div_le_one₀ (cast_posN.mpr hL),← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _≤∏ i,Zc R (a i):= by
     refine prod_le_prod (fun i _=>cast_nonneg _) (fun i _=>?_)
     exact (cast_le.mpr (memIocF.mp (hn i)).2).trans
       (floor_le (rpow_nonneg hR₀.le _))
   _=R^(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos hR₀ _ _).symm
   _≤R:= (rpow_le_rpow_of_exponent_le hR hexp).trans_eq (rpow_one _)
lemma Jbh {W:ℕ} (hW:0<W) :
   ∃ C:ℝ,0≤C∧∀ {L:ℕ} (R:ℝ),1≤R → ∀ j:Fin L,
     |(∑ d∈Zg R j,JK W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)|≤C:= by
 obtain ⟨C,hC⟩:= UY hW
 have hC₀:0≤C:= (abs_nonneg _).trans (hC 1 le_rfl)
 refine ⟨2*C,by linarith only [hC₀],fun {L} R hR j=>?_⟩
 have hR₀:0<R:= by linarith only [hR]
 have hL:(0:ℝ)<L:= cast_posN.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1≤ZD R j :=
   one_le_rpow hR (div_nonneg (cast_nonneg _) hL.le)
 have hhi:1≤Zc R j:= hlo.trans (U3 hR j)
 let f:ℝ → ℝ:= fun x=>∑ d∈IocF 0 ⌊x⌋₊,JK W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (Zc R j)-ρ*realLog (Zc R j)|≤C:= hC _ hhi
 have hl:|f (ZD R j)-ρ*realLog (ZD R j)|≤C:= hC _ hlo
 have hlog:realLog (Zc R j)-realLog (ZD R j)=realLog R/(L:ℝ):= by
   unfold Zc ZD
   rw [log_rpow hR₀,log_rpow hR₀,Nat.cast_add,cast_one]
   field_simp
   ring
 by_cases hj:j.val=0
 · have he:realLog (Zc R j)=realLog R/(L:ℝ):= by
     unfold Zc
     rw [log_rpow hR₀,hj]
     push_cast
     ring
   rw [Zg,if_pos hj]
   change |f (Zc R j)-ρ*realLog R/(L:ℝ)|≤_
   rw [mul_div_assoc,← he]
   exact hh.trans (by linarith only [hC₀])
 · rw [Zg,if_neg hj]
   have he:∑ d∈IocF ⌊ZD R j⌋₊ ⌊Zc R j⌋₊,JK W d =
       f (Zc R j)-f (ZD R j):= by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (floor_mono (U3 hR j)),sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
   rw [he]
   change |f (Zc R j)-f (ZD R j)-ρ*realLog R/(L:ℝ)|≤_
   rw [mul_div_assoc,← hlog,mul_sub]
   have he':f (Zc R j)-f (ZD R j) -
       (ρ*realLog (Zc R j)-ρ*realLog (ZD R j)) =
       (f (Zc R j)-ρ*realLog (Zc R j)) -
       (f (ZD R j)-ρ*realLog (ZD R j)):= by ring
   rw [he']
   have htri:= abs_sub_le (f (Zc R j)-ρ*realLog (Zc R j)) 0
     (f (ZD R j)-ρ*realLog (ZD R j))
   simp only [sub_zero,zero_sub,abs_neg] at htri
   exact htri.trans (by linarith only [hh,hl])
def Jb {T:Finset ℕ} (s:Finset T):ℕ :=
 ∏ p∈s,(p:ℕ)
def ZN {T:Finset ℕ} (s:Finset T):ℝ :=
 ∏ p∈s,JQ p
lemma Xy (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A⊆IocF 0 ⌊R⌋₊) :
   (∑ s∈(univF:Finset (Finset (Jy W R))).filter
     (fun s=>Jb s∈A),ZN s) =
       ∑ n∈A,JK W n:= by
 classical
 let T:= Jy W R
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (fun s=>Jb s∈A)
 have hprime:∀ s:Finset T,∀ p∈s.map e,p.Prime:= by
   intro s p hp
   obtain ⟨p,_,rfl⟩:= mem_map.mp hp
   exact J9 p.2
 have hndvd:∀ s:Finset T,∀ p∈s.map e,¬ p∣W:= by
   intro s p hp
   obtain ⟨p,_,rfl⟩:= mem_map.mp hp
   exact Yb p.2
 have hval (s:Finset T):(∏ p∈s.map e,p)=Jb s:= by rw [prod_map]; rfl
 have hinj:Injective (Jb (T:= T)):= by
   intro s t hst
   apply Finset.map_injective e
   rw [← primeFactors_prod (hprime s),← primeFactors_prod (hprime t),hval,hval,hst]
 have hweight (s:Finset T):JK W (Jb s)=ZN s:= by
   rw [← hval s,W7 (hprime s) (hndvd s),prod_map]
   rfl
 change (∑ s∈S,ZN s)=_
 calc
   _=∑ s∈S,JK W (Jb s) :=
     sum_congr rfl (fun s _=>(hweight s).symm)
   _=∑ n∈S.image Jb,JK W n:= (sum_image hinj.injOn).symm
   _=_:= by
     refine sum_subset (fun n hn=>?_) (fun n hn hnS=>?_)
     · obtain ⟨s,hs,rfl⟩:= mem_imageF.mp hn
       exact (mem_filter.mp hs).2
     · by_contra hne
       have hgood:Squarefree n∧n.Coprime W:= by
         by_contra h
         exact hne (by simp [JK,h])
       have hsub:n.primeFactors⊆T:= by
         intro p hp
         obtain ⟨hp',hpd,hn₀⟩:= mem_primeFactors.mp hp
         exact mem_filter.mpr ⟨memIocF.mpr ⟨hp'.pos,
           (le_of_dvdN (pos_of_ne_zeroN hn₀) hpd).trans (memIocF.mp (hA hn)).2⟩,
           hp',hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
       let s:Finset T:= T.attach.filter (fun p=>(p:ℕ)∈n.primeFactors)
       have hs:s.map e=n.primeFactors:= by
         ext p
         constructor
         · intro hx
           obtain ⟨p,hp,rfl⟩:= mem_map.mp hx
           exact (mem_filter.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p,hsub hp⟩,mem_filter.mpr
             ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
       have hsn:Jb s=n:= by rw [← hval s,hs,Nat.prod_primeFactors_of_squarefree hgood.1]
       exact hnS (mem_imageF.mpr ⟨s,mem_filter.mpr
         ⟨mem_univF _,hsn.symm ▸ hn⟩,hsn⟩)
def Yo {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] :
   (β → Finset ι×Finset ι) ≃ (ι → Finset β×Finset β) where
 toFun a i:= (univF.filter (fun p=>i∈(a p).1),
   univF.filter (fun p=>i∈(a p).2))
 invFun b p:= (univF.filter (fun i=>p∈(b i).1),
   univF.filter (fun i=>p∈(b i).2))
 left_inv a:= by
   funext p
   apply Prod.ext <;> ext i <;> simp only [mem_filter,mem_univ,true_and,subset_univ,filter_mem_eq_of_subset]
 right_inv a:= by
   funext i
   apply Prod.ext <;> ext p <;> simp
def Zp {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i=m then
   (if i∈a then w else 1)*(if i∈b then w else 1)
 else if (i∈a ↔ i∈b) then (if i∈a then w else 1) else 0
lemma UF {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i∈Jv m a ↔ some i≠m∧i∈a:= by
 cases m <;> simp [Jv]
lemma Xe {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   JJ w m (a,b)=∏ i:ι,Zp w m i a b:= by
 classical
 have he:Jv m a=Jv m b ↔
     ∀ i,some i≠m → (i∈a ↔ i∈b):= by
   rw [Finset.ext_iff]
   simp only [UF]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i=m
     · simp [hi]
     · simp [hi,h i hi]
 by_cases h:Jv m a=Jv m b
 · unfold JJ
   rw [if_pos h]
   have hpoint:∀ i:ι,Zp w m i a b =
       (if i∈a then w else 1)*(if some i=m∧i∈b then w else 1):= by
     intro i
     by_cases hi:some i=m
     · simp [Zp,hi]
     · simp [Zp,hi,(he.mp h) i hi]
   simp only [hpoint,prod_mul_distrib]
   rw [← prod_filter,← prod_filter]
   simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
   have hcard:(univF.filter (fun i:ι=>some i=m∧i∈b)).card =
       b.card-(Jv m b).card:= by
     have heq:univF.filter (fun i:ι=>some i=m∧i∈b) =
         b.filter (fun i=>some i=m):= by ext i; simp only [and_comm,mem_filter,mem_univ,true_and]
     rw [heq]
     have herase:b.filter (fun i=>some i≠m)=Jv m b:= by
       ext i
       simp [UF,and_comm]
     have hsplit:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= fun i=>some i=m)
     rw [herase] at hsplit
     omega
   rw [hcard,← pow_add,← h]
   have hle:(Jv m a).card≤b.card:= h ▸ card_le_cardF (WV m b)
   congr 1
   omega
 · unfold JJ
   rw [if_neg h]
   obtain ⟨i,hn⟩:= not_forall.mp (he.not.mp h)
   have hi:some i≠m:= fun hi=>hn (fun hh=>(hh hi).elim)
   have hab:¬ (i∈a ↔ i∈b):= fun hh=>hn (fun _=>hh)
   symm
   exact prod_eq_zero (mem_univF i) (by simp [Zp,hi,hab])
def J6 {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β×Finset β):ℝ :=
 if some i=m then (∏ p∈st.1,w p)*(∏ p∈st.2,w p)
 else if st.1=st.2 then ∏ p∈st.1,w p else 0
lemma V4 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι×Finset ι) :
   (∏ p:β,JJ (w p) m (a p)) =
     ∏ i:ι,J6 w m i (Yo a i):= by
 classical
 have hc:(∏ p:β,JJ (w p) m (a p)) =
     ∏ p:β,∏ i:ι,Zp (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (fun p _=>Xe _ _ _ _)
 rw [hc,Finset.prod_comm]
 refine prod_congr rfl (fun i _=>?_)
 let s:Finset β:= univF.filter (fun p=>i∈(a p).1)
 let t:Finset β:= univF.filter (fun p=>i∈(a p).2)
 change (∏ p:β,Zp (w p) m i (a p).1 (a p).2) =
   J6 w m i (s,t)
 by_cases hi:some i=m
 · simp only [Zp,J6,if_pos hi,prod_mul_distrib]
   rw [← prod_filter,← prod_filter]
 · simp only [Zp,J6,if_neg hi]
   have he:s=t ↔ ∀ p:β,i∈(a p).1 ↔ i∈(a p).2:= by
     rw [Finset.ext_iff]
     simp only [mem_filter,mem_univ,true_and,s,t]
   by_cases h:s=t
   · rw [if_pos h]
     simp only [if_pos (he.mp h _)]
     rw [← prod_filter]
   · rw [if_neg h]
     obtain ⟨p,hp⟩:= not_forall.mp (he.not.mp h)
     exact prod_eq_zero (mem_univF p) (if_neg hp)
lemma Ui {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β×Finset β) → ℝ) :
   (∑ a:β → Finset ι×Finset ι,v (Yo a)*∏ p:β,JJ (w p) m (a p)) =
     ∑ b:ι → Finset β×Finset β,v b*∏ i:ι,J6 w m i (b i):= by
 apply sum_equivT Yo
 intro a
 rw [V4]
def JN (N q a:ℕ):Finset ℕ :=
 (rangeF (N+1)).filter (fun n=>n ≡ a [MOD q])
lemma Qv {N q a:ℕ} (hq:0<q) :
   N/q≤(JN N q a).card∧(JN N q a).card≤N/q+1:= by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j=>q*j+a%q) (fun j hj=>?_) ?_
   · change q*j+a%q∈JN N q a
     have hj':= mem_rangeF.mp hj
     have hm:= mod_ltN a hq
     have hmul:q*(j+1)≤q*(N/q):= Nat.mul_le_mul_left q (by omega)
     have hle:= div_add_modN N q
     refine mem_filter.mpr ⟨mem_rangeF.mpr ?_,?_⟩
     · rw [Nat.mul_succ] at hmul
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a%q=q*j+a%q at h
     have hmul:q*i=q*j:= by omega
     exact Nat.eq_of_mul_eq_mul_left hq hmul
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (fun n=>n/q) (fun n hn=>?_) ?_
   · have hn':= mem_rangeF.mp (mem_filter.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q=n/q at h
     have he:m%q=n%q :=
       (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
     rw [← div_add_modN m q,← div_add_modN n q,h,he]
lemma Wk {x:ℝ} (hx:0≤x) {q a:ℕ} (hq:0<q) :
   |((JN ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)|≤1:= by
 obtain ⟨hl,hu⟩:= Qv (N:= ⌊x⌋₊) (a:= a) hq
 have hnn:0≤x/(q:ℝ):= div_nonneg hx (cast_nonneg q)
 have hf:(⌊x⌋₊/q:ℕ)=⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(JN ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have hru:((JN ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith only [hrl,lt_floor_add_one (x/(q:ℝ))]
 · linarith only [hru,floor_le hnn]
lemma XH {x y:ℝ} (hx:0≤x) (hxy:x≤y) {q a:ℕ} (hq:0<q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)|≤2:= by
 have he:JN ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q]))=JN ⌊y⌋₊ q a:= by
   ext n
   simp only [JN,mem_unionF,mem_filter,mem_rangeF,memIocF]
   have hh:= floor_mono hxy
   constructor
   · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
     · exact ⟨by omega,hr⟩
     · exact ⟨by omega,hr⟩
   · rintro ⟨hn,hr⟩
     by_cases hn':n≤⌊x⌋₊
     · exact Or.inl ⟨by omega,hr⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have hdis:Disjoint (JN ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q])):= by
   refine disjoint_leftF.mpr (fun n hn hn'=>?_)
   have hl:= mem_rangeF.mp (mem_filter.mp hn).1
   have hh:= (memIocF.mp (mem_filter.mp hn').1).1
   omega
 have heq:= Finset.card_union_of_disjoint hdis
 rw [he] at heq
 have hcast:= congrArg (fun n:ℕ=>(n:ℝ)) heq
 push_cast at hcast
 have hdiff:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((JN ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((JN ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [sub_div]
   linarith only [hcast]
 rw [hdiff]
 have htri:= abs_sub_le (((JN ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((JN ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at htri
 exact htri.trans (by
   have h:= add_le_add (Wk (hx.trans hxy) (a:= a) hq)
     (Wk hx (a:= a) hq)
   norm_num at h ⊢
   exact h)
def Z4 (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p∈(rangeF (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p ≡ a [MOD q]),realLog p
def YZ (x:ℝ) (q a:ℕ):ℝ :=
 |Z4 x q a-x/(q.totient:ℝ)|
def Wd (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (fun a=>a.Coprime q)
lemma Wp (q:ℕ):(Wd q).Nonempty :=
 ⟨1,mem_filter.mpr ⟨mem_rangeF.mpr (by omega),Nat.coprime_one_left _⟩⟩
def Ju (x:ℝ) (q:ℕ):ℝ :=
 ((Wd q).image (YZ x q)).max'
   ((Wp q).image _)
lemma Yk (x:ℝ) (q:ℕ) :
   ∃ a:ℕ,a.Coprime q∧Ju x q=YZ x q a:= by
 have h:= Finset.max'_mem ((Wd q).image (YZ x q))
   ((Wp q).image _)
 obtain ⟨a,ha,he⟩:= mem_imageF.mp h
 exact ⟨a,(mem_filter.mp ha).2,he.symm⟩
lemma Zn (x:ℝ) (q:ℕ):0≤Ju x q:= by
 obtain ⟨a,-,ha⟩:= Yk x q
 exact ha ▸ abs_nonneg _
lemma QR {x:ℝ} {q a:ℕ} (hq:0<q) (ha:a.Coprime q) :
   YZ x q a≤Ju x q:= by
 have hcop:(a%q).Coprime q:= by
   change Nat.gcd (a%q) q=1
   rw [← Nat.gcd_rec,Nat.gcd_comm]
   exact ha
 have hamem:a%q∈Wd q :=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)),hcop⟩
 have he:YZ x q (a%q)=YZ x q a:= by
   unfold YZ Z4
   have hsets:((rangeF (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p ≡ a%q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_∧_∧p%q=(a%q)%q) ↔ (_∧_∧p%q=a%q)
     rw [Nat.mod_mod]
   rw [hsets]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)
lemma Jca {x:ℝ} (hx:2≤x) {q a:ℕ} (hq:0<q)
   (hqx:(q:ℝ)≤x) :
   YZ x q a≤(2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have hq':(0:ℝ)<q:= cast_posN.mpr hq
 have hφ:(0:ℝ)<q.totient:= cast_posN.mpr (totient_pos.mpr hq)
 have hlog:0≤realLog x:= log_nonnegR (by linarith only [hx])
 have hpos:0≤Z4 x q a:= sum_nonneg (fun p _=>log_natCast_nonneg p)
 have hsize:= (abs_le.mp (Wk (by linarith only [hqx]:0≤x) (a:= a) hq)).2
 have hsz:((JN ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):= by
   have h₁:1≤x/(q:ℝ):= (le_div_iff₀ hq').mpr (by simpa using hqx)
   have h₂:x/(q:ℝ)≤x/(q.totient:ℝ) :=
     divLeft_le (by linarith only [hqx]) hφ (cast_le.mpr (Nat.totient_le q))
   linarith only [hsize,h₁,h₂]
 have ht:Z4 x q a≤(2*(x/(q.totient:ℝ)))*realLog x:= by
   have hsub:(rangeF (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p ≡ a [MOD q]) ⊆
       JN ⌊x⌋₊ q a:= fun p hp =>
     mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
   apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>log_natCast_nonneg p)).trans
   have hterm:∀ p∈JN ⌊x⌋₊ q a,realLog p≤realLog x:= by
     intro p hp
     by_cases hp₀:p=0
     · simpa [hp₀] using hlog
     · have hp':= mem_rangeF.mp (mem_filter.mp hp).1
       exact log_le_log (cast_posN.mpr (pos_of_ne_zeroN hp₀))
         ((cast_le.mpr (Nat.le_of_lt_succ hp')).trans (floor_le (by linarith only [hqx])))
   calc
     _≤∑ _p∈JN ⌊x⌋₊ q a,realLog x:= sum_le_sum hterm
     _=((JN ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _≤_:= mulRight_le hsz hlog
 unfold YZ
 rw [abs_le]
 constructor <;> linarith only [hpos,ht,div_nonneg (show 0≤x by linarith only [hqx]) hφ.le,
   mul_nonneg (div_nonneg (show 0≤x by linarith only [hqx]) hφ.le) hlog]
lemma JaP {x:ℝ} (hx:2≤x) {q:ℕ} (hq:0<q)
   (hqx:(q:ℝ)≤x) :
   Ju x q≤(2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a,-,ha⟩:= Yk x q
 rw [ha]
 exact Jca hx hq hqx
def ZA:Prop :=
 ∀ A:ℝ,0<A → ∃ B C:ℝ,∀ x:ℝ,2≤x →
   ∀ a:ℕ → ℕ,(∀ q,(a q).Coprime q) →
     ∑ q∈IccF 1 ⌊sqrtR x/realLog x^B⌋₊,YZ x q (a q)
       ≤ C*x/realLog x^A
lemma Jbs {hbv:ZA} {A:ℝ} (hA:0<A) :
   ∃ B C:ℝ,∀ x:ℝ,2≤x → ∀ Q:ℕ,Q≤⌊sqrtR x/realLog x^B⌋₊ →
     ∑ q∈IccF 1 Q,Ju x q≤C*x/realLog x^A:= by
 obtain ⟨B,C,h⟩:= hbv A hA
 refine ⟨B,C,fun x hx Q hQ=>?_⟩
 choose a ha he using (Yk x)
 have hsum:= h x hx a ha
 calc
   _≤∑ q∈IccF 1 ⌊sqrtR x/realLog x^B⌋₊,Ju x q :=
     sum_le_sum_of_subset_of_nonneg
       (fun q hq=>memIccF.mpr ⟨(memIccF.mp hq).1,(memIccF.mp hq).2.trans hQ⟩)
       (fun q _ _=>Zn x q)
   _≤_:= by simp_rw [he]; exact hsum
def Z1 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L,c a*∏ i:ι,(if n i∈Zg R (a i) then 1 else 0)
lemma Wh {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   Z1 R c n=∑ a∈univF.filter (fun a=>∀ i,n i∈Zg R (a i)),c a:= by
 classical
 unfold Z1
 rw [sum_filter]
 refine sum_congr rfl (fun a _=>?_)
 by_cases ha:∀ i,n i∈Zg R (a i)
 · simp [ha]
 · obtain ⟨i,hi⟩:= not_forall.mp ha
   have he:(∏ j:ι,(if n j∈Zg R (a j) then (1:ℝ) else 0))=0 :=
     prod_eq_zero (mem_univF i) (if_neg hi)
   rw [he,mul_zero]
   exact (if_neg ha).symm
lemma WM {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1≤R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0≤C)
   (hc:∀ a,|c a|≤C) (n:ι → ℕ) :
   |Z1 R c n|≤C:= by
 classical
 rw [Wh]
 let S:Finset (ι → Fin L):= univF.filter (fun a=>∀ i,n i∈Zg R (a i))
 have hsub:S.card≤1:= by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (Jbn hR hn) ((mem_filter.mp ha).2 i)
     ((mem_filter.mp hb).2 i)
 change |∑ a∈S,c a|≤C
 calc
   _≤∑ a∈S,|c a|:= abs_sum_le_sum_abs _ _
   _≤∑ _a∈S,C:= sum_le_sum (fun a _=>hc a)
   _≤C:= by
     rw [sum_const,nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast hsub) hC).trans_eq (one_mul _)
lemma JaQ {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0<L) {R:ℝ} (hR:1≤R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a,L<∑ i,((a i).val+1) → c a=0) (n:ι → ℕ)
   (hn:R<∏ i,(n i:ℝ)):Z1 R c n=0:= by
 classical
 rw [Wh]
 refine sum_eq_zero (fun a ha=>?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (Jbg hL hR h (mem_filter.mp ha).2)
lemma Wa {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ,a x*∏ i,f i (x i) (z i)) *
       (∑ y:ι → σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i) =
     ∑ x:ι → σ,∑ y:ι → σ,a x*b y *
       ∏ i,∑ t:δ,f i (x i) t*g i (y i) t*K i t:= by
 calc
   _=∑ z:ι → δ,∑ x:ι → σ,∑ y:ι → σ,
       a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):= by
     refine sum_congr rfl (fun z _=>?_)
     rw [sum_mul,sum_mul]
     simp only [mul_sum,sum_mul]
     refine sum_congr rfl (fun x _=>sum_congr rfl (fun y _=>?_))
     simp only [prod_mul_distrib]
     ring
   _=_:= by
     rw [sum_comm]
     refine sum_congr rfl (fun x _=>?_)
     rw [sum_comm]
     refine sum_congr rfl (fun y _=>?_)
     rw [← mul_sum,← prod_sumT (fun i t=>f i (x i) t*g i (y i) t*K i t)]
def Zz {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n∈Zg R j,JK W n
lemma Vn {L W:ℕ} {R:ℝ} (hR:1≤R) (j:Fin L) :
   (∑ s:Finset (Jy W R),
     (if Jb s∈Zg R j then 1 else 0)*ZN s) =
     Zz W R j:= by
 simp only [ite_mul,one_mul,zero_mul]
 rw [← sum_filter]
 exact Xy W R (Zg R j) (Jb5 hR j)
lemma US {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (Jy W R)×Finset (Jy W R),
     (if Jb s.1∈Zg R a then 1 else 0) *
       (if Jb s.2∈Zg R b then 1 else 0) *
       J6 (fun p:Jy W R=>JQ p) m i s) =
     if some i=m then Zz W R a*Zz W R b
     else if a=b then Zz W R a else 0:= by
 classical
 let T:= Jy W R
 let f:Finset T → ℝ:= fun s=>if Jb s∈Zg R a then 1 else 0
 let g:Finset T → ℝ:= fun s=>if Jb s∈Zg R b then 1 else 0
 change (∑ s:Finset T×Finset T,f s.1*g s.2 *
   J6 (fun p:T=>JQ p) m i s)=_
 rw [sum_prod_type]
 by_cases hi:some i=m
 · simp only [J6,if_pos hi]
   have hp:∀ s t:Finset T,
       f s*g t*(ZN s*ZN t) =
       (f s*ZN s)*(g t*ZN t):= fun _ _=>by ring
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(ZN s*ZN t))=_
   simp_rw [hp]
   rw [← Finset.sum_mul_sum,Vn hR a,Vn hR b]
 · simp only [J6,if_neg hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T,f s*g t*(if s=t then ZN s else 0)) =
          f s*g s*ZN s:= by
     intro s
     rw [sum_eq_single s]
     · rw [if_pos rfl]
     · intro t _ ht
       rw [if_neg ht.symm,mul_zero]
     · simp only [mem_univ,not_true_eq_false,↓reduceIte,mul_eq_zero,IsEmpty.forall_iff]
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(if s=t then ZN s else 0))=_
   simp_rw [hs]
   by_cases hab:a=b
   · subst b
     rw [if_pos rfl,← Vn hR a]
     refine sum_congr rfl (fun s _=>?_)
     change (if Jb s∈Zg R a then (1:ℝ) else 0) *
         (if Jb s∈Zg R a then (1:ℝ) else 0)*ZN s =
       (if Jb s∈Zg R a then (1:ℝ) else 0)*ZN s
     split <;> simp
   · rw [if_neg hab]
     refine sum_eq_zero (fun s _=>?_)
     by_cases ha:Jb s∈Zg R a
     · have hb:Jb s∉Zg R b:= fun hb =>
         disjoint_leftF.mp (Jbn hR hab) ha hb
       simp [f,g,ha,hb]
     · simp [f,g,ha]
def Jk {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)
lemma Qi {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:Jy W R → Finset ι×Finset ι,
     (let z':= Yo z
      Z1 R c (fun i=>Jb (z' i).1) *
      Z1 R c (fun i=>Jb (z' i).2)) *
        ∏ p:Jy W R,JJ (JQ p) m (z p)) =
     Jk c m (Zz W R):= by
 rw [Ui (v:= fun z =>
   Z1 R c (fun i=>Jb (z i).1) *
   Z1 R c (fun i=>Jb (z i).2))]
 unfold Z1 Jk
 let T:= Jy W R
 rw [Wa c c
   (fun _ j (s:Finset T×Finset T)=>if Jb s.1∈Zg R j then 1 else 0)
   (fun _ j (s:Finset T×Finset T)=>if Jb s.2∈Zg R j then 1 else 0)
   (fun i=>J6 (fun p:T=>JQ p) m i)]
 refine sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>?_))
 congr 1
 exact prod_congr rfl (fun i _=>US hR m i (a i) (b i))
lemma JbS {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (hcop:Set.Pairwise (S:Set ι) (fun i j=>(q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i∈S,q i] ↔ ∀ i∈S,a ≡ b [MOD q i]:= by
 induction S using Finset.induction with
 | empty=>simp [ModEq,Nat.mod_one]
 | insert i S hi ih =>
   have hsub:Set.Pairwise (S:Set ι) (fun i j=>(q i).Coprime (q j)) :=
     hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have hcop':(q i).Coprime (∏ j∈S,q j) :=
     Nat.Coprime.prod_right (fun j hj=>hcop (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul hcop',ih hsub]
   simp only [mem_insert,forall_eq_or_imp]
lemma Jaf {W ν:ℕ} (hW:0<W) (S:Finset ℕ)
   (hp:∀ p∈S,p.Prime) (hndvd:∀ p∈S,¬ p∣W) (a:ℕ → ℕ) :
   ∃ z:ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈S,p)] ↔
     n ≡ ν [MOD W]∧∀ p∈S,p∣n+a p):= by
 classical
 let L:= insert 0 S
 let q:ℕ → ℕ:= fun p=>if p=0 then W else p
 let r:ℕ → ℕ:= fun p=>if p=0 then ν else p*(a p+1)-a p
 have hzero:0∉S:= fun h=>(hp 0 h).ne_zero rfl
 have hq:∀ p∈L,q p≠0:= by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have hp₀:= (hp p h).ne_zero
     simpa [q,hp₀] using hp₀
 have hcop:Set.Pairwise (L:Set ℕ) (fun p s=>(q p).Coprime (q s)):= by
   intro p hpl s hsl hne
   rcases mem_insertF.mp hpl with (rfl | hps) <;>
     rcases mem_insertF.mp hsl with (rfl | hss)
   · exact (hne rfl).elim
   · simpa [q,(hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (hndvd s hss)).symm
   · simpa [q,(hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (hndvd p hps)
   · simpa [q,(hp p hps).ne_zero,(hp s hss).ne_zero] using
       (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
 let z:= Nat.chineseRemainderOfFinset r q L hq hcop
 refine ⟨z,fun n=>?_⟩
 have hprod:∏ p∈L,q p=W*(∏ p∈S,p):= by
   rw [show L=insert 0 S from rfl,prod_insert hzero]
   simp only [q,if_pos rfl]
   congr 1
   exact prod_congr rfl (fun p h=>if_neg (hp p h).ne_zero)
 rw [← hprod,JbS L q hcop]
 have hpoint:(∀ p∈L,n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p∈L,n ≡ r p [MOD q p] :=
   ⟨fun h p hp=>(h p hp).trans (z.2 p hp),fun h p hp=>(h p hp).trans (z.2 p hp).symm⟩
 rw [hpoint]
 have hroot:∀ p∈S,(n ≡ r p [MOD q p]) ↔ p∣n+a p:= by
   intro p hps
   have pp:= hp p hps
   have hle:a p≤p*(a p+1):= by
     have:= Nat.mul_le_mul_right (a p+1) pp.one_le
     omega
   have hdiv:p∣r p+a p:= by
     rw [show r p=p*(a p+1)-a p from if_neg pp.ne_zero,Nat.sub_add_cancel hle]
     exact dvd_mul_right _ _
   have hz:= modEq_zero_iff_dvd.mpr hdiv
   change (n ≡ r p [MOD if p=0 then W else p]) ↔ _
   rw [if_neg pp.ne_zero,← modEq_zero_iff_dvd]
   exact ⟨fun h=>(h.add_right _).trans hz,
     fun h=>ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_,fun p hp=>(hroot p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q,r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn,hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q,r] using hn
   · exact (hroot p hp).mpr (hs p hp)
lemma Ul {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p∈S,p.Prime) (hn:∀ p∈S,¬ p∣W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W]∧∀ p∈S,p∣z+a p)
   (hc:(ν+c).Coprime W)
   (hsep:∀ p∈S,a p%p≠c%p) :
   (z+c).Coprime (W*∏ p∈S,p):= by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p,hpp,hdc,hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp h
   have hmod:= ((hz.1.of_dvd hdW).add_right c).symm.trans (modEq_zero_iff_dvd.mpr hdc)
   exact hpp.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp hmod) hdW |>.trans (by rw [hc.gcd_eq_one]))
 · apply Nat.Coprime.prod_right
   intro p hpS
   rw [Nat.coprime_comm,(hp p hpS).coprime_iff_not_dvd]
   intro hdc
   have h₁:= modEq_zero_iff_dvd.mpr (hz.2 p hpS)
   have h₂:= modEq_zero_iff_dvd.mpr hdc
   exact hsep p hpS (ModEq.add_left_cancel' z (h₁.trans h₂.symm))
lemma Jbr {x y:ℝ} (hx:0≤x) (hxy:x≤y)
   (q a c:ℕ) :
   (∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q]),YT (n+c)) =
     Z4 (y+c) q (a+c)-Z4 (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= fun p=>p.Prime∧p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q])).filter
   (fun n=>(n+c).Prime)
 have he:(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q]),YT (n+c)) =
     ∑ n∈S,realLog ((n+c:ℕ):ℝ):= by simp only [S,sum_filter,YT]
 rw [he]
 have hbij:(∑ n∈S,realLog ((n+c:ℕ):ℝ))=∑ p∈I,realLog p:= by
   refine sum_nbij' (fun n=>n+c) (fun p=>p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases mem_filter.mp hn with ⟨hn,hprime⟩
     rcases mem_filter.mp hn with ⟨hn,ha⟩
     rcases memIocF.mp hn with ⟨hl,hu⟩
     exact mem_filter.mpr ⟨memIocF.mpr ⟨by omega,by omega⟩,
       hprime,ha.add_right c⟩
   · intro p hp
     obtain ⟨hi,hprime,ha⟩:= mem_filter.mp hp
     obtain ⟨hl,hu⟩:= memIocF.mp hi
     have hpc:p-c+c=p:= by omega
     have hmod:p-c ≡ a [MOD q]:= ModEq.add_right_cancel' c (hpc.symm ▸ ha)
     exact mem_filter.mpr ⟨mem_filter.mpr
       ⟨memIocF.mpr ⟨by omega,by omega⟩,hmod⟩,hpc.symm ▸ hprime⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (mem_filter.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [hbij,Z4,Z4,Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans hxy)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _=(∑ p∈A,realLog p)-∑ p∈B,realLog p
 have huu:= floor_mono hxy
 have hu:B∪I=A:= by
   ext n
   simp only [B,I,A,mem_unionF,mem_filter,mem_rangeF,memIocF]
   constructor
   · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
     · exact ⟨by omega,hp⟩
     · exact ⟨by omega,hp⟩
   · rintro ⟨hh,hp⟩
     by_cases h:n≤⌊x⌋₊+c
     · exact Or.inl ⟨by omega,hp⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:= by
   apply disjoint_leftF.mpr
   intro p hp hp'
   have hl:= mem_rangeF.mp (mem_filter.mp hp).1
   have hr:= (memIocF.mp (mem_filter.mp hp').1).1
   omega
 rw [← hu,sum_union hd,add_sub_cancel_left]
lemma UH {x y:ℝ} (hx:0≤x) (hxy:x≤y)
   {q a c:ℕ} (hq:0<q) (ha:(a+c).Coprime q) :
   |(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ a [MOD q]),YT (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     Ju (y+c) q+Ju (x+c) q:= by
 rw [Jbr hx hxy]
 have he:Z4 (y+c) q (a+c)-Z4 (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (Z4 (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (Z4 (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div,add_div,add_div]
   ring
 rw [he]
 have htri:= abs_sub_le
   (Z4 (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (Z4 (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at htri
 exact htri.trans (add_le_add (QR hq ha) (QR hq ha))
lemma WJ {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1) :
   s=∅∨∃ i,s={i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i,Finset.Subset.antisymm (fun j hj=>mem_singletonF.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def Ji {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card≤1∧d⊆r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def JV {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d∪e=∅ then 1
 else if (d∪e).card=1∧Jv m (d∪e)=d∪e
   then (m.elim p (fun _=>p-1))⁻¹ else 0
lemma YG {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,Ji p ∅ d*f d)=f ∅:= by
 rw [sum_eq_single ∅]
 · simp [Ji]
 · intro d _ hd
   have hn:¬d⊆∅:= fun h=>hd (Finset.subset_empty.mp h)
   simp [Ji,hn]
 · simp
lemma ZQ {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,Ji p {i} d*f d)=(p-1)⁻¹*(f ∅-p*f {i}):= by
 classical
 rw [← sum_subset (s₁:= (univF.filter (fun d:Finset ι=>d⊆{i})))
   (filter_subset _ _)]
 · have he:(univF.filter (fun d:Finset ι=>d⊆{i}))={∅,{i}}:= by
     ext d
     simp only [mem_filter,mem_univF,true_and,mem_insertF,mem_singletonF]
     constructor
     · intro hd
       by_cases hi:i∈d
       · exact Or.inr (Finset.Subset.antisymm hd (Finset.singleton_subset_iff.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (fun j hj=>hi ((mem_singletonF.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl) <;> simp
   rw [he,sum_insert (by simp),Finset.sum_singleton]
   simp [Ji]
   ring
 · intro d _ hd
   have hn:¬ d⊆{i}:= fun h=>hd (mem_filter.mpr ⟨mem_univF _,h⟩)
   simp [Ji,hn]
lemma ZV {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   Jv m {i}=if some i=m then ∅ else {i}:= by
 by_cases h:some i=m
 · subst m
   simp [Jv]
 · cases m with
   | none=>simp [Jv]
   | some j =>
     rw [if_neg h]
     ext a
     have hij:i≠j:= fun he=>h (congrArg some he)
     simp [Jv,mem_eraseF,mem_singletonF,and_iff_right_of_imp
       (fun ha:a=i=>ha ▸ hij)]
lemma YF {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   JV p m (∅:Finset ι) ∅=1:= by simp [JV]
lemma ZC {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d∪e={i}) :
   JV p m d e=if some i=m then 0 else (m.elim p (fun _=>p-1))⁻¹:= by
 unfold JV
 rw [h,ZV]
 by_cases hi:some i=m <;> simp [hi]
lemma Jce {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (hij:i≠j) :
   JV p m {i} {j}=0:= by
 have htwo:({i}∪{j}:Finset ι).card=2:= by
   rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using hij)]
   simp
 have he:({i}∪{j}:Finset ι)≠∅:= fun h=>by simp [h] at htwo
 unfold JV
 rw [if_neg he,if_neg (fun h=>by have:= h.1; omega)]
lemma Qe {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι,∑ e:Finset ι,Ji p a d*Ji p b e *
     JV p m d e)=J2 p m (a,b):= by
 classical
 by_cases ha:a.card≤1
 · by_cases hb:b.card≤1
   · let q:= m.elim p (fun _=>p-1)
     let M:= JV p m
     let C:= Ji (ι:= ι) p
     have hsum:(∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e) =
         ∑ d:Finset ι,C a d*(∑ e:Finset ι,C b e*M d e):= by
       refine sum_congr rfl (fun d _=>?_)
       simp only [mul_sum,mul_assoc]
     change (∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e)=_
     rw [hsum]
     rcases WJ ha with (rfl | ⟨i,rfl⟩) <;>
       rcases WJ hb with (rfl | ⟨j,rfl⟩)
     · cases m <;> simp [C,M,YG,YF,J2,Jv]
     · dsimp only [C,M]
       rw [YG,ZQ,YF,
         ZC p m (by simp:(∅:Finset ι)∪{j}={j})]
       by_cases h:some j=m <;>
         simp [J2,ZV,h,show Jv m (∅:Finset ι)=∅ by cases m <;> simp [Jv],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [ZQ]
       simp_rw [YG]
       rw [YF,ZC p m (by simp:({i}:Finset ι)∪∅={i})]
       by_cases h:some i=m <;>
         simp [J2,ZV,h,show Jv m (∅:Finset ι)=∅ by cases m <;> simp [Jv],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [ZQ]
       simp_rw [ZQ]
       rw [YF,
         ZC p m (by simp:(∅:Finset ι)∪{j}={j}),
         ZC p m (by simp:({i}:Finset ι)∪∅={i})]
       by_cases hij:i=j
       · subst j
         rw [ZC p m (by simp:({i}:Finset ι)∪{i}={i})]
         by_cases hi:some i=m <;>
           simp [J2,ZV,hi,div_eq_mul_inv,pow_succ] <;> ring
       · rw [Jce p m hij]
         by_cases hi:some i=m <;> by_cases hj:some j=m
         · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [J2,ZV,hi,hj,Ne.symm hij,Finset.inter_singleton,
           div_eq_mul_inv,pow_succ] <;> ring
   · simp only [Ji,inv_pow,hb,false_and,↓reduceIte,mul_zero,zero_mul,sum_const_zero,J2,and_false]
 · simp only [Ji,ha,false_and,↓reduceIte,inv_pow,mul_ite,zero_mul,mul_zero,ite_self,sum_const_zero,J2]
def Jo {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι,y r*∏ j:β,Ji (p j) (r j) (d j)
def XF (β ι:Type*) :
   ((β → Finset ι)×(β → Finset ι)) ≃ (β → Finset ι×Finset ι) where
 toFun d j:= (d.1 j,d.2 j)
 invFun z:= (fun j=>(z j).1,fun j=>(z j).2)
 left_inv d:= Prod.ext rfl rfl
 right_inv z:= funext (fun _=>Prod.eta _)
lemma Vv {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι,∑ e:β → Finset ι,
     Jo p y d*Jo p y e *
       ∏ j:β,JV (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι×Finset ι,y (fun j=>(a j).1)*y (fun j=>(a j).2) *
       ∏ j:β,J2 (p j) m (a j):= by
 classical
 rw [← Fintype.sum_prod_type' (fun (d e:β → Finset ι) =>
   Jo p y d*Jo p y e *
     ∏ j:β,JV (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι)×(β → Finset ι),Jo p y d.1 *
     Jo p y d.2*∏ j:β,JV (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι×Finset ι,
         Jo p y (fun j=>(z j).1)*Jo p y (fun j=>(z j).2) *
           ∏ j:β,JV (p j) m (z j).1 (z j).2:= by
     exact sum_equivT (XF β ι) _ _ (fun _=>rfl)
   _=∑ r:β → Finset ι,∑ s:β → Finset ι,y r*y s *
       ∏ j:β,J2 (p j) m (r j,s j):= by
     unfold Jo
     rw [Wa y y
       (fun j r (z:Finset ι×Finset ι)=>Ji (p j) r z.1)
       (fun j s (z:Finset ι×Finset ι)=>Ji (p j) s z.2)
       (fun j z=>JV (p j) m z.1 z.2)]
     refine sum_congr rfl (fun r _=>sum_congr rfl (fun s _=>?_))
     congr 1
     refine prod_congr rfl (fun j _=>?_)
     rw [sum_prod_type]
     exact Qe (p j) m (r j) (s j)
   _=_:= by
     rw [← Fintype.sum_prod_type' (fun (r s:β → Finset ι) =>
       y r*y s*∏ j:β,J2 (p j) m (r j,s j))]
     exact sum_equivT (XF β ι) _ _ (fun _=>rfl)
def Wi {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (fun p=>i∈a p)
def JL {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T :=
 univF.filter (fun p=>a p≠∅)
lemma JbJ {T:Finset ℕ}
   (hT:∀ p∈T,0<p) {s t:Finset T} (hst:s⊆t) :
   Jb s ≤ Jb t :=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _=>hT p p.2)
lemma X2 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p∈T,0<p) (a:T → Finset ι) :
   Jb (JL a) ≤
     ∏ i:ι,Jb (Wi a i):= by
 classical
 unfold Jb JL Wi
 simp only [prod_filter]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _=>?_)
 rw [← prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
 by_cases h:a p=∅
 · simp [h]
 · rw [if_pos h]
   have hc:1≤(a p).card:= Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)
def JU {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 Z1 R c (fun i=>Jb (Wi a i))
lemma UA {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,0<p) {L:ℕ} (hL:0<L) {R:ℝ} (hR:1≤R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L<∑ i,((a i).val+1) → c a=0)
   {r:T → Finset ι} (hr:JU R c r≠0) :
   (Jb (JL r):ℝ)≤R:= by
 by_contra! h
 apply hr
 unfold JU
 apply JaQ hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast X2 hT r
lemma WD {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (Jb (JL r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:Jo (fun p:T => (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (Jb (JL d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     Ji (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (fun r _ => hh r))
 have hr₁:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have hzero:Ji (p:ℕ) (r p) (d p) = 0:= if_neg h
   exact hr (by rw [prod_eq_zero (mem_univF p) hzero, mul_zero])
 have hr₂:y r ≠ 0:= fun h => hr (by rw [h, zero_mul])
 have hsub:JL d ⊆ JL r:= by
   intro p hp
   have hd':= (mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univF _, fun he => ?_⟩
   exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p => (card_le_cardF (hr₁ p).2).trans (hr₁ p).1,
   (cast_le.mpr (JbJ hT hsub)).trans (hy r hr₂)⟩
def Zl (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)
lemma QP {W L:ℕ} (hW:0<W) (hL:0<L) {R:ℝ} (hR:1<R) :
   0<Zl W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)
lemma Ys {W L:ℕ} (hW:0<W) (hL:0<L) :
   Tendsto (Zl W L) atTop atTop:= by
 have hρ:(0:ℝ)<W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)
lemma Y4 {W L:ℕ} (hW:0<W) (j:Fin L) :
   Tendsto (fun R:ℝ=>Zz W R j/Zl W L R) atTop (𝓝 1):= by
 obtain ⟨C,_,hC⟩:= Jbh hW
 have hL:0<L:= Nat.zero_lt_of_lt j.isLt
 have habs:∀ᶠ R:ℝ in atTop,|Zz W R j-Zl W L R|≤C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (fun R:ℝ =>
     (Zz W R j-Zl W L R)/Zl W L R) atTop (𝓝 0) :=
   tendsto_bdd_div_atTop_nhds_zero
     (habs.mono (fun t h=>(abs_le.mp h).1))
     (habs.mono (fun t h=>(abs_le.mp h).2))
     (Ys hW hL)
 have ht':= ht.add (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(fun R:ℝ=>(Zz W R j-Zl W L R)/Zl W L R+1)
     =ᶠ[atTop] (fun R:ℝ=>Zz W R j/Zl W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div,div_self (QP hW hL hR).ne',sub_add_cancel]
 simpa only [zero_add] using ht'.congr' he
def Zj {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (fun _=>1)
lemma JaL {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   Jk c m (fun j=>u*x j) =
     u^Zj m*Jk c m x:= by
 classical
 have hprod:(∏ i:ι,u*(if some i=m then u else 1))=u^Zj m:= by
   rw [prod_mul_distrib,prod_const,card_univ]
   cases m with
   | none=>simp [Zj]
   | some j =>
     rw [show (∏ i:ι,if some i=some j then u else 1)=u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [Zj,pow_succ]
 unfold Jk
 simp only [mul_sum]
 refine sum_congr rfl (fun a _=>sum_congr rfl (fun b _=>?_))
 have hpoint:∀ i:ι,
     (if some i=m then (u*x (a i))*(u*x (b i))
       else if a i=b i then u*x (a i) else 0) =
     (u*(if some i=m then u else 1)) *
       (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):= by
   intro i
   by_cases hi:some i=m
   · simp only [hi,if_true]
     ring
   · by_cases hab:a i=b i <;> simp [hi,hab]
 simp only [hpoint,prod_mul_distrib,hprod]
 ring
lemma VW {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0<W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (fun R:ℝ=>Jk c m (fun j=>Zz W R j/Zl W L R))
     atTop (𝓝 (Jk c m (fun _=>1))):= by
 unfold Jk
 apply tendsto_finsetSum _ (fun a _=>?_)
 apply tendsto_finsetSum _ (fun b _=>?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _=>?_)
 have h₁:= Y4 hW (a i)
 have h₂:= Y4 hW (b i)
 by_cases hi:some i=m
 · simpa only [hi,if_true] using h₁.mul h₂
 · by_cases hab:a i=b i
   · simpa only [hi,if_false,hab,if_true] using h₁
   · simpa only [hi,if_false,hab] using
       (tendsto_const_nhds (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))
lemma Xq {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   Jk c (none:Option ι) (fun _=>1)=∑ a:ι → Fin L,(c a)^2:= by
 classical
 unfold Jk
 simp only [Option.some_ne_none,if_false]
 refine sum_congr rfl (fun a _=>?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have hne:¬ ∀ i,a i=b i:= fun h=>hb (funext h).symm
   obtain ⟨i,hi⟩:= not_forall.mp hne
   rw [prod_eq_zero (mem_univF i) (if_neg hi),mul_zero]
 · simp only [mem_univ,not_true_eq_false,↓reduceIte,prod_const_one,mul_one,mul_eq_zero,or_self,IsEmpty.forall_iff]
lemma Qs {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b∈(univF:Finset (ι → σ)).filter (fun b=>∀ i,i≠m → a i=b i),c b) =
     ∑ j:σ,c (update a m j):= by
 classical
 refine sum_nbij' (fun b:ι → σ=>b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp only [ne_eq,mem_filter,mem_univ,true_and,implies_true]
 · intro j _
   exact mem_filter.mpr ⟨mem_univF _,fun i hi=>(update_of_ne hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact (mem_filter.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact ((mem_filter.mp hb).2 i hi).symm
lemma Xo {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   Jk c (some m) (fun _=>1) =
     ∑ a∈(univF:Finset (ι → Fin L)).filter (fun a=>a m=j₀),
       (∑ j:Fin L,c (update a m j))^2:= by
 classical
 unfold Jk
 have hprod (a b:ι → Fin L) :
     (∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0)) =
       if ∀ i,i≠m → a i=b i then 1 else 0:= by
   by_cases h:∀ i,i≠m → a i=b i
   · rw [if_pos h]
     apply Finset.prod_eq_one
     intro i _
     by_cases hi:i=m
     · simp [hi]
     · simp [hi,h i hi]
   · rw [if_neg h]
     obtain ⟨i,hh⟩:= not_forall.mp h
     have hi:i≠m:= fun he=>hh (fun hn=>(hn he).elim)
     have hab:a i≠b i:= fun he=>hh (fun _=>he)
     exact prod_eq_zero (mem_univF i) (by simp [hi,hab])
 change (∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=_
 simp_rw [hprod,mul_assoc,← mul_sum]
 have hinner (a:ι → Fin L) :
     (∑ b:ι → Fin L,c b*(if ∀ i,i≠m → a i=b i then 1 else 0)) =
       ∑ j:Fin L,c (update a m j):= by
   simp only [mul_ite,mul_one,mul_zero]
   rw [← sum_filter]
   exact Qs a m c
 simp_rw [hinner]
 let U:= (univF:Finset (ι → Fin L)).filter (fun a=>a m=j₀)
 let e:(ι → Fin L) ≃ U×Fin L :=
   { toFun:= fun a=>(⟨update a m j₀,by simp only [mem_filter,mem_univ,Function.update_self,and_self,U]⟩,a m)
     invFun:= fun af=>update af.1 m af.2
     left_inv:= fun a=>by
       funext i
       by_cases hi:i=m <;> simp [hi,update_of_ne]
     right_inv:= fun af=>by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι → Fin L) m=j₀:= (mem_filter.mp af.1.2).2
         by_cases hi:i=m <;> simp [hi,ha,update_of_ne]
       · simp }
 have heq:(∑ a:ι → Fin L,c a*∑ j:Fin L,c (update a m j)) =
     ∑ af:U×Fin L,c (update af.1 m af.2) *
       ∑ j:Fin L,c (update af.1 m j):= by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L,c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L,c (update (update a m j₀) m j)
   simp only [Function.update_idem,Function.update_eq_self]
 rw [heq,sum_prod_type]
 change _=∑ a∈U,_
 rw [Finset.sum_subtype U (fun _=>Iff.rfl)]
 refine sum_congr rfl (fun a _=>?_)
 change (∑ y:Fin L,c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L,c (update (a:ι → Fin L) m j))=_
 rw [← sum_mul,pow_two]
lemma UO {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2≤p) (d:Finset ι) :
   (∑ r:Finset ι,|Ji p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0≤w:= inv_nonneg.mpr (by linarith only [hp])
 by_cases hd:d.card≤1
 · rcases WJ hd with (rfl | ⟨i,rfl⟩)
   · rw [← Y1 w]
     refine sum_le_sum (fun r _=>?_)
     unfold Ji
     split
     · rw [Finset.card_empty,pow_zero,mul_one,abs_of_nonneg (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p=1+w:= by
         unfold w
         field_simp [show p-1≠0 by linarith only [hp]]
         ring
       simp only [Ji,Finset.card_singleton,le_refl,Finset.Subset.rfl,and_self,
         if_true,pow_one,abs_mul,abs_neg,abs_of_nonneg (show 0≤(p-1)⁻¹ from hw),abs_of_nonneg (show 0≤p by linarith only [hp])]
       change w*p≤(1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith only [hw])
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card≤1∧({i}:Finset ι)⊆r):= by
         rintro ⟨hc,hsub⟩
         exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
       rw [Ji,if_neg h,abs_zero]
     · simp
 · have hz:∀ r:Finset ι,Ji p r d=0:= by
     intro r
     unfold Ji
     rw [if_neg (fun h=>hd ((card_le_cardF h.2).trans h.1))]
   simp only [hz,abs_zero,Finset.sum_const_zero]
   exact pow_nonneg (by linarith only [hw]) _
lemma Xm {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,2≤p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0≤C)
   (hy:∀ r,|y r|≤C) (d:T → Finset ι) :
   |Jo (fun p:T=>(p:ℕ)) y d| ≤
     C*(∏ p:T,(1+JQ p))^Fintype.card ι:= by
 classical
 unfold Jo
 calc
     _≤∑ r:T → Finset ι,|y r*∏ p:T,Ji (p:ℕ) (r p) (d p)| :=
       abs_sum_le_sum_abs _ _
     _≤∑ r:T → Finset ι,C*∏ p:T,|Ji (p:ℕ) (r p) (d p)|:= by
       refine sum_le_sum (fun r _=>?_)
       rw [abs_mul,Finset.abs_prod]
       exact mulRight_le (hy r) (prod_nonneg (fun _ _=>abs_nonneg _))
     _=C*∏ p:T,(∑ a:Finset ι,|Ji (p:ℕ) a (d p)|):= by
       rw [← mul_sum,← prod_sumT (fun (p:T) (r:Finset ι) =>
         |Ji (p:ℕ) r (d p)|)]
     _≤_:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (fun p _=>sum_nonneg (fun _ _=>abs_nonneg _)) (fun p _=>?_)
       exact UO (by exact_mod_cast hT p p.2) (d p)
lemma Qu {T:Finset ℕ} (hT:∀ p∈T,0<p)
   (s t:Finset T) :
   Jb (s ∪ t) ≤ Jb s*Jb t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= fun p:T=>(p:ℕ))
 change Jb (s∪t)*Jb (s∩t) =
   Jb s*Jb t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (prod_pos (fun p _=>hT p p.2))
lemma Jag {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p∈T,2≤p) {R:ℝ} (hR:0≤R) (S:Finset (T → Finset ι))
   (hS:∀ d∈S,(∀ p,(d p).card≤1)∧(Jb (JL d):ℝ)≤R) :
   (S.card:ℝ)≤R*(∏ p:T,(1+JQ p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= fun p d=>(JQ p)^d.card
 have hlocal:∀ p:T,0≤JQ p:= by
   intro p
   have h:(2:ℝ)≤(p:ℕ):= by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith only [h])
 calc
   _=∑ _d∈S,(1:ℝ):= by simp
   _≤∑ d∈S,R*∏ p:T,g p (d p):= by
     refine sum_le_sum (fun d hd=>?_)
     obtain ⟨hvalid,hR'⟩:= hS d hd
     have hpos:(0:ℝ)<Jb (JL d):= by exact cast_posN.mpr (prod_pos (fun p _=>by have:= hT p p.2; omega))
     have hprod:((Jb (JL d):ℕ):ℝ)⁻¹≤∏ p:T,g p (d p):= by
       rw [Jb,cast_prod,← prod_inv_distrib,JL,prod_filter]
       refine prod_le_prod (fun p _=>by split <;> positivity) (fun p _=>?_)
       by_cases hp:d p=∅
       · simp [hp,g]
       · have hc:(d p).card=1:= le_antisymm (hvalid p)
           (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp only [if_pos hp,g,hc,pow_one]
         have h:(2:ℝ)≤(p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith only [h]) (by linarith only [])
     calc
       1=(Jb (JL d):ℝ) *
           (Jb (JL d):ℝ)⁻¹:= (mul_inv_cancel₀ hpos.ne').symm
       _≤R*(∏ p:T,g p (d p)):= mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
   _≤∑ d:T → Finset ι,R*∏ p:T,g p (d p) :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ =>
       mul_nonneg hR (prod_nonneg (fun p _=>pow_nonneg (hlocal p) _)))
   _=_:= by
     rw [← mul_sum,← prod_sumT g,← prod_pow]
     simp only [g,Y1]
def ZK {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i then 1 else 0
lemma Jb3 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   ZK h n d*ZK h n e =
     ZK h n (fun p=>d p∪e p):= by
 classical
 have he:(∀ p:T,∀ i∈d p∪e p,(p:ℕ)∣n+h i) ↔
     (∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i)∧(∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i):= by
   constructor
   · exact fun hh=>⟨fun p i hi=>hh p i (Finset.mem_union_left _ hi),
       fun p i hi=>hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd,he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold ZK
 by_cases hd:∀ p:T,∀ i∈d p,(p:ℕ)∣n+h i
 · by_cases he':∀ p:T,∀ i∈e p,(p:ℕ)∣n+h i
   · rw [if_pos hd,if_pos he',if_pos (he.mpr ⟨hd,he'⟩),one_mul]
   · rw [if_pos hd,if_neg he',if_neg (fun h=>he' (he.mp h).2),mul_zero]
 · rw [if_neg hd,if_neg (fun h=>hd (he.mp h).1),zero_mul]
def JM {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (fun i=>YT (n+h i))
def Yp {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι,coeff d*ZK h n d
lemma Uk {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n∈S,Yp h coeff n^2*JM h m n) =
     ∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
       ∑ n∈S,ZK h n (fun p=>d p∪e p)*JM h m n:= by
 classical
 calc
   _=∑ n∈S,∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
         (ZK h n (fun p=>d p∪e p)*JM h m n):= by
     refine sum_congr rfl (fun n _=>?_)
     rw [pow_two,Yp,Finset.sum_mul_sum,sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (fun d _=>sum_congr rfl (fun e _=>?_))
     rw [← Jb3]
     ring
   _=_:= by
     rw [sum_comm]
     refine sum_congr rfl (fun d _=>?_)
     rw [sum_comm]
     refine sum_congr rfl (fun e _=>?_)
     rw [mul_sum]
def YC {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ :=
 W*Jb (JL d)
lemma JbL {W:ℕ} {T:Finset ℕ}
   (hp:∀ p∈T,p.Prime) (hndvd:∀ p∈T,¬ p∣W) (s:Finset T) :
   (W*Jb s).totient=W.totient*∏ p∈s,((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hmap:Jb s=∏ p∈s.map e,p:= by rw [prod_map]; rfl
 have hprime:∀ p∈s.map e,p.Prime:= by
   intro p pp
   obtain ⟨p,_,rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have hcop:W.Coprime (Jb s) :=
   Nat.Coprime.prod_right (fun p _=>((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
 rw [Nat.totient_mul hcop,hmap,Nat.totient_eq_div_primeFactors_mul (∏ p∈s.map e,p),
   primeFactors_prod hprime,Nat.div_self (prod_pos (fun p hp=>(hprime p hp).pos)),
   one_mul,prod_map]
 rfl
lemma Jck {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0<W) (hp:∀ p∈T,p.Prime) (d:T → Finset ι) :
   0<YC W d :=
 mul_posN hW (prod_pos (fun p _=>(hp p p.2).pos))
def Zr {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (fun i=>Ju (y+h i) q+Ju (x+h i) q)
lemma XD {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ Zr h m x y q:= by
 cases m with
 | none=>norm_num [Zr]
 | some i=>exact add_nonneg (Zn _ _) (Zn _ _)
lemma XC {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ Jy W R, Injective (fun i => h i % p))
   (m:Option ι) (d:Jy W R → Finset ι) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
     ZK h n d*JM h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))) *
     (∏ p:Jy W R, JV (p:ℕ) m (d p) ∅)| ≤
     Zr h m x y (YC W d):= by
 classical
 let T:= Jy W R
 let P:= JL d
 let Q:= YC W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hp:∀ p ∈ T, p.Prime:= fun p hp => J9 hp
 have hn:∀ p ∈ T, ¬ p ∣ W:= fun p hp => Yb hp
 by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ Jv m (d p) = d p
 · let iₚ:(p:T) → p ∈ P → ι:= fun p hp =>
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose
   have hip (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose_spec
   let a:ℕ → ℕ:= fun p =>
     if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs):= by
     unfold a
     rw [dif_pos p.2, dif_pos hs]
   have hQ:Q = W*∏ p ∈ P.map e, p:= by
     rw [prod_map]
     rfl
   obtain ⟨z, hz⟩:= Jaf (ν:= ν) hW (P.map e)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hp p p.2)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hn p p.2) a
   rw [← hQ] at hz
   have hroot:∀ n:ℕ,
       (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
         ∀ p ∈ P.map e, p ∣ n+a p:= by
     intro n
     constructor
     · intro hh p hp'
       obtain ⟨p, hs, rfl⟩:= mem_map.mp hp'
       change (p:ℕ) ∣ n+a p
       rw [ha p hs]
       exact hh p _ (hip p hs)
     · intro hh p j hj
       have hs:p ∈ P:= mem_filter.mpr ⟨mem_univF _,
         fun h => by simpa [h] using hj⟩
       have hdiv:= hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at hdiv
       rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
   have hsum:(∑ n ∈ I, ZK h n d*JM h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]), JM h m n:= by
     have heq:I.filter (fun n => ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, hroot, hz, and_assoc]
     simp only [ZK, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, heq]
   have hmean:(∏ p:T, JV (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (fun _ => (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (fun p => d p ≠ ∅) from rfl, prod_filter]
     refine prod_congr rfl (fun p _ => ?_)
     by_cases hu:d p = ∅
     · simp [hu, YF]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [JV, hu, hc, (hg p).2]
   rw [hsum, hmean]
   have hQpos:= Jck hW hp d
   cases m with
   | none =>
     simp only [JM, Zr, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have hscale:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, YC, Jb, P, cast_mul, cast_prod]
     rw [hscale]
     exact XH hx hxy hQpos
   | some j =>
     simp only [JM, Zr, Option.elim_some]
     have hscale:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*Jb P from rfl, JbL hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (fun x:ℝ => (W.totient:ℝ)*x)
       exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [hscale]
     apply UH hx hxy hQpos
     change (z+h j).Coprime Q
     rw [hQ]
     have hzm:= (hz z).mp (ModEq.refl _)
     apply Ul _ (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hp p p.2) (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hn p p.2) a hzm (hcop j)
     intro p hs
     obtain ⟨p, hp', rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p hp']
     intro he
     have hj:iₚ p hp' = j:= hsep p p.2 he
     have hi:= hip p hp'
     rw [hj, ← (hg p).2, UF] at hi
     exact hi.1 rfl
 · obtain ⟨p, hpbad⟩:= not_forall.mp hg
   have hne:d p ≠ ∅:= by
     intro h
     apply hpbad
     rw [h]
     cases m <;> simp [Jv]
   have hpzero:JV (p:ℕ) m (d p) ∅ = 0:= by
     simp only [JV, Finset.union_empty, if_neg hne]
     rw [if_neg (fun hh => hpbad ⟨hh.1.le, hh.2⟩)]
   have hzero:∑ n ∈ I, ZK h n d*JM h m n = 0:= by
     refine sum_eq_zero (fun n hnI => ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [ZK, if_pos hs, one_mul]
       have hc:(d p).card ≤ 1:= card_le_one.mpr (fun i hi j hj => by
         apply hsep p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have hmask:Jv m (d p) ≠ d p:= fun he => hpbad ⟨hc, he⟩
       cases m with
       | none => exact (hmask rfl).elim
       | some j =>
         have hj:j ∈ d p:= by
           by_contra h
           exact hmask (erase_eq_of_notMem h)
         have hdvd:= hs p j hj
         have hnlarge:x < (n:ℝ) :=
           (Nat.floor_lt hx).mp (memIocF.mp (mem_filter.mp hnI).1).1
         have hpR:((p:ℕ):ℝ) ≤ R :=
           (cast_le.mpr (memIocF.mp (mem_of_mem_filter _ p.2)).2).trans
             (floor_le (by
               by_contra! hneg
               have h0:= Nat.floor_eq_zero.mpr (show R < 1 by linarith only [hneg])
               have hmem:= (memIocF.mp (mem_of_mem_filter _ p.2)).2
               have hpos:= (hp p p.2).pos
               omega))
         have hlt:(p:ℕ) < n+h j:= by
           have hpn:(p:ℕ) < n:= by exact_mod_cast hpR.trans_lt (hRx.trans_lt hnlarge)
           omega
         have hnprime:¬ (n+h j).Prime:= by
           intro hprime
           rcases (Nat.dvd_prime hprime).mp hdvd with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact if_neg hnprime
     · rw [ZK, if_neg hs, zero_mul]
   rw [hzero, prod_eq_zero (mem_univF p) hpzero, mul_zero, sub_zero, abs_zero]
   exact XD _ _ _ _ _
lemma JbF {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α×α → ℝ) {B:ℝ} (hB:0≤B) (hc:∀ d,|coeff d|≤B)
   (he:∀ d,|obs d-pred d|≤err d) :
   |(∑ d:α×α,coeff d.1*coeff d.2*obs d) -
     ∑ d:α×α,coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d∈(univF.filter (fun d=>coeff d≠0)) ×ˢ
       (univF.filter (fun d=>coeff d≠0)),err d:= by
 classical
 let S:= (univF:Finset α).filter (fun d=>coeff d≠0)
 let f:α×α → ℝ:= fun d=>coeff d.1*coeff d.2*(obs d-pred d)
 have hdiff:(∑ d:α×α,coeff d.1*coeff d.2*obs d) -
     (∑ d:α×α,coeff d.1*coeff d.2*pred d)=∑ d:α×α,f d:= by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (fun _ _=>(mul_sub ..).symm)
 rw [hdiff,← sum_subset (s₁:= S ×ˢ S) (s₂:= univF) (subset_univ _)]
 · calc
     _≤∑ d∈S ×ˢ S,|f d|:= abs_sum_le_sum_abs _ _
     _≤∑ d∈S ×ˢ S,B^2*err d:= by
       refine sum_le_sum (fun d _=>?_)
       simp only [f,abs_mul,pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (abs_nonneg _) hB) (he d) (abs_nonneg _)
         (mul_nonneg hB hB)
     _=_:= (mul_sum ..).symm
 · intro d _ hd
   have hzero:coeff d.1=0∨coeff d.2=0:= by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨mem_filter.mpr ⟨mem_univF _,hn.1⟩,
       mem_filter.mpr ⟨mem_univF _,hn.2⟩⟩)
   rcases hzero with h | h <;> simp [f,h]
lemma JbR {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   JV p m d e=JV p m (d∪e) ∅:= by
 simp only [JV,Finset.union_empty]
def Za {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(Jy W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:Jy W R → Finset ι×Finset ι,y (fun p=>(a p).1)*y (fun p=>(a p).2) *
   ∏ p:Jy W R,J2 (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma VZ {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0<W) (h:ι → ℕ) (hcop:∀ i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤x) (hxy:x≤y) (hRx:R≤x)
   (hsep:∀ p∈Jy W R,Injective (fun i=>h i%p))
   (a:(Jy W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0≤B)
   (hcoeff:∀ d,|Jo (fun p:Jy W R=>(p:ℕ)) a d|≤B) :
   let T:= Jy W R;
   let coeff:= Jo (fun p:T=>(p:ℕ)) a;
   let S:Finset (T → Finset ι):= univF.filter (fun d=>coeff d≠0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ ν [MOD W]);
   |(∑ n∈I,Yp h coeff n^2*JM h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*Za W R a m| ≤
     B^2*(∑ de∈S ×ˢ S,Zr h m x y (YC W (fun p=>de.1 p∪de.2 p))):= by
 classical
 dsimp only
 let T:= Jy W R
 let coeff:= Jo (fun p:T=>(p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
 let obs:(T → Finset ι)×(T → Finset ι) → ℝ:= fun de =>
   ∑ n∈I,ZK h n (fun p=>de.1 p∪de.2 p)*JM h m n
 let pred:(T → Finset ι)×(T → Finset ι) → ℝ:= fun de =>
   F*∏ p:T,JV (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι)×(T → Finset ι) → ℝ:= fun de =>
   Zr h m x y (YC W (fun p=>de.1 p∪de.2 p))
 have he:∀ de,|obs de-pred de|≤err de:= by
   intro de
   unfold obs pred err
   have he':(∏ p:T,JV (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T,JV (p:ℕ) m (de.1 p∪de.2 p) ∅ :=
     prod_congr rfl (fun p _=>JbR _ _ _ _)
   rw [he']
   exact XC hW h hcop hx hxy hRx hsep m _
 change |(∑ n∈I,Yp h coeff n^2*JM h m n) -
   F*Za W R a m|≤_
 rw [Uk,Za,← Vv]
 have hobs:(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) =
     ∑ de:(T → Finset ι)×(T → Finset ι),coeff de.1*coeff de.2*obs de :=
   (Fintype.sum_prod_type' (fun (d e:T → Finset ι)=>coeff d*coeff e*obs (d,e))).symm
 have hpred:F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,JV (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι)×(T → Finset ι),coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (fun d _=>sum_congr rfl (fun e _=>by unfold pred; ring))
 change |(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) -
   F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,JV (p:ℕ) m (d p) (e p))|≤_
 rw [hobs,hpred]
 exact JbF coeff obs pred err hB hcoeff he
lemma JaU {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   JL (fun p=>d p∪e p)=JL d∪JL e:= by
 classical
 ext p
 simp [JL,Finset.union_eq_empty]
 tauto
lemma VO {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (Jb (JL d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (YC W (fun p => de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (fun s => (Jb s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*Jb s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   fun de => JL de.1 ∪ JL de.2
 let Z:= (univF:Finset (Finset T)).filter (fun s => (Jb s:ℝ) ≤ R^2)
 have hmap:∀ de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de hde
   obtain ⟨hd, he⟩:= mem_productF.mp hde
   have hna:= cast_nonneg (α:= ℝ) (Jb (JL de.2))
   have hR:0 ≤ R:= hna.trans (hS _ he)
   refine mem_filter.mpr ⟨mem_univF _, ?_⟩
   have hu:= (cast_le.mpr (Qu hT _ _) :
     ((Jb (P de):ℕ):ℝ) ≤
       ↑(Jb (JL de.1)*Jb (JL de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [YC, JaU]
 change (∑ de ∈ S ×ˢ S, E (W*Jb (P de))) ≤ _
 rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*Jb s))]
 refine sum_le_sum (fun s _ => ?_)
 let F:= (S ×ˢ S).filter (fun de => P de = s)
 change (∑ _de ∈ F, E (W*Jb s)) ≤ _
 rw [sum_const, nsmul_eq_mul]
 apply mulRight_le _ (hE _)
 have hinj:Injective (fun de:F =>
     fun p:s => ((de.val.1 p, de.val.2 p):Finset ι × Finset ι)):= by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val = s:= (mem_filter.mp de.2).2
   have hs':P de'.val = s:= (mem_filter.mp de'.2).2
   have hzero (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:= by
     have hh:p ∉ P de:= he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
     · by_contra hd
       exact hh (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
   have hpt (p:T):(de.val.1 p, de.val.2 p) = (de'.val.1 p, de'.val.2 p):= by
     by_cases hp:p ∈ s
     · exact congrFun h ⟨p, hp⟩
     · obtain ⟨h₁, h₂⟩:= hzero _ hs hp
       obtain ⟨h₃, h₄⟩:= hzero _ hs' hp
       rw [h₁, h₂, h₃, h₄]
   exact Prod.ext (funext (fun p => congrArg Prod.fst (hpt p)))
     (funext (fun p => congrArg Prod.snd (hpt p)))
 have hcard:= Fintype.card_le_of_injective _ hinj
 rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at hcard
 exact_mod_cast hcard
lemma X0 {T:Finset ℕ} (hp:∀ p∈T,p.Prime) :
   Injective (Jb (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hprime (s:Finset T):∀ p∈s.map e,p.Prime:= by
   intro p pp
   obtain ⟨p,_,rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(Jb s).primeFactors=s.map e:= by
   rw [show Jb s=∏ p∈s.map e,p by rw [prod_map]; rfl,
     primeFactors_prod (hprime s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he,← he,h]
lemma XO {W:ℕ} {T:Finset ℕ}
   (hW:0<W) (hp:∀ p∈T,p.Prime) (hndvd:∀ p∈T,¬ p∣W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s∈Z,((K:ℝ)^s.card)^2/((W*Jb s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T,(1+JQ p))^(K^2):= by
 let w:T → ℝ:= fun p=>JQ p
 let z:T → ℝ:= fun p=>(K:ℝ)^2*w p
 have hφ:(0:ℝ)<W.totient:= cast_posN.mpr (totient_pos.mpr hW)
 have hw:∀ p:T,0≤w p:= fun p=>Yc (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*Jb s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p∈s,z p:= by
   rw [JbL hp hndvd,cast_mul,cast_prod]
   have hprod:(∏ p∈s,(((p:ℕ)-1:ℕ):ℝ))=(∏ p∈s,(((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s=s) (fun (p:T) _=>?_)
     rw [cast_subN (hp p p.2).one_le,cast_one]
   rw [hprod]
   unfold z w JQ
   rw [prod_mul_distrib,prod_const,prod_inv_distrib,
     ← pow_mul,mul_comm s.card 2,pow_mul,div_eq_mul_inv,mul_inv,one_div]
   ring
 simp_rw [he,← mul_sum]
 apply mulLeft_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _≤∑ s:Finset T,∏ p∈s,z p :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _)
       (fun s _ _=>prod_nonneg (fun p _=>mul_nonneg (sq_nonneg _) (hw p)))
   _=∏ p:T,(1+z p):= by simpa only [Finset.powerset_univ] using (prod_one_add (f:= z) univF).symm
   _≤_:= by
     rw [← prod_pow]
     refine prod_le_prod (fun p _=>add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hw p))) (fun p _=>?_)
     have h:= one_add_mul_le_pow (a:= w p) (show -2≤w p by linarith only [hw p]) (K^2)
     simpa only [ge_iff_le,cast_pow,z] using h
lemma QS {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2≤x) {Q:ℕ}
   (hQ:(Q:ℝ)≤x) (hmap:∀ s∈S,q s∈IccF 1 Q) :
   (∑ s∈S,w s*Ju x (q s))^2 ≤
     (∑ q∈IccF 1 Q,Ju x q)*((2*realLog x+1)*x) *
     ∑ s∈S,(w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= Ju x
 have hE:∀ j,0≤E j:= Zn x
 have hs:∑ s∈S,E (q s)≤∑ j∈IccF 1 Q,E j:= by
   rw [← sum_image hq]
   exact sum_le_sum_of_subset_of_nonneg
     (fun j hj=>by obtain ⟨s,hs,rfl⟩:= mem_imageF.mp hj; exact hmap s hs)
     (fun j _ _=>hE j)
 have hg:∑ s∈S,(w s)^2*E (q s) ≤
     ((2*realLog x+1)*x)*∑ s∈S,(w s)^2/((q s).totient:ℝ):= by
   rw [mul_sum]
   refine sum_le_sum (fun s hs=>?_)
   obtain ⟨hl,hu⟩:= memIccF.mp (hmap s hs)
   have h:= JaP hx hl ((cast_le.mpr hu).trans hQ)
   exact (mulLeft_le h (sq_nonneg _)).trans_eq (by ring)
 have hlog:0≤realLog x:= log_nonnegR (by linarith only [hx])
 calc
   _≤(∑ s∈S,E (q s))*∑ s∈S,(w s)^2*E (q s):= by
     exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _=>hE (q s))
       (fun s _=>mul_nonneg (sq_nonneg _) (hE (q s))) (fun s _=>by ring_nf; exact le_rfl)
   _≤_:= by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (fun s _=>mul_nonneg (sq_nonneg _) (hE (q s))))
       (sum_nonneg (fun j _=>hE j))
lemma JbG {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0≤x) (hl:1≤l) (hC:0≤C) (hD:0≤D)
   (hA:0≤A) (hB:0≤B)
   (ha:A≤C*x/l^(d+2*j+1)) (hb:B≤D*l^d)
   (hz:z^2≤A*((2*l+1)*x)*B) :
   z ≤ sqrtR (3*C*D)*(x/l^j):= by
 have hl₀:0<l:= by linarith only [hl]
 have hcl:0≤C*x/l^(d+2*j+1):= div_nonneg (mul_nonneg hC hx) (by positivity)
 have hdl:0≤D*l^d:= mul_nonneg hD (pow_nonneg hl₀.le _)
 have hm:(2*l+1)*x≤3*l*x:= mulRight_le (by linarith only [hl]) hx
 have hbound:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):= by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) hcl) hb hB
     (mul_nonneg hcl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:= by
   have hlp:l^(2*j)=(l^j)^2:= by rw [← pow_mul,Nat.mul_comm]
   rw [pow_add,pow_add,hlp,pow_one,div_pow]
   field_simp
 rw [he] at hbound
 have hnn:0≤3*C*D:= by positivity
 have hright:0 ≤ sqrtR (3*C*D)*(x/l^j):= by positivity
 apply le_of_abs_le
 rw [← abs_of_nonneg hright,← sq_le_sq]
 rw [mul_pow,sq_sqrt hnn]
 exact hbound
lemma JbH (hbv:ZA) (d j:ℕ) :
   ∃ B C:ℝ,0≤C∧∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ},2≤t → 1≤realLog t → (Q:ℝ)≤t →
     Q≤⌊sqrtR t/realLog t^B⌋₊ →
     Set.InjOn q S → (∀ s∈S,q s∈IccF 1 Q) → 0≤D →
     (∑ s∈S,(w s)^2/((q s).totient:ℝ))≤D*(realLog t)^d →
     ∑ s∈S,w s*Ju t (q s) ≤
       sqrtR (3*C*D)*(t/(realLog t)^j):= by
 have hA:(0:ℝ)<((d+2*j+1:ℕ):ℝ):= by positivity
 obtain ⟨B,C,h⟩:= Jbs (hbv:= hbv) hA
 refine ⟨B,max C 0,le_max_right _ _,?_⟩
 intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have ham:∑ q∈IccF 1 Q,Ju _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith only [hQt])) (by positivity))
 exact JbG (show 0 ≤ t by linarith only [hQt]) hlog (le_max_right _ _) hD
   (sum_nonneg (fun _ _=>Zn _ _))
   (sum_nonneg (fun s _=>div_nonneg (sq_nonneg _) (cast_nonneg _)))
   ham htot (QS S q hinj w ht hQt hmap)
def ZS {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α,|c a|
lemma Wx {α:Type*} [Fintype α] (c:α → ℝ) :
   0<ZS c:= by
 unfold ZS
 linarith only [sum_nonneg (s:= (univF:Finset α)) (fun a _=>abs_nonneg (c a))]
lemma Wq {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a|≤ZS c :=
 (Finset.single_le_sum (fun a _=>abs_nonneg (c a)) (mem_univF a)).trans
   (by unfold ZS; linarith only [])
def JH (W:ℕ) (R:ℝ):ℝ :=
 ∏ p∈Jy W R,(1+JQ p)
lemma ZR (W:ℕ) (R:ℝ):1 ≤ JH W R :=
 Finset.one_le_prod (fun p hp => by linarith only [Yc (J9 hp)])
lemma Z9 (W:ℕ) (R:ℝ) :
   (∏ p:Jy W R,(1+JQ p))=JH W R :=
 (Finset.prod_subtype (Jy W R) (fun _=>Iff.rfl) (fun p=>1+JQ p)).symm
lemma Z7 {W:ℕ} (hW:0<W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → JH W R ≤ A*realLog R:= by
 obtain ⟨C,hC⟩:= WC hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0≤ρ:= by positivity
 let A:= 8*ρ+max C 0/realLog 2+1
 have hl₂:0<realLog 2:= log_posR (by norm_num)
 refine ⟨A,by dsimp [A]; positivity,fun R hR=>?_⟩
 have hl:0≤realLog R:= log_nonnegR (by linarith only [hR])
 have hc:max C 0 ≤ max C 0/realLog 2*realLog R:= by
   calc
     _=max C 0/realLog 2*realLog 2:= (div_mul_cancel₀ _ hl₂.ne').symm
     _≤_:= mulLeft_le (log_le_log (by norm_num) hR)
       (div_nonneg (le_max_right _ _) hl₂.le)
 have hh:JH W R≤8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith only [hl,hc,hh,le_max_left C 0]
lemma Wv {W L:ℕ} (hW:0<W) (hL:0<L) :
   ∀ᶠ R:ℝ in atTop,JH W R≤(9*(L:ℝ))*Zl W L R:= by
 obtain ⟨C,hC⟩:= WC hW
 have hg:= (Ys (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have hmain:JH W R≤8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp only [Zl,cast_one,div_one] at hc
 have hl:(L:ℝ)≠0:= cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*Zl W L R=9*((W.totient:ℝ)/W)*realLog R:= by
   unfold Zl
   calc
     _=9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _=_:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc,hmain]
lemma Xl {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0<U) (hA:0≤A) (hK:0≤K) (hC:0≤C) (hε:0≤ε)
   (h:|a-b|≤C*A^n*ε) (hAK:A≤K*U) :
   |a/U^n-b/U^n|≤C*K^n*ε:= by
 rw [← sub_div,abs_div,abs_of_pos (pow_pos hU _),div_le_iff₀ (pow_pos hU _)]
 calc
   _≤C*A^n*ε:= h
   _≤C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA hAK _) hC) hε
   _=_:= by rw [mul_pow]; ring
lemma W0 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ, 2 ≤ D ∧ ∀ W:ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
     ∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
       |Za W R (JU R c) m/Zl W L R^Zj m -
         Jk c m (fun _ => 1)| ≤ ε:= by
 classical
 let C:= ZS c
 let K:ℝ:= 8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:= C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0 ≤ B:= by dsimp [B]; positivity
 have ht:Tendsto (fun D:ℕ => K/(D:ℝ)) atTop (𝓝 0) :=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have ht':Tendsto (fun D:ℕ => B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):= by
   have he:= Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Function.comp_def, sub_self, mul_zero] using (he.sub (tendsto_const_nhds (x:= (1:ℝ)))).const_mul B
 obtain ⟨D, hD, hsmall⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (ht'.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith only [hε])))).exists
 refine ⟨D, hD, fun W hW hWD => ?_⟩
 apply eventually_all.mpr
 intro m
 let n:= Zj m
 let U:= Zl W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have hTail:0 ≤ Tail:= sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith only [hh]
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, Zj]
 have hlim:= VW hW c m
 have herr:∀ᶠ R:ℝ in atTop,
     |Jk c m (fun j => Zz W R j/U R) -
       Jk c m (fun _ => 1)| < ε/2:= by
   simpa only [dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0 : ℝ) < ε / 2 by linarith only [hε])
 filter_upwards [eventually_gt_atTop (1:ℝ), Wv hW hL, herr]
   with R hR hA hlimR
 have hU:0 < U R:= QP hW hL hR
 have hUn:0 < U R^n:= pow_pos hU _
 have hC:0 ≤ C:= (Wx c).le
 let T:= Jy W R
 let v:(T → Finset ι × Finset ι) → ℝ:= fun z =>
   JU R c (fun p => (z p).1)*JU R c (fun p => (z p).2)
 have hv:∀ z, |v z| ≤ C^2:= by
   intro z
   dsimp only [v]
   rw [abs_mul, pow_two]
   exact mul_le_mul
     (WM hR.le c hC (Wq c) _)
     (WM hR.le c hC (Wq c) _) (abs_nonneg _) hC
 have h:= Vu hD hWD R m v (sq_nonneg C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, JJ (JQ p) m (z p)) = Jk c m (Zz W R) :=
   Qi hR.le c m
 rw [hd] at h
 have hlhs:|Za W R (JU R c) m -
     Jk c m (Zz W R)| ≤ C^2*JH W R^n*Tail:= h
 have hpoly:Jk c m (fun j => Zz W R j/U R) =
     Jk c m (Zz W R)/U R^n:= by
   have he:Zz W R = fun j:Fin L => U R*(Zz W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= JaL c m (U R) (fun j => Zz W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have hnorm:= Xl hU (le_trans zero_le_one (ZR W R))
   (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
 rw [← hpoly] at hnorm
 have hnorm':_ ≤ B*Tail:= hnorm.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
 have htri:= abs_sub_le
   (Za W R (JU R c) m/U R^n)
   (Jk c m (fun j => Zz W R j/U R))
   (Jk c m (fun _ => 1))
 exact htri.trans (by linarith only [hnorm', hlimR, hsmall])
def Jj (X:ℝ):ℝ:= X^(1/8:ℝ)
lemma Y0:Tendsto Jj atTop atTop :=
 tendsto_rpow_atTop (by norm_num)
lemma XE {X:ℝ} (hX:0≤X) :
   Jj X^(2:ℕ)=X^(1/4:ℝ):= by
 unfold Jj
 rw [← rpow_natCast,← rpow_mul hX]
 norm_num
lemma Zu :
   ∀ᶠ X:ℝ in atTop, 2 ≤ Jj X ∧ Jj X ≤ X/2:= by
 have hlarge:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [Y0.eventually_ge_atTop 2,hlarge,eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 refine ⟨hX,(le_div_iff₀ (by norm_num:(0:ℝ)<2)).mpr ?_⟩
 calc
   Jj X*2≤X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le hpow (by exact zero_le_two.trans hX)
   _=X:= by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num
lemma YJ (a:ℝ) {b c:ℝ} (hb:0<b) (hc:0<c) :
   ∀ᶠ t:ℝ in atTop,realLog t^a≤c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:0≤realLog t:= log_nonnegR ht₁
 simpa only [Real.norm_of_nonneg (rpow_nonneg hn _),
   Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] using h
lemma W1 {A B:ℝ} (hA:0<A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= YJ B (b:= 1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ)] with t ht₁ ht₂ ht
 have ht₀:0<t:= by linarith only [ht]
 have hpow:0≤t^(1/4:ℝ):= rpow_nonneg ht₀.le _
 constructor
 · calc
     A*t^(1/4:ℝ)≤t^(3/4:ℝ)*t^(1/4:ℝ) :=
       mulRight_le ht₁ hpow
     _=t:= by rw [← rpow_add ht₀]; norm_num
 · rw [le_div_iff₀ (rpow_pos_of_pos (log_posR ht) _),sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*realLog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)) :=
       mulLeft_le ht₂ (mul_nonneg hA.le hpow)
     _=t^(1/4:ℝ)*t^(1/4:ℝ):= by rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',one_mul]
     _=t^(1/2:ℝ):= by rw [← rpow_add ht₀]; norm_num
lemma QY {X t:ℝ} (hX:0≤X) (ht:X/2≤t) :
   Jj X^(2:ℕ)≤2*t^(1/4:ℝ):= by
 have ht':0≤t:= by linarith only [hX,ht]
 rw [XE hX]
 calc
   X^(1/4:ℝ)≤(2*t)^(1/4:ℝ) :=
     rpow_le_rpow hX (by linarith only [ht]) (by norm_num)
   _=(2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= mul_rpow (by norm_num) ht'
   _≤_:= by
     refine mulRight_le ?_ (rpow_nonneg ht' _)
     conv_rhs=>rw [← rpow_one (2:ℝ)]
     exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
lemma Jan {η:ℝ} (hη:0<η) (c:ℕ) :
   Tendsto (fun X:ℝ=>η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds
lemma QK {W:ℕ} (hW:0<W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ)≤η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*Jj X^(2:ℕ)⌋₊:ℝ)≤t ∧
     ⌊(W:ℝ)*Jj X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have hη':0<η:= by linarith only [hη]
 have hW':(0:ℝ)<W:= cast_posN.mpr hW
 have h:= (Jan hη' c).eventually
   (W1 (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2≤t:= by
   dsimp [t]
   linarith only [mul_nonneg (sub_nonneg.mpr hη) hX,cast_nonneg (α:= ℝ) c]
 have hbound:(W:ℝ)*Jj X^(2:ℕ)≤(2*(W:ℝ))*t^(1/4:ℝ):= by
   have hmul:= mulLeft_le (QY hX ht) hW'.le
   simpa only [← mul_assoc,mul_comm (W:ℝ) 2] using hmul
 have hf:(⌊(W:ℝ)*Jj X^(2:ℕ)⌋₊:ℝ)≤(W:ℝ)*Jj X^(2:ℕ) :=
   floor_le (by positivity)
 exact ⟨hf.trans (hbound.trans hQ.1),le_floor (hf.trans (hbound.trans hQ.2))⟩
def JbW {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 Yp h (Jo (fun p:Jy W R=>(p:ℕ)) (JU R c))
def Jao (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n=>n ≡ ν [MOD W])
def JG {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n∈Jao W ν X,JbW W (Jj X) c h n^2*JM h m n
lemma VA {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (hX:0 ≤ X) (hR:1 ≤ Jj X) (hRX:Jj X ≤ X/2)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:= Jj X;
   let T:= Jy W R;
   let coeff:= Jo (fun p:T => (p:ℕ)) (JU R c);
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   |JG W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
       Za W R (JU R c) m| ≤
     (ZS c*JH W R^Fintype.card ι)^2 *
       (∑ de ∈ S ×ˢ S, Zr h m (X/2) X (YC W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let R:= Jj X
 let T:= Jy W R
 let C:= ZS c
 let A:= JH W R
 have hC:= (Wx c).le
 have hA:= (ZR W R).trans' zero_le_one
 have ha:∀ d, |Jo (fun p:T => (p:ℕ)) (JU R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*JH W R^Fintype.card ι
   rw [← Z9 W R]
   exact Xm (fun p hp => (J9 hp).two_le)
     (JU R c) hC (fun a => WM hR c hC (Wq c) _) d
 have he:= VZ hW h hcop (show 0 ≤ X/2 by linarith only [hX])
   (show X/2 ≤ X by linarith only [hX]) hRX
   (fun p hp => hsep p (J9 hp) (Yb hp))
   (JU R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he
lemma Vx {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |JG W ν X c h none -
       (X/2/(W:ℝ)) *
       Za W (Jj X) (JU (Jj X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, hA₀, hA⟩:= Z7 hW
 let k:= Fintype.card ι
 let C:= ZS c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= Wx c
   dsimp [K]
   positivity
 have hlog:= YJ (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [Zu, eventually_ge_atTop (1:ℝ), hlog] with X hgeom hX hlogX
 let R:= Jj X
 let A:= JH W R
 let T:= Jy W R
 let coeff:= Jo (fun p:T => (p:ℕ)) (JU R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hR0:0 ≤ R:= zero_le_one.trans hR1
 have hA':0 ≤ A:= zero_le_one.trans (ZR W R)
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => J9 hp
 have hcount:= Jag (T:= T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => WD (fun p hp' => (hp p hp').pos)
     (JU R c) R (fun _ hr => UA (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [Z9] at hcount
 have herror:= VA hW h hcop (zero_le_one.trans hX) hR1 hgeom.2 hsep c none
 dsimp only at herror
 have hsum:(∑ de ∈ S ×ˢ S, Zr h none (X/2) X
     (YC W (fun p => de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp only [Zr, Option.elim_none, sum_const, nsmul_eq_mul,
     Finset.card_product, cast_mul]
   ring
 have h₁:= herror.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, Zr h none (X/2) X
       (YC W (fun p => de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [hsum]
     calc
       _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
         mulLeft_le (mulLeft_le
           (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
       _ = _:= by rw [pow_mul]; ring)
 have hlogR:realLog R ≤ realLog X:= log_le_log (by linarith only [hR1]) (by linarith only [hgeom.2, hX])
 have hAx:A ≤ A₀*realLog X:= (hA R hgeom.1).trans (mulLeft_le hlogR hA₀.le)
 rw [rpow_natCast] at hlogX
 apply h₁.trans
 calc
   _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
     mulLeft_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
   _ = K*(R^2*realLog X^(4*k)):= by unfold K; rw [mul_pow]; ring
   _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):= by exact mulLeft_le (mulLeft_le hlogX (sq_nonneg _)) hK.le
   _ = X^(3/4:ℝ):= by
     rw [show R^2 = X^(1/4:ℝ) from XE (by linarith only [hX])]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← rpow_add (by linarith only [hX])]; norm_num
   _ ≤ X:= (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)
lemma XT {C A D t l:ℝ} (hl:0<l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k)=(l^k)^2:= by rw [← pow_mul,Nat.mul_comm]
 rw [mul_pow,pow_add,he]
 field_simp
 ring
lemma Jbi {X t l K:ℝ} (hX:0≤X) (ht:0≤t) (htX:t≤2*X)
   (hl:1≤l) (hK:0≤K) (hKl:4*K≤l):K*(t/l^2)≤X/2:= by
 have hl₀:0<l:= by linarith only [hl]
 have hl':l≤l^2:= by linarith only [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
 rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl₀)]
 have h₁:= mulLeft_le htX hK
 have h₂:= mulRight_le (hKl.trans hl') (show 0≤X/2 by linarith only [hX])
 linarith only [h₁,h₂]
lemma YP {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:ZA) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (hη₀:(1/2:ℝ) ≤ η) (hη₁:η ≤ 1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:= Jj X;
     let t:= η*X+(v:ℝ);
     (ZS c*JH W R^Fintype.card ι)^2 *
       (∑ s ∈ (univF:Finset (Finset (Jy W R))).filter
         (fun s => (Jb s:ℝ) ≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         Ju t (W*Jb s)) ≤ X/2:= by
 classical
 let k:= Fintype.card ι
 let K:= Fintype.card (Finset ι × Finset ι)
 let j:= 2*k+2
 let d:= K^2
 let C:= ZS c
 have hC:0 ≤ C:= (Wx c).le
 obtain ⟨A₀, hA₀, hEuler⟩:= Z7 hW
 obtain ⟨B, Cbv, hCbv, hbound⟩:= JbH hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have hTail:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith only [hη₀]
 have ht:= Jan hη v
 have hlog:= tendsto_log_atTop.comp ht
 filter_upwards [Zu, eventually_ge_atTop ((v:ℝ)+1),
   QK hW B hη₀ v, ht.eventually_ge_atTop 2,
   hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4*Tail)] with X hgeom hX hcut ht₂ hlog₁ hlogTail
 dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail
 dsimp only
 let R:= Jj X
 let T:= Jy W R
 let A:= JH W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (fun s => (Jb s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= fun s => W*Jb s
 let w:Finset T → ℝ:= fun s => (K:ℝ)^s.card
 have hX₀:0 ≤ X:= by linarith only [hX,cast_nonneg (α:= ℝ) v]
 have ht₀:0 ≤ t:= by linarith only [ht₂]
 have htX:t ≤ 2*X:= by
   dsimp only [t]
   have hmul:= mulRight_le hη₁ hX₀
   linarith only [hmul, hX]
 have hRt:R ≤ t:= hgeom.2.trans (by
   dsimp [t]
   linarith only [mul_nonneg (sub_nonneg.mpr hη₀) hX₀, cast_nonneg (α:= ℝ) v])
 have hA:0 ≤ A:= zero_le_one.trans (ZR W R)
 have hAbound:A ≤ A₀*realLog t:= (hEuler R hgeom.1).trans
   (mulLeft_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => J9 hp
 have hnot:∀ p ∈ T, ¬ p ∣ W:= fun p hp => Yb hp
 have hinj:Injective q:= fun s t he =>
   X0 hp (Nat.eq_of_mul_eq_mul_left hW he)
 have hmap:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have hp₀:0 < Jb s:= prod_pos (fun p _ => (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW hp₀, le_floor ?_⟩
   change (↑(W*Jb s):ℝ) ≤ _
   rw [cast_mul]
   exact mulLeft_le (mem_filter.mp hs).2 (cast_nonneg W)
 have htot:= XO hW hp hnot K Z
 rw [Z9] at htot
 have htotal:∑ s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   htot.trans (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have hBV:∑ s ∈ Z, w s*Ju t (q s) ≤ N*(t/(realLog t)^j) :=
   hbound Z q w ht₂ hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
 have hE:0 ≤ ∑ s ∈ Z, w s*Ju t (q s) :=
   sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (Zn _ _))
 have hcoef:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
     (mulLeft_le (pow_le_pow_left₀ hA hAbound _) hC) 2
 change (C*A^k)^2*(∑ s ∈ Z, w s*Ju t (q s)) ≤ X/2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul hcoef hBV hE (sq_nonneg _)
   _ = Tail*(t/realLog t^2):= XT (by linarith only [hlog₁]) k
   _ ≤ _:= Jbi hX₀ ht₀ htX hlog₁ hTail hlogTail
lemma Vw {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:ZA)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |JG W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       Za W (Jj X) (JU (Jj X) c) (some m)| ≤ X:= by
 classical
 have he₁:= YP hW hbv c (η:= 1) (by norm_num) le_rfl (h m)
 have he₂:= YP hW hbv c (η:= 1/2) le_rfl (by norm_num) (h m)
 filter_upwards [Zu, eventually_ge_atTop (0:ℝ), he₁, he₂]
   with X hgeom hX he₁ he₂
 dsimp only at he₁ he₂
 let R:= Jj X
 let T:= Jy W R
 let coeff:= Jo (fun p:T => (p:ℕ)) (JU R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 let F:= (ZS c*JH W R^Fintype.card ι)^2
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => J9 hp
 have hs:∀ d ∈ S, (Jb (JL d):ℝ) ≤ R:= fun d hd =>
   (WD (fun p hp' => (hp p hp').pos)
     (JU R c) R (fun _ hr => UA (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2).2
 have hs₁:= VO (fun p hp' => (hp p hp').pos) S W hs
   (Ju (X+h m)) (Zn _)
 have hs₂:= VO (fun p hp' => (hp p hp').pos) S W hs
   (Ju (X/2+h m)) (Zn _)
 have herror:= VA hW h hcop hX hR1 hgeom.2 hsep c (some m)
 dsimp only at herror
 refine herror.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (Ju (X+h m) (YC W (fun p => de.1 p ∪ de.2 p)) +
   Ju (X/2+h m) (YC W (fun p => de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at he₁
 rw [show (1/2:ℝ)*X = X/2 by ring] at he₂
 have hF:0 ≤ F:= sq_nonneg _
 have hb₁:= (mulLeft_le hs₁ hF).trans he₁
 have hb₂:= (mulLeft_le hs₂ hF).trans he₂
 linarith only [hb₁, hb₂]
def Zt {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))) *
   Zl W L (Jj X)^Zj m
lemma Xd {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0<W) (hL:0<L) {X:ℝ} (hX:0<X) (m:ι) :
   Zt W L X (some m) =
   Zt W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 have hW':(W:ℝ)≠0:= cast_ne_zero.mpr hW.ne'
 have hφ:(W.totient:ℝ)≠0:= cast_ne_zero.mpr (totient_pos.mpr hW).ne'
 have hL':(L:ℝ)≠0:= cast_ne_zero.mpr hL.ne'
 simp only [Zt,Zj,Option.elim_some,Option.elim_none,Nat.add_zero,pow_succ]
 have he:Zl W L (Jj X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold Zl Jj
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp
lemma UU {e X α U a b c:ℝ} {d:ℕ}
   (hα:0≤α) (hU:0<U) (hX:X≤e*(α*U^d))
   (hab:|a-α*b|≤X) (hbc:|b/U^d-c|≤e) :
   (c-2*e)*(α*U^d)≤a∧a≤(c+2*e)*(α*U^d):= by
 have hU':0<U^d:= pow_pos hU _
 obtain ⟨hl,hu⟩:= abs_le.mp hbc
 have hlo:(c-e)*U^d≤b:= (le_div_iff₀ hU').mp (by linarith only [hl])
 have hhi:b≤(c+e)*U^d:= (div_le_iff₀ hU').mp (by linarith only [hu])
 have hlo':= mulLeft_le hlo hα
 have hhi':= mulLeft_le hhi hα
 obtain ⟨hal,hau⟩:= abs_le.mp hab
 constructor <;> linarith only [hlo',hhi',hal,hau,hX]
lemma Vf {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0<W) (hL:0<L) (hbv:ZA)
   (h:ι → ℕ) (hcop:∀ i,(ν+h i).Coprime W)
   (hsep:∀ p,p.Prime → ¬ p∣W → Injective (fun i=>h i%p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L<∑ i,((a i).val+1) → c a=0) {ε:ℝ} (hε:0<ε)
   (hmodel:∀ᶠ R:ℝ in atTop,∀ m:Option ι,
     |Za W R (JU R c) m/Zl W L R^Zj m -
       Jk c m (fun _=>1)|≤ε) :
   ∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     (Jk c m (fun _=>1)-2*ε)*Zt W L X m
       ≤ JG W ν X c h m ∧
     JG W ν X c h m
       ≤ (Jk c m (fun _ => 1)+2*ε)*Zt W L X m:= by
 let U:ℝ → ℝ:= fun X=>Zl W L (Jj X)
 have hU:= (Ys hW hL).comp Y0
 have hobs:∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     |JG W ν X c h m -
       (X/2/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))) *
         Za W (Jj X) (JU (Jj X) c) m|≤X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none=>exact Vx hW hL h hcop hsep c hc
   | some m=>exact Vw hW hL hbv h hcop hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ),Y0.eventually hmodel,
   hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*(W:ℝ)/ε),hobs]
   with X hX hb hU₁ hU₂ ha
 intro m
 let P:= m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
 have hP:0<P:= by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (totient_pos.mpr hW)
 have hPW:P≤(W:ℝ):= by
   cases m
   · exact le_rfl
   · exact cast_le.mpr (Nat.totient_le W)
 have hdeg:1 ≤ Zj m:= by
   have hk:= Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
   unfold Zj
   omega
 have hUpos:0<U X:= lt_of_lt_of_le zero_lt_one hU₁
 have hpow:U X≤U X^Zj m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
 have hεpow:2*P≤ε*U X^Zj m:= by
   have h₁:2*(W:ℝ)≤U X*ε:= (div_le_iff₀ hε).mp hU₂
   have h₂:= mulRight_le hpow hε.le
   have h₃:= mulLeft_le hPW (by norm_num:(0:ℝ)≤2)
   linarith only [h₁,h₂,h₃]
 have hα:0≤X/2/P:= div_nonneg
   (div_nonneg hX.le (show (0:ℝ)≤2 by norm_num)) hP.le
 have hXs:X≤ε*(X/2/P*U X^Zj m):= by
   have hh:= mulLeft_le hεpow hα
   have he:X/2/P*(2*P)=X:= by
     calc
       _=(X/2*2/P)*P:= by ring
       _=X/2*2:= div_mul_cancel₀ _ hP.ne'
       _=X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact UU hα hUpos hXs (ha m) (hb m)
lemma UM {r I J L s ℓ b c:ℝ}
   (hr:0≤r) (hI:0<I) (hL:0<L) (hs:0<s) (hℓ:0<ℓ)
   (hJ:128*(r+1)*I<J/L) (hb:b≤2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L)))≤c) :
   r*(2*ℓ)*b<c:= by
 have hfac:0<s*ℓ:= mul_pos hs hℓ
 have hj:4*r*I<(J/L)/16:= by linarith only [hJ,hI,mul_nonneg hr hI.le]
 have hh:= mul_lt_mul_of_pos_right hj hfac
 have he:(J/L)/16*(s*ℓ)=(J/2)*(s*(ℓ/(8*L))):= by ring
 calc
   _≤(r*(2*ℓ))*(2*I*s) :=
     mulLeft_le hb (mul_nonneg hr (by positivity))
   _=(4*r*I)*(s*ℓ):= by ring
   _<(J/2)*(s*(ℓ/(8*L))):= hh.trans_eq he
   _≤_:= hc
lemma JaR {k:ℕ} {I:ℝ} (hI:0<I) :
   ∃ ε:ℝ,0<ε∧2*ε≤I∧(k:ℝ)*(2*ε)≤I/2:= by
 have hk:(0:ℝ)≤k:= cast_nonneg k
 let ε:= I/(4*((k:ℝ)+1))
 have hden:(0:ℝ)<4*((k:ℝ)+1):= by linarith only []
 refine ⟨ε,div_pos hI hden,?_,?_⟩
 · change 2*(I/(4*((k:ℝ)+1)))≤I
   rw [← mul_div_assoc,div_le_iff₀ hden]
   linarith only [hI,mul_nonneg hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤I/2
   rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hden]
   ring_nf
   linarith only [hI]
lemma Jcj {r k L:ℕ} (hk:0<k) (hL:0<L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a,L<∑ i:Fin k,((a i).val+1) → c a=0)
   (hI:0<∑ a:Fin k → Fin L,(c a)^2)
   (hvar:128*((r:ℝ)+1)*(∑ a:Fin k → Fin L,(c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a=>a m=⟨0,hL⟩),
         (∑ j:Fin L,c (update a m j))^2)
   (hbv:ZA) (h:Fin k → ℕ) (hinj:Injective h)
   {M b:ℕ} (hM:0<M)
   (hadm:∀ p,p.Prime → ∃ x,∀ i,¬ p∣M*x+b+h i) (N:ℕ) :
   ∃ x,N<x∧r≤((univF:Finset (Fin k)).filter
     (fun i => (M*x+b+h i).Prime)).card:= by
 classical
 letI:Nonempty (Fin k):= ⟨⟨0,hk⟩⟩
 let I:= ∑ a:Fin k → Fin L,(c a)^2
 let Jm:Fin k → ℝ:= fun m=>∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (fun a=>a m=⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:= ∑ m:Fin k,Jm m
 have hIJ:128*((r:ℝ)+1)*I<J/(L:ℝ):= by
   change _<(1/(L:ℝ))*J at hvar
   rwa [one_div_mul_eq_div] at hvar
 have hL':(0:ℝ)<L:= cast_posN.mpr hL
 have hI':0<I:= hI
 have hr:(0:ℝ)≤r:= cast_nonneg r
 have hI_J:I≤J:= by
   have h₁:= (lt_div_iff₀ hL').mp hIJ
   have hL1:(1:ℝ)≤L:= by exact_mod_cast hL
   have h₂:(1:ℝ)≤128*((r:ℝ)+1)*L:= by
     have h₃:= one_le_mul_of_one_le_of_one_le (show (1:ℝ)≤128*((r:ℝ)+1) by linarith only) hL1
     exact h₃
   have hh:= mulRight_le h₂ hI'.le
   linarith only [h₁,hh]
 obtain ⟨ε,hε,hεI,hεJ⟩:= JaR (k:= k) hI'
 obtain ⟨D,_,hmodel⟩:= W0 hL c hε
 obtain ⟨W,ν,hW,hMW,_,hν,hWD,hcop,hsep⟩ :=
   Q3 h hinj hM hadm D
 have he:= Vf hW hL hbv h hcop hsep c hc hε (hmodel W hW hWD)
 let B:ℕ:= univF.sup h
 have hB:∀ i,h i≤B:= fun i=>Finset.le_sup (f:= h) (mem_univF i)
 have hall:∀ᶠ X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (Jk c m (fun _=>1)-2*ε)*Zt W L X m
         ≤ JG W ν X c h m ∧
       JG W ν X c h m
         ≤ (Jk c m (fun _=>1)+2*ε)*Zt W L X m) ∧
     2 ≤ Jj X ∧ 2 ≤ X ∧ (B:ℝ) ≤ X ∧ 2*((M*N+b:ℕ):ℝ) ≤ X:= by
   filter_upwards [he,Zu,eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ),eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X hmom hR hX hBX hXN
   exact ⟨hmom,hR.1,hX,hBX,hXN⟩
 obtain ⟨X,hmom,hR,hX,hBX,hXN⟩:= hall.exists
 have hX₀:0<X:= by linarith only [hX]
 have hℓ:0<realLog X:= log_posR (by linarith only [hX])
 let s:= Zt W L X (none:Option (Fin k))
 have hs:0<s:= by
   unfold s Zt
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos hX₀ (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (QP hW hL (by linarith only [hR])) _)
 let v:= s*(realLog X/(8*(L:ℝ)))
 have hv:0≤v:= mul_nonneg hs.le (div_nonneg hℓ.le (by positivity))
 have hs1:JG W ν X c h none≤2*I*s:= by
   have hh:= (hmom (none:Option (Fin k))).2
   rw [Xq] at hh
   exact hh.trans (mulRight_le (by linarith only [hεI]) hs.le)
 have hpoint (m:Fin k):(Jm m-2*ε)*v≤JG W ν X c h (some m):= by
   have hh:= (hmom (some m)).1
   rw [Xo c m ⟨0,hL⟩,Xd hW hL hX₀] at hh
   exact hh
 have hs2:(J/2)*v≤∑ m:Fin k,JG W ν X c h (some m):= by
   have hh:= sum_le_sum (fun m (_:m∈(univF:Finset (Fin k)))=>hpoint m)
   rw [← sum_mul,sum_sub_distrib,sum_const,
     card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
   exact (mulRight_le
     (show J/2≤J-(k:ℝ)*(2*ε) by linarith only [hI_J,hεJ]) hv).trans hh
 have hgap:= UM hr hI' hL' hs hℓ hIJ hs1 hs2
 let S:= Jao W ν X
 let u:= JbW W (Jj X) c h
 have hnone:JG W ν X c h none=∑ n∈S,u n^2:= by
   simp only [JG,JM,Option.elim_none,mul_one,S,u]
 have hsome:(∑ m:Fin k,JG W ν X c h (some m)) =
     ∑ n∈S,u n^2*∑ i:Fin k,YT (n+h i):= by
   simp only [JG,JM,Option.elim_some,S,u]
   rw [sum_comm]
   exact sum_congr rfl (fun n _=>(mul_sum ..).symm)
 rw [hnone,hsome] at hgap
 have hlog:∀ n∈S,∀ i,(n+h i).Prime → realLog ((n+h i:ℕ):ℝ)≤2*realLog X:= by
   intro n hn i hp
   have hnX:(n:ℝ)≤X:= (cast_le.mpr (memIocF.mp (mem_filter.mp hn).1).2).trans
     (floor_le hX₀.le)
   have hiX:(h i:ℝ)≤X:= (cast_le.mpr (hB i)).trans hBX
   have hsum:((n+h i:ℕ):ℝ)≤X^(2:ℕ):= by
     rw [Nat.cast_add]
     linarith only [hnX,hiX,mul_nonneg hX₀.le (sub_nonneg.mpr hX)]
   have hh:= log_le_log (cast_posN.mpr hp.pos) hsum
   rw [log_powR] at hh
   exact hh
 obtain ⟨n,hn,hrn⟩:= VL r S (fun n i=>n+h i) u
   (show 0≤2*realLog X by positivity) hlog hgap
 have hmod:n ≡ b [MOD M]:= ((mem_filter.mp hn).2.of_dvd hMW).trans hν
 have hbig:M*N+b<n:= by
   have hlt:= (Nat.floor_lt (show 0≤X/2 by positivity)).mp
     (memIocF.mp (mem_filter.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ)<n by linarith only [hXN,hlt])
 obtain ⟨x,hx,rfl⟩:= Q4 hbig hmod
 exact ⟨x,hx,hrn⟩
end MaynardH2
lemma PrimeCluster.cluster_from_distribution:MaynardH2.ZA → PrimeCluster.PrimeClusters:= by
 classical
 change MaynardH2.ZA → _
 intro hbv r
 obtain ⟨k, L, hk, hL, c, _, hc, hI, hvar⟩ :=
   MaynardH2.Jco (128*((r:ℝ)+1))
 refine ⟨k, fun H M b hcard hM hAdmissible N => ?_⟩
 obtain ⟨H', hsub, hcard'⟩:= Finset.exists_subset_card_eq hcard
 let e:Fin k ≃ H':= (H'.equivFinOfCardEq hcard').symm
 let h:Fin k → ℕ:= fun i => (e i:ℕ)
 have hinj:Injective h:= Subtype.val_injective.comp e.injective
 have hmem:∀ i, h i ∈ H:= fun i => hsub (e i).2
 have hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i:= by
   intro p hp
   obtain ⟨x, hx⟩:= hAdmissible p hp
   exact ⟨x, fun i => hx (h i) (hmem i)⟩
 obtain ⟨x, hx, hr⟩:= MaynardH2.Jcj hk hL c hc hI hvar hbv h hinj hM hadm N
 let I:= (univF:Finset (Fin k)).filter (fun i => (M*x+b+h i).Prime)
 let f:Fin k ↪ ℕ:= ⟨h, hinj⟩
 have hmap:I.map f ⊆ H.filter (fun a => (M*x+b+a).Prime):= by
   intro a ha
   obtain ⟨i, hi, rfl⟩:= mem_map.mp ha
   exact mem_filter.mpr ⟨hmem i, (mem_filter.mp hi).2⟩
 refine ⟨x, hx, hr.trans ?_⟩
 simpa only [Finset.card_map] using card_le_cardF hmap
end

section
/-!
# Prime counts on Perry's logarithmic mesh

Unbounded clusters of bounded width follow from Maynard's small prime gaps theorem.
The recurring empty prime intervals are a fixed-constant consequence of Westzynthius.
This file compares the inclusive rounded mesh with those two classical prime results.
-/

namespace Perry
open Real
private noncomputable def B (n : ℕ) := ⌊(n:ℝ)*log n⌋₊
private def primes (u v : ℕ) := (Finset.Icc u v).filter Nat.Prime

theorem source (j : ℕ) : OMA.S_oeis_a217864.a j = (primes (B j) (B (j+1))).card := by
  simp [OMA.S_oeis_a217864.a, primes, B]

theorem le_B {n : ℕ} (hn : 3 ≤ n) : n ≤ B n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ log (n:ℝ) := (le_log_iff_exp_le (by linarith)).2
    (by linarith [Real.exp_one_lt_d9])
  apply Nat.le_floor
  nlinarith

theorem step {n : ℕ} (hn : 0<n) :
    log n - 1 < (B (n+1) : ℝ) - B n ∧
    (B (n+1) : ℝ) - B n < log (n+1:ℝ) + 2 := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hlog := Real.log_le_log hp (show (n:ℝ)≤n+1 by linarith)
  have hr := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (ne_of_gt hp)] at hr
  have hd := (le_div_iff₀ hp).mp (by linarith : log ((n:ℝ)+1)-log n+1 ≤ ((n:ℝ)+1)/n)
  have hu := Nat.lt_floor_add_one ((n:ℝ)*log n)
  have hv := Nat.lt_floor_add_one (((n:ℝ)+1)*log ((n:ℝ)+1))
  have hw := Nat.floor_le (mul_nonneg hp.le (Real.log_natCast_nonneg n))
  have hx := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ n+1 by positivity)
    (Real.log_nonneg (show (1:ℝ)≤n+1 by linarith)))
  unfold B
  push_cast
  constructor
  · nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hlog)]
  · nlinarith

theorem bracket {K x : ℕ} (hk : 3≤K) (hx : B K≤x) :
    ∃ j, K≤j ∧ j≤x ∧ B j≤x ∧ x<B (j+1) := by
  classical
  have hex : ∃ t, x<B (K+t) :=
    ⟨x+1, lt_of_lt_of_le (by omega) (le_B (by omega))⟩
  have hs := Nat.find_spec hex
  generalize he : Nat.find hex = t at hs
  cases t with
  | zero => simp at hs; omega
  | succ t =>
    have hm := Nat.find_min hex (m:=t) (by omega)
    refine ⟨K+t, by omega, ?_, by omega, ?_⟩
    · have := le_B (n:=K+t) (by omega)
      omega
    · simpa only [Nat.add_assoc] using hs

theorem large_mesh (h : ∀ k : ℕ, ∃ L : ℕ, ∀ T : ℕ, ∃ x ≥ T, k ≤ (primes x (x+L)).card)
    (k : ℕ) : ∃ n, 1≤n ∧ k<OMA.S_oeis_a217864.a n := by
  obtain ⟨L,hL⟩ := h (2*k+1)
  obtain ⟨t,ht⟩ := exists_nat_ge (Real.exp ((L:ℝ)+2))
  let K := t+3
  obtain ⟨x,hx,hs⟩ := hL (B K)
  obtain ⟨j,hj,_,hlo,hhi⟩ := bracket (K:=K) (by dsimp [K]; omega) hx
  have hj' : (t:ℝ) ≤ j+1 := by exact_mod_cast (show t ≤ j+1 by dsimp [K] at hj; omega)
  have hlog := (Real.le_log_iff_exp_le (show 0 < (j:ℝ)+1 by positivity)).2 (ht.trans hj')
  have hw := (step (n:=j+1) (by omega)).1
  push_cast at hw
  have hw' : B (j+1)+L ≤ B (j+1+1) := by
    exact_mod_cast (show (B (j+1):ℝ)+L ≤ B (j+1+1) by linarith)
  have hsub : primes x (x+L) ⊆ primes (B j) (B (j+1)) ∪ primes (B (j+1)) (B (j+1+1)) := by
    intro p hp
    simp only [primes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hp ⊢
    by_cases hc : p≤B (j+1)
    · exact Or.inl ⟨⟨by omega,hc⟩,hp.2⟩
    · exact Or.inr ⟨⟨by omega,by omega⟩,hp.2⟩
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [←source, ←source] at hh
  by_cases hc : k<OMA.S_oeis_a217864.a j
  · exact ⟨j,by omega,hc⟩
  · exact ⟨j+1,by omega,by omega⟩

theorem empty_mesh (h : ∀ T : ℕ, ∃ x ≥ T, ∀ p ∈ Finset.Icc x
    (x + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10), ¬Nat.Prime p)
    (N : ℕ) : ∃ n, N≤n ∧ 1≤n ∧ OMA.S_oeis_a217864.a n=0 := by
  obtain ⟨x,hx,hs⟩ := h (B (N+3))
  obtain ⟨j,hj,hjx,hlo,hhi⟩ := bracket (K:=N+3) (by omega) hx
  have u := (step (n:=j) (by omega)).2
  have v := (step (n:=j+1) (by omega)).2
  push_cast at v
  have hjx' : (j:ℝ)≤x := by exact_mod_cast hjx
  have w := Real.log_le_log (show 0<(j:ℝ)+1 by positivity) (show (j:ℝ)+1≤x+4 by linarith)
  have z := Real.log_le_log (show 0<(j:ℝ)+1+1 by positivity) (show (j:ℝ)+1+1≤x+4 by linarith)
  have c := Nat.le_ceil (Real.log ((x:ℝ)+4))
  have hbound : B (j+1+1) ≤ B j + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10 := by
    exact_mod_cast (show (B (j+1+1):ℝ) ≤ B j + 4*(⌈Real.log ((x:ℝ)+4)⌉₊:ℝ) + 10 by linarith)
  refine ⟨j+1,by omega,by omega,?_⟩
  rw [source, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simp only [primes,Finset.mem_filter,Finset.mem_Icc] at hp
  exact hs p (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hp.2
end Perry
end

section
-- Port: the covering-sieve lemmas (one_by_one, greedy, count_S1, exists_z, log_sqrt_small, analytic,
-- cover, crt) are copied from proofs/CramerConjecture.cramer_conjecture.variants.westzynthius.lean
-- (Westzynthius's theorem). The final step is new: the sieve gives a prime-free run (A, A + 112 m]
-- with A < 2 * primorial (16 m), and log A is at most about 22 m, so the run covers the
-- interval [x, x + 4 * ceil (log (x + 4)) + 10] for x = A + 1.

open Finset Real Nat

namespace OMAa217H2

/-- One prime per survivor: if there are at least as many moduli as survivors, every survivor
gets its own modulus. -/
lemma one_by_one (S : Finset ℕ) : ∀ T : Finset ℕ, S.card ≤ T.card →
    ∃ a : ℕ → ℕ, ∀ j ∈ S, ∃ p ∈ T, j % p = a p := by
  classical
  induction S using Finset.induction_on with
  | empty => intro T _; exact ⟨fun _ => 0, by simp⟩
  | insert j S' hj ih =>
    intro T hT
    rw [card_insert_of_notMem hj] at hT
    obtain ⟨p, hp⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := ih (T.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (j % p), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with h | hi'
    · subst h
      exact ⟨p, hp, by simp⟩
    · obtain ⟨p', hp', h'⟩ := ha i hi'
      refine ⟨p', mem_of_mem_erase hp', ?_⟩
      rw [Function.update_of_ne (ne_of_mem_erase hp')]
      exact h'

/-- Greedy stage: each modulus removes at least its fair share of the survivors. -/
lemma greedy (S : Finset ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((S.filter (fun j => ∀ p ∈ T, j % p ≠ a p)).card : ℝ) ≤
      exp (-(∑ p ∈ T, (1:ℝ) / p)) * S.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert q T' hq ih =>
    obtain ⟨a, ha⟩ := ih (fun p hp => hT p (mem_insert_of_mem hp))
    have hqpos : 0 < q := hT q (mem_insert_self q T')
    have hq0 : (0:ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨r, hr, hfib⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)) (t := range q)
      (f := fun j => j % q)
      (b := ((S.filter (fun j => ∀ p ∈ T', j % p ≠ a p)).card : ℝ) / q)
      (fun j _ => mem_range.mpr (mod_lt j hqpos))
      ⟨0, mem_range.mpr hqpos⟩
      (by rw [card_range, nsmul_eq_mul]; exact le_of_eq (by field_simp))
    refine ⟨Function.update a q r, ?_⟩
    obtain ⟨S1, hS1⟩ : ∃ S1, S1 = S.filter (fun j => ∀ p ∈ T', j % p ≠ a p) := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = S1.filter (fun j => j % q = r) := ⟨_, rfl⟩
    obtain ⟨S2, hS2⟩ : ∃ S2, S2 = S.filter
      (fun j => ∀ p ∈ insert q T', j % p ≠ Function.update a q r p) := ⟨_, rfl⟩
    rw [← hS1] at ha hfib
    have hfib' : (S1.card : ℝ) / q ≤ F.card := by rw [hF]; exact hfib
    rw [← hS2]
    have hsub : S2 ∪ F ⊆ S1 := by
      intro j hj
      rcases mem_union.mp hj with h | h
      · rw [hS2] at h
        obtain ⟨hjS, hjP⟩ := mem_filter.mp h
        rw [hS1]
        refine mem_filter.mpr ⟨hjS, fun p hp => ?_⟩
        have h3 := hjP p (mem_insert_of_mem hp)
        have hne : p ≠ q := by rintro rfl; exact hq hp
        rwa [Function.update_of_ne hne] at h3
      · rw [hF] at h
        exact (mem_filter.mp h).1
    have hdisj : Disjoint S2 F := by
      rw [disjoint_left]
      intro j h1 h2
      rw [hS2] at h1
      rw [hF] at h2
      have h3 := (mem_filter.mp h1).2 q (mem_insert_self q T')
      rw [Function.update_self] at h3
      exact h3 (mem_filter.mp h2).2
    have hcard : S2.card + F.card ≤ S1.card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card hsub
    have hcardR : (S2.card : ℝ) + F.card ≤ S1.card := by exact_mod_cast hcard
    have h1 : (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := by
      have e : (1 - 1 / (q:ℝ)) * S1.card = S1.card - S1.card / q := by ring
      rw [e]; linarith
    have h2 : (1 - 1 / (q:ℝ)) ≤ exp (-(1 / (q:ℝ))) := one_sub_le_exp_neg _
    rw [sum_insert hq, neg_add, exp_add]
    calc (S2.card : ℝ) ≤ (1 - 1 / q) * S1.card := h1
      _ ≤ exp (-(1 / (q:ℝ))) * S1.card :=
          mul_le_mul_of_nonneg_right h2 (cast_nonneg _)
      _ ≤ exp (-(1 / (q:ℝ))) * (exp (-(∑ p ∈ T', (1:ℝ) / p)) * S.card) :=
          mul_le_mul_of_nonneg_left ha (exp_pos _).le
      _ = _ := by ring

/-- Counting the survivors of the zero stage. -/
lemma count_S1 (D z m : ℕ) (hD : 1 ≤ D) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 1 ≤ j ∧ j ≤ D * m ∧ ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j) :
    (S.card : ℝ) ≤ 2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) +
      D * (primeCounting (D * m) : ℝ) := by
  classical
  have hsub : S ⊆ smoothNumbersUpTo (D * m) z ∪
      image (fun pr : ℕ × ℕ => pr.1 * pr.2)
        (range D ×ˢ primesLE (D * m)) := by
    intro j hj
    obtain ⟨hj1, hjy, hjP⟩ := hS j hj
    by_cases hs : j ∈ smoothNumbers z
    · exact mem_union_left _ (mem_smoothNumbersUpTo.mpr ⟨hjy, hs⟩)
    · have hex : ∃ q, q.Prime ∧ q ∣ j ∧ z ≤ q := by
        by_contra hcon
        apply hs
        rw [mem_smoothNumbers']
        intro p hp hpj
        by_contra hlt
        exact hcon ⟨p, hp, hpj, by omega⟩
      obtain ⟨q, hq, hqj, hzq⟩ := hex
      have hqm : m < q := by
        by_contra hle
        exact hjP q hq hzq (by omega) hqj
      obtain ⟨t, rfl⟩ := hqj
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp at hj1
        · exact h
      have ht : t < D := by
        by_contra hle
        have h1 : (m + 1) * D ≤ q * t := Nat.mul_le_mul (succ_le_of_lt hqm) (not_lt.mp hle)
        have h2 : (m + 1) * D = D * m + D := by ring
        omega
      have hqy : q ≤ D * m := le_trans (Nat.le_mul_of_pos_right q ht0) hjy
      refine mem_union_right _ (mem_image.mpr ⟨(t, q), ?_, Nat.mul_comm t q⟩)
      exact mem_product.mpr ⟨mem_range.mpr ht, mem_primesLE.mpr ⟨hqy, hq⟩⟩
  have hA : (smoothNumbersUpTo (D * m) z).card ≤ 2 ^ z * (D * m).sqrt := by
    have hc : (primesBelow z).card ≤ z :=
      (card_filter_le _ _).trans_eq (card_range z)
    exact le_trans (smoothNumbersUpTo_card_le _ _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc))
  have hB : (image (fun pr : ℕ × ℕ => pr.1 * pr.2)
        (range D ×ˢ primesLE (D * m))).card ≤ D * primeCounting (D * m) := by
    refine le_trans Finset.card_image_le ?_
    rw [card_product, card_range, primesLE_card_eq_primeCounting]
  have h1 : S.card ≤ 2 ^ z * (D * m).sqrt + D * primeCounting (D * m) :=
    le_trans (card_le_card hsub)
      (le_trans (card_union_le _ _) (Nat.add_le_add hA hB))
  have h1R : (S.card : ℝ) ≤ 2 ^ z * ((D * m).sqrt : ℝ) +
      D * (primeCounting (D * m) : ℝ) := by exact_mod_cast h1
  have h3 := nat_sqrt_le_real_sqrt (a := D * m)
  have h2z : (0:ℝ) ≤ 2 ^ z := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 h2z]

/-- The reciprocals of the primes diverge, so the greedy factor can be made tiny. -/
lemma exists_z (B : ℝ) :
    ∃ z : ℕ, B ≤ exp (∑ p ∈ primesBelow z, (1:ℝ) / p) := by
  have hns : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n)) :=
    not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)] at hns
  obtain ⟨z, hz⟩ := (hns.eventually (Filter.eventually_ge_atTop B)).exists
  refine ⟨z, ?_⟩
  have e : ∑ i ∈ range z, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) i
      = ∑ p ∈ primesBelow z, (1:ℝ) / p := by
    rw [primesBelow_eq_filter_range, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [e] at hz
  linarith [add_one_le_exp (∑ p ∈ primesBelow z, (1:ℝ) / p)]

/-- The logarithm is negligible against the square root. -/
lemma log_sqrt_small (B : ℝ) (hB : 0 < B) :
    ∀ᶠ m : ℕ in Filter.atTop, B * (Real.log m * Real.sqrt m) ≤ m := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound
    (by positivity : 0 < 1 / B)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h'] with m hm
  rw [← sqrt_eq_rpow] at hm
  have h1 : Real.log m ≤ 1 / B * Real.sqrt m := by
    calc Real.log m ≤ ‖Real.log m‖ := le_norm_self _
      _ ≤ 1 / B * ‖Real.sqrt m‖ := hm
      _ = 1 / B * Real.sqrt m := by rw [norm_of_nonneg (sqrt_nonneg _)]
  have hs : Real.sqrt m * Real.sqrt m = m := mul_self_sqrt (cast_nonneg m)
  have h2 : B * (Real.log m * Real.sqrt m) ≤ B * (1 / B * Real.sqrt m * Real.sqrt m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)) hB.le
  have h3 : B * (1 / B * Real.sqrt m * Real.sqrt m) = m := by
    rw [mul_assoc (1 / B), hs]; field_simp
  linarith

/-- Chebyshev input: the survivors, after the greedy saving, fit into the primes of `(m, 16 m]`. -/
lemma analytic (D z : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 ≤ ε)
    (h8 : 8 * ε * (D:ℝ) ^ 2 ≤ 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ε * (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m := by
  have hB : 0 < 2 * ε * ((2:ℝ) ^ z + D) * Real.sqrt D + 4 := by positivity
  filter_upwards [log_sqrt_small _ hB, Filter.eventually_ge_atTop 17] with m h5 hm17
  have hmR : (17:ℝ) ≤ m := by exact_mod_cast hm17
  have hmpos : (0:ℝ) < m := by linarith
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hℓpos : 0 < Real.log m := Real.log_pos (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt m := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hℓs : Real.log m ≤ Real.log m * Real.sqrt m := by nlinarith
  have hlam : (1:ℝ) / 2 ≤ Real.log 2 := by linarith [log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4nn : 0 ≤ Real.log 4 := by rw [hlog4]; linarith
  -- upper Chebyshev bound at `m`
  have h1 : Real.log m * (primeCounting m : ℝ) ≤
      4 * Real.log 2 * m + Real.log m * Real.sqrt m := by
    have h := Chebyshev.pi_le_log4_mul_div (x := (m:ℝ)) (by linarith)
    rw [floor_natCast, log_sqrt (cast_nonneg m)] at h
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (primeCounting m : ℝ) - Real.sqrt m ≤ Real.log 4 * m / (Real.log m / 2))
    rw [hlog4] at h'
    nlinarith [h']
  -- lower Chebyshev bound at `16 m`
  have h2 : 16 * (m:ℝ) * Real.log 2 - 2 * Real.log m ≤
      2 * (Real.log m * (primeCounting (16 * m) : ℝ)) := by
    have h := Chebyshev.pi_ge (16 * m)
    have hcast : ((16 * m : ℕ) : ℝ) = 16 * (m:ℝ) := by push_cast; ring
    rw [hcast] at h
    have hlog16pos : 0 < Real.log (16 * (m:ℝ)) := Real.log_pos (by linarith)
    have h' := (div_le_iff₀ hlog16pos).mp h
    have hl16 : Real.log (16 * (m:ℝ)) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m:ℝ)) ≤ Real.log ((m:ℝ) * m) :=
        log_le_log (by positivity) (by nlinarith)
      rw [log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have hl17 : Real.log (16 * (m:ℝ) + 1) ≤ 2 * Real.log m := by
      have h6 : Real.log (16 * (m:ℝ) + 1) ≤ Real.log ((m:ℝ) * m) :=
        log_le_log (by positivity) (by nlinarith)
      rw [log_mul hmpos.ne' hmpos.ne'] at h6
      linarith
    have h7 := mul_le_mul_of_nonneg_left hl16
      (cast_nonneg (α := ℝ) (primeCounting (16 * m)))
    nlinarith [h', h7, hl17]
  -- upper Chebyshev bound at `D m`
  have hcastD : ((D * m : ℕ) : ℝ) = (D:ℝ) * m := cast_mul D m
  have hsqD : Real.sqrt ((D * m : ℕ) : ℝ) = Real.sqrt D * Real.sqrt m := by
    rw [cast_mul, sqrt_mul (cast_nonneg D)]
  have h3 : Real.log m * (primeCounting (D * m) : ℝ) ≤
      4 * Real.log 2 * ((D:ℝ) * m) + Real.sqrt D * (Real.log m * Real.sqrt m) := by
    have hy_ge : (m:ℝ) ≤ ((D * m : ℕ) : ℝ) := by rw [hcastD]; nlinarith
    have h := Chebyshev.pi_le_log4_mul_div (x := ((D * m : ℕ) : ℝ)) (by linarith)
    rw [floor_natCast] at h
    have hl : Real.log m / 2 ≤ Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) := by
      rw [log_sqrt (cast_nonneg _)]
      have h6 := log_le_log hmpos hy_ge
      linarith
    have hd : Real.log 4 * ((D * m : ℕ) : ℝ) / Real.log (Real.sqrt ((D * m : ℕ) : ℝ)) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hlog4nn (cast_nonneg _)) (half_pos hℓpos) hl
    have h' := (le_div_iff₀ (half_pos hℓpos)).mp
      (by linarith : (primeCounting (D * m) : ℝ) - Real.sqrt ((D * m : ℕ) : ℝ) ≤
        Real.log 4 * ((D * m : ℕ) : ℝ) / (Real.log m / 2))
    rw [hlog4, hsqD, hcastD] at h'
    nlinarith [h']
  rw [hsqD]
  have hm0 : (0:ℝ) ≤ m := hmpos.le
  have hlam0 : 0 ≤ Real.log 2 := by linarith
  have e1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε (cast_nonneg (α := ℝ) D))
  have e2 := mul_le_mul_of_nonneg_left h8 (mul_nonneg hlam0 hm0)
  have e3 := mul_nonneg hm0 (sub_nonneg.mpr hlam)
  have key : Real.log m * (ε * (2 ^ z * (Real.sqrt D * Real.sqrt m) +
      D * (primeCounting (D * m) : ℝ))) ≤
      Real.log m * ((primeCounting (16 * m) : ℝ) - primeCounting m) := by
    nlinarith [e1, e2, e3, h5, h1, h2, hℓs, hm0]
  exact le_of_mul_le_mul_left key hℓpos

/-- The covering system: every `j` in `[1, D m]` lies in a chosen residue class modulo some
prime `p ≤ 16 m`. -/
lemma cover (D z m : ℕ) (hD : 1 ≤ D) (hz : z ≤ m)
    (hcount : exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
      (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) ≤
        (primeCounting (16 * m) : ℝ) - primeCounting m) :
    ∃ a : ℕ → ℕ, ∀ j ∈ Icc 1 (D * m), ∃ p, p.Prime ∧ p ≤ 16 * m ∧ j % p = a p := by
  classical
  obtain ⟨S1, hS1⟩ : ∃ S1, S1 = (Icc 1 (D * m)).filter
    (fun j => ∀ p, p.Prime → z ≤ p → p ≤ m → ¬ p ∣ j) := ⟨_, rfl⟩
  obtain ⟨aG, hG⟩ := greedy S1 (primesBelow z)
    (fun p hp => (prime_of_mem_primesBelow hp).pos)
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = S1.filter
    (fun j => ∀ p ∈ primesBelow z, j % p ≠ aG p) := ⟨_, rfl⟩
  rw [← hS2] at hG
  have hS1card := count_S1 D z m hD S1 (by
    intro j hj
    rw [hS1] at hj
    obtain ⟨hjI, hjP⟩ := mem_filter.mp hj
    exact ⟨(mem_Icc.mp hjI).1, (mem_Icc.mp hjI).2, hjP⟩)
  have hT : (primeCounting (16 * m) : ℝ) - primeCounting m ≤
      ((primesLE (16 * m) \ primesLE m).card : ℝ) := by
    have h := le_card_sdiff (primesLE m) (primesLE (16 * m))
    rw [primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting] at h
    have h' : primeCounting (16 * m) ≤
        (primesLE (16 * m) \ primesLE m).card + primeCounting m := by omega
    have h'' : (primeCounting (16 * m) : ℝ) ≤
        ((primesLE (16 * m) \ primesLE m).card : ℝ) + primeCounting m := by
      exact_mod_cast h'
    linarith
  have hS2T : S2.card ≤ (primesLE (16 * m) \ primesLE m).card := by
    have hR : (S2.card : ℝ) ≤ ((primesLE (16 * m) \ primesLE m).card : ℝ) :=
      calc (S2.card : ℝ) ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) * S1.card := hG
        _ ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
            (2 ^ z * Real.sqrt ((D * m : ℕ) : ℝ) + D * (primeCounting (D * m) : ℝ)) :=
            mul_le_mul_of_nonneg_left hS1card (exp_pos _).le
        _ ≤ _ := hcount
        _ ≤ _ := hT
    exact_mod_cast hR
  obtain ⟨aO, hO⟩ := one_by_one S2 _ hS2T
  refine ⟨fun p => if p < z then aG p else if p ≤ m then 0 else aO p, ?_⟩
  intro j hj
  by_cases h1 : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ m ∧ p ∣ j
  · obtain ⟨p, hp, hzp, hpm, hpj⟩ := h1
    refine ⟨p, hp, by omega, ?_⟩
    show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
    rw [if_neg (not_lt.mpr hzp), if_pos hpm]
    obtain ⟨t, rfl⟩ := hpj
    simp
  · have hjS1 : j ∈ S1 := by
      rw [hS1]
      exact mem_filter.mpr ⟨hj, fun p hp hzp hpm hpj => h1 ⟨p, hp, hzp, hpm, hpj⟩⟩
    by_cases h2 : ∃ p ∈ primesBelow z, j % p = aG p
    · obtain ⟨p, hp, hpe⟩ := h2
      have hp' := mem_primesBelow.mp hp
      refine ⟨p, hp'.2, by omega, ?_⟩
      show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
      rw [if_pos hp'.1]
      exact hpe
    · have hjS2 : j ∈ S2 := by
        rw [hS2]
        exact mem_filter.mpr ⟨hjS1, fun p hp hpe => h2 ⟨p, hp, hpe⟩⟩
      obtain ⟨p, hpT, hpe⟩ := hO j hjS2
      have hpT' := mem_sdiff.mp hpT
      have h16 := mem_primesLE.mp hpT'.1
      have hgt : m < p := by
        by_contra hle
        exact hpT'.2 (mem_primesLE.mpr ⟨by omega, h16.2⟩)
      refine ⟨p, h16.2, h16.1, ?_⟩
      show j % p = (if p < z then aG p else if p ≤ m then 0 else aO p)
      rw [if_neg (by omega : ¬ p < z), if_neg (by omega : ¬ p ≤ m)]
      exact hpe

/-- Chinese remainder theorem, placing the solution just above the primorial. -/
lemma crt (n : ℕ) (b : ℕ → ℕ) : ∃ A : ℕ, primorial n ≤ A ∧ A < 2 * primorial n ∧
    ∀ p, p.Prime → p ≤ n → A ≡ b p [MOD p] := by
  classical
  have hs : ∀ p ∈ primesLE n, (id p : ℕ) ≠ 0 :=
    fun p hp => (prime_of_mem_primesLE hp).ne_zero
  have pp : Set.Pairwise (primesLE n : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (coprime_primes (prime_of_mem_primesLE (mem_coe.mp hp))
      (prime_of_mem_primesLE (mem_coe.mp hq))).mpr hne
  obtain ⟨A0, hA0⟩ := chineseRemainderOfFinset b id (primesLE n) hs pp
  refine ⟨A0 % primorial n + primorial n, Nat.le_add_left _ _, ?_, ?_⟩
  · have := mod_lt A0 (primorial_pos n)
    omega
  · intro p hp hpn
    have hmem : p ∈ primesLE n := mem_primesLE.mpr ⟨hpn, hp⟩
    have hdvd : p ∣ primorial n := (Nat.Prime.dvd_primorial_iff hp).mpr hpn
    have h1 : A0 % primorial n ≡ A0 [MOD p] := (mod_modEq A0 (primorial n)).of_dvd hdvd
    have h2 : A0 % primorial n + primorial n ≡ A0 % primorial n [MOD p] := by
      have h3 : primorial n ≡ 0 [MOD p] := (modEq_zero_iff_dvd).mpr hdvd
      simpa using ModEq.add_left (A0 % primorial n) h3
    exact h2.trans (h1.trans (hA0 p hmem))

end OMAa217H2

open OMAa217H2 in
theorem MeshCluster.late_gap : ∀ T : ℕ, ∃ x ≥ T, ∀ p ∈ Finset.Icc x (x + 4*⌈Real.log ((x:ℝ)+4)⌉₊ + 10), ¬Nat.Prime p := by
  intro T
  classical
  have hD1 : 1 ≤ 112 := by norm_num
  obtain ⟨z, hz⟩ := exists_z (8 * ((112 : ℕ) : ℝ) ^ 2)
  have hε0 : 0 ≤ exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) := (exp_pos _).le
  have h8 : 8 * exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) * ((112 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    have h1 : exp (-(∑ p ∈ primesBelow z, (1:ℝ) / p)) *
        exp (∑ p ∈ primesBelow z, (1:ℝ) / p) = 1 := by
      rw [← exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left hz hε0
    linarith
  obtain ⟨m, hcount, hmge⟩ := ((analytic 112 z hD1 _ hε0 h8).and
    (Filter.eventually_ge_atTop (z + T + 17))).exists
  obtain ⟨a, ha⟩ := cover 112 z m hD1 (by omega) hcount
  obtain ⟨A, hA1, hA2, hA3⟩ := crt (16 * m) (fun p => p - a p)
  have hAm : 16 * m ≤ A := le_trans le_primorial_self hA1
  have hnp : ∀ j, 1 ≤ j → j ≤ 112 * m → ¬ (A + j).Prime := by
    intro j hj1 hj2 hprime
    obtain ⟨p, hp, hpn, hpa⟩ := ha j (mem_Icc.mpr ⟨hj1, hj2⟩)
    have hle : a p ≤ p := by rw [← hpa]; exact (mod_lt j hp.pos).le
    have hj' : j ≡ a p [MOD p] := by rw [← hpa]; exact (mod_modEq j p).symm
    have hmod : A + j ≡ (p - a p) + a p [MOD p] := ModEq.add (hA3 p hp hpn) hj'
    rw [Nat.sub_add_cancel hle] at hmod
    have hdvd : p ∣ A + j :=
      (modEq_zero_iff_dvd).mp (hmod.trans ((modEq_zero_iff_dvd).mpr (dvd_refl p)))
    have h := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
    omega
  -- the logarithm of the window start
  have hA5 : A + 5 ≤ 4 ^ (16 * m + 2) := by
    have h2 := primorial_le_four_pow (16 * m)
    have h3 : 4 ^ (16 * m + 2) = 16 * 4 ^ (16 * m) := by rw [pow_add]; ring
    have h4 : 1 ≤ 4 ^ (16 * m) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith
  have hL : Real.log (((A + 1 : ℕ) : ℝ) + 4) ≤ (16 * (m:ℝ) + 2) * 1.3863 := by
    have hpos : (0:ℝ) < ((A + 1 : ℕ) : ℝ) + 4 := by positivity
    have hle : ((A + 1 : ℕ) : ℝ) + 4 ≤ (4:ℝ) ^ (16 * m + 2) := by
      have : ((A + 5 : ℕ) : ℝ) ≤ ((4 ^ (16 * m + 2) : ℕ) : ℝ) := by exact_mod_cast hA5
      push_cast at this ⊢; linarith
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_pow] at h1
    have h2 : ((16 * m + 2 : ℕ) : ℝ) = 16 * (m:ℝ) + 2 := by push_cast; ring
    rw [h2] at h1
    have hm0 : (0:ℝ) ≤ 16 * (m:ℝ) + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog4.le hm0]
  have hL0 : 0 ≤ Real.log (((A + 1 : ℕ) : ℝ) + 4) :=
    Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg A : (0:ℝ) ≤ A)])
  have hceil : ⌈Real.log (((A + 1 : ℕ) : ℝ) + 4)⌉₊ < 23 * m + 4 := by
    have h1 := Nat.ceil_lt_add_one hL0
    have h2 : (⌈Real.log (((A + 1 : ℕ) : ℝ) + 4)⌉₊ : ℝ) < ((23 * m + 4 : ℕ) : ℝ) := by
      rw [show ((23 * m + 4 : ℕ) : ℝ) = 23 * (m:ℝ) + 4 by push_cast; ring]
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact_mod_cast h2
  refine ⟨A + 1, by omega, ?_⟩
  intro p hp hprime
  rw [mem_Icc] at hp
  obtain ⟨j, rfl⟩ : ∃ j, p = A + j := ⟨p - A, by omega⟩
  exact hnp j (by omega) (by omega) hprime
end

namespace MeshCluster
open Finset
theorem interval_of_clusters
    (clusters : ∀ r : ℕ, ∃ k : ℕ, ∀ (H : Finset ℕ) (M b : ℕ),
      k ≤ H.card → 0 < M → (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M*x+b+a) →
      ∀ N : ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M*x+b+a).Prime).card) :
    ∀ r : ℕ, ∃ L : ℕ, ∀ T : ℕ, ∃ x ≥ T, r ≤ ((Icc x (x+L)).filter Nat.Prime).card := by
  classical
  intro r
  obtain ⟨k,hk⟩ := clusters r
  let v := k.factorial
  have hv : 0 < v := Nat.factorial_pos k
  let H := (range k).image (fun j => v*j)
  have hc : H.card = k := by
    dsimp only [H]
    rw [card_image_of_injective _ (show Function.Injective (fun j : ℕ => v*j) from
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hv h),card_range]
  have admiss : ∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬p ∣ 1*x+0+a := by
    intro p hp
    by_cases h : p ≤ k
    · refine ⟨1,?_⟩
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      have div : p ∣ v*j := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos h) _
      simp only [one_mul, Nat.add_zero]
      intro hsum
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left div).mpr hsum)
    · refine ⟨v,?_⟩
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have hj' := mem_range.mp hj
      simp only [one_mul,Nat.add_zero]
      rw [show v+v*j=v*(j+1) by ring]
      intro hd
      rcases hp.dvd_mul.mp hd with hd|hd
      · exact h (hp.dvd_factorial.mp hd)
      · have := Nat.le_of_dvd (Nat.succ_pos j) hd
        omega
  refine ⟨v*k,?_⟩
  intro T
  obtain ⟨x,hx,hh⟩ := hk H 1 0 hc.ge (by decide) admiss T
  simp only [one_mul,Nat.add_zero] at hh
  refine ⟨x,hx.le,hh.trans ?_⟩
  let A := H.filter fun a => (x+a).Prime
  have sub : A.image (x+·) ⊆ (Icc x (x+v*k)).filter Nat.Prime := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.add_le_add_left
      (Nat.mul_le_mul_left v (mem_range.mp hj).le) x⟩,hp⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (fun a : ℕ => x+a) from
    fun _ _ h => Nat.add_left_cancel h)] at count
  exact count
end MeshCluster

theorem OMA.solution : type_of% @OMA.S_oeis_a217864.main := by
  have hbv : MaynardH2.ZA :=
    PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
  exact ⟨Perry.large_mesh (MeshCluster.interval_of_clusters
    (PrimeCluster.cluster_from_distribution hbv)), Perry.empty_mesh MeshCluster.late_gap⟩
