import OMAStatements.S_oeis_a164958

/-!
A164958. For every real k > 1, arbitrarily late prime pairs u < v have
no prime in [ku,kv]. For rational k use a finite CRT covering. For
irrational k use rational approximations a/b on X = b^2. The rotation
grid has discrepancy O_Q(b) in each progression, uniformly even in the
progression modulus. This makes the unweighted Maynard second moment
equidistributed modulo Q after scaling and rounding. A small totient
ratio excludes all dangerous shifts without losing the prime cluster.

After an empty gap, look at the first recovery of the prime count
difference at scaled endpoints. The second prime in the recovering
gap has the required interval property but an earlier count at least
as large. Divergence of prime reciprocals ensures a recovery for k > 1.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
The analytic sieve below comes from the merged proof of
Erdos6.erdos_6.variants.increasing at 390edd58e8a2dfcb9207c7be6c728064eb4f7223.
Its attributions are retained. The CRT and moment arguments adapt its
methods. Credit to AllInStride for the related reduction of A164952
and the observation on arbitrarily late crowded gaps for k at least 2.
-/

-- Problem: Erdos6.erdos_6.variants.increasing (known)
-- Proves that for every m,there are infinitely many n with strictly increasing
-- consecutive prime gaps d_n < d_{n+1} < ... < d_{n+m},following
-- Banks,Freiberg,and Turnage-Butterbaugh,Consecutive primes in tuples,
-- Acta Arith. 167 (2015),261-266,and Maynard,Small gaps between primes,
-- Ann. of Math. (2) 181 (2015),383-413 / Compos. Math. 152 (2016),Theorem 3.1.
--
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1),using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps,commit
--   3344da59991ed94f9ba711217b29c1d760badfa6,Apache 2.0),merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah),and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-- * Exponentially spaced k! * 2^i offsets and CRT covering deduction adapted from
--   merged reductions/Erdos6.erdos_6.variants.increasing.R1.lean (by Need17Bread).
alias Qa:=Finset.mem_filter
alias Qb:=Real.rpow_le_rpow_of_exponent_le
alias Qc:=Nat.cast_nonneg
alias Qd:=Finset.sum_le_sum_of_subset_of_nonneg
alias Qe:=mul_nonneg
alias Qf:=Finset.sum_le_sum
alias Qg:=abs_nonneg
alias Qh:=abs_of_nonneg
alias Qi:=sq_nonneg
alias Qj:=zero_le_one
alias Qk:=if_neg
alias Ql:=mul_le_mul_of_nonneg_left
alias Qm:=Fin.sum_univ_eq_sum_range
alias Qn:=Real.rpow_nonneg
alias Qo:=norm_add_le
alias Qp:=abs_of_pos
alias Qq:=Real.rpow_add
alias Qr:=one_le_mul_of_one_le_of_one_le
alias Qs:=Real.rpow_pos_of_pos
alias Qt:=Real.sqrt_nonneg
alias Qu:=Real.log_le_log
alias Qv:=if_pos
alias Qw:=div_nonneg
alias Qx:=Nat.lt_floor_add_one
alias Qy:=Complex.continuous_re
alias Qz:=le_rfl
alias Q0:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Q1:=mul_le_of_le_one_right
alias Q2:=Nat.mem_divisors
alias Q3:=Nat.totient_pos
alias Q4:=Nat.floor_le
alias Q5:=pow_nonneg
alias Q6:=sub_nonneg
alias Q7:=mul_le_mul_of_nonneg_right
alias Q8:=Nat.cast_le
alias Q9:=Real.rpow_neg
alias QA:=norm_sum_le
alias QB:=Real.one_le_rpow
alias QC:=Function.update_of_ne
alias QD:=Nat.floor_mono
alias QE:=norm_sub_le
alias QF:=Complex.re_le_norm
alias QG:=Real.rpow_le_rpow
alias QH:=one_div_pos
alias QI:=Real.sq_sqrt
alias QJ:=abs_le
alias QK:=Finset.prod_nonneg
alias QL:=Nat.coprime_primes
alias QM:=Nat.Coprime.prod_right
alias QN:=Convex.norm_image_sub_le_of_norm_deriv_le
alias QO:=Complex.abs_im_le_norm
alias QP:=Real.rpow_le_rpow_of_nonpos
alias QQ:=Nat.add_sub_of_le
alias QR:=NNReal.coe_le_coe
alias QS:=inv_nonneg
alias QT:=Finset.filter_subset
alias QU:=ArithmeticFunction.abs_moebius_le_one
alias QV:=Real.mul_rpow
alias QW:=Nat.ModEq.add_right_cancel'
alias QX:=Finset.sum_comm
alias QY:=Finset.prod_filter
alias QZ:=tendsto_const_nhds
alias Za:=Nat.ModEq.add_left_cancel'
alias Zb:=norm_pos_iff
alias Zc:=mul_le_of_le_one_left
alias Zd:=Finset.abs_sum_le_sum_abs
alias Ze:=div_le_one
alias Zf:=Finset.mem_sigma
alias Zg:=Finset.eq_of_subset_of_card_le
alias Zh:=Nat.mul_le_mul_right
alias Zi:=Finset.prod_pos
alias Zj:=Finset.prod_eq_zero
alias Zk:=Nat.mul_le_mul_left
alias Zl:=Finset.sum_image
alias Zm:=div_le_div_of_nonneg_right
alias Zn:=add_nonneg
alias Zo:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
alias Zp:=Real.rpow_def_of_pos
alias Zq:=Nat.eq_of_mul_eq_mul_left
alias Zr:=Nat.cast_ne_zero
alias Zs:=lt_mem_nhds
alias Zt:=Nat.zero_lt_of_lt
alias Zu:=Nat.lt_succ_of_le
alias Zv:=ArithmeticFunction.pmul_apply
alias Zw:=one_div_le_one_div_of_le
alias Zx:=Nat.not_dvd_of_pos_of_lt
alias Zy:=Nat.card_eq_fintype_card
alias Zz:=Finset.card_filter_le
alias Z0:=harmonic_le_one_add_log
alias Z1:=Finset.mem_of_mem_erase
alias Z2:=Finset.image_subset_iff
alias Z3:=Finset.sum_range_succ
alias Z4:=Finset.mul_prod_erase
alias Z5:=DirichletCharacter.sum_char_inv_mul_char_eq
alias Z6:=norm_sub_rev
alias Z7:=harmonic_pos
alias Z8:=Nat.floor_lt
alias Z9:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
alias ZA:=Finset.mem_of_mem_filter
alias ZB:=Finset.le_sup
alias ZC:=Nat.mul_pos
alias ZD:=Nat.div_le_div_right
alias ZE:=Nat.cast_lt
alias ZF:=Function.update_self
alias ZG:=Finset.sum_erase_add
alias ZH:=Units.val_injective
alias ZI:=Nat.ceil_lt_add_one
alias ZJ:=Finset.sum_insert
alias ZK:=one_div_mul_eq_div
alias ZL:=abs_sub_le
alias ZM:=Complex.norm_le_abs_re_add_abs_im
alias ZN:=inv_pos
alias ZO:=closure_ball
alias ZP:=abs_zero
alias ZQ:=Real.sqrt_le_left
alias ZR:=Nat.le_floor
alias ZS:=Nat.le_ceil
alias ZT:=Nat.floor_eq_zero
alias ZU:=Nat.factorial_pos
alias ZV:=DirichletCharacter.conductor_one
alias ZW:=Classical.not_forall
alias ZX:=ArithmeticFunction.zeta_apply_ne
alias ZY:=Nat.Primes.not_summable_one_div
alias ZZ:=Finset.single_le_sum
alias Xa:=PiLp.inner_apply
alias Xb:=Nat.le_add_right
alias Xc:=Nat.gcd_dvd_left
alias Xd:=Finset.sum_sigma
alias Xe:=Complex.cpow_one
alias Xf:=Complex.cpow_add
alias Xg:=sub_ne_zero
alias Xh:=Nat.Prime.not_coprime_iff_dvd
alias Xi:=summable_geometric_of_lt_one
alias Xj:=Nat.totient_mul
alias Xk:=Nat.pos_of_dvd_of_pos
alias Xl:=Nat.le_floor_iff
alias Xm:=Nat.div_add_mod
alias Xn:=Finset.card_pos
alias Xo:=summable_of_ne_finset_zero
alias Xq:=Real.log_le_sub_one_of_pos
alias Xr:=Nat.mul_le_mul
alias Xs:=Nat.mod_lt
alias Xt:=Finset.prod_one_add
alias Xu:=Finset.prod_map
alias Xv:=Finset.inter_subset_right
alias Xw:=tsum_mul_left
alias Xx:=summable_of_sum_range_le
alias Xy:=Real.sqrt_mul
alias Xz:=Nat.nth_count
alias X0:=Nat.le_of_dvd
alias X1:=Finset.inter_subset_left
alias X2:=decide_eq_false_iff_not
alias X3:=Nat.lt_nth_iff_count_lt
alias X4:=Nat.count_le_iff_le_nth
alias X5:=LSeries.term_of_ne_zero
alias X6:=sub_div
alias X7:=norm_tsum_le_tsum_norm
alias X8:=le_mul_of_one_le_right
alias X9:=Real.summable_nat_rpow
alias XA:=Nat.succ_pos
alias XB:=Nat.mul_comm
alias XC:=Nat.cast_pow
alias XD:=Fintype.sum_prod_type'
alias XE:=Finset.mem_union_right
alias XF:=Finset.card_le_one
alias XG:=le_mul_of_one_le_left
alias XH:=Real.rpow_mul
alias XI:=Real.exp_le_exp
alias XJ:=Finset.mem_union_left
alias XK:=tsum_eq_sum
alias XL:=pow_le_pow_of_le_one
alias XM:=le_abs_self
alias XN:=dvd_mul_of_dvd_right
alias XO:=Nat.one_pos
alias XP:=Nat.div_pos
alias XQ:=Fintype.card_pos_iff
alias XR:=Finset.sum_singleton
alias XS:=Finset.powerset_univ
alias XT:=Finset.map_injective
alias XU:=Filter.Eventually.of_forall
alias XV:=Complex.cpow_neg_one
alias XW:=Real.norm_of_nonneg
alias XX:=Real.add_one_le_exp
alias XY:=Nat.pow_le_pow_left
alias XZ:=Nat.mul_div_cancel'
alias Wa:=Nat.div_le_div_left
alias Wb:=MulChar.star_apply'
alias Wc:=MulChar.map_nonunit
alias Wd:=Finset.subset_empty
alias We:=Finset.prod_subtype
alias Wf:=Finset.erase_insert
alias Wg:=Finset.card_eq_zero
alias Wh:=one_le_two
alias Wi:=one_div_mul_cancel
alias Wj:=div_lt_one
alias Wk:=abs_of_neg
alias Wl:=Real.rpow_zero
alias Wm:=Nat.sub_add_cancel
alias Wn:=Nat.log_mono_right
alias Wo:=Finset.sum_subtype
alias Wp:=Finset.prod_eq_one
alias Wq:=Finset.one_le_prod
alias Wr:=div_div
alias Ws:=dif_pos
alias Wt:=ZMod.inv_coe_unit
alias Wu:=Real.sqrt_sq
alias Wv:=Real.rpow_neg_one
alias Ww:=Real.pi_pos
alias Wx:=Nat.totient_prime
alias Wy:=Nat.succ_le_of_lt
alias Wz:=Nat.le_of_lt_succ
alias W0:=Nat.gcd_dvd_right
alias W1:=Nat.dvd_prime_pow
alias W2:=NNReal.coe_nonneg
alias W3:=Function.comp_def
alias W4:=Fintype.sum_sigma
alias W5:=Finset.sum_sigma'
alias W6:=continuous_const
alias W7:=Nat.lt_succ_self
alias W8:=Nat.coprime_comm
alias W9:=Finset.sum_union
alias WA:=Finset.sum_nbij'
alias WB:=Finset.prod_comm
alias WC:=Complex.mul_conj
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF,mem_range → mem_rangeF,mem_erase → mem_eraseF,mem_image → mem_imageF,card_le_card → card_le_cardF,mem_Ico → mem_IcoF,mem_insert → mem_insertF,disjoint_left → disjoint_leftF,Ico → IcoF,mem_union → mem_unionF,mem_insert_self → mem_insert_selfF,nonempty_iff_ne_empty → nonempty_iff_ne_emptyF,mem_product → mem_productF,mem_insert_of_mem → mem_insert_of_memF,mem_singleton → mem_singletonF,Icc → IccF,Ioc → IocF,range → rangeF,univ → univF,mem_Icc → memIccF,mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR,log_nonneg → log_nonnegR,log_pos → log_posR,log_pow → log_powR,log → lnR,sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt,zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN,pos_of_ne_zero → pos_of_ne_zeroN,zero_le → zero_leN,le_of_dvd → le_of_dvdN,add_le_add_right → add_le_add_rightN,div_le_self → div_le_selfN,le_succ → le_succN,mul_pos → mul_posN,cast_sub → cast_subN,mod_lt → mod_ltN,div_mul_cancel → div_mul_cancelN,one_le_iff_ne_zero → one_le_iff_ne_zeroN,sub_le → sub_leN,le_div_iff_mul_le → le_div_iff_mul_leN,add_sub_cancel → add_sub_cancelN,div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT,sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DirChar (q:ℕ):=DirichletCharacter ℂ q
variable {ι:Type*}
variable {E:Type*}
variable {β:Type*}
variable {α:Type*}
variable {Q X q n N L k r p W d ν:ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l:ℝ}
variable {T:Finset ℕ}
variable {s:ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divMult (k n:ℕ):ℕ:= (arithZeta^k) n
lemma divMult_succ (k n:ℕ) :
   divMult (k+1) n = ∑ d∈ n.divisors,divMult k d:=by
 simp only [divMult,pow_succ,ArithmeticFunction.mul_zeta_apply]
-- Both divisor estimates use the same injection (q,d) ↦ (d,q/d).
lemma divisorPair_embedding (Q:ℕ) :
    let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
    let e:=fun x:(a:ℕ) × ℕ => (x.2,x.1/x.2)
    (∀ x∈ s,e x∈(IccF 1 Q) ×ˢ (IccF 1 Q)) ∧ Set.InjOn e s:=by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 constructor
 ·
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=Zf.mp hx
    obtain ⟨f6,j3⟩:=memIccF.mp hq
    obtain ⟨h7,p8⟩:=Q2.mp hd
    have s2:0 < d:=Xk h7 f6
    have z6:d≤ q:=le_of_dvdN f6 h7
    have bt:0 < q/d:=XP z6 s2
    exact mem_productF.mpr ⟨memIccF.mpr ⟨s2,z6.trans j3⟩,
      memIccF.mpr ⟨bt,(div_le_selfN q d).trans j3⟩⟩
 ·
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=Zf.mp hx
    obtain ⟨ao,j7⟩:=Zf.mp hy
    have pj:d = d':=congrArg Prod.fst he
    have d4:q/d = q'/d':=congrArg Prod.snd he
    have h7:d∣ q:= (Q2.mp hd).1
    have kf:d'∣ q':= (Q2.mp j7).1
    have ti:q = q':=by rw [← div_mul_cancelN h7,← div_mul_cancelN kf,d4,pj]
    subst d'
    subst q'
    rfl
lemma recip_div_sum_le (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨q4,q5⟩:=divisorPair_embedding Q
 have b1:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) =
     ∑ x∈ s,f (e x).1/(e x).1/(e x).2:=by
   dsimp only [s]
   rw [Xd]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have h7:= (Q2.mp hd).1
   dsimp only [e]
   rw [Wr,← cast_mul,XZ h7]
 rw [b1]
 calc
   _ = ∑ x∈ s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by rw [Zl q5]
   _≤∑ x∈ t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
     Qd                             (Z2.mpr                      q4)
       (λ x _ _ ↦ Qw (Qw (hf _) (Qc _)) (Qc _))
   _ = _:=by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [QX]
lemma sum_divMult_recip_le (k Q:ℕ) :
   (∑ q∈ IccF 1 Q,(divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:=by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have es:=one_le_iff_ne_zeroN.mpr hQ
     simp [divMult,ArithmeticFunction.one_apply,ite_div,es]
 | succ k ih =>
   have h:=recip_div_sum_le (λ n ↦ (divMult k n:ℝ))
     (λ n ↦ Qc _) Q
   simp [divMult_succ] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulR_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg λ _ _ ↦ QS.mpr (Qc _))
def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ:=
 ∑ n∈(IocF L U).filter (λ n ↦ n % q = c),f n
def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ:=
 residueSlice f 0 Y q c
def endptError (x:ℝ) (q:ℕ):NNReal:=
 (rangeF q).sup λ c ↦ if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (Qg _) else 0
lemma endptClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (a1:Nat.Coprime c q) :
   |residuePrefix mangoldt X q c-(X:ℝ)/q.totient| ≤
     (endptError X q:ℝ):=by
 have h:=ZB (f:=fun c => if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (Qg _) else 0) (mem_rangeF.mpr hc)
 have hr:=QR.mpr h
 simpa only [Qv a1,NNReal.coe_mk,floor_natCast,endptError] using hr
def BombieriVinogradov:Prop:=
 ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x →
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-b)⌋₊,
       (endptError x q:ℝ))≤ M*x*(lnR x)^(-A)
lemma harm_le_twice_log (n3:Q≤ X) (hL:1≤ lnR (X:ℝ)) :
   (harmonic Q:ℝ)≤2*lnR (X:ℝ):=by
 have o5:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact Qd (Finset.range_mono n3) (by intros; positivity)
 have hh:=Z0 X
 linarith
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def primeCharPrefix (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
def primeCharError (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ:=
 primeCharPrefix x χ-if χ=1 then (x:ℂ) else 0
lemma char_prefix_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a1:Nat.Coprime c q) :
   ∑ χ:DirChar q,χ (c:ZMod q)⁻¹*primeCharPrefix x χ=
     (q.totient:ℂ)*(residuePrefix mangoldt ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr a1
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔ n%q=c:=by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [mul_sum,←mul_assoc]
 rw [QX]
 simp_rw [←sum_mul,Z5 ℂ hu,he]
 simp [residuePrefix,residueSlice,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma char_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a1:Nat.Coprime c q) :
   ∑ χ:DirChar q,χ (c:ZMod q)⁻¹*primeCharError x χ=
     (q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr a1
 have fj:IsUnit (c:ZMod q)⁻¹:=by
   obtain ⟨u,hu⟩:=hu
   rw [←hu,Wt]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast ne_of_gt (Q3.mpr hq)
 simp only [primeCharError,mul_sub,sum_sub_distrib]
 rw [char_prefix_orthogonality x hq hc a1]
 simp [Finset.sum_ite_eq',MulChar.one_apply fj]
 push_cast
 field_simp
lemma endptClassError_le_char_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a1:Nat.Coprime c q) :
   |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DirChar q,‖primeCharError x χ‖)/(q.totient:ℝ):=by
 have n7:(0:ℝ)<q.totient:=by exact_mod_cast Q3.mpr hq
 apply (le_div_iff₀ n7).mpr
 have hh:=char_error_orthogonality x hq hc a1
 calc
   _ = ‖(q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DirChar q,χ (c:ZMod q)⁻¹*primeCharError x χ‖:=congrArg norm hh.symm
   _≤∑ χ:DirChar q,‖χ (c:ZMod q)⁻¹*primeCharError x χ‖:=QA _ _
   _≤_:=by
     apply Qf
     intro χ _
     rw [norm_mul]
     exact Zc (norm_nonneg _) (χ.norm_le_one _)
def charMeanError (x:ℝ) (q:ℕ):ℝ:=
 (∑ χ:DirChar q,‖primeCharError x χ‖)/(q.totient:ℝ)
lemma charMeanError_nonneg (x:ℝ) (q:ℕ):0≤ charMeanError x q:=by
 unfold charMeanError
 positivity
lemma endptError_le_charMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤ charMeanError x q:=by
 change (endptError x q:ℝ)≤(⟨charMeanError x q,charMeanError_nonneg x q⟩:NNReal)
 apply QR.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a1
 · exact QR.mp (endptClassError_le_char_sum x hq (mem_rangeF.mp hc) a1)
 · exact bot_le
lemma mangoldt_noncoprime_sum_le (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*lnR q:=by
 classical
 let S:= (IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q ∧ mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈ S,mangoldt n:=by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases a1:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [a1,hn]
 rw [he]
 have b2:S⊆(q^(Nat.log   2 X)).divisors:=by
   intro n hn
   obtain ⟨da,oc,ob⟩:=Qa.mp hn
   obtain ⟨p,k,hp,_hk,y9⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp ob
   have a2:=Nat.prime_iff.mpr hp
   have pq:p∣ q:=by
     by_contra hd
     have hc:= (a2.coprime_iff_not_dvd).mpr hd
     exact oc (y9 ▸ hc.pow_left k)
   have oq:k≤ Nat.log 2 X:=by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤ p^k:=XY a2.two_le k
       _ = n:=y9
       _≤ X:= (memIocF.mp da).2
   apply Q2.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←y9]
   exact (pow_dvd_pow_of_dvd pq k).trans (pow_dvd_pow q oq)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n:=
     Qd b2 (λ _ _ _ ↦ vonMangoldt_nonneg)
   _ = lnR ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
   _ = _:=by rw [XC,log_powR]
lemma primChar_eq_one_iff {q:ℕ} (hq:0<q) (χ:DirChar q) :
   χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma primeCharPrefix_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have fo (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have b0 (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0:=
   χ.map_nonunit (λ h ↦ hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈ IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=by
     congr 1
     simp only [primeCharPrefix,sub_mul,sum_sub_distrib]
   _≤∑ n∈ IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=QA _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (λ n ↦ ¬Nat.Coprime n q),mangoldt n:=by
     rw [sum_filter]
     apply Qf
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,fo n hn]
     · simp [Qv hn,b0 n hn,norm_mul,norm_neg,norm_real,norm_eq_absR,Qh vonMangoldt_nonneg]
       exact Zc vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:=mangoldt_noncoprime_sum_le _ hq
lemma primeCharError_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ-primeCharError x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have he:primeCharError x χ-primeCharError x χ.primitiveCharacter=
     primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter:=by
   simp only [primeCharError,primChar_eq_one_iff hq χ]
   ring
 rw [he]
 exact primeCharPrefix_prim_difference x hq χ
lemma primeCharError_le_prim (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ‖≤‖primeCharError x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have hn:=Qo (primeCharError x χ.primitiveCharacter)
   (primeCharError x χ-primeCharError x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_prim_difference x hq χ) _)
lemma charMeanError_le_prim_average (x:ℝ) {q:ℕ} (hq:0<q) :
   charMeanError x q≤
     (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have n7:(0:ℝ)<q.totient:=by exact_mod_cast Q3.mpr hq
 have d0:Fintype.card (DirChar q)=q.totient:=by
   simpa only [Zy] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold charMeanError
 calc
   _≤(∑ χ:DirChar q,(‖primeCharError x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q))/(q.totient:ℝ):=
     divRight_le (Qf (λ χ _ ↦ primeCharError_le_prim x hq χ)) n7.le
   _ = _:=by
     rw [sum_add_distrib,sum_const,card_univ,d0,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ n7.ne'
def primErrorMass (x:ℝ) (d:ℕ):ℝ:=
 ∑ χ∈(univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive,
   ‖primeCharError x χ‖
lemma primErrorMass_nonneg (x:ℝ) (d:ℕ):0≤ primErrorMass x d:=by
 unfold primErrorMass
 positivity
lemma induced_prim_sum_le (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)≤
     ∑ d∈ q.divisors,primErrorMass x d:=by
 classical
 let i:DirChar q → Sigma (DirChar):=
   λ χ ↦ ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DirChar) → DirChar q:=
   λ p ↦ if h:p.1∣ q then DirichletCharacter.changeLevel h p.2 else 1
 have m9 (χ:DirChar q):lift (i χ)=χ:=by
   dsimp [lift,i]
   rw [Ws χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:=by
   intro χ ψ h
   simpa only [m9] using congrArg lift h
 let S:=q.divisors.sigma (λ d ↦
   (univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive)
 have b2:univF.image i⊆S:=by
   intro p hp
   obtain ⟨χ,_,rfl⟩:=mem_imageF.mp hp
   exact Zf.mpr ⟨Q2.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     Qa.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈ univF.image i,‖primeCharError x p.2‖:=by rw [Zl (λ _ _ _ _ h ↦ hi h)]
   _≤∑ p∈ S,‖primeCharError x p.2‖:=
     Qd b2 (λ _ _ _ ↦ norm_nonneg _)
   _ = _:=by rw [Xd]; rfl
lemma endptError_le_prim_conds (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤(∑ d∈ q.divisors,primErrorMass x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 apply (endptError_le_charMeanError x hq).trans
 apply (charMeanError_le_prim_average x hq).trans
 exact add_le_add_left (divRight_le (induced_prim_sum_le x hq) (Qc _)) _
lemma nat_le_card_divs_mul_phi (q:ℕ):q≤ q.divisors.card*q.totient:=by
 calc
   q = ∑ d∈ q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈ q.divisors,q.totient:=by
     apply Qf
     intro d hd
     exact le_of_dvdN (Q3.mpr (pos_of_ne_zeroN (Q2.mp hd).2))
       (Nat.totient_dvd_of_dvd (Q2.mp hd).1)
   _ = _:=by simp
lemma divMult_two (q:ℕ):divMult 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,divMult_succ]
 calc
   _ = ∑ _d∈ q.divisors,1:=by
     apply sum_congr rfl
     intro d hd
     simp [divMult,ZX
       (Xk (Q2.mp hd).1 (pos_of_ne_zeroN (Q2.mp hd).2)).ne']
   _ = _:=by simp
lemma sum_phi_recip_le (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply le_trans (Qf (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divMult_recip_le 2 Q)
 intro q hq
 have p8:(0:ℝ)<q:=by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:=by exact_mod_cast Q3.mpr (memIccF.mp hq).1
 rw [divMult_two,div_le_div_iff₀ hp p8,one_mul]
 exact_mod_cast nat_le_card_divs_mul_phi q
lemma recip_phi_div_sum_le (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨q4,q5⟩:=divisorPair_embedding Q
 have b1:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈ s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
   dsimp only [s]
   rw [Xd]
   apply Qf
   intro q hq
   rw [sum_div]
   apply Qf
   intro d hd
   have h7:= (Q2.mp hd).1
   have p8:0<q:= (memIccF.mp hq).1
   have s2:0<d:=Xk h7 p8
   have h5:=XP (le_of_dvdN p8 h7) s2
   have ht:(d.totient:ℝ)*(q/d).totient≤ q.totient:=by
     have hh:=Nat.totient_super_multiplicative d (q/d)
     rw [XZ h7] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [Wr]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast Q3.mpr s2) (by exact_mod_cast Q3.mpr h5)) ht
 apply b1.trans
 calc
   _ = ∑ x∈ s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by rw [Zl q5]
   _≤∑ x∈ t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
     Qd                             (Z2.mpr                      q4)
       (λ x _ _ ↦ Qw (Qw (hf _) (Qc _)) (Qc _))
   _ = (∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈ IccF 1 Q,(1:ℝ)/k.totient):=by
     simp [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum]
     rw [QX]
   _≤_:=mulL_le (sum_phi_recip_le Q)
     (sum_nonneg (λ _ _ ↦ Qw (hf _) (Qc _)))
lemma endptErrors_le_prim_wted_sum (x:ℝ) (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(endptError x q:ℝ))≤
     (∑ d∈ IccF 1 Q,primErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
 calc
   _≤∑ q∈ IccF 1 Q,((∑ d∈ q.divisors,primErrorMass x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q):=
     Qf (λ q hq ↦ endptError_le_prim_conds x (memIccF.mp hq).1)
   _ = (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,primErrorMass x d)/(q.totient:ℝ))+
       ∑ q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=sum_add_distrib
   _≤_:=by
     apply add_le_add (recip_phi_div_sum_le _ (primErrorMass_nonneg x) Q)
     calc
       _≤∑ _q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
         apply Qf
         intro q hq
         exact mulL_le (Qu
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (Qc _)
       _ = _:=by simp [mul_assoc]
def arithCutoff (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨λ n ↦ if n≤ T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   arithCutoff T f n=if n≤ T then f n else 0:=rfl
lemma vaughan_identity (U V:ℕ) :
   mangoldt =
     arithCutoff U mangoldt+
     arithCutoff V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     arithCutoff V (moebius:ArithmeticFunction ℝ)*
       arithCutoff U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-arithCutoff V moebius)*
       (mangoldt-arithCutoff U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):=by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have oi:(moebius:ArithmeticFunction ℝ)*arithZeta=1:=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (arithCutoff U mangoldt-mangoldt)*oi
def vaughanSecondCoeff (U:ℕ):ArithmeticFunction ℝ:=
 (mangoldt-arithCutoff U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma vaughanSecondCoeff_eq (U n:ℕ) :
   vaughanSecondCoeff U n=
     ∑ d∈ n.divisors,if U<d then mangoldt d else 0:=by
 rw [vaughanSecondCoeff,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤ U then mangoldt d else 0)=_
 by_cases hd:d≤ U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma vaughanSecondCoeff_nonneg (U n:ℕ) :
   0≤ vaughanSecondCoeff U n:=by
 rw [vaughanSecondCoeff_eq]
 exact sum_nonneg (λ _ _ ↦ by split_ifs <;> positivity)
lemma vaughanSecondCoeff_le_log (U n:ℕ) :
   vaughanSecondCoeff U n≤ lnR n:=by
 rw [vaughanSecondCoeff_eq,←ArithmeticFunction.vonMangoldt_sum]
 apply Qf
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma vaughanSecondCoeff_zero_of_le {U n:ℕ} (hn:n≤ U) :
   vaughanSecondCoeff U n=0:=by
 rw [vaughanSecondCoeff_eq]
 apply sum_eq_zero
 intro d hd
 have z6:=le_of_dvdN (pos_of_ne_zeroN (Q2.mp hd).2)
   (Q2.mp hd).1
 exact Qk (by omega)
open scoped ComplexConjugate
lemma symmetric_kernel_quad_le {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈ s,∀ j∈ s,0≤ w i j)
   (hs:∀ i∈ s,∀ j∈ s,w i j=w j i) :
   (∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤∑ i∈ s,a i^2*(∑ j∈ s,w i j):=by
 have hh:(∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤
     ∑ i∈ s,∑ j∈ s,(a i^2*w i j+a j^2*w i j)/2:=by
   apply Qf
   intro i hi
   apply Qf
   intro j hj
   have h:=Qe (Qi (a i-a j)) (hw i hi j hj)
   nlinarith
 have fk:(∑ i∈ s,∑ j∈ s,a j^2*w i j)=(∑ i∈ s,∑ j∈ s,a i^2*w i j):=by
   rw [QX]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:=hh
   _ = _:=by
     simp_rw [←sum_div,sum_add_distrib]
     rw [fk]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈ s,c i • v i‖^2≤∑ i∈ s,‖c i‖^2*(∑ j∈ s,‖inner ℂ (v i) (v j)‖):=by
 calc
   _ = ∑ i∈ s,∑ j∈ s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [QX]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re = _
     congr 1
     ring
   _≤∑ i∈ s,∑ j∈ s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
     apply Qf
     intro i _
     apply Qf
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       QF (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:=symmetric_kernel_quad_le s (λ i ↦ ‖c i‖)
     (λ i j ↦ ‖inner ℂ (v i) (v j)‖) (λ _ _ _ _ ↦ norm_nonneg _)
     (λ i _ j _ ↦ by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤ B)
   (fp:∀ i∈ s,(∑ j∈ s,‖inner ℂ (v i) (v j)‖)≤ B) (x:E) :
   (∑ i∈ s,‖inner ℂ (v i) x‖^2)≤ B*‖x‖^2:=by
 let c:ι→ℂ:=fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈ s,c i • v i
 let A:ℝ:= ∑ i∈ s,‖c i‖^2
 have hA:0≤ A:=sum_nonneg (λ _ _ ↦ Qi _)
 have hy:‖y‖^2≤ B*A:=by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _≤∑ i∈ s,‖c i‖^2*B:=Qf
       (λ i hi ↦ mulL_le (fp i hi) (Qi _))
     _ = B*A:=by rw [←sum_mul,mul_comm]
 have e5:inner ℂ x y=(A:ℂ):=by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using WC (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [e5,norm_real,norm_eq_absR,Qh hA] at hn
 have oh:A^2≤‖x‖^2*‖y‖^2:=by nlinarith [norm_nonneg x,norm_nonneg y]
 have b4:=mulL_le hy (Qi ‖x‖)
 change A≤ B*‖x‖^2
 by_cases ji:A=0
 · rw [ji]
   exact Qe hB (Qi _)
 · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm ji))
   calc
     A*A = A^2:=by ring
     _≤_:=oh.trans b4
     _ = _:=by ring
def bvExp (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:=by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:=by simp [bvExp,Complex.norm_exp]
lemma bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:=by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):=by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:=by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma bvExp_sub_one_lower (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:=by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤ Real.pi/2:=by
   rw [abs_mul,Qp Ww]
   nlinarith [Ww]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [abs_mul,Qp Ww] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have w4:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [w4,norm_eq_absR,abs_mul,Qp (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (c7:x≠0) :
   ‖∑ n∈ rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:=abs_pos.mpr c7
 have c2:=bvExp_sub_one_lower hx
 have hn:=lt_of_lt_of_le (by positivity:0<4*|x|) c2
 have he:=geom_sum_mul (bvExp x) N
 have a4:=congrArg norm he
 rw [norm_mul] at a4
 have hu:‖bvExp x^N-1‖≤2:=by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:=QE _ _
     _ = 2:=by simp [norm_pow]; norm_num
 have mx:‖∑ n∈ rangeF N,bvExp x^n‖*(4*|x|)≤2:=by exact (mulL_le c2 (norm_nonneg _)).trans (a4.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈ s,1≤ t i ∧ t i≤ D)
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→1≤|t i-t j|) :
   (∑ i∈ s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ℕ:=fun i => ⌊t i⌋₊
 have hr:∀ i∈ s,r i∈ IccF 1 D:=by
   intro i hi
   exact memIccF.mpr ⟨ZR (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have c6:Set.InjOn r s:=by
   intro i hi j hj he
   by_contra e0
   have h:=a8 i hi j hj e0
   have oz:=Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have tv:=Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have oy:=Qx (t i)
   have tt:=Qx (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at oz oy
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _≤∑ i∈ s,1/(r i:ℝ):=by
     apply Qf
     intro i hi
     apply Zw
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈ s.image r,1/(k:ℝ):= (Zl (f:=fun k:ℕ => (1:ℝ)/k) c6).symm
   _≤∑ k∈ IccF 1 D,1/(k:ℝ):=
     Qd                             (Z2.mpr                      hr)
       (λ _ _ _ ↦ by positivity)
   _ = _:=by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈ s,1/(D:ℝ)≤ t i ∧ t i≤1)
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈ s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have n4:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=recip_sum_le_harm s (λ i ↦ (D:ℝ)*t i) D
   (λ   i hi ↦  ⟨by have h:=mulL_le (ht i hi).1 n4.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (λ   i hi j hj e0 ↦  by
     rw [←mul_sub,abs_mul,Qp n4]
     have h:= (div_le_iff₀ n4).mp (a8 i hi j hj e0)
     nlinarith)
 have hm:=mulL_le hh n4.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈ s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
     apply sum_congr rfl
     intro i _
     field_simp
   _≤_:=hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:=by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:=by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:=by simpa using bvExp_int (-m)
 rw [h,mul_one]
def bvCentered (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact QJ.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:=bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈ rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*x):=by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈ s) (hj:j∈ s) (e0:i≠ j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:=by
 have h:=a8 i hi j hj e0 (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s) :
   (∑ j∈ s,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j => bvCentered (θ j-θ i)
 have n4:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀ j∈ t,1/(D:ℝ)≤|r j|:=by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨ou,ot⟩
   exact a8 j ot i hi ou ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈ t,r j≠0:=by
   intro j hj ov
   have h:=hr j hj
   rw [ov,ZP] at h
   exact (not_le_of_gt (QH.mpr n4)) h
 have f7:∀ j∈ t,∀ k∈ t,j≠ k→1/(D:ℝ)≤|r j-r k|:=by
   intro j hj k hk w2
   exact centered_difference_separated s θ a8 (θ i)
     (Z1 hj) (Z1 hk) w2
 have g0:∀ b:Bool,
     (∑ j∈ t.filter (λ j ↦ decide (0≤ r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((Qa.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk w2
     have h:=f7 j ((Qa.mp hj).1) k ((Qa.mp hk).1) w2
     have dk:= (Qa.mp hj).2
     have dj:= (Qa.mp hk).2
     cases b <;> simp only [X2,decide_eq_true_eq,not_le] at dk dj
     · simpa only [Wk dk,Wk dj,neg_sub_neg,abs_sub_comm] using h
     · simpa only [Qh dk,Qh dj] using h
 have sk:(∑ j∈ t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
   have hp:=g0 true
   have hm:=g0 false
   simp only [decide_eq_true_eq,X2] at hp hm
   have he:=Finset.sum_filter_add_sum_filter_not t (λ j ↦ 0≤ r j) (λ j ↦ 1/|r j|)
   linarith
 have sm:(∑   j∈ t,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
   calc
     _≤∑ j∈ t,1/(2*|r j|):=by
       apply Qf
       intro j hj
       rw [←exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _ = (∑ j∈ t,1/|r j|)/2:=by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:=by linarith
 rw [←ZG _ _ hi]
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (λ n ↦ bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ-η)):=by
 simp only [Xa,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
   intro n
   ring
 simp_rw [he]
 exact Qm (λ n:ℕ ↦ bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):=by
 simp only [Xa,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (λ _ _ ↦ by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀ i∈ s,(∑ j∈ s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:=exponential_kernel_row_bound s (λ i ↦ -θ i) hD
     (λ   j hj k hk w2 m ↦  by
       have h:=a8 j hj k hk w2 (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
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
 have h:=gram_large_sieve s (λ i ↦ bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coeffs,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,Qp (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (Qc _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ} (hr:0≤ r ∧ r<1) (ht:0≤ t ∧ t<1) (cn:r≠ t)
   (nm:r.den≤ Q) (my:t.den≤ Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have mv:r-t-(m:ℚ)≠0:=by
   intro he
   have df:m=0:=by
     have d3:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
     have u4:(m:ℚ)<1:=by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:=by exact_mod_cast d3
     have h2:m<1:=by exact_mod_cast u4
     omega
   simp only [df,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact cn he
 have hd:(r-t-(m:ℚ)).den≤ Q^2:=by
   rw [Rat.sub_intCast_den]
   calc
     _≤ r.den*t.den:=le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _≤ Q*Q:=Xr nm my
     _ = _:=by ring
 have hl:=rat_abs_lower (r-t-(m:ℚ)) mv
 push_cast at hl
 exact (Zw
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈ s,0≤ r ∧ r<1 ∧ r.den≤ Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have h:=additive_large_sieve s (λ r ↦ (r:ℝ)) (pow_pos hQ 2)
   (λ   r hr t ht cn m ↦  rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ cn
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [XC] using h
lemma conj_stdAddChar (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma conj_gaussSum_eq_dft_inverse (χ:DirChar q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DirChar q) 1:=by
 simp [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul]
 apply sum_congr rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:=Wb χ a
 rw [h,mul_comm]
lemma prim_gauss_mul_conjugate {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
 have hf:ZMod.dft χ=(λ k ↦ χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
lemma prim_gauss_norm_sq {χ:DirChar q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
 have h:=prim_gauss_mul_conjugate hχ
 rw [WC,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def charUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DirChar q):=WithLp.toLp 2 (λ χ ↦ χ u)
lemma conj_char_unit (χ:DirChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [Wb,MulChar.inv_apply,Ring.inverse_unit,Wt]
lemma inner_charUnitVector (u v:(ZMod q)ˣ) :
   inner ℂ (charUnitVector u) (charUnitVector v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [Xa,RCLike.inner_apply,charUnitVector]
 simp_rw [conj_char_unit]
 have he:(∑ χ:DirChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:DirChar q,χ (u.val⁻¹)*χ v:=by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,Z5 ℂ u.isUnit]
 simp only [Units.val_inj]
lemma char_transf_bound {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (charUnitVector u) (charUnitVector v)‖)=(q.totient:ℝ):=by
   intro u
   simp only [inner_charUnitVector]
   simp_rw [apply_ite norm]
   simp
 have h:=norm_sum_smul_sq_le_gram univF (λ u:(ZMod q)ˣ ↦ charUnitVector u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,charUnitVector,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def seqCharSum {q N:ℕ} (a:Fin N→ℂ) (χ:DirChar q):ℂ:=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def modularFourierSum (a:Fin N→ℂ) (u:ZMod q):ℂ:=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma prim_inverse {q:ℕ} {χ:DirChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma multiply_sum_units (χ:DirChar q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val ZH
 · intro x hx
   have hu:¬IsUnit x:=by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [Wc _ hu,zero_mul]
 · intro u
   rfl
lemma prim_char_gauss_expansion (a:Fin N→ℂ) {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*seqCharSum a χ=
     ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (prim_inverse hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold seqCharSum
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x:=by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,modularFourierSum]
     rw [QX]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q):=multiply_sum_units _ _
   _ = _:=by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma prim_char_energy_le (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have hφ:(0:ℝ)<q.totient:=by exact_mod_cast Q3.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2):=by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (Qa.mp hχ).2
       have h:=congrArg (λ z:ℂ ↦ ‖z‖^2) (prim_char_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,prim_gauss_norm_sq (prim_inverse hp)] at h
     _≤∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
       Qd (QT _ _) (λ _ _ _ ↦ Qi _)
     _ = ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2:=by
       exact Fintype.sum_bijective (λ χ:DirChar q ↦ χ⁻¹)
         inv_involutive.bijective _ _ (λ _ ↦ rfl)
     _≤_:=char_transf_bound _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def unitFrequency (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma unitFrequency_den (u:(ZMod q)ˣ):(unitFrequency u).den=q:=by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [Qk (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma unitFrequency_bounds (u:(ZMod q)ˣ) :
   0≤ unitFrequency u ∧ unitFrequency u<1:=by
 have hq:(0:ℚ)<q:=by exact_mod_cast NeZero.pos q
 exact ⟨Qw (Qc _) hq.le,(Wj hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def fareyFrequency (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=unitFrequency x.2
lemma fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have an:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
   apply ZH
   apply ZMod.val_injective
   have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
   have h6:= (div_left_inj' hq).mp he
   exact_mod_cast h6
 subst v
 rfl
lemma modularFourierSum_eq_bvExp (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   modularFourierSum (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)):=by
 unfold modularFourierSum
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp unitFrequency
 push_cast
 congr 1
 ring
lemma multiplicative_large_sieve (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (λ χ ↦ χ.IsPrimitive),
       ‖seqCharSum a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp [zero_pow (by decide:2≠0)]
   positivity
 have p0:0<Q:=pos_of_ne_zeroN hQ
 let s:Finset ℚ:=univF.image (fareyFrequency (Q:=Q))
 have hs:∀ r∈ s,0≤ r ∧ r<1 ∧ r.den≤ Q:=by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:=mem_imageF.mp hr
   exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
     rw [fareyFrequency,unitFrequency_den]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
     Qf (λ _ _ ↦ prim_char_energy_le a)
   _ = ∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
     dsimp only [s]
     rw [Zl (fareyFrequency_injective Q).injOn,W4]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [modularFourierSum_eq_bvExp]
     rfl
   _≤_:=rational_additive_large_sieve s p0 hs N a
lemma wted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈ s,0≤ w i) :
   (∑ i∈ s,w i*(f i*g i))^2≤(∑ i∈ s,w i*f i^2)*(∑ i∈ s,w i*g i^2):=by
 apply Z9
 · intro i hi
   exact Qe (hw i hi) (Qi _)
 · intro i hi
   exact Qe (hw i hi) (Qi _)
 · intro i _
   exact le_of_eq (by ring)
def primCharMean (Q:ℕ)
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ):ℝ:=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (λ χ↦ χ.IsPrimitive),f q χ
lemma primCharMean_nonneg (f:(q:Fin Q)→DirChar (q.val+1)→ℝ)
   (hf:∀ q χ,0≤ f q χ):0≤ primCharMean Q f:=by
 apply sum_nonneg
 intro q _
 exact Qe (by positivity) (sum_nonneg (λ χ _ ↦ hf q χ))
lemma primCharMean_cauchy (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   (primCharMean Q (λ q χ↦ f q χ*g q χ))^2≤
     primCharMean Q (λ q χ↦ f q χ^2)*
     primCharMean Q (λ q χ↦ g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,DirChar (q.val+1))→ℝ:=fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DirChar (q.val+1)):0≤ w x:=by
   dsimp [w]
   split <;> positivity
 have b1   (a:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DirChar (q.val+1),w x*a x.1 x.2)=
       primCharMean Q a:=by
   rw [W4]
   unfold primCharMean
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=wted_sum_mul_sq_le univF w (λ x↦ f x.1 x.2) (λ x↦ g x.1 x.2)
   (λ x _ ↦ hw x)
 rw [←b1 (λ q χ↦ f q χ*g q χ),←b1 (λ q χ↦ f q χ^2),
   ←b1 (λ q χ↦ g q χ^2)]
 exact h
lemma bilinear_multiplicative_large_sieve (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (primCharMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
 have h:=primCharMean_cauchy (Q:=Q)
   (λ _ χ↦ ‖seqCharSum a χ‖) (λ _ χ↦ ‖seqCharSum b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
   (primCharMean_nonneg _ (λ _ _ ↦ Qi _))
   ((primCharMean_nonneg _ (λ _ _ ↦ Qi _)).trans (multiplicative_large_sieve Q M a)))
lemma exponential_kernel_offdiagonal_bound {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (a8:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s) :
   (∑ j∈ s.erase i,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
 have h:=exponential_kernel_row_bound s θ hD a8 N hi
 rw [←ZG _ _ hi] at h
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
lemma residue_frequency_separation {a b:ZMod q} (c3:a≠ b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
   intro he
   have h:=congrArg (λ t:ℤ ↦ (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact c3 (sub_eq_zero.mp h)
 have z1:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
   push_cast
   field_simp
 rw [he,abs_div,Qp hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le z1 hq.le
lemma modularFourierSum_one (u:ZMod q) :
   modularFourierSum (q:=q) (λ _:Fin N↦ 1) u=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold modularFourierSum
 rw [←Qm]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma prim_polya_vinogradov {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:=fun u=>‖∑ n∈ rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
   have h:=exponential_kernel_offdiagonal_bound univF θ (by omega:0<q)
     (λ _ _ _ _ c1 m ↦ residue_frequency_separation c1 m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:=by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=prim_char_gauss_expansion (λ _:Fin N↦ 1) hχ
 have a4:‖gaussSum    (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:=by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:=QA _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
       apply Qf
       intro u _
       rw [norm_mul,modularFourierSum_one]
       exact Q1 (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈ univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q)),f x:=by rw [Zl ZH.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x:=
       Qd hu (λ _ _ _ ↦ norm_nonneg _)
     _≤_:=hr
 have pd:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:=by
   have hs:=prim_gauss_norm_sq (prim_inverse hχ)
   rw [←hs,Wu (norm_nonneg _)]
 rw [pd] at a4
 have u8:(sqrtR (q:ℝ))^2=(q:ℝ):=QI (Qc _)
 have d2:0<sqrtR (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):=by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):=by rw [u8]
     _ = _:=by ring
 rw [he] at a4
 exact (mul_le_mul_iff_right₀ d2).mp a4
lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (p3:0≤ w 0) {B:ℝ} (hB:0≤ B) (N:ℕ)
   (hg:∀ n≤ N,‖∑ i∈ rangeF n,g i‖≤ B) :
   ‖∑ i∈ rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have aj (n:ℕ):0≤ w n:=p3.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤ w (n+1)-w n:=Q6.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈ rangeF N,g i)‖+
       ‖∑ i∈ rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈ rangeF (i+1),g j)‖:=QE _ _
   _≤ w (N-1)*B+(∑ i∈ rangeF (N-1),(w (i+1)-w i)*B):=by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,Qh (aj _)]
       exact mulL_le (hg N Qz) (aj _)
     · refine (QA _ _).trans (Qf ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,Qh (hd _)]
       exact mulL_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:=by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:=by nlinarith
lemma log_nat_monotone:Monotone (λ n:ℕ↦ lnR n):=by
 intro n m oe
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact Qu (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast oe)
lemma prim_log_char_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈ rangeF N,(lnR n:ℂ)*χ (n:ZMod q)‖≤
     2*lnR N*(sqrtR q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (Z7 (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):=Qe (Qt _) hH
 have h:=monotone_wted_prefix_bound (λ n↦ χ (n:ZMod q)) (λ n:ℕ↦ lnR n)
   log_nat_monotone (by simp) hB N (λ n _ ↦ by
     rw [←Qm (λ i:ℕ↦ χ (i:ZMod q)) n]
     exact prim_polya_vinogradov hq hχ n)
 exact h.trans (mulR_le
   (mulL_le (log_nat_monotone (sub_leN N 1)) (by norm_num)) hB)
lemma prim_typeI_log_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*
       (2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖:=QA _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q1 (norm_nonneg _) (χ.norm_le_one _)
     · exact (prim_log_char_bound hq hχ _).trans
         (mulR_le
           (mulL_le (log_nat_monotone (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (Qe (Qt _) (by exact_mod_cast (Z7 (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:=by rw [sum_mul]
lemma prim_typeI_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖:=QA _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):=by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q1 (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Qm (λ i:ℕ↦ χ (i:ZMod q)) (X/d+1)]
       exact prim_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:=by rw [sum_mul]
def seqSize (a:Fin N→ℂ):ℝ:=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma seqSize_nonneg (a:Fin N→ℂ):0≤ seqSize a:=Qt _
lemma seqSize_sq (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:=QI (sum_nonneg (λ _ _↦ Qi _))
def seqMask (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ:=
 λ n↦ if p n then a n else 0
lemma seqMask_size_le (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)≤ seqSize a:=by
 apply sqrt_le_sqrt
 apply Qf
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma seqMask_size_partition (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (λ n↦ ¬p n) a)^2=
     seqSize a^2:=by
 rw [seqSize_sq,seqSize_sq,seqSize_sq,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
lemma seqMask_cauchy {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (λ m↦ ¬p m) a)*seqSize (seqMask (λ n↦ ¬r n) b) ≤
     seqSize a*seqSize b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (λ z↦ if z then seqSize (seqMask p a) else seqSize (seqMask (λ m↦ ¬p m) a))
   (λ z↦ if z then seqSize (seqMask r b) else seqSize (seqMask (λ n↦ ¬r n) b))
 simp at h
 rw [seqMask_size_partition,seqMask_size_partition,←mul_pow] at h
 exact (sq_le_sq₀ (Zn (Qe (seqSize_nonneg _) (seqSize_nonneg _))
   (Qe (seqSize_nonneg _) (seqSize_nonneg _))) (Qe (seqSize_nonneg a) (seqSize_nonneg b))).mp h
def sieveBilinearConst (Q M N:ℕ):ℝ:=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma sieveBilinearConst_nonneg (Q M N:ℕ):0≤ sieveBilinearConst Q M N:=by
 unfold sieveBilinearConst
 positivity
lemma bilinear_prim_mean_le (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   primCharMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖) ≤
     sieveBilinearConst Q M N*seqSize a*seqSize b:=by
 have h:=bilinear_multiplicative_large_sieve Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (Z7 (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(sieveBilinearConst Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold sieveBilinearConst
   rw [mul_pow,QI hM,QI hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (primCharMean_nonneg _ (λ _ _↦ norm_nonneg _))
   (Qe         (Qe         (sieveBilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
lemma primCharMean_mono {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,f q χ≤ g q χ):primCharMean Q f≤ primCharMean Q g:=by
 apply Qf
 intro q _
 exact mulL_le (Qf (λ χ _↦ h q χ)) (by positivity)
lemma primCharMean_add (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (λ q χ↦ f q χ+g q χ)=
     primCharMean Q f+primCharMean Q g:=by
 simp only [primCharMean,sum_add_distrib,mul_add]
def triCharSum {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q):ℂ:=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma triCharSum_split {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (H:ℕ) :
   triCharSum a b t χ=
     triCharSum (seqMask (λ m↦ t m≤ H) a) (seqMask (λ n↦ n.val<H) b) t χ+
     seqCharSum (seqMask (λ m↦ ¬t m≤ H) a) χ*
       seqCharSum (seqMask (λ n↦ n.val<H) b) χ+
     triCharSum (seqMask (λ m↦ ¬t m≤ H) a) (seqMask (λ n↦ ¬n.val<H) b) t χ:=by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
lemma triCharSum_single {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (hb:∀ n,b n≠0→n.val=L) :
   triCharSum a b t χ=
     seqCharSum (seqMask (λ m↦ L<t m) a) χ*seqCharSum b χ:=by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,seqMask]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [seqMask,he,ht] ; ring
lemma tri_prim_mean_dyadic (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L≤ n.val ∧ n.val<L+2^k) :
   primCharMean Q (λ _ χ↦ ‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:=by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:DirChar (q.val+1)):=
     triCharSum_single a b t χ (λ n hn↦ by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (bilinear_prim_mean_le Q M N _ _).trans
     (mulR_le
       (mulL_le (seqMask_size_le _ _) (sieveBilinearConst_nonneg _ _ _))
       (seqSize_nonneg _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:=fun m=>t m≤ H
   let r:Fin N→Prop:=fun n=>n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (λ m↦ ¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (λ n↦ ¬r n) b
   have n1:∀ n,b₀ n≠0→L≤ n.val ∧ n.val<L+2^k:=by
     intro n hn
     have c9:b n≠0 ∧ n.val<H:=by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n c9.1).1,c9.2⟩
   have g8:∀ n,b₁ n≠0→H≤ n.val ∧ n.val<H+2^k:=by
     intro n hn
     have c9:b n≠0 ∧ ¬n.val<H:=by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n c9.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have e1:=primCharMean_mono     (Q:=Q)
     (f:=fun _ χ=>‖triCharSum a b t χ‖)
     (g:=fun _ χ=>‖triCharSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triCharSum a₁ b₁ t χ‖) (λ _ χ↦ by
         rw [triCharSum_split a b t χ H]
         exact (Qo _ _).trans (add_le_add_left (Qo _ _) _))
   rw [primCharMean_add,primCharMean_add] at e1
   have h0:=ih L a₀ b₀ n1
   have h1:=ih H a₁ b₁ g8
   have hR:=bilinear_prim_mean_le Q M N a₁ b₀
   have f7:=seqMask_cauchy p r a b
   have q8:seqSize a₁*seqSize b₀≤ seqSize a*seqSize b:=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=sieveBilinearConst_nonneg Q M N
   have hk:0≤(k:ℝ)+1:=by positivity
   have hp:=mulL_le f7 (Qe hk hC)
   have hc:=mulL_le q8 hC
   push_cast
   nlinarith only [e1,h0,h1,hR,hp,hc]
lemma tri_prim_mean_le (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   primCharMean Q (λ _ χ↦ ‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:=by
 apply tri_prim_mean_dyadic Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma sum_divsAntidiagonal_hyperbola (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈ IccF 1 X,∑ m∈ IccF 1 (X/d),F d m:=by
 rw [W5,W5]
 apply Finset.sum_bij (λ x _ ↦ (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,w9⟩:=Zf.mp hx
   obtain ⟨j5,v8⟩:=memIccF.mp hn
   obtain ⟨w9,c8⟩:=mem_divisorsAntidiagonal.mp w9
   dsimp only at j5 v8 w9 c8
   have hd:0 < d:=by
     by_contra hh
     have he:d=0:=by omega
     simp [he] at w9
     omega
   have hm:0 < m:=by
     by_contra hh
     have he:m=0:=by omega
     simp [he] at w9
     omega
   exact Zf.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (λ x:(d:ℕ)×ℕ↦ (x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (Zf.mp hx).2).1
   have c9: d'*m' = n':= (mem_divisorsAntidiagonal.mp (Zf.mp hy).2).1
   subst d'; subst m'
   have m7:n=n':=hn.symm.trans c9
   cases m7; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=Zf.mp hy
   obtain ⟨j6,ud⟩:=memIccF.mp hd
   obtain ⟨aw,dd⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact Zf.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d≤ X:=(le_div_iff_mul_leN j6).mp dd; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def arithCharSum {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DirChar q):ℂ:=
 ∑ n∈ IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma arithCharSum_convolution {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ d∈ IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold arithCharSum
 calc
   _ = ∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _ = _:=by
     rw [sum_divsAntidiagonal_hyperbola X (λ d m↦ (f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f+g) χ=arithCharSum X f χ+arithCharSum X g χ:=by
 simp [arithCharSum,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f-g) χ=arithCharSum X f χ-arithCharSum X g χ:=by
 unfold arithCharSum
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma vaughan_char_identity {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   arithCharSum X mangoldt χ=
     arithCharSum X (arithCutoff U mangoldt) χ+
     arithCharSum X (arithCutoff V moebius*ArithmeticFunction.log) χ-
     arithCharSum X (arithCutoff V moebius*
       arithCutoff U mangoldt*arithZeta) χ+
     arithCharSum X ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ:=by
 have h:=congrArg (λ f↦ arithCharSum X f χ) (vaughan_identity U V)
 simpa only [arithCharSum_add,arithCharSum_sub,vaughanSecondCoeff,mul_assoc] using h
lemma seqSize_le_of_norm_le (a:Fin N→ℂ) {A:ℝ}
   (hA:0≤ A) (ha:∀ n,‖a n‖≤ A):seqSize a≤ sqrtR N*A:=by
 have hh:seqSize a^2≤(N:ℝ)*A^2:=by
   rw [seqSize_sq]
   calc
     _≤∑ _n:Fin N,A^2:=Qf (λ n _↦ pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:=by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):=QI (Qc _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (Qe (Qt _) hA)).mp
 simpa only [mul_pow,hs] using hh
def vaughanFirstSeq (V M:ℕ):Fin M→ℂ:=
 λ m↦ if V < m.val then (moebius m.val:ℂ) else 0
def vaughanSecondSeq (U N:ℕ):Fin N→ℂ:=
 λ n↦ (vaughanSecondCoeff U n.val:ℂ)
lemma vaughanFirstSeq_norm_le (V M:ℕ) (m:Fin M) :
   ‖vaughanFirstSeq V M m‖≤1:=by
 unfold vaughanFirstSeq
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (QU (n:=m.val))
 · simp
lemma vaughanFirstSeq_size_le (V M:ℕ) :
   seqSize (vaughanFirstSeq V M)≤ sqrtR M:=by
 simpa only [mul_one] using seqSize_le_of_norm_le (vaughanFirstSeq V M)
   Qj (vaughanFirstSeq_norm_le V M)
lemma vaughanSecondSeq_norm_le (U N:ℕ) (n:Fin N) :
   ‖vaughanSecondSeq U N n‖≤ lnR N:=by
 rw [vaughanSecondSeq,norm_real,norm_eq_absR,
   Qh (vaughanSecondCoeff_nonneg _ _)]
 exact (vaughanSecondCoeff_le_log _ _).trans (log_nat_monotone n.isLt.le)
lemma vaughanSecondSeq_size_le (U N:ℕ) :
   seqSize (vaughanSecondSeq U N)≤ sqrtR N*lnR N:=by
 apply seqSize_le_of_norm_le _ _ (vaughanSecondSeq_norm_le U N)
 simpa using log_nat_monotone (zero_leN N)
lemma vaughan_typeII_block_mean (Q X U V M N k:ℕ) (hk:N≤2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   primCharMean Q (λ _ χ↦ ‖triCharSum
     (seqMask p (vaughanFirstSeq V M))
     (seqMask r (vaughanSecondSeq U N)) (λ m↦ X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*sqrtR M*(sqrtR N*lnR N):=by
 have h:=tri_prim_mean_le Q M N k hk
   (seqMask p (vaughanFirstSeq V M))
   (seqMask r (vaughanSecondSeq U N)) (λ m↦ X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*sieveBilinearConst Q M N:=
   Qe (by positivity) (sieveBilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact mulL_le
     ((seqMask_size_le _ _).trans (vaughanFirstSeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (vaughanSecondSeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact Qe hC (Qt _)
lemma sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈ IccF 1 N,F n)=∑ n∈ rangeF (N+1),F n:=by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn c9
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤ n ∧ n≤ N):=by simpa using c9
   have he:n=0:=by omega
   simpa [he] using hF
lemma sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤ N) :
   (∑ n∈ rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈ rangeF (K+1),F n:=by
 rw [←sum_filter]
 congr 1
 ext n
 simp
 omega
lemma arithCharSum_convolution_tri {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     triCharSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
       (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ:=by
 rw [arithCharSum_convolution]
 rw [sum_Icc_one_eq_range_of_zero (λ d↦ (f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:triCharSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
     (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ=
     ∑ m∈ rangeF (X+1),∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold triCharSum
   trans ∑ m:Fin (X+1),∑ n∈ rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Qm (λ n:ℕ↦
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Qm (λ m:ℕ↦ ∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [sum_Icc_one_eq_range_of_zero (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←sum_range_filter_prefix (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma vaughan_typeII_exact {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (λ m↦ X/m.val+1) χ:=by
 rw [arithCharSum_convolution_tri]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤ V
 · simp [vaughanFirstSeq,hm,not_lt_of_ge hm]
 · simp [vaughanFirstSeq,hm,lt_of_not_ge hm]
def arithL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑ n∈ IccF 1 X,|f n|
lemma arithCharSum_le_l1 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DirChar q) :
   ‖arithCharSum X f χ‖≤ arithL1 X f:=by
 apply (QA _ _).trans
 apply Qf
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact Q1 (Qg _) (χ.norm_le_one _)
lemma arithL1_cutoff_le (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤ A) (hf:∀ n∈ IccF 1 D,|f n|≤ A) :
   arithL1 X (arithCutoff D f)≤(D:ℝ)*A:=by
 have he:arithL1 X (arithCutoff D f)=
     ∑ n∈(IccF 1 X).filter (λ n↦ n≤ D),|f n|:=by
   simp only [arithL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (λ n↦ n≤ D) ⊆ IccF 1 D:=by
   intro n hn
   obtain ⟨hn,og⟩:=Qa.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,og⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (λ n↦ n≤ D),A:=
     Qf (λ n hn↦ hf n (hs hn))
   _ = (((IccF 1 X).filter (λ n↦ n≤ D)).card:ℝ)*A:=by simp
   _≤(D:ℝ)*A:=by
     apply mulR_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma arithCharSum_log_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*ArithmeticFunction.log) χ‖ ≤
     arithL1 X f*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q):=by
   exact sum_Icc_one_eq_range_of_zero _ (by simp) _
 simp only [he]
 have h:=prim_typeI_log_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCharSum_zeta_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithL1 X f*(sqrtR q*(harmonic q:ℝ)):=by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),χ (n:ZMod q):=by
   trans ∑ n∈ IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have c8:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ZX c8]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=prim_typeI_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(arithCutoff U f*arithCutoff V g) n=0:=by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤ U
 · by_cases h2:p.2≤ V
   · have h:=Xr h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma vaughanShortCoeff_abs_le (U V n:ℕ) :
   |(arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) n|≤ lnR n:=by
 rw [mul_apply]
 calc
   _≤∑ p∈ n.divisorsAntidiagonal,
       |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1*
         arithCutoff U mangoldt p.2|:=Zd _ _
   _≤∑ p∈ n.divisorsAntidiagonal,mangoldt p.2:=by
     apply Qf
     intro p _
     rw [abs_mul]
     have hm: |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1|≤1:=by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (QU (n:=p.1))
       · simp
     have hl: |arithCutoff U mangoldt p.2| ≤
         mangoldt p.2:=by
       rw [arithCutoff_apply]
       split_ifs
       · exact (Qh vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (Qg _) Qj).trans_eq (one_mul _)
   _ = _:=by
     rw [Nat.sum_divisorsAntidiagonal' (λ _ d↦ mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma arithCutoff_eq_of_support (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):arithCutoff D f=f:=by
 ext n
 by_cases hn:n≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma mangoldt_cutoff_l1 (X U:ℕ) :
   arithL1 X (arithCutoff U mangoldt)≤(U:ℝ)*lnR U:=by
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN U)
 · intro n hn
   rw [Qh vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (memIccF.mp hn).2)
lemma moebius_cutoff_l1 (X V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ))≤ V:=by
 have h:=arithL1_cutoff_le X V (moebius:ArithmeticFunction ℝ)
   Qj          (λ   n _↦ by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (QU (n:=n)))
 simpa only [mul_one] using h
lemma vaughanShortCoeff_l1 (X U V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt)≤(V*U:ℕ)*lnR (V*U:ℕ):=by
 let f:=arithCutoff V (moebius:ArithmeticFunction ℝ)*
   arithCutoff U mangoldt
 have he:arithCutoff (V*U) f=f:=
   arithCutoff_eq_of_support _ _ (λ n hn↦ arithCutoff_mul_support V U n _ _ hn)
 change arithL1 X f≤_
 rw [←he]
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN (V*U))
 · intro n hn
   exact (vaughanShortCoeff_abs_le U V n).trans (log_nat_monotone (memIccF.mp hn).2)
lemma prim_vaughan_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     (U:ℝ)*lnR U+
     (V:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*lnR (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (λ m↦ X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (Z7 (by omega:q≠0)).le
 have hK:0≤ sqrtR q*(harmonic q:ℝ):=Qe (Qt _) hH
 have hL:0≤(2:ℝ)*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)):=
   Qe (Qe (by norm_num) (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))) hK
 have h0:= (arithCharSum_le_l1 X (arithCutoff U mangoldt) χ).trans
   (mangoldt_cutoff_l1 X U)
 have h1:= (arithCharSum_log_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ))).trans
     (mulR_le (moebius_cutoff_l1 X V) hL)
 have h2:= (arithCharSum_zeta_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt)).trans
     (mulR_le (vaughanShortCoeff_l1 X U V) hK)
 rw [vaughan_char_identity,vaughan_typeII_exact]
 apply le_trans (Qo _ _)
 apply add_le_add _ Qz
 apply le_trans (QE _ _)
 apply add_le_add _ h2
 exact (Qo _ _).trans (add_le_add h0 h1)
def hyperbolaBlock {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DirChar q):ℂ:=
 ∑ m∈ IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈ rangeF (X/m+1),b n*χ (n:ZMod q))
lemma hyperbolaBlock_eq_triangle {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:DirChar q) :
   hyperbolaBlock X D E a b χ=
     triCharSum (seqMask (λ m:Fin E↦ D≤ m.val) (λ m↦ a m.val))
       (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ:=by
 classical
 have hf:(rangeF E).filter (λ m↦ D≤ m)=IcoF D E:=by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:triCharSum
     (seqMask (λ m:Fin E↦ D≤ m.val) (λ m↦ a m.val))
     (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ=
     ∑ m∈ rangeF E,∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold triCharSum seqMask
   trans ∑ m:Fin E,∑ n∈ rangeF (X/D+1),
     if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Qm                        (λ   n:ℕ↦
           if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Qm (λ m:ℕ↦ ∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hyperbolaBlock
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D≤ m
 · simp only [hm,ite_true]
   rw [←sum_range_filter_prefix (λ n↦ b n*χ (n:ZMod q)) (Wa hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma sum_Ico_one_pow_two {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈ IcoF 1 (2^k),F m)=
     ∑ j∈ rangeF k,∑ m∈ IcoF (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Z3,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma vaughan_hyperbolaBlock_mean (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1≤2^k) :
   primCharMean Q (λ _ χ↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*lnR ((X/D+1:ℕ):ℝ)):=by
 have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
   (λ m↦ D≤ m.val) (λ _↦ True)
 have hr:seqMask (λ _:Fin (X/D+1)↦ True)
     (vaughanSecondSeq U (X/D+1))=vaughanSecondSeq U (X/D+1):=by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(λ (_q:Fin Q) (χ:DirChar (_q.val+1))↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ‖)=
     (λ   (_q:Fin Q) (χ:DirChar (_q.val+1))↦ ‖triCharSum
       (seqMask (λ m:Fin E↦ D≤ m.val) (vaughanFirstSeq V E))
       (vaughanSecondSeq U (X/D+1)) (λ m↦ X/m.val+1) χ‖):=by
   funext q χ
   rw [hyperbolaBlock_eq_triangle X D E hD]
   rfl
 rw [he]
 exact h
lemma hyperbolaBlock_extend {q:ℕ} (X E:ℕ) (hE:X+1≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DirChar q) :
   hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ:=by
 unfold hyperbolaBlock
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm v9
   have hx:X < m:=by
     have h:=mem_IcoF.mp hm
     have hh:¬(1≤ m ∧ m < X+1):=by simpa only [mem_IcoF] using v9
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma arithCharSum_convolution_dyadic {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ j∈ rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:=by
 rw [arithCharSum_convolution]
 have he:(∑ m∈ IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈ IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     hyperbolaBlock X 1 (X+1) (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:=by
   unfold hyperbolaBlock
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [sum_Icc_one_eq_range_of_zero (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
 exact sum_Ico_one_pow_two _ k
lemma vaughan_typeII_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈ rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (moebius m:ℂ) else 0)
       (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ:=by
 rw [arithCharSum_convolution_dyadic X k hk]
 have hf:(λ m↦ (((moebius-
       arithCutoff V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (λ m↦ if V < m then (moebius m:ℂ) else 0):=by
   funext m
   change (((moebius m:ℝ)-
     (if m≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
lemma primCharMean_sum {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (λ q χ↦ ∑ i∈ s,f i q χ)=
     ∑ i∈ s,primCharMean Q (f i):=by
 induction s using Finset.cons_induction with
 | empty => simp [primCharMean]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,primCharMean_add,ih]
lemma vaughan_hyperbolaBlock_zero_left {q:ℕ} (X U V D E:ℕ)
   (hE:E≤ V+1) (χ:DirChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma vaughan_hyperbolaBlock_zero_right {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D≤ U) (χ:DirChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have ok:=(mem_IcoF.mp hm).1
 have tr:=(Wa ok hD).trans hU
 have hz:(∑ n∈ rangeF (X/m+1),(vaughanSecondCoeff U n:ℂ)*χ (n:ZMod q))=0:=by
   apply sum_eq_zero
   intro n hn
   have jr:n≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [vaughanSecondCoeff_zero_of_le jr]
 rw [hz,mul_zero]
lemma vaughan_typeII_active_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       hyperbolaBlock X (2^j) (2^(j+1))
         (λ m↦ if V < m then (moebius m:ℂ) else 0)
         (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ:=by
 rw [vaughan_typeII_dyadic X U V k hk]
 symm
 apply sum_subset (QT _ _)
 intro j hj dl
 have k1:¬(V+1 < 2^(j+1) ∧ U < X/2^j):=by simpa only [mem_filter,hj,true_and] using dl
 by_cases hl:V+1 < 2^(j+1)
 · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
lemma vaughan_typeII_active_mean (Q X U V k:ℕ) (hk:X+1≤2^k) :
   primCharMean Q (λ _ χ↦ ‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖) ≤
     ∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*lnR ((X/2^j+1:ℕ):ℝ)):=by
 have h:=primCharMean_mono (Q:=Q)
   (f:=fun _ χ=>‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (moebius m:ℂ) else 0)
       (λ   n↦ (vaughanSecondCoeff U n:ℂ)) χ‖) (λ   _ χ↦ by
         rw [vaughan_typeII_active_dyadic X U V k hk]
         exact QA _ _)
 rw [primCharMean_sum] at h
 apply h.trans
 apply Qf
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma sqrt_add_le_sqrt_add_sqrt (ha:0≤ a) (hb:0≤ b) :
   sqrtR (a+b)≤ sqrtR a+sqrtR b:=by
 apply (sq_le_sq₀ (Qt _) (Zn (Qt _) (Qt _))).mp
 rw [QI (Zn ha hb)]
 nlinarith [QI ha,QI hb,Qt a,Qt b]
lemma sqrt_bilinear_expansion {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:=by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (Qt _) (by positivity:0≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n:=
     mulR_le (mulR_le h (Qt _)) (Qt _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:=by ring
   _ = _:=by rw [QI hm,QI hn,QI hz]
lemma sqrt_product_le_twice (ha:0≤ a) (hb:0≤ b)
   (hx:0≤ x) (c3:a*b≤4*x) :
   sqrtR a*sqrtR b≤2*sqrtR x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,QI ha,QI hb,QI hx]
 norm_num
 exact c3
lemma sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ} (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0 < t) (hz:0≤ z)
   (au:m*n≤4*x) (db:m*t≤4*x) (cx:n*t≤4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):=by
 have dc:=sqrt_product_le_twice hm hn hx au
 have so:=sqrt_product_le_twice hm ht.le hx db
 have sn:=sqrt_product_le_twice hn ht.le hx cx
 have q8:(m*sqrtR     n+n*sqrtR m)*sqrtR t≤8*x:=by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):=by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:=by rw [QI hm,QI hn]
         _ = _:=by ring
     _≤(2*sqrtR x)*(4*sqrtR x):=
       mul_le_mul dc (by linarith) (by positivity) (by positivity)
     _ = _:=by nlinarith [QI hx]
 have hc:=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr q8
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add au (mulL_le hc (Qt _)))
     (mulL_le dc hz))
lemma vaughan_active_dimensions (X T j:ℕ)
   (m9:T+1 < 2^(j+1)) (m5:T < X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X ∧ (X/2^j+1)*(T+1)≤4*X:=by
 have hD:0 < 2^j:=pow_pos (by omega) _
 have d6:=Nat.div_mul_le_self X (2^j)
 have a9:2^(j+1)=2*2^j:=by rw [pow_succ]; omega
 have ba:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [a9]; nlinarith
 refine ⟨ba,?_,?_⟩
 · rw [a9]
   nlinarith
 · exact (Zk (X/2^j+1) m9.le).trans (by simpa only [XB] using ba)
def vaughanBilinearBound (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma harm_real_nonneg (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (Z7 hn).le
lemma vaughanBilinearBound_nonneg (Q X T:ℕ):0≤ vaughanBilinearBound Q X T:=by
 have hh:=harm_real_nonneg (Q^2)
 unfold vaughanBilinearBound
 positivity
lemma vaughan_active_bilinear_bound (Q X T j:ℕ)
   (m9:T+1 < 2^(j+1)) (m5:T < X/2^j) :
   sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       vaughanBilinearBound Q X T:=by
 obtain ⟨au,db,cx⟩:=vaughan_active_dimensions X T j m9 m5
 apply sqrt_bilinear_hyperbolic_bound (Qc _) (Qc _)
   (Qc _) (by positivity) (Qe (Qi _) (harm_real_nonneg _))
 · exact_mod_cast au
 · exact_mod_cast db
 · exact_mod_cast cx
lemma vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1≤2^k) :
   primCharMean Q (λ _ χ↦ ‖arithCharSum X
     ((moebius-arithCutoff T moebius)*
       vaughanSecondCoeff T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*lnR (X+1:ℕ):=by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*lnR (X+1:ℕ)
 have hK:0≤ K:=Qe
   (Qe         (by positivity) (vaughanBilinearBound_nonneg _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply Qf
   intro j hj
   obtain ⟨hl,hr⟩:= (Qa.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have a5:lnR ((X/2^j+1:ℕ):ℝ)≤ lnR (X+1:ℕ):=
     log_nat_monotone (add_le_add_rightN (div_le_selfN _ _) 1)
   have fy:0≤ lnR ((X/2^j+1:ℕ):ℝ):=
     log_nonnegR (by exact_mod_cast (show 1≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           lnR ((X/2^j+1:ℕ):ℝ):=by ring
     _≤ K:=mul_le_mul (mulL_le hb (by positivity)) a5 fy
       (Qe (by positivity) (vaughanBilinearBound_nonneg _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ)≤ k:=by
     exact_mod_cast (Zz (rangeF k) _).trans_eq (card_range k)
   exact (mulR_le hc hK).trans_eq (by dsimp [K]; ring)
lemma primCharMean_mono_prim {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ≤ g q χ) :
   primCharMean Q f≤ primCharMean Q g:=by
 apply Qf
 intro q _
 apply mulL_le _ (by positivity)
 apply Qf
 intro χ hχ
 exact h q χ (Qa.mp hχ).2
lemma primCharMean_const_le (Q:ℕ) {A:ℝ} (hA:0≤ A) :
   primCharMean Q (λ _ _↦ A)≤(Q:ℝ)^2*A:=by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
     apply Qf
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have d0:Fintype.card (DirChar d)=d.totient:=by
       simpa only [Zy] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have z1:(((univF:Finset (DirChar d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤ d.totient:=by
       exact_mod_cast (Zz (univF:Finset (DirChar d)) _).trans_eq
         (by rw [card_univ,d0])
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
         mulL_le (mulR_le z1 hA) (by positivity)
       _ = (d:ℝ)*A:=by field_simp
       _≤(Q:ℝ)*A:=mulR_le (by exact_mod_cast (show d≤ Q by dsimp [d]; omega)) hA
   _ = _:=by simp; ring
def vaughanShortBound (Q X T:ℕ):ℝ:=
 let K:=sqrtR Q*(1+lnR Q)
 (T:ℝ)*lnR T+(T:ℝ)*(2*lnR (X+1:ℕ)*K)+
   ((T*T:ℕ)*lnR (T*T:ℕ))*K
lemma log_nat_nonneg (n:ℕ):0≤ lnR (n:ℝ):=by simpa using log_nat_monotone (zero_leN n)
lemma vaughanShortBound_nonneg (Q X T:ℕ):0≤ vaughanShortBound Q X T:=by
 have hQ:=log_nat_nonneg Q
 have hT:=log_nat_nonneg T
 have hX:=log_nat_nonneg (X+1)
 have uf:=log_nat_nonneg (T*T)
 unfold vaughanShortBound
 positivity
lemma polya_const_le {q Q:ℕ} (j3:q≤ Q) :
   sqrtR q*(harmonic q:ℝ)≤ sqrtR Q*(1+lnR Q):=by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast j3))
   ((Z0 q).trans (add_le_add Qz (log_nat_monotone j3)))
   (harm_real_nonneg _) (Qt _)
lemma prim_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (j3:q≤ Q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖:=by
 rw [vaughan_typeII_exact]
 apply (prim_vaughan_bound hq hχ X T T).trans
 apply add_le_add_left
 unfold vaughanShortBound
 apply add_le_add
 · apply add_le_add_right
   exact mulL_le (mulL_le (polya_const_le j3)
     (Qe (by norm_num) (log_nat_nonneg _))) (Qc _)
 · exact mulL_le (polya_const_le j3)
     (Qe (Qc _) (log_nat_nonneg _))
lemma finite_vaughan_prim_mean (Q X T k:ℕ) (hk:X+1≤2^k) :
   primCharMean Q (λ q χ↦ if 1 < q.val+1 then
     ‖arithCharSum X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*lnR (X+1:ℕ):=by
 have h:=primCharMean_mono_prim (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖arithCharSum X mangoldt χ‖ else 0)
   (g:=fun _ χ=>vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖) (λ q χ hχ↦ by
     by_cases hq:1 < q.val+1
     · rw [Qv hq]
       exact prim_vaughan_bound_uniform hq (by omega) hχ X T
     · rw [Qk hq]
       exact Zn (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primCharMean_add] at h
 exact h.trans (add_le_add (primCharMean_const_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
lemma prim_ne_one {q:ℕ} (hq:1 < q) {χ:DirChar q}
   (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,ZV] at hc
 omega
lemma primeCharPrefix_nat {q:ℕ} (X:ℕ) (χ:DirChar q) :
   primeCharPrefix (X:ℝ) χ=arithCharSum X mangoldt χ:=by
 have he:IocF 0 X=IccF 1 X:=by ext n; simp; omega
 simp only [primeCharPrefix,arithCharSum,floor_natCast,he,mul_comm]
lemma primErrorMass_eq_mangoldt_sum (X:ℕ) {q:ℕ} (hq:1 < q) :
   primErrorMass (X:ℝ) q=
     ∑ χ∈(univF:Finset (DirChar q)).filter DirichletCharacter.IsPrimitive,
       ‖arithCharSum X mangoldt χ‖:=by
 apply sum_congr rfl
 intro χ hχ
 rw [primeCharError,Qk (prim_ne_one hq (Qa.mp hχ).2),
   sub_zero,primeCharPrefix_nat]
lemma sum_Icc_one_eq_sum_fin {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈ IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
 classical
 apply Finset.sum_bij (λ d hd↦ (⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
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
lemma cond_interval_error_le_vaughan (Q X T k R:ℕ) (hR:1≤ R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈ IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*lnR (X+1:ℕ):=by
 have hf:(IccF 1 Q).filter (λ d↦ R < d)=IocF R Q:=by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈ IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
   rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin]
 rw [he,mul_sum]
 apply le_trans (b:=primCharMean Q (λ q χ↦ if 1 < q.val+1 then
   ‖arithCharSum X mangoldt χ‖ else 0))
 · apply Qf
   intro q _
   by_cases hq:R < q.val+1
   · have f6:1  < q.val+1:=by omega
     simp only [Qv hq,Qv f6]
     rw [←primErrorMass_eq_mangoldt_sum X f6]
     calc
       _≤((q.val+1:ℕ):ℝ)*(primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
         mulR_le (by exact_mod_cast hq.le)
           (Qw (primErrorMass_nonneg _ _) (Qc _))
       _ = _:=by ring
   · simp only [Qk hq,mul_zero]
     apply Qe (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_prim_mean Q X T k hk
lemma vaughanShortBound_mono {Q P:ℕ} (bc:Q≤ P) (X T:ℕ) :
   vaughanShortBound Q X T≤ vaughanShortBound P X T:=by
 have hK:sqrtR Q*(1+lnR Q)≤ sqrtR P*(1+lnR P):=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast bc))
     (add_le_add Qz (log_nat_monotone bc))
     (by have h:=log_nat_nonneg Q; positivity) (Qt _)
 unfold vaughanShortBound
 exact add_le_add (add_le_add Qz
   (mulL_le (mulL_le hK
     (Qe (by norm_num) (log_nat_nonneg _))) (Qc _)))
   (mulL_le hK (Qe (Qc _) (log_nat_nonneg _)))
def condHarmBound (Q:ℕ):ℝ:=1+lnR (Q^2:ℕ)
lemma condHarmBound_pos (Q:ℕ):0 < condHarmBound Q:=by
 unfold condHarmBound
 have h:=log_nat_nonneg (Q^2)
 linarith
lemma cond_harm_le {q Q:ℕ} (j3:q≤ Q) :
   (harmonic (q^2):ℝ)≤ condHarmBound Q:=by
 exact (Z0 _).trans
   (add_le_add Qz (log_nat_monotone (XY j3 2)))
def highCondBlockBound (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*vaughanShortBound Q X T+
   ((k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X)
lemma highCondBlockBound_nonneg (Q X T R k:ℕ) :
   0≤ highCondBlockBound Q X T R k:=by
 have hs:=vaughanShortBound_nonneg Q X T
 have hh:=(condHarmBound_pos Q).le
 have hl:=log_nat_nonneg (X+1)
 unfold highCondBlockBound
 positivity
lemma vaughanBilinearBound_doubling (Q X T D:ℕ) (hD:1≤ D) (hQ:2*D≤ Q) :
   vaughanBilinearBound (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X):=by
 let H:=condHarmBound Q
 have hH:0≤ H:= (condHarmBound_pos Q).le
 have n4:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have qz:2*(D:ℝ)≤ Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
   mulL_le (cond_harm_le hQ) (Qi _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:=by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Xy (Qi _),Wu (Qc _)]
 have d7:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR    X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):=by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X):=
       mulR_le qz (by positivity)
     _ = _:=by ring
 unfold vaughanBilinearBound
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)):=
     add_le_add (add_le_add Qz (mulR_le hs (by positivity)))
       (mulR_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=add_le_add Qz d7
   _ = _:=by
     push_cast
     field_simp
     ring
lemma cond_doubling_error_le (Q X T k D:ℕ) (hD:1≤ D)
   (hQ:2*D≤ Q) (hk:X+1≤2^k) :
   (∑ d∈ IocF D (2*D),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     highCondBlockBound Q X T D k:=by
 have n4:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have h7:((2*D:ℕ):ℝ)≤ Q:=by exact_mod_cast hQ
 have u8:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from Qc _]
 have v0:(((2*D:ℕ):ℝ)^2)*vaughanShortBound     (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T):=by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T:=
       mulL_le (vaughanShortBound_mono hQ X T) (Qi _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T:=
       mulR_le u8 (vaughanShortBound_nonneg _ _ _)
     _ = _:=by push_cast; ring
 have ee:=vaughanBilinearBound_doubling Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(cond_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add v0 (by
     convert mulL_le ee hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ n4).mp
 convert h using 1
 unfold highCondBlockBound
 ring
lemma highCondBlockBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤ R) (qw:R≤ D) :
   highCondBlockBound Q X T D k≤ highCondBlockBound Q X T R k:=by
 have d6:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast qw)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highCondBlockBound
 exact add_le_add Qz (mulL_le
   (add_le_add (add_le_add d6 Qz) Qz) hC)
lemma sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈ IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈ rangeF n,∑ d∈ IocF (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Z3,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma high_cond_error_le (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈ IocF (2^r) (2^(r+n)),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k:=by
 rw [sum_Ioc_dyadic]
 calc
   _≤∑ _j∈ rangeF n,highCondBlockBound (2^(r+n)) X T (2^r) k:=by
     apply Qf
     intro j hj
     have tu:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):=one_le_pow₀ (by omega)
     have a9:2^(r+j+1)=2*2^(r+j):=by rw [pow_succ]; omega
     rw [a9]
     apply (cond_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highCondBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←a9]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:=by simp
lemma endpt_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈ IccF 1 (2^(r+n)),(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have go:1≤2^r:=one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):=by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):=by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have uq:=memIccF.mp h1
   have uo:=memIocF.mp h2
   omega
 have h:=endptErrors_le_prim_wted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,W9 hd]
 exact add_le_add (mulR_le
   (add_le_add Qz (high_cond_error_le X T k r n hk)) (Qi _)) Qz
lemma endpt_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈ IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 apply le_trans ?_ (endpt_errors_finite_vaughan_reduction X T k r n hk)
 apply Qd
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact W2 _
lemma endptError_le_floor (x:ℝ) (q:ℕ) :
   (endptError x q:ℝ)≤(endptError (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by positivity
 change (endptError x q:ℝ) ≤
   ((⟨(endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply QR.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a1
 · apply QR.mp
   calc
     _ ≤ |residuePrefix mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=ZL _ _ _
     _≤_:=by
       apply add_le_add (endptClassError_le ⌊x⌋₊ (mem_rangeF.mp hc) a1)
       rw [←X6,abs_div,Qh (show (0:ℝ)≤ q.totient from Qc _),abs_sub_comm]
 · exact bot_le
lemma sum_endptError_le_floor (x:ℝ) (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (Qf (λ q _ ↦ endptError_le_floor x q)).trans
 rw [sum_add_distrib]
 apply add_le_add Qz
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:=mulL_le (sum_phi_recip_le Q) (Qg _)
lemma sum_endptError_le_floor_add_harm (hx:0≤ x) (Q:ℕ) :
   (∑ q∈ IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (sum_endptError_le_floor x Q).trans
 apply add_le_add Qz
 have h1:=Q6.mpr (Q4 hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:=by
   rw [Qh h1]
   have h:=Qx x
   linarith
 simpa only [one_mul] using mulR_le h2 (Qi (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop:=
 ∀ A B:ℝ,0 < A → 0 < B → ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x → ∀ d:ℕ,0 < d → (d:ℝ)≤(lnR x)^B →
     ∀ χ:DirChar d,χ.IsPrimitive →
       ‖primeCharError x χ‖≤ M*x*(lnR x)^(-A)
lemma primErrorMass_div_le (hM:0≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DirChar d,χ.IsPrimitive → ‖primeCharError x χ‖≤ M) :
   primErrorMass x d/(d.totient:ℝ)≤ M:=by
 classical
 let:NeZero d:= ⟨by omega⟩
 have n7:0 < (d.totient:ℝ):=by exact_mod_cast Q3.mpr hd
 have d0:Fintype.card (DirChar d) = d.totient:=by
   simpa only [Zy] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ n7).mpr
 calc
   _≤∑ _χ∈(univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive,M:=by
     exact Qf (λ χ hχ ↦ h χ (Qa.mp hχ).2)
   _≤∑ _χ:DirChar d,M:=
     Qd (QT _ _) (λ _ _ _ ↦ hM)
   _ = _:=by simp [d0,mul_comm]
lemma small_cond_mass_le (hM:0≤ M) (R:ℕ)
   (h:∀ d:ℕ,0 < d → d≤ R → ∀ χ:DirChar d,
     χ.IsPrimitive → ‖primeCharError x χ‖≤ M) :
   (∑ d∈ IccF 1 R,primErrorMass x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
   _≤∑ _d∈ IccF 1 R,M:=by
     apply Qf
     intro d hd
     obtain ⟨s2,ea⟩:=memIccF.mp hd
     exact primErrorMass_div_le hM (by omega) (h d (by omega) ea)
   _ = _:=by simp
def dyadicExponent (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma dyadicExponent_mono:Monotone dyadicExponent:=by
 intro x y e5
 exact add_le_add_rightN (Wn (QD e5)) 1
lemma dyadicUpper_bounds (hx:1≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ)≤2*x:=by
 have hf:=Nat.floor_pos.mpr hx
 have d3:=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have u4:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (Qx x).trans_le
   exact_mod_cast d3
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh:=
     (by exact_mod_cast u4:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (Q4 (by linarith))
   push_cast at hh
   nlinarith
lemma log_add_one_le_twice (hX:2≤ X) :
   lnR (X+1:ℕ)≤2*lnR (X:ℝ):=by
 have hx:(2:ℝ)≤ X:=by exact_mod_cast hX
 calc
   _≤ lnR ((X:ℝ)^2):=Qu (by positivity) (by push_cast; nlinarith)
   _ = _:=by rw [log_powR]; ring
lemma vaughanBinaryExponent_bounds (hX:2≤ X) (hL:1≤ lnR (X:ℝ)) :
   X+1≤2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ)≤6*lnR (X:ℝ):=by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤ X+1))).1.le
 · rw [dyadicExponent,floor_natCast]
   push_cast
   have hn:=Real.natLog_le_logb (X+1) 2
   have ts:(1:ℝ)/2≤ lnR 2:=by linarith [Real.log_two_gt_d9]
   have hd:lnR (X+1:ℕ)/lnR 2≤4*lnR (X:ℝ):=by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:=log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith
lemma vaughanShortBound_power_le {Q X T:ℕ} (hX:2≤ X)
   (hL:1≤ lnR (X:ℝ)) (n3:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   vaughanShortBound Q X T≤32*(X:ℝ)^(3/8:ℝ)*(lnR (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have e3:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one e3
 have b9:0≤ L:=by dsimp [L,x]; linarith
 have r7:(T:ℝ)≤ x:=hT.trans (by
   simpa only [rpow_one] using Qb e3
     (by norm_num:(1/16:ℝ)≤1))
 have mz:lnR (T:ℝ)≤ L:=log_nat_monotone (by change (T:ℝ)≤(X:ℝ) at r7; exact_mod_cast r7)
 have tj:lnR (Q:ℝ)≤ L:=log_nat_monotone n3
 have sg:lnR (X+1:ℕ)≤2*L:=log_add_one_le_twice hX
 have cq:sqrtR Q≤2*x^(1/4:ℝ):=by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Xy (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←XH hx.le]
   norm_num
 have hK:sqrtR Q*(1+lnR Q)≤4*x^(1/4:ℝ)*L:=by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):=mul_le_mul cq (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _ = _:=by ring
 have te:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
   calc
     _ = (T:ℝ)^2:=by push_cast; ring
     _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (Qc T) hT 2
     _ = _:=by rw [←rpow_natCast,←XH hx.le]; norm_num
 have si:lnR (T*T:ℕ)≤2*L:=by
   calc
     _ = 2*lnR (T:ℝ):=by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:=by linarith
 have pm:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
   Qb e3 (by norm_num)
 have ub:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
   Qb e3 (by norm_num)
 have h1:(T:ℝ)*lnR T≤ x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(3/8:ℝ)*L:=mul_le_mul (hT.trans pm) mz (log_nat_nonneg _) (by positivity)
     _≤_:=mulL_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR Q*(1+lnR Q))) ≤
     16*x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:=by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Qq hx]; ring
     _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*lnR (T*T:ℕ))*(sqrtR Q*(1+lnR Q)) ≤
     8*x^(3/8:ℝ)*L^2:=by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
     _ = _:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Qq hx]; ring
 unfold vaughanShortBound
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [Qe (Qn hx.le (3/8:ℝ)) (Qi L)]
lemma condHarmBound_le (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)) :
   condHarmBound Q≤3*lnR (X:ℝ):=by
 unfold condHarmBound
 rw [XC,log_powR]
 have h:=log_nat_monotone hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma sqrt_condHarmBound_le (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)) :
   sqrtR (condHarmBound Q)≤2*lnR (X:ℝ):=by
 apply (sqrt_le_sqrt (condHarmBound_le hQ hL)).trans
 apply (ZQ (by linarith)).mpr
 nlinarith
lemma rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:=by rw [mul_assoc,←Qq hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b:=
     mulL_le h (by positivity)
   _ = _:=by rw [mul_right_comm,←Qq hx,sub_add_cancel,rpow_one]
lemma rpow_absorption_of_exponents {x L a b a' b' c:ℝ} (hx:1≤ x) (hL:1≤ L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b') :
   x^(1-b')*L^c≤ x*L^(c-a'):=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((Qb hL ha).trans
     (h.trans (Qb hx hb)))
lemma eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop,(lnR x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,Qh (Qn (log_nonnegR hx) _),
   Qh (Qn (by linarith:0≤ x) _),one_mul] using h
lemma highCondBlockBound_log_le {Q X T R k:ℕ} {A:ℝ} (hA:0 < A) (hX:2≤ X) (hL:1≤ lnR (X:ℝ)) (n3:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (hR:(lnR (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*lnR (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (r0:(X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ))
   (b5:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   highCondBlockBound Q X T R k ≤
     8000*(X:ℝ)*(lnR (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have e3:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one e3
 have b3:1≤ L:=hL
 have b9:0 < L:=lt_of_lt_of_le zero_lt_one b3
 have k1:L^(-A-10)≤1:=by
   simpa only [Wl] using Qb b3
     (show -A-10≤0 by linarith)
 have er:(Q:ℝ)≤4*x^(1/2:ℝ):=by
   apply hQ.trans
   exact (mulL_le k1 (by positivity)).trans_eq (mul_one _)
 have jo:=vaughanShortBound_nonneg Q X T
 have kv:= (condHarmBound_pos Q).le
 have v0:=vaughanShortBound_power_le hX hL n3 er hT
 have u9:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
   convert rpow_absorption_of_exponents (c:=2) e3 b3 b5
     (show A+5≤ A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have fg:2*(Q:ℝ)*vaughanShortBound Q X T≤256*x*L^(-A-3):=by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):=by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,Qq hx]; ring
     _≤_:=by nlinarith [u9]
 have f0:(k:ℝ)*((k:ℝ)+1)*lnR    (X+1:ℕ)≤84*L^3:=by
   calc
     _≤(6*L)*(7*L)*(2*L):=by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _ = _:=by ring
 have go:0 < (R:ℝ):= (Qs b9 _).trans_le hR
 have eg:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
   calc
     _≤4*x/L^(A+10):=divLeft_le (by positivity)
       (Qs b9 _) hR
     _ = 4*x*L^(-A-10):=by rw [show -A-10=-(A+10) by ring,Q9 b9.le,div_eq_mul_inv]
     _≤_:=mulL_le
       (Qb b3 (by linarith)) (by positivity)
 have gm:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
   convert rpow_absorption_of_exponents (c:=1) e3 b3 b5
     (show A+7≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have qd:16*sqrtR  (condHarmBound Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):=by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):=by
       apply div_le_div₀ (by positivity) ?_ (Qs hx _) r0
       gcongr
       exact sqrt_condHarmBound_le n3 hL
     _ = 32*(x^(31/32:ℝ)*L):=by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:=by nlinarith [gm]
 have qc:4*(Q:ℝ)*condHarmBound  Q*sqrtR X≤48*x*L^(-A-6):=by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
       rw [sqrt_eq_rpow]
       gcongr
       exact condHarmBound_le n3 hL
     _ = 48*x*L^(-A-9):=by
       rw [show -A-9=(-A-10)+1 by ring,Qq b9,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [←Qq hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
         _ = _:=by rw [hh]
     _≤_:=mulL_le
       (Qb b3 (by linarith)) (by positivity)
 have z7:=add_le_add (add_le_add eg qd) qc
 have n0:((k:ℝ)*((k:ℝ)+1)*lnR     (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X)≤7056*x*L^(-A-3):=by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):=by
       apply mul_le_mul f0 (by linarith [z7]) (by positivity) (by positivity)
     _ = _:=by
       rw [show -A-3=(-A-6)+3 by ring,Qq b9]
       norm_num
       ring
 unfold highCondBlockBound
 change _≤8000*x*L^(-A-3)
 nlinarith [mul_pos hx (Qs b9 (-A-3))]
open Filter Topology
lemma exists_vaughan_log_parameters (hA:0 < A) {X:ℕ}
   (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (b5:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤ X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10) ∧
     (lnR (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(lnR (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*lnR (X:ℝ) ∧
     (k:ℝ)≤6*lnR (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=dyadicExponent (X+1:ℕ)
 let r:ℕ:=dyadicExponent (L^B)
 let m:ℕ:=dyadicExponent y
 have sh:(16:ℝ)≤ x:=by dsimp [x]; exact_mod_cast hX
 have e3:1≤ x:=by linarith
 have hx:0 < x:=by linarith
 have b3:1≤ L:=by dsimp [L,x]; linarith
 have b9:0 < L:=by linarith
 have hB:0 < B:=by dsimp [B]; linarith
 have ex:1≤ L^B:=QB b3 hB.le
 have k1:L^(-B)≤1:=by simpa only [Wl] using Qb b3 (neg_nonpos.mpr hB.le)
 have rm:L^B*L^B≤ x^(1/2:ℝ):=by
   calc
     _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=mul_le_mul b5 b5 (by positivity) (by positivity)
     _ = x^(1/16:ℝ):=by rw [←Qq hx]; norm_num
     _≤_:=Qb e3 (by norm_num)
 have pl:-B = -A-10:=by dsimp [B]; ring
 have cf:y = 2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10):=by simp only [y,pl,L,x]
 have x9:L^B≤ y:=by
   have he:L^B*L^(-B)=1:=by rw [←Qq b9]; simp
   calc
     _ = (L^B*L^B)*L^(-B):=by rw [mul_assoc,he,mul_one]
     _≤ x^(1/2:ℝ)*L^(-B):=mulR_le rm (by positivity)
     _≤ y:=by dsimp [y]; nlinarith [Qe (Qn hx.le (1/2:ℝ)) (Qn b9.le (-B))]
 have ia:1≤ y:=ex.trans x9
 have nj:r≤ m:=dyadicExponent_mono x9
 have p7:=dyadicUpper_bounds ex
 have k3:=dyadicUpper_bounds ia
 have fm:4*x^(1/2:ℝ)≤ x:=by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤ x/4:=by
     apply (ZQ (by positivity)).mpr
     nlinarith
   linarith
 have jl:2*y≤ x:=by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):=by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulL_le k1 (by positivity)).trans_eq (mul_one _)
     _≤_:=fm
 have dd:2^m≤ X:=by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=k3.2.trans jl
   exact_mod_cast hh
 have jk:y≤(X+1:ℕ):=by
   push_cast
   linarith
 have oj:m≤ k:=dyadicExponent_mono jk
 have k4:=vaughanBinaryExponent_bounds (show 2≤ X by omega) (show 1≤ lnR (X:ℝ) by linarith)
 have y8:r+(m-r)=m:=QQ nj
 refine ⟨T,k,r,m-r,k4.1,?_,?_,?_,?_,?_,?_,k4.2,?_,?_⟩
 · rw [y8,←cf]
   exact k3.1.le
 · simpa only [y8] using dd
 · rw [y8]
   calc
     _≤2*y:=k3.2
     _ = _:=by rw [cf]; ring
 · exact p7.1.le
 · exact p7.2
 · exact (by exact_mod_cast (sub_leN m r).trans oj:((m-r:ℕ):ℝ)≤ k).trans k4.2
 · exact Q4 (Qn hx.le _)
 · have ht:= (Qx (x^(1/16:ℝ))).le
   have hh:=sqrt_le_sqrt ht
   rw [sqrt_eq_rpow,←XH hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma endpt_errors_nat_log_bound (hA:0 < A) (hM:0≤ M)
   {X Q:ℕ} (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (b5:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (a7:∀     d:ℕ,0 < d → (d:ℝ)≤(lnR (X:ℝ))^(A+11) →
     ∀ χ:DirChar d,χ.IsPrimitive →
       ‖primeCharError (X:ℝ) χ‖≤ M*(X:ℝ)*(lnR (X:ℝ))^(-2*A-14)) :
   (∑ q∈ IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(lnR (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,ec,et,hP,ko,eo,hn,or,hT,r0⟩:=
   exists_vaughan_log_parameters hA hX hL b5
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have e3:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:=lt_of_lt_of_le zero_lt_one e3
 have b3:1≤ L:=by dsimp [L,x]; linarith
 have b9:=lt_of_lt_of_le zero_lt_one b3
 have bc:Q≤ P:=by
   exact_mod_cast hQ.trans ec
 have hH:=harm_le_twice_log et b3
 have bf:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [harm_real_nonneg P]
 have bk:(∑ d∈ IccF 1 R,primErrorMass x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):=by
   apply small_cond_mass_le (by positivity)
   intro d hd ea χ hχ
   apply a7 d hd ?_ χ hχ
   calc
     (d:ℝ)≤ R:=by exact_mod_cast ea
     _≤2*L^(A+10):=eo
     _≤ L*L^(A+10):=mulR_le hL (by positivity)
     _ = _:=by rw [show A+11=1+(A+10) by ring,Qq b9 1 (A+10),rpow_one]
 have r2:(∑          d∈ IccF 1 R,primErrorMass x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
   calc
     _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
       apply mul_le_mul (bk.trans (mulR_le eo (by positivity))) bf
         (Qi _) (by positivity)
     _ = 8*M*x*L^(-A-2):=by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         Qq b9,Qq b9,Real.rpow_two]
       ring
     _≤_:=mulL_le
       (Qb b3 (by linarith)) (by positivity)
 have e8:=highCondBlockBound_log_le hA (show 2≤ X by omega) b3 et
   hP ko or hT r0 b5
 have t7:((n:ℝ)*highCondBlockBound         P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):=by
   calc
     _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
       apply mul_le_mul (mul_le_mul hn e8 (highCondBlockBound_nonneg _ _ _ _ _) (by positivity))
         bf (Qi _) (by positivity)
     _ = _:=by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,Qq b9,Qq b9,
         rpow_one,Real.rpow_two]
       ring
 have sb:(Nat.log 2 X:ℝ)≤6*L:=by
   have o5:Nat.log 2 X≤ dyadicExponent (X+1:ℕ):=by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (Wn (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast o5:(Nat.log 2 X:ℝ)≤(dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2≤ X by omega) b3).2
 have sa:=log_nat_monotone et
 have gg:(P:ℝ)*(Nat.log    2 X:ℝ)*lnR P≤24*x*L^(-A):=by
   calc
     _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):=by
       rw [show -A-8=(-A-10)+1+1 by ring,Qq b9,Qq b9,rpow_one]
       ring
     _≤_:=by
       have nd:x^(1/2:ℝ)≤ x:=by
         simpa only [rpow_one] using (Qb e3
           (by norm_num:(1/2:ℝ)≤1))
       apply mul_le_mul (mulL_le nd (by norm_num:(0:ℝ)≤24))
         (Qb b3 (by linarith)) (by positivity) (by positivity)
 have br:=endpt_errors_finite_vaughan_reduction_of_le X T k r n Q hk bc
 apply br.trans
 rw [add_mul]
 nlinarith [r2,t7,gg]
lemma endpt_errors_real_log_bound (hA:0 < A) (hM:0≤ M)
   (hx:0≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2≤ lnR (⌊x⌋₊:ℝ))
   (b5:(lnR (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
   (a7:∀     d:ℕ,0 < d → (d:ℝ)≤(lnR (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DirChar d,χ.IsPrimitive →
       ‖primeCharError (⌊x⌋₊:ℝ) χ‖≤ M*(⌊x⌋₊:ℝ)*(lnR (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊
 let L:ℝ:=lnR (X:ℝ)
 have ss:(16:ℝ)≤ X:=by
   exact_mod_cast hX
 have qn:(1:ℝ)≤ X:=by linarith
 have d8:(0:ℝ) < X:=by linarith
 have e2:=Q4 hx
 have gj:=Qx x
 have b3:1≤ L:=by dsimp [L,X]; linarith
 have b9:0 < L:=by linarith
 have w0:=Qu d8 e2
 have om:=b9.trans_le w0
 have oo:lnR x≤2*L:=
   calc
     _≤ lnR (X+1:ℕ):=Qu (d8.trans_le e2) (by push_cast; linarith)
     _≤_:=log_add_one_le_twice (by omega)
 have j0:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _≤ sqrtR (4*(X:ℝ)):=sqrt_le_sqrt (by linarith)
     _ = _:=by rw [Xy (by norm_num:(0:ℝ)≤4)]; norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
   calc
     _≤ x^(1/2:ℝ)*(lnR x)^(-(A+10)):=Q4 (by positivity)
     _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=mul_le_mul j0
       (QP b9 w0 (by linarith)) (by positivity) (by positivity)
     _ = _:=by congr 1; congr 1; ring
 have k1:L^(-A-10)≤1:=by
   simpa only [Wl] using Qb b3
     (show -A-10≤0 by linarith)
 have n3:Q≤  X:=by
   have t1:2*(X:ℝ)^(1/2:ℝ)≤ X:=by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ)≤(X:ℝ)/2:=by
       apply (ZQ (by positivity)).mpr
       nlinarith
     linarith
   have pb:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
     simpa only [mul_one] using mulL_le k1
       (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
   have hh:=hQ.trans (pb.trans t1)
   exact_mod_cast hh
 have jt:=endpt_errors_nat_log_bound hA hM hX hL b5 hQ a7
 have hH:=harm_le_twice_log n3 b3
 have t9:L^2≤(X:ℝ)*L^(-A):=by
   convert rpow_absorption_of_exponents (c:=2) qn b3 b5
     (show A+2≤ A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1 <;> norm_num
 have p4:(∑ q∈ IccF 1 Q,(endptError x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):=by
   have hh:=sum_endptError_le_floor_add_harm hx Q
   have bf:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [harm_real_nonneg Q]
   nlinarith [jt,hh,t9,bf]
 have iu:L^(-A)≤(2:ℝ)^A*(lnR        x)^(-A):=by
   calc
     _≤(lnR x/2)^(-A):=QP (by linarith)
       (by linarith) (by linarith)
     _ = _:=by
       rw [Real.div_rpow (by linarith:0≤ lnR x) (by norm_num:(0:ℝ)≤2),
         Q9 (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
       ring
 apply p4.trans
 calc
   _≤(8*M+192028)*x*((2:ℝ)^A*(lnR x)^(-A)):=by gcongr
   _ = _:=by ring
lemma bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:=by
 intro A hA
 obtain ⟨M,hM,x₀,ib,qr⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (λ x:ℝ ↦ (⌊x⌋₊:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL jm hp
   apply endpt_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd pu χ hχ
   convert qr (⌊x⌋₊:ℝ) jm d hd pu χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def poleRemovedL (χ:DirChar q):ℂ → ℂ:=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def primeLogDerivativeRegular (χ:DirChar q) (s:ℂ):ℂ:=
 -deriv (poleRemovedL χ) s/poleRemovedL χ s
lemma poleRemovedL_diff (χ:DirChar q):Differentiable ℂ (poleRemovedL χ):=by
 unfold poleRemovedL
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma poleRemovedL_ne_zero (χ:DirChar q) {s:ℂ} (hs:1≤ s.re) :
   poleRemovedL χ s≠0:=by
 unfold poleRemovedL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | b8
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,QC b8]
     refine mul_ne_zero (Xg.mpr b8) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr b8) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma primeLogDerivativeRegular_analytAt (χ:DirChar q) {s:ℂ} (hs:poleRemovedL χ s≠0) :
   AnalyticAt ℂ (primeLogDerivativeRegular χ) s:=by
 have h:= (poleRemovedL_diff χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma primeLogDerivativeRegular_eq (χ:DirChar q) {s:ℂ} (hs:1 < s.re) :
   primeLogDerivativeRegular χ s =
     LSeries (λ n:ℕ ↦ χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ = 1 then 1/(s-1) else 0):=by
 have b8:s≠1:=by intro h; simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (λ n:ℕ ↦ χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (λ n:ℕ ↦ χ (n:ZMod q))) s /
     LSeries (λ n:ℕ ↦ χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ = 1
 · subst χ
   have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DirChar q) (.inr b8) hs.le
   simp [primeLogDerivativeRegular,poleRemovedL]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q b8,
     LFunctionTrivChar₁,QC b8]
   field_simp
   ring
 · simp [primeLogDerivativeRegular,poleRemovedL,hχ]
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (a6:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (λ t ↦ A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re < -1:=by simp [neg_re,add_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,Qh (Qe hD (norm_nonneg _))]
 exact mulR_le (a6 t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0≤ D)
   (_hA:Measurable A) (a6:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖≤ D*u^(-s.re)/s.re:=by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,Q0 (hu.trans ht)]
     simp [neg_re,add_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:=by ring
     rw [he]
     exact mulR_le (a6 t ht) (Qn (hu.trans ht).le _)
   _ = _:=by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:=Set.inter_eq_left.mpr (λ t ht ↦ hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (a6:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:=by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤ D:=by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using a6 t ht
   · simpa [B,ht] using hD
 have jx:LocallyIntegrableOn B (Ioi 0):=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (λ t ↦ (hb t).trans (XM D)))).locallyIntegrableOn _
 have jn:B =O[atTop] (λ t:ℝ ↦ t^(-(0:ℝ))):=by
   refine isBigO_iff.mpr ⟨D,XU ?_⟩
   intro t
   simpa using hb t
 have kk:B =O[𝓝[>] 0] (λ t:ℝ ↦ t^(-(-s.re-1))):=by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow jx jn
   (by simpa using hs:(-s).re < 0) kk (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = λ z ↦ mellin B (-z):=funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n,f (q+n) = f n) (hz:∑ n∈ range q,f n = 0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈ range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _≤∑ n∈ range N,‖f n‖:=QA _ _
       _≤∑ _n∈ range N,(1:ℝ):=Qf (λ n _ ↦ hb n)
       _ = N:=by simp
       _≤ q:=by exact_mod_cast hN.le
   · have he:=QQ (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {χ:DirChar q} (hχ:χ≠1):∑ n∈ range q,χ (n:ZMod q) = 0:=by
 rw [←Qm]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   calc
     _ = ∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:=hz
lemma char_sum_Icc_norm_le {χ:DirChar q} (hχ:χ≠1) (N:ℕ):‖∑ n∈ Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=periodic_sum_norm_le (NeZero.pos q)
   (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (λ n ↦ χ.norm_le_one _) (N+1)
 have he:∑ n∈ range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=QE _ _
   _≤ q+1:=add_le_add hr (χ.norm_le_one _)
def seriesDiscr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑ n∈ Icc 1 ⌊t⌋₊,f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (seriesDiscr f c):=by
 exact ((measurable_of_countable (λ N:ℕ ↦ ∑ n∈ Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*discrTail (seriesDiscr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesDiscr f c t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regularSeries f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,‖f n‖≤1) (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesDiscr f c t‖≤ D) {s:ℂ} (hs:1 < s.re) :
   regularSeries f c s = LSeries f s-c/(s-1):=by
 have hO:(λ n ↦ ∑ k∈ Icc 1 n,‖f k‖) =O[atTop] (λ n ↦ (n:ℝ)^(1:ℝ)):=by
   refine isBigO_iff.mpr ⟨1,.of_forall (λ n ↦ ?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [Qh (sum_nonneg (λ _ _ ↦ norm_nonneg _))]
   calc
     _≤∑ _k∈ Icc 1 n,(1:ℝ):=Qf (λ n _ ↦ hf n)
     _ ≤ |(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f Qj hs hO]
 have dn:=discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     seriesDiscr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
   have m2:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
   have al:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
     nth_rw 1 [←Xe (t:ℂ)]
     rw [←Xf _ _ m2]
     congr 1
     ring
   dsimp [seriesDiscr]
   rw [sub_mul,mul_assoc c,al]
   ring
 have i0:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s) = 1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = -(s-1):=by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add dn (hi.const_mul c),integral_const_mul,hv]
 dsimp [regularSeries,discrTail]
 field_simp [i0]
 ring
lemma sum_Icc_zero_eq {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k∈ Icc 0 N,f k = ∑ k∈ Icc 1 N,f k:=by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma wted_sum_abel {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈ Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have g3:(1:ℝ)≤ N:=by exact_mod_cast hN
 have i0:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (λ t:ℝ ↦ (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr i0)
 have gi:ContinuousOn (λ t:ℝ ↦ (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (λ t:ℝ ↦ (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
   gi.integrableOn_Icc.congr_fun (λ t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (λ t ht ↦ (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:=by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (λ t:ℝ ↦ (t:ℂ)^(-s)) t*∑ k∈ Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
   rw [intervalIntegral.integral_of_le g3,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp at ha
 rw [hint] at ha
 simp [sum_Icc_zero_eq hf] at ha
 conv_lhs => rw [←he,ZJ (by simp)]
 simp
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma cpow_sub_eq_mul_intervalInt {N:ℝ} (hN:1≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s = 1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp
   have he:-s+1 = 1-s:=by ring
   rw [he]
   field_simp
lemma regularSeries_cutoff {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0≤ D) (hb:∀ t,1 < t → ‖seriesDiscr f c t‖≤ D)
   {N:ℕ} (hN:1≤ N) {s:ℂ} (hs:0 < s.re) :
   regularSeries f c s = (∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
     seriesDiscr f c N*(N:ℂ)^(-s) +
     s*discrTail (seriesDiscr f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have g3:(1:ℝ)≤ N:=by exact_mod_cast hN
 have c8:(N:ℂ)≠0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:=discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 have d7:=intervalIntegral.integral_Ioi_sub_Ioi hi g3
 have hp:∀ t∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):=by
   intro t ht
   have m2:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Xe (t:ℂ)]
   rw [←Xf _ _ m2]
   congr 1
   ring
 have q2:IntervalIntegrable (λ t:ℝ ↦ (t:ℂ)^(-s)) volume 1 N:=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le g3]; simp))
 have dn:IntervalIntegrable (λ t:ℝ ↦ seriesDiscr f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le g3).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,seriesDiscr f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add dn (q2.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le g3] at ht
   dsimp [seriesDiscr]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have c3:=wted_sum_abel hf hN hs
 rw [hint,←d7] at c3
 have a9:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):=by
   nth_rw 1 [←Xe (N:ℂ)]
   rw [←Xf _ _ c8]
   congr 1
 have hc:=cpow_sub_eq_mul_intervalInt g3 s
 simp at hc
 dsimp [regularSeries,discrTail]
 rw [c3]
 simp [seriesDiscr,floor_natCast]
 rw [sub_mul,mul_assoc c,a9,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤ N) :
   ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have fl:Summable (λ n:ℕ ↦ (n:ℝ)^(-1-ε)):=
   X9.mpr (by linarith)
 calc
   _≤∑ n∈ Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=QA _ _
   _≤∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
     apply Qf
     intro n hn
     have j5:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
     have of:(n:ℝ)≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
     have c8:=zero_lt_one.trans_le j5
     rw [norm_mul]
     have ju:(n:ℂ) = ((n:ℝ):ℂ):=by simp
     rw [ju,Q0 c8,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):=by simpa using mulR_le (hf n) (Qn c8.le (-s.re))
       _≤(n:ℝ)^(-1+ε):=Qb j5 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←Qq c8]; congr 1; ring
       _≤_:=mulL_le (QG c8.le of (by positivity))
         (Qn c8.le _)
   _ = (∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
   _≤_:=mulR_le (fl.sum_le_tsum _ (λ n _ ↦ Qn n.cast_nonneg _))
     (Qn N.cast_nonneg _)
lemma norm_intervalInt_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1≤ N)
   {s:ℂ} (hs:1-ε≤ s.re) :
   ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤ N^ε/ε:=by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (λ t ht ↦ ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [Q0 (zero_lt_one.trans ht.1),neg_re]
     exact Qb ht.1.le (by linarith)
   _ = (N^ε-1)/ε:=by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:=by ring
     simp [he]
   _≤_:=divRight_le (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ} (w7:f 0 = 0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤ D)
   (hb:∀ t,1≤ t → ‖seriesDiscr f c t‖≤ D)
   (hε:0 < ε) (b7:ε≤1/2) {N:ℕ} (hN:1≤ N) {s:ℂ}
   (hs:1-ε≤ s.re) (ug:D*(1+‖s‖)≤ N) :
   ‖regularSeries f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have g3:(1:ℝ)≤ N:=by exact_mod_cast hN
 have s5:=zero_lt_one.trans_le g3
 have i0:0 < s.re:=by linarith
 have g0:1/2≤ s.re:=by linarith
 have d7:=discrTail_norm_le s5 hD (measurable_seriesDiscr f c)
   (λ t ht ↦ hb t (g3.trans ht.le)) i0
 have x3:‖seriesDiscr f c N*(N:ℂ)^(-s)‖≤ D*(N:ℝ)^(-s.re):=by
   rw [norm_mul,←ofReal_natCast N,Q0 s5,neg_re]
   exact mulR_le (hb _ g3) (Qn s5.le _)
 have a7:‖seriesDiscr     f c N*(N:ℂ)^(-s)‖ +
     ‖s*discrTail (seriesDiscr f c) N s‖≤2*(N:ℝ)^ε:=by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
     apply (div_le_iff₀ i0).mpr
     have hn:=Qn s5.le (-s.re)
     nlinarith [Qe hD hn,Qe (Qe hD hn) (Q6.mpr g0)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←Qq s5]
     apply Qb g3
     linarith
   calc
     _≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
       nth_rw 2 [norm_mul]
       exact add_le_add x3 (mulL_le (d7.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
       have i7:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
       nlinarith [Qe (Q6.mpr i7) (Qn s5.le (-s.re))]
     _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
   rw [norm_mul]
   exact (mulR_le hc (norm_nonneg _)).trans (by simpa using norm_intervalInt_cpow_le hε g3 hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=Qb g3 (by linarith)
 rw [regularSeries_cutoff w7 hD (λ t ht ↦ hb t ht.le) hN i0]
 calc
   _ ≤ ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖seriesDiscr f c N*(N:ℂ)^(-s)‖ +
       ‖s*discrTail (seriesDiscr f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
     calc
       _ ≤ ‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s) +
            s*discrTail (seriesDiscr f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=QE _ _
       _≤(‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s)‖ +
            ‖s*discrTail (seriesDiscr f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (Qo _ _) Qz
       _≤_:=by
         have d5:=QE (∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) (seriesDiscr f c N*(N:ℂ)^(-s))
         linarith
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) a7) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by linarith [divRight_le hp hε.le]
   _ = _:=by ring
lemma regularSeries_norm_small_power (hε:0 < ε) (b7:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖seriesDiscr f c t‖≤ D) →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖regularSeries f c s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:= (∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have o3:0 < K₀:=by
   positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D w7 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1≤ B:=by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have jg:=ZS B
 have hN:1≤ N:=by exact_mod_cast (hB.trans jg)
 have rg:(N:ℝ)≤2*B:=by
   have:=ZI (zero_lt_one.trans_le hB).le
   linarith
 have t8:=regularSeries_norm_cutoff w7 hf hc hD hb hε b7 hN hs
   (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at jg; nlinarith [norm_nonneg s]))
 calc
   _≤ K₀*(N:ℝ)^(2*ε):=t8
   _≤ K₀*(2*B)^(2*ε):=mulL_le
     (QG N.cast_nonneg rg (by positivity)) o3.le
   _ = _:=by rw [QV (by norm_num) (by linarith:0≤ B)]; ring
def positiveCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:=if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):positiveCoeffs f 0 = 0:=by simp [positiveCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖positiveCoeffs f n‖≤1:=by
 by_cases hn:n=0 <;> simp [positiveCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈ Icc 1 N,positiveCoeffs f n = ∑ n∈ Icc 1 N,f n:=by
 apply sum_congr rfl
 intro n hn
 simp [positiveCoeffs,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (positiveCoeffs f) s = LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [positiveCoeffs,hn]
lemma discr_char_bound {χ:DirChar q} (hχ:χ≠1) (t:ℝ) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [seriesDiscr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound (ht:1≤ t) :
   ‖seriesDiscr (positiveCoeffs (λ _ ↦ 1)) 1 t‖≤1:=by
 simp [seriesDiscr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have m2:= (show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Q4 m2))]
 have:=Qx t
 linarith
lemma regularSeries_char_eq {χ:DirChar q} (hχ:χ≠1) {s:ℂ} (hs:0 < s.re) :
   regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 s = χ.LFunction s:=by
 let f:=positiveCoeffs (λ n ↦ χ (n:ZMod q))
 have g1:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (Qy.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ)≤ q+1)
     (λ t _ ↦ discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
   λ s _ ↦ (differentiable_LFunction hχ).analyticAt s
 have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
   filter_upwards [(Qy.tendsto (2:ℂ)).eventually (Zs (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
     (by positivity:(0:ℝ)≤ q+1) (λ t _ ↦ discr_char_bound hχ t) hz]
   simp
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact g1.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power (hε:0 < ε) (b7:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε b7
 refine ⟨K,hK,λ q _ χ hχ s hs ↦ ?_⟩
 have he:=h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 rw [regularSeries_char_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power (hε:0 < ε) (b7:ε≤1/2) :
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖seriesDiscr f c t‖≤ D) →
     ∀ s:ℂ,1-ε/2≤ s.re →
     ‖deriv (regularSeries f c) s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_norm_small_power hε b7
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D w7 hf hc hD hb s hs
 have gw:0 < ε/2:=by positivity
 have i1 (z:ℂ) (hz:dist z s≤ε/2):1-ε≤ z.re:=by
   have hd:=QF (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regularSeries f c) (ball s (ε/2)):=by
   apply DifferentiableOn.diffContOnCl
   rw [ZO _ gw.ne']
   intro z hz
   exact (regularSeries_diffAt hD (λ t ht ↦ hb t ht.le) (by
     have:=i1 z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have kl   (z:ℂ) (hz:z∈ Metric.sphere s (ε/2)) :
     ‖regularSeries f c z‖≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
   have g2:=Metric.mem_sphere.mp hz
   have me:=i1 z g2.le
   have a4:‖z‖+2≤2*(‖s‖+2):=by
     have:‖z‖≤ dist z s+‖s‖:=by simpa [dist_eq_norm] using Qo (z-s) s
     rw [g2] at this
     nlinarith [norm_nonneg s]
   calc
     _≤ K*((D+1)*(‖z‖+2))^(2*ε):=h f c D w7 hf hc hD hb z me
     _≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):=mulL_le
       (QG (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:=by rw [QV (by positivity) (by positivity)]; ring
 have q7:=Zo gw hd kl
 convert q7 using 1
 ring
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤ M)
   (hr:0 < r) (hz:0≤ z) (u1:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤ M*(z/r)^N/(1-z/r):=by
 have hρ:=Qw hz hr.le
 have r3:= (Wj hr).mpr u1
 have hg:= (Xi hρ r3).mul_left (M*(z/r)^N)
 have a6 (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
   rw [norm_eq_absR,abs_mul,Qh (Q5 hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):=mulR_le (hb _) (Q5 hz _)
     _ = M*(z/r)^(n+N):=by rw [div_pow]; ring
     _ = _:=by rw [pow_add]; ring
 have hn:=hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) a6
 calc
   _ = ‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=X7 hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum a6 hg
   _ = _:=by rw [Xw,tsum_geometric_of_lt_one hρ r3]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ} (hM:0≤ M) (hr:0 < r) (hz:1 < z) (u1:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (q9:1-R≤ a 0)
   (ha:∀ n,-R≤ a n) (hN:1≤ N)
   (u3:(∑' n:ℕ,a n*z^n)≤ R/(z-1))
   (d7:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤ R*z^N:=by
 have ge:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
   intro n
   by_cases hn:n=0
   · simpa [hn] using q9
   · simp [hn]
     nlinarith [mulR_le (ha n) (Q5 (zero_lt_one.trans hz).le n)]
 have b1:=Qf (s:=range N) (λ n _ ↦ ge n)
 have b0:(∑ n∈ range N,if n=0 then 1 else (0:ℝ)) = 1:=by simp [show 0 < N by omega]
 rw [sum_sub_distrib,b0,←mul_sum] at b1
 have p5:=power_series_tail_bound hM hr (zero_lt_one.trans hz).le u1 hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
   have:= (QJ.mp (p5.trans d7)).1
   linarith
 have hs:Summable (λ n:ℕ ↦ a n*z^n):=by
   have hρ:0≤ z/r:=by positivity
   have r3:= (Wj hr).mpr u1
   apply ((Xi hρ r3).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,Qh (Q5 (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:=mulR_le (hb _) (Q5 (zero_lt_one.trans hz).le _)
     _ = _:=by rw [div_mul_eq_mul_div,div_pow]; ring
 have s1:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤ R/(z-1)+R*(∑ n∈ range N,z^n):=by linarith
 have b6:=geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈ range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have w4:R+R*(∑ n∈ range N,z^n)*(z-1) = R*z^N:=by
   rw [mul_assoc R,b6]
   ring
 rw [w4] at hv
 linarith
def signedTaylorCoeff (H:ℂ → ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (λ n ↦ signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have h4:((2-z:ℝ):ℂ)∈ ball (2:ℂ) r:=by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf h4).map Complex.reCLM Qy
 change HasSum (λ n ↦ ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [signedTaylorCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
 rw [he,show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have f2:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [f2]
 simp [←Complex.ofReal_pow,mul_re]
lemma signedTaylorCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈ Metric.sphere 2 r,‖H s‖≤ M) (n:ℕ) :
   |signedTaylorCoeff H n|≤ M/r^n:=by
 have q7:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
   _ = _:=by field_simp
lemma signedTaylorCoeff_pole (R:ℝ) (n:ℕ) :
   signedTaylorCoeff (λ s:ℂ ↦ (R:ℂ)/(s-1)) n = R:=by
 unfold signedTaylorCoeff
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (λ s:ℂ ↦ (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial:=by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n = 1:=by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R:=by
   calc
     _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
     _ = _:=by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma signedTaylorCoeff_sub {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   signedTaylorCoeff (λ s ↦ F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n:=by
 unfold signedTaylorCoeff
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (λ s ↦ F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0≤ signedTaylorCoeff (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold signedTaylorCoeff
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using Qe hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (x5:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (λ n _ ↦ LSeries.term_nonneg (ha n) 2)
 have m1:LSeries.term a 2 1 = a 1:=by simp
 rw [m1] at hl
 exact (Complex.le_def.mp (x5.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ} (ha:∀ n,0≤ a n) (x5:1≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-(R:ℂ)/(s-1)) :
   1-R≤(H 2).re ∧ ∀ n,-R≤ signedTaylorCoeff H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (λ s:ℂ ↦ (R:ℂ)/(s-1)) 2:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:=LSeries_two_re_ge_one ha x5 hc
   simp [show (2:ℂ)-1=1 by norm_num,sub_re]
   linarith
 · intro n
   unfold signedTaylorCoeff
   rw [he.iteratedDeriv_eq]
   change -R≤ signedTaylorCoeff (λ s ↦ LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
   linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_poly_lower {a:ℕ → ℝ} {R A Q z ε:ℝ} (hA:0≤ A) (hQ:2≤ Q) (jc:12*A≤ Q)
   (hz:1 < z) (n8:z≤5/4) (tb:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (q9:1-R≤ a 0) (ha:∀ n,-R≤ a n)
   (hv:(∑' n:ℕ,a n*z^n)≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤ R:=by
 have i9:0 < Q:=by linarith
 have es:1≤ Q:=by linarith
 have fx:0 < lnR Q:=log_posR (by linarith)
 have r5:0 < z:=by linarith
 have fw:0 < lnR z:=log_posR hz
 let N:ℕ:= ⌈60*lnR Q⌉₊
 have kp:60*lnR Q≤(N:ℝ):=ZS _
 have kq:(N:ℝ) < 60*lnR Q+1:=ZI (by positivity)
 have hN:1≤ N:=by
   have:0 < (N:ℝ):=lt_of_lt_of_le (by positivity) kp
   exact_mod_cast (show 1≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤ z/(3/2):=by positivity
 have r3:z/(3/2)≤5/6:=by linarith
 have fv:lnR (5/6:ℝ) ≤ -(1/6:ℝ):=by
   have:=Xq (by norm_num:(0:ℝ) < 5/6)
   linarith
 have dy:(z/(3/2))^N≤     Q^(-10:ℝ):=by
   calc
     _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ r3 N
     _ = Real.exp (lnR (5/6:ℝ)*(N:ℝ)):=by rw [←rpow_natCast,Zp (by norm_num:(0:ℝ) < 5/6)]
     _≤ Real.exp (lnR Q*(-10)):=by
       apply XI.mpr
       have rh:(0:ℝ)≤ N:=Qc N
       nlinarith [mulR_le fv rh]
     _ = _:= (Zp i9 _).symm
 have d7:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
   have c2:0 < 1-z/(3/2):=by linarith
   have a9:Q^4*Q^(-10:ℝ)≤   Q⁻¹:=by
     calc
       _ = Q^(-6:ℝ):=by
         rw [←rpow_natCast,←Qq i9]
         norm_num
       _≤ Q^(-1:ℝ):=Qb es (by norm_num)
       _ = Q⁻¹:=Wv Q
   have hp:(A*Q^4)*(z/(3/2))^N≤ A/Q:=by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):=mulL_le dy (by positivity)
       _≤ A*Q⁻¹:=by rw [mul_assoc]; exact mulL_le a9 hA
       _ = _:=by rw [div_eq_mul_inv]
   have un:A/Q≤1/12:= (div_le_iff₀ i9).mpr (by linarith)
   apply (div_le_iff₀ c2).mpr
   nlinarith
 have sj:=residue_lower_bound_of_taylor (by positivity:(0:ℝ)≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb q9 ha hN hv d7
 have ry:z^N≤    z*Q^ε:=by
   have dh:60*lnR z≤ε:=by
     have:=Xq r5
     linarith
   calc
     _ = Real.exp (lnR z*(N:ℝ)):=by rw [←rpow_natCast,Zp r5]
     _≤ Real.exp (lnR z+(lnR Q)*ε):=by
       apply XI.mpr
       have h1:=mulL_le kq.le fw.le
       have h2:=mulL_le dh fx.le
       nlinarith
     _ = _:=by rw [Real.exp_add,Real.exp_log r5,Zp i9]
 have hR:0≤ R:=by
   by_contra! h
   have:=mul_neg_of_neg_of_pos h (pow_pos r5 N)
   linarith
 rw [Q9 i9.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (Qs i9 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zetaRegular:ℂ → ℂ:=
 regularSeries (positiveCoeffs (λ _ ↦ 1)) 1
lemma zetaRegular_diffAt (hs:0 < s.re) :
   DifferentiableAt ℂ zetaRegular s:=
 regularSeries_diffAt Qj (λ _ ht ↦ discr_const_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re (hs:1 < s.re) :
   zetaRegular s = riemannZeta s-1/(s-1):=by
 rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (by simp))
   Qj (λ _ ht ↦ discr_const_bound ht.le) hs,LSeries_positiveCoeffs]
 rw [show (λ _:ℕ ↦ (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1:=by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re}:=
   λ z _ ↦ (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (λ s:ℂ ↦ (s-1)*zetaRegular s+1) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (Qy.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_diffAt hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     λ s:ℂ ↦ (s-1)*zetaRegular s+1:=by
   filter_upwards [(Qy.tendsto (2:ℂ)).eventually
     (Zs (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have n8:z≠1:=by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,QC n8,
     LFunctionTrivChar,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq (hs:0 < s.re) (b8:s≠1) :
   zetaRegular s = riemannZeta s-1/(s-1):=by
 have h:=poleRemovedZeta_eq hs
 rw [LFunctionTrivChar₁,QC b8,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:=Xg.mpr b8
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖seriesDiscr f c t‖≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:=by
 have h:=discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (seriesDiscr f c) 1 s‖:=Qo _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):=by rw [norm_mul]; gcongr
   _ = _:=by ring
lemma closedBall_two_re_norm (hs:s∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ)≤ s.re ∧ ‖s‖≤4:=by
 have hd:=mem_closedBall.mp hs
 have hr:=QF ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using Qo (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen (hs:s∈ closedBall 2 (7/4:ℝ)) :
   ‖zetaRegular s‖≤17:=by
 obtain ⟨i1,a4⟩:=closedBall_two_re_norm hs
 have hp:0 < s.re:=by linarith
 have h:=regularSeries_norm_simple Qj (λ _ ht ↦ discr_const_bound ht.le) hp
 change ‖zetaRegular s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_poly {χ:DirChar q} (hχ:χ≠1) {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨i1,a4⟩:=closedBall_two_re_norm hs
 have hp:0 < s.re:=by linarith
 have hb:=regularSeries_norm_simple (by positivity:(0:ℝ)≤ q+1)
   (λ t _ ↦ discr_char_bound hχ t) hp
 rw [regularSeries_char_eq hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [Qc (α:=ℝ) q]
def regularizedZetaProduct (P:ℂ → ℂ) (s:ℂ):ℂ:=
 zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_diffOn {P:ℂ → ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (regularizedZetaProduct P) {s:ℂ | 0 < s.re}:=by
 have hs:{s:ℂ | 0 < s.re}∈𝓝 (1:ℂ):=
   (Qy.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zetaRegular {s:ℂ | 0 < s.re}:=
   λ s hs ↦ (zetaRegular_diffAt hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (b8:s≠1) :
   regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1):=by
 rw [regularizedZetaProduct,zetaRegular_eq hs b8,dslope_of_ne P b8,slope_def_field]
 ring
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0≤ B)
   (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B) :
   DiffContOnCl ℂ (regularizedZetaProduct P) (ball 2 (3/2:ℝ)) ∧
     ∀ s∈ closedBall (2:ℂ) (3/2:ℝ),‖regularizedZetaProduct P s‖≤21*B:=by
 have s9 (s:ℂ) (hs:s∈ closedBall 2 (7/4:ℝ)):0 < s.re:=by
   have:= (closedBall_two_re_norm hs).1
   linarith
 have q7 (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
   have b2:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):=by
     intro z hz
     have g2:=dist_triangle z s (2:ℂ)
     have ho:=mem_closedBall.mp hz
     have v1:=mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have e4:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
     apply DifferentiableOn.diffContOnCl
     rw [ZO _ (by norm_num:(1/4:ℝ)≠0)]
     exact hP.mono (λ z hz ↦ s9 z (b2 hz))
   have h:=Zo (by norm_num:(0:ℝ) < 1/4)
     e4 (λ z hz ↦ hb z (b2 (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have k0:(1:ℂ)∈ closedBall (2:ℂ) (3/2:ℝ):=by norm_num [mem_closedBall,dist_eq_norm]
 have bs      (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
   by_cases b8:s = 1
   · subst s
     simpa only [dslope_same] using q7 1 k0
   · rw [dslope_of_ne P b8,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (λ   z hz ↦  (hP z (s9 z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((Qy.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (s9 z (closedBall_subset_closedBall (by norm_num) hz)))) q7 k0 hs
     exact (div_le_iff₀ (Zb.mpr (Xg.mpr b8))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [ZO _ (by norm_num:(3/2:ℝ)≠0)]
   exact (regularizedZetaProduct_diffOn hP).mono
     (λ z hz ↦ s9 z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have v1:=closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
   calc
     _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖:=Qo _ _
     _≤17*B+4*B:=by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen v1; exact hb s v1; exact bs s hs
     _ = _:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀ k:ℕ,f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:=fun _ => rfl
lemma PrimePowerEq.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):=by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,mj⟩:= (W1 hp).mp (Q2.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,mi⟩:= (W1 hp).mp (Q2.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [mj,mi,hf,hg]
lemma primePower_zeta (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:=by
 simp [hp.ne_zero]
lemma primePower_one (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:=by
 cases k with
 | zero => simp
 | succ k =>
   simp [hp.ne_one]
lemma primePower_char {q p:ℕ} (χ:DirChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arith_convolution_nonneg {f g:ArithmeticFunction ℂ} (hf:∀ n,0≤ f n) (hg:∀ n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [mul_apply]
 exact sum_nonneg (λ x _ ↦ Qe (hf x.1) (hg x.2))
def biquadCoeffs {q r:ℕ} (χ:DirChar q) (ψ:DirChar r):ArithmeticFunction ℂ:=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ} (χ:DirChar q) (ψ:DirChar r) :
   (biquadCoeffs χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma biquadCoeffs_comm {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   biquadCoeffs χ ψ = biquadCoeffs ψ χ:=by
 unfold biquadCoeffs
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma biquad_prime_zero {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   PrimePowerEq p (biquadCoeffs χ ψ) ψ.zetaMul:=by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:=by
   intro k
   rw [primePower_char χ hp,hχ,primePower_one hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
   intro k
   rw [Zv,primePower_char χ hp,primePower_char ψ hp,
     hχ,←mul_pow,zero_mul,primePower_one hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,biquadCoeffs,zetaMul] using h
lemma biquad_prime_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) arithZeta:=by
   intro k
   rw [primePower_char χ hp,hχ,one_pow,primePower_zeta hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):=by
   intro k
   rw [Zv,primePower_char χ hp,hχ,one_pow,one_mul]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquad_prime_neg_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
   intro k
   rw [primePower_char ψ hp,primePower_char χ hp,hχ,hψ]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:=by
   intro k
   rw [Zv,primePower_char χ hp,primePower_char ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadCoeffs_nonneg {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤ biquadCoeffs χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤ biquadCoeffs χ ψ (p^k):=by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [biquad_prime_zero χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [biquad_prime_one χ ψ hp h1 k]
     exact arith_convolution_nonneg (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|v9
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_one ψ χ hp h1 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquad_prime_neg_one χ ψ hp hm v9 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     QK (λ p a2 ↦ hp p (prime_of_mem_primeFactors a2) _)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quad_char_im {q:ℕ} {χ:DirChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤ D)
   (hb:∀ t,1<t → ‖seriesDiscr f c t‖≤ D) {x:ℝ} (hx:0<x) :
   (regularSeries f c x).im=0:=by
 have hi:=discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(discrTail (seriesDiscr f c) 1 x).im=0:=by
   unfold discrTail
   change RCLike.im (∫ t in Ioi (1:ℝ),seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤ t)]
     rfl
   change (seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(seriesDiscr f c t).im=0:=by simp [seriesDiscr,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [regularSeries,mul_im,hc,he]
lemma quad_LFunction_im {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:=by
 rw [←regularSeries_char_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤ q+1)
   (λ t _ ↦ discr_char_bound hχ t) hx
 intro n
 simp only [positiveCoeffs]
 split_ifs <;> simp [quad_char_im c0]
lemma LSeries_char_summ (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (λ h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_char_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s = χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:=by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq (χ:DirChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_char_summ χ hs),LSeries_char_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quad_LFunction_re_pos_of_one_lt {χ:DirChar q} (c0:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (zetaMul_nonneg c0)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (λ h ↦ (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quad_LFunction_re_pos_one {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:=
   Qy.comp                    ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (λ x:ℝ ↦ (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (quad_LFunction_re_pos_of_one_lt c0 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one
lemma quad_LFunction_re_pos_of_no_root {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β:ℝ} (hβ:0<β) (h9:β≤1)
   (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:=
   Qy.comp                    ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,mm⟩:=intermediate_value_Icc h9 hc.continuousOn
   (show (0:ℝ)∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quad_LFunction_re_pos_one hχ c0).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using mm
 · simpa using quad_LFunction_im hχ c0 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def productChar {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r):DirChar (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DirChar q) (cs:q∣ m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel cs (n:ZMod m)=χ (n:ZMod q):=by
 have h:= χ.changeLevel_eq_cast_of_dvd cs (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast cs] at h
 exact h
lemma productChar_apply {q r n:ℕ} (χ:DirChar q)
   (ψ:DirChar r):productChar χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 · simp only [productChar,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [Wc _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:=fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productChar_quad {q r:ℕ} {χ:DirChar q} {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (productChar χ ψ)^2=1:=by
 simp [productChar,mul_pow,←map_pow,hχ,hψ]
lemma productChar_ne_one_of_levels_ne [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (p1:ψ^2=1) (an:q≠ r) :
   productChar χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [←map_pow,p1,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):=by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:=congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact an hc
lemma productChar_toArithFunction {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r) :
   toArithmeticFunction (productChar χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [Zv]
   simp [toArithmeticFunction,hn,productChar_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤ B) (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B)
   (hA:0≤ A) (hQ:2≤ Q) (jc:12*A≤ Q) (rt:21*B≤ A*Q^4)
   (hβ:3/4≤β) (h9:β<1) (r4:60*(1-β)≤ε)
   (ha:∀ n,0≤ a n) (x5:1≤ a 1) (qk:LSeries.abscissaOfAbsConv a≤1)
   (qj:∀ s:ℂ,1<s.re → LSeries a s=riemannZeta s*P s)
   (u3:(riemannZeta β*P β).re≤0) (t2:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=regularizedZetaProduct P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext <;> simp [t2]
 obtain ⟨hf,a6⟩:=regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-((P 1).re:ℂ)/(s-1):=by
   filter_upwards [(Qy.tendsto (2:ℂ)).eventually
     (Zs (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have b8:s≠1:=by intro h; simp [h] at hs
   rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) b8,
     ←qj s hs,hR]
   simp only [ofReal_re]
 have eh:LSeries.abscissaOfAbsConv a<(2:ℝ):=qk.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨q9,iz⟩:=signedTaylorCoeff_regular_nonneg ha x5 eh he
 have hz:1<2-β:=by linarith
 have r5:0<2-β:=by linarith
 have u1:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
   rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [Qp r5])).tsum_eq]
   have ce:0<β:=by linarith
   have y4:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   rw [regularizedZetaProduct_eq ce y4,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have w4:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [w4,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left u3
 have hn (n:ℕ):|signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n:=by
   apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (λ s hs ↦ (a6 s (Metric.sphere_subset_closedBall hs)).trans rt) n)
 have hr:=residue_poly_lower (ε:=ε) hA hQ jc hz (by linarith) (by linarith) hn
   (by simpa [signedTaylorCoeff] using q9) iz hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (h9:β<1) :
   (riemannZeta β).re<0:=by
 have ce:0<β:=by linarith
 have y4:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have h4:(β:ℂ)∈ closedBall 2 (7/4:ℝ):=by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,Wk (by linarith:β-2<0)]
   linarith
 have hb:= (QF (zetaRegular β)).trans (zetaRegular_norm_le_seventeen h4)
 rw [zetaRegular_eq ce y4,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summ (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summ [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:=by
 rw [biquadCoeffs,←productChar_toArithFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summ hs) (LSeries_char_summ χ hs))
     (LSeries_char_summ ψ hs)) (LSeries_char_summ (productChar χ ψ) hs)
lemma LSeries_biquad_eq [NeZero r] (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeries (biquadCoeffs χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s):=by
 have hz:=LSeries_zeta_complex_summ hs
 have hχ:=LSeries_char_summ χ hs
 have hψ:=LSeries_char_summ ψ hs
 have hp:=LSeries_char_summ (productChar χ ψ) hs
 rw [biquadCoeffs,←productChar_toArithFunction,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
   LSeries_char_eq χ hs,LSeries_char_eq ψ hs,
   LSeries_char_eq (productChar χ ψ) hs]
 ring
lemma quad_residue_lower_of_no_root {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (h9:β<1) (r4:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤ q+1) (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤ q+1:=by linarith
 have a9:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
   rw [mul_re,quad_LFunction_im hχ c0 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ h9).le
     (quad_LFunction_re_pos_of_no_root hχ c0 (by linarith) h9.le hz).le
 apply le_trans _ (QF _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (λ s hs ↦ LFunction_norm_poly hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) h9 r4
   (zetaMul_nonneg c0)
   (by simp [χ.isMultiplicative_zetaMul.map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (λ s hs ↦ χ.LSeriesSummable_zetaMul hs))
   (λ s hs ↦ LSeries_zetaMul_eq χ hs) hv
   (by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one)
lemma biquad_norm_bound [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (hψ:ψ≠1) (hp:productChar χ ψ≠1)
   {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have p8:(0:ℝ)≤ q:=Qc q
 have nn:(0:ℝ)≤ r:=Qc r
 have a2:=LFunction_norm_poly hp hs
 simp at a2
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_poly hχ hs
     · exact LFunction_norm_poly hψ hs
   _≤_:=by nlinarith [Qe p8 nn]
lemma biquad_residue_lower_of_root [NeZero r] {χ:DirChar q} {ψ:DirChar r} (hχ:χ≠1) (c0:χ^2=1) (hψ:ψ≠1) (p1:ψ^2=1)
   (hp:productChar ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (h9:β<1) (r4:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (f6:(2:ℝ)≤ q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖:=by
 let P:=fun s => ψ.LFunction s*χ.LFunction s*(productChar ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have a9:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs => biquad_norm_bound hψ hχ hp hs
 have ow:(ψ.LFunction 1).im=0:=by simpa using quad_LFunction_im hψ p1 (x:=1) zero_lt_one
 have ox:(χ.LFunction 1).im=0:=by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one
 have q2:((productChar ψ χ).LFunction 1).im=0:=by
   simpa using quad_LFunction_im hp (productChar_quad p1 c0) (x:=1) zero_lt_one
 have t2:(P 1).im=0:=by simp [P,mul_im,ow,ox,q2]
 have hR:=zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) f6 hq
   (by nlinarith [mulL_le a9 (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ h9 r4 (biquadCoeffs_nonneg p1 c0)
   (by simp [(biquadCoeffs_multiplicative ψ χ).map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ biquadCoeffs_summ ψ χ hs))
   (λ s hs ↦ LSeries_biquad_eq ψ χ hs) (by simp [P,hz]) t2
 have:=hR.trans (QF (P 1))
 simpa only [P,norm_mul] using this
lemma quad_siegel_eventual (hε:0<ε) (b7:ε≤1) :
   ∃ c Q₀:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have gx:99/100≤β₀:=by dsimp [β₀]; linarith
 have jj:β₀<1:=by dsimp [β₀]; linarith
 by_cases az:∃ r:ℕ,∃ ψ:DirChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β∈ Set.Icc β₀ 1,ψ.LFunction β=0
 · obtain ⟨r,ψ,ca,hψ,p1,β,ah,b0⟩:=az
   have h9:β<1:=lt_of_le_of_ne ah.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using b0)
   have hβ:99/100≤β:=gx.trans ah.1
   have r4:60*(1-β)≤ε/2:=by dsimp [β₀] at ah; linarith [ah.1]
   obtain ⟨K,hK,j1⟩:=LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:=3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:=by dsimp [D]; positivity
   have hU:0<U:=by
     exact mul_pos (mul_pos (Zb.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (Qs hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ p2 hχ c0 hq
   have f6:(2:ℝ)≤ q+1:=by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤ r:=Qc r; linarith
   have an:r+1≠ q:=by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:productChar ψ χ≠1:=
     productChar_ne_one_of_levels_ne ca p2 c0 an
   have hl:=biquad_residue_lower_of_root hχ c0 hψ p1 hp
     (by linarith) h9 r4 ((le_max_left _ _).trans hq) f6 b0
   have hb:=j1 ((r+1)*q) (productChar ψ χ) hp 1 (by simp; linarith)
   have i9:0<(q:ℝ)+1:=by positivity
   have he:2*(ε/4)=ε/2:=by ring
   rw [he] at hb
   have sd:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [Qc (α:=ℝ) q,Qc (α:=ℝ) r]
   have o1:‖(productChar  ψ χ).LFunction 1‖≤ K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤ K*(D*((q:ℝ)+1))^(ε/2):=by
         apply mulL_le _ hK.le
         apply QG (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:=by rw [QV hD.le i9.le]; ring
   have ci:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
       _ = _:=by dsimp [U]; ring
   have g6:=hl.trans ci
   have ra:0<((q:ℝ)+1)^(ε/2):=Qs i9 _
   have k6:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by rw [←Qq i9]; congr 1; ring
   have dt:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))     ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
         rw [mul_assoc c,k6]
         dsimp [c]
         field_simp
       _≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using g6
   exact (mul_le_mul_iff_left₀ ra).mp ((mul_le_mul_iff_right₀ hU).mp dt)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ p2 hχ c0 fq
   apply quad_residue_lower_of_no_root hχ c0 gx jj
     (by dsimp [β₀]; linarith) fq
   intro x hx hz
   apply az
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,p2,hχ,c0,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈ S,0<f i):∃ c:ℝ,0<c ∧ ∀ i∈ S,c≤ f i:=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,x2⟩:=ih (λ i hi ↦ hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (x2 i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     q≤ N → χ≠1 → c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,λ q _ χ hq _ ↦ (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,x2⟩:=ih
   obtain ⟨d,hd,x0⟩:=finite_positive_lower
     ((univF:Finset (DirChar (N+1))).filter (·≠1))
     (λ   χ ↦  ‖χ.LFunction 1‖) (λ   χ hχ ↦
       Zb.mpr (LFunction_apply_one_ne_zero (Qa.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (x0 χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (x2 q χ hq hχ)
lemma quad_siegel (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,x2⟩:=quad_siegel_eventual hε b7
 obtain ⟨d,hd,x0⟩:=LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ j2 hχ c0
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulR_le (min_le_left _ _) (Qn (by positivity) _)).trans
     (x2 q χ j2 hχ c0 hq)
 · have cr:q≤⌈Q₀⌉₊:=by
     have:=ZS Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=Qc (α:=ℝ) q; linarith) (by linarith)
   exact (Q1 (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (x0 q χ cr hχ))
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤ D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈ range q,f n=0)
   (hb:∀ n,‖f n‖≤ D) (N:ℕ):‖∑ n∈ range N,f n‖≤ q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈ range N,‖f n‖:=QA _ _
       _≤∑ _n∈ range N,D:=Qf (λ n _ ↦ hb n)
       _ = N*D:=by simp
       _≤ q*D:=mulR_le (by exact_mod_cast hN.le) hD
   · have he:=QQ (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def charMean {q:ℕ} (χ:DirChar q):ℂ:=
 (∑ n∈ range q,χ (n:ZMod q))/(q:ℂ)
lemma charMean_norm_le (χ:DirChar q) :
   ‖charMean χ‖≤1:=by
 rw [charMean,norm_div,Complex.norm_natCast]
 apply (Ze (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈ range q,‖χ (n:ZMod q)‖:=QA _ _
   _≤∑ _n∈ range q,(1:ℝ):=Qf (λ n _ ↦ χ.norm_le_one _)
   _ = q:=by simp
lemma charMean_eq_zero {χ:DirChar q} (hχ:χ≠1) :
   charMean χ=0:=by simp [charMean,char_sum_range_zero hχ]
lemma discr_charMean_bound (χ:DirChar q)
   {t:ℝ} (ht:1≤ t) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) t‖≤2*q+3:=by
 let c:=charMean χ
 have hc:=charMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (QE _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈ range q,(χ (n:ZMod q)-c)=0:=by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,charMean]
   have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:=periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈ Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have m2:0≤ t:=by linarith
 have e2:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (Q4 m2))]
   have:=Qx t
   linarith
 have d4:seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) c t =
     (∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
   rw [he]
   simp only [seriesDiscr,sum_positiveCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [d4]
 calc
   _ ≤ ‖∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
     (Qo _ _).trans (add_le_add (QE _ _) Qz)
   _≤(q:ℝ)*2+2+1:=by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc e2 (norm_nonneg _) Qj).trans_eq (by ring)
   _ = _:=by ring
lemma LFunction_regularSeries_charMean (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) s+
     charMean χ/(s-1):=by
 rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (λ t ht ↦ discr_charMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_positiveCoeffs,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power (hε:0<ε) (b7:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2≤ s.re → ‖deriv χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=regularSeries_deriv_norm_small_power hε b7
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
   filter_upwards [(Qy.tendsto s).eventually (Zs (by linarith:0<s.re))] with z hz
   exact regularSeries_char_eq hχ hz
 rw [←he.deriv_eq]
 have hb:=h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
def charRegular {q:ℕ} (χ:DirChar q):ℂ → ℂ:=
 regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ)
lemma char_line_bounds (hε:0<ε) (b7:ε≤1/2) :
   ∃ K:ℝ,1≤ K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q) (t:ℝ),
     (∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular χ s‖≤ K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤ K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,o3,h₀⟩:=regularSeries_norm_small_power hε b7
 obtain ⟨K₁,ey,h₁⟩:=LFunction_deriv_norm_small_power hε b7
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have j4:0≤ K₀*8^(2*ε):=by positivity
 have tk:0≤ K₁*4^(2*ε):=by positivity
 have hK:1≤ K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤ q:=Qc q
 have ht:0≤|t|:=Qg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 · intro s hs hn
   have hb:=h₀ _ (charMean χ) (2*q+3) (positiveCoeffs_zero _)
     (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _)) (charMean_norm_le χ)
     (by positivity) (λ t ht ↦ discr_charMean_bound χ ht) s (by linarith)
   change ‖charRegular χ s‖≤_ at hb
   have o1:(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Qe (show (0:ℝ)≤2*q+4 by positivity) (Q6.mpr hn)]
   calc
     _≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
     _≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (QG (by positivity) o1 he) o3.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [QV (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:=h₁ q χ hχ s (by linarith)
   have o1:(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Qe (show (0:ℝ)≤ q+2 by positivity) (Q6.mpr hn)]
   calc
     _≤ K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
     _≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (QG (by positivity) o1 he) ey.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [QV (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
   (gy:‖z‖+2≤4*(|t|+2)) (mq:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= {s:ℂ | 1≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply QN (s:=S) (λ z _ ↦ hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤ a) (hD:1≤ D) (hE:1≤ E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤ a:=by
 have jf:0<D:=by linarith
 have uk:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have hδ:0<δ:=by dsimp [δ]; positivity
 have d9:δ≤1:=by
   have hp:(1:ℝ)≤ D^7:=one_le_pow₀ hD
   have a2:(1:ℝ)≤ D^7*E:=Qr hp hE
   dsimp [δ]
   apply (Ze (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
 rw [he]
 by_contra! iz
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ hδ d9
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0≤δ) (d9:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=ZM ((1:ℂ)+δ+I*u)
 simp [add_re,mul_re,I_re,I_im,add_im,mul_im]
 at h
 rw [Qh (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [Qg t]
lemma LFunction_norm_le_regular_add_pole (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖charRegular χ s‖+1/‖s-1‖:=by
 rw [LFunction_regularSeries_charMean χ hs]
 apply (Qo _ _).trans
 dsimp [charRegular]
 apply add_le_add Qz
 rw [norm_div]
 exact divRight_le (charMean_norm_le χ) (norm_nonneg _)
lemma charRegular_eq_nonprincipal {χ:DirChar q} (hχ:χ≠1) {s:ℂ} (hs:0<s.re):charRegular χ s=χ.LFunction s:=by
 rw [charRegular,charMean_eq_zero hχ,regularSeries_char_eq hχ hs]
lemma nonprincipal_line_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (ck:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have h8:0<K:=by linarith
 have s4:0<P:=by linarith
 have tz:0<K+K/c:=by positivity
 have be:=Qr hK hP
 have c8:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Qz Qj (by linarith [Qg t])
 have j5:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [Qg t]
 by_cases a7:χ^2=1 ∧ |t|≤ c/(2*K*P^2)
 · have e4:=line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) j5 c8
   have a4:‖(1:ℂ)-(1+I*t)‖=|t|:=by
     simp
   rw [a4] at e4
   have pr:‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
     calc
       _≤ K*P*|t|:=e4
       _≤ K*P*(c/(2*K*P^2)):=mulL_le a7.2 (by positivity)
       _ = _:=by field_simp
   have n6:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
     have d5:=Qo (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at d5
     have he:c/P=2*(c/(2*P)):=by ring
     have jp:=ck a7.1
     rw [he] at jp
     linarith
   have eu:P≤ P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _≤(c/2)/P^8:=divRight_le (min_le_left _ _) (by positivity)
     _≤(c/2)/P:=divLeft_le (by positivity) s4 eu
     _ = c/(2*P):=by ring
     _≤_:=n6
 · have rk:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction  (1+I*t)‖:=by
     apply three_four_one_lower (norm_nonneg _) be
       (Qr (by linarith [div_pos h8 hc]) (one_le_pow₀ hP))
     intro δ hδ d9
     have tf:((1:ℂ)+δ+I*t).re=1+δ:=by simp
     have t0:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
     have p9:=line_sample_norm hδ.le d9 (t:=t) (u:=t) (by linarith [Qg t])
     have cw:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d9 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have b9:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using line_sample_norm hδ.le d9 (t:=t) (u:=0) (by simp)
       have f1:=hr (1:DirChar q) (1+δ) (by simp; linarith) hn
       have hp:=LFunction_norm_le_regular_add_pole (1:DirChar q)
         (s:=1+δ) (by simp; linarith)
       have c2:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,Qp hδ]
       rw [c2] at hp
       apply (hp.trans (add_le_add f1 Qz)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:=Q1 (by positivity) d9
       field_simp
       nlinarith
     have uh:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
       have hl:=line_growth_lipschitz (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) p9 c8
       have c2:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qp hδ]
       rw [c2] at hl
       have ht:=Qo (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have rn:‖(χ^2).LFunction  (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
       by_cases c0:χ^2=1
       · have ht:=lt_of_not_ge (λ ht ↦ a7 ⟨c0,ht⟩)
         have m2:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:=LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [t0]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
           have h:=QO ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have g1:1/‖(1:ℂ)+δ+2*I*t-1‖≤ K*P^2/c:=by
           apply (divLeft_le Qj (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have m3:= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have f1:=hr (χ^2) (1+δ+2*I*t) (by rw [t0]; linarith) cw
         have ev:P≤ P^2:=by nlinarith
         have h:=hp.trans (add_le_add f1 g1)
         apply h.trans
         calc
           K*P+K*P^2/c≤ K*P^2+K*P^2/c:=add_le_add (mulL_le ev h8.le) Qz
           _ = _:=by ring
       · have f1:=hr (χ^2) (1+δ+2*I*t) (by rw [t0]; linarith) cw
         rw [charRegular_eq_nonprincipal c0 (by rw [t0]; linarith)] at f1
         have ev:P≤ P^2:=by nlinarith
         exact f1.trans (by nlinarith [mulL_le ev h8.le,div_pos h8 hc])
     have b4:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at b4
     exact b4.trans (by gcongr)
   calc
     _≤(1/(256*K^6*(K+K/c)))/P^8:=divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
     _≤_:=rk
lemma nonprincipal_line_lower (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,j1⟩:=char_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,eb,bl⟩:=quad_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0<c:=lt_min eb zero_lt_one
 have pv:c≤1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have h8:0<K:=by linarith
 have hd:0<d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ j2 hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤ X:=by dsimp [X]; nlinarith [Qc (α:=ℝ) q,Qg t]
 have d8:0<X:=by linarith
 have hP:1≤ P:=QB hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have ck:χ^2=1  → c/P≤‖χ.LFunction 1‖:=by
   intro c0
   have hq:(q:ℝ)+1≤ X:=by dsimp [X]; nlinarith [Qc (α:=ℝ) q,Qg t]
   calc
     c/P = c*X^(-(ε/8)):=by rw [Q9 d8.le]; rfl
     _≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
       apply mul_le_mul (min_le_left _ _) (QP (by positivity) hq (by linarith))
         (Qn d8.le _) eb.le
     _≤_:=bl q χ j2 hχ c0
 have hh:=nonprincipal_line_lower_aux hχ hc pv hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (j1 q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (j1 q χ t).2 hχ s hs hn) ck
 have eu:P^8=X^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast d8.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [eu] at hh
 change d*X^(-ε)≤_
 simpa only [Q9 d8.le,div_eq_mul_inv] using hh
lemma char_interior_lower (χ:DirChar q)
   {t K P δ:ℝ} (hK:1≤ K) (hP:1≤ P) (hδ:0<δ) (d9:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤ K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have be:1≤ K*P:=Qr hK hP
 have kt:0<K*P:=by linarith
 have hb (ψ:DirChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
   have hp:=LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by simpa using QF ((1:ℂ)+δ+I*u-1)
   have f1:=hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le d9 hu)
   have g1:=divLeft_le Qj hδ hn
   apply (hp.trans (add_le_add f1 g1)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:=Q1 kt.le d9
   have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by simpa using hb (1:DirChar q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1 <;> ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma nonprincipal_strip_lower_aux {χ:DirChar q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (d9:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have h8:0<K:=by linarith
 have s4:0<P:=by linarith
 by_cases g9:δ≤ c/(2*K*P^2)
 · have c8:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Qz Qj (by linarith [Qg t])
   have p9:=line_sample_norm hδ d9 (t:=t) (u:=t) (by linarith [Qg t])
   have q6:=line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) c8 p9
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a4] at q6
   have x0:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
     apply q6.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le g9 (by positivity)
       _ = _:=by field_simp
   have d5:=Qo (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at d5
   have ch:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ ch
   rw [Wr]
   apply divLeft_le hc.le (by positivity)
   have r1:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have rq:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le r1 (show (0:ℝ)≤4*K^2 by positivity)]
 · have cd:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge g9)
   apply le_trans ?_ (char_interior_lower χ hK hP cd d9 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge g9) (by positivity)
lemma nonprincipal_strip_lower (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=char_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have h8:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ j2 hχ σ t hσ c4
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; nlinarith [Qc (α:=ℝ) q,Qg t]
 have d8:0<X:=by linarith
 have hP:1≤ P:=QB hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have w1:c/P≤‖χ.LFunction (1+I*t)‖:=by
   have hh:=hl q χ j2 hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q9 d8.le,div_eq_mul_inv] using hh
 have hb:=nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (hg q χ t).2 hχ s hs hn) w1
 have r1:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast d8.le]; congr 1; norm_num
 rw [r1] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q9 d8.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds (hε:0 < ε) (b7:ε≤1/2) :
   ∃ K:ℝ,1≤ K ∧ ∀ s:ℂ,1-ε/2≤ s.re →
     ‖zetaRegular s‖≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zetaRegular s‖≤ K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,o3,h₀⟩:=regularSeries_norm_small_power hε b7
 obtain ⟨K₁,ey,h₁⟩:=regularSeries_deriv_norm_small_power hε b7
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have n1:=h₀ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Qj (λ t ht ↦ discr_const_bound ht) s (by linarith)
 have g8:=h₁ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Qj (λ t ht ↦ discr_const_bound ht) s hs
 norm_num only [one_add_one_eq_two] at n1 g8
 rw [QV (by norm_num) (by positivity)] at n1 g8
 constructor
 · apply n1.trans
   have hc:K₀*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [Qs (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
 · apply g8.trans
   have hc:K₁*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [Qs (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zeta_deriv_eq_regular (hs:0 < s.re) (b8:s≠1) :
   deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2:=by
 have he:riemannZeta =ᶠ[𝓝 s] λ z ↦ zetaRegular z+1/(z-1):=by
   filter_upwards [(Qy.tendsto s).eventually (Zs hs),
     eventually_ne_nhds b8] with z hz n8
   rw [zetaRegular_eq hz n8,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (Xg.mpr b8)
 have hh:= (zetaRegular_diffAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:∀ s:ℂ,1≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (mc:z.im=t) (mo:w.im=t)
   (gy:‖z‖+2≤4*(|t|+2)) (mq:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= ({s:ℂ | 1≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply QN (s:=S) (λ z hz ↦ hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,mo⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,mc⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds (hε:0 < ε) (b7:ε≤1/2) :
   ∃ K:ℝ,1≤ K ∧ ∀ t:ℝ,1 ≤ |t| →
     (∀ ψ:DirChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular ψ s‖≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) →
       ‖deriv riemannZeta s‖≤ K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,o3,h₀⟩:=char_line_bounds hε b7
 obtain ⟨K₁,ey,h₁⟩:=zetaRegular_bounds hε b7
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have sz:0 < K₀:=by linarith
 have sy:0 < K₁:=by linarith
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity,show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=QB (by linarith [Qg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [QV (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε)≤ K:=by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulR_le hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
   ring
 · intro s hs f3 hn
   have b8:s≠1:=by intro h; simp [h] at f3; rw [←f3] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have c2:1 ≤ ‖s-1‖:=by
     have h:=QO (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,f3] at h
     exact ht.trans h
   have g1:‖(1:ℂ)/(s-1)^2‖≤1:=by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ c2) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) b8]
   apply (QE _ _).trans
   have a4:=QG (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0≤2*ε)
   rw [QV (by norm_num) (by positivity)] at a4
   have hc:K₁*4^(2*ε)+1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _≤ K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd g1
     _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zeta_high_line_lower_aux (ht:1 ≤ |t|) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:=by
 have h8:0 < K:=by linarith
 have s4:0 < P:=by linarith
 have be:=Qr hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:=by
   apply three_four_one_lower (norm_nonneg _) be (by linarith)
   intro δ hδ d9
   have c8:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Qz Qj (by linarith [Qg t])
   have p9:=line_sample_norm hδ.le d9 (t:=t) (u:=t) (by linarith [Qg t])
   have b9:‖LFunctionTrivChar 1 (1+δ)‖≤2*(K*P)/δ:=by
     have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using line_sample_norm hδ.le d9 (t:=t) (u:=0) (by simp)
     have f1:=hr 1 (1+δ) (by simp; linarith) hn
     have hp:=LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ) (by simp; linarith)
     have c2:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,Qp hδ]
     rw [c2] at hp
     apply (hp.trans (add_le_add f1 Qz)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:=Q1 (by positivity:0≤ K*P) d9
     field_simp
     nlinarith
   have b3:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
     have hf (s:ℂ) (_hs:1≤ s.re) (f3:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at f3
       rw [←f3] at ht
       norm_num at ht
     have hl:=horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) p9 c8
     have c2:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qp hδ]
     rw [c2] at hl
     have hh:=Qo (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have rn:‖riemannZeta  (1+δ+2*I*t)‖≤2*K*P:=by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d9 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:=LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have f1:=hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have c2:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:=by
       have hb:=QO ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have g1:=div_le_one_of_le₀ c2 (norm_nonneg _)
     linarith
   have b4:= (1:DirChar 1).norm_LFunction_product_ge_one hδ t
   simp [LFunction_modOne_eq,norm_mul,norm_pow] at b4
   have sx:‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using b9
   exact b4.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower (hε:0 < ε) (b7:ε≤1) :
   ∃ c:ℝ,0 < c ∧ ∀ t:ℝ,1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14≤1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤ P:=QB (by linarith [Qg t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=zeta_high_line_lower_aux ht hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f3 hn ↦ by simpa only [he] using (hg t ht).2 s hs f3 hn)
 have rf:P^7=(|t|+2)^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [rf] at hh
 simpa only [Q9 (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (d9:δ≤1)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
 have h8:0<K:=by linarith
 have s4:0<P:=by linarith
 by_cases g9:δ≤ c/(2*K*P^2)
 · have c8:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Qz Qj (by linarith [Qg t])
   have p9:=line_sample_norm hδ d9 (t:=t) (u:=t) (by linarith [Qg t])
   have hf (s:ℂ) (_hs:1≤ s.re) (f3:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at f3
     rw [←f3] at ht
     norm_num at ht
   have q6:=horizontal_growth_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) c8 p9
   have a4:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a4] at q6
   have x0:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤ c/(2*P):=by
     apply q6.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le g9 (by positivity)
       _ = _:=by field_simp
   have d5:=Qo (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at d5
   have ch:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ ch
   rw [Wr]
   apply divLeft_le hc.le (by positivity)
   have r1:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have rq:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le r1 (show (0:ℝ)≤4*K^2 by positivity)]
 · have cd:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge g9)
   have fa:=char_interior_lower (1:DirChar 1) hK hP cd d9 hr
   rw [LFunction_modOne_eq] at fa
   apply le_trans ?_ fa
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge g9) (by positivity)
lemma zeta_high_strip_lower (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have h8:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ c4 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; linarith [Qg t]
 have d8:0<X:=by linarith
 have hP:1≤ P:=QB hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have w1:c/P≤‖riemannZeta (1+I*t)‖:=by
   have hh:=hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q9 d8.le,div_eq_mul_inv] using hh
 have hb:=zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f3 hn ↦ by simpa only [he] using (hg t ht).2 s hs f3 hn) w1
 have r1:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast d8.le]; congr 1; norm_num
 rw [r1] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q9 d8.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular (hs:0 < s.re) :
   deriv (poleRemovedL (1:DirChar 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s:=by
 have he:poleRemovedL (1:DirChar 1) =ᶠ[𝓝 s] (λ z ↦ (z-1)*zetaRegular z+1):=by
   filter_upwards [(Qy.tendsto s).eventually (Zs hs)] with z hz
   simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_diffAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth (hε:0 < ε) (b7:ε≤1) :
   ∃ K:ℝ,0 < K ∧ ∀ s:ℂ,1-ε/4≤ s.re →
     ‖deriv (poleRemovedL (1:DirChar 1)) s‖≤ K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 have h8:0 < K:=by linarith
 refine ⟨K,h8,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:=by simpa using QE s 1
 calc
   _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖:=by
     apply (Qo _ _).trans_eq
     rw [norm_mul]
   _≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
   _ = _:=by ring
lemma principal_strip_lower (hε:0 < ε) (b7:ε≤1) :
   ∃ c:ℝ,0 < c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:=by
 obtain ⟨c₀,eb,hl⟩:=zeta_high_strip_lower hε b7
 let F:=poleRemovedL (1:DirChar 1)
 let S:Set ℂ:= (λ p:ℝ×ℝ ↦ (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have h4 (z:ℂ):z∈ S↔1≤ z.re ∧ z.re≤2 ∧ |z.im|≤1:=by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [QJ,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,QJ.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (λ z ↦ (F z)⁻¹) S:=by
   intro z hz
   exact (((poleRemovedL_diff 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((h4 z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0 < D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0 < c:=by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ c4
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using hσ
 have hT:1 ≤ |t|+2:=by linarith [Qg t]
 have hP:1≤(|t|+2)^ε:=QB hT hε.le
 by_cases ht:1 ≤ |t|
 · have n8:z≠1:=by intro hh; have hi:=congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:=by
     simp [F,poleRemovedL,LFunctionTrivChar₁,QC n8,LFunctionTrivChar,LFunction_modOne_eq]
   have a4:(|t|+2)/3 ≤ ‖z-1‖:=by
     have hi:=QO (z-1)
     simp [z] at hi
     linarith
   have g6:=hl σ t hσ c4 ht
   rw [Q9 (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at g6
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=divRight_le
       (mulR_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
     _≤_:=mul_le_mul a4 g6 (by positivity) (norm_nonneg _)
 · have al:|t|≤1:=le_of_not_ge ht
   have md:z∈ S:= (h4 z).mpr ⟨hz,by simpa [z] using c4,by simpa [z] using al⟩
   have hb:= (hM z md).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:=Zb.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have g6:1/D ≤ ‖F z‖:=by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   apply le_trans ?_ g6
   calc
     _≤ c*(|t|+2):=div_le_self (by positivity) hP
     _≤(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _ = 1/D:=by ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def logRiesz (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r≤1/4)
   (hw:w∈ closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have i1:=QF (z-w)
 rw [sub_re,Z6] at i1
 have y5:3/4≤ w.re:=by linarith
 have p3:w≠0:=by intro h; simp [h] at y5; norm_num at y5
 have u2:w+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have cz:=y5.trans (QF w)
 have tp:3/4 ≤ ‖w+1‖:=by
   have h:=QF (w+1)
   simp [add_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:=by
   have ht:=Qo (z-w) w
   rw [sub_add_cancel,Z6] at ht
   linarith [QO z]
 have hb:|z.im| ≤ ‖w+1‖+r:=by
   have ht:=Qo (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,Z6] at ht
   have hi:=QO (z+1)
   simp [add_im] at hi
   linarith
 have ei:|z.im|+2≤4*‖w‖:=by linarith
 have o1:|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨p3,u2,?_⟩
 have hp:=mul_le_mul ei o1 (by positivity:0 ≤ |z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (hr:0 < r) (r9:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (bd:M*r≤ m/2) :
   (∀ w∈ closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈ closedBall z r,‖logRiesz f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have h4:z∈ closedBall z r:=Metric.mem_closedBall_self hr.le
 have d3 (w:ℂ) (hw:w∈ closedBall z r):m/2 ≤ ‖f w‖:=by
   have hd:=QN
     (λ w hw ↦ (hf w hw).differentiableAt) hb (convex_closedBall z r) hw h4
   have g2:‖z-w‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm,Z6] using hw
   have j7:=hd.trans (mulL_le g2 hM)
   have ht:=Qo (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have c1 (w:ℂ) (hw:w∈ closedBall z r):f w≠0:=by exact Zb.mp ((by positivity:0 < m/2).trans_le (d3 w hw))
 refine ⟨c1,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [ZO _ hr.ne']
   intro w hw
   obtain ⟨p3,u2,_⟩:=near_line_denominator hz r9 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (c1 w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero p3 u2)).differentiableWithinAt
 · intro w hw
   obtain ⟨p3,u2,c2⟩:=near_line_denominator hz r9 hw
   have a4:0 < ‖w‖*‖w+1‖:=mul_pos (Zb.mpr p3) (Zb.mpr u2)
   have n1:‖deriv f w‖/‖f w‖≤2*M/m:=by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (d3 w hw)).trans_eq
     ring
   have g8:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
     apply (div_le_div_iff₀ a4 (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul n1 g8 (by positivity) (by positivity)
     _ = _:=by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0 < r) (r9:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (bd:M*r≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=logRiesz_local hr r9 hm hM hz hf hb hl bd
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (λ w hw ↦ hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (j6:d≤1/4) (y1:K*d≤ c/2) (hz:1≤ z.re)
   (hf:∀ w∈ closedBall z (d/P^2),AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z (d/P^2),‖deriv f w‖≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have s4:0 < P:=by linarith
 have r9:d/P^2≤1/4:=by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans j6
 have bd:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
   calc
     _ = (K*d)*W/P:=by field_simp
     _≤(c/2)*W/P:=divRight_le (mulR_le y1 hW.le) s4.le
     _ = _:=by ring
 have hh:=logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) r9
   (by positivity:0 < c*W/P) (by positivity:0≤ K*W*P) hz hf hb hl bd
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1≤σ) (c4:σ≤2)
   (hP:1≤ P) (hd:0≤ d) (j6:d≤1/4) (uc:d≤η/4)
   {w:ℂ} (hw:w∈ closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤ w.re ∧ ‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (one_le_pow₀ hP)
 have g2:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have i1:=QF (((σ:ℂ)+I*t)-w)
 simp [sub_re,add_re,mul_re,I_re,I_im,Z6]
 at i1
 have a4:=Qo (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at a4
 have oa:=ZM ((σ:ℂ)+I*t)
 simp [add_re,add_im,mul_re,mul_im,I_re,I_im,Qh (by linarith:0≤σ)]
 at oa
 constructor <;> linarith [Qg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have b7:ε≤1:=by
   dsimp [ε]
   apply (Ze (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (XA n)
   linarith
 obtain ⟨c,hc,hl⟩:=nonprincipal_strip_lower hε b7
 obtain ⟨K₀,o3,hb⟩:=LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have j6:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dx:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have y1:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ j2 hχ σ t hσ c4
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; nlinarith [Qc (α:=ℝ) q,Qg t]
 have d8:0 < X:=by linarith
 have hP:1≤ P:=QB hX hε.le
 have g6:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:=by
   have h:=hl q χ j2 hχ σ t hσ c4
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,Q9 d8.le,div_eq_mul_inv] using h
 have a6:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤ K*1*P:=by
   intro w hw
   obtain ⟨i1,a4⟩:=near_strip_geometry hσ c4 hP hd.le j6 dx hw
   have h:=hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
     dsimp [X]
     nlinarith [Qe (show (0:ℝ)≤ q+2 by positivity) (Q6.mpr a4)]
   calc
     _≤ K₀*((q+2)*(‖w‖+2))^ε:=h
     _≤ K₀*(3*X)^ε:=mulL_le (QG (by positivity) hn hε.le) o3.le
     _ = K*1*P:=by rw [QV (by norm_num) d8.le]; dsimp [K,P]; ring
 have hh:=logRiesz_power_bound n hP zero_lt_one hc hK hd j6 y1 (by simpa using hσ)
   (λ w _ ↦ (differentiable_LFunction hχ).analyticAt w) a6 g6
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a9:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast d8.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a9] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [QV (by positivity) (by positivity),Q9 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←Qq (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def rieszKernel:ℝ → ℂ:= (Ioc 0 1).indicator (λ t ↦ 1-(t:ℂ))
lemma hasMellin_rieszKernel (hs:0<s.re) :
   HasMellin rieszKernel s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(λ t:ℝ ↦ (Ioc 0 1).indicator (λ _:ℝ ↦ (1:ℂ)) t-
     (Ioc 0 1).indicator (λ t:ℝ ↦ (t:ℂ)^(1:ℂ)) t)=rieszKernel:=by
   ext t
   by_cases ht:t∈ Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
 rw [he] at hh
 have i0:s≠0:=by intro h; simp [h] at hs
 have b8:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have gb:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp; ring
 rwa [gb] at hh
lemma rieszKernel_eq_max (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):=by
 by_cases e3:x≤1
 · simp [rieszKernel,Set.mem_Ioc,hx,e3]
 · simp [rieszKernel,Set.mem_Ioc,hx,e3,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt (hx:0<x):ContinuousAt rieszKernel x:=by
 have he:rieszKernel =ᶠ[𝓝 x] (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)):=by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:=hs.trans (QF s)
 have hb:1≤‖s+1‖:=by have h:=QF (s+1); simp at h; linarith
 have qi:=QO s
 have qa:|s.im|≤‖s+1‖:=by simpa using QO (s+1)
 have hp:=Qr ha hb
 have tm:s.im^2≤‖s‖*‖s+1‖:=by simpa only [←sq,sq_abs] using mul_le_mul qi qa (Qg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable (hσ:1≤σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/(s*(s+1))) σ:=by
 have c1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have js (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (c1 t) (js t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (λ s:ℂ ↦ 1/(s*(s+1))) x=rieszKernel x:=by
 have gu:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
   (hasMellin_rieszKernel (by simpa using gu)).2
 have hF:VerticalIntegrable (mellin rieszKernel) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using gu)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have b7:ε≤1:=by
   dsimp [ε]
   apply (Ze (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (XA n)
   linarith
 obtain ⟨c,hc,hl⟩:=principal_strip_lower hε b7
 obtain ⟨K₀,o3,hb⟩:=principal_deriv_growth hε b7
 let K:=3*K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have j6:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dx:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have y1:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ c4
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; linarith [Qg t]
 have d8:0 < X:=by linarith
 have hP:1≤ P:=QB hX hε.le
 have g6:c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:=hl σ t hσ c4
 have a6:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (poleRemovedL (1:DirChar 1)) w‖≤ K*(|t|+2)*P:=by
   intro w hw
   obtain ⟨i1,a4⟩:=near_strip_geometry hσ c4 hP hd.le j6 dx hw
   have h:=hb w i1
   calc
     _≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
     _≤ K₀*(3*X)*(3*X)^ε:=by gcongr
     _ = K*(|t|+2)*P:=by rw [QV (by norm_num) d8.le]; dsimp [K,P,X]; ring
 have hh:=logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd j6 y1 (by simpa using hσ)
   (λ w _ ↦ (poleRemovedL_diff (1:DirChar 1)).analyticAt w) a6 g6
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a9:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast d8.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a9] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [Q9 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←Qq (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma prim_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,je,h₀⟩:=nonprincipal_logRiesz_bound n
 obtain ⟨D₁,ul,h₁⟩:=principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le je (le_max_left _ _),?_⟩
 intro q _ χ j2 σ t hσ c4
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=QB (by linarith [Qc (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have f6:q=1:=by simpa [DirichletCharacter.IsPrimitive,ZV] using j2.symm
   subst q
   have ao:1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [cast_one] using hq
   have hb:=h₁ σ t hσ c4
   apply hb.trans
   have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
     calc
       D₁≤ max D₀ D₁:=le_max_right _ _
       _≤_:=X8 (le_trans je.le (le_max_left _ _)) ao
   simpa only [cast_one] using mulR_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:=h₀ q χ j2 hχ σ t hσ c4
   simp only [poleRemovedL,hχ,ite_false]
   apply hb.trans
   exact mulR_le (mulR_le (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analytAt (χ:DirChar q)
   {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s:=by
 have h₀:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:=by
   intro h
   have hh:=congrArg Complex.re h
   simp at hh
   linarith
 exact (primeLogDerivativeRegular_analytAt χ (poleRemovedL_ne_zero χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analytAt_iteratedDeriv_local {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (λ t:ℝ ↦ f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (λ t:ℝ ↦ (t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (λ t:ℝ ↦ f (z+a*t)) =
     λ t:ℝ ↦ a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (λ t:ℝ ↦ z+a*t) a t:=by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((analytAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [W3,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def decayMajorant (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:=by
 change Integrable (λ t:ℝ ↦ (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*decayMajorant t):Integrable g:=by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (XU hb)
lemma int_norm_le_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*decayMajorant t) :
   ∫ t,‖g t‖≤ M*(∫ t,decayMajorant t):=by
 rw [←integral_const_mul]
 exact integral_mono (integrable_of_decay_bound hg hb).norm
   (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤ M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (λ n _ ↦ hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have c9:=hn.trans hb
 rw [he,norm_smul,norm_pow] at c9
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by simp [norm_real,norm_eq_absR,Qp Ww]
 simp only [Complex.ofReal_neg] at c9
 rw [hc] at c9
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have a9:|u|^n≤(2*Real.pi*|u|)^n:=by
   gcongr
   exact XG hu.le hπ
 nlinarith [mulR_le a9 (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (λ s ↦ a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (λ s ↦ LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [Qk hn]
 have hi:=rieszKernel_mellinInv hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,X5 hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Qc n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [norm_mul,norm_div,norm_one,Q0 hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summ (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (λ n:ℕ ↦ ∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have n8 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (λ t:ℝ ↦ ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
   have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):=by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (λ t ↦ mul_ne_zero (hz t) (n8 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (λ _t:ℝ ↦ (0:ℂ)))
   · simp only [X5 hn]
     apply W6.div
     · exact (show Continuous (λ t:ℝ ↦ (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (Zr.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Zr.mpr hn))
 have a4 (n:ℕ):Integrable (λ t:ℝ ↦ ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨λ n ↦ (integrable_norm_iff (hc n).aestronglyMeasurable).mp (a4 n),?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=riesz_inverse_integrand_summ hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←Xw]
 rw [←he,←Xw]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:=by
 classical
 rw [XK (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨c8,o0⟩:=memIocF.mp hn
   have jv:(0:ℝ)<n:=by exact_mod_cast c8
   have jq:= (Xl hx.le).mp o0
   have df:=mul_pos jv (QH.mpr hx)
   have aw:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact (Ze hx).mpr jq
   rw [Qk (by omega:n≠0),rieszKernel,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈ Ioc (0:ℝ) 1 from ⟨df,aw⟩)]
   push_cast
   ring
 · intro n hn
   by_cases c8:n=0
   · simp [c8]
   have o0:x<(n:ℝ):=by
     have z2:¬n≤⌊x⌋₊:=by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN c8,h⟩)
     exact lt_of_not_ge (λ h ↦ z2 ((Xl hx.le).mpr h))
   have aw:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using o0))
   rw [Qk c8,rieszKernel,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from λ h ↦ aw h.2),mul_zero]
lemma rieszSum_mellinInv (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:=by
 rw [mellinInv_LSeries_riesz hσ (QH.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
def poleRieszKernel (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):=by
 have h₀:=hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:=hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have cl:=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul rieszKernel s (-1)
 have hh:=hasMellin_sub cl h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have g0:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at g0
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):=by
   have i0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
   have b8:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   have r8:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [i0,b8,r8]
   ring
 rw [he] at g0
 change HasMellin (λ t:ℝ ↦ (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
 simpa only [smul_eq_mul] using g0
lemma poleRieszKernel_continuousAt (hy:0<y) :
   ContinuousAt poleRieszKernel y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [XV]
 have hr:ContinuousAt (λ t:ℝ ↦ (t:ℂ)) y:=continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable (hσ:1<σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
   · intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
   W6.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:=by simpa using QF ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=Zw (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulR_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv (hσ:1<σ) (hy:0<y) :
   mellinInv σ (λ s:ℂ ↦ 1/((s-1)*s*(s+1))) y=poleRieszKernel y:=by
 have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
   (hasMellin_poleRieszKernel (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin poleRieszKernel) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact poleRiesz_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ poleRieszKernel hy
   (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
 simp only [mellinInv,hm]
lemma poleRieszKernel_inv (hx:1≤ x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have c7:0<x:=by linarith
 have hy:=QH.mpr c7
 have ia:= (Ze c7).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [XV,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:=ofReal_ne_zero.mpr c7.ne'
 field_simp
 ring
lemma mellinInv_integrable (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [norm_mul,Q0 hy,neg_re,add_re,mul_re,I_re,I_im]
lemma mellinInv_add_of_verticalIntegrable (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (λ s ↦ f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (mellinInv_integrable hy hf) (mellinInv_integrable hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def logRieszVertical (χ:DirChar q)
   (σ t:ℝ):ℂ:=logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 convert vertical_contDiff h using 1
 ext t
 dsimp [logRieszVertical]
 congr 1
 ring
lemma logRieszVertical_iteratedDeriv (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (logRieszVertical χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 have he:logRieszVertical χ σ=(λ t:ℝ ↦ logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
   ext t
   dsimp [logRieszVertical]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:=by
 obtain ⟨D,hD,hb⟩:=prim_logRiesz_bound n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ c4
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [Qp Ww]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ decayMajorant t:=by
   dsimp [decayMajorant]
   apply QP (by positivity)
   · rw [abs_mul,abs_mul,Qp Ww]
     norm_num
     nlinarith [Qg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
     mulL_le (hb q χ hp σ (2*π*t) hσ c4) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):=by gcongr
   _ = _:=by ring
lemma logRieszVertical_integrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c4:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):=by
 obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ c4)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n:=by
 obtain ⟨D,hD,hb⟩:=logRieszVertical_bound n
 let J:ℝ:= ∫ t,decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ c4 hx
 have c7:0<x:=by linarith
 have a5:=log_posR hx
 have hi:=logRieszVertical_integrable χ hp hσ c4
 have hg:=logRieszVertical_contDiff χ hσ
 have o1:=
   int_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ c4)
 have hf:=fourierInv_decay hg hi n o1 (u:=lnR x) (by rwa [Qp a5])
 rw [mellinInv_eq_fourierInv σ _ (QH.mpr c7),norm_smul,
   Q0 (QH.mpr c7)]
 have he:-(lnR (1/x))=lnR x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (lnR x)‖≤_
 rw [one_div,Real.inv_rpow c7.le,←Q9 c7.le,neg_neg]
 have hJ:J ≤ |J|+1:=by linarith [XM J]
 have f4:0≤ D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|lnR x|^n):=mulL_le hf (by positivity)
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(lnR x)^n):=by
     rw [Qp a5]
     gcongr
   _ = _:=by ring
open Complex Real Set MeasureTheory Filter Topology
def primeCoeffs {q:ℕ} (χ:DirChar q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def charMain {q:ℕ} (χ:DirChar q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma charMain_norm_le {q:ℕ} (χ:DirChar q):‖charMain χ‖≤1:=by
 unfold charMain
 split_ifs <;> norm_num
lemma primeCoeffs_summ {q:ℕ} (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (primeCoeffs χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoeffs_norm_le (χ:DirChar q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤ lnR n:=by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_absR,
   Qh vonMangoldt_nonneg]
 exact (Zc vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (poleRemovedL χ) s+charMain χ*(1/((s-1)*s*(s+1))):=by
 have he:=primeLogDerivativeRegular_eq χ hs
 change primeLogDerivativeRegular χ s=LSeries (primeCoeffs χ) s-_ at he
 have a5:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):=rfl
 have i0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have b8:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have r8:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 rw [a5,he,charMain]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c4:σ≤2) :
   VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:=by
 have hπ:(2*π:ℝ)≠0:=by positivity
 have hi:= (logRieszVertical_integrable χ hp hσ c4 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(λ t:ℝ ↦ logRieszVertical χ σ ((2*π)⁻¹*t))=
     (λ t:ℝ ↦ logRiesz (poleRemovedL χ) (σ+t*I)):=by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (c4:σ≤2) (hx:0<x) :
   mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
     rieszSum (primeCoeffs χ) x-charMain χ*poleRieszKernel (1/x):=by
 have he:rieszSum (primeCoeffs χ) x=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*poleRieszKernel (1/x):=by
   rw [←rieszSum_mellinInv hσ.le hx _ (primeCoeffs_summ χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (λ s ↦ logRiesz (poleRemovedL χ) s+
         charMain χ*(1/((s-1)*s*(s+1)))) (1/x):=by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [primeRiesz_identity χ (by simpa using hσ)]
     _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
         mellinInv σ (λ s ↦ charMain χ*(1/((s-1)*s*(s+1)))) (1/x):=
       mellinInv_add_of_verticalIntegrable (QH.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le c4) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _ = _:=by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (QH.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ c4 hx
 have he:=primeRiesz_mellinInv χ hp hσ c4 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have h6:rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*((-1+1/(2*x):ℝ):ℂ):=by
   push_cast at he ⊢
   linear_combination -he
 rw [h6]
 apply (Qo _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le c4 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:=by
   rw [QJ]
   have c7:0<x:=by linarith
   have m2:0≤1/(2*x):=by positivity
   have al:1/(2*x)≤1:= (Ze (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (charMain_norm_le χ) ht (Qg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def wtedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma wtedPrefix_difference (hh:0≤ h) (a:ℕ → ℂ) :
   wtedPrefix a (x+h)-wtedPrefix a x=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have e2:⌊x⌋₊≤⌊x+h⌋₊:=QD (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:=by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):=by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold wtedPrefix
 rw [he,W9 hd]
 have hs:(∑ n∈ IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma wtedPrefix_tail_bound {x h L:ℝ} (hx:0≤ x) (hh:0≤ h) (hL:0≤ L)
   (a:ℕ → ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L) :
   ‖∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have e2:⌊x⌋₊≤⌊x+h⌋₊:=QD (by linarith)
 have hn (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤ x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤ h:=by
   obtain ⟨h₁,h₂⟩:=memIocF.mp hn
   have d3:x<(n:ℝ):=by
     have c9:(⌊x⌋₊:ℝ)+1≤ n:=by exact_mod_cast h₁
     linarith [Qx x]
   have u4:(n:ℝ)≤ x+h:= (Xl (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
   rw [Nat.card_Ioc,cast_subN e2]
   have d3:=Qx x
   have u4:=Q4 (by linarith:0≤ x+h)
   linarith
 calc
   _≤∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=QA _ _
   _≤∑ _n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
     apply Qf
     intro n c9
     rw [norm_mul,norm_real,norm_eq_absR,Qh (hn n c9).1]
     exact mul_le_mul (hn n c9).2 (ha n c9) (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
   _≤_:=mulR_le hc (Qe hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0≤ x) (hh:0<h) (hL:0≤ L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L) :
   ‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖wtedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖wtedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:= ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=wtedPrefix a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
   have hd:=wtedPrefix_difference (x:=x) hh.le a
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
   calc
     _ = ‖(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by rw [norm_mul,norm_real,norm_eq_absR,Qp hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
       (Qo _ _).trans (add_le_add (QE _ _) Qz)
     _≤_:=by
       have hT:=wtedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by simp [norm_pow,norm_real,norm_eq_absR,Qp hh]
       rw [hδ]
       exact add_le_add (add_le_add (QE _ _) hT) Qz
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma wtedPrefix_eq_mul_rieszSum (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   wtedPrefix a x=(x:ℂ)*rieszSum a x:=by
 unfold wtedPrefix rieszSum
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have c7:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log (hx:1<x) :
   x^(1+1/lnR x)=Real.exp 1*x:=by
 have c7:0<x:=by linarith
 have a5:= (log_posR hx).ne'
 rw [Qq c7,rpow_one,Zp c7]
 rw [mul_one_div_cancel a5]
 ring
lemma primeWted_error_bound (a:ℝ) :
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤ lnR x →
       ‖wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have c7:0<x:=by linarith
 have a5:=log_posR hx
 have hσ:1<1+1/lnR x:=by linarith [QH.mpr a5]
 have c4:1+1/lnR x≤2:=by
   have:1/lnR x≤1:= (Ze a5).mpr hL
   linarith
 have he:wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2):=by
   rw [wtedPrefix_eq_mul_rieszSum _ c7]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,Qp c7]
 calc
   _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/lnR x)/(lnR x)^⌈a⌉₊+1):=
     mulL_le (hb q χ hp _ x hσ c4 hx) c7.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-(⌈a⌉₊:ℝ))+x:=by
     rw [rpow_one_add_inv_log hx,Q9 a5.le,rpow_natCast]
     ring
   _≤_:=by
     have hn:=ZS a
     gcongr
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma primeCharError_log_bound (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ.IsPrimitive →
     ∀ x:ℝ,2≤ x → 1≤ lnR x → (lnR x)^(2*A+2)≤ x →
       (q:ℝ)≤(lnR x)^B →
       ‖primeCharError x χ‖≤ M*x*(lnR x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=primeWted_error_bound (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL b5 hq
 let L:=lnR x
 let K:=A+2
 let a:=B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have c7:0<x:=by linarith
 have e3:1<x:=by linarith
 have b9:0<L:=lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:=by dsimp [K]; linarith
 have ha:0<a:=by dsimp [a]; linarith
 have io:0<L^K:=Qs b9 _
 have dq:0<h:=div_pos c7 io
 have rr:1≤ L^K:=QB hL hK.le
 have ty:h≤ x:= (div_le_self c7.le rr)
 have rp:L^K≤ x:=by
   apply (Qb hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact b5
 have ua:1≤ h:= (le_div_iff₀ io).mpr (by simpa using rp)
 have mf:x≤ x+h:=by linarith
 have hy:1<x+h:=by linarith
 have mh:x+h≤2*x:=by linarith
 have x9:L≤ lnR (x+h):=Qu c7 mf
 have ks:1≤ lnR (x+h):=hL.trans x9
 have kr:lnR (x+h)≤2*L:=by
   calc
     _≤ lnR (x^2):=Qu (by linarith) (by nlinarith)
     _ = _:=by rw [log_powR]; rfl
 have i9:0≤ Q:=by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:=by
   have nq:1≤(q:ℝ)+2:=by have:=Qc (α:=ℝ) q; linarith
   have rz:Q≤(q:ℝ)+2:=by
     simpa only [rpow_one] using
       Qb nq (show (1/2:ℝ)≤1 by norm_num)
   have ex:1≤ L^B:=QB hL hB.le
   linarith
 let E (y:ℝ):= ‖wtedPrefix (primeCoeffs χ) y-charMain χ*(y:ℂ)^2/2‖
 have uj:E x≤ D*Q*x^2*L^(-a)+x:=hb q χ hp x e3 hL
 have ui:E  (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
   calc
     _≤ D*Q*(x+h)^2*(lnR (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy ks
     _≤ D*Q*(2*x)^2*L^(-a)+2*x:=by
       apply add_le_add _ mh
       apply mul_le_mul _ (QP b9 x9 (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:=by ring
 have i7 (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:=by
   have c8:0<(n:ℝ):=by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have o0:(n:ℝ)≤ x+h:= (Xl (by linarith:0≤ x+h)).mp (memIocF.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((Qu c8 o0).trans kr)
 have d4:primeCharError x χ=
     (∑ n∈ IocF 0 ⌊x⌋₊,primeCoeffs χ n)-charMain χ*(x:ℂ):=by
   classical
   simp only [primeCharError,primeCharPrefix,primeCoeffs,charMain]
   split_ifs <;> simp
 rw [d4]
 have hu:=prefix_unsmoothing c7.le dq (show 0≤2*L by positivity)
   (primeCoeffs χ) (charMain χ) i7
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2 at hu
 have hδ:‖charMain χ‖*h/2≤ h:=by
   have:=mulR_le (charMain_norm_le χ) dq.le
   linarith
 have d7:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have i6:(E   (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
       apply divRight_le _ dq.le
       linarith
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
     _ = 15*D*x*L^(-A)+3*L^K:=by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):=by
         rw [←Qq b9,←Qq b9]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:=by
       have ht:L^K≤ x*L^(-A):=by
         calc
           _ = L^(2*A+2)*L^(-A):=by rw [←Qq b9]; congr 1; dsimp [K]; ring
           _≤_:=mulR_le b5 (by positivity)
       nlinarith [ht]
 have a7:h≤ x*L^(-A):=by
   dsimp [h]
   rw [div_eq_mul_inv,←Q9 b9.le]
   exact mulL_le
     (Qb hL (show -K≤-A by dsimp [K]; linarith)) c7.le
 have p5:4*h*L≤4*x*L^(-A):=by
   calc
     _ = 4*x*L^(1-K):=by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub b9,rpow_one]
       ring
     _≤_:=mulL_le
       (Qb hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2:=hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
     add_le_add (add_le_add i6 (d7.trans p5)) (hδ.trans a7)
   _ = _:=by ring
lemma siegelWalfisz:SiegelWalfisz:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=primeCharError_log_bound A B hA hB
 have du:∀ᶠ x:ℝ in atTop,2≤ x ∧ 1≤ lnR x ∧ (lnR x)^(2*A+2)≤ x:=by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx az hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact Qu (Real.exp_pos _) az
 obtain ⟨x₀,ib⟩:=eventually_atTop.mp du
 refine ⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd gf χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨mn,a5,b5⟩:=ib x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x mn a5 b5 gf
lemma bombieriVinogradov:BombieriVinogradov:=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma classError (hx:2≤ x) {q c:ℕ} (hc:c < q)
   (a1:c.Coprime q) :
   |(∑ p∈(range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c),lnR p) -
       x/q.totient|≤(endptError x q:ℝ)+2*√x*lnR x:=by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (λ n ↦ n % q = c)
 let P:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c)
 have hP:s.filter Nat.Prime = P:=by
   ext n
   simp [s,P]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have b1:∑ n∈ s.filter Nat.Prime,mangoldt n =
     ∑ p∈ P,lnR p:=by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (Qa.mp hp).2.1
 let D:= ∑ n∈ s.filter (λ n ↦ ¬ n.Prime),mangoldt n
 have hD:D≤2*√x*lnR x:=by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact Qd
     (λ n hn ↦ Qa.mpr ⟨(Qa.mp (Qa.mp hn).1).1,(Qa.mp hn).2⟩)
     (λ n _ _ ↦ vonMangoldt_nonneg)
 have jf:0≤ D:=sum_nonneg λ n _ ↦ vonMangoldt_nonneg
 have e1:(∑ p∈ P,lnR p)+D =
     residuePrefix mangoldt ⌊x⌋₊ q c:=by
   rw [← b1]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have y7:|residuePrefix   mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (endptError x q:ℝ):=by
   have h:=ZB (f:=fun r => if Nat.Coprime r q then
     NNReal.mk |residuePrefix mangoldt ⌊x⌋₊ q r-x/q.totient|
       (Qg _) else 0) (mem_range.mpr hc)
   simpa only [Qv a1,NNReal.coe_mk,endptError] using QR.mpr h
 rw [QJ] at y7 ⊢
 constructor <;> linarith only [y7.1,y7.2,e1,hD,jf]
end PrimeCluster
namespace PrimeCluster
open Finset Real Filter
lemma bounded_range {X A B:ℝ} (hX:3≤ X) (hA:0<A) (hB:0≤ B) :
   ∃ C:ℝ,0≤ C ∧ ∀ x:ℝ,2≤ x → x≤ X → ∀ a:ℕ→ℕ,
     (∑ q∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤ C*x/(log x)^A:=by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:=by linarith
 have l2:0<log 2:=log_pos (by norm_num)
 have lX:0<log X:=log_pos (by linarith)
 have T0:0≤ T:=by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx ai a
 have xp:0<x:=by linarith
 have lx:0<log x:=log_pos (by linarith)
 have lp:=Qs lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤ K:=QD (div_le_div₀ (Qt _)
   (sqrt_le_sqrt ai) (Qs l2 B)
   (QG l2.le (Qu (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)).card ≤ ⌊X⌋₊+1:=
   (Zz _ _).trans (by simpa using add_le_add_rightN (QD ai) 1)
 have each (q:ℕ) (hq:q∈ Icc 1 Q) :
     |∑ p∈(range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q),
       log p-x/(totient q:ℝ)|≤ T:=by
   let S:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)
   have su:(∑ p∈ S,log p)≤((⌊X⌋₊:ℝ)+1)*X:=by
     calc _≤∑ p∈ S,X:=by
            apply Qf; intro p hp
            have pp:= (Qa.mp hp).2.1
            have pn:=mem_range.mp (Qa.mp hp).1
            have le:(p:ℝ)≤ x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (Q4 xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans ai)
          _≤_:=by
            rw [sum_const,nsmul_eq_mul]
            exact mulR_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p∈ S,log p:=sum_nonneg (λ p hp ↦
     log_nonneg (by exact_mod_cast (Qa.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):=by exact_mod_cast Q3.mpr (mem_Icc.mp hq).1
   have dv:=div_le_self xp.le tq
   change |(∑ p∈ S,log p)-x/(totient q:ℝ)|≤ T
   dsimp only [T]
   rw [QJ]
   constructor <;> nlinarith [Qw xp.le (by positivity:(0:ℝ)≤ totient q),
     Qe (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈ Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
     (λ p ↦ p.Prime ∧ p%q=a q%q),log p-x/(totient q:ℝ)|)≤ K*T:=by
   calc _≤∑ _q∈ Icc 1 Q,T:=Qf each
        _≤_:=by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _≤ K*T*(log X)^A:=mul_le_mul est (QG lx.le (Qu xp ai) hA.le) lp.le (by positivity)
      _≤_:=X8 (by positivity) (by linarith)
end PrimeCluster
namespace PrimeCluster
open OAI.LargePrimeGaps Finset Real Filter
lemma primeBV (hbv:BombieriVinogradov) :
   ∀ A:ℝ,0 < A → ∃ B C:ℝ,∀ x:ℝ,2≤ x → ∀ a:ℕ → ℕ,
     (∀ q,(a q).Coprime q) →
     (∑ q∈ Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = a q % q),
         log p-x/q.totient|)≤ C*x/(log x)^A:=by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:=hbv A hA
 let B:=max b (A+1)
 let T:=max (max X (exp 1)) 3
 have hT:3≤ T:=le_max_right _ _
 obtain ⟨D,hD,small⟩:=bounded_range hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have c7:0 < x:=by linarith
 have hl:0 < log x:=log_pos (by linarith)
 by_cases cg:x≤ T
 · exact (small x hx cg a).trans (by gcongr; exact le_max_left _ _)
 have qm:X≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have pk:exp 1≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have iv:1≤ log x:= (le_log_iff_exp_le c7).mpr (pk.trans (le_of_not_ge cg))
 let Q:= ⌊√x/log x^B⌋₊
 have rb:(Q:ℝ) ≤ √x/log x^B:=Q4 (by positivity)
 have hB:log x^b≤ log x^B:=Qb iv (le_max_left _ _)
 have jh:log x^(A+1)≤ log x^B:=Qb iv (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:=by
   rw [← sqrt_eq_rpow,Q9 hl.le,← div_eq_mul_inv]
   exact QD (divLeft_le (Qt _) (Qs hl _) hB)
 have i6:=h x (qm.trans (le_of_not_ge cg))
 conv_rhs at i6 => rw [Q9 hl.le,← div_eq_mul_inv]
 have f9:(∑ q∈ Icc 1 Q,(endptError x q:ℝ))≤ M*x/log x^A:=by
   refine le_trans ?_ i6
   exact Qd (Icc_subset_Icc_right hQ) (λ _ _ _ ↦ W2 _)
 have rc:(Q:ℝ)*(log x^A*log x) ≤ √x:=by
   have hq:= (le_div_iff₀ (Qs hl B)).mp rb
   rw [Qq hl,rpow_one] at jh
   exact (mulL_le jh (Qc _)).trans hq
 have v3:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:=by
   apply (le_div_iff₀ (Qs hl A)).mpr
   nlinarith only [mulR_le rc (Qt x),QI c7.le]
 calc
   _≤∑ q∈ Icc 1 Q,((endptError x q:ℝ)+2*√x*log x):=by
     apply Qf
     intro q hq
     exact classError hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _ = (∑ q∈ Icc 1 Q,(endptError x q:ℝ))+Q*(2*√x*log x):=by simp [sum_add_distrib]
   _≤ M*x/log x^A+2*x/log x^A:=add_le_add f9 v3
   _≤_:=by rw [← add_div,← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster
namespace PrimeCluster
def PrimeClusters:Prop:=
  ∀ r:ℕ,∃ k:ℕ,∀ (H:Finset ℕ) (M b:ℕ),k≤ H.card → 0 < M →
    (∀ p,p.Prime → ∃ x,∀ a∈ H,¬ p∣ M * x + b + a) →
    ∀ N:ℕ,∃ x,N < x ∧ r≤(H.filter λ a ↦ (M * x + b + a).Prime).card
end PrimeCluster
namespace MaynardH2
open scoped BigOperators
lemma sum_inv_sq_bounds (B:ℕ) (hB:1≤ B) :
   1≤∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):=by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1≤ m+1:=by omega
     obtain ⟨d3,e8⟩:=ih hm
     rw [Z3]
     constructor
     · have m7:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:=by positivity
       linarith
     · have m4:(1:ℝ)/((m+1+1:ℕ):ℝ)^2    ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):=by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):=by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):=by positivity
         have e4:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):=by
           field_simp
           push_cast
           ring
         rw [e4,one_div_le_one_div (by positivity) (by positivity)]
         have d1:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):=by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith
lemma pi_sum_wt_factor (hL:1≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
     ∏ i∈ univF.erase m,w i (a i) =
   ∏ i∈ univF.erase m,∑ b:Fin L,w i b:=by
 let S:Finset (Fin k):=univF.erase m
 have b4:∏    i∈ S,∑ b:Fin L,w i b =
     ∑ f∈(univF:Finset (Fin k → Fin L)).filter (λ f ↦ f m = ⟨0,hL⟩),
       ∏ i∈ S,w i (f i):=by
   rw [Finset.prod_sum]
   symm
   refine WA
     (λ f ↦ λ i _ ↦ f i)
     (λ g ↦ λ i ↦ if hi:i∈ S then g i hi else ⟨0,hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (λ i _ ↦ mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _,by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i∈ S
     · simp [hi]
     · have f3:i = m:=by
         by_contra c1
         exact hi (mem_eraseF.mpr ⟨c1,mem_univF i⟩)
       subst f3
       simp [hi,hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (λ i ↦ w i (f i))).symm
 exact b4.symm
lemma maynard_wts_from_params (M_target:ℝ) (B k L:ℕ)
   (fd:4≤ B) (os:k = 4*B)
   (x7:8*max M_target 0+16 < ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ))
   (ew:L     = ceil (2*(k:ℝ) *
     ((∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 have ru:1≤ B:=by omega
 set S0:ℝ:= ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2 with bz
 set S1:ℝ:= ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ) with bv
 have n2:=sum_inv_sq_bounds B ru
 have qt:1≤ S0:=n2.1
 have qs:S0 < 2:=by
   have d2:(0:ℝ) < 1/(B:ℝ):=by positivity
   linarith [n2.2]
 have kn:16 < S1:=by
   have:0≤ max M_target 0:=le_max_right _ _
   linarith
 set mu:ℝ:=S1/S0 with s0
 have kx:8 < mu:=by
   rw [s0,lt_div_iff₀ (by linarith)]
   linarith
 have ky:1≤ mu:=by linarith
 have ax:1≤ k:=by omega
 have gs:L = ceil (2*(k:ℝ)*mu)+B:=ew
 have u0:2*(k:ℝ)*mu≤((L-B:ℕ):ℝ):=by
   have b2:L-B = ceil (2*(k:ℝ)*mu):=by omega
   rw [b2]
   exact ZS _
 have kz:k      < L:=by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:=by
     have o6:(0:ℝ) < (k:ℝ):=by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu≤(L:ℝ):=by
     calc 2*(k:ℝ)*mu≤(ceil (2*(k:ℝ)*mu):ℝ):=ZS _
       _≤(L:ℝ):=by
         have d1:ceil (2*(k:ℝ)*mu)≤ L:=by omega
         exact_mod_cast d1
   exact_mod_cast lt_of_lt_of_le h1 h2
 have b3:1≤ L:=by omega
 have um:B≤ L:=by omega
 have gr:(L:ℝ)≤4*(k:ℝ)*mu:=by
   have gj:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1:=
     ZI (by positivity)
   have rl:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):=by rw [gs]; push_cast; ring
   have sc:(k:ℝ) = 4*(B:ℝ):=by rw [os]; push_cast; ring
   have se:(4:ℝ)≤(B:ℝ):=by exact_mod_cast fd
   nlinarith
 let g:Fin L → ℝ:=fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have w6:∀ a,0≤ g a:=by
   intro a; dsimp [g]; split_ifs <;> positivity
 have i4:∑        b:Fin L,(g b)^2 = S0:=by
   calc ∑ b:Fin L,(g b)^2
       = ∑ j∈ rangeF L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:=by
           rw [Qm (λ j ↦ (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (λ j _ ↦ ?_)
           split_ifs <;> ring
     _ = ∑ j∈(rangeF L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ)^2:=by rw [sum_filter]
     _ = S0:=by rw [bz]; congr 1; ext j; simp only [mem_filter,mem_rangeF]; omega
 have w5:∑     b:Fin L,g b = S1:=by
   calc ∑ b:Fin L,g b
       = ∑ j∈ rangeF L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0:=
           Qm (λ j ↦ if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j∈(rangeF L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ):=by rw [sum_filter]
     _ = S1:=by rw [bv]; congr 1; ext j; simp only [mem_filter,mem_rangeF]; omega
 have bq:∑      b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2 = S1:=by
   have h1:∀ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2 = g b:=by
     intro b; dsimp [g]; split_ifs
     · have c1:((b.val+1:ℕ):ℝ)≠0:=by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact w5
 have el:S0≠0:=by linarith
 have i8:S1 = mu*S0:=by rw [s0,div_mul_cancel₀ _ el]
 let c:(Fin k → Fin L) → ℝ:=fun a =>
   if ∑ i:Fin k,((a i).val+1)≤ L then ∏ i:Fin k,g (a i) else 0
 refine ⟨ax,b3,c,?_,?_,?_,?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact QK (λ i _ ↦ w6 (a i))
   · linarith
 · intro a ay
   dsimp [c]
   rw [Qk (not_le.mpr ay)]
 · let a0:Fin k → Fin L:=fun _ => ⟨0,b3⟩
   have q9:c a0 = 1:=by
     dsimp [c,a0]
     have b1:∑ _i:Fin k,(0+1) = k:=by simp
     rw [b1,Qv (by omega)]
     refine Wp (λ i _ ↦ ?_)
     dsimp [g]; rw [Qv (by omega)]; norm_num
   have pe:(c a0)^2≤∑ a:Fin k → Fin L,(c a)^2:=
     ZZ (f:=fun a => (c a)^2) (λ a _ ↦ Qi _) (mem_univF a0)
   rw [q9] at pe
   linarith
 · have gt:∑    a:Fin k → Fin L,(c a)^2≤ S0^k:=by
     calc ∑ a:Fin k → Fin L,(c a)^2
         ≤ ∑ a:Fin k → Fin L,∏ i:Fin k,(g (a i))^2:=by
             refine Qf (λ a _ ↦ ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2≠0)]
               exact QK (λ i _ ↦ Qi _)
       _ = ∏ _i:Fin k,∑ b:Fin L,(g b)^2:=by rw [prod_sumT]
       _ = S0^k:=by simp [i4]
   have ez:∀     m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,b3⟩),
         (∑ b:Fin L,c (update a m b))^2:=by
     intro m
     let Um:Finset (Fin k → Fin L):=
       (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,b3⟩)
     let Sm:Finset (Fin k):=univF.erase m
     have k8:Sm.card = k-1:=by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:=fun a => ∏ i∈ Sm,(g (a i))^2
     have o2:∀ a,0≤ W a:=fun a => QK (λ i _ ↦ Qi _)
     have ej:∑     a∈ Um,W a = S0^(k-1):=by
       calc ∑ a∈ Um,W a
           = ∏ _i∈ Sm,∑ b:Fin L,(g b)^2:=pi_sum_wt_factor b3 m (λ _ b ↦ (g b)^2)
         _ = S0^(k-1):=by simp [i4,k8]
     let Y:(Fin k → Fin L) → ℕ:=fun a => ∑ i∈ Sm,((a i).val+1)
     have o7:∀    a∈ Um,Y a≤ L-B →
         (∑ b:Fin L,c (update a m b))^2 = S1^2*W a:=by
       intro a _ ue
       have m1:∀    b:Fin L,c (update a m b) =
           g b*∏ i∈ Sm,g (a i):=by
         intro b
         by_cases hb:b.val < B
         · have bh:∑ i:Fin k,((update a m b i).val+1)≤ L:=by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have d4:∑ i∈ Sm,((update a m b i).val+1) = Y a:=by
               refine sum_congr rfl (λ i hi ↦ ?_)
               have c1:i≠ m:= (mem_eraseF.mp hi).1
               simp [QC c1]
             simp only [ZF]
             rw [d4]
             omega
           dsimp [c]
           rw [Qv bh,← Z4 _ _ (mem_univF m)]
           simp only [ZF]
           congr 1
           refine prod_congr rfl (λ i hi ↦ ?_)
           have c1:i≠ m:= (mem_eraseF.mp hi).1
           simp [QC c1]
         · have iw:g b = 0:=by dsimp [g]; rw [Qk hb]
           rw [iw,zero_mul]
           dsimp [c]
           split_ifs with d1
           · rw [← Z4 _ _ (mem_univF m)]
             simp [ZF,iw]
           · rfl
       simp_rw [m1]
       rw [← sum_mul,w5,mul_pow,← prod_pow]
     have aa:S1^2*∑       a∈ Um.filter (λ a ↦ Y a≤ L-B),W a ≤
         ∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=by
       rw [mul_sum]
       calc ∑ a∈ Um.filter (λ a ↦ Y a≤ L-B),S1^2*W a
           = ∑ a∈ Um.filter (λ a ↦ Y a≤ L-B),
               (∑ b:Fin L,c (update a m b))^2:=by
             refine sum_congr rfl (λ a ha ↦ ?_)
             rw [mem_filter] at ha
             exact (o7 a ha.1 ha.2).symm
         _≤∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=
             Qd                             (QT            _ _)
               (λ _ _ _ ↦ Qi _)
     -- Markov's inequality at twice the mean controls the discarded mass.
     have bo      (i:Fin k) (hi:i∈ Sm) :
         ∑ a∈ Um,(((a i).val+1:ℕ):ℝ)*W a = mu*S0^(k-1):=by
       let w (r:Fin k) (b:Fin L):=if r = i then ((b.val+1:ℕ):ℝ)*(g b)^2 else (g b)^2
       have split (a:Fin k → Fin L):(((a i).val+1:ℕ):ℝ)*W a = ∏ r∈ Sm,w r (a r):=by
         unfold W
         rw [← Z4 Sm _ hi,← Z4 Sm (λ r ↦ w r (a r)) hi]
         have rest:=prod_congr (s₁:=Sm.erase i) (s₂:=Sm.erase i) rfl
           (f:=fun r => w r (a r)) (g:=fun r => (g (a r))^2)
           (λ r hr ↦ by simp [w,(mem_eraseF.mp hr).1])
         rw [rest]; simp [w,mul_assoc]
       simp_rw [split]
       rw [pi_sum_wt_factor b3 m w,← Z4 Sm _ hi]
       have rest:(∏ r∈ Sm.erase i,∑ b,w r b) = S0^((Sm.erase i).card):=by
         rw [← prod_const]
         exact prod_congr rfl (λ r hr ↦ by simp [w,(mem_eraseF.mp hr).1,i4])
       rw [rest,Finset.card_erase_of_mem hi,k8]
       simp only [w,↓reduceIte,bq,i8]
       rw [mul_assoc,← pow_succ']
       congr 2
       omega
     have ef:∑   a∈ Um.filter (λ a ↦ ¬ Y a≤ L-B),W a≤(1/2:ℝ)*S0^(k-1):=by
       let bad:=Um.filter (λ a ↦ ¬ Y a≤ L-B)
       have o6:0 < (k:ℝ)*mu:=mul_pos (by positivity) (by linarith)
       have bound:(2*(k:ℝ)*mu)*(∑ a∈ bad,W a)≤(k:ℝ)*(mu*S0^(k-1)):=by
         rw [mul_sum]
         calc
           _≤∑ a∈ bad,(Y a:ℝ)*W a:=by
             apply Qf
             intro a ha
             have e6:L-B < Y a:=lt_of_not_ge (Qa.mp ha).2
             exact mulR_le (u0.trans (by exact_mod_cast e6.le)) (o2 a)
           _≤∑ a∈ Um,(Y a:ℝ)*W a:=Qd
             (QT _ _) (λ a _ _ ↦ Qe (Qc _) (o2 a))
           _ = ∑ i∈ Sm,∑ a∈ Um,(((a i).val+1:ℕ):ℝ)*W a:=by simp only [Y,Nat.cast_sum,sum_mul]; rw [QX]
           _ = ((k-1:ℕ):ℝ)*(mu*S0^(k-1)):=by rw [sum_congr rfl bo,sum_const,k8,nsmul_eq_mul]
           _≤_:=mulR_le (by exact_mod_cast Nat.sub_le k 1) (Qe (by linarith:0≤ mu) (Q5 (by linarith:0≤ S0) _))
       change (∑ a∈ bad,W a)≤_
       apply le_of_mul_le_mul_left (a:=2*(k:ℝ)*mu) _ (by linarith only [o6])
       linarith only [bound]
     have e1:∑ a∈ Um.filter (λ a ↦ Y a≤ L-B),W a +
         ∑ a∈ Um.filter (λ a ↦ ¬ Y a≤ L-B),W a = S0^(k-1):=by
       rw [Finset.sum_filter_add_sum_filter_not,ej]
     have z4:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a∈ Um.filter (λ a ↦ Y a≤ L-B),W a:=by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):=by ring
       _≤ S1^2*∑ a∈ Um.filter (λ a ↦ Y a≤ L-B),W a:=
           mulL_le z4 (Qi S1)
       _≤∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=aa
   have bi:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))      ≤
       ∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,b3⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k,((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
       _≤_:=Qf (λ m _ ↦ ez m)
   have bw:S0^k = S0*S0^(k-1):=by
     conv_lhs => rw [show k = (k-1)+1 by omega,pow_succ,mul_comm]
   have sw:M_target*(∑   a:Fin k → Fin L,(c a)^2)≤(max M_target 0)*S0^k:=by
     have ku:0≤∑ a:Fin k → Fin L,(c a)^2:=
       sum_nonneg (λ a _ ↦ Qi _)
     calc M_target*(∑ a:Fin k → Fin L,(c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L,(c a)^2):=
           mulR_le (le_max_left _ _) ku
       _≤(max M_target 0)*S0^k:=
           mulL_le gt (le_max_right _ _)
   have sp:(max   M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):=by
     have gq:(0:ℝ) < (L:ℝ):=cast_posN.mpr b3
     rw [ZK,lt_div_iff₀' gq]
     have ek:0 < S0^(k-1):=pow_pos (by linarith) (k-1)
     have o6:(0:ℝ) < (k:ℝ):=cast_posN.mpr ax
     have f4:0 < (k:ℝ)*mu*S0*S0^(k-1):=
       mul_pos (mul_pos (mul_pos o6 (by linarith)) (by linarith)) ek
     have kb:(L:ℝ)*((max   M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k):=
             mulR_le gr
               (Qe (le_max_right _ _) (Q5 (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):=by rw [bw]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1):=
             mul_lt_mul_of_pos_left (by linarith) f4
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [i8]; ring
     exact kb
   have sv:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)))   ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,b3⟩),
           (∑ b:Fin L,c (update a m b))^2:=
     mulL_le bi (one_div_nonneg.mpr (Qc L))
   linarith
lemma exists_maynard_wts (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 -- Only existence of a sufficiently large harmonic sum is required.
 have large:=Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8*max M_target 0+16)
 obtain ⟨B,fd,n0⟩:= ((Filter.eventually_ge_atTop (4:ℕ)).and large).exists
 have x7:8*max M_target 0+16 < ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ):=by
   simpa only [Nat.cast_add,Nat.cast_one] using n0
 let k:ℕ:=4*B
 let L:ℕ:=ceil (2*(k:ℝ) *
   ((∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨ax,b3,c,hc⟩:=maynard_wts_from_params M_target B k L fd rfl x7 rfl
 exact ⟨k,L,ax,b3,c,hc⟩
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def recip:ArithmeticFunction ℝ:=
 ⟨λ n ↦ (n:ℝ)⁻¹,by simp⟩
lemma recip_mul (a b:ℕ) :
   recip (a*b) = recip a*recip b:=by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul,mul_inv]
lemma recip_mult:recip.IsMultiplicative:=
 ⟨by simp [recip],λ {_ _} _ ↦ recip_mul _ _⟩
lemma recip_pmul_convolution (f g:ArithmeticFunction ℝ) :
   (f*g).pmul recip = f.pmul recip*g.pmul recip:=by
 ext n
 simp only [Zv,mul_apply,sum_mul]
 refine sum_congr rfl (λ x hx ↦ ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1,recip_mul]
 ring
def sqfreePhi (W:ℕ):ArithmeticFunction ℝ:=by
 classical
 exact ⟨λ n ↦ if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩
lemma sqfreePhi_mult (W:ℕ):(sqfreePhi W).IsMultiplicative:=by
 classical
 refine ⟨by simp [sqfreePhi],?_⟩
 intro a b c3
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):=by
   rw [Nat.squarefree_mul c3,Nat.coprime_mul_iff_left]
   tauto
 rw [Xj c3,cast_mul,mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [Qv (hc.mpr ⟨ha,hb⟩),Qv ha,Qv hb]
   · rw [Qk (λ h ↦ hb (hc.mp h).2),Qv ha,Qk hb,mul_zero]
 · rw [Qk (λ h ↦ ha (hc.mp h).1),Qk ha,zero_mul]
def phiCorr (W:ℕ):ArithmeticFunction ℝ:=
 ((μ:ArithmeticFunction ℝ).pmul recip)*sqfreePhi W
lemma phiCorr_mult (W:ℕ):(phiCorr W).IsMultiplicative:=
 (isMultiplicative_moebius.intCast.pmul recip_mult).mul (sqfreePhi_mult W)
lemma phiCorr_convolution (W:ℕ) :
   phiCorr W*recip = sqfreePhi W:=by
 have fi:(ζ:ArithmeticFunction ℝ).pmul recip = recip:=zeta_pmul _
 have k0:(1:ArithmeticFunction ℝ).pmul recip = 1:=by
   ext n
   rw [Zv]
   by_cases hn:n = 1 <;> simp [hn,one_apply,recip]
 have kc:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:=by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:=by rw [fi]
     _ = 1:=by rw [← recip_pmul_convolution,coe_moebius_mul_coe_zeta,k0]
 rw [phiCorr,mul_right_comm,kc,one_mul]
lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (ds:f 1 = 1) (hf:∀ j:ℕ,2≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):=by
 rw [mul_apply,Nat.sum_divisorsAntidiagonal (λ a b ↦ f a*g b),Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,ds,one_mul,Nat.div_one,zero_add]
 have b0:∑ j∈ rangeF k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:=by
   exact sum_eq_zero (λ j _ ↦ by rw [hf _ (by omega),zero_mul])
 rw [b0,zero_add,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma phiCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     sqfreePhi W (p^(k+1))-recip p*sqfreePhi W (p^k):=by
 unfold phiCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [Zv,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
   ring
 · rw [Zv]
   simp [recip]
 · intro j hj
   rw [Zv,intCoe_apply,moebius_apply_prime_pow hp (by omega),Qk (by omega),
     Int.cast_zero,zero_mul]
lemma sqfreePhi_one (W:ℕ):sqfreePhi W 1 = 1:=
 (sqfreePhi_mult W).1
lemma sqfreePhi_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   sqfreePhi W p = if p∣ W then 0 else ((p:ℝ)-1)⁻¹:=by
 classical
 unfold sqfreePhi
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Wx hp,cast_subN hp.one_le,cast_one]
 by_cases h:p∣ W
 · simp only [Qv h,Qk (λ hc:Squarefree p ∧ p.Coprime W ↦
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [Qk h,Qv ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma sqfreePhi_prime_pow (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤ k) :
   sqfreePhi W (p^k) = 0:=by
 have nh:¬ Squarefree (p^k):=by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact λ h ↦ by omega
 simp [sqfreePhi,nh]
lemma phiCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have h:=phiCorr_prime_pow_succ W hp 0
 simp at h
 rw [h,sqfreePhi_one,mul_one,sqfreePhi_prime W hp]
 change (if p∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p∣ W
 · simp [hd]
 · rw [Qk hd,Qk hd]
   have a2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
   have ha:(p:ℝ)≠0:=by linarith
   have hb:(p:ℝ)-1≠0:=by linarith
   field_simp
   ring
lemma phiCorr_prime_sq (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W (p^2) =
     if p∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 rw [show (2:ℕ) = 1+1 by rfl,phiCorr_prime_pow_succ W hp,
   sqfreePhi_prime_pow W hp (by decide),pow_one,sqfreePhi_prime W hp]
 change 0-(p:ℝ)⁻¹*(if p∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p∣ W <;> simp [hd,mul_comm]
lemma phiCorr_prime_pow_ge_three (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3≤ k):phiCorr W (p^k) = 0:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [phiCorr_prime_pow_succ W hp,sqfreePhi_prime_pow W hp (by omega),
   sqfreePhi_prime_pow W hp (by omega),mul_zero,sub_zero]
lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ} (hf:∀ k,3≤ k → f (p^k) = 0) :
   Summable (λ k:ℕ ↦ f (p^k)) ∧
   (∑' k:ℕ,f (p^k)) = f 1+f p+f (p^2):=by
 have b0:∀ k ∉ rangeF 3,f (p^k) = 0:=
   λ k hk ↦ hf k (by simpa using hk)
 refine ⟨Xo b0,?_⟩
 rw [XK b0]
 simp [Z3]
lemma phiCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,phiCorr W (p^k)) =
     if p∣ W then 1-(p:ℝ)⁻¹ else 1:=by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ phiCorr_prime_pow_ge_three W hp hk)).2,
   (phiCorr_mult W).1,phiCorr_prime W hp,phiCorr_prime_sq W hp]
 by_cases hd:p∣ W <;> simp [hd,sub_eq_add_neg]
lemma summ_of_local_mass_bound {f:ℕ → ℝ} (pf:f 0 = 0) (ds:f 1 = 1)
   (hf:∀ n,0≤ f n) (f2:∀ {m n},m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n,0≤ b n) (py:Summable b)
   (hs:∀ p:ℕ,p.Prime → Summable (λ k:ℕ ↦ f (p^k)))
   (d1:∀ p:ℕ,p.Prime → (∑' k:ℕ,f (p^k))≤1+b p) :
   Summable f:=by
 classical
 refine Xx hf (c:=Real.exp (∑' p,b p)) λ N ↦ ?_
 obtain ⟨nf,b1⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   ds (λ {m n} h ↦ f2 h) (λ {p} hp ↦ by simpa only [norm_eq_absR,Qh (hf _)] using hs p hp) N
 have b2:=nf.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n∈ S} ↪ N.smoothNumbers:=
   ⟨λ   n ↦  ⟨n,Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Z1 n.2))⟩,
     λ _ _ h ↦ Subtype.ext (congrArg (λ z:N.smoothNumbers ↦ (z:ℕ)) h)⟩
 have hS:∑ n∈ S,f n = ∑ n∈ S.attach.map e,f n:=by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n∈ rangeF N,f n = ∑ n∈ S,f n:=by
   change _ = ∑ n∈(rangeF N).erase 0,f n
   by_cases hN:0∈ rangeF N
   · rw [← ZG _ f hN,pf,add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
   ∑ n∈ S.attach.map e,f n≤∑' n:N.smoothNumbers,f n:=
     b2.sum_le_tsum _ (λ n _ ↦ hf n)
   _ = ∏ p∈ N.primesBelow,∑' k:ℕ,f (p^k):=b1.tsum_eq
   _≤∏ p∈ N.primesBelow,Real.exp (b p):=by
     refine prod_le_prod (λ p _ ↦ tsum_nonneg (λ _ ↦ hf _)) (λ p hp ↦ ?_)
     exact (d1 p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using XX (b p))
   _ = Real.exp (∑ p∈ N.primesBelow,b p):=by rw [Real.exp_sum]
   _≤_:=XI.mpr (py.sum_le_tsum _ λ p _ ↦ hb p)
def wtedCorr (W n:ℕ):ℝ:=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)
lemma wtedCorr_nonneg (W n:ℕ):0≤ wtedCorr W n:=
 Qe (Qg _) (Qn (Qc n) _)
lemma wtedCorr_one (W:ℕ):wtedCorr W 1 = 1:=by simp [wtedCorr,(phiCorr_mult W).1]
lemma wtedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   wtedCorr W (a*b) = wtedCorr W a*wtedCorr W b:=by
 rw [wtedCorr,wtedCorr,wtedCorr,
   (phiCorr_mult W).2 h,abs_mul,cast_mul,
   QV (Qc a) (Qc b)]
 ring
lemma wtedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤ k) :
   wtedCorr W (p^k) = 0:=by
 simp [wtedCorr,phiCorr_prime_pow_ge_three W hp hk]
lemma wtedCorr_local_mass_le (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ,wtedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).2,
   wtedCorr_one]
 have tn:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have e7:(0:ℝ) < p:=by linarith
 have nz:(1:ℝ)≤ p:=by linarith
 have ha:(0:ℝ) < p-1:=by linarith
 have a9:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ):=
   Qb nz (by norm_num)
 have u8:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):=by
   rw [XC,← rpow_natCast,← XH e7.le]
   norm_num
 have m7:0≤(p:ℝ)^(-3/2:ℝ):=Qn e7.le _
 by_cases hd:p∣ W
 · simp [wtedCorr,phiCorr_prime W hp,phiCorr_prime_sq W hp,Qv hd,abs_neg,Qp (ZN.mpr e7)]
   have v6:(p:ℝ)≤ W:=by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
     conv_lhs => rw [← Wv,← Qq e7]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num,Qq e7,rpow_one]
   have h:= (mulL_le a9 (QS.mpr e7.le)).trans
     (he.trans_le (mulR_le (v6.trans (le_max_right (4:ℝ) _)) m7))
   linarith
 · rw [show wtedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [wtedCorr,phiCorr_prime W hp,Qk hd,
       Qp (ZN.mpr (mul_pos e7 ha))]]
   rw [show wtedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [wtedCorr,phiCorr_prime_sq W hp,Qk hd,abs_neg,
       Qp (ZN.mpr (mul_pos e7 ha)),u8]]
   have c2:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:=by
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (mul_pos e7 ha) (sq_pos_of_pos e7)]
     nlinarith [Qe e7.le (show 0≤(p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):=by
     rw [← rpow_natCast,← Q9 e7.le,← Qq e7]
     norm_num
   have key:=mulR_le c2 (Qn e7.le (1/2:ℝ))
   rw [mul_assoc,he] at key
   have a7:=mulL_le a9 (QS.mpr (Qe e7.le ha.le))
   have sr:=mulR_le (le_max_left (4:ℝ) (W:ℝ)) m7
   linarith
lemma wtedCorr_summ (hW:0 < W) :
   Summable (wtedCorr W):=by
 apply summ_of_local_mass_bound (by simp [wtedCorr]) (wtedCorr_one W)
   (wtedCorr_nonneg W) (λ h ↦ wtedCorr_mul W h)
   (b:=fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact λ n ↦ Qe (le_trans (by norm_num) (le_max_left _ _))
     (Qn (Qc n) _)
 · exact (X9.mpr (by norm_num)).mul_left _
 · exact λ _ hp ↦ (tsum_prime_pow_of_vanish
     (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).1
 · exact λ _ hp ↦ wtedCorr_local_mass_le hW hp
lemma phiCorr_norm_moment (hW:0 < W) :
   Summable (λ n:ℕ ↦ |phiCorr W n| *(1+lnR n)):=by
 refine ((wtedCorr_summ hW).mul_left 5).of_nonneg_of_le
   (λ n ↦ Qe (Qg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [wtedCorr]
 have j5:(1:ℝ)≤ n:=by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:=Qb j5 (show (0:ℝ)≤1/4 by norm_num)
 rw [Wl] at hr
 have hl:=Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold wtedCorr
 rw [mul_left_comm]
 exact mulL_le (by linarith) (Qg _)
lemma phiCorr_norm_summ (hW:0 < W) :
   Summable (λ n:ℕ ↦ ‖phiCorr W n‖):=by
 refine (phiCorr_norm_moment hW).of_nonneg_of_le (λ n ↦ norm_nonneg _) (λ n ↦ ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulL_le (by linarith [log_natCast_nonneg n]) (Qg _)
lemma phi_prime_factor_product (hW:0 < W) :
   ∏ p∈ W.primeFactors,(1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:=by
 have b4:(0:ℝ) < ∏ p∈ W.primeFactors,(p:ℝ):=
   Zi (λ p hp ↦ cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have o8:(W.totient:ℝ)*(∏ p∈ W.primeFactors,(p:ℝ)) =
     W*∏ p∈ W.primeFactors,((p-1:ℕ):ℝ):=by
   rw [← cast_prod,← cast_prod,← cast_mul,← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p∈ W.primeFactors,(1-(p:ℝ)⁻¹) =
       ∏ p∈ W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):=by
     refine prod_congr rfl (λ p hp ↦ ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le,cast_one]
     have e7:(p:ℝ)≠0:=Zr.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:=by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff b4.ne' (Zr.mpr hW.ne')).mpr (by linarith only [o8])
open Filter
open scoped Topology
lemma phiCorr_mass (hW:0 < W) :
   (∑' n:ℕ,phiCorr W n) = (W.totient:ℝ)/W:=by
 have ht:= (phiCorr_mult W).eulerProduct (phiCorr_norm_summ hW)
 have he:(λ N:ℕ ↦ ∏ p∈ N.primesBelow,∑' k:ℕ,phiCorr W (p^k))
     =ᶠ[atTop] (λ _ ↦ (W.totient:ℝ)/W):=by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← phi_prime_factor_product hW]
   have b2:W.primeFactors ⊆ N.primesBelow:=by
     intro p hp
     obtain ⟨n9,hd,_⟩:=mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN,n9⟩
   calc
     ∏ p∈ N.primesBelow,∑' k:ℕ,phiCorr W (p^k) =
         ∏ p∈ W.primeFactors,∑' k:ℕ,phiCorr W (p^k):=by
       symm
       refine Finset.prod_subset b2 (λ p hp v6 ↦ ?_)
       have n9:=Nat.prime_of_mem_primesBelow hp
       rw [phiCorr_local_mass W n9,
         Qk (λ hd ↦ v6 (mem_primeFactors.mpr ⟨n9,hd,hW.ne'⟩))]
     _ = _:=prod_congr rfl (λ p hp ↦ by
       obtain ⟨n9,hd,_⟩:=mem_primeFactors.mp hp
       rw [phiCorr_local_mass W n9,Qv hd])
 exact tendsto_nhds_unique ht (QZ.congr' he.symm)
lemma harm_recip (N:ℕ) :
   ∑ n∈ IocF 0 N,recip n = (harmonic N:ℝ):=by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl
lemma harm_div_log_error (hx:1≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-lnR x|≤1+lnR n:=by
 have c9:(0:ℝ) < n:=cast_posN.mpr hn
 by_cases h:1≤ x/(n:ℝ)
 · have d3:=log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have e8:=harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x≠0 by positivity) c9.ne'] at d3 e8
   rw [QJ]
   constructor <;> linarith [log_natCast_nonneg n]
 · have d6:x/(n:ℝ) < 1:=lt_of_not_ge h
   have e2:⌊x/(n:ℝ)⌋₊ = 0:=ZT.mpr d6
   have d1:x≤(n:ℝ):=by
     have:= (div_lt_iff₀ c9).mp d6
     linarith
   simp [e2,Rat.cast_zero,abs_neg]
   rw [Qh (log_nonnegR hx)]
   linarith [Qu (by positivity:0 < x) d1]
lemma sum_inv_phi_asymp (hW:0 < W) :
   ∃ C:ℝ,∀ x:ℝ,1≤ x →
     |(∑ d∈ IocF 0 ⌊x⌋₊,sqfreePhi W d) -
       (W.totient:ℝ)/W*lnR x|≤ C:=by
 let g:=phiCorr W
 have hg:=phiCorr_norm_moment hW
 refine ⟨∑' n:ℕ,|g n| *(1+lnR n),λ x hx ↦ ?_⟩
 let F:ℕ → ℝ:=fun n => g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊,F n = 0:=by
   intro n hn
   by_cases v7:n = 0
   · simp [F,g,v7]
   · have ay:⌊x⌋₊ < n:=by
       have:=pos_of_ne_zeroN v7
       simp only [memIocF] at hn
       omega
     have e6:= (Z8 (by positivity:0≤ x)).mp ay
     have d6:x/(n:ℝ) < 1:=by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN v7)),one_mul]
       exact e6
     simp [F,ZT.mpr d6]
 have he:(∑ d∈ IocF 0 ⌊x⌋₊,sqfreePhi W d) = ∑' n,F n:=by
   rw [XK hz,← phiCorr_convolution W,sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (λ n _ ↦ ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harm_recip,Nat.floor_div_natCast]
 have b1:= (phiCorr_norm_summ hW).of_norm.mul_right (lnR x)
 rw [he,← phiCorr_mass hW,← tsum_mul_right]
 rw [← (Xo hz).tsum_sub b1]
 have c5:∀ n:ℕ,
     ‖F n-g n*lnR x‖ ≤ |g n| *(1+lnR n):=by
   intro n
   rw [norm_eq_absR]
   rw [← mul_sub,abs_mul]
   by_cases hn:n = 0
   · simp [g,hn]
   exact mulL_le (harm_div_log_error hx (pos_of_ne_zeroN hn)) (Qg _)
 have hn:=hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) c5
 rw [← norm_eq_absR]
 exact (X7 hn).trans (hn.tsum_le_tsum c5 hg)
lemma cast_div_lower_bound (hd:0 < d) (pt:d≤ N) :
   (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):=by
 have j7:(0:ℝ) < d:=cast_posN.mpr hd
 rw [div_le_iff₀ j7]
 have hq:1≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using pt)
 have h7:d≤ N/d*d:=by simpa using Zh d hq
 have g4:=mod_ltN N hd
 have s1:=div_add_modN N d
 have d1:N≤2*(N/d*d):=by
   rw [mul_comm d (N/d)] at s1
   omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [mul_assoc])
lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p∈(IocF 0 N).filter Nat.Prime,lnR p/(p:ℝ)≤2*lnR N:=by
 classical
 have he:∑ d∈ IocF 0 N,vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n∈ IocF 0 N,lnR n:=by
   rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
   rfl
 have ri:(0:ℝ) < N:=cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ ri
 rw [mul_sum]
 calc
   ∑ p∈(IocF 0 N).filter Nat.Prime,(N:ℝ)*(lnR p/(p:ℝ)) ≤
       ∑ d∈ IocF 0 N,2*(vonMangoldt d*((N/d:ℕ):ℝ)):=by
     refine (Qf (λ p hp ↦ ?_)).trans
       (Qd                             (QT            _ _) (λ   d _ _ ↦
         Qe (by norm_num) (Qe vonMangoldt_nonneg (Qc _))))
     obtain ⟨aq,a3⟩:=Qa.mp hp
     rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,← vonMangoldt_apply_prime a3]
     have h:=mulL_le
       (cast_div_lower_bound a3.pos (memIocF.mp aq).2) (vonMangoldt_nonneg (n:=p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n∈ IocF 0 N,lnR n:=by rw [← mul_sum,he]
   _≤(N:ℝ)*(2*lnR N):=by
     have h:=Qf (s:=IocF 0 N) (g:=fun _ => lnR N)
       (λ   n hn ↦  Qu         (cast_posN.mpr (memIocF.mp hn).1)
         (Q8.mpr (memIocF.mp hn).2))
     simp [sum_const,Nat.card_Ioc,nsmul_eq_mul] at h
     linarith
lemma powerset_wted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i∈ S,0≤ w i) :
   ∑ t∈ S.powerset,(∏ i∈ t,w i)*(∑ i∈ t,L i) =
     (∏ i∈ S,(1+w i))*∑ i∈ S,w i*L i/(1+w i):=by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha,prod_insert ha,ZJ ha]
   have kd:∀   t∈ S.powerset,
       (∏ i∈ insert a t,w i)*(∑ i∈ insert a t,L i) =
         w a*((∏ i∈ t,w i)*(∑ i∈ t,L i))+w a*L a*(∏ i∈ t,w i):=by
     intro t ht
     have hat:a ∉ t:=fun h => ha (mem_powerset.mp ht h)
     rw [prod_insert hat,ZJ hat]
     ring
   rw [sum_congr rfl kd,sum_add_distrib,← mul_sum,← mul_sum,
     ih (λ i hi ↦ hw i (mem_insert_of_memF hi)),← Xt]
   have hn:1+w a≠0:=by linarith [hw a (mem_insert_selfF a S)]
   have bu:(1+w a)*(w a*L a/(1+w a)) = w a*L a:=by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i∈ S,(1+w i)),mul_assoc,mul_add,bu]
   ring
lemma sqfreePhi_prod_primes {s:Finset ℕ} (a3:∀ p∈ s,p.Prime) (hW:∀ p∈ s,¬ p∣ W) :
   sqfreePhi W (∏ p∈ s,p) = ∏ p∈ s,((p:ℝ)-1)⁻¹:=by
 rw [(sqfreePhi_mult W).map_prod_of_prime s a3]
 exact prod_congr rfl (λ p hp ↦ by rw [sqfreePhi_prime W (a3 p hp),Qk (hW p hp)])
lemma sum_small_products_le (hp:∀ p∈ T,p.Prime) (hc:∀ p∈ T,¬ p∣ W) {x:ℝ} :
   ∑ s∈ T.powerset.filter (λ s:Finset ℕ ↦ (∏ p∈ s,(p:ℝ))≤ x),
       ∏ p∈ s,((p:ℝ)-1)⁻¹ ≤
     ∑ d∈ IocF 0 ⌊x⌋₊,sqfreePhi W d:=by
 classical
 let S:=T.powerset.filter (λ s:Finset ℕ ↦ (∏ p∈ s,(p:ℝ))≤ x)
 let g:Finset ℕ → ℕ:=fun s => ∏ p∈ s,p
 have a3:∀ s∈ S,∀ p∈ s,p.Prime:=
   λ s hs p m6 ↦ hp p (mem_powerset.mp (Qa.mp hs).1 m6)
 have hg:Set.InjOn g S:=by
   intro s hs t ht he
   simpa only [g,primeFactors_prod (a3 s hs),primeFactors_prod (a3 t ht)]
     using congrArg Nat.primeFactors he
 have b2:S.image g ⊆ IocF 0 ⌊x⌋₊:=by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s,hs,rfl⟩
   refine memIocF.mpr ⟨Zi (λ p hp ↦ (a3 s hs p hp).pos),ZR ?_⟩
   rw [show g s = ∏ p∈ s,p from rfl,cast_prod]
   exact (Qa.mp hs).2
 calc
   _ = ∑ s∈ S,sqfreePhi W (g s):=by
     refine sum_congr rfl (λ s hs ↦ ?_)
     exact (sqfreePhi_prod_primes (a3 s hs) (λ p hp ↦
       hc p (mem_powerset.mp (Qa.mp hs).1 hp))).symm
   _ = ∑ a∈ S.image g,sqfreePhi W a:= (Zl hg).symm
   _≤_:=Qd b2 (λ n _ _ ↦ by
     change 0≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)
lemma sifted_euler_product_le {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ,∀ R:ℝ,2≤ R →
     ∏ p∈((IocF 0 ⌊R⌋₊).filter λ p ↦ p.Prime ∧ ¬ p∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*lnR R+C:=by
 classical
 obtain ⟨C,hC⟩:=sum_inv_phi_asymp hW
 refine ⟨2*C,λ R hR ↦ ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter λ p ↦ p.Prime ∧ ¬ p∣ W
 let w:ℕ → ℝ:=fun p => ((p:ℝ)-1)⁻¹
 let A:= ∏ p∈ T,(1+w p)
 let weight:Finset ℕ → ℝ:=fun s => ∏ p∈ s,w p
 let value:Finset ℕ → ℝ:=fun s => ∏ p∈ s,(p:ℝ)
 have hp:∀ p∈ T,p.Prime:=fun p hp => (Qa.mp hp).2.1
 have hc:∀ p∈ T,¬ p∣ W:=fun p hp => (Qa.mp hp).2.2
 have hw:∀ p∈ T,0≤ w p:=by
   intro p h
   have h':(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
   exact QS.mpr (by linarith)
 have hA:0≤ A:=QK (λ p h ↦ by linarith [hw p h])
 have kw:∑ s∈ T.powerset,weight s = A:= (Xt T).symm
 have hm:∑ s∈ T.powerset,weight s*lnR (value s) =
     A*∑ p∈ T,lnR p/(p:ℝ):=by
   calc
     _ = ∑ s∈ T.powerset,weight s*(∑ p∈ s,lnR p):=by
       refine sum_congr rfl (λ s hs ↦ ?_)
       rw [Real.log_prod (λ p h ↦ Zr.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _ = A*∑ p∈ T,w p*lnR p/(1+w p):=
       powerset_wted_sum T w (λ p ↦ lnR p) hw
     _ = _:=by
       congr 1
       refine sum_congr rfl (λ p h ↦ ?_)
       have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*lnR p/(1+((p:ℝ)-1)⁻¹) = _
       have he:1+((p:ℝ)-1)⁻¹ = p/((p:ℝ)-1):=by
         field_simp [show (p:ℝ)-1≠0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
 have a5:0 < lnR R:=log_posR (by linarith)
 have v4:∑        p∈ T,lnR p/(p:ℝ)≤2*lnR R:=by
   have jd:1 ≤ ⌊R⌋₊:=ZR (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime:=
     λ p h ↦ Qa.mpr ⟨ZA p h,hp p h⟩
   exact (Qd hs (λ p _ _ ↦
     Qw (log_natCast_nonneg p) (Qc _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ jd).trans (mulL_le
       (Qu (cast_posN.mpr jd) (Q4 (by linarith))) (by norm_num)))
 let bad:=T.powerset.filter (λ s ↦ ¬ value s≤ R^4)
 have ef:∑   s∈ bad,weight s≤ A/2:=by
   have hh:(4*lnR R)*∑ s∈ bad,weight s≤ A*(2*lnR R):=by
     rw [mul_sum]
     calc
       _≤∑ s∈ bad,weight s*lnR (value s):=by
         refine Qf (λ s hs ↦ ?_)
         obtain ⟨hS,e6⟩:=Qa.mp hs
         have jw:=lt_of_not_ge e6
         have a9:0 < R^(4:ℕ):=by positivity
         have d1:=Qu a9 jw.le
         rw [log_powR] at d1
         rw [mul_comm (4*lnR R)]
         exact mulL_le d1
           (QK (λ p hp ↦ hw p (mem_powerset.mp hS hp)))
       _≤∑ s∈ T.powerset,weight s*lnR (value s):=by
         refine Qd (QT _ _) (λ s hs _ ↦ ?_)
         have ig:=mem_powerset.mp hs
         refine Qe (QK (λ p hp ↦ hw p (ig hp))) (log_nonnegR ?_)
         exact Wq (λ p h ↦ by exact_mod_cast (hp p (ig h)).one_le)
       _≤_:=hm.trans_le (mulL_le v4 hA)
   apply le_of_mul_le_mul_left (a:=4*lnR R) _ (by positivity)
   calc _≤_:=hh
        _ = _:=by ring
 have e1:(∑ s∈ T.powerset.filter (λ s ↦ value s≤ R^4),weight s) +
     (∑ s∈ bad,weight s) = A:=by
   rw [show bad = T.powerset.filter (λ s ↦ ¬ value s≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not,kw]
 have a9:(1:ℝ)≤ R^(4:ℕ):=one_le_pow₀ (by linarith)
 have a7:=sum_small_products_le (W:=W) (x:=R^4) hp hc
 have f9:= (QJ.mp (hC (R^(4:ℕ)) a9)).2
 rw [log_powR] at f9
 linarith only [ef,e1,a7,f9]
lemma abs_prod_sub_prod_le {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i∈ s,f i)-∏ i∈ s,g i| ≤
     (∏ i∈ s,(|g i|+|f i-g i|))-∏ i∈ s,|g i|:=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha]
   let D:= (∏ i∈ s,(|g i|+|f i-g i|))-∏ i∈ s,|g i|
   have ei:|f a| ≤ |g a|+|f a-g a|:=by
     have h:=abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a) = f a by ring] at h
   have gk:f a*(∏ i∈ s,f i)-g a*(∏ i∈ s,g i) =
       f a*((∏ i∈ s,f i)-∏ i∈ s,g i)+(f a-g a)*(∏ i∈ s,g i):=by ring
   rw [gk]
   calc
     _ ≤ |f a*((∏ i∈ s,f i)-∏ i∈ s,g i)| +
         |(f a-g a)*(∏ i∈ s,g i)|:=abs_add_le _ _
     _≤(|g a|+|f a-g a|)*D+|f a-g a| *(∏ i∈ s,|g i|):=by
       rw [abs_mul,abs_mul,Finset.abs_prod]
       exact add_le_add (mul_le_mul ei ih (Qg _) (Zn (Qg _) (Qg _))) Qz
     _ = _:=by unfold D; ring
lemma prod_add_sub_prod_le {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i∈ s,1≤ b i) (hδ:∀ i∈ s,0≤δ i) :
   (∏ i∈ s,(b i+δ i))-∏ i∈ s,b i ≤
     (∏ i∈ s,b i)*(Real.exp (∑ i∈ s,δ i)-1):=by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,mul_one,sub_add_cancel,Real.exp_sum,← prod_mul_distrib]
 refine prod_le_prod (λ i hi ↦ by linarith [hb i hi,hδ i hi]) (λ i hi ↦ ?_)
 calc
   b i+δ i≤ b i*(1+δ i):=by nlinarith [Qe (Q6.mpr (hb i hi)) (hδ i hi)]
   _≤_:=mulL_le
     (by simpa [add_comm] using XX (δ i)) (by linarith [hb i hi])
lemma abs_sum_kernel_difference_le {α:ι → Type*} [∀ i,Fintype (α i)] (f g:∀ i,α i → ℝ)
   (w:(∀ i,α i) → ℝ) (C:ℝ) (fc:0≤ C) (hC:∀ a,|w a|≤ C)
   (b δ:ι → ℝ) (hb:∀ i,b i = ∑ a:α i,|g i a|)
   (hδ:∀ i,δ i = ∑ a:α i,|f i a-g i a|) (g8:∀ i,1≤ b i) :
   |(∑ a:∀ i,α i,w a*∏ i,f i (a i)) -
     ∑ a:∀ i,α i,w a*∏ i,g i (a i)| ≤
     C*(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
 classical
 let u:(∀ i,α i) → ℝ:=fun a =>
   (∏ i,(|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i,|g i (a i)|
 have hu:∀ a,|(∏ i,f i (a i))-∏ i,g i (a i)|≤ u a:=
   λ a ↦ abs_prod_sub_prod_le univF (λ i ↦ f i (a i)) (λ i ↦ g i (a i))
 have d7:∑ a:∀ i,α i,u a≤(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
   simp only [u,sum_sub_distrib]
   rw [← prod_sumT (λ i (a:α i) ↦ |g i a|+|f i a-g i a|),
     ← prod_sumT (λ i (a:α i) ↦ |g i a|)]
   simp only [sum_add_distrib,← hb,← hδ]
   exact prod_add_sub_prod_le _ _ _ (λ i _ ↦ g8 i)
     (λ i _ ↦ hδ i ▸ sum_nonneg (λ _ _ ↦ Qg _))
 rw [← sum_sub_distrib]
 calc
   _≤∑ a:∀ i,α i,|w a*(∏ i,f i (a i))-w a*(∏ i,g i (a i))|:=
     Zd _ _
   _≤∑ a:∀ i,α i,C*u a:=by
     refine Qf (λ a _ ↦ ?_)
     rw [← mul_sub,abs_mul]
     exact mul_le_mul (hC a) (hu a) (Qg _) fc
   _≤_:=by rw [← mul_sum,mul_assoc]; exact mulL_le d7 fc
lemma inv_square_tail_le (D n:ℕ) (hD:0 < D) :
   ∑ j∈ rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:=by
 have bj:∑      j∈ rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [Z3]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):=by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):=by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:=by
       field_simp
       push_cast
       ring
     have o5:=
       inv_anti₀ ha (Q8.mpr (le_succN _))
     have m4:=mulR_le o5 (QS.mpr hb.le)
     rw [← he,← sq] at m4
     rw [show D+(n+1) = D+n+1 by omega]
     exact (add_le_add ih m4).trans_eq (by ring)
 exact bj.trans (sub_le_self _ (QS.mpr (Qc _)))
def sieveMask {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι:=
 m.elim a (λ i ↦ a.erase i)
lemma sieveMask_subset {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   sieveMask m a ⊆ a:=by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _
def sieveKernel {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if ab.1.card≤1 ∧ ab.2.card≤1 then
   let a:=sieveMask m ab.1
   let b:=sieveMask m ab.2
   let q:=m.elim p (λ _ ↦ p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def sieveDiagonal {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if sieveMask m ab.1 = sieveMask m ab.2 then
   w^(ab.1.card+ab.2.card-(sieveMask m ab.1).card)
 else 0
lemma sieveKernel_sub_diagonal_le {ι:Type*} [DecidableEq ι] {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |sieveKernel p m ab-sieveDiagonal ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):=by
 obtain ⟨a,b⟩:=ab
 let w:= (p-1)⁻¹
 let a':=sieveMask m a
 let b':=sieveMask m b
 let q:=m.elim p (λ _ ↦ p-1)
 have hq:0 < q:=by cases m <;> dsimp [q] <;> linarith
 have r6:0 < w:=ZN.mpr (by linarith)
 have ic:w≤1:=inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card≤ a.card:=card_le_cardF (sieveMask_subset _ _)
 have hb:b'.card≤ b.card:=card_le_cardF (sieveMask_subset _ _)
 have tx:(a' ∩ b').card≤ a'.card:=card_le_cardF X1
 have tw:(a' ∩ b').card≤ b'.card:=card_le_cardF Xv
 have g7:0≤ w^2:=Qi w
 change |(if a.card≤1 ∧ b.card≤1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
 by_cases k9:a.card≤1 ∧ b.card≤1
 · rw [Qv     k9]
   obtain b0 | k0 | y6:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
       a'.card+b'.card = 2:=by omega
   · have iy:a'.card = 0:=by omega
     have n1:b'.card = 0:=by omega
     have he:a' = b':= (Wg.mp iy).trans (Wg.mp n1).symm
     have hi:(a' ∩ b').card = 0:=by omega
     rw [b0,hi,Qv he,iy]
     simp
     linarith only [g7]
   · have hi:(a' ∩ b').card = 0:=by omega
     have he:a'≠ b':=by intro he; rw [he] at k0; omega
     simp [k0,hi,Qk he,abs_mul,Qp (pow_pos r6 _)]
     have f0:|1+-p/q|≤    w:=by
       cases m with
       | none => dsimp [q]; rw [neg_div,div_self (by linarith),add_neg_cancel,ZP]; exact r6.le
       | some i =>
         change |1+-p/(p-1)|≤(p-1)⁻¹
         have d4:1+-p/(p-1) =-(p-1)⁻¹:=by
           field_simp [show p-1≠0 by linarith]
           ring
         rw [d4,abs_neg,Qp r6]
     have k6:2≤ a.card+b.card+1:=by omega
     calc
       _≤ w^(a.card+b.card)*w:=mulL_le f0 (by positivity)
       _ = w^(a.card+b.card+1):= (pow_succ _ _).symm
       _≤ w^2:=XL r6.le ic k6
       _≤_:=by linarith
   · have qe:a'.card  = 1:=by omega
     have g8:b'.card = 1:=by omega
     have c3:a.card+b.card = 2:=by omega
     rw [y6,c3,qe]
     norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card = 1:=by rw [he,Finset.inter_self,g8]
       rw [Qv he,hi,cast_one,mul_one]
       have mr:w^2*(p-1) = w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
       have d4:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):=by
         rw [mul_sub,mr]
       rw [d4,abs_mul,Qh g7]
       have f0:|1+(p^2-p*2)/q-(p-1)|≤1:=by
         have a2:0 < p-1:=by linarith
         cases m <;> dsimp [q] <;> rw [QJ] <;> constructor <;>
           field_simp [show 0 < p by linarith,a2] <;> nlinarith
       exact (mulL_le f0 g7).trans (by linarith)
     · have hi:(a' ∩ b').card = 0:=by
         by_contra h
         exact he ((Zg X1 (by omega :
           a'.card≤(a' ∩ b').card)).symm.trans
           (Zg                             Xv                        (by omega :
             b'.card≤(a' ∩ b').card)))
       rw [Qk he,hi,cast_zero,mul_zero,zero_sub,sub_zero,abs_mul,Qh g7]
       have v2:1≤ p/q ∧ p/q≤3/2:=by
         have d3:q≤ p:=by cases m <;> dsimp [q] <;> linarith
         have e8:p≤3/2*q:=by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using d3),(div_le_iff₀ hq).mpr e8⟩
       have f0:|1+-(p*2)/q|≤2:=by
         rw [neg_div,mul_comm p (2:ℝ),mul_div_assoc,QJ]
         constructor <;> linarith [v2.1,v2.2]
       simpa only [mul_comm (w^2)] using mulL_le f0 g7
 · rw [Qk k9]
   by_cases he:a' = b'
   · have k6:2≤ a.card+b.card-a'.card:=by
       rw [← he] at hb
       omega
     rw [Qv he,zero_sub,abs_neg,Qp (pow_pos r6 _)]
     exact (XL r6.le ic k6).trans (by linarith)
   · rw [Qk he,sub_zero,ZP]
     positivity
lemma sieveDiagonal_nonneg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0≤ sieveDiagonal w m ab:=by
 unfold sieveDiagonal
 split
 · exact Q5 hw _
 · exact Qz
lemma sum_pow_card_finset (w:ℝ) :
   (∑ a:Finset ι,w^a.card) = (1+w)^Fintype.card ι:=by
 calc
   _ = ∑ a∈(univF:Finset ι).powerset,∏ _i∈ a,w:=by simp only [XS,prod_const]
   _ = ∏ _i:ι,(1+w):= (Xt _).symm
   _ = _:=by rw [prod_const,card_univ]
lemma erased_eq_iff {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i = a.erase i↔ b = a.erase i ∨ b = insert i (a.erase i):=by
 constructor
 · intro h
   by_cases hi:i∈ b
   · right
     rw [← h,Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h,Finset.erase_idem]
   · rw [h,Wf (Finset.notMem_erase _ _)]
lemma sieveDiagonal_inner (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι,sieveDiagonal w m (a,b)) =
     w^a.card*m.elim 1 (λ _ ↦ 1+w):=by
 classical
 cases m with
 | none =>
   simp [Option.elim_none]
   rw [sum_eq_single a]
   · simp [sieveDiagonal,sieveMask]
   · intro b _ hb
     exact Qk (Ne.symm hb)
   · simp
 | some i =>
   let a₀:=a.erase i
   let a₁:=insert i a₀
   have h₀:i ∉ a₀:=Finset.notMem_erase _ _
   have h₁:i∈ a₁:=mem_insert_selfF _ _
   have c1:a₀≠ a₁:=fun he => h₀ (he.symm ▸ h₁)
   have pg:a₀.erase i = a₀:=erase_eq_of_notMem h₀
   have q3:a₁.erase i = a₀:=Wf h₀
   have d0:a₁.card = a₀.card+1:=Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀,a₁}) (s₂:=univF) (subset_univ _)]
   · rw [ZJ (by simpa using c1),XR]
     change (if a₀ = a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀ = a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [Qv pg.symm,Qv q3.symm,d0,
       show a.card+(a₀.card+1)-a₀.card = a.card+1 by omega,
       add_sub_cancelN,pow_succ,mul_add,mul_one]
   · intro b _ hb
     apply Qk
     intro h
     have he:b.erase i = a.erase i:=h.symm
     exact hb (by simpa [a₀,a₁] using (erased_eq_iff i a b).mp he)
lemma sieveDiagonal_mass {w:ℝ} (hw:0≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι,|sieveDiagonal w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (λ _ ↦ 1)):=by
 simp only [Qh (sieveDiagonal_nonneg hw _ _),sum_prod_type,
   sieveDiagonal_inner,← sum_mul,sum_pow_card_finset]
 cases m <;> simp [pow_succ]
lemma sieveKernel_local_mass_bound {p:ℝ} (hp:3≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι,|sieveKernel p m ab-sieveDiagonal ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):=by
 calc
   _≤∑ _ab:Finset ι × Finset ι,2*((p-1)⁻¹)^(2:ℕ):=
     Qf (λ ab _ ↦ sieveKernel_sub_diagonal_le hp m ab)
   _ = _:=by rw [sum_const,card_univ,nsmul_eq_mul]; ring
lemma sum_inv_square_Ioc_le (D N:ℕ) (hD:0 < D) :
   (∑ j∈ IocF D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:=by
 have he:(∑ j∈ IocF D N,((j:ℝ)⁻¹)^2) =
     ∑ j∈ rangeF (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:=by
   symm
   refine WA (λ j ↦ D+j+1) (λ j ↦ j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have dl:=mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega,by omega⟩
   · intro j hj
     obtain ⟨hl,hu⟩:=memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl,_⟩:=memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact inv_square_tail_le D (N-D) hD
def sifted (W:ℕ) (R:ℝ):Finset ℕ:=
 (IocF 0 ⌊R⌋₊).filter (λ p ↦ p.Prime ∧ ¬ p∣ W)
lemma sifted_prime (hp:p∈ sifted W R) :
   p.Prime:= (Qa.mp hp).2.1
lemma sifted_not_dvd (hp:p∈ sifted W R) :
   ¬ p∣ W:= (Qa.mp hp).2.2
def localWt (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹
lemma localWt_nonneg (hp:p.Prime):0≤ localWt p:=by
 have nr:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 exact QS.mpr (by linarith)
lemma siftedPrime_square_tail {D W:ℕ} (hD:0 < D)
   (hW:∀ p≤ D,p.Prime → p∣ W) (R:ℝ) :
   ∑ p∈ sifted W R,(localWt p)^2≤4/(D:ℝ):=by
 have b2:sifted W R ⊆ IocF D ⌊R⌋₊:=by
   intro p hp
   have a6:=lt_of_not_ge (λ h ↦ sifted_not_dvd hp (hW p h (sifted_prime hp)))
   exact memIocF.mpr ⟨a6,(memIocF.mp (ZA p hp)).2⟩
 have c5:∀ p∈ sifted W R,(localWt p)^2≤4*((p:ℝ)⁻¹)^2:=by
   intro p hp
   have nr:(2:ℝ)≤ p:=by exact_mod_cast (sifted_prime hp).two_le
   have j4:(0:ℝ) < p:=by linarith
   have d1:localWt p≤2*(p:ℝ)⁻¹:=by
     unfold localWt
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith) j4,one_mul]
     linarith
   have hs:=pow_le_pow_left₀ (localWt_nonneg (sifted_prime hp)) d1 2
   exact hs.trans_eq (by ring)
 calc
   _≤∑ p∈ sifted W R,4*((p:ℝ)⁻¹)^2:=Qf c5
   _≤∑ p∈ IocF D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2:=
     Qd b2 (λ _ _ _ ↦ by positivity)
   _≤_:=by
     rw [← mul_sum,div_eq_mul_inv]
     exact mulL_le (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)
lemma global_sieve_kernel_difference {D W:ℕ} (hD:2≤ D) (hW:∀ p≤ D,p.Prime → p∣ W) (R:ℝ) (m:Option ι)
   (v:(sifted W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hv:∀ a,|v a|≤ C) :
   |(∑ a:sifted W R → Finset ι × Finset ι,v a*∏ p:sifted W R,sieveKernel p m (a p)) -
     ∑ a:sifted W R → Finset ι × Finset ι,
       v a*∏ p:sifted W R,sieveDiagonal (localWt p) m (a p)| ≤
   C*(∏ p∈ sifted W R,(1+localWt p))^(Fintype.card ι+m.elim 0 (λ _ ↦ 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):=by
 classical
 let T:=sifted W R
 let K:ℝ:=Fintype.card (Finset ι × Finset ι)
 let n:=Fintype.card ι+m.elim 0 (λ _ ↦ 1)
 let b:T → ℝ:=fun p => (1+localWt p)^n
 let δ:T → ℝ:=fun p => ∑ ab:Finset ι × Finset ι,
   |sieveKernel (p:ℕ) m ab-sieveDiagonal (localWt p) m ab|
 have hb:∀ p:T,1≤ b p:=fun p => one_le_pow₀
   (by linarith [localWt_nonneg (sifted_prime p.2)])
 have h:=abs_sum_kernel_difference_le (ι:=T) (α:=fun _ => Finset ι × Finset ι)
   (λ p ↦ sieveKernel (p:ℕ) m) (λ p ↦ sieveDiagonal (localWt p) m)
   v C hC hv b δ (λ p ↦ (sieveDiagonal_mass
     (localWt_nonneg (sifted_prime p.2)) m).symm) (λ _ ↦ rfl) hb
 have hδ:∑ p:T,δ p≤8*K/(D:ℝ):=by
   calc
     _≤∑ p:T,(2*K)*(localWt p)^2:=by
       refine Qf (λ p _ ↦ ?_)
       have a3:=sifted_prime p.2
       have z5:=sifted_not_dvd p.2
       have ay:=lt_of_not_ge (λ he ↦ z5 (hW p he a3))
       have ny:3≤(p:ℕ):=by omega
       exact sieveKernel_local_mass_bound (by exact_mod_cast ny) m
     _ = 2*K*∑ p∈ T,(localWt p)^2:=by
       rw [← mul_sum]
       exact congrArg (λ x:ℝ ↦ 2*K*x)
         (Wo T (λ _ ↦ Iff.rfl) (λ p ↦ (localWt p)^2)).symm
     _≤2*K*(4/(D:ℝ)):=mulL_le
       (siftedPrime_square_tail (by omega) hW R) (Qe (by norm_num) (Qc _))
     _ = _:=by ring
 have he:(∏ p:T,b p) = (∏ p∈ T,(1+localWt p))^n:=by
   rw [← prod_pow]
   exact (We T (λ _ ↦ Iff.rfl) (λ p ↦ (1+localWt p)^n)).symm
 rw [he] at h
 exact h.trans (mulL_le
   (sub_le_sub_right (XI.mpr hδ) 1)
   (Qe         hC (Q5         (QK          (λ   p hp ↦
     by linarith [localWt_nonneg (sifted_prime hp)])) _)))
lemma exists_sifted_affine_ap (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0 < M)
   (k7:∀ p,p.Prime → ∃ x,∀ i,¬ p∣ M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ,0 < W ∧ M∣ W ∧ ν < W ∧ ν ≡ b [MOD M] ∧
     (∀ p≤ D,p.Prime → p∣ W) ∧
     (∀ i,(ν+h i).Coprime W) ∧
     (∀ p,p.Prime → ¬ p∣ W → Injective (λ i ↦ h i % p)):=by
 classical
 let δ:ι × ι → ℕ:=fun ij => if ij.1 = ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:=M*(D.factorial*∏ ij:ι × ι,δ ij)
 have hδ:∀ ij,0 < δ ij:=by
   intro ij
   unfold δ
   split_ifs with hi
   · exact XO
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0 < W:=mul_posN hM (mul_posN (ZU D)
   (Zi (λ ij _ ↦ hδ ij)))
 have x8:M∣ W:=dvd_mul_right _ _
 have v6:∀ p≤ D,p.Prime → p∣ W:=by
   intro p hp a2
   exact ((a2.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:=fun p => if hp:p.Prime then Classical.choose (k7 p hp) else 0
 have ha:∀ p,p.Prime → ∀ i,¬ p∣ M*a p+b+h i:=by
   intro p hp i
   rw [show a p = Classical.choose (k7 p hp) by exact Ws hp]
   exact Classical.choose_spec (k7 p hp) i
 let z:=Nat.chineseRemainderOfFinset a id W.primeFactors
   (λ p hp ↦ (prime_of_mem_primeFactors hp).ne_zero)
   (λ   p hp q hq nt ↦  (QL                 (prime_of_mem_primeFactors hp)
     (prime_of_mem_primeFactors hq)).mpr nt)
 let ν:= (M*(z:ℕ)+b) % W
 refine ⟨W,ν,hW,x8,mod_ltN _ hW,?_,v6,?_,?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd x8).trans (Nat.modEq_modulus_mul_add_iff.mp (ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p,hp,d6,x1⟩:=Xh.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:=z.2 p (mem_primeFactors.mpr ⟨hp,x1,hW.ne'⟩)
   have g4:ν+h i ≡ M*a p+b+h i [MOD p]:=
     (((Nat.mod_modEq _ _).of_dvd x1).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (modEq_zero_iff_dvd.mp (g4.symm.trans (modEq_zero_iff_dvd.mpr d6)))
 · intro p hp od i j e0
   by_contra c1
   have g2:p∣ Nat.dist (h i) (h j):=by
     obtain d1 | d1:=le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le d1]
       exact (Nat.modEq_iff_dvd' d1).mp e0
     · rw [Nat.dist_eq_sub_of_le_right d1]
       exact (Nat.modEq_iff_dvd' d1).mp (Eq.symm e0)
   have hd:δ (i,j)∣∏ ij:ι × ι,δ ij:=
     Finset.dvd_prod_of_mem δ (mem_univF (i,j))
   have hv:δ (i,j) = Nat.dist (h i) (h j):=Qk c1
   exact od (((hv ▸ g2:p∣δ (i,j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
def primeLog (n:ℕ):ℝ:=if n.Prime then lnR n else 0
lemma primeLog_sum_le_card {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i,(n i).Prime → lnR (n i)≤ L) :
   ∑ i:ι,primeLog (n i) ≤
     (((univF:Finset ι).filter λ i ↦ (n i).Prime).card:ℝ)*L:=by
 unfold primeLog
 rw [← sum_filter]
 calc
   _≤∑ _i∈(univF:Finset ι).filter (λ i ↦ (n i).Prime),L:=
     Qf (λ i hi ↦ hL i (Qa.mp hi).2)
   _ = _:=by rw [sum_const,nsmul_eq_mul]
lemma exists_prime_count_of_moments {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0≤ L)
   (a5:∀ n∈ S,∀ i,(f n i).Prime → lnR (f n i)≤ L)
   (h:(r:ℝ)*L*(∑ n∈ S,u n^2) <
     ∑ n∈ S,u n^2*∑ i:ι,primeLog (f n i)) :
   ∃ n∈ S,r≤((univF:Finset ι).filter λ i ↦ (f n i).Prime).card:=by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine Qf (λ n ar ↦ ?_)
 have d0:(((univF:Finset ι).filter λ i ↦ (f n i).Prime).card:ℝ)≤ r:=
   Q8.mpr (hn n ar).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulL_le ((primeLog_sum_le_card (f n) (a5 n ar)).trans
   (mulR_le d0 hL)) (Qi _)
lemma exists_affine_parameter {M b n N:ℕ} (h:M*N+b < n)
   (g4:n ≡ b [MOD M]) :
   ∃ x,N < x ∧ n = M*x+b:=by
 have pz:b≤ n:=by omega
 obtain ⟨x,hx⟩:= (Nat.modEq_iff_dvd' pz).mp g4.symm
 have o0:n = M*x+b:=by omega
 refine ⟨x,?_,o0⟩
 by_contra! d1
 exact (not_le_of_gt h) (o0 ▸ add_le_add_rightN (Zk _ d1) _)
def boxUpper (R:ℝ) (j:Fin L):ℝ:=
 R^(((j.val+1:ℕ):ℝ)/L)
def boxLower (R:ℝ) (j:Fin L):ℝ:=
 R^((j.val:ℝ)/L)
def logBox (R:ℝ) (j:Fin L):Finset ℕ:=
 IocF (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊
lemma boxLower_le_upper (hR:1≤ R) (j:Fin L) :
   boxLower R j≤ boxUpper R j:=by
 unfold boxLower boxUpper
 exact Qb hR (divRight_le
   (by exact_mod_cast le_succN j.val) (Qc L))
lemma boxUpper_le_R (hR:1≤ R) (j:Fin L) :
   boxUpper R j≤ R:=by
 unfold boxUpper
 conv_rhs => rw [← rpow_one R]
 exact Qb hR ((div_le_one₀ (cast_posN.mpr
   (Zt j.isLt))).mpr (by exact_mod_cast Wy j.isLt))
lemma logBox_subset (hR:1≤ R) (j:Fin L) :
   logBox R j ⊆ IocF 0 ⌊R⌋₊:=by
 intro n hn
 obtain ⟨d3,e8⟩:=memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt d3,
   e8.trans (QD (boxUpper_le_R hR j))⟩
lemma logBox_disj (hR:1≤ R) {i j:Fin L} (e0:i≠ j) :
   Disjoint (logBox R i) (logBox R j):=by
 suffices H:∀ a b:Fin L,a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:=lt_or_gt_of_ne e0
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have c3:=h
 have hb:b.val≠0:=by omega
 unfold logBox
 rw [Qk hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply QD
 exact Qb hR (divRight_le
   (by exact_mod_cast Wy c3) (Qc L))
lemma logBox_product_le {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i,((a i).val+1)≤ L) (hn:∀ i,n i∈ logBox R (a i)) :
   (∏ i,(n i:ℝ))≤ R:=by
 have s3:0 < R:=by linarith
 have k6:(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:=by
   rw [← sum_div,div_le_one₀ (cast_posN.mpr hL),← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _≤∏ i,boxUpper R (a i):=by
     refine prod_le_prod (λ i _ ↦ Qc _) (λ i _ ↦ ?_)
     exact (Q8.mpr (memIocF.mp (hn i)).2).trans
       (Q4 (Qn s3.le _))
   _ = R^(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos s3 _ _).symm
   _≤ R:= (Qb hR k6).trans_eq (rpow_one _)
lemma logBox_mass_asymp (hW:0 < W) :
   ∃ C:ℝ,0≤ C ∧ ∀ {L:ℕ} (R:ℝ),1≤ R → ∀ j:Fin L,
     |(∑ d∈ logBox R j,sqfreePhi W d) -
       (W.totient:ℝ)/(W:ℝ)*lnR R/(L:ℝ)|≤ C:=by
 obtain ⟨C,hC⟩:=sum_inv_phi_asymp hW
 have fc:0≤ C:= (Qg _).trans (hC 1 Qz)
 refine ⟨2*C,by linarith,λ {L} R hR j ↦ ?_⟩
 have s3:0 < R:=by linarith
 have hL:(0:ℝ) < L:=cast_posN.mpr (Zt j.isLt)
 have d3:1≤ boxLower R j:=
   QB hR (Qw (Qc _) hL.le)
 have e8:1≤ boxUpper R j:=d3.trans (boxLower_le_upper hR j)
 let f:ℝ → ℝ:=fun x => ∑ d∈ IocF 0 ⌊x⌋₊,sqfreePhi W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (boxUpper R j)-ρ*lnR (boxUpper R j)|≤ C:=hC _ e8
 have hl:|f (boxLower R j)-ρ*lnR (boxLower R j)|≤ C:=hC _ d3
 have a5:lnR (boxUpper R j)-lnR (boxLower R j) = lnR R/(L:ℝ):=by
   unfold boxUpper boxLower
   rw [log_rpow s3,log_rpow s3,Nat.cast_add,cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:lnR (boxUpper R j) = lnR R/(L:ℝ):=by
     unfold boxUpper
     rw [log_rpow s3,hj]
     push_cast
     ring
   rw [logBox,Qv hj]
   change |f (boxUpper R j)-ρ*lnR R/(L:ℝ)|≤_
   rw [mul_div_assoc,← he]
   exact hh.trans (by linarith)
 · rw [logBox,Qk hj]
   have he:∑ d∈ IocF ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊,sqfreePhi W d =
       f (boxUpper R j)-f (boxLower R j):=by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (QD         (boxLower_le_upper hR j)),W9
         (Finset.Ioc_disjoint_Ioc_of_le Qz),add_sub_cancel_left]
   rw [he]
   rw [mul_div_assoc,← a5,mul_sub]
   have h6:f (boxUpper R j)-f (boxLower R j) -
       (ρ*lnR (boxUpper R j)-ρ*lnR (boxLower R j)) =
       (f (boxUpper R j)-ρ*lnR (boxUpper R j)) -
       (f (boxLower R j)-ρ*lnR (boxLower R j)):=by ring
   rw [h6]
   have d5:=ZL (f (boxUpper R j)-ρ*lnR (boxUpper R j)) 0
     (f (boxLower R j)-ρ*lnR (boxLower R j))
   simp only [sub_zero,zero_sub,abs_neg] at d5
   exact d5.trans (by linarith only [hh,hl])
def subsetProd (s:Finset T):ℕ:=
 ∏ p∈ s,(p:ℕ)
def subsetWt (s:Finset T):ℝ:=
 ∏ p∈ s,localWt p
lemma sum_sifted_subsets_eq (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊) :
   (∑ s∈(univF:Finset (Finset (sifted W R))).filter
     (λ   s ↦  subsetProd s∈ A),subsetWt s) =
       ∑ n∈ A,sqfreePhi W n:=by
 classical
 let T:=sifted W R
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (λ s ↦ subsetProd s∈ A)
 have a3:∀ s:Finset T,∀ p∈ s.map e,p.Prime:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact sifted_prime p.2
 have f8:∀ s:Finset T,∀ p∈ s.map e,¬ p∣ W:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact sifted_not_dvd p.2
 have n6 (s:Finset T):(∏ p∈ s.map e,p) = subsetProd s:=by rw [Xu]; rfl
 have c6:Injective (subsetProd (T:=T)):=by
   intro s t cj
   apply XT e
   rw [← primeFactors_prod (a3 s),← primeFactors_prod (a3 t),n6,n6,cj]
 have bg (s:Finset T):sqfreePhi W (subsetProd s) = subsetWt s:=by
   rw [← n6 s,sqfreePhi_prod_primes (a3 s) (f8 s),Xu]
   rfl
 calc
   _ = ∑ s∈ S,sqfreePhi W (subsetProd s):=
     sum_congr rfl (λ s _ ↦ (bg s).symm)
   _ = ∑ n∈ S.image subsetProd,sqfreePhi W n:= (Zl c6.injOn).symm
   _ = _:=by
     refine sum_subset (λ n hn ↦ ?_) (λ n hn ar ↦ ?_)
     · obtain ⟨s,hs,rfl⟩:=mem_imageF.mp hn
       exact (Qa.mp hs).2
     · by_contra c1
       have o7:Squarefree n ∧ n.Coprime W:=by
         by_contra h
         exact c1 (by simp [sqfreePhi,h])
       have b2:n.primeFactors ⊆ T:=by
         intro p hp
         obtain ⟨a2,aq,v7⟩:=mem_primeFactors.mp hp
         exact Qa.mpr ⟨memIocF.mpr ⟨a2.pos,
           (le_of_dvdN (pos_of_ne_zeroN v7) aq).trans (memIocF.mp (hA hn)).2⟩,
           a2,a2.coprime_iff_not_dvd.mp (o7.2.coprime_dvd_left aq)⟩
       let s:Finset T:=T.attach.filter (λ p ↦ (p:ℕ)∈ n.primeFactors)
       have hs:s.map e = n.primeFactors:=by
         ext p
         constructor
         · intro hx
           obtain ⟨p,hp,rfl⟩:=mem_map.mp hx
           exact (Qa.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p,b2 hp⟩,Qa.mpr
             ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
       have ie:subsetProd s = n:=by rw [← n6 s,hs,Nat.prod_primeFactors_of_squarefree o7.1]
       exact ar (mem_imageF.mpr ⟨s,Qa.mpr
         ⟨mem_univF _,ie.symm ▸ hn⟩,ie⟩)
def transposeSievePair :
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:= (univF.filter (λ p ↦ i∈(a p).1),
   univF.filter (λ p ↦ i∈(a p).2))
 invFun b p:= (univF.filter (λ i ↦ p∈(b i).1),
   univF.filter (λ i ↦ p∈(b i).2))
 left_inv a:=by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:=by
   funext i
   apply Prod.ext <;> ext p <;> simp
def sieveDiagonalCell {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ:=
 if some i = m then
   (if i∈ a then w else 1)*(if i∈ b then w else 1)
 else if (i∈ a↔ i∈ b) then (if i∈ a then w else 1) else 0
lemma sieveMask_mem {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) (i:ι) :
   i∈ sieveMask m a↔ some i≠ m ∧ i∈ a:=by
 cases m <;> simp [sieveMask]
lemma sieveDiagonal_eq_cells (w:ℝ) (m:Option ι) (a b:Finset ι) :
   sieveDiagonal w m (a,b) = ∏ i:ι,sieveDiagonalCell w m i a b:=by
 classical
 have he:sieveMask m a = sieveMask m b ↔
     ∀ i,some i≠ m → (i∈ a↔ i∈ b):=by
   rw [Finset.ext_iff]
   simp only [sieveMask_mem]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i = m
     · simp [hi]
     · simp [hi,h i hi]
 by_cases h:sieveMask m a = sieveMask m b
 · unfold sieveDiagonal
   rw [Qv h]
   have c5:∀ i:ι,sieveDiagonalCell w m i a b =
       (if i∈ a then w else 1)*(if some i = m ∧ i∈ b then w else 1):=by
     intro i
     by_cases hi:some i = m
     · simp [sieveDiagonalCell,hi]
     · simp [sieveDiagonalCell,hi,(he.mp h) i hi]
   simp only [c5,prod_mul_distrib]
   rw [← QY,← QY]
   simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
   have d0:(univF.filter    (λ i:ι ↦ some i = m ∧ i∈ b)).card =
       b.card-(sieveMask m b).card:=by
     have d4:univF.filter (λ i:ι ↦ some i = m ∧ i∈ b) =
         b.filter (λ i ↦ some i = m):=by ext i; simp [and_comm]
     rw [d4]
     have dw:b.filter (λ i ↦ some i≠ m) = sieveMask m b:=by
       ext i
       simp [sieveMask_mem,and_comm]
     have e1:=Finset.card_filter_add_card_filter_not
       (s:=b) (p:=fun i => some i = m)
     rw [dw] at e1
     omega
   rw [d0,← pow_add,← h]
   have d1:=h ▸ card_le_cardF (sieveMask_subset m b)
   congr 1
   omega
 · unfold sieveDiagonal
   rw [Qk h]
   obtain ⟨i,hn⟩:=ZW.mp (he.not.mp h)
   have hi:some i≠ m:=fun hi => hn (λ hh ↦ (hh hi).elim)
   have c3:¬ (i∈ a↔ i∈ b):=fun hh => hn (λ _ ↦ hh)
   symm
   exact Zj (mem_univF i) (by simp [sieveDiagonalCell,hi,c3])
def coordinateDiagonal {β ι:Type*} [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ:=
 if some i = m then (∏ p∈ st.1,w p)*(∏ p∈ st.2,w p)
 else if st.1 = st.2 then ∏ p∈ st.1,w p else 0
lemma prod_sieveDiagonal_transpose (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β,sieveDiagonal (w p) m (a p)) =
     ∏ i:ι,coordinateDiagonal w m i (transposeSievePair a i):=by
 classical
 have hc:(∏ p:β,sieveDiagonal (w p) m (a p)) =
     ∏ p:β,∏ i:ι,sieveDiagonalCell (w p) m i (a p).1 (a p).2:=by
   exact prod_congr rfl (λ p _ ↦ sieveDiagonal_eq_cells _ _ _ _)
 rw [hc,WB]
 refine prod_congr rfl (λ i _ ↦ ?_)
 let s:Finset β:=univF.filter (λ p ↦ i∈(a p).1)
 let t:Finset β:=univF.filter (λ p ↦ i∈(a p).2)
 change (∏ p:β,sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
   coordinateDiagonal w m i (s,t)
 by_cases hi:some i = m
 · simp only [sieveDiagonalCell,coordinateDiagonal,Qv hi,prod_mul_distrib]
   rw [← QY,← QY]
 · simp only [sieveDiagonalCell,coordinateDiagonal,Qk hi]
   have he:s = t ↔ ∀ p:β,i∈(a p).1↔ i∈(a p).2:=by
     rw [Finset.ext_iff]
     simp [s,t]
   by_cases h:s = t
   · rw [Qv h]
     simp only [Qv (he.mp h _)]
     rw [← QY]
   · rw [Qk h]
     obtain ⟨p,hp⟩:=ZW.mp (he.not.mp h)
     exact Zj (mem_univF p) (Qk hp)
lemma sum_sieveDiagonal_transpose (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι,v (transposeSievePair a)*∏ p:β,sieveDiagonal (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β,v b*∏ i:ι,coordinateDiagonal w m i (b i):=by
 apply sum_equivT transposeSievePair
 intro a
 rw [prod_sieveDiagonal_transpose]
def residueRange (N q a:ℕ):Finset ℕ:=
 (rangeF (N+1)).filter (λ n ↦ n ≡ a [MOD q])
lemma residueRange_card_bounds {N q a:ℕ} (hq:0 < q) :
   N/q≤(residueRange N q a).card ∧ (residueRange N q a).card≤ N/q+1:=by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (λ j ↦ q*j+a % q) (λ j hj ↦ ?_) ?_
   · change q*j+a % q∈ residueRange N q a
     have dl:=mem_rangeF.mp hj
     have hm:=mod_ltN a hq
     have f2:q*(j+1)≤ q*(N/q):=Zk q (by omega)
     have d1:=div_add_modN N q
     refine Qa.mpr ⟨mem_rangeF.mpr ?_,?_⟩
     · rw [Nat.mul_succ] at f2
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q = q*j+a % q at h
     have f2:q*i = q*j:=by omega
     exact Zq hq f2
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (λ n ↦ n/q) (λ n hn ↦ ?_) ?_
   · have c9:=mem_rangeF.mp (Qa.mp hn).1
     exact mem_rangeF.mpr (Zu (ZD (by omega)))
   · intro m hm n hn h
     change m/q = n/q at h
     have he:m % q = n % q:=
       (Qa.mp hm).2.trans (Qa.mp hn).2.symm
     rw [← div_add_modN m q,← div_add_modN n q,h,he]
lemma residueRange_error (hx:0≤ x) {q a:ℕ} (hq:0 < q) :
   |((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)|≤1:=by
 obtain ⟨hl,hu⟩:=residueRange_card_bounds (N:= ⌊x⌋₊) (a:=a) hq
 have m7:0≤ x/(q:ℝ):=Qw hx (Qc q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have th:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(residueRange ⌊x⌋₊ q a).card:=by exact_mod_cast hl
 have tg:((residueRange ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:=by exact_mod_cast hu
 rw [QJ]
 constructor
 · linarith [Qx (x/(q:ℝ))]
 · linarith [Q4 m7]
lemma residueInterval_error (hx:0≤ x) (e5:x≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)|≤2:=by
 have he:residueRange ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])) = residueRange ⌊y⌋₊ q a:=by
   ext n
   simp only [residueRange,mem_unionF,mem_filter,mem_rangeF,memIocF]
   have hh:=QD e5
   constructor
   · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
     · exact ⟨by omega,hr⟩
     · exact ⟨by omega,hr⟩
   · rintro ⟨hn,hr⟩
     by_cases c9:n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega,hr⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have kg:Disjoint (residueRange ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])):=by
   refine disjoint_leftF.mpr (λ n hn c9 ↦ ?_)
   have hl:=mem_rangeF.mp (Qa.mp hn).1
   have hh:= (memIocF.mp (Qa.mp c9).1).1
   omega
 have d4:=Finset.card_union_of_disjoint kg
 rw [he] at d4
 have o8:=congrArg (λ n:ℕ ↦ (n:ℝ)) d4
 push_cast at o8
 have e4:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):=by
   rw [X6]
   linarith only [o8]
 rw [e4]
 have d5:=ZL (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at d5
 exact d5.trans (by
   have h:=add_le_add (residueRange_error (hx.trans e5) (a:=a) hq)
     (residueRange_error hx (a:=a) hq)
   norm_num at h ⊢
   exact h)
def thetaAP (x:ℝ) (q a:ℕ):ℝ:=
 ∑ p∈(rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]),lnR p
def apError (x:ℝ) (q a:ℕ):ℝ:=
 |thetaAP x q a-x/(q.totient:ℝ)|
def coprimeResidues (q:ℕ):Finset ℕ:=
 (rangeF (q+2)).filter (λ a ↦ a.Coprime q)
lemma coprimeResidues_nonempty (q:ℕ):(coprimeResidues q).Nonempty:=
 ⟨1,Qa.mpr ⟨mem_rangeF.mpr (by omega),Nat.coprime_one_left _⟩⟩
def worstAPError (x:ℝ) (q:ℕ):ℝ:=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)
lemma exists_worst_ap_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ,a.Coprime q ∧ worstAPError x q = apError x q a:=by
 have h:=Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a,ha,he⟩:=mem_imageF.mp h
 exact ⟨a,(Qa.mp ha).2,he.symm⟩
lemma worstAPError_nonneg (x:ℝ) (q:ℕ):0≤ worstAPError x q:=by
 obtain ⟨a,-,ha⟩:=exists_worst_ap_residue x q
 exact ha ▸ Qg _
lemma apError_le_worst {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a≤ worstAPError x q:=by
 have a1:(a % q).Coprime q:=by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec,Nat.gcd_comm]
   exact ha
 have gl:a % q∈ coprimeResidues q:=
   Qa.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)),a1⟩
 have he:apError x q (a % q) = apError x q a:=by
   unfold apError thetaAP
   have fn:((rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]):=by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q)↔(_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [fn]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ gl)
lemma apError_crude (hx:2≤ x) {q a:ℕ} (hq:0 < q)
   (co:(q:ℝ)≤ x) :
   apError x q a≤(2*lnR x+1)*(x/(q.totient:ℝ)):=by
 have ao:(0:ℝ) < q:=cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:=cast_posN.mpr (Q3.mpr hq)
 have a5:0≤ lnR x:=log_nonnegR (by linarith)
 have d2:0≤ thetaAP x q a:=sum_nonneg (λ p _ ↦ log_natCast_nonneg p)
 have am:= (QJ.mp (residueRange_error (by linarith:0≤ x) (a:=a) hq)).2
 have nc:((residueRange ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):=by
   have h₁:1≤ x/(q:ℝ):= (le_div_iff₀ ao).mpr (by simpa using co)
   have h₂:x/(q:ℝ)≤ x/(q.totient:ℝ):=
     divLeft_le (by linarith) hφ (Q8.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a≤(2*(x/(q.totient:ℝ)))*lnR x:=by
   have b2:(rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]) ⊆
       residueRange ⌊x⌋₊ q a:=fun p hp =>
     Qa.mpr ⟨(Qa.mp hp).1,(Qa.mp hp).2.2⟩
   apply (Qd b2 (λ p _ _ ↦ log_natCast_nonneg p)).trans
   have m1:∀    p∈ residueRange ⌊x⌋₊ q a,lnR p≤ lnR x:=by
     intro p hp
     by_cases j4:p = 0
     · simpa [j4] using a5
     · have a2:=mem_rangeF.mp (Qa.mp hp).1
       exact Qu (cast_posN.mpr (pos_of_ne_zeroN j4))
         ((Q8.mpr (Wz a2)).trans (Q4 (by linarith)))
   calc
     _≤∑ _p∈ residueRange ⌊x⌋₊ q a,lnR x:=Qf m1
     _ = ((residueRange ⌊x⌋₊ q a).card:ℝ)*lnR x:=by simp [nsmul_eq_mul]
     _≤_:=mulR_le nc a5
 unfold apError
 rw [QJ]
 constructor <;> nlinarith only [d2,ht,Qw (show 0≤ x by linarith) hφ.le,
   Qe (Qw (show 0≤ x by linarith) hφ.le) a5]
lemma worstAPError_crude (hx:2≤ x) {q:ℕ} (hq:0 < q)
   (co:(q:ℝ)≤ x) :
   worstAPError x q≤(2*lnR x+1)*(x/(q.totient:ℝ)):=by
 obtain ⟨a,-,ha⟩:=exists_worst_ap_residue x q
 rw [ha]
 exact apError_crude hx hq co
def HasBombieriVinogradov:Prop:=
 ∀ A:ℝ,0 < A → ∃ B C:ℝ,∀ x:ℝ,2≤ x →
   ∀ a:ℕ → ℕ,(∀ q,(a q).Coprime q) →
     ∑ q∈ IccF 1 ⌊sqrtR x/lnR x^B⌋₊,apError x q (a q)
       ≤ C*x/lnR x^A
lemma sum_worstAPError {hbv:HasBombieriVinogradov} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ,∀ x:ℝ,2≤ x → ∀ Q:ℕ,Q ≤ ⌊sqrtR x/lnR x^B⌋₊ →
     ∑ q∈ IccF 1 Q,worstAPError x q≤ C*x/lnR x^A:=by
 obtain ⟨B,C,h⟩:=hbv A hA
 refine ⟨B,C,λ x hx Q hQ ↦ ?_⟩
 choose a ha he using (exists_worst_ap_residue x)
 have b1:=h x hx a ha
 calc
   _≤∑ q∈ IccF 1 ⌊sqrtR x/lnR x^B⌋₊,worstAPError x q:=
     Qd
       (λ q hq ↦ memIccF.mpr ⟨(memIccF.mp hq).1,(memIccF.mp hq).2.trans hQ⟩)
       (λ q _ _ ↦ worstAPError_nonneg x q)
   _≤_:=by simp_rw [he]; exact b1
def tupleBoxWt (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ:=
 ∑ a:ι → Fin L,c a*∏ i:ι,(if n i∈ logBox R (a i) then 1 else 0)
lemma tupleBoxWt_eq_sum_filter (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   tupleBoxWt R c n = ∑ a∈ univF.filter (λ a ↦ ∀ i,n i∈ logBox R (a i)),c a:=by
 classical
 unfold tupleBoxWt
 rw [sum_filter]
 refine sum_congr rfl (λ a _ ↦ ?_)
 by_cases ha:∀ i,n i∈ logBox R (a i)
 · simp [ha]
 · obtain ⟨i,hi⟩:=ZW.mp ha
   have he:(∏ j:ι,(if n j∈ logBox R (a j) then (1:ℝ) else 0)) = 0:=
     Zj (mem_univF i) (Qk hi)
   rw [he,mul_zero]
   exact (Qk ha).symm
lemma abs_tupleBoxWt_le (hR:1≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0≤ C)
   (hc:∀ a,|c a|≤ C) (n:ι → ℕ) :
   |tupleBoxWt R c n|≤ C:=by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 let S:Finset (ι → Fin L):=univF.filter (λ a ↦ ∀ i,n i∈ logBox R (a i))
 have b2:S.card≤1:=by
   apply XF.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (logBox_disj hR hn) ((Qa.mp ha).2 i)
     ((Qa.mp hb).2 i)
 calc
   _≤∑ a∈ S,|c a|:=Zd _ _
   _≤∑ _a∈ S,C:=Qf (λ a _ ↦ hc a)
   _≤ C:=by
     rw [sum_const,nsmul_eq_mul]
     exact (mulR_le (by exact_mod_cast b2) hC).trans_eq (one_mul _)
lemma tupleBoxWt_support (hL:0 < L) {R:ℝ} (hR:1≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i,(n i:ℝ)):tupleBoxWt R c n = 0:=by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 refine sum_eq_zero (λ a ha ↦ ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (logBox_product_le hL hR h (Qa.mp ha).2)
lemma integrate_two_product_wts {σ δ:Type*} [Fintype σ] [Fintype δ] (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ,a x*∏ i,f i (x i) (z i)) *
       (∑ y:ι → σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i) =
     ∑ x:ι → σ,∑ y:ι → σ,a x*b y *
       ∏ i,∑ t:δ,f i (x i) t*g i (y i) t*K i t:=by
 calc
   _ = ∑ z:ι → δ,∑ x:ι → σ,∑ y:ι → σ,
       a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
     refine sum_congr rfl (λ z _ ↦ ?_)
     rw [sum_mul,sum_mul]
     simp only [mul_sum,sum_mul]
     refine sum_congr rfl (λ x _ ↦ sum_congr rfl (λ y _ ↦ ?_))
     simp only [prod_mul_distrib]
     ring
   _ = _:=by
     rw [QX]
     refine sum_congr rfl (λ x _ ↦ ?_)
     rw [QX]
     refine sum_congr rfl (λ y _ ↦ ?_)
     rw [← mul_sum,← prod_sumT (λ i t ↦ f i (x i) t*g i (y i) t*K i t)]
def boxMass (W:ℕ) (R:ℝ) (j:Fin L):ℝ:=
 ∑ n∈ logBox R j,sqfreePhi W n
lemma sifted_box_mass (hR:1≤ R) (j:Fin L) :
   (∑ s:Finset (sifted W R),
     (if subsetProd s∈ logBox R j then 1 else 0)*subsetWt s) =
     boxMass W R j:=by
 simp
 rw [← sum_filter]
 exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)
lemma coordinateDiagonal_box_int {ι:Type*} [DecidableEq ι] {W L:ℕ} {R:ℝ} (hR:1≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (sifted W R) × Finset (sifted W R),
     (if subsetProd s.1∈ logBox R a then 1 else 0) *
       (if subsetProd s.2∈ logBox R b then 1 else 0) *
       coordinateDiagonal (λ p:sifted W R ↦ localWt p) m i s) =
     if some i = m then boxMass W R a*boxMass W R b
     else if a = b then boxMass W R a else 0:=by
 classical
 let T:=sifted W R
 let f:Finset T → ℝ:=fun s => if subsetProd s∈ logBox R a then 1 else 0
 let g:Finset T → ℝ:=fun s => if subsetProd s∈ logBox R b then 1 else 0
 change (∑ s:Finset T × Finset T,f s.1*g s.2 *
   coordinateDiagonal (λ p:T ↦ localWt p) m i s) = _
 rw [sum_prod_type]
 by_cases hi:some i = m
 · simp only [coordinateDiagonal,Qv hi]
   have hp:∀ s t:Finset T,
       f s*g t*(subsetWt s*subsetWt t) =
       (f s*subsetWt s)*(g t*subsetWt t):=fun _ _ => by ring
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(subsetWt s*subsetWt t)) = _
   simp_rw [hp]
   rw [← Finset.sum_mul_sum,sifted_box_mass hR a,sifted_box_mass hR b]
 · simp only [coordinateDiagonal,Qk hi]
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(if s = t then subsetWt s else 0)) = _
   simp [Finset.sum_ite_eq,if_true]
   by_cases c3:a = b
   · subst b
     rw [Qv rfl,← sifted_box_mass hR a]
     refine sum_congr rfl (λ s _ ↦ ?_)
     dsimp only [f,g]
     split <;> simp
   · rw [Qk c3]
     refine sum_eq_zero (λ s _ ↦ ?_)
     by_cases ha:subsetProd s∈ logBox R a
     · have hb:subsetProd s ∉ logBox R b:=fun hb =>
         disjoint_leftF.mp (logBox_disj hR c3) ha hb
       simp [f,g,ha,hb]
     · simp [f,g,ha]
def boxMomentPoly (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ:=
 ∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)
lemma diagonal_eq_boxMomentPoly (hR:1≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:sifted W R → Finset ι × Finset ι,
     (let z':=transposeSievePair z
      tupleBoxWt R c (λ i ↦ subsetProd (z' i).1) *
      tupleBoxWt R c (λ i ↦ subsetProd (z' i).2)) *
        ∏ p:sifted W R,sieveDiagonal (localWt p) m (z p)) =
     boxMomentPoly c m (boxMass W R):=by
 rw [sum_sieveDiagonal_transpose (v:=fun z =>
   tupleBoxWt R c (λ i ↦ subsetProd (z i).1) *
   tupleBoxWt R c (λ i ↦ subsetProd (z i).2))]
 unfold tupleBoxWt boxMomentPoly
 let T:=sifted W R
 rw [integrate_two_product_wts c c
   (λ _ j (s:Finset T × Finset T) ↦ if subsetProd s.1∈ logBox R j then 1 else 0)
   (λ _ j (s:Finset T × Finset T) ↦ if subsetProd s.2∈ logBox R j then 1 else 0)
   (λ i ↦ coordinateDiagonal (λ p:T ↦ localWt p) m i)]
 refine sum_congr rfl (λ a _ ↦ sum_congr rfl (λ b _ ↦ ?_))
 congr 1
 exact prod_congr rfl (λ i _ ↦ coordinateDiagonal_box_int hR m i (a i) (b i))
lemma modEq_prod_iff {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (a1:Set.Pairwise (S:Set ι) (λ i j ↦ (q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i∈ S,q i] ↔ ∀ i∈ S,a ≡ b [MOD q i]:=by
 induction S using Finset.induction with
 | empty => simp [ModEq,Nat.mod_one]
 | insert i S hi ih =>
   have b2:=
     a1.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have gh:=
     QM                     (λ   j hj ↦  a1 (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul gh,ih b2]
   simp
lemma exists_sieve_residue {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p∈ S,p.Prime) (f8:∀ p∈ S,¬ p∣ W) (a:ℕ → ℕ) :
   ∃ z:ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈ S,p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p∈ S,p∣ n+a p):=by
 classical
 let L:=insert 0 S
 let q:ℕ → ℕ:=fun p => if p = 0 then W else p
 let r:ℕ → ℕ:=fun p => if p = 0 then ν else p*(a p+1)-a p
 have b0:0 ∉ S:=fun h => (hp 0 h).ne_zero rfl
 have hq:∀ p∈ L,q p≠0:=by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have j4:= (hp p h).ne_zero
     simpa [q,j4] using j4
 have a1:Set.Pairwise   (L:Set ℕ) (λ p s ↦ (q p).Coprime (q s)):=by
   intro p nu s ng c1
   rcases mem_insertF.mp nu with (rfl | m6) <;>
     rcases mem_insertF.mp ng with (rfl | u7)
   · exact (c1 rfl).elim
   · simpa [q,(hp s u7).ne_zero] using ((hp s u7).coprime_iff_not_dvd.mpr (f8 s u7)).symm
   · simpa [q,(hp p m6).ne_zero] using (hp p m6).coprime_iff_not_dvd.mpr (f8 p m6)
   · simpa [q,(hp p m6).ne_zero,(hp s u7).ne_zero] using
       (QL (hp p m6) (hp s u7)).mpr c1
 let z:=Nat.chineseRemainderOfFinset r q L hq a1
 refine ⟨z,λ n ↦ ?_⟩
 have b4:∏ p∈ L,q p = W*(∏ p∈ S,p):=by
   rw [show L = insert 0 S from rfl,prod_insert b0]
   simp only [q,Qv rfl]
   congr 1
   exact prod_congr rfl (λ p h ↦ Qk (hp p h).ne_zero)
 rw [← b4,modEq_prod_iff L q a1]
 have c5:(∀ p∈ L,n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p∈ L,n ≡ r p [MOD q p]:=
   ⟨λ h p hp ↦ (h p hp).trans (z.2 p hp),λ h p hp ↦ (h p hp).trans (z.2 p hp).symm⟩
 rw [c5]
 have j0:∀ p∈ S,(n ≡ r p [MOD q p])↔ p∣ n+a p:=by
   intro p m6
   have pp:=hp p m6
   have d1:a p≤ p*(a p+1):=by
     have:=Zh (a p+1) pp.one_le
     omega
   have d6:p∣ r p+a p:=by
     rw [show r p = p*(a p+1)-a p from Qk pp.ne_zero,Wm d1]
     exact dvd_mul_right _ _
   have hz:=modEq_zero_iff_dvd.mpr d6
   change (n ≡ r p [MOD if p = 0 then W else p])↔_
   rw [Qk pp.ne_zero,← modEq_zero_iff_dvd]
   exact ⟨λ h ↦ (h.add_right _).trans hz,
     λ h ↦ QW _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_,λ p hp ↦ (j0 p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q,r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn,hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q,r] using hn
   · exact (j0 p hp).mpr (hs p hp)
lemma sieve_residue_shift_coprime (S:Finset ℕ)
   (hp:∀ p∈ S,p.Prime) (hn:∀ p∈ S,¬ p∣ W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p∈ S,p∣ z+a p)
   (hc:(ν+c).Coprime W)
   (a8:∀ p∈ S,a p % p≠ c % p) :
   (z+c).Coprime (W*∏ p∈ S,p):=by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p,n9,dz,x1⟩:=Xh.mp h
   have g4:= ((hz.1.of_dvd x1).add_right c).symm.trans (modEq_zero_iff_dvd.mpr dz)
   exact n9.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp g4) x1 |>.trans (by rw [hc.gcd_eq_one]))
 · apply QM
   intro p cv
   rw [W8,(hp p cv).coprime_iff_not_dvd]
   intro dz
   have h₁:=modEq_zero_iff_dvd.mpr (hz.2 p cv)
   have h₂:=modEq_zero_iff_dvd.mpr dz
   exact a8 p cv (Za z (h₁.trans h₂.symm))
lemma thetaAP_interval (hx:0≤ x) (e5:x≤ y)
   (q a c:ℕ) :
   (∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]),primeLog (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):=by
 classical
 let P:ℕ → Prop:=fun p => p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).filter
   (λ n ↦ (n+c).Prime)
 have he:(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]),primeLog (n+c)) =
     ∑ n∈ S,lnR ((n+c:ℕ):ℝ):=by simp only [S,sum_filter,primeLog]
 rw [he]
 have km:(∑   n∈ S,lnR ((n+c:ℕ):ℝ)) = ∑ p∈ I,lnR p:=by
   refine WA (λ n ↦ n+c) (λ p ↦ p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases Qa.mp hn with ⟨hn,a3⟩
     rcases Qa.mp hn with ⟨hn,ha⟩
     rcases memIocF.mp hn with ⟨hl,hu⟩
     exact Qa.mpr ⟨memIocF.mpr ⟨by omega,by omega⟩,
       a3,ha.add_right c⟩
   · intro p hp
     obtain ⟨hi,a3,ha⟩:=Qa.mp hp
     obtain ⟨hl,hu⟩:=memIocF.mp hi
     have cu:p-c+c = p:=by omega
     have g4:=QW c (cu.symm ▸ ha)
     exact Qa.mpr ⟨Qa.mpr
       ⟨memIocF.mpr ⟨by omega,by omega⟩,g4⟩,cu.symm ▸ a3⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (Qa.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [km,thetaAP,thetaAP,Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans e5)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p∈ A,lnR p)-∑ p∈ B,lnR p
 have tc:=QD e5
 have hu:B ∪ I = A:=by
   ext n
   simp [B,I,A,mem_unionF,memIocF]
   constructor
   · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
     · exact ⟨by omega,hp⟩
     · exact ⟨by omega,hp⟩
   · rintro ⟨hh,hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega,hp⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:=by
   apply disjoint_leftF.mpr
   intro p hp a2
   have hl:=mem_rangeF.mp (Qa.mp hp).1
   have hr:= (memIocF.mp (Qa.mp a2).1).1
   omega
 rw [← hu,W9 hd,add_sub_cancel_left]
lemma primeResidueInterval_error (hx:0≤ x) (e5:x≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]),primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     worstAPError (y+c) q+worstAPError (x+c) q:=by
 rw [thetaAP_interval hx e5]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):=by
   rw [X6,add_div,add_div]
   ring
 rw [he]
 have d5:=ZL
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at d5
 exact d5.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))
lemma card_le_one_cases {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1) :
   s = ∅ ∨ ∃ i,s = {i}:=by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i,Finset.Subset.antisymm (λ j hj ↦ mem_singletonF.mpr
     (XF.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def localSieveCoeff {ι:Type*} [DecidableEq ι] (p:ℝ) (r d:Finset ι):ℝ:=
 if r.card≤1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def pairMean {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e
   then (m.elim p (λ _ ↦ p-1))⁻¹ else 0
lemma localSieveCoeff_empty (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,localSieveCoeff p ∅ d*f d) = f ∅:=by
 rw [sum_eq_single ∅]
 · simp [localSieveCoeff]
 · intro d _ hd
   have hn:¬d ⊆ ∅:=fun h => hd (Wd.mp h)
   simp [localSieveCoeff,hn]
 · simp
lemma localSieveCoeff_singleton (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι,localSieveCoeff p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):=by
 classical
 rw [← sum_subset (s₁:= (univF.filter (λ d:Finset ι ↦ d ⊆ {i})))
   (QT _ _)]
 · have he:(univF.filter (λ d:Finset ι ↦ d ⊆ {i})) = {∅,{i}}:=by
     ext d
     simp [Finset.subset_singleton_iff]
   rw [he,ZJ (by simp),XR]
   simp [localSieveCoeff]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:=fun h => hd (Qa.mpr ⟨mem_univF _,h⟩)
   simp [localSieveCoeff,hn]
lemma sieveMask_singleton {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   sieveMask m {i} = if some i = m then ∅ else {i}:=by
 by_cases h:some i = m
 · subst m
   simp [sieveMask]
 · cases m with
   | none => simp [sieveMask]
   | some j =>
     rw [Qk h]
     ext a
     have e0:i≠ j:=fun he => h (congrArg some he)
     simp [sieveMask,mem_eraseF,mem_singletonF,and_iff_right_of_imp
       (λ ha:a = i ↦ ha ▸ e0)]
lemma pairMean_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   pairMean p m (∅:Finset ι) ∅ = 1:=by simp [pairMean]
lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   pairMean p m d e = if some i = m then 0 else (m.elim p (λ _ ↦ p-1))⁻¹:=by
 unfold pairMean
 rw [h,sieveMask_singleton]
 by_cases hi:some i = m <;> simp [hi]
lemma pairMean_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (e0:i≠ j) :
   pairMean p m {i} {j} = 0:=by
 have y6:({i} ∪ {j}:Finset ι).card = 2:=by
   rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using e0)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:=fun h => by simp [h] at y6
 unfold pairMean
 rw [Qk he,Qk (λ h ↦ by have:=h.1; omega)]
lemma local_kernel_as_coeff_sum (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι,∑ e:Finset ι,localSieveCoeff p a d*localSieveCoeff p b e *
     pairMean p m d e) = sieveKernel p m (a,b):=by
 classical
 by_cases ha:a.card≤1
 · by_cases hb:b.card≤1
   · let q:=m.elim p (λ _ ↦ p-1)
     let M:=pairMean p m
     let C:=localSieveCoeff (ι:= ι) p
     have b1:(∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e) =
         ∑ d:Finset ι,C a d*(∑ e:Finset ι,C b e*M d e):=by
       refine sum_congr rfl (λ d _ ↦ ?_)
       simp only [mul_sum,mul_assoc]
     rw [b1]
     rcases card_le_one_cases ha with (rfl | ⟨i,rfl⟩) <;>
       rcases card_le_one_cases hb with (rfl | ⟨j,rfl⟩)
     · cases m <;> simp [C,M,localSieveCoeff_empty,pairMean_empty,sieveKernel,sieveMask]
     · dsimp only [C,M]
       rw [localSieveCoeff_empty,localSieveCoeff_singleton,pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [sieveKernel,sieveMask_singleton,h,show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_empty]
       rw [pairMean_empty,pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [sieveKernel,sieveMask_singleton,h,show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_singleton]
       rw [pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases e0:i = j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [sieveKernel,sieveMask_singleton,hi,div_eq_mul_inv,pow_succ] <;> ring
       · rw [pairMean_two p m e0]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (e0 (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [sieveKernel,sieveMask_singleton,hi,hj,Ne.symm e0,Finset.inter_singleton,
           div_eq_mul_inv,pow_succ] <;> ring
   · simp [localSieveCoeff,sieveKernel,hb]
 · simp [localSieveCoeff,sieveKernel,ha]
def expandedSieveWt (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ:=
 ∑ r:β → Finset ι,y r*∏ j:β,localSieveCoeff (p j) (r j) (d j)
-- Reindex a pair of global configurations by its local pair at each prime.
lemma sum_pair_configurations {β α:Type*} [Fintype β] [DecidableEq β] [Fintype α] (F:(β → α) → (β → α) → ℝ) :
    (∑ z:β → α × α,F (λ j ↦ (z j).1) (λ j ↦ (z j).2)) =
      ∑ x,∑ y,F x y:=by
  rw [← XD F]
  exact sum_equivT (Equiv.arrowProdEquivProdArrow β (λ _ ↦ α) (λ _ ↦ α)) _ _ (λ _ ↦ rfl)
lemma expanded_modelMoment_eq_kernel (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι,∑ e:β → Finset ι,
     expandedSieveWt p y d*expandedSieveWt p y e *
       ∏ j:β,pairMean (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι,y (λ j ↦ (a j).1)*y (λ j ↦ (a j).2) *
       ∏ j:β,sieveKernel (p j) m (a j):=by
 classical
 rw [← sum_pair_configurations (λ d e ↦ expandedSieveWt p y d*expandedSieveWt p y e *
       ∏ j,pairMean (p j) m (d j) (e j))]
 unfold expandedSieveWt
 rw [integrate_two_product_wts y y
       (λ j r (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) r z.1)
       (λ j s (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) s z.2)
       (λ j z ↦ pairMean (p j) m z.1 z.2)]
 simp_rw [sum_prod_type,local_kernel_as_coeff_sum]
 exact (sum_pair_configurations (λ r s ↦ y r*y s*∏ j,sieveKernel (p j) m (r j,s j))).symm
def transposeSieveSets {β ι:Type*} [Fintype β] [DecidableEq ι] (a:β → Finset ι) (i:ι):Finset β:=
 univF.filter (λ p ↦ i∈ a p)
def selPrimes {ι:Type*} [DecidableEq ι] (a:T → Finset ι):Finset T:=
 univF.filter (λ p ↦ a p ≠ ∅)
lemma subsetProd_mono (hT:∀ p∈ T,0 < p) {s t:Finset T} (cj:s ⊆ t) :
   subsetProd s≤ subsetProd t:=
 Finset.prod_le_prod_of_subset_of_one_le' cj (λ p _ _ ↦ hT p p.2)
lemma selPrimes_le_product (hT:∀ p∈ T,0 < p) (a:T → Finset ι) :
   subsetProd (selPrimes a) ≤
     ∏ i:ι,subsetProd (transposeSieveSets a i):=by
 classical
 unfold subsetProd selPrimes transposeSieveSets
 simp only [QY]
 rw [WB]
 refine Finset.prod_le_prod' (λ p _ ↦ ?_)
 rw [← QY,Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [Qv h]
   have hc:=Xn.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)
def boxArrayWt (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ:=
 tupleBoxWt R c (λ i ↦ subsetProd (transposeSieveSets a i))
lemma boxArrayWt_support (hT:∀ p∈ T,0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0)
   {r:T → Finset ι} (hr:boxArrayWt R c r≠0) :
   (subsetProd (selPrimes r):ℝ)≤ R:=by
 by_contra! h
 apply hr
 unfold boxArrayWt
 apply tupleBoxWt_support hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast selPrimes_le_product hT r
lemma expandedSieveWt_support (hT:∀ p∈ T,0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r,y r≠0 → (subsetProd (selPrimes r):ℝ)≤ R)
   {d:T → Finset ι} (hd:expandedSieveWt (λ p:T ↦ (p:ℕ)) y d≠0) :
   (∀ p,(d p).card≤1) ∧ (subsetProd (selPrimes d):ℝ)≤ R:=by
 classical
 obtain ⟨r,hr⟩:∃ r:T → Finset ι,y r*∏ p:T,
     localSieveCoeff (p:ℕ) (r p) (d p)≠0:=by
   by_contra! hh
   exact hd (sum_eq_zero (λ r _ ↦ hh r))
 have cm:∀ p:T,(r p).card≤1 ∧ d p ⊆ r p:=by
   intro p
   by_contra h
   have b0:localSieveCoeff (p:ℕ) (r p) (d p) = 0:=Qk h
   exact hr (by rw [Zj (mem_univF p) b0,mul_zero])
 have ni:y r≠0:=fun h => hr (by rw [h,zero_mul])
 have b2:selPrimes d ⊆ selPrimes r:=by
   intro p hp
   have j7:= (Qa.mp hp).2
   apply Qa.mpr
   refine ⟨mem_univF _,λ he ↦ ?_⟩
   exact j7 (Wd.mp (he ▸ (cm p).2))
 exact ⟨λ p ↦ (card_le_cardF (cm p).2).trans (cm p).1,
   (Q8.mpr (subsetProd_mono hT b2)).trans (hy r ni)⟩
def boxScale (W L:ℕ) (R:ℝ):ℝ:=
 ((W.totient:ℝ)/(W:ℝ))*lnR R/(L:ℝ)
lemma boxScale_pos (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < boxScale W L R:=
 div_pos (mul_pos (div_pos (cast_posN.mpr (Q3.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)
lemma tendsto_boxScale_atTop (hW:0 < W) (hL:0 < L) :
   Tendsto (boxScale W L) atTop atTop:=by
 have hρ:(0:ℝ) < W.totient/(W:ℝ):=
   div_pos (cast_posN.mpr (Q3.mpr hW)) (cast_posN.mpr hW)
 have ht:=tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)
lemma tendsto_boxMass_div_scale (hW:0 < W) (j:Fin L) :
   Tendsto (λ R:ℝ ↦ boxMass W R j/boxScale W L R) atTop (𝓝 1):=by
 obtain ⟨C,_,hC⟩:=logBox_mass_asymp hW
 have hL:=Zt j.isLt
 have t9:∀ᶠ R:ℝ in atTop,|boxMass W R j-boxScale W L R|≤ C:=by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:=
   tendsto_bdd_div_atTop_nhds_zero
     (t9.mono (λ t h ↦ (QJ.mp h).1))
     (t9.mono (λ t h ↦ (QJ.mp h).2))
     (tendsto_boxScale_atTop hW hL)
 have m3:=ht.add (QZ (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(λ R:ℝ ↦ (boxMass W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (λ R:ℝ ↦ boxMass W R j/boxScale W L R):=by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [X6,div_self (boxScale_pos hW hL hR).ne',sub_add_cancel]
 simpa only [zero_add] using m3.congr' he
def sieveDegree {ι:Type*} [Fintype ι] (m:Option ι):ℕ:=
 Fintype.card ι+m.elim 0 (λ _ ↦ 1)
lemma boxMomentPoly_scale (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   boxMomentPoly c m (λ j ↦ u*x j) =
     u^sieveDegree m*boxMomentPoly c m x:=by
 classical
 have b4:(∏    i:ι,u*(if some i = m then u else 1)) = u^sieveDegree m:=by
   rw [prod_mul_distrib,prod_const,card_univ]
   cases m with
   | none => simp [sieveDegree]
   | some j =>
     rw [show (∏ i:ι,if some i = some j then u else 1) = u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [sieveDegree,pow_succ]
 unfold boxMomentPoly
 simp only [mul_sum]
 refine sum_congr rfl (λ a _ ↦ sum_congr rfl (λ b _ ↦ ?_))
 have c5:∀     i:ι,
     (if some i = m then (u*x (a i))*(u*x (b i))
       else if a i = b i then u*x (a i) else 0) =
     (u*(if some i = m then u else 1)) *
       (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0):=by
   intro i
   by_cases hi:some i = m
   · simp only [hi,if_true]
     ring
   · by_cases c3:a i = b i <;> simp [hi,c3]
 simp only [c5,prod_mul_distrib,b4]
 ring
lemma tendsto_normalized_boxMoment (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (λ R:ℝ ↦ boxMomentPoly c m (λ j ↦ boxMass W R j/boxScale W L R))
     atTop (𝓝 (boxMomentPoly c m (λ _ ↦ 1))):=by
 unfold boxMomentPoly
 apply tendsto_finsetSum _ (λ a _ ↦ ?_)
 apply tendsto_finsetSum _ (λ b _ ↦ ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (λ i _ ↦ ?_)
 have h₁:=tendsto_boxMass_div_scale hW (a i)
 have h₂:=tendsto_boxMass_div_scale hW (b i)
 by_cases hi:some i = m
 · simpa only [hi,if_true] using h₁.mul h₂
 · by_cases c3:a i = b i
   · simpa only [hi,if_false,c3,if_true] using h₁
   · simpa only [hi,if_false,c3] using
       (QZ (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))
lemma boxMomentPoly_one_none (c:(ι → Fin L) → ℝ) :
   boxMomentPoly c (none:Option ι) (λ _ ↦ 1) = ∑ a:ι → Fin L,(c a)^2:=by
 classical
 unfold boxMomentPoly
 simp only [Option.some_ne_none,if_false]
 refine sum_congr rfl (λ a _ ↦ ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have c1:¬ ∀ i,a i = b i:=fun h => hb (funext h).symm
   obtain ⟨i,hi⟩:=ZW.mp c1
   rw [Zj (mem_univF i) (Qk hi),mul_zero]
 · simp
lemma sum_agree_off_coordinate {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b∈(univF:Finset (ι → σ)).filter (λ b ↦ ∀ i,i≠ m → a i = b i),c b) =
     ∑ j:σ,c (update a m j):=by
 classical
 refine WA (λ b:ι → σ ↦ b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact Qa.mpr ⟨mem_univF _,λ i hi ↦ (QC hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [QC hi]
     exact (Qa.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [QC hi]
     exact ((Qa.mp hb).2 i hi).symm
lemma boxMomentPoly_one_some (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   boxMomentPoly c (some m) (λ _ ↦ 1) =
     ∑ a∈(univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀),
       (∑ j:Fin L,c (update a m j))^2:=by
 classical
 unfold boxMomentPoly
 have b4    (a b:ι → Fin L) :
     (∏ i:ι,(if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) =
       if ∀ i,i≠ m → a i = b i then 1 else 0:=by
   by_cases h:∀ i,i≠ m → a i = b i
   · rw [Qv h]
     apply Wp
     intro i _
     by_cases hi:i = m
     · simp [hi]
     · simp [hi,h i hi]
   · rw [Qk h]
     obtain ⟨i,hh⟩:=ZW.mp h
     have hi:i≠ m:=fun he => hh (λ hn ↦ (hn he).elim)
     have c3:a i≠ b i:=fun he => hh (λ _ ↦ he)
     exact Zj (mem_univF i) (by simp [hi,c3])
 change (∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) = _
 simp_rw [b4,mul_assoc,← mul_sum]
 have dm     (a:ι → Fin L) :
     (∑ b:ι → Fin L,c b*(if ∀ i,i≠ m → a i = b i then 1 else 0)) =
       ∑ j:Fin L,c (update a m j):=by
   simp
   rw [← sum_filter]
   exact sum_agree_off_coordinate a m c
 simp_rw [dm]
 let U:= (univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀)
 let e:(ι → Fin L) ≃ U × Fin L:=
   { toFun:=fun a => (⟨update a m j₀,by simp [U]⟩,a m)
     invFun:=fun af => update af.1 m af.2
     left_inv:=fun a => by
       funext i
       by_cases hi:i = m <;> simp [hi,QC]
     right_inv:=fun af => by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:= (Qa.mp af.1.2).2
         by_cases hi:i = m <;> simp [hi,ha,QC]
       · simp }
 have d4:(∑  a:ι → Fin L,c a*∑ j:Fin L,c (update a m j)) =
     ∑ af:U × Fin L,c (update af.1 m af.2) *
       ∑ j:Fin L,c (update af.1 m j):=by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L,c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L,c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [d4,sum_prod_type]
 change _ = ∑ a∈ U,_
 rw [Wo U (λ _ ↦ Iff.rfl)]
 refine sum_congr rfl (λ a _ ↦ ?_)
 change (∑ y:Fin L,c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L,c (update (a:ι → Fin L) m j)) = _
 rw [← sum_mul,pow_two]
lemma localSieveCoeff_sum_abs_le {p:ℝ} (hp:2≤ p) (d:Finset ι) :
   (∑ r:Finset ι,|localSieveCoeff p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:=by
 classical
 let w:= (p-1)⁻¹
 have hw:0≤ w:=QS.mpr (by linarith)
 by_cases hd:d.card≤1
 · rcases card_le_one_cases hd with (rfl | ⟨i,rfl⟩)
   · rw [← sum_pow_card_finset w]
     refine Qf (λ r _ ↦ ?_)
     unfold localSieveCoeff
     split
     · rw [Finset.card_empty,pow_zero,mul_one,Qh (Q5 hw _)]
     · rw [ZP]
       exact Q5 hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
         ring
       simp [localSieveCoeff,Finset.Subset.rfl,if_true,abs_mul,abs_neg,Qh (show 0≤(p-1)⁻¹ from hw),Qh (show 0≤ p by linarith)]
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (XQ.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card≤1 ∧ ({i}:Finset ι) ⊆ r):=by
         rintro ⟨hc,b2⟩
         exact hr (Zg b2 (by simpa using hc)).symm
       rw [localSieveCoeff,Qk h,ZP]
     · simp
 · have hz:∀ r:Finset ι,localSieveCoeff p r d = 0:=by
     intro r
     unfold localSieveCoeff
     rw [Qk (λ h ↦ hd ((card_le_cardF h.2).trans h.1))]
   simp [hz]
   exact Q5 (by linarith) _
lemma expandedSieveWt_abs_le (hT:∀ p∈ T,2≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hy:∀ r,|y r|≤ C) (d:T → Finset ι) :
   |expandedSieveWt (λ p:T ↦ (p:ℕ)) y d| ≤
     C*(∏ p:T,(1+localWt p))^Fintype.card ι:=by
 classical
 unfold expandedSieveWt
 calc
     _≤∑ r:T → Finset ι,|y r*∏ p:T,localSieveCoeff (p:ℕ) (r p) (d p)|:=
       Zd _ _
     _≤∑ r:T → Finset ι,C*∏ p:T,|localSieveCoeff (p:ℕ) (r p) (d p)|:=by
       refine Qf (λ r _ ↦ ?_)
       rw [abs_mul,Finset.abs_prod]
       exact mulR_le (hy r) (QK (λ _ _ ↦ Qg _))
     _ = C*∏ p:T,(∑ a:Finset ι,|localSieveCoeff (p:ℕ) a (d p)|):=by
       rw [← mul_sum,← prod_sumT (λ (p:T) (r:Finset ι) ↦
         |localSieveCoeff (p:ℕ) r (d p)|)]
     _≤_:=by
       rw [← prod_pow]
       apply mulL_le _ hC
       refine prod_le_prod (λ p _ ↦ sum_nonneg (λ _ _ ↦ Qg _)) (λ p _ ↦ ?_)
       exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)
lemma selPrimes_union_value_le (hT:∀ p∈ T,0 < p)
   (s t:Finset T) :
   subsetProd (s ∪ t)≤ subsetProd s*subsetProd t:=by
 classical
 have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p:T => (p:ℕ))
 change subsetProd (s ∪ t)*subsetProd (s ∩ t) =
   subsetProd s*subsetProd t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (Zi (λ p _ ↦ hT p p.2))
lemma count_supported_sels (hT:∀ p∈ T,2≤ p) {R:ℝ} (hR:0≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d∈ S,(∀ p,(d p).card≤1) ∧ (subsetProd (selPrimes d):ℝ)≤ R) :
   (S.card:ℝ)≤ R*(∏ p:T,(1+localWt p))^Fintype.card ι:=by
 classical
 let g:T → Finset ι → ℝ:=fun p d => (localWt p)^d.card
 have di:∀ p:T,0≤ localWt p:=by
   intro p
   have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
   exact QS.mpr (by linarith)
 calc
   _ = ∑ _d∈ S,(1:ℝ):=by simp
   _≤∑ d∈ S,R*∏ p:T,g p (d p):=by
     refine Qf (λ d hd ↦ ?_)
     obtain ⟨k9,qx⟩:=hS d hd
     have d2:(0:ℝ) < subsetProd (selPrimes d):=by exact cast_posN.mpr (Zi (λ p _ ↦ by have:=hT p p.2; omega))
     have b4:((subsetProd    (selPrimes d):ℕ):ℝ)⁻¹≤∏ p:T,g p (d p):=by
       rw [subsetProd,cast_prod,← prod_inv_distrib,selPrimes,QY]
       refine prod_le_prod (λ p _ ↦ by split <;> positivity) (λ p _ ↦ ?_)
       by_cases hp:d p = ∅
       · simp [hp,g]
       · have hc:=le_antisymm (k9 p)
           (Xn.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp [Qv hp,g,hc]
         have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (subsetProd (selPrimes d):ℝ) *
           (subsetProd (selPrimes d):ℝ)⁻¹:= (mul_inv_cancel₀ d2.ne').symm
       _≤ R*(∏ p:T,g p (d p)):=mul_le_mul qx b4 (QS.mpr d2.le) hR
   _≤∑ d:T → Finset ι,R*∏ p:T,g p (d p):=
     Qd                             (subset_univ _) (λ   d _ _ ↦
       Qe hR (QK (λ p _ ↦ Q5 (di p) _)))
   _ = _:=by
     rw [← mul_sum,← prod_sumT g,← prod_pow]
     simp only [g,sum_pow_card_finset]
def selRootWt {ι:Type*} {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:=by
 classical
 exact if ∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i then 1 else 0
lemma selRootWt_mul {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   selRootWt h n d*selRootWt h n e =
     selRootWt h n (λ p ↦ d p ∪ e p):=by
 classical
 have he:(∀ p:T,∀ i∈ d p ∪ e p,(p:ℕ)∣ n+h i) ↔
     (∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i) ∧ (∀ p:T,∀ i∈ e p,(p:ℕ)∣ n+h i):=by
   constructor
   · exact λ hh ↦ ⟨λ p i hi ↦ hh p i (XJ _ hi),
       λ p i hi ↦ hh p i (XE _ hi)⟩
   · rintro ⟨hd,he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold selRootWt
 by_cases hd:∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i
 · by_cases h6:∀ p:T,∀ i∈ e p,(p:ℕ)∣ n+h i
   · rw [Qv hd,Qv h6,Qv (he.mpr ⟨hd,h6⟩),one_mul]
   · rw [Qv hd,Qk h6,Qk (λ h ↦ h6 (he.mp h).2),mul_zero]
 · rw [Qk hd,Qk (λ h ↦ hd (he.mp h).1),zero_mul]
def sieveObservable {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ:=
 m.elim 1 (λ i ↦ primeLog (n+h i))
def sieveObservedWt (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ:=
 ∑ d:T → Finset ι,coeff d*selRootWt h n d
lemma sum_observedMoment_expanded (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n∈ S,sieveObservedWt h coeff n^2*sieveObservable h m n) =
     ∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
       ∑ n∈ S,selRootWt h n (λ p ↦ d p ∪ e p)*sieveObservable h m n:=by
 classical
 calc
   _ = ∑ n∈ S,∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
         (selRootWt h n (λ p ↦ d p ∪ e p)*sieveObservable h m n):=by
     refine sum_congr rfl (λ n _ ↦ ?_)
     rw [pow_two,sieveObservedWt,Finset.sum_mul_sum,sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (λ d _ ↦ sum_congr rfl (λ e _ ↦ ?_))
     rw [← selRootWt_mul]
     ring
   _ = _:=by
     rw [QX]
     refine sum_congr rfl (λ d _ ↦ ?_)
     rw [QX]
     refine sum_congr rfl (λ e _ ↦ ?_)
     rw [mul_sum]
def selMod {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (W:ℕ) (d:T → Finset ι):ℕ:=
 W*subsetProd (selPrimes d)
lemma phi_selMod (hp:∀ p∈ T,p.Prime) (f8:∀ p∈ T,¬ p∣ W) (s:Finset T) :
   (W*subsetProd s).totient = W.totient*∏ p∈ s,((p:ℕ)-1):=by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have g5:subsetProd s = ∏ p∈ s.map e,p:=by rw [Xu]; rfl
 have a3:∀ p∈ s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have a1:W.Coprime (subsetProd s):=
   QM (λ p _ ↦ ((hp p p.2).coprime_iff_not_dvd.mpr (f8 p p.2)).symm)
 rw [Xj a1,g5,Nat.totient_eq_div_primeFactors_mul (∏ p∈ s.map e,p),
   primeFactors_prod a3,Nat.div_self (Zi (λ p hp ↦ (a3 p hp).pos)),
   one_mul,Xu]
 rfl
lemma selMod_pos {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ} (hW:0 < W) (hp:∀ p∈ T,p.Prime) (d:T → Finset ι) :
   0 < selMod W d:=
 mul_posN hW (Zi (λ p _ ↦ (hp p p.2).pos))
def sieveTermError {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ:=
 m.elim 2 (λ i ↦ worstAPError (y+h i) q+worstAPError (x+h i) q)
lemma sieveTermError_nonneg {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0≤ sieveTermError h m x y q:=by
 cases m with
 | none => norm_num [sieveTermError]
 | some i => exact Zn (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)
lemma sieve_single_term_est {ι:Type*} [DecidableEq ι] {W ν:ℕ} (hW:0 < W) (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (e5:x≤ y) (en:R≤ x)
   (a8:∀ p∈ sifted W R,Injective (λ i ↦ h i % p))
   (m:Option ι) (d:sifted W R → Finset ι) :
   |(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W]),
     selRootWt h n d*sieveObservable h m n) -
     ((y-x)/(m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ)))) *
     (∏ p:sifted W R,pairMean (p:ℕ) m (d p) ∅)| ≤
     sieveTermError h m x y (selMod W d):=by
 classical
 let T:=sifted W R
 let P:=selPrimes d
 let Q:=selMod W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hp:∀ p∈ T,p.Prime:=fun p hp => sifted_prime hp
 have hn:∀ p∈ T,¬ p∣ W:=fun p hp => sifted_not_dvd hp
 by_cases hg:∀ p:T,(d p).card≤1 ∧ sieveMask m (d p) = d p
 · let iₚ:(p:T) → p∈ P → ι:=fun p hp =>
     (nonempty_iff_ne_emptyF.mpr (Qa.mp hp).2).choose
   have q2 (p:T) (hp:p∈ P):iₚ p hp∈ d p:=
     (nonempty_iff_ne_emptyF.mpr (Qa.mp hp).2).choose_spec
   let a:ℕ → ℕ:=fun p =>
     if hp:p∈ T then if hs:(⟨p,hp⟩:T)∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p∈ P):a p = h (iₚ p hs):=by
     unfold a
     rw [Ws p.2,Ws hs]
   have hQ:Q = W*∏ p∈ P.map e,p:=by
     rw [Xu]
     rfl
   obtain ⟨z,hz⟩:=exists_sieve_residue (ν:= ν) hW (P.map e)
     (λ p a2 ↦ by obtain ⟨p,_,rfl⟩:=mem_map.mp a2; exact hp p p.2)
     (λ p a2 ↦ by obtain ⟨p,_,rfl⟩:=mem_map.mp a2; exact hn p p.2) a
   rw [← hQ] at hz
   have j0:∀    n:ℕ,
       (∀ p:T,∀ j∈ d p,(p:ℕ)∣ n+h j) ↔
         ∀ p∈ P.map e,p∣ n+a p:=by
     intro n
     constructor
     · intro hh p a2
       obtain ⟨p,hs,rfl⟩:=mem_map.mp a2
       change (p:ℕ)∣ n+a p
       rw [ha p hs]
       exact hh p _ (q2 p hs)
     · intro hh p j hj
       have hs:p∈ P:=Qa.mpr ⟨mem_univF _,
         λ h ↦ by simpa [h] using hj⟩
       have d6:=hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at d6
       rwa [XF.mp (hg p).1 _ (q2 p hs) _ hj] at d6
   have b1:(∑   n∈ I,selRootWt h n d*sieveObservable h m n) =
       ∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]),sieveObservable h m n:=by
     have d4:I.filter (λ n ↦ ∀ p:T,∀ j∈ d p,(p:ℕ)∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]):=by
       ext n
       simp only [I,mem_filter,j0,hz,and_assoc]
     simp only [selRootWt,ite_mul,one_mul,zero_mul]
     rw [← sum_filter,d4]
   have ft:(∏    p:T,pairMean (p:ℕ) m (d p) ∅) =
       ∏ p∈ P,(m.elim (p:ℝ) (λ _ ↦ (p:ℝ)-1))⁻¹:=by
     rw [show P = univF.filter (λ p ↦ d p ≠ ∅) from rfl,QY]
     refine prod_congr rfl (λ p _ ↦ ?_)
     by_cases hu:d p = ∅
     · simp [hu,pairMean_empty]
     · have hc:(d p).card = 1:=le_antisymm (hg p).1
         (Xn.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [pairMean,hu,hc,(hg p).2]
   rw [b1,ft]
   have p0:=selMod_pos hW hp d
   cases m with
   | none =>
     simp only [sieveObservable,sieveTermError,Option.elim_none,sum_const,nsmul_eq_mul,mul_one]
     have p6:(y-x)/(W:ℝ)*∏ p∈ P,(↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
       congr 1
       simp only [Q,selMod,subsetProd,P,cast_mul,cast_prod]
     rw [p6]
     exact residueInterval_error hx e5 p0
   | some j =>
     simp only [sieveObservable,sieveTermError,Option.elim_some]
     have p6:(y-x)/(W.totient:ℝ)*∏ p∈ P,((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
       congr 1
       rw [show Q = W*subsetProd P from rfl,phi_selMod hp hn,
         cast_mul,cast_prod]
       congr 1
       apply congrArg (λ x:ℝ ↦ (W.totient:ℝ)*x)
       exact prod_congr rfl (λ p _ ↦ by rw [cast_subN (hp p p.2).one_le,cast_one])
     rw [p6]
     apply primeResidueInterval_error hx e5 p0
     change (z+h j).Coprime Q
     rw [hQ]
     have gz:= (hz z).mp (ModEq.refl _)
     apply sieve_residue_shift_coprime _ (λ p a2 ↦ by
       obtain ⟨p,_,rfl⟩:=mem_map.mp a2
       exact hp p p.2) (λ p a2 ↦ by
       obtain ⟨p,_,rfl⟩:=mem_map.mp a2
       exact hn p p.2) a gz (a1 j)
     intro p hs
     obtain ⟨p,a2,rfl⟩:=mem_map.mp hs
     change a p % (p:ℕ)≠ h j % (p:ℕ)
     rw [ha p a2]
     intro he
     have hj:iₚ p a2 = j:=a8 p p.2 he
     have hi:=q2 p a2
     rw [hj,← (hg p).2,sieveMask_mem] at hi
     exact hi.1 rfl
 · obtain ⟨p,t3⟩:=ZW.mp    hg
   have c1:d p ≠ ∅:=by
     intro h
     apply t3
     rw [h]
     cases m <;> simp [sieveMask]
   have ct:pairMean (p:ℕ) m (d p) ∅ = 0:=by
     simp only [pairMean,Finset.union_empty,Qk c1]
     rw [Qk (λ hh ↦ t3 ⟨hh.1.le,hh.2⟩)]
   have b0:∑    n∈ I,selRootWt h n d*sieveObservable h m n = 0:=by
     refine sum_eq_zero (λ n da ↦ ?_)
     by_cases hs:∀ q:T,∀ i∈ d q,(q:ℕ)∣ n+h i
     · rw [selRootWt,Qv hs,one_mul]
       have hc:(d p).card≤1:=XF.mpr (λ i hi j hj ↦ by
         apply a8 p p.2
         exact Za n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have av:sieveMask m (d p)≠ d p:=fun he => t3 ⟨hc,he⟩
       cases m with
       | none => exact (av rfl).elim
       | some j =>
         have hj:j∈ d p:=by
           by_contra h
           exact av (erase_eq_of_notMem h)
         have z5:=hs p j hj
         have bn:x < (n:ℝ):=
           (Z8 hx).mp (memIocF.mp (Qa.mp da).1).1
         have nv:((p:ℕ):ℝ)≤  R:=
           (Q8.mpr      (memIocF.mp (ZA                _ p.2)).2).trans
             (Q4       (by
               by_contra! k1
               have h0:=ZT.mpr (show R < 1 by linarith)
               have h4:= (memIocF.mp (ZA _ p.2)).2
               have d2:= (hp p p.2).pos
               omega))
         have e6:(p:ℕ) < n+h j:=by
           have tl:(p:ℕ) < n:=by exact_mod_cast nv.trans_lt (en.trans_lt bn)
           omega
         have bm:¬ (n+h j).Prime:=by
           intro a3
           rcases (Nat.dvd_prime a3).mp z5 with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact Qk bm
     · rw [selRootWt,Qk hs,zero_mul]
   rw [b0,Zj (mem_univF p) ct,mul_zero,sub_zero,ZP]
   exact sieveTermError_nonneg _ _ _ _ _
lemma wted_pair_discr {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0≤ B) (hc:∀ d,|coeff d|≤ B)
   (he:∀ d,|obs d-pred d|≤ err d) :
   |(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α,coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d∈(univF.filter (λ d ↦ coeff d≠0)) ×ˢ
       (univF.filter (λ d ↦ coeff d≠0)),err d:=by
 classical
 let S:= (univF:Finset α).filter (λ d ↦ coeff d≠0)
 let f:α × α → ℝ:=fun d => coeff d.1*coeff d.2*(obs d-pred d)
 have e4:(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α,coeff d.1*coeff d.2*pred d) = ∑ d:α × α,f d:=by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (λ _ _ ↦ (mul_sub ..).symm)
 rw [e4,← sum_subset (s₁:=S ×ˢ S) (s₂:=univF) (subset_univ _)]
 · calc
     _≤∑ d∈ S ×ˢ S,|f d|:=Zd _ _
     _≤∑ d∈ S ×ˢ S,B^2*err d:=by
       refine Qf (λ d _ ↦ ?_)
       simp only [f,abs_mul,pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (Qg _) hB) (he d) (Qg _)
         (Qe hB hB)
     _ = _:= (mul_sum ..).symm
 · intro d _ hd
   have b0:coeff d.1 = 0 ∨ coeff d.2 = 0:=by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨Qa.mpr ⟨mem_univF _,hn.1⟩,
       Qa.mpr ⟨mem_univF _,hn.2⟩⟩)
   rcases b0 with h | h <;> simp [f,h]
lemma pairMean_union {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι) :
   pairMean p m d e = pairMean p m (d ∪ e) ∅:=by
 simp [pairMean]
def sieveModelMoment (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ:=
 ∑ a:sifted W R → Finset ι × Finset ι,y (λ p ↦ (a p).1)*y (λ p ↦ (a p).2) *
   ∏ p:sifted W R,sieveKernel (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma sieve_observed_difference_le (hW:0 < W) (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (e5:x≤ y) (en:R≤ x)
   (a8:∀ p∈ sifted W R,Injective (λ i ↦ h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0≤ B)
   (i7:∀ d,|expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) a d|≤ B) :
   let T:=sifted W R;
   let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) a;
   let S:Finset (T → Finset ι):=univF.filter (λ d ↦ coeff d≠0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W]);
   |(∑ n∈ I,sieveObservedWt h coeff n^2*sieveObservable h m n) -
     ((y-x)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ)))*sieveModelMoment W R a m| ≤
     B^2*(∑ de∈ S ×ˢ S,sieveTermError h m x y (selMod W (λ p ↦ de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let T:=sifted W R
 let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   ∑ n∈ I,selRootWt h n (λ p ↦ de.1 p ∪ de.2 p)*sieveObservable h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   F*∏ p:T,pairMean (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   sieveTermError h m x y (selMod W (λ p ↦ de.1 p ∪ de.2 p))
 have he:∀ de,|obs de-pred de|≤ err de:=by
   intro de
   unfold obs pred err
   have h6:(∏ p:T,pairMean (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T,pairMean (p:ℕ) m (de.1 p ∪ de.2 p) ∅:=
     prod_congr rfl (λ p _ ↦ pairMean_union _ _ _ _)
   rw [h6]
   exact sieve_single_term_est hW h a1 hx e5 en a8 m _
 rw [sum_observedMoment_expanded,sieveModelMoment,← expanded_modelMoment_eq_kernel]
 have z0:(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*obs de:=
   (XD (λ (d e:T → Finset ι) ↦ coeff d*coeff e*obs (d,e))).symm
 have fr:F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,pairMean (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*pred de:=by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (λ d _ ↦ sum_congr rfl (λ e _ ↦ by unfold pred; ring))
 rw [z0,fr]
 exact wted_pair_discr coeff obs pred err hB i7 he
lemma selPrimes_of_union {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (d e:T → Finset ι) :
   selPrimes (λ p ↦ d p ∪ e p) = selPrimes d ∪ selPrimes e:=by
 classical
 ext p
 simp [selPrimes,Finset.union_eq_empty]
 tauto
lemma sel_pair_sum_by_mod (hT:∀ p∈ T,0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d∈ S,(subsetProd (selPrimes d):ℝ)≤ R)
   (E:ℕ → ℝ) (hE:∀ q,0≤ E q) :
   (∑ de∈ S ×ˢ S,E (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     ∑ s∈(univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ)≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*subsetProd s):=by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T:=
   λ de ↦ selPrimes de.1 ∪ selPrimes de.2
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ)≤ R^2)
 have g5:∀   de∈ S ×ˢ S,P de∈ Z:=by
   intro de ps
   obtain ⟨hd,he⟩:=mem_productF.mp ps
   have cz:=Qc (α:= ℝ) (subsetProd (selPrimes de.2))
   have hR:=cz.trans (hS _ he)
   refine Qa.mpr ⟨mem_univF _,?_⟩
   have hu:= (Q8.mpr (selPrimes_union_value_le hT _ _) :
     ((subsetProd (P de):ℕ):ℝ) ≤
       ↑(subsetProd (selPrimes de.1)*subsetProd (selPrimes de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) cz hR).trans_eq ((pow_two R).symm))
 simp only [selMod,selPrimes_of_union]
 rw [← Finset.sum_fiberwise_of_maps_to' g5 (λ s ↦ E (W*subsetProd s))]
 refine Qf (λ s _ ↦ ?_)
 let F:= (S ×ˢ S).filter (λ de ↦ P de = s)
 rw [sum_const,nsmul_eq_mul]
 apply mulR_le _ (hE _)
 have c6:Injective   (λ de:F ↦
     λ p:s ↦ ((de.val.1 p,de.val.2 p):Finset ι × Finset ι)):=by
   intro de de' h
   apply Subtype.ext
   have hs:= (Qa.mp de.2).2
   have v1:= (Qa.mp de'.2).2
   have b0 (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:=by
     have hh:=he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (XJ _ (Qa.mpr ⟨mem_univF _,hd⟩))
     · by_contra hd
       exact hh (XE _ (Qa.mpr ⟨mem_univF _,hd⟩))
   have ap (p:T):(de.val.1 p,de.val.2 p) = (de'.val.1 p,de'.val.2 p):=by
     by_cases hp:p∈ s
     · exact congrFun h ⟨p,hp⟩
     · obtain ⟨h₁,h₂⟩:=b0 _ hs hp
       obtain ⟨h₃,h₄⟩:=b0 _ v1 hp
       rw [h₁,h₂,h₃,h₄]
   exact Prod.ext (funext (λ p ↦ congrArg Prod.fst (ap p)))
     (funext (λ p ↦ congrArg Prod.snd (ap p)))
 have d0:=Fintype.card_le_of_injective _ c6
 rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at d0
 exact_mod_cast d0
lemma subsetProd_injective (hp:∀ p∈ T,p.Prime) :
   Injective (subsetProd (T:=T)):=by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have a3 (s:Finset T):∀ p∈ s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(subsetProd s).primeFactors = s.map e:=by
   rw [show subsetProd s = ∏ p∈ s.map e,p by rw [Xu]; rfl,
     primeFactors_prod (a3 s)]
 intro s t h
 apply XT e
 rw [← he,← he,h]
lemma phi_moment_subsets_le (hW:0 < W) (hp:∀ p∈ T,p.Prime) (f8:∀ p∈ T,¬ p∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s∈ Z,((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T,(1+localWt p))^(K^2):=by
 let w:T → ℝ:=fun p => localWt p
 let z:T → ℝ:=fun p => (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:=cast_posN.mpr (Q3.mpr hW)
 have hw:∀ p:T,0≤ w p:=fun p => localWt_nonneg (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p∈ s,z p:=by
   rw [phi_selMod hp f8,cast_mul,cast_prod]
   have b4:(∏ p∈ s,(((p:ℕ)-1:ℕ):ℝ)) = (∏ p∈ s,(((p:ℕ):ℝ)-1)):=by
     refine prod_congr (rfl:s = s) (λ (p:T) _ ↦ ?_)
     rw [cast_subN (hp p p.2).one_le,cast_one]
   rw [b4]
   unfold z w localWt
   rw [prod_mul_distrib,prod_const,prod_inv_distrib,
     ← pow_mul,mul_comm s.card 2,pow_mul,div_eq_mul_inv,mul_inv,one_div]
   ring
 simp_rw [he,← mul_sum]
 apply mulL_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _≤∑ s:Finset T,∏ p∈ s,z p:=
     Qd                             (subset_univ _)
       (λ s _ _ ↦ QK (λ p _ ↦ Qe (Qi _) (hw p)))
   _ = ∏ p:T,(1+z p):=by simpa only [XS] using (Xt (f:=z) univF).symm
   _≤_:=by
     rw [← prod_pow]
     refine prod_le_prod (λ p _ ↦ Zn Qj (Qe (Qi _) (hw p))) (λ p _ ↦ ?_)
     have h:=one_add_mul_le_pow (a:=w p) (show -2≤ w p by linarith [hw p]) (K^2)
     simpa [z,XC] using h
lemma wted_ap_sq_of_injection {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2≤ x) {Q:ℕ}
   (hQ:(Q:ℝ)≤ x) (g5:∀ s∈ S,q s∈ IccF 1 Q) :
   (∑ s∈ S,w s*worstAPError x (q s))^2 ≤
     (∑ q∈ IccF 1 Q,worstAPError x q)*((2*lnR x+1)*x) *
     ∑ s∈ S,(w s)^2/((q s).totient:ℝ):=by
 classical
 let E:=worstAPError x
 have hE:∀ j,0≤ E j:=worstAPError_nonneg x
 have hs:∑ s∈ S,E (q s)≤∑ j∈ IccF 1 Q,E j:=by
   rw [← Zl hq]
   exact Qd
     (λ j hj ↦ by obtain ⟨s,hs,rfl⟩:=mem_imageF.mp hj; exact g5 s hs)
     (λ j _ _ ↦ hE j)
 have hg:∑ s∈ S,(w s)^2*E (q s) ≤
     ((2*lnR x+1)*x)*∑ s∈ S,(w s)^2/((q s).totient:ℝ):=by
   rw [mul_sum]
   refine Qf (λ s hs ↦ ?_)
   obtain ⟨hl,hu⟩:=memIccF.mp (g5 s hs)
   have h:=worstAPError_crude hx hl ((Q8.mpr hu).trans hQ)
   exact (mulL_le h (Qi _)).trans_eq (by ring)
 calc
   _≤(∑ s∈ S,E (q s))*∑ s∈ S,(w s)^2*E (q s):=by
     exact Z9 S (λ s _ ↦ hE (q s))
       (λ s _ ↦ Qe (Qi _) (hE (q s))) (λ s _ ↦ by ring_nf; exact Qz)
   _≤_:=by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (λ s _ ↦ Qe (Qi _) (hE (q s))))
       (sum_nonneg (λ j _ ↦ hE j))
lemma wted_bv_algebra {d j:ℕ} (hx:0≤ x) (hl:1≤ l) (hC:0≤ C) (hD:0≤ D)
   (hA:0≤ A) (hB:0≤ B)
   (ha:A≤ C*x/l^(d+2*j+1)) (hb:B≤ D*l^d)
   (hz:z^2≤ A*((2*l+1)*x)*B) :
   z≤ sqrtR (3*C*D)*(x/l^j):=by
 have dg:0 < l:=by linarith
 have ix:0≤ C*x/l^(d+2*j+1):=Qw (Qe hC hx) (by positivity)
 have hm:(2*l+1)*x≤3*l*x:=mulR_le (by linarith) hx
 have a6:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):=by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) ix) hb hB
     (Qe ix (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:=by
   have ol:l^(2*j) = (l^j)^2:=by rw [← pow_mul,XB]
   rw [pow_add,pow_add,ol,pow_one,div_pow]
   field_simp
 rw [he] at a6
 have m7:0≤3*C*D:=by positivity
 have m5:0≤ sqrtR (3*C*D)*(x/l^j):=by positivity
 apply le_of_abs_le
 rw [← Qh m5,← sq_le_sq]
 rw [mul_pow,QI m7]
 exact a6
lemma wted_ap_from_bv (hbv:HasBombieriVinogradov) (d j:ℕ) :
   ∃ B C:ℝ,0≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ},2≤ t → 1≤ lnR t → (Q:ℝ)≤ t →
     Q ≤ ⌊sqrtR t/lnR t^B⌋₊ →
     Set.InjOn q S → (∀ s∈ S,q s∈ IccF 1 Q) → 0≤ D →
     (∑ s∈ S,(w s)^2/((q s).totient:ℝ))≤ D*(lnR t)^d →
     ∑ s∈ S,w s*worstAPError t (q s) ≤
       sqrtR (3*C*D)*(t/(lnR t)^j):=by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):=by positivity
 obtain ⟨B,C,h⟩:=sum_worstAPError (hbv:=hbv) hA
 refine ⟨B,max C 0,le_max_right _ _,?_⟩
 intro α S q w t D Q ht a5 qy hQ c6 g5 hD j9
 have ha:=h t ht Q hQ
 rw [rpow_natCast] at ha
 have qg:∑ q∈ IccF 1 Q,worstAPError _ q ≤
     max C 0*t/(lnR t)^(d+2*j+1):=ha.trans
   (divRight_le (mulR_le (le_max_left _ _) (by linarith)) (by positivity))
 exact wted_bv_algebra (show 0≤ t by linarith) a5 (le_max_right _ _) hD
   (sum_nonneg (λ _ _ ↦ worstAPError_nonneg _ _))
   (sum_nonneg (λ s _ ↦ Qw (Qi _) (Qc _)))
   qg j9 (wted_ap_sq_of_injection S q c6 w ht qy g5)
def coeffBound {α:Type*} [Fintype α] (c:α → ℝ):ℝ:=
 1+∑ a:α,|c a|
lemma coeffBound_pos {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < coeffBound c:=by
 unfold coeffBound
 linarith [sum_nonneg (s:= (univF:Finset α)) (λ a _ ↦ Qg (c a))]
lemma abs_coeff_le_bound {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a|≤ coeffBound c:=
 (ZZ                   (λ   a _ ↦  Qg         (c a)) (mem_univF a)).trans
   (by unfold coeffBound; linarith)
def sieveEulerProduct (W:ℕ) (R:ℝ):ℝ:=
 ∏ p∈ sifted W R,(1+localWt p)
lemma sieveEulerProduct_ge_one (W:ℕ) (R:ℝ):1≤ sieveEulerProduct W R:=
 Wq (λ p hp ↦ by linarith [localWt_nonneg (sifted_prime hp)])
lemma sieveEulerProduct_subtype (W:ℕ) (R:ℝ) :
   (∏ p:sifted W R,(1+localWt p)) = sieveEulerProduct W R:=
 (We (sifted W R) (λ _ ↦ Iff.rfl) (λ p ↦ 1+localWt p)).symm
lemma exists_sieveEulerProduct_log_bound (hW:0 < W) :
   ∃ A:ℝ,0 < A ∧ ∀ R:ℝ,2≤ R → sieveEulerProduct W R≤ A*lnR R:=by
 obtain ⟨C,hC⟩:=sifted_euler_product_le hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0≤ρ:=by positivity
 let A:=8*ρ+max C 0/lnR 2+1
 have it:0 < lnR 2:=log_posR (by norm_num)
 refine ⟨A,by dsimp [A]; positivity,λ R hR ↦ ?_⟩
 have hl:0≤ lnR R:=log_nonnegR (by linarith)
 have hc:max C 0≤ max C 0/lnR 2*lnR R:=by
   calc
     _ = max C 0/lnR 2*lnR 2:= (div_mul_cancel₀ _ it.ne').symm
     _≤_:=mulL_le (Qu (by norm_num) hR)
       (Qw (le_max_right _ _) it.le)
 have hh:sieveEulerProduct W R≤8*ρ*lnR R+C:=hC R hR
 dsimp [A]
 linarith [le_max_left C 0]
lemma eventual_sieveEulerProduct_le_scale (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop,sieveEulerProduct W R≤(9*(L:ℝ))*boxScale W L R:=by
 obtain ⟨C,hC⟩:=sifted_euler_product_le hW
 have hg:= (tendsto_boxScale_atTop (L:=1) hW XO).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have f9:sieveEulerProduct W R≤8*((W.totient:ℝ)/W)*lnR R+C:=hC R hR
 simp [boxScale] at hc
 have hl:(L:ℝ)≠0:=Zr.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R = 9*((W.totient:ℝ)/W)*lnR R:=by
   unfold boxScale
   calc
     _ = 9*((((W.totient:ℝ)/W)*lnR R/L)*L):=by ring
     _ = _:=by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc,f9]
lemma normalized_error_bound {a b A U K C ε:ℝ} {n:ℕ} (hU:0 < U) (hA:0≤ A) (hK:0≤ K) (hC:0≤ C) (hε:0≤ε)
   (h:|a-b|≤ C*A^n*ε) (rv:A≤ K*U) :
   |a/U^n-b/U^n|≤ C*K^n*ε:=by
 rw [← X6,abs_div,Qp (pow_pos hU _),div_le_iff₀ (pow_pos hU _)]
 calc
   _≤ C*A^n*ε:=h
   _≤ C*(K*U)^n*ε:=
     mulR_le (mulL_le (pow_le_pow_left₀ hA rv _) hC) hε
   _ = _:=by rw [mul_pow]; ring
lemma exists_sieve_model_approximation (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ,2≤ D ∧ ∀ W:ℕ,0 < W → (∀ p≤ D,p.Prime → p∣ W) →
     ∀ᶠ R:ℝ in atTop,∀ m:Option ι,
       |sieveModelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
         boxMomentPoly c m (λ _ ↦ 1)|≤ε:=by
 classical
 let C:=coeffBound c
 let K:ℝ:=8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:=C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0≤ B:=by dsimp [B]; positivity
 have ht:Tendsto (λ D:ℕ ↦ K/(D:ℝ)) atTop (𝓝 0):=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have m3:Tendsto (λ D:ℕ ↦ B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):=by
   have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [W3,sub_self,mul_zero] using (he.sub (QZ (x:= (1:ℝ)))).const_mul B
 obtain ⟨D,hD,a7⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (m3.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D,hD,λ W hW x6 ↦ ?_⟩
 apply eventually_all.mpr
 intro m
 let n:=sieveDegree m
 let U:=boxScale W L
 let Tail:=Real.exp (K/(D:ℝ))-1
 have o9:0≤ Tail:=Q6.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ)≤9*(L:ℝ):=by
   have hh:(1:ℝ)≤ L:=by exact_mod_cast hL
   linarith
 have hn:n≤ Fintype.card ι+1:=by cases m <;> simp [n,sieveDegree]
 have jz:=tendsto_normalized_boxMoment hW c m
 have i6:∀ᶠ   R:ℝ in atTop,
     |boxMomentPoly c m (λ j ↦ boxMass W R j/U R) -
       boxMomentPoly c m (λ _ ↦ 1)| < ε/2:=by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp jz _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ),eventual_sieveEulerProduct_le_scale hW hL,i6]
   with R hR hA fz
 have hU:0 < U R:=boxScale_pos hW hL hR
 have qq:0 < U R^n:=pow_pos hU _
 have hC:0≤ C:= (coeffBound_pos c).le
 let T:=sifted W R
 let v:(T → Finset ι × Finset ι) → ℝ:=fun z =>
   boxArrayWt R c (λ p ↦ (z p).1)*boxArrayWt R c (λ p ↦ (z p).2)
 have hv:∀ z,|v z|≤ C^2:=by
   intro z
   dsimp only [v]
   rw [abs_mul,pow_two]
   exact mul_le_mul
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _)
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _) (Qg _) hC
 have h:=global_sieve_kernel_difference hD x6 R m v (Qi C) hv
 have hd:(∑ z:T → Finset ι × Finset ι,v z *
     ∏ p:T,sieveDiagonal (localWt p) m (z p)) = boxMomentPoly c m (boxMass W R):=
   diagonal_eq_boxMomentPoly hR.le c m
 rw [hd] at h
 have ka:|sieveModelMoment W R (boxArrayWt R c) m -
     boxMomentPoly c m (boxMass W R)|≤ C^2*sieveEulerProduct W R^n*Tail:=h
 have fs:boxMomentPoly c m (λ j ↦ boxMass W R j/U R) =
     boxMomentPoly c m (boxMass W R)/U R^n:=by
   have he:boxMass W R = λ j:Fin L ↦ U R*(boxMass W R j/U R):=by
     funext j
     rw [mul_div_left_comm,div_self hU.ne',mul_one]
   have hm:=boxMomentPoly_scale c m (U R) (λ j ↦ boxMass W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff qq.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have a4:=normalized_error_bound hU (le_trans Qj (sieveEulerProduct_ge_one W R))
   (Qj.trans hK) (Qi C) o9 ka hA
 rw [← fs] at a4
 have cy:_≤ B*Tail:=a4.trans
   (mulR_le (mulL_le (pow_le_pow_right₀ hK hn) (Qi C)) o9)
 have d5:=ZL
   (sieveModelMoment W R (boxArrayWt R c) m/U R^n)
   (boxMomentPoly c m (λ j ↦ boxMass W R j/U R))
   (boxMomentPoly c m (λ _ ↦ 1))
 exact d5.trans (by linarith only [cy,fz,a7])
def sieveRadius (X:ℝ):ℝ:=X^(1/8:ℝ)
lemma tendsto_sieveRadius:Tendsto sieveRadius atTop atTop:=
 tendsto_rpow_atTop (by norm_num)
lemma sieveRadius_sq {X:ℝ} (hX:0≤ X) :
   sieveRadius X^(2:ℕ) = X^(1/4:ℝ):=by
 unfold sieveRadius
 rw [← rpow_natCast,← XH hX]
 norm_num
lemma eventually_sieveRadius_geometry :
   ∀ᶠ X:ℝ in atTop,2≤ sieveRadius X ∧ sieveRadius X≤ X/2:=by
 have n0:= (tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2,n0,eventually_ge_atTop (0:ℝ)]
   with X hX a9 e9
 refine ⟨hX,(le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRadius X*2≤ X^(1/8:ℝ)*X^(7/8:ℝ):=
     mulL_le a9 (by exact zero_le_two.trans hX)
   _ = X:=by rw [← Real.rpow_add_of_nonneg e9 (by norm_num) (by norm_num)]; norm_num
lemma eventually_log_power_le_rpow (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop,lnR t^a≤ c*t^b:=by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h ak
 have hn:=log_nonnegR ak
 simpa only [XW (Qn hn _),
   XW (Qn (Qj.trans ak) _)] using h
lemma eventually_rpow_quarter_bv_range (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ)≤ t ∧ A*t^(1/4:ℝ)≤ sqrtR t/lnR t^B:=by
 have h₁:= (tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:=eventually_log_power_le_rpow B (b:=1/4) (by norm_num) (ZN.mpr hA)
 filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ)] with t ak u5 ht
 have u6:0 < t:=by linarith
 have a9:0≤ t^(1/4:ℝ):=Qn u6.le _
 constructor
 · calc
     A*t^(1/4:ℝ)≤ t^(3/4:ℝ)*t^(1/4:ℝ):=
       mulR_le ak a9
     _ = t:=by rw [← Qq u6]; norm_num
 · rw [le_div_iff₀ (Qs (log_posR ht) _),sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*lnR t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)):=
       mulL_le u5 (Qe hA.le a9)
     _ = t^(1/4:ℝ)*t^(1/4:ℝ):=by rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',one_mul]
     _ = t^(1/2:ℝ):=by rw [← Qq u6]; norm_num
lemma quarter_growth_of_endpt {X t:ℝ} (hX:0≤ X) (ht:X/2≤ t) :
   sieveRadius X^(2:ℕ)≤2*t^(1/4:ℝ):=by
 have m3:0≤ t:=by linarith
 rw [sieveRadius_sq hX]
 calc
   X^(1/4:ℝ)≤(2*t)^(1/4:ℝ):=
     QG hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):=QV (by norm_num) m3
   _≤_:=by
     refine mulR_le ?_ (Qn m3 _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact Qb (by norm_num) (by norm_num)
lemma tendsto_endpt {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (λ X:ℝ ↦ η*X+(c:ℝ)) atTop atTop:=
 (tendsto_id.const_mul_atTop hη).atTop_add QZ
lemma eventual_bv_sieve_cutoff (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ)≤η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤ t ∧
     ⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/lnR t^B⌋₊:=by
 have mb:0 < η:=by linarith
 have qo:(0:ℝ) < W:=cast_posN.mpr hW
 have h:= (tendsto_endpt mb c).eventually
   (eventually_rpow_quarter_bv_range (B:=B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2≤ t:=by
   dsimp [t]
   nlinarith [Qe (Q6.mpr hη) hX,Qc (α:= ℝ) c]
 have a6:(W:ℝ)*sieveRadius X^(2:ℕ)≤(2*(W:ℝ))*t^(1/4:ℝ):=by
   have f2:=mulL_le (quarter_growth_of_endpt hX ht) qo.le
   simpa only [← mul_assoc,mul_comm (W:ℝ) 2] using f2
 have hf:(⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤(W:ℝ)*sieveRadius X^(2:ℕ):=
   Q4 (by positivity)
 exact ⟨hf.trans (a6.trans hQ.1),ZR (hf.trans (a6.trans hQ.2))⟩
def sieveWtAt (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ:=
 sieveObservedWt h (expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) (boxArrayWt R c))
def sieveInterval (W ν:ℕ) (X:ℝ):Finset ℕ:=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
def observedMomentAt (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ:=
 ∑ n∈ sieveInterval W ν X,sieveWtAt W (sieveRadius X) c h n^2*sieveObservable h m n
lemma apply_observed_error (hW:0 < W) (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W) {X:ℝ}
   (hX:0≤ X) (hR:1≤ sieveRadius X) (qv:sieveRadius X≤ X/2)
   (a8:∀ p,p.Prime → ¬ p∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:=sieveRadius X;
   let T:=sifted W R;
   let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c);
   let S:Finset (T → Finset ι):=univF.filter (λ d ↦ coeff d≠0);
   |observedMomentAt W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
       sieveModelMoment W R (boxArrayWt R c) m| ≤
     (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2 *
       (∑ de∈ S ×ˢ S,sieveTermError h m (X/2) X (selMod W (λ p ↦ de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let R:=sieveRadius X
 let T:=sifted W R
 let C:=coeffBound c
 let A:=sieveEulerProduct W R
 have hC:= (coeffBound_pos c).le
 have hA:= (sieveEulerProduct_ge_one W R).trans' Qj
 have ha:∀ d,|expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c) d|≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*sieveEulerProduct W R^Fintype.card ι
   rw [← sieveEulerProduct_subtype W R]
   exact expandedSieveWt_abs_le (λ p hp ↦ (sifted_prime hp).two_le)
     (boxArrayWt R c) hC (λ a ↦ abs_tupleBoxWt_le hR c hC (abs_coeff_le_bound c) _) d
 have he:=sieve_observed_difference_le hW h a1 (show 0≤ X/2 by linarith)
   (show X/2≤ X by linarith) qv
   (λ p hp ↦ a8 p (sifted_prime hp) (sifted_not_dvd hp))
   (boxArrayWt R c) m (Qe hC (Q5 hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he
lemma eventually_observed_none_error (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W)
   (a8:∀ p,p.Prime → ¬ p∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h none -
       (X/2/(W:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) none|≤ X:=by
 classical
 obtain ⟨A₀,y3,hA⟩:=exists_sieveEulerProduct_log_bound hW
 let k:=Fintype.card ι
 let C:=coeffBound c
 let K:=2*C^2*A₀^(4*k)
 have hK:0 < K:=by
   have hC:0 < C:=coeffBound_pos c
   dsimp [K]
   positivity
 have a5:=eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (ZN.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop (1:ℝ),a5] with X b6 hX m8
 let R:=sieveRadius X
 let A:=sieveEulerProduct W R
 let T:=sifted W R
 let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):=univF.filter (λ d ↦ coeff d≠0)
 have j8:1≤ R:=Wh.trans b6.1
 have ep:0≤ R:=Qj.trans j8
 have ff:0≤ A:=Qj.trans (sieveEulerProduct_ge_one W R)
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => sifted_prime hp
 have f5:=count_supported_sels     (T:=T) (λ p a2  ↦ (hp p a2).two_le)  ep  S
   (λ   d hd ↦  expandedSieveWt_support (λ   p a2 ↦  (hp p a2).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a2 ↦ (hp p a2).pos)
       hL j8 c hc hr) (Qa.mp hd).2)
 rw [sieveEulerProduct_subtype] at f5
 have i5:=apply_observed_error hW h a1 (Qj.trans hX) j8 b6.2 a8 c none
 dsimp only at i5
 have b1:(∑ de∈ S ×ˢ S,sieveTermError h none (X/2) X
     (selMod W (λ p ↦ de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:=by
   simp [sieveTermError,Option.elim_none,sum_const,nsmul_eq_mul,Finset.card_product]
   ring
 have h₁:=i5.trans     (show (C*A^k)^2 *
     (∑ de∈ S ×ˢ S,sieveTermError h none (X/2) X
       (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [b1]
     calc
       _≤(C*A^k)^2*(2*(R*A^k)^2):=
         mulL_le (mulL_le
           (pow_le_pow_left₀ (Qc _) f5 2) (by norm_num)) (Qi _)
       _ = _:=by rw [pow_mul]; ring)
 have t6:lnR R≤ lnR X:=Qu (by linarith) (by linarith only [b6.2,hX])
 have fe:A≤ A₀*lnR X:= (hA R b6.1).trans (mulL_le t6 y3.le)
 rw [rpow_natCast] at m8
 apply h₁.trans
 calc
   _≤2*C^2*R^2*(A₀*lnR X)^(4*k):=
     mulL_le (pow_le_pow_left₀ ff fe _) (by positivity)
   _ = K*(R^2*lnR X^(4*k)):=by unfold K; rw [mul_pow]; ring
   _≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):=by exact mulL_le (mulL_le m8 (Qi _)) hK.le
   _ = X^(3/4:ℝ):=by
     rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
       _ = _:=by rw [mul_inv_cancel₀ hK.ne',one_mul,← Qq (by linarith)]; norm_num
   _≤ X:= (Qb hX (by norm_num:(3/4:ℝ)≤1)).trans_eq (rpow_one _)
lemma bv_coeff_cancellation (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):=by
 have he:l^(2*k) = (l^k)^2:=by rw [← pow_mul,XB]
 rw [mul_pow,pow_add,he]
 field_simp
 ring
lemma endpt_error_arith {X t l K:ℝ} (hX:0≤ X) (ht:0≤ t) (r7:t≤2*X)
   (hl:1≤ l) (hK:0≤ K) (ro:4*K≤ l):K*(t/l^2)≤ X/2:=by
 have dg:0 < l:=by linarith
 have w1:l≤ l^2:=by nlinarith [Qe dg.le (Q6.mpr hl)]
 rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos dg)]
 have h₁:=mulL_le r7 hK
 have h₂:=mulR_le (ro.trans w1) (show 0≤ X/2 by linarith)
 nlinarith only [h₁,h₂]
lemma eventually_endpt_wted_error (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (gv:(1/2:ℝ)≤η) (ma:η≤1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:=sieveRadius X;
     let t:= η*X+(v:ℝ);
     (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2 *
       (∑ s∈(univF:Finset (Finset (sifted W R))).filter
         (λ s ↦ (subsetProd s:ℝ)≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         worstAPError t (W*subsetProd s))≤ X/2:=by
 classical
 let k:=Fintype.card ι
 let K:=Fintype.card (Finset ι × Finset ι)
 let j:=2*k+2
 let d:=K^2
 let C:=coeffBound c
 have hC:0≤ C:= (coeffBound_pos c).le
 obtain ⟨A₀,y3,fb⟩:=exists_sieveEulerProduct_log_bound hW
 obtain ⟨B,Cbv,ta,a6⟩:=wted_ap_from_bv hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0≤ D:=by dsimp [D]; positivity
 let N:=sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have o9:0≤ Tail:=by dsimp [Tail,N]; positivity
 have hη:0 < η:=by linarith
 have ht:=tendsto_endpt hη v
 have a5:=tendsto_log_atTop.comp ht
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop ((v:ℝ)+1),
   eventual_bv_sieve_cutoff hW B gv v,ht.eventually_ge_atTop 2,
   a5.eventually_ge_atTop 1,a5.eventually_ge_atTop (4*Tail)] with X b6 hX t8 u5 t5 q1
 dsimp only [Function.comp_apply] at u5 t5 q1
 dsimp only
 let R:=sieveRadius X
 let T:=sifted W R
 let A:=sieveEulerProduct W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ)≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:=fun s => W*subsetProd s
 let w:Finset T → ℝ:=fun s => (K:ℝ)^s.card
 have e9:0≤ X:=by linarith [Qc (α:= ℝ) v]
 have u6:0≤ t:=by linarith only [u5]
 have r7:t≤2*X:=by
   dsimp only [t]
   have f2:=mulR_le ma e9
   linarith only [f2,hX]
 have qu:R≤ t:=b6.2.trans (by
   dsimp [t]
   nlinarith [Qe (Q6.mpr gv) e9,Qc (α:= ℝ) v])
 have hA:0≤ A:=Qj.trans (sieveEulerProduct_ge_one W R)
 have s7:A≤ A₀*lnR t:= (fb R b6.1).trans
   (mulL_le (Qu (by linarith only [b6.1]) qu) y3.le)
 have hp:∀ p∈ T,p.Prime:=fun p hp => sifted_prime hp
 have z2:∀ p∈ T,¬ p∣ W:=fun p hp => sifted_not_dvd hp
 have c6:Injective q:=fun s t he =>
   subsetProd_injective hp (Zq hW he)
 have g5:∀ s∈ Z,q s∈ IccF 1 Q:=by
   intro s hs
   have j4:0 < subsetProd s:=Zi (λ p _ ↦ (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW j4,ZR ?_⟩
   rw [cast_mul]
   exact mulL_le (Qa.mp hs).2 (Qc W)
 have j9:=phi_moment_subsets_le hW hp z2 K Z
 rw [sieveEulerProduct_subtype] at j9
 have p4:∑     s∈ Z,(w s)^2/((q s).totient:ℝ)≤ D*lnR t^d:=
   j9.trans   (by
     calc
       _≤(1/(W.totient:ℝ))*(A₀*lnR t)^d:=
         mulL_le (pow_le_pow_left₀ hA s7 _) (by positivity)
       _ = _:=by dsimp [D]; rw [mul_pow]; ring)
 have rs:∑ s∈ Z,w s*worstAPError t (q s)≤ N*(t/(lnR t)^j):=
   a6 Z q w u5 t5 t8.1 t8.2 c6.injOn g5 hD p4
 have hE:0≤∑ s∈ Z,w s*worstAPError t (q s):=
   sum_nonneg (λ s _ ↦ Qe (Q5 (Qc K) _) (worstAPError_nonneg _ _))
 have f0:(C*A^k)^2≤(C*(A₀*lnR t)^k)^2:=
   pow_le_pow_left₀ (Qe hC (Q5 hA _))
     (mulL_le (pow_le_pow_left₀ hA s7 _) hC) 2
 calc
   _≤(C*(A₀*lnR t)^k)^2*(N*(t/(lnR t)^j)):=
     mul_le_mul f0 rs hE (Qi _)
   _ = Tail*(t/lnR t^2):=bv_coeff_cancellation (by linarith) k
   _≤_:=endpt_error_arith e9 u6 r7 t5 o9 q1
lemma eventually_observed_some_error (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W)
   (a8:∀ p,p.Prime → ¬ p∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) (some m)|≤ X:=by
 classical
 have q3:=eventually_endpt_wted_error hW hbv c (η:=1) (by norm_num) Qz (h m)
 have w8:=eventually_endpt_wted_error hW hbv c (η:=1/2) Qz (by norm_num) (h m)
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop (0:ℝ),q3,w8]
   with X b6 hX q3 w8
 dsimp only at q3 w8
 let R:=sieveRadius X
 let T:=sifted W R
 let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):=univF.filter (λ d ↦ coeff d≠0)
 let F:= (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2
 have j8:1≤ R:=Wh.trans b6.1
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => sifted_prime hp
 have hs:∀ d∈ S,(subsetProd (selPrimes d):ℝ)≤ R:=fun d hd =>
   (expandedSieveWt_support (λ p a2 ↦ (hp p a2).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a2 ↦ (hp p a2).pos)
       hL j8 c hc hr) (Qa.mp hd).2).2
 have nb:=sel_pair_sum_by_mod (λ p a2 ↦ (hp p a2).pos) S W hs
   (worstAPError (X+h m)) (worstAPError_nonneg _)
 have na:=sel_pair_sum_by_mod (λ p a2 ↦ (hp p a2).pos) S W hs
   (worstAPError (X/2+h m)) (worstAPError_nonneg _)
 have i5:=apply_observed_error hW h a1 hX j8 b6.2 a8 c (some m)
 dsimp only at i5
 refine i5.trans ?_
 change F*(∑ de∈ S ×ˢ S,
   (worstAPError (X+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p)) +
   worstAPError (X/2+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p))))≤ X
 rw [sum_add_distrib,mul_add]
 rw [one_mul] at q3
 rw [show (1/2:ℝ)*X = X/2 by ring] at w8
 have hF:0≤ F:=Qi _
 have g8:= (mulL_le nb hF).trans q3
 have px:= (mulL_le na hF).trans w8
 linarith only [g8,px]
def sieveMomentScale {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ:=
 (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
   boxScale W L (sieveRadius X)^sieveDegree m
lemma sieveMomentScale_ratio {ι:Type*} [Fintype ι] {W L:ℕ} (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   sieveMomentScale W L X (some m) =
   sieveMomentScale W L X (none:Option ι)*(lnR X/(8*(L:ℝ))):=by
 simp [sieveMomentScale,sieveDegree,Option.elim_some,Option.elim_none,pow_succ]
 have he:boxScale W L (sieveRadius X) =
     ((W.totient:ℝ)/W)*(lnR X/(8*(L:ℝ))):=by
   unfold boxScale sieveRadius
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp
lemma combine_model_and_observed {e X α U a b c:ℝ} {d:ℕ} (hα:0≤α) (hU:0 < U) (hX:X≤ e*(α*U^d))
   (c3:|a-α*b|≤ X) (qb:|b/U^d-c|≤ e) :
   (c-2*e)*(α*U^d)≤ a ∧ a≤(c+2*e)*(α*U^d):=by
 have jb:0 < U^d:=pow_pos hU _
 obtain ⟨hl,hu⟩:=QJ.mp qb
 have d3:(c-e)*U^d≤ b:= (le_div_iff₀ jb).mp (by linarith)
 have e8:b≤(c+e)*U^d:= (div_le_iff₀ jb).mp (by linarith)
 have jy:=mulL_le d3 hα
 have ke:=mulL_le e8 hα
 obtain ⟨qh,qf⟩:=QJ.mp c3
 constructor <;> nlinarith only [jy,ke,qh,qf,hX]
lemma eventually_sieve_moment_between [Nonempty ι] {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a1:∀ i,(ν+h i).Coprime W)
   (a8:∀ p,p.Prime → ¬ p∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (i3:∀ᶠ     R:ℝ in atTop,∀ m:Option ι,
     |sieveModelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
       boxMomentPoly c m (λ _ ↦ 1)|≤ε) :
   ∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     (boxMomentPoly c m (λ _ ↦ 1)-2*ε)*sieveMomentScale W L X m
       ≤ observedMomentAt W ν X c h m ∧
     observedMomentAt W ν X c h m
       ≤ (boxMomentPoly c m (λ _ ↦ 1)+2*ε)*sieveMomentScale W L X m:=by
 let U:ℝ → ℝ:=fun X => boxScale W L (sieveRadius X)
 have hU:= (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
 have z0:∀ᶠ   X:ℝ in atTop,∀ m:Option ι,
     |observedMomentAt W ν X c h m -
       (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
         sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) m|≤ X:=by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact eventually_observed_none_error hW hL h a1 a8 c hc
   | some m => exact eventually_observed_some_error hW hL hbv h a1 a8 c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_sieveRadius.eventually i3,
   hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*(W:ℝ)/ε),z0]
   with X hX hb ja qp ha
 intro m
 let P:=m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))
 have hP:0 < P:=by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (Q3.mpr hW)
 have rd:P≤(W:ℝ):=by
   cases m
   · exact Qz
   · exact Q8.mpr (Nat.totient_le W)
 have kh:1≤ sieveDegree m:=by
   have hk:=XQ.mpr (inferInstance:Nonempty ι)
   unfold sieveDegree
   omega
 have gn:0 < U X:=lt_of_lt_of_le zero_lt_one ja
 have a9:U X≤ U X^sieveDegree m:=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ ja kh)
 have fh:2*P≤ε*U X^sieveDegree m:=by
   have h₁:2*(W:ℝ)≤ U X*ε:= (div_le_iff₀ hε).mp qp
   have h₂:=mulR_le a9 hε.le
   have h₃:=mulL_le rd (by norm_num:(0:ℝ)≤2)
   linarith only [h₁,h₂,h₃]
 have hα:0≤ X/2/P:=Qw
   (Qw hX.le (show (0:ℝ)≤2 by norm_num)) hP.le
 have ql:X≤ε*(X/2/P*U  X^sieveDegree m):=by
   have hh:=mulL_le fh hα
   have he:X/2/P*(2*P) = X:=by
     calc
       _ = (X/2*2/P)*P:=by ring
       _ = X/2*2:=div_mul_cancel₀ _ hP.ne'
       _ = X:=by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact combine_model_and_observed hα gn ql (ha m) (hb m)
lemma maynard_moment_gap_algebra {r I J L s ℓ b c:ℝ} (hr:0≤ r) (hI:0 < I) (hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b≤2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L)))≤ c) :
   r*(2*ℓ)*b < c:=by
 have f4:=mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:=by nlinarith only [hJ,hI,Qe hr hI.le]
 have hh:=mul_lt_mul_of_pos_right hj f4
 have he:(J/L)/16*(s*ℓ) = (J/2)*(s*(ℓ/(8*L))):=by ring
 calc
   _≤(r*(2*ℓ))*(2*I*s):=
     mulL_le hb (Qe hr (by positivity))
   _ = (4*r*I)*(s*ℓ):=by ring
   _ < (J/2)*(s*(ℓ/(8*L))):=hh.trans_eq he
   _≤_:=hc
lemma small_error_budget {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ,0 < ε ∧ 2*ε≤ I ∧ (k:ℝ)*(2*ε)≤ I/2:=by
 have hk:(0:ℝ)≤ k:=Qc k
 let ε:=I/(4*((k:ℝ)+1))
 have c2:(0:ℝ) < 4*((k:ℝ)+1):=by linarith
 refine ⟨ε,div_pos hI c2,?_,?_⟩
 · change 2*(I/(4*((k:ℝ)+1)))≤ I
   rw [← mul_div_assoc,div_le_iff₀ c2]
   nlinarith [Qe hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤ I/2
   rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ c2]
   ring_nf
   linarith
lemma maynard_affine_for_wt (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i:Fin k,((a i).val+1) → c a = 0)
   (hI:0 < ∑ a:Fin k → Fin L,(c a)^2)
   (n5:128*((r:ℝ)+1)*(∑   a:Fin k → Fin L,(c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
         (∑ j:Fin L,c (update a m j))^2)
   (hbv:HasBombieriVinogradov) (h:Fin k → ℕ) (c6:Injective h)
   {M b:ℕ} (hM:0 < M)
   (k7:∀ p,p.Prime → ∃ x,∀ i,¬ p∣ M*x+b+h i) (N:ℕ) :
   ∃ x,N < x ∧ r≤((univF:Finset (Fin k)).filter
     (λ i ↦ (M*x+b+h i).Prime)).card:=by
 classical
 letI:Nonempty (Fin k):= ⟨⟨0,hk⟩⟩
 let I:= ∑ a:Fin k → Fin L,(c a)^2
 let Jm:Fin k → ℝ:=fun m => ∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:= ∑ m:Fin k,Jm m
 have y2:128*((r:ℝ)+1)*I < J/(L:ℝ):=by
   rwa [ZK] at n5
 have y0:(0:ℝ) < L:=cast_posN.mpr hL
 have o4:0 < I:=hI
 have hr:(0:ℝ)≤ r:=Qc r
 have ag:I≤ J:=by
   have h₁:= (lt_div_iff₀ y0).mp y2
   have b3:(1:ℝ)≤ L:=by exact_mod_cast hL
   have h₂:(1:ℝ)≤128*((r:ℝ)+1)*L:=by
     have h₃:=Qr (show (1:ℝ)≤128*((r:ℝ)+1) by linarith) b3
     exact h₃
   have hh:=mulR_le h₂ o4.le
   nlinarith only [h₁,hh]
 obtain ⟨ε,hε,cc,cb⟩:=small_error_budget (k:=k) o4
 obtain ⟨D,_,i3⟩:=exists_sieve_model_approximation hL c hε
 obtain ⟨W,ν,hW,x8,_,hν,x6,a1,a8⟩:=
   exists_sifted_affine_ap h c6 hM k7 D
 have he:=eventually_sieve_moment_between hW hL hbv h a1 a8 c hc hε (i3 W hW x6)
 let B:ℕ:=univF.sup h
 have hB:∀ i,h i≤ B:=fun i => ZB (f:=h) (mem_univF i)
 have z9:∀ᶠ   X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (boxMomentPoly c m (λ _ ↦ 1)-2*ε)*sieveMomentScale W L X m
         ≤ observedMomentAt W ν X c h m ∧
       observedMomentAt W ν X c h m
         ≤ (boxMomentPoly c m (λ _ ↦ 1)+2*ε)*sieveMomentScale W L X m) ∧
     2≤ sieveRadius X ∧ 2≤ X ∧ (B:ℝ)≤ X ∧ 2*((M*N+b:ℕ):ℝ)≤ X:=by
   filter_upwards [he,eventually_sieveRadius_geometry,eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ),eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X k2 hR hX s6 bb
   exact ⟨k2,hR.1,hX,s6,bb⟩
 obtain ⟨X,k2,hR,hX,s6,bb⟩:=z9.exists
 have e9:0 < X:=by linarith
 have hℓ:0 < lnR X:=log_posR (by linarith)
 let s:=sieveMomentScale W L X (none:Option (Fin k))
 have hs:0 < s:=by
   unfold s sieveMomentScale
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos e9 (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (boxScale_pos hW hL (by linarith)) _)
 let v:=s*(lnR X/(8*(L:ℝ)))
 have hv:0≤ v:=Qe hs.le (Qw hℓ.le (by positivity))
 have b8:observedMomentAt W ν X c h none≤2*I*s:=by
   have hh:= (k2 (none:Option (Fin k))).2
   rw [boxMomentPoly_one_none] at hh
   exact hh.trans (mulR_le (by linarith only [cc]) hs.le)
 have c5 (m:Fin k):(Jm m-2*ε)*v≤ observedMomentAt W ν X c h (some m):=by
   have hh:= (k2 (some m)).1
   rw [boxMomentPoly_one_some c m ⟨0,hL⟩,sieveMomentScale_ratio hW hL e9] at hh
   exact hh
 have r8:(J/2)*v≤∑ m:Fin k,observedMomentAt W ν X c h (some m):=by
   have hh:=Qf (λ m (_:m∈(univF:Finset (Fin k))) ↦ c5 m)
   rw [← sum_mul,sum_sub_distrib,sum_const,
     card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
   exact (mulR_le
     (show J/2≤ J-(k:ℝ)*(2*ε) by linarith only [ag,cb]) hv).trans hh
 have k5:=maynard_moment_gap_algebra hr o4 y0 hs hℓ y2 b8 r8
 let S:=sieveInterval W ν X
 let u:=sieveWtAt W (sieveRadius X) c h
 have t4:observedMomentAt W ν X c h none = ∑ n∈ S,u n^2:=by
   simp [observedMomentAt,sieveObservable,Option.elim_none,S,u]
 have s8:(∑ m:Fin k,observedMomentAt W ν X c h (some m)) =
     ∑ n∈ S,u n^2*∑ i:Fin k,primeLog (n+h i):=by
   simp only [observedMomentAt,sieveObservable,Option.elim_some,S,u]
   rw [QX]
   exact sum_congr rfl (λ n _ ↦ (mul_sum ..).symm)
 rw [t4,s8] at k5
 have a5:∀ n∈ S,∀ i,(n+h i).Prime → lnR ((n+h i:ℕ):ℝ)≤2*lnR X:=by
   intro n hn i hp
   have v8:(n:ℝ)≤ X:= (Q8.mpr (memIocF.mp (Qa.mp hn).1).2).trans
     (Q4 e9.le)
   have pa:(h i:ℝ)≤ X:= (Q8.mpr (hB i)).trans s6
   have b1:((n+h i:ℕ):ℝ)≤ X^(2:ℕ):=by
     rw [Nat.cast_add]
     nlinarith [Qe e9.le (Q6.mpr hX)]
   have hh:=Qu (cast_posN.mpr hp.pos) b1
   rw [log_powR] at hh
   exact hh
 obtain ⟨n,hn,nk⟩:=exists_prime_count_of_moments r S (λ n i ↦ n+h i) u
   (show 0≤2*lnR X by positivity) a5 k5
 have g4:n ≡ b [MOD M]:= ((Qa.mp hn).2.of_dvd x8).trans hν
 have z8:M*N+b < n:=by
   have e6:= (Z8 (show 0≤ X/2 by positivity)).mp
     (memIocF.mp (Qa.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ) < n by linarith)
 obtain ⟨x,hx,rfl⟩:=exists_affine_parameter z8 g4
 exact ⟨x,hx,nk⟩
end MaynardH2
end

noncomputable section
namespace Labos
open Finset
lemma div_pin {x y d:ℕ} (h:x ≡ y [MOD d]) (e:x/d = y/d):x = y:=by
  change x % d = y % d at h
  rw [← Xm x d,← Xm y d,e,h]
lemma period {a b d Q m n:ℕ} (hb:0 < b) (hq:0 < Q) (h:m ≡ n [MOD d])
    (e:a*m ≡ a*n [MOD b*Q]) :
    m ≡ n [MOD d*(b*Q / Nat.gcd (b*Q) (a*d))]:=by
  wlog le:m≤ n
  · exact (this hb hq h.symm e.symm (by omega)).symm
  obtain ⟨t,ht⟩:= (Nat.modEq_iff_dvd' le).mp h
  have hn:n = m + d*t:=by omega
  rw [hn,Nat.mul_add,← Nat.mul_assoc] at e
  have hh:a*d*0 ≡ a*d*t [MOD b*Q]:=Za (a*m) (by simpa using e)
  have he:=Nat.ModEq.cancel_left_div_gcd (ZC hb hq) hh
  simpa [← hn] using (he.mul_left' d).add_left m
lemma gridCount {a b d Q l j:ℕ} (hb:0 < b) (hq:0 < Q)
    (S:Finset ℕ) (hI:∀ n∈ S,l < n ∧ n≤ b*b)
    (hm:∀ m∈ S,∀ n∈ S,m ≡ n [MOD d]) :
    let g:=Nat.gcd (b*Q) (a*d)
    let D:=d*(b*Q/g)
    (S.filter (λ n ↦ a*n/b % Q = j)).card≤((b*b-l)/D+1)*(b/g+1):=by
  intro g D
  let z:=fun n => a*n % (b*Q)
  let f:=fun n => ((n-l)/D,(z n-b*j)/g)
  have hz (n) (e:a*n/b % Q = j):b*j≤ z n ∧ z n-b*j < b:=by
    have H:z n / b = j:= (Nat.mod_mul_right_div_self _ _ _).trans e
    have A:=Xm (z n) b
    rw [H] at A
    have:=Xs (z n) hb
    omega
  rw [← card_range ((b*b-l)/D+1),← card_range (b/g+1),← card_product]
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hs,he⟩:=Qa.mp hn
    exact mem_product.mpr ⟨mem_range.mpr (Zu (ZD
      (Nat.sub_le_sub_right (hI n hs).2 l))),mem_range.mpr (Zu
        (ZD (hz n he).2.le))⟩
  intro m v9 n c9 e
  obtain ⟨iq,ir⟩:=Qa.mp v9
  obtain ⟨ip,c1⟩:=Qa.mp c9
  have h:=hm m iq n ip
  have hc:z m ≡ z n [MOD g]:=by
    unfold z
    exact ((Nat.mod_modEq _ _).of_dvd (Xc _ _)).trans
      (((h.mul_left' a).of_dvd (W0 _ _)).trans
        ((Nat.mod_modEq _ _).of_dvd (Xc _ _)).symm)
  have he:=div_pin (hc.sub (hz m ir).1 (hz n c1).1 (Nat.ModEq.refl (b*j))) (congrArg Prod.snd e)
  have gz:= (hz m ir).1
  have gy:= (hz n c1).1
  have eq:z m = z n:=by omega
  have hp:m ≡ n [MOD D]:=period hb hq h eq
  have ml:= (hI m iq).1
  have nl:= (hI n ip).1
  have:=div_pin (hp.sub ml.le nl.le (Nat.ModEq.refl l)) (congrArg Prod.fst e)
  omega
end Labos
end

noncomputable section
namespace Labos
open Finset
lemma realBound {B T D Q G:ℝ} (hb:1≤ B) (hd:0 < D) (hq:0 < Q)
    (_ht:0≤ T) (m3:T≤ B*B) (hg:1≤ G) (dr:G≤ D*Q) :
    (T*G/(D*(B*Q))+1)*(B/G+1)≤ T/D/Q + 3*B:=by
  have bp:0 < B:=by linarith
  have gp:0 < G:=by linarith
  have h:T*G/(D*(B*Q))≤ B:=by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (mul_le_mul m3 dr gp.le (by positivity)).trans_eq (by ring)
  have he:T*G/(D*(B*Q))*(B/G) = T/D/Q:=by field_simp
  have:B/G≤ B:=div_le_self bp.le hg
  linarith
lemma gridUpper {a b d Q l j z:ℕ} (hb:0 < b) (hq:0 < Q) (hd:0 < d)
    (ha:a.Coprime b) (hl:l≤ b*b) :
    let S:= (Ioc l (b*b)).filter (λ n ↦ n ≡ z [MOD d])
    ((S.filter (λ n ↦ a*n/b % Q = j)).card:ℝ)≤ S.card/(Q:ℝ) + 5*b:=by
  intro S
  let g:=Nat.gcd (b*Q) (a*d)
  let D:=d*(b*Q/g)
  have gp:0 < g:=Nat.gcd_pos_of_pos_left _ (ZC hb hq)
  have gd:g∣ b*Q:=Xc _ _
  have gbound:g≤ d*Q:=by
    have h:g∣ Nat.gcd (a*(d*Q)) (b*(d*Q)):=Nat.dvd_gcd
      ((W0 _ _).trans ⟨Q,by ring⟩) (gd.trans ⟨d,by ring⟩)
    rw [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul] at h
    exact X0 (by positivity) h
  have he:(D:ℝ)*g = d*((b:ℝ)*Q):=by
    exact_mod_cast (show D*g = d*(b*Q) by dsimp [D]; rw [mul_assoc,Nat.div_mul_cancel gd])
  have dp:0 < D:=ZC hd (XP (X0 (by positivity) gd) gp)
  have gc:=gridCount (a:=a) (j:=j) (l:=l) (d:=d) hb hq S
    (λ n hn ↦ mem_Ioc.mp (Qa.mp hn).1)
    (λ m hm n hn ↦ (Qa.mp hm).2.trans (Qa.mp hn).2.symm)
  have hT:(l:ℝ)≤(b:ℝ)*b:=by exact_mod_cast hl
  have hr:=MaynardH2.residueInterval_error (a:=z) (Qc l) hT hd
  rw [← Nat.cast_mul,Nat.floor_natCast,Nat.floor_natCast,Nat.cast_mul] at hr
  have hs:((b:ℝ)*b-l)/d≤ S.card+2:=by
    change |(S.card:ℝ)-_|≤_ at hr
    linarith [(QJ.mp hr).1]
  have f6:(1:ℝ)≤ Q:=by exact_mod_cast hq
  have eg:(1:ℝ)≤ b:=by exact_mod_cast hb
  calc
    _≤((((b*b-l)/D:ℕ):ℝ)+1) * (((b/g:ℕ):ℝ)+1):=by exact_mod_cast gc
    _≤(((b:ℝ)*b-l)*g/(d*((b:ℝ)*Q))+1)*((b:ℝ)/g+1):=by
      apply mul_le_mul _ _ (by positivity) (by have:=Q6.mpr hT; positivity)
      · apply add_le_add_left
        rw [← he,mul_div_mul_right _ _ (by positivity:(g:ℝ)≠0),← Nat.cast_mul,
          ← Nat.cast_sub hl]
        exact Nat.cast_div_le
      · exact add_le_add_left Nat.cast_div_le _
    _≤((b:ℝ)*b-l)/d/Q + 3*b:=realBound eg (by positivity) (by positivity)
      (by linarith) (by simp) (by exact_mod_cast gp) (by exact_mod_cast gbound)
    _≤_:=by
      have hh:=Zm hs (Qc Q)
      rw [add_div] at hh
      linarith [div_le_self (by norm_num:(0:ℝ)≤2) f6]
end Labos
end

noncomputable section
namespace Labos
open Finset MaynardH2
lemma gridError {a b d Q l j z:ℕ} (hb:0 < b) (hq:0 < Q) (hd:0 < d)
    (ha:a.Coprime b) (hl:l≤ b*b) (hj:j < Q) :
    let S:= (Ioc l (b*b)).filter (λ n ↦ n ≡ z [MOD d])
    |((S.filter (λ n ↦ a*n/b % Q = j)).card:ℝ) - S.card/(Q:ℝ)|≤ Q*(5*(b:ℝ)):=by
  intro S
  let f:=fun n => a*n/b % Q
  let C:=fun i => ((S.filter (λ n ↦ f n = i)).card:ℝ)
  let A:= (S.card:ℝ)/Q + 5*b
  have hu (i:ℕ):C i≤ A:=gridUpper hb hq hd ha hl
  have he:∑ i∈ range Q,C i = (S.card:ℝ):=by
    have H:=sum_card_fiberwise_eq_card_filter S (range Q) f
    rw [filter_true_of_mem (λ n _ ↦ mem_range.mpr (Xs _ hq))] at H
    unfold C
    exact_mod_cast H
  have h:=ZZ (f:=fun i => A - C i) (λ i _ ↦ Q6.mpr (hu i))
    (mem_range.mpr hj)
  rw [sum_sub_distrib,sum_const,he,card_range,nsmul_eq_mul] at h
  have hc:(Q:ℝ)*A = S.card + Q*(5*(b:ℝ)):=by
    unfold A
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  have uu:=hu j
  rw [hc] at h
  unfold A at h uu
  change |C j - _|≤_
  rw [QJ]
  have f6:(1:ℝ)≤ Q:=by exact_mod_cast hq
  constructor <;> linarith [XG (show 0≤5*(b:ℝ) by positivity) f6]
variable {ι:Type*} [DecidableEq ι] {W ν a b Q j l:ℕ} {R:ℝ}
lemma rootClass (hW:0 < W) (h:ι → ℕ) (u:sifted W R → Finset ι)
    {z:ℕ} (hz:z ≡ ν [MOD W]) (hs:∀ p:sifted W R,∀ i∈ u p,(p:ℕ)∣ z+h i) :
    ∃ d:ℕ,0 < d ∧ ∀ n:ℕ,(n ≡ ν [MOD W] ∧
        ∀ p:sifted W R,∀ i∈ u p,(p:ℕ)∣ n+h i)↔ n ≡ z [MOD d]:=by
  classical
  let T:=sifted W R
  let P:= (univ:Finset T).filter (λ p ↦ u p ≠ ∅)
  have hp (p:T):Nat.Prime (p:ℕ):=sifted_prime p.2
  have hh:W.Coprime (∏ p∈ P,(p:ℕ)):=QM (λ p _ ↦
    ((hp p).coprime_iff_not_dvd.mpr (sifted_not_dvd p.2)).symm)
  have hc:Set.Pairwise (P:Set T) (λ p q ↦ Nat.Coprime (p:ℕ) (q:ℕ)):=
    λ p _ q _ ne ↦ (QL (hp p) (hp q)).mpr (λ e ↦ ne (Subtype.ext e))
  refine ⟨_,ZC hW (Zi (s:=P) (f:=fun p:T => (p:ℕ)) (λ p _ ↦ (hp p).pos)),?_⟩
  intro n
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hh,modEq_prod_iff P (λ p:T ↦ (p:ℕ)) hc]
  constructor
  · rintro ⟨hn,hu⟩
    refine ⟨hn.trans hz.symm,λ p a2 ↦ ?_⟩
    obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr (Qa.mp a2).2
    exact QW (h i) ((Nat.modEq_zero_iff_dvd.mpr (hu p i hi)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hs p i hi)).symm)
  · rintro ⟨hn,hu⟩
    refine ⟨hn.trans hz,λ p i hi ↦ ?_⟩
    have hm:p∈ P:=Qa.mpr ⟨mem_univ _,λ e ↦ by simp [e] at hi⟩
    exact Nat.modEq_zero_iff_dvd.mp (((hu p hm).add_right (h i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hs p i hi)))
end Labos
end

noncomputable section
namespace Labos
open Finset MaynardH2
variable {ι:Type*} [DecidableEq ι] [Fintype ι] {W ν a b Q j l:ℕ} {R:ℝ}
set_option maxHeartbeats 850000 in
lemma rootError (hW:0 < W) (h:ι → ℕ) (u:sifted W R → Finset ι)
    (hb:0 < b) (hq:0 < Q) (ha:a.Coprime b) (hj:j < Q) :
    let S:=sieveInterval W ν ((b:ℝ)^2)
    |(∑ n∈ S.filter (λ n ↦ a*n/b % Q = j),selRootWt h n u) -
      (∑ n∈ S,selRootWt h n u)/(Q:ℝ)|≤ Q*(5*(b:ℝ)):=by
  classical
  intro S
  let f:=fun n => ∀ p:sifted W R,∀ i∈ u p,(p:ℕ)∣ n+h i
  have he (A:Finset ℕ):(∑ n∈ A,selRootWt h n u) = ((A.filter f).card:ℝ):=
    by
      rw [← sum_boole f A]
      apply sum_congr rfl
      intro n _
      by_cases h':f n <;> unfold selRootWt <;> simp only [f] at h' ⊢ <;> simp [h']
  rw [he,he,filter_comm]
  by_cases hn:(S.filter f).Nonempty
  · obtain ⟨z,hz⟩:=hn
    obtain ⟨ho,hu⟩:=Qa.mp hz
    obtain ⟨d,hd,hc⟩:=rootClass hW h u (Qa.mp ho).2 hu
    let l:= ⌊(b:ℝ)^2/2⌋₊
    have H:⌊(b:ℝ)^2⌋₊ = b*b:=by rw [pow_two,← Nat.cast_mul,Nat.floor_natCast]
    have hl:l≤ b*b:=H ▸ QD (half_le_self (Qi (b:ℝ)))
    have eq:S.filter f = (Ioc l (b*b)).filter (λ n ↦ n ≡ z [MOD d]):=by
      ext n
      simp only [S,sieveInterval,mem_filter,H,and_assoc]
      exact and_congr_right (λ _ ↦ hc n)
    rw [eq]
    exact gridError hb hq hd ha hl hj
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp
    positivity
set_option maxHeartbeats 900000 in
lemma pairError (hW:0 < W) (h:ι → ℕ) (coeff:(sifted W R → Finset ι) → ℝ)
    {B:ℝ} (hB:0≤ B) (hc:∀ d,|coeff d|≤ B)
    (hb:0 < b) (hq:0 < Q) (ha:a.Coprime b) (hj:j < Q) :
    let S:=sieveInterval W ν ((b:ℝ)^2)
    let T:=univ.filter (λ d ↦ coeff d≠0)
    |(∑ n∈ S.filter (λ n ↦ a*n/b % Q = j),sieveObservedWt h coeff n ^ 2) -
      (∑ n∈ S,sieveObservedWt h coeff n ^ 2)/(Q:ℝ)| ≤
        B^2*((T.card:ℝ)^2*(Q*(5*(b:ℝ)))):=by
  classical
  intro S T
  let U:= (sifted W R → Finset ι)
  let F:Finset ℕ → U × U → ℝ:=fun A de =>
    ∑ n∈ A,selRootWt h n (λ p ↦ de.1 p ∪ de.2 p)
  let A:=S.filter (λ n ↦ a*n/b % Q = j)
  have he (I:Finset ℕ):(∑ n∈ I,sieveObservedWt h coeff n ^ 2) =
      ∑ de:U × U,coeff de.1 * coeff de.2 * F I de:=by
    have hf:=sum_observedMoment_expanded h coeff I none
    simp only [sieveObservable,Option.elim_none,mul_one] at hf
    rw [hf,Fintype.sum_prod_type]
  have H:=wted_pair_discr coeff (F A) (λ d ↦ F S d / Q)
    (λ _ ↦ Q*(5*(b:ℝ))) hB hc (λ d ↦ rootError (ν:=ν) hW h _ hb hq ha hj)
  rw [he,he,sum_div]
  simp only [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,← mul_div_assoc] at H
  rw [pow_two (T.card:ℝ)]
  exact H
end Labos
end

noncomputable section
namespace Labos
open Finset renaming univ → univF,mem_univ → mem_univF,mem_Ioc → memIocF
open Real renaming log → lnR,log_pos → log_posR,log_pow → log_powR
open Nat (cast_nonneg cast_le floor_le)
open Nat renaming cast_pos → cast_posN
open Function (Injective update)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open Finset Real Filter OAI.LargePrimeGaps MaynardH2
variable {ι:Type*} [DecidableEq ι] [Fintype ι] {W ν L Q:ℕ}
set_option maxHeartbeats 1500000 in
lemma gridMass (hW:0 < W) (hL:0 < L) (hq:0 < Q) (h:ι → ℕ)
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,∀ a b j:ℕ,X = (b:ℝ)^2 → 0 < b → a.Coprime b → j < Q →
     let I:=sieveInterval W ν X
     let u:=sieveWtAt W (sieveRadius X) c h
     (∑ n∈ I.filter (λ n ↦ a*n/b % Q = j),u n ^ 2) ≤
       (∑ n∈ I,u n ^ 2)/(Q:ℝ) + X:=by
 classical
 obtain ⟨A₀,y3,hA⟩:=exists_sieveEulerProduct_log_bound hW
 let k:=Fintype.card ι
 let C:=coeffBound c
 let K:= (Q:ℝ)*5*C^2*A₀^(4*k)
 have hK:0 < K:=by
   have hC:0 < C:=coeffBound_pos c
   dsimp [K]
   positivity
 have a5:=eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:=1/4) (by norm_num) (ZN.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry,eventually_ge_atTop (1:ℝ),a5] with X b6 hX m8
 let R:=sieveRadius X
 let A:=sieveEulerProduct W R
 let T:=sifted W R
 let coeff:=expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):=univF.filter (λ d ↦ coeff d≠0)
 have j8:1≤ R:=Wh.trans b6.1
 have ep:0≤ R:=Qj.trans j8
 have ff:0≤ A:=Qj.trans (sieveEulerProduct_ge_one W R)
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => sifted_prime hp
 have f5:=count_supported_sels     (T:=T) (λ p a2  ↦ (hp p a2).two_le)  ep  S
   (λ   d hd ↦  expandedSieveWt_support (λ   p a2 ↦  (hp p a2).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a2 ↦ (hp p a2).pos)
       hL j8 c hc hr) (Qa.mp hd).2)
 rw [sieveEulerProduct_subtype] at f5
 intro a b j he hb c3 hj I u
 have hC:= (coeffBound_pos c).le
 have rx:= (sieveEulerProduct_ge_one W R).trans' Qj
 have ha:∀ d,|expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c) d|≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*sieveEulerProduct W R^Fintype.card ι
   rw [← sieveEulerProduct_subtype W R]
   exact expandedSieveWt_abs_le (λ p hp ↦ (sifted_prime hp).two_le)
     (boxArrayWt R c) hC (λ a ↦ abs_tupleBoxWt_le j8 c hC (abs_coeff_le_bound c) _) d
 have i6:|(∑   n∈ I.filter (λ n ↦ a*n/b % Q = j),u n ^ 2) -
      (∑ n∈ I,u n ^ 2)/(Q:ℝ)| ≤
        (C*A^k)^2*((S.card:ℝ)^2*(Q*(5*(b:ℝ)))):=by
   unfold I
   conv_lhs => rw [show sieveInterval W ν X = sieveInterval W ν ((b:ℝ)^2) by rw [he]]
   exact pairError hW h coeff (Qe hC (Q5 rx _)) ha hb hq c3 hj
 have t6:lnR R≤ lnR X:=Qu (by linarith) (by linarith only [b6.2,hX])
 have fe:A≤ A₀*lnR X:= (hA R b6.1).trans (mulL_le t6 y3.le)
 rw [rpow_natCast] at m8
 apply sub_le_iff_le_add'.mp
 apply (le_trans (XM _) i6).trans
 calc
   _≤(C*A^k)^2*((R*A^k)^2*(Q*(5*(b:ℝ)))):=
     mulL_le (mulR_le (pow_le_pow_left₀ (Qc _) f5 2) (by positivity)) (Qi _)
   _ = (Q:ℝ)*5*C^2*R^2*b*A^(4*k):=by rw [pow_mul]; ring
   _≤(Q:ℝ)*5*C^2*R^2*b*(A₀*lnR X)^(4*k):=
     mulL_le (pow_le_pow_left₀ ff fe _) (by positivity)
   _ = K*(R^2*lnR X^(4*k))*b:=by unfold K; rw [mul_pow]; ring
   _≤ K*(R^2*(K⁻¹*X^(1/4:ℝ)))*b:=
     mulR_le (mulL_le (mulL_le m8 (Qi _)) hK.le) (by positivity)
   _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/4:ℝ))*b:=by
     rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]; ring
   _ = X:=by
     rw [mul_inv_cancel₀ hK.ne',one_mul,← Qq (by linarith),
       show (1/4:ℝ)+1/4 = 1/2 by norm_num,← sqrt_eq_rpow,he,Wu (by positivity),pow_two]
end Labos
end

noncomputable section
namespace Labos
open Finset
lemma phiProduct (S:Finset Nat.Primes) :
    let Q:= ∏ p∈ S,(p:ℕ)
    (1+∑ p∈ S,1/((p:ℕ):ℝ))*Q.totient≤(Q:ℝ):=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    let Q:= ∏ q∈ S,(q:ℕ)
    let T:= ∑ q∈ S,1/((q:ℕ):ℝ)
    have hQ:Nat.Coprime (p:ℕ) Q:=QM (λ q hq ↦
      (QL p.prop q.prop).mpr (λ e ↦ hp (Subtype.ext e ▸ hq)))
    have ht:0≤ T:=sum_nonneg (λ _ _ ↦ by positivity)
    have h:(0:ℝ) < (p:ℕ):=by exact_mod_cast p.prop.pos
    have hc:(1+(1/((p:ℕ):ℝ)+T))*((p:ℕ)-1:ℝ)≤(p:ℕ)*(1+T):=by
      have hh:=Wi (ne_of_gt h)
      linarith [QH.mpr h]
    dsimp only
    rw [prod_insert hp,ZJ hp,Xj hQ,Wx p.prop,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub p.prop.one_le,Nat.cast_one,← mul_assoc]
    exact (Q7 hc (Qc _)).trans (by
      rw [mul_assoc]
      exact Ql ih h.le)
lemma rareQ (C:ℝ):∃ Q:ℕ,0 < Q ∧ C*Q.totient≤(Q:ℝ):=by
  by_contra! h
  apply ZY
  apply summable_of_sum_le (c:=C) (λ _ ↦ by positivity)
  intro S
  let Q:= ∏ p∈ S,(p:ℕ)
  have hp:0 < Q:=Zi (λ p _ ↦ p.prop.pos)
  have ht:(0:ℝ) < Q.totient:=by exact_mod_cast Q3.mpr hp
  have hh:(1+∑ p∈ S,1/((p:ℕ):ℝ))*Q.totient < C*Q.totient:= (phiProduct S).trans_lt (h Q hp)
  linarith [(mul_lt_mul_iff_left₀ ht).mp hh]
def forbidden (Q J:ℕ):= (range J).biUnion λ i ↦
  (range Q).filter (λ j ↦ (j+i).Coprime Q)
lemma forbidden_card (Q J:ℕ):(forbidden Q J).card≤ J * Q.totient:=by
  apply card_biUnion_le.trans
  rw [← card_range J,← smul_eq_mul,← sum_const,card_range]
  apply Qf
  intro i _
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_injOn (λ j ↦ (j+i)%Q)
  · intro j hj
    obtain ⟨hl,hh⟩:=Qa.mp hj
    refine Qa.mpr ⟨mem_range.mpr (Xs _ (Zt (mem_range.mp hl))),?_⟩
    rw [W8]
    exact ((Nat.mod_modEq (j+i) Q).gcd_eq).trans hh
  intro m hm n hn e
  exact (QW i (show m+i ≡ n+i [MOD Q] from e)).eq_of_lt_of_lt
    (mem_range.mp (Qa.mp hm).1) (mem_range.mp (Qa.mp hn).1)
lemma forbidden_mem {Q J n i:ℕ} (hQ:0 < Q) (hi:i < J)
    (hp:(n+i).Prime) (h:Q < n+i):n%Q∈ forbidden Q J:=by
  have hc:(n+i).Coprime Q:=hp.coprime_iff_not_dvd.mpr (Zx hQ h)
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,Qa.mpr ⟨mem_range.mpr (Xs _ hQ),
    (((Nat.mod_modEq n Q).add_right i).gcd_eq).trans hc⟩⟩
end Labos
end

noncomputable section
namespace Labos
open Finset MaynardH2
set_option maxHeartbeats 1300000 in
lemma goodCluster {S:Finset ℕ} {u:ℕ → ℝ} {M X A:ℝ} {k Q J:ℕ} {h:Fin k → ℕ}
    (f:ℕ → ℕ) (hQ:0 < Q) (hA:0≤ A) (hx:(Q:ℝ)*X≤ M)
    (a7:(k:ℝ)*J*Q.totient≤ Q) (hm:∑ n∈ S,u n^2≤ M)
    (hf:∀ j < Q,(∑ n∈ S.filter (λ n ↦ f n = j),u n^2)≤(∑ n∈ S,u n^2)/(Q:ℝ) + X)
    (k5:3*A*M < ∑ n∈ S,u n^2 * ∑ i,primeLog (n+h i))
    (a5:∀ n∈ S,∀ i,(n+h i).Prime → Real.log (n+h i:ℕ)≤ A) :
    ∃ n∈ S,f n ∉ forbidden Q J ∧ 2≤(univ.filter (λ i ↦ (n+h i).Prime)).card:=by
  let T:=forbidden Q J
  let V:=S.filter (λ n ↦ f n∈ T)
  have m0:0≤ M:=le_trans (sum_nonneg (λ _ _ ↦ Qi _)) hm
  have q0:(0:ℝ) < Q:=by positivity
  have kj:(k:ℝ)*(T.card:ℝ)≤ Q:=by
    rw [mul_assoc] at a7
    exact (Ql (show (T.card:ℝ)≤ J*(Q.totient:ℝ) by
      exact_mod_cast forbidden_card Q J) (Qc k)).trans a7
  have fu:(k:ℝ)*(∑    n∈ V,u n^2)≤2*M:=by
    have H:∑ n∈ V,u n^2≤∑ _∈ T,(M/(Q:ℝ) + M/Q):=by
      unfold V
      rw [← sum_fiberwise_eq_sum_filter S T f (λ n ↦ u n^2)]
      apply Qf
      intro j hj
      obtain ⟨i,_,hi⟩:=mem_biUnion.mp hj
      exact (hf j (mem_range.mp (Qa.mp hi).1)).trans
        (add_le_add (Zm hm q0.le) ((le_div_iff₀' q0).mpr hx))
    rw [sum_const,nsmul_eq_mul] at H
    apply (Ql H (Qc k)).trans
    rw [← mul_assoc]
    apply (Q7 kj (by positivity:0≤ M/(Q:ℝ)+M/Q)).trans
    rw [mul_add,mul_div_cancel₀ _ q0.ne']
    linarith
  by_contra! H
  have ap  (n) (hn:n∈ S) :
      u n^2*(∑ i,primeLog (n+h i))≤ u n^2*A +
      (if f n∈ T then u n^2 else 0)*k*A:=by
    apply (Ql (primeLog_sum_le_card (λ i ↦ n+h i) (a5 n hn))
      (Qi (u n))).trans
    by_cases t:f n∈ T
    · rw [Qv t]
      have ed:((univ.filter (λ i ↦ (n+h i).Prime)).card:ℝ)≤ k:=by
        exact_mod_cast (show (univ.filter (λ i ↦ (n+h i).Prime)).card≤ k by
          simpa using Zz univ (λ i ↦ (n+h i).Prime))
      apply le_add_of_nonneg_of_le (by positivity)
      rw [← mul_assoc]
      exact Q7 (Ql ed (Qi _)) hA
    · rw [Qk t,zero_mul,zero_mul,add_zero]
      have ed:((univ.filter (λ i ↦ (n+h i).Prime)).card:ℝ)≤1:=by
        exact_mod_cast Wz (H n hn t)
      exact Ql (Zc hA ed) (Qi _)
  have j9:= (k5.trans_le (Qf ap))
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← sum_filter] at j9
  change _ < _ + (∑ n∈ V,u n^2)*k*A at j9
  linarith [Q7 hm hA,Q7 fu hA]
end Labos
end

noncomputable section
namespace Labos
open Finset Filter
lemma ratRep (q:ℚ) (hq:0 < (q:ℝ)):(q:ℝ) = (q.num.natAbs:ℝ)/q.den:=by
  have hn:= (Rat.num_pos.mpr (show 0 < q by exact_mod_cast hq)).le
  have hh:(q.num.natAbs:ℝ) = q.num:=by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn]
  rw [hh,Rat.cast_def]
lemma approx {k:ℝ} (hk:1 < k) (hi:Irrational k) {P:ℝ → Prop}
    (hP:∀ᶠ X in atTop,P X) :
    ∃ a b:ℕ,P ((b:ℝ)^2) ∧ 0 < b ∧ a.Coprime b ∧ |k - (a:ℝ)/b| < 1/(b:ℝ)^2:=by
  obtain ⟨C,hC⟩:=eventually_atTop.mp hP
  obtain ⟨N,hN⟩:=exists_nat_gt C
  obtain ⟨M,hM⟩:=exists_nat_gt ((k+1)*N)
  by_contra! h
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi
  refine ((Finset.finite_toSet ((range M ×ˢ range N).image (λ t ↦ (t.1:ℚ)/t.2)))).subset ?_
  intro q hq
  change |k-(q:ℝ)| < 1/(q.den:ℝ)^2 at hq
  have h1:(1:ℝ)≤ q.den:=by exact_mod_cast q.pos
  have err:=abs_lt.mp (hq.trans_le (div_le_self (by norm_num) (one_le_pow₀ h1)))
  have d2:0 < (q:ℝ):=by linarith
  have eq:=ratRep q d2
  have hd:q.den < N:=by
    by_contra! hn
    have H:=hC ((q.den:ℝ)^2) (by nlinarith [Q8 (α:=ℝ) |>.mpr hn])
    exact (h q.num.natAbs q.den H q.pos q.reduced).not_gt (by rwa [← eq])
  have hm:q.num.natAbs < M:=by
    have hu:(q.num.natAbs:ℝ)/q.den < k+1:=by rw [← eq]; linarith
    have hh:= (div_lt_iff₀ (by linarith:0 < (q.den:ℝ))).mp hu
    exact_mod_cast hh.trans ((mul_lt_mul_of_pos_left (ZE.mpr hd) (by linarith:0 < k+1)).trans hM)
  refine mem_image.mpr ⟨(q.num.natAbs,q.den),mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hd⟩,?_⟩
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  exact eq.symm
lemma scaledClose {k:ℝ} {a b n:ℕ} (hb:0 < b)
    (ha:|k - (a:ℝ)/b| < 1/(b:ℝ)^2) (hn:(n:ℝ)≤(b:ℝ)^2) :
    ((a*n/b:ℕ):ℝ) - 1≤ k*n ∧ k*n < ((a*n/b:ℕ):ℝ) + 2:=by
  have hh:|(k-(a:ℝ)/b)*n|≤1:=by
    rw [abs_mul,Qh (Qc n:(0:ℝ)≤ n)]
    exact (mul_le_mul ha.le hn (by positivity) (by positivity)).trans_eq (Wi (by positivity))
  rw [sub_mul,div_mul_eq_mul_div,← Nat.cast_mul] at hh
  have hl:=Q4 (show 0≤((a*n:ℕ):ℝ)/b by positivity)
  have hu:=Qx (((a*n:ℕ):ℝ)/b)
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at hl hu
  constructor <;> linarith [(QJ.mp hh).1,(QJ.mp hh).2]
end Labos
end

noncomputable section
namespace Labos
open Finset renaming univ → univF,mem_univ → mem_univF,mem_Ioc → memIocF
open Real renaming log → lnR,log_pos → log_posR,log_pow → log_powR
open Nat (cast_nonneg cast_le floor_le)
open Nat renaming cast_pos → cast_posN
open Function (Injective update)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open Finset Real Filter OAI.LargePrimeGaps MaynardH2
variable {k L:ℕ}
lemma scaleBig {I:ℝ} (hi:0 < I) {W:ℕ} (hW:0 < W) (hL:0 < L)
    (hk:0 < k) (Q:ℕ) :
    ∀ᶠ X:ℝ in atTop,Q*X≤2*I*sieveMomentScale W L X (none:Option (Fin k)):=by
  have ht:= (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
  filter_upwards [ht.eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop ((Q:ℝ)*W/I),
    eventually_gt_atTop (0:ℝ)] with X hu hv hx
  let U:=boxScale W L (sieveRadius X)
  have h:(Q:ℝ)*W/I≤ U^k:=hv.trans (le_self_pow₀ hu hk.ne')
  simp only [sieveMomentScale,sieveDegree,Option.elim_none,Fintype.card_fin,Nat.add_zero]
  have hw:(0:ℝ) < W:=by positivity
  calc
    _≤(U^k*I)*X/W:=by
      rw [le_div_iff₀ hw,mul_right_comm]
      exact Q7 ((div_le_iff₀ hi).mp h) hx.le
    _ = _:=by unfold U; ring
set_option maxHeartbeats 1800000 in
lemma irrCluster (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i:Fin k,((a i).val+1) → c a = 0)
   (hI:0 < ∑ a:Fin k → Fin L,(c a)^2)
   (n5:128*((3:ℝ)+1)*(∑   a:Fin k → Fin L,(c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
         (∑ j:Fin L,c (update a m j))^2)
   (hbv:HasBombieriVinogradov) (h:Fin k → ℕ) (c6:Injective h)
   (k7:∀ p,p.Prime → ∃ x,∀ i,¬ p∣1*x+0+h i) (N:ℕ)
   {ξ:ℝ} (hξ:1 < ξ) (w3:Irrational ξ) :
   ∃ n:ℕ,N < n ∧ 2≤(univ.filter (λ i ↦ (n+h i).Prime)).card ∧
     ∀ y:ℕ,y.Prime → ξ*(n+1)≤ y → (y:ℝ)≤ξ*((n:ℝ)+(univ.sup h:ℕ)) → False:=by
 classical
 letI:Nonempty (Fin k):= ⟨⟨0,hk⟩⟩
 let I:= ∑ a:Fin k → Fin L,(c a)^2
 let Jm:Fin k → ℝ:=fun m => ∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:= ∑ m:Fin k,Jm m
 have y2:128*((3:ℝ)+1)*I < J/(L:ℝ):=by
   rwa [ZK] at n5
 have y0:(0:ℝ) < L:=cast_posN.mpr hL
 have o4:0 < I:=hI
 have hr:(0:ℝ)≤3:=by norm_num
 have ag:I≤ J:=by
   have h₁:= (lt_div_iff₀ y0).mp y2
   have b3:(1:ℝ)≤ L:=by exact_mod_cast hL
   have h₂:(1:ℝ)≤128*((3:ℝ)+1)*L:=by
     have h₃:=Qr (show (1:ℝ)≤128*((3:ℝ)+1) by linarith) b3
     exact h₃
   have hh:=mulR_le h₂ o4.le
   nlinarith only [h₁,hh]
 obtain ⟨ε,hε,cc,cb⟩:=small_error_budget (k:=k) o4
 obtain ⟨D,_,i3⟩:=exists_sieve_model_approximation hL c hε
 obtain ⟨W,ν,hW,x8,_,hν,x6,a1,a8⟩:=
   exists_sifted_affine_ap h c6 XO k7 D
 have he:=eventually_sieve_moment_between hW hL hbv h a1 a8 c hc hε (i3 W hW x6)
 let B:ℕ:=univF.sup h
 have hB:∀ i,h i≤ B:=fun i => ZB (f:=h) (mem_univF i)
 let Z:= ⌈ξ*B⌉₊+3
 obtain ⟨Q,hQ,a7⟩:=rareQ ((k:ℝ)*Z)
 let N':=N+Q
 have hg:=gridMass (ν:=ν) hW hL hQ h c hc
 have dr:=scaleBig o4 hW hL hk Q
 have z9:=he.and (hg.and (dr.and (eventually_sieveRadius_geometry.and
   ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop (B:ℝ)).and
     (eventually_ge_atTop (2*(N':ℝ))))))))
 obtain ⟨a,b,⟨k2,ga,am,b6,hX,s6,bb⟩,hb,c3,d4⟩:=approx hξ w3 z9
 let X:= (b:ℝ)^2
 change 2≤ X at hX
 change (B:ℝ)≤ X at s6
 change 2*(N':ℝ)≤ X at bb
 have hR:2≤ sieveRadius X:=b6.1
 have e9:0 < X:=by linarith
 have hℓ:0 < lnR X:=log_posR (by linarith)
 let s:=sieveMomentScale W L X (none:Option (Fin k))
 have hs:0 < s:=by
   unfold s sieveMomentScale
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos e9 (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (boxScale_pos hW hL (by linarith)) _)
 let v:=s*(lnR X/(8*(L:ℝ)))
 have hv:0≤ v:=Qe hs.le (Qw hℓ.le (by positivity))
 have b8:observedMomentAt W ν X c h none≤2*I*s:=by
   have hh:= (k2 (none:Option (Fin k))).2
   rw [boxMomentPoly_one_none] at hh
   exact hh.trans (mulR_le (by linarith only [cc]) hs.le)
 have c5 (m:Fin k):(Jm m-2*ε)*v≤ observedMomentAt W ν X c h (some m):=by
   have hh:= (k2 (some m)).1
   rw [boxMomentPoly_one_some c m ⟨0,hL⟩,sieveMomentScale_ratio hW hL e9] at hh
   exact hh
 have r8:(J/2)*v≤∑ m:Fin k,observedMomentAt W ν X c h (some m):=by
   have hh:=Qf (λ m (_:m∈(univF:Finset (Fin k))) ↦ c5 m)
   rw [← sum_mul,sum_sub_distrib,sum_const,
     card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
   exact (mulR_le
     (show J/2≤ J-(k:ℝ)*(2*ε) by linarith only [ag,cb]) hv).trans hh
 have k5:=maynard_moment_gap_algebra hr o4 y0 hs hℓ y2 (le_refl (2*I*s)) r8
 let S:=sieveInterval W ν X
 let u:=sieveWtAt W (sieveRadius X) c h
 have t4:observedMomentAt W ν X c h none = ∑ n∈ S,u n^2:=by
   simp [observedMomentAt,sieveObservable,Option.elim_none,S,u]
 have s8:(∑ m:Fin k,observedMomentAt W ν X c h (some m)) =
     ∑ n∈ S,u n^2*∑ i:Fin k,primeLog (n+h i):=by
   simp only [observedMomentAt,sieveObservable,Option.elim_some,S,u]
   rw [QX]
   exact sum_congr rfl (λ n _ ↦ (mul_sum ..).symm)
 rw [t4] at b8
 rw [s8] at k5
 have a5:∀ n∈ S,∀ i,(n+h i).Prime → lnR ((n+h i:ℕ):ℝ)≤2*lnR X:=by
   intro n hn i hp
   have v8:(n:ℝ)≤ X:= (Q8.mpr (memIocF.mp (Qa.mp hn).1).2).trans
     (Q4 e9.le)
   have pa:(h i:ℝ)≤ X:= (Q8.mpr (hB i)).trans s6
   have b1:((n+h i:ℕ):ℝ)≤ X^(2:ℕ):=by
     rw [Nat.cast_add]
     nlinarith [Qe e9.le (Q6.mpr hX)]
   have hh:=Qu (cast_posN.mpr hp.pos) b1
   rw [log_powR] at hh
   exact hh
 obtain ⟨n,hn,hf,c9⟩:=goodCluster (S:=S) (u:=u) (h:=h) (A:=2*lnR X)
   (λ n ↦ a*n/b % Q) hQ (by positivity) am a7 b8
   (λ j hj ↦ ga a b j rfl hb c3 hj) k5 a5
 have z8:N' < n:=by
   have e6:= (Z8 (show 0≤ X/2 by positivity)).mp (mem_Ioc.mp (Qa.mp hn).1).1
   exact_mod_cast (show (N':ℝ) < n by linarith)
 unfold N' at z8
 refine ⟨n,by omega,c9,?_⟩
 intro y hy ly uy
 have v8:(n:ℝ)≤ X:= (Q8.mpr (memIocF.mp (Qa.mp hn).1).2).trans
   (Q4 e9.le)
 obtain ⟨l,r⟩:=scaledClose hb d4 v8
 have hq:Q < y:=by
   have cr:(Q:ℝ) < n:=by exact_mod_cast (show Q < n by omega)
   have j5:=mul_lt_mul_of_pos_right hξ (show 0 < (n:ℝ)+1 by positivity)
   exact_mod_cast (show (Q:ℝ) < y by linarith only [cr,ly,j5])
 have hl:a*n/b≤ y:=by exact_mod_cast (show ((a*n/b:ℕ):ℝ)≤ y by linarith)
 have hu:y < a*n/b + Z:=by
   change (y:ℝ)≤ξ*((n:ℝ)+B) at uy
   apply ZE (α:=ℝ) |>.mp
   unfold Z
   push_cast
   linarith [ZS (ξ*B)]
 apply hf
 exact forbidden_mem (i:=y-a*n/b) hQ (by omega) (by rwa [QQ hl])
   (by rwa [QQ hl])
end Labos
end

noncomputable section
namespace Labos
open Finset
lemma inc_admissible {k M b:ℕ} {H:Finset ℕ}
    (d0:H.card = k) (f4:∀ a∈ H,k.factorial∣ a)
    (a1:∀ p,p.Prime → p∣ M → ∀ a∈ H,¬ p∣ b + a) :
    ∀ p,p.Prime → ∃ x,∀ a∈ H,¬ p∣ M * x + b + a:=by
  classical
  intro p hp
  by_cases hM:p∣ M
  · exact ⟨0,by simpa using a1 p hp hM⟩
  let:Fact p.Prime:= ⟨hp⟩
  have rj:(M:ZMod p)≠0:=fun h => hM ((ZMod.natCast_eq_zero_iff M p).mp h)
  obtain ⟨r,hr⟩:∃ r:ZMod p,∀ a∈ H,r + (a:ZMod p)≠0:=by
    by_cases il:p≤ k
    · refine ⟨1,λ a ha ↦ ?_⟩
      have hd:= (Nat.dvd_factorial hp.pos il).trans (f4 a ha)
      rw [(ZMod.natCast_eq_zero_iff a p).mpr hd,add_zero]
      exact one_ne_zero
    · let T:Finset (ZMod p):=H.image (λ a:ℕ ↦ -(a:ZMod p))
      have hT:T.card < (Finset.univ:Finset (ZMod p)).card:=by
        rw [Finset.card_univ,ZMod.card p]
        exact Finset.card_image_le.trans_lt (d0.symm ▸ Nat.lt_of_not_ge il)
      obtain ⟨r,_,hr⟩:=Finset.not_subset.mp (λ h ↦ hT.not_ge (Finset.card_le_card h))
      exact ⟨r,λ a ha h ↦ hr (Finset.mem_image.mpr ⟨a,ha,(eq_neg_of_add_eq_zero_left h).symm⟩)⟩
  let t:ZMod p:= (M:ZMod p)⁻¹ * (r - (b:ZMod p))
  refine ⟨t.val,λ a ha hd ↦ ?_⟩
  have hz:= (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  have d4:(M:ZMod p) * t + (b:ZMod p) = r:=by
    dsimp [t]
    rw [← mul_assoc,mul_inv_cancel₀ rj,one_mul,sub_add_cancel]
  rw [d4] at hz
  exact hr a ha hz
lemma admissible {k M b:ℕ} (h:Fin k → ℕ) (c6:Function.Injective h)
    (f4:∀ i,k.factorial∣ h i)
    (a1:∀ p,p.Prime → p∣ M → ∀ i,¬ p∣ b + h i) :
    ∀ p,p.Prime → ∃ x,∀ i,¬ p∣ M * x + b + h i:=by
  let H:=univ.image h
  have hc:H.card = k:=by simp [H,Finset.card_image_of_injective _ c6]
  have x4:=inc_admissible (M:=M) (b:=b) hc (by
    rintro a ha
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    exact f4 i) (by
    intro p hp v5 a ha
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    exact a1 p hp v5 i)
  intro p hp
  obtain ⟨x,hx⟩:=x4 p hp
  exact ⟨x,λ i ↦ hx _ (mem_image_of_mem h (mem_univ i))⟩
lemma cover {a d w:ℕ} (ha:1 < a) (hd:0 < d) (x4:d < a) (eh:a.Coprime d) :
    ∃ M b:ℕ,0 < M ∧
      (∀ x,M+a < x → ∀ y:ℕ,y.Prime → a*(M*x+b)≤ d*y →
        d*y≤ a*(M*x+b+w) → False) ∧
      (∀ p,p.Prime → p∣ M → ∀ t≤ w,¬ p∣ b+t):=by
  let S:= (range (a*w+1)).filter (λ u ↦ ¬ a∣ u)
  let q (u:ℕ):=Nat.nth Nat.Prime (a*w+a+1+u)
  have z3:=Nat.infinite_setOfPred_prime
  have i2 (u:ℕ):(q u).Prime:=Nat.nth_mem_of_infinite z3 _
  have cp (u:ℕ):a*w+a < q u:=
    (W7 _).trans_le ((Xb _ u).trans ((Nat.nth_strictMono z3).id_le _))
  have np:Function.Injective q:=fun i j he => Nat.add_left_cancel (Nat.nth_injective z3 he)
  have f7:Set.Pairwise (S:Set ℕ) (Function.onFun Nat.Coprime q):=fun i _ j _ e0 =>
    (QL (i2 i) (i2 j)).2 (λ h ↦ e0 (np h))
  let M:= ∏ u∈ S,q u
  let r (u:ℕ):= ((a:ZMod (q u))⁻¹ * -(u:ZMod (q u))).val
  let b:=Nat.chineseRemainderOfFinset r q S (λ u _ ↦ (i2 u).ne_zero) f7
  have hM:0 < M:=Zi λ u _ ↦ (i2 u).pos
  have hb (u:ℕ) (hu:u∈ S):q u∣ a*(b:ℕ)+u:=by
    haveI:Fact (q u).Prime:= ⟨i2 u⟩
    have hn:(a:ZMod (q u))≠0:=fun h =>
      Zx                       (by omega:0 < a) (by have:=cp u; omega)
        ((ZMod.natCast_eq_zero_iff a _).mp h)
    have hh:q u∣ a*r u+u:=by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      unfold r
      push_cast
      rw [ZMod.natCast_zmod_val,← mul_assoc,mul_inv_cancel₀ hn,one_mul,neg_add_cancel]
    exact Nat.modEq_zero_iff_dvd.mp ((((b.property u hu).mul_left a).add_right u).trans
      (Nat.modEq_zero_iff_dvd.mpr hh))
  refine ⟨M,b,hM,?_,?_⟩
  · intro x hx y hy hl hr
    have e5:x≤ y:=by
      have hh:x≤ M*x+(b:ℕ):=le_trans (by simpa using Zh x hM) (Xb _ _)
      exact Nat.le_of_mul_le_mul_left ((Xr x4.le hh).trans hl) hd
    let u:=d*y-a*(M*x+(b:ℕ))
    have he:d*y = a*(M*x+(b:ℕ))+u:= (QQ hl).symm
    have hu:u∈ S:=by
      refine Qa.mpr ⟨mem_range.mpr ?_,?_⟩
      · rw [Nat.mul_add a (M*x+(b:ℕ)) w] at hr
        omega
      intro hh
      have pc:=eh.dvd_of_dvd_mul_left (show a∣ d*y by rw [he];exact (dvd_mul_right _ _).add hh)
      rcases hy.eq_one_or_self_of_dvd _ pc with e|e <;> omega
    have ii:q u∣ M:=dvd_prod_of_mem q hu
    have no:q u∣ d*y:=by
      rw [he,Nat.mul_add,add_assoc]
      exact (XN (dvd_mul_of_dvd_left ii _) _).add (hb u hu)
    have e6:d < q u:=by have:=cp u; omega
    have hq:= ((i2 u).coprime_iff_not_dvd.mpr (Zx hd e6)).dvd_of_dvd_mul_left no
    have:=X0 hM ii
    rcases hy.eq_one_or_self_of_dvd _ hq with e|e
    · exact (i2 u).ne_one e
    · omega
  · intro p hp nw t ht po
    obtain ⟨u,hu,mw⟩:= ((Nat.prime_iff.mp hp).dvd_finsetProd_iff q).mp nw
    have he:= (Nat.prime_dvd_prime_iff_eq hp (i2 u)).mp mw
    subst p
    have d6:=XN po a
    rw [Nat.mul_add] at d6
    have hm:=Za (a*(b:ℕ)) ((Nat.modEq_zero_iff_dvd.mpr d6).trans
      (Nat.modEq_zero_iff_dvd.mpr (hb u hu)).symm)
    have hl:=mem_range.mp (Qa.mp hu).1
    have:=cp u
    have hh:=Zk a ht
    have eq:=hm.eq_of_lt_of_lt (by omega) (by omega)
    exact (Qa.mp hu).2 (eq ▸ dvd_mul_right _ _)
end Labos
end

noncomputable section
namespace Labos
open Finset MaynardH2
set_option maxHeartbeats 1300000 in
lemma emptyScaled {ξ:ℝ} (hξ:1 < ξ) (N:ℕ) :
    ∃ u v:ℕ,N < u ∧ u.Prime ∧ v.Prime ∧ u < v ∧
      ∀ y:ℕ,y.Prime → ξ*u≤ y → (y:ℝ)≤ξ*v → False:=by
  classical
  have hbv:HasBombieriVinogradov:=PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
  obtain ⟨k,L,hk,hL,c,_,hc,hI,n5⟩:=exists_maynard_wts (128*((3:ℝ)+1))
  let h (i:Fin k):=k.factorial*(i.val+1)
  have d2 (i):0 < h i:=ZC (ZU _) (XA _)
  have c6:Function.Injective h:=by
    intro i j he
    exact Fin.ext (Nat.succ.inj (Zq (ZU k) he))
  have f4 (i):k.factorial∣ h i:=dvd_mul_right _ _
  let B:=univ.sup h
  have hB (i):h i≤ B:=ZB (f:=h) (mem_univ i)
  have f9:∃    n:ℕ,N < n ∧ 2≤(univ.filter (λ i ↦ (n+h i).Prime)).card ∧
      ∀ y:ℕ,y.Prime → ξ*(n+1)≤ y → (y:ℝ)≤ξ*((n:ℝ)+B) → False:=by
    by_cases w3:Irrational ξ
    · have ha:=admissible (M:=1) (b:=0) h c6 f4 (by
        intro p hp v5
        exact (hp.not_dvd_one v5).elim)
      exact irrCluster hk hL c hc hI n5 hbv h c6 ha N hξ w3
    change ¬ (ξ ∉ Set.range ((↑):ℚ → ℝ)) at w3
    obtain ⟨q,rfl⟩:=not_not.mp w3
    let a:=q.num.natAbs
    let d:=q.den
    have eq:(q:ℝ) = (a:ℝ)/d:=ratRep q (by linarith)
    have hd:0 < d:=q.pos
    have j7:(0:ℝ) < d:=by positivity
    have x4:d < a:=by
      rw [eq,one_lt_div j7] at hξ
      exact_mod_cast hξ
    obtain ⟨M,b,hM,ki,hm⟩:=cover (w:=B) (by omega:1 < a) hd x4 q.reduced
    have ha:=admissible (M:=M) (b:=b) h c6 f4 (λ p hp v5 i ↦ hm p hp v5 _ (hB i))
    obtain ⟨x,hx,pw⟩:=maynard_affine_for_wt (r:=3) hk hL c hc hI n5 hbv h c6 hM ha (N+M+a)
    let n:=M*x+b
    have nx:x≤ n:=le_trans (by simpa using Zh x hM) (Xb _ _)
    refine ⟨n,by omega,le_trans (by decide:2≤3) pw,?_⟩
    intro y hy hl hu
    rw [eq,div_mul_eq_mul_div,div_le_iff₀ j7] at hl
    rw [eq,div_mul_eq_mul_div,le_div_iff₀ j7] at hu
    apply ki x (by omega) y hy
    · exact_mod_cast (show (a:ℝ)*n≤(d:ℝ)*y by linarith [Qc (α:=ℝ) a])
    · exact_mod_cast (show (d:ℝ)*y≤(a:ℝ)*(n+B:ℝ) by linarith)
  obtain ⟨n,hn,f5,he⟩:=f9
  obtain ⟨i,hi,j,hj,c1⟩:=one_lt_card.mp f5
  have f7    (i j:Fin k) (hi:(n+h i).Prime) (hj:(n+h j).Prime) (e6:h  i < h j) :
      ∃ u v:ℕ,N < u ∧ u.Prime ∧ v.Prime ∧ u < v ∧
        ∀ y:ℕ,y.Prime → ξ*u≤ y → (y:ℝ)≤ξ*v → False:=by
    refine ⟨n+h i,n+h j,by omega,hi,hj,by omega,?_⟩
    intro y hy hl hu
    apply he y hy
    · apply le_trans _ hl
      apply Ql _ (by linarith)
      push_cast
      exact add_le_add_right (by exact_mod_cast d2 i) _
    · apply le_trans hu
      apply Ql _ (by linarith)
      push_cast
      exact add_le_add_right (Q8.mpr (hB j)) _
  rcases lt_or_gt_of_ne (c6.ne c1) with e6 | e6
  · exact f7 i j (Qa.mp hi).2 (Qa.mp hj).2 e6
  · exact f7 j i (Qa.mp hj).2 (Qa.mp hi).2 e6
end Labos
end

noncomputable section
namespace Labos
open Finset
def P (i:ℕ):=Nat.nth Nat.Prime i
lemma primeP (i:ℕ):(P i).Prime:=Nat.prime_nth_prime i
lemma monoP:StrictMono P:=Nat.nth_strictMono Nat.infinite_setOfPred_prime
def F (k:ℝ) (i:ℕ):=Nat.count Nat.Prime ⌈k*P i⌉₊
lemma F_le {k:ℝ} {i j:ℕ}:F k i≤ j↔ k*P i≤(P j:ℝ):=
  (X4 Nat.infinite_setOfPred_prime).trans Nat.ceil_le
lemma lt_F {k:ℝ} {i j:ℕ}:j < F k i↔(P j:ℝ) < k*P i:=
  (X3 Nat.infinite_setOfPred_prime).trans Nat.lt_ceil
lemma crowded {k:ℝ} (hk:1 < k) (B C:ℕ):∃ i:ℕ,B≤ i ∧ i + C < F k i:=by
  by_contra! h
  have h5:0 < k:=by linarith
  let f:=fun i => 1/(P i:ℝ)
  let D:=B+C
  have d2 (i):(0:ℝ) < P i:=by exact_mod_cast (primeP i).pos
  have hp (i):0≤ f i:= (QH.mpr (d2 i)).le
  have m4 (i:ℕ):k*f (D+i)≤ f i:=by
    have H:=F_le.mp (h (B+i) (by omega))
    rw [show B+i+C = D+i by unfold D; omega] at H
    have d1:(P i:ℝ)≤ P (B+i):=Q8.mpr (monoP.monotone (by omega))
    unfold f
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (d2 _) (d2 _),one_mul]
    exact (Ql d1 h5.le).trans H
  have hs:Summable f:=by
    apply Xx (c:=k*(∑ i∈ range D,f i)/(k-1)) hp
    intro n
    have d3:=Qd (range_mono (Nat.le_add_left n D))
      (λ i _ _ ↦ hp i)
    rw [sum_range_add] at d3
    have e8:=Qf (s:=range n) (λ i _ ↦ m4 i)
    rw [← mul_sum] at e8
    rw [le_div_iff₀ (by linarith:0 < k-1)]
    linarith [Ql d3 h5.le]
  apply ZY
  let g (p:Nat.Primes):=Nat.count Nat.Prime p
  have hg:Function.Injective g:=fun p q e => Subtype.ext (Nat.count_injective p.prop q.prop e)
  apply (hs.comp_injective hg).congr
  intro p
  simp only [Function.comp_apply,f,P,g,Xz p.prop]
lemma crossing {k:ℝ} (hk:1 < k) {t:ℕ} (ht:F k (t+1)≤ F k t) :
    ∃ j,t < j ∧ F k j+t < F k t+j ∧ F k j+1 < F k (j+1):=by
  have h:∃ i,t+1≤ i ∧ F k t+i≤ F k i+t:=by
    obtain ⟨i,hi,hu⟩:=crowded hk (t+1) (F k t)
    exact ⟨i,hi,by omega⟩
  let i:=Nat.find h
  obtain ⟨hi,hg⟩:t+1≤ i ∧ F k t+i≤ F k i+t:=Nat.find_spec h
  have hj:t+1 < i:=by
    by_contra! e
    rw [show i = t+1 by omega] at hg
    omega
  have hh:=Nat.find_min h (show i-1 < i by omega)
  rw [show i = i-1+1 by omega] at hg
  exact ⟨i-1,by omega,by omega,by omega⟩
end Labos
end

noncomputable section
namespace Labos
open OMA.S_oeis_a164958
lemma avoidEndpoints {k:ℝ} (hk:1 < k) :
    ∃ B:ℕ,∀ u v:ℕ,B < u → u.Prime → v.Prime → k*u≠(v:ℝ):=by
  by_cases h:∃ a b:ℕ,a.Prime ∧ b.Prime ∧ k*a = (b:ℝ)
  · obtain ⟨a,b,ha,hb,e⟩:=h
    refine ⟨a,?_⟩
    intro u v hu hp hv eq
    have hh:u*b = a*v:=by
      exact_mod_cast (show (u:ℝ)*b = a*(v:ℝ) by rw [← e,← eq];ring)
    have hd:= ((QL hp ha).mpr hu.ne').dvd_of_dvd_mul_left
      (show u∣ a*v by rw [← hh];exact dvd_mul_right _ _)
    have e6:u < v:=by
      have h:=mul_lt_mul_of_pos_right hk (show 0 < (u:ℝ) by exact_mod_cast hp.pos)
      rw [one_mul,eq] at h
      exact_mod_cast h
    rcases hv.eq_one_or_self_of_dvd _ hd with h|h
    · exact hp.ne_one h
    · exact e6.ne h
  · exact ⟨0,λ u v _ hu hv e ↦ h ⟨u,v,hu,hv,e⟩⟩
lemma rise {k:ℝ} (hk:0 < k) (x:ℕ) :
    labosCount k (x+1)≤ labosCount k x+1:=by
  have h:Nat.primeCounting (x+1)≤ Nat.primeCounting x+1:=by
    change Nat.count Nat.Prime (x+1+1)≤ Nat.count Nat.Prime (x+1)+1
    rw [Nat.count_succ Nat.Prime (x+1)]
    split <;> omega
  have hh:Nat.primeCounting ⌊(x:ℝ)/k⌋₊≤ Nat.primeCounting ⌊((x+1:ℕ):ℝ)/k⌋₊:=
    Nat.count_monotone Nat.Prime (Nat.succ_le_succ (QD
      (Zm (Q8.mpr (Nat.le_succ x)) hk.le)))
  unfold labosCount
  omega
lemma earlier {k:ℝ} (hk:0 < k) {p y:ℕ} (h:y < p)
    (hc:labosCount k p≤ labosCount k y):¬ IsLabosPrime k p:=by
  rintro ⟨s,hs,e,hu⟩
  have hh (i:ℕ) (hi:i < p):labosCount k i < s:=by
    induction i with
    | zero => simp [labosCount];omega
    | succ i ih =>
      have:=rise hk i
      have:=hu (i+1) hi
      specialize ih (by omega)
      omega
  have:=hh y h
  omega
lemma before {k:ℝ} (hk:0 < k) (t:ℕ) :
    ∃ y:ℕ,(y:ℝ) < k*P t ∧ F k t - t≤ labosCount k y:=by
  have hp:= (primeP t).pos
  have d2:0 < k*P t:=by positivity
  let y:= ⌈k*P t⌉₊ - 1
  have hy:y+1 = ⌈k*P t⌉₊:=Wm (Nat.ceil_pos.mpr d2)
  have hl:(y:ℝ) < k*P t:=Nat.lt_ceil.mp (by omega)
  have hf:Nat.primeCounting y = F k t:=by
    change Nat.count Nat.Prime (y+1) = _
    rw [hy];rfl
  have hh:Nat.primeCounting ⌊(y:ℝ)/k⌋₊≤ t:=by
    apply (X4 Nat.infinite_setOfPred_prime).mpr
    exact (Z8 (by positivity:0≤(y:ℝ)/k)).mpr ((div_lt_iff₀' hk).mpr hl)
  refine ⟨y,hl,?_⟩
  unfold labosCount
  omega
lemma solve (k:ℝ) (hk:1 < k) :
    ∃ p:ℕ,p.Prime ∧ ¬ IsLabosPrime k p ∧ HasIntervalProperty k p:=by
  have h5:0 < k:=by linarith
  obtain ⟨B,hB⟩:=avoidEndpoints hk
  obtain ⟨u,v,hu,ik,ns,ms,he⟩:=emptyScaled hk (B+3)
  let t:=Nat.count Nat.Prime u
  have ht:P t = u:=Xz ik
  have hv:P (t+1)≤ v:=by
    have h:t < Nat.count Nat.Prime v:=Nat.count_strict_mono ik ms
    exact (monoP.monotone h).trans_eq (Xz ns)
  have ph:F k (t+1)≤ F k t:=by
    by_contra! h
    apply he _ (primeP (F k t))
    · rw [← ht]
      exact F_le.mp Qz
    · exact (lt_F.mp h).le.trans (Ql (Q8.mpr hv) h5.le)
  obtain ⟨j,hj,d3,e8⟩:=crossing hk ph
  have td:u < P j:=ht ▸ monoP hj
  let q:=P (F k j)
  let p:=P (F k j+1)
  have hq:k*P j < (q:ℝ):=
    (F_le.mp Qz).lt_of_ne (hB _ _ (by omega:B < P j) (primeP j) (primeP _))
  have i2:q < p:=monoP (W7 _)
  have hp:k*P j < (p:ℝ):=hq.trans (ZE.mpr i2)
  refine ⟨p,primeP _,?_,j,show 3≤ P j by omega,(lt_div_iff₀' h5).mpr hp,
    (div_lt_iff₀' h5).mpr (lt_F.mp e8),q,primeP _,hq,i2⟩
  obtain ⟨y,hy,mg⟩:=before h5 t
  have hyp:y < p:=ZE.mp (hy.trans ((mul_lt_mul_of_pos_left
    (ZE.mpr (monoP hj)) h5).trans hp))
  apply earlier h5 hyp
  have hc:Nat.primeCounting p = F k j+2:=by
    change Nat.count Nat.Prime (P (F k j+1)+1) = _
    rw [Nat.count_succ,Qv (primeP _),P,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have cu:j < Nat.primeCounting ⌊(p:ℝ)/k⌋₊:=
    (X3                      Nat.infinite_setOfPred_prime).mpr
      (Zu (ZR ((lt_div_iff₀' h5).mpr hp).le))
  apply le_trans _ mg
  unfold labosCount
  omega
end Labos
end

theorem OMA.solution : type_of% @OMA.S_oeis_a164958.main := by
  exact Labos.solve
