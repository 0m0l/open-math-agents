import OMAReductions.R_oeis_a217564_R1

-- Proof of oeis-a217564.R1.H1 (closes oeis-a217564.R1)
-- Adapted from the published direct proof in proofs/oeis-a217564.lean (lefttosolve2/open-math-agents main),
-- projecting the first conjunct `A217564.unbounded`.

/-!
The proof for Erdős 968 on decreasing triples supplies Bombieri–Vinogradov via
Erdős 5 (Hildebrand–Maier) and OpenAI's OAI.NumberTheory.PrimeGaps
(commit 3344da59991ed94f9ba711217b29c1d760badfa6), the bounded-range estimate
from Erdős 427 (Shiu), and mucoucah's discrete Maynard–Tao sieve from Erdős 6.
These arguments are used under Apache 2.0.
The A217564 reduction uses prime offsets in `(u, 2u + 1]` and a modulus
that makes the doubled interval prime-free.
-/

alias Qa:=Real.rpow_le_rpow_of_exponent_le
alias Qb:=Finset.mem_filter
alias Qc:=mul_nonneg
alias Qd:=Finset.sum_le_sum_of_subset_of_nonneg
alias Qe:=Nat.cast_nonneg
alias Qf:=Finset.sum_le_sum
alias Qg:=abs_nonneg
alias Qh:=abs_of_nonneg
alias Qi:=sq_nonneg
alias Qj:=Fin.sum_univ_eq_sum_range
alias Qk:=if_neg
alias Ql:=Real.rpow_nonneg
alias Qm:=zero_le_one
alias Qn:=norm_add_le
alias Qo:=abs_of_pos
alias Qp:=one_le_mul_of_one_le_of_one_le
alias Qq:=Real.rpow_add
alias Qr:=Real.rpow_pos_of_pos
alias Qs:=Real.sqrt_nonneg
alias Qt:=Nat.mem_divisors
alias Qu:=if_pos
alias Qv:=div_nonneg
alias Qw:=Real.log_le_log
alias Qx:=Complex.continuous_re
alias Qy:=pow_nonneg
alias Qz:=Complex.norm_cpow_eq_rpow_re_of_pos
alias Q0:=mul_le_of_le_one_right
alias Q1:=Nat.totient_pos
alias Q2:=le_rfl
alias Q3:=Nat.lt_floor_add_one
alias Q4:=Nat.floor_le
alias Q5:=Real.rpow_neg
alias Q6:=norm_sum_le
alias Q7:=Real.one_le_rpow
alias Q8:=Function.update_of_ne
alias Q9:=norm_sub_le
alias QA:=sub_nonneg
alias QB:=Complex.re_le_norm
alias QC:=Real.rpow_le_rpow
alias QD:=Finset.mul_prod_erase
alias QE:=Real.sq_sqrt
alias QF:=Finset.prod_nonneg
alias QG:=Finset.filter_subset
alias QH:=Convex.norm_image_sub_le_of_norm_deriv_le
alias QI:=Finset.mem_sigma
alias QJ:=Nat.floor_mono
alias QK:=Nat.cast_ne_zero
alias QL:=Complex.abs_im_le_norm
alias QM:=Real.rpow_le_rpow_of_nonpos
alias QN:=NNReal.coe_le_coe
alias QO:=one_div_pos
alias QP:=inv_nonneg
alias QQ:=ArithmeticFunction.abs_moebius_le_one
alias QR:=Real.mul_rpow
alias QS:=Finset.sum_comm
alias QT:=Finset.prod_filter
alias QU:=tendsto_const_nhds
alias QV:=abs_le
alias QW:=Finset.prod_eq_zero
alias QX:=norm_pos_iff
alias QY:=Finset.abs_sum_le_sum_abs
alias QZ:=div_le_one
alias Za:=Nat.cast_le
alias Zb:=Finset.eq_of_subset_of_card_le
alias Zc:=Nat.mul_le_mul_left
alias Zd:=Finset.sum_image
alias Ze:=add_nonneg
alias Zf:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
alias Zg:=Real.rpow_def_of_pos
alias Zh:=lt_mem_nhds
alias Zi:=ArithmeticFunction.pmul_apply
alias Zj:=one_div_le_one_div_of_le
alias Zk:=Nat.card_eq_fintype_card
alias Zl:=harmonic_le_one_add_log
alias Zm:=Finset.mem_of_mem_erase
alias Zn:=Finset.image_subset_iff
alias Zo:=Nat.pos_of_dvd_of_pos
alias Zp:=Finset.sum_range_succ
alias Zq:=Finset.prod_pos
alias Zr:=DirichletCharacter.sum_char_inv_mul_char_eq
alias Zs:=norm_sub_rev
alias Zt:=harmonic_pos
alias Zu:=Nat.Coprime.prod_right
alias Zv:=Fintype.sum_prod_type'
alias Zw:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
alias Zx:=mul_le_of_le_one_left
alias Zy:=Finset.mem_of_mem_filter
alias Zz:=Function.update_self
alias Z0:=Finset.sum_erase_add
alias Z1:=Units.val_injective
alias Z2:=Nat.ceil_lt_add_one
alias Z3:=Nat.dvd_prime
alias Z4:=div_mul_eq_mul_div
alias Z5:=abs_sub_le
alias Z6:=Finset.card_filter_le
alias Z7:=Complex.norm_le_abs_re_add_abs_im
alias Z8:=closure_ball
alias Z9:=Real.sqrt_le_left
alias ZA:=Nat.zero_lt_of_lt
alias ZB:=Nat.floor_eq_zero
alias ZC:=Nat.add_sub_of_le
alias ZD:=DirichletCharacter.conductor_one
alias ZE:=Classical.not_forall
alias ZF:=ArithmeticFunction.zeta_apply_ne
alias ZG:=Finset.sum_singleton
alias ZH:=PiLp.inner_apply
alias ZI:=Finset.sum_sigma
alias ZJ:=Complex.cpow_one
alias ZK:=Complex.cpow_add
alias ZL:=sub_ne_zero
alias ZM:=Nat.Prime.not_coprime_iff_dvd
alias ZN:=summable_geometric_of_lt_one
alias ZO:=Nat.le_floor_iff
alias ZP:=Nat.le_ceil
alias ZQ:=Finset.card_pos
alias ZR:=inv_pos
alias ZS:=Finset.sum_insert
alias ZT:=Finset.singleton_subset_iff
alias ZU:=summable_of_ne_finset_zero
alias ZV:=Real.log_le_sub_one_of_pos
alias ZW:=Nat.eq_of_mul_eq_mul_left
alias ZX:=Finset.prod_one_add
alias ZY:=Finset.prod_map
alias ZZ:=Finset.inter_subset_right
alias Xa:=tsum_mul_left
alias Xb:=sq_pos_of_pos
alias Xc:=Real.sqrt_mul
alias Xd:=Finset.le_sup
alias Xe:=Finset.inter_subset_left
alias Xf:=decide_eq_false_iff_not
alias Xg:=LSeries.term_of_ne_zero
alias Xh:=sub_div
alias Xi:=norm_tsum_le_tsum_norm
alias Xj:=le_mul_of_one_le_right
alias Xk:=Real.summable_nat_rpow
alias Xl:=Nat.mul_comm
alias Xm:=Nat.le_floor
alias Xn:=Nat.floor_lt
alias Xo:=Nat.cast_sum
alias Xq:=Nat.cast_pow
alias Xr:=Finset.mem_union_right
alias Xs:=Finset.card_le_one
alias Xt:=Real.rpow_mul
alias Xu:=Real.pi_pos
alias Xv:=Real.exp_le_exp
alias Xw:=Finset.mem_union_left
alias Xx:=tsum_eq_sum
alias Xy:=pow_le_pow_of_le_one
alias Xz:=Nat.zero_le
alias X0:=Nat.pow_le_pow_right
alias X1:=Nat.mul_le_mul_right
alias X2:=Nat.div_pos
alias X3:=Fintype.card_pos_iff
alias X4:=Finset.single_le_sum
alias X5:=Finset.powerset_univ
alias X6:=Finset.map_injective
alias X7:=Filter.Eventually.of_forall
alias X8:=Complex.cpow_neg_one
alias X9:=Real.norm_of_nonneg
alias XA:=Real.add_one_le_exp
alias XB:=Nat.pow_le_pow_left
alias XC:=Nat.mul_div_cancel'
alias XD:=Nat.div_le_div_left
alias XE:=Nat.ModEq.add_right_cancel'
alias XF:=MulChar.star_apply'
alias XG:=MulChar.map_nonunit
alias XH:=Finset.subset_empty
alias XI:=Finset.prod_subtype
alias XJ:=Finset.erase_insert
alias XK:=Finset.card_eq_zero
alias XL:=one_div_mul_eq_div
alias XM:=div_lt_one
alias XN:=abs_of_neg
alias XO:=Real.rpow_zero
alias XP:=Nat.log_mono_right
alias XQ:=Nat.coprime_primes
alias XR:=Nat.add_sub_cancel
alias XS:=Nat.ModEq.add_left_cancel'
alias XT:=Finset.sum_subtype
alias XU:=Finset.prod_eq_one
alias XV:=Finset.one_le_prod
alias XW:=div_div
alias XX:=dif_pos
alias XY:=ZMod.inv_coe_unit
alias XZ:=Real.rpow_neg_one
alias Wa:=Nat.succ_le_of_lt
alias Wb:=Nat.dvd_prime_pow
alias Wc:=NNReal.coe_nonneg
alias Wd:=Function.comp_def
alias We:=Fintype.sum_sigma
alias Wf:=Finset.sum_sigma'
alias Wg:=continuous_const
alias Wh:=Finset.sum_union
alias Wi:=Finset.sum_nbij'
alias Wj:=Finset.prod_comm
alias Wk:=Complex.mul_conj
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

abbrev DirChar (q : ℕ) := DirichletCharacter ℂ q



namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divMult (k n:ℕ):ℕ:= (arithZeta^k) n
lemma divMult_succ (k n:ℕ) :
   divMult (k+1) n = ∑ d ∈ n.divisors, divMult k d:= by
 simp only [divMult, pow_succ, ArithmeticFunction.mul_zeta_apply]
lemma recip_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= λ x ↦ (x.2, x.1/x.2)
 have p7:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= QI.mp hx
   obtain ⟨g8,g7⟩:= memIccF.mp hq
   obtain ⟨e5,m8⟩:= Qt.mp hd
   have k8:0 < d:= Zo e5 g8
   have m5:d ≤ q:= le_of_dvdN g8 e5
   have m6:0 < q/d:= X2 m5 k8
   exact mem_productF.mpr ⟨memIccF.mpr ⟨k8, m5.trans g7⟩,
     memIccF.mpr ⟨m6, (div_le_selfN q d).trans g7⟩⟩
 have p8:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= QI.mp hx
   obtain ⟨v3,n2⟩:= QI.mp hy
   have dj:d = d':= congrArg Prod.fst he
   have c3:q/d = q'/d':= congrArg Prod.snd he
   have e5:d ∣ q:= (Qt.mp hd).1
   have z0:d' ∣ q':= (Qt.mp n2).1
   have nl:q = q':= by rw [← div_mul_cancelN e5, ← div_mul_cancelN z0, c3, dj]
   subst d'
   subst q'
   rfl
 have b2:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) =
     ∑ x ∈ s, f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [ZI]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have e5:= (Qt.mp hd).1
   dsimp only [e]
   rw [XW, ← cast_mul, XC e5]
 rw [b2]
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [Zd p8]
   _ ≤ ∑ x ∈ t, f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     Qd                             (Zn.mpr                      p7)
       (λ x _ _ ↦ Qv (Qv (hf _) (Qe _)) (Qe _))
   _ = _:= by
     simp only [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum,
       harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     rw [QS]
lemma sum_divMult_recip_le (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have ef:1 ≤ Q:= one_le_iff_ne_zeroN.mpr hQ
     simp [divMult, ArithmeticFunction.one_apply, ite_div, ef]
 | succ k ih =>
   have h:= recip_div_sum_le (λ n ↦ (divMult k n:ℝ))
     (λ n ↦ Qe _) Q
   simp only [divMult_succ, Xo] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg λ _ _ ↦ QP.mpr (Qe _))
def residueSlice (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (λ n ↦ n % q = c), f n
def residuePrefix (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 residueSlice f 0 Y q c
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def endptError (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup λ c ↦ if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (Qg _) else 0
lemma endptClassError_le (X:ℕ) {q c:ℕ} (hc:c < q) (a2:Nat.Coprime c q) :
   |residuePrefix mangoldt X q c-(X:ℝ)/q.totient| ≤
     (endptError X q:ℝ):= by
 have h:= Xd (f:= λ c ↦ if Nat.Coprime c q then
   NNReal.mk (|residuePrefix mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (Qg _) else 0) (mem_rangeF.mpr hc)
 have hr:= QN.mpr h
 simpa only [Qu a2, NNReal.coe_mk, floor_natCast, endptError] using hr
def BombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (endptError x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma harm_le_twice_log {Q X:ℕ} (m1:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have n6:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact Qd (Finset.range_mono m1) (by intros; positivity)
 have hh:= Zl X
 linarith
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def primeCharPrefix (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, χ (n:ZMod q)*(mangoldt n:ℂ)
def primeCharError (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 primeCharPrefix x χ-if χ=1 then (x:ℂ) else 0
lemma char_prefix_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharPrefix x χ=
     (q.totient:ℂ)*(residuePrefix mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr a2
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold primeCharPrefix
 simp_rw [mul_sum,←mul_assoc]
 rw [QS]
 simp_rw [←sum_mul,Zr ℂ hu,he]
 simp only [residuePrefix,residueSlice,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma char_error_orthogonality (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ=
     (q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr a2
 have fb:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,XY]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (Q1.mpr hq)
 simp only [primeCharError,mul_sub,sum_sub_distrib]
 rw [char_prefix_orthogonality x hq hc a2]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply fb,one_mul]
 push_cast
 field_simp
lemma endptClassError_le_char_sum (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (a2:Nat.Coprime c q) :
   |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ):= by
 have j8:(0:ℝ)<q.totient:= by exact_mod_cast Q1.mpr hq
 apply (le_div_iff₀ j8).mpr
 have hh:= char_error_orthogonality x hq hc a2
 calc
   _ = ‖(q.totient:ℂ)*((residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DirChar q, χ (c:ZMod q)⁻¹*primeCharError x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:DirChar q, ‖χ (c:ZMod q)⁻¹*primeCharError x χ‖:= Q6 _ _
   _ ≤ _:= by
     apply Qf
     intro χ _
     rw [norm_mul]
     exact Zx (norm_nonneg _) (χ.norm_le_one _)
def charMeanError (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:DirChar q, ‖primeCharError x χ‖)/(q.totient:ℝ)
lemma charMeanError_nonneg (x:ℝ) (q:ℕ):0≤charMeanError x q:= by
 unfold charMeanError
 positivity
lemma endptError_le_charMeanError (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤charMeanError x q:= by
 change (endptError x q:ℝ)≤(⟨charMeanError x q,charMeanError_nonneg x q⟩:NNReal)
 apply QN.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · exact QN.mp (endptClassError_le_char_sum x hq (mem_rangeF.mp hc) a2)
 · exact bot_le
lemma mangoldt_noncoprime_sum_le (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q ∧ mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (λ n ↦ ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases a2:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [a2,hn]
 rw [he]
 have a8:S⊆(q^(Nat.log   2 X)).divisors:= by
   intro n hn
   obtain ⟨co,ny,nx⟩:= Qb.mp hn
   obtain ⟨p,k,hp,_hk,y5⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp nx
   have a5:p.Prime:= Nat.prime_iff.mpr hp
   have pb:p∣q:= by
     by_contra hd
     have hc:= (a5.coprime_iff_not_dvd).mpr hd
     exact ny (y5 ▸ hc.pow_left k)
   have oi:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= XB a5.two_le k
       _ = n:= y5
       _ ≤ X:= (memIocF.mp co).2
   apply Qt.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←y5]
   exact (pow_dvd_pow_of_dvd pb k).trans (pow_dvd_pow q oi)
 calc
   _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     Qd a8 (λ _ _ _ ↦ vonMangoldt_nonneg)
   _ = realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _ = _:= by rw [Xq,log_powR]
lemma primChar_eq_one_iff {q:ℕ} (hq:0<q) (χ:DirChar q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma primeCharPrefix_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have fh (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have a9 (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (λ h ↦ hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [primeCharPrefix,sub_mul,sum_sub_distrib]
   _ ≤ ∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= Q6 _ _
   _ ≤ ∑ n∈(IocF 0 ⌊x⌋₊).filter (λ n ↦ ¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply Qf
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,fh n hn]
     · simp only [Qu hn,a9 n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         Qh vonMangoldt_nonneg]
       exact Zx vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _ ≤ _:= mangoldt_noncoprime_sum_le _ hq
lemma primeCharError_prim_difference (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ-primeCharError x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:primeCharError x χ-primeCharError x χ.primitiveCharacter=
     primeCharPrefix x χ-primeCharPrefix x χ.primitiveCharacter:= by
   simp only [primeCharError,primChar_eq_one_iff hq χ]
   ring
 rw [he]
 exact primeCharPrefix_prim_difference x hq χ
lemma primeCharError_le_prim (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖primeCharError x χ‖≤‖primeCharError x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= Qn (primeCharError x χ.primitiveCharacter)
   (primeCharError x χ-primeCharError x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (primeCharError_prim_difference x hq χ) _)
lemma charMeanError_le_prim_average (x:ℝ) {q:ℕ} (hq:0<q) :
   charMeanError x q≤
     (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have j8:(0:ℝ)<q.totient:= by exact_mod_cast Q1.mpr hq
 have c1:Fintype.card (DirChar q)=q.totient:= by
   simpa only [Zk] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold charMeanError
 calc
   _ ≤ (∑ χ:DirChar q,(‖primeCharError x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (Qf (λ χ _ ↦ primeCharError_le_prim x hq χ)) j8.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,c1,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ j8.ne'
def primErrorMass (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive,
   ‖primeCharError x χ‖
lemma primErrorMass_nonneg (x:ℝ) (d:ℕ):0≤primErrorMass x d:= by
 unfold primErrorMass
 positivity
lemma induced_prim_sum_le (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:DirChar q,‖primeCharError x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,primErrorMass x d:= by
 classical
 let i:DirChar q → Sigma (DirChar) :=
   λ χ ↦ ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DirChar) → DirChar q :=
   λ p ↦ if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have j1 (χ:DirChar q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [XX χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [j1] using congrArg lift h
 let S:= q.divisors.sigma (λ d ↦
   (univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive)
 have a8:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact QI.mpr ⟨Qt.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     Qb.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖primeCharError x p.2‖:= by rw [Zd (λ _ _ _ _ h ↦ hi h)]
   _ ≤ ∑ p∈S,‖primeCharError x p.2‖ :=
     Qd a8 (λ _ _ _ ↦ norm_nonneg _)
   _ = _:= by rw [ZI]; rfl
lemma endptError_le_prim_conds (x:ℝ) {q:ℕ} (hq:0<q) :
   (endptError x q:ℝ)≤(∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (endptError_le_charMeanError x hq).trans
 apply (charMeanError_le_prim_average x hq).trans
 exact add_le_add_left (divRight_le (induced_prim_sum_le x hq) (Qe _)) _
lemma nat_le_card_divs_mul_phi (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply Qf
     intro d hd
     exact le_of_dvdN (Q1.mpr (pos_of_ne_zeroN (Qt.mp hd).2))
       (Nat.totient_dvd_of_dvd (Qt.mp hd).1)
   _ = _:= by simp
lemma divMult_two (q:ℕ):divMult 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,divMult_succ]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [divMult,ZF
       (Zo (Qt.mp hd).1 (pos_of_ne_zeroN (Qt.mp hd).2)).ne']
   _ = _:= by simp
lemma sum_phi_recip_le (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (Qf (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (sum_divMult_recip_le 2 Q)
 intro q hq
 have m8:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast Q1.mpr (memIccF.mp hq).1
 rw [divMult_two,div_le_div_iff₀ hp m8,one_mul]
 exact_mod_cast nat_le_card_divs_mul_phi q
lemma recip_phi_div_sum_le (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma λ q ↦ q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= λ x ↦ (x.2, x.1/x.2)
 have p7:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= QI.mp hx
   obtain ⟨g8,g7⟩:= memIccF.mp hq
   obtain ⟨e5,m8⟩:= Qt.mp hd
   have k8:0 < d:= Zo e5 g8
   have m5:d ≤ q:= le_of_dvdN g8 e5
   have m6:0 < q/d:= X2 m5 k8
   exact mem_productF.mpr ⟨memIccF.mpr ⟨k8, m5.trans g7⟩,
     memIccF.mpr ⟨m6, (div_le_selfN q d).trans g7⟩⟩
 have p8:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= QI.mp hx
   obtain ⟨v3,n2⟩:= QI.mp hy
   have dj:d = d':= congrArg Prod.fst he
   have c3:q/d = q'/d':= congrArg Prod.snd he
   have e5:d ∣ q:= (Qt.mp hd).1
   have z0:d' ∣ q':= (Qt.mp n2).1
   have nl:q = q':= by rw [← div_mul_cancelN e5, ← div_mul_cancelN z0, c3, dj]
   subst d'
   subst q'
   rfl
 have b2:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     ∑ x ∈ s, f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [ZI]
   apply Qf
   intro q hq
   rw [sum_div]
   apply Qf
   intro d hd
   have e5:= (Qt.mp hd).1
   have m8:0<q:= (memIccF.mp hq).1
   have k8:0<d:= Zo e5 m8
   have ok:0<q/d:= X2 (le_of_dvdN m8 e5) k8
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [XC e5] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [XW]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast Q1.mpr k8) (by exact_mod_cast Q1.mpr ok)) ht
 apply b2.trans
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [Zd p8]
   _ ≤ ∑ x ∈ t, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     Qd                             (Zn.mpr                      p7)
       (λ x _ _ ↦ Qv (Qv (hf _) (Qe _)) (Qe _))
   _ = (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [QS]
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q)
     (sum_nonneg (λ _ _ ↦ Qv (hf _) (Qe _)))
lemma endptErrors_le_prim_wted_sum (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ))≤
     (∑ d∈IccF 1 Q,primErrorMass x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _ ≤ ∑ q∈IccF 1 Q,((∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     Qf (λ q hq ↦ endptError_le_prim_conds x (memIccF.mp hq).1)
   _ = (∑ q∈IccF 1 Q,(∑ d∈q.divisors,primErrorMass x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _ ≤ _:= by
     apply add_le_add (recip_phi_div_sum_le _ (primErrorMass_nonneg x) Q)
     calc
       _ ≤ ∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply Qf
         intro q hq
         exact mulLeft_le (Qw
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (Qe _)
       _ = _:= by simp [mul_assoc]
def arithCutoff (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨λ n ↦ if n≤T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   arithCutoff T f n=if n≤T then f n else 0:= rfl
lemma vaughan_identity (U V:ℕ) :
   mangoldt =
     arithCutoff U mangoldt+
     arithCutoff V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     arithCutoff V (moebius:ArithmeticFunction ℝ)*
       arithCutoff U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-arithCutoff V moebius)*
       (mangoldt-arithCutoff U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have od:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (arithCutoff U mangoldt-mangoldt)*od
def vaughanSecondCoeff (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-arithCutoff U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma vaughanSecondCoeff_eq (U n:ℕ) :
   vaughanSecondCoeff U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [vaughanSecondCoeff,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma vaughanSecondCoeff_nonneg (U n:ℕ) :
   0≤vaughanSecondCoeff U n:= by
 rw [vaughanSecondCoeff_eq]
 exact sum_nonneg (λ _ _ ↦ by split_ifs <;> positivity)
lemma vaughanSecondCoeff_le_log (U n:ℕ) :
   vaughanSecondCoeff U n≤realLog n:= by
 rw [vaughanSecondCoeff_eq,←ArithmeticFunction.vonMangoldt_sum]
 apply Qf
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma vaughanSecondCoeff_zero_of_le {U n:ℕ} (hn:n≤U) :
   vaughanSecondCoeff U n=0:= by
 rw [vaughanSecondCoeff_eq]
 apply sum_eq_zero
 intro d hd
 have m5:= le_of_dvdN (pos_of_ne_zeroN (Qt.mp hd).2)
   (Qt.mp hd).1
 exact Qk (by omega)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma symmetric_kernel_quad_le {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply Qf
   intro i hi
   apply Qf
   intro j hj
   have h:= Qc (Qi (a i-a j)) (hw i hi j hj)
   nlinarith
 have fc:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [QS]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _ ≤ _:= hh
   _ = _:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [fc]
     simp only [mul_sum]
     ring
lemma norm_sum_smul_sq_le_gram {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [QS]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re = _
     congr 1
     ring
   _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply Qf
     intro i _
     apply Qf
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       QB (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _ ≤ _:= symmetric_kernel_quad_le s (λ i ↦ ‖c i‖)
     (λ i j ↦ ‖inner ℂ (v i) (v j)‖) (λ _ _ _ _ ↦ norm_nonneg _)
     (λ i _ j _ ↦ by rw [←inner_conj_symm,Complex.norm_conj])
lemma gram_large_sieve {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (fi:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= λ i ↦ inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (λ _ _ ↦ Qi _)
 have hy:‖y‖^2≤B*A:= by
   apply (norm_sum_smul_sq_le_gram s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= Qf
       (λ i hi ↦ mulLeft_le (fi i hi) (Qi _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have e9:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Wk (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [e9,norm_real,norm_eq_absR,Qh hA] at hn
 have cp:A^2≤‖x‖^2*‖y‖^2:= by nlinarith [norm_nonneg x,norm_nonneg y]
 have b1:= mulLeft_le hy (Qi ‖x‖)
 change A≤B*‖x‖^2
 by_cases jd:A=0
 · rw [jd]
   exact Qc hB (Qi _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm jd))
   calc
     A*A = A^2:= by ring
     _ ≤ _:= cp.trans b1
     _ = (B*‖x‖^2)*A:= by ring
def bvExp (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:= by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:= by simp [bvExp,Complex.norm_exp]
lemma bvExp_add (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:= by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma conj_bvExp (x:ℝ):conj (bvExp x)=bvExp (-x):= by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma bvExp_nat_mul (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:= by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma bvExp_sub_one_lower {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,Qo Xu]
   nlinarith [Xu]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,Qo Xu] at h
 have ns:Real.pi≠0:= ne_of_gt Xu
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have w4:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [w4,norm_eq_absR,abs_mul,Qo (by norm_num:(0:ℝ)<2)]
 linarith
lemma exponential_sum_bound (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (c6:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr c6
 have b5:= bvExp_sub_one_lower hx
 have hn:0<‖bvExp x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) b5
 have he:= geom_sum_mul (bvExp x) N
 have a3:= congrArg norm he
 rw [norm_mul] at a3
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= Q9 _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have mv:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le b5 (norm_nonneg _)).trans (a3.trans_le hu)
 simp_rw [bvExp_nat_mul]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma recip_sum_le_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i ∧ t i≤D)
   (b0:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= λ i ↦ ⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨Xm (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have e0:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra e3
   have h:= b0 i hi j hj e3
   have os:= Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have tl:= Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have or:= Q3 (t i)
   have tj:= Q3 (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at os or
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _ ≤ ∑ i∈s,1/(r i:ℝ):= by
     apply Qf
     intro i hi
     apply Zj
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact Q4 (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _ = ∑ k∈s.image r,1/(k:ℝ):= (Zd (f:= λ k:ℕ ↦ (1:ℝ)/k) e0).symm
   _ ≤ ∑ k∈IccF 1 D,1/(k:ℝ) :=
     Qd                             (Zn.mpr                      hr)
       (λ _ _ _ ↦ by positivity)
   _ = _:= by simp [harmonic_eq_sum_Icc]
lemma recip_sum_le_scaled_harm {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (b0:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have m2:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= recip_sum_le_harm s (λ i ↦ (D:ℝ)*t i) D
   (λ   i hi ↦  ⟨by have h:= mulLeft_le (ht i hi).1 m2.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (λ   i hi j hj e3 ↦  by
     rw [←mul_sub,abs_mul,Qo m2]
     have h:= (div_le_iff₀ m2).mp (b0 i hi j hj e3)
     nlinarith)
 have hm:= mulLeft_le hh m2.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:= by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma bvExp_sub_int (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:= by
 rw [sub_eq_add_neg,bvExp_add]
 have h:bvExp (-(m:ℝ))=1:= by simpa using bvExp_int (-m)
 rw [h,mul_one]
def bvCentered (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma abs_bvCentered_le (x:ℝ):|bvCentered x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [bvCentered]
 exact QV.mpr ⟨by linarith,by linarith⟩
lemma bvExp_centered (x:ℝ):bvExp (bvCentered x)=bvExp x:= bvExp_sub_int _ _
lemma exponential_sum_centered (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*bvCentered x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [bvExp_nat_mul,bvExp_centered]
lemma centered_difference_separated {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (b0:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (e3:i≠j) :
   1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)|:= by
 have h:= b0 i hi j hj e3 (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [bvCentered]
 convert h using 2
 push_cast
 ring
lemma exponential_kernel_row_bound {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (b0:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= λ j ↦ bvCentered (θ j-θ i)
 have m2:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨ao,ol⟩
   exact b0 j ol i hi ao ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj om
   have h:= hr j hj
   rw [om,abs_zero] at h
   exact (not_le_of_gt (QO.mpr m2)) h
 have i9:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk w3
   exact centered_difference_separated s θ b0 (θ i)
     (Zm hj) (Zm hk) w3
 have f9:∀ b:Bool,
     (∑ j∈t.filter (λ j ↦ decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply recip_sum_le_scaled_harm _ _ hD
   · intro j hj
     exact ⟨hr j ((Qb.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
   · intro j hj k hk w3
     have h:= i9 j ((Qb.mp hj).1) k ((Qb.mp hk).1) w3
     have cz:= (Qb.mp hj).2
     have cy:= (Qb.mp hk).2
     cases b <;> simp only [Xf,decide_eq_true_eq,not_le] at cz cy
     · simpa only [XN cz,XN cy,neg_sub_neg,abs_sub_comm] using h
     · simpa only [Qh cz,Qh cy] using h
 have rx:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= f9 true
   have hm:= f9 false
   simp only [decide_eq_true_eq,Xf] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (λ j ↦ 0≤r j) (λ j ↦ 1/|r j|)
   linarith
 have ry:(∑   j∈t,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _ ≤ ∑ j∈t,1/(2*|r j|):= by
       apply Qf
       intro j hj
       rw [←exponential_sum_centered]
       exact exponential_sum_bound N (abs_bvCentered_le _) (hn j hj)
     _ = (∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _ ≤ _:= by linarith
 rw [←Z0 _ _ hi]
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def bvExponentialVector (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (λ n ↦ bvExp (-((n:ℕ):ℝ)*θ))
lemma inner_bvExponentialVector (N:ℕ) (θ η:ℝ) :
   inner ℂ (bvExponentialVector N θ) (bvExponentialVector N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [ZH,RCLike.inner_apply,bvExponentialVector]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [conj_bvExp,←bvExp_add]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Qj (λ n:ℕ ↦ bvExp ((n:ℝ)*(θ-η))) N
lemma inner_bvExponentialVector_coeffs (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (bvExponentialVector N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [ZH,RCLike.inner_apply,bvExponentialVector]
 apply sum_congr rfl
 intro n _
 rw [conj_bvExp]
 congr 2
 ring
lemma additive_large_sieve {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (b0:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (λ _ _ ↦ by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (bvExponentialVector N (θ i))
     (bvExponentialVector N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [inner_bvExponentialVector]
   have hh:= exponential_kernel_row_bound s (λ i ↦ -θ i) hD
     (λ   j hj k hk w3 m ↦  by
       have h:= b0 j hj k hk w3 (-m)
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
 have h:= gram_large_sieve s (λ i ↦ bvExponentialVector N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [inner_bvExponentialVector_coeffs,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma rat_abs_lower (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= λ h ↦ hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,Qo (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (Qe _)
lemma rational_frequency_separation {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (cd:r≠t)
   (nj:r.den≤Q) (mw:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have ms:r-t-(m:ℚ)≠0:= by
   intro he
   have ct:m=0:= by
     have d8:(-1:ℚ)<(m:ℚ):= by linarith [hr.1,ht.2]
     have u5:(m:ℚ)<1:= by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast d8
     have h2:m<1:= by exact_mod_cast u5
     omega
   simp only [ct,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact cd he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul nj mw
     _ = _:= by ring
 have hl:= rat_abs_lower (r-t-(m:ℚ)) ms
 push_cast at hl
 exact (Zj
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma rational_additive_large_sieve (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= additive_large_sieve s (λ r ↦ (r:ℝ)) (pow_pos hQ 2)
   (λ   r hr t ht cd m ↦  rational_frequency_separation
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ cd
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [Xq] using h
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma conj_stdAddChar {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma conj_gaussSum_eq_dft_inverse {q:ℕ} [NeZero q] (χ:DirChar q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DirChar q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [conj_stdAddChar]
 have h:conj (χ a)=(χ⁻¹) a:= XF χ a
 rw [h,mul_comm]
lemma prim_gauss_mul_conjugate {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(λ k ↦ χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:DirChar q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [conj_gaussSum_eq_dft_inverse,mul_comm]
 exact hh
lemma prim_gauss_norm_sq {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= prim_gauss_mul_conjugate hχ
 rw [Wk,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def charUnitVector {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DirChar q):= WithLp.toLp 2 (λ χ ↦ χ u)
lemma conj_char_unit {q:ℕ} [NeZero q] (χ:DirChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [XF,MulChar.inv_apply,Ring.inverse_unit,XY]
lemma inner_charUnitVector {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (charUnitVector u) (charUnitVector v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [ZH,RCLike.inner_apply,charUnitVector]
 simp_rw [conj_char_unit]
 have he:(∑ χ:DirChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:DirChar q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,Zr ℂ u.isUnit]
 simp only [Units.val_inj]
lemma char_transf_bound {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ, f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (charUnitVector u) (charUnitVector v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [inner_charUnitVector]
   simp_rw [apply_ite norm]
   simp
 have h:= norm_sum_smul_sq_le_gram univF (λ u:(ZMod q)ˣ ↦ charUnitVector u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,charUnitVector,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def seqCharSum {q N:ℕ} (a:Fin N→ℂ) (χ:DirChar q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def modularFourierSum {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma prim_inverse {q:ℕ} {χ:DirChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma multiply_sum_units {q:ℕ} [NeZero q] (χ:DirChar q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Z1
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [XG _ hu,zero_mul]
 · intro u
   rfl
lemma prim_char_gauss_expansion {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*seqCharSum a χ=
     ∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (prim_inverse hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold seqCharSum
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*modularFourierSum a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,modularFourierSum]
     rw [QS]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*modularFourierSum (q:=q) a (u:ZMod q):= multiply_sum_units _ _
   _ = _:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma prim_char_energy_le {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast Q1.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖seqCharSum a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (DirChar q)).filter (λ χ ↦ χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (Qb.mp hχ).2
       have h:= congrArg (λ z:ℂ ↦ ‖z‖^2) (prim_char_gauss_expansion a hp)
       rwa [norm_mul,mul_pow,prim_gauss_norm_sq (prim_inverse hp)] at h
     _ ≤ ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       Qd (QG _ _) (λ _ _ _ ↦ Qi _)
     _ = ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (λ χ:DirChar q ↦ χ⁻¹)
         inv_involutive.bijective _ _ (λ _ ↦ rfl)
     _ ≤ _:= char_transf_bound _
 rw [Z4]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def unitFrequency {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma unitFrequency_den {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(unitFrequency u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:unitFrequency u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [unitFrequency,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [Qk (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma unitFrequency_bounds {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤unitFrequency u ∧ unitFrequency u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨Qv (Qe _) hq.le,(XM hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def fareyFrequency {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= unitFrequency x.2
lemma fareyFrequency_injective (Q:ℕ) :
   Injective (fareyFrequency (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [fareyFrequency,unitFrequency_den] at hd
 have aa:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Z1
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have h9:= (div_left_inj' hq).mp he
   exact_mod_cast h9
 subst v
 rfl
lemma modularFourierSum_eq_bvExp {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   modularFourierSum (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(unitFrequency u:ℝ)):= by
 unfold modularFourierSum
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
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
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have o0:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (fareyFrequency (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(unitFrequency_bounds u).1,(unitFrequency_bounds u).2,by
     rw [fareyFrequency,unitFrequency_den]
     omega⟩
 calc
   _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖modularFourierSum (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     Qf (λ _ _ ↦ prim_char_energy_le a)
   _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [Zd (fareyFrequency_injective Q).injOn,We]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [modularFourierSum_eq_bvExp]
     rfl
   _ ≤ _:= rational_additive_large_sieve s o0 hs N a
lemma wted_sum_mul_sq_le {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Zw
 · intro i hi
   exact Qc (hw i hi) (Qi _)
 · intro i hi
   exact Qc (hw i hi) (Qi _)
 · intro i _
   exact le_of_eq (by ring)
def primCharMean (Q:ℕ)
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (λ χ↦ χ.IsPrimitive),f q χ
lemma primCharMean_nonneg {Q:ℕ}
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤primCharMean Q f:= by
 apply sum_nonneg
 intro q _
 exact Qc (by positivity) (sum_nonneg (λ χ _ ↦ hf q χ))
lemma primCharMean_cauchy {Q:ℕ}
   (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   (primCharMean Q (λ q χ↦ f q χ*g q χ))^2≤
     primCharMean Q (λ q χ↦ f q χ^2)*
     primCharMean Q (λ q χ↦ g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,DirChar (q.val+1))→ℝ:= λ x ↦
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DirChar (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have b2   (a:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DirChar (q.val+1),w x*a x.1 x.2)=
       primCharMean Q a:= by
   rw [We]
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
 rw [←b2 (λ q χ↦ f q χ*g q χ),←b2 (λ q χ↦ f q χ^2),
   ←b2 (λ q χ↦ g q χ^2)]
 exact h
lemma bilinear_multiplicative_large_sieve (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (primCharMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=primCharMean_cauchy (Q:=Q)
   (λ _ χ↦ ‖seqCharSum a χ‖) (λ _ χ↦ ‖seqCharSum b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (multiplicative_large_sieve Q M a) (multiplicative_large_sieve Q N b)
   (primCharMean_nonneg _ (λ _ _ ↦ Qi _))
   ((primCharMean_nonneg _ (λ _ _ ↦ Qi _)).trans (multiplicative_large_sieve Q M a)))
lemma exponential_kernel_offdiagonal_bound {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (b0:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=exponential_kernel_row_bound s θ hD b0 N hi
 rw [←Z0 _ _ hi] at h
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma residue_frequency_separation {q:ℕ} [NeZero q] {a b:ZMod q}
   (c8:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (λ t:ℤ ↦ (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact c8 (sub_eq_zero.mp h)
 have y7:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,Qo hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le y7 hq.le
lemma modularFourierSum_one {q N:ℕ} [NeZero q] (u:ZMod q) :
   modularFourierSum (q:=q) (λ _:Fin N↦ 1) u=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold modularFourierSum
 rw [←Qj]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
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
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= λ x↦ (x.val:ℝ)/q
 let f:ZMod q→ℝ:= λ u↦ ‖∑ n∈rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=exponential_kernel_offdiagonal_bound univF θ (by omega:0<q)
     (λ _ _ _ _ b8 m ↦ residue_frequency_separation b8 m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=prim_char_gauss_expansion (λ _:Fin N↦ 1) hχ
 have a3:‖gaussSum    (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,seqCharSum,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖modularFourierSum (q:=q) (λ _:Fin N↦ 1) (u:ZMod q)*(χ⁻¹) u‖:= Q6 _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply Qf
       intro u _
       rw [norm_mul,modularFourierSum_one]
       exact Q0 (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (λ u:(ZMod q)ˣ↦ (u:ZMod q)),f x:= by rw [Zd Z1.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       Qd hu (λ _ _ _ ↦ norm_nonneg _)
     _ ≤ _:= hr
 have ou:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=prim_gauss_norm_sq (prim_inverse hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [ou] at a3
 have i1:(sqrtR (q:ℝ))^2=(q:ℝ):= QE (Qe _)
 have g4:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [i1]
     _ = _:= by ring
 rw [he] at a3
 exact (mul_le_mul_iff_right₀ g4).mp a3
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma monotone_wted_prefix_bound (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (o3:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have s4 (n:ℕ):0≤w n:= o3.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= QA.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= Q9 _ _
   _ ≤ w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,Qh (s4 _)]
       exact mulLeft_le (hg N Q2) (s4 _)
     · refine (Q6 _ _).trans (Qf ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,Qh (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma log_nat_monotone:Monotone (λ n:ℕ↦ realLog n):= by
 intro n m oa
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact Qw (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast oa)
lemma prim_log_char_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (Zt (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= Qc (Qs _) hH
 have h:=monotone_wted_prefix_bound (λ n↦ χ (n:ZMod q)) (λ n:ℕ↦ realLog n)
   log_nat_monotone (by simp) hB N (λ n _ ↦ by
     rw [←Qj (λ i:ℕ↦ χ (i:ZMod q)) n]
     exact prim_polya_vinogradov hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (log_nat_monotone (sub_leN N 1)) (by norm_num)) hB)
lemma prim_typeI_log_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= Q6 _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q0 (norm_nonneg _) (χ.norm_le_one _)
     · exact (prim_log_char_bound hq hχ _).trans
         (mulRight_le
           (mulLeft_le (log_nat_monotone (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (Qc (Qs _) (by exact_mod_cast (Zt (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
lemma prim_typeI_bound {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= Q6 _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply Qf
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact Q0 (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Qj (λ i:ℕ↦ χ (i:ZMod q)) (X/d+1)]
       exact prim_polya_vinogradov hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def seqSize {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma seqSize_nonneg {N:ℕ} (a:Fin N→ℂ):0 ≤ seqSize a:= Qs _
lemma seqSize_sq {N:ℕ} (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:= QE (sum_nonneg (λ _ _↦ Qi _))
def seqMask {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 λ n↦ if p n then a n else 0
lemma seqMask_size_le {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a) ≤ seqSize a:= by
 apply sqrt_le_sqrt
 apply Qf
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma seqMask_size_partition {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (λ n↦ ¬p n) a)^2=
     seqSize a^2:= by
 rw [seqSize_sq,seqSize_sq,seqSize_sq,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
lemma seqMask_cauchy {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (λ m↦ ¬p m) a)*seqSize (seqMask (λ n↦ ¬r n) b) ≤
     seqSize a*seqSize b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (λ z↦ if z then seqSize (seqMask p a) else seqSize (seqMask (λ m↦ ¬p m) a))
   (λ z↦ if z then seqSize (seqMask r b) else seqSize (seqMask (λ n↦ ¬r n) b))
 simp at h
 rw [seqMask_size_partition,seqMask_size_partition,←mul_pow] at h
 exact (sq_le_sq₀ (Ze (Qc (seqSize_nonneg _) (seqSize_nonneg _))
   (Qc (seqSize_nonneg _) (seqSize_nonneg _))) (Qc (seqSize_nonneg a) (seqSize_nonneg b))).mp h
def sieveBilinearConst (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma sieveBilinearConst_nonneg (Q M N:ℕ):0 ≤ sieveBilinearConst Q M N:= by
 unfold sieveBilinearConst
 positivity
lemma bilinear_prim_mean_le (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   primCharMean Q (λ _ χ↦ ‖seqCharSum a χ*seqCharSum b χ‖) ≤
     sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 have h:=bilinear_multiplicative_large_sieve Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (Zt (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(sieveBilinearConst Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,seqSize_sq,seqSize_sq]
   unfold sieveBilinearConst
   rw [mul_pow,QE hM,QE hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (primCharMean_nonneg _ (λ _ _↦ norm_nonneg _))
   (Qc         (Qc         (sieveBilinearConst_nonneg _ _ _) (seqSize_nonneg _))
     (seqSize_nonneg _))).mp h
lemma primCharMean_mono {Q:ℕ}
   {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ}
   (h:∀ q χ,f q χ ≤ g q χ):primCharMean Q f ≤ primCharMean Q g:= by
 apply Qf
 intro q _
 exact mulLeft_le (Qf (λ χ _↦ h q χ)) (by positivity)
lemma primCharMean_add {Q:ℕ}
   (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (λ q χ↦ f q χ+g q χ)=
     primCharMean Q f+primCharMean Q g:= by
 simp only [primCharMean,sum_add_distrib,mul_add]
def triCharSum {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma triCharSum_split {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (H:ℕ) :
   triCharSum a b t χ=
     triCharSum (seqMask (λ m↦ t m ≤ H) a) (seqMask (λ n↦ n.val<H) b) t χ+
     seqCharSum (seqMask (λ m↦ ¬t m ≤ H) a) χ*
       seqCharSum (seqMask (λ n↦ n.val<H) b) χ+
     triCharSum (seqMask (λ m↦ ¬t m ≤ H) a) (seqMask (λ n↦ ¬n.val<H) b) t χ:= by
 unfold triCharSum seqCharSum
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
lemma triCharSum_single {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (hb:∀ n,b n≠0→n.val=L) :
   triCharSum a b t χ=
     seqCharSum (seqMask (λ m↦ L<t m) a) χ*seqCharSum b χ:= by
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
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   primCharMean Q (λ _ χ↦ ‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:DirChar (q.val+1)) :=
     triCharSum_single a b t χ (λ n hn↦ by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (bilinear_prim_mean_le Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (seqMask_size_le _ _) (sieveBilinearConst_nonneg _ _ _))
       (seqSize_nonneg _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= λ m↦ t m ≤ H
   let r:Fin N→Prop:= λ n↦ n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (λ m↦ ¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (λ n↦ ¬r n) b
   have j6:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have d1:b n≠0 ∧ n.val<H:= by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n d1.1).1,d1.2⟩
   have g2:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have d1:b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n d1.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have d9:=     primCharMean_mono (Q:=Q)
     (f:=fun _ χ=>‖triCharSum a b t χ‖)
     (g:=fun _ χ=>‖triCharSum a₀ b₀ t χ‖+
       ‖seqCharSum a₁ χ*seqCharSum b₀ χ‖+
       ‖triCharSum a₁ b₁ t χ‖) (λ _ χ↦ by
         rw [triCharSum_split a b t χ H]
         exact (Qn _ _).trans (add_le_add_left (Qn _ _) _))
   rw [primCharMean_add,primCharMean_add] at d9
   have h0:=ih L a₀ b₀ j6
   have h1:=ih H a₁ b₁ g2
   have hR:=bilinear_prim_mean_le Q M N a₁ b₀
   have i9:=seqMask_cauchy p r a b
   have q1:seqSize a₁*seqSize b₀ ≤ seqSize a*seqSize b :=
     mul_le_mul (seqMask_size_le _ _) (seqMask_size_le _ _)
       (seqSize_nonneg _) (seqSize_nonneg _)
   have hC:=sieveBilinearConst_nonneg Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le i9 (Qc hk hC)
   have hc:=mulLeft_le q1 hC
   change seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁ ≤ _ at i9
   change ((k:ℝ)+1)*sieveBilinearConst Q M N*
     (seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁) ≤ _ at hp
   push_cast
   nlinarith only [d9,h0,h1,hR,hp,hc]
lemma tri_prim_mean_le (Q M N k:ℕ) (hk:N ≤ 2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   primCharMean Q (λ _ χ↦ ‖triCharSum a b t χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*seqSize a*seqSize b:= by
 apply tri_prim_mean_dyadic Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma sum_divsAntidiagonal_hyperbola (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Wf,Wf]
 apply Finset.sum_bij (λ x _ ↦ (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,w9⟩:=QI.mp hx
   obtain ⟨n1,ia⟩:=memIccF.mp hn
   obtain ⟨w9,c5⟩:=mem_divisorsAntidiagonal.mp w9
   dsimp only at n1 ia w9 c5
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at w9
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at w9
     omega
   exact QI.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (λ x:(d:ℕ)×ℕ↦ (x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (QI.mp hx).2).1
   have d1: d'*m' = n':= (mem_divisorsAntidiagonal.mp (QI.mp hy).2).1
   subst d'; subst m'
   have j5:n=n':=hn.symm.trans d1
   cases j5; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=QI.mp hy
   obtain ⟨i5,ty⟩:=memIccF.mp hd
   obtain ⟨ak,cs⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact QI.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d ≤ X:=(le_div_iff_mul_leN i5).mp cs; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def arithCharSum {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DirChar q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma arithCharSum_convolution {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold arithCharSum
 calc
   _ = ∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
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
   _ = _:= by
     rw [sum_divsAntidiagonal_hyperbola X (λ d m↦ (f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f+g) χ=arithCharSum X f χ+arithCharSum X g χ:= by
 simp [arithCharSum,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f-g) χ=arithCharSum X f χ-arithCharSum X g χ:= by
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
       vaughanSecondCoeff U) χ:= by
 have h:=congrArg (λ f↦ arithCharSum X f χ) (vaughan_identity U V)
 simpa only [arithCharSum_add,arithCharSum_sub,vaughanSecondCoeff,mul_assoc] using h
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma seqSize_le_of_norm_le {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):seqSize a ≤ sqrtR N*A:= by
 have hh:seqSize a^2 ≤ (N:ℝ)*A^2:= by
   rw [seqSize_sq]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= Qf (λ n _↦ pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= QE (Qe _)
 apply (sq_le_sq₀ (seqSize_nonneg _) (Qc (Qs _) hA)).mp
 simpa only [mul_pow,hs] using hh
def vaughanFirstSeq (V M:ℕ):Fin M→ℂ :=
 λ m↦ if V < m.val then (moebius m.val:ℂ) else 0
def vaughanSecondSeq (U N:ℕ):Fin N→ℂ :=
 λ n↦ (vaughanSecondCoeff U n.val:ℂ)
lemma vaughanFirstSeq_norm_le (V M:ℕ) (m:Fin M) :
   ‖vaughanFirstSeq V M m‖ ≤ 1:= by
 unfold vaughanFirstSeq
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (QQ (n:=m.val))
 · simp
lemma vaughanFirstSeq_size_le (V M:ℕ) :
   seqSize (vaughanFirstSeq V M) ≤ sqrtR M:= by
 simpa only [mul_one] using seqSize_le_of_norm_le (vaughanFirstSeq V M)
   Qm (vaughanFirstSeq_norm_le V M)
lemma vaughanSecondSeq_norm_le (U N:ℕ) (n:Fin N) :
   ‖vaughanSecondSeq U N n‖ ≤ realLog N:= by
 rw [vaughanSecondSeq,norm_real,norm_eq_absR,
   Qh (vaughanSecondCoeff_nonneg _ _)]
 exact (vaughanSecondCoeff_le_log _ _).trans (log_nat_monotone n.isLt.le)
lemma vaughanSecondSeq_size_le (U N:ℕ) :
   seqSize (vaughanSecondSeq U N) ≤ sqrtR N*realLog N:= by
 apply seqSize_le_of_norm_le _ _ (vaughanSecondSeq_norm_le U N)
 simpa using log_nat_monotone (zero_leN N)
lemma vaughan_typeII_block_mean (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   primCharMean Q (λ _ χ↦ ‖triCharSum
     (seqMask p (vaughanFirstSeq V M))
     (seqMask r (vaughanSecondSeq U N)) (λ m↦ X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=tri_prim_mean_le Q M N k hk
   (seqMask p (vaughanFirstSeq V M))
   (seqMask r (vaughanSecondSeq U N)) (λ m↦ X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*sieveBilinearConst Q M N :=
   Qc (by positivity) (sieveBilinearConst_nonneg _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((seqMask_size_le _ _).trans (vaughanFirstSeq_size_le _ _)) hC
 · exact (seqMask_size_le _ _).trans (vaughanSecondSeq_size_le _ _)
 · exact seqSize_nonneg _
 · exact Qc hC (Qs _)
lemma sum_Icc_one_eq_range_of_zero {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn d1
   have h:=mem_rangeF.mp hn
   have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using d1
   have he:n=0:=by omega
   simpa [he] using hF
lemma sum_range_filter_prefix {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma arithCharSum_convolution_tri {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     triCharSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
       (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ:= by
 rw [arithCharSum_convolution]
 rw [sum_Icc_one_eq_range_of_zero (λ d↦ (f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:triCharSum (λ m:Fin (X+1)↦ (f m.val:ℂ))
     (λ n:Fin (X+1)↦ (g n.val:ℂ)) (λ m↦ X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Qj (λ n:ℕ↦
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Qj (λ m:ℕ↦ ∑ n∈rangeF (X+1),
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
       (vaughanSecondSeq U (X+1)) (λ m↦ X/m.val+1) χ:= by
 rw [arithCharSum_convolution_tri]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [vaughanFirstSeq,hm,not_lt_of_ge hm]
 · simp [vaughanFirstSeq,hm,lt_of_not_ge hm]
def arithL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma arithCharSum_le_l1 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DirChar q) :
   ‖arithCharSum X f χ‖ ≤ arithL1 X f:= by
 apply (Q6 _ _).trans
 apply Qf
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact Q0 (Qg _) (χ.norm_le_one _)
lemma arithL1_cutoff_le (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0 ≤ A) (hf:∀ n∈IccF 1 D,|f n| ≤ A) :
   arithL1 X (arithCutoff D f) ≤ (D:ℝ)*A:= by
 have he:arithL1 X (arithCutoff D f)=
     ∑ n∈(IccF 1 X).filter (λ n↦ n ≤ D),|f n|:= by
   simp only [arithL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (λ n↦ n ≤ D) ⊆ IccF 1 D:= by
   intro n hn
   obtain ⟨hn,oc⟩:=Qb.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,oc⟩
 calc
   _ ≤ ∑ _n∈(IccF 1 X).filter (λ n↦ n ≤ D),A :=
     Qf (λ n hn↦ hf n (hs hn))
   _ = (((IccF 1 X).filter (λ n↦ n ≤ D)).card:ℝ)*A:= by simp
   _ ≤ (D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma arithCharSum_log_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*ArithmeticFunction.log) χ‖ ≤
     arithL1 X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact sum_Icc_one_eq_range_of_zero _ (by simp) _
 simp only [he]
 have h:=prim_typeI_log_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCharSum_zeta_convolution_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖arithCharSum X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithL1 X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [arithCharSum_convolution]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have c5:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ZF c5]
   · exact sum_Icc_one_eq_range_of_zero _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=prim_typeI_bound hq hχ X X (λ d↦ (f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma arithCutoff_mul_support (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(arithCutoff U f*arithCutoff V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma vaughanShortCoeff_abs_le (U V n:ℕ) :
   |(arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) n| ≤ realLog n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1*
         arithCutoff U mangoldt p.2|:= QY _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply Qf
     intro p _
     rw [abs_mul]
     have hm: |arithCutoff V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (QQ (n:=p.1))
       · simp
     have hl: |arithCutoff U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (Qh vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (Qg _) Qm).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (λ _ d↦ mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma arithCutoff_eq_of_support (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):arithCutoff D f=f:= by
 ext n
 by_cases hn:n ≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma mangoldt_cutoff_l1 (X U:ℕ) :
   arithL1 X (arithCutoff U mangoldt) ≤ (U:ℝ)*realLog U:= by
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN U)
 · intro n hn
   rw [Qh vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_monotone (memIccF.mp hn).2)
lemma moebius_cutoff_l1 (X V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ)) ≤ V:= by
 have h:=arithL1_cutoff_le X V (moebius:ArithmeticFunction ℝ)
   Qm          (λ   n _↦ by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (QQ (n:=n)))
 simpa only [mul_one] using h
lemma vaughanShortCoeff_l1 (X U V:ℕ) :
   arithL1 X (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt) ≤ (V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=arithCutoff V (moebius:ArithmeticFunction ℝ)*
   arithCutoff U mangoldt
 have he:arithCutoff (V*U) f=f :=
   arithCutoff_eq_of_support _ _ (λ n hn↦ arithCutoff_mul_support V U n _ _ hn)
 change arithL1 X f ≤ _
 rw [←he]
 apply arithL1_cutoff_le
 · simpa using log_nat_monotone (zero_leN (V*U))
 · intro n hn
   exact (vaughanShortCoeff_abs_le U V n).trans (log_nat_monotone (memIccF.mp hn).2)
lemma prim_vaughan_bound {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖triCharSum (vaughanFirstSeq V (X+1))
       (vaughanSecondSeq U (X+1)) (λ m↦ X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (Zt (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= Qc (Qs _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   Qc (Qc (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (arithCharSum_le_l1 X (arithCutoff U mangoldt) χ).trans
   (mangoldt_cutoff_l1 X U)
 have h1:= (arithCharSum_log_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (moebius_cutoff_l1 X V) hL)
 have h2:= (arithCharSum_zeta_convolution_bound hq hχ X
   (arithCutoff V (moebius:ArithmeticFunction ℝ)*
     arithCutoff U mangoldt)).trans
     (mulRight_le (vaughanShortCoeff_l1 X U V) hK)
 rw [vaughan_char_identity,vaughan_typeII_exact]
 apply le_trans (Qn _ _)
 apply add_le_add _ Q2
 apply le_trans (Q9 _ _)
 apply add_le_add _ h2
 exact (Qn _ _).trans (add_le_add h0 h1)
def hyperbolaBlock {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DirChar q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma hyperbolaBlock_eq_triangle {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:DirChar q) :
   hyperbolaBlock X D E a b χ=
     triCharSum (seqMask (λ m:Fin E↦ D ≤ m.val) (λ m↦ a m.val))
       (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (λ m↦ D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:triCharSum
     (seqMask (λ m:Fin E↦ D ≤ m.val) (λ m↦ a m.val))
     (λ n:Fin (X/D+1)↦ b n.val) (λ m↦ X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold triCharSum seqMask
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Qj                        (λ   n:ℕ↦
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Qj (λ m:ℕ↦ ∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold hyperbolaBlock
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←sum_range_filter_prefix (λ n↦ b n*χ (n:ZMod q)) (XD hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma sum_Ico_one_pow_two {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Zp,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma vaughan_hyperbolaBlock_mean (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   primCharMean Q (λ _ χ↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*sieveBilinearConst Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=vaughan_typeII_block_mean Q X U V E (X/D+1) k hk
   (λ m↦ D ≤ m.val) (λ _↦ True)
 have hr:seqMask (λ _:Fin (X/D+1)↦ True)
     (vaughanSecondSeq U (X/D+1))=vaughanSecondSeq U (X/D+1):= by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(λ (_q:Fin Q) (χ:DirChar (_q.val+1))↦ ‖hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ‖)=
     (λ   (_q:Fin Q) (χ:DirChar (_q.val+1))↦ ‖triCharSum
       (seqMask (λ m:Fin E↦ D ≤ m.val) (vaughanFirstSeq V E))
       (vaughanSecondSeq U (X/D+1)) (λ m↦ X/m.val+1) χ‖):= by
   funext q χ
   rw [hyperbolaBlock_eq_triangle X D E hD]
   rfl
 rw [he]
 exact h
lemma hyperbolaBlock_extend {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DirChar q) :
   hyperbolaBlock X 1 (X+1) a b χ=hyperbolaBlock X 1 E a b χ:= by
 unfold hyperbolaBlock
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm cu
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using cu
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma arithCharSum_convolution_dyadic {q:ℕ} (X k:ℕ)
   (hk:X+1 ≤ 2^k) (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   arithCharSum X (f*g) χ=
     ∑ j∈rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:= by
 rw [arithCharSum_convolution]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     hyperbolaBlock X 1 (X+1) (λ m↦ (f m:ℂ)) (λ n↦ (g n:ℂ)) χ:= by
   unfold hyperbolaBlock
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [sum_Icc_one_eq_range_of_zero (λ n↦ (g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,hyperbolaBlock_extend X (2^k) hk _ _ (by simp)]
 exact sum_Ico_one_pow_two _ k
lemma vaughan_typeII_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈rangeF k,hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (moebius m:ℂ) else 0)
       (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ:= by
 rw [arithCharSum_convolution_dyadic X k hk]
 have hf:(λ m↦ (((moebius-
       arithCutoff V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (λ m↦ if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma primCharMean_sum {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   primCharMean Q (λ q χ↦ ∑ i∈s,f i q χ)=
     ∑ i∈s,primCharMean Q (f i):= by
 induction s using Finset.cons_induction with
 | empty => simp [primCharMean]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,primCharMean_add,ih]
lemma vaughan_hyperbolaBlock_zero_left {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:DirChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma vaughan_hyperbolaBlock_zero_right {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:DirChar q) :
   hyperbolaBlock X D E
     (λ m↦ if V < m then (moebius m:ℂ) else 0)
     (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have of: D ≤ m:=(mem_IcoF.mp hm).1
 have tg:X/m ≤ U:=(XD of hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(vaughanSecondCoeff U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have jo:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [vaughanSecondCoeff_zero_of_le jo]
 rw [hz,mul_zero]
lemma vaughan_typeII_active_dyadic {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ=
     ∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       hyperbolaBlock X (2^j) (2^(j+1))
         (λ m↦ if V < m then (moebius m:ℂ) else 0)
         (λ n↦ (vaughanSecondCoeff U n:ℂ)) χ:= by
 rw [vaughan_typeII_dyadic X U V k hk]
 symm
 apply sum_subset (QG _ _)
 intro j hj r6
 have j9:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using r6
 by_cases hl:V+1 < 2^(j+1)
 · exact vaughan_hyperbolaBlock_zero_right X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact vaughan_hyperbolaBlock_zero_left X U V (2^j) (2^(j+1)) (by omega) χ
lemma vaughan_typeII_active_mean (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (λ _ χ↦ ‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖) ≤
     ∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=primCharMean_mono (Q:=Q)
   (f:=fun _ χ=>‖arithCharSum X
     ((moebius-arithCutoff V moebius)*
       vaughanSecondCoeff U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (λ j↦ V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖hyperbolaBlock X (2^j) (2^(j+1))
       (λ m↦ if V < m then (moebius m:ℂ) else 0)
       (λ   n↦ (vaughanSecondCoeff U n:ℂ)) χ‖) (λ   _ χ↦ by
         rw [vaughan_typeII_active_dyadic X U V k hk]
         exact Q6 _ _)
 rw [primCharMean_sum] at h
 apply h.trans
 apply Qf
 intro j _
 exact vaughan_hyperbolaBlock_mean Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma sqrt_add_le_sqrt_add_sqrt {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (Qs _) (Ze (Qs _) (Qs _))).mp
 rw [QE (Ze ha hb)]
 nlinarith [QE ha,QE hb,Qs a,Qs b]
lemma sqrt_bilinear_expansion {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (sqrt_add_le_sqrt_add_sqrt hm hz) (sqrt_add_le_sqrt_add_sqrt hn hz)
   (Qs _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (Qs _)) (Qs _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [QE hm,QE hn,QE hz]
lemma sqrt_product_le_twice {a b x:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (c8:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,QE ha,QE hb,QE hx]
 norm_num
 exact c8
lemma sqrt_bilinear_hyperbolic_bound {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (ai:m*n ≤ 4*x) (cq:m*t ≤ 4*x) (cl:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have cr:= sqrt_product_le_twice hm hn hx ai
 have sa:= sqrt_product_le_twice hm ht.le hx cq
 have rz:= sqrt_product_le_twice hn ht.le hx cl
 have q1:(m*sqrtR     n+n*sqrtR m)*sqrtR t ≤ 8*x:= by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [QE hm,QE hn]
         _ = _:= by ring
     _ ≤ (2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul cr (by linarith) (by positivity) (by positivity)
     _ = _:= by nlinarith [QE hx]
 have hc:m*sqrtR n+n*sqrtR m ≤ 8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr q1
 apply (sqrt_bilinear_expansion hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add ai (mulLeft_le hc (Qs _)))
     (mulLeft_le cr hz))
lemma vaughan_active_dimensions (X T j:ℕ)
   (j1:T+1 < 2^(j+1)) (f3:T < X/2^j) :
   (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
   (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X:= by
 have hD:0 < 2^j:= pow_pos (by omega) _
 have b1:(T+1)*2^j ≤ X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j ≤ X:= by nlinarith
 have d5:= Nat.div_mul_le_self X (2^j)
 have a6:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have ar:(2^(j+1))*(X/2^j+1) ≤ 4*X:= by rw [a6]; nlinarith
 refine ⟨ar,?_,?_⟩
 · rw [a6]
   nlinarith
 · exact (Zc (X/2^j+1) j1.le).trans (by simpa only [Xl] using ar)
def vaughanBilinearBound (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma harm_real_nonneg (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (Zt hn).le
lemma vaughanBilinearBound_nonneg (Q X T:ℕ):0 ≤ vaughanBilinearBound Q X T:= by
 have hh:=harm_real_nonneg (Q^2)
 unfold vaughanBilinearBound
 positivity
lemma vaughan_active_bilinear_bound (Q X T j:ℕ)
   (j1:T+1 < 2^(j+1)) (f3:T < X/2^j) :
   sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       vaughanBilinearBound Q X T:= by
 obtain ⟨ai,cq,cl⟩:=vaughan_active_dimensions X T j j1 f3
 apply sqrt_bilinear_hyperbolic_bound (Qe _) (Qe _)
   (Qe _) (by positivity) (Qc (Qi _) (harm_real_nonneg _))
 · exact_mod_cast ai
 · exact_mod_cast cq
 · exact_mod_cast cl
lemma vaughan_typeII_equal_cutoff_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (λ _ χ↦ ‖arithCharSum X
     ((moebius-arithCutoff T moebius)*
       vaughanSecondCoeff T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 apply (vaughan_typeII_active_mean Q X T T k hk).trans
 let K:=((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= Qc
   (Qc         (by positivity) (vaughanBilinearBound_nonneg _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply Qf
   intro j hj
   obtain ⟨hl,hr⟩:= (Qb.mp hj).2
   have hb:=vaughan_active_bilinear_bound Q X T j hl hr
   have a7:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     log_nat_monotone (add_le_add_rightN (div_le_selfN _ _) 1)
   have fr:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(sieveBilinearConst Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) a7 fr
       (Qc (by positivity) (vaughanBilinearBound_nonneg _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (λ j↦ T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Z6 (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma primCharMean_mono_prim {Q:ℕ}
   {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   primCharMean Q f ≤ primCharMean Q g:= by
 apply Qf
 intro q _
 apply mulLeft_le _ (by positivity)
 apply Qf
 intro χ hχ
 exact h q χ (Qb.mp hχ).2
lemma primCharMean_const_le (Q:ℕ) {A:ℝ} (hA:0 ≤ A) :
   primCharMean Q (λ _ _↦ A) ≤ (Q:ℝ)^2*A:= by
 classical
 calc
   _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply Qf
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have j8:0 < (d.totient:ℝ):=by exact_mod_cast Q1.mpr hd
     have c1:Fintype.card (DirChar d)=d.totient:= by
       simpa only [Zk] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have y7:(((univF:Finset (DirChar d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Z6 (univF:Finset (DirChar d)) _).trans_eq
         (by rw [card_univ,c1])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive,A) ≤ _
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le y7 hA) (by positivity)
       _ = (d:ℝ)*A:= by field_simp
       _ ≤ (Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
   _ = _:= by simp; ring
def vaughanShortBound (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma log_nat_nonneg (n:ℕ):0 ≤ realLog (n:ℝ):= by simpa using log_nat_monotone (zero_leN n)
lemma vaughanShortBound_nonneg (Q X T:ℕ):0 ≤ vaughanShortBound Q X T:= by
 have hQ:=log_nat_nonneg Q
 have hT:=log_nat_nonneg T
 have hX:=log_nat_nonneg (X+1)
 have ua:=log_nat_nonneg (T*T)
 unfold vaughanShortBound
 positivity
lemma polya_const_le {q Q:ℕ} (g7:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast g7))
   ((Zl q).trans (add_le_add Q2 (log_nat_monotone g7)))
   (harm_real_nonneg _) (Qs _)
lemma prim_vaughan_bound_uniform {q Q:ℕ} (hq:1 < q) (g7:q ≤ Q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖arithCharSum X mangoldt χ‖ ≤
     vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖:= by
 rw [vaughan_typeII_exact]
 apply (prim_vaughan_bound hq hχ X T T).trans
 apply add_le_add_left
 unfold vaughanShortBound
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (polya_const_le g7)
     (Qc (by norm_num) (log_nat_nonneg _))) (Qe _)
 · exact mulLeft_le (polya_const_le g7)
     (Qc (Qe _) (log_nat_nonneg _))
lemma finite_vaughan_prim_mean (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   primCharMean Q (λ q χ↦ if 1 < q.val+1 then
     ‖arithCharSum X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 have h:=primCharMean_mono_prim (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖arithCharSum X mangoldt χ‖ else 0)
   (g:=fun _ χ=>vaughanShortBound Q X T+
     ‖arithCharSum X
       ((moebius-arithCutoff T moebius)*
         vaughanSecondCoeff T) χ‖) (λ q χ hχ↦ by
     by_cases hq:1 < q.val+1
     · rw [Qu hq]
       exact prim_vaughan_bound_uniform hq (by omega) hχ X T
     · rw [Qk hq]
       exact Ze (vaughanShortBound_nonneg _ _ _) (norm_nonneg _))
 rw [primCharMean_add] at h
 exact h.trans (add_le_add (primCharMean_const_le _ (vaughanShortBound_nonneg _ _ _))
   (vaughan_typeII_equal_cutoff_mean Q X T k hk))
lemma prim_ne_one {q:ℕ} (hq:1 < q) {χ:DirChar q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,ZD] at hc
 omega
lemma primeCharPrefix_nat {q:ℕ} (X:ℕ) (χ:DirChar q) :
   primeCharPrefix (X:ℝ) χ=arithCharSum X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [primeCharPrefix,arithCharSum,floor_natCast,he,mul_comm]
lemma primErrorMass_eq_mangoldt_sum (X:ℕ) {q:ℕ} (hq:1 < q) :
   primErrorMass (X:ℝ) q=
     ∑ χ∈(univF:Finset (DirChar q)).filter DirichletCharacter.IsPrimitive,
       ‖arithCharSum X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [primeCharError,Qk (prim_ne_one hq (Qb.mp hχ).2),
   sub_zero,primeCharPrefix_nat]
lemma sum_Icc_one_eq_sum_fin {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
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
lemma cond_interval_error_le_vaughan (Q X T k R:ℕ) (hR:1 ≤ R)
   (hk:X+1 ≤ 2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*vaughanShortBound Q X T+
       (k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (λ d↦ R < d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,primErrorMass (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,sum_Icc_one_eq_sum_fin]
 rw [he,mul_sum]
 apply le_trans (b:=primCharMean Q (λ q χ↦ if 1 < q.val+1 then
   ‖arithCharSum X mangoldt χ‖ else 0))
 · apply Qf
   intro q _
   by_cases hq:R < q.val+1
   · have g8:1  < q.val+1:=by omega
     simp only [Qu hq,Qu g8]
     rw [←primErrorMass_eq_mangoldt_sum X g8]
     have sz:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(primErrorMass (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (Qv (primErrorMass_nonneg _ _) (Qe _))
       _ = _:= by ring
   · simp only [Qk hq,mul_zero]
     apply Qc (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact finite_vaughan_prim_mean Q X T k hk
lemma vaughanShortBound_mono {Q P:ℕ} (au:Q ≤ P) (X T:ℕ) :
   vaughanShortBound Q X T ≤ vaughanShortBound P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast au))
     (add_le_add Q2 (log_nat_monotone au))
     (by have h:=log_nat_nonneg Q; positivity) (Qs _)
 unfold vaughanShortBound
 exact add_le_add (add_le_add Q2
   (mulLeft_le (mulLeft_le hK
     (Qc (by norm_num) (log_nat_nonneg _))) (Qe _)))
   (mulLeft_le hK (Qc (Qe _) (log_nat_nonneg _)))
def condHarmBound (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma condHarmBound_pos (Q:ℕ):0 < condHarmBound Q:= by
 unfold condHarmBound
 have h:=log_nat_nonneg (Q^2)
 linarith
lemma cond_harm_le {q Q:ℕ} (g7:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ condHarmBound Q:= by
 exact (Zl _).trans
   (add_le_add Q2 (log_nat_monotone (XB g7 2)))
def highCondBlockBound (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*vaughanShortBound Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X)
lemma highCondBlockBound_nonneg (Q X T R k:ℕ) :
   0 ≤ highCondBlockBound Q X T R k:= by
 have hs:=vaughanShortBound_nonneg Q X T
 have hh:=(condHarmBound_pos Q).le
 have hl:=log_nat_nonneg (X+1)
 unfold highCondBlockBound
 positivity
lemma vaughanBilinearBound_doubling (Q X T D:ℕ) (hD:1 ≤ D) (hQ:2*D ≤ Q) :
   vaughanBilinearBound (2*D) X T ≤ (D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (condHarmBound Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X):= by
 let H:=condHarmBound Q
 have hH:0 ≤ H:= (condHarmBound_pos Q).le
 have m2:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have qo:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (cond_harm_le hQ) (Qi _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Xc (Qi _),Real.sqrt_sq (Qe _)]
 have d0:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR    X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le qo (by positivity)
     _ = _:= by ring
 unfold vaughanBilinearBound
 calc
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add Q2 (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add Q2 d0
   _ = _:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma cond_doubling_error_le (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     highCondBlockBound Q X T D k:= by
 have m2:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have e5:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have i1:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from Qe _]
 have v0:(((2*D:ℕ):ℝ)^2)*vaughanShortBound     (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*vaughanShortBound Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*vaughanShortBound Q X T :=
       mulLeft_le (vaughanShortBound_mono hQ X T) (Qi _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*vaughanShortBound Q X T :=
       mulRight_le i1 (vaughanShortBound_nonneg _ _ _)
     _ = _:= by push_cast; ring
 have du:=vaughanBilinearBound_doubling Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 have h:=(cond_interval_error_le_vaughan (2*D) X T k D hD hk).trans
   (add_le_add v0 (by
     convert mulLeft_le du hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ m2).mp
 convert h using 1
 unfold highCondBlockBound
 ring
lemma highCondBlockBound_antitone_radius (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (qk:R ≤ D) :
   highCondBlockBound Q X T D k ≤ highCondBlockBound Q X T R k:= by
 have d5:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast qk)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=log_nat_nonneg (X+1)
   positivity
 unfold highCondBlockBound
 exact add_le_add Q2 (mulLeft_le
   (add_le_add (add_le_add d5 Q2) Q2) hC)
lemma sum_Ioc_dyadic {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Zp,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma high_cond_error_le (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),primErrorMass (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k:= by
 rw [sum_Ioc_dyadic]
 calc
   _ ≤ ∑ _j∈rangeF n,highCondBlockBound (2^(r+n)) X T (2^r) k:= by
     apply Qf
     intro j hj
     have tk:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have a6:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [a6]
     apply (cond_doubling_error_le (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact highCondBlockBound_antitone_radius _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←a6]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma endpt_errors_finite_vaughan_reduction (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r ≤ 2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have gh:1 ≤ 2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have uk:=memIccF.mp h1
   have uj:=memIocF.mp h2
   omega
 have h:=endptErrors_le_prim_wted_sum (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,Wh hd]
 exact add_le_add (mulRight_le
   (add_le_add Q2 (high_cond_error_le X T k r n hk)) (Qi _)) Q2
lemma endpt_errors_finite_vaughan_reduction_of_le (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),primErrorMass (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*highCondBlockBound (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (endpt_errors_finite_vaughan_reduction X T k r n hk)
 apply Qd
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact Wc _
lemma endptError_le_floor (x:ℝ) (q:ℕ) :
   (endptError x q:ℝ) ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (endptError x q:ℝ) ≤
   ((⟨(endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply QN.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with a2
 · apply QN.mp
   change |residuePrefix mangoldt ⌊x⌋₊ q c-x/q.totient| ≤ _
   calc
     _ ≤ |residuePrefix mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= Z5 _ _ _
     _ ≤ (endptError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (endptClassError_le ⌊x⌋₊ (mem_rangeF.mp hc) a2)
       rw [←Xh,abs_div,Qh (show (0:ℝ) ≤ q.totient from Qe _),abs_sub_comm]
 · exact bot_le
lemma sum_endptError_le_floor (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (Qf (λ q _ ↦ endptError_le_floor x q)).trans
 rw [sum_add_distrib]
 apply add_le_add Q2
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _ ≤ _:= mulLeft_le (sum_phi_recip_le Q) (Qg _)
lemma sum_endptError_le_floor_add_harm {x:ℝ} (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(endptError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (sum_endptError_le_floor x Q).trans
 apply add_le_add Q2
 have h1:0 ≤ x-(⌊x⌋₊:ℝ):= QA.mpr (Q4 hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [Qh h1]
   have h:=Q3 x
   linarith
 simpa only [one_mul] using mulRight_le h2 (Qi (harmonic Q:ℝ))
open Filter Topology
def SiegelWalfisz:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError x χ‖ ≤ M*x*(realLog x)^(-A)
lemma primErrorMass_div_le {x M:ℝ} (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DirChar d, χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   primErrorMass x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have j8:0 < (d.totient:ℝ):= by exact_mod_cast Q1.mpr hd
 have c1:Fintype.card (DirChar d) = d.totient:= by
   simpa only [Zk] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ j8).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact Qf (λ χ hχ ↦ h χ (Qb.mp hχ).2)
   _ ≤ ∑ _χ:DirChar d, M :=
     Qd (QG _ _) (λ _ _ _ ↦ hM)
   _ = _:= by simp [c1, mul_comm]
lemma small_cond_mass_le {x M:ℝ} (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:DirChar d,
     χ.IsPrimitive → ‖primeCharError x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, primErrorMass x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply Qf
     intro d hd
     obtain ⟨k8, dn⟩:= memIccF.mp hd
     exact primErrorMass_div_le hM (by omega) (h d (by omega) dn)
   _ = _:= by simp
def dyadicExponent (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma dyadicExponent_mono:Monotone dyadicExponent:= by
 intro x y e9
 exact add_le_add_rightN (XP (QJ e9)) 1
lemma dyadicUpper_bounds {x:ℝ} (hx:1 ≤ x) :
   x < ((2^(dyadicExponent x):ℕ):ℝ) ∧ ((2^(dyadicExponent x):ℕ):ℝ) ≤ 2*x:= by
 have hf:0 < ⌊x⌋₊:= Nat.floor_pos.mpr hx
 have d8:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have u5:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (Q3 x).trans_le
   exact_mod_cast d8
 · unfold dyadicExponent
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
     (by exact_mod_cast u5:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (Q4 (by linarith))
   push_cast at hh
   nlinarith
lemma log_add_one_le_twice {X:ℕ} (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= Qw (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma vaughanBinaryExponent_bounds {X:ℕ} (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(dyadicExponent (X+1:ℕ)) ∧
     (dyadicExponent (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (dyadicUpper_bounds (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [dyadicExponent, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have th:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= log_add_one_le_twice hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma vaughanShortBound_power_le {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (m1:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   vaughanShortBound Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one e2
 have b9:0 ≤ L:= by dsimp [L,x]; linarith
 have r2:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using Qa e2
     (by norm_num:(1/16:ℝ) ≤ 1))
 have mx:realLog (T:ℝ) ≤ L:= log_nat_monotone (by change (T:ℝ) ≤ (X:ℝ) at r2; exact_mod_cast r2)
 have tb:realLog (Q:ℝ) ≤ L:= log_nat_monotone m1
 have rt:realLog (X+1:ℕ) ≤ 2*L:= log_add_one_le_twice hX
 have cg:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Xc (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←Xt hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul cg (by dsimp [L,x] at *; linarith)
       (by have hh:=log_nat_nonneg Q; linarith) (by positivity)
     _ = _:= by ring
 have sw:((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ):= by
   calc
     _ = (T:ℝ)^2:= by push_cast; ring
     _ ≤ (x^(1/16:ℝ))^2:= pow_le_pow_left₀ (Qe T) hT 2
     _ = _:= by rw [←rpow_natCast,←Xt hx.le]; norm_num
 have rv:realLog (T*T:ℕ) ≤ 2*L:= by
   calc
     _ = 2*realLog (T:ℝ):= by rw [cast_mul, ←pow_two,log_powR]; norm_num
     _ ≤ _:= by linarith
 have pa:x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
   Qa e2 (by norm_num)
 have tv:x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
   Qa e2 (by norm_num)
 have h1:(T:ℝ)*realLog T ≤ x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans pa) mx (log_nat_nonneg _) (by positivity)
     _ ≤ _:= mulLeft_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Qq hx]; ring
     _ ≤ _:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _ = _:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Qq hx]; ring
 unfold vaughanShortBound
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [Qc (Ql hx.le (3/8:ℝ)) (Qi L)]
lemma condHarmBound_le {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   condHarmBound Q ≤ 3*realLog (X:ℝ):= by
 unfold condHarmBound
 rw [Xq,log_powR]
 have h:= log_nat_monotone hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma sqrt_condHarmBound_le {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (condHarmBound Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (condHarmBound_le hQ hL)).trans
 apply (Z9 (by linarith)).mpr
 nlinarith
lemma rpow_absorption {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←Qq hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←Qq hx,sub_add_cancel,rpow_one]
lemma rpow_absorption_of_exponents {x L a b a' b' c:ℝ}
   (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 rpow_absorption (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((Qa hL ha).trans
     (h.trans (Qa hx hb)))
lemma eventually_log_rpow_le_rpow (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, Qh (Ql (log_nonnegR hx) _),
   Qh (Ql (by linarith:0≤x) _),one_mul] using h
lemma highCondBlockBound_log_le {Q X T R k:ℕ} {A:ℝ}
   (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (m1:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (q3:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (b6:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   highCondBlockBound Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one e2
 have b3:1 ≤ L:= hL
 have b9:0 < L:= lt_of_lt_of_le zero_lt_one b3
 have j9:L^(-A-10) ≤ 1:= by
   simpa only [XO] using Qa b3
     (show -A-10 ≤ 0 by linarith)
 have ee:(Q:ℝ) ≤ 4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le j9 (by positivity)).trans_eq (mul_one _)
 have jj:= vaughanShortBound_nonneg Q X T
 have kv:= (condHarmBound_pos Q).le
 have v0:= vaughanShortBound_power_le hX hL m1 ee hT
 have u9:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert rpow_absorption_of_exponents (c:=2) e2 b3 b6
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have ex:2*(Q:ℝ)*vaughanShortBound Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, Qq hx]; ring
     _ ≤ _:= by nlinarith [u9]
 have f2:(k:ℝ)*((k:ℝ)+1)*realLog    (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact log_add_one_le_twice hX
     _ = _:= by ring
 have gh:0 < (R:ℝ):= (Qr b9 _).trans_le hR
 have pr:4*x/(R:ℝ)  ≤ 4*x*L^(-A-6):= by
   calc
     _ ≤ 4*x/L^(A+10):= divLeft_le (by positivity)
       (Qr b9 _) hR
     _ = 4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,Q5 b9.le,div_eq_mul_inv]
     _ ≤ _:= mulLeft_le
       (Qa b3 (by linarith)) (by positivity)
 have gf:x^(31/32:ℝ)*L ≤ x*L^(-A-6):= by
   convert rpow_absorption_of_exponents (c:=1) e2 b3 b6
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have pq:16*sqrtR  (condHarmBound Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (Qr hx _) q3
       gcongr
       exact sqrt_condHarmBound_le m1 hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [gf]
 have po:4*(Q:ℝ)*condHarmBound  Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact condHarmBound_le m1 hL
     _ = 48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,Qq b9,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←Qq hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _ = _:= by rw [hh]
     _ ≤ _:= mulLeft_le
       (Qa b3 (by linarith)) (by positivity)
 have z1:= add_le_add (add_le_add pr pq) po
 have w0:((k:ℝ)*((k:ℝ)+1)*realLog     (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (condHarmBound Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*condHarmBound Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul f2 (by linarith [z1]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,Qq b9]
       norm_num
       ring
 unfold highCondBlockBound
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (Qr b9 (-A-3))]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
lemma exists_vaughan_log_parameters {A:ℝ} (hA:0 < A) {X:ℕ}
   (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (b6:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1 ≤ 2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
     2^(r+n) ≤ X ∧
     ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ) ≤ 2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (k:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= dyadicExponent (X+1:ℕ)
 let r:ℕ:= dyadicExponent (L^B)
 let m:ℕ:= dyadicExponent y
 have ru:(16:ℝ) ≤ x:= by dsimp [x]; exact_mod_cast hX
 have e2:1 ≤ x:= by linarith
 have hx:0 < x:= by linarith
 have b3:1 ≤ L:= by dsimp [L,x]; linarith
 have b9:0 < L:= by linarith
 have hB:0 < B:= by dsimp [B]; linarith
 have ek:1 ≤ L^B:= Q7 b3 hB.le
 have j9:L^(-B) ≤ 1:= by simpa only [XO] using Qa b3 (neg_nonpos.mpr hB.le)
 have qz:L^B*L^B ≤ x^(1/2:ℝ):= by
   calc
     _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul b6 b6 (by positivity) (by positivity)
     _ = x^(1/16:ℝ):= by rw [←Qq hx]; norm_num
     _ ≤ _:= Qa e2 (by norm_num)
 have oz:-B = -A-10:= by dsimp [B]; ring
 have bs:y = 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,oz,L,x]
 have x6:L^B ≤ y:= by
   have he:L^B*L^(-B)=1:= by rw [←Qq b9]; simp
   calc
     _ = (L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _ ≤ x^(1/2:ℝ)*L^(-B):= mulRight_le qz (by positivity)
     _ ≤ y:= by dsimp [y]; nlinarith [Qc (Ql hx.le (1/2:ℝ)) (Ql b9.le (-B))]
 have gt:1 ≤ y:= ek.trans x6
 have nh:r ≤ m:= dyadicExponent_mono x6
 have o8:= dyadicUpper_bounds ek
 have k0:= dyadicUpper_bounds gt
 have fe:4*x^(1/2:ℝ) ≤ x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x ≤ x/4:= by
     apply (Z9 (by positivity)).mpr
     nlinarith
   linarith
 have jg:2*y ≤ x:= by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _ ≤ 4*x^(1/2:ℝ):= (mulLeft_le j9 (by positivity)).trans_eq (mul_one _)
     _ ≤ _:= fe
 have cs:2^m ≤ X:= by
   have hh:((2^m:ℕ):ℝ) ≤ (X:ℝ):= k0.2.trans jg
   exact_mod_cast hh
 have jf:y ≤ (X+1:ℕ):= by
   have sr:0 ≤ y:= by positivity
   have gs:y ≤ x:= by linarith
   push_cast
   change y ≤ x+1
   linarith
 have oe:m ≤ k:= dyadicExponent_mono jf
 have k1:= vaughanBinaryExponent_bounds (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
 have y3:r+(m-r)=m:= ZC nh
 refine ⟨T,k,r,m-r,k1.1,?_,?_,?_,?_,?_,?_,k1.2,?_,?_⟩
 · rw [y3,←bs]
   exact k0.1.le
 · simpa only [y3] using cs
 · rw [y3]
   calc
     _ ≤ 2*y:= k0.2
     _ = _:= by rw [bs]; ring
 · exact o8.1.le
 · exact o8.2
 · exact (by exact_mod_cast (sub_leN m r).trans oe:((m-r:ℕ):ℝ) ≤ k).trans k1.2
 · exact Q4 (Ql hx.le _)
 · have ht:= (Q3 (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←Xt hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma endpt_errors_nat_log_bound {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (b6:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (b4:∀     d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(endptError (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,dq,eg,hP,kn,ed,hn,oj,hT,q3⟩ :=
   exists_vaughan_log_parameters hA hX hL b6
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have e2:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one e2
 have b3:1 ≤ L:= by dsimp [L,x]; linarith
 have b9:0 < L:= lt_of_lt_of_le zero_lt_one b3
 have au:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans dq
 have hH:(harmonic P:ℝ) ≤ 2*L:= harm_le_twice_log eg b3
 have ay:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg P]
 have bd:(∑ d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply small_cond_mass_le (by positivity)
   intro d hd dn χ hχ
   apply b4 d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast dn
     _ ≤ 2*L^(A+10):= ed
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,Qq b9 1 (A+10),rpow_one]
 have q5:(∑          d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (bd.trans (mulRight_le ed (by positivity))) ay
         (Qi _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         Qq b9,Qq b9,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (Qa b3 (by linarith)) (by positivity)
 have h8:= highCondBlockBound_log_le hA (show 2 ≤ X by omega) b3 eg
   hP kn oj hT q3 b6
 have t6:((n:ℝ)*highCondBlockBound         P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn h8 (highCondBlockBound_nonneg _ _ _ _ _) (by positivity))
         ay (Qi _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,Qq b9,Qq b9,
         rpow_one,Real.rpow_two]
       ring
 have rp:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have n6:Nat.log 2 X ≤ dyadicExponent (X+1:ℕ):= by
     unfold dyadicExponent
     rw [floor_natCast]
     exact (XP (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast n6:(Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ)).trans
     (vaughanBinaryExponent_bounds (show 2 ≤ X by omega) b3).2
 have ro:realLog (P:ℝ) ≤ L:= log_nat_monotone eg
 have fy:(P:ℝ)*(Nat.log    2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,Qq b9,Qq b9,rpow_one]
       ring
     _ ≤ _:= by
       have nb:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (Qa e2
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le nb (by norm_num:(0:ℝ) ≤ 24))
         (Qa b3 (by linarith)) (by positivity) (by positivity)
 have bj:= endpt_errors_finite_vaughan_reduction_of_le X T k r n Q hk au
 apply bj.trans
 change ((∑ d∈IccF 1 R,primErrorMass x d/(d.totient:ℝ))+
   (n:ℝ)*highCondBlockBound P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [q5,t6,fy]
lemma endpt_errors_real_log_bound {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (b6:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (b4:∀     d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖primeCharError (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have sg:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have qd:(1:ℝ) ≤ X:= by linarith
 have d4:(0:ℝ) < X:= by linarith
 have e1:(X:ℝ) ≤ x:= Q4 hx
 have gc:x < (X:ℝ)+1:= Q3 x
 have b3:1 ≤ L:= by dsimp [L,X]; linarith
 have b9:0 < L:= by linarith
 have v9:L ≤ realLog x:= Qw d4 e1
 have og:0 < realLog x:= b9.trans_le v9
 have oh:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= Qw (d4.trans_le e1) (by push_cast; linarith)
     _ ≤ _:= log_add_one_le_twice (by omega)
 have i8:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith)
     _ = _:= by rw [Xc (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= Q4 (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul i8
       (QM b9 v9 (by linarith)) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have j9:L^(-A-10) ≤ 1:= by
   simpa only [XO] using Qa b3
     (show -A-10 ≤ 0 by linarith)
 have m1:Q  ≤ X:= by
   have t0:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Z9 (by positivity)).mpr
       nlinarith
     linarith
   have ot:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le j9
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (ot.trans t0)
   exact_mod_cast hh
 have js:= endpt_errors_nat_log_bound hA hM hX hL b6 hQ b4
 have hH:(harmonic Q:ℝ) ≤ 2*L:= harm_le_twice_log m1 b3
 have u0:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert rpow_absorption_of_exponents (c:=2) qd b3 b6
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have o4:(∑ q∈IccF 1 Q,(endptError x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= sum_endptError_le_floor_add_harm hx Q
   have ay:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [harm_real_nonneg Q]
   nlinarith [js,hh,u0,ay]
 have ie:L^(-A)        ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= QM (by linarith)
       (by linarith) (by linarith)
     _ = _:= by
       rw [Real.div_rpow (by linarith:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         Q5 (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply o4.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma bombieriVinogradov_of_siegelWalfisz (hs:SiegelWalfisz):BombieriVinogradov:= by
 intro A hA
 obtain ⟨M,hM,x₀,gu,qg⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (λ x:ℝ ↦ (⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(endptError x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (eventually_log_rpow_le_rpow (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL jh hp
   apply endpt_errors_real_log_bound hA hM.le hx hX hL hp
   intro d hd pf χ hχ
   convert qg (⌊x⌋₊:ℝ) jh d hd pf χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def poleRemovedL {q:ℕ} [NeZero q] (χ:DirChar q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def primeLogDerivativeRegular {q:ℕ} [NeZero q]
   (χ:DirChar q) (s:ℂ):ℂ :=
 -deriv (poleRemovedL χ) s/poleRemovedL χ s
lemma poleRemovedL_diff {q:ℕ} [NeZero q]
   (χ:DirChar q):Differentiable ℂ (poleRemovedL χ):= by
 unfold poleRemovedL
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma poleRemovedL_ne_zero {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:1 ≤ s.re) :
   poleRemovedL χ s ≠ 0:= by
 unfold poleRemovedL
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | c4
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, Q8 c4]
     refine mul_ne_zero (ZL.mpr c4) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr c4) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma primeLogDerivativeRegular_analytAt {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:poleRemovedL χ s ≠ 0) :
   AnalyticAt ℂ (primeLogDerivativeRegular χ) s:= by
 have h:= (poleRemovedL_diff χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma primeLogDerivativeRegular_eq {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:1 < s.re) :
   primeLogDerivativeRegular χ s =
     LSeries (λ n:ℕ ↦ χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ = 1 then 1/(s-1) else 0):= by
 have c4:s ≠ 1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (λ n:ℕ ↦ χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (λ n:ℕ ↦ χ (n:ZMod q))) s /
     LSeries (λ n:ℕ ↦ χ (n:ZMod q)) s at hL
 rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ = 1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DirChar q) (.inr c4) hs.le
   simp only [primeLogDerivativeRegular, poleRemovedL, ↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q c4,
     LFunctionTrivChar₁, Q8 c4]
   change -((s-1)*deriv (charL (1:DirChar q)) s +
     charL (1:DirChar q) s) /
     ((s-1)*charL (1:DirChar q) s) = _
   field_simp
   ring
 · simp [primeLogDerivativeRegular, poleRemovedL, hχ]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (a4:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (λ t ↦ A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, Qh (Qc hD (norm_nonneg _))]
 exact mulRight_le (a4 t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (a4:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, Qz (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (a4 t ht) (Ql (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (λ t ht ↦ hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (a4:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using a4 t ht
   · simpa [B,ht] using hD
 have jx:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (λ t ↦ (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have ji:B =O[atTop] (λ t:ℝ ↦ t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,X7 ?_⟩
   intro t
   simpa using hb t
 have ki:B =O[𝓝[>] 0] (λ t:ℝ ↦ t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow jx ji
   (by simpa using hs:(-s).re < 0) ki (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = λ z ↦ mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= Q6 _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= Qf (λ n _ ↦ hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= ZC (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Qj]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= λ n ↦ χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (λ n ↦ χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= Q9 _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
def seriesDiscr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (seriesDiscr f c):= by
 exact ((measurable_of_countable (λ N:ℕ ↦ ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def regularSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (seriesDiscr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regularSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regularSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(λ n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (λ n ↦ (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (λ n ↦ ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [Qh (sum_nonneg (λ _ _ ↦ norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= Qf (λ n _ ↦ hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f Qm hs hO]
 have da:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     seriesDiscr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have k5:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have z8:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←ZJ (t:ℂ)]
     rw [←ZK _ _ k5]
     congr 1
     ring
   dsimp [seriesDiscr]
   rw [sub_mul, mul_assoc c, z8]
   ring
 have i2:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add da (hi.const_mul c), integral_const_mul, hv]
 dsimp [regularSeries,discrTail]
 field_simp [i2]
 ring
lemma sum_Icc_zero_eq {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma wted_sum_abel {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s) =
     (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)):= by
 have g3:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have i2:s ≠ 0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (λ t:ℝ ↦ (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr i2)
 have ga:ContinuousOn (λ t:ℝ ↦ (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (λ t:ℝ ↦ (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   ga.integrableOn_Icc.congr_fun (λ t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (λ t ht ↦ (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (λ t:ℝ ↦ (t:ℂ)^(-s)) t*∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
     (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le g3, ←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
   ring
 simp only [cast_one, ofReal_natCast, ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,ZG] at ha
 conv_lhs => rw [←he,ZS (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma cpow_sub_eq_mul_intervalInt {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 by_cases hs:s = 1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = 1-s:= by ring
   rw [he]
   field_simp
lemma regularSeries_cutoff {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0 ≤ D) (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D)
   {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
   regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
     seriesDiscr f c N*(N:ℂ)^(-s) +
     s*discrTail (seriesDiscr f c) N s -
     c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 have g3:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have c5:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 have d0:= intervalIntegral.integral_Ioi_sub_Ioi hi g3
 have hp:∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
   intro t ht
   have k5:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←ZJ (t:ℂ)]
   rw [←ZK _ _ k5]
   congr 1
   ring
 have p4:IntervalIntegrable (λ t:ℝ ↦ (t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le g3]; simp))
 have da:IntervalIntegrable (λ t:ℝ ↦ seriesDiscr f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le g3).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, seriesDiscr f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add da (p4.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le g3] at ht
   dsimp [seriesDiscr]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have c8:= wted_sum_abel hf hN hs
 rw [hint, ←d0] at c8
 have a6:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←ZJ (N:ℂ)]
   rw [←ZK _ _ c5]
   congr 1
 have hc:= cpow_sub_eq_mul_intervalInt g3 s
 simp only [ofReal_natCast] at hc
 dsimp [regularSeries,discrTail]
 rw [c8]
 simp only [seriesDiscr,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,a6,sub_eq_iff_eq_add.mp hc]
 ring
lemma sum_cpow_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have fd:Summable (λ n:ℕ ↦ (n:ℝ)^(-1-ε)) :=
   Xk.mpr (by linarith)
 calc
   _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖:= Q6 _ _
   _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply Qf
     intro n hn
     have n1:(1:ℝ) ≤ n:= by exact_mod_cast (mem_Icc.mp hn).1
     have ob:(n:ℝ) ≤ N:= by exact_mod_cast (mem_Icc.mp hn).2
     have c5:= zero_lt_one.trans_le n1
     rw [norm_mul]
     have jt:(n:ℂ) = ((n:ℝ):ℂ):= by simp
     rw [jt,Qz c5,neg_re]
     calc
       _ ≤ (n:ℝ)^(-s.re):= by simpa using mulRight_le (hf n) (Ql c5.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= Qa n1 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←Qq c5]; congr 1; ring
       _ ≤ _:= mulLeft_le (QC c5.le ob (by positivity))
         (Ql c5.le _)
   _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _ ≤ _:= mulRight_le (fd.sum_le_tsum _ (λ n _ ↦ Ql n.cast_nonneg _))
     (Ql N.cast_nonneg _)
lemma norm_intervalInt_cpow_le {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (λ t ht ↦ ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [Qz (zero_lt_one.trans ht.1),neg_re]
     exact Qa ht.1.le (by linarith)
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith) hε.le
lemma regularSeries_norm_cutoff {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (w7:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D)
   (hε:0 < ε) (b7:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (ub:D*(1+‖s‖) ≤ N) :
   ‖regularSeries f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have g3:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have s2:= zero_lt_one.trans_le g3
 have i2:0 < s.re:= by linarith
 have f9:1/2 ≤ s.re:= by linarith
 have d0:= discrTail_norm_le s2 hD (measurable_seriesDiscr f c)
   (λ t ht ↦ hb t (g3.trans ht.le)) i2
 have x3:‖seriesDiscr f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, Qz s2,neg_re]
   exact mulRight_le (hb _ g3) (Ql s2.le _)
 have b4:‖seriesDiscr     f c N*(N:ℂ)^(-s)‖ +
     ‖s*discrTail (seriesDiscr f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ i2).mpr
     have hn:= Ql s2.le (-s.re)
     nlinarith [Qc hD hn,Qc (Qc hD hn) (QA.mpr f9)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←Qq s2]
     apply Qa g3
     linarith
   calc
     _ ≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add x3 (mulLeft_le (d0.trans ht) (norm_nonneg s))
     _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have i6:D+2*‖s‖*D ≤ 2*(N:ℝ):= by nlinarith
       nlinarith [Qc (QA.mpr i6) (Ql s2.le (-s.re))]
     _ ≤ _:= by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using norm_intervalInt_cpow_le hε g3 hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= Qa g3 (by linarith)
 rw [regularSeries_cutoff w7 hD (λ t ht ↦ hb t ht.le) hN i2]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖seriesDiscr f c N*(N:ℂ)^(-s)‖ +
       ‖s*discrTail (seriesDiscr f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s) +
            s*discrTail (seriesDiscr f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= Q9 _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-seriesDiscr f c N*(N:ℂ)^(-s)‖ +
            ‖s*discrTail (seriesDiscr f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (Qn _ _) Q2
       _ ≤ _:= by
         have d2:= Q9 (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscr f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) b4) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma regularSeries_norm_small_power {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have n5:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (λ n ↦ Ql n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D w7 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have ja:B ≤ (N:ℝ):= ZP B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans ja)
 have qu:(N:ℝ) ≤ 2*B:= by
   have:= Z2 (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith
 have t8:= regularSeries_norm_cutoff w7 hf hc hD hb hε b7 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at ja; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= t8
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (QC N.cast_nonneg qu (by positivity)) n5.le
   _ = _:= by rw [QR (by norm_num) (by linarith:0 ≤ B)]; ring
def positiveCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):positiveCoeffs f 0 = 0:= by simp [positiveCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖positiveCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [positiveCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, positiveCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [positiveCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (positiveCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [positiveCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [seriesDiscr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖seriesDiscr (positiveCoeffs (λ _ ↦ 1)) 1 t‖ ≤ 1:= by
 simp only [seriesDiscr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have k5:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Q4 k5))]
 have:= Q3 t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= positiveCoeffs (λ n ↦ χ (n:ZMod q))
 have g0:AnalyticOnNhd ℂ (regularSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (Qx.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (λ t _ ↦ discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   λ s _ ↦ (differentiable_LFunction hχ).analyticAt s
 have he:regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(Qx.tendsto (2:ℂ)).eventually (Zh (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (λ t _ ↦ discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact g0.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma LFunction_norm_small_power {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε b7
 refine ⟨K,hK,λ q _ χ hχ s hs ↦ ?_⟩
 have he:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 rw [regularSeries_char_eq hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma regularSeries_deriv_norm_small_power {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖seriesDiscr f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (regularSeries f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_norm_small_power hε b7
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D w7 hf hc hD hb s hs
 have gq:0 < ε/2:= by positivity
 have i3 (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= QB (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (regularSeries f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [Z8 _ gq.ne']
   intro z hz
   exact (regularSeries_diffAt hD (λ t ht ↦ hb t ht.le) (by
     have:= i3 z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have kj   (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖regularSeries f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have g1:= Metric.mem_sphere.mp hz
   have mh:= i3 z g1.le
   have a3:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using Qn (z-s) s
     rw [g1] at this
     nlinarith [norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D w7 hf hc hD hb z mh
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (QC (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:= by rw [QR (by positivity) (by positivity)]; ring
 have q0:= Zf gq hd kj
 convert q0 using 1
 ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma power_series_tail_bound {a:ℕ → ℝ} {M r z:ℝ} (_hM:0 ≤ M)
   (hr:0 < r) (hz:0 ≤ z) (u2:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):= by
 have hρ:0 ≤ z/r:= Qv hz hr.le
 have q8:z/r < 1:= (XM hr).mpr u2
 have hg:= (ZN hρ q8).mul_left (M*(z/r)^N)
 have a4 (n:ℕ):‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,Qh (Qy hz _)]
   calc
     _ ≤ (M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (Qy hz _)
     _ = M*(z/r)^(n+N):= by rw [div_pow]; ring
     _ = _:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) a4
 calc
   _ = ‖∑' n:ℕ, a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _ ≤ ∑' n:ℕ, ‖a (n+N)*z^(n+N)‖:= Xi hn
   _ ≤ ∑' n:ℕ, (M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum a4 hg
   _ = _:= by rw [Xa,tsum_geometric_of_lt_one hρ q8]; rfl
lemma residue_lower_bound_of_taylor {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0 ≤ M) (hr:0 < r) (hz:1 < z) (u2:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (q2:1-R ≤ a 0)
   (ha:∀ n, -R ≤ a n) (hN:1 ≤ N)
   (u4:(∑' n:ℕ, a n*z^n) ≤ R/(z-1))
   (d0:M*(z/r)^N/(1-z/r) ≤ 1/2) :
   (z-1)/2 ≤ R*z^N:= by
 have fw:∀ n, (if n=0 then 1 else (0:ℝ))-R*z^n ≤ a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using q2
   · simp only [hn,↓reduceIte,zero_sub]
     nlinarith [mulRight_le (ha n) (Qy (zero_lt_one.trans hz).le n)]
 have b2:= Qf (s:= range N) (λ n _ ↦ fw n)
 have a9:(∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1:= by simp [show 0 < N by omega]
 rw [sum_sub_distrib,a9,←mul_sum] at b2
 have o5:= power_series_tail_bound hM hr (zero_lt_one.trans hz).le u2 hb N
 have ht:-(1/2:ℝ) ≤ ∑' n:ℕ, a (n+N)*z^(n+N):= by
   have:= (QV.mp (o5.trans d0)).1
   linarith
 have hs:Summable (λ n:ℕ ↦ a n*z^n):= by
   have hρ:0 ≤ z/r:= by positivity
   have q8:z/r < 1:= (XM hr).mpr u2
   apply ((ZN hρ q8).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,Qh (Qy (zero_lt_one.trans hz).le _)]
   calc
     _ ≤ (M/r^n)*z^n:= mulRight_le (hb _) (Qy (zero_lt_one.trans hz).le _)
     _ = M*(z/r)^n:= by rw [Z4,div_pow]; ring
 have r8:= hs.sum_add_tsum_nat_add N
 have hm:1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n):= by linarith
 have d3:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have w4:R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N:= by
   rw [mul_assoc R, d3]
   ring
 rw [w4] at hv
 linarith
def signedTaylorCoeff (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma signedTaylorCoeff_hasSum {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (λ n ↦ signedTaylorCoeff H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have e7:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf e7).map Complex.reCLM Qx
 change HasSum (λ n ↦ ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [signedTaylorCoeff]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have e6:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [e6]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma signedTaylorCoeff_norm_bound {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |signedTaylorCoeff H n| ≤ M/r^n:= by
 have q0:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have rr:(n.factorial:ℝ) ≠ 0:= by positivity
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp [norm_pow]
   _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _ = _:= by field_simp
lemma signedTaylorCoeff_pole (R:ℝ) (n:ℕ) :
   signedTaylorCoeff (λ s:ℂ ↦ (R:ℂ)/(s-1)) n = R:= by
 unfold signedTaylorCoeff
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (λ s:ℂ ↦ (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ) ≠ 0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n = 1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R:= by
   calc
     _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _ = _:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma signedTaylorCoeff_sub {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   signedTaylorCoeff (λ s ↦ F s-G s) n = signedTaylorCoeff F n-signedTaylorCoeff G n:= by
 unfold signedTaylorCoeff
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (λ s ↦ F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma signedTaylorCoeff_LSeries_nonneg {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0 ≤ signedTaylorCoeff (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ) ≤ (n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold signedTaylorCoeff
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using Qc hf hr
open scoped ComplexOrder in
lemma LSeries_two_re_ge_one {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (x4:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (λ n _ ↦ LSeries.term_nonneg (ha n) 2)
 have f1:LSeries.term a 2 1 = a 1:= by simp
 rw [f1] at hl
 exact (Complex.le_def.mp (x4.trans hl)).1
open scoped ComplexOrder in
lemma signedTaylorCoeff_regular_nonneg {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n, 0 ≤ a n) (x4:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ signedTaylorCoeff H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (λ s:ℂ ↦ (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= LSeries_two_re_ge_one ha x4 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold signedTaylorCoeff
   rw [he.iteratedDeriv_eq]
   change -R ≤ signedTaylorCoeff (λ s ↦ LSeries a s-(R:ℂ)/(s-1)) n
   rw [signedTaylorCoeff_sub hL hP,signedTaylorCoeff_pole]
   linarith [signedTaylorCoeff_LSeries_nonneg ha hc n]
lemma residue_poly_lower {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0 ≤ A) (hQ:2 ≤ Q) (iv:12*A ≤ Q)
   (hz:1 < z) (m7:z ≤ 5/4) (so:60*(z-1) ≤ ε)
   (hb:∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
   (q2:1-R ≤ a 0) (ha:∀ n, -R ≤ a n)
   (hv:(∑' n:ℕ, a n*z^n) ≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε) ≤ R:= by
 have i7:0 < Q:= by linarith
 have ef:1 ≤ Q:= by linarith
 have fq:0 < realLog Q:= log_posR (by linarith)
 have r0:0 < z:= by linarith
 have fo:0 < realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have ko:60*realLog Q ≤ (N:ℝ):= ZP _
 have kp:(N:ℝ) < 60*realLog Q+1:= Z2 (by positivity)
 have hN:1 ≤ N:= by
   have:0 < (N:ℝ):= lt_of_lt_of_le (by positivity) ko
   exact_mod_cast (show 1 ≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0 ≤ z/(3/2):= by positivity
 have q8:z/(3/2) ≤ 5/6:= by linarith
 have fn:realLog (5/6:ℝ) ≤ -(1/6:ℝ):= by
   have:= ZV (by norm_num:(0:ℝ) < 5/6)
   linarith
 have dl:(z/(3/2))^N     ≤ Q^(-10:ℝ):= by
   calc
     _ ≤ (5/6:ℝ)^N:= pow_le_pow_left₀ hρ q8 N
     _ = Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,Zg (by norm_num:(0:ℝ) < 5/6)]
     _ ≤ Real.exp (realLog Q*(-10)):= by
       apply Xv.mpr
       have qv:(0:ℝ) ≤ N:= Qe N
       nlinarith [mulRight_le fn qv]
     _ = _:= (Zg i7 _).symm
 have d0:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))    ≤ 1/2:= by
   have b5:0 < 1-z/(3/2):= by linarith
   have a6:Q^4*Q^(-10:ℝ)   ≤ Q⁻¹:= by
     calc
       _ = Q^(-6:ℝ):= by
         rw [←rpow_natCast,←Qq i7]
         norm_num
       _ ≤ Q^(-1:ℝ):= Qa ef (by norm_num)
       _ = Q⁻¹:= XZ Q
   have hp:(A*Q^4)*(z/(3/2))^N ≤ A/Q:= by
     calc
       _ ≤ (A*Q^4)*Q^(-10:ℝ):= mulLeft_le dl (by positivity)
       _ ≤ A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le a6 hA
       _ = _:= by rw [div_eq_mul_inv]
   have ui:A/Q ≤ 1/12:= (div_le_iff₀ i7).mpr (by linarith)
   apply (div_le_iff₀ b5).mpr
   nlinarith
 have jl:= residue_lower_bound_of_taylor (by positivity:(0:ℝ) ≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb q2 ha hN hv d0
 have ez:z^N    ≤ z*Q^ε:= by
   have cv:60*realLog z ≤ ε:= by
     have:= ZV r0
     linarith
   calc
     _ = Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,Zg r0]
     _ ≤ Real.exp (realLog z+(realLog Q)*ε):= by
       apply Xv.mpr
       have h1:= mulLeft_le kp.le fo.le
       have h2:= mulLeft_le cv fq.le
       nlinarith
     _ = _:= by rw [Real.exp_add,Real.exp_log r0,Zg i7]
 have hR:0 ≤ R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos r0 N)
   linarith
 have rm:(z-1)/2 ≤ R*(z*Q^ε):= jl.trans (mulLeft_le ez hR)
 rw [Q5 i7.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (Qr i7 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zetaRegular:ℂ → ℂ :=
 regularSeries (positiveCoeffs (λ _ ↦ 1)) 1
lemma zetaRegular_diffAt {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ zetaRegular s :=
 regularSeries_diffAt Qm (λ _ ht ↦ discr_const_bound ht.le) hs
lemma zetaRegular_eq_of_one_lt_re {s:ℂ} (hs:1 < s.re) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 rw [zetaRegular,regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (by simp))
   Qm (λ _ ht ↦ discr_const_bound ht.le) hs,LSeries_positiveCoeffs]
 rw [show (λ _:ℕ ↦ (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma poleRemovedZeta_eq {s:ℂ} (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*zetaRegular s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re} :=
   λ z _ ↦ (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (λ s:ℂ ↦ (s-1)*zetaRegular s+1) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (Qx.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zetaRegular_diffAt hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     λ s:ℂ ↦ (s-1)*zetaRegular s+1:= by
   filter_upwards [(Qx.tendsto (2:ℂ)).eventually
     (Zh (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have m7:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,Q8 m7,
     LFunctionTrivChar,LFunction_modOne_eq,
     zetaRegular_eq_of_one_lt_re hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zetaRegular_eq {s:ℂ} (hs:0 < s.re) (c4:s ≠ 1) :
   zetaRegular s = riemannZeta s-1/(s-1):= by
 have h:= poleRemovedZeta_eq hs
 rw [LFunctionTrivChar₁,Q8 c4,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1 ≠ 0:= ZL.mpr c4
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖seriesDiscr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (seriesDiscr f c) 1 s‖:= Qn _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma closedBall_two_re_norm {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= QB ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using Qn (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zetaRegular_norm_le_seventeen {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖zetaRegular s‖ ≤ 17:= by
 obtain ⟨i3,a3⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have h:= regularSeries_norm_simple Qm (λ _ ht ↦ discr_const_bound ht.le) hp
 change ‖zetaRegular s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma LFunction_norm_poly {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨i3,a3⟩:= closedBall_two_re_norm hs
 have hp:0 < s.re:= by linarith
 have hb:= regularSeries_norm_simple (by positivity:(0:ℝ) ≤ q+1)
   (λ t _ ↦ discr_char_bound hχ t) hp
 rw [regularSeries_char_eq hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [Qe (α:=ℝ) q]
def regularizedZetaProduct (P:ℂ → ℂ) (s:ℂ):ℂ :=
 zetaRegular s*P s+dslope P 1 s
lemma regularizedZetaProduct_diffOn {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (regularizedZetaProduct P) {s:ℂ | 0 < s.re}:= by
 have hs:{s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
   (Qx.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zetaRegular {s:ℂ | 0 < s.re} :=
   λ s hs ↦ (zetaRegular_diffAt hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma regularizedZetaProduct_eq {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (c4:s ≠ 1) :
   regularizedZetaProduct P s = riemannZeta s*P s-P 1/(s-1):= by
 rw [regularizedZetaProduct,zetaRegular_eq hs c4,dslope_of_ne P c4,slope_def_field]
 ring
lemma regularizedZetaProduct_bound {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (regularizedZetaProduct P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖regularizedZetaProduct P s‖ ≤ 21*B:= by
 have s8 (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (closedBall_two_re_norm hs).1
   linarith
 have q0 (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have a8:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have g1:= dist_triangle z s (2:ℂ)
     have sp:= mem_closedBall.mp hz
     have v1:= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have d7:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [Z8 _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (λ z hz ↦ s8 z (a8 hz))
   have h:= Zf (by norm_num:(0:ℝ) < 1/4)
     d7 (λ z hz ↦ hb z (a8 (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have h4:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have bk      (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases c4:s = 1
   · subst s
     simpa only [dslope_same] using q0 1 h4
   · rw [dslope_of_ne P c4,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (λ   z hz ↦  (hP z (s8 z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((Qx.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (s8 z (closedBall_subset_closedBall (by norm_num) hz)))) q0 h4 hs
     exact (div_le_iff₀ (QX.mpr (ZL.mpr c4))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [Z8 _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (regularizedZetaProduct_diffOn hP).mono
     (λ z hz ↦ s8 z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have v1:= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖zetaRegular s*P s‖+‖dslope P 1 s‖:= Qn _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact zetaRegular_norm_le_seventeen v1; exact hb s v1; exact bk s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma PrimePowerEq.refl (p:ℕ) (f:ArithmeticFunction ℂ):PrimePowerEq p f f:= λ _ ↦ rfl
lemma PrimePowerEq.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:PrimePowerEq p f f') (hg:PrimePowerEq p g g'):PrimePowerEq p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,ml⟩:= (Wb hp).mp (Qt.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,mj⟩:= (Wb hp).mp (Qt.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [ml,mj,hf,hg]
lemma primePower_zeta {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma primePower_one {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   have hn:p^(k+1) ≠ 1:= by
     have h:1 < p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma primePower_char {q p:ℕ} (χ:DirChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma arith_convolution_nonneg {f g:ArithmeticFunction ℂ}
   (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (λ x _ ↦ Qc (hf x.1) (hg x.2))
def biquadCoeffs {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma biquadCoeffs_multiplicative {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   (biquadCoeffs χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma biquadCoeffs_comm {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   biquadCoeffs χ ψ = biquadCoeffs ψ χ:= by
 unfold biquadCoeffs
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma biquad_prime_zero {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   PrimePowerEq p (biquadCoeffs χ ψ) ψ.zetaMul:= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [primePower_char χ hp, hχ,primePower_one hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [Zi,primePower_char χ hp,primePower_char ψ hp,
     hχ,←mul_pow,zero_mul,primePower_one hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,biquadCoeffs,zetaMul] using h
lemma biquad_prime_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:PrimePowerEq p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [primePower_char χ hp,hχ,one_pow,primePower_zeta hp]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [Zi,primePower_char χ hp,hχ,one_pow,one_mul]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquad_prime_neg_one {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   PrimePowerEq p (biquadCoeffs χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [primePower_char ψ hp,primePower_char χ hp,hχ,hψ]
 have hh:PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [Zi,primePower_char χ hp,primePower_char ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,primePower_zeta hp]
 have h:= ((PrimePowerEq.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,biquadCoeffs] using h
lemma biquadCoeffs_nonneg {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0 ≤ biquadCoeffs χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0 ≤ biquadCoeffs χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [biquad_prime_zero χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [biquad_prime_one χ ψ hp h1 k]
     exact arith_convolution_nonneg (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|cu
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_zero ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [biquadCoeffs_comm χ ψ,biquad_prime_one ψ χ hp h1 k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [biquad_prime_neg_one χ ψ hp hm cu k]
       exact arith_convolution_nonneg (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(biquadCoeffs_multiplicative χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     QF (λ p a5 ↦ hp p (prime_of_mem_primeFactors a5) _)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma quad_char_im {q:ℕ} {χ:DirChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma regularSeries_im_zero {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
   (hb:∀ t, 1<t → ‖seriesDiscr f c t‖ ≤ D) {x:ℝ} (hx:0<x) :
   (regularSeries f c x).im=0:= by
 have hi:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(discrTail (seriesDiscr f c) 1 x).im=0:= by
   unfold discrTail
   change RCLike.im (∫ t in Ioi (1:ℝ), seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (seriesDiscr f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(seriesDiscr f c t).im=0:= by simp [seriesDiscr,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [regularSeries,mul_im,hc,he]
lemma quad_LFunction_im {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) (c0:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←regularSeries_char_eq hχ hx]
 apply regularSeries_im_zero _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (λ t _ ↦ discr_char_bound hχ t) hx
 intro n
 simp only [positiveCoeffs]
 split_ifs <;> simp [quad_char_im c0]
lemma LSeries_char_summ {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (λ h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma LSeries_char_eq {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (λ n:ℕ ↦ χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma LSeries_zeta_complex_eq {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma LSeries_zetaMul_eq {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (LSeries_char_summ χ hs),LSeries_char_eq χ hs,LSeries_zeta_complex_eq hs]
open scoped ComplexOrder in
lemma quad_LFunction_re_pos_of_one_lt {q:ℕ} [NeZero q]
   {χ:DirChar q} (c0:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg c0)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [LSeries_zetaMul_eq χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (λ h ↦ (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma quad_LFunction_re_pos_one {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) (c0:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (λ x:ℝ ↦ (χ.LFunction x).re) :=
   Qx.comp                    ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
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
lemma quad_LFunction_re_pos_of_no_root {q:ℕ} [NeZero q]
   {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β:ℝ} (hβ:0<β) (i0:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (λ x:ℝ ↦ (χ.LFunction x).re) :=
   Qx.comp                    ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,mm⟩:= intermediate_value_Icc i0 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(quad_LFunction_re_pos_one hχ c0).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using mm
 · simpa using quad_LFunction_im hχ c0 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def productChar {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r):DirChar (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma changeLevel_natCast {q m:ℕ} (χ:DirChar q) (ch:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel ch (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd ch (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast ch] at h
 exact h
lemma productChar_apply {q r n:ℕ} (χ:DirChar q)
   (ψ:DirChar r):productChar χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [productChar,MulChar.mul_apply,changeLevel_natCast _ _ hn]
 · rw [XG _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= λ hr ↦ hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma productChar_quad {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (productChar χ ψ)^2=1:= by
 simp [productChar,mul_pow,←map_pow,hχ,hψ]
lemma productChar_ne_one_of_levels_ne {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (o1:ψ^2=1) (aa:q≠r) :
   productChar χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,o1,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact aa hc
lemma productChar_toArithFunction {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r) :
   toArithmeticFunction (productChar χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [Zi]
   simp [toArithmeticFunction,hn,productChar_apply]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zeta_product_residue_lower {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (iv:12*A≤Q) (rh:21*B≤A*Q^4)
   (hβ:3/4≤β) (i0:β<1) (q9:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (x4:1≤a 1) (qa:LSeries.abscissaOfAbsConv a≤1)
   (pz:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (u4:(riemannZeta β*P β).re≤0) (t1:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= regularizedZetaProduct P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [t1]
 obtain ⟨hf,a4⟩:= regularizedZetaProduct_bound hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] λ s ↦ LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(Qx.tendsto (2:ℂ)).eventually
     (Zh (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have c4:s≠1:= by intro h; simp [h] at hs
   rw [show H s=regularizedZetaProduct P s from rfl,regularizedZetaProduct_eq (by linarith) c4,
     ←pz s hs,hR]
   simp only [ofReal_re]
 have py:LSeries.abscissaOfAbsConv a<(2:ℝ):= qa.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨q2,ip⟩:= signedTaylorCoeff_regular_nonneg ha x4 py he
 have hz:1<2-β:= by linarith
 have r0:0<2-β:= by linarith
 have u2:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, signedTaylorCoeff H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(signedTaylorCoeff_hasSum hf.differentiableOn (by rwa [Qo r0])).tsum_eq]
   have br:0<β:= by linarith
   have x8:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (regularizedZetaProduct P β).re≤_
   rw [regularizedZetaProduct_eq br x8,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have w4:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [w4,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left u4
 have hn (n:ℕ):|signedTaylorCoeff H n|≤(A*Q^4)/(3/2)^n:= by
   apply (signedTaylorCoeff_norm_bound (by norm_num:(0:ℝ)<3/2) hf
     (λ s hs ↦ (a4 s (Metric.sphere_subset_closedBall hs)).trans rh) n)
 have hr:= residue_poly_lower (ε:=ε) hA hQ iv hz (by linarith) (by linarith) hn
   (by simpa [signedTaylorCoeff] using q2) ip hv
 convert hr using 1
 congr 2
 ring
lemma zeta_re_neg_near_one {β:ℝ} (hβ:99/100≤β) (i0:β<1) :
   (riemannZeta β).re<0:= by
 have br:0<β:= by linarith
 have x8:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have e7:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,XN (by linarith:β-2<0)]
   linarith
 have hb:= (QB (zetaRegular β)).trans (zetaRegular_norm_le_seventeen e7)
 rw [zetaRegular_eq br x8,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma LSeries_zeta_complex_summ {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma biquadCoeffs_summ {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (biquadCoeffs χ ψ) s:= by
 rw [biquadCoeffs,←productChar_toArithFunction]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (LSeries_zeta_complex_summ hs) (LSeries_char_summ χ hs))
     (LSeries_char_summ ψ hs)) (LSeries_char_summ (productChar χ ψ) hs)
lemma LSeries_biquad_eq {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeries (biquadCoeffs χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s):= by
 have hz:= LSeries_zeta_complex_summ hs
 have hχ:= LSeries_char_summ χ hs
 have hψ:= LSeries_char_summ ψ hs
 have hp:= LSeries_char_summ (productChar χ ψ) hs
 rw [biquadCoeffs,←productChar_toArithFunction,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,LSeries_zeta_complex_eq hs,
   LSeries_char_eq χ hs,LSeries_char_eq ψ hs,
   LSeries_char_eq (productChar χ ψ) hs]
 ring
lemma quad_residue_lower_of_no_root {q:ℕ} [NeZero q]
   {χ:DirChar q} (hχ:χ≠1) (c0:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (i0:β<1) (q9:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have a6:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,quad_LFunction_im hχ c0 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zeta_re_neg_near_one hβ i0).le
     (quad_LFunction_re_pos_of_no_root hχ c0 (by linarith) i0.le hz).le
 apply le_trans _ (QB _)
 apply zeta_product_residue_lower (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (λ s hs ↦ LFunction_norm_poly hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) i0 q9
   (zetaMul_nonneg c0)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (λ s hs ↦ χ.LSeriesSummable_zetaMul hs))
   (λ s hs ↦ LSeries_zetaMul_eq χ hs) hv
   (by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one)
lemma biquad_norm_bound {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:productChar χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(productChar χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have m8:(0:ℝ)≤q:= Qe q
 have nk:(0:ℝ)≤r:= Qe r
 have a5:= LFunction_norm_poly hp hs
 simp only [cast_mul] at a5
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact LFunction_norm_poly hχ hs
     · exact LFunction_norm_poly hψ hs
   _ ≤ _:= by nlinarith [Qc m8 nk]
lemma biquad_residue_lower_of_root {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ≠1) (c0:χ^2=1) (hψ:ψ≠1) (o1:ψ^2=1)
   (hp:productChar ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (i0:β<1) (q9:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (g8:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖:= by
 let P:= λ s ↦ ψ.LFunction s*χ.LFunction s*(productChar ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have a6:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= λ s hs ↦ biquad_norm_bound hψ hχ hp hs
 have oo:(ψ.LFunction 1).im=0:= by simpa using quad_LFunction_im hψ o1 (x:=1) zero_lt_one
 have oq:(χ.LFunction 1).im=0:= by simpa using quad_LFunction_im hχ c0 (x:=1) zero_lt_one
 have p4:((productChar ψ χ).LFunction 1).im=0:= by
   simpa using quad_LFunction_im hp (productChar_quad o1 c0) (x:=1) zero_lt_one
 have t1:(P 1).im=0:= by simp [P,mul_im,oo,oq,p4]
 have hR:= zeta_product_residue_lower (P:=P) (a:=biquadCoeffs ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) g8 hq
   (by nlinarith [mulLeft_le a6 (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ i0 q9 (biquadCoeffs_nonneg o1 c0)
   (by simp only [(biquadCoeffs_multiplicative ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (λ s hs ↦ biquadCoeffs_summ ψ χ hs))
   (λ s hs ↦ LSeries_biquad_eq ψ χ hs) (by simp [P,hz]) t1
 have:= hR.trans (QB (P 1))
 simpa only [P,norm_mul] using this
lemma quad_siegel_eventual {ε:ℝ} (hε:0<ε) (b7:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have gr:99/100≤β₀:= by dsimp [β₀]; linarith
 have je:β₀<1:= by dsimp [β₀]; linarith
 by_cases aq:∃ r:ℕ, ∃ ψ:DirChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,bp,hψ,o1,β,z5,a9⟩:= aq
   have i0:β<1:= lt_of_le_of_ne z5.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using a9)
   have hβ:99/100≤β:= gr.trans z5.1
   have q9:60*(1-β)≤ε/2:= by dsimp [β₀] at z5; linarith [z5.1]
   obtain ⟨K,hK,j2⟩:= LFunction_norm_small_power (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (QX.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (Qr hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ o2 hχ c0 hq
   have g8:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= Qe r; linarith
   have aa:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:productChar ψ χ≠1 :=
     productChar_ne_one_of_levels_ne bp o2 c0 aa
   have hl:= biquad_residue_lower_of_root hχ c0 hψ o1 hp
     (by linarith) i0 q9 ((le_max_left _ _).trans hq) g8 a9
   have hb:= j2 ((r+1)*q) (productChar ψ χ) hp 1 (by simp; linarith)
   have i7:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have rs:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [Qe (α:=ℝ) q,Qe (α:=ℝ) r]
   have n3:‖(productChar  ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply QC (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [QR hD.le i7.le]; ring
   have bv:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(productChar ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have f5:= hl.trans bv
   have qp:0<((q:ℝ)+1)^(ε/2):= Qr i7 _
   have k2:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←Qq i7]; congr 1; ring
   have dg:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))     ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,k2]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_assoc,mul_left_comm,mul_comm] using f5
   exact (mul_le_mul_iff_left₀ qp).mp ((mul_le_mul_iff_right₀ hU).mp dg)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ o2 hχ c0 fj
   apply quad_residue_lower_of_no_root hχ c0 gr je
     (by dsimp [β₀]; linarith) fj
   intro x hx hz
   apply aq
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,o2,hχ,c0,x,hx,hz⟩
lemma finite_positive_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ, 0<c ∧ ∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,x2⟩:= ih (λ i hi ↦ hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (x2 i hi)
lemma LFunction_one_finite_lower (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,λ q _ χ hq _ ↦ (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,x2⟩:= ih
   obtain ⟨d,hd,x0⟩:= finite_positive_lower
     ((univF:Finset (DirChar (N+1))).filter (·≠1))
     (λ   χ ↦  ‖χ.LFunction 1‖) (λ   χ hχ ↦
       QX.mpr (LFunction_apply_one_ne_zero (Qb.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (x0 χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (x2 q χ hq hχ)
lemma quad_siegel {ε:ℝ} (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,x2⟩:= quad_siegel_eventual hε b7
 obtain ⟨d,hd,x0⟩:= LFunction_one_finite_lower ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ j4 hχ c0
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (Ql (by positivity) _)).trans
     (x2 q χ j4 hχ c0 hq)
 · have nm:q≤⌈Q₀⌉₊:= by
     have:= ZP Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= Qe (α:=ℝ) q; linarith) (by linarith)
   exact (Q0 (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (x0 q χ nm hχ))
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma periodic_sum_norm_le_mul {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _ ≤ ∑ n∈range N,‖f n‖:= Q6 _ _
       _ ≤ ∑ _n∈range N,D:= Qf (λ n _ ↦ hb n)
       _ = N*D:= by simp
       _ ≤ q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= ZC (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def charMean {q:ℕ} (χ:DirChar q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma charMean_norm_le {q:ℕ} [NeZero q] (χ:DirChar q) :
   ‖charMean χ‖≤1:= by
 rw [charMean,norm_div,Complex.norm_natCast]
 apply (QZ (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= Q6 _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= Qf (λ n _ ↦ χ.norm_le_one _)
   _ = q:= by simp
lemma charMean_eq_zero {q:ℕ} [NeZero q] {χ:DirChar q} (hχ:χ≠1) :
   charMean χ=0:= by simp [charMean,char_sum_range_zero hχ]
lemma discr_charMean_bound {q:ℕ} [NeZero q] (χ:DirChar q)
   {t:ℝ} (ht:1≤t) :
   ‖seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) t‖≤2*q+3:= by
 let c:= charMean χ
 have hc:‖c‖≤1:= charMean_norm_le χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (Q9 _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,charMean]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have k5:0≤t:= by linarith
 have e1:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (Q4 k5))]
   have:= Q3 t
   linarith
 have c3:seriesDiscr (positiveCoeffs (λ n ↦ χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [seriesDiscr,sum_positiveCoeffs,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [c3]
 calc
   _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (Qn _ _).trans (add_le_add (Q9 _ _) Q2)
   _ ≤ (q:ℝ)*2+2+1:= by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc e1 (norm_nonneg _) Qm).trans_eq (by ring)
   _ = _:= by ring
lemma LFunction_regularSeries_charMean {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ) s+
     charMean χ/(s-1):= by
 rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (λ t ht ↦ discr_charMean_bound χ ht.le) hs,
   sub_add_cancel,LSeries_positiveCoeffs,←χ.LFunction_eq_LSeries hs]
lemma LFunction_deriv_norm_small_power {ε:ℝ} (hε:0<ε) (b7:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= regularSeries_deriv_norm_small_power hε b7
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(Qx.tendsto s).eventually (Zh (by linarith:0<s.re))] with z hz
   exact regularSeries_char_eq hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (positiveCoeffs_zero _) (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _))
   (by simp) (by positivity) (λ t _ ↦ discr_char_bound hχ t) s hs
 convert hb using 1
 congr 3
 ring
def charRegular {q:ℕ} (χ:DirChar q):ℂ → ℂ :=
 regularSeries (positiveCoeffs (λ n ↦ χ (n:ZMod q))) (charMean χ)
lemma char_line_bounds {ε:ℝ} (hε:0<ε) (b7:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖charRegular χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,n5,h₀⟩:= regularSeries_norm_small_power hε b7
 obtain ⟨K₁,en,h₁⟩:= LFunction_deriv_norm_small_power hε b7
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have k6:0≤K₀*8^(2*ε):= by positivity
 have tc:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= Qe q
 have ht:0≤|t|:= Qg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (charMean χ) (2*q+3) (positiveCoeffs_zero _)
     (positiveCoeffs_norm_le (λ n ↦ χ.norm_le_one _)) (charMean_norm_le χ)
     (by positivity) (λ t ht ↦ discr_charMean_bound χ ht) s (by linarith)
   change ‖charRegular χ s‖≤_ at hb
   have n3:(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [Qc (show (0:ℝ)≤2*q+4 by positivity) (QA.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (QC (by positivity) n3 he) n5.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [QR (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith)
   have n3:(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [Qc (show (0:ℝ)≤q+2 by positivity) (QA.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (QC (by positivity) n3 he) en.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [QR (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
lemma line_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (me:‖z‖+2≤4*(|t|+2)) (mq:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply QH (s:=S) (λ z _ ↦ hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma three_four_one_lower {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have iz:0<D:= by linarith
 have uf:0<E:= by linarith
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have d6:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have a5:(1:ℝ)≤D^7*E:= Qp hp hE
   dsimp [δ]
   apply (QZ (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! ip
 have hb:a+D*δ≤2*D*δ:= by linarith
 have hh:= h δ hδ d6
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma line_sample_norm {δ t u:ℝ} (hδ:0≤δ) (d6:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Z7 ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [Qh (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [Qg t]
lemma LFunction_norm_le_regular_add_pole {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖charRegular χ s‖+1/‖s-1‖:= by
 rw [LFunction_regularSeries_charMean χ hs]
 apply (Qn _ _).trans
 dsimp [charRegular]
 apply add_le_add Q2
 rw [norm_div]
 exact divRight_le (charMean_norm_le χ) (norm_nonneg _)
lemma charRegular_eq_nonprincipal {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):charRegular χ s=χ.LFunction s:= by
 rw [charRegular,charMean_eq_zero hχ,regularSeries_char_eq hχ hs]
lemma nonprincipal_line_lower_aux {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (ca:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have g9:0<K:= by linarith
 have s1:0<P:= by linarith
 have tt:0<K+K/c:= by positivity
 have ax:1≤K*P:= Qp hK hP
 have c5:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Qm (by linarith [Qg t])
 have n1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [Qg t]
 by_cases b4:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have d7:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) n1 c5
   have a3:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [a3] at d7
   have pc:‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= d7
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le b4.2 (by positivity)
       _ = _:= by field_simp
   have m3:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have d2:= Qn (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at d2
     have he:c/P=2*(c/(2*P)):= by ring
     have jk:= ca b4.1
     rw [he] at jk
     linarith
   have eh:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) s1 eh
     _ = c/(2*P):= by ring
     _ ≤ _:= m3
 · have qx:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction  (1+I*t)‖:= by
     apply three_four_one_lower (norm_nonneg _) ax
       (Qp (by linarith [div_pos g9 hc]) (one_le_pow₀ hP))
     intro δ hδ d6
     have sx:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have s9:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have o9:= line_sample_norm hδ.le d6 (t:=t) (u:=t) (by linarith [Qg t])
     have ck:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d6 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have b9:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using line_sample_norm hδ.le d6 (t:=t) (u:=0) (by simp)
       have f4:= hr (1:DirChar q) (1+δ) (by simp; linarith) hn
       have hp:= LFunction_norm_le_regular_add_pole (1:DirChar q)
         (s:=1+δ) (by simp; linarith)
       have b5:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,Qo hδ]
       rw [b5] at hp
       change ‖charL (1:DirChar q) (1+δ)‖≤_
       apply (hp.trans (add_le_add f4 Q2)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= Q0 (by positivity) d6
       field_simp
       nlinarith
     have uc:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= line_growth_lipschitz (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) o9 c5
       have b5:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qo hδ]
       rw [b5] at hl
       have ht:= Qn (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have ra:‖(χ^2).LFunction  (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases c0:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (λ ht ↦ b4 ⟨c0,ht⟩)
         have k5:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= LFunction_norm_le_regular_add_pole (χ^2) (s:=1+δ+2*I*t) (by rw [s9]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= QL ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have g0:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le Qm (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have o6:= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [Z4]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have f4:= hr (χ^2) (1+δ+2*I*t) (by rw [s9]; linarith) ck
         have ei:P≤P^2:= by nlinarith
         have h:= hp.trans (add_le_add f4 g0)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le ei g9.le) Q2
           _ = _:= by ring
       · have f4:= hr (χ^2) (1+δ+2*I*t) (by rw [s9]; linarith) ck
         rw [charRegular_eq_nonprincipal c0 (by rw [s9]; linarith)] at f4
         have ei:P≤P^2:= by nlinarith
         exact f4.trans (by nlinarith [mulLeft_le ei g9.le,div_pos g9 hc])
     have b1:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at b1
     exact b1.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= qx
lemma nonprincipal_line_lower {ε:ℝ} (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,j2⟩:= char_line_bounds (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,dp,be⟩:= quad_siegel (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min dp zero_lt_one
 have pg:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have g9:0<K:= by linarith
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ j4 hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith [Qe (α:=ℝ) q,Qg t]
 have d4:0<X:= by linarith
 have hP:1≤P:= Q7 hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have ca:χ^2=1  → c/P≤‖χ.LFunction 1‖:= by
   intro c0
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith [Qe (α:=ℝ) q,Qg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [Q5 d4.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (QM (by positivity) hq (by linarith))
         (Ql d4.le _) dp.le
     _ ≤ _:= be q χ j4 hχ c0
 have hh:= nonprincipal_line_lower_aux hχ hc pg hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (j2 q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (j2 q χ t).2 hχ s hs hn) ca
 have eh:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast d4.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [eh] at hh
 change d*X^(-ε)≤_
 simpa only [Q5 d4.le,div_eq_mul_inv] using hh
lemma char_interior_lower {q:ℕ} [NeZero q] (χ:DirChar q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (d6:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have ax:1≤K*P:= Qp hK hP
 have ks:0<K*P:= by linarith
 have hb (ψ:DirChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= LFunction_norm_le_regular_add_pole ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using QB ((1:ℂ)+δ+I*u-1)
   have f4:= hr ψ (1+δ+I*u) (by simp; linarith) (line_sample_norm hδ.le d6 hu)
   have g0:= divLeft_le Qm hδ hn
   apply (hp.trans (add_le_add f4 g0)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= Q0 ks.le d6
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:DirChar q) 0 (by simp)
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
lemma nonprincipal_strip_lower_aux {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d6:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have g9:0<K:= by linarith
 have s1:0<P:= by linarith
 by_cases h5:δ≤c/(2*K*P^2)
 · have c5:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Qm (by linarith [Qg t])
   have o9:= line_sample_norm hδ d6 (t:=t) (u:=t) (by linarith [Qg t])
   have p9:= line_growth_lipschitz (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) c5 o9
   have a3:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a3] at p9
   have x0:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply p9.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le h5 (by positivity)
       _ = _:= by field_simp
   have d2:= Qn (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at d2
   have bu:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ bu
   rw [XW]
   apply divLeft_le hc.le (by positivity)
   have q4:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have rd:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le q4 (show (0:ℝ)≤4*K^2 by positivity)]
 · have bq:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge h5)
   apply le_trans ?_ (char_interior_lower χ hK hP bq d6 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge h5) (by positivity)
lemma nonprincipal_strip_lower {ε:ℝ} (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= char_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= nonprincipal_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have g9:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ j4 hχ σ t hσ c2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith [Qe (α:=ℝ) q,Qg t]
 have d4:0<X:= by linarith
 have hP:1≤P:= Q7 hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have w1:c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ j4 hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q5 d4.le,div_eq_mul_inv] using hh
 have hb:= nonprincipal_strip_lower_aux hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg q ψ t).1 s hs hn)
   (λ s hs hn ↦ by simpa only [he] using (hg q χ t).2 hχ s hs hn) w1
 have q4:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast d4.le]; congr 1; norm_num
 rw [q4] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q5 d4.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zetaRegular_bounds {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zetaRegular s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,n5,h₀⟩:= regularSeries_norm_small_power hε b7
 obtain ⟨K₁,en,h₁⟩:= regularSeries_deriv_norm_small_power hε b7
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have j6:= h₀ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Qm (λ t ht ↦ discr_const_bound ht) s (by linarith)
 have g2:= h₁ _ 1 1 (positiveCoeffs_zero _) (positiveCoeffs_norm_le (by simp))
   (by simp) Qm (λ t ht ↦ discr_const_bound ht) s hs
 change ‖zetaRegular s‖ ≤ _ at j6
 change ‖deriv zetaRegular s‖ ≤ _ at g2
 norm_num only [one_add_one_eq_two] at j6 g2
 rw [QR (by norm_num) (by positivity)] at j6 g2
 constructor
 · apply j6.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [Qr (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply g2.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [Qr (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_deriv_eq_regular {s:ℂ} (hs:0 < s.re) (c4:s≠1) :
   deriv riemannZeta s = deriv zetaRegular s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] λ z ↦ zetaRegular z+1/(z-1):= by
   filter_upwards [(Qx.tendsto s).eventually (Zh hs),
     eventually_ne_nhds c4] with z hz m7
   rw [zetaRegular_eq hz m7,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (ZL.mpr c4)
 have hh:= (zetaRegular_diffAt hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma horizontal_growth_lipschitz {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re) (md:z.im=t) (mo:w.im=t)
   (me:‖z‖+2 ≤ 4*(|t|+2)) (mq:‖w‖+2 ≤ 4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply QH (s:=S) (λ z hz ↦ hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,mo⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,md⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zeta_high_line_bounds {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖charRegular ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,n5,h₀⟩:= char_line_bounds hε b7
 obtain ⟨K₁,en,h₁⟩:= zetaRegular_bounds hε b7
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have sm:0 < K₀:= by linarith
 have sk:0 < K₁:= by linarith
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= Q7 (by linarith [Qg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [QR (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs f6 hn
   have c4:s≠1:= by intro h; simp [h] at f6; rw [←f6] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have b5:1 ≤ ‖s-1‖:= by
     have h:= QL (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,f6] at h
     exact ht.trans h
   have g0:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ b5) (by positivity)
   rw [zeta_deriv_eq_regular (by linarith) c4]
   apply (Q9 _ _).trans
   have a3:= QC (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [QR (by norm_num) (by positivity)] at a3
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd g0
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma zeta_high_line_lower_aux {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖charRegular ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have g9:0 < K:= by linarith
 have s1:0 < P:= by linarith
 have ax:1 ≤ K*P:= Qp hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply three_four_one_lower (norm_nonneg _) ax (by linarith)
   intro δ hδ d6
   have c5:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Qm (by linarith [Qg t])
   have o9:= line_sample_norm hδ.le d6 (t:=t) (u:=t) (by linarith [Qg t])
   have b9:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using line_sample_norm hδ.le d6 (t:=t) (u:=0) (by simp)
     have f4:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ) (by simp; linarith)
     have b5:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,Qo hδ]
     rw [b5] at hp
     change ‖charL (1:DirChar 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add f4 Q2)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= Q0 (by positivity:0 ≤ K*P) d6
     field_simp
     nlinarith
   have b3:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (f6:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at f6
       rw [←f6] at ht
       norm_num at ht
     have hl:= horizontal_growth_lipschitz hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) o9 c5
     have b5:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,Qo hδ]
     rw [b5] at hl
     have hh:= Qn (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have ra:‖riemannZeta  (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         line_sample_norm hδ.le d6 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= LFunction_norm_le_regular_add_pole (1:DirChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have f4:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have b5:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= QL ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have g0:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ b5 (norm_nonneg _)
     linarith
   have b1:= (1:DirChar 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at b1
   have sj:‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using b9
   exact b1.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zeta_high_line_lower {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 have g9:0 < K:= by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= Q7 (by linarith [Qg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= zeta_high_line_lower_aux ht hK hP
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f6 hn ↦ by simpa only [he] using (hg t ht).2 s hs f6 hn)
 have qt:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [qt] at hh
 simpa only [Q5 (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zeta_high_strip_lower_aux {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (d6:δ≤1)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖charRegular ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have g9:0<K:= by linarith
 have s1:0<P:= by linarith
 by_cases h5:δ≤c/(2*K*P^2)
 · have c5:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using line_sample_norm (t:=t) (u:=t) (δ:=0) Q2 Qm (by linarith [Qg t])
   have o9:= line_sample_norm hδ d6 (t:=t) (u:=t) (by linarith [Qg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (f6:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at f6
     rw [←f6] at ht
     norm_num at ht
   have p9:= horizontal_growth_lipschitz hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) c5 o9
   have a3:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,Qh hδ]
   rw [a3] at p9
   have x0:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply p9.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le h5 (by positivity)
       _ = _:= by field_simp
   have d2:= Qn (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at d2
   have bu:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ bu
   rw [XW]
   apply divLeft_le hc.le (by positivity)
   have q4:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have rd:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le q4 (show (0:ℝ)≤4*K^2 by positivity)]
 · have bq:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge h5)
   have ep:= char_interior_lower (1:DirChar 1) hK hP bq d6 hr
   rw [LFunction_modOne_eq] at ep
   apply le_trans ?_ ep
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge h5) (by positivity)
lemma zeta_high_strip_lower {ε:ℝ} (hε:0<ε) (b7:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= zeta_high_line_bounds (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= zeta_high_line_lower (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have g9:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ c2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith [Qg t]
 have d4:0<X:= by linarith
 have hP:1≤P:= Q7 hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have w1:c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Q5 d4.le,div_eq_mul_inv] using hh
 have hb:= zeta_high_strip_lower_aux ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (λ ψ s hs hn ↦ by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (λ s hs f6 hn ↦ by simpa only [he] using (hg t ht).2 s hs f6 hn) w1
 have q4:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast d4.le]; congr 1; norm_num
 rw [q4] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Q5 d4.le,div_eq_mul_inv] using hb
lemma principal_deriv_eq_regular {s:ℂ} (hs:0 < s.re) :
   deriv (poleRemovedL (1:DirChar 1)) s = zetaRegular s+(s-1)*deriv zetaRegular s:= by
 have he:poleRemovedL (1:DirChar 1) =ᶠ[𝓝 s] (λ z ↦ (z-1)*zetaRegular z+1):= by
   filter_upwards [(Qx.tendsto s).eventually (Zh hs)] with z hz
   simpa only [poleRemovedL,ite_true] using poleRemovedZeta_eq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zetaRegular_diffAt hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma principal_deriv_growth {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (poleRemovedL (1:DirChar 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= zetaRegular_bounds (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have g9:0 < K:= by linarith
 refine ⟨K,g9,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [principal_deriv_eq_regular (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using Q9 s 1
 calc
   _ ≤ ‖zetaRegular s‖+‖s-1‖*‖deriv zetaRegular s‖:= by
     apply (Qn _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma principal_strip_lower {ε:ℝ} (hε:0 < ε) (b7:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= by
 obtain ⟨c₀,dp,hl⟩:= zeta_high_strip_lower hε b7
 let F:= poleRemovedL (1:DirChar 1)
 let S:Set ℂ:= (λ p:ℝ×ℝ ↦ (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have e7 (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [QV,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,QV.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (λ z ↦ (F z)⁻¹) S:= by
   intro z hz
   exact (((poleRemovedL_diff 1).continuous.continuousAt).inv₀
     (poleRemovedL_ne_zero 1 ((e7 z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ c2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith [Qg t]
 have hP:1 ≤ (|t|+2)^ε:= Q7 hT hε.le
 by_cases ht:1 ≤ |t|
 · have m7:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,poleRemovedL,ite_true,LFunctionTrivChar₁,Q8 m7,
       LFunctionTrivChar,LFunction_modOne_eq]
   have a3:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= QL (z-1)
     simp [z] at hi
     linarith
   have f5:= hl σ t hσ c2 ht
   rw [Q5 (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at f5
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul a3 f5 (by positivity) (norm_nonneg _)
 · have z8:|t| ≤ 1:= le_of_not_ge ht
   have mg:z∈S:= (e7 z).mpr ⟨hz,by simpa [z] using c2,by simpa [z] using z8⟩
   have hb:= (hM z mg).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= QX.mpr (poleRemovedL_ne_zero 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have f5:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ f5
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _ = 1/D:= by ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def logRiesz (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma near_line_denominator {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r ≤ 1/4)
   (hw:w∈closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have i3:= QB (z-w)
 rw [sub_re,Zs] at i3
 have x9:3/4 ≤ w.re:= by linarith
 have o3:w≠0:= by intro h; simp [h] at x9; norm_num at x9
 have u3:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have cn:3/4 ≤ ‖w‖:= x9.trans (QB w)
 have tf:3/4 ≤ ‖w+1‖:= by
   have h:= QB (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:= by
   have ht:= Qn (z-w) w
   rw [sub_add_cancel,Zs] at ht
   linarith [QL z]
 have hb:|z.im| ≤ ‖w+1‖+r:= by
   have ht:= Qn (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,Zs] at ht
   have hi:= QL (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith
 have dw:|z.im|+2 ≤ 4*‖w‖:= by linarith
 have n3:|z.im|+2 ≤ 4*‖w+1‖:= by linarith
 refine ⟨o3,u3,?_⟩
 have hp:= mul_le_mul dw n3 (by positivity:0 ≤ |z.im|+2) (by positivity:0 ≤ 4*‖w‖)
 nlinarith
lemma logRiesz_local {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (r3:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (av:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (logRiesz f) (ball z r) ∧
     ∀ w∈closedBall z r,‖logRiesz f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have e7:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have d8 (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= QH
     (λ w hw ↦ (hf w hw).differentiableAt) hb (convex_closedBall z r) hw e7
   have g1:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,Zs] using hw
   have n2:= hd.trans (mulLeft_le g1 hM)
   have ht:= Qn (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have b8 (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact QX.mp ((by positivity:0 < m/2).trans_le (d8 w hw))
 refine ⟨b8,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [Z8 _ hr.ne']
   intro w hw
   obtain ⟨o3,u3,_⟩:= near_line_denominator hz r3 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (b8 w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero o3 u3)).differentiableWithinAt
 · intro w hw
   obtain ⟨o3,u3,b5⟩:= near_line_denominator hz r3 hw
   have a3:0 < ‖w‖*‖w+1‖:= mul_pos (QX.mpr o3) (QX.mpr u3)
   have j6:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (d8 w hw)).trans_eq
     ring
   have g2:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ a3 (by positivity)).mpr
     nlinarith
   simp only [logRiesz,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul j6 g2 (by positivity) (by positivity)
     _ = _:= by ring
lemma logRiesz_iteratedDeriv_bound {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (r3:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (av:M*r ≤ m/2) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= logRiesz_local hr r3 hm hM hz hf hb hl av
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (λ w hw ↦ hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma logRiesz_power_bound {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (i5:d ≤ 1/4) (x7:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (logRiesz f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have s1:0 < P:= by linarith
 have r3:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans i5
 have av:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le x7 hW.le) s1.le
     _ = _:= by ring
 have hh:= logRiesz_iteratedDeriv_bound n (by positivity:0 < d/P^2) r3
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl av
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma near_strip_geometry {σ t d P η:ℝ} (hσ:1 ≤ σ) (c2:σ ≤ 2)
   (hP:1 ≤ P) (hd:0 ≤ d) (i5:d ≤ 1/4) (tw:d ≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2):= by
 have hr:d/P^2 ≤ d:= div_le_self hd (one_le_pow₀ hP)
 have g1:‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have i3:= QB (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Zs] at i3
 have a3:= Qn (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at a3
 have nw:= Z7 ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,Qh (by linarith:0 ≤ σ)] at nw
 constructor <;> linarith [Qg t]
lemma nonprincipal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have b7:ε ≤ 1:= by
   dsimp [ε]
   apply (QZ (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= nonprincipal_strip_lower hε b7
 obtain ⟨K₀,n5,hb⟩:= LFunction_deriv_norm_small_power (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have i5:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dk:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have x7:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ j4 hχ σ t hσ c2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; nlinarith [Qe (α:=ℝ) q,Qg t]
 have d4:0 < X:= by linarith
 have hP:1 ≤ P:= Q7 hX hε.le
 have f5:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ j4 hχ σ t hσ c2
   change c*X^(-ε) ≤ _ at h
   simpa only [mul_one,Q5 d4.le,div_eq_mul_inv] using h
 have a4:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P:= by
   intro w hw
   obtain ⟨i3,a3⟩:= near_strip_geometry hσ c2 hP hd.le i5 dk hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [Qc (show (0:ℝ) ≤ q+2 by positivity) (QA.mpr a3)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (QC (by positivity) hn hε.le) n5.le
     _ = K*1*P:= by rw [QR (by norm_num) d4.le]; dsimp [K,P]; ring
 have hh:= logRiesz_power_bound n hP zero_lt_one hc hK hd i5 x7 (by simpa using hσ)
   (λ w _ ↦ (differentiable_LFunction hχ).analyticAt w) a4 f5
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a6:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast d4.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a6] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [QR (by positivity) (by positivity),Q5 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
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
lemma hasMellin_rieszKernel {s:ℂ} (hs:0<s.re) :
   HasMellin rieszKernel s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(λ t:ℝ ↦ (Ioc 0 1).indicator (λ _:ℝ ↦ (1:ℂ)) t-
     (Ioc 0 1).indicator (λ t:ℝ ↦ (t:ℂ)^(1:ℂ)) t)=rieszKernel:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [rieszKernel,ht]
 rw [he] at hh
 have i2:s≠0:= by intro h; simp [h] at hs
 have c4:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have fv:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [fv] at hh
lemma rieszKernel_eq_max {x:ℝ} (hx:0<x):rieszKernel x=(max (1-x) 0:ℝ):= by
 by_cases e2:x≤1
 · simp [rieszKernel,Set.mem_Ioc,hx,e2]
 · simp [rieszKernel,Set.mem_Ioc,hx,e2,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma rieszKernel_continuousAt {x:ℝ} (hx:0<x):ContinuousAt rieszKernel x:= by
 have he:rieszKernel =ᶠ[𝓝 x] (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact rieszKernel_eq_max hy
 exact (show ContinuousAt (λ x:ℝ ↦ ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma rieszDenominator_bound {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (QB s)
 have hb:1≤‖s+1‖:= by have h:= QB (s+1); simp at h; linarith
 have px:|s.im|≤‖s‖:= QL s
 have pl:|s.im|≤‖s+1‖:= by simpa using QL (s+1)
 have hp:1≤‖s‖*‖s+1‖:= Qp ha hb
 have ns:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq, sq_abs] using mul_le_mul px pl (Qg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma rieszDenominator_verticalIntegrable {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/(s*(s+1))) σ:= by
 have b8 (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have jr (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (b8 t) (jr t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= rieszDenominator_bound (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma rieszKernel_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (λ s:ℂ ↦ 1/(s*(s+1))) x=rieszKernel x:= by
 have go:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin rieszKernel (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_rieszKernel (by simpa using go)).2
 have hF:VerticalIntegrable (mellin rieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact rieszDenominator_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using go)).1 hF
   (rieszKernel_continuousAt hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma principal_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have b7:ε ≤ 1:= by
   dsimp [ε]
   apply (QZ (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= principal_strip_lower hε b7
 obtain ⟨K₀,n5,hb⟩:= principal_deriv_growth hε b7
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have i5:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have dk:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have x7:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ c2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith [Qg t]
 have d4:0 < X:= by linarith
 have hP:1 ≤ P:= Q7 hX hε.le
 have f5:c*(|t|+2)/P ≤ ‖poleRemovedL (1:DirChar 1) (σ+I*t)‖:= hl σ t hσ c2
 have a4:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (poleRemovedL (1:DirChar 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨i3,a3⟩:= near_strip_geometry hσ c2 hP hd.le i5 dk hw
   have h:= hb w i3
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [QR (by norm_num) d4.le]; dsimp [K,P,X]; ring
 have hh:= logRiesz_power_bound n hP (by positivity:0 < |t|+2) hc hK hd i5 x7 (by simpa using hσ)
   (λ w _ ↦ (poleRemovedL_diff (1:DirChar 1)).analyticAt w) a4 f5
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have a6:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast d4.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (logRiesz (poleRemovedL (1:DirChar 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [a6] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [Q5 (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←Qq (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma prim_logRiesz_bound (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,iy,h₀⟩:= nonprincipal_logRiesz_bound n
 obtain ⟨D₁,ug,h₁⟩:= principal_logRiesz_bound n
 refine ⟨max D₀ D₁,lt_of_lt_of_le iy (le_max_left _ _),?_⟩
 intro q _ χ j4 σ t hσ c2
 have hq:1 ≤ ((q:ℝ)+2)^(1/2:ℝ):= Q7 (by linarith [Qe (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have g8:q=1:= by simpa [DirichletCharacter.IsPrimitive,ZD] using j4.symm
   subst q
   have v3:1 ≤ ((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ c2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= Xj (le_trans iy.le (le_max_left _ _)) v3
   simpa only [cast_one] using mulRight_le hc (by positivity:0 ≤ (|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ j4 hχ σ t hσ c2
   simp only [poleRemovedL,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma logRiesz_poleRemoved_analytAt {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (logRiesz (poleRemovedL χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith
 exact (primeLogDerivativeRegular_analytAt χ (poleRemovedL_ne_zero χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma analytAt_iteratedDeriv_local {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma vertical_contDiff {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (λ t:ℝ ↦ f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (λ t:ℝ ↦ (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma vertical_iteratedDeriv {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (λ t:ℝ ↦ f (z+a*t)) =
     λ t:ℝ ↦ a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (λ t:ℝ ↦ z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((analytAt_iteratedDeriv_local (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Wd,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def decayMajorant (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma decayMajorant_integrable:Integrable decayMajorant:= by
 change Integrable (λ t:ℝ ↦ (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma integrable_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t):Integrable g:= by
 exact (decayMajorant_integrable.const_mul M).mono' hg.aestronglyMeasurable (X7 hb)
lemma int_norm_le_of_decay_bound {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*decayMajorant t) :
   ∫ t, ‖g t‖ ≤ M*(∫ t, decayMajorant t):= by
 rw [←integral_const_mul]
 exact integral_mono (integrable_of_decay_bound hg hb).norm
   (decayMajorant_integrable.const_mul M) hb
lemma fourierInv_decay {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ, Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖ ≤ M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (λ n _ ↦ hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
 have d1:= hn.trans hb
 rw [he,norm_smul,norm_pow] at d1
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,Qo Xu]
 simp only [Complex.ofReal_neg] at d1
 rw [hc] at d1
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ) ≤ 2*Real.pi:= by linarith [Real.pi_gt_three]
 have a6:|u|^n ≤ (2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulRight_le a6 (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma mellinInv_const_mul (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (λ s ↦ a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma mellinInv_term_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (λ s ↦ LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [Qk hn]
 have hi:= rieszKernel_mellinInv hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,Xg hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Qe n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma riesz_inverse_integrand_norm {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,Qz hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma riesz_inverse_integrand_summ {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ, Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (λ n:ℕ ↦ ∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have m7 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (λ t:ℝ ↦ ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (λ t ↦ mul_ne_zero (hz t) (m7 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (λ _t:ℝ ↦ (0:ℂ)))
   · simp only [Xg hn]
     apply Wg.div
     · exact (show Continuous (λ t:ℝ ↦ (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (QK.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (QK.mpr hn))
 have a3 (n:ℕ):Integrable (λ t:ℝ ↦ ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [riesz_inverse_integrand_norm hy]
   exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
 refine ⟨λ n ↦ (integrable_norm_iff (hc n).aestronglyMeasurable).mp (a3 n), ?_⟩
 simp_rw [riesz_inverse_integrand_norm hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma mellinInv_LSeries_riesz {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= riesz_inverse_integrand_summ hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←Xa]
 rw [←he,←Xa]
 apply tsum_congr
 intro n
 exact mellinInv_term_riesz hσ hy a n
def rieszSum (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma rieszKernel_tsum_eq {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*rieszKernel ((n:ℝ)*(1/x)))=rieszSum a x:= by
 classical
 rw [Xx (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨c5,n0⟩:= memIocF.mp hn
   have ju:(0:ℝ)<n:= by exact_mod_cast c5
   have jn:(n:ℝ)≤x:= (ZO hx.le).mp n0
   have ct:0<(n:ℝ)*(1/x):= mul_pos ju (QO.mpr hx)
   have ak:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (QZ hx).mpr jn
   rw [Qk (by omega:n≠0),rieszKernel,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨ct,ak⟩)]
   push_cast
   ring
 · intro n hn
   by_cases c5:n=0
   · simp [c5]
   have n0:x<(n:ℝ):= by
     have p0:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN c5,h⟩)
     exact lt_of_not_ge (λ h ↦ p0 ((ZO hx.le).mpr h))
   have ak:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using n0))
   rw [Qk c5,rieszKernel,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from λ h ↦ ak h.2),mul_zero]
lemma rieszSum_mellinInv {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (λ s ↦ LSeries a s/(s*(s+1))) (1/x)=rieszSum a x:= by
 rw [mellinInv_LSeries_riesz hσ (QO.mpr hx) a ha,rieszKernel_tsum_eq hx]
open Complex Real Set MeasureTheory Filter Topology
def poleRieszKernel (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*rieszKernel y-rieszKernel y)
lemma hasMellin_poleRieszKernel {s:ℂ} (hs:1<s.re) :
   HasMellin poleRieszKernel s (1/((s-1)*s*(s+1))):= by
 have h₀:= hasMellin_rieszKernel (s:=s) (by linarith)
 have h₁:= hasMellin_rieszKernel (s:=s+(-1)) (by simp; linarith)
 have cb:MellinConvergent (λ t:ℝ ↦ (t:ℂ)^(-1:ℂ) • rieszKernel t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul rieszKernel s (-1)
 have hh:= hasMellin_sub cb h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have f9:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at f9
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have i2:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have c4:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   have z9:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [i2,c4,z9]
   ring
 rw [he] at f9
 change HasMellin (λ t:ℝ ↦ (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*rieszKernel t-rieszKernel t)) s _
 simpa only [smul_eq_mul] using f9
lemma poleRieszKernel_continuousAt {y:ℝ} (hy:0<y) :
   ContinuousAt poleRieszKernel y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (rieszKernel_continuousAt hy)
 apply ContinuousAt.mul _ (rieszKernel_continuousAt hy)
 simp only [X8]
 have hr:ContinuousAt (λ t:ℝ ↦ (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma poleRiesz_verticalIntegrable {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (λ s:ℂ ↦ 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (λ t:ℝ ↦ 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   Wg.div (by fun_prop) hn
 apply ((rieszDenominator_verticalIntegrable hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using QB ((σ:ℂ)+t*I-1)
 have c5:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= Zj (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma poleRiesz_mellinInv {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (λ s:ℂ ↦ 1/((s-1)*s*(s+1))) y=poleRieszKernel y:= by
 have hm (t:ℝ):mellin poleRieszKernel (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (hasMellin_poleRieszKernel (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin poleRieszKernel) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact poleRiesz_verticalIntegrable hσ
 rw [←mellinInv_mellin_eq σ poleRieszKernel hy
   (hasMellin_poleRieszKernel (by simpa using hσ)).1 hf (poleRieszKernel_continuousAt hy)]
 simp only [mellinInv,hm]
lemma poleRieszKernel_inv {x:ℝ} (hx:1≤x) :
   poleRieszKernel (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have c6:0<x:= by linarith
 have hy:0<1/x:= QO.mpr c6
 have gt:1/x≤1:= (QZ c6).mpr hx
 rw [poleRieszKernel,rieszKernel_eq_max hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [X8,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr c6.ne'
 field_simp
 ring
lemma mellinInv_integrable {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (λ t:ℝ ↦ (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (λ t:ℝ ↦ -((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,Qz hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma mellinInv_add_of_verticalIntegrable {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (λ s ↦ f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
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
def logRieszVertical {q:ℕ} [NeZero q] (χ:DirChar q)
   (σ t:ℝ):ℂ:= logRiesz (poleRemovedL χ) (σ+2*π*t*I)
lemma logRieszVertical_contDiff {q:ℕ} [NeZero q] (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (logRieszVertical χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 convert vertical_contDiff h using 1
 ext t
 dsimp [logRieszVertical]
 congr 1
 ring
lemma logRieszVertical_iteratedDeriv {q:ℕ} [NeZero q] (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (logRieszVertical χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (logRiesz (poleRemovedL χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (logRiesz (poleRemovedL χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply logRiesz_poleRemoved_analytAt
   simpa using hσ
 have he:logRieszVertical χ σ=(λ t:ℝ ↦ logRiesz (poleRemovedL χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (vertical_iteratedDeriv h n) t
lemma logRieszVertical_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ t:ℝ, 1≤σ → σ≤2 →
       ‖iteratedDeriv n (logRieszVertical χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*decayMajorant t:= by
 obtain ⟨D,hD,hb⟩:= prim_logRiesz_bound n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ c2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [logRieszVertical_iteratedDeriv χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [Qo Xu]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ decayMajorant t:= by
   dsimp [decayMajorant]
   apply QM (by positivity)
   · rw [abs_mul,abs_mul,Qo Xu]
     norm_num
     nlinarith [Qg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ c2) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*decayMajorant t):= by gcongr
   _ = _:= by ring
lemma logRieszVertical_integrable {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (logRieszVertical χ σ)):= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 exact integrable_of_decay_bound
   ((logRieszVertical_contDiff χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ c2)
lemma logRiesz_mellinInv_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= logRieszVertical_bound n
 let J:ℝ:= ∫ t, decayMajorant t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ c2 hx
 have c6:0<x:= by linarith
 have a7:0<realLog x:= log_posR hx
 have hi:= logRieszVertical_integrable χ hp hσ c2
 have hg:= logRieszVertical_contDiff χ hσ
 have n3:(∫ t, ‖iteratedDeriv n (logRieszVertical χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   int_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ c2)
 have hf:= fourierInv_decay hg hi n n3 (u:=realLog x) (by rwa [Qo a7])
 rw [mellinInv_eq_fourierInv σ _ (QO.mpr c6),norm_smul,
   Qz (QO.mpr c6)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (logRieszVertical χ σ) (realLog x)‖ ≤ _
 rw [one_div,Real.inv_rpow c6.le,←Q5 c6.le,neg_neg]
 have hJ:J ≤ |J|+1:= by linarith [le_abs_self J]
 have t7:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [Qo a7]
     gcongr
   _ = _:= by ring
open Complex Real Set MeasureTheory Filter Topology
def primeCoeffs {q:ℕ} (χ:DirChar q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def charMain {q:ℕ} (χ:DirChar q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma charMain_norm_le {q:ℕ} (χ:DirChar q):‖charMain χ‖≤1:= by
 unfold charMain
 split_ifs <;> norm_num
lemma primeCoeffs_summ {q:ℕ} (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (primeCoeffs χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma primeCoeffs_norm_le {q:ℕ} [NeZero q] (χ:DirChar q) (n:ℕ) :
   ‖primeCoeffs χ n‖≤realLog n:= by
 rw [primeCoeffs,norm_mul,norm_real,norm_eq_absR,
   Qh vonMangoldt_nonneg]
 exact (Zx vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma primeRiesz_identity {q:ℕ} [NeZero q] (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (primeCoeffs χ) s/(s*(s+1))=
     logRiesz (poleRemovedL χ) s+charMain χ*(1/((s-1)*s*(s+1))):= by
 have he:= primeLogDerivativeRegular_eq χ hs
 change primeLogDerivativeRegular χ s=LSeries (primeCoeffs χ) s-_ at he
 have a7:logRiesz (poleRemovedL χ) s=primeLogDerivativeRegular χ s/(s*(s+1)):= rfl
 have i2:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have c4:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have z9:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [a7,he,charMain]
 split_ifs <;> field_simp <;> ring
lemma logRiesz_verticalIntegrable {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (c2:σ≤2) :
   VerticalIntegrable (logRiesz (poleRemovedL χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (logRieszVertical_integrable χ hp hσ c2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(λ t:ℝ ↦ logRieszVertical χ σ ((2*π)⁻¹*t))=
     (λ t:ℝ ↦ logRiesz (poleRemovedL χ) (σ+t*I)):= by
   ext t
   dsimp [logRieszVertical]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma primeRiesz_mellinInv {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (c2:σ≤2) (hx:0<x) :
   mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)=
     rieszSum (primeCoeffs χ) x-charMain χ*poleRieszKernel (1/x):= by
 have he:rieszSum (primeCoeffs χ) x=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*poleRieszKernel (1/x):= by
   rw [←rieszSum_mellinInv hσ.le hx _ (primeCoeffs_summ χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (λ s ↦ logRiesz (poleRemovedL χ) s+
         charMain χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [primeRiesz_identity χ (by simpa using hσ)]
     _ = mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+
         mellinInv σ (λ s ↦ charMain χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       mellinInv_add_of_verticalIntegrable (QO.mpr hx)
         (logRiesz_verticalIntegrable χ hp hσ.le c2) ((poleRiesz_verticalIntegrable hσ).const_mul _)
     _ = _:= by rw [mellinInv_const_mul,poleRiesz_mellinInv hσ (QO.mpr hx)]
 linear_combination -he
lemma primeRiesz_error_bound (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= logRiesz_mellinInv_bound n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ c2 hx
 have he:= primeRiesz_mellinInv χ hp hσ c2 (by linarith:0<x)
 rw [poleRieszKernel_inv hx.le] at he
 have h9:rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2=
     mellinInv σ (logRiesz (poleRemovedL χ)) (1/x)+charMain χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [h9]
 apply (Qn _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le c2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [QV]
   have c6:0<x:= by linarith
   have k5:0≤1/(2*x):= by positivity
   have z8:1/(2*x)≤1:= (QZ (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (charMain_norm_le χ) ht (Qg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def wtedPrefix (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma wtedPrefix_difference {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   wtedPrefix a (x+h)-wtedPrefix a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have e1:⌊x⌋₊≤⌊x+h⌋₊:= QJ (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold wtedPrefix
 rw [he,Wh hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma wtedPrefix_tail_bound {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L):= by
 have e1:⌊x⌋₊≤⌊x+h⌋₊:= QJ (by linarith)
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have d8:x<(n:ℝ):= by
     have d1:(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith [Q3 x]
   have u5:(n:ℝ)≤x+h:= (ZO (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1:= by
   rw [Nat.card_Ioc,cast_subN e1]
   have d8:= Q3 x
   have u5:= Q4 (by linarith:0≤x+h)
   linarith
 calc
   _ ≤ ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= Q6 _ _
   _ ≤ ∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, h*L:= by
     apply Qf
     intro n d1
     rw [norm_mul,norm_real,norm_eq_absR,Qh (hn n d1).1]
     exact mul_le_mul (hn n d1).2 (ha n d1) (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp
   _ ≤ _:= mulRight_le hc (Qc hh hL)
lemma prefix_unsmoothing {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖wtedPrefix a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖wtedPrefix a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= wtedPrefix a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= wtedPrefix_difference (x:=x) hh.le a
   change wtedPrefix a (x+h)-wtedPrefix a x = _+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _ = ‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,Qo hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (Qn _ _).trans (add_le_add (Q9 _ _) Q2)
     _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= wtedPrefix_tail_bound hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,Qo hh]
       rw [hδ]
       exact add_le_add (add_le_add (Q9 _ _) hT) Q2
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h, mul_comm _ h, hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma wtedPrefix_eq_mul_rieszSum (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   wtedPrefix a x=(x:ℂ)*rieszSum a x:= by
 unfold wtedPrefix rieszSum
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have c6:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma rpow_one_add_inv_log {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have c6:0<x:= by linarith
 have a7:realLog x≠0:= (log_posR hx).ne'
 rw [Qq c6,rpow_one,Zg c6]
 rw [mul_one_div_cancel a7]
 ring
lemma primeWted_error_bound (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= primeRiesz_error_bound ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have c6:0<x:= by linarith
 have a7:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [QO.mpr a7]
 have c2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (QZ a7).mpr hL
   linarith
 have he:wtedPrefix (primeCoeffs χ) x-charMain χ*(x:ℂ)^2/2=
     (x:ℂ)*(rieszSum (primeCoeffs χ) x-charMain χ*(x:ℂ)/2):= by
   rw [wtedPrefix_eq_mul_rieszSum _ c6]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,Qo c6]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ c2 hx) c6.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [rpow_one_add_inv_log hx,Q5 a7.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn:a≤(⌈a⌉₊:ℝ):= ZP a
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
   ∃ M:ℝ, 0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖primeCharError x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= primeWted_error_bound (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL b6 hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have c6:0<x:= by linarith
 have e2:1<x:= by linarith
 have b9:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith
 have ha:0<a:= by dsimp [a]; linarith
 have ho:0<L^K:= Qr b9 _
 have db:0<h:= div_pos c6 ho
 have rf:1≤L^K:= Q7 hL hK.le
 have ts:h≤x:= (div_le_self c6.le rf)
 have rc:L^K≤x:= by
   apply (Qa hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact b6
 have tu:1≤h:= (le_div_iff₀ ho).mpr (by simpa using rc)
 have gs:x≤x+h:= by linarith
 have hy:1<x+h:= by linarith
 have mi:x+h≤2*x:= by linarith
 have x6:L≤realLog (x+h):= Qw c6 gs
 have kr:1≤realLog (x+h):= hL.trans x6
 have kq:realLog (x+h)≤2*L:= by
   calc
     _ ≤ realLog (x^2):= Qw (by linarith) (by nlinarith)
     _ = _:= by rw [log_powR]; rfl
 have i7:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have nn:1≤(q:ℝ)+2:= by have:= Qe (α:=ℝ) q; linarith
   have rn:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       Qa nn (show (1/2:ℝ)≤1 by norm_num)
   have ek:1≤L^B:= Q7 hL hB.le
   linarith
 let E (y:ℝ):= ‖wtedPrefix (primeCoeffs χ) y-charMain χ*(y:ℂ)^2/2‖
 have ue:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x e2 hL
 have ud:E  (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _ ≤ D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy kr
     _ ≤ D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ mi
       apply mul_le_mul _ (QM b9 x6 (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:= by ring
 have i6 (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖primeCoeffs χ n‖≤2*L:= by
   have c5:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have n0:(n:ℝ)≤x+h:= (ZO (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (primeCoeffs_norm_le χ n).trans ((Qw c5 n0).trans kq)
 have c3:primeCharError x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, primeCoeffs χ n)-charMain χ*(x:ℂ):= by
   classical
   simp only [primeCharError,primeCharPrefix,primeCoeffs,charMain]
   split_ifs <;> simp
 rw [c3]
 have hu:= prefix_unsmoothing c6.le db (show 0≤2*L by positivity)
   (primeCoeffs χ) (charMain χ) i6
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2 at hu
 have hδ:‖charMain χ‖*h/2≤h:= by
   have:= mulRight_le (charMain_norm_le χ) db.le
   linarith
 have d0:(h+1)*(2*L)≤4*h*L:= by nlinarith
 have m4:(E   (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ db.le
       linarith
     _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _ = 15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←Qq b9,←Qq b9]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _ ≤ _:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _ = L^(2*A+2)*L^(-A):= by rw [←Qq b9]; congr 1; dsimp [K]; ring
           _ ≤ _:= mulRight_le b6 (by positivity)
       nlinarith [ht]
 have b4:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←Q5 b9.le]
   exact mulLeft_le
     (Qa hL (show -K≤-A by dsimp [K]; linarith)) c6.le
 have o5:4*h*L≤4*x*L^(-A):=     by
   calc
     _ = 4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub b9,rpow_one]
       ring
     _ ≤ _:= mulLeft_le
       (Qa hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖charMain χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add m4 (d0.trans o5)) (hδ.trans b4)
   _ = _:= by ring
lemma siegelWalfisz:SiegelWalfisz:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= primeCharError_log_bound A B hA hB
 have dh:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     eventually_log_rpow_le_rpow (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx aq hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact Qw (Real.exp_pos _) aq
 obtain ⟨x₀,gu⟩:= eventually_atTop.mp dh
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd fx χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨mn,a7,b6⟩:= gu x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x mn a7 b6 fx
lemma bombieriVinogradov:BombieriVinogradov :=
 bombieriVinogradov_of_siegelWalfisz siegelWalfisz
end LargePrimeGaps
end OAI

open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster

lemma classError {x:ℝ} (hx:2 ≤ x) {q c:ℕ} (hc:c < q)
   (a2:c.Coprime q) :
   |(∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c), realLog p) -
       x/q.totient| ≤ (endptError x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (λ n ↦ n % q = c)
 let P:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = c)
 have hP:s.filter Nat.Prime = P:= by
   ext n
   simp only [s, P, mem_filter, mem_Ioc, mem_range]
   constructor
   · rintro ⟨⟨⟨_, hb⟩, hm⟩, hp⟩
     exact ⟨by omega, hp, hm⟩
   · rintro ⟨hb, hp, hm⟩
     exact ⟨⟨⟨hp.pos, by omega⟩, hm⟩, hp⟩
 have b2:∑ n ∈ s.filter Nat.Prime, mangoldt n =
     ∑ p ∈ P, realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (Qb.mp hp).2.1
 let D:= ∑ n ∈ s.filter (λ n ↦ ¬ n.Prime), mangoldt n
 have hD:D ≤ 2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact Qd
     (λ n hn ↦ Qb.mpr ⟨(Qb.mp (Qb.mp hn).1).1, (Qb.mp hn).2⟩)
     (λ n _ _ ↦ vonMangoldt_nonneg)
 have iz:0 ≤ D:= sum_nonneg λ n _ ↦ vonMangoldt_nonneg
 have d9:(∑ p ∈ P, realLog p)+D =
     residuePrefix mangoldt ⌊x⌋₊ q c:= by
   rw [← b2]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have y2:|residuePrefix   mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (endptError x q:ℝ):= by
   have h:= Xd (f:= λ r ↦ if Nat.Coprime r q then
     NNReal.mk |residuePrefix mangoldt ⌊x⌋₊ q r-x/q.totient|
       (Qg _) else 0) (mem_range.mpr hc)
   simpa only [Qu a2, NNReal.coe_mk, endptError] using QN.mpr h
 change |(∑ p ∈ P, realLog p)-x/q.totient| ≤ _
 rw [QV] at y2 ⊢
 constructor <;> linarith only [y2.1, y2.2, d9, hD, iz]

end PrimeCluster

namespace PrimeCluster
open Finset Real Filter
lemma bounded_range {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ, 0≤C ∧ ∀ x:ℝ, 2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q ∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q),
         log p-x/(totient q:ℝ)|) ≤ C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith)
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx z6 a
 have xp:0<x:= by linarith
 have lx:0<log x:= log_pos (by linarith)
 have lp:= Qr lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= QJ (div_le_div₀ (Qs _)
   (sqrt_le_sqrt z6) (Qr l2 B)
   (QC l2.le (Qw (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)).card ≤ ⌊X⌋₊+1 :=
   (Z6 _ _).trans (by simpa using add_le_add_rightN (QJ z6) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q),
       log p-x/(totient q:ℝ)| ≤ T:= by
   let S:= (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p%q=a q%q)
   have su:(∑ p ∈ S, log p) ≤ ((⌊X⌋₊:ℝ)+1)*X:= by
     calc _ ≤ ∑ p ∈ S, X:= by
            apply Qf; intro p hp
            have pp:= (Qb.mp hp).2.1
            have pn:= mem_range.mp (Qb.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (Q4 xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans z6)
          _ ≤ _:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p ∈ S, log p:= sum_nonneg (λ p hp ↦
     log_nonneg (by exact_mod_cast (Qb.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast Q1.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p ∈ S, log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [QV]
   constructor <;> nlinarith [Qv xp.le (by positivity:(0:ℝ)≤totient q),
     Qc (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q ∈ Icc 1 Q, |∑ p ∈ (range (⌊x⌋₊+1)).filter
     (λ p ↦ p.Prime ∧ p%q=a q%q), log p-x/(totient q:ℝ)|) ≤ K*T:= by
   calc _ ≤ ∑ _q ∈ Icc 1 Q, T:= Qf each
        _ ≤ _:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _ ≤ K*T*(log X)^A:= mul_le_mul est (QC lx.le (Qw xp z6) hA.le) lp.le (by positivity)
      _ ≤ _:= Xj (by positivity) (by linarith)

end PrimeCluster

namespace PrimeCluster

open OAI.LargePrimeGaps Finset Real Filter

lemma primeBV (hbv:BombieriVinogradov) :
   ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ a:ℕ → ℕ,
     (∀ q, (a q).Coprime q) →
     (∑ q ∈ Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p % q = a q % q),
         log p-x/q.totient|) ≤ C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b, hb, M, hM, X, _, h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3 ≤ T:= le_max_right _ _
 obtain ⟨D, hD, small⟩:= bounded_range hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B, max D (M+2), ?_⟩
 intro x hx a ha
 have c6:0 < x:= by linarith
 have hl:0 < log x:= log_pos (by linarith)
 by_cases bt:x ≤ T
 · exact (small x hx bt a).trans (by gcongr; exact le_max_left _ _)
 have qc:X ≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have oy:exp 1 ≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have ig:1 ≤ log x:= (le_log_iff_exp_le c6).mpr (oy.trans (le_of_not_ge bt))
 let Q:= ⌊√x/log x^B⌋₊
 have qq:(Q:ℝ) ≤ √x/log x^B:= Q4 (by positivity)
 have hB:log x^b ≤ log x^B:= Qa ig (le_max_left _ _)
 have jb:log x^(A+1) ≤ log x^B:= Qa ig (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow, Q5 hl.le, ← div_eq_mul_inv]
   exact QJ (divLeft_le (Qs _) (Qr hl _) hB)
 have m4:= h x (qc.trans (le_of_not_ge bt))
 conv_rhs at m4 => rw [Q5 hl.le, ← div_eq_mul_inv]
 have j0:(∑ q ∈ Icc 1 Q, (endptError x q:ℝ)) ≤ M*x/log x^A:= by
   refine le_trans ?_ m4
   exact Qd (Icc_subset_Icc_right hQ) (λ _ _ _ ↦ Wc _)
 have qr:(Q:ℝ)*(log x^A*log x) ≤ √x:= by
   have hq:= (le_div_iff₀ (Qr hl B)).mp qq
   rw [Qq hl, rpow_one] at jb
   exact (mulLeft_le jb (Qe _)).trans hq
 have v4:(Q:ℝ)*(2*√x*log x) ≤ 2*x/log x^A:= by
   apply (le_div_iff₀ (Qr hl A)).mpr
   nlinarith only [mulRight_le qr (Qs x), QE c6.le]
 calc
   _ ≤ ∑ q ∈ Icc 1 Q, ((endptError x q:ℝ)+2*√x*log x):= by
     apply Qf
     intro q hq
     exact classError hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _ = (∑ q ∈ Icc 1 Q, (endptError x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _ ≤ M*x/log x^A+2*x/log x^A:= add_le_add j0 v4
   _ ≤ _:= by rw [← add_div, ← add_mul]; gcongr; exact le_max_right _ _

end PrimeCluster

namespace PrimeCluster
def PrimeClusters:Prop :=
 ∀ r:ℕ, ∃ k:ℕ, ∀ (H:Finset ℕ) (M b:ℕ), k ≤ H.card → 0 < M →
   (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M*x+b+a) →
   ∀ N:ℕ, ∃ x, N < x ∧ r ≤ (H.filter λ a ↦ (M*x+b+a).Prime).card

end PrimeCluster

namespace MaynardH2

open scoped BigOperators

lemma harm_pow_two_ge (n:ℕ) :
   1+(n:ℝ)/2 ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((j+1:ℕ):ℝ):= by
 induction n with
 | zero => simp
 | succ n ih =>
   have a6:2^(n+1) = 2^n+2^n:= by ring
   rw [a6, Finset.sum_range_add]
   have d0:(1:ℝ)/2    ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
     have f1:∀ j ∈ rangeF (2^n),
         (1:ℝ)/(2*(2^n:ℝ)) ≤ (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
       intro j hj
       have sd:j < 2^n:= mem_rangeF.mp hj
       have g4:(0:ℝ) < ((2^n+j+1:ℕ):ℝ):= by positivity
       rw [one_div_le_one_div (by positivity) g4]
       have c7:2^n+j+1 ≤ 2*2^n:= by omega
       exact_mod_cast c7
     calc (1:ℝ)/2
         = (2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):= by
             have b8:(2^n:ℝ) ≠ 0:= by positivity
             field_simp
       _ = ∑ _j ∈ rangeF (2^n), (1:ℝ)/(2*(2^n:ℝ)):= by simp [sum_const, nsmul_eq_mul]
       _ ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ) :=
             Qf f1
   have j3:((n+1:ℕ):ℝ) = (n:ℝ)+1:= by push_cast; ring
   rw [j3]
   linarith

lemma sum_inv_sq_bounds (B:ℕ) (hB:1 ≤ B) :
   1 ≤ ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ≤ 2-1/(B:ℝ):= by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1 ≤ m+1:= by omega
     obtain ⟨d8, h8⟩:= ih hm
     rw [Zp]
     constructor
     · have j5:(0:ℝ) ≤ (1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith
     · have s7:(1:ℝ)/((m+1+1:ℕ):ℝ)^2    ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):= by positivity
         have d7:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [d7, one_div_le_one_div (by positivity) (by positivity)]
         have c7:((m+1:ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith

lemma pi_sum_wt_factor {k L:ℕ} (hL:1 ≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
     ∏ i ∈ univF.erase m, w i (a i) =
   ∏ i ∈ univF.erase m, ∑ b:Fin L, w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have b1:∏    i ∈ S, ∑ b:Fin L, w i b =
     ∑ f ∈ (univF:Finset (Fin k → Fin L)).filter (λ f ↦ f m = ⟨0, hL⟩),
       ∏ i ∈ S, w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine Wi
     (λ f ↦ λ i _ ↦ f i)
     (λ g ↦ λ i ↦ if hi:i ∈ S then g i hi else ⟨0, hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (λ i _ ↦ mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _, by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i ∈ S
     · simp [hi]
     · have f6:i = m:= by
         by_contra b8
         exact hi (mem_eraseF.mpr ⟨b8, mem_univF i⟩)
       subst f6
       simp [hi, hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (λ i ↦ w i (f i))).symm
 exact b1.symm

lemma maynard_wts_from_params (M_target:ℝ) (B k L:ℕ)
   (ev:4 ≤ B) (ii:k = 4*B)
   (x5:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (ej:L     = ceil (2*(k:ℝ) *
     ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 have jc:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with bo
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with bm
 have m0:= sum_inv_sq_bounds B jc
 have eb:1 ≤ S0:= m0.1
 have qh:S0 < 2:= by
   have g4:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [m0.2]
 have km:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith
 set mu:ℝ:= S1/S0 with r5
 have kx:8 < mu:= by
   rw [r5, lt_div_iff₀ (by linarith)]
   linarith
 have r4:1 ≤ mu:= by linarith
 have w2:1 ≤ k:= by omega
 have gl:L = ceil (2*(k:ℝ)*mu)+B:= ej
 have gk:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have a8:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [a8]
   exact ZP _
 have ky:k      < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have n7:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= ZP _
       _ ≤ (L:ℝ):= by
         have c7:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast c7
   exact_mod_cast lt_of_lt_of_le h1 h2
 have b3:1 ≤ L:= by omega
 have uh:B ≤ L:= by omega
 have gj:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have gc:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Z2 (by positivity)
   have qy:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [gl]; push_cast; ring
   have an:(k:ℝ) = 4*(B:ℝ):= by rw [ii]; push_cast; ring
   have gn:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast ev
   nlinarith
 let g:Fin L → ℝ:= λ a ↦ if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have w6:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have e4:∑        b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Qj (λ j ↦ (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (λ j _ ↦ ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [bo]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have w5:∑     b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Qj (λ j ↦ if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [bm]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have r7:∑      b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have b8:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact w5
 have ea:S0 ≠ 0:= by linarith
 have f7:S1 = mu*S0:= by rw [r5, div_mul_cancel₀ _ ea]
 have q6:∑          b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 = 0:= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑ b:Fin L, (g b)^2):= by
     rw [mul_sum, ← sum_sub_distrib]
     refine sum_congr rfl (λ b _ ↦ by ring)
   rw [h1, r7, e4, f7]
   ring
 have dd:∑     b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 ≤ (B:ℝ):= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑ b:Fin L, (g b)^2):= by
     simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
     refine sum_congr rfl (λ b _ ↦ by ring)
   have i1:∑  b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 = (B:ℝ):= by
     have f1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 =
         if b.val < B then (1:ℝ) else 0:= by
       intro b; dsimp [g]; split_ifs
       · have b8:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
         field_simp
       · ring
     simp_rw [f1]
     rw [Qj (λ j ↦ if j < B then (1:ℝ) else 0) L]
     rw [← sum_filter]
     have c3:(rangeF L).filter (· < B) = rangeF B:= by
       ext j; simp only [mem_filter, mem_rangeF]; omega
     rw [c3]
     rw [sum_const, card_range, nsmul_eq_mul, mul_one]
   rw [h1, i1, r7, e4, f7]
   have j5:0 ≤ mu^2*S0:= Qc (Qi _) (by linarith)
   linarith
 let c:(Fin k → Fin L) → ℝ:= λ a ↦
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨w2, b3, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact QF (λ i _ ↦ w6 (a i))
   · linarith
 · intro a ap
   dsimp [c]
   rw [Qk (not_le.mpr ap)]
 · let a0:Fin k → Fin L:= λ _ ↦ ⟨0, b3⟩
   have q2:c a0 = 1:= by
     dsimp [c, a0]
     have b2:∑ _i:Fin k, (0+1) = k:= by simp
     rw [b2, Qu (by omega)]
     refine XU (λ i _ ↦ ?_)
     dsimp [g]; rw [Qu (by omega)]; norm_num
   have ov:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     X4 (f:= λ a ↦ (c a)^2) (λ a _ ↦ Qi _) (mem_univF a0)
   rw [q2] at ov
   linarith
 · have gm:∑    a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine Qf (λ a _ ↦ ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact QF (λ i _ ↦ Qi _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp [e4]
   have eo:∀     m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b3⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b3⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have h7:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= λ a ↦ ∏ i ∈ Sm, (g (a i))^2
     have n4:∀ a, 0 ≤ W a:= λ a ↦ QF (λ i _ ↦ Qi _)
     have dx:∑     a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= pi_sum_wt_factor b3 m (λ _ b ↦ (g b)^2)
         _ = S0^(k-1):= by simp [e4, h7]
     let Y:(Fin k → Fin L) → ℕ:= λ a ↦ ∑ i ∈ Sm, ((a i).val+1)
     have n8:∀    a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ tz
       have f1:∀    b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have ba:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have c3:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (λ i hi ↦ ?_)
               have b8:i ≠ m:= (mem_eraseF.mp hi).1
               simp [Q8 b8]
             simp only [Zz]
             rw [c3]
             omega
           dsimp [c]
           rw [Qu ba, ← QD _ _ (mem_univF m)]
           simp only [Zz]
           congr 1
           refine prod_congr rfl (λ i hi ↦ ?_)
           have b8:i ≠ m:= (mem_eraseF.mp hi).1
           simp [Q8 b8]
         · have ik:g b = 0:= by dsimp [g]; rw [Qk hb]
           rw [ik, zero_mul]
           dsimp [c]
           split_ifs with c7
           · rw [← QD _ _ (mem_univF m)]
             simp [Zz, ik]
           · rfl
       simp_rw [f1]
       rw [← sum_mul, w5, mul_pow, ← prod_pow]
     have z4:S1^2*∑       a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (λ a ha ↦ ?_)
             rw [mem_filter] at ha
             exact (n8 a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             Qd                             (QG            _ _)
               (λ _ _ _ ↦ Qi _)
     have y0:∑       a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a ≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):= by
       have u1:∀ a, (Y a:ℝ)-((k-1:ℕ):ℝ)*mu =
           ∑ i ∈ Sm, ((((a i).val+1:ℕ):ℝ)-mu):= by
         intro a
         dsimp [Y]
         rw [Xo, sum_sub_distrib, sum_const, nsmul_eq_mul, h7]
       simp_rw [u1, sq, Finset.sum_mul_sum, sum_mul]
       rw [QS]
       have p5:∀     i ∈ Sm,
           ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a ≤
           (B:ℝ)*S0^(k-2):= by
         intro i hi
         rw [QS]
         have i9:∀    j ∈ Sm,
             ∑ a ∈ Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
             if j = i then
               (∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:= by
           intro j hj
           by_cases ao:j = i
           · subst j
             rw [Qu rfl]
             let w:Fin k → Fin L → ℝ:= λ r b ↦
               if r = i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have y4:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← QD Sm (λ r ↦ (g (a r))^2) hi]
               rw [← QD Sm (λ r ↦ w r (a r)) hi]
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:= by simp [w]
               have h2:∏ r ∈ Sm.erase i, w r (a r) = ∏ r ∈ Sm.erase i, (g (a r))^2:= by
                 refine prod_congr rfl (λ r hr ↦ ?_)
                 have b8:r ≠ i:= (mem_eraseF.mp hr).1
                 simp [w, b8]
               rw [h1, h2]; ring
             simp_rw [y4]
             rw [pi_sum_wt_factor b3 m w]
             rw [← QD Sm _ hi]
             have h1:∑ b:Fin L, w i b =
                 ∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:= by
               simp only [w, ↓reduceIte]
             have h2:∏ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0^(k-2):= by
               have c3:∀ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0:= by
                 intro r hr
                 have b8:r ≠ i:= (mem_eraseF.mp hr).1
                 simp only [w, b8, ↓reduceIte, e4]
               rw [prod_congr rfl c3, prod_const]
               have ds:(Sm.erase i).card = k-2:= by rw [Finset.card_erase_of_mem hi, h7]; omega
               rw [ds]
             rw [h1, h2]
           · rw [Qk     ao]
             let w:Fin k → Fin L → ℝ:= λ r b ↦
               if r = i ∨ r = j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have y4:∀   a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← QD Sm (λ r ↦ (g (a r))^2) hi]
               rw [← QD Sm (λ r ↦ w r (a r)) hi]
               have r6:j ∈ Sm.erase i:= mem_eraseF.mpr ⟨ao, hj⟩
               rw [← QD (Sm.erase i) (λ r ↦ (g (a r))^2) r6]
               rw [← QD (Sm.erase i) (λ r ↦ w r (a r)) r6]
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:= by simp [w]
               have h2:w j (a j) = ((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:= by simp [w]
               have h3:∏ r ∈ (Sm.erase i).erase j, w r (a r) =
                   ∏ r ∈ (Sm.erase i).erase j, (g (a r))^2:= by
                 refine prod_congr rfl (λ r hr ↦ ?_)
                 have jp:r ≠ j:= (mem_eraseF.mp hr).1
                 have jq:r ≠ i:= (mem_eraseF.mp (mem_eraseF.mp hr).2).1
                 simp [w, jq, jp]
               rw [h1, h2, h3]; ring
             simp_rw [y4]
             rw [pi_sum_wt_factor b3 m w]
             refine QW hi ?_
             simp only [w, true_or, ↓reduceIte]
             exact q6
         rw [sum_congr rfl i9]
         simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
         exact mulRight_le dd (Qy (by linarith) _)
       calc ∑ i ∈ Sm, ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
           ≤ ∑ _i ∈ Sm, (B:ℝ)*S0^(k-2):= Qf p5
         _ = ((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):= by rw [sum_const, h7, nsmul_eq_mul]
         _ ≤ (k:ℝ)*((B:ℝ)*S0^(k-1)):= by
             have fu:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
             have bf:S0^(k-2) ≤ S0^(k-1) :=
               pow_le_pow_right₀ eb (by omega)
             have et:(0:ℝ) ≤ (B:ℝ):= Qe B
             have jm:0 ≤ S0^(k-2):= Qy (by linarith) (k-2)
             exact mul_le_mul fu (mulLeft_le bf et)
               (Qc et jm) (Qe k)
         _ = (k:ℝ)*(B:ℝ)*S0^(k-1):= by ring
     have z3:∑   a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       have n7:(0:ℝ) < (k:ℝ):= cast_posN.mpr w2
       have gn:(0:ℝ) < (B:ℝ):= cast_posN.mpr jc
       have p3:0 < (k:ℝ)*mu:= mul_pos n7 (by linarith)
       have bi:((k:ℝ)*mu)^2*∑      a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a ≤
           ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
         rw [mul_sum]
         calc ∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), ((k:ℝ)*mu)^2*W a
             ≤ ∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
               refine Qf (λ a ha ↦ ?_)
               rw [mem_filter] at ha
               have se:((L-B:ℕ):ℝ) < (Y a:ℝ):= by exact_mod_cast not_le.mp ha.2
               have d7:(k:ℝ)*mu ≤ (Y a:ℝ)-((k-1:ℕ):ℝ)*mu:= by
                 have ft:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
                 have e6:((k-1:ℕ):ℝ)*mu ≤ (k:ℝ)*mu :=
                   mulRight_le ft (by linarith)
                 linarith
               have i1:((k:ℝ)*mu)^2 ≤ ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:= by
                 rw [sq, sq]
                 exact mul_self_le_mul_self (le_of_lt p3) d7
               exact mulRight_le i1 (n4 a)
           _ ≤ ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a :=
               Qd                             (QG            _ _)
                 (λ a _ _ ↦ Qc (Qi _) (n4 a))
       have gb:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a ≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):= bi.trans y0
       have an:(k:ℝ) = 4*(B:ℝ):= by rw [ii]; push_cast; ring
       have b5:(0:ℝ) < ((k:ℝ)*mu)^2:= Xb p3
       have ka:(k:ℝ)*(B:ℝ)   ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
         have jv:1 ≤ mu^2:= by rw [sq]; exact Qp r4 r4
         have ti:(k:ℝ)*(B:ℝ) = (1/4:ℝ)*(k:ℝ)^2:= by rw [an]; ring
         have h1:(1/4:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*(k:ℝ)^2:= by
           have:= Qi (k:ℝ); linarith
         have h2:(1/2:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1 ≤ (k:ℝ)^2*mu^2 :=
             mulLeft_le jv (Qi _)
           linarith
         linarith
       have dr:((k:ℝ)*mu)^2*∑     a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a ≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by
         calc ((k:ℝ)*mu)^2*∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a
             ≤ (k:ℝ)*(B:ℝ)*S0^(k-1):= gb
           _ ≤ (1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1) :=
               mulRight_le ka (Qy (by linarith) _)
           _ = ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by ring
       exact le_of_mul_le_mul_left dr b5
     have d9:∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (λ a ↦ ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, dx]
     have y8:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (λ a ↦ Y a ≤ L-B), W a :=
           mulLeft_le y8 (Qi S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= z4
   have bb:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))      ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b3⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= Qf (λ m _ ↦ eo m)
   have bn:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have si:M_target*(∑   a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have kt:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (λ a _ ↦ Qi _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) kt
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le gm (le_max_right _ _)
   have sb:(max   M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have gi:(0:ℝ) < (L:ℝ):= cast_posN.mpr b3
     rw [XL, lt_div_iff₀' gi]
     have dz:0 < S0^(k-1):= pow_pos (by linarith) (k-1)
     have n7:(0:ℝ) < (k:ℝ):= cast_posN.mpr w2
     have t7:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos n7 (by linarith)) (by linarith)) dz
     have kb:(L:ℝ)*((max   M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le gj
               (Qc (le_max_right _ _) (Qy (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [bn]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) t7
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [f7]; ring
     exact kb
   have sh:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)))   ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, b3⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le bb (one_div_nonneg.mpr (Qe L))
   linarith

lemma exists_maynard_wts (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 let n:ℕ:= max 2 (ceil (16*max M_target 0+32))
 let B:ℕ:= 2^n
 have cp:2 ≤ n:= le_max_left _ _
 have ev:4 ≤ B:= by
   calc 4 = 2^2:= by norm_num
     _ ≤ 2^n:= X0 (by norm_num) cp
 have x5:8*max     M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ):= by
   have h1:= harm_pow_two_ge n
   have h2:16*max M_target 0+32 ≤ (n:ℝ):= by
     calc 16*max M_target 0+32
         ≤ (ceil (16*max M_target 0+32):ℝ):= ZP _
       _ ≤ (n:ℝ):= by exact_mod_cast le_max_right 2 _
   linarith
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨w2, b3, c, hc⟩:= maynard_wts_from_params M_target B k L ev rfl x5 rfl
 exact ⟨k, L, w2, b3, c, hc⟩

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

def recip:ArithmeticFunction ℝ :=
 ⟨λ n ↦ (n:ℝ)⁻¹, by simp⟩

lemma recip_mul (a b:ℕ) :
   recip (a*b) = recip a*recip b:= by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul, mul_inv]

lemma recip_mult:recip.IsMultiplicative :=
 ⟨by simp [recip], λ {_ _} _ ↦ recip_mul _ _⟩

lemma recip_pmul_convolution (f g:ArithmeticFunction ℝ) :
   (f*g).pmul recip = f.pmul recip*g.pmul recip:= by
 ext n
 simp only [Zi, mul_apply, sum_mul]
 refine sum_congr rfl (λ x hx ↦ ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, recip_mul]
 ring

def sqfreePhi (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨λ n ↦ if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩

lemma sqfreePhi_mult (W:ℕ):(sqfreePhi W).IsMultiplicative:= by
 classical
 refine ⟨by simp [sqfreePhi], ?_⟩
 intro a b c8
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):= by
   rw [Nat.squarefree_mul c8, Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul c8, cast_mul, mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [Qu (hc.mpr ⟨ha, hb⟩), Qu ha, Qu hb]
   · rw [Qk (λ h ↦ hb (hc.mp h).2), Qu ha, Qk hb, mul_zero]
 · rw [Qk (λ h ↦ ha (hc.mp h).1), Qk ha, zero_mul]

def phiCorr (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul recip)*sqfreePhi W

lemma phiCorr_mult (W:ℕ):(phiCorr W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul recip_mult).mul (sqfreePhi_mult W)

lemma phiCorr_convolution (W:ℕ) :
   phiCorr W*recip = sqfreePhi W:= by
 have fa:(ζ:ArithmeticFunction ℝ).pmul recip = recip:= zeta_pmul _
 have h4:(1:ArithmeticFunction ℝ).pmul recip = 1:= by
   ext n
   rw [Zi]
   by_cases hn:n = 1 <;> simp [hn, one_apply, recip]
 have kc:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:= by rw [fa]
     _ = 1:= by rw [← recip_pmul_convolution, coe_moebius_mul_coe_zeta, h4]
 rw [phiCorr, mul_right_comm, kc, one_mul]

lemma convolution_prime_pow_succ (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (df:f 1 = 1) (hf:∀ j:ℕ, 2 ≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply, Nat.sum_divisorsAntidiagonal (λ a b ↦ f a*g b), Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ', Finset.sum_range_succ']
 simp only [pow_zero, df, one_mul, Nat.div_one, zero_add]
 have a9:∑ j ∈ rangeF k, f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:= by
   exact sum_eq_zero (λ j _ ↦ by rw [hf _ (by omega), zero_mul])
 rw [a9, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
 ac_rfl

lemma phiCorr_prime_pow_succ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     sqfreePhi W (p^(k+1))-recip p*sqfreePhi W (p^k):= by
 unfold phiCorr
 rw [convolution_prime_pow_succ _ _ hp k]
 · rw [Zi, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [Zi]
   simp [recip]
 · intro j hj
   rw [Zi, intCoe_apply, moebius_apply_prime_pow hp (by omega), Qk (by omega),
     Int.cast_zero, zero_mul]

lemma sqfreePhi_one (W:ℕ):sqfreePhi W 1 = 1 :=
 (sqfreePhi_mult W).1

lemma sqfreePhi_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   sqfreePhi W p = if p ∣ W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold sqfreePhi
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Nat.totient_prime hp, cast_subN hp.one_le, cast_one]
 by_cases h:p ∣ W
 · simp only [Qu h, Qk (λ hc:Squarefree p ∧ p.Coprime W ↦
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [Qk h, Qu ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma sqfreePhi_prime_pow (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2 ≤ k) :
   sqfreePhi W (p^k) = 0:= by
 have nf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact λ h ↦ by omega
 simp [sqfreePhi, nf]

lemma phiCorr_prime (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= phiCorr_prime_pow_succ W hp 0
 simp only [pow_zero, zero_add, pow_one] at h
 rw [h, sqfreePhi_one, mul_one, sqfreePhi_prime W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [Qk hd, Qk hd]
   have a5:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ) ≠ 0:= by linarith
   have hb:(p:ℝ)-1 ≠ 0:= by linarith
   field_simp
   ring

lemma phiCorr_prime_sq (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W (p^2) =
     if p ∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ) = 1+1 by rfl, phiCorr_prime_pow_succ W hp,
   sqfreePhi_prime_pow W hp (by decide), pow_one, sqfreePhi_prime W hp]
 change 0-(p:ℝ)⁻¹*(if p ∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p ∣ W <;> simp [hd, mul_comm]

lemma phiCorr_prime_pow_ge_three (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3 ≤ k):phiCorr W (p^k) = 0:= by
 obtain ⟨j, rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0)
 rw [phiCorr_prime_pow_succ W hp, sqfreePhi_prime_pow W hp (by omega),
   sqfreePhi_prime_pow W hp (by omega), mul_zero, sub_zero]

lemma tsum_prime_pow_of_vanish {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (λ k:ℕ ↦ f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have a9:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   λ k hk ↦ hf k (by simpa using hk)
 refine ⟨ZU a9, ?_⟩
 rw [Xx a9]
 simp [Zp]

lemma phiCorr_local_mass (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, phiCorr W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ phiCorr_prime_pow_ge_three W hp hk)).2,
   (phiCorr_mult W).1, phiCorr_prime W hp, phiCorr_prime_sq W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma summ_of_local_mass_bound {f:ℕ → ℝ} (ow:f 0 = 0) (df:f 1 = 1)
   (hf:∀ n, 0 ≤ f n) (e6:∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n, 0 ≤ b n) (pj:Summable b)
   (hs:∀ p:ℕ, p.Prime → Summable (λ k:ℕ ↦ f (p^k)))
   (c7:∀ p:ℕ, p.Prime → (∑' k:ℕ, f (p^k)) ≤ 1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p, b p)) λ N ↦ ?_
 obtain ⟨nc, b2⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   df (λ {m n} h ↦ e6 h) (λ {p} hp ↦ by simpa only [norm_eq_absR, Qh (hf _)] using hs p hp) N
 have a8:Summable (λ n:N.smoothNumbers ↦ f n):= nc.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n ∈ S} ↪ N.smoothNumbers :=
   ⟨λ   n ↦  ⟨n, Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Zm n.2))⟩,
     λ _ _ h ↦ Subtype.ext (congrArg (λ z:N.smoothNumbers ↦ (z:ℕ)) h)⟩
 have hS:∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n ∈ rangeF N, f n = ∑ n ∈ S, f n:= by
   change _ = ∑ n ∈ (rangeF N).erase 0, f n
   by_cases hN:0 ∈ rangeF N
   · rw [← Z0 _ f hN, ow, add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he, hS]
 calc
   ∑ n ∈ S.attach.map e, f n ≤ ∑' n:N.smoothNumbers, f n :=
     a8.sum_le_tsum _ (λ n _ ↦ hf n)
   _ = ∏ p ∈ N.primesBelow, ∑' k:ℕ, f (p^k):= b2.tsum_eq
   _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p):= by
     refine prod_le_prod (λ p _ ↦ tsum_nonneg (λ _ ↦ hf _)) (λ p hp ↦ ?_)
     exact (c7 p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using XA (b p))
   _ = Real.exp (∑ p ∈ N.primesBelow, b p):= by rw [Real.exp_sum]
   _ ≤ Real.exp (∑' p, b p):= Xv.mpr (pj.sum_le_tsum _ λ p _ ↦ hb p)

def wtedCorr (W n:ℕ):ℝ :=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)

lemma wtedCorr_nonneg (W n:ℕ):0 ≤ wtedCorr W n :=
 Qc (Qg _) (Ql (Qe n) _)

lemma wtedCorr_one (W:ℕ):wtedCorr W 1 = 1:= by simp [wtedCorr, (phiCorr_mult W).1]

lemma wtedCorr_mul (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   wtedCorr W (a*b) = wtedCorr W a*wtedCorr W b:= by
 rw [wtedCorr, wtedCorr, wtedCorr,
   (phiCorr_mult W).2 h, abs_mul, cast_mul,
   QR (Qe a) (Qe b)]
 ring

lemma wtedCorr_pow_ge_three (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   wtedCorr W (p^k) = 0:= by
 simp [wtedCorr, phiCorr_prime_pow_ge_three W hp hk]

lemma wtedCorr_local_mass_le {W:ℕ} (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, wtedCorr W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(tsum_prime_pow_of_vanish (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).2,
   wtedCorr_one]
 have te:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 have f0:(0:ℝ) < p:= by linarith
 have nv:(1:ℝ) ≤ p:= by linarith
 have ha:(0:ℝ) < p-1:= by linarith
 have a6:(p:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(1/2:ℝ) :=
   Qa nv (by norm_num)
 have i1:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):= by
   rw [Xq, ← rpow_natCast, ← Xt f0.le]
   norm_num
 have j5:0 ≤ (p:ℝ)^(-3/2:ℝ):= Ql f0.le _
 by_cases hd:p ∣ W
 · simp only [wtedCorr, phiCorr_prime W hp, phiCorr_prime_sq W hp,
     Qu hd, abs_neg, Qo (ZR.mpr f0), abs_zero, zero_mul, add_zero]
   have v6:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← XZ, ← Qq f0]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, Qq f0, rpow_one]
   have h:= (mulLeft_le a6 (QP.mpr f0.le)).trans
     (he.trans_le (mulRight_le (v6.trans (le_max_right (4:ℝ) _)) j5))
   linarith
 · rw [show wtedCorr W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [wtedCorr, phiCorr_prime W hp, Qk hd,
       Qo (ZR.mpr (mul_pos f0 ha))]]
   rw [show wtedCorr W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [wtedCorr, phiCorr_prime_sq W hp, Qk hd, abs_neg,
       Qo (ZR.mpr (mul_pos f0 ha)), i1]]
   have b5:((p:ℝ)*((p:ℝ)-1))⁻¹ ≤ 2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos f0 ha) (Xb f0)]
     nlinarith [Qc f0.le (show 0 ≤ (p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast, ← Q5 f0.le, ← Qq f0]
     norm_num
   have key:= mulRight_le b5 (Ql f0.le (1/2:ℝ))
   rw [mul_assoc, he] at key
   have b4:= mulLeft_le a6 (QP.mpr (Qc f0.le ha.le))
   have sc:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) j5
   linarith

lemma wtedCorr_summ {W:ℕ} (hW:0 < W) :
   Summable (wtedCorr W):= by
 apply summ_of_local_mass_bound (by simp [wtedCorr]) (wtedCorr_one W)
   (wtedCorr_nonneg W) (λ h ↦ wtedCorr_mul W h)
   (b:= λ p:ℕ ↦ max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact λ n ↦ Qc (le_trans (by norm_num) (le_max_left _ _))
     (Ql (Qe n) _)
 · exact (Xk.mpr (by norm_num)).mul_left _
 · exact λ _ hp ↦ (tsum_prime_pow_of_vanish
     (λ _ hk ↦ wtedCorr_pow_ge_three W hp hk)).1
 · exact λ _ hp ↦ wtedCorr_local_mass_le hW hp

lemma phiCorr_norm_moment {W:ℕ} (hW:0 < W) :
   Summable (λ n:ℕ ↦ |phiCorr W n| *(1+realLog n)):= by
 refine ((wtedCorr_summ hW).mul_left 5).of_nonneg_of_le
   (λ n ↦ Qc (Qg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [wtedCorr]
 have n1:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= Qa n1 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [XO] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold wtedCorr
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (Qg _)

lemma phiCorr_norm_summ {W:ℕ} (hW:0 < W) :
   Summable (λ n:ℕ ↦ ‖phiCorr W n‖):= by
 refine (phiCorr_norm_moment hW).of_nonneg_of_le (λ n ↦ norm_nonneg _) (λ n ↦ ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (Qg _)

lemma phi_prime_factor_product {W:ℕ} (hW:0 < W) :
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:= by
 have b1:(0:ℝ) < ∏ p ∈ W.primeFactors, (p:ℝ) :=
   Zq (λ p hp ↦ cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have j3:(W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
     W*∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ):= by
   rw [← cast_prod, ← cast_prod, ← cast_mul, ← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) =
       ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (λ p hp ↦ ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le, cast_one]
     have f0:(p:ℝ) ≠ 0:= QK.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff b1.ne' (QK.mpr hW.ne')).mpr (by linarith only [j3])

open Filter
open scoped Topology

lemma phiCorr_mass {W:ℕ} (hW:0 < W) :
   (∑' n:ℕ, phiCorr W n) = (W.totient:ℝ)/W:= by
 have ht:= (phiCorr_mult W).eulerProduct (phiCorr_norm_summ hW)
 have he:(λ N:ℕ ↦ ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k))
     =ᶠ[atTop] (λ _ ↦ (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← phi_prime_factor_product hW]
   have a8:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨m9, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, m9⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, phiCorr W (p^k):= by
       symm
       refine Finset.prod_subset a8 (λ p hp v6 ↦ ?_)
       have m9:= Nat.prime_of_mem_primesBelow hp
       rw [phiCorr_local_mass W m9,
         Qk (λ hd ↦ v6 (mem_primeFactors.mpr ⟨m9, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (λ p hp ↦ by
       obtain ⟨m9, hd, _⟩:= mem_primeFactors.mp hp
       rw [phiCorr_local_mass W m9, Qu hd])
 exact tendsto_nhds_unique ht (QU.congr' he.symm)

lemma harm_recip (N:ℕ) :
   ∑ n ∈ IocF 0 N, recip n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl

lemma harm_div_log_error {x:ℝ} (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x| ≤ 1+realLog n:= by
 have d1:(0:ℝ) < n:= cast_posN.mpr hn
 by_cases h:1 ≤ x/(n:ℝ)
 · have d8:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have h8:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x ≠ 0 by positivity) d1.ne'] at d8 h8
   rw [QV]
   constructor <;> linarith [log_natCast_nonneg n]
 · have d5:x/(n:ℝ) < 1:= lt_of_not_ge h
   have e1:⌊x/(n:ℝ)⌋₊ = 0:= ZB.mpr d5
   have c7:x ≤ (n:ℝ):= by
     have:= (div_lt_iff₀ d1).mp d5
     linarith
   simp only [e1, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
   rw [Qh (log_nonnegR hx)]
   linarith [Qw (by positivity:0 < x) c7]

lemma sum_inv_phi_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= phiCorr W
 have hg:= phiCorr_norm_moment hW
 refine ⟨∑' n:ℕ, |g n| *(1+realLog n), λ x hx ↦ ?_⟩
 let F:ℕ → ℝ:= λ n ↦ g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊, F n = 0:= by
   intro n hn
   by_cases v7:n = 0
   · simp [F, g, v7]
   · have ap:⌊x⌋₊ < n:= by
       have:= pos_of_ne_zeroN v7
       simp only [memIocF] at hn
       omega
     have v8:= (Xn (by positivity:0 ≤ x)).mp ap
     have d5:x/(n:ℝ) < 1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN v7)), one_mul]
       exact v8
     simp [F, ZB.mpr d5]
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d) = ∑' n, F n:= by
   rw [Xx hz, ← phiCorr_convolution W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (λ n _ ↦ ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [harm_recip, Nat.floor_div_natCast]
 have b2:= (phiCorr_norm_summ hW).of_norm.mul_right (realLog x)
 rw [he, ← phiCorr_mass hW, ← tsum_mul_right]
 rw [← (ZU hz).tsum_sub b2]
 have c9:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*realLog x| ≤ _
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (harm_div_log_error hx (pos_of_ne_zeroN hn)) (Qg _)
 have hn:= hg.of_nonneg_of_le (λ n ↦ norm_nonneg _) c9
 rw [← norm_eq_absR]
 exact (Xi hn).trans (hn.tsum_le_tsum c9 hg)

lemma cast_div_lower_bound {N d:ℕ} (hd:0 < d) (pe:d ≤ N) :
   (N:ℝ)/(d:ℝ) ≤ 2*((N/d:ℕ):ℝ):= by
 have n2:(0:ℝ) < d:= cast_posN.mpr hd
 rw [div_le_iff₀ n2]
 have hq:1 ≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using pe)
 have e5:d ≤ N/d*d:= by simpa using X1 d hq
 have g5:= mod_ltN N hd
 have r8:= div_add_modN N d
 have c7:N ≤ 2*(N/d*d):= by
   rw [mul_comm d (N/d)] at r8
   omega
 exact_mod_cast (show N ≤ 2*(N/d)*d by rwa [mul_assoc])

lemma sum_prime_log_over_prime_le (N:ℕ) (hN:0 < N) :
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, realLog p/(p:ℝ) ≤ 2*realLog N:= by
 classical
 have he:∑ d ∈ IocF 0 N, vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n ∈ IocF 0 N, realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
   rfl
 have qw:(0:ℝ) < N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ qw
 rw [mul_sum]
 calc
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, (N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d ∈ IocF 0 N, 2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (Qf (λ p hp ↦ ?_)).trans
       (Qd                             (QG            _ _) (λ   d _ _ ↦
         Qc (by norm_num) (Qc vonMangoldt_nonneg (Qe _))))
     obtain ⟨ag, a1⟩:= Qb.mp hp
     rw [← mul_div_assoc, mul_comm (N:ℝ), mul_div_assoc, ← vonMangoldt_apply_prime a1]
     have h:= mulLeft_le
       (cast_div_lower_bound a1.pos (memIocF.mp ag).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= Qf (s:= IocF 0 N) (g:= λ _ ↦ realLog N)
       (λ   n hn ↦  Qw         (cast_posN.mpr (memIocF.mp hn).1)
         (Za.mpr (memIocF.mp hn).2))
     simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
     linarith

lemma powerset_wted_sum {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i ∈ S, 0 ≤ w i) :
   ∑ t ∈ S.powerset, (∏ i ∈ t, w i)*(∑ i ∈ t, L i) =
     (∏ i ∈ S, (1+w i))*∑ i ∈ S, w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha, prod_insert ha, ZS ha]
   have kd:∀   t ∈ S.powerset,
       (∏ i ∈ insert a t, w i)*(∑ i ∈ insert a t, L i) =
         w a*((∏ i ∈ t, w i)*(∑ i ∈ t, L i))+w a*L a*(∏ i ∈ t, w i):= by
     intro t ht
     have hat:a ∉ t:= λ h ↦ ha (mem_powerset.mp ht h)
     rw [prod_insert hat, ZS hat]
     ring
   rw [sum_congr rfl kd, sum_add_distrib, ← mul_sum, ← mul_sum,
     ih (λ i hi ↦ hw i (mem_insert_of_memF hi)), ← ZX]
   have hn:1+w a ≠ 0:= by linarith [hw a (mem_insert_selfF a S)]
   have bl:(1+w a)*(w a*L a/(1+w a)) = w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i ∈ S, (1+w i)), mul_assoc, mul_add, bl]
   ring

lemma sqfreePhi_prod_primes {W:ℕ} {s:Finset ℕ}
   (a1:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   sqfreePhi W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(sqfreePhi_mult W).map_prod_of_prime s a1]
 exact prod_congr rfl (λ p hp ↦ by rw [sqfreePhi_prime W (a1 p hp), Qk (hW p hp)])

lemma sum_small_products_le {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (λ s:Finset ℕ ↦ (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d:= by
 classical
 let S:= T.powerset.filter (λ s:Finset ℕ ↦ (∏ p ∈ s, (p:ℝ)) ≤ x)
 let g:Finset ℕ → ℕ:= λ s ↦ ∏ p ∈ s, p
 have a1:∀ s ∈ S, ∀ p ∈ s, p.Prime :=
   λ s hs p k7 ↦ hp p (mem_powerset.mp (Qb.mp hs).1 k7)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g, primeFactors_prod (a1 s hs), primeFactors_prod (a1 t ht)]
     using congrArg Nat.primeFactors he
 have a8:S.image g ⊆ IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s, hs, rfl⟩
   refine memIocF.mpr ⟨Zq (λ p hp ↦ (a1 s hs p hp).pos), Xm ?_⟩
   rw [show g s = ∏ p ∈ s, p from rfl, cast_prod]
   exact (Qb.mp hs).2
 calc
   _ = ∑ s ∈ S, sqfreePhi W (g s):= by
     refine sum_congr rfl (λ s hs ↦ ?_)
     exact (sqfreePhi_prod_primes (a1 s hs) (λ p hp ↦
       hc p (mem_powerset.mp (Qb.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, sqfreePhi W a:= (Zd hg).symm
   _ ≤ _:= Qd a8 (λ n _ _ ↦ by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)

lemma sifted_euler_product_le {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ R:ℝ, 2 ≤ R →
     ∏ p ∈ ((IocF 0 ⌊R⌋₊).filter λ p ↦ p.Prime ∧ ¬ p ∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 refine ⟨2*C, λ R hR ↦ ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter λ p ↦ p.Prime ∧ ¬ p ∣ W
 let w:ℕ → ℝ:= λ p ↦ ((p:ℝ)-1)⁻¹
 let A:= ∏ p ∈ T, (1+w p)
 let weight:Finset ℕ → ℝ:= λ s ↦ ∏ p ∈ s, w p
 let value:Finset ℕ → ℝ:= λ s ↦ ∏ p ∈ s, (p:ℝ)
 have hp:∀ p ∈ T, p.Prime:= λ p hp ↦ (Qb.mp hp).2.1
 have hc:∀ p ∈ T, ¬ p ∣ W:= λ p hp ↦ (Qb.mp hp).2.2
 have hw:∀ p ∈ T, 0 ≤ w p:= by
   intro p h
   have h':(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
   exact QP.mpr (by linarith)
 have hA:0 ≤ A:= QF (λ p h ↦ by linarith [hw p h])
 have kw:∑ s ∈ T.powerset, weight s = A:= (ZX T).symm
 have hm:∑ s ∈ T.powerset, weight s*realLog (value s) =
     A*∑ p ∈ T, realLog p/(p:ℝ):= by
   calc
     _ = ∑ s ∈ T.powerset, weight s*(∑ p ∈ s, realLog p):= by
       refine sum_congr rfl (λ s hs ↦ ?_)
       rw [Real.log_prod (λ p h ↦ QK.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _ = A*∑ p ∈ T, w p*realLog p/(1+w p) :=
       powerset_wted_sum T w (λ p ↦ realLog p) hw
     _ = _:= by
       congr 1
       refine sum_congr rfl (λ p h ↦ ?_)
       have h2:(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*realLog p/(1+((p:ℝ)-1)⁻¹) = _
       have he:1+((p:ℝ)-1)⁻¹ = p/((p:ℝ)-1):= by
         field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
 have a7:0 < realLog R:= log_posR (by linarith)
 have v5:∑        p ∈ T, realLog p/(p:ℝ) ≤ 2*realLog R:= by
   have iw:1 ≤ ⌊R⌋₊:= Xm (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     λ p h ↦ Qb.mpr ⟨Zy p h, hp p h⟩
   exact (Qd hs (λ p _ _ ↦
     Qv (log_natCast_nonneg p) (Qe _))).trans
     ((sum_prime_log_over_prime_le ⌊R⌋₊ iw).trans (mulLeft_le
       (Qw (cast_posN.mpr iw) (Q4 (by linarith))) (by norm_num)))
 let bad:= T.powerset.filter (λ s ↦ ¬ value s ≤ R^4)
 have z3:∑   s ∈ bad, weight s ≤ A/2:= by
   have hh:(4*realLog R)*∑ s ∈ bad, weight s ≤ A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _ ≤ ∑ s ∈ bad, weight s*realLog (value s):= by
         refine Qf (λ s hs ↦ ?_)
         obtain ⟨hS, v8⟩:= Qb.mp hs
         have jw:= lt_of_not_ge v8
         have a6:0 < R^(4:ℕ):= by positivity
         have c7:= Qw a6 jw.le
         rw [log_powR] at c7
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le c7
           (QF (λ p hp ↦ hw p (mem_powerset.mp hS hp)))
       _ ≤ ∑ s ∈ T.powerset, weight s*realLog (value s):= by
         refine Qd (QG _ _) (λ s hs _ ↦ ?_)
         have gx:= mem_powerset.mp hs
         refine Qc (QF (λ p hp ↦ hw p (gx hp))) (log_nonnegR ?_)
         exact XV (λ p h ↦ by exact_mod_cast (hp p (gx h)).one_le)
       _ ≤ _:= hm.trans_le (mulLeft_le v5 hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _ ≤ _:= hh
        _ = _:= by ring
 have d9:(∑ s ∈ T.powerset.filter (λ s ↦ value s ≤ R^4), weight s) +
     (∑ s ∈ bad, weight s) = A:= by
   rw [show bad = T.powerset.filter (λ s ↦ ¬ value s ≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not, kw]
 have a6:(1:ℝ) ≤ R^(4:ℕ):= one_le_pow₀ (by linarith)
 have b4:= sum_small_products_le (W:= W) (x:= R^4) hp hc
 change (∑ s ∈ T.powerset.filter (λ s ↦ value s ≤ R^4), weight s) ≤ _ at b4
 have j0:= (QV.mp (hC (R^(4:ℕ)) a6)).2
 rw [log_powR] at j0
 change A ≤ _
 linarith only [z3, d9, b4, j0]

lemma abs_prod_sub_prod_le {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i ∈ s, f i)-∏ i ∈ s, g i| ≤
     (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|:= by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha, prod_insert ha, prod_insert ha, prod_insert ha]
   let D:= (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|
   have hD:0 ≤ D:= (Qg _).trans ih
   have dw:|f a| ≤ |g a|+|f a-g a|:= by
     have h:= abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a) = f a by ring] at h
   have gd:f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
       f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)+(f a-g a)*(∏ i ∈ s, g i):= by ring
   rw [gd]
   calc
     _ ≤ |f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| +
         |(f a-g a)*(∏ i ∈ s, g i)|:= abs_add_le _ _
     _ ≤ (|g a|+|f a-g a|)*D+|f a-g a| *(∏ i ∈ s, |g i|):= by
       rw [abs_mul, abs_mul, Finset.abs_prod]
       exact add_le_add (mul_le_mul dw ih (Qg _) (Ze (Qg _) (Qg _))) Q2
     _ = _:= by unfold D; ring

lemma prod_add_sub_prod_le {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i ∈ s, 1 ≤ b i) (hδ:∀ i ∈ s, 0 ≤ δ i) :
   (∏ i ∈ s, (b i+δ i))-∏ i ∈ s, b i ≤
     (∏ i ∈ s, b i)*(Real.exp (∑ i ∈ s, δ i)-1):= by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub, mul_one, sub_add_cancel, Real.exp_sum, ← prod_mul_distrib]
 refine prod_le_prod (λ i hi ↦ by linarith [hb i hi, hδ i hi]) (λ i hi ↦ ?_)
 calc
   b i+δ i ≤ b i*(1+δ i):= by nlinarith [Qc (QA.mpr (hb i hi)) (hδ i hi)]
   _ ≤ b i*Real.exp (δ i):= mulLeft_le
     (by simpa [add_comm] using XA (δ i)) (by linarith [hb i hi])

lemma abs_sum_kernel_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι → Type*} [∀ i, Fintype (α i)] (f g:∀ i, α i → ℝ)
   (w:(∀ i, α i) → ℝ) (C:ℝ) (es:0 ≤ C) (hC:∀ a, |w a| ≤ C)
   (b δ:ι → ℝ) (hb:∀ i, b i = ∑ a:α i, |g i a|)
   (hδ:∀ i, δ i = ∑ a:α i, |f i a-g i a|) (g2:∀ i, 1 ≤ b i) :
   |(∑ a:∀ i, α i, w a*∏ i, f i (a i)) -
     ∑ a:∀ i, α i, w a*∏ i, g i (a i)| ≤
     C*(∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
 classical
 let u:(∀ i, α i) → ℝ:= λ a ↦
   (∏ i, (|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i, |g i (a i)|
 have hu:∀ a, |(∏ i, f i (a i))-∏ i, g i (a i)| ≤ u a :=
   λ a ↦ abs_prod_sub_prod_le univF (λ i ↦ f i (a i)) (λ i ↦ g i (a i))
 have d0:∑ a:∀ i, α i, u a ≤ (∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
   simp only [u, sum_sub_distrib]
   rw [← prod_sumT (λ i (a:α i) ↦ |g i a|+|f i a-g i a|),
     ← prod_sumT (λ i (a:α i) ↦ |g i a|)]
   simp only [sum_add_distrib, ← hb, ← hδ]
   exact prod_add_sub_prod_le _ _ _ (λ i _ ↦ g2 i)
     (λ i _ ↦ hδ i ▸ sum_nonneg (λ _ _ ↦ Qg _))
 rw [← sum_sub_distrib]
 calc
   _ ≤ ∑ a:∀ i, α i, |w a*(∏ i, f i (a i))-w a*(∏ i, g i (a i))| :=
     QY _ _
   _ ≤ ∑ a:∀ i, α i, C*u a:= by
     refine Qf (λ a _ ↦ ?_)
     rw [← mul_sub, abs_mul]
     exact mul_le_mul (hC a) (hu a) (Qg _) es
   _ ≤ _:= by rw [← mul_sum, mul_assoc]; exact mulLeft_le d0 es

lemma inv_square_tail_le (D n:ℕ) (hD:0 < D) :
   ∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤ (D:ℝ)⁻¹:= by
 have bc:∑      j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:= by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [Zp]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):= by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):= by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:= by
       field_simp
       push_cast
       ring
     have n6:((D+n+1:ℕ):ℝ)⁻¹ ≤ ((D+n:ℕ):ℝ)⁻¹ :=
       inv_anti₀ ha (Za.mpr (le_succN _))
     have s7:= mulRight_le n6 (QP.mpr hb.le)
     rw [← he, ← sq] at s7
     rw [show D+(n+1) = D+n+1 by omega]
     exact (add_le_add ih s7).trans_eq (by ring)
 exact bc.trans (sub_le_self _ (QP.mpr (Qe _)))

def sieveMask {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (λ i ↦ a.erase i)

lemma sieveMask_subset {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   sieveMask m a ⊆ a:= by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _

def sieveKernel {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
   let a:= sieveMask m ab.1
   let b:= sieveMask m ab.2
   let q:= m.elim p (λ _ ↦ p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0

def sieveDiagonal {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if sieveMask m ab.1 = sieveMask m ab.2 then
   w^(ab.1.card+ab.2.card-(sieveMask m ab.1).card)
 else 0

lemma sieveKernel_sub_diagonal_le {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |sieveKernel p m ab-sieveDiagonal ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a, b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= sieveMask m a
 let b':= sieveMask m b
 let q:= m.elim p (λ _ ↦ p-1)
 have hq:0 < q:= by cases m <;> dsimp [q] <;> linarith
 have r1:0 < w:= ZR.mpr (by linarith)
 have gv:w ≤ 1:= inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card ≤ a.card:= card_le_cardF (sieveMask_subset _ _)
 have hb:b'.card ≤ b.card:= card_le_cardF (sieveMask_subset _ _)
 have tp:(a' ∩ b').card ≤ a'.card:= card_le_cardF Xe
 have tn:(a' ∩ b').card ≤ b'.card:= card_le_cardF ZZ
 have g6:0 ≤ w^2:= Qi w
 change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
 by_cases k4:a.card ≤ 1 ∧ b.card ≤ 1
 · rw [Qu     k4]
   obtain a9 | h4 | y1:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
       a'.card+b'.card = 2:= by omega
   · have io:a'.card = 0:= by omega
     have j6:b'.card = 0:= by omega
     have he:a' = b':= (XK.mp io).trans (XK.mp j6).symm
     have hi:(a' ∩ b').card = 0:= by omega
     rw [a9, hi, Qu he, io]
     simp only [cast_zero, mul_zero, sub_self, zero_div, add_zero, mul_one, Nat.sub_zero, abs_zero]
     linarith only [g6]
   · have hi:(a' ∩ b').card = 0:= by omega
     have he:a' ≠ b':= by intro he; rw [he] at h4; omega
     simp only [h4, hi, cast_one, cast_zero, mul_zero, mul_one, zero_sub,
       Qk he, sub_zero, abs_mul, Qo (pow_pos r1 _)]
     have f2:|1+-p/q|    ≤ w:= by
       cases m with
       | none => dsimp [q]; rw [neg_div, div_self (by linarith), add_neg_cancel, abs_zero]; exact r1.le
       | some i =>
         change |1+-p/(p-1)| ≤ (p-1)⁻¹
         have c3:1+-p/(p-1) =-(p-1)⁻¹:= by
           field_simp [show p-1 ≠ 0 by linarith]
           ring
         rw [c3, abs_neg, Qo r1]
     have k2:2 ≤ a.card+b.card+1:= by omega
     calc
       _ ≤ w^(a.card+b.card)*w:= mulLeft_le f2 (by positivity)
       _ = w^(a.card+b.card+1):= (pow_succ _ _).symm
       _ ≤ w^2:= Xy r1.le gv k2
       _ ≤ _:= by linarith
   · have pt:a'.card  = 1:= by omega
     have g2:b'.card = 1:= by omega
     have c8:a.card+b.card = 2:= by omega
     rw [y1, c8, pt]
     norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card = 1:= by rw [he, Finset.inter_self, g2]
       rw [Qu he, hi, cast_one, mul_one]
       have mr:w^2*(p-1) = w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
       have c3:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):= by
         rw [mul_sub, mr]
       rw [c3, abs_mul, Qh g6]
       have f2:|1+(p^2-p*2)/q-(p-1)|    ≤ 1:= by
         cases m with
         | none =>
           have c3:1+(p^2-p*2)/p-(p-1) = 0:= by
             field_simp [show p ≠ 0 by linarith]
             ring
           rw [show q = p by rfl, c3, abs_zero]; norm_num
         | some i =>
           have c3:1+(p^2-p*2)/(p-1)-(p-1) = (p-2)/(p-1):= by
             field_simp [show p-1 ≠ 0 by linarith]
             ring
           rw [show q = p-1 by rfl, c3, Qh (Qv (by linarith) (by linarith))]
           exact (div_le_one₀ (by linarith)).mpr (by linarith)
       exact (mulLeft_le f2 g6).trans (by linarith)
     · have hi:(a' ∩ b').card = 0:= by
         by_contra h
         have tm:(a' ∩ b').card = 1:= by omega
         exact he ((Zb Xe (by omega :
           a'.card ≤ (a' ∩ b').card)).symm.trans
           (Zb                             ZZ                        (by omega :
             b'.card ≤ (a' ∩ b').card)))
       rw [Qk he, hi, cast_zero, mul_zero, zero_sub, sub_zero, abs_mul, Qh g6]
       have v2:1 ≤ p/q ∧ p/q ≤ 3/2:= by
         have d8:q ≤ p:= by cases m <;> dsimp [q] <;> linarith
         have h8:p ≤ 3/2*q:= by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using d8), (div_le_iff₀ hq).mpr h8⟩
       have f2:|1+-(p*2)/q| ≤ 2:= by
         rw [neg_div, mul_comm p (2:ℝ), mul_div_assoc, QV]
         constructor <;> linarith [v2.1, v2.2]
       simpa only [mul_comm (w^2)] using mulLeft_le f2 g6
 · rw [Qk k4]
   by_cases he:a' = b'
   · have k2:2 ≤ a.card+b.card-a'.card:= by
       rw [← he] at hb
       omega
     rw [Qu he, zero_sub, abs_neg, Qo (pow_pos r1 _)]
     exact (Xy r1.le gv k2).trans (by linarith)
   · rw [Qk he, sub_zero, abs_zero]
     positivity

lemma sieveDiagonal_nonneg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ sieveDiagonal w m ab:= by
 unfold sieveDiagonal
 split
 · exact Qy hw _
 · exact Q2

lemma sum_pow_card_finset {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι, w^a.card) = (1+w)^Fintype.card ι:= by
 calc
   _ = ∑ a ∈ (univF:Finset ι).powerset, ∏ _i ∈ a, w:= by simp only [X5, prod_const]
   _ = ∏ _i:ι, (1+w):= (ZX _).symm
   _ = _:= by rw [prod_const, card_univ]

lemma erased_eq_iff {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i = a.erase i ↔ b = a.erase i ∨ b = insert i (a.erase i):= by
 constructor
 · intro h
   by_cases hi:i ∈ b
   · right
     rw [← h, Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h, Finset.erase_idem]
   · rw [h, XJ (Finset.notMem_erase _ _)]

lemma sieveDiagonal_inner {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι, sieveDiagonal w m (a, b)) =
     w^a.card*m.elim 1 (λ _ ↦ 1+w):= by
 classical
 cases m with
 | none =>
   simp only [Option.elim_none, mul_one]
   rw [sum_eq_single a]
   · simp [sieveDiagonal, sieveMask]
   · intro b _ hb
     exact Qk (Ne.symm hb)
   · simp
 | some i =>
   let a₀:= a.erase i
   let a₁:= insert i a₀
   have h₀:i ∉ a₀:= Finset.notMem_erase _ _
   have h₁:i ∈ a₁:= mem_insert_selfF _ _
   have b8:a₀ ≠ a₁:= λ he ↦ h₀ (he.symm ▸ h₁)
   have ox:a₀.erase i = a₀:= erase_eq_of_notMem h₀
   have p6:a₁.erase i = a₀:= XJ h₀
   have c1:a₁.card = a₀.card+1:= Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀, a₁}) (s₂:= univF) (subset_univ _)]
   · rw [ZS (by simpa using b8), ZG]
     change (if a₀ = a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀ = a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [Qu ox.symm, Qu p6.symm, c1,
       show a.card+(a₀.card+1)-a₀.card = a.card+1 by omega,
       add_sub_cancelN, pow_succ, mul_add, mul_one]
   · intro b _ hb
     apply Qk
     intro h
     have he:b.erase i = a.erase i:= h.symm
     exact hb (by simpa [a₀, a₁] using (erased_eq_iff i a b).mp he)

lemma sieveDiagonal_mass {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |sieveDiagonal w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (λ _ ↦ 1)):= by
 simp only [Qh (sieveDiagonal_nonneg hw _ _), sum_prod_type,
   sieveDiagonal_inner, ← sum_mul, sum_pow_card_finset]
 cases m <;> simp [pow_succ]

lemma sieveKernel_local_mass_bound {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3 ≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |sieveKernel p m ab-sieveDiagonal ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):= by
 calc
   _ ≤ ∑ _ab:Finset ι × Finset ι, 2*((p-1)⁻¹)^(2:ℕ) :=
     Qf (λ ab _ ↦ sieveKernel_sub_diagonal_le hp m ab)
   _ = _:= by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma sum_inv_square_Ioc_le (D N:ℕ) (hD:0 < D) :
   (∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) ≤ (D:ℝ)⁻¹:= by
 have he:(∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) =
     ∑ j ∈ rangeF (N-D), (((D+j+1:ℕ):ℝ)⁻¹)^2:= by
   symm
   refine Wi (λ j ↦ D+j+1) (λ j ↦ j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have r6:= mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega, by omega⟩
   · intro j hj
     obtain ⟨hl, hu⟩:= memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl, _⟩:= memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact inv_square_tail_le D (N-D) hD

def sifted (W:ℕ) (R:ℝ):Finset ℕ :=
 (IocF 0 ⌊R⌋₊).filter (λ p ↦ p.Prime ∧ ¬ p ∣ W)

lemma sifted_prime {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   p.Prime:= (Qb.mp hp).2.1

lemma sifted_not_dvd {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   ¬ p ∣ W:= (Qb.mp hp).2.2

def localWt (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹

lemma localWt_nonneg {p:ℕ} (hp:p.Prime):0 ≤ localWt p:= by
 have no:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 exact QP.mpr (by linarith)

lemma siftedPrime_square_tail {D W:ℕ} (hD:0 < D)
   (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) :
   ∑ p ∈ sifted W R, (localWt p)^2 ≤ 4/(D:ℝ):= by
 have a8:sifted W R ⊆ IocF D ⌊R⌋₊:= by
   intro p hp
   have a4:D < p:= lt_of_not_ge (λ h ↦ sifted_not_dvd hp (hW p h (sifted_prime hp)))
   exact memIocF.mpr ⟨a4, (memIocF.mp (Zy p hp)).2⟩
 have c9:∀ p ∈ sifted W R, (localWt p)^2 ≤ 4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have no:(2:ℝ) ≤ p:= by exact_mod_cast (sifted_prime hp).two_le
   have k6:(0:ℝ) < p:= by linarith
   have c7:localWt p ≤ 2*(p:ℝ)⁻¹:= by
     unfold localWt
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) k6, one_mul]
     linarith
   have hs:= pow_le_pow_left₀ (localWt_nonneg (sifted_prime hp)) c7 2
   exact hs.trans_eq (by ring)
 calc
   _ ≤ ∑ p ∈ sifted W R, 4*((p:ℝ)⁻¹)^2:= Qf c9
   _ ≤ ∑ p ∈ IocF D ⌊R⌋₊, 4*((p:ℝ)⁻¹)^2 :=
     Qd a8 (λ _ _ _ ↦ by positivity)
   _ ≤ _:= by
     rw [← mul_sum, div_eq_mul_inv]
     exact mulLeft_le (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)

lemma global_sieve_kernel_difference {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2 ≤ D) (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) (m:Option ι)
   (v:(sifted W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hv:∀ a, |v a| ≤ C) :
   |(∑ a:sifted W R → Finset ι × Finset ι, v a*∏ p:sifted W R, sieveKernel p m (a p)) -
     ∑ a:sifted W R → Finset ι × Finset ι,
       v a*∏ p:sifted W R, sieveDiagonal (localWt p) m (a p)| ≤
   C*(∏ p ∈ sifted W R, (1+localWt p))^(Fintype.card ι+m.elim 0 (λ _ ↦ 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):= by
 classical
 let T:= sifted W R
 let K:ℝ:= Fintype.card (Finset ι × Finset ι)
 let n:= Fintype.card ι+m.elim 0 (λ _ ↦ 1)
 let b:T → ℝ:= λ p ↦ (1+localWt p)^n
 let δ:T → ℝ:= λ p ↦ ∑ ab:Finset ι × Finset ι,
   |sieveKernel (p:ℕ) m ab-sieveDiagonal (localWt p) m ab|
 have hb:∀ p:T, 1 ≤ b p:= λ p ↦ one_le_pow₀
   (by linarith [localWt_nonneg (sifted_prime p.2)])
 have h:= abs_sum_kernel_difference_le (ι:= T) (α:= λ _ ↦ Finset ι × Finset ι)
   (λ p ↦ sieveKernel (p:ℕ) m) (λ p ↦ sieveDiagonal (localWt p) m)
   v C hC hv b δ (λ p ↦ (sieveDiagonal_mass
     (localWt_nonneg (sifted_prime p.2)) m).symm) (λ _ ↦ rfl) hb
 have hδ:∑ p:T, δ p ≤ 8*K/(D:ℝ):= by
   calc
     _ ≤ ∑ p:T, (2*K)*(localWt p)^2:= by
       refine Qf (λ p _ ↦ ?_)
       have a1:= sifted_prime p.2
       have y9:= sifted_not_dvd p.2
       have ap:D < (p:ℕ):= lt_of_not_ge (λ he ↦ y9 (hW p he a1))
       have nu:3 ≤ (p:ℕ):= by omega
       exact sieveKernel_local_mass_bound (by exact_mod_cast nu) m
     _ = 2*K*∑ p ∈ T, (localWt p)^2:= by
       rw [← mul_sum]
       exact congrArg (λ x:ℝ ↦ 2*K*x)
         (XT T (λ _ ↦ Iff.rfl) (λ p ↦ (localWt p)^2)).symm
     _ ≤ 2*K*(4/(D:ℝ)):= mulLeft_le
       (siftedPrime_square_tail (by omega) hW R) (Qc (by norm_num) (Qe _))
     _ = _:= by ring
 have he:(∏ p:T, b p) = (∏ p ∈ T, (1+localWt p))^n:= by
   rw [← prod_pow]
   exact (XI T (λ _ ↦ Iff.rfl) (λ p ↦ (1+localWt p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (Xv.mpr hδ) 1)
   (Qc         hC (Qy         (QF          (λ   p hp ↦
     by linarith [localWt_nonneg (sifted_prime hp)])) _)))

lemma exists_sifted_affine_ap {ι:Type*} [Fintype ι] [DecidableEq ι]
   (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0 < M)
   (k3:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ, 0 < W ∧ M ∣ W ∧ ν < W ∧ ν ≡ b [MOD M] ∧
     (∀ p ≤ D, p.Prime → p ∣ W) ∧
     (∀ i, (ν+h i).Coprime W) ∧
     (∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p)):= by
 classical
 let δ:ι × ι → ℕ:= λ ij ↦ if ij.1 = ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:= M*(D.factorial*∏ ij:ι × ι, δ ij)
 have hδ:∀ ij, 0 < δ ij:= by
   intro ij
   unfold δ
   split_ifs with hi
   · exact Nat.one_pos
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0 < W:= mul_posN hM (mul_posN (Nat.factorial_pos D)
   (Zq (λ ij _ ↦ hδ ij)))
 have aw:M ∣ W:= dvd_mul_right _ _
 have v6:∀ p ≤ D, p.Prime → p ∣ W:= by
   intro p hp a5
   exact ((a5.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:= λ p ↦ if hp:p.Prime then Classical.choose (k3 p hp) else 0
 have ha:∀ p, p.Prime → ∀ i, ¬ p ∣ M*a p+b+h i:= by
   intro p hp i
   rw [show a p = Classical.choose (k3 p hp) by exact XX hp]
   exact Classical.choose_spec (k3 p hp) i
 let z:= Nat.chineseRemainderOfFinset a id W.primeFactors
   (λ p hp ↦ (prime_of_mem_primeFactors hp).ne_zero)
   (λ   p hp q hq nq ↦  (XQ                 (prime_of_mem_primeFactors hp)
     (prime_of_mem_primeFactors hq)).mpr nq)
 let ν:= (M*(z:ℕ)+b) % W
 refine ⟨W, ν, hW, aw, mod_ltN _ hW, ?_, v6, ?_, ?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd aw).trans (Nat.modEq_modulus_mul_add_iff.mp (ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p, hp, d5, x1⟩:= ZM.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:= z.2 p (mem_primeFactors.mpr ⟨hp, x1, hW.ne'⟩)
   have g5:ν+h i ≡ M*a p+b+h i [MOD p] :=
     (((Nat.mod_modEq _ _).of_dvd x1).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (modEq_zero_iff_dvd.mp (g5.symm.trans (modEq_zero_iff_dvd.mpr d5)))
 · intro p hp nz i j e3
   by_contra b8
   have g1:p ∣ Nat.dist (h i) (h j):= by
     obtain c7 | c7:= le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le c7]
       exact (Nat.modEq_iff_dvd' c7).mp e3
     · rw [Nat.dist_eq_sub_of_le_right c7]
       exact (Nat.modEq_iff_dvd' c7).mp (Eq.symm e3)
   have hd:δ (i, j) ∣ ∏ ij:ι × ι, δ ij :=
     Finset.dvd_prod_of_mem δ (mem_univF (i, j))
   have hv:δ (i, j) = Nat.dist (h i) (h j):= Qk b8
   exact nz (((hv ▸ g1:p ∣ δ (i, j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))

def primeLog (n:ℕ):ℝ:= if n.Prime then realLog n else 0

lemma primeLog_sum_le_card {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i, (n i).Prime → realLog (n i) ≤ L) :
   ∑ i:ι, primeLog (n i) ≤
     (((univF:Finset ι).filter λ i ↦ (n i).Prime).card:ℝ)*L:= by
 unfold primeLog
 rw [← sum_filter]
 calc
   _ ≤ ∑ _i ∈ (univF:Finset ι).filter (λ i ↦ (n i).Prime), L :=
     Qf (λ i hi ↦ hL i (Qb.mp hi).2)
   _ = _:= by rw [sum_const, nsmul_eq_mul]

lemma exists_prime_count_of_moments {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0 ≤ L)
   (a7:∀ n ∈ S, ∀ i, (f n i).Prime → realLog (f n i) ≤ L)
   (h:(r:ℝ)*L*(∑ n ∈ S, u n^2) <
     ∑ n ∈ S, u n^2*∑ i:ι, primeLog (f n i)) :
   ∃ n ∈ S, r ≤ ((univF:Finset ι).filter λ i ↦ (f n i).Prime).card:= by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine Qf (λ n ah ↦ ?_)
 have c1:(((univF:Finset ι).filter λ i ↦ (f n i).Prime).card:ℝ) ≤ r :=
   Za.mpr (hn n ah).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulLeft_le ((primeLog_sum_le_card (f n) (a7 n ah)).trans
   (mulRight_le c1 hL)) (Qi _)

lemma exists_affine_parameter {M b n N:ℕ} (h:M*N+b < n)
   (g5:n ≡ b [MOD M]) :
   ∃ x, N < x ∧ n = M*x+b:= by
 have pk:b ≤ n:= by omega
 obtain ⟨x, hx⟩:= (Nat.modEq_iff_dvd' pk).mp g5.symm
 have n0:n = M*x+b:= by omega
 refine ⟨x, ?_, n0⟩
 by_contra! c7
 exact (not_le_of_gt h) (n0 ▸ add_le_add_rightN (Zc _ c7) _)

def boxUpper {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)

def boxLower {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)

def logBox {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊

lemma boxLower_le_upper {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   boxLower R j ≤ boxUpper R j:= by
 unfold boxLower boxUpper
 exact Qa hR (divRight_le
   (by exact_mod_cast le_succN j.val) (Qe L))

lemma boxUpper_le_R {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   boxUpper R j ≤ R:= by
 unfold boxUpper
 conv_rhs => rw [← rpow_one R]
 exact Qa hR ((div_le_one₀ (cast_posN.mpr
   (ZA j.isLt))).mpr (by exact_mod_cast Wa j.isLt))

lemma logBox_subset {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   logBox R j ⊆ IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨d8, h8⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt d8,
   h8.trans (QJ (boxUpper_le_R hR j))⟩

lemma logBox_disj {L:ℕ} {R:ℝ} (hR:1 ≤ R) {i j:Fin L} (e3:i ≠ j) :
   Disjoint (logBox R i) (logBox R j):= by
 suffices H:∀ a b:Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:= lt_or_gt_of_ne e3
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have c8:a.val < b.val:= h
 have hb:b.val ≠ 0:= by omega
 unfold logBox
 rw [Qk hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply QJ
 exact Qa hR (divRight_le
   (by exact_mod_cast Wa c8) (Qe L))

lemma logBox_product_le {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1 ≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i, ((a i).val+1) ≤ L) (hn:∀ i, n i ∈ logBox R (a i)) :
   (∏ i, (n i:ℝ)) ≤ R:= by
 have r9:0 < R:= by linarith
 have k2:(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)) ≤ 1:= by
   rw [← sum_div, div_le_one₀ (cast_posN.mpr hL), ← Xo]
   exact_mod_cast ha
 calc
   _ ≤ ∏ i, boxUpper R (a i):= by
     refine prod_le_prod (λ i _ ↦ Qe _) (λ i _ ↦ ?_)
     exact (Za.mpr (memIocF.mp (hn i)).2).trans
       (Q4 (Ql r9.le _))
   _ = R^(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos r9 _ _).symm
   _ ≤ R:= (Qa hR k2).trans_eq (rpow_one _)

lemma logBox_mass_asymp {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, 0 ≤ C ∧ ∀ {L:ℕ} (R:ℝ), 1 ≤ R → ∀ j:Fin L,
     |(∑ d ∈ logBox R j, sqfreePhi W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)| ≤ C:= by
 obtain ⟨C, hC⟩:= sum_inv_phi_asymp hW
 have es:0 ≤ C:= (Qg _).trans (hC 1 Q2)
 refine ⟨2*C, by linarith, λ {L} R hR j ↦ ?_⟩
 have r9:0 < R:= by linarith
 have hL:(0:ℝ) < L:= cast_posN.mpr (ZA j.isLt)
 have d8:1 ≤ boxLower R j :=
   Q7 hR (Qv (Qe _) hL.le)
 have h8:1 ≤ boxUpper R j:= d8.trans (boxLower_le_upper hR j)
 let f:ℝ → ℝ:= λ x ↦ ∑ d ∈ IocF 0 ⌊x⌋₊, sqfreePhi W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (boxUpper R j)-ρ*realLog (boxUpper R j)| ≤ C:= hC _ h8
 have hl:|f (boxLower R j)-ρ*realLog (boxLower R j)| ≤ C:= hC _ d8
 have a7:realLog (boxUpper R j)-realLog (boxLower R j) = realLog R/(L:ℝ):= by
   unfold boxUpper boxLower
   rw [log_rpow r9, log_rpow r9, Nat.cast_add, cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:realLog (boxUpper R j) = realLog R/(L:ℝ):= by
     unfold boxUpper
     rw [log_rpow r9, hj]
     push_cast
     ring
   rw [logBox, Qu hj]
   change |f (boxUpper R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← he]
   exact hh.trans (by linarith)
 · rw [logBox, Qk hj]
   have he:∑ d ∈ IocF ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊, sqfreePhi W d =
       f (boxUpper R j)-f (boxLower R j):= by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (QJ         (boxLower_le_upper hR j)), Wh
         (Finset.Ioc_disjoint_Ioc_of_le Q2), add_sub_cancel_left]
   rw [he]
   change |f (boxUpper R j)-f (boxLower R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← a7, mul_sub]
   have h9:f (boxUpper R j)-f (boxLower R j) -
       (ρ*realLog (boxUpper R j)-ρ*realLog (boxLower R j)) =
       (f (boxUpper R j)-ρ*realLog (boxUpper R j)) -
       (f (boxLower R j)-ρ*realLog (boxLower R j)):= by ring
   rw [h9]
   have d2:= Z5 (f (boxUpper R j)-ρ*realLog (boxUpper R j)) 0
     (f (boxLower R j)-ρ*realLog (boxLower R j))
   simp only [sub_zero, zero_sub, abs_neg] at d2
   exact d2.trans (by linarith only [hh, hl])

def subsetProd {T:Finset ℕ} (s:Finset T):ℕ :=
 ∏ p ∈ s, (p:ℕ)

def subsetWt {T:Finset ℕ} (s:Finset T):ℝ :=
 ∏ p ∈ s, localWt p

lemma sum_sifted_subsets_eq (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊) :
   (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
     (λ   s ↦  subsetProd s ∈ A), subsetWt s) =
       ∑ n ∈ A, sqfreePhi W n:= by
 classical
 let T:= sifted W R
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (λ s ↦ subsetProd s ∈ A)
 have a1:∀ s:Finset T, ∀ p ∈ s.map e, p.Prime:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact sifted_prime p.2
 have f8:∀ s:Finset T, ∀ p ∈ s.map e, ¬ p ∣ W:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact sifted_not_dvd p.2
 have m3 (s:Finset T):(∏ p ∈ s.map e, p) = subsetProd s:= by rw [ZY]; rfl
 have e0:Injective (subsetProd (T:= T)):= by
   intro s t bz
   apply X6 e
   rw [← primeFactors_prod (a1 s), ← primeFactors_prod (a1 t), m3, m3, bz]
 have az (s:Finset T):sqfreePhi W (subsetProd s) = subsetWt s:= by
   rw [← m3 s, sqfreePhi_prod_primes (a1 s) (f8 s), ZY]
   rfl
 change (∑ s ∈ S, subsetWt s) = _
 calc
   _ = ∑ s ∈ S, sqfreePhi W (subsetProd s) :=
     sum_congr rfl (λ s _ ↦ (az s).symm)
   _ = ∑ n ∈ S.image subsetProd, sqfreePhi W n:= (Zd e0.injOn).symm
   _ = _:= by
     refine sum_subset (λ n hn ↦ ?_) (λ n hn ah ↦ ?_)
     · obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hn
       exact (Qb.mp hs).2
     · by_contra b8
       have n8:Squarefree n ∧ n.Coprime W:= by
         by_contra h
         exact b8 (by simp [sqfreePhi, h])
       have a8:n.primeFactors ⊆ T:= by
         intro p hp
         obtain ⟨a5, ag, v7⟩:= mem_primeFactors.mp hp
         exact Qb.mpr ⟨memIocF.mpr ⟨a5.pos,
           (le_of_dvdN (pos_of_ne_zeroN v7) ag).trans (memIocF.mp (hA hn)).2⟩,
           a5, a5.coprime_iff_not_dvd.mp (n8.2.coprime_dvd_left ag)⟩
       let s:Finset T:= T.attach.filter (λ p ↦ (p:ℕ) ∈ n.primeFactors)
       have hs:s.map e = n.primeFactors:= by
         ext p
         constructor
         · intro hx
           obtain ⟨p, hp, rfl⟩:= mem_map.mp hx
           exact (Qb.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p, a8 hp⟩, Qb.mpr
             ⟨Finset.mem_attach _ _, hp⟩, rfl⟩
       have gw:subsetProd s = n:= by rw [← m3 s, hs, Nat.prod_primeFactors_of_squarefree n8.1]
       exact ah (mem_imageF.mpr ⟨s, Qb.mpr
         ⟨mem_univF _, gw.symm ▸ hn⟩, gw⟩)

def transposeSievePair {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] :
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:= (univF.filter (λ p ↦ i ∈ (a p).1),
   univF.filter (λ p ↦ i ∈ (a p).2))
 invFun b p:= (univF.filter (λ i ↦ p ∈ (b i).1),
   univF.filter (λ i ↦ p ∈ (b i).2))
 left_inv a:= by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:= by
   funext i
   apply Prod.ext <;> ext p <;> simp

def sieveDiagonalCell {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i = m then
   (if i ∈ a then w else 1)*(if i ∈ b then w else 1)
 else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0

lemma sieveMask_mem {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i ∈ sieveMask m a ↔ some i ≠ m ∧ i ∈ a:= by
 cases m <;> simp [sieveMask]

lemma sieveDiagonal_eq_cells {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   sieveDiagonal w m (a, b) = ∏ i:ι, sieveDiagonalCell w m i a b:= by
 classical
 have he:sieveMask m a = sieveMask m b ↔
     ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b):= by
   rw [Finset.ext_iff]
   simp only [sieveMask_mem]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i = m
     · simp [hi]
     · simp [hi, h i hi]
 by_cases h:sieveMask m a = sieveMask m b
 · unfold sieveDiagonal
   rw [Qu h]
   have c9:∀ i:ι, sieveDiagonalCell w m i a b =
       (if i ∈ a then w else 1)*(if some i = m ∧ i ∈ b then w else 1):= by
     intro i
     by_cases hi:some i = m
     · simp [sieveDiagonalCell, hi]
     · simp [sieveDiagonalCell, hi, (he.mp h) i hi]
   simp only [c9, prod_mul_distrib]
   rw [← QT, ← QT]
   simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
   have c1:(univF.filter    (λ i:ι ↦ some i = m ∧ i ∈ b)).card =
       b.card-(sieveMask m b).card:= by
     have c3:univF.filter (λ i:ι ↦ some i = m ∧ i ∈ b) =
         b.filter (λ i ↦ some i = m):= by ext i; simp [and_comm]
     rw [c3]
     have di:b.filter (λ i ↦ some i ≠ m) = sieveMask m b:= by
       ext i
       simp [sieveMask_mem, and_comm]
     have d9:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= λ i ↦ some i = m)
     rw [di] at d9
     omega
   rw [c1, ← pow_add, ← h]
   have c7:(sieveMask m a).card ≤ b.card:= h ▸ card_le_cardF (sieveMask_subset m b)
   congr 1
   omega
 · unfold sieveDiagonal
   rw [Qk h]
   obtain ⟨i, hn⟩:= ZE.mp (he.not.mp h)
   have hi:some i ≠ m:= λ hi ↦ hn (λ hh ↦ (hh hi).elim)
   have c8:¬ (i ∈ a ↔ i ∈ b):= λ hh ↦ hn (λ _ ↦ hh)
   symm
   exact QW (mem_univF i) (by simp [sieveDiagonalCell, hi, c8])

def coordinateDiagonal {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ :=
 if some i = m then (∏ p ∈ st.1, w p)*(∏ p ∈ st.2, w p)
 else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0

lemma prod_sieveDiagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β, sieveDiagonal (w p) m (a p)) =
     ∏ i:ι, coordinateDiagonal w m i (transposeSievePair a i):= by
 classical
 have hc:(∏ p:β, sieveDiagonal (w p) m (a p)) =
     ∏ p:β, ∏ i:ι, sieveDiagonalCell (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (λ p _ ↦ sieveDiagonal_eq_cells _ _ _ _)
 rw [hc, Wj]
 refine prod_congr rfl (λ i _ ↦ ?_)
 let s:Finset β:= univF.filter (λ p ↦ i ∈ (a p).1)
 let t:Finset β:= univF.filter (λ p ↦ i ∈ (a p).2)
 change (∏ p:β, sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
   coordinateDiagonal w m i (s, t)
 by_cases hi:some i = m
 · simp only [sieveDiagonalCell, coordinateDiagonal, Qu hi, prod_mul_distrib]
   rw [← QT, ← QT]
 · simp only [sieveDiagonalCell, coordinateDiagonal, Qk hi]
   have he:s = t ↔ ∀ p:β, i ∈ (a p).1 ↔ i ∈ (a p).2:= by
     rw [Finset.ext_iff]
     simp [s, t]
   by_cases h:s = t
   · rw [Qu h]
     simp only [Qu (he.mp h _)]
     rw [← QT]
   · rw [Qk h]
     obtain ⟨p, hp⟩:= ZE.mp (he.not.mp h)
     exact QW (mem_univF p) (Qk hp)

lemma sum_sieveDiagonal_transpose {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι, v (transposeSievePair a)*∏ p:β, sieveDiagonal (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β, v b*∏ i:ι, coordinateDiagonal w m i (b i):= by
 apply sum_equivT transposeSievePair
 intro a
 rw [prod_sieveDiagonal_transpose]

def residueRange (N q a:ℕ):Finset ℕ :=
 (rangeF (N+1)).filter (λ n ↦ n ≡ a [MOD q])

lemma residueRange_card_bounds {N q a:ℕ} (hq:0 < q) :
   N/q ≤ (residueRange N q a).card ∧ (residueRange N q a).card ≤ N/q+1:= by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (λ j ↦ q*j+a % q) (λ j hj ↦ ?_) ?_
   · change q*j+a % q ∈ residueRange N q a
     have r6:= mem_rangeF.mp hj
     have hm:= mod_ltN a hq
     have e6:q*(j+1) ≤ q*(N/q):= Zc q (by omega)
     have c7:= div_add_modN N q
     refine Qb.mpr ⟨mem_rangeF.mpr ?_, ?_⟩
     · rw [Nat.mul_succ] at e6
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q = q*j+a % q at h
     have e6:q*i = q*j:= by omega
     exact ZW hq e6
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (λ n ↦ n/q) (λ n hn ↦ ?_) ?_
   · have d1:= mem_rangeF.mp (Qb.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q = n/q at h
     have he:m % q = n % q :=
       (Qb.mp hm).2.trans (Qb.mp hn).2.symm
     rw [← div_add_modN m q, ← div_add_modN n q, h, he]

lemma residueRange_error {x:ℝ} (hx:0 ≤ x) {q a:ℕ} (hq:0 < q) :
   |((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:= by
 obtain ⟨hl, hu⟩:= residueRange_card_bounds (N:= ⌊x⌋₊) (a:= a) hq
 have j5:0 ≤ x/(q:ℝ):= Qv hx (Qe q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have ta:(↑⌊x/(q:ℝ)⌋₊:ℝ) ≤ (residueRange ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have sy:((residueRange ⌊x⌋₊ q a).card:ℝ) ≤ ↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [QV]
 constructor
 · linarith [Q3 (x/(q:ℝ))]
 · linarith [Q4 j5]

lemma residueInterval_error {x y:ℝ} (hx:0 ≤ x) (e9:x ≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:= by
 have he:residueRange ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])) = residueRange ⌊y⌋₊ q a:= by
   ext n
   simp only [residueRange, mem_unionF, mem_filter, mem_rangeF, memIocF]
   have hh:= QJ e9
   constructor
   · rintro (⟨h, hr⟩ | ⟨⟨_, h⟩, hr⟩)
     · exact ⟨by omega, hr⟩
     · exact ⟨by omega, hr⟩
   · rintro ⟨hn, hr⟩
     by_cases d1:n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega, hr⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
 have kg:Disjoint (residueRange ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])):= by
   refine disjoint_leftF.mpr (λ n hn d1 ↦ ?_)
   have hl:= mem_rangeF.mp (Qb.mp hn).1
   have hh:= (memIocF.mp (Qb.mp d1).1).1
   omega
 have c3:= Finset.card_union_of_disjoint kg
 rw [he] at c3
 have j3:= congrArg (λ n:ℕ ↦ (n:ℝ)) c3
 push_cast at j3
 have d7:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [Xh]
   linarith only [j3]
 rw [d7]
 have d2:= Z5 (((residueRange ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((residueRange ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at d2
 exact d2.trans (by
   have h:= add_le_add (residueRange_error (hx.trans e9) (a:= a) hq)
     (residueRange_error hx (a:= a) hq)
   norm_num at h ⊢
   exact h)

def thetaAP (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p ∈ (rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]), realLog p

def apError (x:ℝ) (q a:ℕ):ℝ :=
 |thetaAP x q a-x/(q.totient:ℝ)|

def coprimeResidues (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (λ a ↦ a.Coprime q)

lemma coprimeResidues_nonempty (q:ℕ):(coprimeResidues q).Nonempty :=
 ⟨1, Qb.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩

def worstAPError (x:ℝ) (q:ℕ):ℝ :=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)

lemma exists_worst_ap_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ worstAPError x q = apError x q a:= by
 have h:= Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (Qb.mp ha).2, he.symm⟩

lemma worstAPError_nonneg (x:ℝ) (q:ℕ):0 ≤ worstAPError x q:= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 exact ha ▸ Qg _

lemma apError_le_worst {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a ≤ worstAPError x q:= by
 have a2:(a % q).Coprime q:= by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec, Nat.gcd_comm]
   exact ha
 have ge:a % q ∈ coprimeResidues q :=
   Qb.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), a2⟩
 have he:apError x q (a % q) = apError x q a:= by
   unfold apError thetaAP
   have fg:((rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [fg]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ ge)

lemma apError_crude {x:ℝ} (hx:2 ≤ x) {q a:ℕ} (hq:0 < q)
   (ce:(q:ℝ) ≤ x) :
   apError x q a ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have v3:(0:ℝ) < q:= cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:= cast_posN.mpr (Q1.mpr hq)
 have a7:0 ≤ realLog x:= log_nonnegR (by linarith)
 have g4:0 ≤ thetaAP x q a:= sum_nonneg (λ p _ ↦ log_natCast_nonneg p)
 have rl:= (QV.mp (residueRange_error (by linarith:0 ≤ x) (a:= a) hq)).2
 have na:((residueRange ⌊x⌋₊ q a).card:ℝ) ≤ 2*(x/(q.totient:ℝ)):= by
   have h₁:1 ≤ x/(q:ℝ):= (le_div_iff₀ v3).mpr (by simpa using ce)
   have h₂:x/(q:ℝ) ≤ x/(q.totient:ℝ) :=
     divLeft_le (by linarith) hφ (Za.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a ≤ (2*(x/(q.totient:ℝ)))*realLog x:= by
   have a8:(rangeF (⌊x⌋₊+1)).filter (λ p ↦ p.Prime ∧ p ≡ a [MOD q]) ⊆
       residueRange ⌊x⌋₊ q a:= λ p hp ↦
     Qb.mpr ⟨(Qb.mp hp).1, (Qb.mp hp).2.2⟩
   apply (Qd a8 (λ p _ _ ↦ log_natCast_nonneg p)).trans
   have f1:∀    p ∈ residueRange ⌊x⌋₊ q a, realLog p ≤ realLog x:= by
     intro p hp
     by_cases k6:p = 0
     · simpa [k6] using a7
     · have a5:= mem_rangeF.mp (Qb.mp hp).1
       exact Qw (cast_posN.mpr (pos_of_ne_zeroN k6))
         ((Za.mpr (Nat.le_of_lt_succ a5)).trans (Q4 (by linarith)))
   calc
     _ ≤ ∑ _p ∈ residueRange ⌊x⌋₊ q a, realLog x:= Qf f1
     _ = ((residueRange ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _ ≤ _:= mulRight_le na a7
 unfold apError
 rw [QV]
 constructor <;> nlinarith only [g4, ht, Qv (show 0 ≤ x by linarith) hφ.le,
   Qc (Qv (show 0 ≤ x by linarith) hφ.le) a7]

lemma worstAPError_crude {x:ℝ} (hx:2 ≤ x) {q:ℕ} (hq:0 < q)
   (ce:(q:ℝ) ≤ x) :
   worstAPError x q ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 rw [ha]
 exact apError_crude hx hq ce

def HasBombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x →
   ∀ a:ℕ → ℕ, (∀ q, (a q).Coprime q) →
     ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, apError x q (a q)
       ≤ C*x/realLog x^A

lemma sum_worstAPError {hbv:HasBombieriVinogradov} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ Q:ℕ, Q ≤ ⌊sqrtR x/realLog x^B⌋₊ →
     ∑ q ∈ IccF 1 Q, worstAPError x q ≤ C*x/realLog x^A:= by
 obtain ⟨B, C, h⟩:= hbv A hA
 refine ⟨B, C, λ x hx Q hQ ↦ ?_⟩
 choose a ha he using (exists_worst_ap_residue x)
 have b2:= h x hx a ha
 calc
   _ ≤ ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, worstAPError x q :=
     Qd
       (λ q hq ↦ memIccF.mpr ⟨(memIccF.mp hq).1, (memIccF.mp hq).2.trans hQ⟩)
       (λ q _ _ ↦ worstAPError_nonneg x q)
   _ ≤ _:= by simp_rw [he]; exact b2

def tupleBoxWt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L, c a*∏ i:ι, (if n i ∈ logBox R (a i) then 1 else 0)

lemma tupleBoxWt_eq_sum_filter {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   tupleBoxWt R c n = ∑ a ∈ univF.filter (λ a ↦ ∀ i, n i ∈ logBox R (a i)), c a:= by
 classical
 unfold tupleBoxWt
 rw [sum_filter]
 refine sum_congr rfl (λ a _ ↦ ?_)
 by_cases ha:∀ i, n i ∈ logBox R (a i)
 · simp [ha]
 · obtain ⟨i, hi⟩:= ZE.mp ha
   have he:(∏ j:ι, (if n j ∈ logBox R (a j) then (1:ℝ) else 0)) = 0 :=
     QW (mem_univF i) (Qk hi)
   rw [he, mul_zero]
   exact (Qk ha).symm

lemma abs_tupleBoxWt_le {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hc:∀ a, |c a| ≤ C) (n:ι → ℕ) :
   |tupleBoxWt R c n| ≤ C:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 let S:Finset (ι → Fin L):= univF.filter (λ a ↦ ∀ i, n i ∈ logBox R (a i))
 have a8:S.card ≤ 1:= by
   apply Xs.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (logBox_disj hR hn) ((Qb.mp ha).2 i)
     ((Qb.mp hb).2 i)
 change |∑ a ∈ S, c a| ≤ C
 calc
   _ ≤ ∑ a ∈ S, |c a|:= QY _ _
   _ ≤ ∑ _a ∈ S, C:= Qf (λ a _ ↦ hc a)
   _ ≤ C:= by
     rw [sum_const, nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast a8) hC).trans_eq (one_mul _)

lemma tupleBoxWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0 < L) {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i, (n i:ℝ)):tupleBoxWt R c n = 0:= by
 classical
 rw [tupleBoxWt_eq_sum_filter]
 refine sum_eq_zero (λ a ha ↦ ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (logBox_product_le hL hR h (Qb.mp ha).2)

lemma integrate_two_product_wts {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ, a x*∏ i, f i (x i) (z i)) *
       (∑ y:ι → σ, b y*∏ i, g i (y i) (z i))*∏ i, K i (z i) =
     ∑ x:ι → σ, ∑ y:ι → σ, a x*b y *
       ∏ i, ∑ t:δ, f i (x i) t*g i (y i) t*K i t:= by
 calc
   _ = ∑ z:ι → δ, ∑ x:ι → σ, ∑ y:ι → σ,
       a x*b y*∏ i, (f i (x i) (z i)*g i (y i) (z i)*K i (z i)):= by
     refine sum_congr rfl (λ z _ ↦ ?_)
     rw [sum_mul, sum_mul]
     simp only [mul_sum, sum_mul]
     refine sum_congr rfl (λ x _ ↦ sum_congr rfl (λ y _ ↦ ?_))
     simp only [prod_mul_distrib]
     ring
   _ = _:= by
     rw [QS]
     refine sum_congr rfl (λ x _ ↦ ?_)
     rw [QS]
     refine sum_congr rfl (λ y _ ↦ ?_)
     rw [← mul_sum, ← prod_sumT (λ i t ↦ f i (x i) t*g i (y i) t*K i t)]

def boxMass {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n ∈ logBox R j, sqfreePhi W n

lemma sifted_box_mass {L W:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   (∑ s:Finset (sifted W R),
     (if subsetProd s ∈ logBox R j then 1 else 0)*subsetWt s) =
     boxMass W R j:= by
 simp only [ite_mul, one_mul, zero_mul]
 rw [← sum_filter]
 exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)

lemma coordinateDiagonal_box_int {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (sifted W R) × Finset (sifted W R),
     (if subsetProd s.1 ∈ logBox R a then 1 else 0) *
       (if subsetProd s.2 ∈ logBox R b then 1 else 0) *
       coordinateDiagonal (λ p:sifted W R ↦ localWt p) m i s) =
     if some i = m then boxMass W R a*boxMass W R b
     else if a = b then boxMass W R a else 0:= by
 classical
 let T:= sifted W R
 let f:Finset T → ℝ:= λ s ↦ if subsetProd s ∈ logBox R a then 1 else 0
 let g:Finset T → ℝ:= λ s ↦ if subsetProd s ∈ logBox R b then 1 else 0
 change (∑ s:Finset T × Finset T, f s.1*g s.2 *
   coordinateDiagonal (λ p:T ↦ localWt p) m i s) = _
 rw [sum_prod_type]
 by_cases hi:some i = m
 · simp only [coordinateDiagonal, Qu hi]
   have hp:∀ s t:Finset T,
       f s*g t*(subsetWt s*subsetWt t) =
       (f s*subsetWt s)*(g t*subsetWt t):= λ _ _ ↦ by ring
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(subsetWt s*subsetWt t)) = _
   simp_rw [hp]
   rw [← Finset.sum_mul_sum, sifted_box_mass hR a, sifted_box_mass hR b]
 · simp only [coordinateDiagonal, Qk hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T, f s*g t*(if s = t then subsetWt s else 0)) =
          f s*g s*subsetWt s:= by
     intro s
     rw [sum_eq_single s]
     · rw [Qu rfl]
     · intro t _ ht
       rw [Qk ht.symm, mul_zero]
     · simp
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(if s = t then subsetWt s else 0)) = _
   simp_rw [hs]
   by_cases c8:a = b
   · subst b
     rw [Qu rfl, ← sifted_box_mass hR a]
     refine sum_congr rfl (λ s _ ↦ ?_)
     change (if subsetProd s ∈ logBox R a then (1:ℝ) else 0) *
         (if subsetProd s ∈ logBox R a then (1:ℝ) else 0)*subsetWt s =
       (if subsetProd s ∈ logBox R a then (1:ℝ) else 0)*subsetWt s
     split <;> simp
   · rw [Qk c8]
     refine sum_eq_zero (λ s _ ↦ ?_)
     by_cases ha:subsetProd s ∈ logBox R a
     · have hb:subsetProd s ∉ logBox R b:= λ hb ↦
         disjoint_leftF.mp (logBox_disj hR c8) ha hb
       simp [f, g, ha, hb]
     · simp [f, g, ha]

def boxMomentPoly {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)

lemma diagonal_eq_boxMomentPoly {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:sifted W R → Finset ι × Finset ι,
     (let z':= transposeSievePair z
      tupleBoxWt R c (λ i ↦ subsetProd (z' i).1) *
      tupleBoxWt R c (λ i ↦ subsetProd (z' i).2)) *
        ∏ p:sifted W R, sieveDiagonal (localWt p) m (z p)) =
     boxMomentPoly c m (boxMass W R):= by
 rw [sum_sieveDiagonal_transpose (v:= λ z ↦
   tupleBoxWt R c (λ i ↦ subsetProd (z i).1) *
   tupleBoxWt R c (λ i ↦ subsetProd (z i).2))]
 unfold tupleBoxWt boxMomentPoly
 let T:= sifted W R
 rw [integrate_two_product_wts c c
   (λ _ j (s:Finset T × Finset T) ↦ if subsetProd s.1 ∈ logBox R j then 1 else 0)
   (λ _ j (s:Finset T × Finset T) ↦ if subsetProd s.2 ∈ logBox R j then 1 else 0)
   (λ i ↦ coordinateDiagonal (λ p:T ↦ localWt p) m i)]
 refine sum_congr rfl (λ a _ ↦ sum_congr rfl (λ b _ ↦ ?_))
 congr 1
 exact prod_congr rfl (λ i _ ↦ coordinateDiagonal_box_int hR m i (a i) (b i))

lemma modEq_prod_iff {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (a2:Set.Pairwise (S:Set ι) (λ i j ↦ (q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i ∈ S, q i] ↔ ∀ i ∈ S, a ≡ b [MOD q i]:= by
 induction S using Finset.induction with
 | empty => simp [ModEq, Nat.mod_one]
 | insert i S hi ih =>
   have a8:Set.Pairwise (S:Set ι) (λ i j ↦ (q i).Coprime (q j)) :=
     a2.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have fz:(q    i).Coprime (∏ j ∈ S, q j) :=
     Zu                     (λ   j hj ↦  a2 (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul fz, ih a8]
   simp

lemma exists_sieve_residue {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (f8:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ) :
   ∃ z:ℕ, (∀ n, n ≡ z [MOD W*(∏ p ∈ S, p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ n+a p):= by
 classical
 let L:= insert 0 S
 let q:ℕ → ℕ:= λ p ↦ if p = 0 then W else p
 let r:ℕ → ℕ:= λ p ↦ if p = 0 then ν else p*(a p+1)-a p
 have a9:0 ∉ S:= λ h ↦ (hp 0 h).ne_zero rfl
 have hq:∀ p ∈ L, q p ≠ 0:= by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have k6:= (hp p h).ne_zero
     simp [q, k6]
 have a2:Set.Pairwise   (L:Set ℕ) (λ p s ↦ (q p).Coprime (q s)):= by
   intro p nr s nd b8
   rcases mem_insertF.mp nr with (rfl | k7) <;>
     rcases mem_insertF.mp nd with (rfl | u8)
   · exact (b8 rfl).elim
   · simpa [q, (hp s u8).ne_zero] using ((hp s u8).coprime_iff_not_dvd.mpr (f8 s u8)).symm
   · simpa [q, (hp p k7).ne_zero] using (hp p k7).coprime_iff_not_dvd.mpr (f8 p k7)
   · simpa [q, (hp p k7).ne_zero, (hp s u8).ne_zero] using
       (XQ (hp p k7) (hp s u8)).mpr b8
 let z:= Nat.chineseRemainderOfFinset r q L hq a2
 refine ⟨z, λ n ↦ ?_⟩
 have b1:∏ p ∈ L, q p = W*(∏ p ∈ S, p):= by
   rw [show L = insert 0 S from rfl, prod_insert a9]
   simp only [q, Qu rfl]
   congr 1
   exact prod_congr rfl (λ p h ↦ Qk (hp p h).ne_zero)
 rw [← b1, modEq_prod_iff L q a2]
 have c9:(∀ p ∈ L, n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p ∈ L, n ≡ r p [MOD q p] :=
   ⟨λ h p hp ↦ (h p hp).trans (z.2 p hp), λ h p hp ↦ (h p hp).trans (z.2 p hp).symm⟩
 rw [c9]
 have i8:∀ p ∈ S, (n ≡ r p [MOD q p]) ↔ p ∣ n+a p:= by
   intro p k7
   have pp:= hp p k7
   have c7:a p ≤ p*(a p+1):= by
     have:= X1 (a p+1) pp.one_le
     omega
   have d5:p ∣ r p+a p:= by
     rw [show r p = p*(a p+1)-a p from Qk pp.ne_zero, Nat.sub_add_cancel c7]
     exact dvd_mul_right _ _
   have hz:= modEq_zero_iff_dvd.mpr d5
   change (n ≡ r p [MOD if p = 0 then W else p]) ↔ _
   rw [Qk pp.ne_zero, ← modEq_zero_iff_dvd]
   exact ⟨λ h ↦ (h.add_right _).trans hz,
     λ h ↦ XE _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_, λ p hp ↦ (i8 p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q, r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn, hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q, r] using hn
   · exact (i8 p hp).mpr (hs p hp)

lemma sieve_residue_shift_coprime {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (_hn:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ z+a p)
   (hc:(ν+c).Coprime W)
   (b0:∀ p ∈ S, a p % p ≠ c % p) :
   (z+c).Coprime (W*∏ p ∈ S, p):= by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p, m9, dm, x1⟩:= ZM.mp h
   have g5:= ((hz.1.of_dvd x1).add_right c).symm.trans (modEq_zero_iff_dvd.mpr dm)
   exact m9.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp g5) x1 |>.trans (by rw [hc.gcd_eq_one]))
 · apply Zu
   intro p cj
   rw [Nat.coprime_comm, (hp p cj).coprime_iff_not_dvd]
   intro dm
   have h₁:= modEq_zero_iff_dvd.mpr (hz.2 p cj)
   have h₂:= modEq_zero_iff_dvd.mpr dm
   exact b0 p cj (XS z (h₁.trans h₂.symm))

lemma thetaAP_interval {x y:ℝ} (hx:0 ≤ x) (e9:x ≤ y)
   (q a c:ℕ) :
   (∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]), primeLog (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= λ p ↦ p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q])).filter
   (λ n ↦ (n+c).Prime)
 have he:(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]), primeLog (n+c)) =
     ∑ n ∈ S, realLog ((n+c:ℕ):ℝ):= by simp only [S, sum_filter, primeLog]
 rw [he]
 have kk:(∑   n ∈ S, realLog ((n+c:ℕ):ℝ)) = ∑ p ∈ I, realLog p:= by
   refine Wi (λ n ↦ n+c) (λ p ↦ p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases Qb.mp hn with ⟨hn, a1⟩
     rcases Qb.mp hn with ⟨hn, ha⟩
     rcases memIocF.mp hn with ⟨hl, hu⟩
     exact Qb.mpr ⟨memIocF.mpr ⟨by omega, by omega⟩,
       a1, ha.add_right c⟩
   · intro p hp
     obtain ⟨hi, a1, ha⟩:= Qb.mp hp
     obtain ⟨hl, hu⟩:= memIocF.mp hi
     have gz:p-c+c = p:= by omega
     have g5:p-c ≡ a [MOD q]:= XE c (gz.symm ▸ ha)
     exact Qb.mpr ⟨Qb.mpr
       ⟨memIocF.mpr ⟨by omega, by omega⟩, g5⟩, gz.symm ▸ a1⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (Qb.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [kk, thetaAP, thetaAP, Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans e9)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p ∈ A, realLog p)-∑ p ∈ B, realLog p
 have sv:= QJ e9
 have hu:B ∪ I = A:= by
   ext n
   simp only [B, I, A, mem_unionF, mem_filter, mem_rangeF, memIocF]
   constructor
   · rintro (⟨hl, hp⟩ | ⟨⟨_, hr⟩, hp⟩)
     · exact ⟨by omega, hp⟩
     · exact ⟨by omega, hp⟩
   · rintro ⟨hh, hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega, hp⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
 have hd:Disjoint B I:= by
   apply disjoint_leftF.mpr
   intro p hp a5
   have hl:= mem_rangeF.mp (Qb.mp hp).1
   have hr:= (memIocF.mp (Qb.mp a5).1).1
   omega
 rw [← hu, Wh hd, add_sub_cancel_left]

lemma primeResidueInterval_error {x y:ℝ} (hx:0 ≤ x) (e9:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ a [MOD q]), primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     worstAPError (y+c) q+worstAPError (x+c) q:= by
 rw [thetaAP_interval hx e9]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [Xh, add_div, add_div]
   ring
 rw [he]
 have d2:= Z5
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at d2
 exact d2.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))

lemma card_le_one_cases {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card ≤ 1) :
   s = ∅ ∨ ∃ i, s = {i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i, Finset.Subset.antisymm (λ j hj ↦ mem_singletonF.mpr
     (Xs.mp h j hj i hi)) (ZT.mpr hi)⟩

def localSieveCoeff {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card ≤ 1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0

def pairMean {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e
   then (m.elim p (λ _ ↦ p-1))⁻¹ else 0

lemma localSieveCoeff_empty {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, localSieveCoeff p ∅ d*f d) = f ∅:= by
 rw [sum_eq_single ∅]
 · simp [localSieveCoeff]
 · intro d _ hd
   have hn:¬d ⊆ ∅:= λ h ↦ hd (XH.mp h)
   simp [localSieveCoeff, hn]
 · simp

lemma localSieveCoeff_singleton {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, localSieveCoeff p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):= by
 classical
 rw [← sum_subset (s₁:= (univF.filter (λ d:Finset ι ↦ d ⊆ {i})))
   (QG _ _)]
 · have he:(univF.filter (λ d:Finset ι ↦ d ⊆ {i})) = {∅, {i}}:= by
     ext d
     simp only [mem_filter, mem_univF, true_and, mem_insertF, mem_singletonF]
     constructor
     · intro hd
       by_cases hi:i ∈ d
       · exact Or.inr (Finset.Subset.antisymm hd (ZT.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (λ j hj ↦ hi ((mem_singletonF.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl) <;> simp
   rw [he, ZS (by simp), ZG]
   simp [localSieveCoeff]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:= λ h ↦ hd (Qb.mpr ⟨mem_univF _, h⟩)
   simp [localSieveCoeff, hn]

lemma sieveMask_singleton {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   sieveMask m {i} = if some i = m then ∅ else {i}:= by
 by_cases h:some i = m
 · subst m
   simp [sieveMask]
 · cases m with
   | none => simp [sieveMask]
   | some j =>
     rw [Qk h]
     ext a
     have e3:i ≠ j:= λ he ↦ h (congrArg some he)
     simp [sieveMask, mem_eraseF, mem_singletonF, and_iff_right_of_imp
       (λ ha:a = i ↦ ha ▸ e3)]

lemma pairMean_empty {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   pairMean p m (∅:Finset ι) ∅ = 1:= by simp [pairMean]

lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   pairMean p m d e = if some i = m then 0 else (m.elim p (λ _ ↦ p-1))⁻¹:= by
 unfold pairMean
 rw [h, sieveMask_singleton]
 by_cases hi:some i = m <;> simp [hi]

lemma pairMean_two {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (e3:i ≠ j) :
   pairMean p m {i} {j} = 0:= by
 have y1:({i} ∪ {j}:Finset ι).card = 2:= by
   rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using e3)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:= λ h ↦ by simp [h] at y1
 unfold pairMean
 rw [Qk he, Qk (λ h ↦ by have:= h.1; omega)]

lemma local_kernel_as_coeff_sum {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι, ∑ e:Finset ι, localSieveCoeff p a d*localSieveCoeff p b e *
     pairMean p m d e) = sieveKernel p m (a, b):= by
 classical
 by_cases ha:a.card ≤ 1
 · by_cases hb:b.card ≤ 1
   · let q:= m.elim p (λ _ ↦ p-1)
     let M:= pairMean p m
     let C:= localSieveCoeff (ι:= ι) p
     have b2:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
         ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e):= by
       refine sum_congr rfl (λ d _ ↦ ?_)
       simp only [mul_sum, mul_assoc]
     change (∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) = _
     rw [b2]
     rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
       rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
     · cases m <;> simp [C, M, localSieveCoeff_empty, pairMean_empty, sieveKernel, sieveMask]
     · dsimp only [C, M]
       rw [localSieveCoeff_empty, localSieveCoeff_singleton, pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [sieveKernel, sieveMask_singleton, h,
           show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv]
       all_goals ring_nf
       all_goals simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_empty]
       rw [pairMean_empty, pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [sieveKernel, sieveMask_singleton, h,
           show sieveMask m (∅:Finset ι) = ∅ by cases m <;> simp [sieveMask],
           div_eq_mul_inv]
       all_goals ring_nf
       all_goals simp
     · dsimp only [C, M]
       rw [localSieveCoeff_singleton]
       simp_rw [localSieveCoeff_singleton]
       rw [pairMean_empty,
         pairMean_union_singleton p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases e3:i = j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [sieveKernel, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ]
         all_goals ring
       · rw [pairMean_two p m e3]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (e3 (Option.some.inj (hi.trans hj.symm))).elim
         all_goals (simp [sieveKernel, sieveMask_singleton, hi, hj, Ne.symm e3,
           div_eq_mul_inv, pow_succ]; ring)
   · simp [localSieveCoeff, sieveKernel, hb]
 · simp [localSieveCoeff, sieveKernel, ha]

def expandedSieveWt {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι, y r*∏ j:β, localSieveCoeff (p j) (r j) (d j)

def sievePairEquiv (β ι:Type*) :
   ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
 toFun d j:= (d.1 j, d.2 j)
 invFun z:= (λ j ↦ (z j).1, λ j ↦ (z j).2)
 left_inv _:= Prod.ext rfl rfl
 right_inv _:= funext (λ _ ↦ Prod.eta _)

lemma expanded_modelMoment_eq_kernel {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι, ∑ e:β → Finset ι,
     expandedSieveWt p y d*expandedSieveWt p y e *
       ∏ j:β, pairMean (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι, y (λ j ↦ (a j).1)*y (λ j ↦ (a j).2) *
       ∏ j:β, sieveKernel (p j) m (a j):= by
 classical
 rw [← Zv (λ (d e:β → Finset ι) ↦
   expandedSieveWt p y d*expandedSieveWt p y e *
     ∏ j:β, pairMean (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι) × (β → Finset ι), expandedSieveWt p y d.1 *
     expandedSieveWt p y d.2*∏ j:β, pairMean (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι × Finset ι,
         expandedSieveWt p y (λ j ↦ (z j).1)*expandedSieveWt p y (λ j ↦ (z j).2) *
           ∏ j:β, pairMean (p j) m (z j).1 (z j).2:= by
     exact sum_equivT (sievePairEquiv β ι) _ _ (λ _ ↦ rfl)
   _ = ∑ r:β → Finset ι, ∑ s:β → Finset ι, y r*y s *
       ∏ j:β, sieveKernel (p j) m (r j, s j):= by
     unfold expandedSieveWt
     rw [integrate_two_product_wts y y
       (λ j r (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) r z.1)
       (λ j s (z:Finset ι × Finset ι) ↦ localSieveCoeff (p j) s z.2)
       (λ j z ↦ pairMean (p j) m z.1 z.2)]
     refine sum_congr rfl (λ r _ ↦ sum_congr rfl (λ s _ ↦ ?_))
     congr 1
     refine prod_congr rfl (λ j _ ↦ ?_)
     rw [sum_prod_type]
     exact local_kernel_as_coeff_sum (p j) m (r j) (s j)
   _ = _:= by
     rw [← Zv (λ (r s:β → Finset ι) ↦
       y r*y s*∏ j:β, sieveKernel (p j) m (r j, s j))]
     exact sum_equivT (sievePairEquiv β ι) _ _ (λ _ ↦ rfl)

def transposeSieveSets {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (λ p ↦ i ∈ a p)

def selPrimes {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T :=
 univF.filter (λ p ↦ a p ≠ ∅)

lemma subsetProd_mono {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {s t:Finset T} (bz:s ⊆ t) :
   subsetProd s ≤ subsetProd t :=
 Finset.prod_le_prod_of_subset_of_one_le' bz (λ p _ _ ↦ hT p p.2)

lemma selPrimes_le_product {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p) (a:T → Finset ι) :
   subsetProd (selPrimes a) ≤
     ∏ i:ι, subsetProd (transposeSieveSets a i):= by
 classical
 unfold subsetProd selPrimes transposeSieveSets
 simp only [QT]
 rw [Wj]
 refine Finset.prod_le_prod' (λ p _ ↦ ?_)
 rw [← QT, Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [Qu h]
   have hc:1 ≤ (a p).card:= ZQ.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (X0 (hT p p.2) hc)

def boxArrayWt {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 tupleBoxWt R c (λ i ↦ subsetProd (transposeSieveSets a i))

lemma boxArrayWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1 ≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0)
   {r:T → Finset ι} (hr:boxArrayWt R c r ≠ 0) :
   (subsetProd (selPrimes r):ℝ) ≤ R:= by
 by_contra! h
 apply hr
 unfold boxArrayWt
 apply tupleBoxWt_support hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast selPrimes_le_product hT r

lemma expandedSieveWt_support {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (subsetProd (selPrimes r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:expandedSieveWt (λ p:T ↦ (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (subsetProd (selPrimes d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     localSieveCoeff (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (λ r _ ↦ hh r))
 have cc:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have a9:localSieveCoeff (p:ℕ) (r p) (d p) = 0:= Qk h
   exact hr (by rw [QW (mem_univF p) a9, mul_zero])
 have ng:y r ≠ 0:= λ h ↦ hr (by rw [h, zero_mul])
 have a8:selPrimes d ⊆ selPrimes r:= by
   intro p hp
   have n2:= (Qb.mp hp).2
   apply Qb.mpr
   refine ⟨mem_univF _, λ he ↦ ?_⟩
   exact n2 (XH.mp (he ▸ (cc p).2))
 exact ⟨λ p ↦ (card_le_cardF (cc p).2).trans (cc p).1,
   (Za.mpr (subsetProd_mono hT a8)).trans (hy r ng)⟩

def boxScale (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)

lemma boxScale_pos {W L:ℕ} (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < boxScale W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (Q1.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)

lemma tendsto_boxScale_atTop {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   Tendsto (boxScale W L) atTop atTop:= by
 have hρ:(0:ℝ) < W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (Q1.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)

lemma tendsto_boxMass_div_scale {W L:ℕ} (hW:0 < W) (j:Fin L) :
   Tendsto (λ R:ℝ ↦ boxMass W R j/boxScale W L R) atTop (𝓝 1):= by
 obtain ⟨C, _, hC⟩:= logBox_mass_asymp hW
 have hL:0 < L:= ZA j.isLt
 have u0:∀ᶠ R:ℝ in atTop, |boxMass W R j-boxScale W L R| ≤ C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (λ R:ℝ ↦
     (boxMass W R j-boxScale W L R)/boxScale W L R) atTop (𝓝 0) :=
   tendsto_bdd_div_atTop_nhds_zero
     (u0.mono (λ t h ↦ (QV.mp h).1))
     (u0.mono (λ t h ↦ (QV.mp h).2))
     (tendsto_boxScale_atTop hW hL)
 have o6:= ht.add (QU (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(λ R:ℝ ↦ (boxMass W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (λ R:ℝ ↦ boxMass W R j/boxScale W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [Xh, div_self (boxScale_pos hW hL hR).ne', sub_add_cancel]
 simpa only [zero_add] using o6.congr' he

def sieveDegree {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (λ _ ↦ 1)

lemma boxMomentPoly_scale {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   boxMomentPoly c m (λ j ↦ u*x j) =
     u^sieveDegree m*boxMomentPoly c m x:= by
 classical
 have b1:(∏    i:ι, u*(if some i = m then u else 1)) = u^sieveDegree m:= by
   rw [prod_mul_distrib, prod_const, card_univ]
   cases m with
   | none => simp [sieveDegree]
   | some j =>
     rw [show (∏ i:ι, if some i = some j then u else 1) = u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [sieveDegree, pow_succ]
 unfold boxMomentPoly
 simp only [mul_sum]
 refine sum_congr rfl (λ a _ ↦ sum_congr rfl (λ b _ ↦ ?_))
 have c9:∀     i:ι,
     (if some i = m then (u*x (a i))*(u*x (b i))
       else if a i = b i then u*x (a i) else 0) =
     (u*(if some i = m then u else 1)) *
       (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0):= by
   intro i
   by_cases hi:some i = m
   · simp only [hi, if_true]
     ring
   · by_cases c8:a i = b i <;> simp [hi, c8]
 simp only [c9, prod_mul_distrib, b1]
 ring

lemma tendsto_normalized_boxMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (λ R:ℝ ↦ boxMomentPoly c m (λ j ↦ boxMass W R j/boxScale W L R))
     atTop (𝓝 (boxMomentPoly c m (λ _ ↦ 1))):= by
 unfold boxMomentPoly
 apply tendsto_finsetSum _ (λ a _ ↦ ?_)
 apply tendsto_finsetSum _ (λ b _ ↦ ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (λ i _ ↦ ?_)
 have h₁:= tendsto_boxMass_div_scale hW (a i)
 have h₂:= tendsto_boxMass_div_scale hW (b i)
 by_cases hi:some i = m
 · simpa only [hi, if_true] using h₁.mul h₂
 · by_cases c8:a i = b i
   · simpa only [hi, if_false, c8, if_true] using h₁
   · simpa only [hi, if_false, c8] using
       (QU (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))

lemma boxMomentPoly_one_none {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   boxMomentPoly c (none:Option ι) (λ _ ↦ 1) = ∑ a:ι → Fin L, (c a)^2:= by
 classical
 unfold boxMomentPoly
 simp only [Option.some_ne_none, if_false]
 refine sum_congr rfl (λ a _ ↦ ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have b8:¬ ∀ i, a i = b i:= λ h ↦ hb (funext h).symm
   obtain ⟨i, hi⟩:= ZE.mp b8
   rw [QW (mem_univF i) (Qk hi), mul_zero]
 · simp

lemma sum_agree_off_coordinate {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b ∈ (univF:Finset (ι → σ)).filter (λ b ↦ ∀ i, i ≠ m → a i = b i), c b) =
     ∑ j:σ, c (update a m j):= by
 classical
 refine Wi (λ b:ι → σ ↦ b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact Qb.mpr ⟨mem_univF _, λ i hi ↦ (Q8 hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [Q8 hi]
     exact (Qb.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [Q8 hi]
     exact ((Qb.mp hb).2 i hi).symm

lemma boxMomentPoly_one_some {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   boxMomentPoly c (some m) (λ _ ↦ 1) =
     ∑ a ∈ (univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀),
       (∑ j:Fin L, c (update a m j))^2:= by
 classical
 unfold boxMomentPoly
 have b1    (a b:ι → Fin L) :
     (∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) =
       if ∀ i, i ≠ m → a i = b i then 1 else 0:= by
   by_cases h:∀ i, i ≠ m → a i = b i
   · rw [Qu h]
     apply XU
     intro i _
     by_cases hi:i = m
     · simp [hi]
     · simp [hi, h i hi]
   · rw [Qk h]
     obtain ⟨i, hh⟩:= ZE.mp h
     have hi:i ≠ m:= λ he ↦ hh (λ hn ↦ (hn he).elim)
     have c8:a i ≠ b i:= λ he ↦ hh (λ _ ↦ he)
     exact QW (mem_univF i) (by simp [hi, c8])
 change (∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) = _
 simp_rw [b1, mul_assoc, ← mul_sum]
 have p5     (a:ι → Fin L) :
     (∑ b:ι → Fin L, c b*(if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
       ∑ j:Fin L, c (update a m j):= by
   simp only [mul_ite, mul_one, mul_zero]
   rw [← sum_filter]
   exact sum_agree_off_coordinate a m c
 simp_rw [p5]
 let U:= (univF:Finset (ι → Fin L)).filter (λ a ↦ a m = j₀)
 let e:(ι → Fin L) ≃ U × Fin L :=
   { toFun:= λ a ↦ (⟨update a m j₀, by simp [U]⟩, a m)
     invFun:= λ af ↦ update af.1 m af.2
     left_inv:= λ a ↦ by
       funext i
       by_cases hi:i = m <;> simp [hi, Q8]
     right_inv:= λ af ↦ by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι → Fin L) m = j₀:= (Qb.mp af.1.2).2
         by_cases hi:i = m <;> simp [hi, ha, Q8]
       · simp }
 have c3:(∑  a:ι → Fin L, c a*∑ j:Fin L, c (update a m j)) =
     ∑ af:U × Fin L, c (update af.1 m af.2) *
       ∑ j:Fin L, c (update af.1 m j):= by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L, c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L, c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [c3, sum_prod_type]
 change _ = ∑ a ∈ U, _
 rw [XT U (λ _ ↦ Iff.rfl)]
 refine sum_congr rfl (λ a _ ↦ ?_)
 change (∑ y:Fin L, c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L, c (update (a:ι → Fin L) m j)) = _
 rw [← sum_mul, pow_two]

lemma localSieveCoeff_sum_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2 ≤ p) (d:Finset ι) :
   (∑ r:Finset ι, |localSieveCoeff p r d|) ≤ (1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0 ≤ w:= QP.mpr (by linarith)
 by_cases hd:d.card ≤ 1
 · rcases card_le_one_cases hd with (rfl | ⟨i, rfl⟩)
   · rw [← sum_pow_card_finset w]
     refine Qf (λ r _ ↦ ?_)
     unfold localSieveCoeff
     split
     · rw [Finset.card_empty, pow_zero, mul_one, Qh (Qy hw _)]
     · rw [abs_zero]
       exact Qy hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
         ring
       simp only [localSieveCoeff, Finset.card_singleton, le_refl, and_self,
         if_true, pow_one, abs_mul, abs_neg, Qh (show 0 ≤ (p-1)⁻¹ from hw), Qh (show 0 ≤ p by linarith)]
       change w*p ≤ (1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (X3.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card ≤ 1 ∧ ({i}:Finset ι) ⊆ r):= by
         rintro ⟨hc, a8⟩
         exact hr (Zb a8 (by simpa using hc)).symm
       rw [localSieveCoeff, Qk h, abs_zero]
     · simp
 · have hz:∀ r:Finset ι, localSieveCoeff p r d = 0:= by
     intro r
     unfold localSieveCoeff
     rw [Qk (λ h ↦ hd ((card_le_cardF h.2).trans h.1))]
   simp only [hz, abs_zero, Finset.sum_const_zero]
   exact Qy (by linarith) _

lemma expandedSieveWt_abs_le {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hy:∀ r, |y r| ≤ C) (d:T → Finset ι) :
   |expandedSieveWt (λ p:T ↦ (p:ℕ)) y d| ≤
     C*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 unfold expandedSieveWt
 calc
     _ ≤ ∑ r:T → Finset ι, |y r*∏ p:T, localSieveCoeff (p:ℕ) (r p) (d p)| :=
       QY _ _
     _ ≤ ∑ r:T → Finset ι, C*∏ p:T, |localSieveCoeff (p:ℕ) (r p) (d p)|:= by
       refine Qf (λ r _ ↦ ?_)
       rw [abs_mul, Finset.abs_prod]
       exact mulRight_le (hy r) (QF (λ _ _ ↦ Qg _))
     _ = C*∏ p:T, (∑ a:Finset ι, |localSieveCoeff (p:ℕ) a (d p)|):= by
       rw [← mul_sum, ← prod_sumT (λ (p:T) (r:Finset ι) ↦
         |localSieveCoeff (p:ℕ) r (d p)|)]
     _ ≤ _:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (λ p _ ↦ sum_nonneg (λ _ _ ↦ Qg _)) (λ p _ ↦ ?_)
       exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)

lemma selPrimes_union_value_le {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p)
   (s t:Finset T) :
   subsetProd (s ∪ t) ≤ subsetProd s*subsetProd t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= λ p:T ↦ (p:ℕ))
 change subsetProd (s ∪ t)*subsetProd (s ∩ t) =
   subsetProd s*subsetProd t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (Zq (λ p _ ↦ hT p p.2))

lemma count_supported_sels {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) {R:ℝ} (hR:0 ≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d ∈ S, (∀ p, (d p).card ≤ 1) ∧ (subsetProd (selPrimes d):ℝ) ≤ R) :
   (S.card:ℝ) ≤ R*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= λ p d ↦ (localWt p)^d.card
 have cw:∀ p:T, 0 ≤ localWt p:= by
   intro p
   have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
   exact QP.mpr (by linarith)
 calc
   _ = ∑ _d ∈ S, (1:ℝ):= by simp
   _ ≤ ∑ d ∈ S, R*∏ p:T, g p (d p):= by
     refine Qf (λ d hd ↦ ?_)
     obtain ⟨k4, qm⟩:= hS d hd
     have g4:(0:ℝ) < subsetProd (selPrimes d):= by exact cast_posN.mpr (Zq (λ p _ ↦ by have:= hT p p.2; omega))
     have b1:((subsetProd    (selPrimes d):ℕ):ℝ)⁻¹ ≤ ∏ p:T, g p (d p):= by
       rw [subsetProd, cast_prod, ← prod_inv_distrib, selPrimes, QT]
       refine prod_le_prod (λ p _ ↦ by split <;> positivity) (λ p _ ↦ ?_)
       by_cases hp:d p = ∅
       · simp [hp, g]
       · have hc:(d p).card = 1:= le_antisymm (k4 p)
           (ZQ.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp only [Qu hp, g, hc, pow_one]
         have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (subsetProd (selPrimes d):ℝ) *
           (subsetProd (selPrimes d):ℝ)⁻¹:= (mul_inv_cancel₀ g4.ne').symm
       _ ≤ R*(∏ p:T, g p (d p)):= mul_le_mul qm b1 (QP.mpr g4.le) hR
   _ ≤ ∑ d:T → Finset ι, R*∏ p:T, g p (d p) :=
     Qd                             (subset_univ _) (λ   d _ _ ↦
       Qc hR (QF (λ p _ ↦ Qy (cw p) _)))
   _ = _:= by
     rw [← mul_sum, ← prod_sumT g, ← prod_pow]
     simp only [g, sum_pow_card_finset]

def selRootWt {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i then 1 else 0

lemma selRootWt_mul {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   selRootWt h n d*selRootWt h n e =
     selRootWt h n (λ p ↦ d p ∪ e p):= by
 classical
 have he:(∀ p:T, ∀ i ∈ d p ∪ e p, (p:ℕ) ∣ n+h i) ↔
     (∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i) ∧ (∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i):= by
   constructor
   · exact λ hh ↦ ⟨λ p i hi ↦ hh p i (Xw _ hi),
       λ p i hi ↦ hh p i (Xr _ hi)⟩
   · rintro ⟨hd, he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold selRootWt
 by_cases hd:∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i
 · by_cases h9:∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i
   · rw [Qu hd, Qu h9, Qu (he.mpr ⟨hd, h9⟩), one_mul]
   · rw [Qu hd, Qk h9, Qk (λ h ↦ h9 (he.mp h).2), mul_zero]
 · rw [Qk hd, Qk (λ h ↦ hd (he.mp h).1), zero_mul]

def sieveObservable {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (λ i ↦ primeLog (n+h i))

def sieveObservedWt {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι, coeff d*selRootWt h n d

lemma sum_observedMoment_expanded {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n ∈ S, sieveObservedWt h coeff n^2*sieveObservable h m n) =
     ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
       ∑ n ∈ S, selRootWt h n (λ p ↦ d p ∪ e p)*sieveObservable h m n:= by
 classical
 calc
   _ = ∑ n ∈ S, ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
         (selRootWt h n (λ p ↦ d p ∪ e p)*sieveObservable h m n):= by
     refine sum_congr rfl (λ n _ ↦ ?_)
     rw [pow_two, sieveObservedWt, Finset.sum_mul_sum, sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (λ d _ ↦ sum_congr rfl (λ e _ ↦ ?_))
     rw [← selRootWt_mul]
     ring
   _ = _:= by
     rw [QS]
     refine sum_congr rfl (λ d _ ↦ ?_)
     rw [QS]
     refine sum_congr rfl (λ e _ ↦ ?_)
     rw [mul_sum]

def selMod {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ :=
 W*subsetProd (selPrimes d)

lemma phi_selMod {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (f8:∀ p ∈ T, ¬ p ∣ W) (s:Finset T) :
   (W*subsetProd s).totient = W.totient*∏ p ∈ s, ((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have e8:subsetProd s = ∏ p ∈ s.map e, p:= by rw [ZY]; rfl
 have a1:∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have a2:W.Coprime (subsetProd s) :=
   Zu (λ p _ ↦ ((hp p p.2).coprime_iff_not_dvd.mpr (f8 p p.2)).symm)
 rw [Nat.totient_mul a2, e8, Nat.totient_eq_div_primeFactors_mul (∏ p ∈ s.map e, p),
   primeFactors_prod a1, Nat.div_self (Zq (λ p hp ↦ (a1 p hp).pos)),
   one_mul, ZY]
 rfl

lemma selMod_pos {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (d:T → Finset ι) :
   0 < selMod W d :=
 mul_posN hW (Zq (λ p _ ↦ (hp p p.2).pos))

def sieveTermError {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (λ i ↦ worstAPError (y+h i) q+worstAPError (x+h i) q)

lemma sieveTermError_nonneg {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ sieveTermError h m x y q:= by
 cases m with
 | none => norm_num [sieveTermError]
 | some i => exact Ze (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)

lemma sieve_single_term_est {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (e9:x ≤ y) (ec:R ≤ x)
   (b0:∀ p ∈ sifted W R, Injective (λ i ↦ h i % p))
   (m:Option ι) (d:sifted W R → Finset ι) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W]),
     selRootWt h n d*sieveObservable h m n) -
     ((y-x)/(m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ)))) *
     (∏ p:sifted W R, pairMean (p:ℕ) m (d p) ∅)| ≤
     sieveTermError h m x y (selMod W d):= by
 classical
 let T:= sifted W R
 let P:= selPrimes d
 let Q:= selMod W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hp:∀ p ∈ T, p.Prime:= λ p hp ↦ sifted_prime hp
 have hn:∀ p ∈ T, ¬ p ∣ W:= λ p hp ↦ sifted_not_dvd hp
 by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ sieveMask m (d p) = d p
 · let iₚ:(p:T) → p ∈ P → ι:= λ p hp ↦
     (nonempty_iff_ne_emptyF.mpr (Qb.mp hp).2).choose
   have p4 (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
     (nonempty_iff_ne_emptyF.mpr (Qb.mp hp).2).choose_spec
   let a:ℕ → ℕ:= λ p ↦
     if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs):= by
     unfold a
     rw [XX p.2, XX hs]
   have hQ:Q = W*∏ p ∈ P.map e, p:= by
     rw [ZY]
     rfl
   obtain ⟨z, hz⟩:= exists_sieve_residue (ν:= ν) hW (P.map e)
     (λ p a5 ↦ by obtain ⟨p, _, rfl⟩:= mem_map.mp a5; exact hp p p.2)
     (λ p a5 ↦ by obtain ⟨p, _, rfl⟩:= mem_map.mp a5; exact hn p p.2) a
   rw [← hQ] at hz
   have i8:∀    n:ℕ,
       (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
         ∀ p ∈ P.map e, p ∣ n+a p:= by
     intro n
     constructor
     · intro hh p a5
       obtain ⟨p, hs, rfl⟩:= mem_map.mp a5
       change (p:ℕ) ∣ n+a p
       rw [ha p hs]
       exact hh p _ (p4 p hs)
     · intro hh p j hj
       have hs:p ∈ P:= Qb.mpr ⟨mem_univF _,
         λ h ↦ by simp [h] at hj⟩
       have d5:= hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at d5
       rwa [Xs.mp (hg p).1 _ (p4 p hs) _ hj] at d5
   have b2:(∑   n ∈ I, selRootWt h n d*sieveObservable h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]), sieveObservable h m n:= by
     have c3:I.filter (λ n ↦ ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, i8, hz, and_assoc]
     simp only [selRootWt, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, c3]
   have fm:(∏    p:T, pairMean (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (λ _ ↦ (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (λ p ↦ d p ≠ ∅) from rfl, QT]
     refine prod_congr rfl (λ p _ ↦ ?_)
     by_cases hu:d p = ∅
     · simp [hu, pairMean_empty]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (ZQ.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [pairMean, hu, hc, (hg p).2]
   rw [b2, fm]
   have o0:= selMod_pos hW hp d
   cases m with
   | none =>
     simp only [sieveObservable, sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have o7:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, selMod, subsetProd, P, cast_mul, cast_prod]
     rw [o7]
     exact residueInterval_error hx e9 o0
   | some j =>
     simp only [sieveObservable, sieveTermError, Option.elim_some]
     have o7:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*subsetProd P from rfl, phi_selMod hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (λ x:ℝ ↦ (W.totient:ℝ)*x)
       exact prod_congr rfl (λ p _ ↦ by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [o7]
     apply primeResidueInterval_error hx e9 o0
     change (z+h j).Coprime Q
     rw [hQ]
     have mf:= (hz z).mp (ModEq.refl _)
     apply sieve_residue_shift_coprime _ (λ p a5 ↦ by
       obtain ⟨p, _, rfl⟩:= mem_map.mp a5
       exact hp p p.2) (λ p a5 ↦ by
       obtain ⟨p, _, rfl⟩:= mem_map.mp a5
       exact hn p p.2) a mf (a2 j)
     intro p hs
     obtain ⟨p, a5, rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p a5]
     intro he
     have hj:iₚ p a5 = j:= b0 p p.2 he
     have hi:= p4 p a5
     rw [hj, ← (hg p).2, sieveMask_mem] at hi
     exact hi.1 rfl
 · obtain ⟨p, t3⟩:=    ZE.mp hg
   have b8:d p ≠ ∅:= by
     intro h
     apply t3
     rw [h]
     cases m <;> simp [sieveMask]
   have ci:pairMean (p:ℕ) m (d p) ∅ = 0:= by
     simp only [pairMean, Finset.union_empty, Qk b8]
     rw [Qk (λ hh ↦ t3 ⟨hh.1.le, hh.2⟩)]
   have a9:∑    n ∈ I, selRootWt h n d*sieveObservable h m n = 0:= by
     refine sum_eq_zero (λ n co ↦ ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [selRootWt, Qu hs, one_mul]
       have hc:(d p).card ≤ 1:= Xs.mpr (λ i hi j hj ↦ by
         apply b0 p p.2
         exact XS n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have aj:sieveMask m (d p) ≠ d p:= λ he ↦ t3 ⟨hc, he⟩
       cases m with
       | none => exact (aj rfl).elim
       | some j =>
         have hj:j ∈ d p:= by
           by_contra h
           exact aj (erase_eq_of_notMem h)
         have y9:= hs p j hj
         have bh:x < (n:ℝ) :=
           (Xn hx).mp (memIocF.mp (Qb.mp co).1).1
         have nt:((p:ℕ):ℝ)  ≤ R :=
           (Za.mpr      (memIocF.mp (Zy                _ p.2)).2).trans
             (Q4       (by
               by_contra! j9
               have h0:= ZB.mpr (show R < 1 by linarith)
               have e7:= (memIocF.mp (Zy _ p.2)).2
               have g4:= (hp p p.2).pos
               omega))
         have v8:(p:ℕ) < n+h j:= by
           have td:(p:ℕ) < n:= by exact_mod_cast nt.trans_lt (ec.trans_lt bh)
           omega
         have bg:¬ (n+h j).Prime:= by
           intro a1
           rcases (Z3 a1).mp y9 with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact Qk bg
     · rw [selRootWt, Qk hs, zero_mul]
   rw [a9, QW (mem_univF p) ci, mul_zero, sub_zero, abs_zero]
   exact sieveTermError_nonneg _ _ _ _ _

lemma wted_pair_discr {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0 ≤ B) (hc:∀ d, |coeff d| ≤ B)
   (he:∀ d, |obs d-pred d| ≤ err d) :
   |(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α, coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d ∈ (univF.filter (λ d ↦ coeff d ≠ 0)) ×ˢ
       (univF.filter (λ d ↦ coeff d ≠ 0)), err d:= by
 classical
 let S:= (univF:Finset α).filter (λ d ↦ coeff d ≠ 0)
 let f:α × α → ℝ:= λ d ↦ coeff d.1*coeff d.2*(obs d-pred d)
 have d7:(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α, coeff d.1*coeff d.2*pred d) = ∑ d:α × α, f d:= by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (λ _ _ ↦ (mul_sub ..).symm)
 rw [d7, ← sum_subset (s₁:= S ×ˢ S) (s₂:= univF) (subset_univ _)]
 · calc
     _ ≤ ∑ d ∈ S ×ˢ S, |f d|:= QY _ _
     _ ≤ ∑ d ∈ S ×ˢ S, B^2*err d:= by
       refine Qf (λ d _ ↦ ?_)
       simp only [f, abs_mul, pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (Qg _) hB) (he d) (Qg _)
         (Qc hB hB)
     _ = _:= (mul_sum ..).symm
 · intro d _ hd
   have a9:coeff d.1 = 0 ∨ coeff d.2 = 0:= by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨Qb.mpr ⟨mem_univF _, hn.1⟩,
       Qb.mpr ⟨mem_univF _, hn.2⟩⟩)
   rcases a9 with h | h <;> simp [f, h]

lemma pairMean_union {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   pairMean p m d e = pairMean p m (d ∪ e) ∅:= by
 simp only [pairMean, Finset.union_empty]

def sieveModelMoment {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:sifted W R → Finset ι × Finset ι, y (λ p ↦ (a p).1)*y (λ p ↦ (a p).2) *
   ∏ p:sifted W R, sieveKernel (p:ℕ) m (a p)

set_option maxHeartbeats 1500000 in
lemma sieve_observed_difference_le {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (e9:x ≤ y) (ec:R ≤ x)
   (b0:∀ p ∈ sifted W R, Injective (λ i ↦ h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0 ≤ B)
   (i6:∀ d, |expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) a d| ≤ B) :
   let T:= sifted W R;
   let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) a;
   let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W]);
   |(∑ n ∈ I, sieveObservedWt h coeff n^2*sieveObservable h m n) -
     ((y-x)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ)))*sieveModelMoment W R a m| ≤
     B^2*(∑ de ∈ S ×ˢ S, sieveTermError h m x y (selMod W (λ p ↦ de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let T:= sifted W R
 let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (λ n ↦ n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:= λ de ↦
   ∑ n ∈ I, selRootWt h n (λ p ↦ de.1 p ∪ de.2 p)*sieveObservable h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:= λ de ↦
   F*∏ p:T, pairMean (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:= λ de ↦
   sieveTermError h m x y (selMod W (λ p ↦ de.1 p ∪ de.2 p))
 have he:∀ de, |obs de-pred de| ≤ err de:= by
   intro de
   unfold obs pred err
   have h9:(∏ p:T, pairMean (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T, pairMean (p:ℕ) m (de.1 p ∪ de.2 p) ∅ :=
     prod_congr rfl (λ p _ ↦ pairMean_union _ _ _ _)
   rw [h9]
   exact sieve_single_term_est hW h a2 hx e9 ec b0 m _
 change |(∑ n ∈ I, sieveObservedWt h coeff n^2*sieveObservable h m n) -
   F*sieveModelMoment W R a m| ≤ _
 rw [sum_observedMoment_expanded, sieveModelMoment, ← expanded_modelMoment_eq_kernel]
 have y6:(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de :=
   (Zv (λ (d e:T → Finset ι) ↦ coeff d*coeff e*obs (d, e))).symm
 have t2:F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, pairMean (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (λ d _ ↦ sum_congr rfl (λ e _ ↦ by unfold pred; ring))
 change |(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) -
   F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, pairMean (p:ℕ) m (d p) (e p))| ≤ _
 rw [y6, t2]
 exact wted_pair_discr coeff obs pred err hB i6 he

lemma selPrimes_of_union {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   selPrimes (λ p ↦ d p ∪ e p) = selPrimes d ∪ selPrimes e:= by
 classical
 ext p
 simp [selPrimes, Finset.union_eq_empty]
 tauto

lemma sel_pair_sum_by_mod {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (subsetProd (selPrimes d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*subsetProd s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   λ de ↦ selPrimes de.1 ∪ selPrimes de.2
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2)
 have e8:∀   de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de pd
   obtain ⟨hd, he⟩:= mem_productF.mp pd
   have cn:= Qe (α:= ℝ) (subsetProd (selPrimes de.2))
   have hR:0 ≤ R:= cn.trans (hS _ he)
   refine Qb.mpr ⟨mem_univF _, ?_⟩
   have hu:= (Za.mpr (selPrimes_union_value_le hT _ _) :
     ((subsetProd (P de):ℕ):ℝ) ≤
       ↑(subsetProd (selPrimes de.1)*subsetProd (selPrimes de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) cn hR).trans_eq ((pow_two R).symm))
 simp only [selMod, selPrimes_of_union]
 change (∑ de ∈ S ×ˢ S, E (W*subsetProd (P de))) ≤ _
 rw [← Finset.sum_fiberwise_of_maps_to' e8 (λ s ↦ E (W*subsetProd s))]
 refine Qf (λ s _ ↦ ?_)
 let F:= (S ×ˢ S).filter (λ de ↦ P de = s)
 change (∑ _de ∈ F, E (W*subsetProd s)) ≤ _
 rw [sum_const, nsmul_eq_mul]
 apply mulRight_le _ (hE _)
 have e0:Injective   (λ de:F ↦
     λ p:s ↦ ((de.val.1 p, de.val.2 p):Finset ι × Finset ι)):= by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val = s:= (Qb.mp de.2).2
   have v1:P de'.val = s:= (Qb.mp de'.2).2
   have a9 (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:= by
     have hh:p ∉ P de:= he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Xw _ (Qb.mpr ⟨mem_univF _, hd⟩))
     · by_contra hd
       exact hh (Xr _ (Qb.mpr ⟨mem_univF _, hd⟩))
   have gy (p:T):(de.val.1 p, de.val.2 p) = (de'.val.1 p, de'.val.2 p):= by
     by_cases hp:p ∈ s
     · exact congrFun h ⟨p, hp⟩
     · obtain ⟨h₁, h₂⟩:= a9 _ hs hp
       obtain ⟨h₃, h₄⟩:= a9 _ v1 hp
       rw [h₁, h₂, h₃, h₄]
   exact Prod.ext (funext (λ p ↦ congrArg Prod.fst (gy p)))
     (funext (λ p ↦ congrArg Prod.snd (gy p)))
 have c1:= Fintype.card_le_of_injective _ e0
 rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at c1
 exact_mod_cast c1

lemma subsetProd_injective {T:Finset ℕ} (hp:∀ p ∈ T, p.Prime) :
   Injective (subsetProd (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have a1 (s:Finset T):∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(subsetProd s).primeFactors = s.map e:= by
   rw [show subsetProd s = ∏ p ∈ s.map e, p by rw [ZY]; rfl,
     primeFactors_prod (a1 s)]
 intro s t h
 apply X6 e
 rw [← he, ← he, h]

lemma phi_moment_subsets_le {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (f8:∀ p ∈ T, ¬ p ∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s ∈ Z, ((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T, (1+localWt p))^(K^2):= by
 let w:T → ℝ:= λ p ↦ localWt p
 let z:T → ℝ:= λ p ↦ (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:= cast_posN.mpr (Q1.mpr hW)
 have hw:∀ p:T, 0 ≤ w p:= λ p ↦ localWt_nonneg (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p ∈ s, z p:= by
   rw [phi_selMod hp f8, cast_mul, cast_prod]
   have b1:(∏ p ∈ s, (((p:ℕ)-1:ℕ):ℝ)) = (∏ p ∈ s, (((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s = s) (λ (p:T) _ ↦ ?_)
     rw [cast_subN (hp p p.2).one_le, cast_one]
   rw [b1]
   unfold z w localWt
   rw [prod_mul_distrib, prod_const, prod_inv_distrib,
     ← pow_mul, mul_comm s.card 2, pow_mul, div_eq_mul_inv, mul_inv, one_div]
   ring
 simp_rw [he, ← mul_sum]
 apply mulLeft_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _ ≤ ∑ s:Finset T, ∏ p ∈ s, z p :=
     Qd                             (subset_univ _)
       (λ s _ _ ↦ QF (λ p _ ↦ Qc (Qi _) (hw p)))
   _ = ∏ p:T, (1+z p):= by simpa only [X5] using (ZX (f:= z) univF).symm
   _ ≤ _:= by
     rw [← prod_pow]
     refine prod_le_prod (λ p _ ↦ Ze Qm (Qc (Qi _) (hw p))) (λ p _ ↦ ?_)
     have h:= one_add_mul_le_pow (a:= w p) (show -2 ≤ w p by linarith [hw p]) (K^2)
     simpa [z, Xq] using h

lemma wted_ap_sq_of_injection {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2 ≤ x) {Q:ℕ}
   (hQ:(Q:ℝ) ≤ x) (e8:∀ s ∈ S, q s ∈ IccF 1 Q) :
   (∑ s ∈ S, w s*worstAPError x (q s))^2 ≤
     (∑ q ∈ IccF 1 Q, worstAPError x q)*((2*realLog x+1)*x) *
     ∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= worstAPError x
 have hE:∀ j, 0 ≤ E j:= worstAPError_nonneg x
 have hs:∑ s ∈ S, E (q s) ≤ ∑ j ∈ IccF 1 Q, E j:= by
   rw [← Zd hq]
   exact Qd
     (λ j hj ↦ by obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hj; exact e8 s hs)
     (λ j _ _ ↦ hE j)
 have hg:∑ s ∈ S, (w s)^2*E (q s) ≤
     ((2*realLog x+1)*x)*∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
   rw [mul_sum]
   refine Qf (λ s hs ↦ ?_)
   obtain ⟨hl, hu⟩:= memIccF.mp (e8 s hs)
   have h:= worstAPError_crude hx hl ((Za.mpr hu).trans hQ)
   exact (mulLeft_le h (Qi _)).trans_eq (by ring)
 have a7:0 ≤ realLog x:= log_nonnegR (by linarith)
 calc
   _ ≤ (∑ s ∈ S, E (q s))*∑ s ∈ S, (w s)^2*E (q s):= by
     exact Zw S (λ s _ ↦ hE (q s))
       (λ s _ ↦ Qc (Qi _) (hE (q s))) (λ s _ ↦ by ring_nf; exact Q2)
   _ ≤ _:= by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (λ s _ ↦ Qc (Qi _) (hE (q s))))
       (sum_nonneg (λ j _ ↦ hE j))

lemma wted_bv_algebra {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0 ≤ x) (hl:1 ≤ l) (hC:0 ≤ C) (hD:0 ≤ D)
   (_hA:0 ≤ A) (hB:0 ≤ B)
   (ha:A ≤ C*x/l^(d+2*j+1)) (hb:B ≤ D*l^d)
   (hz:z^2 ≤ A*((2*l+1)*x)*B) :
   z ≤ sqrtR (3*C*D)*(x/l^j):= by
 have al:0 < l:= by linarith
 have il:0 ≤ C*x/l^(d+2*j+1):= Qv (Qc hC hx) (by positivity)
 have tx:0 ≤ D*l^d:= Qc hD (Qy al.le _)
 have hm:(2*l+1)*x ≤ 3*l*x:= mulRight_le (by linarith) hx
 have a4:z^2 ≤ (C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):= by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) il) hb hB
     (Qc il (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:= by
   have ic:l^(2*j) = (l^j)^2:= by rw [← pow_mul, Xl]
   rw [pow_add, pow_add, ic, pow_one, div_pow]
   field_simp
 rw [he] at a4
 have j5:0 ≤ 3*C*D:= by positivity
 have f3:0 ≤ sqrtR (3*C*D)*(x/l^j):= by positivity
 apply le_of_abs_le
 rw [← Qh f3, ← sq_le_sq]
 rw [mul_pow, QE j5]
 exact a4

lemma wted_ap_from_bv (hbv:HasBombieriVinogradov) (d j:ℕ) :
   ∃ B C:ℝ, 0 ≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ}, 2 ≤ t → 1 ≤ realLog t → (Q:ℝ) ≤ t →
     Q ≤ ⌊sqrtR t/realLog t^B⌋₊ →
     Set.InjOn q S → (∀ s ∈ S, q s ∈ IccF 1 Q) → 0 ≤ D →
     (∑ s ∈ S, (w s)^2/((q s).totient:ℝ)) ≤ D*(realLog t)^d →
     ∑ s ∈ S, w s*worstAPError t (q s) ≤
       sqrtR (3*C*D)*(t/(realLog t)^j):= by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):= by positivity
 obtain ⟨B, C, h⟩:= sum_worstAPError (hbv:= hbv) hA
 refine ⟨B, max C 0, le_max_right _ _, ?_⟩
 intro α S q w t D Q ht a7 qn hQ e0 e8 hD s6
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have pv:∑ q ∈ IccF 1 Q, worstAPError _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith)) (by positivity))
 exact wted_bv_algebra (show 0 ≤ t by linarith) a7 (le_max_right _ _) hD
   (sum_nonneg (λ _ _ ↦ worstAPError_nonneg _ _))
   (sum_nonneg (λ s _ ↦ Qv (Qi _) (Qe _)))
   pv s6 (wted_ap_sq_of_injection S q e0 w ht qn e8)

def coeffBound {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α, |c a|

lemma coeffBound_pos {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < coeffBound c:= by
 unfold coeffBound
 linarith [sum_nonneg (s:= (univF:Finset α)) (λ a _ ↦ Qg (c a))]

lemma abs_coeff_le_bound {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ coeffBound c :=
 (X4                   (λ   a _ ↦  Qg         (c a)) (mem_univF a)).trans
   (by unfold coeffBound; linarith)

def sieveEulerProduct (W:ℕ) (R:ℝ):ℝ :=
 ∏ p ∈ sifted W R, (1+localWt p)

lemma sieveEulerProduct_ge_one (W:ℕ) (R:ℝ):1 ≤ sieveEulerProduct W R :=
 XV (λ p hp ↦ by linarith [localWt_nonneg (sifted_prime hp)])

lemma sieveEulerProduct_subtype (W:ℕ) (R:ℝ) :
   (∏ p:sifted W R, (1+localWt p)) = sieveEulerProduct W R :=
 (XI (sifted W R) (λ _ ↦ Iff.rfl) (λ p ↦ 1+localWt p)).symm

lemma exists_sieveEulerProduct_log_bound {W:ℕ} (hW:0 < W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → sieveEulerProduct W R ≤ A*realLog R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0 ≤ ρ:= by positivity
 let A:= 8*ρ+max C 0/realLog 2+1
 have ib:0 < realLog 2:= log_posR (by norm_num)
 refine ⟨A, by dsimp [A]; positivity, λ R hR ↦ ?_⟩
 have hl:0 ≤ realLog R:= log_nonnegR (by linarith)
 have hc:max C 0 ≤ max C 0/realLog 2*realLog R:= by
   calc
     _ = max C 0/realLog 2*realLog 2:= (div_mul_cancel₀ _ ib.ne').symm
     _ ≤ _:= mulLeft_le (Qw (by norm_num) hR)
       (Qv (le_max_right _ _) ib.le)
 have hh:sieveEulerProduct W R ≤ 8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith [le_max_left C 0]

lemma eventual_sieveEulerProduct_le_scale {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop, sieveEulerProduct W R ≤ (9*(L:ℝ))*boxScale W L R:= by
 obtain ⟨C, hC⟩:= sifted_euler_product_le hW
 have hg:= (tendsto_boxScale_atTop (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ), hg] with R hR hc
 have j0:sieveEulerProduct W R ≤ 8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp only [boxScale, cast_one, div_one] at hc
 have hl:(L:ℝ) ≠ 0:= QK.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R = 9*((W.totient:ℝ)/W)*realLog R:= by
   unfold boxScale
   calc
     _ = 9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _ = _:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc, j0]

lemma normalized_error_bound {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0 < U) (hA:0 ≤ A) (_hK:0 ≤ K) (hC:0 ≤ C) (hε:0 ≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (rj:A ≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:= by
 rw [← Xh, abs_div, Qo (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
 calc
   _ ≤ C*A^n*ε:= h
   _ ≤ C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA rj _) hC) hε
   _ = _:= by rw [mul_pow]; ring

lemma exists_sieve_model_approximation {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ, 2 ≤ D ∧ ∀ W:ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
     ∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
       |sieveModelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
         boxMomentPoly c m (λ _ ↦ 1)| ≤ ε:= by
 classical
 let C:= coeffBound c
 let K:ℝ:= 8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:= C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0 ≤ B:= by dsimp [B]; positivity
 have ht:Tendsto (λ D:ℕ ↦ K/(D:ℝ)) atTop (𝓝 0) :=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have o6:Tendsto (λ D:ℕ ↦ B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):= by
   have he:= Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Wd, sub_self, mul_zero] using (he.sub (QU (x:= (1:ℝ)))).const_mul B
 obtain ⟨D, hD, b4⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (o6.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D, hD, λ W hW dy ↦ ?_⟩
 apply eventually_all.mpr
 intro m
 let n:= sieveDegree m
 let U:= boxScale W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have n9:0 ≤ Tail:= QA.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, sieveDegree]
 have cx:= tendsto_normalized_boxMoment hW c m
 have m4:∀ᶠ   R:ℝ in atTop,
     |boxMomentPoly c m (λ j ↦ boxMass W R j/U R) -
       boxMomentPoly c m (λ _ ↦ 1)| < ε/2:= by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp cx _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ), eventual_sieveEulerProduct_le_scale hW hL, m4]
   with R hR hA fs
 have hU:0 < U R:= boxScale_pos hW hL hR
 have qf:0 < U R^n:= pow_pos hU _
 have hC:0 ≤ C:= (coeffBound_pos c).le
 let T:= sifted W R
 let v:(T → Finset ι × Finset ι) → ℝ:= λ z ↦
   boxArrayWt R c (λ p ↦ (z p).1)*boxArrayWt R c (λ p ↦ (z p).2)
 have hv:∀ z, |v z| ≤ C^2:= by
   intro z
   dsimp only [v]
   rw [abs_mul, pow_two]
   exact mul_le_mul
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _)
     (abs_tupleBoxWt_le hR.le c hC (abs_coeff_le_bound c) _) (Qg _) hC
 have h:= global_sieve_kernel_difference hD dy R m v (Qi C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, sieveDiagonal (localWt p) m (z p)) = boxMomentPoly c m (boxMass W R) :=
   diagonal_eq_boxMomentPoly hR.le c m
 rw [hd] at h
 have jz:|sieveModelMoment W R (boxArrayWt R c) m -
     boxMomentPoly c m (boxMass W R)| ≤ C^2*sieveEulerProduct W R^n*Tail:= h
 have fk:boxMomentPoly c m (λ j ↦ boxMass W R j/U R) =
     boxMomentPoly c m (boxMass W R)/U R^n:= by
   have he:boxMass W R = λ j:Fin L ↦ U R*(boxMass W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= boxMomentPoly_scale c m (U R) (λ j ↦ boxMass W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff qf.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have a3:= normalized_error_bound hU (le_trans Qm (sieveEulerProduct_ge_one W R))
   (Qm.trans hK) (Qi C) n9 jz hA
 rw [← fk] at a3
 have cm:_ ≤ B*Tail:= a3.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (Qi C)) n9)
 have d2:= Z5
   (sieveModelMoment W R (boxArrayWt R c) m/U R^n)
   (boxMomentPoly c m (λ j ↦ boxMass W R j/U R))
   (boxMomentPoly c m (λ _ ↦ 1))
 exact d2.trans (by linarith only [cm, fs, b4])

def sieveRadius (X:ℝ):ℝ:= X^(1/8:ℝ)

lemma tendsto_sieveRadius:Tendsto sieveRadius atTop atTop :=
 tendsto_rpow_atTop (by norm_num)

lemma sieveRadius_sq {X:ℝ} (hX:0 ≤ X) :
   sieveRadius X^(2:ℕ) = X^(1/4:ℝ):= by
 unfold sieveRadius
 rw [← rpow_natCast, ← Xt hX]
 norm_num

lemma eventually_sieveRadius_geometry :
   ∀ᶠ X:ℝ in atTop, 2 ≤ sieveRadius X ∧ sieveRadius X ≤ X/2:= by
 have w0:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2, w0, eventually_ge_atTop (0:ℝ)]
   with X hX a6 j7
 refine ⟨hX, (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRadius X*2 ≤ X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le a6 (by exact zero_le_two.trans hX)
   _ = X:= by rw [← Real.rpow_add_of_nonneg j7 (by norm_num) (by norm_num)]; norm_num

lemma eventually_log_power_le_rpow (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop, realLog t^a ≤ c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with t h z7
 have hn:0 ≤ realLog t:= log_nonnegR z7
 simpa only [X9 (Ql hn _),
   X9 (Ql (Qm.trans z7) _)] using h

lemma eventually_rpow_quarter_bv_range {A B:ℝ} (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= eventually_log_power_le_rpow B (b:= 1/4) (by norm_num) (ZR.mpr hA)
 filter_upwards [h₁, h₂, eventually_gt_atTop (1:ℝ)] with t z7 u6 ht
 have u7:0 < t:= by linarith
 have a6:0 ≤ t^(1/4:ℝ):= Ql u7.le _
 constructor
 · calc
     A*t^(1/4:ℝ) ≤ t^(3/4:ℝ)*t^(1/4:ℝ) :=
       mulRight_le z7 a6
     _ = t:= by rw [← Qq u7]; norm_num
 · rw [le_div_iff₀ (Qr (log_posR ht) _), sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*realLog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)) :=
       mulLeft_le u6 (Qc hA.le a6)
     _ = t^(1/4:ℝ)*t^(1/4:ℝ):= by rw [mul_mul_mul_comm, mul_inv_cancel₀ hA.ne', one_mul]
     _ = t^(1/2:ℝ):= by rw [← Qq u7]; norm_num

lemma quarter_growth_of_endpt {X t:ℝ} (hX:0 ≤ X) (ht:X/2 ≤ t) :
   sieveRadius X^(2:ℕ) ≤ 2*t^(1/4:ℝ):= by
 have o6:0 ≤ t:= by linarith
 rw [sieveRadius_sq hX]
 calc
   X^(1/4:ℝ) ≤ (2*t)^(1/4:ℝ) :=
     QC hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= QR (by norm_num) o6
   _ ≤ _:= by
     refine mulRight_le ?_ (Ql o6 _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact Qa (by norm_num) (by norm_num)

lemma tendsto_endpt {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (λ X:ℝ ↦ η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add QU

lemma eventual_bv_sieve_cutoff {W:ℕ} (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ) ≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ) ≤ t ∧
     ⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have ma:0 < η:= by linarith
 have ir:(0:ℝ) < W:= cast_posN.mpr hW
 have h:= (tendsto_endpt ma c).eventually
   (eventually_rpow_quarter_bv_range (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h, eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2 ≤ t:= by
   dsimp [t]
   nlinarith [Qc (QA.mpr hη) hX, Qe (α:= ℝ) c]
 have a4:(W:ℝ)*sieveRadius X^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ):= by
   have e6:= mulLeft_le (quarter_growth_of_endpt hX ht) ir.le
   simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using e6
 have hf:(⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ) ≤ (W:ℝ)*sieveRadius X^(2:ℕ) :=
   Q4 (by positivity)
 exact ⟨hf.trans (a4.trans hQ.1), Xm (hf.trans (a4.trans hQ.2))⟩

def sieveWtAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 sieveObservedWt h (expandedSieveWt (λ p:sifted W R ↦ (p:ℕ)) (boxArrayWt R c))

def sieveInterval (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (λ n ↦ n ≡ ν [MOD W])

def observedMomentAt {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n ∈ sieveInterval W ν X, sieveWtAt W (sieveRadius X) c h n^2*sieveObservable h m n

lemma apply_observed_error {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (_hX:0 ≤ X) (hR:1 ≤ sieveRadius X) (qj:sieveRadius X ≤ X/2)
   (b0:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:= sieveRadius X;
   let T:= sifted W R;
   let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c);
   let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0);
   |observedMomentAt W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
       sieveModelMoment W R (boxArrayWt R c) m| ≤
     (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2 *
       (∑ de ∈ S ×ˢ S, sieveTermError h m (X/2) X (selMod W (λ p ↦ de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let R:= sieveRadius X
 let T:= sifted W R
 let C:= coeffBound c
 let A:= sieveEulerProduct W R
 have hC:= (coeffBound_pos c).le
 have hA:= (sieveEulerProduct_ge_one W R).trans' Qm
 have ha:∀ d, |expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*sieveEulerProduct W R^Fintype.card ι
   rw [← sieveEulerProduct_subtype W R]
   exact expandedSieveWt_abs_le (λ p hp ↦ (sifted_prime hp).two_le)
     (boxArrayWt R c) hC (λ a ↦ abs_tupleBoxWt_le hR c hC (abs_coeff_le_bound c) _) d
 have he:= sieve_observed_difference_le hW h a2 (show 0 ≤ X/2 by linarith)
   (show X/2 ≤ X by linarith) qj
   (λ p hp ↦ b0 p (sifted_prime hp) (sifted_not_dvd hp))
   (boxArrayWt R c) m (Qc hC (Qy hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he

lemma eventually_observed_none_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b0:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h none -
       (X/2/(W:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, ew, hA⟩:= exists_sieveEulerProduct_log_bound hW
 let k:= Fintype.card ι
 let C:= coeffBound c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= coeffBound_pos c
   dsimp [K]
   positivity
 have a7:= eventually_log_power_le_rpow (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (ZR.mpr hK)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (1:ℝ), a7] with X d3 hX am
 let R:= sieveRadius X
 let A:= sieveEulerProduct W R
 let T:= sifted W R
 let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0)
 have s0:1 ≤ R:= one_le_two.trans d3.1
 have ql:0 ≤ R:= Qm.trans s0
 have rk:0 ≤ A:= Qm.trans (sieveEulerProduct_ge_one W R)
 have hp:∀ p ∈ T, Nat.Prime p:= λ p hp ↦ sifted_prime hp
 have k9:=     count_supported_sels (T:= T) (λ p a5  ↦ (hp p a5).two_le)  ql  S
   (λ   d hd ↦  expandedSieveWt_support (λ   p a5 ↦  (hp p a5).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a5 ↦ (hp p a5).pos)
       hL s0 c hc hr) (Qb.mp hd).2)
 rw [sieveEulerProduct_subtype] at k9
 have i4:= apply_observed_error hW h a2 (Qm.trans hX) s0 d3.2 b0 c none
 dsimp only at i4
 have b2:(∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
     (selMod W (λ p ↦ de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp only [sieveTermError, Option.elim_none, sum_const, nsmul_eq_mul,
     Finset.card_product, cast_mul]
   ring
 have h₁:= i4.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, sieveTermError h none (X/2) X
       (selMod W (λ p ↦ de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [b2]
     calc
       _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
         mulLeft_le (mulLeft_le
           (pow_le_pow_left₀ (Qe _) k9 2) (by norm_num)) (Qi _)
       _ = _:= by rw [pow_mul]; ring)
 have fp:realLog R ≤ realLog X:= Qw (by linarith) (by linarith only [d3.2, hX])
 have ri:A ≤ A₀*realLog X:= (hA R d3.1).trans (mulLeft_le fp ew.le)
 rw [rpow_natCast] at am
 apply h₁.trans
 calc
   _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
     mulLeft_le (pow_le_pow_left₀ rk ri _) (by positivity)
   _ = K*(R^2*realLog X^(4*k)):= by unfold K; rw [mul_pow]; ring
   _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):= by exact mulLeft_le (mulLeft_le am (Qi _)) hK.le
   _ = X^(3/4:ℝ):= by
     rw [show R^2 = X^(1/4:ℝ) from sieveRadius_sq (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← Qq (by linarith)]; norm_num
   _ ≤ X:= (Qa hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)

lemma bv_coeff_cancellation {C A D t l:ℝ} (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k) = (l^k)^2:= by rw [← pow_mul, Xl]
 rw [mul_pow, pow_add, he]
 field_simp
 ring

lemma endpt_error_arith {X t l K:ℝ} (hX:0 ≤ X) (_ht:0 ≤ t) (r2:t ≤ 2*X)
   (hl:1 ≤ l) (hK:0 ≤ K) (rb:4*K ≤ l):K*(t/l^2) ≤ X/2:= by
 have al:0 < l:= by linarith
 have w1:l ≤ l^2:= by nlinarith [Qc al.le (QA.mpr hl)]
 rw [← mul_div_assoc, div_le_iff₀ (Xb al)]
 have h₁:= mulLeft_le r2 hK
 have h₂:= mulRight_le (rb.trans w1) (show 0 ≤ X/2 by linarith)
 nlinarith only [h₁, h₂]

lemma eventually_endpt_wted_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:HasBombieriVinogradov) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (gp:(1/2:ℝ) ≤ η) (kz:η ≤ 1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:= sieveRadius X;
     let t:= η*X+(v:ℝ);
     (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2 *
       (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
         (λ s ↦ (subsetProd s:ℝ) ≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         worstAPError t (W*subsetProd s)) ≤ X/2:= by
 classical
 let k:= Fintype.card ι
 let K:= Fintype.card (Finset ι × Finset ι)
 let j:= 2*k+2
 let d:= K^2
 let C:= coeffBound c
 have hC:0 ≤ C:= (coeffBound_pos c).le
 obtain ⟨A₀, ew, er⟩:= exists_sieveEulerProduct_log_bound hW
 obtain ⟨B, Cbv, sn, a4⟩:= wted_ap_from_bv hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have n9:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith
 have ht:= tendsto_endpt hη v
 have a7:= tendsto_log_atTop.comp ht
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop ((v:ℝ)+1),
   eventual_bv_sieve_cutoff hW B gp v, ht.eventually_ge_atTop 2,
   a7.eventually_ge_atTop 1, a7.eventually_ge_atTop (4*Tail)] with X d3 hX t8 u6 t5 p2
 dsimp only [Function.comp_apply] at u6 t5 p2
 dsimp only
 let R:= sieveRadius X
 let T:= sifted W R
 let A:= sieveEulerProduct W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (λ s ↦ (subsetProd s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= λ s ↦ W*subsetProd s
 let w:Finset T → ℝ:= λ s ↦ (K:ℝ)^s.card
 have j7:0 ≤ X:= by linarith [Qe (α:= ℝ) v]
 have u7:0 ≤ t:= by linarith only [u6]
 have r2:t ≤ 2*X:= by
   dsimp only [t]
   have e6:= mulRight_le kz j7
   linarith only [e6, hX]
 have qi:R ≤ t:= d3.2.trans (by
   dsimp [t]
   nlinarith [Qc (QA.mpr gp) j7, Qe (α:= ℝ) v])
 have hA:0 ≤ A:= Qm.trans (sieveEulerProduct_ge_one W R)
 have s3:A ≤ A₀*realLog t:= (er R d3.1).trans
   (mulLeft_le (Qw (by linarith only [d3.1]) qi) ew.le)
 have hp:∀ p ∈ T, p.Prime:= λ p hp ↦ sifted_prime hp
 have p0:∀ p ∈ T, ¬ p ∣ W:= λ p hp ↦ sifted_not_dvd hp
 have e0:Injective q:= λ s t he ↦
   subsetProd_injective hp (ZW hW he)
 have e8:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have k6:0 < subsetProd s:= Zq (λ p _ ↦ (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW k6, Xm ?_⟩
   change (↑(W*subsetProd s):ℝ) ≤ _
   rw [cast_mul]
   exact mulLeft_le (Qb.mp hs).2 (Qe W)
 have s6:= phi_moment_subsets_le hW hp p0 K Z
 rw [sieveEulerProduct_subtype] at s6
 have o4:∑     s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   s6.trans   (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA s3 _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have rg:∑ s ∈ Z, w s*worstAPError t (q s) ≤ N*(t/(realLog t)^j) :=
   a4 Z q w u6 t5 t8.1 t8.2 e0.injOn e8 hD o4
 have hE:0 ≤ ∑ s ∈ Z, w s*worstAPError t (q s) :=
   sum_nonneg (λ s _ ↦ Qc (Qy (Qe K) _) (worstAPError_nonneg _ _))
 have f2:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (Qc hC (Qy hA _))
     (mulLeft_le (pow_le_pow_left₀ hA s3 _) hC) 2
 change (C*A^k)^2*(∑ s ∈ Z, w s*worstAPError t (q s)) ≤ X/2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul f2 rg hE (Qi _)
   _ = Tail*(t/realLog t^2):= bv_coeff_cancellation (by linarith) k
   _ ≤ _:= endpt_error_arith j7 u7 r2 t5 n9 p2

lemma eventually_observed_some_error {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b0:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |observedMomentAt W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) (some m)| ≤ X:= by
 classical
 have p6:= eventually_endpt_wted_error hW hbv c (η:= 1) (by norm_num) Q2 (h m)
 have w8:= eventually_endpt_wted_error hW hbv c (η:= 1/2) Q2 (by norm_num) (h m)
 filter_upwards [eventually_sieveRadius_geometry, eventually_ge_atTop (0:ℝ), p6, w8]
   with X d3 hX p6 w8
 dsimp only at p6 w8
 let R:= sieveRadius X
 let T:= sifted W R
 let coeff:= expandedSieveWt (λ p:T ↦ (p:ℕ)) (boxArrayWt R c)
 let S:Finset (T → Finset ι):= univF.filter (λ d ↦ coeff d ≠ 0)
 let F:= (coeffBound c*sieveEulerProduct W R^Fintype.card ι)^2
 have s0:1 ≤ R:= one_le_two.trans d3.1
 have hp:∀ p ∈ T, Nat.Prime p:= λ p hp ↦ sifted_prime hp
 have hs:∀ d ∈ S, (subsetProd (selPrimes d):ℝ) ≤ R:= λ d hd ↦
   (expandedSieveWt_support (λ p a5 ↦ (hp p a5).pos)
     (boxArrayWt R c) R (λ _ hr ↦ boxArrayWt_support (λ p a5 ↦ (hp p a5).pos)
       hL s0 c hc hr) (Qb.mp hd).2).2
 have mz:= sel_pair_sum_by_mod (λ p a5 ↦ (hp p a5).pos) S W hs
   (worstAPError (X+h m)) (worstAPError_nonneg _)
 have my:= sel_pair_sum_by_mod (λ p a5 ↦ (hp p a5).pos) S W hs
   (worstAPError (X/2+h m)) (worstAPError_nonneg _)
 have i4:= apply_observed_error hW h a2 hX s0 d3.2 b0 c (some m)
 dsimp only at i4
 refine i4.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (worstAPError (X+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p)) +
   worstAPError (X/2+h m) (selMod W (λ p ↦ de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at p6
 rw [show (1/2:ℝ)*X = X/2 by ring] at w8
 have hF:0 ≤ F:= Qi _
 have g2:= (mulLeft_le mz hF).trans p6
 have ph:= (mulLeft_le my hF).trans w8
 linarith only [g2, ph]

def sieveMomentScale {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
   boxScale W L (sieveRadius X)^sieveDegree m

lemma sieveMomentScale_ratio {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   sieveMomentScale W L X (some m) =
   sieveMomentScale W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 have ir:(W:ℝ) ≠ 0:= QK.mpr hW.ne'
 have hφ:(W.totient:ℝ) ≠ 0:= QK.mpr (Q1.mpr hW).ne'
 have el:(L:ℝ) ≠ 0:= QK.mpr hL.ne'
 simp only [sieveMomentScale, sieveDegree, Option.elim_some, Option.elim_none, Nat.add_zero, pow_succ]
 have he:boxScale W L (sieveRadius X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold boxScale sieveRadius
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp

lemma combine_model_and_observed {e X α U a b c:ℝ} {d:ℕ}
   (hα:0 ≤ α) (hU:0 < U) (hX:X ≤ e*(α*U^d))
   (c8:|a-α*b| ≤ X) (pm:|b/U^d-c| ≤ e) :
   (c-2*e)*(α*U^d) ≤ a ∧ a ≤ (c+2*e)*(α*U^d):= by
 have iu:0 < U^d:= pow_pos hU _
 obtain ⟨hl, hu⟩:= QV.mp pm
 have d8:(c-e)*U^d ≤ b:= (le_div_iff₀ iu).mp (by linarith)
 have h8:b ≤ (c+e)*U^d:= (div_le_iff₀ iu).mp (by linarith)
 have jy:= mulLeft_le d8 hα
 have kf:= mulLeft_le h8 hα
 obtain ⟨pw, pu⟩:= QV.mp c8
 constructor <;> nlinarith only [jy, kf, pw, pu, hX]

lemma eventually_sieve_moment_between {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:HasBombieriVinogradov)
   (h:ι → ℕ) (a2:∀ i, (ν+h i).Coprime W)
   (b0:∀ p, p.Prime → ¬ p ∣ W → Injective (λ i ↦ h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (p1:∀ᶠ     R:ℝ in atTop, ∀ m:Option ι,
     |sieveModelMoment W R (boxArrayWt R c) m/boxScale W L R^sieveDegree m -
       boxMomentPoly c m (λ _ ↦ 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     (boxMomentPoly c m (λ _ ↦ 1)-2*ε)*sieveMomentScale W L X m
       ≤ observedMomentAt W ν X c h m ∧
     observedMomentAt W ν X c h m
       ≤ (boxMomentPoly c m (λ _ ↦ 1)+2*ε)*sieveMomentScale W L X m:= by
 let U:ℝ → ℝ:= λ X ↦ boxScale W L (sieveRadius X)
 have hU:= (tendsto_boxScale_atTop hW hL).comp tendsto_sieveRadius
 have y6:∀ᶠ   X:ℝ in atTop, ∀ m:Option ι,
     |observedMomentAt W ν X c h m -
       (X/2/m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))) *
         sieveModelMoment W (sieveRadius X) (boxArrayWt (sieveRadius X) c) m| ≤ X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact eventually_observed_none_error hW hL h a2 b0 c hc
   | some m => exact eventually_observed_some_error hW hL hbv h a2 b0 c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_sieveRadius.eventually p1,
   hU.eventually_ge_atTop (1:ℝ), hU.eventually_ge_atTop (2*(W:ℝ)/ε), y6]
   with X hX hb it qe ha
 intro m
 let P:= m.elim (W:ℝ) (λ _ ↦ (W.totient:ℝ))
 have hP:0 < P:= by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (Q1.mpr hW)
 have qs:P ≤ (W:ℝ):= by
   cases m
   · exact Q2
   · exact Za.mpr (Nat.totient_le W)
 have kh:1 ≤ sieveDegree m:= by
   have hk:= X3.mpr (inferInstance:Nonempty ι)
   unfold sieveDegree
   omega
 have gg:0 < U X:= lt_of_lt_of_le zero_lt_one it
 have a6:U X ≤ U X^sieveDegree m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ it kh)
 have ey:2*P ≤ ε*U X^sieveDegree m:= by
   have h₁:2*(W:ℝ) ≤ U X*ε:= (div_le_iff₀ hε).mp qe
   have h₂:= mulRight_le a6 hε.le
   have h₃:= mulLeft_le qs (by norm_num:(0:ℝ) ≤ 2)
   linarith only [h₁, h₂, h₃]
 have hα:0 ≤ X/2/P:= Qv
   (Qv hX.le (show (0:ℝ) ≤ 2 by norm_num)) hP.le
 have qb:X  ≤ ε*(X/2/P*U X^sieveDegree m):= by
   have hh:= mulLeft_le ey hα
   have he:X/2/P*(2*P) = X:= by
     calc
       _ = (X/2*2/P)*P:= by ring
       _ = X/2*2:= div_mul_cancel₀ _ hP.ne'
       _ = X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact combine_model_and_observed hα gg qb (ha m) (hb m)

lemma maynard_moment_gap_algebra {r I J L s ℓ b c:ℝ}
   (hr:0 ≤ r) (hI:0 < I) (_hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b ≤ 2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L))) ≤ c) :
   r*(2*ℓ)*b < c:= by
 have t7:0 < s*ℓ:= mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:= by nlinarith only [hJ, hI, Qc hr hI.le]
 have hh:= mul_lt_mul_of_pos_right hj t7
 have he:(J/L)/16*(s*ℓ) = (J/2)*(s*(ℓ/(8*L))):= by ring
 calc
   _ ≤ (r*(2*ℓ))*(2*I*s) :=
     mulLeft_le hb (Qc hr (by positivity))
   _ = (4*r*I)*(s*ℓ):= by ring
   _ < (J/2)*(s*(ℓ/(8*L))):= hh.trans_eq he
   _ ≤ _:= hc

lemma small_error_budget {k:ℕ} {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ, 0 < ε ∧ 2*ε ≤ I ∧ (k:ℝ)*(2*ε) ≤ I/2:= by
 have hk:(0:ℝ) ≤ k:= Qe k
 let ε:= I/(4*((k:ℝ)+1))
 have b5:(0:ℝ) < 4*((k:ℝ)+1):= by linarith
 refine ⟨ε, div_pos hI b5, ?_, ?_⟩
 · change 2*(I/(4*((k:ℝ)+1))) ≤ I
   rw [← mul_div_assoc, div_le_iff₀ b5]
   nlinarith [Qc hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1)))) ≤ I/2
   rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ b5]
   ring_nf
   linarith

lemma maynard_affine_for_wt {r k L:ℕ} (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0)
   (hI:0 < ∑ a:Fin k → Fin L, (c a)^2)
   (s5:128*((r:ℝ)+1)*(∑   a:Fin k → Fin L, (c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
         (∑ j:Fin L, c (update a m j))^2)
   (hbv:HasBombieriVinogradov) (h:Fin k → ℕ) (e0:Injective h)
   {M b:ℕ} (hM:0 < M)
   (k3:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (N:ℕ) :
   ∃ x, N < x ∧ r ≤ ((univF:Finset (Fin k)).filter
     (λ i ↦ (M*x+b+h i).Prime)).card:= by
 classical
 let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
 let I:= ∑ a:Fin k → Fin L, (c a)^2
 let Jm:Fin k → ℝ:= λ m ↦ ∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (λ a ↦ a m = ⟨0, hL⟩),
   (∑ j:Fin L, c (update a m j))^2
 let J:= ∑ m:Fin k, Jm m
 have ix:128*((r:ℝ)+1)*I < J/(L:ℝ):= by
   change _ < (1/(L:ℝ))*J at s5
   rwa [XL] at s5
 have el:(0:ℝ) < L:= cast_posN.mpr hL
 have eq:0 < I:= hI
 have hr:(0:ℝ) ≤ r:= Qe r
 have ku:I ≤ J:= by
   have h₁:= (lt_div_iff₀ el).mp ix
   have b3:(1:ℝ) ≤ L:= by exact_mod_cast hL
   have h₂:(1:ℝ) ≤ 128*((r:ℝ)+1)*L:= by
     have h₃:= Qp (show (1:ℝ) ≤ 128*((r:ℝ)+1) by linarith) b3
     exact h₃
   have hh:= mulRight_le h₂ eq.le
   nlinarith only [h₁, hh]
 obtain ⟨ε, hε, mc, mb⟩:= small_error_budget (k:= k) eq
 obtain ⟨D, _, p1⟩:= exists_sieve_model_approximation hL c hε
 obtain ⟨W, ν, hW, aw, _, hν, dy, a2, b0⟩ :=
   exists_sifted_affine_ap h e0 hM k3 D
 have he:= eventually_sieve_moment_between hW hL hbv h a2 b0 c hc hε (p1 W hW dy)
 let B:ℕ:= univF.sup h
 have hB:∀ i, h i ≤ B:= λ i ↦ Xd (f:= h) (mem_univF i)
 have kl:∀ᶠ   X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (boxMomentPoly c m (λ _ ↦ 1)-2*ε)*sieveMomentScale W L X m
         ≤ observedMomentAt W ν X c h m ∧
       observedMomentAt W ν X c h m
         ≤ (boxMomentPoly c m (λ _ ↦ 1)+2*ε)*sieveMomentScale W L X m) ∧
     2 ≤ sieveRadius X ∧ 2 ≤ X ∧ (B:ℝ) ≤ X ∧ 2*((M*N+b:ℕ):ℝ) ≤ X:= by
   filter_upwards [he, eventually_sieveRadius_geometry, eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ), eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X t4 hR hX eu iq
   exact ⟨t4, hR.1, hX, eu, iq⟩
 obtain ⟨X, t4, hR, hX, eu, iq⟩:= kl.exists
 have j7:0 < X:= by linarith
 have hℓ:0 < realLog X:= log_posR (by linarith)
 let s:= sieveMomentScale W L X (none:Option (Fin k))
 have hs:0 < s:= by
   unfold s sieveMomentScale
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos j7 (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (boxScale_pos hW hL (by linarith)) _)
 let v:= s*(realLog X/(8*(L:ℝ)))
 have hv:0 ≤ v:= Qc hs.le (Qv hℓ.le (by positivity))
 have c4:observedMomentAt W ν X c h none ≤ 2*I*s:= by
   have hh:= (t4 (none:Option (Fin k))).2
   rw [boxMomentPoly_one_none] at hh
   exact hh.trans (mulRight_le (by linarith only [mc]) hs.le)
 have c9 (m:Fin k):(Jm m-2*ε)*v ≤ observedMomentAt W ν X c h (some m):= by
   have hh:= (t4 (some m)).1
   rw [boxMomentPoly_one_some c m ⟨0, hL⟩, sieveMomentScale_ratio hW hL j7] at hh
   exact hh
 have z9:(J/2)*v ≤ ∑ m:Fin k, observedMomentAt W ν X c h (some m):= by
   have hh:= Qf (λ m (_:m ∈ (univF:Finset (Fin k))) ↦ c9 m)
   rw [← sum_mul, sum_sub_distrib, sum_const,
     card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
   exact (mulRight_le
     (show J/2 ≤ J-(k:ℝ)*(2*ε) by linarith only [ku, mb]) hv).trans hh
 have dc:= maynard_moment_gap_algebra hr eq el hs hℓ ix c4 z9
 let S:= sieveInterval W ν X
 let u:= sieveWtAt W (sieveRadius X) c h
 have fl:observedMomentAt W ν X c h none = ∑ n ∈ S, u n^2:= by
   simp only [observedMomentAt, sieveObservable, Option.elim_none, mul_one, S, u]
 have ff:(∑ m:Fin k, observedMomentAt W ν X c h (some m)) =
     ∑ n ∈ S, u n^2*∑ i:Fin k, primeLog (n+h i):= by
   simp only [observedMomentAt, sieveObservable, Option.elim_some, S, u]
   rw [QS]
   exact sum_congr rfl (λ n _ ↦ (mul_sum ..).symm)
 rw [fl, ff] at dc
 have a7:∀ n ∈ S, ∀ i, (n+h i).Prime → realLog ((n+h i:ℕ):ℝ) ≤ 2*realLog X:= by
   intro n hn i hp
   have ia:(n:ℝ) ≤ X:= (Za.mpr (memIocF.mp (Qb.mp hn).1).2).trans
     (Q4 j7.le)
   have tr:(h i:ℝ) ≤ X:= (Za.mpr (hB i)).trans eu
   have b2:((n+h i:ℕ):ℝ) ≤ X^(2:ℕ):= by
     rw [Nat.cast_add]
     nlinarith [Qc j7.le (QA.mpr hX)]
   have hh:= Qw (cast_posN.mpr hp.pos) b2
   rw [log_powR] at hh
   exact hh
 obtain ⟨n, hn, ni⟩:= exists_prime_count_of_moments r S (λ n i ↦ n+h i) u
   (show 0 ≤ 2*realLog X by positivity) a7 dc
 have g5:n ≡ b [MOD M]:= ((Qb.mp hn).2.of_dvd aw).trans hν
 have z2:M*N+b < n:= by
   have v8:= (Xn (show 0 ≤ X/2 by positivity)).mp
     (memIocF.mp (Qb.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ) < n by linarith)
 obtain ⟨x, hx, rfl⟩:= exists_affine_parameter z2 g5
 exact ⟨x, hx, ni⟩

end MaynardH2

lemma PrimeCluster.cluster_from_distribution:MaynardH2.HasBombieriVinogradov → PrimeCluster.PrimeClusters:= by
 classical
 intro hbv r
 obtain ⟨k, L, hk, hL, c, _, hc, hI, s5⟩ :=
   MaynardH2.exists_maynard_wts (128*((r:ℝ)+1))
 refine ⟨k, λ H M b c1 hM q7 N ↦ ?_⟩
 obtain ⟨H', a8, dt⟩:= Finset.exists_subset_card_eq c1
 let e:Fin k ≃ H':= (H'.equivFinOfCardEq dt).symm
 let h:Fin k → ℕ:= λ i ↦ (e i:ℕ)
 have e0:Injective h:= Subtype.val_injective.comp e.injective
 have e7:∀ i, h i ∈ H:= λ i ↦ a8 (e i).2
 have k3:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i:= by
   intro p hp
   obtain ⟨x, hx⟩:= q7 p hp
   exact ⟨x, λ i ↦ hx (h i) (e7 i)⟩
 obtain ⟨x, hx, hr⟩:= MaynardH2.maynard_affine_for_wt hk hL c hc hI s5 hbv h e0 hM k3 N
 let I:= (univF:Finset (Fin k)).filter (λ i ↦ (M*x+b+h i).Prime)
 let f:Fin k ↪ ℕ:= ⟨h, e0⟩
 have e8:I.map f ⊆ H.filter (λ a ↦ (M*x+b+a).Prime):= by
   intro a ha
   obtain ⟨i, hi, rfl⟩:= mem_map.mp ha
   exact Qb.mpr ⟨e7 i, (Qb.mp hi).2⟩
 refine ⟨x, hx, hr.trans ?_⟩
 simpa only [Finset.card_map] using card_le_cardF e8

end

namespace A217564

open OMA.S_oeis_a217564

set_option maxHeartbeats 600000 in
/-- A bound on the number of primes in all dyadic intervals would give logarithmic growth
of the prime-counting function, contradicting Chebyshev's lower bound. -/
private theorem dyadic_supply (C : ℕ) :
    ∃ x : ℕ, C < Nat.primeCounting x - Nat.primeCounting (x / 2) := by
  by_contra! h
  have count_bound (k : ℕ) : Nat.primeCounting (2 ^ k) ≤ C * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := h (2 ^ (k + 1))
      have d5 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; simp
      rw [d5] at step
      rw [Nat.mul_succ]
      omega
  let j := 4 * (C + 2)
  let k := 4 * j
  have growth : k + 1 + C * k * k < 2 ^ k := by
    have hj : j < 2 ^ j := Nat.lt_two_pow_self
    rw [show 2 ^ k = (2 ^ j) ^ 4 by simp [k, mul_comm 4 j, pow_mul]]
    apply lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left hj (by decide))
    dsimp [k, j]
    ring_nf
    nlinarith [Xz C, Qi C, Xz (C ^ 3), Xz (C ^ 4)]
  have log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log_bound : Real.log ((2 : ℝ) ^ k + 1) ≤ (k + 1) * Real.log 2 := by
    have hl : Real.log ((2 : ℝ) ^ (k + 1)) = (k + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    rw [← hl]
    apply Qw (by positivity)
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have lower := Chebyshev.psi_ge (2 ^ k)
  have upper := Chebyshev.psi_le_primeCounting_mul_log (2 ^ k)
  push_cast at lower upper
  rw [Real.log_pow] at upper
  have hc : (Nat.primeCounting (2 ^ k) : ℝ) ≤ (C : ℝ) * k := by
    exact_mod_cast count_bound k
  have hm : 0 ≤ (k : ℝ) * Real.log 2 := Qc (Qe k) log_two.le
  have upper' := upper.trans (mul_le_mul_of_nonneg_right hc hm)
  have contra : (2 : ℝ) ^ k ≤ (k : ℝ) + 1 + C * k * k := by
    apply le_of_mul_le_mul_right _ log_two
    calc
      (2 : ℝ) ^ k * Real.log 2 ≤ Chebyshev.psi ((2 : ℝ) ^ k) + Real.log ((2 : ℝ) ^ k + 1) := by
        linarith only [lower]
      _ ≤ ((C : ℝ) * k) * (k * Real.log 2) + (k + 1) * Real.log 2 :=
        add_le_add upper' log_bound
      _ = _ := by ring
  exact (not_le_of_gt growth) (by exact_mod_cast contra)

/-- If every late half-gap contains a prime, the difference between the prime counts at
`x` and `x / 2` stays bounded. -/
theorem infinitelyManyZeros (N : ℕ) : ∃ n, N ≤ n ∧ 1 ≤ n ∧ a n = 0 := by
  by_contra! no_zero
  have t9         (t : ℕ) : t ≤ Nat.primeCounting (Nat.nth Nat.Prime (N + t) / 2) := by
    induction t with
    | zero => exact Xz _
    | succ t ih =>
      have h := no_zero (N + t + 1) (by omega) (by omega)
      have h' : (Nat.nth Nat.Prime (N + t + 1) / 2).primeCounting -
          (Nat.nth Nat.Prime (N + t) / 2).primeCounting ≠ 0 := by
        simpa [a, prime] using h
      change t + 1 ≤ (Nat.nth Nat.Prime (N + t + 1) / 2).primeCounting
      omega
  obtain ⟨x, hx⟩ := dyadic_supply (N + 1)
  let j := Nat.primeCounting x - 1
  have nth_le : Nat.nth Nat.Prime j ≤ x := by
    have hj : j < Nat.count Nat.Prime (x + 1) := by
      change j < Nat.primeCounting x
      dsimp [j]
      omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hj)
  have count_le := Nat.monotone_primeCounting (Nat.div_le_div_right (c := 2) nth_le)
  have bound := t9 (j - N)
  have ke : N + (j - N) = j := by dsimp [j]; omega
  rw [ke] at bound
  dsimp [j] at bound
  change Nat.primeCounting (Nat.nth Nat.Prime (Nat.primeCounting x - 1) / 2) ≤
    Nat.primeCounting (x / 2) at count_le
  omega

end A217564

namespace A217564

/-! A modulus made from the unprotected small primes makes the doubled interval prime-free.
The admissible prime offsets remain available for the equal-slope Maynard–Tao theorem. -/

open Finset
private def ps (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem ps_card (a b : ℕ) (h : a≤b) :
    (ps a b).card=Nat.primeCounting b-Nat.primeCounting a := by
  let U := λ n ↦ (range (n+1)).filter Nat.Prime
  have he : ps a b = U b \ U a := by
    ext p
    simp only [ps,U,mem_filter,mem_Ioc,mem_sdiff,mem_range]
    by_cases hp : Nat.Prime p
    · simp [hp]; omega
    · simp [hp]
  rw [he,card_sdiff_of_subset (by exact filter_subset_filter _ (range_mono (by omega)))]
  change _ = Nat.count Nat.Prime (b+1)-Nat.count Nat.Prime (a+1)
  simp [U,Nat.count_eq_card_filter_range]

theorem big_gap {lo hi : ℕ} (hl : 2≤lo) (hh : lo≤hi)
    (empty : ∀ p ∈ Icc (2*lo) (2*hi), ¬Nat.Prime p) :
    ∃ j, 1≤j ∧ (ps (lo-1) hi).card ≤ OMA.S_oeis_a217564.a j := by
  let j := Nat.count Nat.Prime (2*lo)
  have h0 : 0<j := by
    have h := Nat.count_monotone Nat.Prime (show 3≤2*lo by omega)
    have h2 : Nat.count Nat.Prime 3=1 := by decide
    dsimp [j]; omega
  have j1 := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=2*lo) (k:=j-1) (by dsimp [j] at *; omega)
  have f3 := Nat.le_nth_count Nat.infinite_setOfPred_prime (2*lo)
  change 2*lo ≤ Nat.nth Nat.Prime j at f3
  have hn : 2*hi < Nat.nth Nat.Prime j := by
    by_contra! hz
    exact empty _ (mem_Icc.mpr ⟨f3,hz⟩) (Nat.prime_nth_prime _)
  refine ⟨j,h0,?_⟩
  rw [ps_card _ _ (by omega)]
  simp only [OMA.S_oeis_a217564.a,OMA.S_oeis_a217564.prime,XR]
  have f5 := Nat.monotone_primeCounting (show Nat.nth Nat.Prime (j-1)/2 ≤ lo-1 by omega)
  have rq := Nat.monotone_primeCounting (show hi≤Nat.nth Nat.Prime j/2 by omega)
  omega

private def sieve (H : Finset ℕ) (u : ℕ) := ((range (4*u+3)).filter Nat.Prime) \ H
private def wheel (H : Finset ℕ) (u : ℕ) := ∏ p ∈ sieve H u, p

theorem wheel_pos (H : Finset ℕ) (u : ℕ) : 0<wheel H u := by
  apply Zq
  intro p hp
  exact ((Qb.mp (mem_sdiff.mp hp).1).2).pos

theorem wheel_avoids {H : Finset ℕ} {u h : ℕ} (hH : h∈H) (hp : Nat.Prime h) : ¬h∣wheel H u := by
  intro hd
  obtain ⟨p,hm,hd⟩ := (hp.prime.dvd_finsetProd_iff id).1 hd
  have a1 := (Qb.mp (mem_sdiff.mp hm).1).2
  have he := (Z3 a1).1 hd
  exact (mem_sdiff.mp hm).2 ((he.resolve_left hp.ne_one) ▸ hH)

theorem covered {H : Finset ℕ} {u n t : ℕ} (hu : 5≤u)
    (hH : ∀ h∈H, u<h ∧ h≤2*u+1) (ht : 2*u+2≤t) (bw : t≤4*u+2) (hn : 0<n) :
    ¬ Nat.Prime (2*(wheel H u*n)+t) := by
  let q := t.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have cf : q∣t := Nat.minFac_dvd _
  have c7 := Nat.le_of_dvd (show 0<t by omega) cf
  have p0 : q∉H := by
    intro hm
    obtain ⟨h1,h2⟩ := hH _ hm
    by_cases hp : Nat.Prime t
    · have := (Z3 hp).1 cf
      omega
    · have i1 := Nat.minFac_sq_le_self (by omega : 0<t) hp
      change q^2 ≤ t at i1
      nlinarith [Nat.mul_self_le_mul_self (show u+1≤q by omega)]
  have hm : q∈sieve H u := by
    exact mem_sdiff.mpr ⟨Qb.mpr ⟨mem_range.mpr (by omega),hq⟩,p0⟩
  have hw : q∣wheel H u := dvd_prod_of_mem id hm
  have hd : q∣2*(wheel H u*n)+t := dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hw _) _) cf
  have s4 := Nat.mul_pos (wheel_pos H u) hn
  exact λ hp ↦ (Nat.prime_def_lt'.1 hp).2 q hq.two_le (by omega) hd

theorem admissible {H : Finset ℕ} {u : ℕ} (hu : 5≤u)
    (hs : ∀ h∈H, u<h ∧ h≤2*u+1 ∧ Nat.Prime h) :
    ∀ p, Nat.Prime p → ∃ z : ℕ, ∀ h∈H, ¬p∣wheel H u*z+h := by
  intro p hp
  by_cases hm : p∈H
  · obtain ⟨ic,_,_⟩ := hs _ hm
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have hW : ((wheel H u:ℕ):ZMod p)≠0 := λ hz ↦
      wheel_avoids hm hp ((ZMod.natCast_eq_zero_iff ..).1 hz)
    refine ⟨(-((wheel H u:ℕ):ZMod p)⁻¹).val,?_⟩
    intro h hh hd
    obtain ⟨hl,hr,np⟩ := hs _ hh
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hW] at hz
    have h4 : (h:ZMod p)=1 := by linear_combination hz
    have t2 : ((h-1:ℕ):ZMod p)=0 := by rw [Nat.cast_sub (by omega),h4]; simp
    obtain ⟨d,hd⟩ := (ZMod.natCast_eq_zero_iff ..).1 t2
    obtain ⟨k,hk⟩ := np.odd_of_ne_two (by omega)
    obtain ⟨l,hl⟩ := hp.odd_of_ne_two (by omega)
    have i5 : d≤1 := by
      by_contra! z3
      have := Zc p (show 2≤d by omega)
      omega
    rcases (by omega : d=0 ∨ d=1) with rfl|rfl <;> simp at hd <;> omega
  · refine ⟨0,?_⟩
    intro h hh hd
    simp only [Nat.mul_zero, Nat.zero_add] at hd
    exact hm (((Z3 (hs h hh).2.2).1 hd).resolve_left hp.ne_one ▸ hh)

theorem unbounded (B : ℕ) :
    ∃ n, 1 ≤ n ∧ B < OMA.S_oeis_a217564.a n := by
  have distribution : MaynardH2.HasBombieriVinogradov :=
    PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
  obtain ⟨k, hk⟩ := PrimeCluster.cluster_from_distribution distribution (B + 1)
  obtain ⟨x,hx⟩ := dyadic_supply (k+15)
  let u := x/2
  let H := ps u x
  have ss : k+15<H.card := by
    simpa only [H,u,ps_card _ _ (by omega : x/2≤x)] using hx
  have cx   : H.card ≤ x-u := by
    calc H.card ≤ (Ioc u x).card := card_le_card (QG ..)
         _ = x-u := Nat.card_Ioc _ _
  have hu : 5≤u := by dsimp [u] at *; omega
  have h6 (h) (hh : h∈H) : u<h ∧ h≤2*u+1 ∧ Nat.Prime h := by
    obtain ⟨hb,hp⟩ := Qb.mp hh
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact ⟨hl,by dsimp [u]; omega,hp⟩
  obtain ⟨n, hn, c1⟩ := hk H (wheel H u) 0 (by omega) (wheel_pos _ _)
    (by simpa only [Nat.add_zero] using admissible hu h6) 0
  simp only [Nat.add_zero] at c1
  let z := wheel H u * n
  have a8 : ((H.filter (λ h ↦ Nat.Prime (wheel H u*n+h))).image (z+·)) ⊆
      ps (z+u) (z+2*u+1) := by
    intro p h
    obtain ⟨h,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hh,hp⟩ := Qb.mp hh
    obtain ⟨hl,hr,_⟩ := h6 _ hh
    exact Qb.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩
  have k9 := card_le_card a8
  rw [card_image_of_injective _ (λ _ _ h ↦ Nat.add_left_cancel h)] at k9
  obtain ⟨j,hj,z2⟩ := big_gap (lo:=z+u+1) (hi:=z+2*u+1) (by omega) (by omega) (by
    intro p h
    obtain ⟨hp,hq⟩ := mem_Icc.mp h
    let t := p-2*z
    have ht : 2*u+2≤t := by dsimp [t]; omega
    have bw : t≤4*u+2 := by dsimp [t]; omega
    have he : 2*z+t=p := by dsimp [t]; omega
    rw [←he]
    exact covered hu (λ h hh ↦ ⟨(h6 h hh).1,(h6 h hh).2.1⟩) ht bw hn)
  simp only [XR] at z2
  exact ⟨j,hj,by omega⟩

end A217564

theorem OMA.solution : OMA.R_oeis_a217564_R1.H1 :=
  A217564.unbounded
